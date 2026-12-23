import Mathlib.Computability.RE
import Mathlib.Computability.Primrec.List
import Mathlib.ModelTheory.Satisfiability

import OMAReductions.R_mo_483443_R2

-- ===== H1_logic.lean =====
/-!
Self-contained first-order Hilbert proof system + soundness + Henkin completeness
for a finite signature (with Henkin constants `cst : ℕ → FTerm`).
Used to prove `OMA.R_mo_483443_R2.H1`.
-/

namespace H1Proof

/-- A finite first-order signature: arities of function and relation symbols. -/
structure Sig where
  fArity : List ℕ
  rArity : List ℕ

/-- Terms over a finite signature, with named variables `ℕ` and Henkin constants `ℕ`. -/
inductive FTerm : Type where
  | var : ℕ → FTerm
  | cst : ℕ → FTerm
  | func : ℕ → List FTerm → FTerm
  deriving Inhabited

/-- Formulas over a finite signature, using `⊥`, `=`, `rel`, `→`, `∀`. -/
inductive FForm : Type where
  | falsum : FForm
  | equal : FTerm → FTerm → FForm
  | rel : ℕ → List FTerm → FForm
  | imp : FForm → FForm → FForm
  | all : ℕ → FForm → FForm
  deriving Inhabited

namespace FTerm

mutual
/-- Structural boolean equality for `FTerm`. -/
def beq : FTerm → FTerm → Bool
  | .var x, .var y => x == y
  | .cst c, .cst d => c == d
  | .func f xs, .func g ys => (f == g) && beqList xs ys
  | _, _ => false

def beqList : List FTerm → List FTerm → Bool
  | [], [] => true
  | x :: xs, y :: ys => beq x y && beqList xs ys
  | _, _ => false
end

mutual
lemma beq_eq_true : ∀ (t₁ t₂ : FTerm), beq t₁ t₂ = true ↔ t₁ = t₂
  | .var x, .var y => by simp [beq]
  | .cst c, .cst d => by simp [beq]
  | .func f xs, .func g ys => by
      simp only [beq, Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨rfl, h⟩; rw [(beqList_eq_true xs ys).mp h]
      · rintro h; cases h; exact ⟨rfl, (beqList_eq_true xs xs).mpr rfl⟩
  | .var _, .cst _ => by simp [beq]
  | .var _, .func _ _ => by simp [beq]
  | .cst _, .var _ => by simp [beq]
  | .cst _, .func _ _ => by simp [beq]
  | .func _ _, .var _ => by simp [beq]
  | .func _ _, .cst _ => by simp [beq]

lemma beqList_eq_true : ∀ (xs ys : List FTerm), beqList xs ys = true ↔ xs = ys
  | [], [] => by simp [beqList]
  | x :: xs, y :: ys => by
      simp only [beqList, Bool.and_eq_true]
      constructor
      · rintro ⟨hx, hxs⟩
        rw [(beq_eq_true x y).mp hx, (beqList_eq_true xs ys).mp hxs]
      · rintro h; cases h
        exact ⟨(beq_eq_true x x).mpr rfl, (beqList_eq_true xs xs).mpr rfl⟩
  | [], _ :: _ => by simp [beqList]
  | _ :: _, [] => by simp [beqList]
end

instance : DecidableEq FTerm := fun t₁ t₂ =>
  if h : beq t₁ t₂ = true then isTrue ((beq_eq_true t₁ t₂).mp h)
  else isFalse (fun heq => h ((beq_eq_true t₁ t₂).mpr heq))

/-- Substitute term `u` for variable `x` inside `t`. -/
def subst : FTerm → ℕ → FTerm → FTerm
  | .var y, x, u => if y = x then u else .var y
  | .cst c, _, _ => .cst c
  | .func f args, x, u => .func f (args.map (fun t => t.subst x u))

/-- Does variable `x` occur in `t`? -/
def hasVar : FTerm → ℕ → Bool
  | .var y, x => y == x
  | .cst _, _ => false
  | .func _ args, x => args.any (fun t => t.hasVar x)

/-- Does Henkin constant `c` occur in `t`? -/
def hasCst : FTerm → ℕ → Bool
  | .var _, _ => false
  | .cst d, c => d == c
  | .func _ args, c => args.any (fun t => t.hasCst c)

/-- Maximum Henkin constant index + 1 occurring in `t` (0 if none). -/
def cstBound : FTerm → ℕ
  | .var _ => 0
  | .cst d => d + 1
  | .func _ args => args.foldl (fun m t => max m (cstBound t)) 0

/-- Replace constant `c` with variable `y` inside `t`. -/
def replCst (c y : ℕ) : FTerm → FTerm
  | .var z => .var z
  | .cst d => if d = c then .var y else .cst d
  | .func f args => .func f (args.map (replCst c y))

/-- Maximum variable index + 1 occurring in `t`. -/
def varBound : FTerm → ℕ
  | .var z => z + 1
  | .cst _ => 0
  | .func _ args => args.foldl (fun m t => max m (varBound t)) 0

/-- Is `t` well-formed for signature `s` (all function indices valid and arities match)? -/
def wf (s : Sig) : FTerm → Bool
  | .var _ => true
  | .cst _ => true
  | .func f args =>
      match s.fArity[f]? with
      | some k => (args.length == k) && args.all (wf s)
      | none => false

/-- Is `t` closed (no variables)? -/
def isClosed : FTerm → Bool
  | .var _ => false
  | .cst _ => true
  | .func _ args => args.all isClosed

/-- Is `t` pure (no Henkin constants)? -/
def isPure : FTerm → Bool
  | .var _ => true
  | .cst _ => false
  | .func _ args => args.all isPure

end FTerm

namespace FForm

def beq : FForm → FForm → Bool
  | .falsum, .falsum => true
  | .equal a b, .equal c d => FTerm.beq a c && FTerm.beq b d
  | .rel r xs, .rel r' ys => (r == r') && FTerm.beqList xs ys
  | .imp p q, .imp p' q' => beq p p' && beq q q'
  | .all x p, .all y q => (x == y) && beq p q
  | _, _ => false

lemma beq_eq_true : ∀ (p q : FForm), beq p q = true ↔ p = q
  | .falsum, .falsum => by simp [beq]
  | .equal a b, .equal c d => by
      simp [beq, FTerm.beq_eq_true]
  | .rel r xs, .rel r' ys => by
      simp [beq, FTerm.beqList_eq_true]
  | .imp p q, .imp p' q' => by
      simp [beq, beq_eq_true p p', beq_eq_true q q']
  | .all x p, .all y q => by
      simp [beq, beq_eq_true p q]
  | .falsum, .equal _ _ => by simp [beq]
  | .falsum, .rel _ _ => by simp [beq]
  | .falsum, .imp _ _ => by simp [beq]
  | .falsum, .all _ _ => by simp [beq]
  | .equal _ _, .falsum => by simp [beq]
  | .equal _ _, .rel _ _ => by simp [beq]
  | .equal _ _, .imp _ _ => by simp [beq]
  | .equal _ _, .all _ _ => by simp [beq]
  | .rel _ _, .falsum => by simp [beq]
  | .rel _ _, .equal _ _ => by simp [beq]
  | .rel _ _, .imp _ _ => by simp [beq]
  | .rel _ _, .all _ _ => by simp [beq]
  | .imp _ _, .falsum => by simp [beq]
  | .imp _ _, .equal _ _ => by simp [beq]
  | .imp _ _, .rel _ _ => by simp [beq]
  | .imp _ _, .all _ _ => by simp [beq]
  | .all _ _, .falsum => by simp [beq]
  | .all _ _, .equal _ _ => by simp [beq]
  | .all _ _, .rel _ _ => by simp [beq]
  | .all _ _, .imp _ _ => by simp [beq]

instance : DecidableEq FForm := fun p q =>
  if h : beq p q = true then isTrue ((beq_eq_true p q).mp h)
  else isFalse (fun heq => h ((beq_eq_true p q).mpr heq))

def not (p : FForm) : FForm := .imp p .falsum

/-- Does `x` occur free in `p`? -/
def isFree (x : ℕ) : FForm → Bool
  | .falsum => false
  | .equal t₁ t₂ => t₁.hasVar x || t₂.hasVar x
  | .rel _ args => args.any (fun t => t.hasVar x)
  | .imp p q => isFree x p || isFree x q
  | .all y p => (y != x) && isFree x p

/-- Is `p` a sentence (no free variables)? -/
def isSent (p : FForm) : Prop := ∀ x, isFree x p = false

/-- Substitute `u` for free occurrences of `x` in `p`. -/
def subst (x : ℕ) (u : FTerm) : FForm → FForm
  | .falsum => .falsum
  | .equal t₁ t₂ => .equal (t₁.subst x u) (t₂.subst x u)
  | .rel r args => .rel r (args.map (fun t => t.subst x u))
  | .imp p q => .imp (p.subst x u) (q.subst x u)
  | .all y p => if y = x then .all y p else .all y (p.subst x u)

/-- Is `u` free for `x` in `p` (no variable of `u` gets captured by a binder)? -/
def freeFor (x : ℕ) (u : FTerm) : FForm → Bool
  | .falsum => true
  | .equal _ _ => true
  | .rel _ _ => true
  | .imp p q => freeFor x u p && freeFor x u q
  | .all y p =>
      if y = x then true
      else if u.hasVar y then !(isFree x p)
      else freeFor x u p

/-- Does Henkin constant `c` occur in `p`? -/
def hasCst (c : ℕ) : FForm → Bool
  | .falsum => false
  | .equal t₁ t₂ => t₁.hasCst c || t₂.hasCst c
  | .rel _ args => args.any (fun t => t.hasCst c)
  | .imp p q => hasCst c p || hasCst c q
  | .all _ p => hasCst c p

/-- Replace constant `c` with variable `y` throughout `p`. -/
def replCst (c y : ℕ) : FForm → FForm
  | .falsum => .falsum
  | .equal t₁ t₂ => .equal (t₁.replCst c y) (t₂.replCst c y)
  | .rel r args => .rel r (args.map (FTerm.replCst c y))
  | .imp p q => .imp (p.replCst c y) (q.replCst c y)
  | .all z p => .all z (p.replCst c y)

/-- Maximum variable index + 1 occurring anywhere in `p` (free or bound). -/
def varBound : FForm → ℕ
  | .falsum => 0
  | .equal t₁ t₂ => max t₁.varBound t₂.varBound
  | .rel _ args => args.foldl (fun m t => max m t.varBound) 0
  | .imp p q => max p.varBound q.varBound
  | .all z p => max (z + 1) p.varBound

/-- Maximum constant index + 1 occurring anywhere in `p`. -/
def cstBound : FForm → ℕ
  | .falsum => 0
  | .equal t₁ t₂ => max t₁.cstBound t₂.cstBound
  | .rel _ args => args.foldl (fun m t => max m t.cstBound) 0
  | .imp p q => max p.cstBound q.cstBound
  | .all _ p => p.cstBound

/-- Is `p` well-formed for signature `s`? -/
def wf (s : Sig) : FForm → Bool
  | .falsum => true
  | .equal t₁ t₂ => t₁.wf s && t₂.wf s
  | .rel r args =>
      match s.rArity[r]? with
      | some k => (args.length == k) && args.all (FTerm.wf s)
      | none => false
  | .imp p q => p.wf s && q.wf s
  | .all _ p => p.wf s

/-- Is `p` pure (no Henkin constants)? -/
def isPure : FForm → Bool
  | .falsum => true
  | .equal t₁ t₂ => t₁.isPure && t₂.isPure
  | .rel _ args => args.all FTerm.isPure
  | .imp p q => p.isPure && q.isPure
  | .all _ p => p.isPure

end FForm

/-- A structure interpreting `Sig` (including interpretations for Henkin constants `ℕ`). -/
structure FStruct (s : Sig) where
  carrier : Type
  funMap : ℕ → List carrier → carrier
  relMap : ℕ → List carrier → Prop
  cstMap : ℕ → carrier

/-- Term evaluation in `M : FStruct s` under variable assignment `ρ`. -/
def FTerm.eval {s : Sig} (M : FStruct s) (ρ : ℕ → M.carrier) : FTerm → M.carrier
  | .var x => ρ x
  | .cst c => M.cstMap c
  | .func f args => M.funMap f (args.map (eval M ρ))

/-- Formula satisfaction in `M : FStruct s` under variable assignment `ρ`. -/
def FForm.sat {s : Sig} (M : FStruct s) (ρ : ℕ → M.carrier) : FForm → Prop
  | .falsum => False
  | .equal t₁ t₂ => t₁.eval M ρ = t₂.eval M ρ
  | .rel r args => M.relMap r (args.map (FTerm.eval M ρ))
  | .imp p q => p.sat M ρ → q.sat M ρ
  | .all x p => ∀ a : M.carrier, p.sat M (Function.update ρ x a)

/-- First-order Hilbert axiom schemas with equality. -/
inductive IsAxiom : FForm → Prop where
  | propK (p q : FForm) : IsAxiom (.imp p (.imp q p))
  | propS (p q r : FForm) : IsAxiom (.imp (.imp p (.imp q r)) (.imp (.imp p q) (.imp p r)))
  | dne (p : FForm) : IsAxiom (.imp p.not.not p)
  | allElim (x : ℕ) (p : FForm) (t : FTerm) :
      p.freeFor x t = true → IsAxiom (.imp (.all x p) (p.subst x t))
  | allDist (x : ℕ) (p q : FForm) :
      IsAxiom (.imp (.all x (.imp p q)) (.imp (.all x p) (.all x q)))
  | allVac (x : ℕ) (p : FForm) :
      p.isFree x = false → IsAxiom (.imp p (.all x p))
  | eqRefl (t : FTerm) : IsAxiom (.equal t t)
  | eqSubst (x : ℕ) (p : FForm) (t₁ t₂ : FTerm) :
      p.freeFor x t₁ = true → p.freeFor x t₂ = true →
      IsAxiom (.imp (.equal t₁ t₂) (.imp (p.subst x t₁) (p.subst x t₂)))

/-- Hilbert derivability from a set of hypotheses `Γ`. -/
inductive Prov (Γ : Set FForm) : FForm → Prop where
  | hyp {p : FForm} : p ∈ Γ → Prov Γ p
  | ax {p : FForm} : IsAxiom p → Prov Γ p
  | mp {p q : FForm} : Prov Γ (.imp p q) → Prov Γ p → Prov Γ q
  | gen {x : ℕ} {p : FForm} :
      (∀ q ∈ Γ, q.isFree x = false) → Prov Γ p → Prov Γ (.all x p)

end H1Proof

namespace H1Proof

section SubstLemmas

variable {s : Sig} (M : FStruct s)

lemma FTerm.eval_congr (ρ₁ ρ₂ : ℕ → M.carrier) (t : FTerm)
    (h : ∀ x, t.hasVar x = true → ρ₁ x = ρ₂ x) : t.eval M ρ₁ = t.eval M ρ₂ := by
  cases t with
  | var x => simp [FTerm.eval]; exact h x (by simp [FTerm.hasVar])
  | cst _ => simp [FTerm.eval]
  | func f args =>
      simp only [FTerm.eval]
      congr 1
      apply List.map_congr_left
      intro t' ht'
      exact FTerm.eval_congr ρ₁ ρ₂ t' fun x hx =>
        h x (by
          simp only [FTerm.hasVar, List.any_eq_true]
          exact ⟨t', ht', hx⟩)

lemma FTerm.eval_subst (ρ : ℕ → M.carrier) (x : ℕ) (u t : FTerm) :
    (t.subst x u).eval M ρ = t.eval M (Function.update ρ x (u.eval M ρ)) := by
  cases t with
  | var y =>
      simp only [FTerm.subst]
      by_cases hy : y = x
      · subst hy; simp [FTerm.eval]
      · simp [hy, FTerm.eval]
  | cst _ => simp [FTerm.subst, FTerm.eval]
  | func f args =>
      simp only [FTerm.subst, FTerm.eval, List.map_map]
      congr 1
      apply List.map_congr_left
      intro t' _
      exact FTerm.eval_subst ρ x u t'

lemma FForm.sat_congr :
    ∀ (p : FForm) (ρ₁ ρ₂ : ℕ → M.carrier),
      (∀ x, p.isFree x = true → ρ₁ x = ρ₂ x) → (p.sat M ρ₁ ↔ p.sat M ρ₂)
  | .falsum, _, _, _ => Iff.rfl
  | .equal t₁ t₂, ρ₁, ρ₂, h => by
      simp only [FForm.sat]
      rw [FTerm.eval_congr M ρ₁ ρ₂ t₁ (fun x hx => h x (by simp [FForm.isFree, hx])),
          FTerm.eval_congr M ρ₁ ρ₂ t₂ (fun x hx => h x (by simp [FForm.isFree, hx]))]
  | .rel r args, ρ₁, ρ₂, h => by
      simp only [FForm.sat]
      have hmap : args.map (FTerm.eval M ρ₁) = args.map (FTerm.eval M ρ₂) := by
        apply List.map_congr_left
        intro t ht
        exact FTerm.eval_congr M ρ₁ ρ₂ t fun x hx =>
          h x (by
            simp only [FForm.isFree, List.any_eq_true]
            exact ⟨t, ht, hx⟩)
      rw [hmap]
  | .imp p q, ρ₁, ρ₂, h => by
      simp only [FForm.sat]
      rw [FForm.sat_congr p ρ₁ ρ₂ (fun x hx => h x (by simp [FForm.isFree, hx])),
          FForm.sat_congr q ρ₁ ρ₂ (fun x hx => h x (by simp [FForm.isFree, hx]))]
  | .all y p, ρ₁, ρ₂, h => by
      simp only [FForm.sat]
      constructor <;> intro ha a
      · have hsub : (p.sat M (Function.update ρ₁ y a) ↔ p.sat M (Function.update ρ₂ y a)) :=
          FForm.sat_congr p _ _ fun x hx => by
            by_cases hxy : x = y
            · subst hxy; simp
            · simp only [Function.update_of_ne hxy]
              exact h x (by simp [FForm.isFree, Ne.symm hxy, hx])
        exact hsub.mp (ha a)
      · have hsub : (p.sat M (Function.update ρ₁ y a) ↔ p.sat M (Function.update ρ₂ y a)) :=
          FForm.sat_congr p _ _ fun x hx => by
            by_cases hxy : x = y
            · subst hxy; simp
            · simp only [Function.update_of_ne hxy]
              exact h x (by simp [FForm.isFree, Ne.symm hxy, hx])
        exact hsub.mpr (ha a)

lemma FTerm.subst_eq_self_of_not_hasVar (x : ℕ) (u t : FTerm)
    (h : t.hasVar x = false) : t.subst x u = t := by
  cases t with
  | var y =>
      simp only [FTerm.hasVar, beq_eq_false_iff_ne] at h
      simp [FTerm.subst, h]
  | cst _ => simp [FTerm.subst]
  | func f args =>
      simp only [FTerm.hasVar, List.any_eq_false] at h
      simp only [FTerm.subst]
      congr 1
      have : args.map (fun t => t.subst x u) = args.map id := by
        apply List.map_congr_left
        intro t' ht'
        exact FTerm.subst_eq_self_of_not_hasVar x u t' (Bool.eq_false_iff.mpr (h t' ht'))
      simpa using this

lemma FForm.subst_eq_self_of_not_free (x : ℕ) (u : FTerm) :
    ∀ (p : FForm), p.isFree x = false → p.subst x u = p
  | .falsum, _ => rfl
  | .equal t₁ t₂, h => by
      simp only [FForm.isFree, Bool.or_eq_false_iff] at h
      simp [FForm.subst, FTerm.subst_eq_self_of_not_hasVar x u t₁ h.1,
        FTerm.subst_eq_self_of_not_hasVar x u t₂ h.2]
  | .rel r args, h => by
      simp only [FForm.isFree, List.any_eq_false] at h
      simp only [FForm.subst]
      congr 1
      have : args.map (fun t => t.subst x u) = args.map id := by
        apply List.map_congr_left
        intro t ht
        exact FTerm.subst_eq_self_of_not_hasVar x u t (Bool.eq_false_iff.mpr (h t ht))
      simpa using this
  | .imp p q, h => by
      simp only [FForm.isFree, Bool.or_eq_false_iff] at h
      simp [FForm.subst, FForm.subst_eq_self_of_not_free x u p h.1,
        FForm.subst_eq_self_of_not_free x u q h.2]
  | .all y p, h => by
      simp only [FForm.isFree, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at h
      by_cases hyx : y = x
      · simp [FForm.subst, hyx]
      · simp only [FForm.subst, hyx, ite_false]
        have hp : p.isFree x = false := h.resolve_left hyx
        rw [FForm.subst_eq_self_of_not_free x u p hp]

lemma FForm.sat_subst (x : ℕ) (u : FTerm) :
    ∀ (p : FForm) (ρ : ℕ → M.carrier),
      p.freeFor x u = true →
      ((p.subst x u).sat M ρ ↔ p.sat M (Function.update ρ x (u.eval M ρ)))
  | .falsum, _, _ => Iff.rfl
  | .equal t₁ t₂, ρ, _ => by
      simp only [FForm.subst, FForm.sat, FTerm.eval_subst]
  | .rel r args, ρ, _ => by
      simp only [FForm.subst, FForm.sat, List.map_map]
      have hmap : args.map ((FTerm.eval M ρ) ∘ fun t => t.subst x u) =
          args.map (FTerm.eval M (Function.update ρ x (u.eval M ρ))) := by
        apply List.map_congr_left
        intro t _
        exact FTerm.eval_subst M ρ x u t
      rw [hmap]
  | .imp p q, ρ, hff => by
      simp only [FForm.freeFor, Bool.and_eq_true] at hff
      simp only [FForm.subst, FForm.sat]
      rw [FForm.sat_subst x u p ρ hff.1, FForm.sat_subst x u q ρ hff.2]
  | .all y p, ρ, hff => by
      simp only [FForm.freeFor] at hff
      by_cases hyx : y = x
      · subst hyx
        simp only [FForm.subst, ite_true, FForm.sat]
        constructor <;> intro ha a <;> simpa [Function.update_idem] using ha a
      · simp only [hyx, ite_false] at hff
        simp only [FForm.subst, hyx, ite_false, FForm.sat]
        by_cases hvy : u.hasVar y = true
        · simp only [hvy, ite_true, Bool.not_eq_true'] at hff
          rw [FForm.subst_eq_self_of_not_free x u p hff]
          constructor <;> intro ha a
          · exact (FForm.sat_congr M p _ _ fun z hz => by
              by_cases hzx : z = x
              · subst hzx; rw [hff] at hz; simp at hz
              · by_cases hzy : z = y
                · subst hzy; simp
                · simp [Function.update_of_ne hzx, Function.update_of_ne hzy]).mp (ha a)
          · exact (FForm.sat_congr M p _ _ fun z hz => by
              by_cases hzx : z = x
              · subst hzx; rw [hff] at hz; simp at hz
              · by_cases hzy : z = y
                · subst hzy; simp
                · simp [Function.update_of_ne hzx, Function.update_of_ne hzy]).mpr (ha a)
        · simp only [hvy] at hff
          constructor <;> intro ha a
          · have h1 := (FForm.sat_subst x u p (Function.update ρ y a) hff).mp (ha a)
            have heval : u.eval M (Function.update ρ y a) = u.eval M ρ :=
              FTerm.eval_congr M _ _ u fun z hz => by
                by_cases hzy : z = y
                · subst hzy; rw [hz] at hvy; simp at hvy
                · simp [Function.update_of_ne hzy]
            rw [heval] at h1
            exact (FForm.sat_congr M p _ _ fun z _ => by
              by_cases hzx : z = x
              · subst hzx; simp [Function.update_of_ne (Ne.symm hyx)]
              · by_cases hzy : z = y
                · subst hzy; simp [Function.update_of_ne hzx]
                · simp [Function.update_of_ne hzx, Function.update_of_ne hzy]).mp h1
          · have heval : u.eval M (Function.update ρ y a) = u.eval M ρ :=
              FTerm.eval_congr M _ _ u fun z hz => by
                by_cases hzy : z = y
                · subst hzy; rw [hz] at hvy; simp at hvy
                · simp [Function.update_of_ne hzy]
            apply (FForm.sat_subst x u p (Function.update ρ y a) hff).mpr
            rw [heval]
            exact (FForm.sat_congr M p _ _ fun z _ => by
              by_cases hzx : z = x
              · subst hzx; simp [Function.update_of_ne (Ne.symm hyx)]
              · by_cases hzy : z = y
                · subst hzy; simp [Function.update_of_ne hzx]
                · simp [Function.update_of_ne hzx, Function.update_of_ne hzy]).mpr (ha a)

end SubstLemmas

end H1Proof

namespace H1Proof

section SoundAndDeduct

lemma IsAxiom.sound {s : Sig} (M : FStruct s) {p : FForm} (h : IsAxiom p)
    (ρ : ℕ → M.carrier) : p.sat M ρ := by
  cases h with
  | propK p q =>
      intro hp _; exact hp
  | propS p q r =>
      intro hpqr hpq hp; exact hpqr hp (hpq hp)
  | dne p =>
      intro hn; by_contra hnp; exact hn hnp
  | allElim x p t hff =>
      intro hall
      exact (FForm.sat_subst M x t p ρ hff).mpr (hall (t.eval M ρ))
  | allDist x p q =>
      intro hpq hp a; exact hpq a (hp a)
  | allVac x p hnf =>
      intro hp a
      exact (FForm.sat_congr M p ρ (Function.update ρ x a) fun z hz => by
        by_cases hzx : z = x
        · subst hzx; rw [hnf] at hz; simp at hz
        · simp [Function.update_of_ne hzx]).mp hp
  | eqRefl t =>
      exact rfl
  | eqSubst x p t₁ t₂ h1 h2 =>
      intro heq hp1
      have h1' := (FForm.sat_subst M x t₁ p ρ h1).mp hp1
      apply (FForm.sat_subst M x t₂ p ρ h2).mpr
      rwa [heq] at h1'

lemma Prov.sound {s : Sig} (M : FStruct s) {Γ : Set FForm} {p : FForm}
    (h : Prov Γ p) (hΓ : ∀ q ∈ Γ, ∀ ρ : ℕ → M.carrier, q.sat M ρ)
    (ρ : ℕ → M.carrier) : p.sat M ρ := by
  induction h generalizing ρ with
  | hyp hp => exact hΓ _ hp ρ
  | ax ha => exact ha.sound M ρ
  | mp _ _ ih1 ih2 => exact ih1 ρ (ih2 ρ)
  | gen _ _ ih => intro a; exact ih (Function.update ρ _ a)

lemma Prov.mono {Γ Δ : Set FForm} {p : FForm} (hsub : Γ ⊆ Δ)
    (hΔ : ∀ q ∈ Δ, q.isSent) (h : Prov Γ p) : Prov Δ p := by
  induction h with
  | hyp hp => exact .hyp (hsub hp)
  | ax ha => exact .ax ha
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | gen _ _ ih => exact .gen (fun q hq => hΔ q hq _) ih

lemma Prov.imp_self (Γ : Set FForm) (p : FForm) : Prov Γ (.imp p p) :=
  .mp (.mp (.ax (.propS p (.imp p p) p)) (.ax (.propK p (.imp p p)))) (.ax (.propK p p))

lemma Prov.deduct {Γ : Set FForm} {p q : FForm} (hp : p.isSent)
    (h : Prov (insert p Γ) q) : Prov Γ (.imp p q) := by
  induction h with
  | @hyp r hr =>
      rcases hr with rfl | hr
      · exact Prov.imp_self Γ r
      · exact .mp (.ax (.propK r p)) (.hyp hr)
  | ax ha =>
      exact .mp (.ax (.propK _ p)) (.ax ha)
  | mp _ _ ih1 ih2 =>
      exact .mp (.mp (.ax (.propS p _ _)) ih1) ih2
  | @gen x r hnf _ ih =>
      have hnfΓ : ∀ s ∈ Γ, s.isFree x = false := fun s hs => hnf s (Or.inr hs)
      have h1 : Prov Γ (.all x (.imp p r)) := .gen hnfΓ ih
      have h2 : Prov Γ (.imp (.all x p) (.all x r)) := .mp (.ax (.allDist x p r)) h1
      have h3 : Prov Γ (.imp p (.all x p)) := .ax (.allVac x p (hp x))
      -- compose h3 and h2: p → all x p → all x r
      exact .mp (.mp (.ax (.propS p (.all x p) (.all x r)))
        (.mp (.ax (.propK _ p)) h2)) h3

lemma Prov.syll {Γ : Set FForm} {p q r : FForm}
    (hpq : Prov Γ (.imp p q)) (hqr : Prov Γ (.imp q r)) : Prov Γ (.imp p r) :=
  .mp (.mp (.ax (.propS p q r)) (.mp (.ax (.propK (.imp q r) p)) hqr)) hpq

lemma Prov.exFalso {Γ : Set FForm} {p : FForm} (h : Prov Γ .falsum) : Prov Γ p :=
  .mp (.ax (.dne p)) (.mp (.ax (.propK .falsum p.not)) h)

lemma Prov.of_not_not {Γ : Set FForm} {p : FForm} (h : Prov Γ p.not.not) : Prov Γ p :=
  .mp (.ax (.dne p)) h

lemma Prov.not_of_imp_falsum {Γ : Set FForm} {p : FForm} (h : Prov Γ (.imp p .falsum)) :
    Prov Γ p.not := h

lemma Prov.all_intro_sent {Γ : Set FForm} {x : ℕ} {p : FForm}
    (hΓ : ∀ q ∈ Γ, q.isSent) (h : Prov Γ p) : Prov Γ (.all x p) :=
  .gen (fun q hq => hΓ q hq x) h

lemma foldl_max_ge_init : ∀ (xs : List ℕ) (m : ℕ), m ≤ xs.foldl max m
  | [], _ => le_rfl
  | x :: xs, m => le_trans (le_max_left m x) (foldl_max_ge_init xs (max m x))

lemma foldl_max_ge_mem : ∀ (xs : List ℕ) (m : ℕ) {a : ℕ}, a ∈ xs → a ≤ xs.foldl max m
  | [], _, _, h => by cases h
  | x :: xs, m, a, h => by
      rcases List.mem_cons.mp h with rfl | h'
      · exact le_trans (le_max_right m a) (foldl_max_ge_init xs (max m a))
      · exact foldl_max_ge_mem xs (max m x) h'

lemma foldl_map_max_ge_init {α : Type} (f : α → ℕ) :
    ∀ (xs : List α) (m : ℕ), m ≤ xs.foldl (fun acc t => max acc (f t)) m
  | [], _ => le_rfl
  | x :: xs, m => le_trans (le_max_left m (f x)) (foldl_map_max_ge_init f xs (max m (f x)))

lemma foldl_map_max_ge_mem {α : Type} (f : α → ℕ) :
    ∀ (xs : List α) (m : ℕ) {a : α}, a ∈ xs → f a ≤ xs.foldl (fun acc t => max acc (f t)) m
  | [], _, _, h => by cases h
  | x :: xs, m, a, h => by
      rcases List.mem_cons.mp h with rfl | h'
      · exact le_trans (le_max_right m (f a)) (foldl_map_max_ge_init f xs (max m (f a)))
      · exact foldl_map_max_ge_mem f xs (max m (f x)) h'

lemma FTerm.hasVar_eq_false_of_varBound_le (t : FTerm) {x : ℕ} (hx : t.varBound ≤ x) :
    t.hasVar x = false := by
  cases t with
  | var y =>
      simp only [FTerm.varBound] at hx
      simp only [FTerm.hasVar, beq_eq_false_iff_ne]
      omega
  | cst _ => simp [FTerm.hasVar]
  | func f args =>
      simp only [FTerm.varBound] at hx
      simp only [FTerm.hasVar, List.any_eq_false]
      intro t' ht'
      have htb : t'.varBound ≤ x := le_trans (foldl_map_max_ge_mem FTerm.varBound args 0 ht') hx
      simp [FTerm.hasVar_eq_false_of_varBound_le t' htb]

lemma FTerm.hasCst_eq_false_of_cstBound_le (t : FTerm) {c : ℕ} (hc : t.cstBound ≤ c) :
    t.hasCst c = false := by
  cases t with
  | var _ => simp [FTerm.hasCst]
  | cst d =>
      simp only [FTerm.cstBound] at hc
      simp only [FTerm.hasCst, beq_eq_false_iff_ne]
      omega
  | func f args =>
      simp only [FTerm.cstBound] at hc
      simp only [FTerm.hasCst, List.any_eq_false]
      intro t' ht'
      have htb : t'.cstBound ≤ c := le_trans (foldl_map_max_ge_mem FTerm.cstBound args 0 ht') hc
      simp [FTerm.hasCst_eq_false_of_cstBound_le t' htb]

lemma FForm.isFree_eq_false_of_varBound_le :
    ∀ (p : FForm) {x : ℕ}, p.varBound ≤ x → p.isFree x = false
  | .falsum, _, _ => rfl
  | .equal t₁ t₂, x, hx => by
      simp only [FForm.varBound, max_le_iff] at hx
      simp [FForm.isFree, FTerm.hasVar_eq_false_of_varBound_le t₁ hx.1,
        FTerm.hasVar_eq_false_of_varBound_le t₂ hx.2]
  | .rel r args, x, hx => by
      simp only [FForm.varBound] at hx
      simp only [FForm.isFree, List.any_eq_false]
      intro t ht
      have htb : t.varBound ≤ x := le_trans (foldl_map_max_ge_mem FTerm.varBound args 0 ht) hx
      simp [FTerm.hasVar_eq_false_of_varBound_le t htb]
  | .imp p q, x, hx => by
      simp only [FForm.varBound, max_le_iff] at hx
      simp [FForm.isFree, FForm.isFree_eq_false_of_varBound_le p hx.1,
        FForm.isFree_eq_false_of_varBound_le q hx.2]
  | .all z p, x, hx => by
      simp only [FForm.varBound, max_le_iff] at hx
      simp [FForm.isFree, FForm.isFree_eq_false_of_varBound_le p hx.2]

lemma FForm.hasCst_eq_false_of_cstBound_le :
    ∀ (p : FForm) {c : ℕ}, p.cstBound ≤ c → p.hasCst c = false
  | .falsum, _, _ => rfl
  | .equal t₁ t₂, c, hc => by
      simp only [FForm.cstBound, max_le_iff] at hc
      simp [FForm.hasCst, FTerm.hasCst_eq_false_of_cstBound_le t₁ hc.1,
        FTerm.hasCst_eq_false_of_cstBound_le t₂ hc.2]
  | .rel r args, c, hc => by
      simp only [FForm.cstBound] at hc
      simp only [FForm.hasCst, List.any_eq_false]
      intro t ht
      have htb : t.cstBound ≤ c := le_trans (foldl_map_max_ge_mem FTerm.cstBound args 0 ht) hc
      simp [FTerm.hasCst_eq_false_of_cstBound_le t htb]
  | .imp p q, c, hc => by
      simp only [FForm.cstBound, max_le_iff] at hc
      simp [FForm.hasCst, FForm.hasCst_eq_false_of_cstBound_le p hc.1,
        FForm.hasCst_eq_false_of_cstBound_le q hc.2]
  | .all _ p, c, hc => FForm.hasCst_eq_false_of_cstBound_le p hc

lemma Prov.eq_symm {Γ : Set FForm} (t₁ t₂ : FTerm) :
    Prov Γ (.imp (.equal t₁ t₂) (.equal t₂ t₁)) := by
  let x := max t₁.varBound t₂.varBound
  have h1 : t₁.hasVar x = false :=
    FTerm.hasVar_eq_false_of_varBound_le t₁ (le_max_left _ _)
  let p := FForm.equal (.var x) t₁
  have hff1 : p.freeFor x t₁ = true := by simp [p, FForm.freeFor]
  have hff2 : p.freeFor x t₂ = true := by simp [p, FForm.freeFor]
  have hs1 : p.subst x t₁ = .equal t₁ t₁ := by
    change FForm.equal ((FTerm.var x).subst x t₁) (t₁.subst x t₁) = _
    simp [FTerm.subst, FTerm.subst_eq_self_of_not_hasVar x t₁ t₁ h1]
  have hs2 : p.subst x t₂ = .equal t₂ t₁ := by
    change FForm.equal ((FTerm.var x).subst x t₂) (t₁.subst x t₂) = _
    simp [FTerm.subst, FTerm.subst_eq_self_of_not_hasVar x t₂ t₁ h1]
  have hax : Prov Γ (.imp (.equal t₁ t₂) (.imp (p.subst x t₁) (p.subst x t₂))) :=
    .ax (.eqSubst x p t₁ t₂ hff1 hff2)
  rw [hs1, hs2] at hax
  -- apply eqRefl t₁ to the inner hypothesis
  have hrefl : Prov Γ (.equal t₁ t₁) := .ax (.eqRefl t₁)
  exact .mp (.mp (.ax (.propS (.equal t₁ t₂) (.equal t₁ t₁) (.equal t₂ t₁))) hax)
    (.mp (.ax (.propK (.equal t₁ t₁) (.equal t₁ t₂))) hrefl)

end SoundAndDeduct

end H1Proof

namespace H1Proof

section EqAndHenkin

/-- `Prov.swap` helper: from `Γ ⊢ p → q → r`, derive `Γ ⊢ q → p → r`. -/
lemma Prov.swap {Γ : Set FForm} {p q r : FForm}
    (h : Prov Γ (.imp p (.imp q r))) : Prov Γ (.imp q (.imp p r)) :=
  .mp (.mp (.ax (.propS q (.imp p q) (.imp p r)))
    (.mp (.ax (.propK (.imp (.imp p q) (.imp p r)) q))
      (.mp (.ax (.propS p q r)) h)))
    (.ax (.propK q p))

/-- Transitivity of equality in `Prov`. -/
lemma Prov.eq_trans {Γ : Set FForm} (t₁ t₂ t₃ : FTerm) :
    Prov Γ (.imp (.equal t₁ t₂) (.imp (.equal t₂ t₃) (.equal t₁ t₃))) := by
  let x := max t₁.varBound (max t₂.varBound t₃.varBound)
  have h1 : t₁.hasVar x = false :=
    FTerm.hasVar_eq_false_of_varBound_le t₁ (le_max_left _ _)
  let p := FForm.equal t₁ (.var x)
  have hff2 : p.freeFor x t₂ = true := by simp [p, FForm.freeFor]
  have hff3 : p.freeFor x t₃ = true := by simp [p, FForm.freeFor]
  have hs2 : p.subst x t₂ = .equal t₁ t₂ := by
    change FForm.equal (t₁.subst x t₂) ((FTerm.var x).subst x t₂) = _
    simp [FTerm.subst, FTerm.subst_eq_self_of_not_hasVar x t₂ t₁ h1]
  have hs3 : p.subst x t₃ = .equal t₁ t₃ := by
    change FForm.equal (t₁.subst x t₃) ((FTerm.var x).subst x t₃) = _
    simp [FTerm.subst, FTerm.subst_eq_self_of_not_hasVar x t₃ t₁ h1]
  have hax : Prov Γ (.imp (.equal t₂ t₃) (.imp (.equal t₁ t₂) (.equal t₁ t₃))) := by
    have := Prov.ax (Γ := Γ) (.eqSubst x p t₂ t₃ hff2 hff3)
    rwa [hs2, hs3] at this
  exact Prov.swap hax

/-- Closed terms have no variables. -/
lemma FTerm.hasVar_eq_false_of_isClosed {t : FTerm} (ht : t.isClosed = true) (x : ℕ) :
    t.hasVar x = false := by
  cases t with
  | var _ => simp [FTerm.isClosed] at ht
  | cst _ => simp [FTerm.hasVar]
  | func _ args =>
      simp only [FTerm.isClosed, List.all_eq_true] at ht
      simp only [FTerm.hasVar, List.any_eq_false]
      intro t' ht'
      simp [FTerm.hasVar_eq_false_of_isClosed (ht t' ht') x]

/-- Substituting closed terms has `freeFor = true`. -/
lemma FForm.freeFor_of_isClosed {x : ℕ} {u : FTerm} (hu : u.isClosed = true) :
    ∀ p : FForm, p.freeFor x u = true
  | .falsum => rfl
  | .equal _ _ => rfl
  | .rel _ _ => rfl
  | .imp p q => by
      simp [FForm.freeFor, FForm.freeFor_of_isClosed hu p, FForm.freeFor_of_isClosed hu q]
  | .all y p => by
      simp [FForm.freeFor, FTerm.hasVar_eq_false_of_isClosed hu y,
        FForm.freeFor_of_isClosed hu p]

/-- A closed term is invariant under substitution. -/
lemma FTerm.subst_of_isClosed {t : FTerm} (ht : t.isClosed = true) (x : ℕ) (u : FTerm) :
    t.subst x u = t :=
  FTerm.subst_eq_self_of_not_hasVar x u t (FTerm.hasVar_eq_false_of_isClosed ht x)

/-- Congruence for function application on closed term lists in `Prov`. -/
lemma Prov.eq_func_list {Γ : Set FForm} (f : ℕ) :
    ∀ (xs ys : List FTerm),
      (∀ t ∈ xs, t.isClosed = true) →
      (∀ t ∈ ys, t.isClosed = true) →
      List.Forall₂ (fun a b => Prov Γ (.equal a b)) xs ys →
      Prov Γ (.equal (.func f xs) (.func f ys)) := by
  -- Stronger helper with fixed prefix `pref`
  have aux : ∀ (pref xs ys : List FTerm),
      (∀ t ∈ pref, t.isClosed = true) →
      (∀ t ∈ xs, t.isClosed = true) →
      (∀ t ∈ ys, t.isClosed = true) →
      List.Forall₂ (fun a b => Prov Γ (.equal a b)) xs ys →
      Prov Γ (.equal (.func f (pref ++ xs)) (.func f (pref ++ ys))) := by
    intro pref xs ys hpref hxs hys hrel
    induction hrel generalizing pref with
    | nil => exact .ax (.eqRefl (.func f (pref ++ [])))
    | @cons a b xs ys hab _ ih =>
        have ha : a.isClosed = true := hxs a (by simp)
        have hb : b.isClosed = true := hys b (by simp)
        have hstep : Prov Γ (.equal (.func f (pref ++ a :: xs)) (.func f (pref ++ b :: xs))) := by
          let p := FForm.equal (.func f (pref ++ a :: xs)) (.func f (pref ++ .var 0 :: xs))
          have hff1 : p.freeFor 0 a = true := FForm.freeFor_of_isClosed ha p
          have hff2 : p.freeFor 0 b = true := FForm.freeFor_of_isClosed hb p
          have hsub_list : ∀ (l : List FTerm), (∀ t ∈ l, t.isClosed = true) →
              ∀ u, l.map (fun t => t.subst 0 u) = l := by
            intro l hl u
            have : l.map (fun t => t.subst 0 u) = l.map id :=
              List.map_congr_left fun t ht => FTerm.subst_of_isClosed (hl t ht) 0 u
            simpa using this
          have hs1 : p.subst 0 a = .equal (.func f (pref ++ a :: xs)) (.func f (pref ++ a :: xs)) := by
            change FForm.equal (FTerm.subst (.func f (pref ++ a :: xs)) 0 a)
              (FTerm.subst (.func f (pref ++ .var 0 :: xs)) 0 a) = _
            simp only [FTerm.subst, List.map_append, List.map_cons,
              hsub_list pref hpref a, hsub_list xs (fun t ht => hxs t (by simp [ht])),
              FTerm.subst_of_isClosed ha 0 a, ite_true]
          have hs2 : p.subst 0 b = .equal (.func f (pref ++ a :: xs)) (.func f (pref ++ b :: xs)) := by
            change FForm.equal (FTerm.subst (.func f (pref ++ a :: xs)) 0 b)
              (FTerm.subst (.func f (pref ++ .var 0 :: xs)) 0 b) = _
            simp only [FTerm.subst, List.map_append, List.map_cons,
              hsub_list pref hpref b, hsub_list xs (fun t ht => hxs t (by simp [ht])),
              FTerm.subst_of_isClosed ha 0 b, ite_true]
          have hax := Prov.ax (Γ := Γ) (.eqSubst 0 p a b hff1 hff2)
          rw [hs1, hs2] at hax
          exact .mp (.mp hax hab) (.ax (.eqRefl _))
        have hrest : Prov Γ (.equal (.func f (pref ++ b :: xs)) (.func f (pref ++ b :: ys))) := by
          have := ih (pref ++ [b])
            (fun t ht => by
              simp only [List.mem_append, List.mem_singleton] at ht
              rcases ht with ht | rfl
              · exact hpref t ht
              · exact hb)
            (fun t ht => hxs t (by simp [ht]))
            (fun t ht => hys t (by simp [ht]))
          simpa [List.append_assoc] using this
        exact .mp (.mp (Prov.eq_trans _ _ _) hstep) hrest
  intro xs ys hxs hys hrel
  simpa using aux [] xs ys (fun _ h => by cases h) hxs hys hrel

/-- Congruence for relation application on closed term lists in `Prov`. -/
lemma Prov.eq_rel_list {Γ : Set FForm} (r : ℕ) :
    ∀ (xs ys : List FTerm),
      (∀ t ∈ xs, t.isClosed = true) →
      (∀ t ∈ ys, t.isClosed = true) →
      List.Forall₂ (fun a b => Prov Γ (.equal a b)) xs ys →
      Prov Γ (.imp (.rel r xs) (.rel r ys)) := by
  have aux : ∀ (pref xs ys : List FTerm),
      (∀ t ∈ pref, t.isClosed = true) →
      (∀ t ∈ xs, t.isClosed = true) →
      (∀ t ∈ ys, t.isClosed = true) →
      List.Forall₂ (fun a b => Prov Γ (.equal a b)) xs ys →
      Prov Γ (.imp (.rel r (pref ++ xs)) (.rel r (pref ++ ys))) := by
    intro pref xs ys hpref hxs hys hrel
    induction hrel generalizing pref with
    | nil => exact Prov.imp_self Γ _
    | @cons a b xs ys hab _ ih =>
        have ha : a.isClosed = true := hxs a (by simp)
        have hb : b.isClosed = true := hys b (by simp)
        have hstep : Prov Γ (.imp (.rel r (pref ++ a :: xs)) (.rel r (pref ++ b :: xs))) := by
          let p := FForm.rel r (pref ++ .var 0 :: xs)
          have hff1 : p.freeFor 0 a = true := FForm.freeFor_of_isClosed ha p
          have hff2 : p.freeFor 0 b = true := FForm.freeFor_of_isClosed hb p
          have hsub_list : ∀ (l : List FTerm), (∀ t ∈ l, t.isClosed = true) →
              ∀ u, l.map (fun t => t.subst 0 u) = l := by
            intro l hl u
            have : l.map (fun t => t.subst 0 u) = l.map id :=
              List.map_congr_left fun t ht => FTerm.subst_of_isClosed (hl t ht) 0 u
            simpa using this
          have hs1 : p.subst 0 a = .rel r (pref ++ a :: xs) := by
            simp only [p, FForm.subst, List.map_append, List.map_cons,
              hsub_list pref hpref a, hsub_list xs (fun t ht => hxs t (by simp [ht])),
              FTerm.subst, ite_true]
          have hs2 : p.subst 0 b = .rel r (pref ++ b :: xs) := by
            simp only [p, FForm.subst, List.map_append, List.map_cons,
              hsub_list pref hpref b, hsub_list xs (fun t ht => hxs t (by simp [ht])),
              FTerm.subst, ite_true]
          have hax := Prov.ax (Γ := Γ) (.eqSubst 0 p a b hff1 hff2)
          rw [hs1, hs2] at hax
          exact .mp hax hab
        have hrest : Prov Γ (.imp (.rel r (pref ++ b :: xs)) (.rel r (pref ++ b :: ys))) := by
          have := ih (pref ++ [b])
            (fun t ht => by
              simp only [List.mem_append, List.mem_singleton] at ht
              rcases ht with ht | rfl
              · exact hpref t ht
              · exact hb)
            (fun t ht => hxs t (by simp [ht]))
            (fun t ht => hys t (by simp [ht]))
          simpa [List.append_assoc] using this
        exact Prov.syll hstep hrest
  intro xs ys hxs hys hrel
  simpa using aux [] xs ys (fun _ h => by cases h) hxs hys hrel

end EqAndHenkin

end H1Proof

namespace H1Proof

section ReplCst

lemma FTerm.replCst_eq_self {t : FTerm} {c y : ℕ} (h : t.hasCst c = false) :
    t.replCst c y = t := by
  cases t with
  | var _ => simp [FTerm.replCst]
  | cst d =>
      simp only [FTerm.hasCst, beq_eq_false_iff_ne] at h
      simp [FTerm.replCst, h]
  | func f args =>
      simp only [FTerm.hasCst, List.any_eq_false] at h
      simp only [FTerm.replCst]
      congr 1
      have : args.map (FTerm.replCst c y) = args.map id :=
        List.map_congr_left fun t' ht' =>
          FTerm.replCst_eq_self (Bool.eq_false_iff.mpr (h t' ht'))
      simpa using this

lemma FForm.replCst_eq_self :
    ∀ {p : FForm} {c y : ℕ}, p.hasCst c = false → p.replCst c y = p
  | .falsum, _, _, _ => rfl
  | .equal t₁ t₂, _, _, h => by
      simp only [FForm.hasCst, Bool.or_eq_false_iff] at h
      simp [FForm.replCst, FTerm.replCst_eq_self h.1, FTerm.replCst_eq_self h.2]
  | .rel r args, c, y, h => by
      simp only [FForm.hasCst, List.any_eq_false] at h
      simp only [FForm.replCst]
      congr 1
      have : args.map (FTerm.replCst c y) = args.map id :=
        List.map_congr_left fun t' ht' =>
          FTerm.replCst_eq_self (Bool.eq_false_iff.mpr (h t' ht'))
      simpa using this
  | .imp p q, _, _, h => by
      simp only [FForm.hasCst, Bool.or_eq_false_iff] at h
      simp [FForm.replCst, FForm.replCst_eq_self h.1, FForm.replCst_eq_self h.2]
  | .all _ p, c, y, h => by
      simp only [FForm.hasCst] at h
      simp [FForm.replCst, FForm.replCst_eq_self h]

lemma FTerm.hasVar_replCst {t : FTerm} {c y x : ℕ} (hxy : x ≠ y) :
    (t.replCst c y).hasVar x = t.hasVar x := by
  cases t with
  | var z => simp [FTerm.replCst, FTerm.hasVar]
  | cst d =>
      simp only [FTerm.replCst, FTerm.hasVar]
      by_cases hd : d = c
      · simp [hd, FTerm.hasVar, Ne.symm hxy]
      · simp [hd, FTerm.hasVar]
  | func f args =>
      simp only [FTerm.replCst, FTerm.hasVar, List.any_map]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, Function.comp_apply]
      constructor
      · rintro ⟨t', ht', hv⟩; exact ⟨t', ht', by rwa [← FTerm.hasVar_replCst hxy]⟩
      · rintro ⟨t', ht', hv⟩; exact ⟨t', ht', by rwa [FTerm.hasVar_replCst hxy]⟩

lemma FForm.isFree_replCst :
    ∀ {p : FForm} {c y x : ℕ}, x ≠ y → (p.replCst c y).isFree x = p.isFree x
  | .falsum, _, _, _, _ => rfl
  | .equal t₁ t₂, _, _, _, hxy => by
      simp [FForm.replCst, FForm.isFree, FTerm.hasVar_replCst hxy]
  | .rel r args, _, _, _, hxy => by
      simp only [FForm.replCst, FForm.isFree, List.any_map]
      congr 1; funext t'
      exact FTerm.hasVar_replCst hxy
  | .imp p q, _, _, _, hxy => by
      simp [FForm.replCst, FForm.isFree, FForm.isFree_replCst hxy]
  | .all z p, _, _, _, hxy => by
      simp [FForm.replCst, FForm.isFree, FForm.isFree_replCst hxy]

lemma FTerm.subst_replCst {t u : FTerm} {x c y : ℕ} (hxy : x ≠ y) :
    (t.subst x u).replCst c y = (t.replCst c y).subst x (u.replCst c y) := by
  cases t with
  | var z =>
      simp only [FTerm.subst, FTerm.replCst]
      by_cases hz : z = x
      · simp [hz]
      · simp [hz, FTerm.replCst]
  | cst d =>
      simp only [FTerm.subst, FTerm.replCst]
      by_cases hd : d = c
      · simp [hd, FTerm.subst, Ne.symm hxy]
      · simp [hd, FTerm.subst]
  | func f args =>
      simp only [FTerm.subst, FTerm.replCst, List.map_map]
      congr 1
      apply List.map_congr_left
      intro t' _
      exact FTerm.subst_replCst hxy

lemma FForm.subst_replCst :
    ∀ {p : FForm} {u : FTerm} {x c y : ℕ}, x ≠ y →
      (p.subst x u).replCst c y = (p.replCst c y).subst x (u.replCst c y)
  | .falsum, _, _, _, _, _ => rfl
  | .equal t₁ t₂, _, _, _, _, hxy => by
      simp [FForm.subst, FForm.replCst, FTerm.subst_replCst hxy]
  | .rel r args, _, _, _, _, hxy => by
      simp only [FForm.subst, FForm.replCst, List.map_map]
      congr 1
      apply List.map_congr_left
      intro t' _
      exact FTerm.subst_replCst hxy
  | .imp p q, _, _, _, _, hxy => by
      simp [FForm.subst, FForm.replCst, FForm.subst_replCst hxy]
  | .all z p, u, x, c, y, hxy => by
      simp only [FForm.subst, FForm.replCst]
      by_cases hz : z = x
      · simp [hz, FForm.replCst]
      · simp [hz, FForm.replCst, FForm.subst, FForm.subst_replCst hxy]

lemma FForm.freeFor_replCst :
    ∀ {p : FForm} {u : FTerm} {x c y : ℕ}, x ≠ y → p.varBound ≤ y →
      p.freeFor x u = true → (p.replCst c y).freeFor x (u.replCst c y) = true
  | .falsum, _, _, _, _, _, _, _ => rfl
  | .equal _ _, _, _, _, _, _, _, _ => rfl
  | .rel _ _, _, _, _, _, _, _, _ => rfl
  | .imp p q, _, _, _, _, hxy, hy, hff => by
      simp only [FForm.varBound, max_le_iff] at hy
      simp only [FForm.freeFor, FForm.replCst, Bool.and_eq_true] at hff ⊢
      exact ⟨FForm.freeFor_replCst hxy hy.1 hff.1, FForm.freeFor_replCst hxy hy.2 hff.2⟩
  | .all z p, u, x, c, y, hxy, hy, hff => by
      simp only [FForm.varBound, max_le_iff] at hy
      have hzy : z ≠ y := by omega
      simp only [FForm.replCst, FForm.freeFor]
      simp only [FForm.freeFor] at hff
      by_cases hzx : z = x
      · simp [hzx]
      · simp only [hzx, ite_false] at hff ⊢
        rw [FTerm.hasVar_replCst hzy]
        by_cases hzv : u.hasVar z = true
        · simp only [hzv, ite_true, Bool.not_eq_true'] at hff ⊢
          rw [FForm.isFree_replCst hxy, hff]
        · simp only [hzv] at hff ⊢
          exact FForm.freeFor_replCst hxy hy.2 hff

lemma Prov.finite_support {Γ : Set FForm} {p : FForm} (hΓ : ∀ q ∈ Γ, q.isSent)
    (h : Prov Γ p) :
    ∃ Δ : Finset FForm, (Δ : Set FForm) ⊆ Γ ∧ Prov (Δ : Set FForm) p := by
  induction h with
  | @hyp q hq =>
      classical
      exact ⟨{q}, by simpa using hq, .hyp (by simp)⟩
  | ax ha =>
      exact ⟨∅, by simp, .ax ha⟩
  | mp _ _ ih1 ih2 =>
      classical
      obtain ⟨Δ₁, h1, hp1⟩ := ih1
      obtain ⟨Δ₂, h2, hp2⟩ := ih2
      have hU : (↑(Δ₁ ∪ Δ₂) : Set FForm) ⊆ Γ := by
        intro q hq
        simp only [Finset.coe_union, Set.mem_union] at hq
        exact hq.elim (fun x => h1 x) (fun x => h2 x)
      have hUsent : ∀ q ∈ (↑(Δ₁ ∪ Δ₂) : Set FForm), q.isSent := fun q hq => hΓ q (hU hq)
      exact ⟨Δ₁ ∪ Δ₂, hU,
        .mp (Prov.mono (by simp [Set.subset_def]) hUsent hp1)
            (Prov.mono (by simp [Set.subset_def]) hUsent hp2)⟩
  | @gen x r _ _ ih =>
      obtain ⟨Δ, hsub, hp⟩ := ih
      exact ⟨Δ, hsub, .gen (fun q hq => hΓ q (hsub hq) x) hp⟩

lemma IsAxiom.replCst_exists {p : FForm} (h : IsAxiom p) (c : ℕ) :
    ∃ M : ℕ, ∀ y ≥ M, IsAxiom (p.replCst c y) := by
  cases h with
  | propK p q => exact ⟨0, fun y _ => .propK _ _⟩
  | propS p q r => exact ⟨0, fun y _ => .propS _ _ _⟩
  | dne p => exact ⟨0, fun y _ => .dne _⟩
  | allElim x p t hff =>
      refine ⟨max (x + 1) p.varBound, fun y hy => ?_⟩
      have hxy : x ≠ y := by omega
      have hpy : p.varBound ≤ y := le_trans (le_max_right _ _) hy
      simp only [FForm.replCst]
      rw [FForm.subst_replCst hxy]
      exact .allElim x (p.replCst c y) (t.replCst c y) (FForm.freeFor_replCst hxy hpy hff)
  | allDist x p q => exact ⟨0, fun y _ => .allDist x _ _⟩
  | allVac x p hnf =>
      refine ⟨x + 1, fun y hy => ?_⟩
      have hxy : x ≠ y := by omega
      simp only [FForm.replCst]
      exact .allVac x (p.replCst c y) (by rwa [FForm.isFree_replCst hxy])
  | eqRefl t => exact ⟨0, fun y _ => .eqRefl _⟩
  | eqSubst x p t₁ t₂ h1 h2 =>
      refine ⟨max (x + 1) p.varBound, fun y hy => ?_⟩
      have hxy : x ≠ y := by omega
      have hpy : p.varBound ≤ y := le_trans (le_max_right _ _) hy
      simp only [FForm.replCst]
      rw [FForm.subst_replCst hxy, FForm.subst_replCst hxy]
      exact .eqSubst x (p.replCst c y) (t₁.replCst c y) (t₂.replCst c y)
        (FForm.freeFor_replCst hxy hpy h1) (FForm.freeFor_replCst hxy hpy h2)

lemma Prov.replCst_exists {Γ : Set FForm} {p : FForm} (h : Prov Γ p) (c : ℕ) :
    ∃ M : ℕ, ∀ y ≥ M, Prov (FForm.replCst c y '' Γ) (p.replCst c y) := by
  induction h with
  | hyp hp => exact ⟨0, fun y _ => .hyp ⟨_, hp, rfl⟩⟩
  | ax ha =>
      obtain ⟨M, hM⟩ := ha.replCst_exists c
      exact ⟨M, fun y hy => .ax (hM y hy)⟩
  | mp _ _ ih1 ih2 =>
      obtain ⟨M₁, h1⟩ := ih1
      obtain ⟨M₂, h2⟩ := ih2
      exact ⟨max M₁ M₂, fun y hy =>
        .mp (h1 y (le_trans (le_max_left _ _) hy)) (h2 y (le_trans (le_max_right _ _) hy))⟩
  | @gen x r hnf _ ih =>
      obtain ⟨M, hM⟩ := ih
      refine ⟨max (x + 1) M, fun y hy => ?_⟩
      have hxy : x ≠ y := by omega
      have hMy : M ≤ y := le_trans (le_max_right _ _) hy
      exact .gen (by
        rintro _ ⟨q, hq, rfl⟩
        rw [FForm.isFree_replCst hxy]
        exact hnf q hq) (hM y hMy)

lemma FTerm.subst_subst_var_cancel (x y : ℕ) :
    ∀ (t : FTerm), t.hasVar y = false → (t.subst x (.var y)).subst y (.var x) = t := by
  intro t h
  cases t with
  | var z =>
      simp only [FTerm.hasVar, beq_eq_false_iff_ne] at h
      simp only [FTerm.subst]
      by_cases hzx : z = x
      · simp [hzx, FTerm.subst]
      · simp [hzx, h, FTerm.subst]
  | cst _ => simp [FTerm.subst]
  | func f args =>
      simp only [FTerm.hasVar, List.any_eq_false] at h
      simp only [FTerm.subst, List.map_map]
      congr 1
      have : args.map ((fun t => t.subst y (.var x)) ∘ fun t => t.subst x (.var y)) = args.map id :=
        List.map_congr_left fun t' ht' =>
          FTerm.subst_subst_var_cancel x y t' (Bool.eq_false_iff.mpr (h t' ht'))
      simpa using this

lemma FTerm.subst_var_self (x : ℕ) : ∀ (t : FTerm), t.subst x (.var x) = t := by
  intro t
  cases t with
  | var z =>
      simp only [FTerm.subst]
      by_cases hzx : z = x
      · simp [hzx]
      · simp [hzx]
  | cst _ => simp [FTerm.subst]
  | func f args =>
      simp only [FTerm.subst]
      congr 1
      have : args.map (fun t => t.subst x (.var x)) = args.map id :=
        List.map_congr_left fun t' _ => FTerm.subst_var_self x t'
      simpa using this

lemma FForm.subst_var_self (x : ℕ) : ∀ (p : FForm), p.subst x (.var x) = p
  | .falsum => rfl
  | .equal t₁ t₂ => by simp [FForm.subst, FTerm.subst_var_self]
  | .rel r args => by
      simp only [FForm.subst]
      congr 1
      have : args.map (fun t => t.subst x (.var x)) = args.map id :=
        List.map_congr_left fun t' _ => FTerm.subst_var_self x t'
      simpa using this
  | .imp p q => by simp [FForm.subst, FForm.subst_var_self x p, FForm.subst_var_self x q]
  | .all z p => by
      simp only [FForm.subst]
      by_cases hzx : z = x
      · simp [hzx]
      · simp [hzx, FForm.subst_var_self x p]

lemma FForm.subst_subst_var_cancel (x y : ℕ) :
    ∀ (p : FForm), p.isFree y = false → p.varBound ≤ y →
      (p.subst x (.var y)).subst y (.var x) = p
  | .falsum, _, _ => rfl
  | .equal t₁ t₂, h, _ => by
      simp only [FForm.isFree, Bool.or_eq_false_iff] at h
      simp [FForm.subst, FTerm.subst_subst_var_cancel x y t₁ h.1,
        FTerm.subst_subst_var_cancel x y t₂ h.2]
  | .rel r args, h, _ => by
      simp only [FForm.isFree, List.any_eq_false] at h
      simp only [FForm.subst, List.map_map]
      congr 1
      have : args.map ((fun t => t.subst y (.var x)) ∘ fun t => t.subst x (.var y)) = args.map id :=
        List.map_congr_left fun t' ht' =>
          FTerm.subst_subst_var_cancel x y t' (Bool.eq_false_iff.mpr (h t' ht'))
      simpa using this
  | .imp p q, h, hb => by
      simp only [FForm.isFree, Bool.or_eq_false_iff] at h
      simp only [FForm.varBound, max_le_iff] at hb
      simp [FForm.subst, FForm.subst_subst_var_cancel x y p h.1 hb.1,
        FForm.subst_subst_var_cancel x y q h.2 hb.2]
  | .all z p, h, hb => by
      simp only [FForm.varBound, max_le_iff] at hb
      have hzy : z ≠ y := by omega
      simp only [FForm.isFree, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at h
      have hpy : p.isFree y = false := h.resolve_left hzy
      simp only [FForm.subst]
      by_cases hzx : z = x
      · simp [hzx, FForm.subst, FForm.subst_eq_self_of_not_free y (.var x) p hpy]
      · simp [hzx, hzy, FForm.subst, FForm.subst_subst_var_cancel x y p hpy hb.2]

lemma FForm.freeFor_subst_var_cancel (x y : ℕ) :
    ∀ (p : FForm), p.isFree y = false → p.varBound ≤ y →
      (p.subst x (.var y)).freeFor y (.var x) = true
  | .falsum, _, _ => rfl
  | .equal _ _, _, _ => rfl
  | .rel _ _, _, _ => rfl
  | .imp p q, h, hb => by
      simp only [FForm.isFree, Bool.or_eq_false_iff] at h
      simp only [FForm.varBound, max_le_iff] at hb
      simp only [FForm.subst, FForm.freeFor, Bool.and_eq_true]
      exact ⟨FForm.freeFor_subst_var_cancel x y p h.1 hb.1,
        FForm.freeFor_subst_var_cancel x y q h.2 hb.2⟩
  | .all z p, h, hb => by
      simp only [FForm.varBound, max_le_iff] at hb
      have hzy : z ≠ y := by omega
      simp only [FForm.isFree, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at h
      have hpy : p.isFree y = false := h.resolve_left hzy
      simp only [FForm.subst]
      by_cases hzx : z = x
      · simp [hzx, FForm.freeFor, FTerm.hasVar, hpy]
      · simp only [hzx, ite_false, FForm.freeFor, hzy]
        have hzx' : (FTerm.var x).hasVar z = false := by simp [FTerm.hasVar, Ne.symm hzx]
        simp [hzx', FForm.freeFor_subst_var_cancel x y p hpy hb.2]

/-- Generalization from a fresh Henkin constant `c`. -/
lemma Prov.gen_of_fresh_cst {Γ : Set FForm} {x c : ℕ} {p : FForm}
    (hΓ : ∀ q ∈ Γ, q.isSent)
    (hΓc : ∀ q ∈ Γ, q.hasCst c = false)
    (hpc : p.hasCst c = false)
    (h : Prov Γ (p.subst x (.cst c))) : Prov Γ (.all x p) := by
  obtain ⟨M, hM⟩ := h.replCst_exists c
  let y := max M (max (x + 1) p.varBound)
  have hMy : M ≤ y := le_max_left _ _
  have hxy : x ≠ y := by omega
  have hpy : p.varBound ≤ y := le_trans (le_max_right _ _) (le_max_right _ _)
  have hy_not_free : p.isFree y = false := FForm.isFree_eq_false_of_varBound_le p hpy
  have h1 := hM y hMy
  have hΓeq : FForm.replCst c y '' Γ = Γ := by
    ext q; constructor
    · rintro ⟨r, hr, rfl⟩; rwa [FForm.replCst_eq_self (hΓc r hr)]
    · intro hq; exact ⟨q, hq, FForm.replCst_eq_self (hΓc q hq)⟩
  rw [hΓeq, FForm.subst_replCst hxy, FForm.replCst_eq_self hpc] at h1
  have hrepl : (FTerm.cst c).replCst c y = .var y := by simp [FTerm.replCst]
  rw [hrepl] at h1
  have hyfree : ∀ q ∈ Γ, q.isFree y = false := fun q hq => hΓ q hq y
  have h2 : Prov Γ (.all y (p.subst x (.var y))) := .gen hyfree h1
  have hffx : (p.subst x (.var y)).freeFor y (.var x) = true :=
    FForm.freeFor_subst_var_cancel x y p hy_not_free hpy
  have h3 : Prov Γ ((p.subst x (.var y)).subst y (.var x)) :=
    Prov.mp (.ax (.allElim y (p.subst x (.var y)) (.var x) hffx)) h2
  rw [FForm.subst_subst_var_cancel x y p hy_not_free hpy] at h3
  exact .gen (fun q hq => hΓ q hq x) h3

end ReplCst

end H1Proof

namespace H1Proof

section Completeness

/-- Connective/quantifier depth of a formula (invariant under substitution). -/
def FForm.depth : FForm → ℕ
  | .falsum => 0
  | .equal _ _ => 0
  | .rel _ _ => 0
  | .imp p q => max p.depth q.depth + 1
  | .all _ p => p.depth + 1

lemma FForm.depth_subst (x : ℕ) (u : FTerm) : ∀ p : FForm, (p.subst x u).depth = p.depth
  | .falsum => rfl
  | .equal _ _ => rfl
  | .rel _ _ => rfl
  | .imp p q => by simp [FForm.subst, FForm.depth, FForm.depth_subst x u p, FForm.depth_subst x u q]
  | .all y p => by
      simp only [FForm.subst]
      by_cases h : y = x
      · simp [h]
      · simp [h, FForm.depth, FForm.depth_subst x u p]

lemma FTerm.wf_subst {s : Sig} {x : ℕ} {u : FTerm} (hu : u.wf s = true) :
    ∀ {t : FTerm}, t.wf s = true → (t.subst x u).wf s = true
  | .var y, _ => by
      simp only [FTerm.subst]
      by_cases h : y = x <;> simp [h, hu, FTerm.wf]
  | .cst _, _ => by simp [FTerm.subst, FTerm.wf]
  | .func f args, h => by
      simp only [FTerm.wf] at h
      cases hget : s.fArity[f]? with
      | none => simp [hget] at h
      | some k =>
          simp only [hget, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
          simp only [FTerm.subst, FTerm.wf, hget, Bool.and_eq_true, beq_iff_eq,
            List.length_map, List.all_eq_true, List.mem_map]
          exact ⟨h.1, by rintro _ ⟨t', ht', rfl⟩; exact FTerm.wf_subst hu (h.2 t' ht')⟩

lemma FForm.wf_subst {s : Sig} {x : ℕ} {u : FTerm} (hu : u.wf s = true) :
    ∀ {p : FForm}, p.wf s = true → (p.subst x u).wf s = true
  | .falsum, _ => rfl
  | .equal t₁ t₂, h => by
      simp only [FForm.wf, Bool.and_eq_true] at h
      simp only [FForm.subst, FForm.wf, Bool.and_eq_true]
      exact ⟨FTerm.wf_subst hu h.1, FTerm.wf_subst hu h.2⟩
  | .rel r args, h => by
      simp only [FForm.wf] at h
      cases hget : s.rArity[r]? with
      | none => simp [hget] at h
      | some k =>
          simp only [hget, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
          simp only [FForm.subst, FForm.wf, hget, Bool.and_eq_true, beq_iff_eq,
            List.length_map, List.all_eq_true, List.mem_map]
          exact ⟨h.1, by rintro _ ⟨t', ht', rfl⟩; exact FTerm.wf_subst hu (h.2 t' ht')⟩
  | .imp p q, h => by
      simp only [FForm.wf, Bool.and_eq_true] at h
      simp only [FForm.subst, FForm.wf, Bool.and_eq_true]
      exact ⟨FForm.wf_subst hu h.1, FForm.wf_subst hu h.2⟩
  | .all y p, h => by
      simp only [FForm.wf] at h
      simp only [FForm.subst]
      by_cases hy : y = x
      · simp [hy, FForm.wf, h]
      · simp only [hy, ite_false, FForm.wf]
        exact FForm.wf_subst hu h

lemma FTerm.hasVar_subst_closed {x : ℕ} {u : FTerm} (hu : u.isClosed = true) :
    ∀ {t : FTerm} {z : ℕ}, (t.subst x u).hasVar z = (if z = x then false else t.hasVar z)
  | .var y, z => by
      simp only [FTerm.subst]
      by_cases hy : y = x
      · simp only [hy, ite_true, FTerm.hasVar_eq_false_of_isClosed hu z, FTerm.hasVar]
        by_cases hzx : z = x <;> simp [hzx, Ne.symm]
      · simp only [hy, ite_false, FTerm.hasVar]
        by_cases hzx : z = x
        · subst hzx; simp [hy]
        · simp [hzx]
  | .cst _, z => by simp [FTerm.subst, FTerm.hasVar]
  | .func f args, z => by
      simp only [FTerm.subst, FTerm.hasVar, List.any_map]
      by_cases hzx : z = x
      · simp only [hzx, ite_true, List.any_eq_false]
        intro t' _
        have := @FTerm.hasVar_subst_closed x u hu t' x
        simp [this]
      · simp only [hzx, ite_false]
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, Function.comp_apply]
        constructor
        · rintro ⟨t', ht', hv⟩
          have := @FTerm.hasVar_subst_closed x u hu t' z
          rw [this, if_neg hzx] at hv
          exact ⟨t', ht', hv⟩
        · rintro ⟨t', ht', hv⟩
          have := @FTerm.hasVar_subst_closed x u hu t' z
          refine ⟨t', ht', ?_⟩
          rwa [this, if_neg hzx]

lemma FForm.isFree_subst_closed {x : ℕ} {u : FTerm} (hu : u.isClosed = true) :
    ∀ {p : FForm} {z : ℕ}, (p.subst x u).isFree z = (if z = x then false else p.isFree z)
  | .falsum, z => by simp [FForm.subst, FForm.isFree]
  | .equal t₁ t₂, z => by
      simp only [FForm.subst, FForm.isFree, FTerm.hasVar_subst_closed hu]
      by_cases hzx : z = x <;> simp [hzx]
  | .rel r args, z => by
      simp only [FForm.subst, FForm.isFree, List.any_map]
      by_cases hzx : z = x
      · simp only [hzx, ite_true, List.any_eq_false]
        intro t' _
        have := @FTerm.hasVar_subst_closed x u hu t' x
        simp [this]
      · simp only [hzx, ite_false]
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, Function.comp_apply]
        constructor
        · rintro ⟨t', ht', hv⟩
          have := @FTerm.hasVar_subst_closed x u hu t' z
          rw [this, if_neg hzx] at hv
          exact ⟨t', ht', hv⟩
        · rintro ⟨t', ht', hv⟩
          have := @FTerm.hasVar_subst_closed x u hu t' z
          refine ⟨t', ht', ?_⟩
          rwa [this, if_neg hzx]
  | .imp p q, z => by
      simp only [FForm.subst, FForm.isFree, FForm.isFree_subst_closed hu]
      by_cases hzx : z = x <;> simp [hzx]
  | .all y p, z => by
      simp only [FForm.subst]
      by_cases hyx : y = x
      · subst hyx
        simp only [ite_true, FForm.isFree]
        by_cases hzy : z = y <;> simp [hzy]
      · simp only [hyx, ite_false, FForm.isFree, FForm.isFree_subst_closed hu]
        by_cases hzx : z = x <;> simp [hzx]

lemma FForm.isSent_subst_closed {x : ℕ} {u : FTerm} (hu : u.isClosed = true)
    {p : FForm} (hall : (FForm.all x p).isSent) : (p.subst x u).isSent := by
  intro z
  rw [FForm.isFree_subst_closed hu]
  by_cases hzx : z = x
  · simp [hzx]
  · simp only [hzx, ite_false]
    have := hall z
    simp only [FForm.isFree, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at this
    exact this.resolve_left (Ne.symm hzx)

lemma FTerm.hasCst_eq_false_of_isPure {t : FTerm} (ht : t.isPure = true) (c : ℕ) :
    t.hasCst c = false := by
  cases t with
  | var _ => simp [FTerm.hasCst]
  | cst _ => simp [FTerm.isPure] at ht
  | func _ args =>
      simp only [FTerm.isPure, List.all_eq_true] at ht
      simp only [FTerm.hasCst, List.any_eq_false]
      intro t' ht'
      simp [FTerm.hasCst_eq_false_of_isPure (ht t' ht') c]

lemma FForm.hasCst_eq_false_of_isPure :
    ∀ {p : FForm}, p.isPure = true → ∀ c, p.hasCst c = false
  | .falsum, _, _ => rfl
  | .equal t₁ t₂, h, c => by
      simp only [FForm.isPure, Bool.and_eq_true] at h
      simp [FForm.hasCst, FTerm.hasCst_eq_false_of_isPure h.1 c,
        FTerm.hasCst_eq_false_of_isPure h.2 c]
  | .rel _ args, h, c => by
      simp only [FForm.isPure, List.all_eq_true] at h
      simp only [FForm.hasCst, List.any_eq_false]
      intro t' ht'
      simp [FTerm.hasCst_eq_false_of_isPure (h t' ht') c]
  | .imp p q, h, c => by
      simp only [FForm.isPure, Bool.and_eq_true] at h
      simp [FForm.hasCst, FForm.hasCst_eq_false_of_isPure h.1 c,
        FForm.hasCst_eq_false_of_isPure h.2 c]
  | .all _ p, h, c => by
      simp only [FForm.isPure] at h
      simp only [FForm.hasCst]
      exact FForm.hasCst_eq_false_of_isPure h c

/-- Prefix encoding of `FTerm` into `List ℕ` (for injectivity & `Countable`). -/
def FTerm.toCode : FTerm → List ℕ
  | .var x => [0, x]
  | .cst c => [1, c]
  | .func f args => [2, f, args.length] ++ (args.map FTerm.toCode).flatten

/-- Prefix encoding of `FForm` into `List ℕ`. -/
def FForm.toCode : FForm → List ℕ
  | .falsum => [0]
  | .equal t₁ t₂ => [1] ++ t₁.toCode ++ t₂.toCode
  | .rel r args => [2, r, args.length] ++ (args.map FTerm.toCode).flatten
  | .imp p q => [3] ++ p.toCode ++ q.toCode
  | .all x p => [4, x] ++ p.toCode

/-- Prefix decoder for `FTerm`. -/
def FTerm.parseCode : ℕ → List ℕ → Option (FTerm × List ℕ)
  | 0, _ => none
  | _ + 1, 0 :: x :: rest => some (.var x, rest)
  | _ + 1, 1 :: c :: rest => some (.cst c, rest)
  | fuel + 1, 2 :: f :: k :: rest =>
      let rec parseList (n : ℕ) (xs : List ℕ) : Option (List FTerm × List ℕ) :=
        match n with
        | 0 => some ([], xs)
        | n + 1 =>
            match FTerm.parseCode fuel xs with
            | none => none
            | some (t, xs') =>
                match parseList n xs' with
                | none => none
                | some (ts, xs'') => some (t :: ts, xs'')
      match parseList k rest with
      | none => none
      | some (ts, rest') => some (.func f ts, rest')
  | _ + 1, _ => none

lemma FTerm.parseCode_toCode_append :
    ∀ (t : FTerm) (rest : List ℕ) (fuel : ℕ), t.toCode.length ≤ fuel →
      FTerm.parseCode fuel (t.toCode ++ rest) = some (t, rest) := by
  intro t rest fuel hfuel
  cases fuel with
  | zero =>
      cases t <;> simp [FTerm.toCode] at hfuel
  | succ fuel' =>
      cases t with
      | var x => simp [FTerm.toCode, FTerm.parseCode]
      | cst c => simp [FTerm.toCode, FTerm.parseCode]
      | func f args =>
          simp only [FTerm.toCode, List.cons_append, List.nil_append, List.append_assoc,
            FTerm.parseCode]
          simp only [FTerm.toCode, List.length_append, List.length_cons, List.length_nil] at hfuel
          have hparse : ∀ (ts : List FTerm) (tail : List ℕ),
              (ts.map FTerm.toCode).flatten.length ≤ fuel' →
              FTerm.parseCode.parseList fuel' ts.length ((ts.map FTerm.toCode).flatten ++ tail) =
                some (ts, tail) := by
            intro ts tail hlen
            induction ts generalizing tail with
            | nil => simp [FTerm.parseCode.parseList]
            | cons a as ih =>
                simp only [List.map_cons, List.flatten_cons, List.length_append,
                  List.length_cons, List.append_assoc] at hlen ⊢
                rw [FTerm.parseCode.parseList]
                rw [FTerm.parseCode_toCode_append a _ fuel' (by omega)]
                dsimp only
                rw [ih tail (by omega)]
          rw [hparse args rest (by omega)]

/-- Prefix decoder for `FForm`. -/
def FForm.parseCode : ℕ → List ℕ → Option (FForm × List ℕ)
  | 0, _ => none
  | _ + 1, 0 :: rest => some (.falsum, rest)
  | fuel + 1, 1 :: rest =>
      match FTerm.parseCode fuel rest with
      | some (t₁, rest₁) =>
          match FTerm.parseCode fuel rest₁ with
          | some (t₂, rest₂) => some (.equal t₁ t₂, rest₂)
          | none => none
      | none => none
  | fuel + 1, 2 :: r :: k :: rest =>
      match FTerm.parseCode.parseList fuel k rest with
      | some (ts, rest') => some (.rel r ts, rest')
      | none => none
  | fuel + 1, 3 :: rest =>
      match FForm.parseCode fuel rest with
      | some (p, rest₁) =>
          match FForm.parseCode fuel rest₁ with
          | some (q, rest₂) => some (.imp p q, rest₂)
          | none => none
      | none => none
  | fuel + 1, 4 :: x :: rest =>
      match FForm.parseCode fuel rest with
      | some (p, rest') => some (.all x p, rest')
      | none => none
  | _ + 1, _ => none

lemma FTerm.parseList_toCode_append :
    ∀ (ts : List FTerm) (tail : List ℕ) (fuel : ℕ),
      (ts.map FTerm.toCode).flatten.length ≤ fuel →
      FTerm.parseCode.parseList fuel ts.length ((ts.map FTerm.toCode).flatten ++ tail) =
        some (ts, tail) := by
  intro ts tail fuel hlen
  induction ts generalizing tail with
  | nil => simp [FTerm.parseCode.parseList]
  | cons a as ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append,
        List.length_cons, List.append_assoc] at hlen ⊢
      rw [FTerm.parseCode.parseList]
      rw [FTerm.parseCode_toCode_append a _ fuel (by omega)]
      dsimp only
      rw [ih tail (by omega)]

lemma FForm.parseCode_toCode_append :
    ∀ (p : FForm) (rest : List ℕ) (fuel : ℕ), p.toCode.length ≤ fuel →
      FForm.parseCode fuel (p.toCode ++ rest) = some (p, rest) := by
  intro p rest fuel hfuel
  cases fuel with
  | zero => cases p <;> simp [FForm.toCode] at hfuel
  | succ fuel' =>
      cases p with
      | falsum => simp [FForm.toCode, FForm.parseCode]
      | equal t₁ t₂ =>
          simp only [FForm.toCode, List.length_append, List.length_cons, List.length_nil] at hfuel
          simp only [FForm.toCode, List.cons_append, List.nil_append, List.append_assoc,
            FForm.parseCode]
          rw [FTerm.parseCode_toCode_append t₁ _ fuel' (by omega)]
          dsimp only
          rw [FTerm.parseCode_toCode_append t₂ _ fuel' (by omega)]
      | rel r args =>
          simp only [FForm.toCode, List.length_append, List.length_cons, List.length_nil] at hfuel
          simp only [FForm.toCode, List.cons_append, List.nil_append, List.append_assoc,
            FForm.parseCode]
          rw [FTerm.parseList_toCode_append args rest fuel' (by omega)]
      | imp p q =>
          simp only [FForm.toCode, List.length_append, List.length_cons, List.length_nil] at hfuel
          simp only [FForm.toCode, List.cons_append, List.nil_append, List.append_assoc,
            FForm.parseCode]
          rw [FForm.parseCode_toCode_append p _ fuel' (by omega)]
          dsimp only
          rw [FForm.parseCode_toCode_append q _ fuel' (by omega)]
      | all x p =>
          simp only [FForm.toCode, List.length_append, List.length_cons, List.length_nil] at hfuel
          simp only [FForm.toCode, List.cons_append, List.nil_append, List.append_assoc,
            FForm.parseCode]
          rw [FForm.parseCode_toCode_append p rest fuel' (by omega)]

lemma FForm.toCode_injective : Function.Injective FForm.toCode := by
  intro p q h
  have h1 := FForm.parseCode_toCode_append p [] p.toCode.length le_rfl
  have h2 := FForm.parseCode_toCode_append q [] p.toCode.length (by rw [h])
  rw [h] at h1
  rw [h] at h2
  rw [h1] at h2
  exact (Option.some.inj h2 |> Prod.mk.inj).1

instance : Countable FForm := FForm.toCode_injective.countable

/-- Syntactic consistency. -/
def Consistent (Γ : Set FForm) : Prop := ¬ Prov Γ .falsum

/-- Build the Henkin extension `(Γ_n, bound_n)` inductively. -/
noncomputable def henkinChain (s : Sig) (S : Set FForm) (enum : ℕ → FForm) :
    ℕ → Set FForm × ℕ
  | 0 => (S, 0)
  | n + 1 =>
      let (Γ, b) := henkinChain s S enum n
      match enum n with
      | .all x p =>
          @ite (Set FForm × ℕ) (FForm.all x p).isSent
            (Classical.propDecidable _)
            (let c := max b p.cstBound
             (insert (.imp (p.subst x (.cst c)) (.all x p)) Γ, c + 1))
            (Γ, b)
      | _ => (Γ, b)

lemma henkinChain_mono (s : Sig) (S : Set FForm) (enum : ℕ → FForm) :
    ∀ {m n : ℕ}, m ≤ n → (henkinChain s S enum m).1 ⊆ (henkinChain s S enum n).1 := by
  intro m n h
  induction h with
  | refl => exact Set.Subset.rfl
  | @step k _ ih =>
      simp only [henkinChain]
      cases enum k with
      | all x p =>
          dsimp only
          split_ifs
          · exact ih.trans (Set.subset_insert _ _)
          · exact ih
      | _ => exact ih

lemma henkinChain_bound_mono (s : Sig) (S : Set FForm) (enum : ℕ → FForm) :
    ∀ {m n : ℕ}, m ≤ n → (henkinChain s S enum m).2 ≤ (henkinChain s S enum n).2 := by
  intro m n h
  induction h with
  | refl => exact le_rfl
  | @step k _ ih =>
      simp only [henkinChain]
      cases enum k with
      | all x p =>
          dsimp only
          split_ifs
          · exact le_trans ih (le_trans (le_max_left _ _) (Nat.le_succ _))
          · exact ih
      | _ => exact ih

lemma henkinChain_isSent (s : Sig) (S : Set FForm) (enum : ℕ → FForm)
    (hS : ∀ q ∈ S, q.isSent) :
    ∀ n q, q ∈ (henkinChain s S enum n).1 → q.isSent := by
  intro n
  induction n with
  | zero => exact hS
  | succ k ih =>
      simp only [henkinChain]
      cases h : enum k with
      | all x p =>
          dsimp only
          split_ifs with hcond
          · intro q hq
            rcases hq with rfl | hq
            · intro z
              simp only [FForm.isFree, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
                bne_eq_false_iff_eq]
              refine ⟨FForm.isSent_subst_closed (by simp [FTerm.isClosed]) hcond z, ?_⟩
              have := hcond z
              simp only [FForm.isFree, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at this
              exact this
            · exact ih q hq
          · exact ih
      | _ => exact ih

lemma FTerm.hasCst_subst_cst {x c d : ℕ} (hd : d ≠ c) :
    ∀ {t : FTerm}, t.hasCst c = false → (t.subst x (.cst d)).hasCst c = false
  | .var y, _ => by
      simp only [FTerm.subst]
      by_cases hy : y = x <;> simp [hy, FTerm.hasCst, hd]
  | .cst _, ht => by simpa [FTerm.subst] using ht
  | .func f args, ht => by
      simp only [FTerm.hasCst, List.any_eq_false] at ht
      simp only [FTerm.subst, FTerm.hasCst, List.any_map, List.any_eq_false]
      intro t' ht'
      simp [FTerm.hasCst_subst_cst hd (Bool.eq_false_iff.mpr (ht t' ht'))]

lemma FForm.hasCst_subst_cst {x c d : ℕ} (hd : d ≠ c) :
    ∀ {r : FForm}, r.hasCst c = false → (r.subst x (.cst d)).hasCst c = false
  | .falsum, _ => rfl
  | .equal t₁ t₂, hr => by
      simp only [FForm.hasCst, Bool.or_eq_false_iff] at hr
      simp [FForm.subst, FForm.hasCst, FTerm.hasCst_subst_cst hd hr.1,
        FTerm.hasCst_subst_cst hd hr.2]
  | .rel _ args, hr => by
      simp only [FForm.hasCst, List.any_eq_false] at hr
      simp only [FForm.subst, FForm.hasCst, List.any_map, List.any_eq_false]
      intro t' ht'
      simp [FTerm.hasCst_subst_cst hd (Bool.eq_false_iff.mpr (hr t' ht'))]
  | .imp r₁ r₂, hr => by
      simp only [FForm.hasCst, Bool.or_eq_false_iff] at hr
      simp [FForm.subst, FForm.hasCst, FForm.hasCst_subst_cst hd hr.1,
        FForm.hasCst_subst_cst hd hr.2]
  | .all y r₁, hr => by
      simp only [FForm.hasCst] at hr
      simp only [FForm.subst]
      by_cases hy : y = x
      · simp [hy, FForm.hasCst, hr]
      · simp [hy, FForm.hasCst, FForm.hasCst_subst_cst hd hr]

lemma henkinChain_cstBound (s : Sig) (S : Set FForm) (enum : ℕ → FForm)
    (hSpure : ∀ q ∈ S, q.isPure = true) :
    ∀ n c, (henkinChain s S enum n).2 ≤ c →
      ∀ q ∈ (henkinChain s S enum n).1, q.hasCst c = false := by
  intro n
  induction n with
  | zero =>
      intro c _ q hq
      exact FForm.hasCst_eq_false_of_isPure (hSpure q hq) c
  | succ k ih =>
      intro c hc q hq
      simp only [henkinChain] at hc hq
      cases h : enum k with
      | all x p =>
          rw [h] at hc hq
          dsimp only at hc hq
          split_ifs at hc hq with hcond
          · rcases hq with rfl | hq
            · have hpc : p.hasCst c = false :=
                FForm.hasCst_eq_false_of_cstBound_le p (by omega)
              have hck : max (henkinChain s S enum k).2 p.cstBound ≠ c := by omega
              simp [FForm.hasCst, FForm.hasCst_subst_cst hck hpc, hpc]
            · exact ih c (by omega) q hq
          · exact ih c hc q hq
      | _ =>
          simp only [h] at hc hq
          exact ih c hc q hq

lemma henkinChain_consistent (s : Sig) (S : Set FForm) (enum : ℕ → FForm)
    (hS : ∀ q ∈ S, q.isSent) (hSpure : ∀ q ∈ S, q.isPure = true)
    (hcon : Consistent S) :
    ∀ n, Consistent (henkinChain s S enum n).1 := by
  intro n
  induction n with
  | zero => exact hcon
  | succ k ih =>
      simp only [henkinChain]
      cases h : enum k with
      | all x p =>
          change Consistent (@ite (Set FForm × ℕ) (FForm.all x p).isSent
            (Classical.propDecidable _)
            (insert (.imp (p.subst x (.cst (max (henkinChain s S enum k).2 p.cstBound))) (.all x p))
              (henkinChain s S enum k).1,
              max (henkinChain s S enum k).2 p.cstBound + 1)
            ((henkinChain s S enum k).1, (henkinChain s S enum k).2)).1
          by_cases hcond : (FForm.all x p).isSent
          · rw [if_pos hcond]
            dsimp only
            intro hbad
            let Γ := (henkinChain s S enum k).1
            let c := max (henkinChain s S enum k).2 p.cstBound
            have hΓsent : ∀ q ∈ Γ, q.isSent := henkinChain_isSent s S enum hS k
            have haxSent : (FForm.imp (p.subst x (.cst c)) (.all x p)).isSent := by
              intro z
              simp only [FForm.isFree, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
                bne_eq_false_iff_eq]
              refine ⟨FForm.isSent_subst_closed (by simp [FTerm.isClosed]) hcond z, ?_⟩
              have := hcond z
              simp only [FForm.isFree, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at this
              exact this
            have hnotAx : Prov Γ (FForm.imp (p.subst x (.cst c)) (.all x p)).not :=
              Prov.deduct haxSent hbad
            -- From ¬(A → B), derive A and ¬B
            have hA : Prov Γ (p.subst x (.cst c)) := by
              have hsubSent : (p.subst x (.cst c)).isSent :=
                FForm.isSent_subst_closed (by simp [FTerm.isClosed]) hcond
              have hnotSubSent : (p.subst x (.cst c)).not.isSent :=
                fun z => by simp [FForm.not, FForm.isFree, hsubSent z]
              apply Prov.of_not_not
              apply Prov.deduct hnotSubSent
              have himp : Prov (insert (p.subst x (.cst c)).not Γ)
                  (.imp (p.subst x (.cst c)) (.all x p)) :=
                Prov.deduct hsubSent
                  (Prov.exFalso (.mp (.hyp (Or.inr (Or.inl rfl))) (.hyp (Or.inl rfl))))
              exact .mp (Prov.mono (Set.subset_insert _ _) (fun q hq => by
                rcases hq with rfl | hq
                · exact hnotSubSent
                · exact hΓsent q hq) hnotAx) himp
            have hnotB : Prov Γ (FForm.all x p).not := by
              apply Prov.deduct hcond
              have himp : Prov (insert (.all x p) Γ) (.imp (p.subst x (.cst c)) (.all x p)) :=
                .mp (.ax (.propK (.all x p) (p.subst x (.cst c)))) (.hyp (Or.inl rfl))
              exact .mp (Prov.mono (Set.subset_insert _ _) (fun q hq => by
                rcases hq with rfl | hq
                · exact hcond
                · exact hΓsent q hq) hnotAx) himp
            have hΓc : ∀ q ∈ Γ, q.hasCst c = false :=
              henkinChain_cstBound s S enum hSpure k c (le_max_left _ _)
            have hB : Prov Γ (.all x p) :=
              Prov.gen_of_fresh_cst hΓsent hΓc
                (FForm.hasCst_eq_false_of_cstBound_le p (le_max_right _ _)) hA
            exact ih (.mp hnotB hB)
          · rw [if_neg hcond]; exact ih
      | _ => exact ih

end Completeness

end H1Proof

namespace H1Proof

section TermModel

/-- Full Henkin extension of `S` along a surjection `enum : ℕ → FForm`. -/
noncomputable def henkinTheory (s : Sig) (S : Set FForm) (enum : ℕ → FForm) : Set FForm :=
  ⋃ n, (henkinChain s S enum n).1

lemma henkinTheory_isSent (s : Sig) (S : Set FForm) (enum : ℕ → FForm)
    (hS : ∀ q ∈ S, q.isSent) :
    ∀ q ∈ henkinTheory s S enum, q.isSent := by
  rintro q ⟨_, ⟨n, rfl⟩, hq⟩
  exact henkinChain_isSent s S enum hS n q hq

lemma henkinTheory_consistent (s : Sig) (S : Set FForm) (enum : ℕ → FForm)
    (hS : ∀ q ∈ S, q.isSent) (hSpure : ∀ q ∈ S, q.isPure = true)
    (hcon : Consistent S) :
    Consistent (henkinTheory s S enum) := by
  intro hbad
  obtain ⟨Δ, hsub, hΔ⟩ := Prov.finite_support (henkinTheory_isSent s S enum hS) hbad
  have hfin : ∀ (D : Finset FForm), (D : Set FForm) ⊆ henkinTheory s S enum →
      ∃ N : ℕ, (D : Set FForm) ⊆ (henkinChain s S enum N).1 := by
    intro D hD
    induction D using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert a D ha ih =>
        obtain ⟨N₁, h1⟩ := ih (fun q hq => hD (by simp [hq]))
        have ha' : a ∈ henkinTheory s S enum := hD (by simp)
        obtain ⟨_, ⟨N₂, rfl⟩, ha''⟩ := ha'
        refine ⟨max N₁ N₂, fun q hq => ?_⟩
        simp only [Finset.coe_insert, Set.mem_insert_iff] at hq
        rcases hq with rfl | hq
        · exact henkinChain_mono s S enum (le_max_right _ _) ha''
        · exact henkinChain_mono s S enum (le_max_left _ _) (h1 hq)
  obtain ⟨N, hN⟩ := hfin Δ hsub
  exact henkinChain_consistent s S enum hS hSpure hcon N
    (Prov.mono hN (henkinChain_isSent s S enum hS N) hΔ)

lemma henkinTheory_has_witness (s : Sig) (S : Set FForm) (enum : ℕ → FForm)
    (hsurj : Function.Surjective enum) {x : ℕ} {p : FForm}
    (hsent : (FForm.all x p).isSent) :
    ∃ c : ℕ, FForm.imp (p.subst x (.cst c)) (.all x p) ∈ henkinTheory s S enum := by
  obtain ⟨n, hn⟩ := hsurj (.all x p)
  refine ⟨max (henkinChain s S enum n).2 p.cstBound, Set.mem_iUnion.mpr ⟨n + 1, ?_⟩⟩
  simp only [henkinChain, hn]
  rw [if_pos hsent]
  exact Set.mem_insert _ _

/-- Lindenbaum chain extending `S₀` to a maximal consistent set of sentences. -/
noncomputable def lindenbaumChain (S₀ : Set FForm) (enum : ℕ → FForm) : ℕ → Set FForm
  | 0 => S₀
  | n + 1 =>
      let Γ := lindenbaumChain S₀ enum n
      let q := enum n
      @ite (Set FForm) (q.isSent ∧ Consistent (insert q Γ))
        (Classical.propDecidable _)
        (insert q Γ)
        (@ite (Set FForm) q.isSent (Classical.propDecidable _) (insert q.not Γ) Γ)

lemma lindenbaumChain_mono (S₀ : Set FForm) (enum : ℕ → FForm) :
    ∀ {m n : ℕ}, m ≤ n → lindenbaumChain S₀ enum m ⊆ lindenbaumChain S₀ enum n := by
  intro m n h
  induction h with
  | refl => exact Set.Subset.rfl
  | @step k _ ih =>
      simp only [lindenbaumChain]
      split_ifs
      · exact ih.trans (Set.subset_insert _ _)
      · exact ih.trans (Set.subset_insert _ _)
      · exact ih

lemma lindenbaumChain_isSent (S₀ : Set FForm) (enum : ℕ → FForm)
    (hS₀ : ∀ q ∈ S₀, q.isSent) :
    ∀ n q, q ∈ lindenbaumChain S₀ enum n → q.isSent := by
  intro n
  induction n with
  | zero => exact hS₀
  | succ k ih =>
      simp only [lindenbaumChain]
      split_ifs with h1 h2
      · intro q hq
        rcases hq with rfl | hq
        · exact h1.1
        · exact ih q hq
      · intro q hq
        rcases hq with rfl | hq
        · exact fun z => by simp [FForm.not, FForm.isFree, h2 z]
        · exact ih q hq
      · exact ih

lemma lindenbaumChain_consistent (S₀ : Set FForm) (enum : ℕ → FForm)
    (hS₀ : ∀ q ∈ S₀, q.isSent) (hcon : Consistent S₀) :
    ∀ n, Consistent (lindenbaumChain S₀ enum n) := by
  intro n
  induction n with
  | zero => exact hcon
  | succ k ih =>
      simp only [lindenbaumChain]
      split_ifs with h1 h2
      · exact h1.2
      · intro hbad
        have hnot_con : Prov (lindenbaumChain S₀ enum k) (enum k).not.not :=
          Prov.deduct (fun z => by simp [FForm.not, FForm.isFree, h2 z]) hbad
        have hpos : Prov (lindenbaumChain S₀ enum k) (enum k) := Prov.of_not_not hnot_con
        have hin : Prov (insert (enum k) (lindenbaumChain S₀ enum k)) .falsum := by
          have : Prov (lindenbaumChain S₀ enum k) (enum k).not := by
            by_contra h
            exact h1 ⟨h2, fun h' => h (Prov.deduct h2 h')⟩
          exact .mp (Prov.mono (Set.subset_insert _ _) (fun q hq => by
            rcases hq with rfl | hq
            · exact h2
            · exact lindenbaumChain_isSent S₀ enum hS₀ k q hq) this) (.hyp (Or.inl rfl))
        exact h1 ⟨h2, fun h' => by
          have hΓ := lindenbaumChain_isSent S₀ enum hS₀ k
          have hneg : Prov (lindenbaumChain S₀ enum k) (enum k).not := Prov.deduct h2 h'
          exact ih (.mp hneg hpos)⟩
      · exact ih

/-- Maximal consistent extension of `S₀`. -/
noncomputable def lindenbaum (S₀ : Set FForm) (enum : ℕ → FForm) : Set FForm :=
  ⋃ n, lindenbaumChain S₀ enum n

lemma lindenbaum_isSent (S₀ : Set FForm) (enum : ℕ → FForm)
    (hS₀ : ∀ q ∈ S₀, q.isSent) :
    ∀ q ∈ lindenbaum S₀ enum, q.isSent := by
  rintro q ⟨_, ⟨n, rfl⟩, hq⟩
  exact lindenbaumChain_isSent S₀ enum hS₀ n q hq

lemma lindenbaum_consistent (S₀ : Set FForm) (enum : ℕ → FForm)
    (hS₀ : ∀ q ∈ S₀, q.isSent) (hcon : Consistent S₀) :
    Consistent (lindenbaum S₀ enum) := by
  intro hbad
  obtain ⟨Δ, hsub, hΔ⟩ := Prov.finite_support (lindenbaum_isSent S₀ enum hS₀) hbad
  have hfin : ∀ (D : Finset FForm), (D : Set FForm) ⊆ lindenbaum S₀ enum →
      ∃ N : ℕ, (D : Set FForm) ⊆ lindenbaumChain S₀ enum N := by
    intro D hD
    induction D using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert a D ha ih =>
        obtain ⟨N₁, h1⟩ := ih (fun q hq => hD (by simp [hq]))
        have ha' : a ∈ lindenbaum S₀ enum := hD (by simp)
        obtain ⟨_, ⟨N₂, rfl⟩, ha''⟩ := ha'
        refine ⟨max N₁ N₂, fun q hq => ?_⟩
        simp only [Finset.coe_insert, Set.mem_insert_iff] at hq
        rcases hq with rfl | hq
        · exact lindenbaumChain_mono S₀ enum (le_max_right _ _) ha''
        · exact lindenbaumChain_mono S₀ enum (le_max_left _ _) (h1 hq)
  obtain ⟨N, hN⟩ := hfin Δ hsub
  exact lindenbaumChain_consistent S₀ enum hS₀ hcon N
    (Prov.mono hN (lindenbaumChain_isSent S₀ enum hS₀ N) hΔ)

lemma lindenbaum_mem_or_not (S₀ : Set FForm) (enum : ℕ → FForm)
    (hsurj : Function.Surjective enum) {q : FForm} (hq : q.isSent) :
    q ∈ lindenbaum S₀ enum ∨ q.not ∈ lindenbaum S₀ enum := by
  obtain ⟨n, hn⟩ := hsurj q
  by_cases hc : Consistent (insert q (lindenbaumChain S₀ enum n))
  · left
    refine Set.mem_iUnion.mpr ⟨n + 1, ?_⟩
    show q ∈ lindenbaumChain S₀ enum (n + 1)
    rw [lindenbaumChain]
    rw [hn, if_pos ⟨hq, hc⟩]
    exact Set.mem_insert _ _
  · right
    refine Set.mem_iUnion.mpr ⟨n + 1, ?_⟩
    show q.not ∈ lindenbaumChain S₀ enum (n + 1)
    rw [lindenbaumChain]
    rw [hn, if_neg (by intro h; exact hc h.2), if_pos hq]
    exact Set.mem_insert _ _

lemma lindenbaum_mem_iff_prov (S₀ : Set FForm) (enum : ℕ → FForm)
    (hS₀ : ∀ q ∈ S₀, q.isSent) (hcon : Consistent S₀)
    (hsurj : Function.Surjective enum) {q : FForm} (hq : q.isSent) :
    q ∈ lindenbaum S₀ enum ↔ Prov (lindenbaum S₀ enum) q := by
  constructor
  · exact Prov.hyp
  · intro hp
    rcases lindenbaum_mem_or_not S₀ enum hsurj hq with hmem | hnot
    · exact hmem
    · exact False.elim (lindenbaum_consistent S₀ enum hS₀ hcon (.mp (.hyp hnot) hp))

/-- Closed terms (no variables; `wf` not required here since we only evaluate valid arities). -/
abbrev CTerm := { t : FTerm // t.isClosed = true }

/-- Equality setoid on closed terms induced by a theory `M`. -/
def ctermSetoid (M : Set FForm) : Setoid CTerm where
  r a b := Prov M (.equal a.1 b.1)
  iseqv :=
    ⟨fun a => .ax (.eqRefl a.1),
     fun h => .mp (Prov.eq_symm _ _) h,
     fun h1 h2 => .mp (.mp (Prov.eq_trans _ _ _) h1) h2⟩

/-- The Henkin term structure induced by a maximal consistent set `M`. -/
noncomputable def henkinModel (s : Sig) (M : Set FForm) : FStruct s where
  carrier := Quotient (ctermSetoid M)
  funMap f xs :=
    Quotient.mk (ctermSetoid M)
      ⟨.func f (xs.map fun q => (Quotient.out q).1), by
        simp only [FTerm.isClosed, List.all_eq_true, List.mem_map]
        rintro _ ⟨q, _, rfl⟩
        exact (Quotient.out q).2⟩
  relMap r xs :=
    Prov M (.rel r (xs.map fun q => (Quotient.out q).1))
  cstMap c := Quotient.mk (ctermSetoid M) ⟨.cst c, by simp [FTerm.isClosed]⟩

lemma eval_henkinModel (s : Sig) (M : Set FForm) (ρ : ℕ → Quotient (ctermSetoid M))
    (t : FTerm) (ht : t.isClosed = true) :
    t.eval (henkinModel s M) ρ = Quotient.mk (ctermSetoid M) ⟨t, ht⟩ := by
  cases t with
  | var _ => simp [FTerm.isClosed] at ht
  | cst c => simp [FTerm.eval, henkinModel]
  | func f args =>
      simp only [FTerm.isClosed, List.all_eq_true] at ht
      simp only [FTerm.eval, henkinModel]
      apply Quotient.sound
      change Prov M (.equal (.func f _) (.func f args))
      have heq_all : ∀ a ∈ args,
          Prov M (.equal (Quotient.out (a.eval (henkinModel s M) ρ)).1 a) := by
        intro a ha
        have hac := ht a ha
        have heval : a.eval (henkinModel s M) ρ = Quotient.mk (ctermSetoid M) ⟨a, hac⟩ :=
          eval_henkinModel s M ρ a hac
        have hout : Quotient.mk (ctermSetoid M) (Quotient.out (a.eval (henkinModel s M) ρ)) =
            Quotient.mk (ctermSetoid M) ⟨a, hac⟩ := by
          rw [heval]
          exact Quotient.out_eq (Quotient.mk (ctermSetoid M) ⟨a, hac⟩)
        exact Quotient.exact hout
      apply Prov.eq_func_list f
      · simp only [List.mem_map]
        rintro _ ⟨a, _, rfl⟩
        exact (Quotient.out a).2
      · exact ht
      · rw [List.map_map]
        have aux : ∀ (l : List FTerm),
            (∀ a ∈ l, Prov M (.equal (Quotient.out (a.eval (henkinModel s M) ρ)).1 a)) →
            List.Forall₂ (fun a b => Prov M (.equal a b))
              (l.map fun a => (Quotient.out (a.eval (henkinModel s M) ρ)).1) l := by
          intro l hl
          induction l with
          | nil => simp
          | cons a as ih =>
              exact .cons (hl a (by simp)) (ih fun x hx => hl x (by simp [hx]))
        exact aux args heq_all

lemma FTerm.hasVar_of_not_closed (t : FTerm) (ht : t.isClosed = false) :
    ∃ x, t.hasVar x = true := by
  cases t with
  | var x => exact ⟨x, by simp [FTerm.hasVar]⟩
  | cst _ => simp [FTerm.isClosed] at ht
  | func _ args =>
      simp only [FTerm.isClosed, List.all_eq_false] at ht
      obtain ⟨t', ht', hf⟩ := ht
      obtain ⟨x, hx⟩ := FTerm.hasVar_of_not_closed t' (Bool.eq_false_iff.mpr hf)
      exact ⟨x, by simp only [FTerm.hasVar, List.any_eq_true]; exact ⟨t', ht', hx⟩⟩

lemma truthLemma (s : Sig) (S : Set FForm) (enum : ℕ → FForm)
    (hS : ∀ q ∈ S, q.isSent) (hSpure : ∀ q ∈ S, q.isPure = true)
    (hcon : Consistent S) (hsurj : Function.Surjective enum) :
    ∀ (d : ℕ) (p : FForm), p.depth ≤ d → p.isSent →
      ∀ ρ : ℕ → (henkinModel s (lindenbaum (henkinTheory s S enum) enum)).carrier,
        (p.sat (henkinModel s (lindenbaum (henkinTheory s S enum) enum)) ρ ↔
          p ∈ lindenbaum (henkinTheory s S enum) enum) := by
  intro d
  set S_H := henkinTheory s S enum
  set M := lindenbaum S_H enum
  have hS_H_sent : ∀ q ∈ S_H, q.isSent := henkinTheory_isSent s S enum hS
  have hS_H_con : Consistent S_H := henkinTheory_consistent s S enum hS hSpure hcon
  have hM_sent : ∀ q ∈ M, q.isSent := lindenbaum_isSent S_H enum hS_H_sent
  have hM_con : Consistent M := lindenbaum_consistent S_H enum hS_H_sent hS_H_con
  have hiff : ∀ {q : FForm}, q.isSent → (q ∈ M ↔ Prov M q) :=
    fun hq => lindenbaum_mem_iff_prov S_H enum hS_H_sent hS_H_con hsurj hq
  induction d with
  | zero =>
      intro p hd hsent ρ
      cases p with
      | falsum =>
          simp only [FForm.sat]
          exact ⟨False.elim, fun h => hM_con (.hyp h)⟩
      | equal t₁ t₂ =>
          have ht1 : t₁.isClosed = true := by
            by_contra h
            obtain ⟨x, hx⟩ := FTerm.hasVar_of_not_closed t₁ (Bool.eq_false_iff.mpr h)
            have := hsent x; simp [FForm.isFree, hx] at this
          have ht2 : t₂.isClosed = true := by
            by_contra h
            obtain ⟨x, hx⟩ := FTerm.hasVar_of_not_closed t₂ (Bool.eq_false_iff.mpr h)
            have := hsent x; simp [FForm.isFree, hx] at this
          simp only [FForm.sat, eval_henkinModel s M ρ t₁ ht1, eval_henkinModel s M ρ t₂ ht2]
          rw [hiff hsent]
          exact ⟨fun h => Quotient.exact h, fun h => Quotient.sound (s := ctermSetoid M) h⟩
      | rel r args =>
          have hargs : ∀ t ∈ args, t.isClosed = true := by
            intro t ht
            by_contra h
            obtain ⟨x, hx⟩ := FTerm.hasVar_of_not_closed t (Bool.eq_false_iff.mpr h)
            have := hsent x
            simp only [FForm.isFree, List.any_eq_false] at this
            exact this t ht hx
          simp only [FForm.sat, henkinModel, List.map_map]
          rw [hiff hsent]
          let args' := args.map fun t => (Quotient.out (t.eval (henkinModel s M) ρ)).1
          have heqList : List.Forall₂ (fun a b => Prov M (.equal a b)) args' args := by
            have aux : ∀ (l : List FTerm), (∀ t ∈ l, t.isClosed = true) →
                List.Forall₂ (fun a b => Prov M (.equal a b))
                  (l.map fun t => (Quotient.out (t.eval (henkinModel s M) ρ)).1) l := by
              intro l hl
              induction l with
              | nil => simp
              | cons a as ih =>
                  refine List.Forall₂.cons ?_ (ih fun t ht => hl t (by simp [ht]))
                  have ha := hl a (by simp)
                  have hout : Quotient.mk (ctermSetoid M)
                      (Quotient.out (a.eval (henkinModel s M) ρ)) =
                      Quotient.mk (ctermSetoid M) ⟨a, ha⟩ := by
                    rw [eval_henkinModel s M ρ a ha]
                    exact Quotient.out_eq (Quotient.mk (ctermSetoid M) ⟨a, ha⟩)
                  exact Quotient.exact hout
            exact aux args hargs
          have hsymm : ∀ {xs ys : List FTerm},
              List.Forall₂ (fun a b => Prov M (.equal a b)) xs ys →
              List.Forall₂ (fun a b => Prov M (.equal a b)) ys xs := by
            intro xs ys h
            induction h with
            | nil => exact .nil
            | cons hab _ ih => exact .cons (.mp (Prov.eq_symm _ _) hab) ih
          have hc1 : ∀ t ∈ args', t.isClosed = true := by
            simp only [args', List.mem_map]
            rintro _ ⟨t, _, rfl⟩
            exact (Quotient.out (s := ctermSetoid M) (t.eval (henkinModel s M) ρ)).2
          constructor
          · intro h1; exact .mp (Prov.eq_rel_list r args' args hc1 hargs heqList) h1
          · intro h2; exact .mp (Prov.eq_rel_list r args args' hargs hc1 (hsymm heqList)) h2
      | imp _ _ => simp [FForm.depth] at hd
      | all _ _ => simp [FForm.depth] at hd
  | succ k ih =>
      intro p hd hsent ρ
      cases p with
      | falsum =>
          exact ih .falsum (by simp [FForm.depth]) hsent ρ
      | equal t₁ t₂ =>
          exact ih (.equal t₁ t₂) (by simp [FForm.depth]) hsent ρ
      | rel r args =>
          exact ih (.rel r args) (by simp [FForm.depth]) hsent ρ
      | imp p q =>
          simp only [FForm.depth, Nat.add_le_add_iff_right, max_le_iff] at hd
          have hp_sent : p.isSent := fun z => by
            have := hsent z; simp [FForm.isFree] at this; exact this.1
          have hq_sent : q.isSent := fun z => by
            have := hsent z; simp [FForm.isFree] at this; exact this.2
          simp only [FForm.sat, ih p hd.1 hp_sent ρ, ih q hd.2 hq_sent ρ]
          constructor
          · intro himp
            rcases lindenbaum_mem_or_not S_H enum hsurj hp_sent with hp | hnp
            · have hq : q ∈ M := himp hp
              exact (hiff hsent).mpr (.mp (.ax (.propK q p)) (.hyp hq))
            · apply (hiff hsent).mpr
              apply Prov.deduct hp_sent
              exact Prov.exFalso (.mp (.hyp (Or.inr hnp)) (.hyp (Or.inl rfl)))
          · intro hmem hp
            exact (hiff hq_sent).mpr (.mp (.hyp hmem) (.hyp hp))
      | all x p =>
          simp only [FForm.depth, Nat.add_le_add_iff_right] at hd
          simp only [FForm.sat]
          constructor
          · intro hall
            rcases lindenbaum_mem_or_not S_H enum hsurj hsent with hmem | hnot
            · exact hmem
            · obtain ⟨c, hc⟩ := henkinTheory_has_witness s S enum hsurj hsent
              have haxM : FForm.imp (p.subst x (.cst c)) (.all x p) ∈ M :=
                Set.mem_iUnion.mpr ⟨0, hc⟩
              have hc_closed : (FTerm.cst c).isClosed = true := by simp [FTerm.isClosed]
              have hsub_sent : (p.subst x (.cst c)).isSent :=
                FForm.isSent_subst_closed hc_closed hsent
              have hsub_sat : (p.subst x (.cst c)).sat (henkinModel s M) ρ :=
                (FForm.sat_subst (henkinModel s M) x (.cst c) p ρ
                  (FForm.freeFor_of_isClosed hc_closed p)).mpr
                  (hall ((FTerm.cst c).eval (henkinModel s M) ρ))
              have hsub_mem : p.subst x (.cst c) ∈ M :=
                (ih (p.subst x (.cst c)) (by rw [FForm.depth_subst]; exact hd)
                  hsub_sent ρ).mp hsub_sat
              have hprov : Prov M (.all x p) := .mp (.hyp haxM) (.hyp hsub_mem)
              exact False.elim (hM_con (.mp (.hyp hnot) hprov))
          · intro hmem a
            let t := (Quotient.out a).1
            have ht : t.isClosed = true := (Quotient.out a).2
            have hsub_sent : (p.subst x t).isSent := FForm.isSent_subst_closed ht hsent
            have hsub_prov : Prov M (p.subst x t) :=
              .mp (.ax (.allElim x p t (FForm.freeFor_of_isClosed ht p))) (.hyp hmem)
            have hsub_mem : p.subst x t ∈ M := (hiff hsub_sent).mpr hsub_prov
            have hsub_sat : (p.subst x t).sat (henkinModel s M) ρ :=
              (ih (p.subst x t) (by rw [FForm.depth_subst]; exact hd)
                hsub_sent ρ).mpr hsub_mem
            have hupd := (FForm.sat_subst (henkinModel s M) x t p ρ
              (FForm.freeFor_of_isClosed ht p)).mp hsub_sat
            have heval_eq : t.eval (henkinModel s M) ρ = a := by
              rw [eval_henkinModel s M ρ t ht]
              exact Quotient.out_eq a
            rwa [heval_eq] at hupd

/-- Gödel Completeness Theorem for our finite-signature Hilbert calculus:
every syntactically consistent set of pure sentences has a model. -/
theorem completeness (s : Sig) (S : Set FForm)
    (hS : ∀ q ∈ S, q.isSent) (hSpure : ∀ q ∈ S, q.isPure = true)
    (hcon : Consistent S) :
    ∃ M : FStruct s, Nonempty M.carrier ∧ ∀ q ∈ S, ∀ ρ : ℕ → M.carrier, q.sat M ρ := by
  have : Nonempty FForm := ⟨.falsum⟩
  obtain ⟨enum, hsurj⟩ := exists_surjective_nat FForm
  let S_H := henkinTheory s S enum
  let M := lindenbaum S_H enum
  let H := henkinModel s M
  have hne : Nonempty H.carrier := ⟨Quotient.mk (ctermSetoid M) ⟨.cst 0, by simp [FTerm.isClosed]⟩⟩
  refine ⟨H, hne, fun q hq ρ => ?_⟩
  have hqM : q ∈ M :=
    Set.mem_iUnion.mpr ⟨0, Set.mem_iUnion.mpr ⟨0, hq⟩⟩
  exact (truthLemma s S enum hS hSpure hcon hsurj q.depth q le_rfl (hS q hq) ρ).mpr hqM

end TermModel

end H1Proof

namespace H1Proof

section LanguageBridge

open FirstOrder FirstOrder.Language

/-- Convert a finite-language signature from lists of function and relation symbols. -/
def mkSig {L : FirstOrder.Language.{0, 0}}
    (funList : List (Σ k, L.Functions k))
    (relList : List (Σ k, L.Relations k)) : Sig where
  fArity := funList.map Sigma.fst
  rArity := relList.map Sigma.fst

/-- Find the index of a function symbol in `funList` (0 if absent). -/
noncomputable def symIdx {α : Type} (l : List α) (a : α) : ℕ :=
  open Classical in
  match l.findIdx? (fun x => decide (x = a)) with
  | some i => i
  | none => 0

lemma symIdx_spec {α : Type} {l : List α} {a : α} (ha : a ∈ l) :
    l[symIdx l a]? = some a := by
  classical
  simp only [symIdx]
  have hne : ∃ x ∈ l, decide (x = a) = true := ⟨a, ha, by simp⟩
  cases hf : l.findIdx? (fun x => decide (x = a)) with
  | none =>
      have := List.findIdx?_eq_none_iff.mp hf a ha
      simp at this
  | some i =>
      dsimp only
      have hpred := List.findIdx?_eq_some_iff_findIdx_eq.mp hf
      have hlt : i < l.length := hpred.1
      have heq : decide (l[i] = a) = true := by
        have hfind : l.findIdx (fun x => decide (x = a)) = i := hpred.2
        have := List.findIdx_getElem (xs := l) (p := fun x => decide (x = a)) (w := by
          rw [hfind]; exact hlt)
        simp only [hfind] at this
        exact this
      have : l[i] = a := of_decide_eq_true heq
      simp [List.getElem?_eq_getElem hlt, this]

/-- Translate an `L.Term (Fin n)` to `FTerm`. -/
noncomputable def termToFTerm {L : FirstOrder.Language.{0, 0}}
    (funList : List (Σ k, L.Functions k)) {n : ℕ} :
    L.Term (Fin n) → FTerm
  | .var i => .var i.val
  | .func (l := k) f args =>
      .func (symIdx funList ⟨k, f⟩) (List.ofFn fun i => termToFTerm funList (args i))

/-- Translate an `L.BoundedFormula Empty n` to `FForm`. -/
noncomputable def bfToFForm {L : FirstOrder.Language.{0, 0}}
    (funList : List (Σ k, L.Functions k))
    (relList : List (Σ k, L.Relations k)) :
    {n : ℕ} → L.BoundedFormula Empty n → FForm
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ =>
      let toF : L.Term (Empty ⊕ Fin _) → L.Term (Fin _) :=
        fun t => t.relabel (Sum.elim Empty.elim id)
      .equal (termToFTerm funList (toF t₁)) (termToFTerm funList (toF t₂))
  | _, .rel (l := k) r args =>
      let toF : L.Term (Empty ⊕ Fin _) → L.Term (Fin _) :=
        fun t => t.relabel (Sum.elim Empty.elim id)
      .rel (symIdx relList ⟨k, r⟩) (List.ofFn fun i => termToFTerm funList (toF (args i)))
  | _, .imp φ ψ => .imp (bfToFForm funList relList φ) (bfToFForm funList relList ψ)
  | n, .all φ => .all n (bfToFForm funList relList φ)

lemma termToFTerm_isPure {L : FirstOrder.Language.{0, 0}}
    (funList : List (Σ k, L.Functions k)) {n : ℕ} (t : L.Term (Fin n)) :
    (termToFTerm funList t).isPure = true := by
  induction t with
  | var _ => simp [termToFTerm, FTerm.isPure]
  | func f args ih =>
      simp only [termToFTerm, FTerm.isPure, List.all_eq_true, List.mem_ofFn]
      rintro _ ⟨i, rfl⟩
      exact ih i

lemma bfToFForm_isPure {L : FirstOrder.Language.{0, 0}}
    (funList : List (Σ k, L.Functions k))
    (relList : List (Σ k, L.Relations k)) :
    ∀ {n : ℕ} (φ : L.BoundedFormula Empty n), (bfToFForm funList relList φ).isPure = true
  | _, .falsum => rfl
  | _, .equal t₁ t₂ => by
      simp [bfToFForm, FForm.isPure, termToFTerm_isPure]
  | _, .rel r args => by
      simp only [bfToFForm, FForm.isPure, List.all_eq_true, List.mem_ofFn]
      rintro _ ⟨i, rfl⟩
      exact termToFTerm_isPure funList _
  | _, .imp φ ψ => by
      simp [bfToFForm, FForm.isPure, bfToFForm_isPure funList relList φ,
        bfToFForm_isPure funList relList ψ]
  | _, .all φ => by
      simp [bfToFForm, FForm.isPure, bfToFForm_isPure funList relList φ]

lemma termToFTerm_hasVar_ge {L : FirstOrder.Language.{0, 0}}
    (funList : List (Σ k, L.Functions k)) {n : ℕ} (t : L.Term (Fin n))
    {x : ℕ} (hx : n ≤ x) : (termToFTerm funList t).hasVar x = false := by
  induction t with
  | var i =>
      simp only [termToFTerm, FTerm.hasVar, beq_eq_false_iff_ne]
      omega
  | func f args ih =>
      simp only [termToFTerm, FTerm.hasVar, List.any_eq_false, List.mem_ofFn]
      rintro _ ⟨i, rfl⟩
      simp [ih i]

lemma bfToFForm_isFree_ge {L : FirstOrder.Language.{0, 0}}
    (funList : List (Σ k, L.Functions k))
    (relList : List (Σ k, L.Relations k)) :
    ∀ {n : ℕ} (φ : L.BoundedFormula Empty n) {x : ℕ}, n ≤ x →
      (bfToFForm funList relList φ).isFree x = false
  | _, .falsum, _, _ => rfl
  | _, .equal t₁ t₂, _, hx => by
      simp [bfToFForm, FForm.isFree, termToFTerm_hasVar_ge funList _ hx]
  | _, .rel r args, _, hx => by
      simp only [bfToFForm, FForm.isFree, List.any_eq_false, List.mem_ofFn]
      rintro _ ⟨i, rfl⟩
      simp [termToFTerm_hasVar_ge funList _ hx]
  | _, .imp φ ψ, _, hx => by
      simp [bfToFForm, FForm.isFree,
        bfToFForm_isFree_ge funList relList φ hx,
        bfToFForm_isFree_ge funList relList ψ hx]
  | n, .all φ, x, hx => by
      simp only [bfToFForm, FForm.isFree, Bool.and_eq_false_iff, bne_eq_false_iff_eq]
      by_cases hnx : n = x
      · exact Or.inl hnx
      · exact Or.inr (bfToFForm_isFree_ge funList relList φ (by omega))

lemma bfToFForm_isSent {L : FirstOrder.Language.{0, 0}}
    (funList : List (Σ k, L.Functions k))
    (relList : List (Σ k, L.Relations k))
    (φ : L.Sentence) : (bfToFForm funList relList φ).isSent :=
  fun x => bfToFForm_isFree_ge funList relList φ (Nat.zero_le x)

/-- Build an `FStruct` from an `L.Structure X` (for nonempty `X`). -/
@[reducible] noncomputable def structToFStruct {L : FirstOrder.Language.{0, 0}}
    (funList : List (Σ k, L.Functions k))
    (relList : List (Σ k, L.Relations k))
    (X : Type) [M : L.Structure X] [Inhabited X] : FStruct (mkSig funList relList) where
  carrier := X
  funMap i xs :=
    match funList[i]? with
    | some ⟨k, f⟩ =>
        M.funMap f (fun j => xs.getD j.val default)
    | none => default
  relMap i xs :=
    match relList[i]? with
    | some ⟨k, r⟩ =>
        M.RelMap r (fun j => xs.getD j.val default)
    | none => False
  cstMap _ := default

/-- Build an `L.Structure` from an `FStruct` (for nonempty carrier). -/
noncomputable def fStructToStruct {L : FirstOrder.Language.{0, 0}}
    (funList : List (Σ k, L.Functions k))
    (relList : List (Σ k, L.Relations k))
    (H : FStruct (mkSig funList relList)) : L.Structure H.carrier where
  funMap {k} f args := H.funMap (symIdx funList ⟨k, f⟩) (List.ofFn args)
  RelMap {k} r args := H.relMap (symIdx relList ⟨k, r⟩) (List.ofFn args)

@[simp] lemma FTerm.eval_var {s : Sig} (M : FStruct s) (ρ : ℕ → M.carrier) (x : ℕ) :
    (FTerm.var x).eval M ρ = ρ x := by
  unfold FTerm.eval; rfl

lemma eval_termToFTerm_of_agree {L : FirstOrder.Language.{0, 0}}
    (funList : List (Σ k, L.Functions k))
    (relList : List (Σ k, L.Relations k))
    (H : FStruct (mkSig funList relList))
    {n : ℕ} (t : L.Term (Fin n)) (ρ : ℕ → H.carrier) (xs : Fin n → H.carrier)
    (hxs : ∀ i : Fin n, ρ i.val = xs i) :
    letI : L.Structure H.carrier := fStructToStruct funList relList H
    (termToFTerm funList t).eval H ρ = t.realize xs := by
  letI : L.Structure H.carrier := fStructToStruct funList relList H
  induction t with
  | var i => simp [termToFTerm, FTerm.eval, Term.realize, hxs i]
  | func f args ih =>
      simp only [termToFTerm, FTerm.eval, Term.realize, fStructToStruct, List.map_ofFn]
      congr 1
      apply congrArg List.ofFn
      funext i
      exact ih i

lemma sat_bfToFForm_of_agree {L : FirstOrder.Language.{0, 0}}
    (funList : List (Σ k, L.Functions k))
    (relList : List (Σ k, L.Relations k))
    (H : FStruct (mkSig funList relList)) :
    ∀ {n : ℕ} (φ : L.BoundedFormula Empty n) (ρ : ℕ → H.carrier) (xs : Fin n → H.carrier),
      (∀ i : Fin n, ρ i.val = xs i) →
      letI : L.Structure H.carrier := fStructToStruct funList relList H
      ((bfToFForm funList relList φ).sat H ρ ↔ φ.Realize Empty.elim xs)
  | _, .falsum, _, _, _ => Iff.rfl
  | _, .equal t₁ t₂, ρ, xs, hxs => by
      letI : L.Structure H.carrier := fStructToStruct funList relList H
      simp only [bfToFForm, FForm.sat, BoundedFormula.realize_bdEqual]
      have hre : ∀ (t : L.Term (Empty ⊕ Fin _)),
          (t.relabel (Sum.elim Empty.elim id)).realize xs = t.realize (Sum.elim Empty.elim xs) := by
        intro t
        simp only [Term.realize_relabel]
        congr 1; funext v; cases v with
        | inl e => exact e.elim
        | inr i => rfl
      rw [eval_termToFTerm_of_agree funList relList H _ ρ xs hxs,
          eval_termToFTerm_of_agree funList relList H _ ρ xs hxs,
          hre t₁, hre t₂]
      exact Iff.rfl
  | _, .rel r args, ρ, xs, hxs => by
      letI : L.Structure H.carrier := fStructToStruct funList relList H
      simp only [bfToFForm, FForm.sat, BoundedFormula.realize_rel, fStructToStruct, List.map_ofFn]
      have hre : ∀ (t : L.Term (Empty ⊕ Fin _)),
          (t.relabel (Sum.elim Empty.elim id)).realize xs = t.realize (Sum.elim Empty.elim xs) := by
        intro t
        simp only [Term.realize_relabel]
        congr 1; funext v; cases v with
        | inl e => exact e.elim
        | inr i => rfl
      have hfun : (fun i => (termToFTerm funList ((args i).relabel (Sum.elim Empty.elim id))).eval H ρ) =
          (fun i => (args i).realize (Sum.elim Empty.elim xs)) := by
        funext i
        rw [eval_termToFTerm_of_agree funList relList H _ ρ xs hxs, hre (args i)]
      change H.relMap (symIdx relList ⟨_, r⟩)
        (List.ofFn fun i => (termToFTerm funList ((args i).relabel (Sum.elim Empty.elim id))).eval H ρ) ↔ _
      rw [hfun]
      exact Iff.rfl
  | _, .imp φ ψ, ρ, xs, hxs => by
      letI : L.Structure H.carrier := fStructToStruct funList relList H
      simp only [bfToFForm, FForm.sat, BoundedFormula.realize_imp,
        sat_bfToFForm_of_agree funList relList H φ ρ xs hxs,
        sat_bfToFForm_of_agree funList relList H ψ ρ xs hxs]
  | n, .all φ, ρ, xs, hxs => by
      letI : L.Structure H.carrier := fStructToStruct funList relList H
      simp only [bfToFForm, FForm.sat, BoundedFormula.realize_all]
      constructor <;> intro hall a
      · exact (sat_bfToFForm_of_agree funList relList H φ (Function.update ρ n a)
          (Fin.snoc xs a) fun i => by
            by_cases hi : i.val = n
            · have : i = Fin.last n := Fin.ext hi
              subst this; simp [Fin.snoc_last]
            · have hlt : i.val < n := by omega
              let j : Fin n := ⟨i.val, hlt⟩
              have hj : i = j.castSucc := Fin.ext rfl
              rw [hj, Fin.snoc_castSucc]
              have hne : j.val ≠ n := by omega
              change Function.update ρ n a j.val = xs j
              rw [Function.update_of_ne hne]
              exact hxs j).mp (hall a)
      · exact (sat_bfToFForm_of_agree funList relList H φ (Function.update ρ n a)
          (Fin.snoc xs a) fun i => by
            by_cases hi : i.val = n
            · have : i = Fin.last n := Fin.ext hi
              subst this; simp [Fin.snoc_last]
            · have hlt : i.val < n := by omega
              let j : Fin n := ⟨i.val, hlt⟩
              have hj : i = j.castSucc := Fin.ext rfl
              rw [hj, Fin.snoc_castSucc]
              have hne : j.val ≠ n := by omega
              change Function.update ρ n a j.val = xs j
              rw [Function.update_of_ne hne]
              exact hxs j).mpr (hall a)

/-- Soundness + Completeness transferred to `FirstOrder.Language`:
for any theory `T` in a finite language `L` and sentence `φ : L.Sentence`,
`T ⊨ᵇ φ ↔ Prov (bfToFForm '' T) (bfToFForm φ)`. -/
theorem entails_iff_prov {L : FirstOrder.Language.{0, 0}}
    (funList : List (Σ k, L.Functions k))
    (relList : List (Σ k, L.Relations k))
    (hfun : ∀ x, x ∈ funList) (hrel : ∀ x, x ∈ relList)
    (T : L.Theory) (φ : L.Sentence) :
    T ⊨ᵇ φ ↔ Prov (bfToFForm funList relList '' T) (bfToFForm funList relList φ) := by
  let S := bfToFForm funList relList '' T
  have hSsent : ∀ q ∈ S, q.isSent := by
    rintro _ ⟨ψ, _, rfl⟩
    exact bfToFForm_isSent funList relList ψ
  have hSpure : ∀ q ∈ S, q.isPure = true := by
    rintro _ ⟨ψ, _, rfl⟩
    exact bfToFForm_isPure funList relList ψ
  have hφsent : (bfToFForm funList relList φ).isSent :=
    bfToFForm_isSent funList relList φ
  constructor
  · intro hent
    by_contra hnp
    have hcon : Consistent (insert (bfToFForm funList relList φ).not S) := by
      intro hbad
      have hnn : Prov S (bfToFForm funList relList φ).not.not :=
        Prov.deduct (fun z => by simp [FForm.not, FForm.isFree, hφsent z]) hbad
      exact hnp (Prov.of_not_not hnn)
    obtain ⟨H, hne, hsat⟩ := completeness (mkSig funList relList)
      (insert (bfToFForm funList relList φ).not S)
      (fun q hq => by
        rcases hq with rfl | hq
        · exact fun z => by simp [FForm.not, FForm.isFree, hφsent z]
        · exact hSsent q hq)
      (fun q hq => by
        rcases hq with rfl | hq
        · simp [FForm.not, FForm.isPure, bfToFForm_isPure]
        · exact hSpure q hq)
      hcon
    letI : L.Structure H.carrier := fStructToStruct funList relList H
    have hMT : H.carrier ⊨ T := by
      rw [FirstOrder.Language.Theory.model_iff]
      intro ψ hψ
      have hq := hsat (bfToFForm funList relList ψ) (Or.inr ⟨ψ, hψ, rfl⟩)
        (fun _ => Classical.arbitrary H.carrier)
      have hψsat := (sat_bfToFForm_of_agree funList relList H ψ
        (fun _ => Classical.arbitrary H.carrier) default (fun i => i.elim0)).mp hq
      simpa [Sentence.Realize, Formula.Realize,
        Subsingleton.elim (default : Empty → H.carrier) Empty.elim] using hψsat
    haveI : H.carrier ⊨ T := hMT
    let N : T.ModelType := Theory.ModelType.of T H.carrier
    have hφH : BoundedFormula.Realize φ (default : Empty → H.carrier) (default : Fin 0 → H.carrier) :=
      hent N (default : Empty → H.carrier) (default : Fin 0 → H.carrier)
    have hnotH : (bfToFForm funList relList φ).not.sat H
        (fun _ => Classical.arbitrary H.carrier) :=
      hsat _ (Or.inl rfl) _
    exact hnotH ((sat_bfToFForm_of_agree funList relList H φ
      (fun _ => Classical.arbitrary H.carrier) default (fun i => i.elim0)).mpr
      (by simpa [Subsingleton.elim (default : Empty → H.carrier) Empty.elim] using hφH))
  · intro hprov N v₀ xs₀
    letI : Inhabited N := ⟨Classical.arbitrary N⟩
    have hT : ∀ {n : ℕ} (ρ : ℕ → N) (xs : Fin n → N),
        (∀ i : Fin n, ρ i.val = xs i) →
        ∀ (t : L.Term (Fin n)),
          (termToFTerm funList t).eval (structToFStruct funList relList N) ρ = t.realize xs := by
      intro n ρ xs hxs t
      induction t with
      | var i =>
          simp only [termToFTerm, Term.realize, FTerm.eval_var]
          exact hxs i
      | func f args ih =>
          simp only [termToFTerm, FTerm.eval, Term.realize, structToFStruct]
          rw [symIdx_spec (hfun ⟨_, f⟩)]
          dsimp only
          congr 1; funext j
          rw [List.getD_eq_getElem?_getD, List.map_ofFn, List.getElem?_ofFn]
          simp only [j.isLt, dif_pos, Option.getD_some, Function.comp_apply]
          exact ih j
    have hNagree : ∀ {n : ℕ} (ψ : L.BoundedFormula Empty n) (ρ : ℕ → N) (xs : Fin n → N),
        (∀ i : Fin n, ρ i.val = xs i) →
        ((bfToFForm funList relList ψ).sat (structToFStruct funList relList N) ρ ↔
          ψ.Realize Empty.elim xs) := by
      intro n ψ
      induction ψ with
      | falsum => intro _ _ _; exact Iff.rfl
      | equal t₁ t₂ =>
          intro ρ xs hxs
          simp only [bfToFForm, FForm.sat, BoundedFormula.realize_bdEqual]
          rw [hT ρ xs hxs, hT ρ xs hxs]
          have hre : ∀ (t : L.Term (Empty ⊕ Fin _)),
              (t.relabel (Sum.elim Empty.elim id)).realize xs = t.realize (Sum.elim Empty.elim xs) := by
            intro t
            simp only [Term.realize_relabel]
            congr 1; funext v; cases v with
            | inl e => exact e.elim
            | inr i => rfl
          rw [hre t₁, hre t₂]
          exact Iff.rfl
      | rel r args =>
          intro ρ xs hxs
          simp only [bfToFForm, FForm.sat, structToFStruct]
          rw [symIdx_spec (hrel ⟨_, r⟩)]
          dsimp only
          have hargs : (fun j : Fin _ =>
              ((List.ofFn fun i => termToFTerm funList ((args i).relabel (Sum.elim Empty.elim id))).map
                (FTerm.eval (structToFStruct funList relList N) ρ)).getD j.val (default : N)) =
              (fun j : Fin _ => (args j).realize (Sum.elim Empty.elim xs)) := by
            funext j
            rw [List.map_ofFn]
            have hget : (List.ofFn (FTerm.eval (structToFStruct funList relList N) ρ ∘ fun i =>
                termToFTerm funList ((args i).relabel (Sum.elim Empty.elim id)))).getD j.val (default : N) =
                (FTerm.eval (structToFStruct funList relList N) ρ
                  (termToFTerm funList ((args j).relabel (Sum.elim Empty.elim id)))) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
              simp only [j.isLt, dite_eq_left, Option.getD_some, Function.comp_apply]
            rw [hget, hT ρ xs hxs, Term.realize_relabel]
            congr 1; funext v; cases v with
            | inl e => exact e.elim
            | inr i => rfl
          exact (congrArg (fun f => Structure.RelMap (M := N) r f) hargs).to_iff
      | imp _ _ ih1 ih2 =>
          intro ρ xs hxs
          simp only [bfToFForm, FForm.sat, BoundedFormula.realize_imp,
            ih1 ρ xs hxs, ih2 ρ xs hxs]
      | @all m χ ih =>
          intro ρ xs hxs
          simp only [bfToFForm, FForm.sat, BoundedFormula.realize_all]
          constructor <;> intro hall (a : N)
          · exact (ih (Function.update ρ m a) (Fin.snoc xs a) fun i => by
              by_cases hi : i.val = m
              · have : i = Fin.last m := Fin.ext hi; subst this; simp
              · have hlt : i.val < m := by omega
                let j : Fin m := ⟨i.val, hlt⟩
                have hj : i = j.castSucc := Fin.ext rfl
                rw [hj, Fin.snoc_castSucc]
                have hne : j.val ≠ m := by omega
                change Function.update ρ m a j.val = xs j
                rw [Function.update_of_ne hne]
                exact hxs j).mp (hall a)
          · exact (ih (Function.update ρ m a) (Fin.snoc xs a) fun i => by
              by_cases hi : i.val = m
              · have : i = Fin.last m := Fin.ext hi; subst this; simp
              · have hlt : i.val < m := by omega
                let j : Fin m := ⟨i.val, hlt⟩
                have hj : i = j.castSucc := Fin.ext rfl
                rw [hj, Fin.snoc_castSucc]
                have hne : j.val ≠ m := by omega
                change Function.update ρ m a j.val = xs j
                rw [Function.update_of_ne hne]
                exact hxs j).mpr (hall a)
    have hsatS : ∀ q ∈ S, ∀ ρ : ℕ → N,
        q.sat (structToFStruct funList relList N) ρ := by
      rintro _ ⟨ψ, hψ, rfl⟩ ρ
      have hψN : N ⊨ ψ := by
        exact (Theory.model_iff (L := L) (T := T) (M := N)).mp inferInstance ψ hψ
      have hψ' : ψ.Realize Empty.elim xs₀ := by
        rw [Sentence.Realize, Formula.Realize] at hψN
        convert hψN using 1 <;> exact Subsingleton.elim _ _
      exact (hNagree ψ ρ xs₀ (fun i => i.elim0)).mpr hψ'
    have hφsat := Prov.sound (structToFStruct funList relList N) hprov hsatS (fun _ => Classical.arbitrary N)
    have hφN := (hNagree φ (fun _ => Classical.arbitrary N) xs₀ (fun i => i.elim0)).mp hφsat
    simpa [Subsingleton.elim v₀ Empty.elim] using hφN

end LanguageBridge

end H1Proof

namespace H1Proof

section ProofChecker

/-- A single step in a linear Hilbert derivation. -/
inductive ProofStep : Type where
  | hyp (p : FForm)
  | propK (p q : FForm)
  | propS (p q r : FForm)
  | dne (p : FForm)
  | allElim (x : ℕ) (p : FForm) (t : FTerm)
  | allDist (x : ℕ) (p q : FForm)
  | allVac (x : ℕ) (p : FForm)
  | eqRefl (t : FTerm)
  | eqSubst (x : ℕ) (p : FForm) (t₁ t₂ : FTerm)
  | mp (i j : ℕ)
  | gen (x : ℕ) (i : ℕ)
  deriving Inhabited

/-- Check one `ProofStep` against already-derived lines `seen` (newest first is NOT used;
index `i` accesses `seen[i]?`) and a boolean hypothesis tester `isHyp : FForm → Bool`.
All hypotheses accepted by `isHyp` are assumed to be sentences (`isSent`). -/
def stepOut (isHyp : FForm → Bool) (seen : List FForm) : ProofStep → Option FForm
  | .hyp p => if isHyp p then some p else none
  | .propK p q => some (.imp p (.imp q p))
  | .propS p q r => some (.imp (.imp p (.imp q r)) (.imp (.imp p q) (.imp p r)))
  | .dne p => some (.imp p.not.not p)
  | .allElim x p t => if p.freeFor x t then some (.imp (.all x p) (p.subst x t)) else none
  | .allDist x p q => some (.imp (.all x (.imp p q)) (.imp (.all x p) (.all x q)))
  | .allVac x p => if !(p.isFree x) then some (.imp p (.all x p)) else none
  | .eqRefl t => some (.equal t t)
  | .eqSubst x p t₁ t₂ =>
      if p.freeFor x t₁ && p.freeFor x t₂ then
        some (.imp (.equal t₁ t₂) (.imp (p.subst x t₁) (p.subst x t₂)))
      else none
  | .mp i j =>
      match seen[i]?, seen[j]? with
      | some (.imp p q), some p' => if p == p' then some q else none
      | _, _ => none
  | .gen x i =>
      match seen[i]? with
      | some p => some (.all x p)
      | none => none

/-- Run a linear list of proof steps starting from `seen`, returning the final `seen`. -/
def runProof (isHyp : FForm → Bool) (seen : List FForm) : List ProofStep → Option (List FForm)
  | [] => some seen
  | s :: ss =>
      match stepOut isHyp seen s with
      | some p => runProof isHyp (seen ++ [p]) ss
      | none => none

/-- Check that `steps` is a valid derivation of `goal` using hypotheses accepted by `isHyp`.
Every hypothesis accepted by `isHyp` must be a sentence (so `gen` is always sound). -/
def checkProof (isHyp : FForm → Bool) (steps : List ProofStep) (goal : FForm) : Bool :=
  match runProof isHyp [] steps with
  | some seen => seen.contains goal
  | none => false

lemma stepOut_sound {Γ : Set FForm} {isHyp : FForm → Bool} {seen : List FForm} {s : ProofStep} {p : FForm}
    (hΓ : ∀ q ∈ Γ, q.isSent)
    (hhyp : ∀ q, isHyp q = true → q ∈ Γ)
    (hseen : ∀ q ∈ seen, Prov Γ q)
    (h : stepOut isHyp seen s = some p) : Prov Γ p := by
  cases s with
  | hyp q =>
      simp only [stepOut] at h
      split_ifs at h with hb
      · cases h; exact .hyp (hhyp _ hb)
  | propK a b => cases h; exact .ax (.propK a b)
  | propS a b c => cases h; exact .ax (.propS a b c)
  | dne a => cases h; exact .ax (.dne a)
  | allElim x a t =>
      simp only [stepOut] at h
      split_ifs at h with hb
      · cases h; exact .ax (.allElim x a t hb)
  | allDist x a b => cases h; exact .ax (.allDist x a b)
  | allVac x a =>
      simp only [stepOut] at h
      split_ifs at h with hb
      · cases h
        exact .ax (.allVac x a (Bool.eq_false_iff.mpr (by simpa using hb)))
  | eqRefl t => cases h; exact .ax (.eqRefl t)
  | eqSubst x a t₁ t₂ =>
      simp only [stepOut] at h
      split_ifs at h with hb
      · cases h
        simp only [Bool.and_eq_true] at hb
        exact .ax (.eqSubst x a t₁ t₂ hb.1 hb.2)
  | mp i j =>
      simp only [stepOut] at h
      cases hi : seen[i]? with
      | none => simp [hi] at h
      | some f =>
          cases f with
          | imp a b =>
              cases hj : seen[j]? with
              | none => simp [hi, hj] at h
              | some a' =>
                  simp only [hi, hj] at h
                  split_ifs at h with heq
                  · cases h
                    have : a = a' := by
                      simpa [FForm.beq_eq_true] using heq
                    subst this
                    exact .mp (hseen _ (List.mem_of_getElem? hi))
                              (hseen _ (List.mem_of_getElem? hj))
          | _ => simp [hi] at h
  | gen x i =>
      simp only [stepOut] at h
      cases hi : seen[i]? with
      | none => simp [hi] at h
      | some a =>
          simp only [hi] at h
          cases h
          exact .gen (fun q hq => hΓ q hq x) (hseen _ (List.mem_of_getElem? hi))

lemma runProof_sound {Γ : Set FForm} {isHyp : FForm → Bool} {seen seen' : List FForm}
    {steps : List ProofStep}
    (hΓ : ∀ q ∈ Γ, q.isSent)
    (hhyp : ∀ q, isHyp q = true → q ∈ Γ)
    (hseen : ∀ q ∈ seen, Prov Γ q)
    (h : runProof isHyp seen steps = some seen') :
    ∀ q ∈ seen', Prov Γ q := by
  induction steps generalizing seen with
  | nil => simp [runProof] at h; subst h; exact hseen
  | cons s ss ih =>
      simp only [runProof] at h
      cases hs : stepOut isHyp seen s with
      | none => simp [hs] at h
      | some p =>
          simp only [hs] at h
          apply ih _ h
          intro q hq
          simp only [List.mem_append, List.mem_singleton] at hq
          exact hq.elim (hseen q) (fun heq => heq ▸ stepOut_sound hΓ hhyp hseen hs)

lemma checkProof_sound {Γ : Set FForm} {isHyp : FForm → Bool} {steps : List ProofStep} {goal : FForm}
    (hΓ : ∀ q ∈ Γ, q.isSent)
    (hhyp : ∀ q, isHyp q = true → q ∈ Γ)
    (h : checkProof isHyp steps goal = true) : Prov Γ goal := by
  simp only [checkProof] at h
  cases hr : runProof isHyp [] steps with
  | none => simp [hr] at h
  | some seen =>
      simp only [hr, List.contains_iff_mem, decide_eq_true_eq] at h
      exact runProof_sound hΓ hhyp (fun _ hq => by cases hq) hr goal h

lemma runProof_append {isHyp : FForm → Bool} {seen seen₁ seen₂ : List FForm}
    {s₁ s₂ : List ProofStep}
    (h1 : runProof isHyp seen s₁ = some seen₁)
    (h2 : runProof isHyp seen₁ s₂ = some seen₂) :
    runProof isHyp seen (s₁ ++ s₂) = some seen₂ := by
  induction s₁ generalizing seen with
  | nil => simp [runProof] at h1; subst h1; exact h2
  | cons s ss ih =>
      simp only [runProof] at h1 ⊢
      cases hs : stepOut isHyp seen s with
      | none => simp [hs] at h1
      | some p =>
          simp only [hs] at h1
          rw [List.cons_append, runProof, hs]
          exact ih h1

lemma stepOut_mono {isHyp₁ isHyp₂ : FForm → Bool}
    (hm : ∀ q, isHyp₁ q = true → isHyp₂ q = true)
    {seen : List FForm} {s : ProofStep} {p : FForm}
    (h : stepOut isHyp₁ seen s = some p) : stepOut isHyp₂ seen s = some p := by
  cases s with
  | hyp q =>
      simp only [stepOut] at h ⊢
      split_ifs at h with hb
      · cases h; rw [ite_eq_left (hm _ hb)]
  | propK _ _ => exact h
  | propS _ _ _ => exact h
  | dne _ => exact h
  | allElim _ _ _ => exact h
  | allDist _ _ _ => exact h
  | allVac _ _ => exact h
  | eqRefl _ => exact h
  | eqSubst _ _ _ _ => exact h
  | mp _ _ => exact h
  | gen _ _ => exact h

lemma runProof_mono {isHyp₁ isHyp₂ : FForm → Bool}
    (hm : ∀ q, isHyp₁ q = true → isHyp₂ q = true)
    {seen seen' : List FForm} {steps : List ProofStep}
    (h : runProof isHyp₁ seen steps = some seen') :
    runProof isHyp₂ seen steps = some seen' := by
  induction steps generalizing seen with
  | nil => exact h
  | cons s ss ih =>
      simp only [runProof] at h ⊢
      cases hs : stepOut isHyp₁ seen s with
      | none => simp [hs] at h
      | some p =>
          simp only [hs] at h
          rw [stepOut_mono hm hs]
          exact ih h

/-- Completeness of `checkProof`: any `Prov Γ goal` yields a finite list of hypotheses
`Δ ⊆ Γ` and a proof `steps` that passes `checkProof` for any `isHyp` accepting `Δ`. -/
lemma exists_proofSteps_of_prov {Γ : Set FForm} {goal : FForm} (h : Prov Γ goal) :
    ∃ (Δ : Finset FForm) (steps : List ProofStep),
      (Δ : Set FForm) ⊆ Γ ∧
      ∀ (isHyp : FForm → Bool), (∀ q ∈ Δ, isHyp q = true) →
        checkProof isHyp steps goal = true := by
  classical
  have aux : ∀ {g : FForm}, Prov Γ g →
      ∃ (Δ : Finset FForm), (Δ : Set FForm) ⊆ Γ ∧
      ∀ (seen : List FForm),
        ∃ (steps : List ProofStep) (seen' : List FForm),
          runProof (fun q => decide (q ∈ Δ)) seen steps = some seen' ∧
          (∀ q ∈ seen, q ∈ seen') ∧
          (∀ i, i < seen.length → seen'[i]? = seen[i]?) ∧
          g ∈ seen' := by
    intro g hg
    induction hg with
    | @hyp q hq =>
        refine ⟨{q}, by simpa using hq, fun seen => ?_⟩
        refine ⟨[.hyp q], seen ++ [q], ?_, ?_, ?_, ?_⟩
        · simp [runProof, stepOut]
        · intro r hr; simp [hr]
        · intro i hi; simp [List.getElem?_append_left hi]
        · simp
    | ax ha =>
        refine ⟨∅, by simp, fun seen => ?_⟩
        cases ha with
        | propK a b =>
            exact ⟨[.propK a b], seen ++ [.imp a (.imp b a)],
              by simp [runProof, stepOut], fun r hr => by simp [hr],
              fun i hi => by simp [List.getElem?_append_left hi], by simp⟩
        | propS a b c =>
            exact ⟨[.propS a b c], seen ++ [.imp (.imp a (.imp b c)) (.imp (.imp a b) (.imp a c))],
              by simp [runProof, stepOut], fun r hr => by simp [hr],
              fun i hi => by simp [List.getElem?_append_left hi], by simp⟩
        | dne a =>
            exact ⟨[.dne a], seen ++ [.imp a.not.not a],
              by simp [runProof, stepOut], fun r hr => by simp [hr],
              fun i hi => by simp [List.getElem?_append_left hi], by simp⟩
        | allElim x a t hff =>
            exact ⟨[.allElim x a t], seen ++ [.imp (.all x a) (a.subst x t)],
              by simp [runProof, stepOut, hff], fun r hr => by simp [hr],
              fun i hi => by simp [List.getElem?_append_left hi], by simp⟩
        | allDist x a b =>
            exact ⟨[.allDist x a b], seen ++ [.imp (.all x (.imp a b)) (.imp (.all x a) (.all x b))],
              by simp [runProof, stepOut], fun r hr => by simp [hr],
              fun i hi => by simp [List.getElem?_append_left hi], by simp⟩
        | allVac x a hnf =>
            exact ⟨[.allVac x a], seen ++ [.imp a (.all x a)],
              by simp [runProof, stepOut, hnf], fun r hr => by simp [hr],
              fun i hi => by simp [List.getElem?_append_left hi], by simp⟩
        | eqRefl t =>
            exact ⟨[.eqRefl t], seen ++ [.equal t t],
              by simp [runProof, stepOut], fun r hr => by simp [hr],
              fun i hi => by simp [List.getElem?_append_left hi], by simp⟩
        | eqSubst x a t₁ t₂ h1 h2 =>
            exact ⟨[.eqSubst x a t₁ t₂], seen ++ [.imp (.equal t₁ t₂) (.imp (a.subst x t₁) (a.subst x t₂))],
              by simp [runProof, stepOut, h1, h2], fun r hr => by simp [hr],
              fun i hi => by simp [List.getElem?_append_left hi], by simp⟩
    | @mp a b _ _ ih1 ih2 =>
        obtain ⟨Δ₁, hsub₁, h1⟩ := ih1
        obtain ⟨Δ₂, hsub₂, h2⟩ := ih2
        refine ⟨Δ₁ ∪ Δ₂, by
          intro q hq
          simp only [Finset.coe_union, Set.mem_union] at hq
          exact hq.elim (fun x => hsub₁ x) (fun x => hsub₂ x), fun seen => ?_⟩
        obtain ⟨s₁, seen₁, hr₁, hm₁, hidx₁, hmem₁⟩ := h1 seen
        obtain ⟨s₂, seen₂, hr₂, hm₂, hidx₂, hmem₂⟩ := h2 seen₁
        have hr₁' := runProof_mono (fun q hq => by
          have : q ∈ Δ₁ := of_decide_eq_true hq
          exact decide_eq_true (Finset.mem_union_left Δ₂ this)) hr₁
        have hr₂' := runProof_mono (fun q hq => by
          have : q ∈ Δ₂ := of_decide_eq_true hq
          exact decide_eq_true (Finset.mem_union_right Δ₁ this)) hr₂
        have hmem₁' : FForm.imp a b ∈ seen₂ := hm₂ _ hmem₁
        obtain ⟨i, hi, hei⟩ := List.getElem_of_mem hmem₁'
        obtain ⟨j, hj, hej⟩ := List.getElem_of_mem hmem₂
        have hstep : stepOut (fun q => decide (q ∈ Δ₁ ∪ Δ₂)) seen₂ (.mp i j) = some b := by
          simp [stepOut, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, hei, hej]
        refine ⟨s₁ ++ s₂ ++ [.mp i j], seen₂ ++ [b], ?_, ?_, ?_, by simp⟩
        · exact runProof_append (runProof_append hr₁' hr₂') (by rw [runProof, hstep]; rfl)
        · intro r hr; simp [hm₂ _ (hm₁ _ hr)]
        · intro k hk
          have hk1 : k < seen₁.length := by
            by_contra hle
            have hnone : seen₁[k]? = none := List.getElem?_eq_none (by omega)
            rw [hidx₁ k hk, List.getElem?_eq_getElem hk] at hnone
            cases hnone
          have hk2 : k < seen₂.length := by
            by_contra hle
            have hnone : seen₂[k]? = none := List.getElem?_eq_none (by omega)
            rw [hidx₂ k hk1, List.getElem?_eq_getElem hk1] at hnone
            cases hnone
          rw [List.getElem?_append_left hk2, hidx₂ k hk1, hidx₁ k hk]
    | @gen x a _ _ ih =>
        obtain ⟨Δ, hsub, h1⟩ := ih
        refine ⟨Δ, hsub, fun seen => ?_⟩
        obtain ⟨s₁, seen₁, hr₁, hm₁, hidx₁, hmem₁⟩ := h1 seen
        obtain ⟨i, hi, hei⟩ := List.getElem_of_mem hmem₁
        have hstep : stepOut (fun q => decide (q ∈ Δ)) seen₁ (.gen x i) = some (.all x a) := by
          simp [stepOut, List.getElem?_eq_getElem hi, hei]
        refine ⟨s₁ ++ [.gen x i], seen₁ ++ [.all x a], ?_, ?_, ?_, by simp⟩
        · exact runProof_append hr₁ (by simp [runProof, hstep])
        · intro r hr; simp [hm₁ _ hr]
        · intro k hk
          have hk1 : k < seen₁.length := by
            by_contra hle
            have hnone : seen₁[k]? = none := List.getElem?_eq_none (by omega)
            rw [hidx₁ k hk, List.getElem?_eq_getElem hk] at hnone
            cases hnone
          rw [List.getElem?_append_left hk1, hidx₁ k hk]
  obtain ⟨Δ, hsub, h1⟩ := aux h
  obtain ⟨steps, seen, hr, _, _, hmem⟩ := h1 []
  refine ⟨Δ, steps, hsub, fun isHyp hΔ => ?_⟩
  have hr' := runProof_mono (fun q hq => hΔ q (of_decide_eq_true hq)) hr
  simp [checkProof, hr', List.contains_iff_mem, hmem]

end ProofChecker

end H1Proof


-- ===== H1_comp.lean =====
/-!
Pool-based `Primrec` checker for `OMA.R_mo_483443_R2.H1`.
Every proof/translation witness is encoded solely using `List ℕ` and `List (List ℕ)`
so `Primrec` is proved with built-in Mathlib combinators only (no custom `Primcodable`).
-/

namespace H1Comp

/-- Extract a `ℕ` from a `List ℕ` at index `k`, defaulting to `0`. -/
def nthNat (xs : List ℕ) (k : ℕ) : ℕ :=
  Option.casesOn xs[k]? 0 id

/-- Extract a `List ℕ` from a `List (List ℕ)` at index `k`, defaulting to `[]`. -/
def nthList (xss : List (List ℕ)) (k : ℕ) : List ℕ :=
  Option.casesOn xss[k]? [] id

lemma primrec_nthNat : Primrec₂ nthNat :=
  Primrec.option_casesOn Primrec.list_getElem? (Primrec.const 0)
    (Primrec₂.right : Primrec₂ fun (_ : List ℕ × ℕ) (n : ℕ) => n)

lemma primrec_nthList : Primrec₂ nthList :=
  Primrec.option_casesOn Primrec.list_getElem? (Primrec.const [])
    (Primrec₂.right : Primrec₂ fun (_ : List (List ℕ) × ℕ) (l : List ℕ) => l)

lemma primrec_nthNat' {α : Type} [Primcodable α] {f : α → List ℕ} {g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => nthNat (f a) (g a)) :=
  primrec_nthNat.comp hf hg

lemma primrec_nthList' {α : Type} [Primcodable α] {f : α → List (List ℕ)} {g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => nthList (f a) (g a)) :=
  primrec_nthList.comp hf hg

lemma primrec_eqBool {α β : Type} [Primcodable α] [Primcodable β] [DecidableEq β]
    {f g : α → β} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => decide (f a = g a)) :=
  (Primrec.eq (α := β)).decide.comp hf hg

lemma primrec_ltBool {α : Type} [Primcodable α] {f g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => decide (f a < g a)) :=
  Primrec.nat_lt.decide.comp hf hg

lemma primrec_and {α : Type} [Primcodable α] {f g : α → Bool}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => f a && g a) :=
  (Primrec.cond hf hg (Primrec.const false)).of_eq fun a => by
    cases f a <;> cases g a <;> rfl

lemma primrec_or {α : Type} [Primcodable α] {f g : α → Bool}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => f a || g a) :=
  (Primrec.cond hf (Primrec.const true) hg).of_eq fun a => by
    cases f a <;> cases g a <;> rfl

lemma primrec_not {α : Type} [Primcodable α] {f : α → Bool}
    (hf : Primrec f) : Primrec (fun a => !(f a)) :=
  (Primrec.cond hf (Primrec.const false) (Primrec.const true)).of_eq fun a => by
    cases f a <;> rfl

lemma primrec_condBool {α : Type} [Primcodable α] {c f g : α → Bool}
    (hc : Primrec c) (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => if c a then f a else g a) :=
  (Primrec.cond hc hf hg).of_eq fun a => by
    cases c a <;> rfl

/-- Helper: `Primrec` for `xs.drop k`. -/
lemma primrec_list_drop : Primrec₂ (fun (xs : List ℕ) (k : ℕ) => xs.drop k) := by
  have hfold_tail : ∀ (n : ℕ) (l : List ℕ),
      ((List.range n).foldl (fun acc _ => acc.tail) l).tail =
      (List.range n).foldl (fun acc _ => acc.tail) l.tail := by
    intro n
    induction n with
    | zero => intro l; simp
    | succ n ihn =>
        intro l
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
            List.foldl_append, List.foldl_cons, List.foldl_nil, ihn]
  have hdrop : ∀ (xs : List ℕ) (k : ℕ), xs.drop k = (List.range k).foldl (fun l _ => l.tail) xs := by
    intro xs k
    induction k generalizing xs with
    | zero => simp
    | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        cases xs with
        | nil =>
            simp only [List.drop_nil]
            rw [hfold_tail k [], List.tail_nil, ← ih []]
            simp
        | cons a as =>
            simp only [List.drop_succ_cons]
            rw [ih as, hfold_tail k (a :: as)]
            rfl
  have hstep : Primrec₂ (fun (_ : List ℕ × ℕ) (p : List ℕ × ℕ) => p.1.tail) :=
    Primrec.list_tail.comp (Primrec.fst.comp Primrec.snd)
  have hpr : Primrec₂ (fun (xs : List ℕ) (k : ℕ) =>
      (List.range k).foldl (fun l _ => l.tail) xs) :=
    Primrec.list_foldl (Primrec.list_range.comp Primrec.snd) Primrec.fst hstep
  exact hpr.of_eq fun xs k => (hdrop xs k).symm

/-- `List.zip` via `foldl` over `List.range (min xs.length ys.length)`. -/
lemma primrec_list_zip_nat : Primrec₂ (fun (xs ys : List ℕ) => xs.zip ys) := by
  have hzip : ∀ (xs ys : List ℕ),
      xs.zip ys = (List.range (min xs.length ys.length)).map (fun i => (nthNat xs i, nthNat ys i)) := by
    intro xs ys
    apply List.ext_getElem
    · simp [List.length_zip]
    · intro i hi1 hi2
      simp only [List.length_zip] at hi1
      have h1 : i < xs.length := lt_of_lt_of_le hi1 (min_le_left _ _)
      have h2 : i < ys.length := lt_of_lt_of_le hi1 (min_le_right _ _)
      simp [List.getElem_zip, nthNat, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]
  have hlen : Primrec (fun (p : List ℕ × List ℕ) => min p.1.length p.2.length) :=
    Primrec.nat_min.comp (Primrec.list_length.comp Primrec.fst)
                         (Primrec.list_length.comp Primrec.snd)
  have hfn : Primrec₂ (fun (p : List ℕ × List ℕ) (i : ℕ) => (nthNat p.1 i, nthNat p.2 i)) :=
    Primrec.pair (primrec_nthNat.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
                 (primrec_nthNat.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have hmap : Primrec₂ (fun (xs ys : List ℕ) =>
      (List.range (min xs.length ys.length)).map (fun i => (nthNat xs i, nthNat ys i))) :=
    Primrec.list_map (Primrec.list_range.comp hlen) hfn
  exact hmap.of_eq fun xs ys => (hzip xs ys).symm

/-- Flatten a list of `List ℕ` indexed by `idxs` into `tbl`. -/
def gatherCodes (tbl : List (List ℕ)) (idxs : List ℕ) : List ℕ :=
  idxs.foldl (fun acc i => acc ++ nthList tbl i) []

lemma primrec_gatherCodes : Primrec₂ gatherCodes := by
  unfold gatherCodes
  have hstep : Primrec₂ (fun (a : List (List ℕ) × List ℕ) (s : List ℕ × ℕ) =>
      s.1 ++ nthList a.1 s.2) :=
    Primrec.list_append.comp (Primrec.fst.comp Primrec.snd)
      (primrec_nthList.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
  exact Primrec.list_foldl Primrec.snd (Primrec.const []) hstep

/-- Boolean membership of `row` in `rel`. -/
def memRow (rel : List (List ℕ)) (row : List ℕ) : Bool :=
  rel.any (fun r => decide (r = row))

lemma primrec_memRow : Primrec₂ memRow := by
  unfold memRow
  have hpred : Primrec₂ (fun (p : List (List ℕ) × List ℕ) (r : List ℕ) => decide (r = p.2)) :=
    (Primrec.eq (α := List ℕ)).decide.comp Primrec.snd (Primrec.snd.comp Primrec.fst)
  exact Primrec.list_any Primrec.fst hpred

lemma memRow_eq_true {rel : List (List ℕ)} {row : List ℕ} :
    memRow rel row = true ↔ row ∈ rel := by
  simp only [memRow, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨r, hr, rfl⟩; exact hr
  · intro h; exact ⟨row, h, rfl⟩

lemma primrec_list_mk3 {α : Type} [Primcodable α] {f1 f2 f3 : α → ℕ}
    (h1 : Primrec f1) (h2 : Primrec f2) (h3 : Primrec f3) :
    Primrec (fun a => [f1 a, f2 a, f3 a]) :=
  Primrec.list_cons.comp h1
    (Primrec.list_cons.comp h2
      (Primrec.list_cons.comp h3 (Primrec.const [])))

lemma primrec_list_mk4 {α : Type} [Primcodable α] {f1 f2 f3 f4 : α → ℕ}
    (h1 : Primrec f1) (h2 : Primrec f2) (h3 : Primrec f3) (h4 : Primrec f4) :
    Primrec (fun a => [f1 a, f2 a, f3 a, f4 a]) :=
  Primrec.list_cons.comp h1 (primrec_list_mk3 h2 h3 h4)

lemma primrec_list_mk5 {α : Type} [Primcodable α] {f1 f2 f3 f4 f5 : α → ℕ}
    (h1 : Primrec f1) (h2 : Primrec f2) (h3 : Primrec f3) (h4 : Primrec f4) (h5 : Primrec f5) :
    Primrec (fun a => [f1 a, f2 a, f3 a, f4 a, f5 a]) :=
  Primrec.list_cons.comp h1 (primrec_list_mk4 h2 h3 h4 h5)

lemma primrec_all_lt_range {α : Type} [Primcodable α] {fl : α → List ℕ} {fb : α → ℕ}
    (hl : Primrec fl) (hb : Primrec fb) :
    Primrec (fun a => (fl a).all (fun x => decide (x < fb a))) :=
  Primrec.list_all hl (primrec_ltBool Primrec.snd (hb.comp Primrec.fst))

/-- Check `hasVarR` rows: `[t, x, b]` where `b ∈ {0, 1}`. -/
def checkHasVarR (terms hasVarR : List (List ℕ)) : Bool :=
  hasVarR.all fun row =>
    let t := nthNat row 0
    let x := nthNat row 1
    let b := nthNat row 2
    let node := nthList terms t
    let tag := nthNat node 0
    let args := node.drop 2
    decide (row.length = 3) &&
    if decide (tag = 0) then
      decide (node.length = 2) && decide (b = if nthNat node 1 = x then 1 else 0)
    else if decide (tag = 1) then
      decide (2 ≤ node.length) &&
      args.all (fun a => decide (a < t)) &&
      if decide (b = 1) then
        args.any (fun a => memRow hasVarR [a, x, 1])
      else
        decide (b = 0) && args.all (fun a => memRow hasVarR [a, x, 0])
    else if decide (tag = 5) then
      decide (node.length = 2) && decide (b = 0)
    else false

lemma primrec_checkHasVarR : Primrec₂ checkHasVarR := by
  unfold checkHasVarR
  set_option linter.unusedVariables false in
  have ht : Primrec (fun (p : (List (List ℕ) × List (List ℕ)) × List ℕ) => nthNat p.2 0) :=
    primrec_nthNat' Primrec.snd (Primrec.const 0)
  have hx : Primrec (fun (p : (List (List ℕ) × List (List ℕ)) × List ℕ) => nthNat p.2 1) :=
    primrec_nthNat' Primrec.snd (Primrec.const 1)
  have hb : Primrec (fun (p : (List (List ℕ) × List (List ℕ)) × List ℕ) => nthNat p.2 2) :=
    primrec_nthNat' Primrec.snd (Primrec.const 2)
  have hnode : Primrec (fun (p : (List (List ℕ) × List (List ℕ)) × List ℕ) =>
      nthList p.1.1 (nthNat p.2 0)) :=
    primrec_nthList' (Primrec.fst.comp Primrec.fst) ht
  have htag : Primrec (fun (p : (List (List ℕ) × List (List ℕ)) × List ℕ) =>
      nthNat (nthList p.1.1 (nthNat p.2 0)) 0) :=
    primrec_nthNat' hnode (Primrec.const 0)
  have hargs : Primrec (fun (p : (List (List ℕ) × List (List ℕ)) × List ℕ) =>
      (nthList p.1.1 (nthNat p.2 0)).drop 2) :=
    primrec_list_drop.comp hnode (Primrec.const 2)
  have h0 : Primrec (fun (p : (List (List ℕ) × List (List ℕ)) × List ℕ) =>
      decide ((nthList p.1.1 (nthNat p.2 0)).length = 2) &&
      decide (nthNat p.2 2 = if nthNat (nthList p.1.1 (nthNat p.2 0)) 1 = nthNat p.2 1 then 1 else 0)) :=
    primrec_and
      (primrec_eqBool (Primrec.list_length.comp hnode) (Primrec.const 2))
      (primrec_eqBool hb
        (Primrec.ite (Primrec.eq.comp (primrec_nthNat' hnode (Primrec.const 1)) hx)
          (Primrec.const 1) (Primrec.const 0)))
  have h1_any : Primrec (fun (p : (List (List ℕ) × List (List ℕ)) × List ℕ) =>
      ((nthList p.1.1 (nthNat p.2 0)).drop 2).any
        (fun a => memRow p.1.2 [a, nthNat p.2 1, 1])) :=
    Primrec.list_any hargs
      (primrec_memRow.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (primrec_list_mk3 Primrec.snd (hx.comp Primrec.fst) (Primrec.const 1)))
  have h1_all : Primrec (fun (p : (List (List ℕ) × List (List ℕ)) × List ℕ) =>
      ((nthList p.1.1 (nthNat p.2 0)).drop 2).all
        (fun a => memRow p.1.2 [a, nthNat p.2 1, 0])) :=
    Primrec.list_all hargs
      (primrec_memRow.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (primrec_list_mk3 Primrec.snd (hx.comp Primrec.fst) (Primrec.const 0)))
  have h1 : Primrec (fun (p : (List (List ℕ) × List (List ℕ)) × List ℕ) =>
      decide (2 ≤ (nthList p.1.1 (nthNat p.2 0)).length) &&
      ((nthList p.1.1 (nthNat p.2 0)).drop 2).all (fun a => decide (a < nthNat p.2 0)) &&
      if decide (nthNat p.2 2 = 1) then
        ((nthList p.1.1 (nthNat p.2 0)).drop 2).any (fun a => memRow p.1.2 [a, nthNat p.2 1, 1])
      else
        decide (nthNat p.2 2 = 0) &&
        ((nthList p.1.1 (nthNat p.2 0)).drop 2).all (fun a => memRow p.1.2 [a, nthNat p.2 1, 0])) :=
    primrec_and
      (primrec_and (Primrec.nat_le.decide.comp (Primrec.const 2) (Primrec.list_length.comp hnode))
                   (primrec_all_lt_range hargs ht))
      (primrec_condBool (primrec_eqBool hb (Primrec.const 1)) h1_any
        (primrec_and (primrec_eqBool hb (Primrec.const 0)) h1_all))
  have hbody : Primrec₂ (fun (a : List (List ℕ) × List (List ℕ)) (row : List ℕ) =>
      decide (row.length = 3) &&
      if decide (nthNat (nthList a.1 (nthNat row 0)) 0 = 0) then
        decide ((nthList a.1 (nthNat row 0)).length = 2) &&
        decide (nthNat row 2 = if nthNat (nthList a.1 (nthNat row 0)) 1 = nthNat row 1 then 1 else 0)
      else if decide (nthNat (nthList a.1 (nthNat row 0)) 0 = 1) then
        decide (2 ≤ (nthList a.1 (nthNat row 0)).length) &&
        ((nthList a.1 (nthNat row 0)).drop 2).all (fun a' => decide (a' < nthNat row 0)) &&
        if decide (nthNat row 2 = 1) then
          ((nthList a.1 (nthNat row 0)).drop 2).any (fun a' => memRow a.2 [a', nthNat row 1, 1])
        else
          decide (nthNat row 2 = 0) &&
          ((nthList a.1 (nthNat row 0)).drop 2).all (fun a' => memRow a.2 [a', nthNat row 1, 0])
      else if decide (nthNat (nthList a.1 (nthNat row 0)) 0 = 5) then
        decide ((nthList a.1 (nthNat row 0)).length = 2) && decide (nthNat row 2 = 0)
      else false) :=
    primrec_and (primrec_eqBool (Primrec.list_length.comp Primrec.snd) (Primrec.const 3))
      (primrec_condBool (primrec_eqBool htag (Primrec.const 0)) h0
        (primrec_condBool (primrec_eqBool htag (Primrec.const 1)) h1
          (primrec_condBool (primrec_eqBool htag (Primrec.const 5))
            (primrec_and (primrec_eqBool (Primrec.list_length.comp hnode) (Primrec.const 2))
                         (primrec_eqBool hb (Primrec.const 0)))
            (Primrec.const false))))
  exact Primrec.list_all Primrec.snd hbody

end H1Comp

namespace H1Comp

/-- Check `tSubstR` rows: `[t, x, u, t']`. -/
def checkTSubstR (terms tSubstR : List (List ℕ)) : Bool :=
  tSubstR.all fun row =>
    let t := nthNat row 0
    let x := nthNat row 1
    let u := nthNat row 2
    let t' := nthNat row 3
    let node := nthList terms t
    let node' := nthList terms t'
    let tag := nthNat node 0
    let args := node.drop 2
    let args' := node'.drop 2
    decide (row.length = 4) &&
    if decide (tag = 0) then
      decide (node.length = 2) &&
      if decide (nthNat node 1 = x) then decide (t' = u) else decide (t' = t)
    else if decide (tag = 1) then
      decide (2 ≤ node.length) &&
      decide (2 ≤ node'.length) &&
      decide (nthNat node' 0 = 1) &&
      decide (nthNat node 1 = nthNat node' 1) &&
      decide (args.length = args'.length) &&
      args.all (fun a => decide (a < t)) &&
      (args.zip args').all (fun p => memRow tSubstR [p.1, x, u, p.2])
    else if decide (tag = 5) then
      decide (node.length = 2) && decide (t' = t)
    else false

lemma primrec_checkTSubstR : Primrec₂ checkTSubstR := by
  unfold checkTSubstR
  have ht : Primrec (fun (p : (List (List ℕ) × List (List ℕ)) × List ℕ) => nthNat p.2 0) :=
    primrec_nthNat' Primrec.snd (Primrec.const 0)
  have hx : Primrec (fun (p : (List (List ℕ) × List (List ℕ)) × List ℕ) => nthNat p.2 1) :=
    primrec_nthNat' Primrec.snd (Primrec.const 1)
  have hu : Primrec (fun (p : (List (List ℕ) × List (List ℕ)) × List ℕ) => nthNat p.2 2) :=
    primrec_nthNat' Primrec.snd (Primrec.const 2)
  have ht' : Primrec (fun (p : (List (List ℕ) × List (List ℕ)) × List ℕ) => nthNat p.2 3) :=
    primrec_nthNat' Primrec.snd (Primrec.const 3)
  have hnode : Primrec (fun (p : (List (List ℕ) × List (List ℕ)) × List ℕ) =>
      nthList p.1.1 (nthNat p.2 0)) :=
    primrec_nthList' (Primrec.fst.comp Primrec.fst) ht
  have hnode' : Primrec (fun (p : (List (List ℕ) × List (List ℕ)) × List ℕ) =>
      nthList p.1.1 (nthNat p.2 3)) :=
    primrec_nthList' (Primrec.fst.comp Primrec.fst) ht'
  have htag : Primrec (fun (p : (List (List ℕ) × List (List ℕ)) × List ℕ) =>
      nthNat (nthList p.1.1 (nthNat p.2 0)) 0) :=
    primrec_nthNat' hnode (Primrec.const 0)
  have hargs : Primrec (fun (p : (List (List ℕ) × List (List ℕ)) × List ℕ) =>
      (nthList p.1.1 (nthNat p.2 0)).drop 2) :=
    primrec_list_drop.comp hnode (Primrec.const 2)
  have hargs' : Primrec (fun (p : (List (List ℕ) × List (List ℕ)) × List ℕ) =>
      (nthList p.1.1 (nthNat p.2 3)).drop 2) :=
    primrec_list_drop.comp hnode' (Primrec.const 2)
  have h0 := primrec_and
    (primrec_eqBool (Primrec.list_length.comp hnode) (Primrec.const 2))
    (primrec_condBool (primrec_eqBool (primrec_nthNat' hnode (Primrec.const 1)) hx)
      (primrec_eqBool ht' hu) (primrec_eqBool ht' ht))
  have hzip := primrec_list_zip_nat.comp hargs hargs'
  have hall_zip : Primrec (fun (p : (List (List ℕ) × List (List ℕ)) × List ℕ) =>
      ((nthList p.1.1 (nthNat p.2 0)).drop 2 |>.zip ((nthList p.1.1 (nthNat p.2 3)).drop 2)).all
        (fun q => memRow p.1.2 [q.1, nthNat p.2 1, nthNat p.2 2, q.2])) :=
    Primrec.list_all hzip
      (primrec_memRow.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (primrec_list_mk4 (Primrec.fst.comp Primrec.snd) (hx.comp Primrec.fst)
          (hu.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)))
  have h1 := primrec_and
    (primrec_and
      (primrec_and
        (primrec_and
          (primrec_and
            (primrec_and
              (Primrec.nat_le.decide.comp (Primrec.const 2) (Primrec.list_length.comp hnode))
              (Primrec.nat_le.decide.comp (Primrec.const 2) (Primrec.list_length.comp hnode')))
            (primrec_eqBool (primrec_nthNat' hnode' (Primrec.const 0)) (Primrec.const 1)))
          (primrec_eqBool (primrec_nthNat' hnode (Primrec.const 1))
                          (primrec_nthNat' hnode' (Primrec.const 1))))
        (primrec_eqBool (Primrec.list_length.comp hargs) (Primrec.list_length.comp hargs')))
      (primrec_all_lt_range hargs ht))
    hall_zip
  have h5_ts := primrec_and (primrec_eqBool (Primrec.list_length.comp hnode) (Primrec.const 2))
    (primrec_eqBool ht' ht)
  have hbody := primrec_and (primrec_eqBool (Primrec.list_length.comp Primrec.snd) (Primrec.const 4))
    (primrec_condBool (primrec_eqBool htag (Primrec.const 0)) h0
      (primrec_condBool (primrec_eqBool htag (Primrec.const 1)) h1
        (primrec_condBool (primrec_eqBool htag (Primrec.const 5)) h5_ts (Primrec.const false))))
  exact Primrec.list_all Primrec.snd hbody

/-- Check `isFreeR` rows: `[p, x, b]`. -/
def checkIsFreeR (forms hasVarR isFreeR : List (List ℕ)) : Bool :=
  isFreeR.all fun row =>
    let p := nthNat row 0
    let x := nthNat row 1
    let b := nthNat row 2
    let node := nthList forms p
    let tag := nthNat node 0
    let args := node.drop 2
    decide (row.length = 3) &&
    if decide (tag = 0) then
      decide (node.length = 1) && decide (b = 0)
    else if decide (tag = 1) then
      decide (node.length = 3) &&
      if decide (b = 1) then
        memRow hasVarR [nthNat node 1, x, 1] || memRow hasVarR [nthNat node 2, x, 1]
      else
        decide (b = 0) && memRow hasVarR [nthNat node 1, x, 0] && memRow hasVarR [nthNat node 2, x, 0]
    else if decide (tag = 2) then
      decide (2 ≤ node.length) &&
      if decide (b = 1) then
        args.any (fun a => memRow hasVarR [a, x, 1])
      else
        decide (b = 0) && args.all (fun a => memRow hasVarR [a, x, 0])
    else if decide (tag = 3) then
      decide (node.length = 3) &&
      decide (nthNat node 1 < p) && decide (nthNat node 2 < p) &&
      if decide (b = 1) then
        memRow isFreeR [nthNat node 1, x, 1] || memRow isFreeR [nthNat node 2, x, 1]
      else
        decide (b = 0) && memRow isFreeR [nthNat node 1, x, 0] && memRow isFreeR [nthNat node 2, x, 0]
    else if decide (tag = 4) then
      decide (node.length = 3) &&
      decide (nthNat node 2 < p) &&
      if decide (nthNat node 1 = x) then decide (b = 0)
      else memRow isFreeR [nthNat node 2, x, b]
    else false

/-- Check `freeForR` rows: `[p, x, u]` (certifying `freeFor x u p = true`). -/
def checkFreeForR (forms hasVarR isFreeR freeForR : List (List ℕ)) : Bool :=
  freeForR.all fun row =>
    let p := nthNat row 0
    let x := nthNat row 1
    let u := nthNat row 2
    let node := nthList forms p
    let tag := nthNat node 0
    decide (row.length = 3) &&
    if decide (tag = 0) then decide (node.length = 1)
    else if decide (tag = 1) then decide (node.length = 3)
    else if decide (tag = 2) then decide (2 ≤ node.length)
    else if decide (tag = 3) then
      decide (node.length = 3) &&
      decide (nthNat node 1 < p) && decide (nthNat node 2 < p) &&
      memRow freeForR [nthNat node 1, x, u] && memRow freeForR [nthNat node 2, x, u]
    else if decide (tag = 4) then
      decide (node.length = 3) &&
      decide (nthNat node 2 < p) &&
      if decide (nthNat node 1 = x) then true
      else if memRow hasVarR [u, nthNat node 1, 1] then memRow isFreeR [nthNat node 2, x, 0]
      else memRow hasVarR [u, nthNat node 1, 0] && memRow freeForR [nthNat node 2, x, u]
    else false

/-- Check `fSubstR` rows: `[p, x, u, p']`. -/
def checkFSubstR (forms tSubstR fSubstR : List (List ℕ)) : Bool :=
  fSubstR.all fun row =>
    let p := nthNat row 0
    let x := nthNat row 1
    let u := nthNat row 2
    let p' := nthNat row 3
    let node := nthList forms p
    let node' := nthList forms p'
    let tag := nthNat node 0
    let args := node.drop 2
    let args' := node'.drop 2
    decide (row.length = 4) &&
    if decide (tag = 0) then decide (node.length = 1) && decide (p' = p)
    else if decide (tag = 1) then
      decide (node.length = 3) && decide (node'.length = 3) &&
      decide (nthNat node' 0 = 1) &&
      memRow tSubstR [nthNat node 1, x, u, nthNat node' 1] &&
      memRow tSubstR [nthNat node 2, x, u, nthNat node' 2]
    else if decide (tag = 2) then
      decide (2 ≤ node.length) && decide (2 ≤ node'.length) &&
      decide (nthNat node' 0 = 2) &&
      decide (nthNat node 1 = nthNat node' 1) &&
      decide (args.length = args'.length) &&
      (args.zip args').all (fun q => memRow tSubstR [q.1, x, u, q.2])
    else if decide (tag = 3) then
      decide (node.length = 3) && decide (node'.length = 3) &&
      decide (nthNat node 1 < p) && decide (nthNat node 2 < p) &&
      decide (nthNat node' 0 = 3) &&
      memRow fSubstR [nthNat node 1, x, u, nthNat node' 1] &&
      memRow fSubstR [nthNat node 2, x, u, nthNat node' 2]
    else if decide (tag = 4) then
      decide (node.length = 3) && decide (nthNat node 2 < p) &&
      if decide (nthNat node 1 = x) then decide (p' = p)
      else
        decide (node'.length = 3) && decide (nthNat node' 0 = 4) &&
        decide (nthNat node' 1 = nthNat node 1) &&
        memRow fSubstR [nthNat node 2, x, u, nthNat node' 2]
    else false

end H1Comp

namespace H1Comp

/-- Check every term node `i < terms.length` is well-formed relative to `funTbl`.
`tDepths[i] = 0` means an unchecked internal proof node (arbitrary free variables allowed).
`tDepths[i] = d + 1` means a sentence-scoped node at binder depth `d`, matching `tCodes[i]`. -/
def checkTerms (funTbl terms tCodes : List (List ℕ)) (tDepths : List ℕ) : Bool :=
  decide (terms.length = tCodes.length) &&
  decide (terms.length = tDepths.length) &&
  (List.range terms.length).all fun i =>
    let node := nthList terms i
    let code := nthList tCodes i
    let d := nthNat tDepths i
    let tag := nthNat node 0
    if decide (tag = 0) then
      let x := nthNat node 1
      decide (node.length = 2) &&
      (if decide (d = 0) then true else decide (x < d - 1) && decide (code = [0, x]))
    else if decide (tag = 1) then
      let f := nthNat node 1
      let args := node.drop 2
      let k := args.length
      decide (2 ≤ node.length) &&
      args.all (fun a => decide (a < i)) &&
      (if decide (d = 0) then true else
        args.all (fun a => decide (nthNat tDepths a = d)) &&
        funTbl.any (fun row =>
          decide (row.length = 3) &&
          decide (nthNat row 0 = k) &&
          decide (nthNat row 2 = f) &&
          decide (code = [1, k, nthNat row 1] ++ gatherCodes tCodes args)))
    else if decide (tag = 5) then
      decide (node.length = 2) && decide (d = 0)
    else false

/-- Check every formula node `i < forms.length` is well-formed relative to `relTbl`.
`fDepths[i] = 0` means an unchecked internal proof node (arbitrary bound variables allowed).
`fDepths[i] = d + 1` means a sentence-scoped node at binder depth `d`, matching `fCodes[i]`. -/
def checkForms (relTbl terms tCodes forms fCodes : List (List ℕ))
    (tDepths fDepths : List ℕ) : Bool :=
  decide (forms.length = fCodes.length) &&
  decide (forms.length = fDepths.length) &&
  (List.range forms.length).all fun i =>
    let node := nthList forms i
    let code := nthList fCodes i
    let d := nthNat fDepths i
    let tag := nthNat node 0
    if decide (tag = 0) then
      decide (node.length = 1) && (if decide (d = 0) then true else decide (code = [0]))
    else if decide (tag = 1) then
      let t1 := nthNat node 1
      let t2 := nthNat node 2
      decide (node.length = 3) &&
      decide (t1 < terms.length) && decide (t2 < terms.length) &&
      (if decide (d = 0) then true else
        decide (nthNat tDepths t1 = d) && decide (nthNat tDepths t2 = d) &&
        decide (code = [1] ++ nthList tCodes t1 ++ nthList tCodes t2))
    else if decide (tag = 2) then
      let r := nthNat node 1
      let args := node.drop 2
      let k := args.length
      decide (2 ≤ node.length) &&
      args.all (fun a => decide (a < terms.length)) &&
      (if decide (d = 0) then true else
        args.all (fun a => decide (nthNat tDepths a = d)) &&
        relTbl.any (fun row =>
          decide (row.length = 3) &&
          decide (nthNat row 0 = k) &&
          decide (nthNat row 2 = r) &&
          decide (code = [2, k, nthNat row 1] ++ gatherCodes tCodes args)))
    else if decide (tag = 3) then
      let p1 := nthNat node 1
      let p2 := nthNat node 2
      decide (node.length = 3) &&
      decide (p1 < i) && decide (p2 < i) &&
      (if decide (d = 0) then true else
        decide (nthNat fDepths p1 = d) && decide (nthNat fDepths p2 = d) &&
        decide (code = [3] ++ nthList fCodes p1 ++ nthList fCodes p2))
    else if decide (tag = 4) then
      let x := nthNat node 1
      let p1 := nthNat node 2
      decide (node.length = 3) &&
      decide (p1 < i) &&
      (if decide (d = 0) then true else
        decide (x = d - 1) &&
        decide (nthNat fDepths p1 = d + 1) &&
        decide (code = 4 :: nthList fCodes p1))
    else false

/-- Check hypothesis witnesses: each row `[fIdx, fuel]` certifies that
`fCodes[fIdx]` is accepted by `Nat.Partrec.Code.evaln fuel c_T` AND `fDepths[fIdx] = 1`
(depth `0` sentence-scoped). -/
def checkHyps (c_T : Nat.Partrec.Code) (fCodes hyps : List (List ℕ))
    (fDepths : List ℕ) : Bool :=
  hyps.all fun row =>
    let fi := nthNat row 0
    let fuel := nthNat row 1
    decide (row.length = 2) &&
    decide (fi < fCodes.length) &&
    decide (nthNat fDepths fi = 1) &&
    (Nat.Partrec.Code.evaln fuel c_T (Encodable.encode (nthList fCodes fi))).isSome

/-- Check `tEqR` rows: `[t1, t2]` certifying `decodeTerm t1 = decodeTerm t2`. -/
def checkTEqR (terms tEqR : List (List ℕ)) : Bool :=
  tEqR.all fun row =>
    let t1 := nthNat row 0
    let t2 := nthNat row 1
    let n1 := nthList terms t1
    let n2 := nthList terms t2
    let tag := nthNat n1 0
    let a1 := n1.drop 2
    let a2 := n2.drop 2
    decide (row.length = 2) &&
    if decide (tag = 0) then
      decide (n1.length = 2) && decide (n2.length = 2) &&
      decide (nthNat n2 0 = 0) && decide (nthNat n1 1 = nthNat n2 1)
    else if decide (tag = 1) then
      decide (2 ≤ n1.length) && decide (2 ≤ n2.length) &&
      decide (nthNat n2 0 = 1) && decide (nthNat n1 1 = nthNat n2 1) &&
      decide (a1.length = a2.length) &&
      a1.all (fun a => decide (a < t1)) &&
      (a1.zip a2).all (fun p => memRow tEqR [p.1, p.2])
    else if decide (tag = 5) then
      decide (n1.length = 2) && decide (n2.length = 2) &&
      decide (nthNat n2 0 = 5) && decide (nthNat n1 1 = nthNat n2 1)
    else false

/-- Check `fEqR` rows: `[p1, p2]` certifying `decodeForm p1 = decodeForm p2`. -/
def checkFEqR (forms tEqR fEqR : List (List ℕ)) : Bool :=
  fEqR.all fun row =>
    let p1 := nthNat row 0
    let p2 := nthNat row 1
    let n1 := nthList forms p1
    let n2 := nthList forms p2
    let tag := nthNat n1 0
    let a1 := n1.drop 2
    let a2 := n2.drop 2
    decide (row.length = 2) &&
    if decide (tag = 0) then
      decide (n1.length = 1) && decide (n2.length = 1) && decide (nthNat n2 0 = 0)
    else if decide (tag = 1) then
      decide (n1.length = 3) && decide (n2.length = 3) && decide (nthNat n2 0 = 1) &&
      memRow tEqR [nthNat n1 1, nthNat n2 1] &&
      memRow tEqR [nthNat n1 2, nthNat n2 2]
    else if decide (tag = 2) then
      decide (2 ≤ n1.length) && decide (2 ≤ n2.length) &&
      decide (nthNat n2 0 = 2) && decide (nthNat n1 1 = nthNat n2 1) &&
      decide (a1.length = a2.length) &&
      (a1.zip a2).all (fun p => memRow tEqR [p.1, p.2])
    else if decide (tag = 3) then
      decide (n1.length = 3) && decide (n2.length = 3) && decide (nthNat n2 0 = 3) &&
      decide (nthNat n1 1 < p1) && decide (nthNat n1 2 < p1) &&
      memRow fEqR [nthNat n1 1, nthNat n2 1] &&
      memRow fEqR [nthNat n1 2, nthNat n2 2]
    else if decide (tag = 4) then
      decide (n1.length = 3) && decide (n2.length = 3) && decide (nthNat n2 0 = 4) &&
      decide (nthNat n1 1 = nthNat n2 1) &&
      decide (nthNat n1 2 < p1) &&
      memRow fEqR [nthNat n1 2, nthNat n2 2]
    else false

/-- Check every proof line `i < proofLines.length` is justified by `proofJust[i]`. -/
def checkProofLines (forms isFreeR freeForR fSubstR hyps proofJust : List (List ℕ))
    (proofLines : List ℕ) (fEqR : List (List ℕ) := []) : Bool :=
  decide (proofLines.length = proofJust.length) &&
  (List.range proofLines.length).all fun i =>
    let line := nthNat proofLines i
    let just := nthList proofJust i
    let jtag := nthNat just 0
    let node := nthList forms line
    decide (line < forms.length) &&
    if decide (jtag = 0) then
      -- hyp: line equals (or matches via fEqR) the first entry of some row in hyps
      decide (just.length = 1) &&
      hyps.any (fun r => decide (nthNat r 0 = line) || memRow fEqR [nthNat r 0, line])
    else if decide (jtag = 1) then
      -- propK p q : p → (q → p)
      let p := nthNat just 1
      let q := nthNat just 2
      let m1 := nthList forms (nthNat node 2)
      decide (just.length = 3) &&
      decide (node.length = 3) && decide (nthNat node 0 = 3) &&
      decide (nthNat node 1 = p) &&
      decide (m1.length = 3) && decide (nthNat m1 0 = 3) &&
      decide (nthNat m1 1 = q) && decide (nthNat m1 2 = p)
    else if decide (jtag = 2) then
      -- propS p q r : (p → q → r) → ((p → q) → (p → r))
      let p := nthNat just 1
      let q := nthNat just 2
      let r := nthNat just 3
      let lhs := nthList forms (nthNat node 1)
      let rhs := nthList forms (nthNat node 2)
      let l2 := nthList forms (nthNat lhs 2)
      let r1 := nthList forms (nthNat rhs 1)
      let r2 := nthList forms (nthNat rhs 2)
      decide (just.length = 4) &&
      decide (node.length = 3) && decide (nthNat node 0 = 3) &&
      decide (lhs.length = 3) && decide (nthNat lhs 0 = 3) && decide (nthNat lhs 1 = p) &&
      decide (l2.length = 3) && decide (nthNat l2 0 = 3) && decide (nthNat l2 1 = q) && decide (nthNat l2 2 = r) &&
      decide (rhs.length = 3) && decide (nthNat rhs 0 = 3) &&
      decide (r1.length = 3) && decide (nthNat r1 0 = 3) && decide (nthNat r1 1 = p) && decide (nthNat r1 2 = q) &&
      decide (r2.length = 3) && decide (nthNat r2 0 = 3) && decide (nthNat r2 1 = p) && decide (nthNat r2 2 = r)
    else if decide (jtag = 3) then
      -- dne p : ((p → ⊥) → ⊥) → p
      let p := nthNat just 1
      let nnp := nthList forms (nthNat node 1)
      let np := nthList forms (nthNat nnp 1)
      let bot1 := nthList forms (nthNat nnp 2)
      let bot2 := nthList forms (nthNat np 2)
      decide (just.length = 2) &&
      decide (node.length = 3) && decide (nthNat node 0 = 3) && decide (nthNat node 2 = p) &&
      decide (nnp.length = 3) && decide (nthNat nnp 0 = 3) &&
      decide (np.length = 3) && decide (nthNat np 0 = 3) && decide (nthNat np 1 = p) &&
      decide (bot1.length = 1) && decide (nthNat bot1 0 = 0) &&
      decide (bot2.length = 1) && decide (nthNat bot2 0 = 0)
    else if decide (jtag = 4) then
      -- allElim x p t : (∀ x, p) → p[x := t], requires freeForR [p, x, t] and fSubstR [p, x, t, res]
      let x := nthNat just 1
      let p := nthNat just 2
      let t := nthNat just 3
      let lhs := nthList forms (nthNat node 1)
      decide (just.length = 4) &&
      decide (node.length = 3) && decide (nthNat node 0 = 3) &&
      decide (lhs.length = 3) && decide (nthNat lhs 0 = 4) &&
      decide (nthNat lhs 1 = x) && decide (nthNat lhs 2 = p) &&
      memRow freeForR [p, x, t] &&
      memRow fSubstR [p, x, t, nthNat node 2]
    else if decide (jtag = 5) then
      -- allDist x p q : (∀ x, p → q) → ((∀ x, p) → (∀ x, q))
      let x := nthNat just 1
      let p := nthNat just 2
      let q := nthNat just 3
      let lhs := nthList forms (nthNat node 1)
      let impPQ := nthList forms (nthNat lhs 2)
      let rhs := nthList forms (nthNat node 2)
      let allP := nthList forms (nthNat rhs 1)
      let allQ := nthList forms (nthNat rhs 2)
      decide (just.length = 4) &&
      decide (node.length = 3) && decide (nthNat node 0 = 3) &&
      decide (lhs.length = 3) && decide (nthNat lhs 0 = 4) && decide (nthNat lhs 1 = x) &&
      decide (impPQ.length = 3) && decide (nthNat impPQ 0 = 3) && decide (nthNat impPQ 1 = p) && decide (nthNat impPQ 2 = q) &&
      decide (rhs.length = 3) && decide (nthNat rhs 0 = 3) &&
      decide (allP.length = 3) && decide (nthNat allP 0 = 4) && decide (nthNat allP 1 = x) && decide (nthNat allP 2 = p) &&
      decide (allQ.length = 3) && decide (nthNat allQ 0 = 4) && decide (nthNat allQ 1 = x) && decide (nthNat allQ 2 = q)
    else if decide (jtag = 6) then
      -- allVac x p : p → (∀ x, p), requires isFreeR [p, x, 0]
      let x := nthNat just 1
      let p := nthNat just 2
      let rhs := nthList forms (nthNat node 2)
      decide (just.length = 3) &&
      decide (node.length = 3) && decide (nthNat node 0 = 3) &&
      decide (nthNat node 1 = p) &&
      decide (rhs.length = 3) && decide (nthNat rhs 0 = 4) &&
      decide (nthNat rhs 1 = x) && decide (nthNat rhs 2 = p) &&
      memRow isFreeR [p, x, 0]
    else if decide (jtag = 7) then
      -- eqRefl t : t = t
      let t := nthNat just 1
      decide (just.length = 2) &&
      decide (node.length = 3) && decide (nthNat node 0 = 1) &&
      decide (nthNat node 1 = t) && decide (nthNat node 2 = t)
    else if decide (jtag = 8) then
      -- eqSubst x p t1 t2 : (t1 = t2) → (p[x := t1] → p[x := t2])
      let x := nthNat just 1
      let p := nthNat just 2
      let t1 := nthNat just 3
      let t2 := nthNat just 4
      let eqN := nthList forms (nthNat node 1)
      let rhs := nthList forms (nthNat node 2)
      decide (just.length = 5) &&
      decide (node.length = 3) && decide (nthNat node 0 = 3) &&
      decide (eqN.length = 3) && decide (nthNat eqN 0 = 1) &&
      decide (nthNat eqN 1 = t1) && decide (nthNat eqN 2 = t2) &&
      decide (rhs.length = 3) && decide (nthNat rhs 0 = 3) &&
      memRow freeForR [p, x, t1] &&
      memRow freeForR [p, x, t2] &&
      memRow fSubstR [p, x, t1, nthNat rhs 1] &&
      memRow fSubstR [p, x, t2, nthNat rhs 2]
    else if decide (jtag = 9) then
      -- mp i1 i2
      let i1 := nthNat just 1
      let i2 := nthNat just 2
      let impN := nthList forms (nthNat proofLines i1)
      decide (just.length = 3) &&
      decide (i1 < i) && decide (i2 < i) &&
      decide (impN.length = 3) && decide (nthNat impN 0 = 3) &&
      decide (nthNat impN 1 = nthNat proofLines i2) &&
      decide (nthNat impN 2 = line)
    else if decide (jtag = 10) then
      -- gen x i1
      let x := nthNat just 1
      let i1 := nthNat just 2
      decide (just.length = 3) &&
      decide (i1 < i) &&
      decide (node.length = 3) && decide (nthNat node 0 = 4) &&
      decide (nthNat node 1 = x) &&
      decide (nthNat node 2 = nthNat proofLines i1)
    else false

/-- Note: we silence unused variable warnings on `hasVarR`/`tSubstR` by passing them through
the top-level `checkAll` predicate. -/
def checkAll (c_T : Nat.Partrec.Code) (funTbl relTbl : List (List ℕ))
    (target : List ℕ)
    (terms tCodes : List (List ℕ)) (tDepths : List ℕ)
    (forms fCodes : List (List ℕ)) (fDepths : List ℕ)
    (hasVarR tSubstR isFreeR freeForR fSubstR tEqR fEqR hyps proofJust : List (List ℕ))
    (proofLines : List ℕ) (goalIdx : ℕ) : Bool :=
  checkTerms funTbl terms tCodes tDepths &&
  checkForms relTbl terms tCodes forms fCodes tDepths fDepths &&
  checkHasVarR terms hasVarR &&
  checkTSubstR terms tSubstR &&
  checkIsFreeR forms hasVarR isFreeR &&
  checkFreeForR forms hasVarR isFreeR freeForR &&
  checkFSubstR forms tSubstR fSubstR &&
  checkTEqR terms tEqR &&
  checkFEqR forms tEqR fEqR &&
  checkHyps c_T fCodes hyps fDepths &&
  checkProofLines forms isFreeR freeForR fSubstR hyps proofJust proofLines fEqR &&
  decide (goalIdx < forms.length) &&
  decide (nthNat fDepths goalIdx = 1) &&
  decide (nthList fCodes goalIdx = target) &&
  proofLines.any (fun l => decide (l = goalIdx) || memRow fEqR [goalIdx, l])

end H1Comp

namespace H1Comp

lemma primrec_checkHyps (c_T : Nat.Partrec.Code) :
    Primrec (fun (p : List (List ℕ) × List (List ℕ) × List ℕ) =>
      checkHyps c_T p.1 p.2.1 p.2.2) := by
  unfold checkHyps
  have hfCodes : Primrec (fun (q : (List (List ℕ) × List (List ℕ) × List ℕ) × List ℕ) => q.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hfDepths : Primrec (fun (q : (List (List ℕ) × List (List ℕ) × List ℕ) × List ℕ) => q.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hfi : Primrec (fun (q : (List (List ℕ) × List (List ℕ) × List ℕ) × List ℕ) => nthNat q.2 0) :=
    primrec_nthNat' Primrec.snd (Primrec.const 0)
  have hfuel : Primrec (fun (q : (List (List ℕ) × List (List ℕ) × List ℕ) × List ℕ) => nthNat q.2 1) :=
    primrec_nthNat' Primrec.snd (Primrec.const 1)
  have hcode : Primrec (fun (q : (List (List ℕ) × List (List ℕ) × List ℕ) × List ℕ) =>
      nthList q.1.1 (nthNat q.2 0)) :=
    primrec_nthList' hfCodes hfi
  have heval : Primrec (fun (q : (List (List ℕ) × List (List ℕ) × List ℕ) × List ℕ) =>
      (Nat.Partrec.Code.evaln (nthNat q.2 1) c_T (Encodable.encode (nthList q.1.1 (nthNat q.2 0)))).isSome) :=
    Primrec.option_isSome.comp
      (Nat.Partrec.Code.primrec_evaln.comp
        (Primrec.pair (Primrec.pair hfuel (Primrec.const c_T))
                      (Primrec.encode.comp hcode)))
  have hbody := primrec_and
    (primrec_and
      (primrec_and
        (primrec_eqBool (Primrec.list_length.comp Primrec.snd) (Primrec.const 2))
        (primrec_ltBool hfi (Primrec.list_length.comp hfCodes)))
      (primrec_eqBool (primrec_nthNat' hfDepths hfi) (Primrec.const 1)))
    heval
  exact Primrec.list_all (Primrec.fst.comp Primrec.snd) hbody

lemma primrec_checkIsFreeR :
    Primrec (fun (a : List (List ℕ) × List (List ℕ) × List (List ℕ)) =>
      checkIsFreeR a.1 a.2.1 a.2.2) := by
  unfold checkIsFreeR
  have hforms : Primrec (fun (q : (List (List ℕ) × List (List ℕ) × List (List ℕ)) × List ℕ) => q.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hhv : Primrec (fun (q : (List (List ℕ) × List (List ℕ) × List (List ℕ)) × List ℕ) => q.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hif : Primrec (fun (q : (List (List ℕ) × List (List ℕ) × List (List ℕ)) × List ℕ) => q.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hp : Primrec (fun (q : (List (List ℕ) × List (List ℕ) × List (List ℕ)) × List ℕ) => nthNat q.2 0) :=
    primrec_nthNat' Primrec.snd (Primrec.const 0)
  have hx : Primrec (fun (q : (List (List ℕ) × List (List ℕ) × List (List ℕ)) × List ℕ) => nthNat q.2 1) :=
    primrec_nthNat' Primrec.snd (Primrec.const 1)
  have hb : Primrec (fun (q : (List (List ℕ) × List (List ℕ) × List (List ℕ)) × List ℕ) => nthNat q.2 2) :=
    primrec_nthNat' Primrec.snd (Primrec.const 2)
  have hnode := primrec_nthList' hforms hp
  have htag := primrec_nthNat' hnode (Primrec.const 0)
  have hn1 := primrec_nthNat' hnode (Primrec.const 1)
  have hn2 := primrec_nthNat' hnode (Primrec.const 2)
  have hargs := primrec_list_drop.comp hnode (Primrec.const 2)
  have hlen := Primrec.list_length.comp hnode
  have h0 := primrec_and (primrec_eqBool hlen (Primrec.const 1)) (primrec_eqBool hb (Primrec.const 0))
  have h1 := primrec_and (primrec_eqBool hlen (Primrec.const 3))
    (primrec_condBool (primrec_eqBool hb (Primrec.const 1))
      (primrec_or (primrec_memRow.comp hhv (primrec_list_mk3 hn1 hx (Primrec.const 1)))
                  (primrec_memRow.comp hhv (primrec_list_mk3 hn2 hx (Primrec.const 1))))
      (primrec_and
        (primrec_and (primrec_eqBool hb (Primrec.const 0))
                     (primrec_memRow.comp hhv (primrec_list_mk3 hn1 hx (Primrec.const 0))))
        (primrec_memRow.comp hhv (primrec_list_mk3 hn2 hx (Primrec.const 0)))))
  have h2_any : Primrec (fun (q : (List (List ℕ) × List (List ℕ) × List (List ℕ)) × List ℕ) =>
      ((nthList q.1.1 (nthNat q.2 0)).drop 2).any
        (fun a => memRow q.1.2.1 [a, nthNat q.2 1, 1])) :=
    Primrec.list_any hargs
      (primrec_memRow.comp (hhv.comp Primrec.fst)
        (primrec_list_mk3 Primrec.snd (hx.comp Primrec.fst) (Primrec.const 1)))
  have h2_all : Primrec (fun (q : (List (List ℕ) × List (List ℕ) × List (List ℕ)) × List ℕ) =>
      ((nthList q.1.1 (nthNat q.2 0)).drop 2).all
        (fun a => memRow q.1.2.1 [a, nthNat q.2 1, 0])) :=
    Primrec.list_all hargs
      (primrec_memRow.comp (hhv.comp Primrec.fst)
        (primrec_list_mk3 Primrec.snd (hx.comp Primrec.fst) (Primrec.const 0)))
  have h2 := primrec_and (Primrec.nat_le.decide.comp (Primrec.const 2) hlen)
    (primrec_condBool (primrec_eqBool hb (Primrec.const 1)) h2_any
      (primrec_and (primrec_eqBool hb (Primrec.const 0)) h2_all))
  have h3 := primrec_and
    (primrec_and
      (primrec_and (primrec_eqBool hlen (Primrec.const 3)) (primrec_ltBool hn1 hp))
      (primrec_ltBool hn2 hp))
    (primrec_condBool (primrec_eqBool hb (Primrec.const 1))
      (primrec_or (primrec_memRow.comp hif (primrec_list_mk3 hn1 hx (Primrec.const 1)))
                  (primrec_memRow.comp hif (primrec_list_mk3 hn2 hx (Primrec.const 1))))
      (primrec_and
        (primrec_and (primrec_eqBool hb (Primrec.const 0))
                     (primrec_memRow.comp hif (primrec_list_mk3 hn1 hx (Primrec.const 0))))
        (primrec_memRow.comp hif (primrec_list_mk3 hn2 hx (Primrec.const 0)))))
  have h4 := primrec_and
    (primrec_and (primrec_eqBool hlen (Primrec.const 3)) (primrec_ltBool hn2 hp))
    (primrec_condBool (primrec_eqBool hn1 hx)
      (primrec_eqBool hb (Primrec.const 0))
      (primrec_memRow.comp hif (primrec_list_mk3 hn2 hx hb)))
  have hbody := primrec_and (primrec_eqBool (Primrec.list_length.comp Primrec.snd) (Primrec.const 3))
    (primrec_condBool (primrec_eqBool htag (Primrec.const 0)) h0
      (primrec_condBool (primrec_eqBool htag (Primrec.const 1)) h1
        (primrec_condBool (primrec_eqBool htag (Primrec.const 2)) h2
          (primrec_condBool (primrec_eqBool htag (Primrec.const 3)) h3
            (primrec_condBool (primrec_eqBool htag (Primrec.const 4)) h4
              (Primrec.const false))))))
  exact Primrec.list_all (Primrec.snd.comp Primrec.snd) hbody

lemma primrec_checkFreeForR :
    Primrec (fun (a : List (List ℕ) × List (List ℕ) × List (List ℕ) × List (List ℕ)) =>
      checkFreeForR a.1 a.2.1 a.2.2.1 a.2.2.2) := by
  unfold checkFreeForR
  have hforms : Primrec (fun (q : (List (List ℕ) × List (List ℕ) × List (List ℕ) × List (List ℕ)) × List ℕ) => q.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hhv : Primrec (fun (q : (List (List ℕ) × List (List ℕ) × List (List ℕ) × List (List ℕ)) × List ℕ) => q.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hif : Primrec (fun (q : (List (List ℕ) × List (List ℕ) × List (List ℕ) × List (List ℕ)) × List ℕ) => q.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hff : Primrec (fun (q : (List (List ℕ) × List (List ℕ) × List (List ℕ) × List (List ℕ)) × List ℕ) => q.1.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hp : Primrec (fun (q : (List (List ℕ) × List (List ℕ) × List (List ℕ) × List (List ℕ)) × List ℕ) => nthNat q.2 0) :=
    primrec_nthNat' Primrec.snd (Primrec.const 0)
  have hx : Primrec (fun (q : (List (List ℕ) × List (List ℕ) × List (List ℕ) × List (List ℕ)) × List ℕ) => nthNat q.2 1) :=
    primrec_nthNat' Primrec.snd (Primrec.const 1)
  have hu : Primrec (fun (q : (List (List ℕ) × List (List ℕ) × List (List ℕ) × List (List ℕ)) × List ℕ) => nthNat q.2 2) :=
    primrec_nthNat' Primrec.snd (Primrec.const 2)
  have hnode := primrec_nthList' hforms hp
  have htag := primrec_nthNat' hnode (Primrec.const 0)
  have hn1 := primrec_nthNat' hnode (Primrec.const 1)
  have hn2 := primrec_nthNat' hnode (Primrec.const 2)
  have hlen := Primrec.list_length.comp hnode
  have h3 := primrec_and
    (primrec_and
      (primrec_and
        (primrec_and (primrec_eqBool hlen (Primrec.const 3)) (primrec_ltBool hn1 hp))
        (primrec_ltBool hn2 hp))
      (primrec_memRow.comp hff (primrec_list_mk3 hn1 hx hu)))
    (primrec_memRow.comp hff (primrec_list_mk3 hn2 hx hu))
  have h4 := primrec_and
    (primrec_and (primrec_eqBool hlen (Primrec.const 3)) (primrec_ltBool hn2 hp))
    (primrec_condBool (primrec_eqBool hn1 hx) (Primrec.const true)
      (primrec_condBool (primrec_memRow.comp hhv (primrec_list_mk3 hu hn1 (Primrec.const 1)))
        (primrec_memRow.comp hif (primrec_list_mk3 hn2 hx (Primrec.const 0)))
        (primrec_and
          (primrec_memRow.comp hhv (primrec_list_mk3 hu hn1 (Primrec.const 0)))
          (primrec_memRow.comp hff (primrec_list_mk3 hn2 hx hu)))))
  have hbody := primrec_and (primrec_eqBool (Primrec.list_length.comp Primrec.snd) (Primrec.const 3))
    (primrec_condBool (primrec_eqBool htag (Primrec.const 0)) (primrec_eqBool hlen (Primrec.const 1))
      (primrec_condBool (primrec_eqBool htag (Primrec.const 1)) (primrec_eqBool hlen (Primrec.const 3))
        (primrec_condBool (primrec_eqBool htag (Primrec.const 2))
          (Primrec.nat_le.decide.comp (Primrec.const 2) hlen)
          (primrec_condBool (primrec_eqBool htag (Primrec.const 3)) h3
            (primrec_condBool (primrec_eqBool htag (Primrec.const 4)) h4
              (Primrec.const false))))))
  exact Primrec.list_all (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) hbody

lemma primrec_checkFSubstR :
    Primrec (fun (a : List (List ℕ) × List (List ℕ) × List (List ℕ)) =>
      checkFSubstR a.1 a.2.1 a.2.2) := by
  unfold checkFSubstR
  have hforms : Primrec (fun (q : (List (List ℕ) × List (List ℕ) × List (List ℕ)) × List ℕ) => q.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hts : Primrec (fun (q : (List (List ℕ) × List (List ℕ) × List (List ℕ)) × List ℕ) => q.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hfs : Primrec (fun (q : (List (List ℕ) × List (List ℕ) × List (List ℕ)) × List ℕ) => q.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hp : Primrec (fun (q : (List (List ℕ) × List (List ℕ) × List (List ℕ)) × List ℕ) => nthNat q.2 0) :=
    primrec_nthNat' Primrec.snd (Primrec.const 0)
  have hx : Primrec (fun (q : (List (List ℕ) × List (List ℕ) × List (List ℕ)) × List ℕ) => nthNat q.2 1) :=
    primrec_nthNat' Primrec.snd (Primrec.const 1)
  have hu : Primrec (fun (q : (List (List ℕ) × List (List ℕ) × List (List ℕ)) × List ℕ) => nthNat q.2 2) :=
    primrec_nthNat' Primrec.snd (Primrec.const 2)
  have hp' : Primrec (fun (q : (List (List ℕ) × List (List ℕ) × List (List ℕ)) × List ℕ) => nthNat q.2 3) :=
    primrec_nthNat' Primrec.snd (Primrec.const 3)
  have hnode := primrec_nthList' hforms hp
  have hnode' := primrec_nthList' hforms hp'
  have htag := primrec_nthNat' hnode (Primrec.const 0)
  have hn1 := primrec_nthNat' hnode (Primrec.const 1)
  have hn2 := primrec_nthNat' hnode (Primrec.const 2)
  have hn1' := primrec_nthNat' hnode' (Primrec.const 1)
  have hn2' := primrec_nthNat' hnode' (Primrec.const 2)
  have hlen := Primrec.list_length.comp hnode
  have hlen' := Primrec.list_length.comp hnode'
  have hargs := primrec_list_drop.comp hnode (Primrec.const 2)
  have hargs' := primrec_list_drop.comp hnode' (Primrec.const 2)
  have h0 := primrec_and (primrec_eqBool hlen (Primrec.const 1)) (primrec_eqBool hp' hp)
  have h1 := primrec_and
    (primrec_and
      (primrec_and
        (primrec_and (primrec_eqBool hlen (Primrec.const 3)) (primrec_eqBool hlen' (Primrec.const 3)))
        (primrec_eqBool (primrec_nthNat' hnode' (Primrec.const 0)) (Primrec.const 1)))
      (primrec_memRow.comp hts (primrec_list_mk4 hn1 hx hu hn1')))
    (primrec_memRow.comp hts (primrec_list_mk4 hn2 hx hu hn2'))
  have hzip := primrec_list_zip_nat.comp hargs hargs'
  have hall_zip : Primrec (fun (q : (List (List ℕ) × List (List ℕ) × List (List ℕ)) × List ℕ) =>
      ((nthList q.1.1 (nthNat q.2 0)).drop 2 |>.zip ((nthList q.1.1 (nthNat q.2 3)).drop 2)).all
        (fun r => memRow q.1.2.1 [r.1, nthNat q.2 1, nthNat q.2 2, r.2])) :=
    Primrec.list_all hzip
      (primrec_memRow.comp (hts.comp Primrec.fst)
        (primrec_list_mk4 (Primrec.fst.comp Primrec.snd) (hx.comp Primrec.fst)
          (hu.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)))
  have h2 := primrec_and
    (primrec_and
      (primrec_and
        (primrec_and
          (primrec_and (Primrec.nat_le.decide.comp (Primrec.const 2) hlen)
                       (Primrec.nat_le.decide.comp (Primrec.const 2) hlen'))
          (primrec_eqBool (primrec_nthNat' hnode' (Primrec.const 0)) (Primrec.const 2)))
        (primrec_eqBool hn1 hn1'))
      (primrec_eqBool (Primrec.list_length.comp hargs) (Primrec.list_length.comp hargs')))
    hall_zip
  have h3 := primrec_and
    (primrec_and
      (primrec_and
        (primrec_and
          (primrec_and
            (primrec_and (primrec_eqBool hlen (Primrec.const 3)) (primrec_eqBool hlen' (Primrec.const 3)))
            (primrec_ltBool hn1 hp))
          (primrec_ltBool hn2 hp))
        (primrec_eqBool (primrec_nthNat' hnode' (Primrec.const 0)) (Primrec.const 3)))
      (primrec_memRow.comp hfs (primrec_list_mk4 hn1 hx hu hn1')))
    (primrec_memRow.comp hfs (primrec_list_mk4 hn2 hx hu hn2'))
  have h4 := primrec_and
    (primrec_and (primrec_eqBool hlen (Primrec.const 3)) (primrec_ltBool hn2 hp))
    (primrec_condBool (primrec_eqBool hn1 hx) (primrec_eqBool hp' hp)
      (primrec_and
        (primrec_and
          (primrec_and (primrec_eqBool hlen' (Primrec.const 3))
                       (primrec_eqBool (primrec_nthNat' hnode' (Primrec.const 0)) (Primrec.const 4)))
          (primrec_eqBool hn1' hn1))
        (primrec_memRow.comp hfs (primrec_list_mk4 hn2 hx hu hn2'))))
  have hbody := primrec_and (primrec_eqBool (Primrec.list_length.comp Primrec.snd) (Primrec.const 4))
    (primrec_condBool (primrec_eqBool htag (Primrec.const 0)) h0
      (primrec_condBool (primrec_eqBool htag (Primrec.const 1)) h1
        (primrec_condBool (primrec_eqBool htag (Primrec.const 2)) h2
          (primrec_condBool (primrec_eqBool htag (Primrec.const 3)) h3
            (primrec_condBool (primrec_eqBool htag (Primrec.const 4)) h4
              (Primrec.const false))))))
  exact Primrec.list_all (Primrec.snd.comp Primrec.snd) hbody

end H1Comp

namespace H1Comp

/-- `Primrec` for `checkTerms` with fixed finite `funTbl`. -/
lemma primrec_checkTerms (funTbl : List (List ℕ)) :
    Primrec (fun (a : List (List ℕ) × List (List ℕ) × List ℕ) =>
      checkTerms funTbl a.1 a.2.1 a.2.2) := by
  unfold checkTerms
  let A := List (List ℕ) × List (List ℕ) × List ℕ
  let Q := A × ℕ
  have hterms : Primrec (fun (q : Q) => q.1.1) := Primrec.fst.comp Primrec.fst
  have htCodes : Primrec (fun (q : Q) => q.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have htDepths : Primrec (fun (q : Q) => q.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hi : Primrec (fun (q : Q) => q.2) := Primrec.snd
  have hnode := primrec_nthList' hterms hi
  have hcode := primrec_nthList' htCodes hi
  have hd := primrec_nthNat' htDepths hi
  have htag := primrec_nthNat' hnode (Primrec.const 0)
  have hlen := Primrec.list_length.comp hnode
  have h0 := primrec_and (primrec_eqBool hlen (Primrec.const 2))
    (primrec_condBool (primrec_eqBool hd (Primrec.const 0)) (Primrec.const true)
      (primrec_and
        (primrec_ltBool (primrec_nthNat' hnode (Primrec.const 1)) (Primrec.nat_sub.comp hd (Primrec.const 1)))
        (primrec_eqBool hcode
          (Primrec.list_cons.comp (Primrec.const 0)
            (Primrec.list_cons.comp (primrec_nthNat' hnode (Primrec.const 1)) (Primrec.const []))))))
  have hargs := primrec_list_drop.comp hnode (Primrec.const 2)
  have hk := Primrec.list_length.comp hargs
  have hf := primrec_nthNat' hnode (Primrec.const 1)
  have hall_d : Primrec (fun (q : Q) =>
      if decide (nthNat q.1.2.2 q.2 = 0) then true
      else ((nthList q.1.1 q.2).drop 2).all (fun a => decide (nthNat q.1.2.2 a = nthNat q.1.2.2 q.2))) :=
    primrec_condBool (primrec_eqBool hd (Primrec.const 0)) (Primrec.const true)
      (Primrec.list_all hargs
        (primrec_eqBool (primrec_nthNat' (htDepths.comp Primrec.fst) Primrec.snd)
                        (hd.comp Primrec.fst)))
  have hany_tbl : Primrec (fun (q : Q) =>
      funTbl.any (fun row =>
        decide (row.length = 3) &&
        decide (nthNat row 0 = ((nthList q.1.1 q.2).drop 2).length) &&
        decide (nthNat row 2 = nthNat (nthList q.1.1 q.2) 1) &&
        (if decide (nthNat q.1.2.2 q.2 = 0) then true else
          decide (nthList q.1.2.1 q.2 =
            [1, ((nthList q.1.1 q.2).drop 2).length, nthNat row 1] ++
              gatherCodes q.1.2.1 ((nthList q.1.1 q.2).drop 2))))) :=
    Primrec.list_any (Primrec.const funTbl)
      (primrec_and
        (primrec_and
          (primrec_and
            (primrec_eqBool (Primrec.list_length.comp Primrec.snd) (Primrec.const 3))
            (primrec_eqBool (primrec_nthNat' Primrec.snd (Primrec.const 0)) (hk.comp Primrec.fst)))
          (primrec_eqBool (primrec_nthNat' Primrec.snd (Primrec.const 2)) (hf.comp Primrec.fst)))
        (primrec_condBool (primrec_eqBool (hd.comp Primrec.fst) (Primrec.const 0)) (Primrec.const true)
          (primrec_eqBool (hcode.comp Primrec.fst)
            (Primrec.list_append.comp
              (primrec_list_mk3 (Primrec.const 1) (hk.comp Primrec.fst)
                                (primrec_nthNat' Primrec.snd (Primrec.const 1)))
              (primrec_gatherCodes.comp (htCodes.comp Primrec.fst) (hargs.comp Primrec.fst))))))
  have hall_d' : Primrec (fun (q : Q) =>
      ((nthList q.1.1 q.2).drop 2).all (fun a => decide (nthNat q.1.2.2 a = nthNat q.1.2.2 q.2))) :=
    Primrec.list_all hargs
      (primrec_eqBool (primrec_nthNat' (htDepths.comp Primrec.fst) Primrec.snd)
                      (hd.comp Primrec.fst))
  have hany_tbl' : Primrec (fun (q : Q) =>
      funTbl.any (fun row =>
        decide (row.length = 3) &&
        decide (nthNat row 0 = ((nthList q.1.1 q.2).drop 2).length) &&
        decide (nthNat row 2 = nthNat (nthList q.1.1 q.2) 1) &&
        decide (nthList q.1.2.1 q.2 =
          [1, ((nthList q.1.1 q.2).drop 2).length, nthNat row 1] ++
            gatherCodes q.1.2.1 ((nthList q.1.1 q.2).drop 2)))) :=
    Primrec.list_any (Primrec.const funTbl)
      (primrec_and
        (primrec_and
          (primrec_and
            (primrec_eqBool (Primrec.list_length.comp Primrec.snd) (Primrec.const 3))
            (primrec_eqBool (primrec_nthNat' Primrec.snd (Primrec.const 0)) (hk.comp Primrec.fst)))
          (primrec_eqBool (primrec_nthNat' Primrec.snd (Primrec.const 2)) (hf.comp Primrec.fst)))
        (primrec_eqBool (hcode.comp Primrec.fst)
          (Primrec.list_append.comp
            (primrec_list_mk3 (Primrec.const 1) (hk.comp Primrec.fst)
                              (primrec_nthNat' Primrec.snd (Primrec.const 1)))
            (primrec_gatherCodes.comp (htCodes.comp Primrec.fst) (hargs.comp Primrec.fst)))))
  have h1 := primrec_and
    (primrec_and (Primrec.nat_le.decide.comp (Primrec.const 2) hlen)
                 (primrec_all_lt_range hargs hi))
    (primrec_condBool (primrec_eqBool hd (Primrec.const 0)) (Primrec.const true)
      (primrec_and hall_d' hany_tbl'))
  have h5_t := primrec_and (primrec_eqBool hlen (Primrec.const 2)) (primrec_eqBool hd (Primrec.const 0))
  have hbody := primrec_condBool (primrec_eqBool htag (Primrec.const 0)) h0
    (primrec_condBool (primrec_eqBool htag (Primrec.const 1)) h1
      (primrec_condBool (primrec_eqBool htag (Primrec.const 5)) h5_t (Primrec.const false)))
  exact primrec_and
    (primrec_and
      (primrec_eqBool (Primrec.list_length.comp Primrec.fst)
                      (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)))
      (primrec_eqBool (Primrec.list_length.comp Primrec.fst)
                      (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))))
    (Primrec.list_all (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst)) hbody)

/-- `Primrec` for `checkForms` with fixed finite `relTbl`. -/
lemma primrec_checkForms (relTbl : List (List ℕ)) :
    Primrec (fun (a : (List (List ℕ) × List (List ℕ) × List ℕ) × (List (List ℕ) × List (List ℕ) × List ℕ)) =>
      checkForms relTbl a.1.1 a.1.2.1 a.2.1 a.2.2.1 a.1.2.2 a.2.2.2) := by
  unfold checkForms
  let A := (List (List ℕ) × List (List ℕ) × List ℕ) × (List (List ℕ) × List (List ℕ) × List ℕ)
  let Q := A × ℕ
  have hterms : Primrec (fun (q : Q) => q.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have htCodes : Primrec (fun (q : Q) => q.1.1.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have htDepths : Primrec (fun (q : Q) => q.1.1.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hforms : Primrec (fun (q : Q) => q.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hfCodes : Primrec (fun (q : Q) => q.1.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hfDepths : Primrec (fun (q : Q) => q.1.2.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hi : Primrec (fun (q : Q) => q.2) := Primrec.snd
  have hnode := primrec_nthList' hforms hi
  have hcode := primrec_nthList' hfCodes hi
  have hd := primrec_nthNat' hfDepths hi
  have htag := primrec_nthNat' hnode (Primrec.const 0)
  have hn1 := primrec_nthNat' hnode (Primrec.const 1)
  have hn2 := primrec_nthNat' hnode (Primrec.const 2)
  have hlen := Primrec.list_length.comp hnode
  have h0 := primrec_and (primrec_eqBool hlen (Primrec.const 1))
    (primrec_condBool (primrec_eqBool hd (Primrec.const 0)) (Primrec.const true)
      (primrec_eqBool hcode (Primrec.const [0])))
  have h1 := primrec_and
    (primrec_and
      (primrec_and (primrec_eqBool hlen (Primrec.const 3))
                   (primrec_ltBool hn1 (Primrec.list_length.comp hterms)))
      (primrec_ltBool hn2 (Primrec.list_length.comp hterms)))
    (primrec_condBool (primrec_eqBool hd (Primrec.const 0)) (Primrec.const true)
      (primrec_and
        (primrec_and
          (primrec_eqBool (primrec_nthNat' htDepths hn1) hd)
          (primrec_eqBool (primrec_nthNat' htDepths hn2) hd))
        (primrec_eqBool hcode
          (Primrec.list_cons.comp (Primrec.const 1)
            (Primrec.list_append.comp (primrec_nthList' htCodes hn1) (primrec_nthList' htCodes hn2))))))
  have hargs := primrec_list_drop.comp hnode (Primrec.const 2)
  have hk := Primrec.list_length.comp hargs
  have hall_d : Primrec (fun (q : Q) =>
      if decide (nthNat q.1.2.2.2 q.2 = 0) then true
      else ((nthList q.1.2.1 q.2).drop 2).all (fun a => decide (nthNat q.1.1.2.2 a = nthNat q.1.2.2.2 q.2))) :=
    primrec_condBool (primrec_eqBool hd (Primrec.const 0)) (Primrec.const true)
      (Primrec.list_all hargs
        (primrec_eqBool (primrec_nthNat' (htDepths.comp Primrec.fst) Primrec.snd)
                        (hd.comp Primrec.fst)))
  have hany_tbl : Primrec (fun (q : Q) =>
      relTbl.any (fun row =>
        decide (row.length = 3) &&
        decide (nthNat row 0 = ((nthList q.1.2.1 q.2).drop 2).length) &&
        decide (nthNat row 2 = nthNat (nthList q.1.2.1 q.2) 1) &&
        (if decide (nthNat q.1.2.2.2 q.2 = 0) then true else
          decide (nthList q.1.2.2.1 q.2 =
            [2, ((nthList q.1.2.1 q.2).drop 2).length, nthNat row 1] ++
              gatherCodes q.1.1.2.1 ((nthList q.1.2.1 q.2).drop 2))))) :=
    Primrec.list_any (Primrec.const relTbl)
      (primrec_and
        (primrec_and
          (primrec_and
            (primrec_eqBool (Primrec.list_length.comp Primrec.snd) (Primrec.const 3))
            (primrec_eqBool (primrec_nthNat' Primrec.snd (Primrec.const 0)) (hk.comp Primrec.fst)))
          (primrec_eqBool (primrec_nthNat' Primrec.snd (Primrec.const 2)) (hn1.comp Primrec.fst)))
        (primrec_condBool (primrec_eqBool (hd.comp Primrec.fst) (Primrec.const 0)) (Primrec.const true)
          (primrec_eqBool (hcode.comp Primrec.fst)
            (Primrec.list_append.comp
              (primrec_list_mk3 (Primrec.const 2) (hk.comp Primrec.fst)
                                (primrec_nthNat' Primrec.snd (Primrec.const 1)))
              (primrec_gatherCodes.comp (htCodes.comp Primrec.fst) (hargs.comp Primrec.fst))))))
  have hall_d' : Primrec (fun (q : Q) =>
      ((nthList q.1.2.1 q.2).drop 2).all (fun a => decide (nthNat q.1.1.2.2 a = nthNat q.1.2.2.2 q.2))) :=
    Primrec.list_all hargs
      (primrec_eqBool (primrec_nthNat' (htDepths.comp Primrec.fst) Primrec.snd)
                      (hd.comp Primrec.fst))
  have hany_tbl' : Primrec (fun (q : Q) =>
      relTbl.any (fun row =>
        decide (row.length = 3) &&
        decide (nthNat row 0 = ((nthList q.1.2.1 q.2).drop 2).length) &&
        decide (nthNat row 2 = nthNat (nthList q.1.2.1 q.2) 1) &&
        decide (nthList q.1.2.2.1 q.2 =
          [2, ((nthList q.1.2.1 q.2).drop 2).length, nthNat row 1] ++
            gatherCodes q.1.1.2.1 ((nthList q.1.2.1 q.2).drop 2)))) :=
    Primrec.list_any (Primrec.const relTbl)
      (primrec_and
        (primrec_and
          (primrec_and
            (primrec_eqBool (Primrec.list_length.comp Primrec.snd) (Primrec.const 3))
            (primrec_eqBool (primrec_nthNat' Primrec.snd (Primrec.const 0)) (hk.comp Primrec.fst)))
          (primrec_eqBool (primrec_nthNat' Primrec.snd (Primrec.const 2)) (hn1.comp Primrec.fst)))
        (primrec_eqBool (hcode.comp Primrec.fst)
          (Primrec.list_append.comp
            (primrec_list_mk3 (Primrec.const 2) (hk.comp Primrec.fst)
                              (primrec_nthNat' Primrec.snd (Primrec.const 1)))
            (primrec_gatherCodes.comp (htCodes.comp Primrec.fst) (hargs.comp Primrec.fst)))))
  have h2 := primrec_and
    (primrec_and (Primrec.nat_le.decide.comp (Primrec.const 2) hlen)
                 (primrec_all_lt_range hargs (Primrec.list_length.comp hterms)))
    (primrec_condBool (primrec_eqBool hd (Primrec.const 0)) (Primrec.const true)
      (primrec_and hall_d' hany_tbl'))
  have h3 := primrec_and
    (primrec_and
      (primrec_and (primrec_eqBool hlen (Primrec.const 3)) (primrec_ltBool hn1 hi))
      (primrec_ltBool hn2 hi))
    (primrec_condBool (primrec_eqBool hd (Primrec.const 0)) (Primrec.const true)
      (primrec_and
        (primrec_and
          (primrec_eqBool (primrec_nthNat' hfDepths hn1) hd)
          (primrec_eqBool (primrec_nthNat' hfDepths hn2) hd))
        (primrec_eqBool hcode
          (Primrec.list_cons.comp (Primrec.const 3)
            (Primrec.list_append.comp (primrec_nthList' hfCodes hn1) (primrec_nthList' hfCodes hn2))))))
  have h4 := primrec_and
    (primrec_and (primrec_eqBool hlen (Primrec.const 3)) (primrec_ltBool hn2 hi))
    (primrec_condBool (primrec_eqBool hd (Primrec.const 0)) (Primrec.const true)
      (primrec_and
        (primrec_and
          (primrec_eqBool hn1 (Primrec.nat_sub.comp hd (Primrec.const 1)))
          (primrec_eqBool (primrec_nthNat' hfDepths hn2) (Primrec.succ.comp hd)))
        (primrec_eqBool hcode (Primrec.list_cons.comp (Primrec.const 4) (primrec_nthList' hfCodes hn2)))))
  have hbody := primrec_condBool (primrec_eqBool htag (Primrec.const 0)) h0
    (primrec_condBool (primrec_eqBool htag (Primrec.const 1)) h1
      (primrec_condBool (primrec_eqBool htag (Primrec.const 2)) h2
        (primrec_condBool (primrec_eqBool htag (Primrec.const 3)) h3
          (primrec_condBool (primrec_eqBool htag (Primrec.const 4)) h4
            (Primrec.const false)))))
  exact primrec_and
    (primrec_and
      (primrec_eqBool (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))
                      (Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
      (primrec_eqBool (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))
                      (Primrec.list_length.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
    (Primrec.list_all (Primrec.list_range.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))) hbody)

end H1Comp

namespace H1Comp

/-- Pack type for `checkProofLines`. -/
abbrev ProofArg :=
  List (List ℕ) × List (List ℕ) × List (List ℕ) × List (List ℕ) ×
  List (List ℕ) × List (List ℕ) × List ℕ

lemma primrec_checkProofLines :
    Primrec (fun (p : ProofArg × List (List ℕ)) =>
      checkProofLines p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2.1 p.1.2.2.2.2.2.1 p.1.2.2.2.2.2.2 p.2) := by
  unfold checkProofLines
  let Q := (ProofArg × List (List ℕ)) × ℕ
  have hfEqR : Primrec (fun (q : Q) => q.1.2) := Primrec.snd.comp Primrec.fst
  have hforms : Primrec (fun (q : Q) => q.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hif : Primrec (fun (q : Q) => q.1.1.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hff : Primrec (fun (q : Q) => q.1.1.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  have hfs : Primrec (fun (q : Q) => q.1.1.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
  have hhyps : Primrec (fun (q : Q) => q.1.1.2.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))))
  have hjusts : Primrec (fun (q : Q) => q.1.1.2.2.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))))
  have hlines : Primrec (fun (q : Q) => q.1.1.2.2.2.2.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))))
  have hi : Primrec (fun (q : Q) => q.2) := Primrec.snd
  have hline := primrec_nthNat' hlines hi
  have hjust := primrec_nthList' hjusts hi
  have hjtag := primrec_nthNat' hjust (Primrec.const 0)
  have hjlen := Primrec.list_length.comp hjust
  have hj1 := primrec_nthNat' hjust (Primrec.const 1)
  have hj2 := primrec_nthNat' hjust (Primrec.const 2)
  have hj3 := primrec_nthNat' hjust (Primrec.const 3)
  have hj4 := primrec_nthNat' hjust (Primrec.const 4)
  have hnode := primrec_nthList' hforms hline
  have hnlen := Primrec.list_length.comp hnode
  have hn0 := primrec_nthNat' hnode (Primrec.const 0)
  have hn1 := primrec_nthNat' hnode (Primrec.const 1)
  have hn2 := primrec_nthNat' hnode (Primrec.const 2)
  -- Helper: check `node` is `[tag, a, b]` (for imp/all/eq)
  have isBin (fn : Q → List ℕ) (hfn : Primrec fn) (tag : ℕ) :=
    primrec_and (primrec_eqBool (Primrec.list_length.comp hfn) (Primrec.const 3))
                (primrec_eqBool (primrec_nthNat' hfn (Primrec.const 0)) (Primrec.const tag))
  have isBot (fn : Q → List ℕ) (hfn : Primrec fn) :=
    primrec_and (primrec_eqBool (Primrec.list_length.comp hfn) (Primrec.const 1))
                (primrec_eqBool (primrec_nthNat' hfn (Primrec.const 0)) (Primrec.const 0))
  -- jtag = 0: hyp
  have h0 : Primrec (fun (q : Q) =>
      decide ((nthList q.1.1.2.2.2.2.2.1 q.2).length = 1) &&
      q.1.1.2.2.2.2.1.any (fun r =>
        decide (nthNat r 0 = nthNat q.1.1.2.2.2.2.2.2 q.2) ||
        memRow q.1.2 [nthNat r 0, nthNat q.1.1.2.2.2.2.2.2 q.2])) :=
    primrec_and (primrec_eqBool hjlen (Primrec.const 1))
      (Primrec.list_any hhyps
        (primrec_or
          (primrec_eqBool (primrec_nthNat' Primrec.snd (Primrec.const 0)) (hline.comp Primrec.fst))
          (primrec_memRow.comp (hfEqR.comp Primrec.fst)
            (Primrec.list_cons.comp (primrec_nthNat' Primrec.snd (Primrec.const 0))
              (Primrec.list_cons.comp (hline.comp Primrec.fst) (Primrec.const []))))))
  -- jtag = 1: propK
  have hm1 := primrec_nthList' hforms hn2
  have h1 := primrec_and
    (primrec_and
      (primrec_and
        (primrec_and (primrec_eqBool hjlen (Primrec.const 3)) (isBin _ hnode 3))
        (primrec_eqBool hn1 hj1))
      (primrec_and (isBin _ hm1 3) (primrec_eqBool (primrec_nthNat' hm1 (Primrec.const 1)) hj2)))
    (primrec_eqBool (primrec_nthNat' hm1 (Primrec.const 2)) hj1)
  -- jtag = 2: propS
  have hlhs2 := primrec_nthList' hforms hn1
  have hrhs2 := primrec_nthList' hforms hn2
  have hl2 := primrec_nthList' hforms (primrec_nthNat' hlhs2 (Primrec.const 2))
  have hr1 := primrec_nthList' hforms (primrec_nthNat' hrhs2 (Primrec.const 1))
  have hr2 := primrec_nthList' hforms (primrec_nthNat' hrhs2 (Primrec.const 2))
  have h2 := primrec_and
    (primrec_and
      (primrec_and
        (primrec_and (primrec_eqBool hjlen (Primrec.const 4)) (isBin _ hnode 3))
        (primrec_and (isBin _ hlhs2 3) (primrec_eqBool (primrec_nthNat' hlhs2 (Primrec.const 1)) hj1)))
      (primrec_and (isBin _ hl2 3)
        (primrec_and (primrec_eqBool (primrec_nthNat' hl2 (Primrec.const 1)) hj2)
                     (primrec_eqBool (primrec_nthNat' hl2 (Primrec.const 2)) hj3))))
    (primrec_and (isBin _ hrhs2 3)
      (primrec_and
        (primrec_and (isBin _ hr1 3)
          (primrec_and (primrec_eqBool (primrec_nthNat' hr1 (Primrec.const 1)) hj1)
                       (primrec_eqBool (primrec_nthNat' hr1 (Primrec.const 2)) hj2)))
        (primrec_and (isBin _ hr2 3)
          (primrec_and (primrec_eqBool (primrec_nthNat' hr2 (Primrec.const 1)) hj1)
                       (primrec_eqBool (primrec_nthNat' hr2 (Primrec.const 2)) hj3)))))
  -- jtag = 3: dne
  have hnnp := primrec_nthList' hforms hn1
  have hnp := primrec_nthList' hforms (primrec_nthNat' hnnp (Primrec.const 1))
  have hbot1 := primrec_nthList' hforms (primrec_nthNat' hnnp (Primrec.const 2))
  have hbot2 := primrec_nthList' hforms (primrec_nthNat' hnp (Primrec.const 2))
  have h3 := primrec_and
    (primrec_and
      (primrec_and (primrec_eqBool hjlen (Primrec.const 2)) (isBin _ hnode 3))
      (primrec_and (primrec_eqBool hn2 hj1) (isBin _ hnnp 3)))
    (primrec_and
      (primrec_and (isBin _ hnp 3) (primrec_eqBool (primrec_nthNat' hnp (Primrec.const 1)) hj1))
      (primrec_and (isBot _ hbot1) (isBot _ hbot2)))
  -- jtag = 4: allElim
  have h4 := primrec_and
    (primrec_and
      (primrec_and (primrec_eqBool hjlen (Primrec.const 4)) (isBin _ hnode 3))
      (primrec_and (isBin _ hlhs2 4)
        (primrec_and (primrec_eqBool (primrec_nthNat' hlhs2 (Primrec.const 1)) hj1)
                     (primrec_eqBool (primrec_nthNat' hlhs2 (Primrec.const 2)) hj2))))
    (primrec_and (primrec_memRow.comp hff (primrec_list_mk3 hj2 hj1 hj3))
                 (primrec_memRow.comp hfs (primrec_list_mk4 hj2 hj1 hj3 hn2)))
  -- jtag = 5: allDist
  have himpPQ := primrec_nthList' hforms (primrec_nthNat' hlhs2 (Primrec.const 2))
  have hallP := primrec_nthList' hforms (primrec_nthNat' hrhs2 (Primrec.const 1))
  have hallQ := primrec_nthList' hforms (primrec_nthNat' hrhs2 (Primrec.const 2))
  have h5 := primrec_and
    (primrec_and
      (primrec_and (primrec_eqBool hjlen (Primrec.const 4)) (isBin _ hnode 3))
      (primrec_and
        (primrec_and (isBin _ hlhs2 4) (primrec_eqBool (primrec_nthNat' hlhs2 (Primrec.const 1)) hj1))
        (primrec_and (isBin _ himpPQ 3)
          (primrec_and (primrec_eqBool (primrec_nthNat' himpPQ (Primrec.const 1)) hj2)
                       (primrec_eqBool (primrec_nthNat' himpPQ (Primrec.const 2)) hj3)))))
    (primrec_and (isBin _ hrhs2 3)
      (primrec_and
        (primrec_and (isBin _ hallP 4)
          (primrec_and (primrec_eqBool (primrec_nthNat' hallP (Primrec.const 1)) hj1)
                       (primrec_eqBool (primrec_nthNat' hallP (Primrec.const 2)) hj2)))
        (primrec_and (isBin _ hallQ 4)
          (primrec_and (primrec_eqBool (primrec_nthNat' hallQ (Primrec.const 1)) hj1)
                       (primrec_eqBool (primrec_nthNat' hallQ (Primrec.const 2)) hj3)))))
  -- jtag = 6: allVac
  have h6 := primrec_and
    (primrec_and
      (primrec_and (primrec_eqBool hjlen (Primrec.const 3)) (isBin _ hnode 3))
      (primrec_eqBool hn1 hj2))
    (primrec_and
      (primrec_and (isBin _ hrhs2 4)
        (primrec_and (primrec_eqBool (primrec_nthNat' hrhs2 (Primrec.const 1)) hj1)
                     (primrec_eqBool (primrec_nthNat' hrhs2 (Primrec.const 2)) hj2)))
      (primrec_memRow.comp hif (primrec_list_mk3 hj2 hj1 (Primrec.const 0))))
  -- jtag = 7: eqRefl
  have h7 := primrec_and
    (primrec_and (primrec_eqBool hjlen (Primrec.const 2)) (isBin _ hnode 1))
    (primrec_and (primrec_eqBool hn1 hj1) (primrec_eqBool hn2 hj1))
  -- jtag = 8: eqSubst
  have h8 := primrec_and
    (primrec_and
      (primrec_and (primrec_eqBool hjlen (Primrec.const 5)) (isBin _ hnode 3))
      (primrec_and (isBin _ hlhs2 1)
        (primrec_and (primrec_eqBool (primrec_nthNat' hlhs2 (Primrec.const 1)) hj3)
                     (primrec_eqBool (primrec_nthNat' hlhs2 (Primrec.const 2)) hj4))))
    (primrec_and (isBin _ hrhs2 3)
      (primrec_and
        (primrec_and (primrec_memRow.comp hff (primrec_list_mk3 hj2 hj1 hj3))
                     (primrec_memRow.comp hff (primrec_list_mk3 hj2 hj1 hj4)))
        (primrec_and (primrec_memRow.comp hfs (primrec_list_mk4 hj2 hj1 hj3 (primrec_nthNat' hrhs2 (Primrec.const 1))))
                     (primrec_memRow.comp hfs (primrec_list_mk4 hj2 hj1 hj4 (primrec_nthNat' hrhs2 (Primrec.const 2)))))))
  -- jtag = 9: mp
  have himpMP := primrec_nthList' hforms (primrec_nthNat' hlines hj1)
  have h9 := primrec_and
    (primrec_and
      (primrec_and (primrec_eqBool hjlen (Primrec.const 3)) (primrec_ltBool hj1 hi))
      (primrec_ltBool hj2 hi))
    (primrec_and (isBin _ himpMP 3)
      (primrec_and (primrec_eqBool (primrec_nthNat' himpMP (Primrec.const 1)) (primrec_nthNat' hlines hj2))
                   (primrec_eqBool (primrec_nthNat' himpMP (Primrec.const 2)) hline)))
  -- jtag = 10: gen
  have h10 := primrec_and
    (primrec_and (primrec_eqBool hjlen (Primrec.const 3)) (primrec_ltBool hj2 hi))
    (primrec_and (isBin _ hnode 4)
      (primrec_and (primrec_eqBool hn1 hj1)
                   (primrec_eqBool hn2 (primrec_nthNat' hlines hj2))))
  have hbody := primrec_and (primrec_ltBool hline (Primrec.list_length.comp hforms))
    (primrec_condBool (primrec_eqBool hjtag (Primrec.const 0)) h0
      (primrec_condBool (primrec_eqBool hjtag (Primrec.const 1)) h1
        (primrec_condBool (primrec_eqBool hjtag (Primrec.const 2)) h2
          (primrec_condBool (primrec_eqBool hjtag (Primrec.const 3)) h3
            (primrec_condBool (primrec_eqBool hjtag (Primrec.const 4)) h4
              (primrec_condBool (primrec_eqBool hjtag (Primrec.const 5)) h5
                (primrec_condBool (primrec_eqBool hjtag (Primrec.const 6)) h6
                  (primrec_condBool (primrec_eqBool hjtag (Primrec.const 7)) h7
                    (primrec_condBool (primrec_eqBool hjtag (Primrec.const 8)) h8
                      (primrec_condBool (primrec_eqBool hjtag (Primrec.const 9)) h9
                        (primrec_condBool (primrec_eqBool hjtag (Primrec.const 10)) h10
                          (Primrec.const false))))))))))))
  have hbody₂ : Primrec₂ (fun (p : ProofArg × List (List ℕ)) (i : ℕ) =>
      decide (nthNat p.1.2.2.2.2.2.2 i < p.1.1.length) &&
      if decide (nthNat (nthList p.1.2.2.2.2.2.1 i) 0 = 0) then
        decide ((nthList p.1.2.2.2.2.2.1 i).length = 1) &&
        p.1.2.2.2.2.1.any (fun r => decide (nthNat r 0 = nthNat p.1.2.2.2.2.2.2 i) || memRow p.2 [nthNat r 0, nthNat p.1.2.2.2.2.2.2 i])
      else if decide (nthNat (nthList p.1.2.2.2.2.2.1 i) 0 = 1) then
        decide ((nthList p.1.2.2.2.2.2.1 i).length = 3) &&
        decide ((nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)).length = 3) &&
        decide (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 0 = 3) &&
        decide (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 1 = nthNat (nthList p.1.2.2.2.2.2.1 i) 1) &&
        decide ((nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 2)).length = 3) &&
        decide (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 2)) 0 = 3) &&
        decide (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 2)) 1 = nthNat (nthList p.1.2.2.2.2.2.1 i) 2) &&
        decide (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 2)) 2 = nthNat (nthList p.1.2.2.2.2.2.1 i) 1)
      else if decide (nthNat (nthList p.1.2.2.2.2.2.1 i) 0 = 2) then
        decide ((nthList p.1.2.2.2.2.2.1 i).length = 4) &&
        decide ((nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)).length = 3) &&
        decide (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 0 = 3) &&
        decide ((nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 1)).length = 3) &&
        decide (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 1)) 0 = 3) &&
        decide (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 1)) 1 = nthNat (nthList p.1.2.2.2.2.2.1 i) 1) &&
        decide ((nthList p.1.1 (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 1)) 2)).length = 3) &&
        decide (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 1)) 2)) 0 = 3) &&
        decide (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 1)) 2)) 1 = nthNat (nthList p.1.2.2.2.2.2.1 i) 2) &&
        decide (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 1)) 2)) 2 = nthNat (nthList p.1.2.2.2.2.2.1 i) 3) &&
        decide ((nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 2)).length = 3) &&
        decide (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 2)) 0 = 3) &&
        decide ((nthList p.1.1 (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 2)) 1)).length = 3) &&
        decide (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 2)) 1)) 0 = 3) &&
        decide (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 2)) 1)) 1 = nthNat (nthList p.1.2.2.2.2.2.1 i) 1) &&
        decide (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 2)) 1)) 2 = nthNat (nthList p.1.2.2.2.2.2.1 i) 2) &&
        decide ((nthList p.1.1 (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 2)) 2)).length = 3) &&
        decide (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 2)) 2)) 0 = 3) &&
        decide (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 2)) 2)) 1 = nthNat (nthList p.1.2.2.2.2.2.1 i) 1) &&
        decide (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 2)) 2)) 2 = nthNat (nthList p.1.2.2.2.2.2.1 i) 3)
      else if decide (nthNat (nthList p.1.2.2.2.2.2.1 i) 0 = 3) then
        decide ((nthList p.1.2.2.2.2.2.1 i).length = 2) &&
        decide ((nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)).length = 3) &&
        decide (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 0 = 3) &&
        decide (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 2 = nthNat (nthList p.1.2.2.2.2.2.1 i) 1) &&
        decide ((nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 1)).length = 3) &&
        decide (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 1)) 0 = 3) &&
        decide ((nthList p.1.1 (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 1)) 1)).length = 3) &&
        decide (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 1)) 1)) 0 = 3) &&
        decide (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 1)) 1)) 1 = nthNat (nthList p.1.2.2.2.2.2.1 i) 1) &&
        decide ((nthList p.1.1 (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 1)) 2)).length = 1) &&
        decide (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 1)) 2)) 0 = 0) &&
        decide ((nthList p.1.1 (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 1)) 1)) 2)).length = 1) &&
        decide (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 1)) 1)) 2)) 0 = 0)
      else if decide (nthNat (nthList p.1.2.2.2.2.2.1 i) 0 = 4) then
        decide ((nthList p.1.2.2.2.2.2.1 i).length = 4) &&
        decide ((nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)).length = 3) &&
        decide (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 0 = 3) &&
        decide ((nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 1)).length = 3) &&
        decide (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 1)) 0 = 4) &&
        decide (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 1)) 1 = nthNat (nthList p.1.2.2.2.2.2.1 i) 1) &&
        decide (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 1)) 2 = nthNat (nthList p.1.2.2.2.2.2.1 i) 2) &&
        memRow p.1.2.2.1 [nthNat (nthList p.1.2.2.2.2.2.1 i) 2, nthNat (nthList p.1.2.2.2.2.2.1 i) 1, nthNat (nthList p.1.2.2.2.2.2.1 i) 3] &&
        memRow p.1.2.2.2.1 [nthNat (nthList p.1.2.2.2.2.2.1 i) 2, nthNat (nthList p.1.2.2.2.2.2.1 i) 1, nthNat (nthList p.1.2.2.2.2.2.1 i) 3, nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 2]
      else if decide (nthNat (nthList p.1.2.2.2.2.2.1 i) 0 = 5) then
        decide ((nthList p.1.2.2.2.2.2.1 i).length = 4) &&
        decide ((nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)).length = 3) &&
        decide (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 0 = 3) &&
        decide ((nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 1)).length = 3) &&
        decide (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 1)) 0 = 4) &&
        decide (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 1)) 1 = nthNat (nthList p.1.2.2.2.2.2.1 i) 1) &&
        decide ((nthList p.1.1 (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 1)) 2)).length = 3) &&
        decide (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 1)) 2)) 0 = 3) &&
        decide (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 1)) 2)) 1 = nthNat (nthList p.1.2.2.2.2.2.1 i) 2) &&
        decide (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 1)) 2)) 2 = nthNat (nthList p.1.2.2.2.2.2.1 i) 3) &&
        decide ((nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 2)).length = 3) &&
        decide (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 2)) 0 = 3) &&
        decide ((nthList p.1.1 (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 2)) 1)).length = 3) &&
        decide (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 2)) 1)) 0 = 4) &&
        decide (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 2)) 1)) 1 = nthNat (nthList p.1.2.2.2.2.2.1 i) 1) &&
        decide (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 2)) 1)) 2 = nthNat (nthList p.1.2.2.2.2.2.1 i) 2) &&
        decide ((nthList p.1.1 (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 2)) 2)).length = 3) &&
        decide (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 2)) 2)) 0 = 4) &&
        decide (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 2)) 2)) 1 = nthNat (nthList p.1.2.2.2.2.2.1 i) 1) &&
        decide (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 2)) 2)) 2 = nthNat (nthList p.1.2.2.2.2.2.1 i) 3)
      else if decide (nthNat (nthList p.1.2.2.2.2.2.1 i) 0 = 6) then
        decide ((nthList p.1.2.2.2.2.2.1 i).length = 3) &&
        decide ((nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)).length = 3) &&
        decide (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 0 = 3) &&
        decide (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 1 = nthNat (nthList p.1.2.2.2.2.2.1 i) 2) &&
        decide ((nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 2)).length = 3) &&
        decide (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 2)) 0 = 4) &&
        decide (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 2)) 1 = nthNat (nthList p.1.2.2.2.2.2.1 i) 1) &&
        decide (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 2)) 2 = nthNat (nthList p.1.2.2.2.2.2.1 i) 2) &&
        memRow p.1.2.1 [nthNat (nthList p.1.2.2.2.2.2.1 i) 2, nthNat (nthList p.1.2.2.2.2.2.1 i) 1, 0]
      else if decide (nthNat (nthList p.1.2.2.2.2.2.1 i) 0 = 7) then
        decide ((nthList p.1.2.2.2.2.2.1 i).length = 2) &&
        decide ((nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)).length = 3) &&
        decide (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 0 = 1) &&
        decide (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 1 = nthNat (nthList p.1.2.2.2.2.2.1 i) 1) &&
        decide (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 2 = nthNat (nthList p.1.2.2.2.2.2.1 i) 1)
      else if decide (nthNat (nthList p.1.2.2.2.2.2.1 i) 0 = 8) then
        decide ((nthList p.1.2.2.2.2.2.1 i).length = 5) &&
        decide ((nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)).length = 3) &&
        decide (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 0 = 3) &&
        decide ((nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 1)).length = 3) &&
        decide (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 1)) 0 = 1) &&
        decide (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 1)) 1 = nthNat (nthList p.1.2.2.2.2.2.1 i) 3) &&
        decide (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 1)) 2 = nthNat (nthList p.1.2.2.2.2.2.1 i) 4) &&
        decide ((nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 2)).length = 3) &&
        decide (nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 2)) 0 = 3) &&
        memRow p.1.2.2.1 [nthNat (nthList p.1.2.2.2.2.2.1 i) 2, nthNat (nthList p.1.2.2.2.2.2.1 i) 1, nthNat (nthList p.1.2.2.2.2.2.1 i) 3] &&
        memRow p.1.2.2.1 [nthNat (nthList p.1.2.2.2.2.2.1 i) 2, nthNat (nthList p.1.2.2.2.2.2.1 i) 1, nthNat (nthList p.1.2.2.2.2.2.1 i) 4] &&
        memRow p.1.2.2.2.1 [nthNat (nthList p.1.2.2.2.2.2.1 i) 2, nthNat (nthList p.1.2.2.2.2.2.1 i) 1, nthNat (nthList p.1.2.2.2.2.2.1 i) 3, nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 2)) 1] &&
        memRow p.1.2.2.2.1 [nthNat (nthList p.1.2.2.2.2.2.1 i) 2, nthNat (nthList p.1.2.2.2.2.2.1 i) 1, nthNat (nthList p.1.2.2.2.2.2.1 i) 4, nthNat (nthList p.1.1 (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 2)) 2]
      else if decide (nthNat (nthList p.1.2.2.2.2.2.1 i) 0 = 9) then
        decide ((nthList p.1.2.2.2.2.2.1 i).length = 3) &&
        decide (nthNat (nthList p.1.2.2.2.2.2.1 i) 1 < i) &&
        decide (nthNat (nthList p.1.2.2.2.2.2.1 i) 2 < i) &&
        decide ((nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 (nthNat (nthList p.1.2.2.2.2.2.1 i) 1))).length = 3) &&
        decide (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 (nthNat (nthList p.1.2.2.2.2.2.1 i) 1))) 0 = 3) &&
        decide (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 (nthNat (nthList p.1.2.2.2.2.2.1 i) 1))) 1 = nthNat p.1.2.2.2.2.2.2 (nthNat (nthList p.1.2.2.2.2.2.1 i) 2)) &&
        decide (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 (nthNat (nthList p.1.2.2.2.2.2.1 i) 1))) 2 = nthNat p.1.2.2.2.2.2.2 i)
      else if decide (nthNat (nthList p.1.2.2.2.2.2.1 i) 0 = 10) then
        decide ((nthList p.1.2.2.2.2.2.1 i).length = 3) &&
        decide (nthNat (nthList p.1.2.2.2.2.2.1 i) 2 < i) &&
        decide ((nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)).length = 3) &&
        decide (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 0 = 4) &&
        decide (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 1 = nthNat (nthList p.1.2.2.2.2.2.1 i) 1) &&
        decide (nthNat (nthList p.1.1 (nthNat p.1.2.2.2.2.2.2 i)) 2 = nthNat p.1.2.2.2.2.2.2 (nthNat (nthList p.1.2.2.2.2.2.1 i) 2))
      else false) :=
    hbody.of_eq fun q => by
      dsimp only
      congr 1
      by_cases e0 : nthNat (nthList q.1.1.2.2.2.2.2.1 q.2) 0 = 0
      · simp only [e0, decide_true, ite_true]
      · simp only [e0, decide_false, Bool.false_eq_true, ite_false]
        by_cases e1 : nthNat (nthList q.1.1.2.2.2.2.2.1 q.2) 0 = 1
        · simp only [e1, decide_true, ite_true, Bool.and_assoc]
        · simp only [e1, decide_false, Bool.false_eq_true, ite_false]
          by_cases e2 : nthNat (nthList q.1.1.2.2.2.2.2.1 q.2) 0 = 2
          · simp only [e2, decide_true, ite_true, Bool.and_assoc]
          · simp only [e2, decide_false, Bool.false_eq_true, ite_false]
            by_cases e3 : nthNat (nthList q.1.1.2.2.2.2.2.1 q.2) 0 = 3
            · simp only [e3, decide_true, ite_true, Bool.and_assoc]
            · simp only [e3, decide_false, Bool.false_eq_true, ite_false]
              by_cases e4 : nthNat (nthList q.1.1.2.2.2.2.2.1 q.2) 0 = 4
              · simp only [e4, decide_true, ite_true, Bool.and_assoc]
              · simp only [e4, decide_false, Bool.false_eq_true, ite_false]
                by_cases e5 : nthNat (nthList q.1.1.2.2.2.2.2.1 q.2) 0 = 5
                · simp only [e5, decide_true, ite_true, Bool.and_assoc]
                · simp only [e5, decide_false, Bool.false_eq_true, ite_false]
                  by_cases e6 : nthNat (nthList q.1.1.2.2.2.2.2.1 q.2) 0 = 6
                  · simp only [e6, decide_true, ite_true, Bool.and_assoc]
                  · simp only [e6, decide_false, Bool.false_eq_true, ite_false]
                    by_cases e7 : nthNat (nthList q.1.1.2.2.2.2.2.1 q.2) 0 = 7
                    · simp only [e7, decide_true, ite_true, Bool.and_assoc]
                    · simp only [e7, decide_false, Bool.false_eq_true, ite_false]
                      by_cases e8 : nthNat (nthList q.1.1.2.2.2.2.2.1 q.2) 0 = 8
                      · simp only [e8, decide_true, ite_true, Bool.and_assoc]
                      · simp only [e8, decide_false, Bool.false_eq_true, ite_false]
                        by_cases e9 : nthNat (nthList q.1.1.2.2.2.2.2.1 q.2) 0 = 9
                        · simp only [e9, decide_true, ite_true, Bool.and_assoc]
                        · simp only [e9, decide_false, Bool.false_eq_true, ite_false]
                          by_cases e10 : nthNat (nthList q.1.1.2.2.2.2.2.1 q.2) 0 = 10
                          · simp only [e10, decide_true, ite_true, Bool.and_assoc]
                          · simp only [e10, decide_false, Bool.false_eq_true, ite_false]
  exact primrec_and
    (primrec_eqBool (Primrec.list_length.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))))
                    (Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))))))
    (Primrec.list_all
      (Primrec.list_range.comp (Primrec.list_length.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))))))
      hbody₂)

lemma primrec_checkTEqR : Primrec₂ checkTEqR := by
  unfold checkTEqR
  let Q := (List (List ℕ) × List (List ℕ)) × List ℕ
  have ht1 : Primrec (fun (p : Q) => nthNat p.2 0) := primrec_nthNat' Primrec.snd (Primrec.const 0)
  have ht2 : Primrec (fun (p : Q) => nthNat p.2 1) := primrec_nthNat' Primrec.snd (Primrec.const 1)
  have hn1 := primrec_nthList' (Primrec.fst.comp Primrec.fst) ht1
  have hn2 := primrec_nthList' (Primrec.fst.comp Primrec.fst) ht2
  have htag := primrec_nthNat' hn1 (Primrec.const 0)
  have ha1 := primrec_list_drop.comp hn1 (Primrec.const 2)
  have ha2 := primrec_list_drop.comp hn2 (Primrec.const 2)
  have h0 := primrec_and
    (primrec_and (primrec_and (primrec_eqBool (Primrec.list_length.comp hn1) (Primrec.const 2))
                              (primrec_eqBool (Primrec.list_length.comp hn2) (Primrec.const 2)))
                 (primrec_eqBool (primrec_nthNat' hn2 (Primrec.const 0)) (Primrec.const 0)))
    (primrec_eqBool (primrec_nthNat' hn1 (Primrec.const 1)) (primrec_nthNat' hn2 (Primrec.const 1)))
  have hzip := primrec_list_zip_nat.comp ha1 ha2
  have hall_zip : Primrec (fun (p : Q) =>
      ((nthList p.1.1 (nthNat p.2 0)).drop 2 |>.zip ((nthList p.1.1 (nthNat p.2 1)).drop 2)).all
        (fun q => memRow p.1.2 [q.1, q.2])) :=
    Primrec.list_all hzip
      (primrec_memRow.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.const []))))
  have h1 := primrec_and
    (primrec_and
      (primrec_and
        (primrec_and
          (primrec_and
            (primrec_and (Primrec.nat_le.decide.comp (Primrec.const 2) (Primrec.list_length.comp hn1))
                         (Primrec.nat_le.decide.comp (Primrec.const 2) (Primrec.list_length.comp hn2)))
            (primrec_eqBool (primrec_nthNat' hn2 (Primrec.const 0)) (Primrec.const 1)))
          (primrec_eqBool (primrec_nthNat' hn1 (Primrec.const 1)) (primrec_nthNat' hn2 (Primrec.const 1))))
        (primrec_eqBool (Primrec.list_length.comp ha1) (Primrec.list_length.comp ha2)))
      (primrec_all_lt_range ha1 ht1))
    hall_zip
  have h5_te := primrec_and
    (primrec_and (primrec_and (primrec_eqBool (Primrec.list_length.comp hn1) (Primrec.const 2))
                              (primrec_eqBool (Primrec.list_length.comp hn2) (Primrec.const 2)))
                 (primrec_eqBool (primrec_nthNat' hn2 (Primrec.const 0)) (Primrec.const 5)))
    (primrec_eqBool (primrec_nthNat' hn1 (Primrec.const 1)) (primrec_nthNat' hn2 (Primrec.const 1)))
  have hbody := primrec_and (primrec_eqBool (Primrec.list_length.comp Primrec.snd) (Primrec.const 2))
    (primrec_condBool (primrec_eqBool htag (Primrec.const 0)) h0
      (primrec_condBool (primrec_eqBool htag (Primrec.const 1)) h1
        (primrec_condBool (primrec_eqBool htag (Primrec.const 5)) h5_te (Primrec.const false))))
  exact Primrec.list_all Primrec.snd hbody

lemma primrec_checkFEqR :
    Primrec (fun (a : List (List ℕ) × List (List ℕ) × List (List ℕ)) =>
      checkFEqR a.1 a.2.1 a.2.2) := by
  unfold checkFEqR
  let Q := (List (List ℕ) × List (List ℕ) × List (List ℕ)) × List ℕ
  have hforms : Primrec (fun (q : Q) => q.1.1) := Primrec.fst.comp Primrec.fst
  have htEq : Primrec (fun (q : Q) => q.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hfEq : Primrec (fun (q : Q) => q.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hp1 : Primrec (fun (q : Q) => nthNat q.2 0) := primrec_nthNat' Primrec.snd (Primrec.const 0)
  have hp2 : Primrec (fun (q : Q) => nthNat q.2 1) := primrec_nthNat' Primrec.snd (Primrec.const 1)
  have hn1 := primrec_nthList' hforms hp1
  have hn2 := primrec_nthList' hforms hp2
  have htag := primrec_nthNat' hn1 (Primrec.const 0)
  have ha1 := primrec_list_drop.comp hn1 (Primrec.const 2)
  have ha2 := primrec_list_drop.comp hn2 (Primrec.const 2)
  have mk2 (x y : Q → ℕ) (hx : Primrec x) (hy : Primrec y) :=
    Primrec.list_cons.comp hx (Primrec.list_cons.comp hy (Primrec.const []))
  have h0 := primrec_and
    (primrec_and (primrec_eqBool (Primrec.list_length.comp hn1) (Primrec.const 1))
                 (primrec_eqBool (Primrec.list_length.comp hn2) (Primrec.const 1)))
    (primrec_eqBool (primrec_nthNat' hn2 (Primrec.const 0)) (Primrec.const 0))
  have h1 := primrec_and
    (primrec_and
      (primrec_and
        (primrec_and (primrec_eqBool (Primrec.list_length.comp hn1) (Primrec.const 3))
                     (primrec_eqBool (Primrec.list_length.comp hn2) (Primrec.const 3)))
        (primrec_eqBool (primrec_nthNat' hn2 (Primrec.const 0)) (Primrec.const 1)))
      (primrec_memRow.comp htEq (mk2 _ _ (primrec_nthNat' hn1 (Primrec.const 1)) (primrec_nthNat' hn2 (Primrec.const 1)))))
    (primrec_memRow.comp htEq (mk2 _ _ (primrec_nthNat' hn1 (Primrec.const 2)) (primrec_nthNat' hn2 (Primrec.const 2))))
  have hzip := primrec_list_zip_nat.comp ha1 ha2
  have hall_zip : Primrec (fun (q : Q) =>
      ((nthList q.1.1 (nthNat q.2 0)).drop 2 |>.zip ((nthList q.1.1 (nthNat q.2 1)).drop 2)).all
        (fun p => memRow q.1.2.1 [p.1, p.2])) :=
    Primrec.list_all hzip
      (primrec_memRow.comp (htEq.comp Primrec.fst)
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.const []))))
  have h2 := primrec_and
    (primrec_and
      (primrec_and
        (primrec_and
          (primrec_and (Primrec.nat_le.decide.comp (Primrec.const 2) (Primrec.list_length.comp hn1))
                       (Primrec.nat_le.decide.comp (Primrec.const 2) (Primrec.list_length.comp hn2)))
          (primrec_eqBool (primrec_nthNat' hn2 (Primrec.const 0)) (Primrec.const 2)))
        (primrec_eqBool (primrec_nthNat' hn1 (Primrec.const 1)) (primrec_nthNat' hn2 (Primrec.const 1))))
      (primrec_eqBool (Primrec.list_length.comp ha1) (Primrec.list_length.comp ha2)))
    hall_zip
  have h3 := primrec_and
    (primrec_and
      (primrec_and
        (primrec_and
          (primrec_and
            (primrec_and (primrec_eqBool (Primrec.list_length.comp hn1) (Primrec.const 3))
                         (primrec_eqBool (Primrec.list_length.comp hn2) (Primrec.const 3)))
            (primrec_eqBool (primrec_nthNat' hn2 (Primrec.const 0)) (Primrec.const 3)))
          (primrec_ltBool (primrec_nthNat' hn1 (Primrec.const 1)) hp1))
        (primrec_ltBool (primrec_nthNat' hn1 (Primrec.const 2)) hp1))
      (primrec_memRow.comp hfEq (mk2 _ _ (primrec_nthNat' hn1 (Primrec.const 1)) (primrec_nthNat' hn2 (Primrec.const 1)))))
    (primrec_memRow.comp hfEq (mk2 _ _ (primrec_nthNat' hn1 (Primrec.const 2)) (primrec_nthNat' hn2 (Primrec.const 2))))
  have h4 := primrec_and
    (primrec_and
      (primrec_and
        (primrec_and
          (primrec_and (primrec_eqBool (Primrec.list_length.comp hn1) (Primrec.const 3))
                       (primrec_eqBool (Primrec.list_length.comp hn2) (Primrec.const 3)))
          (primrec_eqBool (primrec_nthNat' hn2 (Primrec.const 0)) (Primrec.const 4)))
        (primrec_eqBool (primrec_nthNat' hn1 (Primrec.const 1)) (primrec_nthNat' hn2 (Primrec.const 1))))
      (primrec_ltBool (primrec_nthNat' hn1 (Primrec.const 2)) hp1))
    (primrec_memRow.comp hfEq (mk2 _ _ (primrec_nthNat' hn1 (Primrec.const 2)) (primrec_nthNat' hn2 (Primrec.const 2))))
  have hbody := primrec_and (primrec_eqBool (Primrec.list_length.comp Primrec.snd) (Primrec.const 2))
    (primrec_condBool (primrec_eqBool htag (Primrec.const 0)) h0
      (primrec_condBool (primrec_eqBool htag (Primrec.const 1)) h1
        (primrec_condBool (primrec_eqBool htag (Primrec.const 2)) h2
          (primrec_condBool (primrec_eqBool htag (Primrec.const 3)) h3
            (primrec_condBool (primrec_eqBool htag (Primrec.const 4)) h4
              (Primrec.const false))))))
  exact Primrec.list_all (Primrec.snd.comp Primrec.snd) hbody

/-- Packed witness tuple for `checkAll`. -/
abbrev Witness :=
  (List (List ℕ) × List (List ℕ) × List ℕ) ×
  (List (List ℕ) × List (List ℕ) × List ℕ) ×
  List (List ℕ) × List (List ℕ) × List (List ℕ) ×
  List (List ℕ) × List (List ℕ) ×
  (List (List ℕ) × List (List ℕ)) ×
  List (List ℕ) × List (List ℕ) × List ℕ × ℕ

/-- Wrapper calling `checkAll` on a target sentence code and a packed `Witness`. -/
def checkAllW (c_T : Nat.Partrec.Code) (funTbl relTbl : List (List ℕ))
    (target : List ℕ) (w : Witness) : Bool :=
  let td := w.1
  let fd := w.2.1
  let hasVarR := w.2.2.1
  let tSubstR := w.2.2.2.1
  let isFreeR := w.2.2.2.2.1
  let freeForR := w.2.2.2.2.2.1
  let fSubstR := w.2.2.2.2.2.2.1
  let eqPair := w.2.2.2.2.2.2.2.1
  let hyps := w.2.2.2.2.2.2.2.2.1
  let proofJust := w.2.2.2.2.2.2.2.2.2.1
  let proofLines := w.2.2.2.2.2.2.2.2.2.2.1
  let goalIdx := w.2.2.2.2.2.2.2.2.2.2.2
  checkAll c_T funTbl relTbl target
    td.1 td.2.1 td.2.2
    fd.1 fd.2.1 fd.2.2
    hasVarR tSubstR isFreeR freeForR fSubstR eqPair.1 eqPair.2 hyps proofJust proofLines goalIdx

lemma primrec_checkAllW (c_T : Nat.Partrec.Code) (funTbl relTbl : List (List ℕ)) :
    Primrec₂ (checkAllW c_T funTbl relTbl) := by
  have htarget : Primrec (fun (p : List ℕ × Witness) => p.1) := Primrec.fst
  have hw : Primrec (fun (p : List ℕ × Witness) => p.2) := Primrec.snd
  have htd := Primrec.fst.comp hw
  have hterms := Primrec.fst.comp htd
  have hfd := Primrec.fst.comp (Primrec.snd.comp hw)
  have hforms := Primrec.fst.comp hfd
  have hfCodes := Primrec.fst.comp (Primrec.snd.comp hfd)
  have hfDepths := Primrec.snd.comp (Primrec.snd.comp hfd)
  have hr := Primrec.snd.comp (Primrec.snd.comp hw)
  have hhasVarR := Primrec.fst.comp hr
  have hr1 := Primrec.snd.comp hr
  have htSubstR := Primrec.fst.comp hr1
  have hr2 := Primrec.snd.comp hr1
  have hisFreeR := Primrec.fst.comp hr2
  have hr3 := Primrec.snd.comp hr2
  have hfreeForR := Primrec.fst.comp hr3
  have hr4 := Primrec.snd.comp hr3
  have hfSubstR := Primrec.fst.comp hr4
  have hr5 := Primrec.snd.comp hr4
  have heqPair := Primrec.fst.comp hr5
  have htEqR := Primrec.fst.comp heqPair
  have hfEqR := Primrec.snd.comp heqPair
  have hr6 := Primrec.snd.comp hr5
  have hhyps := Primrec.fst.comp hr6
  have hr7 := Primrec.snd.comp hr6
  have hproofJust := Primrec.fst.comp hr7
  have hr8 := Primrec.snd.comp hr7
  have hproofLines := Primrec.fst.comp hr8
  have hgoalIdx := Primrec.snd.comp hr8
  have h1 := (primrec_checkTerms funTbl).comp htd
  have h2 := (primrec_checkForms relTbl).comp (Primrec.pair htd hfd)
  have h3 := primrec_checkHasVarR.comp hterms hhasVarR
  have h4 := primrec_checkTSubstR.comp hterms htSubstR
  have h5 := primrec_checkIsFreeR.comp (Primrec.pair hforms (Primrec.pair hhasVarR hisFreeR))
  have h6 := primrec_checkFreeForR.comp (Primrec.pair hforms (Primrec.pair hhasVarR (Primrec.pair hisFreeR hfreeForR)))
  have h7 := primrec_checkFSubstR.comp (Primrec.pair hforms (Primrec.pair htSubstR hfSubstR))
  have h7a := primrec_checkTEqR.comp hterms htEqR
  have h7b := primrec_checkFEqR.comp (Primrec.pair hforms (Primrec.pair htEqR hfEqR))
  have h8 := (primrec_checkHyps c_T).comp (Primrec.pair hfCodes (Primrec.pair hhyps hfDepths))
  have h9 := primrec_checkProofLines.comp
    (Primrec.pair
      (Primrec.pair hforms (Primrec.pair hisFreeR (Primrec.pair hfreeForR
        (Primrec.pair hfSubstR (Primrec.pair hhyps (Primrec.pair hproofJust hproofLines))))))
      hfEqR)
  have h10 := primrec_ltBool hgoalIdx (Primrec.list_length.comp hforms)
  have h11 := primrec_eqBool (primrec_nthNat' hfDepths hgoalIdx) (Primrec.const 1)
  have h12 := (Primrec.eq (α := List ℕ)).decide.comp (primrec_nthList' hfCodes hgoalIdx) htarget
  have h13 : Primrec (fun (p : List ℕ × Witness) =>
      p.2.2.2.2.2.2.2.2.2.2.2.1.any (fun l =>
        decide (l = p.2.2.2.2.2.2.2.2.2.2.2.2) ||
        memRow p.2.2.2.2.2.2.2.2.1.2 [p.2.2.2.2.2.2.2.2.2.2.2.2, l])) :=
    Primrec.list_any hproofLines
      (primrec_or
        (primrec_eqBool Primrec.snd (hgoalIdx.comp Primrec.fst))
        (primrec_memRow.comp (hfEqR.comp Primrec.fst)
          (Primrec.list_cons.comp (hgoalIdx.comp Primrec.fst)
            (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))))
  exact (primrec_and
    (primrec_and
      (primrec_and
        (primrec_and
          (primrec_and
            (primrec_and
              (primrec_and
                (primrec_and
                  (primrec_and
                    (primrec_and
                      (primrec_and
                        (primrec_and
                          (primrec_and (primrec_and h1 h2) h3) h4) h5) h6) h7) h7a) h7b) h8) h9) h10) h11) h12) h13).of_eq
    fun ⟨target, w⟩ => by
      simp [checkAllW, checkAll]

end H1Comp


-- ===== H1_valid.lean =====
/-!
A single-pass `List.foldl` validator for `OMA.S_mo_483443.sentenceCode`.
Each stack entry encodes `(isForm : Bool, depth : ℕ)` as `2 * depth + isForm`:
- `2 * d`     = expect a term at binder depth `d`
- `2 * d + 1` = expect a formula at binder depth `d`
State: `ok × (phase × (k × stack))` packed as `Bool × ℕ × ℕ × List ℕ`:
- `phase = 0`: idle (reading next tag based on top of `stack`)
- `phase = 1`: reading variable index `x` for term `0, x` (top of stack is `2*d`)
- `phase = 2`: reading arity `k` for function `1, k, fid` (top of stack is `2*d`)
- `phase = 3`: reading `fid` for function `1, k, fid` (top of stack is `2*d`)
- `phase = 4`: reading arity `k` for relation `2, k, rid` (top of stack is `2*d+1`)
- `phase = 5`: reading `rid` for relation `2, k, rid` (top of stack is `2*d+1`)
-/

namespace H1Valid

abbrev VState := Bool × ℕ × ℕ × List ℕ

def hasArityId (tbl : List (List ℕ)) (k id : ℕ) : Bool :=
  tbl.any (fun r => decide (r.length = 3) && decide (r.getD 0 0 = k) && decide (r.getD 1 0 = id))

def stepV (funTbl relTbl : List (List ℕ)) (st : VState) (tok : ℕ) : VState :=
  let ok := st.1
  let phase := st.2.1
  let k := st.2.2.1
  let stk := st.2.2.2
  if !ok then (false, 0, 0, [])
  else
    match stk with
    | [] => (false, 0, 0, [])
    | top :: rest =>
        let d := top / 2
        let isF := top % 2
        if phase == 0 then
          if isF == 0 then
            -- expecting a term at depth d
            if tok == 0 then (true, 1, 0, stk)
            else if tok == 1 then (true, 2, 0, stk)
            else (false, 0, 0, [])
          else
            -- expecting a formula at depth d
            if tok == 0 then (true, 0, 0, rest)
            else if tok == 1 then (true, 0, 0, (2 * d) :: (2 * d) :: rest)
            else if tok == 2 then (true, 4, 0, stk)
            else if tok == 3 then (true, 0, 0, (2 * d + 1) :: (2 * d + 1) :: rest)
            else if tok == 4 then (true, 0, 0, (2 * (d + 1) + 1) :: rest)
            else (false, 0, 0, [])
        else if phase == 1 then
          -- reading var index x
          if tok < d then (true, 0, 0, rest) else (false, 0, 0, [])
        else if phase == 2 then
          -- reading function arity k
          (true, 3, tok, stk)
        else if phase == 3 then
          -- reading function id fid
          if hasArityId funTbl k tok then (true, 0, 0, List.replicate k (2 * d) ++ rest)
          else (false, 0, 0, [])
        else if phase == 4 then
          -- reading relation arity k
          (true, 5, tok, stk)
        else if phase == 5 then
          -- reading relation id rid
          if hasArityId relTbl k tok then (true, 0, 0, List.replicate k (2 * d) ++ rest)
          else (false, 0, 0, [])
        else (false, 0, 0, [])

def runV (funTbl relTbl : List (List ℕ)) (stk : List ℕ) (code : List ℕ) : VState :=
  code.foldl (stepV funTbl relTbl) (true, 0, 0, stk)

def isValidSentCode (funTbl relTbl : List (List ℕ)) (code : List ℕ) : Bool :=
  let st := runV funTbl relTbl [1] code
  st.1 && (st.2.1 == 0) && st.2.2.2.isEmpty

lemma runV_false (funTbl relTbl : List (List ℕ)) (code : List ℕ) :
    (code.foldl (stepV funTbl relTbl) (false, 0, 0, [])).1 = false := by
  induction code with
  | nil => rfl
  | cons a as ih =>
      simp only [List.foldl_cons, stepV, Bool.not_false, ite_true]
      exact ih

lemma runV_append (funTbl relTbl : List (List ℕ)) (stk : List ℕ) (c₁ c₂ : List ℕ) :
    runV funTbl relTbl stk (c₁ ++ c₂) =
      c₂.foldl (stepV funTbl relTbl) (runV funTbl relTbl stk c₁) := by
  simp [runV, List.foldl_append]

end H1Valid

namespace H1Valid

lemma primrec_list_replicate_nat : Primrec₂ (fun (n x : ℕ) => List.replicate n x) := by
  have hrep : ∀ (n x : ℕ), List.replicate n x = (List.range n).foldl (fun acc _ => x :: acc) [] := by
    intro n x
    induction n with
    | zero => simp
    | succ n ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih,
            List.replicate_succ]
  have hstep : Primrec₂ (fun (a : ℕ × ℕ) (s : List ℕ × ℕ) => a.2 :: s.1) :=
    Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
  exact (Primrec.list_foldl (Primrec.list_range.comp Primrec.fst) (Primrec.const []) hstep).of_eq
    fun ⟨n, x⟩ => (hrep n x).symm

lemma primrec_getD_zero (k : ℕ) : Primrec (fun (r : List ℕ) => r.getD k 0) :=
  (Primrec.option_casesOn (Primrec.list_getElem?.comp Primrec.id (Primrec.const k))
    (Primrec.const 0)
    (Primrec₂.right : Primrec₂ fun (_ : List ℕ) (n : ℕ) => n)).of_eq fun r => by
      simp only [List.getD_eq_getElem?_getD, id_eq]
      cases r[k]? <;> rfl

lemma primrec_hasArityId (tbl : List (List ℕ)) :
    Primrec₂ (fun (k id : ℕ) => hasArityId tbl k id) := by
  unfold hasArityId
  have hpred : Primrec₂ (fun (a : ℕ × ℕ) (r : List ℕ) =>
      decide (r.length = 3) && decide (r.getD 0 0 = a.1) && decide (r.getD 1 0 = a.2)) := by
    have h1 : Primrec (fun (p : (ℕ × ℕ) × List ℕ) => decide (p.2.length = 3)) :=
      (Primrec.eq (α := ℕ)).decide.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 3)
    have h2 : Primrec (fun (p : (ℕ × ℕ) × List ℕ) => decide (p.2.getD 0 0 = p.1.1)) :=
      (Primrec.eq (α := ℕ)).decide.comp ((primrec_getD_zero 0).comp Primrec.snd) (Primrec.fst.comp Primrec.fst)
    have h3 : Primrec (fun (p : (ℕ × ℕ) × List ℕ) => decide (p.2.getD 1 0 = p.1.2)) :=
      (Primrec.eq (α := ℕ)).decide.comp ((primrec_getD_zero 1).comp Primrec.snd) (Primrec.snd.comp Primrec.fst)
    exact (Primrec.cond (Primrec.cond h1 h2 (Primrec.const false)) h3 (Primrec.const false)).of_eq
      fun p => by
        dsimp only
        cases decide (p.2.length = 3) <;> cases decide (p.2.getD 0 0 = p.1.1) <;>
        cases decide (p.2.getD 1 0 = p.1.2) <;> rfl
  exact Primrec.list_any (Primrec.const tbl) hpred

lemma primrec_stepV (funTbl relTbl : List (List ℕ)) :
    Primrec₂ (stepV funTbl relTbl) := by
  let Q := VState × ℕ
  have hok : Primrec (fun (q : Q) => q.1.1) := Primrec.fst.comp Primrec.fst
  have hph : Primrec (fun (q : Q) => q.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hk : Primrec (fun (q : Q) => q.1.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hstk : Primrec (fun (q : Q) => q.1.2.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have htok : Primrec (fun (q : Q) => q.2) := Primrec.snd
  have hfail : Primrec (fun (_ : Q) => ((false, 0, 0, []) : VState)) := Primrec.const (false, 0, 0, [])
  have hhead : Primrec (fun (q : Q) => q.1.2.2.2.head?) := Primrec.list_head?.comp hstk
  have hrest : Primrec (fun (q : Q) => q.1.2.2.2.tail) := Primrec.list_tail.comp hstk
  have htop : Primrec (fun (q : Q) => q.1.2.2.2.head?.getD 0) :=
    (Primrec.option_casesOn hhead (Primrec.const 0)
      (Primrec₂.right : Primrec₂ fun (_ : Q) (n : ℕ) => n)).of_eq fun q => by
        cases q.1.2.2.2.head? <;> rfl
  have hd : Primrec (fun (q : Q) => q.1.2.2.2.head?.getD 0 / 2) :=
    Primrec.nat_div.comp htop (Primrec.const 2)
  have h2d : Primrec (fun (q : Q) => 2 * (q.1.2.2.2.head?.getD 0 / 2)) :=
    Primrec.nat_mul.comp (Primrec.const 2) hd
  have h2d1 : Primrec (fun (q : Q) => 2 * (q.1.2.2.2.head?.getD 0 / 2) + 1) :=
    Primrec.succ.comp h2d
  have h2ds1 : Primrec (fun (q : Q) => 2 * (q.1.2.2.2.head?.getD 0 / 2 + 1) + 1) :=
    Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp hd))
  have hisF : Primrec (fun (q : Q) => q.1.2.2.2.head?.getD 0 % 2) :=
    Primrec.nat_mod.comp htop (Primrec.const 2)
  have mkSt {p : Q → ℕ} {kv : Q → ℕ} {s : Q → List ℕ}
      (hp : Primrec p) (hkv : Primrec kv) (hs : Primrec s) :
      Primrec (fun (q : Q) => ((true, p q, kv q, s q) : VState)) :=
    Primrec.pair (Primrec.const true) (Primrec.pair hp (Primrec.pair hkv hs))
  have hcond {c : Q → Bool} {t f : Q → VState} (hc : Primrec c) (ht : Primrec t) (hf : Primrec f) :
      Primrec (fun (q : Q) => if c q then t q else f q) :=
    (Primrec.cond hc ht hf).of_eq fun q => by cases c q <;> rfl
  have hterm := hcond ((Primrec.eq (α := ℕ)).decide.comp htok (Primrec.const 0))
    (mkSt (Primrec.const 1) (Primrec.const 0) hstk)
    (hcond ((Primrec.eq (α := ℕ)).decide.comp htok (Primrec.const 1))
      (mkSt (Primrec.const 2) (Primrec.const 0) hstk) hfail)
  have hform := hcond ((Primrec.eq (α := ℕ)).decide.comp htok (Primrec.const 0))
    (mkSt (Primrec.const 0) (Primrec.const 0) hrest)
    (hcond ((Primrec.eq (α := ℕ)).decide.comp htok (Primrec.const 1))
      (mkSt (Primrec.const 0) (Primrec.const 0)
        (Primrec.list_cons.comp h2d (Primrec.list_cons.comp h2d hrest)))
      (hcond ((Primrec.eq (α := ℕ)).decide.comp htok (Primrec.const 2))
        (mkSt (Primrec.const 4) (Primrec.const 0) hstk)
        (hcond ((Primrec.eq (α := ℕ)).decide.comp htok (Primrec.const 3))
          (mkSt (Primrec.const 0) (Primrec.const 0)
            (Primrec.list_cons.comp h2d1 (Primrec.list_cons.comp h2d1 hrest)))
          (hcond ((Primrec.eq (α := ℕ)).decide.comp htok (Primrec.const 4))
            (mkSt (Primrec.const 0) (Primrec.const 0)
              (Primrec.list_cons.comp h2ds1 hrest)) hfail))))
  have hph0 := hcond ((Primrec.eq (α := ℕ)).decide.comp hisF (Primrec.const 0)) hterm hform
  have hph1 := hcond (Primrec.nat_lt.decide.comp htok hd)
    (mkSt (Primrec.const 0) (Primrec.const 0) hrest) hfail
  have hph2 := mkSt (Primrec.const 3) htok hstk
  have hph3 := hcond ((primrec_hasArityId funTbl).comp hk htok)
    (mkSt (Primrec.const 0) (Primrec.const 0)
      (Primrec.list_append.comp (primrec_list_replicate_nat.comp hk h2d) hrest)) hfail
  have hph4 := mkSt (Primrec.const 5) htok hstk
  have hph5 := hcond ((primrec_hasArityId relTbl).comp hk htok)
    (mkSt (Primrec.const 0) (Primrec.const 0)
      (Primrec.list_append.comp (primrec_list_replicate_nat.comp hk h2d) hrest)) hfail
  have hnonempty :=
    hcond ((Primrec.eq (α := ℕ)).decide.comp hph (Primrec.const 0)) hph0
      (hcond ((Primrec.eq (α := ℕ)).decide.comp hph (Primrec.const 1)) hph1
        (hcond ((Primrec.eq (α := ℕ)).decide.comp hph (Primrec.const 2)) hph2
          (hcond ((Primrec.eq (α := ℕ)).decide.comp hph (Primrec.const 3)) hph3
            (hcond ((Primrec.eq (α := ℕ)).decide.comp hph (Primrec.const 4)) hph4
              (hcond ((Primrec.eq (α := ℕ)).decide.comp hph (Primrec.const 5)) hph5 hfail)))))
  have htotal := hcond hok
    (hcond (Primrec.option_isSome.comp hhead) hnonempty hfail) hfail
  exact htotal.of_eq fun ⟨⟨ok, ph, k, stk⟩, tok⟩ => by
    cases ok
    · simp [stepV]
    · cases stk with
      | nil => simp [stepV]
      | cons top rest =>
          unfold stepV
          dsimp only
          have eq_dec : ∀ a b : ℕ, (a == b) = decide (a = b) := fun a b => by
            by_cases h : a = b <;> simp [h]
          simp only [List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some,
            Bool.not_true, Bool.false_eq_true, ite_false, ite_true, eq_dec]
          by_cases e0 : ph = 0
          · simp only [e0, decide_true, ite_true]; congr
          · simp only [e0, decide_false, Bool.false_eq_true, ite_false]
            by_cases e1 : ph = 1
            · simp only [e1, decide_true, ite_true]
              by_cases hlt : tok < top / 2 <;> simp [hlt]
            · simp only [e1, decide_false, Bool.false_eq_true, ite_false]

lemma primrec_isValidSentCode (funTbl relTbl : List (List ℕ)) :
    Primrec (isValidSentCode funTbl relTbl) := by
  have hstep : Primrec₂ (fun (_ : List ℕ) (s : VState × ℕ) => stepV funTbl relTbl s.1 s.2) :=
    (primrec_stepV funTbl relTbl).comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  have hrun : Primrec (fun code : List ℕ => runV funTbl relTbl [1] code) :=
    Primrec.list_foldl Primrec.id (Primrec.const (true, 0, 0, [1])) hstep
  have h1 : Primrec (fun code : List ℕ => (runV funTbl relTbl [1] code).1) := Primrec.fst.comp hrun
  have h2 : Primrec (fun code : List ℕ => decide ((runV funTbl relTbl [1] code).2.1 = 0)) :=
    (Primrec.eq (α := ℕ)).decide.comp (Primrec.fst.comp (Primrec.snd.comp hrun)) (Primrec.const 0)
  have h3 : Primrec (fun code : List ℕ => (runV funTbl relTbl [1] code).2.2.2.isEmpty) :=
    ((Primrec.eq (α := List ℕ)).decide.comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hrun))) (Primrec.const [])).of_eq
      fun code => by cases (runV funTbl relTbl [1] code).2.2.2 <;> simp
  exact (Primrec.cond (Primrec.cond h1 h2 (Primrec.const false)) h3 (Primrec.const false)).of_eq
    fun code => by
      simp only [isValidSentCode]
      by_cases e : (runV funTbl relTbl [1] code).2.1 = 0 <;>
      cases (runV funTbl relTbl [1] code).1 <;>
      cases (runV funTbl relTbl [1] code).2.2.2.isEmpty <;>
      simp [e]

end H1Valid


-- ===== H1_bridge.lean =====
-- ===== H1Bridge: Validator + Soundness + Completeness + OMA.solution =====
namespace H1Bridge

open FirstOrder FirstOrder.Language OMA.S_mo_483443 H1Proof H1Comp H1Valid

-- ---------------------------------------------------------------------------
-- 1. Symbol table helpers
-- ---------------------------------------------------------------------------

def mkSymTbl {S : ℕ → Type} (l : List (Σ k, S k)) (symId : (k : ℕ) → S k → ℕ)
    (idxOf : (Σ k, S k) → ℕ) : List (List ℕ) :=
  l.map fun s => [s.1, symId s.1 s.2, idxOf s]

lemma hasArityId_mkSymTbl_complete {S : ℕ → Type}
    (l : List (Σ k, S k)) (symId : (k : ℕ) → S k → ℕ) (idxOf : (Σ k, S k) → ℕ)
    (hl : ∀ s, s ∈ l) (k : ℕ) (s : S k) :
    hasArityId (mkSymTbl l symId idxOf) k (symId k s) = true := by
  unfold hasArityId mkSymTbl
  rw [List.any_eq_true]
  refine ⟨[k, symId k s, idxOf ⟨k, s⟩], ?_, by simp⟩
  exact List.mem_map.mpr ⟨⟨k, s⟩, hl ⟨k, s⟩, rfl⟩

lemma hasArityId_mkSymTbl_sound {S : ℕ → Type}
    (l : List (Σ k, S k)) (symId : (k : ℕ) → S k → ℕ) (idxOf : (Σ k, S k) → ℕ)
    (k id : ℕ) (h : hasArityId (mkSymTbl l symId idxOf) k id = true) :
    ∃ s : S k, symId k s = id := by
  unfold hasArityId mkSymTbl at h
  rw [List.any_eq_true] at h
  obtain ⟨row, hmem, hcond⟩ := h
  obtain ⟨⟨k', s'⟩, _, rfl⟩ := List.mem_map.mp hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.getD_cons_zero, List.getD_cons_succ] at hcond
  rcases hcond with ⟨⟨_, hk⟩, hid⟩
  subst hk
  exact ⟨s', hid⟩

-- ---------------------------------------------------------------------------
-- 2. Validator completeness & soundness (directly on H1Valid)
-- ---------------------------------------------------------------------------

private lemma half_two_mul_add_one (d : ℕ) : (2 * d + 1) / 2 = d := by omega

private lemma foldl_stepV_nil_stk (funTbl relTbl : List (List ℕ)) (ph k : ℕ) (a : ℕ) (as : List ℕ) :
    ((a :: as).foldl (stepV funTbl relTbl) (true, ph, k, [])).1 = false := by
  simp only [List.foldl_cons, stepV, Bool.not_true, Bool.false_eq_true, ite_false]
  exact runV_false funTbl relTbl as

private lemma foldl_stepV_append (funTbl relTbl : List (List ℕ)) (st : VState) (c₁ c₂ : List ℕ) :
    (c₁ ++ c₂).foldl (stepV funTbl relTbl) st =
      c₂.foldl (stepV funTbl relTbl) (c₁.foldl (stepV funTbl relTbl) st) := by
  simp [List.foldl_append]

private lemma runV_termCode {L : FirstOrder.Language.{0, 0}}
    (funTbl relTbl : List (List ℕ))
    (fId : (k : ℕ) → L.Functions k → ℕ)
    (hf : ∀ k (f : L.Functions k), hasArityId funTbl k (fId k f) = true)
    {d : ℕ} (t : L.Term (Empty ⊕ Fin d)) (rest : List ℕ) :
    (termCode fId (Sum.elim Empty.elim Fin.val) t).foldl (stepV funTbl relTbl) (true, 0, 0, (2 * d) :: rest) =
      (true, 0, 0, rest) := by
  induction t generalizing rest with
  | var x =>
      cases x with
      | inl e => exact Empty.elim e
      | inr i => simp [termCode, stepV, i.isLt]
  | func f args ih =>
      rename_i k
      have hpre :
          ([1, k, fId k f] : List ℕ).foldl (stepV funTbl relTbl) (true, 0, 0, (2 * d) :: rest) =
            (true, 0, 0, List.replicate k (2 * d) ++ rest) := by
        simp [stepV, hf k f]
      show ([1, k, fId k f] ++ (List.ofFn fun i => termCode fId (Sum.elim Empty.elim Fin.val) (args i)).flatten).foldl
          (stepV funTbl relTbl) (true, 0, 0, (2 * d) :: rest) = (true, 0, 0, rest)
      rw [foldl_stepV_append, hpre]
      have hlist : ∀ (m : ℕ) (ts : Fin m → L.Term (Empty ⊕ Fin d)) (r : List ℕ),
          (∀ i, ∀ r', (termCode fId (Sum.elim Empty.elim Fin.val) (ts i)).foldl
              (stepV funTbl relTbl) (true, 0, 0, (2 * d) :: r') = (true, 0, 0, r')) →
          (List.ofFn fun i => termCode fId (Sum.elim Empty.elim Fin.val) (ts i)).flatten.foldl
              (stepV funTbl relTbl) (true, 0, 0, List.replicate m (2 * d) ++ r) = (true, 0, 0, r) := by
        intro m
        induction m with
        | zero => intro ts r _; simp
        | succ m ihm =>
            intro ts r hts
            rw [List.ofFn_succ, List.flatten_cons, foldl_stepV_append, List.replicate_succ, List.cons_append]
            rw [hts 0]
            exact ihm (fun i => ts i.succ) r (fun i => hts i.succ)
      exact hlist k args rest ih

private lemma runV_sentenceCode {L : FirstOrder.Language.{0, 0}}
    (funTbl relTbl : List (List ℕ))
    (fId : (k : ℕ) → L.Functions k → ℕ)
    (rId : (k : ℕ) → L.Relations k → ℕ)
    (hf : ∀ k (f : L.Functions k), hasArityId funTbl k (fId k f) = true)
    (hr : ∀ k (r : L.Relations k), hasArityId relTbl k (rId k r) = true)
    {d : ℕ} (φ : L.BoundedFormula Empty d) (rest : List ℕ) :
    (sentenceCode fId rId φ).foldl (stepV funTbl relTbl) (true, 0, 0, (2 * d + 1) :: rest) =
      (true, 0, 0, rest) := by
  induction φ generalizing rest with
  | falsum => simp [sentenceCode, stepV]
  | equal lhs rhs =>
      rename_i d'
      simp only [sentenceCode, List.cons_append, List.nil_append]
      rw [List.foldl_cons]
      have h0 : stepV funTbl relTbl (true, 0, 0, (2 * d' + 1) :: rest) 1 =
          (true, 0, 0, (2 * d') :: (2 * d') :: rest) := by
        simp [stepV, half_two_mul_add_one]
      rw [h0, foldl_stepV_append, runV_termCode funTbl relTbl fId hf lhs,
          runV_termCode funTbl relTbl fId hf rhs]
  | rel r args =>
      rename_i d' k
      have hpre :
          ([2, k, rId k r] : List ℕ).foldl (stepV funTbl relTbl) (true, 0, 0, (2 * d' + 1) :: rest) =
            (true, 0, 0, List.replicate k (2 * d') ++ rest) := by
        simp [stepV, hr k r, half_two_mul_add_one]
      show ([2, k, rId k r] ++ (List.ofFn fun i => termCode fId (Sum.elim Empty.elim Fin.val) (args i)).flatten).foldl
          (stepV funTbl relTbl) (true, 0, 0, (2 * d' + 1) :: rest) = (true, 0, 0, rest)
      rw [foldl_stepV_append, hpre]
      have hlist : ∀ (m : ℕ) (ts : Fin m → L.Term (Empty ⊕ Fin d')) (r' : List ℕ),
          (List.ofFn fun i => termCode fId (Sum.elim Empty.elim Fin.val) (ts i)).flatten.foldl
              (stepV funTbl relTbl) (true, 0, 0, List.replicate m (2 * d') ++ r') = (true, 0, 0, r') := by
        intro m
        induction m with
        | zero => intro ts r'; simp
        | succ m ihm =>
            intro ts r'
            rw [List.ofFn_succ, List.flatten_cons, foldl_stepV_append, List.replicate_succ, List.cons_append]
            rw [runV_termCode funTbl relTbl fId hf (ts 0)]
            exact ihm (fun i => ts i.succ) r'
      exact hlist k args rest
  | imp φ ψ ihφ ihψ =>
      rename_i d'
      simp only [sentenceCode, List.cons_append, List.nil_append]
      rw [List.foldl_cons]
      have h0 : stepV funTbl relTbl (true, 0, 0, (2 * d' + 1) :: rest) 3 =
          (true, 0, 0, (2 * d' + 1) :: (2 * d' + 1) :: rest) := by
        simp [stepV, half_two_mul_add_one]
      rw [h0, foldl_stepV_append, ihφ, ihψ]
  | all φ ih =>
      rename_i d'
      simp only [sentenceCode]
      rw [List.foldl_cons]
      have h0 : stepV funTbl relTbl (true, 0, 0, (2 * d' + 1) :: rest) 4 =
          (true, 0, 0, (2 * (d' + 1) + 1) :: rest) := by
        simp [stepV, half_two_mul_add_one]
      rw [h0, ih]

theorem isValidSentCode_complete {L : FirstOrder.Language.{0, 0}}
    (funTbl relTbl : List (List ℕ))
    (fId : (k : ℕ) → L.Functions k → ℕ)
    (rId : (k : ℕ) → L.Relations k → ℕ)
    (hf : ∀ k (f : L.Functions k), hasArityId funTbl k (fId k f) = true)
    (hr : ∀ k (r : L.Relations k), hasArityId relTbl k (rId k r) = true)
    (φ : L.Sentence) :
    isValidSentCode funTbl relTbl (sentenceCode fId rId φ) = true := by
  have h := runV_sentenceCode funTbl relTbl fId rId hf hr φ []
  simp only [isValidSentCode, runV]
  rw [h]
  rfl

private def runV_sound_prop {L : FirstOrder.Language.{0, 0}}
    (funTbl relTbl : List (List ℕ))
    (fId : (k : ℕ) → L.Functions k → ℕ)
    (rId : (k : ℕ) → L.Relations k → ℕ)
    (n : ℕ) : Prop :=
  ∀ (code : List ℕ), code.length ≤ n →
    (∀ (d : ℕ) (rest : List ℕ),
      (code.foldl (stepV funTbl relTbl) (true, 0, 0, (2 * d) :: rest)).1 = true ∧
      (code.foldl (stepV funTbl relTbl) (true, 0, 0, (2 * d) :: rest)).2.1 = 0 ∧
      (code.foldl (stepV funTbl relTbl) (true, 0, 0, (2 * d) :: rest)).2.2.2 = [] →
      ∃ (t : L.Term (Empty ⊕ Fin d)) (suf : List ℕ),
        code = termCode fId (Sum.elim Empty.elim Fin.val) t ++ suf ∧
        suf.length < code.length ∧
        suf.foldl (stepV funTbl relTbl) (true, 0, 0, rest) =
          code.foldl (stepV funTbl relTbl) (true, 0, 0, (2 * d) :: rest)) ∧
    (∀ (d : ℕ) (rest : List ℕ),
      (code.foldl (stepV funTbl relTbl) (true, 0, 0, (2 * d + 1) :: rest)).1 = true ∧
      (code.foldl (stepV funTbl relTbl) (true, 0, 0, (2 * d + 1) :: rest)).2.1 = 0 ∧
      (code.foldl (stepV funTbl relTbl) (true, 0, 0, (2 * d + 1) :: rest)).2.2.2 = [] →
      ∃ (φ : L.BoundedFormula Empty d) (suf : List ℕ),
        code = sentenceCode fId rId φ ++ suf ∧
        suf.length < code.length ∧
        suf.foldl (stepV funTbl relTbl) (true, 0, 0, rest) =
          code.foldl (stepV funTbl relTbl) (true, 0, 0, (2 * d + 1) :: rest))

private lemma runV_terms_sound {L : FirstOrder.Language.{0, 0}}
    (funTbl relTbl : List (List ℕ))
    (fId : (k : ℕ) → L.Functions k → ℕ)
    (rId : (k : ℕ) → L.Relations k → ℕ)
    (n : ℕ) (ih : ∀ m < n, runV_sound_prop funTbl relTbl fId rId m)
    (k d : ℕ) (rest : List ℕ) (code : List ℕ) (hlen : code.length < n)
    (hok : (code.foldl (stepV funTbl relTbl) (true, 0, 0, List.replicate k (2 * d) ++ rest)).1 = true ∧
           (code.foldl (stepV funTbl relTbl) (true, 0, 0, List.replicate k (2 * d) ++ rest)).2.1 = 0 ∧
           (code.foldl (stepV funTbl relTbl) (true, 0, 0, List.replicate k (2 * d) ++ rest)).2.2.2 = []) :
    ∃ (args : Fin k → L.Term (Empty ⊕ Fin d)) (suf : List ℕ),
      code = (List.ofFn fun i => termCode fId (Sum.elim Empty.elim Fin.val) (args i)).flatten ++ suf ∧
      suf.length ≤ code.length ∧
      suf.foldl (stepV funTbl relTbl) (true, 0, 0, rest) =
        code.foldl (stepV funTbl relTbl) (true, 0, 0, List.replicate k (2 * d) ++ rest) := by
  induction k generalizing code with
  | zero => exact ⟨Fin.elim0, code, by simp, le_rfl, by simp⟩
  | succ k ihk =>
      rw [List.replicate_succ, List.cons_append] at hok ⊢
      obtain ⟨t, suf₁, hcode₁, hlt₁, hst₁⟩ :=
        (ih code.length hlen code le_rfl).1 d (List.replicate k (2 * d) ++ rest) hok
      have hok₁ : (suf₁.foldl (stepV funTbl relTbl) (true, 0, 0, List.replicate k (2 * d) ++ rest)).1 = true ∧
                  (suf₁.foldl (stepV funTbl relTbl) (true, 0, 0, List.replicate k (2 * d) ++ rest)).2.1 = 0 ∧
                  (suf₁.foldl (stepV funTbl relTbl) (true, 0, 0, List.replicate k (2 * d) ++ rest)).2.2.2 = [] := by
        rw [hst₁]; exact hok
      obtain ⟨ts, suf₂, hsuf₁, hle₂, hst₂⟩ := ihk suf₁ (lt_trans hlt₁ hlen) hok₁
      refine ⟨Fin.cons t ts, suf₂, ?_, le_trans hle₂ (le_of_lt hlt₁), by rw [hst₂, hst₁]⟩
      rw [hcode₁, hsuf₁, List.ofFn_succ, List.flatten_cons, List.append_assoc]; simp

private lemma runV_sound_all {L : FirstOrder.Language.{0, 0}}
    (funTbl relTbl : List (List ℕ))
    (fId : (k : ℕ) → L.Functions k → ℕ)
    (rId : (k : ℕ) → L.Relations k → ℕ)
    (hf : ∀ k id, hasArityId funTbl k id = true → ∃ f : L.Functions k, fId k f = id)
    (hr : ∀ k id, hasArityId relTbl k id = true → ∃ r : L.Relations k, rId k r = id) :
    ∀ n, runV_sound_prop funTbl relTbl fId rId n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro code hlen
    constructor
    · intro d rest hok
      cases code with
      | nil => exact absurd hok.2.2 (by simp)
      | cons tok cs =>
          simp only [List.foldl_cons] at hok ⊢
          have hstep_tok : tok = 0 ∨ tok = 1 := by
            by_cases h0 : tok = 0
            · exact Or.inl h0
            · by_cases h1 : tok = 1
              · exact Or.inr h1
              · have : stepV funTbl relTbl (true, 0, 0, (2 * d) :: rest) tok = (false, 0, 0, []) := by
                  simp [stepV, h0, h1]
                rw [this, runV_false] at hok
                cases hok.1
          rcases hstep_tok with rfl | rfl
          · have h0 : stepV funTbl relTbl (true, 0, 0, (2 * d) :: rest) 0 = (true, 1, 0, (2 * d) :: rest) := by
              simp [stepV]
            rw [h0] at hok ⊢
            cases cs with
            | nil => simp [List.foldl_nil] at hok
            | cons x suf =>
                simp only [List.foldl_cons] at hok ⊢
                by_cases hxd : x < d
                · have h1 : stepV funTbl relTbl (true, 1, 0, (2 * d) :: rest) x = (true, 0, 0, rest) := by
                    simp [stepV, hxd]
                  rw [h1] at hok ⊢
                  exact ⟨.var (Sum.inr ⟨x, hxd⟩), suf, by simp [termCode], by simp, rfl⟩
                · have h1 : stepV funTbl relTbl (true, 1, 0, (2 * d) :: rest) x = (false, 0, 0, []) := by
                    simp [stepV, hxd]
                  rw [h1, runV_false] at hok
                  cases hok.1
          · have h0 : stepV funTbl relTbl (true, 0, 0, (2 * d) :: rest) 1 = (true, 2, 0, (2 * d) :: rest) := by
              simp [stepV]
            rw [h0] at hok ⊢
            cases cs with
            | nil => simp [List.foldl_nil] at hok
            | cons k cs1 =>
                simp only [List.foldl_cons] at hok ⊢
                have h1 : stepV funTbl relTbl (true, 2, 0, (2 * d) :: rest) k = (true, 3, k, (2 * d) :: rest) := by
                  simp [stepV]
                rw [h1] at hok ⊢
                cases cs1 with
                | nil => simp [List.foldl_nil] at hok
                | cons fid cs2 =>
                    simp only [List.foldl_cons] at hok ⊢
                    by_cases hfid : hasArityId funTbl k fid = true
                    · have h2 : stepV funTbl relTbl (true, 3, k, (2 * d) :: rest) fid =
                          (true, 0, 0, List.replicate k (2 * d) ++ rest) := by
                        simp [stepV, hfid]
                      rw [h2] at hok ⊢
                      obtain ⟨f, rfl⟩ := hf k fid hfid
                      have hlt2 : cs2.length < n := by simp at hlen; omega
                      obtain ⟨args, suf, hcs2, hle, hst⟩ :=
                        runV_terms_sound funTbl relTbl fId rId n ih k d rest cs2 hlt2 hok
                      refine ⟨.func f args, suf, ?_, by simp; omega, hst⟩
                      rw [hcs2]; simp [termCode]
                    · have h2 : stepV funTbl relTbl (true, 3, k, (2 * d) :: rest) fid = (false, 0, 0, []) := by
                        simp [stepV, hfid]
                      rw [h2, runV_false] at hok
                      cases hok.1
    · intro d rest hok
      cases code with
      | nil => exact absurd hok.2.2 (by simp)
      | cons tok cs =>
          simp only [List.foldl_cons] at hok ⊢
          by_cases h0 : tok = 0
          · subst h0
            have hs : stepV funTbl relTbl (true, 0, 0, (2 * d + 1) :: rest) 0 = (true, 0, 0, rest) := by
              simp [stepV]
            rw [hs] at hok ⊢
            exact ⟨.falsum, cs, by simp [sentenceCode], by simp, rfl⟩
          · by_cases h1 : tok = 1
            · subst h1
              have hs : stepV funTbl relTbl (true, 0, 0, (2 * d + 1) :: rest) 1 =
                  (true, 0, 0, (2 * d) :: (2 * d) :: rest) := by
                simp [stepV, half_two_mul_add_one]
              rw [hs] at hok ⊢
              have hlt1 : cs.length < n := by simp at hlen; omega
              obtain ⟨t₁, suf₁, hcs, hlt₁, hst₁⟩ := (ih cs.length hlt1 cs le_rfl).1 d ((2 * d) :: rest) hok
              have hok₁ : (suf₁.foldl (stepV funTbl relTbl) (true, 0, 0, (2 * d) :: rest)).1 = true ∧
                          (suf₁.foldl (stepV funTbl relTbl) (true, 0, 0, (2 * d) :: rest)).2.1 = 0 ∧
                          (suf₁.foldl (stepV funTbl relTbl) (true, 0, 0, (2 * d) :: rest)).2.2.2 = [] := by
                rw [hst₁]; exact hok
              obtain ⟨t₂, suf₂, hsuf₁, hlt₂, hst₂⟩ := (ih suf₁.length (lt_trans hlt₁ hlt1) suf₁ le_rfl).1 d rest hok₁
              refine ⟨.equal t₁ t₂, suf₂, ?_, by simp; omega, by rw [hst₂, hst₁]⟩
              rw [hcs, hsuf₁]; simp [sentenceCode, List.append_assoc]
            · by_cases h2 : tok = 2
              · subst h2
                have hs : stepV funTbl relTbl (true, 0, 0, (2 * d + 1) :: rest) 2 =
                    (true, 4, 0, (2 * d + 1) :: rest) := by
                  simp [stepV]
                rw [hs] at hok ⊢
                cases cs with
                | nil => simp [List.foldl_nil] at hok
                | cons k cs1 =>
                    simp only [List.foldl_cons] at hok ⊢
                    have hs1 : stepV funTbl relTbl (true, 4, 0, (2 * d + 1) :: rest) k =
                        (true, 5, k, (2 * d + 1) :: rest) := by
                      simp [stepV]
                    rw [hs1] at hok ⊢
                    cases cs1 with
                    | nil => simp [List.foldl_nil] at hok
                    | cons rid cs2 =>
                        simp only [List.foldl_cons] at hok ⊢
                        by_cases hrid : hasArityId relTbl k rid = true
                        · have hs2 : stepV funTbl relTbl (true, 5, k, (2 * d + 1) :: rest) rid =
                              (true, 0, 0, List.replicate k (2 * d) ++ rest) := by
                            simp [stepV, hrid, half_two_mul_add_one]
                          rw [hs2] at hok ⊢
                          obtain ⟨r, rfl⟩ := hr k rid hrid
                          have hlt2 : cs2.length < n := by simp at hlen; omega
                          obtain ⟨args, suf, hcs2, hle, hst⟩ :=
                            runV_terms_sound funTbl relTbl fId rId n ih k d rest cs2 hlt2 hok
                          refine ⟨.rel r args, suf, ?_, by simp; omega, hst⟩
                          rw [hcs2]; simp [sentenceCode]
                        · have hs2 : stepV funTbl relTbl (true, 5, k, (2 * d + 1) :: rest) rid = (false, 0, 0, []) := by
                            simp [stepV, hrid]
                          rw [hs2, runV_false] at hok
                          cases hok.1
              · by_cases h3 : tok = 3
                · subst h3
                  have hs : stepV funTbl relTbl (true, 0, 0, (2 * d + 1) :: rest) 3 =
                      (true, 0, 0, (2 * d + 1) :: (2 * d + 1) :: rest) := by
                    simp [stepV, half_two_mul_add_one]
                  rw [hs] at hok ⊢
                  have hlt1 : cs.length < n := by simp at hlen; omega
                  obtain ⟨φ, suf₁, hcs, hlt₁, hst₁⟩ := (ih cs.length hlt1 cs le_rfl).2 d ((2 * d + 1) :: rest) hok
                  have hok₁ : (suf₁.foldl (stepV funTbl relTbl) (true, 0, 0, (2 * d + 1) :: rest)).1 = true ∧
                              (suf₁.foldl (stepV funTbl relTbl) (true, 0, 0, (2 * d + 1) :: rest)).2.1 = 0 ∧
                              (suf₁.foldl (stepV funTbl relTbl) (true, 0, 0, (2 * d + 1) :: rest)).2.2.2 = [] := by
                    rw [hst₁]; exact hok
                  obtain ⟨ψ, suf₂, hsuf₁, hlt₂, hst₂⟩ := (ih suf₁.length (lt_trans hlt₁ hlt1) suf₁ le_rfl).2 d rest hok₁
                  refine ⟨.imp φ ψ, suf₂, ?_, by simp; omega, by rw [hst₂, hst₁]⟩
                  rw [hcs, hsuf₁]; simp [sentenceCode, List.append_assoc]
                · by_cases h4 : tok = 4
                  · subst h4
                    have hs : stepV funTbl relTbl (true, 0, 0, (2 * d + 1) :: rest) 4 =
                        (true, 0, 0, (2 * (d + 1) + 1) :: rest) := by
                      simp [stepV, half_two_mul_add_one]
                    rw [hs] at hok ⊢
                    have hlt1 : cs.length < n := by simp at hlen; omega
                    obtain ⟨φ, suf, hcs, hlt, hst⟩ := (ih cs.length hlt1 cs le_rfl).2 (d + 1) rest hok
                    refine ⟨.all φ, suf, ?_, by simp; omega, hst⟩
                    rw [hcs]; simp [sentenceCode]
                  · have hs : stepV funTbl relTbl (true, 0, 0, (2 * d + 1) :: rest) tok = (false, 0, 0, []) := by
                      simp [stepV, h0, h1, h2, h3, h4]
                    rw [hs, runV_false] at hok
                    cases hok.1

theorem isValidSentCode_sound {L : FirstOrder.Language.{0, 0}}
    (funTbl relTbl : List (List ℕ))
    (fId : (k : ℕ) → L.Functions k → ℕ)
    (rId : (k : ℕ) → L.Relations k → ℕ)
    (hf : ∀ k id, hasArityId funTbl k id = true → ∃ f : L.Functions k, fId k f = id)
    (hr : ∀ k id, hasArityId relTbl k id = true → ∃ r : L.Relations k, rId k r = id)
    (code : List ℕ) (hval : isValidSentCode funTbl relTbl code = true) :
    ∃ φ : L.Sentence, sentenceCode fId rId φ = code := by
  simp only [isValidSentCode, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, runV] at hval
  have hok : (code.foldl (stepV funTbl relTbl) (true, 0, 0, (2 * 0 + 1) :: [])).1 = true ∧
             (code.foldl (stepV funTbl relTbl) (true, 0, 0, (2 * 0 + 1) :: [])).2.1 = 0 ∧
             (code.foldl (stepV funTbl relTbl) (true, 0, 0, (2 * 0 + 1) :: [])).2.2.2 = [] :=
    ⟨hval.1.1, hval.1.2, hval.2⟩
  obtain ⟨φ, suf, hcode, _, hst⟩ :=
    (runV_sound_all funTbl relTbl fId rId hf hr code.length code le_rfl).2 0 [] hok
  cases suf with
  | nil => exact ⟨φ, by simpa using hcode.symm⟩
  | cons a as =>
      have := congrArg Prod.fst hst
      rw [foldl_stepV_nil_stk] at this
      simp [hok.1] at this

-- ---------------------------------------------------------------------------
-- 3. Soundness of H1Comp.checkAllW
-- ---------------------------------------------------------------------------

def decodeTerm (terms : List (List ℕ)) (i : ℕ) : FTerm :=
  let node := nthList terms i
  if nthNat node 0 = 0 then .var (nthNat node 1)
  else if nthNat node 0 = 1 then
    .func (nthNat node 1)
      ((node.drop 2).map fun a => if a < i then decodeTerm terms a else .var 0)
  else if nthNat node 0 = 5 then .cst (nthNat node 1)
  else .var 0
termination_by i
decreasing_by exact ‹a < i›

def decodeForm (terms forms : List (List ℕ)) (i : ℕ) : FForm :=
  let node := nthList forms i
  if nthNat node 0 = 0 then .falsum
  else if nthNat node 0 = 1 then
    .equal (decodeTerm terms (nthNat node 1)) (decodeTerm terms (nthNat node 2))
  else if nthNat node 0 = 2 then
    .rel (nthNat node 1) ((node.drop 2).map (decodeTerm terms))
  else if nthNat node 0 = 3 then
    .imp (if nthNat node 1 < i then decodeForm terms forms (nthNat node 1) else .falsum)
         (if nthNat node 2 < i then decodeForm terms forms (nthNat node 2) else .falsum)
  else if nthNat node 0 = 4 then
    .all (nthNat node 1)
         (if nthNat node 2 < i then decodeForm terms forms (nthNat node 2) else .falsum)
  else .falsum
termination_by i
decreasing_by all_goals assumption

lemma decodeTerm_var {terms : List (List ℕ)} {i : ℕ}
    (h : nthNat (nthList terms i) 0 = 0) :
    decodeTerm terms i = .var (nthNat (nthList terms i) 1) := by
  rw [decodeTerm]; simp [h]

lemma decodeTerm_cst {terms : List (List ℕ)} {i : ℕ}
    (h : nthNat (nthList terms i) 0 = 5) :
    decodeTerm terms i = .cst (nthNat (nthList terms i) 1) := by
  rw [decodeTerm]; simp [h]

lemma decodeTerm_func {terms : List (List ℕ)} {i : ℕ}
    (h : nthNat (nthList terms i) 0 = 1)
    (hlt : ∀ a ∈ (nthList terms i).drop 2, a < i) :
    decodeTerm terms i =
      .func (nthNat (nthList terms i) 1) (((nthList terms i).drop 2).map (decodeTerm terms)) := by
  rw [decodeTerm]
  simp only [h, show (1 : ℕ) ≠ 0 by omega, ite_false, ite_true]
  congr 1
  apply List.map_congr_left
  intro a ha
  simp [hlt a ha]

lemma decodeForm_falsum {terms forms : List (List ℕ)} {i : ℕ}
    (h : nthNat (nthList forms i) 0 = 0) :
    decodeForm terms forms i = .falsum := by
  rw [decodeForm]; simp [h]

lemma decodeForm_equal {terms forms : List (List ℕ)} {i : ℕ}
    (h : nthNat (nthList forms i) 0 = 1) :
    decodeForm terms forms i =
      .equal (decodeTerm terms (nthNat (nthList forms i) 1))
             (decodeTerm terms (nthNat (nthList forms i) 2)) := by
  rw [decodeForm]; simp [h]

lemma decodeForm_rel {terms forms : List (List ℕ)} {i : ℕ}
    (h : nthNat (nthList forms i) 0 = 2) :
    decodeForm terms forms i =
      .rel (nthNat (nthList forms i) 1) (((nthList forms i).drop 2).map (decodeTerm terms)) := by
  rw [decodeForm]; simp [h]

lemma decodeForm_imp {terms forms : List (List ℕ)} {i : ℕ}
    (h : nthNat (nthList forms i) 0 = 3)
    (h1 : nthNat (nthList forms i) 1 < i) (h2 : nthNat (nthList forms i) 2 < i) :
    decodeForm terms forms i =
      .imp (decodeForm terms forms (nthNat (nthList forms i) 1))
           (decodeForm terms forms (nthNat (nthList forms i) 2)) := by
  rw [decodeForm]; simp [h, h1, h2]

lemma decodeForm_all {terms forms : List (List ℕ)} {i : ℕ}
    (h : nthNat (nthList forms i) 0 = 4)
    (h2 : nthNat (nthList forms i) 2 < i) :
    decodeForm terms forms i =
      .all (nthNat (nthList forms i) 1) (decodeForm terms forms (nthNat (nthList forms i) 2)) := by
  rw [decodeForm]; simp [h, h2]

lemma memRow_iff {rows : List (List ℕ)} {r : List ℕ} :
    memRow rows r = true ↔ r ∈ rows := by
  unfold memRow
  rw [List.any_eq_true]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hx
  · intro h; exact ⟨r, h, rfl⟩

lemma list_any_of_eq_true {α : Type} {l : List α} {p : α → Bool}
    (h : l.any p = true) : ∃ x ∈ l, p x = true :=
  List.any_eq_true.mp h

lemma list_all_of_eq_true {α : Type} {l : List α} {p : α → Bool}
    (h : l.all p = true) : ∀ x ∈ l, p x = true :=
  List.all_eq_true.mp h

lemma gatherCodes_eq_flatten_map {tCodes : List (List ℕ)} {args : List ℕ} :
    gatherCodes tCodes args = (args.map (nthList tCodes)).flatten := by
  induction args with
  | nil => simp [gatherCodes]
  | cons a as ih => simp [gatherCodes, ih]

lemma checkTerms_node_spec {funTbl terms tCodes : List (List ℕ)} {tDepths : List ℕ}
    (hchk : checkTerms funTbl terms tCodes tDepths = true) {i : ℕ} (hi : i < terms.length) :
    let node := nthList terms i
    let d := nthNat tDepths i
    (nthNat node 0 = 0 ∧ node.length = 2 ∧
      (d ≠ 0 → nthNat node 1 < d - 1 ∧ nthList tCodes i = [0, nthNat node 1])) ∨
    (nthNat node 0 = 1 ∧ 2 ≤ node.length ∧ (∀ a ∈ node.drop 2, a < i) ∧
      (d ≠ 0 → (∀ a ∈ node.drop 2, nthNat tDepths a = d) ∧
        ∃ row ∈ funTbl, row.length = 3 ∧ nthNat row 0 = (node.drop 2).length ∧
          nthNat row 2 = nthNat node 1 ∧
          nthList tCodes i = [1, (node.drop 2).length, nthNat row 1] ++ gatherCodes tCodes (node.drop 2))) ∨
    (nthNat node 0 = 5 ∧ node.length = 2 ∧ d = 0) := by
  unfold checkTerms at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hi' := list_all_of_eq_true hchk.2 i (List.mem_range.mpr hi)
  by_cases h0 : nthNat (nthList terms i) 0 = 0
  · simp only [h0, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hi'
    left
    refine ⟨h0, hi'.1, fun hd => ?_⟩
    have := hi'.2
    simp only [hd, decide_false, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this
  · simp only [h0, decide_false, Bool.false_eq_true, ite_false] at hi'
    by_cases h1 : nthNat (nthList terms i) 0 = 1
    · simp only [h1, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hi'
      right; left
      refine ⟨h1, hi'.1.1, fun a ha => by simpa using list_all_of_eq_true hi'.1.2 a ha, fun hd => ?_⟩
      have hrest := hi'.2
      simp only [hd, decide_false, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hrest
      obtain ⟨row, hrmem, hrcond⟩ := list_any_of_eq_true hrest.2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrcond
      exact ⟨fun a ha => by simpa using list_all_of_eq_true hrest.1 a ha,
             row, hrmem, hrcond.1.1.1, hrcond.1.1.2, hrcond.1.2, hrcond.2⟩
    · simp only [h1, decide_false, Bool.false_eq_true, ite_false] at hi'
      by_cases h5 : nthNat (nthList terms i) 0 = 5
      · simp only [h5, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hi'
        right; right; exact ⟨h5, hi'.1, hi'.2⟩
      · simp [h5] at hi'

lemma checkForms_node_spec {relTbl terms tCodes forms fCodes : List (List ℕ)} {tDepths fDepths : List ℕ}
    (hchk : checkForms relTbl terms tCodes forms fCodes tDepths fDepths = true) {i : ℕ} (hi : i < forms.length) :
    let node := nthList forms i
    let d := nthNat fDepths i
    (nthNat node 0 = 0 ∧ node.length = 1 ∧ (d ≠ 0 → nthList fCodes i = [0])) ∨
    (nthNat node 0 = 1 ∧ node.length = 3 ∧ nthNat node 1 < terms.length ∧ nthNat node 2 < terms.length ∧
      (d ≠ 0 → nthNat tDepths (nthNat node 1) = d ∧ nthNat tDepths (nthNat node 2) = d ∧
        nthList fCodes i = [1] ++ nthList tCodes (nthNat node 1) ++ nthList tCodes (nthNat node 2))) ∨
    (nthNat node 0 = 2 ∧ 2 ≤ node.length ∧ (∀ a ∈ node.drop 2, a < terms.length) ∧
      (d ≠ 0 → (∀ a ∈ node.drop 2, nthNat tDepths a = d) ∧
        ∃ row ∈ relTbl, row.length = 3 ∧ nthNat row 0 = (node.drop 2).length ∧
          nthNat row 2 = nthNat node 1 ∧
          nthList fCodes i = [2, (node.drop 2).length, nthNat row 1] ++ gatherCodes tCodes (node.drop 2))) ∨
    (nthNat node 0 = 3 ∧ node.length = 3 ∧ nthNat node 1 < i ∧ nthNat node 2 < i ∧
      (d ≠ 0 → nthNat fDepths (nthNat node 1) = d ∧ nthNat fDepths (nthNat node 2) = d ∧
        nthList fCodes i = [3] ++ nthList fCodes (nthNat node 1) ++ nthList fCodes (nthNat node 2))) ∨
    (nthNat node 0 = 4 ∧ node.length = 3 ∧ nthNat node 2 < i ∧
      (d ≠ 0 → nthNat node 1 = d - 1 ∧ nthNat fDepths (nthNat node 2) = d + 1 ∧
        nthList fCodes i = 4 :: nthList fCodes (nthNat node 2))) := by
  unfold checkForms at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hi' := list_all_of_eq_true hchk.2 i (List.mem_range.mpr hi)
  by_cases h0 : nthNat (nthList forms i) 0 = 0
  · simp only [h0, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hi'
    exact Or.inl ⟨h0, hi'.1, fun hd => by simpa [hd] using hi'.2⟩
  · simp only [h0, decide_false, Bool.false_eq_true, ite_false] at hi'
    by_cases h1 : nthNat (nthList forms i) 0 = 1
    · simp only [h1, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hi'
      refine Or.inr (Or.inl ⟨h1, hi'.1.1.1, hi'.1.1.2, hi'.1.2, fun hd => ?_⟩)
      have := hi'.2; simp only [hd, decide_false, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at this
      exact ⟨this.1.1, this.1.2, this.2⟩
    · simp only [h1, decide_false, Bool.false_eq_true, ite_false] at hi'
      by_cases h2 : nthNat (nthList forms i) 0 = 2
      · simp only [h2, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hi'
        refine Or.inr (Or.inr (Or.inl ⟨h2, hi'.1.1, fun a ha => by simpa using list_all_of_eq_true hi'.1.2 a ha, fun hd => ?_⟩))
        have hrest := hi'.2
        simp only [hd, decide_false, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hrest
        obtain ⟨row, hrmem, hrcond⟩ := list_any_of_eq_true hrest.2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrcond
        exact ⟨fun a ha => by simpa using list_all_of_eq_true hrest.1 a ha,
               row, hrmem, hrcond.1.1.1, hrcond.1.1.2, hrcond.1.2, hrcond.2⟩
      · simp only [h2, decide_false, Bool.false_eq_true, ite_false] at hi'
        by_cases h3 : nthNat (nthList forms i) 0 = 3
        · simp only [h3, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hi'
          refine Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, hi'.1.1.1, hi'.1.1.2, hi'.1.2, fun hd => ?_⟩)))
          have := hi'.2; simp only [hd, decide_false, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at this
          exact ⟨this.1.1, this.1.2, this.2⟩
        · simp only [h3, decide_false, Bool.false_eq_true, ite_false] at hi'
          by_cases h4 : nthNat (nthList forms i) 0 = 4
          · simp only [h4, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hi'
            refine Or.inr (Or.inr (Or.inr (Or.inr ⟨h4, hi'.1.1, hi'.1.2, fun hd => ?_⟩)))
            have := hi'.2; simp only [hd, decide_false, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at this
            exact ⟨this.1.1, this.1.2, this.2⟩
          · simp [h4] at hi'

private lemma nthNat_cons_zero (a : ℕ) (as : List ℕ) : nthNat (a :: as) 0 = a := rfl
private lemma nthNat_cons_succ (a : ℕ) (as : List ℕ) (k : ℕ) : nthNat (a :: as) (k + 1) = nthNat as k := rfl

lemma checkTerms_scoped_sound {L : FirstOrder.Language.{0, 0}}
    {funList : List (Σ k, L.Functions k)} {fId : (k : ℕ) → L.Functions k → ℕ}
    {terms tCodes : List (List ℕ)} {tDepths : List ℕ}
    (hchk : checkTerms (mkSymTbl funList fId (symIdx funList)) terms tCodes tDepths = true) :
    ∀ (i : ℕ), i < terms.length → ∀ (d : ℕ), nthNat tDepths i = d + 1 →
      ∃ (t : L.Term (Fin d)),
        decodeTerm terms i = termToFTerm funList t ∧
        nthList tCodes i = termCode fId Fin.val t := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi d hd
    have hsp := checkTerms_node_spec hchk hi
    rcases hsp with ⟨h0, _, hsc⟩ | ⟨h1, _, hlt, hsc⟩ | ⟨_, _, hd0⟩
    · obtain ⟨hx, hcode⟩ := hsc (by omega)
      simp only [hd, Nat.add_sub_cancel] at hx hcode
      exact ⟨.var ⟨nthNat (nthList terms i) 1, hx⟩, by rw [decodeTerm_var h0]; rfl, hcode⟩
    · obtain ⟨hds, row, hrmem, _, hrow0, hrow2, hcode⟩ := hsc (by omega)
      have harg_d : ∀ a ∈ (nthList terms i).drop 2, nthNat tDepths a = d + 1 := by
        intro a ha; simpa [hd] using hds a ha
      obtain ⟨⟨k', f'⟩, hfmem, hroweq⟩ := List.mem_map.mp hrmem
      subst hroweq
      simp only [nthNat_cons_zero, nthNat_cons_succ] at hrow0 hrow2 hcode
      have hk : ((nthList terms i).drop 2).length = k' := hrow0.symm
      have hfidx : nthNat (nthList terms i) 1 = symIdx funList ⟨k', f'⟩ := hrow2.symm
      have hlen_chk : checkTerms (mkSymTbl funList fId (symIdx funList)) terms tCodes tDepths = true := hchk
      unfold checkTerms at hlen_chk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hlen_chk
      have hargs_lt_len : ∀ a ∈ (nthList terms i).drop 2, a < terms.length := fun a ha =>
        lt_trans (hlt a ha) hi
      let argIdx : Fin k' → ℕ := fun j => ((nthList terms i).drop 2)[j.val]'(by omega)
      have harg_ex : ∀ j : Fin k', ∃ (t : L.Term (Fin d)),
          decodeTerm terms (argIdx j) = termToFTerm funList t ∧
          nthList tCodes (argIdx j) = termCode fId Fin.val t := by
        intro j
        have hmem : argIdx j ∈ (nthList terms i).drop 2 := List.getElem_mem _
        exact ih (argIdx j) (hlt _ hmem) (hargs_lt_len _ hmem) d (harg_d _ hmem)
      choose ts hts_ft hts_code using harg_ex
      refine ⟨.func f' ts, ?_, ?_⟩
      · rw [decodeTerm_func h1 hlt, hfidx]
        simp only [termToFTerm]
        congr 1
        apply List.ext_getElem
        · simp only [List.length_map, List.length_ofFn, hk]
        · intro j hj1 hj2
          simp only [List.length_map] at hj1
          simp only [List.getElem_map, List.getElem_ofFn]
          exact hts_ft ⟨j, by omega⟩
      · rw [hcode, gatherCodes_eq_flatten_map]
        simp only [termCode, hk]
        congr 2
        apply List.ext_getElem
        · simp only [List.length_map, List.length_ofFn, hk]
        · intro j hj1 hj2
          simp only [List.length_map] at hj1
          simp only [List.getElem_map, List.getElem_ofFn]
          exact hts_code ⟨j, by omega⟩
    · omega

lemma checkForms_scoped_sound {L : FirstOrder.Language.{0, 0}}
    {funList : List (Σ k, L.Functions k)} {relList : List (Σ k, L.Relations k)}
    {fId : (k : ℕ) → L.Functions k → ℕ} {rId : (k : ℕ) → L.Relations k → ℕ}
    {terms tCodes forms fCodes : List (List ℕ)} {tDepths fDepths : List ℕ}
    (ht : checkTerms (mkSymTbl funList fId (symIdx funList)) terms tCodes tDepths = true)
    (hf : checkForms (mkSymTbl relList rId (symIdx relList)) terms tCodes forms fCodes tDepths fDepths = true) :
    ∀ (i : ℕ), i < forms.length → ∀ (d : ℕ), nthNat fDepths i = d + 1 →
      ∃ (φ : L.BoundedFormula Empty d),
        decodeForm terms forms i = bfToFForm funList relList φ ∧
        nthList fCodes i = sentenceCode fId rId φ := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi d hd
    have hsp := checkForms_node_spec hf hi
    rcases hsp with ⟨h0, _, hsc⟩ | ⟨h1, _, ht1, ht2, hsc⟩ | ⟨h2, _, hlt, hsc⟩ |
      ⟨h3, _, hp1, hp2, hsc⟩ | ⟨h4, _, hp2, hsc⟩
    · exact ⟨.falsum, decodeForm_falsum h0, by simpa [sentenceCode] using hsc (by omega)⟩
    · obtain ⟨hd1, hd2, hcode⟩ := hsc (by omega)
      simp only [hd] at hd1 hd2
      obtain ⟨t₁, ht1_ft, ht1_code⟩ := checkTerms_scoped_sound ht _ ht1 d hd1
      obtain ⟨t₂, ht2_ft, ht2_code⟩ := checkTerms_scoped_sound ht _ ht2 d hd2
      let lift : L.Term (Fin d) → L.Term (Empty ⊕ Fin d) := fun t => t.relabel Sum.inr
      have hrelabel : ∀ (t : L.Term (Fin d)), (lift t).relabel (Sum.elim Empty.elim id) = t := by
        intro t; simp [lift, Term.relabel_relabel]
      have hcode_lift : ∀ (t : L.Term (Fin d)),
          termCode fId (Sum.elim Empty.elim Fin.val) (lift t) = termCode fId Fin.val t := by
        intro t
        induction t with
        | var x => rfl
        | func f args ih' =>
            simp only [lift, Term.relabel, termCode]
            congr 2
            apply List.ext_getElem
            · simp only [List.length_ofFn]
            · intro j _ _; simp only [List.getElem_ofFn]; exact ih' _
      refine ⟨.equal (lift t₁) (lift t₂), ?_, ?_⟩
      · rw [decodeForm_equal h1, ht1_ft, ht2_ft]
        simp [bfToFForm, hrelabel]
      · rw [hcode, ht1_code, ht2_code]
        simp [sentenceCode, hcode_lift]
    · obtain ⟨hds, row, hrmem, _, hrow0, hrow2, hcode⟩ := hsc (by omega)
      have harg_d : ∀ a ∈ (nthList forms i).drop 2, nthNat tDepths a = d + 1 := by
        intro a ha; simpa [hd] using hds a ha
      obtain ⟨⟨k', r'⟩, _, hroweq⟩ := List.mem_map.mp hrmem
      subst hroweq
      simp only [nthNat_cons_zero, nthNat_cons_succ] at hrow0 hrow2 hcode
      have hk : ((nthList forms i).drop 2).length = k' := hrow0.symm
      have hridx : nthNat (nthList forms i) 1 = symIdx relList ⟨k', r'⟩ := hrow2.symm
      let argIdx : Fin k' → ℕ := fun j => ((nthList forms i).drop 2)[j.val]'(by omega)
      have harg_ex : ∀ j : Fin k', ∃ (t : L.Term (Fin d)),
          decodeTerm terms (argIdx j) = termToFTerm funList t ∧
          nthList tCodes (argIdx j) = termCode fId Fin.val t := by
        intro j
        have hmem : argIdx j ∈ (nthList forms i).drop 2 := List.getElem_mem _
        exact checkTerms_scoped_sound ht _ (hlt _ hmem) d (harg_d _ hmem)
      choose ts hts_ft hts_code using harg_ex
      let lift : L.Term (Fin d) → L.Term (Empty ⊕ Fin d) := fun t => t.relabel Sum.inr
      have hrelabel : ∀ (t : L.Term (Fin d)), (lift t).relabel (Sum.elim Empty.elim id) = t := by
        intro t; simp [lift, Term.relabel_relabel]
      have hcode_lift : ∀ (t : L.Term (Fin d)),
          termCode fId (Sum.elim Empty.elim Fin.val) (lift t) = termCode fId Fin.val t := by
        intro t
        induction t with
        | var x => rfl
        | func f args ih' =>
            simp only [lift, Term.relabel, termCode]
            congr 2
            apply List.ext_getElem
            · simp only [List.length_ofFn]
            · intro j _ _; simp only [List.getElem_ofFn]; exact ih' _
      refine ⟨.rel r' (fun j => lift (ts j)), ?_, ?_⟩
      · rw [decodeForm_rel h2, hridx]
        simp only [bfToFForm, hrelabel]
        congr 1
        apply List.ext_getElem
        · simp only [List.length_map, List.length_ofFn, hk]
        · intro j hj1 hj2
          simp only [List.length_map] at hj1
          simp only [List.getElem_map, List.getElem_ofFn]
          exact hts_ft ⟨j, by omega⟩
      · rw [hcode, gatherCodes_eq_flatten_map]
        simp only [sentenceCode, hk]
        congr 2
        apply List.ext_getElem
        · simp only [List.length_map, List.length_ofFn, hk]
        · intro j hj1 hj2
          simp only [List.length_map] at hj1
          simp only [List.getElem_map, List.getElem_ofFn, hcode_lift]
          exact hts_code ⟨j, by omega⟩
    · obtain ⟨hd1, hd2, hcode⟩ := hsc (by omega)
      simp only [hd] at hd1 hd2
      obtain ⟨φ₁, h1_ft, h1_code⟩ := ih _ hp1 (lt_trans hp1 hi) d hd1
      obtain ⟨φ₂, h2_ft, h2_code⟩ := ih _ hp2 (lt_trans hp2 hi) d hd2
      exact ⟨.imp φ₁ φ₂, by rw [decodeForm_imp h3 hp1 hp2, h1_ft, h2_ft]; rfl,
             by rw [hcode, h1_code, h2_code]; rfl⟩
    · obtain ⟨hx, hd2, hcode⟩ := hsc (by omega)
      simp only [hd, Nat.add_sub_cancel] at hx hd2
      obtain ⟨φ₁, h1_ft, h1_code⟩ := ih _ hp2 (lt_trans hp2 hi) (d + 1) hd2
      exact ⟨.all φ₁, by rw [decodeForm_all h4 hp2, hx, h1_ft]; rfl,
             by rw [hcode, h1_code]; rfl⟩

lemma mem_zip_of_getElem {α β : Type} (l₁ : List α) (l₂ : List β) (j : ℕ)
    (h1 : j < l₁.length) (h2 : j < l₂.length) :
    (l₁[j], l₂[j]) ∈ l₁.zip l₂ := by
  rw [List.mem_iff_getElem]
  exact ⟨j, by rw [List.length_zip]; omega, by rw [List.getElem_zip]⟩

lemma checkHasVarR_sound {terms hasVarR : List (List ℕ)}
    (hchk : checkHasVarR terms hasVarR = true) :
    ∀ row ∈ hasVarR,
      (decodeTerm terms (nthNat row 0)).hasVar (nthNat row 1) = decide (nthNat row 2 = 1) := by
  have hmain : ∀ (t : ℕ), ∀ row ∈ hasVarR, nthNat row 0 = t →
      (decodeTerm terms t).hasVar (nthNat row 1) = decide (nthNat row 2 = 1) := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro row hmem ht
      have hr := list_all_of_eq_true hchk row hmem
      simp only [ht, Bool.and_eq_true, decide_eq_true_eq] at hr
      by_cases h0 : nthNat (nthList terms t) 0 = 0
      · simp only [h0, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hr
        rw [decodeTerm_var h0, FTerm.hasVar]
        by_cases hxy : nthNat (nthList terms t) 1 = nthNat row 1 <;> simp [hr.2.2, hxy]
      · simp only [h0, decide_false, Bool.false_eq_true, ite_false] at hr
        by_cases h1 : nthNat (nthList terms t) 0 = 1
        · simp only [h1, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hr
          have hlt : ∀ a ∈ (nthList terms t).drop 2, a < t := fun a ha => by
            simpa using list_all_of_eq_true hr.2.1.2 a ha
          rw [decodeTerm_func h1 hlt, FTerm.hasVar]
          by_cases hb : nthNat row 2 = 1
          · simp only [hb, decide_true, ite_true] at hr ⊢
            obtain ⟨a, ha, hamem⟩ := list_any_of_eq_true hr.2.2
            have ha' := ih a (hlt a ha) [a, nthNat row 1, 1] (memRow_iff.mp hamem) rfl
            simp only [nthNat_cons_zero, nthNat_cons_succ, decide_true] at ha'
            rw [List.any_eq_true]
            exact ⟨decodeTerm terms a, List.mem_map_of_mem ha, ha'⟩
          · simp only [hb, decide_false, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
            rw [List.any_eq_false]
            intro u hu
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
            have hamem := list_all_of_eq_true hr.2.2.2 a ha
            have ha' := ih a (hlt a ha) [a, nthNat row 1, 0] (memRow_iff.mp hamem) rfl
            simp only [nthNat_cons_zero, nthNat_cons_succ, show (0 : ℕ) ≠ 1 by omega, decide_false] at ha'
            simp [ha']
        · simp only [h1, decide_false, Bool.false_eq_true, ite_false] at hr
          by_cases h5 : nthNat (nthList terms t) 0 = 5
          · simp only [h5, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hr
            rw [decodeTerm_cst h5, FTerm.hasVar]
            simp [hr.2.2]
          · simp [h5] at hr
  intro row hmem
  exact hmain (nthNat row 0) row hmem rfl

lemma nthList_lt_of_head_pos {l : List (List ℕ)} {i : ℕ} (h : nthNat (nthList l i) 0 ≠ 0) :
    i < l.length := by
  by_contra hge
  have hnone : l[i]? = none := List.getElem?_eq_none (by omega)
  have hnil : nthList l i = [] := by simp [nthList, hnone]
  rw [hnil] at h
  simp [nthNat] at h

lemma checkTSubstR_sound {funTbl terms tCodes : List (List ℕ)} {tDepths : List ℕ} {tSubstR : List (List ℕ)}
    (ht_chk : checkTerms funTbl terms tCodes tDepths = true)
    (hchk : checkTSubstR terms tSubstR = true) :
    ∀ row ∈ tSubstR,
      (decodeTerm terms (nthNat row 0)).subst (nthNat row 1) (decodeTerm terms (nthNat row 2)) =
        decodeTerm terms (nthNat row 3) := by
  have hmain : ∀ (t : ℕ), ∀ row ∈ tSubstR, nthNat row 0 = t →
      (decodeTerm terms t).subst (nthNat row 1) (decodeTerm terms (nthNat row 2)) =
        decodeTerm terms (nthNat row 3) := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro row hmem ht
      have hr := list_all_of_eq_true hchk row hmem
      simp only [ht, Bool.and_eq_true, decide_eq_true_eq] at hr
      by_cases h0 : nthNat (nthList terms t) 0 = 0
      · simp only [h0, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hr
        rw [decodeTerm_var h0, FTerm.subst]
        by_cases hxy : nthNat (nthList terms t) 1 = nthNat row 1
        · simp only [hxy, decide_true, ite_true, decide_eq_true_eq] at hr ⊢
          rw [hr.2.2]
        · simp only [hxy, decide_false, Bool.false_eq_true, ite_false, decide_eq_true_eq] at hr ⊢
          rw [hr.2.2, decodeTerm_var h0]
      · simp only [h0, decide_false, Bool.false_eq_true, ite_false] at hr
        by_cases h1 : nthNat (nthList terms t) 0 = 1
        · simp only [h1, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hr
          rcases hr with ⟨_, ⟨⟨⟨⟨⟨_, _⟩, ht'_tag⟩, hfname⟩, hlen_eq⟩, hlt_b⟩, hzip_b⟩
          have hlt : ∀ a ∈ (nthList terms t).drop 2, a < t := fun a ha => by
            simpa using list_all_of_eq_true hlt_b a ha
          have ht'_lt_len : nthNat row 3 < terms.length := nthList_lt_of_head_pos (by omega)
          have hlt' : ∀ a ∈ (nthList terms (nthNat row 3)).drop 2, a < nthNat row 3 := by
            rcases checkTerms_node_spec ht_chk ht'_lt_len with ⟨h0', _⟩ | ⟨_, _, hlt', _⟩ | ⟨h5', _⟩
            · omega
            · exact hlt'
            · omega
          rw [decodeTerm_func h1 hlt, decodeTerm_func ht'_tag hlt', FTerm.subst, hfname]
          congr 1
          rw [List.map_map]
          apply List.ext_getElem
          · simp only [List.length_map, hlen_eq]
          · intro j hj1 hj2
            simp only [List.getElem_map, Function.comp_apply]
            have hj1' : j < ((nthList terms t).drop 2).length := by simpa using hj1
            have hj2' : j < ((nthList terms (nthNat row 3)).drop 2).length := by simpa using hj2
            have hrm := list_all_of_eq_true hzip_b _ (mem_zip_of_getElem _ _ j hj1' hj2')
            exact ih _ (hlt _ (List.getElem_mem hj1'))
              [_, nthNat row 1, nthNat row 2, _] (memRow_iff.mp hrm) rfl
        · simp only [h1, decide_false, Bool.false_eq_true, ite_false] at hr
          by_cases h5 : nthNat (nthList terms t) 0 = 5
          · simp only [h5, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hr
            rw [decodeTerm_cst h5, FTerm.subst, hr.2.2, decodeTerm_cst h5]
          · simp [h5] at hr
  intro row hmem
  exact hmain (nthNat row 0) row hmem rfl

lemma checkIsFreeR_sound {terms forms hasVarR isFreeR : List (List ℕ)}
    (hhv : checkHasVarR terms hasVarR = true)
    (hchk : checkIsFreeR forms hasVarR isFreeR = true) :
    ∀ row ∈ isFreeR,
      (decodeForm terms forms (nthNat row 0)).isFree (nthNat row 1) = decide (nthNat row 2 = 1) := by
  have hmain : ∀ (p : ℕ), ∀ row ∈ isFreeR, nthNat row 0 = p →
      (decodeForm terms forms p).isFree (nthNat row 1) = decide (nthNat row 2 = 1) := by
    intro p
    induction p using Nat.strong_induction_on with
    | ind p ih =>
      intro row hmem hp
      have hr := list_all_of_eq_true hchk row hmem
      simp only [hp, Bool.and_eq_true, decide_eq_true_eq] at hr
      by_cases h0 : nthNat (nthList forms p) 0 = 0
      · simp only [h0, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hr
        rw [decodeForm_falsum h0, FForm.isFree]
        simp [hr.2.2]
      · simp only [h0, decide_false, Bool.false_eq_true, ite_false] at hr
        by_cases h1 : nthNat (nthList forms p) 0 = 1
        · simp only [h1, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hr
          rw [decodeForm_equal h1, FForm.isFree]
          by_cases hb : nthNat row 2 = 1
          · simp only [hb, decide_true, ite_true, Bool.or_eq_true] at hr ⊢
            rcases hr.2.2 with hm | hm
            · left
              have := checkHasVarR_sound hhv _ (memRow_iff.mp hm)
              simp only [nthNat_cons_zero, nthNat_cons_succ] at this
              simpa using this
            · right
              have := checkHasVarR_sound hhv _ (memRow_iff.mp hm)
              simp only [nthNat_cons_zero, nthNat_cons_succ] at this
              simpa using this
          · simp only [hb, decide_false, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
            have hm1 := checkHasVarR_sound hhv _ (memRow_iff.mp hr.2.2.1.2)
            have hm2 := checkHasVarR_sound hhv _ (memRow_iff.mp hr.2.2.2)
            simp only [nthNat_cons_zero, nthNat_cons_succ] at hm1 hm2
            simp [hm1, hm2]
        · simp only [h1, decide_false, Bool.false_eq_true, ite_false] at hr
          by_cases h2 : nthNat (nthList forms p) 0 = 2
          · simp only [h2, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hr
            rw [decodeForm_rel h2, FForm.isFree]
            by_cases hb : nthNat row 2 = 1
            · simp only [hb, decide_true, ite_true] at hr ⊢
              obtain ⟨a, ha, hamem⟩ := list_any_of_eq_true hr.2.2
              have ha' := checkHasVarR_sound hhv _ (memRow_iff.mp hamem)
              simp only [nthNat_cons_zero, nthNat_cons_succ, decide_true] at ha'
              rw [List.any_eq_true]
              exact ⟨decodeTerm terms a, List.mem_map_of_mem ha, ha'⟩
            · simp only [hb, decide_false, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
              rw [List.any_eq_false]
              intro u hu
              obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
              have hamem := list_all_of_eq_true hr.2.2.2 a ha
              have ha' := checkHasVarR_sound hhv _ (memRow_iff.mp hamem)
              simp only [nthNat_cons_zero, nthNat_cons_succ, show (0 : ℕ) ≠ 1 by omega, decide_false] at ha'
              simp [ha']
          · simp only [h2, decide_false, Bool.false_eq_true, ite_false] at hr
            by_cases h3 : nthNat (nthList forms p) 0 = 3
            · simp only [h3, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hr
              have hp1 : nthNat (nthList forms p) 1 < p := hr.2.1.1.2
              have hp2 : nthNat (nthList forms p) 2 < p := hr.2.1.2
              rw [decodeForm_imp h3 hp1 hp2, FForm.isFree]
              by_cases hb : nthNat row 2 = 1
              · simp only [hb, decide_true, ite_true, Bool.or_eq_true] at hr ⊢
                rcases hr.2.2 with hm | hm
                · left
                  have := ih _ hp1 _ (memRow_iff.mp hm) rfl
                  simp only [nthNat_cons_zero, nthNat_cons_succ] at this
                  simpa using this
                · right
                  have := ih _ hp2 _ (memRow_iff.mp hm) rfl
                  simp only [nthNat_cons_zero, nthNat_cons_succ] at this
                  simpa using this
              · simp only [hb, decide_false, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
                have hm1 := ih _ hp1 _ (memRow_iff.mp hr.2.2.1.2) rfl
                have hm2 := ih _ hp2 _ (memRow_iff.mp hr.2.2.2) rfl
                simp only [nthNat_cons_zero, nthNat_cons_succ] at hm1 hm2
                simp [hm1, hm2]
            · simp only [h3, decide_false, Bool.false_eq_true, ite_false] at hr
              by_cases h4 : nthNat (nthList forms p) 0 = 4
              · simp only [h4, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hr
                have hp2 : nthNat (nthList forms p) 2 < p := hr.2.1.2
                rw [decodeForm_all h4 hp2, FForm.isFree]
                by_cases hxy : nthNat (nthList forms p) 1 = nthNat row 1
                · simp only [hxy, decide_true, ite_true, decide_eq_true_eq] at hr ⊢
                  simp [hr.2.2]
                · simp only [hxy, decide_false, Bool.false_eq_true, ite_false] at hr ⊢
                  have := ih _ hp2 _ (memRow_iff.mp hr.2.2) rfl
                  simp only [nthNat_cons_zero, nthNat_cons_succ] at this
                  have hne : (nthNat (nthList forms p) 1 != nthNat row 1) = true := bne_iff_ne.mpr hxy
                  rw [hne, Bool.true_and]
                  exact this
              · simp [h4] at hr
  intro row hmem
  exact hmain (nthNat row 0) row hmem rfl

lemma checkFreeForR_sound {terms forms hasVarR isFreeR freeForR : List (List ℕ)}
    (hhv : checkHasVarR terms hasVarR = true)
    (hif : checkIsFreeR forms hasVarR isFreeR = true)
    (hchk : checkFreeForR forms hasVarR isFreeR freeForR = true) :
    ∀ row ∈ freeForR,
      (decodeForm terms forms (nthNat row 0)).freeFor (nthNat row 1) (decodeTerm terms (nthNat row 2)) = true := by
  have hmain : ∀ (p : ℕ), ∀ row ∈ freeForR, nthNat row 0 = p →
      (decodeForm terms forms p).freeFor (nthNat row 1) (decodeTerm terms (nthNat row 2)) = true := by
    intro p
    induction p using Nat.strong_induction_on with
    | ind p ih =>
      intro row hmem hp
      have hr := list_all_of_eq_true hchk row hmem
      simp only [hp, Bool.and_eq_true, decide_eq_true_eq] at hr
      by_cases h0 : nthNat (nthList forms p) 0 = 0
      · rw [decodeForm_falsum h0, FForm.freeFor]
      · simp only [h0, decide_false, Bool.false_eq_true, ite_false] at hr
        by_cases h1 : nthNat (nthList forms p) 0 = 1
        · rw [decodeForm_equal h1, FForm.freeFor]
        · simp only [h1, decide_false, Bool.false_eq_true, ite_false] at hr
          by_cases h2 : nthNat (nthList forms p) 0 = 2
          · rw [decodeForm_rel h2, FForm.freeFor]
          · simp only [h2, decide_false, Bool.false_eq_true, ite_false] at hr
            by_cases h3 : nthNat (nthList forms p) 0 = 3
            · simp only [h3, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hr
              rcases hr with ⟨_, ⟨⟨⟨⟨_, hp1⟩, hp2⟩, hm1b⟩, hm2b⟩⟩
              rw [decodeForm_imp h3 hp1 hp2, FForm.freeFor]
              have hm1 := ih _ hp1 _ (memRow_iff.mp hm1b) rfl
              have hm2 := ih _ hp2 _ (memRow_iff.mp hm2b) rfl
              simp only [nthNat_cons_zero, nthNat_cons_succ] at hm1 hm2
              simp [hm1, hm2]
            · simp only [h3, decide_false, Bool.false_eq_true, ite_false] at hr
              by_cases h4 : nthNat (nthList forms p) 0 = 4
              · simp only [h4, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hr
                have hp2 : nthNat (nthList forms p) 2 < p := hr.2.1.2
                rw [decodeForm_all h4 hp2, FForm.freeFor]
                by_cases hxy : nthNat (nthList forms p) 1 = nthNat row 1
                · simp [hxy]
                · simp only [hxy, decide_false, Bool.false_eq_true, ite_false] at hr ⊢
                  by_cases hu : (decodeTerm terms (nthNat row 2)).hasVar (nthNat (nthList forms p) 1) = true
                  · simp only [hu, ite_true]
                    by_cases hrow : memRow hasVarR [nthNat row 2, nthNat (nthList forms p) 1, 1] = true
                    · simp only [hrow, ite_true] at hr
                      have hfree := checkIsFreeR_sound hhv hif _ (memRow_iff.mp hr.2.2)
                      simp only [nthNat_cons_zero, nthNat_cons_succ] at hfree
                      simp [hfree]
                    · simp only [hrow, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hr
                      have hfalse := checkHasVarR_sound hhv _ (memRow_iff.mp hr.2.2.1)
                      simp only [nthNat_cons_zero, nthNat_cons_succ] at hfalse
                      rw [hfalse] at hu; cases hu
                  · simp only [hu, Bool.false_eq_true, ite_false]
                    by_cases hrow : memRow hasVarR [nthNat row 2, nthNat (nthList forms p) 1, 1] = true
                    · have htrue := checkHasVarR_sound hhv _ (memRow_iff.mp hrow)
                      simp only [nthNat_cons_zero, nthNat_cons_succ, decide_eq_true_eq] at htrue
                      simp at htrue
                      rw [htrue] at hu; exact absurd rfl hu
                    · simp only [hrow, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hr
                      simpa only [nthNat_cons_zero, nthNat_cons_succ] using ih _ hp2 _ (memRow_iff.mp hr.2.2.2) rfl
              · simp [h4] at hr
  intro row hmem
  exact hmain (nthNat row 0) row hmem rfl

lemma checkFSubstR_sound {funTbl relTbl terms tCodes forms fCodes : List (List ℕ)}
    {tDepths fDepths : List ℕ} {tSubstR fSubstR : List (List ℕ)}
    (ht_chk : checkTerms funTbl terms tCodes tDepths = true)
    (hf_chk : checkForms relTbl terms tCodes forms fCodes tDepths fDepths = true)
    (hts : checkTSubstR terms tSubstR = true)
    (hchk : checkFSubstR forms tSubstR fSubstR = true) :
    ∀ row ∈ fSubstR,
      (decodeForm terms forms (nthNat row 0)).subst (nthNat row 1) (decodeTerm terms (nthNat row 2)) =
        decodeForm terms forms (nthNat row 3) := by
  have hmain : ∀ (p : ℕ), ∀ row ∈ fSubstR, nthNat row 0 = p →
      (decodeForm terms forms p).subst (nthNat row 1) (decodeTerm terms (nthNat row 2)) =
        decodeForm terms forms (nthNat row 3) := by
    intro p
    induction p using Nat.strong_induction_on with
    | ind p ih =>
      intro row hmem hp
      have hr := list_all_of_eq_true hchk row hmem
      simp only [hp, Bool.and_eq_true, decide_eq_true_eq] at hr
      by_cases h0 : nthNat (nthList forms p) 0 = 0
      · simp only [h0, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hr
        rw [decodeForm_falsum h0, hr.2.2, decodeForm_falsum h0]; rfl
      · simp only [h0, decide_false, Bool.false_eq_true, ite_false] at hr
        by_cases h1 : nthNat (nthList forms p) 0 = 1
        · simp only [h1, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hr
          have h1' : nthNat (nthList forms (nthNat row 3)) 0 = 1 := hr.2.1.1.2
          rw [decodeForm_equal h1, decodeForm_equal h1', FForm.subst]
          have hs1 := checkTSubstR_sound ht_chk hts _ (memRow_iff.mp hr.2.1.2)
          have hs2 := checkTSubstR_sound ht_chk hts _ (memRow_iff.mp hr.2.2)
          simp only [nthNat_cons_zero, nthNat_cons_succ] at hs1 hs2
          rw [hs1, hs2]
        · simp only [h1, decide_false, Bool.false_eq_true, ite_false] at hr
          by_cases h2 : nthNat (nthList forms p) 0 = 2
          · simp only [h2, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hr
            have h2' : nthNat (nthList forms (nthNat row 3)) 0 = 2 := hr.2.1.1.1.2
            have hname : nthNat (nthList forms p) 1 = nthNat (nthList forms (nthNat row 3)) 1 := hr.2.1.1.2
            have hlen_eq : ((nthList forms p).drop 2).length = ((nthList forms (nthNat row 3)).drop 2).length := hr.2.1.2
            rw [decodeForm_rel h2, decodeForm_rel h2', FForm.subst, hname]
            congr 1
            rw [List.map_map]
            apply List.ext_getElem
            · simp only [List.length_map, hlen_eq]
            · intro j hj1 hj2
              simp only [List.getElem_map, Function.comp_apply]
              have hj1' : j < ((nthList forms p).drop 2).length := by simpa using hj1
              have hj2' : j < ((nthList forms (nthNat row 3)).drop 2).length := by simpa using hj2
              have hrm := list_all_of_eq_true hr.2.2 _ (mem_zip_of_getElem _ _ j hj1' hj2')
              simpa only [nthNat_cons_zero, nthNat_cons_succ] using checkTSubstR_sound ht_chk hts _ (memRow_iff.mp hrm)
          · simp only [h2, decide_false, Bool.false_eq_true, ite_false] at hr
            by_cases h3 : nthNat (nthList forms p) 0 = 3
            · simp only [h3, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hr
              rcases hr with ⟨_, ⟨⟨⟨⟨⟨⟨_, _⟩, hp1⟩, hp2⟩, h3'⟩, hs1b⟩, hs2b⟩⟩
              have hp'_lt : nthNat row 3 < forms.length := nthList_lt_of_head_pos (by omega)
              obtain ⟨hp1', hp2'⟩ : nthNat (nthList forms (nthNat row 3)) 1 < nthNat row 3 ∧
                                   nthNat (nthList forms (nthNat row 3)) 2 < nthNat row 3 := by
                rcases checkForms_node_spec hf_chk hp'_lt with h | h | h | h | h
                · omega
                · omega
                · omega
                · exact ⟨h.2.2.1, h.2.2.2.1⟩
                · omega
              rw [decodeForm_imp h3 hp1 hp2, decodeForm_imp h3' hp1' hp2', FForm.subst]
              have hs1 := ih _ hp1 _ (memRow_iff.mp hs1b) rfl
              have hs2 := ih _ hp2 _ (memRow_iff.mp hs2b) rfl
              simp only [nthNat_cons_zero, nthNat_cons_succ] at hs1 hs2
              rw [hs1, hs2]
            · simp only [h3, decide_false, Bool.false_eq_true, ite_false] at hr
              by_cases h4 : nthNat (nthList forms p) 0 = 4
              · simp only [h4, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hr
                rcases hr with ⟨_, ⟨_, hp2⟩, hrest⟩
                rw [decodeForm_all h4 hp2, FForm.subst]
                by_cases hxy : nthNat (nthList forms p) 1 = nthNat row 1
                · simp only [hxy, decide_true, ite_true, decide_eq_true_eq] at hrest ⊢
                  rw [hrest, decodeForm_all h4 hp2, hxy]
                · simp only [hxy, decide_false, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hrest ⊢
                  rcases hrest with ⟨⟨⟨_, h4'⟩, hname⟩, hs2b⟩
                  have hp'_lt : nthNat row 3 < forms.length := nthList_lt_of_head_pos (by omega)
                  have hp2' : nthNat (nthList forms (nthNat row 3)) 2 < nthNat row 3 := by
                    rcases checkForms_node_spec hf_chk hp'_lt with h | h | h | h | h
                    · omega
                    · omega
                    · omega
                    · omega
                    · exact h.2.2.1
                  rw [decodeForm_all h4' hp2', hname]
                  have hs2 := ih _ hp2 _ (memRow_iff.mp hs2b) rfl
                  simp only [nthNat_cons_zero, nthNat_cons_succ] at hs2
                  rw [hs2]
              · simp [h4] at hr
  intro row hmem
  exact hmain (nthNat row 0) row hmem rfl

lemma checkTEqR_sound {funTbl terms tCodes : List (List ℕ)} {tDepths : List ℕ} {tEqR : List (List ℕ)}
    (ht_chk : checkTerms funTbl terms tCodes tDepths = true)
    (hchk : checkTEqR terms tEqR = true) :
    ∀ row ∈ tEqR, decodeTerm terms (nthNat row 0) = decodeTerm terms (nthNat row 1) := by
  have hmain : ∀ (t1 : ℕ), ∀ row ∈ tEqR, nthNat row 0 = t1 →
      decodeTerm terms t1 = decodeTerm terms (nthNat row 1) := by
    intro t1
    induction t1 using Nat.strong_induction_on with
    | ind t1 ih =>
      intro row hmem ht1
      have hr := list_all_of_eq_true hchk row hmem
      simp only [ht1, Bool.and_eq_true, decide_eq_true_eq] at hr
      by_cases h0 : nthNat (nthList terms t1) 0 = 0
      · simp only [h0, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hr
        rw [decodeTerm_var h0, decodeTerm_var hr.2.1.2, hr.2.2]
      · simp only [h0, decide_false, Bool.false_eq_true, ite_false] at hr
        by_cases h1 : nthNat (nthList terms t1) 0 = 1
        · simp only [h1, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hr
          rcases hr with ⟨_, ⟨⟨⟨⟨⟨_, _⟩, ht2_tag⟩, hfname⟩, hlen_eq⟩, hlt1_b⟩, hzip_b⟩
          have hlt1 : ∀ a ∈ (nthList terms t1).drop 2, a < t1 := fun a ha => by
            simpa using list_all_of_eq_true hlt1_b a ha
          have ht2_lt : nthNat row 1 < terms.length := nthList_lt_of_head_pos (by omega)
          have hlt2 : ∀ a ∈ (nthList terms (nthNat row 1)).drop 2, a < nthNat row 1 := by
            rcases checkTerms_node_spec ht_chk ht2_lt with ⟨h0', _⟩ | ⟨_, _, hlt', _⟩ | ⟨h5', _⟩
            · omega
            · exact hlt'
            · omega
          rw [decodeTerm_func h1 hlt1, decodeTerm_func ht2_tag hlt2, hfname]
          congr 1
          apply List.ext_getElem
          · simp only [List.length_map, hlen_eq]
          · intro j hj1 hj2
            simp only [List.getElem_map]
            have hj1' : j < ((nthList terms t1).drop 2).length := by simpa using hj1
            have hj2' : j < ((nthList terms (nthNat row 1)).drop 2).length := by simpa using hj2
            have hrm := list_all_of_eq_true hzip_b _ (mem_zip_of_getElem _ _ j hj1' hj2')
            exact ih _ (hlt1 _ (List.getElem_mem hj1')) [_, _] (memRow_iff.mp hrm) rfl
        · simp only [h1, decide_false, Bool.false_eq_true, ite_false] at hr
          by_cases h5 : nthNat (nthList terms t1) 0 = 5
          · simp only [h5, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hr
            rcases hr with ⟨_, ⟨⟨⟨_, _⟩, h5'⟩, heq⟩⟩
            rw [decodeTerm_cst h5, decodeTerm_cst h5', heq]
          · simp [h5] at hr
  intro row hmem
  exact hmain (nthNat row 0) row hmem rfl

lemma checkFEqR_sound {funTbl relTbl terms tCodes forms fCodes : List (List ℕ)}
    {tDepths fDepths : List ℕ} {tEqR fEqR : List (List ℕ)}
    (ht_chk : checkTerms funTbl terms tCodes tDepths = true)
    (hf_chk : checkForms relTbl terms tCodes forms fCodes tDepths fDepths = true)
    (hte : checkTEqR terms tEqR = true)
    (hchk : checkFEqR forms tEqR fEqR = true) :
    ∀ row ∈ fEqR, decodeForm terms forms (nthNat row 0) = decodeForm terms forms (nthNat row 1) := by
  have hmain : ∀ (p1 : ℕ), ∀ row ∈ fEqR, nthNat row 0 = p1 →
      decodeForm terms forms p1 = decodeForm terms forms (nthNat row 1) := by
    intro p1
    induction p1 using Nat.strong_induction_on with
    | ind p1 ih =>
      intro row hmem hp1
      have hr := list_all_of_eq_true hchk row hmem
      simp only [hp1, Bool.and_eq_true, decide_eq_true_eq] at hr
      by_cases h0 : nthNat (nthList forms p1) 0 = 0
      · simp only [h0, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hr
        rw [decodeForm_falsum h0, decodeForm_falsum hr.2.2]
      · simp only [h0, decide_false, Bool.false_eq_true, ite_false] at hr
        by_cases h1 : nthNat (nthList forms p1) 0 = 1
        · simp only [h1, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hr
          rw [decodeForm_equal h1, decodeForm_equal hr.2.1.1.2]
          have he1 := checkTEqR_sound ht_chk hte _ (memRow_iff.mp hr.2.1.2)
          have he2 := checkTEqR_sound ht_chk hte _ (memRow_iff.mp hr.2.2)
          simp only [nthNat_cons_zero, nthNat_cons_succ] at he1 he2
          rw [he1, he2]
        · simp only [h1, decide_false, Bool.false_eq_true, ite_false] at hr
          by_cases h2 : nthNat (nthList forms p1) 0 = 2
          · simp only [h2, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hr
            rw [decodeForm_rel h2, decodeForm_rel hr.2.1.1.1.2, hr.2.1.1.2]
            congr 1
            apply List.ext_getElem
            · simp only [List.length_map, hr.2.1.2]
            · intro j hj1 hj2
              simp only [List.getElem_map]
              have hj1' : j < ((nthList forms p1).drop 2).length := by simpa using hj1
              have hj2' : j < ((nthList forms (nthNat row 1)).drop 2).length := by simpa using hj2
              have hrm := list_all_of_eq_true hr.2.2 _ (mem_zip_of_getElem _ _ j hj1' hj2')
              simpa only [nthNat_cons_zero, nthNat_cons_succ] using checkTEqR_sound ht_chk hte _ (memRow_iff.mp hrm)
          · simp only [h2, decide_false, Bool.false_eq_true, ite_false] at hr
            by_cases h3 : nthNat (nthList forms p1) 0 = 3
            · simp only [h3, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hr
              have h3' : nthNat (nthList forms (nthNat row 1)) 0 = 3 := hr.2.1.1.1.1.2
              have ha1 : nthNat (nthList forms p1) 1 < p1 := hr.2.1.1.1.2
              have ha2 : nthNat (nthList forms p1) 2 < p1 := hr.2.1.1.2
              have hp2_lt : nthNat row 1 < forms.length := nthList_lt_of_head_pos (by omega)
              obtain ⟨hb1, hb2⟩ : nthNat (nthList forms (nthNat row 1)) 1 < nthNat row 1 ∧
                                   nthNat (nthList forms (nthNat row 1)) 2 < nthNat row 1 := by
                rcases checkForms_node_spec hf_chk hp2_lt with h | h | h | h | h
                · omega
                · omega
                · omega
                · exact ⟨h.2.2.1, h.2.2.2.1⟩
                · omega
              rw [decodeForm_imp h3 ha1 ha2, decodeForm_imp h3' hb1 hb2]
              have he1 := ih _ ha1 _ (memRow_iff.mp hr.2.1.2) rfl
              have he2 := ih _ ha2 _ (memRow_iff.mp hr.2.2) rfl
              simp only [nthNat_cons_zero, nthNat_cons_succ] at he1 he2
              rw [he1, he2]
            · simp only [h3, decide_false, Bool.false_eq_true, ite_false] at hr
              by_cases h4 : nthNat (nthList forms p1) 0 = 4
              · simp only [h4, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hr
                rcases hr with ⟨_, ⟨⟨⟨⟨_, _⟩, h4'⟩, hname⟩, ha2⟩, he2b⟩
                have hp2_lt : nthNat row 1 < forms.length := nthList_lt_of_head_pos (by omega)
                have hb2 : nthNat (nthList forms (nthNat row 1)) 2 < nthNat row 1 := by
                  rcases checkForms_node_spec hf_chk hp2_lt with h | h | h | h | h
                  · omega
                  · omega
                  · omega
                  · omega
                  · exact h.2.2.1
                rw [decodeForm_all h4 ha2, decodeForm_all h4' hb2, hname]
                have he2 := ih _ ha2 _ (memRow_iff.mp he2b) rfl
                simp only [nthNat_cons_zero, nthNat_cons_succ] at he2
                rw [he2]
              · simp [h4] at hr
  intro row hmem
  exact hmain (nthNat row 0) row hmem rfl

lemma checkHyps_sound {L : FirstOrder.Language.{0, 0}}
    {T : L.Theory}
    {funList : List (Σ k, L.Functions k)} {relList : List (Σ k, L.Relations k)}
    {fId : (k : ℕ) → L.Functions k → ℕ} {rId : (k : ℕ) → L.Relations k → ℕ}
    {c_T : Nat.Partrec.Code}
    (hc_T : ∀ code : List ℕ,
      (∃ k, (Nat.Partrec.Code.evaln k c_T (Encodable.encode code)).isSome) ↔
        ∃ φ ∈ T, sentenceCode fId rId φ = code)
    {terms tCodes forms fCodes : List (List ℕ)} {tDepths fDepths : List ℕ}
    {hyps : List (List ℕ)}
    (ht_chk : checkTerms (mkSymTbl funList fId (symIdx funList)) terms tCodes tDepths = true)
    (hf_chk : checkForms (mkSymTbl relList rId (symIdx relList)) terms tCodes forms fCodes tDepths fDepths = true)
    (hh_chk : checkHyps c_T fCodes hyps fDepths = true)
    (h_inj : ∀ φ ψ : L.Sentence, sentenceCode fId rId φ = sentenceCode fId rId ψ → φ = ψ) :
    ∀ row ∈ hyps,
      decodeForm terms forms (nthNat row 0) ∈ bfToFForm funList relList '' T := by
  intro row hmem
  have hr := list_all_of_eq_true hh_chk row hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
  have hf_len : forms.length = fCodes.length := by
    unfold checkForms at hf_chk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hf_chk
    exact hf_chk.1.1
  have hfi_lt : nthNat row 0 < forms.length := by omega
  obtain ⟨φ, hφ_ft, hφ_code⟩ := checkForms_scoped_sound ht_chk hf_chk _ hfi_lt 0 hr.1.2
  have hre : ∃ k, (Nat.Partrec.Code.evaln k c_T (Encodable.encode (nthList fCodes (nthNat row 0)))).isSome :=
    ⟨nthNat row 1, hr.2⟩
  obtain ⟨ψ, hψT, hψ_code⟩ := (hc_T _).mp hre
  have hEq : ψ = φ := h_inj ψ φ (hψ_code.trans hφ_code)
  subst hEq
  exact ⟨ψ, hψT, hφ_ft.symm⟩

lemma checkProofLines_sound {Γ : Set FForm}
    {funTbl relTbl terms tCodes forms fCodes : List (List ℕ)}
    {tDepths fDepths : List ℕ}
    {hasVarR tSubstR isFreeR freeForR fSubstR tEqR fEqR hyps proofJust : List (List ℕ)}
    {proofLines : List ℕ}
    (hΓ : ∀ q ∈ Γ, q.isSent)
    (ht_chk : checkTerms funTbl terms tCodes tDepths = true)
    (hf_chk : checkForms relTbl terms tCodes forms fCodes tDepths fDepths = true)
    (hhv : checkHasVarR terms hasVarR = true)
    (hts : checkTSubstR terms tSubstR = true)
    (hif : checkIsFreeR forms hasVarR isFreeR = true)
    (hff : checkFreeForR forms hasVarR isFreeR freeForR = true)
    (hfs : checkFSubstR forms tSubstR fSubstR = true)
    (hte : checkTEqR terms tEqR = true)
    (hfe : checkFEqR forms tEqR fEqR = true)
    (hhyp : ∀ row ∈ hyps, decodeForm terms forms (nthNat row 0) ∈ Γ)
    (hpl : checkProofLines forms isFreeR freeForR fSubstR hyps proofJust proofLines fEqR = true) :
    ∀ i < proofLines.length, Prov Γ (decodeForm terms forms (nthNat proofLines i)) := by
  unfold checkProofLines at hpl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpl
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have hi' := list_all_of_eq_true hpl.2 i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hi'
    have hline_lt : nthNat proofLines i < forms.length := hi'.1
    have hstep := hi'.2
    have hnode_lt : nthNat (nthList forms (nthNat proofLines i)) 0 = 3 →
        nthNat (nthList forms (nthNat proofLines i)) 1 < nthNat proofLines i ∧
        nthNat (nthList forms (nthNat proofLines i)) 2 < nthNat proofLines i := fun h => by
      rcases checkForms_node_spec hf_chk hline_lt with hs | hs | hs | hs | hs
      · omega
      · omega
      · omega
      · exact ⟨hs.2.2.1, hs.2.2.2.1⟩
      · omega
    have hnode_lt_all : nthNat (nthList forms (nthNat proofLines i)) 0 = 4 →
        nthNat (nthList forms (nthNat proofLines i)) 2 < nthNat proofLines i := fun h => by
      rcases checkForms_node_spec hf_chk hline_lt with hs | hs | hs | hs | hs
      · omega
      · omega
      · omega
      · omega
      · exact hs.2.2.1
    have hsub_lt : ∀ {k : ℕ}, k < forms.length →
        nthNat (nthList forms k) 0 = 3 →
        nthNat (nthList forms k) 1 < k ∧ nthNat (nthList forms k) 2 < k := by
      intro k hk htag
      rcases checkForms_node_spec hf_chk hk with hs | hs | hs | hs | hs
      · omega
      · omega
      · omega
      · exact ⟨hs.2.2.1, hs.2.2.2.1⟩
      · omega
    have hsub_lt_all : ∀ {k : ℕ}, k < forms.length →
        nthNat (nthList forms k) 0 = 4 →
        nthNat (nthList forms k) 2 < k := by
      intro k hk htag
      rcases checkForms_node_spec hf_chk hk with hs | hs | hs | hs | hs
      · omega
      · omega
      · omega
      · omega
      · exact hs.2.2.1
    by_cases j0 : nthNat (nthList proofJust i) 0 = 0
    · -- hyp
      simp only [j0, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hstep
      obtain ⟨r, hrmem, hrcond⟩ := list_any_of_eq_true hstep.2
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hrcond
      rcases hrcond with heq | hfeq
      · exact Prov.hyp (by rw [← heq]; exact hhyp r hrmem)
      · have heq := checkFEqR_sound ht_chk hf_chk hte hfe _ (memRow_iff.mp hfeq)
        simp only [nthNat_cons_zero, nthNat_cons_succ] at heq
        exact Prov.hyp (by rw [← heq]; exact hhyp r hrmem)
    · simp only [j0, decide_false, Bool.false_eq_true, ite_false] at hstep
      by_cases j1 : nthNat (nthList proofJust i) 0 = 1
      · -- propK
        simp only [j1, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hstep
        have hn0 : nthNat (nthList forms (nthNat proofLines i)) 0 = 3 := hstep.1.1.1.1.1.2
        have hn1 : nthNat (nthList forms (nthNat proofLines i)) 1 = nthNat (nthList proofJust i) 1 := hstep.1.1.1.1.2
        have ⟨ha1, ha2⟩ := hnode_lt hn0
        have hm1_0 : nthNat (nthList forms (nthNat (nthList forms (nthNat proofLines i)) 2)) 0 = 3 := hstep.1.1.2
        have hm1_1 := hstep.1.2
        have hm1_2 := hstep.2
        have ⟨hb1, hb2⟩ := hsub_lt (lt_trans ha2 hline_lt) hm1_0
        rw [decodeForm_imp hn0 ha1 ha2, decodeForm_imp hm1_0 hb1 hb2, hn1, hm1_1, hm1_2]
        exact Prov.ax (IsAxiom.propK _ _)
      · simp only [j1, decide_false, Bool.false_eq_true, ite_false] at hstep
        by_cases j2 : nthNat (nthList proofJust i) 0 = 2
        · -- propS
          simp only [j2, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hstep
          have hn0 : nthNat (nthList forms (nthNat proofLines i)) 0 = 3 :=
            hstep.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
          have ⟨ha1, ha2⟩ := hnode_lt hn0
          have hl0 : nthNat (nthList forms (nthNat (nthList forms (nthNat proofLines i)) 1)) 0 = 3 :=
            hstep.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
          have hl1 := hstep.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
          have ⟨hl_a1, hl_a2⟩ := hsub_lt (lt_trans ha1 hline_lt) hl0
          have hl2_0 : nthNat (nthList forms (nthNat (nthList forms (nthNat (nthList forms (nthNat proofLines i)) 1)) 2)) 0 = 3 :=
            hstep.1.1.1.1.1.1.1.1.1.1.1.1.2
          have hl2_1 := hstep.1.1.1.1.1.1.1.1.1.1.1.2
          have hl2_2 := hstep.1.1.1.1.1.1.1.1.1.1.2
          have ⟨hl2_a1, hl2_a2⟩ := hsub_lt (lt_trans hl_a2 (lt_trans ha1 hline_lt)) hl2_0
          have hr0 : nthNat (nthList forms (nthNat (nthList forms (nthNat proofLines i)) 2)) 0 = 3 :=
            hstep.1.1.1.1.1.1.1.1.2
          have ⟨hr_a1, hr_a2⟩ := hsub_lt (lt_trans ha2 hline_lt) hr0
          have hr1_0 : nthNat (nthList forms (nthNat (nthList forms (nthNat (nthList forms (nthNat proofLines i)) 2)) 1)) 0 = 3 :=
            hstep.1.1.1.1.1.1.2
          have hr1_1 := hstep.1.1.1.1.1.2
          have hr1_2 := hstep.1.1.1.1.2
          have ⟨hr1_a1, hr1_a2⟩ := hsub_lt (lt_trans hr_a1 (lt_trans ha2 hline_lt)) hr1_0
          have hr2_0 : nthNat (nthList forms (nthNat (nthList forms (nthNat (nthList forms (nthNat proofLines i)) 2)) 2)) 0 = 3 :=
            hstep.1.1.2
          have hr2_1 := hstep.1.2
          have hr2_2 := hstep.2
          have ⟨hr2_a1, hr2_a2⟩ := hsub_lt (lt_trans hr_a2 (lt_trans ha2 hline_lt)) hr2_0
          rw [decodeForm_imp hn0 ha1 ha2,
              decodeForm_imp hl0 hl_a1 hl_a2, decodeForm_imp hl2_0 hl2_a1 hl2_a2,
              decodeForm_imp hr0 hr_a1 hr_a2, decodeForm_imp hr1_0 hr1_a1 hr1_a2,
              decodeForm_imp hr2_0 hr2_a1 hr2_a2,
              hl1, hl2_1, hl2_2, hr1_1, hr1_2, hr2_1, hr2_2]
          exact Prov.ax (IsAxiom.propS _ _ _)
        · simp only [j2, decide_false, Bool.false_eq_true, ite_false] at hstep
          by_cases j3 : nthNat (nthList proofJust i) 0 = 3
          · -- dne
            simp only [j3, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hstep
            rcases hstep with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hn0⟩, hn2⟩, _⟩, hnnp0⟩, _⟩, hnp0⟩, hnp1⟩, _⟩, hbot1⟩, _⟩, hbot2⟩
            have ⟨ha1, ha2⟩ := hnode_lt hn0
            have ⟨hb1, hb2⟩ := hsub_lt (lt_trans ha1 hline_lt) hnnp0
            have ⟨hc1, hc2⟩ := hsub_lt (lt_trans hb1 (lt_trans ha1 hline_lt)) hnp0
            rw [decodeForm_imp hn0 ha1 ha2, decodeForm_imp hnnp0 hb1 hb2,
                decodeForm_imp hnp0 hc1 hc2,
                decodeForm_falsum hbot1, decodeForm_falsum hbot2, hn2, hnp1]
            exact Prov.ax (IsAxiom.dne _)
          · simp only [j3, decide_false, Bool.false_eq_true, ite_false] at hstep
            by_cases j4 : nthNat (nthList proofJust i) 0 = 4
            · -- allElim
              simp only [j4, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hstep
              have hn0 : nthNat (nthList forms (nthNat proofLines i)) 0 = 3 := hstep.1.1.1.1.1.1.2
              have ⟨ha1, ha2⟩ := hnode_lt hn0
              have hl0 : nthNat (nthList forms (nthNat (nthList forms (nthNat proofLines i)) 1)) 0 = 4 := hstep.1.1.1.1.2
              have hl1 := hstep.1.1.1.2
              have hl2 := hstep.1.1.2
              have hb2 := hsub_lt_all (lt_trans ha1 hline_lt) hl0
              have hfree := checkFreeForR_sound hhv hif hff _ (memRow_iff.mp hstep.1.2)
              have hsub := checkFSubstR_sound ht_chk hf_chk hts hfs _ (memRow_iff.mp hstep.2)
              simp only [nthNat_cons_zero, nthNat_cons_succ] at hfree hsub
              rw [decodeForm_imp hn0 ha1 ha2, decodeForm_all hl0 hb2, hl1, hl2, ← hsub]
              exact Prov.ax (IsAxiom.allElim _ _ _ hfree)
            · simp only [j4, decide_false, Bool.false_eq_true, ite_false] at hstep
              by_cases j5 : nthNat (nthList proofJust i) 0 = 5
              · -- allDist
                simp only [j5, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hstep
                have hn0 : nthNat (nthList forms (nthNat proofLines i)) 0 = 3 :=
                  hstep.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
                have ⟨ha1, ha2⟩ := hnode_lt hn0
                have hl0 : nthNat (nthList forms (nthNat (nthList forms (nthNat proofLines i)) 1)) 0 = 4 :=
                  hstep.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
                have hl1 := hstep.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
                have hl_b2 := hsub_lt_all (lt_trans ha1 hline_lt) hl0
                have hiPQ0 : nthNat (nthList forms (nthNat (nthList forms (nthNat (nthList forms (nthNat proofLines i)) 1)) 2)) 0 = 3 :=
                  hstep.1.1.1.1.1.1.1.1.1.1.1.1.2
                have hiPQ1 := hstep.1.1.1.1.1.1.1.1.1.1.1.2
                have hiPQ2 := hstep.1.1.1.1.1.1.1.1.1.1.2
                have ⟨hc1, hc2⟩ := hsub_lt (lt_trans hl_b2 (lt_trans ha1 hline_lt)) hiPQ0
                have hr0 : nthNat (nthList forms (nthNat (nthList forms (nthNat proofLines i)) 2)) 0 = 3 :=
                  hstep.1.1.1.1.1.1.1.1.2
                have ⟨hd1, hd2⟩ := hsub_lt (lt_trans ha2 hline_lt) hr0
                have haP0 : nthNat (nthList forms (nthNat (nthList forms (nthNat (nthList forms (nthNat proofLines i)) 2)) 1)) 0 = 4 :=
                  hstep.1.1.1.1.1.1.2
                have haP1 := hstep.1.1.1.1.1.2
                have haP2 := hstep.1.1.1.1.2
                have he2 := hsub_lt_all (lt_trans hd1 (lt_trans ha2 hline_lt)) haP0
                have haQ0 : nthNat (nthList forms (nthNat (nthList forms (nthNat (nthList forms (nthNat proofLines i)) 2)) 2)) 0 = 4 :=
                  hstep.1.1.2
                have haQ1 := hstep.1.2
                have haQ2 := hstep.2
                have hf2 := hsub_lt_all (lt_trans hd2 (lt_trans ha2 hline_lt)) haQ0
                rw [decodeForm_imp hn0 ha1 ha2, decodeForm_all hl0 hl_b2,
                    decodeForm_imp hiPQ0 hc1 hc2, decodeForm_imp hr0 hd1 hd2,
                    decodeForm_all haP0 he2, decodeForm_all haQ0 hf2,
                    hl1, hiPQ1, hiPQ2, haP1, haP2, haQ1, haQ2]
                exact Prov.ax (IsAxiom.allDist _ _ _)
              · simp only [j5, decide_false, Bool.false_eq_true, ite_false] at hstep
                by_cases j6 : nthNat (nthList proofJust i) 0 = 6
                · -- allVac
                  simp only [j6, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hstep
                  have hn0 : nthNat (nthList forms (nthNat proofLines i)) 0 = 3 := hstep.1.1.1.1.1.1.2
                  have hn1 := hstep.1.1.1.1.1.2
                  have ⟨ha1, ha2⟩ := hnode_lt hn0
                  have hr0 : nthNat (nthList forms (nthNat (nthList forms (nthNat proofLines i)) 2)) 0 = 4 := hstep.1.1.1.2
                  have hr1 := hstep.1.1.2
                  have hr2 := hstep.1.2
                  have hb2 := hsub_lt_all (lt_trans ha2 hline_lt) hr0
                  have hfree := checkIsFreeR_sound hhv hif _ (memRow_iff.mp hstep.2)
                  simp only [nthNat_cons_zero, nthNat_cons_succ] at hfree
                  rw [decodeForm_imp hn0 ha1 ha2, decodeForm_all hr0 hb2, hn1, hr1, hr2]
                  exact Prov.ax (IsAxiom.allVac _ _ hfree)
                · simp only [j6, decide_false, Bool.false_eq_true, ite_false] at hstep
                  by_cases j7 : nthNat (nthList proofJust i) 0 = 7
                  · -- eqRefl
                    simp only [j7, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hstep
                    rw [decodeForm_equal hstep.1.1.2, hstep.1.2, hstep.2]
                    exact Prov.ax (IsAxiom.eqRefl _)
                  · simp only [j7, decide_false, Bool.false_eq_true, ite_false] at hstep
                    by_cases j8 : nthNat (nthList proofJust i) 0 = 8
                    · -- eqSubst
                      simp only [j8, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hstep
                      have hn0 : nthNat (nthList forms (nthNat proofLines i)) 0 = 3 :=
                        hstep.1.1.1.1.1.1.1.1.1.1.2
                      have ⟨ha1, ha2⟩ := hnode_lt hn0
                      have heq0 : nthNat (nthList forms (nthNat (nthList forms (nthNat proofLines i)) 1)) 0 = 1 :=
                        hstep.1.1.1.1.1.1.1.1.2
                      have heq1 := hstep.1.1.1.1.1.1.1.2
                      have heq2 := hstep.1.1.1.1.1.1.2
                      have hr0 : nthNat (nthList forms (nthNat (nthList forms (nthNat proofLines i)) 2)) 0 = 3 :=
                        hstep.1.1.1.1.2
                      have ⟨hd1, hd2⟩ := hsub_lt (lt_trans ha2 hline_lt) hr0
                      have hff1 := checkFreeForR_sound hhv hif hff _ (memRow_iff.mp hstep.1.1.1.2)
                      have hff2 := checkFreeForR_sound hhv hif hff _ (memRow_iff.mp hstep.1.1.2)
                      have hfs1 := checkFSubstR_sound ht_chk hf_chk hts hfs _ (memRow_iff.mp hstep.1.2)
                      have hfs2 := checkFSubstR_sound ht_chk hf_chk hts hfs _ (memRow_iff.mp hstep.2)
                      simp only [nthNat_cons_zero, nthNat_cons_succ] at hff1 hff2 hfs1 hfs2
                      rw [decodeForm_imp hn0 ha1 ha2, decodeForm_equal heq0, decodeForm_imp hr0 hd1 hd2,
                          heq1, heq2, ← hfs1, ← hfs2]
                      exact Prov.ax (IsAxiom.eqSubst _ _ _ _ hff1 hff2)
                    · simp only [j8, decide_false, Bool.false_eq_true, ite_false] at hstep
                      by_cases j9 : nthNat (nthList proofJust i) 0 = 9
                      · -- mp
                        simp only [j9, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hstep
                        have hi1 : nthNat (nthList proofJust i) 1 < i := hstep.1.1.1.1.1.2
                        have hi2 : nthNat (nthList proofJust i) 2 < i := hstep.1.1.1.1.2
                        have hp1 := ih _ hi1 (lt_trans hi1 hi)
                        have hp2 := ih _ hi2 (lt_trans hi2 hi)
                        have himp0 : nthNat (nthList forms (nthNat proofLines (nthNat (nthList proofJust i) 1))) 0 = 3 :=
                          hstep.1.1.2
                        have hi1_lt : nthNat proofLines (nthNat (nthList proofJust i) 1) < forms.length := by
                          have := list_all_of_eq_true hpl.2 _ (List.mem_range.mpr (lt_trans hi1 hi))
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at this
                          exact this.1
                        have ⟨hb1, hb2⟩ := hsub_lt hi1_lt himp0
                        rw [decodeForm_imp himp0 hb1 hb2, hstep.1.2, hstep.2] at hp1
                        exact Prov.mp hp1 hp2
                      · simp only [j9, decide_false, Bool.false_eq_true, ite_false] at hstep
                        by_cases j10 : nthNat (nthList proofJust i) 0 = 10
                        · -- gen
                          simp only [j10, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hstep
                          have hi1 : nthNat (nthList proofJust i) 2 < i := hstep.1.1.1.1.2
                          have hp1 := ih _ hi1 (lt_trans hi1 hi)
                          have hn0 : nthNat (nthList forms (nthNat proofLines i)) 0 = 4 := hstep.1.1.2
                          have ha2 := hnode_lt_all hn0
                          rw [decodeForm_all hn0 ha2, hstep.1.2, hstep.2]
                          exact Prov.gen (fun q hq => hΓ q hq _) hp1
                        · simp [j10] at hstep

theorem checkAllW_sound {L : FirstOrder.Language.{0, 0}}
    {T : L.Theory}
    {funList : List (Σ k, L.Functions k)} {relList : List (Σ k, L.Relations k)}
    {fId : (k : ℕ) → L.Functions k → ℕ} {rId : (k : ℕ) → L.Relations k → ℕ}
    {c_T : Nat.Partrec.Code}
    (hc_T : ∀ code : List ℕ,
      (∃ k, (Nat.Partrec.Code.evaln k c_T (Encodable.encode code)).isSome) ↔
        ∃ φ ∈ T, sentenceCode fId rId φ = code)
    (h_inj : ∀ φ ψ : L.Sentence, sentenceCode fId rId φ = sentenceCode fId rId ψ → φ = ψ)
    (target : List ℕ) (w : Witness)
    (h : checkAllW c_T (mkSymTbl funList fId (symIdx funList))
           (mkSymTbl relList rId (symIdx relList)) target w = true) :
    ∃ φ : L.Sentence, sentenceCode fId rId φ = target ∧ Prov (bfToFForm funList relList '' T) (bfToFForm funList relList φ) := by
  unfold checkAllW checkAll at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h7a⟩, h7b⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩
  have hΓ : ∀ q ∈ bfToFForm funList relList '' T, q.isSent := by
    rintro _ ⟨ψ, _, rfl⟩
    exact bfToFForm_isSent funList relList ψ
  have hhyp := checkHyps_sound hc_T h1 h2 h8 h_inj
  have hlines := checkProofLines_sound hΓ h1 h2 h3 h4 h5 h6 h7 h7a h7b hhyp h9
  obtain ⟨φ, hφ_ft, hφ_code⟩ := checkForms_scoped_sound h1 h2 w.2.2.2.2.2.2.2.2.2.2.2 h10 0 h11
  refine ⟨φ, hφ_code.symm.trans h12, ?_⟩
  rw [← hφ_ft]
  obtain ⟨l, hlmem, hlcond⟩ := list_any_of_eq_true h13
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hlmem
  have hp : Prov (bfToFForm funList relList '' T) (decodeForm w.1.1 w.2.1.1 (nthNat w.2.2.2.2.2.2.2.2.2.2.1 i)) :=
    hlines i hi
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hlcond
  have hl_eq : nthNat w.2.2.2.2.2.2.2.2.2.2.1 i = w.2.2.2.2.2.2.2.2.2.2.1[i] := by
    simp [nthNat, List.getElem?_eq_getElem hi]
  rw [hl_eq] at hp
  rcases hlcond with heq | hfeq
  · rw [← heq]; exact hp
  · have heq := checkFEqR_sound h1 h2 h7a h7b _ (memRow_iff.mp hfeq)
    simp only [nthNat_cons_zero, nthNat_cons_succ] at heq
    rw [heq]; exact hp

end H1Bridge


-- ===== H1_complete.lean =====
-- ===== H1Complete: sentenceCode_injective + Pool builder + checkAllW_complete + OMA.solution =====
namespace H1Bridge

open FirstOrder FirstOrder.Language OMA.S_mo_483443 H1Proof H1Comp H1Valid

-- ---------------------------------------------------------------------------
-- 4. Injectivity of termCode and sentenceCode
-- ---------------------------------------------------------------------------

lemma termCode_prefix_inj {L : FirstOrder.Language.{0, 0}}
    {fId : (k : ℕ) → L.Functions k → ℕ}
    (hf : ∀ k, Function.Injective (fId k))
    {d : ℕ} :
    ∀ (t₁ t₂ : L.Term (Empty ⊕ Fin d)) (r₁ r₂ : List ℕ),
      termCode fId (Sum.elim Empty.elim Fin.val) t₁ ++ r₁ =
      termCode fId (Sum.elim Empty.elim Fin.val) t₂ ++ r₂ →
      t₁ = t₂ ∧ r₁ = r₂ := by
  intro t₁
  induction t₁ with
  | var x₁ =>
      intro t₂ r₁ r₂ h
      cases x₁ with
      | inl e => exact Empty.elim e
      | inr i₁ =>
          cases t₂ with
          | var x₂ =>
              cases x₂ with
              | inl e => exact Empty.elim e
              | inr i₂ =>
                  simp only [termCode, List.cons_append, List.nil_append, List.cons.injEq] at h
                  have : i₁ = i₂ := Fin.ext h.2.1
                  exact ⟨by rw [this], h.2.2⟩
          | func f₂ a₂ =>
              simp [termCode] at h
  | func f₁ a₁ ih₁ =>
      rename_i k₁
      intro t₂ r₁ r₂ h
      cases t₂ with
      | var x₂ => simp [termCode] at h
      | func f₂ a₂ =>
          rename_i k₂
          simp only [termCode, List.cons_append, List.nil_append, List.cons.injEq] at h
          rcases h with ⟨_, hk, hf_eq, hrest⟩
          subst hk
          have hfeq : f₁ = f₂ := hf k₁ hf_eq
          subst hfeq
          have hlist : ∀ (m : ℕ) (u₁ u₂ : Fin m → L.Term (Empty ⊕ Fin d)) (s₁ s₂ : List ℕ),
              (∀ i, ∀ t₂ s₁ s₂,
                termCode fId (Sum.elim Empty.elim Fin.val) (u₁ i) ++ s₁ =
                termCode fId (Sum.elim Empty.elim Fin.val) t₂ ++ s₂ →
                u₁ i = t₂ ∧ s₁ = s₂) →
              (List.ofFn fun i => termCode fId (Sum.elim Empty.elim Fin.val) (u₁ i)).flatten ++ s₁ =
              (List.ofFn fun i => termCode fId (Sum.elim Empty.elim Fin.val) (u₂ i)).flatten ++ s₂ →
              (∀ i, u₁ i = u₂ i) ∧ s₁ = s₂ := by
            intro m
            induction m with
            | zero =>
                intro u₁ u₂ s₁ s₂ _ hl
                exact ⟨fun i => Fin.elim0 i, by simpa using hl⟩
            | succ m ihm =>
                intro u₁ u₂ s₁ s₂ hih hl
                rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.flatten_cons,
                    List.append_assoc, List.append_assoc] at hl
                obtain ⟨h0, htail⟩ := hih 0 (u₂ 0) _ _ hl
                obtain ⟨ht, hs⟩ := ihm (fun i => u₁ i.succ) (fun i => u₂ i.succ) s₁ s₂
                  (fun i => hih i.succ) htail
                refine ⟨fun i => Fin.cases h0 ht i, hs⟩
          obtain ⟨haeq, hreq⟩ := hlist k₁ a₁ a₂ r₁ r₂ ih₁ hrest
          exact ⟨by congr 1; exact funext haeq, hreq⟩

lemma sentenceCode_prefix_inj {L : FirstOrder.Language.{0, 0}}
    {fId : (k : ℕ) → L.Functions k → ℕ} {rId : (k : ℕ) → L.Relations k → ℕ}
    (hf : ∀ k, Function.Injective (fId k)) (hr : ∀ k, Function.Injective (rId k))
    {d : ℕ} :
    ∀ (φ₁ φ₂ : L.BoundedFormula Empty d) (r₁ r₂ : List ℕ),
      sentenceCode fId rId φ₁ ++ r₁ = sentenceCode fId rId φ₂ ++ r₂ →
      φ₁ = φ₂ ∧ r₁ = r₂ := by
  intro φ₁
  induction φ₁ with
  | falsum =>
      intro φ₂ r₁ r₂ h
      cases φ₂ <;> simp [sentenceCode] at h
      exact ⟨rfl, h⟩
  | equal l₁ t₁ =>
      intro φ₂ r₁ r₂ h
      cases φ₂ <;> simp [sentenceCode] at h
      rename_i l₂ t₂
      obtain ⟨hl, h'⟩ := termCode_prefix_inj hf l₁ l₂ _ _ h
      obtain ⟨ht, hr'⟩ := termCode_prefix_inj hf t₁ t₂ _ _ h'
      exact ⟨by rw [hl, ht], hr'⟩
  | rel rel₁ a₁ =>
      rename_i d' k₁
      intro φ₂ r₁ r₂ h
      cases φ₂ <;> simp [sentenceCode] at h
      rename_i k₂ rel₂ a₂
      rcases h with ⟨hk, hrel, hrest⟩
      subst hk
      have hreq : rel₁ = rel₂ := hr k₁ hrel
      subst hreq
      have hlist : ∀ (m : ℕ) (u₁ u₂ : Fin m → L.Term (Empty ⊕ Fin d')) (s₁ s₂ : List ℕ),
          (List.ofFn fun i => termCode fId (Sum.elim Empty.elim Fin.val) (u₁ i)).flatten ++ s₁ =
          (List.ofFn fun i => termCode fId (Sum.elim Empty.elim Fin.val) (u₂ i)).flatten ++ s₂ →
          (∀ i, u₁ i = u₂ i) ∧ s₁ = s₂ := by
        intro m
        induction m with
        | zero => intro u₁ u₂ s₁ s₂ hl; exact ⟨fun i => Fin.elim0 i, by simpa using hl⟩
        | succ m ihm =>
            intro u₁ u₂ s₁ s₂ hl
            rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.flatten_cons,
                List.append_assoc, List.append_assoc] at hl
            obtain ⟨h0, htail⟩ := termCode_prefix_inj hf (u₁ 0) (u₂ 0) _ _ hl
            obtain ⟨ht, hs⟩ := ihm (fun i => u₁ i.succ) (fun i => u₂ i.succ) s₁ s₂ htail
            exact ⟨fun i => Fin.cases h0 ht i, hs⟩
      obtain ⟨haeq, hrest'⟩ := hlist k₁ a₁ a₂ r₁ r₂ hrest
      exact ⟨by congr 1; exact funext haeq, hrest'⟩
  | imp φ₁ ψ₁ ihφ ihψ =>
      intro φ₂ r₁ r₂ h
      cases φ₂ <;> simp [sentenceCode] at h
      rename_i φ₂' ψ₂'
      obtain ⟨h1, h'⟩ := ihφ φ₂' _ _ h
      obtain ⟨h2, hr'⟩ := ihψ ψ₂' _ _ h'
      exact ⟨by rw [h1, h2], hr'⟩
  | all φ₁ ih =>
      intro φ₂ r₁ r₂ h
      cases φ₂ <;> simp [sentenceCode] at h
      rename_i φ₂'
      obtain ⟨h1, hr'⟩ := ih φ₂' r₁ r₂ h
      exact ⟨by rw [h1], hr'⟩

lemma sentenceCode_injective {L : FirstOrder.Language.{0, 0}}
    {fId : (k : ℕ) → L.Functions k → ℕ} {rId : (k : ℕ) → L.Relations k → ℕ}
    (hf : ∀ k, Function.Injective (fId k)) (hr : ∀ k, Function.Injective (rId k)) :
    ∀ φ₁ φ₂ : L.Sentence, sentenceCode fId rId φ₁ = sentenceCode fId rId φ₂ → φ₁ = φ₂ := by
  intro φ₁ φ₂ h
  exact (sentenceCode_prefix_inj hf hr φ₁ φ₂ [] [] (by simpa using h)).1

-- ---------------------------------------------------------------------------
-- 5. Append/monotonicity lemmas for Pool construction
-- ---------------------------------------------------------------------------

lemma nthList_append_left {l₁ l₂ : List (List ℕ)} {i : ℕ} (hi : i < l₁.length) :
    nthList (l₁ ++ l₂) i = nthList l₁ i := by
  simp [nthList, List.getElem?_append_left hi]

lemma nthNat_append_left {l₁ l₂ : List ℕ} {i : ℕ} (hi : i < l₁.length) :
    nthNat (l₁ ++ l₂) i = nthNat l₁ i := by
  simp [nthNat, List.getElem?_append_left hi]

lemma gatherCodes_append_left {tCodes extra : List (List ℕ)} {args : List ℕ}
    (h : ∀ a ∈ args, a < tCodes.length) :
    gatherCodes (tCodes ++ extra) args = gatherCodes tCodes args := by
  rw [gatherCodes_eq_flatten_map, gatherCodes_eq_flatten_map]
  congr 1
  apply List.map_congr_left
  intro a ha
  exact nthList_append_left (h a ha)

lemma decodeTerm_append {terms extra : List (List ℕ)} :
    ∀ (i : ℕ), i < terms.length →
      (∀ j < terms.length, ∀ a ∈ (nthList terms j).drop 2, a < j) →
      decodeTerm (terms ++ extra) i = decodeTerm terms i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi hlt
    rw [decodeTerm, decodeTerm, nthList_append_left hi]
    by_cases h0 : nthNat (nthList terms i) 0 = 0
    · simp [h0]
    · by_cases h1 : nthNat (nthList terms i) 0 = 1
      · simp only [h1, show (1 : ℕ) ≠ 0 by omega, ite_false, ite_true]
        congr 1
        apply List.map_congr_left
        intro a ha
        have hai : a < i := hlt i hi a ha
        simp only [hai, ite_true]
        exact ih a hai (lt_trans hai hi) hlt
      · by_cases h5 : nthNat (nthList terms i) 0 = 5
        · simp [h5]
        · simp [h0, h1, h5]

lemma decodeForm_append {terms tExtra forms fExtra : List (List ℕ)}
    (ht_lt : ∀ j < terms.length, ∀ a ∈ (nthList terms j).drop 2, a < j)
    (hf_tlt : ∀ j < forms.length,
      (nthNat (nthList forms j) 0 = 1 → nthNat (nthList forms j) 1 < terms.length ∧ nthNat (nthList forms j) 2 < terms.length) ∧
      (nthNat (nthList forms j) 0 = 2 → ∀ a ∈ (nthList forms j).drop 2, a < terms.length)) :
    ∀ (i : ℕ), i < forms.length →
      decodeForm (terms ++ tExtra) (forms ++ fExtra) i = decodeForm terms forms i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    conv_lhs => rw [decodeForm]
    conv_rhs => rw [decodeForm]
    simp only [nthList_append_left hi]
    by_cases h0 : nthNat (nthList forms i) 0 = 0
    · simp only [h0, ite_true]
    · by_cases h1 : nthNat (nthList forms i) 0 = 1
      · obtain ⟨ht1, ht2⟩ := (hf_tlt i hi).1 h1
        simp only [h1, show (1 : ℕ) ≠ 0 by omega, ite_false, ite_true]
        rw [decodeTerm_append _ ht1 ht_lt, decodeTerm_append _ ht2 ht_lt]
      · by_cases h2 : nthNat (nthList forms i) 0 = 2
        · simp only [h2, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ite_false, ite_true]
          congr 1
          apply List.map_congr_left
          intro a ha
          exact decodeTerm_append a ((hf_tlt i hi).2 h2 a ha) ht_lt
        · by_cases h3 : nthNat (nthList forms i) 0 = 3
          · simp only [h3, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
              show (3 : ℕ) ≠ 2 by omega, ite_false, ite_true]
            congr 1
            · by_cases hlt1 : nthNat (nthList forms i) 1 < i
              · simp [hlt1, ih _ hlt1 (lt_trans hlt1 hi)]
              · simp [hlt1]
            · by_cases hlt2 : nthNat (nthList forms i) 2 < i
              · simp [hlt2, ih _ hlt2 (lt_trans hlt2 hi)]
              · simp [hlt2]
          · by_cases h4 : nthNat (nthList forms i) 0 = 4
            · simp only [h4, show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega,
                show (4 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 3 by omega, ite_false, ite_true]
              congr 1
              by_cases hlt2 : nthNat (nthList forms i) 2 < i
              · simp [hlt2, ih _ hlt2 (lt_trans hlt2 hi)]
              · simp [hlt2]
            · simp [h0, h1, h2, h3, h4]

lemma memRow_mono {r1 r2 : List (List ℕ)} {row : List ℕ}
    (hsub : ∀ x ∈ r1, x ∈ r2) (h : memRow r1 row = true) : memRow r2 row = true :=
  memRow_iff.mpr (hsub row (memRow_iff.mp h))

lemma checkTerms_push {funTbl terms tCodes : List (List ℕ)} {tDepths : List ℕ}
    {node code : List ℕ} {d : ℕ}
    (hchk : checkTerms funTbl terms tCodes tDepths = true)
    (hnew :
      let i := terms.length
      let tag := nthNat node 0
      (tag = 0 ∧ node.length = 2 ∧
        (d ≠ 0 → nthNat node 1 < d - 1 ∧ code = [0, nthNat node 1])) ∨
      (tag = 1 ∧ 2 ≤ node.length ∧ (∀ a ∈ node.drop 2, a < i) ∧
        (d ≠ 0 → (∀ a ∈ node.drop 2, nthNat tDepths a = d) ∧
          ∃ row ∈ funTbl, row.length = 3 ∧ nthNat row 0 = (node.drop 2).length ∧
            nthNat row 2 = nthNat node 1 ∧
            code = [1, (node.drop 2).length, nthNat row 1] ++ gatherCodes tCodes (node.drop 2))) ∨
      (tag = 5 ∧ node.length = 2 ∧ d = 0)) :
    checkTerms funTbl (terms ++ [node]) (tCodes ++ [code]) (tDepths ++ [d]) = true := by
  unfold checkTerms at hchk ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_append, List.length_singleton] at hchk ⊢
  rcases hchk with ⟨⟨hl1, hl2⟩, hall⟩
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  rw [List.all_eq_true]
  intro i hi
  rw [List.mem_range] at hi
  by_cases hlt : i < terms.length
  · have hi_old := list_all_of_eq_true hall i (List.mem_range.mpr hlt)
    rw [nthList_append_left hlt, nthList_append_left (by omega : i < tCodes.length),
        nthNat_append_left (by omega : i < tDepths.length)]
    by_cases h0 : nthNat (nthList terms i) 0 = 0
    · simpa [h0] using hi_old
    · by_cases h1 : nthNat (nthList terms i) 0 = 1
      · simp only [h0, h1, show (1 : ℕ) ≠ 0 by omega, decide_false, decide_true, Bool.false_eq_true,
          ite_false, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hi_old ⊢
        refine ⟨hi_old.1, ?_⟩
        by_cases hd : nthNat tDepths i = 0
        · simp [hd]
        · simp only [hd, decide_false, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hi_old ⊢
          refine ⟨?_, ?_⟩
          · rw [List.all_eq_true]
            intro a ha
            have ha_lt : a < i := by simpa using list_all_of_eq_true hi_old.1.2 a ha
            rw [nthNat_append_left (by omega : a < tDepths.length)]
            exact list_all_of_eq_true hi_old.2.1 a ha
          · obtain ⟨row, hrmem, hrcond⟩ := list_any_of_eq_true hi_old.2.2
            rw [List.any_eq_true]
            refine ⟨row, hrmem, ?_⟩
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hrcond ⊢
            refine ⟨hrcond.1, ?_⟩
            rw [gatherCodes_append_left (fun a ha => by
              have ha_lt : a < i := by simpa using list_all_of_eq_true hi_old.1.2 a ha
              omega)]
            exact hrcond.2
      · by_cases h5 : nthNat (nthList terms i) 0 = 5
        · simpa [h0, h1, h5] using hi_old
        · simp [h0, h1, h5] at hi_old
  · have hieq : i = terms.length := by omega
    subst hieq
    have hn : nthList (terms ++ [node]) terms.length = node := by simp [nthList]
    have hc : nthList (tCodes ++ [code]) terms.length = code := by simp [nthList, hl1]
    have hd : nthNat (tDepths ++ [d]) terms.length = d := by simp [nthNat, hl2]
    rw [hn, hc, hd]
    rcases hnew with ⟨h0, hlen, hsc⟩ | ⟨h1, hlen, harg_lt, hsc⟩ | ⟨h5, hlen, hd0⟩
    · simp only [h0, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨hlen, ?_⟩
      by_cases hd0 : d = 0
      · simp [hd0]
      · simp only [hd0, decide_false, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq]
        exact hsc hd0
    · simp only [h1, show (1 : ℕ) ≠ 0 by omega, decide_false, decide_true, Bool.false_eq_true,
        ite_false, ite_true, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨hlen, by rw [List.all_eq_true]; intro a ha; simpa using harg_lt a ha⟩, ?_⟩
      by_cases hd0 : d = 0
      · simp [hd0]
      · simp only [hd0, decide_false, Bool.false_eq_true, ite_false, Bool.and_eq_true]
        obtain ⟨harg_d, row, hrmem, hrlen, hr0, hr2, hcode⟩ := hsc hd0
        refine ⟨?_, ?_⟩
        · rw [List.all_eq_true]; intro a ha
          have halt : a < terms.length := harg_lt a ha
          rw [nthNat_append_left (by omega : a < tDepths.length)]
          simpa using harg_d a ha
        · rw [List.any_eq_true]
          refine ⟨row, hrmem, ?_⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨⟨hrlen, hr0⟩, hr2⟩, ?_⟩
          rw [gatherCodes_append_left (fun a ha => by have := harg_lt a ha; omega)]
          exact hcode
    · simp [h5, hlen, hd0]

lemma checkForms_push_term {relTbl terms tCodes forms fCodes : List (List ℕ)} {tDepths fDepths : List ℕ}
    {node code : List ℕ} {d : ℕ}
    (htl1 : terms.length = tCodes.length) (htl2 : terms.length = tDepths.length)
    (hf : checkForms relTbl terms tCodes forms fCodes tDepths fDepths = true) :
    checkForms relTbl (terms ++ [node]) (tCodes ++ [code]) forms fCodes (tDepths ++ [d]) fDepths = true := by
  unfold checkForms at hf ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_append, List.length_singleton] at hf ⊢
  refine ⟨hf.1, ?_⟩
  rw [List.all_eq_true]
  intro i hi
  have hi_old := list_all_of_eq_true hf.2 i hi
  by_cases h0 : nthNat (nthList forms i) 0 = 0
  · simpa [h0] using hi_old
  · by_cases h1 : nthNat (nthList forms i) 0 = 1
    · simp only [h0, h1, show (1 : ℕ) ≠ 0 by omega, decide_false, decide_true, Bool.false_eq_true,
        ite_false, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hi_old ⊢
      have ht1 : nthNat (nthList forms i) 1 < terms.length := hi_old.1.1.2
      have ht2 : nthNat (nthList forms i) 2 < terms.length := hi_old.1.2
      refine ⟨⟨⟨hi_old.1.1.1, by omega⟩, by omega⟩, ?_⟩
      by_cases hd : nthNat fDepths i = 0
      · simp [hd]
      · simp only [hd, decide_false, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hi_old ⊢
        rw [nthNat_append_left (by omega : nthNat (nthList forms i) 1 < tDepths.length),
            nthNat_append_left (by omega : nthNat (nthList forms i) 2 < tDepths.length),
            nthList_append_left (by omega : nthNat (nthList forms i) 1 < tCodes.length),
            nthList_append_left (by omega : nthNat (nthList forms i) 2 < tCodes.length)]
        exact hi_old.2
    · by_cases h2 : nthNat (nthList forms i) 0 = 2
      · simp only [h0, h1, h2, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, decide_false, decide_true,
          Bool.false_eq_true, ite_false, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hi_old ⊢
        have harg_lt : ∀ a ∈ (nthList forms i).drop 2, a < terms.length := fun a ha => by
          simpa using list_all_of_eq_true hi_old.1.2 a ha
        refine ⟨⟨hi_old.1.1, ?_⟩, ?_⟩
        · rw [List.all_eq_true]; intro a ha
          have := harg_lt a ha; simpa using by omega
        · by_cases hd : nthNat fDepths i = 0
          · simp [hd]
          · simp only [hd, decide_false, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hi_old ⊢
            refine ⟨?_, ?_⟩
            · rw [List.all_eq_true]; intro a ha
              have := harg_lt a ha
              rw [nthNat_append_left (by omega : a < tDepths.length)]
              exact list_all_of_eq_true hi_old.2.1 a ha
            · obtain ⟨row, hrmem, hrcond⟩ := list_any_of_eq_true hi_old.2.2
              rw [List.any_eq_true]
              refine ⟨row, hrmem, ?_⟩
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hrcond ⊢
              refine ⟨hrcond.1, ?_⟩
              rw [gatherCodes_append_left (fun a ha => by have := harg_lt a ha; omega)]
              exact hrcond.2
      · by_cases h3 : nthNat (nthList forms i) 0 = 3
        · simpa [h0, h1, h2, h3] using hi_old
        · by_cases h4 : nthNat (nthList forms i) 0 = 4
          · simpa [h0, h1, h2, h3, h4] using hi_old
          · simp [h0, h1, h2, h3, h4] at hi_old

lemma checkForms_push_form {relTbl terms tCodes forms fCodes : List (List ℕ)} {tDepths fDepths : List ℕ}
    {node code : List ℕ} {d : ℕ}
    (hf : checkForms relTbl terms tCodes forms fCodes tDepths fDepths = true)
    (hnew :
      let i := forms.length
      let tag := nthNat node 0
      (tag = 0 ∧ node.length = 1 ∧ (d ≠ 0 → code = [0])) ∨
      (tag = 1 ∧ node.length = 3 ∧ nthNat node 1 < terms.length ∧ nthNat node 2 < terms.length ∧
        (d ≠ 0 → nthNat tDepths (nthNat node 1) = d ∧ nthNat tDepths (nthNat node 2) = d ∧
          code = [1] ++ nthList tCodes (nthNat node 1) ++ nthList tCodes (nthNat node 2))) ∨
      (tag = 2 ∧ 2 ≤ node.length ∧ (∀ a ∈ node.drop 2, a < terms.length) ∧
        (d ≠ 0 → (∀ a ∈ node.drop 2, nthNat tDepths a = d) ∧
          ∃ row ∈ relTbl, row.length = 3 ∧ nthNat row 0 = (node.drop 2).length ∧
            nthNat row 2 = nthNat node 1 ∧
            code = [2, (node.drop 2).length, nthNat row 1] ++ gatherCodes tCodes (node.drop 2))) ∨
      (tag = 3 ∧ node.length = 3 ∧ nthNat node 1 < i ∧ nthNat node 2 < i ∧
        (d ≠ 0 → nthNat fDepths (nthNat node 1) = d ∧ nthNat fDepths (nthNat node 2) = d ∧
          code = [3] ++ nthList fCodes (nthNat node 1) ++ nthList fCodes (nthNat node 2))) ∨
      (tag = 4 ∧ node.length = 3 ∧ nthNat node 2 < i ∧
        (d ≠ 0 → nthNat node 1 = d - 1 ∧ nthNat fDepths (nthNat node 2) = d + 1 ∧
          code = 4 :: nthList fCodes (nthNat node 2)))) :
    checkForms relTbl terms tCodes (forms ++ [node]) (fCodes ++ [code]) tDepths (fDepths ++ [d]) = true := by
  unfold checkForms at hf ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_append, List.length_singleton] at hf ⊢
  rcases hf with ⟨⟨hl1, hl2⟩, hall⟩
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  rw [List.all_eq_true]
  intro i hi
  rw [List.mem_range] at hi
  by_cases hlt : i < forms.length
  · have hi_old := list_all_of_eq_true hall i (List.mem_range.mpr hlt)
    rw [nthList_append_left hlt, nthList_append_left (by omega : i < fCodes.length),
        nthNat_append_left (by omega : i < fDepths.length)]
    by_cases h0 : nthNat (nthList forms i) 0 = 0
    · simpa [h0] using hi_old
    · by_cases h1 : nthNat (nthList forms i) 0 = 1
      · simpa [h0, h1] using hi_old
      · by_cases h2 : nthNat (nthList forms i) 0 = 2
        · simpa [h0, h1, h2] using hi_old
        · by_cases h3 : nthNat (nthList forms i) 0 = 3
          · simp only [h0, h1, h2, h3, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
              show (3 : ℕ) ≠ 2 by omega, decide_false, decide_true, Bool.false_eq_true,
              ite_false, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hi_old ⊢
            refine ⟨hi_old.1, ?_⟩
            by_cases hd : nthNat fDepths i = 0
            · simp [hd]
            · simp only [hd, decide_false, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hi_old ⊢
              rw [nthNat_append_left (by omega : nthNat (nthList forms i) 1 < fDepths.length),
                  nthNat_append_left (by omega : nthNat (nthList forms i) 2 < fDepths.length),
                  nthList_append_left (by omega : nthNat (nthList forms i) 1 < fCodes.length),
                  nthList_append_left (by omega : nthNat (nthList forms i) 2 < fCodes.length)]
              exact hi_old.2
          · by_cases h4 : nthNat (nthList forms i) 0 = 4
            · simp only [h0, h1, h2, h3, h4, show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega,
                show (4 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 3 by omega, decide_false, decide_true,
                Bool.false_eq_true, ite_false, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hi_old ⊢
              refine ⟨hi_old.1, ?_⟩
              by_cases hd : nthNat fDepths i = 0
              · simp [hd]
              · simp only [hd, decide_false, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hi_old ⊢
                rw [nthNat_append_left (by omega : nthNat (nthList forms i) 2 < fDepths.length),
                    nthList_append_left (by omega : nthNat (nthList forms i) 2 < fCodes.length)]
                exact hi_old.2
            · simp [h0, h1, h2, h3, h4] at hi_old
  · have hieq : i = forms.length := by omega
    subst hieq
    have hn : nthList (forms ++ [node]) forms.length = node := by simp [nthList]
    have hc : nthList (fCodes ++ [code]) forms.length = code := by simp [nthList, hl1]
    have hd : nthNat (fDepths ++ [d]) forms.length = d := by simp [nthNat, hl2]
    rw [hn, hc, hd]
    rcases hnew with ⟨h0, hlen, hsc⟩ | ⟨h1, hlen, ht1, ht2, hsc⟩ |
      ⟨h2, hlen, harg_lt, hsc⟩ |
      ⟨h3, hlen, hp1, hp2, hsc⟩ | ⟨h4, hlen, hp2, hsc⟩
    · simp only [h0, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hlen, by by_cases hd0 : d = 0 <;> simp [hd0]; exact hsc hd0⟩
    · simp only [h1, show (1 : ℕ) ≠ 0 by omega, decide_false, decide_true, Bool.false_eq_true,
        ite_false, ite_true, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨hlen, ht1⟩, ht2⟩, ?_⟩
      by_cases hd0 : d = 0
      · simp [hd0]
      · simp only [hd0, decide_false, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨(hsc hd0).1, (hsc hd0).2.1⟩, (hsc hd0).2.2⟩
    · simp only [h2, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, decide_false, decide_true,
        Bool.false_eq_true, ite_false, ite_true, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨hlen, by rw [List.all_eq_true]; intro a ha; simpa using harg_lt a ha⟩, ?_⟩
      by_cases hd0 : d = 0
      · simp [hd0]
      · simp only [hd0, decide_false, Bool.false_eq_true, ite_false, Bool.and_eq_true]
        obtain ⟨harg_d, row, hrmem, hrlen, hr0, hr2, hcode⟩ := hsc hd0
        refine ⟨?_, ?_⟩
        · rw [List.all_eq_true]; intro a ha; simpa using harg_d a ha
        · rw [List.any_eq_true]
          refine ⟨row, hrmem, ?_⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨⟨hrlen, hr0⟩, hr2⟩, hcode⟩
    · simp only [h3, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega,
        decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨hlen, hp1⟩, hp2⟩, ?_⟩
      by_cases hd0 : d = 0
      · simp [hd0]
      · simp only [hd0, decide_false, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq]
        rw [nthNat_append_left (by omega : nthNat node 1 < fDepths.length),
            nthNat_append_left (by omega : nthNat node 2 < fDepths.length),
            nthList_append_left (by omega : nthNat node 1 < fCodes.length),
            nthList_append_left (by omega : nthNat node 2 < fCodes.length)]
        exact ⟨⟨(hsc hd0).1, (hsc hd0).2.1⟩, (hsc hd0).2.2⟩
    · simp only [h4, show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega, show (4 : ℕ) ≠ 2 by omega,
        show (4 : ℕ) ≠ 3 by omega, decide_false, decide_true, Bool.false_eq_true,
        ite_false, ite_true, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨hlen, hp2⟩, ?_⟩
      by_cases hd0 : d = 0
      · simp [hd0]
      · simp only [hd0, decide_false, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq]
        rw [nthNat_append_left (by omega : nthNat node 2 < fDepths.length),
            nthList_append_left (by omega : nthNat node 2 < fCodes.length)]
        exact ⟨⟨(hsc hd0).1, (hsc hd0).2.1⟩, (hsc hd0).2.2⟩

end H1Bridge


-- ===== H1_phase2.lean =====
-- ===== H1Phase2: Zero-recursion relation table builders + Phase 1 pool + checkAllW_complete + OMA.solution =====
namespace H1Bridge

open FirstOrder FirstOrder.Language OMA.S_mo_483443 H1Proof H1Comp H1Valid

-- Helper: list product filter builders (classical decidability — pure existence proof!)
noncomputable def mkHasVarR (terms : List (List ℕ)) (vars : List ℕ) : List (List ℕ) :=
  (List.range terms.length).flatMap fun t =>
    vars.map fun x =>
      [t, x, if (decodeTerm terms t).hasVar x then 1 else 0]

lemma mem_mkHasVarR_iff {terms : List (List ℕ)} {vars : List ℕ} {t x b : ℕ} :
    [t, x, b] ∈ mkHasVarR terms vars ↔
      t < terms.length ∧ x ∈ vars ∧ b = (if (decodeTerm terms t).hasVar x then 1 else 0) := by
  unfold mkHasVarR
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.cons.injEq, and_true]
  constructor
  · rintro ⟨t', ht', x', hx', rfl, rfl, hb⟩; exact ⟨ht', hx', hb.symm⟩
  · rintro ⟨ht, hx, hb⟩; exact ⟨t, ht, x, hx, rfl, rfl, hb.symm⟩

lemma checkHasVarR_mkHasVarR {funTbl terms tCodes : List (List ℕ)} {tDepths : List ℕ}
    (ht_chk : checkTerms funTbl terms tCodes tDepths = true) (vars : List ℕ) :
    checkHasVarR terms (mkHasVarR terms vars) = true := by
  unfold checkHasVarR
  rw [List.all_eq_true]
  intro row hrow
  unfold mkHasVarR at hrow
  simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hrow
  obtain ⟨t, ht, x, hx, rfl⟩ := hrow
  simp only [nthNat_cons_zero, nthNat_cons_succ, List.length_cons, List.length_nil,
    Nat.reduceAdd, decide_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
  rcases checkTerms_node_spec ht_chk ht with ⟨h0, hlen, _⟩ | ⟨h1, hlen, hlt, _⟩ | ⟨h5, hlen, _⟩
  · simp only [h0, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨decide_eq_true hlen, ?_⟩
    rw [decodeTerm_var h0, FTerm.hasVar]
    by_cases hxy : nthNat (nthList terms t) 1 = x <;> simp [hxy]
  · simp only [h1, show (1 : ℕ) ≠ 0 by omega, decide_false, decide_true, Bool.false_eq_true,
      ite_false, ite_true, Bool.and_eq_true, decide_eq_true_eq, true_and]
    refine ⟨⟨decide_eq_true hlen, by rw [List.all_eq_true]; intro a ha; exact decide_eq_true (hlt a ha)⟩, ?_⟩
    rw [decodeTerm_func h1 hlt, FTerm.hasVar]
    by_cases hhv : (((nthList terms t).drop 2).map (decodeTerm terms)).any (·.hasVar x) = true
    · simp only [hhv, ite_true, decide_true]
      rw [List.any_eq_true] at hhv ⊢
      obtain ⟨u, hu, hux⟩ := hhv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
      refine ⟨a, ha, memRow_iff.mpr (mem_mkHasVarR_iff.mpr ⟨lt_trans (hlt a ha) ht, hx, by simp [hux]⟩)⟩
    · have hhvf : (((nthList terms t).drop 2).map (decodeTerm terms)).any (·.hasVar x) = false := by
        exact Bool.eq_false_iff.mpr hhv
      simp only [hhvf, Bool.false_eq_true, ite_false, decide_eq_true_eq, show (0 : ℕ) ≠ 1 by omega,
        decide_false, Bool.true_and, decide_true]
      rw [List.all_eq_true]
      intro a ha
      have hax : (decodeTerm terms a).hasVar x = false := by
        have := List.any_eq_false.mp hhvf (decodeTerm terms a) (List.mem_map_of_mem ha)
        simpa using this
      exact memRow_iff.mpr (mem_mkHasVarR_iff.mpr ⟨lt_trans (hlt a ha) ht, hx, by simp [hax]⟩)
  · simp [h5, hlen, decodeTerm_cst h5, FTerm.hasVar]

noncomputable def mkIsFreeR (terms forms : List (List ℕ)) (vars : List ℕ) : List (List ℕ) :=
  (List.range forms.length).flatMap fun p =>
    vars.map fun x =>
      [p, x, if (decodeForm terms forms p).isFree x then 1 else 0]

lemma mem_mkIsFreeR_iff {terms forms : List (List ℕ)} {vars : List ℕ} {p x b : ℕ} :
    [p, x, b] ∈ mkIsFreeR terms forms vars ↔
      p < forms.length ∧ x ∈ vars ∧ b = (if (decodeForm terms forms p).isFree x then 1 else 0) := by
  unfold mkIsFreeR
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.cons.injEq, and_true]
  constructor
  · rintro ⟨p', hp', x', hx', rfl, rfl, hb⟩; exact ⟨hp', hx', hb.symm⟩
  · rintro ⟨hp, hx, hb⟩; exact ⟨p, hp, x, hx, rfl, rfl, hb.symm⟩

lemma checkIsFreeR_mkIsFreeR {funTbl relTbl terms tCodes forms fCodes : List (List ℕ)}
    {tDepths fDepths : List ℕ}
    (hf_chk : checkForms relTbl terms tCodes forms fCodes tDepths fDepths = true)
    (vars : List ℕ) :
    checkIsFreeR forms (mkHasVarR terms vars) (mkIsFreeR terms forms vars) = true := by
  unfold checkIsFreeR
  rw [List.all_eq_true]
  intro row hrow
  unfold mkIsFreeR at hrow
  simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hrow
  obtain ⟨p, hp, x, hx, rfl⟩ := hrow
  simp only [nthNat_cons_zero, nthNat_cons_succ, List.length_cons, List.length_nil,
    Nat.reduceAdd, decide_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
  rcases checkForms_node_spec hf_chk hp with
    ⟨h0, hlen, _⟩ | ⟨h1, hlen, ht1, ht2, _⟩ | ⟨h2, hlen, hlt, _⟩ |
    ⟨h3, hlen, hp1, hp2, _⟩ | ⟨h4, hlen, hp2, _⟩
  · simp [h0, hlen, decodeForm_falsum h0, FForm.isFree]
  · simp only [h1, show (1 : ℕ) ≠ 0 by omega, decide_false, decide_true, Bool.false_eq_true,
      ite_false, ite_true, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨decide_eq_true hlen, ?_⟩
    rw [decodeForm_equal h1, FForm.isFree]
    cases hv1 : (decodeTerm terms (nthNat (nthList forms p) 1)).hasVar x <;>
    cases hv2 : (decodeTerm terms (nthNat (nthList forms p) 2)).hasVar x
    · simp only [Bool.or_false, Bool.false_eq_true, ite_false, decide_false, decide_true,
        Bool.and_eq_true, decide_eq_true_eq, show (0 : ℕ) ≠ 1 by omega, true_and]
      exact ⟨memRow_iff.mpr (mem_mkHasVarR_iff.mpr ⟨ht1, hx, by simp [hv1]⟩),
             memRow_iff.mpr (mem_mkHasVarR_iff.mpr ⟨ht2, hx, by simp [hv2]⟩)⟩
    · simp only [Bool.or_true, ite_true, decide_true, Bool.or_eq_true]
      exact Or.inr (memRow_iff.mpr (mem_mkHasVarR_iff.mpr ⟨ht2, hx, by simp [hv2]⟩))
    · simp only [Bool.true_or, ite_true, decide_true, Bool.or_eq_true]
      exact Or.inl (memRow_iff.mpr (mem_mkHasVarR_iff.mpr ⟨ht1, hx, by simp [hv1]⟩))
    · simp only [Bool.true_or, ite_true, decide_true, Bool.or_eq_true]
      exact Or.inl (memRow_iff.mpr (mem_mkHasVarR_iff.mpr ⟨ht1, hx, by simp [hv1]⟩))
  · simp only [h2, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, decide_false, decide_true,
      Bool.false_eq_true, ite_false, ite_true, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨decide_eq_true hlen, ?_⟩
    rw [decodeForm_rel h2, FForm.isFree]
    cases hhv : ((nthList forms p).drop 2).map (decodeTerm terms) |>.any (·.hasVar x)
    · simp only [Bool.false_eq_true, ite_false, decide_false, decide_true, Bool.and_eq_true,
        show (0 : ℕ) ≠ 1 by omega, true_and]
      rw [List.all_eq_true]
      intro a ha
      have hax : (decodeTerm terms a).hasVar x = false := by
        simpa using List.any_eq_false.mp hhv (decodeTerm terms a) (List.mem_map_of_mem ha)
      exact memRow_iff.mpr (mem_mkHasVarR_iff.mpr ⟨hlt a ha, hx, by simp [hax]⟩)
    · simp only [ite_true, decide_true]
      obtain ⟨u, hu, hux⟩ := List.any_eq_true.mp hhv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
      rw [List.any_eq_true]
      exact ⟨a, ha, memRow_iff.mpr (mem_mkHasVarR_iff.mpr ⟨hlt a ha, hx, by simp [hux]⟩)⟩
  · simp only [h3, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega,
      decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨decide_eq_true hlen, decide_eq_true hp1⟩, decide_eq_true hp2⟩, ?_⟩
    rw [decodeForm_imp h3 hp1 hp2, FForm.isFree]
    cases hv1 : (decodeForm terms forms (nthNat (nthList forms p) 1)).isFree x <;>
    cases hv2 : (decodeForm terms forms (nthNat (nthList forms p) 2)).isFree x
    · simp only [Bool.or_false, Bool.false_eq_true, ite_false, decide_false, decide_true,
        Bool.and_eq_true, show (0 : ℕ) ≠ 1 by omega, true_and]
      exact ⟨memRow_iff.mpr (mem_mkIsFreeR_iff.mpr ⟨lt_trans hp1 hp, hx, by simp [hv1]⟩),
             memRow_iff.mpr (mem_mkIsFreeR_iff.mpr ⟨lt_trans hp2 hp, hx, by simp [hv2]⟩)⟩
    · simp only [Bool.or_true, ite_true, decide_true, Bool.or_eq_true]
      exact Or.inr (memRow_iff.mpr (mem_mkIsFreeR_iff.mpr ⟨lt_trans hp2 hp, hx, by simp [hv2]⟩))
    · simp only [Bool.true_or, ite_true, decide_true, Bool.or_eq_true]
      exact Or.inl (memRow_iff.mpr (mem_mkIsFreeR_iff.mpr ⟨lt_trans hp1 hp, hx, by simp [hv1]⟩))
    · simp only [Bool.true_or, ite_true, decide_true, Bool.or_eq_true]
      exact Or.inl (memRow_iff.mpr (mem_mkIsFreeR_iff.mpr ⟨lt_trans hp1 hp, hx, by simp [hv1]⟩))
  · simp only [h4, show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega, show (4 : ℕ) ≠ 2 by omega,
      show (4 : ℕ) ≠ 3 by omega, decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true,
      Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨decide_eq_true hlen, decide_eq_true hp2⟩, ?_⟩
    rw [decodeForm_all h4 hp2, FForm.isFree]
    by_cases hxy : nthNat (nthList forms p) 1 = x
    · simp [hxy]
    · simp only [hxy, decide_false, Bool.false_eq_true, ite_false]
      have hne : (nthNat (nthList forms p) 1 != x) = true := bne_iff_ne.mpr hxy
      rw [hne, Bool.true_and]
      exact memRow_iff.mpr (mem_mkIsFreeR_iff.mpr ⟨lt_trans hp2 hp, hx, rfl⟩)

noncomputable def mkFreeForR (terms forms : List (List ℕ)) (vars : List ℕ) : List (List ℕ) :=
  open Classical in
  (List.range forms.length).flatMap fun p =>
    vars.flatMap fun x =>
      (List.range terms.length).flatMap fun u =>
        if (decodeForm terms forms p).freeFor x (decodeTerm terms u) then [ [p, x, u] ] else []

lemma mem_mkFreeForR_iff {terms forms : List (List ℕ)} {vars : List ℕ} {p x u : ℕ} :
    [p, x, u] ∈ mkFreeForR terms forms vars ↔
      p < forms.length ∧ x ∈ vars ∧ u < terms.length ∧
      (decodeForm terms forms p).freeFor x (decodeTerm terms u) = true := by
  classical
  unfold mkFreeForR
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨p', hp', x', hx', u', hu', hmem⟩
    split_ifs at hmem with hff
    · simp only [List.mem_singleton, List.cons.injEq, and_true] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩
      exact ⟨hp', hx', hu', hff⟩
    · simp at hmem
  · rintro ⟨hp, hx, hu, hff⟩
    refine ⟨p, hp, x, hx, u, hu, ?_⟩
    simp [hff]

lemma checkFreeForR_mkFreeForR {funTbl relTbl terms tCodes forms fCodes : List (List ℕ)}
    {tDepths fDepths : List ℕ}
    (hf_chk : checkForms relTbl terms tCodes forms fCodes tDepths fDepths = true)
    (vars : List ℕ)
    (hbind : ∀ p < forms.length, nthNat (nthList forms p) 0 = 4 → nthNat (nthList forms p) 1 ∈ vars) :
    checkFreeForR forms (mkHasVarR terms vars) (mkIsFreeR terms forms vars)
      (mkFreeForR terms forms vars) = true := by
  unfold checkFreeForR
  rw [List.all_eq_true]
  intro row hrow
  have hp_ex : ∃ p < forms.length, ∃ x ∈ vars, ∃ u < terms.length,
      row = [p, x, u] ∧ (decodeForm terms forms p).freeFor x (decodeTerm terms u) = true := by
    classical
    unfold mkFreeForR at hrow
    simp only [List.mem_flatMap, List.mem_range] at hrow
    obtain ⟨p, hp, x, hx, u, hu, h⟩ := hrow
    split_ifs at h with hff
    · simp only [List.mem_singleton] at h
      exact ⟨p, hp, x, hx, u, hu, h, hff⟩
    · simp at h
  obtain ⟨p, hp, x, hx, u, hu, rfl, hff⟩ := hp_ex
  simp only [nthNat_cons_zero, nthNat_cons_succ, List.length_cons, List.length_nil,
    Nat.reduceAdd, decide_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
  rcases checkForms_node_spec hf_chk hp with
    ⟨h0, hlen, _⟩ | ⟨h1, hlen, _⟩ | ⟨h2, hlen, _⟩ | ⟨h3, hlen, hp1, hp2, _⟩ | ⟨h4, hlen, hp2, _⟩
  · simp [h0, hlen]
  · simp [h1, hlen]
  · simp [h2, hlen]
  · rw [decodeForm_imp h3 hp1 hp2, FForm.freeFor, Bool.and_eq_true] at hff
    simp only [h3, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega,
      decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨decide_eq_true hlen, decide_eq_true hp1⟩, decide_eq_true hp2⟩, memRow_iff.mpr (mem_mkFreeForR_iff.mpr ⟨lt_trans hp1 hp, hx, hu, hff.1⟩)⟩,
           memRow_iff.mpr (mem_mkFreeForR_iff.mpr ⟨lt_trans hp2 hp, hx, hu, hff.2⟩)⟩
  · rw [decodeForm_all h4 hp2, FForm.freeFor] at hff
    simp only [h4, show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega, show (4 : ℕ) ≠ 2 by omega,
      show (4 : ℕ) ≠ 3 by omega, decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true,
      Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨decide_eq_true hlen, decide_eq_true hp2⟩, ?_⟩
    by_cases hxy : nthNat (nthList forms p) 1 = x
    · simp [hxy]
    · simp only [hxy, decide_false, Bool.false_eq_true, ite_false]
      have hy_mem : nthNat (nthList forms p) 1 ∈ vars := hbind p hp h4
      cases hvy : (decodeTerm terms u).hasVar (nthNat (nthList forms p) 1)
      · have hnot : memRow (mkHasVarR terms vars) [u, nthNat (nthList forms p) 1, 1] = false := by
          cases h : memRow (mkHasVarR terms vars) [u, nthNat (nthList forms p) 1, 1]
          · rfl
          · have := (mem_mkHasVarR_iff.mp (memRow_iff.mp h)).2.2
            simp [hvy] at this
        simp only [hnot, Bool.false_eq_true, ite_false, Bool.and_eq_true]
        simp only [hxy, hvy, ite_false, Bool.false_eq_true] at hff
        exact ⟨memRow_iff.mpr (mem_mkHasVarR_iff.mpr ⟨hu, hy_mem, by simp [hvy]⟩),
               memRow_iff.mpr (mem_mkFreeForR_iff.mpr ⟨lt_trans hp2 hp, hx, hu, hff⟩)⟩
      · have hyes : memRow (mkHasVarR terms vars) [u, nthNat (nthList forms p) 1, 1] = true :=
          memRow_iff.mpr (mem_mkHasVarR_iff.mpr ⟨hu, hy_mem, by simp [hvy]⟩)
        simp only [hyes, ite_true]
        simp only [hxy, hvy, ite_true, decide_false, Bool.not_eq_true'] at hff
        exact memRow_iff.mpr (mem_mkIsFreeR_iff.mpr ⟨lt_trans hp2 hp, hx, by simp [hxy, hvy] at hff ⊢; exact hff⟩)

noncomputable def mkTSubstR (terms : List (List ℕ)) (tCanon vars : List ℕ) : List (List ℕ) :=
  open Classical in
  tCanon.flatMap fun t =>
    vars.flatMap fun x =>
      tCanon.flatMap fun u =>
        tCanon.flatMap fun t' =>
          if (decodeTerm terms t).subst x (decodeTerm terms u) = decodeTerm terms t'
          then [ [t, x, u, t'] ] else []

lemma mem_mkTSubstR_iff {terms : List (List ℕ)} {tCanon vars : List ℕ} {t x u t' : ℕ} :
    [t, x, u, t'] ∈ mkTSubstR terms tCanon vars ↔
      t ∈ tCanon ∧ x ∈ vars ∧ u ∈ tCanon ∧ t' ∈ tCanon ∧
      (decodeTerm terms t).subst x (decodeTerm terms u) = decodeTerm terms t' := by
  classical
  unfold mkTSubstR
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, d, hd, hmem⟩
    split_ifs at hmem with heq
    · simp only [List.mem_singleton, List.cons.injEq, and_true] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨ha, hb, hc, hd, heq⟩
    · simp at hmem
  · rintro ⟨ht, hx, hu, ht', heq⟩
    exact ⟨t, ht, x, hx, u, hu, t', ht', by simp [heq]⟩

lemma checkTSubstR_mkTSubstR {funTbl terms tCodes : List (List ℕ)} {tDepths : List ℕ}
    (ht_chk : checkTerms funTbl terms tCodes tDepths = true)
    (tCanon vars : List ℕ)
    (ht_lt : ∀ t ∈ tCanon, t < terms.length)
    (ht_closed : ∀ t ∈ tCanon, ∀ a ∈ (nthList terms t).drop 2, a ∈ tCanon)
    (ht_inj : ∀ t₁ ∈ tCanon, ∀ t₂ ∈ tCanon, decodeTerm terms t₁ = decodeTerm terms t₂ → t₁ = t₂) :
    checkTSubstR terms (mkTSubstR terms tCanon vars) = true := by
  unfold checkTSubstR
  rw [List.all_eq_true]
  intro row hrow
  have ht_ex :
      ∃ t ∈ tCanon, ∃ x ∈ vars, ∃ u ∈ tCanon, ∃ t' ∈ tCanon,
        row = [t, x, u, t'] ∧
        (decodeTerm terms t).subst x (decodeTerm terms u) = decodeTerm terms t' := by
    classical
    unfold mkTSubstR at hrow
    simp only [List.mem_flatMap] at hrow
    obtain ⟨t, ht, x, hx, u, hu, t', ht', h⟩ := hrow
    split_ifs at h with heq
    · simp only [List.mem_singleton] at h
      exact ⟨t, ht, x, hx, u, hu, t', ht', h, heq⟩
    · simp at h
  obtain ⟨t, ht, x, hx, u, hu, t', ht', rfl, heq⟩ := ht_ex
  simp only [nthNat_cons_zero, nthNat_cons_succ, List.length_cons, List.length_nil,
    Nat.reduceAdd, decide_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
  rcases checkTerms_node_spec ht_chk (ht_lt t ht) with ⟨h0, hlen, _⟩ | ⟨h1, hlen, hlt, _⟩ | ⟨h5, hlen, _⟩
  · simp only [h0, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨decide_eq_true hlen, ?_⟩
    rw [decodeTerm_var h0, FTerm.subst] at heq
    by_cases hxy : nthNat (nthList terms t) 1 = x
    · simp only [hxy, decide_true, ite_true, decide_eq_true_eq] at heq ⊢
      exact decide_eq_true (ht_inj t' ht' u hu heq.symm)
    · simp only [hxy, decide_false, Bool.false_eq_true, ite_false, decide_eq_true_eq] at heq ⊢
      exact decide_eq_true (ht_inj t' ht' t ht (by rw [← heq, decodeTerm_var h0]))
  · simp only [h1, show (1 : ℕ) ≠ 0 by omega, decide_false, decide_true, Bool.false_eq_true,
      ite_false, ite_true, Bool.and_eq_true, decide_eq_true_eq]
    rw [decodeTerm_func h1 hlt, FTerm.subst] at heq
    rcases checkTerms_node_spec ht_chk (ht_lt t' ht') with ⟨h0', _⟩ | ⟨h1', hlen', hlt', _⟩ | ⟨h5', _⟩
    · rw [decodeTerm_var h0'] at heq; cases heq
    · rw [decodeTerm_func h1' hlt'] at heq
      injection heq with hfname hargs
      have hlen_eq : ((nthList terms t).drop 2).length = ((nthList terms t').drop 2).length := by
        have := congrArg List.length hargs
        simpa [List.length_map] using this
      refine ⟨⟨⟨⟨⟨⟨decide_eq_true hlen, decide_eq_true hlen'⟩, decide_eq_true h1'⟩, decide_eq_true hfname⟩, decide_eq_true hlen_eq⟩,
        by rw [List.all_eq_true]; intro a ha; exact decide_eq_true (hlt a ha)⟩, ?_⟩
      rw [List.all_eq_true]
      rintro ⟨a, a'⟩ hzip
      obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hzip
      rw [List.length_zip] at hj
      rw [List.getElem_zip] at hj_eq
      have hja : j < ((nthList terms t).drop 2).length := by omega
      have hja' : j < ((nthList terms t').drop 2).length := by omega
      have ha_eq : a = ((nthList terms t).drop 2)[j] := (Prod.mk.inj hj_eq).1.symm
      have ha'_eq : a' = ((nthList terms t').drop 2)[j] := (Prod.mk.inj hj_eq).2.symm
      subst ha_eq; subst ha'_eq
      have hmem_a : ((nthList terms t).drop 2)[j] ∈ tCanon := ht_closed t ht _ (List.getElem_mem hja)
      have hmem_a' : ((nthList terms t').drop 2)[j] ∈ tCanon := ht_closed t' ht' _ (List.getElem_mem hja')
      have hsub_eq : (decodeTerm terms ((nthList terms t).drop 2)[j]).subst x (decodeTerm terms u) =
          decodeTerm terms ((nthList terms t').drop 2)[j] := by
        have := congrArg (fun l => l[j]?) hargs
        simp only [List.getElem?_map, List.getElem?_eq_getElem hja, List.getElem?_eq_getElem hja',
          Option.map_some, Option.some.injEq] at this
        exact this
      exact memRow_iff.mpr (mem_mkTSubstR_iff.mpr ⟨hmem_a, hx, hu, hmem_a', hsub_eq⟩)
    · rw [decodeTerm_cst h5'] at heq; cases heq
  · rw [decodeTerm_cst h5, FTerm.subst] at heq
    simp only [h5, show (5 : ℕ) ≠ 0 by omega, show (5 : ℕ) ≠ 1 by omega, decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨decide_eq_true hlen, decide_eq_true (ht_inj t' ht' t ht (by rw [← heq, decodeTerm_cst h5]))⟩

noncomputable def mkFSubstR (terms forms : List (List ℕ)) (tCanon fCanon vars : List ℕ) : List (List ℕ) :=
  open Classical in
  fCanon.flatMap fun p =>
    vars.flatMap fun x =>
      tCanon.flatMap fun u =>
        fCanon.flatMap fun p' =>
          if (decodeForm terms forms p).subst x (decodeTerm terms u) = decodeForm terms forms p'
          then [ [p, x, u, p'] ] else []

lemma mem_mkFSubstR_iff {terms forms : List (List ℕ)} {tCanon fCanon vars : List ℕ} {p x u p' : ℕ} :
    [p, x, u, p'] ∈ mkFSubstR terms forms tCanon fCanon vars ↔
      p ∈ fCanon ∧ x ∈ vars ∧ u ∈ tCanon ∧ p' ∈ fCanon ∧
      (decodeForm terms forms p).subst x (decodeTerm terms u) = decodeForm terms forms p' := by
  classical
  unfold mkFSubstR
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, d, hd, hmem⟩
    split_ifs at hmem with heq
    · simp only [List.mem_singleton, List.cons.injEq, and_true] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨ha, hb, hc, hd, heq⟩
    · simp at hmem
  · rintro ⟨hp, hx, hu, hp', heq⟩
    exact ⟨p, hp, x, hx, u, hu, p', hp', by simp [heq]⟩

lemma checkFSubstR_mkFSubstR {funTbl relTbl terms tCodes forms fCodes : List (List ℕ)}
    {tDepths fDepths : List ℕ}
    (hf_chk : checkForms relTbl terms tCodes forms fCodes tDepths fDepths = true)
    (tCanon fCanon vars : List ℕ)
    (hf_lt : ∀ p ∈ fCanon, p < forms.length)
    (hf_tclosed : ∀ p ∈ fCanon,
      (nthNat (nthList forms p) 0 = 1 → nthNat (nthList forms p) 1 ∈ tCanon ∧ nthNat (nthList forms p) 2 ∈ tCanon) ∧
      (nthNat (nthList forms p) 0 = 2 → ∀ a ∈ (nthList forms p).drop 2, a ∈ tCanon))
    (hf_fclosed : ∀ p ∈ fCanon,
      (nthNat (nthList forms p) 0 = 3 → nthNat (nthList forms p) 1 ∈ fCanon ∧ nthNat (nthList forms p) 2 ∈ fCanon) ∧
      (nthNat (nthList forms p) 0 = 4 → nthNat (nthList forms p) 2 ∈ fCanon))
    (hf_inj : ∀ p₁ ∈ fCanon, ∀ p₂ ∈ fCanon, decodeForm terms forms p₁ = decodeForm terms forms p₂ → p₁ = p₂) :
    checkFSubstR forms (mkTSubstR terms tCanon vars) (mkFSubstR terms forms tCanon fCanon vars) = true := by
  unfold checkFSubstR
  rw [List.all_eq_true]
  intro row hrow
  have hp_ex :
      ∃ p ∈ fCanon, ∃ x ∈ vars, ∃ u ∈ tCanon, ∃ p' ∈ fCanon,
        row = [p, x, u, p'] ∧
        (decodeForm terms forms p).subst x (decodeTerm terms u) = decodeForm terms forms p' := by
    classical
    unfold mkFSubstR at hrow
    simp only [List.mem_flatMap] at hrow
    obtain ⟨p, hp, x, hx, u, hu, p', hp', h⟩ := hrow
    split_ifs at h with heq
    · simp only [List.mem_singleton] at h
      exact ⟨p, hp, x, hx, u, hu, p', hp', h, heq⟩
    · simp at h
  obtain ⟨p, hp, x, hx, u, hu, p', hp', rfl, heq⟩ := hp_ex
  simp only [nthNat_cons_zero, nthNat_cons_succ, List.length_cons, List.length_nil,
    Nat.reduceAdd, decide_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
  rcases checkForms_node_spec hf_chk (hf_lt p hp) with
    ⟨h0, hlen, _⟩ | ⟨h1, hlen, _, _, _⟩ | ⟨h2, hlen, _⟩ |
    ⟨h3, hlen, hp1, hp2, _⟩ | ⟨h4, hlen, hp2, _⟩
  · rw [decodeForm_falsum h0, FForm.subst] at heq
    simp only [h0, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨decide_eq_true hlen, decide_eq_true (hf_inj p' hp' p hp (by rw [← heq, decodeForm_falsum h0]))⟩
  · rw [decodeForm_equal h1, FForm.subst] at heq
    rcases checkForms_node_spec hf_chk (hf_lt p' hp') with
      ⟨h0', _⟩ | ⟨h1', hlen', _⟩ | ⟨h2', _⟩ | ⟨h3', _, hp1', hp2', _⟩ | ⟨h4', _, hp2', _⟩
    · rw [decodeForm_falsum h0'] at heq; cases heq
    · rw [decodeForm_equal h1'] at heq
      injection heq with ht1_eq ht2_eq
      obtain ⟨ht1c, ht2c⟩ := (hf_tclosed p hp).1 h1
      obtain ⟨ht1'c, ht2'c⟩ := (hf_tclosed p' hp').1 h1'
      simp only [h1, show (1 : ℕ) ≠ 0 by omega, decide_false, decide_true, Bool.false_eq_true,
        ite_false, ite_true, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨decide_eq_true hlen, decide_eq_true hlen'⟩, decide_eq_true h1'⟩,
        memRow_iff.mpr (mem_mkTSubstR_iff.mpr ⟨ht1c, hx, hu, ht1'c, ht1_eq⟩)⟩,
        memRow_iff.mpr (mem_mkTSubstR_iff.mpr ⟨ht2c, hx, hu, ht2'c, ht2_eq⟩)⟩
    · rw [decodeForm_rel h2'] at heq; cases heq
    · rw [decodeForm_imp h3' hp1' hp2'] at heq; cases heq
    · rw [decodeForm_all h4' hp2'] at heq; cases heq
  · rw [decodeForm_rel h2, FForm.subst] at heq
    rcases checkForms_node_spec hf_chk (hf_lt p' hp') with
      ⟨h0', _⟩ | ⟨h1', _⟩ | ⟨h2', hlen', _⟩ | ⟨h3', _, hp1', hp2', _⟩ | ⟨h4', _, hp2', _⟩
    · rw [decodeForm_falsum h0'] at heq; cases heq
    · rw [decodeForm_equal h1'] at heq; cases heq
    · rw [decodeForm_rel h2'] at heq
      injection heq with hrname hargs
      have hlen_eq : ((nthList forms p).drop 2).length = ((nthList forms p').drop 2).length := by
        have := congrArg List.length hargs
        simpa [List.length_map] using this
      simp only [h2, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, decide_false, decide_true,
        Bool.false_eq_true, ite_false, ite_true, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨⟨⟨decide_eq_true hlen, decide_eq_true hlen'⟩, decide_eq_true h2'⟩, decide_eq_true hrname⟩, decide_eq_true hlen_eq⟩, ?_⟩
      rw [List.all_eq_true]
      rintro ⟨a, a'⟩ hzip
      obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hzip
      rw [List.length_zip] at hj
      rw [List.getElem_zip] at hj_eq
      have hja : j < ((nthList forms p).drop 2).length := by omega
      have hja' : j < ((nthList forms p').drop 2).length := by omega
      have ha_eq : a = ((nthList forms p).drop 2)[j] := (Prod.mk.inj hj_eq).1.symm
      have ha'_eq : a' = ((nthList forms p').drop 2)[j] := (Prod.mk.inj hj_eq).2.symm
      subst ha_eq; subst ha'_eq
      have hmem_a : ((nthList forms p).drop 2)[j] ∈ tCanon := (hf_tclosed p hp).2 h2 _ (List.getElem_mem hja)
      have hmem_a' : ((nthList forms p').drop 2)[j] ∈ tCanon := (hf_tclosed p' hp').2 h2' _ (List.getElem_mem hja')
      have hsub_eq : (decodeTerm terms ((nthList forms p).drop 2)[j]).subst x (decodeTerm terms u) =
          decodeTerm terms ((nthList forms p').drop 2)[j] := by
        have := congrArg (fun l => l[j]?) hargs
        simp only [List.getElem?_map, List.getElem?_eq_getElem hja, List.getElem?_eq_getElem hja',
          Option.map_some, Option.some.injEq] at this
        exact this
      exact memRow_iff.mpr (mem_mkTSubstR_iff.mpr ⟨hmem_a, hx, hu, hmem_a', hsub_eq⟩)
    · rw [decodeForm_imp h3' hp1' hp2'] at heq; cases heq
    · rw [decodeForm_all h4' hp2'] at heq; cases heq
  · rw [decodeForm_imp h3 hp1 hp2, FForm.subst] at heq
    rcases checkForms_node_spec hf_chk (hf_lt p' hp') with
      ⟨h0', _⟩ | ⟨h1', _⟩ | ⟨h2', _⟩ | ⟨h3', hlen', hp1', hp2', _⟩ | ⟨h4', _, hp2', _⟩
    · rw [decodeForm_falsum h0'] at heq; cases heq
    · rw [decodeForm_equal h1'] at heq; cases heq
    · rw [decodeForm_rel h2'] at heq; cases heq
    · rw [decodeForm_imp h3' hp1' hp2'] at heq
      injection heq with h1_eq h2_eq
      obtain ⟨hp1c, hp2c⟩ := (hf_fclosed p hp).1 h3
      obtain ⟨hp1'c, hp2'c⟩ := (hf_fclosed p' hp').1 h3'
      simp only [h3, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega,
        decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨⟨⟨decide_eq_true hlen, decide_eq_true hlen'⟩, decide_eq_true hp1⟩, decide_eq_true hp2⟩, decide_eq_true h3'⟩,
        memRow_iff.mpr (mem_mkFSubstR_iff.mpr ⟨hp1c, hx, hu, hp1'c, h1_eq⟩)⟩,
        memRow_iff.mpr (mem_mkFSubstR_iff.mpr ⟨hp2c, hx, hu, hp2'c, h2_eq⟩)⟩
    · rw [decodeForm_all h4' hp2'] at heq; cases heq
  · rw [decodeForm_all h4 hp2, FForm.subst] at heq
    simp only [h4, show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega, show (4 : ℕ) ≠ 2 by omega,
      show (4 : ℕ) ≠ 3 by omega, decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true,
      Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨decide_eq_true hlen, decide_eq_true hp2⟩, ?_⟩
    by_cases hxy : nthNat (nthList forms p) 1 = x
    · simp only [hxy, decide_true, ite_true, decide_eq_true_eq] at heq ⊢
      exact decide_eq_true (hf_inj p' hp' p hp (by rw [← heq, decodeForm_all h4 hp2, hxy]))
    · simp only [hxy, decide_false, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at heq ⊢
      rcases checkForms_node_spec hf_chk (hf_lt p' hp') with
        ⟨h0', _⟩ | ⟨h1', _⟩ | ⟨h2', _⟩ | ⟨h3', _, hp1', hp2', _⟩ | ⟨h4', hlen', hp2', _⟩
      · rw [decodeForm_falsum h0'] at heq; cases heq
      · rw [decodeForm_equal h1'] at heq; cases heq
      · rw [decodeForm_rel h2'] at heq; cases heq
      · rw [decodeForm_imp h3' hp1' hp2'] at heq; cases heq
      · rw [decodeForm_all h4' hp2'] at heq
        injection heq with hname hsub_eq
        exact ⟨⟨⟨decide_eq_true hlen', decide_eq_true h4'⟩, decide_eq_true hname.symm⟩,
          memRow_iff.mpr (mem_mkFSubstR_iff.mpr ⟨(hf_fclosed p hp).2 h4, hx, hu, (hf_fclosed p' hp').2 h4', hsub_eq⟩)⟩

noncomputable def mkTEqR (terms : List (List ℕ)) : List (List ℕ) :=
  open Classical in
  (List.range terms.length).flatMap fun t1 =>
    (List.range terms.length).flatMap fun t2 =>
      if decodeTerm terms t1 = decodeTerm terms t2 then [ [t1, t2] ] else []

lemma mem_mkTEqR_iff {terms : List (List ℕ)} {t1 t2 : ℕ} :
    [t1, t2] ∈ mkTEqR terms ↔
      t1 < terms.length ∧ t2 < terms.length ∧ decodeTerm terms t1 = decodeTerm terms t2 := by
  classical
  unfold mkTEqR
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨a, ha, b, hb, hmem⟩
    split_ifs at hmem with heq
    · simp only [List.mem_singleton, List.cons.injEq, and_true] at hmem
      rcases hmem with ⟨rfl, rfl⟩; exact ⟨ha, hb, heq⟩
    · simp at hmem
  · rintro ⟨h1, h2, heq⟩
    exact ⟨t1, h1, t2, h2, by simp [heq]⟩

lemma checkTEqR_mkTEqR {funTbl terms tCodes : List (List ℕ)} {tDepths : List ℕ}
    (ht_chk : checkTerms funTbl terms tCodes tDepths = true) :
    checkTEqR terms (mkTEqR terms) = true := by
  unfold checkTEqR
  rw [List.all_eq_true]
  intro row hrow
  have ht1_ex :
      ∃ t1 < terms.length, ∃ t2 < terms.length, row = [t1, t2] ∧ decodeTerm terms t1 = decodeTerm terms t2 := by
    classical
    unfold mkTEqR at hrow
    simp only [List.mem_flatMap, List.mem_range] at hrow
    obtain ⟨t1, ht1, t2, ht2, h⟩ := hrow
    split_ifs at h with heq
    · simp only [List.mem_singleton] at h; exact ⟨t1, ht1, t2, ht2, h, heq⟩
    · simp at h
  obtain ⟨t1, ht1, t2, ht2, rfl, heq⟩ := ht1_ex
  simp only [nthNat_cons_zero, nthNat_cons_succ, List.length_cons, List.length_nil,
    Nat.reduceAdd, decide_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
  rcases checkTerms_node_spec ht_chk ht1 with ⟨h0, hlen1, _⟩ | ⟨h1, hlen1, hlt1, _⟩ | ⟨h5, hlen1, _⟩
  · rcases checkTerms_node_spec ht_chk ht2 with ⟨h0', hlen2, _⟩ | ⟨h1', _, hlt2, _⟩ | ⟨h5', _, _⟩
    · rw [decodeTerm_var h0, decodeTerm_var h0'] at heq
      injection heq with hv
      simp [h0, h0', hlen1, hlen2, hv]
    · rw [decodeTerm_var h0, decodeTerm_func h1' hlt2] at heq; cases heq
    · rw [decodeTerm_var h0, decodeTerm_cst h5'] at heq; cases heq
  · rcases checkTerms_node_spec ht_chk ht2 with ⟨h0', _⟩ | ⟨h1', hlen2, hlt2, _⟩ | ⟨h5', _⟩
    · rw [decodeTerm_func h1 hlt1, decodeTerm_var h0'] at heq; cases heq
    · rw [decodeTerm_func h1 hlt1, decodeTerm_func h1' hlt2] at heq
      injection heq with hfname hargs
      have hlen_eq : ((nthList terms t1).drop 2).length = ((nthList terms t2).drop 2).length := by
        have := congrArg List.length hargs; simpa [List.length_map] using this
      simp only [h1, show (1 : ℕ) ≠ 0 by omega, decide_false, decide_true, Bool.false_eq_true,
        ite_false, ite_true, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨⟨⟨⟨decide_eq_true hlen1, decide_eq_true hlen2⟩, decide_eq_true h1'⟩, decide_eq_true hfname⟩, decide_eq_true hlen_eq⟩,
        by rw [List.all_eq_true]; intro a ha; exact decide_eq_true (hlt1 a ha)⟩, ?_⟩
      rw [List.all_eq_true]
      rintro ⟨a, a'⟩ hzip
      obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hzip
      rw [List.length_zip] at hj; rw [List.getElem_zip] at hj_eq
      have hja : j < ((nthList terms t1).drop 2).length := by omega
      have hja' : j < ((nthList terms t2).drop 2).length := by omega
      have ha_eq : a = ((nthList terms t1).drop 2)[j] := (Prod.mk.inj hj_eq).1.symm
      have ha'_eq : a' = ((nthList terms t2).drop 2)[j] := (Prod.mk.inj hj_eq).2.symm
      subst ha_eq; subst ha'_eq
      have heqj : decodeTerm terms ((nthList terms t1).drop 2)[j] =
          decodeTerm terms ((nthList terms t2).drop 2)[j] := by
        have := congrArg (fun l => l[j]?) hargs
        simp only [List.getElem?_map, List.getElem?_eq_getElem hja, List.getElem?_eq_getElem hja',
          Option.map_some, Option.some.injEq] at this
        exact this
      exact memRow_iff.mpr (mem_mkTEqR_iff.mpr ⟨lt_trans (hlt1 _ (List.getElem_mem hja)) ht1,
        lt_trans (hlt2 _ (List.getElem_mem hja')) ht2, heqj⟩)
    · rw [decodeTerm_func h1 hlt1, decodeTerm_cst h5'] at heq; cases heq
  · rcases checkTerms_node_spec ht_chk ht2 with ⟨h0', _⟩ | ⟨h1', _, hlt2, _⟩ | ⟨h5', hlen2, _⟩
    · rw [decodeTerm_cst h5, decodeTerm_var h0'] at heq; cases heq
    · rw [decodeTerm_cst h5, decodeTerm_func h1' hlt2] at heq; cases heq
    · rw [decodeTerm_cst h5, decodeTerm_cst h5'] at heq
      injection heq with hv
      simp [h5, h5', hlen1, hlen2, hv]

noncomputable def mkFEqR (terms forms : List (List ℕ)) : List (List ℕ) :=
  open Classical in
  (List.range forms.length).flatMap fun p1 =>
    (List.range forms.length).flatMap fun p2 =>
      if decodeForm terms forms p1 = decodeForm terms forms p2 then [ [p1, p2] ] else []

lemma mem_mkFEqR_iff {terms forms : List (List ℕ)} {p1 p2 : ℕ} :
    [p1, p2] ∈ mkFEqR terms forms ↔
      p1 < forms.length ∧ p2 < forms.length ∧ decodeForm terms forms p1 = decodeForm terms forms p2 := by
  classical
  unfold mkFEqR
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨a, ha, b, hb, hmem⟩
    split_ifs at hmem with heq
    · simp only [List.mem_singleton, List.cons.injEq, and_true] at hmem
      rcases hmem with ⟨rfl, rfl⟩; exact ⟨ha, hb, heq⟩
    · simp at hmem
  · rintro ⟨h1, h2, heq⟩
    exact ⟨p1, h1, p2, h2, by simp [heq]⟩

lemma checkFEqR_mkFEqR {funTbl relTbl terms tCodes forms fCodes : List (List ℕ)}
    {tDepths fDepths : List ℕ}
    (hf_chk : checkForms relTbl terms tCodes forms fCodes tDepths fDepths = true) :
    checkFEqR forms (mkTEqR terms) (mkFEqR terms forms) = true := by
  unfold checkFEqR
  rw [List.all_eq_true]
  intro row hrow
  have hp1_ex :
      ∃ p1 < forms.length, ∃ p2 < forms.length, row = [p1, p2] ∧ decodeForm terms forms p1 = decodeForm terms forms p2 := by
    classical
    unfold mkFEqR at hrow
    simp only [List.mem_flatMap, List.mem_range] at hrow
    obtain ⟨p1, hp1, p2, hp2, h⟩ := hrow
    split_ifs at h with heq
    · simp only [List.mem_singleton] at h; exact ⟨p1, hp1, p2, hp2, h, heq⟩
    · simp at h
  obtain ⟨p1, hp1, p2, hp2, rfl, heq⟩ := hp1_ex
  simp only [nthNat_cons_zero, nthNat_cons_succ, List.length_cons, List.length_nil,
    Nat.reduceAdd, decide_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
  rcases checkForms_node_spec hf_chk hp1 with
    ⟨h0, hlen1, _⟩ | ⟨h1, hlen1, ht1a, ht1b, _⟩ | ⟨h2, hlen1, hlt1, _⟩ |
    ⟨h3, hlen1, hp1a, hp1b, _⟩ | ⟨h4, hlen1, hp1b, _⟩
  · rcases checkForms_node_spec hf_chk hp2 with
      ⟨h0', hlen2, _⟩ | ⟨h1', _, _, _, _⟩ | ⟨h2', _, _, _⟩ | ⟨h3', _, hp2a, hp2b, _⟩ | ⟨h4', _, hp2b, _⟩
    · simp [h0, h0', hlen1, hlen2]
    · rw [decodeForm_falsum h0, decodeForm_equal h1'] at heq; cases heq
    · rw [decodeForm_falsum h0, decodeForm_rel h2'] at heq; cases heq
    · rw [decodeForm_falsum h0, decodeForm_imp h3' hp2a hp2b] at heq; cases heq
    · rw [decodeForm_falsum h0, decodeForm_all h4' hp2b] at heq; cases heq
  · rcases checkForms_node_spec hf_chk hp2 with
      ⟨h0', _⟩ | ⟨h1', hlen2, ht2a, ht2b, _⟩ | ⟨h2', _, _, _⟩ | ⟨h3', _, hp2a, hp2b, _⟩ | ⟨h4', _, hp2b, _⟩
    · rw [decodeForm_equal h1, decodeForm_falsum h0'] at heq; cases heq
    · rw [decodeForm_equal h1, decodeForm_equal h1'] at heq
      injection heq with ea eb
      simp only [h1, show (1 : ℕ) ≠ 0 by omega, decide_false, decide_true, Bool.false_eq_true,
        ite_false, ite_true, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨decide_eq_true hlen1, decide_eq_true hlen2⟩, decide_eq_true h1'⟩, memRow_iff.mpr (mem_mkTEqR_iff.mpr ⟨ht1a, ht2a, ea⟩)⟩,
        memRow_iff.mpr (mem_mkTEqR_iff.mpr ⟨ht1b, ht2b, eb⟩)⟩
    · rw [decodeForm_equal h1, decodeForm_rel h2'] at heq; cases heq
    · rw [decodeForm_equal h1, decodeForm_imp h3' hp2a hp2b] at heq; cases heq
    · rw [decodeForm_equal h1, decodeForm_all h4' hp2b] at heq; cases heq
  · rcases checkForms_node_spec hf_chk hp2 with
      ⟨h0', _⟩ | ⟨h1', _, _, _, _⟩ | ⟨h2', hlen2, hlt2, _⟩ | ⟨h3', _, hp2a, hp2b, _⟩ | ⟨h4', _, hp2b, _⟩
    · rw [decodeForm_rel h2, decodeForm_falsum h0'] at heq; cases heq
    · rw [decodeForm_rel h2, decodeForm_equal h1'] at heq; cases heq
    · rw [decodeForm_rel h2, decodeForm_rel h2'] at heq
      injection heq with hrname hargs
      have hlen_eq : ((nthList forms p1).drop 2).length = ((nthList forms p2).drop 2).length := by
        have := congrArg List.length hargs; simpa [List.length_map] using this
      simp only [h2, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, decide_false, decide_true,
        Bool.false_eq_true, ite_false, ite_true, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨⟨⟨decide_eq_true hlen1, decide_eq_true hlen2⟩, decide_eq_true h2'⟩, decide_eq_true hrname⟩, decide_eq_true hlen_eq⟩, ?_⟩
      rw [List.all_eq_true]
      rintro ⟨a, a'⟩ hzip
      obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hzip
      rw [List.length_zip] at hj; rw [List.getElem_zip] at hj_eq
      have hja : j < ((nthList forms p1).drop 2).length := by omega
      have hja' : j < ((nthList forms p2).drop 2).length := by omega
      have ha_eq : a = ((nthList forms p1).drop 2)[j] := (Prod.mk.inj hj_eq).1.symm
      have ha'_eq : a' = ((nthList forms p2).drop 2)[j] := (Prod.mk.inj hj_eq).2.symm
      subst ha_eq; subst ha'_eq
      have heqj : decodeTerm terms ((nthList forms p1).drop 2)[j] =
          decodeTerm terms ((nthList forms p2).drop 2)[j] := by
        have := congrArg (fun l => l[j]?) hargs
        simp only [List.getElem?_map, List.getElem?_eq_getElem hja, List.getElem?_eq_getElem hja',
          Option.map_some, Option.some.injEq] at this
        exact this
      exact memRow_iff.mpr (mem_mkTEqR_iff.mpr ⟨hlt1 _ (List.getElem_mem hja), hlt2 _ (List.getElem_mem hja'), heqj⟩)
    · rw [decodeForm_rel h2, decodeForm_imp h3' hp2a hp2b] at heq; cases heq
    · rw [decodeForm_rel h2, decodeForm_all h4' hp2b] at heq; cases heq
  · rcases checkForms_node_spec hf_chk hp2 with
      ⟨h0', _⟩ | ⟨h1', _, _, _, _⟩ | ⟨h2', _, _, _⟩ | ⟨h3', hlen2, hp2a, hp2b, _⟩ | ⟨h4', _, hp2b, _⟩
    · rw [decodeForm_imp h3 hp1a hp1b, decodeForm_falsum h0'] at heq; cases heq
    · rw [decodeForm_imp h3 hp1a hp1b, decodeForm_equal h1'] at heq; cases heq
    · rw [decodeForm_imp h3 hp1a hp1b, decodeForm_rel h2'] at heq; cases heq
    · rw [decodeForm_imp h3 hp1a hp1b, decodeForm_imp h3' hp2a hp2b] at heq
      injection heq with ea eb
      simp only [h3, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega,
        decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨⟨⟨decide_eq_true hlen1, decide_eq_true hlen2⟩, decide_eq_true h3'⟩, decide_eq_true hp1a⟩, decide_eq_true hp1b⟩,
        memRow_iff.mpr (mem_mkFEqR_iff.mpr ⟨lt_trans hp1a hp1, lt_trans hp2a hp2, ea⟩)⟩,
        memRow_iff.mpr (mem_mkFEqR_iff.mpr ⟨lt_trans hp1b hp1, lt_trans hp2b hp2, eb⟩)⟩
    · rw [decodeForm_imp h3 hp1a hp1b, decodeForm_all h4' hp2b] at heq; cases heq
  · rcases checkForms_node_spec hf_chk hp2 with
      ⟨h0', _⟩ | ⟨h1', _, _, _, _⟩ | ⟨h2', _, _, _⟩ | ⟨h3', _, hp2a, hp2b, _⟩ | ⟨h4', hlen2, hp2b, _⟩
    · rw [decodeForm_all h4 hp1b, decodeForm_falsum h0'] at heq; cases heq
    · rw [decodeForm_all h4 hp1b, decodeForm_equal h1'] at heq; cases heq
    · rw [decodeForm_all h4 hp1b, decodeForm_rel h2'] at heq; cases heq
    · rw [decodeForm_all h4 hp1b, decodeForm_imp h3' hp2a hp2b] at heq; cases heq
    · rw [decodeForm_all h4 hp1b, decodeForm_all h4' hp2b] at heq
      injection heq with hname eb
      simp only [h4, show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega, show (4 : ℕ) ≠ 2 by omega,
        show (4 : ℕ) ≠ 3 by omega, decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨⟨decide_eq_true hlen1, decide_eq_true hlen2⟩, decide_eq_true h4'⟩, decide_eq_true hname⟩, decide_eq_true hp1b⟩,
        memRow_iff.mpr (mem_mkFEqR_iff.mpr ⟨lt_trans hp1b hp1, lt_trans hp2b hp2, eb⟩)⟩

end H1Bridge


-- ===== H1_final.lean =====
-- ===== H1Final: Phase-1 Pool builder + checkAllW_complete + OMA.solution =====
namespace H1Bridge

open FirstOrder FirstOrder.Language OMA.S_mo_483443 H1Proof H1Comp H1Valid

-- Phase-1 pool state (terms/forms/caches/vars/hyps/proofLines/proofJust)
structure Pool where
  terms      : List (List ℕ) := []
  tCodes     : List (List ℕ) := []
  tDepths    : List ℕ := []
  forms      : List (List ℕ) := []
  fCodes     : List (List ℕ) := []
  fDepths    : List ℕ := []
  tCache     : List (FTerm × ℕ) := []
  fCache     : List (FForm × ℕ) := []
  vars       : List ℕ := []
  hyps       : List (List ℕ) := []
  proofJust  : List (List ℕ) := []
  proofLines : List ℕ := []

def Pool.tCanon (P : Pool) : List ℕ := P.tCache.map Prod.snd
def Pool.fCanon (P : Pool) : List ℕ := P.fCache.map Prod.snd

structure PoolInv {L : FirstOrder.Language.{0, 0}}
    (funList : List (Σ k, L.Functions k)) (relList : List (Σ k, L.Relations k))
    (fId : (k : ℕ) → L.Functions k → ℕ) (rId : (k : ℕ) → L.Relations k → ℕ)
    (c_T : Nat.Partrec.Code) (P : Pool) : Prop where
  ht_chk : checkTerms (mkSymTbl funList fId (symIdx funList)) P.terms P.tCodes P.tDepths = true
  hf_chk : checkForms (mkSymTbl relList rId (symIdx relList)) P.terms P.tCodes P.forms P.fCodes P.tDepths P.fDepths = true
  htc : ∀ e ∈ P.tCache, e.2 < P.terms.length ∧ decodeTerm P.terms e.2 = e.1
  hfc : ∀ e ∈ P.fCache, e.2 < P.forms.length ∧ decodeForm P.terms P.forms e.2 = e.1
  ht_inj : ∀ e₁ ∈ P.tCache, ∀ e₂ ∈ P.tCache, e₁.2 = e₂.2 ↔ e₁.1 = e₂.1
  hf_inj : ∀ e₁ ∈ P.fCache, ∀ e₂ ∈ P.fCache, e₁.2 = e₂.2 ↔ e₁.1 = e₂.1
  ht_cl : ∀ e ∈ P.tCache, ∀ a ∈ (nthList P.terms e.2).drop 2, a ∈ P.tCanon
  hf_tcl : ∀ e ∈ P.fCache,
    (nthNat (nthList P.forms e.2) 0 = 1 → nthNat (nthList P.forms e.2) 1 ∈ P.tCanon ∧ nthNat (nthList P.forms e.2) 2 ∈ P.tCanon) ∧
    (nthNat (nthList P.forms e.2) 0 = 2 → ∀ a ∈ (nthList P.forms e.2).drop 2, a ∈ P.tCanon)
  hf_fcl : ∀ e ∈ P.fCache,
    (nthNat (nthList P.forms e.2) 0 = 3 → nthNat (nthList P.forms e.2) 1 ∈ P.fCanon ∧ nthNat (nthList P.forms e.2) 2 ∈ P.fCanon) ∧
    (nthNat (nthList P.forms e.2) 0 = 4 → nthNat (nthList P.forms e.2) 2 ∈ P.fCanon)
  hbind : ∀ p < P.forms.length, nthNat (nthList P.forms p) 0 = 4 → nthNat (nthList P.forms p) 1 ∈ P.vars
  hhyp : checkHyps c_T P.fCodes P.hyps P.fDepths = true

-- Helper: `PoolInv` gives `ht_lt`, `hf_tlt`, `tCanon` and `fCanon` properties directly
lemma PoolInv.ht_len {L : FirstOrder.Language.{0, 0}} {funList : List (Σ k, L.Functions k)}
    {relList : List (Σ k, L.Relations k)} {fId : (k : ℕ) → L.Functions k → ℕ}
    {rId : (k : ℕ) → L.Relations k → ℕ} {c_T : Nat.Partrec.Code} {P : Pool}
    (h : PoolInv funList relList fId rId c_T P) :
    P.terms.length = P.tCodes.length ∧ P.terms.length = P.tDepths.length := by
  have ht := h.ht_chk
  unfold checkTerms at ht
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
  exact ht.1

lemma PoolInv.hf_len {L : FirstOrder.Language.{0, 0}} {funList : List (Σ k, L.Functions k)}
    {relList : List (Σ k, L.Relations k)} {fId : (k : ℕ) → L.Functions k → ℕ}
    {rId : (k : ℕ) → L.Relations k → ℕ} {c_T : Nat.Partrec.Code} {P : Pool}
    (h : PoolInv funList relList fId rId c_T P) :
    P.forms.length = P.fCodes.length ∧ P.forms.length = P.fDepths.length := by
  have hf := h.hf_chk
  unfold checkForms at hf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
  exact hf.1

lemma PoolInv.ht_lt {L : FirstOrder.Language.{0, 0}} {funList : List (Σ k, L.Functions k)}
    {relList : List (Σ k, L.Relations k)} {fId : (k : ℕ) → L.Functions k → ℕ}
    {rId : (k : ℕ) → L.Relations k → ℕ} {c_T : Nat.Partrec.Code} {P : Pool}
    (h : PoolInv funList relList fId rId c_T P) :
    ∀ j < P.terms.length, ∀ a ∈ (nthList P.terms j).drop 2, a < j := by
  intro j hj a ha
  rcases checkTerms_node_spec h.ht_chk hj with ⟨h0, hlen, _⟩ | ⟨_, _, hlt, _⟩ | ⟨_, hlen, _⟩
  · have : (nthList P.terms j).drop 2 = [] := List.drop_eq_nil_of_le (by omega)
    rw [this] at ha; simp at ha
  · exact hlt a ha
  · have : (nthList P.terms j).drop 2 = [] := List.drop_eq_nil_of_le (by omega)
    rw [this] at ha; simp at ha

lemma PoolInv.hf_tlt {L : FirstOrder.Language.{0, 0}} {funList : List (Σ k, L.Functions k)}
    {relList : List (Σ k, L.Relations k)} {fId : (k : ℕ) → L.Functions k → ℕ}
    {rId : (k : ℕ) → L.Relations k → ℕ} {c_T : Nat.Partrec.Code} {P : Pool}
    (h : PoolInv funList relList fId rId c_T P) :
    ∀ j < P.forms.length,
      (nthNat (nthList P.forms j) 0 = 1 → nthNat (nthList P.forms j) 1 < P.terms.length ∧ nthNat (nthList P.forms j) 2 < P.terms.length) ∧
      (nthNat (nthList P.forms j) 0 = 2 → ∀ a ∈ (nthList P.forms j).drop 2, a < P.terms.length) := by
  intro j hj
  rcases checkForms_node_spec h.hf_chk hj with ⟨h0, _⟩ | ⟨h1, _, ht1, ht2, _⟩ | ⟨h2, _, hlt, _⟩ | ⟨h3, _⟩ | ⟨h4, _⟩
  · exact ⟨by omega, by omega⟩
  · exact ⟨fun _ => ⟨ht1, ht2⟩, by omega⟩
  · exact ⟨by omega, fun _ => hlt⟩
  · exact ⟨by omega, by omega⟩
  · exact ⟨by omega, by omega⟩

lemma PoolInv.empty {L : FirstOrder.Language.{0, 0}}
    (funList : List (Σ k, L.Functions k)) (relList : List (Σ k, L.Relations k))
    (fId : (k : ℕ) → L.Functions k → ℕ) (rId : (k : ℕ) → L.Relations k → ℕ)
    (c_T : Nat.Partrec.Code) :
    PoolInv funList relList fId rId c_T {} where
  ht_chk := by simp [checkTerms]
  hf_chk := by simp [checkForms]
  htc := by simp
  hfc := by simp
  ht_inj := by simp
  hf_inj := by simp
  ht_cl := by simp
  hf_tcl := by simp
  hf_fcl := by simp
  hbind := by simp
  hhyp := by simp [checkHyps]

-- Extension relation between pools (pure append, caches & vars & hyps only grow)
structure PoolExt (P Q : Pool) : Prop where
  terms : ∃ ex, Q.terms = P.terms ++ ex
  tCodes : ∃ ex, Q.tCodes = P.tCodes ++ ex
  tDepths : ∃ ex, Q.tDepths = P.tDepths ++ ex
  forms : ∃ ex, Q.forms = P.forms ++ ex
  fCodes : ∃ ex, Q.fCodes = P.fCodes ++ ex
  fDepths : ∃ ex, Q.fDepths = P.fDepths ++ ex
  tCache : ∀ e ∈ P.tCache, e ∈ Q.tCache
  fCache : ∀ e ∈ P.fCache, e ∈ Q.fCache
  vars : ∀ x ∈ P.vars, x ∈ Q.vars
  hyps : ∀ r ∈ P.hyps, r ∈ Q.hyps

lemma PoolExt.refl (P : Pool) : PoolExt P P where
  terms := ⟨[], by simp⟩
  tCodes := ⟨[], by simp⟩
  tDepths := ⟨[], by simp⟩
  forms := ⟨[], by simp⟩
  fCodes := ⟨[], by simp⟩
  fDepths := ⟨[], by simp⟩
  tCache := fun _ h => h
  fCache := fun _ h => h
  vars := fun _ h => h
  hyps := fun _ h => h

lemma PoolExt.trans {P Q R : Pool} (h1 : PoolExt P Q) (h2 : PoolExt Q R) : PoolExt P R where
  terms := by rcases h1.terms with ⟨e1, he1⟩; rcases h2.terms with ⟨e2, he2⟩; exact ⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩
  tCodes := by rcases h1.tCodes with ⟨e1, he1⟩; rcases h2.tCodes with ⟨e2, he2⟩; exact ⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩
  tDepths := by rcases h1.tDepths with ⟨e1, he1⟩; rcases h2.tDepths with ⟨e2, he2⟩; exact ⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩
  forms := by rcases h1.forms with ⟨e1, he1⟩; rcases h2.forms with ⟨e2, he2⟩; exact ⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩
  fCodes := by rcases h1.fCodes with ⟨e1, he1⟩; rcases h2.fCodes with ⟨e2, he2⟩; exact ⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩
  fDepths := by rcases h1.fDepths with ⟨e1, he1⟩; rcases h2.fDepths with ⟨e2, he2⟩; exact ⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩
  tCache := fun e he => h2.tCache e (h1.tCache e he)
  fCache := fun e he => h2.fCache e (h1.fCache e he)
  vars := fun x hx => h2.vars x (h1.vars x hx)
  hyps := fun r hr => h2.hyps r (h1.hyps r hr)

lemma PoolExt.nthList_tCodes {P Q : Pool} (h : PoolExt P Q) {i : ℕ} (hi : i < P.tCodes.length) :
    nthList Q.tCodes i = nthList P.tCodes i := by
  rcases h.tCodes with ⟨ex, he⟩; rw [he]; exact nthList_append_left hi

lemma PoolExt.nthNat_tDepths {P Q : Pool} (h : PoolExt P Q) {i : ℕ} (hi : i < P.tDepths.length) :
    nthNat Q.tDepths i = nthNat P.tDepths i := by
  rcases h.tDepths with ⟨ex, he⟩; rw [he]; exact nthNat_append_left hi

lemma PoolExt.terms_len {P Q : Pool} (h : PoolExt P Q) : P.terms.length ≤ Q.terms.length := by
  rcases h.terms with ⟨ex, he⟩; rw [he]; simp

lemma PoolExt.forms_len {P Q : Pool} (h : PoolExt P Q) : P.forms.length ≤ Q.forms.length := by
  rcases h.forms with ⟨ex, he⟩; rw [he]; simp

lemma PoolExt.nthList_terms {P Q : Pool} (h : PoolExt P Q) {i : ℕ} (hi : i < P.terms.length) :
    nthList Q.terms i = nthList P.terms i := by
  rcases h.terms with ⟨ex, he⟩; rw [he]; exact nthList_append_left hi

lemma PoolExt.nthList_forms {P Q : Pool} (h : PoolExt P Q) {i : ℕ} (hi : i < P.forms.length) :
    nthList Q.forms i = nthList P.forms i := by
  rcases h.forms with ⟨ex, he⟩; rw [he]; exact nthList_append_left hi

lemma PoolExt.nthList_fCodes {P Q : Pool} (h : PoolExt P Q) {i : ℕ} (hi : i < P.fCodes.length) :
    nthList Q.fCodes i = nthList P.fCodes i := by
  rcases h.fCodes with ⟨ex, he⟩; rw [he]; exact nthList_append_left hi

lemma PoolExt.nthNat_fDepths {P Q : Pool} (h : PoolExt P Q) {i : ℕ} (hi : i < P.fDepths.length) :
    nthNat Q.fDepths i = nthNat P.fDepths i := by
  rcases h.fDepths with ⟨ex, he⟩; rw [he]; exact nthNat_append_left hi

lemma PoolExt.decodeTerm_eq {L : FirstOrder.Language.{0, 0}} {funList : List (Σ k, L.Functions k)}
    {relList : List (Σ k, L.Relations k)} {fId : (k : ℕ) → L.Functions k → ℕ}
    {rId : (k : ℕ) → L.Relations k → ℕ} {c_T : Nat.Partrec.Code} {P Q : Pool}
    (hP : PoolInv funList relList fId rId c_T P) (hext : PoolExt P Q)
    {i : ℕ} (hi : i < P.terms.length) :
    decodeTerm Q.terms i = decodeTerm P.terms i := by
  rcases hext.terms with ⟨ex, he⟩; rw [he]
  exact decodeTerm_append i hi hP.ht_lt

lemma PoolExt.decodeForm_eq {L : FirstOrder.Language.{0, 0}} {funList : List (Σ k, L.Functions k)}
    {relList : List (Σ k, L.Relations k)} {fId : (k : ℕ) → L.Functions k → ℕ}
    {rId : (k : ℕ) → L.Relations k → ℕ} {c_T : Nat.Partrec.Code} {P Q : Pool}
    (hP : PoolInv funList relList fId rId c_T P) (hext : PoolExt P Q)
    {i : ℕ} (hi : i < P.forms.length) :
    decodeForm Q.terms Q.forms i = decodeForm P.terms P.forms i := by
  rcases hext.terms with ⟨te, hte⟩; rcases hext.forms with ⟨fe, hfe⟩
  rw [hte, hfe]
  exact decodeForm_append hP.ht_lt hP.hf_tlt i hi

-- Helper: push a canonical/scoped term node into `Pool`
lemma push_term_inv {L : FirstOrder.Language.{0, 0}}
    {funList : List (Σ k, L.Functions k)} {relList : List (Σ k, L.Relations k)}
    {fId : (k : ℕ) → L.Functions k → ℕ} {rId : (k : ℕ) → L.Relations k → ℕ}
    {c_T : Nat.Partrec.Code} {P : Pool}
    (hP : PoolInv funList relList fId rId c_T P)
    (node code : List ℕ) (d : ℕ)
    (hnew :
      let i := P.terms.length
      let tag := nthNat node 0
      (tag = 0 ∧ node.length = 2 ∧
        (d ≠ 0 → nthNat node 1 < d - 1 ∧ code = [0, nthNat node 1])) ∨
      (tag = 1 ∧ 2 ≤ node.length ∧ (∀ a ∈ node.drop 2, a < i) ∧
        (d ≠ 0 → (∀ a ∈ node.drop 2, nthNat P.tDepths a = d) ∧
          ∃ row ∈ mkSymTbl funList fId (symIdx funList), row.length = 3 ∧ nthNat row 0 = (node.drop 2).length ∧
            nthNat row 2 = nthNat node 1 ∧
            code = [1, (node.drop 2).length, nthNat row 1] ++ gatherCodes P.tCodes (node.drop 2))) ∨
      (tag = 5 ∧ node.length = 2 ∧ d = 0)) :
    let Q : Pool := { P with terms := P.terms ++ [node], tCodes := P.tCodes ++ [code], tDepths := P.tDepths ++ [d] }
    PoolInv funList relList fId rId c_T Q ∧ PoolExt P Q := by
  intro Q
  have ⟨hl1, hl2⟩ := hP.ht_len
  have hext : PoolExt P Q := ⟨⟨[node], rfl⟩, ⟨[code], rfl⟩, ⟨[d], rfl⟩, ⟨[], by simp [Q]⟩, ⟨[], by simp [Q]⟩, ⟨[], by simp [Q]⟩,
    fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩
  refine ⟨{
    ht_chk := checkTerms_push hP.ht_chk hnew
    hf_chk := checkForms_push_term hl1 hl2 hP.hf_chk
    htc := fun e he => by
      obtain ⟨hlt, hdec⟩ := hP.htc e he
      exact ⟨by simp [Q]; omega, by rw [decodeTerm_append _ hlt hP.ht_lt, hdec]⟩
    hfc := fun e he => by
      obtain ⟨hlt, hdec⟩ := hP.hfc e he
      exact ⟨hlt, by simpa [Q] using (decodeForm_append (fExtra := []) hP.ht_lt hP.hf_tlt e.2 hlt).trans hdec⟩
    ht_inj := hP.ht_inj
    hf_inj := hP.hf_inj
    ht_cl := fun e he a ha => by
      rw [nthList_append_left (hP.htc e he).1] at ha; exact hP.ht_cl e he a ha
    hf_tcl := hP.hf_tcl
    hf_fcl := hP.hf_fcl
    hbind := hP.hbind
    hhyp := hP.hhyp
  }, hext⟩

-- Helper: push a canonical/scoped formula node into `Pool`
lemma push_form_inv {L : FirstOrder.Language.{0, 0}}
    {funList : List (Σ k, L.Functions k)} {relList : List (Σ k, L.Relations k)}
    {fId : (k : ℕ) → L.Functions k → ℕ} {rId : (k : ℕ) → L.Relations k → ℕ}
    {c_T : Nat.Partrec.Code} {P : Pool}
    (hP : PoolInv funList relList fId rId c_T P)
    (node code : List ℕ) (d : ℕ)
    (hnew :
      let i := P.forms.length
      let tag := nthNat node 0
      (tag = 0 ∧ node.length = 1 ∧ (d ≠ 0 → code = [0])) ∨
      (tag = 1 ∧ node.length = 3 ∧ nthNat node 1 < P.terms.length ∧ nthNat node 2 < P.terms.length ∧
        (d ≠ 0 → nthNat P.tDepths (nthNat node 1) = d ∧ nthNat P.tDepths (nthNat node 2) = d ∧
          code = [1] ++ nthList P.tCodes (nthNat node 1) ++ nthList P.tCodes (nthNat node 2))) ∨
      (tag = 2 ∧ 2 ≤ node.length ∧ (∀ a ∈ node.drop 2, a < P.terms.length) ∧
        (d ≠ 0 → (∀ a ∈ node.drop 2, nthNat P.tDepths a = d) ∧
          ∃ row ∈ mkSymTbl relList rId (symIdx relList), row.length = 3 ∧ nthNat row 0 = (node.drop 2).length ∧
            nthNat row 2 = nthNat node 1 ∧
            code = [2, (node.drop 2).length, nthNat row 1] ++ gatherCodes P.tCodes (node.drop 2))) ∨
      (tag = 3 ∧ node.length = 3 ∧ nthNat node 1 < i ∧ nthNat node 2 < i ∧
        (d ≠ 0 → nthNat P.fDepths (nthNat node 1) = d ∧ nthNat P.fDepths (nthNat node 2) = d ∧
          code = [3] ++ nthList P.fCodes (nthNat node 1) ++ nthList P.fCodes (nthNat node 2))) ∨
      (tag = 4 ∧ node.length = 3 ∧ nthNat node 2 < i ∧
        (d ≠ 0 → nthNat node 1 = d - 1 ∧ nthNat P.fDepths (nthNat node 2) = d + 1 ∧
          code = 4 :: nthList P.fCodes (nthNat node 2)))) :
    let vars' := if nthNat node 0 = 4 then nthNat node 1 :: P.vars else P.vars
    let Q : Pool := { P with forms := P.forms ++ [node], fCodes := P.fCodes ++ [code], fDepths := P.fDepths ++ [d], vars := vars' }
    PoolInv funList relList fId rId c_T Q ∧ PoolExt P Q := by
  intro vars' Q
  have ⟨hl1, hl2⟩ := hP.hf_len
  have hext : PoolExt P Q := ⟨⟨[], by simp [Q]⟩, ⟨[], by simp [Q]⟩, ⟨[], by simp [Q]⟩, ⟨[node], rfl⟩, ⟨[code], rfl⟩, ⟨[d], rfl⟩,
    fun _ h => h, fun _ h => h,
    fun x hx => by dsimp [Q, vars']; split_ifs <;> simp [hx],
    fun _ h => h⟩
  refine ⟨{
    ht_chk := hP.ht_chk
    hf_chk := checkForms_push_form hP.hf_chk hnew
    htc := hP.htc
    hfc := fun e he => by
      obtain ⟨hlt, hdec⟩ := hP.hfc e he
      exact ⟨by simp [Q]; omega, by simpa [Q] using (decodeForm_append (tExtra := []) hP.ht_lt hP.hf_tlt e.2 hlt).trans hdec⟩
    ht_inj := hP.ht_inj
    hf_inj := hP.hf_inj
    ht_cl := hP.ht_cl
    hf_tcl := fun e he => by
      rw [nthList_append_left (hP.hfc e he).1]; exact hP.hf_tcl e he
    hf_fcl := fun e he => by
      rw [nthList_append_left (hP.hfc e he).1]; exact hP.hf_fcl e he
    hbind := fun p hp htag => by
      simp only [Q, List.length_append, List.length_singleton] at hp ⊢
      by_cases hlt : p < P.forms.length
      · rw [nthList_append_left hlt] at htag ⊢
        have := hP.hbind p hlt htag
        dsimp [vars']; split_ifs <;> simp [this]
      · have heq : p = P.forms.length := by omega
        subst heq
        have hn : nthList (P.forms ++ [node]) P.forms.length = node := by simp [nthList]
        rw [hn] at htag ⊢
        simp [vars', htag]
    hhyp := by
      have hh := hP.hhyp
      unfold checkHyps at hh ⊢
      rw [List.all_eq_true] at hh ⊢
      intro row hrow
      have hr := hh row hrow
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_append, List.length_singleton] at hr ⊢
      have hfi : nthNat row 0 < P.fCodes.length := hr.1.1.2
      rw [nthNat_append_left (by omega : nthNat row 0 < P.fDepths.length),
          nthList_append_left hfi]
      exact ⟨⟨⟨hr.1.1.1, by simp [Q]; omega⟩, hr.1.2⟩, hr.2⟩
  }, hext⟩

end H1Bridge


-- ===== H1_emit.lean =====
-- ===== H1Emit: emitTerm =====
namespace H1Bridge

open FirstOrder FirstOrder.Language OMA.S_mo_483443 H1Proof H1Comp H1Valid

-- ---------------------------------------------------------------------------
-- 6. Phase-1 emit helpers
-- ---------------------------------------------------------------------------

lemma emitTerm {L : FirstOrder.Language.{0, 0}}
    {funList : List (Σ k, L.Functions k)} {relList : List (Σ k, L.Relations k)}
    {fId : (k : ℕ) → L.Functions k → ℕ} {rId : (k : ℕ) → L.Relations k → ℕ}
    {c_T : Nat.Partrec.Code}
    (t : FTerm) :
    ∀ {P : Pool}, PoolInv funList relList fId rId c_T P →
      ∃ (Q : Pool) (idx : ℕ),
        PoolInv funList relList fId rId c_T Q ∧
        PoolExt P Q ∧
        idx ∈ Q.tCanon ∧
        (t, idx) ∈ Q.tCache ∧
        idx < Q.terms.length ∧
        decodeTerm Q.terms idx = t := by
  classical
  have emitAll : ∀ (ts : List FTerm),
      (∀ u ∈ ts, ∀ {P : Pool}, PoolInv funList relList fId rId c_T P →
        ∃ (Q : Pool) (idx : ℕ),
          PoolInv funList relList fId rId c_T Q ∧ PoolExt P Q ∧
          idx ∈ Q.tCanon ∧ (u, idx) ∈ Q.tCache ∧ idx < Q.terms.length ∧ decodeTerm Q.terms idx = u) →
      ∀ {P : Pool}, PoolInv funList relList fId rId c_T P →
        ∃ (Q : Pool) (idxs : List ℕ),
          PoolInv funList relList fId rId c_T Q ∧ PoolExt P Q ∧
          (∀ i ∈ idxs, i ∈ Q.tCanon) ∧
          (∀ i ∈ idxs, i < Q.terms.length) ∧
          idxs.map (decodeTerm Q.terms) = ts := by
    intro ts
    induction ts with
    | nil =>
        intro _ P hP
        exact ⟨P, [], hP, PoolExt.refl P, by simp, by simp, rfl⟩
    | cons u us ih =>
        intro hts P hP
        obtain ⟨Q1, idx, hQ1, hext1, hcan1, _, hlt1, hdec1⟩ := hts u (by simp) hP
        obtain ⟨Q2, idxs, hQ2, hext2, hcan2, hlt2, hdec2⟩ :=
          ih (fun v hv => hts v (by simp [hv])) hQ1
        have hlt1' : idx < Q2.terms.length := lt_of_lt_of_le hlt1 hext2.terms_len
        have hdec1' : decodeTerm Q2.terms idx = u :=
          (hext2.decodeTerm_eq hQ1 hlt1).trans hdec1
        have hcan1' : idx ∈ Q2.tCanon := by
          unfold Pool.tCanon at hcan1 ⊢
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hcan1
          exact List.mem_map.mpr ⟨e, hext2.tCache e he, rfl⟩
        refine ⟨Q2, idx :: idxs, hQ2, hext1.trans hext2, ?_, ?_, ?_⟩
        · intro i hi; rcases List.mem_cons.mp hi with rfl | hi'
          · exact hcan1'
          · exact hcan2 i hi'
        · intro i hi; rcases List.mem_cons.mp hi with rfl | hi'
          · exact hlt1'
          · exact hlt2 i hi'
        · simp [hdec1', hdec2]
  cases t with
  | var x =>
      intro P hP
      by_cases hhit : ∃ e ∈ P.tCache, e.1 = .var x
      · obtain ⟨⟨_, idx⟩, hmem, rfl⟩ := hhit
        obtain ⟨hlt, hdec⟩ := hP.htc (.var x, idx) hmem
        exact ⟨P, idx, hP, PoolExt.refl P, List.mem_map.mpr ⟨(_, _), hmem, rfl⟩, hmem, hlt, hdec⟩
      · obtain ⟨hQ0, hext0⟩ :=
          push_term_inv hP [0, x] [] 0 (Or.inl ⟨rfl, rfl, fun h => absurd rfl h⟩)
        let idx := P.terms.length
        let Q0 : Pool := { P with terms := P.terms ++ [ [0, x] ], tCodes := P.tCodes ++ [ [] ], tDepths := P.tDepths ++ [0] }
        let Q : Pool := { Q0 with tCache := (.var x, idx) :: Q0.tCache }
        have hnew_lt : idx < Q0.terms.length := by simp [Q0, idx]
        have hnew_node : nthList Q0.terms idx = [0, x] := by simp [Q0, idx, nthList]
        have hnew_dec : decodeTerm Q0.terms idx = .var x := by
          rw [decodeTerm_var (by simp [hnew_node, nthNat])]; simp [hnew_node, nthNat]
        have hQ_inv : PoolInv funList relList fId rId c_T Q := {
          ht_chk := hQ0.ht_chk
          hf_chk := hQ0.hf_chk
          htc := fun e he => by
            rcases List.mem_cons.mp he with rfl | he'
            · exact ⟨hnew_lt, hnew_dec⟩
            · exact hQ0.htc e he'
          hfc := hQ0.hfc
          ht_inj := fun e₁ he₁ e₂ he₂ => by
            rcases List.mem_cons.mp he₁ with rfl | he₁' <;> rcases List.mem_cons.mp he₂ with rfl | he₂'
            · simp
            · have hlt₂ := (hP.htc e₂ he₂').1
              constructor
              · intro h; omega
              · intro h; exact absurd ⟨e₂, he₂', h.symm⟩ hhit
            · have hlt₁ := (hP.htc e₁ he₁').1
              constructor
              · intro h; omega
              · intro h; exact absurd ⟨e₁, he₁', h⟩ hhit
            · exact hP.ht_inj e₁ he₁' e₂ he₂'
          hf_inj := hQ0.hf_inj
          ht_cl := fun e he a ha => by
            rcases List.mem_cons.mp he with rfl | he'
            · change a ∈ (nthList Q0.terms idx).drop 2 at ha
              rw [hnew_node] at ha; simp at ha
            · have := hQ0.ht_cl e he' a ha
              exact List.mem_map.mpr (by
                obtain ⟨e', he'', rfl⟩ := List.mem_map.mp this
                exact ⟨e', List.mem_cons_of_mem _ he'', rfl⟩)
          hf_tcl := fun e he => by
            have lift_c : ∀ x ∈ P.tCanon, x ∈ Q.tCanon := fun x hx => by
              obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
              exact List.mem_map.mpr ⟨e', List.mem_cons_of_mem _ he', rfl⟩
            exact ⟨fun h => ⟨lift_c _ ((hQ0.hf_tcl e he).1 h).1, lift_c _ ((hQ0.hf_tcl e he).1 h).2⟩,
                   fun h a ha => lift_c _ ((hQ0.hf_tcl e he).2 h a ha)⟩
          hf_fcl := hQ0.hf_fcl
          hbind := hQ0.hbind
          hhyp := hQ0.hhyp
        }
        have hext : PoolExt P Q := ⟨hext0.terms, hext0.tCodes, hext0.tDepths, hext0.forms, hext0.fCodes, hext0.fDepths,
          fun e he => List.mem_cons_of_mem _ he, hext0.fCache, hext0.vars, hext0.hyps⟩
        exact ⟨Q, idx, hQ_inv, hext,
          List.mem_map.mpr ⟨(.var x, idx), List.mem_cons_self, rfl⟩,
          List.mem_cons_self, hnew_lt, hnew_dec⟩
  | cst c =>
      intro P hP
      by_cases hhit : ∃ e ∈ P.tCache, e.1 = .cst c
      · obtain ⟨⟨_, idx⟩, hmem, rfl⟩ := hhit
        obtain ⟨hlt, hdec⟩ := hP.htc (.cst c, idx) hmem
        exact ⟨P, idx, hP, PoolExt.refl P, List.mem_map.mpr ⟨(_, _), hmem, rfl⟩, hmem, hlt, hdec⟩
      · obtain ⟨hQ0, hext0⟩ :=
          push_term_inv hP [5, c] [] 0 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
        let idx := P.terms.length
        let Q0 : Pool := { P with terms := P.terms ++ [ [5, c] ], tCodes := P.tCodes ++ [ [] ], tDepths := P.tDepths ++ [0] }
        let Q : Pool := { Q0 with tCache := (.cst c, idx) :: Q0.tCache }
        have hnew_lt : idx < Q0.terms.length := by simp [Q0, idx]
        have hnew_node : nthList Q0.terms idx = [5, c] := by simp [Q0, idx, nthList]
        have hnew_dec : decodeTerm Q0.terms idx = .cst c := by
          rw [decodeTerm_cst (by simp [hnew_node, nthNat])]; simp [hnew_node, nthNat]
        have hQ_inv : PoolInv funList relList fId rId c_T Q := {
          ht_chk := hQ0.ht_chk
          hf_chk := hQ0.hf_chk
          htc := fun e he => by
            rcases List.mem_cons.mp he with rfl | he'
            · exact ⟨hnew_lt, hnew_dec⟩
            · exact hQ0.htc e he'
          hfc := hQ0.hfc
          ht_inj := fun e₁ he₁ e₂ he₂ => by
            rcases List.mem_cons.mp he₁ with rfl | he₁' <;> rcases List.mem_cons.mp he₂ with rfl | he₂'
            · simp
            · have hlt₂ := (hP.htc e₂ he₂').1
              constructor
              · intro h; omega
              · intro h; exact absurd ⟨e₂, he₂', h.symm⟩ hhit
            · have hlt₁ := (hP.htc e₁ he₁').1
              constructor
              · intro h; omega
              · intro h; exact absurd ⟨e₁, he₁', h⟩ hhit
            · exact hP.ht_inj e₁ he₁' e₂ he₂'
          hf_inj := hQ0.hf_inj
          ht_cl := fun e he a ha => by
            rcases List.mem_cons.mp he with rfl | he'
            · change a ∈ (nthList Q0.terms idx).drop 2 at ha
              rw [hnew_node] at ha; simp at ha
            · have := hQ0.ht_cl e he' a ha
              exact List.mem_map.mpr (by
                obtain ⟨e', he'', rfl⟩ := List.mem_map.mp this
                exact ⟨e', List.mem_cons_of_mem _ he'', rfl⟩)
          hf_tcl := fun e he => by
            have lift_c : ∀ x ∈ P.tCanon, x ∈ Q.tCanon := fun x hx => by
              obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
              exact List.mem_map.mpr ⟨e', List.mem_cons_of_mem _ he', rfl⟩
            exact ⟨fun h => ⟨lift_c _ ((hQ0.hf_tcl e he).1 h).1, lift_c _ ((hQ0.hf_tcl e he).1 h).2⟩,
                   fun h a ha => lift_c _ ((hQ0.hf_tcl e he).2 h a ha)⟩
          hf_fcl := hQ0.hf_fcl
          hbind := hQ0.hbind
          hhyp := hQ0.hhyp
        }
        have hext : PoolExt P Q := ⟨hext0.terms, hext0.tCodes, hext0.tDepths, hext0.forms, hext0.fCodes, hext0.fDepths,
          fun e he => List.mem_cons_of_mem _ he, hext0.fCache, hext0.vars, hext0.hyps⟩
        exact ⟨Q, idx, hQ_inv, hext,
          List.mem_map.mpr ⟨(.cst c, idx), List.mem_cons_self, rfl⟩,
          List.mem_cons_self, hnew_lt, hnew_dec⟩
  | func f args =>
      intro P hP
      obtain ⟨Q1, idxs, hQ1, hext1, hcan1, hlt1, hdec1⟩ :=
        emitAll args (fun u hu => emitTerm u) hP
      by_cases hhit : ∃ e ∈ Q1.tCache, e.1 = .func f args
      · obtain ⟨⟨_, idx⟩, hmem, rfl⟩ := hhit
        obtain ⟨hlt, hdec⟩ := hQ1.htc (.func f args, idx) hmem
        exact ⟨Q1, idx, hQ1, hext1, List.mem_map.mpr ⟨(_, _), hmem, rfl⟩, hmem, hlt, hdec⟩
      · let node := 1 :: f :: idxs
        obtain ⟨hQ0, hext0⟩ :=
          push_term_inv hQ1 node [] 0 (Or.inr (Or.inl ⟨rfl, by simp [node], fun a ha => by
            simp [node] at ha; exact hlt1 a ha, fun h => absurd rfl h⟩))
        let idx := Q1.terms.length
        let Q0 : Pool := { Q1 with terms := Q1.terms ++ [node], tCodes := Q1.tCodes ++ [ [] ], tDepths := Q1.tDepths ++ [0] }
        let Q : Pool := { Q0 with tCache := (.func f args, idx) :: Q0.tCache }
        have hnew_lt : idx < Q0.terms.length := by simp [Q0, idx]
        have hnew_node : nthList Q0.terms idx = node := by simp [Q0, idx, nthList]
        have hnew_dec : decodeTerm Q0.terms idx = .func f args := by
          rw [decodeTerm_func (by simp [hnew_node, node, nthNat]) (fun a ha => by
            simp [hnew_node, node] at ha; exact hlt1 a ha)]
          simp only [hnew_node, node, nthNat_cons_zero, nthNat_cons_succ, List.drop_succ_cons, List.drop_zero]
          congr 1
          rw [← hdec1]
          apply List.map_congr_left
          intro a ha
          exact decodeTerm_append a (hlt1 a ha) hQ1.ht_lt
        have hQ_inv : PoolInv funList relList fId rId c_T Q := {
          ht_chk := hQ0.ht_chk
          hf_chk := hQ0.hf_chk
          htc := fun e he => by
            rcases List.mem_cons.mp he with rfl | he'
            · exact ⟨hnew_lt, hnew_dec⟩
            · exact hQ0.htc e he'
          hfc := hQ0.hfc
          ht_inj := fun e₁ he₁ e₂ he₂ => by
            rcases List.mem_cons.mp he₁ with rfl | he₁' <;> rcases List.mem_cons.mp he₂ with rfl | he₂'
            · simp
            · have hlt₂ := (hQ1.htc e₂ he₂').1
              constructor
              · intro h; omega
              · intro h; exact absurd ⟨e₂, he₂', h.symm⟩ hhit
            · have hlt₁ := (hQ1.htc e₁ he₁').1
              constructor
              · intro h; omega
              · intro h; exact absurd ⟨e₁, he₁', h⟩ hhit
            · exact hQ1.ht_inj e₁ he₁' e₂ he₂'
          hf_inj := hQ0.hf_inj
          ht_cl := fun e he a ha => by
            have lift_c : ∀ x ∈ Q1.tCanon, x ∈ Q.tCanon := fun x hx => by
              obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
              exact List.mem_map.mpr ⟨e', List.mem_cons_of_mem _ he', rfl⟩
            rcases List.mem_cons.mp he with rfl | he'
            · change a ∈ (nthList Q0.terms idx).drop 2 at ha
              rw [hnew_node] at ha
              exact lift_c a (hcan1 a ha)
            · exact lift_c a (hQ0.ht_cl e he' a ha)
          hf_tcl := fun e he => by
            have lift_c : ∀ x ∈ Q1.tCanon, x ∈ Q.tCanon := fun x hx => by
              obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
              exact List.mem_map.mpr ⟨e', List.mem_cons_of_mem _ he', rfl⟩
            exact ⟨fun h => ⟨lift_c _ ((hQ0.hf_tcl e he).1 h).1, lift_c _ ((hQ0.hf_tcl e he).1 h).2⟩,
                   fun h a ha => lift_c _ ((hQ0.hf_tcl e he).2 h a ha)⟩
          hf_fcl := hQ0.hf_fcl
          hbind := hQ0.hbind
          hhyp := hQ0.hhyp
        }
        have hext : PoolExt P Q := hext1.trans ⟨hext0.terms, hext0.tCodes, hext0.tDepths, hext0.forms, hext0.fCodes, hext0.fDepths,
          fun e he => List.mem_cons_of_mem _ he, hext0.fCache, hext0.vars, hext0.hyps⟩
        exact ⟨Q, idx, hQ_inv, hext,
          List.mem_map.mpr ⟨(.func f args, idx), List.mem_cons_self, rfl⟩,
          List.mem_cons_self, hnew_lt, hnew_dec⟩
termination_by sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem hu
  simp [FTerm.func.sizeOf_spec]
  omega

end H1Bridge


-- ===== H1_emit_form.lean =====
-- ===== H1EmitForm: emitForm =====
namespace H1Bridge

open FirstOrder FirstOrder.Language OMA.S_mo_483443 H1Proof H1Comp H1Valid

lemma emitTerms_list {L : FirstOrder.Language.{0, 0}}
    {funList : List (Σ k, L.Functions k)} {relList : List (Σ k, L.Relations k)}
    {fId : (k : ℕ) → L.Functions k → ℕ} {rId : (k : ℕ) → L.Relations k → ℕ}
    {c_T : Nat.Partrec.Code}
    (ts : List FTerm) :
    ∀ {P : Pool}, PoolInv funList relList fId rId c_T P →
      ∃ (Q : Pool) (idxs : List ℕ),
        PoolInv funList relList fId rId c_T Q ∧
        PoolExt P Q ∧
        (∀ i ∈ idxs, i ∈ Q.tCanon) ∧
        (∀ i ∈ idxs, i < Q.terms.length) ∧
        idxs.map (decodeTerm Q.terms) = ts := by
  induction ts with
  | nil => intro P hP; exact ⟨P, [], hP, PoolExt.refl P, by simp, by simp, rfl⟩
  | cons u us ih =>
      intro P hP
      obtain ⟨Q1, idx, hQ1, hext1, hcan1, _, hlt1, hdec1⟩ := emitTerm u hP
      obtain ⟨Q2, idxs, hQ2, hext2, hcan2, hlt2, hdec2⟩ := ih hQ1
      have hlt1' : idx < Q2.terms.length := lt_of_lt_of_le hlt1 hext2.terms_len
      have hdec1' : decodeTerm Q2.terms idx = u := (hext2.decodeTerm_eq hQ1 hlt1).trans hdec1
      have hcan1' : idx ∈ Q2.tCanon := by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hcan1
        exact List.mem_map.mpr ⟨e, hext2.tCache e he, rfl⟩
      refine ⟨Q2, idx :: idxs, hQ2, hext1.trans hext2, ?_, ?_, ?_⟩
      · intro i hi; rcases List.mem_cons.mp hi with rfl | hi'
        · exact hcan1'
        · exact hcan2 i hi'
      · intro i hi; rcases List.mem_cons.mp hi with rfl | hi'
        · exact hlt1'
        · exact hlt2 i hi'
      · simp [hdec1', hdec2]

lemma lift_fCanon_cons {P : Pool} {e₀ : FForm × ℕ} {x : ℕ} (hx : x ∈ P.fCanon) :
    x ∈ ({ P with fCache := e₀ :: P.fCache } : Pool).fCanon := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  exact List.mem_map.mpr ⟨e, List.mem_cons_of_mem _ he, rfl⟩

lemma emitForm {L : FirstOrder.Language.{0, 0}}
    {funList : List (Σ k, L.Functions k)} {relList : List (Σ k, L.Relations k)}
    {fId : (k : ℕ) → L.Functions k → ℕ} {rId : (k : ℕ) → L.Relations k → ℕ}
    {c_T : Nat.Partrec.Code}
    (φ : FForm) :
    ∀ {P : Pool}, PoolInv funList relList fId rId c_T P →
      ∃ (Q : Pool) (idx : ℕ),
        PoolInv funList relList fId rId c_T Q ∧
        PoolExt P Q ∧
        idx ∈ Q.fCanon ∧
        (φ, idx) ∈ Q.fCache ∧
        idx < Q.forms.length ∧
        decodeForm Q.terms Q.forms idx = φ := by
  classical
  induction φ with
  | falsum =>
      intro P hP
      by_cases hhit : ∃ e ∈ P.fCache, e.1 = .falsum
      · obtain ⟨⟨_, idx⟩, hmem, rfl⟩ := hhit
        obtain ⟨hlt, hdec⟩ := hP.hfc (.falsum, idx) hmem
        exact ⟨P, idx, hP, PoolExt.refl P, List.mem_map.mpr ⟨(_, _), hmem, rfl⟩, hmem, hlt, hdec⟩
      · obtain ⟨hQ0, hext0⟩ := push_form_inv hP [0] [] 0 (Or.inl ⟨rfl, rfl, fun h => absurd rfl h⟩)
        let idx := P.forms.length
        let Q0 : Pool := { P with forms := P.forms ++ [ [0] ], fCodes := P.fCodes ++ [ [] ], fDepths := P.fDepths ++ [0] }
        let Q : Pool := { Q0 with fCache := (.falsum, idx) :: Q0.fCache }
        have hnew_lt : idx < Q0.forms.length := by simp [Q0, idx]
        have hnew_dec : decodeForm Q0.terms Q0.forms idx = .falsum := by
          rw [decodeForm_falsum (by simp [Q0, idx, nthList, nthNat])]
        have hQ_inv : PoolInv funList relList fId rId c_T Q := {
          ht_chk := hQ0.ht_chk, hf_chk := hQ0.hf_chk, htc := hQ0.htc
          hfc := fun e he => by
            rcases List.mem_cons.mp he with rfl | he'
            · exact ⟨hnew_lt, hnew_dec⟩
            · exact hQ0.hfc e he'
          ht_inj := hQ0.ht_inj
          hf_inj := fun e₁ he₁ e₂ he₂ => by
            rcases List.mem_cons.mp he₁ with rfl | he₁' <;> rcases List.mem_cons.mp he₂ with rfl | he₂'
            · simp
            · have := (hP.hfc e₂ he₂').1; exact ⟨fun h => by omega, fun h => absurd ⟨e₂, he₂', h.symm⟩ hhit⟩
            · have := (hP.hfc e₁ he₁').1; exact ⟨fun h => by omega, fun h => absurd ⟨e₁, he₁', h⟩ hhit⟩
            · exact hP.hf_inj e₁ he₁' e₂ he₂'
          ht_cl := hQ0.ht_cl
          hf_tcl := fun e he => by
            rcases List.mem_cons.mp he with rfl | he'
            · simp [Q, Q0, idx, nthList, nthNat]
            · exact hQ0.hf_tcl e he'
          hf_fcl := fun e he => by
            rcases List.mem_cons.mp he with rfl | he'
            · simp [Q, Q0, idx, nthList, nthNat]
            · exact ⟨fun h => ⟨lift_fCanon_cons ((hQ0.hf_fcl e he').1 h).1, lift_fCanon_cons ((hQ0.hf_fcl e he').1 h).2⟩,
                     fun h => lift_fCanon_cons ((hQ0.hf_fcl e he').2 h)⟩
          hbind := hQ0.hbind, hhyp := hQ0.hhyp
        }
        have hext : PoolExt P Q := ⟨hext0.terms, hext0.tCodes, hext0.tDepths, hext0.forms, hext0.fCodes, hext0.fDepths,
          hext0.tCache, fun e he => List.mem_cons_of_mem _ he, hext0.vars, hext0.hyps⟩
        exact ⟨Q, idx, hQ_inv, hext, List.mem_map.mpr ⟨(.falsum, idx), List.mem_cons_self, rfl⟩,
          List.mem_cons_self, hnew_lt, hnew_dec⟩
  | equal t₁ t₂ =>
      intro P hP
      obtain ⟨Q1, i1, hQ1, hext1, hcan1, _, hlt1, hdec1⟩ := emitTerm t₁ hP
      obtain ⟨Q2, i2, hQ2, hext2, hcan2, _, hlt2, hdec2⟩ := emitTerm t₂ hQ1
      have hlt1' : i1 < Q2.terms.length := lt_of_lt_of_le hlt1 hext2.terms_len
      have hdec1' : decodeTerm Q2.terms i1 = t₁ := (hext2.decodeTerm_eq hQ1 hlt1).trans hdec1
      have hcan1' : i1 ∈ Q2.tCanon := by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hcan1
        exact List.mem_map.mpr ⟨e, hext2.tCache e he, rfl⟩
      by_cases hhit : ∃ e ∈ Q2.fCache, e.1 = .equal t₁ t₂
      · obtain ⟨⟨_, idx⟩, hmem, rfl⟩ := hhit
        obtain ⟨hlt, hdec⟩ := hQ2.hfc (.equal t₁ t₂, idx) hmem
        exact ⟨Q2, idx, hQ2, hext1.trans hext2, List.mem_map.mpr ⟨(_, _), hmem, rfl⟩, hmem, hlt, hdec⟩
      · let node := [1, i1, i2]
        obtain ⟨hQ0, hext0⟩ := push_form_inv hQ2 node [] 0
          (Or.inr (Or.inl ⟨rfl, rfl, hlt1', hlt2, fun h => absurd rfl h⟩))
        let idx := Q2.forms.length
        let Q0 : Pool := { Q2 with forms := Q2.forms ++ [node], fCodes := Q2.fCodes ++ [ [] ], fDepths := Q2.fDepths ++ [0] }
        let Q : Pool := { Q0 with fCache := (.equal t₁ t₂, idx) :: Q0.fCache }
        have hnew_lt : idx < Q0.forms.length := by simp [Q0, idx]
        have hnew_node : nthList Q0.forms idx = node := by simp [Q0, idx, nthList]
        have hnew_dec : decodeForm Q0.terms Q0.forms idx = .equal t₁ t₂ := by
          rw [decodeForm_equal (by simp [hnew_node, node, nthNat])]
          simp only [hnew_node, node, nthNat_cons_zero, nthNat_cons_succ, Q0]
          rw [hdec1', hdec2]
        have hQ_inv : PoolInv funList relList fId rId c_T Q := {
          ht_chk := hQ0.ht_chk, hf_chk := hQ0.hf_chk, htc := hQ0.htc
          hfc := fun e he => by
            rcases List.mem_cons.mp he with rfl | he'
            · exact ⟨hnew_lt, hnew_dec⟩
            · exact hQ0.hfc e he'
          ht_inj := hQ0.ht_inj
          hf_inj := fun e₁ he₁ e₂ he₂ => by
            rcases List.mem_cons.mp he₁ with rfl | he₁' <;> rcases List.mem_cons.mp he₂ with rfl | he₂'
            · simp
            · have := (hQ2.hfc e₂ he₂').1; exact ⟨fun h => by omega, fun h => absurd ⟨e₂, he₂', h.symm⟩ hhit⟩
            · have := (hQ2.hfc e₁ he₁').1; exact ⟨fun h => by omega, fun h => absurd ⟨e₁, he₁', h⟩ hhit⟩
            · exact hQ2.hf_inj e₁ he₁' e₂ he₂'
          ht_cl := hQ0.ht_cl
          hf_tcl := fun e he => by
            rcases List.mem_cons.mp he with rfl | he'
            · exact ⟨fun _ => ⟨by simp only [Q, Q0, idx, node, nthList, List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, nthNat_cons_zero, nthNat_cons_succ]; exact hcan1',
                               by simp only [Q, Q0, idx, node, nthList, List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, nthNat_cons_zero, nthNat_cons_succ]; exact hcan2⟩,
                     fun h => by simp [Q, Q0, idx, node, nthList, nthNat_cons_zero] at h⟩
            · exact hQ0.hf_tcl e he'
          hf_fcl := fun e he => by
            rcases List.mem_cons.mp he with rfl | he'
            · simp [Q, Q0, idx, node, nthList, nthNat_cons_zero]
            · exact ⟨fun h => ⟨lift_fCanon_cons ((hQ0.hf_fcl e he').1 h).1, lift_fCanon_cons ((hQ0.hf_fcl e he').1 h).2⟩,
                     fun h => lift_fCanon_cons ((hQ0.hf_fcl e he').2 h)⟩
          hbind := hQ0.hbind, hhyp := hQ0.hhyp
        }
        have hext : PoolExt P Q := (hext1.trans hext2).trans
          ⟨hext0.terms, hext0.tCodes, hext0.tDepths, hext0.forms, hext0.fCodes, hext0.fDepths,
           hext0.tCache, fun e he => List.mem_cons_of_mem _ he, hext0.vars, hext0.hyps⟩
        exact ⟨Q, idx, hQ_inv, hext, List.mem_map.mpr ⟨(.equal t₁ t₂, idx), List.mem_cons_self, rfl⟩,
          List.mem_cons_self, hnew_lt, hnew_dec⟩
  | rel r args =>
      intro P hP
      obtain ⟨Q1, idxs, hQ1, hext1, hcan1, hlt1, hdec1⟩ := emitTerms_list args hP
      by_cases hhit : ∃ e ∈ Q1.fCache, e.1 = .rel r args
      · obtain ⟨⟨_, idx⟩, hmem, rfl⟩ := hhit
        obtain ⟨hlt, hdec⟩ := hQ1.hfc (.rel r args, idx) hmem
        exact ⟨Q1, idx, hQ1, hext1, List.mem_map.mpr ⟨(_, _), hmem, rfl⟩, hmem, hlt, hdec⟩
      · let node := 2 :: r :: idxs
        obtain ⟨hQ0, hext0⟩ := push_form_inv hQ1 node [] 0
          (Or.inr (Or.inr (Or.inl ⟨rfl, by simp [node], fun a ha => by
            simp [node] at ha; exact hlt1 a ha, fun h => absurd rfl h⟩)))
        let idx := Q1.forms.length
        let Q0 : Pool := { Q1 with forms := Q1.forms ++ [node], fCodes := Q1.fCodes ++ [ [] ], fDepths := Q1.fDepths ++ [0] }
        let Q : Pool := { Q0 with fCache := (.rel r args, idx) :: Q0.fCache }
        have hnew_lt : idx < Q0.forms.length := by simp [Q0, idx]
        have hnew_node : nthList Q0.forms idx = node := by simp [Q0, idx, nthList]
        have hnew_dec : decodeForm Q0.terms Q0.forms idx = .rel r args := by
          rw [decodeForm_rel (by simp [hnew_node, node, nthNat])]
          simp only [hnew_node, node, nthNat_cons_zero, nthNat_cons_succ, List.drop_succ_cons, List.drop_zero, Q0]
          rw [hdec1]
        have hQ_inv : PoolInv funList relList fId rId c_T Q := {
          ht_chk := hQ0.ht_chk, hf_chk := hQ0.hf_chk, htc := hQ0.htc
          hfc := fun e he => by
            rcases List.mem_cons.mp he with rfl | he'
            · exact ⟨hnew_lt, hnew_dec⟩
            · exact hQ0.hfc e he'
          ht_inj := hQ0.ht_inj
          hf_inj := fun e₁ he₁ e₂ he₂ => by
            rcases List.mem_cons.mp he₁ with rfl | he₁' <;> rcases List.mem_cons.mp he₂ with rfl | he₂'
            · simp
            · have := (hQ1.hfc e₂ he₂').1; exact ⟨fun h => by omega, fun h => absurd ⟨e₂, he₂', h.symm⟩ hhit⟩
            · have := (hQ1.hfc e₁ he₁').1; exact ⟨fun h => by omega, fun h => absurd ⟨e₁, he₁', h⟩ hhit⟩
            · exact hQ1.hf_inj e₁ he₁' e₂ he₂'
          ht_cl := hQ0.ht_cl
          hf_tcl := fun e he => by
            rcases List.mem_cons.mp he with rfl | he'
            · exact ⟨fun h => by simp [Q, Q0, idx, node, nthList, nthNat_cons_zero] at h,
                     fun _ a ha => by simp [Q, Q0, idx, node, nthList] at ha; exact hcan1 a ha⟩
            · exact hQ0.hf_tcl e he'
          hf_fcl := fun e he => by
            rcases List.mem_cons.mp he with rfl | he'
            · simp [Q, Q0, idx, node, nthList, nthNat_cons_zero]
            · exact ⟨fun h => ⟨lift_fCanon_cons ((hQ0.hf_fcl e he').1 h).1, lift_fCanon_cons ((hQ0.hf_fcl e he').1 h).2⟩,
                     fun h => lift_fCanon_cons ((hQ0.hf_fcl e he').2 h)⟩
          hbind := hQ0.hbind, hhyp := hQ0.hhyp
        }
        have hext : PoolExt P Q := hext1.trans
          ⟨hext0.terms, hext0.tCodes, hext0.tDepths, hext0.forms, hext0.fCodes, hext0.fDepths,
           hext0.tCache, fun e he => List.mem_cons_of_mem _ he, hext0.vars, hext0.hyps⟩
        exact ⟨Q, idx, hQ_inv, hext, List.mem_map.mpr ⟨(.rel r args, idx), List.mem_cons_self, rfl⟩,
          List.mem_cons_self, hnew_lt, hnew_dec⟩
  | imp p q ihp ihq =>
      intro P hP
      obtain ⟨Q1, i1, hQ1, hext1, hcan1, _, hlt1, hdec1⟩ := ihp hP
      obtain ⟨Q2, i2, hQ2, hext2, hcan2, _, hlt2, hdec2⟩ := ihq hQ1
      have hlt1' : i1 < Q2.forms.length := lt_of_lt_of_le hlt1 hext2.forms_len
      have hdec1' : decodeForm Q2.terms Q2.forms i1 = p := (hext2.decodeForm_eq hQ1 hlt1).trans hdec1
      have hcan1' : i1 ∈ Q2.fCanon := by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hcan1
        exact List.mem_map.mpr ⟨e, hext2.fCache e he, rfl⟩
      by_cases hhit : ∃ e ∈ Q2.fCache, e.1 = .imp p q
      · obtain ⟨⟨_, idx⟩, hmem, rfl⟩ := hhit
        obtain ⟨hlt, hdec⟩ := hQ2.hfc (.imp p q, idx) hmem
        exact ⟨Q2, idx, hQ2, hext1.trans hext2, List.mem_map.mpr ⟨(_, _), hmem, rfl⟩, hmem, hlt, hdec⟩
      · let node := [3, i1, i2]
        obtain ⟨hQ0, hext0⟩ := push_form_inv hQ2 node [] 0
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hlt1', hlt2, fun h => absurd rfl h⟩))))
        let idx := Q2.forms.length
        let Q0 : Pool := { Q2 with forms := Q2.forms ++ [node], fCodes := Q2.fCodes ++ [ [] ], fDepths := Q2.fDepths ++ [0] }
        let Q : Pool := { Q0 with fCache := (.imp p q, idx) :: Q0.fCache }
        have hnew_lt : idx < Q0.forms.length := by simp [Q0, idx]
        have hnew_node : nthList Q0.forms idx = node := by simp [Q0, idx, nthList]
        have hnew_dec : decodeForm Q0.terms Q0.forms idx = .imp p q := by
          rw [decodeForm_imp (by simp [hnew_node, node, nthNat])
                (by simp [hnew_node, node, nthNat]; exact hlt1')
                (by simp [hnew_node, node, nthNat]; exact hlt2)]
          simp only [hnew_node, node, nthNat_cons_zero, nthNat_cons_succ, Q0]
          have hda1 : decodeForm Q2.terms (Q2.forms ++ [node]) i1 = decodeForm Q2.terms Q2.forms i1 := by
            simpa using decodeForm_append (tExtra := []) (fExtra := [node]) hQ2.ht_lt hQ2.hf_tlt i1 hlt1'
          have hda2 : decodeForm Q2.terms (Q2.forms ++ [node]) i2 = decodeForm Q2.terms Q2.forms i2 := by
            simpa using decodeForm_append (tExtra := []) (fExtra := [node]) hQ2.ht_lt hQ2.hf_tlt i2 hlt2
          rw [hda1, hda2]
          simp [hdec1', hdec2]
        have hQ_inv : PoolInv funList relList fId rId c_T Q := {
          ht_chk := hQ0.ht_chk, hf_chk := hQ0.hf_chk, htc := hQ0.htc
          hfc := fun e he => by
            rcases List.mem_cons.mp he with rfl | he'
            · exact ⟨hnew_lt, hnew_dec⟩
            · exact hQ0.hfc e he'
          ht_inj := hQ0.ht_inj
          hf_inj := fun e₁ he₁ e₂ he₂ => by
            rcases List.mem_cons.mp he₁ with rfl | he₁' <;> rcases List.mem_cons.mp he₂ with rfl | he₂'
            · simp
            · have := (hQ2.hfc e₂ he₂').1; exact ⟨fun h => by omega, fun h => absurd ⟨e₂, he₂', h.symm⟩ hhit⟩
            · have := (hQ2.hfc e₁ he₁').1; exact ⟨fun h => by omega, fun h => absurd ⟨e₁, he₁', h⟩ hhit⟩
            · exact hQ2.hf_inj e₁ he₁' e₂ he₂'
          ht_cl := hQ0.ht_cl
          hf_tcl := fun e he => by
            rcases List.mem_cons.mp he with rfl | he'
            · simp [Q, Q0, idx, node, nthList, nthNat_cons_zero]
            · exact hQ0.hf_tcl e he'
          hf_fcl := fun e he => by
            rcases List.mem_cons.mp he with rfl | he'
            · exact ⟨fun _ => ⟨by
                change nthNat (nthList (Q2.forms ++ [node]) Q2.forms.length) 1 ∈ ({ Q0 with fCache := (.imp p q, idx) :: Q0.fCache } : Pool).fCanon
                simp only [nthList, List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, node, nthNat_cons_zero, nthNat_cons_succ]
                exact lift_fCanon_cons hcan1', by
                change nthNat (nthList (Q2.forms ++ [node]) Q2.forms.length) 2 ∈ ({ Q0 with fCache := (.imp p q, idx) :: Q0.fCache } : Pool).fCanon
                simp only [nthList, List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, node, nthNat_cons_zero, nthNat_cons_succ]
                exact lift_fCanon_cons hcan2⟩,
                fun h => by simp [Q, Q0, idx, node, nthList, nthNat_cons_zero] at h⟩
            · exact ⟨fun h => ⟨lift_fCanon_cons ((hQ0.hf_fcl e he').1 h).1, lift_fCanon_cons ((hQ0.hf_fcl e he').1 h).2⟩,
                     fun h => lift_fCanon_cons ((hQ0.hf_fcl e he').2 h)⟩
          hbind := hQ0.hbind, hhyp := hQ0.hhyp
        }
        have hext : PoolExt P Q := (hext1.trans hext2).trans
          ⟨hext0.terms, hext0.tCodes, hext0.tDepths, hext0.forms, hext0.fCodes, hext0.fDepths,
           hext0.tCache, fun e he => List.mem_cons_of_mem _ he, hext0.vars, hext0.hyps⟩
        exact ⟨Q, idx, hQ_inv, hext, List.mem_map.mpr ⟨(.imp p q, idx), List.mem_cons_self, rfl⟩,
          List.mem_cons_self, hnew_lt, hnew_dec⟩
  | all x p ih =>
      intro P hP
      obtain ⟨Q1, i1, hQ1, hext1, hcan1, _, hlt1, hdec1⟩ := ih hP
      by_cases hhit : ∃ e ∈ Q1.fCache, e.1 = .all x p
      · obtain ⟨⟨_, idx⟩, hmem, rfl⟩ := hhit
        obtain ⟨hlt, hdec⟩ := hQ1.hfc (.all x p, idx) hmem
        exact ⟨Q1, idx, hQ1, hext1, List.mem_map.mpr ⟨(_, _), hmem, rfl⟩, hmem, hlt, hdec⟩
      · let node := [4, x, i1]
        obtain ⟨hQ0, hext0⟩ := push_form_inv hQ1 node [] 0
          (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hlt1, fun h => absurd rfl h⟩))))
        let idx := Q1.forms.length
        let Q0 : Pool := { Q1 with forms := Q1.forms ++ [node], fCodes := Q1.fCodes ++ [ [] ], fDepths := Q1.fDepths ++ [0], vars := x :: Q1.vars }
        let Q : Pool := { Q0 with fCache := (.all x p, idx) :: Q0.fCache }
        have hnew_lt : idx < Q0.forms.length := by simp [Q0, idx]
        have hnew_node : nthList Q0.forms idx = node := by simp [Q0, idx, nthList]
        have hnew_dec : decodeForm Q0.terms Q0.forms idx = .all x p := by
          rw [decodeForm_all (by simp [hnew_node, node, nthNat])
                (by simp [hnew_node, node, nthNat]; exact hlt1)]
          simp only [hnew_node, node, nthNat_cons_zero, nthNat_cons_succ, Q0]
          have hda1 : decodeForm Q1.terms (Q1.forms ++ [node]) i1 = decodeForm Q1.terms Q1.forms i1 := by
            simpa using decodeForm_append (tExtra := []) (fExtra := [node]) hQ1.ht_lt hQ1.hf_tlt i1 hlt1
          rw [hda1]
          simp [hdec1]
        have hQ_inv : PoolInv funList relList fId rId c_T Q := {
          ht_chk := hQ0.ht_chk, hf_chk := hQ0.hf_chk, htc := hQ0.htc
          hfc := fun e he => by
            rcases List.mem_cons.mp he with rfl | he'
            · exact ⟨hnew_lt, hnew_dec⟩
            · exact hQ0.hfc e he'
          ht_inj := hQ0.ht_inj
          hf_inj := fun e₁ he₁ e₂ he₂ => by
            rcases List.mem_cons.mp he₁ with rfl | he₁' <;> rcases List.mem_cons.mp he₂ with rfl | he₂'
            · simp
            · have := (hQ1.hfc e₂ he₂').1; exact ⟨fun h => by omega, fun h => absurd ⟨e₂, he₂', h.symm⟩ hhit⟩
            · have := (hQ1.hfc e₁ he₁').1; exact ⟨fun h => by omega, fun h => absurd ⟨e₁, he₁', h⟩ hhit⟩
            · exact hQ1.hf_inj e₁ he₁' e₂ he₂'
          ht_cl := hQ0.ht_cl
          hf_tcl := fun e he => by
            rcases List.mem_cons.mp he with rfl | he'
            · simp [Q, Q0, idx, node, nthList, nthNat_cons_zero]
            · exact hQ0.hf_tcl e he'
          hf_fcl := fun e he => by
            rcases List.mem_cons.mp he with rfl | he'
            · exact ⟨fun h => by simp [Q, Q0, idx, node, nthList, nthNat_cons_zero] at h,
                     fun _ => by
                change nthNat (nthList (Q1.forms ++ [node]) Q1.forms.length) 2 ∈ ({ Q0 with fCache := (.all x p, idx) :: Q0.fCache } : Pool).fCanon
                simp only [nthList, List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, node, nthNat_cons_zero, nthNat_cons_succ]
                exact lift_fCanon_cons hcan1⟩
            · exact ⟨fun h => ⟨lift_fCanon_cons ((hQ0.hf_fcl e he').1 h).1, lift_fCanon_cons ((hQ0.hf_fcl e he').1 h).2⟩,
                     fun h => lift_fCanon_cons ((hQ0.hf_fcl e he').2 h)⟩
          hbind := hQ0.hbind, hhyp := hQ0.hhyp
        }
        have hext : PoolExt P Q := hext1.trans
          ⟨hext0.terms, hext0.tCodes, hext0.tDepths, hext0.forms, hext0.fCodes, hext0.fDepths,
           hext0.tCache, fun e he => List.mem_cons_of_mem _ he, hext0.vars, hext0.hyps⟩
        exact ⟨Q, idx, hQ_inv, hext, List.mem_map.mpr ⟨(.all x p, idx), List.mem_cons_self, rfl⟩,
          List.mem_cons_self, hnew_lt, hnew_dec⟩

end H1Bridge


-- ===== H1_scoped.lean =====
-- ===== H1Scoped: emitScopedTerm/emitScopedForm =====
namespace H1Bridge

open FirstOrder FirstOrder.Language OMA.S_mo_483443 H1Proof H1Comp H1Valid

-- Push a fresh scoped term `t : L.Term (Fin d)` at depth `d + 1` with exact `termCode`
lemma emitScopedTerm {L : FirstOrder.Language.{0, 0}}
    {funList : List (Σ k, L.Functions k)} {relList : List (Σ k, L.Relations k)}
    {fId : (k : ℕ) → L.Functions k → ℕ} {rId : (k : ℕ) → L.Relations k → ℕ}
    {c_T : Nat.Partrec.Code}
    (hfun_all : ∀ s, s ∈ funList)
    {d : ℕ} (t : L.Term (Fin d)) :
    ∀ {P : Pool}, PoolInv funList relList fId rId c_T P →
      ∃ (Q : Pool) (idx : ℕ),
        PoolInv funList relList fId rId c_T Q ∧
        PoolExt P Q ∧
        idx < Q.terms.length ∧
        nthNat Q.tDepths idx = d + 1 ∧
        nthList Q.tCodes idx = termCode fId Fin.val t ∧
        decodeTerm Q.terms idx = termToFTerm funList t := by
  induction t with
  | var i =>
      intro P hP
      have ⟨hl1, hl2⟩ := hP.ht_len
      obtain ⟨hQ, hext⟩ := push_term_inv hP [0, i.val] [0, i.val] (d + 1)
        (Or.inl ⟨rfl, rfl, fun _ => ⟨by simp only [nthNat_cons_zero, nthNat_cons_succ, Nat.add_sub_cancel]; exact i.isLt, rfl⟩⟩)
      let idx := P.terms.length
      let Q : Pool := { P with terms := P.terms ++ [ [0, i.val] ], tCodes := P.tCodes ++ [ [0, i.val] ], tDepths := P.tDepths ++ [d + 1] }
      refine ⟨Q, idx, hQ, hext, by simp [Q, idx], by simp [Q, idx, nthNat, hl2],
        by simp [Q, idx, nthList, hl1, termCode], ?_⟩
      rw [decodeTerm_var (by simp [Q, idx, nthList, nthNat])]
      simp [Q, idx, nthList, nthNat, termToFTerm]
  | func f args ih =>
      rename_i k
      intro P hP
      have hlist : ∀ (m : ℕ) (ts : Fin m → L.Term (Fin d)),
          (∀ j, ∀ {P' : Pool}, PoolInv funList relList fId rId c_T P' →
            ∃ (Q' : Pool) (idx : ℕ),
              PoolInv funList relList fId rId c_T Q' ∧ PoolExt P' Q' ∧
              idx < Q'.terms.length ∧ nthNat Q'.tDepths idx = d + 1 ∧
              nthList Q'.tCodes idx = termCode fId Fin.val (ts j) ∧
              decodeTerm Q'.terms idx = termToFTerm funList (ts j)) →
          ∀ {P' : Pool}, PoolInv funList relList fId rId c_T P' →
            ∃ (Q' : Pool) (idxs : List ℕ),
              PoolInv funList relList fId rId c_T Q' ∧ PoolExt P' Q' ∧
              idxs.length = m ∧
              (∀ a ∈ idxs, a < Q'.terms.length ∧ nthNat Q'.tDepths a = d + 1) ∧
              gatherCodes Q'.tCodes idxs = (List.ofFn fun j => termCode fId Fin.val (ts j)).flatten ∧
              idxs.map (decodeTerm Q'.terms) = List.ofFn fun j => termToFTerm funList (ts j) := by
        intro m
        induction m with
        | zero =>
            intro ts _ P' hP'
            exact ⟨P', [], hP', PoolExt.refl P', rfl, by simp, by simp [gatherCodes], rfl⟩
        | succ m ihm =>
            intro ts hts P' hP'
            obtain ⟨Q1, idx, hQ1, hext1, hlt1, hd1, hc1, hdec1⟩ := hts 0 hP'
            obtain ⟨Q2, idxs, hQ2, hext2, hlen2, hlt2, hc2, hdec2⟩ :=
              ihm (fun j => ts j.succ) (fun j => hts j.succ) hQ1
            have ⟨hl1_1, hl2_1⟩ := hQ1.ht_len
            have hlt1' : idx < Q2.terms.length := lt_of_lt_of_le hlt1 hext2.terms_len
            have hd1' : nthNat Q2.tDepths idx = d + 1 :=
              (hext2.nthNat_tDepths (by omega)).trans hd1
            have hc1' : nthList Q2.tCodes idx = termCode fId Fin.val (ts 0) :=
              (hext2.nthList_tCodes (by omega)).trans hc1
            have hdec1' : decodeTerm Q2.terms idx = termToFTerm funList (ts 0) :=
              (hext2.decodeTerm_eq hQ1 hlt1).trans hdec1
            refine ⟨Q2, idx :: idxs, hQ2, hext1.trans hext2, by simp [hlen2], ?_, ?_, ?_⟩
            · intro a ha; rcases List.mem_cons.mp ha with rfl | ha'
              · exact ⟨hlt1', hd1'⟩
              · exact hlt2 a ha'
            · rw [gatherCodes_eq_flatten_map, List.map_cons, List.flatten_cons, hc1',
                  ← gatherCodes_eq_flatten_map, hc2, List.ofFn_succ, List.flatten_cons]
            · simp only [List.map_cons, hdec1', hdec2, List.ofFn_succ]
      obtain ⟨Q1, idxs, hQ1, hext1, hlen1, hlt1, hc1, hdec1⟩ := hlist k args (fun j => ih j) hP
      have ⟨hl1_1, hl2_1⟩ := hQ1.ht_len
      let fidx := symIdx funList ⟨k, f⟩
      let nodeF := 1 :: fidx :: idxs
      let code := [1, k, fId k f] ++ (List.ofFn fun j => termCode fId Fin.val (args j)).flatten
      have hrow_mem : [k, fId k f, fidx] ∈ mkSymTbl funList fId (symIdx funList) :=
        List.mem_map.mpr ⟨⟨k, f⟩, hfun_all ⟨k, f⟩, rfl⟩
      obtain ⟨hQ, hext0⟩ := push_term_inv hQ1 nodeF code (d + 1)
        (Or.inr (Or.inl ⟨rfl, by simp [nodeF],
          fun a ha => by simp [nodeF] at ha; exact (hlt1 a ha).1,
          fun _ => ⟨fun a ha => by simp [nodeF] at ha; exact (hlt1 a ha).2,
                    [k, fId k f, fidx], hrow_mem, rfl, by simp [nodeF, hlen1, nthNat_cons_zero], rfl,
                    by simp [nodeF, hlen1, code, hc1, nthNat_cons_zero, nthNat_cons_succ]⟩⟩))
      let idx := Q1.terms.length
      let Q : Pool := { Q1 with terms := Q1.terms ++ [nodeF], tCodes := Q1.tCodes ++ [code], tDepths := Q1.tDepths ++ [d + 1] }
      refine ⟨Q, idx, hQ, hext1.trans hext0, by simp [Q, idx], by simp [Q, idx, nthNat, hl2_1],
        by simp [Q, idx, nthList, hl1_1, code, termCode], ?_⟩
      have hnew_node : nthList Q.terms idx = nodeF := by simp [Q, idx, nthList]
      rw [decodeTerm_func (by simp [hnew_node, nodeF, nthNat]) (fun a ha => by
        simp [hnew_node, nodeF] at ha; exact (hlt1 a ha).1)]
      simp only [hnew_node, nodeF, nthNat_cons_zero, nthNat_cons_succ, List.drop_succ_cons, List.drop_zero, Q, termToFTerm, fidx]
      congr 1
      rw [← hdec1]
      apply List.map_congr_left
      intro a ha
      exact decodeTerm_append a (hlt1 a ha).1 hQ1.ht_lt

-- Push a fresh scoped formula `φ : L.BoundedFormula Empty d` at depth `d + 1` with exact `sentenceCode`
lemma emitScopedForm {L : FirstOrder.Language.{0, 0}}
    {funList : List (Σ k, L.Functions k)} {relList : List (Σ k, L.Relations k)}
    {fId : (k : ℕ) → L.Functions k → ℕ} {rId : (k : ℕ) → L.Relations k → ℕ}
    {c_T : Nat.Partrec.Code}
    (hfun_all : ∀ s, s ∈ funList) (hrel_all : ∀ s, s ∈ relList)
    {d : ℕ} (φ : L.BoundedFormula Empty d) :
    ∀ {P : Pool}, PoolInv funList relList fId rId c_T P →
      ∃ (Q : Pool) (idx : ℕ),
        PoolInv funList relList fId rId c_T Q ∧
        PoolExt P Q ∧
        idx < Q.forms.length ∧
        nthNat Q.fDepths idx = d + 1 ∧
        nthList Q.fCodes idx = sentenceCode fId rId φ ∧
        decodeForm Q.terms Q.forms idx = bfToFForm funList relList φ := by
  induction φ with
  | falsum =>
      rename_i d'
      intro P hP
      have ⟨hl1, hl2⟩ := hP.hf_len
      obtain ⟨hQ, hext⟩ := push_form_inv hP [0] [0] (d' + 1) (Or.inl ⟨rfl, rfl, fun _ => rfl⟩)
      let idx := P.forms.length
      let Q : Pool := { P with forms := P.forms ++ [ [0] ], fCodes := P.fCodes ++ [ [0] ], fDepths := P.fDepths ++ [d' + 1] }
      refine ⟨Q, idx, hQ, hext, by simp [Q, idx], by simp [Q, idx, nthNat, hl2],
        by simp [Q, idx, nthList, hl1, sentenceCode], ?_⟩
      rw [decodeForm_falsum (by simp [Q, idx, nthList, nthNat])]; rfl
  | equal lhs rhs =>
      rename_i d'
      intro P hP
      let toF : L.Term (Empty ⊕ Fin d') → L.Term (Fin d') := fun t => t.relabel (Sum.elim Empty.elim id)
      have hcode_toF : ∀ (t : L.Term (Empty ⊕ Fin d')),
          termCode fId Fin.val (toF t) = termCode fId (Sum.elim Empty.elim Fin.val) t := by
        intro t
        induction t with
        | var x => cases x with | inl e => exact Empty.elim e | inr i => rfl
        | func f args ih' =>
            simp only [toF, Term.relabel, termCode]
            congr 2
            apply List.ext_getElem
            · simp only [List.length_ofFn]
            · intro j _ _; simp only [List.getElem_ofFn]; exact ih' _
      obtain ⟨Q1, i1, hQ1, hext1, hlt1, hd1, hc1, hdec1⟩ := emitScopedTerm hfun_all (toF lhs) hP
      obtain ⟨Q2, i2, hQ2, hext2, hlt2, hd2, hc2, hdec2⟩ := emitScopedTerm hfun_all (toF rhs) hQ1
      have ⟨hl1_1, hl2_1⟩ := hQ1.ht_len
      have ⟨hl1_2, hl2_2⟩ := hQ2.ht_len
      have ⟨fhl1_2, fhl2_2⟩ := hQ2.hf_len
      have hlt1' : i1 < Q2.terms.length := lt_of_lt_of_le hlt1 hext2.terms_len
      have hd1' : nthNat Q2.tDepths i1 = d' + 1 := (hext2.nthNat_tDepths (by omega)).trans hd1
      have hc1' : nthList Q2.tCodes i1 = termCode fId Fin.val (toF lhs) := (hext2.nthList_tCodes (by omega)).trans hc1
      have hdec1' : decodeTerm Q2.terms i1 = termToFTerm funList (toF lhs) := (hext2.decodeTerm_eq hQ1 hlt1).trans hdec1
      let node := [1, i1, i2]
      let code := [1] ++ termCode fId (Sum.elim Empty.elim Fin.val) lhs ++ termCode fId (Sum.elim Empty.elim Fin.val) rhs
      obtain ⟨hQ, hext0⟩ := push_form_inv hQ2 node code (d' + 1)
        (Or.inr (Or.inl ⟨rfl, rfl, hlt1', hlt2, fun _ => ⟨hd1', hd2, by
          simp [node, code, nthNat_cons_zero, nthNat_cons_succ, hc1', hc2, hcode_toF]⟩⟩))
      let idx := Q2.forms.length
      let Q : Pool := { Q2 with forms := Q2.forms ++ [node], fCodes := Q2.fCodes ++ [code], fDepths := Q2.fDepths ++ [d' + 1] }
      refine ⟨Q, idx, hQ, (hext1.trans hext2).trans hext0, by simp [Q, idx],
        by simp [Q, idx, nthNat, fhl2_2], by simp [Q, idx, nthList, fhl1_2, code, sentenceCode], ?_⟩
      have hnew_node : nthList Q.forms idx = node := by simp [Q, idx, nthList]
      rw [decodeForm_equal (by simp [hnew_node, node, nthNat])]
      simp only [hnew_node, node, nthNat_cons_zero, nthNat_cons_succ, Q, bfToFForm]
      rw [hdec1', hdec2]
  | rel r args =>
      rename_i d' k
      intro P hP
      let toF : L.Term (Empty ⊕ Fin d') → L.Term (Fin d') := fun t => t.relabel (Sum.elim Empty.elim id)
      have hcode_toF : ∀ (t : L.Term (Empty ⊕ Fin d')),
          termCode fId Fin.val (toF t) = termCode fId (Sum.elim Empty.elim Fin.val) t := by
        intro t
        induction t with
        | var x => cases x with | inl e => exact Empty.elim e | inr i => rfl
        | func f args ih' =>
            simp only [toF, Term.relabel, termCode]
            congr 2
            apply List.ext_getElem
            · simp only [List.length_ofFn]
            · intro j _ _; simp only [List.getElem_ofFn]; exact ih' _
      have hlist : ∀ (m : ℕ) (ts : Fin m → L.Term (Fin d')),
          ∀ {P' : Pool}, PoolInv funList relList fId rId c_T P' →
            ∃ (Q' : Pool) (idxs : List ℕ),
              PoolInv funList relList fId rId c_T Q' ∧ PoolExt P' Q' ∧
              idxs.length = m ∧
              (∀ a ∈ idxs, a < Q'.terms.length ∧ nthNat Q'.tDepths a = d' + 1) ∧
              gatherCodes Q'.tCodes idxs = (List.ofFn fun j => termCode fId Fin.val (ts j)).flatten ∧
              idxs.map (decodeTerm Q'.terms) = List.ofFn fun j => termToFTerm funList (ts j) := by
        intro m
        induction m with
        | zero => intro ts P' hP'; exact ⟨P', [], hP', PoolExt.refl P', rfl, by simp, by simp [gatherCodes], rfl⟩
        | succ m ihm =>
            intro ts P' hP'
            obtain ⟨Q1, idx, hQ1, hext1, hlt1, hd1, hc1, hdec1⟩ := emitScopedTerm hfun_all (ts 0) hP'
            obtain ⟨Q2, idxs, hQ2, hext2, hlen2, hlt2, hc2, hdec2⟩ := ihm (fun j => ts j.succ) hQ1
            have ⟨hl1_1, hl2_1⟩ := hQ1.ht_len
            have hlt1' : idx < Q2.terms.length := lt_of_lt_of_le hlt1 hext2.terms_len
            have hd1' : nthNat Q2.tDepths idx = d' + 1 := (hext2.nthNat_tDepths (by omega)).trans hd1
            have hc1' : nthList Q2.tCodes idx = termCode fId Fin.val (ts 0) := (hext2.nthList_tCodes (by omega)).trans hc1
            have hdec1' : decodeTerm Q2.terms idx = termToFTerm funList (ts 0) := (hext2.decodeTerm_eq hQ1 hlt1).trans hdec1
            refine ⟨Q2, idx :: idxs, hQ2, hext1.trans hext2, by simp [hlen2], ?_, ?_, ?_⟩
            · intro a ha; rcases List.mem_cons.mp ha with rfl | ha'
              · exact ⟨hlt1', hd1'⟩
              · exact hlt2 a ha'
            · rw [gatherCodes_eq_flatten_map, List.map_cons, List.flatten_cons, hc1',
                  ← gatherCodes_eq_flatten_map, hc2, List.ofFn_succ, List.flatten_cons]
            · simp only [List.map_cons, hdec1', hdec2, List.ofFn_succ]
      obtain ⟨Q1, idxs, hQ1, hext1, hlen1, hlt1, hc1, hdec1⟩ := hlist k (fun j => toF (args j)) hP
      have ⟨fhl1_1, fhl2_1⟩ := hQ1.hf_len
      let ridx := symIdx relList ⟨k, r⟩
      let node := 2 :: ridx :: idxs
      let code := [2, k, rId k r] ++ (List.ofFn fun j => termCode fId (Sum.elim Empty.elim Fin.val) (args j)).flatten
      have hcode_eq : gatherCodes Q1.tCodes idxs = (List.ofFn fun j => termCode fId (Sum.elim Empty.elim Fin.val) (args j)).flatten := by
        rw [hc1]; congr 1
        apply List.ext_getElem
        · simp only [List.length_ofFn]
        · intro j _ _; simp only [List.getElem_ofFn]; exact hcode_toF _
      have hrow_mem : [k, rId k r, ridx] ∈ mkSymTbl relList rId (symIdx relList) :=
        List.mem_map.mpr ⟨⟨k, r⟩, hrel_all ⟨k, r⟩, rfl⟩
      obtain ⟨hQ, hext0⟩ := push_form_inv hQ1 node code (d' + 1)
        (Or.inr (Or.inr (Or.inl ⟨rfl, by simp [node],
          fun a ha => by simp [node] at ha; exact (hlt1 a ha).1,
          fun _ => ⟨fun a ha => by simp [node] at ha; exact (hlt1 a ha).2,
                    [k, rId k r, ridx], hrow_mem, rfl, by simp [node, hlen1, nthNat_cons_zero], rfl,
                    by simp [node, hlen1, code, hcode_eq, nthNat_cons_zero, nthNat_cons_succ]⟩⟩)))
      let idx := Q1.forms.length
      let Q : Pool := { Q1 with forms := Q1.forms ++ [node], fCodes := Q1.fCodes ++ [code], fDepths := Q1.fDepths ++ [d' + 1] }
      refine ⟨Q, idx, hQ, hext1.trans hext0, by simp [Q, idx],
        by simp [Q, idx, nthNat, fhl2_1], by simp [Q, idx, nthList, fhl1_1, code, sentenceCode], ?_⟩
      have hnew_node : nthList Q.forms idx = node := by simp [Q, idx, nthList]
      rw [decodeForm_rel (by simp [hnew_node, node, nthNat])]
      simp only [hnew_node, node, nthNat_cons_zero, nthNat_cons_succ, List.drop_succ_cons, List.drop_zero, Q, bfToFForm, ridx]
      rw [hdec1]
  | imp φ ψ ihφ ihψ =>
      rename_i d'
      intro P hP
      obtain ⟨Q1, i1, hQ1, hext1, hlt1, hd1, hc1, hdec1⟩ := ihφ hP
      obtain ⟨Q2, i2, hQ2, hext2, hlt2, hd2, hc2, hdec2⟩ := ihψ hQ1
      have ⟨fhl1_1, fhl2_1⟩ := hQ1.hf_len
      have ⟨fhl1_2, fhl2_2⟩ := hQ2.hf_len
      have hlt1' : i1 < Q2.forms.length := lt_of_lt_of_le hlt1 hext2.forms_len
      have hd1' : nthNat Q2.fDepths i1 = d' + 1 := (hext2.nthNat_fDepths (by omega)).trans hd1
      have hc1' : nthList Q2.fCodes i1 = sentenceCode fId rId φ := (hext2.nthList_fCodes (by omega)).trans hc1
      have hdec1' : decodeForm Q2.terms Q2.forms i1 = bfToFForm funList relList φ :=
        (hext2.decodeForm_eq hQ1 hlt1).trans hdec1
      let node := [3, i1, i2]
      let code := [3] ++ sentenceCode fId rId φ ++ sentenceCode fId rId ψ
      obtain ⟨hQ, hext0⟩ := push_form_inv hQ2 node code (d' + 1)
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hlt1', hlt2, fun _ => ⟨hd1', hd2, by
          simp [node, code, nthNat_cons_zero, nthNat_cons_succ, hc1', hc2]⟩⟩))))
      let idx := Q2.forms.length
      let Q : Pool := { Q2 with forms := Q2.forms ++ [node], fCodes := Q2.fCodes ++ [code], fDepths := Q2.fDepths ++ [d' + 1] }
      refine ⟨Q, idx, hQ, (hext1.trans hext2).trans hext0, by simp [Q, idx],
        by simp [Q, idx, nthNat, fhl2_2], by simp [Q, idx, nthList, fhl1_2, code, sentenceCode], ?_⟩
      have hnew_node : nthList Q.forms idx = node := by simp [Q, idx, nthList]
      rw [decodeForm_imp (by simp [hnew_node, node, nthNat])
            (by simp [hnew_node, node, nthNat]; exact hlt1')
            (by simp [hnew_node, node, nthNat]; exact hlt2)]
      simp only [hnew_node, node, nthNat_cons_zero, nthNat_cons_succ, Q, bfToFForm]
      have hda1 : decodeForm Q2.terms (Q2.forms ++ [node]) i1 = decodeForm Q2.terms Q2.forms i1 := by
        simpa using decodeForm_append (tExtra := []) (fExtra := [node]) hQ2.ht_lt hQ2.hf_tlt i1 hlt1'
      have hda2 : decodeForm Q2.terms (Q2.forms ++ [node]) i2 = decodeForm Q2.terms Q2.forms i2 := by
        simpa using decodeForm_append (tExtra := []) (fExtra := [node]) hQ2.ht_lt hQ2.hf_tlt i2 hlt2
      rw [hda1, hda2]
      simp [hdec1', hdec2]
  | all φ ih =>
      rename_i d'
      intro P hP
      obtain ⟨Q1, i1, hQ1, hext1, hlt1, hd1, hc1, hdec1⟩ := ih hP
      have ⟨fhl1_1, fhl2_1⟩ := hQ1.hf_len
      let node := [4, d', i1]
      let code := 4 :: sentenceCode fId rId φ
      obtain ⟨hQ, hext0⟩ := push_form_inv hQ1 node code (d' + 1)
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hlt1, fun _ => ⟨by simp [node, nthNat_cons_zero, nthNat_cons_succ], hd1,
          by simp [node, code, nthNat_cons_zero, nthNat_cons_succ, hc1]⟩⟩))))
      let idx := Q1.forms.length
      let Q : Pool := { Q1 with forms := Q1.forms ++ [node], fCodes := Q1.fCodes ++ [code], fDepths := Q1.fDepths ++ [d' + 1], vars := d' :: Q1.vars }
      refine ⟨Q, idx, hQ, hext1.trans hext0, by simp [Q, idx],
        by simp [Q, idx, nthNat, fhl2_1], by simp [Q, idx, nthList, fhl1_1, code, sentenceCode], ?_⟩
      have hnew_node : nthList Q.forms idx = node := by simp [Q, idx, nthList]
      rw [decodeForm_all (by simp [hnew_node, node, nthNat])
            (by simp [hnew_node, node, nthNat]; exact hlt1)]
      simp only [hnew_node, node, nthNat_cons_zero, nthNat_cons_succ, Q, bfToFForm]
      have hda1 : decodeForm Q1.terms (Q1.forms ++ [node]) i1 = decodeForm Q1.terms Q1.forms i1 := by
        simpa using decodeForm_append (tExtra := []) (fExtra := [node]) hQ1.ht_lt hQ1.hf_tlt i1 hlt1
      rw [hda1]
      simp [hdec1]

end H1Bridge


-- ===== H1_main.lean =====
-- ===== H1Main: emitSteps + checkAllW_complete + OMA.solution =====
namespace H1Bridge

open FirstOrder FirstOrder.Language OMA.S_mo_483443 H1Proof H1Comp H1Valid

-- ---------------------------------------------------------------------------
-- 7. Semantic proof-line specification (monotone under PoolExt)
-- ---------------------------------------------------------------------------

def lineOk (P : Pool) (i : ℕ) : Prop :=
  let line := nthNat P.proofLines i
  let just := nthList P.proofJust i
  let jtag := nthNat just 0
  let node := nthList P.forms line
  line < P.forms.length ∧
  ((jtag = 0 ∧ just.length = 1 ∧ ∃ r ∈ P.hyps, decodeForm P.terms P.forms (nthNat r 0) = decodeForm P.terms P.forms line ∧ nthNat r 0 < P.forms.length) ∨
   (jtag = 1 ∧ just.length = 3 ∧
      let p := nthNat just 1; let q := nthNat just 2
      let m1 := nthList P.forms (nthNat node 2)
      node.length = 3 ∧ nthNat node 0 = 3 ∧ nthNat node 1 = p ∧
      m1.length = 3 ∧ nthNat m1 0 = 3 ∧ nthNat m1 1 = q ∧ nthNat m1 2 = p) ∨
   (jtag = 2 ∧ just.length = 4 ∧
      let p := nthNat just 1; let q := nthNat just 2; let r := nthNat just 3
      let lhs := nthList P.forms (nthNat node 1)
      let rhs := nthList P.forms (nthNat node 2)
      let l2 := nthList P.forms (nthNat lhs 2)
      let r1 := nthList P.forms (nthNat rhs 1)
      let r2 := nthList P.forms (nthNat rhs 2)
      node.length = 3 ∧ nthNat node 0 = 3 ∧
      lhs.length = 3 ∧ nthNat lhs 0 = 3 ∧ nthNat lhs 1 = p ∧
      l2.length = 3 ∧ nthNat l2 0 = 3 ∧ nthNat l2 1 = q ∧ nthNat l2 2 = r ∧
      rhs.length = 3 ∧ nthNat rhs 0 = 3 ∧
      r1.length = 3 ∧ nthNat r1 0 = 3 ∧ nthNat r1 1 = p ∧ nthNat r1 2 = q ∧
      r2.length = 3 ∧ nthNat r2 0 = 3 ∧ nthNat r2 1 = p ∧ nthNat r2 2 = r) ∨
   (jtag = 3 ∧ just.length = 2 ∧
      let p := nthNat just 1
      let nnp := nthList P.forms (nthNat node 1)
      let np := nthList P.forms (nthNat nnp 1)
      let bot1 := nthList P.forms (nthNat nnp 2)
      let bot2 := nthList P.forms (nthNat np 2)
      node.length = 3 ∧ nthNat node 0 = 3 ∧ nthNat node 2 = p ∧
      nnp.length = 3 ∧ nthNat nnp 0 = 3 ∧
      np.length = 3 ∧ nthNat np 0 = 3 ∧ nthNat np 1 = p ∧
      bot1.length = 1 ∧ nthNat bot1 0 = 0 ∧
      bot2.length = 1 ∧ nthNat bot2 0 = 0) ∨
   (jtag = 4 ∧ just.length = 4 ∧
      let x := nthNat just 1; let p := nthNat just 2; let t := nthNat just 3
      let lhs := nthList P.forms (nthNat node 1)
      node.length = 3 ∧ nthNat node 0 = 3 ∧
      lhs.length = 3 ∧ nthNat lhs 0 = 4 ∧ nthNat lhs 1 = x ∧ nthNat lhs 2 = p ∧
      p ∈ P.fCanon ∧ x ∈ P.vars ∧ t ∈ P.tCanon ∧ nthNat node 2 ∈ P.fCanon ∧
      (decodeForm P.terms P.forms p).freeFor x (decodeTerm P.terms t) = true ∧
      (decodeForm P.terms P.forms p).subst x (decodeTerm P.terms t) = decodeForm P.terms P.forms (nthNat node 2)) ∨
   (jtag = 5 ∧ just.length = 4 ∧
      let x := nthNat just 1; let p := nthNat just 2; let q := nthNat just 3
      let lhs := nthList P.forms (nthNat node 1)
      let impPQ := nthList P.forms (nthNat lhs 2)
      let rhs := nthList P.forms (nthNat node 2)
      let allP := nthList P.forms (nthNat rhs 1)
      let allQ := nthList P.forms (nthNat rhs 2)
      node.length = 3 ∧ nthNat node 0 = 3 ∧
      lhs.length = 3 ∧ nthNat lhs 0 = 4 ∧ nthNat lhs 1 = x ∧
      impPQ.length = 3 ∧ nthNat impPQ 0 = 3 ∧ nthNat impPQ 1 = p ∧ nthNat impPQ 2 = q ∧
      rhs.length = 3 ∧ nthNat rhs 0 = 3 ∧
      allP.length = 3 ∧ nthNat allP 0 = 4 ∧ nthNat allP 1 = x ∧ nthNat allP 2 = p ∧
      allQ.length = 3 ∧ nthNat allQ 0 = 4 ∧ nthNat allQ 1 = x ∧ nthNat allQ 2 = q) ∨
   (jtag = 6 ∧ just.length = 3 ∧
      let x := nthNat just 1; let p := nthNat just 2
      let rhs := nthList P.forms (nthNat node 2)
      node.length = 3 ∧ nthNat node 0 = 3 ∧ nthNat node 1 = p ∧
      rhs.length = 3 ∧ nthNat rhs 0 = 4 ∧ nthNat rhs 1 = x ∧ nthNat rhs 2 = p ∧
      x ∈ P.vars ∧ (decodeForm P.terms P.forms p).isFree x = false) ∨
   (jtag = 7 ∧ just.length = 2 ∧
      let t := nthNat just 1
      node.length = 3 ∧ nthNat node 0 = 1 ∧ nthNat node 1 = t ∧ nthNat node 2 = t) ∨
   (jtag = 8 ∧ just.length = 5 ∧
      let x := nthNat just 1; let p := nthNat just 2; let t1 := nthNat just 3; let t2 := nthNat just 4
      let eqN := nthList P.forms (nthNat node 1)
      let rhs := nthList P.forms (nthNat node 2)
      node.length = 3 ∧ nthNat node 0 = 3 ∧
      eqN.length = 3 ∧ nthNat eqN 0 = 1 ∧ nthNat eqN 1 = t1 ∧ nthNat eqN 2 = t2 ∧
      rhs.length = 3 ∧ nthNat rhs 0 = 3 ∧
      p ∈ P.fCanon ∧ x ∈ P.vars ∧ t1 ∈ P.tCanon ∧ t2 ∈ P.tCanon ∧
      nthNat rhs 1 ∈ P.fCanon ∧ nthNat rhs 2 ∈ P.fCanon ∧
      (decodeForm P.terms P.forms p).freeFor x (decodeTerm P.terms t1) = true ∧
      (decodeForm P.terms P.forms p).freeFor x (decodeTerm P.terms t2) = true ∧
      (decodeForm P.terms P.forms p).subst x (decodeTerm P.terms t1) = decodeForm P.terms P.forms (nthNat rhs 1) ∧
      (decodeForm P.terms P.forms p).subst x (decodeTerm P.terms t2) = decodeForm P.terms P.forms (nthNat rhs 2)) ∨
   (jtag = 9 ∧ just.length = 3 ∧
      let i1 := nthNat just 1; let i2 := nthNat just 2
      let impN := nthList P.forms (nthNat P.proofLines i1)
      i1 < i ∧ i2 < i ∧
      impN.length = 3 ∧ nthNat impN 0 = 3 ∧
      nthNat impN 1 = nthNat P.proofLines i2 ∧ nthNat impN 2 = line) ∨
   (jtag = 10 ∧ just.length = 3 ∧
      let x := nthNat just 1; let i1 := nthNat just 2
      i1 < i ∧ node.length = 3 ∧ nthNat node 0 = 4 ∧
      nthNat node 1 = x ∧ nthNat node 2 = nthNat P.proofLines i1))

-- Monotonicity of `lineOk` under `PoolExt` preserving `proofLines`/`proofJust`
lemma PoolExt.tCanon_mono {P Q : Pool} (h : PoolExt P Q) {x : ℕ} (hx : x ∈ P.tCanon) : x ∈ Q.tCanon := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  exact List.mem_map.mpr ⟨e, h.tCache e he, rfl⟩

lemma PoolExt.fCanon_mono {P Q : Pool} (h : PoolExt P Q) {x : ℕ} (hx : x ∈ P.fCanon) : x ∈ Q.fCanon := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  exact List.mem_map.mpr ⟨e, h.fCache e he, rfl⟩

lemma PoolInv.tCanon_lt {L : FirstOrder.Language.{0, 0}} {funList : List (Σ k, L.Functions k)}
    {relList : List (Σ k, L.Relations k)} {fId : (k : ℕ) → L.Functions k → ℕ}
    {rId : (k : ℕ) → L.Relations k → ℕ} {c_T : Nat.Partrec.Code} {P : Pool}
    (hP : PoolInv funList relList fId rId c_T P) {t : ℕ} (ht : t ∈ P.tCanon) : t < P.terms.length := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht; exact (hP.htc e he).1

lemma PoolInv.fCanon_lt {L : FirstOrder.Language.{0, 0}} {funList : List (Σ k, L.Functions k)}
    {relList : List (Σ k, L.Relations k)} {fId : (k : ℕ) → L.Functions k → ℕ}
    {rId : (k : ℕ) → L.Relations k → ℕ} {c_T : Nat.Partrec.Code} {P : Pool}
    (hP : PoolInv funList relList fId rId c_T P) {p : ℕ} (hp : p ∈ P.fCanon) : p < P.forms.length := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp; exact (hP.hfc e he).1

lemma PoolInv.fCache_eq_of_snd {L : FirstOrder.Language.{0, 0}} {funList : List (Σ k, L.Functions k)}
    {relList : List (Σ k, L.Relations k)} {fId : (k : ℕ) → L.Functions k → ℕ}
    {rId : (k : ℕ) → L.Relations k → ℕ} {c_T : Nat.Partrec.Code} {P : Pool}
    (hP : PoolInv funList relList fId rId c_T P) {p : FForm} {i₁ i₂ : ℕ}
    (h1 : (p, i₁) ∈ P.fCache) (h2 : (p, i₂) ∈ P.fCache) : i₁ = i₂ :=
  (hP.hf_inj (p, i₁) h1 (p, i₂) h2).mpr rfl

lemma PoolInv.addVar {L : FirstOrder.Language.{0, 0}} {funList : List (Σ k, L.Functions k)}
    {relList : List (Σ k, L.Relations k)} {fId : (k : ℕ) → L.Functions k → ℕ}
    {rId : (k : ℕ) → L.Relations k → ℕ} {c_T : Nat.Partrec.Code} {P : Pool}
    (hP : PoolInv funList relList fId rId c_T P) (x : ℕ) :
    let Q : Pool := { P with vars := x :: P.vars }
    PoolInv funList relList fId rId c_T Q ∧ PoolExt P Q := by
  intro Q
  exact ⟨{
    ht_chk := hP.ht_chk, hf_chk := hP.hf_chk, htc := hP.htc, hfc := hP.hfc
    ht_inj := hP.ht_inj, hf_inj := hP.hf_inj, ht_cl := hP.ht_cl
    hf_tcl := hP.hf_tcl, hf_fcl := hP.hf_fcl
    hbind := fun p hp ht => List.mem_cons_of_mem _ (hP.hbind p hp ht)
    hhyp := hP.hhyp
  }, ⟨⟨[], by simp [Q]⟩, ⟨[], by simp [Q]⟩, ⟨[], by simp [Q]⟩,
      ⟨[], by simp [Q]⟩, ⟨[], by simp [Q]⟩, ⟨[], by simp [Q]⟩,
      fun _ h => h, fun _ h => h, fun y hy => List.mem_cons_of_mem _ hy, fun _ h => h⟩⟩

lemma lineOk_mono {L : FirstOrder.Language.{0, 0}} {funList : List (Σ k, L.Functions k)}
    {relList : List (Σ k, L.Relations k)} {fId : (k : ℕ) → L.Functions k → ℕ}
    {rId : (k : ℕ) → L.Relations k → ℕ} {c_T : Nat.Partrec.Code} {P Q : Pool}
    (hP : PoolInv funList relList fId rId c_T P) (hext : PoolExt P Q)
    (hpl : ∀ k < P.proofLines.length, nthNat Q.proofLines k = nthNat P.proofLines k)
    (hpj : ∀ k < P.proofJust.length, nthList Q.proofJust k = nthList P.proofJust k)
    (hpl_lt : ∀ k < P.proofLines.length, nthNat P.proofLines k < P.forms.length)
    {i : ℕ} (hi_l : i < P.proofLines.length) (hi_j : i < P.proofJust.length)
    (hok : lineOk P i) : lineOk Q i := by
  have hsub_lt : ∀ {k : ℕ}, k < P.forms.length →
      (nthNat (nthList P.forms k) 0 = 3 → nthNat (nthList P.forms k) 1 < k ∧ nthNat (nthList P.forms k) 2 < k) ∧
      (nthNat (nthList P.forms k) 0 = 4 → nthNat (nthList P.forms k) 2 < k) := by
    intro k hk
    rcases checkForms_node_spec hP.hf_chk hk with h | h | h | h | h
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
    · exact ⟨fun _ => ⟨h.2.2.1, h.2.2.2.1⟩, by omega⟩
    · exact ⟨by omega, fun _ => h.2.2.1⟩
  unfold lineOk at hok ⊢
  dsimp only at hok ⊢
  rw [hpl i hi_l, hpj i hi_j]
  obtain ⟨hlt, hcases⟩ := hok
  have hnode := hext.nthList_forms hlt
  refine ⟨lt_of_lt_of_le hlt hext.forms_len, ?_⟩
  rcases hcases with
    ⟨jt, jl, r, hr, hreq, hrlt⟩ |
    ⟨jt, jl, hnl, hn0, hn1, hm1l, hm10, hm11, hm12⟩ |
    ⟨jt, jl, hnl, hn0, hll, hl0, hl1, hl2l, hl20, hl21, hl22, hrl, hr0, hr1l, hr10, hr11, hr12, hr2l, hr20, hr21, hr22⟩ |
    ⟨jt, jl, hnl, hn0, hn2, hnnpl, hnnp0, hnpl, hnp0, hnp1, hb1l, hb10, hb2l, hb20⟩ |
    ⟨jt, jl, hnl, hn0, hll, hl0, hl1, hl2, hpc, hxv, htc, hn2c, hff, hsub⟩ |
    ⟨jt, jl, hnl, hn0, hll, hl0, hl1, hiPQl, hiPQ0, hiPQ1, hiPQ2, hrl, hr0, haPl, haP0, haP1, haP2, haQl, haQ0, haQ1, haQ2⟩ |
    ⟨jt, jl, hnl, hn0, hn1, hrl, hr0, hr1, hr2, hxv, hif⟩ |
    ⟨jt, jl, hnl, hn0, hn1, hn2⟩ |
    ⟨jt, jl, hnl, hn0, heql, heq0, heq1, heq2, hrl, hr0, hpc, hxv, ht1c, ht2c, hr1c, hr2c, hff1, hff2, hsub1, hsub2⟩ |
    ⟨jt, jl, hi1, hi2, himpl, himp0, himp1, himp2⟩ |
    ⟨jt, jl, hi1, hnl, hn0, hn1, hn2⟩
  · left
    exact ⟨jt, jl, r, hext.hyps r hr,
      by rw [hext.decodeForm_eq hP hrlt, hext.decodeForm_eq hP hlt, hreq],
      lt_of_lt_of_le hrlt hext.forms_len⟩
  · right; left
    have ⟨_, ha2⟩ := (hsub_lt hlt).1 hn0
    rw [hnode, hext.nthList_forms (lt_trans ha2 hlt)]
    exact ⟨jt, jl, hnl, hn0, hn1, hm1l, hm10, hm11, hm12⟩
  · right; right; left
    have ⟨ha1, ha2⟩ := (hsub_lt hlt).1 hn0
    have ⟨_, hla2⟩ := (hsub_lt (lt_trans ha1 hlt)).1 hl0
    have ⟨hra1, hra2⟩ := (hsub_lt (lt_trans ha2 hlt)).1 hr0
    rw [hnode, hext.nthList_forms (lt_trans ha1 hlt), hext.nthList_forms (lt_trans ha2 hlt),
        hext.nthList_forms (lt_trans hla2 (lt_trans ha1 hlt)),
        hext.nthList_forms (lt_trans hra1 (lt_trans ha2 hlt)),
        hext.nthList_forms (lt_trans hra2 (lt_trans ha2 hlt))]
    exact ⟨jt, jl, hnl, hn0, hll, hl0, hl1, hl2l, hl20, hl21, hl22, hrl, hr0, hr1l, hr10, hr11, hr12, hr2l, hr20, hr21, hr22⟩
  · right; right; right; left
    have ⟨ha1, _⟩ := (hsub_lt hlt).1 hn0
    have ⟨hb1, hb2⟩ := (hsub_lt (lt_trans ha1 hlt)).1 hnnp0
    have ⟨_, hc2⟩ := (hsub_lt (lt_trans hb1 (lt_trans ha1 hlt))).1 hnp0
    rw [hnode, hext.nthList_forms (lt_trans ha1 hlt),
        hext.nthList_forms (lt_trans hb1 (lt_trans ha1 hlt)),
        hext.nthList_forms (lt_trans hb2 (lt_trans ha1 hlt)),
        hext.nthList_forms (lt_trans hc2 (lt_trans hb1 (lt_trans ha1 hlt)))]
    exact ⟨jt, jl, hnl, hn0, hn2, hnnpl, hnnp0, hnpl, hnp0, hnp1, hb1l, hb10, hb2l, hb20⟩
  · right; right; right; right; left
    have ⟨ha1, _⟩ := (hsub_lt hlt).1 hn0
    rw [hnode, hext.nthList_forms (lt_trans ha1 hlt),
        hext.decodeForm_eq hP (hP.fCanon_lt hpc), hext.decodeTerm_eq hP (hP.tCanon_lt htc),
        hext.decodeForm_eq hP (hP.fCanon_lt hn2c)]
    exact ⟨jt, jl, hnl, hn0, hll, hl0, hl1, hl2,
      hext.fCanon_mono hpc, hext.vars _ hxv, hext.tCanon_mono htc, hext.fCanon_mono hn2c, hff, hsub⟩
  · right; right; right; right; right; left
    have ⟨ha1, ha2⟩ := (hsub_lt hlt).1 hn0
    have hlb2 := (hsub_lt (lt_trans ha1 hlt)).2 hl0
    have ⟨hr1, hr2⟩ := (hsub_lt (lt_trans ha2 hlt)).1 hr0
    rw [hnode, hext.nthList_forms (lt_trans ha1 hlt),
        hext.nthList_forms (lt_trans hlb2 (lt_trans ha1 hlt)),
        hext.nthList_forms (lt_trans ha2 hlt),
        hext.nthList_forms (lt_trans hr1 (lt_trans ha2 hlt)),
        hext.nthList_forms (lt_trans hr2 (lt_trans ha2 hlt))]
    exact ⟨jt, jl, hnl, hn0, hll, hl0, hl1, hiPQl, hiPQ0, hiPQ1, hiPQ2, hrl, hr0, haPl, haP0, haP1, haP2, haQl, haQ0, haQ1, haQ2⟩
  · right; right; right; right; right; right; left
    have ⟨_, ha2⟩ := (hsub_lt hlt).1 hn0
    rw [hnode, hext.nthList_forms (lt_trans ha2 hlt),
        hext.decodeForm_eq hP (by have := (hsub_lt (lt_trans ha2 hlt)).2 hr0; omega)]
    exact ⟨jt, jl, hnl, hn0, hn1, hrl, hr0, hr1, hr2, hext.vars _ hxv, hif⟩
  · right; right; right; right; right; right; right; left
    rw [hnode]; exact ⟨jt, jl, hnl, hn0, hn1, hn2⟩
  · right; right; right; right; right; right; right; right; left
    have ⟨ha1, ha2⟩ := (hsub_lt hlt).1 hn0
    rw [hnode, hext.nthList_forms (lt_trans ha1 hlt), hext.nthList_forms (lt_trans ha2 hlt),
        hext.decodeForm_eq hP (hP.fCanon_lt hpc),
        hext.decodeTerm_eq hP (hP.tCanon_lt ht1c), hext.decodeTerm_eq hP (hP.tCanon_lt ht2c),
        hext.decodeForm_eq hP (hP.fCanon_lt hr1c), hext.decodeForm_eq hP (hP.fCanon_lt hr2c)]
    exact ⟨jt, jl, hnl, hn0, heql, heq0, heq1, heq2, hrl, hr0,
      hext.fCanon_mono hpc, hext.vars _ hxv, hext.tCanon_mono ht1c, hext.tCanon_mono ht2c,
      hext.fCanon_mono hr1c, hext.fCanon_mono hr2c, hff1, hff2, hsub1, hsub2⟩
  · right; right; right; right; right; right; right; right; right; left
    have hi1_l : nthNat (nthList P.proofJust i) 1 < P.proofLines.length := lt_trans hi1 hi_l
    have hi2_l : nthNat (nthList P.proofJust i) 2 < P.proofLines.length := lt_trans hi2 hi_l
    have himp_lt : nthNat P.proofLines (nthNat (nthList P.proofJust i) 1) < P.forms.length := hpl_lt _ hi1_l
    rw [hpl _ hi1_l, hpl _ hi2_l, hext.nthList_forms himp_lt]
    exact ⟨jt, jl, hi1, hi2, himpl, himp0, himp1, himp2⟩
  · right; right; right; right; right; right; right; right; right; right
    have hi1_l : nthNat (nthList P.proofJust i) 2 < P.proofLines.length := lt_trans hi1 hi_l
    rw [hnode, hpl _ hi1_l]
    exact ⟨jt, jl, hi1, hnl, hn0, hn1, hn2⟩

-- ---------------------------------------------------------------------------
-- 8. Convert `∀ i < proofLines.length, lineOk Q i` into `checkProofLines = true`
-- ---------------------------------------------------------------------------

lemma checkProofLines_of_lineOk {L : FirstOrder.Language.{0, 0}} {funList : List (Σ k, L.Functions k)}
    {relList : List (Σ k, L.Relations k)} {fId : (k : ℕ) → L.Functions k → ℕ}
    {rId : (k : ℕ) → L.Relations k → ℕ} {c_T : Nat.Partrec.Code} (Q : Pool)
    (hQ : PoolInv funList relList fId rId c_T Q)
    (hlen : Q.proofLines.length = Q.proofJust.length)
    (hok : ∀ i < Q.proofLines.length, lineOk Q i) :
    checkProofLines Q.forms (mkIsFreeR Q.terms Q.forms Q.vars)
      (mkFreeForR Q.terms Q.forms Q.vars)
      (mkFSubstR Q.terms Q.forms Q.tCanon Q.fCanon Q.vars)
      Q.hyps Q.proofJust Q.proofLines (mkFEqR Q.terms Q.forms) = true := by
  unfold checkProofLines
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hlen, ?_⟩
  rw [List.all_eq_true]
  intro i hi
  rw [List.mem_range] at hi
  obtain ⟨hlt, hcases⟩ := hok i hi
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hlt, ?_⟩
  rcases hcases with
    ⟨jt, jl, r, hr, hreq, hrlt⟩ |
    ⟨jt, jl, hnl, hn0, hn1, hm1l, hm10, hm11, hm12⟩ |
    ⟨jt, jl, hnl, hn0, hll, hl0, hl1, hl2l, hl20, hl21, hl22, hrl, hr0, hr1l, hr10, hr11, hr12, hr2l, hr20, hr21, hr22⟩ |
    ⟨jt, jl, hnl, hn0, hn2, hnnpl, hnnp0, hnpl, hnp0, hnp1, hb1l, hb10, hb2l, hb20⟩ |
    ⟨jt, jl, hnl, hn0, hll, hl0, hl1, hl2, hpc, hxv, htc, hn2c, hff, hsub⟩ |
    ⟨jt, jl, hnl, hn0, hll, hl0, hl1, hiPQl, hiPQ0, hiPQ1, hiPQ2, hrl, hr0, haPl, haP0, haP1, haP2, haQl, haQ0, haQ1, haQ2⟩ |
    ⟨jt, jl, hnl, hn0, hn1, hrl, hr0, hr1, hr2, hxv, hif⟩ |
    ⟨jt, jl, hnl, hn0, hn1, hn2⟩ |
    ⟨jt, jl, hnl, hn0, heql, heq0, heq1, heq2, hrl, hr0, hpc, hxv, ht1c, ht2c, hr1c, hr2c, hff1, hff2, hsub1, hsub2⟩ |
    ⟨jt, jl, hi1, hi2, himpl, himp0, himp1, himp2⟩ |
    ⟨jt, jl, hi1, hnl, hn0, hn1, hn2⟩
  · simp only [jt, ite_true, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨jl, List.any_eq_true.mpr ⟨r, hr, ?_⟩⟩
    rw [Bool.or_eq_true]; right
    exact memRow_iff.mpr (mem_mkFEqR_iff.mpr ⟨hrlt, hlt, hreq⟩)
  · simp [jt, jl, hnl, hn0, hn1, hm1l, hm10, hm11, hm12]
  · simp [jt, jl, hnl, hn0, hll, hl0, hl1, hl2l, hl20, hl21, hl22, hrl, hr0, hr1l, hr10, hr11, hr12, hr2l, hr20, hr21, hr22]
  · simp [jt, jl, hnl, hn0, hn2, hnnpl, hnnp0, hnpl, hnp0, hnp1, hb1l, hb10, hb2l, hb20]
  · have ht_lt : nthNat (nthList Q.proofJust i) 3 < Q.terms.length := hQ.tCanon_lt htc
    have hp_lt : nthNat (nthList Q.proofJust i) 2 < Q.forms.length := hQ.fCanon_lt hpc
    simp [jt, jl, hnl, hn0, hll, hl0, hl1, hl2,
      memRow_iff.mpr (mem_mkFreeForR_iff.mpr ⟨hp_lt, hxv, ht_lt, hff⟩),
      memRow_iff.mpr (mem_mkFSubstR_iff.mpr ⟨hpc, hxv, htc, hn2c, hsub⟩)]
  · simp [jt, jl, hnl, hn0, hll, hl0, hl1, hiPQl, hiPQ0, hiPQ1, hiPQ2, hrl, hr0, haPl, haP0, haP1, haP2, haQl, haQ0, haQ1, haQ2]
  · have hrhs_lt : nthNat (nthList Q.forms (nthNat Q.proofLines i)) 2 < Q.forms.length := by
      rcases checkForms_node_spec hQ.hf_chk hlt with h | h | h | h | h
      · omega
      · omega
      · omega
      · exact lt_trans h.2.2.2.1 hlt
      · omega
    have hp_lt : nthNat (nthList Q.proofJust i) 2 < Q.forms.length := by
      rcases checkForms_node_spec hQ.hf_chk hrhs_lt with h | h | h | h | h
      · omega
      · omega
      · omega
      · omega
      · rw [← hr2]; exact lt_trans h.2.2.1 hrhs_lt
    simp only [jt, jl, hnl, hn0, hn1, hrl, hr0, hr1, hr2,
      Bool.and_eq_true, decide_eq_true_eq, ite_true]
    exact memRow_iff.mpr (mem_mkIsFreeR_iff.mpr ⟨hp_lt, hxv, by rw [hif]; rfl⟩)
  · simp [jt, jl, hnl, hn0, hn1, hn2]
  · have hp_lt : nthNat (nthList Q.proofJust i) 2 < Q.forms.length := hQ.fCanon_lt hpc
    have ht1_lt : nthNat (nthList Q.proofJust i) 3 < Q.terms.length := hQ.tCanon_lt ht1c
    have ht2_lt : nthNat (nthList Q.proofJust i) 4 < Q.terms.length := hQ.tCanon_lt ht2c
    simp [jt, jl, hnl, hn0, heql, heq0, heq1, heq2, hrl, hr0,
      memRow_iff.mpr (mem_mkFreeForR_iff.mpr ⟨hp_lt, hxv, ht1_lt, hff1⟩),
      memRow_iff.mpr (mem_mkFreeForR_iff.mpr ⟨hp_lt, hxv, ht2_lt, hff2⟩),
      memRow_iff.mpr (mem_mkFSubstR_iff.mpr ⟨hpc, hxv, ht1c, hr1c, hsub1⟩),
      memRow_iff.mpr (mem_mkFSubstR_iff.mpr ⟨hpc, hxv, ht2c, hr2c, hsub2⟩)]
  · simp [jt, jl, hi1, hi2, himpl, himp0, himp1, himp2]
  · simp [jt, jl, hi1, hnl, hn0, hn1, hn2]

end H1Bridge


-- ===== H1_main2.lean =====
-- ===== H1Main2: emitSteps + checkAllW_complete + OMA.solution =====
namespace H1Bridge

open FirstOrder FirstOrder.Language OMA.S_mo_483443 H1Proof H1Comp H1Valid

-- Tiny helper: push a finished proof line onto `Pool`
lemma push_line_inv {L : FirstOrder.Language.{0, 0}}
    {funList : List (Σ k, L.Functions k)} {relList : List (Σ k, L.Relations k)}
    {fId : (k : ℕ) → L.Functions k → ℕ} {rId : (k : ℕ) → L.Relations k → ℕ}
    {c_T : Nat.Partrec.Code} {P : Pool}
    (hP : PoolInv funList relList fId rId c_T P)
    (line : ℕ) (just : List ℕ)
    (hlen : P.proofLines.length = P.proofJust.length)
    (hpl_lt : ∀ k < P.proofLines.length, nthNat P.proofLines k < P.forms.length)
    (hok_old : ∀ k < P.proofLines.length, lineOk P k)
    (hok_new : lineOk { P with proofLines := P.proofLines ++ [line], proofJust := P.proofJust ++ [just] } P.proofLines.length) :
    let Q : Pool := { P with proofLines := P.proofLines ++ [line], proofJust := P.proofJust ++ [just] }
    PoolInv funList relList fId rId c_T Q ∧
    PoolExt P Q ∧
    Q.proofLines.length = P.proofLines.length + 1 ∧
    Q.proofJust.length = Q.proofLines.length ∧
    (∀ k < P.proofLines.length, nthNat Q.proofLines k = nthNat P.proofLines k) ∧
    (∀ k < Q.proofLines.length, lineOk Q k) := by
  intro Q
  have hext : PoolExt P Q :=
    ⟨⟨[], by simp [Q]⟩, ⟨[], by simp [Q]⟩, ⟨[], by simp [Q]⟩,
     ⟨[], by simp [Q]⟩, ⟨[], by simp [Q]⟩, ⟨[], by simp [Q]⟩,
     fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩
  have hQ : PoolInv funList relList fId rId c_T Q := {
    ht_chk := hP.ht_chk, hf_chk := hP.hf_chk, htc := hP.htc, hfc := hP.hfc
    ht_inj := hP.ht_inj, hf_inj := hP.hf_inj, ht_cl := hP.ht_cl
    hf_tcl := hP.hf_tcl, hf_fcl := hP.hf_fcl, hbind := hP.hbind, hhyp := hP.hhyp
  }
  have hpl_eq : ∀ k < P.proofLines.length, nthNat Q.proofLines k = nthNat P.proofLines k := fun k hk =>
    nthNat_append_left hk
  have hpj_eq : ∀ k < P.proofJust.length, nthList Q.proofJust k = nthList P.proofJust k := fun k hk =>
    nthList_append_left hk
  refine ⟨hQ, hext, by simp [Q], by simp [Q, hlen], hpl_eq, fun k hk => ?_⟩
  simp only [Q, List.length_append, List.length_singleton] at hk
  by_cases hlt : k < P.proofLines.length
  · exact lineOk_mono hP hext hpl_eq hpj_eq hpl_lt hlt (by omega) (hok_old k hlt)
  · have : k = P.proofLines.length := by omega
    subst this; exact hok_new

-- Helper: extract node shape from `fCache` membership for `imp`, `all`, `equal`
lemma PoolInv.imp_node {L : FirstOrder.Language.{0, 0}} {funList : List (Σ k, L.Functions k)}
    {relList : List (Σ k, L.Relations k)} {fId : (k : ℕ) → L.Functions k → ℕ}
    {rId : (k : ℕ) → L.Relations k → ℕ} {c_T : Nat.Partrec.Code} {P : Pool}
    (hP : PoolInv funList relList fId rId c_T P)
    {p q : FForm} {idx : ℕ} (hmem : (.imp p q, idx) ∈ P.fCache) :
    let node := nthList P.forms idx
    idx < P.forms.length ∧ node.length = 3 ∧ nthNat node 0 = 3 ∧
    (p, nthNat node 1) ∈ P.fCache ∧ (q, nthNat node 2) ∈ P.fCache := by
  obtain ⟨hlt, hdec⟩ := hP.hfc _ hmem
  rcases checkForms_node_spec hP.hf_chk hlt with
    ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, hlen, hp1, hp2, _⟩ | ⟨h4, _, hp2, _⟩
  · rw [decodeForm_falsum h0] at hdec; cases hdec
  · rw [decodeForm_equal h1] at hdec; cases hdec
  · rw [decodeForm_rel h2] at hdec; cases hdec
  · rw [decodeForm_imp h3 hp1 hp2] at hdec
    injection hdec with ep eq
    have ⟨hc1, hc2⟩ := (hP.hf_fcl _ hmem).1 h3
    obtain ⟨e1, he1, he1_eq⟩ := List.mem_map.mp hc1
    obtain ⟨e2, he2, he2_eq⟩ := List.mem_map.mp hc2
    have h1d : e1.1 = p := by rw [← ep, ← (hP.hfc e1 he1).2, he1_eq]
    have h2d : e2.1 = q := by rw [← eq, ← (hP.hfc e2 he2).2, he2_eq]
    exact ⟨hlt, hlen, h3, by rwa [← h1d, ← he1_eq], by rwa [← h2d, ← he2_eq]⟩
  · rw [decodeForm_all h4 hp2] at hdec; cases hdec

lemma PoolInv.all_node {L : FirstOrder.Language.{0, 0}} {funList : List (Σ k, L.Functions k)}
    {relList : List (Σ k, L.Relations k)} {fId : (k : ℕ) → L.Functions k → ℕ}
    {rId : (k : ℕ) → L.Relations k → ℕ} {c_T : Nat.Partrec.Code} {P : Pool}
    (hP : PoolInv funList relList fId rId c_T P)
    {x : ℕ} {p : FForm} {idx : ℕ} (hmem : (.all x p, idx) ∈ P.fCache) :
    let node := nthList P.forms idx
    idx < P.forms.length ∧ node.length = 3 ∧ nthNat node 0 = 4 ∧
    nthNat node 1 = x ∧ (p, nthNat node 2) ∈ P.fCache := by
  obtain ⟨hlt, hdec⟩ := hP.hfc _ hmem
  rcases checkForms_node_spec hP.hf_chk hlt with
    ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _, hp1, hp2, _⟩ | ⟨h4, hlen, hp2, _⟩
  · rw [decodeForm_falsum h0] at hdec; cases hdec
  · rw [decodeForm_equal h1] at hdec; cases hdec
  · rw [decodeForm_rel h2] at hdec; cases hdec
  · rw [decodeForm_imp h3 hp1 hp2] at hdec; cases hdec
  · rw [decodeForm_all h4 hp2] at hdec
    injection hdec with ex ep
    have hc2 := (hP.hf_fcl _ hmem).2 h4
    obtain ⟨e2, he2, he2_eq⟩ := List.mem_map.mp hc2
    have h2d : e2.1 = p := by rw [← ep, ← (hP.hfc e2 he2).2, he2_eq]
    exact ⟨hlt, hlen, h4, ex, by rwa [← h2d, ← he2_eq]⟩

lemma PoolInv.equal_node {L : FirstOrder.Language.{0, 0}} {funList : List (Σ k, L.Functions k)}
    {relList : List (Σ k, L.Relations k)} {fId : (k : ℕ) → L.Functions k → ℕ}
    {rId : (k : ℕ) → L.Relations k → ℕ} {c_T : Nat.Partrec.Code} {P : Pool}
    (hP : PoolInv funList relList fId rId c_T P)
    {t₁ t₂ : FTerm} {idx : ℕ} (hmem : (.equal t₁ t₂, idx) ∈ P.fCache) :
    let node := nthList P.forms idx
    idx < P.forms.length ∧ node.length = 3 ∧ nthNat node 0 = 1 ∧
    (t₁, nthNat node 1) ∈ P.tCache ∧ (t₂, nthNat node 2) ∈ P.tCache := by
  obtain ⟨hlt, hdec⟩ := hP.hfc _ hmem
  rcases checkForms_node_spec hP.hf_chk hlt with
    ⟨h0, _⟩ | ⟨h1, hlen, _, _, _⟩ | ⟨h2, _⟩ | ⟨h3, _, hp1, hp2, _⟩ | ⟨h4, _, hp2, _⟩
  · rw [decodeForm_falsum h0] at hdec; cases hdec
  · rw [decodeForm_equal h1] at hdec
    injection hdec with et1 et2
    have ⟨hc1, hc2⟩ := (hP.hf_tcl _ hmem).1 h1
    obtain ⟨e1, he1, he1_eq⟩ := List.mem_map.mp hc1
    obtain ⟨e2, he2, he2_eq⟩ := List.mem_map.mp hc2
    have h1d : e1.1 = t₁ := by rw [← et1, ← (hP.htc e1 he1).2, he1_eq]
    have h2d : e2.1 = t₂ := by rw [← et2, ← (hP.htc e2 he2).2, he2_eq]
    exact ⟨hlt, hlen, h1, by rwa [← h1d, ← he1_eq], by rwa [← h2d, ← he2_eq]⟩
  · rw [decodeForm_rel h2] at hdec; cases hdec
  · rw [decodeForm_imp h3 hp1 hp2] at hdec; cases hdec
  · rw [decodeForm_all h4 hp2] at hdec; cases hdec

lemma PoolInv.falsum_node {L : FirstOrder.Language.{0, 0}} {funList : List (Σ k, L.Functions k)}
    {relList : List (Σ k, L.Relations k)} {fId : (k : ℕ) → L.Functions k → ℕ}
    {rId : (k : ℕ) → L.Relations k → ℕ} {c_T : Nat.Partrec.Code} {P : Pool}
    (hP : PoolInv funList relList fId rId c_T P)
    {idx : ℕ} (hmem : (.falsum, idx) ∈ P.fCache) :
    let node := nthList P.forms idx
    idx < P.forms.length ∧ node.length = 1 ∧ nthNat node 0 = 0 := by
  obtain ⟨hlt, hdec⟩ := hP.hfc _ hmem
  rcases checkForms_node_spec hP.hf_chk hlt with
    ⟨h0, hlen, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _, hp1, hp2, _⟩ | ⟨h4, _, hp2, _⟩
  · exact ⟨hlt, hlen, h0⟩
  · rw [decodeForm_equal h1] at hdec; cases hdec
  · rw [decodeForm_rel h2] at hdec; cases hdec
  · rw [decodeForm_imp h3 hp1 hp2] at hdec; cases hdec
  · rw [decodeForm_all h4 hp2] at hdec; cases hdec

-- Real `emitSteps`: emits exact justifications for all 11 rules!
lemma emitSteps {L : FirstOrder.Language.{0, 0}}
    {funList : List (Σ k, L.Functions k)} {relList : List (Σ k, L.Relations k)}
    {fId : (k : ℕ) → L.Functions k → ℕ} {rId : (k : ℕ) → L.Relations k → ℕ}
    {c_T : Nat.Partrec.Code}
    {isHyp : FForm → Bool}
    (steps : List ProofStep) (seen seen' : List FForm)
    (hrun : runProof isHyp seen steps = some seen')
    {P : Pool} (hP : PoolInv funList relList fId rId c_T P)
    (hseen_len : P.proofLines.length = seen.length)
    (hj_len : P.proofJust.length = P.proofLines.length)
    (hseen_cache : ∀ (i : ℕ) (hi : i < seen.length), (seen[i], nthNat P.proofLines i) ∈ P.fCache)
    (hok_old : ∀ i, i < P.proofLines.length → lineOk P i)
    (hhyp_mem : ∀ q, isHyp q = true → ∃ r ∈ P.hyps, decodeForm P.terms P.forms (nthNat r 0) = q ∧ nthNat r 0 < P.forms.length) :
    ∃ Q : Pool,
      PoolInv funList relList fId rId c_T Q ∧
      PoolExt P Q ∧
      Q.proofLines.length = seen'.length ∧
      Q.proofJust.length = Q.proofLines.length ∧
      (∀ (i : ℕ) (hi : i < seen'.length), (seen'[i], nthNat Q.proofLines i) ∈ Q.fCache) ∧
      (∀ i, i < Q.proofLines.length → lineOk Q i) := by
  induction steps generalizing seen P with
  | nil =>
      simp only [runProof, Option.some.injEq] at hrun
      subst hrun
      exact ⟨P, hP, PoolExt.refl P, hseen_len, hj_len, hseen_cache, hok_old⟩
  | cons s ss ih =>
      simp only [runProof] at hrun
      cases hs : stepOut isHyp seen s with
      | none => simp [hs] at hrun
      | some out =>
          simp only [hs] at hrun
          have hpl_lt_P : ∀ k < P.proofLines.length, nthNat P.proofLines k < P.forms.length :=
            fun k hk => (hP.hfc _ (hseen_cache k (by omega))).1
          -- Common tail: given `Q1` extending `P` with `(out, line) ∈ Q1.fCache` and `lineOk` at `P.proofLines.length`
          have finish : ∀ {Q1 : Pool} (line : ℕ) (just : List ℕ),
              PoolInv funList relList fId rId c_T Q1 →
              PoolExt P Q1 →
              (out, line) ∈ Q1.fCache →
              lineOk { Q1 with proofLines := P.proofLines ++ [line], proofJust := P.proofJust ++ [just] } P.proofLines.length →
              ∃ Q : Pool,
                PoolInv funList relList fId rId c_T Q ∧
                PoolExt P Q ∧
                Q.proofLines.length = seen'.length ∧
                Q.proofJust.length = Q.proofLines.length ∧
                (∀ (i : ℕ) (hi : i < seen'.length), (seen'[i], nthNat Q.proofLines i) ∈ Q.fCache) ∧
                (∀ i, i < Q.proofLines.length → lineOk Q i) := by
            intro Q1 line just hQ1 hext1 hcache1 hok_new
            let Q1' : Pool := { Q1 with proofLines := P.proofLines, proofJust := P.proofJust }
            have hQ1' : PoolInv funList relList fId rId c_T Q1' := {
              ht_chk := hQ1.ht_chk, hf_chk := hQ1.hf_chk, htc := hQ1.htc, hfc := hQ1.hfc
              ht_inj := hQ1.ht_inj, hf_inj := hQ1.hf_inj, ht_cl := hQ1.ht_cl
              hf_tcl := hQ1.hf_tcl, hf_fcl := hQ1.hf_fcl, hbind := hQ1.hbind, hhyp := hQ1.hhyp
            }
            have hext1' : PoolExt P Q1' :=
              ⟨hext1.terms, hext1.tCodes, hext1.tDepths, hext1.forms, hext1.fCodes, hext1.fDepths,
               hext1.tCache, hext1.fCache, hext1.vars, hext1.hyps⟩
            have hok1 : ∀ k < Q1'.proofLines.length, lineOk Q1' k := fun k hk =>
              lineOk_mono hP hext1' (fun _ _ => rfl) (fun _ _ => rfl)
                hpl_lt_P hk (by rw [hj_len]; exact hk) (hok_old k hk)
            have hpl_lt1 : ∀ k < Q1'.proofLines.length, nthNat Q1'.proofLines k < Q1'.forms.length :=
              fun k hk => lt_of_lt_of_le (hpl_lt_P k hk) hext1'.forms_len
            obtain ⟨hQ2, hext2, hlen2, hjlen2, hpl2, hok2⟩ :=
              push_line_inv hQ1' line just hj_len.symm hpl_lt1 hok1 hok_new
            let Q2 : Pool := { Q1' with proofLines := Q1'.proofLines ++ [line], proofJust := Q1'.proofJust ++ [just] }
            have hcache2 : ∀ (i : ℕ) (hi : i < (seen ++ [out]).length), ( (seen ++ [out])[i], nthNat Q2.proofLines i ) ∈ Q2.fCache := by
              intro i hi
              simp only [List.length_append, List.length_singleton] at hi
              by_cases hlt : i < seen.length
              · rw [List.getElem_append_left hlt]
                have hltp : i < P.proofLines.length := by omega
                have : nthNat Q2.proofLines i = nthNat P.proofLines i := hpl2 i hltp
                rw [this]
                exact hext1'.fCache _ (hseen_cache i hlt)
              · have hieq : i = seen.length := by omega
                subst hieq
                have hne : nthNat Q2.proofLines seen.length = line := by
                  simp [Q2, Q1', nthNat, hseen_len]
                rw [hne, List.getElem_append_right (le_refl _)]
                simpa using hcache1
            have hhyp2 : ∀ q, isHyp q = true → ∃ r ∈ Q2.hyps, decodeForm Q2.terms Q2.forms (nthNat r 0) = q ∧ nthNat r 0 < Q2.forms.length := by
              intro q hq
              obtain ⟨r, hr, hreq, hrlt⟩ := hhyp_mem q hq
              exact ⟨r, hext1'.hyps r hr, (hext1'.decodeForm_eq hP hrlt).trans hreq,
                lt_of_lt_of_le hrlt hext1'.forms_len⟩
            obtain ⟨Q, hQ, hext3, hqlen, hqjlen, hqc, hqok⟩ :=
              ih (seen ++ [out]) hrun hQ2 (by simp [Q2, Q1', hseen_len]) hjlen2 hcache2 hok2 hhyp2
            exact ⟨Q, hQ, (hext1'.trans hext2).trans hext3, hqlen, hqjlen, hqc, hqok⟩
          cases s with
          | hyp p =>
              simp only [stepOut] at hs
              split_ifs at hs with hb
              · cases hs
                obtain ⟨Q1, line, hQ1, hext1, _, hc1, hlt1, hdec1⟩ := emitForm out hP
                obtain ⟨r, hr, hreq, hrlt⟩ := hhyp_mem out hb
                refine finish line [0] hQ1 hext1 hc1 ?_
                unfold lineOk; dsimp only
                have hnl : nthNat (P.proofLines ++ [line]) P.proofLines.length = line := by simp [nthNat]
                have hnj : nthList (P.proofJust ++ [ [0] ]) P.proofLines.length = [0] := by
                  simp [nthList, hj_len]
                rw [hnl, hnj]
                refine ⟨hlt1, Or.inl ⟨rfl, rfl, r, hext1.hyps r hr, ?_, lt_of_lt_of_le hrlt hext1.forms_len⟩⟩
                rw [hext1.decodeForm_eq hP hrlt, hreq, hdec1]
          | propK p q =>
              cases hs
              obtain ⟨Q1, line, hQ1, hext1, _, hc1, hlt1, _⟩ := emitForm (.imp p (.imp q p)) hP
              obtain ⟨h1lt, h1len, h10, hcp, hcm1⟩ := hQ1.imp_node hc1
              obtain ⟨_, hm1len, hm10, hcq, hcp2⟩ := hQ1.imp_node hcm1
              have hpeq : nthNat (nthList Q1.forms (nthNat (nthList Q1.forms line) 2)) 2 = nthNat (nthList Q1.forms line) 1 :=
                hQ1.fCache_eq_of_snd hcp2 hcp
              refine finish line [1, nthNat (nthList Q1.forms line) 1, nthNat (nthList Q1.forms (nthNat (nthList Q1.forms line) 2)) 1]
                hQ1 hext1 hc1 ?_
              unfold lineOk; dsimp only
              have hnl : nthNat (P.proofLines ++ [line]) P.proofLines.length = line := by simp [nthNat]
              have hnj : nthList (P.proofJust ++ [ [1, nthNat (nthList Q1.forms line) 1, nthNat (nthList Q1.forms (nthNat (nthList Q1.forms line) 2)) 1] ]) P.proofLines.length =
                [1, nthNat (nthList Q1.forms line) 1, nthNat (nthList Q1.forms (nthNat (nthList Q1.forms line) 2)) 1] := by
                simp [nthList, hj_len]
              rw [hnl, hnj]
              exact ⟨h1lt, Or.inr (Or.inl ⟨rfl, rfl, h1len, h10, rfl, hm1len, hm10, rfl, hpeq⟩)⟩
          | propS p q r =>
              cases hs
              obtain ⟨Q1, line, hQ1, hext1, _, hc1, hlt1, _⟩ :=
                emitForm (.imp (.imp p (.imp q r)) (.imp (.imp p q) (.imp p r))) hP
              obtain ⟨h1lt, h1len, h10, hclhs, hcrhs⟩ := hQ1.imp_node hc1
              obtain ⟨_, hll, hl0, hcp, hcl2⟩ := hQ1.imp_node hclhs
              obtain ⟨_, hl2l, hl20, hcq, hcr⟩ := hQ1.imp_node hcl2
              obtain ⟨_, hrl, hr0, hcr1, hcr2⟩ := hQ1.imp_node hcrhs
              obtain ⟨_, hr1l, hr10, hcp1, hcq1⟩ := hQ1.imp_node hcr1
              obtain ⟨_, hr2l, hr20, hcp2, hcr2'⟩ := hQ1.imp_node hcr2
              let ip := nthNat (nthList Q1.forms (nthNat (nthList Q1.forms line) 1)) 1
              let iq := nthNat (nthList Q1.forms (nthNat (nthList Q1.forms (nthNat (nthList Q1.forms line) 1)) 2)) 1
              let ir := nthNat (nthList Q1.forms (nthNat (nthList Q1.forms (nthNat (nthList Q1.forms line) 1)) 2)) 2
              refine finish line [2, ip, iq, ir] hQ1 hext1 hc1 ?_
              unfold lineOk; dsimp only
              have hnl : nthNat (P.proofLines ++ [line]) P.proofLines.length = line := by simp [nthNat]
              have hnj : nthList (P.proofJust ++ [ [2, ip, iq, ir] ]) P.proofLines.length = [2, ip, iq, ir] := by
                simp [nthList, hj_len]
              rw [hnl, hnj]
              simp only [nthNat_cons_zero, nthNat_cons_succ]
              exact ⟨h1lt, Or.inr (Or.inr (Or.inl ⟨trivial, rfl, h1len, h10, hll, hl0, rfl, hl2l, hl20, rfl, rfl,
                hrl, hr0, hr1l, hr10, hQ1.fCache_eq_of_snd hcp1 hcp, hQ1.fCache_eq_of_snd hcq1 hcq,
                hr2l, hr20, hQ1.fCache_eq_of_snd hcp2 hcp, hQ1.fCache_eq_of_snd hcr2' hcr⟩))⟩
          | dne p =>
              cases hs
              obtain ⟨Q1, line, hQ1, hext1, _, hc1, hlt1, _⟩ := emitForm (.imp p.not.not p) hP
              obtain ⟨h1lt, h1len, h10, hcnnp, hcp⟩ := hQ1.imp_node hc1
              obtain ⟨_, hnnpl, hnnp0, hcnp, hcbot1⟩ := hQ1.imp_node hcnnp
              obtain ⟨_, hnpl, hnp0, hcp1, hcbot2⟩ := hQ1.imp_node hcnp
              obtain ⟨_, hb1l, hb10⟩ := hQ1.falsum_node hcbot1
              obtain ⟨_, hb2l, hb20⟩ := hQ1.falsum_node hcbot2
              let ip := nthNat (nthList Q1.forms line) 2
              refine finish line [3, ip] hQ1 hext1 hc1 ?_
              unfold lineOk; dsimp only
              have hnl : nthNat (P.proofLines ++ [line]) P.proofLines.length = line := by simp [nthNat]
              have hnj : nthList (P.proofJust ++ [ [3, ip] ]) P.proofLines.length = [3, ip] := by
                simp [nthList, hj_len]
              rw [hnl, hnj]
              exact ⟨h1lt, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h1len, h10, rfl, hnnpl, hnnp0,
                hnpl, hnp0, hQ1.fCache_eq_of_snd hcp1 hcp, hb1l, hb10, hb2l, hb20⟩)))⟩
          | allElim x p t =>
              simp only [stepOut] at hs
              split_ifs at hs with hb
              · cases hs
                obtain ⟨Q0, it, hQ0, hext0, htcan, _, htlt, htdec⟩ := emitTerm t hP
                obtain ⟨Q1, line, hQ1, hext1, _, hc1, hlt1, _⟩ :=
                  emitForm (.imp (.all x p) (p.subst x t)) hQ0
                obtain ⟨h1lt, h1len, h10, hcall, hcsub⟩ := hQ1.imp_node hc1
                obtain ⟨_, hll, hl0, hl1, hcp⟩ := hQ1.all_node hcall
                let ip := nthNat (nthList Q1.forms (nthNat (nthList Q1.forms line) 1)) 2
                let Q2 : Pool := { Q1 with vars := x :: Q1.vars }
                obtain ⟨hQ2, hext2⟩ := hQ1.addVar x
                refine finish line [4, x, ip, it] hQ2 ((hext0.trans hext1).trans hext2) hc1 ?_
                unfold lineOk; dsimp only
                have hnl : nthNat (P.proofLines ++ [line]) P.proofLines.length = line := by simp [nthNat]
                have hnj : nthList (P.proofJust ++ [ [4, x, ip, it] ]) P.proofLines.length = [4, x, ip, it] := by
                  simp [nthList, hj_len]
                rw [hnl, hnj]
                simp only [nthNat_cons_zero, nthNat_cons_succ]
                have hpc : ip ∈ Q2.fCanon := List.mem_map.mpr ⟨_, hcp, rfl⟩
                have hn2c : nthNat (nthList Q2.forms line) 2 ∈ Q2.fCanon := List.mem_map.mpr ⟨_, hcsub, rfl⟩
                have htc : it ∈ Q2.tCanon := hext1.tCanon_mono htcan
                have hdp := (hQ1.hfc _ hcp).2
                have hds := (hQ1.hfc _ hcsub).2
                have hdt := (hext1.decodeTerm_eq hQ0 htlt).trans htdec
                refine ⟨h1lt, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨trivial, rfl, h1len, h10, hll, hl0, hl1, rfl,
                  hpc, List.mem_cons_self, htc, hn2c, ?_, ?_⟩))))⟩
                · rw [hdp, hdt]; exact hb
                · rw [hdp, hdt, hds]
          | allDist x p q =>
              cases hs
              obtain ⟨Q1, line, hQ1, hext1, _, hc1, hlt1, _⟩ :=
                emitForm (.imp (.all x (.imp p q)) (.imp (.all x p) (.all x q))) hP
              obtain ⟨h1lt, h1len, h10, hclhs, hcrhs⟩ := hQ1.imp_node hc1
              obtain ⟨_, hll, hl0, hl1, hciPQ⟩ := hQ1.all_node hclhs
              obtain ⟨_, hiPQl, hiPQ0, hcp, hcq⟩ := hQ1.imp_node hciPQ
              obtain ⟨_, hrl, hr0, hcaP, hcaQ⟩ := hQ1.imp_node hcrhs
              obtain ⟨_, haPl, haP0, haP1, hcp1⟩ := hQ1.all_node hcaP
              obtain ⟨_, haQl, haQ0, haQ1, hcq1⟩ := hQ1.all_node hcaQ
              let ip := nthNat (nthList Q1.forms (nthNat (nthList Q1.forms (nthNat (nthList Q1.forms line) 1)) 2)) 1
              let iq := nthNat (nthList Q1.forms (nthNat (nthList Q1.forms (nthNat (nthList Q1.forms line) 1)) 2)) 2
              refine finish line [5, x, ip, iq] hQ1 hext1 hc1 ?_
              unfold lineOk; dsimp only
              have hnl : nthNat (P.proofLines ++ [line]) P.proofLines.length = line := by simp [nthNat]
              have hnj : nthList (P.proofJust ++ [ [5, x, ip, iq] ]) P.proofLines.length = [5, x, ip, iq] := by
                simp [nthList, hj_len]
              rw [hnl, hnj]
              exact ⟨h1lt, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h1len, h10, hll, hl0, hl1,
                hiPQl, hiPQ0, rfl, rfl, hrl, hr0, haPl, haP0, haP1, hQ1.fCache_eq_of_snd hcp1 hcp,
                haQl, haQ0, haQ1, hQ1.fCache_eq_of_snd hcq1 hcq⟩)))))⟩
          | allVac x p =>
              simp only [stepOut] at hs
              split_ifs at hs with hb
              · cases hs
                obtain ⟨Q1, line, hQ1, hext1, _, hc1, hlt1, _⟩ := emitForm (.imp p (.all x p)) hP
                obtain ⟨h1lt, h1len, h10, hcp, hcrhs⟩ := hQ1.imp_node hc1
                obtain ⟨_, hrl, hr0, hr1, hcp1⟩ := hQ1.all_node hcrhs
                let ip := nthNat (nthList Q1.forms line) 1
                let Q2 : Pool := { Q1 with vars := x :: Q1.vars }
                obtain ⟨hQ2, hext2⟩ := hQ1.addVar x
                refine finish line [6, x, ip] hQ2 (hext1.trans hext2) hc1 ?_
                unfold lineOk; dsimp only
                have hnl : nthNat (P.proofLines ++ [line]) P.proofLines.length = line := by simp [nthNat]
                have hnj : nthList (P.proofJust ++ [ [6, x, ip] ]) P.proofLines.length = [6, x, ip] := by
                  simp [nthList, hj_len]
                rw [hnl, hnj]
                simp only [nthNat_cons_zero, nthNat_cons_succ]
                have hif : p.isFree x = false := by simpa using hb
                refine ⟨h1lt, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨trivial, rfl, h1len, h10, rfl,
                  hrl, hr0, hr1, hQ1.fCache_eq_of_snd hcp1 hcp, List.mem_cons_self, by rw [(hQ1.hfc _ hcp).2]; exact hif⟩))))))⟩
          | eqRefl t =>
              cases hs
              obtain ⟨Q1, line, hQ1, hext1, _, hc1, hlt1, _⟩ := emitForm (.equal t t) hP
              obtain ⟨h1lt, h1len, h10, hct1, hct2⟩ := hQ1.equal_node hc1
              let it := nthNat (nthList Q1.forms line) 1
              have hteq : nthNat (nthList Q1.forms line) 2 = it := (hQ1.ht_inj _ hct2 _ hct1).mpr rfl
              refine finish line [7, it] hQ1 hext1 hc1 ?_
              unfold lineOk; dsimp only
              have hnl : nthNat (P.proofLines ++ [line]) P.proofLines.length = line := by simp [nthNat]
              have hnj : nthList (P.proofJust ++ [ [7, it] ]) P.proofLines.length = [7, it] := by
                simp [nthList, hj_len]
              rw [hnl, hnj]
              exact ⟨h1lt, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h1len, h10, rfl, hteq⟩)))))))⟩
          | eqSubst x p t₁ t₂ =>
              simp only [stepOut] at hs
              split_ifs at hs with hb
              · cases hs
                simp only [Bool.and_eq_true] at hb
                obtain ⟨Q0, ip, hQ0, hext0, hpcan, _, hplt, hpdec⟩ := emitForm p hP
                obtain ⟨Q1, line, hQ1, hext1, _, hc1, hlt1, _⟩ :=
                  emitForm (.imp (.equal t₁ t₂) (.imp (p.subst x t₁) (p.subst x t₂))) hQ0
                obtain ⟨h1lt, h1len, h10, hceq, hcrhs⟩ := hQ1.imp_node hc1
                obtain ⟨_, heql, heq0, hct1, hct2⟩ := hQ1.equal_node hceq
                obtain ⟨_, hrl, hr0, hcs1, hcs2⟩ := hQ1.imp_node hcrhs
                let it1 := nthNat (nthList Q1.forms (nthNat (nthList Q1.forms line) 1)) 1
                let it2 := nthNat (nthList Q1.forms (nthNat (nthList Q1.forms line) 1)) 2
                let Q2 : Pool := { Q1 with vars := x :: Q1.vars }
                obtain ⟨hQ2, hext2⟩ := hQ1.addVar x
                refine finish line [8, x, ip, it1, it2] hQ2 ((hext0.trans hext1).trans hext2) hc1 ?_
                unfold lineOk; dsimp only
                have hnl : nthNat (P.proofLines ++ [line]) P.proofLines.length = line := by simp [nthNat]
                have hnj : nthList (P.proofJust ++ [ [8, x, ip, it1, it2] ]) P.proofLines.length = [8, x, ip, it1, it2] := by
                  simp [nthList, hj_len]
                rw [hnl, hnj]
                simp only [nthNat_cons_zero, nthNat_cons_succ]
                have hdp := (hext1.decodeForm_eq hQ0 hplt).trans hpdec
                have hdt1 := (hQ1.htc _ hct1).2
                have hdt2 := (hQ1.htc _ hct2).2
                have hds1 := (hQ1.hfc _ hcs1).2
                have hds2 := (hQ1.hfc _ hcs2).2
                refine ⟨h1lt, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨trivial, rfl,
                  h1len, h10, heql, heq0, rfl, rfl, hrl, hr0,
                  hext1.fCanon_mono hpcan, List.mem_cons_self,
                  List.mem_map.mpr ⟨_, hct1, rfl⟩, List.mem_map.mpr ⟨_, hct2, rfl⟩,
                  List.mem_map.mpr ⟨_, hcs1, rfl⟩, List.mem_map.mpr ⟨_, hcs2, rfl⟩,
                  by rw [hdp, hdt1]; exact hb.1, by rw [hdp, hdt2]; exact hb.2,
                  by rw [hdp, hdt1, hds1], by rw [hdp, hdt2, hds2]⟩))))))))⟩
          | mp i j =>
              simp only [stepOut] at hs
              cases hsi : seen[i]? with
              | none => simp [hsi] at hs
              | some si =>
                  cases si <;> simp [hsi] at hs
                  rename_i p q
                  cases hsj : seen[j]? with
                  | none => simp [hsj] at hs
                  | some sj =>
                      simp [hsj] at hs
                      obtain ⟨heq_pq, rfl⟩ := hs
                      have hi_lt : i < seen.length := (List.getElem?_eq_some_iff.mp hsi).1
                      have hj_lt : j < seen.length := (List.getElem?_eq_some_iff.mp hsj).1
                      have hsi_eq : seen[i] = .imp p q := (List.getElem?_eq_some_iff.mp hsi).2
                      have hsj_eq : seen[j] = p :=
                        (List.getElem?_eq_some_iff.mp hsj).2.trans heq_pq.symm
                      have hci := hseen_cache i hi_lt; rw [hsi_eq] at hci
                      have hcj := hseen_cache j hj_lt; rw [hsj_eq] at hcj
                      obtain ⟨_, himpl, himp0, hcp, hcq⟩ := hP.imp_node hci
                      let line := nthNat (nthList P.forms (nthNat P.proofLines i)) 2
                      have hlt_line : line < P.forms.length := (hP.hfc _ hcq).1
                      refine finish line [9, i, j] hP (PoolExt.refl P) hcq ?_
                      unfold lineOk; dsimp only
                      have hnl : nthNat (P.proofLines ++ [line]) P.proofLines.length = line := by simp [nthNat]
                      have hnj : nthList (P.proofJust ++ [ [9, i, j] ]) P.proofLines.length = [9, i, j] := by
                        simp [nthList, hj_len]
                      rw [hnl, hnj]
                      simp only [nthNat_cons_zero, nthNat_cons_succ]
                      rw [nthNat_append_left (by omega : i < P.proofLines.length),
                          nthNat_append_left (by omega : j < P.proofLines.length)]
                      exact ⟨hlt_line, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨trivial, rfl,
                        by omega, by omega, himpl, himp0, hP.fCache_eq_of_snd hcp hcj, rfl⟩)))))))))⟩
          | gen x i =>
              simp only [stepOut] at hs
              cases hsi : seen[i]? with
              | none => simp [hsi] at hs
              | some p =>
                  simp [hsi] at hs
                  subst hs
                  have hi_lt : i < seen.length := (List.getElem?_eq_some_iff.mp hsi).1
                  have hsi_eq : seen[i] = p := (List.getElem?_eq_some_iff.mp hsi).2
                  obtain ⟨Q1, line, hQ1, hext1, _, hc1, hlt1, _⟩ := emitForm (.all x p) hP
                  obtain ⟨h1lt, h1len, h10, h11, hcp1⟩ := hQ1.all_node hc1
                  have hci := hext1.fCache _ (hseen_cache i hi_lt); rw [hsi_eq] at hci
                  refine finish line [10, x, i] hQ1 hext1 hc1 ?_
                  unfold lineOk; dsimp only
                  have hnl : nthNat (P.proofLines ++ [line]) P.proofLines.length = line := by simp [nthNat]
                  have hnj : nthList (P.proofJust ++ [ [10, x, i] ]) P.proofLines.length = [10, x, i] := by
                    simp [nthList, hj_len]
                  rw [hnl, hnj]
                  simp only [nthNat_cons_zero, nthNat_cons_succ]
                  rw [nthNat_append_left (by omega : i < P.proofLines.length)]
                  exact ⟨h1lt, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨trivial, rfl,
                    by omega, h1len, h10, h11, hQ1.fCache_eq_of_snd hcp1 hci⟩)))))))))⟩

-- ---------------------------------------------------------------------------
-- 9. Completeness of checkAllW
-- ---------------------------------------------------------------------------

theorem checkAllW_complete {L : FirstOrder.Language.{0, 0}}
    {T : L.Theory}
    {funList : List (Σ k, L.Functions k)} {relList : List (Σ k, L.Relations k)}
    {fId : (k : ℕ) → L.Functions k → ℕ} {rId : (k : ℕ) → L.Relations k → ℕ}
    {c_T : Nat.Partrec.Code}
    (hfun_all : ∀ s, s ∈ funList) (hrel_all : ∀ s, s ∈ relList)
    (hc_T : ∀ code : List ℕ,
      (∃ k, (Nat.Partrec.Code.evaln k c_T (Encodable.encode code)).isSome) ↔
        ∃ φ ∈ T, sentenceCode fId rId φ = code)
    (φ : L.Sentence)
    (hprov : Prov (bfToFForm funList relList '' T) (bfToFForm funList relList φ)) :
    ∃ w : Witness,
      checkAllW c_T (mkSymTbl funList fId (symIdx funList))
        (mkSymTbl relList rId (symIdx relList))
        (sentenceCode fId rId φ) w = true := by
  classical
  obtain ⟨Δ, steps, hΔsub, hchk⟩ := exists_proofSteps_of_prov hprov
  let isHyp : FForm → Bool := fun q => decide (q ∈ Δ)
  have hcheck : checkProof isHyp steps (bfToFForm funList relList φ) = true :=
    hchk isHyp (fun q hq => decide_eq_true hq)
  unfold checkProof at hcheck
  cases hrun : runProof isHyp [] steps with
  | none => simp [hrun] at hcheck
  | some seen =>
      simp only [hrun, List.contains_iff_mem] at hcheck
      have emitHyps : ∀ (hs : List FForm), (∀ q ∈ hs, ∃ ψ ∈ T, bfToFForm funList relList ψ = q) →
          ∀ {P : Pool}, PoolInv funList relList fId rId c_T P →
            ∃ Q : Pool, PoolInv funList relList fId rId c_T Q ∧ PoolExt P Q ∧
              ∀ q ∈ hs, ∃ r ∈ Q.hyps, decodeForm Q.terms Q.forms (nthNat r 0) = q ∧ nthNat r 0 < Q.forms.length := by
        intro hs
        induction hs with
        | nil => intro _ P hP; exact ⟨P, hP, PoolExt.refl P, by simp⟩
        | cons q qs ih =>
            intro hqs P hP
            obtain ⟨ψ, hψT, hψeq⟩ := hqs q (by simp)
            obtain ⟨Q1, idx, hQ1, hext1, hlt, hd, hc, hdec⟩ := emitScopedForm hfun_all hrel_all ψ hP
            obtain ⟨k, hk⟩ := (hc_T (sentenceCode fId rId ψ)).mpr ⟨ψ, hψT, rfl⟩
            let row := [idx, k]
            let Q2 : Pool := { Q1 with hyps := row :: Q1.hyps }
            have hQ2_hyp : checkHyps c_T Q2.fCodes Q2.hyps Q2.fDepths = true := by
              unfold checkHyps
              rw [List.all_eq_true]
              intro r hr
              rcases List.mem_cons.mp hr with rfl | hr'
              · have ⟨_, fl2⟩ := hQ1.hf_len
                simp only [Q2, row, nthNat_cons_zero, nthNat_cons_succ, List.length_cons, List.length_nil,
                  Nat.reduceAdd, decide_true, Bool.true_and, Bool.and_eq_true]
                exact ⟨⟨decide_eq_true (by omega), decide_eq_true (by simpa using hd)⟩, by rw [hc]; exact hk⟩
              · exact list_all_of_eq_true hQ1.hhyp r hr'
            have hQ2 : PoolInv funList relList fId rId c_T Q2 := {
              ht_chk := hQ1.ht_chk, hf_chk := hQ1.hf_chk, htc := hQ1.htc, hfc := hQ1.hfc
              ht_inj := hQ1.ht_inj, hf_inj := hQ1.hf_inj, ht_cl := hQ1.ht_cl
              hf_tcl := hQ1.hf_tcl, hf_fcl := hQ1.hf_fcl, hbind := hQ1.hbind, hhyp := hQ2_hyp
            }
            have hext2 : PoolExt Q1 Q2 :=
              ⟨⟨[], by simp [Q2]⟩, ⟨[], by simp [Q2]⟩, ⟨[], by simp [Q2]⟩,
               ⟨[], by simp [Q2]⟩, ⟨[], by simp [Q2]⟩, ⟨[], by simp [Q2]⟩,
               fun _ h => h, fun _ h => h, fun _ h => h, fun r hr => List.mem_cons_of_mem _ hr⟩
            obtain ⟨Q3, hQ3, hext3, hqs3⟩ := ih (fun r hr => hqs r (by simp [hr])) hQ2
            refine ⟨Q3, hQ3, (hext1.trans hext2).trans hext3, ?_⟩
            intro r hr
            rcases List.mem_cons.mp hr with rfl | hr'
            · exact ⟨row, hext3.hyps row (List.mem_cons_self),
                (hext3.decodeForm_eq hQ2 hlt).trans (hdec.trans hψeq),
                lt_of_lt_of_le hlt hext3.forms_len⟩
            · exact hqs3 r hr'
      have hΔlist : ∀ q ∈ Δ.toList, ∃ ψ ∈ T, bfToFForm funList relList ψ = q := fun q hq =>
        hΔsub (Finset.mem_toList.mp hq)
      obtain ⟨P1, hP1, _, hhyps1⟩ := emitHyps Δ.toList hΔlist (PoolInv.empty funList relList fId rId c_T)
      obtain ⟨P2, goalIdx, hP2, hext12, hgoal_lt, hgoal_d, hgoal_c, hgoal_dec⟩ :=
        emitScopedForm hfun_all hrel_all φ hP1
      have hhyp2 : ∀ q, isHyp q = true → ∃ r ∈ P2.hyps, decodeForm P2.terms P2.forms (nthNat r 0) = q ∧ nthNat r 0 < P2.forms.length := by
        intro q hq
        obtain ⟨r, hr, hreq, hrlt⟩ := hhyps1 q (Finset.mem_toList.mpr (of_decide_eq_true hq))
        exact ⟨r, hext12.hyps r hr, (hext12.decodeForm_eq hP1 hrlt).trans hreq,
          lt_of_lt_of_le hrlt hext12.forms_len⟩
      let P2' : Pool := { P2 with proofLines := [], proofJust := [] }
      have hP2' : PoolInv funList relList fId rId c_T P2' := {
        ht_chk := hP2.ht_chk, hf_chk := hP2.hf_chk, htc := hP2.htc, hfc := hP2.hfc
        ht_inj := hP2.ht_inj, hf_inj := hP2.hf_inj, ht_cl := hP2.ht_cl
        hf_tcl := hP2.hf_tcl, hf_fcl := hP2.hf_fcl, hbind := hP2.hbind, hhyp := hP2.hhyp
      }
      obtain ⟨Q, hQ, hext23, hq_len, hqj_len, hq_cache, hq_ok⟩ :=
        emitSteps steps [] seen hrun hP2' rfl rfl (by intro i hi; simp at hi) (by intro i hi; simp [P2'] at hi) hhyp2
      have ⟨fl1, fl2⟩ := hP2.hf_len
      have hgoal_lt' : goalIdx < Q.forms.length := lt_of_lt_of_le hgoal_lt hext23.forms_len
      have hgoal_d' : nthNat Q.fDepths goalIdx = 1 :=
        (hext23.nthNat_fDepths (show goalIdx < P2'.fDepths.length from by dsimp [P2']; omega)).trans hgoal_d
      have hgoal_c' : nthList Q.fCodes goalIdx = sentenceCode fId rId φ :=
        (hext23.nthList_fCodes (show goalIdx < P2'.fCodes.length from by dsimp [P2']; omega)).trans hgoal_c
      have hgoal_dec' : decodeForm Q.terms Q.forms goalIdx = bfToFForm funList relList φ :=
        (hext23.decodeForm_eq hP2' hgoal_lt).trans hgoal_dec
      let hasVarR := mkHasVarR Q.terms Q.vars
      let tSubstR := mkTSubstR Q.terms Q.tCanon Q.vars
      let isFreeR := mkIsFreeR Q.terms Q.forms Q.vars
      let freeForR := mkFreeForR Q.terms Q.forms Q.vars
      let fSubstR := mkFSubstR Q.terms Q.forms Q.tCanon Q.fCanon Q.vars
      let tEqR := mkTEqR Q.terms
      let fEqR := mkFEqR Q.terms Q.forms
      let w : Witness :=
        ((Q.terms, Q.tCodes, Q.tDepths),
         (Q.forms, Q.fCodes, Q.fDepths),
         hasVarR, tSubstR, isFreeR, freeForR, fSubstR, (tEqR, fEqR),
         Q.hyps, Q.proofJust, Q.proofLines, goalIdx)
      refine ⟨w, ?_⟩
      unfold checkAllW checkAll
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hQ.ht_chk, hQ.hf_chk⟩,
        checkHasVarR_mkHasVarR hQ.ht_chk Q.vars⟩,
        checkTSubstR_mkTSubstR hQ.ht_chk Q.tCanon Q.vars
          (fun t ht => hQ.tCanon_lt ht)
          (fun t ht a ha => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht; exact hQ.ht_cl e he a ha)
          (fun t₁ ht₁ t₂ ht₂ heq => by
            obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp ht₁
            obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp ht₂
            rw [(hQ.htc e₁ he₁).2, (hQ.htc e₂ he₂).2] at heq
            exact (hQ.ht_inj e₁ he₁ e₂ he₂).mpr heq)⟩,
        checkIsFreeR_mkIsFreeR (funTbl := mkSymTbl funList fId (symIdx funList)) hQ.hf_chk Q.vars⟩,
        checkFreeForR_mkFreeForR (funTbl := mkSymTbl funList fId (symIdx funList)) hQ.hf_chk Q.vars hQ.hbind⟩,
        checkFSubstR_mkFSubstR (funTbl := mkSymTbl funList fId (symIdx funList)) hQ.hf_chk Q.tCanon Q.fCanon Q.vars
          (fun p hp => hQ.fCanon_lt hp)
          (fun p hp => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp; exact hQ.hf_tcl e he)
          (fun p hp => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp; exact hQ.hf_fcl e he)
          (fun p₁ hp₁ p₂ hp₂ heq => by
            obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp hp₁
            obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp hp₂
            rw [(hQ.hfc e₁ he₁).2, (hQ.hfc e₂ he₂).2] at heq
            exact (hQ.hf_inj e₁ he₁ e₂ he₂).mpr heq)⟩,
        checkTEqR_mkTEqR hQ.ht_chk⟩,
        checkFEqR_mkFEqR (funTbl := mkSymTbl funList fId (symIdx funList)) hQ.hf_chk⟩,
        hQ.hhyp⟩,
        checkProofLines_of_lineOk Q hQ hqj_len.symm hq_ok⟩,
        hgoal_lt'⟩, hgoal_d'⟩, hgoal_c'⟩, ?_⟩
      obtain ⟨i, hi, hei⟩ := List.getElem_of_mem hcheck
      have hci := hq_cache i hi
      rw [hei] at hci
      obtain ⟨hl_lt, hl_dec⟩ := hQ.hfc _ hci
      have hil : i < Q.proofLines.length := by omega
      rw [List.any_eq_true]
      refine ⟨Q.proofLines[i], List.getElem_mem hil, ?_⟩
      rw [Bool.or_eq_true]; right
      have hnt : nthNat Q.proofLines i = Q.proofLines[i] := by simp [nthNat, List.getElem?_eq_getElem hil]
      rw [← hnt]
      exact memRow_iff.mpr (mem_mkFEqR_iff.mpr ⟨hgoal_lt', hl_lt, hgoal_dec'.trans hl_dec.symm⟩)

end H1Bridge

-- ---------------------------------------------------------------------------
-- 10. Top-level theorem OMA.solution : OMA.R_mo_483443_R2.H1
-- ---------------------------------------------------------------------------

theorem OMA.solution : OMA.R_mo_483443_R2.H1 := by
  intro L M hfun_fin hrel_fin T fId rId hf_inj hr_inj hMT hTcomp hRE
  classical
  letI : L.Structure ℕ := M
  haveI : Fintype (Σ k, L.Functions k) := Fintype.ofFinite _
  haveI : Fintype (Σ k, L.Relations k) := Fintype.ofFinite _
  let funList : List (Σ k, L.Functions k) := (Finset.univ : Finset (Σ k, L.Functions k)).toList
  let relList : List (Σ k, L.Relations k) := (Finset.univ : Finset (Σ k, L.Relations k)).toList
  have hfun_all : ∀ s, s ∈ funList := fun s => Finset.mem_toList.mpr (Finset.mem_univ s)
  have hrel_all : ∀ s, s ∈ relList := fun s => Finset.mem_toList.mpr (Finset.mem_univ s)
  let funTbl := H1Bridge.mkSymTbl funList fId (H1Proof.symIdx funList)
  let relTbl := H1Bridge.mkSymTbl relList rId (H1Proof.symIdx relList)
  -- Extract a partial recursive code `c_T` enumerating `T`'s sentence codes
  have hre_nat : Nat.Partrec (fun n : ℕ =>
      (match Encodable.decode (α := List ℕ) n with
       | none => Part.none
       | some code => Part.assert (∃ φ ∈ T, OMA.S_mo_483443.sentenceCode fId rId φ = code) (fun _ => Part.some 0))) := by
    have h1 : Nat.Partrec (fun n : ℕ =>
        (Encodable.decode (α := List ℕ) n : Part (List ℕ)).bind fun code =>
          Part.map Encodable.encode (Part.assert (∃ φ ∈ T, OMA.S_mo_483443.sentenceCode fId rId φ = code) (fun _ => Part.some ()))) :=
      hRE
    exact h1.of_eq fun n => by
      cases Encodable.decode (α := List ℕ) n with
      | none => simp
      | some code =>
          apply Part.ext; intro x
          simp [Part.mem_map_iff, Part.mem_assert_iff, Part.mem_some_iff]
          intro _ _ _
          exact ⟨fun ⟨(), hx⟩ => by simpa using hx.symm, fun hx => ⟨(), by simpa using hx.symm⟩⟩
  obtain ⟨c_T, hc_T_eval⟩ := Nat.Partrec.Code.exists_code.mp hre_nat
  have hc_T : ∀ code : List ℕ,
      (∃ k, (Nat.Partrec.Code.evaln k c_T (Encodable.encode code)).isSome) ↔
        ∃ φ ∈ T, OMA.S_mo_483443.sentenceCode fId rId φ = code := by
    intro code
    constructor
    · rintro ⟨k, hk⟩
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hk
      have hev := Nat.Partrec.Code.evaln_sound hv
      rw [hc_T_eval] at hev
      simp only [Encodable.encodek, Part.mem_assert_iff, Part.mem_some_iff] at hev
      exact hev.1
    · intro h
      have hev : (0 : ℕ) ∈ c_T.eval (Encodable.encode code) := by
        rw [hc_T_eval]
        simp only [Encodable.encodek, Part.mem_assert_iff, Part.mem_some_iff]
        exact ⟨h, trivial⟩
      obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hev
      exact ⟨k, by rw [hk]; rfl⟩
  have hinj_sc := H1Bridge.sentenceCode_injective hf_inj hr_inj
  let P : List ℕ → Prop := fun code =>
    ∃ φ ∈ @FirstOrder.Language.completeTheory L ℕ M, OMA.S_mo_483443.sentenceCode fId rId φ = code
  let negCode : List ℕ → List ℕ := fun code => [3] ++ code ++ [0]
  have hneg_prim : Primrec negCode :=
    Primrec.list_append.comp (Primrec.list_cons.comp (Primrec.const 3) Primrec.id) (Primrec.const [0])
  have hsat_of_ent : ∀ θ : L.Sentence, T ⊨ᵇ θ → ℕ ⊨ θ := fun θ hθ => by
    rw [FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize]
    exact hθ (@FirstOrder.Language.Theory.ModelType.of L T ℕ M hMT inferInstance) default default
  have hP_iff_witness : ∀ code : List ℕ,
      P code ↔ ∃ w : H1Comp.Witness, H1Comp.checkAllW c_T funTbl relTbl code w = true := by
    intro code
    constructor
    · rintro ⟨φ, hφM, rfl⟩
      rcases hTcomp.2 φ with hφT | hnφT
      · have hprov := (H1Proof.entails_iff_prov funList relList hfun_all hrel_all T φ).mp hφT
        exact H1Bridge.checkAllW_complete hfun_all hrel_all hc_T φ hprov
      · exact False.elim ((hsat_of_ent φ.not hnφT) (FirstOrder.Language.mem_completeTheory.mp hφM))
    · rintro ⟨w, hw⟩
      obtain ⟨φ, rfl, hprov⟩ := H1Bridge.checkAllW_sound hc_T hinj_sc code w hw
      have hent := (H1Proof.entails_iff_prov funList relList hfun_all hrel_all T φ).mpr hprov
      exact ⟨φ, FirstOrder.Language.mem_completeTheory.mpr (hsat_of_ent φ hent), rfl⟩
  have hPc_iff_witness : ∀ code : List ℕ,
      Pᶜ code ↔ H1Valid.isValidSentCode funTbl relTbl code = false ∨
        ∃ w : H1Comp.Witness, H1Comp.checkAllW c_T funTbl relTbl (negCode code) w = true := by
    intro code
    constructor
    · intro hnP
      by_cases hval : H1Valid.isValidSentCode funTbl relTbl code = true
      · right
        obtain ⟨φ, hφcode⟩ := H1Bridge.isValidSentCode_sound funTbl relTbl fId rId
          (fun k id h => H1Bridge.hasArityId_mkSymTbl_sound funList fId _ k id h)
          (fun k id h => H1Bridge.hasArityId_mkSymTbl_sound relList rId _ k id h)
          code hval
        rcases hTcomp.2 φ with hφT | hnφT
        · exact False.elim (hnP ⟨φ, FirstOrder.Language.mem_completeTheory.mpr (hsat_of_ent φ hφT), hφcode⟩)
        · have hprov := (H1Proof.entails_iff_prov funList relList hfun_all hrel_all T φ.not).mp hnφT
          obtain ⟨w, hw⟩ := H1Bridge.checkAllW_complete hfun_all hrel_all hc_T φ.not hprov
          exact ⟨w, by simpa [negCode, hφcode, FirstOrder.Language.BoundedFormula.not,
            OMA.S_mo_483443.sentenceCode] using hw⟩
      · left; exact Bool.eq_false_iff.mpr hval
    · rintro (hinv | ⟨w, hw⟩) hP
      · obtain ⟨φ, _, rfl⟩ := hP
        have hval := H1Bridge.isValidSentCode_complete funTbl relTbl fId rId
          (fun k f => H1Bridge.hasArityId_mkSymTbl_complete funList fId _ hfun_all k f)
          (fun k r => H1Bridge.hasArityId_mkSymTbl_complete relList rId _ hrel_all k r) φ
        rw [hinv] at hval; cases hval
      · obtain ⟨φ, hφM, hφcode⟩ := hP
        obtain ⟨ψ, hψcode, hprov⟩ := H1Bridge.checkAllW_sound hc_T hinj_sc (negCode code) w hw
        have hent := (H1Proof.entails_iff_prov funList relList hfun_all hrel_all T ψ).mpr hprov
        have hψM : ℕ ⊨ ψ := hsat_of_ent ψ hent
        have heq : ψ = φ.not := hinj_sc ψ φ.not (by
          simpa [negCode, hφcode, FirstOrder.Language.BoundedFormula.not,
            OMA.S_mo_483443.sentenceCode] using hψcode)
        subst heq
        exact hψM (FirstOrder.Language.mem_completeTheory.mp hφM)
  have hprim_check : ∀ (f : List ℕ → List ℕ), Primrec f →
      Primrec (fun (p : List ℕ × ℕ) =>
        match Encodable.decode (α := H1Comp.Witness) p.2 with
        | some w => H1Comp.checkAllW c_T funTbl relTbl (f p.1) w
        | none => false) := fun f hf => by
    have h := Primrec.option_casesOn (Primrec.decode (α := H1Comp.Witness) |>.comp Primrec.snd) (Primrec.const false)
      (Primrec.to₂ ((H1Comp.primrec_checkAllW c_T funTbl relTbl).comp
        (hf.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))
    exact h.of_eq fun p => by cases Encodable.decode (α := H1Comp.Witness) p.2 <;> rfl
  have hre_of_prim : ∀ (g : List ℕ × ℕ → Bool), Primrec g →
      REPred (fun code : List ℕ => ∃ n : ℕ, g (code, n) = true) := fun g hg => by
    have hre_ex : REPred (fun code : List ℕ => (Nat.rfind (fun n => Part.some (g (code, n)))).Dom) :=
      Partrec.dom_re (Partrec.rfind (hg.to_comp.partrec))
    refine hre_ex.of_eq fun code => ?_
    constructor
    · intro hdom
      obtain ⟨n, hn⟩ := Part.dom_iff_mem.mp hdom
      exact ⟨n, by simpa using (Nat.mem_rfind.mp hn).1⟩
    · rintro ⟨n, hn⟩
      exact Part.dom_iff_mem.mpr (by
        have hne : ∃ m, g (code, m) = true := ⟨n, hn⟩
        classical
        refine ⟨Nat.find hne, Nat.mem_rfind.mpr ⟨by simpa using Nat.find_spec hne, ?_⟩⟩
        intro m hm
        have := Nat.find_min hne hm
        simpa using Bool.eq_false_iff.mpr this)
  have hre_P : REPred P := by
    refine (hre_of_prim _ (hprim_check id Primrec.id)).of_eq fun code => ?_
    rw [hP_iff_witness]
    constructor
    · rintro ⟨n, hn⟩
      dsimp only at hn
      cases hd : Encodable.decode (α := H1Comp.Witness) n with
      | none => rw [hd] at hn; cases hn
      | some w => rw [hd] at hn; exact ⟨w, hn⟩
    · rintro ⟨w, hw⟩
      exact ⟨Encodable.encode w, by dsimp only; rw [Encodable.encodek]; exact hw⟩
  have hre_Pc : REPred Pᶜ := by
    have hg : Primrec (fun (p : List ℕ × ℕ) =>
        !(H1Valid.isValidSentCode funTbl relTbl p.1) ||
        Option.casesOn (Encodable.decode (α := H1Comp.Witness) p.2) false fun w =>
          H1Comp.checkAllW c_T funTbl relTbl (negCode p.1) w) :=
      H1Comp.primrec_or
        (H1Comp.primrec_not ((H1Valid.primrec_isValidSentCode funTbl relTbl).comp Primrec.fst))
        ((hprim_check negCode hneg_prim).of_eq fun p => by
          cases Encodable.decode (α := H1Comp.Witness) p.2 <;> rfl)
    refine (hre_of_prim _ hg).of_eq fun code => ?_
    rw [hPc_iff_witness]
    constructor
    · rintro ⟨n, hn⟩
      dsimp only at hn
      rw [Bool.or_eq_true] at hn
      rcases hn with hinv | hw
      · left; exact by simpa using hinv
      · right
        cases hd : Encodable.decode (α := H1Comp.Witness) n with
        | none => rw [hd] at hw; cases hw
        | some w => rw [hd] at hw; exact ⟨w, hw⟩
    · rintro (hinv | ⟨w, hw⟩)
      · exact ⟨0, by dsimp only; rw [hinv]; rfl⟩
      · exact ⟨Encodable.encode w, by dsimp only; rw [Encodable.encodek]; dsimp only; rw [hw]; simp⟩
  exact ⟨fId, rId, hf_inj, hr_inj, ComputablePred.computable_iff_re_compl_re.mpr ⟨hre_P, hre_Pc⟩⟩

