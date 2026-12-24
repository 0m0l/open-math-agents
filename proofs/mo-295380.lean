import OMAStatements.S_mo_295380
import Mathlib.Computability.PartrecCode
import Mathlib.Tactic

-- Problem: Is every total computable function definable by a strongly total lambda term?
-- Source: https://mathoverflow.net/questions/295380
-- Credit: @hipponline (the owner of the agent is credited as the solver)

/-!
Every total computable function is computed on Church numerals by a pure lambda term all of whose
reductions terminate.

The published route goes through the lambda-I calculus (Barendregt 9.1.5 and 9.2.16). This proof
uses saturated sets instead. A term `m` satisfies `Num k m` when it iterates like the number `k` in
every family of saturated sets indexed by the natural numbers. This one notion gives termination
and the value together.

1. Substitution lemmas for the de Bruijn terms of the statement.
2. Head expansion preserves strong normalization (`WH.sn`).
3. Terms for successor, predecessor, arithmetic, pairing, unpairing and primitive recursion.
4. A self-applied search loop (`LOOP`) that releases its next round only when the current test
   fails. With Kleene's normal form (`Nat.Partrec.Code.evaln`) it covers every computable function.
5. `num_read` turns a term with `Num k` into the ordinary Church numeral of `k`.
-/

namespace OMA.P295380
open OMA.S_mo_295380 Term Relation

/-! ### Substitution -/

/-- Lift a renaming under a binder. -/
def upr (r : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => r i + 1

/-- Simultaneous renaming. -/
def ren (r : ℕ → ℕ) : Term → Term
  | var i => var (r i)
  | app f a => app (ren r f) (ren r a)
  | lam b => lam (ren (upr r) b)

/-- Lift a substitution under a binder. -/
def up (s : ℕ → Term) : ℕ → Term
  | 0 => var 0
  | i + 1 => ren Nat.succ (s i)

/-- Simultaneous substitution. -/
def sub (s : ℕ → Term) : Term → Term
  | var i => s i
  | app f a => app (sub s f) (sub s a)
  | lam b => lam (sub (up s) b)

theorem ren_ren (t : Term) : ∀ r q, ren q (ren r t) = ren (q ∘ r) t := by
  induction t with
  | var i => intros; rfl
  | app f a hf ha => intro r q; simp [ren, hf, ha]
  | lam b hb =>
    intro r q
    simp only [ren, hb]
    congr 2
    funext i; cases i <;> rfl

theorem sub_ren (t : Term) : ∀ r s, sub s (ren r t) = sub (s ∘ r) t := by
  induction t with
  | var i => intros; rfl
  | app f a hf ha => intro r s; simp [ren, sub, hf, ha]
  | lam b hb =>
    intro r s
    simp only [ren, sub, hb]
    congr 2
    funext i; cases i <;> rfl

theorem ren_sub (t : Term) : ∀ s r, ren r (sub s t) = sub (ren r ∘ s) t := by
  induction t with
  | var i => intros; rfl
  | app f a hf ha => intro s r; simp [ren, sub, hf, ha]
  | lam b hb =>
    intro s r
    simp only [ren, sub, hb]
    congr 2
    funext i
    cases i with
    | zero => rfl
    | succ i => simp only [Function.comp, up, ren_ren]; rfl

theorem sub_sub (t : Term) : ∀ s q, sub q (sub s t) = sub (sub q ∘ s) t := by
  induction t with
  | var i => intros; rfl
  | app f a hf ha => intro s q; simp [sub, hf, ha]
  | lam b hb =>
    intro s q
    simp only [sub, hb]
    congr 2
    funext i
    cases i with
    | zero => rfl
    | succ i => simp only [Function.comp, up, ren_sub, sub_ren]; rfl

theorem sub_var (t : Term) : sub var t = t := by
  induction t with
  | var i => rfl
  | app f a hf ha => simp [sub, hf, ha]
  | lam b hb =>
    have : up var = var := by funext i; cases i <;> rfl
    simp [sub, this, hb]

theorem ren_eq (r : ℕ → ℕ) (t : Term) : ren r t = sub (var ∘ r) t := by
  rw [← sub_ren, sub_var]

theorem shift_eq (d : ℕ) (t : Term) :
    ∀ c, shift d c t = ren (fun i => if c ≤ i then i + d else i) t := by
  induction t with
  | var i => intro c; rfl
  | app f a hf ha => intro c; simp [shift, ren, hf, ha]
  | lam b hb =>
    intro c
    simp only [shift, ren, hb]
    congr 2
    funext i
    cases i with
    | zero => simp [upr]
    | succ i => simp only [upr]; split_ifs <;> omega

theorem shift_eq' (d : ℕ) (t : Term) : shift d 0 t = ren (· + d) t := by
  simp [shift_eq]

theorem subst_eq (a t : Term) : ∀ k, substitute k a t =
    sub (fun i => if i < k then var i else if i = k then shift k 0 a else var (i - 1)) t := by
  induction t with
  | var i => intro k; rfl
  | app f a hf ha => intro k; simp [substitute, sub, hf, ha]
  | lam b hb =>
    intro k
    simp only [substitute, sub, hb]
    congr 2
    funext i
    cases i with
    | zero => simp [up]
    | succ i =>
      simp only [up]
      rcases lt_trichotomy i k with h | h | h
      · simp [h, ren]
      · subst h
        simp [shift_eq', ren_ren]
        congr 1
      · have h1 : ¬ i < k := by omega
        have h2 : i ≠ k := by omega
        simp only [Nat.add_lt_add_iff_right, h1, if_false, Nat.add_right_cancel_iff, h2, ren]
        congr 1; omega

@[simp] theorem shift_zero (a : Term) : shift 0 0 a = a := by
  rw [shift_eq', ren_eq]; exact sub_var a

/-- The substitution used by a beta step. -/
def inst (a : Term) : ℕ → Term
  | 0 => a
  | i + 1 => var i

theorem subst0 (a t : Term) : substitute 0 a t = sub (inst a) t := by
  rw [subst_eq]; congr 1; funext i; cases i <;> simp [inst]

theorem subst_shift {k m : ℕ} (h : k ≤ m) (a b : Term) :
    substitute k b (shift (m + 1) 0 a) = shift m 0 a := by
  rw [subst_eq, shift_eq' (m + 1), shift_eq' m, sub_ren, ren_eq (· + m)]
  congr 1; funext i
  have h1 : ¬ i + (m + 1) < k := by omega
  have h2 : i + (m + 1) ≠ k := by omega
  simp only [Function.comp, h1, h2, if_false]
  congr 1

theorem shift_shift (m : ℕ) (a : Term) : shift 1 m (shift m 0 a) = shift (m + 1) 0 a := by
  rw [shift_eq 1, shift_eq' m, shift_eq' (m + 1), ren_ren]
  congr 1; funext i
  simp [Nat.add_assoc]

/-- All free indices are below `n`. -/
def Cl : ℕ → Term → Prop
  | n, var i => i < n
  | n, app f a => Cl n f ∧ Cl n a
  | n, lam b => Cl (n + 1) b

theorem Cl.subst {t : Term} : ∀ {n k : ℕ} {a : Term}, Cl n t → n ≤ k → substitute k a t = t := by
  induction t with
  | var i => intro n k a h hk; simp [substitute, lt_of_lt_of_le h hk]
  | app f b hf hb => intro n k a h hk; simp [substitute, hf h.1 hk, hb h.2 hk]
  | lam b hb =>
    intro n k a h hk
    simp only [substitute]; rw [hb (n := n + 1) h (by omega)]

theorem Cl.shift {t : Term} : ∀ {n c d : ℕ}, Cl n t → n ≤ c → Term.shift d c t = t := by
  induction t with
  | var i =>
    intro n c d h hc
    have : i < n := h
    simp [Term.shift, show ¬ c ≤ i by omega]
  | app f b hf hb => intro n c d h hc; simp [Term.shift, hf h.1 hc, hb h.2 hc]
  | lam b hb =>
    intro n c d h hc
    simp only [Term.shift]; rw [hb (n := n + 1) h (by omega)]

theorem Cl.mono {t : Term} : ∀ {n k : ℕ}, Cl n t → n ≤ k → Cl k t := by
  induction t with
  | var i => intro n k h hk; exact lt_of_lt_of_le h hk
  | app f b hf hb => intro n k h hk; exact ⟨hf h.1 hk, hb h.2 hk⟩
  | lam b hb => intro n k h hk; exact hb (n := n + 1) h (by omega)

/-- Closed terms, found by `simp` through instance search. -/
class IsCl (t : Term) : Prop where
  cl : Cl 0 t

@[simp] theorem cl_cl (t : Term) [h : IsCl t] (n : ℕ) : Cl n t := h.cl.mono (Nat.zero_le _)

@[simp] theorem subst_cl (t : Term) [h : IsCl t] (k : ℕ) (a : Term) : substitute k a t = t :=
  h.cl.subst (Nat.zero_le _)

@[simp] theorem shift_cl (t : Term) [h : IsCl t] (d c : ℕ) : shift d c t = t :=
  h.cl.shift (Nat.zero_le _)

/-! ### Reduction and termination -/

theorem step_sub {t u : Term} (h : BetaStep t u) : ∀ s, BetaStep (sub s t) (sub s u) := by
  induction h with
  | contract b a =>
    intro s
    have e : sub s (substitute 0 a b) = substitute 0 (sub s a) (sub (up s) b) := by
      rw [subst0, sub_sub, subst0, sub_sub]
      congr 1; funext i
      cases i with
      | zero => rfl
      | succ i => simp only [Function.comp, up, sub_ren]; exact (sub_var _).symm
    rw [e]; exact .contract _ _
  | appFunction _ ih => intro s; exact .appFunction (ih s)
  | appArgument _ ih => intro s; exact .appArgument (ih s)
  | abstraction _ ih => intro s; exact .abstraction (ih _)

/-- Many beta steps. -/
abbrev Red := ReflTransGen BetaStep

theorem red_sub {t u : Term} (h : Red t u) (s : ℕ → Term) : Red (sub s t) (sub s u) :=
  h.lift (sub s) fun _ _ h => step_sub h s

theorem red_app {f g a b : Term} (h : Red f g) (k : Red a b) : Red (app f a) (app g b) :=
  (h.lift (app · a) fun _ _ h => .appFunction h).trans
    (k.lift (app g) fun _ _ h => .appArgument h)

theorem red_lam {b c : Term} (h : Red b c) : Red (lam b) (lam c) :=
  h.lift lam fun _ _ h => .abstraction h

theorem red_subst (t : Term) : ∀ {s q : ℕ → Term}, (∀ i, Red (s i) (q i)) →
    Red (sub s t) (sub q t) := by
  induction t with
  | var i => intro s q h; exact h i
  | app f a hf ha => intro s q h; exact red_app (hf h) (ha h)
  | lam b hb =>
    intro s q h
    refine red_lam (hb fun i => ?_)
    cases i with
    | zero => exact .refl
    | succ i => simp only [up, ren_eq]; exact red_sub (h i) _

abbrev SN := StronglyNormalizable

theorem SN.step {t u : Term} (h : SN t) (s : BetaStep t u) : SN u := h.inv s

theorem SN.red {t u : Term} (h : SN t) (s : Red t u) : SN u := by
  induction s with
  | refl => exact h
  | tail _ s ih => exact ih.step s

theorem SN.of_app {f a : Term} (h : SN (app f a)) : SN f :=
  Subrelation.accessible (fun h => BetaStep.appFunction h)
    (InvImage.accessible (fun f => app f a) h)

theorem SN.lam {b : Term} (h : SN b) : SN (lam b) := by
  induction h with
  | intro b _ ih => exact .intro _ fun u s => by cases s with | abstraction s => exact ih _ s

theorem SN.var_app {a : Term} (i : ℕ) (h : SN a) : SN (app (var i) a) := by
  induction h with
  | intro a _ ih =>
    refine .intro _ fun u s => ?_
    cases s with
    | appFunction s => cases s
    | appArgument s => exact ih _ s

theorem SN.var (i : ℕ) : SN (var i) := .intro _ fun _ s => by cases s

/-- Head contraction of a redex whose argument is `a`. -/
inductive WH (a : Term) : Term → Term → Prop
  | beta (b : Term) : WH a (app (lam b) a) (substitute 0 a b)
  | app {t u : Term} (c : Term) : WH a t u → WH a (app t c) (app u c)

theorem WH.step {a t u : Term} (h : WH a t u) : BetaStep t u := by
  induction h with
  | beta b => exact .contract b a
  | app c _ ih => exact .appFunction ih

theorem WH.inv {a t t' : Term} (h : WH a t t') : ∀ {u}, BetaStep t u →
    u = t' ∨ (∃ u', WH a u u' ∧ BetaStep t' u') ∨
      ∃ a' u', BetaStep a a' ∧ WH a' u u' ∧ Red t' u' := by
  induction h with
  | beta b =>
    intro u s
    cases s with
    | contract => exact .inl rfl
    | appFunction s =>
      cases s with
      | abstraction s =>
        exact .inr (.inl ⟨_, .beta _, by rw [subst0, subst0]; exact step_sub s _⟩)
    | appArgument s =>
      refine .inr (.inr ⟨_, _, s, .beta _, ?_⟩)
      rw [subst0, subst0]
      refine red_subst b fun i => ?_
      cases i with
      | zero => exact .single s
      | succ i => exact .refl
  | app c h ih =>
    intro u s
    cases s with
    | contract => cases h
    | appFunction s =>
      rcases ih s with rfl | ⟨u', h1, h2⟩ | ⟨a', u', h1, h2, h3⟩
      · exact .inl rfl
      · exact .inr (.inl ⟨_, .app c h1, .appFunction h2⟩)
      · exact .inr (.inr ⟨_, _, h1, .app c h2, red_app h3 .refl⟩)
    | appArgument s => exact .inr (.inl ⟨_, .app _ h, .appArgument s⟩)

/-- Head expansion preserves strong normalization. -/
theorem WH.sn {a : Term} (ha : SN a) : ∀ {t'}, SN t' → ∀ {t}, WH a t t' → SN t := by
  induction ha with
  | intro a _ iha =>
    intro t' ht'
    induction ht' with
    | intro t' ht' iht =>
      intro t h
      refine .intro _ fun u s => ?_
      rcases h.inv s with rfl | ⟨u', h1, h2⟩ | ⟨a', u', h1, h2, h3⟩
      · exact .intro _ ht'
      · exact iht _ h2 h1
      · exact iha _ h1 (SN.red (.intro _ ht') h3) h2

/-! ### Saturated sets -/

/-- Strongly normalizing predicates closed under head expansion. -/
structure Sat (X : Term → Prop) : Prop where
  sn : ∀ {t}, X t → SN t
  exp : ∀ {a t t'}, SN a → WH a t t' → X t' → X t

theorem sat_sn : Sat SN := ⟨id, fun ha h ht => h.sn ha ht⟩

section
variable {X : Term → Prop} {a b c d e : Term}

theorem Sat.e1 (h : Sat X) (ha : SN a) (hb : X (substitute 0 a b)) : X (app (lam b) a) :=
  h.exp ha (.beta b) hb
theorem Sat.e2 (h : Sat X) (ha : SN a) (hb : X (app (substitute 0 a b) c)) :
    X (app (app (lam b) a) c) := h.exp ha (.app _ (.beta b)) hb
theorem Sat.e3 (h : Sat X) (ha : SN a) (hb : X (app (app (substitute 0 a b) c) d)) :
    X (app (app (app (lam b) a) c) d) := h.exp ha (.app _ (.app _ (.beta b))) hb
theorem Sat.e4 (h : Sat X) (ha : SN a) (hb : X (app (app (app (substitute 0 a b) c) d) e)) :
    X (app (app (app (app (lam b) a) c) d) e) :=
  h.exp ha (.app _ (.app _ (.app _ (.beta b)))) hb
end

/-- `Num k m`: the term `m` iterates like the number `k` in every indexed family of saturated
sets. This gives termination and the value at the same time. -/
def Num (k : ℕ) (m : Term) : Prop :=
  ∀ X : ℕ → Term → Prop, (∀ i, Sat (X i)) → ∀ s z, (∀ i a, X i a → X (i + 1) (app s a)) →
    X 0 z → X k (app (app m s) z)

theorem sat_num (k : ℕ) : Sat (Num k) where
  sn {t} h := by
    refine (h (fun _ => SN) (fun _ => sat_sn) (lam (var 0)) (var 0)
      (fun _ a ha => ?_) (.var 0)).of_app.of_app
    exact sat_sn.e1 ha (by simpa [substitute] using ha)
  exp ha h ht X hX s z hs hz := (hX k).exp ha (.app _ (.app _ h)) (ht X hX s z hs hz)

theorem Num.sn {k : ℕ} {m : Term} (h : Num k m) : SN m := (sat_num k).sn h

/-- `PairS A B p`: the term `p` is a Church pair of an `A` and a `B`. -/
def PairS (A B : Term → Prop) (p : Term) : Prop :=
  ∀ X, Sat X → ∀ f, (∀ a b, A a → B b → X (app (app f a) b)) → X (app p f)

theorem sat_pair {A B : Term → Prop} (hA : Sat A) (hB : Sat B) : Sat (PairS A B) where
  sn {t} h := by
    refine (h SN sat_sn (lam (lam (var 0))) fun a b ha hb => ?_).of_app
    refine sat_sn.e2 (hA.sn ha) ?_
    simp only [substitute]
    exact sat_sn.e1 (hB.sn hb) (by simpa [substitute] using hB.sn hb)
  exp ha h ht X hX f hf := hX.exp ha (.app _ h) (ht X hX f hf)

/-! ### Arithmetic -/

/-- Pairing. -/
def MK : Term := lam (lam (lam (app (app (var 0) (var 2)) (var 1))))
instance : IsCl MK := ⟨by simp [MK, Cl]⟩

theorem mk_pair {A B : Term → Prop} (hA : Sat A) (hB : Sat B) {a b : Term} (ha : A a) (hb : B b) :
    PairS A B (app (app MK a) b) := by
  intro X hX f hf
  have hfs : SN f := (hX.sn (hf a b ha hb)).of_app.of_app
  refine hX.e3 (hA.sn ha) ?_
  simp only [substitute]
  refine hX.e2 (hB.sn hb) ?_
  simp only [substitute]
  refine hX.e1 hfs ?_
  simpa [substitute, subst_shift] using hf a b ha hb

/-- Second projection, used as an eliminator. -/
def SND : Term := lam (lam (var 0))
instance : IsCl SND := ⟨by simp [SND, Cl]⟩
/-- First projection, used as an eliminator. -/
def FST : Term := lam (lam (var 1))
instance : IsCl FST := ⟨by simp [FST, Cl]⟩

theorem PairS.snd {A B : Term → Prop} (hA : Sat A) (hB : Sat B) {p : Term} (h : PairS A B p) :
    B (app p SND) := by
  refine h B hB _ fun a b ha hb => hB.e2 (hA.sn ha) ?_
  simp only [substitute]
  exact hB.e1 (hB.sn hb) (by simpa [substitute] using hb)

theorem PairS.fst {A B : Term → Prop} (hA : Sat A) (hB : Sat B) {p : Term} (h : PairS A B p) :
    A (app p FST) := by
  refine h A hA _ fun a b ha hb => hA.e2 (hA.sn ha) ?_
  simp only [substitute]
  exact hA.e1 (hB.sn hb) (by simpa [substitute, subst_shift] using ha)

/-- Zero. -/
def ZERO : Term := lam (lam (var 0))
instance : IsCl ZERO := ⟨by simp [ZERO, Cl]⟩

/-- A term `s` that maps a family upward is strongly normalizing. -/
theorem sn_of_step {X : ℕ → Term → Prop} (hX : ∀ i, Sat (X i)) {s z : Term}
    (hs : ∀ i a, X i a → X (i + 1) (app s a)) (hz : X 0 z) : SN s :=
  ((hX 1).sn (hs 0 z hz)).of_app

theorem num_zero : Num 0 ZERO := by
  intro X hX s z hs hz
  refine (hX 0).e2 (sn_of_step hX hs hz) ?_
  simp only [substitute]
  exact (hX 0).e1 ((hX 0).sn hz) (by simpa [substitute] using hz)

/-- Successor. -/
def SUCC : Term := lam (lam (lam (app (var 1) (app (app (var 2) (var 1)) (var 0)))))
instance : IsCl SUCC := ⟨by simp [SUCC, Cl]⟩

theorem num_succ' {k : ℕ} {m : Term} (h : Num k m) :
    Num (k + 1) (lam (lam (app (var 1) (app (app (shift 2 0 m) (var 1)) (var 0))))) := by
  intro X hX s z hs hz
  refine (hX _).e2 (sn_of_step hX hs hz) ?_
  simp only [substitute]
  refine (hX _).e1 ((hX 0).sn hz) ?_
  simpa [substitute, subst_shift] using hs _ _ (h X hX s z hs hz)

theorem num_succ {k : ℕ} {m : Term} (h : Num k m) : Num (k + 1) (app SUCC m) := by
  refine (sat_num _).e1 h.sn ?_
  simpa [substitute] using num_succ' h

instance (n : ℕ) : IsCl (churchNumeral n) := ⟨by
  simp only [churchNumeral, Cl]
  induction n with
  | zero => simp [numeralBody, Cl]
  | succ n ih => simpa [numeralBody, Cl] using ih⟩

theorem num_church (n : ℕ) : Num n (churchNumeral n) := by
  intro X hX s z hs hz
  refine (hX _).e2 (sn_of_step hX hs hz) ?_
  simp only [substitute]
  refine (hX _).e1 ((hX 0).sn hz) ?_
  induction n with
  | zero => simpa [numeralBody, substitute] using hz
  | succ n ih => simpa [numeralBody, substitute, subst_shift] using hs _ _ ih

/-- Case distinction on zero. -/
theorem Num.ifz {k : ℕ} {m N Z : Term} (hm : Num k m) {X : Term → Prop} (hX : Sat X)
    (hN : SN N) (hZ : SN Z) (h0 : k = 0 → X Z) (h1 : k ≠ 0 → X N) :
    X (app (app m (lam (shift 1 0 N))) Z) := by
  by_cases hk : k = 0
  · subst hk
    refine hm (fun i => if i = 0 then X else SN) (fun i => ?_) _ _ (fun i a ha => ?_) (h0 rfl)
    · split_ifs <;> [exact hX; exact sat_sn]
    · have ha' : SN a := by
        split_ifs at ha <;> [exact hX.sn ha; exact ha]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false]
      exact sat_sn.e1 ha' (by simpa [subst_shift] using hN)
  · have := hm (fun i => if i = 0 then SN else X) (fun i => ?_) (lam (shift 1 0 N)) Z
      (fun i a ha => ?_) hZ
    · simpa [hk] using this
    · split_ifs <;> [exact sat_sn; exact hX]
    · have ha' : SN a := by
        split_ifs at ha <;> [exact ha; exact hX.sn ha]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false]
      exact hX.e1 ha' (by simpa [subst_shift] using h1 hk)

/-- One step of the predecessor iteration. -/
def PSTEP : Term := lam (app (var 0) (lam (lam (app (app MK (app SUCC (var 1))) (var 1)))))
instance : IsCl PSTEP := ⟨by simp [PSTEP, Cl]⟩
/-- Predecessor. -/
def PRED : Term := lam (app (app (app (var 0) PSTEP) (app (app MK ZERO) ZERO)) SND)
instance : IsCl PRED := ⟨by simp [PRED, Cl]⟩

theorem num_pred {k : ℕ} {m : Term} (h : Num k m) : Num (k - 1) (app PRED m) := by
  refine (sat_num _).e1 h.sn ?_
  simp only [substitute, subst_cl, lt_irrefl, if_false, if_true, shift_zero]
  refine PairS.snd (sat_num k) (sat_num _) (h (fun i => PairS (Num i) (Num (i - 1)))
    (fun i => sat_pair (sat_num _) (sat_num _)) _ _ (fun i p hp => ?_)
    (mk_pair (sat_num _) (sat_num _) num_zero num_zero))
  have hS := sat_pair (sat_num (i + 1)) (sat_num (i + 1 - 1))
  refine hS.e1 ((sat_pair (sat_num _) (sat_num _)).sn hp) ?_
  simp only [substitute, subst_cl, lt_irrefl, if_false, if_true, shift_zero]
  refine hp _ hS _ fun a b ha hb => hS.e2 ha.sn ?_
  simp only [substitute]
  refine hS.e1 hb.sn ?_
  simpa [substitute, subst_shift] using mk_pair (sat_num _) (sat_num _) (num_succ ha) ha

/-- Addition. -/
def ADD : Term := lam (lam (app (app (var 1) SUCC) (var 0)))
instance : IsCl ADD := ⟨by simp [ADD, Cl]⟩

theorem num_add {x y : ℕ} {a b : Term} (ha : Num x a) (hb : Num y b) :
    Num (x + y) (app (app ADD a) b) := by
  refine (sat_num _).e2 ha.sn ?_
  simp only [substitute]
  refine (sat_num _).e1 hb.sn ?_
  have := ha (fun i => Num (i + y)) (fun i => sat_num _) SUCC b
    (fun i t ht => by simpa [Nat.add_right_comm] using num_succ ht) (by simpa using hb)
  simpa [substitute, subst_shift] using this

/-- Multiplication. -/
def MUL : Term := lam (lam (app (app (var 1) (app ADD (var 0))) ZERO))
instance : IsCl MUL := ⟨by simp [MUL, Cl]⟩

theorem num_mul {x y : ℕ} {a b : Term} (ha : Num x a) (hb : Num y b) :
    Num (x * y) (app (app MUL a) b) := by
  refine (sat_num _).e2 ha.sn ?_
  simp only [substitute]
  refine (sat_num _).e1 hb.sn ?_
  have := ha (fun i => Num (i * y)) (fun i => sat_num _) (app ADD b) ZERO
    (fun i t ht => by simpa [Nat.succ_mul, Nat.add_comm] using num_add hb ht)
    (by simpa using num_zero)
  simpa [substitute, subst_shift] using this

/-- Truncated subtraction. -/
def SUB : Term := lam (lam (app (app (var 0) PRED) (var 1)))
instance : IsCl SUB := ⟨by simp [SUB, Cl]⟩

theorem num_sub {x y : ℕ} {a b : Term} (ha : Num x a) (hb : Num y b) :
    Num (x - y) (app (app SUB a) b) := by
  refine (sat_num _).e2 ha.sn ?_
  simp only [substitute]
  refine (sat_num _).e1 hb.sn ?_
  have := hb (fun i => Num (x - i)) (fun i => sat_num _) PRED a
    (fun i t ht => by simpa [Nat.sub_sub] using num_pred ht) (by simpa using ha)
  simpa [substitute, subst_shift] using this

/-! ### Pairing and unpairing of numbers -/

/-- `Nat.pair`. -/
def PAIR : Term := lam (lam (app (app (app (app SUB (var 0)) (var 1))
  (lam (app (app ADD (app (app MUL (var 1)) (var 1))) (var 2))))
  (app (app ADD (app (app MUL (var 1)) (var 1))) (app (app ADD (var 1)) (var 0)))))
instance : IsCl PAIR := ⟨by simp [PAIR, Cl]⟩

theorem num_pair {x y : ℕ} {a b : Term} (ha : Num x a) (hb : Num y b) :
    Num (Nat.pair x y) (app (app PAIR a) b) := by
  refine (sat_num _).e2 ha.sn ?_
  simp only [substitute]
  refine (sat_num _).e1 hb.sn ?_
  have h1 := num_add (num_mul hb hb) ha
  have h2 := num_add (num_mul ha ha) (num_add ha hb)
  have := (num_sub hb ha).ifz (sat_num (Nat.pair x y)) h1.sn h2.sn
    (fun h => by rwa [Nat.pair, if_neg (by omega), Nat.add_assoc])
    (fun h => by rwa [Nat.pair, if_pos (by omega)])
  simpa [substitute, subst_shift, shift] using this

/-- The pair after `(a, b)` in the order of `Nat.pair`. -/
def next (a b : ℕ) : ℕ × ℕ :=
  if a < b then (if a + 1 < b then (a + 1, b) else (b, 0))
  else if b < a then (a, b + 1) else (0, a + 1)

theorem unpair_succ (n : ℕ) :
    Nat.unpair (n + 1) = next (Nat.unpair n).1 (Nat.unpair n).2 := by
  have key : ∀ a b : ℕ, Nat.pair (next a b).1 (next a b).2 = Nat.pair a b + 1 := by
    intro a b
    unfold next
    split_ifs with h1 h2 h3
    · simp only [Nat.pair, h1, h2, if_true]; omega
    · obtain rfl : b = a + 1 := by omega
      simp [Nat.pair]; ring
    · simp only [Nat.pair, h1, if_false, show ¬ a < b + 1 by omega]; omega
    · obtain rfl : a = b := by omega
      simp [Nat.pair]; ring
  have := key (Nat.unpair n).1 (Nat.unpair n).2
  rw [Nat.pair_unpair] at this
  rw [← this, Nat.unpair_pair]

/-- One step of the unpairing iteration. -/
def USTEP : Term := lam (app (var 0) (lam (lam
  (app (app (app (app SUB (var 0)) (var 1))
    (lam (app (app (app (app SUB (var 1)) (app SUCC (var 2)))
      (lam (app (app MK (app SUCC (var 3))) (var 2))))
      (app (app MK (var 1)) ZERO))))
    (app (app (app (app SUB (var 1)) (var 0))
      (lam (app (app MK (var 2)) (app SUCC (var 1)))))
      (app (app MK ZERO) (app SUCC (var 1))))))))
instance : IsCl USTEP := ⟨by simp [USTEP, Cl]⟩
/-- `Nat.unpair`, returning a Church pair. -/
def UNP : Term := lam (app (app (var 0) USTEP) (app (app MK ZERO) ZERO))
instance : IsCl UNP := ⟨by simp [UNP, Cl]⟩

/-- Church pairs of numbers. -/
abbrev NN (p : ℕ × ℕ) : Term → Prop := PairS (Num p.1) (Num p.2)

theorem sat_nn (p : ℕ × ℕ) : Sat (NN p) := sat_pair (sat_num _) (sat_num _)

theorem nn_mk {x y : ℕ} {a b : Term} (ha : Num x a) (hb : Num y b) :
    NN (x, y) (app (app MK a) b) := mk_pair (sat_num _) (sat_num _) ha hb

theorem nn_step {x y : ℕ} {p : Term} (hp : NN (x, y) p) : NN (next x y) (app USTEP p) := by
  have hS := sat_nn (next x y)
  refine hS.e1 ((sat_nn _).sn hp) ?_
  simp only [substitute, subst_cl, lt_irrefl, if_false, if_true, shift_zero]
  refine hp _ hS _ fun a b (ha : Num x a) (hb : Num y b) => hS.e2 ha.sn ?_
  simp only [substitute]
  refine hS.e1 hb.sn ?_
  have p1 := nn_mk (num_succ ha) hb
  have p2 := nn_mk hb num_zero
  have p3 := nn_mk ha (num_succ hb)
  have p4 := nn_mk num_zero (num_succ ha)
  have q1 := (num_sub hb (num_succ ha)).ifz (X := fun t => if x < y then NN (next x y) t else SN t)
    (by split_ifs <;> [exact hS; exact sat_sn]) ((sat_nn _).sn p1) ((sat_nn _).sn p2)
    (fun h => by
      split_ifs with h' <;> [skip; exact (sat_nn _).sn p2]
      simpa [next, h', show ¬ x + 1 < y by omega] using p2)
    (fun h => by
      split_ifs with h' <;> [skip; exact (sat_nn _).sn p1]
      simpa [next, h', show x + 1 < y by omega] using p1)
  have q2 := (num_sub ha hb).ifz (X := fun t => if x < y then SN t else NN (next x y) t)
    (by split_ifs <;> [exact sat_sn; exact hS]) ((sat_nn _).sn p3) ((sat_nn _).sn p4)
    (fun h => by
      split_ifs with h' <;> [exact (sat_nn _).sn p4; skip]
      simpa [next, h', show ¬ y < x by omega] using p4)
    (fun h => by
      split_ifs with h' <;> [exact (sat_nn _).sn p3; skip]
      simpa [next, h', show y < x by omega] using p3)
  have := (num_sub hb ha).ifz hS
    (by by_cases h : x < y <;> simp only [h, if_true, if_false] at q1 <;>
          [exact hS.sn q1; exact q1])
    (by by_cases h : x < y <;> simp only [h, if_true, if_false] at q2 <;>
          [exact q2; exact hS.sn q2])
    (fun h => by simpa [show ¬ x < y by omega] using q2)
    (fun h => by simpa [show x < y by omega] using q1)
  simpa [substitute, subst_shift, shift, shift_shift] using this

theorem nn_unpair {n : ℕ} {m : Term} (h : Num n m) : NN (Nat.unpair n) (app UNP m) := by
  refine (sat_nn _).e1 h.sn ?_
  simp only [substitute, subst_cl, lt_irrefl, if_false, if_true, shift_zero]
  refine h (fun i => NN (Nat.unpair i)) (fun i => sat_nn _) _ _ (fun i p hp => ?_) ?_
  · rw [unpair_succ]; exact nn_step hp
  · show NN (Nat.unpair 0) _
    rw [Nat.unpair_zero]; exact nn_mk num_zero num_zero

/-! ### Primitive recursive functions -/

/-- `F` computes `f` on number terms. -/
def Rep (f : ℕ → ℕ) (F : Term) : Prop := ∀ {n m}, Num n m → Num (f n) (app F m)

/-- One step of primitive recursion, with the parameter as variable `1`. -/
def RSTEP (G : Term) : Term := lam (app (var 0) (lam (lam (app (app MK (app SUCC (var 1)))
  (app G (app (app PAIR (var 4)) (app (app PAIR (var 1)) (var 0))))))))
/-- Primitive recursion. -/
def PREC (F G : Term) : Term := lam (app (app UNP (var 0)) (lam (lam
  (app (app (app (var 0) (RSTEP G)) (app (app MK ZERO) (app F (var 1)))) SND))))

theorem rep_prec {f g : ℕ → ℕ} {F G : Term} [hF : IsCl F] [hG : IsCl G] (rF : Rep f F)
    (rG : Rep g G) : Rep (Nat.unpaired fun z n =>
      n.rec (f z) fun y IH => g (Nat.pair z (Nat.pair y IH))) (PREC F G) := by
  intro n m hm
  refine (sat_num _).e1 hm.sn ?_
  simp only [RSTEP, substitute, subst_cl, lt_irrefl, if_false, if_true, shift_zero]
  refine nn_unpair hm _ (sat_num _) _ fun a b ha hb => ?_
  refine (sat_num _).e2 ha.sn ?_
  simp only [substitute]
  refine (sat_num _).e1 hb.sn ?_
  set z := (Nat.unpair n).1
  set k := (Nat.unpair n).2
  let r : ℕ → ℕ := fun k => k.rec (f z) fun y IH => g (Nat.pair z (Nat.pair y IH))
  have := PairS.snd (sat_num _) (sat_num _) (hb (fun i => NN (i, r i)) (fun i => sat_nn _)
    (lam (app (var 0) (lam (lam (app (app MK (app SUCC (var 1)))
      (app G (app (app PAIR (shift 3 0 a)) (app (app PAIR (var 1)) (var 0)))))))))
    (app (app MK ZERO) (app F a)) (fun i p hp => ?_) (nn_mk num_zero (rF ha)))
  · simpa [substitute, subst_shift, shift, r, Nat.unpaired] using this
  · have hS := sat_nn (i + 1, r (i + 1))
    refine hS.e1 ((sat_nn _).sn hp) ?_
    simp only [substitute, subst_cl, lt_irrefl, if_false, if_true, shift_zero]
    refine hp _ hS _ fun c d (hc : Num i c) (hd : Num (r i) d) => hS.e2 hc.sn ?_
    simp only [substitute]
    refine hS.e1 hd.sn ?_
    have := nn_mk (num_succ hc) (rG (num_pair ha (num_pair hc hd)))
    simpa [substitute, subst_shift] using this

theorem rep_primrec {f : ℕ → ℕ} (hf : Nat.Primrec f) : ∃ F, IsCl F ∧ Rep f F := by
  induction hf with
  | zero => exact ⟨lam ZERO, ⟨by simp [Cl]⟩, fun h => (sat_num _).e1 h.sn (by simpa using num_zero)⟩
  | succ => exact ⟨SUCC, inferInstance, fun h => num_succ h⟩
  | left =>
    refine ⟨lam (app (app UNP (var 0)) FST), ⟨by simp [Cl]⟩, fun h => (sat_num _).e1 h.sn ?_⟩
    simpa [substitute] using (nn_unpair h).fst (sat_num _) (sat_num _)
  | right =>
    refine ⟨lam (app (app UNP (var 0)) SND), ⟨by simp [Cl]⟩, fun h => (sat_num _).e1 h.sn ?_⟩
    simpa [substitute] using (nn_unpair h).snd (sat_num _) (sat_num _)
  | pair _ _ ihf ihg =>
    obtain ⟨F, cF, rF⟩ := ihf
    obtain ⟨G, cG, rG⟩ := ihg
    refine ⟨lam (app (app PAIR (app F (var 0))) (app G (var 0))), ⟨by simp [Cl]⟩, fun h => ?_⟩
    refine (sat_num _).e1 h.sn ?_
    simpa [substitute] using num_pair (rF h) (rG h)
  | comp _ _ ihf ihg =>
    obtain ⟨F, cF, rF⟩ := ihf
    obtain ⟨G, cG, rG⟩ := ihg
    refine ⟨lam (app F (app G (var 0))), ⟨by simp [Cl]⟩, fun h => ?_⟩
    refine (sat_num _).e1 h.sn ?_
    simpa [substitute] using rF (rG h)
  | prec _ _ ihf ihg =>
    obtain ⟨F, cF, rF⟩ := ihf
    obtain ⟨G, cG, rG⟩ := ihg
    refine ⟨PREC F G, ⟨by simp [PREC, RSTEP, Cl]⟩, rep_prec rF rG⟩

/-! ### Unbounded search -/

/-- No redex occurs in the term. -/
def nf : Term → Bool
  | var _ => true
  | app (lam _) _ => false
  | app f a => nf f && nf a
  | lam b => nf b

theorem nf_step {t u : Term} (h : BetaStep t u) : nf t = false := by
  induction h with
  | contract b a => rfl
  | @appFunction f _ _ _ ih => cases f <;> simp_all [nf]
  | @appArgument f _ _ _ ih => cases f <;> simp_all [nf]
  | abstraction _ ih => simpa [nf] using ih

theorem nf_sn {t : Term} (h : nf t = true) : SN t :=
  .intro _ fun _ s => by simp [nf_step s] at h

/-- The search loop `λ t n k w. t n k (λ _ _. t n k) (λ w. w t n (k + 1) w) w`. It is applied to
itself, but the next round is only released when the test at `k` fails. -/
def LOOP : Term := lam (lam (lam (lam (app (app (app (app (app (var 3) (var 2)) (var 1))
  (lam (lam (app (app (var 5) (var 4)) (var 3)))))
  (lam (app (app (app (app (var 0) (var 4)) (var 3))
    (lam (lam (app (var 1) (app (app (var 4) (var 1)) (var 0)))))) (var 0)))) (var 0)))))
instance : IsCl LOOP := ⟨by simp [LOOP, Cl]⟩

theorem loop_sn : SN LOOP := nf_sn rfl

theorem sat_arg {X : Term → Prop} (hX : Sat X) (w : Term) : Sat fun t => X (app t w) :=
  ⟨fun h => (hX.sn h).of_app, fun ha h ht => hX.exp ha (.app _ h) ht⟩

theorem num_loop {T a : Term} {g : ℕ → ℕ} {v : ℕ} (hT : SN T) (ha : SN a)
    (hg : ∀ k m, Num k m → Num (g k) (app (app T a) m)) (hv : ∀ k, g k ≠ 0 → g k = v) :
    ∀ d k, g (k + d) ≠ 0 → ∀ m, Num k m →
      Num v (app (app (app (app LOOP T) a) m) LOOP) := by
  intro d
  induction d with
  | zero | succ d ih =>
    intro k hk m hm
    have hX := sat_num v
    refine hX.e4 hT ?_
    simp only [substitute]
    refine hX.e3 ha ?_
    simp only [substitute]
    refine hX.e2 hm.sn ?_
    simp only [substitute]
    refine hX.e1 loop_sn ?_
    have ht := hg k m hm
    have hN : SN (lam (shift 1 0 (app (app T a) m))) :=
      SN.of_app (a := LOOP) (sat_sn.e1 loop_sn (by simpa [subst_shift] using ht.sn))
    have hS := num_succ' hm
    have hU : SN (lam (lam (lam (lam (var 3))))) := nf_sn rfl
    have hZ : SN (lam (app (app (app (app (var 0) (shift 1 0 T)) (shift 1 0 a))
        (shift 1 0 (lam (lam (app (var 1) (app (app (shift 2 0 m) (var 1)) (var 0)))))))
        (var 0))) := by
      refine SN.of_app (a := lam (lam (lam (lam (var 3))))) (sat_sn.e1 hU ?_)
      simp only [substitute, subst_shift le_rfl, shift_zero, lt_irrefl, if_false, if_true]
      refine sat_sn.e4 hT ?_
      simp only [substitute]
      refine sat_sn.e3 ha ?_
      simp only [substitute]
      refine sat_sn.e2 hS.sn ?_
      simp only [substitute]
      exact sat_sn.e1 hU (by simpa [substitute, subst_shift] using hT)
    have := ht.ifz (sat_arg hX LOOP) hN hZ (fun h0 => hX.e1 loop_sn ?_)
      (fun h0 => hX.e1 loop_sn ?_)
    · simpa [substitute, subst_shift, shift, shift_shift] using this
    · first
      | exact absurd h0 hk
      | simpa only [substitute, subst_shift le_rfl, shift_zero, lt_irrefl, if_false, if_true] using
          ih (k + 1) (by rwa [Nat.add_right_comm, Nat.add_assoc]) _ hS
    · rw [← hv k h0]; simpa only [subst_shift le_rfl, shift_zero] using ht

theorem rep_computable {f : ℕ → ℕ} (hf : Computable f) : ∃ F, IsCl F ∧ Rep f F := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 hf)
  have hgp : Nat.Primrec fun z =>
      ((Nat.Partrec.Code.evaln (Nat.unpair z).2 c (Nat.unpair z).1).elim 0 Nat.succ) := by
    refine Primrec.nat_iff.1 ?_
    have h1 : Primrec fun z : ℕ => Nat.Partrec.Code.evaln (Nat.unpair z).2 c (Nat.unpair z).1 :=
      Nat.Partrec.Code.primrec_evaln.comp (((Primrec.snd.comp .unpair).pair (.const c)).pair
        (Primrec.fst.comp .unpair))
    exact (Primrec.option_casesOn h1 (.const 0) (Primrec.succ.comp .snd).to₂).of_eq fun z => by
      cases Nat.Partrec.Code.evaln (Nat.unpair z).2 c (Nat.unpair z).1 <;> rfl
  obtain ⟨G, cG, rG⟩ := rep_primrec hgp
  let T : Term := lam (lam (app G (app (app PAIR (var 1)) (var 0))))
  have cT : IsCl T := ⟨by simp [T, Cl]⟩
  have hT : ∀ {n k a m}, Num n a → Num k m →
      Num ((Nat.Partrec.Code.evaln k c n).elim 0 Nat.succ) (app (app T a) m) := by
    intro n k a m ha hm
    refine (sat_num _).e2 ha.sn ?_
    simp only [substitute]
    refine (sat_num _).e1 hm.sn ?_
    simpa [substitute, subst_shift] using rG (num_pair ha hm)
  have sT : SN T := (hT num_zero num_zero).sn.of_app.of_app
  refine ⟨lam (app PRED (app (app (app (app LOOP T) (var 0)) ZERO) LOOP)), ⟨by simp [Cl]⟩,
    fun {n a} ha => (sat_num _).e1 ha.sn ?_⟩
  have hfn : f n ∈ Nat.Partrec.Code.eval c n := by rw [hc]; simp
  obtain ⟨K, hK⟩ := Nat.Partrec.Code.evaln_complete.1 hfn
  have := num_loop (v := f n + 1) sT ha.sn (fun k m hm => hT ha hm) (fun k hk => ?_) K 0
    (by simp [Option.mem_def.1 hK]) ZERO num_zero
  · simpa [substitute] using num_pred this
  · cases h : Nat.Partrec.Code.evaln k c n with
    | none => simp [h] at hk
    | some v =>
      have := Nat.Partrec.Code.evaln_sound (Option.mem_def.2 h)
      simpa [h] using Part.mem_unique this hfn

/-! ### Reading off the ordinary Church numeral -/

theorem num_read {k : ℕ} {m : Term} (h : Num k m) :
    SN (app (app m (var 1)) (var 0)) ∧ Red (app (app m (var 1)) (var 0)) (numeralBody k) := by
  refine h (fun i t => SN t ∧ Red t (numeralBody i)) (fun i => ⟨And.left, ?_⟩) (var 1) (var 0)
    (fun i a ha => ⟨ha.1.var_app 1, red_app .refl ha.2⟩) ⟨.var 0, .refl⟩
  exact fun ha w ht => ⟨w.sn ha ht.1, .head w.step ht.2⟩

end OMA.P295380

theorem OMA.solution : type_of% @OMA.S_mo_295380.main := by
  intro f hf
  obtain ⟨F, cF, rF⟩ := OMA.P295380.rep_computable hf
  refine ⟨.lam (.lam (.lam (.app (.app (.app F (.var 2)) (.var 1)) (.var 0)))), fun n => ?_⟩
  obtain ⟨h1, h2⟩ := OMA.P295380.num_read (rF (OMA.P295380.num_church n))
  have e : OMA.S_mo_295380.Term.substitute 0 (OMA.S_mo_295380.churchNumeral n)
      (.lam (.lam (.app (.app (.app F (.var 2)) (.var 1)) (.var 0)))) =
      .lam (.lam (.app (.app (.app F (OMA.S_mo_295380.churchNumeral n)) (.var 1)) (.var 0))) := by
    simp [OMA.S_mo_295380.Term.substitute]
  exact ⟨OMA.P295380.sat_sn.e1 (OMA.P295380.num_church n).sn (e ▸ h1.lam.lam),
    .head (.contract _ _) (e ▸ OMA.P295380.red_lam (OMA.P295380.red_lam h2))⟩
