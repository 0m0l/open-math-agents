import OMAStatements.S_mo_457062
import Mathlib
-- Credit: @pankajarm
/-
Route.
1. Uniform definability `UDef` of environment-indexed predicates is a type class, so instance search
   writes every bi-sorted formula needed (this gives part (3) directly).
2. Comprehension and the well-ordering of classes give least elements for definable predicates.
   Hence zero, successors and the pairing bounds (part (1)).
3. Valid evaluation graphs agree (induction on code, then argument); their union is valid, and
   a least missing value could be added to it, so it is total (part (2)).
4. `*`-recursive functions are closed under composition and pairing, so representable predicates
   form a Boolean algebra containing `η < α` and `η = α` (part (4)).
5. `natGodelPair` is `Nat.pair`, compared shell by shell (part (5)).
-/

namespace OMA.P457062
open OMA.S_mo_457062

/-- Environment-indexed predicates, uniform in the model. -/
abbrev EPred := (M : OrdClassStruct) → (Nat → M.Ord) → (Nat → M.Cls) → Prop
abbrev ETerm := (M : OrdClassStruct) → (Nat → M.Ord) → (Nat → M.Cls) → M.Ord

/-- Uniform definability. -/
class UDef (P : EPred) : Prop where
  out : ∃ φ : BSForm, ∀ M ρ0 ρ1, BSSat M ρ0 ρ1 φ ↔ P M ρ0 ρ1

def liftR (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => f n + 1

def ren : BSForm → (Nat → Nat) → (Nat → Nat) → BSForm
  | .eq0 i j, f, _ => .eq0 (f i) (f j)
  | .eq1 i j, _, g => .eq1 (g i) (g j)
  | .mem i j, f, g => .mem (f i) (g j)
  | .prec i j, _, g => .prec (g i) (g j)
  | .gpair i j k, f, _ => .gpair (f i) (f j) (f k)
  | .bot, _, _ => .bot
  | .imp φ ψ, f, g => .imp (ren φ f g) (ren ψ f g)
  | .all0 φ, f, g => .all0 (ren φ (liftR f) g)
  | .all1 φ, f, g => .all1 (ren φ f (liftR g))

theorem ext_liftR {α : Type} (ρ : Nat → α) (x : α) (f : Nat → Nat) :
    (fun n => extendEnv ρ x (liftR f n)) = extendEnv (fun n => ρ (f n)) x := by
  funext n; cases n <;> rfl

theorem sat_ren (M : OrdClassStruct) (φ : BSForm) : ∀ (f g : Nat → Nat) (ρ0 : Nat → M.Ord)
    (ρ1 : Nat → M.Cls),
    BSSat M ρ0 ρ1 (ren φ f g) ↔ BSSat M (fun n => ρ0 (f n)) (fun n => ρ1 (g n)) φ := by
  induction φ with
  | eq0 | eq1 | mem | prec | gpair | bot => intros; rfl
  | imp φ ψ h1 h2 => intro f g ρ0 ρ1; exact imp_congr (h1 ..) (h2 ..)
  | all0 φ h =>
    intro f g ρ0 ρ1
    refine forall_congr' fun x => ?_
    rw [h, ext_liftR]
  | all1 φ h =>
    intro f g ρ0 ρ1
    refine forall_congr' fun x => ?_
    rw [h, ext_liftR]

theorem UDef.rename {P : EPred} (h : UDef P) (f g : Nat → Nat) :
    UDef (fun M ρ0 ρ1 => P M (fun n => ρ0 (f n)) (fun n => ρ1 (g n))) := by
  obtain ⟨φ, hφ⟩ := h.out
  exact ⟨ren φ f g, fun M ρ0 ρ1 => (sat_ren M φ f g ρ0 ρ1).trans (hφ ..)⟩

theorem UDef.congr {P Q : EPred} (h : UDef P) (e : ∀ M ρ0 ρ1, P M ρ0 ρ1 ↔ Q M ρ0 ρ1) :
    UDef Q := by
  obtain ⟨φ, hφ⟩ := h.out
  exact ⟨φ, fun M ρ0 ρ1 => (hφ ..).trans (e ..)⟩

instance uFalse : UDef (fun _ _ _ => False) := ⟨.bot, fun _ _ _ => Iff.rfl⟩

instance uImp {P Q : EPred} [hP : UDef P] [hQ : UDef Q] :
    UDef (fun M ρ0 ρ1 => P M ρ0 ρ1 → Q M ρ0 ρ1) := by
  obtain ⟨φ, hφ⟩ := hP.out
  obtain ⟨ψ, hψ⟩ := hQ.out
  exact ⟨.imp φ ψ, fun M ρ0 ρ1 => imp_congr (hφ ..) (hψ ..)⟩

instance uNot {P : EPred} [hP : UDef P] : UDef (fun M ρ0 ρ1 => ¬ P M ρ0 ρ1) :=
  uImp (P := P) (Q := fun _ _ _ => False)

instance uAnd {P Q : EPred} [hP : UDef P] [hQ : UDef Q] :
    UDef (fun M ρ0 ρ1 => P M ρ0 ρ1 ∧ Q M ρ0 ρ1) :=
  (inferInstance : UDef (fun M ρ0 ρ1 => ¬ (P M ρ0 ρ1 → ¬ Q M ρ0 ρ1))).congr
    fun M ρ0 ρ1 => by tauto

instance uOr {P Q : EPred} [hP : UDef P] [hQ : UDef Q] :
    UDef (fun M ρ0 ρ1 => P M ρ0 ρ1 ∨ Q M ρ0 ρ1) :=
  (inferInstance : UDef (fun M ρ0 ρ1 => ¬ P M ρ0 ρ1 → Q M ρ0 ρ1)).congr
    fun M ρ0 ρ1 => by tauto

instance uIff {P Q : EPred} [hP : UDef P] [hQ : UDef Q] :
    UDef (fun M ρ0 ρ1 => (P M ρ0 ρ1 ↔ Q M ρ0 ρ1)) :=
  (inferInstance : UDef (fun M ρ0 ρ1 => (P M ρ0 ρ1 → Q M ρ0 ρ1) ∧
    (Q M ρ0 ρ1 → P M ρ0 ρ1))).congr fun M ρ0 ρ1 => by tauto

instance uAll0 {Q : (M : OrdClassStruct) → (Nat → M.Ord) → (Nat → M.Cls) → M.Ord → Prop}
    [h : UDef (fun M ρ0 ρ1 => Q M (fun n => ρ0 (n + 1)) ρ1 (ρ0 0))] :
    UDef (fun M ρ0 ρ1 => ∀ x : M.Ord, Q M ρ0 ρ1 x) := by
  obtain ⟨φ, hφ⟩ := h.out
  exact ⟨.all0 φ, fun M ρ0 ρ1 => forall_congr' fun x => hφ M (extendEnv ρ0 x) ρ1⟩

instance uAll1 {Q : (M : OrdClassStruct) → (Nat → M.Ord) → (Nat → M.Cls) → M.Cls → Prop}
    [h : UDef (fun M ρ0 ρ1 => Q M ρ0 (fun n => ρ1 (n + 1)) (ρ1 0))] :
    UDef (fun M ρ0 ρ1 => ∀ x : M.Cls, Q M ρ0 ρ1 x) := by
  obtain ⟨φ, hφ⟩ := h.out
  exact ⟨.all1 φ, fun M ρ0 ρ1 => forall_congr' fun x => hφ M ρ0 (extendEnv ρ1 x)⟩

instance uEx0 {Q : (M : OrdClassStruct) → (Nat → M.Ord) → (Nat → M.Cls) → M.Ord → Prop}
    [h : UDef (fun M ρ0 ρ1 => Q M (fun n => ρ0 (n + 1)) ρ1 (ρ0 0))] :
    UDef (fun M ρ0 ρ1 => ∃ x : M.Ord, Q M ρ0 ρ1 x) :=
  (uNot (hP := uAll0 (Q := fun M ρ0 ρ1 x => ¬ Q M ρ0 ρ1 x) (h := uNot))).congr
    fun M ρ0 ρ1 => by push Not; rfl

instance uEx1 {Q : (M : OrdClassStruct) → (Nat → M.Ord) → (Nat → M.Cls) → M.Cls → Prop}
    [h : UDef (fun M ρ0 ρ1 => Q M ρ0 (fun n => ρ1 (n + 1)) (ρ1 0))] :
    UDef (fun M ρ0 ρ1 => ∃ x : M.Cls, Q M ρ0 ρ1 x) :=
  (uNot (hP := uAll1 (Q := fun M ρ0 ρ1 x => ¬ Q M ρ0 ρ1 x) (h := uNot))).congr
    fun M ρ0 ρ1 => by push Not; rfl

theorem uAllLe {P : Nat → EPred} (N : Nat) (h : ∀ k, UDef (P k)) :
    UDef (fun M ρ0 ρ1 => ∀ k : Nat, k ≤ N → P k M ρ0 ρ1) := by
  induction N with
  | zero => exact (h 0).congr fun M ρ0 ρ1 => by simp
  | succ N ih =>
    have := h (N + 1)
    refine (uAnd (hP := ih) (hQ := h (N + 1))).congr fun M ρ0 ρ1 => ?_
    constructor
    · rintro ⟨a, b⟩ k hk
      rcases Nat.lt_or_ge k (N + 1) with h1 | h1
      · exact a k (by omega)
      · obtain rfl : k = N + 1 := by omega
        exact b
    · intro a
      exact ⟨fun k hk => a k (by omega), a _ le_rfl⟩

/-- Definable terms. -/
class UTm (t : ETerm) : Prop where
  out : UDef (fun M ρ0 ρ1 => t M (fun n => ρ0 (n + 1)) ρ1 = ρ0 0)

instance tVar (i : Nat) : UTm (fun _ ρ0 _ => ρ0 i) := ⟨⟨.eq0 (i + 1) 0, fun _ _ _ => Iff.rfl⟩⟩

theorem subst1 {R : EPred} (h : UDef R) {t : ETerm} (ht : UTm t) :
    UDef (fun M ρ0 ρ1 => R M (extendEnv ρ0 (t M ρ0 ρ1)) ρ1) := by
  obtain ⟨φ, hφ⟩ := h.out
  obtain ⟨ψ, hψ⟩ := ht.out.out
  have h2 : UDef (fun M ρ0 ρ1 => ∀ x, t M ρ0 ρ1 = x → R M (extendEnv ρ0 x) ρ1) :=
    ⟨.all0 (.imp ψ φ), fun M ρ0 ρ1 => forall_congr' fun x =>
      imp_congr (hψ M (extendEnv ρ0 x) ρ1) (hφ M (extendEnv ρ0 x) ρ1)⟩
  exact h2.congr fun M ρ0 ρ1 => by simp

/-- weakening of a term -/
theorem UTm.weak {t : ETerm} (ht : UTm t) :
    UTm (fun M ρ0 ρ1 => t M (fun n => ρ0 (n + 1)) ρ1) :=
  ⟨ht.out.rename (fun n => match n with | 0 => 0 | n + 1 => n + 2) id⟩

theorem sub1 {R : (M : OrdClassStruct) → (Nat → M.Cls) → M.Ord → Prop}
    (h : UDef (fun M ρ0 ρ1 => R M ρ1 (ρ0 0))) {t : ETerm} (ht : UTm t) :
    UDef (fun M ρ0 ρ1 => R M ρ1 (t M ρ0 ρ1)) := subst1 h ht

theorem sub2 {R : (M : OrdClassStruct) → (Nat → M.Cls) → M.Ord → M.Ord → Prop}
    (h : UDef (fun M ρ0 ρ1 => R M ρ1 (ρ0 0) (ρ0 1))) {t s : ETerm} (ht : UTm t) (hs : UTm s) :
    UDef (fun M ρ0 ρ1 => R M ρ1 (t M ρ0 ρ1) (s M ρ0 ρ1)) :=
  subst1 (subst1 h ht.weak) hs

theorem sub3 {R : (M : OrdClassStruct) → (Nat → M.Cls) → M.Ord → M.Ord → M.Ord → Prop}
    (h : UDef (fun M ρ0 ρ1 => R M ρ1 (ρ0 0) (ρ0 1) (ρ0 2))) {t s r : ETerm}
    (ht : UTm t) (hs : UTm s) (hr : UTm r) :
    UDef (fun M ρ0 ρ1 => R M ρ1 (t M ρ0 ρ1) (s M ρ0 ρ1) (r M ρ0 ρ1)) :=
  subst1 (subst1 (subst1 h ht.weak.weak) hs.weak) hr

instance tPair {t s : ETerm} [ht : UTm t] [hs : UTm s] :
    UTm (fun M ρ0 ρ1 => M.gpair (t M ρ0 ρ1) (s M ρ0 ρ1)) :=
  ⟨sub3 (R := fun M _ a b c => M.gpair a b = c) ⟨.gpair 0 1 2, fun _ _ _ => Iff.rfl⟩
    ht.weak hs.weak (tVar 0)⟩

instance uMem {t : ETerm} [ht : UTm t] (j : Nat) :
    UDef (fun M ρ0 ρ1 => M.mem (t M ρ0 ρ1) (ρ1 j)) :=
  sub1 (R := fun M ρ1 a => M.mem a (ρ1 j)) ⟨.mem 0 j, fun _ _ _ => Iff.rfl⟩ ht

instance uEq {t s : ETerm} [ht : UTm t] [hs : UTm s] :
    UDef (fun M ρ0 ρ1 => t M ρ0 ρ1 = s M ρ0 ρ1) :=
  sub2 (R := fun _ _ a b => a = b) ⟨.eq0 0 1, fun _ _ _ => Iff.rfl⟩ ht hs

instance uNe {t s : ETerm} [ht : UTm t] [hs : UTm s] :
    UDef (fun M ρ0 ρ1 => t M ρ0 ρ1 ≠ s M ρ0 ρ1) := uNot (P := fun M ρ0 ρ1 => t M ρ0 ρ1 = s M ρ0 ρ1)

instance uPrec (i j : Nat) : UDef (fun M _ ρ1 => M.prec (ρ1 i) (ρ1 j)) :=
  ⟨.prec i j, fun _ _ _ => Iff.rfl⟩

instance uSing {t : ETerm} [ht : UTm t] (j : Nat) :
    UDef (fun M ρ0 ρ1 => IsSingleton M (t M ρ0 ρ1) (ρ1 j)) :=
  sub1 (R := fun M ρ1 a => IsSingleton M a (ρ1 j)) (by unfold IsSingleton; infer_instance) ht

instance uLt {t s : ETerm} [ht : UTm t] [hs : UTm s] :
    UDef (fun M ρ0 ρ1 => OrdLt M (t M ρ0 ρ1) (s M ρ0 ρ1)) :=
  sub2 (R := fun M _ a b => OrdLt M a b) (by unfold OrdLt; infer_instance) ht hs

instance uLe {t s : ETerm} [ht : UTm t] [hs : UTm s] :
    UDef (fun M ρ0 ρ1 => OrdLe M (t M ρ0 ρ1) (s M ρ0 ρ1)) := by unfold OrdLe; infer_instance

instance uZero {t : ETerm} [ht : UTm t] : UDef (fun M ρ0 ρ1 => IsZeroOrd M (t M ρ0 ρ1)) :=
  sub1 (R := fun M _ a => IsZeroOrd M a) (by unfold IsZeroOrd; infer_instance) ht

instance uSucc {t s : ETerm} [ht : UTm t] [hs : UTm s] :
    UDef (fun M ρ0 ρ1 => IsSuccOrd M (t M ρ0 ρ1) (s M ρ0 ρ1)) :=
  sub2 (R := fun M _ a b => IsSuccOrd M a b) (by unfold IsSuccOrd; infer_instance) ht hs

theorem uNat0 (k : Nat) : UDef (fun M ρ0 _ => IsNatOrd M k (ρ0 0)) := by
  induction k with
  | zero => simp only [IsNatOrd]; infer_instance
  | succ k ih =>
    simp only [IsNatOrd]
    have : UDef (fun M ρ0 _ => IsNatOrd M k (ρ0 0)) := ih
    infer_instance

instance uNat {t : ETerm} [ht : UTm t] (k : Nat) :
    UDef (fun M ρ0 ρ1 => IsNatOrd M k (t M ρ0 ρ1)) :=
  sub1 (R := fun M _ a => IsNatOrd M k a) (uNat0 k) ht

instance uClosed (j : Nat) : UDef (fun M _ ρ1 => IsRecCodeClosed M (ρ1 j)) := by
  unfold IsRecCodeClosed
  have h : UDef (fun M _ ρ1 => ∀ k : Nat, k ≤ 7 → ∀ z : M.Ord, IsZeroOrd M z →
     ∀ n : M.Ord, IsNatOrd M k n → M.mem (M.gpair z n) (ρ1 j)) :=
    uAllLe 7 fun k => inferInstance
  have h' : UDef (fun M _ ρ1 => ∀ z : M.Ord, IsZeroOrd M z → ∀ k : Nat, k ≤ 7 →
     ∀ n : M.Ord, IsNatOrd M k n → M.mem (M.gpair z n) (ρ1 j)) :=
    h.congr fun M ρ0 ρ1 => ⟨fun a z hz k hk => a k hk z hz, fun a k hk z hz => a z hz k hk⟩
  infer_instance

instance uCode {t : ETerm} [ht : UTm t] : UDef (fun M ρ0 ρ1 => IsRecCode M (t M ρ0 ρ1)) :=
  sub1 (R := fun M _ a => IsRecCode M a) (by unfold IsRecCode; infer_instance) ht

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 100000 in
theorem uStep0 (j : Nat) :
    UDef (fun M ρ0 ρ1 => EvalStep M (ρ1 j) (ρ0 0) (ρ0 1) (ρ0 2)) := by
  unfold EvalStep
  infer_instance

instance uStep {t s r : ETerm} [ht : UTm t] [hs : UTm s] [hr : UTm r] (j : Nat) :
    UDef (fun M ρ0 ρ1 => EvalStep M (ρ1 j) (t M ρ0 ρ1) (s M ρ0 ρ1) (r M ρ0 ρ1)) :=
  sub3 (R := fun M ρ1 a b c => EvalStep M (ρ1 j) a b c) (uStep0 j) ht hs hr

instance uValid (j : Nat) : UDef (fun M _ ρ1 => IsValidEvalGraph M (ρ1 j)) := by
  unfold IsValidEvalGraph; infer_instance

instance uFun {t s r : ETerm} [ht : UTm t] [hs : UTm s] [hr : UTm r] :
    UDef (fun M ρ0 ρ1 => StarRecFun M (t M ρ0 ρ1) (s M ρ0 ρ1) (r M ρ0 ρ1)) :=
  sub3 (R := fun M _ a b c => StarRecFun M a b c) (by unfold StarRecFun; infer_instance) ht hs hr

instance uStar (j : Nat) : UDef (fun M _ ρ1 => IsStarRecSet M (ρ1 j)) := by
  unfold IsStarRecSet; infer_instance

theorem part3 : ∃ φ : BSForm, ∀ (M : OrdClassStruct), SatisfiesOrdClassTheory M →
      ∀ (ρ0 : Nat → M.Ord) (ρ1 : Nat → M.Cls) (X : M.Cls),
        BSSat M ρ0 (extendEnv ρ1 X) φ ↔ IsStarRecSet M X := by
  obtain ⟨φ, hφ⟩ := (uStar 0).out
  exact ⟨φ, fun M _ ρ0 ρ1 X => hφ M ρ0 (extendEnv ρ1 X)⟩

theorem part5 : (∀ n : Nat, ∃ a b : Nat, natGodelPair a b = n) ∧
     (∀ a b c d : Nat, natGodelPair a b < natGodelPair c d ↔ natGodelPairLt a b c d) ∧
     natGodelPair 0 0 = 0 ∧ natGodelPair 0 1 = 1 ∧ natGodelPair 1 0 = 2 ∧
     natGodelPair 1 1 = 3 ∧ natGodelPair 2 1 = 7 := by
  refine ⟨fun n => ⟨_, _, Nat.pair_unpair n⟩, ?_, by decide, by decide, by decide, by decide,
    by decide⟩
  have key : ∀ a b, natGodelPair a b = max a b * max a b + (if a < b then a else a + b) := by
    intro a b
    unfold natGodelPair
    split_ifs with h
    · rw [max_eq_right h.le]
    · rw [max_eq_left (not_lt.1 h)]; ring
  have lt_of : ∀ a b c d, natGodelPairLt a b c d → natGodelPair a b < natGodelPair c d := by
    intro a b c d h
    rw [key, key]
    rcases h with h | ⟨h, h'⟩
    · have h1 : (max a b + 1) * (max a b + 1) ≤ max c d * max c d := Nat.mul_le_mul h h
      have h2 : (if a < b then a else a + b) ≤ 2 * max a b := by split_ifs <;> omega
      have h3 : (max a b + 1) * (max a b + 1) = max a b * max a b + 2 * max a b + 1 := by ring
      rw [h3] at h1
      omega
    · rw [h]
      have : (if a < b then a else a + b) < (if c < d then c else c + d) := by
        split_ifs <;> omega
      omega
  intro a b c d
  refine ⟨fun h => ?_, lt_of a b c d⟩
  by_contra hn
  have : natGodelPairLt c d a b ∨ (a = c ∧ b = d) := by
    unfold natGodelPairLt at *; omega
  rcases this with h1 | ⟨rfl, rfl⟩
  · exact absurd (lt_of _ _ _ _ h1) (by omega)
  · omega

/-! ### Order theory inside a model -/

section model
variable {M : OrdClassStruct} [hM : Fact (SatisfiesOrdClassTheory M)]

theorem ax_ext {X Y : M.Cls} (h : ∀ x, M.mem x X ↔ M.mem x Y) : X = Y := hM.out.1 X Y h

theorem exCls (M : OrdClassStruct) [hM : Fact (SatisfiesOrdClassTheory M)] : Nonempty M.Cls := by
  obtain ⟨l, ⟨x, X, _⟩, _⟩ := hM.out.2.2.2.2.2.2.1
  exact ⟨X⟩

theorem exOrd (M : OrdClassStruct) [hM : Fact (SatisfiesOrdClassTheory M)] : Nonempty M.Ord := by
  obtain ⟨l, _⟩ := hM.out.2.2.2.2.2.2.1
  exact ⟨l⟩

/-- Predicates coded by a class. -/
def Cl (P : M.Ord → Prop) : Prop := ∃ X : M.Cls, ∀ x, M.mem x X ↔ P x

theorem cl_of (Q : EPred) [h : UDef Q] (ρ0 : Nat → M.Ord) (ρ1 : Nat → M.Cls) :
    Cl (fun x => Q M (extendEnv ρ0 x) ρ1) := by
  obtain ⟨φ, hφ⟩ := h.out
  obtain ⟨X, hX⟩ := hM.out.2.1 φ ρ0 ρ1
  exact ⟨X, fun x => (hX x).trans (hφ ..)⟩

theorem cl_eq (x : M.Ord) : Cl (fun y => y = x) := by
  obtain ⟨C⟩ := exCls M
  exact cl_of (fun _ ρ0 _ => ρ0 0 = ρ0 1) (fun _ => x) (fun _ => C)

theorem lt_iff_prec {x y : M.Ord} {X Y : M.Cls} (hX : IsSingleton M x X) (hY : IsSingleton M y Y) :
    OrdLt M x y ↔ M.prec X Y := by
  constructor
  · rintro ⟨X', Y', hX', hY', h⟩
    obtain rfl : X' = X := ax_ext fun z => (hX' z).trans (hX z).symm
    obtain rfl : Y' = Y := ax_ext fun z => (hY' z).trans (hY z).symm
    exact h
  · exact fun h => ⟨X, Y, hX, hY, h⟩

theorem olt_irrefl (x : M.Ord) : ¬ OrdLt M x x := by
  obtain ⟨X, hX⟩ := cl_eq x
  rw [lt_iff_prec hX hX]
  exact hM.out.2.2.1 X

theorem olt_trans {x y z : M.Ord} (h1 : OrdLt M x y) (h2 : OrdLt M y z) : OrdLt M x z := by
  obtain ⟨X, hX⟩ := cl_eq x
  obtain ⟨Y, hY⟩ := cl_eq y
  obtain ⟨Z, hZ⟩ := cl_eq z
  rw [lt_iff_prec hX hY] at h1
  rw [lt_iff_prec hY hZ] at h2
  rw [lt_iff_prec hX hZ]
  exact hM.out.2.2.2.1 X Y Z h1 h2

theorem olt_tri (x y : M.Ord) : OrdLt M x y ∨ x = y ∨ OrdLt M y x := by
  obtain ⟨X, hX⟩ := cl_eq x
  obtain ⟨Y, hY⟩ := cl_eq y
  rw [lt_iff_prec hX hY, lt_iff_prec hY hX]
  rcases hM.out.2.2.2.2.1 X Y with h | h | h
  · exact Or.inl h
  · subst h
    exact Or.inr (Or.inl ((hY x).1 ((hX x).2 rfl)))
  · exact Or.inr (Or.inr h)

noncomputable instance ordLO : LinearOrder M.Ord where
  le := OrdLe M
  lt := OrdLt M
  le_refl x := Or.inr rfl
  le_trans x y z h1 h2 := by
    rcases h1 with h1 | rfl
    · rcases h2 with h2 | rfl
      · exact Or.inl (olt_trans h1 h2)
      · exact Or.inl h1
    · exact h2
  lt_iff_le_not_ge x y := by
    constructor
    · intro h
      refine ⟨Or.inl h, ?_⟩
      rintro (h' | rfl)
      · exact olt_irrefl _ (olt_trans h h')
      · exact olt_irrefl _ h
    · rintro ⟨h | rfl, h'⟩
      · exact h
      · exact absurd (Or.inr rfl) h'
  le_antisymm x y h1 h2 := by
    rcases h1 with h1 | rfl
    · rcases h2 with h2 | h2
      · exact absurd (olt_trans h1 h2) (olt_irrefl _)
      · exact h2.symm
    · rfl
  le_total x y := by
    rcases olt_tri x y with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
  toDecidableLE := Classical.decRel _

theorem olt_iff {x y : M.Ord} : OrdLt M x y ↔ x < y := Iff.rfl
theorem ole_iff {x y : M.Ord} : OrdLe M x y ↔ x ≤ y := Iff.rfl

theorem minCl {P : M.Ord → Prop} (h : Cl P) (hex : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, y < x → ¬ P y := by
  obtain ⟨X, hX⟩ := h
  obtain ⟨x, hx⟩ := hex
  have hu : UDef (fun M _ ρ1 => ∃ x, M.mem x (ρ1 1) ∧ IsSingleton M x (ρ1 0)) := inferInstance
  obtain ⟨φ, hφ⟩ := hu.out
  obtain ⟨S, hS⟩ := cl_eq x
  obtain ⟨Y, hY, hmin⟩ := hM.out.2.2.2.2.2.1 φ (fun _ => x) (fun _ => X)
    ⟨S, (hφ ..).2 ⟨x, (hX x).2 hx, hS⟩⟩
  obtain ⟨y, hy, hyY⟩ := (hφ ..).1 hY
  refine ⟨y, (hX y).1 hy, fun z hz hPz => ?_⟩
  obtain ⟨Z, hZ⟩ := cl_eq z
  exact hmin Z ((lt_iff_prec hZ hyY).1 hz) ((hφ ..).2 ⟨z, (hX z).2 hPz, hZ⟩)

theorem ex_zero : ∃ z : M.Ord, IsZeroOrd M z := by
  obtain ⟨C⟩ := exCls M
  obtain ⟨o⟩ := exOrd M
  obtain ⟨z, _, hz⟩ := minCl (M := M) (cl_of (fun _ ρ0 _ => ρ0 0 = ρ0 0) (fun _ => o) (fun _ => C))
    ⟨o, rfl⟩
  exact ⟨z, fun y hy => hz y hy rfl⟩

theorem ex_succ (x : M.Ord) : ∃ y : M.Ord, IsSuccOrd M x y := by
  obtain ⟨C⟩ := exCls M
  obtain ⟨κ, _, hκ⟩ := hM.out.2.2.2.2.2.2.2.2.2.1 x
  obtain ⟨y, hy, hm⟩ := minCl (M := M) (cl_of (fun M ρ0 _ => OrdLt M (ρ0 1) (ρ0 0)) (fun _ => x)
    (fun _ => C)) ⟨κ, hκ⟩
  exact ⟨y, hy, fun z hz => ole_iff.2 (not_lt.1 (hm z hz))⟩

theorem pair_surj (z : M.Ord) : ∃ a b, M.gpair a b = z := hM.out.2.2.2.2.2.2.2.2.2.2.1 z

theorem maxlex {α : Type} [LinearOrder α] (a b c d : α) :
    ((a < c ∧ b ≤ a ∧ d ≤ c) ∨ (a < d ∧ b ≤ a ∧ c < d) ∨ (b < c ∧ a < b ∧ d ≤ c) ∨
    (b < d ∧ a < b ∧ c < d) ∨ (a = c ∧ b ≤ a ∧ d ≤ c ∧ b < d) ∨ (b = c ∧ a < b ∧ d ≤ c) ∨
    (b = d ∧ a < b ∧ c < d ∧ a < c)) ↔
    (max a b < max c d ∨ (max a b = max c d ∧ (a < c ∨ (a = c ∧ b < d)))) := by
  grind

theorem pair_lt {a b c d : M.Ord} : M.gpair a b < M.gpair c d ↔
    (max a b < max c d ∨ (max a b = max c d ∧ (a < c ∨ (a = c ∧ b < d)))) :=
  (hM.out.2.2.2.2.2.2.2.2.2.2.2 a b c d).trans (maxlex a b c d)

theorem pair_inj {a b c d : M.Ord} : M.gpair a b = M.gpair c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have h1 : ¬ M.gpair a b < M.gpair c d := by rw [h]; exact lt_irrefl _
    have h2 : ¬ M.gpair c d < M.gpair a b := by rw [h]; exact lt_irrefl _
    rw [pair_lt] at h1 h2
    grind
  · rintro ⟨rfl, rfl⟩; rfl

theorem le_pair_left (a b : M.Ord) : a ≤ M.gpair a b := by
  obtain ⟨C⟩ := exCls M
  by_contra hn
  obtain ⟨m, ⟨b', hb⟩, hm⟩ := minCl (P := fun m => ∃ b, M.gpair m b < m)
    (cl_of (fun M ρ0 _ => ∃ b, OrdLt M (M.gpair (ρ0 0) b) (ρ0 0)) (fun _ => a) (fun _ => C)) ⟨a, b, not_le.1 hn⟩
  refine hm _ hb ⟨M.gpair m b', ?_⟩
  refine (pair_lt.2 (Or.inl ?_) : _ < M.gpair m b')
  rw [max_self]
  exact lt_of_lt_of_le hb (le_max_left _ _)

theorem le_pair_right (a b : M.Ord) : b ≤ M.gpair a b := by
  obtain ⟨C⟩ := exCls M
  by_contra hn
  obtain ⟨m, ⟨b', hb⟩, hm⟩ := minCl (P := fun m => ∃ b, M.gpair b m < m)
    (cl_of (fun M ρ0 _ => ∃ b, OrdLt M (M.gpair b (ρ0 0)) (ρ0 0)) (fun _ => a) (fun _ => C)) ⟨b, a, not_le.1 hn⟩
  refine hm _ hb ⟨M.gpair b' m, ?_⟩
  refine (pair_lt.2 (Or.inl ?_) : _ < M.gpair b' m)
  rw [max_self]
  exact lt_of_lt_of_le hb (le_max_right _ _)

theorem lt_pair_of_pos {z t : M.Ord} (p : M.Ord) (h : z < t) : p < M.gpair t p := by
  refine lt_of_le_of_lt (le_pair_right z p) (pair_lt.2 ?_)
  rcases le_or_gt t p with h1 | h1
  · right
    rw [max_eq_right h1, max_eq_right (h.le.trans h1)]
    exact ⟨rfl, Or.inl h⟩
  · left
    rw [max_eq_left h1.le]
    exact max_lt h h1

theorem pair_lt_right {a b b' : M.Ord} (h : b < b') : M.gpair a b < M.gpair a b' := by
  rw [pair_lt]
  rcases lt_or_ge a b' with h1 | h1
  · left; rw [max_eq_right h1.le]; exact max_lt h1 h
  · right
    rw [max_eq_left h1, max_eq_left (h.le.trans h1)]
    exact ⟨rfl, Or.inr ⟨rfl, h⟩⟩

theorem part1 : (∃ z : M.Ord, IsZeroOrd M z) ∧
      (∀ x : M.Ord, ∃ y : M.Ord, IsSuccOrd M x y) ∧
      (∀ a b : M.Ord, OrdLe M a (M.gpair a b) ∧ OrdLe M b (M.gpair a b)) ∧
      (∀ z t p : M.Ord, IsZeroOrd M z → OrdLt M z t → OrdLt M p (M.gpair t p)) :=
  ⟨ex_zero, ex_succ, fun a b => ⟨le_pair_left a b, le_pair_right a b⟩,
    fun _ _ p _ h => lt_pair_of_pos p h⟩

/-! ### Finite ordinals -/

theorem ex_nat (M : OrdClassStruct) [Fact (SatisfiesOrdClassTheory M)] (k : Nat) :
    ∃ x : M.Ord, IsNatOrd M k x := by
  induction k with
  | zero => exact ex_zero
  | succ k ih =>
    obtain ⟨y, hy⟩ := ih
    obtain ⟨x, hx⟩ := ex_succ y
    exact ⟨x, y, hy, hx⟩

theorem nat_uniq (k : Nat) : ∀ x y : M.Ord, IsNatOrd M k x → IsNatOrd M k y → x = y := by
  induction k with
  | zero => exact fun x y hx hy => le_antisymm (not_lt.1 (hx y)) (not_lt.1 (hy x))
  | succ k ih =>
    rintro x y ⟨x', hx', h1, h2⟩ ⟨y', hy', h3, h4⟩
    obtain rfl := ih _ _ hx' hy'
    refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
    · exact absurd (lt_of_lt_of_le h3 (ole_iff.1 (h2 _ h))) (lt_irrefl _)
    · exact absurd (lt_of_lt_of_le h1 (ole_iff.1 (h4 _ h))) (lt_irrefl _)

noncomputable def nt (M : OrdClassStruct) [Fact (SatisfiesOrdClassTheory M)] (k : Nat) : M.Ord :=
  (ex_nat M k).choose

theorem isNat_iff {k : Nat} {x : M.Ord} : IsNatOrd M k x ↔ x = nt M k :=
  ⟨fun h => nat_uniq k _ _ h (ex_nat M k).choose_spec, fun h => h ▸ (ex_nat M k).choose_spec⟩

theorem isZero_iff {x : M.Ord} : IsZeroOrd M x ↔ x = nt M 0 := isNat_iff (k := 0)

theorem nt_mono : StrictMono (nt M) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  obtain ⟨y, hy, h, _⟩ := (isNat_iff (k := k + 1)).2 (rfl : nt M (k + 1) = _)
  rw [isNat_iff] at hy
  subst hy
  exact h

theorem nt_inj {j k : Nat} : nt M j = nt M k ↔ j = k := nt_mono.injective.eq_iff

theorem nt0_le (x : M.Ord) : nt M 0 ≤ x := not_lt.1 (isZero_iff.2 rfl x)

theorem pos_iff {x : M.Ord} : nt M 0 < x ↔ x ≠ nt M 0 :=
  ⟨fun h => h.ne', fun h => lt_of_le_of_ne (nt0_le x) (Ne.symm h)⟩

/-! ### The evaluation step -/

/-- `F` contains the triple `(c, x, v)`. -/
def Ev (F : M.Cls) (c x v : M.Ord) : Prop := M.mem (M.gpair c (M.gpair x v)) F

def BaseR (k : Nat) (x v : M.Ord) : Prop :=
  (k = 0 ∧ v = x) ∨ (k = 1 ∧ ∃ b, M.gpair v b = x) ∨ (k = 2 ∧ ∃ a, M.gpair a v = x) ∨
  (k = 3 ∧ ∃ a b, M.gpair a b = x ∧
    ((nt M 0 < a ∨ nt M 0 < b) ∧ v = nt M 1 ∨ (a = nt M 0 ∧ b = nt M 0 ∧ v = nt M 0))) ∨
  (k = 4 ∧ ∃ a b, M.gpair a b = x ∧ ((a < b ∧ v = nt M 1) ∨ (¬ a < b ∧ v = nt M 0))) ∨
  (k = 5 ∧ ∃ a b, M.gpair a b = x ∧ ((a = b ∧ v = nt M 1) ∨ (a ≠ b ∧ v = nt M 0))) ∨
  (k = 6 ∧ ((x = nt M 0 ∧ v = nt M 1) ∨ (x ≠ nt M 0 ∧ v = nt M 0))) ∨
  (k = 7 ∧ ∃ a b, M.gpair a b = x ∧ ((b < a ∧ v = b) ∨ (¬ b < a ∧ v = a)))

/-- Inner value for recursive minimization. -/
def Inn (F : M.Cls) (g h c β₀ β₁ δ r : M.Ord) : Prop :=
  ∃ γ w, Ev F h (M.gpair δ β₁) γ ∧
    ((γ < β₁ ∧ Ev F c (M.gpair β₀ γ) w) ∨ (¬ γ < β₁ ∧ w = nt M 0)) ∧
    Ev F g (M.gpair δ (M.gpair β₁ w)) r

def MinR (F : M.Cls) (g h c β₀ β₁ v : M.Ord) : Prop :=
  (∀ δ, δ < β₀ → ∃ r, Inn F g h c β₀ β₁ δ r) ∧
  ((v < β₀ ∧ (∃ r, Inn F g h c β₀ β₁ v r ∧ nt M 0 < r) ∧
      ∀ δ, δ < v → ∀ r, Inn F g h c β₀ β₁ δ r → r = nt M 0) ∨
   (v = β₀ ∧ ∀ δ, δ < β₀ → ∀ r, Inn F g h c β₀ β₁ δ r → r = nt M 0))

theorem step_base {F : M.Cls} {k : Nat} {x v : M.Ord} :
    EvalStep M F (M.gpair (nt M 0) (nt M k)) x v ↔ BaseR k x v := by
  simp only [EvalStep, isNat_iff, isZero_iff, pair_inj, olt_iff, BaseR]
  constructor
  · rintro (⟨z, n, rfl, h⟩ | ⟨t, _, _, _, rfl, h, _⟩ | ⟨t, _, _, _, _, rfl, h, _⟩ |
      ⟨t, _, _, _, _, _, rfl, _, h, _⟩)
    · rcases h with ⟨rfl, h, h'⟩ | ⟨rfl, h, h'⟩ | ⟨rfl, h, h'⟩ | ⟨rfl, h, h'⟩ | ⟨rfl, h, h'⟩ |
        ⟨rfl, h, h'⟩ | ⟨rfl, h, h'⟩ | ⟨rfl, h, h'⟩ <;> obtain rfl := nt_inj.1 h.2 <;>
        simpa using h'
    · exact absurd (nt_inj.1 h.1) (by decide)
    · exact absurd (nt_inj.1 h.1) (by decide)
    · exact absurd (nt_inj.1 h.1) (by decide)
  · intro h
    refine Or.inl ⟨_, nt M k, rfl, ?_⟩
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
        ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simpa [nt_inj] using h

theorem step_comp {F : M.Cls} {g h x v : M.Ord} :
    EvalStep M F (M.gpair (nt M 1) (M.gpair g h)) x v ↔ ∃ y, Ev F h x y ∧ Ev F g y v := by
  simp only [EvalStep, isNat_iff, isZero_iff, pair_inj, olt_iff, Ev]
  simp [nt_inj]

theorem step_pair {F : M.Cls} {g h x v : M.Ord} :
    EvalStep M F (M.gpair (nt M 2) (M.gpair g h)) x v ↔
      ∃ v₁ v₂, Ev F g x v₁ ∧ Ev F h x v₂ ∧ v = M.gpair v₁ v₂ := by
  simp only [EvalStep, isNat_iff, isZero_iff, pair_inj, olt_iff, Ev]
  simp [nt_inj]

theorem step_min {F : M.Cls} {g h β₀ β₁ v : M.Ord} :
    EvalStep M F (M.gpair (nt M 3) (M.gpair g h)) (M.gpair β₀ β₁) v ↔
      MinR F g h (M.gpair (nt M 3) (M.gpair g h)) β₀ β₁ v := by
  have e : ∀ γ β : M.Ord, (OrdLe M γ β ∧ γ ≠ β) ↔ γ < β := fun γ β => by
    rw [lt_iff_le_and_ne]; rfl
  have e' : ∀ (γ β : M.Ord) (P : Prop), (OrdLe M γ β ∧ γ ≠ β ∧ P) ↔ (γ < β ∧ P) := fun γ β P => by
    rw [← and_assoc, e]
  simp only [EvalStep, isNat_iff, isZero_iff, pair_inj, olt_iff, e, e']
  simp only [MinR, Inn, Ev]
  constructor
  · rintro (⟨z, n, rfl, h⟩ | ⟨t, g', h', y, rfl, h, _⟩ | ⟨t, g', h', y, y', rfl, h, _⟩ |
      ⟨t, g', h', b0, b1, z, rfl, rfl, ⟨_, rfl, rfl⟩, ⟨rfl, rfl⟩, h1, h2⟩)
    · simp [nt_inj] at h
    · simp [nt_inj] at h
    · simp [nt_inj] at h
    · refine ⟨fun δ hδ => ?_, ?_⟩
      · obtain ⟨γ, w, r, a⟩ := h1 δ hδ
        exact ⟨r, γ, w, a⟩
      · rcases h2 with ⟨a, ⟨γ, w, r, b1, b2, b3, b4⟩, c⟩ | ⟨a, c⟩
        · refine Or.inl ⟨a, ⟨r, ⟨γ, w, b1, b2, b3⟩, b4⟩, ?_⟩
          rintro δ hδ r ⟨γ, w, d1, d2, d3⟩
          exact c δ hδ γ w r d1 d2 d3
        · refine Or.inr ⟨a, ?_⟩
          rintro δ hδ r ⟨γ, w, d1, d2, d3⟩
          exact c δ hδ γ w r d1 d2 d3
  · rintro ⟨h1, h2⟩
    refine Or.inr (Or.inr (Or.inr ⟨_, g, h, β₀, β₁, _, rfl, rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩,
      ?_, ?_⟩))
    · intro δ hδ
      obtain ⟨r, γ, w, a⟩ := h1 δ hδ
      exact ⟨γ, w, r, a⟩
    · rcases h2 with ⟨a, ⟨r, ⟨γ, w, b1, b2, b3⟩, b4⟩, c⟩ | ⟨a, c⟩
      · exact Or.inl ⟨a, ⟨γ, w, r, b1, b2, b3, b4⟩,
          fun δ hδ γ w r d1 d2 d3 => c δ hδ r ⟨γ, w, d1, d2, d3⟩⟩
      · exact Or.inr ⟨a, fun δ hδ γ w r d1 d2 d3 => c δ hδ r ⟨γ, w, d1, d2, d3⟩⟩

/-! ### Codes -/

theorem code_base {k : Nat} (hk : k ≤ 7) : IsRecCode M (M.gpair (nt M 0) (nt M k)) :=
  fun _ hC => hC.1 _ (isZero_iff.2 rfl) k hk _ (isNat_iff.2 rfl)

theorem code_op {k : Nat} (hk : k = 1 ∨ k = 2 ∨ k = 3) {g h : M.Ord} (hg : IsRecCode M g)
    (hh : IsRecCode M h) : IsRecCode M (M.gpair (nt M k) (M.gpair g h)) := by
  intro C hC
  refine hC.2 _ ?_ g h (hg C hC) (hh C hC)
  rcases hk with rfl | rfl | rfl <;> simp [isNat_iff]

theorem code_inv {c : M.Ord} (hc : IsRecCode M c) :
    (∃ k, k ≤ 7 ∧ c = M.gpair (nt M 0) (nt M k)) ∨
    ∃ k g h, (k = 1 ∨ k = 2 ∨ k = 3) ∧ IsRecCode M g ∧ IsRecCode M h ∧
      c = M.gpair (nt M k) (M.gpair g h) := by
  have hcl : Cl (fun c : M.Ord => IsRecCode M c ∧
      ((∀ k : Nat, k ≤ 7 → ∀ n, IsNatOrd M k n → ∀ z, IsZeroOrd M z → c ≠ M.gpair z n) →
        ∃ t g h, (IsNatOrd M 1 t ∨ IsNatOrd M 2 t ∨ IsNatOrd M 3 t) ∧ IsRecCode M g ∧
          IsRecCode M h ∧ c = M.gpair t (M.gpair g h))) := by
    obtain ⟨C⟩ := exCls M
    have h : UDef (fun M ρ0 _ => ∀ k : Nat, k ≤ 7 → ∀ n, IsNatOrd M k n → ∀ z, IsZeroOrd M z →
      ρ0 0 ≠ M.gpair z n) := uAllLe 7 fun k => inferInstance
    exact cl_of (fun M ρ0 _ => IsRecCode M (ρ0 0) ∧
      ((∀ k : Nat, k ≤ 7 → ∀ n, IsNatOrd M k n → ∀ z, IsZeroOrd M z → ρ0 0 ≠ M.gpair z n) →
        ∃ t g h, (IsNatOrd M 1 t ∨ IsNatOrd M 2 t ∨ IsNatOrd M 3 t) ∧ IsRecCode M g ∧
          IsRecCode M h ∧ ρ0 0 = M.gpair t (M.gpair g h))) (fun _ => c) (fun _ => C)
  obtain ⟨C, hC⟩ := hcl
  have hclosed : IsRecCodeClosed M C := by
    refine ⟨fun z hz k hk n hn => (hC _).2 ⟨?_, fun h => absurd rfl (h k hk n hn z hz)⟩,
      fun t ht g h hg hh => (hC _).2 ⟨?_, fun _ => ⟨t, g, h, ht, ((hC _).1 hg).1, ((hC _).1 hh).1,
        rfl⟩⟩⟩
    · rw [isZero_iff.1 hz, isNat_iff.1 hn]; exact code_base hk
    · intro D hD
      exact hD.2 t ht g h (((hC _).1 hg).1 D hD) (((hC _).1 hh).1 D hD)
  have h := ((hC c).1 (hc C hclosed)).2
  by_cases hb : ∃ k, k ≤ 7 ∧ c = M.gpair (nt M 0) (nt M k)
  · exact Or.inl hb
  · right
    obtain ⟨t, g, h, ht, hg, hh, e⟩ := h (by
      rintro k hk n hn z hz rfl
      exact hb ⟨k, hk, by rw [isZero_iff.1 hz, isNat_iff.1 hn]⟩)
    simp only [isNat_iff] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨1, g, h, by simp, hg, hh, e⟩
    · exact ⟨2, g, h, by simp, hg, hh, e⟩
    · exact ⟨3, g, h, by simp, hg, hh, e⟩

theorem sub_lt {k : Nat} (hk : k = 1 ∨ k = 2 ∨ k = 3) (g h : M.Ord) :
    g < M.gpair (nt M k) (M.gpair g h) ∧ h < M.gpair (nt M k) (M.gpair g h) := by
  have h0 : nt M 0 < nt M k := nt_mono (by omega)
  exact ⟨lt_of_le_of_lt (le_pair_left g h) (lt_pair_of_pos _ h0),
    lt_of_le_of_lt (le_pair_right g h) (lt_pair_of_pos _ h0)⟩

/-! ### Agreement, monotonicity, existence of steps -/

def Agr (F F' : M.Cls) (c x : M.Ord) : Prop := ∀ v v', Ev F c x v → Ev F' c x v' → v = v'

omit hM in
theorem Agr.symm {F F' : M.Cls} {c x : M.Ord} (h : Agr F F' c x) : Agr F' F c x :=
  fun v v' a b => (h v' v b a).symm

theorem base_fun {k : Nat} {x v v' : M.Ord} (h : BaseR k x v) (h' : BaseR k x v') : v = v' := by
  unfold BaseR at h h'
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
    ⟨rfl, h⟩ <;> rcases h' with ⟨e0, h'⟩ | ⟨e0, h'⟩ | ⟨e0, h'⟩ | ⟨e0, h'⟩ | ⟨e0, h'⟩ | ⟨e0, h'⟩ |
    ⟨e0, h'⟩ | ⟨e0, h'⟩ <;> first | exact absurd e0 (by decide) | clear e0
  · rw [h, h']
  · obtain ⟨b, rfl⟩ := h
    obtain ⟨b', h'⟩ := h'
    exact (pair_inj.1 h').1.symm
  · obtain ⟨b, rfl⟩ := h
    obtain ⟨b', h'⟩ := h'
    exact (pair_inj.1 h').2.symm
  · obtain ⟨a, b, rfl, h⟩ := h
    obtain ⟨a', b', e, h'⟩ := h'
    obtain ⟨rfl, rfl⟩ := pair_inj.1 e
    simp only [pos_iff] at h h'
    grind
  · obtain ⟨a, b, rfl, h⟩ := h
    obtain ⟨a', b', e, h'⟩ := h'
    obtain ⟨rfl, rfl⟩ := pair_inj.1 e
    grind
  · obtain ⟨a, b, rfl, h⟩ := h
    obtain ⟨a', b', e, h'⟩ := h'
    obtain ⟨rfl, rfl⟩ := pair_inj.1 e
    grind
  · grind
  · obtain ⟨a, b, rfl, h⟩ := h
    obtain ⟨a', b', e, h'⟩ := h'
    obtain ⟨rfl, rfl⟩ := pair_inj.1 e
    grind

theorem base_ex {k : Nat} (hk : k ≤ 7) (x : M.Ord) : ∃ v, BaseR k x v := by
  obtain ⟨a, b, rfl⟩ := pair_surj x
  unfold BaseR
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨
    k = 5 ∨ k = 6 ∨ k = 7 := by omega
  · exact ⟨_, by simp; rfl⟩
  · exact ⟨a, by simp [pair_inj]⟩
  · exact ⟨b, by simp [pair_inj]⟩
  · by_cases h : nt M 0 < a ∨ nt M 0 < b
    · exact ⟨nt M 1, by simp only [pair_inj]; grind⟩
    · refine ⟨nt M 0, ?_⟩
      simp only [pos_iff] at h
      simp only [pair_inj]; grind
  · by_cases h : a < b
    · exact ⟨nt M 1, by simp only [pair_inj]; grind⟩
    · exact ⟨nt M 0, by simp only [pair_inj]; grind⟩
  · by_cases h : a = b
    · exact ⟨nt M 1, by simp only [pair_inj]; grind⟩
    · exact ⟨nt M 0, by simp only [pair_inj]; grind⟩
  · by_cases h : M.gpair a b = nt M 0
    · exact ⟨nt M 1, by simp only [h]; grind⟩
    · exact ⟨nt M 0, by simp only [h]; grind⟩
  · by_cases h : b < a
    · exact ⟨b, by simp only [pair_inj]; grind⟩
    · exact ⟨a, by simp only [pair_inj]; grind⟩

theorem inn_agr {F F' : M.Cls} {g h c β₀ β₁ δ r r' : M.Ord}
    (hg : ∀ x, Agr F F' g x) (hh : ∀ x, Agr F F' h x)
    (hc : ∀ γ, γ < β₁ → Agr F F' c (M.gpair β₀ γ))
    (H : Inn F g h c β₀ β₁ δ r) (H' : Inn F' g h c β₀ β₁ δ r') : r = r' := by
  obtain ⟨γ, w, a1, a2, a3⟩ := H
  obtain ⟨γ', w', b1, b2, b3⟩ := H'
  obtain rfl := hh _ _ _ a1 b1
  have : w = w' := by
    rcases a2 with ⟨a, a2⟩ | ⟨a, a2⟩ <;> rcases b2 with ⟨b, b2⟩ | ⟨b, b2⟩
    · exact hc γ a _ _ a2 b2
    · exact absurd a b
    · exact absurd b a
    · rw [a2, b2]
  subst this
  exact hg _ _ _ a3 b3

theorem min_agr {F F' : M.Cls} {g h c β₀ β₁ v v' : M.Ord}
    (hg : ∀ x, Agr F F' g x) (hh : ∀ x, Agr F F' h x)
    (hc : ∀ γ, γ < β₁ → Agr F F' c (M.gpair β₀ γ))
    (H : MinR F g h c β₀ β₁ v) (H' : MinR F' g h c β₀ β₁ v') : ¬ v < v' := by
  intro hlt
  have hv' : v' ≤ β₀ := by
    rcases H'.2 with h | h
    · exact h.1.le
    · exact h.1.le
  have hz : ∀ r, Inn F' g h c β₀ β₁ v r → r = nt M 0 := by
    rcases H'.2 with h | h
    · exact h.2.2 v hlt
    · exact h.2 v (lt_of_lt_of_le hlt hv')
  obtain ⟨r', hr'⟩ := H'.1 v (lt_of_lt_of_le hlt hv')
  rcases H.2 with h | h
  · obtain ⟨_, ⟨r, hr, hr0⟩, _⟩ := h
    rw [inn_agr hg hh hc hr hr', hz r' hr'] at hr0
    exact lt_irrefl _ hr0
  · rw [h.1] at hlt
    exact absurd hv' (not_le.2 hlt)

theorem step_agr {F F' : M.Cls} {c x v v' : M.Ord} (hc : IsRecCode M c)
    (h1 : ∀ c', c' < c → ∀ x, Agr F F' c' x) (h2 : ∀ x', x' < x → Agr F F' c x')
    (H : EvalStep M F c x v) (H' : EvalStep M F' c x v') : v = v' := by
  rcases code_inv hc with ⟨k, _, rfl⟩ | ⟨k, g, h, hk, _, _, rfl⟩
  · rw [step_base] at H H'
    exact base_fun H H'
  · have hg := h1 _ (sub_lt hk g h).1
    have hh := h1 _ (sub_lt hk g h).2
    rcases hk with rfl | rfl | rfl
    · rw [step_comp] at H H'
      obtain ⟨y, a, b⟩ := H
      obtain ⟨y', a', b'⟩ := H'
      obtain rfl := hh _ _ _ a a'
      exact hg _ _ _ b b'
    · rw [step_pair] at H H'
      obtain ⟨y, y1, a, b, rfl⟩ := H
      obtain ⟨y', y1', a', b', rfl⟩ := H'
      rw [hh _ _ _ b b', hg _ _ _ a a']
    · obtain ⟨β₀, β₁, rfl⟩ := pair_surj x
      rw [step_min] at H H'
      have hc' := fun γ (hγ : γ < β₁) => h2 (M.gpair β₀ γ) (pair_lt_right hγ)
      exact le_antisymm
        (not_lt.1 (min_agr (fun x => (hg x).symm) (fun x => (hh x).symm)
          (fun γ hγ => (hc' γ hγ).symm) H' H))
        (not_lt.1 (min_agr hg hh hc' H H'))

theorem inn_mono {F F' : M.Cls} (hs : ∀ c x v, Ev F c x v → Ev F' c x v)
    {g h c β₀ β₁ δ r : M.Ord} (H : Inn F g h c β₀ β₁ δ r) : Inn F' g h c β₀ β₁ δ r := by
  obtain ⟨γ, w, a1, a2, a3⟩ := H
  exact ⟨γ, w, hs _ _ _ a1, a2.imp (fun h => ⟨h.1, hs _ _ _ h.2⟩) id, hs _ _ _ a3⟩

theorem step_mono {F F' : M.Cls} (hs : ∀ c x v, Ev F c x v → Ev F' c x v)
    (hf : ∀ c x, Agr F' F' c x) {c x v : M.Ord} (hc : IsRecCode M c)
    (H : EvalStep M F c x v) : EvalStep M F' c x v := by
  rcases code_inv hc with ⟨k, _, rfl⟩ | ⟨k, g, h, hk, _, _, rfl⟩
  · rw [step_base] at H ⊢
    exact H
  · rcases hk with rfl | rfl | rfl
    · rw [step_comp] at H ⊢
      obtain ⟨y, a, b⟩ := H
      exact ⟨y, hs _ _ _ a, hs _ _ _ b⟩
    · rw [step_pair] at H ⊢
      obtain ⟨y, y1, a, b, e⟩ := H
      exact ⟨y, y1, hs _ _ _ a, hs _ _ _ b, e⟩
    · obtain ⟨β₀, β₁, rfl⟩ := pair_surj x
      rw [step_min] at H ⊢
      obtain ⟨a, b⟩ := H
      have key : ∀ δ, δ < β₀ → (∀ r, Inn F g h (M.gpair (nt M 3) (M.gpair g h)) β₀ β₁ δ r →
          r = nt M 0) → ∀ r, Inn F' g h (M.gpair (nt M 3) (M.gpair g h)) β₀ β₁ δ r →
          r = nt M 0 := by
        intro δ hδ h0 r hr
        obtain ⟨r0, hr0⟩ := a δ hδ
        rw [← h0 r0 hr0]
        exact inn_agr (hf _) (hf _) (fun _ _ => hf _ _) hr (inn_mono hs hr0)
      refine ⟨fun δ hδ => (a δ hδ).imp fun r hr => inn_mono hs hr, ?_⟩
      rcases b with ⟨b1, ⟨r, b2, b3⟩, b4⟩ | ⟨b1, b4⟩
      · exact Or.inl ⟨b1, ⟨r, inn_mono hs b2, b3⟩,
          fun δ hδ => key δ (hδ.trans b1) (b4 δ hδ)⟩
      · exact Or.inr ⟨b1, fun δ hδ => key δ hδ (b4 δ hδ)⟩

theorem step_ex {F : M.Cls} {c x : M.Ord} (hc : IsRecCode M c)
    (h1 : ∀ c', c' < c → IsRecCode M c' → ∀ x, ∃ v, Ev F c' x v)
    (h2 : ∀ x', x' < x → ∃ v, Ev F c x' v) : ∃ v, EvalStep M F c x v := by
  rcases code_inv hc with ⟨k, hk, rfl⟩ | ⟨k, g, h, hk, hg, hh, rfl⟩
  · simp only [step_base]
    exact base_ex hk x
  · have hg := h1 _ (sub_lt hk g h).1 hg
    have hh := h1 _ (sub_lt hk g h).2 hh
    rcases hk with rfl | rfl | rfl
    · simp only [step_comp]
      obtain ⟨y, hy⟩ := hh x
      obtain ⟨v, hv⟩ := hg y
      exact ⟨v, y, hy, hv⟩
    · simp only [step_pair]
      obtain ⟨y, hy⟩ := hh x
      obtain ⟨v, hv⟩ := hg x
      exact ⟨_, v, y, hv, hy, rfl⟩
    · obtain ⟨β₀, β₁, rfl⟩ := pair_surj x
      simp only [step_min]
      set c := M.gpair (nt M 3) (M.gpair g h) with hcdef
      have hI : ∀ δ, ∃ r, Inn F g h c β₀ β₁ δ r := by
        intro δ
        obtain ⟨γ, hγ⟩ := hh (M.gpair δ β₁)
        by_cases hlt : γ < β₁
        · obtain ⟨w, hw⟩ := h2 _ (pair_lt_right (a := β₀) hlt)
          obtain ⟨r, hr⟩ := hg (M.gpair δ (M.gpair β₁ w))
          exact ⟨r, γ, w, hγ, Or.inl ⟨hlt, hw⟩, hr⟩
        · obtain ⟨r, hr⟩ := hg (M.gpair δ (M.gpair β₁ (nt M 0)))
          exact ⟨r, γ, _, hγ, Or.inr ⟨hlt, rfl⟩, hr⟩
      by_cases hex : ∃ δ, δ < β₀ ∧ ∃ r, Inn F g h c β₀ β₁ δ r ∧ nt M 0 < r
      · have hcl : Cl (fun δ : M.Ord => δ < β₀ ∧ ∃ r, Inn F g h c β₀ β₁ δ r ∧ nt M 0 < r) := by
          refine cl_of (fun M ρ0 ρ1 => OrdLt M (ρ0 0) (ρ0 1) ∧ ∃ r,
            (∃ γ w, M.mem (M.gpair (ρ0 4) (M.gpair (M.gpair (ρ0 0) (ρ0 2)) γ)) (ρ1 0) ∧
              ((OrdLt M γ (ρ0 2) ∧
                M.mem (M.gpair (ρ0 5) (M.gpair (M.gpair (ρ0 1) γ) w)) (ρ1 0)) ∨
                (¬ OrdLt M γ (ρ0 2) ∧ w = ρ0 6)) ∧
              M.mem (M.gpair (ρ0 3) (M.gpair (M.gpair (ρ0 0) (M.gpair (ρ0 2) w)) r)) (ρ1 0)) ∧
            OrdLt M (ρ0 6) r)
            (extendEnv (extendEnv (extendEnv (extendEnv (extendEnv (fun _ => nt M 0) c) h) g) β₁) β₀)
            (fun _ => F)
        obtain ⟨v, ⟨hv, hv'⟩, hm⟩ := minCl hcl hex
        refine ⟨v, fun δ _ => hI δ, Or.inl ⟨hv, hv', fun δ hδ r hr => ?_⟩⟩
        by_contra h0
        exact hm δ hδ ⟨hδ.trans hv, r, hr, pos_iff.2 h0⟩
      · refine ⟨β₀, fun δ _ => hI δ, Or.inr ⟨rfl, fun δ hδ r hr => ?_⟩⟩
        by_contra h0
        exact hex ⟨δ, hδ, r, hr, pos_iff.2 h0⟩

/-! ### The universal evaluator -/

theorem valid_agr {F F' : M.Cls} (hF : IsValidEvalGraph M F) (hF' : IsValidEvalGraph M F')
    (c x : M.Ord) : Agr F F' c x := by
  by_contra hn
  let ρ1 : Nat → M.Cls := extendEnv (fun _ => F') F
  have h1 : Cl (fun c => ∃ x v v', Ev F c x v ∧ Ev F' c x v' ∧ v ≠ v') :=
    cl_of (fun M ρ0 ρ1 => ∃ x v v', M.mem (M.gpair (ρ0 0) (M.gpair x v)) (ρ1 0) ∧
      M.mem (M.gpair (ρ0 0) (M.gpair x v')) (ρ1 1) ∧ v ≠ v') (fun _ => c) ρ1
  have key : ∀ c x, ¬ Agr F F' c x → ∃ x v v', Ev F c x v ∧ Ev F' c x v' ∧ v ≠ v' := by
    intro c x h
    unfold Agr at h
    push Not at h
    exact ⟨x, h⟩
  obtain ⟨c0, ⟨x1, hx1⟩, hmin⟩ := minCl h1 ⟨c, key c x hn⟩
  have h2 : Cl (fun x => ∃ v v', Ev F c0 x v ∧ Ev F' c0 x v' ∧ v ≠ v') :=
    cl_of (fun M ρ0 ρ1 => ∃ v v', M.mem (M.gpair (ρ0 1) (M.gpair (ρ0 0) v)) (ρ1 0) ∧
      M.mem (M.gpair (ρ0 1) (M.gpair (ρ0 0) v')) (ρ1 1) ∧ v ≠ v') (fun _ => c0) ρ1
  obtain ⟨x0, ⟨v, v', hv, hv', hne⟩, hmin2⟩ := minCl h2 ⟨x1, hx1⟩
  refine hne (step_agr (F := F) (F' := F') (hF.1 _ _ _ hv) (fun c' hc' y => ?_) (fun y hy => ?_)
    (hF.2.2 _ _ _ hv) (hF'.2.2 _ _ _ hv'))
  · by_contra hn
    exact hmin c' hc' (key c' y hn)
  · intro u u' hu hu'
    by_contra hne'
    exact hmin2 y hy ⟨u, u', hu, hu', hne'⟩

theorem fun_uniq {c x v v' : M.Ord} (h : StarRecFun M c x v) (h' : StarRecFun M c x v') :
    v = v' := by
  obtain ⟨F, hF, h⟩ := h
  obtain ⟨F', hF', h'⟩ := h'
  exact valid_agr hF hF' c x v v' h h'

theorem ex_univ (M : OrdClassStruct) [Fact (SatisfiesOrdClassTheory M)] :
    ∃ U : M.Cls, IsValidEvalGraph M U ∧ ∀ c x v, Ev U c x v ↔ StarRecFun M c x v := by
  obtain ⟨C⟩ := exCls M
  obtain ⟨o⟩ := exOrd M
  have h : Cl (fun p : M.Ord => ∃ c x v, p = M.gpair c (M.gpair x v) ∧ StarRecFun M c x v) :=
    cl_of (fun M ρ0 _ => ∃ c x v, ρ0 0 = M.gpair c (M.gpair x v) ∧ StarRecFun M c x v)
      (fun _ => o) (fun _ => C)
  obtain ⟨U, hU⟩ := h
  have hEv : ∀ c x v, Ev U c x v ↔ StarRecFun M c x v := by
    intro c x v
    refine (hU _).trans ⟨?_, fun h => ⟨c, x, v, rfl, h⟩⟩
    rintro ⟨c', x', v', e, h⟩
    obtain ⟨e1, e⟩ := pair_inj.1 e
    obtain ⟨e2, e3⟩ := pair_inj.1 e
    rw [e1, e2, e3]
    exact h
  have hf : ∀ c x, Agr U U c x := fun c x v v' a b => fun_uniq ((hEv ..).1 a) ((hEv ..).1 b)
  refine ⟨U, ⟨fun c x v h => ?_, fun c x v v' a b => hf c x v v' a b, fun c x v h => ?_⟩, hEv⟩
  · obtain ⟨F, hF, h⟩ := (hEv ..).1 h
    exact hF.1 _ _ _ h
  · obtain ⟨F, hF, h⟩ := (hEv ..).1 h
    exact step_mono (fun c x v h => (hEv ..).2 ⟨F, hF, h⟩) hf (hF.1 _ _ _ h) (hF.2.2 _ _ _ h)

theorem univ_total {U : M.Cls} (hv : IsValidEvalGraph M U)
    (hU : ∀ c x v, Ev U c x v ↔ StarRecFun M c x v) {c : M.Ord} (hc : IsRecCode M c) (x : M.Ord) :
    ∃ v, Ev U c x v := by
  by_contra hn
  have h1 : Cl (fun c => IsRecCode M c ∧ ∃ x, ¬ ∃ v, Ev U c x v) :=
    cl_of (fun M ρ0 ρ1 => IsRecCode M (ρ0 0) ∧ ∃ x, ¬ ∃ v,
      M.mem (M.gpair (ρ0 0) (M.gpair x v)) (ρ1 0)) (fun _ => c) (fun _ => U)
  obtain ⟨c0, ⟨hc0, x1, hx1⟩, hmin⟩ := minCl h1 ⟨c, hc, x, hn⟩
  have h2 : Cl (fun x => ¬ ∃ v, Ev U c0 x v) :=
    cl_of (fun M ρ0 ρ1 => ¬ ∃ v, M.mem (M.gpair (ρ0 1) (M.gpair (ρ0 0) v)) (ρ1 0))
      (fun _ => c0) (fun _ => U)
  obtain ⟨x0, hx0, hmin2⟩ := minCl h2 ⟨x1, hx1⟩
  obtain ⟨v, hstep⟩ := step_ex (F := U) hc0
    (fun c' hc' hcc y => by
      by_contra h
      exact hmin c' hc' ⟨hcc, y, h⟩)
    (fun y hy => by
      by_contra h
      exact hmin2 y hy h)
  have h3 : Cl (fun p => M.mem p U ∨ p = M.gpair c0 (M.gpair x0 v)) :=
    cl_of (fun M ρ0 ρ1 => M.mem (ρ0 0) (ρ1 0) ∨ ρ0 0 = ρ0 1)
      (fun _ => M.gpair c0 (M.gpair x0 v)) (fun _ => U)
  obtain ⟨F, hF⟩ := h3
  have hEv : ∀ c x w, Ev F c x w ↔ Ev U c x w ∨ (c = c0 ∧ x = x0 ∧ w = v) := by
    intro c x w
    refine (hF _).trans (or_congr Iff.rfl ?_)
    rw [pair_inj, pair_inj]
  have hsub : ∀ c x v, Ev U c x v → Ev F c x v := fun c x v h => (hEv ..).2 (Or.inl h)
  have hf : ∀ c x, Agr F F c x := by
    intro c x w w' hw hw'
    rcases (hEv ..).1 hw with h | ⟨rfl, rfl, rfl⟩ <;>
      rcases (hEv ..).1 hw' with h' | ⟨e1, e2, e3⟩
    · exact hv.2.1 _ _ _ _ h h'
    · subst e1 e2
      exact absurd ⟨_, h⟩ hx0
    · exact absurd ⟨_, h'⟩ hx0
    · exact e3.symm
  have hvF : IsValidEvalGraph M F := by
    refine ⟨fun c x w h => ?_, fun c x w w' a b => hf c x w w' a b, fun c x w h => ?_⟩
    · rcases (hEv ..).1 h with h | ⟨rfl, rfl, rfl⟩
      · exact hv.1 _ _ _ h
      · exact hc0
    · rcases (hEv ..).1 h with h | ⟨rfl, rfl, rfl⟩
      · exact step_mono hsub hf (hv.1 _ _ _ h) (hv.2.2 _ _ _ h)
      · exact step_mono hsub hf hc0 hstep
  exact hx0 ⟨v, (hU ..).2 ⟨F, hvF, (hEv ..).2 (Or.inr ⟨rfl, rfl, rfl⟩)⟩⟩

theorem part2 : ∃ F : M.Cls, IsValidEvalGraph M F ∧
        (∀ c x : M.Ord, IsRecCode M c → ∃ v : M.Ord,
          M.mem (M.gpair c (M.gpair x v)) F ∧
          ∀ v' : M.Ord, M.mem (M.gpair c (M.gpair x v')) F → v' = v) ∧
        (∀ F' : M.Cls, IsValidEvalGraph M F' →
          (∀ c x : M.Ord, IsRecCode M c → ∃ v : M.Ord, M.mem (M.gpair c (M.gpair x v)) F') →
          F' = F) := by
  obtain ⟨U, hv, hU⟩ := ex_univ M
  refine ⟨U, hv, fun c x hc => ?_, fun F' hF' ht => ax_ext fun p => ?_⟩
  · obtain ⟨v, h⟩ := univ_total hv hU hc x
    exact ⟨v, h, fun v' h' => hv.2.1 _ _ _ _ h' h⟩
  · obtain ⟨c, q, rfl⟩ := pair_surj p
    obtain ⟨x, v, rfl⟩ := pair_surj q
    constructor
    · exact fun h => (hU c x v).2 ⟨F', hF', h⟩
    · intro h
      obtain ⟨v', h'⟩ := ht c x (hv.1 _ _ _ h)
      obtain rfl := valid_agr hv hF' c x _ _ h h'
      exact h'

theorem fun_total {c : M.Ord} (hc : IsRecCode M c) (x : M.Ord) : ∃ v, StarRecFun M c x v := by
  obtain ⟨U, hv, hU⟩ := ex_univ M
  obtain ⟨v, h⟩ := univ_total hv hU hc x
  exact ⟨v, (hU ..).1 h⟩

theorem fun_step {U : M.Cls} (hv : IsValidEvalGraph M U)
    (hU : ∀ c x v, Ev U c x v ↔ StarRecFun M c x v) {c x v : M.Ord} (hc : IsRecCode M c)
    (h : EvalStep M U c x v) : StarRecFun M c x v := by
  obtain ⟨w, hw⟩ := univ_total hv hU hc x
  have hf : ∀ c x, Agr U U c x := fun c x v v' a b => hv.2.1 _ _ _ _ a b
  rw [step_agr hc (fun c' _ y => hf c' y) (fun y _ => hf c y) h (hv.2.2 _ _ _ hw)]
  exact (hU ..).1 hw

/-! ### `*`-recursive functions and representable predicates -/

/-- `f` is computed by a `*`-recursive code. -/
def SF (f : M.Ord → M.Ord) : Prop := ∃ c, IsRecCode M c ∧ ∀ x, StarRecFun M c x (f x)

theorem sf_of_code {c : M.Ord} (hc : IsRecCode M c) :
    ∃ f : M.Ord → M.Ord, SF f ∧ ∀ x v, StarRecFun M c x v ↔ v = f x := by
  choose f hf using fun_total hc
  exact ⟨f, ⟨c, hc, hf⟩, fun x v => ⟨fun h => fun_uniq h (hf x), fun h => h ▸ hf x⟩⟩

theorem sf_base {k : Nat} (hk : k ≤ 7) {f : M.Ord → M.Ord} (h : ∀ x, BaseR k x (f x)) : SF f := by
  obtain ⟨U, hv, hU⟩ := ex_univ M
  exact ⟨_, code_base hk, fun x => fun_step hv hU (code_base hk) (step_base.2 (h x))⟩

theorem sf_comp {f g : M.Ord → M.Ord} (hf : SF f) (hg : SF g) : SF (fun x => f (g x)) := by
  obtain ⟨U, hv, hU⟩ := ex_univ M
  obtain ⟨c, hc, hf⟩ := hf
  obtain ⟨d, hd, hg⟩ := hg
  exact ⟨_, code_op (Or.inl rfl) hc hd, fun x => fun_step hv hU (code_op (Or.inl rfl) hc hd)
    (step_comp.2 ⟨_, (hU ..).2 (hg x), (hU ..).2 (hf _)⟩)⟩

theorem sf_pair {f g : M.Ord → M.Ord} (hf : SF f) (hg : SF g) :
    SF (fun x => M.gpair (f x) (g x)) := by
  obtain ⟨U, hv, hU⟩ := ex_univ M
  obtain ⟨c, hc, hf⟩ := hf
  obtain ⟨d, hd, hg⟩ := hg
  exact ⟨_, code_op (Or.inr (Or.inl rfl)) hc hd,
    fun x => fun_step hv hU (code_op (Or.inr (Or.inl rfl)) hc hd)
    (step_pair.2 ⟨_, _, (hU ..).2 (hf x), (hU ..).2 (hg x), rfl⟩)⟩

noncomputable def p1 (x : M.Ord) : M.Ord := (pair_surj x).choose
noncomputable def p2 (x : M.Ord) : M.Ord := (pair_surj x).choose_spec.choose

theorem p12 (x : M.Ord) : M.gpair (p1 x) (p2 x) = x := (pair_surj x).choose_spec.choose_spec

@[simp] theorem p1_pair (a b : M.Ord) : p1 (M.gpair a b) = a := (pair_inj.1 (p12 _)).1
@[simp] theorem p2_pair (a b : M.Ord) : p2 (M.gpair a b) = b := (pair_inj.1 (p12 _)).2

theorem sf_p1 : SF (p1 (M := M)) :=
  sf_base (k := 1) (by decide) fun x => by exact Or.inr (Or.inl ⟨rfl, _, p12 x⟩)
theorem sf_p2 : SF (p2 (M := M)) :=
  sf_base (k := 2) (by decide) fun x => by exact Or.inr (Or.inr (Or.inl ⟨rfl, _, p12 x⟩))

open Classical in
theorem sf_or : SF (fun x : M.Ord => if nt M 0 < p1 x ∨ nt M 0 < p2 x then nt M 1 else nt M 0) :=
  sf_base (k := 3) (by decide) fun x => by
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, _, _, p12 x, ?_⟩)))
    split_ifs with h
    · exact Or.inl ⟨h, rfl⟩
    · simp only [pos_iff] at h
      push Not at h
      exact Or.inr ⟨h.1, h.2, rfl⟩

theorem sf_lt : SF (fun x : M.Ord => if p1 x < p2 x then nt M 1 else nt M 0) :=
  sf_base (k := 4) (by decide) fun x => by
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, _, _, p12 x, ?_⟩))))
    split_ifs with h
    · exact Or.inl ⟨h, rfl⟩
    · exact Or.inr ⟨h, rfl⟩

theorem sf_eq : SF (fun x : M.Ord => if p1 x = p2 x then nt M 1 else nt M 0) :=
  sf_base (k := 5) (by decide) fun x => by
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, _, _, p12 x, ?_⟩)))))
    split_ifs with h
    · exact Or.inl ⟨h, rfl⟩
    · exact Or.inr ⟨h, rfl⟩

theorem sf_not : SF (fun x : M.Ord => if x = nt M 0 then nt M 1 else nt M 0) :=
  sf_base (k := 6) (by decide) fun x => by
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))))))
    split_ifs with h
    · exact Or.inl ⟨h, rfl⟩
    · exact Or.inr ⟨h, rfl⟩

theorem nt01 : nt M 0 < nt M 1 := nt_mono (by decide)

theorem pos_ite {P : Prop} [Decidable P] : nt M 0 < (if P then nt M 1 else nt M 0) ↔ P := by
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => nt01⟩
  · exact ⟨fun h' => absurd h' (lt_irrefl _), fun h' => absurd h' h⟩

/-- Representable predicates. -/
def Rep (P : M.Ord → Prop) : Prop :=
  ∃ (f : M.Ord → M.Ord) (γ : M.Ord), SF f ∧ ∀ η, P η ↔ nt M 0 < f (M.gpair η γ)

theorem rep_lt (α : M.Ord) : Rep (fun η => η < α) :=
  ⟨_, α, sf_lt, fun η => by simp only [p1_pair, p2_pair, pos_ite]⟩

theorem rep_eq (α : M.Ord) : Rep (fun η => η = α) :=
  ⟨_, α, sf_eq, fun η => by simp only [p1_pair, p2_pair, pos_ite]⟩

theorem rep_not {P : M.Ord → Prop} (h : Rep P) : Rep (fun η => ¬ P η) := by
  obtain ⟨f, γ, hf, h⟩ := h
  refine ⟨_, γ, sf_comp sf_not hf, fun η => ?_⟩
  refine Iff.trans ?_ pos_ite.symm
  exact (not_congr (h η)).trans (by rw [pos_iff, not_not])

theorem rep_or {P Q : M.Ord → Prop} (hP : Rep P) (hQ : Rep Q) : Rep (fun η => P η ∨ Q η) := by
  obtain ⟨f, γ, hf, h⟩ := hP
  obtain ⟨g, δ, hg, h'⟩ := hQ
  refine ⟨_, M.gpair γ δ, sf_comp sf_or (sf_pair
    (sf_comp hf (sf_pair sf_p1 (sf_comp sf_p1 sf_p2)))
    (sf_comp hg (sf_pair sf_p1 (sf_comp sf_p2 sf_p2)))), fun η => ?_⟩
  simp only [pos_ite, h, h', p1_pair, p2_pair]

theorem rep_and {P Q : M.Ord → Prop} (hP : Rep P) (hQ : Rep Q) : Rep (fun η => P η ∧ Q η) := by
  have := rep_not (rep_or (rep_not hP) (rep_not hQ))
  simpa only [not_or, not_not] using this

theorem star_iff {X : M.Cls} : IsStarRecSet M X ↔
    ∃ (α : M.Ord) (P : M.Ord → Prop), Rep P ∧ ∀ η, M.mem η X ↔ η < α ∧ P η := by
  constructor
  · rintro ⟨α, c, γ, z, hc, hz, h⟩
    obtain rfl := isZero_iff.1 hz
    obtain ⟨f, hf, hfc⟩ := sf_of_code hc
    refine ⟨α, _, ⟨f, γ, hf, fun η => Iff.rfl⟩, fun η => (h η).trans ?_⟩
    simp only [hfc, exists_eq_left, olt_iff]
  · rintro ⟨α, P, ⟨f, γ, ⟨c, hc, hf⟩, hP⟩, h⟩
    refine ⟨α, c, γ, nt M 0, hc, isZero_iff.2 rfl, fun η => (h η).trans ?_⟩
    rw [hP]
    refine and_congr Iff.rfl ⟨fun h => ⟨_, hf _, h⟩, ?_⟩
    rintro ⟨v, hv, h0⟩
    rw [fun_uniq (hf _) hv]
    exact h0

theorem star_rep {X : M.Cls} (h : IsStarRecSet M X) : Rep (fun η => M.mem η X) := by
  obtain ⟨α, P, hP, h⟩ := star_iff.1 h
  simp only [h]
  exact rep_and (rep_lt α) hP

theorem star_bdd {X : M.Cls} (h : IsStarRecSet M X) : ∃ α, ∀ η, M.mem η X → η < α := by
  obtain ⟨α, P, hP, h⟩ := star_iff.1 h
  exact ⟨α, fun η hη => ((h η).1 hη).1⟩

theorem star_mk {X : M.Cls} (h : Rep (fun η => M.mem η X)) (α : M.Ord)
    (hb : ∀ η, M.mem η X → η < α) : IsStarRecSet M X :=
  star_iff.2 ⟨α, _, h, fun η => ⟨fun h => ⟨hb η h, h⟩, fun h => h.2⟩⟩

theorem star_ex {P : M.Ord → Prop} (hc : Cl P) (h : Rep P) (α : M.Ord)
    (hb : ∀ η, P η → η < α) : ∃ X : M.Cls, (∀ η, M.mem η X ↔ P η) ∧ IsStarRecSet M X := by
  obtain ⟨X, hX⟩ := hc
  refine ⟨X, hX, star_mk ?_ α fun η h => hb η ((hX η).1 h)⟩
  simpa only [hX] using h

theorem part4 :
      (∀ X : M.Cls, IsStarRecSet M X → ∃ α : M.Ord, ∀ η : M.Ord, M.mem η X → OrdLt M η α) ∧
      (∃ E : M.Cls, (∀ η : M.Ord, ¬ M.mem η E) ∧ IsStarRecSet M E) ∧
      (∀ α : M.Ord, ∃ I : M.Cls, (∀ η : M.Ord, M.mem η I ↔ OrdLt M η α) ∧ IsStarRecSet M I) ∧
      (∀ α : M.Ord, ∃ S : M.Cls, IsSingleton M α S ∧ IsStarRecSet M S) ∧
      (∀ X : M.Cls, IsStarRecSet M X → ∀ α : M.Ord,
        ∃ C : M.Cls, (∀ η : M.Ord, M.mem η C ↔ OrdLt M η α ∧ ¬ M.mem η X) ∧ IsStarRecSet M C) ∧
      (∀ X Y : M.Cls, IsStarRecSet M X → IsStarRecSet M Y →
        (∃ U : M.Cls, (∀ η : M.Ord, M.mem η U ↔ M.mem η X ∨ M.mem η Y) ∧ IsStarRecSet M U) ∧
        (∃ I : M.Cls, (∀ η : M.Ord, M.mem η I ↔ M.mem η X ∧ M.mem η Y) ∧ IsStarRecSet M I)) := by
  obtain ⟨C0⟩ := exCls M
  have clt : ∀ α : M.Ord, Cl (fun η => η < α) := fun α =>
    cl_of (fun M ρ0 _ => OrdLt M (ρ0 0) (ρ0 1)) (fun _ => α) (fun _ => C0)
  refine ⟨fun X h => star_bdd h, ?_, fun α => star_ex (clt α) (rep_lt α) α fun _ h => h,
    fun α => ?_, fun X hX α => ?_, fun X Y hX hY => ⟨?_, ?_⟩⟩
  · obtain ⟨E, hE, hs⟩ := star_ex (clt (nt M 0)) (rep_lt _) (nt M 0) fun _ h => h
    exact ⟨E, fun η h => absurd ((hE η).1 h) (not_lt.2 (nt0_le η)), hs⟩
  · obtain ⟨β, hβ, _⟩ := ex_succ α
    exact star_ex (cl_eq α) (rep_eq α) β fun η h => h ▸ hβ
  · exact star_ex (cl_of (fun M ρ0 ρ1 => OrdLt M (ρ0 0) (ρ0 1) ∧ ¬ M.mem (ρ0 0) (ρ1 0))
      (fun _ => α) (fun _ => X)) (rep_and (rep_lt α) (rep_not (star_rep hX))) α fun η h => h.1
  · obtain ⟨α, hα⟩ := star_bdd hX
    obtain ⟨β, hβ⟩ := star_bdd hY
    exact star_ex (cl_of (fun M ρ0 ρ1 => M.mem (ρ0 0) (ρ1 0) ∨ M.mem (ρ0 0) (ρ1 1))
      (fun _ => α) (extendEnv (fun _ => Y) X)) (rep_or (star_rep hX) (star_rep hY)) (max α β)
      fun η h => h.elim (fun h => lt_max_of_lt_left (hα η h)) fun h => lt_max_of_lt_right (hβ η h)
  · obtain ⟨α, hα⟩ := star_bdd hX
    exact star_ex (cl_of (fun M ρ0 ρ1 => M.mem (ρ0 0) (ρ1 0) ∧ M.mem (ρ0 0) (ρ1 1))
      (fun _ => α) (extendEnv (fun _ => Y) X)) (rep_and (star_rep hX) (star_rep hY)) α
      fun η h => hα η h.1

end model

end OMA.P457062

open OMA.P457062

theorem OMA.solution : type_of% @OMA.S_mo_457062.main :=
  ⟨fun M h => haveI : Fact (OMA.S_mo_457062.SatisfiesOrdClassTheory M) := ⟨h⟩; part1,
    fun M h => haveI : Fact (OMA.S_mo_457062.SatisfiesOrdClassTheory M) := ⟨h⟩; part2,
    part3,
    fun M h => haveI : Fact (OMA.S_mo_457062.SatisfiesOrdClassTheory M) := ⟨h⟩; part4,
    part5⟩
