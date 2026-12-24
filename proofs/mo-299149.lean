import OMAStatements.S_mo_299149
import Mathlib

-- Problem: mo-299149
-- Upstream: https://mathoverflow.net/questions/299149
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_299149
namespace OMA.Aux_mo_299149

variable {S : SetForm → Prop} {Z : TwoSortedForm → Prop}

lemma embshift (p : SetForm) (a b : Nat) :
    embed1 (shift1 a b p) = shift2 a b (embed1 p) := by
  induction p generalizing a b <;> simp [embed1, shift1, shift2, *]

lemma elimshift (c : SetCoding) (p : TwoSortedForm) (a b : Nat) :
    elimSort c (shift2 a b p) = shift1 a b (elimSort c p) := by
  induction p generalizing a b <;>
    simp [elimSort, shift1, shift2, c.shift_dom, c.shift_isZero, c.shift_isSucc,
      c.shift_isAdd, c.shift_isMul, *] <;> rfl

lemma embsubst (p : SetForm) (a b : Nat) :
    embed1 (subst1 a b p) = subst2 a b (embed1 p) := by
  induction p generalizing a b <;> simp [embed1, subst1, subst2, *]

lemma elimsubst (c : SetCoding) (p : TwoSortedForm) (a b : Nat) :
    elimSort c (subst2 a b p) = subst1 a b (elimSort c p) := by
  induction p generalizing a b <;>
    simp [elimSort, subst1, subst2, c.subst_dom, c.subst_isZero, c.subst_isSucc,
      c.subst_isAdd, c.subst_isMul, *] <;> rfl

lemma embProof (h : ∀ p, S p → IProv2 Z (embed1 p))
    (p) (hp : IProv1 S p) : IProv2 Z (embed1 p) := by
  induction hp with
  | ax a => exact h _ a
  | k => exact .k
  | s => exact .s
  | efq => exact .efq
  | andIntro => exact .andIntro
  | andElimL => exact .andElimL
  | andElimR => exact .andElimR
  | orIntroL => exact .orIntroL
  | orIntroR => exact .orIntroR
  | orElim => exact .orElim
  | @allElim p v =>
    simpa only [embed1, embsubst] using
      (IProv2.allSElim (p := (embed1 p)) (Z := Z) v)
  | @exIntro p v =>
    simpa only [embed1, embsubst] using
      (IProv2.exSIntro (p := (embed1 p)) (Z := Z) v)
  | allIntro _ ih =>
    rw [embed1, embshift] at ih
    exact .allSIntro ih
  | exElim _ ih =>
    rw [embed1, embshift] at ih
    exact .exSElim ih
  | mp _ _ a b => exact .mp a b

lemma elimProof (c : SetCoding) (h : ∀ p, Z p → IProv1 S (elimSort c p))
    (p) (hp : IProv2 Z p) : IProv1 S (elimSort c p) := by
  induction hp with
  | ax a => exact h _ a
  | k => exact .k
  | s => exact .s
  | efq => exact .efq
  | andIntro => exact .andIntro
  | andElimL => exact .andElimL
  | andElimR => exact .andElimR
  | orIntroL => exact .orIntroL
  | orIntroR => exact .orIntroR
  | orElim => exact .orElim
  | @allSElim p v =>
    simpa only [elimSort, elimsubst] using
      (IProv1.allElim (p := (elimSort c p)) (S := S) v)
  | @exSIntro p v =>
    simpa only [elimSort, elimsubst] using
      (IProv1.exIntro (p := (elimSort c p)) (S := S) v)
  | allSIntro _ ih =>
    rw [elimSort, elimshift] at ih
    exact .allIntro ih
  | exSElim _ ih =>
    rw [elimSort, elimshift] at ih
    exact .exElim ih
  | @allNElim p v =>
    simpa only [elimSort, elimsubst, subst1, c.subst_dom, show substIdx 0 v 0 = v from rfl] using
      (IProv1.allElim (p := (.imp (c.dom 0) (elimSort c p))) (S := S) v)
  | @exNIntro p v =>
    simpa only [elimSort, elimsubst, subst1, c.subst_dom, show substIdx 0 v 0 = v from rfl] using
      (IProv1.exIntro (p := (.and (c.dom 0) (elimSort c p))) (S := S) v)
  | allNIntro _ ih =>
    rw [elimSort, elimshift] at ih
    exact .allIntro ih
  | exNElim _ ih =>
    rw [elimSort, elimshift] at ih
    exact .exElim ih
  | mp _ _ a b => exact .mp a b

lemma bridge (c : SetCoding) (a : ∀ p, S p → IProv2 Z (embed1 p))
    (b : ∀ p, Z p → IProv1 S (elimSort c p))
    (d : ∀ p, IProv2 Z (iff2 (embedA p) (embed1 (arithCode c p)))) (p) :
    IProv1 S (arithCode c p) ↔ IProv2 Z (embedA p) :=
  ⟨fun h => .mp (.mp .andElimR (d p)) (embProof a _ h), elimProof c b _⟩

variable {α β : Type} (P : PeanoStructure α) (Q : PeanoStructure β)

def hom : α → β := P.primRec Q.zero (fun _ => Q.succ)

lemma hz : hom P Q P.zero = Q.zero := P.primRec_zero _ _
lemma hs (x) : hom P Q (P.succ x) = Q.succ (hom P Q x) := P.primRec_succ _ _ _

lemma inv (x) : hom Q P (hom P Q x) = x := by
  induction x using P.ind
  · rw [hz, hz]
  · intro x ih; rw [hs, hs, ih]

lemma ha (x y) : hom P Q (P.add x y) = Q.add (hom P Q x) (hom P Q y) := by
  induction y using P.ind
  · rw [P.add_zero, hz, Q.add_zero]
  · intro y ih; rw [P.add_succ, hs, ih, hs, Q.add_succ]

lemma hm (x y) : hom P Q (P.mul x y) = Q.mul (hom P Q x) (hom P Q y) := by
  induction y using P.ind
  · rw [P.mul_zero, hz, Q.mul_zero]
  · intro y ih; rw [P.mul_succ, ha, ih, hs, Q.mul_succ]

lemma semantics (p ρ) : evalArith P.toArithStructure ρ p ↔
    evalArith Q.toArithStructure (fun n => hom P Q (ρ n)) p := by
  have inj : Function.Injective (hom P Q) := Function.LeftInverse.injective (inv P Q)
  have ext (x : α) (r : Nat → α) :
      (fun n => hom P Q (consEnv x r n)) = consEnv (hom P Q x) (fun n => hom P Q (r n)) := by
    funext n
    cases n <;> rfl
  induction p generalizing ρ with
  | eq => exact inj.eq_iff.symm
  | isZero => simp only [evalArith, ← hz P Q, inj.eq_iff]
  | isSucc => simp only [evalArith, ← hs P Q, inj.eq_iff]
  | isAdd => simp only [evalArith, ← ha P Q, inj.eq_iff]
  | isMul => simp only [evalArith, ← hm P Q, inj.eq_iff]
  | bot => rfl
  | imp _ _ a b | and _ _ a b | or _ _ a b => simp only [evalArith, a, b]
  | all p ih =>
    simp only [evalArith, ih, ext]
    constructor
    · intro h y
      simpa only [inv] using h (hom Q P y)
    · exact fun h x => h (hom P Q x)
  | ex p ih =>
    simp only [evalArith, ih, ext]
    constructor
    · rintro ⟨x, h⟩
      exact ⟨hom P Q x, h⟩
    · rintro ⟨y, h⟩
      exact ⟨hom Q P y, by rw [inv]; exact h⟩

def transport (e : Nat ≃ α) : PeanoStructure α where
  zero := e 0
  succ x := e (e.symm x + 1)
  add x y := e (e.symm x + e.symm y)
  mul x y := e (e.symm x * e.symm y)
  succ_ne_zero := by simp
  succ_inj := by simp
  add_zero := by simp
  add_succ := by simp [Nat.add_assoc]
  mul_zero := by simp
  mul_succ := by simp [Nat.mul_succ]
  ind := by
    intro R z s x
    obtain ⟨n, rfl⟩ := e.surjective x
    induction n with
    | zero => exact z
    | succ n ih => simpa using s _ ih
  primRec := fun z s x => Nat.rec z (fun n => s (e n)) (e.symm x)
  primRec_zero := by simp
  primRec_succ := by intros; simp

noncomputable def nums (f : Nat → HFTree) (hf : Function.Injective f) :
    PeanoStructure {t // ∃ n, f n = t} :=
  transport (Equiv.ofInjective f hf)

def depth : HFTree → Nat
  | .mk [] => 0
  | .mk (x :: _) => depth x + 1

lemma dv (n) : depth (vN n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [vN]
    cases h : vN n
    rw [h] at ih
    exact congrArg Nat.succ ih

lemma dz (n) : depth (zermelo n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

lemma shiftEval (p : ArithForm) (k : Nat) (r s : Nat → Nat)
    (h : ∀ i, r (shiftIdx 1 k i) = s i) :
    evalArith natPeano.toArithStructure r (shiftA 1 k p) ↔
    evalArith natPeano.toArithStructure s p := by
  induction p generalizing k r s <;>
    simp only [shiftA, evalArith, h]
  case imp a b => exact imp_congr (a _ _ _ h) (b _ _ _ h)
  case and a b => exact and_congr (a _ _ _ h) (b _ _ _ h)
  case or a b => exact or_congr (a _ _ _ h) (b _ _ _ h)
  all_goals
    first | apply forall_congr' | apply exists_congr
    intro x
    rename_i ih
    apply ih
    intro i
    cases i with
    | zero => rfl
    | succ i =>
      specialize h i
      simp only [shiftIdx, Nat.succ_lt_succ_iff] at h ⊢
      split_ifs at * <;> try exact h

lemma substEval (p : ArithForm) (k v : Nat) (r s : Nat → Nat)
    (h : ∀ i, r (substIdx k v i) = s i) :
    evalArith natPeano.toArithStructure r (substA k v p) ↔
    evalArith natPeano.toArithStructure s p := by
  induction p generalizing k v r s <;>
    simp only [substA, evalArith, h]
  case imp a b => exact imp_congr (a _ _ _ _ h) (b _ _ _ _ h)
  case and a b => exact and_congr (a _ _ _ _ h) (b _ _ _ _ h)
  case or a b => exact or_congr (a _ _ _ _ h) (b _ _ _ _ h)
  all_goals
    first | apply forall_congr' | apply exists_congr
    intro x
    rename_i ih
    apply ih
    intro i
    cases i with
    | zero => rfl
    | succ i =>
      specialize h i
      simp only [substIdx, Nat.succ_lt_succ_iff, Nat.succ_inj] at h ⊢
      split_ifs at * <;> try exact h
      cases i with
      | zero => omega
      | succ i => exact h

lemma sh (p x r) :
    evalArith natPeano.toArithStructure (consEnv x r) (shiftA 1 0 p) ↔
    evalArith natPeano.toArithStructure r p :=
  shiftEval p 0 _ _ (fun _ => rfl)

lemma su (p v r) :
    evalArith natPeano.toArithStructure r (substA 0 v p) ↔
    evalArith natPeano.toArithStructure (consEnv (r v) r) p :=
  substEval p 0 v _ _ (by intro i; cases i <;> rfl)

lemma sound (p) (hp : IProv HAStarAxioms p) : ∀ r, evalArith natPeano.toArithStructure r p := by
  induction hp with
  | ax h => exact h
  | mp _ _ a b => exact fun r => a r (b r)
  | allElim v => exact fun r h => (su _ v r).mpr (h (r v))
  | exIntro v => exact fun r h => ⟨r v, (su _ v r).mp h⟩
  | allIntro _ ih => exact fun r h x => ih (consEnv x r) ((sh _ x r).mpr h)
  | exElim _ ih =>
    intro r h
    obtain ⟨x, hx⟩ := h
    exact (sh _ x r).mp (ih _ hx)
  | k | s | efq | andIntro | andElimL | andElimR | orIntroL | orIntroR | orElim =>
    simp only [evalArith]
    tauto

lemma consistent : ¬ IProv HAStarAxioms .bot := fun h => sound _ h (fun _ => 0)

end OMA.Aux_mo_299149

open OMA.Aux_mo_299149

theorem OMA.solution : type_of% @OMA.S_mo_299149.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, sound, consistent, ?_⟩
  · intro c S Z b
    refine ⟨elimProof c b, ?_⟩
    intro p h
    have e : elimSort c (embed1 p) = p := by
      clear h
      induction p <;> simp [elimSort, embed1, *]
    exact e ▸ elimProof c b _ h
  · intro c T S Z a b d e p
    exact ⟨bridge c a b e p, (bridge c a b e p).trans (d p)⟩
  · intro c d S Z a b f g h p
    exact (bridge c a b g p).trans (bridge d a f h p).symm
  · intro α β P Q
    refine ⟨hom P Q, hom Q P, inv P Q, inv Q P, hz P Q, hs P Q, ha P Q, hm P Q,
      ?_, semantics P Q⟩
    intro h z s x
    induction x using P.ind
    · rw [z, hz]
    · intro x ih
      rw [s, hs, ih]
  · let V : PeanoStructure VNNum := nums vN (Function.LeftInverse.injective dv)
    let W : PeanoStructure ZermeloNum := nums zermelo (Function.LeftInverse.injective dz)
    exact ⟨V, W, hom V W, rfl, rfl, fun h => absurd (congrArg hfCard h)
      (show (2 : Nat) ≠ 1 by decide), semantics V W⟩
  · intro r
    exact ⟨false, true, false, rfl, rfl, rfl, rfl⟩
  · intro r
    simp [sentTwoEqZero, evalArith, consEnv, natPeano]
  · intro R step n
    exact Nat.strongRecOn n step
  · intro R step p
    obtain ⟨m, n⟩ := p
    induction m using Nat.strong_induction_on generalizing n with
    | h m ih =>
      induction n using Nat.strong_induction_on with
      | h n j =>
        apply step
        rintro ⟨a, b⟩ (ha | ⟨ha, hb⟩)
        · exact ih a ha b
        · change a = m at ha
          subst a
          exact j b hb
  · intro c S Z a b d e h
    exact consistent ((d _).mp ((bridge c a b e _).mp h))
