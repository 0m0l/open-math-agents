import OMAStatements.S_mo_354087
import Mathlib

-- Problem: mo-354087
-- Upstream: https://mathoverflow.net/questions/354087
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_354087
open OMA.S_mo_354087

theorem renSat (M : Struct) (φ : InfFormula) (ρ : Nat → M.Dom) (s : Nat → Nat) :
    Sat M ρ (renInf s φ) ↔ Sat M (ρ ∘ s) φ := by
  induction φ generalizing ρ s <;> simp only [renInf, Sat, Function.comp_apply, *]
  · apply forall_congr'
    intro a
    have e : consEnv a ρ ∘ liftRen s = consEnv a (ρ ∘ s) := by
      funext i
      cases i <;> rfl
    rw [e]

theorem sound (A) (φ) (h : Provable A φ) : Valid φ := by
  induction h <;> intro M ρ <;> try simp only [infNeg, Sat]
  case axK => exact fun a _ => a
  case axS => exact fun a b c => a c (b c)
  case axDNE => exact Classical.byContradiction
  case axEqSymm => exact Eq.symm
  case axEqTrans => exact Eq.trans
  case axEqMemL => intro e; rw [e]; exact id
  case axEqMemR => intro e; rw [e]; exact id
  case axAllInst φ v _ _ =>
    intro h
    unfold subst0Inf
    rw [renSat]
    convert h (ρ v) using 2
    funext i
    cases i <;> rfl
  case axBigConjElim f n _ _ => exact fun h => h n
  case mp _ _ ih jh => have t := ih M ρ; rw [Sat] at t; exact t (jh M ρ)
  case allIntro ψ φ _ _ _ ih =>
    intro h a
    have t := ih M (consEnv a ρ)
    rw [Sat, liftInf, renSat] at t
    exact t h
  case bigConjIntro _ _ _ ih =>
    intro h n
    have t := ih n M ρ
    rw [Sat] at t
    exact t h

theorem witness (A) (φ) : Provable A φ ↔ ∃ p, ProofChecks A p φ := by
  constructor
  · intro h
    induction h with
    | @axK i j a b => exact ⟨.axK i j, by rw [ProofChecks]; exact ⟨a, b, rfl⟩⟩
    | @axS i j k a b c => exact ⟨.axS i j k, by rw [ProofChecks]; exact ⟨a, b, c, rfl⟩⟩
    | @axDNE i a => exact ⟨.axDNE i, by rw [ProofChecks]; exact ⟨a, rfl⟩⟩
    | @axEqRefl i a => exact ⟨.axEqRefl i, by rw [ProofChecks]; exact ⟨a, rfl⟩⟩
    | @axEqSymm i j a b => exact ⟨.axEqSymm i j, by rw [ProofChecks]; exact ⟨a, b, rfl⟩⟩
    | @axEqTrans i j k a b c => exact ⟨.axEqTrans i j k, by rw [ProofChecks]; exact ⟨a, b, c, rfl⟩⟩
    | @axEqMemL i j k a b c => exact ⟨.axEqMemL i j k, by rw [ProofChecks]; exact ⟨a, b, c, rfl⟩⟩
    | @axEqMemR i j k a b c => exact ⟨.axEqMemR i j k, by rw [ProofChecks]; exact ⟨a, b, c, rfl⟩⟩
    | @axAllInst i j a b => exact ⟨.axAllInst i j, by rw [ProofChecks]; exact ⟨a, b, rfl⟩⟩
    | @axBigConjElim i j a b => exact ⟨.axBigConjElim i j, by rw [ProofChecks]; exact ⟨a, b, rfl⟩⟩
    | @mp φ ψ _ _ ih jh =>
      obtain ⟨p,hp⟩ := ih
      obtain ⟨q,hq⟩ := jh
      exact ⟨.mp φ ψ p q, by rw [ProofChecks]; exact ⟨rfl,hp,hq⟩⟩
    | @allIntro ψ φ a b _ ih =>
      obtain ⟨p,hp⟩ := ih
      exact ⟨.allIntro ψ φ p, by rw [ProofChecks]; exact ⟨a,b,rfl,hp⟩⟩
    | @bigConjIntro ψ f a b _ ih =>
      choose ps hp using ih
      exact ⟨.bigConjIntro ψ f ps, by rw [ProofChecks]; exact ⟨a,b,rfl,hp⟩⟩
  · rintro ⟨p,h⟩
    induction p generalizing φ <;> rw [ProofChecks] at h
    · obtain ⟨a,b,rfl⟩ := h; exact .axK a b
    · obtain ⟨a,b,c,rfl⟩ := h; exact .axS a b c
    · obtain ⟨a,rfl⟩ := h; exact .axDNE a
    · obtain ⟨a,rfl⟩ := h; exact .axEqRefl _ a
    · obtain ⟨a,b,rfl⟩ := h; exact .axEqSymm _ _ a b
    · obtain ⟨a,b,c,rfl⟩ := h; exact .axEqTrans _ _ _ a b c
    · obtain ⟨a,b,c,rfl⟩ := h; exact .axEqMemL _ _ _ a b c
    · obtain ⟨a,b,c,rfl⟩ := h; exact .axEqMemR _ _ _ a b c
    · obtain ⟨a,b,rfl⟩ := h; exact .axAllInst _ a b
    · rename_i f n
      obtain ⟨a,b,rfl⟩ := h; exact .axBigConjElim n a b
    · rename_i ih jh
      obtain ⟨rfl,a,b⟩ := h; exact .mp (ih _ a) (jh _ b)
    · rename_i ih
      obtain ⟨a,b,rfl,c⟩ := h; exact .allIntro a b (ih _ c)
    · rename_i ih
      obtain ⟨a,b,rfl,c⟩ := h; exact .bigConjIntro a b (fun n => ih n _ (c n))

def renameF (s : Nat → Nat) : FOFormula → FOFormula
  | .eq i j => .eq (s i) (s j)
  | .mem i j => .mem (s i) (s j)
  | .bot => .bot
  | .imp p q => .imp (renameF s p) (renameF s q)
  | .all p => .all (renameF (liftRen s) p)

theorem renF (M : Struct) (φ : FOFormula) (ρ : Nat → M.Dom) (s : Nat → Nat) :
    FOSat M ρ (renameF s φ) ↔ FOSat M (ρ ∘ s) φ := by
  induction φ generalizing ρ s <;> simp only [renameF, FOSat, Function.comp_apply, *]
  apply forall_congr'
  intro a
  have e : consEnv a ρ ∘ liftRen s = consEnv a (ρ ∘ s) := by
    funext i
    cases i <;> rfl
  rw [e]

theorem agree {M : Struct} {φ : FOFormula} {k} (h : FOClosedAt k φ)
    (ρ τ : Nat → M.Dom) (e : ∀ i, i < k → ρ i = τ i) :
    FOSat M ρ φ ↔ FOSat M τ φ := by
  induction φ generalizing k ρ τ <;> rw [FOClosedAt] at h <;> simp only [FOSat]
  · rw [e _ h.1, e _ h.2]
  · rw [e _ h.1, e _ h.2]
  · rename_i ih jh
    exact imp_congr (ih h.1 _ _ e) (jh h.2 _ _ e)
  · rename_i ih
    apply forall_congr'
    intro a
    apply ih h
    rintro (_|i) hi
    · rfl
    · exact e i (Nat.lt_of_succ_lt_succ hi)

variable {M N : Struct}

theorem domain (I : Interp M N) (a : M.Dom) (ρ : Nat → M.Dom) :
    FOSat M (consEnv a ρ) I.domF ↔ ∃ x, I.map x = a := by
  rw [I.dom_spec]
  apply agree I.dom_closed
  intro i hi
  have : i = 0 := by omega
  subst i
  rfl

def translate (I : Interp M N) : FOFormula → FOFormula
  | .eq i j => .eq i j
  | .mem i j => renameF (consEnv i (fun _ => j)) I.relF
  | .bot => .bot
  | .imp p q => .imp (translate I p) (translate I q)
  | .all p => .all (.imp I.domF (translate I p))

theorem transfer (I : Interp M N) (φ : FOFormula) (ρ : Nat → N.Dom) :
    FOSat M (I.map ∘ ρ) (translate I φ) ↔ FOSat N ρ φ := by
  induction φ generalizing ρ <;> simp only [translate, FOSat, Function.comp_apply, *]
  · exact ⟨I.map_inj _ _, congrArg I.map⟩
  · rw [renF, I.rel_spec]
    apply agree I.rel_closed
    intro i hi
    interval_cases i <;> rfl
  · rename_i p ih
    have e (x : N.Dom) : consEnv (I.map x) (I.map ∘ ρ) = I.map ∘ consEnv x ρ := by
      funext i
      cases i <;> rfl
    constructor
    · intro h x
      rw [← ih, ← e]
      exact h _ ((domain I _ _).mpr ⟨x,rfl⟩)
    · intro h a ha
      obtain ⟨x,rfl⟩ := (domain I _ _).mp ha
      rw [e, ih]
      exact h x

theorem imageDef (I : Interp M N) (S : N.Dom → Prop) (h : IsDefinable N S) :
    IsDefinable M (fun a => ∃ x, I.map x = a ∧ S x) := by
  obtain ⟨φ,p,hp⟩ := h
  refine ⟨.imp (.imp I.domF (.imp (translate I φ) .bot)) .bot, I.map ∘ p, ?_⟩
  intro a
  simp only [FOSat, domain I]
  have e (x : N.Dom) : consEnv (I.map x) (I.map ∘ p) = I.map ∘ consEnv x p := by
    funext i
    cases i <;> rfl
  constructor
  · rintro ⟨x,rfl,hx⟩ hn
    apply hn ⟨x,rfl⟩
    rw [e, transfer, ← hp]
    exact hx
  · intro hn
    by_contra ht
    apply hn
    rintro ⟨x,rfl⟩ hx
    rw [e, transfer, ← hp] at hx
    exact ht ⟨x,rfl,hx⟩

theorem obstruction (D : DiagSystem M) (g : FOFormula → M.Dom)
    (f v : FOFormula) (p q : Nat → M.Dom)
    (hf : ∀ σ y, y = g σ ↔ FOSat M (consEnv (D.code σ) (consEnv y p)) f)
    (hv : ∀ σ, FOSat M (fun _ => M.d₀) σ ↔ FOSat M (consEnv (g σ) q) v) : False := by
  let r : Nat → M.Dom := fun i => if i % 2 = 0 then p (i / 2) else q (i / 2)
  let s := consEnv 1 (consEnv 0 (fun i => 2*i+2))
  let t := consEnv 0 (fun i => 2*i+3)
  obtain ⟨σ,h⟩ := D.diag (.all (.imp (renameF s f) (.imp (renameF t v) .bot))) r
  have es (y : M.Dom) : consEnv y (consEnv (D.code σ) r) ∘ s = consEnv (D.code σ) (consEnv y p) := by
    funext i
    match i with
    | 0 | 1 => rfl
    | i+2 =>
      change r (2*i) = p i
      unfold r
      rw [if_pos (by omega), show 2*i/2 = i by omega]
  have et (y : M.Dom) : consEnv y (consEnv (D.code σ) r) ∘ t = consEnv y q := by
    funext i
    cases i with
    | zero => rfl
    | succ i =>
      change r (2*i+1) = q i
      unfold r
      rw [if_neg (by omega), show (2*i+1)/2 = i by omega]
  rw [hv] at h
  simp only [FOSat, renF, es, et, ← hf] at h
  apply iff_not_self (a := FOSat M (consEnv (g σ) q) v)
  simp at h

theorem boolDef (S : boolStruct.Dom → Prop) : IsDefinable boolStruct S := by
  change Bool → Prop at S
  by_cases a : S false <;> by_cases b : S true
  · refine ⟨.eq 0 0, fun _ => false, ?_⟩
    change ∀ x : Bool, _
    intro x; cases x <;> simp [FOSat, a, b]
  · refine ⟨.eq 0 1, fun _ => false, ?_⟩
    change ∀ x : Bool, _
    intro x; cases x <;> simp [FOSat, consEnv, boolStruct, a, b]
  · refine ⟨.eq 0 1, fun _ => true, ?_⟩
    change ∀ x : Bool, _
    intro x; cases x <;> simp [FOSat, consEnv, boolStruct, a, b]
  · refine ⟨.bot, fun _ => false, ?_⟩
    change ∀ x : Bool, _
    intro x; cases x <;> simp [FOSat, a, b]

end OMA.Aux_mo_354087

open OMA.S_mo_354087 OMA.Aux_mo_354087

theorem OMA.solution : type_of% @OMA.S_mo_354087.main := by
  refine ⟨sound, witness, ?_, fun _ _ => imageDef, ?_, boolDef⟩
  · rintro I Fs hc φ ⟨i,hi⟩
    constructor
    · intro h
      obtain ⟨p,hp⟩ := (witness _ _).mp ((hc i φ hi).mp h)
      exact ⟨i,p,hi,hp⟩
    · rintro ⟨j,p,_,hp⟩
      exact sound _ _ ((witness _ _).mpr ⟨p,hp⟩)
  · rintro M D A c τ inj ha he ⟨f,p,hf⟩ ⟨v,q,hv⟩
    apply obstruction D (fun σ => c (.imp τ (embedFO σ))) f v p q hf
    intro σ
    rw [← hv, he]
    constructor
    · exact fun h => ⟨_,ha σ,rfl,h⟩
    · rintro ⟨φ,_,e,h⟩
      exact inj _ _ e ▸ h
