import OMAStatements.S_mo_251550
import Mathlib

open OMA.S_mo_251550

namespace OMA251550

lemma prefixAll_eq_true_iff (P : ℕ → Bool) (n : ℕ) :
    prefixAll P n = true ↔ ∀ m ≤ n, P m = true := by
  induction n with
  | zero =>
    constructor
    · intro h m hm; exact (Nat.eq_zero_of_le_zero hm) ▸ h
    · intro h; exact h 0 (le_refl 0)
  | succ n ih =>
    simp only [prefixAll, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ m hm
      rcases eq_or_lt_of_le hm with rfl | hlt
      · exact h2
      · exact h1 m (by omega)
    · intro h
      exact ⟨fun m hm => h m (by omega), h (n + 1) (le_refl _)⟩

lemma prefixAll_primrec {P : ℕ → Bool} (hP : Primrec P) : Primrec (prefixAll P) := by
  have hrec : Primrec (fun n : ℕ => Nat.rec (motive := fun _ => Bool) (P 0)
      (fun k acc => acc && P (k + 1)) n) :=
    Primrec.nat_rec' (f := id) (g := fun _ => P 0) (h := fun _ p => p.2 && P (p.1 + 1))
      Primrec.id (Primrec.const (P 0))
      (Primrec.and.comp (Primrec.snd.comp Primrec.snd)
        (hP.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))))
  have heq : prefixAll P = fun n : ℕ => Nat.rec (motive := fun _ => Bool) (P 0)
      (fun k acc => acc && P (k + 1)) n := by
    funext n
    induction n with
    | zero => rfl
    | succ n ih => dsimp [prefixAll]; rw [ih]
  rwa [heq]

lemma prefixAll_anti (P : ℕ → Bool) {m n : ℕ} (hmn : m ≤ n) (hn : prefixAll P n = true) :
    prefixAll P m = true :=
  (prefixAll_eq_true_iff P m).mpr fun k hk =>
    (prefixAll_eq_true_iff P n).mp hn k (le_trans hk hmn)

lemma soundness (T : Set OrdSent) (φ : OrdSent) (hT : ∀ ψ ∈ T, holdsN ψ)
    (hD : Derives T φ) : holdsN φ := by
  induction hD with
  | ax h => exact hT _ h
  | exfalso _ ih => exact False.elim ih
  | @ti_pullback r₁ r₂ P f g inRange _ _ _ hmem hleft hord hinit _ ih =>
    intro hstep
    have hQ_step : ∀ y : ℕ,
        (∀ z : ℕ, r₂ z y → (if inRange z then P (g z) else true) = true) →
        (if inRange y then P (g y) else true) = true := by
      intro y hy
      by_cases hr : inRange y = true
      · rw [if_pos hr]
        obtain ⟨x, rfl⟩ := (hmem y).mp hr
        rw [hleft x]
        apply hstep x
        intro w hw
        have hz : inRange (f w) = true := (hmem (f w)).mpr ⟨w, rfl⟩
        have hres := hy (f w) ((hord w x).mp hw)
        rwa [if_pos hz, hleft w] at hres
      · rw [if_neg hr]
    have hall := ih hQ_step
    intro x
    have hx := hall (f x)
    dsimp only at hx
    have hfx : inRange (f x) = true := (hmem (f x)).mpr ⟨x, rfl⟩
    rwa [if_pos hfx, hleft x] at hx
  | @twisted_pi01 P _ _ ih =>
    intro n
    have hstep : ∀ x : ℕ,
        (∀ y : ℕ, twistedOmegaSucc P y x →
          (match y with | 0 => true | k + 1 => prefixAll P k) = true) →
        (match x with | 0 => true | k + 1 => prefixAll P k) = true := by
      intro x hx
      cases x with
      | zero => rfl
      | succ k =>
        change prefixAll P k = true
        by_contra hfalse
        have hkf : prefixAll P k = false := Bool.eq_false_iff.mpr hfalse
        have hk1f : prefixAll P (k + 1) = false := by
          simp [prefixAll, hkf]
        have hrel : twistedOmegaSucc P (k + 2) (k + 1) := by
          simp only [twistedOmegaSucc, hk1f, hkf, Bool.false_eq_true, ↓reduceIte]
          omega
        have := hx (k + 2) hrel
        change prefixAll P (k + 1) = true at this
        rw [hk1f] at this
        cases this
    have hall := ih hstep (n + 1)
    change prefixAll P n = true at hall
    exact (prefixAll_eq_true_iff P n).mp hall n (le_refl n)

lemma consistency (Base : Set OrdSent) (r : ℕ → ℕ → Prop)
    (hBase : ∀ ψ ∈ Base, holdsN ψ) (hwf : WellFounded r) :
    ¬ Derives (F Base r) .falsum := by
  intro hD
  apply soundness (F Base r) .falsum _ hD
  rintro ψ (hB | ⟨P, _, rfl⟩)
  · exact hBase ψ hB
  · intro hstep x
    exact hwf.induction x fun y ih => hstep y ih

lemma monotonicity (Base : Set OrdSent) (r₁ r₂ : ℕ → ℕ → Prop) (f g : ℕ → ℕ) (inRange : ℕ → Bool)
    (hg : Primrec g) (hR : Primrec inRange)
    (hmem : ∀ y : ℕ, inRange y = true ↔ ∃ x : ℕ, f x = y)
    (hleft : ∀ x : ℕ, g (f x) = x)
    (hord : ∀ x y : ℕ, r₁ x y ↔ r₂ (f x) (f y))
    (hinit : ∀ x y : ℕ, r₂ y (f x) → ∃ z : ℕ, f z = y)
    (φ : OrdSent) (hD : Derives (F Base r₁) φ) :
    Derives (F Base r₂) φ := by
  induction hD with
  | ax h =>
    rcases h with hB | ⟨P, hP, rfl⟩
    · exact Derives.ax (Or.inl hB)
    · have hQ_prim : Primrec (fun y : ℕ => if inRange y then P (g y) else true) :=
        (Primrec.cond hR (hP.comp hg) (Primrec.const true)).of_eq fun y => by
          cases inRange y <;> rfl
      exact Derives.ti_pullback f g inRange hP hg hR hmem hleft hord hinit
        (Derives.ax (Or.inr ⟨_, hQ_prim, rfl⟩))
  | exfalso _ ih => exact Derives.exfalso ih
  | ti_pullback f' g' inR' hP' hg' hR' hm' hl' ho' hi' _ ih =>
    exact Derives.ti_pullback f' g' inR' hP' hg' hR' hm' hl' ho' hi' ih
  | twisted_pi01 hP' _ ih =>
    exact Derives.twisted_pi01 hP' ih

lemma omega_to_omegaSucc (Base : Set OrdSent) (φ : OrdSent)
    (hD : Derives (F Base ordOmega) φ) : Derives (F Base ordOmegaSucc) φ := by
  have hR : Primrec (fun y : ℕ => decide (y ≠ 0)) :=
    (Primrec.not.comp (Primrec.beq.comp Primrec.id (Primrec.const 0))).of_eq fun y => by
      cases y <;> rfl
  refine monotonicity Base ordOmega ordOmegaSucc Nat.succ Nat.pred (fun y => decide (y ≠ 0))
    Primrec.pred hR
    ?_ (fun _ => rfl) (fun _ _ => Iff.rfl) ?_ φ hD
  · intro y
    cases y with
    | zero => simp
    | succ x => simp
  · intro x y hy
    cases y with
    | zero => exact absurd hy id
    | succ z => exact ⟨z, rfl⟩

lemma twisted_props (Base : Set OrdSent) (P : ℕ → Bool) (hP : Primrec P) :
    (∀ a : ℕ, ¬ twistedOmegaSucc P a a) ∧
    (∀ a b c : ℕ, twistedOmegaSucc P a b → twistedOmegaSucc P b c → twistedOmegaSucc P a c) ∧
    (∀ a b : ℕ, a ≠ b → twistedOmegaSucc P a b ∨ twistedOmegaSucc P b a) ∧
    Derives (F Base (twistedOmegaSucc P)) (.pi01 P) ∧
    ((∀ n : ℕ, P n = true) → WellFounded (twistedOmegaSucc P) ∧
      ∀ a b : ℕ, twistedOmegaSucc P a b ↔ ordOmegaSucc a b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a
    cases a with
    | zero => simp [twistedOmegaSucc]
    | succ m =>
      dsimp [twistedOmegaSucc]
      cases h : prefixAll P m <;> simp
  · intro a b c hab hbc
    cases a with
    | zero => cases hab
    | succ m =>
      cases b with
      | zero => cases hbc
      | succ n =>
        cases c with
        | zero => trivial
        | succ k =>
          dsimp [twistedOmegaSucc] at hab hbc ⊢
          cases hm : prefixAll P m <;> cases hn : prefixAll P n <;> cases hk : prefixAll P k <;>
            simp [hm, hn, hk] at hab hbc ⊢ <;> omega
  · intro a b hne
    cases a with
    | zero =>
      cases b with
      | zero => exact absurd rfl hne
      | succ n => right; trivial
    | succ m =>
      cases b with
      | zero => left; trivial
      | succ n =>
        have hmn : m ≠ n := fun h => hne (congrArg Nat.succ h)
        dsimp [twistedOmegaSucc]
        cases hm : prefixAll P m <;> cases hn : prefixAll P n <;> simp <;> omega
  · let Q : ℕ → Bool := fun x => match x with | 0 => true | n + 1 => prefixAll P n
    have hQ_prim : Primrec Q := by
      have h1 : Primrec (fun x : ℕ => if x == 0 then true else prefixAll P (x - 1)) :=
        (Primrec.cond (Primrec.beq.comp Primrec.id (Primrec.const 0)) (Primrec.const true)
          ((prefixAll_primrec hP).comp Primrec.pred)).of_eq fun x => by
            cases x <;> rfl
      have heq : Q = fun x : ℕ => if x == 0 then true else prefixAll P (x - 1) := by
        funext x; cases x <;> rfl
      rwa [heq]
    exact Derives.twisted_pi01 hP (Derives.ax (Or.inr ⟨Q, hQ_prim, rfl⟩))
  · intro htrue
    have hall : ∀ n : ℕ, prefixAll P n = true := fun n =>
      (prefixAll_eq_true_iff P n).mpr fun m _ => htrue m
    have heq : ∀ a b : ℕ, twistedOmegaSucc P a b ↔ ordOmegaSucc a b := by
      intro a b
      cases a with
      | zero => simp [twistedOmegaSucc, ordOmegaSucc]
      | succ m =>
        cases b with
        | zero => simp [twistedOmegaSucc, ordOmegaSucc]
        | succ n => simp [twistedOmegaSucc, ordOmegaSucc, hall m, hall n]
    refine ⟨?_, heq⟩
    have hwf_os : WellFounded ordOmegaSucc := by
      refine ⟨fun x => ?_⟩
      cases x with
      | zero =>
        refine Acc.intro 0 fun y hy => ?_
        cases y with
        | zero => cases hy
        | succ m =>
          induction m using Nat.strong_induction_on with
          | h m ih =>
            refine Acc.intro (m + 1) fun z hz => ?_
            cases z with
            | zero => cases hz
            | succ k => exact ih k hz trivial
      | succ m =>
        induction m using Nat.strong_induction_on with
        | h m ih =>
          refine Acc.intro (m + 1) fun z hz => ?_
          cases z with
          | zero => cases hz
          | succ k => exact ih k hz
    exact Subrelation.wf (fun {a b} h => (heq a b).mp h) hwf_os

end OMA251550

theorem OMA.solution : type_of% @OMA.S_mo_251550.main :=
  ⟨OMA251550.soundness,
   OMA251550.consistency,
   fun _ _ P hP => Derives.ax (Or.inr ⟨P, hP, rfl⟩),
   OMA251550.monotonicity,
   OMA251550.omega_to_omegaSucc,
   OMA251550.twisted_props⟩
