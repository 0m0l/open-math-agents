import OMAStatements.S_mo_388610
import Mathlib
-- Credit: @pankajarm

namespace OMA.P388610
open OMA.S_mo_388610

/-! ## Cantor pairing -/

def triS : Nat → Nat → Nat
  | _, 0 => 0
  | k, d + 1 => (k + 1) + triS (k + 1) d

theorem triS_spec (d : Nat) : ∀ k, 2 * triS k d + k * (k + 1) = (k + d) * (k + d + 1) := by
  induction d with
  | zero => intro k; simp [triS]
  | succ d ih =>
    intro k
    have := ih (k + 1)
    simp only [triS]
    have e1 : k + 1 + d = k + (d + 1) := by omega
    rw [e1] at this
    nlinarith

theorem unpairAux_spec (d : Nat) : ∀ k b, b ≤ k + d →
    unpairAux (triS k d + b) k = (k + d - b, b) := by
  induction d with
  | zero =>
    intro k b hb
    rw [unpairAux]
    simp only [triS, Nat.zero_add]
    rw [dif_pos (by omega)]
    simp
  | succ d ih =>
    intro k b hb
    have e0 : triS k (d + 1) + b = (triS (k + 1) d + b) + (k + 1) := by
      simp only [triS]; omega
    rw [e0, unpairAux, dif_neg (by omega)]
    simp only [Nat.add_sub_cancel]
    rw [ih (k + 1) b (by omega)]
    congr 1
    omega

theorem pairNat_eq (a b : Nat) : pairNat a b = triS 0 (a + b) + b := by
  have h := triS_spec (a + b) 0
  simp only [Nat.zero_add, Nat.zero_mul, Nat.add_zero] at h
  unfold pairNat
  rw [← h]
  omega

theorem unpair_pair (a b : Nat) : unpairNat (pairNat a b) = (a, b) := by
  unfold unpairNat
  rw [pairNat_eq, unpairAux_spec (a + b) 0 b (by omega)]
  congr 1
  omega

theorem le_pair_left (a b : Nat) : a ≤ pairNat a b := by
  rw [pairNat_eq]
  have h := triS_spec (a + b) 0
  simp only [Nat.zero_add, Nat.zero_mul, Nat.add_zero] at h
  have : 2 * (a + b) ≤ (a + b) * (a + b + 1) := by
    rcases Nat.eq_zero_or_pos (a + b) with h0 | h0
    · simp [h0]
    · nlinarith
  omega

theorem le_pair_right (a b : Nat) : b ≤ pairNat a b := by
  rw [pairNat_eq]; omega

/-! ## Decoding -/

theorem decodeTermFuel_enc (t : ArithTerm) : ∀ f, encodeTerm t < f →
    decodeTermFuel f (encodeTerm t) = some t := by
  induction t with
  | var i =>
    intro f hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [decodeTermFuel, encodeTerm]
    have h1 : (8 * i + 1 - 1) % 8 = 0 := by omega
    have h2 : (8 * i + 1 - 1) / 8 = i := by omega
    simp [h1, h2]
  | zero =>
    intro f hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp [encodeTerm] at hf; omega⟩
    simp [decodeTermFuel, encodeTerm]
  | succ t ih =>
    intro f hf
    simp only [encodeTerm] at hf ⊢
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [decodeTermFuel]
    have h1 : (8 * encodeTerm t + 2) % 8 = 2 := by omega
    have h2 : (8 * encodeTerm t + 2) / 8 = encodeTerm t := by omega
    simp [h1, h2, ih f (by omega)]
  | add t u iht ihu =>
    intro f hf
    simp only [encodeTerm] at hf ⊢
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [decodeTermFuel]
    have h1 : (8 * pairNat (encodeTerm t) (encodeTerm u) + 3) % 8 = 3 := by omega
    have h2 : (8 * pairNat (encodeTerm t) (encodeTerm u) + 3) / 8 =
      pairNat (encodeTerm t) (encodeTerm u) := by omega
    have l1 := le_pair_left (encodeTerm t) (encodeTerm u)
    have l2 := le_pair_right (encodeTerm t) (encodeTerm u)
    simp [h1, h2, unpair_pair, iht f (by omega), ihu f (by omega)]
  | mul t u iht ihu =>
    intro f hf
    simp only [encodeTerm] at hf ⊢
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [decodeTermFuel]
    have h1 : (8 * pairNat (encodeTerm t) (encodeTerm u) + 4) % 8 = 4 := by omega
    have h2 : (8 * pairNat (encodeTerm t) (encodeTerm u) + 4) / 8 =
      pairNat (encodeTerm t) (encodeTerm u) := by omega
    have l1 := le_pair_left (encodeTerm t) (encodeTerm u)
    have l2 := le_pair_right (encodeTerm t) (encodeTerm u)
    simp [h1, h2, unpair_pair, iht f (by omega), ihu f (by omega)]
  | diag t ih =>
    intro f hf
    simp only [encodeTerm] at hf ⊢
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [decodeTermFuel]
    have h1 : (8 * encodeTerm t + 5) % 8 = 5 := by omega
    have h2 : (8 * encodeTerm t + 5) / 8 = encodeTerm t := by omega
    simp [h1, h2, ih f (by omega)]

theorem decodeTerm_enc (t : ArithTerm) : decodeTerm (encodeTerm t) = some t :=
  decodeTermFuel_enc t _ (by omega)

theorem decodeFormFuel_enc (φ : FormT) : ∀ f, encodeForm φ < f →
    decodeFormFuel f (encodeForm φ) = some φ := by
  induction φ with
  | eq t u =>
    intro f hf
    simp only [encodeForm] at hf ⊢
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [decodeFormFuel]
    have h1 : (8 * pairNat (encodeTerm t) (encodeTerm u) + 1 - 1) % 8 = 0 := by omega
    have h2 : (8 * pairNat (encodeTerm t) (encodeTerm u) + 1 - 1) / 8 =
      pairNat (encodeTerm t) (encodeTerm u) := by omega
    simp [h1, h2, unpair_pair, decodeTerm_enc]
  | truth t =>
    intro f hf
    simp only [encodeForm] at hf ⊢
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [decodeFormFuel]
    have h1 : (8 * encodeTerm t + 1) % 8 = 1 := by omega
    have h2 : (8 * encodeTerm t + 1) / 8 = encodeTerm t := by omega
    simp [h1, h2, decodeTerm_enc]
  | bot =>
    intro f hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp [encodeForm] at hf; omega⟩
    simp [decodeFormFuel, encodeForm]
  | imp a b iha ihb =>
    intro f hf
    simp only [encodeForm] at hf ⊢
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [decodeFormFuel]
    have h1 : (8 * pairNat (encodeForm a) (encodeForm b) + 3) % 8 = 3 := by omega
    have h2 : (8 * pairNat (encodeForm a) (encodeForm b) + 3) / 8 =
      pairNat (encodeForm a) (encodeForm b) := by omega
    have l1 := le_pair_left (encodeForm a) (encodeForm b)
    have l2 := le_pair_right (encodeForm a) (encodeForm b)
    simp [h1, h2, unpair_pair, iha f (by omega), ihb f (by omega)]
  | and a b iha ihb =>
    intro f hf
    simp only [encodeForm] at hf ⊢
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [decodeFormFuel]
    have h1 : (8 * pairNat (encodeForm a) (encodeForm b) + 4) % 8 = 4 := by omega
    have h2 : (8 * pairNat (encodeForm a) (encodeForm b) + 4) / 8 =
      pairNat (encodeForm a) (encodeForm b) := by omega
    have l1 := le_pair_left (encodeForm a) (encodeForm b)
    have l2 := le_pair_right (encodeForm a) (encodeForm b)
    simp [h1, h2, unpair_pair, iha f (by omega), ihb f (by omega)]
  | or a b iha ihb =>
    intro f hf
    simp only [encodeForm] at hf ⊢
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [decodeFormFuel]
    have h1 : (8 * pairNat (encodeForm a) (encodeForm b) + 5) % 8 = 5 := by omega
    have h2 : (8 * pairNat (encodeForm a) (encodeForm b) + 5) / 8 =
      pairNat (encodeForm a) (encodeForm b) := by omega
    have l1 := le_pair_left (encodeForm a) (encodeForm b)
    have l2 := le_pair_right (encodeForm a) (encodeForm b)
    simp [h1, h2, unpair_pair, iha f (by omega), ihb f (by omega)]
  | all a ih =>
    intro f hf
    simp only [encodeForm] at hf ⊢
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [decodeFormFuel]
    have h1 : (8 * encodeForm a + 6) % 8 = 6 := by omega
    have h2 : (8 * encodeForm a + 6) / 8 = encodeForm a := by omega
    simp [h1, h2, ih f (by omega)]

theorem decodeForm_enc (φ : FormT) : decodeForm (encodeForm φ) = some φ :=
  decodeFormFuel_enc φ _ (by omega)

theorem encodeForm_inj {φ ψ : FormT} (h : encodeForm φ = encodeForm ψ) : φ = ψ := by
  have h1 := decodeForm_enc φ
  rw [h, decodeForm_enc] at h1
  exact (Option.some.inj h1).symm

end OMA.P388610
namespace OMA.P388610
open OMA.S_mo_388610

/-! ## Semantics of substitution -/

def insEnv {α : Type} (k : Nat) (v : α) (ρ : Nat → α) : Nat → α :=
  fun i => if i = k then v else if i < k then ρ i else ρ (i - 1)

theorem insEnv_zero {α : Type} (v : α) (ρ : Nat → α) : insEnv 0 v ρ = extendEnv ρ v := by
  funext i
  cases i with
  | zero => simp [insEnv, extendEnv]
  | succ i => simp [insEnv, extendEnv]

theorem extend_insEnv {α : Type} (k : Nat) (v a : α) (ρ : Nat → α) :
    extendEnv (insEnv k v ρ) a = insEnv (k + 1) v (extendEnv ρ a) := by
  funext i
  cases i with
  | zero => simp [insEnv, extendEnv]
  | succ i =>
    simp only [insEnv, extendEnv, Nat.add_right_cancel_iff, Nat.add_lt_add_iff_right]
    by_cases h1 : i = k
    · simp [h1]
    · by_cases h2 : i < k
      · simp [h1, h2]
      · simp only [h1, h2, if_false]
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        simp [extendEnv]

theorem eval_lift (M : Model) (t : ArithTerm) : ∀ (ρ : Nat → M.Dom),
    evalTerm M ρ (liftTerm 0 t) = evalTerm M (fun i => ρ (i + 1)) t := by
  induction t with
  | var i => intro ρ; simp [liftTerm, evalTerm]
  | zero => intro ρ; rfl
  | succ t ih => intro ρ; simp [liftTerm, evalTerm, ih]
  | add t u iht ihu => intro ρ; simp [liftTerm, evalTerm, iht, ihu]
  | mul t u iht ihu => intro ρ; simp [liftTerm, evalTerm, iht, ihu]
  | diag t ih => intro ρ; simp [liftTerm, evalTerm, ih]

theorem eval_lift_extend (M : Model) (t : ArithTerm) (ρ : Nat → M.Dom) (a : M.Dom) :
    evalTerm M (extendEnv ρ a) (liftTerm 0 t) = evalTerm M ρ t := by
  rw [eval_lift]; rfl

theorem eval_subst (M : Model) (s t : ArithTerm) : ∀ (k : Nat) (ρ : Nat → M.Dom),
    evalTerm M ρ (substTerm k s t) = evalTerm M (insEnv k (evalTerm M ρ s) ρ) t := by
  induction t with
  | var i =>
    intro k ρ
    simp only [substTerm, evalTerm, insEnv]
    by_cases h1 : i = k
    · simp [h1]
    · by_cases h2 : i < k
      · simp [h1, h2, evalTerm]
      · simp [h1, h2, evalTerm]
  | zero => intro k ρ; rfl
  | succ t ih => intro k ρ; simp [substTerm, evalTerm, ih]
  | add t u iht ihu => intro k ρ; simp [substTerm, evalTerm, iht, ihu]
  | mul t u iht ihu => intro k ρ; simp [substTerm, evalTerm, iht, ihu]
  | diag t ih => intro k ρ; simp [substTerm, evalTerm, ih]

theorem sat_subst (M : Model) (Tr : M.Dom → Prop) (φ : FormT) : ∀ (k : Nat) (s : ArithTerm)
    (ρ : Nat → M.Dom),
    SatT M Tr ρ (substForm k s φ) ↔ SatT M Tr (insEnv k (evalTerm M ρ s) ρ) φ := by
  induction φ with
  | eq t u => intro k s ρ; simp [substForm, SatT, eval_subst]
  | truth t => intro k s ρ; simp [substForm, SatT, eval_subst]
  | bot => intro k s ρ; simp [substForm, SatT]
  | imp a b iha ihb => intro k s ρ; simp [substForm, SatT, iha, ihb]
  | and a b iha ihb => intro k s ρ; simp [substForm, SatT, iha, ihb]
  | or a b iha ihb => intro k s ρ; simp [substForm, SatT, iha, ihb]
  | all a ih =>
    intro k s ρ
    simp only [substForm, SatT]
    apply forall_congr'
    intro x
    rw [ih, eval_lift_extend, extend_insEnv]

theorem sat_subst0 (M : Model) (Tr : M.Dom → Prop) (φ : FormT) (s : ArithTerm)
    (ρ : Nat → M.Dom) :
    SatT M Tr ρ (substForm 0 s φ) ↔ SatT M Tr (extendEnv ρ (evalTerm M ρ s)) φ := by
  rw [sat_subst, insEnv_zero]

/-! ## Closedness -/

theorem eval_closed (M : Model) (t : ArithTerm) : ∀ (k : Nat) (ρ ρ' : Nat → M.Dom),
    TermClosedAt k t → (∀ i, i < k → ρ i = ρ' i) → evalTerm M ρ t = evalTerm M ρ' t := by
  induction t with
  | var i => intro k ρ ρ' h he; exact he i h
  | zero => intro k ρ ρ' h he; rfl
  | succ t ih => intro k ρ ρ' h he; simp [evalTerm, ih k ρ ρ' h he]
  | add t u iht ihu =>
    intro k ρ ρ' h he; simp [evalTerm, iht k ρ ρ' h.1 he, ihu k ρ ρ' h.2 he]
  | mul t u iht ihu =>
    intro k ρ ρ' h he; simp [evalTerm, iht k ρ ρ' h.1 he, ihu k ρ ρ' h.2 he]
  | diag t ih => intro k ρ ρ' h he; simp [evalTerm, ih k ρ ρ' h he]

theorem sat_closed (M : Model) (Tr : M.Dom → Prop) (φ : FormT) : ∀ (k : Nat)
    (ρ ρ' : Nat → M.Dom),
    ClosedAt k φ → (∀ i, i < k → ρ i = ρ' i) → (SatT M Tr ρ φ ↔ SatT M Tr ρ' φ) := by
  induction φ with
  | eq t u =>
    intro k ρ ρ' h he
    simp [SatT, eval_closed M t k ρ ρ' h.1 he, eval_closed M u k ρ ρ' h.2 he]
  | truth t =>
    intro k ρ ρ' h he
    simp [SatT, eval_closed M t k ρ ρ' h he]
  | bot => intro k ρ ρ' h he; simp [SatT]
  | imp a b iha ihb =>
    intro k ρ ρ' h he; simp [SatT, iha k ρ ρ' h.1 he, ihb k ρ ρ' h.2 he]
  | and a b iha ihb =>
    intro k ρ ρ' h he; simp [SatT, iha k ρ ρ' h.1 he, ihb k ρ ρ' h.2 he]
  | or a b iha ihb =>
    intro k ρ ρ' h he; simp [SatT, iha k ρ ρ' h.1 he, ihb k ρ ρ' h.2 he]
  | all a ih =>
    intro k ρ ρ' h he
    simp only [SatT]
    apply forall_congr'
    intro x
    apply ih (k + 1) _ _ h
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact he i (by omega)

theorem termClosed_mono (t : ArithTerm) : ∀ k m, k ≤ m → TermClosedAt k t → TermClosedAt m t := by
  induction t with
  | var i => intro k m hkm h; simp only [TermClosedAt] at *; omega
  | zero => intro k m _ _; trivial
  | succ t ih => intro k m hkm h; exact ih k m hkm h
  | add t u iht ihu => intro k m hkm h; exact ⟨iht k m hkm h.1, ihu k m hkm h.2⟩
  | mul t u iht ihu => intro k m hkm h; exact ⟨iht k m hkm h.1, ihu k m hkm h.2⟩
  | diag t ih => intro k m hkm h; exact ih k m hkm h

theorem termClosed_lift (t : ArithTerm) : ∀ m, TermClosedAt m t → TermClosedAt (m + 1) (liftTerm 0 t) := by
  induction t with
  | var i =>
    intro m h
    show TermClosedAt (m + 1) (if i < 0 then .var i else .var (i + 1))
    rw [if_neg (Nat.not_lt_zero i)]
    show i + 1 < m + 1
    have : i < m := h
    omega
  | zero => intro m _; trivial
  | succ t ih => intro m h; exact ih m h
  | add t u iht ihu => intro m h; exact ⟨iht m h.1, ihu m h.2⟩
  | mul t u iht ihu => intro m h; exact ⟨iht m h.1, ihu m h.2⟩
  | diag t ih => intro m h; exact ih m h

theorem termClosed_subst (t : ArithTerm) : ∀ k m m' s, TermClosedAt (m + 1) t → k ≤ m → m ≤ m' →
    TermClosedAt m' s → TermClosedAt m' (substTerm k s t) := by
  induction t with
  | var i =>
    intro k m m' s h hk hm hs
    simp only [TermClosedAt, substTerm] at *
    by_cases h1 : i = k
    · simp [h1, hs]
    · by_cases h2 : i < k
      · simp [h1, h2, TermClosedAt]; omega
      · simp [h1, h2, TermClosedAt]; omega
  | zero => intro _ _ _ _ _ _ _ _; trivial
  | succ t ih => intro k m m' s h hk hm hs; exact ih k m m' s h hk hm hs
  | add t u iht ihu =>
    intro k m m' s h hk hm hs; exact ⟨iht k m m' s h.1 hk hm hs, ihu k m m' s h.2 hk hm hs⟩
  | mul t u iht ihu =>
    intro k m m' s h hk hm hs; exact ⟨iht k m m' s h.1 hk hm hs, ihu k m m' s h.2 hk hm hs⟩
  | diag t ih => intro k m m' s h hk hm hs; exact ih k m m' s h hk hm hs

theorem closed_subst (φ : FormT) : ∀ k m m' s, ClosedAt (m + 1) φ → k ≤ m → m ≤ m' →
    TermClosedAt m' s → ClosedAt m' (substForm k s φ) := by
  induction φ with
  | eq t u =>
    intro k m m' s h hk hm hs
    exact ⟨termClosed_subst t k m m' s h.1 hk hm hs, termClosed_subst u k m m' s h.2 hk hm hs⟩
  | truth t => intro k m m' s h hk hm hs; exact termClosed_subst t k m m' s h hk hm hs
  | bot => intro _ _ _ _ _ _ _ _; trivial
  | imp a b iha ihb =>
    intro k m m' s h hk hm hs; exact ⟨iha k m m' s h.1 hk hm hs, ihb k m m' s h.2 hk hm hs⟩
  | and a b iha ihb =>
    intro k m m' s h hk hm hs; exact ⟨iha k m m' s h.1 hk hm hs, ihb k m m' s h.2 hk hm hs⟩
  | or a b iha ihb =>
    intro k m m' s h hk hm hs; exact ⟨iha k m m' s h.1 hk hm hs, ihb k m m' s h.2 hk hm hs⟩
  | all a ih =>
    intro k m m' s h hk hm hs
    exact ih (k + 1) (m + 1) (m' + 1) (liftTerm 0 s) h (by omega) (by omega)
      (termClosed_lift s m' hs)

theorem numeral_closed (n k : Nat) : TermClosedAt k (numeral n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ih

theorem base_subst (φ : FormT) : ∀ k s, IsBaseForm φ → IsBaseForm (substForm k s φ) := by
  induction φ with
  | eq t u => intro _ _ _; trivial
  | truth t => intro _ _ h; exact h
  | bot => intro _ _ _; trivial
  | imp a b iha ihb => intro k s h; exact ⟨iha k s h.1, ihb k s h.2⟩
  | and a b iha ihb => intro k s h; exact ⟨iha k s h.1, ihb k s h.2⟩
  | or a b iha ihb => intro k s h; exact ⟨iha k s h.1, ihb k s h.2⟩
  | all a ih => intro k s h; exact ih _ _ h

theorem sat_base_irrel (M : Model) (Tr Tr' : M.Dom → Prop) (φ : FormT) : ∀ (ρ : Nat → M.Dom),
    IsBaseForm φ → (SatT M Tr ρ φ ↔ SatT M Tr' ρ φ) := by
  induction φ with
  | eq t u => intro _ _; simp [SatT]
  | truth t => intro _ h; exact h.elim
  | bot => intro _ _; simp [SatT]
  | imp a b iha ihb => intro ρ h; simp [SatT, iha ρ h.1, ihb ρ h.2]
  | and a b iha ihb => intro ρ h; simp [SatT, iha ρ h.1, ihb ρ h.2]
  | or a b iha ihb => intro ρ h; simp [SatT, iha ρ h.1, ihb ρ h.2]
  | all a ih => intro ρ h; simp only [SatT]; exact forall_congr' fun x => ih _ h

theorem evalStd_numeral (n : Nat) : evalTerm stdModel (fun _ => 0) (numeral n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [numeral, evalTerm] at *; rw [ih]

theorem evalStd_numeral' (n : Nat) (ρ : Nat → Nat) : evalTerm stdModel ρ (numeral n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [numeral, evalTerm] at *; rw [ih]

/-! ## Diagonal lemma -/

theorem diag_lemma (ψ : FormT) (hψ : ClosedAt 1 ψ) :
    ∃ γ : FormT, IsSentence γ ∧ (IsBaseForm ψ → IsBaseForm γ) ∧
      ∀ Tr : Nat → Prop,
        SatT stdModel Tr (fun _ => 0) γ ↔
        SatT stdModel Tr (fun _ => 0) (substForm 0 (numeral (encodeForm γ)) ψ) := by
  let θ := substForm 0 (.diag (.var 0)) ψ
  have hθ : ClosedAt 1 θ := closed_subst ψ 0 0 1 _ hψ le_rfl (by omega) (by
    show TermClosedAt 1 (.var 0); show 0 < 1; omega)
  refine ⟨substForm 0 (numeral (encodeForm θ)) θ, ?_, ?_, ?_⟩
  · exact closed_subst θ 0 0 0 _ hθ le_rfl le_rfl (numeral_closed _ _)
  · intro hb; exact base_subst _ _ _ (base_subst _ _ _ hb)
  · intro Tr
    have hdiag : diagFn (encodeForm θ) = encodeForm (substForm 0 (numeral (encodeForm θ)) θ) := by
      simp [diagFn, decodeForm_enc]
    rw [sat_subst0, sat_subst0, sat_subst0, evalStd_numeral', evalStd_numeral']
    have e1 : evalTerm stdModel (extendEnv (fun _ => 0) (encodeForm θ)) (.diag (.var 0)) =
        diagFn (encodeForm θ) := rfl
    rw [e1, hdiag]
    apply sat_closed _ _ ψ 1 _ _ hψ
    intro i hi
    have : i = 0 := by omega
    subst this
    rfl

end OMA.P388610
namespace OMA.P388610
open OMA.S_mo_388610

/-! ## Hilbert calculus -/

theorem prov_weaken {Γ Δ : FormT → Prop} (hΓΔ : ∀ χ, Γ χ → Δ χ) {φ : FormT}
    (h : ProvT Γ φ) : ProvT Δ φ := by
  induction h with
  | ax φ hφ => exact .ax φ (hΓΔ φ hφ)
  | k => exact .k _ _
  | s => exact .s _ _ _
  | dne => exact .dne _
  | andIntro => exact .andIntro _ _
  | andElimL => exact .andElimL _ _
  | andElimR => exact .andElimR _ _
  | orIntroL => exact .orIntroL _ _
  | orIntroR => exact .orIntroR _ _
  | orElim => exact .orElim _ _ _
  | eqRefl => exact .eqRefl _
  | eqSymm => exact .eqSymm _ _
  | eqSubstTruth => exact .eqSubstTruth _ _
  | allElim φ t ht => exact .allElim φ t ht
  | mp φ ψ _ _ ih1 ih2 => exact .mp φ ψ ih1 ih2

theorem prov_id (Γ : FormT → Prop) (A : FormT) : ProvT Γ (.imp A A) :=
  .mp _ _ (.mp _ _ (.s A (.imp A A) A) (.k A (.imp A A))) (.k A A)

theorem prov_K {Γ : FormT → Prop} {A φ : FormT} (h : ProvT Γ φ) : ProvT Γ (.imp A φ) :=
  .mp _ _ (.k φ A) h

theorem deduction {Γ : FormT → Prop} {A φ : FormT}
    (h : ProvT (fun χ => Γ χ ∨ χ = A) φ) : ProvT Γ (.imp A φ) := by
  induction h with
  | ax φ hφ =>
    rcases hφ with hφ | rfl
    · exact prov_K (.ax φ hφ)
    · exact prov_id Γ _
  | k => exact prov_K (.k _ _)
  | s => exact prov_K (.s _ _ _)
  | dne => exact prov_K (.dne _)
  | andIntro => exact prov_K (.andIntro _ _)
  | andElimL => exact prov_K (.andElimL _ _)
  | andElimR => exact prov_K (.andElimR _ _)
  | orIntroL => exact prov_K (.orIntroL _ _)
  | orIntroR => exact prov_K (.orIntroR _ _)
  | orElim => exact prov_K (.orElim _ _ _)
  | eqRefl => exact prov_K (.eqRefl _)
  | eqSymm => exact prov_K (.eqSymm _ _)
  | eqSubstTruth => exact prov_K (.eqSubstTruth _ _)
  | allElim φ t ht => exact prov_K (.allElim φ t ht)
  | mp φ ψ _ _ ih1 ih2 => exact .mp _ _ (.mp _ _ (.s A φ ψ) ih1) ih2

theorem prov_hyp (Γ : FormT → Prop) (A : FormT) : ProvT (fun χ => Γ χ ∨ χ = A) A :=
  .ax A (Or.inr rfl)

theorem prov_lift {Γ : FormT → Prop} {A φ : FormT} (h : ProvT Γ φ) :
    ProvT (fun χ => Γ χ ∨ χ = A) φ :=
  prov_weaken (fun _ h => Or.inl h) h

theorem prov_lem (Γ : FormT → Prop) (X : FormT) : ProvT Γ (.or X (neg X)) := by
  have h1 : ProvT (fun χ => (fun χ => Γ χ ∨ χ = neg (.or X (neg X))) χ ∨ χ = X) .bot :=
    .mp _ _ (prov_lift (prov_hyp Γ _)) (.mp _ _ (.orIntroL _ _) (prov_hyp _ X))
  have h2 : ProvT (fun χ => Γ χ ∨ χ = neg (.or X (neg X))) .bot :=
    .mp _ _ (prov_hyp Γ _) (.mp _ _ (.orIntroR X (neg X)) (deduction h1))
  exact .mp _ _ (.dne _) (deduction h2)

/-! ## Soundness -/

theorem soundness_env (Γ : FormT → Prop) (φ : FormT) (h : ProvT Γ φ) (M : Model)
    (Tr : M.Dom → Prop) (hΓ : ∀ ψ, Γ ψ → SatT M Tr (fun _ => M.zeroI) ψ) :
    SatT M Tr (fun _ => M.zeroI) φ := by
  induction h with
  | ax φ hφ => exact hΓ φ hφ
  | k => intro a _; exact a
  | s => intro h1 h2 h3; exact h1 h3 (h2 h3)
  | dne φ =>
    intro h
    by_contra hc
    exact h hc
  | andIntro => intro a b; exact ⟨a, b⟩
  | andElimL => intro a; exact a.1
  | andElimR => intro a; exact a.2
  | orIntroL => intro a; exact Or.inl a
  | orIntroR => intro a; exact Or.inr a
  | orElim => intro h1 h2 h3; exact h3.elim h1 h2
  | eqRefl => show _ = _; rfl
  | eqSymm => intro h; exact h.symm
  | eqSubstTruth t u =>
    intro h1 h2
    show Tr _
    have h1' : evalTerm M (fun _ => M.zeroI) t = evalTerm M (fun _ => M.zeroI) u := h1
    have h2' : Tr (evalTerm M (fun _ => M.zeroI) t) := h2
    rw [← h1']; exact h2'
  | allElim φ t ht =>
    intro h
    rw [sat_subst0]
    exact h _
  | mp φ ψ _ _ ih1 ih2 => exact ih1 ih2

theorem soundness (Γ : FormT → Prop) (φ : FormT) (h : ProvT Γ φ) : SemConseqArithT Γ φ :=
  fun M Tr _ hΓ => soundness_env Γ φ h M Tr hΓ

/-! ## Liar inconsistency -/

theorem liarSent_eq : liarSent = .imp (.truth (.diag (numeral (encodeForm liarTemplate)))) .bot := rfl

theorem liar_shape_closed (c : Nat) : ClosedAt 0 (.imp (.truth (.diag (numeral c))) .bot) :=
  ⟨numeral_closed c 0, trivial⟩

theorem liarSent_sentence : IsSentence liarSent := by
  rw [IsSentence, liarSent_eq]
  exact liar_shape_closed _

theorem liar_incons : ProvT (fun χ => FullTBSchema χ ∨ χ = liarDiagEq) .bot := by
  set Γ : FormT → Prop := fun χ => FullTBSchema χ ∨ χ = liarDiagEq with hΓ
  set c := encodeForm liarTemplate
  set A : FormT := .truth (.diag (numeral c))
  set B : FormT := .truth (numeral (encodeForm liarSent))
  have hL : liarSent = .imp A .bot := liarSent_eq
  have tb : ProvT Γ (iffF B liarSent) := .ax _ (Or.inl ⟨liarSent, liarSent_sentence, rfl⟩)
  have hE : ProvT Γ (.eq (.diag (numeral c)) (numeral (encodeForm liarSent))) :=
    .ax _ (Or.inr rfl)
  have LB : ProvT Γ (.imp liarSent B) := .mp _ _ (.andElimR _ _) tb
  have BL : ProvT Γ (.imp B liarSent) := .mp _ _ (.andElimL _ _) tb
  have AB : ProvT Γ (.imp A B) := .mp _ _ (.eqSubstTruth _ _) hE
  have BA : ProvT Γ (.imp B A) := .mp _ _ (.eqSubstTruth _ _) (.mp _ _ (.eqSymm _ _) hE)
  -- ¬ L
  have h1 : ProvT (fun χ => Γ χ ∨ χ = liarSent) .bot := by
    have hl : ProvT (fun χ => Γ χ ∨ χ = liarSent) liarSent := prov_hyp Γ _
    have hb : ProvT (fun χ => Γ χ ∨ χ = liarSent) B := .mp _ _ (prov_lift LB) hl
    have ha : ProvT (fun χ => Γ χ ∨ χ = liarSent) A := .mp _ _ (prov_lift BA) hb
    rw [hL] at hl
    exact .mp _ _ hl ha
  have notL : ProvT Γ (.imp liarSent .bot) := deduction h1
  have h2 : ProvT (fun χ => Γ χ ∨ χ = A) .bot := by
    have ha : ProvT (fun χ => Γ χ ∨ χ = A) A := prov_hyp Γ _
    have hb : ProvT (fun χ => Γ χ ∨ χ = A) B := .mp _ _ (prov_lift AB) ha
    have hl : ProvT (fun χ => Γ χ ∨ χ = A) liarSent := .mp _ _ (prov_lift BL) hb
    exact .mp _ _ (prov_lift notL) hl
  have L : ProvT Γ liarSent := by rw [hL]; exact deduction h2
  exact .mp _ _ notL L

/-! ## Tarski -/

theorem tarski : ¬ ∃ τ : FormT, IsBaseForm τ ∧ ClosedAt 1 τ ∧
          ∀ φ : FormT, IsBaseForm φ → IsSentence φ →
            (SatBase stdModel (fun _ => 0) (substForm 0 (numeral (encodeForm φ)) τ) ↔
             SatBase stdModel (fun _ => 0) φ) := by
  rintro ⟨τ, hb, hc, hτ⟩
  obtain ⟨γ, hγs, hγb, hγ⟩ := diag_lemma (neg τ) ⟨hc, trivial⟩
  have h1 := hγ (fun _ => False)
  have h2 := hτ γ (hγb ⟨hb, trivial⟩) hγs
  unfold SatBase at h2
  have e : substForm 0 (numeral (encodeForm γ)) (neg τ) =
      neg (substForm 0 (numeral (encodeForm γ)) τ) := rfl
  rw [e] at h1
  simp only [neg, SatT] at h1
  tauto

/-! ## Conservativity of CT⁻ -/

def stdTr (M : Model) : M.Dom → Prop := fun d =>
  ∃ χ : FormT, IsBaseForm χ ∧ IsSentence χ ∧
    d = evalTerm M (fun _ => M.zeroI) (numeral (encodeForm χ)) ∧ SatBase M (fun _ => M.zeroI) χ

theorem stdTr_iff (M : Model) (hM : DistinctNumerals M) (φ : FormT) (hb : IsBaseForm φ)
    (hs : IsSentence φ) :
    stdTr M (evalTerm M (fun _ => M.zeroI) (numeral (encodeForm φ))) ↔
      SatT M (stdTr M) (fun _ => M.zeroI) φ := by
  rw [sat_base_irrel M (stdTr M) (fun _ => False) φ _ hb]
  constructor
  · rintro ⟨χ, _, _, he, hχ⟩
    have := encodeForm_inj (hM _ _ he)
    subst this
    exact hχ
  · intro h
    exact ⟨φ, hb, hs, rfl, h⟩

theorem ct_conservative (Γ : FormT → Prop) (hΓ : ∀ ψ, Γ ψ → IsBaseForm ψ)
    (φ : FormT) (hb : IsBaseForm φ) (_hs : IsSentence φ) :
    SemConseqArithT (fun χ => Γ χ ∨ CTMinusAxioms χ) φ ↔ SemConseqArithBase Γ φ := by
  constructor
  · intro h M hM hΓM
    have key := h M (stdTr M) hM (by
      intro ψ hψ
      rcases hψ with hψ | hψ
      · exact (sat_base_irrel M _ _ ψ _ (hΓ ψ hψ)).2 (hΓM ψ hψ)
      · rcases hψ with ⟨χ, hχb, hχs, rfl⟩ | rfl | ⟨a, b, hab, has, hbb, hbs, rfl⟩ |
          ⟨a, b, hab, has, hbb, hbs, rfl⟩ | ⟨a, b, hab, has, hbb, hbs, rfl⟩
        · have := stdTr_iff M hM χ hχb hχs
          exact ⟨this.1, this.2⟩
        · intro h'
          have := (stdTr_iff M hM .bot trivial trivial).1 h'
          exact this
        · have e := stdTr_iff M hM (.and a b) ⟨hab, hbb⟩ ⟨has, hbs⟩
          have ea := stdTr_iff M hM a hab has
          have eb := stdTr_iff M hM b hbb hbs
          constructor
          · intro h'; have := e.1 h'; exact ⟨ea.2 this.1, eb.2 this.2⟩
          · intro h'; exact e.2 ⟨ea.1 h'.1, eb.1 h'.2⟩
        · have e := stdTr_iff M hM (.or a b) ⟨hab, hbb⟩ ⟨has, hbs⟩
          have ea := stdTr_iff M hM a hab has
          have eb := stdTr_iff M hM b hbb hbs
          constructor
          · intro h'
            rcases e.1 h' with h'' | h''
            · exact Or.inl (ea.2 h'')
            · exact Or.inr (eb.2 h'')
          · intro h'
            rcases h' with h'' | h''
            · exact e.2 (Or.inl (ea.1 h''))
            · exact e.2 (Or.inr (eb.1 h''))
        · have e := stdTr_iff M hM (.imp a b) ⟨hab, hbb⟩ ⟨has, hbs⟩
          have ea := stdTr_iff M hM a hab has
          have eb := stdTr_iff M hM b hbb hbs
          constructor
          · intro h' h''; exact eb.2 (e.1 h' (ea.1 h''))
          · intro h'; exact e.2 (fun h'' => eb.1 (h' (ea.2 h''))))
    exact (sat_base_irrel M _ _ φ _ hb).1 key
  · intro h M Tr hM hΓM
    have := h M hM (fun ψ hψ => (sat_base_irrel M _ _ ψ _ (hΓ ψ hψ)).1 (hΓM ψ (Or.inl hψ)))
    exact (sat_base_irrel M _ _ φ _ hb).2 this

/-! ## Provability as truth -/

theorem provTruth_and (Γ : FormT → Prop) (φ ψ : FormT) (hφ : IsSentence φ) (hψ : IsSentence ψ) :
    ProvTruth Γ (encodeForm (.and φ ψ)) ↔ ProvTruth Γ (encodeForm φ) ∧ ProvTruth Γ (encodeForm ψ) := by
  constructor
  · rintro ⟨χ, _, he, hp⟩
    have := encodeForm_inj he
    subst this
    exact ⟨⟨φ, hφ, rfl, .mp _ _ (.andElimL _ _) hp⟩, ⟨ψ, hψ, rfl, .mp _ _ (.andElimR _ _) hp⟩⟩
  · rintro ⟨⟨χ1, _, he1, hp1⟩, ⟨χ2, _, he2, hp2⟩⟩
    have := encodeForm_inj he1
    subst this
    have := encodeForm_inj he2
    subst this
    exact ⟨.and χ1 χ2, ⟨hφ, hψ⟩, rfl, .mp _ _ (.mp _ _ (.andIntro _ _) hp1) hp2⟩

theorem provTruth_cons (Γ : FormT → Prop) (hΓ : ¬ ProvT Γ .bot) (φ : FormT) (_hφ : IsSentence φ) :
    ProvTruth Γ (encodeForm (neg φ)) → ¬ ProvTruth Γ (encodeForm φ) := by
  rintro ⟨χ1, _, he1, hp1⟩ ⟨χ2, _, he2, hp2⟩
  have := encodeForm_inj he1
  subst this
  have := encodeForm_inj he2
  subst this
  exact hΓ (.mp _ _ hp1 hp2)

def oneModel : Model where
  Dom := Nat
  zeroI := 0
  succI := Nat.succ
  addI := fun _ _ => 1
  mulI := Nat.mul
  diagI := fun n => n

theorem oneModel_numeral (n : Nat) : evalTerm oneModel (fun _ => oneModel.zeroI) (numeral n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [numeral, evalTerm] at *; rw [ih]; rfl

theorem std_distinct : DistinctNumerals stdModel := by
  intro m n h
  have h1 := evalStd_numeral m
  have h2 := evalStd_numeral n
  exact h1.symm.trans (h.trans h2)

theorem one_distinct : DistinctNumerals oneModel := by
  intro m n h
  rw [oneModel_numeral, oneModel_numeral] at h
  exact h

theorem std_baseArith : ∀ ψ, BaseArith ψ → SatT stdModel (fun _ => False) (fun _ => stdModel.zeroI) ψ := by
  intro ψ hψ
  rcases hψ with rfl | rfl
  · intro a h
    exact Nat.succ_ne_zero a h
  · intro a b h
    exact Nat.succ.inj h

theorem one_baseArith : ∀ ψ, BaseArith ψ → SatT oneModel (fun _ => False) (fun _ => oneModel.zeroI) ψ := by
  intro ψ hψ
  rcases hψ with rfl | rfl
  · intro a h
    exact Nat.succ_ne_zero a h
  · intro a b h
    exact Nat.succ.inj h

theorem baseArith_cons : ¬ ProvT BaseArith .bot := by
  intro h
  exact soundness_env _ _ h stdModel (fun _ => False) std_baseArith

theorem zaz_sentence : IsSentence zeroAddZero := ⟨⟨trivial, trivial⟩, trivial⟩

theorem zaz_not : ¬ ProvTruth BaseArith (encodeForm zeroAddZero) := by
  rintro ⟨χ, _, he, hp⟩
  have := encodeForm_inj he
  subst this
  have := soundness_env _ _ hp oneModel (fun _ => False) one_baseArith
  exact absurd this (by intro h; cases h)

theorem zaz_neg_not : ¬ ProvTruth BaseArith (encodeForm (neg zeroAddZero)) := by
  rintro ⟨χ, _, he, hp⟩
  have := encodeForm_inj he
  subst this
  have := soundness_env _ _ hp stdModel (fun _ => False) std_baseArith
  exact this rfl

theorem zaz_lem : ProvTruth BaseArith (encodeForm (.or zeroAddZero (neg zeroAddZero))) :=
  by
  refine ⟨.or zeroAddZero (neg zeroAddZero), ?_, rfl, prov_lem _ _⟩
  exact ⟨zaz_sentence, zaz_sentence, trivial⟩

end OMA.P388610
namespace OMA.P388610
open OMA.S_mo_388610

/-! ## Kripke fixed point -/

theorem kt_not_kf {φ : FormT} (hT : KripkeTrue φ) : KripkeFalse φ → False := by
  refine KripkeTrue.rec (motive_1 := fun φ _ => KripkeFalse φ → False)
    (motive_2 := fun φ _ => KripkeTrue φ → False)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hT
  · intro t u h hF; cases hF with | eq_f _ _ h' => exact h' h
  · intro t φ hs he _ ih hF
    cases hF with
    | truth_f_noncode _ hn => exact hn φ hs he
    | truth_f _ φ' _ he' hF =>
      have := encodeForm_inj (he.trans he'.symm)
      subst this
      exact ih hF
  · intro φ ψ _ _ ih1 ih2 hF
    cases hF with
    | and_fl _ _ h => exact ih1 h
    | and_fr _ _ h => exact ih2 h
  · intro φ ψ _ ih hF; cases hF with | or_f _ _ h1 _ => exact ih h1
  · intro φ ψ _ ih hF; cases hF with | or_f _ _ _ h2 => exact ih h2
  · intro φ ψ _ ih hF; cases hF with | imp_f _ _ h1 _ => exact ih h1
  · intro φ ψ _ ih hF; cases hF with | imp_f _ _ _ h2 => exact ih h2
  · intro φ _ ih hF; cases hF with | all_f _ n h' => exact ih n h'
  · intro t u h hT; cases hT with | eq_t _ _ h' => exact h h'
  · intro hT; cases hT
  · intro t hn hT; cases hT with | truth_t _ φ hs he _ => exact hn φ hs he
  · intro t φ' _ he' _ ih hT
    cases hT with
    | truth_t _ φ _ he hT =>
      have := encodeForm_inj (he.trans he'.symm)
      subst this
      exact ih hT
  · intro φ ψ _ ih hT; cases hT with | and_t _ _ h1 _ => exact ih h1
  · intro φ ψ _ ih hT; cases hT with | and_t _ _ _ h2 => exact ih h2
  · intro φ ψ _ _ ih1 ih2 hT
    cases hT with
    | or_tl _ _ h => exact ih1 h
    | or_tr _ _ h => exact ih2 h
  · intro φ ψ _ _ ih1 ih2 hT
    cases hT with
    | imp_tl _ _ h => exact ih1 h
    | imp_tr _ _ h => exact ih2 h
  · intro φ n _ ih hT; cases hT with | all_t _ h' => exact ih (h' n)

theorem kripke_consistent (φ : FormT) : ¬ (KripkeTrue φ ∧ KripkeFalse φ) :=
  fun h => kt_not_kf h.1 h.2

theorem evalStd_num (n : Nat) : evalStd (numeral n) = n := evalStd_numeral n

theorem kripke_transparent (φ : FormT) (hs : IsSentence φ) :
    (KripkeTrue (.truth (numeral (encodeForm φ))) ↔ KripkeTrue φ) ∧
    (KripkeFalse (.truth (numeral (encodeForm φ))) ↔ KripkeFalse φ) := by
  constructor
  · constructor
    · intro h
      cases h with
      | truth_t _ ψ _ he hT =>
        rw [evalStd_num] at he
        have := encodeForm_inj he
        subst this
        exact hT
    · intro h
      exact .truth_t _ φ hs (evalStd_num _).symm h
  · constructor
    · intro h
      cases h with
      | truth_f_noncode _ hn => exact absurd (evalStd_num _).symm (hn φ hs)
      | truth_f _ ψ _ he hF =>
        rw [evalStd_num] at he
        have := encodeForm_inj he
        subst this
        exact hF
    · intro h
      exact .truth_f _ φ hs (evalStd_num _).symm h

def fsize : FormT → Nat
  | .eq _ _ => 1
  | .truth _ => 1
  | .bot => 1
  | .imp a b => fsize a + fsize b + 1
  | .and a b => fsize a + fsize b + 1
  | .or a b => fsize a + fsize b + 1
  | .all a => fsize a + 1

theorem fsize_subst (φ : FormT) : ∀ k s, fsize (substForm k s φ) = fsize φ := by
  induction φ with
  | eq t u => intro _ _; rfl
  | truth t => intro _ _; rfl
  | bot => intro _ _; rfl
  | imp a b iha ihb => intro k s; simp [substForm, fsize, iha, ihb]
  | and a b iha ihb => intro k s; simp [substForm, fsize, iha, ihb]
  | or a b iha ihb => intro k s; simp [substForm, fsize, iha, ihb]
  | all a ih => intro k s; simp [substForm, fsize, ih]

theorem kripke_agree_aux (n : Nat) : ∀ φ : FormT, fsize φ = n → IsBaseForm φ → IsSentence φ →
    (KripkeTrue φ ↔ SatBase stdModel (fun _ => 0) φ) ∧
    (KripkeFalse φ ↔ ¬ SatBase stdModel (fun _ => 0) φ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro φ hn hb hs
  cases φ with
  | eq t u =>
    constructor
    · constructor
      · intro h; cases h with | eq_t _ _ h => exact h
      · intro h; exact .eq_t _ _ h
    · constructor
      · intro h; cases h with | eq_f _ _ h => exact h
      · intro h; exact .eq_f _ _ h
  | truth t => exact hb.elim
  | bot =>
    constructor
    · constructor
      · intro h; cases h
      · intro h; exact h.elim
    · constructor
      · intro _ h; exact h
      · intro _; exact .bot_f
  | imp a b =>
    have ha := ih (fsize a) (by simp only [fsize] at hn; omega) a rfl hb.1 hs.1
    have hb' := ih (fsize b) (by simp only [fsize] at hn; omega) b rfl hb.2 hs.2
    unfold SatBase at ha hb' ⊢
    simp only [SatT]
    constructor
    · constructor
      · intro h
        cases h with
        | imp_tl _ _ h => intro h'; exact absurd h' (ha.2.1 h)
        | imp_tr _ _ h => intro _; exact hb'.1.1 h
      · intro h
        by_cases h' : SatT stdModel (fun _ => False) (fun _ => 0) a
        · exact .imp_tr _ _ (hb'.1.2 (h h'))
        · exact .imp_tl _ _ (ha.2.2 h')
    · constructor
      · intro h
        cases h with
        | imp_f _ _ h1 h2 => intro h'; exact hb'.2.1 h2 (h' (ha.1.1 h1))
      · intro h
        have h1 : SatT stdModel (fun _ => False) (fun _ => 0) a := by
          by_contra hc; exact h (fun h' => absurd h' hc)
        have h2 : ¬ SatT stdModel (fun _ => False) (fun _ => 0) b := fun h' => h (fun _ => h')
        exact .imp_f _ _ (ha.1.2 h1) (hb'.2.2 h2)
  | and a b =>
    have ha := ih (fsize a) (by simp only [fsize] at hn; omega) a rfl hb.1 hs.1
    have hb' := ih (fsize b) (by simp only [fsize] at hn; omega) b rfl hb.2 hs.2
    unfold SatBase at ha hb' ⊢
    simp only [SatT]
    constructor
    · constructor
      · intro h
        cases h with
        | and_t _ _ h1 h2 => exact ⟨ha.1.1 h1, hb'.1.1 h2⟩
      · intro h
        exact .and_t _ _ (ha.1.2 h.1) (hb'.1.2 h.2)
    · constructor
      · intro h
        cases h with
        | and_fl _ _ h => intro h'; exact ha.2.1 h h'.1
        | and_fr _ _ h => intro h'; exact hb'.2.1 h h'.2
      · intro h
        by_cases h' : SatT stdModel (fun _ => False) (fun _ => 0) a
        · exact .and_fr _ _ (hb'.2.2 (fun h'' => h ⟨h', h''⟩))
        · exact .and_fl _ _ (ha.2.2 h')
  | or a b =>
    have ha := ih (fsize a) (by simp only [fsize] at hn; omega) a rfl hb.1 hs.1
    have hb' := ih (fsize b) (by simp only [fsize] at hn; omega) b rfl hb.2 hs.2
    unfold SatBase at ha hb' ⊢
    simp only [SatT]
    constructor
    · constructor
      · intro h
        cases h with
        | or_tl _ _ h => exact Or.inl (ha.1.1 h)
        | or_tr _ _ h => exact Or.inr (hb'.1.1 h)
      · intro h
        rcases h with h | h
        · exact .or_tl _ _ (ha.1.2 h)
        · exact .or_tr _ _ (hb'.1.2 h)
    · constructor
      · intro h
        cases h with
        | or_f _ _ h1 h2 =>
          intro h'
          rcases h' with h' | h'
          · exact ha.2.1 h1 h'
          · exact hb'.2.1 h2 h'
      · intro h
        exact .or_f _ _ (ha.2.2 (fun h' => h (Or.inl h'))) (hb'.2.2 (fun h' => h (Or.inr h')))
  | all a =>
    have hk : ∀ m : Nat, (KripkeTrue (substForm 0 (numeral m) a) ↔
        SatBase stdModel (fun _ => 0) (substForm 0 (numeral m) a)) ∧
        (KripkeFalse (substForm 0 (numeral m) a) ↔
        ¬ SatBase stdModel (fun _ => 0) (substForm 0 (numeral m) a)) := by
      intro m
      apply ih (fsize a) (by simp only [fsize] at hn; omega) _ (fsize_subst _ _ _)
        (base_subst _ _ _ hb)
      exact closed_subst a 0 0 0 _ hs le_rfl le_rfl (numeral_closed _ _)
    have hsat : ∀ m : Nat, SatBase stdModel (fun _ => 0) (substForm 0 (numeral m) a) ↔
        SatT stdModel (fun _ => False) (extendEnv (fun _ => 0) m) a := by
      intro m
      unfold SatBase
      rw [sat_subst0, evalStd_numeral']
    unfold SatBase at hk ⊢
    simp only [SatT]
    constructor
    · constructor
      · intro h
        cases h with
        | all_t _ h => intro m; exact (hsat m).1 ((hk m).1.1 (h m))
      · intro h
        exact .all_t _ (fun m => (hk m).1.2 ((hsat m).2 (h m)))
    · constructor
      · intro h
        cases h with
        | all_f _ m h => intro h'; exact (hk m).2.1 h ((hsat m).2 (h' m))
      · intro h
        have : ∃ m : Nat, ¬ SatT stdModel (fun _ => False) (extendEnv (fun _ => 0) m) a := by
          by_contra hc
          push Not at hc
          exact h hc
        obtain ⟨m, hm⟩ := this
        exact .all_f _ m ((hk m).2.2 (fun h' => hm ((hsat m).1 h')))

theorem kripke_agree (φ : FormT) (hb : IsBaseForm φ) (hs : IsSentence φ) :
    (KripkeTrue φ ↔ SatBase stdModel (fun _ => 0) φ) ∧
    (KripkeFalse φ ↔ ¬ SatBase stdModel (fun _ => 0) φ) :=
  kripke_agree_aux _ φ rfl hb hs

theorem diag_eval (φ : FormT) : evalStd (.diag (numeral (encodeForm φ))) =
    encodeForm (substForm 0 (numeral (encodeForm φ)) φ) := by
  show diagFn (evalStd (numeral (encodeForm φ))) = _
  rw [evalStd_num, diagFn, decodeForm_enc]

theorem liar_eval : evalStd (.diag (numeral (encodeForm liarTemplate))) = encodeForm liarSent :=
  diag_eval liarTemplate

theorem liar_kt_kf : KripkeTrue liarSent → KripkeFalse liarSent := by
  intro h
  rw [liarSent_eq] at h
  cases h with
  | imp_tl _ _ h =>
    cases h with
    | truth_f_noncode _ hn => exact absurd liar_eval.symm (hn liarSent liarSent_sentence)
    | truth_f _ ψ _ he hF =>
      rw [liar_eval] at he
      have := encodeForm_inj he
      subst this
      exact hF
  | imp_tr _ _ h => cases h

theorem liar_kf_kt : KripkeFalse liarSent → KripkeTrue liarSent := by
  intro h
  rw [liarSent_eq] at h
  cases h with
  | imp_f _ _ h _ =>
    cases h with
    | truth_t _ ψ _ he hT =>
      rw [liar_eval] at he
      have := encodeForm_inj he
      subst this
      exact hT

theorem liar_gap : IsSentence liarSent ∧ ¬ KripkeTrue liarSent ∧ ¬ KripkeFalse liarSent ∧
    ¬ KripkeTrue (neg liarSent) := by
  refine ⟨liarSent_sentence, ?_, ?_, ?_⟩
  · intro h; exact kt_not_kf h (liar_kt_kf h)
  · intro h; exact kt_not_kf (liar_kf_kt h) h
  · intro h
    cases h with
    | imp_tl _ _ h => exact kt_not_kf (liar_kf_kt h) h
    | imp_tr _ _ h => cases h

end OMA.P388610

theorem OMA.solution : type_of% @OMA.S_mo_388610.main := by
  refine ⟨OMA.P388610.decodeForm_enc, OMA.P388610.diag_lemma, OMA.P388610.tarski,
    OMA.P388610.liar_incons, OMA.P388610.soundness, OMA.P388610.ct_conservative, ?_,
    OMA.P388610.provTruth_and, OMA.P388610.provTruth_cons, ⟨OMA.P388610.baseArith_cons,
    OMA.P388610.zaz_sentence, OMA.P388610.zaz_not, OMA.P388610.zaz_neg_not, OMA.P388610.zaz_lem⟩,
    OMA.P388610.kripke_consistent, OMA.P388610.kripke_transparent, OMA.P388610.kripke_agree,
    OMA.P388610.liar_gap⟩
  intro Γ M Tr h hb hp
  exact hb (h _ hp)
