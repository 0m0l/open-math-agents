import OMAStatements.S_mo_510687
import Mathlib

-- Problem: mo-510687
-- Upstream: https://mathoverflow.net/questions/510687
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_510687 Filter
namespace OMA.Aux_mo_510687

lemma cap (a b n : ℕ) : min (min a n * b) n = min (a * b) n := by
  rcases le_total a n with h | h
  · rw [min_eq_left h]
  rw [min_eq_right h]
  by_cases hb : b = 0
  · simp [hb]
  have hn : n ≤ n * b := Nat.le_mul_of_pos_right n (by omega)
  rw [min_eq_right hn, min_eq_right (hn.trans (Nat.mul_le_mul_right b h))]

lemma capR (a b n : ℕ) : min (a * min b n) n = min (a * b) n := by
  rw [mul_comm, cap, mul_comm]

lemma exactTerm (t : ArithTerm) (e : ℕ → ℕ) (n : ℕ) :
    evalTermFin n e t = min (evalTermNat e t) n := by
  induction t with
  | var i => rfl
  | zero => simp [evalTermFin, evalTermNat]
  | one => rfl
  | add s t hs ht =>
    simp only [evalTermFin, evalTermNat, truncAdd, hs, ht]
    omega
  | mul s t hs ht =>
    simp only [evalTermFin, evalTermNat, truncMul, hs, ht, cap, capR]

lemma stable (t : ArithTerm) (e : ℕ → ℕ) :
    ∀ᶠ n in atTop, evalTermFin n e t = evalTermNat e t := by
  filter_upwards [eventually_ge_atTop (evalTermNat e t)] with n hn
  rw [exactTerm, min_eq_left hn]

lemma every (m : ℕ) (f : ℕ → Bool) :
    boolAllLt m f = true ↔ ∀ v < m, f v = true := by
  induction m with
  | zero => simp [boolAllLt]
  | succ m ih => rw [boolAllLt, Bool.and_eq_true, ih, Nat.forall_lt_succ_right]

lemma someVal (m : ℕ) (f : ℕ → Bool) :
    boolAnyLt m f = true ↔ ∃ v < m, f v = true := by
  induction m with
  | zero => simp [boolAnyLt]
  | succ m ih =>
    rw [boolAnyLt, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨v,h,hv⟩ | hm)
      · exact ⟨v, by omega, hv⟩
      · exact ⟨m, by omega, hm⟩
    · rintro ⟨v,h,hv⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with hl | rfl
      · exact Or.inl ⟨v,hl,hv⟩
      · exact Or.inr hv

lemma uniformLt (m : ℕ) (p : ℕ → ℕ → Prop) (h : ∀ v, ∀ᶠ n in atTop, p v n) :
    ∀ᶠ n in atTop, ∀ v < m, p v n := by
  induction m with
  | zero => simp
  | succ m ih =>
    filter_upwards [ih, h m] with n hn hm
    exact (Nat.forall_lt_succ_right).mpr ⟨hn,hm⟩

lemma transfer (φ : ArithForm) (h : IsDelta0 φ) (e : ℕ → ℕ) :
    ∀ᶠ n in atTop, satFin n e φ = true ↔ satNat e φ := by
  induction φ generalizing e with
  | eq s t | lt s t =>
    filter_upwards [stable s e, stable t e] with n hs ht
    simp [satFin, satNat, hs, ht]
  | not φ ih =>
    filter_upwards [ih h e] with n hn
    simp [satFin, satNat, ← hn]
  | and φ ψ ih jh | imp φ ψ ih jh =>
    simp only [IsDelta0] at h
    filter_upwards [ih h.1 e, jh h.2 e] with n hn hm
    simp [satFin, satNat, ← hn, ← hm]
    <;> grind
  | ball x b φ ih | bex x b φ ih =>
    filter_upwards [stable b e, uniformLt (evalTermNat e b)
      (fun v n => satFin n (updateEnv e x v) φ = true ↔ satNat (updateEnv e x v) φ)
      (fun v => ih h (updateEnv e x v))] with n hb hv
    simp only [satFin, satNat, hb, every, someVal]
    grind
  | all | ex => simp [IsDelta0] at h

end OMA.Aux_mo_510687

open OMA.Aux_mo_510687

theorem OMA.solution : type_of% @OMA.S_mo_510687.main := by
  refine ⟨?_, ?_, ?_, fun t e => eventually_atTop.1 (stable t e),
    fun φ h e => eventually_atTop.1 (transfer φ h e), ?_, ?_, ?_, ?_⟩
  · intro n a b c ha _ _
    unfold truncAdd truncMul
    refine ⟨by rw [add_comm], by omega, by omega, by omega, by rw [mul_comm],
      by rw [cap, capR, mul_assoc], by simp, by simp [ha], ?_⟩
    rw [capR, mul_add]
    omega
  · constructor
    · intro n
      simp only [satFin, someVal, every]
      refine ⟨n, by omega, ?_⟩
      intro v _
      simp [evalTermFin, updateEnv, truncAdd]
    · simp only [satNat]
      rintro ⟨m, hm⟩
      simpa [evalTermNat, updateEnv] using hm 1
  · intro n x e φ h0 hs k hk
    induction k with
    | zero => exact h0
    | succ k ih =>
      have h := hs k (by omega) (ih (by omega))
      rwa [truncAdd, min_eq_left hk] at h
  · intro x ψ h ht
    rw [satNat] at ht
    obtain ⟨v,hv⟩ := ht
    apply eventually_atTop.1
    filter_upwards [transfer ψ h (updateEnv (fun _ => 0) x v),
      eventually_ge_atTop v] with n hn hle
    rw [satFin, someVal]
    exact ⟨v, by omega, hn.mpr hv⟩
  · intro x ψ h ht
    rw [satNat]
    intro v
    obtain ⟨N,hN⟩ := ht
    obtain ⟨M,hM⟩ := eventually_atTop.1 (transfer ψ h (updateEnv (fun _ => 0) x v))
    have hall := hN (N + M + v) (by omega)
    rw [satFin, every] at hall
    exact (hM (N + M + v) (by omega)).mp (hall v (by omega))
  · constructor
    · simp [satNat, evalTermNat]
    · intro n
      apply Bool.eq_false_iff.mpr
      simp only [satFin]
      intro h
      rw [every] at h
      have hn := h n (by omega)
      simp [evalTermFin, updateEnv, truncAdd] at hn
  · intro φ ψ
    refine ⟨?_, ?_, ⟨?_, ?_⟩⟩
    · rintro ⟨⟨N,hN⟩,⟨M,hM⟩⟩
      have h := hM (N + M) (by omega)
      simp [satFin, hN (N + M) (by omega)] at h
    · rintro ⟨N,hN⟩ ⟨M,hM⟩
      refine ⟨N + M, fun n hn => ?_⟩
      simpa [satFin, hM n (by omega)] using hN n (by omega)
    · rintro ⟨N,hN⟩
      simp only [satFin, Bool.and_eq_true] at hN
      exact ⟨⟨N, fun n hn => (hN n hn).1⟩, ⟨N, fun n hn => (hN n hn).2⟩⟩
    · rintro ⟨⟨N,hN⟩,⟨M,hM⟩⟩
      refine ⟨N + M, fun n hn => ?_⟩
      simp [satFin, hN n (by omega), hM n (by omega)]
