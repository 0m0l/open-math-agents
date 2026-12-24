import OMAStatements.S_mo_260008
import Mathlib

-- Problem: mo-260008
-- Upstream: https://mathoverflow.net/questions/260008
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_260008
open OMA.S_mo_260008

lemma count (P : (ℕ → Bool) → Prop) (d : ℕ)
    (build : (ℕ → Bool) → ℕ → Bool)
    (valid : ∀ a, P (build a))
    (prefix_eq : ∀ a i, i < d → build a i = a i)
    (unique : ∀ a b, P a → P b → (∀ i, i < d → a i = b i) → a = b) :
    HasCard P (2 ^ d) := by
  let e : (Fin d → Bool) ≃ Fin (2 ^ d) :=
    Fintype.equivFinOfCardEq (by simp)
  let take := fun (a : ℕ → Bool) (i : Fin d) => a i
  let extend := fun (v : Fin d → Bool) (i : ℕ) => if h : i < d then v ⟨i,h⟩ else false
  let decode := fun m => if h : m < 2 ^ d then build (extend (e.symm ⟨m,h⟩)) else fun _ => false
  refine ⟨fun a => (e (take a)).val, decode, ?_, ?_⟩
  · intro a ha
    refine ⟨(e (take a)).isLt, ?_⟩
    simp only [decode, dif_pos (e (take a)).isLt, Fin.eta, Equiv.symm_apply_apply]
    apply unique _ _ (valid _) ha
    intro i hi
    rw [prefix_eq _ _ hi]
    simp [extend, hi, take]
  · intro m hm
    simp only [decode, dif_pos hm]
    refine ⟨valid _, ?_⟩
    have ht (v : Fin d → Bool) : take (build (extend v)) = v := by
      funext i
      unfold take
      rw [prefix_eq _ _ i.isLt]
      simp [extend]
    rw [ht, Equiv.apply_symm_apply]

lemma same (n k : ℕ) (a b : ℕ → Bool) (h : ∀ i, i < n + k → a i = b i) :
    coboundary1 n k a = coboundary1 n k b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change xor (coboundary1 n k a) (a (n+k)) = xor (coboundary1 n k b) (b (n+k))
    rw [ih (fun i hi => h i (by omega)), h _ (by omega)]

lemma zeroTail (n k : ℕ) (a : ℕ → Bool) (h : ∀ i, n ≤ i → a i = false) :
    coboundary1 n k a = false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change xor (coboundary1 n k a) (a (n+k)) = false
    rw [ih, h _ (by omega)]
    rfl

lemma lastBit (n k : ℕ) (a : ℕ → Bool) :
    coboundary1 n (k+1) a = false ↔ coboundary1 n k a = a (n+k) := by
  change xor (coboundary1 n k a) (a (n+k)) = false ↔ _
  cases coboundary1 n k a <;> cases a (n+k) <;> decide

lemma fixed (n : ℕ) (a : ℕ → Bool) (h : IsH1Class n 0 a) : restrictClass n a = a := by
  funext i
  unfold restrictClass
  split
  · rfl
  · exact (h.1 i (by omega)).symm

lemma punctured (n k : ℕ) : HasCard (IsH1Class n (k+1)) (2 ^ (n+k)) := by
  let build := fun (a : ℕ → Bool) i =>
    if i < n+k then a i else if i = n+k then coboundary1 n k a else false
  have hp : ∀ a i, i < n+k → build a i = a i := by
    intro a i hi
    simp [build, hi]
  apply count _ _ build _ hp
  · intro a b ha hb h
    funext i
    rcases lt_trichotomy i (n+k) with hi | rfl | hi
    · exact h i hi
    · rw [← (lastBit n k a).mp ha.2, ← (lastBit n k b).mp hb.2]
      exact same n k a b h
    · rw [ha.1 i (by omega), hb.1 i (by omega)]
  · intro a
    constructor
    · intro i hi
      simp [build, show ¬ i < n+k by omega, show i ≠ n+k by omega]
    · rw [lastBit, same n k _ a (hp a)]
      simp [build]

end OMA.Aux_mo_260008

open OMA.S_mo_260008 OMA.Aux_mo_260008

theorem OMA.solution : type_of% @OMA.S_mo_260008.main := by
  intro n
  have ec : (2 - eulerChar n 0).toNat = n := by unfold eulerChar; omega
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · rintro ⟨a, _, h⟩
    change false = true at h
    contradiction
  · rw [ec]
    refine count _ _ (restrictClass n) ?_ ?_ ?_
    · intro a
      exact ⟨fun i hi => if_neg (by omega), rfl⟩
    · intro a i hi
      exact if_pos hi
    · intro a b ha hb h
      funext i
      by_cases hi : i < n
      · exact h i hi
      · rw [ha.1 i (by omega), hb.1 i (by omega)]
  · rintro (_ | k) hk
    · omega
    have e₁ : (1 - eulerChar n (k+1)).toNat = n+k := by unfold eulerChar; omega
    have e₂ : (2 - eulerChar n (k+1)).toNat = n+k+1 := by unfold eulerChar; omega
    have e₃ : (1 - eulerChar n (k+1+1)).toNat = n+k+1 := by unfold eulerChar; omega
    rw [e₁, e₂, e₃, pow_succ]
    refine ⟨?_, punctured n k, mul_comm _ _, ?_, ?_, ?_, mul_comm _ _⟩
    · let a := fun i : ℕ => decide (i = n+k)
      refine ⟨a, fun i hi => by simp [a, show i ≠ n+k by omega], ?_⟩
      have hz := same n k a (fun _ => false) (fun i hi => by simp [a, hi.ne])
      change xor (coboundary1 n k a) (a (n+k)) = true
      rw [hz, zeroTail n k _ (fun _ _ => rfl)]
      simp [a]
    · have hp : 0 < (2 : ℕ) ^ (n+k) := by positivity
      omega
    · intro a ha
      rw [fixed n a ha]
      exact ⟨fun i hi => ha.1 i (by omega), zeroTail n _ a ha.1⟩
    · intro a b ha hb h
      rwa [fixed n a ha, fixed n b hb] at h
  · intro b hb
    have hn : false = b n := (lastBit n 0 b).mp hb.2
    have h : IsH1Class n 0 b := by
      refine ⟨?_, rfl⟩
      intro i hi
      by_cases he : i = n
      · exact he.symm ▸ hn.symm
      · exact hb.1 i (by omega)
    exact ⟨b, h, fixed n b h⟩
  · unfold eulerChar
    congr 1
    omega
