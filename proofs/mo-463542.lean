import OMAStatements.S_mo_463542
import Mathlib

open OMA.S_mo_463542
open scoped BigOperators

namespace OMA.P_mo_463542

lemma sum_eq {M : Type} [AddCommMonoid M] (m : ℕ) (f : Fin m → M) :
    hodgeSum m f = ∑ i, f i := by
  induction m with
  | zero => simp [hodgeSum]
  | succ m ih => rw [hodgeSum, ih, Fin.sum_univ_castSucc]

lemma collapse (k V : Type) [Field k] [AddCommGroup V] [Module k V]
    (n : ℕ) (hn : 1 ≤ n) (π : Fin (n + 1) → (V × V) → V × V)
    (B : (V × V) → (V × V) → k × k)
    (D : IsHodgeDecomp k n π) (P : IsHodgePairing k n π B) (v : V)
    (h0 : ∀ w, B (v, 0) (π (Fin.last n) w) = 0)
    (h1 : ∀ w, B (v, 0) (π ⟨n - 1, by omega⟩ w) = 0) :
    HasConiveau π 2 v := by
  have decomp (z : V × V) : (∑ i, π i z) = z := by
    rw [← sum_eq]
    exact D.2.2.1 z
  let left (w : V × V) : (V × V) →+ (k × k) :=
    { toFun := fun z => B z w
      map_zero' := by simpa using (P.2.2.1 (0 : k) (0 : V × V) w).1
      map_add' := fun a b => P.1 a b w }
  let right (z : V × V) : (V × V) →+ (k × k) :=
    { toFun := B z
      map_zero' := by simpa using (P.2.2.1 (0 : k) z (0 : V × V)).2
      map_add' := P.2.1 z }
  have low (p : Fin (n + 1)) (hp : p.val < 2) : π p (v, 0) = 0 := by
    have orth (w : V × V) : B (v, 0) (π (Fin.rev p) w) = 0 := by
      have er : (Fin.rev p).val = n - p.val := by simp [Fin.val_rev]
      rcases (show p.val = 0 ∨ p.val = 1 by omega) with e | e
      · rw [show Fin.rev p = Fin.last n by apply Fin.ext; simp [er, e]]
        exact h0 w
      · rw [show Fin.rev p = (⟨n - 1, by omega⟩ : Fin (n + 1)) by
          apply Fin.ext
          simpa [e] using er]
        exact h1 w
    apply P.2.2.2.2.2
    intro w
    change right (π p (v, 0)) w = 0
    rw [← decomp w, map_sum]
    apply Finset.sum_eq_zero
    intro q _
    change B (π p (v, 0)) (π q w) = 0
    by_cases e : p.val + q.val = n
    · have eq : q = Fin.rev p := by
        apply Fin.ext
        simp [Fin.val_rev]
        omega
      have h : left (π q w) (v, 0) = 0 := by
        change B (v, 0) (π q w) = 0
        rw [eq]
        exact orth w
      have hsum : left (π q w) (∑ i, π i (v, 0)) = 0 := by
        rw [decomp]
        exact h
      rw [map_sum, Finset.sum_eq_single p] at hsum
      · exact hsum
      · intro j _ hj
        exact P.2.2.2.2.1 j q _ _ (by
          intro he
          apply hj
          apply Fin.ext
          omega)
      · simp
    · exact P.2.2.2.2.1 p q _ _ e
  intro p hp
  rcases hp with hp | hp
  · exact low p hp
  · have h := low (Fin.rev p) (by simpa [Fin.val_rev] using hp)
    have hc := D.2.2.2 (Fin.rev p) (v, 0)
    change π p (v, 0) = (0, 0)
    simpa [h, cConj] using hc.symm

set_option maxHeartbeats 2000000 in
lemma k3 (k : Type) [Field k] (h2 : (2 : k) ≠ 0) :
    IsHodgeDecomp k 2 (@k3Proj k _) ∧
    IsHodgePairing k 2 (@k3Proj k _) (@k3Pair k _) ∧
    ∃ h : Fin 3 → k, h ≠ 0 ∧ HasConiveau (@k3Proj k _) 1 h ∧
      ¬ HasConiveau (@k3Proj k _) 2 h := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro p
    refine ⟨?_, ?_, ?_⟩
    all_goals
      intros
      fin_cases p <;> apply Prod.ext <;> funext j <;> fin_cases j <;>
        simp [k3Proj, mulI, smul_eq_mul, Fin.instOfNat, Fin.ofNat, h2] <;>
        first | rfl | ring
  · intro p q z
    fin_cases p <;> fin_cases q <;> apply Prod.ext <;> funext j <;> fin_cases j <;>
      simp [k3Proj, Fin.mk.injEq, Fin.instOfNat, Fin.ofNat, h2] <;>
      first | rfl | (field_simp [h2] <;> ring) | ring
  · intro z
    apply Prod.ext <;> funext j <;> fin_cases j <;>
      dsimp [hodgeSum, k3Proj, Fin.castSucc, Fin.last] <;> simp <;>
      (try field_simp [h2]) <;> ring
    all_goals rfl
  · intro p z
    fin_cases p <;> apply Prod.ext <;> funext j <;> fin_cases j <;>
      simp [k3Proj, cConj, Fin.rev, Fin.instOfNat, Fin.ofNat, h2] <;>
      first | rfl | ring
  · intros
    apply Prod.ext <;> simp [k3Pair] <;> ring
  · intros
    apply Prod.ext <;> simp [k3Pair] <;> ring
  · intros
    constructor <;> apply Prod.ext <;> simp [k3Pair, smul_eq_mul] <;> ring
  · intros
    constructor <;> apply Prod.ext <;> simp [k3Pair, mulI] <;> ring
  · intro p q z w h
    fin_cases p <;> fin_cases q
    all_goals first | exact (h rfl).elim |
      (apply Prod.ext <;> dsimp [k3Pair, k3Proj] <;> simp <;> ring)
  · intro z hz
    apply Prod.ext <;> funext i <;> fin_cases i
    all_goals
      first
      | simpa [k3Pair, Fin.mk.injEq] using congrArg Prod.fst
          (hz ((fun j => if j = (0 : Fin 3) then 1 else 0), 0))
      | simpa [k3Pair, Fin.mk.injEq] using congrArg Prod.fst
          (hz ((fun j => if j = (1 : Fin 3) then 1 else 0), 0))
      | simpa [k3Pair, Fin.mk.injEq] using congrArg Prod.fst
          (hz ((fun j => if j = (2 : Fin 3) then 1 else 0), 0))
      | simpa [k3Pair, Fin.mk.injEq] using congrArg Prod.snd
          (hz ((fun j => if j = (0 : Fin 3) then 1 else 0), 0))
      | simpa [k3Pair, Fin.mk.injEq] using congrArg Prod.snd
          (hz ((fun j => if j = (1 : Fin 3) then 1 else 0), 0))
      | simpa [k3Pair, Fin.mk.injEq] using congrArg Prod.snd
          (hz ((fun j => if j = (2 : Fin 3) then 1 else 0), 0))
  · let h : Fin 3 → k := fun j => if j = 2 then 1 else 0
    refine ⟨h, ?_, ?_, ?_⟩
    · intro e
      have he := congrFun e 2
      simpa [h] using he
    · intro p hp
      fin_cases p
      · apply Prod.ext <;> funext j <;> fin_cases j <;> simp [h, k3Proj, Fin.mk.injEq]
      · exact (by decide : ¬ ((1 : ℕ) < 1 ∨ 2 - 1 < 1)) hp |>.elim
      · apply Prod.ext <;> funext j <;> fin_cases j <;> simp [h, k3Proj, Fin.mk.injEq]
    · intro hh
      have e := hh (1 : Fin 3) (Or.inl (by decide))
      have he := congrArg (fun z : (Fin 3 → k) × (Fin 3 → k) => z.1 2) e
      change (1 : k) = 0 at he
      exact one_ne_zero he

end OMA.P_mo_463542

open OMA.P_mo_463542

theorem OMA.solution : type_of% @OMA.S_mo_463542.main := by
  refine ⟨?_, ?_, ?_, k3⟩
  · intro k V _ _ _ n hn π B D P v h0 h1
    have h := collapse k V n hn π B D P v h0 h1
    exact ⟨h, ⟨fun hh p hp => hh p (by omega), fun _ => h⟩⟩
  · intro k V _ _ _ n hn π D v h
    have e := D.2.2.1 (v, 0)
    rw [sum_eq, Finset.sum_eq_zero (fun i _ => h i (by omega))] at e
    exact (congrArg Prod.fst e).symm
  · intro k V _ _ _ n hn π B D P v w0 w1 h0 hs hv
    have e0 : B (v, 0) w0 = 0 := by simpa using hv 0 0
    have e1 (ξ : V × V) : B (v, 0) (w1 ξ) = 0 := by
      simpa [P.2.1, e0] using hv ξ 1
    refine ⟨e0, e1, collapse k V n hn π B D P v h0 (fun w => ?_)⟩
    obtain ⟨ξ, e⟩ := hs w
    rw [← e]
    exact e1 ξ
