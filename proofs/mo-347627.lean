import OMAStatements.S_mo_347627
import Mathlib
open OMA.S_mo_347627
theorem OMA.solution : type_of% @OMA.S_mo_347627.main := by
  have mc (k : ℤ) i : cartan (mult k) i = 0 := by fin_cases i <;> simp [cartan, mult, gamma] <;> ring
  have pc (x : Lattice) : PositiveImaginary x ↔ ∃ k : ℤ, 0 < k ∧ x = mult k := by
    refine ⟨fun h => ?_, fun ⟨k, hk, e⟩ => e ▸ .base ?_⟩
    · induction h with
      | @base x h =>
        obtain ⟨hn, hp, _, hc⟩ := h
        simp [Fin.forall_fin_succ, cartan] at hc
        have he : x = mult (x 7) := by funext i; fin_cases i <;> simp [mult, gamma] <;> omega
        refine ⟨x 7, (hp 7).lt_of_ne fun hz => hn ?_, he⟩
        rw [he, ← hz]; funext i; exact zero_mul _
      | step i _ ih =>
        obtain ⟨k, hk, rfl⟩ := ih
        exact ⟨k, hk, funext fun j => by simp [reflect, mc]⟩
    · have hp (i : Fin 9) : 0 < mult k i := mul_pos hk (by fin_cases i <;> decide)
      refine ⟨fun h => (hp 0).ne' (congrFun h 0), fun i => (hp i).le, fun i j _ _ => ?_, fun i => (mc k i).le⟩
      have s (a b : Fin 9) (h : adj a b) : Relation.ReflTransGen (fun a b => adj a b ∧ mult k a ≠ 0 ∧ mult k b ≠ 0) a b := .single ⟨h, (hp a).ne', (hp b).ne'⟩
      have p (i : Fin 9) : Relation.ReflTransGen (fun a b => adj a b ∧ mult k a ≠ 0 ∧ mult k b ≠ 0) 0 i := by
        have a2 := (s 0 1 (by simp [adj])).trans (s 1 2 (by simp [adj]))
        have a3 := a2.trans (s 2 3 (by simp [adj]))
        have a4 := a3.trans (s 3 4 (by simp [adj]))
        have a5 := a4.trans (s 4 5 (by simp [adj]))
        have a6 := a5.trans (s 5 6 (by simp [adj]))
        fin_cases i
        exacts [.refl, s 0 1 (by simp [adj]), a2, a3, a4, a5, a6, a6.trans (s 6 7 (by simp [adj])), a2.trans (s 2 8 (by simp [adj]))]
      exact (Relation.ReflTransGen.mono (fun a b (h : adj b a ∧ _ ∧ _) => ⟨by have := h.1; unfold adj at *; tauto, h.2.2, h.2.1⟩) _ _ (Relation.ReflTransGen.swap _ _ (p i))).trans (p j)
  have nm (k : ℤ) : -mult k = mult (-k) := funext fun i => by simp [mult]
  refine ⟨fun x => ?_, fun k => by simp [degree, mult, gamma, mul_comm]⟩
  rw [Imaginary, pc, pc]
  constructor
  · rintro (⟨k, hk, h⟩ | ⟨k, hk, h⟩)
    · exact ⟨k, hk.ne', h⟩
    · exact ⟨-k, by omega, by rw [← nm, ← h, neg_neg]⟩
  · rintro ⟨k, hk, rfl⟩
    rcases lt_or_gt_of_ne hk with h | h
    · exact .inr ⟨-k, by omega, nm k⟩
    · exact .inl ⟨k, h, rfl⟩
