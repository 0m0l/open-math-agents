import OMAStatements.S_mo_175779
import Mathlib

-- Problem: mo-175779
-- Upstream: https://mathoverflow.net/questions/175779
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_175779
open OMA.S_mo_175779
variable {K X : Type} [Field K]

def chart : Option K → P1 K
  | none => Quotient.mk (p1Setoid K) ⟨(1, 0), by simp⟩
  | some a => Quotient.mk (p1Setoid K) ⟨(a, 1), by simp⟩

lemma onto : Function.Surjective (chart (K := K)) := by
  intro p
  induction p using Quotient.inductionOn with
  | _ u =>
    obtain ⟨⟨a,b⟩, h⟩ := u
    by_cases hb : b = 0
    · subst b
      refine ⟨none, Quotient.sound ?_⟩
      exact ⟨a, fun ha => h (Prod.ext ha rfl), mul_one _, mul_zero _⟩
    · refine ⟨some (a / b), Quotient.sound ?_⟩
      exact ⟨b, hb, mul_div_cancel₀ _ hb, mul_one _⟩

lemma inj : Function.Injective (chart (K := K)) := by
  intro i j h
  cases i <;> cases j <;> try rfl
  all_goals
    simp only [chart] at h
    obtain ⟨c,hc,h₁,h₂⟩ := Quotient.exact h
  all_goals simp at h₁ h₂ <;> simp_all

lemma full (s t : X → K) (x : X) (h : s x = 0 ∧ t x = 0) (p : P1 K) :
    inPencilGraph s t x p := by
  induction p using Quotient.inductionOn with
  | _ u =>
    change u.val.1 * s x + u.val.2 * t x = 0
    simp [h.1,h.2]

lemma single (s t : X → K) (x : X) (h : s x ≠ 0 ∨ t x ≠ 0) :
    ∃! p : P1 K, inPencilGraph s t x p := by
  have inf : inPencilGraph s t x (chart none) ↔ s x = 0 := by
    change (1 : K) * s x + 0 * t x = 0 ↔ _
    simp
  have aff (a : K) : inPencilGraph s t x (chart (some a)) ↔ a * s x + t x = 0 := by
    change a * s x + 1 * t x = 0 ↔ _
    simp
  by_cases hs : s x = 0
  · refine ⟨chart none, inf.mpr hs, ?_⟩
    intro p hp
    obtain ⟨_ | a, rfl⟩ := onto p
    · rfl
    · exact ((h.resolve_left (by simp [hs])) (by simpa [hs] using (aff a).mp hp)).elim
  · refine ⟨chart (some (-t x / s x)), (aff _).mpr ?_, ?_⟩
    · rw [div_mul_cancel₀ _ hs, neg_add_cancel]
    intro p hp
    obtain ⟨_ | a, rfl⟩ := onto p
    · exact (hs (inf.mp hp)).elim
    · have ha : a = -t x / s x := (eq_div_iff hs).mpr (eq_neg_of_add_eq_zero_left ((aff a).mp hp))
      rw [ha]

end OMA.Aux_mo_175779

open OMA.S_mo_175779 OMA.Aux_mo_175779

theorem OMA.solution : type_of% @OMA.S_mo_175779.main := by
  refine ⟨fun K X _ s t => ⟨single s t, full s t⟩, ?_, ?_, ?_⟩
  · intro K X _ s t
    refine ⟨full s t, ?_⟩
    intro x p q hn hp hq
    by_contra h
    exact hn ((single s t x (by tauto)).unique hp hq)
  · intro K V _ _ hv s t f g
    constructor
    · intro h a b _ hz
      obtain ⟨v⟩ := hv
      have h0 := hz v 0 0
      have h1 := hz v 1 0
      have h2 := hz v 0 1
      simp only [zero_mul, one_mul, add_zero] at h0 h1 h2
      rw [h0, zero_add] at h1 h2
      exact h.elim (fun hs => hs h1) (fun ht => ht h2)
    · rintro ⟨rfl,rfl⟩
      constructor
      · intro h a b he
        by_contra hn
        apply h a b (by simpa using hn)
        intro v u w
        simp [he v]
      · intro h a b hn he
        have hab := h a b (fun v => by simpa using he v 0 0)
        exact hn (Prod.ext hab.1 hab.2)
  · intro K X _ _ _ _ _ s t
    classical
    let e : Option K ≃ P1 K := Equiv.ofBijective chart ⟨inj, onto⟩
    let : Fintype (P1 K) := Fintype.ofEquiv _ e
    have hc : Fintype.card (P1 K) = Fintype.card K + 1 := by
      rw [← Fintype.card_congr e, Fintype.card_option]
    refine ⟨inferInstance, inferInstance, inferInstance, hc, ?_⟩
    rw [Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype (inPencilGraph s t)),
      Fintype.card_sigma]
    have fiber (x : X) : Fintype.card {p // inPencilGraph s t x p} =
        1 + (if s x = 0 ∧ t x = 0 then Fintype.card K else 0) := by
      rw [Fintype.card_subtype]
      split
      · next h => simp [full s t x h, hc, Nat.add_comm]
      · next h =>
          obtain ⟨p,hp,hu⟩ := single s t x (by tauto)
          have he : Finset.univ.filter (inPencilGraph s t x) = {p} := by
            ext q
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨hu q, fun eq => eq.symm ▸ hp⟩
          rw [he, Finset.card_singleton, add_zero]
    simp_rw [fiber]
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Fintype.card_subtype]
    simp [Nat.mul_comm]

