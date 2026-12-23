import OMAStatements.S_mo_339690
import Mathlib

-- Problem: mo-339690
-- Upstream: https://mathoverflow.net/questions/339690
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_339690

namespace OMA.Aux_mo_339690

lemma necessary {G : Type} [AddCommGroup G] (ψ : G →+ ZMod 2) (χ : G →+ ZMod 4)
    (h : IsDual4Lift ψ χ) : VanishesOnTwoTorsion ψ := by
  intro g hg
  have e := h g
  rw [← map_add, hg, map_zero] at e
  exact (show ∀ x : ZMod 2, 0 = embed2 x → x = 0 by decide) _ e

lemma bound {D a b c : ℤ} (h : IsReducedForm D a b c) : 3 * a ^ 2 ≤ D := by
  obtain ⟨e, ha, hc, hl, hr, _⟩ := h
  nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hc),
    mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ a + b by omega)]

end OMA.Aux_mo_339690

open OMA.Aux_mo_339690

theorem OMA.solution : type_of% @OMA.S_mo_339690.main := by
  refine ⟨⟨fun _ _ ψ χ => necessary ψ χ, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro m hm ψ
    let : NeZero m := ⟨by omega⟩
    constructor
    · rintro ⟨χ, h⟩
      exact necessary ψ χ h
    intro h
    suffices ∃ χ : ZMod m →+ ZMod 4, χ 1 + χ 1 = embed2 (ψ 1) by
      obtain ⟨χ, e⟩ := this
      refine ⟨χ, fun g => ?_⟩
      have eg : g.val • (1 : ZMod m) = g := by simp [nsmul_eq_mul]
      conv_lhs => rw [← eg, map_nsmul, ← smul_add, e]
      conv_rhs => rw [← eg, map_nsmul, map_nsmul]
    by_cases hz : ψ 1 = 0
    · exact ⟨0, by simp [hz]⟩
    have ho : ψ 1 = 1 := (show ∀ x : ZMod 2, x ≠ 0 → x = 1 by decide) _ hz
    have aux (n : ℕ) (hn : m ∣ 2 * n) : 2 ∣ n := by
      have e := h (n • (1 : ZMod m)) (by
        rw [← two_nsmul, smul_smul, nsmul_eq_mul, mul_one]
        exact (ZMod.natCast_eq_zero_iff _ _).mpr hn)
      rw [map_nsmul, ho, nsmul_eq_mul, mul_one] at e
      exact (ZMod.natCast_eq_zero_iff _ _).mp e
    have he := aux m (dvd_mul_left _ _)
    have hd := aux (m / 2) (by rw [Nat.mul_div_cancel' he])
    have hf : 4 ∣ m := by omega
    refine ⟨(ZMod.castHom hf (ZMod 4)).toAddMonoidHom, ?_⟩
    change ZMod.castHom hf (ZMod 4) 1 + ZMod.castHom hf (ZMod 4) 1 = _
    rw [map_one, ho]
    decide
  · intro A B _ _ ψ
    constructor
    · rintro ⟨χ, h⟩
      exact ⟨⟨χ.comp (AddMonoidHom.inl A B), fun x => h (x, 0)⟩,
        ⟨χ.comp (AddMonoidHom.inr A B), fun y => h (0, y)⟩⟩
    rintro ⟨⟨f, hf⟩, ⟨g, hg⟩⟩
    refine ⟨f.coprod g, ?_⟩
    rintro ⟨x, y⟩
    change f x + g y + (f x + g y) = _
    rw [add_add_add_comm, hf, hg, ← map_add]
    change embed2 (ψ (x, 0) + ψ (0, y)) = _
    rw [← map_add]
    simp
  · intro m _
    constructor
    · rintro ⟨χ, hs⟩
      obtain ⟨x, hx⟩ := hs 1
      have e := map_nsmul χ m x
      rw [hx, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero,
        nsmul_eq_mul, mul_one] at e
      exact (ZMod.natCast_eq_zero_iff _ _).mp e.symm
    exact fun h => ⟨(ZMod.castHom h (ZMod 4)).toAddMonoidHom, ZMod.castHom_surjective h⟩
  · intro t R h
    have rows (i : Fin t) : ∑ j, R i j = 0 := by
      rw [← Finset.add_sum_erase _ (R i) (Finset.mem_univ i), ← h i]
      exact (show ∀ x : ZMod 2, x + x = 0 by decide) _
    refine ⟨rows, ?_, ?_⟩
    · funext i
      simpa [Matrix.mulVec, dotProduct] using rows i
    intro v
    have one (i : Fin t) :
        ∑ j ∈ Finset.univ.filter (fun j => v j = 1), R i j = R.mulVec v i := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      change (if v j = 1 then R i j else 0) = R i j * v j
      exact (show ∀ x y : ZMod 2, (if x = 1 then y else 0) = y * x by decide) _ _
    have zero (i : Fin t) :
        ∑ j ∈ Finset.univ.filter (fun j => v j = 0), R i j = R.mulVec v i := by
      have e := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j => v j = 1) (R i)
      have eq : Finset.univ.filter (fun j => ¬ v j = 1) =
          Finset.univ.filter (fun j => v j = 0) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (show ∀ x : ZMod 2, x ≠ 1 ↔ x = 0 by decide) _
      rw [eq, rows, one] at e
      exact (show ∀ x y : ZMod 2, x + y = 0 → y = x by decide) _ _ e
    simp only [IsRedeiSplitting, one, zero, funext_iff, Pi.zero_apply]
    constructor
    · rintro ⟨h₀, h₁⟩ i
      rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) (v i) with e | e
      · exact h₀ i e
      · exact h₁ i e
    exact fun e => ⟨fun i _ => e i, fun i _ => e i⟩
  · refine ⟨?_, by decide, by decide, ?_, by decide, ?_, ⟨6, by decide⟩,
      ⟨1, by decide⟩, ?_, ⟨1, by decide⟩, by decide⟩
    all_goals
      intro a b c
      simp only [Prod.mk.injEq]
      constructor
      · intro h
        have ha := bound h
        obtain ⟨e, hp, hc, hl, hr, ht⟩ := h
        have hu : a ≤ 4 := by nlinarith
        interval_cases a <;> norm_num at hl hr e <;>
          interval_cases b <;> norm_num at e <;> omega
      · intro h
        repeat' apply Or.elim h <;> clear h <;> intro h
        all_goals obtain ⟨rfl, rfl, rfl⟩ := h
        all_goals norm_num [IsReducedForm]
  · refine ⟨?_, by decide, by decide, ⟨18, by decide⟩⟩
    rintro p inst hp a ha ⟨x, rfl⟩
    have hx : x ≠ 0 := by
      intro e
      simp [e] at ha
    rw [← pow_mul, show 4 * ((p - 1) / 4) = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hx
