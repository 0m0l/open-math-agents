import OMAStatements.S_mo_332530
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases

namespace OMA.Mo332530

private theorem unit_two (u : ZMod 2) (h : ∃ v : ZMod 2, u * v = 1) : u = 1 := by
  obtain ⟨v, hv⟩ := h
  fin_cases u <;> fin_cases v <;> first
    | rfl
    | exact False.elim (by revert hv; decide)

private theorem odd_unit (p : ℕ) (hp : Nat.Prime p) :
    (∃ u : ZMod p, (∃ v : ZMod p, u * v = 1) ∧ u ≠ 1) ↔ p % 2 = 1 := by
  constructor
  · rintro ⟨u, hu, hne⟩
    rcases hp.eq_two_or_odd with rfl | ho
    · exact (hne (unit_two u hu)).elim
    · exact ho
  · intro ho
    let : Fact p.Prime := ⟨hp⟩
    let : Fact (1 < p) := ⟨hp.one_lt⟩
    refine ⟨-1, ⟨-1, by simp⟩, ?_⟩
    intro he
    rcases (ZMod.neg_eq_self_iff (1 : ZMod p)).mp he with hz | he
    · exact one_ne_zero hz
    · rw [ZMod.val_one] at he
      omega

private theorem kernel_action {p : ℕ} (a b c d k : ZMod p)
    (h : ∀ x y : ZMod p, c * x + d * y = y)
    (hd : a * d - b * c = k) (x : ZMod p) :
    (a * x + b * 0, c * x + d * 0) = (k * x, 0) := by
  have hc : c = 0 := by simpa using h 1 0
  have hd' : d = 1 := by simpa using h 0 1
  have ha : a = k := by simpa [hc, hd'] using hd
  simp [ha, hc]

end OMA.Mo332530

open OMA.Mo332530 in
theorem OMA.solution : type_of% @OMA.S_mo_332530.main := by
  refine ⟨odd_unit, unit_two, ?_, ?_, ?_⟩
  · intro p hp I ρ χ
    dsimp only
    intro hπ hχ
    let : Fact p.Prime := ⟨hp⟩
    have hk (σ : I) (x : ZMod p) :
        ((ρ σ).1 * x + (ρ σ).2.1 * 0,
          (ρ σ).2.2.1 * x + (ρ σ).2.2.2 * 0) = (χ σ * x, 0) :=
      kernel_action _ _ _ _ _ (fun x y => hπ σ (x, y)) (hχ σ) x
    refine ⟨hk, ?_⟩
    intro ho hs
    obtain ⟨u, hu, hne⟩ := (odd_unit p hp).mpr ho
    obtain ⟨σ, hσ⟩ := hs u hu
    have hσne : χ σ ≠ 1 := by rwa [hσ]
    have reach (x : ZMod p) : ∃ t : ZMod p, χ σ * t - t = x := by
      refine ⟨(χ σ - 1)⁻¹ * x, ?_⟩
      calc
        χ σ * ((χ σ - 1)⁻¹ * x) - (χ σ - 1)⁻¹ * x =
            (χ σ - 1) * ((χ σ - 1)⁻¹ * x) := by rw [sub_mul, one_mul]
        _ = x := by rw [← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hσne), one_mul]
    refine ⟨⟨σ, (1, 0), rfl, ?_⟩, ?_, ?_⟩
    · intro he
      rw [hk] at he
      exact hσne (by simpa using congrArg Prod.fst he)
    · rintro ⟨x, y⟩
      constructor
      · intro hy
        change y = 0 at hy
        subst y
        obtain ⟨t, ht⟩ := reach x
        refine ⟨σ, (t, 0), ?_⟩
        dsimp only
        rw [show (ρ σ).1 * t + (ρ σ).2.1 * 0 = χ σ * t from
          congrArg Prod.fst (hk σ t)]
        rw [show (ρ σ).2.2.1 * t + (ρ σ).2.2.2 * 0 = 0 from
          congrArg Prod.snd (hk σ t), ht, sub_self]
      · rintro ⟨τ, v, hv⟩
        have hy := congrArg Prod.snd hv
        simpa only [hπ τ v, sub_self] using hy.symm
    · intro W addW zeroW hleft hcancel f hf
      constructor
      · intro hi
        have hz (x : ZMod p) : f (x, 0) = zeroW := by
          obtain ⟨t, ht⟩ := reach x
          have ht' : t + x = χ σ * t := by
            rw [← ht, add_comm, sub_add_cancel]
          apply hcancel (f (t, 0))
          rw [← hf (t, 0) (x, 0)]
          have he := hi σ (t, 0)
          rw [hk] at he
          simpa [ht'] using he
        refine ⟨fun y => f (0, y), ?_, ?_, ?_⟩
        · intro y₁ y₂
          simpa using hf (0, y₁) (0, y₂)
        · rintro ⟨x, y⟩
          simpa [hz x, hleft] using hf (x, 0) (0, y)
        · intro g' hg' y
          exact (hg' (0, y)).symm
      · rintro ⟨g, _, hg, _⟩ τ v
        rw [hg, hg v, hπ]
  · intro I ρ χ
    dsimp only
    intro hπ hχ hu σ x
    have hk := kernel_action _ _ _ _ _ (fun x y => hπ σ (x, y)) (hχ σ) x
    simpa [unit_two (χ σ) (hu σ)] using hk
  · refine ⟨Unit, fun _ => (1, 0, 0, 1), fun _ => 1, ?_⟩
    dsimp only
    refine ⟨by simp, by simp, ?_, by simp, ?_⟩
    · intro u hu
      exact ⟨(), (unit_two u hu).symm⟩
    · rintro ⟨g, hg⟩
      have he : ((0, 0) : ZMod 2 × ZMod 2) = (1, 0) :=
        (hg (0, 0)).trans (hg (1, 0)).symm
      exact zero_ne_one (congrArg Prod.fst he)
