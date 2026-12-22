import OMAStatements.S_mo_345761
import Mathlib

-- Problem: mo-345761
-- Upstream: https://mathoverflow.net/questions/345761
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped DirectSum MatrixGroups


open OMA.S_mo_345761 DirectSum
namespace OMA.Aux_mo_345761
variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] {k m : ℤ}

lemma proj (x : ⨁ n : ℤ, ModularForm Γ n) (h : ModularForm Γ m) (k : ℤ) :
    of (ModularForm Γ) k ((x * of _ m h) k) =
      of (ModularForm Γ) (k - m) (x (k - m)) * of _ m h := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp only [add_mul, DirectSum.add_apply, map_add, hx, hy]
  | of i a =>
    by_cases e : i = k - m
    · subst i
      rw [of_eq_same, of_mul_of]
      exact (show ∀ (j : ℤ) (b : ModularForm Γ j), j = k →
        of (ModularForm Γ) k (of (ModularForm Γ) j b k) = of _ j b from
        by rintro j b rfl; rw [of_eq_same]) _ _ (sub_add_cancel k m)
    · rw [of_mul_of, of_eq_of_ne _ _ _ (show k ≠ i + m by omega),
        of_eq_of_ne _ _ _ (Ne.symm e), map_zero, map_zero, zero_mul]

lemma ideal (f g : ModularForm Γ k) (h : ModularForm Γ m) :
    CongModForm f g h ↔ of (ModularForm Γ) k (f - g) ∈
      Ideal.span ({of (ModularForm Γ) m h} : Set (⨁ n : ℤ, ModularForm Γ n)) := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨_, hc.trans (mul_comm _ _)⟩
  · rintro ⟨x, hx⟩
    rw [mul_comm] at hx
    refine ⟨x (k - m), ?_⟩
    simpa only [← hx, of_eq_same] using proj x h k

lemma point {i : ℤ} (e : i + m = k) (a : ModularForm Γ i) (h : ModularForm Γ m)
    (b : ModularForm Γ k) :
    of (ModularForm Γ) k b = of _ i a * of _ m h ↔ ∀ z, b z = a z * h z := by
  subst k
  rw [of_mul_of, (of_injective _).eq_iff]
  exact ⟨fun he z => DFunLike.congr_fun he z, fun he => DFunLike.ext _ _ he⟩

lemma pt (f g : ModularForm Γ k) (h : ModularForm Γ m) :
    CongModForm f g h ↔ ∃ c : ModularForm Γ (k - m), ∀ z, f z - g z = c z * h z :=
  exists_congr fun c => point (sub_add_cancel k m) c h (f - g)

end OMA.Aux_mo_345761

open OMA.Aux_mo_345761 ModularForm MatrixGroups

theorem OMA.solution : type_of% @OMA.S_mo_345761.main := by
  refine ⟨?_, fun _ _ _ _ f g h => ideal f g h, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro Γ inst k m h
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro f
      exact ⟨0, by simp⟩
    · rintro f g ⟨c, hc⟩
      exact ⟨-c, by rw [← neg_sub, map_neg, hc, map_neg, neg_mul]⟩
    · rintro f g u ⟨c, hc⟩ ⟨d, hd⟩
      exact ⟨c + d, by rw [← sub_add_sub_cancel f g u, map_add, hc, hd, map_add, add_mul]⟩
    · rintro f g u v ⟨c, hc⟩ ⟨d, hd⟩
      exact ⟨c + d, by rw [add_sub_add_comm, map_add, hc, hd, map_add, add_mul]⟩
    · rintro a f g ⟨c, hc⟩
      exact ⟨a • c, by rw [← smul_sub, of_smul, hc, of_smul, smul_mul_assoc]⟩
  · intro Γ inst k l m ne f g h
    constructor
    · rw [Ideal.mem_span_singleton]
      rintro ⟨x, hx⟩
      rw [mul_comm] at hx
      constructor
      · refine ⟨x (k - m), ?_⟩
        simpa only [← hx, DirectSum.sub_apply, of_eq_same, of_eq_of_ne _ _ _ ne,
          sub_zero] using proj x h k
      · refine ⟨-x (l - m), ?_⟩
        have hp := proj x h l
        rw [← hx, DirectSum.sub_apply, of_eq_same, of_eq_of_ne _ _ _ ne.symm,
          zero_sub, map_neg] at hp
        rw [sub_zero, map_neg, neg_mul, ← hp, neg_neg]
    · rw [ideal, ideal, sub_zero, sub_zero]
      exact fun ⟨a, b⟩ => Ideal.sub_mem _ a b
  · intro k m lt f g h
    constructor
    · rintro ⟨c, hc⟩
      have cz : c = 0 := DFunLike.coe_injective
        (ModularFormClass.levelOne_neg_weight_eq_zero (sub_neg.mpr lt) c)
      apply sub_eq_zero.mp
      apply of_injective k
      rw [hc, cz, map_zero, zero_mul, map_zero]
    · rintro rfl
      exact ⟨0, by simp⟩
  · intro k f g
    constructor
    · rw [pt]
      constructor
      · rintro ⟨c, hc⟩
        refine ⟨CuspForm.ofMulDiscriminant c, DFunLike.ext _ _ fun z => ?_⟩
        exact (mul_comm _ _).trans (hc z).symm
      · rintro ⟨c, hc⟩
        refine ⟨CuspForm.discriminantEquiv c, fun z => ?_⟩
        change (f - g) z = _
        rw [← hc, mul_comm]
        exact (discriminant_mul_discriminantEquiv_apply c z).symm
    · rw [isCuspForm_iff_coeffZero_eq_zero, FunLike.coe_sub,
        ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL, map_sub, sub_eq_zero]
  · rw [pt]
    refine ⟨(1728 : ℂ) • (1 : ModularForm 𝒮ℒ 0), fun z => ?_⟩
    change E₄ z ^ 3 - E₆ z ^ 2 = (1728 : ℂ) * 1 * ModularForm.discriminant z
    rw [discriminant_eq_E₄_cube_sub_E₆_sq]
    ring
  · rw [pt]
    refine ⟨E₄.pow 2, fun z => ?_⟩
    change (1728 : ℂ) * ModularForm.discriminant z - -(E₆ z ^ 2) = E₄ z ^ 2 * E₄ z
    rw [discriminant_eq_E₄_cube_sub_E₆_sq]
    ring
  · rw [pt]
    refine ⟨-E₆, fun z => ?_⟩
    change (1728 : ℂ) * ModularForm.discriminant z - E₄ z ^ 3 = -E₆ z * E₆ z
    rw [discriminant_eq_E₄_cube_sub_E₆_sq]
    ring
  · intro Γ inst k m f h
    rw [Ideal.mem_span_singleton]
    exact ⟨of (ModularForm Γ) k f, by rw [sub_mul, one_mul, mul_comm]⟩
