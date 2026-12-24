import OMAStatements.S_mo_313430
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_313430

section
variable (P : Type) [Group P] (θ : P →* ℤˣ) (f : P)
      (hcen : ∀ g : P, f * g = g * f) (hsq : f * f = 1) (hθ : θ f = 1)

lemma act_apply (k : Multiplicative (ZMod 4)) (g : P) :
    pinAction P θ f hcen hsq hθ k g =
      if thetaPinMinus1 k = 1 then g else if θ g = 1 then g else f * g := by
  by_cases h : thetaPinMinus1 k = 1
  · simp [pinAction, h]
  · simp only [pinAction, MonoidHom.coe_mk, OneHom.coe_mk, if_neg h]
    rfl

lemma gen_sq : diagGen P θ f hcen hsq hθ * diagGen P θ f hcen hsq hθ = 1 := by
  apply SemidirectProduct.ext
  · simp only [diagGen, SemidirectProduct.mul_left, act_apply, hθ, if_true, ite_self, hsq]
    rfl
  · rw [SemidirectProduct.mul_right]
    change Multiplicative.ofAdd (2 : ZMod 4) * Multiplicative.ofAdd (2 : ZMod 4) = 1
    decide

lemma gen_comm (x : P ⋊[pinAction P θ f hcen hsq hθ] Multiplicative (ZMod 4)) :
    diagGen P θ f hcen hsq hθ * x = x * diagGen P θ f hcen hsq hθ := by
  have h2 : thetaPinMinus1 (Multiplicative.ofAdd 2) = 1 := by decide
  apply SemidirectProduct.ext
  · simp only [diagGen, SemidirectProduct.mul_left, act_apply, hθ, if_true, ite_self, h2, hcen]
  · simp only [SemidirectProduct.mul_right]
    exact mul_comm _ _

lemma mem_diag (x : P ⋊[pinAction P θ f hcen hsq hθ] Multiplicative (ZMod 4)) :
    x ∈ diagSubgroup P θ f hcen hsq hθ ↔ x = 1 ∨ x = diagGen P θ f hcen hsq hθ := by
  constructor
  · rintro ⟨n, rfl⟩
    have h2 : diagGen P θ f hcen hsq hθ ^ (2 : ℤ) = 1 := by
      rw [zpow_two, gen_sq]
    rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
    · left; simp only [zpow_mul, h2, one_zpow]
    · right; simp only [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact Subgroup.mem_zpowers _

lemma diag_normal : (diagSubgroup P θ f hcen hsq hθ).Normal := by
  constructor
  intro n hn g
  rw [mem_diag] at hn
  rcases hn with rfl | rfl
  · simp
  · rw [← gen_comm, mul_inv_cancel_right]
    exact Subgroup.mem_zpowers _

noncomputable def lft (p : P) : P ⋊[pinAction P θ f hcen hsq hθ] Multiplicative (ZMod 4) :=
  ⟨p, if θ p = 1 then 1 else Multiplicative.ofAdd 1⟩

lemma lft_mul (p q : P) :
    lft P θ f hcen hsq hθ p * lft P θ f hcen hsq hθ q = lft P θ f hcen hsq hθ (p * q) ∨
    lft P θ f hcen hsq hθ p * lft P θ f hcen hsq hθ q =
      lft P θ f hcen hsq hθ (p * q) * diagGen P θ f hcen hsq hθ := by
  have h1 : thetaPinMinus1 (Multiplicative.ofAdd 1) = -1 := by decide
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  rcases Int.units_eq_one_or (θ p) with hp | hp <;>
    rcases Int.units_eq_one_or (θ q) with hq | hq
  · left
    apply SemidirectProduct.ext <;> simp [lft, act_apply, hp, hq]
  · left
    apply SemidirectProduct.ext <;> simp [lft, act_apply, hp, hq, hne]
  · left
    apply SemidirectProduct.ext <;> simp [lft, act_apply, hp, hq, hne]
  · right
    apply SemidirectProduct.ext
    · simp [lft, diagGen, act_apply, hp, hq, hne, h1, hcen, mul_assoc]
    · simp only [lft, diagGen, SemidirectProduct.mul_right, map_mul, hp, hq, hne, if_false]
      decide

lemma theta_lft (p : P) :
    combinedThetaSemi P θ f hcen hsq hθ (lft P θ f hcen hsq hθ p) = 1 := by
  change θ p * thetaPinMinus1 (if θ p = 1 then 1 else Multiplicative.ofAdd 1) = 1
  rcases Int.units_eq_one_or (θ p) with hp | hp <;> rw [hp] <;> decide

lemma lft_surj (x : P ⋊[pinAction P θ f hcen hsq hθ] Multiplicative (ZMod 4))
    (hx : combinedThetaSemi P θ f hcen hsq hθ x = 1) :
    ∃ p, x = lft P θ f hcen hsq hθ p ∨
      x = lft P θ f hcen hsq hθ p * diagGen P θ f hcen hsq hθ := by
  obtain ⟨p, k⟩ := x
  change θ p * thetaPinMinus1 k = 1 at hx
  have key : ∀ (s : ℤˣ) (k : Multiplicative (ZMod 4)), s * thetaPinMinus1 k = 1 →
      k = (if s = 1 then 1 else Multiplicative.ofAdd 1) ∨
      k = (if s = 1 then 1 else Multiplicative.ofAdd 1) * Multiplicative.ofAdd 2 := by
    decide
  rcases key _ _ hx with h | h
  · exact ⟨p, Or.inl (SemidirectProduct.ext rfl h)⟩
  · refine ⟨p * f, Or.inr (SemidirectProduct.ext ?_ ?_)⟩
    · simp [lft, diagGen, act_apply, hθ, mul_assoc, hsq]
    · simpa [lft, diagGen, hθ] using h

end
end OMA_Helpers

open OMA.S_mo_313430 OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_313430.main := by
  intro P _ θ f hcen hsq hθ
  refine ⟨(canonAut P θ f hcen hsq hθ).left_inv, diag_normal P θ f hcen hsq hθ, ?_⟩
  intro hN
  have hgen : combinedThetaSemi P θ f hcen hsq hθ (diagGen P θ f hcen hsq hθ) = 1 := by
    change θ f * thetaPinMinus1 (Multiplicative.ofAdd 2) = 1
    rw [hθ]; decide
  have hle : diagSubgroup P θ f hcen hsq hθ ≤ (combinedThetaSemi P θ f hcen hsq hθ).ker := by
    intro x hx
    rcases (mem_diag P θ f hcen hsq hθ x).1 hx with rfl | rfl
    · exact one_mem _
    · exact hgen
  have hmk : ∀ x, (QuotientGroup.mk (x * diagGen P θ f hcen hsq hθ) :
      _ ⧸ diagSubgroup P θ f hcen hsq hθ) = QuotientGroup.mk x := fun x =>
    QuotientGroup.mk_mul_of_mem x (Subgroup.mem_zpowers _)
  refine ⟨QuotientGroup.lift _ (combinedThetaSemi P θ f hcen hsq hθ) hle, fun x => rfl, ?_⟩
  let ψ : P →* (QuotientGroup.lift _ (combinedThetaSemi P θ f hcen hsq hθ) hle).ker :=
    MonoidHom.mk' (fun p => ⟨QuotientGroup.mk (lft P θ f hcen hsq hθ p),
      theta_lft P θ f hcen hsq hθ p⟩) (by
        intro p q
        apply Subtype.ext
        change (QuotientGroup.mk (lft P θ f hcen hsq hθ (p * q)) :
          _ ⧸ diagSubgroup P θ f hcen hsq hθ) =
          QuotientGroup.mk (lft P θ f hcen hsq hθ p * lft P θ f hcen hsq hθ q)
        rcases lft_mul P θ f hcen hsq hθ p q with h | h
        · rw [h]
        · rw [h, hmk])
  refine ⟨(MulEquiv.ofBijective ψ ⟨?_, ?_⟩).symm⟩
  · rw [injective_iff_map_eq_one]
    intro p hp
    have h1 : (QuotientGroup.mk (lft P θ f hcen hsq hθ p) :
        _ ⧸ diagSubgroup P θ f hcen hsq hθ) = 1 := congrArg Subtype.val hp
    rw [QuotientGroup.eq_one_iff, mem_diag] at h1
    rcases h1 with h | h
    · exact congrArg SemidirectProduct.left h
    · exfalso
      have h2 : (if θ p = 1 then 1 else Multiplicative.ofAdd (1 : ZMod 4)) =
        Multiplicative.ofAdd 2 := congrArg SemidirectProduct.right h
      split_ifs at h2 <;> revert h2 <;> decide
  · rintro ⟨x, hx⟩
    induction x using QuotientGroup.induction_on with
    | H x =>
      obtain ⟨p, h | h⟩ := lft_surj P θ f hcen hsq hθ x hx
      · exact ⟨p, Subtype.ext (congrArg QuotientGroup.mk h.symm)⟩
      · exact ⟨p, Subtype.ext ((hmk _).symm.trans (congrArg QuotientGroup.mk h.symm))⟩
