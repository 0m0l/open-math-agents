import OMAStatements.S_mo_296428
import Mathlib

namespace OMA_H_S
open OMA.S_mo_296428

lemma refl_sum (n : ℕ) (a c : ℕ → ℤ) (h : ∀ k ≤ n, a k = c (n - k)) :
    eulerSum n a = (-1 : ℤ) ^ n * eulerSum n c := by
  unfold eulerSum
  rw [← Finset.sum_range_reflect (fun k => (-1 : ℤ) ^ k * c k), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have e : n + 1 - 1 - k = n - k := by omega
  rw [e, h k hk', ← mul_assoc, ← pow_add]
  congr 1
  have : n + (n - k) = k + 2 * (n - k) := by omega
  rw [this, pow_add, pow_mul]
  simp

lemma rel_one (g : ℕ) (A : Type) [CommGroup A] (φ : FreeGroup (Fin (2 * g)) →* A) :
    φ (surfaceRel g) = 1 := by
  unfold surfaceRel
  have : ∀ (l : List (Fin g)) (x : FreeGroup (Fin (2 * g))), φ x = 1 →
      φ (l.foldl (fun acc i =>
      acc * FreeGroup.of ⟨2 * i.val, by omega⟩ * FreeGroup.of ⟨2 * i.val + 1, by omega⟩ *
        (FreeGroup.of ⟨2 * i.val, by omega⟩)⁻¹ * (FreeGroup.of ⟨2 * i.val + 1, by omega⟩)⁻¹) x) = 1 := by
    intro l
    induction l with
    | nil => intro x hx; simpa using hx
    | cons i l ih =>
      intro x hx
      rw [List.foldl_cons]
      apply ih
      simp only [map_mul, map_inv, hx, one_mul]
      rw [mul_comm (φ (FreeGroup.of _)) (φ (FreeGroup.of _)), mul_inv_cancel_right, mul_inv_cancel]
  exact this _ 1 (map_one φ)

end OMA_H_S

open OMA.S_mo_296428 in
theorem OMA.solution : type_of% @OMA.S_mo_296428.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g k b
    unfold orientEuler nonOrientEuler
    refine ⟨fun hb => ⟨by omega, by omega, by omega, by omega⟩, fun hk => by omega, by omega, fun hb => by omega⟩
  · intro g A _
    have h := OMA_H_S.rel_one g A
    refine ⟨h, ⟨?_⟩⟩
    have hle : ∀ φ : FreeGroup (Fin (2 * g)) →* A,
        Subgroup.normalClosure ({surfaceRel g} : Set (FreeGroup (Fin (2 * g)))) ≤ φ.ker := by
      intro φ
      apply Subgroup.normalClosure_le_normal
      rintro x rfl
      exact h φ
    exact
      { toFun := fun ψ i => ψ (QuotientGroup.mk' _ (FreeGroup.of i))
        invFun := fun f => QuotientGroup.lift _ (FreeGroup.lift f) (hle _)
        left_inv := fun ψ => by
          apply QuotientGroup.monoidHom_ext
          apply FreeGroup.ext_hom
          intro i
          simp
        right_inv := fun f => by
          funext i
          simp }
  · intro n b hn hb
    have := OMA_H_S.refl_sum n b b hb
    rw [hn.neg_one_pow] at this
    omega
  · intro n bM bRel c hb he
    have h1 := OMA_H_S.refl_sum n bM bRel hb
    have h2 : eulerSum n bRel = (-1 : ℤ) ^ n * eulerSum n bM := by
      rw [h1, ← mul_assoc, ← mul_pow]; simp
    refine ⟨h2, fun hn => ?_, fun hn => ?_⟩
    · rw [hn.neg_one_pow] at h2; omega
    · rw [hn.neg_one_pow] at h2; omega
