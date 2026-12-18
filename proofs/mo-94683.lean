import OMAStatements.S_mo_94683
import Mathlib

-- Problem: Aut(H × K) = Aut H × Aut K for finite groups of coprime order (MathOverflow 94683)
-- Upstream: statements/mo-94683.lean (declaration OMA.S_mo_94683.main)
-- Proof: for an automorphism φ of H × K, the K-component of φ(h, 1) has order dividing both
-- |H| and |K|, hence is trivial; likewise for φ(1, k). So φ restricts to automorphisms of the
-- two factors, giving φ ↦ (φ|H, φ|K), with inverse (α, β) ↦ α × β.

namespace OMA.P94683

variable {H K : Type} [Group H] [Group K] [Finite H] [Finite K]

theorem snd_trivial (hc : (Nat.card H).Coprime (Nat.card K)) (φ : MulAut (H × K)) (h : H) :
    (φ (h, 1)).2 = 1 := by
  have h1 : orderOf (φ (h, 1)).2 ∣ Nat.card K := orderOf_dvd_natCard _
  have h2 : orderOf (φ (h, 1)).2 ∣ Nat.card H := by
    apply orderOf_dvd_of_pow_eq_one
    rw [← Prod.pow_snd, ← map_pow, Prod.pow_mk, pow_card_eq_one', one_pow, Prod.mk_one_one,
      map_one, Prod.snd_one]
  exact orderOf_eq_one_iff.1 (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left h2 hc) h1)

theorem fst_trivial (hc : (Nat.card H).Coprime (Nat.card K)) (φ : MulAut (H × K)) (k : K) :
    (φ (1, k)).1 = 1 := by
  have h1 : orderOf (φ (1, k)).1 ∣ Nat.card H := orderOf_dvd_natCard _
  have h2 : orderOf (φ (1, k)).1 ∣ Nat.card K := by
    apply orderOf_dvd_of_pow_eq_one
    rw [← Prod.pow_fst, ← map_pow, Prod.pow_mk, pow_card_eq_one', one_pow, Prod.mk_one_one,
      map_one, Prod.fst_one]
  exact orderOf_eq_one_iff.1 (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left h1 hc) h2)

theorem img_H (hc : (Nat.card H).Coprime (Nat.card K)) (φ : MulAut (H × K)) (h : H) :
    φ (h, 1) = ((φ (h, 1)).1, 1) := Prod.ext rfl (snd_trivial hc φ h)

theorem img_K (hc : (Nat.card H).Coprime (Nat.card K)) (φ : MulAut (H × K)) (k : K) :
    φ (1, k) = (1, (φ (1, k)).2) := Prod.ext (fst_trivial hc φ k) rfl

noncomputable def resH (hc : (Nat.card H).Coprime (Nat.card K)) (φ : MulAut (H × K)) :
    MulAut H where
  toFun h := (φ (h, 1)).1
  invFun h := (φ.symm (h, 1)).1
  left_inv h := by
    show (φ.symm ((φ (h, 1)).1, 1)).1 = h
    rw [← img_H hc φ h, MulEquiv.symm_apply_apply]
  right_inv h := by
    show (φ ((φ.symm (h, 1)).1, 1)).1 = h
    have e : ((φ.symm (h, 1)).1, (1 : K)) = φ.symm (h, 1) :=
      (img_H hc φ.symm h).symm
    rw [e, MulEquiv.apply_symm_apply]
  map_mul' a b := by
    show (φ (a * b, 1)).1 = (φ (a, 1)).1 * (φ (b, 1)).1
    rw [show ((a * b, (1 : K)) : H × K) = (a, 1) * (b, 1) by simp, map_mul, Prod.fst_mul]

noncomputable def resK (hc : (Nat.card H).Coprime (Nat.card K)) (φ : MulAut (H × K)) :
    MulAut K where
  toFun k := (φ (1, k)).2
  invFun k := (φ.symm (1, k)).2
  left_inv k := by
    show (φ.symm (1, (φ (1, k)).2)).2 = k
    rw [← img_K hc φ k, MulEquiv.symm_apply_apply]
  right_inv k := by
    show (φ (1, (φ.symm (1, k)).2)).2 = k
    have e : ((1 : H), (φ.symm (1, k)).2) = φ.symm (1, k) :=
      (img_K hc φ.symm k).symm
    rw [e, MulEquiv.apply_symm_apply]
  map_mul' a b := by
    show (φ (1, a * b)).2 = (φ (1, a)).2 * (φ (1, b)).2
    rw [show (((1 : H), a * b) : H × K) = (1, a) * (1, b) by simp, map_mul, Prod.snd_mul]

theorem decomp (hc : (Nat.card H).Coprime (Nat.card K)) (φ : MulAut (H × K)) (x : H × K) :
    φ x = ((φ (x.1, 1)).1, (φ (1, x.2)).2) := by
  have : x = (x.1, 1) * (1, x.2) := by simp
  conv_lhs => rw [this]
  rw [map_mul, img_H hc φ, img_K hc φ]
  simp

noncomputable def iso (hc : (Nat.card H).Coprime (Nat.card K)) :
    MulAut (H × K) ≃* MulAut H × MulAut K where
  toFun φ := (resH hc φ, resK hc φ)
  invFun p := MulEquiv.prodCongr p.1 p.2
  left_inv φ := by
    ext x
    · show (φ (x.1, 1)).1 = (φ x).1
      rw [decomp hc φ x]
    · show (φ (1, x.2)).2 = (φ x).2
      rw [decomp hc φ x]
  right_inv p := by
    ext h
    · show p.1 h = p.1 h
      rfl
    · show p.2 h = p.2 h
      rfl
  map_mul' φ ψ := by
    ext h
    · show ((φ * ψ) (h, 1)).1 = (φ ((ψ (h, 1)).1, 1)).1
      rw [MulAut.mul_apply, img_H hc ψ h]
    · show ((φ * ψ) (1, h)).2 = (φ (1, (ψ (1, h)).2)).2
      rw [MulAut.mul_apply, img_K hc ψ h]

end OMA.P94683

theorem OMA.solution : type_of% @OMA.S_mo_94683.main := by
  intro H K _ _ _ _ hc
  exact ⟨OMA.P94683.iso hc⟩
