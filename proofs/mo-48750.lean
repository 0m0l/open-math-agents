import OMAStatements.S_mo_48750

open OMA.S_mo_48750
open scoped BigOperators

namespace OMA.P_mo_48750

def v : Fin 6 → ℚ := ![1, 3, 2, -1, -3, -2]

lemma v_inj : Function.Injective v := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [v] at *

lemma v_rel : ∀ i : Fin 6, v (i + 2) = v (i + 1) - v i := by
  intro i
  fin_cases i <;> norm_num [v, Fin.add_def] <;> rfl

lemma delta_rel (p q : Fin 6) (h : p ≠ q) :
    ¬ ∀ i : Fin 6,
      ((if i + 2 = p then 1 else 0) - (if i + 2 = q then 1 else 0) : ℚ) =
      ((if i + 1 = p then 1 else 0) - (if i + 1 = q then 1 else 0)) -
      ((if i = p then 1 else 0) - (if i = q then 1 else 0)) := by
  intro hh
  have h0 := hh 0
  have h1 := hh 1
  have h2 := hh 2
  have h3 := hh 3
  have h4 := hh 4
  have h5 := hh 5
  clear hh
  fin_cases p <;> fin_cases q <;> norm_num [Fin.add_def, Fin.ext_iff] at *


end OMA.P_mo_48750

open OMA.P_mo_48750

set_option maxHeartbeats 1000000 in
theorem OMA.P_mo_48750.counterexample (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Fintype F] [Finite E] [FiniteDimensional F E] (hr : Module.finrank F E = 6)
    (H : ∀ S : Submodule ℚ ((E →ₐ[F] E) → ℚ), GaloisStable S → IsElliptic S →
      IsAnisotropic S → ∃ L : IntermediateField F E, L ≠ ⊤ ∧ ∀ x, x ∈ S ↔ NormZero L x) :
    False := by
  classical
  let f : E →ₐ[F] E := FiniteField.frobeniusAlgHom F E
  have ho : orderOf f = 6 := (FiniteField.orderOf_frobeniusAlgHom F E).trans hr
  have hb : Function.Bijective (fun i : Fin 6 => f ^ i.val) := by
    have h : (fun m : ℕ => Function.Bijective (fun i : Fin m => f ^ i.val)) (Module.finrank F E) :=
      FiniteField.bijective_frobeniusAlgHom_pow F E
    exact hr ▸ h
  let e : Fin 6 ≃ (E →ₐ[F] E) := Equiv.ofBijective _ hb
  have he (i j : Fin 6) : e i * e j = e (i + j) := by
    change f ^ i.val * f ^ j.val = f ^ (i+j).val
    rw [← pow_add]
    calc
      f ^ (i.val + j.val) = f ^ ((i.val + j.val) % orderOf f) := (pow_mod_orderOf _ _).symm
      _ = f ^ (i+j).val := congrArg (fun n : ℕ => f ^ n) (by rw [Fin.val_add, ho])
  let S : Submodule ℚ ((E →ₐ[F] E) → ℚ) :=
    { carrier := {x | ∀ i : Fin 6, x (e (i+2)) = x (e (i+1)) - x (e i)}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy i
        change x (e (i+2)) + y (e (i+2)) =
          x (e (i+1)) + y (e (i+1)) - (x (e i) + y (e i))
        rw [hx i, hy i]
        ring
      smul_mem' := by
        intro c x hx i
        change c * x (e (i+2)) = c * x (e (i+1)) - c * x (e i)
        rw [hx i]
        ring }
  have hstable : GaloisStable S := by
    intro g x hx
    obtain ⟨j,hj⟩ := e.surjective g.toAlgHom
    intro i
    change x (g.toAlgHom * e (i+2)) =
      x (g.toAlgHom * e (i+1)) - x (g.toAlgHom * e i)
    rw [← hj, he, he, he]
    simpa only [add_assoc] using hx (j+i)
  have hell : IsElliptic S := by
    intro σ τ h
    let w : (E →ₐ[F] E) → ℚ := fun a => v (e.symm a)
    have hw : w ∈ S := by
      intro i
      simpa [w] using v_rel i
    exact e.symm.injective (v_inj (h w hw))
  have han : IsAnisotropic S := by
    intro x hx h
    have hc (i : Fin 6) : x (e i) = x (e 0) := by
      let g := (Algebra.IsAlgebraic.algEquivEquivAlgHom F E).symm (e i)
      have hg : g.toAlgHom = e i := (Algebra.IsAlgebraic.algEquivEquivAlgHom F E).apply_symm_apply _
      have hh := h g (e 0)
      change x (g.toAlgHom * e 0) = x (e 0) at hh
      rwa [hg, he, add_zero] at hh
    have hz : x (e 0) = 0 := by
      have h0 := hx (0 : Fin 6)
      rw [hc (0+2), hc (0+1)] at h0
      linarith
    funext σ
    obtain ⟨i, rfl⟩ := e.surjective σ
    exact (hc i).trans hz
  obtain ⟨L, hL, hnorm⟩ := H S hstable hell han
  have hninj : ¬ Function.Injective (fun i : Fin 6 => (e i).comp L.val) := by
    intro hi
    have hc := Nat.card_le_card_of_injective _ hi
    have hd := card_algHom_le_finrank F L E
    have hh : 6 ≤ Module.finrank F L := by simpa using hc.trans hd
    apply hL
    apply IntermediateField.eq_of_le_of_finrank_le le_top
    simpa [hr] using hh
  unfold Function.Injective at hninj
  push_neg at hninj
  obtain ⟨p,q,hpq,hne⟩ := hninj
  let x : (E →ₐ[F] E) → ℚ := fun σ =>
    (if σ = e p then 1 else 0) - (if σ = e q then 1 else 0)
  have hx : NormZero L x := by
    intro τ
    change (∑ σ : E →ₐ[F] E, if σ.comp L.val = τ then
      (if σ = e p then 1 else 0) - (if σ = e q then 1 else 0) else 0) = 0
    have hs (r : Fin 6) :
        (∑ σ : E →ₐ[F] E, if σ.comp L.val = τ then (if σ = e r then (1 : ℚ) else 0) else 0) =
        if (e r).comp L.val = τ then 1 else 0 := by
      rw [← Finset.sum_ite_eq_of_mem' Finset.univ (e r)
        (fun σ => if σ.comp L.val = τ then (1 : ℚ) else 0) (Finset.mem_univ _)]
      apply Finset.sum_congr rfl
      intro σ hσ
      by_cases h : σ = e r <;> simp [h]
    simp_rw [show ∀ (b : Prop) [Decidable b] (a c : ℚ),
      (if b then a-c else 0) = (if b then a else 0) - (if b then c else 0) by
        intro b _ a c
        split <;> simp_all]
    rw [Finset.sum_sub_distrib, hs, hs, hpq, sub_self]
  have hm := (hnorm x).2 hx
  apply delta_rel p q hne
  intro i
  simpa only [x, e.injective.eq_iff] using hm i

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_48750.main) := by
  classical
  intro H
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  let F := ULift.{_} (ZMod 2)
  let E := ULift.{_} (GaloisField 2 6)
  letI : Algebra F E := ULift.algebra' (ZMod 2) E
  letI : Fintype E := Fintype.ofFinite E
  letI : Fintype F := Fintype.ofFinite F
  have hF : Fintype.card F = 2 := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card (ULift (ZMod 2)) = 2
    rw [Nat.card_ulift, Nat.card_eq_fintype_card, ZMod.card]
  have hE : Fintype.card E = 2 ^ 6 := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card (ULift (GaloisField 2 6)) = 2 ^ 6
    rw [Nat.card_ulift, GaloisField.card 2 6 (by decide)]
  have hr : Module.finrank F E = 6 := by
    have h := Module.card_eq_pow_finrank (K := F) (V := E)
    rw [hF, hE] at h
    exact (Nat.pow_right_injective (by decide : 1 < 2) h).symm
  exact OMA.P_mo_48750.counterexample F E hr (H F E 6 (by decide) hr E ⟨AlgHom.id F E⟩)
