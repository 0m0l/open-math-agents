import OMAStatements.S_wp_stable_field_conjecture

-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

/-!
Reduction of the Stable Field Conjecture (every infinite field with a stable first-order theory in
Language.ring is separably closed) into the characteristic-zero ACF_0 regime (H1, where IsSepClosed
coincides with IsAlgClosed and Infinite K holds automatically) and the prime-characteristic SCF_{p,e}
regime (H2, where non-algebraically-closed separably closed stable fields occur).

Unconditional results established before splitting:
1. Necessity of the infinitude hypothesis (finite_isStableField and not_isSepClosed_zmod_two):
   every finite field has a stable first-order theory (pigeonhole on Fin n -> K bounds all order
   ladders), whereas ZMod 2 is not separably closed since X^2 + X + 1 has derivative 1 and no root
   in ZMod 2.
2. Ring-isomorphism invariance of both sides (isSepClosed_of_ringEquiv, realize_formula_ringEquiv,
   and isStableField_of_ringEquiv) via induced Language.ring equivalences.
3. Characteristic-zero simplification (charZero_isSepClosed_iff_isAlgClosed): over any field of
   characteristic zero, perfection implies IsSepClosed K <-> IsAlgClosed K, reducing the
   characteristic-zero branch cleanly to algebraic closure without needing Infinite K.
-/

open FirstOrder FirstOrder.Language OMA.S_wp_stable_field_conjecture

namespace OMA.R_wp_stable_field_conjecture_R1

private lemma finite_isStableField (K : Type) [Field K] [Finite K] : IsStableField K := by
  unfold IsStableField
  intro n m φ
  obtain ⟨M, ⟨eFin⟩⟩ := Finite.exists_equiv_fin (Fin n → K)
  refine ⟨M + 1, ?_⟩
  rintro ⟨a, b, hab⟩
  have hinj : Function.Injective a := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | heq | hgt
    · have h1 := (hab i j).mpr hlt
      rw [hij] at h1
      exact False.elim ((lt_irrefl j) ((hab j j).mp h1))
    · exact heq
    · have h1 := (hab j i).mpr hgt
      rw [← hij] at h1
      exact False.elim ((lt_irrefl i) ((hab i i).mp h1))
  have hcard : Fintype.card (Fin (M + 1)) ≤ Fintype.card (Fin M) :=
    Fintype.card_le_of_injective (eFin ∘ a) (eFin.injective.comp hinj)
  rw [Fintype.card_fin, Fintype.card_fin] at hcard
  omega

private lemma not_isSepClosed_zmod_two : ¬ IsSepClosed (ZMod 2) := by
  intro hsep
  let p : Polynomial (ZMod 2) := Polynomial.X ^ 2 + Polynomial.X + 1
  have hp_der : p.derivative = 1 := by
    dsimp [p]
    rw [Polynomial.derivative_add, Polynomial.derivative_add, Polynomial.derivative_X_pow,
      Polynomial.derivative_X, Polynomial.derivative_one]
    have h20 : ((2 : ℕ) : ZMod 2) = 0 := by decide
    rw [h20]
    simp
  have hp_sep : p.Separable := by
    unfold Polynomial.Separable
    rw [hp_der]
    exact isCoprime_one_right
  have hp_splits : p.Splits := hsep.splits_of_separable p hp_sep
  have hp_deg : p.degree ≠ 0 := by
    intro hd0
    have hp_eq : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_degree_eq_zero hd0
    have hc2 := congr_arg (fun q => q.coeff 2) hp_eq
    dsimp [p] at hc2
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_one, Polynomial.coeff_C] at hc2
    revert hc2
    decide
  obtain ⟨x, hx⟩ := hp_splits.exists_eval_eq_zero hp_deg
  dsimp [p] at hx
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one] at hx
  fin_cases x <;> revert hx <;> decide

private lemma isSepClosed_of_ringEquiv {K₁ K₂ : Type} [Field K₁] [Field K₂]
    (e : K₁ ≃+* K₂) (h₁ : IsSepClosed K₁) : IsSepClosed K₂ := by
  refine ⟨fun p hp_sep => ?_⟩
  have hq_sep : (p.map e.symm.toRingHom).Separable := hp_sep.map
  have hq_splits : (p.map e.symm.toRingHom).Splits :=
    h₁.splits_of_separable _ hq_sep
  have hp_map : (p.map e.symm.toRingHom).map e.toRingHom = p := by
    rw [Polynomial.map_map]
    convert Polynomial.map_id
    ext x
    simp
  rw [← hp_map]
  exact hq_splits.map e.toRingHom

private lemma realize_formula_ringEquiv {K₁ K₂ α : Type} [Field K₁] [Field K₂]
    [FirstOrder.Ring.CompatibleRing K₁] [FirstOrder.Ring.CompatibleRing K₂]
    (e : K₁ ≃+* K₂) (φ : Language.ring.Formula α) (v : α → K₁) :
    φ.Realize (e ∘ v) ↔ φ.Realize v := by
  let eL : K₁ ≃[Language.ring] K₂ := FirstOrder.Ring.languageEquivEquivRingEquiv.symm e
  have hcoe : (eL : K₁ → K₂) = (e : K₁ → K₂) := rfl
  rw [← hcoe]
  exact StrongHomClass.realize_formula eL φ

private lemma isStableField_of_ringEquiv {K₁ K₂ : Type} [Field K₁] [Field K₂]
    (e : K₁ ≃+* K₂) (h₁ : IsStableField K₁) : IsStableField K₂ := by
  unfold IsStableField at h₁ ⊢
  intro n m φ
  obtain ⟨N, hN⟩ := h₁ n m φ
  refine ⟨N, ?_⟩
  rintro ⟨a, b, hab⟩
  apply hN
  refine ⟨fun i k => e.symm (a i k), fun j k => e.symm (b j k), fun i j => ?_⟩
  have hreal := @realize_formula_ringEquiv K₁ K₂ (Fin n ⊕ Fin m) _ _
    (FirstOrder.Ring.compatibleRingOfRing K₁) (FirstOrder.Ring.compatibleRingOfRing K₂)
    e φ (Sum.elim (fun k => e.symm (a i k)) (fun k => e.symm (b j k)))
  have hcomp : ((e : K₁ → K₂) ∘ Sum.elim (fun k => e.symm (a i k)) (fun k => e.symm (b j k))) =
      Sum.elim (a i) (b j) := by
    ext x
    cases x <;> simp
  rw [hcomp] at hreal
  exact hreal.symm.trans (hab i j)

private lemma charZero_isSepClosed_iff_isAlgClosed (K : Type) [Field K] [CharZero K] :
    IsSepClosed K ↔ IsAlgClosed K := by
  constructor
  · intro hsep
    refine IsAlgClosed.of_exists_root K fun p _ hirr => ?_
    have hp_splits : p.Splits := hsep.splits_of_separable p hirr.separable
    exact hp_splits.exists_eval_eq_zero hirr.degree_pos.ne'
  · intro halg
    exact ⟨fun p _ => halg.splits p⟩

def H1 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K], IsStableField K → IsAlgClosed K

def H2 : Prop :=
  ∀ (p : ℕ) (K : Type) [Field K] [CharP K p],
    Nat.Prime p → Infinite K → IsStableField K → IsSepClosed K

theorem main : H1 → H2 → type_of% @OMA.S_wp_stable_field_conjecture.main := by
  intro h1 h2 K _ hinf hstab
  rcases CharP.exists K with ⟨p, hp⟩
  rcases @CharP.char_is_prime_or_zero K _ _ _ p hp with hp_prime | rfl
  · exact @h2 p K _ hp hp_prime hinf hstab
  · have hcz : CharZero K := @CharP.charP_to_charZero K _ hp
    exact (@charZero_isSepClosed_iff_isAlgClosed K _ hcz).mpr (@h1 K _ hcz hstab)

end OMA.R_wp_stable_field_conjecture_R1
