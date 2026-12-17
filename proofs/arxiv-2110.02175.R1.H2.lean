-- Credit: @longvvy
import OMAReductions.R_arxiv_2110_02175_R1
import Mathlib

namespace Arxiv211002175H2

open OMA.S_arxiv_2110_02175

def IsPM {V : Type} (σ : Equiv.Perm V) : Prop :=
  σ * σ = 1 ∧ ∀ x, σ x ≠ x

lemma isPM_apply_apply {V : Type} {σ : Equiv.Perm V} (h : IsPM σ) (x : V) : σ (σ x) = x := by
  have := Equiv.Perm.ext_iff.mp h.1 x
  simpa using this

lemma isPM_conj {V : Type} {σ π : Equiv.Perm V} (h : IsPM σ) :
    IsPM (π * σ * π⁻¹) := by
  refine ⟨?_, ?_⟩
  · calc (π * σ * π⁻¹) * (π * σ * π⁻¹)
        = π * (σ * (π⁻¹ * π) * σ) * π⁻¹ := by group
      _ = π * (σ * σ) * π⁻¹ := by simp
      _ = 1 := by rw [h.1]; simp
  · intro x hx
    have h1 : π⁻¹ x = σ (π⁻¹ x) := by
      apply π.injective
      simpa [Equiv.Perm.mul_apply] using hx.symm
    exact h.2 (π⁻¹ x) h1.symm

lemma restrict_mem {V : Type} {σ : Equiv.Perm V} (h : IsPM σ) (v₀ : V)
    (x : {x : V // x ≠ v₀ ∧ x ≠ σ v₀}) : σ x.1 ≠ v₀ ∧ σ x.1 ≠ σ v₀ := by
  refine ⟨fun h1 => x.2.2 ?_, fun h2 => x.2.1 ?_⟩
  · calc x.1 = σ (σ x.1) := (isPM_apply_apply h x.1).symm
      _ = σ v₀ := by rw [h1]
  · exact σ.injective h2

def restrictFun {V : Type} {σ : Equiv.Perm V} (h : IsPM σ) (v₀ : V)
    (x : {x : V // x ≠ v₀ ∧ x ≠ σ v₀}) : {x : V // x ≠ v₀ ∧ x ≠ σ v₀} :=
  ⟨σ x.1, restrict_mem h v₀ x⟩

def restrictPM {V : Type} {σ : Equiv.Perm V} (h : IsPM σ) (v₀ : V) :
    {σ' : Equiv.Perm {x : V // x ≠ v₀ ∧ x ≠ σ v₀} // IsPM σ'} :=
  ⟨{ toFun := restrictFun h v₀
     invFun := restrictFun h v₀
     left_inv := fun x => Subtype.ext (isPM_apply_apply h x.1)
     right_inv := fun x => Subtype.ext (isPM_apply_apply h x.1) },
   Equiv.Perm.ext fun x => Subtype.ext (isPM_apply_apply h x.1),
   fun x hx => h.2 x.1 (congr_arg Subtype.val hx)⟩

def extendFun {V : Type} [DecidableEq V] (v₀ : V) (w : {x : V // x ≠ v₀})
    (τ : {σ' : Equiv.Perm {x : V // x ≠ v₀ ∧ x ≠ w.1} // IsPM σ'}) (x : V) : V :=
  if hx0 : x = v₀ then w.1
  else if hxw : x = w.1 then v₀
  else (τ.1 ⟨x, hx0, hxw⟩).1

lemma extendFun_invol {V : Type} [DecidableEq V] (v₀ : V) (w : {x : V // x ≠ v₀})
    (τ : {σ' : Equiv.Perm {x : V // x ≠ v₀ ∧ x ≠ w.1} // IsPM σ'}) (x : V) :
    extendFun v₀ w τ (extendFun v₀ w τ x) = x := by
  by_cases hx0 : x = v₀
  · subst hx0
    simp [extendFun, w.2]
  · by_cases hxw : x = w.1
    · subst hxw
      simp [extendFun]
    · have hp := (τ.1 ⟨x, hx0, hxw⟩).2
      have hp2 := isPM_apply_apply τ.2 ⟨x, hx0, hxw⟩
      simp only [extendFun, dif_neg hx0, dif_neg hxw, dif_neg hp.1, dif_neg hp.2]
      exact congr_arg Subtype.val hp2

lemma extendFun_ne {V : Type} [DecidableEq V] (v₀ : V) (w : {x : V // x ≠ v₀})
    (τ : {σ' : Equiv.Perm {x : V // x ≠ v₀ ∧ x ≠ w.1} // IsPM σ'}) (x : V) :
    extendFun v₀ w τ x ≠ x := by
  intro hx
  by_cases hx0 : x = v₀
  · subst hx0
    simp only [extendFun, ↓reduceDIte] at hx
    exact w.2 hx
  · by_cases hxw : x = w.1
    · subst hxw
      simp only [extendFun, dif_neg hx0, ↓reduceDIte] at hx
      exact hx0 hx.symm
    · simp only [extendFun, dif_neg hx0, dif_neg hxw] at hx
      exact τ.2.2 ⟨x, hx0, hxw⟩ (Subtype.ext hx)

def extendPM {V : Type} [DecidableEq V] (v₀ : V) (w : {x : V // x ≠ v₀})
    (τ : {σ' : Equiv.Perm {x : V // x ≠ v₀ ∧ x ≠ w.1} // IsPM σ'}) :
    {σ : Equiv.Perm V // IsPM σ} :=
  ⟨{ toFun := extendFun v₀ w τ
     invFun := extendFun v₀ w τ
     left_inv := extendFun_invol v₀ w τ
     right_inv := extendFun_invol v₀ w τ },
   Equiv.Perm.ext (extendFun_invol v₀ w τ),
   extendFun_ne v₀ w τ⟩

lemma card_pm_of_card_eq :
    ∀ (k : ℕ) (V : Type) [Fintype V] [DecidableEq V],
      Fintype.card V = 2 * k →
      Nat.card {σ : Equiv.Perm V // IsPM σ} = Nat.doubleFactorial (2 * k - 1)
  | 0, V, _, _, hcard => by
    have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp (by simpa using hcard)
    have hsub : Subsingleton {σ : Equiv.Perm V // IsPM σ} := inferInstance
    have hne : Nonempty {σ : Equiv.Perm V // IsPM σ} :=
      ⟨⟨1, mul_one 1, fun x => hempty.elim x⟩⟩
    rw [Nat.card_unique]
    rfl
  | k + 1, V, _, _, hcard => by
    classical
    have hpos : 0 < Fintype.card V := by omega
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hpos
    let W := {x : V // x ≠ v₀}
    let V' (w : W) := {x : V // x ≠ v₀ ∧ x ≠ w.1}
    let f : {σ : Equiv.Perm V // IsPM σ} → W := fun σ => ⟨σ.1 v₀, σ.2.2 v₀⟩
    have hsum : (Finset.univ : Finset {σ : Equiv.Perm V // IsPM σ}).card =
        ∑ w : W, ((Finset.univ : Finset {σ : Equiv.Perm V // IsPM σ}).filter (fun σ => f σ = w)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    have hfiber_card : ∀ w : W,
        ((Finset.univ : Finset {σ : Equiv.Perm V // IsPM σ}).filter (fun σ => f σ = w)).card =
          Nat.doubleFactorial (2 * k - 1) := by
      intro w
      let e : {σ : {σ : Equiv.Perm V // IsPM σ} // f σ = w} ≃ {σ' : Equiv.Perm (V' w) // IsPM σ'} :=
        { toFun := fun ⟨σ, hσ⟩ => by
            have hw : σ.1 v₀ = w.1 := congr_arg Subtype.val hσ
            have hr : ∀ x : V' w, σ.1 x.1 ≠ v₀ ∧ σ.1 x.1 ≠ w.1 := fun ⟨x, hx0, hxw⟩ =>
              let hm := restrict_mem σ.2 v₀ ⟨x, hx0, fun h => hxw (h.trans hw)⟩
              ⟨hm.1, fun heq => hm.2 (heq.trans hw.symm)⟩
            exact
              ⟨{ toFun := fun x => ⟨σ.1 x.1, hr x⟩
                 invFun := fun x => ⟨σ.1 x.1, hr x⟩
                 left_inv := fun x => Subtype.ext (isPM_apply_apply σ.2 x.1)
                 right_inv := fun x => Subtype.ext (isPM_apply_apply σ.2 x.1) },
               Equiv.Perm.ext fun x => Subtype.ext (isPM_apply_apply σ.2 x.1),
               fun x hx => σ.2.2 x.1 (congr_arg Subtype.val hx)⟩
          invFun := fun τ =>
            ⟨extendPM v₀ w τ, Subtype.ext (by simp [f, extendPM, extendFun])⟩
          left_inv := fun ⟨σ, hσ⟩ => by
            have hw : σ.1 v₀ = w.1 := congr_arg Subtype.val hσ
            apply Subtype.ext
            apply Subtype.ext
            apply Equiv.Perm.ext
            intro x
            by_cases hx0 : x = v₀
            · subst hx0
              simp only [extendPM, Equiv.coe_fn_mk, extendFun, ↓reduceDIte]
              exact hw.symm
            · by_cases hxw : x = w.1
              · subst hxw
                simp only [extendPM, Equiv.coe_fn_mk, extendFun, dif_neg hx0, ↓reduceDIte]
                rw [← hw]
                exact (isPM_apply_apply σ.2 v₀).symm
              · simp [extendPM, extendFun, hx0, hxw]
          right_inv := fun τ => by
            apply Subtype.ext
            apply Equiv.Perm.ext
            rintro ⟨x, hx0, hxw⟩
            simp [extendPM, extendFun, hx0, hxw] }
      have hV'_card : Fintype.card (V' w) = 2 * k := by
        have hc : (Finset.univ.filter fun x : V => x ≠ v₀ ∧ x ≠ w.1) =
            (Finset.univ.erase v₀).erase w.1 := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_comm]
        dsimp only [V']
        rw [Fintype.card_subtype, hc,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨w.2, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
        omega
      rw [← Fintype.card_subtype, Fintype.card_congr e, ← Nat.card_eq_fintype_card]
      exact card_pm_of_card_eq k (V' w) hV'_card
    have hW_card : Fintype.card W = 2 * k + 1 := by
      have hc : (Finset.univ.filter fun x : V => x ≠ v₀) = Finset.univ.erase v₀ := by
        ext x; simp
      dsimp only [W]
      rw [Fintype.card_subtype, hc, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        hcard]
      omega
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, hsum]
    simp only [hfiber_card, Finset.sum_const, Finset.card_univ, hW_card, smul_eq_mul]
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, Nat.doubleFactorial_add_one]

lemma pm_transitive :
    ∀ (k : ℕ) (V : Type) [Fintype V] [DecidableEq V],
      Fintype.card V = 2 * k →
      ∀ (σ₁ σ₂ : Equiv.Perm V), IsPM σ₁ → IsPM σ₂ →
      ∃ g : Equiv.Perm V, g * σ₁ * g⁻¹ = σ₂
  | 0, V, _, _, hcard, σ₁, σ₂, _, _ => by
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp (by simpa using hcard)
    have : Subsingleton (Equiv.Perm V) := inferInstance
    exact ⟨1, Subsingleton.elim _ _⟩
  | k + 1, V, _, _, hcard, σ₁, σ₂, h1, h2 => by
    classical
    have hpos : 0 < Fintype.card V := by omega
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hpos
    let w₁ := σ₁ v₀
    let w₂ := σ₂ v₀
    have hw₁ : w₁ ≠ v₀ := h1.2 v₀
    have hw₂ : w₂ ≠ v₀ := h2.2 v₀
    let V₁ := {x : V // x ≠ v₀ ∧ x ≠ w₁}
    let V₂ := {x : V // x ≠ v₀ ∧ x ≠ w₂}
    have hV1 : Fintype.card V₁ = 2 * k := by
      have hc : (Finset.univ.filter fun x : V => x ≠ v₀ ∧ x ≠ w₁) =
          (Finset.univ.erase v₀).erase w₁ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_comm]
      dsimp only [V₁]
      rw [Fintype.card_subtype, hc,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw₁, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
      omega
    have hV2 : Fintype.card V₂ = 2 * k := by
      have hc : (Finset.univ.filter fun x : V => x ≠ v₀ ∧ x ≠ w₂) =
          (Finset.univ.erase v₀).erase w₂ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_comm]
      dsimp only [V₂]
      rw [Fintype.card_subtype, hc,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw₂, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
      omega
    let e0 : V₁ ≃ V₂ := Fintype.equivOfCardEq (hV1.trans hV2.symm)
    let τ₁ := (restrictPM h1 v₀).1
    let τ₂ := (restrictPM h2 v₀).1
    let τ₁' : Equiv.Perm V₂ := e0.permCongr τ₁
    have hτ₁' : IsPM τ₁' := by
      refine ⟨Equiv.Perm.ext fun x => ?_, ?_⟩
      · simp only [τ₁', Equiv.Perm.mul_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply,
          Equiv.Perm.one_apply]
        have := isPM_apply_apply (restrictPM h1 v₀).2 (e0.symm x)
        simpa [τ₁] using congrArg e0 this
      · intro x hx
        have := (restrictPM h1 v₀).2.2 (e0.symm x)
        apply this
        apply e0.injective
        simpa [τ₁', Equiv.permCongr_apply] using hx
    obtain ⟨g2, hg2⟩ := pm_transitive k V₂ hV2 τ₁' τ₂ hτ₁' (restrictPM h2 v₀).2
    let e : V₁ ≃ V₂ := e0.trans g2
    have he_comm : ∀ x : V₁, e (τ₁ x) = τ₂ (e x) := by
      intro x
      have hcomm2 : g2 (τ₁' (e0 x)) = τ₂ (g2 (e0 x)) := by
        have h := Equiv.Perm.ext_iff.mp hg2 (g2 (e0 x))
        simpa [Equiv.Perm.mul_apply] using h
      simpa [e, τ₁', Equiv.permCongr_apply] using hcomm2
    let toFun : V → V := fun x =>
      if hx0 : x = v₀ then v₀
      else if hxw : x = w₁ then w₂
      else (e ⟨x, hx0, hxw⟩).1
    let invFun : V → V := fun y =>
      if hy0 : y = v₀ then v₀
      else if hyw : y = w₂ then w₁
      else (e.symm ⟨y, hy0, hyw⟩).1
    have hleft : ∀ x, invFun (toFun x) = x := by
      intro x
      by_cases hx0 : x = v₀
      · subst hx0; simp [toFun, invFun]
      · by_cases hxw : x = w₁
        · subst hxw
          simp only [toFun, dif_neg hx0, ↓reduceDIte, invFun, dif_neg hw₂]
        · have hp := (e ⟨x, hx0, hxw⟩).2
          simp only [toFun, invFun, dif_neg hx0, dif_neg hxw, dif_neg hp.1, dif_neg hp.2,
            Subtype.coe_eta, Equiv.symm_apply_apply]
    have hright : ∀ y, toFun (invFun y) = y := by
      intro y
      by_cases hy0 : y = v₀
      · subst hy0; simp [toFun, invFun]
      · by_cases hyw : y = w₂
        · subst hyw
          simp only [invFun, dif_neg hy0, ↓reduceDIte, toFun, dif_neg hw₁]
        · have hp := (e.symm ⟨y, hy0, hyw⟩).2
          simp only [toFun, invFun, dif_neg hy0, dif_neg hyw, dif_neg hp.1, dif_neg hp.2,
            Subtype.coe_eta, Equiv.apply_symm_apply]
    let g : Equiv.Perm V :=
      { toFun := toFun, invFun := invFun, left_inv := hleft, right_inv := hright }
    refine ⟨g, ?_⟩
    rw [mul_inv_eq_iff_eq_mul]
    refine Equiv.Perm.ext fun x => ?_
    simp only [Equiv.Perm.mul_apply]
    change toFun (σ₁ x) = σ₂ (toFun x)
    by_cases hx0 : x = v₀
    · rw [hx0]
      simp only [toFun, ↓reduceDIte]
      change toFun w₁ = w₂
      simp only [toFun, dif_neg hw₁, ↓reduceDIte]
    · by_cases hxw : x = w₁
      · rw [hxw]
        have hsx : σ₁ w₁ = v₀ := isPM_apply_apply h1 v₀
        simp only [toFun, dif_neg (hxw ▸ hx0), ↓reduceDIte, hsx]
        exact (isPM_apply_apply h2 v₀).symm
      · have hsx : σ₁ x ≠ v₀ ∧ σ₁ x ≠ w₁ := restrict_mem h1 v₀ ⟨x, hx0, hxw⟩
        have hcom := congr_arg Subtype.val (he_comm ⟨x, hx0, hxw⟩)
        have hep := (e ⟨x, hx0, hxw⟩).2
        change toFun (σ₁ x) = σ₂ (toFun x)
        simp only [toFun, dif_neg hx0, dif_neg hxw, dif_neg hsx.1, dif_neg hsx.2]
        simpa [τ₁, τ₂, restrictPM, restrictFun, dif_neg hep.1, dif_neg hep.2] using hcom

section OneFactorization

def factorM0Fun {m : ℕ} (r : ZMod m) : Option (ZMod m) → Option (ZMod m)
  | none => some r
  | some x => if x = r then none else some (2 * r - x)

lemma factorM0Fun_invol {m : ℕ} (r : ZMod m) (u : Option (ZMod m)) :
    factorM0Fun r (factorM0Fun r u) = u := by
  rcases u with _ | x
  · simp [factorM0Fun]
  · by_cases hxr : x = r
    · subst hxr; simp [factorM0Fun]
    · have hne : 2 * r - x ≠ r := fun h => hxr (by linear_combination -h)
      simp only [factorM0Fun, if_neg hxr, if_neg hne]
      congr 1; ring

def factorM0 {m : ℕ} (r : ZMod m) : Equiv.Perm (Option (ZMod m)) :=
  { toFun := factorM0Fun r
    invFun := factorM0Fun r
    left_inv := factorM0Fun_invol r
    right_inv := factorM0Fun_invol r }

lemma odd_coprime_two {m : ℕ} (hm : Odd m) : Nat.Coprime 2 m :=
  Nat.prime_two.coprime_iff_not_dvd.mpr (by rcases hm with ⟨t, rfl⟩; rintro ⟨q, hq⟩; omega)

lemma factorM0_isPM {m : ℕ} [NeZero m] (hm : Odd m) (r : ZMod m) :
    IsPM (factorM0 r) := by
  refine ⟨Equiv.Perm.ext (factorM0Fun_invol r), fun u => ?_⟩
  rcases u with _ | x
  · simp [factorM0, factorM0Fun]
  · dsimp only [factorM0, Equiv.coe_fn_mk, factorM0Fun]
    split_ifs with hxr
    · simp
    · intro heq
      have h2 : (2 : ZMod m) * r = (2 : ZMod m) * x := by
        have := Option.some.inj heq
        linear_combination this
      have hu : IsUnit (2 : ZMod m) := (ZMod.isUnit_iff_coprime 2 m).mpr (odd_coprime_two hm)
      exact hxr (hu.mul_left_cancel h2).symm

lemma factorM0_disjoint {m : ℕ} [NeZero m] (hm : Odd m) {r s : ZMod m} (hrs : r ≠ s) :
    ¬ ∃ S : Finset (Option (ZMod m)), S.card = 2 ∧
      (∀ x ∈ S, factorM0 r x ∈ S) ∧ (∀ x ∈ S, factorM0 s x ∈ S) := by
  rintro ⟨S, hcard, hr, hs⟩
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u, hu⟩ := hne
  have hru := hr u hu
  have hsu := hs u hu
  have hru_ne : factorM0 r u ≠ u := (factorM0_isPM hm r).2 u
  have hsu_ne : factorM0 s u ≠ u := (factorM0_isPM hm s).2 u
  have hsub : ({u, factorM0 r u} : Finset (Option (ZMod m))) ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have heqS : ({u, factorM0 r u} : Finset (Option (ZMod m))) = S :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hru_ne.symm, hcard])
  have hmem : factorM0 s u ∈ ({u, factorM0 r u} : Finset (Option (ZMod m))) :=
    heqS ▸ hsu
  have heq_apply : factorM0 s u = factorM0 r u := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2
    · exact absurd h1 hsu_ne
    · exact h2
  rcases u with _ | x
  · simp [factorM0, factorM0Fun] at heq_apply
    exact hrs heq_apply.symm
  · by_cases hxr : x = r
    · subst hxr
      have hms : factorM0 s (some x) = none := by
        simpa [factorM0, factorM0Fun] using heq_apply
      by_cases hxs : x = s
      · exact hrs hxs
      · simp [factorM0, factorM0Fun, hxs] at hms
    · by_cases hxs : x = s
      · subst hxs
        have hmr : factorM0 r (some x) = none := by
          simpa [factorM0, factorM0Fun] using heq_apply.symm
        simp [factorM0, factorM0Fun, hxr] at hmr
      · simp only [factorM0, Equiv.coe_fn_mk, factorM0Fun, if_neg hxs, if_neg hxr,
          Option.some.injEq] at heq_apply
        have h2 : (2 : ZMod m) * s = (2 : ZMod m) * r := by linear_combination heq_apply
        have hu2 : IsUnit (2 : ZMod m) := (ZMod.isUnit_iff_coprime 2 m).mpr (odd_coprime_two hm)
        exact hrs (hu2.mul_left_cancel h2).symm

end OneFactorization

end Arxiv211002175H2

theorem OMA.solution : OMA.R_arxiv_2110_02175_R1.H2 := by
  classical
  intro k hk F hF_pm hF_int
  have h2k_pos : 0 < 2 * k - 1 := by omega
  have : NeZero (2 * k - 1) := ⟨h2k_pos.ne'⟩
  have hm_odd : Odd (2 * k - 1) := ⟨k - 1, by omega⟩
  have hcard_opt : Fintype.card (Option (ZMod (2 * k - 1))) = Fintype.card (Fin (2 * k)) := by
    simp [ZMod.card]; omega
  let e : Option (ZMod (2 * k - 1)) ≃ Fin (2 * k) := Fintype.equivOfCardEq hcard_opt
  let M : ZMod (2 * k - 1) → Equiv.Perm (Fin (2 * k)) :=
    fun r => e.permCongr (Arxiv211002175H2.factorM0 r)
  have hM_pm : ∀ r, Arxiv211002175H2.IsPM (M r) := by
    intro r
    have h0 := Arxiv211002175H2.factorM0_isPM hm_odd r
    refine ⟨Equiv.Perm.ext fun x => ?_, ?_⟩
    · simp only [M, Equiv.Perm.mul_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply,
        Equiv.Perm.one_apply]
      exact (congrArg e (Arxiv211002175H2.isPM_apply_apply h0 (e.symm x))).trans (e.apply_symm_apply x)
    · intro x hx
      apply h0.2 (e.symm x)
      apply e.injective
      simpa [M, Equiv.permCongr_apply] using hx
  have hM_disj : ∀ {r s : ZMod (2 * k - 1)}, r ≠ s →
      ¬ OMA.S_arxiv_2110_02175.SetwiseIntersecting 1 (M r) (M s) := by
    rintro r s hrs ⟨S, hSc, hSr, hSs⟩
    apply Arxiv211002175H2.factorM0_disjoint hm_odd hrs
    refine ⟨S.image e.symm, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ e.symm.injective, hSc]
    · intro u hu
      rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
      refine Finset.mem_image.mpr ⟨M r x, hSr x hx, ?_⟩
      simp [M, Equiv.permCongr_apply]
    · intro u hu
      rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
      refine Finset.mem_image.mpr ⟨M s x, hSs x hx, ?_⟩
      simp [M, Equiv.permCongr_apply]
  have hconj_int : ∀ {π σ τ : Equiv.Perm (Fin (2 * k))},
      OMA.S_arxiv_2110_02175.SetwiseIntersecting 1 (π * σ * π⁻¹) (π * τ * π⁻¹) →
      OMA.S_arxiv_2110_02175.SetwiseIntersecting 1 σ τ := by
    rintro π σ τ ⟨S, hSc, hS1, hS2⟩
    refine ⟨S.image π.symm, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ π.symm.injective, hSc]
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      refine Finset.mem_image.mpr ⟨(π * σ * π⁻¹) y, hS1 y hy, ?_⟩
      simp [Equiv.Perm.mul_apply]
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      refine Finset.mem_image.mpr ⟨(π * τ * π⁻¹) y, hS2 y hy, ?_⟩
      simp [Equiv.Perm.mul_apply]
  have hupper : ∑ π : Equiv.Perm (Fin (2 * k)),
      ∑ r : ZMod (2 * k - 1), (if π * M r * π⁻¹ ∈ F then (1 : ℕ) else 0) ≤
      Fintype.card (Equiv.Perm (Fin (2 * k))) := by
    calc ∑ π : Equiv.Perm (Fin (2 * k)),
          ∑ r : ZMod (2 * k - 1), (if π * M r * π⁻¹ ∈ F then (1 : ℕ) else 0)
        ≤ ∑ _π : Equiv.Perm (Fin (2 * k)), 1 := by
          refine Finset.sum_le_sum fun π _ => ?_
          rw [← Finset.card_filter]
          refine Finset.card_le_one.mpr fun r hr s hs => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr hs
          by_contra hrs
          exact hM_disj hrs (hconj_int (hF_int _ hr _ hs))
      _ = Fintype.card (Equiv.Perm (Fin (2 * k))) := by simp
  let PM := Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * k)) => Arxiv211002175H2.IsPM σ)
  let r0 : ZMod (2 * k - 1) := 0
  let c : ℕ := (Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * k)) => π * M r0 * π⁻¹ = M r0)).card
  have hc_pos : 0 < c := by
    refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, by simp⟩⟩
  have hfiber : ∀ r : ZMod (2 * k - 1), ∀ σ ∈ PM,
      (Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * k)) => π * M r * π⁻¹ = σ)).card = c := by
    intro r σ hσ
    have hσ_pm : Arxiv211002175H2.IsPM σ := (Finset.mem_filter.mp hσ).2
    obtain ⟨g, hg⟩ :=
      Arxiv211002175H2.pm_transitive k (Fin (2 * k)) (by simp) (M r0) (M r) (hM_pm r0) (hM_pm r)
    obtain ⟨h, hh⟩ :=
      Arxiv211002175H2.pm_transitive k (Fin (2 * k)) (by simp) (M r) σ (hM_pm r) hσ_pm
    let u := g⁻¹ * h⁻¹
    refine Finset.card_bij (fun π _ => u * π * g) ?_ ?_ ?_
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      calc (u * π * g) * M r0 * (u * π * g)⁻¹
          = g⁻¹ * h⁻¹ * (π * (g * M r0 * g⁻¹) * π⁻¹) * h * g := by simp only [u]; group
        _ = g⁻¹ * h⁻¹ * (π * M r * π⁻¹) * h * g := by rw [hg]
        _ = g⁻¹ * h⁻¹ * σ * h * g := by rw [hπ]
        _ = g⁻¹ * h⁻¹ * (h * M r * h⁻¹) * h * g := by rw [hh]
        _ = g⁻¹ * M r * g := by group
        _ = g⁻¹ * (g * M r0 * g⁻¹) * g := by rw [hg]
        _ = M r0 := by group
    · intro π₁ _ π₂ _ heq
      have := congrArg (fun x => u⁻¹ * x * g⁻¹) heq
      simpa [mul_assoc] using this
    · intro π' hπ'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ'
      refine ⟨u⁻¹ * π' * g⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · calc (u⁻¹ * π' * g⁻¹) * M r * (u⁻¹ * π' * g⁻¹)⁻¹
            = h * g * (π' * (g⁻¹ * M r * g) * π'⁻¹) * g⁻¹ * h⁻¹ := by simp only [u]; group
          _ = h * g * (π' * (g⁻¹ * (g * M r0 * g⁻¹) * g) * π'⁻¹) * g⁻¹ * h⁻¹ := by rw [hg]
          _ = h * g * (π' * M r0 * π'⁻¹) * g⁻¹ * h⁻¹ := by group
          _ = h * g * M r0 * g⁻¹ * h⁻¹ := by rw [hπ']
          _ = h * (g * M r0 * g⁻¹) * h⁻¹ := by group
          _ = h * M r * h⁻¹ := by rw [hg]
          _ = σ := hh
      · group
  have htotal : Fintype.card (Equiv.Perm (Fin (2 * k))) = PM.card * c := by
    have hmap : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin (2 * k)))),
        π * M r0 * π⁻¹ ∈ PM :=
      fun π _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Arxiv211002175H2.isPM_conj (hM_pm r0)⟩
    calc Fintype.card (Equiv.Perm (Fin (2 * k)))
        = (Finset.univ : Finset (Equiv.Perm (Fin (2 * k)))).card := (Finset.card_univ).symm
      _ = ∑ σ ∈ PM, (Finset.univ.filter (fun π => π * M r0 * π⁻¹ = σ)).card :=
          Finset.card_eq_sum_card_fiberwise hmap
      _ = ∑ _σ ∈ PM, c := Finset.sum_congr rfl (fun σ hσ => hfiber r0 σ hσ)
      _ = PM.card * c := by simp
  have hPM_card : PM.card = Nat.doubleFactorial (2 * k - 1) := by
    have heq : PM.card = Nat.card {σ : Equiv.Perm (Fin (2 * k)) // Arxiv211002175H2.IsPM σ} := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
    rw [heq]
    exact Arxiv211002175H2.card_pm_of_card_eq k (Fin (2 * k)) (by simp)
  have hF_sub : F ⊆ PM := fun σ hσ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF_pm σ hσ⟩
  have hdouble : (2 * k - 1) * (F.card * c) ≤ Fintype.card (Equiv.Perm (Fin (2 * k))) := by
    have hsum_F : ∀ r : ZMod (2 * k - 1),
        (Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * k)) => π * M r * π⁻¹ ∈ F)).card =
          F.card * c := by
      intro r
      have hmap : ∀ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * k)) => π * M r * π⁻¹ ∈ F),
          π * M r * π⁻¹ ∈ F := fun π hπ => (Finset.mem_filter.mp hπ).2
      rw [Finset.card_eq_sum_card_fiberwise hmap]
      have hcongr : ∑ σ ∈ F, ((Finset.univ.filter (fun π => π * M r * π⁻¹ ∈ F)).filter
          (fun π => π * M r * π⁻¹ = σ)).card = ∑ _σ ∈ F, c := by
        refine Finset.sum_congr rfl fun σ hσ => ?_
        have hflt : (Finset.univ.filter (fun π => π * M r * π⁻¹ ∈ F)).filter
            (fun π => π * M r * π⁻¹ = σ) =
            Finset.univ.filter (fun π => π * M r * π⁻¹ = σ) := by
          ext π
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hσ, h⟩⟩
        rw [hflt, hfiber r σ (hF_sub hσ)]
      rw [hcongr]
      simp
    calc (2 * k - 1) * (F.card * c)
        = ∑ _r : ZMod (2 * k - 1), (F.card * c) := by
          simp [ZMod.card]
      _ = ∑ r : ZMod (2 * k - 1),
            (Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * k)) => π * M r * π⁻¹ ∈ F)).card :=
          Finset.sum_congr rfl fun r _ => (hsum_F r).symm
      _ = ∑ r : ZMod (2 * k - 1), ∑ π : Equiv.Perm (Fin (2 * k)),
            (if π * M r * π⁻¹ ∈ F then (1 : ℕ) else 0) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.card_filter]
      _ = ∑ π : Equiv.Perm (Fin (2 * k)), ∑ r : ZMod (2 * k - 1),
            (if π * M r * π⁻¹ ∈ F then (1 : ℕ) else 0) := Finset.sum_comm
      _ ≤ Fintype.card (Equiv.Perm (Fin (2 * k))) := hupper
  rw [htotal, hPM_card] at hdouble
  have hdf : Nat.doubleFactorial (2 * k - 1) = (2 * k - 1) * Nat.doubleFactorial (2 * k - 3) := by
    rw [show 2 * k - 1 = (2 * k - 2) + 1 by omega, Nat.doubleFactorial_add_one,
      show 2 * k - 2 + 1 = 2 * k - 1 by omega, show 2 * k - 2 - 1 = 2 * k - 3 by omega]
  rw [hdf, mul_assoc] at hdouble
  have hle : F.card * c ≤ Nat.doubleFactorial (2 * k - 3) * c :=
    Nat.le_of_mul_le_mul_left hdouble h2k_pos
  have hle' : F.card ≤ Nat.doubleFactorial (2 * k - 3) :=
    Nat.le_of_mul_le_mul_right hle hc_pos
  simpa [show 2 * 1 - 1 = 1 by rfl, show 2 * k - 2 * 1 - 1 = 2 * k - 3 by omega] using hle'
