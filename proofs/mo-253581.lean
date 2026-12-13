import OMAStatements.S_mo_253581
import Mathlib

namespace MO253581P

abbrev F2 := FreeGroup (Fin 2)
abbrev G5 := Multiplicative (ZMod 5 × ZMod 5)

def abZ : F2 →* Multiplicative (ℤ × ℤ) :=
  FreeGroup.lift (fun i => Multiplicative.ofAdd (if i = 0 then ((1 : ℤ), (0 : ℤ)) else (0, 1)))

lemma formula {R : Type} [CommRing R] (f : F2 →* Multiplicative (R × R)) (w : F2) :
    Multiplicative.toAdd (f w) =
      (Multiplicative.toAdd (abZ w)).1 • Multiplicative.toAdd (f (FreeGroup.of 0)) +
      (Multiplicative.toAdd (abZ w)).2 • Multiplicative.toAdd (f (FreeGroup.of 1)) := by
  refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
  · simp
  · intro x
    fin_cases x <;> simp [abZ]
  · intro x hx
    simp only [map_inv, toAdd_inv, Prod.fst_neg, Prod.snd_neg, neg_smul]
    rw [hx]
    abel
  · intro x y hx hy
    simp only [map_mul, toAdd_mul, Prod.fst_add, Prod.snd_add, add_smul]
    rw [hx, hy]
    abel

def D {R : Type} [CommRing R] (f : F2 →* Multiplicative (R × R)) : R :=
  (Multiplicative.toAdd (f (FreeGroup.of 0))).1 * (Multiplicative.toAdd (f (FreeGroup.of 1))).2 -
    (Multiplicative.toAdd (f (FreeGroup.of 0))).2 * (Multiplicative.toAdd (f (FreeGroup.of 1))).1

def dZ (τ : F2 →* F2) : ℤ := D (abZ.comp τ)

lemma D_comp {R : Type} [CommRing R] (f : F2 →* Multiplicative (R × R)) (τ : F2 →* F2) :
    D (f.comp τ) = (dZ τ : R) * D f := by
  simp only [D, dZ, MonoidHom.comp_apply]
  rw [formula f (τ (FreeGroup.of 0)), formula f (τ (FreeGroup.of 1))]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
  simp only [zsmul_eq_mul]
  push_cast
  ring

lemma D_abZ : D abZ = 1 := by simp [D, abZ]

lemma dZ_pm (σ : MulAut F2) : dZ σ.toMonoidHom = 1 ∨ dZ σ.toMonoidHom = -1 := by
  have h := D_comp (R := ℤ) (abZ.comp σ.toMonoidHom) σ⁻¹.toMonoidHom
  have e : (abZ.comp σ.toMonoidHom).comp σ⁻¹.toMonoidHom = abZ := by
    apply FreeGroup.ext_hom
    intro i
    simp
  rw [e, D_abZ] at h
  have h2 : dZ σ.toMonoidHom * dZ σ⁻¹.toMonoidHom = 1 := by
    rw [mul_comm]; exact (h.symm.trans (by simp [dZ]))
  exact Int.eq_one_or_neg_one_of_mul_eq_one h2

lemma Dsq_comp (f : F2 →* G5) (σ : MulAut F2) :
    D (f.comp σ.toMonoidHom) ^ 2 = D f ^ 2 := by
  rw [D_comp]
  rcases dZ_pm σ with h | h <;> rw [h] <;> push_cast <;> ring

lemma D_inv (f : F2 →* G5) : D f⁻¹ = D f := by
  simp [D]

abbrev S := {f : F2 →* G5 // Function.Surjective f}

def invS (f : S) : S :=
  ⟨f.1⁻¹, fun y => by
    obtain ⟨x, hx⟩ := f.2 y⁻¹
    exact ⟨x, by simp [hx]⟩⟩

def gS (f : S) : S := if D f.1 ^ 2 = 1 then f else invS f

lemma gS_inv : Function.Involutive gS := by
  intro f
  by_cases h : D f.1 ^ 2 = 1
  · simp [gS, h]
  · have h' : ¬ D (invS f).1 ^ 2 = 1 := by simpa [invS, D_inv] using h
    simp only [gS, h, if_false, h']
    apply Subtype.ext
    simp [invS]

lemma surj_of (a b : ZMod 5 × ZMod 5)
    (h : ∀ y : ZMod 5 × ZMod 5, ∃ k l : Fin 5, (k : ℕ) • a + (l : ℕ) • b = y) :
    Function.Surjective (FreeGroup.lift (fun i : Fin 2 =>
      if i = 0 then Multiplicative.ofAdd a else Multiplicative.ofAdd b) : F2 →* G5) := by
  intro y
  obtain ⟨k, l, hkl⟩ := h (Multiplicative.toAdd y)
  refine ⟨FreeGroup.of 0 ^ (k : ℕ) * FreeGroup.of 1 ^ (l : ℕ), ?_⟩
  apply Multiplicative.toAdd.injective
  simpa [nsmul_eq_mul] using hkl

lemma surj1 : ∀ y : ZMod 5 × ZMod 5, ∃ k l : Fin 5,
    (k : ℕ) • ((1 : ZMod 5), (0 : ZMod 5)) + (l : ℕ) • ((0 : ZMod 5), (1 : ZMod 5)) = y := by
  decide +kernel

lemma surj2 : ∀ y : ZMod 5 × ZMod 5, ∃ k l : Fin 5,
    (k : ℕ) • ((2 : ZMod 5), (0 : ZMod 5)) + (l : ℕ) • ((0 : ZMod 5), (1 : ZMod 5)) = y := by
  decide +kernel

end MO253581P

open MO253581P in
theorem OMA.solution : type_of% @OMA.S_mo_253581.main := by
  refine ⟨G5, inferInstance, inferInstance, Function.Involutive.toPerm gS gS_inv, ?_, ?_⟩
  · intro σ f g hg
    simp only [Function.Involutive.coe_toPerm]
    have hD : D g.1 ^ 2 = D f.1 ^ 2 := by rw [hg]; exact Dsq_comp f.1 σ
    by_cases h : D f.1 ^ 2 = 1
    · have h' : D g.1 ^ 2 = 1 := hD ▸ h
      rw [show gS g = g from if_pos h', show gS f = f from if_pos h]
      exact hg
    · have h' : ¬ D g.1 ^ 2 = 1 := hD ▸ h
      rw [show gS g = invS g from if_neg h', show gS f = invS f from if_neg h]
      show g.1⁻¹ = f.1⁻¹.comp _
      rw [hg]
      exact MonoidHom.ext fun w => rfl
  · rintro ⟨α, hα⟩
    let f1 : S := ⟨_, surj_of _ _ surj1⟩
    let f2 : S := ⟨_, surj_of _ _ surj2⟩
    have hf1 : D f1.1 = 1 := by simp [f1, D]
    have hf2 : D f2.1 = 2 := by simp [f2, D]
    have e1 := hα f1
    have e2 := hα f2
    have g1 : gS f1 = f1 := by simp [gS, hf1]
    have g2 : gS f2 = invS f2 := by
      have : ¬ D f2.1 ^ 2 = 1 := by rw [hf2]; decide
      simp [gS, this]
    simp only [Function.Involutive.coe_toPerm] at e1 e2
    rw [g1] at e1
    rw [g2] at e2
    have a1 := congrArg (fun h => h (FreeGroup.of 0)) e1
    have a2 := congrArg (fun h => h (FreeGroup.of 0)) e2
    simp [f1, f2, invS] at a1 a2
    have h2 : (Multiplicative.ofAdd ((2 : ZMod 5), (0 : ZMod 5)) : G5) =
        Multiplicative.ofAdd ((1 : ZMod 5), (0 : ZMod 5)) *
          Multiplicative.ofAdd ((1 : ZMod 5), (0 : ZMod 5)) := by decide
    rw [h2, map_mul, ← a1] at a2
    revert a2
    decide
