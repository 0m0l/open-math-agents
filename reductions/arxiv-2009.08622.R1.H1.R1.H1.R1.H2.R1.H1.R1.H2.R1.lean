import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
Credit: @bigdegenenergy

Split of the unit part of the two-descent over `K = ℚ(T)` for `y² = x³ + A x + B`.
Let `g = X³ + A X + B` and `L = K[θ]/(g)`.  For a nonzero `d ∈ ℚ[T]` a `d`-unit is
`u` with `u v = 1` and `dᵏ u`, `dᵏ v` integral over `ℚ[T]`.
H1 (valuation vector): the valuations at the finitely many places over `d` and over
infinity give a vector `ν u ∈ ℤⁿ`, additive on `d`-units; if `ν u = 0` then `u` is
integral over `ℚ[T]` and over `ℚ[1/T]`.
H2 (constants): an element integral over `ℚ[T]` and over `ℚ[1/T]` is integral over `ℚ`.
The file proves the rest: the image of `ν` is a subgroup of `ℤⁿ`, so it is finitely
generated (Noetherian), and its classes modulo twice the image are finitely many;
representatives of these classes give the finite set of the unit part.
-/

namespace OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

open Polynomial
open OMA.S_arxiv_2009_08622

/-- Valuation vector: for every nonzero `d` there are finitely many places of `L`
(the places over `d` and the places over infinity) and the vector `ν` of valuations
at them.  It is additive on `d`-units, and a `d`-unit with `ν u = 0` has no zeros or
poles at all: it is integral over `ℚ[T]` and integral over `ℚ[1/T]`
(the ring map `ℚ[X] → L`, `X ↦ 1/T`). -/
def H1 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    ∀ d : ℚ[X], d ≠ 0 → ∃ n : ℕ, ∃ ν : AdjoinRoot g → (Fin n → ℤ),
      (∀ a b a' b' : AdjoinRoot g, a * a' = 1 → b * b' = 1 →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * a) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * a')) →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * b) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * b')) →
        ν (a * b) = ν a + ν b) ∧
      (∀ u v : AdjoinRoot g, u * v = 1 →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * u) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * v)) →
        ν u = 0 →
        IsIntegral ℚ[X] u ∧
          RingHom.IsIntegralElem ((algebraMap (RatFunc ℚ) (AdjoinRoot g)).comp
            (Polynomial.eval₂RingHom (algebraMap ℚ (RatFunc ℚ)) (RatFunc.X⁻¹))) u)

/-- Constants: an element of `L` integral over `ℚ[T]` and over `ℚ[1/T]` is integral
over `ℚ` (the coefficients of its characteristic polynomial over `ℚ(T)` lie in
`ℚ[T] ∩ ℚ[1/T] = ℚ`). -/
def H2 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    ∀ u : AdjoinRoot g, IsIntegral ℚ[X] u →
      RingHom.IsIntegralElem ((algebraMap (RatFunc ℚ) (AdjoinRoot g)).comp
        (Polynomial.eval₂RingHom (algebraMap ℚ (RatFunc ℚ)) (RatFunc.X⁻¹))) u →
      IsIntegral ℚ u

theorem fin_mod_sq {A : Type*} [CommRing A] (D : A → Prop) (Cst : A → Prop) (n : ℕ)
    (ν : A → (Fin n → ℤ))
    (hone : D 1) (hmul : ∀ a b, D a → D b → D (a * b))
    (hinv : ∀ a, D a → ∃ b, D b ∧ a * b = 1)
    (hν : ∀ a b, D a → D b → ν (a * b) = ν a + ν b)
    (hker : ∀ a, D a → ν a = 0 → Cst a) :
    ∃ T : Finset A, ∀ u, D u → ∃ t ∈ T, ∃ c w : A, Cst c ∧ u = t * c * w ^ 2 := by
  classical
  have h1 : ν 1 = 0 := by
    have h := hν 1 1 hone hone
    rw [mul_one] at h
    simpa using h
  have hneg : ∀ a b, D a → D b → a * b = 1 → ν b = -ν a := by
    intro a b ha hb hab
    have h := hν a b ha hb
    rw [hab, h1] at h
    exact (neg_eq_of_add_eq_zero_right h.symm).symm
  let Λ : AddSubgroup (Fin n → ℤ) :=
    { carrier := {x | ∃ a, D a ∧ ν a = x}
      zero_mem' := ⟨1, hone, h1⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a * b, hmul a b ha hb, hν a b ha hb⟩
      neg_mem' := by
        rintro _ ⟨a, ha, rfl⟩
        obtain ⟨b, hb, hab⟩ := hinv a ha
        exact ⟨b, hb, hneg a b ha hb hab⟩ }
  have hmemΛ : ∀ x, x ∈ Λ.toIntSubmodule ↔ ∃ a, D a ∧ ν a = x := fun x => Iff.rfl
  have hfg : Λ.toIntSubmodule.FG := IsNoetherian.noetherian _
  obtain ⟨m, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hfg
  have hsmem : ∀ i, s i ∈ Λ.toIntSubmodule := fun i => by
    rw [← hs]; exact Submodule.subset_span ⟨i, rfl⟩
  let F : Finset (Fin n → ℤ) :=
    Finset.univ.image (fun e : Fin m → Bool => ∑ i, (if e i then (1 : ℤ) else 0) • s i)
  let rep : (Fin n → ℤ) → A := fun f => if h : ∃ a, D a ∧ ν a = f then h.choose else 0
  refine ⟨F.image rep, ?_⟩
  intro u hu
  have hx : ν u ∈ Λ.toIntSubmodule := ⟨u, hu, rfl⟩
  rw [← hs, Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨c, hc⟩ := hx
  set f : Fin n → ℤ := ∑ i, (c i % 2) • s i with hf
  set y : Fin n → ℤ := ∑ i, (c i / 2) • s i with hy
  have hfF : f ∈ F := by
    refine Finset.mem_image.mpr ⟨fun i => decide (c i % 2 = 1), Finset.mem_univ _, ?_⟩
    rw [hf]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    congr 1
    rcases Int.emod_two_eq_zero_or_one (c i) with h | h <;> simp [h]
  have hfΛ : f ∈ Λ.toIntSubmodule :=
    Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hsmem i))
  have hyΛ : y ∈ Λ.toIntSubmodule :=
    Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hsmem i))
  have hdec : ν u = f + (2 : ℤ) • y := by
    rw [← hc, hf, hy, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [smul_smul, ← add_smul, show c i % 2 + 2 * (c i / 2) = c i by omega]
  have hrep : D (rep f) ∧ ν (rep f) = f := by
    have h : ∃ a, D a ∧ ν a = f := (hmemΛ f).mp hfΛ
    simp only [rep, dif_pos h]
    exact h.choose_spec
  obtain ⟨w, hw, hwy⟩ := (hmemΛ y).mp hyΛ
  set t := rep f with ht
  obtain ⟨t', ht', htt⟩ := hinv t hrep.1
  obtain ⟨w', hw', hww⟩ := hinv w hw
  refine ⟨t, Finset.mem_image_of_mem _ hfF, u * t' * w' ^ 2, w, ?_, ?_⟩
  · apply hker
    · rw [pow_two]
      exact hmul _ _ (hmul _ _ hu ht') (hmul _ _ hw' hw')
    · rw [pow_two, hν _ _ (hmul _ _ hu ht') (hmul _ _ hw' hw'), hν _ _ hu ht',
        hν _ _ hw' hw', hneg _ _ hrep.1 ht' htt, hneg _ _ hw hw' hww, hdec, hrep.2, hwy]
      abel
  · rw [show t * (u * t' * w' ^ 2) * w ^ 2 = u * (t * t') * (w * w') ^ 2 by ring, htt, hww]
    ring

theorem dunit_fin {A : Type*} [CommRing A] [Algebra ℚ[X] A] [Algebra ℚ A] (dd : A) (n : ℕ)
    (ν : A → (Fin n → ℤ))
    (hν : ∀ a b a' b' : A, a * a' = 1 → b * b' = 1 →
      (∃ k : ℕ, IsIntegral ℚ[X] (dd ^ k * a) ∧ IsIntegral ℚ[X] (dd ^ k * a')) →
      (∃ k : ℕ, IsIntegral ℚ[X] (dd ^ k * b) ∧ IsIntegral ℚ[X] (dd ^ k * b')) →
      ν (a * b) = ν a + ν b)
    (hker : ∀ u v : A, u * v = 1 →
      (∃ k : ℕ, IsIntegral ℚ[X] (dd ^ k * u) ∧ IsIntegral ℚ[X] (dd ^ k * v)) →
      ν u = 0 → IsIntegral ℚ u) :
    ∃ T : Finset A, ∀ u v : A, u * v = 1 →
      (∃ k : ℕ, IsIntegral ℚ[X] (dd ^ k * u) ∧ IsIntegral ℚ[X] (dd ^ k * v)) →
      ∃ t ∈ T, ∃ c w : A, IsIntegral ℚ c ∧ u = t * c * w ^ 2 := by
  obtain ⟨T, hT⟩ := fin_mod_sq
    (fun u => ∃ v, u * v = 1 ∧ ∃ k : ℕ, IsIntegral ℚ[X] (dd ^ k * u) ∧
      IsIntegral ℚ[X] (dd ^ k * v))
    (fun c => IsIntegral ℚ c) n ν
    ⟨1, mul_one 1, 0, by simpa using isIntegral_one, by simpa using isIntegral_one⟩
    (by
      rintro a b ⟨a', haa, ka, ha1, ha2⟩ ⟨b', hbb, kb, hb1, hb2⟩
      refine ⟨a' * b', ?_, ka + kb, ?_, ?_⟩
      · rw [show a * b * (a' * b') = (a * a') * (b * b') by ring, haa, hbb, mul_one]
      · rw [show dd ^ (ka + kb) * (a * b) = (dd ^ ka * a) * (dd ^ kb * b) by ring]
        exact ha1.mul hb1
      · rw [show dd ^ (ka + kb) * (a' * b') = (dd ^ ka * a') * (dd ^ kb * b') by ring]
        exact ha2.mul hb2)
    (by
      rintro a ⟨a', haa, k, h1, h2⟩
      exact ⟨a', ⟨a, by rw [mul_comm]; exact haa, k, h2, h1⟩, haa⟩)
    (by
      rintro a b ⟨a', haa, ha⟩ ⟨b', hbb, hb⟩
      exact hν a b a' b' haa hbb ha hb)
    (by
      rintro a ⟨a', haa, ha⟩ h0
      exact hker a a' haa ha h0)
  exact ⟨T, fun u v huv hk => hT u ⟨v, huv, hk⟩⟩

theorem main : H1 → H2 → OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 P hP
  have h1' := h1 P hP
  have h2' := h2 P hP
  dsimp only at h1' h2' ⊢
  intro d hd
  obtain ⟨n, ν, hν, hker⟩ := h1' d hd
  exact dunit_fin _ n ν hν
    (fun u v huv hk h0 => h2' u (hker u v huv hk h0).1 (hker u v huv hk h0).2)

end OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
