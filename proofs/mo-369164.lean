import OMAStatements.S_mo_369164
import Mathlib

namespace OMA_H_S
open MvPolynomial

theorem irr {k : ℕ} (S : Set (Fin k → ℂ)) (s : Finset (Fin k))
    (hS : ∀ x, x ∈ S ↔ ∀ i ∈ s, x i = 0) :
    S.Nonempty ∧ ∀ P Q : MvPolynomial (Fin k) ℂ, (∀ x ∈ S, eval x (P * Q) = 0) →
      (∀ x ∈ S, eval x P = 0) ∨ (∀ x ∈ S, eval x Q = 0) := by
  let g : Fin k → MvPolynomial (Fin k) ℂ := fun i => if i ∈ s then 0 else X i
  have ev : ∀ (R : MvPolynomial (Fin k) ℂ) x,
      eval x (bind₁ g R) = eval (fun i => eval x (g i)) R := fun R x => eval₂Hom_bind₁ _ _ _ _
  have mem : ∀ x, (fun i => eval x (g i)) ∈ S := fun x => (hS _).2 fun i hi => by simp [g, hi]
  have fix : ∀ x ∈ S, (fun i => eval x (g i)) = x := by
    intro x hx
    funext i
    by_cases hi : i ∈ s <;> simp [g, hi, (hS x).1 hx i]
  refine ⟨⟨_, mem 0⟩, fun P Q h => ?_⟩
  have h0 : bind₁ g P * bind₁ g Q = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [← map_mul, ev, map_zero]
    exact h _ (mem x)
  refine (mul_eq_zero.1 h0).imp ?_ ?_ <;> intro h1 x hx <;> rw [← fix x hx, ← ev, h1, map_zero]

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_369164.main := by
  intro f f₁ conormal zarIrred
  have sq : ∀ b : ℂ, ∃ y : ℂ, y ^ 2 = b := fun b => IsAlgClosed.exists_pow_nat_eq b two_pos
  have hf : Function.Surjective f := by
    intro c
    by_cases h : c 0 = 0
    · obtain ⟨y, hy⟩ := sq (c 1)
      refine ⟨![0, y, 0], ?_⟩
      funext i; fin_cases i <;> simp [f, h, hy]
    · refine ⟨![c 0, 0, c 1 / c 0 ^ 2], ?_⟩
      funext i; fin_cases i <;> simp [f]
      field_simp
  have hf1 : Function.Surjective f₁ := by
    intro c
    obtain ⟨y, hy⟩ := sq (c 2)
    refine ⟨![c 0, c 1, 0, 0, y], ?_⟩
    funext i; fin_cases i <;> simp [f₁, hy]
  have D : ∀ p d : Fin 3 → ℂ, fderiv ℂ f p d =
      ![d 0, 2 * p 0 * p 2 * d 0 + p 0 ^ 2 * d 2 + 2 * p 1 * d 1] := by
    intro p d
    let pr : Fin 3 → ((Fin 3 → ℂ) →L[ℂ] ℂ) := fun i => ContinuousLinearMap.proj i
    have h := fun i => hasFDerivAt_apply (𝕜 := ℂ) i p
    have H : HasFDerivAt f (ContinuousLinearMap.pi ![pr 0,
        (2 * p 0 * p 2) • pr 0 + (p 0 ^ 2) • pr 2 + (2 * p 1) • pr 1]) p := by
      apply hasFDerivAt_pi''
      intro i
      fin_cases i
      · simpa [f] using h 0
      · exact ((((h 0).pow 2).mul (h 2)).add ((h 1).pow 2)).congr_fderiv (by ext; simp [pr]; ring)
    rw [H.fderiv]
    funext i; fin_cases i <;> simp [pr]
  have D1 : ∀ p d : Fin 5 → ℂ, fderiv ℂ f₁ p d =
      ![d 0, d 1, p 0 * d 2 + p 2 * d 0 + p 1 * d 3 + p 3 * d 1 + 2 * p 4 * d 4] := by
    intro p d
    let pr : Fin 5 → ((Fin 5 → ℂ) →L[ℂ] ℂ) := fun i => ContinuousLinearMap.proj i
    have h := fun i => hasFDerivAt_apply (𝕜 := ℂ) i p
    have H : HasFDerivAt f₁ (ContinuousLinearMap.pi ![pr 0, pr 1,
        p 0 • pr 2 + p 2 • pr 0 + p 1 • pr 3 + p 3 • pr 1 + (2 * p 4) • pr 4]) p := by
      apply hasFDerivAt_pi''
      intro i
      fin_cases i
      · simpa [f₁] using h 0
      · simpa [f₁] using h 1
      · exact ((((h 0).mul (h 2)).add ((h 1).mul (h 3))).add ((h 4).pow 2)).congr_fderiv
          (by ext; simp [pr]; ring)
    rw [H.fderiv]
    funext i; fin_cases i <;> simp [pr]
  have sub : ∀ p : Fin 3 → ℂ, Function.Surjective (fderiv ℂ f p) ↔ p 0 ≠ 0 ∨ p 1 ≠ 0 := by
    intro p
    constructor
    · intro hs
      by_contra hc
      rw [not_or, not_not, not_not] at hc
      obtain ⟨d, hd⟩ := hs ![0, 1]
      have := congrFun hd 1
      rw [D] at this
      simp [hc.1, hc.2] at this
    · intro h c
      by_cases h0 : p 0 = 0
      · have h1 : p 1 ≠ 0 := h.resolve_left (not_not.2 h0)
        refine ⟨![c 0, c 1 / (2 * p 1), 0], ?_⟩
        rw [D]; funext i; fin_cases i <;> simp [h0]
        field_simp
      · refine ⟨![c 0, 0, (c 1 - 2 * p 0 * p 2 * c 0) / p 0 ^ 2], ?_⟩
        rw [D]; funext i; fin_cases i <;> simp
        field_simp
        ring
  have dec2 : ∀ (ω : (Fin 2 → ℂ) →L[ℂ] ℂ) (v : Fin 2 → ℂ),
      ω v = v 0 * ω (Pi.single 0 1) + v 1 * ω (Pi.single 1 1) := by
    intro ω v
    have : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by
      funext i; fin_cases i <;> simp
    conv_lhs => rw [this]
    rw [map_add, map_smul, map_smul]; rfl
  have dec3 : ∀ (ω : (Fin 3 → ℂ) →L[ℂ] ℂ) (v : Fin 3 → ℂ),
      ω v = v 0 * ω (Pi.single 0 1) + v 1 * ω (Pi.single 1 1) + v 2 * ω (Pi.single 2 1) := by
    intro ω v
    have : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1 := by
      funext i; fin_cases i <;> simp
    conv_lhs => rw [this]
    rw [map_add, map_add, map_smul, map_smul, map_smul]; rfl
  refine ⟨⟨?_, hf, ?_, ?_, sub, ?_⟩, ?_, hf1, ?_⟩
  · apply contDiff_pi.2
    intro i
    fin_cases i <;> simp [f] <;> fun_prop
  · intro a b ha
    refine ⟨{ toFun := fun y => ⟨![a, y, (b - y ^ 2) / a ^ 2], ?_⟩
              invFun := fun p => p.1 1
              left_inv := fun y => by simp
              right_inv := ?_ }⟩
    · funext i; fin_cases i <;> simp [f]
      field_simp
      ring
    · rintro ⟨p, hp⟩
      have h0 := congrFun hp 0
      have h1 := congrFun hp 1
      simp [f] at h0 h1
      apply Subtype.ext
      funext i; fin_cases i <;> simp [h0]
      rw [← h1, h0]
      field_simp
      ring
  · intro b
    ext p
    simp +contextual [f, funext_iff, Fin.forall_fin_two]
  · intro Z₀ Z₁ Z₀c Z₁c W₁
    have h1 : Module.finrank ℂ W₁ = 1 := by
      have hW : W₁ = Submodule.span ℂ {Pi.single 3 1} := by
        apply le_antisymm
        · intro x hx
          obtain ⟨a, b, c⟩ := (show x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 from hx)
          rw [Submodule.mem_span_singleton]
          refine ⟨x 3, ?_⟩
          funext i; fin_cases i <;> simp [a, b, c]
        · rw [Submodule.span_le, Set.singleton_subset_iff]
          show _ ∧ _ ∧ _
          simp
      rw [hW]; exact finrank_span_singleton (by simp)
    refine ⟨?_, fun h => ?_, fun h => ?_, OMA_H_S.irr Z₀c {2, 3} (by simp [Z₀c]),
      OMA_H_S.irr Z₁c {0, 1, 2} (by simp [Z₁c]), ⟨{MvPolynomial.X 2, MvPolynomial.X 3}, ?_⟩,
      ⟨{MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2}, ?_⟩, h1, by simp [h1]⟩
    · ext ⟨a, ω⟩
      constructor
      · rintro ⟨p, hp, hω⟩
        dsimp only at hp hω
        by_cases h : p 0 ≠ 0 ∨ p 1 ≠ 0
        · left
          refine ⟨trivial, ?_⟩
          show ω = 0
          apply ContinuousLinearMap.ext
          intro v
          obtain ⟨d, hd⟩ := (sub p).2 h v
          have := DFunLike.congr_fun hω d
          simpa [hd] using this
        · rw [not_or, not_not, not_not] at h
          right
          refine ⟨?_, ?_⟩
          · show a = 0
            rw [← hp]
            funext i; fin_cases i <;> simp [f, h.1, h.2]
          · show ω (Pi.single 0 1) = 0
            have := DFunLike.congr_fun hω (Pi.single 0 1)
            rw [ContinuousLinearMap.comp_apply, D, dec2] at this
            simpa [h.1, h.2] using this
      · rintro (⟨-, h⟩ | ⟨ha, h⟩)
        · have h' : ω = 0 := h
          obtain ⟨p, hp⟩ := hf a
          exact ⟨p, hp, by simp [h']⟩
        · have ha' : a = 0 := ha
          have h' : ω (Pi.single 0 1) = 0 := h
          refine ⟨0, ?_, ?_⟩
          · show f 0 = a
            rw [ha']; funext i; fin_cases i <;> simp [f]
          · apply ContinuousLinearMap.ext
            intro d
            show ω (fderiv ℂ f 0 d) = 0
            rw [D, dec2]
            simp [h']
    · simpa using DFunLike.congr_fun (@h (0, .proj 1) ⟨rfl, by simp⟩).2 1
    · simpa using congrFun (@h (1, 0) ⟨trivial, rfl⟩).1 0
    · ext x; simp [Z₀c]
    · ext x; simp [Z₁c]
  · apply contDiff_pi.2
    intro i
    fin_cases i <;> simp [f₁] <;> fun_prop
  · intro W Wc Wbar Mbar
    have irrW : zarIrred Wbar := OMA_H_S.irr Wbar {0, 1, 2} (by simp [Wbar])
    have h3 : Module.finrank ℂ Mbar = 3 := by
      let e : Mbar ≃ₗ[ℂ] (Fin 3 → ℂ) :=
        { toFun := fun x => ![x.1 3, x.1 4, x.1 5]
          map_add' := fun x y => by simp
          map_smul' := fun c x => by simp
          invFun := fun y => ⟨![0, 0, 0, y 0, y 1, y 2], by
            show _ ∧ _ ∧ _
            simp⟩
          left_inv := fun x => by
            obtain ⟨a, b, c⟩ := (show x.1 0 = 0 ∧ x.1 1 = 0 ∧ x.1 2 = 0 from x.2)
            apply Subtype.ext
            funext i; fin_cases i <;> simp [a, b, c]
          right_inv := fun y => by funext i; fin_cases i <;> simp }
      rw [e.finrank_eq, Module.finrank_fin_fun]
    refine ⟨?_, fun P => ⟨fun h => ?_, fun h x hx => h x ⟨hx.1, hx.2.1, hx.2.2.1⟩⟩, irrW, h3,
      by rw [h3, Module.finrank_fin_fun]⟩
    · ext ⟨a, ω⟩
      constructor
      · rintro ⟨p, hp, hω⟩
        dsimp only at hp hω
        have E : ∀ d : Fin 5 → ℂ, d 0 * ω (Pi.single 0 1) + d 1 * ω (Pi.single 1 1)
            + (p 0 * d 2 + p 2 * d 0 + p 1 * d 3 + p 3 * d 1 + 2 * p 4 * d 4) * ω (Pi.single 2 1) = 0 := by
          intro d
          have := DFunLike.congr_fun hω d
          rw [ContinuousLinearMap.comp_apply, D1, dec3] at this
          simpa using this
        by_cases h : ω (Pi.single 2 1) = 0
        · left
          refine ⟨trivial, ?_⟩
          show ω = 0
          have a0 := E (Pi.single 0 1)
          have a1 := E (Pi.single 1 1)
          simp [h] at a0 a1
          apply ContinuousLinearMap.ext
          intro v
          rw [dec3]
          simp [a0, a1, h]
        · right
          refine ⟨?_, h⟩
          show a = 0
          have a2 := E (Pi.single 2 1)
          have a3 := E (Pi.single 3 1)
          have a4 := E (Pi.single 4 1)
          simp [h] at a2 a3 a4
          rw [← hp]
          funext i; fin_cases i <;> simp [f₁, a2, a3, a4]
      · rintro (⟨-, h⟩ | ⟨ha, h⟩)
        · have h' : ω = 0 := h
          obtain ⟨p, hp⟩ := hf1 a
          exact ⟨p, hp, by simp [h']⟩
        · have ha' : a = 0 := ha
          have h' : ω (Pi.single 2 1) ≠ 0 := h
          refine ⟨![0, 0, -ω (Pi.single 0 1) / ω (Pi.single 2 1),
            -ω (Pi.single 1 1) / ω (Pi.single 2 1), 0], ?_, ?_⟩
          · show f₁ _ = a
            rw [ha']; funext i; fin_cases i <;> simp [f₁]
          · apply ContinuousLinearMap.ext
            intro d
            show ω (fderiv ℂ f₁ _ d) = 0
            rw [D1, dec3]
            simp
            field_simp
            ring
    · refine (irrW.2 (MvPolynomial.X 5) P fun x hx => ?_).resolve_left fun h' => ?_
      · by_cases h5 : x 5 = 0
        · simp [h5]
        · rw [map_mul, h x ⟨hx.1, hx.2.1, hx.2.2, h5⟩, mul_zero]
      · simpa using h' (Pi.single 5 1) (by simp [Wbar])
