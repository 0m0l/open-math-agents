import OMAStatements.S_mo_315234

open OMA.S_mo_315234

namespace GradedProj

variable {S : Type} [CommRing S] {A : ℕ → S → Prop}

private lemma point_ext (P Q : ProjPt A)
    (h : ∀ d a, A d a → (P.1 a ↔ Q.1 a)) : P = Q := by
  apply Subtype.ext
  funext s
  apply propext
  rw [P.2.2.2.2.2.2.1 s, Q.2.2.2.2.2.2.1 s]
  apply exists_congr
  intro l
  exact and_congr_right fun _ => forall_congr' fun x =>
    forall_congr' fun _ => h x.1 x.2.1 x.2.2

private lemma scaling (u : Sˣ) (σ : S ≃+* S) (hσ : IsGradedAut A σ)
    (hs : ∀ d a, A d a → σ a = (u : S) ^ d * a) :
    (∀ P : ProjPt A, projMap A σ hσ P = P) ∧
    (∀ (d m : ℕ) (f a : S), A d f → A (m * d) a → f ^ m * σ a = (σ f) ^ m * a) := by
  constructor
  · intro P
    apply point_ext
    intro d a ha
    change P.1 (σ a) ↔ P.1 a
    rw [hs d a ha]
    have hmul := P.2.2.2.1
    refine ⟨fun h => ?_, hmul _ _⟩
    have hh := hmul (↑((u ^ d)⁻¹) : S) _ h
    simpa only [← Units.val_pow_eq_pow_val, Units.inv_mul_cancel_left] using hh
  · intro d m f a hf ha
    rw [hs d f hf, hs (m * d) a ha, mul_pow, ← pow_mul, mul_comm d m,
      mul_left_comm, mul_assoc]

open Polynomial

private lemma grading : IsNatGrading polyGrading := by
  refine ⟨fun d => ⟨0, by simp⟩, ?_, ?_, ⟨1, by simp⟩, ?_⟩
  · rintro d _ _ ⟨c, rfl⟩ ⟨b, rfl⟩
    exact ⟨c + b, by simp⟩
  · rintro d _ ⟨c, rfl⟩
    exact ⟨-c, by simp⟩
  · rintro d e _ _ ⟨c, rfl⟩ ⟨b, rfl⟩
    exact ⟨c * b, monomial_mul_monomial _ _ _ _⟩

private lemma hasPoint : Nonempty (ProjPt polyGrading) := by
  refine ⟨⟨fun p => p = 0, rfl, ?_, ?_, one_ne_zero, ?_, ?_,
    ⟨1, X, le_rfl, ⟨1, monomial_one_one_eq_X.symm⟩, X_ne_zero⟩⟩⟩
  · rintro _ _ rfl rfl
    simp
  · rintro r _ rfl
    simp
  · exact fun _ _ h => mul_eq_zero.mp h
  · intro s
    constructor
    · rintro rfl
      exact ⟨[], rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
    · rintro ⟨l, rfl, hmem⟩
      induction l with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [hmem hd (List.mem_cons_self ..), zero_add]
        exact ih (fun x hx => hmem x (List.mem_cons_of_mem _ hx))

private noncomputable def flipHom : Polynomial ℤ →+* Polynomial ℤ :=
  compRingHom (-X)

private lemma invol (p : Polynomial ℤ) : flipHom (flipHom p) = p := by
  have hx : flipHom X = -X := X_comp
  have hn : (-X : Polynomial ℤ).comp (-X) = X := by
    change flipHom (-X) = X
    rw [map_neg, hx, neg_neg]
  change (p.comp (-X)).comp (-X) = p
  rw [comp_assoc, hn, comp_X]

private noncomputable def signFlip : Polynomial ℤ ≃+* Polynomial ℤ :=
  RingEquiv.ofRingHom flipHom flipHom (RingHom.ext invol) (RingHom.ext invol)

private lemma flip_scale (d : ℕ) (p : Polynomial ℤ) (hp : polyGrading d p) :
    signFlip p = ((-1 : (Polynomial ℤ)ˣ) : Polynomial ℤ) ^ d * p := by
  rcases hp with ⟨c, rfl⟩
  change (monomial d c).comp (-X) = (-1 : Polynomial ℤ) ^ d * monomial d c
  rw [monomial_comp, neg_eq_neg_one_mul (X : Polynomial ℤ), mul_pow, mul_left_comm,
    C_mul_X_pow_eq_monomial]

private lemma flip_graded : IsGradedAut polyGrading signFlip := by
  intro d p
  have forward : ∀ q, polyGrading d q → polyGrading d (signFlip q) := by
    rintro _ ⟨c, rfl⟩
    refine ⟨(-1 : ℤ) ^ d * c, ?_⟩
    rw [flip_scale d _ ⟨c, rfl⟩, ← C_mul_monomial, map_pow, map_neg, map_one]
    rfl
  refine ⟨forward p, fun hp => ?_⟩
  have h := forward _ hp
  rwa [show signFlip (signFlip p) = p from invol p] at h

private lemma flip_ne : signFlip ≠ RingEquiv.refl (Polynomial ℤ) := by
  intro h
  have hx : signFlip X = -X := X_comp
  rw [h, RingEquiv.refl_apply] at hx
  have hc := congrArg (fun p : Polynomial ℤ => p.coeff 1) hx
  simp at hc

end GradedProj

open GradedProj

theorem OMA.solution : type_of% @OMA.S_mo_315234.main := by
  refine ⟨?_, ?_, ?_, fun _ _ _ u σ hσ => scaling u σ hσ,
    grading, hasPoint, signFlip, flip_graded, flip_ne, scaling (-1) signFlip flip_graded flip_scale⟩
  · intro S _ A φ ψ hφ hψ
    refine ⟨fun _ => rfl, fun _ => rfl, fun P => Subtype.ext ?_⟩
    funext s
    simp [projMap]
  · intro S _ A φ hφ d k f x y
    unfold FracEq
    apply exists_congr
    intro r
    rw [← φ.injective.eq_iff]
    simp only [map_mul, map_pow, map_sub, map_zero, mapFrac]
  · intro S _ A φ hφ k
    refine ⟨fun _ => rfl, ?_, ?_⟩
    · intro s
      apply Subtype.ext
      funext d f hd hf
      have hcongr : ∀ {g : S} (hg : A d g), g = f →
          s.1 d g hd hg = s.1 d f hd hf := by
        rintro g hg rfl
        rfl
      apply Subtype.ext
      dsimp only [pullbackSec, mapFrac, RingEquiv.symm_symm]
      rw [hcongr _ (φ.symm_apply_apply f), φ.symm_apply_apply]
    · intro ψ hψ hinj heq a ha
      exact congrArg Subtype.val (hinj ⟨φ a, (hφ k a).mp ha⟩ ⟨ψ a, (hψ k a).mp ha⟩
        (heq (canonSec A k ⟨a, ha⟩)))
