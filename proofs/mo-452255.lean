import OMAStatements.S_mo_452255

open OMA.S_mo_452255
open CategoryTheory
open scoped TensorProduct MonoidalCategory

namespace OMA.P_mo_452255

lemma part1 (A : Decorated) : Nonempty (CommCStarAlgebra A.Algebra) := by
  letI : Fintype A.spectrum := Fintype.ofFinite A.spectrum
  exact ⟨inferInstance⟩

section DiagRep

variable (A : Decorated)

noncomputable def diagLM (a : A.Algebra) :
    letI := Fintype.ofFinite A.spectrum
    EuclideanSpace ℂ A.spectrum →ₗ[ℂ] EuclideanSpace ℂ A.spectrum :=
  letI := Fintype.ofFinite A.spectrum
  { toFun := fun z => WithLp.toLp 2 (fun x => a x * z.ofLp x)
    map_add' := fun u v => by
      ext x
      simp [mul_add]
    map_smul' := fun c u => by
      ext x
      simp [mul_left_comm] }

noncomputable def diagCLM (a : A.Algebra) :
    letI := Fintype.ofFinite A.spectrum
    EuclideanSpace ℂ A.spectrum →L[ℂ] EuclideanSpace ℂ A.spectrum :=
  letI := Fintype.ofFinite A.spectrum
  (diagLM A a).toContinuousLinearMap

lemma diagCLM_apply (a : A.Algebra) :
    letI := Fintype.ofFinite A.spectrum
    ∀ (z : EuclideanSpace ℂ A.spectrum) (x : A.spectrum),
      (diagCLM A a z).ofLp x = a x * z.ofLp x := by
  letI := Fintype.ofFinite A.spectrum
  intro z x
  rfl

noncomputable def diagRep :
    letI := Fintype.ofFinite A.spectrum
    A.Algebra →⋆ₐ[ℂ] (EuclideanSpace ℂ A.spectrum →L[ℂ] EuclideanSpace ℂ A.spectrum) :=
  letI := Fintype.ofFinite A.spectrum
  { toFun := diagCLM A
    map_one' := by
      ext z x
      change (1 : A.Algebra) x * z.ofLp x = z.ofLp x
      simp
    map_mul' := fun a b => by
      ext z x
      change (a * b) x * z.ofLp x = a x * (b x * z.ofLp x)
      simp [mul_assoc]
    map_zero' := by
      ext z x
      change (0 : A.Algebra) x * z.ofLp x = 0
      simp
    map_add' := fun a b => by
      ext z x
      change (a + b) x * z.ofLp x = a x * z.ofLp x + b x * z.ofLp x
      simp [add_mul]
    commutes' := fun c => by
      ext z x
      change c * z.ofLp x = c * z.ofLp x
      rfl
    map_star' := fun a => by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
      intro u v
      simp only [PiLp.inner_apply, RCLike.inner_apply, diagCLM_apply, Pi.star_apply,
        Complex.star_def]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [map_mul, mul_assoc, mul_left_comm, mul_comm] }

lemma diagRep_norm (a : A.Algebra) :
    letI := Fintype.ofFinite A.spectrum
    ‖diagRep A a‖ = ‖a‖ := by
  letI := Fintype.ofFinite A.spectrum
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun z => ?_
    have hsq : ‖diagRep A a z‖ ^ 2 ≤ (‖a‖ * ‖z‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      change ‖a x * z.ofLp x‖ ^ 2 ≤ ‖a‖ ^ 2 * ‖z.ofLp x‖ ^ 2
      rw [norm_mul, mul_pow]
      have hx : ‖a x‖ ≤ ‖a‖ := norm_le_pi_norm a x
      have hxsq : ‖a x‖ ^ 2 ≤ ‖a‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg (a x), norm_nonneg a]) hx
      exact mul_le_mul_of_nonneg_right hxsq (sq_nonneg _)
    nlinarith [norm_nonneg (diagRep A a z), mul_nonneg (norm_nonneg a) (norm_nonneg z)]
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro x
    classical
    let e : EuclideanSpace ℂ A.spectrum := EuclideanSpace.single x (1 : ℂ)
    have he : ‖e‖ = 1 := by simp [e]
    have hde : diagRep A a e = EuclideanSpace.single x (a x) := by
      ext y
      change a y * (EuclideanSpace.single x (1 : ℂ)).ofLp y =
        (EuclideanSpace.single x (a x)).ofLp y
      by_cases hy : y = x
      · subst hy
        simp [EuclideanSpace.single_apply]
      · simp [EuclideanSpace.single_apply, hy]
    calc
      ‖a x‖ = ‖EuclideanSpace.single x (a x)‖ := by simp
      _ = ‖diagRep A a e‖ := by rw [hde]
      _ ≤ ‖diagRep A a‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖diagRep A a‖ := by rw [he, mul_one]

lemma part2 (A : Decorated) :
    letI := Fintype.ofFinite A.spectrum
    ∃ ρ : A.Algebra →⋆ₐ[ℂ]
        (EuclideanSpace ℂ A.spectrum →L[ℂ] EuclideanSpace ℂ A.spectrum),
      Function.Injective ρ ∧ Isometry ρ ∧
        ∀ (a : A.Algebra) (z : EuclideanSpace ℂ A.spectrum) (x : A.spectrum),
          (ρ a z).ofLp x = a x * z.ofLp x := by
  letI := Fintype.ofFinite A.spectrum
  refine ⟨diagRep A, ?_, ?_, diagCLM_apply A⟩
  · have hisom : Isometry (diagRep A) := by
      rw [isometry_iff_dist_eq]
      intro a b
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, diagRep_norm A]
    exact hisom.injective
  · rw [isometry_iff_dist_eq]
    intro a b
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, diagRep_norm A]

end DiagRep

def invEquiv (A : Decorated) : A.Algebra ≃⋆ₐ[ℂ] A.Algebra where
  toFun := A.involution
  invFun := A.involution
  left_inv a := by
    ext x
    simp [Decorated.involution, A.spectrum.flip_flip]
  right_inv a := by
    ext x
    simp [Decorated.involution, A.spectrum.flip_flip]
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

lemma part3 (A : Decorated) :
    ∃ σ : A.Algebra ≃⋆ₐ[ℂ] A.Algebra,
      (∀ a, σ a = A.involution a) ∧
      (∀ a, σ (σ a) = a) ∧
      star A.projection = A.projection ∧
      A.projection * A.projection = A.projection ∧
      σ A.projection = A.projection := by
  refine ⟨invEquiv A, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro a
    ext x
    change a (A.spectrum.flip (A.spectrum.flip x)) = a x
    rw [A.spectrum.flip_flip]
  · ext x
    dsimp [Decorated.projection]
    split_ifs <;> simp
  · ext x
    dsimp [Decorated.projection]
    split_ifs <;> simp
  · ext x
    change (if A.spectrum.grade (A.spectrum.flip x) then (1 : ℂ) else 0) =
      if A.spectrum.grade x then 1 else 0
    rw [A.spectrum.grade_flip]

lemma crossed_hom_ext {X Y : Crossed} {p q : X ⟶ Y} (h : ∀ x, p.toFun x = q.toFun x) : p = q := by
  change Crossed.Hom X Y at p q
  cases p
  cases q
  congr
  funext x
  exact h x

lemma decorated_hom_ext {A B : Decorated} {f g : A ⟶ B}
    (h : ∀ a x, f.alg a x = g.alg a x) : f = g := by
  change Decorated.Hom A B at f g
  cases f
  cases g
  congr
  ext a x
  exact h a x

lemma part4 (A B : Decorated) (f : A ⟶ B) :
    ∃! q : B.spectrum ⟶ A.spectrum,
      ∀ (a : A.Algebra) (x : B.spectrum), f.alg a x = a (q.toFun x) := by
  letI : Fintype A.spectrum := Fintype.ofFinite A.spectrum
  classical
  let delta : A.spectrum → A.Algebra := fun y => Pi.single y (1 : ℂ)
  have hdelta_mul_self : ∀ y, delta y * delta y = delta y := fun y => by
    ext z
    by_cases h : z = y
    · subst h; simp [delta]
    · simp [delta, h]
  have hdelta_mul_ne : ∀ y z, y ≠ z → delta y * delta z = 0 := fun y z hyz => by
    ext w
    by_cases h1 : w = y
    · subst h1; simp [delta, hyz]
    · simp [delta, h1]
  have hdelta_sum : (∑ y : A.spectrum, delta y) = 1 := by
    ext z
    simp [delta, Finset.sum_apply, Pi.single_apply]
  have hdecomp : ∀ a : A.Algebra, a = ∑ y : A.spectrum, a y • delta y := fun a => by
    ext z
    simp [delta, Finset.sum_apply, Pi.single_apply]
  have hc_zero_or_one : ∀ (x : B.spectrum) (y : A.spectrum),
      f.alg (delta y) x = 0 ∨ f.alg (delta y) x = 1 := by
    intro x y
    have hmul : f.alg (delta y) x * f.alg (delta y) x = f.alg (delta y) x := by
      have := congrArg (fun g : B.Algebra => g x) (f.alg.map_mul (delta y) (delta y))
      rw [hdelta_mul_self] at this
      exact this.symm
    have hfac : f.alg (delta y) x * (f.alg (delta y) x - 1) = 0 := by
      linear_combination hmul
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hc_sum : ∀ x : B.spectrum, (∑ y : A.spectrum, f.alg (delta y) x) = 1 := by
    intro x
    have h1 := congrArg (fun g : B.Algebra => g x) (map_sum f.alg delta Finset.univ)
    rw [hdelta_sum, map_one] at h1
    simpa [Finset.sum_apply] using h1.symm
  have hex : ∀ x : B.spectrum, ∃ y : A.spectrum, f.alg (delta y) x = 1 := by
    intro x
    by_contra hnone
    push_neg at hnone
    have hall0 : ∀ y : A.spectrum, f.alg (delta y) x = 0 := fun y =>
      (hc_zero_or_one x y).resolve_right (hnone y)
    have hsum0 : (∑ y : A.spectrum, f.alg (delta y) x) = 0 := by
      simp [hall0]
    rw [hc_sum x] at hsum0
    exact one_ne_zero hsum0
  let qFun : B.spectrum → A.spectrum := fun x => Classical.choose (hex x)
  have hqFun_one : ∀ x : B.spectrum, f.alg (delta (qFun x)) x = 1 := fun x =>
    Classical.choose_spec (hex x)
  have hqFun_zero : ∀ (x : B.spectrum) (y : A.spectrum), y ≠ qFun x → f.alg (delta y) x = 0 := by
    intro x y hy
    have hmul := congrArg (fun g : B.Algebra => g x) (f.alg.map_mul (delta y) (delta (qFun x)))
    rw [hdelta_mul_ne y (qFun x) hy, map_zero] at hmul
    have hmul' : f.alg (delta y) x * f.alg (delta (qFun x)) x = 0 := by
      simpa using hmul.symm
    rw [hqFun_one x, mul_one] at hmul'
    exact hmul'
  have heval : ∀ (a : A.Algebra) (x : B.spectrum), f.alg a x = a (qFun x) := by
    intro a x
    conv_lhs => rw [hdecomp a]
    rw [map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (qFun x)]
    · rw [hqFun_one x, mul_one]
    · intro y _ hy
      rw [hqFun_zero x y hy, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hmap_flip : ∀ x : B.spectrum, qFun (B.spectrum.flip x) = A.spectrum.flip (qFun x) := by
    intro x
    have h1 := congrArg (fun g : B.Algebra => g x) (f.map_involution (delta (A.spectrum.flip (qFun x))))
    have h2 : f.alg (A.involution (delta (A.spectrum.flip (qFun x)))) x = 1 := by
      rw [heval]
      simp [Decorated.involution, delta]
    have h3 : B.involution (f.alg (delta (A.spectrum.flip (qFun x)))) x =
        delta (A.spectrum.flip (qFun x)) (qFun (B.spectrum.flip x)) := by
      rw [Decorated.involution, heval]
    rw [h2, h3] at h1
    by_contra hne
    have h0 : delta (A.spectrum.flip (qFun x)) (qFun (B.spectrum.flip x)) = 0 := by
      simp [delta, Pi.single_apply, hne]
    rw [h0] at h1
    exact one_ne_zero h1
  have hmap_grade : ∀ x : B.spectrum, A.spectrum.grade (qFun x) = B.spectrum.grade x := by
    intro x
    have h1 := congrArg (fun g : B.Algebra => g x) f.map_projection
    rw [heval] at h1
    dsimp [Decorated.projection] at h1
    cases hg1 : A.spectrum.grade (qFun x) <;> cases hg2 : B.spectrum.grade x
    · rfl
    · rw [hg1, hg2] at h1; simp at h1
    · rw [hg1, hg2] at h1; simp at h1
    · rfl
  refine ⟨⟨qFun, hmap_flip, hmap_grade⟩, heval, ?_⟩
  intro q' hq'
  apply crossed_hom_ext
  intro x
  have h1 : delta (qFun x) (q'.toFun x) = 1 := by
    rw [← hq' (delta (qFun x)) x, heval]
    simp [delta]
  by_contra hne
  have h0 : delta (qFun x) (q'.toFun x) = 0 := by
    simp [delta, Pi.single_apply, hne]
  rw [h0] at h1
  exact zero_ne_one h1

def pullback {A B : Decorated} (q : B.spectrum ⟶ A.spectrum) : A ⟶ B where
  alg :=
    { toFun := fun a x => a (q.toFun x)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl
      map_star' := fun _ => rfl }
  map_involution a := by
    ext x
    exact congrArg a (q.map_flip x).symm
  map_projection := by
    ext x
    change (if A.spectrum.grade (q.toFun x) then (1 : ℂ) else 0) =
      if B.spectrum.grade x then 1 else 0
    rw [q.map_grade]

noncomputable def spec {A B : Decorated} (f : A ⟶ B) : B.spectrum ⟶ A.spectrum :=
  Classical.choose (part4 A B f)

lemma spec_eval {A B : Decorated} (f : A ⟶ B) (a : A.Algebra) (x : B.spectrum) :
    f.alg a x = a ((spec f).toFun x) :=
  (Classical.choose_spec (part4 A B f)).1 a x

lemma spec_unique {A B : Decorated} (f : A ⟶ B) (q : B.spectrum ⟶ A.spectrum)
    (hq : ∀ a x, f.alg a x = a (q.toFun x)) : q = spec f :=
  (Classical.choose_spec (part4 A B f)).2 q hq

lemma pullback_spec {A B : Decorated} (f : A ⟶ B) : pullback (spec f) = f := by
  apply decorated_hom_ext
  intro a x
  exact (spec_eval f a x).symm

lemma spec_pullback {A B : Decorated} (q : B.spectrum ⟶ A.spectrum) : spec (pullback q) = q :=
  (spec_unique (pullback q) q fun _ _ => rfl).symm

lemma spec_id (A : Decorated) : spec (𝟙 A) = 𝟙 A.spectrum :=
  (spec_unique (𝟙 A) (𝟙 A.spectrum) fun _ _ => rfl).symm

lemma spec_comp {A B C : Decorated} (f : A ⟶ B) (g : B ⟶ C) :
    spec (f ≫ g) = spec g ≫ spec f := by
  symm
  apply spec_unique
  intro a x
  change g.alg (f.alg a) x = a ((spec f).toFun ((spec g).toFun x))
  rw [spec_eval g, spec_eval f]

lemma hom_ext_spec {A B : Decorated} {f g : A ⟶ B}
    (h : ∀ x, (spec f).toFun x = (spec g).toFun x) : f = g := by
  rw [← pullback_spec f, ← pullback_spec g]
  congr 1
  exact crossed_hom_ext h

def unitCrossed : Crossed where
  carrier := PUnit
  finite := inferInstance
  flip := Equiv.refl PUnit
  flip_flip _ := rfl
  grade _ := false
  grade_flip _ := rfl

def crossedWhiskerLeft (X : Crossed) {Y₁ Y₂ : Crossed} (q : Y₁ ⟶ Y₂) :
    Crossed.tensorObj X Y₁ ⟶ Crossed.tensorObj X Y₂ where
  toFun p := (p.1, q.toFun p.2)
  map_flip p := Prod.ext rfl (q.map_flip p.2)
  map_grade p := by
    change (X.grade p.1).xor (Y₂.grade (q.toFun p.2)) = (X.grade p.1).xor (Y₁.grade p.2)
    rw [q.map_grade]

def crossedWhiskerRight {X₁ X₂ : Crossed} (q : X₁ ⟶ X₂) (Y : Crossed) :
    Crossed.tensorObj X₁ Y ⟶ Crossed.tensorObj X₂ Y where
  toFun p := (q.toFun p.1, p.2)
  map_flip p := Prod.ext (q.map_flip p.1) rfl
  map_grade p := by
    change (X₂.grade (q.toFun p.1)).xor (Y.grade p.2) = (X₁.grade p.1).xor (Y.grade p.2)
    rw [q.map_grade]

def crossedAssocHom (X Y Z : Crossed) :
    Crossed.tensorObj (Crossed.tensorObj X Y) Z ⟶
      Crossed.tensorObj X (Crossed.tensorObj Y Z) where
  toFun p := (p.1.1, (p.1.2, p.2))
  map_flip _ := rfl
  map_grade p := by
    change (X.grade p.1.1).xor ((Y.grade p.1.2).xor (Z.grade p.2)) =
      ((X.grade p.1.1).xor (Y.grade p.1.2)).xor (Z.grade p.2)
    cases X.grade p.1.1 <;> cases Y.grade p.1.2 <;> cases Z.grade p.2 <;> rfl

def crossedAssocInv (X Y Z : Crossed) :
    Crossed.tensorObj X (Crossed.tensorObj Y Z) ⟶
      Crossed.tensorObj (Crossed.tensorObj X Y) Z where
  toFun p := ((p.1, p.2.1), p.2.2)
  map_flip _ := rfl
  map_grade p := by
    change ((X.grade p.1).xor (Y.grade p.2.1)).xor (Z.grade p.2.2) =
      (X.grade p.1).xor ((Y.grade p.2.1).xor (Z.grade p.2.2))
    cases X.grade p.1 <;> cases Y.grade p.2.1 <;> cases Z.grade p.2.2 <;> rfl

def crossedLeftUnitorHom (X : Crossed) : Crossed.tensorObj unitCrossed X ⟶ X where
  toFun p := p.2
  map_flip _ := rfl
  map_grade p := by
    change X.grade p.2 = Bool.xor false (X.grade p.2)
    cases X.grade p.2 <;> rfl

def crossedLeftUnitorInv (X : Crossed) : X ⟶ Crossed.tensorObj unitCrossed X where
  toFun x := (PUnit.unit, x)
  map_flip _ := rfl
  map_grade x := by
    change Bool.xor false (X.grade x) = X.grade x
    cases X.grade x <;> rfl

def crossedRightUnitorHom (X : Crossed) : Crossed.tensorObj X unitCrossed ⟶ X where
  toFun p := p.1
  map_flip _ := rfl
  map_grade p := by
    change X.grade p.1 = Bool.xor (X.grade p.1) false
    cases X.grade p.1 <;> rfl

def crossedRightUnitorInv (X : Crossed) : X ⟶ Crossed.tensorObj X unitCrossed where
  toFun x := (x, PUnit.unit)
  map_flip _ := rfl
  map_grade x := by
    change Bool.xor (X.grade x) false = X.grade x
    cases X.grade x <;> rfl

def crossedBraidHom (X Y : Crossed) :
    Crossed.tensorObj X Y ⟶ Crossed.tensorObj Y X where
  toFun p := (if X.grade p.1 then Y.flip p.2 else p.2, p.1)
  map_flip p := by
    apply Prod.ext
    · change (if X.grade (X.flip p.1) then Y.flip (Y.flip p.2) else Y.flip p.2) =
        Y.flip (if X.grade p.1 then Y.flip p.2 else p.2)
      rw [X.grade_flip]
      cases X.grade p.1 <;> rfl
    · rfl
  map_grade p := by
    change (Y.grade (if X.grade p.1 then Y.flip p.2 else p.2)).xor (X.grade p.1) =
      (X.grade p.1).xor (Y.grade p.2)
    cases h : X.grade p.1
    · simp
    · simp [Y.grade_flip]

def crossedBraidInv (X Y : Crossed) :
    Crossed.tensorObj Y X ⟶ Crossed.tensorObj X Y where
  toFun p := (p.2, if X.grade p.2 then Y.flip p.1 else p.1)
  map_flip p := by
    apply Prod.ext
    · rfl
    · change (if X.grade (X.flip p.2) then Y.flip (Y.flip p.1) else Y.flip p.1) =
        Y.flip (if X.grade p.2 then Y.flip p.1 else p.1)
      rw [X.grade_flip]
      cases X.grade p.2 <;> rfl
  map_grade p := by
    change (X.grade p.2).xor (Y.grade (if X.grade p.2 then Y.flip p.1 else p.1)) =
      (Y.grade p.1).xor (X.grade p.2)
    cases h : X.grade p.2
    · simp
    · simp [Y.grade_flip]

def crossedTensorHom {X₁ Y₁ X₂ Y₂ : Crossed} (p : X₁ ⟶ Y₁) (q : X₂ ⟶ Y₂) :
    Crossed.tensorObj X₁ X₂ ⟶ Crossed.tensorObj Y₁ Y₂ where
  toFun z := (p.toFun z.1, q.toFun z.2)
  map_flip z := Prod.ext (p.map_flip z.1) (q.map_flip z.2)
  map_grade z := by
    change (Y₁.grade (p.toFun z.1)).xor (Y₂.grade (q.toFun z.2)) =
      (X₁.grade z.1).xor (X₂.grade z.2)
    rw [p.map_grade, q.map_grade]

noncomputable def decoratedMonoidal : MonoidalCategory Decorated where
  tensorObj := Decorated.tensor
  whiskerLeft A _ _ f := pullback (crossedWhiskerLeft A.spectrum (spec f))
  whiskerRight f B := pullback (crossedWhiskerRight (spec f) B.spectrum)
  tensorHom f g := pullback (crossedTensorHom (spec f) (spec g))
  tensorUnit := ⟨unitCrossed⟩
  associator A B C :=
    { hom := pullback (crossedAssocInv A.spectrum B.spectrum C.spectrum)
      inv := pullback (crossedAssocHom A.spectrum B.spectrum C.spectrum)
      hom_inv_id := by
        apply decorated_hom_ext
        intro g p
        rfl
      inv_hom_id := by
        apply decorated_hom_ext
        intro g p
        rfl }
  leftUnitor A :=
    { hom := pullback (crossedLeftUnitorInv A.spectrum)
      inv := pullback (crossedLeftUnitorHom A.spectrum)
      hom_inv_id := by
        apply decorated_hom_ext
        intro g p
        rcases p with ⟨⟨⟩, x⟩
        rfl
      inv_hom_id := by
        apply decorated_hom_ext
        intro g x
        rfl }
  rightUnitor A :=
    { hom := pullback (crossedRightUnitorInv A.spectrum)
      inv := pullback (crossedRightUnitorHom A.spectrum)
      hom_inv_id := by
        apply decorated_hom_ext
        intro g p
        rcases p with ⟨x, ⟨⟩⟩
        rfl
      inv_hom_id := by
        apply decorated_hom_ext
        intro g x
        rfl }
  tensorHom_def f g := by
    apply decorated_hom_ext
    intro a p
    rfl
  id_tensorHom_id A B := by
    apply decorated_hom_ext
    intro g p
    change g ((spec (𝟙 A)).toFun p.1, (spec (𝟙 B)).toFun p.2) = g p
    rw [spec_id, spec_id]
    rfl
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    apply decorated_hom_ext
    intro g p
    change g ((spec f₁).toFun ((spec g₁).toFun p.1), (spec f₂).toFun ((spec g₂).toFun p.2)) =
      g ((spec (f₁ ≫ g₁)).toFun p.1, (spec (f₂ ≫ g₂)).toFun p.2)
    rw [spec_comp, spec_comp]
    rfl
  whiskerLeft_id A B := by
    apply decorated_hom_ext
    intro g p
    change g (p.1, (spec (𝟙 B)).toFun p.2) = g p
    rw [spec_id]
    rfl
  id_whiskerRight A B := by
    apply decorated_hom_ext
    intro g p
    change g ((spec (𝟙 A)).toFun p.1, p.2) = g p
    rw [spec_id]
    rfl
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ := by
    apply decorated_hom_ext
    intro g p
    have h12 : (spec (pullback (A := X₁.tensor X₂) (B := Y₁.tensor Y₂)
        (crossedTensorHom (spec f₁) (spec f₂)))).toFun =
        (crossedTensorHom (spec f₁) (spec f₂)).toFun :=
      congrArg Crossed.Hom.toFun (spec_pullback _)
    have h23 : (spec (pullback (A := X₂.tensor X₃) (B := Y₂.tensor Y₃)
        (crossedTensorHom (spec f₂) (spec f₃)))).toFun =
        (crossedTensorHom (spec f₂) (spec f₃)).toFun :=
      congrArg Crossed.Hom.toFun (spec_pullback _)
    change g ((spec (pullback (A := X₁.tensor X₂) (B := Y₁.tensor Y₂)
          (crossedTensorHom (spec f₁) (spec f₂)))).toFun (p.1, p.2.1), (spec f₃).toFun p.2.2) =
      g (((spec f₁).toFun p.1,
          ((spec (pullback (A := X₂.tensor X₃) (B := Y₂.tensor Y₃)
            (crossedTensorHom (spec f₂) (spec f₃)))).toFun p.2).1),
        ((spec (pullback (A := X₂.tensor X₃) (B := Y₂.tensor Y₃)
          (crossedTensorHom (spec f₂) (spec f₃)))).toFun p.2).2)
    rw [h12, h23]
    rfl
  leftUnitor_naturality f := by
    apply decorated_hom_ext
    intro g x
    change g (PUnit.unit, (spec f).toFun x) = f.alg (fun y => g (PUnit.unit, y)) x
    rw [spec_eval]
  rightUnitor_naturality f := by
    apply decorated_hom_ext
    intro g x
    change g ((spec f).toFun x, PUnit.unit) = f.alg (fun y => g (y, PUnit.unit)) x
    rw [spec_eval]
  pentagon W X Y Z := by
    apply decorated_hom_ext
    intro g p
    have h1 : (spec (pullback (A := (W.tensor X).tensor Y) (B := W.tensor (X.tensor Y))
        (crossedAssocInv W.spectrum X.spectrum Y.spectrum))).toFun =
        (crossedAssocInv W.spectrum X.spectrum Y.spectrum).toFun :=
      congrArg Crossed.Hom.toFun (spec_pullback _)
    have h2 : (spec (pullback (A := (X.tensor Y).tensor Z) (B := X.tensor (Y.tensor Z))
        (crossedAssocInv X.spectrum Y.spectrum Z.spectrum))).toFun =
        (crossedAssocInv X.spectrum Y.spectrum Z.spectrum).toFun :=
      congrArg Crossed.Hom.toFun (spec_pullback _)
    change g (let q := (spec (pullback (A := (X.tensor Y).tensor Z) (B := X.tensor (Y.tensor Z))
          (crossedAssocInv X.spectrum Y.spectrum Z.spectrum))).toFun p.2
        ((spec (pullback (A := (W.tensor X).tensor Y) (B := W.tensor (X.tensor Y))
          (crossedAssocInv W.spectrum X.spectrum Y.spectrum))).toFun (p.1, q.1), q.2)) =
      g (((p.1, p.2.1), p.2.2.1), p.2.2.2)
    rw [h1, h2]
    rfl
  triangle X Y := by
    apply decorated_hom_ext
    intro g p
    have h1 : (spec (pullback (A := Decorated.tensor ⟨unitCrossed⟩ Y) (B := Y)
        (crossedLeftUnitorInv Y.spectrum))).toFun =
        (crossedLeftUnitorInv Y.spectrum).toFun :=
      congrArg Crossed.Hom.toFun (spec_pullback _)
    have h2 : (spec (pullback (A := Decorated.tensor X ⟨unitCrossed⟩) (B := X)
        (crossedRightUnitorInv X.spectrum))).toFun =
        (crossedRightUnitorInv X.spectrum).toFun :=
      congrArg Crossed.Hom.toFun (spec_pullback _)
    change g ((p.1, ((spec (pullback (A := Decorated.tensor ⟨unitCrossed⟩ Y) (B := Y)
        (crossedLeftUnitorInv Y.spectrum))).toFun p.2).1),
      ((spec (pullback (A := Decorated.tensor ⟨unitCrossed⟩ Y) (B := Y)
        (crossedLeftUnitorInv Y.spectrum))).toFun p.2).2) =
      g ((spec (pullback (A := Decorated.tensor X ⟨unitCrossed⟩) (B := X)
        (crossedRightUnitorInv X.spectrum))).toFun p.1, p.2)
    rw [h1, h2]
    rfl

noncomputable def decoratedBraided : @BraidedCategory Decorated _ decoratedMonoidal := by
  letI : MonoidalCategory Decorated := decoratedMonoidal
  refine
    { braiding := fun A B =>
        { hom := pullback (crossedBraidHom B.spectrum A.spectrum)
          inv := pullback (crossedBraidInv B.spectrum A.spectrum)
          hom_inv_id := by
            apply decorated_hom_ext
            intro g p
            rcases p with ⟨a, b⟩
            change g (if B.spectrum.grade b then
              A.spectrum.flip (if B.spectrum.grade b then A.spectrum.flip a else a)
              else (if B.spectrum.grade b then A.spectrum.flip a else a), b) = g (a, b)
            cases B.spectrum.grade b
            · rfl
            · simp [A.spectrum.flip_flip]
          inv_hom_id := by
            apply decorated_hom_ext
            intro g p
            rcases p with ⟨b, a⟩
            change g (b, if B.spectrum.grade b then
              A.spectrum.flip (if B.spectrum.grade b then A.spectrum.flip a else a)
              else (if B.spectrum.grade b then A.spectrum.flip a else a)) = g (b, a)
            cases B.spectrum.grade b
            · rfl
            · simp [A.spectrum.flip_flip] }
      braiding_naturality_right := fun A B C f => by
        apply decorated_hom_ext
        intro g p
        rcases p with ⟨c, a⟩
        change g (if C.spectrum.grade c then A.spectrum.flip a else a, (spec f).toFun c) =
          g (if B.spectrum.grade ((spec f).toFun c) then A.spectrum.flip a else a, (spec f).toFun c)
        rw [(spec f).map_grade c]
      braiding_naturality_left := fun {A B} f C => by
        apply decorated_hom_ext
        intro g p
        rcases p with ⟨c, b⟩
        change g ((spec f).toFun (if C.spectrum.grade c then B.spectrum.flip b else b), c) =
          g (if C.spectrum.grade c then A.spectrum.flip ((spec f).toFun b) else (spec f).toFun b, c)
        cases C.spectrum.grade c
        · rfl
        · simp [(spec f).map_flip b]
      hexagon_forward := fun A B C => by
        apply decorated_hom_ext
        intro g p
        rcases p with ⟨b, c, a⟩
        have h1 : (spec (pullback (A := A ⊗ B) (B := B ⊗ A) (crossedBraidHom B.spectrum A.spectrum))).toFun =
            (crossedBraidHom B.spectrum A.spectrum).toFun :=
          congrArg Crossed.Hom.toFun (spec_pullback _)
        have h2 : (spec (pullback (A := A ⊗ C) (B := C ⊗ A) (crossedBraidHom C.spectrum A.spectrum))).toFun =
            (crossedBraidHom C.spectrum A.spectrum).toFun :=
          congrArg Crossed.Hom.toFun (spec_pullback _)
        change g ((if (B.spectrum.grade b).xor (C.spectrum.grade c) then A.spectrum.flip a else a, b), c) =
          g (let ca := (spec (pullback (A := A ⊗ C) (B := C ⊗ A) (crossedBraidHom C.spectrum A.spectrum))).toFun (c, a)
             ((spec (pullback (A := A ⊗ B) (B := B ⊗ A) (crossedBraidHom B.spectrum A.spectrum))).toFun (b, ca.1), ca.2))
        rw [h1, h2]
        dsimp only [crossedBraidHom]
        cases B.spectrum.grade b <;> cases C.spectrum.grade c <;> simp [A.spectrum.flip_flip]
      hexagon_reverse := fun A B C => by
        apply decorated_hom_ext
        intro g p
        rcases p with ⟨⟨c, a⟩, b⟩
        have h1 : (spec (pullback (A := A ⊗ C) (B := C ⊗ A) (crossedBraidHom C.spectrum A.spectrum))).toFun =
            (crossedBraidHom C.spectrum A.spectrum).toFun :=
          congrArg Crossed.Hom.toFun (spec_pullback _)
        have h2 : (spec (pullback (A := B ⊗ C) (B := C ⊗ B) (crossedBraidHom C.spectrum B.spectrum))).toFun =
            (crossedBraidHom C.spectrum B.spectrum).toFun :=
          congrArg Crossed.Hom.toFun (spec_pullback _)
        change g (let ab := if C.spectrum.grade c then (A.spectrum.flip a, B.spectrum.flip b) else (a, b)
            (ab.1, (ab.2, c))) =
          g (let ca := (spec (pullback (A := A ⊗ C) (B := C ⊗ A) (crossedBraidHom C.spectrum A.spectrum))).toFun (c, a)
             (ca.1, (spec (pullback (A := B ⊗ C) (B := C ⊗ B) (crossedBraidHom C.spectrum B.spectrum))).toFun (ca.2, b)))
        rw [h1, h2]
        dsimp only [crossedBraidHom]
        cases C.spectrum.grade c <;> rfl }

noncomputable def tensorEquiv (A B : Decorated) :
    (A.Algebra ⊗[ℂ] B.Algebra) ≃⋆ₐ[ℂ] (A.tensor B).Algebra := by
  letI : Fintype A.spectrum := Fintype.ofFinite A.spectrum
  letI : Fintype B.spectrum := Fintype.ofFinite B.spectrum
  classical
  let bil : A.Algebra →ₗ[ℂ] B.Algebra →ₗ[ℂ] (A.tensor B).Algebra :=
    LinearMap.mk₂ ℂ (fun a b p => a p.1 * b p.2)
      (fun a₁ a₂ b => by ext p; simp [add_mul])
      (fun c a b => by ext p; simp [mul_assoc])
      (fun a b₁ b₂ => by ext p; simp [mul_add])
      (fun c a b => by ext p; simp [mul_left_comm])
  let toLM : (A.Algebra ⊗[ℂ] B.Algebra) →ₗ[ℂ] (A.tensor B).Algebra :=
    TensorProduct.lift bil
  have htoLM : ∀ (a : A.Algebra) (b : B.Algebra) (p : (A.tensor B).spectrum),
      toLM (a ⊗ₜ[ℂ] b) p = a p.1 * b p.2 := fun a b p => rfl
  let invFun : (A.tensor B).Algebra → (A.Algebra ⊗[ℂ] B.Algebra) :=
    fun f => ∑ p : A.spectrum × B.spectrum,
      f p • (Pi.single p.1 (1 : ℂ) ⊗ₜ[ℂ] Pi.single p.2 (1 : ℂ))
  have hinv_add : ∀ f g : (A.tensor B).Algebra, invFun (f + g) = invFun f + invFun g := fun f g => by
    dsimp only [invFun]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← add_smul]
    rfl
  have hleft : Function.LeftInverse invFun toLM := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero =>
      rw [map_zero]
      dsimp only [invFun]
      refine Finset.sum_eq_zero fun p _ => ?_
      erw [Pi.zero_apply]
      exact zero_smul _ _
    | tmul a b =>
      have ha : (∑ x : A.spectrum, a x • Pi.single x (1 : ℂ)) = a := by
        ext z; simp [Finset.sum_apply, Pi.single_apply]
      have hb : (∑ y : B.spectrum, b y • Pi.single y (1 : ℂ)) = b := by
        ext z; simp [Finset.sum_apply, Pi.single_apply]
      calc
        invFun (toLM (a ⊗ₜ[ℂ] b))
            = ∑ x : A.spectrum, ∑ y : B.spectrum,
                (a x * b y) • (Pi.single x (1 : ℂ) ⊗ₜ[ℂ] Pi.single y (1 : ℂ)) := by
              dsimp only [invFun]
              rw [Fintype.sum_prod_type]
              rfl
        _ = ∑ x : A.spectrum,
              (a x • Pi.single x (1 : ℂ)) ⊗ₜ[ℂ] (∑ y : B.spectrum, b y • Pi.single y (1 : ℂ)) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [TensorProduct.tmul_sum]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [mul_smul, ← TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
        _ = (∑ x : A.spectrum, a x • Pi.single x (1 : ℂ)) ⊗ₜ[ℂ]
              (∑ y : B.spectrum, b y • Pi.single y (1 : ℂ)) := by
              rw [TensorProduct.sum_tmul]
        _ = a ⊗ₜ[ℂ] b := by rw [ha, hb]
    | add t₁ t₂ h₁ h₂ =>
      rw [map_add, hinv_add, h₁, h₂]
  have hright : Function.RightInverse invFun toLM := by
    intro f
    ext p
    rcases p with ⟨x, y⟩
    have hsum : toLM (invFun f) (x, y) =
        ∑ q : A.spectrum × B.spectrum,
          f q * ((Pi.single q.1 (1 : ℂ) : A.Algebra) x * (Pi.single q.2 (1 : ℂ) : B.Algebra) y) := by
      dsimp only [invFun]
      rw [map_sum]
      erw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_smul]
      exact congrArg (fun z => f q * z) (htoLM (Pi.single q.1 (1 : ℂ)) (Pi.single q.2 (1 : ℂ)) (x, y))
    rw [hsum, Finset.sum_eq_single (x, y)]
    · simp [Pi.single_apply]
    · intro q _ hq
      have hne : x ≠ q.1 ∨ y ≠ q.2 := by
        by_contra hall
        push_neg at hall
        exact hq (Prod.ext hall.1.symm hall.2.symm)
      rcases hne with hx | hy
      · simp [Pi.single_apply, hx]
      · simp [Pi.single_apply, hy]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hmul : ∀ t₁ t₂ : A.Algebra ⊗[ℂ] B.Algebra, toLM (t₁ * t₂) = toLM t₁ * toLM t₂ := by
    intro t₁ t₂
    induction t₁ using TensorProduct.induction_on with
    | zero => simp
    | tmul a₁ b₁ =>
      induction t₂ using TensorProduct.induction_on with
      | zero => simp
      | tmul a₂ b₂ =>
        ext p
        rcases p with ⟨x, y⟩
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        change (a₁ x * a₂ x) * (b₁ y * b₂ y) = (a₁ x * b₁ y) * (a₂ x * b₂ y)
        ring
      | add u₁ u₂ hu₁ hu₂ =>
        simp [mul_add, map_add, hu₁, hu₂]
    | add u₁ u₂ hu₁ hu₂ =>
      simp [add_mul, map_add, hu₁, hu₂]
  have hstar : ∀ t : A.Algebra ⊗[ℂ] B.Algebra, toLM (star t) = star (toLM t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      ext p
      change (star a) p.1 * (star b) p.2 = star (a p.1 * b p.2)
      simp [mul_comm]
    | add u₁ u₂ hu₁ hu₂ =>
      simp [map_add, star_add, hu₁, hu₂]
  exact
    { toFun := toLM
      invFun := invFun
      left_inv := hleft
      right_inv := hright
      map_mul' := hmul
      map_add' := toLM.map_add
      map_smul' := toLM.map_smul
      map_star' := hstar }

lemma tensorEquiv_apply (A B : Decorated) (a : A.Algebra) (b : B.Algebra)
    (x : A.spectrum) (y : B.spectrum) :
    tensorEquiv A B (a ⊗ₜ[ℂ] b) (x, y) = a x * b y := rfl

def flipCrossed : Crossed where
  carrier := Bool
  finite := inferInstance
  flip :=
    { toFun := Bool.not
      invFun := Bool.not
      left_inv := Bool.not_not
      right_inv := Bool.not_not }
  flip_flip := Bool.not_not
  grade _ := true
  grade_flip _ := rfl

lemma nonSymmetric :
    letI : MonoidalCategory Decorated := decoratedMonoidal
    letI : BraidedCategory Decorated := decoratedBraided
    ∃ A B : Decorated, Nontrivial A.spectrum ∧ Nontrivial B.spectrum ∧
      (β_ A B).hom ≫ (β_ B A).hom ≠ 𝟙 (A ⊗ B) := by
  letI : MonoidalCategory Decorated := decoratedMonoidal
  letI : BraidedCategory Decorated := decoratedBraided
  let A : Decorated := ⟨flipCrossed⟩
  refine ⟨A, A, ⟨⟨false, true, Bool.false_ne_true⟩⟩, ⟨⟨false, true, Bool.false_ne_true⟩⟩, ?_⟩
  intro h
  let a : (A ⊗ A).Algebra := fun p : Bool × Bool => cond p.1 (0 : ℂ) 1
  have h1 := congrArg (fun f : A ⊗ A ⟶ A ⊗ A => f.alg a (false, false)) h
  change (0 : ℂ) = 1 at h1
  exact zero_ne_one h1

end OMA.P_mo_452255

theorem OMA.solution : type_of% @OMA.S_mo_452255.main := by
  refine ⟨OMA.P_mo_452255.part1, OMA.P_mo_452255.part2, OMA.P_mo_452255.part3,
    OMA.P_mo_452255.part4, ?_⟩
  refine ⟨OMA.P_mo_452255.decoratedMonoidal, OMA.P_mo_452255.decoratedBraided, ?_, ?_, ?_⟩
  · intro A B
    rfl
  · intro A B
    exact ⟨OMA.P_mo_452255.tensorEquiv A B, OMA.P_mo_452255.tensorEquiv_apply A B⟩
  · exact OMA.P_mo_452255.nonSymmetric
