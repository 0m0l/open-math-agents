import OMAStatements.S_mo_385322
import Mathlib.Tactic

namespace OMA.Mo385322Helper

open OMA.S_mo_385322

universe u v

private theorem coord_ext {D B : Type u} [CommRing D] [CommRing B] {d : ℕ}
    {E : FreeAlgData D d} {ψ : D →+* B} {x y : BaseChange E ψ}
    (h : ∀ l, x.coord l = y.coord l) : x = y := by
  cases x
  cases y
  exact congrArg BaseChange.mk (funext h)

private abbrev Points {A B : Type u} {σ : Type v} [CommRing A] [CommRing B]
    (I : Ideal (MvPolynomial σ A)) (ψ : A →+* B) :=
  { f : (MvPolynomial σ A ⧸ I) →+* B //
      f.comp ((Ideal.Quotient.mk I).comp MvPolynomial.C) = ψ }

private noncomputable def gen {A : Type u} {σ : Type v} [CommRing A]
    (I : Ideal (MvPolynomial σ A)) (i : σ) : MvPolynomial σ A ⧸ I :=
  Ideal.Quotient.mk I (MvPolynomial.X i)

private theorem hom_ext {A B : Type u} {σ : Type v} [CommRing A] [CommRing B]
    {I : Ideal (MvPolynomial σ A)} {f g : (MvPolynomial σ A ⧸ I) →+* B}
    (hc : f.comp ((Ideal.Quotient.mk I).comp MvPolynomial.C) =
          g.comp ((Ideal.Quotient.mk I).comp MvPolynomial.C))
    (hx : ∀ i, f (gen I i) = g (gen I i)) : f = g := by
  apply Ideal.Quotient.ringHom_ext
  exact MvPolynomial.ringHom_ext (DFunLike.congr_fun hc) hx

private noncomputable def liftPoint {A B : Type u} {σ : Type v} [CommRing A] [CommRing B]
    (I : Ideal (MvPolynomial σ A)) (ψ : A →+* B) (x : σ → B)
    (hx : ∀ p ∈ I, MvPolynomial.eval₂Hom ψ x p = 0) : Points I ψ :=
  ⟨Ideal.Quotient.lift I (MvPolynomial.eval₂Hom ψ x) hx,
    RingHom.ext fun a => MvPolynomial.eval₂Hom_C ψ x a⟩

private theorem lift_gen {A B : Type u} {σ : Type v} [CommRing A] [CommRing B]
    (I : Ideal (MvPolynomial σ A)) (ψ : A →+* B) (x : σ → B)
    (hx : ∀ p ∈ I, MvPolynomial.eval₂Hom ψ x p = 0) (i : σ) :
    (liftPoint I ψ x hx).1 (gen I i) = x i :=
  MvPolynomial.eval₂Hom_X' ψ x i

private theorem eval_point {A B : Type u} {σ : Type v} [CommRing A] [CommRing B]
    {I : Ideal (MvPolynomial σ A)} {ψ : A →+* B} (f : Points I ψ)
    (p : MvPolynomial σ A) :
    MvPolynomial.eval₂Hom ψ (fun i => f.1 (gen I i)) p =
      f.1 (Ideal.Quotient.mk I p) := by
  have he : MvPolynomial.eval₂Hom ψ (fun i => f.1 (gen I i)) =
      f.1.comp (Ideal.Quotient.mk I) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [MvPolynomial.eval₂Hom_C]
      exact (DFunLike.congr_fun f.2 a).symm
    · exact MvPolynomial.eval₂Hom_X' _ _
  exact DFunLike.congr_fun he p

private theorem eval_coord {D B : Type u} [CommRing D] [CommRing B] {d m r : ℕ}
    (E : FreeAlgData D d) (P : AffinePres (BaseChange E (RingHom.id D)) m r)
    (ψ : D →+* B) (f : MvPolynomial (Fin m × Fin d) D →+* B)
    (hf : f.comp MvPolynomial.C = ψ) (j : Fin r) (l : Fin d) :
    f (weilRel E P j l) =
      (MvPolynomial.eval₂Hom (baseChangeMap E ψ)
        (fun i => ⟨fun k => f (MvPolynomial.X (i, k))⟩) (P.rels j)).coord l := by
  let F := baseChangeFunctorMap E MvPolynomial.C ψ f hf
  have hc : F.comp (baseChangeMap E MvPolynomial.C) = baseChangeMap E ψ :=
    RingHom.ext fun a => coord_ext fun k => DFunLike.congr_fun hf (a.coord k)
  change (F (MvPolynomial.eval₂ (baseChangeMap E MvPolynomial.C)
    (fun i => ⟨fun k => MvPolynomial.X (i, k)⟩) (P.rels j))).coord l = _
  rw [MvPolynomial.hom_eval₂, hc]
  rfl

variable {D : Type u} [CommRing D] {d m r : ℕ}
    (E : FreeAlgData D d) (P : AffinePres (BaseChange E (RingHom.id D)) m r)
    {B : Type u} [CommRing B] (ψ : D →+* B)

private noncomputable def forward (f : Points (weilIdeal E P) ψ) :
    Points (presIdeal P) (baseChangeMap E ψ) := by
  refine liftPoint (presIdeal P) (baseChangeMap E ψ)
    (fun i => ⟨fun k => f.1 (gen (weilIdeal E P) (i, k))⟩) ?_
  change presIdeal P ≤ RingHom.ker (MvPolynomial.eval₂Hom (baseChangeMap E ψ)
    (fun i => ⟨fun k => f.1 (gen (weilIdeal E P) (i, k))⟩))
  rw [presIdeal, Ideal.span_le]
  rintro _ ⟨j, rfl⟩
  apply coord_ext
  intro l
  change (MvPolynomial.eval₂Hom (baseChangeMap E ψ)
    (fun i => ⟨fun k => (f.1.comp (Ideal.Quotient.mk (weilIdeal E P)))
      (MvPolynomial.X (i, k))⟩) (P.rels j)).coord l = 0
  have hz : Ideal.Quotient.mk (weilIdeal E P) (weilRel E P j l) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, l, rfl⟩)
  rw [← eval_coord E P ψ (f.1.comp (Ideal.Quotient.mk _)) f.2 j l]
  change f.1 (Ideal.Quotient.mk _ (weilRel E P j l)) = 0
  rw [hz, map_zero]

private theorem forward_gen (f : Points (weilIdeal E P) ψ) (i : Fin m) (k : Fin d) :
    ((forward E P ψ f).1 (gen (presIdeal P) i)).coord k =
      f.1 (gen (weilIdeal E P) (i, k)) :=
  congrArg (fun z => z.coord k) (lift_gen (presIdeal P) (baseChangeMap E ψ)
    (fun j => ⟨fun l => f.1 (gen (weilIdeal E P) (j, l))⟩) _ i)

private noncomputable def backward (g : Points (presIdeal P) (baseChangeMap E ψ)) :
    Points (weilIdeal E P) ψ := by
  let x : Fin m × Fin d → B := fun ik => (g.1 (gen (presIdeal P) ik.1)).coord ik.2
  refine liftPoint (weilIdeal E P) ψ x ?_
  change weilIdeal E P ≤ RingHom.ker (MvPolynomial.eval₂Hom ψ x)
  rw [weilIdeal, Ideal.span_le]
  rintro _ ⟨j, l, rfl⟩
  change MvPolynomial.eval₂Hom ψ x (weilRel E P j l) = 0
  have hc : (MvPolynomial.eval₂Hom ψ x).comp MvPolynomial.C = ψ :=
    RingHom.ext (MvPolynomial.eval₂Hom_C ψ x)
  rw [eval_coord E P ψ _ hc j l]
  have hv : (fun i => (⟨fun k => MvPolynomial.eval₂Hom ψ x (MvPolynomial.X (i, k))⟩ :
      BaseChange E ψ)) = fun i => g.1 (gen (presIdeal P) i) := by
    funext i
    apply coord_ext
    intro k
    exact MvPolynomial.eval₂Hom_X' ψ x (i, k)
  have hz : Ideal.Quotient.mk (presIdeal P) (P.rels j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self j))
  rw [hv, eval_point g, hz, map_zero]
  rfl

private theorem backward_gen (g : Points (presIdeal P) (baseChangeMap E ψ))
    (i : Fin m) (k : Fin d) :
    (backward E P ψ g).1 (gen (weilIdeal E P) (i, k)) =
      (g.1 (gen (presIdeal P) i)).coord k :=
  lift_gen (weilIdeal E P) ψ
    (fun jl => (g.1 (gen (presIdeal P) jl.1)).coord jl.2) _ (i, k)

noncomputable def adj : Points (weilIdeal E P) ψ ≃
    Points (presIdeal P) (baseChangeMap E ψ) where
  toFun := forward E P ψ
  invFun := backward E P ψ
  left_inv f := by
    apply Subtype.ext
    apply hom_ext ((backward E P ψ (forward E P ψ f)).2.trans f.2.symm)
    rintro ⟨i, k⟩
    rw [backward_gen, forward_gen]
  right_inv g := by
    apply Subtype.ext
    apply hom_ext ((forward E P ψ (backward E P ψ g)).2.trans g.2.symm)
    intro i
    apply coord_ext
    intro k
    rw [forward_gen, backward_gen]

private theorem adj_gen (f : Points (weilIdeal E P) ψ) (i : Fin m) (k : Fin d) :
    ((adj E P ψ f).1 (gen (presIdeal P) i)).coord k =
      f.1 (gen (weilIdeal E P) (i, k)) :=
  forward_gen E P ψ f i k

theorem natural (B₁ B₂ : Type u) [CommRing B₁] [CommRing B₂]
    (ψ₁ : D →+* B₁) (ψ₂ : D →+* B₂) (h : B₁ →+* B₂) (hh : h.comp ψ₁ = ψ₂)
    (f : Points (weilIdeal E P) ψ₁) :
    (adj E P ψ₂ ⟨h.comp f.1, by rw [RingHom.comp_assoc, f.2, hh]⟩).1 =
      (baseChangeFunctorMap E ψ₁ ψ₂ h hh).comp (adj E P ψ₁ f).1 := by
  let f₂ : Points (weilIdeal E P) ψ₂ :=
    ⟨h.comp f.1, by rw [RingHom.comp_assoc, f.2, hh]⟩
  let H := baseChangeFunctorMap E ψ₁ ψ₂ h hh
  have hc : H.comp (baseChangeMap E ψ₁) = baseChangeMap E ψ₂ :=
    RingHom.ext fun a => coord_ext fun k => DFunLike.congr_fun hh (a.coord k)
  change (adj E P ψ₂ f₂).1 = H.comp (adj E P ψ₁ f).1
  apply hom_ext
  · rw [RingHom.comp_assoc, (adj E P ψ₁ f).2, hc]
    exact (adj E P ψ₂ f₂).2
  · intro i
    apply coord_ext
    intro k
    change ((adj E P ψ₂ f₂).1 (gen (presIdeal P) i)).coord k =
      h (((adj E P ψ₁ f).1 (gen (presIdeal P) i)).coord k)
    rw [adj_gen, adj_gen]
    rfl

theorem functorial {m₁ r₁ m₂ r₂ : ℕ}
    (P₁ : AffinePres (BaseChange E (RingHom.id D)) m₁ r₁)
    (P₂ : AffinePres (BaseChange E (RingHom.id D)) m₂ r₂)
    (φ : CoordRing P₁ →+* CoordRing P₂)
    (hφ : φ.comp (coordStructMap P₁) = coordStructMap P₂) :
    ∃! g : WeilCoordRing E P₁ →+* WeilCoordRing E P₂,
      g.comp (weilStructMap E P₁) = weilStructMap E P₂ ∧
      ∀ (B : Type u) [CommRing B] (ψ : D →+* B) (α : WeilCoordRing E P₂ →+* B),
        α.comp (weilStructMap E P₂) = ψ →
        ∀ β : CoordRing P₂ →+* BaseChange E ψ,
          β.comp (coordStructMap P₂) = baseChangeMap E ψ →
          (∀ i k, (β (gen (presIdeal P₂) i)).coord k =
            α (gen (weilIdeal E P₂) (i, k))) →
          ∀ i k, (β (φ (gen (presIdeal P₁) i))).coord k =
            α (g (gen (weilIdeal E P₁) (i, k))) := by
  let η := weilStructMap E P₂
  let id₂ : Points (weilIdeal E P₂) η := ⟨RingHom.id _, RingHom.id_comp _⟩
  let b := adj E P₂ η id₂
  let c : Points (presIdeal P₁) (baseChangeMap E η) :=
    ⟨b.1.comp φ, by
      change (b.1.comp φ).comp (coordStructMap P₁) = baseChangeMap E η
      rw [RingHom.comp_assoc, hφ]
      exact b.2⟩
  let g := (adj E P₁ η).symm c
  have hg (i : Fin m₁) (k : Fin d) :
      g.1 (gen (weilIdeal E P₁) (i, k)) = (b.1 (φ (gen (presIdeal P₁) i))).coord k := by
    change (backward E P₁ η c).1 (gen (weilIdeal E P₁) (i, k)) = _
    exact backward_gen E P₁ η c i k
  refine ⟨g.1, ⟨g.2, ?_⟩, ?_⟩
  · intro B _ ψ α hα β hβ hv i k
    let H := baseChangeFunctorMap E η ψ α hα
    have hc : H.comp (baseChangeMap E η) = baseChangeMap E ψ :=
      RingHom.ext fun a => coord_ext fun l => DFunLike.congr_fun hα (a.coord l)
    have he : β = H.comp b.1 := by
      apply hom_ext
      · change β.comp (coordStructMap P₂) = (H.comp b.1).comp (coordStructMap P₂)
        rw [RingHom.comp_assoc, hβ]
        change baseChangeMap E ψ = H.comp (b.1.comp ((Ideal.Quotient.mk _).comp MvPolynomial.C))
        rw [b.2, hc]
      · intro j
        apply coord_ext
        intro l
        change (β (gen (presIdeal P₂) j)).coord l =
          α ((b.1 (gen (presIdeal P₂) j)).coord l)
        rw [hv j l, adj_gen]
        rfl
    rw [he, hg]
    rfl
  · rintro f ⟨hf, h⟩
    apply hom_ext (hf.trans g.2.symm)
    rintro ⟨i, k⟩
    have hb (j : Fin m₂) (l : Fin d) :
        (b.1 (gen (presIdeal P₂) j)).coord l =
          (RingHom.id _) (gen (weilIdeal E P₂) (j, l)) := adj_gen E P₂ η id₂ j l
    exact (h (WeilCoordRing E P₂) η (RingHom.id _) (RingHom.id_comp _) b.1 b.2 hb i k).symm.trans
      (hg i k).symm

section Gaussian

variable {R : Type} [CommRing R] (ρ : ℤ →+* R)

private theorem gaussian_one_re :
    (1 : BaseChange gaussianAlgData ρ).coord 0 = 1 :=
  map_one ρ

private theorem gaussian_one_im :
    (1 : BaseChange gaussianAlgData ρ).coord 1 = 0 :=
  map_zero ρ

private theorem gaussian_mul_re (x y : BaseChange gaussianAlgData ρ) :
    (x * y).coord 0 = x.coord 0 * y.coord 0 - x.coord 1 * y.coord 1 := by
  change (∑ a : Fin 2, ∑ b : Fin 2, x.coord a * y.coord b *
    ρ (gaussianAlgData.mulConst a b 0)) = _
  simp only [Fin.sum_univ_two]
  change x.coord 0 * y.coord 0 * ρ 1 + x.coord 0 * y.coord 1 * ρ 0 +
    (x.coord 1 * y.coord 0 * ρ 0 + x.coord 1 * y.coord 1 * ρ (-1)) = _
  simp [sub_eq_add_neg]

private theorem gaussian_mul_im (x y : BaseChange gaussianAlgData ρ) :
    (x * y).coord 1 = x.coord 0 * y.coord 1 + x.coord 1 * y.coord 0 := by
  change (∑ a : Fin 2, ∑ b : Fin 2, x.coord a * y.coord b *
    ρ (gaussianAlgData.mulConst a b 1)) = _
  simp only [Fin.sum_univ_two]
  change x.coord 0 * y.coord 0 * ρ 0 + x.coord 0 * y.coord 1 * ρ 1 +
    (x.coord 1 * y.coord 0 * ρ 1 + x.coord 1 * y.coord 1 * ρ 0) = _
  simp

private theorem gm_eval (x : Fin 2 → BaseChange gaussianAlgData ρ) (j : Fin 1) :
    MvPolynomial.eval₂Hom (baseChangeMap gaussianAlgData ρ) x (gmGaussianPres.rels j) =
      x 0 * x 1 - 1 := by
  change MvPolynomial.eval₂Hom (baseChangeMap gaussianAlgData ρ) x
    (MvPolynomial.X 0 * MvPolynomial.X 1 - 1) = _
  simp only [map_sub, map_mul, map_one, MvPolynomial.eval₂Hom_X']

theorem gaussian_equations :
    weilRel gaussianAlgData gmGaussianPres 0 0 =
      MvPolynomial.X (0, 0) * MvPolynomial.X (1, 0) -
        MvPolynomial.X (0, 1) * MvPolynomial.X (1, 1) - 1 ∧
    weilRel gaussianAlgData gmGaussianPres 0 1 =
      MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) +
        MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0) := by
  let ρ := MvPolynomial.C (σ := Fin 2 × Fin 2) (R := ℤ)
  let x : Fin 2 → BaseChange gaussianAlgData ρ := fun i => ⟨fun k => MvPolynomial.X (i, k)⟩
  have hc (k : Fin 2) : weilRel gaussianAlgData gmGaussianPres 0 k =
      (x 0 * x 1).coord k - (1 : BaseChange gaussianAlgData ρ).coord k := by
    change (MvPolynomial.eval₂Hom (baseChangeMap gaussianAlgData ρ) x
      (gmGaussianPres.rels 0)).coord k = _
    simp only [gm_eval, sub_eq_add_neg]
    rfl
  constructor
  · rw [hc, gaussian_mul_re, gaussian_one_re]
  · rw [hc, gaussian_mul_im, gaussian_one_im, sub_zero]

private abbrev GmSolutions (R : Type) [CommRing R] :=
  { q : R × R × R × R //
      q.1 * q.2.2.1 - q.2.1 * q.2.2.2 - 1 = 0 ∧ q.1 * q.2.2.2 + q.2.1 * q.2.2.1 = 0 }

private def gmTuple (q : R × R × R × R) (i : Fin 2) : BaseChange gaussianAlgData ρ :=
  ⟨fun k => if i = 0 then (if k = 0 then q.1 else q.2.1)
    else (if k = 0 then q.2.2.1 else q.2.2.2)⟩

private noncomputable def gaussian_points :
    Points (presIdeal gmGaussianPres) (baseChangeMap gaussianAlgData ρ) ≃ GmSolutions R where
  toFun f := by
    let x := f.1 (gen (presIdeal gmGaussianPres) 0)
    let y := f.1 (gen (presIdeal gmGaussianPres) 1)
    have h : x * y = 1 := by
      have hz : Ideal.Quotient.mk (presIdeal gmGaussianPres) (gmGaussianPres.rels 0) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self 0))
      have he := eval_point f (gmGaussianPres.rels 0)
      rw [gm_eval, hz, map_zero] at he
      exact sub_eq_zero.mp he
    have hr := congrArg (fun z : BaseChange gaussianAlgData ρ => z.coord 0) h
    have hi := congrArg (fun z : BaseChange gaussianAlgData ρ => z.coord 1) h
    change (x * y).coord 0 = (1 : BaseChange gaussianAlgData ρ).coord 0 at hr
    change (x * y).coord 1 = (1 : BaseChange gaussianAlgData ρ).coord 1 at hi
    rw [gaussian_mul_re, gaussian_one_re] at hr
    rw [gaussian_mul_im, gaussian_one_im] at hi
    exact ⟨(x.coord 0, x.coord 1, y.coord 0, y.coord 1), sub_eq_zero.mpr hr, hi⟩
  invFun q := by
    refine liftPoint (presIdeal gmGaussianPres) (baseChangeMap gaussianAlgData ρ) (gmTuple ρ q.1) ?_
    change presIdeal gmGaussianPres ≤ RingHom.ker (MvPolynomial.eval₂Hom
      (baseChangeMap gaussianAlgData ρ) (gmTuple ρ q.1))
    rw [presIdeal, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    change MvPolynomial.eval₂Hom (baseChangeMap gaussianAlgData ρ) (gmTuple ρ q.1)
      (gmGaussianPres.rels j) = 0
    rw [gm_eval, sub_eq_zero]
    apply coord_ext
    intro k
    fin_cases k
    · change (gmTuple ρ q.1 0 * gmTuple ρ q.1 1).coord 0 =
        (1 : BaseChange gaussianAlgData ρ).coord 0
      rw [gaussian_mul_re, gaussian_one_re]
      exact sub_eq_zero.mp q.2.1
    · change (gmTuple ρ q.1 0 * gmTuple ρ q.1 1).coord 1 =
        (1 : BaseChange gaussianAlgData ρ).coord 1
      rw [gaussian_mul_im, gaussian_one_im]
      exact q.2.2
  left_inv f := by
    apply Subtype.ext
    apply hom_ext
    · exact (liftPoint (presIdeal gmGaussianPres) (baseChangeMap gaussianAlgData ρ)
        (gmTuple ρ _) _).2.trans f.2.symm
    · intro i
      rw [lift_gen]
      apply coord_ext
      intro k
      fin_cases i <;> fin_cases k <;> rfl
  right_inv q := by
    apply Subtype.ext
    dsimp only
    simp only [lift_gen]
    rcases q with ⟨⟨a, b, c, d⟩, h⟩
    rfl

end Gaussian

private def integerExample : Fin 4 → GmSolutions ℤ
  | ⟨0, _⟩ => ⟨(1, 0, 1, 0), by decide⟩
  | ⟨1, _⟩ => ⟨(-1, 0, -1, 0), by decide⟩
  | ⟨2, _⟩ => ⟨(0, 1, 0, -1), by decide⟩
  | ⟨3, _⟩ => ⟨(0, -1, 0, 1), by decide⟩

private def integerIndex (q : GmSolutions ℤ) : Fin 4 :=
  if q.1.1 = 1 then 0 else if q.1.1 = -1 then 1 else if q.1.2.1 = 1 then 2 else 3

private def integerCount : GmSolutions ℤ ≃ Fin 4 where
  toFun := integerIndex
  invFun := integerExample
  left_inv := by
    rintro ⟨⟨a, b, c, d⟩, h₁, h₂⟩
    change a * c - b * d - 1 = 0 at h₁
    change a * d + b * c = 0 at h₂
    have hp : (a * a + b * b) * (c * c + d * d) = 1 := by
      linear_combination (a * c - b * d + 1) * h₁ + (a * d + b * c) * h₂
    have hn : a * a + b * b = 1 := by
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hp with he | he
      · exact he.1
      · nlinarith [he.1, sq_nonneg a, sq_nonneg b]
    have ha₁ : -1 ≤ a := by
      by_contra! h
      have : a ≤ -2 := by omega
      nlinarith [sq_nonneg (a + 2), sq_nonneg b]
    have ha₂ : a ≤ 1 := by
      by_contra! h
      have : 2 ≤ a := by omega
      nlinarith [sq_nonneg (a - 2), sq_nonneg b]
    have hb₁ : -1 ≤ b := by
      by_contra! h
      have : b ≤ -2 := by omega
      nlinarith [sq_nonneg (b + 2), sq_nonneg a]
    have hb₂ : b ≤ 1 := by
      by_contra! h
      have : 2 ≤ b := by omega
      nlinarith [sq_nonneg (b - 2), sq_nonneg a]
    interval_cases a <;> interval_cases b <;> norm_num at hn
    all_goals norm_num at h₁ h₂
    all_goals
      first
      | have hc : c = 1 := by omega
        subst c
      | have hc : c = -1 := by omega
        subst c
      | have hc : c = 0 := by omega
        subst c
      first
      | have hd : d = 1 := by omega
        subst d
      | have hd : d = -1 := by omega
        subst d
      | have hd : d = 0 := by omega
        subst d
      rfl
  right_inv i := by
    fin_cases i <;> rfl

abbrev Two := ℤ ⧸ Ideal.span ({(2 : ℤ)} : Set ℤ)

def modTwo : ℤ →+* Two := Ideal.Quotient.mk (Ideal.span ({(2 : ℤ)} : Set ℤ))

private theorem modTwo_two : modTwo 2 = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_refl 2))

private theorem two_ne : (1 : Two) ≠ 0 := by
  intro h
  have hm : modTwo 1 = 0 := (map_one modTwo).trans h
  have hd : (2 : ℤ) ∣ 1 := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hm)
  omega

private theorem two_add : (1 : Two) + 1 = 0 := by
  rw [← map_one modTwo, ← map_add]
  exact modTwo_two

private theorem two_neg : -(1 : Two) = 1 := by
  linear_combination -two_add

private theorem two_cases (x : Two) : x = 0 ∨ x = 1 := by
  obtain ⟨n, rfl⟩ := Ideal.Quotient.mk_surjective x
  change modTwo n = 0 ∨ modTwo n = 1
  have hn : modTwo n = modTwo (n % 2) := calc
    modTwo n = modTwo (2 * (n / 2) + n % 2) := congrArg modTwo (by omega)
    _ = _ := by rw [map_add, map_mul, modTwo_two, zero_mul, zero_add]
  rw [hn]
  have hr : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hr with h | h
  · exact Or.inl (h ▸ map_zero modTwo)
  · exact Or.inr (h ▸ map_one modTwo)

theorem ramified :
    let ε : BaseChange gaussianAlgData modTwo := ⟨fun _ => 1⟩
    ε ≠ 0 ∧ ε * ε = 0 := by
  intro ε
  constructor
  · intro h
    exact two_ne (congrArg (fun z => z.coord 0) h)
  · apply coord_ext
    intro k
    fin_cases k
    · change (ε * ε).coord 0 = 0
      rw [gaussian_mul_re]
      change (1 : Two) * 1 - 1 * 1 = 0
      simp
    · change (ε * ε).coord 1 = 0
      rw [gaussian_mul_im]
      change (1 : Two) * 1 + 1 * 1 = 0
      simpa only [one_mul] using two_add

private def twoExample : Fin 2 → GmSolutions Two
  | ⟨0, _⟩ => ⟨(1, 0, 1, 0), by constructor <;> simp⟩
  | ⟨1, _⟩ => ⟨(0, 1, 0, 1), by constructor <;> simp [two_neg]⟩

private noncomputable def twoIndex (q : GmSolutions Two) : Fin 2 := by
  classical
  exact if q.1.1 = 1 then 0 else 1

private noncomputable def twoCount : GmSolutions Two ≃ Fin 2 where
  toFun := twoIndex
  invFun := twoExample
  left_inv := by
    rintro ⟨⟨a, b, c, d⟩, h₁, h₂⟩
    change a * c - b * d - 1 = 0 at h₁
    change a * d + b * c = 0 at h₂
    rcases two_cases a with rfl | rfl <;> rcases two_cases b with rfl | rfl <;>
      rcases two_cases c with rfl | rfl <;> rcases two_cases d with rfl | rfl <;>
      simp [two_neg, two_ne] at h₁ h₂
    all_goals apply Subtype.ext; simp [twoIndex, twoExample, Ne.symm two_ne]
  right_inv i := by
    fin_cases i <;> simp [twoIndex, twoExample, Ne.symm two_ne]

theorem integer_points :
    Nonempty (Points (weilIdeal gaussianAlgData gmGaussianPres) (RingHom.id ℤ) ≃ Fin 4) :=
  ⟨(adj gaussianAlgData gmGaussianPres (RingHom.id ℤ)).trans
    ((gaussian_points (RingHom.id ℤ)).trans integerCount)⟩

theorem two_points :
    Nonempty (Points (weilIdeal gaussianAlgData gmGaussianPres) modTwo ≃ Fin 2) :=
  ⟨(adj gaussianAlgData gmGaussianPres modTwo).trans
    ((gaussian_points modTwo).trans twoCount)⟩

end OMA.Mo385322Helper

open OMA.Mo385322Helper in
theorem OMA.solution : type_of% @OMA.S_mo_385322.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro D _ d m r E P
    exact ⟨fun _ _ ψ => adj E P ψ, natural E P⟩
  · intro D _ d E m₁ r₁ m₂ r₂ P₁ P₂ φ hφ
    exact functorial E P₁ P₂ φ hφ
  · exact ⟨ramified, gaussian_equations, integer_points, two_points⟩
