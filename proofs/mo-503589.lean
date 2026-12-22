import OMAStatements.S_mo_503589

open CategoryTheory Limits
open OMA.S_mo_503589

namespace OMA.Mo503589

abbrev R := MvPolynomial (Fin 2) ℚ

noncomputable def x : R := MvPolynomial.X 1
noncomputable def y : R := MvPolynomial.X 0

abbrev S := Localization.Away y

-- The pullback of R and S over the quotient of S by x.
noncomputable def A : Subalgebra R (R × S) where
  carrier := {p | ∃ s : S, p.2 = algebraMap R S p.1 + algebraMap R S x * s}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨u, hu⟩ ⟨v, hv⟩
    refine ⟨u + v, ?_⟩
    change a.2 + b.2 = algebraMap R S (a.1 + b.1) +
      algebraMap R S x * (u + v)
    rw [hu, hv, map_add]
    ring
  mul_mem' := by
    rintro a b ⟨u, hu⟩ ⟨v, hv⟩
    refine ⟨algebraMap R S a.1 * v + algebraMap R S b.1 * u +
      algebraMap R S x * u * v, ?_⟩
    change a.2 * b.2 = algebraMap R S (a.1 * b.1) +
      algebraMap R S x * (algebraMap R S a.1 * v + algebraMap R S b.1 * u +
        algebraMap R S x * u * v)
    rw [hu, hv, map_mul]
    ring
  algebraMap_mem' r := ⟨0, by simp⟩

noncomputable def coordinates : R × S →ₗ[R] A where
  toFun p := ⟨(p.1, algebraMap R S p.1 + algebraMap R S x * p.2), ⟨p.2, rfl⟩⟩
  map_add' a b := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change algebraMap R S (a.1 + b.1) + algebraMap R S x * (a.2 + b.2) =
        (algebraMap R S a.1 + algebraMap R S x * a.2) +
          (algebraMap R S b.1 + algebraMap R S x * b.2)
      rw [map_add]
      ring
  map_smul' r a := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change algebraMap R S (r * a.1) + algebraMap R S x * (r • a.2) =
        r • (algebraMap R S a.1 + algebraMap R S x * a.2)
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]
      ring

theorem x_ne : x ≠ 0 := by
  simp [x]

theorem y_ne : y ≠ 0 := by
  simp [y]

theorem loc_injective : Function.Injective (algebraMap R S) :=
  IsLocalization.injective S (powers_le_nonZeroDivisors_of_noZeroDivisors y_ne)

theorem y_dvd_of_relation {a b : R} (h : x * a = y * b) : y ∣ a := by
  let e := MvPolynomial.finSuccEquiv ℚ 1
  have hx : e x = Polynomial.C (MvPolynomial.X (0 : Fin 1)) :=
    MvPolynomial.finSuccEquiv_X_succ (R := ℚ) (j := (0 : Fin 1))
  have hy : e y = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
  have he : e x * e a = e y * e b := by
    simpa only [map_mul] using congrArg e h
  have hz : MvPolynomial.X (0 : Fin 1) * Polynomial.constantCoeff (e a) = 0 := by
    simpa [hx, hy] using congrArg Polynomial.constantCoeff he
  have h0 := (mul_eq_zero.mp hz).resolve_left (MvPolynomial.X_ne_zero _)
  obtain ⟨c, hc⟩ := Polynomial.X_dvd_iff.mpr (by simpa using h0)
  refine ⟨e.symm c, e.injective ?_⟩
  simpa only [map_mul, hy, AlgEquiv.apply_symm_apply] using hc

theorem flat_division (B : Type) [CommRing B] [Algebra R B] [Module.Flat R B]
    {a b : B} (h : x • a = y • b) : ∃ c : B, a = y • c := by
  classical
  have h0 : ∑ i : Fin 2, (![x, -y] : Fin 2 → R) i • (![a, b] : Fin 2 → B) i = 0 := by
    simp [Fin.sum_univ_two, h]
  obtain ⟨n, f, u, hf, hr⟩ := Module.Flat.iff_forall_isTrivialRelation.mp
    (inferInstance : Module.Flat R B) h0
  have hd (j : Fin n) : y ∣ f 0 j := by
    apply y_dvd_of_relation (b := f 1 j)
    apply sub_eq_zero.mp
    simpa [Fin.sum_univ_two, ← sub_eq_add_neg] using hr j
  choose v hv using hd
  refine ⟨∑ j, v j • u j, ?_⟩
  simpa only [Matrix.cons_val_zero, hv, mul_smul, Finset.smul_sum] using hf 0

noncomputable def evalAtXZero : R →+* Polynomial ℚ :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => if i = 0 then Polynomial.X else 0)

@[simp] theorem evalAtXZero_x : evalAtXZero x = 0 := by
  simp [evalAtXZero, x]

@[simp] theorem evalAtXZero_y : evalAtXZero y = Polynomial.X := by
  simp [evalAtXZero, y]

noncomputable def t : A :=
  coordinates (0, IsLocalization.Away.invSelf (S := S) y)

theorem t_relation : algebraMap R A x * t = algebraMap R A y * t ^ 2 := by
  apply Subtype.ext
  apply Prod.ext
  · simp [t, coordinates]
  · change algebraMap R S x *
        (algebraMap R S 0 + algebraMap R S x * IsLocalization.Away.invSelf y) =
      algebraMap R S y *
        (algebraMap R S 0 + algebraMap R S x * IsLocalization.Away.invSelf y) ^ 2
    rw [map_zero, zero_add]
    calc
      _ = (algebraMap R S y * IsLocalization.Away.invSelf y) *
          (algebraMap R S x * (algebraMap R S x * IsLocalization.Away.invSelf y)) := by
        rw [IsLocalization.Away.mul_invSelf, one_mul]
      _ = _ := by ring

theorem t_obstruction (c : A) : algebraMap R A y * c * t ≠ t := by
  intro h
  have ht : (t : R × S).2 ≠ 0 := by
    change algebraMap R S 0 + algebraMap R S x * IsLocalization.Away.invSelf y ≠ 0
    rw [map_zero, zero_add]
    apply mul_ne_zero (fun hh => x_ne (loc_injective (hh.trans (map_zero _).symm)))
    intro hh
    have hu := IsLocalization.Away.mul_invSelf (S := S) y
    rw [hh, mul_zero] at hu
    exact (zero_ne_one : (0 : R) ≠ 1) (loc_injective (by simpa only [map_zero, map_one] using hu))
  have hc : algebraMap R S y * (c : R × S).2 = 1 :=
    mul_right_cancel₀ ht ((congrArg (fun a : A => (a : R × S).2) h).trans (one_mul _).symm)
  obtain ⟨s, hs⟩ := c.property
  obtain ⟨⟨r, p⟩, hr⟩ := IsLocalization.surj (Submonoid.powers y) s
  obtain ⟨n, hn⟩ := p.property
  change y ^ n = (p : R) at hn
  change s * algebraMap R S (p : R) = algebraMap R S r at hr
  rw [← hn, map_pow] at hr
  have he : y * ((c : R × S).1 * y ^ n + x * r) = y ^ n := by
    apply loc_injective
    simp only [map_mul, map_add, map_pow]
    rw [← hr]
    linear_combination (algebraMap R S y ^ n) * hc -
      (algebraMap R S y * algebraMap R S y ^ n) * hs
  have hp := congrArg evalAtXZero he
  simp only [map_mul, map_add, map_pow, evalAtXZero_x, evalAtXZero_y, zero_mul,
    add_zero] at hp
  have hh : Polynomial.X * evalAtXZero (c : R × S).1 = 1 := by
    apply (mul_right_cancel₀ (pow_ne_zero n (Polynomial.X_ne_zero : (Polynomial.X : Polynomial ℚ) ≠ 0)))
    simpa only [mul_assoc, one_mul] using hp
  have hf := congrArg Polynomial.constantCoeff hh
  simpa using hf

theorem noetherian_stage (B : Type) [CommRing B] [Algebra R B] [Module.Flat R B]
    [IsNoetherianRing B] (a : B) (ha : algebraMap R B x * a = algebraMap R B y * a ^ 2) :
    ∃ c : B, algebraMap R B y * c * a = a := by
  classical
  let X := algebraMap R B x
  let Y := algebraMap R B y
  let P (n : ℕ) (u : B) := X * u = Y ^ (n + 1) * u ^ 2
  have step (n : ℕ) {u : B} (hu : P n u) : ∃ v, u = Y * v ∧ P (n + 1) v := by
    change X * u = Y ^ (n + 1) * u ^ 2 at hu
    have hh : x • u = y • (Y ^ n * u ^ 2) := by
      simp only [Algebra.smul_def]
      change X * u = Y * (Y ^ n * u ^ 2)
      rw [hu, pow_succ]
      ring
    obtain ⟨v, hv⟩ := flat_division B hh
    rw [Algebra.smul_def] at hv
    change u = Y * v at hv
    refine ⟨v, hv, ?_⟩
    change X * v = Y ^ (n + 1 + 1) * v ^ 2
    letI : Module.IsTorsionFree R B := Module.Flat.isTorsionFree
    apply smul_right_injective B y_ne
    simp only [Algebra.smul_def]
    change Y * (X * v) = Y * (Y ^ (n + 1 + 1) * v ^ 2)
    calc
      Y * (X * v) = X * u := by rw [hv]; ring
      _ = _ := by rw [hu, hv, pow_succ Y (n + 1)]; ring
  -- Track the equation after each division by Y.
  let q : ∀ n : ℕ, {u : B // P n u} := Nat.rec
    ⟨a, by simpa [P, X, Y] using ha⟩
    (fun n u => ⟨(step n u.property).choose, (step n u.property).choose_spec.2⟩)
  have hq (n : ℕ) : (q n).val = Y * (q n.succ).val := by
    change (q n).val = Y * (step n (q n).property).choose
    exact (step n (q n).property).choose_spec.1
  let I (n : ℕ) : Ideal B := Ideal.span {(q n).val}
  have hle (n : ℕ) : I n ≤ I (n + 1) :=
    Ideal.span_singleton_le_span_singleton.mpr ⟨Y, by rw [hq n, mul_comm]⟩
  have hmono : Monotone I := monotone_nat_of_le_succ hle
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian B B) ⟨I, hmono⟩
  have hback : I (n + 1) ≤ I n :=
    (show I n = I (n + 1) from hn (n + 1) (Nat.le_succ n)).ge
  obtain ⟨c, hc⟩ := Ideal.span_singleton_le_span_singleton.mp hback
  have hstart (i : ℕ) : a = Y ^ i * (q i).val := by
    induction i with
    | zero => simp [q]
    | succ i ih =>
      rw [ih, hq i, pow_succ, mul_assoc]
  refine ⟨c, ?_⟩
  change Y * c * a = a
  have he : Y * c * (q n).val = (q n).val := by
    conv_rhs => rw [hq n, hc]
    ring
  rw [hstart n]
  calc
    Y * c * (Y ^ n * (q n).val) = Y ^ n * (Y * c * (q n).val) := by ring
    _ = _ := by rw [he]

theorem coordinates_bijective : Function.Bijective coordinates := by
  constructor
  · intro p q he
    have h₁ : p.1 = q.1 := congrArg (fun a : A => (a : R × S).1) he
    have h₂ : algebraMap R S p.1 + algebraMap R S x * p.2 =
        algebraMap R S q.1 + algebraMap R S x * q.2 :=
      congrArg (fun a : A => (a : R × S).2) he
    rw [h₁] at h₂
    have hx : algebraMap R S x ≠ 0 := fun h =>
      x_ne (loc_injective (h.trans (map_zero _).symm))
    exact Prod.ext h₁ (mul_left_cancel₀ hx (add_left_cancel h₂))
  · rintro ⟨⟨r, z⟩, s, hs⟩
    exact ⟨(r, s), Subtype.ext (Prod.ext rfl hs.symm)⟩

theorem flat_product : Module.Flat R (R × S) := by
  letI : Module.Flat R S := IsLocalization.flat S (Submonoid.powers y)
  let M : Fin 2 → Type := Fin.cases R (fun _ => S)
  letI groups : ∀ i, AddCommGroup (M i) :=
    Fin.cases (motive := fun i => AddCommGroup (M i))
      (inferInstance : AddCommGroup R) (fun _ => (inferInstance : AddCommGroup S))
  letI modules : ∀ i, Module R (M i) :=
    Fin.cases (motive := fun i => Module R (M i))
      (inferInstance : Module R R) (fun _ => (inferInstance : Module R S))
  letI flats : ∀ i, Module.Flat R (M i) :=
    Fin.cases (motive := fun i => Module.Flat R (M i))
      (inferInstance : Module.Flat R R) (fun _ => (inferInstance : Module.Flat R S))
  let e := (DirectSum.linearEquivFunOnFintype R (Fin 2) M).trans (LinearEquiv.piFinTwo R M)
  exact Module.Flat.of_linearEquiv e.symm

theorem faithfullyFlat_A : Module.FaithfullyFlat R A := by
  letI : Module.Flat R (R × S) := flat_product
  letI : Module.Flat R A :=
    Module.Flat.of_linearEquiv (LinearEquiv.ofBijective coordinates coordinates_bijective).symm
  let proj : A →+* R := (RingHom.fst R S).comp A.val.toRingHom
  have hp : proj.comp (algebraMap R A) = RingHom.id R := RingHom.ext (fun _ => rfl)
  apply Module.FaithfullyFlat.of_comap_surjective
  intro p
  refine ⟨PrimeSpectrum.comap proj p, ?_⟩
  change (PrimeSpectrum.comap (algebraMap R A) ∘ PrimeSpectrum.comap proj) p = p
  rw [← PrimeSpectrum.comap_comp, hp, PrimeSpectrum.comap_id]

noncomputable abbrev ringForget : CommAlgCat R ⥤ CommRingCat := forget₂ (CommAlgCat R) CommRingCat

noncomputable def liftRingCocone {J : Type} [Category J] [IsFiltered J]
    (F : J ⥤ CommAlgCat R) (c : Cocone (F ⋙ ringForget)) : Cocone F := by
  let j₀ : J := Classical.choice (IsFiltered.nonempty (C := J))
  let a (j : J) : R →+* c.pt := (c.ι.app j).hom.comp (algebraMap R (F.obj j))
  have ha {i j : J} (f : i ⟶ j) : a i = a j := by
    apply RingHom.ext
    intro r
    have hh := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (c.w f))
      (algebraMap R (F.obj i) r)
    change (c.ι.app j).hom ((F.map f).hom (algebraMap R (F.obj i) r)) =
      (c.ι.app i).hom (algebraMap R (F.obj i) r) at hh
    rw [AlgHom.commutes] at hh
    exact hh.symm
  letI : Algebra R c.pt := (a j₀).toAlgebra
  have hc (j : J) (r : R) :
      (c.ι.app j).hom (algebraMap R (F.obj j) r) = algebraMap R c.pt r :=
    DFunLike.congr_fun ((ha (IsFiltered.leftToMax j j₀)).trans
      (ha (IsFiltered.rightToMax j j₀)).symm) r
  refine ⟨CommAlgCat.of R c.pt, ⟨fun j => CommAlgCat.ofHom ⟨(c.ι.app j).hom, hc j⟩, ?_⟩⟩
  intro i j f
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro u
  change (c.ι.app j).hom ((F.map f).hom u) = (c.ι.app i).hom u
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (c.w f)) u

noncomputable def liftRingIsColimit {J : Type} [Category J] [IsFiltered J]
    (F : J ⥤ CommAlgCat R) (c : Cocone (F ⋙ ringForget)) (hc : IsColimit c) :
    IsColimit (liftRingCocone F c) := by
  let L := liftRingCocone F c
  let g (s : Cocone F) := hc.desc (ringForget.mapCocone s)
  have hg (s : Cocone F) (j : J) : c.ι.app j ≫ g s = ringForget.map (s.ι.app j) :=
    hc.fac (ringForget.mapCocone s) j
  let descAlg (s : Cocone F) : L.pt →ₐ[R] s.pt := {
    toRingHom := (g s).hom
    commutes' := by
      intro r
      let j : J := Classical.choice (IsFiltered.nonempty (C := J))
      have hj : (L.ι.app j).hom (algebraMap R (F.obj j) r) = algebraMap R L.pt r :=
        (L.ι.app j).hom.commutes r
      have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (hg s j))
        (algebraMap R (F.obj j) r)
      exact (congrArg (g s).hom hj.symm).trans (h.trans ((s.ι.app j).hom.commutes r)) }
  let desc (s : Cocone F) : L.pt ⟶ s.pt :=
    CommAlgCat.ofHom (X := ↑L.pt) (Y := ↑s.pt) (descAlg s)
  refine IsColimit.mk desc ?_ ?_
  · intro s j
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro u
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (hg s j)) u
  · intro s m hm
    apply ringForget.map_injective
    change ringForget.map m = g s
    apply hc.uniq (ringForget.mapCocone s)
    intro j
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro u
    exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (hm j)) u

theorem no_presentation (P : IndFppfPresentation R A) : False := by
  letI : Category P.J := P.category
  letI : IsFiltered P.J := P.filtered
  obtain ⟨iso⟩ := P.isColim
  let F := P.F
  let c := colimit.cocone (F ⋙ ringForget)
  let L := liftRingCocone F c
  let hc := colimit.isColimit (F ⋙ ringForget)
  let hL := liftRingIsColimit F c hc
  let E : L.pt ≅ CommAlgCat.of R A :=
    hL.coconePointUniqueUpToIso (colimit.isColimit F) ≪≫ iso
  let α := CommAlgCat.algEquivOfIso E
  let U := forget CommRingCat
  let hU := isColimitOfPreserves U hc
  obtain ⟨i, u, hu⟩ := Types.jointly_surjective_of_isColimit hU (α.symm t)
  change (F.obj i : Type) at u
  change (c.ι.app i).hom u = α.symm t at hu
  let a (j : P.J) := E.hom.hom.comp (L.ι.app j).hom
  have huA : a i u = t := by
    change α ((c.ι.app i).hom u) = t
    rw [hu, AlgEquiv.apply_symm_apply]
  let l : F.obj i := algebraMap R (F.obj i) x * u
  let r : F.obj i := algebraMap R (F.obj i) y * u ^ 2
  have he : (c.ι.app i).hom l = (c.ι.app i).hom r := by
    apply α.injective
    change a i l = a i r
    simp only [l, r, map_mul, map_pow, AlgHom.commutes, huA, t_relation]
  obtain ⟨k, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' hU l r).mp he
  change (F.map f).hom l = (F.map f).hom r at hf
  let v : F.obj k := (F.map f).hom u
  have hv : algebraMap R (F.obj k) x * v = algebraMap R (F.obj k) y * v ^ 2 := by
    simpa only [l, r, map_mul, map_pow, AlgHom.commutes, v] using hf
  have hvA : a k v = t := by
    have hh := DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (L.w f)) u
    change (L.ι.app k).hom v = (L.ι.app i).hom u at hh
    change E.hom.hom ((L.ι.app k).hom v) = t
    rw [hh]
    exact huA
  letI : Module.Flat R (F.obj k) := (P.finitePresentation_flat k).2
  letI : Algebra.FiniteType R (F.obj k) :=
    Algebra.FinitePresentation.of_finiteType.mpr (P.finitePresentation_flat k).1
  letI : IsNoetherianRing (F.obj k) := Algebra.FiniteType.isNoetherianRing R _
  obtain ⟨b, hb⟩ := noetherian_stage (F.obj k) v hv
  apply t_obstruction (a k b)
  simpa only [map_mul, AlgHom.commutes, hvA] using congrArg (a k) hb

end OMA.Mo503589

open OMA.Mo503589

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_503589.main) := by
  intro h
  letI : Module.FaithfullyFlat R A := faithfullyFlat_A
  obtain ⟨P⟩ := h ℚ A
  exact no_presentation P
