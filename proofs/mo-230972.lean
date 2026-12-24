import OMAStatements.S_mo_230972

open OMA.S_mo_230972

namespace OMA.P_mo_230972

open MvPolynomial
open LaurentPolynomial

variable {K : Type} [Field K]

noncomputable abbrev I (d : K) : Ideal (MvPolynomial (Fin 2) K) :=
  Ideal.span {X 0 ^ 2 - MvPolynomial.C d * X 1 ^ 2 - 1}

noncomputable abbrev mk (d : K) := Ideal.Quotient.mkₐ K (I d)
noncomputable abbrev xx (d : K) : NormOne K d := mk d (X 0)
noncomputable abbrev yy (d : K) : NormOne K d := mk d (X 1)

lemma rel (d : K) : xx d ^ 2 - algebraMap K (NormOne K d) d * yy d ^ 2 = 1 := by
  have h : mk d (X 0 ^ 2 - MvPolynomial.C d * X 1 ^ 2 - 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  simp only [map_sub, map_mul, map_pow, map_one, MvPolynomial.C_eq_algebraMap,
    AlgHom.commutes, sub_eq_zero] at h
  exact h

noncomputable def pair {B : Type} [CommRing B] [Algebra K B] (d : K) (p q : B)
    (h : p ^ 2 - algebraMap K B d * q ^ 2 = 1) : NormOne K d →ₐ[K] B :=
  Ideal.Quotient.liftₐ (I d) (MvPolynomial.aeval ![p,q]) (by
    have hker : I d ≤ RingHom.ker (MvPolynomial.aeval ![p,q] : MvPolynomial (Fin 2) K →ₐ[K] B).toRingHom := by
      rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      change (MvPolynomial.aeval ![p,q] : MvPolynomial (Fin 2) K →ₐ[K] B) (X 0 ^ 2 - MvPolynomial.C d * X 1 ^ 2 - 1) = 0
      simp only [map_sub, map_mul, map_pow, map_one, aeval_X, aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one, h, sub_self]
    exact fun z hz => hker hz)

@[simp] lemma pair_x {B : Type} [CommRing B] [Algebra K B] (d : K) (p q : B)
    (h : p ^ 2 - algebraMap K B d * q ^ 2 = 1) : pair d p q h (xx d) = p := by
  change (MvPolynomial.aeval ![p,q] : MvPolynomial (Fin 2) K →ₐ[K] B) (X 0) = p
  simp only [aeval_X, Matrix.cons_val_zero]

@[simp] lemma pair_y {B : Type} [CommRing B] [Algebra K B] (d : K) (p q : B)
    (h : p ^ 2 - algebraMap K B d * q ^ 2 = 1) : pair d p q h (yy d) = q := by
  change (MvPolynomial.aeval ![p,q] : MvPolynomial (Fin 2) K →ₐ[K] B) (X 1) = q
  simp only [aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]

lemma invscalar {B : Type} [CommRing B] [Algebra K B] (a : K) (ha : a ≠ 0) :
    algebraMap K B a * algebraMap K B a⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel₀ ha, map_one]

lemma invtwo [NeZero (2 : K)] {B : Type} [CommRing B] [Algebra K B] :
    (2 : B) * algebraMap K B (2 : K)⁻¹ = 1 := by
  have h := invscalar (B := B) (2 : K) (NeZero.ne _)
  have he : algebraMap K B (2 : K) = 2 := map_ofNat _ 2
  rw [he] at h
  exact h

lemma split [NeZero (2 : K)] (a : K) (ha : a ≠ 0) :
    Nonempty (LaurentPolynomial K ≃ₐ[K] NormOne K (a*a)) := by
  let d := a*a
  let B := NormOne K d
  let L := LaurentPolynomial K
  let c : B := algebraMap K B a
  let x : B := xx d
  let y : B := yy d
  have hr : x^2 - c^2*y^2 = 1 := by simpa [x,y,c,d,map_mul,pow_two] using rel d
  let u : Bˣ := ⟨x+c*y, x-c*y, by linear_combination hr, by linear_combination hr⟩
  let f : L →ₐ[K] B := {
    LaurentPolynomial.eval₂ (algebraMap K B) u with
    commutes' := fun k => LaurentPolynomial.eval₂_C _ _ k }
  let t : L := T 1
  let s : L := T (-1)
  have htt : t*s = 1 := by
    change (T 1 : L) * T (-1) = 1
    rw [← T_add, show (1 : ℤ) + -1 = 0 by omega, T_zero]
  let b : L := algebraMap K L (2 : K)⁻¹
  let e : L := algebraMap K L a⁻¹
  let j : L := algebraMap K L a
  have hb : 2*b = 1 := invtwo
  have he : j*e = 1 := invscalar a ha
  let p := b*(t+s)
  let q := b*e*(t-s)
  have hp : p^2 - algebraMap K L d * q^2 = 1 := by
    change (b*(t+s))^2 - algebraMap K L d * (b*e*(t-s))^2 = 1
    rw [mul_pow b (t+s)]
    rw [show algebraMap K L d = j^2 by simp [d,j,pow_two,map_mul]]
    calc
      b^2*(t+s)^2 - j^2*(b*e*(t-s))^2 =
          b^2*((t+s)^2 - (j*e)^2*(t-s)^2) := by ring
      _ = (2*b)^2*(t*s) := by rw [he]; ring
      _ = 1 := by rw [hb, htt]; norm_num
  let g : B →ₐ[K] L := pair d p q hp
  have ft : f t = x+c*y := by change LaurentPolynomial.eval₂ _ u (T 1) = _; simp [u]
  have fs : f s = x-c*y := by change LaurentPolynomial.eval₂ _ u (T (-1)) = _; simp [u]
  have gx : g x = p := pair_x .. 
  have gy : g y = q := pair_y ..
  have fgb : f.comp g = AlgHom.id K B := by
    have hcomp : (f.comp g).comp (mk d) = (AlgHom.id K B).comp (mk d) := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · change f (g x) = x
        rw [gx]
        simp only [p,map_mul,map_add,ft,fs,b,AlgHom.commutes]
        linear_combination x * (invtwo (K := K) (B := B))
      · change f (g y) = y
        rw [gy]
        simp only [q,map_mul,map_sub,ft,fs,b,e,AlgHom.commutes]
        calc
          _ = (2 * algebraMap K B (2 : K)⁻¹) * (c * algebraMap K B a⁻¹) * y := by ring
          _ = y := by rw [invtwo, show c * algebraMap K B a⁻¹ = 1 from invscalar a ha]; ring
    ext z
    obtain ⟨w,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (I d) z
    exact AlgHom.congr_fun hcomp w
  have gft : g (f t) = t := by
    simp only [ft,map_add,map_mul,gx,gy]
    change p + g (algebraMap K B a)*q = t
    rw [AlgHom.commutes]
    change b*(t+s)+j*(b*e*(t-s)) = t
    calc
      _ = b*(t+s)+b*(j*e)*(t-s) := by ring
      _ = t := by rw [he]; linear_combination t*hb
  have gfl : g.comp f = AlgHom.id K L := by
    apply AlgHom.coe_ringHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial K))
    apply Polynomial.ringHom_ext
    · intro k
      change g (f (Polynomial.toLaurent (Polynomial.C k))) = Polynomial.toLaurent (Polynomial.C k)
      rw [Polynomial.toLaurent_C, LaurentPolynomial.C_eq_algebraMap, AlgHom.commutes, AlgHom.commutes]
    · change g (f (Polynomial.toLaurent (Polynomial.X : Polynomial K))) = Polynomial.toLaurent Polynomial.X
      rw [Polynomial.toLaurent_X]
      exact gft
  exact ⟨AlgEquiv.ofAlgHom f g fgb gfl⟩

lemma coeff_sq {z : LaurentPolynomial K} {n : ℤ}
    (h : ∀ i ∈ z.coeff.support, i ≤ n) :
    (z^2).coeff (n+n) = z.coeff n ^ 2 := by
  simp only [pow_two]
  apply AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd
  intro a b ha hb hab
  have ha' := h a ha
  have hb' := h b hb
  exact ⟨by omega, by omega⟩

lemma poszero {d : K} (hd : ¬ IsSquare d) (p q : LaurentPolynomial K)
    (h : p^2 - LaurentPolynomial.C d*q^2 = 1) :
    ∀ i : ℤ, 0 < i → p.coeff i = 0 ∧ q.coeff i = 0 := by
  classical
  intro i hi
  by_contra hbad
  let S := p.coeff.support ∪ q.coeff.support
  have hiS : i ∈ S := by
    simp only [S, Finset.mem_union, Finsupp.mem_support_iff]
    exact not_and_or.mp hbad
  have hs : S.Nonempty := ⟨i,hiS⟩
  let n := S.max' hs
  have hn : n ∈ S := Finset.max'_mem _ _
  have hnpos : 0 < n := hi.trans_le (Finset.le_max' _ _ hiS)
  have bp : ∀ j ∈ p.coeff.support, j ≤ n := fun j hj => Finset.le_max' _ _ (Finset.mem_union_left _ hj)
  have bq : ∀ j ∈ q.coeff.support, j ≤ n := fun j hj => Finset.le_max' _ _ (Finset.mem_union_right _ hj)
  have hc := congrArg (fun z : LaurentPolynomial K => z.coeff (n+n)) h
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, ← LaurentPolynomial.single_eq_C,
    AddMonoidAlgebra.coeff_single_mul_apply, neg_zero, zero_sub, zero_add, sub_zero, coeff_sq bp, coeff_sq bq,
    AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
    show (0 : ℤ) ≠ n+n by omega, if_false] at hc
  have hq : q.coeff n = 0 := by
    by_contra hq
    apply hd
    refine ⟨p.coeff n / q.coeff n, ?_⟩
    field_simp [hq] <;> linear_combination -hc
  have hp : p.coeff n = 0 := by rw [hq] at hc; simpa using hc
  simpa [S,Finsupp.mem_support_iff,hp,hq] using hn

lemma noembed [NeZero (2 : K)] {d : K} (hd : ¬ IsSquare d)
    (f : NormOne K d →ₐ[K] LaurentPolynomial K) (hf : Function.Injective f) : False := by
  let p := f (xx d)
  let q := f (yy d)
  have h : p^2 - LaurentPolynomial.C d*q^2 = 1 := by
    have hrel := congrArg f (rel d)
    simp only [map_sub, map_mul, map_pow, map_one, AlgHom.commutes] at hrel
    rw [LaurentPolynomial.C_eq_algebraMap]
    exact hrel
  have hi : (invert p)^2 - LaurentPolynomial.C d*(invert q)^2 = 1 := by
    simpa using congrArg (invert (R := K)) h
  have hconst : p = LaurentPolynomial.C (p.coeff 0) := by
    apply LaurentPolynomial.ext
    intro i
    rcases lt_trichotomy i 0 with hn|rfl|hp
    · have hh := (poszero hd _ _ hi (-i) (by omega)).1
      simpa [hn.ne] using hh
    · simp
    · simpa [hp.ne'] using (poszero hd _ _ h i hp).1
  have hx : xx d = algebraMap K (NormOne K d) (p.coeff 0) := hf (by
    rw [AlgHom.commutes, ← LaurentPolynomial.C_eq_algebraMap]
    exact hconst)
  let F := pair d (1 : K) 0 (by simp)
  let G := pair d (-1 : K) 0 (by simp)
  have hF := congrArg F hx
  have hG := congrArg G hx
  simp [F,G] at hF hG
  have h2 : (2 : K) = 0 := by linear_combination hF - hG
  exact NeZero.ne _ h2

end OMA.P_mo_230972

open OMA.P_mo_230972

theorem OMA.solution : type_of% @OMA.S_mo_230972.main := by
  intro K _ _
  constructor
  · intro d hd hs
    obtain ⟨a,rfl⟩ := hs
    exact split a (fun h => hd (by simp [h]))
  · intro d hd
    constructor
    · rintro ⟨e⟩
      exact noembed hd e.symm.toAlgHom e.symm.injective
    · rintro ⟨e⟩
      exact noembed hd (Polynomial.toLaurentAlg.comp e.symm.toAlgHom)
        (Polynomial.toLaurent_injective.comp e.symm.injective)
