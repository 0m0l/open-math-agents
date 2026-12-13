import OMAStatements.S_mo_513419

noncomputable section

namespace OMA.S_mo_513419

open MvPolynomial
open scoped nonZeroDivisors

private theorem pair_trans {A : Type*} [CommRing A] [Algebra ℚ A]
    {g j : A} (hg : Transcendental ℚ g) :
    AlgebraicIndependent ℚ ![g, j] ↔ Transcendental (Algebra.adjoin ℚ {g}) j := by
  have himg : (![g, j] : Fin 2 → A) '' ({1} : Set (Fin 2))ᶜ = {g} := by
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      fin_cases i <;> simp_all
    · rintro rfl
      exact ⟨0, by decide, rfl⟩
  rw [AlgebraicIndependent.iff_transcendental_adjoin_image (1 : Fin 2), himg]
  let : Subsingleton {i : Fin 2 // i ≠ 1} :=
    ⟨fun a b => Subtype.ext (by have ha := a.property; have hb := b.property; omega)⟩
  rw [algebraicIndependent_singleton_iff (⟨0, by decide⟩ : {i : Fin 2 // i ≠ 1})]
  exact and_iff_right hg

set_option maxHeartbeats 500000 in
private theorem specialize {A : Type*} [CommRing A] [IsDomain A] [Algebra ℚ A]
    (φ : A →ₐ[ℚ] Polynomial ℚ) {g j : A} (hg : (φ g).natDegree ≠ 0)
    (hdep : ¬ AlgebraicIndependent ℚ ![g, j]) {r : MvPolynomial (Fin 2) ℚ}
    (hr : pairEval (φ g) (φ j) r = 0) :
    pairEval g j r = 0 := by
  have he : φ.comp (Polynomial.aeval g) = Polynomial.aeval (φ g) := by ext; simp
  have hφg := Polynomial.transcendental (φ g) hg
    (mem_nonZeroDivisors_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr
      (fun h => hg (by simp [h]))))
  rw [transcendental_iff_injective, ← he] at hφg
  have hgt : Transcendental ℚ g := transcendental_iff_injective.mpr
    (fun _ _ h => hφg (congrArg φ h))
  let T := Algebra.adjoin ℚ ({g} : Set A)
  have hφT : Function.Injective (fun t : T => φ (t : A)) := by
    intro a b hab
    have hmem (t : T) : (t : A) ∈ (Polynomial.aeval (R := ℚ) g).range := by
      have hle : T ≤ (Polynomial.aeval (R := ℚ) g).range := by
        apply Algebra.adjoin_le
        rintro _ rfl
        exact ⟨Polynomial.X, by simp⟩
      exact hle t.property
    obtain ⟨p, hp⟩ := hmem a
    obtain ⟨q, hq⟩ := hmem b
    change Polynomial.aeval g p = (a : A) at hp
    change Polynomial.aeval g q = (b : A) at hq
    apply Subtype.ext
    rw [← hp, ← hq]
    apply congrArg (Polynomial.aeval g)
    apply hφg
    change φ (Polynomial.aeval g p) = φ (Polynomial.aeval g q)
    rw [hp, hq]
    exact hab
  let z := pairEval g j r
  have hz : IsAlgebraic T z := by
    apply (Subalgebra.mem_algebraicClosure T A).mp
    apply MvPolynomial.eval₂_mem
    · intro a _
      rw [IsScalarTower.algebraMap_apply ℚ T A]
      exact isAlgebraic_algebraMap _
    · intro i
      fin_cases i
      · exact isAlgebraic_algebraMap (⟨g, Algebra.subset_adjoin (by simp)⟩ : T)
      · change IsAlgebraic T j
        by_contra h
        exact hdep ((pair_trans hgt).mpr h)
  by_contra hne
  obtain ⟨t, ht, hdiv⟩ := hz.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hne)
  have heval : φ.comp (pairEval g j) = pairEval (φ g) (φ j) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [pairEval, AlgHom.comp_apply]
  have hzero : φ z = 0 := by
    change (φ.comp (pairEval g j)) r = 0
    rwa [heval]
  have hzt := map_dvd φ.toRingHom hdiv
  change φ z ∣ φ (t : A) at hzt
  rw [hzero, zero_dvd_iff] at hzt
  exact ht (hφT (by simpa using hzt))

private theorem line_exists {n : ℕ} {g : QPoly n} (hg : 0 < g.totalDegree) :
    ∃ φ : QPoly n →ₐ[ℚ] Polynomial ℚ, (φ g).natDegree ≠ 0 := by
  have h : ∃ y : Fin n → ℚ, eval y g ≠ eval 0 g := by
    by_contra! hc
    have he : g = C (eval 0 g) := MvPolynomial.funext fun y => by
      simpa only [eval_C] using hc y
    exact (Nat.ne_of_gt hg) (he ▸ totalDegree_C _)
  obtain ⟨y, hy⟩ := h
  let φ : QPoly n →ₐ[ℚ] Polynomial ℚ :=
    MvPolynomial.aeval fun i => Polynomial.C (y i) * Polynomial.X
  refine ⟨φ, fun hd => hy ?_⟩
  have hev (x : ℚ) : (φ g).eval x = eval (fun i => y i * x) g := by
    change Polynomial.eval x (MvPolynomial.aeval _ g) = _
    rw [MvPolynomial.aeval_def, MvPolynomial.polynomial_eval_eval₂]
    have he : (Polynomial.evalRingHom x).comp Polynomial.C = RingHom.id ℚ := by
      ext a
      simp
    simp [he, MvPolynomial.eval₂_id]
  have h0 := hev 0
  have h1 := hev 1
  rw [Polynomial.eq_C_of_natDegree_eq_zero hd] at h0 h1
  simp at h0 h1
  simpa using h1.symm.trans h0

private theorem univariate_relation (g j : Polynomial ℚ) :
    ∃ r : MvPolynomial (Fin 2) ℚ, r ≠ 0 ∧ pairEval g j r = 0 := by
  have h : ¬ AlgebraicIndependent ℚ ![g, j] := by
    intro hi
    have hc := hi.cardinalMk_le_trdeg
    norm_num [Polynomial.trdeg_of_isDomain, Cardinal.mk_fin] at hc
  rw [algebraicIndependent_iff] at h
  push Not at h
  obtain ⟨r, hr, hn⟩ := h
  exact ⟨r, hn, hr⟩

private theorem length_bound {n : ℕ} {B : Fin n → ℕ} (hB : ∀ i, 1 ≤ B i)
    (J : ZPoly n) (a : Exp n) : (coeff a J).natAbs ^ 2 ≤ len B J := by
  classical
  by_cases ha : a ∈ J.support
  · have hp : 0 < a.prod (fun i k => B i ^ k) := Finset.prod_pos fun i _ =>
      pow_pos (hB i) _
    apply le_trans _ (Finset.single_le_sum (f := fun a =>
      ((coeff a J).natAbs * a.prod (fun i k => B i ^ k)) ^ 2) (fun _ _ => Nat.zero_le _) ha)
    apply Nat.pow_le_pow_left
    exact Nat.le_mul_of_pos_right _ hp
  · simp [notMem_support_iff.mp ha]

private theorem support_bound {n m N : ℕ} {G : ZPoly n} {S : Finset (Shift n m)}
    {J : ZPoly n} (h : J ∈ Lattice N G S) : J.support ⊆ columns N G S := by
  classical
  intro a ha
  by_contra hcol
  apply (mem_support_iff.mp ha)
  refine Submodule.span_induction (p := fun p _ => coeff a p = 0) ?_ ?_ ?_ ?_ h
  · rintro p (hp | ⟨s, hs, rfl⟩)
    · have hne : a ≠ 0 := fun h => hcol (by simp [columns, h])
      rcases Set.mem_singleton_iff.mp hp with rfl
      rw [coeff_C, if_neg hne.symm]
    · exact notMem_support_iff.mp (fun h => hcol (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨s, hs, h⟩)))
  · simp
  · intro p q _ _ hp hq
    simp [hp, hq]
  · intro t p _ hp
    rw [coeff_smul, hp, smul_zero]

private theorem box_finite {n : ℕ} (I : Finset (Exp n)) (M : ℕ) : (Box I M).Finite := by
  classical
  let f : Box I M → (I → Set.Icc (-(M : ℤ)) (M : ℤ)) := fun p i =>
    ⟨coeff i p.val, by
      have h := p.property.2 i.val
      constructor <;> omega⟩
  have hf : Function.Injective f := by
    intro p q h
    apply Subtype.ext
    ext a
    by_cases ha : a ∈ I
    · exact congrArg Subtype.val (congrFun h ⟨a, ha⟩)
    · rw [notMem_support_iff.mp (fun hm => ha (p.property.1 hm)),
        notMem_support_iff.mp (fun hm => ha (q.property.1 hm))]
  let : Finite (Box I M) := Finite.of_injective f hf
  exact Set.toFinite _

private theorem axis_coeff {R : Type*} [CommRing R] {n : ℕ} (i : Fin n)
    (p : MvPolynomial (Fin n) R) (d : ℕ) :
    (restrictAxis i p).coeff d = coeff (Finsupp.single i d) p := by
  classical
  unfold restrictAxis
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, coeff_uniqueAlgEquiv, coeff_killCompl,
    Finsupp.mapDomain_single]

set_option maxHeartbeats 500000 in
private theorem axis_dvd {n m N q : ℕ} {G : ZPoly n} {S : Finset (Shift n m)}
    (hm : 0 < m) (hqN : q ∣ N) (i : Fin n)
    (hg : Polynomial.C (q : ℤ) ∣ restrictAxis i G)
    {J : ZPoly n} (hJ : J ∈ Lattice N G S) :
    Polynomial.C (q : ℤ) ∣ restrictAxis i J := by
  have hq : Polynomial.C (q : ℤ) ∣ Polynomial.C (N : ℤ) := by
    apply map_dvd Polynomial.C
    exact_mod_cast hqN
  have hpow (e : ℕ) (he : e ≠ 0) :
      Polynomial.C (q : ℤ) ∣ restrictAxis i (C ((N : ℤ) ^ e) : ZPoly n) := by
    simpa [map_pow] using dvd_trans hq (dvd_pow_self (Polynomial.C (N : ℤ)) he)
  refine Submodule.span_induction (p := fun J _ => Polynomial.C (q : ℤ) ∣ restrictAxis i J)
    ?_ (by simp) ?_ ?_ hJ
  · rintro p (hp | ⟨s, _, rfl⟩)
    · rcases Set.mem_singleton_iff.mp hp with rfl
      exact hpow m hm.ne'
    · by_cases hs : s.1.val = 0
      · simpa only [row, hs, Nat.sub_zero, pow_zero, mul_one, map_mul] using
          dvd_mul_of_dvd_left (hpow m hm.ne') (restrictAxis i (monomial s.2 1))
      · simp only [row, map_mul, map_pow]
        exact dvd_mul_of_dvd_right (dvd_trans hg (dvd_pow_self _ hs)) _
  · intro p r _ _ hp hr
    simpa using dvd_add hp hr
  · intro t p _ hp
    rw [map_zsmul]
    rcases hp with ⟨v, hv⟩
    exact ⟨t • v, by rw [hv, mul_smul_comm]⟩

private theorem axis_certificate {n m N q : ℕ} {G : ZPoly n}
    {S : Finset (Shift n m)} {B : Fin n → ℕ} (i : Fin n) (W : ZPoly n) (k : ℝ)
    (hm : 0 < m) (_hq : 0 < q) (hqN : q ∣ N) (hB : ∀ j, 1 ≤ B j)
    (hg : (restrictAxis (R := ℚ) i (overQ G)).natDegree ≠ 0)
    (hdvd : Polynomial.C (q : ℤ) ∣ restrictAxis i G) (hW : W ∈ Lattice N G S)
    (hn : W ≠ 0) (hb : k * len B W < (q : ℝ) ^ 2)
    (J : ZPoly n) (hJ : Allowed (Lattice N G S) B k J) : Independent G J := by
  obtain ⟨U, hU⟩ := axis_dvd hm hqN i hdvd hJ.1
  have hlt := (hJ.2.2 W hW hn).trans_lt hb
  have hzero (d : ℕ) : coeff (Finsupp.single i d) J = 0 := by
    have he := congrArg (fun p : Polynomial ℤ => p.coeff d) hU
    rw [axis_coeff, Polynomial.coeff_C_mul] at he
    by_contra hne
    have hU' : U.coeff d ≠ 0 := fun h => hne (by simp [he, h])
    have hlo : q ≤ (coeff (Finsupp.single i d) J).natAbs := by
      rw [he, Int.natAbs_mul]
      simp only [Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hU')
    have hs := (Nat.pow_le_pow_left hlo 2).trans (length_bound hB J (Finsupp.single i d))
    exact (not_lt_of_ge (by exact_mod_cast hs : (q : ℝ) ^ 2 ≤ len B J)) hlt
  have hproj : restrictAxis i (overQ J) = 0 := by
    ext d
    simp [axis_coeff, overQ, coeff_map, hzero]
  by_contra hdep
  have he : pairEval (restrictAxis i (overQ G)) (restrictAxis i (overQ J))
      (X (1 : Fin 2)) = 0 := by simp [pairEval, hproj]
  have hz := specialize (restrictAxis i) hg hdep he
  have hj : overQ J = 0 := by simpa [pairEval] using hz
  apply hJ.2.1
  exact (MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective)
    (by simpa [overQ] using hj)

set_option maxHeartbeats 500000 in
private theorem classification :
    ∀ (n m N : ℕ) (G : ZPoly n) (S : Finset (Shift n m)) (B : Fin n → ℕ),
      1 ≤ N → (∀ i, 1 ≤ B i) → 0 < (overQ G).totalDegree →
      ∃ φ : QPoly n →ₐ[ℚ] Polynomial ℚ, (φ (overQ G)).natDegree ≠ 0 ∧
      ∃ rel : ZPoly n → MvPolynomial (Fin 2) ℚ,
        (∀ J, rel J ≠ 0 ∧ pairEval (φ (overQ G)) (φ (overQ J)) (rel J) = 0 ∧
          (pairEval (overQ G) (overQ J) (rel J) = 0 ↔ ¬ Independent G J)) ∧
        (Box (columns N G S) (N ^ m)).Finite ∧
        ∃ best dep : ℕ,
          let Cands := {J ∈ Box (columns N G S) (N ^ m) |
            J ∈ Lattice N G S ∧ J ≠ 0}
          0 < best ∧
          IsLeast (len B '' Cands) best ∧
          IsLeast (len B '' {J ∈ Cands | pairEval (overQ G) (overQ J) (rel J) = 0}) dep ∧
          (∃ J, len B J = best ∧ Allowed (Lattice N G S) B 1 J) ∧
          ∀ k : ℝ, 1 ≤ k →
            ((∀ J, Allowed (Lattice N G S) B k J → Independent G J) ↔
            k * (best : ℝ) < dep) := by
  classical
  intro n m N G S B hN hB hG
  obtain ⟨φ, hφ⟩ := line_exists hG
  choose rel hr hrel using fun J : ZPoly n => univariate_relation (φ (overQ G)) (φ (overQ J))
  have htest (J : ZPoly n) : pairEval (overQ G) (overQ J) (rel J) = 0 ↔ ¬ Independent G J := by
    refine ⟨fun h hi => hr J (hi.eq_zero_of_aeval_eq_zero _ h), fun h => ?_⟩
    exact specialize φ hφ h (hrel J)
  let p0 : ZPoly n := C ((N : ℤ) ^ m)
  have hp0 : p0 ∈ Lattice N G S := Submodule.subset_span (Or.inl rfl)
  have hNz : (N : ℤ) ^ m ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : N ≠ 0))
  have hn0 : p0 ≠ 0 := fun h => hNz (C_injective (Fin n) ℤ (h.trans C_0.symm))
  have hl0 : len B p0 = (N ^ m) ^ 2 := by
    rw [len, show p0 = C ((N : ℤ) ^ m) from rfl, support_C, if_neg hNz]
    simp only [Finset.sum_singleton, coeff_C, if_true, Finsupp.prod_zero_index, mul_one,
      Int.natAbs_pow, Int.natAbs_natCast]
  let Cands := {J ∈ Box (columns N G S) (N ^ m) | J ∈ Lattice N G S ∧ J ≠ 0}
  have hbox {J : ZPoly n} (hJ : J ∈ Lattice N G S) (hn : J ≠ 0)
      (hl : len B J ≤ (N ^ m) ^ 2) : J ∈ Cands := by
    refine ⟨⟨support_bound hJ, fun a => ?_⟩, hJ, hn⟩
    have h := (length_bound hB J a).trans hl
    by_contra! hc
    exact (not_lt_of_ge h) (Nat.pow_lt_pow_left hc (by decide))
  have h0 : p0 ∈ Cands := hbox hp0 hn0 hl0.le
  have hd0 : ¬ Independent G p0 := by
    intro h
    have ht := h.transcendental (1 : Fin 2)
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at ht
    apply ht
    simpa [p0, overQ] using
      (isAlgebraic_algebraMap (R := ℚ) (A := QPoly n) (((N : ℤ) ^ m : ℤ) : ℚ))
  let Ds := {J ∈ Cands | pairEval (overQ G) (overQ J) (rel J) = 0}
  have hd0' : p0 ∈ Ds := ⟨h0, (htest _).mpr hd0⟩
  obtain ⟨best, hb⟩ := wellFounded_lt.has_min (len B '' Cands) ⟨_, p0, h0, rfl⟩
  obtain ⟨dep, hd⟩ := wellFounded_lt.has_min (len B '' Ds) ⟨_, p0, hd0', rfl⟩
  have hb' : IsLeast (len B '' Cands) best := ⟨hb.1, fun _ h => le_of_not_gt (hb.2 _ h)⟩
  have hd' : IsLeast (len B '' Ds) dep := ⟨hd.1, fun _ h => le_of_not_gt (hd.2 _ h)⟩
  obtain ⟨Jb, hJb, rfl⟩ := hb'.1
  obtain ⟨Jd, hJd, rfl⟩ := hd'.1
  have hpos : 0 < len B Jb := by
    obtain ⟨a, ha⟩ : Jb.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr fun he => hJb.2.2 (support_eq_empty.mp he)
    have h := Int.natAbs_pos.mpr (mem_support_iff.mp ha)
    exact lt_of_lt_of_le (pow_pos h _) (length_bound hB Jb a)
  have hmin (J : ZPoly n) (hJ : J ∈ Lattice N G S) (hn : J ≠ 0) : len B Jb ≤ len B J := by
    by_cases hl : len B J ≤ (N ^ m) ^ 2
    · exact hb'.2 ⟨J, hbox hJ hn hl, rfl⟩
    · exact (hb'.2 ⟨p0, h0, hl0⟩).trans (by omega)
  have hdmin (J : ZPoly n) (hJ : J ∈ Lattice N G S) (hn : J ≠ 0)
      (hdep : ¬ Independent G J) : len B Jd ≤ len B J := by
    by_cases hl : len B J ≤ (N ^ m) ^ 2
    · exact hd'.2 ⟨J, ⟨hbox hJ hn hl, (htest _).mpr hdep⟩, rfl⟩
    · exact (hd'.2 ⟨p0, hd0', hl0⟩).trans (by omega)
  have hw : Allowed (Lattice N G S) B 1 Jb := by
    refine ⟨hJb.2.1, hJb.2.2, fun J hJ hn => ?_⟩
    rw [one_mul]
    exact_mod_cast hmin J hJ hn
  refine ⟨φ, hφ, rel, fun J => ⟨hr J, hrel J, htest J⟩, box_finite _ _, _, _, hpos, hb', hd',
    ⟨Jb, rfl, hw⟩, ?_⟩
  intro k hk
  constructor
  · intro h
    by_contra! hbad
    apply (htest _).mp hJd.2
    apply h Jd
    refine ⟨hJd.1.2.1, hJd.1.2.2, fun J hJ hn => hbad.trans ?_⟩
    gcongr
    exact_mod_cast hmin J hJ hn
  · intro h J hJ
    by_contra hi
    have ha := hJ.2.2 Jb hJb.2.1 hJb.2.2
    have hb : (len B Jd : ℝ) ≤ len B J := by exact_mod_cast hdmin J hJ.1 hJ.2.1 hi
    linarith

private abbrev Xexp : Exp 2 := Finsupp.single 0 1
private abbrev Yexp : Exp 2 := Finsupp.single 1 1

private theorem exp_ne : Xexp ≠ Yexp := by
  intro h
  have := congrArg (fun a : Exp 2 => a 0) h
  norm_num [Finsupp.single_apply] at this

private theorem ex_coeff (a : Exp 2) :
    coeff a exampleGenerator = (if Xexp = a then 2 else 0) +
      (if Yexp = a then 1 else 0) := by
  rw [exampleGenerator, coeff_add, coeff_C_mul, coeff_X, coeff_X]
  split_ifs <;> norm_num

private theorem ex_norm (B : Fin 2 → ℕ) :
    len B exampleGenerator = (2 * B 0) ^ 2 + (B 1) ^ 2 := by
  classical
  have hs : exampleGenerator.support = {Xexp, Yexp} := by
    ext a
    rw [mem_support_iff, ex_coeff]
    by_cases hx : Xexp = a <;> by_cases hy : Yexp = a <;>
      simp_all [eq_comm (a := a)]
  rw [len, hs, Finset.sum_insert (by simpa using exp_ne)]
  simp [ex_coeff, exp_ne, exp_ne.symm, Finsupp.prod_single_index]

private theorem ex_mem {N : ℕ} {S : Finset (Shift 2 1)}
    (h : ((1, 0) : Shift 2 1) ∈ S) : exampleGenerator ∈ Lattice N exampleGenerator S := by
  have hh : row N exampleGenerator ((1, 0) : Shift 2 1) ∈ Lattice N exampleGenerator S :=
    Submodule.subset_span (Or.inr (Set.mem_image_of_mem _ h))
  simpa [row, monomial_zero'] using hh

private theorem ex_eval_div (N : ℕ) (x : Fin 2 → ℤ) (hx : eval x exampleGenerator = 0)
    {S : Finset (Shift 2 1)} {J : ZPoly 2} (hJ : J ∈ Lattice N exampleGenerator S) :
    (N : ℤ) ∣ eval x J := by
  refine Submodule.span_induction (p := fun P _ => (N : ℤ) ∣ eval x P)
    ?_ (by simp) ?_ ?_ hJ
  · rintro P (hp | ⟨s, _, rfl⟩)
    · rcases Set.mem_singleton_iff.mp hp with rfl
      simp
    · have h : s.1.val = 0 ∨ s.1.val = 1 := by omega
      rcases h with h | h <;> simp [row, h, hx, dvd_mul_right]
  · intro p q _ _ hp hq
    simpa using dvd_add hp hq
  · intro t p _ hp
    rw [map_zsmul, zsmul_eq_mul]
    exact dvd_mul_of_dvd_right hp _

set_option maxHeartbeats 500000 in
private theorem ex_short {S : Finset (Shift 2 1)} (hS : ((1, 0) : Shift 2 1) ∈ S) :
    Allowed (Lattice 101 exampleGenerator S) (fun _ => 3) 1 exampleGenerator := by
  classical
  have hG : exampleGenerator ≠ 0 := fun h => by
    have := congrArg (coeff Xexp) h
    norm_num [ex_coeff, exp_ne.symm] at this
  refine ⟨ex_mem hS, hG, fun J hJ hn => ?_⟩
  simp only [one_mul, ex_norm]
  norm_num
  suffices 45 ≤ len (fun _ => 3) J by exact_mod_cast this
  by_contra! h
  have ht (a : Exp 2) : (coeff a J).natAbs ^ 2 ≤ len (fun _ => 3) J :=
    length_bound (by norm_num) J a
  have hb (a : Exp 2) : -7 < coeff a J ∧ coeff a J < 7 := by
    have hs : (coeff a J).natAbs < 7 := by
      by_contra! h7
      have := Nat.pow_le_pow_left h7 2
      have := ht a
      omega
    omega
  have hs : J.support ⊆ {0, Xexp, Yexp} := by
    intro a ha
    have hw : a.prod (fun (_ : Fin 2) k => (3 : ℕ) ^ k) = 3 ^ (a 0 + a 1) := by
      rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, pow_add]
    have ht' : ((coeff a J).natAbs * 3 ^ (a 0 + a 1)) ^ 2 ≤ len (fun _ => 3) J := by
      rw [← hw]
      exact Finset.single_le_sum (f := fun a =>
        ((coeff a J).natAbs * a.prod (fun (_ : Fin 2) k => (3 : ℕ) ^ k)) ^ 2)
        (fun _ _ => Nat.zero_le _) ha
    have hd : a 0 + a 1 < 2 := by
      by_contra! hd
      have hh : 9 ≤ (coeff a J).natAbs * 3 ^ (a 0 + a 1) := by
        have h9 : 9 ≤ 3 ^ (a 0 + a 1) :=
          Nat.pow_le_pow_right (show 0 < (3 : ℕ) by decide) hd
        exact h9.trans (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr (mem_support_iff.mp ha)))
      have := Nat.pow_le_pow_left hh 2
      omega
    have he : a = 0 ∨ a = Xexp ∨ a = Yexp := by
      have hv : (a 0 = 0 ∧ a 1 = 0) ∨ (a 0 = 1 ∧ a 1 = 0) ∨ (a 0 = 0 ∧ a 1 = 1) := by
        omega
      rcases hv with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact Or.inl (by ext i; fin_cases i <;> assumption)
      · exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1]))
      · exact Or.inr (Or.inr (by ext i; fin_cases i <;> simp [h0, h1]))
    simpa using he
  have hc : coeff 0 J = 0 := by
    have hdiv := ex_eval_div 101 (0 : Fin 2 → ℤ) (by simp [exampleGenerator]) hJ
    simp at hdiv
    change (101 : ℤ) ∣ coeff 0 J at hdiv
    have := hb 0
    omega
  have hdecomp : J = C (coeff Xexp J) * X 0 + C (coeff Yexp J) * X 1 := by
    ext a
    rw [coeff_add, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X]
    split_ifs with hx hy hy
    · exact (exp_ne (hx.trans hy.symm)).elim
    · subst a; ring
    · subst a; ring
    · simp only [mul_zero, add_zero]
      by_contra hne
      have hm := hs (mem_support_iff.mpr hne)
      have hh : a = 0 := by simpa [Ne.symm hx, Ne.symm hy] using hm
      exact hne (hh ▸ hc)
  have hr : coeff Xexp J = 2 * coeff Yexp J := by
    have hdiv := ex_eval_div 101 ![1, -2] (by norm_num [exampleGenerator]) hJ
    rw [hdecomp] at hdiv
    norm_num at hdiv
    have := hb Xexp
    have := hb Yexp
    omega
  have hy : coeff Yexp J ≠ 0 := fun he => hn (by rw [hdecomp, hr, he]; simp)
  have hx : coeff Xexp J ≠ 0 := by rw [hr]; exact mul_ne_zero (by norm_num) hy
  have hmemx := mem_support_iff.mpr hx
  have hmemy := mem_support_iff.mpr hy
  have hh : {Xexp, Yexp} ⊆ J.support := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hmemx
    · rwa [Finset.mem_singleton.mp ha]
  have hlo := Finset.sum_le_sum_of_subset hh (f := fun a =>
    ((coeff a J).natAbs * a.prod (fun (_ : Fin 2) k => (3 : ℕ) ^ k)) ^ 2)
  rw [Finset.sum_insert (by simpa using exp_ne), Finset.sum_singleton] at hlo
  simp only [Finsupp.prod_single_index, pow_zero, pow_one, hr, Int.natAbs_mul] at hlo
  have hpos := Int.natAbs_pos.mpr hy
  change _ ≤ len (fun _ => 3) J at hlo
  norm_num at hlo
  nlinarith [Nat.pow_le_pow_left hpos 2]

private theorem ex_irreducible : Irreducible exampleGenerator := by
  let f : ZPoly 2 →ₐ[ℤ] ZPoly 2 := aeval ![exampleGenerator, X 0]
  let g : ZPoly 2 →ₐ[ℤ] ZPoly 2 := aeval ![X 1, X 0 - C 2 * X 1]
  have h₁ : g.comp f = AlgHom.id ℤ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [f, g, exampleGenerator, AlgHom.comp_apply, bind₁_X_right, map_ofNat]
  have h₂ : f.comp g = AlgHom.id ℤ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [f, g, exampleGenerator, AlgHom.comp_apply, bind₁_X_right, map_ofNat]
  let e : ZPoly 2 ≃ₐ[ℤ] ZPoly 2 :=
    { f with invFun := g, left_inv := DFunLike.congr_fun h₁, right_inv := DFunLike.congr_fun h₂ }
  have hx : Irreducible (X 0 : ZPoly 2) := by
    apply (MulEquiv.irreducible_iff (finSuccEquiv ℤ 1)).1
    rw [finSuccEquiv_X_zero]
    exact Polynomial.irreducible_X
  have hh := hx.map e
  change Irreducible (f (X 0)) at hh
  simpa [f] using hh

set_option maxHeartbeats 500000 in
private theorem example_family :
    Irreducible exampleGenerator ∧ coeff Xexp exampleGenerator = 2 ∧
      ∀ S : Finset (Shift 2 1),
        ((1, 0) : Shift 2 1) ∈ S → ((0, Xexp) : Shift 2 1) ∈ S →
        (Allowed (Lattice 101 exampleGenerator S) (fun _ => 3) 1 exampleGenerator ∧
          ¬ Independent exampleGenerator exampleGenerator) ∧
        (∀ J, Allowed (Lattice 2 exampleGenerator S) ![2, 1] 2 J →
          Independent exampleGenerator J) ∧
        (Allowed (Lattice 2 exampleGenerator S) ![2, 1] 17 exampleGenerator ∧
          ¬ Independent exampleGenerator exampleGenerator) := by
  refine ⟨ex_irreducible, by norm_num [ex_coeff, exp_ne.symm], fun S hG hX => ?_⟩
  have hdep : ¬ Independent exampleGenerator exampleGenerator :=
    fun h => (by decide : (0 : Fin 2) ≠ 1) (h.injective (by rfl))
  have hg : exampleGenerator ∈ Lattice 2 exampleGenerator S := ex_mem hG
  have hx : C 2 * X 0 ∈ Lattice 2 exampleGenerator S := by
    have hh : row 2 exampleGenerator ((0, Xexp) : Shift 2 1) ∈
        Lattice 2 exampleGenerator S :=
      Submodule.subset_span (Or.inr (Set.mem_image_of_mem _ hX))
    simpa [row, show monomial Xexp (1 : ℤ) = X 0 from rfl] using hh
  have hy : X 1 ∈ Lattice 2 exampleGenerator S := by
    convert Submodule.sub_mem _ hg hx using 1
    unfold exampleGenerator
    ring
  have ha : (∀ i : Fin 2, 1 ≤ (![2, 1] : Fin 2 → ℕ) i) := by intro i; fin_cases i <;> decide
  have he : ∀ (R : Type) [CommRing R] (a : R),
      restrictAxis (R := R) (0 : Fin 2) (C a * X 0 + X 1) = Polynomial.C a * Polynomial.X := by
    intro R _ a
    have h₀ : restrictAxis (R := R) (0 : Fin 2) (X 0) = Polynomial.X := by
      ext d
      rw [axis_coeff, coeff_X, Polynomial.coeff_X]
      have hh : Finsupp.single (0 : Fin 2) 1 = Finsupp.single 0 d ↔ 1 = d :=
        ⟨fun h => by simpa using congrArg (fun a : Exp 2 => a 0) h, fun h => by subst d; rfl⟩
      simp only [hh]
    have h₁ : restrictAxis (R := R) (0 : Fin 2) (X 1) = 0 := by
      ext d
      rw [axis_coeff, coeff_X, Polynomial.coeff_zero, if_neg]
      intro h
      have := congrArg (fun a : Exp 2 => a 1) h
      norm_num [Finsupp.single_apply] at this
    simp [h₀, h₁, algHom_C]
  have hq : (restrictAxis (R := ℚ) (0 : Fin 2) (overQ exampleGenerator)).natDegree ≠ 0 := by
    have hr : overQ exampleGenerator = C (2 : ℚ) * X 0 + X 1 := by
      simp [overQ, exampleGenerator, map_ofNat]
    rw [hr, he, Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X]
    decide
  have hW : len ![2, 1] (X (1 : Fin 2) : ZPoly 2) = 1 := by
    simp [len, support_X, coeff_X]
  refine ⟨⟨ex_short hG, hdep⟩, ?_, ⟨?_, hdep⟩⟩
  · apply axis_certificate (q := 2) 0 (X 1) 2 (by decide) (by decide) (dvd_refl _) ha hq
    · exact ⟨Polynomial.X, he _ _⟩
    · exact hy
    · exact X_ne_zero _
    · rw [hW]; norm_num
  · refine ⟨hg, ?_, fun J _ hn => ?_⟩
    · intro h
      have := congrArg (coeff Xexp) h
      norm_num [ex_coeff, exp_ne.symm] at this
    · obtain ⟨a, ha'⟩ : J.support.Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr fun h => hn (support_eq_empty.mp h)
      have hpos : 0 < len ![2, 1] J :=
        (pow_pos (Int.natAbs_pos.mpr (mem_support_iff.mp ha')) 2).trans_le (length_bound ha J a)
      have hle : (1 : ℝ) ≤ len ![2, 1] J := by exact_mod_cast hpos
      rw [ex_norm]
      norm_num
      linarith

end OMA.S_mo_513419

open OMA.S_mo_513419

theorem OMA.solution : type_of% @OMA.S_mo_513419.main := by
  exact ⟨classification, fun _ _ _ _ _ _ _ => axis_certificate, example_family⟩
