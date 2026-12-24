import OMAStatements.S_mo_254248

open AlgebraicGeometry CategoryTheory Opposite LaurentPolynomial OMA.S_mo_254248

namespace OMA.P_mo_254248

noncomputable section

variable {R : Type} [CommRing R]

def tUnit : Multiplicative ℤ →* (LaurentPolynomial R)ˣ where
  toFun n := ⟨T n.toAdd, T (-n.toAdd),
    by rw [← T_add, add_neg_cancel, T_zero],
    by rw [← T_add, neg_add_cancel, T_zero]⟩
  map_one' := Units.ext T_zero
  map_mul' _ _ := Units.ext (T_add _ _)

def cUnit : Rˣ →* (LaurentPolynomial R)ˣ :=
  Units.map C.toMonoidHom

def mon (a : Rˣ) (n : ℤ) : LaurentPolynomial R :=
  C (a : R) * T n

lemma mon_inj [Nontrivial R] {a b : Rˣ} {m n : ℤ} (h : mon a m = mon b n) :
    a = b ∧ m = n := by
  have hd := congrArg LaurentPolynomial.degree h
  simp only [mon, degree_C_mul_T m (a : R) a.ne_zero,
    degree_C_mul_T n (b : R) b.ne_zero, WithBot.coe_inj] at hd
  subst n
  refine ⟨Units.ext ?_, rfl⟩
  simpa only [mon, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    using congrArg (fun f : LaurentPolynomial R => f.coeff m) h

lemma one_mon (n : ℤ) : mon (1 : Rˣ) n = T n := by simp [mon]

lemma unit_monomial [IsDomain R] (v : (LaurentPolynomial R)ˣ) :
    ∃ (a : Rˣ) (m : ℤ), (v : LaurentPolynomial R) = mon a m := by
  obtain ⟨n, p, hp⟩ := exists_T_pow (v : LaurentPolynomial R)
  obtain ⟨l, q, hq⟩ := exists_T_pow (↑(v⁻¹) : LaurentPolynomial R)
  have hprod : p * q = Polynomial.X ^ (n + l) := by
    apply Polynomial.toLaurent_injective
    rw [map_mul, hp, hq, Polynomial.toLaurent_X_pow, Nat.cast_add, T_add, mul_mul_mul_comm,
      Units.mul_inv, one_mul]
  obtain ⟨k, _, hk⟩ := (dvd_prime_pow (Polynomial.prime_X (R := R)) (n + l)).mp
    (show p ∣ Polynomial.X ^ (n + l) from ⟨q, hprod.symm⟩)
  obtain ⟨u, hu⟩ := hk.symm
  obtain ⟨r, hr, he⟩ := Polynomial.isUnit_iff.mp u.isUnit
  obtain ⟨a, rfl⟩ := hr
  refine ⟨a, (k : ℤ) - n, ?_⟩
  have hmono : (v : LaurentPolynomial R) * T n = mon a k := by
    rw [← hp, ← hu, ← he, map_mul, Polynomial.toLaurent_X_pow, Polynomial.toLaurent_C]
    exact mul_comm _ _
  calc
    (v : LaurentPolynomial R) = (v : LaurentPolynomial R) * T n * T (-(n : ℤ)) := by
      rw [mul_T_assoc, add_neg_cancel, T_zero, mul_one]
    _ = mon a ((k : ℤ) - n) := by
      rw [hmono]
      simp only [mon, mul_T_assoc, sub_eq_add_neg]

lemma map_C' (φ : LaurentPolynomial R ≃ₐ[R] LaurentPolynomial R) (r : R) :
    φ (C r) = C r := by
  simpa only [C_eq_algebraMap] using φ.commutes r

lemma map_T_all (φ : LaurentPolynomial R ≃ₐ[R] LaurentPolynomial R)
    {a : Rˣ} {n : ℤ} (h : φ (T 1) = mon a n) (k : ℤ) :
    φ (T k) = mon (a ^ k) (n * k) := by
  let F : (LaurentPolynomial R)ˣ →* (LaurentPolynomial R)ˣ :=
    Units.map φ.toRingEquiv.toRingHom.toMonoidHom
  have H : F (tUnit (Multiplicative.ofAdd (1 : ℤ))) =
      cUnit a * tUnit (Multiplicative.ofAdd n) :=
    Units.ext h
  have ht (m : ℤ) : tUnit (R := R) (Multiplicative.ofAdd (m * k)) =
      tUnit (Multiplicative.ofAdd m) ^ k := by
    rw [Int.ofAdd_mul, map_zpow]
  have he : F (tUnit (Multiplicative.ofAdd k)) =
      cUnit (a ^ k) * tUnit (Multiplicative.ofAdd (n * k)) := by
    rw [ht n, map_zpow, ← mul_zpow, ← H, ← map_zpow, ← ht 1, one_mul]
  exact congrArg Units.val he

lemma automorphism_monomial [IsDomain R]
    (φ : LaurentPolynomial R ≃ₐ[R] LaurentPolynomial R) :
    ∃ (a : Rˣ) (n : ℤ), (n = 1 ∨ n = -1) ∧ ∀ k, φ (T k) = mon (a ^ k) (n * k) := by
  obtain ⟨a, n, ha⟩ := unit_monomial
    (Units.map φ.toRingEquiv.toRingHom.toMonoidHom (tUnit (Multiplicative.ofAdd 1)))
  obtain ⟨b, m, hb⟩ := unit_monomial
    (Units.map φ.symm.toRingEquiv.toRingHom.toMonoidHom (tUnit (Multiplicative.ofAdd 1)))
  change φ (T 1) = mon a n at ha
  change φ.symm (T 1) = mon b m at hb
  have h : mon (b * a ^ m) (n * m) = mon 1 1 := by
    have H := φ.apply_symm_apply (T 1)
    rw [hb] at H
    change φ (C (b : R) * T m) = T 1 at H
    rw [map_mul, map_C', map_T_all φ ha m] at H
    rw [one_mon]
    simpa only [mon, Units.val_mul, map_mul, mul_assoc] using H
  exact ⟨a, n, Int.eq_one_or_neg_one_of_mul_eq_one (mon_inj h).2, map_T_all φ ha⟩

lemma nonempty_inf {Y : Scheme.{0}} [IsIntegral Y] {U V : Y.Opens}
    (hu : Nonempty U) (hv : Nonempty V) : Nonempty (U ⊓ V : Y.Opens) := by
  obtain ⟨x, hx⟩ := nonempty_preirreducible_inter U.isOpen V.isOpen
    (Set.nonempty_coe_sort.mp hu) (Set.nonempty_coe_sort.mp hv)
  exact ⟨⟨x, hx⟩⟩

lemma restrict_mon {Y : Scheme.{0}} {V W : Y.Opens} (h : V ≤ W)
    (a : (sections W)ˣ) (n : ℤ) :
    restrictLaurent h (mon a n) = mon (Units.map (restrict h).toMonoidHom a) n := by
  simp only [mon, ← single_eq_C_mul_T, restrictLaurent, AddMonoidAlgebra.mapRingHom_single]
  rfl

lemma restrict_T {Y : Scheme.{0}} {V W : Y.Opens} (h : V ≤ W) (n : ℤ) :
    restrictLaurent h (T n) = T n := by
  simp only [restrictLaurent, T, AddMonoidAlgebra.mapRingHom_single, map_one]

theorem compactify {Y : Scheme.{0}} [IsIntegral Y] {I : Type}
    (A : AffineCharts Y I) (X : LaurentAtlas A) :
    ∃ E : SplitRankTwo A, IsPuncturedProjectivization X E := by
  classical
  have hI : Nonempty I := by
    let x : Y := Classical.choice inferInstance
    have hx : x ∈ (⨆ i, A.U i : Y.Opens) := by rw [A.cover]; trivial
    obtain ⟨i, _⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact ⟨i⟩
  let o : I := Classical.choice hI
  have hnormal (i j : I) (W : Y.Opens) (hi : W ≤ A.U i) (hj : W ≤ A.U j)
      (hW : Nonempty W) :
      ∃ (a : (sections W)ˣ) (n : ℤ), (n = 1 ∨ n = -1) ∧
        ∀ k, X.transition i j W hi hj (T k) = mon (a ^ k) (n * k) :=
    automorphism_monomial (X.transition i j W hi hj)
  choose a n hn hform using hnormal
  have hgen (i j : I) (W : Y.Opens) (hi : W ≤ A.U i) (hj : W ≤ A.U j)
      (hW : Nonempty W) :
      X.transition i j W hi hj (T 1) = mon (a i j W hi hj hW) (n i j W hi hj hW) := by
    simpa only [zpow_one, mul_one] using hform i j W hi hj hW 1
  have hres (i j : I) {V W : Y.Opens} (h : V ≤ W) (hi : W ≤ A.U i)
      (hj : W ≤ A.U j) (hV : Nonempty V) (hW : Nonempty W) :
      n i j W hi hj hW = n i j V (h.trans hi) (h.trans hj) hV := by
    have H := X.natural i j h hi hj (T 1)
    rw [hgen i j W hi hj hW, restrict_mon, restrict_T, hgen i j V _ _ hV] at H
    exact (mon_inj H).2
  have hcomp (i j k : I) (W : Y.Opens) (hi : W ≤ A.U i) (hj : W ≤ A.U j)
      (hk : W ≤ A.U k) (hW : Nonempty W) :
      n i j W hi hj hW * n j k W hj hk hW = n i k W hi hk hW := by
    have H := X.cocycle i j k W hi hj hk (T 1)
    rw [hgen j k W hj hk hW, hgen i k W hi hk hW] at H
    simp only [mon, map_mul, map_C', hform i j W hi hj hW] at H
    have H' : mon (a j k W hj hk hW * a i j W hi hj hW ^ n j k W hj hk hW)
        (n i j W hi hj hW * n j k W hj hk hW) =
        mon (a i k W hi hk hW) (n i k W hi hk hW) := by
      simpa only [mon, Units.val_mul, map_mul, mul_assoc] using H
    exact (mon_inj H').2
  let s (i : I) : ℤ :=
    n i o (A.U i ⊓ A.U o) inf_le_left inf_le_right (nonempty_inf (A.nonempty i) (A.nonempty o))
  have hs (i : I) : s i = 1 ∨ s i = -1 := hn i o _ _ _ _
  have hsign (i j : I) (W : Y.Opens) (hi : W ≤ A.U i) (hj : W ≤ A.U j)
      (hW : Nonempty W) : n i j W hi hj hW * s j = s i := by
    let V : Y.Opens := W ⊓ A.U o
    have hV : Nonempty V := nonempty_inf hW (A.nonempty o)
    have hVW : V ≤ W := inf_le_left
    have ho : V ≤ A.U o := inf_le_right
    have his : V ≤ A.U i ⊓ A.U o := le_inf (hVW.trans hi) ho
    have hjs : V ≤ A.U j ⊓ A.U o := le_inf (hVW.trans hj) ho
    rw [hres i j hVW hi hj hV hW]
    dsimp only [s]
    rw [hres j o hjs inf_le_left inf_le_right hV (nonempty_inf (A.nonempty j) (A.nonempty o)),
      hres i o his inf_le_left inf_le_right hV (nonempty_inf (A.nonempty i) (A.nonempty o))]
    exact hcomp i j o V (hVW.trans hi) (hVW.trans hj) ho hV
  let b (i j : I) (W : Y.Opens) (hi : W ≤ A.U i) (hj : W ≤ A.U j)
      (hW : Nonempty W) := a i j W hi hj hW ^ s j
  have hb (i j : I) (W : Y.Opens) (hi : W ≤ A.U i) (hj : W ≤ A.U j)
      (hW : Nonempty W) :
      X.transition i j W hi hj (T (s j)) = mon (b i j W hi hj hW) (s i) := by
    rw [hform i j W hi hj hW, hsign i j W hi hj hW]
  refine ⟨⟨b, ?_, ?_⟩, s, hs, ?_⟩
  · intro i j k W hi hj hk hW
    have H := X.cocycle i j k W hi hj hk (T (s k))
    rw [hb j k W hj hk hW, hb i k W hi hk hW] at H
    change X.transition i j W hi hj (C (b j k W hj hk hW : sections W) * T (s j)) = _ at H
    rw [map_mul, map_C', hb i j W hi hj hW] at H
    have H' : mon (b j k W hj hk hW * b i j W hi hj hW) (s i) =
        mon (b i k W hi hk hW) (s i) := by
      simpa only [mon, Units.val_mul, map_mul, mul_assoc] using H
    exact (mul_comm _ _).trans (mon_inj H').1
  · intro i j V W h hi hj hV hW
    have H := X.natural i j h hi hj (T (s j))
    rw [hb i j W hi hj hW, restrict_mon, restrict_T, hb i j V _ _ hV] at H
    exact (mon_inj H).1
  · intro i j W hi hj hW
    exact hb i j W hi hj hW

end

end OMA.P_mo_254248

theorem OMA.solution : type_of% @OMA.S_mo_254248.main := by
  intro Y hY hsep hcompact y hy I A X
  exact OMA.P_mo_254248.compactify A X
