import OMAStatements.S_mo_325090

open OMA.S_mo_325090

namespace OMA.P_mo_325090

def reducePair (v : ℤ × ℤ) : ZMod 2 × ZMod 2 :=
  ((v.1 : ZMod 2), (v.2 : ZMod 2))

def residual (x : CuspRep) : ZMod 2 × ZMod 2 :=
  reducePair x.val

lemma residual_ne_zero (x : CuspRep) : residual x ≠ 0 := by
  intro hx
  obtain ⟨u, v, h⟩ := x.property
  have hcast := congrArg (fun t : ℤ => (t : ZMod 2)) h
  simp only [Int.cast_add, Int.cast_mul, Int.cast_one] at hcast
  change (u : ZMod 2) * (residual x).1 + (v : ZMod 2) * (residual x).2 = 1 at hcast
  rw [hx] at hcast
  simp at hcast

lemma binary_vector_unique :
    ∀ a b c d : ZMod 2, (a, b) ≠ (0, 0) → (c, d) ≠ (0, 0) →
      a * d = b * c → (a, b) = (c, d) := by
  decide

lemma residual_eq {x y : CuspRep} (h : sameCusp x y) : residual x = residual y := by
  change x.val.1 * y.val.2 = x.val.2 * y.val.1 at h
  have hcast := congrArg (fun t : ℤ => (t : ZMod 2)) h
  simp only [Int.cast_mul] at hcast
  exact binary_vector_unique _ _ _ _ (residual_ne_zero x) (residual_ne_zero y) hcast

def symbol (x y : CuspRep) : ZMod 2 × ZMod 2 :=
  residual x - residual y

lemma symbol_isSymbol : IsSymbol symbol where
  respectsCusp x x' y y' hx hy := by
    simp only [symbol, residual_eq hx, residual_eq hy]
  triangle x y z := by
    exact sub_add_sub_cancel (residual x) (residual y) (residual z)
  equivariant a b c d h x y := by
    apply Prod.ext <;>
      simp only [symbol, residual, reducePair, transformCusp, transform, Prod.fst_sub,
        Prod.snd_sub, Int.cast_add, Int.cast_mul] <;> ring

lemma transform_smul {R : Type} [CommRing R] (a b c d r : R) (x : R × R) :
    transform a b c d (r • x) = r • transform a b c d x := by
  apply Prod.ext <;> simp [transform, smul_eq_mul] <;> ring

lemma transform_sub {R : Type} [CommRing R] (a b c d : R) (x y : R × R) :
    transform a b c d (x - y) = transform a b c d x - transform a b c d y := by
  apply Prod.ext <;> simp [transform] <;> ring

lemma adjugate_transform (a b c d : ℤ) (x : ℤ × ℤ) :
    transform d (-b) (-c) a (transform a b c d x) = (a * d - b * c) • x := by
  apply Prod.ext <;> simp [transform] <;> ring

lemma reduce_smul (r : ℤ) (x : ℤ × ℤ) :
    reducePair (r • x) = (r : ZMod 2) • reducePair x := by
  apply Prod.ext <;> simp [reducePair, smul_eq_mul]

lemma reduce_transform (a b c d : ℤ) (x : ℤ × ℤ) :
    reducePair (transform a b c d x) =
      transform (a : ZMod 2) (b : ZMod 2) (c : ZMod 2) (d : ZMod 2) (reducePair x) := by
  apply Prod.ext <;> simp [transform, reducePair]

lemma scale_image (a b c d : ℤ) (h : a * d - b * c ≠ 0) (x : CuspRep) :
    let v := transform a b c d x.val
    (Int.gcd v.1 v.2 : ℤ) • (imageCusp a b c d h x).val = v := by
  dsimp only
  apply Prod.ext
  · rw [Prod.smul_fst, smul_eq_mul]
    exact Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)
  · rw [Prod.smul_snd, smul_eq_mul]
    exact Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)

def heckeValue (a b c d : ℤ) (h : a * d - b * c ≠ 0) (x : CuspRep) :
    ZMod 2 × ZMod 2 :=
  transform (d : ZMod 2) (-(b : ZMod 2)) (-(c : ZMod 2)) (a : ZMod 2)
    (residual (imageCusp a b c d h x))

lemma binary_one : ∀ t : ZMod 2, t ≠ 0 → t = 1 := by decide

lemma heckeValue_eq (p : ℕ) (hp : p.Prime) (a b c d : ℤ)
    (hd : a * d - b * c = (p : ℤ)) (h : a * d - b * c ≠ 0) (x : CuspRep) :
    heckeValue a b c d h x =
      if transform (a : ZMod 2) (b : ZMod 2) (c : ZMod 2) (d : ZMod 2)
          (residual x) = 0 then residual x else (p : ZMod 2) • residual x := by
  let v := transform a b c d x.val
  let g := Int.gcd v.1 v.2
  let w := (imageCusp a b c d h x).val
  have hv : (g : ℤ) • w = v := scale_image a b c d h x
  have hback : (g : ℤ) • transform d (-b) (-c) a w = (p : ℤ) • x.val := by
    rw [← transform_smul, hv, show v = transform a b c d x.val from rfl,
      adjugate_transform, hd]
  have hg : g ∣ p := by
    apply Int.gcd_dvd_iff.mpr
    obtain ⟨u, t, hut⟩ := x.property
    refine ⟨u * d - t * c, t * a - u * b, ?_⟩
    calc
      (p : ℤ) = (u * x.val.1 + t * x.val.2) * (a * d - b * c) := by rw [hut, hd, one_mul]
      _ = _ := by dsimp [v, transform]; ring
  have hred := congrArg reducePair hv
  rw [reduce_smul, show v = transform a b c d x.val from rfl, reduce_transform] at hred
  change (g : ZMod 2) • residual (imageCusp a b c d h x) = _ at hred
  change _ = transform _ _ _ _ (residual x) at hred
  rcases (Nat.dvd_prime hp).mp hg with hg1 | hgp
  · rw [hg1, Nat.cast_one, one_smul] at hred
    rw [← hred, if_neg (residual_ne_zero _)]
    have hz := congrArg reducePair hback
    simpa only [reduce_smul, reduce_transform, Int.cast_neg, Int.cast_natCast, hg1,
      Nat.cast_one, one_smul, residual, w, heckeValue] using hz
  · have hcancel : transform d (-b) (-c) a w = x.val := by
      rw [hgp] at hback
      apply Prod.ext
      · exact mul_left_cancel₀ (by exact_mod_cast hp.ne_zero)
          (congrArg Prod.fst hback)
      · exact mul_left_cancel₀ (by exact_mod_cast hp.ne_zero)
          (congrArg Prod.snd hback)
    have hw : heckeValue a b c d h x = residual x := by
      simpa only [reduce_transform, Int.cast_neg, residual, w, heckeValue] using
        congrArg reducePair hcancel
    rw [hw, ← hred, hgp]
    by_cases hz : (p : ZMod 2) = 0
    · simp [hz]
    · simp only [binary_one _ hz, one_smul, ite_self]

def heckeBoundary (p : ℕ) (hp : p.Prime) (x : CuspRep) : ZMod 2 × ZMod 2 :=
  heckeValue p 0 0 1 (by simpa using hp.ne_zero) x +
    ∑ j : Fin p, heckeValue 1 (j.val : ℤ) 0 p (by simpa using hp.ne_zero) x

lemma heckeBoundary_two :
    ∀ x : ZMod 2 × ZMod 2, x ≠ 0 →
      (if transform 0 0 0 1 x = 0 then x else 0) +
        ((if transform 1 0 0 0 x = 0 then x else 0) +
         (if transform 1 1 0 0 x = 0 then x else 0)) = x := by
  decide

lemma heckeBoundary_eq (p : ℕ) (hp : p.Prime) (x : CuspRep) :
    heckeBoundary p hp x = (if p = 2 then (1 : ZMod 2) else 0) • residual x := by
  have ht : (2 : ZMod 2) = 0 := by decide
  by_cases hp2 : p = 2
  · subst p
    have hdiag (h : ((2 : ℕ) : ℤ) * 1 - 0 * 0 ≠ 0) :=
      heckeValue_eq 2 hp ((2 : ℕ) : ℤ) 0 0 1 (by ring) h x
    have hup (j : Fin 2) (h : (1 : ℤ) * ((2 : ℕ) : ℤ) - j.val * 0 ≠ 0) :=
      heckeValue_eq 2 hp 1 (j.val : ℤ) 0 ((2 : ℕ) : ℤ) (by ring) h x
    simp only [heckeBoundary, hdiag, hup, Fin.sum_univ_two]
    simpa [ht] using heckeBoundary_two (residual x) (residual_ne_zero x)
  · have hpcast : (p : ZMod 2) = 1 := binary_one _ (by
      intro hz
      exact hp2 (((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
        ((ZMod.natCast_eq_zero_iff p 2).mp hz)).symm))
    have hdiag (h : (p : ℤ) * 1 - 0 * 0 ≠ 0) :
        heckeValue p 0 0 1 h x = residual x := by
      rw [heckeValue_eq p hp p 0 0 1 (by ring), hpcast, one_smul, ite_self]
    have hup (j : Fin p) (h : (1 : ℤ) * (p : ℤ) - j.val * 0 ≠ 0) :
        heckeValue 1 (j.val : ℤ) 0 p h x = residual x := by
      rw [heckeValue_eq p hp 1 (j.val : ℤ) 0 p (by ring), hpcast, one_smul, ite_self]
    rw [heckeBoundary, hdiag]
    simp only [hup, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul (ZMod 2), hpcast, one_smul, hp2, if_false, zero_smul]
    rw [← two_smul (ZMod 2), ht, zero_smul]

lemma symbol_eigen (p : ℕ) (hp : p.Prime) (x y : CuspRep) :
    heckePrime p hp symbol x y = (if p = 2 then (1 : ZMod 2) else 0) • symbol x y := by
  have hterm (a b c d : ℤ) (h : a * d - b * c ≠ 0) :
      heckeTerm a b c d h symbol x y = heckeValue a b c d h x - heckeValue a b c d h y := by
    simp only [heckeTerm, symbol, transform_sub, heckeValue]
  simp only [heckePrime, hterm, Finset.sum_sub_distrib, sub_add_sub_comm]
  change heckeBoundary p hp x - heckeBoundary p hp y = _
  simp only [heckeBoundary_eq, symbol, smul_sub]

/-- The central matrix with both diagonal entries equal to minus one fixes every cusp. -/
lemma all_zero {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    {F : CuspRep → CuspRep → R × R} (hF : IsSymbol F) (x y : CuspRep) :
    F x y = 0 := by
  have hd : (-1 : ℤ) * (-1) - 0 * 0 = 1 := by norm_num
  have fixed (z : CuspRep) : sameCusp (transformCusp (-1) 0 0 (-1) hd z) z := by
    simp only [sameCusp, transformCusp, transform]
    ring
  have he := hF.equivariant (-1) 0 0 (-1) hd x y
  rw [hF.respectsCusp _ _ _ _ (fixed x) (fixed y)] at he
  simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, transform, neg_one_mul, zero_mul,
    add_zero, zero_add] at he
  exact Prod.ext (CharZero.eq_neg_self_iff.mp (congrArg Prod.fst he))
    (CharZero.eq_neg_self_iff.mp (congrArg Prod.snd he))

def infinity : CuspRep := ⟨(1, 0), ⟨1, 0, by norm_num⟩⟩

def zeroCusp : CuspRep := ⟨(0, 1), ⟨0, 1, by norm_num⟩⟩

lemma first_coordinate : (symbol infinity zeroCusp).1 = 1 := by
  norm_num [symbol, residual, reducePair, infinity, zeroCusp]

end OMA.P_mo_325090

open OMA.P_mo_325090

theorem OMA.solution : type_of% @OMA.S_mo_325090.main := by
  refine ⟨symbol, symbol_isSymbol, ⟨infinity, zeroCusp, ?_⟩, symbol_eigen, ?_⟩
  · intro hz
    have h := congrArg Prod.fst hz
    rw [first_coordinate, Prod.fst_zero] at h
    exact one_ne_zero h
  · intro R _ _ _ K _ base red F hF hlift
    have h := congrArg Prod.fst (hlift infinity zeroCusp)
    change red (F infinity zeroCusp).1 = base (symbol infinity zeroCusp).1 at h
    rw [all_zero hF infinity zeroCusp, Prod.fst_zero, map_zero, first_coordinate,
      map_one] at h
    exact zero_ne_one h
