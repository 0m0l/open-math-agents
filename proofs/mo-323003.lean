import OMAStatements.S_mo_323003
import Mathlib

open OMA.S_mo_323003 Polynomial

noncomputable section

-- Over the parameter plane with coordinates s,t take the two lines
-- (0,x,0,0) and (1,x,s,t). Their coordinate ring is a product.
private abbrev R := Polynomial (Polynomial ℂ)
private abbrev A := Polynomial R
private abbrev B := A × A
private abbrev Point := Fin 4 → ℂ

private def z : Fin 4 → B :=
  ![(0, 1), (X, X), (0, C (C X)), (0, C X)]

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2400000 in
private theorem generated_aux {R : Type} [CommRing R]
    (z : Fin 4 → Polynomial R × Polynomial R)
    (h0 : z 0 = (0, 1)) (h1 : z 1 = (X, X)) :
    Function.Surjective (MvPolynomial.aeval (R := R) z) := by
  let A := Polynomial R
  let B := A × A
  let S := (MvPolynomial.aeval (R := R) z).range
  have he : ((0, 1) : B) ∈ S :=
    ⟨MvPolynomial.X 0, (MvPolynomial.aeval_X z 0).trans h0⟩
  have hx : ((X, X) : B) ∈ S :=
    ⟨MvPolynomial.X 1, (MvPolynomial.aeval_X z 1).trans h1⟩
  have diag (f : A) : (f, f) ∈ S := by
    induction f using Polynomial.induction_on with
    | C a => exact S.algebraMap_mem a
    | add _ _ h k =>
      have hsum := S.add_mem h k
      exact hsum
    | monomial n a h =>
      rw [pow_succ, ← mul_assoc]
      have hprod := S.mul_mem h hx
      exact hprod
  rintro ⟨f, g⟩
  have h := S.add_mem (diag f) (S.mul_mem he (diag (g - f)))
  change (f, g) ∈ S
  have eq : (f, f) + ((0, 1) : B) * (g - f, g - f) = (f, g) := by
    apply Prod.ext <;> simp
  exact eq ▸ h

private theorem dim_double (D : Type) [CommRing D] :
    ringKrullDim (D × D) = ringKrullDim D := by
  apply le_antisymm
  · refine Order.krullDim_le_of_strictMono
      (PrimeSpectrum.comap (algebraMap D (D × D))) ?_
    intro p q hpq
    exact Ideal.IsIntegral.comap_lt_comap (R := D) (I := p.asIdeal) (J := q.asIdeal) hpq
  · exact ringKrullDim_le_of_surjective (RingHom.fst D D) (fun d => ⟨(d, 0), rfl⟩)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2400000 in
private theorem fibers {R : Type} [CommRing R] (p : PrimeSpectrum R) :
    Order.krullDim (FiberPrimes (B := Polynomial R × Polynomial R) p) = 1 := by
  let A := Polynomial R
  let B := A × A
  let K := p.asIdeal.ResidueField
  let e := Algebra.TensorProduct.prodRight R R K A A
  have h : Order.krullDim (FiberPrimes (B := B) p) = ringKrullDim (p.asIdeal.Fiber B) :=
    Order.krullDim_eq_of_orderIso (PrimeSpectrum.preimageOrderIsoFiber R B p)
  rw [h]
  exact (ringKrullDim_eq_of_ringEquiv e.toRingEquiv).trans <|
    (dim_double _).trans <| (ringKrullDim_eq_of_ringEquiv (polyEquivTensor R K).toRingEquiv).symm.trans <|
      by rw [Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]

-- The equational criterion applied to b • m = a • n.
private theorem flat_cancel {D M : Type} [CommRing D] [AddCommGroup M] [Module D M]
    [Module.Flat D M] (a b : D) (m n : M)
    (reg : ∀ r s : D, b * r + -a * s = 0 → b ∣ s)
    (rel : b • m + -a • n = 0) : ∃ w : M, n = b • w := by
  have h : ∑ i : Fin 2, ![b, -a] i • ![m, n] i = 0 := by
    rw [Fin.sum_univ_two]
    exact rel
  obtain ⟨k, d, y, hy, hd⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (R := D) (M := M) (f := ![b, -a]) (x := ![m, n]) h
  have hdvd (j : Fin k) : b ∣ d 1 j := by
    apply reg (d 0 j)
    have hj := hd j
    rw [Fin.sum_univ_two] at hj
    exact hj
  choose c hc using hdvd
  refine ⟨∑ j, c j • y j, ?_⟩
  rw [Finset.smul_sum]
  refine (hy 1).trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [hc, mul_smul]

-- A flat subalgebra containing the multiples of the second idempotent
-- by a regular pair contains the idempotent.
private theorem separates {D : Type} [CommRing D] [IsDomain D]
    (S : Subalgebra D (Polynomial D × Polynomial D)) (a b : D)
    (reg : ∀ r s : D, b * r + -a * s = 0 → b ∣ s) (hb0 : b ≠ 0)
    (ha : (0, C a) ∈ S) (hb : (0, C b) ∈ S)
    (hflat : Module.Flat D S) : (0, 1) ∈ S := by
  let m : S := ⟨(0, C a), ha⟩
  let n : S := ⟨(0, C b), hb⟩
  have rel : b • m + -a • n = 0 := by
    apply Subtype.ext
    change b • ((0, C a) : Polynomial D × Polynomial D) + (-a) • (0, C b) = 0
    apply Prod.ext <;> simp [Algebra.smul_def]
    ring
  obtain ⟨w, hw⟩ := flat_cancel a b m n reg rel
  have eq : ((0, C b) : Polynomial D × Polynomial D) = (C b * w.val.1, C b * w.val.2) := by
    have e : (n : Polynomial D × Polynomial D) = b • w.val := congrArg Subtype.val hw
    rw [Algebra.smul_def] at e
    exact e
  have hne : C b ≠ (0 : Polynomial D) := C_ne_zero.mpr hb0
  have h1 : w.val.1 = 0 := mul_left_cancel₀ hne
    ((congrArg Prod.fst eq).symm.trans (mul_zero _).symm)
  have h2 : w.val.2 = 1 := mul_left_cancel₀ hne
    ((congrArg Prod.snd eq).symm.trans (mul_one _).symm)
  have hw' : w.val = (0, 1) := Prod.ext h1 h2
  rw [← hw']
  exact w.property

private theorem regular_pair (u v : ℂ) (r s : R)
    (h : (X - C (C v)) * r + -(C X - algebraMap ℂ R u) * s = 0) :
    X - C (C v) ∣ s := by
  apply dvd_iff_isRoot.mpr
  have he := congrArg (eval (C v)) h
  simp at he
  exact he.resolve_left (fun h' => X_sub_C_ne_zero u (sub_eq_zero.mpr (sub_eq_zero.mp h').symm))

private theorem first_unit {D : Type} [CommRing D] [Algebra ℂ D]
    (c : ℂ) (hc : c ≠ 0) : IsUnit ((0 : D) - algebraMap ℂ D c) := by
  rw [zero_sub, ← map_neg]
  exact (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hc)).map (algebraMap ℂ D)

private theorem shift_calc {D : Type} [CommRing D] (x y c d e : D)
    (he : c * d = e) (hd : IsUnit (y - d)) :
    ((x - e) * Ring.inverse (y - d) - c) * (y - d) = x - c * y := by
  rw [sub_mul, Ring.inverse_mul_cancel_right _ _ hd, mul_sub, he]
  ring

private theorem recover {D T : Type} [CommRing D] [CommRing T] [Algebra D T]
    (S : Subalgebra D T) (g c k w d : T) (hu : IsUnit d)
    (hg : g ∈ S) (hc : c ∈ S) (hk : k ∈ S)
    (hq : (g - c) * d = w) (hw : w * d = w * k) : w ∈ S := by
  have eq : (g - c) * k = w := by
    apply hu.mul_right_cancel
    rw [mul_right_comm, hq, hw]
  rw [← eq]
  exact S.mul_mem (S.sub_mem hg hc) hk

private def den (p : Point) : B := z 0 - algebraMap ℂ B (p 0)
private def ratio (p : Point) (i : Fin 3) : ℂ := p i.succ / p 0
private def coord (p : Point) (i : Fin 3) : B :=
  (z i.succ - algebraMap ℂ B (p i.succ)) * Ring.inverse (den p)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2400000 in
private theorem unit_den (p : Point) (h0 : p 0 ≠ 0) (h1 : 1 - p 0 ≠ 0) :
    IsUnit (den p) := by
  apply Prod.isUnit_iff.mpr
  constructor
  · exact first_unit (D := A) (p 0) h0
  · change IsUnit ((1 : A) - algebraMap ℂ A (p 0))
    simpa only [map_sub, map_one] using (isUnit_iff_ne_zero.mpr h1).map (algebraMap ℂ A)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2400000 in
private theorem shifted (p : Point) (h0 : p 0 ≠ 0) (hd : IsUnit (den p)) (i : Fin 3) :
    (coord p i - algebraMap ℂ B (ratio p i)) * den p =
      z i.succ - algebraMap ℂ B (ratio p i) * z 0 := by
  have he : algebraMap ℂ B (ratio p i) * algebraMap ℂ B (p 0) =
      algebraMap ℂ B (p i.succ) := by
    rw [← map_mul, ratio, div_mul_cancel₀ _ h0]
  exact shift_calc (z i.succ) (z 0) _ _ _ he hd

-- The difference of the two parallel lines in each transverse coordinate
-- is the translated parameter times the second idempotent.
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2400000 in
private theorem param_mem (p : Point) (h0 : p 0 ≠ 0) (hd : IsUnit (den p))
    (i : Fin 3) (x : R) (hx : z i.succ = (0, C x)) :
    ((0, C (x - algebraMap ℂ R (ratio p i))) : B) ∈ (chartMap (R := R) z p).range := by
  let S := (chartMap (R := R) z p).range
  have hg : coord p i ∈ S := ⟨MvPolynomial.X i, MvPolynomial.aeval_X _ _⟩
  have hc (r : ℂ) : algebraMap ℂ B r ∈ S := by
    rw [IsScalarTower.algebraMap_apply ℂ R B]
    exact S.algebraMap_mem _
  let q := coord p i - algebraMap ℂ B (ratio p i)
  let w : B := (0, C (x - algebraMap ℂ R (ratio p i)))
  have hq : q * den p = w := by
    unfold q
    rw [shifted p h0 hd, hx]
    change ((0, C x) : B) - algebraMap ℂ B (ratio p i) * ((0, 1) : B) = w
    apply Prod.ext <;> simp [w]
    exact sub_self (0 : A)
  have hw : w * den p = w * algebraMap ℂ B (1 - p 0) := by
    change w * (((0, 1) : B) - algebraMap ℂ B (p 0)) = _
    apply Prod.ext <;> simp [w]
  exact recover S (coord p i) (algebraMap ℂ B (ratio p i)) (algebraMap ℂ B (1 - p 0))
    w (den p) hd hg (hc _) (hc _) hq hw

-- At s = p₂/p₀, t = p₃/p₀ the points on the two lines with x = p₁
-- have identical projections. No chart polynomial can separate them.
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2400000 in
private theorem together (p : Point) (h0 : p 0 ≠ 0) (hd : IsUnit (den p)) :
    ((0, 1) : B) ∉ (chartMap (R := R) z p).range := by
  let E : A →+* ℂ := (evalRingHom (ratio p 1)).comp
    ((evalRingHom (C (ratio p 2))).comp (evalRingHom (algebraMap ℂ R (p 1))))
  let F := E.comp (RingHom.fst A A)
  let G := E.comp (RingHom.snd A A)
  have hz (i : Fin 3) (hi : i ≠ 0) :
      (F (z i.succ - algebraMap ℂ B (ratio p i) * z 0) = 0 ∧
       G (z i.succ - algebraMap ℂ B (ratio p i) * z 0) = 0) := by
    fin_cases i
    · exact (hi rfl).elim
    · simp [F, G, E, z, ratio, coe_evalRingHom]
    · simp [F, G, E, z, ratio, coe_evalRingHom]
  have agree (i : Fin 3) : F (coord p i) = G (coord p i) := by
    have h (L : B →+* ℂ) (hl : L (z i.succ - algebraMap ℂ B (ratio p i) * z 0) = 0) :
        L (coord p i) = L (algebraMap ℂ B (ratio p i)) := by
      rw [← sub_eq_zero, ← map_sub]
      apply (hd.map L).mul_right_cancel
      rw [zero_mul, ← map_mul, shifted p h0 hd, hl]
    by_cases hi : i = 0
    · subst i
      have he : E (X - algebraMap ℂ A (p 1)) = 0 := by
        simp [E, coe_evalRingHom]
      unfold coord
      rw [map_mul, map_mul]
      change E (X - algebraMap ℂ A (p 1)) * _ = E (X - algebraMap ℂ A (p 1)) * _
      rw [he, zero_mul, zero_mul]
    obtain ⟨hf, hg⟩ := hz i hi
    exact (h F hf).trans (h G hg).symm
  rintro ⟨f, hf⟩
  let φ := chartMap (R := R) z p
  have same (g : MvPolynomial (Fin 3) R) : F (φ g) = G (φ g) := by
    induction g using MvPolynomial.induction_on with
    | C a =>
      change F (MvPolynomial.aeval (R := R) (coord p) (MvPolynomial.C a)) =
        G (MvPolynomial.aeval (R := R) (coord p) (MvPolynomial.C a))
      exact congrArg F (MvPolynomial.aeval_C (R := R) (coord p) a) |>.trans
        (congrArg G (MvPolynomial.aeval_C (R := R) (coord p) a)).symm
    | add _ _ h k => rw [map_add, map_add, map_add, h, k]
    | mul_X g i h =>
      have ex : φ (MvPolynomial.X i) = coord p i := MvPolynomial.aeval_X _ _
      rw [map_mul, map_mul, map_mul, ex, h, agree]
  have H := same f
  change φ f = ((0, 1) : B) at hf
  rw [hf] at H
  exact zero_ne_one (α := ℂ) ((map_zero E).symm.trans (H.trans (map_one E)))

private def basic : MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.X 0 * (1 - MvPolynomial.X 0)

private theorem basic_ne : basic ≠ 0 := by
  intro h
  have he := congrArg (MvPolynomial.eval (fun _ : Fin 4 => (2 : ℂ))) h
  norm_num [basic] at he

private theorem basic_eval (p : Point) (hp : MvPolynomial.eval p basic ≠ 0) :
    p 0 ≠ 0 ∧ 1 - p 0 ≠ 0 := by
  simpa [basic] using hp

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2400000 in
private theorem good_center (h : type_of% @OMA.S_mo_323003.main)
    {D : Type} [CommRing D] [Algebra ℂ D]
    (Z : Fin 4 → Polynomial D × Polynomial D) (hZ : Z 0 = (0, 1)) (hx : Z 1 = (X, X))
    (chart : ∀ p, MvPolynomial.eval p basic ≠ 0 →
      IsUnit (Z 0 - algebraMap ℂ (Polynomial D × Polynomial D) (p 0))) :
    ∃ p : Point, p 0 ≠ 0 ∧ IsUnit (Z 0 - algebraMap ℂ (Polynomial D × Polynomial D) (p 0)) ∧
      Module.Flat D (chartMap (R := D) Z p).range := by
  obtain ⟨f, hf, hflat⟩ := h 3 (by decide) D (Polynomial D × Polynomial D) Z
    (generated_aux (R := D) Z hZ hx) (by infer_instance)
    (fibers (R := D)) ⟨basic, basic_ne, chart⟩
  obtain ⟨p, hp⟩ : ∃ p, MvPolynomial.eval p (f * basic) ≠ 0 := by
    by_contra! hall
    exact (mul_ne_zero hf basic_ne) (MvPolynomial.funext fun p => by rw [hall, map_zero])
  rw [map_mul] at hp
  exact ⟨p, (basic_eval p (right_ne_zero_of_mul hp)).1, hflat p (left_ne_zero_of_mul hp)⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 3000000 in
private theorem not_flat (p : Point) (h0 : p 0 ≠ 0) (hd : IsUnit (den p)) :
    ¬ Module.Flat R (chartMap (R := R) z p).range := by
  intro hs
  have hA := param_mem p h0 hd 1 (C X) rfl
  have hB := param_mem p h0 hd 2 X rfl
  have he := separates (D := R) (chartMap (R := R) z p).range
    (C X - algebraMap ℂ R (ratio p 1)) (X - C (C (ratio p 2)))
    (regular_pair (ratio p 1) (ratio p 2)) (X_sub_C_ne_zero _) hA hB hs
  exact together p h0 hd he

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 3000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323003.main) := by
  intro h
  have chart : ∀ p, MvPolynomial.eval p basic ≠ 0 → IsUnit (den p) := by
    intro p hp
    exact unit_den p (basic_eval p hp).1 (basic_eval p hp).2
  obtain ⟨p, h0, hd, hs⟩ := good_center h (D := R) z rfl rfl chart
  exact not_flat p h0 hd hs
