import OMAReductions.R_wpc_k_server_conjecture_R1
import Mathlib

noncomputable section

namespace OMA.WpcKServerH1

open Matrix

private abbrev Series (R : Type) [Zero R] := HahnSeries ℝ R

/-- Apply a coefficient homomorphism to a Hahn series. -/
private def mapSeries {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    Series R →+* Series S where
  toFun x := x.map f
  map_zero' := by ext a; simp [HahnSeries.map_coeff]
  map_one' := HahnSeries.map_one f.toMonoidWithZeroHom
  map_add' _ _ := HahnSeries.map_add f.toAddMonoidHom
  map_mul' _ _ := HahnSeries.map_mul f.toNonUnitalRingHom

private theorem coeff_mapSeries {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (x : Series R) (a : ℝ) :
    (mapSeries f x).coeff a = f (x.coeff a) := rfl

private theorem mapSeries_single {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (a : ℝ) (b : R) :
    mapSeries f (HahnSeries.single a b) = HahnSeries.single a (f b) := by
  ext g
  simp only [coeff_mapSeries, HahnSeries.coeff_single]
  split <;> simp

private theorem mapSeries_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) (x : Series R) :
    mapSeries (g.comp f) x = mapSeries g (mapSeries f x) := by
  ext a
  rfl

private theorem orderTop_mapSeries {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f) (x : Series R) :
    (mapSeries f x).orderTop = x.orderTop := by
  have lower (a : WithTop ℝ) :
      a ≤ (mapSeries f x).orderTop ↔ a ≤ x.orderTop := by
    simp only [HahnSeries.le_orderTop_iff_forall, coeff_mapSeries, ← map_zero f,
      hf.eq_iff]
  exact le_antisymm ((lower _).mp le_rfl) ((lower _).mpr le_rfl)

private theorem orderTop_sum {R ι : Type} [CommRing R] [IsDomain R] [Fintype ι]
    (m : ℝ) (s : ι → Series R) (bound : ∀ i, (m : WithTop ℝ) ≤ (s i).orderTop)
    (nonzero : (∑ i, (s i).coeff m) ≠ 0) :
    (∑ i, s i).orderTop = (m : WithTop ℝ) := by
  apply le_antisymm
  · apply HahnSeries.orderTop_le_of_coeff_ne_zero
    rwa [HahnSeries.coeff_sum]
  · exact (HahnSeries.addVal ℝ R).map_le_sum (fun i _ => bound i)

/-- Independent coefficients distinguish summands indexed by distinct tagged columns. -/
private theorem orderTop_generic_sum {F I n : Type} [Field F] [Fintype n]
    (p : n → I) (hp : Function.Injective p) (d c : n → ℝ)
    (s : n → Series F) (hs : ∀ i, (s i).orderTop = (c i : WithTop ℝ))
    (m : ℝ) (bound : ∀ i, m ≤ c i + d i) (i₀ : n) (attain : m = c i₀ + d i₀) :
    (∑ i, HahnSeries.single (d i) (MvPolynomial.X (R := F) (p i)) *
      mapSeries MvPolynomial.C (s i)).orderTop = (m : WithTop ℝ) := by
  classical
  apply orderTop_sum
  · intro i
    rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_single (MvPolynomial.X_ne_zero _),
      orderTop_mapSeries _ (MvPolynomial.C_injective I F), hs, ← WithTop.coe_add, add_comm]
    exact WithTop.coe_le_coe.mpr (bound i)
  · intro h
    let eval : MvPolynomial I F →+* F :=
      MvPolynomial.eval fun x => if x = p i₀ then 1 else 0
    have hz := congrArg eval h
    simp only [HahnSeries.coeff_single_mul, coeff_mapSeries, map_sum, map_mul, map_zero,
      eval, MvPolynomial.eval_X, MvPolynomial.eval_C] at hz
    rw [Finset.sum_eq_single i₀] at hz
    · have ha : m - d i₀ = c i₀ := by rw [attain, add_sub_cancel_right]
      rw [ha] at hz
      exact HahnSeries.coeff_orderTop_ne (hs i₀) (by simpa using hz)
    · intro i _ hne
      rw [if_neg (fun e => hne (hp e)), zero_mul]
    · simp

/-- In coordinates given by an invertible basis, replacing a row combines the minors
obtained by replacing one column with the corresponding basis vector. -/
private theorem det_basis_update {K n : Type} [Field K] [Fintype n] [DecidableEq n]
    (B C : Matrix n n K) (j : n) (d : n → K) :
    (B * C.updateRow j d).det =
      ∑ i, d i * ((B * C).updateCol i (fun l => B l j)).det := by
  rw [Matrix.det_mul, Matrix.det_eq_sum_mul_adjugate_row (C.updateRow j d) j, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.updateRow_self, Matrix.adjugate_apply, Matrix.updateRow_idem]
  have hcof : (C.updateRow j (Pi.single i 1)).det =
      (C.updateCol i (Pi.single j 1)).det := by
    calc
      _ = C.adjugate i j := (Matrix.adjugate_apply C i j).symm
      _ = C.transpose.adjugate j i :=
        congrArg (fun A : Matrix n n K => A j i) (Matrix.adjugate_transpose C)
      _ = _ := by rw [Matrix.adjugate_apply, Matrix.updateRow_transpose, Matrix.det_transpose]
  have hm : B * C.updateCol i (Pi.single j 1) =
      (B * C).updateCol i (fun l => B l j) := by
    rw [Matrix.mul_updateCol, Matrix.mulVec_single, MulOpposite.op_one, one_smul]
    rfl
  rw [hcof, ← hm, Matrix.det_mul]
  ring

private theorem prod_single {R ι : Type} [CommRing R] (s : Finset ι)
    (a : ι → ℝ) (b : ι → R) :
    (∏ i ∈ s, HahnSeries.single (a i) (b i)) =
      HahnSeries.single (∑ i ∈ s, a i) (∏ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [HahnSeries.single_zero_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi, ih,
      HahnSeries.single_mul_single]

/-- At the empty history each determinant term is the monomial of a matching. -/
private theorem initial_columns {M : Type} [MetricSpace M] {k : ℕ}
    (initial : Fin k → M) :
    ∃ (F : Type) (_ : Field F) (q : M × ℕ → Fin k → Series F),
      ∀ Y : Fin k → M × ℕ, Function.Injective Y →
        (Matrix.of (fun l i => q (Y i) l)).det.orderTop =
          (((Finset.univ.inf' Finset.univ_nonempty
            (fun σ : Equiv.Perm (Fin k) => ∑ i, dist (initial i) (Y (σ i)).1)) : ℝ) :
            WithTop ℝ) := by
  classical
  let P := MvPolynomial (Fin k × (M × ℕ)) ℚ
  let F := FractionRing P
  let q : M × ℕ → Fin k → Series P := fun p i =>
    HahnSeries.single (dist (initial i) p.1) (MvPolynomial.X (i, p))
  refine ⟨F, inferInstance, fun p i => mapSeries (algebraMap P F) (q p i), ?_⟩
  intro Y hY
  let A : Matrix (Fin k) (Fin k) (Series P) := Matrix.of (fun l i => q (Y i) l)
  change ((mapSeries (algebraMap P F)).mapMatrix A).det.orderTop = _
  rw [← RingHom.map_det, orderTop_mapSeries _ (IsFractionRing.injective P F)]
  let w : Equiv.Perm (Fin k) → ℝ := fun σ => ∑ i, dist (initial i) (Y (σ i)).1
  let m := Finset.univ.inf' Finset.univ_nonempty w
  let b : Equiv.Perm (Fin k) → P := fun σ =>
    ((Equiv.Perm.sign σ : ℤ) : P) * ∏ i, MvPolynomial.X (i, Y (σ i))
  have hd : A.det = ∑ σ, HahnSeries.single (w σ) (b σ) := by
    rw [← Matrix.det_transpose A, Matrix.det_apply']
    apply Finset.sum_congr rfl
    intro σ _
    change _ * (∏ i, HahnSeries.single (dist (initial i) (Y (σ i)).1)
      (MvPolynomial.X (R := ℚ) (i, Y (σ i)))) = _
    rw [prod_single, ← map_intCast (HahnSeries.C : P →+* Series P) (Equiv.Perm.sign σ : ℤ),
      HahnSeries.C_apply,
      HahnSeries.single_mul_single, zero_add]
  change A.det.orderTop = (m : WithTop ℝ)
  rw [hd]
  apply orderTop_sum
  · intro σ
    exact (WithTop.coe_le_coe.mpr (Finset.inf'_le w (Finset.mem_univ σ))).trans
      HahnSeries.orderTop_single_le
  · obtain ⟨σ₀, _, hσ₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty w
    change m = w σ₀ at hσ₀
    intro h
    let assignment (p : Fin k × (M × ℕ)) : ℚ := if p.2 = Y (σ₀ p.1) then 1 else 0
    let eval : P →+* ℚ := MvPolynomial.eval assignment
    have evalX (i : Fin k) (p : M × ℕ) :
        eval (MvPolynomial.X (i, p)) = (if p = Y (σ₀ i) then 1 else 0) := by
      change MvPolynomial.eval assignment (MvPolynomial.X (i, p)) = _
      rw [MvPolynomial.eval_X]
    have hz := congrArg eval h
    simp only [map_sum, map_zero, HahnSeries.coeff_single] at hz
    rw [Finset.sum_eq_single σ₀] at hz
    · rw [if_pos hσ₀] at hz
      simp only [b, map_mul, map_intCast, map_prod, evalX, if_true,
        Finset.prod_const_one, mul_one] at hz
      exact (Int.cast_ne_zero.mpr (Units.ne_zero _)) hz
    · intro σ _ hne
      by_cases hw : m = w σ
      · rw [if_pos hw]
        simp only [b, map_mul, map_prod, evalX]
        obtain ⟨i, hi⟩ : ∃ i, σ i ≠ σ₀ i := by
          by_contra! h
          exact hne (Equiv.ext h)
        have hzero : (∏ i, if Y (σ i) = Y (σ₀ i) then (1 : ℚ) else 0) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          exact if_neg (fun e => hi (hY e))
        rw [hzero, mul_zero]
      · rw [if_neg hw, map_zero]
    · simp

/-- Put the request column into a basis. In its coordinates the request replaces one
row, with a monomial of exponent equal to the distance from each column to the request. -/
private theorem request_columns {M F : Type} [MetricSpace M] [Field F] {k : ℕ} [NeZero k]
    (w w' : (Fin k → M) → ℝ) (r : M) (q : M × ℕ → Fin k → Series F)
    (oldVal : ∀ Y : Fin k → M × ℕ, Function.Injective Y →
      (Matrix.of (fun l i => q (Y i) l)).det.orderTop = (w (Prod.fst ∘ Y) : WithTop ℝ))
    (step : ∀ X, w' X = Finset.univ.inf' Finset.univ_nonempty
      (fun i => w (Function.update X i r) + dist (X i) r)) :
    ∃ (E : Type) (_ : Field E) (q' : M × ℕ → Fin k → Series E),
      ∀ Y : Fin k → M × ℕ, Function.Injective Y →
        (Matrix.of (fun l i => q' (Y i) l)).det.orderTop = (w' (Prod.fst ∘ Y) : WithTop ℝ) := by
  classical
  let P := MvPolynomial (M × ℕ) F
  let E := FractionRing P
  let ι : P →+* E := algebraMap P E
  let f : F →+* E := ι.comp MvPolynomial.C
  have hι : Function.Injective ι := IsFractionRing.injective P E
  have hf : Function.Injective f := hι.comp (MvPolynomial.C_injective (M × ℕ) F)
  let lift := mapSeries f
  let old (p : M × ℕ) (l : Fin k) := lift (q p l)
  have oldVal' (Y : Fin k → M × ℕ) (hY : Function.Injective Y) :
      (Matrix.of (fun l i => old (Y i) l)).det.orderTop = (w (Prod.fst ∘ Y) : WithTop ℝ) := by
    change (lift.mapMatrix (Matrix.of (fun l i => q (Y i) l))).det.orderTop = _
    rw [← RingHom.map_det, orderTop_mapSeries f hf, oldVal Y hY]
  let B : Matrix (Fin k) (Fin k) (Series E) := Matrix.of (fun l i => old (r, i.val) l)
  have hB : IsUnit B.det := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    have hv := oldVal' (fun i => (r, i.val))
      (fun _ _ h => Fin.ext (congrArg Prod.snd h))
    change B.det.orderTop = _ at hv
    simp [hz] at hv
  let shift (p : M × ℕ) : M × ℕ := (p.1, p.2 + 1)
  have hshift : Function.Injective shift := by
    intro p t h
    have fst := congrArg Prod.fst h
    have snd := congrArg Prod.snd h
    exact Prod.ext fst (Nat.add_right_cancel snd)
  let t (p : M × ℕ) : Series E := HahnSeries.single (dist p.1 r) (ι (MvPolynomial.X p))
  let q' (p : M × ℕ) : Fin k → Series E :=
    B.mulVec (Function.update (B⁻¹.mulVec (old (shift p))) 0 (t p))
  refine ⟨E, inferInstance, q', ?_⟩
  intro Y hY
  let A : Matrix (Fin k) (Fin k) (Series E) := Matrix.of (fun l i => old (shift (Y i)) l)
  have hmatrix : Matrix.of (fun l i => q' (Y i) l) =
      B * (B⁻¹ * A).updateRow 0 (t ∘ Y) := by
    apply Matrix.ext
    intro l i
    simp only [Matrix.of_apply, q', Matrix.mulVec, dotProduct, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = 0 <;>
      simp [Matrix.updateRow_apply, Function.update_of_ne, hj, A, Matrix.mul_apply,
        Matrix.mulVec, dotProduct]
  have hBA : B * (B⁻¹ * A) = A := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv B hB, Matrix.one_mul]
  rw [hmatrix, det_basis_update, hBA]
  let Z (i : Fin k) : Fin k → M × ℕ := Function.update (shift ∘ Y) i (r, 0)
  have hZ (i : Fin k) : Function.Injective (Z i) := by
    intro a b hab
    by_cases ha : a = i
    · subst a
      by_cases hb : b = i
      · exact hb.symm
      · have hs := congrArg Prod.snd hab
        simp [Z, Function.update_of_ne hb, shift] at hs
    · by_cases hb : b = i
      · subst b
        have hs := congrArg Prod.snd hab
        simp [Z, Function.update_of_ne ha, shift] at hs
      · apply hY
        apply hshift
        simpa [Z, Function.update_of_ne ha, Function.update_of_ne hb] using hab
  have hphys (i : Fin k) :
      Prod.fst ∘ Z i = Function.update (Prod.fst ∘ Y) i r := by
    ext j
    by_cases hj : j = i <;> simp [Z, shift, hj, Function.update_of_ne]
  let s (i : Fin k) : Series F := (Matrix.of (fun l j => q (Z i j) l)).det
  have hdet (i : Fin k) : (A.updateCol i (fun l => B l 0)).det = lift (s i) := by
    change _ = (mapSeries f) (s i)
    unfold s
    rw [RingHom.map_det]
    congr 1
    apply Matrix.ext
    intro l j
    by_cases hj : j = i <;> simp [A, B, old, lift, Z, Function.update_of_ne, hj]
  simp_rw [hdet]
  have hsum : (∑ i, (t ∘ Y) i * lift (s i)) =
      mapSeries ι (∑ i, HahnSeries.single (dist (Y i).1 r) (MvPolynomial.X (Y i)) *
        mapSeries MvPolynomial.C (s i)) := by
    simp only [map_sum, map_mul, mapSeries_single, ← mapSeries_comp]
    rfl
  rw [hsum, orderTop_mapSeries _ hι]
  let c (i : Fin k) := w (Function.update (Prod.fst ∘ Y) i r)
  let d (i : Fin k) := dist (Y i).1 r
  have hs (i : Fin k) : (s i).orderTop = (c i : WithTop ℝ) := by
    exact (oldVal (Z i) (hZ i)).trans (by rw [hphys])
  have hm : w' (Prod.fst ∘ Y) =
      Finset.univ.inf' Finset.univ_nonempty (fun i => c i + d i) := step _
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => c i + d i)
  exact orderTop_generic_sum Y hY d c s hs _ (fun i =>
    hm.le.trans (Finset.inf'_le _ (Finset.mem_univ i))) i₀ (hm.trans hi₀)

private theorem h1 : OMA.R_wpc_k_server_conjecture_R1.H1 := by
  classical
  intro M _ _ k _ initial W w0 wr h
  have rep (history : List M) :
      ∃ (F : Type) (_ : Field F) (q : M × ℕ → Fin k → Series F),
        ∀ Y : Fin k → M × ℕ, Function.Injective Y →
          (Matrix.of (fun l i => q (Y i) l)).det.orderTop =
            (W history (Prod.fst ∘ Y) : WithTop ℝ) := by
    induction history using List.reverseRecOn with
    | nil =>
      obtain ⟨F, field, q, hq⟩ := initial_columns initial
      let _ := field
      refine ⟨F, field, q, fun Y hY => ?_⟩
      rw [w0]
      exact hq Y hY
    | append_singleton history r ih =>
      obtain ⟨F, field, q, hq⟩ := ih
      let _ := field
      exact request_columns (W history) (W (history ++ [r])) r q hq (wr history r)
  obtain ⟨F, field, q, hq⟩ := rep h
  let _ := field
  refine ⟨Series F, inferInstance, HahnSeries.addVal ℝ F, fun x i => q (x, i.val), ?_, ?_⟩
  · intro X
    exact hq (fun i => (X i, i.val)) (fun _ _ he => Fin.ext (congrArg Prod.snd he))
  · intro X tag
    let Y : Fin k → M × ℕ := fun i => (X i, (tag i).val)
    change (W h X : WithTop ℝ) ≤ (Matrix.of (fun l i => q (Y i) l)).det.orderTop
    by_cases hY : Function.Injective Y
    · exact (hq Y hY).ge
    · obtain ⟨i, j, he, hn⟩ : ∃ i j, Y i = Y j ∧ i ≠ j := by
        by_contra! hinj
        exact hY hinj
      have hz : (Matrix.of (fun l i => q (Y i) l)).det = 0 :=
        Matrix.det_zero_of_column_eq hn (fun l => congrArg (fun p => q p l) he)
      simp [hz]

end OMA.WpcKServerH1

theorem OMA.solution : OMA.R_wpc_k_server_conjecture_R1.H1 :=
  OMA.WpcKServerH1.h1
