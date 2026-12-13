import OMAStatements.S_mo_450832

open scoped PowerSeries
open PowerSeries

noncomputable section
namespace OMA.S_mo_450832

variable (A : Type*) [CommRing A]

theorem annihilate (p : P A) (h : Rel A p) :
    Ideal.Quotient.mk (I A) p = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span h)

def universal : A →+* (HS A)⟦X⟧ where
  toFun a := PowerSeries.mk (fun n => d A n a)
  map_zero' := by
    ext n
    have h := annihilate A _ (Rel.add n (0 : A) 0)
    simp only [map_sub, map_add, zero_add, sub_eq_zero] at h
    have hz : d A n 0 = 0 := by
      change d A n 0 = d A n 0 + d A n 0 at h
      exact (add_left_cancel (show d A n 0 + 0 = d A n 0 + d A n 0 by simpa using h)).symm
    simpa [PowerSeries.coeff_mk] using hz
  map_one' := by
    ext n
    have h := annihilate A _ (Rel.one (A := A) n)
    rw [map_sub, sub_eq_zero] at h
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    by_cases hn : n = 0 <;> simpa [hn, d] using h
  map_add' a b := by
    ext n
    have h := annihilate A _ (Rel.add n a b)
    simpa [PowerSeries.coeff_mk, d, sub_eq_zero] using h
  map_mul' a b := by
    ext n
    have h := annihilate A _ (Rel.mul n a b)
    simpa [PowerSeries.coeff_mk, PowerSeries.coeff_mul, d, sub_eq_zero] using h


abbrev Dual := TrivSqZeroExt (HS A) (HS A)

def delta (n : ℕ) (a : A) : HS A :=
  coeff n (PowerSeries.derivative _ (universal A a))

theorem delta_eq (n : ℕ) (a : A) : delta A n a = d A (n+1) a * (n+1) := by
  simp [delta, PowerSeries.coeff_derivative, universal, PowerSeries.coeff_mk]

@[simp] theorem coeff_universal (n : ℕ) (a : A) :
    coeff n (universal A a) = d A n a := by
  change coeff n (PowerSeries.mk (fun i => d A i a)) = _
  rw [PowerSeries.coeff_mk]

def jetPair (n : ℕ) (a : A) : Dual A :=
  TrivSqZeroExt.inl (d A n a) + TrivSqZeroExt.inr (delta A n a)

@[simp] theorem jetPair_fst (n : ℕ) (a : A) :
    (jetPair A n a).fst = d A n a := by simp [jetPair]

@[simp] theorem jetPair_snd (n : ℕ) (a : A) :
    (jetPair A n a).snd = delta A n a := by simp [jetPair]

set_option maxHeartbeats 1000000 in
def liftedSeries : A →+* (Dual A)⟦X⟧ where
  toFun a := PowerSeries.mk (fun n => jetPair A n a)
  map_zero' := by
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_mk, map_zero]
    apply TrivSqZeroExt.ext
    · rw [jetPair_fst, TrivSqZeroExt.fst_zero, ← coeff_universal, map_zero, map_zero]
    · simp [delta]
  map_one' := by
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    have h : d A n 1 = if n = 0 then 1 else 0 := by
      rw [← coeff_universal, map_one, PowerSeries.coeff_one]
    by_cases hn : n = 0
    · rw [if_pos hn, jetPair]
      apply TrivSqZeroExt.ext
      · simpa only [if_pos hn, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
          TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.fst_one] using h
      · simp [delta]
    · rw [if_neg hn]
      apply TrivSqZeroExt.ext
      · simpa only [if_neg hn, jetPair_fst, TrivSqZeroExt.fst_zero] using h
      · simp [delta]
  map_add' a b := by
    apply PowerSeries.ext
    intro n
    rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    apply TrivSqZeroExt.ext
    · simp only [jetPair_fst, TrivSqZeroExt.fst_add, ← coeff_universal, map_add]
    · rw [TrivSqZeroExt.snd_add, jetPair_snd, jetPair_snd, jetPair_snd]
      unfold delta
      rw [map_add (universal A), map_add, map_add]
  map_mul' a b := by
    apply PowerSeries.ext
    intro n
    have h := congrArg (coeff n) ((universal A).map_mul a b)
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk]
    simp only [PowerSeries.coeff_mk]
    apply TrivSqZeroExt.ext
    · simp only [TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_mul, jetPair_fst]
      simpa only [PowerSeries.coeff_mul, coeff_universal] using h
    · simp only [TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_mul, jetPair_fst,
        jetPair_snd, op_smul_eq_smul, smul_eq_mul]
      change delta A n (a*b) = _
      unfold delta
      rw [map_mul (universal A), Derivation.leibniz]
      simp only [smul_eq_mul]
      rw [mul_comm (universal A b)]
      simp only [map_add, PowerSeries.coeff_mul, coeff_universal, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun p _ => congrArg (_ + ·) (mul_comm _ _))

def shiftEval : P A →+* Dual A := by
  let images : ℕ × A → Dual A := fun p => jetPair A p.1 p.2
  exact MvPolynomial.eval₂Hom (Int.castRingHom (Dual A)) images

theorem shift_zero (p : P A) (h : Rel A p) : shiftEval A p = 0 := by
  cases h with
  | add n a b =>
    rw [map_sub, sub_eq_zero, map_add]
    have h := congrArg (coeff n) ((liftedSeries A).map_add a b)
    simpa [shiftEval, var, MvPolynomial.eval₂Hom_X', PowerSeries.coeff_mk, liftedSeries, sub_eq_zero] using h
  | mul n a b =>
    simp only [map_sub, sub_eq_zero, map_sum, map_mul]
    have h := congrArg (coeff n) ((liftedSeries A).map_mul a b)
    simpa [shiftEval, var, MvPolynomial.eval₂Hom_X', PowerSeries.coeff_mul, PowerSeries.coeff_mk, liftedSeries, sub_eq_zero] using h
  | one n =>
    rw [map_sub, sub_eq_zero]
    split_ifs <;> rename_i hn
    all_goals simp only [map_one, map_zero]
    all_goals have h := congrArg (coeff n) ((liftedSeries A).map_one)
    all_goals simpa [hn, shiftEval, var, MvPolynomial.eval₂Hom_X', PowerSeries.coeff_one, PowerSeries.coeff_mk, liftedSeries, sub_eq_zero] using h

def shift : HS A →+* Dual A :=
  Ideal.Quotient.lift (I A) (shiftEval A) (by
    have hin : I A ≤ RingHom.ker (shiftEval A) := Ideal.span_le.mpr (fun p h =>
      RingHom.mem_ker.mpr (shift_zero A p h))
    exact fun p hp => RingHom.mem_ker.mp (hin hp))

theorem shift_d (n : ℕ) (a : A) :
    shift A (d A n a) = ⟨d A n a, d A (n+1) a * (n+1)⟩ := by
  rw [d, shift, Ideal.Quotient.lift_mk]
  change shiftEval A (MvPolynomial.X (n,a)) = _
  rw [shiftEval, MvPolynomial.eval₂Hom_X']
  exact TrivSqZeroExt.ext (jetPair_fst A n a) (jetPair_snd A n a |>.trans (delta_eq A n a))


theorem shift_fst (x : HS A) : (shift A x).fst = x := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  let f : P A →+* HS A := ((TrivSqZeroExt.fstHom (HS A) (HS A) (HS A)).toRingHom).comp
    ((shift A).comp (Ideal.Quotient.mk (I A)))
  have he : f = Ideal.Quotient.mk (I A) := by
    apply MvPolynomial.ringHom_ext'
    · exact Subsingleton.elim _ _
    · rintro ⟨n,a⟩
      change (shift A (d A n a)).fst = d A n a
      rw [shift_d]
      rfl
  exact DFunLike.congr_fun he p

theorem JetPiece.weaken {k m : ℕ} {x : HS A} (h : JetPiece A k m x) :
    JetPiece A (k+1) m x := by
  induction h with
  | zero m => exact .zero m
  | scalar z => exact .scalar z
  | generator n a hn => exact .generator n a (Nat.le_trans hn (Nat.le_succ k))
  | add _ _ hx hy => exact .add hx hy
  | neg _ hx => exact .neg hx
  | mul _ _ hx hy => exact .mul hx hy

theorem shift_snd_mul (x y : HS A) :
    (shift A (x*y)).snd = x * (shift A y).snd + (shift A x).snd * y := by
  rw [map_mul, TrivSqZeroExt.snd_mul, shift_fst, shift_fst, op_smul_eq_smul]
  simp only [smul_eq_mul, mul_comm y]

theorem shift_piece {k m : ℕ} {x : HS A} (h : JetPiece A k m x) :
    JetPiece A (k+1) (m+1) (shift A x).snd := by
  induction h with
  | zero m => simpa only [map_zero, TrivSqZeroExt.snd_zero] using
      (JetPiece.zero (A := A) (k := k+1) (m+1))
  | scalar z => simpa only [map_intCast, TrivSqZeroExt.snd_intCast] using
      (JetPiece.zero (A := A) (k := k+1) 1)
  | generator n a hn =>
    rw [shift_d, TrivSqZeroExt.snd_mk]
    simpa only [Nat.add_zero, Int.cast_natCast, Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_one] using
      (JetPiece.mul (JetPiece.generator (A := A) (n+1) a (Nat.succ_le_succ hn))
      (JetPiece.scalar (A := A) (k := k+1) (↑(n+1) : ℤ)))
  | add _ _ hx hy =>
    rw [map_add, TrivSqZeroExt.snd_add]
    exact .add hx hy
  | neg _ hx =>
    rw [map_neg, TrivSqZeroExt.snd_neg]
    exact .neg hx
  | @mul m l x y hx hy hdx hdy =>
    rw [shift_snd_mul]
    exact .add (by simpa only [Nat.add_assoc] using JetPiece.mul (hx.weaken A) hdy)
      (by simpa only [Nat.add_right_comm] using JetPiece.mul hdx (hy.weaken A))

end OMA.S_mo_450832

open OMA.S_mo_450832

theorem OMA.solution : type_of% @OMA.S_mo_450832.main := by
  intro A _
  let D : HS A →+ HS A :=
    { toFun := fun x => (shift A x).snd
      map_zero' := by simp
      map_add' := fun x y => by rw [map_add, TrivSqZeroExt.snd_add] }
  refine ⟨D, shift_snd_mul A, ?_, fun _ _ _ h => shift_piece A h⟩
  intro n a
  change (shift A (d A n a)).snd = _
  rw [shift_d, TrivSqZeroExt.snd_mk]
