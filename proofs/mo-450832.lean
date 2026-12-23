import OMAStatements.S_mo_450832

open OMA.S_mo_450832
open scoped PowerSeries
open PowerSeries

namespace OMA.P_mo_450832
variable (A : Type*) [CommRing A]
abbrev S := HS A
abbrev T := TrivSqZeroExt (S A) (S A)

lemma relzero (p : P A) (h : Rel A p) : Ideal.Quotient.mk (I A) p = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span h)

lemma da (n : ℕ) (a b : A) : d A n (a+b) = d A n a + d A n b := by
  have h := relzero A _ (Rel.add n a b)
  simpa only [map_sub, map_add, d, sub_eq_zero] using h
lemma dm (n : ℕ) (a b : A) : d A n (a*b) =
    ∑ p ∈ Finset.antidiagonal n, d A p.1 a * d A p.2 b := by
  have h := relzero A _ (Rel.mul n a b)
  simpa only [map_sub, map_sum, map_mul, d, sub_eq_zero] using h
lemma done (n : ℕ) : d A n 1 = if n = 0 then 1 else 0 := by
  have h := relzero A _ (Rel.one n)
  split_ifs with hn
  · simpa [hn, d, sub_eq_zero] using h
  · simpa [hn, d, sub_eq_zero] using h
noncomputable def arc (a : A) : (S A)⟦X⟧ := PowerSeries.mk (fun n => d A n a)
lemma arcadd (a b : A) : arc A (a+b) = arc A a + arc A b := by
  apply PowerSeries.ext
  intro n
  simpa [arc] using da A n a b
lemma arcmul (a b : A) : arc A (a*b) = arc A a * arc A b := by
  apply PowerSeries.ext
  intro n
  simpa [arc, PowerSeries.coeff_mul] using dm A n a b
lemma arcone : arc A 1 = 1 := by
  apply PowerSeries.ext
  intro n
  simpa [arc, PowerSeries.coeff_one] using done A n
noncomputable def j (n : ℕ) (a : A) : T A :=
  (d A n a, d A (n+1) a * (n+1))
lemma ja (n : ℕ) (a b : A) : j A n (a+b) = j A n a + j A n b := by
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_add]; change d A n (a+b) = _; exact da A n a b
  · rw [TrivSqZeroExt.snd_add]; change d A (n+1) (a+b) * (n+1) = d A (n+1) a * (n+1) + d A (n+1) b * (n+1); rw [da, add_mul]
lemma jm (n : ℕ) (a b : A) : j A n (a*b) =
    ∑ p ∈ Finset.antidiagonal n, j A p.1 a * j A p.2 b := by
  apply TrivSqZeroExt.ext
  · simp only [TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_mul]; exact dm A n a b
  · have h := congrArg (PowerSeries.coeff n)
        ((PowerSeries.derivative (S A)).leibniz (arc A a) (arc A b))
    rw [← arcmul A a b, smul_eq_mul, smul_eq_mul, mul_comm (arc A b)] at h
    simp only [smul_eq_mul, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_derivative,
      arc, PowerSeries.coeff_mk] at h
    simp only [TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_mul, j,
      TrivSqZeroExt.fst_mk, TrivSqZeroExt.snd_mk, op_smul_eq_smul, smul_eq_mul]
    rw [h, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    change _ = d A p.1 a * (d A (p.2+1) b * (p.2+1)) + (d A (p.1+1) a * (p.1+1)) * d A p.2 b
    ring
lemma jo (n : ℕ) : j A n 1 = if n = 0 then 1 else 0 := by
  cases n with
  | zero => apply TrivSqZeroExt.ext <;> simp [j, done]
  | succ n => apply TrivSqZeroExt.ext <;> simp [j, done]
noncomputable def ev : P A →+* T A :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) (fun p => j A p.1 p.2)
lemma evvar (n : ℕ) (a : A) : ev A (var A n a) = j A n a := by
  simp [ev, var]
lemma evzero (p : P A) (hp : p ∈ I A) : ev A p = 0 := by
  have h : I A ≤ RingHom.ker (ev A) := by
    apply Ideal.span_le.mpr
    intro r hr
    change Rel A r at hr
    change ev A r = 0
    cases hr with
    | add n a b => simp [evvar, ja]
    | mul n a b => simp [evvar, jm, map_sum]
    | one n => split_ifs with hn <;> simp [evvar, jo, hn]
  exact h hp
noncomputable def F : S A →+* T A := Ideal.Quotient.lift (I A) (ev A) (evzero A)
lemma Fd (n : ℕ) (a : A) : F A (d A n a) = j A n a := evvar A n a
lemma Ffst (x : S A) : (F A x).fst = x := by
  let fst : T A →+* S A := (TrivSqZeroExt.fstHom (S A) (S A) (S A)).toRingHom
  have h : fst.comp ((F A).comp (Ideal.Quotient.mk (I A))) = Ideal.Quotient.mk (I A) := by
    apply MvPolynomial.ringHom_ext'
    · exact Subsingleton.elim _ _
    · rintro ⟨n,a⟩
      change (F A (d A n a)).fst = d A n a
      rw [Fd]
      rfl
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact DFunLike.congr_fun h p
lemma weaken {k m : ℕ} {x : S A} (h : JetPiece A k m x) :
    JetPiece A (k+1) m x := by
  induction h with
  | zero => exact .zero _
  | scalar => exact .scalar _
  | generator n a hn => exact .generator n a (by omega)
  | add _ _ ih₁ ih₂ => exact .add ih₁ ih₂
  | neg _ ih => exact .neg ih
  | mul _ _ ih₁ ih₂ => exact .mul ih₁ ih₂
end OMA.P_mo_450832

open OMA.P_mo_450832
set_option maxHeartbeats 600000 in
theorem OMA.solution : type_of% @OMA.S_mo_450832.main := by
  intro A _
  let D : HS A →+ HS A :=
    (TrivSqZeroExt.sndHom (R := HS A) (M := HS A)).toAddMonoidHom.comp (F A).toAddMonoidHom
  have hd (x : HS A) : D x = (F A x).snd := rfl
  have hm (x y : HS A) : D (x*y) = x * D y + D x * y := by
    simp [hd, TrivSqZeroExt.snd_mul, Ffst, op_smul_eq_smul, smul_eq_mul, mul_comm y]
  have hg (n : ℕ) (a : A) : D (d A n a) = d A (n+1) a * (n+1) := by
    rw [hd, Fd]; rfl
  refine ⟨D, hm, hg, ?_⟩
  intro k m x hx
  induction hx with
  | zero => rw [map_zero]; exact .zero _
  | scalar z => rw [hd, map_intCast, TrivSqZeroExt.snd_intCast]; exact .zero _
  | generator n a hn =>
    rw [hg]
    have hc : JetPiece A (k+1) 0 ((n+1 : ℕ) : HS A) := by
      simpa using (JetPiece.scalar (A := A) (k := k+1) (n+1 : ℤ))
    have hp : JetPiece A (k+1) (n+1) (d A (n+1) a) := .generator _ _ (by omega)
    have hh := JetPiece.mul hp hc
    simpa only [Nat.add_zero, Nat.cast_add, Nat.cast_one] using hh
  | add _ _ ih₁ ih₂ => rw [map_add]; exact .add ih₁ ih₂
  | neg _ ih => rw [map_neg]; exact .neg ih
  | @mul m l x y hx hy ih₁ ih₂ =>
    rw [hm]
    apply JetPiece.add
    · rw [Nat.add_assoc]; exact .mul (weaken A hx) ih₂
    · rw [show m+l+1 = (m+1)+l by omega]; exact .mul ih₁ (weaken A hy)
