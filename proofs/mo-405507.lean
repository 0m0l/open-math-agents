import OMAStatements.S_mo_405507
import Mathlib

open CategoryTheory Limits AlgebraicTopology
open MvPolynomial hiding zeroLocus

namespace OMA.P_mo_405507

open OMA.S_mo_405507

private lemma rep_mk {ι : Type} (v : ι → ℂ) (hv : v ≠ 0) :
    ∃ a : ℂ, a ≠ 0 ∧ (Projectivization.mk ℂ v hv).rep = a • v := by
  have h := Projectivization.mk_rep (Projectivization.mk ℂ v hv)
  rw [Projectivization.mk_eq_mk_iff ℂ _ v _ hv] at h
  obtain ⟨a, ha⟩ := h
  exact ⟨a, a.ne_zero, by rw [← ha, Units.smul_def]⟩

private lemma mk_eq {ι : Type} (v w : ι → ℂ) (hv : v ≠ 0) (hw : w ≠ 0) (a : ℂ)
    (h : a • w = v) : Projectivization.mk ℂ v hv = Projectivization.mk ℂ w hw :=
  (Projectivization.mk_eq_mk_iff' ℂ v w hv hw).2 ⟨a, h⟩

private lemma segre_mk {ι κ : Type} (v : ι → ℂ) (w : κ → ℂ) (hv : v ≠ 0) (hw : w ≠ 0)
    (h : (fun ik : ι × κ => v ik.1 * w ik.2) ≠ 0) :
    segre (Projectivization.mk ℂ v hv) (Projectivization.mk ℂ w hw) =
      Projectivization.mk ℂ (fun ik : ι × κ => v ik.1 * w ik.2) h := by
  obtain ⟨a, -, ha'⟩ := rep_mk v hv
  obtain ⟨b, -, hb'⟩ := rep_mk w hw
  unfold segre
  apply mk_eq _ _ _ _ (a * b)
  funext ik
  simp only [ha', hb', Pi.smul_apply, smul_eq_mul]
  ring

private lemma sq_sum_zero {x y : ℂ} (h1 : x * y = 0) (h2 : x * x + y * y = 0) :
    x = 0 ∧ y = 0 := by
  have e1 : x ^ 3 = 0 := by linear_combination x * h2 - y * h1
  have e2 : y ^ 3 = 0 := by linear_combination y * h2 - x * h1
  exact ⟨pow_eq_zero_iff (by norm_num) |>.1 e1, pow_eq_zero_iff (by norm_num) |>.1 e2⟩

private lemma ff_ne (f : Fin 2 → ℂ) (hf : f ≠ 0) (h : f 0 * f 1 = 0) :
    f 0 * f 0 + f 1 * f 1 ≠ 0 := by
  intro h'
  apply hf
  obtain ⟨h0, h1⟩ := sq_sum_zero h h'
  funext i; fin_cases i <;> simp [h0, h1]

private lemma homog_one {ι : Type} : IsHomogSet ({1} : Set (MvPolynomial ι ℂ)) := by
  intro f hf
  rw [Set.mem_singleton_iff] at hf
  exact ⟨0, hf ▸ isHomogeneous_one _ _⟩

private lemma not_mem_one {ι : Type} (p : Proj ι) : p ∉ zeroLocus ({1} : Set (MvPolynomial ι ℂ)) := by
  simp [zeroLocus]

/-! ### The varieties -/

private noncomputable def SX : Set (MvPolynomial (Fin 4) ℂ) := {X 0 * X 2, X 1 * X 3}
private noncomputable def SY : Set (MvPolynomial (Fin 4) ℂ) :=
  {X 2 * X 3, X 2 * X 2 + X 3 * X 3 - X 0 * X 1}
private noncomputable def SF : Set (MvPolynomial (Fin 2) ℂ) := {X 0 * X 1}

private def Xs : Set (Proj (Fin 4)) := zeroLocus SX
private def Ys : Set (Proj (Fin 4)) := zeroLocus SY
private def Fs : Set (Proj (Fin 2)) := zeroLocus SF

private lemma memX (p : Proj (Fin 4)) :
    p ∈ Xs ↔ p.rep 0 * p.rep 2 = 0 ∧ p.rep 1 * p.rep 3 = 0 := by
  simp [Xs, SX, zeroLocus, -mul_eq_zero]

private lemma memY (p : Proj (Fin 4)) :
    p ∈ Ys ↔ p.rep 2 * p.rep 3 = 0 ∧
      p.rep 2 * p.rep 2 + p.rep 3 * p.rep 3 - p.rep 0 * p.rep 1 = 0 := by
  simp [Ys, SY, zeroLocus, -mul_eq_zero]

private lemma memF (p : Proj (Fin 2)) : p ∈ Fs ↔ p.rep 0 * p.rep 1 = 0 := by
  simp [Fs, SF, zeroLocus, -mul_eq_zero]

private lemma memX_mk (v : Fin 4 → ℂ) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ Xs ↔ v 0 * v 2 = 0 ∧ v 1 * v 3 = 0 := by
  obtain ⟨a, ha, h⟩ := rep_mk v hv
  rw [memX, h]
  simp only [Pi.smul_apply, smul_eq_mul]
  have e1 : a * v 0 * (a * v 2) = a ^ 2 * (v 0 * v 2) := by ring
  have e2 : a * v 1 * (a * v 3) = a ^ 2 * (v 1 * v 3) := by ring
  rw [e1, e2]
  simp [ha]

private lemma memY_mk (v : Fin 4 → ℂ) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ Ys ↔ v 2 * v 3 = 0 ∧ v 2 * v 2 + v 3 * v 3 - v 0 * v 1 = 0 := by
  obtain ⟨a, ha, h⟩ := rep_mk v hv
  rw [memY, h]
  simp only [Pi.smul_apply, smul_eq_mul]
  have e1 : a * v 2 * (a * v 3) = a ^ 2 * (v 2 * v 3) := by ring
  have e2 : a * v 2 * (a * v 2) + a * v 3 * (a * v 3) - a * v 0 * (a * v 1) =
      a ^ 2 * (v 2 * v 2 + v 3 * v 3 - v 0 * v 1) := by ring
  rw [e1, e2]
  simp [ha]

private lemma memF_mk (v : Fin 2 → ℂ) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ Fs ↔ v 0 * v 1 = 0 := by
  obtain ⟨a, ha, h⟩ := rep_mk v hv
  rw [memF, h]
  simp only [Pi.smul_apply, smul_eq_mul]
  have e1 : a * v 0 * (a * v 1) = a ^ 2 * (v 0 * v 1) := by ring
  rw [e1]
  simp [ha]

private lemma rep_ne_mk {ι : Type} (v : ι → ℂ) (hv : v ≠ 0) (i : ι) :
    (Projectivization.mk ℂ v hv).rep i ≠ 0 ↔ v i ≠ 0 := by
  obtain ⟨a, ha, h⟩ := rep_mk v hv
  rw [h]
  simp [ha]

private lemma X_isVar : IsProjVariety Xs := by
  refine ⟨SX, ?_, rfl⟩
  intro f hf
  simp only [SX, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl
  · exact ⟨1 + 1, (isHomogeneous_X ℂ 0).mul (isHomogeneous_X ℂ 2)⟩
  · exact ⟨1 + 1, (isHomogeneous_X ℂ 1).mul (isHomogeneous_X ℂ 3)⟩

private lemma Y_isVar : IsProjVariety Ys := by
  refine ⟨SY, ?_, rfl⟩
  intro f hf
  simp only [SY, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl
  · exact ⟨1 + 1, (isHomogeneous_X ℂ 2).mul (isHomogeneous_X ℂ 3)⟩
  · exact ⟨1 + 1, (((isHomogeneous_X ℂ 2).mul (isHomogeneous_X ℂ 2)).add
      ((isHomogeneous_X ℂ 3).mul (isHomogeneous_X ℂ 3))).sub
      ((isHomogeneous_X ℂ 0).mul (isHomogeneous_X ℂ 1))⟩

private lemma F_isVar : IsProjVariety Fs := by
  refine ⟨SF, ?_, rfl⟩
  intro f hf
  simp only [SF, Set.mem_singleton_iff] at hf
  subst hf
  exact ⟨1 + 1, (isHomogeneous_X ℂ 0).mul (isHomogeneous_X ℂ 1)⟩

/-! ### The map `π` -/

private noncomputable def gπ : Fin 4 → MvPolynomial (Fin 4) ℂ :=
  ![X 0 * X 0 + X 2 * X 2, X 1 * X 1 + X 3 * X 3, X 0 * X 1 + X 2 * X 3, X 0 * X 3 + X 1 * X 2]

private lemma gπ_hom (k : Fin 4) : (gπ k).IsHomogeneous (1 + 1) := by
  fin_cases k
  · exact ((isHomogeneous_X ℂ 0).mul (isHomogeneous_X ℂ 0)).add
      ((isHomogeneous_X ℂ 2).mul (isHomogeneous_X ℂ 2))
  · exact ((isHomogeneous_X ℂ 1).mul (isHomogeneous_X ℂ 1)).add
      ((isHomogeneous_X ℂ 3).mul (isHomogeneous_X ℂ 3))
  · exact ((isHomogeneous_X ℂ 0).mul (isHomogeneous_X ℂ 1)).add
      ((isHomogeneous_X ℂ 2).mul (isHomogeneous_X ℂ 3))
  · exact ((isHomogeneous_X ℂ 0).mul (isHomogeneous_X ℂ 3)).add
      ((isHomogeneous_X ℂ 1).mul (isHomogeneous_X ℂ 2))

private lemma eval_gπ0 (v : Fin 4 → ℂ) : eval v (gπ 0) = v 0 * v 0 + v 2 * v 2 := by
  simp [gπ]
private lemma eval_gπ1 (v : Fin 4 → ℂ) : eval v (gπ 1) = v 1 * v 1 + v 3 * v 3 := by
  simp [gπ]
private lemma eval_gπ2 (v : Fin 4 → ℂ) : eval v (gπ 2) = v 0 * v 1 + v 2 * v 3 := by
  simp [gπ]
private lemma eval_gπ3 (v : Fin 4 → ℂ) : eval v (gπ 3) = v 0 * v 3 + v 1 * v 2 := by
  simp [gπ]

private lemma gπ_ne (x : Xs) : (fun k => eval (x : Proj (Fin 4)).rep (gπ k)) ≠ 0 := by
  obtain ⟨h02, h13⟩ := (memX _).1 x.2
  have hr := (x : Proj (Fin 4)).rep_nonzero
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [eval_gπ0, eval_gπ1, Pi.zero_apply] at h0 h1
  obtain ⟨a0, a2⟩ := sq_sum_zero h02 h0
  obtain ⟨a1, a3⟩ := sq_sum_zero h13 h1
  apply hr
  funext i; fin_cases i <;> simp [a0, a1, a2, a3]

private noncomputable def πm (x : Xs) : Ys :=
  ⟨Projectivization.mk ℂ _ (gπ_ne x), by
    rw [memY_mk]
    obtain ⟨h02, h13⟩ := (memX _).1 x.2
    simp only [eval_gπ0, eval_gπ1, eval_gπ2, eval_gπ3]
    constructor
    · linear_combination ((x : Proj (Fin 4)).rep 0 * (x : Proj (Fin 4)).rep 0 +
        (x : Proj (Fin 4)).rep 2 * (x : Proj (Fin 4)).rep 2) * h13 +
        ((x : Proj (Fin 4)).rep 1 * (x : Proj (Fin 4)).rep 1 +
        (x : Proj (Fin 4)).rep 3 * (x : Proj (Fin 4)).rep 3) * h02
    · linear_combination 4 * (x : Proj (Fin 4)).rep 1 * (x : Proj (Fin 4)).rep 3 * h02⟩

private lemma πm_coe (x : Xs) :
    ((πm x : Ys) : Proj (Fin 4)) = Projectivization.mk ℂ _ (gπ_ne x) := rfl

private lemma πm_reg : IsRegular Xs Ys πm := by
  intro a
  exact ⟨{1}, 1 + 1, gπ, homog_one, not_mem_one _, gπ_hom, fun x _ => ⟨gπ_ne x, rfl⟩⟩

private lemma prod_ne {ι κ : Type} (v : ι → ℂ) (w : κ → ℂ) (hv : v ≠ 0) (hw : w ≠ 0) :
    (fun ik : ι × κ => v ik.1 * w ik.2) ≠ 0 := by
  intro h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hw
  exact mul_ne_zero hi hk (congrFun h (i, k))

/-! ### Chart `A` : `{a ≠ 0}` -/

private noncomputable def gτA : Fin 2 → MvPolynomial (Fin 4) ℂ := ![X 0, X 2]
private noncomputable def gΦA : Fin 4 × Fin 2 → MvPolynomial (Fin 4) ℂ :=
  fun ij => gπ ij.1 * gτA ij.2
private noncomputable def gΨA : Fin 4 → MvPolynomial (Fin 4 × Fin 2) ℂ :=
  ![X (0, 0), X (2, 0) + X (3, 1), X (0, 1), X (3, 0) + X (2, 1)]
private noncomputable def TA : Set (MvPolynomial (Fin 4) ℂ) := {X 0}

private lemma notZA (q : Proj (Fin 4)) : q ∈ (zeroLocus TA)ᶜ ↔ q.rep 0 ≠ 0 := by
  simp [TA, zeroLocus]

private lemma memPA (p : Proj (Fin 4)) :
    p ∈ preimageIn Xs Ys πm (zeroLocus TA)ᶜ ↔
      p ∈ Xs ∧ p.rep 0 * p.rep 0 + p.rep 2 * p.rep 2 ≠ 0 := by
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨h, ?_⟩
    rw [πm_coe, notZA, rep_ne_mk] at h'
    simpa [eval_gπ0] using h'
  · rintro ⟨h, h'⟩
    refine ⟨h, ?_⟩
    rw [πm_coe, notZA, rep_ne_mk]
    simpa [eval_gπ0] using h'

private lemma memPA_mk (v : Fin 4 → ℂ) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ preimageIn Xs Ys πm (zeroLocus TA)ᶜ ↔
      (v 0 * v 2 = 0 ∧ v 1 * v 3 = 0) ∧ v 0 * v 0 + v 2 * v 2 ≠ 0 := by
  rw [memPA, memX_mk]
  obtain ⟨a, ha, h⟩ := rep_mk v hv
  rw [h]
  simp only [Pi.smul_apply, smul_eq_mul]
  have e : a * v 0 * (a * v 0) + a * v 2 * (a * v 2) = a ^ 2 * (v 0 * v 0 + v 2 * v 2) := by ring
  rw [e]
  simp [ha]

private lemma τA_ne (x : preimageIn Xs Ys πm (zeroLocus TA)ᶜ) :
    (![(x : Proj (Fin 4)).rep 0, (x : Proj (Fin 4)).rep 2] : Fin 2 → ℂ) ≠ 0 := by
  have h := ((memPA _).1 x.2).2
  intro h0
  apply h
  have a0 := congrFun h0 0
  have a1 := congrFun h0 1
  simp at a0 a1
  simp [a0, a1]

private lemma gΦA_ne (x : preimageIn Xs Ys πm (zeroLocus TA)ᶜ) :
    (fun ij => eval (x : Proj (Fin 4)).rep (gΦA ij)) ≠ 0 := by
  have h := ((memPA _).1 x.2).2
  intro h0
  have a0 := congrFun h0 (0, 0)
  have a1 := congrFun h0 (0, 1)
  simp only [gΦA, gτA, map_mul, eval_gπ0, Matrix.cons_val_zero, Matrix.cons_val_one,
    eval_X, Pi.zero_apply] at a0 a1
  have b0 := (mul_eq_zero.1 a0).resolve_left h
  have b1 := (mul_eq_zero.1 a1).resolve_left h
  apply h
  rw [b0, b1]
  ring

private lemma ΦA_eq (x : preimageIn Xs Ys πm (zeroLocus TA)ᶜ) :
    Projectivization.mk ℂ _ (gΦA_ne x) =
      segre ((πm ⟨x.1, x.2.1⟩ : Ys) : Proj (Fin 4)) (Projectivization.mk ℂ _ (τA_ne x)) := by
  rw [πm_coe, segre_mk _ _ _ _ (prod_ne _ _ (gπ_ne _) (τA_ne x))]
  apply mk_eq _ _ _ _ 1
  funext ij
  obtain ⟨i, j⟩ := ij
  fin_cases j <;> simp [gΦA, gτA]

private noncomputable def ΦA (x : preimageIn Xs Ys πm (zeroLocus TA)ᶜ) :
    segreProd (Ys ∩ (zeroLocus TA)ᶜ) Fs :=
  ⟨Projectivization.mk ℂ _ (gΦA_ne x), ((πm ⟨x.1, x.2.1⟩ : Ys) : Proj (Fin 4)),
    ⟨(πm ⟨x.1, x.2.1⟩).2, x.2.2⟩, Projectivization.mk ℂ _ (τA_ne x),
    (memF_mk _ _).2 (by simpa using ((memX _).1 x.2.1).1), ΦA_eq x⟩

private lemma SA_rep (z : segreProd (Ys ∩ (zeroLocus TA)ᶜ) Fs) :
    ∃ (u : Fin 4 → ℂ) (f : Fin 2 → ℂ) (hne : (fun ik : Fin 4 × Fin 2 => u ik.1 * f ik.2) ≠ 0),
      (z : Proj (Fin 4 × Fin 2)) = Projectivization.mk ℂ _ hne ∧ f ≠ 0 ∧
      u 2 * u 3 = 0 ∧ u 2 * u 2 + u 3 * u 3 - u 0 * u 1 = 0 ∧ u 0 ≠ 0 ∧ f 0 * f 1 = 0 := by
  obtain ⟨a, ⟨haY, haU⟩, b, hbF, hz⟩ := z.2
  exact ⟨a.rep, b.rep, prod_ne _ _ a.rep_nonzero b.rep_nonzero, hz, b.rep_nonzero,
    ((memY a).1 haY).1, ((memY a).1 haY).2, (notZA a).1 haU, (memF b).1 hbF⟩

private lemma gΨA_ne (z : segreProd (Ys ∩ (zeroLocus TA)ᶜ) Fs) :
    (fun k => eval (z : Proj (Fin 4 × Fin 2)).rep (gΨA k)) ≠ 0 := by
  obtain ⟨u, f, hne, hz, hf, -, -, hu0, -⟩ := SA_rep z
  obtain ⟨c, hc, hr⟩ := rep_mk _ hne
  rw [hz, hr]
  intro h
  have h0 := congrFun h 0
  have h2 := congrFun h 2
  simp [gΨA, hc, hu0] at h0 h2
  apply hf
  funext i; fin_cases i <;> simp [h0, h2]

private lemma ΨA_mem (z : segreProd (Ys ∩ (zeroLocus TA)ᶜ) Fs) :
    Projectivization.mk ℂ _ (gΨA_ne z) ∈ preimageIn Xs Ys πm (zeroLocus TA)ᶜ := by
  obtain ⟨u, f, hne, hz, hf, hY1, hY2, hu0, hF⟩ := SA_rep z
  obtain ⟨c, hc, hr⟩ := rep_mk _ hne
  have hff := ff_ne f hf hF
  rw [memPA_mk]
  simp only [hz, hr, gΨA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, map_add, eval_X, Pi.smul_apply,
    smul_eq_mul]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · linear_combination c ^ 2 * u 0 ^ 2 * hF
  · linear_combination c ^ 2 * ((f 0 ^ 2 + f 1 ^ 2) * hY1 + (u 2 ^ 2 + u 3 ^ 2) * hF)
  · intro h
    apply mul_ne_zero (pow_ne_zero 2 (mul_ne_zero hc hu0)) hff
    linear_combination h

private noncomputable def ΨA (z : segreProd (Ys ∩ (zeroLocus TA)ᶜ) Fs) :
    preimageIn Xs Ys πm (zeroLocus TA)ᶜ :=
  ⟨Projectivization.mk ℂ _ (gΨA_ne z), ΨA_mem z⟩

private lemma ΨA_ΦA (x : preimageIn Xs Ys πm (zeroLocus TA)ᶜ) : ΨA (ΦA x) = x := by
  apply Subtype.ext
  show Projectivization.mk ℂ _ (gΨA_ne (ΦA x)) = (x : Proj (Fin 4))
  obtain ⟨h02, -⟩ := (memX _).1 ((memPA _).1 x.2).1
  obtain ⟨c, hc, hr⟩ := rep_mk _ (gΦA_ne x)
  have hr' : ((ΦA x : segreProd (Ys ∩ (zeroLocus TA)ᶜ) Fs) : Proj (Fin 4 × Fin 2)).rep =
      c • (fun ij => eval (x : Proj (Fin 4)).rep (gΦA ij)) := hr
  conv_rhs => rw [← Projectivization.mk_rep (x : Proj (Fin 4))]
  apply mk_eq _ _ _ _ (c * ((x : Proj (Fin 4)).rep 0 * (x : Proj (Fin 4)).rep 0 +
    (x : Proj (Fin 4)).rep 2 * (x : Proj (Fin 4)).rep 2))
  rw [hr']
  funext k
  fin_cases k <;>
    simp only [gΨA, gΦA, gτA, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, map_add,
      map_mul, eval_X, Pi.smul_apply, smul_eq_mul, eval_gπ0, eval_gπ2, eval_gπ3] <;>
    first
    | ring1
    | linear_combination (-2 * c * (x : Proj (Fin 4)).rep 3) * h02
    | linear_combination (2 * c * (x : Proj (Fin 4)).rep 3) * h02
    | linear_combination (-2 * c * (x : Proj (Fin 4)).rep 1) * h02

private lemma ΦA_ΨA (z : segreProd (Ys ∩ (zeroLocus TA)ᶜ) Fs) : ΦA (ΨA z) = z := by
  apply Subtype.ext
  show Projectivization.mk ℂ _ (gΦA_ne (ΨA z)) = (z : Proj (Fin 4 × Fin 2))
  obtain ⟨u, f, hne, hz, hf, hY1, hY2, hu0, hF⟩ := SA_rep z
  obtain ⟨c, hc, hr⟩ := rep_mk _ hne
  obtain ⟨c', hc', hr'⟩ := rep_mk _ (gΨA_ne z)
  have e1 : ((ΨA z : preimageIn Xs Ys πm (zeroLocus TA)ᶜ) : Proj (Fin 4)).rep =
      c' • (fun k => eval (z : Proj (Fin 4 × Fin 2)).rep (gΨA k)) := hr'
  conv_rhs => rw [hz]
  apply mk_eq _ _ _ _ (c' ^ 3 * c ^ 3 * u 0 ^ 2 * (f 0 * f 0 + f 1 * f 1))
  rw [e1, hz, hr]
  funext ij
  obtain ⟨i, j⟩ := ij
  fin_cases i <;> fin_cases j <;>
    simp only [gΨA, gΦA, gτA, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, map_add, map_mul, eval_X, Pi.smul_apply, smul_eq_mul,
      eval_gπ0, eval_gπ1, eval_gπ2, eval_gπ3] <;>
    first
    | ring1
    | linear_combination (-(c' * c) ^ 3 * u 0 * f 0) *
        ((f 0 * f 0 + f 1 * f 1) * hY2 + 4 * f 0 * f 1 * hY1)
    | linear_combination (-(c' * c) ^ 3 * u 0 * f 1) *
        ((f 0 * f 0 + f 1 * f 1) * hY2 + 4 * f 0 * f 1 * hY1)
    | linear_combination (-(c' * c) ^ 3 * u 0 * f 0) * (2 * u 0 * u 3 * hF)
    | linear_combination (-(c' * c) ^ 3 * u 0 * f 1) * (2 * u 0 * u 3 * hF)
    | linear_combination (-(c' * c) ^ 3 * u 0 * f 0) * (2 * u 0 * u 2 * hF)
    | linear_combination (-(c' * c) ^ 3 * u 0 * f 1) * (2 * u 0 * u 2 * hF)

private lemma ΦA_reg : IsRegular _ _ ΦA := by
  intro a
  refine ⟨{1}, 1 + 1 + 1, gΦA, homog_one, not_mem_one _, ?_, fun x _ => ⟨gΦA_ne x, rfl⟩⟩
  rintro ⟨i, j⟩
  fin_cases j
  · exact (gπ_hom i).mul (isHomogeneous_X ℂ 0)
  · exact (gπ_hom i).mul (isHomogeneous_X ℂ 2)

private lemma ΨA_reg : IsRegular _ _ ΨA := by
  intro a
  refine ⟨{1}, 1, gΨA, homog_one, not_mem_one _, ?_, fun x _ => ⟨gΨA_ne x, rfl⟩⟩
  intro k
  fin_cases k
  · exact isHomogeneous_X ℂ _
  · exact (isHomogeneous_X ℂ _).add (isHomogeneous_X ℂ _)
  · exact isHomogeneous_X ℂ _
  · exact (isHomogeneous_X ℂ _).add (isHomogeneous_X ℂ _)

private lemma ΦA_compat (x : preimageIn Xs Ys πm (zeroLocus TA)ᶜ) :
    ∃ f ∈ Fs, ((ΦA x : segreProd (Ys ∩ (zeroLocus TA)ᶜ) Fs) : Proj (Fin 4 × Fin 2)) =
      segre ((πm ⟨x.1, x.2.1⟩ : Ys) : Proj (Fin 4)) f :=
  ⟨Projectivization.mk ℂ _ (τA_ne x), (memF_mk _ _).2 (by simpa using ((memX _).1 x.2.1).1),
    ΦA_eq x⟩

/-! ### Chart `B` : `{b ≠ 0}` -/

private noncomputable def gτB : Fin 2 → MvPolynomial (Fin 4) ℂ := ![X 1, X 3]
private noncomputable def gΦB : Fin 4 × Fin 2 → MvPolynomial (Fin 4) ℂ :=
  fun ij => gπ ij.1 * gτB ij.2
private noncomputable def gΨB : Fin 4 → MvPolynomial (Fin 4 × Fin 2) ℂ :=
  ![X (2, 0) + X (3, 1), X (1, 0), X (3, 0) + X (2, 1), X (1, 1)]
private noncomputable def TB : Set (MvPolynomial (Fin 4) ℂ) := {X 1}

private lemma notZB (q : Proj (Fin 4)) : q ∈ (zeroLocus TB)ᶜ ↔ q.rep 1 ≠ 0 := by
  simp [TB, zeroLocus]

private lemma memPB (p : Proj (Fin 4)) :
    p ∈ preimageIn Xs Ys πm (zeroLocus TB)ᶜ ↔
      p ∈ Xs ∧ p.rep 1 * p.rep 1 + p.rep 3 * p.rep 3 ≠ 0 := by
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨h, ?_⟩
    rw [πm_coe, notZB, rep_ne_mk] at h'
    simpa [eval_gπ1] using h'
  · rintro ⟨h, h'⟩
    refine ⟨h, ?_⟩
    rw [πm_coe, notZB, rep_ne_mk]
    simpa [eval_gπ1] using h'

private lemma memPB_mk (v : Fin 4 → ℂ) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ preimageIn Xs Ys πm (zeroLocus TB)ᶜ ↔
      (v 0 * v 2 = 0 ∧ v 1 * v 3 = 0) ∧ v 1 * v 1 + v 3 * v 3 ≠ 0 := by
  rw [memPB, memX_mk]
  obtain ⟨a, ha, h⟩ := rep_mk v hv
  rw [h]
  simp only [Pi.smul_apply, smul_eq_mul]
  have e : a * v 1 * (a * v 1) + a * v 3 * (a * v 3) = a ^ 2 * (v 1 * v 1 + v 3 * v 3) := by ring
  rw [e]
  simp [ha]

private lemma τB_ne (x : preimageIn Xs Ys πm (zeroLocus TB)ᶜ) :
    (![(x : Proj (Fin 4)).rep 1, (x : Proj (Fin 4)).rep 3] : Fin 2 → ℂ) ≠ 0 := by
  have h := ((memPB _).1 x.2).2
  intro h0
  apply h
  have a0 := congrFun h0 0
  have a1 := congrFun h0 1
  simp at a0 a1
  simp [a0, a1]

private lemma gΦB_ne (x : preimageIn Xs Ys πm (zeroLocus TB)ᶜ) :
    (fun ij => eval (x : Proj (Fin 4)).rep (gΦB ij)) ≠ 0 := by
  have h := ((memPB _).1 x.2).2
  intro h0
  have a0 := congrFun h0 (1, 0)
  have a1 := congrFun h0 (1, 1)
  simp only [gΦB, gτB, map_mul, eval_gπ1, Matrix.cons_val_zero, Matrix.cons_val_one,
    eval_X, Pi.zero_apply] at a0 a1
  have b0 := (mul_eq_zero.1 a0).resolve_left h
  have b1 := (mul_eq_zero.1 a1).resolve_left h
  apply h
  rw [b0, b1]
  ring

private lemma ΦB_eq (x : preimageIn Xs Ys πm (zeroLocus TB)ᶜ) :
    Projectivization.mk ℂ _ (gΦB_ne x) =
      segre ((πm ⟨x.1, x.2.1⟩ : Ys) : Proj (Fin 4)) (Projectivization.mk ℂ _ (τB_ne x)) := by
  rw [πm_coe, segre_mk _ _ _ _ (prod_ne _ _ (gπ_ne _) (τB_ne x))]
  apply mk_eq _ _ _ _ 1
  funext ij
  obtain ⟨i, j⟩ := ij
  fin_cases j <;> simp [gΦB, gτB]

private noncomputable def ΦB (x : preimageIn Xs Ys πm (zeroLocus TB)ᶜ) :
    segreProd (Ys ∩ (zeroLocus TB)ᶜ) Fs :=
  ⟨Projectivization.mk ℂ _ (gΦB_ne x), ((πm ⟨x.1, x.2.1⟩ : Ys) : Proj (Fin 4)),
    ⟨(πm ⟨x.1, x.2.1⟩).2, x.2.2⟩, Projectivization.mk ℂ _ (τB_ne x),
    (memF_mk _ _).2 (by simpa using ((memX _).1 x.2.1).2), ΦB_eq x⟩

private lemma SB_rep (z : segreProd (Ys ∩ (zeroLocus TB)ᶜ) Fs) :
    ∃ (u : Fin 4 → ℂ) (f : Fin 2 → ℂ) (hne : (fun ik : Fin 4 × Fin 2 => u ik.1 * f ik.2) ≠ 0),
      (z : Proj (Fin 4 × Fin 2)) = Projectivization.mk ℂ _ hne ∧ f ≠ 0 ∧
      u 2 * u 3 = 0 ∧ u 2 * u 2 + u 3 * u 3 - u 0 * u 1 = 0 ∧ u 1 ≠ 0 ∧ f 0 * f 1 = 0 := by
  obtain ⟨a, ⟨haY, haU⟩, b, hbF, hz⟩ := z.2
  exact ⟨a.rep, b.rep, prod_ne _ _ a.rep_nonzero b.rep_nonzero, hz, b.rep_nonzero,
    ((memY a).1 haY).1, ((memY a).1 haY).2, (notZB a).1 haU, (memF b).1 hbF⟩

private lemma gΨB_ne (z : segreProd (Ys ∩ (zeroLocus TB)ᶜ) Fs) :
    (fun k => eval (z : Proj (Fin 4 × Fin 2)).rep (gΨB k)) ≠ 0 := by
  obtain ⟨u, f, hne, hz, hf, -, -, hu1, -⟩ := SB_rep z
  obtain ⟨c, hc, hr⟩ := rep_mk _ hne
  rw [hz, hr]
  intro h
  have h1 := congrFun h 1
  have h3 := congrFun h 3
  simp [gΨB, hc, hu1] at h1 h3
  apply hf
  funext i; fin_cases i <;> simp [h1, h3]

private lemma ΨB_mem (z : segreProd (Ys ∩ (zeroLocus TB)ᶜ) Fs) :
    Projectivization.mk ℂ _ (gΨB_ne z) ∈ preimageIn Xs Ys πm (zeroLocus TB)ᶜ := by
  obtain ⟨u, f, hne, hz, hf, hY1, hY2, hu1, hF⟩ := SB_rep z
  obtain ⟨c, hc, hr⟩ := rep_mk _ hne
  have hff := ff_ne f hf hF
  rw [memPB_mk]
  simp only [hz, hr, gΨB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, map_add, eval_X, Pi.smul_apply,
    smul_eq_mul]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · linear_combination c ^ 2 * ((f 0 ^ 2 + f 1 ^ 2) * hY1 + (u 2 ^ 2 + u 3 ^ 2) * hF)
  · linear_combination c ^ 2 * u 1 ^ 2 * hF
  · intro h
    apply mul_ne_zero (pow_ne_zero 2 (mul_ne_zero hc hu1)) hff
    linear_combination h

private noncomputable def ΨB (z : segreProd (Ys ∩ (zeroLocus TB)ᶜ) Fs) :
    preimageIn Xs Ys πm (zeroLocus TB)ᶜ :=
  ⟨Projectivization.mk ℂ _ (gΨB_ne z), ΨB_mem z⟩

private lemma ΨB_ΦB (x : preimageIn Xs Ys πm (zeroLocus TB)ᶜ) : ΨB (ΦB x) = x := by
  apply Subtype.ext
  show Projectivization.mk ℂ _ (gΨB_ne (ΦB x)) = (x : Proj (Fin 4))
  obtain ⟨-, h13⟩ := (memX _).1 ((memPB _).1 x.2).1
  obtain ⟨c, hc, hr⟩ := rep_mk _ (gΦB_ne x)
  have hr' : ((ΦB x : segreProd (Ys ∩ (zeroLocus TB)ᶜ) Fs) : Proj (Fin 4 × Fin 2)).rep =
      c • (fun ij => eval (x : Proj (Fin 4)).rep (gΦB ij)) := hr
  conv_rhs => rw [← Projectivization.mk_rep (x : Proj (Fin 4))]
  apply mk_eq _ _ _ _ (c * ((x : Proj (Fin 4)).rep 1 * (x : Proj (Fin 4)).rep 1 +
    (x : Proj (Fin 4)).rep 3 * (x : Proj (Fin 4)).rep 3))
  rw [hr']
  funext k
  fin_cases k <;>
    simp only [gΨB, gΦB, gτB, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, map_add, map_mul, eval_X, Pi.smul_apply, smul_eq_mul,
      eval_gπ1, eval_gπ2, eval_gπ3] <;>
    first
    | ring1
    | linear_combination (-2 * c * (x : Proj (Fin 4)).rep 2) * h13
    | linear_combination (2 * c * (x : Proj (Fin 4)).rep 2) * h13
    | linear_combination (-2 * c * (x : Proj (Fin 4)).rep 0) * h13

private lemma ΦB_ΨB (z : segreProd (Ys ∩ (zeroLocus TB)ᶜ) Fs) : ΦB (ΨB z) = z := by
  apply Subtype.ext
  show Projectivization.mk ℂ _ (gΦB_ne (ΨB z)) = (z : Proj (Fin 4 × Fin 2))
  obtain ⟨u, f, hne, hz, hf, hY1, hY2, hu1, hF⟩ := SB_rep z
  obtain ⟨c, hc, hr⟩ := rep_mk _ hne
  obtain ⟨c', hc', hr'⟩ := rep_mk _ (gΨB_ne z)
  have e1 : ((ΨB z : preimageIn Xs Ys πm (zeroLocus TB)ᶜ) : Proj (Fin 4)).rep =
      c' • (fun k => eval (z : Proj (Fin 4 × Fin 2)).rep (gΨB k)) := hr'
  conv_rhs => rw [hz]
  apply mk_eq _ _ _ _ (c' ^ 3 * c ^ 3 * u 1 ^ 2 * (f 0 * f 0 + f 1 * f 1))
  rw [e1, hz, hr]
  funext ij
  obtain ⟨i, j⟩ := ij
  fin_cases i <;> fin_cases j <;>
    simp only [gΨB, gΦB, gτB, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, map_add, map_mul, eval_X, Pi.smul_apply, smul_eq_mul,
      eval_gπ0, eval_gπ1, eval_gπ2, eval_gπ3] <;>
    first
    | ring1
    | linear_combination (-(c' * c) ^ 3 * u 1 * f 0) *
        ((f 0 * f 0 + f 1 * f 1) * hY2 + 4 * f 0 * f 1 * hY1)
    | linear_combination (-(c' * c) ^ 3 * u 1 * f 1) *
        ((f 0 * f 0 + f 1 * f 1) * hY2 + 4 * f 0 * f 1 * hY1)
    | linear_combination (-(c' * c) ^ 3 * u 1 * f 0) * (2 * u 1 * u 3 * hF)
    | linear_combination (-(c' * c) ^ 3 * u 1 * f 1) * (2 * u 1 * u 3 * hF)
    | linear_combination (-(c' * c) ^ 3 * u 1 * f 0) * (2 * u 1 * u 2 * hF)
    | linear_combination (-(c' * c) ^ 3 * u 1 * f 1) * (2 * u 1 * u 2 * hF)

private lemma ΦB_reg : IsRegular _ _ ΦB := by
  intro a
  refine ⟨{1}, 1 + 1 + 1, gΦB, homog_one, not_mem_one _, ?_, fun x _ => ⟨gΦB_ne x, rfl⟩⟩
  rintro ⟨i, j⟩
  fin_cases j
  · exact (gπ_hom i).mul (isHomogeneous_X ℂ 1)
  · exact (gπ_hom i).mul (isHomogeneous_X ℂ 3)

private lemma ΨB_reg : IsRegular _ _ ΨB := by
  intro a
  refine ⟨{1}, 1, gΨB, homog_one, not_mem_one _, ?_, fun x _ => ⟨gΨB_ne x, rfl⟩⟩
  intro k
  fin_cases k
  · exact (isHomogeneous_X ℂ _).add (isHomogeneous_X ℂ _)
  · exact isHomogeneous_X ℂ _
  · exact (isHomogeneous_X ℂ _).add (isHomogeneous_X ℂ _)
  · exact isHomogeneous_X ℂ _

private lemma ΦB_compat (x : preimageIn Xs Ys πm (zeroLocus TB)ᶜ) :
    ∃ f ∈ Fs, ((ΦB x : segreProd (Ys ∩ (zeroLocus TB)ᶜ) Fs) : Proj (Fin 4 × Fin 2)) =
      segre ((πm ⟨x.1, x.2.1⟩ : Ys) : Proj (Fin 4)) f :=
  ⟨Projectivization.mk ℂ _ (τB_ne x), (memF_mk _ _).2 (by simpa using ((memX _).1 x.2.1).2),
    ΦB_eq x⟩

private lemma homTA : IsHomogSet TA := by
  intro f hf
  rw [TA, Set.mem_singleton_iff] at hf
  exact ⟨1, hf ▸ isHomogeneous_X ℂ 0⟩

private lemma homTB : IsHomogSet TB := by
  intro f hf
  rw [TB, Set.mem_singleton_iff] at hf
  exact ⟨1, hf ▸ isHomogeneous_X ℂ 1⟩

private lemma fib : IsZariskiLocTriv Xs Ys Fs πm := by
  refine ⟨πm_reg, fun y => ?_⟩
  by_cases h : (y : Proj (Fin 4)).rep 0 = 0
  · have h1 : (y : Proj (Fin 4)).rep 1 ≠ 0 := by
      intro h1
      obtain ⟨hY1, hY2⟩ := (memY _).1 y.2
      rw [h, h1] at hY2
      obtain ⟨h2, h3⟩ := sq_sum_zero hY1 (by linear_combination hY2)
      apply (y : Proj (Fin 4)).rep_nonzero
      funext i; fin_cases i <;> simp [h, h1, h2, h3]
    exact ⟨TB, homTB, (notZB _).2 h1, ΦB, ΨB, ΨB_ΦB, ΦB_ΨB, ΦB_reg, ΨB_reg, ΦB_compat⟩
  · exact ⟨TA, homTA, (notZA _).2 h, ΦA, ΨA, ΨA_ΦA, ΦA_ΨA, ΦA_reg, ΨA_reg, ΦA_compat⟩

/-! ### Topology: path components -/

private lemma cont_mk {ι Z : Type} [TopologicalSpace Z] (g : Z → ι → ℂ) (hg : Continuous g)
    (hne : ∀ z, g z ≠ 0) :
    @Continuous Z (Proj ι) _ (projTop ι) (fun z => Projectivization.mk ℂ (g z) (hne z)) := by
  let _i : TopologicalSpace (Proj ι) := projTop ι
  exact (continuous_coinduced_rng
    (f := fun v : {v : ι → ℂ // v ≠ 0} => Projectivization.mk ℂ v.1 v.2)).comp
    (hg.subtype_mk hne)

private lemma pc_S2 : PathConnectedSpace {w : Fin 2 → ℂ // w ≠ 0} := by
  have h : IsPathConnected ({0}ᶜ : Set (Fin 2 → ℂ)) :=
    isPathConnected_compl_singleton_of_one_lt_rank (by
      rw [← Module.finrank_eq_rank, Module.finrank_pi_fintype]
      simp [Complex.finrank_real_complex]) 0
  exact isPathConnected_iff_pathConnectedSpace.1 h

private lemma range_pc {ι : Type} (g : (Fin 2 → ℂ) → ι → ℂ) (hg : Continuous g)
    (hne : ∀ w : {w : Fin 2 → ℂ // w ≠ 0}, g w.1 ≠ 0) :
    @IsPathConnected _ (projTop ι)
      (Set.range fun w : {w : Fin 2 → ℂ // w ≠ 0} => Projectivization.mk ℂ (g w.1) (hne w)) := by
  let _i : TopologicalSpace (Proj ι) := projTop ι
  have := pc_S2
  exact isPathConnected_range (cont_mk (fun w : {w : Fin 2 → ℂ // w ≠ 0} => g w.1)
    (hg.comp continuous_subtype_val) hne)

private lemma ne2 (w : {w : Fin 2 → ℂ // w ≠ 0}) : w.1 0 ≠ 0 ∨ w.1 1 ≠ 0 := by
  by_contra h
  simp only [not_or, ne_eq, not_not] at h
  apply w.2
  funext i; fin_cases i <;> simp [h.1, h.2]

private noncomputable def ℓ01 (w : Fin 2 → ℂ) : Fin 4 → ℂ := ![w 0, w 1, 0, 0]
private noncomputable def ℓ12 (w : Fin 2 → ℂ) : Fin 4 → ℂ := ![0, w 0, w 1, 0]
private noncomputable def ℓ23 (w : Fin 2 → ℂ) : Fin 4 → ℂ := ![0, 0, w 0, w 1]
private noncomputable def ℓ30 (w : Fin 2 → ℂ) : Fin 4 → ℂ := ![w 1, 0, 0, w 0]

private lemma ℓ01_ne (w : {w : Fin 2 → ℂ // w ≠ 0}) : ℓ01 w.1 ≠ 0 := by
  intro h
  rcases ne2 w with h' | h'
  · exact h' (by simpa [ℓ01] using congrFun h 0)
  · exact h' (by simpa [ℓ01] using congrFun h 1)
private lemma ℓ12_ne (w : {w : Fin 2 → ℂ // w ≠ 0}) : ℓ12 w.1 ≠ 0 := by
  intro h
  rcases ne2 w with h' | h'
  · exact h' (by simpa [ℓ12] using congrFun h 1)
  · exact h' (by simpa [ℓ12] using congrFun h 2)
private lemma ℓ23_ne (w : {w : Fin 2 → ℂ // w ≠ 0}) : ℓ23 w.1 ≠ 0 := by
  intro h
  rcases ne2 w with h' | h'
  · exact h' (by simpa [ℓ23] using congrFun h 2)
  · exact h' (by simpa [ℓ23] using congrFun h 3)
private lemma ℓ30_ne (w : {w : Fin 2 → ℂ // w ≠ 0}) : ℓ30 w.1 ≠ 0 := by
  intro h
  rcases ne2 w with h' | h'
  · exact h' (by simpa [ℓ30] using congrFun h 3)
  · exact h' (by simpa [ℓ30] using congrFun h 0)

private lemma cont_vec4 (a b c d : (Fin 2 → ℂ) → ℂ) (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hd : Continuous d) :
    Continuous fun w => (![a w, b w, c w, d w] : Fin 4 → ℂ) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd

private lemma w2_ne (a b : ℂ) (h : a ≠ 0 ∨ b ≠ 0) : (![a, b] : Fin 2 → ℂ) ≠ 0 := by
  intro h'
  rcases h with h | h
  · exact h (by simpa using congrFun h' 0)
  · exact h (by simpa using congrFun h' 1)

private lemma Xs_pc : @IsPathConnected _ (projTop (Fin 4)) Xs := by
  let _i : TopologicalSpace (Proj (Fin 4)) := projTop (Fin 4)
  have P01 := range_pc ℓ01 (cont_vec4 _ _ _ _ (continuous_apply 0) (continuous_apply 1)
    continuous_const continuous_const) ℓ01_ne
  have P12 := range_pc ℓ12 (cont_vec4 _ _ _ _ continuous_const (continuous_apply 0)
    (continuous_apply 1) continuous_const) ℓ12_ne
  have P23 := range_pc ℓ23 (cont_vec4 _ _ _ _ continuous_const continuous_const
    (continuous_apply 0) (continuous_apply 1)) ℓ23_ne
  have P30 := range_pc ℓ30 (cont_vec4 _ _ _ _ (continuous_apply 1) continuous_const
    continuous_const (continuous_apply 0)) ℓ30_ne
  have e10 : (![0, 1] : Fin 2 → ℂ) ≠ 0 := w2_ne 0 1 (Or.inr one_ne_zero)
  have e01 : (![1, 0] : Fin 2 → ℂ) ≠ 0 := w2_ne 1 0 (Or.inl one_ne_zero)
  have hX : Xs = ((Set.range fun w : {w : Fin 2 → ℂ // w ≠ 0} =>
        Projectivization.mk ℂ (ℓ01 w.1) (ℓ01_ne w)) ∪
      (Set.range fun w : {w : Fin 2 → ℂ // w ≠ 0} =>
        Projectivization.mk ℂ (ℓ12 w.1) (ℓ12_ne w)) ∪
      (Set.range fun w : {w : Fin 2 → ℂ // w ≠ 0} =>
        Projectivization.mk ℂ (ℓ23 w.1) (ℓ23_ne w))) ∪
      (Set.range fun w : {w : Fin 2 → ℂ // w ≠ 0} =>
        Projectivization.mk ℂ (ℓ30 w.1) (ℓ30_ne w)) := by
    ext p
    constructor
    · intro hp
      obtain ⟨h02, h13⟩ := (memX p).1 hp
      have hr := p.rep_nonzero
      have hp' := Projectivization.mk_rep p
      rcases mul_eq_zero.1 h02 with a | a <;> rcases mul_eq_zero.1 h13 with b | b
      · -- r0 = 0, r1 = 0 : line 23
        have hw : (![p.rep 2, p.rep 3] : Fin 2 → ℂ) ≠ 0 := by
          intro h
          have c1 : p.rep 2 = 0 := by simpa using congrFun h 0
          have c2 : p.rep 3 = 0 := by simpa using congrFun h 1
          apply hr; funext i
          fin_cases i <;> simp [a, b, c1, c2]
        refine Or.inl (Or.inr ⟨⟨_, hw⟩, ?_⟩)
        conv_rhs => rw [← hp']
        apply mk_eq _ _ _ _ 1
        funext i; fin_cases i <;> simp [ℓ23, a, b]
      · -- r0 = 0, r3 = 0 : line 12
        have hw : (![p.rep 1, p.rep 2] : Fin 2 → ℂ) ≠ 0 := by
          intro h
          have c1 : p.rep 1 = 0 := by simpa using congrFun h 0
          have c2 : p.rep 2 = 0 := by simpa using congrFun h 1
          apply hr; funext i
          fin_cases i <;> simp [a, b, c1, c2]
        refine Or.inl (Or.inl (Or.inr ⟨⟨_, hw⟩, ?_⟩))
        conv_rhs => rw [← hp']
        apply mk_eq _ _ _ _ 1
        funext i; fin_cases i <;> simp [ℓ12, a, b]
      · -- r2 = 0, r1 = 0 : line 30
        have hw : (![p.rep 3, p.rep 0] : Fin 2 → ℂ) ≠ 0 := by
          intro h
          have c1 : p.rep 3 = 0 := by simpa using congrFun h 0
          have c2 : p.rep 0 = 0 := by simpa using congrFun h 1
          apply hr; funext i
          fin_cases i <;> simp [a, b, c1, c2]
        refine Or.inr ⟨⟨_, hw⟩, ?_⟩
        conv_rhs => rw [← hp']
        apply mk_eq _ _ _ _ 1
        funext i; fin_cases i <;> simp [ℓ30, a, b]
      · -- r2 = 0, r3 = 0 : line 01
        have hw : (![p.rep 0, p.rep 1] : Fin 2 → ℂ) ≠ 0 := by
          intro h
          have c1 : p.rep 0 = 0 := by simpa using congrFun h 0
          have c2 : p.rep 1 = 0 := by simpa using congrFun h 1
          apply hr; funext i
          fin_cases i <;> simp [a, b, c1, c2]
        refine Or.inl (Or.inl (Or.inl ⟨⟨_, hw⟩, ?_⟩))
        conv_rhs => rw [← hp']
        apply mk_eq _ _ _ _ 1
        funext i; fin_cases i <;> simp [ℓ01, a, b]
    · rintro (((⟨w, rfl⟩ | ⟨w, rfl⟩) | ⟨w, rfl⟩) | ⟨w, rfl⟩) <;>
        rw [memX_mk] <;> simp [ℓ01, ℓ12, ℓ23, ℓ30]
  rw [hX]
  refine ((P01.union P12 ?_).union P23 ?_).union P30 ?_
  · refine ⟨Projectivization.mk ℂ (ℓ01 ![0, 1]) (ℓ01_ne ⟨_, e10⟩), ⟨⟨_, e10⟩, rfl⟩,
      ⟨⟨_, e01⟩, ?_⟩⟩
    apply mk_eq _ _ _ _ 1
    funext i; fin_cases i <;> simp [ℓ01, ℓ12]
  · refine ⟨Projectivization.mk ℂ (ℓ12 ![0, 1]) (ℓ12_ne ⟨_, e10⟩),
      Or.inr ⟨⟨_, e10⟩, rfl⟩, ⟨⟨_, e01⟩, ?_⟩⟩
    apply mk_eq _ _ _ _ 1
    funext i; fin_cases i <;> simp [ℓ12, ℓ23]
  · refine ⟨Projectivization.mk ℂ (ℓ23 ![0, 1]) (ℓ23_ne ⟨_, e10⟩),
      Or.inr ⟨⟨_, e10⟩, rfl⟩, ⟨⟨_, e01⟩, ?_⟩⟩
    apply mk_eq _ _ _ _ 1
    funext i; fin_cases i <;> simp [ℓ23, ℓ30]

private noncomputable def κ1 (w : Fin 2 → ℂ) : Fin 4 → ℂ := ![w 0 * w 0, w 1 * w 1, w 0 * w 1, 0]
private noncomputable def κ2 (w : Fin 2 → ℂ) : Fin 4 → ℂ := ![w 0 * w 0, w 1 * w 1, 0, w 0 * w 1]

private lemma κ1_ne (w : {w : Fin 2 → ℂ // w ≠ 0}) : κ1 w.1 ≠ 0 := by
  intro h
  rcases ne2 w with h' | h'
  · exact h' (by simpa [κ1] using congrFun h 0)
  · exact h' (by simpa [κ1] using congrFun h 1)
private lemma κ2_ne (w : {w : Fin 2 → ℂ // w ≠ 0}) : κ2 w.1 ≠ 0 := by
  intro h
  rcases ne2 w with h' | h'
  · exact h' (by simpa [κ2] using congrFun h 0)
  · exact h' (by simpa [κ2] using congrFun h 1)

private lemma Ys_pc : @IsPathConnected _ (projTop (Fin 4)) Ys := by
  let _i : TopologicalSpace (Proj (Fin 4)) := projTop (Fin 4)
  have c0 : Continuous fun w : Fin 2 → ℂ => w 0 := continuous_apply 0
  have c1 : Continuous fun w : Fin 2 → ℂ => w 1 := continuous_apply 1
  have P1 := range_pc κ1 (cont_vec4 _ _ _ _ (c0.mul c0) (c1.mul c1) (c0.mul c1)
    continuous_const) κ1_ne
  have P2 := range_pc κ2 (cont_vec4 _ _ _ _ (c0.mul c0) (c1.mul c1) continuous_const
    (c0.mul c1)) κ2_ne
  have e01 : (![1, 0] : Fin 2 → ℂ) ≠ 0 := w2_ne 1 0 (Or.inl one_ne_zero)
  have hY : Ys = (Set.range fun w : {w : Fin 2 → ℂ // w ≠ 0} =>
        Projectivization.mk ℂ (κ1 w.1) (κ1_ne w)) ∪
      (Set.range fun w : {w : Fin 2 → ℂ // w ≠ 0} =>
        Projectivization.mk ℂ (κ2 w.1) (κ2_ne w)) := by
    ext p
    constructor
    · intro hp
      obtain ⟨h23, hq⟩ := (memY p).1 hp
      have hr := p.rep_nonzero
      have hp' := Projectivization.mk_rep p
      rcases mul_eq_zero.1 h23 with a | a
      · -- r2 = 0 : conic 2
        by_cases h0 : p.rep 0 = 0
        · have h1 : p.rep 1 ≠ 0 := by
            intro h1
            have h3 : p.rep 3 = 0 := by
              have : p.rep 3 * p.rep 3 = 0 := by linear_combination hq + p.rep 1 * h0 - p.rep 2 * a
              simpa using this
            apply hr; funext i; fin_cases i <;> simp [a, h0, h1, h3]
          refine Or.inr ⟨⟨_, w2_ne (p.rep 3) (p.rep 1) (Or.inr h1)⟩, ?_⟩
          conv_rhs => rw [← hp']
          apply mk_eq _ _ _ _ (p.rep 1)
          funext i
          fin_cases i <;> simp only [κ2, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
            Matrix.tail_cons, Pi.smul_apply, smul_eq_mul] <;>
            first
            | ring1
            | linear_combination (-1) * hq + p.rep 2 * a
            | linear_combination p.rep 1 * a
        · refine Or.inr ⟨⟨_, w2_ne (p.rep 0) (p.rep 3) (Or.inl h0)⟩, ?_⟩
          conv_rhs => rw [← hp']
          apply mk_eq _ _ _ _ (p.rep 0)
          funext i
          fin_cases i <;> simp only [κ2, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
            Matrix.tail_cons, Pi.smul_apply, smul_eq_mul] <;>
            first
            | ring1
            | linear_combination (-1) * hq + p.rep 2 * a
            | linear_combination p.rep 0 * a
      · -- r3 = 0 : conic 1
        by_cases h0 : p.rep 0 = 0
        · have h1 : p.rep 1 ≠ 0 := by
            intro h1
            have h2 : p.rep 2 = 0 := by
              have : p.rep 2 * p.rep 2 = 0 := by linear_combination hq + p.rep 1 * h0 - p.rep 3 * a
              simpa using this
            apply hr; funext i; fin_cases i <;> simp [a, h0, h1, h2]
          refine Or.inl ⟨⟨_, w2_ne (p.rep 2) (p.rep 1) (Or.inr h1)⟩, ?_⟩
          conv_rhs => rw [← hp']
          apply mk_eq _ _ _ _ (p.rep 1)
          funext i
          fin_cases i <;> simp only [κ1, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
            Matrix.tail_cons, Pi.smul_apply, smul_eq_mul] <;>
            first
            | ring1
            | linear_combination (-1) * hq + p.rep 3 * a
            | linear_combination p.rep 1 * a
        · refine Or.inl ⟨⟨_, w2_ne (p.rep 0) (p.rep 2) (Or.inl h0)⟩, ?_⟩
          conv_rhs => rw [← hp']
          apply mk_eq _ _ _ _ (p.rep 0)
          funext i
          fin_cases i <;> simp only [κ1, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
            Matrix.tail_cons, Pi.smul_apply, smul_eq_mul] <;>
            first
            | ring1
            | linear_combination (-1) * hq + p.rep 3 * a
            | linear_combination p.rep 0 * a
    · rintro (⟨w, rfl⟩ | ⟨w, rfl⟩) <;> rw [memY_mk] <;> simp [κ1, κ2] <;> ring
  rw [hY]
  refine P1.union P2 ⟨Projectivization.mk ℂ (κ1 ![1, 0]) (κ1_ne ⟨_, e01⟩), ⟨⟨_, e01⟩, rfl⟩,
    ⟨⟨_, e01⟩, ?_⟩⟩
  apply mk_eq _ _ _ _ 1
  funext i; fin_cases i <;> simp [κ1, κ2]

/-! ### Homology in degree 0 -/

private lemma betti0_pc {ι : Type} (V : Set (Proj ι)) (h : @IsPathConnected _ (projTop ι) V) :
    bmBetti V 0 = 1 := by
  let _i : TopologicalSpace (Proj ι) := projTop ι
  have h1 : PathConnectedSpace V := isPathConnected_iff_pathConnectedSpace.1 h
  have h2 : PathConnectedSpace (space V) := h1
  unfold bmBetti
  rw [(asIso (TopCat.singularHomology₀ε (space V) (ModuleCat.of ℚ ℚ))).toLinearEquiv.finrank_eq]
  simp

private noncomputable def q0 : Fs :=
  ⟨Projectivization.mk ℂ ![1, 0] (w2_ne 1 0 (Or.inl one_ne_zero)), by rw [memF_mk]; simp⟩
private noncomputable def q1 : Fs :=
  ⟨Projectivization.mk ℂ ![0, 1] (w2_ne 0 1 (Or.inr one_ne_zero)), by rw [memF_mk]; simp⟩

private lemma Fs_cases (z : Fs) : z = q0 ∨ z = q1 := by
  have h := (memF _).1 z.2
  have hz := Projectivization.mk_rep (z : Proj (Fin 2))
  rcases mul_eq_zero.1 h with a | a
  · right
    apply Subtype.ext
    conv_lhs => rw [← hz]
    show _ = Projectivization.mk ℂ ![0, 1] _
    apply mk_eq _ _ _ _ ((z : Proj (Fin 2)).rep 1)
    funext i; fin_cases i <;> simp [a]
  · left
    apply Subtype.ext
    conv_lhs => rw [← hz]
    show _ = Projectivization.mk ℂ ![1, 0] _
    apply mk_eq _ _ _ _ ((z : Proj (Fin 2)).rep 0)
    funext i; fin_cases i <;> simp [a]

private lemma isOpen_rep_ne (i : Fin 2) :
    @IsOpen (Proj (Fin 2)) (projTop (Fin 2)) {q | q.rep i ≠ 0} := by
  have h : (fun v : {v : Fin 2 → ℂ // v ≠ 0} => Projectivization.mk ℂ v.1 v.2) ⁻¹'
      {q | q.rep i ≠ 0} = {v | v.1 i ≠ 0} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    exact rep_ne_mk v.1 v.2 i
  refine isOpen_coinduced.2 ?_
  rw [h]
  exact isOpen_ne_fun ((continuous_apply i).comp continuous_subtype_val) continuous_const

private lemma q_not_joined :
    ¬ @Joined Fs (TopologicalSpace.induced Subtype.val (projTop (Fin 2))) q0 q1 := by
  let _i : TopologicalSpace (Proj (Fin 2)) := projTop (Fin 2)
  rintro ⟨γ⟩
  have hO : IsOpen {z : Fs | (z : Proj (Fin 2)).rep 0 ≠ 0} :=
    (isOpen_rep_ne 0).preimage continuous_subtype_val
  have hO' : IsOpen {z : Fs | (z : Proj (Fin 2)).rep 1 ≠ 0} :=
    (isOpen_rep_ne 1).preimage continuous_subtype_val
  have hc : {z : Fs | (z : Proj (Fin 2)).rep 0 ≠ 0}ᶜ =
      {z : Fs | (z : Proj (Fin 2)).rep 1 ≠ 0} := by
    ext z
    have h := (memF _).1 z.2
    have hr := (z : Proj (Fin 2)).rep_nonzero
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]
    constructor
    · intro h0 h1
      apply hr
      funext i; fin_cases i <;> simp [h0, h1]
    · intro h1
      exact (mul_eq_zero.1 h).resolve_right h1
  have hcl : IsClopen {z : Fs | (z : Proj (Fin 2)).rep 0 ≠ 0} :=
    ⟨by rw [← isOpen_compl_iff, hc]; exact hO', hO⟩
  have h0 : (q0 : Proj (Fin 2)).rep 0 ≠ 0 := (rep_ne_mk _ _ 0).2 (by simp)
  have h1 : ¬ ((q1 : Proj (Fin 2)).rep 0 ≠ 0) := fun h => by simpa using (rep_ne_mk _ _ 0).1 h
  have hpre := hcl.preimage γ.continuous
  rcases isClopen_iff.1 hpre with h | h
  · have hm : (0 : unitInterval) ∈ γ ⁻¹' {z : Fs | (z : Proj (Fin 2)).rep 0 ≠ 0} := by
      show ((γ 0 : Fs) : Proj (Fin 2)).rep 0 ≠ 0
      rw [γ.source]
      exact h0
    rw [h] at hm
    exact hm
  · have hm : (1 : unitInterval) ∈ γ ⁻¹' {z : Fs | (z : Proj (Fin 2)).rep 0 ≠ 0} := by
      rw [h]
      trivial
    have hm' : ((γ 1 : Fs) : Proj (Fin 2)).rep 0 ≠ 0 := hm
    rw [γ.target] at hm'
    exact h1 hm'

private noncomputable def zhEquiv : Fin 2 ≃ ZerothHomotopy (space Fs) :=
  Equiv.ofBijective (fun i => ZerothHomotopy.mk (if i = 0 then q0 else q1 : Fs)) (by
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd (Quotient.exact hij) q_not_joined
      · exact absurd (Quotient.exact hij).symm q_not_joined
      · rfl
    · intro c
      obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective c
      rcases Fs_cases x with hx | hx
      · exact ⟨0, by rw [hx]; rfl⟩
      · exact ⟨1, by rw [hx]; rfl⟩)

private lemma betti0_F : bmBetti Fs 0 = 2 := by
  unfold bmBetti
  rw [(TopCat.singularHomology₀Iso (space Fs) (ModuleCat.of ℚ ℚ)).toLinearEquiv.finrank_eq]
  have : Finite (ZerothHomotopy (space Fs)) := Finite.of_equiv _ zhEquiv
  rw [((biproduct.isoCoproduct (fun _ : ZerothHomotopy (space Fs) => ModuleCat.of ℚ ℚ)).symm ≪≫
    ModuleCat.biproductIsoPi _).toLinearEquiv.finrank_eq]
  show Module.finrank ℚ (ZerothHomotopy (space Fs) → ℚ) = 2
  rw [(LinearEquiv.funCongrLeft ℚ ℚ zhEquiv).finrank_eq]
  simp

end OMA.P_mo_405507

open OMA.S_mo_405507 OMA.P_mo_405507 in
theorem OMA.solution : type_of% @OMA.S_mo_405507.main := by
  intro H
  have h := H (Fin 4) (Fin 4) (Fin 2) Xs Ys Fs πm X_isVar Y_isVar F_isVar fib
  have h0 := congrArg PowerSeries.constantCoeff h
  rw [map_mul] at h0
  simp only [poincare, PowerSeries.constantCoeff_mk] at h0
  rw [betti0_pc Xs Xs_pc, betti0_pc Ys Ys_pc, betti0_F] at h0
  norm_num at h0
