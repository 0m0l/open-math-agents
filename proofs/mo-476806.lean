import OMAStatements.S_mo_476806

namespace OMA.S_mo_476806
open Matrix Finset

private lemma exchange {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [Nonempty κ] (Y : Matrix ι κ ℝ) (X : Matrix ι ι ℝ) (hX : X.PosDef) (ht : X.trace ≤ 1)
    (e : ℝ) (he : 0 < e) :
    ∃ H : Matrix κ κ ℝ, H.PosDef ∧ H.trace = 1 ∧
      (Y*H⁻¹*Yᵀ).trace < (Yᵀ*X⁻¹*Y).trace + e := by
  classical
  let s := e / ((Fintype.card κ : ℝ)+1)
  have hs : 0 < s := by dsimp [s]; positivity
  let C := Yᵀ*X⁻¹*Y
  have hC : C.PosSemidef := by simpa [C] using hX.inv.posSemidef.conjTranspose_mul_mul_same Y
  let J := C + s • 1
  have hJ : J.PosDef := Matrix.PosDef.posSemidef_add hC (Matrix.PosDef.one.smul hs)
  have hj : 0 < J.trace := hJ.trace_pos
  let := hX.isUnit.invertible
  let := hJ.isUnit.invertible
  have hB : (fromBlocks X Y Yᴴ J).PosSemidef := by
    apply (Matrix.PosDef.fromBlocks₁₁ Y J hX).mpr
    simpa [J,C] using (Matrix.PosDef.one.smul hs).posSemidef
  have hS := ((Matrix.PosDef.fromBlocks₂₂ X Y hJ).mp hB).trace_nonneg
  have htr : (Y*J⁻¹*Yᵀ).trace ≤ X.trace := by simpa [trace_sub] using hS
  refine ⟨J.trace⁻¹ • J,hJ.smul (inv_pos.mpr hj),?_,?_⟩
  · rw [trace_smul,smul_eq_mul,inv_mul_cancel₀ hj.ne']
  · let : Invertible J.trace⁻¹ := invertibleOfNonzero (inv_ne_zero hj.ne')
    rw [Matrix.inv_smul J J.trace⁻¹ ((isUnit_iff_isUnit_det _).mp hJ.isUnit),invOf_eq_inv,inv_inv,
      Matrix.mul_smul,Matrix.smul_mul,trace_smul,smul_eq_mul]
    have h1 : J.trace * (Y * J⁻¹ * Yᵀ).trace ≤ J.trace :=
      (mul_le_mul_of_nonneg_left (htr.trans ht) hj.le).trans_eq (mul_one _)
    apply h1.trans_lt
    have hsz : s * (Fintype.card κ : ℝ) < e := by
      have h := (div_mul_cancel₀ e (show (Fintype.card κ : ℝ)+1 ≠ 0 by positivity))
      change s * ((Fintype.card κ : ℝ)+1) = e at h
      linarith
    simpa [J,C,trace_add,trace_smul,smul_eq_mul] using hsz

private lemma inverse_variational {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Matrix ι ι ℝ)
    (hR : R.PosDef) (v : ι → ℝ) :
    (∀ y, 2 * (v ⬝ᵥ y) - quad R y ≤ quad R⁻¹ v) ∧
    2 * (v ⬝ᵥ (R⁻¹ *ᵥ v)) - quad R (R⁻¹ *ᵥ v) = quad R⁻¹ v := by
  let y := R⁻¹ *ᵥ v
  have ray : R *ᵥ y = v := by
    rw [show y = R⁻¹ *ᵥ v from rfl,mulVec_mulVec,Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hR.isUnit),one_mulVec]
  have hsym : Rᵀ = R := Matrix.isHermitian_iff_isSymm.mp hR.1
  constructor
  · intro z
    have h := hR.posSemidef.dotProduct_mulVec_nonneg (z-y)
    have hcross : y ⬝ᵥ (R *ᵥ z) = z ⬝ᵥ v := by simpa [hsym,ray] using R.dotProduct_transpose_mulVec y z
    simp only [star_trivial,mulVec_sub,sub_dotProduct,dotProduct_sub,ray,hcross] at h
    have hym : quad R⁻¹ v = y ⬝ᵥ v := dotProduct_comm _ _
    rw [hym,dotProduct_comm v z,quad]
    linarith
  · change 2 * (v ⬝ᵥ y) - y ⬝ᵥ (R *ᵥ y) = v ⬝ᵥ y
    rw [ray,dotProduct_comm y v]
    ring

private def pack {n : ℕ} (Y : Matrix (Fin n) (Fin 2) ℝ) : Fin n × Fin 2 → ℝ :=
  fun i => Y i.1 i.2

private def pairCols {n : ℕ} (a b : Vec n) : Matrix (Fin n) (Fin 2) ℝ :=
  fun i => ![a i,b i]

private noncomputable def gain {n : ℕ} (P Q : Sq n) (v : Vec n) (Y : Matrix (Fin n) (Fin 2) ℝ) : ℝ :=
  2 * ((v ⬝ᵥ Y.col 0) + (v ⬝ᵥ Y.col 1)) - quad P (Y.col 0) - quad Q (Y.col 1)

private lemma trace_gram {ι κ : Type*} [Fintype ι] [Fintype κ] (Y : Matrix ι κ ℝ)
    (M : Matrix ι ι ℝ) : (Yᵀ*M*Y).trace = ∑ j, quad M (Y.col j) := by
  rw [Matrix.mul_assoc]
  rfl

private lemma pack_dot {n : ℕ} (Y : Matrix (Fin n) (Fin 2) ℝ) (v : Vec n) :
    (fun i : Fin n × Fin 2 => v i.1) ⬝ᵥ pack Y =
      v ⬝ᵥ Y.col 0 + v ⬝ᵥ Y.col 1 := by
  simp [dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two,pack,Finset.sum_add_distrib,Matrix.col]

private lemma diagonal_quad {n : ℕ} (P Q : Sq n) (Y : Matrix (Fin n) (Fin 2) ℝ) :
    quad (blockDiagonal ![P,Q]) (pack Y) = quad P (Y.col 0) + quad Q (Y.col 1) := by
  simp [quad,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_two,pack,
    Matrix.blockDiagonal_apply,Matrix.col,Finset.sum_add_distrib]

private lemma switch_quad {n : ℕ} (R : Sq 2) (Y : Matrix (Fin n) (Fin 2) ℝ) :
    quad (Matrix.of (fun i j : Fin n × Fin 2 => if i.1 = j.1 then R i.2 j.2 else 0))
      (pack Y) = (Y*R*Yᵀ).trace := by
  have h := trace_gram Yᵀ R
  rw [transpose_transpose] at h
  rw [h]
  simp [quad,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,pack,Matrix.col,ite_mul,
    Matrix.transpose_apply,Finset.sum_add_distrib]

private lemma red_quad {n : ℕ} (P Q : Sq n) (H : Sq 2) (Y : Matrix (Fin n) (Fin 2) ℝ) :
    quad (reducedMatrix P Q H) (pack Y) =
      quad P (Y.col 0) + quad Q (Y.col 1) + (Y*H⁻¹*Yᵀ).trace := by
  rw [reducedMatrix,quad,add_mulVec,dotProduct_add]
  exact congrArg₂ (·+·) (diagonal_quad P Q Y) (switch_quad H⁻¹ Y)

private lemma reduced_pos {n : ℕ} (P Q : Sq n) (hP : P.PosDef) (hQ : Q.PosDef)
    (H : Sq 2) (hH : H.PosDef) : (reducedMatrix P Q H).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · apply Matrix.isHermitian_iff_isSymm.mpr
    apply Matrix.IsSymm.ext
    rintro ⟨i,k⟩ ⟨j,l⟩
    have hps := Matrix.isHermitian_iff_isSymm.mp hP.1
    have hqs := Matrix.isHermitian_iff_isSymm.mp hQ.1
    have hhs := Matrix.isHermitian_iff_isSymm.mp hH.inv.1
    fin_cases k <;> fin_cases l <;>
      simp [reducedMatrix,blockDiagonal_apply,eq_comm,hps.apply j i,hqs.apply j i,hhs.apply]
  · intro x hx
    let Y : Matrix (Fin n) (Fin 2) ℝ := fun i j => x (i,j)
    have hX : pack Y = x := rfl
    simp only [star_trivial]
    change 0 < quad (reducedMatrix P Q H) x
    rw [← hX,red_quad]
    have hc : 0 ≤ (Y*H⁻¹*Yᵀ).trace := by
      simpa using (hH.inv.posSemidef.mul_mul_conjTranspose_same Y).trace_nonneg
    have hp0 : 0 ≤ quad P (Y.col 0) := hP.posSemidef.dotProduct_mulVec_nonneg _
    have hq0 : 0 ≤ quad Q (Y.col 1) := hQ.posSemidef.dotProduct_mulVec_nonneg _
    by_cases h0 : Y.col 0 = 0
    · have h1 : Y.col 1 ≠ 0 := by
        intro h1
        apply hx
        funext ⟨i,j⟩
        fin_cases j
        · exact congrFun h0 i
        · exact congrFun h1 i
      have hp : 0 < quad Q (Y.col 1) := hQ.dotProduct_mulVec_pos h1
      linarith
    · have hp : 0 < quad P (Y.col 0) := hP.dotProduct_mulVec_pos h0
      linarith

private lemma small_iff (a b : ℝ) :
    (small a b).PosDef ↔ 0 < a ∧ b^2 < a*(1-a) := by
  constructor
  · intro h
    have ha := h.diag_pos (i := (0:Fin 2))
    have hd := h.det_pos
    exact ⟨ha,by simpa [small,Matrix.det_fin_two,sub_pos,pow_two] using hd⟩
  · rintro ⟨ha,hd⟩
    apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · apply Matrix.isHermitian_iff_isSymm.mpr
      apply Matrix.IsSymm.ext
      intro i j
      fin_cases i <;> fin_cases j <;> rfl
    · intro x hx
      have hnon : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra! h
        exact hx (funext fun i => by fin_cases i <;> simp [h])
      simp [small,dotProduct,Matrix.mulVec,Fin.sum_univ_two]
      have heq : a * (x 0 * (a*x 0+b*x 1) + x 1*(b*x 0+(1-a)*x 1)) =
        (a*x 0 + b*x 1)^2 + (a*(1-a)-b^2)*(x 1)^2 := by ring
      apply pos_of_mul_pos_right (a := a)
      · rw [heq]
        by_cases h1 : x 1 = 0
        · rcases hnon with h0 | h0
          · simpa [h1] using sq_pos_of_ne_zero (mul_ne_zero ha.ne' h0)
          · exact (h0 h1).elim
        · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sub_pos.mpr hd) (sq_pos_of_ne_zero h1))
      · exact ha.le

private lemma represent_small (H : Sq 2) (hH : H.PosDef) (ht : H.trace = 1) :
    ∃ a b, 0 < a ∧ b^2 < a*(1-a) ∧ H = small a b := by
  have h := Matrix.isHermitian_iff_isSymm.mp hH.1
  have tr : H 0 0 + H 1 1 = 1 := by simpa [Matrix.trace,Fin.sum_univ_two] using ht
  have he : H = small (H 0 0) (H 0 1) := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · exact h.apply _ _
    · change H 1 1 = 1 - H 0 0
      linarith
  exact ⟨_,_,((small_iff _ _).mp (he ▸ hH)).1,((small_iff _ _).mp (he ▸ hH)).2,he⟩

private lemma left_energy {n : ℕ} (P Q X : Sq n) (v : Vec n) (Y : Matrix (Fin n) (Fin 2) ℝ) :
    gain P Q v Y - (Yᵀ*X⁻¹*Y).trace =
      (2 * (v ⬝ᵥ Y.col 0) - quad (P+X⁻¹) (Y.col 0)) +
      (2 * (v ⬝ᵥ Y.col 1) - quad (Q+X⁻¹) (Y.col 1)) := by
  rw [trace_gram,Fin.sum_univ_two]
  simp only [gain,quad,add_mulVec,dotProduct_add]
  ring

private lemma left_sup {n : ℕ} (P Q X : Sq n) (v : Vec n) (hp : P.PosDef)
    (hq : Q.PosDef) (hx : X.PosDef) :
    (∀ Y, gain P Q v Y - (Yᵀ*X⁻¹*Y).trace ≤ objective P Q X v) ∧
      ∃ Y, gain P Q v Y - (Yᵀ*X⁻¹*Y).trace = objective P Q X v := by
  let R := P+X⁻¹
  let S := Q+X⁻¹
  have hR := inverse_variational R (hp.add hx.inv) v
  have hS := inverse_variational S (hq.add hx.inv) v
  constructor
  · intro Y
    rw [left_energy,objective]
    exact add_le_add (hR.1 _) (hS.1 _)
  · let a := R⁻¹ *ᵥ v
    let b := S⁻¹ *ᵥ v
    let Y := pairCols a b
    have h0 : Y.col 0 = a := rfl
    have h1 : Y.col 1 = b := rfl
    refine ⟨Y,?_⟩
    rw [left_energy,h0,h1]
    exact congrArg₂ (·+·) hR.2 hS.2

private lemma right_energy {n : ℕ} (P Q : Sq n) (v : Vec n) (H : Sq 2)
    (Y : Matrix (Fin n) (Fin 2) ℝ) :
    gain P Q v Y - (Y*H⁻¹*Yᵀ).trace =
      2 * ((fun i : Fin n × Fin 2 => v i.1) ⬝ᵥ pack Y) - quad (reducedMatrix P Q H) (pack Y) := by
  rw [red_quad,pack_dot,gain]
  ring

private lemma right_sup {n : ℕ} (P Q : Sq n) (v : Vec n) (hp : P.PosDef)
    (hq : Q.PosDef) (a b : ℝ) (h : (small a b).PosDef) :
    (∀ Y, gain P Q v Y - (Y*(small a b)⁻¹*Yᵀ).trace ≤ reduced P Q v a b) ∧
      ∃ Y, gain P Q v Y - (Y*(small a b)⁻¹*Yᵀ).trace = reduced P Q v a b := by
  let M := reducedMatrix P Q (small a b)
  let w : Fin n × Fin 2 → ℝ := fun i => v i.1
  have hr := inverse_variational M (reduced_pos P Q hp hq _ h) w
  constructor
  · intro Y
    rw [right_energy]
    exact hr.1 _
  · let x := M⁻¹ *ᵥ w
    let Y : Matrix (Fin n) (Fin 2) ℝ := fun i k => x (i,k)
    refine ⟨Y,?_⟩
    rw [right_energy]
    exact hr.2

private lemma strict_iff {n : ℕ} (hn : 0<n) (P Q : Sq n) (v : Vec n)
    (hp : P.PosDef) (hq : Q.PosDef) (t : ℝ) :
    (∃ X : Sq n, X.PosDef ∧ X.trace ≤ 1 ∧ t < objective P Q X v) ↔
    ∃ a b : ℝ, 0 < a ∧ b^2 < a*(1-a) ∧ t < reduced P Q v a b := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  constructor
  · rintro ⟨X,hX,htr,ht⟩
    obtain ⟨Y,hY⟩ := (left_sup P Q X v hp hq hX).2
    obtain ⟨H,hH,htH,hcost⟩ := exchange Y X hX htr (objective P Q X v - t) (sub_pos.mpr ht)
    obtain ⟨a,b,ha,hb,rfl⟩ := represent_small H hH htH
    refine ⟨a,b,ha,hb,?_⟩
    have h := (right_sup P Q v hp hq a b hH).1 Y
    linarith
  · rintro ⟨a,b,ha,hb,ht⟩
    have hH := (small_iff a b).mpr ⟨ha,hb⟩
    have htr : (small a b).trace = 1 := by simp [small,Matrix.trace,Fin.sum_univ_two]
    obtain ⟨Y,hY⟩ := (right_sup P Q v hp hq a b hH).2
    obtain ⟨X,hX,htX,hcost⟩ := exchange Yᵀ (small a b) hH htr.le
      (reduced P Q v a b - t) (sub_pos.mpr ht)
    rw [transpose_transpose] at hcost
    refine ⟨X,hX,htX.le,?_⟩
    have h := (left_sup P Q X v hp hq hX).1 Y
    linarith

private lemma penalty_pos {n : ℕ} (P Q : Sq n) (hP : P.PosDef) (hQ : Q.PosDef) :
    (blockDiagonal ![P,Q]).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · apply Matrix.isHermitian_iff_isSymm.mpr
    apply Matrix.IsSymm.ext
    rintro ⟨i,k⟩ ⟨j,l⟩
    fin_cases k <;> fin_cases l <;>
      simp [blockDiagonal_apply,(Matrix.isHermitian_iff_isSymm.mp hP.1).apply j i,
        (Matrix.isHermitian_iff_isSymm.mp hQ.1).apply j i]
  · intro x hx
    let Y : Matrix (Fin n) (Fin 2) ℝ := fun i j => x (i,j)
    simp only [star_trivial]
    change 0 < quad (blockDiagonal ![P,Q]) (pack Y)
    rw [diagonal_quad]
    have hp0 : 0 ≤ quad P (Y.col 0) := hP.posSemidef.dotProduct_mulVec_nonneg _
    have hq0 : 0 ≤ quad Q (Y.col 1) := hQ.posSemidef.dotProduct_mulVec_nonneg _
    by_cases h0 : Y.col 0 = 0
    · have h1 : Y.col 1 ≠ 0 := by
        intro h1
        exact hx (funext fun ⟨i,j⟩ => by fin_cases j; exact congrFun h0 i; exact congrFun h1 i)
      exact add_pos_of_nonneg_of_pos hp0 (hQ.dotProduct_mulVec_pos h1)
    · exact add_pos_of_pos_of_nonneg (hP.dotProduct_mulVec_pos h0) hq0

private lemma lift_psd (n : ℕ) (H : Sq 2) (h : H.PosSemidef) : (lift2 n H).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.isHermitian_iff_isSymm.mpr
    apply Matrix.IsSymm.ext
    rintro ⟨i,k⟩ ⟨j,l⟩
    simp [lift2,eq_comm,(Matrix.isHermitian_iff_isSymm.mp h.1).apply l k]
  · intro x
    let Y : Matrix (Fin n) (Fin 2) ℝ := fun i j => x (i,j)
    simp only [star_trivial]
    change 0 ≤ quad (lift2 n H) (pack Y)
    rw [show quad (lift2 n H) (pack Y) = (Y*H*Yᵀ).trace from switch_quad H Y]
    simpa using (h.mul_mul_conjTranspose_same Y).trace_nonneg

private lemma lift_mul (n : ℕ) (H J : Sq 2) : lift2 n H * lift2 n J = lift2 n (H*J) := by
  apply Matrix.ext
  rintro ⟨i,k⟩ ⟨j,l⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  by_cases hij : i=j
  · subst j
    simp [lift2,Matrix.mul_apply,Fin.sum_univ_two,ite_mul,mul_ite,eq_comm]
  · simp [lift2,Fin.sum_univ_two,ite_mul,mul_ite,hij]

private lemma lift_one (n : ℕ) : lift2 n 1 = 1 := by
  apply Matrix.ext
  rintro ⟨i,k⟩ ⟨j,l⟩
  by_cases h : i=j <;> simp [lift2,h,Matrix.one_apply,Prod.mk.injEq]

private lemma disk_eq_open {n : ℕ} (P Q : Sq n) (v : Vec n) (hp : P.PosDef)
    (hq : Q.PosDef) (a b : ℝ) (h : (small a b).PosDef) :
    diskValue P Q v a b = reduced P Q v a b := by
  let L := blockDiagonal ![P,Q]
  let S := L⁻¹
  let H := small a b
  let K := lift2 n H
  let J := lift2 n H⁻¹
  have hL : L.PosDef := penalty_pos P Q hp hq
  have hN : (K+S).PosDef := Matrix.PosDef.posSemidef_add (lift_psd _ _ h.posSemidef) hL.inv
  have JK : J*K = 1 := by
    rw [show J*K = lift2 n (H⁻¹*H) from lift_mul _ _ _, H.nonsing_inv_mul ((isUnit_iff_isUnit_det _).mp h.isUnit),lift_one]
  have KJ : K*J = 1 := mul_eq_one_comm.mp JK
  have LS : L*S = 1 := L.mul_nonsing_inv ((isUnit_iff_isUnit_det _).mp hL.isUnit)
  have hfactor : (L+J)*S = J*(K+S) := by rw [add_mul,LS,mul_add,JK]
  have hh : (L+J)*(S*(K+S)⁻¹*K) = 1 := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hfactor,Matrix.mul_assoc J,
      Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hN.isUnit),Matrix.mul_one,JK]
  change quad (S*(K+S)⁻¹*K) _ = quad (L+J)⁻¹ _
  rw [Matrix.inv_eq_right_inv hh]

open Set Filter Topology

private lemma disk_psd (z : ℝ × ℝ) (hz : z ∈ disk) : (small z.1 z.2).PosSemidef := by
  rcases z with ⟨a,b⟩
  change (a - 1/2)^2 + b^2 ≤ 1/4 at hz
  change (small a b).PosSemidef
  have ha : 0 ≤ a := by nlinarith [sq_nonneg a,sq_nonneg b]
  have hd : b^2 ≤ a*(1-a) := by nlinarith
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.isHermitian_iff_isSymm.mpr
    apply Matrix.IsSymm.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro x
    simp [small,dotProduct,Matrix.mulVec,Fin.sum_univ_two]
    rcases ha.eq_or_lt with rfl | hpos
    · have hb : b = 0 := by nlinarith [sq_nonneg b]
      simp [hb,mul_self_nonneg]
    · have he : a * (x 0 * (a*x 0+b*x 1) + x 1*(b*x 0+(1-a)*x 1)) =
        (a*x 0 + b*x 1)^2 + (a*(1-a)-b^2)*(x 1)^2 := by ring
      exact nonneg_of_mul_nonneg_right (he.symm ▸ add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg _))) hpos

private lemma disk_cont {n : ℕ} (P Q : Sq n) (v : Vec n) (hp : P.PosDef) (hq : Q.PosDef)
    (z : ℝ × ℝ) (hz : z ∈ disk) :
    ContinuousAt (fun x : ℝ×ℝ => diskValue P Q v x.1 x.2) z := by
  let S := (blockDiagonal ![P,Q])⁻¹
  let K := fun x : ℝ×ℝ => lift2 n (small x.1 x.2)
  have hS : S.PosDef := (penalty_pos P Q hp hq).inv
  have hK : Continuous K := by
    apply continuous_matrix
    rintro ⟨i,k⟩ ⟨j,l⟩
    by_cases h : i=j <;> fin_cases k <;> fin_cases l <;>
      simp [K,lift2,small,h] <;> fun_prop
  have hd := (Matrix.PosDef.posSemidef_add (lift_psd n _ (disk_psd z hz)) hS).det_pos
  have hInv := continuousAt_matrix_inv (K z+S) (by
    simpa [Ring.inverse_eq_inv] using continuousAt_inv₀ hd.ne')
  have hKS : ContinuousAt (fun w => K w + S) z := hK.continuousAt.add continuousAt_const
  have hI := Filter.Tendsto.comp hInv.tendsto hKS.tendsto
  change ContinuousAt (fun w => (K w+S)⁻¹) z at hI
  have hMat : ContinuousAt (fun w => S*(K w+S)⁻¹*K w) z := by fun_prop
  change ContinuousAt (fun w => quad (S*(K w+S)⁻¹*K w) (fun i => v i.1)) z
  dsimp [quad,dotProduct,Matrix.mulVec]
  fun_prop

private lemma disk_approx {n : ℕ} (P Q : Sq n) (v : Vec n) (hp : P.PosDef) (hq : Q.PosDef)
    (z : ℝ × ℝ) (hz : z ∈ disk) (t : ℝ) (ht : t < diskValue P Q v z.1 z.2) :
    ∃ a b : ℝ, 0<a ∧ b^2<a*(1-a) ∧ t < reduced P Q v a b := by
  let g (s : ℝ) : ℝ × ℝ := (1/2+s*(z.1-1/2),s*z.2)
  have g1 : g 1 = z := by ext <;> simp [g]
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hc := (g1 ▸ hg.continuousAt : Tendsto g (𝓝 1) (𝓝 z))
  have hc' : Tendsto g (𝓝[<] 1) (𝓝 z) := hc.mono_left nhdsWithin_le_nhds
  have hlim := (disk_cont P Q v hp hq z hz).tendsto.comp hc' 
  have hh : ∀ᶠ s : ℝ in 𝓝[<] 1, t < diskValue P Q v (g s).1 (g s).2 :=
    hlim.eventually (lt_mem_nhds ht)
  have hI : ∀ᶠ s : ℝ in 𝓝[<] 1, s ∈ Set.Ioo 0 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨s,hs,hts⟩ := (hI.and hh).exists
  change (z.1-1/2)^2+z.2^2 ≤ 1/4 at hz
  have hss : s^2 < 1 := by nlinarith [mul_pos hs.1 (sub_pos.mpr hs.2)]
  have hd : (g s).2^2 < (g s).1*(1-(g s).1) := by
    dsimp [g]
    nlinarith [mul_le_mul_of_nonneg_left hz (sq_nonneg s)]
  have ha : 0 < (g s).1 := by nlinarith [sq_nonneg (g s).2,sq_nonneg (g s).1]
  refine ⟨_,_,ha,hd,?_⟩
  rwa [← disk_eq_open P Q v hp hq _ _ ((small_iff _ _).mpr ⟨ha,hd⟩)]

private lemma disk_compact : IsCompact disk := by
  have h : IsClosed disk := by
    unfold disk
    exact isClosed_le (by fun_prop) continuous_const
  apply ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod (isCompact_Icc (a := (-1:ℝ)) (b := 1))).of_isClosed_subset h
  rintro ⟨a,b⟩ hz
  change (a - 1/2)^2 + b^2 ≤ 1/4 at hz
  change (0 ≤ a ∧ a ≤ 1) ∧ -1 ≤ b ∧ b ≤ 1
  constructor
  · constructor <;> nlinarith [sq_nonneg a,sq_nonneg (1-a),sq_nonneg b]
  · constructor <;> nlinarith [sq_nonneg (a-1/2),sq_nonneg (b-1),sq_nonneg (b+1)]

private lemma closed_answer {n : ℕ} (hn : 0<n) (P Q : Sq n) (v : Vec n)
    (hp : P.PosDef) (hq : Q.PosDef) :
    ∃ z ∈ disk,
      sSup {y | ∃ X : Sq n, X.PosDef ∧ X.trace ≤ 1 ∧ y = objective P Q X v} =
        diskValue P Q v z.1 z.2 ∧
      ∀ w ∈ disk, diskValue P Q v w.1 w.2 ≤ diskValue P Q v z.1 z.2 := by
  have hne : disk.Nonempty := ⟨(1/2,0),by norm_num [disk]⟩
  obtain ⟨z,hz,hmax⟩ := disk_compact.exists_isMaxOn hne
    (fun w hw => (disk_cont P Q v hp hq w hw).continuousWithinAt)
  let m := diskValue P Q v z.1 z.2
  have hle (X : Sq n) (hX : X.PosDef) (htr : X.trace≤1) : objective P Q X v ≤ m := by
    by_contra! ht
    obtain ⟨a,b,ha,hb,h⟩ := (strict_iff hn P Q v hp hq m).mp ⟨X,hX,htr,ht⟩
    have hd : (a,b) ∈ disk := by change (a-1/2)^2+b^2 ≤ 1/4; nlinarith
    rw [← disk_eq_open P Q v hp hq a b ((small_iff _ _).mpr ⟨ha,hb⟩)] at h
    exact (not_lt_of_ge (isMaxOn_iff.mp hmax (a,b) hd)) h
  have hgt (t : ℝ) (ht : t < m) : ∃ X : Sq n, X.PosDef ∧ X.trace≤1 ∧ t < objective P Q X v :=
    (strict_iff hn P Q v hp hq t).mpr (disk_approx P Q v hp hq z hz t ht)
  obtain ⟨X,hX,htr,_⟩ := hgt (m-1) (by linarith)
  refine ⟨z,hz,csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨_,X,hX,htr,rfl⟩ ?_ ?_,isMaxOn_iff.mp hmax⟩
  · rintro _ ⟨Y,hY,hYt,rfl⟩
    exact hle _ hY hYt
  · intro t ht
    obtain ⟨Y,hY,hYt,h⟩ := hgt t ht
    exact ⟨_,⟨Y,hY,hYt,rfl⟩,h⟩

private noncomputable def blockInv {n : ℕ} (P Q : Sq n) :=
  (blockDiagonal ![P,Q])⁻¹

private noncomputable def weight (n : ℕ) (z : ℝ × ℝ) := lift2 n (small z.1 z.2)

private lemma weighted {n : ℕ} (z : ℝ×ℝ) (g : Fin n × Fin 2 → ℝ) :
    quad (weight n z) g =
      ∑ i, (z.1*(g (i,0))^2 + (1-z.1)*(g (i,1))^2 + 2*z.2*g (i,0)*g (i,1)) := by
  let Y : Matrix (Fin n) (Fin 2) ℝ := fun i j => g (i,j)
  have hg := switch_quad (small z.1 z.2) Y
  have ht := trace_gram Yᵀ (small z.1 z.2)
  rw [transpose_transpose] at ht
  change quad (weight n z) (pack Y) = _
  rw [show quad (weight n z) (pack Y) = _ from hg,ht]
  apply Finset.sum_congr rfl
  intro i _
  simp only [quad,dotProduct,Matrix.mulVec,Fin.sum_univ_two]
  change g (i,0)*(z.1*g (i,0)+z.2*g (i,1)) +
    g (i,1)*(z.2*g (i,0)+(1-z.1)*g (i,1)) = _
  ring

private def slope (z w d : ℝ × ℝ) : ℝ := (w.1-z.1)*d.1 + (w.2-z.2)*d.2

private lemma diff_quad {n : ℕ} (z w : ℝ×ℝ) (g : Fin n × Fin 2 → ℝ) :
    quad (weight n w) g - quad (weight n z) g = slope z w (score g) := by
  simp only [weighted,slope,score,← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma mirror {ι : Type*} [Fintype ι] (R : Matrix ι ι ℝ) (hR : R.IsHermitian)
    (u v : ι → ℝ) : u ⬝ᵥ (R *ᵥ v) = (R *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_comm (R *ᵥ u) v]
  simpa only [(Matrix.isHermitian_iff_isSymm.mp hR).eq] using R.dotProduct_transpose_mulVec u v

private lemma complement_value {n : ℕ} (P Q : Sq n) (v : Vec n) (hp : P.PosDef) (hq : Q.PosDef)
    (z : ℝ×ℝ) (hz : z ∈ disk) :
    let S := blockInv P Q
    let K := weight n z
    let w := fun i : Fin n × Fin 2 => v i.1
    diskValue P Q v z.1 z.2 = quad S w - quad (K+S)⁻¹ (S *ᵥ w) := by
  let S := blockInv P Q
  let K := weight n z
  let w := fun i : Fin n × Fin 2 => v i.1
  have hS : S.PosDef := (penalty_pos P Q hp hq).inv
  have hN : (K+S).PosDef := Matrix.PosDef.posSemidef_add (lift_psd _ _ (disk_psd z hz)) hS
  have hs : (K+S)⁻¹*K = 1 - (K+S)⁻¹*S := by
    have id := (K+S).nonsing_inv_mul ((isUnit_iff_isUnit_det _).mp hN.isUnit)
    rw [mul_add] at id
    exact eq_sub_of_add_eq id
  change quad (S*(K+S)⁻¹*K) w = quad S w - quad (K+S)⁻¹ (S *ᵥ w)
  rw [Matrix.mul_assoc,hs,mul_sub,mul_one,quad,sub_mulVec,dotProduct_sub,← mulVec_mulVec,
    ← mulVec_mulVec,mirror S hS.1 w ((K+S)⁻¹ *ᵥ (S *ᵥ w))]
  rfl

private lemma tangent {n : ℕ} (P Q : Sq n) (v : Vec n) (hp : P.PosDef) (hq : Q.PosDef)
    (z w : ℝ×ℝ) (hz : z ∈ disk) (hw : w ∈ disk) :
    diskValue P Q v w.1 w.2 - diskValue P Q v z.1 z.2 ≤ slope z w (score (response P Q v z)) := by
  let S := blockInv P Q
  let b := S *ᵥ (fun i : Fin n × Fin 2 => v i.1)
  let G := response P Q v z
  have ps (x : ℝ×ℝ) (hx : x ∈ disk) : (weight n x+S).PosDef :=
    Matrix.PosDef.posSemidef_add (lift_psd _ _ (disk_psd x hx)) (penalty_pos P Q hp hq).inv
  have hz' := (inverse_variational _ (ps z hz) b).2
  have hw' := (inverse_variational _ (ps w hw) b).1 G
  change 2* (b ⬝ᵥ G) - quad (weight n z+S) G = quad (weight n z+S)⁻¹ b at hz'
  rw [complement_value P Q v hp hq w hw,complement_value P Q v hp hq z hz,← diff_quad]
  change _ - (quad S _ - quad (weight n z+S)⁻¹ b) ≤ quad (weight n w) G - quad (weight n z) G
  have addQ (x : ℝ×ℝ) : quad (weight n x+S) G = quad (weight n x) G + quad S G := by
    simp only [quad,add_mulVec,dotProduct_add]
  rw [addQ] at hz' hw'
  linarith

private noncomputable def dotC (z d : ℝ×ℝ) : ℝ := (z.1-1/2)*d.1 + z.2*d.2

private lemma dot_bound {z : ℝ×ℝ} (hz : z ∈ disk) (d : ℝ×ℝ) :
    4 * (dotC z d)^2 ≤ d.1^2+d.2^2 := by
  change (z.1-1/2)^2+z.2^2 ≤ 1/4 at hz
  have hD : 0 ≤ d.1^2+d.2^2 := by positivity
  have h := mul_le_mul_of_nonneg_right hz hD
  dsimp [dotC]
  nlinarith [sq_nonneg ((z.1-1/2)*d.2-z.2*d.1)]

private lemma optimality_iff {z : ℝ×ℝ} (hz : z ∈ disk) (d : ℝ×ℝ) :
    optimality z d ↔ ∀ w ∈ disk, slope z w d ≤ 0 := by
  have hl (w : ℝ×ℝ) : slope z w d = dotC w d-dotC z d := by simp [slope,dotC]; ring
  change (0 ≤ dotC z d ∧ 4*(dotC z d)^2=d.1^2+d.2^2) ↔ _
  constructor
  · rintro ⟨hn,he⟩ w hw
    rw [hl]
    have h := dot_bound hw d
    nlinarith [sq_nonneg (dotC w d-dotC z d)]
  · intro h
    let r := Real.sqrt (d.1^2+d.2^2)
    have hr : r^2 = d.1^2+d.2^2 := Real.sq_sqrt (by positivity)
    have hpos : 0 ≤ r := Real.sqrt_nonneg _
    have hb := dot_bound hz d
    rcases hpos.eq_or_lt with hr0 | hp
    · have hz0 : dotC z d = 0 := by
        apply (sq_eq_zero_iff).mp
        nlinarith [sq_nonneg (dotC z d)]
      rw [hz0,← hr,← hr0]
      norm_num
    · let q : ℝ×ℝ := (1/2+d.1/(2*r),d.2/(2*r))
      have hq : q ∈ disk := by
        change (1/2+d.1/(2*r)-1/2)^2+(d.2/(2*r))^2 ≤ 1/4
        field_simp [hp.ne']
        nlinarith
      have he : dotC q d = r/2 := by
        dsimp [dotC,q]
        field_simp [hp.ne']
        nlinarith
      have hm := h q hq
      rw [hl,he] at hm
      constructor
      · linarith
      · nlinarith [mul_nonneg (show 0≤dotC z d-r/2 by linarith)
          (show 0≤dotC z d+r/2 by linarith)]

private lemma segment_mem {z w : ℝ×ℝ} (hz : z∈disk) (hw : w∈disk) {s : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ 1) : (z.1+s*(w.1-z.1),z.2+s*(w.2-z.2)) ∈ disk := by
  change (z.1-1/2)^2+z.2^2 ≤ 1/4 at hz
  change (w.1-1/2)^2+w.2^2 ≤ 1/4 at hw
  change (z.1+s*(w.1-z.1)-1/2)^2+(z.2+s*(w.2-z.2))^2 ≤ 1/4
  nlinarith [mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hs'),
    mul_le_mul_of_nonneg_left hw hs,mul_nonneg (mul_nonneg hs (sub_nonneg.mpr hs'))
      (add_nonneg (sq_nonneg (w.1-z.1)) (sq_nonneg (w.2-z.2)))]

private lemma response_cont {n : ℕ} (P Q : Sq n) (v : Vec n) (hp : P.PosDef) (hq : Q.PosDef)
    (z : ℝ×ℝ) (hz : z∈disk) : ContinuousAt (response P Q v) z := by
  let S := blockInv P Q
  have hK : Continuous (weight n) := by
    apply continuous_matrix
    rintro ⟨i,k⟩ ⟨j,l⟩
    by_cases h : i=j <;> fin_cases k <;> fin_cases l <;>
      simp [weight,lift2,small,h] <;> fun_prop
  have hpN : (weight n z + S).PosDef :=
    Matrix.PosDef.posSemidef_add (lift_psd n _ (disk_psd z hz)) (penalty_pos P Q hp hq).inv
  have hInv := continuousAt_matrix_inv (weight n z+S) (by
    simpa [Ring.inverse_eq_inv] using continuousAt_inv₀ hpN.det_pos.ne')
  have hKS : ContinuousAt (fun w => weight n w + S) z := hK.continuousAt.add continuousAt_const
  have hI := Filter.Tendsto.comp hInv.tendsto hKS.tendsto
  change ContinuousAt (fun w => (weight n w+S)⁻¹) z at hI
  change ContinuousAt (fun w => (weight n w+S)⁻¹ *ᵥ (S *ᵥ _)) z
  fun_prop

private lemma maximum_iff {n : ℕ} (P Q : Sq n) (v : Vec n) (hp : P.PosDef) (hq : Q.PosDef)
    (z : ℝ×ℝ) (hz : z∈disk) :
    (∀ w ∈ disk, diskValue P Q v w.1 w.2 ≤ diskValue P Q v z.1 z.2) ↔
    optimality z (score (response P Q v z)) := by
  rw [optimality_iff hz]
  constructor
  · intro hmax w hw
    let g (s : ℝ) : ℝ×ℝ := (z.1+s*(w.1-z.1),z.2+s*(w.2-z.2))
    have g0 : g 0 = z := by ext <;> simp [g]
    have hg : Continuous g := by dsimp [g]; fun_prop
    have hc : Tendsto g (𝓝[>] 0) (𝓝 z) := g0 ▸ hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hF := (response_cont P Q v hp hq z hz).tendsto.comp hc
    have hsc : Continuous (fun u : Fin n × Fin 2 → ℝ => slope z w (score u)) := by
      dsimp [slope,score]
      fun_prop
    apply le_of_tendsto (hsc.continuousAt.tendsto.comp hF)
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with s hs
    have hm : g s ∈ disk := segment_mem hz hw hs.1.le hs.2.le
    have ht := tangent P Q v hp hq (g s) z hm hz
    have hval := hmax _ hm
    let D := score (response P Q v (g s))
    have he : slope (g s) z D = -s * slope z w D := by simp [g,slope]; ring
    change _ ≤ slope (g s) z D at ht
    rw [he] at ht
    exact nonpos_of_mul_nonpos_right (a := s) (by linarith : s * slope z w D ≤ 0) hs.1
  · intro h w hw
    exact sub_nonpos.mp ((tangent P Q v hp hq z w hz hw).trans (h w hw))

end OMA.S_mo_476806
open OMA.S_mo_476806 in
theorem OMA.solution : type_of% @OMA.S_mo_476806.main := by
  intro n hn P Q v hp hq
  obtain ⟨z,hz,hv,hm⟩ := closed_answer hn P Q v hp hq
  refine ⟨⟨z,hz,(maximum_iff P Q v hp hq z hz).mp hm⟩,?_,strict_iff hn P Q v hp hq⟩
  intro w hw
  rw [← maximum_iff P Q v hp hq w hw,hv]
  constructor
  · intro h
    exact le_antisymm (h z hz) (hm w hw)
  · intro he p hp
    exact (hm p hp).trans_eq he
