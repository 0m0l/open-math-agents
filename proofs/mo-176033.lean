import OMAStatements.S_mo_176033
import Mathlib

open OMA.S_mo_176033 Matrix

namespace OMA.P_mo_176033

theorem qs {n} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (x : Fin n → ℝ) :
    quadForm (t • A) x = t * quadForm A x := by
  simp [quadForm, smul_mulVec, dotProduct_smul]

theorem qa {n} (A B : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quadForm (A + B) x = quadForm A x + quadForm B x := by
  simp [quadForm, add_mulVec, dotProduct_add]

theorem ps {n} {A : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (ht : 0 < t) (hA : IsPosDef A) : IsPosDef (t • A) :=
  ⟨by rw [transpose_smul, hA.1], fun x hx => qs A t x ▸ mul_pos ht (hA.2 x hx)⟩

theorem pa {n} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsPosDef A) (hB : IsPosDef B) : IsPosDef (A + B) :=
  ⟨by rw [transpose_add, hA.1, hB.1], fun x hx => qa A B x ▸ add_pos (hA.2 x hx) (hB.2 x hx)⟩

theorem pc {n} {A : Matrix (Fin n) (Fin n) ℝ} {U : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsPosDef A) (hU : U.det = 1 ∨ U.det = -1) :
    IsPosDef (congrAct A U) ∧ (congrAct A U).det = A.det := by
  let V := U.map (Int.castRingHom ℝ)
  change IsPosDef (V.transpose * A * V) ∧ (V.transpose * A * V).det = A.det
  have hv : V.det = 1 ∨ V.det = -1 := by
    change (U.map (Int.castRingHom ℝ)).det = 1 ∨ (U.map (Int.castRingHom ℝ)).det = -1
    change ((Int.castRingHom ℝ).mapMatrix U).det = 1 ∨
      ((Int.castRingHom ℝ).mapMatrix U).det = -1
    rw [← RingHom.map_det]
    rcases hU with h | h <;> simp [h]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [transpose_mul, transpose_transpose, hA.1, Matrix.mul_assoc]
  · intro x hx
    have hi : Function.Injective V.mulVec := mulVec_injective_of_det_ne_zero (by rcases hv with h|h <;> simp [h])
    have hz : V.mulVec x ≠ 0 := fun h => hx (hi (h.trans (mulVec_zero V).symm))
    unfold quadForm
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec]
    simpa only [quadForm, dotProduct_comm] using hA.2 _ hz
  · rw [det_mul, det_mul, det_transpose]
    rcases hv with h|h <;> rw [h] <;> ring

theorem symm {n} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsPosDef A) (i j : Fin n) :
    A j i = A i j := congrFun (congrFun hA.1 i) j

theorem diag {n} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsPosDef A) (i : Fin n) :
    0 < A i i := by
  simpa [quadForm, mulVec_single, single_dotProduct] using
    hA.2 (Pi.single i 1) (by intro h; have := congrFun h i; simpa using this)

theorem tail {n} (k j : Fin n) (h : k ≤ j) (v : Fin n → ℤ) (hv : v j = 1) :
    IsTailPrimitive k v := by
  refine ⟨Pi.single j 1, ?_⟩
  rw [Finset.sum_eq_single j]
  · simp [h, hv]
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

theorem bounds {n} {A : Matrix (Fin n) (Fin n) ℝ} (h : IsMinkowskiReduced A) :
    (∀ i, 0 < A i i) ∧ (∀ i j, i ≤ j → A i i ≤ A j j) ∧
    (∀ i j, i < j → -A i i ≤ 2 * A i j ∧ 2 * A i j ≤ A i i) := by
  refine ⟨diag h.1, ?_, ?_⟩
  · intro i j hij
    have e : (fun k => (((Pi.single j (1 : ℤ) : Fin n → ℤ) k : ℤ) : ℝ)) = Pi.single j 1 := by
      funext k; by_cases hkj : k = j <;> simp [hkj, Pi.single_apply]
    simpa [e, quadForm, mulVec_single, single_dotProduct] using
      h.2.1 i (Pi.single j 1) (tail i j hij _ (by simp))
  · intro i j hij
    have H (s : ℤ) :
        A j j ≤ (s : ℝ) * ((s : ℝ) * A i i + A i j) + ((s : ℝ) * A i j + A j j) := by
      let v : Fin n → ℤ := Pi.single i s + Pi.single j 1
      have e : (fun k => (v k : ℝ)) = Pi.single i (s : ℝ) + Pi.single j 1 := by
        funext k
        simp only [v, Pi.add_apply, Int.cast_add, Pi.single_apply]
        split_ifs <;> norm_num
      have E : quadForm A (fun k => (v k : ℝ)) =
          (s : ℝ) * ((s : ℝ) * A i i + A i j) + ((s : ℝ) * A i j + A j j) := by
        rw [e]
        simp only [quadForm, mulVec_add, mulVec_single, add_dotProduct, single_dotProduct,
          Pi.add_apply, Pi.smul_apply, op_smul_eq_mul, Matrix.col, Matrix.transpose_apply, symm h.1 i j, mul_one, one_mul]
        ring
      rw [← E]
      exact h.2.1 j v (tail j j le_rfl _ (by simp [v, Pi.single_apply, hij.ne']))
    have hp := H 1
    have hm := H (-1)
    push_cast at hp hm
    constructor <;> linarith

theorem qtwo {A : Matrix (Fin 2) (Fin 2) ℝ} (h : IsPosDef A) (x : Fin 2 → ℝ) :
    quadForm A x = A 0 0 * x 0 ^ 2 + 2 * A 0 1 * x 0 * x 1 + A 1 1 * x 1 ^ 2 := by
  simp [quadForm, dotProduct, mulVec, Fin.sum_univ_two, symm h 0 1]
  ring

theorem intsq (z : ℤ) (hz : z ≠ 0) : 1 ≤ (z : ℝ)^2 := by
  have hs : 1 ≤ z ∨ z ≤ -1 := by omega
  rcases hs with hs | hs
  · have h : (1 : ℝ) ≤ z := by exact_mod_cast hs
    nlinarith [sq_nonneg ((z : ℝ) - 1)]
  · have h : (z : ℝ) ≤ -1 := by exact_mod_cast hs
    nlinarith [sq_nonneg ((z : ℝ) + 1)]

theorem binary (A : Matrix (Fin 2) (Fin 2) ℝ) (h : IsPosDef A) :
    IsMinkowskiReduced A ↔ A 0 0 ≤ A 1 1 ∧ 0 ≤ 2 * A 0 1 ∧ 2 * A 0 1 ≤ A 0 0 := by
  constructor
  · intro r
    exact ⟨(bounds r).2.1 0 1 (by decide), mul_nonneg (by norm_num) (show 0 ≤ A 0 1 from r.2.2 0 (by decide)),
      ((bounds r).2.2 0 1 (by decide)).2⟩
  · rintro ⟨hac, hb, hab⟩
    refine ⟨h, ?_, ?_⟩
    · intro k v hv
      have hn : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        rcases hv with ⟨w, hw⟩
        by_contra! hh
        simp [Fin.sum_univ_two, hh.1, hh.2] at hw
      have hy : k = 1 → v 1 ≠ 0 := by
        rintro rfl hz
        rcases hv with ⟨w, hw⟩
        norm_num [Fin.sum_univ_two, hz] at hw
      have hp := diag h 0
      rw [qtwo h]
      have H : v 1 ≠ 0 → A 1 1 ≤ A 0 0 * (v 0 : ℝ)^2 +
          2 * A 0 1 * (v 0 : ℝ) * (v 1 : ℝ) + A 1 1 * (v 1 : ℝ)^2 := by
        intro hz
        have hy' := intsq _ hz
        by_cases hx : v 0 = 0
        · rw [hx]; push_cast
          nlinarith [mul_nonneg (le_trans hp.le hac) (sub_nonneg.mpr hy')]
        · have hx' := intsq _ hx
          nlinarith [mul_nonneg (show 0 ≤ A 0 0 - A 0 1 by linarith)
              (show 0 ≤ (v 0 : ℝ)^2 + (v 1 : ℝ)^2 - 2 by linarith),
            mul_nonneg (show 0 ≤ A 0 1 by linarith) (sq_nonneg ((v 0 : ℝ) + v 1)),
            mul_nonneg (sub_nonneg.mpr hac) (sub_nonneg.mpr hy')]
      fin_cases k
      · by_cases hz : v 1 = 0
        · have hx := intsq _ (hn.resolve_right (fun h => h hz))
          rw [hz]; push_cast
          nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hx)]
        · exact hac.trans (H hz)
      · exact H (hy rfl)
    · intro k hk
      fin_cases k
      · change 0 ≤ A 0 1; linarith
      · exact ((by decide : ¬ ((1 : Fin 2).val + 1 < 2)) hk).elim

theorem hermite (B : Matrix (Fin 2) (Fin 2) ℝ) (h : IsPosDef B)
    (hac : B 0 0 ≤ B 1 1) (hl : -B 0 0 ≤ 2 * B 0 1) (hr : 2 * B 0 1 ≤ B 0 0) :
    3 * (B 0 0 * B 1 1) ≤ 4 * B.det := by
  rw [det_fin_two, symm h 0 1]
  nlinarith [mul_nonneg (diag h 0).le (sub_nonneg.mpr hac),
    mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ B 0 0 + 2 * B 0 1 by linarith)]

theorem hex : ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
    IsMinkowskiReduced A ∧ 3 * (A 0 0 * A 1 1) = 4 * A.det := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1/2; 1/2, 1]
  have h : IsPosDef A := by
    refine ⟨?_, fun x hx => ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
    · simp [A, quadForm, dotProduct, mulVec, Fin.sum_univ_two]
      have hn : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra! hh; apply hx; funext i; fin_cases i
        exacts [hh.1, hh.2]
      rcases hn with h0 | h1
      · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
      · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]
  exact ⟨A, (binary A h).2 (by norm_num [A]), by norm_num [A, det_fin_two_of]⟩

end OMA.P_mo_176033

namespace OMA.P_mo_176033

theorem cm {n} (A : Matrix (Fin n) (Fin n) ℝ) (U V : Matrix (Fin n) (Fin n) ℤ) :
    congrAct A (U * V) = congrAct (congrAct A U) V := by
  change congrAct A (U * V) = _
  simp only [congrAct, show (U * V).map (Int.cast : ℤ → ℝ) =
      U.map Int.cast * V.map Int.cast from Matrix.map_mul (f := Int.castRingHom ℝ),
    transpose_mul, Matrix.mul_assoc]

theorem cd (A : Matrix (Fin 2) (Fin 2) ℝ) (U : Matrix (Fin 2) (Fin 2) ℤ) (i : Fin 2) :
    congrAct A U i i = quadForm A (fun j => (U j i : ℝ)) := by
  simp [congrAct, quadForm, dotProduct, mulVec, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem gauss (A : Matrix (Fin 2) (Fin 2) ℝ) (h : IsPosDef A) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℤ, U.det = 1 ∧
      0 < congrAct A U 0 0 ∧ congrAct A U 0 0 ≤ congrAct A U 1 1 ∧
      -(congrAct A U 0 0) ≤ 2 * congrAct A U 0 1 ∧ 2 * congrAct A U 0 1 ≤ congrAct A U 0 0 := by
  let a := A 0 0
  let b := A 0 1
  let c := A 1 1
  let d := a*c-b^2
  have ha : 0 < a := diag h 0
  have hc : 0 < c := diag h 1
  have hd : 0 < d := by
    let x : Fin 2 → ℝ := ![-b / a, 1]
    have hx : x ≠ 0 := by intro he; have := congrFun he 1; norm_num [x] at this
    have H := h.2 x hx
    rw [qtwo h] at H
    have E : a * quadForm A x = d := by
      rw [qtwo h]; change a * (a * (-b/a)^2 + 2*b*(-b/a)*1 + c*1^2) = d
      dsimp [d]; field_simp; ring
    rw [← E]; exact mul_pos ha (h.2 x hx)
  let f := fun U : Matrix (Fin 2) (Fin 2) ℤ => congrAct A U 0 0
  let S := {U | U.det = 1 ∧ f U ≤ a}
  obtain ⟨N, hN⟩ := exists_int_gt (1 + max (a*c/d) (a*a/d))
  have bound (x y : ℤ) (hq : a * (x : ℝ)^2 + 2*b*(x : ℝ)*(y : ℝ) + c*(y : ℝ)^2 ≤ a) :
      (x, y) ∈ Set.Icc (-N, -N) (N, N) := by
    have Hx : (x : ℝ)^2 ≤ a*c/d := by
      apply (le_div_iff₀ hd).2
      nlinarith only [mul_le_mul_of_nonneg_left hq hc.le,
        sq_nonneg (b * (x : ℝ) + c * (y : ℝ))]
    have Hy : (y : ℝ)^2 ≤ a*a/d := by
      apply (le_div_iff₀ hd).2
      nlinarith only [mul_le_mul_of_nonneg_left hq ha.le,
        sq_nonneg (a * (x : ℝ) + b * (y : ℝ))]
    have hbnd (z : ℤ) (hz : (z : ℝ)^2 ≤ max (a*c/d) (a*a/d)) : -N ≤ z ∧ z ≤ N := by
      have hh : |(z : ℝ)| ≤ 1 + (z : ℝ)^2 := by
        nlinarith only [sq_nonneg (|(z : ℝ)| - 1), sq_abs (z : ℝ), abs_nonneg (z : ℝ)]
      have hab := abs_le.mp (show |(z : ℝ)| ≤ N by linarith)
      exact ⟨by exact_mod_cast hab.1, by exact_mod_cast hab.2⟩
    obtain ⟨hx1,hx2⟩ := hbnd x (Hx.trans (le_max_left ..))
    obtain ⟨hy1,hy2⟩ := hbnd y (Hy.trans (le_max_right ..))
    exact ⟨⟨hx1,hy1⟩,⟨hx2,hy2⟩⟩
  have hfin : (f '' S).Finite := by
    let g := fun p : ℤ × ℤ => a*(p.1 : ℝ)^2 + 2*b*(p.1 : ℝ)*(p.2 : ℝ) + c*(p.2 : ℝ)^2
    apply ((Set.finite_Icc (-N,-N) (N,N)).image g).subset
    rintro _ ⟨U, hU, rfl⟩
    have e : f U = g (U 0 0, U 1 0) := by simp [f, g, cd, qtwo h, a, b, c]
    have he : g (U 0 0, U 1 0) ≤ a := e ▸ hU.2
    exact ⟨(U 0 0, U 1 0), bound _ _ he, e.symm⟩
  obtain ⟨U, hU⟩ := Set.Finite.exists_minimalFor' f S hfin
    ⟨1, by simp [S, f, a, congrAct, map_one]⟩
  have hmin (W : Matrix (Fin 2) (Fin 2) ℤ) (hw : W.det = 1) : f U ≤ f W := by
    by_cases hh : f W ≤ a
    · exact hU.le ⟨hw, hh⟩
    · exact hU.1.2.trans (le_of_not_ge hh)
  let B := congrAct A U
  have hp := (pc h (Or.inl hU.1.1)).1
  have hB : 0 < B 0 0 := diag hp 0
  let t : ℤ := ⌊-(B 0 1) / B 0 0 + 1/2⌋
  let T : Matrix (Fin 2) (Fin 2) ℤ := !![1,t;0,1]
  let W := U * T
  have hw : W.det = 1 := by simp [W, T, det_mul, hU.1.1, det_fin_two_of]
  let C := congrAct A W
  have he : C = congrAct B T := cm A U T
  have e0 : C 0 0 = B 0 0 := by
    rw [he]; simp [congrAct, T, Matrix.mul_apply, Fin.sum_univ_two]
  have e1 : C 0 1 = B 0 1 + t * B 0 0 := by
    rw [he]; simp [congrAct, T, Matrix.mul_apply, Fin.sum_univ_two]; ring
  let J : Matrix (Fin 2) (Fin 2) ℤ := !![0,-1;1,0]
  have hj : (W * J).det = 1 := by norm_num [det_mul, hw, J, det_fin_two_of]
  have e2 : f (W * J) = C 1 1 := by
    dsimp [f]; rw [cm]
    change congrAct C J 0 0 = C 1 1
    norm_num [congrAct, J, Matrix.mul_apply, Fin.sum_univ_two]
  have h01 : C 0 0 ≤ C 1 1 := by rw [e0, ← e2]; exact hmin _ hj
  have ht := Int.floor_le (-(B 0 1) / B 0 0 + 1/2)
  have ht' := Int.lt_floor_add_one (-(B 0 1) / B 0 0 + 1/2)
  have hu : (t : ℝ) - 1/2 ≤ -(B 0 1) / B 0 0 := by dsimp [t]; linarith
  have hl : -(B 0 1) / B 0 0 ≤ (t : ℝ) + 1/2 := by dsimp [t]; linarith
  refine ⟨W, hw, ?_, h01, ?_, ?_⟩
  · change 0 < C 0 0; rwa [e0]
  · change -C 0 0 ≤ 2 * C 0 1
    rw [e0, e1]; linarith [(div_le_iff₀ hB).1 hl]
  · change 2 * C 0 1 ≤ C 0 0
    rw [e0, e1]; linarith [(le_div_iff₀ hB).1 hu]

noncomputable def five : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1,1/2,1/2,1/2,1/2;1/2,1,1/16,1/16,1/16;1/2,1/16,1,1/16,1/16;
     1/2,1/16,1/16,1,1/16;1/2,1/16,1/16,1/16,1]

def poly5 {R : Type*} [CommRing R] (a b c d e : R) : R :=
  16*a^2 + 16*a*(b+c+d+e) + 15*(b^2+c^2+d^2+e^2) + (b+c+d+e)^2

theorem qfive (x : Fin 5 → ℝ) :
    16 * quadForm five x = poly5 (x 0) (x 1) (x 2) (x 3) (x 4) := by
  simp [five, poly5, quadForm, dotProduct, mulVec, Fin.sum_univ_succ]
  ring

theorem fivePos : IsPosDef five := by
  refine ⟨?_, fun x hx => ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · have H := qfive x
    let a := x 0
    let b := x 1
    let c := x 2
    let d := x 3
    let e := x 4
    have E : 16 * quadForm five x = 16*(a+(b+c+d+e)/2)^2 + 3*(b^2+c^2+d^2+e^2) +
        3*((b-c)^2+(b-d)^2+(b-e)^2+(c-d)^2+(c-e)^2+(d-e)^2) := by
      rw [H]; change poly5 a b c d e = _; unfold poly5; ring
    by_contra! hz
    have hf : a+(b+c+d+e)/2 = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> by_contra hn <;>
        nlinarith only [E, hz, sq_pos_of_ne_zero hn, sq_nonneg (a+(b+c+d+e)/2),
          sq_nonneg b, sq_nonneg c, sq_nonneg d, sq_nonneg e, sq_nonneg (b-c), sq_nonneg (b-d),
          sq_nonneg (b-e), sq_nonneg (c-d), sq_nonneg (c-e), sq_nonneg (d-e)]
    apply hx
    have ha : a = 0 := by linarith [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2]
    funext i; fin_cases i
    exacts [ha, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2]

def tf (i : Fin 3) : ℤ := (i.val : ℤ) - 1

theorem tcase (z : ℤ) (hz : z = -1 ∨ z = 0 ∨ z = 1) : ∃ i, z = tf i := by
  rcases hz with rfl|rfl|rfl
  exacts [⟨0,rfl⟩, ⟨1,rfl⟩, ⟨2,rfl⟩]

set_option maxHeartbeats 1000000 in
theorem tcheck : ∀ a b c d e : Fin 3, (tf a ≠ 0 ∨ tf b ≠ 0 ∨ tf c ≠ 0 ∨ tf d ≠ 0 ∨ tf e ≠ 0) →
    16 ≤ poly5 (tf a) (tf b) (tf c) (tf d) (tf e) := by
  decide +kernel

theorem obstruction :
    IsPosDef five ∧ (∀ (k : Fin 5) (hk : k.1 + 1 < 5), 0 ≤ five k ⟨k.1 + 1, hk⟩) ∧
    (∀ (k : Fin 5) (w : Fin 5 → ℤ), (∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1) →
      IsTailPrimitive k w → five k k ≤ quadForm five (fun i => (w i : ℝ))) ∧
    ¬ IsMinkowskiReduced five := by
  have hd : ∀ k, five k k = 1 := by intro k; fin_cases k <;> rfl
  refine ⟨fivePos, ?_, ?_, ?_⟩
  · intro k hk; fin_cases k <;> norm_num [five] at *
  · intro k w hw ht
    have hn : w 0 ≠ 0 ∨ w 1 ≠ 0 ∨ w 2 ≠ 0 ∨ w 3 ≠ 0 ∨ w 4 ≠ 0 := by
      by_contra! hz
      obtain ⟨v,hv⟩ := ht
      simp [Fin.sum_univ_succ, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2] at hv
    obtain ⟨a,ha⟩ := tcase _ (hw 0)
    obtain ⟨b,hb⟩ := tcase _ (hw 1)
    obtain ⟨c,hc⟩ := tcase _ (hw 2)
    obtain ⟨d,hd'⟩ := tcase _ (hw 3)
    obtain ⟨e,he⟩ := tcase _ (hw 4)
    rw [ha,hb,hc,hd',he] at hn
    have hi := tcheck a b c d e hn
    have hr : (16 : ℝ) ≤ poly5 (tf a : ℝ) (tf b : ℝ) (tf c : ℝ) (tf d : ℝ) (tf e : ℝ) := by
      unfold poly5 at hi ⊢; exact_mod_cast hi
    have H := qfive (fun i => (w i : ℝ))
    simp only [ha,hb,hc,hd',he] at H
    rw [hd]; linarith
  · intro h
    let w : Fin 5 → ℤ := ![-2,1,1,1,1]
    have h1 := h.2.1 0 w (tail 0 1 (by decide) w rfl)
    have H := qfive (fun i => (w i : ℝ))
    simp only [show w 0 = -2 from rfl, show w 1 = 1 from rfl, show w 2 = 1 from rfl,
      show w 3 = 1 from rfl, show w 4 = 1 from rfl] at H
    norm_num [poly5] at H
    rw [hd] at h1
    linarith

end OMA.P_mo_176033

open OMA.P_mo_176033

theorem OMA.solution : type_of% @OMA.S_mo_176033.main := by
  refine ⟨⟨fun A c hc hA => ps hc hA, fun A B hA hB => pa hA hB, fun A U hA hU => pc hA hU⟩,
    ⟨?_, ?_, fun A hA => bounds hA⟩, ⟨binary, gauss, hermite, hex⟩, ⟨five, obstruction⟩⟩
  · intro n A c hc hA
    refine ⟨ps hc hA.1, fun k v hv => ?_, fun k hk => ?_⟩
    · rw [qs]; exact mul_le_mul_of_nonneg_left (hA.2.1 k v hv) hc.le
    · exact mul_nonneg hc.le (hA.2.2 k hk)
  · intro n A B hA hB
    refine ⟨pa hA.1 hB.1, fun k v hv => ?_, fun k hk => ?_⟩
    · rw [qa]; exact add_le_add (hA.2.1 k v hv) (hB.2.1 k v hv)
    · exact add_nonneg (hA.2.2 k hk) (hB.2.2 k hk)
