import OMAStatements.S_mo_92207
import Mathlib.Tactic

open Matrix OMA.S_mo_92207
namespace AL
variable {m N : ℕ} {F : Type} [Field F]
abbrev S (m : ℕ) := SpecialLinearGroup (Fin (m+1)) ℤ
abbrev G (m : ℕ) (F : Type) [Field F] := GeneralLinearGroup (Fin (m+1)) F

lemma prod {A B : S m} (a : gamma0Mem m N A) (b : gamma0Mem m N B) :
    gamma0Mem m N (A * B) := by
  intro j hj
  change (N : ℤ) ∣ (A.val * B.val) (Fin.last m) j
  rw [Matrix.mul_apply]
  apply Finset.dvd_sum
  intro k _
  by_cases hk : k = Fin.last m
  · subst k
    exact dvd_mul_of_dvd_right (b j hj) _
  exact dvd_mul_of_dvd_left (a k hk) _

lemma inverse {A : S m} (a : gamma0Mem m N A) : gamma0Mem m N A⁻¹ := by
  let l := Fin.last m
  let B := (A⁻¹).val
  have d (j : Fin (m+1)) : (N : ℤ) ∣ (1 : Matrix _ _ ℤ) l j - A.val l l * B l j := by
    have e : A.val * B = 1 := congrArg Subtype.val (mul_inv_cancel A)
    rw [← e, Matrix.mul_apply, ← Finset.sum_erase_add _ _ (Finset.mem_univ l), add_sub_cancel_right]
    exact Finset.dvd_sum fun k hk => dvd_mul_of_dvd_left (a k (Finset.mem_erase.mp hk).1) _
  intro j hj
  change j ≠ l at hj
  have u := d l
  have v := d j
  rw [one_apply_eq] at u
  rw [one_apply_ne hj.symm] at v
  have w := dvd_sub (dvd_mul_of_dvd_right u (B l j)) (dvd_mul_of_dvd_right v (B l l))
  change (N : ℤ) ∣ B l j
  rwa [show B l j * (1 - A.val l l * B l l) - B l l * (0 - A.val l l * B l j) = B l j by ring] at w

lemma cm (g h : G m F) : contragredientGL m F (g*h) =
    contragredientGL m F g * contragredientGL m F h := by
  apply Units.ext
  exact transpose_mul h.inv g.inv

lemma cc (g : G m F) : contragredientGL m F (contragredientGL m F g) = g := by
  apply Units.ext
  rfl

variable (h : (N : F) ≠ 0)

lemma cd : contragredientGL m F (atkinLehnerDiagGL m N F h) =
    (atkinLehnerDiagGL m N F h)⁻¹ := by
  apply Units.ext
  exact diagonal_transpose _

lemma twice (g : G m F) :
    atkinLehnerDiagGL m N F h * contragredientGL m F
      (atkinLehnerDiagGL m N F h * contragredientGL m F g) = g := by
  rw [cm, cd, cc, mul_inv_cancel_left]

lemma liftGL [CharZero F] (A : S m) (a : gamma0Mem m N A) :
    ∃! B : S m, gamma0Mem m N B ∧
      slIntToGL m F B = atkinLehnerConj m N F h (slIntToGL m F A) := by
  let l := Fin.last m
  let T := (A⁻¹).val
  let M : Matrix (Fin (m+1)) (Fin (m+1)) ℤ := Matrix.of fun i j =>
    if i = l then (if j = l then T j i else N * T j i)
    else if j = l then T j i / N else T j i
  let D := atkinLehnerDiagGL m N F h
  have eq : (Int.castRingHom F).mapMatrix M =
      D.val * (T.map (Int.cast : ℤ → F))ᵀ * D.inv := by
    ext i j
    change (M i j : F) = (atkinLehnerDiag m N F * (T.map (Int.cast : ℤ → F))ᵀ *
      atkinLehnerDiagInv m N F) i j
    rw [atkinLehnerDiag, atkinLehnerDiagInv, mul_diagonal, diagonal_mul]
    by_cases hi : i = l <;> by_cases hj : j = l <;>
      simp [M, ← show l = Fin.last m from rfl, hi, hj]
    · field_simp
    · rw [← div_eq_mul_inv, eq_div_iff h]
      exact_mod_cast Int.ediv_mul_cancel (inverse a i hi)
  have detM : M.det = 1 := by
    apply (Int.cast_injective (α := F))
    change (Int.castRingHom F) M.det = _
    rw [RingHom.map_det, eq, det_mul, det_mul, det_transpose]
    change D.val.det * ((Int.castRingHom F).mapMatrix T).det * D.inv.det = _
    rw [← RingHom.map_det (Int.castRingHom F), show T.det = 1 from (A⁻¹).property,
      map_one, mul_one, ← det_mul, D.val_inv, det_one, Int.cast_one]
  refine ⟨⟨M,detM⟩, ⟨?_, Units.ext eq⟩, ?_⟩
  · intro j hj
    change (N : ℤ) ∣ M l j
    change j ≠ l at hj
    simp [M, hj]
  · intro C hc
    apply Subtype.ext
    ext i j
    apply (Int.cast_injective (α := F))
    exact congrArg (fun g : G m F => g.val i j) (hc.2.trans
      (show slIntToGL m F ⟨M,detM⟩ = atkinLehnerConj m N F h (slIntToGL m F A)
        from Units.ext eq).symm)

lemma witness (hm : 2 ≤ m) :
    ∃ A : S m, gamma0Mem m N A ∧ A.val.trace = (m+1 : ℕ) ∧
      (A⁻¹).val.trace = ((m+1 : ℕ) : ℤ) - N := by
  let i : Fin (m+1) := ⟨0, by omega⟩
  let j : Fin (m+1) := ⟨1, by omega⟩
  let k := Fin.last m
  have a : i ≠ j := by simp [i,j]
  have b : j ≠ k := by simp [j,k, Fin.ext_iff]; omega
  have c : k ≠ i := by simp [i,k, Fin.ext_iff]; omega
  let X := SpecialLinearGroup.transvection a (1 : ℤ)
  let Y := SpecialLinearGroup.transvection c (N : ℤ)
  let Z := SpecialLinearGroup.transvection b (1 : ℤ)
  refine ⟨X * Y * Z, prod (prod ?_ ?_) ?_, ?_, ?_⟩
  all_goals
    try
      intro t ht
      change t ≠ k at ht
      simp [X,Y,Z, SpecialLinearGroup.transvection_coe,
        single_apply, one_apply, ← show k = Fin.last m from rfl, ht.symm]
      try split <;> simp
  all_goals
    simp [X,Y,Z, _root_.mul_inv_rev, SpecialLinearGroup.transvection_inv,
      SpecialLinearGroup.transvection_coe, add_mul, mul_add,
      single_mul_single_same, single_mul_single_of_ne, a, b, c, a.symm, b.symm, c.symm,
      trace_single_eq_of_ne, sub_eq_add_neg]

lemma two (g : G 1 F) (hg : g.val.det = 1) :
    atkinLehnerDiagGL 1 N F h * contragredientGL 1 F g =
      frickeGL2 N F h * g * (frickeGL2 1 F (by simp))⁻¹ := by
  have inv : g.inv = adjugate g.val := by
    calc
      _ = g.inv * (g.val * adjugate g.val) := by rw [mul_adjugate, hg, one_smul, mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, g.inv_val, one_mul]
  apply Units.ext
  change atkinLehnerDiag 1 N F * g.invᵀ = _
  rw [inv, adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [atkinLehnerDiag, frickeGL2, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply,
      Fin.last, vecMul, dotProduct]

lemma orth (k : G m F) (hk : k.valᵀ * k.val = 1) : contragredientGL m F k = k := by
  apply Units.ext
  change k.invᵀ = k.val
  rw [show k.inv = k.valᵀ by
        calc
          _ = (k.valᵀ * k.val) * k.inv := by rw [hk, one_mul]
          _ = _ := by rw [Matrix.mul_assoc, k.val_inv, mul_one],
      transpose_transpose]

lemma tr (A : S m) : (slIntToGL m F A).val.trace = (A.val.trace : F) := by
  simp [slIntToGL, Matrix.trace, Matrix.diag]

lemma conjtr (W g : G m F) : (W * g * W⁻¹).val.trace = g.val.trace :=
  trace_units_conj W g.val

lemma left [CharZero F] {V : Type} (f : G m F → V) (hf : IsLeftGamma0Inv m N F V f) :
    IsLeftGamma0Inv m N F V (atkinLehnerOp m N F h V f) := by
  intro A a g
  obtain ⟨B, ⟨b,e⟩, _⟩ := liftGL h A a
  unfold atkinLehnerOp
  rw [cm, ← hf B b (atkinLehnerDiagGL m N F h * contragredientGL m F g),
    e, atkinLehnerConj, _root_.mul_assoc, inv_mul_cancel_left, _root_.mul_assoc]

lemma right {V : Type} (f : G m F → V) (hf : IsRightOrthInv m F V f) :
    IsRightOrthInv m F V (atkinLehnerOp m N F h V f) := by
  intro g k hk
  unfold atkinLehnerOp
  rw [cm, orth k hk, ← _root_.mul_assoc, hf _ k hk]

lemma cs (c : Fˣ) : contragredientGL m F (scalarGL m F c) = scalarGL m F c⁻¹ := by
  apply Units.ext
  exact diagonal_transpose _

lemma sc (c : Fˣ) (g : G m F) : g * scalarGL m F c = scalarGL m F c * g := by
  apply Units.ext
  exact (Matrix.scalar_commute (c : F) (Commute.all _) g.val).symm

lemma ci (g : G m F) : contragredientGL m F g⁻¹ = (contragredientGL m F g)⁻¹ := by
  apply Units.ext
  rfl

end AL
open AL

theorem OMA.solution : type_of% @OMA.S_mo_92207.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m N hn
    refine ⟨?_, fun _ _ => AL.prod, fun _ => AL.inverse, ?_⟩
    · intro j hj
      change (N : ℤ) ∣ (1 : Matrix _ _ ℤ) (Fin.last m) j
      simp [one_apply_ne hj.symm]
    intro F _ _ h
    refine ⟨?_, ?_, liftGL h⟩
    · intro g k
      unfold atkinLehnerConj
      rw [cm]
      group
    · intro g
      unfold atkinLehnerConj
      rw [cm, ci, cd, inv_inv, ← _root_.mul_assoc, twice]
      group
  · intro m N hn F _ _ V _ _ h
    refine ⟨?_, AL.left h, AL.right h, ?_, ?_⟩
    · intro f
      funext g
      simp only [atkinLehnerOp, twice]
    · intro f χ hf c g
      unfold atkinLehnerOp
      rw [cm, cs, ← _root_.mul_assoc, sc, _root_.mul_assoc, hf]
    intro f a b
    let w := atkinLehnerOp m N F h V f
    have u := AL.left h f a
    have v := AL.right h f b
    refine ⟨fun g => (2 : ℚ)⁻¹ • (f g + w g), fun g => (2 : ℚ)⁻¹ • (f g - w g),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro A ha g
      dsimp [w]
      rw [a A ha, u A ha]
    · intro g k hk
      dsimp [w]
      rw [b g k hk, v g k hk]
    · intro A ha g
      dsimp [w]
      rw [a A ha, u A ha]
    · intro g k hk
      dsimp [w]
      rw [b g k hk, v g k hk]
    · funext g
      simp only [w, atkinLehnerOp, twice, add_comm]
    · funext g
      simp only [w, atkinLehnerOp, twice, Pi.neg_apply, ← smul_neg, neg_sub]
    · funext g
      simp only [Pi.add_apply, ← smul_add]
      rw [show f g + w g + (f g - w g) = (2 : ℚ) • f g by rw [two_smul]; abel,
        inv_smul_smul₀ (by norm_num : (2 : ℚ) ≠ 0)]
  · intro N hn F _ _ V h
    let J := frickeGL2 1 F (by simp)
    have e : atkinLehnerDiagGL 1 N F h * J = frickeGL2 N F h := by
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [J, atkinLehnerDiagGL, atkinLehnerDiag, frickeGL2, diagonal_apply, Fin.last]
    constructor
    · intro g hg
      unfold atkinLehnerConj
      rw [two h g hg, _root_.mul_assoc, ← _root_.mul_inv_rev, e]
    · intro f hf g hg
      unfold atkinLehnerOp
      rw [two h g hg]
      apply hf
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [frickeGL2, Matrix.mul_apply, Fin.sum_univ_two]
  · intro m N hm hn F _ _ h
    obtain ⟨A,a,p,q⟩ := witness (N := N) hm
    have x : (slIntToGL m F A).val.trace = ((m+1 : ℕ) : F) := by
      rw [AL.tr, p, Int.cast_natCast]
    have y : (atkinLehnerConj m N F h (slIntToGL m F A)).val.trace =
        ((m+1 : ℕ) : F) - N := by
      rw [atkinLehnerConj, conjtr]
      change (slIntToGL m F A⁻¹).valᵀ.trace = _
      rw [trace_transpose, AL.tr, q, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    have z : (atkinLehnerConj m N F h (slIntToGL m F A)).val.trace ≠
        (slIntToGL m F A).val.trace := by rw [y, x]; simpa [sub_eq_add_neg] using h
    refine ⟨⟨A,a,x,y,z⟩, ?_⟩
    rintro ⟨W,hw⟩
    apply z
    rw [← hw A a, conjtr]
