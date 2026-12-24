import OMAStatements.S_mo_458260

open OMA.S_mo_458260
open scoped ContDiff Quaternion Matrix.Norms.Elementwise
namespace OMA.P_mo_458260

noncomputable def q (z : ℂ) (n : ℕ) : ℍ := Quaternion.ofComplex (z ^ n)
def rem (i j : Fin 3) : Fin 3 := if i ≠ 0 ∧ j ≠ 0 then 0 else if i ≠ 1 ∧ j ≠ 1 then 1 else 2

lemma rem_sym : ∀ i j, rem i j = rem j i := by decide
lemma rem_eq : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → rem i j = k := by decide

lemma qnorm (z : Circle) (n : ℕ) : Quaternion.normSq (q z n) = 1 := by
  rw [q, Quaternion.normSq_def']
  simp only [Quaternion.coe_ofComplex, Quaternion.re_coeComplex, Quaternion.imI_coeComplex,
    Quaternion.imJ_coeComplex, Quaternion.imK_coeComplex, zero_pow (by decide : 2 ≠ 0), add_zero]
  have h : Complex.normSq ((z : ℂ) ^ n) = 1 := by rw [Complex.normSq_eq_norm_sq, norm_pow, z.norm_coe, one_pow, one_pow]
  simpa [Complex.normSq_apply, pow_two] using h

lemma qunit (z : Circle) (n : ℕ) : q z n * star (q z n) = 1 :=
  by rw [Quaternion.self_mul_star, qnorm]; rfl
lemma qunit' (z : Circle) (n : ℕ) : star (q z n) * q z n = 1 :=
  by rw [Quaternion.star_mul_self, qnorm]; rfl

lemma cancelQ (p x : ℍ) (h : p * star p = 1) : p * (star p * x) = x := by
  rw [← mul_assoc, h, one_mul]

noncomputable def T (z : ℂ) (i j : Fin 3) (x : Octonion) : Octonion :=
  if i = j then x else
    (q z i.val * x.1 * star (q z j.val), q z 3 * x.2 * star (q z (rem i j).val))

lemma Tadd (z : ℂ) (i j : Fin 3) (x y : Octonion) :
    T z i j (x + y) = T z i j x + T z i j y := by
  by_cases h : i = j <;> simp [T, h, mul_add, add_mul]

lemma Tstar (z : ℂ) (i j : Fin 3) (x : Octonion) :
    T z j i (octStar x) = octStar (T z i j x) := by
  by_cases h : i = j
  · subst j; simp [T]
  · simp [T, h, Ne.symm h, octStar, star_mul, rem_sym j i, mul_assoc]

lemma octnorm (x : Octonion) :
    octMul x (octStar x) = octReal (Quaternion.normSq x.1 + Quaternion.normSq x.2) := by
  simp [octMul, octStar, octReal, Quaternion.self_mul_star, Quaternion.star_mul_self,
    ← Quaternion.coe_add]

lemma Tnorm (z : Circle) (i j : Fin 3) (x : Octonion) :
    Quaternion.normSq (T z i j x).1 + Quaternion.normSq (T z i j x).2 =
      Quaternion.normSq x.1 + Quaternion.normSq x.2 := by
  by_cases h : i = j <;> simp [T, h, map_mul, Quaternion.normSq_star, qnorm]

lemma octLeft (r : ℝ) (x : Octonion) : octMul (octReal r) x = r • x := by
  simp [octMul, octReal, Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul] <;> rfl
lemma octRight (r : ℝ) (x : Octonion) : octMul x (octReal r) = r • x := by
  simp [octMul, octReal, Quaternion.star_coe, Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul] <;> rfl
lemma Tsmul (z : ℂ) (i j : Fin 3) (r : ℝ) (x : Octonion) :
    T z i j (r • x) = r • T z i j x := by
  by_cases h : i = j <;> simp [T, h, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

lemma Tcross (z : Circle) (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (x y : Octonion) :
    T z i k (octMul x y) = octMul (T z i j x) (T z j k y) := by
  have h₁ := rem_eq i j k hij hjk hik
  have h₂ := rem_eq j k i hjk (Ne.symm hik) (Ne.symm hij)
  have h₃ := rem_eq i k j hik (Ne.symm hjk) hij
  have can (n : ℕ) (a : ℍ) : star (q z n) * (q z n * a) = a := by
    rw [← mul_assoc, qunit', one_mul]
  have can' (n : ℕ) (a : ℍ) : q z n * (star (q z n) * a) = a :=
    cancelQ _ _ (qunit z n)
  simp [T, hij, hjk, hik, h₁, h₂, h₃, octMul, mul_sub, sub_mul, mul_add, add_mul,
    star_mul, mul_assoc, can, can', qunit, qunit']

noncomputable def F (p : ℂ × Ambient) : Ambient := fun i j => T p.1 i j (p.2 i j)

lemma preserves (z : Circle) (X : CayleyPlane) : F (z, X.val) ∈ cayleyPlane := by
  rcases X.property with ⟨hd, hs, ht, hp⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; simpa [F, T] using hd i
  · intro i j; simpa [F, hs i j] using Tstar z i j (X.val i j)
  · simpa [F, T] using ht
  · intro i j
    have equiv (k : Fin 3) :
        octMul (T z i k (X.val i k)) (T z k j (X.val k j)) =
          T z i j (octMul (X.val i k) (X.val k j)) := by
      by_cases hik : i = k
      · subst k
        rw [show T z i i (X.val i i) = X.val i i by simp [T], hd i, octLeft, octLeft, Tsmul]
      by_cases hkj : k = j
      · subst k
        rw [show T z j j (X.val j j) = X.val j j by simp [T], hd j, octRight, octRight, Tsmul]
      by_cases hij : i = j
      · subst j
        rw [hs i k, Tstar, octnorm, octnorm, Tnorm]
        simp [T]
      exact (Tcross z i k j hik hkj hij _ _).symm
    change (∑ k, octMul (T z i k (X.val i k)) (T z k j (X.val k j))) = T z i j (X.val i j)
    simp_rw [equiv]
    rw [Fin.sum_univ_three, ← Tadd, ← Tadd]
    have he := hp i j
    rw [Fin.sum_univ_three] at he
    exact congrArg (T z i j) he

lemma qmul (z w : ℂ) (n : ℕ) : q (z*w) n = q z n * q w n := by simp [q, mul_pow]

noncomputable def action : MulAction Circle CayleyPlane where
  smul z X := ⟨F (z, X.val), preserves z X⟩
  one_smul X := by
    apply Subtype.ext
    funext i j
    change T (↑(1 : Circle)) i j (X.val i j) = X.val i j
    by_cases h : i = j <;> simp [T, h, q]
  mul_smul z w X := by
    apply Subtype.ext
    funext i j
    change T (↑(z*w)) i j (X.val i j) = T z i j (T w i j (X.val i j))
    by_cases h : i = j <;> simp [T, h, qmul, star_mul, mul_assoc]

lemma smoothF : ContDiff ℝ ∞ F := by
  have cq (n : ℕ) : ContDiff ℝ ∞ (fun p : ℂ × Ambient => q p.1 n) :=
    (Quaternion.ofComplex.toLinearMap.toContinuousLinearMap.contDiff).comp (contDiff_fst.pow n)
  let sl : ℍ →ₗ[ℝ] ℍ :=
    { toFun := star
      map_add' := star_add
      map_smul' := Quaternion.star_smul }
  have cs (n : ℕ) : ContDiff ℝ ∞ (fun p : ℂ × Ambient => star (q p.1 n)) :=
    (sl.toContinuousLinearMap.contDiff).comp (cq n)
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  have cx : ContDiff ℝ ∞ (fun p : ℂ × Ambient => p.2 i j) :=
    (contDiff_apply_apply ℝ Octonion i j).comp contDiff_snd
  by_cases h : i = j
  · simpa [F, T, h] using cx
  simpa [F, T, h] using (((cq i.val).mul cx.fst).mul (cs j.val)).prodMk
    (((cq 3).mul cx.snd).mul (cs (rem i j).val))

noncomputable def testZ : Circle :=
  ⟨⟨3/5, 4/5⟩, mem_sphere_zero_iff_norm.mpr (by norm_num [Complex.norm_def, Complex.normSq_apply])⟩

lemma distinctRe (i j : Fin 4) (h : i ≠ j) : (q testZ i.val).re ≠ (q testZ j.val).re := by
  fin_cases i <;> fin_cases j <;> norm_num [q, testZ, pow_succ, Complex.mul_re, Complex.mul_im] at *

lemma reComm (a b : ℍ) : (a*b).re = (b*a).re := by simp [Quaternion.re_mul]; ring

lemma vanish (m n : Fin 4) (h : m ≠ n) (a : ℍ)
    (ha : q testZ m.val * a * star (q testZ n.val) = a) : a = 0 := by
  by_contra hn
  have e := congrArg (fun t : ℍ => t * q testZ n.val) ha
  simp only [mul_assoc, qunit', mul_one] at e
  have e' := congrArg (fun t : ℍ => t * a⁻¹) e
  simp only [mul_assoc, mul_inv_cancel₀ hn, mul_one] at e'
  apply distinctRe m n h
  rw [e', reComm a, mul_assoc, inv_mul_cancel₀ hn, mul_one]

noncomputable def diag (k : Fin 3) : CayleyPlane :=
  ⟨fun i j => if i = k ∧ j = k then octReal 1 else 0, by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i; fin_cases k <;> fin_cases i <;> simp [octReal] <;> rfl
    · intro i j; fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [octReal, octStar] <;> rfl
    · fin_cases k <;> simp [Fin.sum_univ_three, octReal]
    · intro i j; fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three, octReal, octMul]⟩

end OMA.P_mo_458260
open OMA.P_mo_458260

theorem OMA.solution : type_of% @OMA.S_mo_458260.main := by
  refine ⟨action, ⟨F, smoothF.contDiffOn, fun z x => by change F (z, x.val) = (action.smul z x).val; rfl⟩, ?_⟩
  have eqRange : {x : CayleyPlane | ∀ z : Circle, action.smul z x = x} = Set.range diag := by
    ext x
    constructor
    · intro hx
      have off (i j : Fin 3) (h : i ≠ j) : x.val i j = 0 := by
        have e := congrArg (fun y : CayleyPlane => y.val i j) (hx testZ)
        change T testZ i j (x.val i j) = x.val i j at e
        simp only [T, if_neg h] at e
        apply Prod.ext
        · apply vanish (⟨i.val, by omega⟩ : Fin 4) ⟨j.val, by omega⟩
          · intro ee; apply h; exact Fin.ext (congrArg (fun k : Fin 4 => k.val) ee)
          · exact congrArg Prod.fst e
        · apply vanish (3 : Fin 4) ⟨(rem i j).val, by omega⟩
          · intro ee; have := congrArg Fin.val ee; simp at this; omega
          · exact congrArg Prod.snd e
      rcases x.property with ⟨hd, hs, ht, hp⟩
      have idempot (i : Fin 3) : (x.val i i).1.re ^ 2 = (x.val i i).1.re := by
        have e := hp i i
        rw [Finset.sum_eq_single i] at e
        · have ee : octMul (x.val i i) (x.val i i) =
              octReal ((x.val i i).1.re ^ 2) := by
            rw [show octMul (x.val i i) (x.val i i) =
              octMul (octReal (x.val i i).1.re) (octReal (x.val i i).1.re) from
                congrArg₂ octMul (hd i) (hd i)]
            simp [octMul, octReal, pow_two, Quaternion.coe_mul]
          rw [ee] at e
          exact congrArg (fun a : Octonion => a.1.re) e
        · intro k hk hki
          rw [off i k (Ne.symm hki)]
          simp [octMul]
        · simp
      have bin (i : Fin 3) : (x.val i i).1.re = 0 ∨ (x.val i i).1.re = 1 := by
        have e := idempot i
        have : (x.val i i).1.re * ((x.val i i).1.re - 1) = 0 := by nlinarith
        rcases mul_eq_zero.mp this with h | h
        · exact Or.inl h
        · exact Or.inr (by linarith)
      have mk (k : Fin 3) (hk : (x.val k k).1.re = 1)
          (ho : ∀ i, i ≠ k → (x.val i i).1.re = 0) : x ∈ Set.range diag := by
        refine ⟨k, Subtype.ext ?_⟩
        funext i j
        change (if i = k ∧ j = k then octReal 1 else 0) = x.val i j
        by_cases hij : i = j
        · subst j
          by_cases hik : i = k
          · subst i; simp only [and_self, if_true]; rw [hd k, hk]
          · simp only [hik, false_and, if_false]; rw [hd i, ho i hik]; rfl
        · have hi : ¬(i = k ∧ j = k) := by rintro ⟨rfl, rfl⟩; exact hij rfl
          rw [if_neg hi, off i j hij]
      rw [Fin.sum_univ_three] at ht
      rcases bin 0 with h0 | h0 <;> rcases bin 1 with h1 | h1 <;> rcases bin 2 with h2 | h2 <;> try linarith
      · exact mk 2 h2 (by intro i hi; fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact (hi rfl).elim)
      · exact mk 1 h1 (by intro i hi; fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact (hi rfl).elim)
      · exact mk 0 h0 (by intro i hi; fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact (hi rfl).elim)
    · rintro ⟨k, rfl⟩ z
      apply Subtype.ext
      funext i j
      change T z i j ((diag k).val i j) = (diag k).val i j
      by_cases h : i = j
      · simp [T, h]
      · have hh : ¬ (i = k ∧ j = k) := by rintro ⟨rfl, rfl⟩; exact h rfl
        simp [T, diag, h, hh]
  have inj : Function.Injective diag := by
    intro i j e
    by_contra h
    have ee := congrArg (fun x : CayleyPlane => (x.val i i).1.re) e
    simp [diag, h, octReal] at ee
  rw [eqRange, ← Set.image_univ, inj.encard_image]
  simp
