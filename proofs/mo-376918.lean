import OMAStatements.S_mo_376918

open OMA.S_mo_376918
open scoped BigOperators

namespace OMA.P_mo_376918

variable {A : Type} [NonUnitalNonAssocCommRing A] [Module ℝ A]
  [SMulCommClass ℝ A A] [IsScalarTower ℝ A A] [IsCommJordan A]

lemma polar (a b c z : A) :
    (a * ((b*c)*z) - (b*c)*(a*z)) +
    (b * ((c*a)*z) - (c*a)*(b*z)) +
    (c * ((a*b)*z) - (a*b)*(c*z)) = 0 := by
  have h := congrArg (fun f : AddMonoid.End A => f z)
    (two_nsmul_lie_lmul_lmul_add_add_eq_zero a b c)
  change (2 : ℕ) • ((a * ((b*c)*z) - (b*c)*(a*z)) +
    (b * ((c*a)*z) - (c*a)*(b*z)) +
    (c * ((a*b)*z) - (a*b)*(c*z))) = 0 at h
  have h' : (2 : ℝ) • ((a * ((b*c)*z) - (b*c)*(a*z)) +
    (b * ((c*a)*z) - (c*a)*(b*z)) +
    (c * ((a*b)*z) - (a*b)*(c*z))) = 0 := by
    simpa only [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat] using h
  exact (smul_eq_zero.mp h').resolve_left (by norm_num)

lemma comm (a b : A) (ha : a*a=a) (hab : a*b=0) (y : A) :
    a*(b*y)=b*(a*y) := by
  have h := polar a a b y
  rw [mul_comm b a, hab, ha] at h
  simp at h
  exact (sub_eq_zero.mp h).symm

lemma cube (a : A) (ha : a*a=a) (y : A) :
    (2:ℝ) • (a*(a*(a*y))) - (3:ℝ) • (a*(a*y)) + a*y = 0 := by
  have h := polar a a y a
  rw [mul_comm y a, ha, ha] at h
  rw [mul_comm (a*y) a] at h
  rw [mul_comm y a] at h
  linear_combination (norm := module) h

lemma cross (a b : A) (ha : a*a=a) (hab : a*b=0) (y : A) :
    (2:ℝ) • (a*(a*(b*y))) = a*(b*y) := by
  have hc := comm a b ha hab
  have h := polar a a y b
  rw [mul_comm y a, ha, hab] at h
  simp only [mul_zero, sub_zero, zero_mul, sub_self, add_zero] at h
  rw [mul_comm (a*y) b, mul_comm y b, ← hc y] at h
  linear_combination (norm := module) h

lemma triple (a b c : A) (ha : a*a=a) (hb : b*b=b)
    (hab : a*b=0) (hac : a*c=0) (hbc : b*c=0) (y : A) :
    a*(b*(c*y)) = 0 := by
  have h := polar a b y c
  rw [hab, hac, hbc] at h
  simp only [mul_zero, sub_zero, zero_mul, sub_self, add_zero] at h
  rw [mul_comm (b*y) c, ← comm b c hb hbc y,
    mul_comm y a, mul_comm (a*y) c, ← comm a c ha hac y,
    ← comm a b ha hab (c*y)] at h
  linear_combination (norm := module) (1/2:ℝ) • h

end OMA.P_mo_376918

open OMA.P_mo_376918

theorem OMA.solution : type_of% @OMA.S_mo_376918.main := by
  classical
  intro A _ _ _ _ _ B hs hp hB e he r c hc ho hsum lam x hx
  have hcomm (i j : Fin r) (y : A) : c i * (c j * y) = c j * (c i * y) := by
    by_cases hij : i = j
    · subst j; rfl
    · exact comm _ _ (hc i) (ho i j hij) y
  have hcross (i j : Fin r) (hij : i ≠ j) (y : A) :
      (2:ℝ) • (c i * (c i * (c j * y))) = c i * (c j * y) :=
    cross _ _ (hc i) (ho i j hij) y
  let w (y : A) (i j : Fin r) : A :=
    (2:ℝ) • (c i * (c j * y)) - if i = j then c i * y else 0
  have hw (y : A) : y = ∑ i, ∑ j, w y i j := by
    have H (i : Fin r) : ∑ j, w y i j = c i * y := by
      simp only [w, Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.mul_sum,
        ← Finset.sum_mul, hsum, he, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      module
    simp_rw [H]
    rw [← Finset.sum_mul, hsum, he]
  have hwe (y : A) (i j k : Fin r) : c k * w y i j =
      (((if k = i then 1 else 0) + (if k = j then 1 else 0)) / 2 : ℝ) • w y i j := by
    by_cases hij : i = j
    · subst j
      simp only [w, if_true, mul_sub, mul_smul_comm]
      by_cases hki : k = i
      · subst k
        simp only [if_true]
        have h := cube (c i) (hc i) y
        linear_combination (norm := module) h
      · simp only [hki, if_false]
        rw [hcomm k i (c i * y), hcomm k i y, hcross i k (Ne.symm hki) y]
        module
    · simp only [w, hij, if_false, sub_zero, mul_smul_comm]
      by_cases hki : k = i
      · subst k
        simp only [if_true, hij, if_false]
        rw [hcross i j hij y]
        module
      · by_cases hkj : k = j
        · subst k
          simp only [if_true, hki, if_false]
          rw [hcomm i j y, hcross j i hki y]
          module
        · simp only [hki, hkj, if_false]
          rw [triple _ _ _ (hc k) (hc i) (ho k i hki) (ho k j hkj) (ho i j hij) y]
          module
  have eig (i j : Fin r) (v : A)
      (hv : ∀ k, c k * v = (((if k = i then 1 else 0) + (if k = j then 1 else 0)) / 2 : ℝ) • v) :
      x*v = ((lam i + lam j)/2) • v := by
    rw [hx, Finset.sum_mul]
    simp_rw [smul_mul_assoc, hv, smul_smul]
    rw [← Finset.sum_smul]
    congr 1
    simp_rw [← mul_div_assoc, mul_add, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    simp
  refine ⟨fun y => ⟨w y, hw y, hwe y⟩, eig, ?_⟩
  intro μ y hy hμ
  by_contra! hn
  have hz (i j : Fin r) : B y (w y i j) = 0 := by
    have h := hB x y (w y i j)
    rw [hμ, eig i j _ (hwe y i j)] at h
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    exact (mul_eq_zero.mp (show (μ - (lam i + lam j)/2) * B y (w y i j) = 0 by linarith)).resolve_left (sub_ne_zero.mpr (hn i j)) 
  have hyy : B y y = 0 := by
    conv_lhs => arg 2; rw [hw y]
    simp [hz]
  exact (ne_of_gt (hp y hy)) hyy
