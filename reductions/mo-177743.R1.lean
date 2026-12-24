import OMAStatements.S_mo_177743
import Mathlib

/-!
# Products of shifted gcds at lattice points

Credit: @i-qedaudit. The auxiliary-polynomial argument and the Pell-conic
approach to sharpness are due to zeb in MathOverflow question 177743.

A nonzero integral quadratic through the centers gives the required bound
with exponent two. This covers every set of at most five points. More
generally, membership in the kth power of every point ideal gives a uniform
divisibility estimate for the kth power of the product of the local gcds.

Away from the lines joining centers, write a point as s + t(u,v) where
(u,v) is primitive and D = max(|u|,|v|). A unimodular change of coordinates
turns each other local gcd into gcd(t + offset, determinant). The determinant
is independent of t. This already gives the quadratic bound for
t ≥ D^(|S|-3). H1 concerns points where every local gcd is small. H2 concerns
only the one-variable congruences on intermediate rays D ≤ t < D^(|S|-3).
Both hypotheses are restricted to configurations lying on no conic.

For the four corners of the unit square the exponent two is best possible.
Given any nonzero exceptional polynomial, a Pell construction gives a fixed
positive constant K and arbitrarily large points off its zero set with
height squared at most K times the gcd product. The construction starts
with a point off the zero set and preserves its residue modulo an integer
larger than the absolute value of the polynomial at that point.

https://mathoverflow.net/questions/177743
-/

namespace OMA.MultipointGCD

private theorem gcd_product {α : Type*} (S : Finset α) (a : ℕ) (f : α → ℕ) :
    Nat.gcd a (∏ s ∈ S, f s) ∣ ∏ s ∈ S, Nat.gcd a (f s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert s S hs ih =>
    rw [Finset.prod_insert hs, Finset.prod_insert hs]
    exact (gcd_mul_dvd_mul_gcd a _ _).trans (mul_dvd_mul_left _ ih)

theorem bounded_lcm_loss {α : Type*} (S : Finset α) (D : α → α → ℕ)
    (hD : ∀ s t, s ≠ t → 0 < D s t) :
    ∃ C : ℕ, 0 < C ∧ ∀ (f : α → ℕ) (n : ℕ),
      (∀ s ∈ S, f s ∣ n) →
      (∀ s ∈ S, ∀ t ∈ S, s ≠ t → Nat.gcd (f s) (f t) ∣ D s t) →
      (∏ s ∈ S, f s) ∣ C*n := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by decide, by simp⟩
  | @insert s S hs ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨(∏ t ∈ S, D s t)*C, Nat.mul_pos (Finset.prod_pos (fun t ht =>
      hD s t (fun e => hs (e ▸ ht)))) hC, ?_⟩
    intro f n hall hp
    have hold := h f n (fun t ht => hall t (Finset.mem_insert_of_mem ht))
      (fun a ha b hb hab => hp a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab)
    have hout : f s ∣ C*n := (hall _ (Finset.mem_insert_self ..)).trans (dvd_mul_left _ _)
    have hcommon : Nat.gcd (f s) (∏ t ∈ S, f t) ∣ ∏ t ∈ S, D s t :=
      (gcd_product S (f s) f).trans (Finset.prod_dvd_prod_of_dvd _ _ fun t ht =>
        hp _ (Finset.mem_insert_self ..) _ (Finset.mem_insert_of_mem ht) (fun e => hs (e ▸ ht)))
    rw [Finset.prod_insert hs, ← Nat.gcd_mul_lcm, mul_assoc]
    exact mul_dvd_mul hcommon (Nat.lcm_dvd hout hold)

theorem common_shift {x y : ℤ} (s t : ℤ × ℤ) :
    Nat.gcd (Int.gcd (x-s.1) (y-s.2)) (Int.gcd (x-t.1) (y-t.2)) ∣
      Int.gcd (s.1-t.1) (s.2-t.2) := by
  let a := Int.gcd (x-s.1) (y-s.2)
  let b := Int.gcd (x-t.1) (y-t.2)
  let g := Nat.gcd a b
  have ha : (g : ℤ) ∣ (a : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left a b)
  have hb : (g : ℤ) ∣ (b : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right a b)
  apply Int.dvd_gcd
  · change (g : ℤ) ∣ s.1-t.1
    rw [show s.1-t.1 = (x-t.1)-(x-s.1) by ring]
    exact dvd_sub (hb.trans (Int.gcd_dvd_left ..)) (ha.trans (Int.gcd_dvd_left ..))
  · change (g : ℤ) ∣ s.2-t.2
    rw [show s.2-t.2 = (y-t.2)-(y-s.2) by ring]
    exact dvd_sub (hb.trans (Int.gcd_dvd_right ..)) (ha.trans (Int.gcd_dvd_right ..))

theorem multipoint_divisor (S : Finset (ℤ × ℤ)) :
    ∃ C : ℕ, 0 < C ∧ ∀ (x y : ℤ) (n : ℕ),
      (∀ s ∈ S, Int.gcd (x-s.1) (y-s.2) ∣ n) →
      (∏ s ∈ S, Int.gcd (x-s.1) (y-s.2)) ∣ C*n := by
  obtain ⟨C,hC,h⟩ := bounded_lcm_loss S (fun s t => Int.gcd (s.1-t.1) (s.2-t.2)) (by
    intro s t hst
    by_contra! hn
    have hzero : Int.gcd (s.1-t.1) (s.2-t.2) = 0 := by omega
    have hxy := Int.gcd_eq_zero_iff.mp hzero
    exact hst (Prod.ext (sub_eq_zero.mp hxy.1) (sub_eq_zero.mp hxy.2)))
  exact ⟨C, hC, fun x y n hn => h _ n hn (fun s _ t _ _ => common_shift s t)⟩

end OMA.MultipointGCD

namespace OMA.MultipointGCD

open MvPolynomial

theorem vanishing_divisibility (F : MvPolynomial (Fin 2) ℤ) (x y a b : ℤ)
    (hz : eval ![a,b] F = 0) :
    Int.gcd (x-a) (y-b) ∣ (eval ![x,y] F).natAbs := by
  let g := Int.gcd (x-a) (y-b)
  let φ := Int.castRingHom (ZMod g)
  have hx : φ x = φ a := ((ZMod.intCast_eq_intCast_iff a x g).mpr
    (Int.modEq_iff_dvd.mpr (Int.gcd_dvd_left ..))).symm
  have hy : φ y = φ b := ((ZMod.intCast_eq_intCast_iff b y g).mpr
    (Int.modEq_iff_dvd.mpr (Int.gcd_dvd_right ..))).symm
  have heq : φ ∘ ![x,y] = φ ∘ ![a,b] := by
    funext i; fin_cases i <;> assumption
  apply Int.natCast_dvd.mp
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ g).mp
  change φ (eval ![x,y] F) = 0
  rw [map_eval, heq, ← map_eval, hz, map_zero]

/-- The height bound uses the sum of the absolute values of the coefficients. -/
theorem polynomial_height (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ)
    (hH : 1 ≤ max |x| |y|) :
    |eval ![x,y] F| ≤ (∑ m ∈ F.support, |F.coeff m|) * (max |x| |y|)^F.totalDegree := by
  classical
  let H := max |x| |y|
  have hx : |x| ≤ H := le_max_left .. 
  have hy : |y| ≤ H := le_max_right ..
  rw [eval_eq', Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun m hm => ?_
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, abs_mul, abs_pow]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hdeg := le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hdeg
  calc
    |x|^(m 0) * |y|^(m 1) ≤ H^(m 0)*H^(m 1) :=
      mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx _) (pow_le_pow_left₀ (abs_nonneg _) hy _)
        (by positivity) (pow_nonneg (le_trans (abs_nonneg _) hx) _)
    _ = H^(m 0+m 1) := (pow_add ..).symm
    _ ≤ H^F.totalDegree := pow_le_pow_right₀ hH hdeg

theorem vanishing_curve_bound (S : Finset (ℤ × ℤ)) (F : MvPolynomial (Fin 2) ℤ)
    (hS : ∀ s ∈ S, eval ![s.1,s.2] F = 0) :
    ∃ C : ℕ, 0 < C ∧ ∀ x y : ℤ,
      (∏ s ∈ S, Int.gcd (x-s.1) (y-s.2)) ∣ C*(eval ![x,y] F).natAbs := by
  obtain ⟨C,hC,h⟩ := multipoint_divisor S
  exact ⟨C,hC,fun x y => h x y _ fun s hs => vanishing_divisibility F x y s.1 s.2 (hS s hs)⟩

theorem conic_case (S : Finset (ℤ × ℤ)) (F : MvPolynomial (Fin 2) ℤ)
    (hF : F ≠ 0) (hd : F.totalDegree ≤ 2) (hS : ∀ s ∈ S, eval ![s.1,s.2] F = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ h : MvPolynomial (Fin 2) ℤ, h ≠ 0 ∧ ∃ c : ℝ, ∀ x y : ℤ, eval ![x,y] h ≠ 0 →
      ((∏ s ∈ S, Int.gcd (x-s.1) (y-s.2) : ℕ) : ℝ) ≤
        c * ((max |x| |y| : ℤ) : ℝ) ^ (2+ε) := by
  classical
  obtain ⟨C,hC,h⟩ := vanishing_curve_bound S F hS
  let K : ℤ := ∑ m ∈ F.support, |F.coeff m|
  have hK : 0 ≤ K := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨F*X 0, mul_ne_zero hF (X_ne_zero _), (C : ℝ)*(K : ℝ), ?_⟩
  intro x y hn
  have hp := mul_ne_zero_iff.mp (show eval ![x,y] F * x ≠ 0 by simpa using hn)
  have hH : 1 ≤ max |x| |y| := (show 1 ≤ |x| by have := abs_pos.mpr hp.2; omega).trans (le_max_left ..)
  have h1 := Nat.le_of_dvd (Nat.mul_pos hC (Int.natAbs_pos.mpr hp.1)) (h x y)
  have hint : ((∏ s ∈ S, Int.gcd (x-s.1) (y-s.2) : ℕ) : ℤ) ≤ (C : ℤ)*|eval ![x,y] F| := by
    simpa only [Nat.cast_mul, Int.natCast_natAbs] using (Int.ofNat_le.mpr h1)
  have h2 := hint.trans (mul_le_mul_of_nonneg_left (polynomial_height F x y hH) (Nat.cast_nonneg C))
  have h3 : ((∏ s ∈ S, Int.gcd (x-s.1) (y-s.2) : ℕ) : ℤ) ≤ (C : ℤ)*K*(max |x| |y|)^2 := by
    rw [mul_assoc]
    exact h2.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH hd) hK) (Nat.cast_nonneg C))
  have h4 : ((∏ s ∈ S, Int.gcd (x-s.1) (y-s.2) : ℕ) : ℝ) ≤
      (C : ℝ)*(K : ℝ)*((max |x| |y| : ℤ) : ℝ)^2 := by exact_mod_cast h3
  apply h4.trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast hK))
  rw [← Real.rpow_natCast _ 2]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hH) (by norm_num; linarith)

end OMA.MultipointGCD

namespace OMA.MultipointGCD

open MvPolynomial

/-- An integral polynomial vanishing to order k at (a,b) evaluates to a multiple of the kth power of its local gcd. -/
theorem ideal_power_evaluation (k : ℕ) (F : MvPolynomial (Fin 2) ℤ) (a b x y : ℤ)
    (hF : F ∈ (Ideal.span ({X 0-C a, X 1-C b} : Set (MvPolynomial (Fin 2) ℤ)))^k) :
    (Int.gcd (x-a) (y-b))^k ∣ (eval ![x,y] F).natAbs := by
  let g := Int.gcd (x-a) (y-b)
  let I := Ideal.span ({X 0-C a, X 1-C b} : Set (MvPolynomial (Fin 2) ℤ))
  let J := Ideal.span ({(g:ℤ)} : Set ℤ)
  let E := eval ![x,y]
  have hmap : Ideal.map E I ≤ J := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    intro f hf
    rcases Set.mem_insert_iff.mp hf with hf|hf
    · subst f
      apply Ideal.mem_span_singleton.mpr
      simpa [E,g] using Int.gcd_dvd_left (x-a) (y-b)
    · have hf' := Set.mem_singleton_iff.mp hf
      subst f
      apply Ideal.mem_span_singleton.mpr
      simpa [E,g] using Int.gcd_dvd_right (x-a) (y-b)
  have hmem : E F ∈ (Ideal.map E I)^k := by
    rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem E hF
  have hpow : E F ∈ J^k := (pow_le_pow_left' hmap k) hmem
  rw [show J^k = Ideal.span ({(g:ℤ)^k} : Set ℤ) from Ideal.span_singleton_pow _ _] at hpow
  apply Int.natCast_dvd.mp
  simpa [g] using Ideal.mem_span_singleton.mp hpow

/-- The multiplicity certificate for an arbitrary finite set, with a constant independent of the polynomial. -/
theorem multiplicity_certificate (S : Finset (ℤ × ℤ)) (k : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ F : MvPolynomial (Fin 2) ℤ,
      (∀ s ∈ S, F ∈ (Ideal.span ({X 0-MvPolynomial.C s.1, X 1-MvPolynomial.C s.2} :
        Set (MvPolynomial (Fin 2) ℤ)))^k) →
      ∀ x y : ℤ, (∏ s ∈ S, Int.gcd (x-s.1) (y-s.2))^k ∣ C*(eval ![x,y] F).natAbs := by
  let d (s t : ℤ × ℤ) := Int.gcd (s.1-t.1) (s.2-t.2)
  obtain ⟨C,hC,h⟩ := bounded_lcm_loss S (fun s t => (d s t^k)^k) (by
    intro s t hst
    have hd : 0 < d s t := by
      by_contra! hn
      have hzero : Int.gcd (s.1-t.1) (s.2-t.2)=0 := by change d s t=0; omega
      have he := Int.gcd_eq_zero_iff.mp hzero
      exact hst (Prod.ext (sub_eq_zero.mp he.1) (sub_eq_zero.mp he.2))
    exact pow_pos (pow_pos hd _) _)
  refine ⟨C,hC,?_⟩
  intro F hF x y
  let f (s : ℤ × ℤ) := Int.gcd (x-s.1) (y-s.2)
  rw [← Finset.prod_pow]
  apply h (fun s => (f s)^k) _
  · exact fun s hs => ideal_power_evaluation k F s.1 s.2 x y (hF s hs)
  · intro s _ t _ _
    calc
      Nat.gcd (f s^k) (f t^k) ∣ (Nat.gcd (f s) (f t^k))^k := gcd_pow_left_dvd_pow_gcd
      _ ∣ ((Nat.gcd (f s) (f t))^k)^k := pow_dvd_pow_of_dvd gcd_pow_right_dvd_pow_gcd _
      _ ∣ (d s t^k)^k := pow_dvd_pow_of_dvd (pow_dvd_pow_of_dvd (common_shift s t) _) _

end OMA.MultipointGCD

namespace OMA.MultipointGCD

open MvPolynomial

/-- The six coefficients of a conic satisfy at most five homogeneous equations. -/
theorem conic_through_five (S : Finset (ℤ × ℤ)) (hcard : S.card ≤ 5) :
    ∃ F : MvPolynomial (Fin 2) ℤ, F ≠ 0 ∧ F.totalDegree ≤ 2 ∧
      ∀ s ∈ S, eval ![s.1,s.2] F = 0 := by
  classical
  let A : (Fin 6 → ℤ) →ₗ[ℤ] (S → ℤ) :=
    { toFun := fun q s => q 0 + q 1*s.val.1 + q 2*s.val.2 +
        q 3*(s.val.1*s.val.1) + q 4*(s.val.1*s.val.2) + q 5*(s.val.2*s.val.2)
      map_add' := by intros; ext s; simp; ring
      map_smul' := by intros; ext s; simp; ring }
  have hn : ¬ Function.Injective A := by
    intro h
    have hle := A.finrank_le_finrank_of_injective h
    simp only [Module.finrank_pi, Fintype.card_fin, Fintype.card_coe] at hle
    omega
  obtain ⟨q,r,he,hr⟩ := Function.not_injective_iff.mp hn
  let v := q-r
  have hv : v ≠ 0 := sub_ne_zero.mpr hr
  have hz : A v = 0 := by simp [v,he]
  let F : MvPolynomial (Fin 2) ℤ := C (v 0) + C (v 1)*X 0 + C (v 2)*X 1 +
    C (v 3)*(X 0*X 0) + C (v 4)*(X 0*X 1) + C (v 5)*(X 1*X 1)
  have ev (a b : ℤ) : eval ![a,b] F =
      v 0+v 1*a+v 2*b+v 3*(a*a)+v 4*(a*b)+v 5*(b*b) := by simp [F]
  have hF : F ≠ 0 := by
    intro h
    have hvz (a b : ℤ) := (ev a b).symm.trans (show eval ![a,b] F = 0 by rw [h,map_zero])
    have h0 := hvz 0 0
    have hx := hvz 1 0
    have hnx := hvz (-1) 0
    have hy := hvz 0 1
    have hny := hvz 0 (-1)
    have hxy := hvz 1 1
    norm_num at h0 hx hnx hy hny hxy
    apply hv
    ext i
    fin_cases i
    · change v 0 = 0; linarith only [h0, hx, hnx, hy, hny, hxy]
    · change v 1 = 0; linarith only [h0, hx, hnx, hy, hny, hxy]
    · change v 2 = 0; linarith only [h0, hx, hnx, hy, hny, hxy]
    · change v 3 = 0; linarith only [h0, hx, hnx, hy, hny, hxy]
    · change v 4 = 0; linarith only [h0, hx, hnx, hy, hny, hxy]
    · change v 5 = 0; linarith only [h0, hx, hnx, hy, hny, hxy]
  have hl (a : ℤ) (i : Fin 2) : ((C a)*X i).totalDegree ≤ 2 := by
    have hd := totalDegree_mul (C a) (X i)
    simp only [totalDegree_C,totalDegree_X,zero_add] at hd
    omega
  have hq (a : ℤ) (i j : Fin 2) : ((C a)*(X i*X j)).totalDegree ≤ 2 := by
    have h1 := totalDegree_mul (C a) (X i*X j)
    have h2 := totalDegree_mul (X i : MvPolynomial (Fin 2) ℤ) (X j)
    simp only [totalDegree_C,totalDegree_X,zero_add] at h1 h2
    omega
  refine ⟨F,hF,?_,?_⟩
  · dsimp only [F]
    have add_bound (f g : MvPolynomial (Fin 2) ℤ)
        (hf : f.totalDegree ≤ 2) (hg : g.totalDegree ≤ 2) : (f+g).totalDegree ≤ 2 :=
      (totalDegree_add f g).trans (max_le hf hg)
    apply add_bound _ _ _ (hq (v 5) 1 1)
    apply add_bound _ _ _ (hq (v 4) 0 1)
    apply add_bound _ _ _ (hq (v 3) 0 0)
    apply add_bound _ _ _ (hl (v 2) 1)
    exact add_bound _ _ (by rw [totalDegree_C]; decide) (hl (v 1) 0)
  · intro s hs
    rw [ev]
    exact congrFun hz ⟨s,hs⟩

theorem five_point_case (S : Finset (ℤ × ℤ)) (hcard : S.card ≤ 5) (ε : ℝ) (hε : 0 < ε) :
    ∃ h : MvPolynomial (Fin 2) ℤ, h ≠ 0 ∧ ∃ c : ℝ, ∀ x y : ℤ, eval ![x,y] h ≠ 0 →
      ((∏ s ∈ S, Int.gcd (x-s.1) (y-s.2) : ℕ) : ℝ) ≤
        c * ((max |x| |y| : ℤ) : ℝ) ^ (2+ε) := by
  obtain ⟨F,hF,hd,hS⟩ := conic_through_five S hcard
  exact conic_case S F hF hd hS ε hε

end OMA.MultipointGCD

namespace OMA.MultipointGCD

theorem unimodular_gcd (U V u v m n : ℤ) (h : m*u+n*v=1) :
    Int.gcd U V = Int.gcd (m*U+n*V) (u*V-v*U) := by
  apply Nat.dvd_antisymm
  · apply Int.dvd_gcd
    · exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left ..) _) (dvd_mul_of_dvd_right (Int.gcd_dvd_right ..) _)
    · exact dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_right ..) _) (dvd_mul_of_dvd_right (Int.gcd_dvd_left ..) _)
  · let g := Int.gcd (m*U+n*V) (u*V-v*U)
    have h1 : (g : ℤ) ∣ m*U+n*V := Int.gcd_dvd_left .. 
    have h2 : (g : ℤ) ∣ u*V-v*U := Int.gcd_dvd_right ..
    apply Int.dvd_gcd
    · have hU : u*(m*U+n*V)-n*(u*V-v*U) = U := by linear_combination U*h
      calc
        (g : ℤ) ∣ u*(m*U+n*V)-n*(u*V-v*U) := dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
        _ = U := hU
    · have hV : v*(m*U+n*V)+m*(u*V-v*U) = V := by linear_combination V*h
      calc
        (g : ℤ) ∣ v*(m*U+n*V)+m*(u*V-v*U) := dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
        _ = V := hV

theorem ray_congruence (A B u v m n t : ℤ) (h : m*u+n*v=1) :
    Int.gcd (A+t*u) (B+t*v) = Int.gcd (t+m*A+n*B) (u*B-v*A) := by
  rw [unimodular_gcd (A+t*u) (B+t*v) u v m n h]
  congr 1
  · linear_combination t*h
  · ring

theorem ray_product (S : Finset (ℤ × ℤ)) (s : ℤ × ℤ) (hs : s ∈ S) :
    ∃ C : ℕ, 0 < C ∧ ∀ (u v : ℤ) (t : ℕ), Int.gcd u v = 1 →
      (∀ r ∈ S.erase s, u*(s.2-r.2)-v*(s.1-r.1) ≠ 0) →
      (∏ r ∈ S, Int.gcd (s.1+(t:ℤ)*u-r.1) (s.2+(t:ℤ)*v-r.2)) ≤
        t*C*(max u.natAbs v.natAbs)^(S.card-1) := by
  classical
  let W (r : ℤ × ℤ) := (s.1-r.1).natAbs+(s.2-r.2).natAbs+1
  refine ⟨∏ r ∈ S.erase s, W r, Finset.prod_pos (fun r _ => Nat.succ_pos _), ?_⟩
  intro u v t huv hn
  let H := max u.natAbs v.natAbs
  have hbez := Int.gcd_eq_gcd_ab u v
  rw [huv] at hbez
  have hb : Int.gcdA u v*u+Int.gcdB u v*v=1 := by push_cast at hbez; linarith [mul_comm u (Int.gcdA u v),mul_comm v (Int.gcdB u v)]
  let f (r : ℤ × ℤ) := Int.gcd (s.1+(t:ℤ)*u-r.1) (s.2+(t:ℤ)*v-r.2)
  have hsG : f s = t := by
    simp [f,Int.gcd_mul_left,huv]
  have hl (r : ℤ × ℤ) (hr : r ∈ S.erase s) : f r ≤ W r*H := by
    let A := s.1-r.1
    let B := s.2-r.2
    have hlocal : f r = Int.gcd ((t:ℤ)+Int.gcdA u v*A+Int.gcdB u v*B) (u*B-v*A) := by
      calc
        _ = Int.gcd (A+(t:ℤ)*u) (B+(t:ℤ)*v) := by dsimp [f,A,B]; congr 1 <;> ring
        _ = _ := ray_congruence A B u v _ _ _ hb
    have hd := Int.natCast_dvd.mp (Int.gcd_dvd_right ((t:ℤ)+Int.gcdA u v*A+Int.gcdB u v*B) (u*B-v*A))
    calc
      f r ≤ (u*B-v*A).natAbs := hlocal ▸ Nat.le_of_dvd (Int.natAbs_pos.mpr (hn r hr)) hd
      _ ≤ (u*B).natAbs+(v*A).natAbs := Int.natAbs_sub_le .. 
      _ = B.natAbs*u.natAbs + A.natAbs*v.natAbs := by simp [Int.natAbs_mul, Nat.mul_comm]
      _ ≤ B.natAbs*H + A.natAbs*H := Nat.add_le_add
        (Nat.mul_le_mul_left _ (le_max_left ..)) (Nat.mul_le_mul_left _ (le_max_right ..))
      _ ≤ W r*H := by dsimp [W,A,B]; rw [Nat.add_mul,Nat.add_mul]; omega
  change (∏ r ∈ S, f r) ≤ _
  rw [← Finset.mul_prod_erase S f hs, hsG]
  calc
    t*(∏ r ∈ S.erase s, f r) ≤ t*(∏ r ∈ S.erase s, W r*H) :=
      Nat.mul_le_mul_left _ (Finset.prod_le_prod' hl)
    _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_erase_of_mem hs]; ring

end OMA.MultipointGCD

namespace OMA.MultipointGCD

/-- On a ray with coordinates of height D, scales t ≥ D^(|S|-3) already give the quadratic estimate. -/
theorem long_ray_bound (S : Finset (ℤ × ℤ)) (s : ℤ × ℤ) (hs : s ∈ S)
    (hcard : 3 ≤ S.card) :
    ∃ K : ℕ, 0 < K ∧ ∀ (u v : ℤ) (t : ℕ), Int.gcd u v = 1 →
      (∀ r ∈ S.erase s, u*(s.2-r.2)-v*(s.1-r.1) ≠ 0) →
      (max u.natAbs v.natAbs)^(S.card-3) ≤ t →
      1 ≤ max (s.1+(t:ℤ)*u).natAbs (s.2+(t:ℤ)*v).natAbs →
      (∏ r ∈ S, Int.gcd (s.1+(t:ℤ)*u-r.1) (s.2+(t:ℤ)*v-r.2)) ≤
        K*(max (s.1+(t:ℤ)*u).natAbs (s.2+(t:ℤ)*v).natAbs)^2 := by
  obtain ⟨C,hC,h⟩ := ray_product S s hs
  let A := 1+max s.1.natAbs s.2.natAbs
  refine ⟨C*A^2,Nat.mul_pos hC (pow_pos (by dsimp [A]; omega) _),?_⟩
  intro u v t huv hlines ht hH
  let D := max u.natAbs v.natAbs
  let H := max (s.1+(t:ℤ)*u).natAbs (s.2+(t:ℤ)*v).natAbs
  have coord (a z : ℤ) (hz : (a+(t:ℤ)*z).natAbs ≤ H)
      (ha : a.natAbs ≤ max s.1.natAbs s.2.natAbs) : t*z.natAbs ≤ A*H := by
    have hi := Int.natAbs_sub_le (a+(t:ℤ)*z) a
    rw [add_sub_cancel_left,Int.natAbs_mul,Int.natAbs_natCast] at hi
    calc
      t*z.natAbs ≤ H+max s.1.natAbs s.2.natAbs := hi.trans (Nat.add_le_add hz ha)
      _ ≤ H+(max s.1.natAbs s.2.natAbs)*H := Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left (max s.1.natAbs s.2.natAbs) hH) _
      _ = A*H := by dsimp [A]; ring
  have hsize : t*D ≤ A*H := by
    rcases le_total u.natAbs v.natAbs with hle|hle
    · change t*max _ _ ≤ _
      rw [max_eq_right hle]
      exact coord _ _ (le_max_right ..) (le_max_right ..)
    · change t*max _ _ ≤ _
      rw [max_eq_left hle]
      exact coord _ _ (le_max_left ..) (le_max_left ..)
  have hn : S.card-1 = (S.card-3)+2 := by omega
  calc
    _ ≤ t*C*D^(S.card-1) := h u v t huv hlines
    _ = t*C*(D^(S.card-3)*D^2) := by rw [hn,pow_add]
    _ ≤ t*C*(t*D^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ht)
    _ = C*(t*D)^2 := by ring
    _ ≤ C*(A*H)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsize _)
    _ = C*A^2*H^2 := by ring

end OMA.MultipointGCD

namespace OMA.MultipointGCD

open MvPolynomial

theorem avoid_joining_lines (S : Finset (ℤ × ℤ)) :
    ∃ h : MvPolynomial (Fin 2) ℤ, h ≠ 0 ∧ ∀ x y : ℤ, eval ![x,y] h ≠ 0 →
      x ≠ 0 ∧ (∀ s ∈ S, x ≠ s.1) ∧ ∀ s ∈ S, ∀ r ∈ S.erase s,
        (x-s.1)*(s.2-r.2)-(y-s.2)*(s.1-r.1) ≠ 0 := by
  classical
  let L (s r : ℤ × ℤ) : MvPolynomial (Fin 2) ℤ :=
    if s=r then X 0-C s.1 else (X 0-C s.1)*C (s.2-r.2) - (X 1-C s.2)*C (s.1-r.1)
  have hL (s r : ℤ × ℤ) : L s r ≠ 0 := by
    intro he
    by_cases hsr : s=r
    · have hv := congrArg (eval ![s.1+1,s.2]) he
      simp [L,hsr] at hv
    · have h1 := congrArg (eval ![s.1+1,s.2]) he
      have h2 := congrArg (eval ![s.1,s.2+1]) he
      simp [L,hsr] at h1 h2
      exact hsr (Prod.ext (by omega) (by omega))
  refine ⟨X 0*(∏ s ∈ S, ∏ r ∈ S, L s r), mul_ne_zero (X_ne_zero _)
    (Finset.prod_ne_zero_iff.mpr fun s _ => Finset.prod_ne_zero_iff.mpr fun r _ => hL s r), ?_⟩
  intro x y he
  simp only [map_mul,eval_X,Matrix.cons_val_zero,map_prod,mul_ne_zero_iff,Finset.prod_ne_zero_iff] at he
  refine ⟨he.1,?_,?_⟩
  · intro s hs
    have hu := he.2 s hs s hs
    simpa [L,sub_ne_zero] using hu
  · intro s hs r hr
    have hsr := (Finset.mem_erase.mp hr).1.symm
    have hu := he.2 s hs r (Finset.mem_of_mem_erase hr)
    simpa [L,hsr] using hu

end OMA.MultipointGCD

namespace OMA.MultipointGCD

theorem rectangle_product (x y : ℤ) :
    (∏ s ∈ ({(0,0),(0,1),(1,0),(1,1)} : Finset (ℤ × ℤ)), Int.gcd (x-s.1) (y-s.2)) =
      Int.gcd (x*(x-1)) (y*(y-1)) := by
  have cop (z : ℤ) : Nat.Coprime z.natAbs (z-1).natAbs := by
    change Int.gcd z (z-1) = 1
    have hd := dvd_sub (Int.gcd_dvd_left z (z-1)) (Int.gcd_dvd_right z (z-1))
    have h1 : (Int.gcd z (z-1) : ℤ) ∣ 1 := by simpa using hd
    exact Nat.dvd_one.mp (Int.natCast_dvd.mp h1)
  norm_num [Finset.prod_insert, Int.gcd_eq_natAbs, Int.natAbs_mul]
  rw [(cop y).gcd_mul, Nat.gcd_comm (x.natAbs*(x-1).natAbs) y.natAbs,
    Nat.gcd_comm (x.natAbs*(x-1).natAbs) (y-1).natAbs,
    (cop x).gcd_mul, (cop x).gcd_mul]
  simp only [Nat.gcd_comm y.natAbs, Nat.gcd_comm (y-1).natAbs]
  ac_rfl

private theorem from_ratio (X Y A B : ℕ) (hX : 0 < X)
    (hA : 0 < A) (hB : 0 < B) (h : A*Y=B*X) :
    X ≤ A*Nat.gcd X Y ∧ Y ≤ B*Nat.gcd X Y := by
  have hg := Nat.gcd_pos_of_pos_left Y hX
  have h1 : X ∣ Y*A := ⟨B,by nlinarith only [h]⟩
  have h2 : Y ∣ X*B := ⟨A,by nlinarith only [h]⟩
  have hx : X ∣ Nat.gcd X Y*A := dvd_gcd_mul_of_dvd_mul h1
  have hy : Y ∣ Nat.gcd Y X*B := dvd_gcd_mul_of_dvd_mul h2
  rw [Nat.gcd_comm Y X] at hy
  exact ⟨by simpa [Nat.mul_comm] using Nat.le_of_dvd (Nat.mul_pos hg hA) hx,
    by simpa [Nat.mul_comm] using Nat.le_of_dvd (Nat.mul_pos hg hB) hy⟩

theorem quadratic_from_ratio (x y A B : ℤ) (hx : 2 ≤ x) (hy : 2 ≤ y)
    (hA : 0 < A) (hB : 0 < B) (he : A*(y*(y-1))=B*(x*(x-1))) :
    (max x.natAbs y.natAbs)^2 ≤ (2*max A.natAbs B.natAbs)*Int.gcd (x*(x-1)) (y*(y-1)) := by
  let X := (x*(x-1)).natAbs
  let Y := (y*(y-1)).natAbs
  have pos (z : ℤ) (hz : 2 ≤ z) : 0 < (z*(z-1)).natAbs := Int.natAbs_pos.mpr
    (mul_ne_zero (by omega) (by omega))
  have half (z : ℤ) (hz : 2 ≤ z) : z.natAbs^2 ≤ 2*(z*(z-1)).natAbs := by
    have h : (z.natAbs:ℤ)^2 ≤ 2*((z*(z-1)).natAbs:ℤ) := by
      simp only [Int.natCast_natAbs,abs_of_nonneg (show 0 ≤ z by omega),
        abs_of_nonneg (mul_nonneg (show 0 ≤ z by omega) (show 0 ≤ z-1 by omega))]
      nlinarith [mul_nonneg (show 0 ≤ z by omega) (show 0 ≤ z-2 by omega)]
    exact_mod_cast h
  have hh : A.natAbs*Y=B.natAbs*X := by simpa only [X,Y,Int.natAbs_mul] using congrArg Int.natAbs he
  obtain ⟨h1,h2⟩ := from_ratio X Y A.natAbs B.natAbs (pos x hx)
    (Int.natAbs_pos.mpr hA.ne') (Int.natAbs_pos.mpr hB.ne') hh
  change _ ≤ 2*max _ _*Nat.gcd X Y
  rcases le_total x.natAbs y.natAbs with h|h
  · rw [max_eq_right h, Nat.mul_assoc]
    exact (half y hy).trans (Nat.mul_le_mul_left _ (h2.trans (Nat.mul_le_mul_right _ (le_max_right ..))))
  · rw [max_eq_left h, Nat.mul_assoc]
    exact (half x hx).trans (Nat.mul_le_mul_left _ (h1.trans (Nat.mul_le_mul_right _ (le_max_left ..))))

end OMA.MultipointGCD

namespace OMA.MultipointGCD

open MvPolynomial

theorem rectangle_seed (F : MvPolynomial (Fin 2) ℤ) (hF : F ≠ 0) :
    ∃ m n : ℕ, eval ![5*(m:ℤ)+2,5*(n:ℤ)+3] F ≠ 0 := by
  by_contra! h
  let s (i : Fin 2) : Set ℤ := Set.range (fun k : ℕ => 5*(k:ℤ)+2+(i.val:ℤ))
  have hi (i : Fin 2) : (s i).Infinite := Set.infinite_range_of_injective (by
    intro a b hab; dsimp at hab; omega)
  apply hF
  apply MvPolynomial.funext_set s hi
  intro f hf
  obtain ⟨m,hm⟩ := hf 0 (Set.mem_univ _)
  obtain ⟨n,hn⟩ := hf 1 (Set.mem_univ _)
  have he : f = ![5*(m:ℤ)+2,5*(n:ℤ)+3] := by
    funext i
    fin_cases i
    · simpa using hm.symm
    · change f 1 = 5*(n:ℤ)+3
      change 5*(n:ℤ)+2+1 = f 1 at hn
      omega
  rw [he,map_zero]; exact h m n

/-- Positive Pell solutions with an arbitrarily large second coordinate divisible by M. -/
theorem pell_multiple_five (D : ℤ) (hD : 0 < D) (hd : D%5=2) (M N : ℕ)
    (hM : 0 < M) (hM5 : M%5=1) :
    ∃ p q : ℤ, 0 < p ∧ (N:ℤ) < q ∧ (M:ℤ) ∣ q ∧ p^2-D*q^2=1 := by
  let L : ℤ := (M:ℤ)*(5*(N:ℤ)+6)
  have hL : (N:ℤ) < L := by
    have hm : (1:ℤ) ≤ M := by exact_mod_cast hM
    dsimp [L]; nlinarith [Nat.cast_nonneg (α:=ℤ) N]
  have hL5 : L%5=1 := by
    have hm : (M:ℤ)%5=1 := by exact_mod_cast hM5
    dsimp [L]; rw [Int.mul_emod,hm]; omega
  have hns : ¬ IsSquare (D*L^2) := by
    rintro ⟨z,hz⟩
    have hcast : (D*L^2)%5=2 := by
      rw [pow_two,Int.mul_emod D,Int.mul_emod L,hL5,hd]; decide
    rw [hz,Int.mul_emod] at hcast
    have h0 := Int.emod_nonneg z (by decide : (5:ℤ) ≠ 0)
    have h5 := Int.emod_lt_of_pos z (by decide : (0:ℤ)<5)
    interval_cases z%5 <;> norm_num at hcast
  obtain ⟨a,ha,hb⟩ := Pell.Solution₁.exists_pos_of_not_isSquare
    (show 0 < D*L^2 by have : 0 < L := (Nat.cast_nonneg N).trans_lt hL; positivity) hns
  refine ⟨a.x,L*a.y,by omega,?_,?_,?_⟩
  · have hy : 1 ≤ a.y := by omega
    have h := mul_le_mul_of_nonneg_left hy ((Nat.cast_nonneg N).trans hL.le)
    exact hL.trans_le (by simpa only [mul_one] using h)
  · refine ⟨(5*(N:ℤ)+6)*a.y,?_⟩; dsimp [L]; ring
  · have he := a.prop
    linear_combination he

end OMA.MultipointGCD

namespace OMA.MultipointGCD

/-- A congruence-preserving Pell move on the hyperbola with the ratio fixed by (a,b). -/
theorem conic_pell_move (a b A B : ℤ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hA : A=a*(a-1)) (hB : B=b*(b-1)) (hd : (A*B)%5=2)
    (M N : ℕ) (hM : 0 < M) (hM5 : M%5=1) :
    ∃ x y : ℤ, 2 ≤ x ∧ 2 ≤ y ∧ (N:ℤ) < x ∧ (M:ℤ) ∣ x-a ∧ (M:ℤ) ∣ y-b ∧
      A*(y*(y-1))=B*(x*(x-1)) := by
  have hA0 : 0 < A := hA ▸ mul_pos (by omega) (by omega)
  have hB0 : 0 < B := hB ▸ mul_pos (by omega) (by omega)
  let D := A*B
  obtain ⟨p,q,hp,hq,hqM,hnorm⟩ := pell_multiple_five D (mul_pos hA0 hB0) hd M N hM hM5
  have hq0 : 0 < q := (Nat.cast_nonneg N).trans_lt hq
  have hD : 1 ≤ D := by have := mul_pos hA0 hB0; change 1 ≤ A*B; omega
  let U := 2*a-1
  let V := 2*b-1
  have hU : 1 ≤ U := by dsimp [U]; omega
  have hV : 1 ≤ V := by dsimp [V]; omega
  let x := a+D*q^2*U+A*p*q*V
  let y := b+B*p*q*U+D*q^2*V
  have hx0 : q ≤ D*q^2*U := calc
    q ≤ q^2 := by nlinarith [mul_nonneg hq0.le (show 0≤q-1 by omega)]
    _ = 1*q^2*1 := by ring
    _ ≤ D*q^2*U := by gcongr
  have hx1 : 0 ≤ A*p*q*V := by positivity
  have hy1 : 0 ≤ B*p*q*U := by positivity
  have hy2 : 0 ≤ D*q^2*V := by positivity
  refine ⟨x,y,by dsimp [x]; omega,by dsimp [y]; omega,by dsimp [x]; omega,?_,?_,?_⟩
  · obtain ⟨k,hk⟩ := hqM
    refine ⟨D*(M:ℤ)*k^2*U+A*p*k*V,?_⟩; dsimp [x]; rw [hk]; ring
  · obtain ⟨k,hk⟩ := hqM
    refine ⟨B*p*k*U+D*(M:ℤ)*k^2*V,?_⟩; dsimp [y]; rw [hk]; ring
  · let P := 1+2*D*q^2
    let Q := 2*p*q
    have hnorm2 : P^2-A*B*Q^2 = 1 := by
      dsimp [P,Q,D] at *; linear_combination -(4*A*B*q^2)*hnorm
    have hX : 2*x-1 = P*U+A*Q*V := by dsimp [x,P,Q,U,V]; ring
    have hY : 2*y-1 = B*Q*U+P*V := by dsimp [y,P,Q,U,V]; ring
    have hi : B*(2*x-1)^2-A*(2*y-1)^2 = B*U^2-A*V^2 := by
      rw [hX,hY]
      calc
        _ = (P^2-A*B*Q^2)*(B*U^2-A*V^2) := by ring
        _ = _ := by rw [hnorm2,one_mul]
    have hzero : B*U^2-A*V^2 = B-A := by dsimp [U,V]; rw [hA,hB]; ring
    nlinarith only [hi,hzero]

end OMA.MultipointGCD

namespace OMA.MultipointGCD

open MvPolynomial

/-- Quadratic growth occurs arbitrarily far out off every prescribed algebraic exceptional set. -/
theorem rectangle_sharp (F : MvPolynomial (Fin 2) ℤ) (hF : F ≠ 0) :
    ∃ K : ℕ, 0 < K ∧ ∀ N : ℕ, ∃ x y : ℤ, (N:ℤ) < x ∧ 2 ≤ x ∧ 2 ≤ y ∧
      eval ![x,y] F ≠ 0 ∧ (max x.natAbs y.natAbs)^2 ≤ K *
        (∏ s ∈ ({(0,0),(0,1),(1,0),(1,1)} : Finset (ℤ × ℤ)), Int.gcd (x-s.1) (y-s.2)) := by
  obtain ⟨m,n,hseed⟩ := rectangle_seed F hF
  let a : ℤ := 5*(m:ℤ)+2
  let b : ℤ := 5*(n:ℤ)+3
  let A := a*(a-1)
  let B := b*(b-1)
  have ha : 2 ≤ a := by dsimp [a]; omega
  have hb : 2 ≤ b := by dsimp [b]; omega
  have hA : 0 < A := mul_pos (by omega) (by omega)
  have hB : 0 < B := mul_pos (by omega) (by omega)
  have ha5 : a%5=2 := by dsimp [a]; omega
  have hb5 : b%5=3 := by dsimp [b]; omega
  have hD : (A*B)%5=2 := by
    dsimp [A,B]
    rw [Int.mul_emod,Int.mul_emod a,Int.mul_emod b,Int.sub_emod a,Int.sub_emod b,ha5,hb5]
    decide
  let z := eval ![a,b] F
  have hz : z ≠ 0 := hseed
  let M := 5*z.natAbs+1
  have hM : 0 < M := by dsimp [M]; omega
  have hM5 : M%5=1 := by dsimp [M]; omega
  refine ⟨2*max A.natAbs B.natAbs, Nat.mul_pos (by decide)
    ((Int.natAbs_pos.mpr hA.ne').trans_le (le_max_left ..)), ?_⟩
  intro N
  obtain ⟨x,y,hx,hy,hN,hxM,hyM,he⟩ := conic_pell_move a b A B ha hb rfl rfl hD M N hM hM5
  refine ⟨x,y,hN,hx,hy,?_,?_⟩
  · intro hzero
    have hd1 : (M:ℤ) ∣ a-x := by simpa only [neg_sub] using dvd_neg.mpr hxM
    have hd2 : (M:ℤ) ∣ b-y := by simpa only [neg_sub] using dvd_neg.mpr hyM
    have hdiv : M ∣ z.natAbs := (Int.dvd_gcd hd1 hd2).trans (vanishing_divisibility F a b x y hzero)
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hdiv
    dsimp [M] at hle; omega
  · rw [rectangle_product]
    exact quadratic_from_ratio x y A B hx hy hA hB he

end OMA.MultipointGCD

namespace OMA.MultipointGCD

theorem cast_height (x y : ℤ) :
    ((max x.natAbs y.natAbs : ℕ) : ℤ) = max |x| |y| := by
  simp only [Nat.cast_max, Int.natCast_natAbs]

theorem bezout_ray_product (S : Finset (ℤ × ℤ)) (s : ℤ × ℤ) (hs : s ∈ S)
    (t : ℕ) (u v : ℤ) (huv : Int.gcd u v=1) :
    (∏ r ∈ S, Int.gcd (s.1+(t:ℤ)*u-r.1) (s.2+(t:ℤ)*v-r.2)) =
      t*∏ r ∈ S.erase s, Int.gcd
        ((t:ℤ)+Int.gcdA u v*(s.1-r.1)+Int.gcdB u v*(s.2-r.2))
        (u*(s.2-r.2)-v*(s.1-r.1)) := by
  classical
  let f (r : ℤ × ℤ) := Int.gcd (s.1+(t:ℤ)*u-r.1) (s.2+(t:ℤ)*v-r.2)
  have h0 : f s = t := by simp [f, Int.gcd_mul_left,huv]
  have hbez := Int.gcd_eq_gcd_ab u v
  rw [huv] at hbez
  have hb : Int.gcdA u v*u+Int.gcdB u v*v=1 := by
    push_cast at hbez
    linarith [mul_comm u (Int.gcdA u v),mul_comm v (Int.gcdB u v)]
  change (∏ r ∈ S, f r) = _
  rw [← Finset.mul_prod_erase _ f hs,h0]
  congr 1
  apply Finset.prod_congr rfl
  intro r _
  calc
    f r = Int.gcd ((s.1-r.1)+(t:ℤ)*u) ((s.2-r.2)+(t:ℤ)*v) := by
      dsimp [f]; congr 1 <;> ring
    _ = _ := ray_congruence _ _ _ _ _ _ _ hb

end OMA.MultipointGCD

namespace OMA.R_mo_177743_R1

open MvPolynomial OMA.MultipointGCD

/-- The simultaneous approximation problem when every center has small local gcd. -/
def H1 : Prop :=
  ∀ (S : Finset (ℤ × ℤ)) (ε : ℝ), 0 < ε →
    (¬ ∃ F : MvPolynomial (Fin 2) ℤ, F ≠ 0 ∧ F.totalDegree ≤ 2 ∧
      ∀ s ∈ S, eval ![s.1,s.2] F = 0) →
    ∃ h : MvPolynomial (Fin 2) ℤ, h ≠ 0 ∧ ∃ c : ℝ, ∀ x y : ℤ, eval ![x,y] h ≠ 0 →
      (∀ s ∈ S, (Int.gcd (x-s.1) (y-s.2))^2 < max (x-s.1).natAbs (y-s.2).natAbs) →
      ((∏ s ∈ S, Int.gcd (x-s.1) (y-s.2) : ℕ) : ℝ) ≤
        c*((max |x| |y| : ℤ) : ℝ)^(2+ε)

/-- One-dimensional shifted gcds against fixed determinants on intermediate primitive rays. -/
def H2 : Prop :=
  ∀ (S : Finset (ℤ × ℤ)) (ε : ℝ), 0 < ε →
    (¬ ∃ F : MvPolynomial (Fin 2) ℤ, F ≠ 0 ∧ F.totalDegree ≤ 2 ∧
      ∀ s ∈ S, eval ![s.1,s.2] F = 0) →
    ∀ s ∈ S, ∃ h : MvPolynomial (Fin 2) ℤ, h ≠ 0 ∧ ∃ c : ℝ,
      ∀ (u v : ℤ) (t : ℕ), Int.gcd u v = 1 →
        max u.natAbs v.natAbs ≤ t → t < (max u.natAbs v.natAbs)^(S.card-3) →
        (∀ r ∈ S.erase s, u*(s.2-r.2)-v*(s.1-r.1) ≠ 0) →
        eval ![s.1+(t:ℤ)*u,s.2+(t:ℤ)*v] h ≠ 0 →
        ((t * ∏ r ∈ S.erase s, Int.gcd
           ((t:ℤ)+Int.gcdA u v*(s.1-r.1)+Int.gcdB u v*(s.2-r.2))
           (u*(s.2-r.2)-v*(s.1-r.1)) : ℕ) : ℝ) ≤
        c * ((max |s.1+(t:ℤ)*u| |s.2+(t:ℤ)*v| : ℤ) : ℝ)^(2+ε)

theorem main : H1 → H2 → type_of% @OMA.S_mo_177743.main := by
  classical
  intro hb hr S ε hε
  by_cases hc : ∃ F : MvPolynomial (Fin 2) ℤ, F ≠ 0 ∧ F.totalDegree ≤ 2 ∧
      ∀ s ∈ S, eval ![s.1,s.2] F = 0
  · obtain ⟨F,hF,hd,hS⟩ := hc
    exact conic_case S F hF hd hS ε hε
  have hcard : 6 ≤ S.card := by
    by_contra! hn
    exact hc (conic_through_five S (by omega))
  obtain ⟨B,hB,b,hbal⟩ := hb S ε hε hc
  obtain ⟨L,hL,hlines⟩ := avoid_joining_lines S
  choose Q hQ c hshort using fun s : S => hr S ε hε hc s.val s.property
  choose K hK hlong using fun s : S => long_ray_bound S s.val s.property (by omega)
  let W (s : S) : ℝ := max (c s) (K s : ℝ)
  have hw (s : S) : 0 ≤ W s := (Nat.cast_nonneg _).trans (le_max_right ..)
  let C := max b 0 + ∑ s : S, W s
  have hbC : b ≤ C := (le_max_left b 0).trans (le_add_of_nonneg_right
    (Finset.sum_nonneg fun s _ => hw s))
  have hwC (s : S) : W s ≤ C := (Finset.single_le_sum (fun i _ => hw i)
    (Finset.mem_univ s)).trans (le_add_of_nonneg_left (le_max_right ..))
  refine ⟨B*L*(∏ s : S, Q s), mul_ne_zero (mul_ne_zero hB hL)
    (Finset.prod_ne_zero_iff.mpr fun s _ => hQ s), C, ?_⟩
  intro x y hp
  simp only [map_mul,map_prod,mul_ne_zero_iff,Finset.prod_ne_zero_iff] at hp
  obtain ⟨hx0,hxc,hl⟩ := hlines x y hp.1.2
  have hHz : 1 ≤ max |x| |y| := (show 1 ≤ |x| by have := abs_pos.mpr hx0; omega).trans (le_max_left ..)
  have hH : (1:ℝ) ≤ (max |x| |y| : ℤ) := by exact_mod_cast hHz
  have hpow : 0 ≤ ((max |x| |y| : ℤ) : ℝ)^(2+ε) := Real.rpow_nonneg (by linarith) _
  by_cases hsmall : ∀ s ∈ S, (Int.gcd (x-s.1) (y-s.2))^2 < max (x-s.1).natAbs (y-s.2).natAbs
  · exact (hbal x y hp.1.1 hsmall).trans (mul_le_mul_of_nonneg_right hbC hpow)
  push Not at hsmall
  obtain ⟨s,hs,hbig⟩ := hsmall
  let i : S := ⟨s,hs⟩
  let t := Int.gcd (x-s.1) (y-s.2)
  have ht : 0 < t := by
    by_contra! hn
    have hz : Int.gcd (x-s.1) (y-s.2) = 0 := by change t=0; omega
    exact hxc s hs (sub_eq_zero.mp (Int.gcd_eq_zero_iff.mp hz).1)
  obtain ⟨u,v,huv,hx,hy⟩ := Int.exists_gcd_one ht
  change x-s.1 = u*(t:ℤ) at hx
  change y-s.2 = v*(t:ℤ) at hy
  have ex : s.1+(t:ℤ)*u = x := by linarith [mul_comm u (t:ℤ)]
  have ey : s.2+(t:ℤ)*v = y := by linarith [mul_comm v (t:ℤ)]
  let D := max u.natAbs v.natAbs
  have heq : max (x-s.1).natAbs (y-s.2).natAbs = t*D := by
    rw [hx,hy,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast]
    rcases le_total u.natAbs v.natAbs with h|h
    · simp [D,max_eq_right h,Nat.mul_comm]
    · simp [D,max_eq_left h,Nat.mul_comm]
  have hdt : D ≤ t := by
    rw [heq] at hbig
    apply Nat.le_of_mul_le_mul_left _ ht
    simpa [t,pow_two] using hbig
  have hdet (r : ℤ × ℤ) (hr : r ∈ S.erase s) : u*(s.2-r.2)-v*(s.1-r.1) ≠ 0 := by
    intro hz
    apply hl s hs r hr
    calc
      _ = (t:ℤ)*(u*(s.2-r.2)-v*(s.1-r.1)) := by rw [hx,hy]; ring
      _ = 0 := by rw [hz,mul_zero]
  by_cases hlarge : D^(S.card-3) ≤ t
  · have hHt : 1 ≤ max (s.1+(t:ℤ)*u).natAbs (s.2+(t:ℤ)*v).natAbs := by
      rw [ex,ey]
      have hz : (1:ℤ) ≤ ((max x.natAbs y.natAbs : ℕ):ℤ) := by rw [cast_height]; exact hHz
      exact_mod_cast hz
    have hq := hlong i u v t huv hdet hlarge hHt
    change (∏ r ∈ S, Int.gcd (s.1+(t:ℤ)*u-r.1) (s.2+(t:ℤ)*v-r.2)) ≤
      K i * (max (s.1+(t:ℤ)*u).natAbs (s.2+(t:ℤ)*v).natAbs)^2 at hq
    rw [ex,ey] at hq
    have hqi : ((∏ r ∈ S, Int.gcd (x-r.1) (y-r.2) : ℕ):ℤ) ≤ (K i:ℤ)*(max |x| |y|)^2 := by
      rw [← cast_height]; exact_mod_cast hq
    have hqr : ((∏ r ∈ S, Int.gcd (x-r.1) (y-r.2) : ℕ):ℝ) ≤ (K i:ℝ)*((max |x| |y|:ℤ):ℝ)^2 := by exact_mod_cast hqi
    apply hqr.trans
    have hm : ((max |x| |y| : ℤ) : ℝ)^2 ≤ ((max |x| |y| : ℤ) : ℝ)^(2+ε) := by
      rw [← Real.rpow_natCast _ 2]
      exact Real.rpow_le_rpow_of_exponent_le hH (by norm_num; linarith)
    exact mul_le_mul ((le_max_right ..).trans (hwC i)) hm (sq_nonneg _) ((hw i).trans (hwC i))
  · have hev : eval ![s.1+(t:ℤ)*u,s.2+(t:ℤ)*v] (Q i) ≠ 0 := by rw [ex,ey]; exact hp.2 i (Finset.mem_univ i)
    have hh := hshort i u v t huv hdt (Nat.lt_of_not_ge hlarge) hdet hev
    have he := bezout_ray_product S s hs t u v huv
    rw [← he] at hh
    change ((∏ r ∈ S, Int.gcd (s.1+(t:ℤ)*u-r.1) (s.2+(t:ℤ)*v-r.2) : ℕ):ℝ) ≤
      c i*((max |s.1+(t:ℤ)*u| |s.2+(t:ℤ)*v| : ℤ):ℝ)^(2+ε) at hh
    rw [ex,ey] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (hwC i)) hpow)

end OMA.R_mo_177743_R1
