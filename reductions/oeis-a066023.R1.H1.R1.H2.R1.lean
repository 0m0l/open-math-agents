import OMAReductions.R_oeis_a066023_R1_H1_R1
import Mathlib

namespace LittleMimir.A066023.DistinctWitnesses

private def phi (n : ℤ) : ℤ := n^6-n^5+n^4-n^3+n^2-n+1

private def witness (n u v : ℤ) (i : Fin 7) : ℤ :=
  match i.val with
  | 0 => v
  | 1 => v-u
  | 2 => v+(n-1)*u
  | 3 => (n^2-n+1)*u-v
  | 4 => (n^3-n^2+n-1)*u+v
  | 5 => n^2*v-(n-1)*u
  | _ => n*v-u

private def center (n : ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range k, (-n)^i

private theorem phi_coprime_n (n : ℤ) : IsCoprime (phi n) n :=
  ⟨1,-(n^5-n^4+n^3-n^2+n-1),by unfold phi; ring⟩

private theorem phi_coprime_center (n : ℤ) (k : ℕ) (h0 : 1 ≤ k) (h6 : k ≤ 6) :
    IsCoprime (phi n) (center n k) := by
  interval_cases k
  · refine ⟨0,1,?_⟩
    simp [center]
  · refine ⟨1,n^5+n^3+n,?_⟩
    simp [phi,center,Finset.sum_range_succ]
    ring
  · refine ⟨1,-n^4+n,?_⟩
    simp [phi,center,Finset.sum_range_succ]
    ring
  · refine ⟨n,n^4+1,?_⟩
    simp [phi,center,Finset.sum_range_succ]
    ring
  · refine ⟨n^3+n,-n^5-n^3+1,?_⟩
    simp [phi,center,Finset.sum_range_succ]
    ring
  · refine ⟨1,n,?_⟩
    simp [phi,center,Finset.sum_range_succ]
    ring

private theorem phi_coprime_difference (n : ℤ) {i j : Fin 7} (h : i.val < j.val) :
    IsCoprime (phi n) (center n j.val-center n i.val) := by
  have heq : center n j.val-center n i.val = (-n)^i.val*center n (j.val-i.val) := by
    have hn := Nat.add_sub_of_le h.le
    conv_lhs => enter [1,2]; rw [← hn]
    unfold center
    rw [Finset.sum_range_add, add_sub_cancel_left, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [pow_add]
  rw [heq]
  exact ((phi_coprime_n n).neg_right.pow_right).mul_right
    (phi_coprime_center n _ (by omega) (by omega))

private theorem witness_to_center {d n u v : ℤ} (hF : d ∣ phi n)
    (i : Fin 7) (hW : d ∣ witness n u v i) : d ∣ v-u*center n i.val := by
  have hC := (phi_coprime_n n).of_isCoprime_of_dvd_left hF
  fin_cases i
  · simpa [witness,center] using hW
  · simpa [witness,center,Finset.sum_range_succ] using hW
  · have he : v-u*center n 2 = witness n u v 2 := by
      norm_num [witness,center,Finset.sum_range_succ]
      ring
    change d ∣ witness n u v 2 at hW
    change d ∣ v-u*center n 2
    rwa [he]
  · have he : v-u*center n 3 = -(witness n u v 3) := by
      norm_num [witness,center,Finset.sum_range_succ]
      ring
    change d ∣ witness n u v 3 at hW
    change d ∣ v-u*center n 3
    rw [he]
    exact dvd_neg.mpr hW
  · have he : v-u*center n 4 = witness n u v 4 := by
      norm_num [witness,center,Finset.sum_range_succ]
      ring
    change d ∣ witness n u v 4 at hW
    change d ∣ v-u*center n 4
    rwa [he]
  · have he : n^2*(v-u*center n 5) = witness n u v 5-u*phi n := by
      norm_num [witness,center,Finset.sum_range_succ,phi]
      ring
    change d ∣ witness n u v 5 at hW
    change d ∣ v-u*center n 5
    apply (hC.pow_right : IsCoprime d (n^2)).dvd_of_dvd_mul_left
    rw [he]
    exact dvd_sub hW (dvd_mul_of_dvd_right hF u)
  · have he : n*(v-u*center n 6) = witness n u v 6+u*phi n := by
      norm_num [witness,center,Finset.sum_range_succ,phi]
      ring
    change d ∣ witness n u v 6 at hW
    change d ∣ v-u*center n 6
    apply hC.dvd_of_dvd_mul_left
    rw [he]
    exact dvd_add hW (dvd_mul_of_dvd_right hF u)

private theorem common_divisor_dvd_one {d n u v : ℤ}
    (hu : IsCoprime u (phi n)) {i j : Fin 7} (hij : i.val < j.val)
    (hF : d ∣ phi n) (hi : d ∣ witness n u v i) (hj : d ∣ witness n u v j) :
    d ∣ 1 := by
  have hdiff : d ∣ u*(center n j.val-center n i.val) := by
    have h := dvd_sub (witness_to_center hF i hi) (witness_to_center hF j hj)
    rwa [show v-u*center n i.val-(v-u*center n j.val) =
      u*(center n j.val-center n i.val) by ring] at h
  have hDu := hu.symm.of_isCoprime_of_dvd_left hF
  have hDC := hDu.dvd_of_dvd_mul_left hdiff
  obtain ⟨a,b,hab⟩ := phi_coprime_difference n hij
  rw [← hab]
  exact dvd_add (dvd_mul_of_dvd_right hF a) (dvd_mul_of_dvd_right hDC b)

/-- A cyclotomic block assigned to one divided witness is coprime to every
other divided witness, including at the ramified prime seven. -/
theorem coprime_other {d n u v : ℤ} (hu : IsCoprime u (phi n))
    {i j : Fin 7} (hij : i ≠ j) (hF : d ∣ phi n) (hi : d ∣ witness n u v i) :
    IsCoprime d (witness n u v j) := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  let D := Int.gcd d (witness n u v j)
  have hDl : (D:ℤ) ∣ d := Int.gcd_dvd_left _ _
  have hDr : (D:ℤ) ∣ witness n u v j := Int.gcd_dvd_right _ _
  have hv : i.val ≠ j.val := fun he => hij (Fin.ext he)
  have h1 : (D:ℤ) ∣ 1 := by
    rcases lt_or_gt_of_ne hv with h | h
    · exact common_divisor_dvd_one hu h (hDl.trans hF) (hDl.trans hi) hDr
    · exact common_divisor_dvd_one hu h (hDl.trans hF) hDr (hDl.trans hi)
  have hnat : D ∣ 1 := by exact_mod_cast h1
  exact Nat.dvd_one.mp hnat

/-- The two carries reconstructed from the selected fifth witness and its
complement are already coprime in the exact grouped cover. -/
theorem fifth_carries_coprime {n u v A L : ℤ} {Q : Fin 7 → ℤ}
    (hu : IsCoprime u (phi n))
    (hprod : (∏ i, Q i)=phi n) (hw : ∀ i, Q i ∣ witness n u v i)
    (hA : (∏ i ∈ Finset.univ.erase (5 : Fin 7), Q i)=n^2*A+L)
    (hL : witness n u v 5 = Q 5*L) : IsCoprime A L := by
  classical
  have h : IsCoprime (∏ i ∈ Finset.univ.erase (5 : Fin 7), Q i) (witness n u v 5) := by
    apply IsCoprime.prod_left
    intro i hi
    have hne := (Finset.mem_erase.mp hi).1
    have hd : Q i ∣ phi n := hprod ▸ Finset.dvd_prod_of_mem Q (Finset.mem_univ i)
    exact coprime_other hu hne hd (hw i)
  have hDiv : L ∣ witness n u v 5 := hL.symm ▸ dvd_mul_left _ _
  obtain ⟨a,b,hab⟩ := h.of_isCoprime_of_dvd_right hDiv
  refine ⟨a*n^2,a+b,?_⟩
  rw [hA] at hab
  linear_combination hab

/-- In the dominant fifth-witness case the cubic difference is a positive
multiple of the complement, and the smaller carry already exceeds the
square-root scale. -/
theorem fifth_carry_lower_bound {n A L R : ℤ}
    (hL : 0 < L) (hLA : L < A) (hcop : IsCoprime A L)
    (hR : R = n^2*A+L) (hF : R ∣ phi n)
    (hD : R ∣ n*L^3-A^3) (hC : A^3 ≤ n*L^3) :
    R ≤ n*L^3-A^3 ∧ n*A < L^3 ∧ n < L^2 := by
  have hA : 0 < A := hL.trans hLA
  have hn : 0 < n := by
    by_contra! h
    have hneg := mul_nonpos_of_nonpos_of_nonneg h (pow_nonneg hL.le 3)
    exact (not_le_of_gt (pow_pos hA 3)) (hC.trans hneg)
  have hstrict : A^3 < n*L^3 := by
    by_contra! h
    have heq := le_antisymm hC h
    have hdiv : L ∣ A^3 := by
      refine ⟨n*L^2,?_⟩
      linear_combination heq
    have hpow : IsCoprime L (A^3) := hcop.symm.pow_right
    obtain ⟨a,b,hab⟩ := hpow
    have hOne : L ∣ 1 := by
      rw [← hab]
      exact dvd_add (dvd_mul_left L a) (dvd_mul_of_dvd_right hdiv b)
    have hLone : L = 1 := by
      have := Int.le_of_dvd (by norm_num : 0 < (1:ℤ)) hOne
      omega
    have hnA : n = A^3 := by
      simpa [hLone, eq_comm] using heq
    have hR' : R = A^7+1 := by
      rw [hR,hLone,hnA]
      ring
    have hAR : A+1 ∣ R := by
      rw [hR']
      exact ⟨phi A, by unfold phi; ring⟩
    have hnShift : A+1 ∣ n+1 := by
      rw [hnA]
      exact ⟨A^2-A+1, by ring⟩
    have hPhiShift : n+1 ∣ phi n-7 :=
      ⟨n^5-2*n^4+3*n^3-4*n^2+5*n-6, by unfold phi; ring⟩
    have hseven : A+1 ∣ 7 := by
      have hd := dvd_sub (hAR.trans hF) (hnShift.trans hPhiShift)
      rwa [show phi n-(phi n-7)=7 by ring] at hd
    have hAlo : 2 ≤ A := by omega
    have hAhi : A ≤ 6 := by
      have := Int.le_of_dvd (by norm_num : 0 < (7:ℤ)) hseven
      omega
    rw [hR',hnA] at hF
    interval_cases A <;> norm_num [phi] at hF
  have hd := Int.le_of_dvd (sub_pos.mpr hstrict) hD
  have hAlarge : n^2*A < n*L^3 := by
    rw [hR] at hd
    nlinarith only [hd,hL,pow_pos hA 3]
  have hnAlarge : n*A < L^3 := by
    apply lt_of_mul_lt_mul_left _ hn.le
    nlinarith only [hAlarge]
  have hLlarge : n < L^2 := by
    apply lt_of_mul_lt_mul_right _ hL.le
    nlinarith only [hnAlarge,mul_lt_mul_of_pos_left hLA hn]
  exact ⟨hd,hnAlarge,hLlarge⟩

end LittleMimir.A066023.DistinctWitnesses

namespace LittleMimir.A066023.FourLow

private def phi (n : ℤ) : ℤ := n^6-n^5+n^4-n^3+n^2-n+1

private def four (n t : ℤ) : ℤ := t*(t-1)*(t+n-1)*(n^2-n+1-t)

private def witness (n t : ℤ) (i : Fin 7) : ℤ :=
  match i.val with
  | 0 => t
  | 1 => t-1
  | 2 => t+n-1
  | 3 => n^2-n+1-t
  | 4 => n^3-n^2+n-1+t
  | 5 => n^2*t-n+1
  | _ => n*t-1

theorem divides_four {n t : ℤ} {Q : Fin 7 → ℤ}
    (hprod : (∏ i, Q i)=phi n) (hw : ∀ i, Q i ∣ witness n t i)
    (h4 : Q 4=1) (h5 : Q 5=1) (h6 : Q 6=1) :
    phi n ∣ four n t := by
  let low (i : Fin 7) : ℤ := if i.val < 4 then witness n t i else 1
  have hd : ∀ i : Fin 7, Q i ∣ low i := by
    intro i
    fin_cases i <;> first | exact hw _ | simp [low,h4,h5,h6]
  have h : (∏ i, Q i) ∣ ∏ i, low i := by
    apply Finset.prod_dvd_prod_of_dvd
    intro i _
    exact hd i
  rw [hprod] at h
  have hlow : (∏ i, low i)=four n t := by
    norm_num [Fin.prod_univ_succ, low, four, witness]
    ring
  rwa [hlow] at h

theorem chart {n t : ℤ} (hn : 2 ≤ n) (ht : 1 < t) (htn : t ≤ n^2-n)
    (hD : phi n ∣ four n t) :
    n < t ∧ n^3*(n-1) < 2*t^3 ∧
      ∃ c : ℤ, 0 < c ∧ four n t = phi n*c ∧
        256*phi n*c < 27*n^8 ∧ 128*c < 27*n^2 ∧
        n^2 ∣ c+(n+1)*t*(t-1)*(t+n-1)^2 := by
  let x : ℤ := t+n-1
  let y : ℤ := n^2-n+1-t
  have ht0 : 0 < t := by omega
  have htm : 0 < t-1 := by omega
  have hx : 0 < x := by dsimp [x]; omega
  have hy : 0 < y := by dsimp [y]; omega
  have hxn : x+y=n^2 := by dsimp [x,y]; ring
  have htx : t ≤ x := by dsimp [x]; omega
  have hmx : t-1 < x := by dsimp [x]; omega
  have hfour : four n t = t*(t-1)*x*y := rfl
  have hP : 0 < four n t := by rw [hfour]; positivity
  have hN : 0 < n := by omega
  have hFl : (n-1)*n^5 < phi n := by
    have h₁ := mul_nonneg (show 0 ≤ n-1 by omega) (pow_nonneg hN.le 3)
    have h₂ := mul_nonneg (show 0 ≤ n-1 by omega) hN.le
    unfold phi
    nlinarith only [h₁, h₂]
  have hF : 0 < phi n :=
    lt_of_le_of_lt (mul_nonneg (by omega : 0 ≤ n-1) (pow_nonneg hN.le 5)) hFl
  have hY : y < n^2 := by omega
  have hFP : phi n ≤ four n t := Int.le_of_dvd hP hD
  have htAbove : n < t := by
    by_contra! htBelow
    by_cases hn2 : n=2
    · subst n
      norm_num [phi,four] at hFP htn
      have ht2 : t=2 := by omega
      norm_num [ht2] at hFP
    · have hxBelow : x ≤ 2*n := by dsimp [x]; omega
      have hPupper : four n t ≤ n*n*(2*n)*n^2 := by
        rw [hfour]
        have hfirst := mul_le_mul htBelow (by omega : t-1 ≤ n) htm.le hN.le
        have hthird := mul_le_mul hfirst hxBelow hx.le (by positivity : 0 ≤ n*n)
        exact mul_le_mul hthird hY.le hy.le (by positivity)
      have hlower : 2*n^5 ≤ (n-1)*n^5 := by
        exact mul_le_mul_of_nonneg_right (by omega) (pow_nonneg hN.le 5)
      nlinarith only [hPupper, hlower, hFl, hFP]
  have hxT : x ≤ 2*t := by dsimp [x]; omega
  have hMult : four n t < t*t*(2*t)*n^2 := by
    rw [hfour]
    calc
      _ < t*t*x*y := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_left (by omega : t-1 < t) ht0) hx) hy
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hxT (by positivity)) hY.le hy.le
        (by positivity)
  have hTcube : n^3*(n-1) < 2*t^3 := by
    apply lt_of_mul_lt_mul_left _ (pow_nonneg hN.le 2)
    nlinarith only [hMult, hFl, hFP]
  obtain ⟨c,hC⟩ := hD
  have hc0 : 0 < c := (mul_pos_iff_of_pos_left hF).mp (hC ▸ hP)
  have hPsmall : four n t < x^3*y := by
    rw [hfour, show x^3 = x*x*x by ring]
    apply mul_lt_mul_of_pos_right _ hy
    apply mul_lt_mul_of_pos_right _ hx
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right htx htm.le)
      (mul_lt_mul_of_pos_left hmx hx)
  have hAM : 256*x^3*y ≤ 27*(x+y)^4 := by
    have hpoly : 0 ≤ 27*x^2+14*x*y+3*y^2 := by positivity
    have hz := mul_nonneg (sq_nonneg (x-3*y)) hpoly
    nlinarith only [hz]
  have hP8 : 256*phi n*c < 27*n^8 := by
    rw [hxn] at hAM
    nlinarith only [hAM, hPsmall, hC]
  have hFn : n^6 < 2*phi n := by
    have hn2 := mul_nonneg (show 0 ≤ n-2 by omega) (pow_nonneg hN.le 5)
    nlinarith only [hn2, hFl]
  have hcBound : 128*c < 27*n^2 := by
    apply lt_of_mul_lt_mul_left _ (pow_nonneg hN.le 6)
    have hFc := mul_lt_mul_of_pos_right hFn hc0
    nlinarith only [hFc, hP8]
  have hMod : n^2 ∣ c+(n+1)*t*(t-1)*(t+n-1)^2 := by
    refine ⟨(n+1)*t*(t-1)*(t+n-1)-n^5*c,?_⟩
    unfold four phi at hC
    linear_combination -(n+1)*hC
  exact ⟨htAbove,hTcube,c,hc0,hC,hP8,hcBound,hMod⟩

theorem shift_congruence {n t c : ℤ} (hC : four n t = phi n*c) :
    n+1 ∣ 7*c+t*(t-1)*(t-2)*(t-3) := by
  refine ⟨t*(t-1)*(n^2-n+1-t+(t-2)*(n-2))-(n^5-2*n^4+3*n^3-4*n^2+5*n-6)*c,?_⟩
  unfold four phi at hC
  linear_combination -hC

theorem two_moduli {n t c : ℤ} (hC : four n t = phi n*c)
    (hmod : n^2 ∣ c+(n+1)*t*(t-1)*(t+n-1)^2) :
    n^2*(n+1) ∣
      7*c+7*(n+1)*t*(t-1)*(t+n-1)^2+n^2*t*(t-1)*(t-2)*(t-3) := by
  have hc : IsCoprime (n^2) (n+1) := ⟨1,1-n,by ring⟩
  apply hc.mul_dvd
  · obtain ⟨k,hk⟩ := hmod
    refine ⟨7*k+t*(t-1)*(t-2)*(t-3),?_⟩
    linear_combination 7*hk
  · obtain ⟨k,hk⟩ := shift_congruence hC
    refine ⟨k+7*t*(t-1)*(t+n-1)^2+(n-1)*t*(t-1)*(t-2)*(t-3),?_⟩
    linear_combination hk

/-- The four-low cover is separated from the cubic endpoint by a quadratic gap. -/
theorem gap_below_cube {n t c : ℤ} (hn : 3 ≤ n) (ht : 1 < t)
    (htn : t ≤ n^2-n) (hC : four n t = phi n*c) :
    3*(n^2-n+1-t) > n := by
  let y : ℤ := n^2-n+1-t
  let G : ℤ := t*(t-1)*(t+n-1)
  let G₀ : ℤ := (n^2-n+1)*(n^2-n)*n^2
  have hy : 0 < y := by dsimp [y]; omega
  have hn0 : 0 < n := by omega
  have ht0 : 0 ≤ t := by omega
  have htm : 0 ≤ t-1 := by omega
  have htnn : 0 ≤ t+n-1 := by omega
  have htop : 0 ≤ n^2-n+1 := by omega
  have hG₀ : G ≤ G₀ := by
    dsimp [G,G₀]
    have h₁ := mul_le_mul (by omega : t ≤ n^2-n+1) (by omega : t-1 ≤ n^2-n) htm htop
    exact mul_le_mul h₁ (by omega) htnn (mul_nonneg htop (by omega))
  have hPhi₀ : G₀ < phi n := by
    have h₁ := mul_nonneg (show 0 ≤ n-1 by omega) (pow_nonneg hn0.le 4)
    have h₂ := mul_nonneg (show 0 ≤ n-1 by omega) hn0.le
    dsimp [G₀,phi]
    nlinarith only [h₁,h₂]
  have hF : 0 < phi n := by
    have h₁ := mul_nonneg (show 0 ≤ n^2-n+1 by omega) (show 0 ≤ n^2-n by omega)
    exact lt_of_le_of_lt (mul_nonneg h₁ (sq_nonneg n)) hPhi₀
  have hprod : G*y = phi n*c := hC
  have hCy : c < y := by
    apply lt_of_mul_lt_mul_left _ hF.le
    have h := mul_lt_mul_of_pos_right (hG₀.trans_lt hPhi₀) hy
    nlinarith only [h,hprod]
  have hLower : phi n ≤ y*(phi n-G) := by
    have h := mul_le_mul_of_nonneg_left (show 1 ≤ y-c by omega) hF.le
    nlinarith only [h,hprod]
  have h₁ : (n^2-n+1)*n^2 ≤ n^4 := by
    have h := mul_le_mul_of_nonneg_right (show n^2-n+1 ≤ n^2 by omega) (sq_nonneg n)
    nlinarith only [h]
  have h₂ : (t-1)*n^2 ≤ n^4 := by
    have h := mul_le_mul_of_nonneg_right (show t-1 ≤ n^2 by omega) (sq_nonneg n)
    nlinarith only [h]
  have h₃ : t*(t-1) ≤ n^4 := by
    have h := mul_le_mul (show t ≤ n^2 by omega) (show t-1 ≤ n^2 by omega) htm (sq_nonneg n)
    nlinarith only [h]
  have hGdrop : G₀-G ≤ 3*n^4*y := by
    have h₄ := mul_le_mul_of_nonneg_left h₁ hy.le
    have h₅ := mul_le_mul_of_nonneg_left h₂ hy.le
    have h₆ := mul_le_mul_of_nonneg_left h₃ hy.le
    dsimp [G₀,G,y] at *
    nlinarith only [h₄,h₅,h₆]
  have hPhiDrop : phi n-G < n^5+3*n^4*y := by
    have hGap := mul_pos (show 0 < n^2-1 by nlinarith only [hn, sq_nonneg (n-3)])
      (show 0 < n^2 by positivity)
    dsimp [G₀,phi] at *
    nlinarith only [hGdrop,hGap,hn]
  change n < 3*y
  by_contra! hY
  have hY1 := mul_le_mul_of_nonneg_right hY (pow_nonneg hn0.le 4)
  have hY2 := mul_le_mul_of_nonneg_right hY (show 0 ≤ 2*n^5 by positivity)
  have hY3 := mul_lt_mul_of_pos_left hPhiDrop hy
  have hY4 := mul_le_mul_of_nonneg_left
    (show n^5+3*n^4*y ≤ 2*n^5 by nlinarith only [hY1]) hy.le
  have hFLower₁ := mul_nonneg (show 0 ≤ n-1 by omega) (pow_nonneg hn0.le 3)
  have hFLower₂ := mul_nonneg (show 0 ≤ n-1 by omega) hn0.le
  have hFLower₃ := mul_nonneg (show 0 ≤ n-3 by omega) (pow_nonneg hn0.le 5)
  unfold phi at *
  nlinarith only [hLower,hY2,hY3,hY4,hFLower₁,hFLower₂,hFLower₃]

end LittleMimir.A066023.FourLow


namespace LittleMimir.A066023.ManyCover

open DistinctWitnesses

private def W (n t : ℤ) (i : Fin 7) : ℤ :=
  match i.val with
  | 0 => t
  | 1 => t-1
  | 2 => t+n-1
  | 3 => n^2-n+1-t
  | 4 => n^3-n^2+n-1+t
  | 5 => n^2*t-n+1
  | _ => n*t-1

private theorem W_eq_witness (n t : ℤ) (i : Fin 7) : W n t i = witness n 1 t i := by
  fin_cases i <;> norm_num [W,witness] <;> ring

private theorem witness_positive {n t : ℤ} (hn : 2 ≤ n) (ht : 1 < t)
    (htN : t ≤ n^2-n) (i : Fin 7) : 0 < W n t i := by
  have hn0 : 0 ≤ n := by omega
  have ht2 : 2 ≤ t := by omega
  have h1 := mul_nonneg (sq_nonneg n) (show 0 ≤ n-1 by omega)
  have h2 := mul_le_mul_of_nonneg_left ht2 (sq_nonneg n)
  have h3 := mul_le_mul_of_nonneg_left ht2 hn0
  fin_cases i <;> norm_num [W] <;> nlinarith only [hn,ht2,htN,h1,h2,h3]

private theorem below_cube_except_five {n t : ℤ} (hn : 2 ≤ n) (ht : 1 < t)
    (htN : t ≤ n^2-n) {i : Fin 7} (hi : i ≠ 5) {q : ℤ}
    (hd : q ∣ W n t i) : q < n^3 := by
  have h := Int.le_of_dvd (witness_positive hn ht htN i) hd
  have hsq : n^2 ≤ n^3 := by
    nlinarith only [mul_nonneg (sq_nonneg n) (show 0 ≤ n-1 by omega)]
  have hnt := mul_le_mul_of_nonneg_left htN (show 0 ≤ n by omega)
  have hival : i.val ≠ 5 := fun he => hi (Fin.ext he)
  fin_cases i <;> norm_num at hival
  all_goals
    norm_num [W] at h
    nlinarith only [h,hn,ht,htN,hsq,hnt,sq_nonneg n]

private theorem dominant_five_carries {n t : ℤ} {Q : Fin 7 → ℤ}
    (hn : 2 ≤ n) (ht : 1 < t) (htN : t ≤ n^2-n)
    (hpos : ∀ i, 0 < Q i) (hdvd : ∀ i, Q i ∣ W n t i)
    (hprod : (∏ i, Q i) = phi n) (h5 : n^3 < Q 5) :
    let R := ∏ i ∈ Finset.univ.erase (5 : Fin 7), Q i
    n < t ∧ n^2 < R ∧ R ≤ n^3-n^2+n-1 ∧
      ∃ A L : ℤ, 0 < L ∧ L < A ∧ A < n ∧
        R = n^2*A+L ∧ n^2*t-n+1 = Q 5*L ∧
        n^4-n^3+n^2-n+1-t = Q 5*A ∧
        R ∣ n*L^3-A^3 ∧ A^3 ≤ n*L^3 := by
  classical
  dsimp only
  let R := ∏ i ∈ Finset.univ.erase (5 : Fin 7), Q i
  let G := n^4-n^3+n^2-n+1
  have hn0 : 0 < n := by omega
  have hR : 0 < R := Finset.prod_pos (fun i _ => hpos i)
  have hF : Q 5*R = phi n := by
    simpa only [R,hprod] using Finset.mul_prod_erase Finset.univ Q (Finset.mem_univ (5 : Fin 7))
  have hW : 0 < n^2*t-n+1 := witness_positive hn ht htN 5
  have hqle : Q 5 ≤ n^2*t-n+1 := Int.le_of_dvd hW (hdvd 5)
  have htn : n < t := by
    by_contra! h
    have hr := mul_le_mul_of_nonneg_left h (sq_nonneg n)
    nlinarith only [hr,h5,hqle,hn]
  have h5cap : Q 5 ≤ n^4-n^3-n+1 := by
    have h := mul_le_mul_of_nonneg_left htN (sq_nonneg n)
    nlinarith only [h,hqle]
  have hRmin : n^2 < R := by
    by_contra! h
    have hz := mul_le_mul h5cap h hR.le (le_trans (hpos 5).le h5cap)
    have hstrict : 0 < n^4-n+1 := by
      obtain ⟨j,hj,rfl⟩ : ∃ j : ℤ, 0 ≤ j ∧ n=j+2 := ⟨n-2,by omega,by omega⟩
      ring_nf
      positivity
    unfold phi at hF
    nlinarith only [hz,hF,hstrict]
  have hRmax : R ≤ n^3-n^2+n-1 := by
    have hq := mul_lt_mul_of_pos_right h5 hR
    have hC : phi n < n^3*(n^3-n^2+n) := by
      have hposN := mul_pos (show 0 < n-1 by omega) (show 0 < n^2+1 by positivity)
      unfold phi
      nlinarith only [hposN]
    have hlt : n^3*R < n^3*(n^3-n^2+n) := hq.trans (hF.symm ▸ hC)
    have := lt_of_mul_lt_mul_left hlt (pow_nonneg hn0.le 3)
    omega
  obtain ⟨L,hL'⟩ := hdvd 5
  change n^2*t-n+1=Q 5*L at hL'
  have hL : 0 < L := (mul_pos_iff_of_pos_left (hpos 5)).mp (hL' ▸ hW)
  have hqn : IsCoprime (Q 5) n := by
    refine ⟨R,-(n^5-n^4+n^3-n^2+n-1),?_⟩
    have he : R*Q 5=phi n := by rw [mul_comm,hF]
    rw [he]
    unfold phi
    ring
  have hA' : Q 5 ∣ G-t := by
    have he : n^2*(G-t)=Q 5*(R-L) := by
      unfold phi at hF
      dsimp [G]
      linear_combination -hL'-hF
    exact (hqn.pow_right : IsCoprime (Q 5) (n^2)).dvd_of_dvd_mul_left ⟨_,he⟩
  obtain ⟨A,hA'⟩ := hA'
  have hAL : L < A := by
    have hz : n^2*t-n+1 < G-t := by
      have hh := mul_le_mul_of_nonneg_left htN (show 0 ≤ n^2+1 by positivity)
      dsimp [G]
      nlinarith only [hh,hn]
    rw [hL',hA'] at hz
    exact lt_of_mul_lt_mul_left hz (hpos 5).le
  have hA : A<n := by
    have hlarge := mul_lt_mul_of_pos_right h5 (show 0 < A by omega)
    have hlt : G-t < n^4 := by
      have hc := mul_pos (show 0 < n-1 by omega) (show 0 < n^2+1 by positivity)
      dsimp [G]
      nlinarith only [ht,hc]
    have h := hlarge.trans (hA' ▸ hlt)
    have he : n^3*A<n^3*n := by linear_combination h
    exact lt_of_mul_lt_mul_left he (pow_nonneg hn0.le 3)
  have hR' : R=n^2*A+L := by
    apply mul_left_cancel₀ (a := Q 5) (hpos 5).ne'
    unfold phi at hF
    dsimp [G] at hA'
    linear_combination hF+n^2*hA'+hL'
  have hRd : R ∣ phi n := ⟨Q 5,by rw [← hF,mul_comm]⟩
  have hN : R ∣ n^7+1 := by
    rw [show n^7+1=(n+1)*phi n by unfold phi; ring]
    exact dvd_mul_of_dvd_right hRd _
  have hcSum : R ∣ (n^2*A)^3+L^3 := by
    refine ⟨(n^2*A)^2-n^2*A*L+L^2,?_⟩
    rw [hR']
    ring
  have hc : R ∣ n*L^3-A^3 := by
    have h := dvd_sub (dvd_mul_of_dvd_right hcSum n) (dvd_mul_of_dvd_right hN (A^3))
    have he : n*((n^2*A)^3+L^3)-A^3*(n^7+1) = n*L^3-A^3 := by ring
    simpa only [he] using h
  have hMass : A^3 ≤ n*L^3 := by
    by_contra! h
    have ha0 : 0 < A := by omega
    have hsq : A^2<n^2 := pow_lt_pow_left₀ hA ha0.le (by decide)
    have hlt : A^3<R := by
      have hprodA := mul_lt_mul_of_pos_right hsq ha0
      nlinarith only [hprodA,hR',hL]
    have hDiv : R ∣ A^3-n*L^3 := by
      simpa only [neg_sub] using dvd_neg.mpr hc
    have hle := Int.le_of_dvd (sub_pos.mpr h) hDiv
    have hPos : 0 < n*L^3 := by positivity
    linarith only [hle,hlt,hPos]
  exact ⟨htn,hRmin,hRmax,A,L,hL,hAL,hA,hR',hL',hA',hc,hMass⟩



private def support (Q : Fin 7 → ℤ) : Finset (Fin 7) :=
  Finset.univ.filter fun i => Q i ≠ 1

/-- The witness polynomial after discarding terms divisible by the square of the base. -/
private def jet (n t : ℤ) (i : Fin 7) : ℤ :=
  match i.val with
  | 0 => t
  | 1 => t-1
  | 2 => t+n-1
  | 3 => -(t+n-1)
  | 4 => t+n-1
  | 5 => 1-n
  | _ => n*t-1

private theorem W_modEq_jet (n t : ℤ) (i : Fin 7) :
    W n t i ≡ jet n t i [ZMOD n^2] := by
  rw [Int.modEq_iff_dvd]
  fin_cases i
  · exact ⟨0, by norm_num [W,jet]⟩
  · exact ⟨0, by norm_num [W,jet]⟩
  · exact ⟨0, by norm_num [W,jet]⟩
  · exact ⟨-1, by norm_num [W,jet]; ring⟩
  · exact ⟨1-n, by norm_num [W,jet]; ring⟩
  · exact ⟨-t, by norm_num [W,jet]; ring⟩
  · exact ⟨0, by norm_num [W,jet]⟩

private theorem phi_modEq_linear (n : ℤ) : phi n ≡ 1-n [ZMOD n^2] := by
  rw [Int.modEq_iff_dvd]
  exact ⟨-(n^4-n^3+n^2-n+1),by unfold phi; ring⟩

private theorem prod_W_modEq_jet (n t : ℤ) (s : Finset (Fin 7)) :
    (∏ i ∈ s, W n t i) ≡ (∏ i ∈ s, jet n t i) [ZMOD n^2] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact (W_modEq_jet n t i).mul ih

private theorem support_prod {n : ℤ} {Q : Fin 7 → ℤ} (hprod : (∏ i, Q i) = phi n) :
    (∏ i ∈ support Q, Q i) = phi n := by
  classical
  rw [← hprod]
  apply Finset.prod_subset (Finset.filter_subset _ _)
  intro i _ hi
  simpa [support] using hi

/-- The product of the occupied witnesses has a positive cofactor, whose
residue modulo the square of the base is determined by the support. -/
theorem cofactor_chart {n t : ℤ} {Q : Fin 7 → ℤ}
    (hn : 2 ≤ n) (ht : 1 < t) (htN : t ≤ n^2-n)
    (hpos : ∀ i, 0 < Q i) (hdiv : ∀ i, Q i ∣ W n t i)
    (hprod : (∏ i, Q i) = phi n) :
    ∃ c : ℤ, 0 < c ∧ (∏ i ∈ support Q, W n t i) = phi n*c ∧
      c ≡ (n+1)*(∏ i ∈ support Q, jet n t i) [ZMOD n^2] := by
  classical
  have hFpos : 0 < phi n := hprod ▸ Finset.prod_pos fun i _ => hpos i
  have hd := Finset.prod_dvd_prod_of_dvd (s := support Q) Q (W n t) (fun i _ => hdiv i)
  rw [support_prod hprod] at hd
  obtain ⟨c,hc⟩ := hd
  have hPos : 0 < c :=
    (mul_pos_iff_of_pos_left hFpos).mp (hc ▸ Finset.prod_pos fun i _ => witness_positive hn ht htN i)
  have hPhi := (phi_modEq_linear n).mul (show c ≡ c [ZMOD n^2] from Int.ModEq.refl c)
  have hP := prod_W_modEq_jet n t (support Q)
  rw [hc] at hP
  have h := (show n+1 ≡ n+1 [ZMOD n^2] from Int.ModEq.refl _).mul (hPhi.symm.trans hP)
  have hInv : (n+1)*(1-n) ≡ 1 [ZMOD n^2] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨1,by ring⟩
  rw [← mul_assoc] at h
  have hResult := (hInv.mul (show c ≡ c [ZMOD n^2] from Int.ModEq.refl c)).symm.trans h
  exact ⟨c,hPos,hc,by simpa using hResult⟩

/-- The exact parent chart with separation of factors from the other witnesses
and the support cofactor carried into every subcase. -/
private structure Chart (n t : ℤ) (Q : Fin 7 → ℤ) : Prop where
  base : 2 ≤ n
  shift : 1 < t
  shiftCap : t ≤ n^2-n
  primeCap : ∀ p e : ℕ, p.Prime → (p:ℤ)^e ∣ phi n → (p:ℤ)^e < 2*n^4
  divides : phi n ∣ t*phi ((n+1)*t-1)
  excludesRamifiedPair : 7 ∣ n+1 → ∀ i j, i.val < j.val → ¬ phi n ∣ 7*W n t i*W n t j
  positive : ∀ i, 0 < Q i
  assigned : ∀ i, Q i ∣ W n t i
  product : (∏ i, Q i) = phi n
  disjoint : ∀ i j, i ≠ j → IsCoprime (Q i) (Q j)
  many : 4 ≤ (support Q).card
  separatesWitnesses : ∀ i j, i ≠ j → IsCoprime (Q i) (W n t j)
  cofactor : ∃ c : ℤ, 0 < c ∧ (∏ i ∈ support Q, W n t i) = phi n*c ∧
    c ≡ (n+1)*(∏ i ∈ support Q, jet n t i) [ZMOD n^2]

end LittleMimir.A066023.ManyCover

namespace OMA.R_oeis_a066023_R1_H1_R1_H2_R1

open LittleMimir.A066023.ManyCover
open LittleMimir.A066023.DistinctWitnesses

/-- All four low witnesses are occupied. Their product lies in a narrow
cofactor interval, with one prescribed cofactor residue modulo the square. -/
def H1 : Prop :=
  ∀ (n t c : ℤ) (Q : Fin 7 → ℤ), Chart n t Q →
    Q 4=1 → Q 5=1 → Q 6=1 → n<t → n^3*(n-1)<2*t^3 → 0<c →
    t*(t-1)*(t+n-1)*(n^2-n+1-t)=phi n*c →
    256*phi n*c<27*n^8 → 128*c<27*n^2 → n<3*(n^2-n+1-t) →
    n^2 ∣ c+(n+1)*t*(t-1)*(t+n-1)^2 →
    n^2*(n+1) ∣
      7*c+7*(n+1)*t*(t-1)*(t+n-1)^2+n^2*t*(t-1)*(t-2)*(t-3) → False

/-- There is a high label, with every assigned block capped at the cube.
The common chart supplies the positive support cofactor and its residue. -/
def H2 : Prop :=
  ∀ (n t : ℤ) (Q : Fin 7 → ℤ), Chart n t Q →
    ¬ (Q 4=1 ∧ Q 5=1 ∧ Q 6=1) → (∀ i, Q i≤n^3) → False

/-- The fifth block exceeds the cube. Its complement has at least three
occupied labels and coprime carries subject to the strict cubic bound. -/
def H3 : Prop :=
  ∀ (n t A L : ℤ) (Q : Fin 7 → ℤ), Chart n t Q →
    n<t → n^3<Q 5 → 3≤((support Q).erase 5).card →
    0<L → L<A → A<n → IsCoprime A L →
    (∏ i ∈ Finset.univ.erase (5 : Fin 7), Q i)=n^2*A+L →
    n^2<n^2*A+L → n^2*A+L≤n^3-n^2+n-1 →
    n^2*t-n+1=Q 5*L → n^4-n^3+n^2-n+1-t=Q 5*A →
    n^2*A+L ∣ n*L^3-A^3 → n^2*A+L≤n*L^3-A^3 → n*A<L^3 → n<L^2 → False

theorem main : H1 → H2 → H3 → OMA.R_oeis_a066023_R1_H1_R1.H2 := by
  classical
  intro h1 h2 h3
  unfold OMA.R_oeis_a066023_R1_H1_R1.H2
  dsimp only
  intro n t Q hn ht htN hprime hD hpair hpos hdvd hprod hcop hmany
  change (∏ i, Q i) = phi n at hprod
  have hOne : IsCoprime (1:ℤ) (phi n) := ⟨1,0,by ring⟩
  have hsep : ∀ i j, i ≠ j → IsCoprime (Q i) (W n t j) := by
    intro i j hij
    have hQi : Q i ∣ phi n :=
      hprod ▸ Finset.dvd_prod_of_mem Q (Finset.mem_univ i)
    have hWi : Q i ∣ witness n 1 t i := by rw [← W_eq_witness]; exact hdvd i
    rw [W_eq_witness]
    exact coprime_other hOne hij hQi hWi
  have hc := cofactor_chart hn ht htN hpos hdvd hprod
  have hC : Chart n t Q :=
    ⟨hn,ht,htN,hprime,hD,hpair,hpos,hdvd,hprod,hcop,hmany,hsep,hc⟩
  by_cases h5 : n^3<Q 5
  · obtain ⟨htn,hRlo,hRhi,A,L,hL,hAL,hA,hR,hL',hA',hCub,hMass⟩ :=
      dominant_five_carries hn ht htN hpos hdvd hprod h5
    have hW : ∀ i, Q i ∣ witness n 1 t i := by
      intro i
      rw [← W_eq_witness]
      exact hdvd i
    have hLW : witness n 1 t 5 = Q 5*L := by
      rw [← W_eq_witness]
      exact hL'
    have hALcop := fifth_carries_coprime hOne hprod hW hR hLW
    have hFd : (∏ i ∈ Finset.univ.erase (5 : Fin 7), Q i) ∣ phi n := by
      refine ⟨Q 5,?_⟩
      rw [← hprod,mul_comm]
      exact (Finset.mul_prod_erase Finset.univ Q (Finset.mem_univ 5)).symm
    obtain ⟨hStrict,hALarge,hLLarge⟩ :=
      fifth_carry_lower_bound hL hAL hALcop hR hFd hCub hMass
    have hf : (5 : Fin 7) ∈ support Q := by
      have hn3 : 1 ≤ n^3 :=
        le_trans (by norm_num : (1:ℤ) ≤ 2^3) (pow_le_pow_left₀ (by norm_num) hn 3)
      have hne : Q 5 ≠ 1 := ne_of_gt (hn3.trans_lt h5)
      simp [support,hne]
    have hCount : 3≤((support Q).erase 5).card := by
      have := Finset.card_erase_of_mem hf
      have hs := hC.many
      omega
    rw [hR] at hRlo hRhi hCub hStrict
    exact h3 n t A L Q hC htn h5 hCount hL hAL hA hALcop hR
      hRlo hRhi hL' hA' hCub hStrict hALarge hLLarge
  · by_cases hlow : Q 4=1 ∧ Q 5=1 ∧ Q 6=1
    · have hFour := LittleMimir.A066023.FourLow.divides_four hprod hdvd hlow.1 hlow.2.1 hlow.2.2
      obtain ⟨htn,hTC,c,hc0,hCf,hBound,hSmall,hMod⟩ :=
        LittleMimir.A066023.FourLow.chart hn ht htN hFour
      have hn3 : 3≤n := by
        by_contra! h
        have he : n=2 := by omega
        subst n
        norm_num at htN
        omega
      have hGap := LittleMimir.A066023.FourLow.gap_below_cube hn3 ht htN hCf
      exact h1 n t c Q hC hlow.1 hlow.2.1 hlow.2.2 htn hTC hc0 hCf hBound hSmall hGap hMod
        (LittleMimir.A066023.FourLow.two_moduli hCf hMod)
    · apply h2 n t Q hC hlow
      intro i
      by_cases hi : i=5
      · subst i
        exact le_of_not_gt h5
      · exact (below_cube_except_five hn ht htN hi (hdvd i)).le

end OMA.R_oeis_a066023_R1_H1_R1_H2_R1
