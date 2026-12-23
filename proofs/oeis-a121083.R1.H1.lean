import OMAReductions.R_oeis_a121083_R1

open Finset Real OMA.S_oeis_a121083

private theorem angular (A u : ℕ) (h : 0 < A) :
    (u:ℝ)/(2*A) < √2/2 ↔ u^2 < 2*A^2 := by
  have eq : (u:ℝ)/(2*A) = (u/A : ℝ)/2 := by field_simp
  rw [eq, div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2),
    Real.lt_sqrt (by positivity), div_pow, div_lt_iff₀ (by positivity)]
  norm_cast

private theorem radial (A u X : ℕ) (h : 0 < A) :
    (A:ℝ) < X * (2 / (1 + (2*((u:ℝ)/(2*A))+1)^2)) ↔
    2*A^2 + 2*A*u + u^2 < 2*A*X := by
  have hA : 0 < (A:ℝ) := by exact_mod_cast h
  have eq : 2*((u:ℝ)/(2*A))+1 = ((u:ℝ)+A)/A := by field_simp
  rw [eq, ← mul_div_assoc, lt_div_iff₀ (by positivity)]
  have he : (A:ℝ) * (1 + (((u:ℝ)+A)/A)^2) =
      (2*(A:ℝ)^2 + 2*A*u + (u:ℝ)^2)/A := by field_simp; ring
  rw [he, div_lt_iff₀ hA, show (X:ℝ)*2*A = 2*A*X by ring]
  norm_cast

private theorem primitive (a b c d : ℕ) (hd : 0 < d) (hu : d ≤ 3)
    (e : a^2+b^2+d = c^2) : Nat.gcd (Nat.gcd a b) c = 1 := by
  let g := Nat.gcd (Nat.gcd a b) c
  have ha : g ∣ a := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have hb : g ∣ b := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hc : g ∣ c := Nat.gcd_dvd_right _ _
  have hx : g^2 ∣ d := by
    apply (Nat.dvd_add_iff_right (dvd_add (pow_dvd_pow_of_dvd ha 2)
      (pow_dvd_pow_of_dvd hb 2))).mpr
    rw [e]
    exact pow_dvd_pow_of_dvd hc 2
  have hl := Nat.le_of_dvd hd hx
  have hg : 0 < g := Nat.pos_of_dvd_of_pos (dvd_trans (dvd_pow_self g (by decide : 2 ≠ 0)) hx) hd
  change g = 1
  nlinarith

set_option maxHeartbeats 600000 in
private theorem count (X d : ℕ) (hd : 0 < d) (hd' : d ≤ 3) :
    ((Icc 1 X ×ˢ Icc 1 X ×ˢ Icc 1 X).filter (fun t : ℕ × ℕ × ℕ =>
      t.1 ≤ t.2.1 ∧ t.1^2+t.2.1^2+d = t.2.2^2 ∧
      Nat.gcd (Nat.gcd t.1 t.2.1) t.2.2 = 1)).card =
    ((Icc 1 X ×ˢ range (2*X)).filter (fun z : ℕ × ℕ =>
      d ≤ 2*z.1 ∧ 2*z.1 ∣ z.2^2 + d ∧ z.2 < 2*z.1 ∧
      (z.2:ℝ) / (2*z.1) < √2 / 2 ∧
      (z.1:ℝ) < X * (2 / (1 + (2*((z.2:ℝ)/(2*z.1))+1)^2)))).card := by
  symm
  let T (A u : ℕ) := (u^2+d)/(2*A)
  apply card_bij (fun z _ => (z.2+T z.1 z.2,z.1+z.2,z.1+z.2+T z.1 z.2))
  · rintro ⟨A,u⟩ h
    simp only [mem_filter, mem_product, mem_Icc, mem_range] at h ⊢
    obtain ⟨⟨⟨hA,_⟩,_⟩,hD,hdiv,_,hy,hx⟩ := h
    replace hy := (angular A u hA).mp hy
    replace hx := (radial A u X hA).mp hx
    have e : 2*A*T A u = u^2+d := Nat.mul_div_cancel' hdiv
    have ht : 0 < T A u := by
      by_contra! h
      rw [show T A u = 0 by omega, mul_zero] at e
      omega
    have h1 : T A u ≤ A := by
      by_contra! h
      nlinarith [Nat.mul_le_mul_left (2*A) (show A+1 ≤ T A u by omega)]
    have h2 : A+u+T A u ≤ X := by
      by_contra! h
      nlinarith [Nat.mul_le_mul_left (2*A) (show X+1 ≤ A+u+T A u by omega)]
    have h3 : (u+T A u)^2+(A+u)^2+d = (A+u+T A u)^2 := by nlinarith
    exact ⟨by omega,by omega,h3,primitive _ _ _ _ hd hd' h3⟩
  · rintro ⟨A,u⟩ _ ⟨B,v⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢
    omega
  · rintro ⟨a,b,c⟩ h
    simp only [mem_filter, mem_product, mem_Icc, mem_range] at h ⊢
    obtain ⟨⟨⟨ha,_⟩,⟨hb,_⟩,_,hc⟩,hab,e,_⟩ := h
    have hac : a < c := by nlinarith
    have hbc : b < c := by nlinarith
    have hsum : c ≤ a+b := by
      by_contra! h
      nlinarith [Nat.pow_le_pow_left (show a+b+1 ≤ c by omega) 2]
    let A := c-a
    let u := b-A
    let t := a-u
    have hA : 0 < A := by unfold A; omega
    have ec : c = a+A := by unfold A; omega
    have eb : b = A+u := by unfold u; omega
    have ea : a = u+t := by unfold t; omega
    have ht : t ≤ A := by omega
    rw [ec,eb,ea] at e
    have et : u^2+d = 2*A*t := by linarith only [e]
    have hD : d ≤ 2*A := by
      by_contra! h
      have ha1 : A = 1 := by omega
      rw [ha1] at et
      omega
    have hy : u^2 < 2*A^2 := by linarith only [et,hd,Nat.mul_le_mul_left (2*A) ht]
    have hu : u < 2*A := by
      by_contra! h
      nlinarith only [hy,Nat.pow_le_pow_left h 2,Nat.zero_le (A^2)]
    have hx : 2*A^2+2*A*u+u^2 < 2*A*X := by
      linarith only [et,hd,Nat.mul_le_mul_left (2*A) (show A+u+t ≤ X by omega)]
    have val : T A u = t := by
      unfold T
      rw [et, Nat.mul_div_cancel_left _ (by omega : 0 < 2*A)]
    refine ⟨(A,u), ⟨by dsimp; omega,hD,⟨t,et⟩,hu,
      (angular A u hA).mpr hy,(radial A u X hA).mpr hx⟩,?_⟩
    simp only [Prod.mk.injEq,val]
    omega

theorem OMA.solution : OMA.R_oeis_a121083_R1.H1 := by
  intro n
  exact count (10^n) 2 (by decide) (by decide)
