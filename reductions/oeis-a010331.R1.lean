import OMAStatements.S_oeis_a010331

/-! Recover both the largest primitive centered index and the dilation from the other three indices. The discrete slopes force positive cubic and quintic defects and control both floor operations. The test is reversible. -/

-- Reduction oeis-a010331.R1 of A010331: Numbers that are expressible as C(m,5) + C(n,5) in at least 2 ways.
-- Credit: @minimumnz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a010331_R1

open Finset

lemma choose_inc {m n : ℕ} (hm : 4 ≤ m) (h : m < n) :
    m.choose 5 < n.choose 5 := by
  have ht : m.choose 5 < (m+1).choose 5 := by
    rw [Nat.choose_succ_succ]
    exact Nat.lt_add_of_pos_left (Nat.choose_pos hm)
  exact lt_of_lt_of_le ht (Nat.choose_le_choose _ h)

lemma quintic {g i : ℕ} (h : 2 ≤ g*i) :
    120 * ((g*i+2).choose 5 : ℤ) =
      (g:ℤ) * ((g:ℤ)^4 * (i:ℤ)^5 - 5*(g:ℤ)^2 * (i:ℤ)^3 + 4*i) := by
  have he := congrArg (Nat.cast (R:=ℤ)) (Nat.descFactorial_eq_factorial_mul_choose (g*i+2) 5)
  norm_num [Nat.descFactorial, Nat.factorial] at he
  push_cast [Nat.cast_sub (show 1 ≤ g*i by omega),Nat.cast_sub h] at he
  linear_combination -he

lemma slope (g : ℤ) (hg : 1 ≤ g) (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) :
    let F := fun t : ℕ => g^4 * (t:ℤ)^5 - 5*g^2 * (t:ℤ)^3 + 4*t
    let G := fun t : ℕ => (t:ℤ)^3 - 2*t
    (F (i+1)-F i) * (G (j+1)-G j) < (G (i+1)-G i) * (F (j+1)-F j) := by
  intro F G
  let r := (i:ℤ)*(i+1)
  let s := (j:ℤ)*(j+1)
  have hr : 2 ≤ r := by
    dsimp [r]
    have h : 1 ≤ (i:ℤ) := by omega
    nlinarith
  have hrs : r < s := by dsimp [r,s];gcongr
  have hs : 0 < 3*r*s - r - s - 2 := by nlinarith
  have hpos : 0 < 5*g^4*(3*r*s-r-s-2)+2*g^4+30*g^2-12 := by
    have : 1 ≤ g^2 := one_le_pow₀ hg
    have := mul_pos (show 0 < 5*g^4 by positivity) hs
    linarith [show 0 < g^4 by positivity]
  apply sub_pos.mp
  convert mul_pos (sub_pos.mpr hrs) hpos using 1 <;> try rfl
  dsimp [F,G,r,s]
  push_cast
  ring
open Finset

lemma compare_intervals (F G : ℕ → ℤ) {x w z y : ℕ} (hy : 1 ≤ y) (hz : y < z)
    (hw : z ≤ w) (hx : w < x)
    (h : ∀ i j : ℕ, 1 ≤ i → i < j →
      (F (i+1)-F i) * (G (j+1)-G j) < (G (i+1)-G i) * (F (j+1)-F j)) :
    (F z-F y) * (G x-G w) < (G z-G y) * (F x-F w) := by
  rw [← sum_Ico_sub F hz.le,← sum_Ico_sub G hz.le, sum_mul,sum_mul]
  apply sum_lt_sum_of_nonempty (nonempty_Ico.mpr hz)
  intro i hi
  rw [← sum_Ico_sub F hx.le,← sum_Ico_sub G hx.le,mul_sum,mul_sum]
  apply sum_lt_sum_of_nonempty (nonempty_Ico.mpr hx)
  intro j hj
  obtain ⟨hi1,hi2⟩ := mem_Ico.mp hi
  obtain ⟨hj1,_⟩ := mem_Ico.mp hj
  exact h i j (by omega) (by omega)

lemma defects {x w z y g : ℕ} (hg : 1 ≤ g) (hy : 1 ≤ y) (hz : y < z)
    (hw : z ≤ w) (hx : w < x) (hgy : 2 ≤ g*y)
    (he : (g*x+2).choose 5 + (g*y+2).choose 5 = (g*w+2).choose 5 + (g*z+2).choose 5) :
    let A := (w:ℤ)+z-x-y
    let B := (w:ℤ)^3+z^3-x^3-y^3
    let C := (w:ℤ)^5+z^5-x^5-y^5
    0 < A ∧ 2*A < B ∧ (g:ℤ)^4*C + 4*A = 5*(g:ℤ)^2*B := by
  intro A B C
  let F (i : ℕ) := (g:ℤ)^4 * (i:ℤ)^5 - 5*(g:ℤ)^2 * (i:ℤ)^3 + 4*i
  let G (i : ℕ) := (i:ℤ)^3 - 2*i
  have hh (i : ℕ) (hi : y ≤ i) : 120 * ((g*i+2).choose 5 : ℤ) = g * F i :=
    quintic (hgy.trans (Nat.mul_le_mul_left _ hi))
  have hg' : 1 ≤ (g:ℤ) := by omega
  have hc : ((g*x+2).choose 5 : ℤ) + (g*y+2).choose 5 =
      (g*w+2).choose 5 + (g*z+2).choose 5 := by exact_mod_cast he
  have eq : F z-F y = F x-F w := by
    apply mul_left_cancel₀ (show (g:ℤ) ≠ 0 by omega)
    rw [mul_sub,mul_sub,← hh _ hz.le,← hh _ le_rfl,← hh _ (by omega),← hh _ (by omega)]
    linarith
  have hp : 0 < F x-F w := by
    apply sub_pos.mpr
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (g:ℤ) by omega)
    rw [← hh _ (by omega),← hh _ (by omega)]
    have hww := Nat.mul_le_mul_left g (show y ≤ w by omega)
    gcongr
    exact choose_inc (by omega) (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hx hg) _)
  have hs := compare_intervals F G hy hz hw hx (slope g hg')
  rw [eq,mul_comm (F x-F w)] at hs
  have hG := lt_of_mul_lt_mul_right hs hp.le
  have hgpos : 0 < G x-G w := by
    have hww : 2 ≤ (w:ℤ) := by omega
    have hxx : (w:ℤ) < x := by omega
    have ht : 0 < (x:ℤ)^2+x*w+w^2-2 := by nlinarith
    dsimp [G]
    linarith [mul_pos (sub_pos.mpr hxx) ht]
  have hcmp := compare_intervals G (fun i => (i:ℤ)) hy hz hw hx (by
    intro i j hi hj
    dsimp [G]
    have ht : 0 < (j:ℤ)-i := by omega
    nlinarith)
  have hA : (x:ℤ)-w < (z:ℤ)-y := by
    have := mul_lt_mul_of_pos_right hG (show (0:ℤ) < (x:ℤ)-w by omega)
    exact lt_of_mul_lt_mul_right (by rw [mul_comm ((x:ℤ)-w)];exact this.trans hcmp) hgpos.le
  dsimp [A,B,C]
  dsimp [G] at hG
  dsimp [F] at eq
  exact ⟨by omega,by linarith,by linarith⟩

lemma recover {A B C t : ℤ} (ht : 1 ≤ t) (ha : 0 < A) (hb : 2*A < B)
    (he : t*t*C + 4*A = 5*t*B) :
    0 < C ∧ t ∣ 4*A ∧ t*C ≤ 5*B ∧ 5*B < (t+1)*C := by
  let r := 5*B-t*C
  have eq : t*r = 4*A := by dsimp [r]; linarith
  have hr : 0 < r := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ t by omega) h]
  have hle : r ≤ 4*A := by nlinarith
  have hrc : r < C := by
    by_contra! h
    have hl := mul_le_mul_of_nonneg_left h (show 0 ≤ t by omega)
    have : 5*B = t*C+r := by dsimp [r]; ring
    linarith
  refine ⟨hr.trans hrc,⟨r,eq.symm⟩,?_,?_⟩ <;> dsimp [r] at hr hrc <;> linarith

lemma top_eq {x w z y : ℕ} (hy : 1 ≤ y) (hw : z ≤ w) (hx : w < x)
    (hc : 0 < (w:ℤ)^5+z^5-x^5-y^5)
    (hb : (w:ℤ)^5+z^5-x^5-y^5 ≤ 5*((w:ℤ)^3+z^3-x^3-y^3)) :
    (Nat.findGreatest (fun i => i^5 ≤ w^5+z^5-y^5) (2*w)) = x := by
  have hl : x^5+y^5 < w^5+z^5 := by
    exact_mod_cast (show (x:ℤ)^5+y^5 < w^5+z^5 by linarith)
  have hxx : x ≤ 2*w := by
    by_contra! h
    have h1 := Nat.pow_lt_pow_left h (show 5 ≠ 0 by decide)
    have h2 := Nat.pow_le_pow_left hw 5
    rw [mul_pow] at h1
    norm_num at h1
    omega
  have hgap : w^5+z^5 < (x+1)^5+y^5 := by
    have h1 : (w:ℤ)^3 ≤ (x:ℤ)^3 := by gcongr
    have h2 : (z:ℤ)^3 ≤ (x:ℤ)^3 := by gcongr; omega
    have h3 : (x:ℤ)^5+5*x^3 < ((x:ℤ)+1)^5 := by
      linarith [show 0 ≤ (x:ℤ)^4 by positivity,show 0 ≤ (x:ℤ)^3 by positivity,
        show 0 ≤ (x:ℤ)^2 by positivity,show 0 ≤ (x:ℤ) by positivity]
    exact_mod_cast (show (w:ℤ)^5+z^5 < ((x:ℤ)+1)^5+y^5 by
      linarith [show 0 ≤ (y:ℤ)^3 by positivity])
  apply Nat.findGreatest_eq_iff.mpr
  refine ⟨hxx,fun _ => by omega,?_⟩
  intro i hi _ h
  have := Nat.pow_le_pow_left (show x+1 ≤ i by omega) 5
  omega

lemma extract {m n r s : ℕ} (hn : 4 ≤ n) (hs : 4 ≤ s) (hr : s ≤ r)
    (hm : r < m) (hbig : m > 25000)
    (he : m.choose 5 + n.choose 5 = r.choose 5 + s.choose 5) :
    ∃ g x w z y : ℕ, 1 ≤ g ∧ 1 ≤ y ∧ y < z ∧ z ≤ w ∧ w < x ∧
      2 ≤ g*y ∧ 24998 < g*x ∧ Nat.gcd (Nat.gcd x w) (Nat.gcd z y) = 1 ∧
      (g*x+2).choose 5 + (g*y+2).choose 5 = (g*w+2).choose 5 + (g*z+2).choose 5 := by
  have hns : n < s := by
    by_contra! h
    have := Nat.choose_le_choose 5 h
    have := choose_inc (by omega) hm
    omega
  let g := Nat.gcd (Nat.gcd (m-2) (r-2)) (Nat.gcd (s-2) (n-2))
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ (by omega))
  have hl : g ∣ Nat.gcd (m-2) (r-2) := Nat.gcd_dvd_left _ _
  have hu : g ∣ Nat.gcd (s-2) (n-2) := Nat.gcd_dvd_right _ _
  obtain ⟨x,hx⟩ := hl.trans (Nat.gcd_dvd_left _ _)
  obtain ⟨w,hw⟩ := hl.trans (Nat.gcd_dvd_right _ _)
  obtain ⟨z,hz⟩ := hu.trans (Nat.gcd_dvd_left _ _)
  obtain ⟨y,hy⟩ := hu.trans (Nat.gcd_dvd_right _ _)
  have hh : Nat.gcd (Nat.gcd (m-2) (r-2)) (Nat.gcd (s-2) (n-2)) = g := rfl
  rw [hx,hw,hz,hy,Nat.gcd_mul_left,Nat.gcd_mul_left,Nat.gcd_mul_left] at hh
  have hp := Nat.mul_left_cancel hg (hh.trans (mul_one g).symm)
  have hy1 : 1 ≤ y := by
    by_contra! h
    rw [show y = 0 by omega,mul_zero] at hy
    omega
  refine ⟨g,x,w,z,y,hg,hy1,?_,?_,?_,by omega,by omega,hp,?_⟩
  · exact lt_of_mul_lt_mul_left (show g*y < g*z by omega) (by omega)
  · exact le_of_mul_le_mul_left (show g*z ≤ g*w by omega) hg
  · exact lt_of_mul_lt_mul_left (show g*w < g*x by omega) (by omega)
  · rwa [show g*x+2 = m by omega,show g*y+2 = n by omega,
      show g*w+2 = r by omega,show g*z+2 = s by omega]

lemma detect {m n r s : ℕ} (hn : 4 ≤ n) (hs : 4 ≤ s) (hr : s ≤ r)
    (hm : r < m) (hbig : m > 25000)
    (he : m.choose 5 + n.choose 5 = r.choose 5 + s.choose 5) :
    ∃ w z y, (let x := (Nat.findGreatest (fun i => i^5 ≤ w^5+z^5-y^5) (2*w))
  let A := (w:ℤ)+z-x-y
  let B := (w:ℤ)^3+z^3-x^3-y^3
  let C := (w:ℤ)^5+z^5-x^5-y^5
  let k := 5*B.toNat / C.toNat
  1 ≤ y ∧ y < z ∧ z ≤ w ∧ w < x ∧ Nat.gcd (Nat.gcd x w) (Nat.gcd z y) = 1 ∧
  0 < A ∧ 2*A < B ∧ 0 < C ∧ IsSquare k ∧ k ∣ 4*A.toNat ∧
  4 ≤ k*y^2 ∧ 24998^2 < k*x^2 ∧ (k:ℤ)^2*C + 4*A = 5*(k:ℤ)*B) := by
  obtain ⟨g,x,w,z,y,hg,hy,hz,hw,hx,hgy,hgx,hp,h⟩ := extract hn hs hr hm hbig he
  let A := (w:ℤ)+z-x-y
  let B := (w:ℤ)^3+z^3-x^3-y^3
  let C := (w:ℤ)^5+z^5-x^5-y^5
  obtain ⟨ha,hb,heq⟩ := defects hg hy hz hw hx hgy h
  have ht : 1 ≤ (g:ℤ)^2 := by exact_mod_cast Nat.one_le_pow 2 g hg
  obtain ⟨hc,hd,hlo,hhi⟩ := recover (C:=C) ht ha hb (by
    rw [← pow_add];exact heq)
  have hh := top_eq hy hw hx hc ((le_mul_of_one_le_left hc.le ht).trans hlo)
  have bc : (B.toNat:ℤ) = B := Int.toNat_of_nonneg (by dsimp [B];omega)
  have cc : (C.toNat:ℤ) = C := Int.toNat_of_nonneg hc.le
  have ac : (A.toNat:ℤ) = A := Int.toNat_of_nonneg (by dsimp [A];omega)
  have hk : 5*B.toNat / C.toNat = g^2 := by
    apply Nat.div_eq_of_lt_le
    · zify
      rwa [cc,bc]
    · zify
      rwa [cc,bc]
  refine ⟨w,z,y,?_⟩
  rw [hh]
  dsimp [B,C] at hk
  simp only [hk]
  refine ⟨hy,hz,hw,hx,hp,ha,hb,hc,⟨g,pow_two g⟩,?_,?_,?_,?_⟩
  · change g^2 ∣ 4*A.toNat
    zify
    rwa [ac]
  · rw [← mul_pow]
    exact Nat.pow_le_pow_left hgy 2
  · rw [← mul_pow]
    exact Nat.pow_lt_pow_left hgx (by decide)
  · push_cast
    rw [← pow_mul]
    exact heq

/-- Reconstruct an actual collision from every passing triple. -/
lemma reconstruct {w z y : ℕ} (h : (let x := (Nat.findGreatest (fun i => i^5 ≤ w^5+z^5-y^5) (2*w))
  let A := (w:ℤ)+z-x-y
  let B := (w:ℤ)^3+z^3-x^3-y^3
  let C := (w:ℤ)^5+z^5-x^5-y^5
  let k := 5*B.toNat / C.toNat
  1 ≤ y ∧ y < z ∧ z ≤ w ∧ w < x ∧ Nat.gcd (Nat.gcd x w) (Nat.gcd z y) = 1 ∧
  0 < A ∧ 2*A < B ∧ 0 < C ∧ IsSquare k ∧ k ∣ 4*A.toNat ∧
  4 ≤ k*y^2 ∧ 24998^2 < k*x^2 ∧ (k:ℤ)^2*C + 4*A = 5*(k:ℤ)*B)) :
    ¬ (type_of% @OMA.S_oeis_a010331.main) := by
  intro hall
  let x := (Nat.findGreatest (fun i => i^5 ≤ w^5+z^5-y^5) (2*w))
  obtain ⟨hy,hz,hw,hx,_,_,_,_,⟨g,hk⟩,_,hgy,hgx,he⟩ := h
  rw [hk,← pow_two,← mul_pow] at hgy hgx
  have hy' : 2 ≤ g*y := by
    by_contra! ht
    exact (Nat.pow_lt_pow_left ht (show 2 ≠ 0 by decide)).not_ge hgy
  have hx' : 24998 < g*x := by
    by_contra! ht
    exact hgx.not_ge (Nat.pow_le_pow_left ht 2)
  have hg : 0 < g := Nat.pos_of_mul_pos_right (by omega : 0 < g*y)
  have hz' := Nat.mul_lt_mul_of_pos_left hz hg
  have hw' := Nat.mul_le_mul_left g hw
  have hm : g*w < g*x := Nat.mul_lt_mul_of_pos_left hx hg
  apply hall (g*x+2) (g*y+2) (g*w+2) (g*z+2) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by simp;omega)
  rw [hk] at he
  push_cast at he
  apply Nat.cast_injective (R:=ℤ)
  push_cast
  apply mul_left_cancel₀ (show (120:ℤ) ≠ 0 by decide)
  rw [mul_add,mul_add,quintic (by omega : 2 ≤ g*x),quintic hy',
      quintic (by omega : 2 ≤ g*w),quintic (by omega : 2 ≤ g*z)]
  dsimp [x]
  linear_combination -(g:ℤ)*he

def H1 : Prop := ∀ w y : ℕ, ¬ (let x := (Nat.findGreatest (fun i => i^5 ≤ w^5+w^5-y^5) (2*w))
  let A := (w:ℤ)+w-x-y
  let B := (w:ℤ)^3+w^3-x^3-y^3
  let C := (w:ℤ)^5+w^5-x^5-y^5
  let k := 5*B.toNat / C.toNat
  1 ≤ y ∧ y < w ∧ w ≤ w ∧ w < x ∧ Nat.gcd (Nat.gcd x w) (Nat.gcd w y) = 1 ∧
  0 < A ∧ 2*A < B ∧ 0 < C ∧ IsSquare k ∧ k ∣ 4*A.toNat ∧
  4 ≤ k*y^2 ∧ 24998^2 < k*x^2 ∧ (k:ℤ)^2*C + 4*A = 5*(k:ℤ)*B)

def H2 : Prop := ∀ w z y : ℕ, z < w → ¬ (let x := (Nat.findGreatest (fun i => i^5 ≤ w^5+z^5-y^5) (2*w))
  let A := (w:ℤ)+z-x-y
  let B := (w:ℤ)^3+z^3-x^3-y^3
  let C := (w:ℤ)^5+z^5-x^5-y^5
  let k := 5*B.toNat / C.toNat
  1 ≤ y ∧ y < z ∧ z ≤ w ∧ w < x ∧ Nat.gcd (Nat.gcd x w) (Nat.gcd z y) = 1 ∧
  0 < A ∧ 2*A < B ∧ 0 < C ∧ IsSquare k ∧ k ∣ 4*A.toNat ∧
  4 ≤ k*y^2 ∧ 24998^2 < k*x^2 ∧ (k:ℤ)^2*C + 4*A = 5*(k:ℤ)*B)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a010331.main := by
  intro h1 h2 m n r s hn hnm hs hr hbig hne he
  have hnone : ¬ ∃ w z y, (let x := (Nat.findGreatest (fun i => i^5 ≤ w^5+z^5-y^5) (2*w))
  let A := (w:ℤ)+z-x-y
  let B := (w:ℤ)^3+z^3-x^3-y^3
  let C := (w:ℤ)^5+z^5-x^5-y^5
  let k := 5*B.toNat / C.toNat
  1 ≤ y ∧ y < z ∧ z ≤ w ∧ w < x ∧ Nat.gcd (Nat.gcd x w) (Nat.gcd z y) = 1 ∧
  0 < A ∧ 2*A < B ∧ 0 < C ∧ IsSquare k ∧ k ∣ 4*A.toNat ∧
  4 ≤ k*y^2 ∧ 24998^2 < k*x^2 ∧ (k:ℤ)^2*C + 4*A = 5*(k:ℤ)*B) := by
    rintro ⟨w,z,y,h⟩
    rcases lt_or_eq_of_le h.2.2.1 with hl|rfl
    · exact h2 w z y hl h
    · exact h1 _ _ h
  rcases lt_trichotomy r m with h|h|h
  · exact hnone (detect hn hs hr h hbig he)
  · subst r
    rcases lt_trichotomy n s with h|h|h
    · have := choose_inc hn h
      omega
    · exact hne (by rw [h])
    · have := choose_inc hs h
      omega
  · exact hnone (detect hs hn hnm h (by omega) he.symm)
end OMA.R_oeis_a010331_R1
