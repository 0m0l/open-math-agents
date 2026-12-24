import OMAReductions.R_oeis_a262357_R1

/-! Squarefree cores and prime-square lifts for Sun's four-square count.
We use the fact that the quartic is homogeneous separately in (w,y)
and (x,z). Two signs of a binary norm composition produce distinct
tuples even when the original representation is unique.
-/
namespace OMA.R_oeis_a262357_R1_H2_R2

open OMA.S_oeis_a262357

-- uses note #1084595
private theorem bounded_tuples (n : ℕ) :
    Set.Finite {t : ℕ×ℕ×ℕ×ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2} := by
  let B := {j : ℕ | j<n+1}
  have finite : B.Finite := Set.finite_lt_nat _
  apply (finite.prod (finite.prod (finite.prod finite))).subset
  rintro ⟨w,x,y,z⟩ ⟨_,eq,_⟩
  change w<n+1 ∧ x<n+1 ∧ y<n+1 ∧ z<n+1
  have hw : w≤w^2 := Nat.le_self_pow (by decide : (2:ℕ)≠0) w
  have hx : x≤x^2 := Nat.le_self_pow (by decide : (2:ℕ)≠0) x
  have hy : y≤y^2 := Nat.le_self_pow (by decide : (2:ℕ)≠0) y
  have hz : z≤z^2 := Nat.le_self_pow (by decide : (2:ℕ)≠0) z
  change w^2+x^2+y^2+z^2=n at eq
  omega

private theorem positive_of_rep {n w x y z : ℕ} (rep : P n w x y z) : 0<a n :=
  (Set.ncard_pos (bounded_tuples n)).mpr ⟨(w,x,y,z), rep⟩

/-- Two nonzero square summands always give at least two different ordered tuples. -/
theorem two_squares (u v : ℕ) (hu : 0<u) (hv : 0<v) : 1<a (u^2+v^2) := by
  apply (Set.one_lt_ncard (bounded_tuples _)).mpr
  refine ⟨(u,v,0,0),?_,(u,0,v,0),?_,?_⟩
  · change P _ u v 0 0
    refine ⟨hu,by simp,u*v,by ring⟩
  · change P _ u 0 v 0
    refine ⟨hu,by simp,0,by ring⟩
  · intro eq
    have h := congrArg (fun t : ℕ×ℕ×ℕ×ℕ => t.2.1) eq
    change v=0 at h
    omega

private theorem scale {n w x y z : ℕ} (h : P n w x y z) {d : ℕ} (hd : 0 < d) :
    P (d^2*n) (d*w) (d*x) (d*y) (d*z) := by
  obtain ⟨hw, hn, r, hr⟩ := h
  refine ⟨Nat.mul_pos hd hw, ?_, d^2*r, ?_⟩
  · rw [← hn]; ring
  · calc
      _ = d^4*(w^2*x^2+5*x^2*y^2+80*y^2*z^2+20*z^2*w^2) := by ring
      _ = _ := by rw [hr]; ring

private theorem lift_two {m d : ℕ} (hd : 0 < d) (h : 1 < a m) :
    1 < a (d^2*m) := by
  obtain ⟨⟨w,x,y,z⟩,ht,⟨u,v,r,s⟩,hv,hne⟩ := (Set.one_lt_ncard (bounded_tuples m)).mp h
  change P m w x y z at ht
  change P m u v r s at hv
  apply (Set.one_lt_ncard (bounded_tuples _)).mpr
  refine ⟨(d*w,d*x,d*y,d*z),scale ht hd,(d*u,d*v,d*r,d*s),scale hv hd,?_⟩
  intro eq
  simp only [Prod.mk.injEq] at eq
  exact hne (by simp only [Prod.mk.injEq]; exact
    ⟨Nat.eq_of_mul_eq_mul_left hd eq.1,Nat.eq_of_mul_eq_mul_left hd eq.2.1,
     Nat.eq_of_mul_eq_mul_left hd eq.2.2.1,Nat.eq_of_mul_eq_mul_left hd eq.2.2.2⟩)

private theorem family {w x y z A B : ℕ} (ha : w^2+y^2=A) (hb : x^2+z^2=B)
    (h : P (A+B) w x y z) {i : ℕ} (hi : 0 < i) (j : ℕ) :
    P (A*i^2+B*j^2) (i*w) (j*x) (i*y) (j*z) := by
  obtain ⟨hw,_,r,hr⟩ := h
  refine ⟨Nat.mul_pos hi hw, ?_, i*j*r, ?_⟩
  · rw [← ha, ← hb]; ring
  · calc
      _ = (i*j)^2*(w^2*x^2+5*x^2*y^2+80*y^2*z^2+20*z^2*w^2) := by ring
      _ = _ := by rw [hr]; ring

private theorem dist_sq (r s : ℕ) :
    (Nat.dist r s)^2 + 2*r*s = r^2+s^2 := by
  rcases le_total r s with h|h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.dist_eq_sub_of_le (by omega), Nat.add_sub_cancel_left]; ring
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.dist_eq_sub_of_le_right (by omega), Nat.add_sub_cancel_left]; ring

private theorem compose (A B e f u v : ℕ) :
    A*(e*u+B*f*v)^2+B*(Nat.dist (f*u) (A*e*v))^2 =
       (u^2+(A*B)*v^2)*(A*e^2+B*f^2) ∧
    A*(Nat.dist (e*u) (B*f*v))^2+B*(f*u+A*e*v)^2 =
       (u^2+(A*B)*v^2)*(A*e^2+B*f^2) := by
  constructor
  · apply Nat.add_right_cancel (m := B*(2*(f*u)*(A*e*v)))
    rw [add_assoc, ← mul_add, dist_sq]; ring
  · apply Nat.add_left_cancel (n := A*(2*(e*u)*(B*f*v)))
    rw [← add_assoc, add_comm (A*_), ← mul_add, dist_sq]; ring
private theorem spin {m D w x y z A B e f : ℕ}
    (ha : w^2+y^2=A) (hb : x^2+z^2=B) (h : P (A+B) w x y z)
    (he : Odd e) (hf : 0 < f) (hb0 : 0 < B)
    (hm : A*e^2+B*f^2=m) (hD : A*B=D) :
    0 < a m ∧ ∀ p u v : ℕ, p^2 = (2*u+1)^2+D*(2*(v+1))^2 → 1 < a (p^2*m) := by
  have he0 : 0 < e := by obtain ⟨k,hk⟩ := he; omega
  constructor
  · rw [← hm]
    exact positive_of_rep (family ha hb h he0 f)
  intro p u v hp
  let r := 2*u+1
  let s := 2*(v+1)
  have hr : 0 < r := by unfold r; omega
  have hs : 0 < s := by unfold s; omega
  have h1 : 0 < e*r := Nat.mul_pos he0 hr
  have h2 : 0 < B*f*s := Nat.mul_pos (Nat.mul_pos hb0 hf) hs
  have h3 : 0 < Nat.dist (e*r) (B*f*s) := by
    apply Nat.dist_pos_of_ne
    obtain ⟨k,hk⟩ := he.mul (show Odd r from ⟨u,rfl⟩)
    have hz : B*f*s = 2*(B*f*(v+1)) := by unfold s; ring
    omega
  obtain ⟨eq₁,eq₂⟩ := compose A B e f r s
  have hq : r^2+A*B*s^2=p^2 := by rw [hD]; exact hp.symm
  rw [hq, hm] at eq₁ eq₂
  have t₁ := family ha hb h (Nat.add_pos_left h1 (B*f*s)) (Nat.dist (f*r) (A*e*s))
  have t₂ := family ha hb h h3 (f*r+A*e*s)
  rw [eq₁] at t₁
  rw [eq₂] at t₂
  apply (Set.one_lt_ncard (bounded_tuples _)).mpr
  refine ⟨((e*r+B*f*s)*w,_,_,_),t₁,((Nat.dist (e*r) (B*f*s))*w,_,_,_),t₂,?_⟩
  intro eq
  have first : (e*r+B*f*s)*w=Nat.dist (e*r) (B*f*s)*w := congrArg Prod.fst eq
  have := Nat.eq_of_mul_eq_mul_right h.1 first
  unfold Nat.dist at this
  omega

/-- The coefficient D is the product of the two primitive pair norms.
The initial tuples are the examples in https://oeis.org/A262357. -/
private theorem seeds {m : ℕ} (hm : m ∈ ({1,3,11,43,547,763,1739,6783} : Finset ℕ)) :
    ∃ D : ℕ, (m,D) ∈ ({(1,1),(3,2),(11,2),(43,2),(547,2),(763,34),
        (1739,83210),(6783,3782210)} : Finset (ℕ × ℕ)) ∧
      0 < a m ∧ ∀ p u v : ℕ, p^2 = (2*u+1)^2+D*(2*(v+1))^2 → 1 < a (p^2*m) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨1, by decide, positive_of_rep (w:=1) (x:=0) (y:=0) (z:=0)
      ⟨by decide,by decide,0,by decide⟩, ?_⟩
    intro p u v hp
    rw [mul_one, hp, one_mul]
    exact two_squares _ _ (by omega) (by omega)
  · refine ⟨2, by decide, ?_⟩
    exact spin (w:=1) (x:=0) (y:=1) (z:=1) (A:=2) (B:=1) (e:=1) (f:=1)
      (by decide) (by decide) ⟨by decide,by decide,10,by decide⟩
      ⟨0,by decide⟩ (by decide) (by decide) (by decide) (by decide)
  · refine ⟨2, by decide, ?_⟩
    exact spin (w:=1) (x:=0) (y:=1) (z:=1) (A:=2) (B:=1) (e:=1) (f:=3)
      (by decide) (by decide) ⟨by decide,by decide,10,by decide⟩
      ⟨0,by decide⟩ (by decide) (by decide) (by decide) (by decide)
  · refine ⟨2, by decide, ?_⟩
    exact spin (w:=1) (x:=0) (y:=1) (z:=1) (A:=2) (B:=1) (e:=3) (f:=5)
      (by decide) (by decide) ⟨by decide,by decide,10,by decide⟩
      ⟨1,by decide⟩ (by decide) (by decide) (by decide) (by decide)
  · refine ⟨2, by decide, ?_⟩
    exact spin (w:=1) (x:=0) (y:=1) (z:=1) (A:=2) (B:=1) (e:=3) (f:=23)
      (by decide) (by decide) ⟨by decide,by decide,10,by decide⟩
      ⟨1,by decide⟩ (by decide) (by decide) (by decide) (by decide)
  · refine ⟨34, by decide, ?_⟩
    exact spin (w:=1) (x:=4) (y:=1) (z:=1) (A:=2) (B:=17) (e:=13) (f:=5)
      (by decide) (by decide) ⟨by decide,by decide,14,by decide⟩
      ⟨6,by decide⟩ (by decide) (by decide) (by decide) (by decide)
  · refine ⟨83210, by decide, ?_⟩
    exact spin (w:=5) (x:=16) (y:=9) (z:=23) (A:=106) (B:=785) (e:=3) (f:=1)
      (by decide) (by decide) ⟨by decide,by decide,1950,by decide⟩
      ⟨1,by decide⟩ (by decide) (by decide) (by decide) (by decide)
  · refine ⟨3782210, by decide, ?_⟩
    exact spin (w:=17) (x:=73) (y:=18) (z:=29) (A:=613) (B:=6170) (e:=1) (f:=1)
      (by decide) (by decide) ⟨by decide,by decide,6069,by decide⟩
      ⟨0,by decide⟩ (by decide) (by decide) (by decide) (by decide)

private theorem primitive_pair {m p : ℕ} (hm : 0 < a m) (hp : 0 < p)
    (h : ∃ w x y z : ℕ, P (p^2*m) w x y z ∧ ¬ (p ∣ w ∧ p ∣ x ∧ p ∣ y ∧ p ∣ z)) :
    1 < a (p^2*m) := by
  obtain ⟨⟨w,x,y,z⟩, ht⟩ := (Set.ncard_pos (bounded_tuples m)).mp hm
  change P m w x y z at ht
  obtain ⟨i,j,k,l,t,nd⟩ := h
  apply (Set.one_lt_ncard (bounded_tuples _)).mpr
  refine ⟨(p*w,p*x,p*y,p*z),scale ht hp,(i,j,k,l),t,?_⟩
  intro eq
  simp only [Prod.mk.injEq] at eq
  rcases eq with ⟨rfl,rfl,rfl,rfl⟩
  exact nd ⟨dvd_mul_right _ _,dvd_mul_right _ _,dvd_mul_right _ _,dvd_mul_right _ _⟩

/- The 112 witnesses below were found by joining complementary pairs
of squares. The kernel checks their norms, quartics and divisibility. -/
set_option maxHeartbeats 2000000 in
private theorem small_lift {m p : ℕ} (hm : m ∈ ({1,3,11,43,547,763,1739,6783} : Finset ℕ))
    (hp : p.Prime) (hne : p ≠ 2) (hle : p ≤ 47) :
    ∃ w x y z : ℕ, P (p^2*m) w x y z ∧ ¬ (p ∣ w ∧ p ∣ x ∧ p ∣ y ∧ p ∣ z) := by
  have enum : ∀ i : Fin 48, i.val.Prime → i.val ≠ 2 →
      i.val=3 ∨ i.val=5 ∨ i.val=7 ∨ i.val=11 ∨ i.val=13 ∨ i.val=17 ∨ i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 ∨ i.val=47 := by decide
  have hp' := enum ⟨p, by omega⟩ hp hne
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hp' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  -- m = 1
  · exact ⟨2,1,0,2,⟨by decide,by decide,18,by decide⟩,by decide⟩
  · exact ⟨2,4,1,2,⟨by decide,by decide,28,by decide⟩,by decide⟩
  · exact ⟨2,3,0,6,⟨by decide,by decide,54,by decide⟩,by decide⟩
  · exact ⟨4,4,8,5,⟨by decide,by decide,376,by decide⟩,by decide⟩
  · exact ⟨1,8,2,10,⟨by decide,by decide,188,by decide⟩,by decide⟩
  · exact ⟨2,14,5,8,⟨by decide,by decide,398,by decide⟩,by decide⟩
  · exact ⟨3,12,12,8,⟨by decide,by decide,924,by decide⟩,by decide⟩
  · exact ⟨6,22,3,0,⟨by decide,by decide,198,by decide⟩,by decide⟩
  · exact ⟨1,8,26,10,⟨by decide,by decide,2372,by decide⟩,by decide⟩
  · exact ⟨8,8,7,28,⟨by decide,by decide,2024,by decide⟩,by decide⟩
  · exact ⟨8,26,2,25,⟨by decide,by decide,1028,by decide⟩,by decide⟩
  · exact ⟨3,24,30,14,⟨by decide,by decide,4092,by decide⟩,by decide⟩
  · exact ⟨4,17,38,10,⟨by decide,by decide,3698,by decide⟩,by decide⟩
  · exact ⟨2,21,0,42,⟨by decide,by decide,378,by decide⟩,by decide⟩
  -- m = 3
  · exact ⟨1,0,1,5,⟨by decide,by decide,50,by decide⟩,by decide⟩
  · exact ⟨3,8,1,1,⟨by decide,by decide,34,by decide⟩,by decide⟩
  · exact ⟨3,4,1,11,⟨by decide,by decide,178,by decide⟩,by decide⟩
  · exact ⟨1,0,1,19,⟨by decide,by decide,190,by decide⟩,by decide⟩
  · exact ⟨1,20,9,5,⟨by decide,by decide,570,by decide⟩,by decide⟩
  · exact ⟨11,0,11,25,⟨by decide,by decide,2750,by decide⟩,by decide⟩
  · exact ⟨3,32,7,1,⟨by decide,by decide,514,by decide⟩,by decide⟩
  · exact ⟨1,0,19,35,⟨by decide,by decide,5950,by decide⟩,by decide⟩
  · exact ⟨7,24,7,43,⟨by decide,by decide,3038,by decide⟩,by decide⟩
  · exact ⟨3,52,1,13,⟨by decide,by decide,286,by decide⟩,by decide⟩
  · exact ⟨3,56,1,31,⟨by decide,by decide,542,by decide⟩,by decide⟩
  · exact ⟨1,0,1,71,⟨by decide,by decide,710,by decide⟩,by decide⟩
  · exact ⟨1,56,3,49,⟨by decide,by decide,1386,by decide⟩,by decide⟩
  · exact ⟨1,52,49,39,⟨by decide,by decide,18018,by decide⟩,by decide⟩
  -- m = 11
  · exact ⟨1,8,5,3,⟨by decide,by decide,162,by decide⟩,by decide⟩
  · exact ⟨5,4,15,3,⟨by decide,by decide,430,by decide⟩,by decide⟩
  · exact ⟨3,8,21,5,⟨by decide,by decide,1014,by decide⟩,by decide⟩
  · exact ⟨1,36,5,3,⟨by decide,by decide,426,by decide⟩,by decide⟩
  · exact ⟨9,16,39,1,⟨by decide,by decide,1446,by decide⟩,by decide⟩
  · exact ⟨3,56,3,5,⟨by decide,by decide,438,by decide⟩,by decide⟩
  · exact ⟨1,0,1,63,⟨by decide,by decide,630,by decide⟩,by decide⟩
  · exact ⟨5,72,13,21,⟨by decide,by decide,3270,by decide⟩,by decide⟩
  · exact ⟨1,96,5,3,⟨by decide,by decide,1086,by decide⟩,by decide⟩
  · exact ⟨5,0,95,39,⟨by decide,by decide,33150,by decide⟩,by decide⟩
  · exact ⟨13,120,7,21,⟨by decide,by decide,3030,by decide⟩,by decide⟩
  · exact ⟨1,16,3,135,⟨by decide,by decide,3674,by decide⟩,by decide⟩
  · exact ⟨5,132,17,51,⟨by decide,by decide,9330,by decide⟩,by decide⟩
  · exact ⟨7,0,133,81,⟨by decide,by decide,96390,by decide⟩,by decide⟩
  -- m = 43
  · exact ⟨1,0,19,5,⟨by decide,by decide,850,by decide⟩,by decide⟩
  · exact ⟨3,24,7,21,⟨by decide,by decide,1398,by decide⟩,by decide⟩
  · exact ⟨3,44,9,9,⟨by decide,by decide,1158,by decide⟩,by decide⟩
  · exact ⟨5,28,65,13,⟨by decide,by decide,8590,by decide⟩,by decide⟩
  · exact ⟨1,64,47,31,⟨by decide,by decide,14666,by decide⟩,by decide⟩
  · exact ⟨3,104,9,39,⟨by decide,by decide,3822,by decide⟩,by decide⟩
  · exact ⟨3,68,99,33,⟨by decide,by decide,32874,by decide⟩,by decide⟩
  · exact ⟨7,60,63,123,⟨by decide,by decide,69930,by decide⟩,by decide⟩
  · exact ⟨17,96,153,57,⟨by decide,by decide,84762,by decide⟩,by decide⟩
  · exact ⟨1,152,23,133,⟨by decide,by decide,28462,by decide⟩,by decide⟩
  · exact ⟨13,48,237,15,⟨by decide,by decide,40734,by decide⟩,by decide⟩
  · exact ⟨7,228,45,135,⟨by decide,by decide,59154,by decide⟩,by decide⟩
  · exact ⟨1,264,3,99,⟨by decide,by decide,3234,by decide⟩,by decide⟩
  · exact ⟨5,56,35,301,⟨by decide,by decide,94570,by decide⟩,by decide⟩
  -- m = 547
  · exact ⟨3,68,1,17,⟨by decide,by decide,374,by decide⟩,by decide⟩
  · exact ⟨1,116,7,13,⟨by decide,by decide,1994,by decide⟩,by decide⟩
  · exact ⟨1,120,9,111,⟨by decide,by decide,9270,by decide⟩,by decide⟩
  · exact ⟨19,88,31,239,⟨by decide,by decide,69598,by decide⟩,by decide⟩
  · exact ⟨7,100,287,5,⟨by decide,by decide,65450,by decide⟩,by decide⟩
  · exact ⟨13,368,17,149,⟨by decide,by decide,28406,by decide⟩,by decide⟩
  · exact ⟨21,400,99,165,⟨by decide,by decide,171750,by decide⟩,by decide⟩
  · exact ⟨13,188,113,491,⟨by decide,by decide,499346,by decide⟩,by decide⟩
  · exact ⟨131,200,221,595,⟨by decide,by decide,1230950,by decide⟩,by decide⟩
  · exact ⟨5,596,385,149,⟨by decide,by decide,725630,by decide⟩,by decide⟩
  · exact ⟨41,856,101,65,⟨by decide,by decide,205414,by decide⟩,by decide⟩
  · exact ⟨11,436,847,109,⟨by decide,by decide,1167826,by decide⟩,by decide⟩
  · exact ⟨9,0,171,991,⟨by decide,by decide,1516230,by decide⟩,by decide⟩
  · exact ⟨39,0,741,811,⟨by decide,by decide,5376930,by decide⟩,by decide⟩
  -- m = 763
  · exact ⟨3,80,13,17,⟨by decide,by decide,3070,by decide⟩,by decide⟩
  · exact ⟨11,132,33,21,⟨by decide,by decide,11682,by decide⟩,by decide⟩
  · exact ⟨3,60,183,17,⟨by decide,by decide,37110,by decide⟩,by decide⟩
  · exact ⟨3,300,33,35,⟨by decide,by decide,24450,by decide⟩,by decide⟩
  · exact ⟨9,200,279,105,⟨by decide,by decide,290250,by decide⟩,by decide⟩
  · exact ⟨123,120,93,427,⟨by decide,by decide,426810,by decide⟩,by decide⟩
  · exact ⟨11,476,211,65,⟨by decide,by decide,255974,by decide⟩,by decide⟩
  · exact ⟨33,624,29,111,⟨by decide,by decide,56202,by decide⟩,by decide⟩
  · exact ⟨7,620,503,65,⟨by decide,by decide,756190,by decide⟩,by decide⟩
  · exact ⟨1,536,661,95,⟨by decide,by decide,971126,by decide⟩,by decide⟩
  · exact ⟨13,988,85,247,⟨by decide,by decide,266266,by decide⟩,by decide⟩
  · exact ⟨19,500,119,1009,⟨by decide,by decide,1085590,by decide⟩,by decide⟩
  · exact ⟨7,40,1187,13,⟨by decide,by decide,174130,by decide⟩,by decide⟩
  · exact ⟨3,0,57,1297,⟨by decide,by decide,661470,by decide⟩,by decide⟩
  -- m = 1739
  · exact ⟨15,76,25,95,⟨by decide,by decide,22610,by decide⟩,by decide⟩
  · exact ⟨1,180,7,105,⟨by decide,by decide,7170,by decide⟩,by decide⟩
  · exact ⟨21,124,213,155,⟨by decide,by decide,301506,by decide⟩,by decide⟩
  · exact ⟨39,284,351,71,⟨by decide,by decide,315666,by decide⟩,by decide⟩
  · exact ⟨1,308,99,435,⟨by decide,by decide,391178,by decide⟩,by decide⟩
  · exact ⟨21,632,315,59,⟨by decide,by decide,475398,by decide⟩,by decide⟩
  · exact ⟨19,756,89,219,⟨by decide,by decide,231474,by decide⟩,by decide⟩
  · exact ⟨5,616,15,735,⟨by decide,by decide,102130,by decide⟩,by decide⟩
  · exact ⟨145,756,103,927,⟨by decide,by decide,1064430,by decide⟩,by decide⟩
  · exact ⟨85,720,535,927,⟨by decide,by decide,4532850,by decide⟩,by decide⟩
  · exact ⟨3,1144,861,575,⟨by decide,by decide,4945602,by decide⟩,by decide⟩
  · exact ⟨95,528,1615,165,⟨by decide,by decide,3053490,by decide⟩,by decide⟩
  · exact ⟨19,1760,171,297,⟨by decide,by decide,813010,by decide⟩,by decide⟩
  · exact ⟨71,0,149,1953,⟨by decide,by decide,2675610,by decide⟩,by decide⟩
  -- m = 6783
  · exact ⟨46,235,59,15,⟨by decide,by decide,33915,by decide⟩,by decide⟩
  · exact ⟨29,343,226,3,⟨by decide,by decide,173727,by decide⟩,by decide⟩
  · exact ⟨53,561,14,121,⟨by decide,by decide,47377,by decide⟩,by decide⟩
  · exact ⟨127,643,166,603,⟨by decide,by decide,991209,by decide⟩,by decide⟩
  · exact ⟨25,731,750,221,⟨by decide,by decide,1923975,by decide⟩,by decide⟩
  · exact ⟨1,1083,886,49,⟨by decide,by decide,2180447,by decide⟩,by decide⟩
  · exact ⟨142,343,325,1485,⟨by decide,by decide,4425831,by decide⟩,by decide⟩
  · exact ⟨74,1725,491,605,⟨by decide,by decide,3271475,by decide⟩,by decide⟩
  · exact ⟨23,537,26,2327,⟨by decide,by decide,592669,by decide⟩,by decide⟩
  · exact ⟨5,2553,10,23,⟨by decide,by decide,58535,by decide⟩,by decide⟩
  · exact ⟨58,363,13,3025,⟨by decide,by decide,860189,by decide⟩,by decide⟩
  · exact ⟨14,3375,89,59,⟨by decide,by decide,674965,by decide⟩,by decide⟩
  · exact ⟨111,1361,730,3185,⟨by decide,by decide,20974429,by decide⟩,by decide⟩
  · exact ⟨54,2459,941,2837,⟨by decide,by decide,24441901,by decide⟩,by decide⟩

/-- Only squarefree numbers outside the eight seeds need two representations.
Sums of two positive squares are automatic. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → Squarefree m →
  m ∉ ({1,3,11,43,547,763,1739,6783} : Finset ℕ) →
  (¬ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ m = u^2+v^2) → 1 < a m

/-- In each remaining family only a single odd prime square need be
treated, with p > 47. One tuple not obtained by scaling suffices, and a binary norm
representation of the prime square already gives two tuples. -/
def H2 : Prop := ∀ m D : ℕ, (m,D) ∈ ({(1,1),(3,2),(11,2),(43,2),(547,2),(763,34),
        (1739,83210),(6783,3782210)} : Finset (ℕ × ℕ)) →
  ∀ p : ℕ, p.Prime → 47 < p →
  (¬ ∃ u v : ℕ, p^2 = (2*u+1)^2+D*(2*(v+1))^2) →
  ∃ w x y z : ℕ, P (p^2*m) w x y z ∧ ¬ (p ∣ w ∧ p ∣ x ∧ p ∣ y ∧ p ∣ z)

theorem main : H1 → H2 → OMA.R_oeis_a262357_R1.H2 := by
  intro h1 h2 n hn
  obtain ⟨m,d,hm,hd,he,hf⟩ := Nat.sq_mul_squarefree_of_pos (show 0 < n by omega)
  rw [← he]
  by_cases hmem : m ∈ ({1,3,11,43,547,763,1739,6783} : Finset ℕ)
  · obtain ⟨D,hD,hpos,hspin⟩ := seeds hmem
    by_cases hx : ∃ p : ℕ, p.Prime ∧ p ∣ d ∧ p ≠ 2
    · obtain ⟨p,hp,hpd,hodd⟩ := hx
      have htwo : 1 < a (p^2*m) := by
        by_cases hc : ∃ u v : ℕ, p^2 = (2*u+1)^2+D*(2*(v+1))^2
        · obtain ⟨u,v,hc⟩ := hc
          exact hspin p u v hc
        · apply primitive_pair hpos hp.pos
          rcases le_or_gt p 47 with hle | hgt
          · exact small_lift hmem hp hodd hle
          · exact h2 m D hD p hp hgt hc
      obtain ⟨l,rfl⟩ := hpd
      have hl : 0 < l := Nat.pos_of_ne_zero (by intro h; simp [h] at hd)
      have hlift := lift_two hl htwo
      rw [show (p*l)^2*m=l^2*(p^2*m) by ring]
      exact ⟨by omega,fun h => by omega⟩
    · have e := Nat.eq_prime_pow_of_unique_prime_dvd (p:=2) hd.ne'
        (fun {p} hp hpd => Classical.byContradiction fun h => hx ⟨p,hp,hpd,h⟩)
      obtain ⟨⟨w,x,y,z⟩, ht⟩ := (Set.ncard_pos (bounded_tuples m)).mp hpos
      change P m w x y z at ht
      refine ⟨positive_of_rep (scale ht hd),fun _ => ⟨d.primeFactorsList.length,m,hmem,?_⟩⟩
      exact congrArg (fun k : ℕ => k*m)
        (calc d^2 = (2^d.primeFactorsList.length)^2 := congrArg (fun t : ℕ => t^2) e
              _ = (2^2)^d.primeFactorsList.length := by rw [← pow_mul, ← pow_mul, mul_comm]
              _ = 4^d.primeFactorsList.length := rfl)
  · have htwo : 1 < a m := by
      by_cases hs : ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ m = u^2+v^2
      · obtain ⟨u,v,hu,hv,eq⟩ := hs
        rw [eq]
        exact two_squares u v hu hv
      exact h1 m hm hf hmem hs
    have hlift := lift_two hd htwo
    exact ⟨by omega,fun h => by omega⟩

end OMA.R_oeis_a262357_R1_H2_R2

