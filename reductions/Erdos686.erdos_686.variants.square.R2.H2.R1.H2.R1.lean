import OMAReductions.R_Erdos686_erdos_686_variants_square_R2_H2_R1

-- Solver B. Exact bounds for integral powers and unbounded necessary lengths for odd squares.

namespace SolverB686
theorem choose_four_shift (x : ℕ) : 24*(x+4).choose 4 = (x+1)*(x+2)*(x+3)*(x+4) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (x+4) 4
  norm_num [Nat.descFactorial_succ,Nat.factorial] at h
  rw [show x+4-3=x+1 by omega,show x+4-2=x+2 by omega] at h
  rw [←h]; ring
theorem choose_three_shift (x : ℕ) : 6*(x+3).choose 3 = (x+1)*(x+2)*(x+3) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (x+3) 3
  norm_num [Nat.descFactorial_succ,Nat.factorial] at h
  rw [show x+3-2=x+1 by omega] at h
  rw [←h]; ring

theorem quartic_transform (n : ℕ) (hn : 4≤n) :
    ((n-1).choose 2).choose 2 = 3*n.choose 4 := by
  obtain ⟨x,rfl⟩ : ∃ x, n=x+4 := ⟨n-4,by omega⟩
  apply Nat.cast_injective (R:=ℚ)
  push_cast
  rw [Nat.cast_choose_two, Nat.cast_choose_two]
  have h := congrArg (fun j : ℕ => (j:ℚ)) (choose_four_shift x)
  push_cast at h
  push_cast
  linarith only [h]

theorem quartic_to_quadratic {s a b : ℕ} (ha : 4≤a) (hab : a+4≤b)
    (h : b.choose 4 = s^2*a.choose 4) :
    ∃ u v : ℕ, 2≤u ∧ u+2≤v ∧ v.choose 2 = s^2*u.choose 2 := by
  refine ⟨(a-1).choose 2,(b-1).choose 2,?_,?_,?_⟩
  · have m := Nat.choose_le_choose 2 (show 3≤a-1 by omega)
    change 3 ≤ _ at m
    omega
  · have m := Nat.choose_le_choose 2 (show (a-1)+1≤b-1 by omega)
    rw [Nat.choose_succ_succ' (a-1) 1,Nat.choose_one_right] at m
    change (a-1)+(a-1).choose 2 ≤ (b-1).choose 2 at m
    omega
  · rw [quartic_transform b (by omega),quartic_transform a ha,h]; ring

lemma cubic_mono {x y : ℤ} (hx : 1≤x) (hxy : x≤y) : x^3-x ≤ y^3-y := by
  have P : 0≤y^2+x*y+x^2-1 := by nlinarith [mul_nonneg (by omega : 0≤x) (by omega : 0≤y),sq_nonneg y,sq_nonneg (x-1)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) P]

theorem cube_gap {r x y : ℤ} (hr : 3≤r) (hx : 1≤x) (hy : 1≤y)
    (h : y^3-y = r^3*(x^3-x)) : y<r*x ∧ 3*x≤r := by
  have rx : 1≤r*x := by nlinarith [mul_nonneg (by omega : 0≤r-1) (by omega : 0≤x-1)]
  have alt : y<r*x := by
    by_contra! hn
    have H := cubic_mono rx hn
    have hr3 : r<r^3 := by nlinarith [mul_nonneg (by omega : 0≤r-1) (sq_nonneg r),sq_nonneg (r-1)]
    nlinarith only [H,h,mul_pos (sub_pos.mpr hr3) (by omega : 0<x)]
  have HH := cubic_mono hy (show y≤r*x-1 by omega)
  have coef : 3*r*x≤r^2+2 := by
    by_contra! hn
    nlinarith only [mul_pos (show 0<3*r*x-r^2-2 by omega) (show 0<r*x by omega),HH,h]
  refine ⟨alt,?_⟩
  by_contra! hn
  nlinarith only [mul_nonneg (show 0≤3*x-r-1 by omega) (show 0≤r by omega),coef,hr]

end SolverB686


namespace SolverB686
open Finset
/-- A prime at least the block length has just one place to collect its valuation. -/
theorem prime_power_interval {p E z : ℕ} (hp : Nat.Prime p) (hz : 1≤z) :
    ∀ k : ℕ, k≤p → p^E ∣ ∏ i ∈ range k, (z+1+i) → p^E≤z+k := by
  intro k
  induction k with
  | zero =>
    intro _ h
    simp only [range_zero,prod_empty] at h
    have := Nat.le_of_dvd (by decide : 0<1) h
    omega
  | succ k ih =>
    intro hk h
    rw [prod_range_succ] at h
    by_cases yes : p ∣ z+1+k
    · have cop : (p^E).Coprime (∏ i ∈ range k, (z+1+i)) := by
        apply Nat.Coprime.prod_right
        intro i hi
        apply Nat.Coprime.pow_left
        apply hp.coprime_iff_not_dvd.mpr
        intro div
        have ik := mem_range.mp hi
        have D := Nat.dvd_sub yes div
        have S := Nat.le_of_dvd (show 0 < (z+1+k)-(z+1+i) by omega) D
        omega
      have S := Nat.le_of_dvd (show 0<z+1+k by omega) (cop.dvd_of_dvd_mul_left h)
      omega
    · have cop := (hp.coprime_iff_not_dvd.mpr yes).pow_left E
      have S := ih (by omega) (cop.dvd_of_dvd_mul_right h)
      omega

theorem prime_power_row {s k a b p e : ℕ} (hp : p.Prime) (hpk : k≤p)
    (hb : k<b) (hd : p^e∣s) (h : b.choose k=s^2*a.choose k) : p^(2*e)≤b := by
  obtain ⟨z,rfl⟩ : ∃ z, b=z+k := ⟨b-k, by omega⟩
  apply prime_power_interval hp (by omega : 1≤z) k hpk
  rw [←Nat.ascFactorial_eq_prod_range,←Nat.add_descFactorial_eq_ascFactorial,
    Nat.descFactorial_eq_factorial_mul_choose,h]
  obtain ⟨v,rfl⟩ := hd
  refine ⟨k.factorial*v^2*a.choose k,?_⟩
  rw [Nat.mul_comm 2 e, pow_mul]; ring
end SolverB686


namespace SolverB686
theorem prime_cube_no_three {p e a b : ℕ} (hp : p.Prime) (hp3 : 3≤p) (he : 1≤e)
    (ha : 3≤a) (hb : 4≤b) :
    b.choose 3 ≠ ((p^e)^3)^2*a.choose 3 := by
  intro h
  obtain ⟨i,rfl⟩ : ∃ i, a=i+3 := ⟨a-3,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j, b=j+3 := ⟨b-3,by omega⟩
  let t := p^e
  have ht : 3≤t := by
    obtain ⟨v,hv⟩ : ∃v, e=v+1 := ⟨e-1,by omega⟩
    dsimp [t]; rw [hv,pow_succ]
    exact hp3.trans (Nat.le_mul_of_pos_left _ (pow_pos hp.pos _))
  have poly : (j+1)*(j+2)*(j+3) = ((t^3)^2)*((i+1)*(i+2)*(i+3)) := by
    rw [←choose_three_shift j,←choose_three_shift i,h]; dsimp [t]; ring
  have dv : p^(e*3) ∣ (p^e)^3 := by rw [pow_mul]
  have cap := prime_power_row (e:=e*3) hp hp3 (by omega : 3<j+3) dv h
  rw [show 2*(e*3)=e*6 by ring,pow_mul] at cap
  change t^6 ≤ j+3 at cap
  have poly' := congrArg (fun v : ℕ => (v:ℤ)) poly
  push_cast at poly'
  have hi : 1 ≤ (i:ℤ)+2 := by omega
  have hj : 1 ≤ (j:ℤ)+2 := by omega
  have ht' : 3≤(t:ℤ) := by exact_mod_cast ht
  let r : ℤ := (t:ℤ)^2
  have hr : 3≤r := by dsimp [r]; nlinarith [sq_nonneg ((t:ℤ)-3)]
  have eqn : ((j:ℤ)+2)^3-((j:ℤ)+2) = r^3*(((i:ℤ)+2)^3-((i:ℤ)+2)) := by
    dsimp [r]; linear_combination poly'
  obtain ⟨ylt, xle⟩ := cube_gap hr hi hj eqn
  have jcap : r^3 ≤ (j:ℤ)+3 := by
    have c : (t:ℤ)^6 ≤ (j:ℤ)+3 := by exact_mod_cast cap
    dsimp [r]; convert c using 1 <;> ring
  have rlarge : r^2 ≤ r^3 := by
    nlinarith only [mul_nonneg (sq_nonneg r) (show 0≤r-1 by omega)]
  nlinarith only [mul_nonneg (show 0≤r-3*((i:ℤ)+2) by omega) (show 0≤r by omega),rlarge,jcap,ylt,hj,hr]
end SolverB686


namespace SolverB686
lemma two_shift (i : ℕ) : 2*(i+2).choose 2=(i+1)*(i+2) := by
  have H := Nat.descFactorial_eq_factorial_mul_choose (i+2) 2
  norm_num [Nat.descFactorial_succ,Nat.factorial] at H
  exact H.symm

/-- Every prime power square multiplier is impossible at length two. -/
theorem prime_power_no_two {p e a b : ℕ} (hp : p.Prime) (he : 1≤e) (ha : 2≤a)
    (hb : a+2≤b) : b.choose 2 ≠ (p^e)^2*a.choose 2 := by
  intro eqn
  obtain ⟨i,rfl⟩ : ∃i,a=i+2 := ⟨a-2,by omega⟩
  obtain ⟨j,rfl⟩ : ∃j,b=j+2 := ⟨b-2,by omega⟩
  let s := p^e
  have hs : 2≤ s := by
    obtain ⟨v,hv⟩ : ∃v,e=v+1 := ⟨e-1,by omega⟩
    dsimp [s]; rw [hv,pow_succ]
    exact hp.two_le.trans (Nat.le_mul_of_pos_left _ (pow_pos hp.pos _))
  have cap := prime_power_row (e:=e) hp hp.two_le (by omega : 2<j+2) (dvd_refl (p^e)) eqn
  rw [Nat.mul_comm 2 e,pow_mul] at cap
  have H : (j+1)*(j+2)=s^2*((i+1)*(i+2)) := by
    rw [←two_shift j,←two_shift i,eqn]; dsimp [s]; ring
  let X : ℤ := 2*(i:ℤ)+3
  let Y : ℤ := 2*(j:ℤ)+3
  have h := congrArg (fun q : ℕ => (q:ℤ)) H
  push_cast at h
  have diff : ((s:ℤ)*X)^2-Y^2=(s:ℤ)^2-1 := by
    dsimp [X,Y]; linear_combination -4*h
  have ss : 2≤(s:ℤ) := by exact_mod_cast hs
  have Xp : 1≤X := by dsimp [X]; omega
  have Yp : 1≤Y := by dsimp [Y]; omega
  have sx : 0≤(s:ℤ)*X := mul_nonneg (by omega) (by omega)
  have lt : Y<(s:ℤ)*X := by
    by_contra! hn
    have neg := mul_nonneg (show 0≤Y-(s:ℤ)*X by omega) (show 0≤Y+(s:ℤ)*X by omega)
    nlinarith only [neg,diff,ss,sq_nonneg ((s:ℤ)-1)]
  have P := mul_nonneg (show 0≤(s:ℤ)*X-Y-1 by omega) (show 0≤(s:ℤ)*X+Y by omega)
  have cc : (s:ℤ)^2 ≤ (j:ℤ)+2 := by exact_mod_cast cap
  dsimp [Y] at *
  nlinarith only [P,diff,cc,sx]
end SolverB686


namespace SolverB686
private def cubic (s : ℕ) : Prop :=
  ∃ x y : ℕ, 2≤x ∧ x+3≤y ∧ y^3+s^2*x = s^2*x^3+y

theorem cubic_iff {s : ℕ} : cubic s ↔
    ∃ a b : ℕ, 3≤a ∧ a+3≤b ∧ b.choose 3 = s^2*a.choose 3 := by
  constructor
  · rintro ⟨x,y,hx,hy,H⟩
    obtain ⟨i,rfl⟩ : ∃i, x=i+2 := ⟨x-2,by omega⟩
    obtain ⟨j,rfl⟩ : ∃j, y=j+2 := ⟨y-2,by omega⟩
    refine ⟨i+3,j+3,by omega,by omega,?_⟩
    have P : (j+1)*(j+2)*(j+3)=s^2*((i+1)*(i+2)*(i+3)) := by nlinarith only [H]
    rw [←choose_three_shift j,←choose_three_shift i] at P
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0<6) (by
      calc 6*(j+3).choose 3 = _ := P
           _ = 6*(s^2*(i+3).choose 3) := by ring)
  · rintro ⟨a,b,ha,hb,H⟩
    obtain ⟨i,rfl⟩ : ∃i,a=i+3 := ⟨a-3,by omega⟩
    obtain ⟨j,rfl⟩ : ∃j,b=j+3 := ⟨b-3,by omega⟩
    refine ⟨i+2,j+2,by omega,by omega,?_⟩
    have P : (j+1)*(j+2)*(j+3)=s^2*((i+1)*(i+2)*(i+3)) := by
      rw [←choose_three_shift j,←choose_three_shift i,H]; ring
    nlinarith only [P]
end SolverB686


namespace SolverB686
private def block : ℕ → ℤ → ℤ
  | 0,_ => 1
  | 1,t => t
  | k+2,t => (t^2-((k:ℤ)+1)^2)*block k t
private def moment : ℕ → ℤ
  | 0 => 0
  | 1 => 0
  | k+2 => ((k:ℤ)+1)^2+moment k
theorem moment_formula : ∀ k : ℕ, 6*moment k=(k:ℤ)^3-k
  | 0 => by norm_num [moment]
  | 1 => by norm_num [moment]
  | k+2 => by rw [moment]; push_cast; linear_combination moment_formula k

theorem block_bounds : ∀ (k : ℕ) (t : ℤ), (k:ℤ)≤t → 0≤block k t ∧ block k t≤t^k ∧
    t^2*(t^k-block k t)≤ moment k*t^k
  | 0,t,_ => by simp [block,moment]
  | 1,t,ht => by simp [block,moment]; omega
  | k+2,t,ht => by
    push_cast at ht
    obtain ⟨L,U,V⟩ := block_bounds k t (by omega)
    have T : 0≤t^2-((k:ℤ)+1)^2 := by
      nlinarith [mul_nonneg (show 0≤t-((k:ℤ)+1) by omega) (show 0≤t+(k:ℤ)+1 by omega)]
    have d : 0≤((k:ℤ)+1)^2 := sq_nonneg _
    rw [block,moment,pow_add]
    refine ⟨mul_nonneg T L,?_,?_⟩
    · nlinarith only [mul_nonneg d L,mul_nonneg (sq_nonneg t) (sub_nonneg.mpr U)]
    · nlinarith only [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr V),
        mul_nonneg (mul_nonneg (sq_nonneg t) d) (sub_nonneg.mpr U)]

theorem block_mono : ∀ (k : ℕ) (x y : ℤ), (k:ℤ)≤x → x≤y → block k x≤block k y
  | 0,x,y,_,_ => by simp [block]
  | 1,x,y,_,h => h
  | k+2,x,y,hxy,xy => by
    push_cast at hxy
    have X := (block_bounds k x (by omega)).1
    have Y := block_mono k x y (by omega) xy
    have T : 0≤y^2-((k:ℤ)+1)^2 := by
      nlinarith [mul_nonneg (show 0≤y-((k:ℤ)+1) by omega) (show 0≤y+(k:ℤ)+1 by omega)]
    have M : x^2≤y^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr xy) (show 0≤y+x by omega)]
    rw [block,block]
    exact (mul_le_mul_of_nonneg_right (by omega : x^2-((k:ℤ)+1)^2≤y^2-((k:ℤ)+1)^2) X).trans
      (mul_le_mul_of_nonneg_left Y T)

theorem block_pos : ∀ (k : ℕ) (t : ℤ), (k:ℤ)≤t → 0<block k t
  | 0,t,_ => by simp [block]
  | 1,t,h => by simp [block]; omega
  | k+2,t,h => by
    push_cast at h
    rw [block]
    apply mul_pos _ (block_pos k t (by omega))
    nlinarith [mul_pos (show 0<t-((k:ℤ)+1) by omega) (show 0<t+(k:ℤ)+1 by omega)]

theorem block_scale : ∀ (k : ℕ) (t r : ℤ), (k:ℤ)≤t → 2≤r →
    r^k*block k t ≤ block k (r*t) ∧ (2≤k → r^k*block k t < block k (r*t))
  | 0,t,r,_,_ => by simp [block]
  | 1,t,r,_,_ => by simp [block]
  | k+2,t,r,ht,hr => by
    push_cast at ht
    have C := (block_scale k t r (by omega) hr).1
    have P := block_pos k t (by omega)
    have rp : 0<r^k := pow_pos (by omega) _
    have KK : 0<((k:ℤ)+1)^2 := sq_pos_of_pos (by omega)
    have RR : 0<r^2-1 := by nlinarith [sq_nonneg (r-1)]
    have rt : (k:ℤ)+1<r*t := by nlinarith [mul_nonneg (show 0≤r-1 by omega) (show 0≤t by omega)]
    have factor : 0≤(r*t)^2-((k:ℤ)+1)^2 := by
      nlinarith [mul_nonneg (show 0≤r*t-((k:ℤ)+1) by omega) (show 0≤r*t+(k:ℤ)+1 by omega)]
    have E : r^(k+2)*block (k+2) t < block (k+2) (r*t) := by
      rw [block,block,pow_add]
      nlinarith only [mul_pos (mul_pos rp P) (mul_pos RR KK),
          mul_nonneg factor (sub_nonneg.mpr C)]
    exact ⟨E.le,fun _ => E⟩
end SolverB686


namespace SolverB686
theorem block_asc : ∀ (k z : ℕ),
    block k (2*(z:ℤ)+(k:ℤ)+1) = (2:ℤ)^k*((z+1).ascFactorial k:ℤ)
  | 0,z => by simp [block]
  | 1,z => by simp [block,Nat.ascFactorial_succ]; ring
  | k+2,z => by
    have F : (z+1).ascFactorial (k+2) =
        (z+k+2)*((z+1)*((z+1)+1).ascFactorial k) := by
      rw [Nat.ascFactorial_succ,Nat.ascFactorial_succ,←Nat.succ_ascFactorial (z+1) k]
      congr 1; omega
    have E : 2*(z:ℤ)+((k+2:ℕ):ℤ)+1=2*((z+1:ℕ):ℤ)+(k:ℤ)+1 := by push_cast; ring
    rw [block,E,block_asc k (z+1),F,pow_add]
    push_cast
    ring

/-- For every integral scaling factor, a binomial ratio equal to its kth power
lies in an effective finite search interval. -/
theorem block_gap {k : ℕ} {u v r : ℤ} (hk : 2≤k) (hu : (k:ℤ)≤u) (hv : (k:ℤ)≤v)
    (hr : 2≤r) (eqn : block k v=r^k*block k u) :
    v<r*u ∧ u≤r*moment k := by
  have ru : (k:ℤ)≤r*u := by nlinarith [mul_nonneg (show 0≤r-1 by omega) (show 0≤u by omega)]
  have V : v<r*u := by
    by_contra! neg
    have hi := block_mono k (r*u) v ru neg
    have lo := (block_scale k u r hu hr).2 hk
    omega
  refine ⟨V,?_⟩
  cases k with
  | zero => omega
  | succ m =>
    have up := block_bounds (m+1) u hu
    have vp := block_bounds (m+1) v hv
    have p : 0<(r*u)^m := pow_pos (by omega) _
    have vv : v^m≤(r*u)^m := by gcongr; omega
    have Vpow : (r*u)^m ≤ (r*u)^(m+1)-v^(m+1) := by
      rw [pow_succ,pow_succ]
      nlinarith only [mul_nonneg (sub_nonneg.mpr vv) (show 0≤v by omega),
        mul_nonneg (show 0≤r*u-v-1 by omega) p.le]
    have T : u^2*(r*u)^m ≤ moment (m+1)*(r*u)^(m+1) := by
      calc u^2*(r*u)^m ≤ u^2*((r*u)^(m+1)-v^(m+1)) :=
             mul_le_mul_of_nonneg_left Vpow (sq_nonneg _)
           _ ≤ u^2*(r^(m+1)*(u^(m+1)-block (m+1) u)) := by
             rw [mul_pow]
             rw [eqn] at vp
             nlinarith only [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr vp.2.1)]
           _ ≤ _ := by
             rw [mul_pow]
             nlinarith only [mul_nonneg (pow_nonneg (by omega : 0≤r) (m+1)) (sub_nonneg.mpr up.2.2)]
    by_contra! neg
    rw [pow_succ (r*u) m] at T
    nlinarith only [T,mul_pos (mul_pos (sub_pos.mpr neg) (show 0<u by omega)) p]
end SolverB686


namespace SolverB686
theorem centered_row_bounds {r k a b : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) (ha : k ≤ a) (hb : k ≤ b)
    (h : b.choose k=r^k*a.choose k) :
    2*(b:ℤ)-(k:ℤ)+1 < (r:ℤ)*(2*(a:ℤ)-(k:ℤ)+1) ∧
    2*(a:ℤ)-(k:ℤ)+1 ≤ (r:ℤ)*moment k := by
  obtain ⟨z,rfl⟩ : ∃ z, a=z+k := ⟨a-k,by omega⟩
  obtain ⟨w,rfl⟩ : ∃ w, b=w+k := ⟨b-k,by omega⟩
  have E : (w+1).ascFactorial k = r^k*((z+1).ascFactorial k) := by
    rw [←Nat.add_descFactorial_eq_ascFactorial,←Nat.add_descFactorial_eq_ascFactorial,
      Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,h]
    ring
  have E' := congrArg (fun i : ℕ => (i:ℤ)) E
  push_cast at E'
  have P : block k (2*(w:ℤ)+(k:ℤ)+1)=(r:ℤ)^k*block k (2*(z:ℤ)+(k:ℤ)+1) := by
    rw [block_asc,block_asc]; rw [E']; ring
  have Q := block_gap hk (by omega) (by omega) (by exact_mod_cast hr) P
  push_cast
  convert Q using 1 <;> congr 2 <;> ring

/-- If the integral kth-root multiplier is at least the block length, the upper
row of any witness is strictly smaller than the multiplier itself. -/
theorem row_lt_power {r k a b : ℕ} (hk : 2 ≤ k) (hr : k ≤ r) (ha : k ≤ a) (hb : k ≤ b)
    (h : b.choose k=r^k*a.choose k) : b < r^k := by
  obtain ⟨V,U⟩ := centered_row_bounds hk (hk.trans hr) ha hb h
  have R : 0 ≤ (r:ℤ) := by positivity
  have K : (k:ℤ) ≤ (r:ℤ) := by exact_mod_cast hr
  have upper : 2*(b:ℤ)-(k:ℤ)+1 < (r:ℤ)^2*moment k := by
    nlinarith only [V,mul_nonneg R (sub_nonneg.mpr U)]
  by_contra! cap
  have cc : (r:ℤ)^k ≤ (b:ℤ) := by exact_mod_cast cap
  by_cases h2 : k=2
  · subst k; norm_num [moment] at upper; omega
  by_cases h3 : k=3
  · subst k; norm_num [moment] at upper
    have R3 : 3 ≤ (r:ℤ) := by omega
    nlinarith only [upper,cc,mul_nonneg (sq_nonneg (r:ℤ)) (show 0 ≤ (r:ℤ)-3 by omega),
      sq_nonneg ((r:ℤ)-1),R3]
  have shadow : (b:ℤ) ≤ 2*(b:ℤ)-(k:ℤ)+1 := by omega
  by_cases h4 : k=4
  · subst k; norm_num [moment] at upper shadow
    have ten : 10 ≤ (r:ℤ)^2 := by nlinarith [sq_nonneg ((r:ℤ)-4)]
    nlinarith only [upper,shadow,cc,mul_nonneg (sq_nonneg (r:ℤ)) (sub_nonneg.mpr ten)]
  have hk5 : 5 ≤ k := by omega
  have powle : (r:ℤ)^5 ≤ (r:ℤ)^k := pow_le_pow_right₀ (by omega) hk5
  have cubes : (k:ℤ)^3 ≤ (r:ℤ)^3 := by gcongr
  have M := moment_formula k
  have DM : moment k ≤ (r:ℤ)^3 := by linarith [show 0 ≤ (r:ℤ)^3 by positivity,show 0 ≤ (k:ℤ) by positivity]
  nlinarith only [upper,shadow,cc,powle,mul_nonneg (sq_nonneg (r:ℤ)) (sub_nonneg.mpr DM)]

/-- For a prime-power root, no admissible length at most p can divide twice
the exponent. This is valid without any restriction on a or b beyond separation. -/
theorem prime_power_forbidden_length {p e k a b : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hk : 2 ≤ k) (hkp : k ≤ p) (ha : k ≤ a) (hb : a+k ≤ b)
    (H : b.choose k=(p^e)^2*a.choose k) : ¬ k ∣ 2*e := by
  rintro ⟨m,hm⟩
  have hmpos : 1 ≤ m := by
    by_contra! hn
    have Z : m=0 := by omega
    rw [Z,Nat.mul_zero] at hm
    omega
  have exp : 2*e=m*k := hm.trans (Nat.mul_comm k m)
  have hp' : p ≤ p^m := by
    obtain ⟨n,hn⟩ : ∃n, m=n+1 := ⟨m-1,by omega⟩
    rw [hn,pow_succ]; exact Nat.le_mul_of_pos_left _ (pow_pos hp.pos _)
  have eqn : (p^e)^2=(p^m)^k := by
    rw [←pow_mul,←pow_mul,Nat.mul_comm e 2,exp]
  have E := prime_power_row (e:=e) hp hkp (by omega : k < b) (dvd_refl (p^e)) H
  rw [exp,pow_mul] at E
  rw [eqn] at H
  exact (Nat.not_lt_of_ge E) (row_lt_power hk (hkp.trans hp') ha (by omega) H)
end SolverB686


namespace SolverB686
theorem factorial_exponent_requires_long_length {p k a b : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    (ha : k ≤ a) (hb : a+k ≤ b) (H : b.choose k=(p^p.factorial)^2*a.choose k) : p < k := by
  by_contra! hkp
  apply prime_power_forbidden_length hp (Nat.factorial_pos p) hk hkp ha hb H
  exact dvd_mul_of_dvd_right (Nat.dvd_factorial (by omega) hkp) 2

/-- No fixed finite choice of lengths suffices even for odd prime-power square
multipliers. This statement is unconditional and makes no representability claim. -/
theorem no_uniform_length (K : ℕ) : ∃ s : ℕ, 2 ≤ s ∧ Odd s ∧
    ∀ k a b : ℕ, 2 ≤ k → k ≤ K → k ≤ a → a+k ≤ b → b.choose k ≠ s^2*a.choose k := by
  obtain ⟨p,le,hp⟩ := Nat.exists_infinite_primes (max K 3)
  have h3 : 3 ≤ p := le_trans (Nat.le_max_right _ _) le
  have hK : K ≤ p := le_trans (Nat.le_max_left _ _) le
  have F := Nat.factorial_pos p
  have ge : 2 ≤ p^p.factorial := by
    obtain ⟨v,hv⟩ : ∃ v,p.factorial=v+1 := ⟨p.factorial-1,by omega⟩
    rw [hv,pow_succ]; exact hp.two_le.trans (Nat.le_mul_of_pos_left _ (pow_pos hp.pos _))
  refine ⟨p^p.factorial,ge,(hp.odd_of_ne_two (by omega)).pow,?_⟩
  intro k a b hk hka ha hb H
  have := factorial_exponent_requires_long_length hp hk ha hb H
  omega
end SolverB686


namespace OMA.R_Erdos686_erdos_686_variants_square_R2_H2_R1_H2_R1
open SolverB686
private def noTwo (s : ℕ) : Prop := ¬ ∃ a b : ℕ, 2≤a ∧ a+2≤b ∧ b.choose 2=s^2*a.choose 2
private def ppRoot (s : ℕ) : Prop := ∃ p e : ℕ, p.Prime ∧ 3 ≤ p ∧ 1 ≤ e ∧ s=p^e
private def longWitness (s : ℕ) : Prop := ∃ k a b : ℕ, 5≤k ∧ k≤a ∧ a+k≤b ∧
  b.choose k=s^2*a.choose k ∧
  (∀ p e : ℕ, p.Prime → k ≤ p → p^e ∣ s → p^(2*e) ≤ b) ∧
  (∀ p e : ℕ, p.Prime → 1 ≤ e → s=p^e → k ≤ p → ¬ k ∣ 2*e)

/-- Prime-power roots lacking a cubic witness need a longer admissible length.
By the factorial-exponent theorem, there can be no fixed upper bound on that length. -/
def H1 : Prop := ∀ p e : ℕ, p.Prime → 3 ≤ p → 1 ≤ e →
  let s := p^e
  ¬ (∃ x y : ℕ, 2 ≤ x ∧ x+3 ≤ y ∧ y^3+s^2*x=s^2*x^3+y) →
  ∃ k a b : ℕ, 5 ≤ k ∧ k ≤ a ∧ a+k ≤ b ∧ b.choose k=s^2*a.choose k ∧
    (∀ q f : ℕ, q.Prime → k ≤ q → q^f ∣ s → q^(2*f) ≤ b) ∧
    (∀ q f : ℕ, q.Prime → 1 ≤ f → s=q^f → k ≤ q → ¬ k ∣ 2*f)

/-- Other odd roots need longer blocks only if both the elementary two-term
test and the integral centered cubic test are negative. -/
def H2 : Prop := ∀ s : ℕ, 5 ≤ s → Odd s →
  ¬ (∃ p e : ℕ, p.Prime ∧ 3 ≤ p ∧ 1 ≤ e ∧ s=p^e) →
  ¬ (∃ a b : ℕ, 2 ≤ a ∧ a+2 ≤ b ∧ b.choose 2=s^2*a.choose 2) →
  ¬ (∃ x y : ℕ, 2 ≤ x ∧ x+3 ≤ y ∧ y^3+s^2*x=s^2*x^3+y) →
  ∃ k a b : ℕ, 5 ≤ k ∧ k ≤ a ∧ a+k ≤ b ∧ b.choose k=s^2*a.choose k ∧
    (∀ q f : ℕ, q.Prime → k ≤ q → q^f ∣ s → q^(2*f) ≤ b) ∧
    (∀ q f : ℕ, q.Prime → 1 ≤ f → s=q^f → k ≤ q → ¬ k ∣ 2*f)

lemma no_two_prime {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) : noTwo (p^e) := by
  rintro ⟨a,b,ha,hb,H⟩
  exact prime_power_no_two hp he ha hb H

lemma no_cubic_prime_cube {p e : ℕ} (hp : p.Prime) (three : 3 ≤ p) (one : 1 ≤ e) :
    ¬ cubic ((p^e)^3) := by
  intro C
  obtain ⟨a,b,ha,hab,H⟩ := cubic_iff.mp C
  exact prime_cube_no_three hp three one ha (by omega) H

lemma residual {s : ℕ} (two : noTwo s) (three : ¬cubic s)
    (w : ∃ k a b : ℕ, 3≤k ∧ k≤a ∧ a+k≤b ∧ b.choose k=s^2*a.choose k) :
    longWitness s := by
  obtain ⟨k,a,b,hk,ha,hab,H⟩ := w
  have n3 : k≠3 := by
    rintro rfl
    exact three (cubic_iff.mpr ⟨a,b,ha,hab,H⟩)
  have n4 : k≠4 := by
    rintro rfl
    exact two (quartic_to_quadratic ha hab H)
  refine ⟨k,a,b,by omega,ha,hab,H,(fun _ _ hp hkp hd => prime_power_row hp hkp (by omega) hd H),?_⟩
  intro p e hp he eqn hkp
  subst s
  exact prime_power_forbidden_length hp he (by omega) hkp ha hab H

theorem main : H1 → H2 → OMA.R_Erdos686_erdos_686_variants_square_R2_H2_R1.H2 := by
  intro first other s hs odd nod
  have nt : noTwo s := fun Q => nod ((OMA.R_Erdos686_erdos_686_variants_square_R2_H2_R1.twoTermDivisors_iff hs).mpr Q)
  by_cases small : s=3
  · subst s; exact ⟨3,14,28,by decide,by decide,by decide,by decide⟩
  by_cases c : cubic s
  · obtain ⟨a,b,ha,hab,H⟩ := cubic_iff.mp c
    exact ⟨3,a,b,by decide,ha,hab,H⟩
  have W : longWitness s := by
    by_cases pp : ppRoot s
    · obtain ⟨p,e,hp,h3,one,rfl⟩ := pp
      exact first p e hp h3 one c
    · obtain ⟨t,ht⟩ := odd
      exact other s (by omega) ⟨t,ht⟩ pp nt c
  obtain ⟨k,a,b,hk,ha,hab,H,_⟩ := W
  exact ⟨k,a,b,by omega,ha,hab,H⟩

/-- The restrictions are also necessary. In particular the length and valuation
filters discard no possibly admissible square from either residual task. -/
theorem converse (h : OMA.R_Erdos686_erdos_686_variants_square_R2_H2_R1.H2) : H1 ∧ H2 := by
  have W {s : ℕ} (hs : 2≤ s) (odd : Odd s) (nt : noTwo s) (nc : ¬cubic s) : longWitness s := by
    apply residual nt nc
    exact h s hs odd (fun D => nt ((OMA.R_Erdos686_erdos_686_variants_square_R2_H2_R1.twoTermDivisors_iff hs).mp D))
  constructor
  · intro p e hp three one s nc
    have ge : 2 ≤ p^e := by
      obtain ⟨v,hv⟩ : ∃v,e=v+1 := ⟨e-1,by omega⟩
      rw [hv,pow_succ]; exact hp.two_le.trans (Nat.le_mul_of_pos_left _ (pow_pos hp.pos _))
    exact W ge ((hp.odd_of_ne_two (by omega )).pow) (no_two_prime hp one) nc
  · exact fun _ hs odd _ nt nc => W (by omega) odd nt nc
end OMA.R_Erdos686_erdos_686_variants_square_R2_H2_R1_H2_R1

