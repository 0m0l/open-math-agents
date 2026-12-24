import OMAStatements.S_oeis_a266215

/-!
# A266215 · A square coordinate in a product of Gaussian integers

Factor x³-1 as (x-1)(x²+x+1). The common factor r is either 1 or 3.
When r=3 the Gaussian integer y²+iz is divisible by 3. After division
the two integer factors are coprime. The split_norm lemma lifts their
product to u*v = (y²+iz)/r, preserving both coordinates.

The A266215 desk notes previously used the two-squares criterion to
restrict x modulo 24. Here the exact product is retained, so that
the square condition on its real coordinate is sufficient as well as
necessary. An elementary cubic descent rules out a zero imaginary
part. The two norms alone occur at arbitrarily large x by norm_pairs.

H1 is proved by real_axis_excluded. H2, the unbounded square condition,
remains open. The converse necessary shows that it loses no solutions.
-/

namespace OMA.R_oeis_a266215_R1

/-- A factorization of a norm into coprime positive integers can be
lifted without losing the specified Gaussian number. -/
lemma split_norm (a b : ℤ) (ha : 0 < a) (hc : IsCoprime a b)
    (w : GaussianInt) (hw : w.norm = a*b) :
    ∃ u v : GaussianInt, w = u*v ∧ u.norm = a ∧ v.norm = b := by
  have hd : (a : GaussianInt) ∣ w * star w := by
    rw [← Zsqrtd.norm_eq_mul_conj, hw, Int.cast_mul]
    exact dvd_mul_right _ _
  obtain ⟨u, q, hu, hq, he⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  have hn : a*a = u.norm*q.norm := by
    rw [← Zsqrtd.norm_intCast (d := -1), he, Zsqrtd.norm_mul]
  have bound (s t : ℤ) (heq : a*a = s*t) (hdiv : s ∣ a*b) : s ∣ a :=
    ((hc.mul_left hc).of_isCoprime_of_dvd_left (show s ∣ a*a from ⟨t,heq⟩)).dvd_of_dvd_mul_right hdiv
  obtain ⟨v,hv⟩ := hu
  have hnw := hw
  rw [hv,Zsqrtd.norm_mul] at hnw
  have hnu := bound _ _ hn ⟨v.norm, hnw.symm⟩
  obtain ⟨r,hr⟩ := hq
  have hnq := congrArg Zsqrtd.norm hr
  rw [Zsqrtd.norm_conj, hw, Zsqrtd.norm_mul] at hnq
  have hqd := bound q.norm u.norm (hn.trans (mul_comm _ _)) ⟨r.norm,hnq⟩
  have h1 := Int.le_of_dvd ha hnu
  have h2 := Int.le_of_dvd ha hqd
  have h3 := mul_le_mul_of_nonneg_left h2 (GaussianInt.norm_nonneg u)
  have h4 : u.norm = a := by nlinarith
  rw [h4] at hnw
  exact ⟨u,v,hv,h4,mul_left_cancel₀ ha.ne' hnw⟩

/-- Every Gaussian unit has fourth power one. -/
lemma unit_four (u : GaussianInt) (h : IsUnit u) : u^4 = 1 := by
  have hn := (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) u).mpr h
  obtain ⟨a,b⟩ := u
  change a*a - (-1)*b*b = 1 at hn
  have ha : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith [sq_nonneg b]
  have hb : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith [sq_nonneg a]
  obtain ⟨ha₁,ha₂⟩ := ha
  obtain ⟨hb₁,hb₂⟩ := hb
  interval_cases a <;> interval_cases b <;> norm_num at hn <;> decide

/-- The elementary Gaussian descent for a square plus one equal to a cube.
It excludes the real axis in the norm search. -/
theorem cube_gap (x t : ℕ) (ht : 0 < t) : x^3 ≠ t^2+1 := by
  intro he
  have ht2 : Even t := by
    have hh : ∀ a b : Fin 4, a.val^3 % 4 = (b.val^2+1) % 4 → b.val % 2 = 0 := by decide
    have hv := hh ⟨x%4, by omega⟩ ⟨t%4,by omega⟩
    simp only at hv
    rw [Nat.even_iff]
    have hmod : (x%4)^3 % 4 = ((t%4)^2+1) % 4 := by
      rw [← Nat.pow_mod, he, Nat.add_mod (t^2) 1, Nat.pow_mod t 2]
      exact (Nat.add_mod _ _ _).symm
    have := hv hmod
    omega
  obtain ⟨r,hr⟩ := ht2
  let w : GaussianInt := ⟨1,t⟩
  have hc : IsCoprime w (star w) := by
    refine ⟨⟨1,-(r:ℤ)⟩,⟨0,-(r:ℤ)⟩,?_⟩
    unfold w
    rw [hr]
    ext <;> simp
    ring
  have hw : w * star w = (x : GaussianInt)^3 := by
    rw [← Zsqrtd.norm_eq_mul_conj]
    have h : w.norm = (x : ℤ)^3 := by
      change 1*1 - (-1)*(t:ℤ)*t = _
      have hh : (x : ℤ)^3 = (t : ℤ)^2+1 := by exact_mod_cast he
      rw [hh]; ring
    rw [h]; push_cast; rfl
  obtain ⟨d,u,hu⟩ := exists_associated_pow_of_mul_eq_pow' hc hw
  have h4 := unit_four _ u.isUnit
  have hcube : (d * (u : GaussianInt)^3)^3 = w := by
    rw [mul_pow, ← pow_mul, show 3*3 = 4+4+1 by decide, pow_succ (u : GaussianInt) (4+4), pow_add (u : GaussianInt) 4 4, h4, one_mul,
        one_mul, hu]
  generalize d * (u : GaussianInt)^3 = e at hcube
  have hreal := congrArg Zsqrtd.re hcube
  have him := congrArg Zsqrtd.im hcube
  simp only [pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul, w] at hreal him
  have hp : e.re * (e.re^2 - 3*e.im^2) = 1 := by linear_combination hreal
  have h0 : e.im = 0 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hp with h | h
    · rw [h] at hp; nlinarith
    · rw [h] at hp
      have heq : 3 * e.im^2 = 2 := by linarith
      omega
  rw [h0] at him
  simp at him
  omega

/-- At a multiple of three both coordinates can be divided by three. -/
lemma remove_three (a b : ℤ) (h : 3 ∣ a^2 + b^2) : 3 ∣ a ∧ 3 ∣ b := by
  have h3 : ∀ x y : ZMod 3, x^2 + y^2 = 0 → x = 0 ∧ y = 0 := by decide
  have hx := (ZMod.intCast_zmod_eq_zero_iff_dvd (a^2+b^2) 3).mpr h
  push_cast at hx
  obtain ⟨ha,hb⟩ := h3 _ _ hx
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp ha,
    (ZMod.intCast_zmod_eq_zero_iff_dvd b 3).mp hb⟩

/-- The two cyclotomic factors have gcd one or three. In the latter
case remove three from both factors and from the Gaussian number. -/
lemma match_factors (x t z : ℤ) (hx : 1 < x) (he : x^3 = t^2 + z^2 + 1) :
    ∃ (r : ℤ) (u v : GaussianInt), (r = 1 ∨ r = 3) ∧ r*u.norm+1 = x ∧
      r*v.norm = x^2+x+1 ∧ r*(u*v).re = t ∧ r*(u*v).im = z := by
  by_cases h : 3 ∣ x-1
  · obtain ⟨a,ha⟩ := h
    have hx' : x = 3*a+1 := by omega
    let b := 3*a^2+3*a+1
    have hh : t^2+z^2 = 9*(a*b) := by
      unfold b
      rw [hx'] at he
      linear_combination -he
    obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := remove_three t z (by rw [hh]; exact dvd_mul_of_dvd_left (by decide) _)
    rw [hc,hd] at hh
    have hab : IsCoprime a b := ⟨-(3*a+3),1,by unfold b; ring⟩
    let w : GaussianInt := ⟨c,d⟩
    have hn : w.norm = a*b := by
      change c*c-(-1)*d*d = _
      nlinarith only [hh]
    obtain ⟨u,v,hw,hu,hv⟩ := split_norm a b (by omega) hab w hn
    refine ⟨3,u,v,Or.inr rfl,by rw [hu,hx'],?_,?_,?_⟩
    · rw [hv,hx']; unfold b; ring
    · rw [← hw]; exact hc.symm
    · rw [← hw]; exact hd.symm
  · have hab : IsCoprime (x-1) (x^2+x+1) := by
      obtain ⟨q,hq⟩ : ∃ q : ℤ, x-1 = 3*q+1 ∨ x-1 = 3*q+2 :=
        ⟨(x-1)/3,by omega⟩
      rcases hq with hq | hq
      · exact ⟨1+q*(x+2),-q, by linear_combination hq⟩
      · exact ⟨2+(2*q+1)*(x+2),-(2*q+1), by linear_combination 2*hq⟩
    let w : GaussianInt := ⟨t,z⟩
    have hn : w.norm = (x-1)*(x^2+x+1) := by
      change t*t-(-1)*z*z = _
      linear_combination -he
    obtain ⟨u,v,hw,hu,hv⟩ := split_norm (x-1) (x^2+x+1) (by omega) hab w hn
    exact ⟨1,u,v,Or.inl rfl,by rw [hu]; ring,by rw [hv,one_mul],
      by rw [← hw,one_mul],by rw [← hw,one_mul]⟩

/-- Explicit unbounded family for the two norms alone. Take b odd,
d=(b²+3)/2 and x=d²-1. The issue left is the square condition. -/
theorem norm_pairs (B : ℕ) :
    ∃ x : ℤ, (B : ℤ) < x ∧ ∃ u v : GaussianInt,
      u.norm + 1 = x ∧ v.norm = x^2+x+1 ∧ 0 < (u*v).re := by
  let b : ℤ := 2*B+1
  let d : ℤ := 2*B^2+2*B+2
  have hb : 0 < b := by unfold b; positivity
  have hd : (B : ℤ)+2 ≤ d := by unfold d; nlinarith
  have h : (B : ℤ) < d^2-1 := by nlinarith
  refine ⟨d^2-1,h,⟨d-1,-b⟩,⟨d^2-1,d⟩,?_,?_,?_⟩
  · change (d-1)*(d-1)-(-1)*(-b)*(-b)+1 = _
    unfold b d; ring
  · change (d^2-1)*(d^2-1)-(-1)*d*d = _
    ring
  · change 0 < (d-1)*(d^2-1)+(-1)*(-b)*d
    rw [neg_one_mul, neg_neg]
    have hd1 : 0 < d-1 := by omega
    have hd2 : 0 < d^2-1 := by omega
    have hd3 : 0 < d := by omega
    positivity

/-- Exclude a product on the real axis. This step is proved below. -/
def H1 : Prop := ∀ x t : ℕ, 0 < t → x^3 ≠ t^2+1

/-- The open step. Look for a positive square in the real coordinate
of a scaled product. No condition on its imaginary coordinate is needed. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ (x y : ℕ) (r : ℤ) (u v : GaussianInt),
    B < x ∧ 0 < y ∧ (r = 1 ∨ r = 3) ∧ r*u.norm+1 = x ∧
    r*v.norm = (x : ℤ)^2+x+1 ∧ r*(u*v).re = (y : ℤ)^2

theorem real_axis_excluded : H1 := cube_gap

theorem necessary (h : {x : ℕ | 0 < x ∧ ∃ y z : ℕ, 0 < y ∧ 0 < z ∧
    x^3 = y^4+z^2+1}.Infinite) : H2 := by
  intro B
  obtain ⟨x,⟨_,y,z,hy,_,he⟩,hx⟩ := h.exists_gt (B+1)
  have eq : (x : ℤ)^3 = ((y : ℤ)^2)^2+(z : ℤ)^2+1 := by
    rw [← pow_mul]
    exact_mod_cast he
  obtain ⟨r,u,v,hr,hu,hv,ht,_⟩ := match_factors x _ _ (by omega) eq
  exact ⟨x,y,r,u,v,by omega,hy,hr,hu,hv,ht⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a266215.main := by
  intro h1 h2
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨x,y,r,u,v,hx,hy,_,hu,hv,hr⟩ := h2 B
  let z := (r*(u*v).im).natAbs
  have hm : (r*(u*v).re)^2 + (r*(u*v).im)^2 = (r*u.norm)*(r*v.norm) := by
    have hn := Zsqrtd.norm_mul u v
    rw [Zsqrtd.norm_def (u*v)] at hn
    linear_combination r^2 * hn
  have hu' : r*u.norm = (x : ℤ)-1 := by omega
  have hz : (z : ℤ)^2 = (r*(u*v).im)^2 := by
    unfold z; rw [Int.natCast_natAbs, sq_abs]
  rw [hr, ← hz, hu', hv] at hm
  have he : (x : ℤ)^3 = (y : ℤ)^4+(z : ℤ)^2+1 := by linear_combination -hm
  have he' : x^3 = y^4+z^2+1 := by exact_mod_cast he
  have hpos : 0 < z := by
    by_contra! h
    apply h1 x (y^2) (by positivity)
    rw [← pow_mul, he', show z = 0 by omega]
    simp
  exact ⟨x,⟨by omega,y,z,hy,hpos,he'⟩,hx⟩

end OMA.R_oeis_a266215_R1
