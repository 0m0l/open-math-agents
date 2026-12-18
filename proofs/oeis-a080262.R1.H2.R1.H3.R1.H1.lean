import OMAReductions.R_oeis_a080262_R1_H2_R1_H3_R1

-- Credit: @damred
/-!
The case x²+2 = D^q of the Lebesgue–Nagell equation (Ljunggren, 1943).
For the Pell approach see also R. R. Andruszkiewicz and N. Andruszkiewicz,
"Elementary Proof of Nagell's Theorem", Azerb. J. Math. 10 (2020), 62–70.

The first descent is replaced here by a square pigeonhole box modulo D.
It supplies a short vector u+v√(-2) of norm D; raising it to the q-th
power forces |v|=1. For the second descent one suitable prime dividing D
suffices: its full k-th power has to divide the odd Pell index 2t+1,
where q=2k+1 and t ≤ k.
-/

namespace A080262Nagell

lemma small_vector (D : ℕ) (x : ℤ) (hp : 0 < D) (ho : Odd D)
    (hns : ∀ z : ℕ, z^2 ≠ D) (he : (D:ℤ) ∣ x^2+2) :
    ∃ u v : ℤ, (D:ℤ) ∣ u-x*v ∧ u^2+2*v^2 = D := by
  let k := D.sqrt+1
  have hc : D < k*k := Nat.lt_succ_sqrt D
  let f (z : Fin k × Fin k) : Fin D :=
    ⟨(((z.1.val:ℤ)-x*z.2.val)%D).toNat,by
     have := Int.emod_lt_of_pos ((z.1.val:ℤ)-x*z.2.val) (by omega : (0:ℤ) < D)
     omega⟩
  obtain ⟨a,b,hab,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa using hc)
  let r := (a.1.val : ℤ)-b.1.val
  let s := (a.2.val : ℤ)-b.2.val
  have hrs : (D:ℤ) ∣ r-x*s := by
    have hm : ((b.1.val:ℤ)-x*b.2.val) ≡ ((a.1.val:ℤ)-x*a.2.val) [ZMOD D] := by
      have hh := congrArg Fin.val heq
      dsimp [f] at hh
      have h1 := Int.emod_nonneg ((a.1.val:ℤ)-x*a.2.val) (by omega : (D:ℤ) ≠ 0)
      have h2 := Int.emod_nonneg ((b.1.val:ℤ)-x*b.2.val) (by omega : (D:ℤ) ≠ 0)
      unfold Int.ModEq; omega
    convert hm.dvd using 1
    dsimp [r,s]
    ring
  have hbox (z : ℤ) (hz : z.natAbs < k) : z^2 < D := by
    have hz' : z.natAbs^2 < D :=
      lt_of_le_of_ne (Nat.le_sqrt'.mp (Nat.le_of_lt_succ hz)) (hns _)
    rw [← sq_abs,← Int.natCast_natAbs]
    exact_mod_cast hz'
  have hr := hbox r (by dsimp [r]; omega)
  have hs := hbox s (by dsimp [s]; omega)
  have hpos : 0 < r^2+2*s^2 := by
    by_contra! h
    have hr0 : r = 0 := by nlinarith [sq_nonneg r, sq_nonneg s]
    have hs0 : s = 0 := by nlinarith
    apply hab
    dsimp [r,s] at hr0 hs0
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have hd : (D:ℤ) ∣ r^2+2*s^2 := by
    rw [show r^2+2*s^2 = (r-x*s)*(r+x*s)+(x^2+2)*s^2 by ring]
    exact dvd_add (dvd_mul_of_dvd_left hrs _) (dvd_mul_of_dvd_left he _)
  obtain ⟨j,hj⟩ := hd
  have hj1 : 0 < j := pos_of_mul_pos_right (by rw [← hj]; exact hpos) (by omega : (D:ℤ) ≥ 0)
  have hj2 : j < 3 := by
    apply lt_of_mul_lt_mul_left _ (by omega : (D:ℤ) ≥ 0)
    omega
  rcases (show j=1 ∨ j=2 by omega) with rfl|rfl
  · exact ⟨r,s,hrs,by omega⟩
  · obtain ⟨u,hu⟩ : (2:ℤ) ∣ r :=
      (Int.prime_two.dvd_of_dvd_pow (show (2:ℤ) ∣ r^2 by omega))
    obtain ⟨m,hm⟩ := hrs
    obtain ⟨l,hl⟩ := he
    have h2 : (D:ℤ) ∣ 2*(s+x*u) := by
      refine ⟨x*m+s*l,?_⟩
      linear_combination x*hm-x*hu+s*hl
    obtain ⟨d,hd⟩ := ho
    have hd' : (D:ℤ) = 2*d+1 := by exact_mod_cast hd
    refine ⟨s,-u,?_,?_⟩
    · obtain ⟨w,hw⟩ := h2
      refine ⟨s+x*u-d*w,?_⟩
      linear_combination -(s+x*u)*hd'-(d:ℤ)*hw
    · rw [hu] at hj
      nlinarith only [hj]

lemma im_dvd {D : ℤ} (z : ℤ√D) (n : ℕ) : z.im ∣ (z^n).im := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Zsqrtd.im_mul]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left ih _)

lemma root_dvd (x D : ℤ) (z : ℤ√(-2)) (n : ℕ)
    (hz : D ∣ z.re-x*z.im) (h : D^n ∣ x^2+2) :
    D^n ∣ (z^n).re-x*(z^n).im := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h' := ih (dvd_trans (pow_dvd_pow _ (Nat.le_succ n)) h)
    have hg := mul_dvd_mul h' hz
    rw [← pow_succ] at hg
    rw [pow_succ z, Zsqrtd.re_mul,Zsqrtd.im_mul]
    convert dvd_sub hg (dvd_mul_of_dvd_left h ((z^n).im*z.im)) using 1
    · rfl
    · ring

lemma force_unit_im (x U V : ℤ) (h : 0 < x^2+2)
    (hc : x^2+2 ∣ U-x*V) (hn : U^2+2*V^2 = x^2+2) : V^2 = 1 := by
  obtain ⟨k,hk⟩ := hc
  have hnorm : 2*((x^2+2)*k)^2+(x*U+2*V)^2=(x^2+2)^2 := by
    rw [← hk]
    linear_combination (x^2+2)*hn
  have hk0 : k = 0 := by
    by_contra hk0
    have hk1 : 1 ≤ k^2 := by have := sq_pos_of_ne_zero hk0; omega
    nlinarith only [hnorm,sq_nonneg (x*U+2*V),sq_pos_of_pos h,
      mul_le_mul_of_nonneg_left hk1 (sq_nonneg (x^2+2))]
  have hu : U = x*V := by rw [hk0] at hk; omega
  rw [hu] at hn
  apply mul_left_cancel₀ h.ne'
  linear_combination hn

lemma norm_base (x D q : ℕ) (h : x^2+2 = D^q) (hx : 0 < x)
    (ho : Odd D) (hq : 0 < q) : ∃ u : ℤ, 0 < u ∧ (D:ℤ)=u^2+2 := by
  have he : (x:ℤ)^2+2 = (D:ℤ)^q := by exact_mod_cast h
  have hd : (D:ℤ) ∣ (x:ℤ)^2+2 := he ▸ dvd_pow_self (D:ℤ) hq.ne'
  have hn : ∀ z : ℕ, z^2 ≠ D := by
    rintro z rfl
    rw [← pow_mul,mul_comm, pow_mul] at h
    have h1 : x < z^q := by
      by_contra! hle
      have := Nat.pow_le_pow_left hle 2
      omega
    have := Nat.pow_le_pow_left h1 2
    nlinarith
  obtain ⟨u,v,hu,hnorm⟩ := small_vector D x (by obtain ⟨l,rfl⟩:=ho;omega) ho hn hd
  let z : ℤ√(-2) := ⟨u,v⟩
  have hz : z.norm = D := by
    simp only [Zsqrtd.norm_def,z]
    linear_combination hnorm
  have hm : (z^q).re^2+2*(z^q).im^2=(x:ℤ)^2+2 := by
    have hh : (z^q).norm = z.norm^q := map_pow Zsqrtd.normMonoidHom z q
    rw [hz,← he,Zsqrtd.norm_def] at hh
    linear_combination hh
  have hc := root_dvd x D z q hu (dvd_of_eq he.symm)
  rw [← he] at hc
  have hv := force_unit_im x _ _ (by positivity) hc hm
  have hv' : v ∣ (z^q).im := im_dvd z q
  have hw : v^2 ∣ 1 := hv ▸ pow_dvd_pow_of_dvd hv' 2
  have g : v^2=1 := by
    have := Int.le_of_dvd (show (0:ℤ)<1 by decide) hw
    have := (show 0 < v^2 from lt_of_le_of_ne (sq_nonneg _) (by
      intro hf; rw [← hf] at hw; simp at hw))
    omega
  rw [g] at hnorm
  refine ⟨|u|,abs_pos.mpr ?_,by rw [sq_abs];omega⟩
  intro hu0
  rw [hu0] at hnorm
  obtain ⟨j,hj⟩ := ho
  norm_num at hnorm
  omega

/-- Descent on the second coordinate of X²+2 = D Y². -/
lemma pell (u D : ℤ) (hu : 0 < u) (hD : D = u^2+2) (X Y : ℤ)
    (hx : 0 < X) (hy : 0 < Y) (he : X^2+2 = D*Y^2) :
    ∃ t : ℕ, D^t ≤ Y ∧
      (⟨u,1⟩ : ℤ√D)^(2*t+1) = ((2:ℤ)^t : ℤ) * (⟨X,Y⟩ : ℤ√D) := by
  by_cases h : Y = 1
  · have hxu : X = u := by
      rw [h] at he
      nlinarith
    exact ⟨0,by simp [h],by simp [h,hxu]⟩
  let a := X-u*Y
  let b := Y-u*a
  let c := a-u*b
  have ha : 0 < a := by
    have hm : 0 < u*Y := mul_pos hu hy
    have ht : (u*Y)^2 < X^2 := by rw [hD] at he; nlinarith [show 2 ≤ Y by omega]
    dsimp [a]
    nlinarith
  have hstep : 2*Y*b = a^2+2 := by
    dsimp [a,b]
    rw [hD] at he
    linear_combination -he
  have hb : 0 < b := pos_of_mul_pos_right (by rw [hstep];positivity) (by omega : 2*Y ≥ 0)
  have hc : u*b ≤ c := by
    apply le_of_mul_le_mul_left _ ha
    have hy' : Y=b+u*a := by dsimp [b];ring
    dsimp [c]
    rw [hy'] at hstep
    nlinarith only [hstep,hb]
  have hc' : 0 < c := (mul_pos hu hb).trans_le hc
  have hlt : b < Y := by have := mul_pos hu ha; dsimp [b]; omega
  have hrec : c^2+2 = D*b^2 := by
    dsimp [a,b,c]
    rw [hD] at he ⊢
    linear_combination he
  obtain ⟨t,ht,ht'⟩ := pell u D hu hD c b hc' hb hrec
  refine ⟨t+1,?_,?_⟩
  · have hd : 0 < D := by rw [hD];positivity
    have hy' : Y=u*c+(u^2+1)*b := by dsimp [a,b,c];ring
    have ho : D*b ≤ Y := by
      rw [hD]
      nlinarith only [hy',mul_le_mul_of_nonneg_left hc hu.le,
        mul_le_mul_of_nonneg_right (show 1 ≤ u^2 by nlinarith) hb.le]
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left ht hd.le).trans ho
  · have hk : (⟨c,b⟩ : ℤ√D) * (⟨u,1⟩ : ℤ√D)^2 = 2 * ⟨X,Y⟩ := by
      ext <;> simp only [sq,Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.re_ofNat,
        Zsqrtd.im_ofNat,c,b,a] <;> rw [hD] <;> ring
    rw [show 2*(t+1)+1 = 2*t+1+2 by omega, pow_add,ht',mul_assoc,hk]
    push_cast
    ring
termination_by Y.toNat
decreasing_by exact (Int.toNat_lt_toNat hy).mpr hlt

/-- The first two terms of the expansions of the coordinates with respect to d.
Keeping denominators cleared makes the induction polynomial throughout. -/
lemma expansion (d a : ℤ) (n : ℕ) :
    let z : ℤ√d := ⟨a,1⟩
    let m : ℤ := n
    d ∣ (z^n).re-a^n ∧
    d ∣ a*(z^n).im-m*a^n ∧
    d^2 ∣ 2*a^2*(z^n).re-(2*a^2+m*(m-1)*d)*a^n ∧
    d^2 ∣ 6*a^3*(z^n).im-m*(6*a^2+(m-1)*(m-2)*d)*a^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩,⟨r,hr⟩,s,hs⟩ := ih
    simp only [pow_succ,Zsqrtd.re_mul,Zsqrtd.im_mul,Nat.cast_succ]
    refine ⟨⟨a*u+((⟨a,1⟩ : ℤ√d)^n).im,?_⟩,⟨a*v+a*u,?_⟩,
      ⟨a*r+2*a*v,?_⟩,⟨a*s+3*a*r,?_⟩⟩
    · linear_combination a*hu
    · linear_combination a*hv+a*hu
    · linear_combination a*hr+2*a*d*hv
    · linear_combination a*hs+3*a*hr

lemma factor_im (D a b : ℤ) (n : ℕ) :
    ((⟨a,b⟩ : ℤ√D)^n).re=((⟨a,1⟩ : ℤ√(D*b^2))^n).re ∧
    ((⟨a,b⟩ : ℤ√D)^n).im=b*((⟨a,1⟩ : ℤ√(D*b^2))^n).im := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ,Zsqrtd.re_mul,Zsqrtd.im_mul,ih.1,ih.2]
    constructor <;> ring

lemma one_factor {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) {D a b : ℤ}
    (hd : (p:ℤ) ∣ D) (hx : ¬ (p:ℤ) ∣ a)
    (h3 : p=3 → D=3 ∨ 9 ∣ D) :
    ¬ (p:ℤ)^2 ∣ ((⟨a,1⟩ : ℤ√(D*b^2))^p).im := by
  intro h
  by_cases ht : p = 3
  · subst p
    have hh : (9:ℤ) ∣ 3*a^2+D*b^2 := by
      norm_num [pow_succ] at h
      convert h using 1; ring
    have hs : ∀ a b : ZMod 3, a^2+b^2=0 → a=0 := by decide
    rcases h3 rfl with he|he
    · rw [he] at hh
      have hw : (3:ℤ) ∣ a^2+b^2 := by
        obtain ⟨k,hk⟩ := hh
        exact ⟨k,by nlinarith only [hk]⟩
      have hy := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hw
      push_cast at hy
      exact hx ((ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp (hs a b hy))
    · have hdiv : (3:ℤ) ∣ a^2 := by
        obtain ⟨k,hk⟩ := dvd_sub hh (dvd_mul_of_dvd_left he (b^2))
        exact ⟨k,by nlinarith only [hk]⟩
      exact hx ((show Prime (3:ℤ) by norm_num).dvd_of_dvd_pow hdiv)
  · have H : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
    have h6 : ¬ (p:ℤ) ∣ 6 := by
      intro hk
      have kk : p ∣ 2*3 := by exact_mod_cast hk
      rcases hp.dvd_or_dvd kk with h2|h3'
      · have := Nat.le_of_dvd (by decide : 0<2) h2; omega
      · have := Nat.le_of_dvd (by decide : 0<3) h3'; omega
    let d := D*b^2
    have hd' : (p:ℤ) ∣ d := dvd_mul_of_dvd_left hd _
    have hl := (expansion d a p).2.2.2
    have hs := dvd_trans (pow_dvd_pow_of_dvd hd' 2) hl
    have hb := dvd_sub (dvd_mul_of_dvd_right h (6*a^3)) hs
    have hz : (p:ℤ) ∣ (6*a^2+((p:ℤ)-1)*((p:ℤ)-2)*d)*a^p := by
      apply Int.dvd_of_mul_dvd_mul_left H.ne_zero
      rw [← sq]
      dsimp [d] at *
      convert hb using 1 <;> first | rfl | ring
    have hm := (H.dvd_or_dvd hz).resolve_right (fun h => hx (H.dvd_of_dvd_pow h))
    have h6a := dvd_sub hm (dvd_mul_of_dvd_right hd' (((p:ℤ)-1)*((p:ℤ)-2)))
    rw [add_sub_cancel_right] at h6a
    exact hx (H.dvd_of_dvd_pow ((H.dvd_or_dvd h6a).resolve_left h6))

lemma peel {p b c : ℤ} (hp : Prime p) {k : ℕ} (h : p^(k+1) ∣ b*c)
    (hc : ¬ p^2 ∣ c) : p^k ∣ b := by
  by_cases hh : p ∣ c
  · obtain ⟨z,rfl⟩ := hh
    have hz : ¬ p ∣ z := fun ht => hc (by rw [sq];exact mul_dvd_mul_left p ht)
    rw [pow_succ',mul_left_comm] at h
    exact hp.pow_dvd_of_dvd_mul_right k hz (Int.dvd_of_mul_dvd_mul_left hp.ne_zero h)
  · exact hp.pow_dvd_of_dvd_mul_right k hh (dvd_trans (pow_dvd_pow _ (Nat.le_succ k)) h)

lemma exponent {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) {D u : ℤ}
    (hd : (p:ℤ) ∣ D) (hu : ¬ (p:ℤ) ∣ u)
    (h3 : p=3 → D=3 ∨ 9 ∣ D) (k n : ℕ)
    (h : (p:ℤ)^k ∣ ((⟨u,1⟩ : ℤ√D)^n).im) : p^k ∣ n := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    let z : ℤ√D := ⟨u,1⟩
    have H := Nat.prime_iff_prime_int.mp hp
    have h1 : (p:ℤ) ∣ (z^n).im := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero k)) h
    have h2 := dvd_trans hd (expansion D u n).2.1
    have h3' := dvd_sub (dvd_mul_of_dvd_right h1 u) h2
    rw [sub_sub_cancel] at h3'
    have hpn := (H.dvd_or_dvd h3').resolve_right (fun hh => hu (H.dvd_of_dvd_pow hh))
    obtain ⟨m,rfl⟩ := Int.natCast_dvd_natCast.mp hpn
    have hm : ¬ (p:ℤ) ∣ (z^m).re := by
      intro hx
      have hw := dvd_sub hx (dvd_trans hd (expansion D u m).1)
      rw [sub_sub_cancel] at hw
      exact hu (H.dvd_of_dvd_pow hw)
    change (p:ℤ)^(k+1) ∣ (z^(p*m)).im at h
    rw [Nat.mul_comm p m,pow_mul] at h
    obtain ⟨x,y,hxy⟩ : ∃ x y : ℤ, z^m = ⟨x,y⟩ := ⟨_,_,rfl⟩
    rw [hxy,(factor_im D x y p).2] at h
    rw [hxy] at hm
    have hy := peel H h (one_factor hp hp3 hd hm h3)
    have hpow : p^k ∣ m := ih m (by change _ ∣ (z^m).im; rw [hxy]; exact hy)
    rw [pow_succ']
    exact Nat.mul_dvd_mul_left p hpow

lemma pick_prime (D : ℕ) (ho : Odd D) (hl : 1 < D) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ D ∧ (p=3 → D=3 ∨ 9 ∣ D) := by
  suffices ∃ p : ℕ, p.Prime ∧ p ∣ D ∧ (p=3 → D=3 ∨ 9 ∣ D) by
    obtain ⟨p,hp,hd,hs⟩ := this
    refine ⟨p,hp,?_,hd,hs⟩
    have hp2 := hp.two_le
    by_contra! h
    rw [show p=2 by omega] at hd
    obtain ⟨v,hv⟩ := ho
    omega
  by_cases h : 3 ∣ D
  · by_cases he : D=3
    · exact ⟨3,by decide,h,fun _ => Or.inl he⟩
    obtain ⟨r,hr⟩ := h
    obtain ⟨p,hp,hpr⟩ := Nat.exists_prime_and_dvd (show r ≠ 1 by omega)
    refine ⟨p,hp,hr ▸ dvd_mul_of_dvd_right hpr 3,?_⟩
    rintro rfl
    right
    rw [hr]
    exact Nat.mul_dvd_mul_left 3 hpr
  · obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show D ≠ 1 by omega)
    exact ⟨p,hp,hpd,fun h => False.elim (by subst p;contradiction)⟩

lemma index_bound (k : ℕ) (hk : 2 ≤ k) : 2*k+1 < 3^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    rw [pow_succ]
    omega

/-- Only the cube of 3 can be two more than a positive square. -/
theorem nagell (x D q : ℕ) (hx : 0 < x) (ho : Odd D) (hq : Odd q)
    (hl : 3 ≤ q) (he : x^2+2 = D^q) : q=3 ∧ D=3 ∧ x=5 := by
  obtain ⟨u,hu,hd⟩ := norm_base x D q he hx ho (by omega)
  obtain ⟨k,hk⟩ := hq
  have hq' : q = 2*k+1 := by omega
  have hD : 1 < D := by have := sq_nonneg u;omega
  have hh : (x:ℤ)^2+2 = (D:ℤ)*((D:ℤ)^k)^2 := by
    rw [← pow_mul,← pow_succ',Nat.mul_comm k 2, ← hq']
    exact_mod_cast he
  obtain ⟨t,ht,ht'⟩ := pell u D hu hd x ((D:ℤ)^k) (by omega) (by positivity) hh
  have htk := (pow_le_pow_iff_right₀ (show (1:ℤ) < D by omega)).mp ht
  obtain ⟨p,hp,hp3,hpd,h3⟩ := pick_prime D ho hD
  have hpD : (p:ℤ) ∣ D := by exact_mod_cast hpd
  have hpu : ¬ (p:ℤ) ∣ u := by
    intro hn
    have hh := dvd_sub hpD (dvd_trans hn (dvd_pow_self u (by decide : 2 ≠ 0)))
    rw [hd,add_sub_cancel_left] at hh
    have := Int.le_of_dvd (by decide : (0:ℤ)<2) hh
    omega
  have htD : (p:ℤ)^k ∣ ((⟨u,1⟩ : ℤ√(D:ℤ))^(2*t+1)).im := by
    rw [ht',Zsqrtd.im_smul]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpD k) _
  have h3' : p=3 → (D:ℤ)=3 ∨ (9:ℤ) ∣ D := by
    intro hf
    exact_mod_cast h3 hf
  have hpt := exponent hp hp3 hpD hpu h3' k (2*t+1) htD
  have hpt' := (Nat.pow_le_pow_left hp3 k).trans (Nat.le_of_dvd (by omega) hpt)
  have hk1 : k=1 := by
    by_contra hn
    have := index_bound k (by omega)
    omega
  have ht1 : t=1 := by rw [hk1,pow_one] at hpt';omega
  have hq3 : q=3 := by omega
  have hy : (⟨u,1⟩ : ℤ√(D:ℤ))^3 = ((2:ℤ):ℤ√(D:ℤ)) * ⟨x,D⟩ := by
    simpa [ht1,hk1] using ht'
  have him := congrArg Zsqrtd.im hy
  norm_num [pow_succ] at him
  have hd3 : D=3 := by nlinarith only [him,hd]
  rw [hd3,hq3] at he
  refine ⟨hq3,hd3,?_⟩
  nlinarith

end A080262Nagell

theorem OMA.solution : OMA.R_oeis_a080262_R1_H2_R1_H3_R1.H1 := by
  intro x D q _ ho _ hp hl hx he
  have hx' : 0 < x := by by_contra! h; rw [show x=0 by omega] at hx; norm_num at hx
  have hq := hp.odd_of_ne_two (by omega)
  have h5 := (A080262Nagell.nagell x D q hx' ho hq hl he).2.2
  rw [h5] at hx
  norm_num at hx
