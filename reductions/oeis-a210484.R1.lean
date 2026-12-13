import OMAStatements.S_oeis_a210484

-- Reduction oeis-a210484.R1. Credit: @minimumnz
namespace OMA.R_oeis_a210484_R1
open OMA.S_oeis_a210484

private theorem heron_param (m n : ℕ) :
    area ((n*(m+n))^2+(m*n)^2) ((m*(m+n))^2+(m*n)^2)
      ((m*(m+n))^2+(n*(m+n))^2) =
      ((m*n*(m+n))^2*(m^2+m*n+n^2) : ℕ) := by
  unfold area semi
  push_cast
  rw [← Real.sqrt_sq (by positivity : 0 ≤ ((m:ℝ)*n*(m+n))^2*(m^2+m*n+n^2))]
  congr 1
  ring

private theorem parameters_unique {a b c d : ℕ} (hba : b ≤ a) (hdc : d ≤ c)
    (hu : a*b*(a+b) = c*d*(c+d)) (hv : a^2+a*b+b^2 = c^2+c*d+d^2) :
    a = c ∧ b = d := by
  zify at hu hv hba hdc ⊢
  let s : ℤ := a+b
  let t : ℤ := c+d
  have hp : (s-t)*(s^2+s*t+t^2-((a:ℤ)^2+a*b+b^2)) = 0 := by
    dsimp [s,t]
    linear_combination hu + ((c:ℤ)+d)*hv
  have hs : s=t := by
    rcases mul_eq_zero.mp hp with h|h
    · omega
    · dsimp [s,t] at h ⊢
      nlinarith [mul_nonneg (show 0 ≤ (a:ℤ) by positivity) (show 0 ≤ (b:ℤ) by positivity),
        mul_nonneg (show 0 ≤ (a:ℤ)+b by positivity) (show 0 ≤ (c:ℤ)+d by positivity),
        sq_nonneg ((c:ℤ)+d)]
  change (a:ℤ)+b = c+d at hs
  have hprod : (a:ℤ)*b = c*d := by linear_combination (((a:ℤ)+b)+(c+d))*hs - hv
  have hroot : ((a:ℤ)-c)*(a-d)=0 := by linear_combination (a:ℤ)*hs - hprod
  rcases mul_eq_zero.mp hroot with h|h <;> omega

private theorem collision_prime {u v w z : ℕ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hz : v < z) (eq : u^2*v = w^2*z) :
    ∃ p : ℕ, p.Prime ∧ p ∣ u ∧ p^2 ∣ z := by
  have hz0 : z ≠ 0 := by omega
  have hnot : ¬ z.factorization ≤ v.factorization := by
    intro h
    exact (not_le_of_gt hz) (Nat.le_of_dvd hv ((Nat.factorization_le_iff_dvd hz0 hv.ne').mp h))
  obtain ⟨p,hlt⟩ : ∃ p, v.factorization p < z.factorization p := by
    by_contra! h
    exact hnot h
  have mem {a : ℕ} (h : 0 < a.factorization p) : p ∈ a.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hp := Nat.prime_of_mem_primeFactors (mem (show 0 < z.factorization p by omega))
  have h := congrArg (fun k : ℕ => k.factorization p) eq
  simp only [Nat.factorization_mul (pow_ne_zero 2 hu.ne') hv.ne',
    Nat.factorization_mul (pow_ne_zero 2 hw.ne') hz0, Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at h
  refine ⟨p,hp,?_,(hp.pow_dvd_iff_le_factorization hz0).2 (by omega)⟩
  exact Nat.dvd_of_mem_primeFactors (mem (by omega : 0 < u.factorization p))

private theorem norm_prime {m n p : ℕ} (co : m.Coprime n) (hp : p.Prime)
    (hd : p^2 ∣ m^2+m*n+n^2) : p % 3 = 1 := by
  have hd1 : p ∣ m^2+m*n+n^2 := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hd
  have hp3 : p ≠ 3 := by
    rintro rfl
    have finite : ∀ a b : Fin 9, 9 ∣ a.val^2+a.val*b.val+b.val^2 →
        3 ∣ a.val ∧ 3 ∣ b.val := by decide
    have hmod : m^2+m*n+n^2 ≡ (m%9)^2+(m%9)*(n%9)+(n%9)^2 [MOD 9] :=
      ((Nat.mod_modEq m 9).symm.pow 2 |>.add ((Nat.mod_modEq m 9).symm.mul
        (Nat.mod_modEq n 9).symm)).add ((Nat.mod_modEq n 9).symm.pow 2)
    have ⟨h1,h2⟩ := finite ⟨m%9,Nat.mod_lt _ (by decide)⟩ ⟨n%9,Nat.mod_lt _ (by decide)⟩
      (Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)))
    have hg : 3 ∣ m.gcd n := Nat.dvd_gcd (by change 3 ∣ m%9 at h1; omega)
      (by change 3 ∣ n%9 at h2; omega)
    rw [co] at hg
    omega
  let : Fact p.Prime := ⟨hp⟩
  have heq : (m:ZMod p)^2+m*n+n^2=0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (m^2+m*n+n^2) p).2 hd1
  have hn : (n:ZMod p) ≠ 0 := by
    intro h
    have hm : (m:ZMod p) = 0 := by simpa [h] using heq
    have hg := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff m p).mp hm) ((ZMod.natCast_eq_zero_iff n p).mp h)
    rw [co] at hg
    exact hp.not_dvd_one hg
  let x : ZMod p := m/n
  have hx : x^2+x+1 = 0 := by dsimp [x]; field_simp; linear_combination heq
  have hx1 : x ≠ 1 := by
    intro h
    have h3 : ((3:ℕ) : ZMod p) = 0 := by rw [h] at hx; linear_combination hx
    rcases (Nat.dvd_prime Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff 3 p).mp h3) with hh|hh
    · exact hp.ne_one hh
    · exact hp3 hh
  have hx3 : x^3=1 := by linear_combination (x-1)*hx
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx3
  have ho : orderOf x = 3 := ((Nat.dvd_prime Nat.prime_three).mp
    (orderOf_dvd_of_pow_eq_one hx3)).resolve_left (fun h => hx1 (orderOf_eq_one_iff.mp h))
  have hd3 := ZMod.orderOf_dvd_card_sub_one hx0
  rw [ho] at hd3
  have := hp.two_le
  omega

private theorem primitive_cross {a b c A B C : ℕ} (ha : 0 < a)
    (h : (a.gcd b).gcd c = 1) (H : (A.gcd B).gcd C = 1)
    (hb : A*b = a*B) (hc : A*c = a*C) :
    a = A ∧ b = B ∧ c = C := by
  have e : A=a := calc
    A = ((A*a).gcd (A*b)).gcd (A*c) := by simp [Nat.gcd_mul_left,h]
    _ = ((a*A).gcd (a*B)).gcd (a*C) := by rw [hb,hc,Nat.mul_comm A a]
    _ = a := by simp [Nat.gcd_mul_left,H]
  subst A
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left ha hb,Nat.eq_of_mul_eq_mul_left ha hc⟩

private theorem parity_zero : ∀ M N : ZMod 2, (N*(M+N))^2+(M*N)^2=0 →
    (M*(M+N))^2+(M*N)^2=0 → M=0 ∧ N=0 := by decide

private theorem parameters_primitive (m n : ℕ) (h : m.Coprime n) :
    Nat.gcd (Nat.gcd ((n*(m+n))^2+(m*n)^2) ((m*(m+n))^2+(m*n)^2))
      ((m*(m+n))^2+(n*(m+n))^2) = 1 := by
  by_contra H
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd H
  obtain ⟨hd1,hd3⟩ := Nat.dvd_gcd_iff.mp hd
  obtain ⟨hd1,hd2⟩ := Nat.dvd_gcd_iff.mp hd1
  let : Fact p.Prime := ⟨hp⟩
  have h1 : ((n:ZMod p)*(m+n))^2+(m*n)^2=0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ p).2 hd1
  have h2 : ((m:ZMod p)*(m+n))^2+(m*n)^2=0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ p).2 hd2
  have h3 : ((m:ZMod p)*(m+n))^2+(n*(m+n))^2=0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ p).2 hd3
  have zeros : (m:ZMod p)=0 ∧ (n:ZMod p)=0 := by
    by_cases hp2 : p=2
    · subst p
      exact parity_zero _ _ h1 h2
    · have two : (2 : ZMod p) ≠ 0 := by
        intro hh
        have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast hh)
        exact ((Nat.dvd_prime Nat.prime_two).mp hd).elim hp.ne_one hp2
      have e : (2:ZMod p)*((m:ZMod p)*n)^2=0 := by linear_combination h1 + h2 - h3
      have mn0 : (m:ZMod p)*n=0 := by simpa using (mul_eq_zero.mp e).resolve_left two
      rcases mul_eq_zero.mp mn0 with hm|hn
      · exact ⟨hm, by simpa [hm] using h1⟩
      · exact ⟨by simpa [hn] using h2,hn⟩
  have hg := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ p).mp zeros.1)
    ((ZMod.natCast_eq_zero_iff _ p).mp zeros.2)
  rw [h] at hg
  exact hp.not_dvd_one hg

private theorem rational_ratio {A B C : ℚ} {x y z : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hx2 : x^2 = A) (hy2 : y^2 = B) (hz2 : z^2 = C)
    (ht : z*(x+y)=x*y) :
    ∃ m n : ℕ, 0 < n ∧ m.Coprime n ∧ x*(n:ℝ)=y*m := by
  let q : ℚ := (A*B-A*C-B*C)/(2*B*C)
  have hq : (q:ℝ) = x/y := by
    dsimp [q]; push_cast
    rw [← hx2,← hy2,← hz2]
    field_simp
    linear_combination (norm := ring) -(x*y + z*(x+y))*ht
  have hpos : 0 < q := by exact_mod_cast (hq ▸ div_pos hx hy : (0:ℝ)<q)
  have numpos := Rat.num_pos.mpr hpos
  refine ⟨q.num.natAbs,q.den,q.den_pos,q.reduced,?_⟩
  have hre : (q:ℝ)=(q.num:ℝ)/(q.den:ℝ) := by exact_mod_cast (Rat.num_div_den q).symm
  have habs : ((q.num.natAbs:ℕ):ℝ)=(q.num:ℝ) := by
    obtain ⟨k,hk⟩ := Int.eq_ofNat_of_zero_le numpos.le
    rw [hk]; simp
  have hd : (q.den:ℝ)≠0 := by exact_mod_cast q.den_nz
  rw [habs]
  have hratio := hre.symm.trans hq
  field_simp at hratio
  linarith


private theorem representation (a b c : ℕ) (h : IsPrimSoddyian a b c) : ∃ m n : ℕ,
    0 < n ∧ n ≤ m ∧ m.Coprime n ∧ a = (n*(m+n))^2+(m*n)^2 ∧
    b = (m*(m+n))^2+(m*n)^2 ∧ c = (m*(m+n))^2+(n*(m+n))^2 := by
  obtain ⟨ha,hab,hbc,htri,hprim,hrec⟩ := h
  let s : ℚ := ((a:ℚ)+b+c)/2
  have hs : (s:ℝ) = semi a b c := by simp [s,semi]
  have hp : 0 < semi a b c - (c:ℝ) := by
    unfold semi
    exact (by linarith [show (c:ℝ)<(a:ℝ)+b by exact_mod_cast htri])
  have hb' : (a:ℝ) ≤ b := by exact_mod_cast hab
  have hc' : (b:ℝ) ≤ c := by exact_mod_cast hbc
  let x := Real.sqrt (semi a b c - a)
  let y := Real.sqrt (semi a b c - b)
  let z := Real.sqrt (semi a b c - c)
  have hx : 0 < x := Real.sqrt_pos.2 (by linarith)
  have hy : 0 < y := Real.sqrt_pos.2 (by linarith)
  have hz : 0 < z := Real.sqrt_pos.2 hp
  have hx2 : x^2 = semi a b c - a := Real.sq_sqrt (by linarith)
  have hy2 : y^2 = semi a b c - b := Real.sq_sqrt (by linarith)
  have hz2 : z^2 = semi a b c - c := Real.sq_sqrt hp.le
  have hxy : y ≤ x := Real.sqrt_le_sqrt (by linarith)
  change 1/z=1/x+1/y at hrec
  have ht : z*(x+y)=x*y := by field_simp at hrec; linarith
  obtain ⟨m,n,hn,hco,hr⟩ := rational_ratio (A:=s-a) (B:=s-b) (C:=s-c)
    hx hy hz (by simpa [hs] using hx2) (by simpa [hs] using hy2) (by simpa [hs] using hz2) ht
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
  have hnm : n ≤ m := by
    exact_mod_cast (le_of_mul_le_mul_left (show y*(n:ℝ) ≤ y*m by
      rw [← hr]; exact mul_le_mul_of_nonneg_right hxy hnr.le) hy)
  have hm : 0 < (m:ℝ) := by exact_mod_cast hn.trans_le hnm
  have hscale : z*((m:ℝ)+n)=x*n := by
    apply (mul_right_cancel₀ hy.ne')
    linear_combination (n:ℝ)*ht - z*hr
  let v := z/((m:ℝ)*n)
  have ex : x = v*((m:ℝ)*(m+n)) := by dsimp [v]; field_simp; nlinarith [hscale]
  have ey : y = v*((n:ℝ)*(m+n)) := by dsimp [v]; field_simp; nlinarith [hscale,hr]
  have ez : z = v*((m:ℝ)*n) := by dsimp [v]; field_simp
  let A := (n*(m+n))^2+(m*n)^2
  let B := (m*(m+n))^2+(m*n)^2
  let C := (m*(m+n))^2+(n*(m+n))^2
  have sa : (a:ℝ)=v^2*A := calc
    _ = y^2+z^2 := by rw [hy2,hz2]; unfold semi; ring
    _ = _ := by rw [ey,ez]; dsimp [A]; push_cast; ring
  have sb : (b:ℝ)=v^2*B := calc
    _ = x^2+z^2 := by rw [hx2,hz2]; unfold semi; ring
    _ = _ := by rw [ex,ez]; dsimp [B]; push_cast; ring
  have sc : (c:ℝ)=v^2*C := calc
    _ = x^2+y^2 := by rw [hx2,hy2]; unfold semi; ring
    _ = _ := by rw [ex,ey]; dsimp [C]; push_cast; ring
  have hAB : (A:ℝ)*b = a*B := by rw [sa,sb]; ring
  have hAC : (A:ℝ)*c = a*C := by rw [sa,sc]; ring
  exact ⟨m,n,hn,hnm,hco,primitive_cross ha hprim (parameters_primitive m n hco)
    (by exact_mod_cast hAB) (by exact_mod_cast hAC)⟩

private theorem square_transfer {u w v z : ℕ} (hw : w ≠ 0) (eq : u^2*v = w^2*z)
    (hs : IsSquare v) : IsSquare z := by
  obtain ⟨r,hr⟩ := hs
  apply Rat.isSquare_natCast_iff.mp
  refine ⟨(u:ℚ)*r/w, ?_⟩
  have hw' : (w:ℚ) ≠ 0 := by exact_mod_cast hw
  rw [hr] at eq
  have he : (u:ℚ)^2*(r*r) = (w:ℚ)^2*z := by exact_mod_cast eq
  field_simp
  linear_combination -he

/-- A square area reduces to the product of the three pairwise coprime factors
and the integer square root of the Eisenstein norm. -/
def H1 : Prop := ∀ a b c d r s p : ℕ, 0 < b → b ≤ a → a.Coprime b →
  0 < d → d ≤ c → c.Coprime d → r < s →
  a^2+a*b+b^2 = r^2 → c^2+c*d+d^2 = s^2 →
  p.Prime → p % 3 = 1 → p ∣ a*b*(a+b) → p ∣ s →
  a*b*(a+b)*r ≠ c*d*(c+d)*s

/-- Only ordered pairs of different norms with this cross-divisibility can collide. -/
def H2 : Prop := ∀ a b c d p : ℕ, 0 < b → b ≤ a → a.Coprime b →
  0 < d → d ≤ c → c.Coprime d → a^2+a*b+b^2 < c^2+c*d+d^2 →
  ¬IsSquare (a^2+a*b+b^2) → ¬IsSquare (c^2+c*d+d^2) →
  p.Prime → p % 3 = 1 → p ∣ a*b*(a+b) → p^2 ∣ c^2+c*d+d^2 →
  (a*b*(a+b))^2*(a^2+a*b+b^2) ≠ (c*d*(c+d))^2*(c^2+c*d+d^2)

theorem exclude (squares : H1) (distinct : H2) (i j k l : ℕ)
    (hj : 0 < j) (hji : j ≤ i) (hco : i.Coprime j) (hl : 0 < l)
    (hlk : l ≤ k) (hco' : k.Coprime l) (hv : i^2+i*j+j^2 < k^2+k*l+l^2)
    (eq : (i*j*(i+j))^2*(i^2+i*j+j^2) = (k*l*(k+l))^2*(k^2+k*l+l^2)) : False := by
  have hi : 0 < i := by omega
  have hk : 0 < k := by omega
  obtain ⟨p,hp,hd,hs⟩ := collision_prime (by positivity) (by positivity) (by positivity) hv eq
  have hp3 := norm_prime hco' hp hs
  by_cases hsq : IsSquare (i^2+i*j+j^2)
  · have hsq' := square_transfer (by positivity) eq hsq
    obtain ⟨r,hr⟩ := hsq
    obtain ⟨s,ht⟩ := hsq'
    rw [← sq] at hr ht
    have hrs : r < s := by rw [hr,ht] at hv; exact lt_of_not_ge (fun h => hv.not_ge (Nat.pow_le_pow_left h 2))
    have hps : p ∣ s := hp.dvd_of_dvd_pow (dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) (ht ▸ hs))
    apply squares i j k l r s p hj hji hco hl hlk hco' hrs hr ht hp hp3 hd hps
    rw [hr,ht,← mul_pow,← mul_pow] at eq
    exact (pow_left_inj₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp eq
  · have hn : ¬ IsSquare (k^2+k*l+l^2) := fun h => hsq (square_transfer (by positivity) eq.symm h)
    exact distinct i j k l p hj hji hco hl hlk hco' hv hsq hn hp hp3 hd hs eq

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a210484.main := by
  intro squares distinct a b c a' b' c' h h' he
  obtain ⟨i,j,hj,hji,hco,rfl,rfl,rfl⟩ := representation a b c h
  obtain ⟨k,l,hl,hlk,hco',rfl,rfl,rfl⟩ := representation a' b' c' h'
  rw [heron_param,heron_param] at he
  have eq : (i*j*(i+j))^2*(i^2+i*j+j^2) = (k*l*(k+l))^2*(k^2+k*l+l^2) := by exact_mod_cast he
  have hi : 0 < i := by omega
  have hk : 0 < k := by omega
  rcases lt_trichotomy (i^2+i*j+j^2) (k^2+k*l+l^2) with hv|hv|hv
  · exact (exclude squares distinct i j k l hj hji hco hl hlk hco' hv eq).elim
  · have hsq : (i*j*(i+j))^2 = (k*l*(k+l))^2 := by
      rw [hv] at eq
      exact Nat.eq_of_mul_eq_mul_right (by positivity) eq
    obtain ⟨rfl,rfl⟩ := parameters_unique hji hlk ((pow_left_inj₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp hsq) hv
    exact ⟨rfl,rfl,rfl⟩
  · exact (exclude squares distinct k l i j hl hlk hco' hj hji hco hv eq.symm).elim

end OMA.R_oeis_a210484_R1
