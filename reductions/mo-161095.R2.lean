import OMAStatements.S_mo_161095

/-!
# Recovering two Hikorski triples from their minima

Suppose two triples have product `P` and minima `c < r`. Put `S = a+b`,
`T = p+q`, and `g = gcd(c,r)`. The two identities
`P+c = c² S` and `P+r = r² T` give

  `c² (S-T) = (r-c) ((c+r)T-1)`.

For coprime minima, `T < c²` identifies `T` with the inverse of `c+r`
modulo `c²`. For general minima, write `r-c = g²n` and `S-T = nm`.
The normalized sum `s = (c+r)/g` divides `(gn)²m+4`. At fixed trace
gap `L = n(g²+m)`, the inequalities `n > 0` and `m > 8g²` leave
finitely many choices of `n,g,m,s`.

The signed cubics with roots `a,b,-c` and `p,q,-r` differ only in their
quadratic coefficient. Evaluating at the larger maximum shows that it
shares a prime divisor with each entry of the other triple. The two
quadratic discriminants recover the triples in both directions.

The original conjecture is due to Jonny Griffiths. The elementary entry
bounds and equal-minimum argument follow connoranderson's merged
`mo-161095.R1`. See https://mathoverflow.net/questions/161095 and
https://ueaeprints.uea.ac.uk/id/eprint/38238/.
-/

namespace OMA.R_mo_161095_R2

open OMA.S_mo_161095

private theorem bounds {a b c : ℕ} (h : IsNontrivialHT a b c) :
    2 ≤ c ∧ c < b ∧ b ≤ a := by
  obtain ⟨⟨hb, hab, he⟩, hn⟩ := h
  have hb2 : 2 ≤ b := by
    by_contra! hl
    have hb1 : b = 1 := by omega
    subst b
    simp only [Nat.mul_one] at he
    have hc : c = 1 := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos a)
      simpa using he
    exact hn ⟨rfl, hc⟩
  have hc2 : 2 ≤ c := by
    by_contra! hl
    have lim := Nat.mul_le_mul_left (a+b) (show c ≤ 1 by omega)
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hb2
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show 2 ≤ a by omega)
    subst a b
    nlinarith
  have hcb : c < b := by
    by_contra! hl
    nlinarith [Nat.mul_le_mul_left (a+b) hl, Nat.mul_self_le_mul_self hb2]
  exact ⟨hc2, hcb, hab⟩

private theorem product_at_max {a b c : ℕ} (ht : IsNontrivialHT a b c) :
    a*b*c = a^2*(b-c)+a := by
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (bounds ht).2.1.le
  have e := ht.1.2.2
  rw [hv] at e ⊢
  rw [Nat.add_sub_cancel_left]
  nlinarith [congrArg (· * a) e]

private theorem same_min {a b p q c : ℕ} (ht : IsNontrivialHT a b c)
    (hu : IsNontrivialHT p q c) (eq : a*b*c=p*q*c) : (a,b,c)=(p,q,c) := by
  have hc : 0<c := by have := (bounds ht).1; omega
  have hp := Nat.eq_of_mul_eq_mul_right hc eq
  have hs : a+b=p+q := Nat.eq_of_mul_eq_mul_right hc (by rw [ht.1.2.2,hu.1.2.2,hp])
  have hb := ht.1.2.1
  have hq := hu.1.2.1
  zify at hp hs
  have hz : ((a:ℤ)-p)*((a:ℤ)-q)=0 := by linear_combination (a:ℤ)*hs-hp
  rcases mul_eq_zero.mp hz with hz|hz <;>
    obtain ⟨rfl,rfl⟩ : a=p ∧ b=q := by constructor <;> omega
  all_goals rfl

private theorem trace_identity {a b c p q r : ℕ} (ht : IsNontrivialHT a b c)
    (hu : IsNontrivialHT p q r) (eq : a*b*c=p*q*r) :
    (a:ℤ)^2*((a:ℤ)+(b:ℤ)-c-(p+q-r)) =
      ((a:ℤ)-p)*(a-q)*(a+r) := by
  have e1 := ht.1.2.2
  have e2 := hu.1.2.2
  zify at e1 e2 eq
  linear_combination -(a:ℤ)*e1 + (a:ℤ)*e2 + eq

/-- The larger maximum meets all three columns of the cross-gcd table. -/
theorem full_row {a b c p q r : ℕ} (ht : IsNontrivialHT a b c)
    (hu : IsNontrivialHT p q r) (eq : a*b*c=p*q*r) (hpa : p<a) :
    ¬ a.Coprime p ∧ ¬ a.Coprime q ∧ ¬ a.Coprime r := by
  obtain ⟨hr, hrq, hqp⟩ := bounds hu
  have hvw : b-c < q-r := by
    by_contra! hn
    have hle := Nat.mul_le_mul (Nat.pow_le_pow_left hpa.le 2) hn
    rw [product_at_max ht, product_at_max hu] at eq
    omega
  have ha : 0<a := by omega
  have hs := trace_identity ht hu eq
  have hpos : 0 < ((a:ℤ)-p)*(a-q)*(a+r) := by
    have l : (p:ℤ)<a := by exact_mod_cast hpa
    have m : (q:ℤ)≤p := by exact_mod_cast hqp
    exact mul_pos (mul_pos (sub_pos.mpr l) (sub_pos.mpr (m.trans_lt l))) (by positivity)
  have hL : 0 < (a:ℤ)+(b:ℤ)-c-(p+q-r) := by
    exact pos_of_mul_pos_right (hs.symm ▸ hpos) (sq_nonneg _)
  let L := (a+b-c)-(p+q-r)
  have hb := (bounds ht).2.1
  have lpos : 0<L := by dsimp [L]; omega
  have lsmall : L<a-p := by dsimp [L]; omega
  have lc : (L:ℤ) = (a:ℤ)+b-c-(p+q-r) := by dsimp [L]; omega
  have row : a^2*L=(a-p)*(a-q)*(a+r) := by
    zify [show p≤a by omega, show q≤a by omega]
    simpa only [lc] using hs
  have exclude (x : ℕ) (hx : L<x) (hd : x ∣ (a-p)*(a-q)*(a+r))
      (cop : x.Coprime a) : False := by
    rw [←row] at hd
    exact (Nat.not_le_of_lt hx) (Nat.le_of_dvd lpos ((cop.pow_right 2).dvd_of_dvd_mul_left hd))
  refine ⟨fun hp => exclude (a-p) lsmall (by exact ⟨(a-q)*(a+r), by ring⟩) ?_,
    fun hq => exclude (a-q) (by omega) (by exact ⟨(a-p)*(a+r), by ring⟩) ?_,
    fun hr' => exclude (a+r) (by omega) (dvd_mul_left _ _) ?_⟩
  · exact (Nat.coprime_self_sub_left hpa.le).mpr hp.symm
  · exact (Nat.coprime_self_sub_left (by omega)).mpr hq.symm
  · exact Nat.coprime_self_add_left.mpr hr'.symm

/-- The sum of the maxima divides an expression in their gap and the change
in the small offset `b-c`. The identity holds even when the expression vanishes. -/
theorem maximum_divisor {a b c p q r : ℕ} (ht : IsNontrivialHT a b c)
    (hu : IsNontrivialHT p q r) (eq : a*b*c=p*q*r) :
    (a+p:ℤ) ∣ ((a:ℤ)-p)*(((a:ℤ)-p)*((q:ℤ)-r-(b-c))-4) := by
  have e1 := ht.1.2.2
  have e2 := hu.1.2.2
  zify at e1 e2 eq
  refine ⟨2*((a:ℤ)-p)*(b-c+(q-r))-((q:ℤ)-r-(b-c))*(a+p), ?_⟩
  linear_combination 4*(a:ℤ)*e1 - 4*(p:ℤ)*e2 - 4*eq

/-- If the lower entries are `c<r`, write `k=(a+b)-(p+q)`. -/
private theorem min_data {a b c p q r : ℕ} (ht : IsNontrivialHT a b c)
    (hu : IsNontrivialHT p q r) (eq : a*b*c=p*q*r) (hcr : c<r) :
    p+q<a+b ∧ c^2*((a+b)-(p+q)) = (r-c)*((c+r)*(p+q)-1) := by
  have e1 := ht.1.2.2
  have e2 := hu.1.2.2
  have hi : (c:ℤ)^2*((a+b:ℤ)-(p+q)) = ((r:ℤ)-c)*((c+r)*(p+q)-1) := by
    zify at e1 e2 eq
    linear_combination (c:ℤ)*e1-(r:ℤ)*e2+eq
  obtain ⟨hr, hrq, hqp⟩ := bounds hu
  have hc := (bounds ht).1
  have l : (1:ℤ)<((c:ℤ)+r)*(p+q) := by
    have h1 : (2:ℤ)≤c+r := by omega
    have h2 : (2:ℤ)≤p+q := by omega
    nlinarith [mul_le_mul_of_nonneg_left h2 (show 0≤(c:ℤ)+r by positivity)]
  have hp : 0<(p+q:ℕ) := by omega
  have hs : p+q<a+b := by
    have hz := mul_pos (show (0:ℤ)<r-c by omega) (sub_pos.mpr l)
    rw [←hi] at hz
    have := pos_of_mul_pos_right hz (sq_nonneg _)
    omega
  refine ⟨hs, ?_⟩
  have hl : 1≤(c+r)*(p+q) := by exact_mod_cast l.le
  zify [hs.le,hcr.le,hl]
  exact hi

/-- Normalized parameters for the minima. Here `g = gcd(c,r)`,
`r-c = g²n`, and the difference of the coordinate sums is `nm`.
The normalized sum of the minima is a divisor of `g²n²m+4`. -/
theorem midpoint_factors {a b c p q r : ℕ} (ht : IsNontrivialHT a b c)
    (hu : IsNontrivialHT p q r) (eq : a*b*c=p*q*r) (hcr : c<r) :
    let g := c.gcd r
    ∃ n m s t : ℕ, 0 < n ∧ 0 < m ∧ g*n < s ∧
      s*t = (g*n)^2*m+4 ∧
      g*s = c+r ∧ r=c+g^2*n ∧ a+b=p+q+n*m ∧
      m*s+t = 2*g*((a+b)+(p+q)) ∧
      m*(c/g)^2+1=(c+r)*(p+q) := by
  obtain ⟨hs,he⟩ := min_data ht hu eq hcr
  let g := c.gcd r
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ (by have := (bounds ht).1; omega)
  obtain ⟨u,z,hcop,hc,hr⟩ := Nat.exists_coprime c r
  change c=u*g at hc
  change r=z*g at hr
  have e1 := ht.1.2.2
  have e2 := hu.1.2.2
  have recip : r^2*(p+q)+c = c^2*(a+b)+r := by
    nlinarith only [congrArg (· * c) e1, congrArg (· * r) e2, eq]
  have hd : g^2 ∣ r-c := by
    have h1 : g^2 ∣ r^2*(p+q) := by rw [hr]; exact ⟨z^2*(p+q), by ring⟩
    have h2 : g^2 ∣ c^2*(a+b) := by rw [hc]; exact ⟨u^2*(a+b), by ring⟩
    have hz : r-c = r^2*(p+q)-c^2*(a+b) := by omega
    rw [hz]
    exact Nat.dvd_sub h1 h2
  obtain ⟨n,hn⟩ := hd
  have rn : r=c+g^2*n := by omega
  have hnpos : 0<n := by by_contra! e; simp [show n=0 by omega] at rn; omega
  have hzu : z = u+g*n := by
    apply Nat.eq_of_mul_eq_mul_right hg
    calc z*g = c+g^2*n := hr.symm.trans rn
         _ = (u+g*n)*g := by rw [hc]; ring
  have cun : u.Coprime n := by
    rw [hzu, Nat.coprime_self_add_right] at hcop
    exact hcop.of_dvd_right (dvd_mul_left _ _)
  let S := p+q
  let K := (a+b)-(p+q)
  have hmul : u^2*K=n*((c+r)*S-1) := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hg 2)
    calc g^2*(u^2*K) = c^2*K := by rw [hc]; ring
         _ = (r-c)*((c+r)*S-1) := he
         _ = g^2*(n*((c+r)*S-1)) := by rw [hn]; ring
  have hnK : n ∣ K := cun.symm.pow_right 2 |>.dvd_of_dvd_mul_left (hmul ▸ dvd_mul_right n _)
  obtain ⟨m,hm⟩ := hnK
  have hmpos : 0 < m := by
    have hk : 0<K := by dsimp [K]; omega
    by_contra! e
    simp [show m=0 by omega] at hm
    omega
  let s := u+z
  have gs : g*s=c+r := by dsimp [s]; rw [hc,hr]; ring
  have spos : g*n<s := by
    have hu' : 0<u := by by_contra! e; have := (bounds ht).1; simp [show u=0 by omega] at hc; omega
    dsimp [s]; omega
  have hSm : m*u^2+1=g*s*S := by
    rw [hm] at hmul
    have can : u^2*m=(c+r)*S-1 := Nat.eq_of_mul_eq_mul_left hnpos (by
      calc n*(u^2*m) = u^2*(n*m) := by ring
           _ = n*((c+r)*S-1) := hmul)
    have hcpos : 0<c+r := by omega
    have hSpos : 0<S := by dsimp [S]; have := (bounds hu); omega
    have := Nat.mul_pos hcpos hSpos
    rw [gs, mul_comm m]
    omega
  have abS : a+b=S+n*m := by dsimp [S]; dsimp [K] at hm; omega
  have si : s=2*u+g*n := by dsimp [s]; omega
  have ti : ((g:ℤ)*n)^2*m+4 =
      (s:ℤ)*(2*g*((a+b)+(p+q))-m*s) := by
    zify at hSm abS si
    dsimp [S] at hSm abS
    rw [abS]
    linear_combination 4*hSm + ((m:ℤ)*(s-g*n+2*u))*si
  have tnon : 0≤2*(g:ℤ)*((a+b)+(p+q))-m*s := by
    have hle : 0 ≤ (s:ℤ)*(2*g*((a+b)+(p+q))-m*s) := by rw [←ti]; positivity
    exact nonneg_of_mul_nonneg_right hle (by exact_mod_cast (show 0<s by omega))
  let t := 2*g*((a+b)+(p+q))-m*s
  have tn : (t:ℤ)=2*(g:ℤ)*((a+b)+(p+q))-m*s := by
    have ht : m*s≤2*g*((a+b)+(p+q)) := by
      exact_mod_cast (show (m:ℤ)*s≤2*g*((a+b)+(p+q)) by omega)
    simp only [t, Nat.cast_sub ht, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  refine ⟨n,m,s,t,hnpos,hmpos,spos,?_,gs,rn,abS,?_,?_⟩
  · zify
    rw [tn]
    exact ti.symm
  · zify
    rw [tn]
    ring
  · have hquot : c/g=u := Nat.div_eq_of_eq_mul_left hg hc
    rw [hquot, ←gs]
    exact hSm

private theorem splits_of_triple {a b c : ℕ} (ht : IsNontrivialHT a b c) :
    ((a+b)^2 + 4 - 4*c*(a+b)).sqrt^2 + 4*c*(a+b) = (a+b)^2 + 4 := by
  obtain ⟨z,ha⟩ := Nat.exists_eq_add_of_le ht.1.2.1
  have he := ht.1.2.2
  have hsq : z^2+4*c*(a+b)=(a+b)^2+4 := by rw [ha] at he ⊢; nlinarith
  have hsub : (a+b)^2+4-4*c*(a+b)=z^2 := by omega
  rw [hsub,Nat.sqrt_eq']
  exact hsq

private theorem sum_range {a b c : ℕ} (ht : IsNontrivialHT a b c) :
    4*c ≤ a+b ∧ a+b ≤ c^2+2*c := by
  obtain ⟨hc, hb, ha⟩ := bounds ht
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show c+1≤a by omega)
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show c+1≤b by omega)
  have h := ht.1.2.2
  rw [hu,hv] at h ⊢
  have prod : (u+1)*(v+1)+1=c^2 := by nlinarith
  constructor
  · by_contra! e
    have hsq := Nat.pow_le_pow_left (show u+v+3≤2*c by omega) 2
    zify at prod hsq hc
    nlinarith [sq_nonneg ((u:ℤ)-v)]
  · nlinarith [Nat.zero_le (u*v)]

private theorem smaller_sum_lt {a b c p q r : ℕ} (ht : IsNontrivialHT a b c)
    (hu : IsNontrivialHT p q r) (eq : a*b*c=p*q*r) (hcr : c<r) : p+q<c^2 := by
  have upper := (sum_range ht).2
  have hc := (bounds ht).1
  have e1 := ht.1.2.2
  have e2 := hu.1.2.2
  have P : r^2*(p+q)+c=c^2*(a+b)+r := by
    nlinarith only [congrArg (· * c) e1, congrArg (· * r) e2, eq]
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show c+1≤r by omega)
  have hs : c^2+2*c+(j+1)≤r^2 := by rw [hj]; nlinarith [Nat.zero_le (c*j)]
  have hc2 : 1<c^2 := by nlinarith [Nat.pow_le_pow_left hc 2]
  by_contra! h
  nlinarith only [P,Nat.mul_le_mul_left (c^2) upper,Nat.mul_le_mul_left (c^2) hs,
    Nat.mul_le_mul_left (r^2) h,Nat.mul_lt_mul_of_pos_right hc2 (Nat.succ_pos j),hj]

/-- Distinct minima force the product of the two coordinate sums to be nonsquare. -/
theorem sum_product_nonsquare {a b c p q r : ℕ} (ht : IsNontrivialHT a b c)
    (hu : IsNontrivialHT p q r) (eq : a*b*c=p*q*r) (hcr : c<r) (z : ℕ) :
    z^2 ≠ (a+b)*(p+q) := by
  intro hz
  have e1 := ht.1.2.2
  have e2 := hu.1.2.2
  have P : r^2*(p+q)+c=c^2*(a+b)+r := by
    nlinarith only [congrArg (· * c) e1, congrArg (· * r) e2, eq]
  let X : ℤ := (r:ℤ)^2*(p+q)
  let Y : ℤ := (c:ℤ)^2*(a+b)
  let B : ℤ := 2*(c:ℤ)*r*z
  have hd : X-Y=(r:ℤ)-c := by dsimp [X,Y]; zify at P; linarith
  have rect : (X+Y-B)*(X+Y+B)=((r:ℤ)-c)^2 := by
    rw [←hd]
    dsimp [X,Y,B]
    zify at hz
    linear_combination -4*(c:ℤ)^2*(r:ℤ)^2*hz
  have hc := (bounds ht).1
  have hp := bounds hu
  have sum : (1:ℤ)≤p+q := by omega
  have xlow : (r:ℤ)^2≤X := by
    dsimp [X]
    nlinarith only [mul_le_mul_of_nonneg_left sum (sq_nonneg (r:ℤ))]
  have ylow : 0≤Y := by dsimp [Y]; positivity
  have blow : 0≤B := by dsimp [B]; positivity
  have small : ((r:ℤ)-c)^2 < X+Y+B := by
    have hh : (0:ℤ)<c := by omega
    have hr : (0:ℤ)<r-c := by omega
    nlinarith [mul_pos hh hr, sq_pos_of_pos hh]
  have rpos : 0 < ((r:ℤ)-c)^2 := sq_pos_of_pos (by omega)
  have div : X+Y+B ∣ ((r:ℤ)-c)^2 := rect ▸ dvd_mul_left _ _
  exact (not_le_of_gt small) (Int.le_of_dvd rpos div)

private theorem inverseSum_eq {a b c p q r : ℕ} (ht : IsNontrivialHT a b c)
    (hu : IsNontrivialHT p q r) (eq : a*b*c=p*q*r) (hcr : c<r) (cop : c.Coprime r)
    {m : ℕ} (he : m*c^2+1=(c+r)*(p+q)) : (((c+r : ℕ) : ZMod (c^2))⁻¹).val = p+q := by
  let σ := c^2
  have hc : (c+r).Coprime σ := (Nat.coprime_self_add_left.mpr cop.symm).pow_right 2
  have hz := congrArg (fun n : ℕ => (n : ZMod σ)) he
  push_cast at hz
  have hzero : (c:ZMod σ)^2=0 := by
    change (c:ZMod (c^2))^2=0
    rw [←Nat.cast_pow, ZMod.natCast_self]
  rw [hzero,mul_zero,zero_add] at hz
  have iden : (((c+r : ℕ) : ZMod σ)⁻¹) = ((p+q : ℕ) : ZMod σ) := by
    calc
      _ = ((c+r : ℕ) : ZMod σ)⁻¹ * (((c+r : ℕ) : ZMod σ) * ((p+q : ℕ) : ZMod σ)) := by
        push_cast
        rw [←hz,mul_one]
      _ = _ := by
        rw [←mul_assoc,mul_comm _ ((c+r : ℕ) : ZMod σ),ZMod.coe_mul_inv_eq_one _ hc,one_mul]
  exact (congrArg ZMod.val iden).trans (ZMod.val_natCast_of_lt (smaller_sum_lt ht hu eq hcr))

private theorem maximum_order {a b c p q r : ℕ} (ht : IsNontrivialHT a b c)
    (hu : IsNontrivialHT p q r) (eq : a*b*c=p*q*r) (hcr : c<r) : p<a := by
  have hs := (min_data ht hu eq hcr).1
  by_contra! hn
  have hi := trace_identity hu ht eq.symm
  have hb := ht.1.2.1
  have hp := bounds hu
  have htneg : (p:ℤ)+q-r-(a+b-c)<0 := by omega
  have hleft := mul_neg_of_pos_of_neg (sq_pos_of_pos (show (0:ℤ)<p by omega)) htneg
  rw [hi] at hleft
  have hright : 0≤((p:ℤ)-a)*(p-b)*(p+c) := by
    exact mul_nonneg (mul_nonneg (by omega) (by omega)) (by positivity)
  omega

/-- The signed trace gap exceeds nine times the difference of minima. -/
theorem growth {a b c p q r : ℕ} (ht : IsNontrivialHT a b c)
    (hu : IsNontrivialHT p q r) (eq : a*b*c=p*q*r) (hcr : c<r) :
    8*(r-c)<(a+b)-(p+q) := by
  obtain ⟨_, he⟩ := min_data ht hu eq hcr
  have hT := (sum_range hu).1
  have hc := (bounds ht).1
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show c+1≤r by omega)
  have hlt : 8*c^2 < (c+r)*(p+q)-1 := by
    have h := Nat.mul_le_mul_left (c+r) hT
    rw [hj] at h ⊢
    have hpos : 8*c^2+1 < (c+(c+1+j))*(4*(c+1+j)) := by nlinarith
    omega
  have hh := Nat.mul_lt_mul_of_pos_left hlt (show 0<r-c by omega)
  rw [←he] at hh
  exact Nat.lt_of_mul_lt_mul_left (show c^2*(8*(r-c)) < c^2*((a+b)-(p+q)) by
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hh)

/-- The signed trace of any Hikorski triple equals its product modulo 24. -/
theorem product_trace_mod {a b c : ℕ} (ht : IsNontrivialHT a b c) :
    a*b*c+c ≡ a+b [MOD 24] := by
  have lift_mod (d : ℕ) (rule : ∀ x y z : ZMod d,
      (x+y)*z=x*y+1 → x*y*z+z=x+y) : a*b*c+c ≡ a+b [MOD d] := by
    have h := congrArg (fun n : ℕ => (n : ZMod d)) ht.1.2.2
    push_cast at h
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    exact rule _ _ _ h
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 8 3)).mp
    ⟨lift_mod 8 (by decide +kernel),lift_mod 3 (by decide +kernel)⟩

private theorem largeRoot_eq {a b c : ℕ} (ht : IsNontrivialHT a b c) :
    ((a+b) + ((a+b)^2 + 4 - 4*c*(a+b)).sqrt)/2 = a := by
  obtain ⟨z,ha⟩ := Nat.exists_eq_add_of_le ht.1.2.1
  have he := ht.1.2.2
  have hsq : z^2+4*c*(a+b)=(a+b)^2+4 := by rw [ha] at he ⊢; nlinarith
  have hsub : (a+b)^2+4-4*c*(a+b)=z^2 := by omega
  rw [hsub,Nat.sqrt_eq']
  omega

private theorem passes_of {a b c p q r : ℕ} (ht : IsNontrivialHT a b c)
    (hu : IsNontrivialHT p q r) (eq : a*b*c=p*q*r) (hcr : c<r) :
    let S := a+b
    let T := p+q
    let x := (S^2 + 4 - 4*c*S).sqrt
    let y := (T^2 + 4 - 4*r*T).sqrt
    let a := (S + x)/2
    let p := (T + y)/2
    (2 ≤ c ∧ c < r ∧ 4*r ≤ T ∧ T < c^2 ∧
      S+r ≡ T+c [MOD 24] ∧ (S*T).sqrt^2 ≠ S*T ∧
      ¬ a.Coprime p ∧ ¬ a.Coprime (T-p) ∧ ¬ a.Coprime r ∧
      x^2 + 4*c*S = S^2 + 4 ∧ y^2 + 4*r*T = T^2 + 4) := by
  obtain ⟨h1,h2,h3⟩ := full_row ht hu eq (maximum_order ht hu eq hcr)
  have modTrace : a+b+r ≡ p+q+c [MOD 24] := by
    have hh := product_trace_mod ht
    have hk := product_trace_mod hu
    rw [←eq] at hk
    exact (hh.symm.add_right r).trans (by
      rw [add_right_comm]
      exact hk.add_right c)
  dsimp only
  rw [largeRoot_eq ht, largeRoot_eq hu, Nat.add_sub_cancel_left]
  exact ⟨(bounds ht).1,hcr,(sum_range hu).1,smaller_sum_lt ht hu eq hcr, modTrace,
    sum_product_nonsquare ht hu eq hcr _,h1,h2,h3,splits_of_triple ht,splits_of_triple hu⟩

/-- For coprime minima there is just one pair of coordinate sums to test. -/
def H1 : Prop := ∀ c r : ℕ, 2 ≤ c → c < r → c.Coprime r →
  let T := (((c+r : ℕ) : ZMod (c^2))⁻¹).val
  let m := ((c + r) * T - 1) / c^2
  8 < m →
  let S := T + (r - c)*m
  let x := (S^2 + 4 - 4*c*S).sqrt
  let y := (T^2 + 4 - 4*r*T).sqrt
  let a := (S + x)/2
  let p := (T + y)/2
  ¬ (2 ≤ c ∧ c < r ∧ 4*r ≤ T ∧ T < c^2 ∧
    S+r ≡ T+c [MOD 24] ∧ (S*T).sqrt^2 ≠ S*T ∧
    ¬ a.Coprime p ∧ ¬ a.Coprime (T-p) ∧ ¬ a.Coprime r ∧
    x^2 + 4*c*S = S^2 + 4 ∧ y^2 + 4*r*T = T^2 + 4)

/-- For a common divisor greater than one, factor the positive integer
`(gn)²m+4`. Each choice of divisor fixes the minima and both coordinate sums. -/
def H2 : Prop := ∀ g n m s : ℕ, 1 < g → 0 < n → 8 * g^2 < m →
  g * n < s → s ∣ (g * n)^2 * m + 4 →
  let u := (s - g * n) / 2
  let c := g * u
  let r := c + g^2 * n
  let T := (m * u^2 + 1) / (c + r)
  s = 2 * u + g * n → c.gcd r = g → (c + r) * T = m * u^2 + 1 →
  let S := T + n*m
  let x := (S^2 + 4 - 4*c*S).sqrt
  let y := (T^2 + 4 - 4*r*T).sqrt
  let a := (S + x)/2
  let p := (T + y)/2
  ¬ (2 ≤ c ∧ c < r ∧ 4*r ≤ T ∧ T < c^2 ∧
    S+r ≡ T+c [MOD 24] ∧ (S*T).sqrt^2 ≠ S*T ∧
    ¬ a.Coprime p ∧ ¬ a.Coprime (T-p) ∧ ¬ a.Coprime r ∧
    x^2 + 4*c*S = S^2 + 4 ∧ y^2 + 4*r*T = T^2 + 4)

theorem exclude_ordered {a b c p q r : ℕ} (h1 : H1) (h2 : H2)
    (ht : IsNontrivialHT a b c) (hu : IsNontrivialHT p q r)
    (eq : a*b*c=p*q*r) (hcr : c<r) : False := by
  let g := c.gcd r
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ (by have := (bounds ht).1; omega)
  obtain ⟨n,m,s,t,hn,_,hss,hst,hs,hr,hS,_,hT⟩ := midpoint_factors ht hu eq hcr
  change s*t=(g*n)^2*m+4 at hst
  change g*s=c+r at hs
  change r=c+g^2*n at hr
  change m*(c/g)^2+1=(c+r)*(p+q) at hT
  have hm : 8*g^2 < m := by
    have hf : r-c=g^2*n := by omega
    have hk : a+b-(p+q)=n*m := by omega
    have h := growth ht hu eq hcr
    rw [hf,hk] at h
    exact Nat.lt_of_mul_lt_mul_right (show 8*g^2*n < m*n by simpa only [mul_assoc, mul_left_comm, mul_comm] using h)
  have good := passes_of ht hu eq hcr
  by_cases one : g=1
  · have cop : c.Coprime r := one
    rw [one,Nat.div_one] at hT
    have inv := inverseSum_eq ht hu eq hcr cop hT
    have positive := (bounds ht).1
    have powpos : 0<c^2 := by positivity
    have hm' : ((c+r)*(p+q)-1)/c^2=m := Nat.div_eq_of_eq_mul_left powpos (by omega)
    have gap : r-c=n := by simpa [one] using (show r-c=g^2*n by omega)
    apply (h1 c r positive hcr cop)
    · rw [inv,hm']
      simpa [one] using hm
    · simpa only [inv,hm',gap,←hS] using good
  · let u := c/g
    have cg : c=g*u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left c r)).symm
    have hs' : s=2*u+g*n := Nat.eq_of_mul_eq_mul_left hg (by
      calc g*s = c+r := hs
           _ = g*(2*u+g*n) := by rw [hr,cg]; ring)
    have uval : (s-g*n)/2=u := by omega
    have Tval : (m*u^2+1)/(c+r)=p+q :=
      Nat.div_eq_of_eq_mul_right (by omega) hT
    have res := h2 g n m s (by omega) hn hm hss ⟨t,hst.symm⟩
    simp only [uval,←cg,←hr,Tval] at res
    exact res hs' rfl hT.symm (hS ▸ good)

private theorem realize {c S : ℕ} (hc : 2≤c) (hp : 0<S) (hs : (S^2 + 4 - 4*c*S).sqrt^2 + 4*c*S = S^2 + 4) :
    ∃ a b : ℕ, IsNontrivialHT a b c ∧ a+b=S := by
  let z := (S^2+4-4*c*S).sqrt
  change z^2+4*c*S=S^2+4 at hs
  have hprod := Nat.mul_le_mul hc (show 1≤S by omega)
  have hz : z<S := by
    by_contra! e
    nlinarith only [Nat.pow_le_pow_left e 2,hs,hprod]
  have parity (t : ℕ) : t^2%2=t%2 := by
    rw [pow_two,Nat.mul_mod]
    have h := Nat.mod_lt t (by decide : 0<2)
    interval_cases e : t%2 <;> decide
  have par : z%2=S%2 := by
    rw [show 4*c*S=4*(c*S) by ring] at hs
    have hz2 := parity z
    have hs2 := parity S
    omega
  let b := (S-z)/2
  have sum : S=2*b+z := by dsimp [b]; omega
  refine ⟨b+z,b,⟨⟨by omega,by omega,?_⟩,by omega⟩,by omega⟩
  rw [sum] at hs
  nlinarith only [hs]

private theorem refute_pair (root : type_of% @OMA.S_mo_161095.main)
    {c r S T : ℕ} (hc : 2 ≤ c) (hcr : c < r) (hS : 0 < S) (hT : 0 < T)
    (eq : c^2*S+r = r^2*T+c)
    (left : (S^2+4-4*c*S).sqrt^2 + 4*c*S = S^2+4)
    (right : (T^2+4-4*r*T).sqrt^2 + 4*r*T = T^2+4) : False := by
  obtain ⟨a,b,ha,hab⟩ := realize hc hS left
  obtain ⟨p,q,hp,hpq⟩ := realize (by omega) hT right
  rw [←hab,←hpq] at eq
  have e1 := ha.1.2.2
  have e2 := hp.1.2.2
  have he : a*b*c=p*q*r := by
    nlinarith only [eq,congrArg (· * c) e1,congrArg (· * r) e2]
  have h := congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) (root a b c p q r ha hp he)
  exact hcr.ne h

/-- A survivor of either arithmetic test reconstructs a genuine counterexample. -/
theorem of_uniqueness (root : type_of% @OMA.S_mo_161095.main) : H1 ∧ H2 := by
  constructor
  · intro c r hc hcr cop
    dsimp only
    let T := (((c+r : ℕ) : ZMod (c^2))⁻¹).val
    let m := ((c+r)*T-1)/c^2
    intro hm good
    obtain ⟨_,_,low,_,_,_,_,_,_,left,right⟩ := good
    change 4*r≤T at low
    have hpos : 0<T := by omega
    have hpos' : 1≤(c+r)*T := Nat.mul_pos (by omega) hpos
    have hmz := ZMod.mul_val_inv (n:=c^2) ((Nat.coprime_self_add_left.mpr cop.symm).pow_right 2)
    have hz : (((c+r)*T-1 : ℕ) : ZMod (c^2))=0 := by
      rw [Nat.cast_sub hpos',Nat.cast_mul,Nat.cast_one]
      exact sub_eq_zero.mpr hmz
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
    have div : m*c^2+1=(c+r)*T := by
      have hh := Nat.div_mul_cancel hd
      dsimp [m]
      omega
    apply refute_pair root (c:=c) (r:=r) (S:=T+(r-c)*m) (T:=T) hc hcr (Nat.add_pos_left hpos _) hpos _ left right
    have df : r=c+(r-c) := by omega
    nlinarith only [congrArg (· * (r-c)) div,congrArg (fun x => x*((c+r)*T)) df,df]
  · intro g n m s hg hn hm hss hdiv
    dsimp only
    let u := (s-g*n)/2
    let c := g*u
    let r := c+g^2*n
    let T := (m*u^2+1)/(c+r)
    intro parity gcd he good
    change (c+r)*T=m*u^2+1 at he
    obtain ⟨hc,hcr,low,_,_,_,_,_,_,left,right⟩ := good
    change 2≤c at hc
    change c<r at hcr
    change 4*r≤T at low
    have hpos : 0<T := by omega
    apply refute_pair root (c:=c) (r:=r) (S:=T+n*m) (T:=T) hc hcr (Nat.add_pos_left hpos _) hpos _ left right
    dsimp only [r,c] at he ⊢
    zify at he ⊢
    linear_combination -((g:ℤ)^2*n)*he

theorem main : H1 → H2 → type_of% @OMA.S_mo_161095.main := by
  intro h1 h2 a b c p q r ht hu eq
  rcases lt_trichotomy c r with h|h|h
  · exact (exclude_ordered h1 h2 ht hu eq h).elim
  · subst r
    exact same_min ht hu eq
  · exact (exclude_ordered h1 h2 hu ht eq.symm h).elim

end OMA.R_mo_161095_R2
