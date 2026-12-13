import OMAReductions.R_oeis_a066023_R4_H2_R1

namespace A066023.SmallNorm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem bounded_check : ∀ c : Fin 16, ∀ n : Fin 117,
    2 ≤ n.val → 0 < c.val → c.val^2 ≤ 2*n.val → n.val^2 < 4*c.val^3 →
    ∀ e : Fin 59, 0 < e.val → e.val^2 < c.val^3 →
      n.val^2*c.val^3+c.val^2*e.val ≠ n.val^2*e.val^2+2*n.val*e.val+1 := by
  decide +kernel

/-- The exact smaller-carry norm equation has no positive integral solutions. -/
theorem exclude {n c e : ℤ} (hn : 2 ≤ n) (hc : 0 < c) (he : 0 < e)
    (horder : c^2 ≤ 2*n) (hnorm : n^2*(c^3-e^2)=(2*n-c^2)*e+1) : False := by
  have hn₀ : 0 < n := by omega
  have hPos : 0 < c^3-e^2 := by
    by_contra! h
    have hLeft := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg n) h
    have hRight := mul_nonneg (sub_nonneg.mpr horder) he.le
    omega
  have hLower : n^2 ≤ n^2*(c^3-e^2) := by
    have h := mul_le_mul_of_nonneg_left (show 1 ≤ c^3-e^2 by omega) (sq_nonneg n)
    simpa only [mul_one] using h
  have hCe : 1 ≤ c^2*e := by
    have h : 0 < c^2*e := by positivity
    omega
  have hMult : n*n ≤ n*(2*e) := by nlinarith only [hLower, hCe, hnorm]
  have hNE := le_of_mul_le_mul_left hMult hn₀
  have hN : n^2 < 4*c^3 := by
    have hSq := pow_le_pow_left₀ hn₀.le hNE 2
    nlinarith only [hSq, hPos]
  have hC : c < 16 := by
    have hSq := pow_le_pow_left₀ (sq_nonneg c) horder 2
    have hProduct : c^3*c < c^3*16 := by nlinarith only [hSq, hN]
    exact lt_of_mul_lt_mul_left hProduct (show 0 ≤ c^3 by positivity)
  have hCub : c^3 ≤ 3375 := by
    have h := pow_le_pow_left₀ hc.le (show c ≤ 15 by omega) 3
    norm_num at h
    exact h
  have hNb : n < 117 := by
    by_contra! h
    have hSq := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 117) h 2
    nlinarith only [hSq, hN, hCub]
  have hEb : e < 59 := by
    by_contra! h
    have hSq := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 59) h 2
    nlinarith only [hSq, hPos, hCub]
  let i : Fin 16 := ⟨c.toNat, by omega⟩
  let j : Fin 117 := ⟨n.toNat, by omega⟩
  let k : Fin 59 := ⟨e.toNat, by omega⟩
  have hCheck := bounded_check i j
  have hInt : n^2*c^3+c^2*e=n^2*e^2+2*n*e+1 := by
    linear_combination hnorm
  dsimp [i,j,k] at hCheck
  have hcCast : (c.toNat : ℤ)=c := Int.toNat_of_nonneg hc.le
  have hnCast : (n.toNat : ℤ)=n := Int.toNat_of_nonneg hn₀.le
  have heCast : (e.toNat : ℤ)=e := Int.toNat_of_nonneg he.le
  have hOrderNat : c.toNat^2 ≤ 2*n.toNat := by
    exact_mod_cast (show (c.toNat : ℤ)^2 ≤ 2*(n.toNat : ℤ) by rwa [hcCast, hnCast])
  have hNNat : n.toNat^2 < 4*c.toNat^3 := by
    exact_mod_cast (show (n.toNat : ℤ)^2 < 4*(c.toNat : ℤ)^3 by rwa [hnCast, hcCast])
  have hENat : e.toNat^2 < c.toNat^3 := by
    exact_mod_cast (show (e.toNat : ℤ)^2 < (c.toNat : ℤ)^3 by rw [heCast, hcCast]; omega)
  apply hCheck (by omega) (by omega) hOrderNat hNNat k (by dsimp [k]; omega) hENat
  apply Int.ofNat_inj.mp
  push_cast
  rwa [hcCast, hnCast, heCast]

end A066023.SmallNorm

namespace A066023.ComplementGap

private theorem shifted_norm {n d c : ℤ} (hn : 2 ≤ n) (hd : 0 < d)
    (h : n*d^2+1 = c*(n^3+d)) :
    ∃ e : ℤ, 0 < c ∧ 0 < e ∧ e = d^2-c*n^2 ∧ n*e+1 = c*d ∧
      n^2*(c^3-e^2) = (2*n-c^2)*e+1 ∧ 2*n < c^2 ∧ c^3 < e^2 ∧
      n^9 < d^7 ∧ (∀ q : ℤ, c = q^2 → n < c ∧ 16*n^10 < d^6) := by
  have hn₀ : 0 < n := by omega
  have hnd : 0 < n^3+d := by positivity
  have hc : 0 < c := by
    by_contra! hc
    have hneg := mul_nonpos_of_nonpos_of_nonneg hc hnd.le
    have hpos : 0 < n*d^2+1 := by positivity
    omega
  let e := d^2-c*n^2
  have hse : d^2 = c*n^2+e := by dsimp [e]; ring
  have hfirst : n*e+1 = c*d := by dsimp [e]; linear_combination h
  have he : 0 < e := by
    by_contra! he
    have hne := mul_nonpos_of_nonneg_of_nonpos hn₀.le he
    have hcd := mul_nonneg (show 0 ≤ c-1 by omega) (show 0 ≤ d-1 by omega)
    have hsum : c+d ≤ 2 := by nlinarith
    have hc1 : c = 1 := by omega
    have hd1 : d = 1 := by omega
    rw [hc1, hd1] at h
    nlinarith
  have hsquared : (n*e+1)^2 = (c*d)^2 := by rw [hfirst]
  have hsecond : n^2*(c^3-e^2) = (2*n-c^2)*e+1 := by
    linear_combination -hsquared - c^2*hse
  have horder : 2*n < c^2 := by
    by_contra! horder
    exact A066023.SmallNorm.exclude hn hc he horder hsecond
  have hdifference : e ≤ (c^2-2*n)*e := by
    have := mul_le_mul_of_nonneg_right (show 1 ≤ c^2-2*n by omega) he.le
    simpa using this
  have heOne : 1 < e := by
    by_contra! heSmall
    have heEq : e = 1 := by omega
    have hcTwo : 1 < c := by
      by_contra! hcSmall
      have hcEq : c = 1 := by omega
      rw [hcEq] at horder
      norm_num at horder
      omega
    have hcCube := pow_lt_pow_left₀ hcTwo (by decide : (0:ℤ) ≤ 1) (by decide : 3 ≠ 0)
    norm_num at hcCube
    have hpos : 0 < n^2*(c^3-e^2) := by
      rw [heEq]
      exact mul_pos (pow_pos hn₀ _) (by simpa using sub_pos.mpr hcCube)
    nlinarith only [hsecond, hdifference, heEq, hpos]
  have hneg : c^3 < e^2 := by
    by_contra! hce
    have := mul_nonneg (sq_nonneg n) (sub_nonneg.mpr hce)
    nlinarith only [this, hsecond, hdifference, heOne]
  have hnormLower : n^2 ≤ n^2*(e^2-c^3) := by
    have := mul_nonneg (sq_nonneg n) (show 0 ≤ e^2-c^3-1 by omega)
    nlinarith only [this]
  have hcE : n^2 < c^2*e := by
    nlinarith only [hnormLower, hsecond, mul_nonneg hn₀.le he.le]
  have h3 : n^3 < c^3*d := by
    have := mul_lt_mul_of_pos_left hcE hn₀
    have heq := congrArg (fun z : ℤ => c^2*z) hfirst
    nlinarith only [this, heq, sq_nonneg c]
  have hcd : c*n^2 < d^2 := by omega
  have hcube := pow_lt_pow_left₀ hcd (show 0 ≤ c*n^2 by positivity) (by decide : 3 ≠ 0)
  have hnine : n^9 < d^7 := calc
    n^9 = n^3*n^6 := by ring
    _ < (c^3*d)*n^6 := mul_lt_mul_of_pos_right h3 (pow_pos hn₀ _)
    _ = (c*n^2)^3*d := by ring
    _ < (d^2)^3*d := mul_lt_mul_of_pos_right hcube hd
    _ = d^7 := by ring
  refine ⟨e, hc, he, rfl, hfirst, hsecond, horder, hneg, hnine, ?_⟩
  intro q hq
  let b : ℤ := |q^3|
  have hb : 0 ≤ b := abs_nonneg _
  have hbsq : b^2 = c^3 := by dsimp [b]; rw [sq_abs, hq]; ring
  have hbe : b < e := by
    by_contra! heb
    have := pow_le_pow_left₀ he.le heb 2
    nlinarith only [this, hbsq, hneg]
  have heSep : e ≤ e^2-c^3 := by
    have hbUpper : b ≤ e-1 := by omega
    have hpow := pow_le_pow_left₀ hb hbUpper 2
    nlinarith only [hpow, hbsq, heOne]
  have hm := mul_le_mul_of_nonneg_left heSep (sq_nonneg n)
  have hmul : (n^2+2*n)*e < c^2*e := by nlinarith only [hm, hsecond]
  have hcSq := lt_of_mul_lt_mul_right hmul he.le
  have hnc : n < c := by
    by_contra! hcn
    have := pow_le_pow_left₀ hc.le hcn 2
    nlinarith only [this, hcSq, hn₀]
  let a : ℤ := |q|
  have haSq : a^2 = c := by dsimp [a]; rw [sq_abs, hq]
  have ha : 0 < a := by
    by_contra! hzero
    have h := le_antisymm hzero (abs_nonneg q)
    rw [h] at haSq
    norm_num at haSq
    omega
  let x : ℤ := 2*a*n^2
  let s : ℤ := |2*n*d-c|
  have hx : 0 ≤ x := by positivity
  have hs : 0 ≤ s := abs_nonneg _
  have hdisc : s^2=x^2+a^4-4*n := by
    dsimp [s,x]
    rw [sq_abs]
    linear_combination 4*n*h - (4*n^4+c+a^2)*haSq
  have hFourth := congrArg (fun z : ℤ => z^2) haSq
  have hconst : 0 < a^4-4*n := by
    have := mul_nonneg (show 0 ≤ n-2 by omega) hn₀.le
    nlinarith only [this, hFourth, hcSq]
  have hxs : x < s := by
    by_contra! h
    have := pow_le_pow_left₀ hs h 2
    nlinarith only [this, hdisc, hconst]
  have hThird : 4*n^2 < a^3 := by
    by_contra! hThird
    have hstep := pow_le_pow_left₀ (show 0 ≤ x+1 by omega) (show x+1 ≤ s by omega) 2
    have hmul := mul_le_mul_of_nonneg_right hThird ha.le
    dsimp [x] at hstep hdisc
    nlinarith only [hstep, hmul, hdisc, hn₀]
  have hThirdSq := pow_lt_pow_left₀ hThird (show 0 ≤ 4*n^2 by positivity)
    (by decide : 2 ≠ 0)
  have haCube := congrArg (fun z : ℤ => z^3) haSq
  have hSquareGap : 16*n^4 < c^3 := by nlinarith only [hThirdSq, haCube]
  refine ⟨hnc, ?_⟩
  calc
    16*n^10 = (16*n^4)*n^6 := by ring
    _ < c^3*n^6 := mul_lt_mul_of_pos_right hSquareGap (pow_pos hn₀ 6)
    _ = (c*n^2)^3 := by ring
    _ < (d^2)^3 := hcube
    _ = d^6 := by ring

private theorem deficit_bound {n a A m d : ℤ} (hn : 2 ≤ n) (ha : 0 < a)
    (hm : 0 < m) (hd : 0 < d) (hA : A+a=n^2) (had : A*d+m=a*n^3)
    (hnine : n^9<d^7) : n^2<128*a^7 := by
  have hn₀ : 0 < n := by omega
  by_cases hsmall : 2*a ≤ n^2
  · have hAd : n^2*d ≤ 2*(A*d) := by
      have := mul_nonneg (show 0 ≤ 2*A-n^2 by omega) hd.le
      nlinarith
    have hNd : n^2*d < n^2*(2*a*n) := by nlinarith only [hAd, hm, had]
    have hd' := lt_of_mul_lt_mul_left hNd (sq_nonneg n)
    have hpow := pow_lt_pow_left₀ hd' hd.le (by decide : 7 ≠ 0)
    have hboth : n^2*n^7 < (128*a^7)*n^7 := by nlinarith only [hpow, hnine]
    exact lt_of_mul_lt_mul_right hboth (by positivity)
  · have haSix := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 1) (show 1 ≤ a by omega) 6
    norm_num at haSix
    have haSeven := mul_nonneg ha.le (show 0 ≤ a^6-1 by omega)
    nlinarith only [hsmall, haSeven, ha]

private structure Chart (n A L D m : ℕ) : Prop where
  base : 1<n
  carryLower : n+2≤A
  carryUpper : A<n^2
  residuePositive : 0<L
  residueUpper : L<A
  primitive : A.Coprime L
  nondivisible : ¬ n∣m
  leftCarry : A*D+m=n^5
  rightCarry : L*D=m*n^2+1
  complementLower : n^3<D
  complementUpper : D<n^4
  homogeneous : (A*n^2+L)∣A^7+L^7
  aboveBase : n < m
  belowCube : m < n^3
  original : (n^7+1)∣(m^7+1)

private structure Shifted (n A D : ℕ) (d c e : ℤ) : Prop where
  shiftPositive : 0<d
  quotientPositive : 0<c
  residuePositive : 0<e
  shift : (D:ℤ)=(n:ℤ)^3+d
  division : (n:ℤ)*d^2+1=c*(D:ℤ)
  quadratic : e=d^2-c*(n:ℤ)^2
  firstCarry : (n:ℤ)*e+1=c*d
  norm : (n:ℤ)^2*(c^3-e^2)=(2*(n:ℤ)-c^2)*e+1
  quotientRange : 2*(n:ℤ)<c^2
  normDirection : c^3<e^2
  complementGap : (n:ℤ)^9<d^7
  carryGap : (n:ℤ)^2<128*((n:ℤ)^2-(A:ℤ))^7

theorem dispatch {n A L D m : ℕ} (hn : 1<n) (hAlo : n+2≤A) (hAhi : A≤n^2)
    (hL : 0<L) (hLA : L<A) (hprim : A.Coprime L) (hndv : ¬ n∣m)
    (hl : A*D+m=n^5) (hr : L*D=m*n^2+1) (hD : D<n^4)
    (hhom : (A*n^2+L)∣A^7+L^7) (hm : n < m) (ht : m < n^3)
    (hroot : n^7+1∣m^7+1) :
    ∃ d c e : ℤ, Chart n A L D m ∧ Shifted n A D d c e ∧
      (∀ q : ℤ, c = q^2 → (n:ℤ) < c ∧ 16*(n:ℤ)^10 < d^6) := by
  have hA' : A<n^2 := by
    by_contra! hA
    have heq : A=n^2 := le_antisymm hAhi hA
    have hnd : n∣A := by rw [heq]; exact dvd_pow dvd_rfl (by decide)
    have hnd5 : n∣n^5 := dvd_pow dvd_rfl (by decide)
    exact hndv ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hnd D)).mpr (hl ▸ hnd5))
  have hnZ : (2:ℤ) ≤ n := by exact_mod_cast (show 2≤n by omega)
  have hAZ : (A:ℤ)<(n:ℤ)^2 := by exact_mod_cast hA'
  have hA₀ : 0 < (A:ℤ) := by exact_mod_cast (show 0<A by omega)
  have hm₀ : 0 < (m:ℤ) := by exact_mod_cast (show 0 < m by omega)
  have hmZ : (m:ℤ)<(n:ℤ)^3 := by exact_mod_cast ht
  have hlZ : (A:ℤ)*(D:ℤ)+m=(n:ℤ)^5 := by exact_mod_cast hl
  have hrZ : (L:ℤ)*(D:ℤ)=m*(n:ℤ)^2+1 := by exact_mod_cast hr
  let d : ℤ := (D:ℤ)-(n:ℤ)^3
  let a : ℤ := (n:ℤ)^2-(A:ℤ)
  have ha : 0 < a := sub_pos.mpr hAZ
  have hAd : (A:ℤ)*d+(m:ℤ)=a*(n:ℤ)^3 := by
    dsimp [a, d]
    linear_combination hlZ
  have had : 0 < (A:ℤ)*d := by
    have hm' := mul_le_mul_of_nonneg_right (show 1≤a by omega)
      (show 0≤(n:ℤ)^3 by positivity)
    linarith
  have hd : 0 < d := by
    by_contra! hd
    have := mul_nonpos_of_nonneg_of_nonpos hA₀.le hd
    omega
  have hdNat : n^3<D := by
    have : (n:ℤ)^3 < (D:ℤ) := sub_pos.mp hd
    exact_mod_cast this
  let c : ℤ := (A:ℤ)*(n:ℤ)^2+(L:ℤ)-(n:ℤ)^4+(n:ℤ)*d
  have heq : (n:ℤ)*d^2+1=c*((n:ℤ)^3+d) := by
    dsimp [c, d]
    linear_combination -((n:ℤ)^2*hlZ+hrZ)
  obtain ⟨e, hc, he, hee, hres, hnorm, hrange, hdirection, hnine, hsquare⟩ :=
    shifted_norm hnZ hd heq
  have hdef := deficit_bound hnZ ha hm₀ hd (by dsimp [a]; ring) hAd hnine
  have hshift : (D:ℤ)=(n:ℤ)^3+d := by dsimp [d]; ring
  refine ⟨d, c, e, ⟨hn, hAlo, hA', hL, hLA, hprim, hndv, hl, hr, hdNat, hD,
    hhom, hm, ht, hroot⟩,
    ⟨hd, hc, he, hshift, ?_, hee, hres, hnorm, hrange, hdirection, hnine, hdef⟩, hsquare⟩
  rwa [hshift]

end A066023.ComplementGap

namespace OMA.R_oeis_a066023_R4_H2_R1_H2_R1

open A066023.ComplementGap

/-- A square second carry has a strict gap above the cubic complement scale. -/
def H1 : Prop :=
  ∀ (n A L D m : ℕ) (d c e q : ℤ), Chart n A L D m → Shifted n A D d c e →
    c = q^2 → (n:ℤ) < c → 16*(n:ℤ)^10 < d^6 → False

/-- A nonsquare second carry retains the signed cubic norm and seventh-power gap. -/
def H2 : Prop :=
  ∀ (n A L D m : ℕ) (d c e : ℤ), Chart n A L D m → Shifted n A D d c e →
    (∀ q : ℤ, c ≠ q^2) → False

theorem main : H1 → H2 → OMA.R_oeis_a066023_R4_H2_R1.H2 := by
  intro low high n A L D m hn hAlo hAhi hL hLA hprim hndv hl hr hD hhom hm ht hroot
  obtain ⟨d, c, e, chart, shifted, further⟩ :=
    dispatch hn hAlo hAhi hL hLA hprim hndv hl hr hD hhom hm ht hroot
  by_cases hcarry : ∃ q : ℤ, c = q^2
  · obtain ⟨q, heq⟩ := hcarry
    obtain ⟨hHeight, hGap⟩ := further q heq
    exact low n A L D m d c e q chart shifted heq hHeight hGap
  · exact high n A L D m d c e chart shifted (not_exists.mp hcarry)

end OMA.R_oeis_a066023_R4_H2_R1_H2_R1
