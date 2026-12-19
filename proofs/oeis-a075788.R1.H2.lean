import OMAReductions.R_oeis_a075788_R1
import Mathlib

/-
# Thirteen equations of Lebesgue–Nagell type

The exclusions in R1.H2 are classical (Cohn, 1993, Mignotte and de
Weger, 1996, and Bugeaud, Mignotte and Siksek, 2006, as detailed in
the parent reduction). This proof uses a bounded multiplier, elementary
quadratic arithmetic and finite obstructions.

* Colliding two points in a rectangle supplies a primitive pair and
  an auxiliary element of norm d^p with d ≤ 19. For each prime dividing d
  a local witness makes the eighth or tenth power of the auxiliary
  element a p-th power. The trace recurrence handles the split primes.
* In the ordinary case a 2-adic power calculation restricts p. A finite
  sieve of Lucas coefficients eliminates the surviving exponent classes.
* For D = 86 and p = 5, classify the bounded norm elements and descend
  to two explicit quintic forms. A common order of rank five realizes
  both forms. Its unit rank bounds the possible images in a vector space
  over the field of order 23. Compare discrete logarithms modulo 139
  with directions modulo 23² using four explicit independent units.
-/

namespace LN
namespace Extraction

/-- Prove divisibility by showing that the reduced denominator is a unit. -/
private theorem reduceDen {d x : ℤ} (hd : d ≠ 0)
    (h : ∀ t n m : ℤ, t ≠ 0 → d = t*n → x = t*m → IsCoprime n m → IsUnit n) :
    d ∣ x := by
  let t : ℤ := d.gcd x
  have ht := Int.gcd_pos_of_ne_zero_left x hd
  have ht' : t ≠ 0 := by unfold t; exact_mod_cast ht.ne'
  have hn : d = t * (d/t) := (Int.mul_ediv_cancel' (Int.gcd_dvd_left d x)).symm
  have hm : x = t * (x/t) := (Int.mul_ediv_cancel' (Int.gcd_dvd_right d x)).symm
  have hc : IsCoprime (d/t) (x/t) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_div_gcd_div_gcd ht)
  have he := h t (d/t) (x/t) ht' hn hm hc
  exact hn.symm ▸ hm.symm ▸ mul_dvd_mul_left t (show d/t ∣ x/t from he.dvd)

private theorem divRadical (d x g : ℤ) (hd : d ≠ 0) (hs : Squarefree g)
    (h : d^2 ∣ g*x^2) : d ∣ x := by
  apply reduceDen hd
  intro t n m ht hn hm hc
  obtain ⟨c,hc'⟩ := h
  rw [hn,hm] at hc'
  have hh : n^2 ∣ g*m^2 := by
    refine ⟨c, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 ht)
    linear_combination hc'
  have hu : n^2 ∣ g := hc.pow.dvd_of_dvd_mul_right hh
  exact hs n (by simpa [sq] using hu)

private theorem evenBoth (g r s a : ℤ) (hmod : g % 4 = 2)
    (h : r^2 = g*s^2 + 4*a) : 2 ∣ r ∧ 2 ∣ s := by
  obtain ⟨k,hk⟩ : ∃ k : ℤ, g = 4*k+2 := ⟨g/4, by omega⟩
  have hr : 2 ∣ r := by
    by_contra hn
    have := Int.sq_mod_four_eq_one_of_odd (Int.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hn))
    rw [h,hk,add_mul,mul_assoc] at this
    omega
  have hsq : r^2 % 4 = 0 := Int.emod_eq_zero_of_dvd (by
    simpa using pow_dvd_pow_of_dvd hr 2)
  refine ⟨hr, ?_⟩
  by_contra hn
  have := Int.sq_mod_four_eq_one_of_odd (Int.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hn))
  rw [h,hk,add_mul,mul_assoc] at hsq
  omega

-- If the trace divided by d has reduced denominator n, the same denominator
-- occurs to the p-th power in the trace of the p-th power.
private theorem traceDen (u : ℕ → ℤ) (d a : ℤ) (hd : d ≠ 0)
    (hu : ∀ i, u (i+2) = u 1 * u (i+1) - d^2*a*u i)
    {p : ℕ} (hp : 0 < p) (h : d^p ∣ u p) : d ∣ u 1 := by
  apply reduceDen hd
  intro t n m ht hn hm hc
  have step (i : ℕ) : ∃ w k : ℤ, u i = t^i*w ∧
      u (i+1) = t^(i+1)*(m^(i+1)+n*k) := by
    induction i with
    | zero => exact ⟨u 0,0,by simp,by simpa using hm⟩
    | succ i ih =>
      obtain ⟨w,k,hw,hk⟩ := ih
      refine ⟨_, m*k-n*a*w,hk,?_⟩
      rw [hu, hm, hn, hk, hw]
      simp only [pow_succ]
      ring
  obtain ⟨w,k,_,hk⟩ := step (p-1)
  rw [Nat.sub_add_cancel hp] at hk
  obtain ⟨b,hb⟩ := h
  rw [hn,mul_pow, hk,mul_assoc (t^p)] at hb
  have hh := mul_left_cancel₀ (pow_ne_zero p ht) hb
  refine hc.pow_right.isUnit_of_dvd (show n ∣ m^p from ?_)
  rw [show m^p = n^p*b-n*k by linarith only [hh]]
  exact dvd_sub ((dvd_pow_self _ hp.ne').mul_right _) (dvd_mul_right _ _)

private theorem divTrace {g d a : ℤ} (Z : Zsqrtd g) (hd : d ≠ 0) (hn : Z.norm = d^2*a)
    {p : ℕ} (hp : 0 < p) (h : d^p ∣ (Z^p).re) : d ∣ 2*Z.re := by
  let u := fun i : ℕ => 2 * (Z^i).re
  have hu (i : ℕ) : u (i+2) = u 1 * u (i+1) - d^2*a*u i := by
    rw [← hn, show u 1 = 2 * Z.re by simp [u]]
    simp only [u, pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.norm_def]
    ring
  simpa [u] using traceDen u d a hd hu hp (show d^p ∣ u p from h.mul_left 2)

private theorem scaleIntegral {g d a : ℤ} (Z : Zsqrtd g) (hs : Squarefree g)
    (hmod : g % 4 = 2) (hd : d ≠ 0) (h : Z.norm = d^2*a)
    {p : ℕ} (hp : 0 < p) (hpow : d^p ∣ (Z^p).re) :
    (d:Zsqrtd g) ∣ Z := by
  have hn : Z.re^2 - g*Z.im^2 = d^2*a := by
    rw [Zsqrtd.norm_def] at h
    linear_combination h
  rw [Zsqrtd.intCast_dvd]
  obtain ⟨r, hr'⟩ := divTrace Z hd h hp hpow
  obtain ⟨s,hs'⟩ := divRadical d (2*Z.im) g hd hs (by
    refine ⟨r^2-4*a, ?_⟩
    linear_combination (2*Z.re+d*r)*hr' - 4*hn)
  have he : r^2 = g*s^2 + 4*a := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hd)
    linear_combination 4*hn - (2*Z.re+d*r)*hr' + g*(2*Z.im+d*s)*hs'
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := evenBoth g r s a hmod he
  rw [hu] at hr'
  rw [hv] at hs'
  exact ⟨⟨u, by linarith⟩, ⟨v, by linarith⟩⟩

end Extraction

/-- A quotient with an integral positive power is itself integral in this order. -/
theorem extract {g : ℤ} (hg : 0 < g) (hs : Squarefree g.natAbs) (h2 : g % 4 = 2)
    {p : ℕ} (hp : 0 < p) (b c γ : Zsqrtd (-g)) (hc : c ≠ 0) (h : b^p = γ * c^p) :
    ∃ z : Zsqrtd (-g), γ = z^p := by
  let d := c.norm
  let Z := b * star c
  have hd : d ≠ 0 := mt (Zsqrtd.norm_eq_zero_iff (neg_neg_of_pos hg) c).mp hc
  have hh : Z^p = (↑(d^p) : Zsqrtd (-g)) * γ := by
    unfold Z d
    rw [mul_pow, h, Int.cast_pow, Zsqrtd.norm_eq_mul_conj, mul_pow]
    ring
  have hn : d^2 ∣ Z.norm := by
    have hu := congrArg Zsqrtd.norm hh
    have hZ : (Z^p).norm = Z.norm^p :=
      map_pow (Zsqrtd.normMonoidHom : Zsqrtd (-g) →* ℤ) Z p
    rw [hZ,Zsqrtd.norm_mul _ γ,Zsqrtd.norm_intCast,← mul_pow,← sq] at hu
    exact (Int.pow_dvd_pow_iff hp.ne').mp ⟨_,hu⟩
  have hr : d^p ∣ (Z^p).re := by
    rw [hh]
    simpa only [Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, mul_zero, zero_mul,
      add_zero] using dvd_mul_right (d^p) γ.re
  obtain ⟨a,ha⟩ := hn
  have hsf : Squarefree (-g) := Int.squarefree_natAbs.mp (by simpa using hs)
  obtain ⟨z,hz⟩ := Extraction.scaleIntegral Z hsf (by omega) hd ha hp hr
  rw [hz,mul_pow,← Int.cast_pow] at hh
  refine ⟨z,?_⟩
  apply Zsqrtd.ext
  · have hh' := congrArg Zsqrtd.re hh.symm
    apply mul_left_cancel₀ (pow_ne_zero p hd)
    simpa only [Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, mul_zero, zero_mul,
      add_zero] using hh'
  · have hh' := congrArg Zsqrtd.im hh.symm
    apply mul_left_cancel₀ (pow_ne_zero p hd)
    simpa only [Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, zero_mul, add_zero] using hh'

theorem descend {g : ℤ} (hg : 0 < g) (hs : Squarefree g.natAbs) (h2 : g % 4 = 2)
    {p e : ℕ} (hp : p.Prime) (he : p.Coprime e)
    (α ρ G γ : Zsqrtd (-g)) (ha : α ≠ 0) (hr : ρ^p = α*γ) (h : α^e = G^p) :
    ∃ z : Zsqrtd (-g), γ = z^p := by
  obtain ⟨u,_,hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime he.symm hp.one_lt
  let v := e*u/p
  have huv : e*u = 1+v*p := by
    rw [mul_comm v,← hu]
    exact (Nat.mod_add_div _ _).symm
  have hG : (G^u)^p = α*(α^v)^p := by
    rw [← pow_mul, mul_comm u, pow_mul, ← h, ← pow_mul, huv, pow_add, pow_one, pow_mul]
  have hne : G^u ≠ 0 := by
    intro heq
    have hpow : α^(e*u) = 0 := by
      rw [pow_mul,h,← pow_mul,mul_comm,pow_mul,heq,zero_pow hp.ne_zero]
    have hn := congrArg Zsqrtd.norm hpow
    have hc : (α^(e*u)).norm = α.norm^(e*u) :=
      map_pow (Zsqrtd.normMonoidHom : Zsqrtd (-g) →* ℤ) α _
    rw [hc,Zsqrtd.norm_zero] at hn
    exact pow_ne_zero _ (mt (Zsqrtd.norm_eq_zero_iff (neg_neg_of_pos hg) α).mp ha) hn
  refine extract hg hs h2 hp.pos (ρ*α^v) (G^u) γ hne ?_
  rw [mul_pow,hr,hG]
  ring

end LN

namespace LN
namespace Multiplier

/-- The box of possible pairs contains more than z points. -/
private theorem box (H z : ℤ) (hH : 0 < H) (hz : 0 < z) :
    ∃ m n : ℤ, 0 ≤ m ∧ 0 ≤ n ∧ m^2 ≤ H*z ∧ H*n^2 ≤ z ∧ z < (m+1)*(n+1) := by
  let m : ℤ := ((H*z).toNat.sqrt : ℤ)
  let n : ℤ := m / H
  have hm : 0 ≤ m := by unfold m; positivity
  have hn : 0 ≤ n := Int.ediv_nonneg hm hH.le
  have hm1 : m^2 ≤ H*z := by
    calc
      m^2 ≤ ((H*z).toNat : ℤ) := by
        unfold m
        exact_mod_cast Nat.sqrt_le' (H*z).toNat
      _ = H*z := Int.toNat_of_nonneg (by positivity)
  have hm2 : H*z < (m+1)^2 := by
    calc
      H*z = ((H*z).toNat : ℤ) := (Int.toNat_of_nonneg (by positivity)).symm
      _ < (m+1)^2 := by
        unfold m
        exact_mod_cast Nat.lt_succ_sqrt' (H*z).toNat
  refine ⟨m, n, hm, hn, hm1, ?_, ?_⟩
  · have he : H*n ≤ m := by rw [mul_comm]; exact Int.ediv_mul_le m hH.ne'
    have h : (H*n)^2 ≤ m^2 := sq_le_sq' ((neg_nonpos.mpr hm).trans (mul_nonneg hH.le hn)) he
    apply le_of_mul_le_mul_left _ hH
    linarith only [hm1, h]
  · have he : m+1 ≤ H*(n+1) := by
      unfold n
      linarith only [Int.emod_add_mul_ediv m H, Int.emod_lt_of_pos m hH]
    have h := mul_le_mul_of_nonneg_left he (show 0 ≤ m+1 by omega)
    apply lt_of_mul_lt_mul_left _ hH.le
    linarith only [hm2, h]

/-- A collision modulo z gives j = ky + sz with both j and k small. -/
private theorem collision (H y z : ℤ) (hH : 0 < H) (hz : 0 < z) :
    ∃ k s : ℤ, ((k*y+s*z) ≠ 0 ∨ k ≠ 0) ∧ (k*y+s*z)^2 ≤ H*z ∧ H*k^2 ≤ z := by
  obtain ⟨m, n, hm, hn, hm1, hn1, hc⟩ := box H z hH hz
  let S := Finset.Icc 0 m ×ˢ Finset.Icc 0 n
  let T := Finset.Ico 0 z
  let f : ℤ × ℤ → ℤ := fun t => (t.1-t.2*y)%z
  have hcard : T.card < S.card := by
    simp only [S, T, Finset.card_product, Int.card_Icc, Int.card_Ico, sub_zero]
    rw [← Int.ofNat_lt, Nat.cast_mul, Int.toNat_of_nonneg hz.le,
      Int.toNat_of_nonneg (show 0 ≤ m+1 by omega), Int.toNat_of_nonneg (show 0 ≤ n+1 by omega)]
    exact hc
  have hf : Set.MapsTo f (↑S) (↑T) := by
    intro t _
    exact Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hz.ne', Int.emod_lt_of_pos _ hz⟩
  obtain ⟨p, hp, q, hq, hpq, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hf
  simp only [S, Finset.mem_product, Finset.mem_Icc] at hp hq
  have he' : (p.1-p.2*y) ≡ (q.1-q.2*y) [ZMOD z] := he
  obtain ⟨s, hs⟩ := Int.modEq_iff_dvd.mp he'
  have hj : (q.2-p.2)*y + s*z = q.1-p.1 := by linear_combination -hs
  refine ⟨q.2-p.2, s, ?_⟩
  rw [hj]
  refine ⟨?_, le_trans (sq_le_sq' (by omega) (by omega)) hm1,
    le_trans (mul_le_mul_of_nonneg_left (sq_le_sq' (by omega) (by omega)) hH.le) hn1⟩
  by_contra! h
  exact hpq (Prod.ext (by omega) (by omega))

private theorem scaled_square (e : ℕ) (he : 0 < e) (a : ℤ) :
    a^2 ≤ (a*(e : ℤ))^2 := by
  rw [mul_pow]
  exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (by omega))

/-- Dividing both entries of a collision by their gcd preserves the bounds. -/
private theorem primitive (H y z : ℤ) (hH : 0 < H) (hz : 0 < z) :
    ∃ k s : ℤ, k.natAbs.Coprime s.natAbs ∧ (k*y+s*z)^2 ≤ H*z ∧ H*k^2 ≤ z := by
  obtain ⟨k₀, s₀, hne, hj, hk⟩ := collision H y z hH hz
  have hc : 0 < k₀.gcd s₀ := by
    refine Nat.pos_of_ne_zero fun hc => ?_
    obtain ⟨ha, hb⟩ := Int.gcd_eq_zero_iff.mp hc
    simp [ha, hb] at hne
  obtain ⟨e, k, s, he, hks, h₁, h₂⟩ := Int.exists_gcd_one' hc
  refine ⟨k, s, by simpa [Nat.Coprime, Int.gcd_def] using hks, ?_, ?_⟩
  · have h : (k*y+s*z)*(e : ℤ) = k₀*y+s₀*z := by rw [h₁, h₂]; ring
    exact (scaled_square e he (k*y+s*z)).trans (by rw [h]; exact hj)
  · rw [h₁] at hk
    exact le_trans (mul_le_mul_of_nonneg_left (scaled_square e he k) hH.le) hk

-- Applying the difference of powers to ρ and sy leaves a multiple of kγ.
-- The other term is (sy)^p = s^p γ (star γ), fixing the residue of α.im.
private theorem quotient {g h x y : ℤ} {p : ℕ} (k s : ℤ)
    (he : x^2 + h^2*g = y^p) :
    ∃ α : Zsqrtd (-g), (⟨k*x+s*y,k*h⟩ : Zsqrtd (-g))^p = α*⟨x,h⟩ ∧
      k ∣ α.im + s^p*h := by
  let γ : Zsqrtd (-g) := ⟨x,h⟩
  let ρ : Zsqrtd (-g) := ⟨k*x+s*y,k*h⟩
  have he' : γ.norm = y^p := by
    simp only [γ,Zsqrtd.norm_def]
    linear_combination he
  have h₀ : ρ - (↑(s*y):Zsqrtd (-g)) = (k:Zsqrtd (-g))*γ := by
    apply Zsqrtd.ext <;> simp [ρ,γ]
  have h₁ : (↑(s*y) : Zsqrtd (-g))^p = (↑(s^p):Zsqrtd (-g)) * (γ*star γ) := by
    rw [← Int.cast_pow, mul_pow, Int.cast_mul, ← he', Zsqrtd.norm_eq_mul_conj]
  obtain ⟨Q,hQ⟩ := sub_dvd_pow_sub_pow ρ (↑(s*y):Zsqrtd (-g)) p
  rw [h₀,h₁] at hQ
  refine ⟨(k:Zsqrtd (-g))*Q + ↑(s^p)*star γ, ?_, ⟨Q.im,?_⟩⟩
  · change ρ^p = _ * γ
    linear_combination hQ
  · simp only [Zsqrtd.im_add, Zsqrtd.im_mul, Zsqrtd.im_star, Zsqrtd.re_intCast,
      Zsqrtd.im_intCast, γ]
    ring

end Multiplier

theorem multiplier {g h H x y : ℤ} {p : ℕ}
    (hg : 0 < g) (hh : 0 < h) (hH : 0 < H) (hy : 0 < y)
    (hp : 2 ≤ p) (eq : x^2 + h^2*g = y^p) :
    ∃ (k s : ℤ) (d : ℕ) (α : Zsqrtd (-g)),
      k.natAbs.Coprime s.natAbs ∧ 0 < d ∧ (d:ℤ)*H ≤ H^2+h^2*g ∧
      α.norm = (d:ℤ)^p ∧ (⟨k*x+s*y,k*h⟩ : Zsqrtd (-g))^p = α*⟨x,h⟩ ∧
      k ∣ α.im + s^p*h := by
  obtain ⟨k,s,hc,hj,hk⟩ := Multiplier.primitive H x y hH hy
  obtain ⟨α,hα,hres⟩ := Multiplier.quotient k s eq
  let j := k*x+s*y
  let d := k^2*y^(p-1)+2*x*k*s+s^2*y
  have hdy : j^2+h^2*g*k^2 = d*y := by
    have he : x^2 + h^2*g = y^(p-1)*y := by
      rw [eq,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ p)]
    unfold j d
    linear_combination k^2 * he
  have hd : 0 < d := by
    have ht : 0 < d*y := by
      rw [← hdy]
      by_cases h0 : k = 0
      · have hs : s ≠ 0 := by intro hf; simp [h0,hf] at hc
        have hj' : j ≠ 0 := by simp [j,h0,hs,hy.ne']
        positivity
      · positivity
    exact pos_of_mul_pos_left ht hy.le
  refine ⟨k,s,d.toNat,α,hc,by omega,?_,?_,hα,hres⟩
  · rw [Int.toNat_of_nonneg hd.le]
    apply le_of_mul_le_mul_right _ hy
    change j^2 ≤ H*y at hj
    linarith only [congrArg (fun r : ℤ => r*H) hdy,
      mul_le_mul_of_nonneg_left hj hH.le,
      mul_le_mul_of_nonneg_left hk (show 0 ≤ h^2*g by positivity)]
  · rw [Int.toNat_of_nonneg hd.le]
    let γ : Zsqrtd (-g) := ⟨x,h⟩
    let ρ : Zsqrtd (-g) := ⟨j,k*h⟩
    have he : γ.norm = y^p := by
      simp only [γ,Zsqrtd.norm_def]
      linear_combination eq
    have hr : ρ.norm = d*y := by
      simp only [ρ,Zsqrtd.norm_def]
      linear_combination hdy
    have hpow : (ρ^p).norm = ρ.norm^p :=
      map_pow (Zsqrtd.normMonoidHom : Zsqrtd (-g) →* ℤ) ρ p
    have hn := congrArg Zsqrtd.norm (show ρ^p = α*γ from hα)
    rw [hpow,Zsqrtd.norm_mul,he,hr,mul_pow] at hn
    exact mul_right_cancel₀ (pow_ne_zero p hy.ne') hn.symm

end LN

namespace LN
open Zsqrtd

private theorem split_norm_pow {d : ℤ} (x : Zsqrtd d) (n : ℕ) :
    (x^n).norm = x.norm ^ n := map_pow normMonoidHom x n

theorem split_re {q d : ℤ} (hq : Prime q) (hd : ¬ q ∣ d)
    (x : Zsqrtd d) (hx : ¬ q ∣ x.im) (hn : q ∣ x.norm) : ¬ q ∣ x.re := by
  intro hr
  apply hq.not_dvd_mul (hq.not_dvd_mul hd hx) hx
  rw [norm_def] at hn
  simpa using dvd_sub (dvd_mul_of_dvd_left hr x.re) hn

/-- Modulo q the quadratic recurrence for powers of x reduces to multiplication
by its trace whenever q divides its norm. -/
theorem split_extend {q d : ℤ} (hq : Prime q) (h2 : ¬ q ∣ 2)
    (x y : Zsqrtd d) (hx : ¬ q ∣ x.re) (hn : q ∣ x.norm) (hxy : ¬ q ∣ (x*y).re)
    (n : ℕ) (hn' : 0 < n) : ¬ q ∣ (x^n*y).re := by
  have rec_eq (z : Zsqrtd d) :
      (x*(x*z)).re + x.norm*z.re = 2*x.re*(x*z).re := by
    simp only [re_mul, im_mul, norm_def]
    ring
  induction n, hn' using Nat.le_induction with
  | base => simpa
  | succ n h ih =>
    intro he
    have hc : (x^(n+1)*y).re + x.norm*(x^(n-1)*y).re = 2*x.re*(x^n*y).re := by
      conv_lhs => lhs; rw [pow_succ', mul_assoc]
      have hr : x^n*y = x*(x^(n-1)*y) := by
        rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel h]
      rw [hr]
      exact rec_eq _
    apply hq.not_dvd_mul (hq.not_dvd_mul h2 hx) ih
    rw [← hc]
    exact dvd_add he (dvd_mul_of_dvd_left hn _)

/-- Of the two conjugate factors, one keeps the real part of the product
nonzero modulo the odd prime q. -/
private theorem split_choose {q d : ℤ} (hq : Prime q) (h2 : ¬ q ∣ 2)
    (hd : ¬ q ∣ d) (a T : Zsqrtd d) (ha : ¬ q ∣ a.im) (hT : ¬ q ∣ T.im) :
    ∃ B : Zsqrtd d, B.norm = T.norm ∧ B.re = T.re ∧ ¬ q ∣ (a*B).re := by
  by_cases h : q ∣ (a*T).re
  · refine ⟨star T, norm_conj T, re_star T, ?_⟩
    intro he
    have hdiff : (a*T).re - (a*star T).re = 2*d*a.im*T.im := by
      simp only [re_mul, re_star, im_star]
      ring
    apply hq.not_dvd_mul (hq.not_dvd_mul (hq.not_dvd_mul h2 hd) ha) hT
    rw [← hdiff]
    exact dvd_sub h he
  · exact ⟨T, rfl, rfl, h⟩

/-- Both products with the conjugate pair X Y and its conjugate are
divisible by the common norm divisor. Their sum gives a trace multiplier
which is coprime to q, so it can be canceled from each coordinate. -/
private theorem split_cancel {q d : ℤ} {r : ℕ} (hq : Prime q) (h2 : ¬ q ∣ 2)
    (X Y : Zsqrtd d) (hX : q^r ∣ X.norm) (hY : q^r ∣ Y.norm)
    (hxy : ¬ q ∣ (X*Y).re) :
    q^r ∣ (X*star Y).re ∧ q^r ∣ (X*star Y).im := by
  have htrace : ((2*(X*Y).re : ℤ) : Zsqrtd d) = X*Y + star (X*Y) := by
    ext <;> simp only [re_intCast, im_intCast, re_add, im_add, re_star, im_star] <;> ring
  have h : ((q^r : ℤ) : Zsqrtd d) ∣ ((2*(X*Y).re : ℤ) : Zsqrtd d) * (X*star Y) := by
    rw [htrace, add_mul]
    apply dvd_add
    · rw [show X*Y*(X*star Y) = (Y.norm : Zsqrtd d) * X^2 by
          rw [norm_eq_mul_conj]; ring]
      exact dvd_mul_of_dvd_left (Int.cast_dvd_cast _ _ hY) _
    · rw [show star (X*Y)*(X*star Y) = (X.norm : Zsqrtd d) * (star Y)^2 by
          rw [norm_eq_mul_conj, star_mul]; ring]
      exact dvd_mul_of_dvd_left (Int.cast_dvd_cast _ _ hX) _
  rw [intCast_dvd, re_smul, im_smul] at h
  have hc := hq.not_dvd_mul h2 hxy
  exact ⟨hq.pow_dvd_of_dvd_mul_left r hc h.1, hq.pow_dvd_of_dvd_mul_left r hc h.2⟩

theorem split_aux {g : ℤ} {q e m p : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hqg : ¬ (q:ℤ) ∣ g) (he : 0 < e) (hm : 0 < m) (hp : 0 < p)
    (a T : Zsqrtd (-g)) (ha : ¬ (q:ℤ) ∣ a.im) (hT : ¬ (q:ℤ) ∣ T.im)
    (hna : (q:ℤ)^(m*p) ∣ a.norm) (hnT : T.norm = (q:ℤ)^e) :
    ∃ U : Zsqrtd (-g), U.norm = (q:ℤ)^(e*m) ∧
      ((q:ℤ)^(e*m*p) : ℤ) ∣ (a^e * (star U)^p).re ∧
      ((q:ℤ)^(e*m*p) : ℤ) ∣ (a^e * (star U)^p).im := by
  have hqi := Nat.prime_iff_prime_int.mp hq
  have h2 : ¬ (q:ℤ) ∣ 2 := by
    have h : ¬ q ∣ 2 := fun hd => ((Nat.dvd_prime Nat.prime_two).mp hd).elim hq.ne_one hq2
    exact_mod_cast h
  have hd : ¬ (q:ℤ) ∣ -g := by simpa
  have hmp : 0 < m*p := Nat.mul_pos hm hp
  have hna' : (q:ℤ) ∣ a.norm := (dvd_pow_self _ hmp.ne').trans hna
  have hnT' : (q:ℤ) ∣ T.norm := hnT.symm ▸ dvd_pow_self _ he.ne'
  obtain ⟨B,hbn,hbr,hb⟩ := split_choose hqi h2 hd a T ha hT
  have hA := split_extend hqi h2 a B (split_re hqi hd a ha hna') hna' hb e he
  rw [mul_comm] at hA
  have hB := split_extend hqi h2 B (a^e) (by rw [hbr]; exact split_re hqi hd T hT hnT')
    (by rw [hbn]; exact hnT') hA (m*p) hmp
  rw [pow_mul, mul_comm] at hB
  have hnB : (B^m).norm = (q:ℤ)^(e*m) := by
    rw [split_norm_pow, hbn, hnT, pow_mul]
  refine ⟨B^m, hnB, ?_⟩
  rw [← star_pow]
  apply split_cancel hqi h2 _ _ _ _ hB
  · rw [split_norm_pow, show e*m*p = m*p*e by ring, pow_mul]
    exact pow_dvd_pow_of_dvd hna e
  · rw [split_norm_pow, hnB, pow_mul]

end LN

namespace LN
open Zsqrtd
variable {g h x y k s : ℤ} {p q m e : ℕ}

theorem primitive (hq : q.Prime) (hq2 : q ≠ 2) (hqg : ¬ (q:ℤ) ∣ g)
    (hqh : ¬ (q:ℤ) ∣ h) (hp : 0 < p) (cop : k.natAbs.Coprime s.natAbs)
    (a : Zsqrtd (-g)) (ha : (q:ℤ) ∣ a.norm)
    (hr : (⟨k*x+s*y,k*h⟩ : Zsqrtd (-g))^p = a*⟨x,h⟩)
    (hk : k ∣ a.im + s^p*h) : ¬ (q:ℤ) ∣ a.im := by
  intro hi
  have pq := Nat.prime_iff_prime_int.mp hq
  have h2 : ¬ (q:ℤ) ∣ 2 := by
    have h : ¬ q ∣ 2 := fun hd => ((Nat.dvd_prime Nat.prime_two).mp hd).elim hq.ne_one hq2
    exact_mod_cast h
  have hre : (q:ℤ) ∣ a.re := by
    apply pq.dvd_of_dvd_pow (n:=2)
    rw [sq]
    rw [norm_def] at ha
    exact (dvd_sub_left (dvd_mul_of_dvd_right hi _)).mp ha
  let r : Zsqrtd (-g) := ⟨k*x+s*y,k*h⟩
  have hpw : ((q:ℤ) : Zsqrtd (-g)) ∣ r^p := by
    rw [show r^p = _ from hr]
    exact dvd_mul_of_dvd_left ((intCast_dvd _ _).mpr ⟨hre,hi⟩) _
  have hn : (q:ℤ) ∣ r.norm := by
    apply pq.dvd_of_dvd_pow (n:=p)
    rw [← show (r^p).norm = r.norm ^ p from map_pow normMonoidHom r p]
    obtain ⟨b,hb⟩ := hpw
    rw [hb,norm_mul,norm_intCast]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hd : (q:ℤ) ∣ r.im := by
    by_contra he
    have hu := split_re pq (show ¬ (q:ℤ) ∣ -g by simpa) r he hn
    have hx := split_extend pq h2 r 1 hu hn (by simpa) p hp
    rw [mul_one] at hx
    exact hx ((intCast_dvd _ _).mp hpw).1
  have hqk := (pq.dvd_or_dvd (show (q:ℤ) ∣ k*h from hd)).resolve_right hqh
  have hqs : (q:ℤ) ∣ s := by
    apply pq.dvd_of_dvd_pow (n:=p)
    exact (pq.dvd_or_dvd ((dvd_add_right hi).mp (hqk.trans hk))).resolve_right hqh
  have d := Nat.dvd_gcd (show q ∣ k.natAbs by exact_mod_cast Int.dvd_natAbs.mpr hqk)
    (show q ∣ s.natAbs by exact_mod_cast Int.dvd_natAbs.mpr hqs)
  rw [cop.gcd_eq_one] at d
  exact hq.ne_one (Nat.eq_one_of_dvd_one d)
end LN

namespace LN
open Zsqrtd

def Plain (g : ℤ) (q : ℕ) : Prop :=
  ¬ (q:ℤ)^2 ∣ g ∧ ∀ u v : Fin q, ((u.val:ℤ)^2 + g*(v.val:ℤ)^2) % q = 0 → u.val = 0

instance (g : ℤ) (q : ℕ) : Decidable (Plain g q) := by
  unfold Plain
  infer_instance

private theorem plain_norm {g : ℤ} (a : Zsqrtd (-g)) :
    a.norm = a.re^2 + g*a.im^2 := by rw [norm_def]; ring

private theorem plain_re {g : ℤ} {q : ℕ} (hq : q.Prime) (test : Plain g q)
    (a : Zsqrtd (-g)) (ha : (q : ℤ) ∣ a.norm) : (q : ℤ) ∣ a.re := by
  have hq0 : 0 < (q : ℤ) := by exact_mod_cast hq.pos
  have red (x : ℤ) : ∃ u : Fin q, (u.val:ℤ) ≡ x [ZMOD q] := by
    have hu := Int.emod_nonneg x hq0.ne'
    have hv := Int.emod_lt_of_pos x hq0
    refine ⟨⟨(x % q).toNat, by omega⟩, ?_⟩
    dsimp
    rw [Int.toNat_of_nonneg hu]
    exact Int.mod_modEq x q
  obtain ⟨u,hu⟩ := red a.re
  obtain ⟨v,hv⟩ := red a.im
  have h := (hu.pow 2).add ((hv.pow 2).mul_left g)
  rw [plain_norm] at ha
  have hz := test.2 u v (Int.emod_eq_zero_of_dvd (h.dvd_iff.mpr ha))
  exact hu.dvd_iff.mp (by simp [hz])

private theorem plain_both {g : ℤ} {q : ℕ} (hq : q.Prime) (test : Plain g q)
    (a : Zsqrtd (-g)) (ha : (q : ℤ)^2 ∣ a.norm) : ((q:ℤ) : Zsqrtd (-g)) ∣ a := by
  have hr := plain_re hq test a ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans ha)
  rw [intCast_dvd]
  refine ⟨hr, ?_⟩
  rw [plain_norm] at ha
  have hi := (dvd_add_right (pow_dvd_pow_of_dvd hr 2)).mp ha
  by_contra he
  have pq := Nat.prime_iff_prime_int.mp hq
  exact test.1 (pq.pow_dvd_of_dvd_mul_right 2 (mt pq.dvd_of_dvd_pow he) hi)

/-- At the first power of q the trace relation gives divisibility of a².
At every higher power both coordinates have a common factor q. -/
private theorem plain_square {g : ℤ} {q : ℕ} (hq : q.Prime) (test : Plain g q)
    (r : ℕ) (a : Zsqrtd (-g)) (ha : (q:ℤ)^r ∣ a.norm) :
    (((q:ℤ)^r : ℤ) : Zsqrtd (-g)) ∣ a^2 := by
  induction r using Nat.twoStepInduction generalizing a with
  | zero => simp
  | one =>
    rw [pow_one] at ha ⊢
    have hr := plain_re hq test a ha
    have he : a^2 = ((2*a.re:ℤ) : Zsqrtd (-g))*a - (a.norm : Zsqrtd (-g)) := by
      ext <;> simp only [sq, re_sub, im_sub, re_mul, im_mul, norm_def, re_intCast, im_intCast] <;> ring
    rw [he]
    exact dvd_sub (dvd_mul_of_dvd_left (Int.cast_dvd_cast _ _ (dvd_mul_of_dvd_right hr 2)) _)
      (Int.cast_dvd_cast _ _ ha)
  | more r ih _ =>
    rw [pow_add, mul_comm] at ha
    obtain ⟨b,hb⟩ := plain_both hq test a ((dvd_mul_right _ _).trans ha)
    rw [hb, norm_mul, norm_intCast, ← sq] at ha
    have hn : (q:ℤ)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq.ne_zero)
    have h := ih b ((mul_dvd_mul_iff_left hn).mp ha)
    rw [hb, pow_add, mul_comm ((q:ℤ)^r), Int.cast_mul, Int.cast_pow (q:ℤ) 2, mul_pow]
    exact mul_dvd_mul_left _ h

theorem plain_aux {g : ℤ} {q e m p : ℕ} (hq : q.Prime) (test : Plain g q)
    (he : Even e) (a : Zsqrtd (-g)) (hna : (q:ℤ)^(m*p) ∣ a.norm) :
    ∃ U : Zsqrtd (-g), U.norm = (q:ℤ)^(e*m) ∧
      (q:ℤ)^(e*m*p) ∣ (a^e * (star U)^p).re ∧
      (q:ℤ)^(e*m*p) ∣ (a^e * (star U)^p).im := by
  obtain ⟨j,rfl⟩ := he
  refine ⟨(((q:ℤ)^(j*m) : ℤ) : Zsqrtd (-g)), ?_, ?_⟩
  · rw [norm_intCast, add_mul, pow_add]
  · have hh := pow_dvd_pow_of_dvd (plain_square hq test (m*p) a hna) j
    rw [← Int.cast_pow, ← pow_mul, ← pow_mul, show m*p*j = j*m*p by ring,
      show 2*j = j+j by omega] at hh
    rw [← intCast_dvd, star_intCast, ← Int.cast_pow, ← pow_mul,
      show (j+j)*m*p = j*m*p + j*m*p by ring, pow_add, Int.cast_mul]
    exact mul_dvd_mul hh dvd_rfl

end LN

namespace LN
open Finset Zsqrtd

private theorem principal_unit {g : ℤ} (hg : 2 ≤ g) (W : Zsqrtd (-g)) (h : W.norm = 1) :
    W = 1 ∨ W = -1 := by
  rw [norm_def] at h
  have hi : W.im = 0 := by
    by_contra he
    have hi' : 1 ≤ W.im^2 := by
      rcases lt_or_gt_of_ne he with he | he <;> nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hi' (show 0 ≤ g by omega), sq_nonneg W.re]
  rw [hi] at h
  have hr : W.re = 1 ∨ W.re = -1 := by
    have : (W.re - 1) * (W.re + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with hr | hr <;> omega
  rcases hr with hr | hr
  · left; ext <;> simp [hr,hi]
  · right; ext <;> simp [hr,hi]

private theorem principal_factor {d : ℕ} (hd : 0 < d) (e : ℕ) :
    (∏ q ∈ d.primeFactors, (q : ℤ)^(e*d.factorization q)) = (d : ℤ)^e := by
  have h : (∏ q ∈ d.primeFactors, (q : ℤ)^d.factorization q) = d := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hd.ne').symm
  rw [← h, ← prod_pow]
  apply prod_congr rfl
  intro q _
  rw [← pow_mul, mul_comm]

/-- Assemble the local multipliers, then use conjugation to clear the
common integer denominator before classifying the norm-one quotient. -/
theorem principal {g : ℤ} {e d p : ℕ} (hg : 2 ≤ g) (hd : 0 < d) (ho : Odd p)
    (a : Zsqrtd (-g)) (ha : a.norm = (d:ℤ)^p)
    (localG : ∀ q : ℕ, q.Prime → q ∣ d → ∃ U : Zsqrtd (-g),
      U.norm = (q:ℤ)^(e*d.factorization q) ∧
      (q:ℤ)^(e*d.factorization q*p) ∣ (a^e * (star U)^p).re ∧
      (q:ℤ)^(e*d.factorization q*p) ∣ (a^e * (star U)^p).im) :
    ∃ G : Zsqrtd (-g), a^e = G^p := by
  classical
  choose! U hU using localG
  let G := ∏ q ∈ d.primeFactors, U q
  have hn : G.norm = (d:ℤ)^e := by
    change normMonoidHom (∏ q ∈ d.primeFactors, U q) = _
    rw [map_prod, ← principal_factor hd]
    apply prod_congr rfl
    intro q hq
    obtain ⟨hp,hq',_⟩ := Nat.mem_primeFactors.mp hq
    exact (hU q hp hq').1
  let D := ((d : ℤ)^e)^p
  have hD : D ≠ 0 := by unfold D; positivity
  have hdiv : (D : Zsqrtd (-g)) ∣ a^e * (star G)^p := by
    have hprod : (∏ q ∈ d.primeFactors, ((q:ℤ)^(e*d.factorization q*p) : ℤ)) = D := by
      simp only [pow_mul _ (e * _) p, prod_pow, principal_factor hd, D]
    rw [← hprod, Int.cast_prod]
    apply prod_dvd_of_coprime
    · intro q hq r hr hne
      have hpr : q.Coprime r := (Nat.coprime_primes (Nat.mem_primeFactors.mp hq).1
        (Nat.mem_primeFactors.mp hr).1).mpr hne
      exact IsCoprime.map (hpr.isCoprime.pow) (Int.castRingHom (Zsqrtd (-g)))
    · intro q hq
      obtain ⟨hp,hq',_⟩ := Nat.mem_primeFactors.mp hq
      have hu := (intCast_dvd _ _).mpr (hU q hp hq').2
      unfold G
      rw [← mul_prod_erase _ _ hq, star_mul, mul_comm (star _ : Zsqrtd (-g)) (star (U q)),
        mul_pow, ← mul_assoc]
      exact dvd_mul_of_dvd_left hu _
  obtain ⟨W,hW⟩ := hdiv
  have hw : a^e = G^p * W := by
    apply Zsqrtd.eq_of_smul_eq_smul_left hD
    calc
      _ = G^p * (a^e * (star G)^p) := by
        unfold D
        rw [← hn, Int.cast_pow, norm_eq_mul_conj, mul_pow]
        ring
      _ = _ := by rw [hW]; ring
  have hpw (x : Zsqrtd (-g)) (r : ℕ) : (x^r).norm = x.norm^r :=
    map_pow normMonoidHom x r
  have hw1 : W.norm = 1 := by
    have hw' := congrArg Zsqrtd.norm hw
    rw [norm_mul, hpw, hpw, hn, ha, ← pow_mul, mul_comm p e, pow_mul] at hw'
    apply mul_left_cancel₀ hD
    rw [mul_one]
    exact hw'.symm
  rcases principal_unit hg W hw1 with h | h
  · exact ⟨G, by simpa [h] using hw⟩
  · exact ⟨-G, by simpa [h, ho.neg_pow] using hw⟩

end LN

namespace LN
open Zsqrtd
def Test (g h : ℤ) (e cap : ℕ) (w : ℕ → ℤ × ℤ) : Prop :=
  ∀ i : Fin (cap+1), i.val.Prime →
    Plain g i.val ∨ (i.val ≠ 2 ∧ ¬ (i.val:ℤ) ∣ g ∧ ¬ (i.val:ℤ) ∣ h ∧
      ¬ (i.val:ℤ) ∣ (w i.val).2 ∧
      (w i.val).1^2 + g*(w i.val).2^2 = (i.val:ℤ)^e)

instance (g h : ℤ) (e cap : ℕ) (w : ℕ → ℤ × ℤ) : Decidable (Test g h e cap w) := by
  unfold Test
  infer_instance

theorem tests_6 : ∃ w, Test 6 1 8 5 w := by
  refine ⟨fun q => if q = 5 then (433,184) else (0,0),?_⟩
  decide +kernel

theorem tests_14 : ∃ w, Test 14 1 8 7 w := by
  refine ⟨fun q => if q = 3 then (31,20) else if q = 5 then (383,132) else (0,0),?_⟩
  decide +kernel

theorem tests_34 : ∃ w, Test 34 1 8 11 w := by
  refine ⟨fun q => if q = 5 then (463,72) else if q = 7 then (1951,240) else (0,0),?_⟩
  decide +kernel

theorem tests_42 : ∃ w, Test 42 1 8 13 w := by
  refine ⟨fun q => if q = 13 then (27217,1336) else (0,0),?_⟩
  decide +kernel

theorem tests_50 : ∃ w, Test 2 5 8 14 w := by
  refine ⟨fun q => if q = 3 then (17,56) else if q = 11 then (13583,3864) else (0,0),?_⟩
  decide +kernel

theorem tests_58 : ∃ w, Test 58 1 8 15 w := by
  refine ⟨fun _ => (0,0),?_⟩
  decide +kernel

theorem tests_62 : ∃ w, Test 62 1 8 15 w := by
  refine ⟨fun q => if q = 3 then (19,10) else if q = 7 then (2063,156) else if q = 11 then (11603,1134) else if q = 13 then (10643,3366) else (0,0),?_⟩
  decide +kernel

theorem tests_66 : ∃ w, Test 66 1 8 16 w := by
  refine ⟨fun q => if q = 5 then (97,76) else if q = 7 then (2351,60) else if q = 13 then (2689,3500) else (0,0),?_⟩
  decide +kernel

theorem tests_70 : ∃ w, Test 70 1 8 16 w := by
  refine ⟨fun _ => (0,0),?_⟩
  decide +kernel

theorem tests_78 : ∃ w, Test 78 1 8 17 w := by
  refine ⟨fun _ => (0,0),?_⟩
  decide +kernel

theorem tests_82 : ∃ w, Test 82 1 8 18 w := by
  refine ⟨fun q => if q = 7 then (223,264) else if q = 13 then (13423,2784) else (0,0),?_⟩
  decide +kernel

theorem tests_86 : ∃ w, Test 86 1 10 18 w := by
  refine ⟨fun q => if q = 3 then (157,20) else if q = 5 then (2351,222) else if q = 17 then (1417105,9528) else (0,0),?_⟩
  decide +kernel

theorem tests_90 : ∃ w, Test 10 3 8 19 w := by
  refine ⟨fun q => if q = 7 then (479,744) else if q = 11 then (11279,2952) else if q = 13 then (17041,7248) else if q = 19 then (127441,8616) else (0,0),?_⟩
  decide +kernel

end LN

namespace LN
open Zsqrtd
theorem class_step {g h x y k s : ℤ} {p e d cap : ℕ} (hg : 2 ≤ g) (hs : Squarefree g.natAbs)
    (h2 : g % 4 = 2) (hp : p.Prime) (ho : Odd p) (he : Even e) (he0 : 0 < e)
    (cop : p.Coprime e) (ht : ∃ w, Test g h e cap w)
    (hd : 0 < d) (hd' : d ≤ cap)
    (a : Zsqrtd (-g)) (ha : a.norm = (d:ℤ)^p)
    (hr : (⟨k*x+s*y,k*h⟩ : Zsqrtd (-g))^p = a*⟨x,h⟩)
    (hk : k ∣ a.im + s^p*h) (hc : k.natAbs.Coprime s.natAbs) :
    ∃ z : Zsqrtd (-g), (⟨x,h⟩ : Zsqrtd (-g)) = z^p := by
  obtain ⟨w,hw⟩ := ht
  have ha0 : a ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at ha
    exact (ne_of_gt (by positivity : (0:ℤ) < (d:ℤ)^p)) ha.symm
  suffices hh : ∃ G : Zsqrtd (-g), a^e = G^p by
    obtain ⟨G,hG⟩ := hh
    exact descend (by omega) hs h2 hp cop a _ G _ ha0 hr hG
  refine principal hg hd ho a ha ?_
  intro q hq hqd
  have hqc := (Nat.le_of_dvd hd hqd).trans hd'
  have hn : (q:ℤ)^(d.factorization q * p) ∣ a.norm := by
    rw [ha,pow_mul]
    exact pow_dvd_pow_of_dvd (by exact_mod_cast Nat.ordProj_dvd d q) _
  rcases hw ⟨q,by omega⟩ hq with h|⟨hq2,hqg,hqh,him,hT⟩
  · exact plain_aux hq h he a hn
  · have hm : 0 < d.factorization q := hq.factorization_pos_of_dvd hd.ne' hqd
    have hna := (dvd_pow_self _ (mul_pos hm hp.pos).ne').trans hn
    have hprim := primitive hq hq2 hqg hqh hp.pos hc a hna hr hk
    refine split_aux hq hq2 hqg he0 hm hp.pos a ⟨(w q).1,(w q).2⟩ hprim him hn ?_
    change (w q).1^2 + g*(w q).2^2 = (q:ℤ)^e at hT
    rw [norm_def, ← hT]
    simp only
    ring

end LN

namespace LN

def Listed (B : ℤ) := B=6 ∨ B=14 ∨ B=34 ∨ B=42 ∨ B=50 ∨ B=58 ∨ B=62 ∨ B=66 ∨
    B=70 ∨ B=78 ∨ B=82 ∨ B=86 ∨ B=90

/-- All the parameters of the bounded descent, including a split-prime
witness table. Only the discriminant parameter 86 needs a multiple of 5. -/
theorem parameters (D : ℤ) (hD : Listed D) :
    ∃ (g h H : ℤ) (e cap : ℕ),
      D = h^2*g ∧ 2 ≤ g ∧ Squarefree g.natAbs ∧ g%4=2 ∧
      (h=1 ∨ (h=5 ∧ g=2) ∨ (h=3 ∧ g=10)) ∧ 0 < H ∧
      H^2+D < ((cap:ℤ)+1)*H ∧ (e=8 ∨ (e=10 ∧ g=86 ∧ h=1 ∧ cap=18)) ∧
      ∃ w, Test g h e cap w := by
  rcases hD with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨6,1,3,8,5,by decide,by decide,by decide +kernel,by decide,
      by decide,by decide,by decide +kernel,by decide,tests_6⟩
  · exact ⟨14,1,4,8,7,by decide,by decide,by decide +kernel,by decide,
      by decide,by decide,by decide +kernel,by decide,tests_14⟩
  · exact ⟨34,1,6,8,11,by decide,by decide,by decide +kernel,by decide,
      by decide,by decide,by decide +kernel,by decide,tests_34⟩
  · exact ⟨42,1,7,8,13,by decide,by decide,by decide +kernel,by decide,
      by decide,by decide,by decide +kernel,by decide,tests_42⟩
  · exact ⟨2,5,8,8,14,by decide,by decide,by decide +kernel,by decide,
      by decide,by decide,by decide +kernel,by decide,tests_50⟩
  · exact ⟨58,1,8,8,15,by decide,by decide,by decide +kernel,by decide,
      by decide,by decide,by decide +kernel,by decide,tests_58⟩
  · exact ⟨62,1,8,8,15,by decide,by decide,by decide +kernel,by decide,
      by decide,by decide,by decide +kernel,by decide,tests_62⟩
  · exact ⟨66,1,9,8,16,by decide,by decide,by decide +kernel,by decide,
      by decide,by decide,by decide +kernel,by decide,tests_66⟩
  · exact ⟨70,1,9,8,16,by decide,by decide,by decide +kernel,by decide,
      by decide,by decide,by decide +kernel,by decide,tests_70⟩
  · exact ⟨78,1,9,8,17,by decide,by decide,by decide +kernel,by decide,
      by decide,by decide,by decide +kernel,by decide,tests_78⟩
  · exact ⟨82,1,10,8,18,by decide,by decide,by decide +kernel,by decide,
      by decide,by decide,by decide +kernel,by decide,tests_82⟩
  · exact ⟨86,1,10,10,18,by decide,by decide,by decide +kernel,by decide,
      by decide,by decide,by decide +kernel,by decide,tests_86⟩
  · exact ⟨10,3,10,8,19,by decide,by decide,by decide +kernel,by decide,
      by decide,by decide,by decide +kernel,by decide,tests_90⟩

theorem parity {x y D : ℤ} {p : ℕ} (hD : D%4 = 2)
    (hp : 2 ≤ p) (h : x^2 + D = y^p) : x%2 = 1 := by
  by_contra hn
  have hx : 4 ∣ x^2 := by
    simpa using pow_dvd_pow_of_dvd (show 2 ∣ x by omega) 2
  have hy : 2 ∣ y := Int.prime_two.dvd_of_dvd_pow (n:=p) (by omega)
  have h4 : 4 ∣ y^p := (show 4 ∣ y^2 by simpa using pow_dvd_pow_of_dvd hy 2).trans
    (pow_dvd_pow _ hp)
  omega

end LN

namespace LN

namespace Lucas

/-- A finite scan whose kernel reduction computes on natural numerals. -/
private def scan (k : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec true (fun i r => f i && r) k

private theorem scan_ok {k : ℕ} {f : ℕ → Bool} (h : scan k f = true)
    (i : ℕ) (hi : i < k) : f i = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    change (f k && scan k f) = true at h
    obtain ⟨hl,hr⟩ := Bool.and_eq_true _ _ |>.mp h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hlt
    · exact hl
    · exact ih hr hlt

private def refineTest (l m t : ℕ) (old bad new : List ℕ) : Bool :=
  old.all fun c => scan (m/l) fun i =>
    let u := c + l*i
    decide ((u.gcd m = 1 ∨ (u ∣ m ∧ Nat.Prime u)) → u%t ∈ bad ∨ u ∈ new)

/-- Lift the surviving classes from l to m, excluding the impossible classes modulo t. -/
private theorem refineClasses {p : ℕ} (hp : p.Prime) (ho : Odd p)
    {l : ℕ} {old : List ℕ} (hold : p%l ∈ old) (m t : ℕ) (bad new : List ℕ)
    (hm : 0 < m ∧ m%2=0 ∧ 0 < l ∧ l ∣ m ∧ t ∣ m)
    (hbad : p%t ∉ bad) (htest : refineTest l m t old bad new = true) :
    p%m ∈ new := by
  obtain ⟨hm0,hm2,hl,hlm,htm⟩ := hm
  have hi : p%m/l < m/l := by
    rw [Nat.div_lt_iff_lt_mul hl, mul_comm, Nat.mul_div_cancel' hlm]
    exact Nat.mod_lt p hm0
  have h := scan_ok (List.all_eq_true.mp htest (p%l) hold) _ hi
  simp only [decide_eq_true_eq] at h
  have he : p%l + l*(p%m/l) = p%m := by
    rw [← Nat.mod_mod_of_dvd p hlm, Nat.mod_add_div]
  rw [he, Nat.mod_mod_of_dvd p htm] at h
  apply Or.resolve_left (h _) hbad
  by_cases hd : p ∣ m
  · have hlt : p < m := lt_of_le_of_ne (Nat.le_of_dvd hm0 hd) (by
      intro hi
      have hh := Nat.odd_iff.mp ho
      omega)
    rw [Nat.mod_eq_of_lt hlt]
    exact Or.inr ⟨hd,hp⟩
  · left
    rw [← Nat.gcd_rec m p, Nat.gcd_comm]
    exact hp.coprime_iff_not_dvd.mpr hd

private theorem reduce_exp {q : ℕ} [Fact q.Prime] (x : ZMod q) (p : ℕ)
    (hp : 0 < p% (q-1)) : x^p = x^(p%(q-1)) := by
  by_cases hx : x = 0
  · rw [hx, zero_pow hp.ne', zero_pow (show p ≠ 0 by rintro rfl; simp at hp)]
  calc
    _ = x^(p%(q-1)+(q-1)*(p/(q-1))) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow, mul_one]

private theorem eval_root {B r : ℤ} {q : ℕ} (a : ZMod q) (ha : a*a = ((-B:ℤ) : ZMod q))
    (p : ℕ) :
    let V := (⟨r,1⟩ : Zsqrtd (-B))^p
    (r+a)^p = (V.re:ZMod q) + (V.im:ZMod q)*a := by
  simpa only [Zsqrtd.lift_apply_apply, Int.cast_one, one_mul] using
    (map_pow (Zsqrtd.lift (d := -B) ⟨a,ha⟩) (⟨r,1⟩ : Zsqrtd (-B)) p).symm

private def splitTest (q a : ℕ) (bad : List ℕ) : Bool :=
  bad.all fun n => decide (0 < n) &&
    scan q (fun i => decide (((i+2*a)^n)%q ≠ (i^n+2*a)%q))

/-- If -B is a square modulo q, evaluate at its two opposite roots. -/
private theorem splitExcl {p : ℕ} {B r : ℤ}
    (h : ((⟨r,1⟩ : Zsqrtd (-B))^p).im = 1) (q a : ℕ) (bad : List ℕ)
    (hq : q.Prime) (ha : ((a:ℤ)*a)%q=(-B)%q)
    (ht : splitTest q a bad = true) : p%(q-1) ∉ bad := by
  let : Fact q.Prime := ⟨hq⟩
  have he : (a:ZMod q)*a = ((-B:ℤ):ZMod q) := by
    simpa only [Int.cast_mul, Int.cast_natCast] using
      (ZMod.intCast_eq_intCast_iff ((a:ℤ)*a) (-B) q).mpr ha
  have h₁ := eval_root (r := r) (B := B) (q := q) (a:ZMod q) he p
  have h₂ := eval_root (r := r) (B := B) (-(a:ZMod q)) (by rw [neg_mul_neg,he]) p
  intro hi
  obtain ⟨hn,hs⟩ := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp ht _ hi)
  have hn' := of_decide_eq_true hn
  let x : ZMod q := r - a
  have hx : (x+2*a)^(p%(q-1)) = x^(p%(q-1))+2*a := by
    rw [← reduce_exp _ _ hn', ← reduce_exp _ _ hn']
    rw [show x+2*a = (r:ZMod q)+a by unfold x; ring,
        show x = (r:ZMod q) + -(a:ZMod q) from sub_eq_add_neg _ _, h₁, h₂, h]
    push_cast
    ring
  apply of_decide_eq_true (scan_ok hs x.val x.val_lt)
  apply (ZMod.natCast_eq_natCast_iff _ _ q).mp
  push_cast
  rwa [ZMod.natCast_zmod_val]

private theorem ram_formula {B r : ℤ} {q : ℕ} (hB : (q:ℤ) ∣ B) (p : ℕ) :
    ((((⟨r,1⟩ : Zsqrtd (-B))^(p+1)).im):ZMod q) = ((p:ZMod q)+1)*r^p := by
  have he (n : ℕ) : ((((⟨r,1⟩ : Zsqrtd (-B))^n).re):ZMod q) = (r:ZMod q)^n := by
    have hh : (0:ZMod q)*0 = ((-B:ℤ):ZMod q) := by
      rw [Int.cast_neg,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hB, neg_zero, zero_mul]
    simpa using (eval_root (r := r) (B := B) (q := q) 0 hh n).symm
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ _ (p+1), Zsqrtd.im_mul]
    push_cast
    rw [he, ih, pow_succ]
    ring

private def ramTest (q : ℕ) (bad : List ℕ) : Bool :=
  bad.all fun n => decide (n%(q-1)=1 ∧ n%q≠1)

/-- At ramified q only the linear term in the binomial expansion survives. -/
private theorem ramExcl {p : ℕ} {B r : ℤ} (hp : p.Prime)
    (h : ((⟨r,1⟩ : Zsqrtd (-B))^p).im = 1) (q t : ℕ) (bad : List ℕ)
    (ha : q.Prime ∧ (q:ℤ) ∣ B ∧ q ∣ t ∧ q-1 ∣ t)
    (ht : ramTest q bad = true) : p%t ∉ bad := by
  obtain ⟨hq,hB,hd,hf⟩ := ha
  let : Fact q.Prime := ⟨hq⟩
  intro hi
  obtain ⟨hl,hu⟩ := of_decide_eq_true (List.all_eq_true.mp ht _ hi)
  rw [Nat.mod_mod_of_dvd p hf] at hl
  rw [Nat.mod_mod_of_dvd p hd] at hu
  have he := ram_formula (r := r) hB (p-1)
  have he' : ((p-1:ℕ):ZMod q)+1 = p := by
    rw [Nat.cast_sub hp.pos, Nat.cast_one, sub_add_cancel]
  rw [Nat.sub_add_cancel hp.pos, h, Int.cast_one, he'] at he
  have hr : (r:ZMod q) ≠ 0 := by
    intro hr
    rw [hr,zero_pow (show p-1≠0 by have := hp.one_lt; omega),mul_zero] at he
    exact one_ne_zero he
  have heq : (p:ZMod q) = 1 := by
    apply mul_right_cancel₀ hr
    rw [he, mul_assoc, ← pow_succ, Nat.sub_add_cancel hp.pos,
      reduce_exp _ _ (by omega : 0 < p%(q-1)), hl, pow_one]
  have hid : p % q = 1 % q := (ZMod.natCast_eq_natCast_iff p 1 q).mp (by rwa [Nat.cast_one])
  exact hu (hid.trans (Nat.mod_eq_of_lt hq.one_lt))

private theorem periodic {R : Type} [CommRing R] {c x : R} {n t : ℕ}
    (ht : c ∣ x^(t+1) - x) (hn : 0 < n) (k : ℕ) :
    c ∣ x^(n+t*k)-x^n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← add_assoc]
    have he : x^(n+t*k+t) - x^n =
        x^(n+t*k-1)*(x^(t+1)-x) + (x^(n+t*k)-x^n) := by
      rw [mul_sub, ← pow_add, ← pow_succ,
        show n+t*k-1+(t+1)=n+t*k+t by omega, Nat.sub_add_cancel (by omega)]
      ring
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_right ht _) ih

private def smallTest (B target : ℤ) (q t : ℕ) (bad : List ℕ) : Bool :=
  scan q (fun i =>
    let x := (⟨i,1⟩ : Zsqrtd (-B))
    let v := x^(t+1)-x
    decide ((q:ℤ) ∣ v.re ∧ (q:ℤ) ∣ v.im) &&
      bad.all (fun n => decide (0 < n ∧ ¬ (q:ℤ) ∣ target-(x^n).im)))

/-- For the remaining small primes check periodicity on each residue directly. -/
private theorem smallExcl {p : ℕ} {B r target : ℤ}
    (h : ((⟨r,1⟩ : Zsqrtd (-B))^p).im = target) (q t : ℕ) (bad : List ℕ)
    (hq : 0 < q) (ht : smallTest B target q t bad = true) : p%t ∉ bad := by
  intro hi
  let i := (r%q).toNat
  have hq' : 0 < (q:ℤ) := by exact_mod_cast hq
  have hi' : (i:ℤ) = r%q := Int.toNat_of_nonneg (Int.emod_nonneg _ hq'.ne')
  have hil : i < q := by exact_mod_cast (show (i:ℤ) < q by rw [hi']; exact Int.emod_lt_of_pos _ hq')
  let x := (⟨i,1⟩ : Zsqrtd (-B))
  let y := (⟨r,1⟩ : Zsqrtd (-B))
  obtain ⟨he,hc⟩ := Bool.and_eq_true _ _ |>.mp (scan_ok ht i hil)
  have he' : ((q:ℤ):Zsqrtd (-B)) ∣ x^(t+1)-x :=
    (Zsqrtd.intCast_dvd _ _).mpr (of_decide_eq_true he)
  obtain ⟨hn,hu⟩ := of_decide_eq_true (List.all_eq_true.mp hc _ hi)
  have hy : ((q:ℤ):Zsqrtd (-B)) ∣ y-x := by
    rw [Zsqrtd.intCast_dvd]
    simp [y,x,hi']
    exact ⟨r/q, by linear_combination -(Int.emod_add_mul_ediv r q)⟩
  have hpow := periodic he' hn (p/t)
  rw [Nat.mod_add_div] at hpow
  have hfinal := dvd_add (dvd_trans hy (sub_dvd_pow_sub_pow y x p)) hpow
  rw [sub_add_sub_cancel, Zsqrtd.intCast_dvd] at hfinal
  apply hu
  rw [← h]
  exact hfinal.2

private theorem b6 {r : ℤ} {p : ℕ} (hp : p.Prime) (ho : Odd p) (h8 : p%8 = 7)
    (h : ((⟨r,1⟩ : Zsqrtd (-6))^p).im = 1) : False := by
  have h0 : p%8 ∈ [7] := by simp [h8]
  have h1 := refineClasses hp ho h0 96 96
    [7, 23, 31, 47, 55, 71, 79, 95] [] (by decide)
    (splitExcl h 97 24 _ (by decide) (by decide) (by decide +kernel)) (by decide +kernel)
  exact List.not_mem_nil h1

private theorem b14 {r : ℤ} {p : ℕ} (hp : p.Prime) (ho : Odd p) (h8 : p%8 = 7)
    (h : ((⟨r,1⟩ : Zsqrtd (-14))^p).im = 1) : False := by
  have h0 : p%8 ∈ [7] := by simp [h8]
  have h1 := refineClasses hp ho h0 120 120
    [7, 23, 47, 103, 119] [31, 71, 79] (by decide)
    (smallExcl h 11 120 _ (by decide) (by decide +kernel)) (by decide +kernel)
  have h2 := refineClasses hp ho h1 960 192
    [7, 23, 31, 47, 55, 71, 79, 95, 103, 119, 127, 143, 151, 167, 175, 191] [] (by decide +kernel)
    (splitExcl h 193 76 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  exact List.not_mem_nil h2

private theorem b34 {r : ℤ} {p : ℕ} (hp : p.Prime) (ho : Odd p) (h8 : p%8 = 3)
    (h : ((⟨r,1⟩ : Zsqrtd (-34))^p).im = 1) : False := by
  have h0 : p%8 ∈ [3] := by simp [h8]
  have h1 := refineClasses hp ho h0 8 8
    [3] [] (by decide +kernel)
    (smallExcl h 3 8 _ (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  exact List.not_mem_nil h1

private theorem b42 {r : ℤ} {p : ℕ} (hp : p.Prime) (ho : Odd p) (h8 : p%8 = 3)
    (h : ((⟨r,1⟩ : Zsqrtd (-42))^p).im = 1) : False := by
  have h0 : p%8 ∈ [3] := by simp [h8]
  have h1 := refineClasses hp ho h0 16 16
    [3, 11] [] (by decide +kernel)
    (splitExcl h 17 3 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  exact List.not_mem_nil h1

private theorem b50 {r : ℤ} {p : ℕ} (hp : p.Prime) (ho : Odd p) (h8 : p%8 = 3)
    (h : ((⟨r,1⟩ : Zsqrtd (-50))^p).im = 1) : False := by
  have h0 : p%8 ∈ [3] := by simp [h8]
  have h1 := refineClasses hp ho h0 96 96
    [3, 11, 35, 43, 59, 67, 83] [19, 91] (by decide +kernel)
    (splitExcl h 97 12 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have h2 := refineClasses hp ho h1 192 192
    [19, 91, 115, 187] [] (by decide +kernel)
    (splitExcl h 193 23 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  exact List.not_mem_nil h2

private theorem b58 {r : ℤ} {p : ℕ} (hp : p.Prime) (ho : Odd p) (h8 : p%8 = 3)
    (h : ((⟨r,1⟩ : Zsqrtd (-58))^p).im = 1) : False := by
  have h0 : p%8 ∈ [3] := by simp [h8]
  have h1 := refineClasses hp ho h0 8 8
    [3] [] (by decide +kernel)
    (smallExcl h 3 8 _ (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  exact List.not_mem_nil h1

private theorem b62 {r : ℤ} {p : ℕ} (hp : p.Prime) (ho : Odd p) (h8 : p%8 = 7)
    (h : ((⟨r,1⟩ : Zsqrtd (-62))^p).im = 1) : False := by
  have h0 : p%8 ∈ [7] := by simp [h8]
  have h1 := refineClasses hp ho h0 24 12
    [11] [7] (by decide +kernel)
    (splitExcl h 13 4 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have h2 := refineClasses hp ho h1 72 36
    [7, 31] [55] (by decide +kernel)
    (splitExcl h 37 7 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have h3 := refineClasses hp ho h2 288 288
    [55, 127, 199, 271] [] (by decide +kernel)
    (smallExcl h 17 288 _ (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  exact List.not_mem_nil h3

private theorem b66 {r : ℤ} {p : ℕ} (hp : p.Prime) (ho : Odd p) (h8 : p%8 = 3)
    (h : ((⟨r,1⟩ : Zsqrtd (-66))^p).im = 1) : False := by
  have h0 : p%8 ∈ [3] := by simp [h8]
  have h1 := refineClasses hp ho h0 16 16
    [3, 11] [] (by decide +kernel)
    (splitExcl h 17 6 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  exact List.not_mem_nil h1

private theorem b70 {r : ℤ} {p : ℕ} (hp : p.Prime) (ho : Odd p) (h8 : p%8 = 7)
    (h : ((⟨r,1⟩ : Zsqrtd (-70))^p).im = 1) : False := by
  have h0 : p%8 ∈ [7] := by simp [h8]
  have h1 := refineClasses hp ho h0 120 60
    [7, 11, 23, 43, 47, 59] [31, 79] (by decide +kernel)
    (splitExcl h 61 28 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have h2 := refineClasses hp ho h1 840 42
    [13, 19, 25, 31, 37] [631, 799] (by decide +kernel)
    (ramExcl hp h 7 42 _ (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have h3 := refineClasses hp ho h2 840 120
    [79] [631] (by decide +kernel)
    (smallExcl h 11 120 _ (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have h4 := refineClasses hp ho h3 2520 36
    [7, 31] [631] (by decide +kernel)
    (splitExcl h 37 2 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have h5 := refineClasses hp ho h4 20160 576
    [127, 271, 343, 415, 487, 559] [631, 15751] (by decide +kernel)
    (splitExcl h 577 63 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have h6 := refineClasses hp ho h5 40320 1152
    [55, 199, 631, 775] [] (by decide +kernel)
    (splitExcl h 1153 507 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  exact List.not_mem_nil h6

private theorem b78 {r : ℤ} {p : ℕ} (hp : p.Prime) (ho : Odd p) (h8 : p%8 = 7)
    (h : ((⟨r,1⟩ : Zsqrtd (-78))^p).im = 1) : False := by
  have h0 : p%8 ∈ [7] := by simp [h8]
  have h1 := refineClasses hp ho h0 72 36
    [7, 11, 23, 31, 35] [55] (by decide +kernel)
    (splitExcl h 37 12 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have h2 := refineClasses hp ho h1 1152 1152
    [55, 127, 199, 271, 343, 415, 487, 559, 631, 703, 775, 847, 919, 991, 1063, 1135] [] (by decide +kernel)
    (splitExcl h 1153 562 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  exact List.not_mem_nil h2

private theorem b82 {r : ℤ} {p : ℕ} (hp : p.Prime) (ho : Odd p) (h8 : p%8 = 3)
    (h : ((⟨r,1⟩ : Zsqrtd (-82))^p).im = 1) : False := by
  have h0 : p%8 ∈ [3] := by simp [h8]
  have h1 := refineClasses hp ho h0 8 8
    [3] [] (by decide +kernel)
    (smallExcl h 3 8 _ (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  exact List.not_mem_nil h1

private theorem b86 {r : ℤ} {p : ℕ} (hp : p.Prime) (ho : Odd p) (h8 : p%8 = 7)
    (h : ((⟨r,1⟩ : Zsqrtd (-86))^p).im = 1) : False := by
  have h0 : p%8 ∈ [7] := by simp [h8]
  have h1 := refineClasses hp ho h0 168 168
    [23, 31, 47, 71, 79, 95, 103, 143, 151] [7, 55, 127, 167] (by decide +kernel)
    (smallExcl h 13 168 _ (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have h2 := refineClasses hp ho h1 840 280
    [7, 111, 167, 223, 279] [127, 463, 631, 799] (by decide +kernel)
    (splitExcl h 281 40 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have h3 := refineClasses hp ho h2 36120 1806
    [85, 127, 169, 211, 253, 295, 337, 379, 421, 463, 505, 547, 589, 631, 673, 715, 757, 799, 841, 883, 925, 967, 1009, 1051, 1093, 1135, 1177, 1219, 1261, 1303, 1345, 1387, 1429, 1471, 1513, 1555, 1597, 1639, 1681, 1723, 1765] [1807, 9031, 23479, 30703] (by decide +kernel)
    (ramExcl hp h 43 1806 _ (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have h4 := refineClasses hp ho h3 469560 156
    [7, 19, 31, 43, 55, 67, 103, 115, 127, 139, 151] [23479, 117391, 211303, 399127] (by decide +kernel)
    (splitExcl h 157 68 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have h5 := refineClasses hp ho h4 939120 48
    [7] [117391, 493039, 680863, 868687] (by decide +kernel)
    (smallExcl h 7 48 _ (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have h6 := refineClasses hp ho h5 4695600 1200
    [79, 127, 223, 319, 367, 463, 559, 607, 703, 799, 847, 943, 1039, 1087, 1183] [117391, 1056511, 1995631, 2934751, 3873871] (by decide +kernel)
    (splitExcl h 1201 365 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have h7 := refineClasses hp ho h6 4695600 400
    [31, 111, 191, 271] [2934751] (by decide +kernel)
    (splitExcl h 401 77 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have h8 := refineClasses hp ho h7 103303200 352
    [15, 31, 47, 63, 79, 95, 159, 175, 191, 207, 223, 239, 271, 303, 335, 351] [2934751, 45195151, 78064351, 96846751] (by decide +kernel)
    (splitExcl h 353 175 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have h9 := refineClasses hp ho h8 103303200 616
    [127, 519] [45195151, 96846751] (by decide +kernel)
    (splitExcl h 617 78 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have h10 := refineClasses hp ho h9 206606400 2112
    [463, 1519, 2047] [96846751] (by decide +kernel)
    (splitExcl h 2113 315 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have h11 := refineClasses hp ho h10 826425600 768
    [31, 223, 415, 607] [] (by decide +kernel)
    (splitExcl h 769 107 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  exact List.not_mem_nil h11

private theorem b90 {r : ℤ} {p : ℕ} (hp : p.Prime) (ho : Odd p) (h8 : p%8 = 3)
    (h : ((⟨r,1⟩ : Zsqrtd (-90))^p).im = 1) : False := by
  have h0 : p%8 ∈ [3] := by simp [h8]
  have h1 := refineClasses hp ho h0 88 88
    [3, 11, 19, 27, 35, 43, 51, 59, 75, 83] [67] (by decide +kernel)
    (splitExcl h 89 34 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have h2 := refineClasses hp ho h1 1408 1408
    [67, 155, 243, 331, 419, 507, 595, 683, 771, 859, 947, 1035, 1123, 1211, 1299, 1387] [] (by decide +kernel)
    (splitExcl h 1409 649 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  exact List.not_mem_nil h2

end Lucas

theorem sieve (B r target : ℤ) (p : ℕ) (hp : p.Prime) (ho : Odd p)
    (h : (target = 1 ∧ (B=6 ∨ B=14 ∨ B=34 ∨ B=42 ∨ B=50 ∨ B=58 ∨ B=62 ∨
      B=66 ∨ B=70 ∨ B=78 ∨ B=82 ∨ B=86 ∨ B=90) ∧ p%8 = (if B%8=2 then 3 else 7)) ∨
      (B=2 ∧ target=5) ∨ (B=10 ∧ target= -3)) :
    ((⟨r,1⟩ : Zsqrtd (-B))^p).im ≠ target := by
  intro he
  rcases h with ⟨rfl,hB,h8⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rcases hB with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Lucas.b6 hp ho (by norm_num at h8; exact h8) he
    · exact Lucas.b14 hp ho (by norm_num at h8; exact h8) he
    · exact Lucas.b34 hp ho (by norm_num at h8; exact h8) he
    · exact Lucas.b42 hp ho (by norm_num at h8; exact h8) he
    · exact Lucas.b50 hp ho (by norm_num at h8; exact h8) he
    · exact Lucas.b58 hp ho (by norm_num at h8; exact h8) he
    · exact Lucas.b62 hp ho (by norm_num at h8; exact h8) he
    · exact Lucas.b66 hp ho (by norm_num at h8; exact h8) he
    · exact Lucas.b70 hp ho (by norm_num at h8; exact h8) he
    · exact Lucas.b78 hp ho (by norm_num at h8; exact h8) he
    · exact Lucas.b82 hp ho (by norm_num at h8; exact h8) he
    · exact Lucas.b86 hp ho (by norm_num at h8; exact h8) he
    · exact Lucas.b90 hp ho (by norm_num at h8; exact h8) he
  · apply Lucas.smallExcl he 3 2 [1] (by decide +kernel) (by decide +kernel)
    simp [Nat.odd_iff.mp ho]
  · apply Lucas.smallExcl he 3 8 [1,3,5,7] (by decide +kernel) (by decide +kernel)
    have := Nat.odd_iff.mp ho
    simp
    omega

end LN

namespace LN
namespace Ordinary

/-- Absorb the second coordinate of the base into the defining quadratic relation. -/
private theorem scale (g r s : ℤ) (p : ℕ) :
    let a := (⟨r,s⟩ : Zsqrtd (-g))^p
    let b := (⟨r,1⟩ : Zsqrtd (-(s^2*g)))^p
    a.re=b.re ∧ a.im=s*b.im := by
  induction p with
  | zero => simp
  | succ p ih =>
    dsimp only at ih ⊢
    rw [pow_succ _ p, pow_succ _ p]
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, ih.1, ih.2]
    constructor <;> ring

private theorem odd_re {g r s x h : ℤ} {p : ℕ} (hg : g%4=2) (hx : x%2=1)
    (hp : 0 < p) (hz : (⟨x,h⟩ : Zsqrtd (-g)) = (⟨r,s⟩ : Zsqrtd (-g))^p) :
    r%2=1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [pow_succ] at hz
  have he := congrArg Zsqrtd.re hz
  simp only [Zsqrtd.re_mul] at he
  by_contra hn
  have hr : r%2 = 0 := by omega
  have hg' : (-g)%2 = 0 := by omega
  rw [he, Int.add_emod, Int.mul_emod _ r, hr, Int.mul_emod _ s,
    Int.mul_emod (-g), hg'] at hx
  norm_num at hx

/-- A first-order expansion retaining just the linear term modulo 2 after division. -/
private theorem first {R : Type} [CommRing R] (k T V : R) (n : ℕ) :
    ∃ U : R, (1+4*k*(T+2*V))^n = 1+4*k*(n*T+2*U) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨U,hu⟩ := ih
    refine ⟨U+V+2*k*(n*T+2*U)*(T+2*V), ?_⟩
    rw [pow_succ, hu, Nat.cast_succ]
    ring

private theorem lift_power {R : Type} [CommRing R] (T V : R) (k n : ℕ)
    (hk : 0 < k) (hn : 0 < n) :
    ∃ (l : ℕ) (U : R), 0 < l ∧
      (1+4*(k:R)*(T+2*V))^n = 1+4*(l:R)*(T+2*U) := by
  induction n using Nat.strong_induction_on generalizing k V with
  | h n ih =>
    rcases Nat.even_or_odd n with he|ho
    · obtain ⟨j,rfl⟩ := he
      rw [← two_mul j, pow_mul]
      have hsq : (1+4*(k:R)*(T+2*V))^2 =
          1+4*((2*k:ℕ):R)*(T+2*(V+k*(T+2*V)^2)) := by push_cast; ring
      rw [hsq]
      exact ih j (by omega) _ _ (by omega) (by omega)
    · obtain ⟨j,rfl⟩ := ho
      obtain ⟨U,hU⟩ := first (k:R) T V (2*j+1)
      refine ⟨k, (j:R)*T+U, hk, ?_⟩
      rw [hU]
      push_cast
      ring

private theorem sq_emod (a m : ℤ) : a^2%m=(a%m)^2%m := by
  rw [pow_two, pow_two, Int.mul_emod]

private theorem four (B r : ℤ) (hr : r%2 = 1) (hb : B%4=2) :
    ∃ V : Zsqrtd (-B), (⟨r,1⟩ : Zsqrtd (-B))^4 = 1+4*(Zsqrtd.sqrtd+2*V) := by
  let X := (⟨r,1⟩ : Zsqrtd (-B))
  have hre : (X^4).re%8=1 := by
    have h : (X^4).re = (r^2-B)^2-4*B*r^2 := by simp [X,pow_succ]; ring
    rw [h]
    have hr8 : r^2%8=1 := by
      rw [sq_emod]
      have : r%8=1 ∨ r%8=3 ∨ r%8=5 ∨ r%8=7 := by omega
      rcases this with h|h|h|h <;> rw [h] <;> decide
    rw [Int.sub_emod, sq_emod, Int.sub_emod (r^2) B, hr8, Int.mul_emod (4*B), hr8]
    have : B%8=2 ∨ B%8=6 := by omega
    rcases this with h|h <;> rw [Int.mul_emod 4 B, h] <;> decide
  have him : (X^4).im%8=4 := by
    have h : (X^4).im = 4*(r*(r*r-B)) := by simp [X,pow_succ]; ring
    have hh : (r*(r*r-B))%2=1 := by
      rw [Int.mul_emod, Int.sub_emod, Int.mul_emod r r, hr, show B%2=0 by omega]
      decide
    rw [h]
    omega
  refine ⟨⟨(X^4).re/8, (X^4).im/8⟩, ?_⟩
  change X^4 = _
  apply Zsqrtd.ext <;> norm_num [Zsqrtd.sqrtd] <;> omega

private theorem conditions (B r : ℤ) (p : ℕ) (hp : p.Prime) (ho : Odd p)
    (hr : r%2 = 1) (hb : B%4=2) :
    let t := ((⟨r,1⟩ : Zsqrtd (-B))^p).im
    t%4=1 ∧ (t=1 → p%8 = (if B%8=2 then 3 else 7)) := by
  let X := (⟨r,1⟩ : Zsqrtd (-B))
  change (X^p).im%4=1 ∧ ((X^p).im=1 → _)
  obtain ⟨V,hV⟩ := four B r hr hb
  have hp1 := hp.one_lt
  have hpo := Nat.odd_iff.mp ho
  have hc : (∃ n : ℕ, 0 < n ∧ p=4*n+1) ∨ ∃ n : ℕ, p=4*n+3 := by
    by_cases h : p%4=1
    · exact Or.inl ⟨p/4,by omega,by omega⟩
    · exact Or.inr ⟨p/4,by omega⟩
  rcases hc with ⟨n,hn,he⟩ | ⟨n,he⟩
  · obtain ⟨l,U,hl,hU⟩ := lift_power Zsqrtd.sqrtd V 1 n (by decide) hn
    simp only [Nat.cast_one, mul_one] at hU
    have hu : (X^p).im = 1+4*(l:ℤ)*(r+2*(U.re+U.im*r)) := by
      rw [he,pow_add,pow_mul,hV,hU,pow_one]
      simp [X]
      ring
    rw [hu, mul_assoc (4:ℤ)]
    constructor
    · omega
    · intro h
      have hh : (4*(l:ℤ))*(r+2*(U.re+U.im*r)) ≠ 0 :=
        mul_ne_zero (by positivity) (by omega)
      exact False.elim (hh (by linarith only [h]))
  · obtain ⟨U,hU⟩ := first 1 Zsqrtd.sqrtd V n
    simp only [mul_one] at hU
    have hu : (X^p).im =
        (X^3).im + 4*((n:ℤ)*(X^3).re + 2*(U.re*(X^3).im+U.im*(X^3).re)) := by
      rw [he,pow_add,pow_mul,hV,hU]
      simp
      ring
    have hi : (X^3).im%8=(3-B)%8 := by
      have hi' : (X^3).im = 3*r^2-B := by simp [X,pow_succ]; ring
      rw [hi', Int.sub_emod, Int.mul_emod, sq_emod]
      have : r%8=1 ∨ r%8=3 ∨ r%8=5 ∨ r%8=7 := by omega
      rcases this with h|h|h|h <;> rw [h] <;> norm_num
    have hre : (X^3).re%2=1 := by
      have hh : (X^3).re = r*(r*r-3*B) := by simp [X,pow_succ]; ring
      rw [hh, Int.mul_emod, Int.sub_emod, Int.mul_emod r r,
        Int.mul_emod 3 B, hr, show B%2=0 by omega]
      decide
    have hn : ((n:ℤ)*(X^3).re)%2=(n:ℤ)%2 := by rw [Int.mul_emod,hre]; simp
    rw [hu]
    constructor
    · omega
    · split <;> omega

private theorem classify {g h s t : ℤ} (hh : h=1 ∨ (h=5 ∧ g=2) ∨ (h=3 ∧ g=10))
    (he : h=s*t) (ht : t%4=1) :
    (s=h ∧ t=1) ∨ (s^2*g=2 ∧ t=5) ∨ (s^2*g=10 ∧ t= -3) := by
  have hp : 0 < h := by omega
  have hu : |s| ≤ h := Int.le_of_dvd hp (by rw [abs_dvd]; exact ⟨t,he⟩)
  obtain ⟨hlo,hup⟩ := abs_le.mp hu
  have he' : s%2=1 := by
    by_contra hn
    have hh' : (s*t)%2=1 := by rw [← he]; omega
    rw [Int.mul_emod,show s%2=0 by omega, zero_mul] at hh'
    omega
  have hs : s= -5 ∨ s= -3 ∨ s= -1 ∨ s=1 ∨ s=3 ∨ s=5 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at he ⊢ <;> omega

end Ordinary

theorem ordinary (g h x : ℤ) (p : ℕ) (hp : p.Prime) (ho : Odd p) (hx : x%2=1)
    (hh : h=1 ∨ (h=5 ∧ g=2) ∨ (h=3 ∧ g=10))
    (hD : let B := h^2*g
          B=6 ∨ B=14 ∨ B=34 ∨ B=42 ∨ B=50 ∨ B=58 ∨ B=62 ∨ B=66 ∨
          B=70 ∨ B=78 ∨ B=82 ∨ B=86 ∨ B=90)
    (z : Zsqrtd (-g)) (hz : (⟨x,h⟩ : Zsqrtd (-g)) = z^p) : False := by
  have hg : g%4=2 := by
    rcases hh with rfl|⟨_,rfl⟩|⟨_,rfl⟩
    · simp only [one_pow,one_mul] at hD
      omega
    · decide
    · decide
  obtain ⟨r,s⟩ := z
  have hr := Ordinary.odd_re hg hx hp.pos hz
  let B := s^2*g
  let t := ((⟨r,1⟩ : Zsqrtd (-B))^p).im
  have he : h = s*t := (congrArg Zsqrtd.im hz).trans (Ordinary.scale g r s p).2
  have hs : s%2=1 := by
    by_contra hn
    have hh' : (s*t)%2=1 := by rw [← he]; omega
    rw [Int.mul_emod,show s%2=0 by omega, zero_mul] at hh'
    omega
  have hb : B%4=2 := by
    unfold B
    rw [Int.mul_emod, Ordinary.sq_emod, hg]
    rcases (by omega : s%4=1 ∨ s%4=3) with h|h <;> rw [h] <;> decide
  obtain ⟨ht,h8⟩ := Ordinary.conditions B r p hp ho hr hb
  refine sieve B r t p hp ho ?_ rfl
  rcases Ordinary.classify hh he ht with ⟨hs',ht'⟩|hu
  · exact Or.inl ⟨ht', by unfold B; rw [hs']; exact hD, h8 ht'⟩
  · exact Or.inr hu

end LN

namespace LN
namespace Quintic

private abbrev Q := Zsqrtd (-86)
private def V6 : Q := ⟨80,4⟩
private def V9 : Q := ⟨157,20⟩

private abbrev Good (V : Q) : Prop :=
  V = 1 ∨ V = V6 ∨ V = star V6 ∨ V = V9 ∨ V = star V9

-- Candidates (V,U) for V α = U^5 when both coefficients of α are nonnegative.
private def rows : List (Q × Q) :=
  [(1,1), (1,⟨2,0⟩), (star V6,⟨6,0⟩), (star V9,⟨9,0⟩), (star V9,⟨2,-1⟩),
   (V6,⟨2,1⟩), (V9,⟨7,-1⟩), (1,⟨4,0⟩), (V6,⟨4,-1⟩)]

private def check (d b : ℕ) : Bool :=
  let a := (d^5 - 86*b^2).sqrt
  if 0 < d ∧ a^2+86*b^2 = d^5 ∧ (3 ∣ d → ¬ 3 ∣ b) then
    rows.any fun w => decide (Good w.1 ∧ w.1 * (⟨a,b⟩:Q) = w.2^5)
  else true

private theorem tested :
    (List.range 19).all (fun d => (List.range 149).all (check d)) = true := by
  decide +kernel

private theorem positive (d a b : ℕ) (hd : 0 < d) (hd' : d ≤ 18)
    (hn : a^2+86*b^2 = d^5) (h3 : 3 ∣ d → ¬ 3 ∣ b) :
    ∃ V U : Q, Good V ∧ V*(⟨a,b⟩:Q) = U^5 := by
  have hb : b < 149 := by
    by_contra! h
    have hu := Nat.pow_le_pow_left hd' 5
    have hl := Nat.pow_le_pow_left h 2
    norm_num at hu hl
    omega
  have h := List.all_eq_true.mp (List.all_eq_true.mp tested d (List.mem_range.mpr (by omega)))
    b (List.mem_range.mpr hb)
  have he : d^5 - 86*b^2 = a^2 := by omega
  unfold check at h
  simp only [he,Nat.sqrt_eq',if_pos (show 0 < d ∧ a^2+86*b^2 = d^5 ∧
    (3 ∣ d → ¬ 3 ∣ b) from ⟨hd,hn,h3⟩)] at h
  obtain ⟨w,_,hw⟩ := List.any_eq_true.mp h
  exact ⟨w.1,w.2,of_decide_eq_true hw⟩

private theorem star_good {V : Q} (h : Good V) : Good (star V) := by
  rcases h with rfl|rfl|rfl|rfl|rfl <;> simp [Good]

private theorem classify (α : Q) (d : ℕ) (hd : 0 < d) (hd' : d ≤ 18)
    (hn : α.norm = (d:ℤ)^5) (h3 : 3 ∣ d → ¬ (3:ℤ) ∣ α.im) :
    ∃ V U : Q, Good V ∧ V*α = U^5 := by
  have hn' : α.re.natAbs^2 + 86*α.im.natAbs^2 = d^5 := by
    apply (Nat.cast_injective (R := ℤ))
    push_cast
    rw [sq_abs, sq_abs, ← hn, Zsqrtd.norm_def]
    ring
  have h3' : 3 ∣ d → ¬ 3 ∣ α.im.natAbs := by
    intro h
    have := h3 h
    omega
  let A : Q := ⟨α.re.natAbs,α.im.natAbs⟩
  obtain ⟨V,U,hV,hU⟩ := positive d _ _ hd hd' hn' h3'
  change V*A = U^5 at hU
  have hUs : star V * star A = (star U)^5 := by
    simpa [star_mul,star_pow,mul_comm] using congrArg star hU
  have hor : α = A ∨ α = -A ∨ α = star A ∨ α = -star A := by
    have hr : α.re = A.re ∨ α.re = -A.re := by simp only [A]; omega
    have hi : α.im = A.im ∨ α.im = -A.im := by simp only [A]; omega
    rcases hr with hr|hr <;> rcases hi with hi|hi
    · exact .inl (Zsqrtd.ext hr hi)
    · exact .inr (.inr (.inl (Zsqrtd.ext hr hi)))
    · exact .inr (.inr (.inr (Zsqrtd.ext hr (by simp [hi]))))
    · exact .inr (.inl (Zsqrtd.ext hr hi))
  rcases hor with h|h|h|h
  · exact ⟨V,U,hV,by rw [h]; exact hU⟩
  · exact ⟨V,-U,hV,by rw [h,mul_neg,hU]; ring⟩
  · exact ⟨star V,star U,star_good hV,by rw [h]; exact hUs⟩
  · exact ⟨star V,-star U,star_good hV,by rw [h,mul_neg,hUs]; ring⟩

private theorem scale {V U ρ α γ : Q} {t : ℤ} (hV : V.norm = t^5) (ht : t ≠ 0)
    (ha : α.norm ≠ 0) (hU : V*α = U^5) (hr : ρ^5 = α*γ) :
    ∃ B : Q, star V * γ = B^5 := by
  have hne : U ≠ 0 := by
    intro h0
    have h := congrArg Zsqrtd.norm hU
    rw [Zsqrtd.norm_mul,hV,h0,zero_pow (by decide : 5 ≠ 0),Zsqrtd.norm_zero] at h
    exact mul_ne_zero (pow_ne_zero _ ht) ha h
  have hs : Squarefree (86:ℤ).natAbs :=
    (Nat.squarefree_iff_nodup_primeFactorsList (by decide)).mpr (by decide +kernel)
  refine extract (by decide) hs (by decide) (by decide : 0 < 5) (↑t*ρ) U _ hne ?_
  rw [mul_pow, hr, ← hU, ← Int.cast_pow, ← hV, Zsqrtd.norm_eq_mul_conj]
  ring

-- Evaluate at roots of X²+86 modulo 6 and 3^6.
private theorem congr6 {γ B : Q} (h : star V6 * γ = B^5) :
    (6:ℤ) ∣ B.re-4*B.im := by
  let f : Q →+* ZMod 6 := Zsqrtd.lift ⟨((-4:ℤ):ZMod 6), by decide⟩
  have hf : f (star V6) = 0 := by decide
  have hh := congrArg f h
  rw [map_mul,hf,zero_mul,map_pow] at hh
  have ht : ∀ t : ZMod 6, t^5 = 0 → t = 0 := by decide +kernel
  have hu : ((B.re-4*B.im:ℤ):ZMod 6) = f B := by
    unfold f
    rw [Zsqrtd.lift_apply_apply]
    push_cast
    ring
  have hz := hu.trans (ht _ hh.symm)
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz

private theorem congr9 {γ B : Q} (h : star V9 * γ = B^5) :
    (9:ℤ) ∣ B.re-7*B.im := by
  let f : Q →+* ZMod 729 := Zsqrtd.lift ⟨((263:ℤ):ZMod 729), by decide⟩
  have hf : f (star V9) = 0 := by decide
  have hh := congrArg f h
  rw [map_mul,hf,zero_mul,map_pow] at hh
  have ht : ∀ t : ZMod 729, t^5 = 0 → 81*t = 0 := by decide +kernel
  have hu : ((81*(B.re+263*B.im):ℤ):ZMod 729) = 81*f B := by
    unfold f
    rw [Zsqrtd.lift_apply_apply]
    push_cast
    ring
  have hz := hu.trans (ht _ hh.symm)
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  norm_num at this
  omega

private theorem coeff {γ B V : Q} {t : ℤ} (hg : γ.im = 1) (hn : V.norm = t^5)
    (h : star V * γ = B^5) : (V*B^5).im = t^5 := by
  rw [← h, ← mul_assoc, ← Zsqrtd.norm_eq_mul_conj, hn]
  simp only [Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, hg, zero_mul,
    add_zero, mul_one]

private theorem wrong6 {γ B : Q} (hg : γ.im = 1) (h : star V6 * γ = B^5)
    (hF : ∀ R S : ℤ, 4*R^5 +80*R^4*S+100*R^3*S^2-320*R^2*S^3-355*R*S^4-4*S^5 ≠ 1) :
    False := by
  obtain ⟨R,hR⟩ := congr6 h
  have he := coeff hg (by decide : V6.norm = 6^5) h
  let S := B.im
  have hb : B = (⟨6*R+4*S,S⟩:Q) := Zsqrtd.ext (by change B.re = 6*R+4*B.im; omega) rfl
  apply hF R S
  rw [hb] at he
  simp only [V6, pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul] at he
  apply mul_left_cancel₀ (by decide : (6:ℤ)^5 ≠ 0)
  linear_combination he

private theorem wrong9 {γ B : Q} (hg : γ.im = 1) (h : star V9 * γ = B^5)
    (hG : ∀ R S : ℤ, 20*R^5+165*R^4*S+180*R^3*S^2-270*R^2*S^3-360*R*S^4-67*S^5 ≠ 1) :
    False := by
  obtain ⟨R,hR⟩ := congr9 h
  have he := coeff hg (by decide : V9.norm = 9^5) h
  let S := B.im
  have hb : B = (⟨9*R+7*S,S⟩:Q) := Zsqrtd.ext (by change B.re = 9*R+7*B.im; omega) rfl
  apply hG R S
  rw [hb] at he
  simp only [V9, pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul] at he
  apply mul_left_cancel₀ (by decide : (9:ℤ)^5 ≠ 0)
  linear_combination he

private theorem reflect {V B γ : Q} (h : star (star V)*γ = B^5) :
    star V * (-star γ) = (-star B)^5 := by
  rw [star_star] at h
  have he := congrArg star h
  rw [star_mul,star_pow] at he
  rw [mul_neg,mul_comm,he]
  ring

end Quintic
open Quintic

theorem exceptional (x : ℤ) (d : ℕ) (α ρ : Zsqrtd (-86)) (hd : 0 < d) (hd' : d ≤ 18)
    (hna : α.norm = (d:ℤ)^5) (hr : ρ^5 = α*⟨x,1⟩) (h3 : 3 ∣ d → ¬ (3:ℤ) ∣ α.im)
    (hF : ∀ R S : ℤ, 4*R^5 +80*R^4*S+100*R^3*S^2-320*R^2*S^3-355*R*S^4-4*S^5 ≠ 1)
    (hG : ∀ R S : ℤ, 20*R^5+165*R^4*S+180*R^3*S^2-270*R^2*S^3-360*R*S^4-67*S^5 ≠ 1) :
    ∃ z : Zsqrtd (-86), (⟨x,1⟩ : Zsqrtd (-86)) = z^5 := by
  obtain ⟨V,U,hV,hU⟩ := classify α d hd hd' hna h3
  have ha : α.norm ≠ 0 := by rw [hna]; positivity
  have hc : (-star (⟨x,1⟩:Zsqrtd (-86))).im = 1 := by simp
  rcases hV with rfl|rfl|rfl|rfl|rfl
  · obtain ⟨B,hB⟩ := scale (by decide : (1:Q).norm = 1^5) (by decide) ha hU hr
    exact ⟨B, by simpa using hB⟩
  · obtain ⟨B,hB⟩ := scale (by decide : V6.norm = 6^5) (by decide) ha hU hr
    exact (wrong6 rfl hB hF).elim
  · obtain ⟨B,hB⟩ := scale (by decide : (star V6).norm = 6^5) (by decide) ha hU hr
    exact (wrong6 hc (reflect hB) hF).elim
  · obtain ⟨B,hB⟩ := scale (by decide : V9.norm = 9^5) (by decide) ha hU hr
    exact (wrong9 rfl hB hG).elim
  · obtain ⟨B,hB⟩ := scale (by decide : (star V9).norm = 9^5) (by decide) ha hU hr
    exact (wrong9 hc (reflect hB) hG).elim

end LN

namespace LN
theorem solve (x y D : ℤ) (p : ℕ) (hD : Listed D) (hy0 : 0 ≤ y)
    (hp : p.Prime) (hp2 : p ≠ 2) (eq : x^2 + D = y^p)
    (hF : ∀ R S : ℤ, 4*R^5 +80*R^4*S+100*R^3*S^2-320*R^2*S^3-355*R*S^4-4*S^5 ≠ 1)
    (hG : ∀ R S : ℤ, 20*R^5+165*R^4*S+180*R^3*S^2-270*R^2*S^3-360*R*S^4-67*S^5 ≠ 1) :
    False := by
  have ho := hp.odd_of_ne_two hp2
  have hdpos : 0 < D := by unfold Listed at hD; omega
  have hx : x%2=1 := parity (by unfold Listed at hD; omega) hp.two_le eq
  have hy : 0 < y := by
    by_contra! h
    rw [show y = 0 by omega, zero_pow hp.ne_zero] at eq
    nlinarith
  obtain ⟨g,h,H,e,cap,rfl,hg,hs,h2,hh,hH,hc,he,ht⟩ := parameters D hD
  obtain ⟨k,s,d,a,hcop,hd,hbound,ha,hr,hk⟩ :=
    multiplier (by omega : 0 < g) (by omega : 0 < h) hH hy hp.two_le eq
  have hd' : d ≤ cap := by
    have := lt_of_le_of_lt hbound hc
    exact Nat.le_of_lt_succ (by exact_mod_cast lt_of_mul_lt_mul_right this hH.le)
  suffices hh' : ∃ z : Zsqrtd (-g), (⟨x,h⟩ : Zsqrtd (-g)) = z^p by
    obtain ⟨z,hz⟩ := hh'
    exact ordinary g h x p hp ho hx hh hD z hz
  have hp8 : p.Coprime 2 := Nat.coprime_two_right.mpr ho
  rcases he with rfl|⟨rfl,rfl,rfl,rfl⟩
  · exact class_step hg hs h2 hp ho (by decide : Even 8) (by decide)
      (hp8.pow_right 3) ht hd hd' a ha hr hk hcop
  · by_cases hf : p = 5
    · subst p
      refine exceptional x d a _ hd hd' ha hr ?_ hF hG
      intro hd3
      refine primitive (by decide : Nat.Prime 3) (by decide) (by decide : ¬ (3:ℤ) ∣ 86)
        (by decide : ¬ (3:ℤ) ∣ 1) (by decide : 0 < 5) hcop a ?_ hr hk
      rw [ha]
      exact dvd_pow (by exact_mod_cast hd3) (by decide)
    · have hp5 := (Nat.coprime_primes hp (by decide : Nat.Prime 5)).mpr hf
      exact class_step hg hs h2 hp ho (by decide : Even 10) (by decide)
        (hp8.mul_right hp5) ht hd hd' a ha hr hk hcop
end LN

/-- A common integral lattice for both quintic forms. -/
structure Quint where
  x : ℤ
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
deriving DecidableEq

namespace Quint

instance : Zero Quint := ⟨⟨0,0,0,0,0⟩⟩
instance : One Quint := ⟨⟨1,0,0,0,0⟩⟩
instance : Add Quint := ⟨fun x y => ⟨x.x+y.x, x.a+y.a, x.b+y.b, x.c+y.c, x.d+y.d⟩⟩
instance : Neg Quint := ⟨fun x => ⟨-x.x, -x.a, -x.b, -x.c, -x.d⟩⟩
instance : Mul Quint := ⟨fun x y =>
  ⟨x.x*y.x + 9*x.a*y.a + x.a*y.b + 15*x.a*y.c + x.b*y.a + 4*x.b*y.b + 2*x.b*y.c - 5*x.b*y.d + 15*x.c*y.a + 2*x.c*y.b + 29*x.c*y.c - 8*x.c*y.d - 5*x.d*y.b - 8*x.d*y.c + 38*x.d*y.d,
   x.x*y.a + x.a*y.x - 9*x.a*y.a - 2*x.a*y.b - 15*x.a*y.c - 2*x.b*y.a - 7*x.b*y.b - 4*x.b*y.c + 16*x.b*y.d - 15*x.c*y.a - 4*x.c*y.b - 32*x.c*y.c + 14*x.c*y.d + 16*x.d*y.b + 14*x.d*y.c - 38*x.d*y.d,
   x.x*y.b + 4*x.a*y.a + x.a*y.b + 8*x.a*y.c - 2*x.a*y.d + x.b*y.x + x.b*y.a + 7*x.b*y.b + 7*x.b*y.c - 22*x.b*y.d + 8*x.c*y.a + 7*x.c*y.b + 18*x.c*y.c - 18*x.c*y.d - 2*x.d*y.a - 22*x.d*y.b - 18*x.d*y.c + 60*x.d*y.d,
   x.x*y.c - 7*x.a*y.a + x.a*y.b - 13*x.a*y.c + x.b*y.a + 4*x.b*y.b + 2*x.b*y.c - 9*x.b*y.d + x.c*y.x - 13*x.c*y.a + 2*x.c*y.b - 20*x.c*y.c - 8*x.c*y.d - 9*x.d*y.b - 8*x.d*y.c + 22*x.d*y.d,
   x.x*y.d - x.a*y.a - 2*x.a*y.c + x.a*y.d - x.b*y.b - x.b*y.c + 3*x.b*y.d - 2*x.c*y.a - x.c*y.b - 4*x.c*y.c + 3*x.c*y.d + x.d*y.x + x.d*y.a + 3*x.d*y.b + 3*x.d*y.c - 10*x.d*y.d⟩⟩

theorem ext {x y : Quint} (hx : x.x = y.x) (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) (hd : x.d = y.d) :
    x = y := by cases x; cases y; simp_all
@[simp] theorem x_zero : (0 : Quint).x = 0 := rfl
@[simp] theorem x_one : (1 : Quint).x = 1 := rfl
@[simp] theorem x_neg (x : Quint) : (-x).x = -x.x := rfl
@[simp] theorem x_add (x y : Quint) : (x+y).x = x.x+y.x := rfl
@[simp] theorem x_mul (x y : Quint) : (x*y).x =
    x.x*y.x + 9*x.a*y.a + x.a*y.b + 15*x.a*y.c + x.b*y.a + 4*x.b*y.b + 2*x.b*y.c - 5*x.b*y.d + 15*x.c*y.a + 2*x.c*y.b + 29*x.c*y.c - 8*x.c*y.d - 5*x.d*y.b - 8*x.d*y.c + 38*x.d*y.d := rfl
@[simp] theorem a_zero : (0 : Quint).a = 0 := rfl
@[simp] theorem a_one : (1 : Quint).a = 0 := rfl
@[simp] theorem a_neg (x : Quint) : (-x).a = -x.a := rfl
@[simp] theorem a_add (x y : Quint) : (x+y).a = x.a+y.a := rfl
@[simp] theorem a_mul (x y : Quint) : (x*y).a =
    x.x*y.a + x.a*y.x - 9*x.a*y.a - 2*x.a*y.b - 15*x.a*y.c - 2*x.b*y.a - 7*x.b*y.b - 4*x.b*y.c + 16*x.b*y.d - 15*x.c*y.a - 4*x.c*y.b - 32*x.c*y.c + 14*x.c*y.d + 16*x.d*y.b + 14*x.d*y.c - 38*x.d*y.d := rfl
@[simp] theorem b_zero : (0 : Quint).b = 0 := rfl
@[simp] theorem b_one : (1 : Quint).b = 0 := rfl
@[simp] theorem b_neg (x : Quint) : (-x).b = -x.b := rfl
@[simp] theorem b_add (x y : Quint) : (x+y).b = x.b+y.b := rfl
@[simp] theorem b_mul (x y : Quint) : (x*y).b =
    x.x*y.b + 4*x.a*y.a + x.a*y.b + 8*x.a*y.c - 2*x.a*y.d + x.b*y.x + x.b*y.a + 7*x.b*y.b + 7*x.b*y.c - 22*x.b*y.d + 8*x.c*y.a + 7*x.c*y.b + 18*x.c*y.c - 18*x.c*y.d - 2*x.d*y.a - 22*x.d*y.b - 18*x.d*y.c + 60*x.d*y.d := rfl
@[simp] theorem c_zero : (0 : Quint).c = 0 := rfl
@[simp] theorem c_one : (1 : Quint).c = 0 := rfl
@[simp] theorem c_neg (x : Quint) : (-x).c = -x.c := rfl
@[simp] theorem c_add (x y : Quint) : (x+y).c = x.c+y.c := rfl
@[simp] theorem c_mul (x y : Quint) : (x*y).c =
    x.x*y.c - 7*x.a*y.a + x.a*y.b - 13*x.a*y.c + x.b*y.a + 4*x.b*y.b + 2*x.b*y.c - 9*x.b*y.d + x.c*y.x - 13*x.c*y.a + 2*x.c*y.b - 20*x.c*y.c - 8*x.c*y.d - 9*x.d*y.b - 8*x.d*y.c + 22*x.d*y.d := rfl
@[simp] theorem d_zero : (0 : Quint).d = 0 := rfl
@[simp] theorem d_one : (1 : Quint).d = 0 := rfl
@[simp] theorem d_neg (x : Quint) : (-x).d = -x.d := rfl
@[simp] theorem d_add (x y : Quint) : (x+y).d = x.d+y.d := rfl
@[simp] theorem d_mul (x y : Quint) : (x*y).d =
    x.x*y.d - x.a*y.a - 2*x.a*y.c + x.a*y.d - x.b*y.b - x.b*y.c + 3*x.b*y.d - 2*x.c*y.a - x.c*y.b - 4*x.c*y.c + 3*x.c*y.d + x.d*y.x + x.d*y.a + 3*x.d*y.b + 3*x.d*y.c - 10*x.d*y.d := rfl

set_option maxHeartbeats 5000000 in
instance : CommRing Quint where
  nsmul := nsmulRec
  zsmul := zsmulRec
  natCast n := ⟨n,0,0,0,0⟩
  intCast n := ⟨n,0,0,0,0⟩
  natCast_zero := by apply ext <;> norm_num
  natCast_succ n := by apply ext <;> simp
  intCast_ofNat n := by rfl
  intCast_negSucc n := by
    change (⟨Int.negSucc n,0,0,0,0⟩ : Quint) = -⟨((n+1:ℕ):ℤ),0,0,0,0⟩
    apply ext <;> simp [Int.negSucc_eq]
  zero_add x := by apply ext <;> simp
  add_zero x := by apply ext <;> simp
  neg_add_cancel x := by apply ext <;> simp
  add_comm x y := by apply ext <;> simp [add_comm]
  add_assoc x y z := by apply ext <;> simp [add_assoc]
  mul_one x := by apply ext <;> simp
  one_mul x := by apply ext <;> simp
  mul_zero x := by apply ext <;> simp
  zero_mul x := by apply ext <;> simp
  mul_comm x y := by apply ext <;> simp <;> ring
  mul_assoc x y z := by apply ext <;> simp <;> ring
  left_distrib x y z := by apply ext <;> simp <;> ring
  right_distrib x y z := by apply ext <;> simp <;> ring

@[simp] theorem x_intCast (n : ℤ) : (n : Quint).x = n := rfl
@[simp] theorem x_natCast (n : ℕ) : (n : Quint).x = n := rfl
@[simp] theorem x_sub (x y : Quint) : (x-y).x = x.x-y.x := rfl
@[simp] theorem a_intCast (n : ℤ) : (n : Quint).a = 0 := rfl
@[simp] theorem a_natCast (n : ℕ) : (n : Quint).a = 0 := rfl
@[simp] theorem a_sub (x y : Quint) : (x-y).a = x.a-y.a := rfl
@[simp] theorem b_intCast (n : ℤ) : (n : Quint).b = 0 := rfl
@[simp] theorem b_natCast (n : ℕ) : (n : Quint).b = 0 := rfl
@[simp] theorem b_sub (x y : Quint) : (x-y).b = x.b-y.b := rfl
@[simp] theorem c_intCast (n : ℤ) : (n : Quint).c = 0 := rfl
@[simp] theorem c_natCast (n : ℕ) : (n : Quint).c = 0 := rfl
@[simp] theorem c_sub (x y : Quint) : (x-y).c = x.c-y.c := rfl
@[simp] theorem d_intCast (n : ℤ) : (n : Quint).d = 0 := rfl
@[simp] theorem d_natCast (n : ℕ) : (n : Quint).d = 0 := rfl
@[simp] theorem d_sub (x y : Quint) : (x-y).d = x.d-y.d := rfl

def equiv : Quint ≃ₗ[ℤ] (Fin 5 → ℤ) where
  toFun x := ![x.x,x.a,x.b,x.c,x.d]
  invFun v := ⟨v 0,v 1,v 2,v 3,v 4⟩
  left_inv x := rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' k x := by
    ext i
    fin_cases i <;> simp [zsmul_eq_mul]

instance : IsAddTorsionFree Quint := by
  constructor
  intro n hn x y h
  apply equiv.injective
  apply nsmul_right_injective hn
  simpa only [map_nsmul] using congrArg equiv h

def gen : Quint := ⟨0,1,0,0,0⟩

theorem gen_pow : gen^5 = -20*gen^4 + 40*gen^3 + 20*gen^2 - 55*gen + 20 := by
  decide +kernel

theorem represent (z : Quint) : ∃ a b c d e : ℤ, (2:Quint)*z =
   (a:Quint) + (b:Quint)*gen + (c:Quint)*gen^2 + (d:Quint)*gen^3 + (e:Quint)*gen^4 := by
  refine ⟨2*z.x - 68*z.b + 26*z.c - 436*z.d,
    2*z.a + 81*z.b - 35*z.c + 551*z.d,
    60*z.b - 19*z.c + 371*z.d,
    -41*z.b + 21*z.c - 311*z.d,
    -2*z.b + z.c - 15*z.d, ?_⟩
  have g2 : gen^2 = ⟨9,-9,4,-7,-1⟩ := by decide +kernel
  have g3 : gen^3 = ⟨-182, 187, -86, 158, 22⟩ := by decide +kernel
  have g4 : gen^4 = ⟨3967, -4063, 1882, -3449, -481⟩ := by decide +kernel
  rw [g2, g3, g4]
  change ((↑(2:ℕ):Quint)*z) = _
  apply ext <;> simp only [gen,x_mul, x_add, x_intCast, x_natCast, a_mul, a_add, a_intCast, a_natCast, b_mul, b_add, b_intCast, b_natCast, c_mul, c_add, c_intCast, c_natCast, d_mul, d_add, d_intCast, d_natCast] <;> push_cast <;> ring

def Y (t : Bool) (R S : ℤ) : Quint := if t then ⟨0,R,0,S,0⟩ else ⟨-R,R,S,0,0⟩
def E : Fin 4 → Quint := ![⟨3,-7,1,4,0⟩,⟨-21,0,-7,0,-3⟩,⟨-1,0,1,2,0⟩,⟨-16,32,8,-19,-2⟩]
private def Ei : Fin 4 → Quint := ![⟨-59, -92, 39, 50, 23⟩, ⟨-5, 7, -11, -4, 2⟩, ⟨-28, 43, 7, -25, -4⟩, ⟨456, -4, 150, 13, 68⟩]

def U (i : Fin 4) : Quintˣ :=
  ⟨E i,Ei i,by fin_cases i <;> decide +kernel,by fin_cases i <;> decide +kernel⟩

@[simp] theorem U_val (i : Fin 4) : (U i : Quint) = E i := rfl

def dirU : Fin 4 → Fin 4 → ZMod 23 :=
  ![![9,21,7,7], ![19,16,5,8], ![4,5,20,22], ![14,2,1,9]]

def index (x : Fin 4 → ZMod 23) : ℕ :=
  (x 0).val+23*((x 1).val+23*((x 2).val+23*(x 3).val))

end Quint

namespace Quint

section UnitRank
open NumberField NumberField.InfinitePlace Polynomial

private noncomputable def poly5 : ℤ[X] :=
  X^5 + (C 20*X^4 + C (-40)*X^3 + C (-20)*X^2 + C 55*X + C (-20))

/-- The suborder generated by gen is a domain by Eisenstein at 5. -/
private theorem eisenstein5 : poly5.Monic ∧ Irreducible poly5 := by
  have hm : poly5.Monic := by
    unfold poly5
    apply monic_X_pow_add
    compute_degree
    decide
  have hd : poly5.natDegree = 5 := by unfold poly5; compute_degree <;> decide
  have hP : (Ideal.span ({5} : Set ℤ)).IsPrime :=
    (Ideal.span_singleton_prime (by decide : (5:ℤ) ≠ 0)).mpr (by norm_num)
  refine ⟨hm, irreducible_of_eisenstein_criterion hP ?_ ?_ ?_ ?_ hm.isPrimitive⟩
  · rw [hm.leadingCoeff, Ideal.mem_span_singleton]
    decide
  · intro i hi
    have h : i < 5 := hd ▸ coe_lt_degree.mp hi
    rw [Ideal.mem_span_singleton]
    interval_cases i <;>
      norm_num [poly5, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]
  · rw [← natDegree_pos_iff_degree_pos, hd]
    decide
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    norm_num [poly5, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]

private theorem lift5 :
    ∃ f : AdjoinRoot poly5 →+* Quint, Function.Injective f ∧
      ∀ z : Quint, ∃ w, f w = 2*z := by
  have he : eval₂ (Int.castRingHom Quint) gen poly5 = 0 := by
    simp only [poly5, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C,
      Int.coe_castRingHom, gen_pow]
    push_cast
    ring
  let f := AdjoinRoot.lift (Int.castRingHom Quint) gen he
  let g := AdjoinRoot.root poly5
  have hg : f g = gen := AdjoinRoot.lift_root he
  obtain ⟨hm,hi⟩ := eisenstein5
  have : IsDomain (AdjoinRoot poly5) := AdjoinRoot.isDomain_of_prime hi.prime
  have : Module.Finite ℤ (AdjoinRoot poly5) := hm.finite_adjoinRoot
  refine ⟨f, ?_, ?_⟩
  · refine (injective_iff_map_eq_zero _).mpr ?_
    intro z hz
    by_contra hn
    obtain ⟨r, hr, hr'⟩ := (Algebra.IsIntegral.isIntegral (R := ℤ) z).isAlgebraic.exists_nonzero_dvd
      (mem_nonZeroDivisors_of_ne_zero hn)
    have h := map_dvd f hr'
    rw [hz, zero_dvd_iff, ← RingHom.comp_apply] at h
    rw [Subsingleton.elim (f.comp (algebraMap ℤ (AdjoinRoot poly5))) (Int.castRingHom Quint)] at h
    exact hr (congrArg Quint.x h)
  · intro z
    obtain ⟨a,b,c,d,e,h⟩ := represent z
    refine ⟨(a:AdjoinRoot poly5) + b*g + c*g^2 + d*g^3 + e*g^4, ?_⟩
    rw [h]
    simp only [map_add, map_intCast, map_mul, map_pow, hg]

private theorem domain5 : IsDomain Quint := by
  obtain ⟨f, hf, hs⟩ := lift5
  have : IsDomain (AdjoinRoot poly5) := AdjoinRoot.isDomain_of_prime eisenstein5.2.prime
  have h (z : Quint) {a} (ha : f a = 2*z) (h0 : a = 0) : z = 0 := by
    rw [h0, map_zero] at ha
    refine ((nsmul_eq_zero_iff (n := 2) (a := z)).mp ?_).resolve_right (by decide)
    simpa only [nsmul_eq_mul, Nat.cast_ofNat] using ha.symm
  refine (isDomain_iff_noZeroDivisors_and_nontrivial Quint).mpr ⟨⟨?_⟩, ⟨⟨0,1,by decide⟩⟩⟩
  intro u v huv
  obtain ⟨a,ha⟩ := hs u
  obtain ⟨b,hb⟩ := hs v
  have h0 : a*b = 0 := by
    apply hf
    rw [map_mul, ha, hb, mul_mul_mul_comm, huv, mul_zero, map_zero]
  exact (mul_eq_zero.mp h0).imp (h u ha) (h v hb)

/-- In a free integral module one can divide a nontrivial relation by a prime
until at least one of its coefficients is prime to the chosen prime. -/
private theorem depVector (l : ℕ) (hl : l.Prime) {M : Type} [AddCommGroup M] [Module.Free ℤ M]
    [Module.Finite ℤ M] {n : ℕ} (u : Fin (n+1) → M) (h : Module.finrank ℤ M ≤ n) :
    ∃ c : Fin (n+1) → ℤ, (∃ i, ¬ (l : ℤ) ∣ c i) ∧ ∑ i, c i • u i = 0 := by
  classical
  have hn : ¬ LinearIndependent ℤ u := by
    intro hi
    have := hi.fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    omega
  rw [Fintype.linearIndependent_iff] at hn
  push Not at hn
  obtain ⟨f, hf, j, hj⟩ := hn
  have hex : ∃ k : ℕ, ∃ c : Fin (n+1) → ℤ,
      (c j).natAbs = k ∧ c j ≠ 0 ∧ ∑ i, c i • u i = 0 :=
    ⟨_, f, rfl, hj, hf⟩
  obtain ⟨c, hc, hne, hsum⟩ := Nat.find_spec hex
  refine ⟨c, ?_, hsum⟩
  by_contra he
  push Not at he
  choose b hb using he
  have hzero : (l : ℤ) • (∑ i, b i • u i) = 0 := by
    rw [Finset.smul_sum]
    simpa only [hb, mul_smul] using hsum
  have hbzero := (smul_eq_zero.mp hzero).resolve_left (by exact_mod_cast hl.ne_zero)
  have hbj : b j ≠ 0 := by intro h; exact hne (by rw [hb j, h, mul_zero])
  have hmin := Nat.find_min' hex (m := (b j).natAbs) ⟨b, rfl, hbj, hbzero⟩
  rw [← hc, hb, Int.natAbs_mul, Int.natAbs_natCast] at hmin
  exact (not_lt_of_ge hmin) (by simpa using Nat.mul_lt_mul_of_pos_right hl.one_lt (Int.natAbs_pos.mpr hbj))

/-- Dirichlet's theorem bounds the free rank and odd field degree forces
the torsion subgroup of the units to have exponent two. -/
private theorem depUnits (l : ℕ) (hl : l.Prime) {K : Type} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 5)
    (W : Fin 5 → (𝓞 K)ˣ) :
    ∃ c : Fin 5 → ℤ, (∃ i, ¬ (l : ℤ) ∣ c i) ∧ (∏ i, W i ^ c i)^2 = 1 := by
  classical
  have hunit : Units.rank K ≤ 4 := by
    rw [Units.rank, card_eq_nrRealPlaces_add_nrComplexPlaces]
    have := card_add_two_mul_card_eq_rank K
    omega
  have hrank := (Units.finrank_modTorsion K).le.trans hunit
  let q := QuotientGroup.mk' (Units.torsion K)
  obtain ⟨c, ho, hc⟩ := depVector l hl (fun i => Additive.ofMul (q (W i))) hrank
  refine ⟨c, ho, ?_⟩
  have ht : (∏ i, W i ^ c i) ∈ Units.torsion K := by
    rw [← QuotientGroup.eq_one_iff, ← ofMul_eq_zero, QuotientGroup.mk_prod, ofMul_prod]
    exact hc
  have odd : Odd (Module.finrank ℚ K) := ⟨2, hdeg⟩
  have h1 : (∏ i, W i ^ c i) = 1 ∨ (∏ i, W i ^ c i) = -1 :=
    Units.torsion_eq_one_or_neg_one_of_odd_finrank odd ⟨_, ht⟩
  rcases h1 with h1 | h1 <;> simp [h1]

private theorem depMap [IsDomain Quint]
    (K : Type) [Field K] [Algebra Quint K] [IsFractionRing Quint K] :
    ∃ e : Quint →+* 𝓞 K, Function.Injective e := by
  have : Module.Finite ℤ Quint := Module.Finite.equiv equiv.symm
  have : IsScalarTower ℤ Quint K := IsScalarTower.of_algebraMap_eq fun z => by simp
  let e : Quint →+* 𝓞 K :=
    { toFun := fun x => ⟨algebraMap Quint K x,
        (Algebra.IsIntegral.isIntegral (R := ℤ) x).algebraMap⟩
      map_zero' := RingOfIntegers.ext (map_zero (algebraMap Quint K))
      map_one' := RingOfIntegers.ext (map_one (algebraMap Quint K))
      map_mul' := fun x y => RingOfIntegers.ext (map_mul (algebraMap Quint K) x y)
      map_add' := fun x y => RingOfIntegers.ext (map_add (algebraMap Quint K) x y) }
  have hinj : Function.Injective e := by
    intro x y he
    exact IsFractionRing.injective Quint K (congrArg (fun z : 𝓞 K => (z : K)) he)
  exact ⟨e, hinj⟩

private theorem depDim [IsDomain Quint] (K : Type) [Field K] [CharZero K]
    [Algebra Quint K] [IsFractionRing Quint K] : Module.finrank ℚ K = 5 := by
  have : IsScalarTower ℤ Quint K := IsScalarTower.of_algebraMap_eq fun z => by simp
  rw [IsFractionRing.finrank_eq ℤ ℚ Quint K, equiv.finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-- The order has degree five, so its unit rank is at most four.
A relation primitive at 23 survives reduction of the exponents. -/
theorem rank (V : Fin 5 → Quintˣ) :
    ∃ c : Fin 5 → ℤ, (∃ i, ¬ (23:ℤ) ∣ c i) ∧ (∏ i, V i ^ c i)^2 = 1 := by
  have : IsDomain Quint := domain5
  have : CharZero Quint := ⟨fun _ _ h => Int.ofNat_injective (congrArg Quint.x h)⟩
  let K := FractionRing Quint
  have : CharZero K := charZero_of_injective_ringHom (IsFractionRing.injective Quint K)
  have hdim := depDim K
  have : FiniteDimensional ℚ K := FiniteDimensional.of_finrank_pos (by rw [hdim]; decide)
  have : NumberField K := NumberField.mk
  obtain ⟨e, hinj⟩ := depMap K
  let E := Units.map e.toMonoidHom
  obtain ⟨c, ho, hc⟩ := depUnits 23 (by decide) hdim (fun i => E (V i))
  refine ⟨c, ho, (Units.map_injective (f := e.toMonoidHom) hinj) ?_⟩
  rw [map_pow, map_prod, map_one]
  simpa only [map_zpow] using hc

end UnitRank
end Quint

namespace Quint

/-- Dual columns for the four prescribed residue directions. -/
private def dual : Fin 4 → Fin 4 → ZMod 23 :=
  ![![6,8,19,21], ![4,7,0,6], ![17,13,7,22], ![16,5,8,2]]

private theorem independent (a : Fin 4 → ZMod 23)
    (h : ∀ j, ∑ i, a i * dirU i j = 0) (k : Fin 4) : a k = 0 := by
  have inv : ∀ i j : Fin 4, ∑ u, dirU i u * dual u j = if i = j then 1 else 0 := by
    decide +kernel
  have he : ∑ j, (∑ i, a i * dirU i j) * dual j k = 0 := by simp [h]
  simp_rw [Finset.sum_mul, mul_assoc] at he
  rw [Finset.sum_comm] at he
  simp_rw [← Finset.mul_sum, inv] at he
  simpa using he

/-- Send a multiplicative relation up to sign to an additive relation. -/
private theorem relation (f : Additive Quintˣ →+ (Fin 4 → ZMod 23))
    (hf : ∀ i, f (Additive.ofMul (U i)) = dirU i)
    (V : Quintˣ) (c : Fin 5 → ℤ)
    (hc : (∏ i : Fin 5, (Fin.cons (α := fun _ => Quintˣ) V U i : Quintˣ) ^ c i)^2 = 1) (j : Fin 4) :
    (c 0 : ZMod 23) * f (Additive.ofMul V) j +
      (∑ i : Fin 4, (c i.succ : ZMod 23) * dirU i j) = 0 := by
  have h := congrArg (fun z : Quintˣ => f (Additive.ofMul z) j) hc
  simp only [ofMul_pow, ofMul_prod, ofMul_zpow, ofMul_one, map_nsmul, map_sum,
    map_zsmul, map_zero, Pi.smul_apply, Pi.zero_apply, Finset.sum_apply, zsmul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat] at h
  rw [Fin.sum_univ_succ] at h
  simp only [Fin.cons_zero, Fin.cons_succ, hf, Pi.mul_apply, Pi.intCast_apply] at h
  have h2 : (2 : ZMod 23) ≠ 0 := by decide
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  exact (mul_eq_zero.mp h).resolve_left h2

/-- Every logarithm with the prescribed values agrees on every unit. -/
theorem unique_maps (f g : Additive Quintˣ →+ (Fin 4 → ZMod 23))
    (hf : ∀ i, f (Additive.ofMul (U i)) = dirU i)
    (hg : ∀ i, g (Additive.ofMul (U i)) = dirU i)
    (V : Quintˣ) : f (Additive.ofMul V) = g (Additive.ofMul V) := by
  obtain ⟨c, ⟨i,hi⟩, hc⟩ := rank (Fin.cons (α := fun _ => Quintˣ) V U)
  have he : (c i : ZMod 23) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hi
  have hn : (c 0 : ZMod 23) ≠ 0 := by
    intro hz
    have hh := relation f hf V c hc
    simp only [hz, zero_mul, zero_add] at hh
    apply he
    cases i using Fin.cases with
    | zero => exact hz
    | succ i => exact independent (fun r => (c r.succ : ZMod 23)) hh i
  funext j
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  apply mul_left_cancel₀ hn
  exact add_right_cancel ((relation f hf V c hc j).trans (relation g hg V c hc j).symm)

end Quint

namespace Quint

private def dl139 (x : ZMod 139) : ZMod 23 :=
  let table : ℕ :=
    251222563413952019891564450230576106427879516406503922452550266608792313390566869692797747261517457497610496843549511011272327976308889282867052161074408641088799981299158278589342454273101464987069674226688
  (((table >>> (5*x.val)) % 32 : ℕ) : ZMod 23)

private theorem dl139_spec (x : ZMod 139) (hx : x ≠ 0) :
    (64 : ZMod 139) ^ (dl139 x).val = x^6 := by
  have hh : ∀ t : Fin 139, (t : ZMod 139) ≠ 0 →
      (64 : ZMod 139) ^ (dl139 t).val = (t : ZMod 139)^6 := by decide +kernel
  exact hh x hx

private theorem dl139_mul {x y : ZMod 139} (hx : x ≠ 0) (hy : y ≠ 0) :
    dl139 (x*y) = dl139 x + dl139 y := by
  have hp : IsPrimitiveRoot (64 : ZMod 139) 23 := by
    refine (IsPrimitiveRoot.iff (by decide : 0 < 23)).mpr ⟨by decide +kernel, ?_⟩
    have hh : ∀ j : Fin 23, 0 < j.val → (64 : ZMod 139)^j.val ≠ 1 := by decide +kernel
    intro l hl hlt
    exact hh ⟨l,hlt⟩ hl
  have : Fact (Nat.Prime 139) := ⟨by decide⟩
  apply ZMod.val_injective 23
  apply hp.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [dl139_spec _ (mul_ne_zero hx hy), ZMod.val_add, ← pow_eq_pow_mod _ hp.pow_eq_one]
  rw [pow_add,dl139_spec _ hx,dl139_spec _ hy,mul_pow]

private def stars139 : Fin 5 → ZMod 139 := ![125,95,82,16,79]
private def second139 : Fin 5 → ZMod 139 := ![41,23,77,14,133]
private def third139 : Fin 5 → ZMod 139 := ![51,127,6,102,106]
private def fourth139 : Fin 5 → ZMod 139 := ![24,35,41,63,75]

private def dir139 (w : Fin 5 → ZMod 139) : Fin 4 → ZMod 23 :=
  let a := dl139 (w 0) - dl139 (w 4)
  let b := dl139 (w 1) - dl139 (w 4)
  let c := dl139 (w 2) - dl139 (w 4)
  let d := dl139 (w 3) - dl139 (w 4)
  ![17*a+7*b+8*c+11*d, 22*a+14*c+18*d,
     2*a+16*b+11*c+18*d, 17*a+4*b+15*c+16*d]

private def point139 (t : Bool) (R S : ZMod 139) (i : Fin 5) : ZMod 139 :=
  if t then stars139 i * R + third139 i * S else (stars139 i - 1)*R + second139 i * S

private def basis139 : Fin 5 → Quint :=
  ![⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨0,0,0,1,0⟩,⟨0,0,0,0,1⟩]

private theorem expand139 (u : Quint) :
    u = ∑ i : Fin 5, (![u.x,u.a,u.b,u.c,u.d] i) • basis139 i := by
  apply ext <;> simp [Fin.sum_univ_succ,basis139,zsmul_eq_mul]

private def ev139 (i : Fin 5) : Quint →+ ZMod 139 where
  toFun u := u.x + stars139 i * u.a + second139 i * u.b + third139 i * u.c + fourth139 i * u.d
  map_zero' := by simp
  map_add' u v := by simp; ring

private theorem basis139_mul : ∀ i j k : Fin 5, ev139 i (basis139 j * basis139 k) =
    ev139 i (basis139 j) * ev139 i (basis139 k) := by decide +kernel

private theorem ev139_mul (i : Fin 5) (u v : Quint) :
    ev139 i (u*v) = ev139 i u * ev139 i v := by
  rw [expand139 u, expand139 v]
  simp only [Finset.sum_mul,Finset.mul_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, map_zsmul, map_zsmul, basis139_mul,
    map_zsmul,map_zsmul,smul_mul_assoc,mul_smul_comm]

private theorem ev139_ne (u : Quintˣ) (i : Fin 5) : ev139 i u ≠ 0 := by
  intro h
  have he := ev139_mul i u (↑(u⁻¹) : Quint)
  rw [h,zero_mul,Units.mul_inv] at he
  have h1 : ev139 i 1 = 1 := by simp [ev139]
  exact (by decide : (1:ZMod 139) ≠ 0) (h1.symm.trans he)

private theorem dir139_mul (u v : Quintˣ) :
    dir139 (fun i => ev139 i (u*v : Quintˣ)) =
      dir139 (fun i => ev139 i u) + dir139 (fun i => ev139 i v) := by
  have h (i : Fin 5) : dl139 (ev139 i (u*v : Quintˣ)) =
      dl139 (ev139 i u) + dl139 (ev139 i v) := by
    rw [Units.val_mul,ev139_mul,dl139_mul (ev139_ne u i) (ev139_ne v i)]
  funext i
  fin_cases i <;> simp [dir139,h,-Units.val_mul] <;> ring

/-- Four independent differences of discrete logs of the five reductions modulo 139.
The final linear change of basis matches the directions on the four known units. -/
def log139 : Additive Quintˣ →+ (Fin 4 → ZMod 23) where
  toFun w := dir139 (fun i => ev139 i w.toMul)
  map_zero' := by
    have hh : dir139 (fun i => ev139 i (1 : Quint)) = 0 := by
      funext i
      fin_cases i <;> simp [dir139,ev139]
    exact hh
  map_add' u v := dir139_mul u.toMul v.toMul

theorem log139_U (i : Fin 4) : log139 (Additive.ofMul (U i)) = dirU i := by
  change dir139 (fun j => ev139 j (E i)) = dirU i
  have hh : ∀ a b : Fin 4, dir139 (fun j => ev139 j (E a)) b = dirU a b := by decide +kernel
  exact funext (hh i)

private theorem ev139_Y (t : Bool) (R S : ℤ) :
    (fun i => ev139 i (Y t R S)) = point139 t R S := by
  funext i
  cases t <;> simp [ev139,Y,point139]
  ring

/-- The projective points modulo 139 produce at most 135 directions on either form.
The list is a sparse representation of the bitset on the four-dimensional space. -/
def mask (t : Bool) : ℕ :=
  let ids : List ℕ := if t then [
      1263, 3879, 5227, 10775, 13189, 20184, 21938, 22331, 22466, 23972,
      24028, 28496, 38016, 40308, 45104, 45759, 48285, 50551, 51245, 53698,
      55979, 56984, 59393, 60604, 63851, 64701, 66413, 67659, 73854, 74381,
      76433, 77815, 78500, 81588, 88883, 93076, 95290, 100541, 102876, 103823,
      104805, 108274, 114242, 114301, 116672, 116922, 117913, 118833, 119273, 119748,
      123184, 126293, 127411, 131161, 131353, 134396, 134560, 139551, 139653, 140586,
      141077, 141945, 143096, 144447, 146140, 156235, 162517, 165167, 167974, 169950,
      171060, 173425, 175718, 177500, 182365, 183656, 186464, 186854, 189421, 189615,
      191840, 192144, 193824, 194085, 194840, 194932, 197322, 197470, 203319, 203682,
      206996, 207192, 208583, 208808, 209518, 210211, 210273, 212320, 212592, 213436,
      213452, 217364, 218951, 219699, 224192, 225235, 225484, 226321, 227141, 229561,
      231438, 232158, 233130, 233188, 234070, 234116, 235395, 236282, 238406, 238560,
      239292, 243702, 245157, 248544, 250813, 254099, 255591, 258368, 258526, 260411,
      260793, 260859, 261747, 276515, 279010]
    else [
      5981, 6742, 7940, 11750, 13999, 15484, 15631, 18555, 20113, 20684,
      23611, 34586, 38015, 39308, 40176, 40870, 44529, 45964, 51258, 52658,
      53203, 58165, 61368, 61664, 62150, 65779, 66732, 70499, 70557, 75354,
      77314, 78579, 78816, 85601, 85613, 86886, 88781, 89766, 95299, 97735,
      101093, 103223, 105375, 109625, 111516, 116877, 117780, 120945, 125009, 125022,
      127826, 129527, 132683, 137266, 141052, 141089, 142329, 143492, 145230, 145749,
      146402, 146715, 153037, 154481, 157393, 157748, 157886, 158063, 161758, 164820,
      165989, 166944, 168482, 172285, 172410, 173841, 179454, 180546, 180547, 183280,
      186142, 187453, 189751, 191169, 193598, 194451, 196132, 196902, 201978, 204687,
      205284, 207087, 207107, 208877, 209480, 210135, 213222, 215168, 219646, 223398,
      223409, 226228, 226607, 227293, 227512, 229650, 230052, 230401, 232862, 233787,
      238138, 238154, 245291, 246195, 248647, 248957, 249619, 250822, 251937, 253099,
      255714, 256617, 260068, 261715, 263941, 265683, 267765, 268150, 269170, 269467,
      271050, 272593, 274284, 278512, 279824]
  ids.foldl (fun m j => m ||| (1 <<< j)) 0

private theorem chart139 (t : Bool) (R S : ZMod 139) (h : S = 1 ∨ (R = 1 ∧ S = 0))
    (hw : ∀ i, point139 t R S i ≠ 0) :
    Nat.testBit (mask t) (index (dir139 (point139 t R S))) = true := by
  rcases h with rfl | ⟨rfl,rfl⟩
  · have hh : ∀ b : Bool, ∀ r : Fin 139, (∀ i, point139 b r 1 i ≠ 0) →
        Nat.testBit (mask b) (index (dir139 (point139 b r 1))) = true := by decide +kernel
    exact hh t R hw
  · have hh : ∀ b : Bool, (∀ i, point139 b 1 0 i ≠ 0) →
        Nat.testBit (mask b) (index (dir139 (point139 b 1 0))) = true := by decide +kernel
    exact hh t hw

private theorem scale139 {x y : Fin 5 → ZMod 139} {a : ZMod 139}
    (h : ∀ i, y i = a*x i) (hy : ∀ i, y i ≠ 0) :
    dir139 y = dir139 x ∧ ∀ i, x i ≠ 0 := by
  have ha : a ≠ 0 := by
    intro he
    exact hy 0 (by rw [h,he,zero_mul])
  have hx (i : Fin 5) : x i ≠ 0 := by
    intro he
    exact hy i (by rw [h,he,mul_zero])
  have hd (i : Fin 5) : dl139 (y i) - dl139 (y 4) = dl139 (x i) - dl139 (x 4) := by
    rw [h,h,dl139_mul ha (hx i),dl139_mul ha (hx 4), add_sub_add_left_eq_sub]
  exact ⟨by unfold dir139; simp only [hd], hx⟩

private theorem point139_mask (t : Bool) (R S : ZMod 139)
    (hw : ∀ i, point139 t R S i ≠ 0) :
    Nat.testBit (mask t) (index (dir139 (point139 t R S))) = true := by
  have : Fact (Nat.Prime 139) := ⟨by decide⟩
  by_cases hs : S = 0
  · have he (i : Fin 5) : point139 t R S i = R * point139 t 1 0 i := by
      unfold point139
      rw [hs]
      split <;> ring
    obtain ⟨hd,hx⟩ := scale139 he hw
    rw [hd]
    exact chart139 t 1 0 (Or.inr ⟨rfl,rfl⟩) hx
  · have he (i : Fin 5) : point139 t R S i = S * point139 t (R/S) 1 i := by
      unfold point139
      split <;> field_simp
    obtain ⟨hd,hx⟩ := scale139 he hw
    rw [hd]
    exact chart139 t (R/S) 1 (Or.inl rfl) hx

theorem log139_mask (t : Bool) (R S : ℤ) (V : Quintˣ) (hv : (V : Quint) = Y t R S) :
    Nat.testBit (mask t) (index (log139 (Additive.ofMul V))) = true := by
  change Nat.testBit (mask t) (index (dir139 (fun i => ev139 i V))) = true
  have he : (fun i => ev139 i V) = point139 t R S := by rw [hv,ev139_Y]
  rw [he]
  apply point139_mask
  rw [← he]
  exact ev139_ne V

end Quint

namespace Quint

def base (t : Bool) (i : ℕ) := if i = 23 then Y t 1 0 else Y t (i:ℤ) 1

def tangent (t : Bool) (i : ℕ) := if i = 23 then Y t 0 1 else Y t 1 0

private theorem linY (t : Bool) (R S : ℤ) :
    Y t R S = (R : Quint) * Y t 1 0 + (S : Quint) * Y t 0 1 := by
  cases t <;> apply ext <;> simp [Y]

private theorem not_both (t : Bool) (R S : ℤ) (hv : IsUnit (Y t R S)) (hs : (23:ℤ) ∣ S) :
    ¬ (23:ℤ) ∣ R := by
  rintro ⟨r,rfl⟩
  obtain ⟨s,rfl⟩ := hs
  have hd : (23 : Quint) ∣ Y t (23*r) (23*s) := by
    refine ⟨Y t r s, ?_⟩
    rw [linY t (23*r) (23*s), linY t r s]
    push_cast
    ring
  obtain ⟨q,hq⟩ := (show (23:Quint) ∣ 1 from hd.trans hv.dvd)
  have he := congrArg Quint.x hq
  change (1:Quint).x = ((↑(23:ℕ) : Quint)*q).x at he
  simp only [x_mul,x_one,x_natCast,a_natCast,b_natCast,c_natCast,d_natCast] at he
  norm_num at he
  omega

private theorem normalize_inv (S : ℤ) (hs : ¬ (23:ℤ) ∣ S) :
    ∃ b : ℤ, ¬ (23:ℤ) ∣ b ∧ (529:ℤ) ∣ b*S-1 := by
  have h : IsCoprime (23:ℤ) S := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    apply (show Nat.Prime (23:ℤ).natAbs by decide).coprime_iff_not_dvd.mpr
    exact fun hd => hs (Int.natAbs_dvd_natAbs.mp hd)
  have h2 : IsCoprime (529:ℤ) S := h.pow_left (m := 2)
  obtain ⟨a,b,he⟩ := h2
  refine ⟨b, ?_, -a, by linear_combination he⟩
  rintro ⟨u,rfl⟩
  have hd : (23:ℤ) ∣ 1 := ⟨23*a + u*S, by linear_combination -he⟩
  norm_num at hd

private theorem chart_mod (t : Bool) (R S b A B : ℤ) (ha : (529:ℤ) ∣ b*R-A)
    (hb : (529:ℤ) ∣ b*S-B) :
    (529:Quint) ∣ (b:Quint)*Y t R S - ((A:Quint)*Y t 1 0 + (B:Quint)*Y t 0 1) := by
  obtain ⟨r,hr⟩ := ha
  obtain ⟨s,hs⟩ := hb
  have hr' : (b:Quint)*R-A = 529*r := by simpa using congrArg (fun z : ℤ => (z:Quint)) hr
  have hs' : (b:Quint)*S-B = 529*s := by simpa using congrArg (fun z : ℤ => (z:Quint)) hs
  rw [linY t R S]
  refine ⟨(r:Quint)*Y t 1 0 + (s:Quint)*Y t 0 1, ?_⟩
  linear_combination (Y t 1 0) * hr' + (Y t 0 1) * hs'

/-- The projective line modulo 23 has one exceptional chart at infinity.
In each chart the coordinate u records the second base-23 digit. -/
theorem chart (t : Bool) (R S : ℤ) (hv : IsUnit (Y t R S)) :
    ∃ (b : ℤ) (i : Fin 24) (u : Fin 23), ¬ (23:ℤ) ∣ b ∧
      (529:Quint) ∣ (b:Quint) * Y t R S -
        (base t i.val + 23 * ((u.val:ℕ):Quint) * tangent t i.val) := by
  by_cases hs : (23:ℤ) ∣ S
  · obtain ⟨b,hb,hbR⟩ := normalize_inv R (not_both t R S hv hs)
    obtain ⟨s,rfl⟩ := hs
    let u : Fin 23 := ⟨(b*s % 23).toNat, by omega⟩
    have hu : (529:ℤ) ∣ b * (23*s) - 23*u.val := by
      rw [show b*(23*s) = 23*(b*s) by ring]
      dsimp [u]
      omega
    refine ⟨b,23,u,hb,?_⟩
    have h := chart_mod t R (23*s) b 1 (23*u.val) hbR hu
    simpa [base,tangent] using h
  · obtain ⟨b,hb,hbS⟩ := normalize_inv S hs
    let i : Fin 24 := ⟨(b*R % 23).toNat, by omega⟩
    let u : Fin 23 := ⟨((b*R / 23) % 23).toNat, by omega⟩
    have hi : i.val ≠ 23 := by dsimp [i]; omega
    have hu : (529:ℤ) ∣ b*R - ((i.val:ℤ) + 23*u.val) := by
      dsimp [i,u]
      omega
    refine ⟨b,i,u,hb,?_⟩
    have h := chart_mod t R S b ((i.val:ℤ) + 23*u.val) 1 hu hbS
    rw [base,tangent,if_neg hi,if_neg hi,linY t (i.val:ℤ) 1]
    push_cast at h ⊢
    convert h using 2
    ring

end Quint

namespace Quint

/-- Reduce coefficients after each squaring. -/
def red (z : Quint) : Quint :=
  ⟨z.x%529,z.a%529,z.b%529,z.c%529,z.d%529⟩

private def bits : List Bool :=
  [true,true,true,true,true,false,false,false,true,false,true,false,false,false,true,false,false,false]

private def num : List Bool → ℕ
  | [] => 1
  | b::d => if b then num d * 2 + 1 else num d * 2

private def sqpow (z : Quint) : List Bool → Quint
  | [] => z
  | b::d =>
    let w := sqpow z d
    let s := w*w
    if b then red (s*z) else red s

def ferm : ℕ := 279840
def auxPow (z : Quint) : Quint := sqpow z bits

private theorem red_dvd (z : Quint) : (529:Quint) ∣ z - red z := by
  refine ⟨⟨z.x/529,z.a/529,z.b/529,z.c/529,z.d/529⟩, ?_⟩
  have hn : (529 : Quint) = ⟨529,0,0,0,0⟩ := rfl
  rw [hn]
  apply ext <;> simp [red] <;> omega

private theorem sqpow_mod (z : Quint) (d : List Bool) :
    (529:Quint) ∣ z ^ num d - sqpow z d := by
  induction d with
  | nil => simp [sqpow,num]
  | cons b d ih =>
    have h := ih.trans (sub_dvd_pow_sub_pow (z ^ num d) (sqpow z d) 2)
    rw [sq (sqpow z d)] at h
    cases b
    · simp only [sqpow,num, Bool.false_eq_true, if_false,pow_mul]
      simpa only [sub_add_sub_cancel] using dvd_add h (red_dvd (sqpow z d * sqpow z d))
    · have h' := dvd_mul_of_dvd_left h z
      rw [sub_mul] at h'
      simp only [sqpow,num,if_true]
      rw [pow_succ, pow_mul]
      simpa only [sub_add_sub_cancel] using dvd_add h' (red_dvd (sqpow z d * sqpow z d * z))

theorem auxPow_mod (z : Quint) : (529:Quint) ∣ z^(ferm-1) - auxPow z := by
  rw [show ferm - 1 = num bits by decide]
  exact sqpow_mod z bits

private theorem small_dvd (x : Quint) (h : x.x % 23 = 0 ∧ x.a % 23 = 0 ∧
    x.b % 23 = 0 ∧ x.c % 23 = 0 ∧ x.d % 23 = 0) : (23:Quint) ∣ x := by
  refine ⟨⟨x.x/23,x.a/23,x.b/23,x.c/23,x.d/23⟩, ?_⟩
  rw [show (23:Quint) = ⟨23,0,0,0,0⟩ by rfl]
  apply ext <;> simp <;> omega

private theorem gen_frob : (23:Quint) ∣ gen^(23^4) - gen := by
  have hpow : gen^(23^4) = gen^(ferm-1) * gen^2 := by rw [← pow_add]; rfl
  rw [hpow]
  have h := dvd_mul_of_dvd_left (auxPow_mod gen) (gen^2)
  rw [sub_mul] at h
  have hh : (23:Quint) ∣ auxPow gen * gen^2 - gen := by
    apply small_dvd
    decide +kernel
  have h23 : (23:Quint) ∣ 529 := ⟨23,by norm_num⟩
  simpa only [sub_add_sub_cancel] using dvd_add (h23.trans h) hh

private theorem rel (x y : Quint) :
    (23:Quint) ∣ x-y ↔
      Ideal.Quotient.mk (Ideal.span {(23:Quint)}) x =
        Ideal.Quotient.mk (Ideal.span {(23:Quint)}) y := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]

private theorem char23 : CharP (Quint ⧸ Ideal.span {(23:Quint)}) 23 := by
  refine ⟨fun n => ?_⟩
  rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(23:Quint)})),
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨t, ht⟩
    apply Int.natCast_dvd_natCast.mp
    refine ⟨t.x, ?_⟩
    rw [show (23:Quint) = ⟨23,0,0,0,0⟩ by rfl] at ht
    simpa using congrArg Quint.x ht
  · rintro ⟨a, rfl⟩
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact dvd_mul_right _ _

/-- Frobenius has order dividing four in the reduction modulo 23. -/
theorem ferm_dvd (z : Quintˣ) : (23:Quint) ∣ (z:Quint)^ferm - 1 := by
  apply z.isUnit.dvd_mul_right.mp
  rw [sub_mul, one_mul, ← pow_succ, show ferm+1 = 23^4 by rfl, rel, map_pow]
  let I := Ideal.span {(23:Quint)}
  let f := Ideal.Quotient.mk I
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  let : CharP (Quint ⧸ I) 23 := char23
  let F := (iterateFrobenius (Quint ⧸ I) 23 4).comp f
  change F (z:Quint) = f (z:Quint)
  have hg : F gen = f gen := by
    have hh := (rel _ _).mp gen_frob
    rw [map_pow] at hh
    exact hh
  have two : IsUnit (2 : Quint ⧸ I) := by
    apply isUnit_of_dvd_one
    refine ⟨12,?_⟩
    have h23 := CharP.cast_eq_zero (Quint ⧸ I) 23
    norm_num at h23
    linear_combination -h23
  apply two.mul_right_inj.mp
  obtain ⟨a,b,c,d,e,h⟩ := represent z
  calc
    _ = F (2*(z:Quint)) := by rw [map_mul, map_ofNat]
    _ = f (2*(z:Quint)) := by rw [h]; simp only [map_add, map_mul, map_intCast, map_pow, hg]
    _ = _ := by rw [map_mul, map_ofNat]


/-- Omit the constant component. -/
def projection (x : Quint) : Fin 4 → ZMod 23 := ![x.a,x.b,x.c,x.d]

def direction (x : Quint) : Fin 4 → ZMod 23 :=
  ![(↑(x.a/23) : ZMod 23), (↑(x.b/23) : ZMod 23), (↑(x.c/23) : ZMod 23), (↑(x.d/23) : ZMod 23)]

theorem projection_add (x y : Quint) : projection (x+y) = projection x + projection y := by
  ext i; fin_cases i <;> simp [projection]

theorem projection_mul (k : ℤ) (x : Quint) :
    projection ((k:Quint)*x) = (k:ZMod 23) • projection x := by
  ext i; fin_cases i <;> simp [projection]

theorem projection_cast (k : ℤ) : projection (k:Quint) = 0 := by
  ext i; fin_cases i <;> simp [projection]

theorem projection_congr {x y : Quint} (h : (23 : Quint) ∣ x-y) :
    projection x = projection y := by
  obtain ⟨z,hz⟩ := h
  have he : (23:Quint) = ((23:ℤ):Quint) := by norm_num
  rw [sub_eq_iff_eq_add'.mp hz, projection_add, he, projection_mul]
  rw [show ((23:ℤ):ZMod 23) = 0 by decide, zero_smul,add_zero]

theorem direction_add (x y : Quint) :
    direction (x + 23*y) = direction x + projection y := by
  rw [show (23:Quint) = ⟨23,0,0,0,0⟩ by rfl]
  ext i; fin_cases i <;> simp [projection,direction,Int.add_mul_ediv_left]

theorem direction_congr {x y : Quint} (h : (529 : Quint) ∣ x-y) :
    direction x = direction y := by
  obtain ⟨z,hz⟩ := h
  rw [sub_eq_iff_eq_add'.mp hz, show (529:Quint) = 23*23 by norm_num, mul_assoc,
    direction_add]
  have he : projection (23*z) = 0 := by
    rw [show (23:Quint) = ((23:ℤ):Quint) by norm_num, projection_mul]
    rw [show ((23:ℤ):ZMod 23) = 0 by decide, zero_smul]
  rw [he,add_zero]

theorem direction_one : direction 1 = 0 := by
  ext i; fin_cases i <;> simp [direction]

end Quint

namespace Quint

private theorem dir_mul (x y : Quint) (hx : (23:Quint) ∣ x-1) (hy : (23:Quint) ∣ y-1) :
    direction (x*y) = direction x + direction y := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  rw [sub_eq_iff_eq_add'.mp ha,sub_eq_iff_eq_add'.mp hb]
  calc
    _ = direction (1 + 23*(a+b)) := by
      apply direction_congr
      exact ⟨a*b,by ring⟩
    _ = _ := by simp only [direction_add, direction_one, projection_add, zero_add]

def log23 : Additive Quintˣ →+ (Fin 4 → ZMod 23) where
  toFun x := direction ((x.toMul:Quint)^ferm)
  map_zero' := by
    change direction ((1:Quint)^ferm) = 0
    rw [one_pow, direction_one]
  map_add' x y := by
    change direction (((x.toMul:Quint)*(y.toMul:Quint))^ferm) = _
    rw [mul_pow]
    exact dir_mul _ _ (ferm_dvd _) (ferm_dvd _)

theorem log23_U (i : Fin 4) : log23 (Additive.ofMul (U i)) = dirU i := by
  change direction (((U i):Quint)^ferm) = _
  rw [U_val]
  have h : direction ((E i)^ferm) = direction (auxPow (E i) * E i) := by
    apply direction_congr
    have hh := dvd_mul_of_dvd_left (auxPow_mod (E i)) (E i)
    rw [sub_mul, ← pow_succ, Nat.sub_add_cancel (by decide : 1 ≤ ferm)] at hh
    exact hh
  rw [h]
  clear h
  revert i
  have h : ∀ i j, direction (auxPow (E i) * E i) j = dirU i j := by decide +kernel
  exact fun i => funext (h i)

/-- Scalar changes prime to 23 have no effect on the four retained coordinates. -/
theorem log23_scalar (b : ℤ) (hb : ¬ (23:ℤ) ∣ b) (V : Quintˣ) :
    log23 (Additive.ofMul V) = direction (((b:Quint)*V)^ferm) := by
  have hh : (23:ℤ) ∣ b^ferm-1 := by
    let : Fact (Nat.Prime 23) := ⟨by decide⟩
    have ht : (b:ZMod 23) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hb
    change ((23:ℕ):ℤ) ∣ b^ferm - 1
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, Int.cast_one]
    rw [show ferm = (23-1)*12720 by rfl, pow_mul,
      ZMod.pow_card_sub_one_eq_one ht, one_pow, sub_self]
  have hs : (23:Quint) ∣ (b:Quint)^ferm-1 := by
    simpa only [Int.cast_sub, Int.cast_one, Int.cast_ofNat, Int.cast_pow] using
      Int.cast_dvd_cast (α := Quint) _ _ hh
  have he : direction ((b:Quint)^ferm) = 0 := by
    rw [← Int.cast_pow]
    generalize b^ferm = v
    ext i
    fin_cases i <;> simp [direction,-Int.cast_pow]
  rw [mul_pow,dir_mul _ _ hs (ferm_dvd V),he,zero_add]
  rfl

/-- Only the linear term contributes in a shift by a multiple of 23. -/
theorem taylor (a b : Quint) (m : ℕ) :
    (529:Quint) ∣ (a+23*b)^m - (a^m + 23*((m:Quint)*a^(m-1)*b)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => norm_num
    | succ m =>
      obtain ⟨t,ht⟩ := ih
      rw [Nat.succ_sub_one] at ht
      refine ⟨a^m*b^2*((m:Quint)+1) + t*(a+23*b), ?_⟩
      rw [pow_succ (a+23*b), sub_eq_iff_eq_add'.mp ht, Nat.succ_sub_one]
      push_cast
      ring

end Quint

namespace Quint

def projected (z w : Quint) (u : ℕ) :=
  let v := auxPow z
  direction (v*z) + (u:ZMod 23) • projection ((ferm:Quint)*v*w)

private theorem projected_eq (z w : Quint) (u : ℕ) :
    direction ((z + 23 * u * w)^ferm) = projected z w u := by
  rw [mul_assoc (23:Quint), direction_congr (taylor z ((u:Quint)*w) ferm),direction_add]
  have hv := auxPow_mod z
  have he := dvd_mul_of_dvd_left hv z
  rw [sub_mul, ← pow_succ, Nat.sub_add_cancel (by decide : 1 ≤ ferm)] at he
  rw [direction_congr he]
  unfold projected
  apply congrArg (fun x => direction (auxPow z * z) + x)
  have h : projection ((ferm:Quint)*auxPow z*((u:Quint)*w)) =
      (u:ZMod 23) • projection ((ferm:Quint)*auxPow z*w) := by
    rw [mul_left_comm, show (u:Quint) = ((u:ℤ):Quint) by norm_cast,
      projection_mul, Int.cast_natCast]
  rw [← h]
  apply projection_congr
  rw [← sub_mul, ← mul_sub]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
    (dvd_trans (by exact ⟨23,by norm_num⟩ : (23:Quint) ∣ 529) hv) _) _

private def check (t : Bool) (i : ℕ) :=
  (List.range 23).all (fun u =>
    !Nat.testBit (mask t) (index (projected (base t i) (tangent t i) u)))

set_option maxHeartbeats 1500000 in
private theorem checked (t : Bool) : (List.range 24).all (check t) = true := by
  cases t <;> decide +kernel

/-- None of the 23-adic directions occur in the image modulo 139. -/
theorem log23_mask (t : Bool) (R S : ℤ) (V : Quintˣ) (hv : (V : Quint) = Y t R S) :
    Nat.testBit (mask t) (index (log23 (Additive.ofMul V))) = false := by
  obtain ⟨b,i,u,hb,h⟩ := chart t R S (hv ▸ V.isUnit)
  rw [← hv] at h
  have he := h.trans (sub_dvd_pow_sub_pow _ _ ferm)
  rw [log23_scalar b hb V, direction_congr he, projected_eq]
  have ok := List.all_eq_true.mp (checked t) i.val (List.mem_range.mpr i.isLt)
  simpa using List.all_eq_true.mp ok u.val (List.mem_range.mpr u.isLt)

end Quint

namespace Quint

private theorem Y_no_unit (t : Bool) (R S : ℤ) (hv : IsUnit (Y t R S)) : False := by
  have ha := log139_mask t R S hv.unit hv.unit_spec
  have hb := log23_mask t R S hv.unit hv.unit_spec
  rw [unique_maps log139 log23 log139_U log23_U hv.unit] at ha
  exact Bool.false_ne_true (hb.symm.trans ha)

set_option maxHeartbeats 600000 in
/-- The linear form has the displayed quintic as a multiple. -/
theorem form6 (R S : ℤ) :
    4*R^5 + 80*R^4*S + 100*R^3*S^2 - 320*R^2*S^3 - 355*R*S^4 - 4*S^5 ≠ 1 := by
  let W : Quint := ⟨-10*R^4 - 208*R^3*S - 419*R^2*S^2 - 204*R*S^3 - 2*S^4,
    -4*R^4 - 66*R^3*S + 88*R^2*S^2 + 113*R*S^3 + S^4,
    -14*R^3*S - 188*R^2*S^2 - 189*R*S^3 - 2*S^4,
    2*R^4 + 32*R^3*S - 59*R^2*S^2 - 68*R*S^3 - S^4,
    -4*R^3*S - 90*R^2*S^2 - 86*R*S^3 - S^4⟩
  have h : Y false R S * W = ((4*R^5 + 80*R^4*S + 100*R^3*S^2 - 320*R^2*S^3 - 355*R*S^4 - 4*S^5 : ℤ) : Quint) := by
    apply ext <;> simp only [W,Y,Bool.false_eq_true,if_false,
      x_mul,a_mul,b_mul,c_mul,d_mul,x_intCast,a_intCast,b_intCast,c_intCast,d_intCast] <;> ring
  intro he
  rw [he,Int.cast_one] at h
  exact Y_no_unit false R S (isUnit_of_dvd_one ⟨W,h.symm⟩)

set_option maxHeartbeats 600000 in
/-- The linear form has the displayed quintic as a multiple. -/
theorem form9 (R S : ℤ) :
    20*R^5 + 165*R^4*S + 180*R^3*S^2 - 270*R^2*S^3 - 360*R*S^4 - 67*S^5 ≠ 1 := by
  let W : Quint := ⟨22*R^4 + 166*R^3*S + 82*R^2*S^2 - 410*R*S^3 - 276*S^4,
    17*R^4 + 139*R^3*S + 145*R^2*S^2 - 101*R*S^3 - 28*S^4,
    2*R^4 + 18*R^3*S + 52*R^2*S^2 + 14*R*S^3 - 58*S^4,
    -9*R^4 - 74*R^3*S - 80*R^2*S^2 + 46*R*S^3 + 9*S^4,
    -R^4 - 6*R^3*S + 3*R^2*S^2 + 4*R*S^3 - 26*S^4⟩
  have h : Y true R S * W = ((20*R^5 + 165*R^4*S + 180*R^3*S^2 - 270*R^2*S^3 - 360*R*S^4 - 67*S^5 : ℤ) : Quint) := by
    apply ext <;> simp only [W,Y,if_true,
      x_mul,a_mul,b_mul,c_mul,d_mul,x_intCast,a_intCast,b_intCast,c_intCast,d_intCast] <;> ring
  intro he
  rw [he,Int.cast_one] at h
  exact Y_no_unit true R S (isUnit_of_dvd_one ⟨W,h.symm⟩)

end Quint

open OMA.S_oeis_a075788

theorem OMA.solution : OMA.R_oeis_a075788_R1.H2 := by
  intro D hD x y p hp hp2 he
  have hd : LN.Listed (D:ℤ) := by
    simp only [zeroIndices, Finset.mem_insert, Finset.mem_singleton] at hD
    unfold LN.Listed
    exact_mod_cast hD
  exact LN.solve (x:ℤ) (y:ℤ) (D:ℤ) p hd (by positivity) hp hp2
    (by exact_mod_cast he) Quint.form6 Quint.form9
