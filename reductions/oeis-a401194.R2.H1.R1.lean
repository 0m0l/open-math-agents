import OMAReductions.R_oeis_a401194_R2
import Mathlib

/-!
# Norms and short lattice vectors for Heronian triangles

The tangent equations and short rectangles build on Felix Huber's OEIS A401193
and A401194, @KoaOkano's first reduction and @vick33's reduction R2.
The first three auxiliary lemmas below are adapted from R2.
See also @nijv's three families (note 536394), @NotAnonymous33's cofactor
observation (note 2486572)
and @gabrielmontufar's quadratic constructions in PR 201939.

The new step uses integral changes of a short norm vector, chosen by its
residue class and its direction. A finite list can work for every larger
prime q without putting an upper bound on q. This handles p = 13, 29, 37, 53,
61. Independently, two linear equations increase the ratio cutoff from
2 + √3 to 9 for equal residues and to 7 for different residues.
-/

namespace TangentCover

open OMA.S_oeis_a401194

private theorem short_vector {p U V : ℕ} (hp : p.Prime) (hu : 0 < U) (hv : 0 < V)
    (r : ZMod p) :
    ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧ (V:ℤ)*x^2 ≤ U*p ∧
      (U:ℤ)*y^2 ≤ V*p ∧ (x : ZMod p) = r*(y : ZMod p) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let B := Nat.sqrt (U*p/V)
  let D := Nat.sqrt (V*p/U)
  have hB : V*B^2 ≤ U*p := by
    have h := Nat.sqrt_le (U*p/V)
    apply le_trans (Nat.mul_le_mul_left V (show B^2 ≤ U*p/V by simpa [B,sq] using h))
    exact Nat.mul_div_le _ _
  have hD : U*D^2 ≤ V*p := by
    have h := Nat.sqrt_le (V*p/U)
    apply le_trans (Nat.mul_le_mul_left U (show D^2 ≤ V*p/U by simpa [D,sq] using h))
    exact Nat.mul_div_le _ _
  have hB' : U*p < V*(B+1)^2 := by
    rw [Nat.mul_comm V]
    apply (Nat.div_lt_iff_lt_mul hv).mp
    simpa [B,sq] using Nat.lt_succ_sqrt (U*p/V)
  have hD' : V*p < U*(D+1)^2 := by
    rw [Nat.mul_comm U]
    apply (Nat.div_lt_iff_lt_mul hu).mp
    simpa [D,sq] using Nat.lt_succ_sqrt (V*p/U)
  have hcard : p < (B+1)*(D+1) := by
    have hc := Nat.mul_lt_mul_of_lt_of_le hB' hD'.le (by positivity)
    by_contra! hn
    have hz := Nat.mul_le_mul_left (U*V) (Nat.pow_le_pow_left hn 2)
    nlinarith only [hc,hz]
  let F : (Fin (B+1) × Fin (D+1)) → ZMod p := fun w => w.1.val - r*w.2.val
  obtain ⟨u,v,huv,he⟩ := Fintype.exists_ne_map_eq_of_card_lt F (by simpa using hcard)
  let x : ℤ := (u.1.val : ℤ) - v.1.val
  let y : ℤ := (u.2.val : ℤ) - v.2.val
  have short (z : ℤ) (h1 : -(B:ℤ) ≤ z) (h2 : z ≤ (B:ℤ)) : z^2 ≤ (B:ℤ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (by linarith : 0 ≤ (B:ℤ)+z)]
  have short' (z : ℤ) (h1 : -(D:ℤ) ≤ z) (h2 : z ≤ (D:ℤ)) : z^2 ≤ (D:ℤ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (by linarith : 0 ≤ (D:ℤ)+z)]
  have hu1 := u.1.isLt
  have hv1 := v.1.isLt
  have hu2 := u.2.isLt
  have hv2 := v.2.isLt
  refine ⟨x,y,?_,?_,?_,?_⟩
  · by_contra! hh
    apply huv
    apply Prod.ext <;> apply Fin.ext <;> dsimp [x,y] at hh <;> omega
  · exact (mul_le_mul_of_nonneg_left (short x (by dsimp [x];omega) (by dsimp [x];omega))
      (Nat.cast_nonneg _)).trans (by exact_mod_cast hB)
  · exact (mul_le_mul_of_nonneg_left (short' y (by dsimp [y];omega) (by dsimp [y];omega))
      (Nat.cast_nonneg _)).trans (by exact_mod_cast hD)
  · dsimp [F] at he
    push_cast [x,y]
    linear_combination he

private theorem attained_unordered {n k m A : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hkn : k ≤ n) (hmn : m ≤ n) (h : n*k*m*(n+k+m) = A^2) : Attained n := by
  rcases le_total m k with hh | hh
  · exact ⟨k,m,A,hm,hh,hkn,h⟩
  · exact ⟨m,k,A,hk,hh,hmn,by convert h using 1; ring⟩

private theorem weighted_vector {p a U V : ℕ} (hp : p.Prime) (ha : 0 < a) (hap : a < p)
    (hu : 0 < U) (hv : 0 < V) (b : ℤ) (hs : IsSquare (-((a:ℤ)*b):ZMod p)) :
    ∃ x y t : ℤ, (x≠0 ∨ y≠0) ∧ (V:ℤ)*x^2≤U*p ∧ (U:ℤ)*y^2≤V*p ∧
      (a:ℤ)*x^2+b*y^2=p*t := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,hr⟩ := hs
  have haz : (a:ZMod p)≠0 := by
    intro hh
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp hh
    exact (not_le_of_gt hap) (Nat.le_of_dvd ha hd)
  obtain ⟨x,y,hne,hx,hy,he⟩ := short_vector (U:=U) (V:=V) hp hu hv (r/a)
  have hm : (((a:ℤ)*x^2+b*y^2:ℤ):ZMod p)=0 := by
    push_cast
    rw [he]
    field_simp [haz]
    push_cast at hr
    linear_combination -(y:ZMod p)^2*hr
  obtain ⟨t,ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hm
  exact ⟨x,y,t,hne,hx,hy,ht⟩

private theorem cannot_divide_square {q : ℕ} (hq : q.Prime) {x : ℤ}
    (hx : x^2 < (q:ℤ)^2) (hd : (q:ℤ) ∣ x^2) : x = 0 := by
  obtain ⟨k, rfl⟩ := (Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow hd
  by_contra hx0
  have hk : k^2 ≥ 1 := by
    have h : k ≠ 0 := right_ne_zero_of_mul hx0
    exact Int.add_one_le_of_lt (sq_pos_of_ne_zero h)
  rw [mul_pow] at hx
  exact (not_le_of_gt hx) (le_mul_of_one_le_right (sq_nonneg _) hk)

private theorem small_vector {q c : ℕ} (hq : q.Prime) (hc : 0 < c) (hsmall : c < q)
    {D : ℤ} (hD : ¬ (q:ℤ) ∣ D) (hs : IsSquare (-(D:ZMod q))) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x.Coprime y ∧
      (x:ℤ)^2 < (c:ℤ)*q ∧ (c:ℤ)*y^2 < q ∧ (q:ℤ) ∣ (x:ℤ)^2+D*y^2 := by
  obtain ⟨a,b,t,hne,ha,hb,he⟩ :=
    weighted_vector (a:=1) (U:=c) (V:=1) hq (by decide) hq.one_lt hc (by decide) D
      (by simpa using hs)
  norm_num at ha hb he
  have hqp : Prime (q:ℤ) := Nat.prime_iff_prime_int.mp hq
  have hq0 : 1 < (q:ℤ) := by exact_mod_cast hq.one_lt
  have hc0 : 1 ≤ (c:ℤ) := by omega
  have hclt : (c:ℤ) < q := by omega
  have ha2 : a^2 < (q:ℤ)^2 := by nlinarith
  have hb2 : b^2 < (q:ℤ)^2 := by nlinarith [sq_nonneg b]
  have han : a ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : 2≠0), zero_add] at he
    have hz' := cannot_divide_square hq hb2 ((hqp.dvd_or_dvd ⟨_,he⟩).resolve_left hD)
    exact hne.elim (fun h => h hz) (fun h => h hz')
  have hbn : b ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : 2≠0), mul_zero, add_zero] at he
    exact han (cannot_divide_square hq ha2 ⟨_,he⟩)
  have hal : a^2 < (c:ℤ)*q := ha.lt_of_ne fun h =>
    han (cannot_divide_square hq ha2 ⟨c, h.trans (mul_comm _ _)⟩)
  have hbl : (c:ℤ)*b^2 < q := hb.lt_of_ne fun h => by
    have hn : ¬(q:ℤ) ∣ c := by
      exact_mod_cast Nat.not_dvd_of_pos_of_lt hc hsmall
    exact hbn (cannot_divide_square hq hb2
      ((hqp.dvd_or_dvd (show (q:ℤ) ∣ (c:ℤ)*b^2 by rw [h])).resolve_left hn))
  let g := a.natAbs.gcd b.natAbs
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr han)
  let x := a.natAbs / g
  let y := b.natAbs / g
  have hx : g*x = a.natAbs := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hy : g*y = b.natAbs := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hg1 : (1:ℤ) ≤ (g:ℤ)^2 := by
    have h : (0:ℤ)<g := by omega
    nlinarith
  have hx2 : a^2 = (g:ℤ)^2*(x:ℤ)^2 := by
    rw [← mul_pow, ← Nat.cast_mul, hx, Int.natCast_natAbs, sq_abs]
  have hy2 : b^2 = (g:ℤ)^2*(y:ℤ)^2 := by
    rw [← mul_pow, ← Nat.cast_mul, hy, Int.natCast_natAbs, sq_abs]
  have hxp : 0 < x := Nat.pos_of_mul_pos_left (hx.symm ▸ Int.natAbs_pos.mpr han)
  have hyp : 0 < y := Nat.pos_of_mul_pos_left (hy.symm ▸ Int.natAbs_pos.mpr hbn)
  refine ⟨x,y,hxp,hyp,Nat.coprime_div_gcd_div_gcd hg,?_,?_,?_⟩
  · nlinarith [sq_nonneg (x:ℤ)]
  · have hy' : (y:ℤ)^2 ≤ b^2 := by nlinarith [sq_nonneg (y:ℤ)]
    nlinarith
  · have ng : ¬ (q:ℤ) ∣ (g:ℤ)^2 := by
      intro h
      exact han (cannot_divide_square hq ha2 (hx2.symm ▸ dvd_mul_of_dvd_left h _))
    apply Or.resolve_left _ ng
    apply hqp.dvd_or_dvd
    refine ⟨t,?_⟩
    rw [← he,hx2,hy2]
    ring

/-- Transfer a primitive representation to a root modulo its small cofactor. -/
private theorem short_residue {x y : ℕ} {D j q : ℤ} (hxy : x.Coprime y) (hj : j ≠ 0)
    (he : (x:ℤ)^2+D*y^2 = j*q) :
    ∃ w : ℤ, 0 ≤ w ∧ w < j.natAbs ∧ j ∣ w^2 + D ∧ j ∣ (x:ℤ)-w*y := by
  obtain ⟨u,v,huv⟩ := hxy.isCoprime
  let r : ℤ := v*x-u*D*y
  have hr : r^2 + D = j*(q*(v^2+u^2*D)) := by
    dsimp [r]
    linear_combination (v^2+u^2*D)*he - D*(u*x+v*y+1)*huv
  have he' : (x:ℤ) - r*y = j*(q*u) := by
    dsimp [r]
    linear_combination u*he - (x:ℤ)*huv
  refine ⟨r%j, Int.emod_nonneg _ hj, Int.emod_lt _ hj, ?_, ?_⟩
  · refine ⟨q*(v^2+u^2*D) - (r%j+r)*(r/j), ?_⟩
    linear_combination hr + (r%j+r)*(Int.emod_add_mul_ediv r j)
  · refine ⟨q*u + (r/j)*y, ?_⟩
    linear_combination he' - (y:ℤ)*(Int.emod_add_mul_ediv r j)

private theorem prime_avoids {q : ℕ} {a : ℤ} (ha : 0 < |a|) (h : |a| < q) :
    ¬ (q:ℤ) ∣ a := by
  intro hd
  have hh : q ∣ a.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
  rw [← Int.natCast_natAbs] at ha h
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hh

private theorem get_vector {p q c : ℕ} {B : ℤ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hb : 0 < |B|) (hbp : |B| < p)
    (hc : 0 < c) (hsmall : c < q) (hsize : (p:ℤ)*|B| ≤ (c:ℤ)^2)
    (hs : IsSquare (-(((p:ℤ)*B:ℤ) : ZMod q))) :
    ∃ x y j w : ℤ, 0 < x ∧ 0 < y ∧
      x^2 < (c:ℤ)*q ∧ p * |B| * y^2 < (c:ℤ)*q ∧
      x^2+p*B*y^2 = j*q ∧ j ≠ 0 ∧
      (if 0 < B then 0 < j ∧ j < 2*(c:ℤ) else -(c:ℤ) < j ∧ j < c) ∧
      0 ≤ w ∧ w < j.natAbs ∧ j ∣ w^2 + p*B ∧ j ∣ x-w*y := by
  have hqp : Prime (q:ℤ) := Nat.prime_iff_prime_int.mp hq
  have hpp : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : 0 < (p:ℤ) := by exact_mod_cast hp.pos
  have hq0 : 0 < (q:ℤ) := by omega
  have hc0 : 0 < (c:ℤ) := by omega
  have hD : ¬ (q:ℤ) ∣ (p:ℤ)*B := by
    intro h
    rcases hqp.dvd_or_dvd h with h | h
    · exact prime_avoids (q:=q) (a:=(p:ℤ)) (by rwa [abs_of_pos hp0]) (by rw [abs_of_pos hp0]; omega) h
    · exact prime_avoids (q:=q) hb (by omega) h
  obtain ⟨x,y,hx,hy,hxy,hX,hY,j,hj⟩ := small_vector hq hc hsmall hD hs
  rw [mul_comm (q:ℤ)] at hj
  have hn : j ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at hj
    have hpx : (p:ℤ) ∣ (x:ℤ)^2 := ⟨-B*y^2, by nlinarith⟩
    obtain ⟨z,hz'⟩ := hpp.dvd_of_dvd_pow hpx
    have he : B*y^2 = (p:ℤ)*(-z^2) := by
      apply mul_left_cancel₀ hp0.ne'
      rw [hz'] at hj
      linear_combination hj
    have hpy := hpp.dvd_of_dvd_pow ((hpp.dvd_or_dvd ⟨_,he⟩).resolve_left (prime_avoids hb hbp))
    obtain ⟨u,v,huv⟩ := hxy.isCoprime
    apply hpp.not_dvd_one
    rw [← huv]
    exact dvd_add (dvd_mul_of_dvd_right ⟨_,hz'⟩ _) (dvd_mul_of_dvd_right hpy _)
  have hy' : (p:ℤ) * |B| * y^2 < (c:ℤ)*q := by
    have h1 := mul_le_mul_of_nonneg_right hsize (sq_nonneg (y:ℤ))
    have h2 := mul_lt_mul_of_pos_left hY hc0
    nlinarith only [h1,h2]
  obtain ⟨w, hw⟩ := short_residue hxy hn hj
  refine ⟨x,y,j,w,by omega,by omega,hX,hy',hj,hn,?_,hw⟩
  split
  · next h =>
      rw [abs_of_pos h] at hy'
      constructor
      · exact pos_of_mul_pos_left (hj ▸ (by positivity : 0 < (x:ℤ)^2+p*B*y^2)) hq0.le
      · exact lt_of_mul_lt_mul_right (by nlinarith only [hj,hX,hy'] : j*(q:ℤ) < 2*(c:ℤ)*q) hq0.le
  · next h =>
      rw [abs_of_nonpos (not_lt.mp h)] at hy'
      constructor
      · apply lt_of_mul_lt_mul_right _ hq0.le
        nlinarith only [hj,hy',sq_nonneg (x:ℤ)]
      · apply lt_of_mul_lt_mul_right _ hq0.le
        have h' := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hp0.le (not_lt.mp h))
          (sq_nonneg (y:ℤ))
        linarith

private theorem of_area {n : ℕ} {k m A : ℤ} (hk : 0 < k) (hm : 0 < m)
    (hkn : k ≤ n) (hmn : m ≤ n) (he : (n:ℤ)*k*m*(n+k+m) = A^2) :
    Attained n := by
  lift k to ℕ using hk.le
  lift m to ℕ using hm.le
  apply attained_unordered (k:=k) (m:=m) (A:=A.natAbs) (by omega) (by omega)
    (by omega) (by omega)
  apply (Nat.cast_injective (R:=ℤ))
  push_cast
  rwa [sq_abs]

private theorem both_nonzero {q : ℕ} {D A Z W : ℤ} (hq : q.Prime)
    (hD : ¬ (q:ℤ) ∣ D) (hA : ¬ (q:ℤ) ∣ A)
    (he : Z^2+D*W^2=A*q) : Z ≠ 0 ∧ W ≠ 0 := by
  have hp := Nat.prime_iff_prime_int.mp hq
  have bad (hz : (q:ℤ) ∣ Z) (hw : (q:ℤ) ∣ W) : False := by
    obtain ⟨z,rfl⟩ := hz
    obtain ⟨w,rfl⟩ := hw
    apply hA
    refine ⟨z^2+D*w^2, ?_⟩
    apply mul_right_cancel₀ (show (q:ℤ) ≠ 0 by exact_mod_cast hq.ne_zero)
    linear_combination -he
  constructor
  · intro h
    rw [h,zero_pow (by decide : 2≠0),zero_add] at he
    exact bad (by simp [h]) (hp.dvd_of_dvd_pow
      ((hp.dvd_or_dvd ⟨A,he.trans (mul_comm _ _)⟩).resolve_left hD))
  · intro h
    rw [h,zero_pow (by decide : 2≠0),mul_zero,add_zero] at he
    exact bad (hp.dvd_of_dvd_pow ⟨A,he.trans (mul_comm _ _)⟩) (by simp [h])

/-- Package a relatively small multiplier of a binary norm as the two tangents.
The two signs permit the cofactor to occur in either a tangent or the semiperimeter. -/
theorem norm_tangents {p q : ℕ} {A B Z W H S d : ℤ} (hq : q.Prime)
    (hp : 0 < p) (hbig : 3*p < q)
    (hb : 0 < |B|) (hbp : |B| < p)
    (he : Z^2+p*B*W^2 = A*q)
    (hs : 0 < S) (hh : 0 < H)
    (hd : d = |B| * S^2 - if 0 < B then (p:ℤ) else -(p:ℤ))
    (h1 : 0 < d) (h2 : d < 2*(p:ℤ)) (ht : |A| * H = d*p * |B|)
    (hlo : (if 0 < B then d - p else 0)*q ≤ H*W^2)
    (hhi : H*W^2 ≤ ((p:ℤ) + if A < 0 then d else 0)*q) :
    Attained (p*q) := by
  have hqp : Prime (q:ℤ) := Nat.prime_iff_prime_int.mp hq
  have hp0 : 0 < (p:ℤ) := by omega
  have hq0 : 0 < (q:ℤ) := by omega
  have np := prime_avoids (q:=q) (a:=(p:ℤ)) (by simp [hp]) (by simp; omega)
  have nb := prime_avoids (q:=q) hb (by omega)
  have nd := prime_avoids (q:=q) (a:=d) (by rw [abs_of_pos h1];omega) (by rw [abs_of_pos h1];omega)
  have nn : ¬ (q:ℤ) ∣ (p:ℤ)*B := by
    intro h
    exact nb ((hqp.dvd_or_dvd h).resolve_left np)
  have na : ¬ (q:ℤ) ∣ A := by
    intro h
    have hv : (q:ℤ) ∣ |A| * H := dvd_mul_of_dvd_left (by rcases le_total 0 A with ha|ha <;> simp [abs_of_nonneg, ha, abs_of_nonpos, h]) _
    rw [ht, mul_assoc] at hv
    have hz := (hqp.dvd_or_dvd hv).resolve_left nd
    have nn' := (hqp.dvd_or_dvd hz).resolve_left np
    rcases le_total 0 B with hb'|hb'
    · rw [abs_of_nonneg hb'] at nn'; exact nb nn'
    · rw [abs_of_nonpos hb', dvd_neg] at nn'; exact nb nn'
  obtain ⟨hz,hw⟩ := both_nonzero hq nn na he
  let m := H * W^2
  have hm : 0 < m := mul_pos hh (sq_pos_of_ne_zero hw)
  let a := |B| * S^2
  have ha : 0 < a := mul_pos hb (sq_pos_of_ne_zero hs.ne')
  have hot (k : ℤ) (hk : H*Z^2 = (p:ℤ) * |B| * k) :
      0 < k ∧ (p:ℤ)*a*m*k = (S*H*Z*W)^2 := by
    constructor
    · exact pos_of_mul_pos_right (hk ▸ mul_pos hh (sq_pos_of_ne_zero hz)) (by positivity)
    · dsimp [a,m]
      linear_combination - S^2*H*W^2*hk
  by_cases hB : 0 < B
  · have hA : 0 < A := pos_of_mul_pos_left (he ▸ (by positivity : 0 < Z^2+p*B*W^2)) hq0.le
    rw [abs_of_pos hA] at ht
    rw [if_pos hB] at hlo hd
    rw [if_neg hA.not_gt,add_zero] at hhi
    let k := d*q-m
    have hk : H*Z^2 = (p:ℤ) * |B| * k := by
      dsimp [k,m]
      rw [abs_of_pos hB] at ht ⊢
      linear_combination H*he + (q:ℤ)*ht
    obtain ⟨hk0,hk2⟩ := hot k hk
    have hk' : k ≤ ((p*q:ℕ):ℤ) := by
      dsimp [k,m]
      linarith
    refine of_area (A:=q*(S*H*Z*W)) hk0 hm hk' (by push_cast;exact hhi) ?_
    have hsum : (p:ℤ)*q+k+m = a*q := by
      change d = a - p at hd
      dsimp [k]
      linear_combination (q:ℤ)*hd
    rw [Nat.cast_mul,hsum]
    linear_combination (q:ℤ)^2*hk2
  · have hB' : B < 0 := by
      rcases lt_or_eq_of_le (not_lt.mp hB) with h|h
      · exact h
      · simp [h] at hb
    rw [if_neg hB,sub_neg_eq_add] at hd
    change d = a + p at hd
    have han : a*q ≤ ((p*q:ℕ):ℤ) := by
      push_cast
      exact mul_le_mul_of_nonneg_right (by omega) hq0.le
    by_cases hA : A < 0
    · rw [if_pos hA] at hhi
      rw [abs_of_neg hA] at ht
      let k := m-d*q
      have hk : H*Z^2 = (p:ℤ) * |B| * k := by
        dsimp [k,m]
        rw [abs_of_neg hB'] at ht ⊢
        linear_combination H*he - (q:ℤ)*ht
      obtain ⟨hk0,hk2⟩ := hot k hk
      have hk' : k ≤ ((p*q:ℕ):ℤ) := by
        dsimp [k,m]
        linarith
      refine of_area (A:=q*(S*H*Z*W)) (mul_pos ha hq0) hk0 han hk' ?_
      have hsum : (p:ℤ)*q+a*q+k=m := by
        dsimp [k]
        linear_combination -(q:ℤ)*hd
      rw [Nat.cast_mul,hsum]
      linear_combination (q:ℤ)^2*hk2
    · rw [if_neg hA,add_zero] at hhi
      rw [abs_of_nonneg (not_lt.mp hA)] at ht
      let k := m+d*q
      have hk : H*Z^2 = (p:ℤ) * |B| * k := by
        dsimp [k,m]
        rw [abs_of_neg hB'] at ht ⊢
        linear_combination H*he + (q:ℤ)*ht
      obtain ⟨_,hk2⟩ := hot k hk
      refine of_area (A:=q*(S*H*Z*W)) (mul_pos ha hq0) hm han (by push_cast;exact hhi) ?_
      have hsum : (p:ℤ)*q+a*q+m=k := by
        dsimp [k]
        linear_combination -(q:ℤ)*hd
      rw [Nat.cast_mul,hsum]
      linear_combination (q:ℤ)^2*hk2

/-- Rotate a primitive short vector to another integral norm at a chosen cofactor. -/
private theorem rotate {D j w x y q A u v : ℤ} (hj : j ≠ 0)
    (hjw : j ∣ w^2 + D) (hw : j ∣ x-w*y) (hn : x^2+D*y^2=j*q)
    (huv : j ∣ u+v*w) (ha : u^2 + D*v^2 = A*j) :
    ∃ Z W : ℤ, Z^2+D*W^2 = A*q ∧ j*W = v*x+u*y := by
  obtain ⟨b,hb⟩ := hw
  obtain ⟨c,hc⟩ := huv
  obtain ⟨r,hr⟩ := hjw
  let W := v*b+c*y
  let Z := u*b+(c*w-v*r)*y
  have hw' : j*W = v*x+u*y := by
    dsimp [W]
    linear_combination -v*hb - y*hc
  have hz' : j*Z = u*x-D*v*y := by
    dsimp [Z]
    linear_combination -u*hb - w*y*hc + v*y*hr
  refine ⟨Z,W,?_,hw'⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hj)
  rw [mul_add, ← mul_pow, hz', show j^2*(D*W^2) = D*(j*W)^2 by ring,hw']
  linear_combination (x^2+D*y^2)*ha + A*j*hn

private theorem turn_to_triangle {p q : ℕ} {B j w x y u v s h a : ℤ}
    (hq : q.Prime) (hp : 0 < p) (hbig : 3*p < q)
    (hb : 0 < |B|) (hbp : |B| < p)
    (hj : j ≠ 0) (hjw : j ∣ w^2 + p*B) (hw : j ∣ x-w*y)
    (hn : x^2+p*B*y^2=j*q)
    (hc :
      let d := |B| * s^2 - if 0 < B then (p:ℤ) else -(p:ℤ)
      0 < s ∧ 0 < h ∧ 0 < d ∧ d < 2*(p:ℤ) ∧ |a| * h = d*p * |B| ∧
      j ∣ u+v*w ∧ u^2 + p*B*v^2 = a*j ∧
      (if 0 < B then d - p else 0)*j*(x^2+p*B*y^2) ≤ h*(v*x+u*y)^2 ∧
      h*(v*x+u*y)^2 ≤ ((p:ℤ) + if a < 0 then d else 0)*j*(x^2+p*B*y^2)) :
    Attained (p*q) := by
  dsimp only at hc
  obtain ⟨hs,hh,h1,h2,ht,hv,ha,hl,hr⟩ := hc
  obtain ⟨Z,W,he,hw'⟩ := rotate hj hjw hw hn hv ha
  rw [hn,← hw',mul_pow] at hl hr
  refine norm_tangents hq hp hbig hb hbp he hs hh rfl h1 h2 ht ?_ ?_
  · apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero hj)
    linear_combination hl
  · apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero hj)
    linear_combination hr

/-- A homogeneous quadratic is nonnegative inside a sector if its two endpoint
values and the mixed value are nonnegative. Determinants avoid division. -/
private theorem sector {x y α β γ δ D F G u v : ℤ}
    (ho : 0 < α*δ-β*γ) (hl : 0 ≤ α*y-β*x) (hr : 0 ≤ δ*x-γ*y)
    (ht :
      let f := fun (i k r l : ℤ) =>
        F*(i*r+D*k*l) + G*(v*i+u*k)*(v*r+u*l)
      0 ≤ f α β α β ∧ 0 ≤ f α β γ δ ∧ 0 ≤ f γ δ γ δ) :
    0 ≤ F*(x^2+D*y^2) + G*(v*x+u*y)^2 := by
  let f := fun (i k r l : ℤ) =>
    F*(i*r+D*k*l) + G*(v*i+u*k)*(v*r+u*l)
  let a := δ*x-γ*y
  let b := α*y-β*x
  let r := α*δ-β*γ
  have hx : r*x = a*α + b*γ := by dsimp [r,a,b]; ring
  have hy : r*y = a*β + b*δ := by dsimp [r,a,b]; ring
  have he : r^2 * (F*(x^2+D*y^2) + G*(v*x+u*y)^2) =
      a^2*f α β α β + 2*a*b*f α β γ δ + b^2*f γ δ γ δ := by
    calc
      _ = f (r*x) (r*y) (r*x) (r*y) := by dsimp [f]; ring
      _ = _ := by rw [hx,hy]; dsimp [f]; ring
  obtain ⟨hl',hm',hr'⟩ := ht
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos (show 0 < r from ho))
  rw [he]
  exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) hl')
    (mul_nonneg (mul_nonneg (mul_nonneg (by decide) hr) hl) hm')) (mul_nonneg (sq_nonneg _) hr')

private theorem wedge {p q c : ℕ} {B x y j w α β γ δ s h u v a : ℤ}
    (hq : q.Prime) (hp : 0 < p) (hbig : 3*p < q)
    (hb : 0 < |B|) (hbp : |B| < p)
    (hx : x^2 < (c:ℤ)*q) (hy : p * |B| * y^2 < (c:ℤ)*q)
    (hj : j ≠ 0) (hjw : j ∣ w^2 + p*B) (hw : j ∣ x-w*y)
    (hn : x^2+p*B*y^2=j*q)
    (hl : 0 ≤ α*y-β*x) (hr : 0 ≤ δ*x-γ*y)
    (ht :
      let D := (p:ℤ)*B
      let d := |B| * s^2 - if 0 < B then (p:ℤ) else -(p:ℤ)
      let ok := fun (F G u v : ℤ) =>
        let f := fun (i k r l : ℤ) =>
          F*(i*r+D*k*l) + G*(v*i+u*k)*(v*r+u*l)
        0 ≤ f α β α β ∧ 0 ≤ f α β γ δ ∧ 0 ≤ f γ δ γ δ
      0 < α*δ-β*γ ∧
        if s = -1 then ok (-(c:ℤ)*j) (j^2) 0 1
        else if s = -2 then ok (-(c:ℤ)*j) (j^2*p * |B|) 1 0
        else
          0 < s ∧ 0 < h ∧ 0 < d ∧ d < 2*(p:ℤ) ∧ |a| * h = d*p * |B| ∧
          j ∣ u+v*w ∧ u^2 + D*v^2 = a*j ∧
          (0 < B → p < d → ok (-(d-p)*j) h u v) ∧
          ok (((p:ℤ) + if a < 0 then d else 0)*j) (-h) u v) :
    Attained (p*q) := by
  dsimp only at ht
  obtain ⟨ho,ht⟩ := ht
  split at ht
  · have hh := sector (D:=(p:ℤ)*B) (F:=-(c:ℤ)*j) (G:=j^2) (u:=0) (v:=1) ho hl hr ht
    rw [hn] at hh
    have hh' := mul_lt_mul_of_pos_left hx (sq_pos_of_ne_zero hj)
    exfalso
    nlinarith only [hh,hh']
  split at ht
  · have hh := sector (D:=(p:ℤ)*B) (F:=-(c:ℤ)*j) (G:=j^2*p * |B|) (u:=1) (v:=0) ho hl hr ht
    rw [hn] at hh
    have hh' := mul_lt_mul_of_pos_left hy (sq_pos_of_ne_zero hj)
    exfalso
    nlinarith only [hh,hh']
  obtain ⟨hs,hh,h1,h2,ha,hv,ha',l,r⟩ := ht
  let d := |B| * s^2 - if 0 < B then (p:ℤ) else -(p:ℤ)
  refine turn_to_triangle (s:=s) (a:=a) (u:=u) (v:=v) (h:=h) hq hp hbig hb hbp hj hjw hw hn
    ⟨hs,hh,h1,h2,ha,hv,ha',?_,?_⟩
  · by_cases hlt : 0 < B ∧ p < d
    · have hlow := sector (D:=p*B) (F:=-(d-p)*j) (G:=h) (u:=u) (v:=v) ho hl hr (l hlt.1 hlt.2)
      change (if 0 < B then d - p else 0)*j*(x^2+p*B*y^2) ≤ _
      rw [if_pos hlt.1]
      linear_combination hlow
    · have hsg : (if 0 < B then d - p else 0) ≤ 0 := by split <;> omega
      rw [hn,mul_assoc,← mul_assoc j j,←sq]
      exact le_trans (mul_nonpos_of_nonpos_of_nonneg hsg (by positivity)) (by positivity)
  · have hupp := sector (D:=p*B) (F:=((p:ℤ) + if a < 0 then d else 0)*j)
      (G:=-h) (u:=u) (v:=v) ho hl hr r
    linear_combination hupp

private theorem cross {A : Type} (f : A → ℤ) (L : List A) (z : A)
    (hi : 0 < f z) (ht : f (L.getLastD z) ≤ 0) :
    ∃ r ∈ (z::L).zip L, 0 ≤ f r.1 ∧ f r.2 ≤ 0 := by
  induction L generalizing z with
  | nil =>
    simp only [List.getLastD] at ht
    omega
  | cons a L ih =>
    rw [List.zip_cons_cons]
    by_cases h : 0 < f a
    · have hlast : f (L.getLastD a) ≤ 0 := by
        cases L <;> simpa [List.getLastD] using ht
      obtain ⟨r, hr, hl, hh⟩ := ih a h hlast
      exact ⟨r,List.mem_cons_of_mem _ hr,hl,hh⟩
    · exact ⟨(z,a),List.mem_cons_self,hi.le,le_of_not_gt h⟩

private theorem page {A : Type} {p c : ℕ} {B j w : ℤ}
    (hj : j ≠ 0)
    (hrange : if 0 < B then 0 < j ∧ j < 2*(c:ℤ) else -(c:ℤ)<j ∧ j<c)
    (hw0 : 0 ≤ w) (hw1 : w < j.natAbs) (hjw : j ∣ w^2 + p*B)
    (check : ℤ → ℤ → A → Bool) (book : List (ℤ × ℤ × A))
    (ok : (List.range (3*c)).all (fun i =>
      let k := (i:ℤ)-c
      !decide (k ≠ 0 ∧ if 0 < B then 0 < k ∧ k < 2*(c:ℤ) else -(c:ℤ)<k ∧ k<c) ||
      (List.range k.natAbs).all (fun r =>
        !decide (k ∣ (r:ℤ)^2 + p*B) ||
        book.any fun e => e.1 == k && e.2.1 == (r:ℤ) && check k r e.2.2)) = true) :
    ∃ a : A, check j w a = true := by
  let i := (j + c).toNat
  have hi : i < 3*c ∧ (i:ℤ)-c=j := by
    dsimp [i]
    split at hrange <;> omega
  have h := List.all_eq_true.mp ok i (List.mem_range.mpr hi.1)
  dsimp only at h
  rw [hi.2, Bool.or_eq_true] at h
  rcases h with h | h
  · simp [hj,hrange] at h
  have hw' : w.toNat < j.natAbs := by omega
  have h' := List.all_eq_true.mp h w.toNat (List.mem_range.mpr hw')
  rw [Int.toNat_of_nonneg hw0, Bool.or_eq_true] at h'
  rcases h' with h' | h'
  · simp [hjw] at h'
  obtain ⟨e,_,h⟩ := List.any_eq_true.mp h'
  exact ⟨e.2.2, (Bool.and_eq_true _ _ |>.mp h).2⟩

set_option maxHeartbeats 1600000 in
/-- Each page (j,w,L) has a list of records (γ,δ,s,h,u,v,a). Consecutive rays
starting at (1,0) and ending at (0,1) delimit sectors. Values s = -1 or -2
certify that one rectangle bound rules out this sector. Otherwise u,v rotate
the short vector to a norm a*q and h multiplies the squared second coordinate
to give a tangent or the semiperimeter. The proof checks every page needed by
get_vector, and the final applications use kernel reduction on closed data. -/
private theorem verify {p q c : ℕ} {B : ℤ}
    (hp : p.Prime) (hq : q.Prime) (hbig : 3*p < q)
    (hb : 0 < |B|) (hbp : |B| < p)
    (hc : 0 < c) (hcp : c ≤ p) (hsize : (p:ℤ)*|B| ≤ (c:ℤ)^2)
    (hs : IsSquare (-(((p:ℤ)*B:ℤ) : ZMod q)))
    (book : List (ℤ × ℤ × List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ)))
    (ok :
      let check := fun (j w : ℤ) (L : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ)) =>
        let z : (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) := (1,0,0,0,0,0,0)
        ((L.getLastD z).1 == 0 && (L.getLastD z).2.1 == 1) &&
          ((z::L).zip L).all (fun r =>
            let α := r.1.1
            let β := r.1.2.1
            let γ := r.2.1
            let δ := r.2.2.1
            let s := r.2.2.2.1
            let h := r.2.2.2.2.1
            let u := r.2.2.2.2.2.1
            let v := r.2.2.2.2.2.2.1
            let a := r.2.2.2.2.2.2.2
            decide (
              let D := (p:ℤ)*B
              let d := |B| * s^2 - if 0 < B then (p:ℤ) else -(p:ℤ)
              let ok := fun (F G u v : ℤ) =>
                let f := fun (i k r l : ℤ) =>
                  F*(i*r+D*k*l) + G*(v*i+u*k)*(v*r+u*l)
                0 ≤ f α β α β ∧ 0 ≤ f α β γ δ ∧ 0 ≤ f γ δ γ δ
              0 < α*δ-β*γ ∧
                if s = -1 then ok (-(c:ℤ)*j) (j^2) 0 1
                else if s = -2 then ok (-(c:ℤ)*j) (j^2*p * |B|) 1 0
                else
                  0 < s ∧ 0 < h ∧ 0 < d ∧ d < 2*(p:ℤ) ∧ |a| * h = d*p * |B| ∧
                  j ∣ u+v*w ∧ u^2 + D*v^2 = a*j ∧
                  (0 < B → p < d → ok (-(d-p)*j) h u v) ∧
                  ok (((p:ℤ) + if a < 0 then d else 0)*j) (-h) u v))
      (List.range (3*c)).all (fun i =>
        let k := (i:ℤ)-c
        !decide (k ≠ 0 ∧ if 0 < B then 0 < k ∧ k < 2*(c:ℤ) else -(c:ℤ)<k ∧ k<c) ||
        (List.range k.natAbs).all (fun r =>
          !decide (k ∣ (r:ℤ)^2 + p*B) ||
          book.any fun e => e.1 == k && e.2.1 == (r:ℤ) && check k r e.2.2)) = true) :
    Attained (p*q) := by
  obtain ⟨x,y,j,w,hx,hy,hX,hY,hn,hj,hrange,hw0,hw1,hjw,hw⟩ :=
    get_vector hp hq (by omega) hb hbp hc (by omega) hsize hs
  extract_lets at ok
  rename_i check
  obtain ⟨L,hL⟩ := page hj hrange hw0 hw1 hjw check book ok
  let z : (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) := (1,0,0,0,0,0,0)
  let f := fun t : (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) => t.1*y-t.2.1*x
  have ha := Bool.and_eq_true _ _ |>.mp hL
  have hb' := Bool.and_eq_true _ _ |>.mp ha.1
  have h0 : (L.getLastD z).1 = 0 := beq_iff_eq.mp hb'.1
  have h1 : (L.getLastD z).2.1 = 1 := beq_iff_eq.mp hb'.2
  obtain ⟨r,hr,l,t⟩ := cross f L z (by simpa [f,z] using hy) (by
    dsimp only [f]
    rw [h0,h1]
    omega)
  have ho := of_decide_eq_true (List.all_eq_true.mp ha.2 r hr)
  exact wedge (γ:=r.2.1) (δ:=r.2.2.1) hq hp.pos hbig hb hbp hX hY hj hjw hw hn l
    (by dsimp only [f] at t; omega) ho

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem table13_pos1 {q : ℕ} (hq : q.Prime)
    (hb : 3*13 < q) (hs : IsSquare (-(((13:ℤ)*(1):ℤ) : ZMod q))) : Attained (13*q) := by
  exact verify (B:=1) (c:=4) (by decide) hq hb (by decide) (by decide)
    (by decide) (by decide) (by decide) hs [
    (1,0, [(0,1,4,39,1,0,1)]),
    (2,1, [(0,1,5,78,2,0,2)]),
    (7,1, [(6116,6663,5,6,13,1,26),(0,1,-2,0,0,0,0)]),
    (7,6, [(8356,2007,-1,0,0,0,0),(0,1,5,6,-13,1,26)])] (by decide +kernel)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem table13_neg2 {q : ℕ} (hq : q.Prime)
    (hb : 3*13 < q) (hs : IsSquare (-(((13:ℤ)*(-2):ℤ) : ZMod q))) : Attained (13*q) := by
  exact verify (B:=-2) (c:=6) (by decide) hq hb (by decide) (by decide)
    (by decide) (by decide) (by decide) hs [
    (-5,1, [(54,23,-2,0,0,0,0),(0,1,1,78,5,0,-5)]),
    (-5,4, [(54,23,-2,0,0,0,0),(0,1,1,78,5,0,-5)]),
    (-2,0, [(14,3,-1,0,0,0,0),(18,13,1,3,-26,4,-130),(0,1,1,195,2,0,-2)]),
    (-1,0, [(14,3,-2,0,0,0,0),(18,13,1,6,-13,2,-65),(0,1,1,390,1,0,-1)]),
    (1,0, [(54,7,1,390,1,0,1),(90,17,1,6,-13,3,-65),(0,1,-1,0,0,0,0)]),
    (2,0, [(54,7,1,195,2,0,2),(90,17,1,3,-26,6,-130),(0,1,-1,0,0,0,0)]),
    (5,1, [(34,5,1,78,-1,1,-5),(0,1,-1,0,0,0,0)]),
    (5,4, [(54,7,1,78,5,0,5),(0,1,-1,0,0,0,0)])] (by decide +kernel)

/-- Two weights whose product is -2 times a square suffice in both residue classes.
The character argument generalizes the one for p = 5 in R2. -/
private theorem two_tables {p q : ℕ} (hq : q.Prime) (hq8 : q%8 = 5 ∨ q%8 = 7)
    {A B r : ℤ} (he : A*B = -2*r^2)
    (ha : IsSquare (-(((p:ℤ)*A:ℤ) : ZMod q)) → Attained (p*q))
    (hb : IsSquare (-(((p:ℤ)*B:ℤ) : ZMod q)) → Attained (p*q)) : Attained (p*q) := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hn : ¬IsSquare ((-2:ℤ) : ZMod q) := by
    push_cast
    rw [ZMod.exists_sq_eq_neg_two_iff (by omega : q ≠ 2)]
    omega
  by_contra ht
  have h1 : ¬IsSquare ((-((p:ℤ)*A):ℤ) : ZMod q) := fun h => ht (ha (by simpa using h))
  have h2 : ¬IsSquare ((-((p:ℤ)*B):ℤ) : ZMod q) := fun h => ht (hb (by simpa using h))
  have hh : (-((p:ℤ)*A))*(-((p:ℤ)*B)) = -2*(((p:ℤ)*r)*((p:ℤ)*r)) := by
    linear_combination (p:ℤ)^2 * he
  have hh' := congrArg (legendreSym q) hh
  rw [legendreSym.mul,legendreSym.mul,legendreSym.mul,
    (legendreSym.eq_neg_one_iff q).mpr h1, (legendreSym.eq_neg_one_iff q).mpr h2,
    (legendreSym.eq_neg_one_iff q).mpr hn] at hh'
  nlinarith only [hh',sq_nonneg (legendreSym q ((p:ℤ)*r))]

/-- A second construction, independent of the short vector. Solve two linear
equations in the unknowns e and t. The two other tangents are b²et and htQ.
Swapping P and Q produces different intervals of allowed ratios. -/
theorem linear_pair {P Q : ℕ} {a b h ℓ t e : ℤ}
    (hQ : 0 < (Q:ℤ)) (ht : 0 < t) (he : 0 < e) (hb : 0 < b) (hh : 0 < h)
    (hl : b^2 * e + h * Q = ℓ * P) (hr : h * (Q + ℓ * t) = a^2 * e)
    (hm : h*t ≤ P) (hk : t*(b^2*e) ≤ (P:ℤ)*Q) : Attained (P*Q) := by
  refine of_area (k:=t*(b^2*e)) (m:=h*t*Q) (A:=b*a*t*e*P*Q)
    (by positivity) (by positivity) (by push_cast; exact hk)
    (by push_cast; exact mul_le_mul_of_nonneg_right hm hQ.le) ?_
  have hsum : (P:ℤ)*Q + t*(b^2*e) + h*t*Q = (P:ℤ)*(Q+ℓ*t) := by
    linear_combination t*hl
  rw [Nat.cast_mul,hsum]
  linear_combination b^2 * e * t^2 * (P:ℤ)^2 * (Q:ℤ)^2 * hr

private theorem product_bound {x y P Q a b : ℤ}
    (ha : 0 < a) (_hb : 0 < b) (hy : 0 ≤ y) (hp : 0 ≤ P)
    (hx : a*x ≤ b*P) (hh : b*y ≤ a*Q) :
    x*y ≤ P*Q := by
  have hh' := mul_le_mul_of_nonneg_right hx hy
  have h1 := mul_le_mul_of_nonneg_left hh hp
  apply le_of_mul_le_mul_left _ ha
  linarith only [hh',h1]

/-- Near ratios for both exceptional prime classes. The same residue class mod 4
also permits the longer interval up to nine. -/
theorem medium {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp8 : p%8=5 ∨ p%8=7) (hq8 : q%8=5 ∨ q%8=7)
    (hbig : 3*p < q) (hsmall : q ≤ 7*p ∨ p%4 = q%4 ∧ q ≤ 9*p) :
    Attained (p*q) := by
  have hn : ∀ a : ℕ, q ≠ a*p := by
    intro a he
    have hd : p ∣ q := he ▸ dvd_mul_left p a
    rcases (Nat.dvd_prime hq).mp hd with hh|hh <;> have := hp.two_le <;> omega
  by_cases h4 : q < 4*p
  · let t := (4*(p:ℤ)-1*q) / 1
    let e := (5*(p:ℤ)-1*q) / 1
    have ht : 0 < t := by omega
    have he : 0 < e := by omega
    refine linear_pair (a:=2) (b:=1) (h:=1) (ℓ:=5) (by omega) ht he
      (by decide) (by decide) (by norm_num; omega) (by norm_num; omega) (by omega) ?_
    exact product_bound (a:=1) (b:=1) (by decide) (by decide) (by positivity)
      (by omega) (by omega) (by norm_num; omega)
  have h4' := hn 4
  by_cases h45 : 2*q < 9*p
  · let t := (9*(p:ℤ)-2*q) / 1
    let e := (5*(p:ℤ)-1*q) / 1
    have ht : 0 < t := by omega
    have he : 0 < e := by omega
    refine linear_pair (a:=3) (b:=1) (h:=1) (ℓ:=5) (by omega) ht he
      (by decide) (by decide) (by norm_num; omega) (by norm_num; omega) (by omega) ?_
    exact product_bound (a:=1) (b:=1) (by decide) (by decide) (by positivity)
      (by omega) (by omega) (by norm_num; omega)
  have h5' := hn 5
  by_cases hmod : p%4 = q%4
  · by_cases h5 : q < 5*p
    · let t := (5*(p:ℤ)-1*q) / 4
      let e := (29*(p:ℤ)-5*q) / 4
      have ht : 0 < t := by omega
      have he : 0 < e := by omega
      refine linear_pair (a:=5) (b:=2) (h:=5) (ℓ:=29) (by omega) ht he
        (by decide) (by decide) (by norm_num; omega) (by norm_num; omega) (by omega) ?_
      exact product_bound (a:=5) (b:=1) (by decide) (by decide) (by positivity)
        (by omega) (by omega) (by norm_num; omega)
    let t := (1*(q:ℤ)-5*p) / 4
    let e := (1*(q:ℤ)-1*p) / 4
    have ht : 0 < t := by omega
    have he : 0 < e := by omega
    rw [Nat.mul_comm]
    refine linear_pair (a:=1) (b:=2) (h:=1) (ℓ:=1) (by omega) ht he
      (by decide) (by decide) (by norm_num; omega) (by norm_num; omega) (by omega) ?_
    rw [Int.mul_comm (q:ℤ)]
    exact product_bound (a:=1) (b:=1) (by decide) (by decide) (by positivity)
      (by omega) (by omega) (by norm_num; omega)
  by_cases h65 : 2*q ≤ 13*p
  · let t := (3*(q:ℤ)-13*p) / 4
    let e := (1*(q:ℤ)-3*p) / 4
    have ht : 0 < t := by omega
    have he : 0 < e := by omega
    rw [Nat.mul_comm]
    refine linear_pair (a:=3) (b:=2) (h:=3) (ℓ:=1) (by omega) ht he
      (by decide) (by decide) (by norm_num; omega) (by norm_num; omega) (by omega) ?_
    rw [Int.mul_comm (q:ℤ)]
    exact product_bound (a:=3) (b:=5) (by decide) (by decide) (by positivity)
      (by omega) (by omega) (by norm_num; omega)
  have h7' := hn 7
  let t := (7*(p:ℤ)-1*q) / 4
  let e := (53*(p:ℤ)-7*q) / 4
  have ht : 0 < t := by omega
  have he : 0 < e := by omega
  refine linear_pair (a:=7) (b:=2) (h:=7) (ℓ:=53) (by omega) ht he
    (by decide) (by decide) (by norm_num; omega) (by norm_num; omega) (by omega) ?_
  exact product_bound (a:=7) (b:=1) (by decide) (by decide) (by positivity)
    (by omega) (by omega) (by norm_num; omega)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem table29_pos6 {q : ℕ} (hq : q.Prime)
    (hb : 3*29 < q) (hs : IsSquare (-(((29:ℤ)*(6):ℤ) : ZMod q))) : Attained (29*q) := by
  exact verify (B:=6) (c:=14) (by decide) hq hb (by decide) (by decide)
    (by decide) (by decide) (by decide) hs [
    (1,0, [(0,1,3,4350,1,0,1)]),
    (2,0, [(0,1,3,2175,2,0,2)]),
    (3,0, [(0,1,3,1450,3,0,3)]),
    (5,1, [(0,1,3,870,5,0,5)]),
    (5,4, [(0,1,3,870,5,0,5)]),
    (6,0, [(0,1,3,725,6,0,6)]),
    (7,1, [(14,15,3,1,174,1,4350),(0,1,3,30,-29,1,145)]),
    (7,6, [(238,47,3,30,29,1,145),(0,1,3,1,-174,1,4350)]),
    (10,4, [(0,1,3,435,10,0,10)]),
    (10,6, [(0,1,3,435,10,0,10)]),
    (14,6, [(238,47,3,15,58,2,290),(0,1,3,2,-174,1,2175)]),
    (14,8, [(14,15,3,2,174,1,2175),(0,1,3,290,6,1,15)]),
    (15,6, [(0,1,3,290,15,0,15)]),
    (15,9, [(0,1,3,290,15,0,15)]),
    (17,8, [(266,45,3,87,26,1,50),(0,1,-2,0,0,0,0)]),
    (17,9, [(22,3,3,15,58,3,290),(0,1,3,87,-26,1,50)]),
    (19,4, [(182,51,3,10,87,2,435),(0,1,-2,0,0,0,0)]),
    (19,15, [(378,37,3,58,27,2,75),(0,1,3,435,4,1,10)]),
    (21,6, [(238,47,3,10,87,3,435),(0,1,-2,0,0,0,0)]),
    (21,15, [(14,15,3,3,174,1,1450),(0,1,-2,0,0,0,0)]),
    (25,1, [(0,1,3,174,25,0,25)]),
    (25,24, [(0,1,3,174,25,0,25)])] (by decide +kernel)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem table29_neg3 {q : ℕ} (hq : q.Prime)
    (hb : 3*29 < q) (hs : IsSquare (-(((29:ℤ)*(-3):ℤ) : ZMod q))) : Attained (29*q) := by
  exact verify (B:=-3) (c:=10) (by decide) hq hb (by decide) (by decide)
    (by decide) (by decide) (by decide) hs [
    (-6,3, [(950,161,-2,0,0,0,0),(0,1,1,464,6,0,-6)]),
    (-3,0, [(1130,143,-2,0,0,0,0),(122,39,2,1,-174,15,-3567),(0,1,1,928,3,0,-3)]),
    (-2,1, [(1170,139,-2,0,0,0,0),(150,113,2,87,-13,1,-41),(0,1,1,1392,2,0,-2)]),
    (-1,0, [(242,27,-1,0,0,0,0),(70,9,1,464,-9,1,6),(122,39,2,3,-58,5,-1189),(0,1,1,2784,1,0,-1)]),
    (1,0, [(370,27,1,2784,1,0,1),(1270,129,2,29,-15,2,-123),(310,33,1,464,-9,1,-6),(0,1,-1,0,0,0,0)]),
    (2,1, [(370,27,1,1392,2,0,2),(1290,127,2,1,-87,13,-3567),(0,1,-1,0,0,0,0)]),
    (3,0, [(370,27,1,928,3,0,3),(1270,129,2,87,-15,2,-41),(0,1,-1,0,0,0,0)]),
    (6,3, [(370,27,1,464,6,0,6),(0,1,-1,0,0,0,0)])] (by decide +kernel)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem table37_pos1 {q : ℕ} (hq : q.Prime)
    (hb : 3*37 < q) (hs : IsSquare (-(((37:ℤ)*(1):ℤ) : ZMod q))) : Attained (37*q) := by
  exact verify (B:=1) (c:=7) (by decide) hq hb (by decide) (by decide)
    (by decide) (by decide) (by decide) hs [
    (1,0, [(0,1,7,444,1,0,1)]),
    (2,1, [(0,1,7,222,2,0,2)])] (by decide +kernel)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem table37_neg2 {q : ℕ} (hq : q.Prime)
    (hb : 3*37 < q) (hs : IsSquare (-(((37:ℤ)*(-2):ℤ) : ZMod q))) : Attained (37*q) := by
  exact verify (B:=-2) (c:=9) (by decide) hq hb (by decide) (by decide)
    (by decide) (by decide) (by decide) hs [
    (-7,2, [(45,11,-2,0,0,0,0),(0,1,1,111,-16,1,-26)]),
    (-7,5, [(45,11,-2,0,0,0,0),(0,1,2,333,2,1,10)]),
    (-5,2, [(75,13,-2,0,0,0,0),(0,1,2,666,5,0,-5)]),
    (-5,3, [(75,13,-2,0,0,0,0),(0,1,1,3,-74,3,-962)]),
    (-2,0, [(135,17,-1,0,0,0,0),(81,23,1,222,-10,1,-13),(0,1,1,1443,2,0,-2)]),
    (-1,0, [(93,11,-1,0,0,0,0),(117,19,2,18,-37,4,-185),(81,23,1,111,-10,1,-26),(0,1,1,2886,1,0,-1)]),
    (1,0, [(37,3,1,2886,1,0,1),(9,1,1,6,-37,5,-481),(0,1,-1,0,0,0,0)]),
    (2,0, [(37,3,1,1443,2,0,2),(9,1,1,3,-74,10,-962),(0,1,-1,0,0,0,0)]),
    (5,2, [(171,13,2,666,5,0,5),(9,1,1,3,-148,19,-962),(0,1,-1,0,0,0,0)]),
    (5,3, [(315,29,1,222,-3,1,-13),(0,1,-1,0,0,0,0)]),
    (7,2, [(297,31,1,6,-37,8,-481),(0,1,-1,0,0,0,0)]),
    (7,5, [(189,11,2,333,2,1,-10),(0,1,-1,0,0,0,0)])] (by decide +kernel)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem table53_pos2 {q : ℕ} (hq : q.Prime)
    (hb : 3*53 < q) (hs : IsSquare (-(((53:ℤ)*(2):ℤ) : ZMod q))) : Attained (53*q) := by
  exact verify (B:=2) (c:=11) (by decide) hq hb (by decide) (by decide)
    (by decide) (by decide) (by decide) hs [
    (1,0, [(0,1,6,2014,1,0,1)]),
    (2,0, [(0,1,6,1007,2,0,2)]),
    (5,2, [(0,1,7,954,5,0,5)]),
    (5,3, [(0,1,7,954,5,0,5)]),
    (10,2, [(0,1,7,477,10,0,10)]),
    (10,8, [(0,1,7,477,10,0,10)]),
    (11,2, [(9,5,7,18,53,1,265),(0,1,7,477,-2,1,10)]),
    (11,9, [(319,35,7,477,2,1,10),(0,1,7,18,-53,1,265)]),
    (17,8, [(33,5,7,18,53,4,265),(0,1,-2,0,0,0,0)]),
    (17,9, [(319,35,7,477,8,1,10),(0,1,7,477,8,1,10)])] (by decide +kernel)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem table53_neg1 {q : ℕ} (hq : q.Prime)
    (hb : 3*53 < q) (hs : IsSquare (-(((53:ℤ)*(-1):ℤ) : ZMod q))) : Attained (53*q) := by
  exact verify (B:=-1) (c:=8) (by decide) hq hb (by decide) (by decide)
    (by decide) (by decide) (by decide) hs [
    (-7,2, [(8,3,-2,0,0,0,0),(0,1,6,53,26,1,-89)]),
    (-7,5, [(8,3,-2,0,0,0,0),(0,1,5,318,-12,1,-13)]),
    (-4,1, [(104,19,-2,0,0,0,0),(0,1,6,1,-159,11,-4717)]),
    (-4,3, [(104,19,-2,0,0,0,0),(56,57,7,318,-11,1,-17),(0,1,5,318,1,1,13)]),
    (-2,1, [(232,35,-1,0,0,0,0),(152,45,7,3,-106,12,-1802),(0,1,1,1431,2,0,-2)]),
    (-1,0, [(120,17,-1,0,0,0,0),(232,35,5,318,-15,2,-13),(152,45,7,6,-53,6,-901),(0,1,1,2862,1,0,-1)]),
    (1,0, [(296,27,1,2862,1,0,1),(8,1,7,318,-6,1,-17),(248,33,5,318,-15,2,13),(0,1,-1,0,0,0,0)]),
    (2,1, [(72,7,5,159,-1,1,-26),(8,1,7,159,-12,2,-34),(0,1,-1,0,0,0,0)]),
    (4,1, [(136,15,6,53,-11,3,-89),(0,1,-1,0,0,0,0)]),
    (4,3, [(40,3,5,318,1,1,-13),(264,31,7,6,-53,11,-901),(0,1,-1,0,0,0,0)]),
    (7,2, [(264,31,6,53,-15,4,-89),(0,1,-1,0,0,0,0)]),
    (7,5, [(264,31,5,6,-53,12,-689),(0,1,-1,0,0,0,0)])] (by decide +kernel)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem table61_pos1 {q : ℕ} (hq : q.Prime)
    (hb : 3*61 < q) (hs : IsSquare (-(((61:ℤ)*(1):ℤ) : ZMod q))) : Attained (61*q) := by
  exact verify (B:=1) (c:=8) (by decide) hq hb (by decide) (by decide)
    (by decide) (by decide) (by decide) hs [
    (1,0, [(0,1,8,183,1,0,1)]),
    (2,1, [(0,1,9,610,2,0,2)]),
    (5,2, [(0,1,9,244,5,0,5)]),
    (5,3, [(0,1,9,244,5,0,5)]),
    (7,3, [(56,57,9,2,61,3,610),(0,1,9,122,-3,1,10)]),
    (7,4, [(72,55,9,122,3,1,10),(0,1,9,122,3,1,10)]),
    (10,3, [(0,1,9,122,10,0,10)]),
    (10,7, [(0,1,9,122,10,0,10)]),
    (11,4, [(88,53,9,122,7,1,10),(0,1,-2,0,0,0,0)]),
    (11,7, [(88,53,9,2,61,7,610),(0,1,-2,0,0,0,0)]),
    (13,2, [(0,1,10,183,13,0,13)]),
    (13,11, [(0,1,10,183,13,0,13)]),
    (14,3, [(56,57,9,4,61,3,305),(0,1,-2,0,0,0,0)]),
    (14,11, [(72,55,9,244,3,1,5),(0,1,-2,0,0,0,0)])] (by decide +kernel)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem table61_neg2 {q : ℕ} (hq : q.Prime)
    (hb : 3*61 < q) (hs : IsSquare (-(((61:ℤ)*(-2):ℤ) : ZMod q))) : Attained (61*q) := by
  exact verify (B:=-2) (c:=12) (by decide) hq hb (by decide) (by decide)
    (by decide) (by decide) (by decide) hs [
    (-11,1, [(84,25,-2,0,0,0,0),(0,1,5,366,-23,1,-37)]),
    (-11,10, [(84,25,-2,0,0,0,0),(0,1,5,366,-9,2,37)]),
    (-2,0, [(180,17,-1,0,0,0,0),(348,35,5,366,-32,3,37),(204,47,5,366,-14,1,-37),(0,1,1,3843,2,0,-2)]),
    (-1,0, [(180,17,-2,0,0,0,0),(348,35,5,183,-32,3,74),(204,47,5,183,-14,1,-74),(0,1,1,7686,1,0,-1)]),
    (1,0, [(148,9,1,7686,1,0,1),(12,1,5,6,-61,7,-2257),(124,11,5,183,-32,3,-74),(0,1,-1,0,0,0,0)]),
    (2,0, [(148,9,1,3843,2,0,2),(12,1,5,3,-122,14,-4514),(0,1,-1,0,0,0,0)]),
    (11,1, [(68,5,5,3,-122,23,-4514),(0,1,-1,0,0,0,0)]),
    (11,10, [(420,29,5,366,-9,2,-37),(0,1,-1,0,0,0,0)])] (by decide +kernel)

theorem small_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp8 : p%8 = 5) (hq8 : q%8 = 5 ∨ q%8 = 7)
    (hp7 : 7 < p) (h100 : p ≤ 100) (hbig : 3*p < q) :
    Attained (p*q) := by
  have hh : p = 13 ∨ p = 29 ∨ p = 37 ∨ p = 53 ∨ p = 61 := by
    have hu : p ≠ 21 ∧ p ≠ 45 ∧ p ≠ 69 ∧ p ≠ 77 ∧ p ≠ 85 ∧ p ≠ 93 := by
      repeat' first | constructor | (rintro rfl; exact (by decide : ¬ Nat.Prime _) hp)
    omega
  rcases hh with rfl|rfl|rfl|rfl|rfl
  · exact two_tables (A:=1) (B:=-2) (r:=1) hq hq8 (by decide)
      (table13_pos1 hq hbig) (table13_neg2 hq hbig)
  · exact two_tables (A:=6) (B:=-3) (r:=3) hq hq8 (by decide)
      (table29_pos6 hq hbig) (table29_neg3 hq hbig)
  · exact two_tables (A:=1) (B:=-2) (r:=1) hq hq8 (by decide)
      (table37_pos1 hq hbig) (table37_neg2 hq hbig)
  · exact two_tables (A:=2) (B:=-1) (r:=1) hq hq8 (by decide)
      (table53_pos2 hq hbig) (table53_neg1 hq hbig)
  · exact two_tables (A:=1) (B:=-2) (r:=1) hq hq8 (by decide)
      (table61_pos1 hq hbig) (table61_neg2 hq hbig)

/-- Remove square gaps of either sign. Here the two square multiples are
p*r² and t*s². Their difference must be q. -/
theorem square_gap {p q r s t : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (htp : t ≤ p)
    (he : p*r^2 + q = t*s^2 ∨ t*s^2 + q = p*r^2)
    (hg : 2*min (p*r^2) (t*s^2) ≤ q) :
    Attained (p*q) := by
  let v := min (p*r^2) (t*s^2)
  have hv : 0 < v := by dsimp [v]; positivity
  have hh : v*(v+q) = p*r^2*(t*s^2) := by
    rcases he with he | he
    · dsimp [v]
      rw [min_eq_left (by omega : p*r^2 ≤ t*s^2),he]
    · dsimp [v]
      rw [min_eq_right (by omega : t*s^2 ≤ p*r^2),he,mul_comm]
  have hk : v*(p+t) ≤ p*q := by
    calc
      _ ≤ v*(2*p) := Nat.mul_le_mul_left _ (by omega)
      _ = p*(2*v) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hg
  refine attained_unordered (k:=v*(p+t)) (m:=t*q) (A:=p*q*t*r*s*(p+t)) (by positivity)
    (by positivity) hk (Nat.mul_le_mul_right q htp) ?_
  have hsum : p*q + v*(p+t) + t*q = (v+q)*(p+t) := by ring
  rw [hsum]
  calc
    _ = p*t*q^2*(p+t)^2 * (v*(v+q)) := by ring
    _ = _ := by rw [hh]; ring

end TangentCover

namespace OMA.R_oeis_a401194_R2_H1_R1

open OMA.S_oeis_a401194 TangentCover

/-- Two primes in the same class, beyond the range of the linear construction,
without a short square gap. -/
def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p%8 = 5 → q%8 = 5 → 100 < p → 9*p < q →
    (∀ r s t : ℕ, 0 < r → 0 < s → 0 < t → t ≤ p →
      (p*r^2 + q = t*s^2 ∨ t*s^2 + q = p*r^2) →
      q < 2*min (p*r^2) (t*s^2)) → Attained (p*q)

/-- Different classes, with the corresponding bound of seven. -/
def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p%8 = 5 → q%8 = 7 → 100 < p → 7*p < q →
    (∀ r s t : ℕ, 0 < r → 0 < s → 0 < t → t ≤ p →
      (p*r^2 + q = t*s^2 ∨ t*s^2 + q = p*r^2) →
      q < 2*min (p*r^2) (t*s^2)) → Attained (p*q)

theorem main : H1 → H2 → OMA.R_oeis_a401194_R2.H1 := by
  intro h1 h2 p t hp7 ht hp hq hp8 hq8 hfar
  let q := p+2*t
  have hbig : 3*p < q := by
    by_contra! h
    have hh : t ≤ p := by dsimp [q] at h; omega
    nlinarith
  by_cases hs : p ≤ 100
  · exact small_prime hp hq hp8 hq8 hp7 hs hbig
  by_cases hm : q ≤ 7*p ∨ p%4 = q%4 ∧ q ≤ 9*p
  · exact medium hp hq (.inl hp8) hq8 hbig hm
  by_cases hg : (∀ r s t : ℕ, 0 < r → 0 < s → 0 < t → t ≤ p →
      (p*r^2 + q = t*s^2 ∨ t*s^2 + q = p*r^2) →
      q < 2*min (p*r^2) (t*s^2))
  · rcases hq8 with h|h
    · exact h1 p q hp hq hp8 h (by omega) (by dsimp [q] at *; omega) hg
    · exact h2 p q hp hq hp8 h (by omega) (by omega) hg
  push Not at hg
  obtain ⟨r,s,d,hr,hs,hd,hdp,he,hg⟩ := hg
  exact square_gap hp.pos hq.pos hr hs hd hdp he hg

end OMA.R_oeis_a401194_R2_H1_R1
