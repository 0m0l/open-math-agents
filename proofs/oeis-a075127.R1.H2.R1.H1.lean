import OMAReductions.R_oeis_a075127_R1_H2_R1
import Mathlib

/-
# The exceptional square among safe perfect powers

Factor 1+2y² in ℤ[√-2]. A p-th root of 1+y√-2 must have real
part one. For each prime dividing its imaginary coefficient,
a binomial expansion isolates the quadratic term modulo a power
of that prime. This forces the imaginary coefficient to be ±1.

Writing L = 1+√-2, the remaining task is to have real part one
in L^p. First p ≡ 1 modulo 4. In the expansion of L·(1+(L⁴−1))^n,
the linear term has real part zero and the quadratic coefficient
is −96. Isolating it 2-adically now forces n ≤ 1 and p = 5.

The division and power extraction in ℤ[√-2] are adapted from
@ubuwaits in BealConjecture.beal_conjecture.R2.H2.R1. Here it is
the real coordinate that equals one. This makes the sum of the
two conjugates equal to two, simplifying coprimality.
-/

namespace SafePower
open Zsqrtd
abbrev Q := Zsqrtd (-2)

private theorem rounded_square (a : ℤ) (m : ℕ) (hm : 0 < m) :
    4*(a-(m:ℤ)*a.bdiv m)^2 ≤ (m:ℤ)^2 := by
  rw [←Int.bmod_eq_self_sub_mul_bdiv]
  have lo := Int.le_bmod (x:=a) hm
  have hi := Int.bmod_le (x:=a) hm
  have h₁ : 0 ≤ (m:ℤ) - 2*a.bmod m := by omega
  have h₂ : 0 ≤ (m:ℤ) + 2*a.bmod m := by omega
  nlinarith only [mul_nonneg h₁ h₂]

private theorem division (x y : Zsqrtd (-2)) (hy : y≠0) :
    ∃ q : Zsqrtd (-2), (x-y*q).norm < y.norm := by
  let m := y.norm.natAbs
  have hm : (m:ℤ)=y.norm := Int.natAbs_of_nonneg (norm_nonneg (by decide) y)
  have hp : 0 < y.norm := lt_of_le_of_ne (norm_nonneg (by decide) y)
    (Ne.symm <| mt (norm_eq_zero_iff (by decide) y).mp hy)
  have hmp : 0 < m := by omega
  let e := x*star y
  let q : Zsqrtd (-2) := ⟨e.re.bdiv m,e.im.bdiv m⟩
  refine ⟨q,?_⟩
  have hf : (x-y*q)*star y=e-(y.norm:Zsqrtd (-2))*q := by
    dsimp only [e]; rw [norm_eq_mul_conj]; ring
  have h := congrArg Zsqrtd.norm hf
  rw [norm_mul,norm_conj] at h
  have rb := rounded_square e.re m hmp
  have ib := rounded_square e.im m hmp
  rw [hm] at rb ib
  have h' : (e-(y.norm:Zsqrtd (-2))*q).norm =
      (e.re-y.norm*e.re.bdiv m)^2+2*(e.im-y.norm*e.im.bdiv m)^2 := by
    simp [norm_def,q]; ring
  rw [h'] at h
  apply (mul_lt_mul_iff_of_pos_right hp).mp
  nlinarith only [h,rb,ib,sq_pos_of_pos hp]

private theorem units {v : Zsqrtd (-2)} (hu : IsUnit v) : v=1 ∨ v= -1 := by
  have h := (norm_eq_one_iff' (by decide) v).mpr hu
  rw [norm_def] at h
  have hi : v.im=0 := by
    by_contra e
    have ha : 0 < v.im^2 := sq_pos_of_ne_zero e
    nlinarith [sq_nonneg v.re]
  rw [hi] at h
  have hr : v.re=1 ∨ v.re= -1 := by
    have : (v.re-1)*(v.re+1)=0 := by nlinarith
    rcases mul_eq_zero.mp this with h|h <;> omega
  rcases hr with h|h
  · exact Or.inl (by ext <;> simp [h,hi])
  · exact Or.inr (by ext <;> simp [h,hi])

/-- An odd power with coprime conjugate factors splits into actual powers. -/
theorem factor {y t : ℤ} {n : ℕ} (hy : Odd y) (hn : Odd n)
    (h : 1+2*t^2=y^n) :
    ∃ w : Q, w^n=⟨1,t⟩ := by
  let _ : EuclideanDomain (Zsqrtd (-2)) := by
    let q (x y : Zsqrtd (-2)) := if h : y=0 then 0 else (division x y h).choose
    exact {
      quotient := q
      quotient_zero := fun _ => dif_pos rfl
      remainder := fun x y => x-y*q x y
      quotient_mul_add_remainder_eq := fun _ _ => by ring
      r := fun x y => x.norm.natAbs < y.norm.natAbs
      r_wellFounded := (measure fun x : Zsqrtd (-2) => x.norm.natAbs).wf
      remainder_lt := by
        intro x y hy
        have h := (division x y hy).choose_spec
        simp only [q,dif_neg hy]
        apply Int.ofNat_lt.mp
        simpa only [Int.natAbs_of_nonneg (Zsqrtd.norm_nonneg (by decide : (-2:ℤ) ≤ 0) _)] using h
      mul_left_not_lt := by
        intro x y hy
        rw [Zsqrtd.norm_mul,Int.natAbs_mul]
        have hz : 0<y.norm.natAbs := by
          apply Nat.pos_of_ne_zero
          exact fun h => hy ((norm_eq_zero_iff (by decide) y).mp (Int.natAbs_eq_zero.mp h))
        exact not_lt_of_ge (by simpa using Nat.mul_le_mul_left x.norm.natAbs hz) }
  let _ := IsBezout.toGCDDomain (Zsqrtd (-2))
  let z : Q := ⟨1,t⟩
  have hnz : z.norm = y^n := by simp [z,norm_def]; linarith
  have hp : z*star z=(y:Q)^n := by rw [←norm_eq_mul_conj,hnz,Int.cast_pow]
  have hs : z+star z=2 := by ext <;> simp [z]
  have yc : IsCoprime y (2:ℤ) := by
    apply IsCoprime.symm
    apply Int.prime_two.irreducible.coprime_iff_not_dvd.mpr
    exact fun h₂ => (Int.not_even_iff_odd.mpr hy) (even_iff_two_dvd.mpr h₂)
  have hc : IsCoprime ((y:Q)^n) (2:Q) := by
    simpa using (yc.pow_left (m:=n)).map (Int.castRingHom Q)
  have rel : IsRelPrime z (star z) := by
    intro a ha hb
    apply hc.isRelPrime
    · rw [←hp]; exact ha.trans (dvd_mul_right _ _)
    · rw [←hs]; exact dvd_add ha hb
  obtain ⟨w,v,hv⟩ := exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr rel) hp
  rcases units v.isUnit with hu|hu
  · exact ⟨w,by simpa [hu] using hv⟩
  · exact ⟨-w,by simpa [hu,hn.neg_pow] using hv⟩

end SafePower
namespace SafePower
open Finset

private theorem remove_den {p a b : ℤ} (hp : Prime p) (e k : ℕ)
    (h : p^(e+k) ∣ a*b) (hn : ¬p^k ∣ a) : p^(e+1) ∣ b := by
  induction k generalizing a with
  | zero => simp at hn
  | succ k ih =>
    by_cases ha : p ∣ a
    · obtain ⟨t,rfl⟩ := ha
      rw [← Nat.add_assoc, pow_succ', mul_assoc] at h
      rw [pow_succ', mul_dvd_mul_iff_left hp.ne_zero] at hn
      exact ih ((mul_dvd_mul_iff_left hp.ne_zero).mp h) hn
    · exact dvd_trans (pow_dvd_pow p (by omega)) (hp.pow_dvd_of_dvd_mul_left _ ha h)

theorem choose_growth (k : ℕ) (hk : 3 ≤ k) :
    k.choose 2 < 2^(k-1) := by
  have hh : k ≤ k.choose 2 ∧ k.choose 2 < 2^(k-1) := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right,
        show k+1-1 = k-1+1 by omega, pow_succ (2:ℕ)]
      rw [show Nat.succ 1 = 2 from rfl]
      omega
  exact hh.2

theorem choose_growth' {p : ℕ} (hp : p.Prime) (k : ℕ) (hk : 4 ≤ k) :
    ¬p^(k-2) ∣ k.choose 2 := by
  rcases lt_or_ge k 6 with h|h
  · rcases hp.eq_two_or_odd' with rfl|ho
    · interval_cases k <;> decide
    · have hp3 : 3 ≤ p := by have := hp.two_le; rw [Nat.odd_iff] at ho; omega
      intro hd
      have hh := Nat.le_trans (Nat.pow_le_pow_left hp3 (k-2))
        (Nat.le_of_dvd (Nat.choose_pos (by omega)) hd)
      interval_cases k <;> revert hh <;> decide
  · have hh : k ≤ k.choose 2 ∧ k.choose 2 < 2^(k-2) := by
      clear hk
      induction k, h using Nat.le_induction with
      | base => decide
      | succ k hk ih =>
        rw [Nat.choose_succ_succ,Nat.choose_one_right,
          show k+1-2 = k-2+1 by omega, pow_succ (2:ℕ)]
        rw [show Nat.succ 1 = 2 from rfl]
        omega
    intro hd
    exact (not_le_of_gt hh.2) ((Nat.pow_le_pow_left hp.two_le _).trans
      (Nat.le_of_dvd (Nat.choose_pos (by omega)) hd))

/-- If every coefficient after the second has extra prime divisibility
even after allowing for the denominator i choose 2, the second term
of the binomial sum cannot be cancelled by the tail. -/
theorem leading_term {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n) (c : ℕ → ℤ)
    (h1 : c 1 = 0) (h2 : c 2 ≠ 0)
    (hc : ∀ i, 3 ≤ i → ∃ k : ℕ, ¬p^k ∣ i.choose 2 ∧ c 2 * (p:ℤ)^k ∣ c i) :
    (∑ i ∈ range (n+1), (n.choose i : ℤ)*c i) ≠ c 0 := by
  let a := (n.choose 2:ℤ)*c 2
  have ha : a ≠ 0 := mul_ne_zero (by exact_mod_cast (Nat.choose_pos hn).ne') h2
  have hf : FiniteMultiplicity (p:ℤ) a :=
    Int.finiteMultiplicity_iff.mpr ⟨by simpa using hp.ne_one, ha⟩
  let e := multiplicity (p:ℤ) a
  have he : (p:ℤ)^e ∣ a := pow_multiplicity_dvd _ _
  have hx : ¬(p:ℤ)^(e+1) ∣ a := hf.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)
  have tail : (p:ℤ)^(e+1) ∣ ∑ i ∈ range (n-2), (n.choose (3+i):ℤ)*c (3+i) := by
    refine Finset.dvd_sum fun i _ => ?_
    obtain ⟨k,hk,d,hd⟩ := hc (3+i) (by omega)
    apply remove_den (a := ((3+i).choose 2:ℤ)) (Nat.prime_iff_prime_int.mp hp) e k _ (by exact_mod_cast hk)
    have hmul : (n.choose (3+i) : ℤ)*((3+i).choose 2:ℤ) =
        (n.choose 2:ℤ)*((n-2).choose (3+i-2):ℤ) := by
      exact_mod_cast (Nat.choose_mul (n:=n) (k:=3+i) (s:=2) (by omega))
    rw [hd, mul_left_comm, ← mul_assoc, hmul, pow_add]
    convert dvd_mul_of_dvd_left (mul_dvd_mul he (dvd_refl ((p:ℤ)^k)))
      (((n-2).choose (3+i-2):ℤ)*d) using 1
    all_goals first | rfl | unfold a; ring
  intro h
  rw [show n+1=3+(n-2) by omega, sum_range_add] at h
  simp only [show (3:ℕ)=2+1 by rfl, sum_range_succ, sum_range_zero, zero_add, h1,
    mul_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, add_zero] at h
  have hh : ∑ i ∈ range (n-2), (n.choose (3+i):ℤ)*c (3+i) = -a := by
    unfold a
    linarith
  rw [hh,dvd_neg] at tail
  exact hx tail

end SafePower

namespace SafePower
open Zsqrtd Finset

private def coord : Q →+ ℤ where
  toFun := re
  map_zero' := rfl
  map_add' _ _ := rfl

theorem real_expansion (x t : Q) (n : ℕ) :
    (x*(t+1)^n).re = ∑ i ∈ range (n+1), (n.choose i : ℤ)*(x*t^i).re := by
  change coord (x*(t+1)^n) = _
  rw [add_pow, Finset.mul_sum, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [one_pow, mul_one, ← mul_assoc, mul_comm _ (n.choose i:Q)]
  change ((n.choose i:Q)*(x*t^i)).re = _
  simp [Zsqrtd.re_mul]

private def t (b : ℤ) : Q := ⟨0,b⟩

private theorem t_sq (b : ℤ) : t b ^ 2 = ((-2*b^2:ℤ):Q) := by
  ext <;> simp [pow_two,t]
  ring

private theorem t_odd {p : ℕ} (ho : Odd p) (b : ℤ) : (t b ^ p).re = 0 := by
  obtain ⟨n,rfl⟩ := ho
  rw [pow_succ, pow_mul, t_sq, ← Int.cast_pow, re_smul]
  simp [t]

theorem real_one {p : ℕ} (hp : p.Prime) (ho : Odd p) {z : Q}
    (h : (z^p).re = 1) : z.re = 1 := by
  have he : z = z.re + t z.im := by ext <;> simp [t]
  have hd : (z.re:Q) ∣ z^p - t z.im^p :=
    (show (z.re:Q) ∣ z - t z.im from dvd_of_eq (eq_sub_of_add_eq he.symm)).trans
      (sub_dvd_pow_sub_pow _ _ _)
  have hr := ((intCast_dvd _ _).mp hd).1
  rw [re_sub,h,t_odd ho,sub_zero] at hr
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hr) with h1|h1
  · exact h1
  have hp' : (p:Q) ∣ z^p - ((z.re:Q)^p + t z.im^p) := by
    conv_rhs => lhs; lhs; rw [he]
    rw [add_pow_prime_eq' hp, add_sub_cancel_left]
    exact dvd_mul_right _ _
  rw [← Int.cast_natCast] at hp'
  have hu := ((intCast_dvd _ _).mp hp').1
  rw [re_sub,h,re_add,t_odd ho,h1, Int.cast_neg,Int.cast_one,ho.neg_one_pow,re_neg,re_one] at hu
  norm_num at hu
  have := Nat.le_of_dvd (by decide : 0 < 2) (show p ∣ 2 by exact_mod_cast hu)
  have := hp.two_le
  rw [Nat.odd_iff] at ho
  omega

private theorem bgrowth {p : ℕ} (hp : p.Prime) {b : ℤ} (hb : (p:ℤ) ∣ b)
    (i : ℕ) (hi : 3 ≤ i) :
    ∃ k : ℕ, ¬p^k ∣ i.choose 2 ∧ ((t b)^2).re*(p:ℤ)^k ∣ ((t b)^i).re := by
  by_cases h3 : i = 3
  · subst i
    refine ⟨2,fun hd => ?_,by rw [t_odd (by decide : Odd 3)]; exact dvd_zero _⟩
    have := (Nat.pow_le_pow_left hp.two_le 2).trans (Nat.le_of_dvd (by decide) hd)
    norm_num at this
  refine ⟨i-2,choose_growth' hp i (by omega),?_⟩
  have ht : (((p:ℤ):Q)) ∣ t b := (intCast_dvd _ _).mpr ⟨dvd_zero _,hb⟩
  have he := ((intCast_dvd ((p:ℤ)^(i-2)) ((t b)^(i-2))).mp
    (by rw [Int.cast_pow]; exact pow_dvd_pow_of_dvd ht _)).1
  have he' : ((t b)^i).re = ((t b)^2).re * ((t b)^(i-2)).re := by
    conv_lhs => rw [show i=2+(i-2) by omega,pow_add,t_sq,re_smul]
    rw [t_sq, re_intCast]
  rw [he']
  exact mul_dvd_mul_left _ he

/-- A prime divisor of the imaginary coordinate would isolate the
second term in the real-part expansion. -/
theorem small_imag {p : ℕ} (hp : p.Prime) {b : ℤ} (hb : b ≠ 0)
    (h : ((t b+1)^p).re = 1) : b.natAbs = 1 := by
  by_contra hn
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd hn
  have hd' : (q:ℤ) ∣ b := Int.natAbs_dvd_natAbs.mp (by simpa using hd)
  apply leading_term hq hp.two_le (fun i => (t b^i).re)
    (by simp [t]) (by rw [t_sq,re_intCast]; exact mul_ne_zero (by decide) (pow_ne_zero _ hb))
    (bgrowth hq hd')
  simpa [h] using (real_expansion 1 (t b) p).symm

private def L : Q := ⟨1,1⟩
private def D : Q := L^4-1

private theorem residue_three (n : ℕ) : (L^(4*n+3)).re ≠ 1 := by
  intro h
  have hd := sub_dvd_pow_sub_pow (L^4) (1:Q) n
  have h4 : (((4:ℤ):Q)) ∣ L^4-1 := ⟨⟨-2,-1⟩,by decide +kernel⟩
  have h' := (intCast_dvd _ _).mp (dvd_mul_of_dvd_left (h4.trans hd) (L^3))
  have he : (L^3).re = -5 := by decide +kernel
  rw [one_pow, sub_mul, one_mul, ← pow_mul, ← pow_add] at h'
  have := h'.1
  rw [re_sub,h,he] at this
  exact (by decide : ¬ (4:ℤ) ∣ 1- -5) this

private theorem D2 : (L*D^2).re = -96 := by decide +kernel
private theorem d_growth (i : ℕ) (hi : 3 ≤ i) :
    ∃ k : ℕ, ¬2^k ∣ i.choose 2 ∧ (L*D^2).re*(2:ℤ)^k ∣ (L*D^i).re := by
  refine ⟨i-1,fun hd => (not_le_of_gt (choose_growth _ hi))
    (Nat.le_of_dvd (Nat.choose_pos (by omega)) hd),?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [D2,show 3+k-1 = 2+k by omega,pow_add,pow_add, ← mul_assoc L]
  have h3 : L*D^3 = ((-384:ℤ):Q)*⟨-4,1⟩ := by decide +kernel
  have hd : ((2:ℤ):Q) ∣ D := ⟨⟨-4,-2⟩,by decide +kernel⟩
  rw [h3, mul_assoc ((-384:ℤ):Q), re_smul]
  have hw : (2:ℤ)^k ∣ ((⟨-4,1⟩:Q)*D^k).re := by
    apply ((intCast_dvd _ _).mp ?_).1
    rw [Int.cast_pow]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hd _) _
  rw [← mul_assoc,show (-96:ℤ)*2^2 = -384 by decide]
  exact mul_dvd_mul_left _ hw

theorem L_unique {p : ℕ} (hp : p.Prime) (ho : Odd p) (h : (L^p).re = 1) : p = 5 := by
  rcases Nat.mod_two_eq_zero_or_one ((p-1)/2) with h2|h2
  · let n := p/4
    have h1 := Nat.odd_iff.mp ho
    have he : p=4*n+1 := by unfold n;omega
    by_cases hn : 2 ≤ n
    · exfalso
      apply leading_term Nat.prime_two hn (fun i => (L*D^i).re)
        (by decide +kernel) (by rw [D2];decide) d_growth
      have hh := (real_expansion L D n).symm
      rw [show D+1=L^4 by unfold D; ring, ← pow_mul, ← pow_succ', ← he, h] at hh
      simpa [L] using hh
    have := hp.two_le
    omega
  · have h1 := Nat.odd_iff.mp ho
    rw [show p=4*(p/4)+3 by omega] at h
    exact (residue_three _ h).elim


/-- The nontrivial square branch of the safe perfect power problem. -/
theorem square {m y p : ℕ} (hm : 3 ≤ m) (ho : Odd m) (hp : p.Prime) (hop : Odd p)
    (h : m^p = 2*y^2 + 1) : m = 3 ∧ p = 5 := by
  have he : 1+2*(y:ℤ)^2=(m:ℤ)^p := by
    rw [add_comm]
    exact_mod_cast h.symm
  obtain ⟨z,hz⟩ := factor (by exact_mod_cast ho : Odd (m:ℤ)) hop he
  have hc : (z^p).re = 1 := by rw [hz]
  have hr := real_one hp hop hc
  have hm' : z.norm=(m:ℤ) := by
    apply (pow_left_inj₀ (norm_nonneg (by decide) z) (by positivity) hp.ne_zero).mp
    change (Zsqrtd.normMonoidHom z)^p = _
    rw [← map_pow,hz,← he]
    change Zsqrtd.norm (⟨1,(y:ℤ)⟩:Q) = _
    simp [norm_def]
    ring
  have hnorm : (m:ℤ)=1+2*z.im^2 := by rw [← hm',norm_def,hr]; ring
  have hb : z.im ≠ 0 := by
    intro h0
    rw [h0] at hnorm
    norm_num at hnorm
    omega
  have h1 := small_imag hp hb (by rw [show t z.im + 1 = z by ext <;> simp [t, hr]]; exact hc)
  have hl : (L^p).re = 1 ∧ z.im^2 = 1 := by
    rcases (show z.im = 1 ∨ z.im = -1 by omega) with hi|hi
    · have hL : L=z := by ext <;> simp [L,hr,hi]
      exact ⟨by rw [hL]; exact hc,by rw [hi];decide⟩
    · have hL : L=star z := by ext <;> simp [L,hr,hi]
      exact ⟨by rw [hL,←star_pow,re_star]; exact hc,by rw [hi];decide⟩
  rw [hl.2] at hnorm
  exact ⟨by norm_num at hnorm;omega, L_unique hp hop hl.1⟩

end SafePower
namespace SafePower

theorem square_case {m p : ℕ} (hm : 3 ≤ m) (ho : Odd m) (hp : p.Prime) (hop : Odd p)
    (h : IsSquare ((m^p - 1)/2)) : m^p=243 := by
  obtain ⟨y,hy⟩ := h
  have hodd := ho.pow (n:=p)
  rw [Nat.odd_iff] at hodd
  rw [←pow_two] at hy
  have e : m^p=2*y^2+1 := by omega
  obtain ⟨rfl,rfl⟩ := square hm ho hp hop e
  decide

end SafePower

theorem OMA.solution : OMA.R_oeis_a075127_R1_H2_R1.H1 := by
  intro m p hm ho hp hop
  exact SafePower.square_case hm ho hp hop
