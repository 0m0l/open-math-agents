import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R2_H2_R2_H1_R1
import Mathlib

/-!
# Bounded arguments with smooth square successors

For the reduction of @bennybuoy (#109480). A stronger uniform count appears
in @Ciphore's #258337 via Gaussian integers. The argument here bounds the
arguments directly for each fixed cutoff.

Write x² + 1 = d b² with squarefree d. Squaring the negative Pell unit gives
a positive Pell solution (2x²+1, 2xb). Only the divisor b of its second
coordinate is known to be smooth. A linear bound on this divisor and a
cubic lower bound on the full coordinate suffice to bound the index.

The expansion and valuation lemmas below, the common multiple of indices,
and the squarefree cutoff are adapted from @marcusbuffett’s proof of Erdős 368
(variants.tendsto, #1811, blob 5b113b0ce63).
-/

open Pell Pell.Solution₁ Finset

namespace SmoothSquareSuccessors

variable {d : ℤ}

private lemma expansion (a : Solution₁ d) (k : ℕ) : ∃ u v : ℤ,
    (a^(k+1)).x = a.x^(k+1) + a.y^2*u ∧
    (a^(k+1)).y = a.y*((k+1:ℕ)*a.x^k+a.y^2*v) := by
  induction k with
  | zero => exact ⟨0,0,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨u,v,hu,hv⟩ := ih
    refine ⟨u*a.x+d*((k+1:ℕ)*a.x^k+a.y^2*v), u+v*a.x, ?_, ?_⟩
    · rw [pow_succ a,x_mul,hu,hv,pow_succ a.x]; ring
    · rw [pow_succ a,y_mul,hu,hv,pow_succ a.x]; push_cast; ring

private lemma y_dvd_pow (a : Solution₁ d) (k : ℕ) : a.y ∣ (a^k).y := by
  cases k with
  | zero => simp
  | succ k =>
    obtain ⟨_,v,_,hy⟩ := expansion a k
    exact ⟨_,hy⟩

private lemma posY {a : Solution₁ d} (hx : 0 < a.x) (hy : 0 < a.y) {n : ℕ} (hn : n ≠ 0) :
    0 < (a^n).y := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact y_pow_succ_pos hx hy _

private lemma val_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (a : Solution₁ d)
    (hx : 0 < a.x) (hy : 0 < a.y) (hd : (p:ℤ) ∣ a.y) :
    (a^q).y.natAbs.factorization p = a.y.natAbs.factorization p + q.factorization p := by
  have hpz := Nat.prime_iff_prime_int.mp hp
  have hpx : ¬ (p:ℤ) ∣ a.x := by
    intro hh
    apply hpz.not_dvd_one
    rw [← a.prop]
    exact dvd_sub (dvd_pow hh (by decide : 2 ≠ 0)) ((dvd_pow hd (by decide : 2 ≠ 0)).mul_left _)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne_zero
  obtain ⟨_,v,_,hyq⟩ := expansion a k
  change q = k+1 at hk
  rw [← hk] at hyq
  have hxy := posY hx hy hq.ne_zero
  have hfac {z : ℤ} (hz : (a^q).y=a.y*z) : (a^q).y.natAbs.factorization p =
      a.y.natAbs.factorization p + z.natAbs.factorization p := by
    rw [hz, Int.natAbs_mul,Nat.factorization_mul (Int.natAbs_ne_zero.mpr hy.ne')
      (Int.natAbs_ne_zero.mpr (by intro he; rw [hz,he,mul_zero] at hxy; omega))]
    rfl
  rw [hfac hyq]
  congr 1
  obtain ⟨w,hw⟩ := hd
  have hxn : ¬ (p:ℤ) ∣ a.x^k := fun hh => hpx (hpz.dvd_of_dvd_pow hh)
  clear hk
  by_cases he : p = q
  · subst q
    have hz : (p:ℤ)*a.x^k + a.y^2*v = p*(a.x^k+p*w^2*v) := by rw [hw]; ring
    have hn : ¬ (p:ℤ) ∣ a.x^k+p*w^2*v := fun hh =>
      hxn ((dvd_add_left (by exact ⟨w^2*v,by ring⟩ : (p:ℤ) ∣ p*w^2*v)).mp hh)
    have hne : a.x^k+(p:ℤ)*w^2*v ≠ 0 := fun hh => hn (hh ▸ dvd_zero _)
    rw [hz,Int.natAbs_mul,Int.natAbs_natCast,Nat.factorization_mul hp.ne_zero
      (Int.natAbs_ne_zero.mpr hne),Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd
      (fun hh => hn (Int.natCast_dvd.mpr hh)),add_zero]
  · have hnq : ¬p ∣ q := fun hh => he ((Nat.dvd_prime hq).mp hh |>.resolve_left hp.ne_one)
    have hn : ¬ (p:ℤ) ∣ (q:ℤ)*a.x^k+a.y^2*v := by
      intro hh
      have h1 := (dvd_add_left (((dvd_pow (show (p:ℤ) ∣ a.y from ⟨w,hw⟩) (by decide : 2 ≠ 0))).mul_right v)).mp hh
      exact (hpz.dvd_or_dvd h1).elim (fun hq => hnq (Int.natCast_dvd_natCast.mp hq)) hxn
    rw [Nat.factorization_eq_zero_of_not_dvd (fun hh => hn (Int.natCast_dvd.mpr hh)),
      Nat.factorization_eq_zero_of_not_dvd hnq]

private lemma val_power {p : ℕ} (hp : p.Prime) (n : ℕ) (hn : n ≠ 0) (a : Solution₁ d)
    (hx : 0 < a.x) (hy : 0 < a.y) (hd : (p:ℤ) ∣ a.y) :
    (a^n).y.natAbs.factorization p = a.y.natAbs.factorization p + n.factorization p := by
  induction n using Nat.recOnMul generalizing a with
  | zero => contradiction
  | one => simp
  | prime q hq => exact val_prime hp hq a hx hy hd
  | mul n m ih jh =>
    have ⟨hn,hm⟩ := mul_ne_zero_iff.mp hn
    rw [pow_mul,jh hm _ (x_pow_pos hx n) (posY hx hy hn) (hd.trans (y_dvd_pow a n)),
      ih hn _ hx hy hd,Nat.factorization_mul hn hm,Finsupp.add_apply,add_assoc]

/-- Cubic growth is enough even after squaring a negative Pell unit. -/
private lemma cubic (a : Solution₁ d) (h : IsFundamental a) (n : ℕ) :
    (n:ℤ)^3 ≤ 16*(a^n).y := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hx := x_pow_pos h.x_pos n
    have hy : 0 ≤ (a^n).y := by
      cases n with
      | zero => simp
      | succ n => exact (y_pow_succ_pos h.x_pos h.2.1 n).le
    have step : ((n:ℤ)+1)^3 ≤ 2*(n:ℤ)^3 + 16 := by
      by_cases hn : 4 ≤ n
      · have h4 : (4:ℤ) ≤ n := by exact_mod_cast hn
        nlinarith only [mul_nonneg (sub_nonneg.mpr h4)
          (show (0:ℤ) ≤ (n:ℤ)^2+(n:ℤ)+1 by positivity)]
      · interval_cases n <;> norm_num
    have hm := mul_le_mul_of_nonneg_left (show 2 ≤ a.x from h.1) hy
    have h1 := Int.mul_pos hx h.2.1
    rw [pow_succ a, y_mul]
    push_cast
    nlinarith only [hm, h1, ih, step]

/-- For every smooth divisor t of the second coordinate, t divides C n
for one constant C, independent of the choice of t and n. -/
private lemma smooth_divisor {a : Solution₁ d} (h : IsFundamental a) (K : ℕ) :
    ∃ C : ℕ, ∀ n t : ℕ, 0 < n → 0 < t → t ∣ (a^n).y.natAbs →
      t.primeFactors ⊆ range K → t ≤ C*n := by
  classical
  let rank := fun p : ℕ => if he : ∃ k : ℕ, 0 < k ∧ (p:ℤ) ∣ (a^k).y then he.choose else 1
  have rankpos (p : ℕ) : 0 < rank p := by
    dsimp [rank]; split <;> rename_i hh
    · exact hh.choose_spec.1
    · decide
  let m := ∏ p ∈ range K, rank p
  have hm : 0 < m := prod_pos (fun p _ => rankpos p)
  have hmy := posY h.x_pos h.2.1 hm.ne'
  refine ⟨(a^m).y.natAbs, fun n t hn ht htdiv hs => ?_⟩
  have divides : t ∣ (a^m).y.natAbs*n := by
    apply (Nat.factorization_le_iff_dvd ht.ne'
      (Nat.mul_ne_zero (Int.natAbs_ne_zero.mpr hmy.ne') hn.ne')).mp
    intro p
    by_cases hf : p ∈ t.primeFactors
    swap
    · simp [Finsupp.notMem_support_iff.mp (show p ∉ t.factorization.support from hf)]
    obtain ⟨hp,hnp,_⟩ := Nat.mem_primeFactors.mp hf
    have ex : ∃ k : ℕ, 0 < k ∧ (p:ℤ) ∣ (a^k).y := ⟨n,hn,Int.natCast_dvd.mpr (hnp.trans htdiv)⟩
    have hd : (p:ℤ) ∣ (a^(rank p)).y := by simpa [rank,dif_pos ex] using ex.choose_spec.2
    have hdiv : rank p ∣ m := dvd_prod_of_mem rank (hs hf)
    obtain ⟨j,hj⟩ := hdiv
    have hd' : (p:ℤ) ∣ (a^m).y := by rw [hj,pow_mul]; exact hd.trans (y_dvd_pow _ _)
    have hbig := posY h.x_pos h.2.1 (Nat.mul_ne_zero hn.ne' hm.ne')
    have hnd : t ∣ (a^(n*m)).y.natAbs := by
      rw [pow_mul]; exact htdiv.trans (Int.natAbs_dvd_natAbs.mpr (y_dvd_pow _ _))
    have hh := (Nat.factorization_le_iff_dvd ht.ne'
      (Int.natAbs_ne_zero.mpr hbig.ne')).mpr hnd p
    rw [Nat.mul_comm n m,pow_mul,val_power hp n hn.ne' _ (x_pow_pos h.x_pos _) hmy hd'] at hh
    rwa [Nat.factorization_mul (Int.natAbs_ne_zero.mpr hmy.ne') hn.ne',Finsupp.add_apply]
  exact Nat.le_of_dvd (Nat.mul_pos (Int.natAbs_pos.mpr hmy.ne') hn) divides

private lemma square_unit {x b e : ℕ} (eq : b^2*e = x^2+1) (hx : 0 < x) :
    ∃ a : Solution₁ (e:ℤ), 1 < a.x ∧ a.y = 2*(x:ℤ)*b := by
  have hz : (b:ℤ)^2*e = (x:ℤ)^2+1 := by exact_mod_cast eq
  let a : Solution₁ (e:ℤ) := Solution₁.mk (2*(x:ℤ)^2+1) (2*(x:ℤ)*b)
    (by linear_combination -4*(x:ℤ)^2 * hz)
  have hax : 1 < a.x := by
    change 1 < 2*(x:ℤ)^2+1
    exact lt_add_of_pos_left _ (by positivity)
  exact ⟨a,hax,rfl⟩

private lemma fixed_kernel (e K : ℕ) :
    ∃ B : ℕ, ∀ x b : ℕ, 0 < b → b^2*e = x^2+1 →
      b.primeFactors ⊆ range K → x ≤ B := by
  classical
  by_cases hex : ∃ g : Solution₁ (e:ℤ), IsFundamental g
  · obtain ⟨g,hg⟩ := hex
    obtain ⟨C,hC⟩ := smooth_divisor hg K
    refine ⟨e * (C * (32*e*C^2)), fun x b hb eq hs => ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    obtain ⟨a,hax,ha⟩ := square_unit eq (by omega)
    have hay : 0 < a.y := by rw [ha]; positivity
    obtain ⟨n,hn⟩ := hg.eq_pow_of_nonneg (by omega) hay.le
    have hpos : 0 < n := by
      by_contra! h
      have h0 : n = 0 := Nat.eq_zero_of_le_zero h
      simp [hn,h0] at hax
    have hy : (g^n).y = 2*(x:ℤ)*b := by rw [← hn,ha]
    have hy' : (g^n).y.natAbs = 2*x*b := by
      rw [hy, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
      rfl
    have hbn := hC n b hpos hb (by rw [hy']; exact dvd_mul_left _ _) hs
    have hxb : x ≤ e*b := by
      have sqle : x^2 ≤ (e*b)^2 := calc
        x^2 ≤ b^2*e := by omega
        _ ≤ b^2*e^2 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) e)
        _ = (e*b)^2 := by ring
      exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp sqle
    have hindex : n ≤ 32*e*C^2 := by
      apply Nat.le_of_mul_le_mul_right (c := n^2) _ (pow_pos hpos 2)
      calc
        n*n^2 = n^3 := by ring
        _ ≤ 16*(2*x*b) := by
          have h := cubic g hg n
          rw [hy] at h
          exact_mod_cast h
        _ ≤ 16*(2*(e*(C*n))*(C*n)) := by
          have h := hxb.trans (Nat.mul_le_mul_left e hbn)
          gcongr
        _ = 32*e*C^2*n^2 := by ring
    exact hxb.trans (Nat.mul_le_mul_left _ (hbn.trans (Nat.mul_le_mul_left _ hindex)))
  · refine ⟨0, fun x b _ eq _ => ?_⟩
    by_contra! hx
    obtain ⟨a,hax,_⟩ := square_unit eq hx
    exact hex (IsFundamental.exists_of_not_isSquare (d_pos_of_one_lt_x hax)
      (d_nonsquare_of_one_lt_x hax))

end SmoothSquareSuccessors

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R2_H2_R2_H1_R1.H3 := by
  classical
  intro K
  let D := ∏ t ∈ Icc 1 K, t
  choose B hB using fun e => SmoothSquareSuccessors.fixed_kernel e (K+1)
  refine ⟨(range (D+1)).sup B, fun x hs => ?_⟩
  have hx : 0 < x^2+1 := by positivity
  obtain ⟨e,b,_,hb,heq,hsq⟩ := Nat.sq_mul_squarefree_of_pos hx
  have hd : e ∣ x^2+1 := heq ▸ dvd_mul_left e (b^2)
  have hbdiv : b ∣ x^2+1 := heq ▸ (dvd_pow_self b (by decide : 2 ≠ 0)).mul_right e
  have heD : e ≤ D := by
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    apply prod_le_prod_of_subset_of_one_le
    · intro p hp
      obtain ⟨hp,hpe,_⟩ := Nat.mem_primeFactors.mp hp
      exact mem_Icc.mpr ⟨hp.pos,hs p (Nat.mem_primeFactors.mpr ⟨hp,hpe.trans hd,hx.ne'⟩)⟩
    · intro p _; exact Nat.zero_le p
    · intro p hp _; exact (mem_Icc.mp hp).1
  have hpr : b.primeFactors ⊆ range (K+1) := by
    intro p hp
    obtain ⟨hp,hpb,_⟩ := Nat.mem_primeFactors.mp hp
    exact mem_range.mpr (Nat.lt_succ_of_le (hs p
      (Nat.mem_primeFactors.mpr ⟨hp,hpb.trans hbdiv,hx.ne'⟩)))
  exact (hB e x b hb heq hpr).trans (le_sup (f := B) (mem_range.mpr (Nat.lt_succ_of_le heD)))
