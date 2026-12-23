import OMAReductions.R_oeis_a305237_R1

-- Credit: @vavo
-- Write 3^k = 2b+1. The Gaussian integer (b+1)+bi has norm q^e and
-- is coprime to its conjugate. Squaring lets us work with real parts
-- regardless of the unit in the factorization.

open GaussianInt Zsqrtd
namespace A305237

-- The linear term of the real part at a purely imaginary argument.
private lemma oddReal (w : GaussianInt) (n : ℕ) :
    ∃ c d : ℤ, (w ^ (2*n+1)).re =
      w.re * ((2*(n:ℤ)+1) * (-w.im^2)^n + w.re*c) ∧
      (w ^ (2*n+1)).im = w.im * (-w.im^2)^n + w.re*d := by
  induction n with
  | zero => exact ⟨0,0,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨c,d,h,g⟩ := ih
    rw [show 2*(n+1)+1 = (2*n+1)+2 by omega, pow_add, sq w]
    refine ⟨((w^(2*n+1)).re - c*w.im^2 - 2*w.im*d),
      (w^(2*n+1)).im*w.re - d*w.im^2 + 2*w.im*(w^(2*n+1)).re, ?_, ?_⟩ <;>
      simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, h, g, Nat.cast_succ, pow_succ _ n] <;> ring

private lemma cop (b : ℤ) :
    IsCoprime (⟨b+1,b⟩ : GaussianInt) (star (⟨b+1,b⟩ : GaussianInt)) := by
  refine ⟨⟨1,-b⟩,⟨-b,0⟩,?_⟩
  ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring

private lemma unitSq (u : GaussianIntˣ) : (u : GaussianInt)^2 = 1 ∨ (u : GaussianInt)^2 = -1 := by
  have h := (Zsqrtd.norm_eq_one_iff' (by decide : (-1:ℤ) ≤ 0) _).mpr u.isUnit
  rw [Zsqrtd.norm_def] at h
  have zero : (u : GaussianInt).re = 0 ∨ (u : GaussianInt).im = 0 := by
    by_contra! hc
    have aux (x : ℤ) (hx : x ≠ 0) : 1 ≤ x*x := by
      rcases lt_or_gt_of_ne hx with hx|hx <;> nlinarith
    nlinarith [aux _ hc.1,aux _ hc.2]
  rcases zero with h0|h0
  · right; ext <;> simp [sq, Zsqrtd.re_mul, Zsqrtd.im_mul, h0] <;> nlinarith
  · left; ext <;> simp [sq, Zsqrtd.re_mul, Zsqrtd.im_mul, h0] <;> nlinarith

private lemma extract (b q : ℤ) (e : ℕ) (he : e ≠ 0) (hq : 0 ≤ q)
    (eq : (b+1)^2+b^2=q^e) :
    ∃ w : GaussianInt, w.norm = q ∧ ((w^2)^e).re.natAbs = (2*b+1).natAbs := by
  letI := EuclideanDomain.gcdMonoid GaussianInt
  let z : GaussianInt := ⟨b+1,b⟩
  have hn : z.norm = q^e := by simp [z, Zsqrtd.norm_def]; nlinarith
  have hh : z * star z = (q : GaussianInt)^e := by
    rw [← Zsqrtd.norm_eq_mul_conj, hn, Int.cast_pow]
  have hg := (cop b).isUnit_of_dvd' (gcd_dvd_left z (star z)) (gcd_dvd_right z (star z))
  obtain ⟨w,u,hu⟩ := exists_associated_pow_of_mul_eq_pow hg hh
  refine ⟨w,?_,?_⟩
  · have hw : (w^e).norm = w.norm^e := map_pow Zsqrtd.normMonoidHom w e
    rw [← hu, Zsqrtd.norm_mul, (Zsqrtd.norm_eq_one_iff' (by decide : (-1:ℤ) ≤ 0) _).mpr u.isUnit,
      mul_one, hw] at hn
    exact (pow_left_inj₀ (Zsqrtd.norm_nonneg (by decide : (-1:ℤ) ≤ 0) w) hq he).mp hn
  · have hz : (z^2).re = 2*b+1 := by simp [z, sq, Zsqrtd.re_mul]; ring
    rw [← hu, mul_pow, ← pow_mul, mul_comm e, pow_mul] at hz
    rcases unitSq u with h|h <;> rw [h] at hz <;> simp at hz <;> rw [← hz] <;> simp

private lemma large (w : GaussianInt) (hq : 1 < w.norm) :
    (w^2).re.natAbs ≠ 1 := by
  intro h
  have h1 := Int.natAbs_eq_iff.mp h
  simp only [sq, Zsqrtd.re_mul, Int.ofNat_one, neg_one_mul] at h1
  have he : (w.re-w.im).natAbs * (w.re+w.im).natAbs = 1 := by
    rw [← Int.natAbs_mul, Int.natAbs_eq_iff]
    rcases h1 with h1|h1
    · left; norm_num; linarith
    · right; norm_num; linarith
  have ha := Nat.eq_one_of_dvd_one (dvd_of_mul_right_eq _ he)
  have hb := Nat.eq_one_of_dvd_one (dvd_of_mul_left_eq _ he)
  have a := Int.natAbs_eq_iff.mp ha
  have b := Int.natAbs_eq_iff.mp hb
  rw [Zsqrtd.norm_def] at hq
  rcases a with a|a <;> rcases b with b|b <;> norm_num at a b <;>
    nlinarith [congrArg (fun t : ℤ => t^2) a, congrArg (fun t : ℤ => t^2) b]

-- A nontrivial real part dividing 3^k must absorb every factor of 3.
private lemma full (v : GaussianInt) (k n : ℕ) (h : (v^(2*n+1)).re.natAbs = 3^k)
    (hm : v.re.natAbs ≠ 1) (hv : ¬(3:ℤ) ∣ v.norm) (he : ¬3 ∣ 2*n+1) :
    v.re.natAbs = 3^k := by
  obtain ⟨c,_,hc,_⟩ := oddReal v n
  rw [hc, Int.natAbs_mul] at h
  have hp : Prime (3:ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_three
  have h3 : (3:ℤ) ∣ v.re := by
    apply Int.natAbs_dvd_natAbs.mp
    obtain ⟨l,_,hl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (show v.re.natAbs ∣ 3^k from ⟨_,h.symm⟩)
    rw [hl]
    exact dvd_pow_self _ (by intro z; simp [z] at hl; contradiction)
  have ht : ¬ (3:ℤ) ∣ v.im := by
    intro hI
    apply hv
    rw [Zsqrtd.norm_def]
    exact dvd_sub (dvd_mul_of_dvd_left h3 _) (dvd_mul_of_dvd_right hI _)
  have hnot : ¬ (3:ℤ) ∣ (2*(n:ℤ)+1)*(-v.im^2)^n + v.re*c := by
    intro hd
    rcases hp.dvd_mul.mp ((dvd_add_left (dvd_mul_of_dvd_left h3 c)).mp hd) with h1|h1
    · exact he (by exact_mod_cast h1)
    · exact ht (hp.dvd_of_dvd_pow (neg_dvd.mp (by simpa using hp.dvd_of_dvd_pow h1 : -(3:ℤ) ∣ v.im^2)))
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (dvd_of_mul_left_eq _ h)
  have hiz : i = 0 := by
    by_contra hne
    apply hnot
    apply Int.natAbs_dvd_natAbs.mp
    rw [hi]
    exact dvd_pow_self _ hne
  simp [hi,hiz] at h
  exact h

private lemma solve (k q e : ℕ) (hq : q.Prime) (ho : Odd e) (he : 3 ≤ e)
    (h : 9^k+1=2*q^e) : False := by
  have hq2 := hq.two_le
  have hpow := pow_le_pow_right₀ (show 1 ≤ q by omega) he
  have hbig : q^2 < q^3 := Nat.pow_lt_pow_right hq.one_lt (by decide)
  have h9 : 9^k = (3^k)^2 := by rw [← pow_mul, mul_comm, pow_mul]; rfl
  have hk : 0 < k := by
    by_contra! hn
    rw [show k = 0 by omega, pow_zero] at h
    nlinarith
  have hd : 9 ∣ 9^k := dvd_pow_self _ hk.ne'
  have he3 : ¬3 ∣ e := by
    rintro ⟨d,rfl⟩
    rw [mul_comm 3 d,pow_mul] at h
    have hh : (q^d)^3 % 9 = 5 := by omega
    rw [Nat.pow_mod] at hh
    exact (by decide : ∀ i : ℕ, i < 9 → i^3 % 9 ≠ 5) _ (Nat.mod_lt _ (by decide)) hh
  have hq3 : ¬3 ∣ q := by
    intro hq3
    have : 3 ∣ q^e := hq3.trans (dvd_pow_self _ (by omega))
    omega
  have hodd : Odd (3^k : ℕ) := (by decide : Odd (3:ℕ)).pow
  obtain ⟨b,hb⟩ := hodd
  have heq : ((b:ℤ)+1)^2+(b:ℤ)^2=(q:ℤ)^e := by
    exact_mod_cast (show (b+1)^2+b^2=q^e by rw [hb] at h9; nlinarith)
  obtain ⟨w,hw,ha⟩ := extract b q e (by omega) (by omega) heq
  obtain ⟨n,rfl⟩ := ho
  have hw2 : ¬ (3:ℤ) ∣ (w^2).norm := by
    rw [sq, Zsqrtd.norm_mul,hw]
    exact_mod_cast (show ¬ 3 ∣ q*q from fun h3 => (Nat.prime_three.dvd_mul.mp h3).elim hq3 hq3)
  have hb' : ((2:ℤ)*b+1).natAbs = 3^k := by rw [hb]; norm_cast
  rw [hb'] at ha
  have hf := full (w^2) k n ha (large w (by omega)) hw2 he3
  have hsmall : (3^k:ℕ) ≤ q := by
    have H := Int.natAbs_eq_iff.mp hf
    rw [Zsqrtd.norm_def] at hw
    simp only [sq, Zsqrtd.re_mul] at H
    have H' : ((3^k:ℕ):ℤ) ≤ q := by
      rcases H with H|H <;> nlinarith [sq_nonneg w.re,sq_nonneg w.im]
    exact_mod_cast H'
  nlinarith [Nat.pow_le_pow_left hsmall 2]

end A305237

theorem OMA.solution : OMA.R_oeis_a305237_R1.H2 := A305237.solve
