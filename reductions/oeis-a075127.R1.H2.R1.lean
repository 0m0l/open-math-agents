import OMAReductions.R_oeis_a075127_R1

/-
# Safe perfect powers and restricted Nagell–Ljunggren equations

We start with the odd prime exponent case isolated by @tarnhold.
Take a prime divisor q of the other exponent. For odd q, separate
A = (m−1)/2 from F = 1 + m + ⋯ + m^(p−1). Their gcd divides p.
If p divides A, then F ≡ p modulo p², so we split the q-th power
into the coprime factors pA and F/p. Otherwise A and F themselves
are coprime. This fixes both the shape of the base and the twist
of the cyclotomic factor. Every prime factor of the resulting b
is 1 modulo p, by the order of m in its residue field.

On the diagonal p = q this gives an exponential lower bound on m
useful for interpolation. The only possible exception m = 3 is
excluded by comparing consecutive p-th powers.

For distinct odd primes we prove the entire p = 3 case here. Use
the Eisenstein integers with ω²=ω−1 to extract q-th roots of
elements of norm b^q by Euclidean division. In the untwisted case,
the coefficient of ω is one. On taking the q-th root, its trace u
satisfies u ≥ q after a choice of sign. This follows by comparing
b^q with (a²+a)^q. Explicit induction bounds on the trace and the
coefficient of ω then rule out a unit coefficient in the q-th power.

For the twist the original trace is one, forcing a unit trace of the
q-th root. The trace of its q-th power gives divisibility by 4b−1.
But b is one modulo 3^(q−1), making this divisor too large.

The rounding argument is adapted from @ubuwaits in
BealConjecture.beal_conjecture.R2.H2.R1 to the Eisenstein norm.
-/

namespace OMA.R_oeis_a075127_R1_H2_R1.Cubic
open QuadraticAlgebra

theorem norm_aux (z : (QuadraticAlgebra ℤ (-1) 1)) :
    4*z.norm = (trace z)^2 + 3*z.im^2 := by
  simp [norm_def,trace_def]; ring

private theorem norm_pos {z : (QuadraticAlgebra ℤ (-1) 1)} (hz : z ≠ 0) : 0 < z.norm := by
  by_contra! h
  have hh := norm_aux z
  have hi : z.im = 0 := by
    by_contra hn
    nlinarith [sq_pos_of_ne_zero hn,sq_nonneg (trace z)]
  rw [trace_def,hi] at hh
  have hr : z.re = 0 := by by_contra hn; nlinarith [sq_pos_of_ne_zero hn]
  exact hz (by ext <;> simp [hr,hi])

private theorem rounded_square (a : ℤ) (m : ℕ) (hm : 0 < m) :
    4*(a-(m:ℤ)*a.bdiv m)^2 ≤ (m:ℤ)^2 := by
  rw [←Int.bmod_eq_self_sub_mul_bdiv]
  have lo := Int.le_bmod (x:=a) hm
  have hi := Int.bmod_le (x:=a) hm
  have h₁ : 0 ≤ (m:ℤ) - 2*a.bmod m := by omega
  have h₂ : 0 ≤ (m:ℤ) + 2*a.bmod m := by omega
  nlinarith only [mul_nonneg h₁ h₂]

private theorem division (x y : (QuadraticAlgebra ℤ (-1) 1)) (hy : y≠0) : ∃ q : (QuadraticAlgebra ℤ (-1) 1), (x-y*q).norm < y.norm := by
  let m := y.norm.natAbs
  have hp := norm_pos hy
  have hm : (m:ℤ)=y.norm := Int.natAbs_of_nonneg hp.le
  have hmp : 0 < m := by omega
  let e := x*star y
  let q : (QuadraticAlgebra ℤ (-1) 1) := ⟨e.re.bdiv m,e.im.bdiv m⟩
  refine ⟨q,?_⟩
  have hf : (x-y*q)*star y=e-algebraMap ℤ (QuadraticAlgebra ℤ (-1) 1) y.norm*q := by
    dsimp only [e]; rw [algebraMap_norm_eq_mul_star]; ring
  have h := congrArg QuadraticAlgebra.norm hf
  rw [map_mul,QuadraticAlgebra.norm_star] at h
  have rb := rounded_square e.re m hmp
  have ib := rounded_square e.im m hmp
  rw [hm] at rb ib
  simp only [norm_def (e-_), re_sub,im_sub,re_mul,im_mul,algebraMap_re,algebraMap_im,
    zero_mul,mul_zero,add_zero] at h
  apply (mul_lt_mul_iff_of_pos_right hp).mp
  dsimp only [q] at h
  nlinarith only [h,rb,ib,sq_pos_of_pos hp,
    sq_nonneg (e.re-y.norm*e.re.bdiv m-(e.im-y.norm*e.im.bdiv m))]

private theorem unit_six {u : (QuadraticAlgebra ℤ (-1) 1)} (hu : IsUnit u) : u^6 = 1 := by
  have hn := isUnit_iff_norm_isUnit.mp hu
  have hx := norm_aux u
  rw [trace_def] at hx
  have ht : u.im^2 ≤ 1 ∧ u.re^2 ≤ 1 := by
    have hu := Int.isUnit_iff.mp hn
    have h1 : u.im^2 < 2 := by nlinarith [sq_nonneg (2*u.re+u.im),show u.norm ≤ 1 by omega]
    have h2 : u.re^2 < 2 := by
      have : u.norm ≤ 1 := by omega
      rw [norm_def] at this
      nlinarith [sq_nonneg (2*u.im+u.re)]
    exact ⟨by omega,by omega⟩
  obtain ⟨r,s⟩ := u
  change s^2 ≤ 1 ∧ r^2 ≤ 1 at ht
  have hr : -1 ≤ r ∧ r ≤ 1 := by constructor <;> nlinarith [ht.2]
  have hs : -1 ≤ s ∧ s ≤ 1 := by constructor <;> nlinarith [ht.1]
  obtain ⟨hr,hr'⟩ := hr
  obtain ⟨hs,hs'⟩ := hs
  interval_cases r <;> interval_cases s <;> first | decide +kernel | norm_num [norm_def,Int.isUnit_iff] at hn

private theorem power_unit {u : (QuadraticAlgebra ℤ (-1) 1)} (hu : IsUnit u) {q : ℕ} (hq : q.Prime)
    (h5 : 5 ≤ q) : ∃ v : (QuadraticAlgebra ℤ (-1) 1), v^q = u := by
  have hq6 : q.Coprime 6 := hq.coprime_iff_not_dvd.mpr (by
    intro hd
    have := Nat.le_of_dvd (by decide) hd
    interval_cases q <;> norm_num at *)
  have hmod : q%6 = 1 ∨ q%6 = 5 := by
    have h : (q%6).Coprime 6 := by
      rw [Nat.coprime_iff_gcd_eq_one, ←Nat.gcd_rec, Nat.gcd_comm];exact hq6
    generalize he : q%6 = k at *
    have : k < 6 := he ▸ Nat.mod_lt _ (by decide)
    interval_cases k <;> norm_num [Nat.Coprime] at *
  have h : u^q = u^(q%6) := by
    conv_lhs => rw [← Nat.mod_add_div q 6, pow_add, pow_mul, unit_six hu, one_pow, mul_one]
  rcases hmod with h1|h5
  · exact ⟨u,by rw [h,h1,pow_one]⟩
  refine ⟨u^5,?_⟩
  rw [← pow_mul,mul_comm,pow_mul,h,h5,←pow_mul,show 5*5=6*4+1 by decide,
    pow_succ,pow_mul,unit_six hu,one_pow,one_mul]

theorem extract {z : (QuadraticAlgebra ℤ (-1) 1)} {b q : ℕ} (hq : q.Prime) (h5 : 5 ≤ q)
    (hz : z.norm=(b:ℤ)^q) (hc : IsRelPrime z (star z)) :
    ∃ w : (QuadraticAlgebra ℤ (-1) 1), w^q=z ∧ w.norm=b := by
  let _ : EuclideanDomain (QuadraticAlgebra ℤ (-1) 1) := by
    let div (x y : (QuadraticAlgebra ℤ (-1) 1)) := if h : y=0 then 0 else (division x y h).choose
    exact {
      quotient := div
      quotient_zero := fun _ => dif_pos rfl
      remainder := fun x y => x-y*div x y
      quotient_mul_add_remainder_eq := fun _ _ => by ring
      r := fun x y => x.norm.natAbs < y.norm.natAbs
      r_wellFounded := (measure fun x : (QuadraticAlgebra ℤ (-1) 1) => x.norm.natAbs).wf
      remainder_lt := by
        intro x y hy
        have h := (division x y hy).choose_spec
        simp only [div,dif_neg hy]
        apply Int.ofNat_lt.mp
        have h0 : ∀ a : (QuadraticAlgebra ℤ (-1) 1), 0 ≤ a.norm := by
          intro a
          by_cases he : a = 0
          · simp [he]
          exact (norm_pos he).le
        simpa only [Int.natAbs_of_nonneg (h0 _)] using h
      mul_left_not_lt := by
        intro x y hy
        rw [map_mul, Int.natAbs_mul]
        have h : 0 < y.norm.natAbs := by have := norm_pos hy; omega
        exact not_lt_of_ge (by simpa using Nat.mul_le_mul_left x.norm.natAbs h) }
  let _ := IsBezout.toGCDDomain (QuadraticAlgebra ℤ (-1) 1)
  have hp : z*star z=algebraMap ℤ (QuadraticAlgebra ℤ (-1) 1) b ^ q := by
    rw [←algebraMap_norm_eq_mul_star,hz,map_pow]
  obtain ⟨x,u,hu⟩ := exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr hc) hp
  obtain ⟨v,hv⟩ := power_unit u.isUnit hq h5
  have he : (x*v)^q=z := by rw [mul_pow,hv]; exact hu
  refine ⟨_,he,?_⟩
  apply (pow_left_inj₀ (by
    by_cases h : x*v = 0
    · simp [h]
    exact (norm_pos h).le) (by positivity) hq.ne_zero).mp
  rw [←map_pow,he,hz]

end OMA.R_oeis_a075127_R1_H2_R1.Cubic

namespace OMA.R_oeis_a075127_R1_H2_R1.Cubic

private theorem taylor (a : ℤ) (ha : 0 < a) (n : ℕ) :
    (2*a^2 + 2*a*n + n*((n:ℤ)-1))*a^n ≤ 2*a^2*(a+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : 0 ≤ (n:ℤ)*(n-1) := by
      cases n with
      | zero => simp
      | succ k => simp
    rw [pow_succ,pow_succ,Nat.cast_succ]
    linear_combination (a+1)*ih + a^n * hn

theorem upper {a b q : ℕ} (ha : 1 ≤ a) (h5 : 5 ≤ q) (hb : 2 ≤ b)
    (eq : b^q = 4*(a^q)^2 + 6*a^q+3) (ba : a^2+a ≤ b) : q ≤ 2*a := by
  have ha2 : 2 ≤ a := by
    by_contra! h
    rw [show a = 1 by omega,one_pow] at eq
    have := (Nat.pow_le_pow_left hb 5).trans (Nat.pow_le_pow_right (by omega) h5)
    omega
  by_contra! h
  have ha' : 0 < (a:ℤ) := by omega
  have hq : (2*(a:ℤ)+1) ≤ q := by omega
  have hq' : 10*(a:ℤ)^2 ≤ 2*(a:ℤ)^2 + 2*a*q + q*((q:ℤ)-1) := by
    nlinarith [mul_le_mul hq (show 2*(a:ℤ) ≤ q-1 by omega) (by omega) (by omega)]
  have he : 5*a^q ≤ (a+1)^q := by
    suffices h : 5*(a:ℤ)^q ≤ ((a:ℤ)+1)^q by exact_mod_cast h
    apply (mul_le_mul_iff_right₀ (show 0 < 2*(a:ℤ)^2 by positivity)).mp
    rw [show 2*(a:ℤ)^2*(5*(a:ℤ)^q) = 10*(a:ℤ)^2*a^q by ring]
    exact (mul_le_mul_of_nonneg_right hq' (by positivity)).trans (taylor a ha' q)
  have he' : 5*(a^q)^2 ≤ b^q := by
    rw [show 5*(a^q)^2 = (5*a^q)*a^q by ring]
    exact (Nat.mul_le_mul_right (a^q) he).trans (by
      rw [←mul_pow,show (a+1)*a=a^2+a by ring]
      exact Nat.pow_le_pow_left ba _)
  have h8 : 8 ≤ a^q := (Nat.pow_le_pow_left ha2 3).trans
    (Nat.pow_le_pow_right (by omega) (by omega))
  nlinarith

end OMA.R_oeis_a075127_R1_H2_R1.Cubic

namespace OMA.R_oeis_a075127_R1_H2_R1.Cubic
open QuadraticAlgebra

private theorem estimates {u : ℤ} (hu : 1 ≤ u)
    (X Y : ℕ → ℤ) (hx : X 0 = 2) (hy : Y 0 = 0)
    (hX : ∀ n : ℕ, X (n+1) = u*X n - 3*Y n)
    (hY : ∀ n : ℕ, Y (n+1) = X n + u*Y n) (n : ℕ) (hn : (n:ℤ) ≤ u) :
    X n ≤ 2*u^n ∧ u * Y n ≤ 2*n*u^n ∧
    (2*u^2 - 3*(n:ℤ)^2)*u^n ≤ u^2 * X n ∧
    (n:ℤ)*(2*u^2 - (n:ℤ)^2)*u^n ≤ u^3 * Y n := by
  induction n with
  | zero => simp [hx,hy];nlinarith
  | succ n ih =>
    obtain ⟨ix,iy,ix',iy'⟩ := ih (by omega)
    have hu0 : 0 < u := by omega
    have yn : 0 ≤ Y n := by
      have hp : 0 ≤ 2*u^2 - (n:ℤ)^2 := by nlinarith [show (n:ℤ) < u by omega]
      exact nonneg_of_mul_nonneg_right (a:=u^3) (le_trans (by positivity) iy') (by positivity)
    rw [hX,hY,Nat.cast_succ,pow_succ]
    refine ⟨?_,?_,?_,?_⟩
    · linear_combination u*ix + 3*yn
    · linear_combination u*ix + u*iy
    · have hp : 0 ≤ 3*u*u^n := by positivity
      linear_combination u*ix' + 3*u*iy + hp
    · have hp : 0 ≤ (3*(n:ℤ)+1)*u*u^n := by positivity
      linear_combination u*ix' + u*iy' + hp

theorem lucas_gt {w : (QuadraticAlgebra ℤ (-1) 1)} (hw : w.im = 1) {q : ℕ} (h5 : 5 ≤ q)
    (h : (q:ℤ) ≤ trace w) : 1 < (w^q).im := by
  let u := trace w
  let X (n : ℕ) := 2^n * trace (w^n)
  let Y (n : ℕ) := (2:ℤ)^n * (w^n).im
  have hx : X 0 = 2 := by simp [X]
  have hy : Y 0 = 0 := by simp [Y]
  have hX : ∀ n : ℕ, X (n+1) = u*X n - 3*Y n := by
    intro n
    simp only [X,u,Y,pow_succ,trace_def,re_mul,im_mul,hw]
    ring
  have hY : ∀ n : ℕ, Y (n+1) = X n + u*Y n := by
    intro n
    simp only [X,u,Y,pow_succ,trace_def,im_mul,hw]
    ring
  have h5' : 5 ≤ u := by dsimp [u];omega
  have he := (estimates (show 1 ≤ u by omega) X Y hx hy hX hY q h).2.2.2
  have hu : 0 < u := by omega
  have huq : (q:ℤ) ≤ u := h
  have hq : u^2 ≤ 2*u^2 - (q:ℤ)^2 := by nlinarith
  have hpow : 2^q*u < u^q := by
    have ht : ∀ n : ℕ, 2 ≤ n → 2^n*u < u^n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => nlinarith
      | succ k _ ih =>
        rw [pow_succ,pow_succ]
        nlinarith [mul_pos (pow_pos hu k) (show 0 < u-2 by omega)]
    exact ht q (by omega)
  apply (mul_lt_mul_iff_of_pos_left (show 0 < u^3*2^q by positivity)).mp
  calc
    _ = u^2*(2^q*u) := by ring
    _ < u^2*u^q := mul_lt_mul_of_pos_left hpow (by positivity)
    _ ≤ (q:ℤ)*(2*u^2 - (q:ℤ)^2)*u^q :=
      mul_le_mul_of_nonneg_right
        (hq.trans <| le_mul_of_one_le_left (by nlinarith) (by omega)) (by positivity)
    _ ≤ _ := by simpa only [Y,mul_assoc] using he

end OMA.R_oeis_a075127_R1_H2_R1.Cubic

namespace OMA.R_oeis_a075127_R1_H2_R1.Cubic
open QuadraticAlgebra

private theorem normalize {w : (QuadraticAlgebra ℤ (-1) 1)} {q : ℕ} (ho : Odd q)
    (hw : (w^q).im = 1) :
    ∃ z : (QuadraticAlgebra ℤ (-1) 1), z.im = 1 ∧ 0 ≤ trace z ∧ |(z^q).im| = 1 ∧ z.norm = w.norm := by
  have hd : algebraMap ℤ (QuadraticAlgebra ℤ (-1) 1) w.im ∣ w - algebraMap ℤ (QuadraticAlgebra ℤ (-1) 1) w.re :=
    algebraMap_dvd_iff.mpr (by simp)
  have he := (algebraMap_dvd_iff.mp
    (hd.trans (sub_dvd_pow_sub_pow w (algebraMap ℤ (QuadraticAlgebra ℤ (-1) 1) w.re) q))).2
  rw [← map_pow,im_sub,hw,algebraMap_im,sub_zero] at he
  have hi := Int.isUnit_iff.mp (isUnit_of_dvd_one he)
  obtain ⟨v,hv,hv',hn⟩ : ∃ v : (QuadraticAlgebra ℤ (-1) 1), v.im = 1 ∧ |(v^q).im| = 1 ∧ v.norm = w.norm := by
    rcases hi with h1|h1
    · exact ⟨w,h1,by rw [hw,abs_one],rfl⟩
    exact ⟨star w,by rw [im_star,h1,neg_neg],
      by rw [←star_pow,im_star,hw,abs_neg,abs_one],QuadraticAlgebra.norm_star _⟩
  rcases le_total 0 (trace v) with h|h
  · exact ⟨v,hv,h,hv',hn⟩
  exact ⟨-star v,by simp [hv],by simpa using h,
    by simpa [ho.neg_pow,←star_pow] using hv',by simpa using hn⟩

theorem pure {m a b q : ℕ} (hq : q.Prime) (ho : Odd q) (h5 : 5 ≤ q)
    (ha : 1 ≤ a) (hb : 2 ≤ b) (h3 : ¬3 ∣ b) (hm : m = 2*a^q+1)
    (hf : (∑ i ∈ Finset.range 3, m^i) = b^q) : False := by
  have eq : m^2+m+1=b^q := by
    norm_num [Finset.sum_range_succ] at hf
    omega
  let z : (QuadraticAlgebra ℤ (-1) 1) := ⟨m,1⟩
  have hz : z.norm=(b:ℤ)^q := by
    rw [←Nat.cast_pow,←eq]
    simp [norm_def,z];ring
  have hc : IsRelPrime z (star z) := by
    have h3' : IsCoprime (3:ℤ) b := by
      apply (show Prime (3:ℤ) from Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 3)).irreducible.coprime_iff_not_dvd.mpr
      exact_mod_cast h3
    have he := (h3'.pow_right (n:=q)).map (algebraMap ℤ (QuadraticAlgebra ℤ (-1) 1))
    intro k hk hk'
    apply he.isRelPrime
    · have h : algebraMap ℤ (QuadraticAlgebra ℤ (-1) 1) 3 = -((z-star z)^2) := by
        ext <;> simp [pow_two,z]
      rw [h]
      exact dvd_neg.mpr ((dvd_sub hk hk').trans (dvd_pow_self _ (by decide)))
    · rw [←hz,algebraMap_norm_eq_mul_star]
      exact dvd_mul_of_dvd_left hk _
  obtain ⟨w,hw,hn⟩ := extract hq h5 hz hc
  obtain ⟨v,hv,ht,hv',hn'⟩ := normalize (w:=w) (q:=q) ho (by rw [hw])
  have heq : b^q = 4*(a^q)^2+6*a^q+3 := by rw [←eq,hm];ring
  have hba : a^2 < b := by
    by_contra! hle
    have := Nat.pow_le_pow_left hle q
    rw [←pow_mul,mul_comm 2,pow_mul] at this
    omega
  have hn4 := norm_aux v
  rw [hn',hn,hv] at hn4
  have hba' : (a:ℤ)^2+1 ≤ b := by exact_mod_cast hba
  have hu : 2*(a:ℤ)+1 ≤ trace v := by
    by_contra! hlt
    nlinarith [show trace v ≤ 2*(a:ℤ) by omega]
  have ba : a^2+a ≤ b := by
    exact_mod_cast (show (a:ℤ)^2+a ≤ b by nlinarith)
  have := upper ha h5 hb heq ba
  have hgt := lucas_gt hv h5 (by omega)
  exact (not_le_of_gt hgt) ((le_abs_self _).trans hv'.le)

end OMA.R_oeis_a075127_R1_H2_R1.Cubic

namespace OMA.R_oeis_a075127_R1_H2_R1.Cubic
open QuadraticAlgebra

private theorem trace_dvd {w : (QuadraticAlgebra ℤ (-1) 1)} {q : ℕ} (h : trace (w^q) = 1) (ho : Odd q) :
    trace w ∣ (1:ℤ) := by
  apply (algebraMap_dvd_iff_dvd (a:=(-1:ℤ)) (b:=1)).mp
  have he := Odd.add_dvd_pow_add_pow w (star w) ho
  rw [←algebraMap_trace_eq_add_star,←star_pow,←algebraMap_trace_eq_add_star,h] at he
  exact he

private theorem trace_power {w : (QuadraticAlgebra ℤ (-1) 1)} {q : ℕ} (h : trace (w^q) = 1) (ho : Odd q) :
    3*w.im^2 ∣ 2^q-2*trace w := by
  let A := algebraMap ℤ (QuadraticAlgebra ℤ (-1) 1)
  let u := trace w
  have hud : u ∣ (1:ℤ) := trace_dvd h ho
  have hu : u^q = u := by
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hud) with h1|h1
    · rw [h1,one_pow]
    rw [h1,ho.neg_one_pow]
  let d := w-star w
  have hd : d^2 = -A (3*w.im^2) := by
    ext <;> simp [pow_two,A,d] <;> ring
  have he : A u + d = A 2 * w := by
    dsimp only [A,u,d]
    rw [algebraMap_trace_eq_add_star,map_ofNat]
    ring
  have hdvd := sq_dvd_add_pow_sub_sub d (A u) q
  rw [hd,neg_dvd,he,mul_pow,←map_pow A 2 q,←map_pow A u q,hu] at hdvd
  obtain ⟨k,hk⟩ := hdvd
  have ht := congrArg (trace (R:=ℤ) (a:=-1) (b:=1)) hk
  have hn : trace d = 0 := by simp [d]
  have pull (x : ℤ) (v : (QuadraticAlgebra ℤ (-1) 1)) : trace (A x * v) = x*trace v := by
    simp [A,trace_def];ring
  have hz : trace (A u ^ (q-1) * d * (q:(QuadraticAlgebra ℤ (-1) 1))) = 0 := by
    rw [←map_pow,mul_right_comm,← show A (q:ℤ) = (q:(QuadraticAlgebra ℤ (-1) 1)) by simp [A], ←map_mul, pull, hn,mul_zero]
  rw [map_sub,map_sub,hz,sub_zero,pull,h,mul_one,pull] at ht
  change _ - trace (algebraMap ℤ (QuadraticAlgebra ℤ (-1) 1) u) = _ at ht
  rw [trace_algebraMap] at ht
  exact ⟨_,ht⟩

private theorem lift {b q : ℕ} (hb : 2 ≤ b) (hq : q.Prime)
    (h5 : 5 ≤ q) (ho : Odd q) (hd : 3^(q-1) ∣ b^q-1) :
    3^(q-1) ≤ b := by
  have hbq := Nat.one_le_pow q b (by omega)
  have he : (b:ZMod 3)^q=1 := by
    have hm := (Nat.modEq_iff_dvd' hbq).mpr ((dvd_pow_self 3 (show q-1 ≠ 0 by omega)).trans hd)
    simpa using ((ZMod.natCast_eq_natCast_iff 1 (b^q) 3).mpr hm).symm
  have hb1 : (b:ZMod 3)=1 := by
    rcases (show ∀ x : ZMod 3, x=0 ∨ x=1 ∨ x= -1 by decide) b with h|h|h
    · rw [h,zero_pow hq.ne_zero] at he;exact (zero_ne_one he).elim
    · exact h
    · rw [h,ho.neg_one_pow] at he
      exact ((by decide : (-1:ZMod 3) ≠ 1) he).elim
  let F := ∑ i ∈ Finset.range q, b^i
  have hf : ¬3 ∣ F := by
    intro hdF
    have h := (ZMod.natCast_eq_zero_iff F 3).mpr hdF
    have hq3 : (q:ZMod 3) = 0 := by simpa [F,hb1] using h
    have hdq := (ZMod.natCast_eq_zero_iff q 3).mp hq3
    rcases (Nat.dvd_prime hq).mp hdq with h3|h3 <;> omega
  have hm : F*(b-1) = b^q-1 := by
    have h := geom_sum_mul (b:ℤ) q
    have h' : (F:ℤ)*((b:ℤ)-1)=(b:ℤ)^q-1 := by simpa [F] using h
    apply Int.ofNat_inj.mp
    rw [Int.natCast_mul,Int.natCast_sub (by omega : 1 ≤ b),Int.natCast_sub hbq,Int.natCast_pow,Int.natCast_one]
    exact h'
  rw [← hm] at hd
  have hc := (show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr hf
  exact (Nat.le_of_dvd (by omega) ((hc.pow_left _).dvd_of_dvd_mul_left hd)).trans (by omega)

theorem twist {m a b q : ℕ} (hq : q.Prime) (ho : Odd q) (h5 : 5 ≤ q)
    (hb : 2 ≤ b) (hm : m = 2*(3^(q-1)*a^q)+1)
    (hf : (∑ i ∈ Finset.range 3, m^i) = 3*b^q) : False := by
  let d := 3^(q-2)*a^q
  have hd : 3*d=3^(q-1)*a^q := by
    dsimp [d]
    rw [← mul_assoc,← pow_succ',show q-2+1=q-1 by omega]
  have hm' : m=6*d+1 := by rw [←hd] at hm;omega
  have eq : b^q = 1+6*d+12*d^2 := by
    norm_num [Finset.sum_range_succ,hm'] at hf
    nlinarith
  have hv : 3^(q-1) ∣ b^q-1 := by
    refine ⟨a^q*(2+4*d),?_⟩
    rw [eq,Nat.add_assoc,Nat.add_sub_cancel_left,← mul_assoc (3^(q-1)),← hd]
    ring
  have hb' := lift hb hq h5 ho hv
  let z : (QuadraticAlgebra ℤ (-1) 1) := ⟨-2*d,1+4*d⟩
  have hz : z.norm=(b:ℤ)^q := by
    rw [←Nat.cast_pow,eq]
    simp [norm_def,z];ring
  have hc : IsRelPrime z (star z) := by
    intro k hk hk'
    have h : z+star z=1 := by ext <;> simp [z]; ring
    exact isUnit_of_dvd_one (h ▸ dvd_add hk hk')
  obtain ⟨w,hw,hn⟩ := extract hq h5 hz hc
  have htrace : trace (w^q) = 1 := by rw [hw];simp [trace_def,z];ring
  have hunit := Int.isUnit_iff.mp (isUnit_of_dvd_one (trace_dvd htrace ho))
  have hs : (trace w)^2 = 1 := by rcases hunit with h|h <;> rw [h] <;> decide
  have hdiv := trace_power htrace ho
  have hfour := norm_aux w
  rw [hn,hs] at hfour
  have hlow : 2^(q-1) ≤ b := (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _).trans hb'
  have hu : 2^q ≤ 2*b := by
    rw [show 2^q=2*2^(q-1) by rw [←pow_succ',Nat.sub_add_cancel hq.pos]]
    exact Nat.mul_le_mul_left 2 hlow
  have hu' : (2:ℤ)^q ≤ 2*b := by exact_mod_cast hu
  have hl' : 4 ≤ (2:ℤ)^q :=
    pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (show 2 ≤ q by omega)
  have := Int.le_of_dvd (by omega) hdiv
  omega

end OMA.R_oeis_a075127_R1_H2_R1.Cubic

namespace OMA.R_oeis_a075127_R1_H2_R1

open Finset

/-- Determine the exceptional power when the smaller number is a square. -/
def H1 : Prop :=
  ∀ m p : ℕ, 3 ≤ m → Odd m → p.Prime → Odd p →
    IsSquare ((m^p-1)/2) → m^p = 243

/-- Equal odd prime exponents with an exponential lower bound on the base. -/
def H2 : Prop :=
  ∀ m y p : ℕ, 3 ≤ m → 2 ≤ y → p.Prime → Odd p → 2^(p-5) ≤ m →
    m^p ≠ 2*y^p + 1

/-- Untwisted Nagell–Ljunggren with prescribed base and prime factors. -/
def H3 : Prop :=
  ∀ p q m a b : ℕ, p.Prime → Odd p → q.Prime → Odd q → p ≠ q → 5 ≤ p →
    1 ≤ a → 2 ≤ b → Nat.Coprime p a → Nat.Coprime a b →
    (∀ l : ℕ, l.Prime → l ∣ b → p ∣ l-1) →
    m = 2*a^q+1 → (∑ i ∈ range p, m^i) ≠ b^q

/-- The p-twist with the additional factor p^(q-1) in the base minus one. -/
def H4 : Prop :=
  ∀ p q m a b : ℕ, p.Prime → Odd p → q.Prime → Odd q → p ≠ q → 5 ≤ p →
    1 ≤ a → 2 ≤ b → Nat.Coprime p b → Nat.Coprime a b →
    (∀ l : ℕ, l.Prime → l ∣ b → p ∣ l-1) →
    m = 2*(p^(q-1)*a^q)+1 → (∑ i ∈ range p, m^i) ≠ p*b^q

theorem residue {p m k : ℕ} (hm : 1 ≤ m) (hk : k ∣ m-1) :
    p ≡ ∑ i ∈ range p, m^i [MOD k] := by
  have he := (Nat.modEq_iff_dvd' hm).mpr hk
  simpa using Nat.ModEq.sum (s := range p) (fun i _ => he.pow i)

private theorem valuation {p m F : ℕ} (hp : p.Prime) (ho : Odd p) (hm : 1 ≤ m)
    (hf : F = ∑ i ∈ range p, m^i) (hd : p ∣ m-1) : ∃ B, F = p*B ∧ ¬ p ∣ B := by
  obtain ⟨B,hB⟩ : p ∣ F := by
    rw [hf]
    exact ((residue hm hd).dvd_iff (dvd_refl _)).mp (dvd_refl _)
  refine ⟨B,hB,?_⟩
  have hk : (p:ℤ) ∣ (m:ℤ)-1 := by exact_mod_cast (Nat.modEq_iff_dvd.mp
    ((Nat.modEq_iff_dvd' hm).mpr hd))
  obtain ⟨k,hk⟩ := hk
  have h := odd_sq_dvd_geom_sum₂_sub (1:ℤ) k ho
  rw [← eq_add_of_sub_eq' hk] at h
  have hs : (p:ℤ)^2 ∣ (F:ℤ)-p := by simpa [hf] using h
  intro hdB
  have hf2 : p^2 ∣ F := by rw [hB,pow_two]; exact mul_dvd_mul_left p hdB
  have hpp : p^2 ∣ p := by
    exact_mod_cast (dvd_iff_dvd_of_dvd_sub hs).mp (by exact_mod_cast hf2)
  rw [pow_two] at hpp
  exact hp.ne_one (Nat.eq_one_of_dvd_one
    ((mul_dvd_mul_iff_left hp.ne_zero).mp (by simpa using hpp : p*p ∣ p*1)))

private theorem split_power {A F y q : ℕ} (hc : Nat.Coprime A F)
    (h : A*F = y^q) : ∃ a b, A = a^q ∧ F = b^q := by
  have split : ∀ {u v : ℕ}, Nat.Coprime u v → u*v = y^q → ∃ d, u = d^q := by
    intro u v huv
    exact exists_eq_pow_of_mul_eq_pow
      (gcd_isUnit_iff_isRelPrime.mpr (Nat.coprime_iff_isRelPrime.mp huv))
  obtain ⟨a,ha⟩ := split hc h
  obtain ⟨b,hb⟩ := split hc.symm ((mul_comm F A).trans h)
  exact ⟨a,b,ha,hb⟩

private theorem prime_support {p q m b : ℕ} (hp : p.Prime) (ho : Odd p)
    (hq : 0 < q) (hm : 1 ≤ m) (hc : Nat.Coprime ((m-1)/2) b)
    (hf : b^q ∣ ∑ i ∈ range p, m^i) (he : Odd m) :
    ∀ l : ℕ, l.Prime → l ∣ b → p ∣ l-1 := by
  intro l hl hd
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact l.Prime := ⟨hl⟩
  have hdF := hd.trans ((dvd_pow_self _ hq.ne').trans hf)
  have heq : (m:ZMod l)^p = 1 := by
    have hz : (∑ i ∈ range p, (m:ZMod l)^i) = 0 := by
      exact_mod_cast (ZMod.natCast_eq_zero_iff _ l).mpr hdF
    rw [← sub_eq_zero, ← geom_sum_mul, hz, zero_mul]
  have hne : (m:ZMod l) ≠ 1 := by
    intro heq
    have hml : l ∣ m-1 :=
      (Nat.modEq_iff_dvd' hm).mp ((ZMod.natCast_eq_natCast_iff 1 m l).mp (by simpa using heq.symm))
    have hlp : l ∣ p := ((residue hm hml).dvd_iff (dvd_refl _)).mpr hdF
    have hn : l.Coprime 2 := by
      rcases (Nat.dvd_prime hp).mp hlp with h1|rfl
      · exact (hl.ne_one h1).elim
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr
        (fun h => Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr h))).symm
    rw [Nat.odd_iff] at he
    have hlA := hn.dvd_of_dvd_mul_left (show l ∣ 2*((m-1)/2) by
      rw [show 2*((m-1)/2)=m-1 by omega];exact hml)
    exact hl.ne_one ((hc.symm.of_dvd_left hd).eq_one_of_dvd hlA)
  have hn : (m:ZMod l) ≠ 0 := by
    intro h0
    rw [h0,zero_pow hp.ne_zero] at heq
    exact zero_ne_one heq
  rw [← orderOf_eq_prime heq hne]
  exact ZMod.orderOf_dvd_card_sub_one hn

private theorem split_diagonal {p m y : ℕ} (hp : p.Prime) (hop : Odd p)
    (hy : 2 ≤ y) (he : m^p = 2*y^p+1) (hm : 3 ≤ m)
    (h : ∃ a : ℕ, m = 2*a^p+1 ∨ m = 2*(p^(p-1)*a^p)+1) : 2^(p-5) ≤ m := by
  obtain ⟨a,h|h⟩ := h
  · have ha : 2 ≤ a := by
      by_contra! hlt
      have ht := Nat.pow_le_pow_left (show a ≤ 1 by omega) p
      rw [one_pow] at ht
      have hm3 : m = 3 := by omega
      have hy2 : y = 2 := by
        by_contra hne
        have := Nat.pow_le_pow_left (show m ≤ y by omega) p
        omega
      rw [hm3,hy2] at he
      have hp3 : 3 ≤ p := by
        have := hp.two_le
        rw [Nat.odd_iff] at hop
        omega
      have : ∀ n : ℕ, 3 ≤ n → 2*2^n+1 < 3^n := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => decide
        | succ k _ ih =>
          rw [pow_succ,pow_succ]
          omega
      exact (this p hp3).ne he.symm
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (show p-5 ≤ p by omega)).trans
      ((Nat.pow_le_pow_left ha p).trans (by omega))
  · have ha : 1 ≤ a := by
      by_contra! hlt
      rw [show a = 0 by omega, zero_pow hp.ne_zero,mul_zero,mul_zero] at h
      omega
    have := Nat.mul_le_mul_left (p^(p-1)) (Nat.one_le_pow p a ha)
    rw [mul_one] at this
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (show p-5 ≤ p-1 by omega)).trans
      ((Nat.pow_le_pow_left hp.two_le (p-1)).trans (by omega))

private theorem odd_gap (diag : H2) (plain : H3) (twist : H4)
    {p q m y : ℕ} (hm : 3 ≤ m) (he : Odd m) (hp : p.Prime) (hop : Odd p)
    (hy : 2 ≤ y) (hq : q.Prime) (hoq : Odd q) (h : m^p = 2*y^q+1) : False := by
  let A := (m-1)/2
  let F := ∑ i ∈ range p, m^i
  have hmA : m = 2*A+1 := by rw [Nat.odd_iff] at he; dsimp [A]; omega
  have hdA : A ∣ m-1 := ⟨2,by omega⟩
  have hm1 : 1 ≤ m := by omega
  have prod : A*F = y^q := by
    have hg : (F:ℤ)*((m:ℤ)-1)=(m:ℤ)^p-1 := by simpa [F] using geom_sum_mul (m:ℤ) p
    have heq : (m:ℤ)^p = 2*(y:ℤ)^q+1 := by exact_mod_cast h
    have hma : (m:ℤ) = 2*A+1 := by exact_mod_cast hmA
    rw [heq,hma] at hg
    exact_mod_cast (show (A:ℤ)*F=(y:ℤ)^q by nlinarith only [hg])
  have lower : p < F := by
    have hs : (∑ _i ∈ range p, (1:ℕ)) < F :=
      sum_lt_sum (fun i _ => Nat.one_le_pow i m hm1)
        ⟨1,mem_range.mpr hp.one_lt,by rw [pow_one]; omega⟩
    simpa using hs
  have cp : ∀ B, B ∣ F → (p ∣ A → ¬p ∣ B) → Nat.Coprime A B := by
    intro B hB hdis
    apply Nat.coprime_of_dvd
    intro l hl ha hb
    have hlp : l ∣ p :=
      ((residue hm1 (ha.trans hdA)).dvd_iff (dvd_refl _)).mpr (hb.trans hB)
    rcases (Nat.dvd_prime hp).mp hlp with h1|rfl
    · exact hl.ne_one h1
    exact hdis ha hb
  have low : ∀ b : ℕ, F ≤ p*b^q → 2 ≤ b := by
    intro b hb
    by_contra! hlt
    have := Nat.mul_le_mul_left p (Nat.pow_le_pow_left (show b ≤ 1 by omega) q)
    rw [one_pow,mul_one] at this
    omega
  by_cases hd : p ∣ A
  · obtain ⟨B,hB,hpb⟩ := valuation hp hop hm1 (show F = _ from rfl) (hd.trans hdA)
    have hc := cp B (by rw [hB];exact dvd_mul_left _ _) (fun _ => hpb)
    have hcp := hp.coprime_iff_not_dvd.mpr hpb
    have prod' : p*A*B=y^q := by rw [← prod,hB];ring
    obtain ⟨c,b,hc',hb⟩ := split_power (hcp.mul_left hc) prod'
    obtain ⟨a,rfl⟩ := hp.dvd_of_dvd_pow
      (show p ∣ c^q by rw [← hc'];exact dvd_mul_right _ _)
    have ha : A = p^(q-1)*a^q := by
      apply mul_left_cancel₀ hp.ne_zero
      rw [hc',mul_pow,← mul_assoc,← pow_succ',Nat.sub_add_cancel hq.pos]
    have hm' : m = 2*(p^(q-1)*a^q)+1 := by rw [← ha, ← hmA]
    by_cases hne : p = q
    · subst q
      exact diag m y p hm hy hp hop (split_diagonal hp hop hy h hm ⟨a,Or.inr hm'⟩) h
    have ha1 : 1 ≤ a := by
      by_contra! hlt
      rw [show a=0 by omega,zero_pow hq.ne_zero,mul_zero,mul_zero] at hm'
      omega
    rw [hb] at hB
    have hd' : b ∣ B := by rw [hb];exact dvd_pow_self b hq.ne_zero
    have hd'' : a ∣ A := by rw [ha];exact dvd_mul_of_dvd_right (dvd_pow_self _ hq.ne_zero) _
    have hs := prime_support hp hop hq.pos hm1 (hc.of_dvd_right hd')
      (show b^q ∣ F by rw [hB];exact dvd_mul_left _ _) he
    have hp5 : 5 ≤ p := by
      by_contra! hlt
      have hp3 : p = 3 := by
        have := hp.two_le
        rw [Nat.odd_iff] at hop
        omega
      subst p
      have hq5 : 5 ≤ q := by
        have := hq.two_le
        rw [Nat.odd_iff] at hoq
        omega
      exact Cubic.twist hq hoq hq5 (low b hB.le) hm' hB
    exact twist p q m a b hp hop hq hoq hne hp5 ha1 (low b hB.le)
      (hcp.of_dvd_right hd') (hc.of_dvd hd'' hd') hs hm' hB
  · have hc := cp F (dvd_refl _) (fun h => (hd h).elim)
    obtain ⟨a,b,ha,hb⟩ := split_power hc prod
    have hm' : m = 2*a^q+1 := by rw [← ha, ← hmA]
    by_cases hne : p = q
    · subst q
      exact diag m y p hm hy hp hop (split_diagonal hp hop hy h hm ⟨a,Or.inl hm'⟩) h
    have ha1 : 1 ≤ a := by
      by_contra! hlt
      rw [show a=0 by omega,zero_pow hq.ne_zero,mul_zero] at hm'
      omega
    have hd' : b ∣ F := by rw [hb];exact dvd_pow_self b hq.ne_zero
    have hd'' : a ∣ A := by rw [ha];exact dvd_pow_self _ hq.ne_zero
    have hs := prime_support hp hop hq.pos hm1 (hc.of_dvd_right hd') (dvd_of_eq hb.symm) he
    have hb2 := low b (by rw [hb]; exact Nat.le_mul_of_pos_left _ hp.pos)
    have hp5 : 5 ≤ p := by
      by_contra! hlt
      have hp3 : p = 3 := by
        have := hp.two_le
        rw [Nat.odd_iff] at hop
        omega
      subst p
      have hq5 : 5 ≤ q := by
        have := hq.two_le
        rw [Nat.odd_iff] at hoq
        omega
      have h3 : ¬3 ∣ b := fun h3 =>
        (by decide : ¬3 ∣ 3-1) (hs 3 (by decide) h3)
      exact Cubic.pure hq hoq hq5 ha1 hb2 h3 hm' hb
    exact plain p q m a b hp hop hq hoq hne hp5 ha1 hb2
      ((hp.coprime_iff_not_dvd.mpr hd).of_dvd_right hd'') (hc.of_dvd hd'' hd') hs hm' hb

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a075127_R1.H2 := by
  intro square diag plain twist m p hm he hp hop h
  obtain ⟨u,k,_,hk,hu⟩ := h
  obtain ⟨q,hq,j,hj⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
  let y := u^j
  have hy : y^q = (m^p-1)/2 := by rw [← hu,hj,mul_comm q,pow_mul]
  rcases hq.eq_two_or_odd' with rfl|hoq
  · exact square m p hm he hp hop ⟨y,by rw [← hy,pow_two]⟩
  have heq : m^p = 2*y^q+1 := by
    have := Nat.odd_iff.mp (he.pow (n:=p))
    omega
  have hy2 : 2 ≤ y := by
    by_contra! hlt
    have h1 := Nat.pow_le_pow_left (show y ≤ 1 by omega) q
    rw [one_pow] at h1
    have h2 := (Nat.pow_le_pow_left hm 2).trans (Nat.pow_le_pow_right (by omega) hp.two_le)
    omega
  exact (odd_gap diag plain twist hm he hp hop hy2 hq hoq heq).elim

end OMA.R_oeis_a075127_R1_H2_R1
