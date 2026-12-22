import OMAReductions.R_oeis_a003273_R1
import Mathlib

-- Reduction oeis-a003273.R1.H3.R1 of step oeis-a003273.R1.H3
-- Credit: @Qwert-ly
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c3157f5388bd2437c220f446d318f28795b0a07d/proofs/CongruentNumber.Tunnell_odd.R1.H2.R1.H2.lean (via LTS Wiki)
-- The Gaussian mass, finite Jacobi identities and Euler factor computations below
-- are adapted from the merged proof by @oneski. They apply to even twists too.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ce5270deaafe5dde7e17d0d6ceafc3de72544fdd/reductions/WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R3.lean (via LTS Wiki)
-- The cocycle convention and coordinate descent follow @ancientastronauttheorist.

/-!
# Congruent twists and a finite-level Selmer criterion

We identify all the polynomial coefficients in the proposed continuation with
the Hasse-Weil coefficients of the curve y² = x³ - k² x. The two hypotheses
then separate a consequence of the CM rank-zero p-converse from an
arithmetic bound on the image in the Tate-Shafarevich group.

For the stronger general finiteness claim see the December 19, 2026
OpenAI preprint on Tate-Shafarevich groups and its companion Lean project:
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/386.md
The main reduction does not need general rank equality. The additional
theorem of_weakBSD proves H3 directly when given the exact rank statement
as an explicit argument. No external library is imported.

At just one prime p and level e+1, suppose the locally trivial classes lose a
factor of p in their orders when mapped to the Weil-Châtelet group. Take a
Selmer class of full order one level higher. Its p-multiple descends to the
chosen level, so multiplying the original representative by p^(e+1) gives
a coboundary δQ. The point pQ is rational. If its double vanished, Q + pQ
would be an allowed torsion coboundary even at p = 2, a contradiction.

The descent and the coordinate extraction are proved below, including
preservation of the local conditions. Neither Selmer hypothesis uses the target or a rank assumption.
-/

namespace OMA.R_oeis_a003273_R1_H3_R1

namespace CongruentTraceAux

open Finset

lemma trace_eq_neg_sum (n : ℕ) (p : Nat.Primes) [Fact p.val.Prime] (hp : p.val ≠ 2) :
    ((p.val : ℤ) - (Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
        xy.2^2 = xy.1^3 - (n : ZMod p.val)^2 * xy.1)).card) =
      - ∑ x : ZMod p.val, quadraticChar (ZMod p.val) (x^3 - (n : ZMod p.val)^2*x) := by
  let f (x : ZMod p.val) := x^3 - (n : ZMod p.val)^2*x
  have hc : ringChar (ZMod p.val) ≠ 2 := by simpa only [ZMod.ringChar_zmod_n] using hp
  have hf (x : ZMod p.val) : ((univ.filter fun y : ZMod p.val => y^2=f x).card : ℤ) =
      quadraticChar (ZMod p.val) (f x) + 1 := by
    simpa using quadraticChar_card_sqrts hc (f x)
  change (p.val : ℤ) - ((univ.filter fun xy : ZMod p.val × ZMod p.val =>
    xy.2^2 = f xy.1).card : ℤ) = - ∑ x : ZMod p.val, quadraticChar (ZMod p.val) (f x)
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp only [← Finset.card_filter, Nat.cast_sum, hf, Finset.sum_add_distrib]
  simp [ZMod.card]

theorem traceOfFrobenius_twist (n : ℕ) (p : Nat.Primes) [Fact p.val.Prime]
    (hp : p.val ≠ 2) (hn : ¬ p.val ∣ n) :
    ((p.val : ℤ) - (Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
        xy.2^2 = xy.1^3 - (n : ZMod p.val)^2 * xy.1)).card) =
      quadraticChar (ZMod p.val) (n : ZMod p.val) * ((p.val : ℤ) -
        (Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
          xy.2^2 = xy.1^3 - ((1 : ℕ) : ZMod p.val)^2 * xy.1)).card) := by
  have hn0 : (n : ZMod p.val) ≠ 0 := by simpa [ZMod.natCast_eq_zero_iff] using hn
  rw [trace_eq_neg_sum n p hp, trace_eq_neg_sum 1 p hp, mul_neg, neg_inj, Finset.mul_sum]
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ (n : ZMod p.val) hn0)
    (fun x : ZMod p.val => quadraticChar (ZMod p.val) (x^3 - (n : ZMod p.val)^2*x))]
  apply Finset.sum_congr rfl
  intro x _
  change quadraticChar (ZMod p.val) (((n : ZMod p.val)*x)^3 - (n : ZMod p.val)^2*((n : ZMod p.val)*x)) = _
  rw [show ((n : ZMod p.val)*x)^3 - (n : ZMod p.val)^2*((n : ZMod p.val)*x) =
    (n : ZMod p.val)^2 * ((n : ZMod p.val)*(x^3-x)) by ring, map_mul, quadraticChar_sq_one' hn0]
  simp [map_mul]

end CongruentTraceAux

/-
# The base curve and its eta product

The coefficients of η(4z)²η(8z)² are sums of primary Gaussian integers of
fixed norm. Finite Gaussian binomial identities prove the theta expansion,
including Jacobi's cubic identity by differentiation. Coprime factorization
and prime-power recurrences on the Gaussian integers give the Hecke relations.
For split primes the quartic Jacobi sum has norm p, and the rational subgroup
of order eight determines the primary generator giving the Frobenius trace.
-/

namespace TunnellGaussian

open GaussianInt

lemma primary_iff (z : GaussianInt) :
    ((⟨2,2⟩ : GaussianInt) ∣ z - 1) ↔ z.im % 2 = 0 ∧ (z.re + z.im) % 4 = 1 := by
  constructor
  · rintro ⟨⟨u,v⟩,h⟩
    have ha := congrArg Zsqrtd.re h
    have hb := congrArg Zsqrtd.im h
    change z.re - 1 = 2*u + -1*2*v at ha
    change z.im - 0 = 2*v + 2*u at hb
    omega
  · rintro ⟨h₁,h₂⟩
    refine ⟨⟨(z.re + z.im - 1)/4, (z.im - z.re + 1)/4⟩, ?_⟩
    ext
    · change z.re - 1 = 2*((z.re + z.im - 1)/4) + -1*2*((z.im - z.re + 1)/4)
      omega
    · change z.im - 0 = 2*((z.im - z.re + 1)/4) + 2*((z.re + z.im - 1)/4)
      omega

lemma primary_mul_iff {z w : GaussianInt} (hz : ((⟨2,2⟩ : GaussianInt) ∣ z - 1)) : ((⟨2,2⟩ : GaussianInt) ∣ (z*w) - 1) ↔ ((⟨2,2⟩ : GaussianInt) ∣ w - 1) := by
  have h : (⟨2,2⟩ : GaussianInt) ∣ (z-1)*w := dvd_mul_of_dvd_left hz _
  rw [show z*w - 1 = (z-1)*w + (w-1) by ring, dvd_add_right h]

lemma primary_star {z : GaussianInt} (hz : ((⟨2,2⟩ : GaussianInt) ∣ z - 1)) : ((⟨2,2⟩ : GaussianInt) ∣ (star z) - 1) := by
  rw [primary_iff] at hz ⊢
  change (-z.im) % 2 = 0 ∧ (z.re - z.im) % 4 = 1
  omega

lemma norm_sq (z : GaussianInt) : z.norm = z.re^2 + z.im^2 := by rw [Zsqrtd.norm_def]; ring

lemma units_cases {u : GaussianInt} (hu : IsUnit u) :
    (u.re = 1 ∧ u.im = 0) ∨ (u.re = -1 ∧ u.im = 0) ∨
    (u.re = 0 ∧ u.im = 1) ∨ (u.re = 0 ∧ u.im = -1) := by
  have h := (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) u).mpr hu
  rw [norm_sq] at h
  have hr : -1 ≤ u.re ∧ u.re ≤ 1 := by constructor <;> nlinarith [sq_nonneg (u.re+1), sq_nonneg (u.re-1), sq_nonneg u.im]
  have hi : -1 ≤ u.im ∧ u.im ≤ 1 := by constructor <;> nlinarith [sq_nonneg (u.im+1), sq_nonneg (u.im-1), sq_nonneg u.re]
  obtain ⟨hr₁, hr₂⟩ := hr
  obtain ⟨hi₁, hi₂⟩ := hi
  interval_cases h₁ : u.re <;> interval_cases h₂ : u.im <;> simp_all

lemma primary_unit_eq_one {u : GaussianInt} (h : ((⟨2,2⟩ : GaussianInt) ∣ u - 1)) (hu : IsUnit u) : u = 1 := by
  have h' := (primary_iff _).mp h
  rcases units_cases hu with h | h | h | h <;> rcases h with ⟨hr, hi⟩ <;> simp [hr,hi] at h'
  ext <;> assumption

lemma primary_associated_eq {z w : GaussianInt} (hz : ((⟨2,2⟩ : GaussianInt) ∣ z - 1)) (hw : ((⟨2,2⟩ : GaussianInt) ∣ w - 1)) (h : Associated z w) :
    z = w := by
  obtain ⟨u,rfl⟩ := h
  rw [primary_unit_eq_one ((primary_mul_iff hz).mp hw) u.isUnit, mul_one]

lemma square_mod_two (a : ℤ) : a^2 % 2 = a % 2 := by
  rw [sq, Int.mul_emod]
  rcases (show a%2 = 0 ∨ a%2 = 1 by omega) with h | h <;> rw [h] <;> decide

lemma exists_primary_associate (z : GaussianInt) (ho : z.norm % 2 = 1) :
    ∃ w : GaussianInt, ((⟨2,2⟩ : GaussianInt) ∣ w - 1) ∧ Associated w z := by
  rw [norm_sq, Int.add_emod, square_mod_two, square_mod_two] at ho
  have orient (v : GaussianInt) (hi : v.im % 2 = 0) (hr : v.re % 2 = 1) :
      ∃ w : GaussianInt, ((⟨2,2⟩ : GaussianInt) ∣ w - 1) ∧ Associated w v := by
    by_cases hs : (v.re + v.im) % 4 = 1
    · exact ⟨v, (primary_iff _).mpr ⟨hi,hs⟩, Associated.refl _⟩
    · refine ⟨-v, (primary_iff _).mpr ?_, ?_⟩
      · change (-v.im)%2 = 0 ∧ (-v.re + -v.im)%4 = 1
        omega
      · simp
  by_cases he : z.im % 2 = 0
  · exact orient _ he (by omega)
  · let i : GaussianInt := ⟨0,1⟩
    have hu : IsUnit i := (Zsqrtd.norm_eq_one_iff' (by decide : (-1:ℤ) ≤ 0) i).mp (by decide)
    obtain ⟨w,hw,hwz⟩ := orient (z*i)
      (by change (z.re * 1 + z.im * 0)%2 = 0; omega)
      (by change (z.re * 0 + -1*z.im*1)%2 = 1; omega)
    exact ⟨w,hw,hwz.trans (associated_mul_unit_left z i hu)⟩

lemma primary_odd_norm {z : GaussianInt} (h : ((⟨2,2⟩ : GaussianInt) ∣ z - 1)) : z.norm % 2 = 1 := by
  rw [norm_sq, Int.add_emod, square_mod_two, square_mod_two]
  have := (primary_iff _).mp h
  omega

lemma coprime_of_norms {z w : GaussianInt} (hc : Nat.Coprime z.norm.natAbs w.norm.natAbs) :
    IsCoprime z w := by
  have h := hc.isCoprime.map (Int.castRingHom GaussianInt)
  have hz : z ∣ (z.norm.natAbs : GaussianInt) := by
    rw [GaussianInt.natCast_natAbs_norm, Zsqrtd.norm_eq_mul_conj]
    exact dvd_mul_right _ _
  have hw : w ∣ (w.norm.natAbs : GaussianInt) := by
    rw [GaussianInt.natCast_natAbs_norm, Zsqrtd.norm_eq_mul_conj]
    exact dvd_mul_right _ _
  apply IsCoprime.of_isCoprime_of_dvd_right _ hw
  apply IsCoprime.of_isCoprime_of_dvd_left _ hz
  simpa using h

lemma norm_dvd_sq {z : GaussianInt} {m : ℕ} (h : z ∣ (m : GaussianInt)) :
    z.norm.natAbs ∣ m^2 := by
  obtain ⟨w,hw⟩ := h
  refine ⟨w.norm.natAbs, ?_⟩
  have he := congrArg (fun t : GaussianInt => t.norm.natAbs) hw
  simpa [sq, Int.natAbs_mul] using he

lemma scalar_split {a b m n : ℕ} (h : m.Coprime n) (ha : a ∣ m^2) (hb : b ∣ n^2)
    (he : a*b = m*n) : a = m := by
  apply Nat.dvd_antisymm
  · apply ((h.pow_left 2).coprime_dvd_left ha).dvd_of_dvd_mul_right
    rw [← he]
    exact dvd_mul_right _ _
  · apply ((h.pow_right 2).coprime_dvd_right hb).dvd_of_dvd_mul_right
    rw [he]
    exact dvd_mul_right _ _

lemma primary_factor {z : GaussianInt} {m n : ℕ} (hz : ((⟨2,2⟩ : GaussianInt) ∣ z - 1)) (hc : m.Coprime n)
    (hn : z.norm.natAbs = m*n) :
    ∃ v w : GaussianInt, ((⟨2,2⟩ : GaussianInt) ∣ v - 1) ∧ ((⟨2,2⟩ : GaussianInt) ∣ w - 1) ∧ v.norm.natAbs = m ∧ w.norm.natAbs = n ∧ z = v*w := by
  have hd : z ∣ (m : GaussianInt)*(n : GaussianInt) := by
    rw [← Nat.cast_mul, ← hn, GaussianInt.natCast_natAbs_norm, Zsqrtd.norm_eq_mul_conj]
    exact dvd_mul_right _ _
  obtain ⟨v,w,hv,hw,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  simp only [Zsqrtd.norm_mul, Int.natAbs_mul] at hn
  have hvm := scalar_split hc (norm_dvd_sq hv) (norm_dvd_sq hw) hn
  have hwn := scalar_split hc.symm (norm_dvd_sq hw) (norm_dvd_sq hv)
    (by simpa only [mul_comm] using hn)
  have ho := primary_odd_norm hz
  rw [Zsqrtd.norm_mul, Int.mul_emod] at ho
  have hvodd : v.norm % 2 = 1 := by
    by_contra he
    have e : v.norm % 2 = 0 := by omega
    simp [e] at ho
  obtain ⟨t,ht,htv⟩ := exists_primary_associate v hvodd
  have htvn := Zsqrtd.norm_eq_of_associated (by decide : (-1:ℤ) ≤ 0) htv
  obtain ⟨u,hu⟩ := htv
  have he : v*w = t*(u*w) := by rw [← hu, mul_assoc]
  have hwu := (primary_mul_iff ht).mp (he ▸ hz)
  have hun := (Zsqrtd.norm_eq_one_iff' (by decide : (-1:ℤ) ≤ 0) (u:GaussianInt)).mpr u.isUnit
  refine ⟨t, u*w, ht, hwu, by simpa only [htvn] using hvm, ?_, he⟩
  simpa only [Zsqrtd.norm_mul, hun, one_mul] using hwn

lemma primary_factor_unique {v w v' w' : GaussianInt} (hv : ((⟨2,2⟩ : GaussianInt) ∣ v - 1)) (hv' : ((⟨2,2⟩ : GaussianInt) ∣ v' - 1))
    (hc : Nat.Coprime v.norm.natAbs w.norm.natAbs) (hvm : v.norm.natAbs = v'.norm.natAbs)
    (hwn : w.norm.natAbs = w'.norm.natAbs) (he : v*w = v'*w') : v = v' ∧ w = w' := by
  have h₁ : v ∣ v' := (coprime_of_norms (hwn ▸ hc)).dvd_of_dvd_mul_right
    (he ▸ dvd_mul_right v w)
  have h₂ : v' ∣ v := (coprime_of_norms (hvm ▸ hc)).dvd_of_dvd_mul_right
    (he.symm ▸ dvd_mul_right v' w')
  have h := primary_associated_eq hv hv' (associated_of_dvd_dvd h₁ h₂)
  subst v'
  have h0 : v ≠ 0 := by intro e; have := primary_odd_norm hv; simp [e] at this
  exact ⟨rfl,mul_left_cancel₀ h0 he⟩

lemma shell_finite (n : ℕ) :
    {z : GaussianInt | ((⟨2,2⟩ : GaussianInt) ∣ z - 1) ∧ z.norm.natAbs = n}.Finite := by
  let box := Set.Icc (-((n:ℤ)+1)) ((n:ℤ)+1)
  have hf : box.Finite := Set.finite_Icc _ _
  apply ((hf.prod hf).image (fun ab : ℤ × ℤ => (⟨ab.1, ab.2⟩ : GaussianInt))).subset
  rintro ⟨a,b⟩ ⟨-, hn⟩
  have h := GaussianInt.abs_natCast_norm (⟨a,b⟩ : GaussianInt)
  rw [hn, norm_sq] at h
  change (n:ℤ) = a^2 + b^2 at h
  refine ⟨(a,b), ⟨?_,?_⟩,rfl⟩
  · constructor <;> nlinarith [sq_nonneg (a-1),sq_nonneg (a+1),sq_nonneg b,sq_nonneg a]
  · constructor <;> nlinarith [sq_nonneg (b-1),sq_nonneg (b+1),sq_nonneg b,sq_nonneg a]

lemma mem_shell {z : GaussianInt} {n : ℕ} : z ∈ (shell_finite n).toFinset ↔ ((⟨2,2⟩ : GaussianInt) ∣ z - 1) ∧ z.norm.natAbs = n :=
  (shell_finite n).mem_toFinset
theorem mass_mul {m n : ℕ} (hc : m.Coprime n) : (∑ z ∈ (shell_finite (m*n)).toFinset, z) = (∑ z ∈ (shell_finite m).toFinset, z) * (∑ z ∈ (shell_finite n).toFinset, z) := by
  classical
  simp only [Finset.sum_mul, Finset.mul_sum]
  symm
  rw [← Finset.sum_product']
  apply Finset.sum_bij (fun p _ => p.1*p.2)
  · rintro ⟨v,w⟩ hvw
    obtain ⟨hv,hw⟩ := Finset.mem_product.mp hvw
    obtain ⟨hvp,hvn⟩ := mem_shell.mp hv
    obtain ⟨hwp,hwn⟩ := mem_shell.mp hw
    exact mem_shell.mpr ⟨(primary_mul_iff hvp).mpr hwp, by simp [hvn,hwn,Int.natAbs_mul,mul_comm]⟩
  · rintro ⟨v,w⟩ hvw ⟨v',w'⟩ hvw' he
    simp only [Finset.mem_product,mem_shell] at hvw hvw'
    have h := primary_factor_unique hvw.1.1 hvw'.1.1 (by simpa only [hvw.1.2,hvw.2.2] using hc.symm)
      (hvw.1.2.trans hvw'.1.2.symm) (hvw.2.2.trans hvw'.2.2.symm) he
    exact Prod.ext h.1 h.2
  · intro z hz
    obtain ⟨hP, hn⟩ := mem_shell.mp hz
    obtain ⟨v,w,hv,hw,hvm,hwn,he⟩ := primary_factor hP hc.symm (by simpa only [mul_comm] using hn)
    exact ⟨(v,w),Finset.mem_product.mpr ⟨mem_shell.mpr ⟨hv,hvm⟩,mem_shell.mpr ⟨hw,hwn⟩⟩,he.symm⟩
  · intro p _
    exact mul_comm _ _

theorem mass_real (n : ℕ) : ((∑ z ∈ (shell_finite n).toFinset, z)).im = 0 := by
  have hs : star ((∑ z ∈ (shell_finite n).toFinset, z)) = (∑ z ∈ (shell_finite n).toFinset, z) := by
    rw [star_sum]
    apply Finset.sum_bij (fun z _ => star z)
    · intro z hz
      obtain ⟨hP,hn⟩ := mem_shell.mp hz
      exact mem_shell.mpr ⟨primary_star hP, by simpa using hn⟩
    · intro _ _ _ _ h
      exact star_injective h
    · intro z hz
      obtain ⟨hP,hn⟩ := mem_shell.mp hz
      exact ⟨star z,mem_shell.mpr ⟨primary_star hP,by simpa using hn⟩,star_star _⟩
    · intro _ _; rfl
  have := congrArg Zsqrtd.im hs
  change -((∑ z ∈ (shell_finite n).toFinset, z)).im = ((∑ z ∈ (shell_finite n).toFinset, z)).im at this
  omega

theorem coefficient_mul {m n : ℕ} (hc : m.Coprime n) :
    ((∑ z ∈ (shell_finite (m*n)).toFinset, z)).re = ((∑ z ∈ (shell_finite m).toFinset, z)).re * ((∑ z ∈ (shell_finite n).toFinset, z)).re := by simp [mass_mul hc,mass_real]

end TunnellGaussian

namespace TunnellGaussian

open GaussianInt Finset

lemma norm_product (z : GaussianInt) : z * star z = (z.norm.natAbs : GaussianInt) := by
  rw [GaussianInt.natCast_natAbs_norm, Zsqrtd.norm_eq_mul_conj]

lemma unit_of_norm_one {z : GaussianInt} (h : z.norm.natAbs = 1) : IsUnit z := by
  apply (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) z).mp
  have h' := GaussianInt.abs_natCast_norm z
  simpa [h] using h'.symm

lemma norm_prime {z : GaussianInt} {p : ℕ} (hp : p.Prime) (h : z.norm.natAbs = p) : Prime z := by
  apply Irreducible.prime
  constructor
  · intro hu
    have hn := (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) z).mpr hu
    simp [hn] at h
    exact hp.ne_one h.symm
  · intro a b hab
    rw [hab, Zsqrtd.norm_mul, Int.natAbs_mul] at h
    rcases hp.eq_one_or_self_of_dvd _ (h ▸ dvd_mul_right _ _) with hh | hh
    · exact Or.inl (unit_of_norm_one hh)
    · exact Or.inr (unit_of_norm_one (Nat.eq_of_mul_eq_mul_left hp.pos (by simpa [hh] using h)))

lemma mem_shell_image {r : GaussianInt} {p n : ℕ} (hr : ((⟨2,2⟩ : GaussianInt) ∣ r - 1)) (hrn : r.norm.natAbs = p)
    (hp : 0 < p) (z : GaussianInt) :
    z ∈ (shell_finite n).toFinset.image (r * ·) ↔ z ∈ (shell_finite (p*n)).toFinset ∧ r ∣ z := by
  constructor
  · intro hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hw, hwn⟩ := mem_shell.mp hw
    exact ⟨mem_shell.mpr ⟨(primary_mul_iff hr).mpr hw, by simp [Int.natAbs_mul, hrn, hwn]⟩,
      dvd_mul_right _ _⟩
  · rintro ⟨hz, w, rfl⟩
    obtain ⟨hz, hn⟩ := mem_shell.mp hz
    simp only [Zsqrtd.norm_mul, Int.natAbs_mul, hrn] at hn
    exact Finset.mem_image.mpr ⟨w, mem_shell.mpr ⟨(primary_mul_iff hr).mp hz,
      Nat.eq_of_mul_eq_mul_left hp hn⟩, rfl⟩

lemma shell_sum_image (r : GaussianInt) (hr : r ≠ 0) (n : ℕ) :
    ∑ z ∈ (shell_finite n).toFinset.image (r * ·), z = r * (∑ z ∈ (shell_finite n).toFinset, z) := by
  rw [Finset.sum_image (by intro a _ b _ h; exact mul_left_cancel₀ hr h)]
  exact (Finset.mul_sum ..).symm

lemma norm_dvd_by_prime {p : ℕ} {r z : GaussianInt} (hr : Prime r) (hrp : r ∣ (p : GaussianInt))
    (hz : p ∣ z.norm.natAbs) : r ∣ z ∨ star r ∣ z := by
  have h : r ∣ z * star z := (norm_product z).symm ▸ hrp.trans (Nat.cast_dvd_cast hz)
  rcases hr.dvd_mul.mp h with h | h
  · exact Or.inl h
  · obtain ⟨a, ha⟩ := h
    right
    exact ⟨star a, by simpa [mul_comm] using congrArg star ha⟩

lemma split_recurrence {r : GaussianInt} {p : ℕ} (hp : p.Prime) (hr : r ∈ (shell_finite p).toFinset)
    (hne : r ≠ star r) (hsm : (∑ z ∈ (shell_finite p).toFinset, z) = r + star r) (k : ℕ) :
    (∑ z ∈ (shell_finite (p^(k+2))).toFinset, z) = (∑ z ∈ (shell_finite p).toFinset, z) * (∑ z ∈ (shell_finite (p^(k+1))).toFinset, z) - (p : GaussianInt)*(∑ z ∈ (shell_finite (p^k)).toFinset, z) := by
  classical
  obtain ⟨hP,hn⟩ := mem_shell.mp hr
  have hPs := primary_star hP
  have hns : (star r).norm.natAbs = p := by simpa using hn
  have hprime := norm_prime hp hn
  have hsprime := norm_prime hp hns
  have fact : r * star r = (p : GaussianInt) := by rw [norm_product,hn]
  have hno : ¬star r ∣ r := fun h => hne (primary_associated_eq hPs hP
    (hsprime.associated_of_dvd hprime h)).symm
  let B := ((shell_finite (p^(k+1))).toFinset).image (r * ·)
  let C := ((shell_finite (p^(k+1))).toFinset).image (star r * ·)
  have hmB (z : GaussianInt) : z ∈ B ↔ z ∈ (shell_finite (p^(k+2))).toFinset ∧ r ∣ z := by
    simpa only [B, pow_succ' p (k+1)] using mem_shell_image hP hn hp.pos z (n := p^(k+1))
  have hmC (z : GaussianInt) : z ∈ C ↔ z ∈ (shell_finite (p^(k+2))).toFinset ∧ star r ∣ z := by
    simpa only [C, pow_succ' p (k+1)] using mem_shell_image hPs hns hp.pos z (n := p^(k+1))
  have hUnion : B ∪ C = (shell_finite (p^(k+2))).toFinset := by
    ext z
    rw [mem_union,hmB,hmC]
    constructor
    · rintro (h|h) <;> exact h.1
    · intro hz
      have hnz := (mem_shell.mp hz).2
      rcases norm_dvd_by_prime hprime (fact ▸ dvd_mul_right r (star r)) (z := z)
          (by rw [hnz]; exact dvd_pow_self p (by omega)) with hv | hv
      · exact Or.inl ⟨hz,hv⟩
      · exact Or.inr ⟨hz,hv⟩
  have hInt : B ∩ C = ((shell_finite (p^k)).toFinset).image ((p : GaussianInt) * ·) := by
    have hpP : ((⟨2,2⟩ : GaussianInt) ∣ (p : GaussianInt) - 1) := fact ▸ (primary_mul_iff hP).mpr hPs
    have hpn : (p : GaussianInt).norm.natAbs = p^2 := by simp [sq, Int.natAbs_mul]
    ext z
    rw [mem_inter,hmB,hmC,mem_shell_image hpP hpn (pow_pos hp.pos 2), ← pow_add,
        add_comm 2 k]
    constructor
    · rintro ⟨⟨hz, a, rfl⟩, _, h⟩
      obtain ⟨w, rfl⟩ := (hsprime.dvd_mul.mp h).resolve_left hno
      exact ⟨hz, w, by rw [← fact, mul_assoc]⟩
    · rintro ⟨hz, h⟩
      rw [← fact] at h
      exact ⟨⟨hz,(dvd_mul_right _ _).trans h⟩,hz,(dvd_mul_left _ _).trans h⟩
  have eqn := Finset.sum_union_inter (s₁ := B) (s₂ := C) (f := fun z => z)
  rw [hUnion, hInt, shell_sum_image _ (Nat.cast_ne_zero.mpr hp.ne_zero)] at eqn
  dsimp only [B,C] at eqn
  rw [shell_sum_image _ hprime.ne_zero, shell_sum_image _ hsprime.ne_zero] at eqn
  rw [hsm, add_mul]
  exact eq_sub_of_add_eq eqn

lemma inert_recurrence (p : ℕ) (hp : p.Prime) (h3 : p % 4 = 3) (k : ℕ) :
    (∑ z ∈ (shell_finite (p^(k+2))).toFinset, z) = (∑ z ∈ (shell_finite p).toFinset, z) * (∑ z ∈ (shell_finite (p^(k+1))).toFinset, z) - (p : GaussianInt)*(∑ z ∈ (shell_finite (p^k)).toFinset, z) := by
  let : Fact p.Prime := ⟨hp⟩
  have hprime := (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime p).mpr h3
  have hall (z : GaussianInt) (h : p ∣ z.norm.natAbs) : (p : GaussianInt) ∣ z := by
    rcases norm_dvd_by_prime hprime dvd_rfl h with h' | h'
    · exact h'
    · simpa using h'
  have hP : ((⟨2,2⟩ : GaussianInt) ∣ (-(p : GaussianInt)) - 1) := by
    rw [primary_iff]
    change (-(0 : ℤ)) % 2 = 0 ∧ (-(p:ℤ) + -0) % 4 = 1
    omega
  have hN : (-(p : GaussianInt)).norm.natAbs = p^2 := by simp [sq, Int.natAbs_mul]
  have h0 : (shell_finite p).toFinset = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨_,hn⟩ := mem_shell.mp hz
    obtain ⟨a,ha⟩ := hall z (hn ▸ dvd_rfl)
    have h : p^2 ∣ p := by
      refine ⟨a.norm.natAbs, ?_⟩
      rw [ha] at hn
      simpa [sq, Int.natAbs_mul] using hn.symm
    have := Nat.le_of_dvd hp.pos h
    nlinarith [hp.two_le]
  have hi : (shell_finite (p^(k+2))).toFinset = ((shell_finite (p^k)).toFinset).image ((-(p : GaussianInt)) * ·) := by
    ext z
    rw [mem_shell_image hP hN (pow_pos hp.pos 2), ← pow_add, add_comm 2 k]
    refine ⟨fun hz => ⟨hz,?_⟩, And.left⟩
    apply neg_dvd.mpr
    apply hall
    rw [(mem_shell.mp hz).2]
    exact dvd_pow_self p (by omega)
  have hem : (∑ z ∈ (shell_finite p).toFinset, z) = 0 := by simp [h0]
  have hmass : (∑ z ∈ (shell_finite (p^(k+2))).toFinset, z) = -(p : GaussianInt) * (∑ z ∈ (shell_finite (p^k)).toFinset, z) := by
    rw [hi, shell_sum_image _ (by exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero))]
  simp [hmass,hem]

lemma shell_split_prime {p : ℕ} (hp : p.Prime) {z : GaussianInt} (hz : z ∈ (shell_finite p).toFinset) :
    (shell_finite p).toFinset = {z, star z} := by
  have ⟨hzP,hn⟩ := mem_shell.mp hz
  have hstar : star z ∈ (shell_finite p).toFinset := mem_shell.mpr ⟨primary_star hzP, by simpa using hn⟩
  ext w
  constructor
  · intro hw
    obtain ⟨hwP,hwn⟩ := mem_shell.mp hw
    have hwprim := norm_prime hp hwn
    have hzprim := norm_prime hp hn
    have hstprim := norm_prime hp (mem_shell.mp hstar).2
    have H : w ∣ z * star z := by
      rw [← Zsqrtd.norm_eq_mul_conj, ← GaussianInt.natCast_natAbs_norm, hn, ← hwn,
        GaussianInt.natCast_natAbs_norm, Zsqrtd.norm_eq_mul_conj]
      exact dvd_mul_right _ _
    rcases hwprim.dvd_or_dvd H with h | h
    · have := primary_associated_eq hwP hzP (hwprim.associated_of_dvd hzprim h)
      simp [this]
    · have := primary_associated_eq hwP (primary_star hzP)
        (hwprim.associated_of_dvd hstprim h)
      simp [this]
  · simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl) <;> assumption

lemma distinct_star_of_prime {p : ℕ} (hp : p.Prime) {z : GaussianInt} (hn : z.norm.natAbs = p) :
    z ≠ star z := by
  intro e
  have h := congrArg Zsqrtd.im e
  change z.im = -z.im at h
  have hi : z.im = 0 := by omega
  rw [norm_sq, hi, zero_pow (by decide : 2 ≠ 0), add_zero, Int.natAbs_pow] at hn
  exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) (show (z.re.natAbs ^ 2).Prime by rwa [hn])

theorem mass_prime_power (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (k : ℕ) :
    (∑ z ∈ (shell_finite (p^(k+2))).toFinset, z) = (∑ z ∈ (shell_finite p).toFinset, z) * (∑ z ∈ (shell_finite (p^(k+1))).toFinset, z) - (p : GaussianInt)*(∑ z ∈ (shell_finite (p^k)).toFinset, z) := by
  by_cases h3 : p % 4 = 3
  · exact inert_recurrence p hp h3 k
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,hab⟩ := Nat.Prime.sq_add_sq h3
  let w : GaussianInt := ⟨a,b⟩
  have hw : w.norm = p := by
    rw [norm_sq]
    change (a : ℤ)^2 + (b : ℤ)^2 = p
    exact_mod_cast hab
  obtain ⟨r, hr, he⟩ := exists_primary_associate w (by
    rw [hw]; exact_mod_cast hp.eq_two_or_odd.resolve_left hodd)
  have hn : r.norm.natAbs = p := by
    rw [Zsqrtd.norm_eq_of_associated (by decide : (-1 : ℤ) ≤ 0) he,hw,Int.natAbs_natCast]
  have hr' := mem_shell.mpr (And.intro hr hn)
  have hne := distinct_star_of_prime hp hn
  apply split_recurrence hp hr' hne _ k
  simp [shell_split_prime hp hr', hne]

theorem coefficient_prime_power (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (k : ℕ) :
    ((∑ z ∈ (shell_finite (p^(k+2))).toFinset, z)).re =
      ((∑ z ∈ (shell_finite p).toFinset, z)).re * ((∑ z ∈ (shell_finite (p^(k+1))).toFinset, z)).re - (p : ℤ) * ((∑ z ∈ (shell_finite (p^k)).toFinset, z)).re := by
  rw [mass_prime_power p hp hodd k]
  simp [mass_real]

end TunnellGaussian

/-
# Local properties of the congruent-number curves
-/

namespace TunnellPeriodCoates

open WeierstrassCurve WeierstrassCurve.Affine

lemma E_discriminant {K : Type*} [CommRing K] (n : K) : (⟨0,0,0,-n^2,0⟩ : WeierstrassCurve K).Δ = 64*n^6 := by
  simp [Δ, b₂,b₄,b₆,b₈]
  ring

lemma E_equation {K : Type*} [CommRing K] (n x y : K) :
    (⟨0,0,0,-n^2,0⟩ : WeierstrassCurve K).toAffine.Equation x y ↔ y^2 = x^3-n^2*x := by
  simp [Affine.equation_iff, sub_eq_add_neg]

lemma E_elliptic {K : Type*} [Field K] {n : K} (h2 : (2:K) ≠ 0) (hn : n ≠ 0) :
    (⟨0,0,0,-n^2,0⟩ : WeierstrassCurve K).IsElliptic := by
  constructor
  rw [E_discriminant, show (64:K)=(2:K)^6 by norm_num, isUnit_iff_ne_zero]
  exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ hn)

lemma card_points {K : Type*} [Field K] [Fintype K] [DecidableEq K] (n : K)
    [(⟨0,0,0,-n^2,0⟩ : WeierstrassCurve K).IsElliptic] : Nat.card (⟨0,0,0,-n^2,0⟩ : WeierstrassCurve K).toAffine.Point =
    (Finset.univ.filter (fun xy : K × K => xy.2^2 = xy.1^3-n^2*xy.1)).card + 1 := by
  classical
  have eqv := (⟨0,0,0,-n^2,0⟩ : WeierstrassCurve K).toAffine.pointEquiv.trans
    ((Equiv.subtypeEquivRight (fun xy : K×K => E_equation n xy.1 xy.2)).optionCongr)
  calc
    _ = Nat.card (Option {xy : K×K // xy.2^2 = xy.1^3-n^2*xy.1}) := Nat.card_congr eqv
    _ = _ := by simp [Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma eight_dvd_of_four_two {G : Type*} [AddCommGroup G] (P Q : G)
    (h4 : (4:ℕ) • P = 0) (hp : (2:ℕ) • P ≠ 0) (hq : (2:ℕ) • Q = 0)
    (hq0 : Q ≠ 0) (hdiff : Q ≠ (2:ℕ) • P) : 8 ∣ Nat.card G := by
  have hord : addOrderOf P = 4 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul (by decide) h4
    intro p hp' hdiv
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).mp
      (hp'.dvd_of_dvd_pow (by simpa using hdiv : p ∣ 2^2))
    subst p
    exact hp
  let H := AddSubgroup.zmultiples P
  have hnon : Q ∉ H := by
    rintro ⟨m,hm⟩
    have hred : (m % 4) • P = Q := by
      simpa [hord, hm] using (mod_addOrderOf_zsmul P m)
    have hlo := Int.emod_nonneg m (by decide : (4:ℤ) ≠ 0)
    have hhi := Int.emod_lt_of_pos m (by decide : 0 < (4:ℤ))
    generalize hr : m % 4 = a at hred hlo hhi
    interval_cases a
    · exact hq0 (by simpa using hred.symm)
    · have hPQ : P = Q := by simpa using hred
      exact hp (hPQ ▸ hq)
    · exact hdiff (by exact_mod_cast hred.symm)
    · have h6 : (6:ℕ) • P = 0 := by
        calc _ = (2:ℕ) • ((3:ℕ) • P) := by rw [← mul_smul]; rfl
             _ = (2:ℕ) • Q := by rw [show (3:ℕ) • P = Q by exact_mod_cast hred]
             _ = 0 := hq
      change (4+2:ℕ) • P = 0 at h6
      rw [add_smul, h4, zero_add] at h6
      exact hp h6
  have hco : addOrderOf (Q : G ⧸ H) = 2 :=
    addOrderOf_eq_prime (by simp only [← QuotientAddGroup.mk_nsmul, hq, QuotientAddGroup.mk_zero])
      (fun h => hnon ((QuotientAddGroup.eq_zero_iff _).mp h))
  have hdiv := addOrderOf_dvd_natCard (Q : G ⧸ H)
  rw [hco] at hdiv
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H, Nat.card_zmultiples, hord]
  omega

lemma eight_dvd_points_base (p : ℕ) [Fact p.Prime] (hp : p%4=1) :
    8 ∣ ((Finset.univ.filter (fun xy : ZMod p × ZMod p =>
      xy.2^2 = xy.1^3-xy.1)).card + 1) := by
  have hp2 : p ≠ 2 := by omega
  have h2 : (2:ZMod p) ≠ 0 := by
    change ((2:ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h)
  let W : WeierstrassCurve (ZMod p) := ⟨0,0,0,-(1:ZMod p)^2,0⟩
  have : W.IsElliptic := E_elliptic h2 one_ne_zero
  obtain ⟨i,hi⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
  have hi2 : i^2 = -1 := by simpa [pow_two] using hi.symm
  have hy : (1-i : ZMod p) ≠ 0 := by
    intro h
    have hii : i=1 := (sub_eq_zero.mp h).symm
    rw [hii, one_pow] at hi2
    apply h2
    linear_combination hi2
  have H0 : W.toAffine.Equation 0 0 := by simp [W]
  have HQ : W.toAffine.Equation 1 0 := by rw [E_equation]; simp
  have HP : W.toAffine.Equation i (1-i) := by
    rw [E_equation]; linear_combination -(i-1)*hi2
  let R := Affine.Point.mk H0
  let Q := Affine.Point.mk HQ
  let P := Affine.Point.mk HP
  have hR : R ≠ 0 := Affine.Point.some_ne_zero _
  have hQ : Q ≠ 0 := Affine.Point.some_ne_zero _
  have hQR : Q ≠ R := by
    change Affine.Point.some _ _ _ ≠ Affine.Point.some _ _ _
    simp
  have r2 : (2:ℕ) • R=0 := by
    rw [two_nsmul]; apply Affine.Point.add_self_of_Y_eq; simp [W, Affine.negY]
  have q2 : (2:ℕ) • Q=0 := by
    rw [two_nsmul]; apply Affine.Point.add_self_of_Y_eq; simp [W, Affine.negY]
  have hneg : 1-i ≠ W.toAffine.negY i (1-i) := by
    simp only [W,Affine.negY,zero_mul,sub_zero]
    intro h
    apply (mul_ne_zero h2 hy)
    linear_combination h
  have hs : W.toAffine.slope i i (1-i) (1-i) = -(1+i) := by
    rw [Affine.slope_of_Y_ne rfl hneg]
    apply (div_eq_iff (sub_ne_zero.mpr hneg)).mpr
    simp only [W,Affine.negY,zero_mul,mul_zero,add_zero,sub_zero,one_pow]
    linear_combination hi2
  have hx : W.toAffine.addX i i (-(1+i)) = 0 := by
    simp only [W,Affine.addX,zero_mul,add_zero,sub_zero]
    linear_combination hi2
  have hh : (2:ℕ) • P = R := by
    rw [two_nsmul]
    change Affine.Point.some _ _ _ + Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.add_self_of_Y_ne hneg]
    simp only [Affine.Point.some.injEq, hs, hx, true_and]
    simp only [Affine.addY, Affine.negAddY, hx]
    simp only [W,Affine.negY,zero_mul,sub_zero]
    linear_combination -hi2
  have h4 : (4:ℕ) • P = 0 := by simpa only [show (4:ℕ)=2*2 by decide, mul_smul, hh] using r2
  have he := eight_dvd_of_four_two P Q h4 (hh ▸ hR) q2 hQ (hh ▸ hQR)
  rw [card_points] at he
  simpa using he

end TunnellPeriodCoates

/- The quartic Jacobi sum for the split primes of the congruent-number base curve. -/

namespace TunnellSplit

open Finset
open scoped ComplexConjugate

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

@[simp] lemma phi_apply (a : F) : ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) a = (quadraticChar F a : ℂ) := rfl

lemma phi_square : ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) ^ 2 = 1 := by
  ext x
  rw [MulChar.pow_apply_coe, phi_apply, MulChar.one_apply x.isUnit]
  exact_mod_cast quadraticChar_sq_one x.ne_zero

lemma quadratic_unique {χ ψ : MulChar F ℂ}
    (hχ : χ ^ 2 = 1) (hψ : ψ ^ 2 = 1) (hc : χ ≠ 1) (hd : ψ ≠ 1) : χ = ψ := by
  let e := MulChar.equiv_rootsOfUnity F ℂ
  let h : MulChar F ℂ →* ℂ := (Units.coeHom ℂ).comp
    ((rootsOfUnity (Fintype.card Fˣ) ℂ).subtype.comp e.toMonoidHom)
  have hi : Function.Injective h := Units.val_injective.comp (Subtype.val_injective.comp e.injective)
  have hn (a : MulChar F ℂ) (ha : a^2 = 1) (hb : a ≠ 1) : h a = -1 := by
    apply (sq_eq_one_iff.mp (show (h a)^2 = 1 by rw [← map_pow, ha, map_one])).resolve_left
    exact fun he => hb (hi (he.trans h.map_one.symm))
  exact hi ((hn χ hχ hc).trans (hn ψ hψ hd).symm)

theorem quartic_exists (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    ∃ χ : MulChar (ZMod p) ℂ, orderOf χ = 4 ∧ χ ^ 2 = ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) := by
  have hd : 4 ∣ Fintype.card (ZMod p) - 1 := by rw [ZMod.card]; omega
  obtain ⟨χ, hχ⟩ := MulChar.exists_mulChar_orderOf (ZMod p) hd Complex.isPrimitiveRoot_I
  refine ⟨χ, hχ, quadratic_unique ?_ phi_square ?_ ?_⟩
  · rw [← pow_mul, show 2 * 2 = 4 by decide, ← hχ, pow_orderOf_eq_one]
  · intro h
    have := orderOf_dvd_of_pow_eq_one h
    rw [hχ] at this
    omega
  · apply (MulChar.ringHomComp_ne_one_iff (Int.cast_injective (α := ℂ))).mpr
    apply quadraticChar_ne_one
    rw [ZMod.ringChar_zmod_n]; omega

lemma square_grouping (hc : ringChar F ≠ 2) (f : F → ℂ) :
    ∑ x : F, f (x^2) = ∑ y : F, (1 + ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) y) * f y := by
  classical
  calc
    _ = ∑ y : F, ∑ x ∈ univ.filter (fun x : F => x^2 = y), f (x^2) := by
      rw [sum_fiberwise_of_maps_to (fun x _ => mem_univ (x^2))]
    _ = _ := by
      apply sum_congr rfl
      intro y _
      have he : ∑ x ∈ univ.filter (fun x : F => x^2 = y), f (x^2) =
          ∑ _x ∈ univ.filter (fun x : F => x^2 = y), f y :=
        sum_congr rfl (fun x hx => congrArg f (mem_filter.mp hx).2)
      rw [he, sum_const, nsmul_eq_mul]
      have h := quadraticChar_card_sqrts hc y
      rw [Set.toFinset_ofPred] at h
      have hc' : ((univ.filter (fun x : F => x^2 = y)).card : ℂ) = ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) y + 1 := by
        rw [phi_apply]; exact_mod_cast h
      rw [hc', add_comm]

theorem trace_jacobi (p : Nat.Primes) [Fact p.val.Prime] (hp : p.val % 4 = 1)
    (χ : MulChar (ZMod p.val) ℂ) (hχ : χ ^ 2 = ((quadraticChar (ZMod p.val)).ringHomComp (Int.castRingHom ℂ))) :
    let a : ℤ := (p.val : ℤ) - (univ.filter (fun xy : ZMod p.val × ZMod p.val =>
      xy.2^2 = xy.1^3 - xy.1)).card
    (a : ℂ) = -(jacobiSum χ (((quadraticChar (ZMod p.val)).ringHomComp (Int.castRingHom ℂ))) + jacobiSum (χ^3) (((quadraticChar (ZMod p.val)).ringHomComp (Int.castRingHom ℂ)))) := by
  let F := ZMod p.val
  have hp2 : p.val ≠ 2 := by omega
  have hc : ringChar (ZMod p.val) ≠ 2 := by simpa only [ZMod.ringChar_zmod_n] using hp2
  have hn : quadraticChar (ZMod p.val) (-1) = 1 := by
    simpa only [legendreSym, Int.cast_neg, Int.cast_one] using
      (legendreSym.at_neg_one hp2).trans (ZMod.χ₄_nat_one_mod_four hp)
  have hφ (x : ZMod p.val) : ((quadraticChar (ZMod p.val)).ringHomComp (Int.castRingHom ℂ)) x = χ x ^ 2 := by
    rw [← hχ, MulChar.pow_apply' _ (by decide : 2 ≠ 0)]
  have hf (x : ZMod p.val) : (quadraticChar (ZMod p.val) (x^3 - x) : ℂ) =
      χ (x^2) * ((quadraticChar (ZMod p.val)).ringHomComp (Int.castRingHom ℂ)) (1-x^2) := by
    rw [show x^3 - x = (-1) * x * (1-x^2) by ring, map_mul, map_mul, hn, one_mul, Int.cast_mul,
      ← phi_apply, ← phi_apply, hφ x, map_pow]
  have ht := CongruentTraceAux.trace_eq_neg_sum 1 p hp2
  simp only [Nat.cast_one, one_pow, one_mul] at ht
  dsimp only
  rw [ht, Int.cast_neg, Int.cast_sum]
  simp_rw [hf]
  rw [square_grouping hc (fun x => χ x * ((quadraticChar (ZMod p.val)).ringHomComp (Int.castRingHom ℂ)) (1-x))]
  congr 1
  rw [jacobiSum, jacobiSum, ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  rw [hφ y, MulChar.pow_apply' _ (by decide : 3 ≠ 0)]
  ring

open GaussianInt in
lemma jacobi_is_gaussian {χ : MulChar F ℂ} (hχ : χ ^ 4 = 1) :
    ∃ g : GaussianInt, (g : ℂ) = jacobiSum χ (((quadraticChar F).ringHomComp (Int.castRingHom ℂ))) := by
  have hφ : (((quadraticChar F).ringHomComp (Int.castRingHom ℂ))) ^ 4 = 1 := by
    rw [show 4 = 2 * 2 by decide, pow_mul, phi_square, one_pow]
  have hm := jacobiSum_mem_algebraAdjoin_of_pow_eq_one hχ hφ Complex.isPrimitiveRoot_I
  let e := GaussianInt.toComplex.toIntAlgHom
  have H : Algebra.adjoin ℤ ({Complex.I} : Set ℂ) ≤ e.range := by
    apply Algebra.adjoin_le
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    refine ⟨⟨0, 1⟩, ?_⟩
    change ((⟨0, 1⟩ : GaussianInt) : ℂ) = Complex.I
    simp [GaussianInt.toComplex_def']
  exact H hm

omit [DecidableEq F] in
lemma conj_jacobi (χ ψ : MulChar F ℂ) :
    conj (jacobiSum χ ψ) = jacobiSum χ⁻¹ ψ⁻¹ := by
  unfold jacobiSum
  rw [map_sum]
  apply sum_congr rfl
  intro x _
  rw [map_mul]
  exact congrArg₂ (· * ·) (χ.star_apply' _) (ψ.star_apply' _)

theorem split_trace_norm (p : Nat.Primes) [Fact p.val.Prime] (hp : p.val % 4 = 1) :
    let t : ℤ := (p.val : ℤ) - (univ.filter (fun xy : ZMod p.val × ZMod p.val =>
      xy.2^2 = xy.1^3 - xy.1)).card
    ∃ a b : ℤ, t = 2 * a ∧ a^2 + b^2 = p.val := by
  dsimp only
  obtain ⟨χ, ho, hχ⟩ := quartic_exists p.val hp
  let ψ := ((quadraticChar (ZMod p.val)).ringHomComp (Int.castRingHom ℂ))
  have h4 : χ ^ 4 = 1 := ho ▸ pow_orderOf_eq_one χ
  have h3 : χ ^ 3 = χ⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    exact h4
  have hψ : ψ⁻¹ = ψ := by
    symm; apply eq_inv_of_mul_eq_one_left
    rw [← pow_two]; exact phi_square
  have hne {k : ℕ} (hk : ¬ 4 ∣ k) : χ ^ k ≠ 1 := by
    intro h
    exact hk (ho ▸ orderOf_dvd_of_pow_eq_one h)
  have hc : ringChar ℂ ≠ ringChar (ZMod p.val) := by
    rw [ringChar.eq_zero, ZMod.ringChar_zmod_n]
    exact p.property.ne_zero.symm
  have hn := jacobiSum_mul_jacobiSum_inv (F' := ℂ) hc
    (χ := χ) (φ := ψ) (by simpa using hne (k := 1) (by decide))
    (by simpa only [ψ, ← hχ] using hne (k := 2) (by decide))
    (by change χ * ((quadraticChar (ZMod p.val)).ringHomComp (Int.castRingHom ℂ)) ≠ 1; rw [← hχ, ← pow_succ']; exact hne (by decide))
  rw [← conj_jacobi, ZMod.card] at hn
  have ht := trace_jacobi p hp χ hχ
  change _ = -(jacobiSum χ ψ + jacobiSum (χ^3) ψ) at ht
  have hh : jacobiSum χ⁻¹ ψ = conj (jacobiSum χ ψ) := by rw [conj_jacobi, hψ]
  rw [h3, hh] at ht
  obtain ⟨g, hg⟩ := jacobi_is_gaussian h4
  change (g : ℂ) = jacobiSum χ ψ at hg
  rw [← hg, GaussianInt.toComplex_def₂] at hn ht
  refine ⟨-g.re, g.im, ?_, ?_⟩
  · have ht' := congrArg Complex.re ht
    simp only [Complex.intCast_re, Complex.neg_re, Complex.add_re, Complex.conj_re] at ht'
    norm_cast at ht'
    rw [Int.subNatNat_eq_coe] at ht'
    linarith
  · have hn' := congrArg Complex.re hn
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.natCast_re] at hn'
    norm_cast at hn'
    nlinarith

end TunnellSplit

/- The Frobenius trace of every congruent-number twist vanishes at primes 3 modulo 4. -/

namespace TunnellInert

open Finset Polynomial

theorem inert_trace_zero (n : ℕ) (p : Nat.Primes) (hp : p.val % 4 = 3) :
    letI : NeZero p.val := ⟨p.property.ne_zero⟩
    (p.val : ℤ) - (Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
      xy.2^2 = xy.1^3 - (n : ZMod p.val)^2 * xy.1)).card = 0 := by
  let : Fact p.val.Prime := ⟨p.property⟩
  have hp' : p.val ≠ 2 := by omega
  let f (x : ZMod p.val) := quadraticChar (ZMod p.val) (x^3 - (n : ZMod p.val)^2*x)
  have hchi : quadraticChar (ZMod p.val) (-1) = -1 := by
    simpa only [legendreSym, Int.cast_neg, Int.cast_one] using
      ((legendreSym.at_neg_one hp').trans (ZMod.χ₄_nat_three_mod_four hp))
  have hf (x : ZMod p.val) : f (-x) = - f x := by
    dsimp only [f]
    rw [show (-x)^3-(n : ZMod p.val)^2 * (-x) = (-1)*(x^3-(n : ZMod p.val)^2*x) by ring,
      map_mul, hchi, neg_one_mul]
  have hsum := Equiv.sum_comp (Equiv.neg (ZMod p.val)) f
  change (∑ x : ZMod p.val, f (-x)) = ∑ x : ZMod p.val, f x at hsum
  simp_rw [hf, Finset.sum_neg_distrib] at hsum
  have ht := CongruentTraceAux.trace_eq_neg_sum n p hp'
  change _ = - ∑ x : ZMod p.val, f x at ht
  omega

end TunnellInert

/- Identification of the coefficient of the Gaussian Hecke theta series at every odd prime. -/

namespace TunnellSplitMass

open Finset TunnellGaussian

lemma trace_primary {a b : ℤ} (h : (8 : ℤ) ∣ a^2 + b^2 + 1 - 2*a) :
    ((⟨2,2⟩ : GaussianInt) ∣ (⟨a,b⟩ : GaussianInt) - 1) := by
  rw [primary_iff]
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr h
  push_cast at hh
  have finite_check : ∀ x y : ZMod 8, x^2 + y^2 + 1 - 2*x = 0 →
      y.val % 2 = 0 ∧ (x.val + y.val) % 4 = 1 := by decide
  obtain ⟨he,hr⟩ := finite_check _ _ hh
  have ha := ZMod.val_intCast (n := 8) a
  have hb := ZMod.val_intCast (n := 8) b
  change b%2 = 0 ∧ (a+b)%4 = 1
  omega

lemma primary_trace_exists (p : Nat.Primes) [Fact p.val.Prime] (hp : p.val % 4 = 1) :
    ∃ z ∈ (shell_finite p.val).toFinset,
      (p.val : ℤ) - (univ.filter (fun xy : ZMod p.val × ZMod p.val =>
        xy.2^2 = xy.1^3 - xy.1)).card = 2 * z.re := by
  obtain ⟨a,b,ht,hn⟩ := TunnellSplit.split_trace_norm p hp
  have hd := TunnellPeriodCoates.eight_dvd_points_base p.val hp
  have h : (8 : ℤ) ∣ a^2 + b^2 + 1 - 2*a := by
    obtain ⟨k,hk⟩ := hd
    refine ⟨k, ?_⟩
    rw [hn, ← ht]
    omega
  have hz : (⟨a,b⟩ : GaussianInt).norm = p.val := by rw [norm_sq]; exact hn
  exact ⟨⟨a,b⟩, mem_shell.mpr ⟨trace_primary h, by simp [hz]⟩, ht⟩

theorem trace_mass_split (p : Nat.Primes) [Fact p.val.Prime] (hp : p.val % 4 = 1) :
    ((∑ z ∈ (shell_finite p.val).toFinset, z)).re = (p.val : ℤ) - (univ.filter (fun xy : ZMod p.val × ZMod p.val =>
      xy.2^2 = xy.1^3 - xy.1)).card := by
  classical
  obtain ⟨z,hz,ht⟩ := primary_trace_exists p hp
  rw [shell_split_prime p.property hz, sum_pair (distinct_star_of_prime p.property (mem_shell.mp hz).2), ht]
  change z.re + z.re = 2 * z.re
  ring

lemma shell_mod_four {n : ℕ} (hn : n % 4 = 3) : (shell_finite n).toFinset = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  have hh := GaussianInt.abs_natCast_norm z
  rw [(mem_shell.mp hz).2, norm_sq] at hh
  have h : ((n : ℕ) : ZMod 4) = 3 := by
    apply ZMod.val_injective 4
    rw [ZMod.val_natCast, hn]
    decide
  have hx := congrArg (fun k : ℤ => (k : ZMod 4)) hh
  push_cast at hx
  rw [h] at hx
  have no_three : ∀ a b : ZMod 4, (3 : ZMod 4) ≠ a^2 + b^2 := by decide
  exact no_three _ _ hx

theorem trace_mass_odd (p : Nat.Primes) (hp : p.val ≠ 2) :
    letI : NeZero p.val := ⟨p.property.ne_zero⟩
    ((∑ z ∈ (shell_finite p.val).toFinset, z)).re = (p.val : ℤ) - (univ.filter (fun xy : ZMod p.val × ZMod p.val =>
      xy.2^2 = xy.1^3 - xy.1)).card := by
  let : Fact p.val.Prime := ⟨p.property⟩
  have ho := p.property.odd_of_ne_two hp
  rcases (show p.val % 4 = 1 ∨ p.val % 4 = 3 by obtain ⟨k,hk⟩ := ho; omega) with h|h
  · exact trace_mass_split p h
  · have ht := TunnellInert.inert_trace_zero 1 p h
    simp only [Nat.cast_one, one_pow, one_mul] at ht
    simp [shell_mod_four h, ht]

end TunnellSplitMass

namespace TunnellGaussian

open Finset

lemma mass_one : (∑ z ∈ (shell_finite 1).toFinset, z) = 1 := by
  have e : (shell_finite 1).toFinset = {1} := by
    ext z
    rw [mem_shell,mem_singleton]
    constructor
    · rintro ⟨hz,hn⟩
      exact primary_unit_eq_one hz (Zsqrtd.norm_eq_one_iff.mp hn)
    · rintro rfl
      exact ⟨(primary_iff _).mpr (by decide),by simp⟩
  simp [e]
lemma mass_re_ne_zero_mod_four {m : ℕ} (hm : ((∑ z ∈ (shell_finite m).toFinset, z)).re ≠ 0) : m % 4 = 1 := by
  have hne : ((shell_finite m).toFinset).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hm
  obtain ⟨z, hz⟩ := hne
  obtain ⟨hprim, hnorm⟩ := mem_shell.mp hz
  have hpr := (primary_iff z).mp hprim
  have hn : z.norm = z.re ^ 2 + z.im ^ 2 := by simp [Zsqrtd.norm_def]; ring
  have hnonneg : 0 ≤ z.norm := by rw [hn]; positivity
  have hm_eq : (m : ℤ) = z.re ^ 2 + z.im ^ 2 := by
    rw [← hnorm, Int.natAbs_of_nonneg hnonneg, hn]
  have hre : z.re % 4 = 1 ∨ z.re % 4 = 3 := by omega
  have him : z.im % 4 = 0 ∨ z.im % 4 = 2 := by omega
  have hsq_re : z.re ^ 2 % 4 = 1 := by
    rcases hre with h | h
    · have : z.re = 4 * (z.re / 4) + 1 := by omega
      rw [this]; ring_nf; omega
    · have : z.re = 4 * (z.re / 4) + 3 := by omega
      rw [this]; ring_nf; omega
  have hsq_im : z.im ^ 2 % 4 = 0 := by
    rcases him with h | h
    · have : z.im = 4 * (z.im / 4) := by omega
      rw [this]; ring_nf; omega
    · have : z.im = 4 * (z.im / 4) + 2 := by omega
      rw [this]; ring_nf; omega
  omega

end TunnellGaussian

namespace TunnellEtaLattice

open Finset TunnellGaussian

set_option maxHeartbeats 1200000 in
/-- Parametrize the primary Gaussian integers of norm n by an odd real
part of absolute value 2k+1 and an even imaginary part 2j. -/
theorem lattice_mass (n : ℕ) :
    (∑ z ∈ (shell_finite n).toFinset, z).re =
    ∑ k ∈ range (n+1), ∑ j ∈ Icc (-(n:ℤ)) (n:ℤ),
      if (2*k+1)^2 + 4*j.natAbs^2 = n then
        (((k:ℤ)+j).negOnePow : ℤ) * (2*k+1) else 0 := by
  let weight (k : ℕ) (j : ℤ) : ℤ := (Int.negOnePow ((k:ℤ)+j) : ℤ) * (2*(k:ℤ)+1)

  let encode (k : ℕ) (j : ℤ) : GaussianInt := ⟨weight k j, 2*j⟩

  have weight_cases (k : ℕ) (j : ℤ) :
      (weight k j = 2*(k:ℤ)+1 ∧ ((k:ℤ)+j)%2=0) ∨
      (weight k j = -(2*(k:ℤ)+1) ∧ ((k:ℤ)+j)%2=1) := by
    rcases Int.even_or_odd ((k:ℤ)+j) with h|h
    · left; unfold weight; rw [Int.negOnePow_even _ h]; simp only [Units.val_one,one_mul,true_and]
      obtain ⟨v,hv⟩ := h; omega
    · right; unfold weight; rw [Int.negOnePow_odd _ h]; simp only [Units.val_one,one_mul,Units.val_neg,neg_mul,true_and]
      obtain ⟨v,hv⟩ := h; omega

  have primary_encode (k : ℕ) (j : ℤ) : ((⟨2,2⟩ : GaussianInt) ∣ (encode k j) - 1) := by
    rw [primary_iff]
    change (2*j)%2=0 ∧ (weight k j+2*j)%4=1
    rcases weight_cases k j with ⟨h,he⟩|⟨h,he⟩ <;> omega

  have norm_encode (k : ℕ) (j : ℤ) :
      (encode k j).norm = (2*(k:ℤ)+1)^2 + 4*j^2 := by
    rw [norm_sq]
    change (weight k j)^2+(2*j)^2 = _
    rcases weight_cases k j with ⟨h,-⟩|⟨h,-⟩ <;> rw [h] <;> ring

  have abs_encode (k : ℕ) (j : ℤ) : (encode k j).re.natAbs = 2*k+1 := by
    change (weight k j).natAbs = _
    have hc : 2*(k:ℤ)+1 = ((2*k+1:ℕ):ℤ) := by push_cast; ring
    rcases weight_cases k j with ⟨h,-⟩|⟨h,-⟩ <;> rw [h,hc] <;> simp only [Int.natAbs_neg, Int.natAbs_natCast]

  have encode_injective {k l : ℕ} {j h : ℤ} (e : encode k j = encode l h) : k=l ∧ j=h := by
    have a := congrArg (fun z : GaussianInt => z.re.natAbs) e
    simp only [abs_encode] at a
    have b := congrArg Zsqrtd.im e
    change 2*j=2*h at b
    omega

  have encode_surjective {z : GaussianInt} (hz : ((⟨2,2⟩ : GaussianInt) ∣ z - 1)) :
      ∃ k : ℕ, ∃ j : ℤ, encode k j = z := by
    obtain ⟨hi,hr⟩ := (primary_iff _).mp hz
    let k := z.re.natAbs/2
    let j := z.im/2
    have hj : 2*j = z.im := by dsimp [j]; omega
    have habs : z.re = (z.re.natAbs : ℤ) ∨ z.re = -(z.re.natAbs : ℤ) := Int.natAbs_eq z.re
    have hk : z.re.natAbs = 2*k+1 := by dsimp [k]; omega
    refine ⟨k,j, ?_⟩
    have hp := (primary_iff _).mp (primary_encode k j)
    change _ ∧ (weight k j + 2*j)%4=1 at hp
    ext
    · change weight k j = z.re
      rcases weight_cases k j with ⟨he,-⟩|⟨he,-⟩ <;> omega
    · exact hj

  let indices (n : ℕ) : Finset (ℕ × ℤ) :=
    ((range (n+1)) ×ˢ (Icc (-(n:ℤ)) (n:ℤ))).filter (fun kj =>
      (2*(kj.1:ℤ)+1)^2+4*kj.2^2 = n)

  have indices_iff (n k : ℕ) (j : ℤ) :
      (k,j) ∈ indices n ↔ (2*(k:ℤ)+1)^2+4*j^2 = n := by
    simp only [indices,mem_filter,mem_product,mem_range,mem_Icc]
    refine ⟨And.right, fun h => ⟨⟨?_,?_,?_⟩,h⟩⟩
    · have hk : (k:ℤ) ≤ n := by nlinarith [sq_nonneg (k:ℤ),sq_nonneg j]
      omega
    · nlinarith [sq_nonneg (2*(k:ℤ)+1),sq_nonneg (2*j+1)]
    · nlinarith [sq_nonneg (2*(k:ℤ)+1),sq_nonneg (2*j-1)]

  have mass_eq_lattice (n : ℕ) :
      (∑ z ∈ (shell_finite n).toFinset, z).re = ∑ kj ∈ indices n, weight kj.1 kj.2 := by
    let re : GaussianInt →+ ℤ := { toFun := Zsqrtd.re, map_zero' := rfl, map_add' := fun _ _ => rfl }
    change re (∑ z ∈ (shell_finite n).toFinset, z) = _
    rw [map_sum]
    symm
    apply sum_bij (fun kj _ => encode kj.1 kj.2)
    · rintro ⟨k,j⟩ h
      have hn := (indices_iff _ _ _).mp h
      exact mem_shell.mpr ⟨primary_encode k j, by simp [norm_encode,hn]⟩
    · rintro ⟨k,j⟩ _ ⟨l,h⟩ _ e
      exact Prod.ext (encode_injective e).1 (encode_injective e).2
    · intro z h
      obtain ⟨hz,hn⟩ := mem_shell.mp h
      obtain ⟨k,j,e⟩ := encode_surjective hz
      have h := GaussianInt.abs_natCast_norm z
      rw [hn, ← e, norm_encode] at h
      exact ⟨(k,j),(indices_iff _ _ _).mpr h.symm,e⟩
    · intro _ _; rfl
  rw [mass_eq_lattice]
  symm
  unfold indices
  rw [sum_filter,sum_product]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro j _
  have hsq : ((j.natAbs : ℤ)^2) = j^2 := by
    rcases Int.natAbs_eq j with h|h <;> nlinarith [congrArg (fun x : ℤ => x^2) h]
  have hiff : (2*k+1)^2+4*j.natAbs^2 = n ↔ (2*(k:ℤ)+1)^2+4*j^2 = n := by
    rw [← hsq]
    exact_mod_cast Iff.rfl
  simp only [hiff,weight]

end TunnellEtaLattice

namespace TunnellJacobi

open Polynomial Finset

set_option maxHeartbeats 1600000 in
/-- The q-binomial theorem together with the stability properties needed
when working modulo powers of X. The recursion is uniform over rings. -/
theorem qbinomial :
  ∃ choose : ∀ {R : Type} [CommRing R], R → ℕ → ℕ → R,
  let fac {R : Type} [CommRing R] (q : R) (n : ℕ) : R := ∏ i ∈ range n, (1-q^(i+1))
  (∀ {R : Type} [CommRing R] (q : R) (n k : ℕ), k ≤ n →
    choose q n k * fac q k * fac q (n-k) = fac q n) ∧
  (∀ {R : Type} [CommRing R] (q : R) (n : ℕ),
    (∏ j ∈ range n, (1 + C (q^j)*X)) =
      ∑ k ∈ range (n+1), C (q^(k.choose 2)*choose q n k) * X^k) ∧
  (∀ {R : Type} [CommRing R] (q : R) {d : ℕ}, q^(d+1) = 0 →
    ∀ {n : ℕ}, d ≤ n → fac q n = fac q d) ∧
  (∀ {R : Type} [CommRing R] (q : R) {d : ℕ}, q^(d+1) = 0 →
    ∀ n k : ℕ, k ≤ n → d ≤ k → d ≤ n-k → choose q n k * fac q d = 1) ∧
  (∀ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (q : R) (n k : ℕ),
    f (choose q n k) = choose (f q) n k) ∧
  (∀ {R : Type} [CommRing R] (q t : R) (n : ℕ),
    (∏ j ∈ range n, (1 + q^j*t)) =
      ∑ k ∈ range (n+1), (q^(k.choose 2)*choose q n k)*t^k) := by
  let choose {R : Type} [CommRing R] (q : R) (n : ℕ) : ℕ → R :=
    Nat.rec (motive := fun _ => ℕ → R)
      (fun k => Nat.casesOn k 1 (fun _ => 0))
      (fun i row k => Nat.casesOn k 1 (fun j => row (j+1) + q^(i-j)*row j)) n
  have choose_nil {R : Type} [CommRing R] (q : R) (k : ℕ) : choose q 0 (k+1) = 0 := rfl
  have choose_step {R : Type} [CommRing R] (q : R) (n k : ℕ) :
      choose q (n+1) (k+1) = choose q n (k+1) + q^(n-k)*choose q n k := rfl
  let fac {R : Type} [CommRing R] (q : R) (n : ℕ) : R := ∏ i ∈ range n, (1-q^(i+1))

  have choose_zero {R : Type} [CommRing R] (q : R) (n : ℕ) : choose q n 0 = 1 := by cases n <;> rfl

  have choose_above {R : Type} [CommRing R] (q : R) {n k : ℕ} (h : n < k) : choose q n k = 0 := by
    induction n generalizing k with
    | zero => cases k <;> first | rfl | omega
    | succ n ih =>
      obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [choose_step, ih (by omega), ih (by omega), mul_zero, add_zero]

  have choose_self {R : Type} [CommRing R] (q : R) (n : ℕ) : choose q n n = 1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [choose_step, choose_above _ (by omega), Nat.sub_self, pow_zero, one_mul, ih, zero_add]

  have fac_succ {R : Type} [CommRing R] (q : R) (n : ℕ) : fac q (n+1) = fac q n * (1-q^(n+1)) := prod_range_succ ..

  have factorial_formula {R : Type} [CommRing R] (q : R) (n k : ℕ) (hk : k ≤ n) :
      choose q n k * fac q k * fac q (n-k) = fac q n := by
    induction n generalizing k with
    | zero =>
      obtain rfl : k=0 := Nat.eq_zero_of_le_zero hk
      simp [choose_zero,fac]
    | succ n ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp [choose_zero,fac]
      obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
      by_cases h : l=n
      · subst l; simp [choose_self,fac]
      have hl : l+1 ≤ n := by omega
      have ha := ih (l+1) hl
      have hb := ih l (by omega)
      have step : n - l = n - (l+1) + 1 := by omega
      have ep : n-l + (l+1) = n+1 := by omega
      rw [choose_step, Nat.succ_sub_succ_eq_sub]
      calc
        _ = (choose q n (l+1)*fac q (l+1)*fac q (n-(l+1))) * (1-q^(n-l)) +
            q^(n-l) * (choose q n l*fac q l*fac q (n-l)) * (1-q^(l+1)) := by
            have hfac : fac q (n-l) = fac q (n-(l+1))*(1-q^(n-l)) := by
              simpa only [← step] using fac_succ q (n-(l+1))
            rw [hfac,fac_succ q l]
            ring
        _ = _ := by rw [ha,hb,fac_succ,← ep,pow_add]; ring

  let product {R : Type} [CommRing R] (q : R) (n : ℕ) : R[X] :=
    ∏ i ∈ range n, (1 + C (q^i) * X)

  have product_coeff {R : Type} [CommRing R] (q : R) (n k : ℕ) :
      (product q n).coeff k = q^(k.choose 2)*choose q n k := by
    induction n generalizing k with
    | zero =>
      cases k <;> simp [product,choose_zero,choose_nil,Polynomial.coeff_one]
    | succ n ih =>
      have e : product q (n+1) = product q n + C (q^n)*(product q n*X) := by
        unfold product; rw [prod_range_succ]
        change product q n*(1+C (q^n)*X) = _
        ring
      rw [e,coeff_add,coeff_C_mul]
      cases k with
      | zero => simp [choose_zero,ih]
      | succ k =>
        rw [Polynomial.coeff_mul_X,ih,ih,choose_step]
        by_cases h : k ≤ n
        · have htri : (k+1).choose 2 = k.choose 2 + k := by rw [Nat.choose_succ_succ]; simp [add_comm]
          have hexp : n + k.choose 2 = (k+1).choose 2 + (n-k) := by omega
          rw [mul_add]
          congr 1
          rw [← mul_assoc,← pow_add,hexp,pow_add,mul_assoc]
        · rw [choose_above _ (by omega : n < k)]
          simp

  have expansion {R : Type} [CommRing R] (q : R) (n : ℕ) :
      (∏ j ∈ range n, (1 + C (q^j)*X)) =
        ∑ k ∈ range (n+1), C (q^(k.choose 2)*choose q n k) * X^k := by
    ext k
    change (product q n).coeff k = _
    rw [product_coeff, finsetSum_coeff]
    simp only [coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero]
    by_cases hk : k < n+1
    · simp [hk]
    · simp [hk, choose_above q (show n < k by omega)]

  have fac_unit {R : Type} [CommRing R] (q : R) (hq : IsNilpotent q) (n : ℕ) : IsUnit (fac q n) := by
    induction n with
    | zero => simp [fac]
    | succ n ih =>
      rw [fac_succ]
      exact ih.mul ((hq.pow_of_pos (by omega : n+1 ≠ 0)).isUnit_one_sub)

  have fac_stable {R : Type} [CommRing R] (q : R) {d : ℕ} (hq : q^(d+1) = 0) {n : ℕ} (hn : d ≤ n) :
      fac q n = fac q d := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc,fac_succ,show d+k+1 = d+1+k by omega,pow_add,hq,zero_mul,
        sub_zero,mul_one,ih (by omega)]

  have choose_stable {R : Type} [CommRing R] (q : R) {d : ℕ} (hq : q^(d+1) = 0) (n k : ℕ)
      (hk : k ≤ n) (hd : d ≤ k) (ht : d ≤ n-k) : choose q n k * fac q d = 1 := by
    apply (fac_unit q ⟨_,hq⟩ d).mul_left_injective
    have h := factorial_formula q n k hk
    rw [fac_stable q hq hd,fac_stable q hq ht,fac_stable q hq (hd.trans hk)] at h
    simpa only [one_mul] using h

  have map_choose {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (q : R) (n k : ℕ) :
      f (choose q n k) = choose (f q) n k := by
    induction n generalizing k with
    | zero => cases k <;> simp [choose_zero,choose_nil]
    | succ n ih => cases k <;> simp [choose_zero,choose_step,ih]

  have expansion_eval {R : Type} [CommRing R] (q t : R) (n : ℕ) :
      (∏ j ∈ range n, (1 + q^j*t)) =
        ∑ k ∈ range (n+1), (q^(k.choose 2)*choose q n k)*t^k := by
    have h := congrArg (Polynomial.evalRingHom t) (expansion q n)
    simpa only [map_prod,map_sum,map_add,map_one,map_mul,map_pow,coe_evalRingHom,eval_C,eval_X] using h

  exact ⟨@choose, @factorial_formula, @expansion, @fac_stable, @choose_stable,
    @map_choose, @expansion_eval⟩

end TunnellJacobi

namespace TunnellJacobi

open Finset
variable {K : Type*} [Field K]

private lemma normalizer (t : K) (N : ℕ) :
    ∏ i ∈ range N, (-t^(2*i+1)) = (-1 : K)^N * t^(N^2) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih, show (n+1)^2 = n^2 + (2*n+1) by ring, pow_add, pow_succ (-1 : K)]
    ring

private lemma product_side (t : K) (ht : t ≠ 0) (N : ℕ) :
    ((-1 : K)^N * t^(N^2)) *
        (∏ j ∈ range (2*N), (1+(t^2)^j * (-t^(1-2*(N:ℤ))))) =
      ∏ i ∈ range N, (1-t^(2*i+1))^2 := by
  let F (j : ℕ) := 1 - t^(2*(j:ℤ)+1-2*(N:ℤ))
  have he (j : ℕ) : 1+(t^2)^j*(-t^(1-2*(N:ℤ))) = F j := by
    dsimp [F]
    rw [← pow_mul, ← zpow_natCast t (2*j), mul_neg, ← zpow_add₀ ht, ← sub_eq_add_neg]
    congr 2
    push_cast
    ring
  have hs : (∏ j ∈ range (2*N), F j) =
      (∏ j ∈ range N, F (N-1-j)) * ∏ j ∈ range N, F (N+j) := by
    rw [Finset.prod_range_reflect, ←prod_range_add, two_mul]
  simp only [he]
  rw [hs, ←normalizer, ←mul_assoc, ←prod_mul_distrib, ←prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have hneg : (2*((N-1-i:ℕ):ℤ)+1-2*(N:ℤ)) = -((2*i+1:ℕ):ℤ) := by omega
  have hpos : (2*((N+i:ℕ):ℤ)+1-2*(N:ℤ)) = ((2*i+1:ℕ):ℤ) := by omega
  dsimp only [F]
  rw [hneg, hpos, zpow_neg, zpow_natCast]
  field_simp
  ring

private lemma triangular (k : ℕ) : 2*k.choose 2 + k = k^2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

private lemma power_side (t : K) (ht : t ≠ 0) (N k : ℕ) :
    t^(N^2) * (t^2)^k.choose 2 * (t^(1-2*(N:ℤ)))^k
      = t^(((k:ℤ)-(N:ℤ)).natAbs^2) := by
  rw [← pow_mul, ← zpow_natCast t (N^2), ← zpow_natCast t (2*k.choose 2),
      ← zpow_natCast (t^(1-2*(N:ℤ))) k, ← zpow_mul, ← zpow_add₀ ht, ← zpow_add₀ ht,
      ← zpow_natCast t (((k:ℤ)-(N:ℤ)).natAbs^2)]
  congr 1
  push_cast
  rw [sq_abs]
  have h : (2:ℤ)*(k.choose 2:ℕ) + (k:ℤ) = (k:ℤ)^2 := by exact_mod_cast triangular k
  linarith only [h]

open Polynomial

/-- The centered finite product identity, first in a field and then by specialization. -/
theorem balanced (choose : ∀ {R : Type} [CommRing R], R → ℕ → ℕ → R)
    (expansion_eval : ∀ {R : Type} [CommRing R] (q t : R) (n : ℕ),
    (∏ j ∈ range n, (1 + q^j*t)) =
      ∑ k ∈ range (n+1), (q^(k.choose 2)*choose q n k)*t^k)
    (map_choose : ∀ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (q : R) (n k : ℕ),
    f (choose q n k) = choose (f q) n k) :
    ∀ {R : Type} [CommRing R] (t : R) (N : ℕ),
    (∏ i ∈ range N, (1-t^(2*i+1))^2) =
    ∑ k ∈ range (2*N+1), ((Int.negOnePow ((k:ℤ)-(N:ℤ)) : ℤ) : R) *
      t ^ (((k:ℤ)-(N:ℤ)).natAbs^2) * choose (t^2) (2*N) k := by
  have balanced_field {K : Type} [Field K] (t : K) (ht : t ≠ 0) (N : ℕ) :
      (∏ i ∈ range N, (1-t^(2*i+1))^2) =
      ∑ k ∈ range (2*N+1), ((Int.negOnePow ((k:ℤ)-(N:ℤ)) : ℤ) : K) *
          t ^ (((k:ℤ)-(N:ℤ)).natAbs ^ 2) * choose (t^2) (2*N) k := by
    rw [←product_side t ht N, expansion_eval, Finset.mul_sum]
    apply sum_congr rfl
    intro k hk
    have hs : ((Int.negOnePow ((k:ℤ)-(N:ℤ)) : ℤ) : K) =
        (-1:K)^k * (-1:K)^N := by
      rw [Int.negOnePow_sub, Units.val_mul, Int.cast_mul, Int.cast_negOnePow_natCast,
        Int.cast_negOnePow_natCast]
    rw [hs, ← power_side t ht, neg_eq_neg_one_mul (t^(1-2*(N:ℤ))), mul_pow]
    ring
  intro R _ t N
  let x : ℤ[X] := X
  let f := algebraMap ℤ[X] (FractionRing ℤ[X])
  have hf : Function.Injective f := IsFractionRing.injective _ _
  have hx : f x ≠ 0 := by
    rw [← map_zero f]
    exact fun h ↦ Polynomial.X_ne_zero (hf h)
  have hpoly : (∏ i ∈ range N, (1-x^(2*i+1))^2) =
      ∑ k ∈ range (2*N+1), ((Int.negOnePow ((k:ℤ)-(N:ℤ)) : ℤ) : ℤ[X]) *
        x ^ (((k:ℤ)-(N:ℤ)).natAbs^2) * choose (x^2) (2*N) k := by
    apply hf
    simpa only [map_prod, map_sum, map_pow, map_sub, map_one, map_mul, map_intCast,
      map_choose] using balanced_field (f x) hx N
  let g := Polynomial.eval₂RingHom (Int.castRingHom R) t
  have hxt : g x = t := by simp [g,x]
  simpa only [map_prod, map_sum, map_pow, map_sub, map_one, map_mul, map_intCast,
    map_choose,hxt] using congrArg g hpoly

end TunnellJacobi

namespace TunnellJacobi

open Finset Polynomial
open LaurentPolynomial hiding C

lemma derivative_monom {S : Type*} [CommRing S] (t a : S) (k : ℕ) :
    t * (derivative (C a * X^k)).eval t = (k:S)*a*t^k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [derivative_C_mul, derivative_X_pow_succ]
    simp only [eval_mul,eval_C,eval_pow,eval_X,pow_succ,Nat.cast_succ]
    ring

lemma double_choose (m : ℕ) : 2*(m.choose 2 : ℤ) = (m:ℤ)*(m-1:ℤ) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    nlinarith

set_option maxHeartbeats 2500000 in
/-- Differentiate the finite q-binomial identity at a root in the Laurent
polynomials, pair opposite terms, then specialize the resulting identity. -/
theorem cubic (choose : ∀ {R : Type} [CommRing R], R → ℕ → ℕ → R) :
    let fac {R : Type} [CommRing R] (q : R) (n : ℕ) : R := ∏ i ∈ range n, (1-q^(i+1))
    (∀ {R : Type} [CommRing R] (q : R) (n k : ℕ), k ≤ n →
    choose q n k * fac q k * fac q (n-k) = fac q n) →
    (∀ {R : Type} [CommRing R] (q : R) (n : ℕ),
    (∏ j ∈ range n, (1 + C (q^j)*X)) =
      ∑ k ∈ range (n+1), C (q^(k.choose 2)*choose q n k) * X^k) →
    (∀ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (q : R) (n k : ℕ),
    f (choose q n k) = choose (f q) n k) →
    ∀ {R : Type} [CommRing R] (q : R) (N : ℕ),
    fac q N ^ 2 = ∑ k ∈ range (N+1), (-1)^k * (2*k+1:R) *
      q^((k+1).choose 2) * choose q (2*N+1) (N+1+k) := by
  intro fac factorial_formula expansion map_choose
  have fac_succ {R : Type} [CommRing R] (q : R) (n : ℕ) :
      fac q (n+1) = fac q n * (1-q^(n+1)) := prod_range_succ ..
  let q : LaurentPolynomial ℤ := T 1

  have fac_ne (n : ℕ) : fac q n ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj he
    have e : (1 : ℤ[X]) = X^(j+1) := by
      apply Polynomial.toLaurent_injective
      simpa only [map_one,map_pow,toLaurent_X,q] using sub_eq_zero.mp he
    have c := congrArg (fun p : ℤ[X] => p.coeff 0) e
    simp at c

  have choose_symm (m k : ℕ) (hk : k ≤ m) :
      choose q m k = choose q m (m-k) := by
    have a := factorial_formula q m k hk
    have b := factorial_formula q m (m-k) (by omega)
    rw [Nat.sub_sub_self hk, mul_right_comm] at b
    exact mul_right_cancel₀ (fac_ne k) (mul_right_cancel₀ (fac_ne (m-k)) (a.trans b.symm))

  have weighted_expansion (n : ℕ) (t : LaurentPolynomial ℤ) :
      t * ((∏ j ∈ range n, (1 + C (q^j)*X)).derivative.eval t) =
        ∑ k ∈ range (n+1), (k:LaurentPolynomial ℤ)*(q^(k.choose 2)*choose q n k)*t^k := by
    rw [expansion, map_sum, eval_finsetSum, mul_sum]
    exact sum_congr rfl fun k _ => derivative_monom _ _ _

  have reflected_fac (n : ℕ) :
      ∏ i ∈ range n, (1 - (T (-((i:ℤ)+1)) : LaurentPolynomial ℤ)) =
        (-1)^n * T (-((n+1).choose 2 : ℤ)) * fac q n := by
    induction n with
    | zero => simp [fac]
    | succ n ih =>
      rw [prod_range_succ, ih, fac_succ, pow_succ]
      have hp : (1 - (T (-((n:ℤ)+1)) : LaurentPolynomial ℤ)) =
        -T (-((n:ℤ)+1))*(1-q^(n+1)) := by
        simp only [q,T_pow,mul_one,Nat.cast_add,Nat.cast_one,mul_sub,neg_mul,← T_add,neg_add_cancel,T_zero]
        ring
      rw [hp]
      have he : ((n+1+1).choose 2 : ℤ) = ((n+1).choose 2 : ℤ) + (n+1:ℕ) := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add]
        ring
      have ht : (T (-((n+1+1).choose 2:ℤ)) : LaurentPolynomial ℤ) =
          T (-((n+1).choose 2:ℤ)) * T (-((n:ℤ)+1)) := by
        rw [← T_add,he,Nat.cast_add,Nat.cast_one]
        congr 1
        ring
      rw [ht]
      ring

  have weighted_root (n : ℕ) :
      let t : LaurentPolynomial ℤ := -T (-(n:ℤ))
      t * ((∏ j ∈ range (2*n+1), (1 + C (q^j)*X)).derivative.eval t) =
        (-1)^(n+1) * T (-((n+1).choose 2 : ℤ)) * fac q n ^ 2 := by
    dsimp only
    let t : LaurentPolynomial ℤ := -T (-(n:ℤ))
    let f (j : ℕ) : Polynomial (LaurentPolynomial ℤ) := 1+C (q^j)*X
    change t*((∏ j ∈ range (2*n+1), f j).derivative.eval t) = _
    have ev (j : ℕ) : (f j).eval t = 1-T ((j:ℤ)-n) := by
      simp only [f,t,q,eval_add,eval_one,eval_mul,eval_C,eval_X,T_pow,mul_one,mul_neg,← T_add,sub_eq_add_neg]
    have ht : t*q^n = -1 := by
      simp only [t,q,T_pow,mul_one,neg_mul,← T_add,neg_add_cancel,T_zero]
    have center : (f n).eval t = 0 := by simp [ev]
    have dc : (f n).derivative.eval t = q^n := by
      simp only [f, derivative_add, derivative_one, zero_add, derivative_C_mul, derivative_X,
        mul_one, eval_C]
    have left : ∏ j ∈ range n, (f j).eval t =
        (-1)^n*T (-((n+1).choose 2 : ℤ))*fac q n := by
      have hr := prod_range_reflect (fun j => (f j).eval t) n
      rw [← hr]
      convert reflected_fac n using 1
      apply prod_congr rfl
      intro i hi
      rw [ev]
      congr 2
      have := mem_range.mp hi
      omega
    have right : ∏ j ∈ range n, (f (n+1+j)).eval t = fac q n := by
      apply prod_congr rfl
      intro j _
      rw [ev]
      simp [q,T_pow]
      congr 1
      omega
    rw [show 2*n+1=n+1+n by omega, prod_range_add,prod_range_succ,derivative_mul,derivative_mul]
    simp only [eval_add,eval_mul,eval_prod,center,mul_zero,zero_mul,zero_add,add_zero,dc,left,right]
    calc _ = (t*q^n)*((-1)^n*T (-((n+1).choose 2 : ℤ)) * fac q n ^ 2) := by ring
         _ = _ := by rw [ht,pow_succ]; ring

  let weight (n r : ℕ) : LaurentPolynomial ℤ :=
    (-1)^(n+1)*T ((n+1).choose 2 : ℤ) *
      ((r:LaurentPolynomial ℤ)*(q^(r.choose 2)*choose q (2*n+1) r)*(-T (-(n:ℤ)))^r)

  have weight_clean (n r : ℕ) : weight n r =
      (-1)^(n+1+r)*T (((n+1).choose 2 : ℤ) + (r.choose 2:ℤ) - (n:ℤ)*r) *
        (r:LaurentPolynomial ℤ) * choose q (2*n+1) r := by
    simp only [weight,q,neg_pow (T (-(n:ℤ)) : LaurentPolynomial ℤ),T_pow,mul_one,pow_add,sub_eq_add_neg,T_add,
      mul_neg, mul_comm (r:ℤ) (n:ℤ)]
    ring

  have weight_pair (n k : ℕ) (hk : k ≤ n) :
      weight n (n-k) + weight n (n+1+k) =
        (-1)^k*(2*k+1:LaurentPolynomial ℤ)*q^((k+1).choose 2)*choose q (2*n+1) (n+1+k) := by
    have hc := choose_symm (2*n+1) (n-k) (by omega)
    rw [show 2*n+1-(n-k)=n+1+k by omega] at hc
    have hsub : ((n-k:ℕ):ℤ) = (n:ℤ)-k := Nat.cast_sub hk
    have eL : ((n+1).choose 2:ℤ) + ((n-k).choose 2:ℤ) - n*(n-k:ℕ) = ((k+1).choose 2:ℤ) := by
      have a := double_choose (n+1)
      have b := double_choose (n-k)
      have c := double_choose (k+1)
      rw [hsub] at b ⊢
      push_cast at a c
      nlinarith
    have eR : ((n+1).choose 2:ℤ) + ((n+1+k).choose 2:ℤ) - n*(n+1+k:ℕ) = ((k+1).choose 2:ℤ) := by
      have a := double_choose (n+1)
      have b := double_choose (n+1+k)
      have c := double_choose (k+1)
      push_cast at a b c ⊢
      nlinarith
    have sign (a b : ℕ) : (-1:LaurentPolynomial ℤ)^(a+a+b) = (-1)^b := by
      rw [← two_mul, pow_add,pow_mul]
      norm_num
    rw [weight_clean,weight_clean,eL,eR, hc,
      show n+1+(n-k)=(n-k)+(n-k)+(k+1) by omega, sign,
      show n+1+(n+1+k)=(n+1)+(n+1)+k by omega,sign,pow_succ]
    rw [show (q^((k+1).choose 2):LaurentPolynomial ℤ)=T ((k+1).choose 2:ℤ) by simp only [q,T_pow,mul_one]]
    rw [Nat.cast_sub hk]
    push_cast
    ring

  have cubic_laurent (n : ℕ) : fac q n ^ 2 =
      ∑ k ∈ range (n+1), (-1)^k * (2*k+1:LaurentPolynomial ℤ) * q^((k+1).choose 2) *
        choose q (2*n+1) (n+1+k) := by
    have h := (weighted_root n).symm.trans (weighted_expansion (2*n+1) (-T (-(n:ℤ))))
    have h' := congrArg (fun u:LaurentPolynomial ℤ => (-1)^(n+1)*T ((n+1).choose 2:ℤ) * u) h
    rw [mul_sum] at h'
    change _ = ∑ r ∈ range (2*n+1+1), weight n r at h'
    have hunit (a:ℕ) (b:ℤ) : ((-1)^a * T b:LaurentPolynomial ℤ) * ((-1)^a * T (-b)*fac q n^2) = fac q n^2 := by
      calc _ = (-1)^(a+a) * (T b*T (-b)) * fac q n^2 := by rw [pow_add]; ring
           _ = _ := by rw [← two_mul,pow_mul,← T_add,add_neg_cancel,T_zero]; norm_num
    rw [hunit,show 2*n+1+1=(n+1)+(n+1) by omega,sum_range_add] at h'
    rw [h',← sum_range_reflect (weight n) (n+1), ←sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    have hk' := mem_range.mp hk
    simpa only [Nat.add_sub_cancel] using weight_pair n k (by omega)

  intro R _ q N
  have hp : fac (X : ℤ[X]) N ^ 2 = ∑ k ∈ range (N+1), (-1)^k * (2*k+1:ℤ[X]) *
      X^((k+1).choose 2) * choose (X : ℤ[X]) (2*N+1) (N+1+k) := by
    apply Polynomial.toLaurent_injective
    simpa only [fac, map_pow, map_prod, map_sub, map_one, map_sum, map_mul, map_add,
      map_neg, map_ofNat, map_natCast, map_choose, toLaurent_X] using cubic_laurent N
  let g := Polynomial.eval₂RingHom (Int.castRingHom R) q
  have hx : g X = q := by simp [g]
  simpa only [fac, map_pow, map_prod, map_sub, map_one, map_sum, map_mul, map_add,
    map_neg, map_ofNat, map_natCast, map_choose, hx] using congrArg g hp

end TunnellJacobi

namespace TunnellJacobi

open Finset Polynomial

lemma triangle_ge (k : ℕ) : k ≤ (k+1).choose 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.choose_succ_succ,Nat.choose_one_right]; omega

lemma exponent_eq (k : ℕ) : 1+8*(k+1).choose 2 = (2*k+1)^2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

set_option maxHeartbeats 1800000 in
/-- The two Jacobi product identities modulo X^(d+1), with no infinite products. -/
theorem congruences :
    (∀ d : ℕ,
      (X : ℤ[X])^(d+1) ∣
        (∏ t ∈ Icc 1 d, (1-X^(8*t)))^3 -
        ∑ k ∈ range (d+1), C ((-1:ℤ)^k * (2*k+1)) * X^(8*(k+1).choose 2)) ∧
    (∀ d : ℕ,
      (X : ℤ[X])^(d+1) ∣
        (∏ t ∈ Icc 1 d, (1-X^(4*t)))^2 -
        (∑ j ∈ Icc (-(d:ℤ)) (d:ℤ), C (j.negOnePow:ℤ) * X^(4*j.natAbs^2)) *
        ∏ t ∈ Icc 1 d, (1-X^(8*t))) := by
  obtain ⟨choose, factorial_formula, expansion, fac_stable, choose_stable, map_choose,
    expansion_eval⟩ := qbinomial
  let fac {R : Type} [CommRing R] (q : R) (n : ℕ) : R := ∏ i ∈ range n, (1-q^(i+1))
  change ∀ {R : Type} [CommRing R] (q : R) {d : ℕ}, q^(d+1) = 0 →
    ∀ {n : ℕ}, d ≤ n → fac q n = fac q d at fac_stable
  change ∀ {R : Type} [CommRing R] (q : R) {d : ℕ}, q^(d+1) = 0 →
    ∀ n k : ℕ, k ≤ n → d ≤ k → d ≤ n-k → choose q n k * fac q d = 1 at choose_stable
  have fac_succ {R : Type} [CommRing R] (q : R) (n : ℕ) :
      fac q (n+1) = fac q n * (1-q^(n+1)) := prod_range_succ ..
  have cubic_stabilized {R : Type} [CommRing R] (q : R) (d N : ℕ) (hN : 2*d ≤ N) (hq : q^(d+1)=0)
      (h : fac q N ^ 2 = ∑ k ∈ range (N+1),
        ((-1:R)^k * (2*(k:R)+1)) * q^((k+1).choose 2) * choose q (2*N+1) (N+1+k)) :
      fac q d ^ 3 = ∑ k ∈ range (d+1), ((-1:R)^k * (2*(k:R)+1)) * q^((k+1).choose 2) := by
    let f (k : ℕ) := ((-1:R)^k*(2*(k:R)+1))*q^((k+1).choose 2)
    change _ = ∑ k ∈ range (d+1), f k
    change fac q N ^ 2 = ∑ k ∈ range (N+1), f k * choose q (2*N+1) (N+1+k) at h
    have htail (k : ℕ) (hk : d < k) : f k = 0 := by
      have hpow := pow_eq_zero_of_le (show d+1 ≤ (k+1).choose 2 by have := triangle_ge k; omega) hq
      simp [f,hpow]
    have hs : ∑ k ∈ range (N+1), (f k * choose q (2*N+1) (N+1+k))*fac q d =
        ∑ k ∈ range (d+1), (f k * choose q (2*N+1) (N+1+k))*fac q d := by
      symm
      apply sum_subset (range_mono (by omega))
      intro k _ hk
      simp only [mem_range,not_lt] at hk
      rw [htail k (by omega),zero_mul,zero_mul]
    rw [fac_stable q hq (n:=N) (by omega)] at h
    calc
      _ = (fac q d)^2 * fac q d := by ring
      _ = _ := by
        rw [h,sum_mul,hs]
        apply sum_congr rfl
        intro k hk
        rw [mem_range] at hk
        rw [mul_assoc,choose_stable q hq _ _ (by omega) (by omega) (by omega),mul_one]

  have map_fac {R : Type} [CommRing R] {S : Type} [CommRing S] (f : R →+* S) (q : R) (n : ℕ) :
      f (fac q n) = fac (f q) n := by simp [fac]

  have poly_fac (s n : ℕ) :
      fac ((X : ℤ[X])^s) n = ∏ t ∈ Icc 1 n, (1-X^(s*t)) := by
    induction n with
    | zero => simp [fac]
    | succ n ih =>
      rw [fac_succ,ih,prod_Icc_succ_top (by omega : 1 ≤ n+1),← pow_mul]

  let trunc (d : ℕ) := AdjoinRoot.mk ((X : ℤ[X])^(d+1))

  have nilpotent_trunc (d : ℕ) : (trunc d X)^(d+1)=0 := by
    rw [← map_pow]
    exact AdjoinRoot.mk_self

  have trunc_pow (d s : ℕ) (hs : s ≠ 0) : (trunc d (X^s))^(d+1)=0 := by
    rw [map_pow,← pow_mul,mul_comm,pow_mul,nilpotent_trunc,zero_pow hs]

  have cubic_congruence
      (hc : ∀ N : ℕ, let q := (X:ℤ[X])^8
        fac q N ^ 2 = ∑ k ∈ range (N+1),
          ((-1:ℤ[X])^k * (2*(k:ℤ[X])+1)) * q^((k+1).choose 2) * choose q (2*N+1) (N+1+k)) :
      ∀ d : ℕ,
        (X : ℤ[X])^(d+1) ∣
          (∏ t ∈ Icc 1 d, (1-X^(8*t)))^3 -
          ∑ k ∈ range (d+1), C ((-1:ℤ)^k * (2*k+1)) * X^(8*(k+1).choose 2) := by
    intro d
    let t := trunc d
    let q := (X:ℤ[X])^8
    apply (AdjoinRoot.mk_eq_mk).mp
    change t _ = t _
    have he := congrArg t (hc (2*d))
    change t (fac q (2*d)^2) = t (∑ k ∈ range (2*d+1),
      ((-1:ℤ[X])^k * (2*(k:ℤ[X])+1)) * q^((k+1).choose 2)*choose q (2*(2*d)+1) (2*d+1+k)) at he
    simp only [map_pow,map_fac,map_sum,map_mul,map_add,map_neg,map_one,map_ofNat,map_natCast,map_choose] at he
    have hh := cubic_stabilized (t q) d (2*d) (by omega) (trunc_pow d 8 (by decide)) he
    rw [← poly_fac]
    simp only [map_pow,map_fac,map_sum,map_mul]
    apply hh.trans
    apply sum_congr rfl
    intro k _
    have hcst (a : ℤ) : t (C a) = (a : _) := by
      rw [show C a = (a : ℤ[X]) by simp, map_intCast]
    simp only [hcst]
    push_cast
    dsimp only [q]
    rw [map_pow,← pow_mul]

  have fac_even_odd {R : Type} [CommRing R] (t : R) (N : ℕ) :
      fac t (2*N) = fac (t^2) N * (∏ i ∈ range N, (1-t^(2*i+1))) := by
    induction N with
    | zero => simp [fac]
    | succ n ih =>
      rw [show 2*(n+1) = 2*n+1+1 by omega,fac_succ,fac_succ,ih,fac_succ,prod_range_succ,
        ← pow_mul,show 2*(n+1) = 2*n+1+1 by omega]
      ring

  have centered_sum {R : Type} [CommRing R] (N : ℕ) (f : ℤ → R) :
      ∑ k ∈ range (2*N+1), f ((k:ℤ)-(N:ℤ)) = ∑ j ∈ Icc (-(N:ℤ)) (N:ℤ), f j := by
    apply sum_bij (fun (k : ℕ) _ => (k:ℤ)-(N:ℤ))
    · intro k hk
      simp only [mem_range] at hk
      rw [mem_Icc]; omega
    · intro k _ l _ he; omega
    · intro j hj
      rw [mem_Icc] at hj
      refine ⟨(j+N).toNat,mem_range.mpr (by omega),by omega⟩
    · intro _ _; rfl

  have theta_stabilized {R : Type} [CommRing R] (t : R) (d N : ℕ) (hN : 2*d ≤ N) (ht : t^(d+1)=0)
      (h : (∏ i ∈ range N, (1-t^(2*i+1))^2) = ∑ k ∈ range (2*N+1),
        (((((k:ℤ)-(N:ℤ)).negOnePow : ℤ) : R) * t^(((k:ℤ)-(N:ℤ)).natAbs^2)) *
          choose (t^2) (2*N) k) :
      fac t d ^ 2 = (∑ j ∈ Icc (-(d:ℤ)) (d:ℤ),
        ((j.negOnePow : ℤ) : R) * t^(j.natAbs^2)) * fac (t^2) d := by
    let f (j : ℤ) := ((j.negOnePow : ℤ) : R) * t^(j.natAbs^2)
    change fac t d ^ 2 = (∑ j ∈ Icc (-(d:ℤ)) (d:ℤ), f j) * fac (t^2) d
    have hq : (t^2)^(d+1)=0 := by rw [← pow_mul,mul_comm,pow_mul,ht,zero_pow (by decide : 2≠0)]
    have htail (j : ℤ) (hj : ¬ j ∈ Icc (-(d:ℤ)) (d:ℤ)) : f j = 0 := by
      have habs := Int.natAbs_eq j
      simp only [mem_Icc,not_and_or,not_le] at hj
      have hjd : d+1 ≤ j.natAbs := by omega
      have hd : d+1 ≤ j.natAbs^2 := by nlinarith [Nat.le_mul_self j.natAbs]
      simp [f,pow_eq_zero_of_le hd ht]
    have hside : fac t d ^ 2 = (∏ i ∈ range N, (1-t^(2*i+1))^2) * fac (t^2) d ^ 2 := by
      have hfac := fac_even_odd t N
      rw [fac_stable t ht (n:=2*N) (by omega),fac_stable (t^2) hq (n:=N) (by omega)] at hfac
      rw [hfac,prod_pow]; ring
    rw [hside,h,pow_two (fac (t^2) d),← mul_assoc]
    congr 1
    rw [sum_mul]
    calc
      _ = ∑ k ∈ range (2*N+1), f ((k:ℤ)-(N:ℤ)) := by
        apply sum_congr rfl
        intro k hk
        change f ((k:ℤ)-N) * _ * _ = _
        by_cases hj : ((k:ℤ)-N) ∈ Icc (-(d:ℤ)) (d:ℤ)
        · rw [mem_Icc] at hj
          rw [mul_assoc,choose_stable (t^2) hq _ _ (by omega) (by omega) (by omega),mul_one]
        · rw [htail _ hj,zero_mul,zero_mul]
      _ = _ := by
        rw [centered_sum]
        symm
        apply sum_subset (fun j hj => ?_) (fun j _ hj => htail j hj)
        simp only [mem_Icc] at hj ⊢
        omega

  have theta_congruence
      (hc : ∀ (d N : ℕ), let t := trunc d (X^4)
        (∏ i ∈ range N, (1-t^(2*i+1))^2) = ∑ k ∈ range (2*N+1),
          (((((k:ℤ)-(N:ℤ)).negOnePow : ℤ) : _) * t^(((k:ℤ)-(N:ℤ)).natAbs^2)) *
            choose (t^2) (2*N) k) : ∀ d : ℕ,
        (X : ℤ[X])^(d+1) ∣
          (∏ t ∈ Icc 1 d, (1-X^(4*t)))^2 -
          (∑ j ∈ Icc (-(d:ℤ)) (d:ℤ), C (j.negOnePow:ℤ) * X^(4*j.natAbs^2)) *
          ∏ t ∈ Icc 1 d, (1-X^(8*t)) := by
    intro d
    apply (AdjoinRoot.mk_eq_mk).mp
    change trunc d _ = trunc d _
    have he := theta_stabilized (trunc d (X^4)) d (2*d) (by omega) (trunc_pow d 4 (by decide)) (hc d (2*d))
    rw [← poly_fac,← poly_fac]
    have hh : trunc d (X^8) = (trunc d (X^4))^2 := by rw [← map_pow,← pow_mul]
    simp only [map_pow,map_mul,map_sum,map_fac] at he ⊢
    rw [he]
    congr 1
    · apply sum_congr rfl
      intro j _
      have hC : trunc d (C (j.negOnePow : ℤ)) = ((j.negOnePow:ℤ) : _) := by
        rw [show C (j.negOnePow:ℤ) = ((j.negOnePow:ℤ):ℤ[X]) by simp, map_intCast]
      rw [hC,← pow_mul]
    · rw [← pow_mul]

  exact ⟨cubic_congruence (fun N => cubic (@choose) (@factorial_formula) (@expansion)
      (@map_choose) (Polynomial.X ^ 8) N),
    theta_congruence (fun d N => balanced (@choose) (@expansion_eval) (@map_choose)
      (trunc d (Polynomial.X ^ 4)) N)⟩

theorem unary_to_lattice (d : ℕ) :
    (X * ∏ t ∈ Icc 1 d, ((1-(X:ℤ[X])^(4*t))^2 * (1-X^(8*t))^2)).coeff d =
      ∑ k ∈ range (d+1), ∑ j ∈ Icc (-(d:ℤ)) (d:ℤ),
        if (2*k+1)^2 + 4*j.natAbs^2 = d then
            (((k:ℤ)+j).negOnePow : ℤ) * (2*k+1) else 0 := by
  obtain ⟨h₁, h₂⟩ := congruences
  let f (a : ℕ) : ℤ[X] := ∏ t ∈ Icc 1 d, (1-X^(a*t))
  let c (k : ℕ) : ℤ[X] := C ((-1:ℤ)^k*(2*k+1))*X^(8*(k+1).choose 2)
  let g (j : ℤ) : ℤ[X] := C (j.negOnePow:ℤ)*X^(4*j.natAbs^2)
  let S := ∑ k ∈ range (d+1), c k
  let T := ∑ j ∈ Icc (-(d:ℤ)) (d:ℤ), g j
  have hc : X^(d+1) ∣ f 8 ^ 3 - S := h₁ d
  have ht : X^(d+1) ∣ f 4 ^ 2 - T * f 8 := h₂ d
  have hd : X^(d+1) ∣ X*f 4^2*f 8^2 - X*S*T := by
    have h := dvd_add (ht.mul_left (X * f 8 ^2)) (hc.mul_left (X*T))
    convert h using 1
    ring
  have he := X_pow_dvd_iff.1 hd d (by omega)
  rw [coeff_sub,sub_eq_zero] at he
  have hf : (∏ t ∈ Icc 1 d, ((1-(X:ℤ[X])^(4*t))^2 * (1-X^(8*t))^2)) =
      f 4^2 * f 8^2 := by simp only [f, prod_mul_distrib, prod_pow]
  rw [hf, ←mul_assoc, he]
  have hm (k : ℕ) (j : ℤ) : (X*c k*g j).coeff d =
    if (2*k+1)^2+4*j.natAbs^2=d then (((k:ℤ)+j).negOnePow:ℤ)*(2*k+1) else 0 := by
    have hp : X*c k*g j = C (((-1:ℤ)^k*(2*k+1))*(j.negOnePow:ℤ)) *
      X^(1+8*(k+1).choose 2+4*j.natAbs^2) := by
      simp only [c,g,map_mul,pow_add,pow_one]
      ring
    rw [hp,exponent_eq,coeff_C_mul_X_pow]
    simp only [Int.negOnePow_add, Units.val_mul, Int.coe_negOnePow_natCast]
    split_ifs <;> first | contradiction | (exfalso; solve_by_elim [Eq.symm]) | ring
  simp only [S,T,mul_sum,sum_mul,finsetSum_coeff,hm]
  exact Finset.sum_comm

end TunnellJacobi

namespace OMAHecke
open IsDedekindDomain NumberField ArithmeticFunction

/-- The constant coefficient of the local power series. -/
theorem constantCoeff_localPowerSeries (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) : PowerSeries.constantCoeff (W.localPowerSeries R) = 1 := by
  unfold WeierstrassCurve.localPowerSeries
  simp

/-- The local factors of the L-function are multiplicative. -/
theorem isMultiplicative_localEulerFactor (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) : (W.localEulerFactor R).IsMultiplicative := by
  unfold WeierstrassCurve.localEulerFactor
  by_cases h : 1 < Nat.card (IsLocalRing.ResidueField R)
  · have hfin : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by omega)
    have hpp : IsPrimePow (Nat.card (IsLocalRing.ResidueField R)) := by
      have := Fintype.ofFinite (IsLocalRing.ResidueField R)
      rw [Nat.card_eq_fintype_card]
      exact FiniteField.isPrimePow_card _
    exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ hpp _
      (constantCoeff_localPowerSeries R W)
  · have h1 : ArithmeticFunction.ofPowerSeries (Nat.card (IsLocalRing.ResidueField R))
        (W.localPowerSeries R) = 1 := by
      ext n
      simp [ArithmeticFunction.ofPowerSeries, h, constantCoeff_localPowerSeries]
    rw [h1]
    exact ArithmeticFunction.isMultiplicative_one

/-- The L-function of a Weierstrass curve over a number field is multiplicative. -/
theorem isMultiplicative_LFunction {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) :
    W.LFunction.IsMultiplicative := by
  unfold WeierstrassCurve.LFunction
  exact ArithmeticFunction.isMultiplicative_eulerProduct _
    fun p ↦ isMultiplicative_localEulerFactor _ _
end OMAHecke

namespace OMABridge

section PrimePowers
open IsDedekindDomain NumberField ArithmeticFunction

/-- The Dirichlet product of two arithmetic functions at a prime power. -/
theorem mul_apply_prime_pow {R : Type*} [CommSemiring R] (f g : ArithmeticFunction R)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (f * g) (p ^ k) = ∑ x ∈ Finset.range (k + 1), f (p ^ x) * g (p ^ (k - x)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b ↦ f a * g b),
    Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)) hp.pos]

/-- The unit arithmetic function at a prime power. -/
theorem one_apply_prime_pow {R : Type*} [CommSemiring R] {p : ℕ} (hp : p.Prime) (j : ℕ) :
    (1 : ArithmeticFunction R) (p ^ j) = if j = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · rw [ArithmeticFunction.one_apply_ne (Nat.one_lt_pow hj.ne' hp.one_lt).ne', if_neg hj.ne']

/-- A product with a factor that looks like the unit on the powers of `p`. -/
theorem mul_apply_prime_pow_of_trivial {R : Type*} [CommSemiring R] (f g : ArithmeticFunction R)
    {p : ℕ} (hp : p.Prime) (hg : ∀ j, g (p ^ j) = if j = 0 then 1 else 0) (k : ℕ) :
    (f * g) (p ^ k) = f (p ^ k) := by
  rw [mul_apply_prime_pow f g hp, Finset.sum_eq_single k]
  · rw [Nat.sub_self, hg 0, if_pos rfl, mul_one]
  · intro b hb hbk
    have hlt : b < k + 1 := Finset.mem_range.mp hb
    rw [hg, if_neg (by omega), mul_zero]
  · intro h
    simp at h

/-- Finite products of factors that look like the unit on the powers of `p`. -/
theorem prod_apply_prime_pow_of_trivial {R : Type*} [CommSemiring R] {ι : Type*}
    (f : ι → ArithmeticFunction R) {p : ℕ} (hp : p.Prime) (s : Finset ι)
    (h : ∀ i ∈ s, ∀ j, f i (p ^ j) = if j = 0 then 1 else 0) (j : ℕ) :
    (∏ i ∈ s, f i) (p ^ j) = if j = 0 then 1 else 0 := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty => simpa using one_apply_prime_pow (R := R) hp j
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, mul_apply_prime_pow_of_trivial _ _ hp
      (fun j ↦ ih (fun i' hi' ↦ h i' (Finset.mem_insert_of_mem hi')) j)]
    exact h i (Finset.mem_insert_self i s) j

/-- A local factor at a prime `q` looks like the unit on the powers of another prime `p`. -/
theorem ofPowerSeries_apply_prime_pow_of_ne {R : Type*} [CommSemiring R] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p) (F : PowerSeries R)
    (hF : F.constantCoeff = 1) (j : ℕ) :
    ofPowerSeries q F (p ^ j) = if j = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [hF]
  · rw [if_neg hj.ne', ofPowerSeries_apply hq.one_lt, Function.extend_apply']
    · rfl
    · rintro ⟨t, ht⟩
      have ht' : q ^ t = p ^ j := ht
      have ht0 : t ≠ 0 := by
        rintro rfl
        rw [pow_zero] at ht'
        exact (Nat.one_lt_pow hj.ne' hp.one_lt).ne ht'
      have hdvd : q ∣ p ^ j := ht' ▸ dvd_pow_self q ht0
      exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd))

/-- The residue field at a finite place of the rationals has as many elements as the prime. -/
theorem card_residueField (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) := by
  have : Fact (Nat.Prime ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ)) :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  rw [Nat.card_congr ((IsLocalRing.ResidueField.mapEquiv
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv).trans
      PadicInt.residueField).toEquiv, Nat.card_zmod]

/-- Only finitely many finite places of the rationals have a residue field of bounded size. -/
theorem northcott_card : Northcott (fun v : HeightOneSpectrum (𝓞 ℚ) ↦
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) := by
  simp only [card_residueField]
  refine ⟨fun n ↦ ?_⟩
  exact (Set.finite_Iic n).preimage (f := fun v : HeightOneSpectrum (𝓞 ℚ) ↦
    ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ))
    (fun v _ w _ h ↦ Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h))

/-- The coefficients of the inverse of `1 - a T + c T ^ 2`. -/
theorem coeff_of_quadratic_mul_eq_one (a c : ℤ) (S : PowerSeries ℤ)
    (h : ((1 - Polynomial.C a * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2 :
      Polynomial ℤ) : PowerSeries ℤ) * S = 1) :
    PowerSeries.coeff 0 S = 1 ∧ PowerSeries.coeff 1 S = a ∧
      ∀ k, PowerSeries.coeff (k + 2) S =
        a * PowerSeries.coeff (k + 1) S - c * PowerSeries.coeff k S := by
  have hcoe : ((1 - Polynomial.C a * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2 :
      Polynomial ℤ) : PowerSeries ℤ) =
        1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C c * PowerSeries.X ^ 2 := by
    simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_X, Polynomial.coe_pow, Polynomial.coe_one]
  have h'' : (1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C c * PowerSeries.X ^ 2) * S
      = 1 := by
    rw [← hcoe]
    exact h
  have hS : S = 1 + PowerSeries.X *
      (PowerSeries.C a * S - PowerSeries.C c * (PowerSeries.X * S)) := by
    linear_combination h''
  have hsucc : ∀ n, PowerSeries.coeff (n + 1) S =
      a * PowerSeries.coeff n S - c * PowerSeries.coeff n (PowerSeries.X * S) := by
    intro n
    conv_lhs => rw [hS]
    rw [map_add, PowerSeries.coeff_succ_X_mul, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n), zero_add]
  have h0 : PowerSeries.coeff 0 S = 1 := by
    conv_lhs => rw [hS]
    rw [map_add, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_one, if_pos rfl, add_zero]
  refine ⟨h0, ?_, fun k ↦ ?_⟩
  · rw [hsucc 0, h0, PowerSeries.coeff_zero_X_mul]
    ring
  · rw [show k + 2 = (k + 1) + 1 from rfl, hsucc (k + 1), PowerSeries.coeff_succ_X_mul]

/-- The constant coefficient of the local power series. -/
theorem constantCoeff_localPowerSeries (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) : PowerSeries.constantCoeff (W.localPowerSeries R) = 1 := by
  unfold WeierstrassCurve.localPowerSeries
  simp

/-- The coefficient of the L-function at a prime power is the coefficient of the local power
  series at that prime. -/
theorem LFunction_prime_pow (E : WeierstrassCurve ℚ) (p : Nat.Primes) (k : ℕ) :
    E.LFunction ((p : ℕ) ^ k) = PowerSeries.coeff k
      ((E.baseChange ((Rat.HeightOneSpectrum.primesEquiv.symm p :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletion ℚ)).localPowerSeries
          ((Rat.HeightOneSpectrum.primesEquiv.symm p :
            HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ)) := by
  classical
  set v₀ : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm p with hv₀
  let q : HeightOneSpectrum (𝓞 ℚ) → ℕ := fun v ↦
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
  let F : HeightOneSpectrum (𝓞 ℚ) → PowerSeries ℤ := fun v ↦
    (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
  have : Northcott q := northcott_card
  have hF : ∀ v, (F v).constantCoeff = 1 := fun v ↦ constantCoeff_localPowerSeries _ _
  have hev := tendsTo_eulerProduct_ofPowerSeries q F hF ((p : ℕ) ^ k)
  obtain ⟨s, hs, hv₀s⟩ := (hev.and (Filter.eventually_ge_atTop {v₀})).exists
  have hmem : v₀ ∈ s := Finset.singleton_subset_iff.mp hv₀s
  have hL : E.LFunction ((p : ℕ) ^ k) =
      (∏ i ∈ s, ofPowerSeries (q i) (F i)) ((p : ℕ) ^ k) := hs.symm
  have hq : ∀ v, q v = ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) :=
    fun v ↦ card_residueField v
  rw [hL, ← Finset.mul_prod_erase s _ hmem, mul_apply_prime_pow_of_trivial _ _ p.2
    (prod_apply_prime_pow_of_trivial _ p.2 _ ?_)]
  · have hq₀ : q v₀ = (p : ℕ) := by rw [hq, hv₀, Equiv.apply_symm_apply]
    rw [hq₀, ofPowerSeries_apply_pow p.2.one_lt]
  · intro i hi j
    have hne : i ≠ v₀ := (Finset.mem_erase.mp hi).1
    rw [hq i]
    refine ofPowerSeries_apply_prime_pow_of_ne p.2 (Rat.HeightOneSpectrum.primesEquiv i).2
      (fun h ↦ hne ?_) _ (hF i) j
    rw [hv₀, Equiv.eq_symm_apply]
    exact Subtype.ext h
end PrimePowers
open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum

section MinimalInvariance
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- Over a DVR, an element of the fraction field has valuation `≤ 1` iff it lies in `R`. -/
lemma val_le_one_iff_mem_range (x : K) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) x ≤ 1 ↔ ∃ r : R, algebraMap R K r = x := by
  constructor
  · intro hx
    have hmem : ∀ v : IsDedekindDomain.HeightOneSpectrum R, v.valuation K x ≤ 1 := by
      intro v
      have hv : v = IsDiscreteValuationRing.maximalIdeal R := by
        ext1
        exact IsLocalRing.eq_maximalIdeal v.isMaximal
      rw [hv]
      exact hx
    exact IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K x hmem
  · rintro ⟨r, rfl⟩
    exact valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) r

/-- Over a DVR, an element of `K` has valuation `1` iff it is the image of a unit in `Rˣ`. -/
lemma val_eq_one_iff_exists_unit (x : K) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) x = 1 ↔
      ∃ u : Rˣ, algebraMap R K (u : R) = x := by
  constructor
  · intro hx
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hx
      exact zero_ne_one hx
    obtain ⟨a, ha⟩ := (val_le_one_iff_mem_range (R := R) x).mp hx.le
    obtain ⟨b, hb⟩ := (val_le_one_iff_mem_range (R := R) x⁻¹).mp (by rw [map_inv₀, hx, inv_one])
    have hab : a * b = 1 :=
      IsFractionRing.injective R K (by rw [map_mul, ha, hb, map_one, mul_inv_cancel₀ hx0])
    exact ⟨⟨a, b, hab, mul_comm a b ▸ hab⟩, ha⟩
  · rintro ⟨u, rfl⟩
    set v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
    have h1 : v (algebraMap R K (u : R)) ≤ 1 :=
      valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) (u : R)
    have h2 : v (algebraMap R K (u⁻¹ : Rˣ).1) ≤ 1 :=
      valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) (u⁻¹ : Rˣ).1
    have hmul : v (algebraMap R K (u : R)) * v (algebraMap R K (u⁻¹ : Rˣ).1) = 1 := by
      rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
    refine le_antisymm h1 ?_
    calc (1 : WithZero (Multiplicative ℤ))
        = v (algebraMap R K (u : R)) * v (algebraMap R K (u⁻¹ : Rˣ).1) := hmul.symm
      _ ≤ v (algebraMap R K (u : R)) * 1 := by gcongr
      _ = v (algebraMap R K (u : R)) := mul_one _

/-- The valuation of a sum is the valuation of the dominant term. -/
lemma val_add_eq_left {v : Valuation K (WithZero (Multiplicative ℤ))} {a b : K} (h : v a < v b) :
    v (b + a) = v b :=
  v.map_add_eq_of_lt_left h

/-- A variable change between two integral Weierstrass
  equations with `v(u) = 1` has `r, s, t ∈ R`. -/
lemma val_rst_le_one_of_isIntegral {W : WeierstrassCurve K} {C : VariableChange K}
    [hW : IsIntegral R W] [hCW : IsIntegral R (C • W)]
    (hu : valuation K (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) = 1) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) C.r ≤ 1 ∧
      valuation K (IsDiscreteValuationRing.maximalIdeal R) C.s ≤ 1 ∧
      valuation K (IsDiscreteValuationRing.maximalIdeal R) C.t ≤ 1 := by
  set v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have ha₁ : v W.a₁ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₁_eq R W⟩
  have ha₂ : v W.a₂ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₂_eq R W⟩
  have ha₃ : v W.a₃ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₃_eq R W⟩
  have ha₄ : v W.a₄ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₄_eq R W⟩
  have ha₆ : v W.a₆ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₆_eq R W⟩
  have h1 : v (W.a₁ + 2 * C.s) ≤ 1 := by
    have h : v (C • W).a₁ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₁_eq R (C • W)⟩
    simp only [variableChange_a₁, Units.val_inv_eq_inv_val, map_mul, map_inv₀, hu, inv_one,
      one_mul] at h
    exact h
  have h2 : v (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) ≤ 1 := by
    have h : v (C • W).a₂ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₂_eq R (C • W)⟩
    simp only [variableChange_a₂, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu,
      inv_one, one_pow, one_mul] at h
    exact h
  have h3 : v (W.a₃ + C.r * W.a₁ + 2 * C.t) ≤ 1 := by
    have h : v (C • W).a₃ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₃_eq R (C • W)⟩
    simp only [variableChange_a₃, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu,
      inv_one, one_pow, one_mul] at h
    exact h
  have h4 : v (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ + 3 * C.r ^ 2 -
      2 * C.s * C.t) ≤ 1 := by
    have h : v (C • W).a₄ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₄_eq R (C • W)⟩
    simp only [variableChange_a₄, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu,
      inv_one, one_pow, one_mul] at h
    exact h
  have h6 : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
      C.r * C.t * W.a₁) ≤ 1 := by
    have h : v (C • W).a₆ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₆_eq R (C • W)⟩
    simp only [variableChange_a₆, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu,
      inv_one, one_pow, one_mul] at h
    exact h
  have hv2_le : v 2 ≤ 1 := by
    simpa only [map_ofNat] using
      valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) (K := K) 2
  have hv3_le : v 3 ≤ 1 := by
    simpa only [map_ofNat] using
      valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) (K := K) 3
  have ht_of_hr : v C.r ≤ 1 → v C.t ≤ 1 := by
    intro hr
    by_contra ht
    push Not at ht
    have ht1 : (1 : WithZero (Multiplicative ℤ)) < v C.t := ht
    have ht2 : v C.t < v C.t ^ 2 := by
      rw [sq]
      exact lt_mul_of_one_lt_right (zero_lt_one.trans ht1) ht1
    have hrest : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
        C.r * C.t * W.a₁) < v (C.t ^ 2) := by
      rw [map_pow]
      have hle : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
          C.r * C.t * W.a₁) ≤ v C.t := by
        refine (v.map_sub _ _).trans (max_le ?_ ?_)
        · refine (v.map_sub _ _).trans (max_le ?_ ?_)
          · refine (v.map_add _ _).trans (max_le ?_ ?_)
            · refine (v.map_add _ _).trans (max_le ?_ ?_)
              · refine (v.map_add _ _).trans (max_le (ha₆.trans ht1.le) ?_)
                rw [map_mul]
                exact (mul_le_one₀ hr zero_le ha₄).trans ht1.le
              · rw [map_mul, map_pow]
                exact (mul_le_one₀ (pow_le_one₀ zero_le hr) zero_le ha₂).trans ht1.le
            · rw [map_pow]
              exact (pow_le_one₀ zero_le hr).trans ht1.le
          · rw [map_mul]
            exact mul_le_of_le_one_right zero_le ha₃
        · rw [map_mul, map_mul]
          calc v C.r * v C.t * v W.a₁ ≤ 1 * v C.t * 1 := by gcongr
            _ = v C.t := by simp
      exact hle.trans_lt ht2
    have h6' : W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
        C.r * C.t * W.a₁ = (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
        C.r * C.t * W.a₁) - C.t ^ 2 := by ring
    rw [h6'] at h6
    have heq : v ((W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
        C.r * C.t * W.a₁) - C.t ^ 2) = v (C.t ^ 2) := by
      rw [sub_eq_add_neg, v.map_add_eq_of_lt_right (by simpa using hrest), Valuation.map_neg]
    rw [heq, map_pow] at h6
    exact not_lt_of_ge h6 (ht1.trans ht2)
  by_cases hv2 : v 2 = 1
  · have hs : v C.s ≤ 1 := by
      have h2s : v (2 * C.s) ≤ 1 := by
        have : 2 * C.s = (W.a₁ + 2 * C.s) - W.a₁ := by ring
        rw [this]
        exact (v.map_sub _ _).trans (max_le h1 ha₁)
      rwa [map_mul, hv2, one_mul] at h2s
    have hr : v C.r ≤ 1 := by
      by_contra hr
      push Not at hr
      have ht_le_r : v C.t ≤ v C.r := by
        have h2t : v (2 * C.t) ≤ v C.r := by
          have : 2 * C.t = (W.a₃ + C.r * W.a₁ + 2 * C.t) - W.a₃ - C.r * W.a₁ := by ring
          rw [this]
          refine (v.map_sub _ _).trans (max_le ?_ ?_)
          · exact (v.map_sub _ _).trans (max_le (h3.trans hr.le) (ha₃.trans hr.le))
          · rw [map_mul]; exact mul_le_of_le_one_right zero_le ha₁
        rwa [map_mul, hv2, one_mul] at h2t
      have hr0 : (0 : WithZero (Multiplicative ℤ)) < v C.r := zero_lt_one.trans hr
      have hr2 : v C.r < v C.r ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_right hr0 hr
      have hr3 : v C.r ^ 2 < v C.r ^ 3 := by
        simpa only [pow_succ] using lt_mul_of_one_lt_right (pow_pos hr0 2) hr
      have hrest : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ - C.t * W.a₃ - C.t ^ 2 -
          C.r * C.t * W.a₁) < v (C.r ^ 3) := by
        rw [map_pow]
        have hle : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ - C.t * W.a₃ - C.t ^ 2 -
            C.r * C.t * W.a₁) ≤ v C.r ^ 2 := by
          refine (v.map_sub _ _).trans (max_le ?_ ?_)
          · refine (v.map_sub _ _).trans (max_le ?_ ?_)
            · refine (v.map_sub _ _).trans (max_le ?_ ?_)
              · refine (v.map_add _ _).trans (max_le ?_ ?_)
                · refine (v.map_add _ _).trans (max_le (ha₆.trans (hr.trans hr2).le) ?_)
                  rw [map_mul]
                  exact (mul_le_of_le_one_right zero_le ha₄).trans hr2.le
                · rw [map_mul, map_pow]
                  exact mul_le_of_le_one_right zero_le ha₂
              · rw [map_mul]
                exact ((mul_le_of_le_one_right zero_le ha₃).trans ht_le_r).trans hr2.le
            · rw [map_pow]; gcongr
          · rw [map_mul, map_mul]
            calc v C.r * v C.t * v W.a₁ ≤ v C.r * v C.r * 1 := by gcongr
              _ = v C.r ^ 2 := by rw [mul_one, sq]
        exact hle.trans_lt hr3
      have h6' : W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
          C.r * C.t * W.a₁ = C.r ^ 3 + (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ - C.t * W.a₃ -
          C.t ^ 2 - C.r * C.t * W.a₁) := by ring
      rw [h6', val_add_eq_left hrest, map_pow] at h6
      exact not_lt_of_ge h6 ((hr.trans hr2).trans hr3)
    exact ⟨hr, hs, ht_of_hr hr⟩
  · have hv2_lt : v 2 < 1 := lt_of_le_of_ne hv2_le hv2
    have hv3 : v 3 = 1 := by
      have h32 : (3 : K) = 1 + 2 := by norm_num
      rw [h32, v.map_add_eq_of_lt_left (by simpa using hv2_lt), map_one]
    have hs : v C.s ≤ 1 := by
      by_contra hs
      push Not at hs
      have hs0 : (0 : WithZero (Multiplicative ℤ)) < v C.s := zero_lt_one.trans hs
      have hs2 : v C.s < v C.s ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_right hs0 hs
      have hr : v C.r = v C.s ^ 2 := by
        have h3r : (3 : K) * C.r = C.s ^ 2 + ((W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) -
            W.a₂ + C.s * W.a₁) := by ring
        have hrest : v ((W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) - W.a₂ + C.s * W.a₁) <
            v (C.s ^ 2) := by
          rw [map_pow]
          have hle : v ((W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) - W.a₂ + C.s * W.a₁) ≤ v C.s := by
            refine (v.map_add _ _).trans (max_le ?_ ?_)
            · exact (v.map_sub _ _).trans (max_le (h2.trans hs.le) (ha₂.trans hs.le))
            · rw [map_mul]; exact mul_le_of_le_one_right zero_le ha₁
          exact hle.trans_lt hs2
        have := congrArg v h3r
        rw [map_mul, hv3, one_mul, val_add_eq_left hrest, map_pow] at this
        exact this
      have hs3 : v C.s ^ 2 < v C.s ^ 3 := by
        simpa only [pow_succ] using lt_mul_of_one_lt_right (pow_pos hs0 2) hs
      have hs4 : v C.s ^ 3 < v C.s ^ 4 := by
        simpa only [pow_succ] using lt_mul_of_one_lt_right (pow_pos hs0 3) hs
      have hs5 : v C.s ^ 4 < v C.s ^ 5 := by
        simpa only [pow_succ] using lt_mul_of_one_lt_right (pow_pos hs0 4) hs
      have hs6 : v C.s ^ 5 < v C.s ^ 6 := by
        simpa only [pow_succ] using lt_mul_of_one_lt_right (pow_pos hs0 5) hs
      have ht : v C.t = v C.s ^ 3 := by
        rcases lt_trichotomy (v C.t) (v C.s ^ 3) with hlt | heq | hgt
        · exfalso
          have hrest : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ - C.t * W.a₃ - C.t ^ 2 -
              C.r * C.t * W.a₁) < v (C.r ^ 3) := by
            rw [map_pow, hr, ← pow_mul]
            refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
            · refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
              · refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
                · refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
                  · refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
                    · exact ha₆.trans_lt
                        (hs.trans (hs2.trans (hs3.trans (hs4.trans (hs5.trans hs6)))))
                    · rw [map_mul, hr]
                      exact (mul_le_of_le_one_right zero_le ha₄).trans_lt
                        (hs3.trans (hs4.trans (hs5.trans hs6)))
                  · rw [map_mul, map_pow, hr, ← pow_mul]
                    exact (mul_le_of_le_one_right zero_le ha₂).trans_lt (hs5.trans hs6)
                · rw [map_mul]
                  exact (mul_le_of_le_one_right zero_le ha₃).trans_lt
                    (hlt.trans (hs4.trans (hs5.trans hs6)))
              · rw [map_pow]
                have : v C.t ^ 2 < (v C.s ^ 3) ^ 2 := by
                  rw [sq, sq]; exact mul_lt_mul'' hlt hlt zero_le zero_le
                rwa [← pow_mul] at this
            · rw [map_mul, map_mul, hr]
              calc v C.s ^ 2 * v C.t * v W.a₁ ≤ v C.s ^ 2 * v C.t * 1 := by gcongr
                _ = v C.s ^ 2 * v C.t := mul_one _
                _ < v C.s ^ 2 * v C.s ^ 3 := mul_lt_mul_of_pos_left hlt (pow_pos hs0 2)
                _ = v C.s ^ 5 := by rw [← pow_add]
                _ < v C.s ^ 6 := hs6
          have h6' : W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
              C.r * C.t * W.a₁ = C.r ^ 3 + (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ - C.t * W.a₃ -
              C.t ^ 2 - C.r * C.t * W.a₁) := by ring
          rw [h6', val_add_eq_left hrest, map_pow, hr, ← pow_mul] at h6
          exact not_lt_of_ge h6 (hs.trans (hs2.trans (hs3.trans (hs4.trans (hs5.trans hs6)))))
        · exact heq
        · exfalso
          have ht0 : (0 : WithZero (Multiplicative ℤ)) < v C.t := (pow_pos hs0 3).trans hgt
          have hs2_lt_t : v C.s ^ 2 < v C.t := hs3.trans hgt
          have h1_lt_t : (1 : WithZero (Multiplicative ℤ)) < v C.t := (hs.trans hs2).trans hs2_lt_t
          have ht2 : v C.t < v C.t ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_right ht0 h1_lt_t
          have h6_lt_t2 : v C.s ^ 6 < v C.t ^ 2 := by
            have : (v C.s ^ 3) ^ 2 < v C.t ^ 2 := by
              rw [sq, sq]; exact mul_lt_mul'' hgt hgt zero_le zero_le
            rwa [← pow_mul] at this
          have hrest : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
              C.r * C.t * W.a₁) < v (C.t ^ 2) := by
            rw [map_pow]
            refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
            · refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
              · refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
                · refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
                  · refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
                    · exact ha₆.trans_lt (h1_lt_t.trans ht2)
                    · rw [map_mul, hr]
                      exact (mul_le_of_le_one_right zero_le ha₄).trans_lt (hs2_lt_t.trans ht2)
                  · rw [map_mul, map_pow, hr, ← pow_mul]
                    exact (mul_le_of_le_one_right zero_le ha₂).trans_lt
                      ((hs5.trans hs6).trans h6_lt_t2)
                · rw [map_pow, hr, ← pow_mul]; exact h6_lt_t2
              · rw [map_mul]
                exact (mul_le_of_le_one_right zero_le ha₃).trans_lt ht2
            · rw [map_mul, map_mul, hr]
              calc v C.s ^ 2 * v C.t * v W.a₁ ≤ v C.s ^ 2 * v C.t * 1 := by gcongr
                _ = v C.s ^ 2 * v C.t := mul_one _
                _ < v C.t * v C.t := mul_lt_mul_of_pos_right hs2_lt_t ht0
                _ = v C.t ^ 2 := (sq _).symm
          have h6' : W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
              C.r * C.t * W.a₁ = (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
              C.r * C.t * W.a₁) - C.t ^ 2 := by ring
          rw [h6'] at h6
          have heq' : v ((W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
              C.r * C.t * W.a₁) - C.t ^ 2) = v (C.t ^ 2) := by
            rw [sub_eq_add_neg, v.map_add_eq_of_lt_right (by simpa using hrest), Valuation.map_neg]
          rw [heq', map_pow] at h6
          exact not_lt_of_ge h6 (h1_lt_t.trans ht2)
      have hrest : v (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ -
          2 * C.s * C.t) < v (3 * C.r ^ 2) := by
        rw [map_mul, hv3, one_mul, map_pow, hr, ← pow_mul]
        refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
        · refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
          · refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
            · refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
              · exact ha₄.trans_lt (hs.trans (hs2.trans (hs3.trans hs4)))
              · rw [map_mul]
                exact (mul_le_of_le_one_right zero_le ha₃).trans_lt (hs2.trans (hs3.trans hs4))
            · rw [map_mul, map_mul, hr]
              calc v 2 * v C.s ^ 2 * v W.a₂ ≤ 1 * v C.s ^ 2 * 1 := by gcongr
                _ = v C.s ^ 2 := by simp
                _ < v C.s ^ 4 := hs3.trans hs4
          · rw [map_mul]
            refine (mul_le_of_le_one_right zero_le ha₁).trans_lt ?_
            refine (v.map_add _ _).trans_lt (max_lt (ht.symm ▸ hs4) ?_)
            rw [map_mul, hr, ← pow_succ]
            exact hs4
        · rw [map_mul, map_mul, ht]
          calc v 2 * v C.s * v C.s ^ 3 = v 2 * v C.s ^ 4 := by rw [mul_assoc, ← pow_succ']
            _ < 1 * v C.s ^ 4 := mul_lt_mul_of_pos_right hv2_lt (pow_pos hs0 4)
            _ = v C.s ^ 4 := one_mul _
      have h4' : W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ + 3 * C.r ^ 2 -
          2 * C.s * C.t = 3 * C.r ^ 2 + (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ -
          (C.t + C.r * C.s) * W.a₁ - 2 * C.s * C.t) := by ring
      rw [h4', val_add_eq_left hrest, map_mul, hv3, one_mul, map_pow, hr, ← pow_mul] at h4
      exact not_lt_of_ge h4 (hs.trans (hs2.trans (hs3.trans hs4)))
    have hr : v C.r ≤ 1 := by
      have h3r : v (3 * C.r) ≤ 1 := by
        have : 3 * C.r = (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) - W.a₂ + C.s * W.a₁ + C.s ^ 2 := by
          ring
        rw [this]
        refine (v.map_add _ _).trans (max_le ?_ ?_)
        · refine (v.map_add _ _).trans (max_le ?_ ?_)
          · exact (v.map_sub _ _).trans (max_le h2 ha₂)
          · rw [map_mul]; exact mul_le_one₀ hs zero_le ha₁
        · rw [map_pow]; exact pow_le_one₀ zero_le hs
      rwa [map_mul, hv3, one_mul] at h3r
    exact ⟨hr, hs, ht_of_hr hr⟩

/-- Two minimal Weierstrass equations for an elliptic curve over a DVR differ by a variable change
  with `u ∈ Rˣ` and `r, s, t ∈ R`. -/
lemma exists_integral_variableChange_of_isMinimal {W : WeierstrassCurve K} [hE : W.IsElliptic]
    {C : VariableChange K} [hW : IsMinimal R W] [hCW : IsMinimal R (C • W)] :
    ∃ CR : VariableChange R, CR.map (algebraMap R K) = C := by
  set v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have h1 : valuation_Δ_aux R (C • W) ≤ valuation_Δ_aux R W := by
    by_contra hlt
    push Not at hlt
    have hle := hW.val_Δ_maximal.2 (inferInstance : IsIntegral R (C • W))
      (by simpa [one_smul] using hlt.le)
    exact not_lt_of_ge (by simpa [one_smul] using hle) hlt
  have h2 : valuation_Δ_aux R W ≤ valuation_Δ_aux R (C • W) := by
    by_contra hlt
    push Not at hlt
    have hinv : IsIntegral R (C⁻¹ • (C • W)) := by
      simpa [inv_smul_smul] using (inferInstance : IsIntegral R W)
    have hle := hCW.val_Δ_maximal.2 hinv (by simpa [one_smul, inv_smul_smul] using hlt.le)
    exact not_lt_of_ge (by simpa [one_smul, inv_smul_smul] using hle) hlt
  have hΔ : v (C • W).Δ = v W.Δ := by
    have heq : (valuation_Δ_aux R (C • W) : WithZero (Multiplicative ℤ)) =
        (valuation_Δ_aux R W : WithZero (Multiplicative ℤ)) :=
      congrArg Subtype.val (le_antisymm h1 h2)
    simpa [valuation_Δ_aux_eq_of_isIntegral] using heq
  have hu : v (C.u : K) = 1 := by
    have hΔ0 : v W.Δ ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact (W.isElliptic_iff.mp hE).ne_zero
    have hpow : (v (C.u : K))⁻¹ ^ 12 = 1 := by
      rw [variableChange_Δ, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀] at hΔ
      exact mul_right_cancel₀ hΔ0 (by rw [hΔ, one_mul])
    have hpow' : v (C.u : K) ^ 12 = 1 := inv_eq_one.mp (by rw [← inv_pow]; exact hpow)
    rcases lt_trichotomy (v (C.u : K)) 1 with hlt | heq | hgt
    · exfalso
      have : v (C.u : K) ^ 12 < 1 ^ 12 := pow_lt_pow_left₀ hlt zero_le (by norm_num)
      rw [hpow', one_pow] at this
      exact lt_irrefl _ this
    · exact heq
    · exfalso
      have : (1 : WithZero (Multiplicative ℤ)) ^ 12 < v (C.u : K) ^ 12 :=
        pow_lt_pow_left₀ hgt zero_le (by norm_num)
      rw [hpow', one_pow] at this
      exact lt_irrefl _ this
  obtain ⟨uR, huR⟩ := (val_eq_one_iff_exists_unit (R := R) (C.u : K)).mp hu
  obtain ⟨hr, hs, ht⟩ := val_rst_le_one_of_isIntegral (R := R) (W := W) (C := C) hu
  obtain ⟨rR, hrR⟩ := (val_le_one_iff_mem_range (R := R) C.r).mp hr
  obtain ⟨sR, hsR⟩ := (val_le_one_iff_mem_range (R := R) C.s).mp hs
  obtain ⟨tR, htR⟩ := (val_le_one_iff_mem_range (R := R) C.t).mp ht
  refine ⟨⟨uR, rR, sR, tR⟩, ?_⟩
  ext
  · exact huR
  · exact hrR
  · exact hsR
  · exact htR

/-- Bijection on affine nonsingular points induced by a `VariableChange` over a field. -/
lemma card_point_variableChange_eq {F : Type*} [Field F] (W : WeierstrassCurve F)
    (C : VariableChange F) :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  have hns : ∀ (C : VariableChange F) (W : WeierstrassCurve F) (x y : F),
      (C • W).toAffine.Nonsingular x y →
        W.toAffine.Nonsingular (C.u ^ 2 * x + C.r) (C.u ^ 3 * y + C.s * C.u ^ 2 * x + C.t) := by
    intro C W x y h
    rw [WeierstrassCurve.Affine.nonsingular_iff_variableChange] at h ⊢
    set W0 := VariableChange.mk 1 (C.u ^ 2 * x + C.r) 0 (C.u ^ 3 * y + C.s * C.u ^ 2 * x + C.t) • W
    set D : VariableChange F := ⟨C.u, 0, C.s, 0⟩
    have hcomp : VariableChange.mk 1 x 0 y * C = D *
        VariableChange.mk 1 (C.u ^ 2 * x + C.r) 0 (C.u ^ 3 * y + C.s * C.u ^ 2 * x + C.t) := by
      ext <;> simp [D, VariableChange.mul_def] <;> ring
    have hsmul : VariableChange.mk 1 x 0 y • (C • W) = D • W0 := by
      rw [← mul_smul, hcomp, mul_smul]
    rw [hsmul] at h
    rw [WeierstrassCurve.Affine.nonsingular_zero] at h ⊢
    simp only [D, variableChange_a₆, variableChange_a₃, variableChange_a₄, zero_mul, mul_zero,
      add_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0)] at h
    have hu0 : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := C.u⁻¹.ne_zero
    have ha6 : W0.a₆ = 0 := (mul_eq_zero.mp h.1).resolve_left (pow_ne_zero 6 hu0)
    refine ⟨ha6, ?_⟩
    rcases h.2 with ha3 | ha4
    · left
      intro h0
      exact ha3 (by rw [h0, mul_zero])
    · by_cases h3 : W0.a₃ = 0
      · right
        intro h4
        exact ha4 (by rw [h3, h4]; ring)
      · exact Or.inl h3
  refine Nat.card_congr
    { toFun := fun P => match P with
        | .zero => .zero
        | .some x y h => .some _ _ (hns C W x y h)
      invFun := fun P => match P with
        | .zero => .zero
        | .some x y h => .some _ _ (by
            have h' := hns C⁻¹ (C • W) x y (by simpa [inv_smul_smul] using h)
            exact h')
      left_inv := fun P => by
        cases P with
        | zero => rfl
        | some x y h =>
          simp only [WeierstrassCurve.Affine.Point.some.injEq, VariableChange.inv_def,
            Units.val_inv_eq_inv_val]
          constructor <;> field_simp [C.u.ne_zero] <;> ring
      right_inv := fun P => by
        cases P with
        | zero => rfl
        | some x y h =>
          simp only [WeierstrassCurve.Affine.Point.some.injEq, VariableChange.inv_def,
            Units.val_inv_eq_inv_val]
          constructor <;> field_simp [C.u.ne_zero] <;> ring }

/-- Two minimal Weierstrass equations of the same elliptic curve over a discrete valuation ring:
  good reduction of one is good reduction of the other, and the two reductions have the same
  number of points. This compares the good Euler factors independently of the model. -/
lemma goodReduction_of_isMinimal {W : WeierstrassCurve K} [hE : W.IsElliptic]
    {C : VariableChange K} [hW : IsMinimal R W] [hCW : IsMinimal R (C • W)] :
    (W.HasGoodReduction R ↔ (C • W).HasGoodReduction R) ∧
      Nat.card ((C • W).reduction R).toAffine.Point =
        Nat.card (W.reduction R).toAffine.Point := by
  obtain ⟨CR, hCR⟩ := exists_integral_variableChange_of_isMinimal (R := R) (W := W) (C := C)
  have hIM : integralModel R (C • W) = CR • integralModel R W := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
    change (integralModel R (C • W)).baseChange K =
      (CR • integralModel R W).map (algebraMap R K)
    rw [baseChange_integralModel_eq, ← WeierstrassCurve.map_variableChange, hCR]
    exact congrArg (C • ·) (baseChange_integralModel_eq R W).symm
  set Cκ : VariableChange (ResidueField R) := CR.map (residue R)
  have hred : (C • W).reduction R = Cκ • W.reduction R := by
    simp only [reduction, hIM, ← WeierstrassCurve.map_variableChange, Cκ]
  have hcard : Nat.card ((C • W).reduction R).toAffine.Point =
      Nat.card (W.reduction R).toAffine.Point := by
    rw [hred]
    exact card_point_variableChange_eq (W.reduction R) Cκ
  have hu : valuation K (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) = 1 :=
    (val_eq_one_iff_exists_unit (R := R) (C.u : K)).mpr
      ⟨CR.u, congrArg (fun D => (D.u : K)) hCR⟩
  have hΔ : valuation K (IsDiscreteValuationRing.maximalIdeal R) (C • W).Δ =
      valuation K (IsDiscreteValuationRing.maximalIdeal R) W.Δ := by
    rw [variableChange_Δ, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu, inv_one,
      one_pow, one_mul]
  have hgood : W.HasGoodReduction R ↔ (C • W).HasGoodReduction R := by
    simp only [hasGoodReduction_iff, hW, hCW, true_and, hΔ]
  exact ⟨hgood, hcard⟩

/-- An integral Weierstrass equation with unit discriminant is minimal, and the valuation of its
  discriminant is `1`. -/
lemma isMinimal_of_isUnit_disc (W₀ : WeierstrassCurve R) (hΔ : IsUnit W₀.Δ) :
    IsMinimal R (W₀.map (algebraMap R K)) ∧
      valuation K (IsDiscreteValuationRing.maximalIdeal R) (W₀.map (algebraMap R K)).Δ = 1 := by
  have hint : IsIntegral R (W₀.map (algebraMap R K)) := ⟨⟨W₀, rfl⟩⟩
  have hval : valuation K (IsDiscreteValuationRing.maximalIdeal R)
      (W₀.map (algebraMap R K)).Δ = 1 := by
    rw [WeierstrassCurve.map_Δ]
    exact (val_eq_one_iff_exists_unit (R := R) _).mpr ⟨hΔ.unit, rfl⟩
  have hint1 : IsIntegral R ((1 : VariableChange K) • W₀.map (algebraMap R K)) := by
    rw [one_smul]
    exact hint
  have h1 : ((valuation_Δ_aux R ((1 : VariableChange K) • W₀.map (algebraMap R K))) :
      WithZero (Multiplicative ℤ)) = 1 := by
    rw [valuation_Δ_aux_eq_of_isIntegral, one_smul, hval]
  refine ⟨⟨⟨hint1, fun D _ _ => ?_⟩⟩, hval⟩
  show valuation_Δ_aux R (D • W₀.map (algebraMap R K)) ≤
    valuation_Δ_aux R ((1 : VariableChange K) • W₀.map (algebraMap R K))
  refine Subtype.coe_le_coe.mp ?_
  rw [h1]
  exact (valuation_Δ_aux R (D • W₀.map (algebraMap R K))).2

/-- The reduction of a minimal Weierstrass equation that comes from an integral equation is the
  image of the integral equation in the residue field. -/
lemma reduction_map_eq (W₀ : WeierstrassCurve R) [IsMinimal R (W₀.map (algebraMap R K))] :
    (W₀.map (algebraMap R K)).reduction R = W₀.map (residue R) := by
  have hIM : integralModel R (W₀.map (algebraMap R K)) = W₀ := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
    exact baseChange_integralModel_eq R (W₀.map (algebraMap R K))
  unfold reduction
  rw [hIM]

/-- The local polynomial of an elliptic curve `V` over the fraction field of a discrete valuation
  ring, computed on any integral model `W₀` with unit discriminant: it is `1 - a T + q T ^ 2`
  where `q` is the size of the residue field and `q + 1 - a` is the number of points of `W₀`
  over the residue field. -/
theorem localPolynomial_of_isUnit_disc (V : WeierstrassCurve K) [V.IsElliptic]
    (W₀ : WeierstrassCurve R) (hΔ : IsUnit W₀.Δ) (D : VariableChange K)
    (h : D • V = W₀.map (algebraMap R K)) :
    V.localPolynomial R =
      1 - Polynomial.C ((Nat.card (ResidueField R) : ℤ) + 1 -
          (Nat.card (W₀.map (residue R)).toAffine.Point : ℤ)) * Polynomial.X +
        Polynomial.C (Nat.card (ResidueField R) : ℤ) * Polynomial.X ^ 2 := by
  obtain ⟨hmin, hval⟩ := isMinimal_of_isUnit_disc (K := K) W₀ hΔ
  have hgood : (W₀.map (algebraMap R K)).HasGoodReduction R := ⟨hval⟩
  have hell : (W₀.map (algebraMap R K)).IsElliptic := by
    rw [← h]
    infer_instance
  have hEq : V.minimal R =
      ((V.exists_isMinimal R).choose * D⁻¹) • W₀.map (algebraMap R K) := by
    rw [← h, mul_smul, inv_smul_smul]
    rfl
  have key : ∀ (W₂ : WeierstrassCurve K) [IsMinimal R W₂],
      W₂ = ((V.exists_isMinimal R).choose * D⁻¹) • W₀.map (algebraMap R K) →
      W₂.HasGoodReduction R ∧ Nat.card (W₂.reduction R).toAffine.Point =
        Nat.card ((W₀.map (algebraMap R K)).reduction R).toAffine.Point := by
    intro W₂ _ hW₂
    subst hW₂
    obtain ⟨h1, h2⟩ := goodReduction_of_isMinimal (R := R) (W := W₀.map (algebraMap R K))
      (C := (V.exists_isMinimal R).choose * D⁻¹)
    exact ⟨h1.mp hgood, h2⟩
  obtain ⟨hg, hc⟩ := key (V.minimal R) hEq
  unfold WeierstrassCurve.localPolynomial
  rw [if_pos hg, hc, reduction_map_eq]
end MinimalInvariance

section Rationals
open IsDedekindDomain NumberField

/-- The residue field at the place of the rationals attached to a prime `p` is `ZMod p`. -/
lemma nonempty_residueField_equiv (P : Nat.Primes) :
    Nonempty (IsLocalRing.ResidueField
      ((Rat.HeightOneSpectrum.primesEquiv.symm P :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ) ≃+* ZMod (P : ℕ)) := by
  have key : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      Nonempty (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+*
        ZMod ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ)) := by
    intro v
    have : Fact (Nat.Prime ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ)) :=
      ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
    exact ⟨(IsLocalRing.ResidueField.mapEquiv
      (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv).trans
        PadicInt.residueField⟩
  have h := key (Rat.HeightOneSpectrum.primesEquiv.symm P)
  rwa [Equiv.apply_symm_apply] at h

/-- A Weierstrass curve over the integers, mapped to a ring and then along a ring homomorphism:
  there is only one ring homomorphism from the integers to a ring. -/
lemma map_intCast_map {A B : Type*} [CommRing A] [CommRing B] (W : WeierstrassCurve ℤ)
    (f : A →+* B) : (W.map (Int.castRingHom A)).map f = W.map (Int.castRingHom B) := by
  rw [WeierstrassCurve.map_map]
  congr 1
  exact RingHom.ext_int _ _

/-- Transport the equation and nonsingularity across a ring isomorphism to count points. -/
lemma card_point_map_ringEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    (V : WeierstrassCurve A) :
    Nat.card (V.map (e : A →+* B)).toAffine.Point = Nat.card V.toAffine.Point := by
  refine Nat.card_congr
    { toFun := fun P => match P with
        | .zero => .zero
        | .some x y h => .some (e.symm x) (e.symm y) <| by
            have hx : (e : A →+* B) (e.symm x) = x := e.apply_symm_apply x
            have hy : (e : A →+* B) (e.symm y) = y := e.apply_symm_apply y
            rw [← hx, ← hy] at h
            exact (WeierstrassCurve.Affine.map_nonsingular (W := V.toAffine)
              e.injective (e.symm x) (e.symm y)).mp h
      invFun := fun P => match P with
        | .zero => .zero
        | .some x y h => .some (e x) (e y) <|
            (WeierstrassCurve.Affine.map_nonsingular (W := V.toAffine)
              e.injective x y).mpr h
      left_inv := fun P => by cases P <;> simp
      right_inv := fun P => by cases P <;> simp }

/-- The local polynomial of an elliptic curve over the rationals at a prime `p` not dividing the
  discriminant of an integral model `W`: it is `1 - a T + p T ^ 2` where `p + 1 - a` is the number
  of points of `W` modulo `p`. -/
theorem localPolynomial_at_prime (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (W : WeierstrassCurve ℤ) (D : WeierstrassCurve.VariableChange ℚ)
    (h : D • E = W.map (Int.castRingHom ℚ)) (P : Nat.Primes)
    (hgood : ¬ ((P : ℕ) : ℤ) ∣ W.Δ) :
    (E.baseChange ((Rat.HeightOneSpectrum.primesEquiv.symm P :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletion ℚ)).localPolynomial
          ((Rat.HeightOneSpectrum.primesEquiv.symm P :
            HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ) =
      1 - Polynomial.C (((P : ℕ) : ℤ) + 1 -
          (Nat.card (W.map (Int.castRingHom (ZMod (P : ℕ)))).toAffine.Point : ℤ)) *
            Polynomial.X +
        Polynomial.C ((P : ℕ) : ℤ) * Polynomial.X ^ 2 := by
  set v : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm P
  obtain ⟨e⟩ := nonempty_residueField_equiv P
  have hP : Fact (Nat.Prime (P : ℕ)) := ⟨P.2⟩
  have hunit : IsUnit (W.map (Int.castRingHom (v.adicCompletionIntegers ℚ))).Δ := by
    rw [WeierstrassCurve.map_Δ, ← IsLocalRing.residue_ne_zero_iff_isUnit]
    intro h0
    apply hgood
    have h1 : e (IsLocalRing.residue _
        (Int.castRingHom (v.adicCompletionIntegers ℚ) W.Δ)) = 0 := by
      rw [h0, map_zero]
    rw [eq_intCast, map_intCast, map_intCast] at h1
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h1
  have hE : (D.map (algebraMap ℚ (v.adicCompletion ℚ))) •
      E.baseChange (v.adicCompletion ℚ) =
        (W.map (Int.castRingHom (v.adicCompletionIntegers ℚ))).map
          (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ)) := by
    change (D.map (algebraMap ℚ (v.adicCompletion ℚ))) •
      E.map (algebraMap ℚ (v.adicCompletion ℚ)) = _
    rw [WeierstrassCurve.map_variableChange, h, map_intCast_map, map_intCast_map]
  have hell : (E.baseChange (v.adicCompletion ℚ)).IsElliptic :=
    inferInstanceAs (E.map (algebraMap ℚ (v.adicCompletion ℚ))).IsElliptic
  rw [localPolynomial_of_isUnit_disc _ _ hunit _ hE]
  have hq : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = (P : ℕ) := by
    rw [Nat.card_congr e.toEquiv, Nat.card_zmod]
  have hpts : Nat.card ((W.map (Int.castRingHom (v.adicCompletionIntegers ℚ))).map
      (IsLocalRing.residue (v.adicCompletionIntegers ℚ))).toAffine.Point =
        Nat.card (W.map (Int.castRingHom (ZMod (P : ℕ)))).toAffine.Point := by
    rw [map_intCast_map, ← card_point_map_ringEquiv e, map_intCast_map]
  rw [hq, hpts]

/-- The coefficients of the L-function at the powers of a prime `p` not dividing the discriminant
  of an integral model: the coefficient at `p` is given by the point count of the model modulo `p`
  and the coefficients at the powers of `p` satisfy the usual recurrence of order two. -/
theorem LFunction_of_not_dvd_disc (E : WeierstrassCurve ℚ) [E.IsElliptic] (W : WeierstrassCurve ℤ)
    (D : WeierstrassCurve.VariableChange ℚ) (h : D • E = W.map (Int.castRingHom ℚ))
    (p : ℕ) (hp : p.Prime) (hgood : ¬ (p : ℤ) ∣ W.Δ) :
    E.LFunction p = (p : ℤ) + 1 -
        (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) ∧
      ∀ k : ℕ, E.LFunction (p ^ (k + 2)) =
        E.LFunction p * E.LFunction (p ^ (k + 1)) - (p : ℤ) * E.LFunction (p ^ k) := by
  have hpoly := localPolynomial_at_prime E W D h ⟨p, hp⟩ hgood
  have hpow : ∀ k, E.LFunction (p ^ k) = PowerSeries.coeff k
      ((E.baseChange ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes) :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletion ℚ)).localPowerSeries
          ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes) :
            HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ)) :=
    fun k ↦ LFunction_prime_pow E ⟨p, hp⟩ k
  have hmul : ((1 - Polynomial.C ((p : ℤ) + 1 -
      (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)) * Polynomial.X +
        Polynomial.C (p : ℤ) * Polynomial.X ^ 2 : Polynomial ℤ) : PowerSeries ℤ) *
      (E.baseChange ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes) :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletion ℚ)).localPowerSeries
          ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes) :
            HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ) = 1 := by
    unfold WeierstrassCurve.localPowerSeries
    rw [hpoly]
    refine PowerSeries.mul_invOfUnit _ 1 ?_
    simp
  obtain ⟨-, h1, hrec⟩ := coeff_of_quadratic_mul_eq_one _ _ _ hmul
  have hp1 : E.LFunction p = (p : ℤ) + 1 -
      (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) := by
    have h2 := hpow 1
    rw [pow_one] at h2
    rw [h2, h1]
  refine ⟨hp1, fun k ↦ ?_⟩
  rw [hpow (k + 2), hpow (k + 1), hpow k, hp1]
  exact hrec k
end Rationals
end OMABridge

namespace OMAAE

/-- Good reduction: at a prime not dividing the discriminant of an integral model, the local factor of Mathlib's L-function is given by the point count of that model modulo p. -/
theorem bridge (E : WeierstrassCurve ℚ) [E.IsElliptic] (W : WeierstrassCurve ℤ)
    (C : WeierstrassCurve.VariableChange ℚ) (h : C • E = W.map (Int.castRingHom ℚ))
    (p : ℕ) (hp : p.Prime) (hgood : ¬ (p : ℤ) ∣ W.Δ) :
    E.LFunction p = (p : ℤ) + 1 -
        (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) ∧
      ∀ k : ℕ, E.LFunction (p ^ (k + 2)) =
        E.LFunction p * E.LFunction (p ^ (k + 1)) - (p : ℤ) * E.LFunction (p ^ k) :=
  OMABridge.LFunction_of_not_dvd_disc E W C h p hp hgood
end OMAAE

namespace CongruentEulerBridge

open WeierstrassCurve NumberField IsDedekindDomain TunnellGaussian CongruentTraceAux Finset
open scoped Classical

private lemma c4_two_dichotomy {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    (2 : R) ∣ W.a₁ → (16 : R) ∣ W.c₄ := by
  rintro ⟨k, hk⟩
  refine ⟨(k ^ 2 + W.a₂) ^ 2 - 3 * (W.a₄ + k * W.a₃), ?_⟩
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, hk]
  ring

private lemma c4_not_two_dvd_of_not_dvd {R : Type*} [CommRing R] [IsDomain R]
    (W : WeierstrassCurve R) (h2p : Prime (2 : R)) (ha₁ : ¬ (2 : R) ∣ W.a₁) :
    ¬ (2 : R) ∣ W.c₄ := by
  intro hc
  have hrel : W.a₁ ^ 4 = W.c₄ - 2 * (4 * W.a₁ ^ 2 * W.a₂ + 8 * W.a₂ ^ 2 - 24 * W.a₄ - 12 * W.a₁ * W.a₃) := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring
  have h2a4 : (2 : R) ∣ W.a₁ ^ 4 := by
    rw [hrel]
    exact dvd_sub hc (dvd_mul_right 2 _)
  exact ha₁ (h2p.dvd_of_dvd_pow h2a4)

private lemma padic_val_int {p : ℕ} [Fact p.Prime] (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) = p) (m : ℤ) (hm : m ≠ 0) :
    Valued.v ((algebraMap ℚ (v.adicCompletion ℚ)) (m : ℚ)) =
      WithZero.exp (-(padicValInt p m : ℤ)) := by
  have hval : Valued.v ((algebraMap ℚ (v.adicCompletion ℚ)) (m : ℚ)) =
      v.valuation ℚ (m : ℚ) := v.valuedAdicCompletion_eq_valuation' (m : ℚ)
  rw [hval]
  have hv_ideal : v.asIdeal = Ideal.span {((p : ℤ) : 𝓞 ℚ)} := by
    have hnotu : ¬ IsUnit ((p : ℕ) : v.adicCompletionIntegers ℚ) := by
      have : Fact (Nat.Prime ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ)) :=
        ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
      set e : v.adicCompletionIntegers ℚ ≃+*
          ℤ_[((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ)] :=
        (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv
      intro hu
      have hu' : IsUnit (e ((p : ℕ) : v.adicCompletionIntegers ℚ)) := hu.map e
      rw [map_natCast, ← hv] at hu'
      have hmem : (((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) :
          ℤ_[((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ)]) ∈
          IsLocalRing.maximalIdeal _ := by
        rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.subset_span rfl
      exact (IsLocalRing.mem_maximalIdeal _).mp hmem hu'
    have hp_lt : v.intValuation ((p : ℤ) : 𝓞 ℚ) < 1 := by
      have hp_val_lt : Valued.v ((algebraMap ℚ (v.adicCompletion ℚ)) (p : ℚ)) < 1 := by
        have hle : Valued.v ((algebraMap ℚ (v.adicCompletion ℚ)) (p : ℚ)) ≤ 1 := by
          have : (algebraMap ℚ (v.adicCompletion ℚ)) (p : ℚ) =
              (((p : ℕ) : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) := by
            simp [map_natCast]
          rw [this]; exact ((p : ℕ) : v.adicCompletionIntegers ℚ).2
        refine lt_of_le_of_ne hle (fun h1 => hnotu ?_)
        have hp0 : (((p : ℕ) : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) ≠ 0 := by
          intro h0
          have : (algebraMap ℚ (v.adicCompletion ℚ)) (p : ℚ) = 0 := by simpa [map_natCast] using h0
          rw [this, map_zero] at h1; exact zero_ne_one h1
        have hinv : ((((p : ℕ) : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ))⁻¹ ∈
            v.adicCompletionIntegers ℚ := by
          change Valued.v (((((p : ℕ) : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ))⁻¹) ≤ 1
          rw [map_inv₀]
          have h1' : Valued.v ((((p : ℕ) : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ)) = 1 := by
            simpa [map_natCast] using h1
          rw [h1', inv_one]
        exact isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ hp0)⟩
      have hpv_eq : Valued.v ((algebraMap ℚ (v.adicCompletion ℚ)) (p : ℚ)) = v.valuation ℚ (p : ℚ) :=
        v.valuedAdicCompletion_eq_valuation' (p : ℚ)
      rw [hpv_eq] at hp_val_lt
      have hp' : (p : ℚ) = algebraMap (𝓞 ℚ) ℚ ((p : ℤ) : 𝓞 ℚ) := by simp
      rw [hp', HeightOneSpectrum.valuation_of_algebraMap] at hp_val_lt
      exact hp_val_lt
    have hp0 : ((p : ℤ) : 𝓞 ℚ) ≠ 0 := by
      exact_mod_cast (Fact.out : p.Prime).ne_zero
    have hle1 : v.intValuation ((p : ℤ) : 𝓞 ℚ) ≤ WithZero.exp (-1) := by
      rw [HeightOneSpectrum.intValuation_if_neg _ hp0] at hp_lt ⊢
      have hpos : 0 < (Associates.mk v.asIdeal).count
          (Associates.mk (Ideal.span {((p : ℤ) : 𝓞 ℚ)})).factors := by
        have := WithZero.exp_lt_exp.mp (show WithZero.exp (-(_ : ℤ)) < WithZero.exp 0 from hp_lt)
        omega
      exact WithZero.exp_le_exp.mpr (by omega)
    have hdvd : v.asIdeal ∣ Ideal.span {((p : ℤ) : 𝓞 ℚ)} := by
      have := (HeightOneSpectrum.intValuation_le_pow_iff_dvd v ((p : ℤ) : 𝓞 ℚ) 1).mp (by simpa using hle1)
      simpa using this
    have hle : Ideal.span {((p : ℤ) : 𝓞 ℚ)} ≤ v.asIdeal := Ideal.le_of_dvd hdvd
    refine le_antisymm ?_ hle
    intro x hx
    rw [Ideal.mem_span_singleton]
    set nx : ℤ := Rat.ringOfIntegersEquiv x
    have hnx : ((nx : ℤ) : 𝓞 ℚ) = x := by
      have := Rat.ringOfIntegersEquiv.symm_apply_apply x
      simpa [nx] using this
    by_cases hd : (p : ℤ) ∣ nx
    · obtain ⟨q, hq⟩ := hd
      refine ⟨(q : 𝓞 ℚ), ?_⟩
      rw [← hnx, hq]; push_cast; rfl
    · exfalso
      have hcop : IsCoprime (p : ℤ) nx :=
        ((Nat.prime_iff_prime_int.mp Fact.out).irreducible.coprime_iff_not_dvd).mpr hd
      obtain ⟨a, b, hab⟩ := hcop
      have h1 : ((a : 𝓞 ℚ) * ((p : ℤ) : 𝓞 ℚ) + (b : 𝓞 ℚ) * x) = 1 := by
        rw [← hnx]; exact_mod_cast hab
      have hmem1 : (1 : 𝓞 ℚ) ∈ v.asIdeal := by
        rw [← h1]
        exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ (hle (Ideal.subset_span rfl)))
          (v.asIdeal.mul_mem_left _ hx)
      exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem1 isUnit_one)
  have hm' : (m : ℚ) = algebraMap (𝓞 ℚ) ℚ (m : 𝓞 ℚ) := by simp
  rw [hm', HeightOneSpectrum.valuation_of_algebraMap]
  have hm0 : (m : 𝓞 ℚ) ≠ 0 := by exact_mod_cast hm
  rw [HeightOneSpectrum.intValuation_if_neg _ hm0]
  have hle_iff : ∀ k : ℕ, v.asIdeal ^ k ∣ Ideal.span {(m : 𝓞 ℚ)} ↔ (p : ℤ) ^ k ∣ m := by
    intro k
    rw [hv_ideal, Ideal.span_singleton_pow, Ideal.dvd_span_singleton, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨q, hq⟩
      have hq' : (m : ℚ) = (p : ℚ) ^ k * (q : ℚ) := by
        have := congrArg (algebraMap (𝓞 ℚ) ℚ) hq
        simpa using this
      refine ⟨Rat.ringOfIntegersEquiv q, ?_⟩
      have hqr : (q : ℚ) = (Rat.ringOfIntegersEquiv q : ℚ) := by
        simp [Rat.ringOfIntegersEquiv_apply_coe]
      rw [hqr] at hq'
      exact_mod_cast hq'
    · rintro ⟨r, hr⟩
      refine ⟨(r : 𝓞 ℚ), ?_⟩
      exact_mod_cast hr
  have hcount : ∀ k : ℕ, k ≤ (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {(m : 𝓞 ℚ)})).factors ↔
      (p : ℤ) ^ k ∣ m := by
    intro k
    rw [← hle_iff k, ← HeightOneSpectrum.intValuation_le_pow_iff_dvd,
      HeightOneSpectrum.intValuation_if_neg _ hm0, WithZero.exp_le_exp]
    omega
  have hpv : ∀ k : ℕ, k ≤ padicValInt p m ↔ (p : ℤ) ^ k ∣ m := fun k => by
    rw [padicValInt, ← Nat.cast_pow, Int.ofNat_dvd_left]
    exact (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr hm)).symm
  have heq : (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {(m : 𝓞 ℚ)})).factors =
      padicValInt p m :=
    le_antisymm ((hpv _).mpr ((hcount _).mp le_rfl)) ((hcount _).mpr ((hpv _).mp le_rfl))
  rw [heq]

private lemma congruent_localPolynomial_bad (n : ℕ) (hs : Squarefree n)
    (v : HeightOneSpectrum (𝓞 ℚ)) {p : ℕ} (hp : p.Prime)
    (hv : ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) = p)
    (hbad : p ∣ 2 * n) :
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩
    (E.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) = 1 := by
  intro E
  have : Fact p.Prime := ⟨hp⟩
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  let WK := E.baseChange K
  let W' := WK.minimal R
  have hn0 : n ≠ 0 := hs.ne_zero
  have hE_c4 : E.c₄ = (48 * (n : ℤ) ^ 2 : ℤ) := by
    simp only [E, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; push_cast; ring
  have hE_Δ : E.Δ = (64 * (n : ℤ) ^ 6 : ℤ) := by
    simp only [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]; push_cast; ring
  have hE_rel : E.c₄ ^ 3 = (1728 : ℚ) * E.Δ := by rw [hE_c4, hE_Δ]; push_cast; ring
  have hWK_rel : WK.c₄ ^ 3 = (1728 : K) * WK.Δ := by
    have := congrArg (algebraMap ℚ K) hE_rel
    simpa [WK, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ,
      map_mul, map_pow, map_ofNat] using this
  let C : WeierstrassCurve.VariableChange K := (WK.exists_isMinimal R).choose
  have hC : C • WK = W' := rfl
  have hW'_rel : W'.c₄ ^ 3 = (1728 : K) * W'.Δ := by
    rw [← hC, WeierstrassCurve.variableChange_c₄, WeierstrassCurve.variableChange_Δ,
      Units.val_inv_eq_inv_val]
    calc ((C.u : K)⁻¹ ^ 4 * WK.c₄) ^ 3 = (C.u : K)⁻¹ ^ 12 * WK.c₄ ^ 3 := by ring
      _ = (C.u : K)⁻¹ ^ 12 * ((1728 : K) * WK.Δ) := by rw [hWK_rel]
      _ = (1728 : K) * ((C.u : K)⁻¹ ^ 12 * WK.Δ) := by ring
  -- 1. Never multiplicative reduction: `c₄^3 = 1728 * Δ`.
  have hnot_mult : ¬ W'.HasMultiplicativeReduction R := by
    intro hm
    have hΔlt : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) W'.Δ < 1 :=
      hm.badReduction
    have hc4eq : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) W'.c₄ = 1 :=
      hm.multiplicativeReduction
    have h1728 : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (1728 : K) ≤ 1 := by
      have : (1728 : K) = algebraMap R K (1728 : R) := (map_ofNat (algebraMap R K) 1728).symm
      rw [this]
      exact HeightOneSpectrum.valuation_le_one (R := R) (K := K) _ _
    have hpow := congrArg (HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R)) hW'_rel
    rw [map_pow, map_mul, hc4eq, one_pow] at hpow
    have hlt : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (1728 : K) *
        HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) W'.Δ < 1 :=
      lt_of_le_of_lt (mul_le_mul' h1728 le_rfl) (by simpa using hΔlt)
    exact lt_irrefl 1 (hpow.symm ▸ hlt)
  -- 2. Never good reduction!
  have hnot_good : ¬ W'.HasGoodReduction R := by
    intro hg
    have hΔ1 : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) W'.Δ = 1 :=
      hg.goodReduction
    have hW'Δ_ne0 : W'.Δ ≠ 0 := by
      intro h0; rw [h0, map_zero] at hΔ1; exact zero_ne_one hΔ1
    have hW'Δ_unit : ∃ u : Rˣ, algebraMap R K u = W'.Δ :=
      (OMABridge.val_eq_one_iff_exists_unit (R := R) W'.Δ).mp hΔ1
    obtain ⟨uΔ, huΔ⟩ := hW'Δ_unit
    have hW'Δ_val : Valued.v W'.Δ = 1 := by
      have h1 : Valued.v W'.Δ ≤ 1 := by rw [← huΔ]; exact (uΔ : R).2
      have h2 : Valued.v (W'.Δ)⁻¹ ≤ 1 := by
        have hinv : (W'.Δ)⁻¹ = (((uΔ⁻¹ : Rˣ) : R) : K) := by
          apply mul_right_cancel₀ hW'Δ_ne0
          rw [inv_mul_cancel₀ hW'Δ_ne0, ← huΔ]
          symm
          change (((uΔ⁻¹ : Rˣ) : R) : K) * ((uΔ : R) : K) = 1
          rw [← MulMemClass.coe_mul, Units.inv_mul]
          rfl
        rw [hinv]; exact ((uΔ⁻¹ : Rˣ) : R).2
      have hne0 : Valued.v W'.Δ ≠ 0 := by simp [hW'Δ_ne0]
      rw [map_inv₀] at h2
      exact le_antisymm h1 (by rwa [inv_le_one₀ (zero_lt_iff.mpr hne0)] at h2)
    have hΔ_eq : WK.Δ = (C.u : K) ^ 12 * W'.Δ := by
      rw [← hC, WeierstrassCurve.variableChange_Δ, Units.val_inv_eq_inv_val,
        ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (Units.ne_zero C.u), one_pow, one_mul]
    have hval_WK : Valued.v WK.Δ = WithZero.exp (-(padicValInt p (64 * (n : ℤ) ^ 6) : ℤ)) := by
      have h1 : WK.Δ = (algebraMap ℚ K) ((64 * (n : ℤ) ^ 6 : ℤ) : ℚ) := by
        simp [WK, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, hE_Δ]
      rw [h1]
      exact padic_val_int v hv (64 * (n : ℤ) ^ 6) (by positivity)
    have hval_u12 : Valued.v ((C.u : K) ^ 12) = WithZero.exp (-(padicValInt p (64 * (n : ℤ) ^ 6) : ℤ)) := by
      rw [← hval_WK, hΔ_eq, map_mul, hW'Δ_val, mul_one]
    have hcu0 : Valued.v (C.u : K) ≠ 0 := by simp [Units.ne_zero]
    obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp hcu0
    have hk' : Valued.v (C.u : K) = WithZero.exp (Multiplicative.toAdd k) := by
      simpa [WithZero.exp] using hk.symm
    rw [map_pow, hk', ← WithZero.exp_nsmul, WithZero.exp_inj] at hval_u12
    have h12dvd : 12 ∣ padicValInt p (64 * (n : ℤ) ^ 6) := by
      have : (12 : ℤ) * Multiplicative.toAdd k = -(padicValInt p (64 * (n : ℤ) ^ 6) : ℤ) := by
        simpa [zsmul_eq_mul] using hval_u12
      omega
    have hpn_val : padicValNat p n ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have h2dvd : p ^ 2 ∣ n := (padicValNat_dvd_iff_le hn0).mpr hgt
      exact hp.not_isUnit (hs p (by rwa [sq] at h2dvd))
    have hp64 : padicValInt p (64 * (n : ℤ) ^ 6) = padicValNat p 64 + 6 * padicValNat p n := by
      have h1 : (64 * (n : ℤ) ^ 6) = ((64 * n ^ 6 : ℕ) : ℤ) := by push_cast; ring
      rw [h1, padicValInt.of_nat, padicValNat.mul (by positivity) (by positivity),
        padicValNat.pow]
    by_cases hp2 : p = 2
    · subst hp2
      have h64 : padicValNat 2 64 = 6 := by
        rw [show (64 : ℕ) = 2 ^ 6 by norm_num, padicValNat.prime_pow]
      rw [hp64, h64] at h12dvd
      have hn2 : padicValNat 2 n = 1 := by omega
      have hk1 : Multiplicative.toAdd k = -1 := by
        rw [hp64, h64, hn2] at hval_u12
        have : (12 : ℤ) * Multiplicative.toAdd k = -12 := by simpa [zsmul_eq_mul] using hval_u12
        omega
      have hval_c4 : Valued.v W'.c₄ = WithZero.exp (-2) := by
        have hc4_WK : Valued.v WK.c₄ = WithZero.exp (-(padicValInt 2 (48 * (n : ℤ) ^ 2) : ℤ)) := by
          have h1 : WK.c₄ = (algebraMap ℚ K) ((48 * (n : ℤ) ^ 2 : ℤ) : ℚ) := by
            simp [WK, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, hE_c4]
          rw [h1]
          exact padic_val_int v hv (48 * (n : ℤ) ^ 2) (by positivity)
        have h48 : padicValInt 2 (48 * (n : ℤ) ^ 2) = 6 := by
          have h1 : (48 * (n : ℤ) ^ 2) = ((48 * n ^ 2 : ℕ) : ℤ) := by push_cast; ring
          rw [h1, padicValInt.of_nat, padicValNat.mul (by positivity) (by positivity),
            padicValNat.pow, hn2]
          have : padicValNat 2 48 = 4 := by
            rw [show (48 : ℕ) = 2 ^ 4 * 3 by norm_num, padicValNat.mul (by positivity) (by positivity),
              padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by decide)]
          omega
        rw [← hC, WeierstrassCurve.variableChange_c₄, map_mul, map_pow,
          Units.val_inv_eq_inv_val, map_inv₀, hk', hk1, hc4_WK, h48]
        simp only [← WithZero.exp_neg, ← WithZero.exp_nsmul, ← WithZero.exp_add]
        norm_num
      let W0 : WeierstrassCurve R := WeierstrassCurve.integralModel R W'
      have hW0_c4 : (W0.c₄ : K) = W'.c₄ := by
        have h := congrArg WeierstrassCurve.c₄ (WeierstrassCurve.baseChange_integralModel_eq R W')
        simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄] at h
        exact h
      have h2_val : Valued.v ((2 : R) : K) = WithZero.exp (-1) := by
        have h := padic_val_int v hv 2 (by decide)
        have hp2 : padicValInt 2 2 = 1 := by
          rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, padicValInt.of_nat]
          exact padicValNat.self (by decide)
        rw [hp2] at h
        simpa [show ((2 : R) : K) = (2 : K) by rfl] using h
      have h2_irred : Prime (2 : R) := by
        have h2nu : ¬ IsUnit (2 : R) := by
          intro hu
          obtain ⟨u, hu'⟩ := hu
          have hinv : Valued.v (((u⁻¹ : Rˣ) : R) : K) ≤ 1 := ((u⁻¹ : Rˣ) : R).2
          have hm : Valued.v (((u⁻¹ : Rˣ) : R) : K) * Valued.v ((2 : R) : K) = 1 := by
            rw [← map_mul, ← MulMemClass.coe_mul, ← hu', Units.inv_mul]
            simp
          have h1 : (1 : WithZero (Multiplicative ℤ)) ≤ WithZero.exp (-1) := by
            calc (1 : WithZero (Multiplicative ℤ))
                = Valued.v (((u⁻¹ : Rˣ) : R) : K) * Valued.v ((2 : R) : K) := hm.symm
              _ ≤ 1 * WithZero.exp (-1) := mul_le_mul' hinv (le_of_eq h2_val)
              _ = WithZero.exp (-1) := one_mul _
          have : (0 : ℤ) ≤ -1 := WithZero.exp_le_exp.mp h1
          omega
        rw [← irreducible_iff_prime]
        refine ⟨h2nu, fun a b hab => ?_⟩
        have hvab := congrArg (fun r : R => Valued.v (r : K)) hab
        rw [MulMemClass.coe_mul, map_mul, h2_val] at hvab
        have ha_le : Valued.v (a : K) ≤ 1 := a.2
        have hb_le : Valued.v (b : K) ≤ 1 := b.2
        by_contra hne
        push Not at hne
        have ha_lt : Valued.v (a : K) < 1 := lt_of_le_of_ne ha_le (fun h1 => hne.1 (by
          have ha0 : (a : K) ≠ 0 := fun h0 => by simp [h0] at h1
          have hinv : (a : K)⁻¹ ∈ R := by
            change Valued.v (a : K)⁻¹ ≤ 1; rw [map_inv₀, h1, inv_one]
          exact isUnit_iff_exists_inv.mpr ⟨⟨(a : K)⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ ha0)⟩))
        have hb_lt : Valued.v (b : K) < 1 := lt_of_le_of_ne hb_le (fun h1 => hne.2 (by
          have hb0 : (b : K) ≠ 0 := fun h0 => by simp [h0] at h1
          have hinv : (b : K)⁻¹ ∈ R := by
            change Valued.v (b : K)⁻¹ ≤ 1; rw [map_inv₀, h1, inv_one]
          exact isUnit_iff_exists_inv.mpr ⟨⟨(b : K)⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ hb0)⟩))
        have ha_le1 : Valued.v (a : K) ≤ WithZero.exp (-1) := by
          rcases eq_or_ne (Valued.v (a : K)) 0 with h0 | h0
          · rw [h0]; exact zero_le
          · obtain ⟨ja, hja⟩ := WithZero.ne_zero_iff_exists.mp h0
            have hja' : Valued.v (a : K) = WithZero.exp (Multiplicative.toAdd ja) := by
              simpa [WithZero.exp] using hja.symm
            rw [hja'] at ha_lt ⊢
            have : Multiplicative.toAdd ja < 0 := WithZero.exp_lt_exp.mp ha_lt
            exact WithZero.exp_le_exp.mpr (by omega)
        have hb_le1 : Valued.v (b : K) ≤ WithZero.exp (-1) := by
          rcases eq_or_ne (Valued.v (b : K)) 0 with h0 | h0
          · rw [h0]; exact zero_le
          · obtain ⟨jb, hjb⟩ := WithZero.ne_zero_iff_exists.mp h0
            have hjb' : Valued.v (b : K) = WithZero.exp (Multiplicative.toAdd jb) := by
              simpa [WithZero.exp] using hjb.symm
            rw [hjb'] at hb_lt ⊢
            have : Multiplicative.toAdd jb < 0 := WithZero.exp_lt_exp.mp hb_lt
            exact WithZero.exp_le_exp.mpr (by omega)
        have hmul_le : Valued.v (a : K) * Valued.v (b : K) ≤ WithZero.exp (-2) := by
          calc Valued.v (a : K) * Valued.v (b : K)
              ≤ WithZero.exp (-1) * WithZero.exp (-1) := mul_le_mul' ha_le1 hb_le1
            _ = WithZero.exp (-2) := by rw [← WithZero.exp_add]; norm_num
        rw [← hvab] at hmul_le
        have : (-1 : ℤ) ≤ -2 := WithZero.exp_le_exp.mp hmul_le
        omega
      by_cases h2a1 : (2 : R) ∣ W0.a₁
      · obtain ⟨q, hq⟩ := c4_two_dichotomy W0 h2a1
        have hle4 : Valued.v W'.c₄ ≤ WithZero.exp (-4) := by
          rw [← hW0_c4, hq, MulMemClass.coe_mul, map_mul]
          have h16 : Valued.v ((16 : R) : K) = WithZero.exp (-4) := by
            have : ((16 : R) : K) = ((2 : R) : K) ^ 4 := by
              rw [show (16 : R) = 2 ^ 4 by norm_num]
              exact map_pow (algebraMap R K) 2 4
            rw [this, map_pow, h2_val, ← WithZero.exp_nsmul]; norm_num
          rw [h16]
          exact mul_le_of_le_one_right zero_le q.2
        rw [hval_c4] at hle4
        have : (-2 : ℤ) ≤ -4 := WithZero.exp_le_exp.mp hle4
        omega
      · apply c4_not_two_dvd_of_not_dvd W0 h2_irred h2a1
        have hmem : ((W0.c₄ : K) / ((2 : R) : K)) ∈ R := by
          change Valued.v ((W0.c₄ : K) / ((2 : R) : K)) ≤ 1
          rw [map_div₀, hW0_c4, hval_c4, h2_val, ← WithZero.exp_sub]
          exact WithZero.exp_le_exp.mpr (by norm_num)
        refine ⟨⟨(W0.c₄ : K) / ((2 : R) : K), hmem⟩, Subtype.ext ?_⟩
        change (W0.c₄ : K) = ((2 : R) : K) * ((W0.c₄ : K) / ((2 : R) : K))
        have h20 : ((2 : R) : K) ≠ 0 := by
          intro h0; rw [h0, map_zero] at h2_val; exact WithZero.zero_ne_coe h2_val
        exact (mul_div_cancel₀ _ h20).symm
    · have hpn : p ∣ n := (hp.dvd_mul.mp hbad).resolve_left
        (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
      have h64 : padicValNat p 64 = 0 := padicValNat.eq_zero_of_not_dvd (fun hd =>
        hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 6 from hd))))
      have hn1 : 1 ≤ padicValNat p n := one_le_padicValNat_of_dvd hn0 hpn
      rw [hp64, h64] at h12dvd
      omega
  unfold WeierstrassCurve.localPolynomial
  change (if W'.HasGoodReduction R then _ else if W'.HasSplitMultiplicativeReduction R then _
    else if W'.HasMultiplicativeReduction R then _ else 1) = 1
  rw [if_neg hnot_good, if_neg (fun hs => hnot_mult hs.toHasMultiplicativeReduction), if_neg hnot_mult]

set_option maxHeartbeats 2400000 in
/-- Recover the coefficients of the twist from the real parts of the primary sums.
The local Euler factor at 2 is one, and the primary sums vanish at even indices. -/
theorem congruent_gaussian (n : ℕ) (hs : Squarefree n) (m : ℕ) :
    (⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ).LFunction m =
      jacobiSym n m * (∑ z ∈ (shell_finite m).toFinset, z).re := by
  let mass (u : ℕ) := ∑ z ∈ (shell_finite u).toFinset, z
  let twistSign (n m : ℕ) : ℤ := if Odd m then jacobiSym n m else 0

  have twistSign_one (n : ℕ) : twistSign n 1 = 1 := by simp [twistSign]

  have twistSign_mul (n a b : ℕ) : twistSign n (a*b) = twistSign n a * twistSign n b := by
    by_cases ha : Odd a <;> by_cases hb : Odd b <;> simp [twistSign, Nat.odd_mul, ha, hb]
    exact jacobiSym.mul_right' _ (fun e => by simp [e] at ha) (fun e => by simp [e] at hb)

  have twistSign_pow (n a k : ℕ) : twistSign n (a^k) = twistSign n a ^ k := by
    induction k with
    | zero => simp [twistSign_one]
    | succ k ih => rw [pow_succ,twistSign_mul,ih,pow_succ]

  have twistSign_prime (n : ℕ) (p : Nat.Primes) [Fact p.val.Prime] (hp : p.val ≠ 2) :
      twistSign n p.val = quadraticChar (ZMod p.val) (n : ZMod p.val) := by
    have ho : Odd p.val := Nat.odd_iff.mpr (p.property.eq_two_or_odd.resolve_left hp)
    dsimp only [twistSign]
    rw [if_pos ho, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym]
    simp

  have twistSign_bad (n : ℕ) (p : Nat.Primes) (hp : p.val ∣ 2*n) : twistSign n p.val = 0 := by
    let : Fact p.val.Prime := ⟨p.property⟩
    by_cases h : p.val = 2
    · simp [twistSign,h]
    · have hd : p.val ∣ n := (p.property.dvd_mul.mp hp).resolve_left
        (fun e => h ((Nat.prime_dvd_prime_iff_eq p.property Nat.prime_two).mp e))
      rw [twistSign_prime n p h, (ZMod.natCast_eq_zero_iff n _).mpr hd, quadraticChar_zero]

  let gaussCoeff (n m : ℕ) : ℂ := (twistSign n m:ℂ) * ((mass m).re : ℂ)

  let curveTrace (n : ℕ) (p : Nat.Primes) : ℤ :=
    letI : NeZero p.val := ⟨p.property.ne_zero⟩
    (p.val:ℤ) - (univ.filter (fun xy : ZMod p.val × ZMod p.val =>
      xy.2^2 = xy.1^3 - (n : ZMod p.val)^2 * xy.1)).card

  have gaussCoeff_prime (n : ℕ) (p : Nat.Primes) (hp : ¬ p.val ∣ 2*n) :
      gaussCoeff n p.val = (curveTrace n p : ℂ) := by
    let : Fact p.val.Prime := ⟨p.property⟩
    have hp2 : p.val ≠ 2 := fun h => hp (h ▸ dvd_mul_right _ _)
    have hpn : ¬ p.val ∣ n := fun h => hp (dvd_mul_of_dvd_right h 2)
    unfold gaussCoeff
    rw [twistSign_prime n p hp2,TunnellSplitMass.trace_mass_odd p hp2]
    simpa only [curveTrace,Int.cast_mul,Nat.cast_one,one_pow,one_mul] using congrArg (fun z : ℤ => (z:ℂ)) (traceOfFrobenius_twist n p hp2 hpn).symm

  have gaussCoeff_rec (n : ℕ) (p : Nat.Primes) (hp : ¬ p.val ∣ 2*n) (k : ℕ) :
      gaussCoeff n (p.val^(k+2)) = gaussCoeff n p.val * gaussCoeff n (p.val^(k+1)) -
        (p.val : ℂ)*gaussCoeff n (p.val^k) := by
    let : Fact p.val.Prime := ⟨p.property⟩
    have hp2 : p.val ≠ 2 := fun h => hp (h ▸ dvd_mul_right _ _)
    have hpn : ¬ p.val ∣ n := fun h => hp (dvd_mul_of_dvd_right h 2)
    have hs : ((twistSign n p.val : ℤ):ℂ)^2 = 1 := by
      rw [twistSign_prime n p hp2]; exact_mod_cast quadraticChar_sq_one ((ZMod.natCast_eq_zero_iff n p.val).not.mpr hpn)
    simp only [gaussCoeff,twistSign_pow,Int.cast_pow,mass,coefficient_prime_power p.val p.property hp2 k,
      Int.cast_sub,Int.cast_mul,Int.cast_natCast]
    linear_combination -((twistSign n p.val:ℂ)^k*p.val*((mass (p.val^k)).re:ℂ))*hs

  let E : WeierstrassCurve ℚ := ⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩
  let W : WeierstrassCurve ℤ := ⟨0, 0, 0, -((n : ℤ) ^ 2), 0⟩
  have hE_ell : E.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff]
    have hΔ : E.Δ = 64 * (n : ℚ) ^ 6 := by
      simp [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
    rw [hΔ]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero 6 (Nat.cast_ne_zero.mpr hs.ne_zero)))
  let g : ArithmeticFunction ℤ :=
    ⟨fun m => twistSign n m * (mass m).re, by simp [twistSign]⟩
  have hg_cast : ∀ k, (g k : ℂ) = gaussCoeff n k := fun k => by
    simp [g, gaussCoeff]
  have hmultE := OMAHecke.isMultiplicative_LFunction E
  have hmultg : g.IsMultiplicative := by
    refine ⟨by simp [g, twistSign_one, mass, mass_one], fun {a b} hab => ?_⟩
    change twistSign n (a * b) * (mass (a * b)).re =
      (twistSign n a * (mass a).re) * (twistSign n b * (mass b).re)
    rw [twistSign_mul, coefficient_mul hab]
    ring
  have key : E.LFunction = g := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ hmultE _ hmultg]
    intro p k hp
    have : Fact p.Prime := ⟨hp⟩
    let P : Nat.Primes := ⟨p, hp⟩
    let v : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm P
    have hv' : ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) = p := by
      dsimp only [v]; rw [Equiv.apply_symm_apply]
    by_cases hbad : p ∣ 2 * n
    · rcases k with _ | j
      · rw [pow_zero, hmultE.map_one, hmultg.map_one]
      · have hpoly := congruent_localPolynomial_bad n hs v hp hv' hbad
        have hL := OMABridge.LFunction_prime_pow E P (j + 1)
        have hps : (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ) = 1 := by
          unfold WeierstrassCurve.localPowerSeries
          rw [hpoly, Polynomial.coe_one]
          have h1 := PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp)
          rwa [one_mul] at h1
        rw [hL]
        change PowerSeries.coeff (j + 1) ((E.baseChange (v.adicCompletion ℚ)).localPowerSeries
          (v.adicCompletionIntegers ℚ)) = g (p ^ (j + 1))
        rw [hps, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero j)]
        change 0 = twistSign n (p ^ (j + 1)) * (mass (p ^ (j + 1))).re
        rw [twistSign_pow, twistSign_bad n P hbad, zero_pow (Nat.succ_ne_zero j), zero_mul]
    · have hp2 : p ≠ 2 := fun h => hbad (h ▸ dvd_mul_right _ _)
      have hpn : ¬ p ∣ n := fun h => hbad (dvd_mul_of_dvd_right h 2)
      have hW_Δ : W.Δ = 64 * (n : ℤ) ^ 6 := by
        simp [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
          WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
      have hndvdΔ : ¬ (p : ℤ) ∣ W.Δ := by
        rw [hW_Δ]
        intro hd
        have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        rcases hpZ.dvd_or_dvd hd with hd | hd
        · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
            (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 6 by exact_mod_cast hd)))
        · exact hpn (by exact_mod_cast hpZ.dvd_of_dvd_pow hd)
      have hEW : (1 : WeierstrassCurve.VariableChange ℚ) • E = W.map (Int.castRingHom ℚ) := by
        rw [one_smul]; ext <;> simp [E, W]
      have hbr := OMAAE.bridge E W 1 hEW p hp hndvdΔ
      -- Match `p + 1 - Nat.card (W mod p)` with `curveTrace n P`
      have htrace : E.LFunction p = curveTrace n P := by
        rw [hbr.1]
        let Wp := W.map (Int.castRingHom (ZMod p))
        have hWp_ell : Wp.IsElliptic := by
          rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ, eq_intCast]
          exact isUnit_iff_ne_zero.mpr (fun h0 => hndvdΔ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0))
        let eqv : Wp.toAffine.Point ≃ Option {xy : ZMod p × ZMod p //
            xy.2 ^ 2 = xy.1 ^ 3 - (n : ZMod p) ^ 2 * xy.1} :=
          { toFun := fun Q => match Q with
              | .zero => none
              | .some x y h => some ⟨(x, y), by
                  have he := h.1
                  rw [WeierstrassCurve.Affine.equation_iff] at he
                  simp only [Wp, W, WeierstrassCurve.toAffine, WeierstrassCurve.map_a₁,
                    WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
                    WeierstrassCurve.map_a₆, map_zero, map_neg, map_pow, map_natCast] at he
                  linear_combination he⟩
            invFun := fun o => match o with
              | none => .zero
              | some ⟨(x, y), h⟩ => .some x y (by
                  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
                  simp only [Wp, W, WeierstrassCurve.toAffine, WeierstrassCurve.map_a₁,
                    WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
                    WeierstrassCurve.map_a₆, map_zero, map_neg, map_pow, map_natCast]
                  refine ⟨by linear_combination h, ?_⟩
                  by_cases hy : y = 0
                  · left
                    have hx : x * (x - (n : ZMod p)) * (x + (n : ZMod p)) = 0 := by
                      linear_combination -h + hy * y
                    have h2z : (2 : ZMod p) ≠ 0 := by
                      intro h2; exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
                        ((ZMod.natCast_eq_zero_iff 2 p).mp h2))
                    have hnz : (n : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff n p).not.mpr hpn
                    rcases mul_eq_zero.mp hx with h0 | h0
                    · rcases mul_eq_zero.mp h0 with rfl | h0
                      · simp [hnz]
                      · have hxn : x = (n : ZMod p) := sub_eq_zero.mp h0
                        rw [hxn]
                        intro heq
                        exact mul_ne_zero h2z (pow_ne_zero 2 hnz) (by linear_combination -heq)
                    · have hxn : x = -(n : ZMod p) := eq_neg_of_add_eq_zero_left h0
                      rw [hxn]
                      intro heq
                      exact mul_ne_zero h2z (pow_ne_zero 2 hnz) (by linear_combination -heq)
                  · right
                    have h2z : (2 : ZMod p) ≠ 0 := by
                      intro h2; exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
                        ((ZMod.natCast_eq_zero_iff 2 p).mp h2))
                    intro heq
                    exact mul_ne_zero h2z hy (by linear_combination heq))
            left_inv := fun Q => by cases Q <;> rfl
            right_inv := fun o => by rcases o with _ | ⟨⟨x, y⟩, h⟩ <;> rfl }
        rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_subtype]
        unfold curveTrace
        change (p : ℤ) + 1 - (((Finset.univ.filter (fun xy : ZMod p × ZMod p =>
          xy.2 ^ 2 = xy.1 ^ 3 - (n : ZMod p) ^ 2 * xy.1)).card + 1 : ℕ) : ℤ) = _
        push_cast; ring
      have h1 : E.LFunction p = g p := by
        apply Int.cast_injective (α := ℂ)
        rw [htrace, hg_cast p]
        exact (gaussCoeff_prime n P hbad).symm
      induction k using Nat.twoStepInduction with
      | zero => rw [pow_zero, hmultE.map_one, hmultg.map_one]
      | one => rw [pow_one, h1]
      | more j ih0 ih1 =>
        apply Int.cast_injective (α := ℂ)
        rw [hbr.2 j, Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_natCast,
          ih1, ih0, h1, hg_cast, hg_cast, hg_cast, hg_cast]
        exact (gaussCoeff_rec n P hbad j).symm

  change E.LFunction m = jacobiSym n m * (mass m).re
  rw [key]
  change twistSign n m * (mass m).re = _
  by_cases hm : (mass m).re = 0
  · rw [hm, mul_zero, mul_zero]
  have ho : Odd m := by
    have := mass_re_ne_zero_mod_four hm
    exact Nat.odd_iff.mpr (by omega)
  simp only [twistSign, if_pos ho]

end CongruentEulerBridge

/-- All indices and both parities, with the Jacobi symbol in the order from
the parent reduction. This equality uses no Selmer hypothesis. -/
theorem twisted_coefficients (k : ℕ) (hk : Squarefree k) (m : ℕ) :
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, -(k : ℚ)^2, 0⟩
    let X : Polynomial ℤ := Polynomial.X
    E.LFunction m = jacobiSym k m *
      (X * ∏ j ∈ Finset.Icc 1 m, ((1-X^(4*j))^2 * (1-X^(8*j))^2)).coeff m := by
  dsimp only
  rw [CongruentEulerBridge.congruent_gaussian k hk m,
    TunnellJacobi.unary_to_lattice m, TunnellEtaLattice.lattice_mass m]

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

open Filter Topology

/-- A meromorphic continuation can be redefined at an isolated point.
Transfer the germ on the punctured neighborhood, not the point value. -/
theorem germ_uniqueness {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    (h : ∀ z : ℂ, 2 < z.re → f z = g z) (w : ℂ) :
    f =ᶠ[𝓝[≠] w] g := by
  let S := {z : ℂ | f =ᶠ[𝓝[≠] z] g}
  have hop : IsOpen S := by
    refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
    have he : ∀ᶠ x in 𝓝[≠] z, f x = g x := hz
    have hm : S ∈ 𝓝[≠] z :=
      (eventually_nhdsNE_eventually_nhds_iff.mpr he).mono
        fun _ hx => hx.filter_mono nhdsWithin_le_nhds
    simpa only [Set.insert_eq_of_mem hz] using insert_mem_nhds_iff.mpr hm
  have hcl : IsClosed S := by
    refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun z hz => ?_)
    have he : ∀ᶠ x in 𝓝[≠] z, f x ≠ g x := not_frequently.mp
      fun h' => hz (((hf z).frequently_eq_iff_eventuallyEq (hg z)).mp h')
    have hm : Sᶜ ∈ 𝓝[≠] z := by
      refine (eventually_nhdsNE_eventually_nhds_iff.mpr he).mono fun x hx hx' => ?_
      have heq : ∀ᶠ t in 𝓝[≠] x, f t = g t := hx'
      exact (not_frequently.mpr (hx.filter_mono nhdsWithin_le_nhds)) heq.frequently
    simpa only [Set.insert_eq_of_mem hz] using insert_mem_nhds_iff.mpr hm
  have hne : S.Nonempty := by
    refine ⟨3, ?_⟩
    have h3 : ∀ᶠ z in 𝓝 (3 : ℂ), 2 < z.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    exact (h3.mono h).filter_mono nhdsWithin_le_nhds
  have hs : S = Set.univ := IsClopen.eq_univ ⟨hcl, hop⟩ hne
  change w ∈ S
  rw [hs]
  trivial

/-- With no point of nonzero ordinate, every rational point is killed by 2. -/
theorem point_of_rank_ne_zero (k : ℕ) (E : WeierstrassCurve.Affine ℚ)
    (he : E = ⟨0, 0, 0, -(k : ℚ)^2, 0⟩) (hr : Module.finrank ℤ E.Point ≠ 0) :
    ∃ x y : ℚ, y ≠ 0 ∧ y^2 = x^3 - (k:ℚ)^2*x := by
  by_contra h
  apply hr
  apply Module.IsTorsion.finrank_eq_zero
  intro P
  refine ⟨⟨2, mem_nonZeroDivisors_iff_ne_zero.mpr (by norm_num)⟩, ?_⟩
  change (2 : ℤ) • P = 0
  refine (two_zsmul P).trans ?_
  rcases P with _ | ⟨x, y, hxy⟩
  · rw [← Affine.Point.zero_def, add_zero]
  · have hy : y = 0 := by
      by_contra hy
      exact h ⟨x, y, hy, by
        simpa [Affine.equation_iff, he, sub_eq_add_neg] using hxy.1⟩
    apply Affine.Point.add_self_of_Y_eq
    simp [he, hy, Affine.negY]

/-- Apply the exact meromorphic order formulation of the rank theorem to a
congruent-number twist. Only the order is transferred to the given entire L.

The sole argument is WeierstrassCurve.Affine.Rat.weakBSD from OpenAI with
NumberField.WeakBSD and HasseWeil.HasMeromorphicContinuation unfolded.
Source: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/BSD/WeakBSD.lean#L64-L109
This separate conditional proof uses neither H1 nor H2. No external module
or additional axiom is imported. The reduction below remains independent. -/
theorem of_weakBSD
    (weakBSD : ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      ∃ F : ℂ → ℂ, (Meromorphic F ∧ ∀ s : ℂ, 3 / 2 < s.re → F s = E.LSeries s) ∧
        meromorphicOrderAt F 1 = Module.finrank ℤ E.Point) :
    OMA.R_oeis_a003273_R1.H3 := by
  intro k hk X a cont L hL hz
  let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, -(k : ℚ)^2, 0⟩
  have : E.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff]
    have hΔ : E.Δ = 64 * (k : ℚ) ^ 6 := by
      simp [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    rw [hΔ]
    exact isUnit_iff_ne_zero.mpr
      (mul_ne_zero (by norm_num) (pow_ne_zero 6 (Nat.cast_ne_zero.mpr hk.ne_zero)))
  obtain ⟨F, ⟨hF, hFs⟩, hr⟩ := weakBSD E
  have hh : ∀ s : ℂ, 2 < s.re → L s = F s := by
    intro s hs
    rw [hL.2 s hs, hFs s (by linarith)]
    have hf : (fun m ↦ (a m : ℂ)) = (Int.cast ∘ ⇑E.LFunction) := by
      funext m
      exact congrArg (Int.cast : ℤ → ℂ) (twisted_coefficients k hk m).symm
    rw [hf]
    rfl
  have hord := meromorphicOrderAt_congr
    (germ_uniqueness (fun z => (hL.1.analyticAt z).meromorphicAt) hF hh 1)
  refine point_of_rank_ne_zero k E rfl fun h0 => ?_
  have hvan : meromorphicOrderAt L 1 = 0 := by rw [hord, hr, h0]; simp
  exact ((hL.1.analyticAt 1).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp hvan) hz

/-- Finite-level consequence of the CM rank-zero p-converse (Burungale and Tian,
Ann. of Math. 203 (2026), Theorem 1.1, https://arxiv.org/abs/2506.03465).
A zero at the center forces positive p-infinity Selmer corank at each prime.
An element of exact order p^n there lifts to one of the same order in the
p^n-Selmer group. The order is measured modulo torsion coboundaries. -/
def H1 : Prop :=
  ∀ k : ℕ, Squarefree k →
  let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, -(k : ℚ)^2, 0⟩
  let M := (E⁄(AlgebraicClosure ℚ)).Point
  let G := Field.absoluteGaloisGroup ℚ
  let act (σ : G) := Affine.Point.map (W' := E) σ.toAlgHom
  let loc (c : G → M) (K : Type) [Field K] [CharZero K] : Prop :=
    ∀ j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K,
      ∃ P : (E⁄(AlgebraicClosure K)).Point,
        ∀ (τ : Field.absoluteGaloisGroup K) (σ : G),
          (∀ x, τ.toAlgHom (j x) = j (σ.toAlgHom x)) →
          Affine.Point.map (W' := E) j (c σ) =
            Affine.Point.map (W' := E) (τ.restrictScalars ℚ).toAlgHom P - P
  let sel (m : ℕ) (c : G → M) : Prop :=
    (∀ P, IsOpen {σ | c σ = P}) ∧
    (∀ σ τ, c (σ * τ) = c σ + act σ (c τ)) ∧
    (∀ σ, m • c σ = 0) ∧
    loc c ℝ ∧ ∀ (q : ℕ) [Fact q.Prime], loc c (Padic q)
  ∀ L : ℂ → ℂ, Differentiable ℂ L → (∀ s : ℂ, 2 < s.re → L s = E.LSeries s) →
    L 1 = 0 → ∀ p : ℕ, p.Prime → ∀ n : ℕ, ∃ c : G → M,
      sel (p^(n+1)) c ∧
      ¬ ∃ T : M, p^(n+1) • T = 0 ∧ ∀ σ, p^n • c σ = act σ T - T

/-- A single finite-level obstruction. For some prime and some level, all
locally trivial classes coming from that level lose at least one factor p
in their order upon forgetting the torsion restriction on coboundaries.
Finiteness of just one primary part of Sha suffices. Only the bound at one
level is used. Here the point defining the coboundary is unrestricted. -/
def H2 : Prop :=
  ∀ k : ℕ, Squarefree k →
  let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, -(k : ℚ)^2, 0⟩
  let M := (E⁄(AlgebraicClosure ℚ)).Point
  let G := Field.absoluteGaloisGroup ℚ
  let act (σ : G) := Affine.Point.map (W' := E) σ.toAlgHom
  let loc (c : G → M) (K : Type) [Field K] [CharZero K] : Prop :=
    ∀ j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K,
      ∃ P : (E⁄(AlgebraicClosure K)).Point,
        ∀ (τ : Field.absoluteGaloisGroup K) (σ : G),
          (∀ x, τ.toAlgHom (j x) = j (σ.toAlgHom x)) →
          Affine.Point.map (W' := E) j (c σ) =
            Affine.Point.map (W' := E) (τ.restrictScalars ℚ).toAlgHom P - P
  let sel (m : ℕ) (c : G → M) : Prop :=
    (∀ P, IsOpen {σ | c σ = P}) ∧
    (∀ σ τ, c (σ * τ) = c σ + act σ (c τ)) ∧
    (∀ σ, m • c σ = 0) ∧
    loc c ℝ ∧ ∀ (q : ℕ) [Fact q.Prime], loc c (Padic q)
  ∃ p : ℕ, p.Prime ∧ ∃ e : ℕ, ∀ c : G → M, sel (p^(e+1)) c →
    ∃ Q : M, ∀ σ, p^e • c σ = act σ Q - Q

/-- Fixed geometric points descend coordinate by coordinate. On this curve a
fixed point whose double is nonzero has a nonzero rational ordinate. -/
theorem coordinates (k : ℕ)
    (E : WeierstrassCurve.Affine ℚ)
    (model : E = ⟨0, 0, 0, -(k : ℚ)^2, 0⟩)
    (P : (E⁄(AlgebraicClosure ℚ)).Point)
    (fixed : ∀ σ : Field.absoluteGaloisGroup ℚ, Affine.Point.map (W' := E) σ.toAlgHom P = P)
    (nonzero : (2 : ℕ) • P ≠ 0) :
    ∃ x y : ℚ, y ≠ 0 ∧ y^2 = x^3 - (k:ℚ)^2*x := by
  let K := AlgebraicClosure ℚ
  let _ : Algebra ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.instAlgebra ℚ
  have : Algebra.IsSeparable ℚ (AlgebraicClosure ℚ) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : IsGalois ℚ (AlgebraicClosure ℚ) := IsGalois.mk
  rcases P with _ | ⟨x, y, h⟩
  · exact (nonzero (by rw [← Affine.Point.zero_def, nsmul_zero])).elim
  have hxy : ∀ σ : K ≃ₐ[ℚ] K, σ x = x ∧ σ y = y := fun σ => by
    have hσ := fixed σ
    rw [Affine.Point.map_some, Affine.Point.some.injEq] at hσ
    exact hσ
  obtain ⟨a, rfl⟩ :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr fun σ => (hxy σ).1
  obtain ⟨b, rfl⟩ :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed y).mpr fun σ => (hxy σ).2
  have h' : (E⁄ℚ).Nonsingular a b :=
    (E.baseChange_nonsingular (Algebra.ofId ℚ K).injective a b).mp h
  refine ⟨a, b, ?_, ?_⟩
  · intro hb
    apply nonzero
    rw [two_smul]
    apply Affine.Point.add_self_of_Y_eq
    simp [hb, model, Affine.negY, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  · have he : E.Equation a b := h'.1
    simpa [Affine.equation_iff, model, sub_eq_add_neg] using he

/-- A top-order cocycle at level p^(e+2) that becomes a coboundary after
multiplication by p^(e+1) yields a fixed point P = pQ. If 2P = 0, then
p^2 kills Q + P since p(p+1) is even. This also handles p = 2. -/
theorem descent {M G : Type} [AddCommGroup M] (act : G → M →+ M)
    (p e : ℕ) (c : G → M)
    (ht : ∀ σ, p^(e+2) • c σ = 0)
    (hfull : ¬ ∃ T : M, p^(e+2) • T = 0 ∧
      ∀ σ, p^(e+1) • c σ = act σ T - T)
    (Q : M) (hQ : ∀ σ, p^(e+1) • c σ = act σ Q - Q) :
    ∃ P : M, (∀ σ, act σ P = P) ∧ (2 : ℕ) • P ≠ 0 := by
  let P := p • Q
  have hP : ∀ σ, act σ P = P := by
    intro σ
    apply sub_eq_zero.mp
    unfold P
    rw [map_nsmul, ← smul_sub, ← hQ, ← mul_smul, ← pow_succ', ht]
  refine ⟨P, hP, fun h2 => hfull ⟨Q + P, ?_, ?_⟩⟩
  · have hsq : p^2 • (Q + P) = 0 := by
      obtain ⟨t, ht'⟩ := Nat.two_dvd_mul_add_one p
      calc
        _ = (p * (p + 1)) • P := by
          simp only [P, smul_add, ← mul_smul, ← add_smul]
          congr 1
          ring
        _ = 0 := by rw [ht', mul_comm 2, mul_smul, h2, smul_zero]
    rw [pow_add, mul_smul, hsq, smul_zero]
  · intro σ
    rw [hQ, map_add, hP, add_sub_add_right_eq_sub]

theorem main : H1 → H2 → OMA.R_oeis_a003273_R1.H3 := by
  intro growth bound k hk X a cont L hL hz
  let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, -(k : ℚ)^2, 0⟩
  let G := Field.absoluteGaloisGroup ℚ
  let act (σ : G) := Affine.Point.map (W' := E) σ.toAlgHom
  have hseries : ∀ s : ℂ, 2 < s.re → L s = E.LSeries s := by
    intro s hs
    rw [hL.2 s hs]
    have hf : (fun m ↦ (a m : ℂ)) = (Int.cast ∘ ⇑E.LFunction) := by
      funext m
      exact congrArg (Int.cast : ℤ → ℂ) (twisted_coefficients k hk m).symm
    rw [hf]
    rfl
  obtain ⟨p, hp, e, hkill⟩ := bound k hk
  obtain ⟨c, ⟨hc, hmul, ht, hinf, hfin⟩, hfull⟩ := growth k hk L hL.1 hseries hz p hp (e+1)
  -- Pass down one level in Selmer, preserving local triviality.
  have hc' : IsLocallyConstant c := IsLocallyConstant.iff_isOpen_fiber.mpr hc
  obtain ⟨Q, hQ⟩ := hkill (fun σ => p • c σ) (by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact IsLocallyConstant.iff_isOpen_fiber.mp (hc'.comp (fun P => p • P))
    · intro σ τ
      change p • c (σ * τ) = p • c σ + act σ (p • c τ)
      rw [hmul, nsmul_add, map_nsmul]
    · intro σ
      rw [← mul_smul, ← pow_succ, ht]
    · intro j
      obtain ⟨P, hP⟩ := hinf j
      exact ⟨p • P, fun τ σ h => by rw [map_nsmul, hP τ σ h, smul_sub, map_nsmul]⟩
    · intro q hq j
      obtain ⟨P, hP⟩ := hfin q j
      exact ⟨p • P, fun τ σ h => by rw [map_nsmul, hP τ σ h, smul_sub, map_nsmul]⟩)
  obtain ⟨P, hf, h2⟩ := descent act p e c ht hfull Q (fun σ => by
    rw [pow_succ p e, mul_smul]
    exact hQ σ)
  exact coordinates k E rfl P hf h2

end OMA.R_oeis_a003273_R1_H3_R1
