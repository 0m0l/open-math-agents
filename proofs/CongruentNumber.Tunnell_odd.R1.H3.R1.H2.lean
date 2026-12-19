import OMAReductions.R_CongruentNumber_Tunnell_odd_R1_H3_R1
import Mathlib

/-!
The conductor-32 eta product, its Gaussian Fourier coefficients, and its rational-cusp integrals.
The eta-product, Gaussian coefficient, and Mellin lemmas are adapted from @ysanatomic's
`CongruentNumber.Tunnell_even.R1.H3.R1.H2.R1.H2` and the trace identities from
`CongruentNumber.Tunnell_even.R1`.
-/

namespace TunnellOddSymbols

section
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
        xy.2^2 = xy.1^3 - (n : ZMod p.val)^2 * xy.1)).card) = quadraticChar (ZMod p.val) (n : ZMod p.val) * ((p.val : ℤ) - (Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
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

end

section

/-
# The base curve and its eta product

The coefficients of η(4z)²η(8z)² are sums of primary Gaussian integers of
fixed norm. Finite Gaussian binomial identities prove the theta expansion,
including Jacobi's cubic identity by differentiation. Coprime factorization
and prime-power recurrences on the Gaussian integers give the Hecke relations.
For split primes the quartic Jacobi sum has norm p, and the rational subgroup
of order eight determines the primary generator giving the Frobenius trace.
-/

/- Primary generators in the Gaussian coefficient formula for η(4τ)²η(8τ)². -/

namespace TunnellGaussian

open GaussianInt

def Primary (z : GaussianInt) : Prop := (⟨2,2⟩ : GaussianInt) ∣ z-1

lemma primary_iff (z : GaussianInt) :
    Primary z ↔ z.im % 2 = 0 ∧ (z.re + z.im) % 4 = 1 := by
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

lemma primary_mul_iff {z w : GaussianInt} (hz : Primary z) : Primary (z*w) ↔ Primary w := by
  have h : (⟨2,2⟩ : GaussianInt) ∣ (z-1)*w := dvd_mul_of_dvd_left hz _
  unfold Primary
  rw [show z*w - 1 = (z-1)*w + (w-1) by ring, dvd_add_right h]

lemma primary_star {z : GaussianInt} (hz : Primary z) : Primary (star z) := by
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

lemma primary_unit_eq_one {u : GaussianInt} (h : Primary u) (hu : IsUnit u) : u = 1 := by
  have h' := (primary_iff _).mp h
  rcases units_cases hu with h | h | h | h <;> rcases h with ⟨hr, hi⟩ <;> simp [hr,hi] at h'
  ext <;> assumption

lemma primary_associated_eq {z w : GaussianInt} (hz : Primary z) (hw : Primary w) (h : Associated z w) :
    z = w := by
  obtain ⟨u,rfl⟩ := h
  rw [primary_unit_eq_one ((primary_mul_iff hz).mp hw) u.isUnit, mul_one]

lemma square_mod_two (a : ℤ) : a^2 % 2 = a % 2 := by
  rw [sq, Int.mul_emod]
  rcases (show a%2 = 0 ∨ a%2 = 1 by omega) with h | h <;> rw [h] <;> decide

lemma exists_primary_associate (z : GaussianInt) (ho : z.norm % 2 = 1) :
    ∃ w : GaussianInt, Primary w ∧ Associated w z := by
  rw [norm_sq, Int.add_emod, square_mod_two, square_mod_two] at ho
  have orient (v : GaussianInt) (hi : v.im % 2 = 0) (hr : v.re % 2 = 1) :
      ∃ w : GaussianInt, Primary w ∧ Associated w v := by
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

lemma primary_odd_norm {z : GaussianInt} (h : Primary z) : z.norm % 2 = 1 := by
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

lemma primary_factor {z : GaussianInt} {m n : ℕ} (hz : Primary z) (hc : m.Coprime n)
    (hn : z.norm.natAbs = m*n) :
    ∃ v w : GaussianInt, Primary v ∧ Primary w ∧ v.norm.natAbs = m ∧ w.norm.natAbs = n ∧ z = v*w := by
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

lemma primary_factor_unique {v w v' w' : GaussianInt} (hv : Primary v) (hv' : Primary v')
    (hc : Nat.Coprime v.norm.natAbs w.norm.natAbs) (hvm : v.norm.natAbs = v'.norm.natAbs)
    (hwn : w.norm.natAbs = w'.norm.natAbs) (he : v*w = v'*w') : v = v' ∧ w = w' := by
  have h₁ : v ∣ v' := (coprime_of_norms (hwn ▸ hc)).dvd_of_dvd_mul_right
    (he ▸ dvd_mul_right v w)
  have h₂ : v' ∣ v := (coprime_of_norms (hvm ▸ hc)).dvd_of_dvd_mul_right
    (he.symm ▸ dvd_mul_right v' w')
  have h := primary_associated_eq hv hv' (associated_of_dvd_dvd h₁ h₂)
  subst v'
  have h0 : v ≠ 0 := by intro e; simp [e] at hv; have := primary_odd_norm hv; simp at this
  exact ⟨rfl,mul_left_cancel₀ h0 he⟩

lemma shell_finite (n : ℕ) :
    {z : GaussianInt | Primary z ∧ z.norm.natAbs = n}.Finite := by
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

noncomputable def shell (n : ℕ) : Finset GaussianInt := (shell_finite n).toFinset

lemma mem_shell {z : GaussianInt} {n : ℕ} : z ∈ shell n ↔ Primary z ∧ z.norm.natAbs = n :=
  (shell_finite n).mem_toFinset

noncomputable def mass (n : ℕ) : GaussianInt := ∑ z ∈ shell n, z

theorem mass_mul {m n : ℕ} (hc : m.Coprime n) : mass (m*n) = mass m * mass n := by
  classical
  unfold mass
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

theorem mass_real (n : ℕ) : (mass n).im = 0 := by
  have hs : star (mass n) = mass n := by
    unfold mass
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
  change -(mass n).im = (mass n).im at this
  omega

theorem coefficient_mul {m n : ℕ} (hc : m.Coprime n) :
    (mass (m*n)).re = (mass m).re * (mass n).re := by simp [mass_mul hc,mass_real]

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

lemma mem_shell_image {r : GaussianInt} {p n : ℕ} (hr : Primary r) (hrn : r.norm.natAbs = p)
    (hp : 0 < p) (z : GaussianInt) :
    z ∈ (shell n).image (r * ·) ↔ z ∈ shell (p*n) ∧ r ∣ z := by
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
    ∑ z ∈ (shell n).image (r * ·), z = r * mass n := by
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

lemma split_recurrence {r : GaussianInt} {p : ℕ} (hp : p.Prime) (hr : r ∈ shell p)
    (hne : r ≠ star r) (hsm : mass p = r + star r) (k : ℕ) :
    mass (p^(k+2)) = mass p * mass (p^(k+1)) - (p : GaussianInt)*mass (p^k) := by
  classical
  obtain ⟨hP,hn⟩ := mem_shell.mp hr
  have hPs := primary_star hP
  have hns : (star r).norm.natAbs = p := by simpa using hn
  have hprime := norm_prime hp hn
  have hsprime := norm_prime hp hns
  have fact : r * star r = (p : GaussianInt) := by rw [norm_product,hn]
  have hno : ¬star r ∣ r := fun h => hne (primary_associated_eq hPs hP
    (hsprime.associated_of_dvd hprime h)).symm
  let B := (shell (p^(k+1))).image (r * ·)
  let C := (shell (p^(k+1))).image (star r * ·)
  have hmB (z : GaussianInt) : z ∈ B ↔ z ∈ shell (p^(k+2)) ∧ r ∣ z := by
    simpa only [B, pow_succ' p (k+1)] using mem_shell_image hP hn hp.pos z (n := p^(k+1))
  have hmC (z : GaussianInt) : z ∈ C ↔ z ∈ shell (p^(k+2)) ∧ star r ∣ z := by
    simpa only [C, pow_succ' p (k+1)] using mem_shell_image hPs hns hp.pos z (n := p^(k+1))
  have hUnion : B ∪ C = shell (p^(k+2)) := by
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
  have hInt : B ∩ C = (shell (p^k)).image ((p : GaussianInt) * ·) := by
    have hpP : Primary (p : GaussianInt) := fact ▸ (primary_mul_iff hP).mpr hPs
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
  change mass _ + _ = _ + _ at eqn
  dsimp only [B,C] at eqn
  rw [shell_sum_image _ hprime.ne_zero, shell_sum_image _ hsprime.ne_zero] at eqn
  rw [hsm, add_mul]
  exact eq_sub_of_add_eq eqn

lemma inert_recurrence (p : ℕ) (hp : p.Prime) (h3 : p % 4 = 3) (k : ℕ) :
    mass (p^(k+2)) = mass p * mass (p^(k+1)) - (p : GaussianInt)*mass (p^k) := by
  let : Fact p.Prime := ⟨hp⟩
  have hprime := (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime p).mpr h3
  have hall (z : GaussianInt) (h : p ∣ z.norm.natAbs) : (p : GaussianInt) ∣ z := by
    rcases norm_dvd_by_prime hprime dvd_rfl h with h' | h'
    · exact h'
    · simpa using h'
  have hP : Primary (-(p : GaussianInt)) := by
    rw [primary_iff]
    change (-(0 : ℤ)) % 2 = 0 ∧ (-(p:ℤ) + -0) % 4 = 1
    omega
  have hN : (-(p : GaussianInt)).norm.natAbs = p^2 := by simp [sq, Int.natAbs_mul]
  have h0 : shell p = ∅ := by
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
  have hi : shell (p^(k+2)) = (shell (p^k)).image ((-(p : GaussianInt)) * ·) := by
    ext z
    rw [mem_shell_image hP hN (pow_pos hp.pos 2), ← pow_add, add_comm 2 k]
    refine ⟨fun hz => ⟨hz,?_⟩, And.left⟩
    apply neg_dvd.mpr
    apply hall
    rw [(mem_shell.mp hz).2]
    exact dvd_pow_self p (by omega)
  have hem : mass p = 0 := by simp [mass,h0]
  have hmass : mass (p^(k+2)) = -(p : GaussianInt) * mass (p^k) := by
    unfold mass at *
    rw [hi, shell_sum_image _ (by exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero))]
    rfl
  simp [hmass,hem]


lemma shell_split_prime {p : ℕ} (hp : p.Prime) {z : GaussianInt} (hz : z ∈ shell p) :
    shell p = {z, star z} := by
  have ⟨hzP,hn⟩ := mem_shell.mp hz
  have hstar : star z ∈ shell p := mem_shell.mpr ⟨primary_star hzP, by simpa using hn⟩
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
    mass (p^(k+2)) = mass p * mass (p^(k+1)) - (p : GaussianInt)*mass (p^k) := by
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
  simp [mass, shell_split_prime hp hr', hne]

theorem coefficient_prime_power (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (k : ℕ) :
    (mass (p^(k+2))).re =
      (mass p).re * (mass (p^(k+1))).re - (p : ℤ) * (mass (p^k)).re := by
  rw [mass_prime_power p hp hodd k]
  simp [mass_real]

end TunnellGaussian

/-
# Local properties of the congruent-number curves
-/

namespace TunnellPeriodCoates

open WeierstrassCurve WeierstrassCurve.Affine

def E {K : Type*} [CommRing K] (n : K) : WeierstrassCurve K := ⟨0,0,0,-n^2,0⟩

lemma E_discriminant {K : Type*} [CommRing K] (n : K) : (E n).Δ = 64*n^6 := by
  simp [E, Δ, b₂,b₄,b₆,b₈]
  ring

lemma E_equation {K : Type*} [CommRing K] (n x y : K) :
    (E n).toAffine.Equation x y ↔ y^2 = x^3-n^2*x := by
  simp [Affine.equation_iff, E, sub_eq_add_neg]

lemma E_elliptic {K : Type*} [Field K] {n : K} (h2 : (2:K) ≠ 0) (hn : n ≠ 0) :
    (E n).IsElliptic := by
  constructor
  rw [E_discriminant, show (64:K)=(2:K)^6 by norm_num, isUnit_iff_ne_zero]
  exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ hn)

lemma card_points {K : Type*} [Field K] [Fintype K] [DecidableEq K] (n : K)
    [(E n).IsElliptic] : Nat.card (E n).toAffine.Point =
    (Finset.univ.filter (fun xy : K × K => xy.2^2 = xy.1^3-n^2*xy.1)).card + 1 := by
  classical
  have eqv := (E n).toAffine.pointEquiv.trans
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
  let W := E (1 : ZMod p)
  have : W.IsElliptic := E_elliptic h2 one_ne_zero
  obtain ⟨i,hi⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
  have hi2 : i^2 = -1 := by simpa [pow_two] using hi.symm
  have hy : (1-i : ZMod p) ≠ 0 := by
    intro h
    have hii : i=1 := (sub_eq_zero.mp h).symm
    rw [hii, one_pow] at hi2
    apply h2
    linear_combination hi2
  have H0 : W.toAffine.Equation 0 0 := by simp [W, E]
  have HQ : W.toAffine.Equation 1 0 := by simp [W, E_equation]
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
    rw [two_nsmul]; apply Affine.Point.add_self_of_Y_eq; simp [W, E, Affine.negY]
  have q2 : (2:ℕ) • Q=0 := by
    rw [two_nsmul]; apply Affine.Point.add_self_of_Y_eq; simp [W, E, Affine.negY]
  have hneg : 1-i ≠ W.toAffine.negY i (1-i) := by
    simp only [W,E,Affine.negY,zero_mul,sub_zero]
    intro h
    apply (mul_ne_zero h2 hy)
    linear_combination h
  have hs : W.toAffine.slope i i (1-i) (1-i) = -(1+i) := by
    rw [Affine.slope_of_Y_ne rfl hneg]
    apply (div_eq_iff (sub_ne_zero.mpr hneg)).mpr
    simp only [W,E,Affine.negY,zero_mul,mul_zero,add_zero,sub_zero,one_pow]
    linear_combination hi2
  have hx : W.toAffine.addX i i (-(1+i)) = 0 := by
    simp only [W,E,Affine.addX,zero_mul,add_zero,sub_zero]
    linear_combination hi2
  have hh : (2:ℕ) • P = R := by
    rw [two_nsmul]
    change Affine.Point.some _ _ _ + Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.add_self_of_Y_ne hneg]
    simp only [Affine.Point.some.injEq, hs, hx, true_and]
    simp only [Affine.addY, Affine.negAddY, hx]
    simp only [W,E,Affine.negY,zero_mul,sub_zero]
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

noncomputable def phi (F : Type*) [Field F] [Fintype F] [DecidableEq F] : MulChar F ℂ :=
  (quadraticChar F).ringHomComp (Int.castRingHom ℂ)

@[simp] lemma phi_apply (a : F) : phi F a = (quadraticChar F a : ℂ) := rfl

lemma phi_square : phi F ^ 2 = 1 := by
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
    ∃ χ : MulChar (ZMod p) ℂ, orderOf χ = 4 ∧ χ ^ 2 = phi (ZMod p) := by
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
    ∑ x : F, f (x^2) = ∑ y : F, (1 + phi F y) * f y := by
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
      have hc' : ((univ.filter (fun x : F => x^2 = y)).card : ℂ) = phi F y + 1 := by
        rw [phi_apply]; exact_mod_cast h
      rw [hc', add_comm]

theorem trace_jacobi (p : Nat.Primes) [Fact p.val.Prime] (hp : p.val % 4 = 1)
    (χ : MulChar (ZMod p.val) ℂ) (hχ : χ ^ 2 = phi (ZMod p.val)) :
    let a : ℤ := (p.val : ℤ) - (univ.filter (fun xy : ZMod p.val × ZMod p.val =>
      xy.2^2 = xy.1^3 - xy.1)).card
    (a : ℂ) = -(jacobiSum χ (phi (ZMod p.val)) + jacobiSum (χ^3) (phi (ZMod p.val))) := by
  let F := ZMod p.val
  have hp2 : p.val ≠ 2 := by omega
  have hc : ringChar (ZMod p.val) ≠ 2 := by simpa only [ZMod.ringChar_zmod_n] using hp2
  have hn : quadraticChar (ZMod p.val) (-1) = 1 := by
    simpa only [legendreSym, Int.cast_neg, Int.cast_one] using
      (legendreSym.at_neg_one hp2).trans (ZMod.χ₄_nat_one_mod_four hp)
  have hφ (x : ZMod p.val) : phi (ZMod p.val) x = χ x ^ 2 := by
    rw [← hχ, MulChar.pow_apply' _ (by decide : 2 ≠ 0)]
  have hf (x : ZMod p.val) : (quadraticChar (ZMod p.val) (x^3 - x) : ℂ) =
      χ (x^2) * phi (ZMod p.val) (1-x^2) := by
    rw [show x^3 - x = (-1) * x * (1-x^2) by ring, map_mul, map_mul, hn, one_mul, Int.cast_mul,
      ← phi_apply, ← phi_apply, hφ x, map_pow]
  have ht := trace_eq_neg_sum 1 p hp2
  simp only [Nat.cast_one, one_pow, one_mul] at ht
  dsimp only
  rw [ht, Int.cast_neg, Int.cast_sum]
  simp_rw [hf]
  rw [square_grouping hc (fun x => χ x * phi (ZMod p.val) (1-x))]
  congr 1
  rw [jacobiSum, jacobiSum, ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  rw [hφ y, MulChar.pow_apply' _ (by decide : 3 ≠ 0)]
  ring

open GaussianInt in
lemma jacobi_is_gaussian {χ : MulChar F ℂ} (hχ : χ ^ 4 = 1) :
    ∃ g : GaussianInt, (g : ℂ) = jacobiSum χ (phi F) := by
  have hφ : (phi F) ^ 4 = 1 := by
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
  let ψ := phi (ZMod p.val)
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
    (by change χ * phi (ZMod p.val) ≠ 1; rw [← hχ, ← pow_succ']; exact hne (by decide))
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
  have ht := trace_eq_neg_sum n p hp'
  change _ = - ∑ x : ZMod p.val, f x at ht
  omega

end TunnellInert

/- Identification of the coefficient of the Gaussian Hecke theta series at every odd prime. -/

namespace TunnellSplitMass

open Finset TunnellGaussian

lemma trace_primary {a b : ℤ} (h : (8 : ℤ) ∣ a^2 + b^2 + 1 - 2*a) :
    Primary (⟨a,b⟩ : GaussianInt) := by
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
    ∃ z ∈ shell p.val,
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
    (mass p.val).re = (p.val : ℤ) - (univ.filter (fun xy : ZMod p.val × ZMod p.val =>
      xy.2^2 = xy.1^3 - xy.1)).card := by
  classical
  obtain ⟨z,hz,ht⟩ := primary_trace_exists p hp
  unfold mass
  rw [shell_split_prime p.property hz, sum_pair (distinct_star_of_prime p.property (mem_shell.mp hz).2), ht]
  change z.re + z.re = 2 * z.re
  ring

lemma shell_mod_four {n : ℕ} (hn : n % 4 = 3) : shell n = ∅ := by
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
    (mass p.val).re = (p.val : ℤ) - (univ.filter (fun xy : ZMod p.val × ZMod p.val =>
      xy.2^2 = xy.1^3 - xy.1)).card := by
  let : Fact p.val.Prime := ⟨p.property⟩
  have ho := p.property.odd_of_ne_two hp
  rcases (show p.val % 4 = 1 ∨ p.val % 4 = 3 by obtain ⟨k,hk⟩ := ho; omega) with h|h
  · exact trace_mass_split p h
  · have ht := TunnellInert.inert_trace_zero 1 p h
    simp only [Nat.cast_one, one_pow, one_mul] at ht
    simp [mass, shell_mod_four h, ht]

end TunnellSplitMass

/- Truncated unary theta identities imply the signed two-dimensional lattice expansion. -/

namespace TunnellJacobiFiniteBridge

open Polynomial Finset

def H1 : Prop := ∀ d : ℕ,
  (X : ℤ[X])^(d+1) ∣
    (∏ t ∈ Icc 1 d, (1-X^(8*t)))^3 -
    ∑ k ∈ range (d+1), C ((-1:ℤ)^k * (2*k+1)) * X^(8*(k+1).choose 2)

def H2 : Prop := ∀ d : ℕ,
  (X : ℤ[X])^(d+1) ∣
    (∏ t ∈ Icc 1 d, (1-X^(4*t)))^2 -
    (∑ j ∈ Icc (-(d:ℤ)) (d:ℤ), C (j.negOnePow:ℤ) * X^(4*j.natAbs^2)) *
    ∏ t ∈ Icc 1 d, (1-X^(8*t))

lemma exponent_eq (k : ℕ) : 1+8*(k+1).choose 2 = (2*k+1)^2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

lemma unary_to_lattice (h₁ : H1) (h₂ : H2) (d : ℕ) :
    (X * ∏ t ∈ Icc 1 d, ((1-(X:ℤ[X])^(4*t))^2 * (1-X^(8*t))^2)).coeff d =
      ∑ k ∈ range (d+1), ∑ j ∈ Icc (-(d:ℤ)) (d:ℤ),
        if (2*k+1)^2 + 4*j.natAbs^2 = d then
            (((k:ℤ)+j).negOnePow : ℤ) * (2*k+1) else 0 := by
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

end TunnellJacobiFiniteBridge

/- The signed lattice parametrization of the primary Gaussian integers of a fixed norm. -/

namespace TunnellEtaLattice

open Finset TunnellGaussian

def weight (k : ℕ) (j : ℤ) : ℤ := (Int.negOnePow ((k:ℤ)+j) : ℤ) * (2*(k:ℤ)+1)

def encode (k : ℕ) (j : ℤ) : GaussianInt := ⟨weight k j, 2*j⟩

lemma weight_cases (k : ℕ) (j : ℤ) :
    (weight k j = 2*(k:ℤ)+1 ∧ ((k:ℤ)+j)%2=0) ∨
    (weight k j = -(2*(k:ℤ)+1) ∧ ((k:ℤ)+j)%2=1) := by
  rcases Int.even_or_odd ((k:ℤ)+j) with h|h
  · left; rw [weight, Int.negOnePow_even _ h]; simp only [Units.val_one,one_mul,true_and]
    obtain ⟨v,hv⟩ := h; omega
  · right; rw [weight, Int.negOnePow_odd _ h]; simp only [Units.val_one,one_mul,Units.val_neg,neg_mul,true_and]
    obtain ⟨v,hv⟩ := h; omega

lemma primary_encode (k : ℕ) (j : ℤ) : Primary (encode k j) := by
  rw [primary_iff]
  change (2*j)%2=0 ∧ (weight k j+2*j)%4=1
  rcases weight_cases k j with ⟨h,he⟩|⟨h,he⟩ <;> omega

lemma norm_encode (k : ℕ) (j : ℤ) :
    (encode k j).norm = (2*(k:ℤ)+1)^2 + 4*j^2 := by
  rw [norm_sq]
  change (weight k j)^2+(2*j)^2 = _
  rcases weight_cases k j with ⟨h,-⟩|⟨h,-⟩ <;> rw [h] <;> ring

lemma abs_encode (k : ℕ) (j : ℤ) : (encode k j).re.natAbs = 2*k+1 := by
  change (weight k j).natAbs = _
  have hc : 2*(k:ℤ)+1 = ((2*k+1:ℕ):ℤ) := by push_cast; ring
  rcases weight_cases k j with ⟨h,-⟩|⟨h,-⟩ <;> rw [h,hc] <;> simp only [Int.natAbs_neg, Int.natAbs_natCast]

lemma encode_injective {k l : ℕ} {j h : ℤ} (e : encode k j = encode l h) : k=l ∧ j=h := by
  have a := congrArg (fun z : GaussianInt => z.re.natAbs) e
  simp only [abs_encode] at a
  have b := congrArg Zsqrtd.im e
  change 2*j=2*h at b
  omega

lemma encode_surjective {z : GaussianInt} (hz : Primary z) :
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

def indices (n : ℕ) : Finset (ℕ × ℤ) :=
  ((range (n+1)) ×ˢ (Icc (-(n:ℤ)) (n:ℤ))).filter (fun kj =>
    (2*(kj.1:ℤ)+1)^2+4*kj.2^2 = n)

lemma indices_iff (n k : ℕ) (j : ℤ) :
    (k,j) ∈ indices n ↔ (2*(k:ℤ)+1)^2+4*j^2 = n := by
  simp only [indices,mem_filter,mem_product,mem_range,mem_Icc]
  refine ⟨And.right, fun h => ⟨⟨?_,?_,?_⟩,h⟩⟩
  · have hk : (k:ℤ) ≤ n := by nlinarith [sq_nonneg (k:ℤ),sq_nonneg j]
    omega
  · nlinarith [sq_nonneg (2*(k:ℤ)+1),sq_nonneg (2*j+1)]
  · nlinarith [sq_nonneg (2*(k:ℤ)+1),sq_nonneg (2*j-1)]

theorem mass_eq_lattice (n : ℕ) :
    (mass n).re = ∑ kj ∈ indices n, weight kj.1 kj.2 := by
  let re : GaussianInt →+ ℤ := { toFun := Zsqrtd.re, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change re (∑ z ∈ shell n, z) = _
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

end TunnellEtaLattice

/- Finite Gaussian binomials and their stabilized coefficients. -/

namespace TunnellQBin

open Polynomial Finset

variable {R : Type*} [CommRing R]

def choose (q : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, k+1 => choose q n (k+1) + q^(n-k)*choose q n k

def fac (q : R) (n : ℕ) : R := ∏ i ∈ range n, (1-q^(i+1))

lemma choose_zero (q : R) (n : ℕ) : choose q n 0 = 1 := by cases n <;> rfl

lemma choose_above (q : R) {n k : ℕ} (h : n < k) : choose q n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> first | rfl | omega
  | succ n ih =>
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [choose, ih (by omega), ih (by omega), mul_zero, add_zero]

lemma choose_self (q : R) (n : ℕ) : choose q n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [choose, choose_above _ (by omega), Nat.sub_self, pow_zero, one_mul, ih, zero_add]

lemma fac_succ (q : R) (n : ℕ) : fac q (n+1) = fac q n * (1-q^(n+1)) := prod_range_succ ..

theorem factorial_formula (q : R) (n k : ℕ) (hk : k ≤ n) :
    choose q n k * fac q k * fac q (n-k) = fac q n := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k=0 := Nat.eq_zero_of_le_zero hk
    simp [choose,fac]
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
    rw [choose, Nat.succ_sub_succ_eq_sub]
    calc
      _ = (choose q n (l+1)*fac q (l+1)*fac q (n-(l+1))) * (1-q^(n-l)) +
          q^(n-l) * (choose q n l*fac q l*fac q (n-l)) * (1-q^(l+1)) := by
          have hfac : fac q (n-l) = fac q (n-(l+1))*(1-q^(n-l)) := by
            simpa only [← step] using fac_succ q (n-(l+1))
          rw [hfac,fac_succ q l]
          ring
      _ = _ := by rw [ha,hb,fac_succ,← ep,pow_add]; ring

noncomputable def product (q : R) (n : ℕ) : R[X] :=
  ∏ i ∈ range n, (1 + C (q^i) * X)

lemma product_coeff (q : R) (n k : ℕ) :
    (product q n).coeff k = q^(k.choose 2)*choose q n k := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [product,choose,Polynomial.coeff_one]
  | succ n ih =>
    have e : product q (n+1) = product q n + C (q^n)*(product q n*X) := by
      rw [product,prod_range_succ]
      change product q n*(1+C (q^n)*X) = _
      ring
    rw [e,coeff_add,coeff_C_mul]
    cases k with
    | zero => simp [choose_zero,ih]
    | succ k =>
      rw [Polynomial.coeff_mul_X,ih,ih,choose]
      by_cases h : k ≤ n
      · have htri : (k+1).choose 2 = k.choose 2 + k := by rw [Nat.choose_succ_succ]; simp [add_comm]
        have hexp : n + k.choose 2 = (k+1).choose 2 + (n-k) := by omega
        rw [mul_add]
        congr 1
        rw [← mul_assoc,← pow_add,hexp,pow_add,mul_assoc]
      · rw [choose_above _ (by omega : n < k)]
        simp

theorem expansion (q : R) (n : ℕ) :
    (∏ j ∈ range n, (1 + C (q^j)*X)) =
      ∑ k ∈ range (n+1), C (q^(k.choose 2)*choose q n k) * X^k := by
  ext k
  change (product q n).coeff k = _
  rw [product_coeff, finsetSum_coeff]
  simp only [coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero]
  by_cases hk : k < n+1
  · simp [hk]
  · simp [hk, choose_above q (show n < k by omega)]

lemma fac_unit (q : R) (hq : IsNilpotent q) (n : ℕ) : IsUnit (fac q n) := by
  induction n with
  | zero => simp [fac]
  | succ n ih =>
    rw [fac_succ]
    exact ih.mul ((hq.pow_of_pos (by omega : n+1 ≠ 0)).isUnit_one_sub)

lemma fac_stable (q : R) {d : ℕ} (hq : q^(d+1) = 0) {n : ℕ} (hn : d ≤ n) :
    fac q n = fac q d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc,fac_succ,show d+k+1 = d+1+k by omega,pow_add,hq,zero_mul,
      sub_zero,mul_one,ih (by omega)]

theorem choose_stable (q : R) {d : ℕ} (hq : q^(d+1) = 0) (n k : ℕ)
    (hk : k ≤ n) (hd : d ≤ k) (ht : d ≤ n-k) : choose q n k * fac q d = 1 := by
  apply (fac_unit q ⟨_,hq⟩ d).mul_left_injective
  have h := factorial_formula q n k hk
  rw [fac_stable q hq hd,fac_stable q hq ht,fac_stable q hq (hd.trans hk)] at h
  simpa only [one_mul] using h

theorem map_choose {S : Type*} [CommRing S] (f : R →+* S) (q : R) (n k : ℕ) :
    f (choose q n k) = choose (f q) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [choose]
  | succ n ih => cases k <;> simp [choose,ih]

theorem expansion_eval (q t : R) (n : ℕ) :
    (∏ j ∈ range n, (1 + q^j*t)) =
      ∑ k ∈ range (n+1), (q^(k.choose 2)*choose q n k)*t^k := by
  have h := congrArg (Polynomial.evalRingHom t) (expansion q n)
  simpa only [map_prod,map_sum,map_add,map_one,map_mul,map_pow,coe_evalRingHom,eval_C,eval_X] using h

end TunnellQBin

/- A finite balanced specialization of the Gaussian binomial theorem. -/

namespace TunnellBalanced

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

private theorem balanced_field (t : K) (ht : t ≠ 0) (N : ℕ) :
    (∏ i ∈ range N, (1-t^(2*i+1))^2) =
    ∑ k ∈ range (2*N+1), ((Int.negOnePow ((k:ℤ)-(N:ℤ)) : ℤ) : K) *
        t ^ (((k:ℤ)-(N:ℤ)).natAbs ^ 2) * TunnellQBin.choose (t^2) (2*N) k := by
  rw [←product_side t ht N, TunnellQBin.expansion_eval, Finset.mul_sum]
  apply sum_congr rfl
  intro k hk
  have hs : ((Int.negOnePow ((k:ℤ)-(N:ℤ)) : ℤ) : K) =
      (-1:K)^k * (-1:K)^N := by
    rw [Int.negOnePow_sub, Units.val_mul, Int.cast_mul, Int.cast_negOnePow_natCast,
      Int.cast_negOnePow_natCast]
  rw [hs, ← power_side t ht, neg_eq_neg_one_mul (t^(1-2*(N:ℤ))), mul_pow]
  ring

open Polynomial in
theorem balanced {R : Type*} [CommRing R] (t : R) (N : ℕ) :
    (∏ i ∈ range N, (1-t^(2*i+1))^2) =
    ∑ k ∈ range (2*N+1), ((Int.negOnePow ((k:ℤ)-(N:ℤ)) : ℤ) : R) *
        t ^ (((k:ℤ)-(N:ℤ)).natAbs^2) * TunnellQBin.choose (t^2) (2*N) k := by
  let x : ℤ[X] := X
  let f := algebraMap ℤ[X] (FractionRing ℤ[X])
  have hf : Function.Injective f := IsFractionRing.injective _ _
  have hx : f x ≠ 0 := by
    rw [← map_zero f]
    exact fun h ↦ Polynomial.X_ne_zero (hf h)
  have hpoly : (∏ i ∈ range N, (1-x^(2*i+1))^2) =
      ∑ k ∈ range (2*N+1), ((Int.negOnePow ((k:ℤ)-(N:ℤ)) : ℤ) : ℤ[X]) *
        x ^ (((k:ℤ)-(N:ℤ)).natAbs^2) * TunnellQBin.choose (x^2) (2*N) k := by
    apply hf
    simpa only [map_prod, map_sum, map_pow, map_sub, map_one, map_mul, map_intCast,
      TunnellQBin.map_choose] using balanced_field (f x) hx N
  let g := Polynomial.eval₂RingHom (Int.castRingHom R) t
  have hxt : g x = t := by simp [g,x]
  simpa only [map_prod, map_sum, map_pow, map_sub, map_one, map_mul, map_intCast,
    TunnellQBin.map_choose,hxt] using congrArg g hpoly

end TunnellBalanced

/- Finite Jacobi cubic identity by differentiating the Gaussian binomial theorem. -/

namespace TunnellCubicFinite

open Finset Polynomial TunnellQBin
open LaurentPolynomial hiding C

abbrev L := LaurentPolynomial ℤ
noncomputable abbrev q : L := T 1

lemma fac_ne (n : ℕ) : fac q n ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj he
  have e : (1 : ℤ[X]) = X^(j+1) := by
    apply Polynomial.toLaurent_injective
    simpa only [map_one,map_pow,toLaurent_X,q] using sub_eq_zero.mp he
  have c := congrArg (fun p : ℤ[X] => p.coeff 0) e
  simp at c

lemma choose_symm (m k : ℕ) (hk : k ≤ m) :
    choose q m k = choose q m (m-k) := by
  have a := factorial_formula q m k hk
  have b := factorial_formula q m (m-k) (by omega)
  rw [Nat.sub_sub_self hk, mul_right_comm] at b
  exact mul_right_cancel₀ (fac_ne k) (mul_right_cancel₀ (fac_ne (m-k)) (a.trans b.symm))

lemma derivative_monom {S : Type*} [CommRing S] (t a : S) (k : ℕ) :
    t * (derivative (C a * X^k)).eval t = (k:S)*a*t^k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [derivative_C_mul, derivative_X_pow_succ]
    simp only [eval_mul,eval_C,eval_pow,eval_X,pow_succ,Nat.cast_succ]
    ring

lemma weighted_expansion (n : ℕ) (t : L) :
    t * ((∏ j ∈ range n, (1 + C (q^j)*X)).derivative.eval t) =
      ∑ k ∈ range (n+1), (k:L)*(q^(k.choose 2)*choose q n k)*t^k := by
  rw [expansion, map_sum, eval_finsetSum, mul_sum]
  exact sum_congr rfl fun k _ => derivative_monom _ _ _

lemma reflected_fac (n : ℕ) :
    ∏ i ∈ range n, (1 - (T (-((i:ℤ)+1)) : L)) =
      (-1)^n * T (-((n+1).choose 2 : ℤ)) * fac q n := by
  induction n with
  | zero => simp [fac]
  | succ n ih =>
    rw [prod_range_succ, ih, fac_succ, pow_succ]
    have hp : (1 - (T (-((n:ℤ)+1)) : L)) =
      -T (-((n:ℤ)+1))*(1-q^(n+1)) := by
      simp only [q,T_pow,mul_one,Nat.cast_add,Nat.cast_one,mul_sub,neg_mul,← T_add,neg_add_cancel,T_zero]
      ring
    rw [hp]
    have he : ((n+1+1).choose 2 : ℤ) = ((n+1).choose 2 : ℤ) + (n+1:ℕ) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add]
      ring
    have ht : (T (-((n+1+1).choose 2:ℤ)) : L) =
        T (-((n+1).choose 2:ℤ)) * T (-((n:ℤ)+1)) := by
      rw [← T_add,he,Nat.cast_add,Nat.cast_one]
      congr 1
      ring
    rw [ht]
    ring

lemma weighted_root (n : ℕ) :
    let t : L := -T (-(n:ℤ))
    t * ((∏ j ∈ range (2*n+1), (1 + C (q^j)*X)).derivative.eval t) =
      (-1)^(n+1) * T (-((n+1).choose 2 : ℤ)) * fac q n ^ 2 := by
  dsimp only
  let t : L := -T (-(n:ℤ))
  let f (j : ℕ) : L[X] := 1+C (q^j)*X
  change t*((∏ j ∈ range (2*n+1), f j).derivative.eval t) = _
  have ev (j : ℕ) : (f j).eval t = 1-T ((j:ℤ)-n) := by
    simp only [f,t,q,eval_add,eval_one,eval_mul,eval_C,eval_X,T_pow,mul_one,mul_neg,← T_add,sub_eq_add_neg]
  have ht : t*q^n = -1 := by
    simp only [t,q,T_pow,mul_one,neg_mul,← T_add,neg_add_cancel,T_zero]
  have center : (f n).eval t = 0 := by simp [ev]
  have dc : (f n).derivative.eval t = q^n := by simp [f]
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

lemma double_choose (m : ℕ) : 2*(m.choose 2 : ℤ) = (m:ℤ)*(m-1:ℤ) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    nlinarith

noncomputable def weight (n r : ℕ) : L :=
  (-1)^(n+1)*T ((n+1).choose 2 : ℤ) *
    ((r:L)*(q^(r.choose 2)*choose q (2*n+1) r)*(-T (-(n:ℤ)))^r)

lemma weight_clean (n r : ℕ) : weight n r =
    (-1)^(n+1+r)*T (((n+1).choose 2 : ℤ) + (r.choose 2:ℤ) - (n:ℤ)*r) *
      (r:L) * choose q (2*n+1) r := by
  simp only [weight,q,neg_pow (T (-(n:ℤ)) : L),T_pow,mul_one,pow_add,sub_eq_add_neg,T_add,
    mul_neg, mul_comm (r:ℤ) (n:ℤ)]
  ring

lemma weight_pair (n k : ℕ) (hk : k ≤ n) :
    weight n (n-k) + weight n (n+1+k) =
      (-1)^k*(2*k+1:L)*q^((k+1).choose 2)*choose q (2*n+1) (n+1+k) := by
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
  have sign (a b : ℕ) : (-1:L)^(a+a+b) = (-1)^b := by
    rw [← two_mul, pow_add,pow_mul]
    norm_num
  rw [weight_clean,weight_clean,eL,eR, hc,
    show n+1+(n-k)=(n-k)+(n-k)+(k+1) by omega, sign,
    show n+1+(n+1+k)=(n+1)+(n+1)+k by omega,sign,pow_succ]
  rw [show (q^((k+1).choose 2):L)=T ((k+1).choose 2:ℤ) by simp only [q,T_pow,mul_one]]
  rw [Nat.cast_sub hk]
  push_cast
  ring

theorem cubic_laurent (n : ℕ) : fac q n ^ 2 =
    ∑ k ∈ range (n+1), (-1)^k * (2*k+1:L) * q^((k+1).choose 2) *
      choose q (2*n+1) (n+1+k) := by
  have h := (weighted_root n).symm.trans (weighted_expansion (2*n+1) (-T (-(n:ℤ))))
  have h' := congrArg (fun u:L => (-1)^(n+1)*T ((n+1).choose 2:ℤ) * u) h
  rw [mul_sum] at h'
  change _ = ∑ r ∈ range (2*n+1+1), weight n r at h'
  have hunit (a:ℕ) (b:ℤ) : ((-1)^a * T b:L) * ((-1)^a * T (-b)*fac q n^2) = fac q n^2 := by
    calc _ = (-1)^(a+a) * (T b*T (-b)) * fac q n^2 := by rw [pow_add]; ring
         _ = _ := by rw [← two_mul,pow_mul,← T_add,add_neg_cancel,T_zero]; norm_num
  rw [hunit,show 2*n+1+1=(n+1)+(n+1) by omega,sum_range_add] at h'
  rw [h',← sum_range_reflect (weight n) (n+1), ←sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  have hk' := mem_range.mp hk
  simpa only [Nat.add_sub_cancel] using weight_pair n k (by omega)

end TunnellCubicFinite

/- Specialize the finite Jacobi identity from the universal Laurent polynomial. -/

namespace TunnellCubicFinite

open Polynomial Finset TunnellQBin

theorem cubic {R : Type*} [CommRing R] (q : R) (N : ℕ) :
    fac q N ^ 2 = ∑ k ∈ range (N+1), (-1)^k * (2*k+1:R) *
      q^((k+1).choose 2) * TunnellQBin.choose q (2*N+1) (N+1+k) := by
  have hp : fac (X : ℤ[X]) N ^ 2 = ∑ k ∈ range (N+1), (-1)^k * (2*k+1:ℤ[X]) *
      X^((k+1).choose 2) * TunnellQBin.choose (X : ℤ[X]) (2*N+1) (N+1+k) := by
    apply Polynomial.toLaurent_injective
    simpa only [fac, map_pow, map_prod, map_sub, map_one, map_sum, map_mul, map_add,
      map_neg, map_ofNat, map_natCast, map_choose, toLaurent_X] using cubic_laurent N
  let g := Polynomial.eval₂RingHom (Int.castRingHom R) q
  have hx : g X = q := by simp [g]
  simpa only [fac, map_pow, map_prod, map_sub, map_one, map_sum, map_mul, map_add,
    map_neg, map_ofNat, map_natCast, map_choose, hx] using congrArg g hp


end TunnellCubicFinite

/- Truncate the centered finite Jacobi identities at arbitrary degree. -/

namespace TunnellTruncated

open TunnellQBin Polynomial Finset

variable {R : Type*} [CommRing R]

lemma triangle_ge (k : ℕ) : k ≤ (k+1).choose 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.choose_succ_succ,Nat.choose_one_right]; omega

theorem cubic_stabilized (q : R) (d N : ℕ) (hN : 2*d ≤ N) (hq : q^(d+1)=0)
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

lemma map_fac {S : Type*} [CommRing S] (f : R →+* S) (q : R) (n : ℕ) :
    f (fac q n) = fac (f q) n := by simp [fac]

lemma poly_fac (s n : ℕ) :
    fac ((X : ℤ[X])^s) n = ∏ t ∈ Icc 1 n, (1-X^(s*t)) := by
  induction n with
  | zero => simp [fac]
  | succ n ih =>
    rw [fac_succ,ih,prod_Icc_succ_top (by omega : 1 ≤ n+1),← pow_mul]

noncomputable def trunc (d : ℕ) := AdjoinRoot.mk ((X : ℤ[X])^(d+1))

lemma nilpotent_trunc (d : ℕ) : (trunc d X)^(d+1)=0 := by
  rw [← map_pow]
  exact AdjoinRoot.mk_self

lemma trunc_pow (d s : ℕ) (hs : s ≠ 0) : (trunc d (X^s))^(d+1)=0 := by
  rw [map_pow,← pow_mul,mul_comm,pow_mul,nilpotent_trunc,zero_pow hs]

theorem cubic_congruence
    (hc : ∀ N : ℕ, let q := (X:ℤ[X])^8
      fac q N ^ 2 = ∑ k ∈ range (N+1),
        ((-1:ℤ[X])^k * (2*(k:ℤ[X])+1)) * q^((k+1).choose 2) * choose q (2*N+1) (N+1+k)) :
    TunnellJacobiFiniteBridge.H1 := by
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

lemma fac_even_odd (t : R) (N : ℕ) :
    fac t (2*N) = fac (t^2) N * (∏ i ∈ range N, (1-t^(2*i+1))) := by
  induction N with
  | zero => simp [fac]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega,fac_succ,fac_succ,ih,fac_succ,prod_range_succ,
      ← pow_mul,show 2*(n+1) = 2*n+1+1 by omega]
    ring

lemma centered_sum (N : ℕ) (f : ℤ → R) :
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

theorem theta_stabilized (t : R) (d N : ℕ) (hN : 2*d ≤ N) (ht : t^(d+1)=0)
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

theorem theta_congruence
    (hc : ∀ (d N : ℕ), let t := trunc d (X^4)
      (∏ i ∈ range N, (1-t^(2*i+1))^2) = ∑ k ∈ range (2*N+1),
        (((((k:ℤ)-(N:ℤ)).negOnePow : ℤ) : _) * t^(((k:ℤ)-(N:ℤ)).natAbs^2)) *
          choose (t^2) (2*N) k) : TunnellJacobiFiniteBridge.H2 := by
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

end TunnellTruncated

/- The arithmetic of the base congruent-number cusp form. -/

namespace TunnellArithmetic

open Polynomial Finset TunnellGaussian TunnellEtaLattice

theorem eta_eq_mass (h₁ : TunnellJacobiFiniteBridge.H1) (h₂ : TunnellJacobiFiniteBridge.H2) (n : ℕ) :
    (X * ∏ i ∈ Icc 1 n, ((1-(X:ℤ[X])^(4*i))^2*(1-X^(8*i))^2)).coeff n = (mass n).re := by
  rw [TunnellJacobiFiniteBridge.unary_to_lattice h₁ h₂, mass_eq_lattice]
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

end TunnellArithmetic

namespace TunnellCMLSeries

open TunnellGaussian Finset

noncomputable def twistSign (n m : ℕ) : ℤ := if Odd m then jacobiSym n m else 0

lemma mass_one : mass 1 = 1 := by
  have e : shell 1 = {1} := by
    ext z
    rw [mem_shell,mem_singleton]
    constructor
    · rintro ⟨hz,hn⟩
      exact primary_unit_eq_one hz (Zsqrtd.norm_eq_one_iff.mp hn)
    · rintro rfl
      exact ⟨(primary_iff _).mpr (by decide),by simp⟩
  simp [mass,e]

lemma twistSign_one (n : ℕ) : twistSign n 1 = 1 := by simp [twistSign]

lemma twistSign_mul (n a b : ℕ) : twistSign n (a*b) = twistSign n a * twistSign n b := by
  by_cases ha : Odd a <;> by_cases hb : Odd b <;> simp [twistSign, Nat.odd_mul, ha, hb]
  exact jacobiSym.mul_right' _ (fun e => by simp [e] at ha) (fun e => by simp [e] at hb)

lemma twistSign_pow (n a k : ℕ) : twistSign n (a^k) = twistSign n a ^ k := by
  induction k with
  | zero => simp [twistSign_one]
  | succ k ih => rw [pow_succ,twistSign_mul,ih,pow_succ]

lemma twistSign_prime (n : ℕ) (p : Nat.Primes) [Fact p.val.Prime] (hp : p.val ≠ 2) :
    twistSign n p.val = quadraticChar (ZMod p.val) (n : ZMod p.val) := by
  have ho : Odd p.val := Nat.odd_iff.mpr (p.property.eq_two_or_odd.resolve_left hp)
  dsimp only [twistSign]
  rw [if_pos ho, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym]
  simp

lemma twistSign_bad (n : ℕ) (p : Nat.Primes) (hp : p.val ∣ 2*n) : twistSign n p.val = 0 := by
  let : Fact p.val.Prime := ⟨p.property⟩
  by_cases h : p.val = 2
  · simp [twistSign,h]
  · have hd : p.val ∣ n := (p.property.dvd_mul.mp hp).resolve_left
      (fun e => h ((Nat.prime_dvd_prime_iff_eq p.property Nat.prime_two).mp e))
    rw [twistSign_prime n p h, (ZMod.natCast_eq_zero_iff n _).mpr hd, quadraticChar_zero]

noncomputable def gaussCoeff (n m : ℕ) : ℂ := (twistSign n m:ℂ) * ((mass m).re : ℂ)

noncomputable def curveTrace (n : ℕ) (p : Nat.Primes) : ℤ :=
  letI : NeZero p.val := ⟨p.property.ne_zero⟩
  (p.val:ℤ) - (univ.filter (fun xy : ZMod p.val × ZMod p.val =>
    xy.2^2 = xy.1^3 - (n : ZMod p.val)^2 * xy.1)).card

lemma gaussCoeff_prime (n : ℕ) (p : Nat.Primes) (hp : ¬ p.val ∣ 2*n) :
    gaussCoeff n p.val = (curveTrace n p : ℂ) := by
  let : Fact p.val.Prime := ⟨p.property⟩
  have hp2 : p.val ≠ 2 := fun h => hp (h ▸ dvd_mul_right _ _)
  have hpn : ¬ p.val ∣ n := fun h => hp (dvd_mul_of_dvd_right h 2)
  rw [gaussCoeff,twistSign_prime n p hp2,TunnellSplitMass.trace_mass_odd p hp2]
  simpa only [curveTrace,Int.cast_mul,Nat.cast_one,one_pow,one_mul] using congrArg (fun z : ℤ => (z:ℂ)) (traceOfFrobenius_twist n p hp2 hpn).symm

lemma gaussCoeff_rec (n : ℕ) (p : Nat.Primes) (hp : ¬ p.val ∣ 2*n) (k : ℕ) :
    gaussCoeff n (p.val^(k+2)) = gaussCoeff n p.val * gaussCoeff n (p.val^(k+1)) -
      (p.val : ℂ)*gaussCoeff n (p.val^k) := by
  let : Fact p.val.Prime := ⟨p.property⟩
  have hp2 : p.val ≠ 2 := fun h => hp (h ▸ dvd_mul_right _ _)
  have hpn : ¬ p.val ∣ n := fun h => hp (dvd_mul_of_dvd_right h 2)
  have hs : ((twistSign n p.val : ℤ):ℂ)^2 = 1 := by
    rw [twistSign_prime n p hp2]; exact_mod_cast quadraticChar_sq_one ((ZMod.natCast_eq_zero_iff n p.val).not.mpr hpn)
  simp only [gaussCoeff,twistSign_pow,Int.cast_pow,coefficient_prime_power p.val p.property hp2 k,
    Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  linear_combination -((twistSign n p.val:ℂ)^k*p.val*((mass (p.val^k)).re:ℂ))*hs

end TunnellCMLSeries

end

section

namespace TunnellBaseTranslations
open MatrixGroups UpperHalfPlane Finset

namespace TunnellTranslate

open Matrix MatrixGroups ConjAct Pointwise UpperHalfPlane ModularForm
open Matrix.GeneralLinearGroup

lemma rational_translation_map (r : ℚ) :
    (upperRightHom r).map (Rat.castHom ℝ) = upperRightHom (r : ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma translate_apply {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (F : CuspForm Γ k)
    (r : ℝ) (τ : ℍ) : (CuspForm.translate F (upperRightHom r)) τ = F (r +ᵥ τ) := by
  change (⇑F ∣[k] (upperRightHom r)) τ = _
  have hact : upperRightHom r • τ = r +ᵥ τ := by
    ext
    simp [σ, num, denom, coe_vadd, UpperHalfPlane.coe_smul, add_comm]
  simp_rw [slash_def, hact]
  simp [σ, denom, val_det_apply]

theorem exists_sum_rational_translates {ι : Type*} [Fintype ι]
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] (hwidth : Γ.strictWidthInfty = 1)
    {k : ℤ} (F : CuspForm Γ k) (r : ι → ℚ) (c : ι → ℂ) :
    ∃ H : Subgroup (GL (Fin 2) ℝ), H.IsArithmetic ∧ H.strictWidthInfty = 1 ∧
      ∃ G : CuspForm H k, ∀ τ : ℍ, G τ = ∑ i, c i * F ((r i : ℝ) +ᵥ τ) := by
  classical
  let T (i : ι) := upperRightHom (r i : ℝ)
  let C (i : ι) := (toConjAct (T i)⁻¹) • Γ
  have hC (i : ι) : (C i).IsArithmetic := by
    have h := Subgroup.IsArithmetic.conj Γ (upperRightHom (r i))⁻¹
    simpa only [map_inv, rational_translation_map, C, T] using h
  let H := 𝒮ℒ ⊓ Finset.univ.inf C
  have hH (s : Finset ι) : (𝒮ℒ ⊓ s.inf C).IsArithmetic := by
    induction s using Finset.induction_on with
    | empty => simpa using (inferInstance : Subgroup.IsArithmetic 𝒮ℒ)
    | insert i s hi ih =>
      rw [Finset.inf_insert, inf_left_comm]
      exact @Subgroup.IsArithmetic.inter _ _ (hC i) ih
  have harith : H.IsArithmetic := hH Finset.univ
  have hHC (i : ι) : H ≤ C i := inf_le_right.trans (Finset.inf_le (Finset.mem_univ i))
  have hunit : upperRightHom (1 : ℝ) ∈ Γ := by
    have h := Γ.strictWidthInfty_mem_strictPeriods
    rwa [hwidth, Subgroup.mem_strictPeriods_iff] at h
  have hcunit (i : ι) : upperRightHom (1 : ℝ) ∈ C i := by
    change upperRightHom 1 ∈ toConjAct (T i)⁻¹ • Γ
    rw [map_inv, Subgroup.mem_inv_pointwise_smul_iff, toConjAct_smul]
    have hcomm : T i * upperRightHom 1 = upperRightHom 1 * T i := by
      simp only [T, ← AddChar.map_add_eq_mul, add_comm]
    rwa [hcomm, mul_assoc, mul_inv_cancel, mul_one]
  have hperiods : H.strictPeriods = AddSubgroup.zmultiples 1 := by
    apply le_antisymm
    · rw [← Subgroup.strictPeriods_SL2Z]
      exact fun x hx => Subgroup.mem_strictPeriods_iff.mpr
        ((Subgroup.mem_strictPeriods_iff.mp hx).1)
    · apply AddSubgroup.zmultiples_le.mpr
      apply Subgroup.mem_strictPeriods_iff.mpr
      constructor
      · have h := (AddSubgroup.mem_zmultiples (1 : ℝ))
        rwa [← Subgroup.strictPeriods_SL2Z, Subgroup.mem_strictPeriods_iff] at h
      · simpa [Finset.inf_eq_iInf] using hcunit
  have hHW : H.strictWidthInfty = 1 := by
    rw [Subgroup.strictPeriods_eq_zmultiples_strictWidthInfty, Eq.comm,
      AddSubgroup.zmultiples_eq_zmultiples_iff
        (not_isOfFinAddOrder_of_isAddTorsionFree one_ne_zero)] at hperiods
    grind [Subgroup.strictWidthInfty_nonneg]
  let restrictCusp {H Γ : Subgroup (GL (Fin 2) ℝ)} (h : H ≤ Γ) {k : ℤ} (F : CuspForm Γ k) :
      CuspForm H k := {
    toFun := F
    slash_action_eq' g hg := F.slash_action_eq' g (h hg)
    holo' := F.holo'
    zero_at_cusps' hc := F.zero_at_cusps' (hc.mono h) }
  let forms (i : ι) : CuspForm H k := restrictCusp (hHC i) (CuspForm.translate F (T i))
  refine ⟨H, harith, hHW, ∑ i, c i • forms i, ?_⟩
  intro τ
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl (fun i _ => congrArg (c i * ·) (translate_apply F _ τ))

end TunnellTranslate

namespace TunnellTwistFourier
open UpperHalfPlane MatrixGroups
open scoped Real

lemma translated_qpow {N : ℕ} [NeZero N] (j : ZMod N) (z : ℍ) (m : ℕ) :
    Function.Periodic.qParam 1 (((-(j.val : ℝ) / (N : ℝ)) +ᵥ z : ℍ) : ℂ) ^ m =
      ZMod.stdAddChar (-(j * (m : ZMod N))) * Function.Periodic.qParam 1 (z : ℂ) ^ m := by
  have h := ZMod.stdAddChar_coe (N := N) (-((j.val : ℤ) * m))
  push_cast at h
  rw [ZMod.natCast_zmod_val] at h
  rw [h]
  simp only [Function.Periodic.qParam, UpperHalfPlane.coe_vadd, Complex.ofReal_div,
    Complex.ofReal_neg, Complex.ofReal_natCast, Complex.ofReal_one, div_one,
    ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  ring

theorem twist_coefficients {N : ℕ} [NeZero N] (w : ZMod N → ℂ)
    {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] [Γ'.IsArithmetic]
    (hΓ : Γ.strictWidthInfty = 1) (hΓ' : Γ'.strictWidthInfty = 1)
    (F : CuspForm Γ 2) (G : CuspForm Γ' 2)
    (heq : ∀ z : ℍ, G z = ∑ j : ZMod N,
      (ZMod.dft.symm w) j * F ((-(j.val : ℝ) / (N : ℝ)) +ᵥ z)) (m : ℕ) :
    (qExpansion 1 G).coeff m = w (m : ZMod N) * (qExpansion 1 F).coeff m := by
  let c := ZMod.dft.symm w
  have hper : (1 : ℝ) ∈ Γ.strictPeriods := hΓ ▸ Γ.strictWidthInfty_mem_strictPeriods
  have hper' : (1 : ℝ) ∈ Γ'.strictPeriods := hΓ' ▸ Γ'.strictWidthInfty_mem_strictPeriods
  symm
  apply ModularFormClass.qExpansion_coeff_unique one_pos hper' _ m
  intro z
  rw [heq z]
  have hterm (j : ZMod N) := (ModularForm.hasSum_qExpansion F one_pos hper
    ((-(j.val : ℝ) / (N : ℝ)) +ᵥ z)).mul_left (c j)
  have hsum := hasSum_sum (s := Finset.univ) (fun j _ => hterm j)
  apply hsum.congr_fun
  intro k
  simp only [translated_qpow, smul_eq_mul]
  have heval : ∑ j : ZMod N, ZMod.stdAddChar (-(j * (k : ZMod N))) * c j = w k := by
    simpa only [ZMod.dft_apply, smul_eq_mul] using congrFun (ZMod.dft.apply_symm_apply w) (k : ZMod N)
  rw [← heval, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

end TunnellTwistFourier
end TunnellBaseTranslations

end

section

/- Disk primitive and level-two Fricke transformation for the conductor-32 eta product. -/

namespace TunnellFricke

open Complex hiding eta
open Function ModularForm Set Filter Metric
open UpperHalfPlane hiding I
open scoped Real Topology

noncomputable def h (z : ℂ) := eta z ^2 * eta (2*z)^2
noncomputable def W (z : ℂ) := -1/(2*z)
noncomputable def disk (q : ℂ) := (∏' n : ℕ, (1-(q^4)^(n+1)))^2 *
  (∏' n : ℕ, (1-(q^8)^(n+1)))^2

lemma disk_hol : DifferentiableOn ℂ disk (ball 0 1) := by
  have hc (a : ℕ) (ha : 0<a) : MapsTo (fun q : ℂ => q^a) (ball 0 1) (ball 0 1) := by
    intro q hq
    simpa [mem_ball,norm_pow] using pow_lt_one₀ (norm_nonneg q) (by simpa using hq) ha.ne'
  have hf (a : ℕ) (ha : 0<a) := differentiableOn_tprod_one_sub_pow.comp
    (show DifferentiableOn ℂ (fun q : ℂ => q^a) (ball 0 1) by fun_prop) (hc a ha)
  exact ((hf 4 (by decide)).pow 2).mul ((hf 8 (by decide)).pow 2)

lemma disk_rot (q : ℂ) : disk (I*q) = disk q := by
  simp [disk,mul_pow,I_pow_four,show Complex.I^8=1 by rw [show 8=4*2 by decide,pow_mul,I_pow_four,one_pow]]

lemma present (z : ℂ) : h z = Periodic.qParam 4 z * disk (Periodic.qParam 4 z) := by
  have h1 : Periodic.qParam 1 z = Periodic.qParam 4 z ^4 := by
    simp only [Periodic.qParam,← Complex.exp_nat_mul]; push_cast; congr 1; ring
  have h2 : Periodic.qParam 1 (2*z) = Periodic.qParam 4 z ^8 := by
    simp only [Periodic.qParam,← Complex.exp_nat_mul]; push_cast; congr 1; ring
  have h0 : Periodic.qParam 24 z ^2 * Periodic.qParam 24 (2*z)^2 = Periodic.qParam 4 z := by
    simp only [Periodic.qParam,← Complex.exp_nat_mul,← Complex.exp_add]; push_cast; congr 1; ring
  simp only [h,eta,eta_q,h1,h2,mul_pow,disk]
  linear_combination (∏' k : ℕ, (1-(Periodic.qParam 4 z ^ 4)^(k+1)))^2 *
    (∏' k : ℕ, (1-(Periodic.qParam 4 z ^ 8)^(k+1)))^2 * h0

lemma sq_csqrt (z : ℂ) (hz : z ≠ 0) : sqrt z ^ 2 = z := by
  rw [sqrt_eq_exp hz,← exp_nat_mul]
  convert Complex.exp_log hz using 2
  ring

lemma eta_S_sq (z : ℂ) (hz : 0<z.im) : eta (-1/z)^2 = (-I)*z*eta z^2 := by
  have e : eta (-1/z) = (sqrt I)⁻¹*(sqrt z * eta z) := eta_comp_eq_csqrt_I_inv hz
  rw [e,mul_pow,mul_pow,inv_pow,sq_csqrt I I_ne_zero,sq_csqrt z (ne_zero (⟨z,hz⟩:ℍ)),inv_I]
  ring

lemma h_fricke (z : ℂ) (hz : 0<z.im) : h (W z) = -2*z^2*h z := by
  have hz' : 0<(2*z).im := by simpa [mul_im] using hz
  have hz0 := ne_zero (⟨z,hz⟩:ℍ)
  simp only [h,W,eta_S_sq _ hz',show 2*(-1/(2*z)) = -1/z by field_simp,eta_S_sq _ hz]
  linear_combination 2*z^2*eta z^2*eta (2*z)^2*I_sq

lemma W_mem {z : ℂ} (hz : 0<z.im) : 0<(W z).im := by
  have h2 : 0<(2*z).im := by simpa [mul_im] using hz
  simpa [W,neg_div] using (⟨2*z,h2⟩:ℍ).im_inv_neg_coe_pos

noncomputable def c : ℂ := 2*(Real.pi:ℂ)*I/4

lemma hasDeriv_q (z : ℂ) : HasDerivAt (Periodic.qParam 4) (c*Periodic.qParam 4 z) z := by
  have e : Periodic.qParam 4 = fun z => exp (c*z) := by
    ext z
    simp only [Periodic.qParam,c]
    push_cast
    congr 1
    ring
  rw [e]
  simpa [mul_comm] using ((hasDerivAt_id z).const_mul c).cexp

lemma q_T (z : ℂ) : Periodic.qParam 4 (z+1) = I*Periodic.qParam 4 z := by
  simp only [Periodic.qParam]
  push_cast
  rw [show 2*(Real.pi:ℂ)*I*(z+1)/4 = Real.pi/2*I + 2*Real.pi*I*z/4 by ring,
    exp_add,exp_pi_div_two_mul_I]

theorem primitive :
    ∃ J : ℂ → ℂ, (∀ z, 0<z.im → HasDerivAt J (c*h z) z) ∧
      Tendsto J (comap Complex.im atTop) (𝓝 0) ∧
      (∀ z, 0<z.im → J (z+1) = I*J z) ∧
      ∃ C : ℂ, ∀ z, 0<z.im → J (W z) = C-J z := by
  obtain ⟨G,hG0,hG⟩ := disk_hol.isExactOn_ball.with_val_at 0 0
  let J (z : ℂ) := G (Periodic.qParam 4 z)
  have qmem {z : ℂ} (hz : 0<z.im) : Periodic.qParam 4 z ∈ ball 0 1 := by
    simpa using Periodic.norm_qParam_lt_one (by norm_num : (0:ℝ)<4) hz
  have hJ (z : ℂ) (hz : 0<z.im) : HasDerivAt J (c*h z) z := by
    rw [show c*h z = disk (Periodic.qParam 4 z)*(c*Periodic.qParam 4 z) by rw [present]; ring]
    exact (hG _ (qmem hz)).comp z (hasDeriv_q z)
  have h0 : Tendsto J (comap Complex.im atTop) (𝓝 0) := by
    have hh := (hG 0 (mem_ball_self (by norm_num))).continuousAt.tendsto
    rw [hG0] at hh
    exact hh.comp ((Periodic.qParam_tendsto (by norm_num : (0:ℝ)<4)).mono_right nhdsWithin_le_nhds)
  have hA {q : ℂ} (hq : q ∈ ball 0 1) : I*q ∈ ball 0 1 := by simpa [mem_ball] using hq
  have da {q : ℂ} (hq : q ∈ ball 0 1) : HasDerivAt (fun w => G (I*w)) (I*disk q) q := by
    simpa only [Function.comp_def,id_eq, mul_one,disk_rot, mul_comm (disk q) I] using (hG _ (hA hq)).comp q ((hasDerivAt_id q).const_mul I)
  have db {q : ℂ} (hq : q ∈ ball 0 1) : HasDerivAt (fun w => I*G w) (I*disk q) q := (hG _ hq).const_mul I
  have rot : (ball 0 1).EqOn (fun w => G (I*w)) (fun w => I*G w) := by
    refine isOpen_ball.eqOn_of_deriv_eq (convex_ball (0:ℂ) 1).isPreconnected
      (fun q hq => (da hq).differentiableAt.differentiableWithinAt)
      (fun q hq => (db hq).differentiableAt.differentiableWithinAt)
      (fun q hq => (da hq).deriv.trans (db hq).deriv.symm) (x:=0) (by simp) ?_
    simp [hG0]
  refine ⟨J,hJ,h0,fun z hz => ?_,?_⟩
  · simpa [J,q_T] using rot (qmem hz)
  · have dW (z : ℂ) (hz : 0<z.im) : HasDerivAt W (1/(2*z^2)) z := by
      have hz0 := ne_zero (⟨z,hz⟩:ℍ)
      have hh := (hasDerivAt_const z (-1:ℂ)).div ((hasDerivAt_id z).const_mul 2) (mul_ne_zero two_ne_zero hz0)
      change HasDerivAt W ((0*(2*z)-(-1)*(2*1))/(2*z)^2) z at hh
      rwa [show (0*(2*z)-(-1)*(2*1))/(2*z)^2 = 1/(2*z^2) by field_simp; ring] at hh
    have da (z : ℂ) (hz : 0<z.im) : HasDerivAt (fun w => J (W w)) (-(c*h z)) z := by
      have hz0 := ne_zero (⟨z,hz⟩:ℍ)
      rw [show -(c*h z) = c*h (W z)*(1/(2*z^2)) by rw [h_fricke z hz]; field_simp]
      exact (hJ (W z) (W_mem hz)).comp z (dW z hz)
    have db (z : ℂ) (hz : 0<z.im) := (hJ z hz).neg
    obtain ⟨C,hC⟩ := isOpen_upperHalfPlaneSet.exists_eq_add_of_deriv_eq
      (convex_halfSpace_im_gt 0).isPreconnected
      (fun z hz => (da z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (db z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (da z hz).deriv.trans (db z hz).deriv.symm)
    exact ⟨C,fun z hz => by simpa [sub_eq_add_neg,add_comm] using hC hz⟩

end TunnellFricke

end

section

/-
# The base cusp form for the congruent-number curves

The twelfth power of the eta product is a product of two rational dilates of
the modular discriminant. Its multiplier therefore has finite image, and on
the kernel the eta product is a weight-two cusp form. Its period is one.
Uniform convergence of the truncated products on compact subsets of the disk
identifies the Fourier coefficients with the prescribed integer coefficients.
-/

namespace TunnellRoot

open Complex UpperHalfPlane Matrix MatrixGroups ModularForm
open scoped Manifold Topology

lemma pow_slash (f : ℍ → ℂ) (g : SL(2, ℤ)) (k n : ℕ) :
    (f ^ n) ∣[((n*k : ℕ) : ℤ)] g = (f ∣[(k:ℤ)] g) ^ n := by
  induction n with
  | zero =>
    ext z
    simp [SL_slash_apply]
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul, Nat.cast_add, mul_slash_SL2, ih, pow_succ]

lemma zero_of_twelfth_power {f : ℍ → ℂ} (h : IsZeroAtImInfty (f ^ 12)) : IsZeroAtImInfty f := by
  rw [isZeroAtImInfty_iff] at h ⊢
  intro ε hε
  obtain ⟨b,hb⟩ := h (ε^12) (by positivity)
  refine ⟨b, fun z hz => ?_⟩
  have ht := hb z hz
  simp only [Pi.pow_apply, norm_pow] at ht
  exact le_of_pow_le_pow_left₀ (by decide : 12 ≠ 0) hε.le ht

lemma constant_of_twelfth_power (q : ℍ → ℂ) (hq : Continuous q) (hp : ∀ z, q z ^ 12 = 1)
    (x y : ℍ) : q x = q y := by
  let Z := Polynomial.nthRootsFinset 12 (1:ℂ)
  apply isPreconnected_univ.constant_of_mapsTo (T := (Z : Set ℂ)) Z.finite_toSet.isDiscrete
    hq.continuousOn _ (Set.mem_univ x) (Set.mem_univ y)
  exact fun z _ => (Polynomial.mem_nthRootsFinset (by decide : 0 < 12) 1).mpr (hp z)

theorem exists_cusp_root {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] (hT : ModularGroup.T ∈ Γ)
    (f : ℍ → ℂ) (hhol : MDiff f) (hf : ∀ z, f z ≠ 0)
    (hperiod : f ∣[(2 : ℤ)] ModularGroup.T = f)
    (F : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) 24) (hpow : ⇑F = f ^ 12) :
    ∃ H : Subgroup SL(2, ℤ), H.FiniteIndex ∧ ModularGroup.T ∈ H ∧
      ∃ G : CuspForm (H : Subgroup (GL (Fin 2) ℝ)) 2, ⇑G = f := by
  classical
  let base : ℍ := UpperHalfPlane.I
  let ratio (g : Γ) (z : ℍ) := (f ∣[(2 : ℤ)] (g.val)) z / f z
  have hpowg (g : Γ) : (f ∣[(2 : ℤ)] (g.val)) ^ 12 = f^12 := by
    have hh : (f^12) ∣[(24:ℤ)] g.val = (f∣[(2:ℤ)]g.val)^12 := pow_slash f g.val 2 12
    rw [← hh, ← hpow]
    exact F.slash_action_eq' _ ⟨g.val,g.property,rfl⟩
  have hrpow (g : Γ) (z : ℍ) : ratio g z ^ 12 = 1 := by
    have ht := congrFun (hpowg g) z
    change ((f ∣[(2 : ℤ)] (g.val)) z)^12 = f z ^12 at ht
    dsimp only [ratio]
    rw [div_pow, ht, div_self (pow_ne_zero _ (hf z))]
  have hrc (g : Γ) (z : ℍ) : ratio g z = ratio g base := by
    apply constant_of_twelfth_power _ _ (hrpow g)
    exact (hhol.slash 2 (g.val : GL (Fin 2) ℝ)).continuous.div hhol.continuous hf
  have hslash (g : Γ) : f ∣[(2 : ℤ)] g.val = ratio g base • f := by
    funext z
    exact (div_eq_iff (hf z)).mp (hrc g z)
  let χ : Γ →* ℂ := {
    toFun := fun g => ratio g base
    map_one' := by simp [ratio, hf]
    map_mul' := by
      intro g h
      have heq : (f ∣[(2 : ℤ)] ((g*h).val)) = (ratio g base * ratio h base) • f := by
        rw [Subgroup.coe_mul, SlashAction.slash_mul, hslash g, SL_slash,
          smul_slash, ← SL_slash, hslash h]
        simp [σ, smul_smul]
      exact (div_eq_iff (hf base)).mpr (congrFun heq base) }
  let χ' : Γ →* rootsOfUnity 12 ℂ := χ.toHomUnits.codRestrict _ (fun g => by
    change χ.toHomUnits g ^ 12 = 1
    ext
    exact hrpow g base)
  let H := χ'.ker.map Γ.subtype
  have hH : H.FiniteIndex := by
    constructor
    rw [Subgroup.index_map_subtype]
    exact Nat.mul_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := χ'.ker)) (Subgroup.FiniteIndex.index_ne_zero (H := Γ))
  have hker (g : Γ) : g ∈ χ'.ker ↔ ratio g base = 1 := by
    change χ' g = 1 ↔ _
    simp only [Subtype.ext_iff, Units.ext_iff]
    rfl
  have hsH (γ : SL(2, ℤ)) (hγ : γ ∈ H) : f ∣[(2 : ℤ)] γ = f := by
    obtain ⟨g,hg,rfl⟩ := hγ
    change f ∣[(2:ℤ)] g.val = f
    rw [hslash g, hker g |>.mp hg, one_smul]
  have hT' : ModularGroup.T ∈ H := by
    refine ⟨⟨_,hT⟩, (hker _).mpr ?_, rfl⟩
    simp [ratio, hperiod, hf]
  refine ⟨H,hH,hT', { toFun := f, slash_action_eq' := ?_, holo' := hhol, zero_at_cusps' := ?_ }, rfl⟩
  · rintro _ ⟨γ,hγ,rfl⟩
    exact hsH γ hγ
  · intro c hc
    have hsub : (H : Subgroup (GL (Fin 2) ℝ)) ≤ (Γ : Subgroup (GL (Fin 2) ℝ)) := by
      apply Subgroup.map_mono
      rintro γ ⟨g,-,rfl⟩
      exact g.property
    have hcSL : IsCusp c 𝒮ℒ := hc.mono (Subgroup.map_le_range _ _)
    apply (OnePoint.isZeroAt_iff_forall_SL2Z hcSL).mpr
    intro γ hγ
    apply zero_of_twelfth_power
    have hh : (f^12) ∣[(24:ℤ)] γ = (f∣[(2:ℤ)]γ)^12 := pow_slash f γ 2 12
    rw [← hh, ← hpow]
    exact ((OnePoint.isZeroAt_iff_forall_SL2Z hcSL).mp (F.zero_at_cusps' (hc.mono hsub))) γ hγ

end TunnellRoot

namespace TunnellRoot

open Complex UpperHalfPlane Matrix MatrixGroups ModularForm
open Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup ConjAct Pointwise
open scoped Manifold

noncomputable def dilation (d : ℕ) (hd : 0 < d) : GL (Fin 2) ℚ :=
  mkOfDetNeZero !![(d:ℚ), 0; 0, 1] (by simp [Matrix.det_fin_two, hd.ne'])

noncomputable def dilR (d : ℕ) (hd : 0 < d) : GL (Fin 2) ℝ :=
  (dilation d hd).map (Rat.castHom ℝ)

lemma val_dilR (d : ℕ) (hd : 0 < d) : ((dilR d hd : GL (Fin 2) ℝ) : Matrix _ _ _) =
    !![(d:ℝ), 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dilR, dilation, mkOfDetNeZero]

lemma det_dilR (d : ℕ) (hd : 0 < d) : (dilR d hd).det.val = d := by
  rw [val_det_apply, val_dilR, Matrix.det_fin_two]
  simp

lemma delta_dilate_slash (d : ℕ) (hd : 0 < d) (τ : ℍ) :
    CuspForm.translate CuspForm.discriminant (dilR d hd) τ =
    ModularForm.eta ((d:ℂ) * (τ : ℂ)) ^ 24 * (d : ℂ)^11 := by
  let g := dilR d hd
  have hdet : g.det.val = (d : ℝ) := det_dilR d hd
  have hpos : 0 < g.det.val := hdet ▸ (by exact_mod_cast hd)
  have hz : ↑(g • τ) = (d : ℂ) * (τ : ℂ) := by
    simp [UpperHalfPlane.coe_smul_of_det_pos hpos, num, denom, g,
      val_dilR]
  change (⇑CuspForm.discriminant ∣[(12:ℤ)] g) τ = _
  simp only [slash_apply, σ, hdet,
    CuspForm.coe_discriminant, ModularForm.discriminant, hz]
  simp [denom, g, val_dilR]
  norm_num [hd]

noncomputable def dilConj (d : ℕ) (hd : 0 < d) : Subgroup (GL (Fin 2) ℝ) :=
  toConjAct (dilR d hd)⁻¹ • 𝒮ℒ

lemma arith_dilConj (d : ℕ) (hd : 0 < d) : (dilConj d hd).IsArithmetic := by
  simpa only [map_inv, dilConj, dilR] using Subgroup.IsArithmetic.conj 𝒮ℒ (dilation d hd)⁻¹

lemma T_mem_dilConj (d : ℕ) (hd : 0 < d) : mapGL ℝ ModularGroup.T ∈ dilConj d hd := by
  change _ ∈ toConjAct (dilR d hd)⁻¹ • 𝒮ℒ
  rw [map_inv, Subgroup.mem_inv_pointwise_smul_iff, toConjAct_smul]
  refine ⟨ModularGroup.T ^ (d:ℤ), ?_⟩
  apply (eq_mul_inv_iff_mul_eq).mpr
  apply Units.ext
  change (mapGL ℝ (ModularGroup.T ^ (d:ℤ))).val * (dilR d hd).val = (dilR d hd).val * (mapGL ℝ ModularGroup.T).val
  simp only [val_dilR, mapGL_coe_matrix, map_apply_coe, ModularGroup.coe_T_zpow, ModularGroup.coe_T]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

private def restrictCusp {H Γ : Subgroup (GL (Fin 2) ℝ)} (h : H ≤ Γ) {k : ℤ}
    (F : CuspForm Γ k) : CuspForm H k where
  toFun := F
  slash_action_eq' g hg := F.slash_action_eq' g (h hg)
  holo' := F.holo'
  zero_at_cusps' hc := F.zero_at_cusps' (hc.mono h)

theorem exists_eta_base_cusp (f : ℍ → ℂ) (hhol : MDiff f) (hf : ∀ z, f z ≠ 0)
    (hperiod : f ∣[(2:ℤ)] ModularGroup.T = f)
    (hpow : ∀ z : ℍ, f z ^ 12 =
      ModularForm.eta (4 * (z : ℂ))^24 * ModularForm.eta (8 * (z : ℂ))^24) :
    ∃ H : Subgroup (GL (Fin 2) ℝ), H.IsArithmetic ∧ H.strictWidthInfty = 1 ∧
      ∃ G : CuspForm H 2, ⇑G = f := by
  let A := dilConj 4 (by decide)
  let B := dilConj 8 (by decide)
  have : A.IsArithmetic := arith_dilConj _ _
  have : B.IsArithmetic := arith_dilConj _ _
  let Γ := (A ⊓ B).comap (mapGL ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ)
  have : Γ.FiniteIndex := Subgroup.IsArithmetic.finiteIndex_comap _
  have hT : ModularGroup.T ∈ Γ := ⟨T_mem_dilConj _ _, T_mem_dilConj _ _⟩
  have hsub : (Γ : Subgroup (GL (Fin 2) ℝ)) ≤ A ⊓ B := Subgroup.map_comap_le _ _
  let Fa := restrictCusp (hsub.trans inf_le_left)
    (CuspForm.translate CuspForm.discriminant (dilR 4 (by decide)))
  let Fb := restrictCusp (hsub.trans inf_le_right)
    (CuspForm.translate CuspForm.discriminant (dilR 8 (by decide)))
  let F : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) 24 :=
    (((4:ℝ)^11 * 8^11)⁻¹) • Fa.mulModularForm (CuspForm.toModularFormₗ Fb)
  have hF : ⇑F = f^12 := by
    funext τ
    change (((4:ℝ)^11 * 8^11)⁻¹) •
      (CuspForm.translate CuspForm.discriminant (dilR 4 (by decide)) τ *
       CuspForm.translate CuspForm.discriminant (dilR 8 (by decide)) τ) = f τ ^ 12
    rw [delta_dilate_slash, delta_dilate_slash, hpow]
    norm_num [Complex.real_smul]
    ring
  obtain ⟨H,hH,hHT,G,hG⟩ := exists_cusp_root hT f hhol hf hperiod F hF
  let : H.FiniteIndex := hH
  exact ⟨H, inferInstance, Subgroup.strictWidthInfty_eq_one_of_T_mem hHT, G, hG⟩

end TunnellRoot

namespace TunnellEtaUniform

open Filter Finset Polynomial
open scoped Topology

lemma eval_base_partial (D : ℕ) (q : ℂ) :
    (X * ∏ k ∈ Icc 1 D, ((1 - (X : ℂ[X])^(4*k))^2 * (1-X^(8*k))^2)).eval q =
      q * (∏ k ∈ range D, (1-(q^4)^(k+1)))^2 * (∏ k ∈ range D, (1-(q^8)^(k+1)))^2 := by
  simp only [eval_mul, eval_X, eval_prod, eval_pow, eval_sub, eval_one]
  induction D with
  | zero => simp
  | succ d ih =>
    rw [prod_Icc_succ_top (by omega : 1 ≤ d+1), prod_range_succ, prod_range_succ,
      ← mul_assoc, ih]
    simp only [← pow_mul]
    ring

theorem base_locallyUniform :
    TendstoLocallyUniformlyOn
      (fun (D : ℕ) (q : ℂ) =>
        (X * ∏ k ∈ Icc 1 D, ((1 - (X : ℂ[X])^(4*k))^2 * (1-X^(8*k))^2)).eval q)
      (fun q => q * (∏' k : ℕ, (1 - (q^4)^(k+1)))^2 * (∏' k : ℕ, (1 - (q^8)^(k+1)))^2)
      atTop (Metric.ball 0 1) := by
  let U := Metric.ball (0 : ℂ) 1
  let E (a : ℕ) (q : ℂ) : ℂ := ∏' k : ℕ, (1 - (q^a)^(k+1))
  let P (a D : ℕ) (q : ℂ) : ℂ := ∏ k ∈ range D, (1 - (q^a)^(k+1))
  have maps (a : ℕ) (ha : 0 < a) : Set.MapsTo (fun q : ℂ => q^a) U U := by
    intro q hq
    simp only [U, Metric.mem_ball, dist_zero_right, norm_pow] at hq ⊢
    exact pow_lt_one₀ (norm_nonneg _) hq ha.ne'
  have h (a : ℕ) (ha : 0 < a) : TendstoLocallyUniformlyOn (P a) (E a) atTop U := by
    dsimp only [P, E]
    exact (ModularForm.multipliableLocallyUniformlyOn_one_sub_pow.comp _ (maps a ha)
      (by fun_prop)).hasProdLocallyUniformlyOn.tendstoLocallyUniformlyOn_finsetRange
  have hc (a : ℕ) (ha : 0 < a) : ContinuousOn (E a) U := by
    dsimp only [E]
    exact ModularForm.differentiableOn_tprod_one_sub_pow.continuousOn.comp (by fun_prop) (maps a ha)
  have hi : TendstoLocallyUniformlyOn (fun (_ : ℕ) (q : ℂ) => q) id atTop U := by
    intro u hu x _
    exact ⟨Set.univ, univ_mem, .of_forall fun _ y _ => refl_mem_uniformity hu⟩
  have hs (a : ℕ) (ha : 0 < a) := (h a ha).mul₀ (h a ha) (hc a ha) (hc a ha)
  have hu := (hi.mul₀ (hs 4 (by decide)) continuousOn_id ((hc 4 (by decide)).mul (hc 4 (by decide)))).mul₀
    (hs 8 (by decide)) (continuousOn_id.mul ((hc 4 (by decide)).mul (hc 4 (by decide))))
    ((hc 8 (by decide)).mul (hc 8 (by decide)))
  simp_rw [eval_base_partial]
  simp only [pow_two]
  exact hu

end TunnellEtaUniform

namespace TunnellTaylor

open Filter Polynomial Finset
open scoped Topology

lemma deriv_eval (p : ℂ[X]) :
    deriv (fun z => p.eval z) = fun z => p.derivative.eval z :=
  funext fun z => (p.hasDerivAt z).deriv

lemma taylor_of_convergent_polynomials (P : ℕ → ℂ[X]) (f : ℂ → ℂ)
    (h : TendstoLocallyUniformlyOn (fun D z => (P D).eval z) f atTop (Metric.ball 0 1))
    (m : ℕ) (b : ℂ) (hst : ∀ D ≥ m, (P D).coeff m = b) :
    (m.factorial : ℂ)⁻¹ * iteratedDeriv m f 0 = b := by
  have iter (j : ℕ) : TendstoLocallyUniformlyOn
      (fun D z => (derivative^[j] (P D)).eval z) (iteratedDeriv j f)
      atTop (Metric.ball 0 1) := by
    induction j with
    | zero => simpa using h
    | succ j ih =>
      have h' := ih.deriv (Eventually.of_forall fun D => (derivative^[j] (P D)).differentiableOn)
        Metric.isOpen_ball
      simpa only [iteratedDeriv_succ, Function.comp_def, deriv_eval, Function.iterate_succ_apply'] using h'
  have ht := (iter m).tendsto_at (show (0 : ℂ) ∈ Metric.ball 0 1 by simp)
  have hconst : ∀ᶠ D in atTop, (derivative^[m] (P D)).eval 0 = (m.factorial : ℂ) * b := by
    filter_upwards [eventually_ge_atTop m] with D hD
    rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative]
    simp [hst D hD, mul_comm, Nat.descFactorial_self]
  have hev : iteratedDeriv m f 0 = (m.factorial : ℂ) * b :=
    tendsto_nhds_unique ht (tendsto_nhds_of_eventually_eq hconst)
  rw [hev]
  rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero m), one_mul]

lemma coeff_mul_one_sub_pow {R : Type*} [CommRing R] (p : R[X]) {m k : ℕ} (hk : m < k) :
    (p * (1 - X ^ k)).coeff m = p.coeff m := by
  simp only [mul_sub, mul_one, coeff_sub, coeff_mul_X_pow', if_neg (by omega : ¬k ≤ m), sub_zero]

lemma base_stable {R : Type*} [CommRing R] (m D : ℕ) (hD : m ≤ D) :
    (X * ∏ k ∈ Icc 1 D, ((1 - (X : R[X])^(4*k))^2 * (1-X^(8*k))^2)).coeff m =
    (X * ∏ k ∈ Icc 1 m, ((1 - (X : R[X])^(4*k))^2 * (1-X^(8*k))^2)).coeff m := by
  induction D, hD using Nat.le_induction with
  | base => rfl
  | succ D hD ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ D+1)]
    simp only [pow_two, ← mul_assoc]
    rw [coeff_mul_one_sub_pow _ (by omega : m < 8*(D+1)),
      coeff_mul_one_sub_pow _ (by omega : m < 8*(D+1)),
      coeff_mul_one_sub_pow _ (by omega : m < 4*(D+1)),
      coeff_mul_one_sub_pow _ (by omega : m < 4*(D+1))]
    simpa only [pow_two, ← mul_assoc] using ih

lemma base_taylor (f : ℂ → ℂ)
    (h : TendstoLocallyUniformlyOn
      (fun (D : ℕ) (z : ℂ) => z * ∏ k ∈ Icc 1 D, ((1-z^(4*k))^2 * (1-z^(8*k))^2))
      f atTop (Metric.ball 0 1)) (m : ℕ) :
    (m.factorial : ℂ)⁻¹ * iteratedDeriv m f 0 =
      (((X * ∏ k ∈ Icc 1 m, ((1-(X : ℤ[X])^(4*k))^2 * (1-X^(8*k))^2)).coeff m : ℤ) : ℂ) := by
  let P (D : ℕ) : ℤ[X] := X * ∏ k ∈ Icc 1 D, ((1-X^(4*k))^2 * (1-X^(8*k))^2)
  apply taylor_of_convergent_polynomials (fun D => (P D).map (Int.castRingHom ℂ))
  · simpa only [P, Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_sub,
      Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_mul,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_one,
      Polynomial.eval_X] using h
  · intro D hD
    rw [Polynomial.coeff_map]
    exact congrArg (fun z : ℤ => (z : ℂ)) (base_stable (R := ℤ) m D hD)

end TunnellTaylor

namespace TunnellEtaValue
open UpperHalfPlane Function MatrixGroups ModularForm
open scoped Manifold Real Topology

noncomputable def etaValue (z : ℍ) : ℂ :=
  eta (4*(z:ℂ))^2 * eta (8*(z:ℂ))^2

noncomputable def diskValue (q : ℂ) : ℂ :=
  q * (∏' k : ℕ, (1-(q^4)^(k+1)))^2 * (∏' k : ℕ, (1-(q^8)^(k+1)))^2

lemma etaValue_hol : MDiff etaValue := by
  have h (a : ℕ) (ha : 0 < a) : MDiff (fun z : ℍ => eta ((a:ℂ)*z)) := by
    intro z
    have hz : (a:ℂ)*(z:ℂ) ∈ upperHalfPlaneSet := by
      change 0 < ((a:ℂ)*(z:ℂ)).im
      simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr ha : 0 < (a : ℝ)) z.im_pos
    exact (differentiableAt_eta_of_mem_upperHalfPlaneSet hz).mdifferentiableAt.comp z
      (mdifferentiableAt_const.mul (UpperHalfPlane.mdifferentiable_coe z))
  exact ((h 4 (by decide)).pow 2).mul ((h 8 (by decide)).pow 2)

lemma etaValue_ne (z : ℍ) : etaValue z ≠ 0 := by
  have h (a : ℕ) (ha : 0 < a) : eta ((a:ℂ)*z) ≠ 0 := by
    apply eta_ne_zero
    change 0 < ((a:ℂ)*(z:ℂ)).im
    simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr ha : 0 < (a:ℝ)) z.im_pos
  exact mul_ne_zero (pow_ne_zero 2 (h 4 (by decide))) (pow_ne_zero 2 (h 8 (by decide)))

lemma etaValue_pow (z : ℍ) :
    etaValue z ^ 12 = eta (4*(z:ℂ)) ^ 24 * eta (8*(z:ℂ)) ^ 24 := by
  simp only [etaValue, mul_pow, ← pow_mul]

lemma qparam_dilate (a : ℕ) (z : ℂ) :
    Periodic.qParam 1 ((a:ℂ)*z) = (Periodic.qParam 1 z)^a := by
  simp only [Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
  congr 1
  ring

lemma etaValue_eq (z : ℍ) : etaValue z = diskValue (Periodic.qParam 1 z) := by
  have hlead : Periodic.qParam 24 (4*(z:ℂ))^2 * Periodic.qParam 24 (8*(z:ℂ))^2 =
      Periodic.qParam 1 z := by
    simp only [Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  unfold etaValue diskValue eta eta_q
  rw [show (4:ℂ) = (4:ℕ) by norm_num, qparam_dilate,
    show (8:ℂ) = (8:ℕ) by norm_num, qparam_dilate]
  rw [mul_pow, mul_pow]
  linear_combination (∏' k : ℕ, (1-(Periodic.qParam 1 z ^ 4)^(k+1)))^2 *
    (∏' k : ℕ, (1-(Periodic.qParam 1 z ^ 8)^(k+1)))^2 * hlead

lemma etaValue_period : etaValue ∣[(2:ℤ)] ModularGroup.T = etaValue := by
  funext z
  have hd : denom (ModularGroup.T : GL (Fin 2) ℝ) z = 1 := by
    simp [denom, Matrix.SpecialLinearGroup.map_apply_coe, ModularGroup.coe_T]
  rw [SL_slash_apply, hd, one_zpow, mul_one, modular_T_smul]
  simp only [etaValue_eq]
  have h : Periodic.qParam 1 (1+(z:ℂ)) = Periodic.qParam 1 z := by
    simp only [Periodic.qParam, Complex.ofReal_one, div_one, mul_add, mul_one, Complex.exp_add]
    rw [show 2*(Real.pi:ℂ)*Complex.I = (2*Real.pi:ℝ)*Complex.I by push_cast; rfl]
    simp
  change diskValue (Periodic.qParam 1 (1+(z:ℂ))) = _
  rw [h]

lemma cusp_disk_near_zero {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (hwidth : Γ.strictWidthInfty = 1) (G : CuspForm Γ 2) (hg : ⇑G = etaValue) :
    UpperHalfPlane.cuspFunction 1 G =ᶠ[𝓝 0] diskValue := by
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) (by norm_num : 0 < (1:ℝ))] with q hq
  by_cases h0 : q=0
  · subst q
    rw [CuspFormClass.cuspFunction_apply_zero G one_pos (hwidth ▸ Γ.strictWidthInfty_mem_strictPeriods)]
    simp [diskValue]
  have him := Periodic.im_invQParam_pos_of_norm_lt_one one_pos (by simpa using hq : ‖q‖ < 1) h0
  let z : ℍ := ⟨Periodic.invQParam 1 q, him⟩
  have hqz : Periodic.qParam 1 (z:ℂ) = q := Periodic.qParam_right_inv one_ne_zero h0
  rw [← hqz, SlashInvariantFormClass.eq_cuspFunction G z
    (hwidth ▸ Γ.strictWidthInfty_mem_strictPeriods) one_ne_zero, hg, etaValue_eq]

end TunnellEtaValue

open UpperHalfPlane MatrixGroups
open TunnellEtaValue

theorem TunnellEtaValue.actual_form :
    ∃ (H : Subgroup (GL (Fin 2) ℝ)) (_hH : H.IsArithmetic) (_ : H.strictWidthInfty = 1)
      (F : CuspForm H 2), (∀ z : ℍ, F z = TunnellFricke.h (4*(z:ℂ))) ∧
      ∀ m : ℕ, (qExpansion 1 F).coeff m = (((Polynomial.X *
        ∏ i ∈ Finset.Icc 1 m, ((1-(Polynomial.X:Polynomial ℤ)^(4*i))^2*(1-Polynomial.X^(8*i))^2)).coeff m:ℤ):ℂ) := by
  obtain ⟨H, hH, hw, G, hg⟩ := TunnellRoot.exists_eta_base_cusp etaValue
    etaValue_hol etaValue_ne etaValue_period etaValue_pow
  let _ := hH
  refine ⟨H, hH, hw, G, ?_, ?_⟩
  · intro z
    rw [hg]
    simp only [etaValue,TunnellFricke.h,show 2*(4*(z:ℂ)) = 8*z by ring]
  intro m
  rw [qExpansion_coeff, (cusp_disk_near_zero hw G hg).iteratedDeriv_eq]
  apply TunnellTaylor.base_taylor
  unfold diskValue
  convert TunnellEtaUniform.base_locallyUniform using 1
  funext D z
  simp only [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_X]

end

section

/- The normalized central Mellin integral. -/

namespace TunnellMellin

open Filter Set Complex UpperHalfPlane MatrixGroups MeasureTheory
open scoped Topology ModularForm
theorem central_integral {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] (F : CuspForm Γ 2) :
    ModularForm.L (by decide : (0:ℤ)<2) F 1 =
      (2*Real.pi:ℂ) * ∫ t in Ioi (0:ℝ), F (ofComplex (Complex.I*t)) := by
  rw [ModularForm.L,CuspForm.Λ_eq_mellin,Complex.Gammaℂ_one]
  simp [mellin, smul_eq_mul, mul_comm, div_eq_mul_inv]

end TunnellMellin

end

section

/- The central value of a twist as vertical integrals at rational cusps. -/

namespace TunnellModularSymbol

open TunnellBaseTranslations TunnellMellin
open MatrixGroups UpperHalfPlane MeasureTheory Set
open scoped ModularForm

noncomputable def periodSymbol {Γ : Subgroup (GL (Fin 2) ℝ)} (F : CuspForm Γ 2) (r : ℝ) : ℂ :=
  (2*Real.pi:ℂ) * ∫ t in Ioi (0:ℝ), F (r +ᵥ ofComplex (Complex.I*t))

lemma integrable_vertical {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] (F : CuspForm Γ 2) :
    IntegrableOn (fun t : ℝ => F (ofComplex (Complex.I*t))) (Ioi 0) := by
  have h := ((CuspForm.isStrongFEPair (by decide : (0:ℤ)<2) F).hasMellin 1).1
  simpa [MellinConvergent, ModularForm.weakFEPair] using h

lemma integrable_translate {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (hw : Γ.strictWidthInfty = 1) (F : CuspForm Γ 2) (r : ℚ) :
    IntegrableOn (fun t : ℝ => F ((r:ℝ)+ᵥ ofComplex (Complex.I*t))) (Ioi 0) := by
  obtain ⟨H, hH, _, G, heq⟩ := TunnellTranslate.exists_sum_rational_translates hw F
    (fun _ : Unit => r) (fun _ => 1)
  let _ := hH
  simpa [heq] using integrable_vertical G

theorem twist_central_integral {N : ℕ} [NeZero N] (w : ZMod N → ℂ)
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] (hw : Γ.strictWidthInfty = 1)
    (F : CuspForm Γ 2) :
    ∃ (H : Subgroup (GL (Fin 2) ℝ)) (hH : H.IsArithmetic) (_ : H.strictWidthInfty = 1)
      (G : CuspForm H 2),
      (∀ m : ℕ, (qExpansion 1 G).coeff m = w m * (qExpansion 1 F).coeff m) ∧
      ModularForm.L (by decide : (0:ℤ)<2) G 1 =
        ∑ j : ZMod N, ZMod.dft.symm w j *
          ((2*Real.pi:ℂ) * ∫ t in Ioi (0:ℝ), F ((-(j.val:ℝ)/N)+ᵥ ofComplex (Complex.I*t))) := by
  obtain ⟨H,hH,hW,G,he⟩ := TunnellTranslate.exists_sum_rational_translates hw F
    (fun j : ZMod N => -(j.val:ℚ)/N) (ZMod.dft.symm w)
  let _ := hH
  have he' (z : ℍ) : G z = ∑ j : ZMod N, ZMod.dft.symm w j * F ((-(j.val:ℝ)/N)+ᵥ z) := by
    simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_neg] using he z
  refine ⟨H,hH,hW,G,TunnellTwistFourier.twist_coefficients w hw hW F G he',?_⟩
  have hi (j : ZMod N) := (integrable_translate hw F (-(j.val:ℚ)/N)).const_mul (ZMod.dft.symm w j)
  rw [central_integral]
  simp_rw [he']
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  · intro j _
    simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_neg] using hi j


end TunnellModularSymbol

end

section

/- Boundary values of the conductor-32 primitive at all rational cusps. -/

namespace TunnellFricke

open Complex Function Filter Set
open UpperHalfPlane hiding I
open scoped Topology

noncomputable def height (r : ℝ) (z : ℂ) : ℝ := z.im / normSq (z-r)

noncomputable def cusp (r : ℝ) : Filter ℂ := comap (height r) atTop

lemma eventually_upper (r : ℝ) : ∀ᶠ z in cusp r, 0<z.im := by
  filter_upwards [(tendsto_comap (f:=height r) (x:=atTop)).eventually (eventually_gt_atTop 0)] with z hz
  exact (div_pos_iff.mp hz).elim (fun h => h.1) (fun h => False.elim ((normSq_nonneg _).not_gt h.2))

lemma W_im (z : ℂ) : (W z).im = height 0 z / 2 := by
  simp [W,height,Complex.div_im,Complex.mul_im,Complex.normSq_mul]
  ring

lemma height_add (r t : ℝ) (z : ℂ) : height (r+t) (z+t) = height r z := by
  simp [height,add_sub_add_right_eq_sub]

lemma height_W (r : ℝ) (hr : r≠0) (z : ℂ) (hz : 0<z.im) :
    height (-1/(2*r)) (W z) = 2*r^2*height r z := by
  have hz0 := ne_zero (⟨z,hz⟩:ℍ)
  have hrC : (r:ℂ) ≠ 0 := ofReal_ne_zero.mpr hr
  have hz' : z-(r:ℂ)≠0 := by
    intro he
    have e := congrArg Complex.im (sub_eq_zero.mp he)
    simp at e
    linarith
  have dif : W z - ((-1/(2*r):ℝ):ℂ) = (z-r)/(2*z*r) := by
    unfold W
    push_cast
    field_simp
    ring
  rw [height,W_im,dif,normSq_div,height,height]
  simp only [ofReal_zero,sub_zero,map_mul,normSq_ofReal]
  field_simp [Complex.normSq_eq_zero.not.mpr hz0,Complex.normSq_eq_zero.not.mpr hz',hr]
  norm_num [normSq_apply]


lemma move_W (r : ℝ) (hr : r≠0) : Tendsto W (cusp r) (cusp (-1/(2*r))) := by
  apply tendsto_comap_iff.mpr
  apply Tendsto.congr' _ (tendsto_comap (f:=height r) (x:=atTop) |>.const_mul_atTop (show 0<2*r^2 by positivity))
  filter_upwards [eventually_upper r] with z hz
  exact (height_W r hr z hz).symm

lemma move_add (r t : ℝ) : Tendsto (fun z : ℂ => z+t) (cusp r) (cusp (r+t)) := by
  apply tendsto_comap_iff.mpr
  exact tendsto_comap.congr (fun z => (height_add r t z).symm)

lemma move_zero : Tendsto W (cusp 0) (comap Complex.im atTop) := by
  apply tendsto_comap_iff.mpr
  exact ((tendsto_comap (f:=height 0) (x:=atTop)).atTop_mul_const (by norm_num : (0:ℝ)<2⁻¹)).congr (fun z => by simp [W_im,div_eq_mul_inv])

noncomputable def gi : GaussianInt := ⟨0,1⟩
lemma coe_gi : (gi:ℂ) = I := by simp [gi,GaussianInt.toComplex_def]

def Bound (J : ℂ → ℂ) (C : ℂ) (x : ℚ) (a : GaussianInt) : Prop :=
  Tendsto J (cusp x) (𝓝 ((a:ℂ)*C))

theorem cusp_rules {J : ℂ → ℂ} {C : ℂ}
    (h0 : Tendsto J (comap Complex.im atTop) (𝓝 0))
    (hT : ∀ z, 0<z.im → J (z+1) = I*J z)
    (hW : ∀ z, 0<z.im → J (W z) = C-J z) :
    Bound J C 0 1 ∧
    (∀ x a, Bound J C x a → Bound J C (x+1) (gi*a)) ∧
    (∀ x a, Bound J C x a → Bound J C (x-1) (-gi*a)) ∧
    (∀ x, x≠0 → ∀ a, Bound J C x a → Bound J C (-1/(2*x)) (1-a)) := by
  unfold Bound
  refine ⟨?_,?_,?_,?_⟩
  · simp only [map_one,one_mul,Rat.cast_zero]
    have ht := tendsto_const_nhds (x:=C) |>.sub (h0.comp move_zero)
    rw [sub_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_upper 0] with z hz
    simp [hW z hz]
  · intro x a ha
    simp only [Rat.cast_add,Rat.cast_one,map_mul,coe_gi,mul_assoc]
    have ht := move_add ((x:ℝ)+1) (-1)
    simp only [add_neg_cancel_right] at ht
    apply (ha.comp ht |>.const_mul I).congr'
    filter_upwards [eventually_upper ((x:ℝ)+1)] with z hz
    have he := hT (z-1) (by simpa using hz)
    simpa [Function.comp_def,sub_eq_add_neg] using he.symm
  · intro x a ha
    simp only [Rat.cast_sub,Rat.cast_one,map_mul,map_neg,coe_gi,mul_assoc]
    have ht := move_add ((x:ℝ)-1) 1
    simp only [sub_add_cancel] at ht
    apply (ha.comp ht |>.const_mul (-I)).congr'
    filter_upwards [eventually_upper ((x:ℝ)-1)] with z hz
    change (-I)*J (z+(1:ℝ)) = J z
    simp [hT z hz,← mul_assoc]
  · intro x hx a ha
    have hr : (x:ℝ) ≠ 0 := by exact_mod_cast hx
    have ht := move_W (-1/(2*(x:ℝ))) (by positivity)
    rw [show -1 / (2 * (-1/(2*(x:ℝ)))) = x by field_simp] at ht
    simp only [Rat.cast_div,Rat.cast_neg,Rat.cast_one,Rat.cast_mul,Rat.cast_ofNat,map_sub,map_one,sub_mul,one_mul]
    apply (tendsto_const_nhds (x:=C) |>.sub (ha.comp ht)).congr'
    filter_upwards [eventually_upper (-1/(2*(x:ℝ)))] with z hz
    simp [hW z hz]


end TunnellFricke

end

section

/- Vertical integrals as boundary values of the eta primitive. -/


namespace TunnellFricke

open Complex Filter Set MeasureTheory TunnellModularSymbol
open UpperHalfPlane hiding I
open scoped Topology

noncomputable def path (r : ℝ) (t : ℂ) := 4*((r:ℂ)+I*t)

lemma path_im (r t : ℝ) : (path r t).im = 4*t := by simp [path,mul_im]

lemma tendsto_path_bottom (r : ℝ) :
    Tendsto (fun t : ℝ => path r t) (𝓝[>] 0) (cusp (4*r)) := by
  apply tendsto_comap_iff.mpr
  apply Tendsto.congr' _ (tendsto_inv_nhdsGT_zero |>.const_mul_atTop (by norm_num : (0:ℝ)<1/4))
  filter_upwards [self_mem_nhdsWithin] with t ht
  change (1/4)*t⁻¹ = height (4*r) (path r t)
  rw [height,path_im,show path r t-(↑(4*r):ℂ) = 4*I*t by simp [path,mul_add,mul_assoc]]
  simp only [map_mul,normSq_I,normSq_ofReal]
  norm_num [normSq_apply]
  have ht' : 0<t := ht
  field_simp
  norm_num

lemma tendsto_path_top (r : ℝ) :
    Tendsto (fun t : ℝ => path r t) atTop (comap Complex.im atTop) := by
  apply tendsto_comap_iff.mpr
  simpa only [Function.comp_def,path_im,id_eq] using
    (tendsto_id (α:=ℝ) (x:=atTop)).const_mul_atTop (by norm_num : (0:ℝ)<4)

lemma path_deriv (r : ℝ) (z : ℂ) : HasDerivAt (path r) (4*I) z := by
  unfold path
  simpa using (((hasDerivAt_id z).const_mul I).const_add (r:ℂ)).const_mul 4

theorem symbol_eq_boundary {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (hw : Γ.strictWidthInfty=1) (F : CuspForm Γ 2)
    (hF : ∀ z : ℍ, F z = h (4*(z:ℂ))) (r : ℚ) {J : ℂ → ℂ} {A : ℂ}
    (hJ : ∀ z, 0<z.im → HasDerivAt J (c*h z) z)
    (h0 : Tendsto J (comap Complex.im atTop) (𝓝 0))
    (hb : Tendsto J (cusp (4*(r:ℝ))) (𝓝 A)) : periodSymbol F r = A := by
  let f (t : ℝ) := F ((r:ℝ) +ᵥ ofComplex (I*t))
  let g (t : ℝ) := if t=0 then A else J (path r t)
  have hfall (t : ℝ) (ht : 0<t) : f t = h (path r t) := by
    unfold f
    rw [hF,coe_vadd,ofComplex_apply_of_im_pos (by simpa using ht)]
    rfl
  have hder (t : ℝ) (ht : 0<t) : HasDerivAt g (-(2*(Real.pi:ℂ))*f t) t := by
    have hd := (hJ (path r t) (by rw [path_im]; positivity)).comp (t:ℂ) (path_deriv r t) |>.comp_ofReal
    have hh : c*h (path r t)*(4*I) = -(2*(Real.pi:ℂ))*f t := by
      rw [hfall t ht,c]
      linear_combination (2*(Real.pi:ℂ)*h (path r t))*I_sq
    rw [hh] at hd
    apply hd.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds ht.ne'] with u hu
    simp [g,hu]
  have hg : ContinuousWithinAt g (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici]
    change Tendsto g _ (𝓝 (g 0))
    simp only [g,if_pos rfl]
    apply (hb.comp (tendsto_path_bottom r)).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [ne_of_gt (show 0<t from ht)]
  have hg' : Tendsto g atTop (𝓝 0) := by
    apply (h0.comp (tendsto_path_top r)).congr'
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp [g,ht.ne']
  have hi : IntegrableOn f (Ioi 0) := integrable_translate hw F r
  have e := integral_Ioi_of_hasDerivAt_of_tendsto hg hder (hi.const_mul (-(2*(Real.pi:ℂ)))) hg'
  rw [integral_const_mul,show g 0 = A by simp [g],zero_sub] at e
  change 2*(Real.pi:ℂ)*(∫ t in Ioi (0:ℝ), f t) = A
  linear_combination -e

end TunnellFricke

end

section

/- The eta integral at the zero cusp. -/

namespace TunnellFricke

open MeasureTheory Set TunnellCMLSeries TunnellGaussian TunnellModularSymbol Finset
open UpperHalfPlane hiding I

noncomputable def baseConstant : ℂ :=
  (2*Real.pi:ℂ) * ∫ t in Ioi (0:ℝ), h (4*(Complex.I*t))

lemma zero_symbol {Γ : Subgroup (GL (Fin 2) ℝ)} (F : CuspForm Γ 2)
    (hF : ∀ z : ℍ, F z = h (4*(z:ℂ))) : periodSymbol F 0 = baseConstant := by
  unfold periodSymbol baseConstant
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [zero_vadd,hF,ofComplex_apply_of_im_pos (by simpa using ht : 0<(Complex.I*(t:ℂ)).im)]

end TunnellFricke

end

section

/- Values of the Dedekind eta function on the imaginary axis. -/

namespace TunnellLambda
open Complex hiding eta
open ModularForm EisensteinSeries Set Function Filter
open UpperHalfPlane hiding I
open scoped Topology Real ComplexOrder

lemma qParam_imag (h t : ℝ) : Periodic.qParam h (I*t) = (Real.exp (-2*Real.pi*t/h):ℝ) := by
  rw [Periodic.qParam,ofReal_exp]
  congr 1
  push_cast
  linear_combination (2*(Real.pi:ℂ)*t/h)*I_sq

noncomputable def etaR (t : ℝ) : ℝ := Real.exp (-2*Real.pi*t/24)*∏' n : ℕ, (1-Real.exp (-2*Real.pi*t)^(n+1))

lemma eta_imag (t : ℝ) : eta (I*t) = (etaR t:ℂ) := by
  have hh := (RCLike.isUniformEmbedding_ofReal (𝕜:=ℂ)).isClosedEmbedding.map_tprod
    (L:=SummationFilter.unconditional ℕ) (g:=Complex.ofRealHom.toMonoidHom) (fun n : ℕ => 1-Real.exp (-2*Real.pi*t)^(n+1))
  unfold eta etaR eta_q
  rw [qParam_imag,qParam_imag,ofReal_mul]
  simp only [RingHom.toMonoidHom_eq_coe,MonoidHom.coe_coe,ofRealHom_eq_coe] at hh
  simp only [ofReal_sub,ofReal_one,ofReal_pow] at hh
  simpa only [div_one] using congrArg (fun w : ℂ => (Real.exp (-2*Real.pi*t/24):ℂ)*w) hh.symm

lemma etaR_pos {t : ℝ} (ht : 0<t) : 0<etaR t := by
  have hq : Real.exp (-2*Real.pi*t)<1 := Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos Real.pi_pos ht])
  have h0 : 0 ≤ etaR t := mul_nonneg (Real.exp_pos _).le (tprod_nonneg (fun n =>
    sub_nonneg.mpr (pow_le_one₀ (Real.exp_pos _).le hq.le)))
  apply lt_of_le_of_ne h0
  intro h
  have hn : eta (I*t) ≠ 0 := eta_ne_zero (show I*t∈upperHalfPlaneSet by change 0<(I*t).im; simpa [mul_im])
  exact hn (by rw [eta_imag,←h,ofReal_zero])

end TunnellLambda

end

section

/- Reality and positivity of the eta differential on the imaginary axis. -/

namespace TunnellFricke

open Complex hiding eta
open ModularForm Function MeasureTheory Set Filter
open scoped Topology

lemma eta_imag {t : ℝ} (ht : 0<t) : ∃ x : ℝ, 0<x ∧ eta (I*t) = x :=
  ⟨TunnellLambda.etaR t,TunnellLambda.etaR_pos ht,TunnellLambda.eta_imag t⟩

noncomputable def imaginaryValue (t : ℝ) := (h (4*(I*t))).re

lemma imaginary_cast {t : ℝ} (ht : 0<t) :
    0 < imaginaryValue t ∧ h (4*(I*t)) = (imaginaryValue t:ℂ) := by
  obtain ⟨a,ha,he⟩ := eta_imag (show 0<4*t by positivity)
  obtain ⟨b,hb,hf⟩ := eta_imag (show 0<8*t by positivity)
  have v : h (4*(I*t)) = ((a^2*b^2:ℝ):ℂ) := by
    rw [h,show 4*(I*(t:ℂ)) = I*((4*t:ℝ):ℂ) by push_cast; ring,
      show 2*(I*(((4*t:ℝ):ℂ))) = I*((8*t:ℝ):ℂ) by push_cast; ring,he,hf]
    push_cast
    rfl
  simp only [imaginaryValue,v,ofReal_re]
  exact ⟨by positivity,trivial⟩

lemma baseConstant_real : baseConstant = ((2*Real.pi*(∫ t in Ioi (0:ℝ), imaginaryValue t):ℝ):ℂ) := by
  unfold baseConstant
  push_cast
  rw [← integral_complex_ofReal]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  exact fun t ht => (imaginary_cast ht).2

end TunnellFricke

end
section

/- Nonvanishing of the eta integral on the imaginary axis. -/

namespace TunnellFiniteSymbols
open TunnellFricke TunnellModularSymbol
open Set Filter MeasureTheory UpperHalfPlane
open scoped Topology

lemma base_ne_zero : baseConstant ≠ 0 := by
  rw [baseConstant_real,Complex.ofReal_ne_zero]
  apply (mul_pos (by positivity : 0<2*Real.pi) _).ne'
  obtain ⟨H,hH,hw,F,hF,_⟩ := TunnellEtaValue.actual_form
  let : H.IsArithmetic := hH
  have hi : IntegrableOn imaginaryValue (Ioi (0:ℝ)) := by
    have hr := (integrable_vertical F).re
    apply hr.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change (F (ofComplex (Complex.I*t))).re = (h (4*(Complex.I*t))).re
    rw [hF,ofComplex_apply_of_im_pos (by simpa using (show 0<t from ht) : 0<(Complex.I*(t:ℂ)).im)]
  apply (setIntegral_pos_iff_support_of_nonneg_ae _ hi).mpr
  · have hs : Function.support imaginaryValue ∩ Ioi (0:ℝ) = Ioi 0 :=
      inter_eq_right.mpr (fun _ ht => (imaginary_cast ht).1.ne')
    rw [hs,Real.volume_Ioi]
    simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (imaginary_cast ht).1.le

end TunnellFiniteSymbols

end

section

/- The normalized conductor-32 cusp symbol by the nearest-integer Euclidean algorithm. -/

namespace TunnellCuspEuclid

open TunnellFricke

def iunit : GaussianInt := ⟨0,1⟩

def rot (k : ℤ) : GaussianInt :=
  if k%4=0 then 1 else if k%4=1 then iunit else if k%4=2 then -1 else -iunit

lemma rot_succ (k : ℤ) : rot (k+1)=iunit*rot k := by
  unfold rot
  split_ifs <;> first | decide | omega

lemma rot_pred (k : ℤ) : rot (k-1)=(-iunit)*rot k := by
  unfold rot
  split_ifs <;> first | decide | omega

def symbolAux : ℕ → ℤ → ℕ → GaussianInt
  | 0, _, _ => 1
  | fuel+1, a, d =>
    let r := a.bmod d
    rot (a.bdiv d) * (if r=0 then 1 else if 2*r=-(d:ℤ) then 1-iunit else
      1-symbolAux fuel (if 0≤r then -(d:ℤ) else (d:ℤ)) (2*r.natAbs))

def symbol (a : ℤ) (d : ℕ) := symbolAux d a d

lemma symbol_rules (B : ℚ → GaussianInt → Prop) (h0 : B 0 1)
    (hp : ∀ x a, B x a → B (x+1) (iunit*a)) (hm : ∀ x a, B x a → B (x-1) (-iunit*a))
    (hw : ∀ x, x≠0 → ∀ a, B x a → B (-1/(2*x)) (1-a)) (a : ℤ) (d : ℕ) (hd : 0<d) :
    B ((a:ℚ)/d) (symbol a d) := by
  have ht (x : ℚ) (b : GaussianInt) (hb : B x b) (k : ℤ) : B (x+k) (rot k*b) := by
    induction k using Int.induction_on with
    | zero => simpa [rot] using hb
    | succ i ih => simpa [rot_succ,Int.cast_add,add_assoc,mul_assoc] using hp _ _ ih
    | pred i ih =>
      rw [rot_pred]
      simpa [Int.cast_sub,sub_eq_add_neg,add_assoc,mul_assoc] using hm _ _ ih
  suffices all : ∀ (fuel d : ℕ) (a : ℤ), 0<d → d≤fuel → B ((a:ℚ)/d) (symbolAux fuel a d) from all d d a hd le_rfl
  intro fuel
  induction fuel with
  | zero => intro d a hd h; omega
  | succ n ih =>
    intro d a hd hdn
    let r := a.bmod d
    have hr := (Int.bmod_eq_iff (a:=a) hd).mp (rfl : a.bmod d=r)
    have hdq : (d:ℚ) ≠ 0 := by positivity
    have eqr : (a:ℚ)/d = (r:ℚ)/d + (a.bdiv d:ℚ) := by
      field_simp
      exact_mod_cast (Int.bmod_add_bdiv a d).symm
    rw [eqr]
    unfold symbolAux
    apply ht
    change B ((r:ℚ)/d) (if r=0 then 1 else if 2*r=-(d:ℤ) then 1-iunit else _)
    by_cases h0r : r=0
    · simpa [h0r] using h0
    rw [if_neg h0r]
    by_cases he : 2*r=-(d:ℤ)
    · rw [if_pos he]
      have e : (r:ℚ)/d = -1/2 := by
        have hh : 2*(r:ℚ) = -(d:ℚ) := by exact_mod_cast he
        field_simp
        linarith
      rw [e]
      simpa using hw 1 one_ne_zero _ (by simpa using hp _ _ h0)
    · rw [if_neg he]
      have hsmall : 2*r.natAbs<d := by omega
      have hpos : 0<2*r.natAbs := by omega
      have hrq : (r:ℚ)≠0 := by exact_mod_cast h0r
      split_ifs with hsign
      · have ee : (r.natAbs:ℚ)=r := by
          have e : (r.natAbs:ℤ)=r := by omega
          simpa only [Int.cast_natCast] using congrArg (fun a:ℤ => (a:ℚ)) e
        have hh := ih _ (-(d:ℤ)) hpos (by omega)
        rw [Nat.cast_mul,Nat.cast_two,ee,Int.cast_neg,Int.cast_natCast] at hh
        convert hw _ (div_ne_zero (neg_ne_zero.mpr hdq) (mul_ne_zero (by norm_num) hrq)) _ hh using 1
        field_simp
      · have ee : (r.natAbs:ℚ) = -r := by
          have e : (r.natAbs:ℤ) = -r := by omega
          simpa only [Int.cast_natCast,Int.cast_neg] using congrArg (fun a:ℤ => (a:ℚ)) e
        have hh := ih _ (d:ℤ) hpos (by omega)
        rw [Nat.cast_mul,Nat.cast_two,ee,Int.cast_natCast] at hh
        convert hw _ (div_ne_zero hdq (mul_ne_zero (by norm_num) (neg_ne_zero.mpr hrq))) _ hh using 1
        field_simp

open Complex Filter
open scoped Topology

theorem cusp_value {J : ℂ → ℂ} {C : ℂ}
    (h0 : Tendsto J (comap Complex.im atTop) (𝓝 0))
    (hT : ∀ z, 0<z.im → J (z+1) = I*J z)
    (hW : ∀ z, 0<z.im → J (W z) = C-J z) (a : ℤ) (d : ℕ) (hd : 0<d) :
    Bound J C ((a:ℚ)/d) (symbol a d) ∧ Bound J C (-((a:ℚ)/d)) (star (symbol a d)) := by
  obtain ⟨hz,hp,hm,hw⟩ := cusp_rules h0 hT hW
  have hi : star iunit = -iunit := rfl
  apply symbol_rules (fun x g => Bound J C x g ∧ Bound J C (-x) (star g)) _ _ _ _ a d hd
  · exact ⟨hz,by simpa using hz⟩
  · rintro x g ⟨hb,he⟩
    exact ⟨hp _ _ hb,by simpa only [neg_add_rev,neg_add,neg_one_mul,star_mul,hi,show gi=iunit from rfl,neg_neg,star_neg,mul_comm,add_comm,sub_eq_add_neg] using hm (-x) (star g) he⟩
  · rintro x g ⟨hb,he⟩
    exact ⟨hm _ _ hb,by simpa only [neg_add_rev,neg_add,neg_one_mul,star_mul,hi,show gi=iunit from rfl,neg_neg,star_neg,mul_comm,add_comm,sub_eq_add_neg] using hp (-x) (star g) he⟩
  · rintro x hx g ⟨hb,he⟩
    exact ⟨hw _ hx _ hb,by simpa [div_eq_mul_inv] using hw (-x) (neg_ne_zero.mpr hx) _ he⟩

end TunnellCuspEuclid

end

section

open Complex Filter MatrixGroups TunnellFricke TunnellModularSymbol
open UpperHalfPlane hiding I
open scoped Topology

noncomputable def boundary {Γ : Subgroup (GL (Fin 2) ℝ)} (F : CuspForm Γ 2) (x : ℚ) : ℂ :=
  periodSymbol F ((x:ℝ)/4)

lemma boundary_zero {Γ : Subgroup (GL (Fin 2) ℝ)} (F : CuspForm Γ 2)
    (hF : ∀ z : ℍ, F z = h (4*(z:ℂ))) : boundary F 0 = baseConstant := by
  simpa [boundary] using zero_symbol F hF

lemma boundary_transforms {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (hw : Γ.strictWidthInfty = 1) (F : CuspForm Γ 2)
    (hF : ∀ z : ℍ, F z = h (4*(z:ℂ))) :
    (∀ x : ℚ, ∀ j : ℤ, boundary F (x+j) = Complex.I^j * boundary F x) ∧
    ∀ x : ℚ, x ≠ 0 → boundary F (-1/(2*x)) = baseConstant - boundary F x := by
  obtain ⟨J,hJ,h0,hT,C,hW⟩ := primitive
  have compare (x : ℚ) (A : ℂ) (hb : Tendsto J (cusp x) (𝓝 A)) :
      boundary F x = A := by
    have e : (4:ℝ)*(((x/4:ℚ):ℝ)) = x := by push_cast; ring
    simpa [boundary] using symbol_eq_boundary hw F hF (x/4) hJ h0 (by rwa [e])
  obtain ⟨hz,_,_,_⟩ := cusp_rules h0 hT hW
  have hC : C = baseConstant := by
    rw [← boundary_zero F hF]
    exact (compare 0 C (by simpa [Bound] using hz)).symm
  have hb (x : ℚ) : Tendsto J (cusp x) (𝓝 (boundary F x)) := by
    have he := (TunnellCuspEuclid.cusp_value h0 hT hW x.num x.den x.den_pos).1
    rw [Bound,Rat.num_div_den] at he
    rwa [compare x _ he]
  have add_one (x : ℚ) : boundary F (x+1) = Complex.I * boundary F x := by
    apply compare
    have ht := move_add ((x:ℝ)+1) (-1)
    simp only [add_neg_cancel_right] at ht
    simpa only [Rat.cast_add,Rat.cast_one] using
      ((hb x).comp ht |>.const_mul Complex.I).congr' (by
        filter_upwards [eventually_upper ((x:ℝ)+1)] with z hz
        have he := hT (z-1) (by simpa using hz)
        simpa [Function.comp_def,sub_eq_add_neg] using he.symm)
  constructor
  · intro x j
    induction j using Int.induction_on with
    | zero => simp
    | succ j ih =>
        rw [Int.cast_add,Int.cast_one,← add_assoc,add_one,ih,zpow_add₀ I_ne_zero,zpow_one]
        ring
    | pred j ih =>
        have e := add_one (x+((-(j:ℤ)-1:ℤ):ℚ))
        have e' : x + ((-(j:ℤ)-1:ℤ):ℚ) + 1 = x + ((-(j:ℤ)):ℚ) := by push_cast; ring
        simp only [Int.cast_neg] at ih
        rw [e',ih] at e
        rw [zpow_sub₀ I_ne_zero,zpow_one,div_mul_eq_mul_div,eq_div_iff I_ne_zero]
        simpa only [mul_comm] using e.symm
  · intro x hx
    apply compare
    have hr : (x:ℝ) ≠ 0 := by exact_mod_cast hx
    have ht := move_W (-1/(2*(x:ℝ))) (by positivity)
    rw [show -1 / (2 * (-1/(2*(x:ℝ)))) = x by field_simp] at ht
    push_cast
    rw [← hC]
    apply (tendsto_const_nhds (x:=C) |>.sub ((hb x).comp ht)).congr'
    filter_upwards [eventually_upper (-1/(2*(x:ℝ)))] with z hz
    simp [hW z hz]

/-- The normalized boundary value at the cusp represented by the second column. -/
noncomputable def table {Γ : Subgroup (GL (Fin 2) ℝ)} (F : CuspForm Γ 2)
    (_a b _c d : ℤ) : ℂ :=
  boundary F ((b:ℚ)/d) / baseConstant

lemma det_d_ne_zero {a b c d : ℤ} (h : a*d-2*b*c=1) : d ≠ 0 := by
  intro hd
  have h' : a*d-2*(b*c)=1 := by linarith only [h]
  rw [hd,mul_zero] at h'
  omega

lemma table_rules {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (hw : Γ.strictWidthInfty = 1) (F : CuspForm Γ 2)
    (hF : ∀ z : ℍ, F z = h (4*(z:ℂ))) :
    ((∀ a b d : ℤ, a*d=1 → table F a b 0 d=Complex.I^(b*d)) ∧
    ∀ a b c d : ℤ, a*d-2*b*c=1 → ∀ j : ℤ,
      table F (a+2*j*c) (b+j*d) c d=Complex.I^j*table F a b c d ∧
      table F a b (c+j*a) (d+2*j*b)=1+Complex.I^(-j)*(table F a b c d-1)) := by
  obtain ⟨T,W⟩ := boundary_transforms hw F hF
  have hC := TunnellFiniteSymbols.base_ne_zero
  have hzero := boundary_zero F hF
  constructor
  · intro a b d hdet
    have e : (b:ℚ)/d = 0 + ((b*d:ℤ):ℚ) := by
      rcases (Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet) with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> push_cast <;> simp [div_neg]
    rw [table,e,T,hzero,mul_div_assoc,div_self hC,mul_one]
  · intro a b c d det j
    have hd : (d:ℚ) ≠ 0 := by exact_mod_cast det_d_ne_zero det
    have hd' : ((d+2*j*b:ℤ):ℚ) ≠ 0 := by
      exact_mod_cast det_d_ne_zero (show a*(d+2*j*b)-2*b*(c+j*a)=1 by
        linear_combination det)
    constructor
    · have e : ((b+j*d:ℤ):ℚ)/d = (b:ℚ)/d+j := by push_cast; field_simp
      simp only [table,e,T,mul_div_assoc]
    · by_cases hb : b=0
      · simp [table,hb,hzero,div_self hC]
      have hbq : (b:ℚ) ≠ 0 := by exact_mod_cast hb
      let x : ℚ := (b:ℚ)/d
      let y : ℚ := (b:ℚ)/((d+2*j*b:ℤ):ℚ)
      have ex : x ≠ 0 := div_ne_zero hbq hd
      have ey : y ≠ 0 := div_ne_zero hbq hd'
      have e : -1/(2*y) = -1/(2*x) + (-j:ℤ) := by
        dsimp [x,y]
        push_cast
        push_cast at hd'
        field_simp
        ring
      have eq := W y ey
      rw [e,T,W x ex] at eq
      change boundary F y / baseConstant = 1 + Complex.I^(-j) * (boundary F x / baseConstant - 1)
      field_simp
      linear_combination eq

end

section

namespace OddCharacter

open MatrixGroups UpperHalfPlane TunnellModularSymbol
open scoped ModularForm

private lemma jacobi_mod_nat (n a : ℕ) :
    jacobiSym (↑(a % n)) n = jacobiSym (a:ℤ) n := by
  rw [Int.natCast_mod,← jacobiSym.mod_left]

noncomputable def character (n : ℕ) [NeZero n] : DirichletCharacter ℂ n where
  toFun z := (jacobiSym (z.val:ℤ) n:ℂ)
  map_one' := by rw [ZMod.val_one_eq_one_mod,jacobi_mod_nat,Nat.cast_one,jacobiSym.one_left,Int.cast_one]
  map_mul' a b := by rw [ZMod.val_mul,jacobi_mod_nat,Nat.cast_mul,jacobiSym.mul_left,Int.cast_mul]
  map_nonunit' a ha := by
    have h : ¬ a.val.Coprime n := fun hc => ha (by
      simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime _ _).mpr hc)
    have he : jacobiSym (a.val:ℤ) n = 0 := by
      exact jacobiSym.eq_zero_iff_not_coprime.mpr (by
        simpa only [Nat.coprime_iff_gcd_eq_one,Int.gcd_eq_natAbs,Int.natAbs_natCast] using h)
    rw [he,Int.cast_zero]

lemma character_nat (n : ℕ) [NeZero n] (m : ℕ) :
    character n (m:ZMod n) = (jacobiSym (m:ℤ) n:ℂ) := by
  change (jacobiSym (↑((m:ZMod n).val)) n:ℂ) = _
  rw [ZMod.val_natCast,jacobi_mod_nat]

lemma character_quadratic (n : ℕ) [NeZero n] : (character n).IsQuadratic := by
  intro a
  change (jacobiSym (a.val:ℤ) n:ℂ) = 0 ∨
    (jacobiSym (a.val:ℤ) n:ℂ) = 1 ∨ (jacobiSym (a.val:ℤ) n:ℂ) = -1
  exact_mod_cast jacobiSym.trichotomy (a.val:ℤ) n


lemma primitive_of_witness {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hw : ∀ p : ℕ, p.Prime → p ∣ N → ∃ a : ℕ, a ≡ 1 [MOD N/p] ∧ χ a = -1) :
    χ.IsPrimitive := by
  change χ.conductor = N
  by_contra h
  obtain ⟨q,heq⟩ := χ.conductor_dvd_level
  have hq : q ≠ 1 := by rintro rfl; simp_all
  obtain ⟨p,hp,r,hr⟩ := Nat.exists_prime_and_dvd hq
  have hn : N = (χ.conductor*r)*p := heq.trans (by rw [hr]; ring)
  have hdiv : N/p = χ.conductor*r := (congrArg (· / p) hn).trans (Nat.mul_div_cancel _ hp.pos)
  obtain ⟨a,ha,hval⟩ := hw p hp (hn ▸ dvd_mul_left _ _)
  have hunit : IsUnit (a : ZMod N) := by
    by_contra hu
    rw [χ.map_nonunit hu] at hval
    norm_num at hval
  have hsmall : (a : ZMod χ.conductor) = 1 := by
    have h := ha.of_dvd (show χ.conductor ∣ N/p by rw [hdiv]; exact dvd_mul_right _ _)
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  have hc := ((ZMod.isUnit_iff_coprime a N).mp hunit).isCoprime
  have hv := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ.primitiveCharacter χ.conductor_dvd_level hc
  rw [χ.changeLevel_primitiveCharacter] at hv
  simp only [Int.cast_natCast] at hv
  rw [hsmall,map_one,hval] at hv
  norm_num at hv

lemma jacobi_congr {a b d : ℕ} (h : a ≡ b [MOD d]) : jacobiSym a d = jacobiSym b d := by
  apply jacobiSym.mod_left'
  exact_mod_cast h

lemma character_primitive (n : ℕ) [NeZero n] (hs : Squarefree n) (ho : Odd n) :
    (character n).IsPrimitive := by
  apply primitive_of_witness
  intro p hp hpd
  have hp2 : p ≠ 2 := fun e => ho.not_two_dvd_nat (e ▸ hpd)
  obtain ⟨q,hq⟩ := hpd
  have hpq : p.Coprime q := Nat.coprime_of_squarefree_mul (hq ▸ hs)
  have hq0 : q ≠ 0 := by rintro rfl; simp_all
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨b,hb⟩ := quadraticChar_exists_neg_one (F := ZMod p)
    (by simpa only [ZMod.ringChar_zmod_n] using hp2)
  obtain ⟨a,hab,ha1⟩ := Nat.chineseRemainder hpq b.val 1
  have hj : jacobiSym a p = -1 := by
    rw [←jacobiSym.legendreSym.to_jacobiSym,legendreSym]
    simpa only [Int.cast_natCast, (ZMod.natCast_eq_natCast_iff _ _ _).mpr hab,
      ZMod.natCast_zmod_val] using hb
  refine ⟨a, ?_, ?_⟩
  · convert ha1 using 1
    rw [hq,Nat.mul_comm p q,Nat.mul_div_cancel _ hp.pos]
  · have e : jacobiSym (a:ℤ) n = -1 := by
      rw [hq,jacobiSym.mul_right' _ hp.ne_zero hq0,hj,jacobi_congr ha1]
      simp
    rw [character_nat,e,Int.cast_neg,Int.cast_one]

lemma gauss_nonzero {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) :
    gaussSum χ ZMod.stdAddChar ≠ 0 := by
  intro h
  have e : ZMod.dft (χ : ZMod N → ℂ) = 0 := by
    funext j
    rw [hχ.fourierTransform_eq_inv_mul_gaussSum,h,mul_zero,Pi.zero_apply]
  have e' : (χ : ZMod N → ℂ) = 0 := ZMod.dft.injective (by simpa using e)
  have := congrFun e' (1:ZMod N)
  exact one_ne_zero (by simpa only [map_one,Pi.zero_apply] using this)

lemma inv_dft {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (hq : χ.IsQuadratic) (j : ZMod N) :
    ZMod.dft.symm (χ : ZMod N → ℂ) j =
      ((N:ℂ)⁻¹ * gaussSum χ ZMod.stdAddChar) * χ j := by
  rw [ZMod.invDFT_apply',hχ.fourierTransform_eq_inv_mul_gaussSum,neg_neg,hq.inv,smul_eq_mul]
  ring


lemma reflected_symbol {Γ : Subgroup (GL (Fin 2) ℝ)} (F : CuspForm Γ 2)
    (hw : Γ.strictWidthInfty = 1) {N : ℕ} [NeZero N] (a : ZMod N) :
    periodSymbol F (-((-a).val:ℝ)/N) = periodSymbol F ((a.val:ℝ)/N) := by
  by_cases ha : a=0
  · simp [ha]
  have hN : (N:ℝ) ≠ 0 := NeZero.ne _
  have he : -((-a).val:ℝ)/N = -1 + (a.val:ℝ)/N := by
    rw [ZMod.neg_val,if_neg ha,Nat.cast_sub (ZMod.val_lt _).le]
    field_simp
    ring
  have hper : (-1:ℝ) ∈ Γ.strictPeriods :=
    Γ.strictPeriods.neg_mem (hw ▸ Γ.strictWidthInfty_mem_strictPeriods)
  simp only [he,periodSymbol,add_vadd,SlashInvariantForm.vAdd_apply_of_mem_strictPeriods F _ hper]

lemma twist_integrals {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ.IsPrimitive) (hq : χ.IsQuadratic)
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] (hw : Γ.strictWidthInfty = 1)
    (F : CuspForm Γ 2) :
    ∃ (H : Subgroup (GL (Fin 2) ℝ)) (hH : H.IsArithmetic) (_ : H.strictWidthInfty = 1)
      (G : CuspForm H 2) (τ : ℂ), τ ≠ 0 ∧
      (∀ m : ℕ, (qExpansion 1 G).coeff m = χ m * (qExpansion 1 F).coeff m) ∧
      ModularForm.L (by decide : (0:ℤ)<2) G 1 =
        τ * ∑ j : ZMod N, χ j * periodSymbol F ((j.val:ℝ)/N) := by
  obtain ⟨H,hH,hW,G,hcf,hV⟩ := twist_central_integral (χ : ZMod N → ℂ) hw F
  let τ := (N:ℂ)⁻¹ * gaussSum χ ZMod.stdAddChar
  have hneg : χ (-1) ≠ 0 := by
    intro h
    have e := map_mul χ (-1) (-1)
    simp [h] at e
  refine ⟨H,hH,hW,G,τ * χ (-1),mul_ne_zero
    (mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N))) (gauss_nonzero hχ)) hneg,hcf,?_⟩
  rw [hV]
  change (∑ j : ZMod N, ZMod.dft.symm (χ : ZMod N → ℂ) j *
      periodSymbol F (-(j.val:ℝ)/N)) = _
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.neg _)
  intro j
  rw [Equiv.neg_apply,inv_dft hχ hq,← reflected_symbol F hw (-j)]
  have he : χ (-1)*χ (-j) = χ j := by rw [← map_mul,neg_mul_neg,one_mul]
  change τ * χ j * _ = τ * χ (-1) * (χ (-j) * _)
  rw [← he]
  simp only [mul_assoc,neg_neg]

end OddCharacter

end

section

/- The Euler factors of the minimal models over the rational completions. -/

open WeierstrassCurve IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero
open scoped NumberField

namespace TunnellLocal

open TunnellPeriodCoates (E E_elliptic)
open TunnellCMLSeries (curveTrace)

private lemma E_disc {R : Type*} [CommRing R] (n : R) : (E n).Δ = (2*n)^6 := by
  rw [TunnellPeriodCoates.E_discriminant]
  ring

private lemma E_c₄ {R : Type*} [CommRing R] (n : R) : (E n).c₄ = 48*n^2 := by
  simp [E,c₄,b₂,b₄]
  ring

open scoped Padic

private abbrev QPrime := HeightOneSpectrum (𝓞 ℚ)
private noncomputable abbrev pNat (v : QPrime) := (Rat.HeightOneSpectrum.primesEquiv v).val
private abbrev O (v : QPrime) := ↥(v.adicCompletionIntegers ℚ)
private abbrev K (v : QPrime) := v.adicCompletion ℚ
private noncomputable abbrev dv (v : QPrime) :=
  (IsDiscreteValuationRing.maximalIdeal (O v)).valuation (K v)

private noncomputable def residueEquiv (v : QPrime) :
    IsLocalRing.ResidueField (O v) ≃+* ZMod (pNat v) := by
  letI : Fact (pNat v).Prime := ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩
  exact (IsLocalRing.ResidueField.mapEquiv
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv).trans
      PadicInt.residueField

private lemma residue_nat (v : QPrime) (m : ℕ) :
    IsLocalRing.residue (O v) (m : O v) = 0 ↔ pNat v ∣ m := by
  rw [← (residueEquiv v).map_eq_zero_iff]
  simpa only [map_natCast] using ZMod.natCast_eq_zero_iff m (pNat v)

private lemma valuation_nat_eq_one (v : QPrime) (m : ℕ) :
    dv v (m : K v) = 1 ↔ ¬ pNat v ∣ m := by
  rw [← map_natCast (algebraMap (O v) (K v)), valuation_eq_one_iff_notMem]
  change ((m : O v) ∉ IsLocalRing.maximalIdeal (O v)) ↔ _
  rw [← IsLocalRing.residue_eq_zero_iff, residue_nat]

private lemma valuation_nat_le (v : QPrime) (m : ℕ) : dv v (m : K v) ≤ 1 := by
  rw [← map_natCast (algebraMap (O v) (K v))]
  exact valuation_le_one _ _

private lemma valuation_nat_lt_one (v : QPrime) (m : ℕ) :
    dv v (m : K v) < 1 ↔ pNat v ∣ m :=
  ((valuation_nat_le v m).lt_iff_ne).trans (not_congr (valuation_nat_eq_one v m)) |>.trans not_not

private lemma valuation_prime (v : QPrime) : dv v (pNat v : K v) = exp (-1 : ℤ) := by
  let p := pNat v
  let : Fact p.Prime := ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩
  let w := IsDiscreteValuationRing.maximalIdeal (O v)
  have hpi : Irreducible (p : O v) := by
    let e := (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
    apply (MulEquiv.irreducible_iff (f := e.toMulEquiv) (x := (p : O v))).mp
    change Irreducible (e (p : O v))
    rw [map_natCast]
    exact PadicInt.irreducible_p
  have hspan : w.asIdeal = Ideal.span {(p : O v)} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hpi
  rw [← map_natCast (algebraMap (O v) (K v)), valuation_of_algebraMap]
  change w.intValuation (p : O v) = _
  have hlt : w.intValuation (p : O v) < 1 :=
    (w.intValuation_lt_one_iff_mem _).mpr (hspan ▸ Ideal.subset_span (by simp))
  have hnle : ¬ w.intValuation (p : O v) ≤ exp (-2 : ℤ) := by
    intro hv
    have hh := (w.intValuation_le_pow_iff_mem (p : O v) 2).mp hv
    rw [hspan,Ideal.span_singleton_pow,Ideal.mem_span_singleton,pow_two] at hh
    obtain ⟨a,ha⟩ := hh
    have hp : (1 : O v) = (p : O v)*a := by
      apply mul_left_cancel₀ hpi.ne_zero
      simpa only [mul_assoc,mul_one] using ha
    exact hpi.not_isUnit (isUnit_iff_dvd_one.mpr ⟨a,hp⟩)
  have hz : w.intValuation (p : O v) ≠ 0 := w.intValuation_ne_zero _ hpi.ne_zero
  rw [← exp_log hz] at hlt hnle ⊢
  rw [← exp_zero] at hlt
  simp only [exp_lt_exp,exp_le_exp,exp_inj] at *
  omega

private lemma valuation_disc (v : QPrime) (n : ℕ) (hs : Squarefree n) (ho : Odd n) :
    dv v (E (n : K v)).Δ = if pNat v ∣ 2*n then exp (-6 : ℤ) else 1 := by
  have hp := (Rat.HeightOneSpectrum.primesEquiv v).property
  have epow : (exp (-1 : ℤ)) ^ 6 = exp (-6 : ℤ) := by rw [← exp_nsmul]; decide
  rw [E_disc,map_pow,map_mul]
  change (dv v (2 : K v) * dv v (n : K v)) ^ 6 = _
  by_cases hp2 : pNat v = 2
  · have hn : ¬ pNat v ∣ n := by simpa [hp2] using ho.not_two_dvd_nat
    rw [(valuation_nat_eq_one v n).mpr hn,mul_one,if_pos (hp2 ▸ dvd_mul_right 2 n)]
    have e : dv v (2:K v) = exp (-1:ℤ) := by simpa only [hp2,Nat.cast_ofNat] using valuation_prime v
    rw [e,epow]
  have np2 : ¬ pNat v ∣ 2 :=
    fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have e : dv v (2:K v) = 1 := (valuation_nat_eq_one v 2).mpr np2
  rw [e,one_mul]
  by_cases hpn : pNat v ∣ n
  · rw [if_pos (dvd_mul_of_dvd_right hpn 2)]
    obtain ⟨m,hm⟩ := hpn
    have hp'm : ¬ pNat v ∣ m := fun hd =>
      Nat.squarefree_iff_prime_squarefree.mp hs _ hp (hm ▸ mul_dvd_mul_left _ hd)
    rw [hm,Nat.cast_mul,map_mul,valuation_prime,(valuation_nat_eq_one v m).mpr hp'm,mul_one,epow]
  · rw [if_neg (fun hl => (hp.dvd_mul.mp hl).elim np2 hpn), (valuation_nat_eq_one v n).mpr hpn,one_pow]

private lemma c₄_lt_one_of_bad (v : QPrime) (n : ℕ) (hb : pNat v ∣ 2*n) :
    dv v (E (n : K v)).c₄ < 1 := by
  rw [E_c₄, map_mul, map_pow]
  rcases (Rat.HeightOneSpectrum.primesEquiv v).property.dvd_mul.mp hb with hh | hh
  · have ha : dv v (48 : K v) < 1 :=
      (valuation_nat_lt_one v 48).mpr (hh.trans (by decide : 2 ∣ 48))
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ zero_le (valuation_nat_le v n)) zero_le).trans_lt (by simpa using ha)
  · have hn : dv v (n : K v) ^ 2 < 1 :=
      pow_lt_one₀ zero_le ((valuation_nat_lt_one v n).mpr hh) (by decide)
    exact (mul_le_mul_of_nonneg_right (valuation_nat_le v 48) zero_le).trans_lt (by simpa using hn)

private lemma model_integral (v : QPrime) (n : ℕ) : IsIntegral (O v) (E (n : K v)) := by
  refine ⟨⟨E (n : O v), ?_⟩⟩
  ext <;> simp [E,baseChange]

/- At every prime the discriminant valuation is zero or six, and a
change of variables shifts it by a multiple of twelve. -/
private lemma minimizing_scale (v : QPrime) (n : ℕ) (hs : Squarefree n) (ho : Odd n)
    (C : VariableChange (K v)) (hc : IsMinimal (O v) (C • E (n : K v))) :
    dv v (C.u : K v) = 1 := by
  let W := E (n : K v)
  let : IsIntegral (O v) W := model_integral v n
  let : IsMinimal (O v) (C • W) := hc
  have hle : dv v W.Δ ≤ dv v (C • W).Δ := by
    have he : C⁻¹ • (C • W) = W := inv_smul_smul ..
    have hm : IsMinimal (O v) (C • W) := hc
    have hl := hm.val_Δ_maximal.2 (j := C⁻¹) (show IsIntegral (O v) (C⁻¹ • (C • W)) by rwa [he])
    rcases le_total (dv v W.Δ) (dv v (C • W).Δ) with h | h
    · exact h
    · simp only [one_smul,he] at hl
      change (valuation_Δ_aux (O v) (C • W)).val ≤ (valuation_Δ_aux (O v) W).val →
        (valuation_Δ_aux (O v) W).val ≤ (valuation_Δ_aux (O v) (C • W)).val at hl
      exact (by simpa only [valuation_Δ_aux_eq_of_isIntegral] using hl : _ → _) h
  have htop : dv v (C • W).Δ ≤ 1 := by
    rw [← integralModel_Δ_eq (O v) (C • W)]
    exact valuation_le_one _ _
  have hv : dv v W.Δ = if pNat v ∣ 2*n then exp (-6 : ℤ) else 1 := valuation_disc v n hs ho
  have hv0 : dv v W.Δ ≠ 0 := by rw [hv]; split <;> simp
  simp only [variableChange_Δ, map_mul, map_pow, Units.val_inv_eq_inv_val,map_inv₀] at hle htop
  let t := dv v (C.u : K v)
  have ht0 : t ≠ 0 := (dv v).ne_zero_iff.mpr C.u.ne_zero
  change dv v W.Δ ≤ t⁻¹ ^ 12 * dv v W.Δ at hle
  change t⁻¹ ^ 12 * dv v W.Δ ≤ 1 at htop
  have hval : t⁻¹ ^ 12 * dv v W.Δ ≠ 0 := mul_ne_zero (pow_ne_zero _ (inv_ne_zero ht0)) hv0
  have hl := (log_le_log hv0 hval).mpr hle
  have ht := (log_le_log hval one_ne_zero).mpr htop
  rw [log_mul (pow_ne_zero _ (inv_ne_zero ht0)) hv0, log_pow, log_inv] at hl ht
  simp only [nsmul_eq_mul, Nat.cast_ofNat, log_one] at hl ht
  have hb : -6 ≤ log (dv v W.Δ) := by rw [hv]; split <;> simp [log_exp]
  have hz : log t = 0 := by omega
  change t = 1
  rw [← exp_log ht0, hz, exp_zero]


private lemma integral_scale_inv (v : QPrime) (C : VariableChange (K v))
    (hu : dv v (C.u : K v) = 1) : dv v (↑C.u⁻¹ : K v) = 1 := by
  simp [Units.val_inv_eq_inv_val,hu]

/- At an odd prime the first and third coefficients give integral translations
in the y-coordinate. The sixth coefficient gives a monic cubic for the x-translation. -/
private lemma exists_integral_change (v : QPrime) (n : ℕ) (C : VariableChange (K v))
    (hp : ¬ pNat v ∣ 2) (hu : dv v (C.u : K v) = 1)
    [IsIntegral (O v) (C • E (n : K v))] :
    ∃ D : VariableChange (O v), D.map (algebraMap (O v) (K v)) = C := by
  let W := C • E (n : K v)
  have hu' := integral_scale_inv v C hu
  have h2 : dv v (2 : K v) = 1 := (valuation_nat_eq_one v 2).mpr hp
  have h1 : dv v W.a₁ ≤ 1 := by
    rw [← integralModel_a₁_eq (O v) W]
    exact valuation_le_one _ _
  have h3 : dv v W.a₃ ≤ 1 := by
    rw [← integralModel_a₃_eq (O v) W]
    exact valuation_le_one _ _
  have h6 : dv v W.a₆ ≤ 1 := by
    rw [← integralModel_a₆_eq (O v) W]
    exact valuation_le_one _ _
  dsimp only [W] at h1 h3 h6
  have hs : dv v C.s ≤ 1 := by
    simpa [variableChange_a₁, E, map_mul, hu', hu, h2] using h1
  have ht : dv v C.t ≤ 1 := by
    simpa [variableChange_a₃, E, map_mul, map_pow, hu', hu, h2] using h3
  have h6' : dv v (C.r^3 - (n:K v)^2*C.r-C.t^2) ≤ 1 := by
    have e : (C • E (n:K v)).a₆ =
        (↑C.u⁻¹ : K v)^6 * (C.r^3 - (n:K v)^2*C.r-C.t^2) := by
      rw [variableChange_a₆]
      dsimp [E]
      ring
    simpa [e, map_mul, map_pow, hu', hu] using h6
  have hY : dv v (C.r^3 - (n:K v)^2*C.r) ≤ 1 := by
    simpa only [sub_add_cancel] using (dv v).map_add_le h6'
      (show dv v (C.t^2) ≤ 1 by rw [map_pow]; exact pow_le_one₀ zero_le ht)
  have hr : dv v C.r ≤ 1 := by
    by_contra! h
    have hlt : dv v ((n:K v)^2*C.r) < dv v (C.r^3) := by
      rw [map_mul,map_pow,map_pow]
      calc
        (dv v (n:K v))^2 * dv v C.r ≤ 1 * dv v C.r :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ zero_le (valuation_nat_le v n)) zero_le
        _ < (dv v C.r)^3 := by
          simpa using (pow_lt_pow_right₀ h (show 1 < 3 by decide))
    rw [(dv v).map_sub_eq_of_lt_left hlt,map_pow] at hY
    exact (one_lt_pow₀ h (by decide : 3 ≠ 0)).not_ge hY
  obtain ⟨r,er⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hr
  obtain ⟨s,es⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hs
  obtain ⟨t,et⟩ := IsDiscreteValuationRing.exists_lift_of_le_one ht
  have hmem : (C.u : K v) ∈ (IsUnit.submonoid (O v)).map (algebraMap (O v) (K v)) := by
    rw [← IsDiscreteValuationRing.mker_valuation_eq_isUnitSubmonoid]
    exact hu
  obtain ⟨u,hu,eu⟩ := hmem
  change IsUnit u at hu
  refine ⟨⟨hu.unit,r,s,t⟩, ?_⟩
  apply VariableChange.ext
  · apply Units.ext
    simpa [VariableChange.map,IsUnit.unit_spec] using eu
  · exact er
  · exact es
  · exact et

private def coordEquiv {F : Type*} [Field F] (C : VariableChange F) : F × F ≃ F × F where
  toFun xy := ((C.u:F)^2*xy.1+C.r, (C.u:F)^3*xy.2+C.s*(C.u:F)^2*xy.1+C.t)
  invFun xy := ((↑C.u⁻¹:F)^2*(xy.1-C.r), (↑C.u⁻¹:F)^3*(xy.2-C.s*(xy.1-C.r)-C.t))
  left_inv xy := by
    rcases xy with ⟨x,y⟩
    simp only [Units.val_inv_eq_inv_val,Prod.mk.injEq]
    constructor <;> field_simp <;> ring
  right_inv xy := by
    rcases xy with ⟨x,y⟩
    simp only [Units.val_inv_eq_inv_val,Prod.mk.injEq]
    constructor <;> field_simp <;> ring

private lemma eq_change {F : Type*} [Field F] (C : VariableChange F) (W : WeierstrassCurve F)
    (xy : F × F) :
    (C • W).toAffine.Equation xy.1 xy.2 ↔
      W.toAffine.Equation (coordEquiv C xy).1 (coordEquiv C xy).2 := by
  rw [Affine.equation_iff',Affine.equation_iff']
  set x := xy.1
  set y := xy.2
  set x' := (coordEquiv C xy).1
  set y' := (coordEquiv C xy).2
  have e : y'^2 + W.a₁*x'*y' + W.a₃*y' - (x'^3 + W.a₂*x'^2 + W.a₄*x' + W.a₆) =
      (C.u:F)^6 * (y^2 + (C • W).a₁*x*y + (C • W).a₃*y -
        (x^3 + (C • W).a₂*x^2 + (C • W).a₄*x + (C • W).a₆)) := by
    dsimp [x',y',coordEquiv]
    simp only [variableChange_a₁,variableChange_a₂,variableChange_a₃,
      variableChange_a₄,variableChange_a₆,Units.val_inv_eq_inv_val]
    field_simp
    ring
  change _ ↔ y'^2 + W.a₁*x'*y' + W.a₃*y' - (x'^3 + W.a₂*x'^2 + W.a₄*x' + W.a₆) = 0
  rw [e,mul_eq_zero,or_iff_right (pow_ne_zero _ C.u.ne_zero)]

private def pointsChange {F : Type*} [Field F] (C : VariableChange F) (W : WeierstrassCurve F)
    [W.IsElliptic] : (C • W).toAffine.Point ≃ W.toAffine.Point :=
  (C • W).toAffine.pointEquiv.trans
    ((Equiv.subtypeEquiv (coordEquiv C) (eq_change C W)).optionCongr.trans
      W.toAffine.pointEquiv.symm)

private def pointsMap {F G : Type*} [Field F] [Field G] (e : F ≃+* G)
    (W : WeierstrassCurve F) : W.toAffine.Point ≃ (W.map e.toRingHom).toAffine.Point :=
  W.toAffine.nonsingularPointEquiv.trans
    ((Equiv.subtypeEquiv (e.toEquiv.prodCongr e.toEquiv)
      (fun xy => (W.toAffine.map_nonsingular e.injective xy.1 xy.2).symm)).optionCongr.trans
      (W.map e.toRingHom).toAffine.nonsingularPointEquiv.symm)

private lemma good_card_points (v : QPrime) (n : ℕ) (C : VariableChange (K v))
    (hp : ¬ pNat v ∣ 2*n) (hu : dv v (C.u : K v) = 1)
    [IsMinimal (O v) (C • E (n : K v))] :
    Nat.card ((C • E (n : K v)).reduction (O v)).toAffine.Point =
      Nat.card (E (n : ZMod (pNat v))).toAffine.Point := by
  let : Fact (pNat v).Prime := ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩
  let W := C • E (n : K v)
  have h2 : ¬ pNat v ∣ 2 := fun hd => hp (dvd_mul_of_dvd_left hd _)
  have hn : ¬ pNat v ∣ n := fun hd => hp (dvd_mul_of_dvd_right hd _)
  have : (E (n : ZMod (pNat v))).IsElliptic := by
    apply E_elliptic
    · exact (ZMod.natCast_eq_zero_iff 2 (pNat v)).not.mpr h2
    · exact (ZMod.natCast_eq_zero_iff n (pNat v)).not.mpr hn
  let ρ := residueEquiv v
  let φ := ρ.toRingHom.comp (IsLocalRing.residue (O v))
  obtain ⟨D,hD⟩ := exists_integral_change v n C h2 hu
  have eInt : W.integralModel (O v) = D • E (n : O v) := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective (O v) (K v))
    change (W.integralModel (O v)).baseChange (K v) = (D • E (n : O v)).map _
    rw [baseChange_integralModel_eq,← map_variableChange,hD]
    congr 1
  have eRed : (W.reduction (O v)).map ρ.toRingHom = D.map φ • E (n : ZMod (pNat v)) := by
    unfold WeierstrassCurve.reduction
    rw [map_map,eInt,← map_variableChange]
    congr 1
    ext <;> simp [E]
  calc
    Nat.card (W.reduction (O v)).toAffine.Point =
        Nat.card ((W.reduction (O v)).map ρ.toRingHom).toAffine.Point :=
      Nat.card_congr (pointsMap ρ _)
    _ = Nat.card (E (n : ZMod (pNat v))).toAffine.Point := by
      rw [eRed]
      exact Nat.card_congr (pointsChange (D.map φ) _)


open Finset Filter ArithmeticFunction Polynomial

private lemma card_points (v : QPrime) (n : ℕ) (h2 : ¬ pNat v ∣ 2) (hn : ¬ pNat v ∣ n) :
    letI : NeZero (pNat v) := ⟨(Rat.HeightOneSpectrum.primesEquiv v).property.ne_zero⟩
    Nat.card (E (n : ZMod (pNat v))).toAffine.Point =
      (univ.filter (fun xy : ZMod (pNat v) × ZMod (pNat v) =>
        xy.2^2 = xy.1^3 - (n : ZMod (pNat v))^2 * xy.1)).card + 1 := by
  classical
  let : NeZero (pNat v) := ⟨(Rat.HeightOneSpectrum.primesEquiv v).property.ne_zero⟩
  let : Fact (pNat v).Prime := ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩
  have : (E (n : ZMod (pNat v))).IsElliptic := by
    apply E_elliptic
    · exact (ZMod.natCast_eq_zero_iff 2 (pNat v)).not.mpr h2
    · exact (ZMod.natCast_eq_zero_iff n (pNat v)).not.mpr hn
  exact TunnellPeriodCoates.card_points (n : ZMod (pNat v))

private noncomputable def poly (n : ℕ) (p : Nat.Primes) : ℤ[X] :=
  if p.val ∣ 2*n then 1 else 1 - Polynomial.C (curveTrace n p) * X + Polynomial.C (p.val:ℤ) * X^2

private lemma local_poly (v : QPrime) (n : ℕ) (hs : Squarefree n) (ho : Odd n) :
    ((E (n:ℚ)).baseChange (K v)).localPolynomial (O v) =
      poly n (Rat.HeightOneSpectrum.primesEquiv v) := by
  classical
  have eqE : (E (n:ℚ)).baseChange (K v) = E (n:K v) := by ext <;> simp [baseChange,E]
  rw [eqE]
  let C := ((E (n:K v)).exists_isMinimal (O v)).choose
  let W := C • E (n:K v)
  have hc : IsMinimal (O v) W := ((E (n:K v)).exists_isMinimal (O v)).choose_spec
  have hu := minimizing_scale v n hs ho C hc
  have hu' := integral_scale_inv v C hu
  have ev : dv v W.Δ = (if pNat v ∣ 2*n then exp (-6:ℤ) else 1) := by
    calc
      _ = dv v (E (n:K v)).Δ := by
        dsimp only [W]
        rw [variableChange_Δ,map_mul,map_pow,hu',one_pow,one_mul]
      _ = _ := valuation_disc v n hs ho
  have e4 : dv v W.c₄ = dv v (E (n:K v)).c₄ := by
    dsimp only [W]
    rw [variableChange_c₄,map_mul,map_pow,hu',one_pow,one_mul]
  have hQ : Nat.card (IsLocalRing.ResidueField (O v)) = pNat v :=
    (Nat.card_congr (residueEquiv v).toEquiv).trans (Nat.card_zmod _)
  change (if W.HasGoodReduction (O v) then _ else
    if W.HasSplitMultiplicativeReduction (O v) then _ else
    if W.HasMultiplicativeReduction (O v) then _ else _) = _
  unfold poly
  by_cases hp : pNat v ∣ 2*n
  · rw [if_pos hp]
    have hb : dv v W.Δ < 1 := by rw [ev,if_pos hp,← exp_zero]; decide
    have hc4 : dv v W.c₄ < 1 := e4.trans_lt (c₄_lt_one_of_bad v n hp)
    have hg : ¬ W.HasGoodReduction (O v) := fun h => hb.ne h.goodReduction
    have hm : ¬ W.HasMultiplicativeReduction (O v) := fun h => hc4.ne h.multiplicativeReduction
    rw [if_neg hg,if_neg (fun h => hm h.toHasMultiplicativeReduction),if_neg hm]
  · have hg : W.HasGoodReduction (O v) := ⟨by rw [ev,if_neg hp]⟩
    rw [if_pos hg,if_neg hp]
    have h2 : ¬ pNat v ∣ 2 := fun hd => hp (dvd_mul_of_dvd_left hd _)
    have hn : ¬ pNat v ∣ n := fun hd => hp (dvd_mul_of_dvd_right hd _)
    have hcard := (good_card_points v n C hp hu).trans (card_points v n h2 hn)
    change 1 - Polynomial.C ((Nat.card (IsLocalRing.ResidueField (O v)):ℤ) + 1 -
      (Nat.card (W.reduction (O v)).toAffine.Point:ℤ))*X +
      Polynomial.C (Nat.card (IsLocalRing.ResidueField (O v)):ℤ)*X^2 = _
    rw [hQ,hcard]
    simp only [Nat.cast_add,Nat.cast_one,add_sub_add_right_eq_sub,curveTrace,pNat]

private noncomputable def series (n : ℕ) (p : Nat.Primes) : PowerSeries ℤ :=
  PowerSeries.invOfUnit (poly n p) 1

private lemma series_constant (n : ℕ) (p : Nat.Primes) :
    (series n p).constantCoeff = 1 := by simp [series]

private lemma series_bad (n : ℕ) (p : Nat.Primes) (h : p.val ∣ 2*n) :
    series n p = 1 := by
  dsimp only [series,poly]
  rw [if_pos h,Polynomial.coe_one]
  simpa only [one_mul] using PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp)

private lemma series_rec (n : ℕ) (p : Nat.Primes) (hp : ¬ p.val ∣ 2*n) :
    PowerSeries.coeff 1 (series n p) = curveTrace n p ∧
    ∀ k : ℕ, PowerSeries.coeff (k+2) (series n p) =
      curveTrace n p * PowerSeries.coeff (k+1) (series n p) -
        (p.val:ℤ) * PowerSeries.coeff k (series n p) := by
  let H := series n p
  let indet : PowerSeries ℤ := PowerSeries.X
  have hPoly : (poly n p : PowerSeries ℤ) =
      1 - PowerSeries.C (curveTrace n p) * indet^1 + PowerSeries.C (p.val:ℤ) * indet^2 := by
    simp only [poly,if_neg hp,Polynomial.coe_add,Polynomial.coe_sub,Polynomial.coe_mul,
      Polynomial.coe_one,Polynomial.coe_pow,Polynomial.coe_C,Polynomial.coe_X,indet,pow_one]
  have hprod : (1 - PowerSeries.C (curveTrace n p) * indet^1 + PowerSeries.C (p.val:ℤ) * indet^2) * H = 1 := by
    rw [← hPoly]
    apply PowerSeries.mul_invOfUnit _ 1
    rw [hPoly]
    simp [indet]
  have hcoeff (m : ℕ) :
      PowerSeries.coeff m H -
        curveTrace n p * (if 1 ≤ m then PowerSeries.coeff (m-1) H else 0) +
        (p.val:ℤ) * (if 2 ≤ m then PowerSeries.coeff (m-2) H else 0) =
      PowerSeries.coeff m (1 : PowerSeries ℤ) := by
    have h := congrArg (PowerSeries.coeff m) hprod
    rw [add_mul,sub_mul,one_mul,mul_assoc,mul_assoc,mul_comm (indet^1) H,mul_comm (indet^2) H] at h
    simpa only [map_add,map_sub,PowerSeries.coeff_C_mul,
      PowerSeries.coeff_mul_X_pow',indet] using h
  have h0 := series_constant n p
  rw [← PowerSeries.coeff_zero_eq_constantCoeff] at h0
  refine ⟨?_,fun k => ?_⟩
  · have e := hcoeff 1
    norm_num [H,h0] at e
    linarith
  · have e := hcoeff (k+2)
    simp only [show 1 ≤ k+2 by omega, show 2 ≤ k+2 by omega, if_pos,
      show k+2-1 = k+1 by omega, Nat.add_sub_cancel, PowerSeries.coeff_one,
      if_neg (by omega : k+2 ≠ 0)] at e
    change PowerSeries.coeff (k+2) H = _
    dsimp [H] at e ⊢
    linarith


private noncomputable def factor (n : ℕ) (p : Nat.Primes) : ArithmeticFunction ℤ :=
  ofPowerSeries p.val (series n p)

private lemma function_eq_product (n : ℕ) (hs : Squarefree n) (ho : Odd n) :
    (E (n:ℚ)).LFunction = eulerProduct (factor n) := by
  let e : QPrime ≃ Nat.Primes := Rat.HeightOneSpectrum.primesEquiv
  unfold WeierstrassCurve.LFunction
  have he (v : QPrime) :
      ((E (n:ℚ)).baseChange (K v)).localEulerFactor (O v) = factor n (e v) := by
    have hQ : Nat.card (IsLocalRing.ResidueField (O v)) = pNat v :=
      (Nat.card_congr (residueEquiv v).toEquiv).trans (Nat.card_zmod _)
    unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries factor series
    rw [local_poly v n hs ho,hQ]
  rw [funext he]
  let : UniformSpace ℤ := ⊥
  let : UniformSpace (ArithmeticFunction ℤ) :=
    UniformSpace.comap ((↑) : ArithmeticFunction ℤ → (ℕ → ℤ)) inferInstance
  change (∏' v, factor n (e v)) = ∏' p, factor n p
  exact e.tprod_eq (factor n)

private lemma factor_one (n : ℕ) (q : Nat.Primes) : factor n q 1 = 1 :=
  (ofPowerSeries_apply_one _ _).trans (series_constant n q)

private lemma factor_divisor (n : ℕ) (p q : Nat.Primes) (hqp : q ≠ p) {k d : ℕ}
    (hd : d ∣ p.val^k) : factor n q d = (1 : ArithmeticFunction ℤ) d := by
  by_cases h : d=1
  · subst d
    simp [factor_one]
  have hpow : ¬ ∃ j, q.val^j=d := by
    rintro ⟨j,rfl⟩
    cases j with
    | zero => exact h (pow_zero _)
    | succ j =>
      have hh := q.property.dvd_of_dvd_pow ((dvd_pow_self _ (Nat.succ_ne_zero j)).trans hd)
      exact hqp (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.property p.property).mp hh))
  unfold factor
  rw [ofPowerSeries_apply q.property.one_lt,Function.extend_apply' _ _ _ hpow,Pi.zero_apply,
    one_apply_ne h]

private lemma multiply_same_at {f g : ArithmeticFunction ℤ} {m : ℕ}
    (h : ∀ d, d ∣ m → g d = (1 : ArithmeticFunction ℤ) d) : (f*g) m = f m := by
  calc
    (f*g) m = (f*1) m := by
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
      apply Finset.sum_congr rfl
      intro xy hxy
      rw [h _ (Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hxy))]
    _ = _ := by rw [mul_one]

private lemma product_apply_pow (n : ℕ) (p : Nat.Primes) (k : ℕ) :
    eulerProduct (factor n) (p.val^k) = PowerSeries.coeff k (series n p) := by
  classical
  let : Northcott (fun q : Nat.Primes => q.val) := ⟨fun b =>
    (Set.finite_Iic b).preimage Subtype.val_injective.injOn⟩
  have h := tendsTo_eulerProduct_ofPowerSeries (fun q : Nat.Primes => q.val) (series n)
    (series_constant n) (p.val^k)
  have he : ∀ᶠ s : Finset Nat.Primes in atTop, p ∈ s := by
    filter_upwards [eventually_ge_atTop ({p} : Finset Nat.Primes)] with s h
    exact h (by simp)
  obtain ⟨s,hs,hps⟩ := (h.and he).exists
  have cancel (t : Finset Nat.Primes) (f : ArithmeticFunction ℤ)
      (hq : ∀ q ∈ t, q ≠ p) : (f * ∏ q ∈ t, factor n q) (p.val^k) = f (p.val^k) := by
    induction t using Finset.induction_on generalizing f with
    | empty => simp
    | insert q t hqt ih =>
      rw [Finset.prod_insert hqt,←mul_assoc,ih _ (fun j hj => hq j (Finset.mem_insert_of_mem hj))]
      exact multiply_same_at (fun _ hd => factor_divisor n p q (hq q (by simp)) hd)
  change (∏ q ∈ s, factor n q) (p.val^k) = eulerProduct (factor n) (p.val^k) at hs
  rw [← hs,← Finset.prod_erase_mul _ _ hps,mul_comm,
    cancel _ _ (fun q hq => (Finset.mem_erase.mp hq).1)]
  exact ofPowerSeries_apply_pow p.property.one_lt _ _

private lemma product_multiplicative (n : ℕ) : (eulerProduct (factor n)).IsMultiplicative :=
  isMultiplicative_eulerProduct _ (fun p =>
    isMultiplicative_ofPowerSeries_of_isPrimePow p.val p.property.isPrimePow _ (series_constant n p))

private lemma coeff_zero (n : ℕ) (p : Nat.Primes) :
    PowerSeries.coeff 0 (series n p) = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff,series_constant]

end TunnellLocal


end

section

open ArithmeticFunction TunnellGaussian TunnellCMLSeries TunnellLocal
open TunnellPeriodCoates (E)

private noncomputable def twistedCoefficients (n : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun m => twistSign n m * (mass m).re, by simp [twistSign]⟩

private lemma twistedCoefficients_cast (n m : ℕ) : (twistedCoefficients n m:ℂ) = gaussCoeff n m := by
  change ((twistSign n m * (mass m).re : ℤ):ℂ) = _
  rw [Int.cast_mul,gaussCoeff]

private lemma twistedCoefficients_multiplicative (n : ℕ) : (twistedCoefficients n).IsMultiplicative := by
  constructor
  · change twistSign n 1 * (mass 1).re = 1
    rw [twistSign_one,mass_one,one_mul]
    rfl
  · intro a b hab
    change twistSign n (a*b) * (mass (a*b)).re =
      (twistSign n a * (mass a).re) * (twistSign n b * (mass b).re)
    rw [twistSign_mul,coefficient_mul hab]
    ring

private lemma gaussCoeff_one (n : ℕ) : gaussCoeff n 1 = 1 := by
  rw [← twistedCoefficients_cast,(twistedCoefficients_multiplicative n).1,Int.cast_one]

private lemma coeff_compare_pow (n : ℕ) (p : Nat.Primes) (k : ℕ) :
    ((PowerSeries.coeff k (series n p) : ℤ) : ℂ) = gaussCoeff n (p.val^k) := by
  by_cases hp : p.val ∣ 2*n
  · cases k with
    | zero => rw [coeff_zero,Int.cast_one,pow_zero,gaussCoeff_one]
    | succ k =>
      rw [series_bad n p hp,PowerSeries.coeff_one,if_neg (Nat.succ_ne_zero _),Int.cast_zero,
        gaussCoeff,twistSign_pow,twistSign_bad n p hp,zero_pow (Nat.succ_ne_zero _),Int.cast_zero,zero_mul]
  · obtain ⟨h1,hrec⟩ := series_rec n p hp
    have htrace : gaussCoeff n p.val = (curveTrace n p:ℂ) := gaussCoeff_prime n p hp
    suffices h : ∀ i : ℕ,
        ((PowerSeries.coeff i (series n p) : ℤ) : ℂ) = gaussCoeff n (p.val^i) ∧
        ((PowerSeries.coeff (i+1) (series n p) : ℤ) : ℂ) = gaussCoeff n (p.val^(i+1)) from (h k).1
    intro i
    induction i with
    | zero =>
      constructor
      · rw [coeff_zero,Int.cast_one,pow_zero,gaussCoeff_one]
      · rw [show 0+1=1 by decide,h1,pow_one,htrace]
    | succ i ih =>
      refine ⟨ih.2,?_⟩
      change ((PowerSeries.coeff (i+2) (series n p) : ℤ) : ℂ) = gaussCoeff n (p.val^(i+2))
      rw [hrec,Int.cast_sub,Int.cast_mul,Int.cast_mul,Int.cast_natCast,ih.1,ih.2,←htrace,
        gaussCoeff_rec n p hp]

private lemma curve_coeff (n m : ℕ) (hs : Squarefree n) (ho : Odd n) :
    (((⟨0,0,0,-((n:ℚ)^2),0⟩ : WeierstrassCurve ℚ).LFunction m : ℤ):ℂ) =
      gaussCoeff n m := by
  change ((E (n:ℚ)).LFunction m:ℂ) = _
  rw [function_eq_product n hs ho,← twistedCoefficients_cast]
  have he : eulerProduct (factor n) = twistedCoefficients n :=
    (IsMultiplicative.eq_iff_eq_on_prime_powers _ (product_multiplicative n) _ (twistedCoefficients_multiplicative n)).mpr
      (fun p k hp => by
        let q : Nat.Primes := ⟨p,hp⟩
        change eulerProduct (factor n) (q.val^k) = twistedCoefficients n (q.val^k)
        rw [product_apply_pow]
        exact_mod_cast ((coeff_compare_pow n q k).trans (twistedCoefficients_cast n _).symm))
  rw [he]

end

section

open MatrixGroups UpperHalfPlane TunnellGaussian TunnellCMLSeries
open TunnellModularSymbol TunnellFricke OddCharacter
open scoped ModularForm

private lemma shell_empty_of_even {m : ℕ} (hm : ¬ Odd m) : shell m = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z hz
  have hz' := mem_shell.mp hz
  have h := primary_odd_norm hz'.1
  have e := GaussianInt.abs_natCast_norm z
  rw [hz'.2] at e
  have h' : (m:ℤ)%2 = 1 := by rw [e]; exact h
  exact hm (Nat.odd_iff.mpr (by exact_mod_cast h'))

private lemma fourier_twist (n : ℕ) (ho : Odd n) (m : ℕ) :
    (jacobiSym (m:ℤ) n:ℂ) * ((mass m).re:ℂ) = gaussCoeff n m := by
  by_cases hm : m%4 = 1
  · have hmOdd : Odd m := Nat.odd_iff.mpr (by omega)
    rw [gaussCoeff,twistSign,if_pos hmOdd,jacobiSym.quadratic_reciprocity_one_mod_four hm ho]
  · have hz : shell m = ∅ := by
      by_cases hodd : Odd m
      · apply TunnellSplitMass.shell_mod_four
        have := Nat.odd_iff.mp hodd
        omega
      · exact shell_empty_of_even hodd
    simp [gaussCoeff,mass,hz]

private lemma sum_units (n : ℕ) [NeZero n] (f : ZMod n → ℂ) :
    (∑ j : ZMod n, character n j * f j) =
      ∑ u : (ZMod n)ˣ, character n (u:ZMod n) * f u := by
  classical
  have hf : ∀ j ∈ (Finset.univ : Finset (ZMod n)), character n j * f j ≠ 0 →
      Nat.Coprime j.val n := by
    intro j _ hj
    have hu : IsUnit j := by
      by_contra h
      rw [(character n).map_nonunit h,zero_mul] at hj
      exact hj rfl
    apply (ZMod.isUnit_iff_coprime _ _).mp
    rwa [ZMod.natCast_zmod_val]
  rw [← Finset.sum_filter_of_ne hf,
    Finset.sum_subtype (p := fun j : ZMod n => j.val.Coprime n) _ (fun j => by simp)]
  exact (Equiv.sum_comp ZMod.unitsEquivCoprime
    (fun j : {x : ZMod n // Nat.Coprime x.val n} => character n j * f j)).symm

private lemma period_eq_table {Γ : Subgroup (GL (Fin 2) ℝ)} (F : CuspForm Γ 2)
    (n a : ℕ) (b c : ℤ) :
    periodSymbol F ((a:ℝ)/n) = baseConstant * table F b (4*(a:ℤ)) c n := by
  unfold table boundary
  have h : (((((4*(a:ℤ):ℤ):ℚ)/((n:ℤ):ℚ)):ℚ):ℝ)/4 = (a:ℝ)/n := by
    push_cast
    ring
  rw [h]
  field_simp [TunnellFiniteSymbols.base_ne_zero]

private theorem exists_table_and_continuation : OMA.R_CongruentNumber_Tunnell_odd_R1_H3_R1.H2 := by
  classical
  obtain ⟨Γ,hΓ,hw,F,hF,hfc⟩ := TunnellEtaValue.actual_form
  let : Γ.IsArithmetic := hΓ
  refine ⟨table F,table_rules hw F hF,?_⟩
  intro n hs ho
  let : NeZero n := ⟨hs.ne_zero⟩
  let χ := character n
  obtain ⟨K,hK,kw,G,τ,hτ,hG,hcentral⟩ :=
    twist_integrals χ (character_primitive n hs ho) (character_quadratic n) hw F
  let : K.IsArithmetic := hK
  let L : ℂ → ℂ := ModularForm.L (by decide : (0:ℤ)<2) G
  have hcoef (m : ℕ) : (qExpansion 1 G).coeff m = gaussCoeff n m := by
    rw [hG,character_nat,hfc,TunnellArithmetic.eta_eq_mass
      (TunnellTruncated.cubic_congruence (fun N => TunnellCubicFinite.cubic (Polynomial.X^8) N))
      (TunnellTruncated.theta_congruence (fun d N => TunnellBalanced.balanced _ N))]
    exact fourier_twist n ho m
  refine ⟨L,CuspForm.differentiable_L (by decide : (0:ℤ)<2) G,?_,?_⟩
  · intro s hs'
    have hsum : HasSum (fun m : ℕ => gaussCoeff n m / (m:ℂ)^s) (L s) := by
      have hh := CuspForm.hasSum_L (by decide : (0:ℤ)<2) G (s:=s) (by norm_num; linarith)
      simpa only [kw,Complex.ofReal_one,Complex.one_cpow,one_mul,hcoef,L] using hh
    rw [← hsum.tsum_eq,WeierstrassCurve.LSeries,LSeries]
    apply tsum_congr
    intro m
    by_cases hm : m=0
    · subst m
      have hs0 : s ≠ 0 := by intro e; subst s; norm_num at hs'
      simp [LSeries.term,Complex.zero_cpow hs0]
    · rw [LSeries.term,if_neg hm]
      simp only [Function.comp_apply]
      rw [curve_coeff n m hs ho]
  · have h' := hcentral
    change L 1 = τ * ∑ j : ZMod n, character n j * periodSymbol F (j.val / (n:ℝ)) at h'
    rw [sum_units] at h'
    rw [h',mul_eq_zero,or_iff_right hτ]
    have hsum :
        (∑ u : (ZMod n)ˣ, character n (u:ZMod n) *
            periodSymbol F (((u:ZMod n).val:ℝ)/n)) =
          baseConstant * ∑ u : (ZMod n)ˣ, let a := (u:ZMod n).val
            (jacobiSym (a:ℤ) n:ℂ)*table F (Nat.gcdA n (8*a)) (4*(a:ℤ))
              (-(Nat.gcdB n (8*a))) n := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      let a := (u:ZMod n).val
      rw [period_eq_table F n a (Nat.gcdA n (8*a)) (-(Nat.gcdB n (8*a)))]
      change (jacobiSym (a:ℤ) n : ℂ) * (_ * _) = _ * (_ * _)
      ring
    rw [hsum,mul_eq_zero,or_iff_right TunnellFiniteSymbols.base_ne_zero]

end

end TunnellOddSymbols

theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_odd_R1_H3_R1.H2 := by
  exact TunnellOddSymbols.exists_table_and_continuation
