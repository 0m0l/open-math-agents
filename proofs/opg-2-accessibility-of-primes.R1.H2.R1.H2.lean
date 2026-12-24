import OMAReductions.R_opg_2_accessibility_of_primes_R1_H2_R1
open DirichletCharacter Filter Finset MeasureTheory Metric Topology

-- The analytic proof below adapts the prime-minus-one construction of @harvitronix
-- (Open Math Agents #147380) by reflecting its residue tests for the plus shift.
-- Credit: @harvitronix
-- SPDX-License-Identifier: Apache-2.0
/-
Formalization of the shifted-prime difference theorem of Ben Green,
On Sárközy’s theorem for shifted primes, arXiv:2206.08001.
The finite Fourier reduction follows the registry reduction by @MathNoobie.

The Vaughan estimate adapts GoldbachLean, copyright 2026 Steve Hubbard
(sthubbar/goldbach-lean, 05fe86a4649a4bb2728244a8805ec6bbc822d250).
The disk factorization, rational derivatives and bounded Mellin integral adapt
TauCeti, copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
(TauCetiProject/TauCeti, 2a9233e5be32675476ae438bef6f6dd4ba93eb64).
Character conjugation and trigonometric estimates adapt OpenAI Mathematics
(openai/math, 3344da59991ed94f9ba711217b29c1d760badfa6).
Earlier right-half-plane estimates were based on the Legendre formalization,
copyright (c) 2026 The Legendre formalization contributors.
These adaptations target Lean 4.33.1 and are released under Apache 2.0.
-/

noncomputable section

namespace GreenRamp
open Complex
def step (T : ℝ) := (max 2 (Real.sqrt T))⁻¹
def zeroMultiplier (T : ℝ) (z : ℂ) :=
  (∫ x : ℝ in 1-step T..1, (x:ℂ)^z)/(step T:ℝ)
theorem step_bounds (T : ℝ) : 0<step T ∧ step T≤1/2 := by
  have h := le_max_left (2:ℝ) (Real.sqrt T)
  exact ⟨inv_pos.mpr (by linarith),by simpa [step,one_div] using inv_anti₀ (by norm_num : (0:ℝ)<2) h⟩
theorem zeroMultiplier_norm {T : ℝ} {z : ℂ} (hz : 0≤z.re) :
    ‖zeroMultiplier T z‖ ≤ 1 := by
  obtain ⟨ha,hb⟩ := step_bounds T
  rw [zeroMultiplier,norm_div,norm_real,Real.norm_of_nonneg ha.le,div_le_one ha]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=1-step T) (b:=1) (C:=1)
    (f:=fun x : ℝ => (x:ℂ)^z) (fun x hx => ?_)
  · simpa [abs_of_pos ha] using h
  · rw [Set.uIoc_of_le (by linarith)] at hx
    rw [norm_cpow_eq_rpow_re_of_pos (by linarith [hx.1])]
    exact Real.rpow_le_one (by linarith [hx.1]) hx.2 hz
theorem back_secant {u T : ℝ} (hu : 0<u) {z : ℂ} (hz : 0<z.re) :
    ((u:ℂ)^(z+1)/(z*(z+1))-((u-u*step T:ℝ):ℂ)^(z+1)/(z*(z+1)))/(u*step T:ℝ) =
      zeroMultiplier T z*((u:ℂ)^z/z) := by
  obtain ⟨ha,hb⟩ := step_bounds T
  rw [zeroMultiplier,integral_cpow (.inl (by linarith : -1<z.re)),
    show u-u*step T=u*(1-step T) by ring,ofReal_mul,mul_cpow_ofReal_nonneg hu.le (by linarith),
    cpow_add _ _ (Complex.ofReal_ne_zero.mpr hu.ne')]
  push_cast
  simp only [cpow_one,one_cpow]
  have z0 : z≠0 := by rintro rfl; simp at hz
  have z1 : z+1≠0 := fun e => by have := congrArg Complex.re e; simp at this; linarith
  field_simp [z0,z1,Complex.ofReal_ne_zero.mpr hu.ne',Complex.ofReal_ne_zero.mpr ha.ne'] <;> ring
end GreenRamp

namespace GreenProjectedInverse

variable {A : Type*}
abbrev Series (A : Type*) := List (ℂ × A)
def mass (u : Series A) : ℝ := (u.map fun a => ‖a.1‖).sum
def eval (f : A → ℂ) (u : Series A) : ℂ := (u.map fun a => a.1*f a.2).sum
def scale (c : ℂ) (u : Series A) : Series A := u.map fun (d,x) => (c*d,x)
def row (op : A → A → A) (x : ℂ × A) (v : Series A) : Series A :=
  v.map fun (d,y) => (x.1*d,op x.2 y)
def mul (op : A → A → A) (u v : Series A) : Series A := v.flatMap fun y => row (fun y x => op x y) y u
@[simp] theorem mass_nil : mass ([] : Series A) = 0 := rfl
@[simp] theorem eval_nil (f : A → ℂ) : eval f [] = 0 := rfl
@[simp] theorem mass_cons (x : ℂ × A) (u : Series A) : mass (x::u) = ‖x.1‖+mass u := rfl
@[simp] theorem eval_cons (f : A → ℂ) (x : ℂ × A) (u : Series A) :
    eval f (x::u) = x.1*f x.2+eval f u := rfl
@[simp] theorem mass_append (u v : Series A) : mass (u++v) = mass u+mass v := by
  simp [mass]
@[simp] theorem eval_append (f : A → ℂ) (u v : Series A) :
    eval f (u++v) = eval f u+eval f v := by simp [eval]
theorem mass_nonneg (u : Series A) : 0 ≤ mass u := by
  induction u with
  | nil => simp
  | cons x u ih => simp only [mass_cons]; positivity
@[simp] theorem eval_scale (f : A → ℂ) (c : ℂ) (u : Series A) :
    eval f (scale c u) = c*eval f u := by
  induction u with
  | nil => simp [scale]
  | cons x u ih => rcases x with ⟨d,x⟩; simp [scale] at ih ⊢; rw [ih]; ring
@[simp] theorem mass_scale (c : ℂ) (u : Series A) : mass (scale c u) = ‖c‖*mass u := by
  induction u with
  | nil => simp [scale]
  | cons x u ih => rcases x with ⟨d,x⟩; simp [scale] at ih ⊢; rw [ih]; ring
@[simp] theorem mass_row (op : A → A → A) (x : ℂ × A) (v : Series A) :
    mass (row op x v) = ‖x.1‖*mass v := by
  induction v with
  | nil => simp [row]
  | cons y v ih => rcases y with ⟨d,y⟩; simp [row] at ih ⊢; rw [ih]; ring
@[simp] theorem mass_mul (op : A → A → A) (u v : Series A) :
    mass (mul op u v) = mass u*mass v := by
  induction v with
  | nil => simp [mul]
  | cons x v ih => simp [mul] at ih ⊢; rw [ih]; ring
variable (op : A → A → A) (keep : A → Bool)
section
variable (f : A → ℂ)
section
variable (hf : ∀ x y, f (op x y) = f x*f y)
include hf
theorem eval_row
    (x : ℂ × A) (v : Series A) : eval f (row op x v) = x.1*f x.2*eval f v := by
  induction v with
  | nil => simp [row]
  | cons y v ih => rcases y with ⟨d,y⟩; simp [row] at ih ⊢; rw [ih,hf]; ring
theorem eval_mul
    (u v : Series A) : eval f (mul op u v) = eval f u*eval f v := by
  have hflip (y x : A) : f (op x y)=f y*f x := (hf x y).trans (mul_comm _ _)
  induction v with
  | nil => simp [mul]
  | cons x v ih => simp [mul] at ih ⊢; rw [ih,eval_row _ f hflip]; ring
end
def low (u : Series A) : Series A := u.filter fun x => keep x.2
def high (u : Series A) : Series A := u.filter fun x => !(keep x.2)
theorem split_eval (u : Series A) :
    eval f (low keep u)+eval f (high keep u) = eval f u := by
  induction u with
  | nil => simp [low,high]
  | cons x u ih =>
    cases h : keep x.2 <;> simp [low,high,h] at ih ⊢ <;> linear_combination ih
end
theorem split_mass (u : Series A) : mass (low keep u)+mass (high keep u) = mass u := by
  induction u with
  | nil => simp [low,high]
  | cons x u ih =>
    cases h : keep x.2 <;> simp [low,high,h] at ih ⊢ <;> linear_combination ih
variable (e : A) (bias : Series A)
/-- Successive projected powers of the bias. -/
def power : ℕ → Series A
  | 0 => [(1,e)]
  | j+1 => low keep (mul op bias (power j))
def approx : ℕ → Series A
  | 0 => [(1,e)]
  | j+1 => approx j ++ scale ((-1:ℂ)^(j+1)) (power op keep e bias (j+1))
section
variable {r : ℝ} (hr : 0 ≤ r) (hb : mass bias ≤ r) (K : ℕ)
include r hr hb K
theorem mass_power :
    mass (power op keep e bias K) ≤ r^K := by
  induction K with
  | zero => simp [power]
  | succ K ih =>
    have h := split_mass keep (mul op bias (power op keep e bias K))
    rw [mass_mul] at h
    change mass (low _ _) ≤ _
    exact (le_of_le_of_eq (le_add_of_nonneg_right (mass_nonneg _)) h).trans
      (by rw [pow_succ']; exact mul_le_mul hb ih (mass_nonneg _) hr)
theorem mass_approx :
    mass (approx op keep e bias K) ≤ ∑ i ∈ range (K+1), r^i := by
  induction K with
  | zero => simp [approx]
  | succ K ih =>
    rw [approx,mass_append,mass_scale,norm_pow,norm_neg,norm_one,one_pow,one_mul,sum_range_succ]
    exact add_le_add ih (mass_power op keep e bias hr hb (K+1))
end
theorem scale_support (P : A → Prop) (c : ℂ) (u : Series A) (h : ∀ a ∈ u, P a.2) :
    ∀ a ∈ scale c u, P a.2 := by
  rintro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact h b hb
theorem low_support (u : Series A) : ∀ a ∈ low keep u, keep a.2 = true :=
  fun _ h => (List.mem_filter.mp h).2
theorem high_support (u : Series A) : ∀ a ∈ high keep u, keep a.2 = false := by
  intro a ha
  simpa using (List.mem_filter.mp ha).2
theorem approx_support (he : keep e = true) (K : ℕ) :
    ∀ a ∈ approx op keep e bias K, keep a.2 = true := by
  induction K with
  | zero => simpa [approx] using he
  | succ K ih =>
    intro a ha
    rcases List.mem_append.mp ha with ha|ha
    · exact ih _ ha
    · exact scale_support (fun a => keep a = true) _ _ (low_support keep _) _ ha
end GreenProjectedInverse

namespace GreenProjectedInverse

variable {A : Type*}
theorem norm_eval (f : A → ℂ) (u : Series A) {b : ℝ} (hb : ∀ a ∈ u, ‖f a.2‖ ≤ b) :
    ‖eval f u‖ ≤ mass u*b := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [eval_cons,mass_cons,add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb a (by simp)) (norm_nonneg _))
      (ih (fun x hx => hb x (by simp [hx]))))
variable (op : A → A → A) (keep : A → Bool) (e : A) (bias : Series A)
section
variable (f : A → ℂ)
private theorem eval_row_any (a : ℂ × A) (v : Series A) :
    eval f (row op a v) = a.1*eval (fun y => f (op a.2 y)) v := by
  induction v with
  | nil => simp [row]
  | cons x v ih => rcases x with ⟨c,x⟩; simp [row] at ih ⊢; rw [ih]; ring
theorem adjoint (u v : Series A) :
    eval f (mul op u v) = eval (fun y => eval (fun x => f (op x y)) u) v := by
  induction v with
  | nil => simp [mul]
  | cons y v ih => simp [mul,eval_row_any] at ih ⊢; rw [ih]
private theorem eval_low (v : Series A) :
    eval f (low keep v)=eval (fun x => if keep x then f x else 0) v := by
  induction v with
  | nil => rfl
  | cons x v ih => cases h : keep x.2 <;> simp [low,h] at ih ⊢ <;> exact ih
private theorem projected_adjoint (u v : Series A) :
    eval f (low keep (mul op u v)) =
      eval (fun y => eval (fun x => if keep (op x y) then f (op x y) else 0) u) v := by
  rw [eval_low,adjoint]
theorem tested_identity (K : ℕ) :
    eval f (approx op keep e bias K) +
      eval f (low keep (mul op bias (approx op keep e bias K))) =
      f e + (-1:ℂ)^K*eval f (power op keep e bias (K+1)) := by
  rw [projected_adjoint]
  induction K with
  | zero => simp [approx,power,projected_adjoint]
  | succ K ih =>
    rw [approx,eval_append,eval_scale,eval_append,eval_scale]
    change _ = f e+_*eval f (low keep (mul op bias (power op keep e bias (K+1))))
    rw [projected_adjoint,pow_succ (-1:ℂ) K]
    linear_combination ih
theorem geometric_bound {r : ℝ} (hr : 0 ≤ r) (h : r < 1) (K : ℕ) :
    (∑ i ∈ range (K+1), r^i) ≤ 1/(1-r) := by
  have h' := geom_sum_mul r (K+1)
  apply (le_div_iff₀ (by linarith)).mpr
  nlinarith [pow_nonneg hr (K+1)]
theorem tested_bound (K : ℕ) {r d : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (hb : mass bias ≤ r) (hd : 0 ≤ d) (hf : ∀ a, ‖f a‖ ≤ 1)
    (hh : ∀ a, keep a = false → ‖f a‖ ≤ d) :
    ‖eval f (approx op keep e bias K) + eval f (mul op bias (approx op keep e bias K)) - f e‖ ≤
      r^(K+1) + r/(1-r)*d := by
  let W := approx op keep e bias K
  let V := mul op bias W
  have h := tested_identity op keep e bias f K
  have hs := split_eval keep f V
  change eval f W+eval f (low keep V) = _ at h
  change ‖eval f W+eval f V-f e‖ ≤ _
  rw [show eval f W+eval f V-f e = (-1:ℂ)^K*eval f (power op keep e bias (K+1))+
      eval f (high keep V) by linear_combination h - hs]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  apply add_le_add
  · simpa using (norm_eval f _ (fun a _ => hf a.2)).trans
      (mul_le_mul_of_nonneg_right (mass_power op keep e bias hr hb (K+1)) zero_le_one)
  · apply (norm_eval f _ (fun a ha => hh _ (high_support keep V a ha))).trans
    apply mul_le_mul_of_nonneg_right _ hd
    calc mass (high keep V) ≤ mass V := (le_add_of_nonneg_left (mass_nonneg _)).trans_eq (split_mass keep V)
         _ = mass bias*mass W := mass_mul ..
         _ ≤ r*(1/(1-r)) := mul_le_mul hb
           ((mass_approx op keep e bias hr hb K).trans (geometric_bound hr hr1 K)) (mass_nonneg _) hr
         _ = _ := by ring
end
end GreenProjectedInverse

namespace GreenWeakSieve
open Matrix
open scoped Matrix.Norms.L2Operator
variable {ι ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
section
variable (F : Matrix ι ν ℂ)
theorem norm_sq_of_gram_rows {W : ℝ} (hW : 0 ≤ W)
    (rows : ∀ i, ∑ j, ‖(F*Fᴴ) i j‖ ≤ W) : ‖F‖^2 ≤ W := by
  cases isEmpty_or_nonempty ι with
  | inl => simpa [Subsingleton.elim F 0] using hW
  | inr =>
    let P := F*Fᴴ
    have hP := F.isHermitian_mul_conjTranspose_self.isSelfAdjoint
    obtain ⟨z,hz,he⟩ := spectrum.exists_nnnorm_eq_spectralRadius P
    rw [hP.spectralRadius_eq_nnnorm,ENNReal.coe_inj] at he
    have hnz : ‖z‖ = ‖P‖ := congrArg NNReal.toReal he
    have hz' : Module.End.HasEigenvalue P.toLin' z :=
      Module.End.HasEigenvalue.of_mem_spectrum (by simpa using hz)
    obtain ⟨i,hi⟩ := eigenvalue_mem_ball hz'
    rw [mem_closedBall_iff_norm] at hi
    have h := Fᴴ.l2_opNorm_conjTranspose_mul_self
    rw [conjTranspose_conjTranspose,l2_opNorm_conjTranspose] at h
    have heq : ‖P‖ = ‖F‖^2 := by simpa [sq] using h
    rw [←heq,←hnz]
    have ht := norm_add_le (z-P i i) (P i i)
    rw [sub_add_cancel] at ht
    have hs := sum_erase_add univ (fun j => ‖P i j‖) (mem_univ i)
    linarith [rows i]
theorem gram_bound (a : ν → ℂ) {B C : ℝ} (hB : 0≤B) (hC : 0≤C)
    (diag : ∀ i, ‖(F*Fᴴ) i i‖≤B) (off : ∀ i j, i≠j → ‖(F*Fᴴ) i j‖≤C) :
    (∑ i, ‖∑ n, F i n * a n‖^2) ≤ (B+Fintype.card ι*C)*(∑ n, ‖a n‖^2) := by
  have rows (i : ι) : ∑ j, ‖(F*Fᴴ) i j‖ ≤ B+Fintype.card ι*C := by
    rw [← sum_erase_add _ _ (mem_univ i)]
    have hc : (∑ j ∈ univ.erase i, ‖(F*Fᴴ) i j‖) ≤ Fintype.card ι*C := by
      apply (sum_le_sum (g:=fun _ => C) (fun j hj => off _ _ (ne_of_mem_erase hj).symm)).trans
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (univ.erase i).card_le_univ) hC
    linarith [diag i]
  let v := (EuclideanSpace.equiv ν ℂ).symm a
  have h := pow_le_pow_left₀ (norm_nonneg _) (F.l2_opNorm_mulVec v) 2
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq] at h
  exact h.trans (mul_le_mul_of_nonneg_right (norm_sq_of_gram_rows F (by positivity) rows)
    (sum_nonneg fun _ _ => sq_nonneg _))
end
end GreenWeakSieve

namespace GreenProjectedInverse
open Matrix
theorem gauss_norm_sq_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (e : AddChar (ZMod q) ℂ) (he : e.IsPrimitive) : ‖gaussSum χ e‖^2 ≤ (q:ℝ) := by
  classical
  let F : Matrix (ZMod q)ˣ (ZMod q) ℂ := of fun u n => e (n*u)
  have gram (u v : (ZMod q)ˣ) : (F*Fᴴ) u v = if u=v then (q:ℂ) else 0 := by
    change (∑ n : ZMod q, e (n*(u:ZMod q))*star (e (n*(v:ZMod q)))) = _
    simp only [Complex.star_def,←AddChar.map_neg_eq_conj,←AddChar.map_add_eq_mul,
      ←sub_eq_add_neg,←mul_sub,AddChar.sum_mulShift _ he]
    simp [sub_eq_zero,Units.val_inj]
  have mass : (∑ n : ZMod q, ‖χ n‖^2) = (Fintype.card (ZMod q)ˣ:ℝ) := by
    rw [←MulChar.sum_one_eq_card_units (R:=ZMod q) (R':=ℝ)]
    apply sum_congr rfl
    intro x _
    by_cases hx : IsUnit x
    · obtain ⟨u,rfl⟩ := hx; simp
    · simp [MulChar.map_nonunit _ hx]
  have shift (u : (ZMod q)ˣ) : ‖∑ n, F u n * χ n‖ = ‖gaussSum χ e‖ := by
    have h := gaussSum_mulShift_eq χ e u
    simpa [gaussSum,F,AddChar.mulShift_apply,mul_comm,norm_mul] using congrArg norm h
  have h := GreenWeakSieve.gram_bound F χ (Nat.cast_nonneg q) (le_refl (0:ℝ))
    (fun u => by simp [gram]) (fun u v huv => by simp [gram,huv])
  simp only [shift,mass,mul_zero,add_zero,sum_const,card_univ,nsmul_eq_mul] at h
  rw [mul_comm (q:ℝ)] at h
  exact (mul_le_mul_iff_right₀ (by positivity : (0:ℝ)<Fintype.card (ZMod q)ˣ)).mp h
def pullAdd {q M : ℕ} (h : q ∣ M) (e : AddChar (ZMod q) ℂ) : AddChar (ZMod M) ℂ :=
  e.compAddMonoidHom (ZMod.castHom h (ZMod q)).toAddMonoidHom
end GreenProjectedInverse

namespace GreenUnitAverage

theorem sum_units_ring {m : ℕ} [NeZero m] (F : ZMod m → ℂ) :
    ∑ z : (ZMod m)ˣ, F z = ∑ x : ZMod m, if IsUnit x then F x else 0 := by
  classical
  let U := (univ : Finset (ZMod m)).filter IsUnit
  let e : (ZMod m)ˣ ≃ {x : ZMod m // IsUnit x} :=
    ⟨fun u => ⟨_,u.isUnit⟩,fun x => x.2.unit,fun u => Units.ext (by simp),fun x => Subtype.ext x.2.unit_spec⟩
  calc _ = ∑ x : {x : ZMod m // IsUnit x}, F x.val := Fintype.sum_equiv e _ _ (fun _ => rfl)
       _ = ∑ x ∈ U, F x := (sum_subtype _ (fun x => by simp [U]) _).symm
       _ = _ := sum_filter _ _
end GreenUnitAverage

namespace GreenProjectedInverse
private theorem gt3 {p : ℕ} (hp : 4 ≤ p) : p^3 ≤ (p-1)^4 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [show 4+k-1=3+k by omega]
  ring_nf
  omega
private theorem totient_with_gcd (n : ℕ) :
    n^3 ≤ (Nat.gcd 6 n)^3 * n.totient^4 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp
  | prime_pow p n hp hn =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    let g := Nat.gcd 6 (p^(k+1))
    have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ (by decide)
    have hp1 : 1 ≤ p-1 := by have := hp.two_le; omega
    have step : p^3 ≤ g^3*(p-1)^4 := by
      by_cases hh : 4 ≤ p
      · exact (gt3 hh).trans (Nat.le_mul_of_pos_left _ (pow_pos hg0 _))
      · have h6 : p ∣ 6 := by
          have := hp.two_le
          rcases (show p=2 ∨ p=3 by omega) with rfl|rfl <;> decide
        have hg : p ≤ g := Nat.le_of_dvd hg0 (Nat.dvd_gcd h6 (dvd_pow_self _ (by omega)))
        exact (Nat.pow_le_pow_left hg _).trans (Nat.le_mul_of_pos_right _ (by positivity))
    have hk : (p^k)^3 ≤ (p^k)^4 := Nat.pow_le_pow_right (pow_pos hp.pos k) (by decide)
    rw [Nat.totient_prime_pow_succ hp]
    calc (p^(k+1))^3 = (p^k)^3*p^3 := by ring
         _ ≤ (p^k)^4 * (g^3*(p-1)^4) := Nat.mul_le_mul hk step
         _ = _ := by dsimp [g]; ring
  | coprime a b ha hb hc h₁ h₂ =>
    have hg : Nat.gcd 6 a * Nat.gcd 6 b ∣ Nat.gcd 6 (a*b) := Nat.dvd_gcd
      ((hc.gcd_both 6 6).mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left 6 a) (Nat.gcd_dvd_left 6 b))
      (Nat.mul_dvd_mul (Nat.gcd_dvd_right 6 a) (Nat.gcd_dvd_right 6 b))
    have hh := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left (a*b) (by decide : 0 < 6)) hg
    rw [Nat.totient_mul hc,mul_pow]
    calc _ ≤ ((Nat.gcd 6 a)^3 * a.totient^4)*((Nat.gcd 6 b)^3*b.totient^4) := Nat.mul_le_mul h₁ h₂
         _ = (Nat.gcd 6 a * Nat.gcd 6 b)^3 * (a.totient*b.totient)^4 := by ring
         _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hh _)
theorem totient_quarter (n : ℕ) : n^3 ≤ 216*n.totient^4 := by
  apply (totient_with_gcd n).trans
  apply Nat.mul_le_mul_right
  exact Nat.pow_le_pow_left (Nat.gcd_le_left n (by decide : 0 < 6)) 3
end GreenProjectedInverse

namespace GreenProjectedInverse

theorem push_average {G H : Type*} [CommGroup G] [CommGroup H] [Fintype G] [Fintype H]
    (π : G →* H) (hπ : Function.Surjective π) (f : H → ℂ) :
    (∑ x : G, f (π x))/(Fintype.card G : ℂ) = (∑ y : H, f y)/(Fintype.card H : ℂ) := by
  classical
  have ha (y : H) : ∑ x : G, f (π x * y) = ∑ x : G, f (π x) := by
    obtain ⟨z,rfl⟩ := hπ y
    apply Fintype.sum_equiv (Equiv.mulRight z)
    intro x; simp
  have hb (x : G) : ∑ y : H, f (π x * y) = ∑ y : H, f y  := by
    exact Fintype.sum_equiv (Equiv.mulLeft (π x)) _ _ (fun _ => rfl)
  apply (div_eq_div_iff (by exact_mod_cast Fintype.card_ne_zero) (by exact_mod_cast Fintype.card_ne_zero)).mpr
  calc _ = ∑ y : H, ∑ x : G, f (π x * y) := by simp only [ha,sum_const,card_univ,nsmul_eq_mul]; ring
       _ = ∑ x : G, ∑ y : H, f (π x * y) := sum_comm
       _ = _ := by simp only [hb,sum_const,card_univ,nsmul_eq_mul]; ring
theorem gauss_units {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n) (e : AddChar (ZMod n) ℂ) :
    gaussSum χ e = ∑ u : (ZMod n)ˣ, χ u * e u := by
  classical
  rw [gaussSum,GreenUnitAverage.sum_units_ring (fun x : ZMod n => χ x * e x)]
  apply sum_congr rfl
  intro x _
  by_cases h : IsUnit x
  · simp [h]
  · simp [h,MulChar.map_nonunit _ h]
section
variable {q M : ℕ} [NeZero q] [NeZero M]
theorem normalized_gauss_lift (h : q∣M)
    (χ : DirichletCharacter ℂ q) (e : AddChar (ZMod q) ℂ) :
    gaussSum (changeLevel h χ) (pullAdd h e)/(M.totient:ℂ) =
      gaussSum χ e/(q.totient:ℂ) := by
  rw [gauss_units,gauss_units,← ZMod.card_units_eq_totient,← ZMod.card_units_eq_totient]
  convert push_average (ZMod.unitsMap h) (ZMod.unitsMap_surjective h) (fun u => χ u * e u) using 2
  apply sum_congr rfl; intro u _
  rw [changeLevel_eq_cast_of_dvd,ZMod.unitsMap_val]
  rfl
theorem large_conductor_bound (h : q∣M)
    (χ : DirichletCharacter ℂ M) (e : AddChar (ZMod q) ℂ) (he : e.IsPrimitive) :
    (χ.conductor:ℝ) * ‖gaussSum χ (pullAdd h e)/(M.totient:ℂ)‖^4 ≤ 216 := by
  by_cases hz : gaussSum χ (pullAdd h e) = 0
  · simp [hz]
  have hzero : (pullAdd h e).mulShift (q : ZMod M) = 1 := by
    ext x
    change e (ZMod.castHom h (ZMod q) ((q:ZMod M)*x)) = 1
    rw [map_mul,map_natCast,ZMod.natCast_self,zero_mul,AddChar.map_zero_eq_one]
  have hfac := factorsThrough_of_gaussSum_ne_zero _ h hzero hz
  have hcond : (χ.conductor:ℝ) ≤ q := by exact_mod_cast Nat.sInf_le hfac
  let ψ := hfac.χ₀
  have hχ : χ = changeLevel h ψ := hfac.eq_changeLevel
  rw [hχ,normalized_gauss_lift,← hχ]
  have hn := gauss_norm_sq_le ψ e he
  have hq : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have ht : (q:ℝ)^3 ≤ 216*(q.totient:ℝ)^4 := by exact_mod_cast totient_quarter q
  rw [norm_div,Complex.norm_natCast,div_pow,mul_div_assoc',div_le_iff₀ (pow_pos hq 4)]
  calc _ ≤ (q:ℝ) * ((q:ℝ)^2) := by
             gcongr
             calc ‖gaussSum ψ e‖^4 = (‖gaussSum ψ e‖^2)^2 := by ring
                  _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) hn 2
       _ = (q:ℝ)^3 := by ring
       _ ≤ _ := ht
end
end GreenProjectedInverse

namespace GreenMellin
open Set intervalIntegral Complex
def oscillation (t b x : ℝ) := Complex.exp ((t*Real.log x + b*x : ℝ)*I)
private theorem oscillation_deriv (t b : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (oscillation t b) (oscillation t b x*((t/x+b:ℝ)*I)) x := by
  have h : HasDerivAt (fun y => t*Real.log y+b*y) (t/x+b) x := by
    convert ((Real.hasDerivAt_log hx.ne').const_mul t).add ((hasDerivAt_id x).const_mul b) using 1 <;> first | rfl | simp [div_eq_mul_inv]
  unfold oscillation
  simpa only [ofReal_add,ofReal_mul] using ((h.ofReal_comp.mul_const I).cexp)
section
variable (y : ℝ)
private def damp := y/(1+y^2)
private def slope := (1-y^2)/(1+y^2)^2
private theorem damp_deriv : HasDerivAt damp (slope y) y := by
  apply ((hasDerivAt_id y).div (((hasDerivAt_id y).pow 2).const_add 1) (by change 1+y^2≠0; positivity)).congr_deriv
  dsimp [slope]; ring
private theorem damp_bound : |damp y| ≤ 1 := by
  rw [damp,abs_div,abs_of_pos (by positivity : 0<1+y^2),div_le_one (by positivity),abs_le]
  constructor <;> nlinarith [sq_nonneg (y+1/2),sq_nonneg (y-1/2)]
private theorem slope_bound : |slope y| ≤ 1/(1+y^2) := by
  have hp : 0<1+y^2 := by positivity
  rw [slope,abs_div,abs_of_pos (sq_pos_of_pos hp),div_le_div_iff₀ (sq_pos_of_pos hp) hp]
  have he : |1-y^2|≤1+y^2 := abs_le.mpr ⟨by linarith,by linarith [sq_nonneg y]⟩
  nlinarith only [mul_le_mul_of_nonneg_right he hp.le]
end
def amplitude (p X x : ℝ) := Real.exp (p*(Real.log X-Real.log x))
theorem amp_deriv (p X : ℝ) {x : ℝ} (hx : 0<x) :
    HasDerivAt (amplitude p X) (-(p/x*amplitude p X x)) x := by
  apply ((((Real.hasDerivAt_log hx.ne').const_sub _).const_mul p).exp).congr_deriv
  dsimp [amplitude]; ring
theorem amp_bounds {p X x : ℝ} (hp : 0≤p) (hX : 0<X) (hx : X≤x) :
    amplitude p X x ∈ Set.Icc 0 1 := ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos hp (sub_nonpos.mpr (Real.log_le_log hX hx)))⟩
section
variable {X a b t p : ℝ} (u : ℝ) (hp : 0≤p) (hX : 0<X) (ha : X≤a) (hab : a≤b)
include X a b t p u hp hX ha hab
theorem dyadic_positive
    (ht : 1≤t) :
    ‖∫ x in a..b, (amplitude p X x:ℂ)*oscillation t u x‖ ≤ 24*b/Real.sqrt t := by
  have hb := hX.trans_le (ha.trans hab)
  let l := Real.sqrt t/b
  have hl : 0<l := div_pos (Real.sqrt_pos.mpr (by linarith)) hb
  have hl2 : l^2*b^2=t := by dsimp [l]; rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hb.ne'),Real.sq_sqrt (by linarith)]
  let y (x : ℝ) := (t/x+u)/l
  let r (x : ℝ) := (t/x^2)/l
  let f := oscillation t u
  let A := amplitude p X
  let m (x : ℝ) := p/x*A x
  let g (x : ℝ) := (A x:ℂ)*f x
  let c (x : ℝ) := f x*(damp (y x)/l:ℝ)*I
  let P (x : ℝ) := (∫ z in a..x,g z)+(A x:ℂ)*c x
  let B (x : ℝ) := (1+A a-A x + 5*(Real.arctan (y a)-Real.arctan (y x)))/l
  let G (x : ℝ) := f x*((1/(1+(y x)^2):ℝ) - ((slope (y x)*r x/l:ℝ):ℂ)*I)
  let D (x : ℝ) := (5/l) * (r x/(1+(y x)^2))
  have hy (x : ℝ) (hx : 0<x) : HasDerivAt y (-r x) x := by
    apply (((hasDerivAt_const x t).div (hasDerivAt_id x) hx.ne').add_const u |>.div_const l).congr_deriv
    dsimp [r]; ring
  have hf (x : ℝ) (hx : 0<x) := oscillation_deriv t u hx
  have fn (x : ℝ) : ‖f x‖=1 := by simp [f,oscillation,norm_exp]
  have amp {x : ℝ} (hx : X≤x) : A x ∈ Set.Icc 0 1 :=
    amp_bounds hp hX hx
  have dC (x : ℝ) (hx0 : 0<x) : HasDerivAt c (G x-f x) x := by
    apply (((hf x hx0).mul (((damp_deriv (y x)).comp x (hy x hx0)).div_const l).ofReal_comp).mul_const I).congr_deriv
    have hyid : t/x+u=l*y x := by dsimp [y]; field_simp
    change (f x*((t/x+u:ℝ)*I)*((damp (y x)/l:ℝ):ℂ)+f x*((slope (y x)* -r x/l:ℝ):ℂ))*I = _
    rw [hyid]; dsimp only [G,damp]; push_cast
    have hI := I_mul_I
    field_simp [show (l:ℂ)≠0 by exact_mod_cast hl.ne', show (1+((y x:ℝ):ℂ)^2)≠0 by exact_mod_cast (by positivity : (1+(y x)^2:ℝ)≠0)]
    linear_combination (norm := ring_nf) f x*(y x:ℂ)^2*l*hI
  let V (x : ℝ) := (A x:ℂ)*G x-(m x:ℂ)*c x
  let W (x : ℝ) := D x+m x/l
  have dP (x : ℝ) (hx : x∈Icc a b) : HasDerivAt P (V x) x := by
    have hgf {z : ℝ} (hz : 0<z) : ContinuousAt g z :=
      (amp_deriv p X hz).ofReal_comp.continuousAt.mul (hf z hz).continuousAt
    have hx0 := hX.trans_le (ha.trans hx.1)
    have ci : IntervalIntegrable g volume a x := (show ContinuousOn g (Icc a x) from
      fun z hz ↦ (hgf (hX.trans_le (ha.trans hz.1))).continuousWithinAt).intervalIntegrable_of_Icc hx.1
    have hF := integral_hasDerivAt_right ci (show Measurable g by unfold g A amplitude f oscillation; fun_prop).stronglyMeasurable.stronglyMeasurableAtFilter (hgf hx0)
    apply (hF.add ((amp_deriv p X hx0).ofReal_comp.mul (dC x hx0))).congr_deriv
    change (A x:ℂ)*f x + (((-m x:ℝ):ℂ)*c x+(A x:ℂ)*(G x-f x)) = _ 
    dsimp only [V]; push_cast; ring
  have dB (x : ℝ) (hx : 0<x) : HasDerivAt B (W x) x := by
    apply (((((amp_deriv p X hx).const_sub (1+A a)).add (((hy x hx).arctan.const_sub _).const_mul _))).div_const l).congr_deriv
    dsimp [W,D,m,A]; ring
  have bd (x : ℝ) (hx : x∈Icc a b) : ‖G x‖ ≤ D x := by
    have hx0 := hX.trans_le (ha.trans hx.1)
    have hx2 := pow_le_pow_left₀ hx0.le hx.2 2
    have hr : 0<r x := by dsimp [r]; positivity
    have hh : l ≤ 4*r x := by
      change l ≤ 4*(t/x^2/l)
      rw [show 4*(t/x^2/l)=(4*t)/(x^2*l) by ring,le_div_iff₀ (mul_pos (sq_pos_of_pos hx0) hl)]
      nlinarith only [mul_le_mul_of_nonneg_left hx2 (sq_nonneg l),hl2]
    dsimp only [G]
    rw [norm_mul,fn,one_mul]
    apply (norm_sub_le ..).trans
    simp only [norm_mul,norm_I,mul_one,norm_real,Real.norm_of_nonneg (by positivity : 0≤1/(1+(y x)^2)),
      Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos hr,abs_of_pos hl]
    have h := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp (slope_bound (y x))) hr.le
    dsimp only [D]
    field_simp [hl.ne',show (1+(y x)^2:ℝ)≠0 by positivity]
    nlinarith only [h,hh]
  have cor (x : ℝ) : ‖c x‖≤1/l := by
    simp only [c,norm_mul,norm_I,mul_one,fn,one_mul,norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hl]
    exact div_le_div_of_nonneg_right (damp_bound _) hl.le
  have weighted (x : ℝ) (hx : x∈Icc a b) : ‖V x‖≤W x := by
    have aa := amp (ha.trans hx.1)
    have hm : 0 ≤ m x := mul_nonneg (div_nonneg hp (hX.trans_le (ha.trans hx.1)).le) aa.1
    apply (norm_sub_le ..).trans
    simp only [norm_mul,norm_real,Real.norm_of_nonneg aa.1,Real.norm_of_nonneg hm]
    simpa only [mul_one_div] using add_le_add ((mul_le_of_le_one_left (norm_nonneg _) aa.2).trans (bd x hx))
      (mul_le_mul_of_nonneg_left (cor x) hm)
  have acor (x : ℝ) (hx : X≤x) : ‖(A x:ℂ)*c x‖≤1/l := by
    rw [norm_mul,norm_real,Real.norm_of_nonneg (amp hx).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (amp hx).2).trans (cor _)
  have initial : ‖P a‖≤B a := by simpa [P,B] using acor a ha
  have hh := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (fun x hx ↦ (dP x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (dP x (Ico_subset_Icc_self hx)).hasDerivWithinAt) initial
    (fun x hx ↦ (dB x (hX.trans_le (ha.trans hx.1))).continuousAt.continuousWithinAt)
    (fun x hx ↦ (dB x (hX.trans_le (ha.trans hx.1))).hasDerivWithinAt)
    (fun x hx ↦ weighted x (Ico_subset_Icc_self hx)) (right_mem_Icc.mpr hab)
  have HB : B b ≤ (2+5*Real.pi)/l := by
    apply div_le_div_of_nonneg_right _ hl.le
    linarith [(amp ha).2,(amp (ha.trans hab)).1,Real.arctan_lt_pi_div_two (y a),Real.neg_pi_div_two_lt_arctan (y b)]
  have tri := norm_sub_le (P b) ((A b:ℂ)*c b)
  simp only [P,add_sub_cancel_right] at tri
  apply tri.trans ((add_le_add (hh.trans HB) (acor b (ha.trans hab))).trans _)
  have he : 24*b/Real.sqrt t=24/l := by dsimp only [l]; rw [div_div_eq_mul_div]
  rw [he,←add_div]
  exact div_le_div_of_nonneg_right (by linarith [Real.pi_lt_four]) hl.le
theorem dyadic_envelope
    (ht : 1≤|t|) :
    ‖∫ x in a..b, (amplitude p X x:ℂ)*oscillation t u x‖ ≤ 24*b/Real.sqrt |t| := by
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h] at ht ⊢
    exact dyadic_positive _ hp hX ha hab ht
  rw [abs_of_nonpos h] at ht ⊢
  have H := dyadic_positive (-u) hp hX ha hab ht
  have he (x : ℝ) : oscillation (-t) (-u) x = (starRingEnd ℂ) (oscillation t u x) := by
    unfold oscillation
    rw [← exp_conj, map_mul, conj_I, conj_ofReal]
    congr 1
    push_cast
    ring
  rw [intervalIntegral.integral_of_le hab] at H ⊢
  have he' (x : ℝ) : (amplitude p X x:ℂ)*oscillation (-t) (-u) x =
      (starRingEnd ℂ) ((amplitude p X x:ℂ)*oscillation t u x) := by rw [he,map_mul,conj_ofReal]
  simp_rw [he'] at H
  rw [integral_conj,norm_conj] at H
  exact H
end
theorem oscillation_hasDerivAt (t u : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (oscillation t u) (oscillation t u x*((t/x+u:ℝ)*I)) x := oscillation_deriv t u hx
end GreenMellin

namespace GreenProjectedInverse
open Set
structure Envelope (X : ℝ) where
  rate : NNReal
def Envelope.val {X : ℝ} (a : Envelope X) (x : ℝ) : ℝ :=
  Real.exp ((a.rate:ℝ)*(Real.log X - Real.log x))
def Envelope.unit (X : ℝ) : Envelope X := ⟨0⟩
def Envelope.mul {X : ℝ} (a b : Envelope X) : Envelope X := ⟨a.rate+b.rate⟩
structure Atom (M : ℕ) (X : ℝ) where
  character : DirichletCharacter ℂ M
  height : ℝ
  envelope : Envelope X
namespace Atom
variable {M : ℕ} {X : ℝ}
def unit (M : ℕ) (X : ℝ) : Atom M X := ⟨1,0,Envelope.unit X⟩
def product (a b : Atom M X) : Atom M X :=
  ⟨a.character*b.character,a.height+b.height,a.envelope.mul b.envelope⟩
section
variable (x : ℝ) (u : (ZMod M)ˣ)
include x u
def value (a : Atom M X) : ℂ :=
  (a.envelope.val x : ℂ)*GreenMellin.oscillation a.height 0 x*a.character u
theorem value_unit : value x u (unit M X) = 1 := by
  simp [value,unit,Envelope.unit,Envelope.val,GreenMellin.oscillation,MulChar.one_apply u.isUnit]
theorem value_product (a b : Atom M X) :
    value x u (product a b) = value x u a * value x u b := by
  have h : GreenMellin.oscillation (a.height+b.height) 0 x =
      GreenMellin.oscillation a.height 0 x * GreenMellin.oscillation b.height 0 x := by
    unfold GreenMellin.oscillation
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  simp [value,product,Envelope.mul,Envelope.val,add_mul,Real.exp_add,h,MulChar.mul_apply]; ring
end
def keep (Q : ℕ) (H : ℝ) (a : Atom M X) : Bool := decide (a.character.conductor ≤ Q ∧ |a.height| ≤ H)
def arch (l u β : ℝ) (a : Atom M X) : ℂ :=
  ∫ x in l..u, (a.envelope.val x:ℂ)*GreenMellin.oscillation a.height β x
section
variable {q : ℕ} [NeZero M]
section
variable (h : q∣M) (e : AddChar (ZMod q) ℂ)
include h e
def haar (a : Atom M X) : ℂ :=
  gaussSum a.character (pullAdd h e)/(M.totient:ℂ)
def kernel (l u β : ℝ) (a : Atom M X) :=
  haar h e a * (arch l u β a / (u:ℂ))
theorem haar_norm_le_one (a : Atom M X) :
    ‖haar h e a‖ ≤ 1 := by
  have hpos : (0:ℝ) < M.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos M)
  rw [haar,norm_div,Complex.norm_natCast,div_le_one hpos,gauss_units]
  apply (norm_sum_le _ _).trans
  simp [norm_mul,unit_norm_eq_one,AddChar.norm_apply,ZMod.card_units_eq_totient]
end
theorem arch_norm_le {l u : ℝ} (β : ℝ) (a : Atom M X) (hX : 0<X) (hl : X ≤ l) (hlu : l ≤ u) :
    ‖arch l u β a‖ ≤ u := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := l) (b := u) (C := 1)
    (f := fun x => (a.envelope.val x : ℂ)*GreenMellin.oscillation a.height β x) (fun x hx => by
      rw [uIoc_of_le hlu] at hx
      have hb : a.envelope.val x ∈ Set.Icc 0 1 := GreenMellin.amp_bounds a.envelope.rate.2 hX (hl.trans hx.1.le)
      simp [norm_mul,GreenMellin.oscillation,Complex.norm_exp,Real.norm_of_nonneg hb.1,hb.2])
  rw [abs_of_nonneg (sub_nonneg.mpr hlu)] at h
  exact h.trans (by linarith)
theorem kernel_trivial (h : q∣M) (e : AddChar (ZMod q) ℂ) {l u : ℝ}
    (β : ℝ) (a : Atom M X) (hX : 0 < X) (hl : X ≤ l) (hlu : l ≤ u) :
    ‖kernel h e l u β a‖ ≤ 1 := by
  have hu0 := hX.trans_le (hl.trans hlu)
  rw [kernel,norm_mul,norm_div,Complex.norm_real,Real.norm_of_nonneg ((hX.trans_le (hl.trans hlu)).le)]
  exact mul_le_one₀ (haar_norm_le_one h e a) (by positivity) ((div_le_one (hX.trans_le (hl.trans hlu))).mpr (arch_norm_le β a hX hl hlu))
end
theorem high_character {q : ℕ} [NeZero q] [NeZero M] (h : q∣M) (e : AddChar (ZMod q) ℂ)
    (he : e.IsPrimitive) (a : Atom M X) {Q : ℕ} {d : ℝ} (hQ : 0 < Q) (hd : 0 ≤ d)
    (hbudget : 216 ≤ (Q:ℝ)*d^4) (hc : Q < a.character.conductor) : ‖haar h e a‖ ≤ d := by
  have h₁ := large_conductor_bound h a.character e he
  have h₂ : (Q:ℝ)*‖haar h e a‖^4 ≤ 216 := (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hc.le) (pow_nonneg (norm_nonneg _) 4)).trans h₁
  have hh := (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hQ : (0:ℝ)<Q)).mp (h₂.trans hbudget)
  exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) hd hh
end Atom
end GreenProjectedInverse

namespace GreenProjectedInverse.Atom
open Set
variable {M q : ℕ} [NeZero M] [NeZero q] {X : ℝ}
theorem high_height (β : ℝ) (a : Atom M X) {l u H d : ℝ}
    (hX : 1 < X) (hl : X ≤ l) (hlu : l ≤ u)
    (hH : 1 ≤ H) (hd : 0 ≤ d) (hb : 24 ≤ d*Real.sqrt H) (ht : H < |a.height|) :
    ‖arch l u β a/(u:ℂ)‖ ≤ d := by
  have hX0 := zero_lt_one.trans hX
  have hu0 := hX0.trans_le (hl.trans hlu)
  have h := GreenMellin.dyadic_envelope β a.envelope.rate.2 hX0 hl hlu (hH.trans ht.le)
  change ‖arch l u β a‖ ≤ _ at h
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hu0.le,div_le_iff₀ hu0]
  apply h.trans
  apply (div_le_iff₀ (Real.sqrt_pos.mpr (by linarith))).mpr
  have h₁ := hb.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.le) hd)
  calc 24*u ≤ (d*Real.sqrt |a.height|)*u := mul_le_mul_of_nonneg_right h₁ hu0.le
       _ = _ := by ring
section
variable (h : q∣M) (e : AddChar (ZMod q) ℂ) (he : e.IsPrimitive)
include h e he
theorem discarded_atom
    {l u H d : ℝ} (β : ℝ) {Q : ℕ} (hX : 1 < X) (hl : X ≤ l) (hlu : l ≤ u)
    (hQ : 0 < Q) (hH : 1 ≤ H) (hd : 0 ≤ d)
    (hc : 216 ≤ (Q:ℝ)*d^4) (ht : 24 ≤ d*Real.sqrt H)
    (a : Atom M X) (ha : keep Q H a = false) :
    ‖kernel h e l u β a‖ ≤ d := by
  have hX0 := zero_lt_one.trans hX
  have hu0 := hX0.trans_le (hl.trans hlu)
  rw [kernel,norm_mul]
  by_cases high : Q < a.character.conductor
  · apply (mul_le_mul (high_character h e he a hQ hd hc high) _ (norm_nonneg _) hd).trans_eq (mul_one _)
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hu0.le,div_le_one hu0]
    exact arch_norm_le β a hX0 hl hlu
  · have htime : H < |a.height| := by
      by_contra! hn
      simp [keep,le_of_not_gt high,hn] at ha
    exact (mul_le_mul (haar_norm_le_one h e a) (high_height β a hX hl hlu hH hd ht htime)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
theorem model_approximation
    {l u H d r : ℝ} (β : ℝ) {Q : ℕ} (hX : 1 < X) (hl : X ≤ l) (hlu : l ≤ u)
    (hQ : 0 < Q) (hH : 1 ≤ H) (hd : 0 ≤ d)
    (hc : 216 ≤ (Q:ℝ)*d^4) (ht : 24 ≤ d*Real.sqrt H)
    (R : Series (Atom M X)) (hr : 0 ≤ r) (hr1 : r < 1) (hR : mass R ≤ r) (K : ℕ) :
    let S := approx product (keep Q H) (unit M X) R K
    let F := kernel h e l u β
    ‖eval F S+eval F (mul product R S)-F (unit M X)‖ ≤ r^(K+1)+r/(1-r)*d :=
  tested_bound product (keep Q H) (unit M X) R _ K hr hr1 hR hd
    (fun a => kernel_trivial h e β a (zero_lt_one.trans hX) hl hlu)
    (discarded_atom h e he β hX hl hlu hQ hH hd hc ht)
end
end GreenProjectedInverse.Atom

namespace GreenProjectedInverse
def decay (σ x : ℝ) : ℝ := x^(-σ)
def zeroEnvelope {X σ : ℝ} (_ : 1<X) (hσ : 0≤σ) : Envelope X := ⟨⟨σ,hσ⟩⟩
theorem zeroEnvelope_val {X x σ : ℝ} (hX : 1<X) (hσ : 0≤σ) (hx : 0<x) :
    (zeroEnvelope hX hσ).val x = decay σ x / decay σ X := by
  rw [decay,decay,Real.rpow_def_of_pos hx,Real.rpow_def_of_pos (zero_lt_one.trans hX),← Real.exp_sub]
  change Real.exp (σ*(Real.log X-Real.log x)) = _
  congr 1; ring
end GreenProjectedInverse

namespace GreenProjectedInverse.Atom
open Set GreenMellin
variable {M q : ℕ} [NeZero M] {X : ℝ}
theorem phase_product (t β x : ℝ) : GreenMellin.oscillation t 0 x * GreenMellin.oscillation 0 β x =
    oscillation t β x := by
  unfold GreenMellin.oscillation
  rw [← Complex.exp_add]
  congr 1; push_cast; ring
theorem phase_continuous {l u : ℝ} (t β : ℝ) (hl : 0 < l) :
    ContinuousOn (oscillation t β) (Icc l u) := by
  exact fun x hx => (oscillation_hasDerivAt t β (hl.trans_le hx.1)).continuousAt.continuousWithinAt
section
variable {M : ℕ} {X a b : ℝ}
theorem value_cont (ha : 1<a) (v : Atom M X) (u : (ZMod M)ˣ) :
    ContinuousOn (fun x => Atom.value x u v) (Icc a b) := by
  intro x hx
  have hp := zero_lt_one.trans_le (ha.le.trans hx.1)
  exact (((amp_deriv v.envelope.rate X hp).ofReal_comp.mul
    (oscillation_hasDerivAt v.height 0 hp)).mul_const _).continuousAt.continuousWithinAt
theorem eval_cont (ha : 1<a) (Z : Series (Atom M X)) (u : (ZMod M)ˣ) :
    ContinuousOn (fun x => eval (Atom.value x u) Z) (Set.Icc a b) := by
  induction Z with
  | nil => exact continuousOn_const
  | cons w Z ih => exact (continuousOn_const.mul (value_cont ha w.2 u)).add ih
end
theorem integral_rows {l u : ℝ} (ha : 1<l) (hlu : l≤u) (s : Series (Atom M X))
    (H : (ZMod M)ˣ→ℂ) (G : (ZMod M)ˣ→ℝ→ℂ) (hG : ∀ z, ContinuousOn (G z) (Icc l u)) (c : ℂ) :
    (∑ z : (ZMod M)ˣ, H z*∫ x in l..u, G z x*eval (value x z) s)/c =
      eval (fun v => (∑ z : (ZMod M)ˣ, H z*∫ x in l..u, G z x*value x z v)/c) s := by
  induction s with
  | nil => simp
  | cons w s ih =>
    have pt (z : (ZMod M)ˣ) : (∫ x in l..u,G z x*eval (value x z) (w::s)) =
        w.1*(∫ x in l..u,G z x*value x z w.2)+(∫ x in l..u,G z x*eval (value x z) s) := by
      have A : IntervalIntegrable (fun x => w.1*(G z x*value x z w.2)) volume l u :=
        (continuousOn_const.mul ((hG z).mul (value_cont ha w.2 z))).intervalIntegrable_of_Icc hlu
      have B := ((hG z).mul (eval_cont ha s z)).intervalIntegrable_of_Icc (μ:=volume) hlu
      change IntervalIntegrable (fun x => G z x*eval (value x z) s) volume l u at B
      rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add A B]
      apply intervalIntegral.integral_congr; intro x _; dsimp only; rw [eval_cons]; ring
    rw [eval_cons,←ih]
    simp_rw [pt,mul_add]
    rw [sum_add_distrib,add_div]
    congr 1; rw [←mul_div_assoc,mul_sum]
    congr 1; apply sum_congr rfl; intros; ring
theorem tested_integral (s : Series (Atom M X)) (h : q∣M) (e : AddChar (ZMod q) ℂ)
    {l u : ℝ} (β : ℝ) (hX : 1 < X) (hl : X ≤ l) (hlu : l ≤ u) :
    eval (kernel h e l u β) s =
    (∑ z : (ZMod M)ˣ, pullAdd h e z * ∫ x in l..u,
      eval (value x z) s * oscillation 0 β x)/((M.totient:ℂ)*(u:ℂ)) := by
  let G := oscillation 0 β
  have ex := integral_rows (X:=X) (hX.trans_le hl) hlu s (fun z => pullAdd h e z) (fun _ => G)
    (fun _ => phase_continuous _ _ (by linarith)) ((M.totient:ℂ)*u)
  simp_rw [mul_comm (G _)] at ex
  rw [ex]
  congr 1; funext v
  have hi (z : (ZMod M)ˣ) : (∫ x in l..u,value x z v*G x) = v.character z*arch l u β v := by
    rw [arch,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro x _; dsimp only [value,G]; rw [←phase_product v.height β x]; ring
  simp_rw [hi]
  simp only [kernel,haar,gauss_units,div_eq_mul_inv,mul_inv_rev,sum_mul]
  apply sum_congr rfl; intro z _; ring
end GreenProjectedInverse.Atom

section
namespace LeanLab.PNTPort.LargeSieve
open Complex Real
/-- `e x = exp(2πix)`. -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp (I * ((2 * π * x : ℝ) : ℂ))
/-- Distance from `x` to the nearest integer. -/
noncomputable def dist0 (x : ℝ) : ℝ := |x - round x|
lemma dist0_nonneg (x : ℝ) : 0 ≤ dist0 x := abs_nonneg _
lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
lemma e_neg (x : ℝ) : e (-x) = (starRingEnd ℂ) (e x) := by
  unfold e
  rw [← exp_conj, map_mul, conj_I, conj_ofReal]
  congr 1
  push_cast
  ring
lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  rw [mul_comm]
  exact norm_exp_ofReal_mul_I _
lemma e_int (z : ℤ) : e z = 1 := by
  unfold e
  rw [show I * ((2 * π * (z : ℝ) : ℝ) : ℂ) = (z : ℂ) * (2 * π * I) by push_cast; ring]
  exact exp_int_mul_two_pi_mul_I z
lemma e_sub_round (x : ℝ) : e (x - round x) = e x := by
  rw [sub_eq_add_neg, e_add, show (-(round x : ℝ)) = ((-round x : ℤ) : ℝ) by push_cast; ring,
    e_int, mul_one]
lemma e_nat_mul (k : ℕ) (x : ℝ) : e (k * x) = e x ^ k := by
  unfold e
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring
/-- `|sin(πt)| ≥ 2|t|` for `|t| ≤ 1/2`. -/
lemma two_abs_le_abs_sin {t : ℝ} (ht : |t| ≤ 1 / 2) : 2 * |t| ≤ |Real.sin (π * t)| := by
  have h := mul_le_sin (x:=π*|t|) (by positivity) (by nlinarith [pi_pos])
  rw [div_mul_eq_mul_div, mul_left_comm, mul_div_cancel_left₀ _ pi_ne_zero] at h
  rcases le_or_gt 0 t with ht'|ht' <;> simp_all [abs_of_nonneg,abs_of_neg,mul_neg,Real.sin_neg] <;> grind [le_abs_self,neg_le_abs]
lemma four_dist0_le (θ : ℝ) : 4 * dist0 θ ≤ ‖e θ - 1‖ := by
  rw [← e_sub_round]
  set t := θ - round θ with ht
  have hb : |t| ≤ 1 / 2 := abs_sub_round θ
  unfold e
  rw [norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_two]
  have := two_abs_le_abs_sin hb
  rw [show 2 * π * t / 2 = π * t by ring]
  unfold dist0
  rw [← ht]
  linarith
end LeanLab.PNTPort.LargeSieve
namespace LeanLab.PNTPort.BV
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
/-- Λ cut to `n ≤ u`. -/
noncomputable def vF (u : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ u then Λ n else 0, by simp⟩
/-- Λ cut to `u < n`. -/
noncomputable def vF' (u : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if u < n then Λ n else 0, by simp⟩
/-- μ cut to `n ≤ v`. -/
noncomputable def vG (v : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ v then (μ n : ℝ) else 0, by simp⟩
@[simp] lemma vF_apply (u n : ℕ) : vF u n = if n ≤ u then Λ n else 0 := rfl
@[simp] lemma vF'_apply (u n : ℕ) : vF' u n = if u < n then Λ n else 0 := rfl
@[simp] lemma vG_apply (v n : ℕ) : vG v n = if n ≤ v then (μ n : ℝ) else 0 := rfl
lemma af_sub_apply (f g : ArithmeticFunction ℝ) (n : ℕ) : (f - g) n = f n - g n := by
  rw [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply, sub_eq_add_neg]
lemma vF_add_vF' (u : ℕ) : vF u + vF' u = Λ := by
  ext n
  simp only [ArithmeticFunction.add_apply, vF_apply, vF'_apply]
  by_cases h : n ≤ u
  · simp [h, not_lt.mpr h]
  · simp [h, not_le.mp h]
/-- The ring identity behind Vaughan's identity. -/
lemma vaughan_ring (u v : ℕ) :
    (Λ : ArithmeticFunction ℝ) =
      vF u - vF u * vG v * (ζ : ArithmeticFunction ℝ) + vG v * log
        + (vF' u - vF' u * ((ζ : ArithmeticFunction ℝ) * vG v)) := by
  rw [← vonMangoldt_mul_zeta, ← vF_add_vF' u]
  ring
section
variable (v k : ℕ)
/-- `(ζ * G)(k)` as a sum over divisors. -/
lemma zeta_mul_vG_apply :
    ((ζ : ArithmeticFunction ℝ) * vG v) k =
      ∑ d ∈ k.divisors, (if d ≤ v then (μ d : ℝ) else 0) := by
  rw [coe_zeta_mul_apply]
  rfl
/-- For `1 ≤ k ≤ v`, the truncated Möbius sum equals `[k = 1]`. -/
lemma trunc_moebius_sum_of_le (hk : k ≤ v) :
    ∑ d ∈ k.divisors, (if d ≤ v then (μ d : ℝ) else 0) = if k = 1 then 1 else 0 := by
  have h : ∀ d ∈ k.divisors, (if d ≤ v then (μ d : ℝ) else 0) = (μ : ArithmeticFunction ℝ) d := by
    intro d hd
    have hdk : d ≤ k := Nat.divisor_le hd
    simp only [hdk.trans hk, ite_true, intCoe_apply]
  rw [Finset.sum_congr rfl h, ← coe_mul_zeta_apply, coe_moebius_mul_coe_zeta, one_apply]
/-- The easy bound on the truncated Möbius sum. -/
theorem abs_trunc_moebius_sum_le :
    |∑ d ∈ k.divisors, (if d ≤ v then (μ d : ℝ) else 0)| ≤ k.divisors.card := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum (g:=fun _ ↦ (1:ℝ)) (fun d _ ↦ ?_)) (by simp))
  split_ifs
  · exact_mod_cast abs_moebius_le_one (n:=d)
  · simp
end
end LeanLab.PNTPort.BV
namespace LeanLab.PNTPort.BV
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable def gV (v k : ℕ) : ℝ := ∑ d ∈ k.divisors, (if d ≤ v then (μ d : ℝ) else 0)
section
variable {M : Type*} [AddCommMonoid M]
lemma sum_Icc_divisorsAntidiagonal (f : ℕ × ℕ → M) (N : ℕ) :
    ∑ n ∈ Icc 1 N, ∑ p ∈ n.divisorsAntidiagonal, f p =
      ∑ t ∈ Icc 1 N, ∑ r ∈ Icc 1 (N / t), f (t, r) := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun x _ => ⟨x.2.1,x.2.2⟩) (fun y _ => ⟨y.1*y.2,(y.1,y.2)⟩) ?_ ?_ ?_ (by rintro ⟨_,_⟩ _; rfl) (by intro _ _; rfl)
  · rintro ⟨n,a,b⟩ h
    simp only [mem_sigma, mem_Icc,Nat.mem_divisorsAntidiagonal] at h ⊢
    obtain ⟨⟨_,hle⟩,rfl,hne⟩ := h
    have ha : 0<a := Nat.pos_of_ne_zero (by rintro rfl; simp at hne)
    have hb : 0<b := Nat.pos_of_ne_zero (by rintro rfl; simp at hne)
    rw [Nat.le_div_iff_mul_le ha]; exact ⟨⟨ha,by nlinarith⟩,hb,by simpa [mul_comm] using hle⟩
  · rintro ⟨a,b⟩ h
    simp only [mem_sigma,mem_Icc,Nat.mem_divisorsAntidiagonal] at h ⊢
    rw [Nat.le_div_iff_mul_le h.1.1,mul_comm b a] at h
    exact ⟨⟨Nat.mul_pos h.1.1 h.2.1,h.2.2⟩,trivial,(Nat.mul_pos h.1.1 h.2.1).ne'⟩
  · rintro ⟨n,a,b⟩ h
    obtain ⟨⟨_,_⟩,rfl,_⟩ := (show _ ∧ a*b=n ∧ n≠0 from by simpa [mem_sigma,mem_Icc] using h)
    rfl
lemma log_nat_mono (h : ℕ) : Real.log (h : ℝ) ≤ Real.log ((h + 1 : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simp
  · exact Real.log_le_log (by exact_mod_cast hh) (by push_cast; linarith)
lemma sum_Ioc_dyadic (f : ℕ → M) (u J : ℕ) :
    ∑ t ∈ Ioc u (u * 2 ^ J), f t = ∑ j ∈ range J, ∑ t ∈ Ioc (u * 2 ^ j) (u * 2 ^ j + u * 2 ^ j), f t := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ, ← ih, show u * 2 ^ (J + 1) = u * 2 ^ J + u * 2 ^ J by ring]
    rw [sum_Ioc_consecutive _ (by nlinarith [Nat.one_le_two_pow (n := J)]) (by omega)]
end
lemma abs_gV_le (v r : ℕ) : |gV v r| ≤ (r.divisors.card : ℝ) := by
  unfold gV; exact abs_trunc_moebius_sum_le v r
end LeanLab.PNTPort.BV
namespace LeanLab.HeathBrown1985
open Real
open scoped Classical
theorem sum_inv_Icc_le_log (n : ℕ) : ∑ j ∈ Icc 1 n, (j : ℝ)⁻¹ ≤ 1 + Real.log n := by
  have := harmonic_le_one_add_log n
  simpa [harmonic_eq_sum_Icc] using this
end LeanLab.HeathBrown1985
namespace LeanLab.PNTPort.Vinogradov
open Complex Real
open LeanLab.PNTPort.LargeSieve
/-- `G Y θ = min (Y, 1/(2‖θ‖))`, and `Y` when `θ` is an integer. -/
noncomputable def G (Y θ : ℝ) : ℝ := if dist0 θ = 0 then Y else min Y (1 / (2 * dist0 θ))
lemma G_le (Y θ : ℝ) : G Y θ ≤ Y := by
  unfold G; split_ifs
  · exact le_rfl
  · exact min_le_left _ _
lemma G_le_inv {Y θ : ℝ} (h : 0 < dist0 θ) : G Y θ ≤ 1 / (2 * dist0 θ) := by
  unfold G; rw [if_neg h.ne']; exact min_le_right _ _
lemma G_nonneg {Y : ℝ} (hY : 0 ≤ Y) (θ : ℝ) : 0 ≤ G Y θ := by
  unfold G; split_ifs with h
  · exact hY
  · have : 0 < dist0 θ := lt_of_le_of_ne (dist0_nonneg θ) (Ne.symm h)
    exact le_min hY (by positivity)
lemma G_mono {Y Y' : ℝ} (h : Y ≤ Y') (θ : ℝ) : G Y θ ≤ G Y' θ := by
  unfold G; split_ifs
  · exact h
  · exact min_le_min_right _ h
/-- `‖∑_{M < n ≤ M + K} e(nθ)‖ ≤ G K θ`. -/
theorem norm_sum_Ioc_e_le (M K : ℕ) (θ : ℝ) :
    ‖∑ n ∈ Ioc M (M + K), e (n * θ)‖ ≤ G K θ := by
  have hK : ‖∑ n ∈ Ioc M (M+K), e (n*θ)‖ ≤ K := (norm_sum_le ..).trans (by simp [norm_e])
  unfold G; split_ifs with h
  · exact hK
  refine le_min hK ?_
  have hd := four_dist0_le θ
  have hp := lt_of_le_of_ne (dist0_nonneg θ) (Ne.symm h)
  have hne : e θ≠1 := by intro H; simp [H] at hd; linarith
  rw [show Ioc M (M+K)=Ico (M+1) (M+K+1) by ext n; simp]
  simp_rw [e_nat_mul]
  rw [geom_sum_Ico hne (by omega),norm_div,div_le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (by positivity)]
  have hnum := norm_sub_le (e θ^(M+K+1)) (e θ^(M+1))
  simp only [norm_pow,norm_e,one_pow] at hnum
  nlinarith only [mul_le_mul_of_nonneg_right hnum (mul_nonneg (by norm_num : 0≤(2:ℝ)) hp.le),hd]
end LeanLab.PNTPort.Vinogradov
namespace LeanLab.PNTPort.Vinogradov
open Complex Real
open LeanLab.PNTPort.LargeSieve
end LeanLab.PNTPort.Vinogradov
namespace LeanLab.PNTPort.Vinogradov
open Complex Real
open LeanLab.PNTPort.LargeSieve
end LeanLab.PNTPort.Vinogradov
namespace LeanLab.PNTPort.Vinogradov
open Complex Real ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open LeanLab.PNTPort.LargeSieve
open LeanLab.PNTPort.BV (gV sum_Icc_divisorsAntidiagonal
  log_nat_mono)
/-- The exponential sum `S(α) = ∑_{n ≤ N} Λ(n) e(αn)`. -/
noncomputable def S (N : ℕ) (α : ℝ) : ℂ := ∑ n ∈ Icc 1 N, (Λ n : ℂ) * e (n * α)
noncomputable def cT2 (u v t : ℕ) : ℝ :=
  ∑ y ∈ t.divisorsAntidiagonal, (if y.1 ≤ u ∧ y.2 ≤ v then Λ y.1 * (μ y.2 : ℝ) else 0)
noncomputable def T1 (N u : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 N, ((if n ≤ u then Λ n else 0 : ℝ) : ℂ) * e (n * α)
noncomputable def T2 (N u v : ℕ) (α : ℝ) : ℂ :=
  ∑ t ∈ Icc 1 N, ∑ r ∈ Icc 1 (N / t), (cT2 u v t : ℂ) * e ((t * r : ℕ) * α)
noncomputable def T3 (N v : ℕ) (α : ℝ) : ℂ :=
  ∑ d ∈ Icc 1 N, ∑ h ∈ Icc 1 (N / d),
    ((if d ≤ v then (μ d : ℝ) * Real.log h else 0 : ℝ) : ℂ) * e ((d * h : ℕ) * α)
noncomputable def T4 (N u v : ℕ) (α : ℝ) : ℂ :=
  ∑ m ∈ Icc 1 N, ∑ k ∈ Icc 1 (N / m),
    ((if u < m ∧ v < k then Λ m * gV v k else 0 : ℝ) : ℂ) * e ((m * k : ℕ) * α)
lemma conv_e {F : ℕ × ℕ → ℝ} (N : ℕ) (α : ℝ) :
    ∑ n ∈ Icc 1 N, ((∑ p ∈ n.divisorsAntidiagonal, F p : ℝ) : ℂ) * e (n * α) =
      ∑ t ∈ Icc 1 N, ∑ r ∈ Icc 1 (N / t), (F (t, r) : ℂ) * e ((t * r : ℕ) * α) := by
  rw [← sum_Icc_divisorsAntidiagonal (fun p => (F p : ℂ) * e ((p.1 * p.2 : ℕ) * α))]
  refine sum_congr rfl fun n _ => ?_
  rw [ofReal_sum, sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [(Nat.mem_divisorsAntidiagonal.1 hp).1]
open scoped ArithmeticFunction.zeta
open LeanLab.PNTPort.BV
theorem S_decomp (N u v : ℕ) (hv : 1 ≤ v) (α : ℝ) :
    S N α = T1 N u α - T2 N u v α + T3 N v α - T4 N u v α := by
  let F (g : ArithmeticFunction ℝ) : ℂ := ∑ n ∈ Icc 1 N, (g n:ℂ)*e (n*α)
  have cv (g h : ArithmeticFunction ℝ) : F (g*h) =
      ∑ t∈Icc 1 N, ∑ r∈Icc 1 (N/t), (g t*h r:ℝ)*e ((t*r:ℕ)*α) :=
    conv_e (F:=fun p ↦ g p.1*h p.2) N α
  let z := (ζ : ArithmeticFunction ℝ)
  have ringId : (Λ : ArithmeticFunction ℝ)=vF u - vF u*vG v*z + vG v*ArithmeticFunction.log - vF' u*(z*vG v-1) := by
    rw [vaughan_ring u v]; dsimp only [z]; ring
  have heads (t : ℕ) : (vF u*vG v) t=cT2 u v t := by
    rw [mul_apply,cT2]
    exact sum_congr rfl fun p _ ↦ by by_cases h : p.1≤u <;> simp [h,mul_ite]
  have tail (r : ℕ) : (z*vG v-1) r=if v<r then gV v r else 0 := by
    rw [af_sub_apply,zeta_mul_vG_apply,one_apply]
    by_cases h : r≤v
    · simp [trunc_moebius_sum_of_le _ _ h,not_lt.mpr h]
    · simp [not_le.mp h,show r≠1 by omega,gV]
  change F Λ=_
  rw [ringId,show F (vF u - vF u*vG v*z + vG v*ArithmeticFunction.log - vF' u*(z*vG v-1)) =
    F (vF u)-F (vF u*vG v*z)+F (vG v*ArithmeticFunction.log)-F (vF' u*(z*vG v-1)) by
    simp only [F,af_sub_apply,ArithmeticFunction.add_apply,Complex.ofReal_sub,Complex.ofReal_add,
      sub_mul,add_mul,sum_sub_distrib,sum_add_distrib]]
  rw [cv,cv,cv]
  congr 1
  · congr 1
    · congr 1
      unfold T2
      refine sum_congr rfl fun t _ ↦ sum_congr rfl fun r hr ↦ ?_
      have hr0 := Nat.ne_of_gt (mem_Icc.mp hr).1
      simp [z,heads,zeta_apply_ne hr0]
    · unfold T3
      refine sum_congr rfl fun t _ ↦ sum_congr rfl fun r _ ↦ ?_
      simp [ite_mul]
  · unfold T4
    refine sum_congr rfl fun t _ ↦ sum_congr rfl fun r _ ↦ ?_
    by_cases h : u<t <;> simp [tail,h,mul_ite]
end LeanLab.PNTPort.Vinogradov
namespace LeanLab.PNTPort.Vinogradov
open Complex Real ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open LeanLab.PNTPort.LargeSieve
open LeanLab.PNTPort.BV (gV log_nat_mono)
lemma norm_sum_e_Icc_le (K t : ℕ) (α : ℝ) :
    ‖∑ r ∈ Icc 1 K, e ((t * r : ℕ) * α)‖ ≤ G K (α * t) := by
  convert norm_sum_Ioc_e_le 0 K (α*t) using 2
  simp only [zero_add]
  congr 1
  funext r
  congr 1; push_cast; ring
/-- Abel summation with partial sums bounded up to `Y`. -/
lemma norm_sum_log_le' (c : ℕ → ℂ) (B : ℝ) (Y : ℕ)
    (hB : ∀ k ≤ Y, ‖∑ h ∈ Icc 1 k, c h‖ ≤ B) :
    ‖∑ h ∈ Icc 1 Y, (Real.log h : ℂ)*c h‖ ≤ 2*Real.log Y*B := by
  let P (k:ℕ) := ∑ h∈Icc 1 k,c h
  let L (k:ℕ) := Real.log k
  let R (k:ℕ) := (L k:ℂ)*P k-∑ h∈Icc 1 k,(L h:ℂ)*c h
  have H (k) (h : k≤Y) : ‖R k‖≤L k*B := by
    induction k with
    | zero => simp [R,P,L]
    | succ n ih =>
      have he : R (n+1)=R n+((L (n+1)-L n:ℝ):ℂ)*P n := by
        simp only [R,P,sum_Icc_succ_top (by omega : 1≤n+1),ofReal_sub]; ring
      have hm := sub_nonneg.mpr (log_nat_mono n)
      rw [he]
      apply (norm_add_le ..).trans
      rw [norm_mul,norm_real,norm_of_nonneg hm]
      linarith only [ih (by omega),mul_le_mul_of_nonneg_left (hB n (by omega)) hm]
  have ht := norm_sub_le ((L Y:ℂ)*P Y) (R Y)
  simp only [R,sub_sub_cancel] at ht
  rw [norm_mul,norm_real,norm_of_nonneg (log_natCast_nonneg Y)] at ht
  linarith only [ht,H Y le_rfl,mul_le_mul_of_nonneg_left (hB Y le_rfl) (log_natCast_nonneg Y)]
lemma G_floor_le (N t : ℕ) (θ : ℝ) : G ((N / t : ℕ) : ℝ) θ ≤ G ((N : ℝ) / t) θ :=
  G_mono Nat.cast_div_le θ
lemma log_le_of_le {a N : ℕ} (h : a ≤ N) : Real.log a ≤ Real.log N := by
  rcases Nat.eq_zero_or_pos a with h0 | h0
  · rw [h0]; simpa using log_natCast_nonneg N
  · exact log_le_log (by exact_mod_cast h0) (by exact_mod_cast h)
theorem norm_T1_le (N u : ℕ) (α : ℝ) : ‖T1 N u α‖ ≤ (Real.log 4 + 4) * u := by
  unfold T1
  refine (norm_sum_le _ _).trans ?_
  have hψ := Chebyshev.psi_le_const_mul_self (x := (u : ℝ)) (by positivity)
  rw [Chebyshev.psi, Nat.floor_natCast] at hψ
  simp only [norm_mul,norm_e,mul_one,norm_real]
  have nn (n : ℕ) : 0 ≤ (if n≤u then Λ n else 0) := by split_ifs <;> positivity
  simp_rw [norm_of_nonneg (nn _)]
  rw [←sum_filter]
  apply (sum_le_sum_of_subset_of_nonneg (t:=Ioc 0 u) (fun n hn => by
    simp only [mem_filter,mem_Icc,mem_Ioc] at hn ⊢; omega) (fun _ _ _ => vonMangoldt_nonneg)).trans
  linarith
lemma abs_cT2_le (u v t : ℕ) : |cT2 u v t| ≤ Real.log t := by
  unfold cT2
  rw [←vonMangoldt_sum, ←Nat.sum_divisorsAntidiagonal (fun a _ ↦ Λ a)]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ ↦ ?_)
  split_ifs
  · rw [abs_mul,abs_of_nonneg vonMangoldt_nonneg]
    exact mul_le_of_le_one_right vonMangoldt_nonneg (by exact_mod_cast abs_moebius_le_one (n:=y.2))
  · simp [vonMangoldt_nonneg]
lemma cT2_eq_zero {u v t : ℕ} (ht : u * v < t) : cT2 u v t = 0 := by
  refine sum_eq_zero fun y hy ↦ if_neg ?_
  rintro ⟨hu,hv⟩
  exact ht.not_ge ((Nat.mem_divisorsAntidiagonal.1 hy).1 ▸ Nat.mul_le_mul hu hv)
end LeanLab.PNTPort.Vinogradov
namespace LeanLab.PNTPort.Vinogradov
open Complex Real
open LeanLab.PNTPort.LargeSieve
/-- The `m`-set where both `m k₁ ≤ N` and `m k₂ ≤ N`, inside `(M, 2M]`, is an interval. -/
lemma filter_Ioc_eq (M N k₁ k₂ : ℕ) (h₁ : 1 ≤ k₁) (h₂ : 1 ≤ k₂) :
    (Ioc M (M + M)).filter (fun m => m * k₁ ≤ N ∧ m * k₂ ≤ N) =
      Ioc M (M + min M (min (N / k₁) (N / k₂) - M)) := by
  ext m
  simp only [mem_filter, mem_Ioc]
  rw [← Nat.le_div_iff_mul_le (by omega), ← Nat.le_div_iff_mul_le (by omega)]
  omega
lemma e_mul_conj (x y : ℝ) : e x * (starRingEnd ℂ) (e y) = e (x - y) := by
  rw [← e_neg, ← e_add]; ring_nf
end LeanLab.PNTPort.Vinogradov
namespace LeanLab.PNTPort.Vinogradov
open Complex Real ArithmeticFunction
open LeanLab.PNTPort.LargeSieve
open LeanLab.PNTPort.BV (gV abs_gV_le sum_Ioc_dyadic)
/-- The Type II coefficient `b_k = g_v(k)` for `k > v`, else `0`. -/
noncomputable def bII (v k : ℕ) : ℝ := if v < k then gV v k else 0
/-- The dyadic block of `T₄`. -/
noncomputable def blockII (N v M : ℕ) (α : ℝ) : ℂ :=
  ∑ m ∈ Ioc M (M + M), ∑ k ∈ Icc 1 (N / m), ((Λ m * bII v k : ℝ) : ℂ) * e ((m * k : ℕ) * α)
lemma sum_bII_sq_eq_zero {v K : ℕ} (h : K ≤ v) : ∑ k ∈ Icc 1 K, bII v k ^ 2 = 0 := by
  refine sum_eq_zero fun k hk => ?_
  have := (mem_Icc.1 hk).2
  unfold bII; rw [if_neg (by omega)]; simp
/-- `T₄` as a sum of dyadic blocks. -/
lemma T4_eq_blocks (N u v : ℕ) (α : ℝ) {J : ℕ} (hJ : N ≤ u * 2 ^ J) :
    T4 N u v α = ∑ j ∈ range J, blockII N v (u * 2 ^ j) α := by
  set f : ℕ → ℂ := fun m => ∑ k ∈ Icc 1 (N / m),
    ((Λ m * bII v k : ℝ) : ℂ) * e ((m * k : ℕ) * α) with hf
  have h1 : T4 N u v α = ∑ m ∈ Icc 1 N, if u < m then f m else 0 := by
    unfold T4
    refine sum_congr rfl fun m _ => ?_
    by_cases h : u < m
    · simp [f,bII,h,mul_ite]
    · simp [h]
  have h2 : (∑ m ∈ Icc 1 N, if u < m then f m else 0) = ∑ m ∈ Ioc u (u * 2 ^ J), f m := by
    rw [← sum_filter]
    apply sum_subset
    · intro m hm; simp only [mem_filter, mem_Icc, mem_Ioc] at hm ⊢; omega
    · intro m hm hm'
      simp only [mem_filter, mem_Icc, mem_Ioc] at hm hm'
      have hNm : N < m := by omega
      rw [hf]; simp only
      rw [Nat.div_eq_of_lt hNm]; simp
  rw [h1, h2, sum_Ioc_dyadic]
  rfl
lemma natLog_le (N : ℕ) : (Nat.log 2 N : ℝ) ≤ 2 * Real.log N := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp
  · have hp := Nat.pow_log_le_self 2 h.ne'
    have hpr : ((2 : ℝ) ^ Nat.log 2 N) ≤ N := by exact_mod_cast hp
    have := log_le_log (by positivity) hpr
    rw [log_pow] at this
    have h2 := log_two_gt_d9
    have hl0 : (0 : ℝ) ≤ Nat.log 2 N := Nat.cast_nonneg _
    nlinarith
end LeanLab.PNTPort.Vinogradov
namespace LeanLab.PNTPort.Vinogradov
open Complex Real
lemma floor_ge_half {x : ℝ} (hx : 1 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have h1 := Nat.lt_floor_add_one x
  have h2 : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.one_le_floor_iff x |>.2 hx
  rcases le_or_gt 2 x with h | h
  · linarith
  · linarith
lemma log4_bounds : 0 ≤ Real.log 4 ∧ Real.log 4 < 2 := by
  refine ⟨log_nonneg (by norm_num), ?_⟩
  have := log_two_lt_d9
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; linarith
end LeanLab.PNTPort.Vinogradov
namespace LeanLab.PNTPort.Vinogradov
end LeanLab.PNTPort.Vinogradov
namespace LeanLab.PNTPort.Vinogradov
open Complex Real ZMod
open LeanLab.PNTPort.LargeSieve
/-- Dirichlet's theorem in reduced form. -/
lemma dirichlet_reduced (α : ℝ) {Q : ℕ} (hQ : 1 ≤ Q) :
    ∃ (a : ℤ) (q : ℕ), 1 ≤ q ∧ q ≤ Q ∧ IsCoprime a (q : ℤ) ∧
      |α - a / q| ≤ 1 / ((q : ℝ) * (Q + 1)) := by
  obtain ⟨r,hr,hq⟩ := exists_rat_abs_sub_le_and_den_le α hQ
  refine ⟨r.num,r.den,r.pos,hq,?_,?_⟩
  · simpa [Int.isCoprime_iff_gcd_eq_one,Int.gcd] using r.reduced
  · simpa [Rat.cast_def,mul_comm] using hr
end LeanLab.PNTPort.Vinogradov
end

namespace GreenPower

theorem scale_window {n m : ℕ} (hm : 0 < m) (c : ℝ) (hc : 0 ≤ c)
    (bound : ∀ (u : Fin (n+1) → ℂ) (a : Fin (n+1)), u a = 1 → (∀ l, ‖u l‖ ≤ 1) →
      ∃ j ≤ n, c ≤ ‖∑ l, u l^(m+j)‖)
    (z : Fin (n+1) → ℂ) (i : Fin (n+1)) :
    ∃ j ≤ n, c * ‖z i‖^(m+j) ≤ ‖∑ l, z l^(m+j)‖ := by
  classical
  obtain ⟨a,_,hmax⟩ := univ.exists_max_image (fun l => ‖z l‖) ⟨i,mem_univ i⟩
  by_cases h : z a = 0
  · have hi : z i = 0 := norm_le_zero_iff.mp (by simpa [h] using hmax i (mem_univ i))
    exact ⟨0,Nat.zero_le _,by simp [hi,hm.ne']⟩
  let u (l) := z l / z a
  have hza := norm_pos_iff.mpr h
  have hu (l) : ‖u l‖ ≤ 1 := by simpa [u,norm_div,div_le_one hza] using hmax l (mem_univ l)
  obtain ⟨j,hj,hj'⟩ := bound u a (div_self h) hu
  have he : ∑ l, u l^(m+j) = (∑ l, z l^(m+j)) / z a^(m+j) := by simp [u,div_pow,sum_div]
  rw [he,norm_div,norm_pow,le_div_iff₀ (pow_pos hza _)] at hj'
  refine ⟨j,hj,le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hmax i (mem_univ i)) _) hc) hj'⟩
end GreenPower

namespace GreenRecurrence

private theorem resolvent_on {ι : Type*} [DecidableEq ι] (z : ι → ℂ) (w : ℂ)
    (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) (hd1 : ∀ i, d i ≤ 1)
    (hdw : ∀ i, d i ≤ ‖w-z i‖) (hwz : ∀ i, w ≠ z i) (hz : ∀ i, ‖z i‖ ≤ 1)
    (T : Finset ι) (b : ι → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hS : ∀ j < T.card, ‖∑ i ∈ T, b i * z i ^ j‖ ≤ B) :
    (∏ i ∈ T, d i) * ‖∑ i ∈ T, b i / (w-z i)‖ ≤ (2^T.card-1)*B := by
  induction T using Finset.induction_on generalizing b B with
  | empty => simp
  | @insert t T ht ih =>
    let c (i : ι) := (z i-z t)*b i
    let S (j : ℕ) := ∑ i ∈ insert t T, b i * z i ^ j
    have hs (j) (hj : j ≤ T.card) : ‖S j‖ ≤ B :=
      hS j (by simp [ht]; omega)
    have hc (j) : ∑ i ∈ T, c i*z i^j = S (j+1)-z t*S j := by
      dsimp [S,c]
      simp only [sum_insert ht, pow_succ, mul_add, mul_sum]
      rw [add_sub_add_comm, ← sum_sub_distrib]
      have hzero : b t * (z t ^ j * z t) - z t * (b t * z t ^ j) = 0 := by ring
      rw [hzero, zero_add]
      apply sum_congr rfl
      intro i _
      ring
    have hSc (j) (hj : j < T.card) : ‖∑ i ∈ T, c i*z i^j‖ ≤ 2*B := by
      rw [hc]
      calc
        _ ≤ ‖S (j+1)‖ + ‖z t * S j‖ := norm_sub_le _ _
        _ ≤ B + 1 * B := by
          rw [norm_mul]
          exact add_le_add (hs _ hj) (mul_le_mul (hz t) (hs _ hj.le) (norm_nonneg _) (by norm_num))
        _ = _ := by ring
    have H := ih c (by positivity : 0 ≤ 2*B) hSc
    have he : (w-z t)*(∑ i ∈ insert t T, b i / (w-z i)) =
        S 0 + ∑ i ∈ T, c i / (w-z i) := by
      simp only [S, pow_zero, mul_one, sum_insert ht, mul_add, mul_sum, add_assoc, ← sum_add_distrib]
      have hw : w-z t ≠ 0 := sub_ne_zero.mpr (hwz t)
      rw [mul_div_cancel₀ _ hw]
      congr 1
      apply sum_congr rfl
      intro i _
      dsimp [c]
      field_simp [sub_ne_zero.mpr (hwz i)]
      ring
    have hp : 0 ≤ ∏ i ∈ T, d i := prod_nonneg (fun i _ => hd i)
    have hp1 : ∏ i ∈ T, d i ≤ 1 := prod_le_one (fun i _ => hd i) (fun i _ => hd1 i)
    rw [prod_insert ht, card_insert_of_notMem ht, pow_succ]
    calc
      _ ≤ (∏ i ∈ T, d i) * ‖(w-z t)*(∑ i ∈ insert t T, b i/(w-z i))‖ := by
        rw [norm_mul, mul_comm (d t), mul_assoc]
        gcongr
        exact hdw t
      _ ≤ (∏ i ∈ T, d i) * (‖S 0‖ + ‖∑ i ∈ T, c i / (w-z i)‖) := by
        rw [he]; gcongr; exact norm_add_le _ _
      _ ≤ _ := by
        rw [mul_add]
        have h0 := mul_le_mul hp1 (hs 0 (Nat.zero_le _)) (norm_nonneg _) zero_le_one
        linarith
/-- Clearing the poles of the shifted moment generating function only uses its first N
moments. The estimate holds with multiplicities. -/
theorem resolvent_bound {N M : ℕ} (z : Fin N → ℂ) (w : ℂ) {r B : ℝ}
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hw : ‖w‖ = r) (hz : ∀ i, ‖z i‖ ≤ 1)
    (hsep : ∀ i, r ≠ ‖z i‖) (hB : 0 ≤ B)
    (hS : ∀ j < N, ‖∑ i, z i ^ (M+1+j)‖ ≤ B) :
    (∏ i, |r - ‖z i‖|) * ‖∑ i, z i ^ (M+1) / (w-z i)‖ ≤ (2^N-1)*B := by
  simpa using resolvent_on z w (fun i => |r - ‖z i‖|) (fun _ => abs_nonneg _)
    (fun i => abs_le.mpr ⟨by linarith [hz i], by linarith [norm_nonneg (z i)]⟩)
    (fun i => by simpa [hw] using abs_norm_sub_norm_le w (z i))
    (fun i h => hsep i (hw.symm.trans (congrArg norm h))) hz univ (fun i => z i^(M+1)) hB
    (by simpa only [card_univ, Fintype.card_fin, ← pow_add] using hS)
end GreenRecurrence

namespace GreenCircle
open Complex Real
private theorem reciprocal_integral (a : ℂ) {r : ℝ} (hr : 0<r) (hs : r≠‖a‖) (M : ℕ) :
    (∮ t in C(0,r⁻¹), a^(M+1)*t^M/(1-t*a)) =
      if r<‖a‖ then -(2*π*I) else 0 := by
  by_cases ha : a=0
  · simp [ha,not_lt.mpr hr.le,circleIntegral]
  let F (t : ℂ) := -(a*t)^M
  have eqn (t : ℂ) : a^(M+1)*t^M/(1-t*a)= F t/(t-a⁻¹) := by
    rw [show 1-t*a= -(t-a⁻¹)*a by field_simp; ring]
    dsimp [F]; rw [pow_succ,mul_pow,show a^M*a*t^M=a^M*t^M*a by ring,mul_div_mul_right _ _ ha,div_neg,neg_div]
  simp_rw [eqn]
  have poly : Differentiable ℂ F := by unfold F; fun_prop
  split_ifs with h
  · have hin : a⁻¹∈ball (0:ℂ) r⁻¹ := by
      simpa [mem_ball,norm_inv] using (inv_lt_inv₀ (hr.trans h) hr).mpr h
    have H := poly.differentiableOn.circleIntegral_sub_inv_smul hin
    simpa [div_eq_inv_mul,smul_eq_mul,F,ha] using H
  · have hl : ‖a‖<r := lt_of_le_of_ne (le_of_not_gt h) hs.symm
    have hd (z : ℂ) (hz : z∈closedBall 0 r⁻¹) : z-a⁻¹≠0 := by
      rintro he
      have hz' : ‖a‖⁻¹ ≤ r⁻¹ := by simpa [sub_eq_zero.mp he] using hz
      exact (not_le_of_gt ((inv_lt_inv₀ hr (norm_pos_iff.mpr ha)).mpr hl)) hz'
    exact ((poly.differentiableOn.div (differentiable_id.sub_const _).differentiableOn hd).mono
      closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero (inv_pos.mpr hr).le
theorem exterior_bound {N M : ℕ} (z : Fin N → ℂ) {r C : ℝ} (hr : 0<r)
    (hsep : ∀ i,r≠‖z i‖) (ha : ∃ i,r<‖z i‖)
    (hb : ∀ t : ℂ, ‖t‖=r → ‖∑ i,z i^(M+1)/(t-z i)‖≤C) : r^M≤C := by
  classical
  let R := r⁻¹
  let K (i : Fin N) (t : ℂ) := z i^(M+1)*t^M/(1-t*z i)
  let E := univ.filter (fun i => r<‖z i‖)
  have hr' : 0<R := inv_pos.mpr hr
  have ht {t : ℂ} (h : t∈sphere 0 R) : ‖t‖=R := by simpa using h
  have nz {t : ℂ} (h : t∈sphere 0 R) : t≠0 := norm_pos_iff.mp (hr'.trans_eq (ht h).symm)
  have hti {t : ℂ} (h : t∈sphere 0 R) : ‖t⁻¹‖=r := by rw [norm_inv,ht h,show R=r⁻¹ by rfl,inv_inv]
  have hd (i) {t : ℂ} (h : t∈sphere 0 R) : 1-t*z i≠0 := by
    intro e
    apply hsep i
    rw [←hti h]
    congr 1
    exact inv_eq_of_mul_eq_one_right (sub_eq_zero.mp e).symm
  have H : (∮ t in C(0,R),∑ i,K i t) = (E.card:ℂ)* -(2*π*I) := by
    rw [circleIntegral.integral_fun_sum (f:=K) (fun i _ => ContinuousOn.circleIntegrable hr'.le
      ((continuous_const.mul (continuous_id.pow _)).continuousOn.div
        (continuous_const.sub (continuous_id.mul_const _)).continuousOn (fun _ h => hd i h)))]
    simp only [K,R,reciprocal_integral _ hr (hsep _) M,←sum_filter,sum_const,nsmul_eq_mul,E]
  have U := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    (c:=0) (f:=fun t => ∑ i,K i t) (C:=R^M/R*C) hr'.le (fun t h => by
      have eqn : ∑ i,K i t = t^M/t*(∑ i,z i^(M+1)/(t⁻¹-z i)) := by
        rw [mul_sum]; apply sum_congr rfl; intro i _
        dsimp only [K]; field_simp [nz h,hd i h,sub_ne_zero.mpr (fun e => hsep i ((hti h).symm.trans (congrArg norm e)))]
      rw [eqn,norm_mul,norm_div,norm_pow,ht h]
      gcongr; exact hb _ (hti h))
  simp [H,smul_eq_mul,field] at U
  obtain ⟨i,hi⟩ := ha
  have hcard : (1:ℝ)≤E.card := by exact_mod_cast card_pos.mpr (show E.Nonempty from ⟨i,by simp [E,hi]⟩)
  have h1 := hcard.trans U
  dsimp [R] at h1
  rwa [inv_pow,inv_mul_eq_div,le_div_iff₀ (pow_pos hr _),one_mul] at h1
end GreenCircle

namespace GreenPower
open Polynomial
theorem half_radius {N : ℕ} (hN : 0<N) (z : Fin N → ℂ) (i : Fin N) (hi : z i=1) :
    ∃ r : ℝ, 0<r ∧ r<1 ∧ (∀ j, r≠‖z j‖) ∧
      (1/144:ℝ)^N*((2:ℝ)^N-1) ≤ r^N*∏ j, |r-‖z j‖| := by
  let p : ℝ[X] := ∏ j, (X - C (4*‖z j‖-3))
  have hm : p.Monic := monic_prod_X_sub_C _ _
  have hd : p.degree ≤ N := by
    rw [degree_eq_natDegree hm.ne_zero]
    simp only [p,natDegree_finsetProd_X_sub_C_eq_card,card_univ,Fintype.card_fin,le_refl]
  obtain ⟨x,hx,hx'⟩ : ∃ x ∈ Set.Icc (-1:ℝ) 1, 1 < |(C ((4:ℝ)^N)*p).eval x| := by
    by_contra! H
    have hb := Chebyshev.leadingCoeff_le_of_forall_abs_le_one (n:=N)
      (P:=C ((4:ℝ)^N)*p) (by rwa [degree_C_mul (by positivity)]) H
    rw [leadingCoeff_mul,leadingCoeff_C,hm.leadingCoeff,mul_one] at hb
    exact (not_lt_of_ge hb) ((pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (Nat.sub_le N 1)).trans_lt
      (pow_lt_pow_left₀ (by norm_num : (2:ℝ)<4) (by norm_num) hN.ne'))
  let r := (x+3)/4
  have hl : 1/2≤r := by dsimp [r]; linarith [hx.1]
  have hr : r≤1 := by dsimp [r]; linarith [hx.2]
  let D := ∏ j, |r-‖z j‖|
  have H : 1 < (16:ℝ)^N*D := by
    have he (j) : x-(4*‖z j‖-3) = 4*(r-‖z j‖) := by dsimp [r]; ring
    simpa [p,D,eval_prod,abs_mul,abs_prod,he,prod_mul_distrib,←mul_assoc,←mul_pow,show (4:ℝ)*4=16 by norm_num] using hx'
  have hd' : (1/16:ℝ)^N ≤ D := by
    rw [div_pow,one_pow,div_le_iff₀ (by positivity)]
    simpa [mul_comm] using H.le
  have pos : 0<D := (by positivity : (0:ℝ)<(1/16:ℝ)^N).trans_le hd'
  have sep (j) : r≠‖z j‖ := fun e => pos.ne' (prod_eq_zero (mem_univ j) (by simp [e]))
  refine ⟨r,by linarith,lt_of_le_of_ne hr (by simpa [hi] using sep i),sep,?_⟩
  apply (mul_le_mul_of_nonneg_left (sub_le_self _ (by norm_num : (0:ℝ)≤1)) (by positivity : (0:ℝ)≤(1/144:ℝ)^N)).trans
  calc _ = ((1/144:ℝ)*2)^N := (mul_pow ..).symm
       _ ≤ ((1/2:ℝ)*(1/16))^N := pow_le_pow_left₀ (by norm_num) (by norm_num) _
       _ ≤ _ := by rw [mul_pow]; gcongr
end GreenPower

namespace GreenPower

/-- A power sum in the doubled window from the Chebyshev extremal bound. -/
theorem double_power_sum (n : ℕ) (z : Fin (n+1) → ℂ) (i : Fin (n+1)) :
    ∃ k ∈ Icc ((n+1)+1) ((n+1)+(n+1)),
      (1/144:ℝ)^(n+1) * ‖z i‖^k ≤ ‖∑ l, z l^k‖ := by
  classical
  let M := n+1
  let c := (1/144:ℝ)^(n+1)
  have hnonneg : 0 ≤ c := by dsimp [c]; positivity
  suffices ∃ j ≤ n, c * ‖z i‖^(M+1+j) ≤ ‖∑ l, z l^(M+1+j)‖ by
    obtain ⟨j,hj,h⟩ := this
    exact ⟨M+1+j, mem_Icc.mpr ⟨by omega,by omega⟩,h⟩
  apply scale_window (by omega) c hnonneg _ z i
  intro u a ha hu
  let N := n+1
  obtain ⟨r,hr,hr1,hsep,hrad⟩ := half_radius (N := N)
    (by dsimp [N]; omega) u a ha
  let S (j : Fin N) := ‖∑ i, u i^(M+1+j.val)‖
  obtain ⟨j,_,hj⟩ := univ.exists_max_image S ⟨a, mem_univ _⟩
  have hD : 0 < ∏ l, |r-‖u l‖| := prod_pos (fun l _ => abs_pos.mpr (sub_ne_zero.mpr (hsep l)))
  let C := ((2:ℝ)^N-1)*S j / ∏ l, |r-‖u l‖|
  have hcont : r^M ≤ C := by
    apply GreenCircle.exterior_bound u hr hsep ⟨a,by simpa [ha] using hr1⟩
    intro w hw
    apply (le_div_iff₀ hD).mpr
    rw [mul_comm]
    apply GreenRecurrence.resolvent_bound u w hr.le hr1.le hw hu hsep (norm_nonneg _)
    intro k hk
    exact hj ⟨k,hk⟩ (mem_univ _)
  have h : c*((2:ℝ)^N-1) ≤ S j*((2:ℝ)^N-1) := by
    rw [mul_comm (S j)]
    simpa only [N,c,Nat.cast_add,Nat.cast_one] using hrad.trans ((le_div_iff₀ hD).mp hcont)
  have hpos : 0 < (2:ℝ)^N-1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) (by dsimp [N]; omega))
  exact ⟨j.val,by have := j.isLt; dsimp [N] at this; omega,le_of_mul_le_mul_right h hpos⟩
end GreenPower

namespace GreenDensity
open Set
theorem layer {ι : Type*} (S : Finset ι) (w v : ι → ℝ) {a : ℝ} (f g : ℝ → ℝ)
    (hv : ∀ i∈S,a≤v i) (hf : IntegrableOn f (Set.Ioi a)) (hg : IntegrableOn g (Set.Ioi a))
    (hb : ∀ x>a, (∑ i∈S with v i<x,w i)*f x ≤ g x) :
    ∑ i∈S, w i*(∫ x in Set.Ioi (v i),f x) ≤ ∫ x in Set.Ioi a,g x := by
  classical
  let h (i : ι) := (Set.Ioi (v i)).indicator f
  have I (i : ι) : IntegrableOn (fun x ↦ w i*h i x) (Set.Ioi a) :=
    (hf.indicator measurableSet_Ioi).const_mul _
  have eq (i : ι) (hi : i∈S) : w i*(∫ x in Set.Ioi (v i),f x) = ∫ x in Set.Ioi a,w i*h i x := by
    simp only [h, integral_const_mul,setIntegral_indicator measurableSet_Ioi,Set.Ioi_inter_Ioi,sup_eq_right.mpr (hv i hi)]
  rw [sum_congr rfl eq,←integral_finsetSum _ fun i _ ↦ I i]
  apply integral_mono_ae (integrable_finsetSum _ fun i _ ↦ I i) hg
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  simpa only [h,indicator_apply,Set.mem_Ioi,sum_filter,sum_mul,mul_ite,ite_mul,zero_mul,mul_zero] using hb x hx
end GreenDensity

section
namespace GreenMean
open ArithmeticFunction
def primeWindow (a b : ℝ) : Finset ℕ := (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime
def logDerivativeSeries (c : ℕ → ℂ) (k : ℕ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, (Λ n:ℂ) * c n * ((Real.log n:ℂ)^k / (k.factorial:ℂ)) * (n:ℂ)^(-s)
end GreenMean
namespace GreenMean
open Asymptotics Real ArithmeticFunction Chebyshev
theorem mass_bound {f : ℕ → ℝ} (f0 : f 0=0) (hf : ∀ n,0≤f n) {D d s : ℝ}
    (hd : 0≤d) (hs : d<s)
    (hp : ∀ x : ℝ, 1≤x → ∑ k∈Icc 1 ⌊x⌋₊, f k ≤ D*x^d) :
    Summable (fun n : ℕ => f n*(n:ℝ)^(-s)) ∧ (∑' n : ℕ,f n*(n:ℝ)^(-s)) ≤ s*D/(s-d) := by
  classical
  have hs0 := hd.trans_lt hs
  have H (S : Finset ℕ) : ∑ n∈S, f n*(n:ℝ)^(-s) ≤ s*D/(s-d) := by
    have h := GreenDensity.layer (S.erase 0) f (fun n : ℕ ↦ (n:ℝ)) (a:=1)
      (fun x ↦ x^(-s-1)) (fun x ↦ D*x^(d-s-1))
      (fun n hn ↦ by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (ne_of_mem_erase hn))
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one)
      ((integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul D) (by
        intro x hx
        have xp := zero_lt_one.trans hx
        have incl : (S.erase 0).filter (fun n : ℕ ↦ (n:ℝ)<x) ⊆ Icc 1 ⌊x⌋₊ :=
          fun n hn ↦ mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (ne_of_mem_erase (mem_filter.mp hn).1),Nat.le_floor (mem_filter.mp hn).2.le⟩
        apply (mul_le_mul_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg incl (fun n _ _ ↦ hf n)).trans (hp x hx.le)) (by positivity)).trans_eq
        rw [mul_assoc,←rpow_add xp]; ring_nf)
    have E (n : ℕ) (hn : n∈S.erase 0) :
        f n*(∫ x in Set.Ioi (n:ℝ),x^(-s-1))= f n*(n:ℝ)^(-s)/s := by
      rw [integral_Ioi_rpow_of_lt (by linarith) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (ne_of_mem_erase hn))),
        show -s-1+1= -s by ring]; ring
    rw [sum_congr rfl E,←sum_div,sum_erase _ (by simp [f0]),integral_const_mul,
      integral_Ioi_rpow_of_lt (by linarith) zero_lt_one,one_rpow,show d-s-1+1= -(s-d) by ring] at h
    apply ((div_le_iff₀ hs0).mp h).trans_eq; field_simp
  have nn : 0≤fun n : ℕ ↦ f n*(n:ℝ)^(-s) := fun n ↦ mul_nonneg (hf n) (by positivity)
  exact ⟨summable_of_sum_le nn H,tsum_le_of_sum_le nn H⟩
end GreenMean
namespace GreenMean
open Chebyshev ArithmeticFunction Real
theorem _root_.GreenHybrid.mangoldt_mass {c : ℝ} (hc : 1<c) :
    Summable (fun n : ℕ ↦ Λ n*(n:ℝ)^(-c)) ∧ (∑' n : ℕ, Λ n*(n:ℝ)^(-c)) ≤ c*6/(c-1) := by
  apply GreenMean.mass_bound (f:=vonMangoldt) (by simp) (fun _ ↦ vonMangoldt_nonneg) zero_le_one hc
  intro x hx
  rw [show Icc 1 ⌊x⌋₊=Ioc 0 ⌊x⌋₊ by ext k; simp; omega,←psi,rpow_one]
  apply (psi_le_const_mul_self (zero_le_one.trans hx)).trans
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hx)
  have hfour : Real.log 4=2*Real.log 2 := by rw [show (4:ℝ)=2^2 by norm_num,log_pow]; norm_num
  linarith [log_two_lt_d9]
def pp (n : ℕ) : ℝ := if n.Prime then 0 else Λ n
theorem masses : ∃ D : ℝ, 1≤D ∧ ∀ r : ℝ, 0<r → r≤1 →
    let f := fun n : ℕ => Λ n*(n:ℝ)^(-(1+r/4))
    let g := fun n : ℕ => pp n*(n:ℝ)^(-(3/4:ℝ))
    Summable f ∧ Summable g ∧ (∑' n,f n)+(∑' n,g n) ≤ D/r := by
  obtain ⟨C,hC⟩ := psi_sub_theta_le_mul_sqrt
  let B := |C|+10+Real.log 4
  have hlog := log_nonneg (by norm_num : (1:ℝ)≤4)
  have hB : 0≤B := by dsimp [B]; positivity
  have hs (n : ℕ) : Icc 1 n=Ioc 0 n := by ext k; simp; omega
  have p₂ (x : ℝ) (hx : 1≤x) : ∑ k∈Icc 1 ⌊x⌋₊, pp k ≤ B*x^(1/2:ℝ) := by
    have he : (∑ k∈Icc 1 ⌊x⌋₊,pp k)=ψ x-θ x := by
      rw [hs,psi_sub_theta_eq_sum_not_prime,sum_filter]; apply sum_congr rfl; intro k _; by_cases h : k.Prime <;> simp [pp,h]
    rw [he,←sqrt_eq_rpow]
    exact (hC x).trans (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith [le_abs_self C]) (sqrt_nonneg _))
  have non (n : ℕ) : 0≤pp n := by unfold pp; split <;> simp
  have h₂ := mass_bound (f:=pp) (by simp [pp]) non (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<3/4) p₂
  refine ⟨8*B,by dsimp [B]; linarith [abs_nonneg C],?_⟩
  intro r hr hr1
  dsimp only
  have h₁ := GreenHybrid.mangoldt_mass (by linarith : 1<1+r/4)
  refine ⟨h₁.1,h₂.1,(add_le_add h₁.2 h₂.2).trans ?_⟩
  rw [show 1+r/4-1=r/4 by ring]
  norm_num
  field_simp
  dsimp [B] at *
  nlinarith [mul_le_mul_of_nonneg_right hr1 hB,abs_nonneg C]
end GreenMean
namespace GreenMean
open Real
section
variable (k : ℕ)
def w (x : ℝ) := x^k/(k.factorial:ℝ)*Real.exp (-x)
theorem w_nonneg {x : ℝ} (hx : 0≤x) : 0≤w k x := by unfold w; positivity
theorem tilt {t x : ℝ} (ht : 0<t) (hx : 0≤x) :
    w k x ≤ (1/t)^k*Real.exp ((t-1)*x) := by
  have h := pow_div_factorial_le_exp _ (mul_nonneg ht.le hx) k
  rw [mul_pow] at h
  have e : t^k*(x^k/(k.factorial:ℝ)) ≤ Real.exp (t*x) := by simpa only [mul_div_assoc] using h
  have h' := mul_le_mul_of_nonneg_right ((le_div_iff₀' (pow_pos ht k)).mpr e) (exp_nonneg (-x))
  dsimp [w]
  rw [show (t-1)*x=t*x+-x by ring,Real.exp_add,div_pow,one_pow]; exact h'.trans_eq (by ring)
theorem kernel_le_one {x : ℝ} (hx : 0≤x) : w k x ≤ 1 := by simpa using tilt k (t:=1) (by norm_num) hx
end
theorem kernel_small {H x : ℝ} {K k : ℕ} (hH : 1≤H) (hx : 0≤x) (hK : K≤k)
    (h : x≤K/(4*H)) : w k x ≤ (1/H)^k*Real.exp (-x/4) := by
  have hH0 : 0<H := by linarith
  have hk : (4*H-1)*x ≤ (k:ℝ)+(-x/4) := by
    rw [le_div_iff₀ (by positivity)] at h
    have hk' : (K:ℝ)≤k := by exact_mod_cast hK
    linarith
  apply (tilt k (show 0<4*H by positivity) hx).trans
  apply (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hk) (by positivity)).trans
  rw [Real.exp_add,←exp_one_rpow,rpow_natCast,←mul_assoc,←mul_pow]
  gcongr
  rw [one_div_mul_eq_div,div_le_div_iff₀ (by positivity) hH0]
  nlinarith [mul_le_mul_of_nonneg_right Real.exp_one_lt_d9.le hH0.le]
theorem kernel_large {H x : ℝ} {K k : ℕ} (hH : 1≤H) (hk : k≤2*K)
    (h : 16*H*K≤x) : w k x ≤ (1/H)^k*Real.exp (-x/4) := by
  have hH0 : 0<H := by linarith
  have hx : 0≤x := le_trans (by positivity) h
  have e : (2*H)^k ≤ Real.exp (x/4) := by
    calc _ ≤ (Real.exp (2*H))^k := by gcongr; linarith [add_one_le_exp (2*H)]
         _ = Real.exp ((k:ℝ)*(2*H)) := (Real.exp_nat_mul _ _).symm
         _ ≤ _ := Real.exp_le_exp.mpr (by
           have he : (k:ℝ)≤2*K := by exact_mod_cast hk
           nlinarith [mul_le_mul_of_nonneg_right he hH0.le])
  have h1 := tilt k (t:=1/2) (by norm_num) hx
  norm_num at h1
  apply h1.trans
  have ee : Real.exp (-x/4)/Real.exp (-(1/2*x))=Real.exp (x/4) := by rw [←exp_sub]; congr 1; ring
  rw [←ee,mul_pow,le_div_iff₀ (exp_pos _)] at e
  rw [div_pow,one_pow,show 1/H^k*Real.exp (-x/4)=Real.exp (-x/4)/H^k by ring,le_div_iff₀ (pow_pos hH0 k)]
  convert e using 1; ring
end GreenMean
namespace GreenMean
open Real Complex
end GreenMean
namespace GreenMean
open ArithmeticFunction Real Complex
def span (H : ℝ) (K : ℕ) (r : ℝ) := primeWindow (Real.exp ((K:ℝ)/(4*H)/r)) (Real.exp (16*H*K/r))
def raw (c : ℕ→ℂ) (k : ℕ) (r : ℝ) (n : ℕ) : ℂ :=
   ((Λ n:ℝ):ℂ)*c n/n*(w k (r*Real.log n):ℝ)
end GreenMean
namespace GreenMean
open ArithmeticFunction Real Complex
theorem raw_series (c : ℕ→ℂ) (k : ℕ) (r : ℝ) :
    (∑' n, raw c k r n) = (r:ℂ)^k * logDerivativeSeries c k (1+(r:ℂ)) := by
  unfold logDerivativeSeries; rw [←tsum_mul_left]
  apply tsum_congr; intro n
  by_cases hn : n=0
  · simp [hn,raw]
  have hn0 : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have e : (n:ℂ)^(-(1+(r:ℂ))) = ((n:ℂ)⁻¹) * (Real.exp (-(r*Real.log n)):ℝ) := by
    rw [show -(1+(r:ℂ))= (-1)+(-r) by ring,cpow_add _ _ (by exact_mod_cast hn),cpow_neg_one]
    congr 1
    have hh : (n:ℂ)^(-(r:ℂ))=((n:ℝ)^(-r):ℝ) := by simp [ofReal_cpow hn0.le]
    rw [hh,rpow_def_of_pos hn0]; congr 2; ring
  simp only [raw,w,e,ofReal_mul,ofReal_div,ofReal_pow,mul_pow]
  push_cast; ring
end GreenMean
namespace GreenMean
open Complex Real
end GreenMean
namespace GreenMean
open Real Complex ArithmeticFunction
end GreenMean
namespace GreenMean
open Real Complex
theorem lower_clip {A D H r : ℝ} (hA : 1≤A) (hD : 1≤D) (hr : 0<r) (hH : H=2*A^2*D)
    {k K : ℕ} (hk : 0<k) (hk' : k≤2*K) {U V : ℂ}
    (hU : 1/(A*r)^(k+1)≤‖U‖) (hV : ‖(r:ℂ)^k*U-V‖≤(1/H)^k*(D/r)) :
    (1/A)^(2*K)/(2*A*r) ≤ ‖V‖ := by
  have hA0 : 0<A := by linarith
  have hD0 : 0<D := by linarith
  have h1 : 1≤2*A*D := by nlinarith [mul_le_mul hA hD (by norm_num : (0:ℝ)≤1) hA0.le]
  have pow1 : (2*A*D) ≤ (2*A*D)^k := by simpa using pow_le_pow_right₀ h1 (show 1≤k by omega)
  have cp : (1/H)^k*(D/r) ≤ (1/A)^k/(2*A*r) := by
    rw [hH,show 2*A^2*D=A*(2*A*D) by ring,div_pow,one_pow,mul_pow,div_pow,one_pow]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right pow1 (show 0≤A^k by positivity)]
  have n1 := mul_le_mul_of_nonneg_left hU (pow_nonneg hr.le k)
  have e : r^k*(1/(A*r)^(k+1))=(1/A)^k/(A*r) := by rw [pow_succ,mul_pow,div_pow,one_pow]; field_simp
  rw [e] at n1
  have normT := norm_sub_le_norm_sub_add_norm_sub ((r:ℂ)^k*U) V 0
  rw [sub_zero,sub_zero,norm_mul,norm_pow,norm_real,norm_of_nonneg hr.le] at normT
  have f : (1/A)^k/(A*r)=2*((1/A)^k/(2*A*r)) := by ring
  have pow2 : (1/A)^(2*K) ≤ (1/A)^k := pow_le_pow_of_le_one (by positivity) ((div_le_one hA0).mpr hA) hk'
  apply (div_le_div_of_nonneg_right pow2 (by positivity)).trans
  rw [f] at n1; linarith [hV.trans cp]
end GreenMean
open Real Complex
namespace GreenMean
end GreenMean
end

section
namespace GreenLocalGrid

section
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
def diskZeros (c : ℂ) (R : ℝ) : Set ℂ :=
  {w | ‖w-c‖≤R ∧ (χ≠1 ∨ w≠1) ∧ LFunction χ w=0}
def multiplicity (w : ℂ) := analyticOrderNatAt (LFunction χ) w
end
end GreenLocalGrid
namespace GreenLocalGrid
open Complex Real
theorem padded {ι : Type*} [Fintype ι] (f : ι→ℂ) (i : ι) (K : ℕ) (hn : Fintype.card ι≤K) :
    ∃ j : ℕ,K+1≤j ∧ j≤2*K ∧ (1/144:ℝ)^K*‖f i‖^j≤‖∑ a,f a^j‖ := by
  classical
  have hK : 0<K := (Fintype.card_pos_iff.mpr ⟨i⟩).trans_le hn
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  let X := ι ⊕ Fin ((n+1)-Fintype.card ι)
  have hcard : Fintype.card X=n+1 := by simp [X]; omega
  let e := Fintype.equivFinOfCardEq hcard
  let g : X → ℂ := Sum.elim f (fun _=>0)
  obtain ⟨j,hj,H⟩ := GreenPower.double_power_sum n (fun a => g (e.symm a)) (e (Sum.inl i))
  obtain ⟨lo,hi⟩ := mem_Icc.mp hj
  refine ⟨j,lo,by omega,?_⟩
  have hj0 : j≠0 := by omega
  have hg : (∑ a : X,g a^j)=∑ a,f a^j := by simp [X,g,Fintype.sum_sum_type,hj0]
  have hsum := e.symm.sum_comp (fun z=>g z^j)
  rw [hsum,hg,Equiv.symm_apply_apply] at H
  exact H
theorem weighted {α : Type*} [DecidableEq α] (S : Finset α) (m : α→ℕ) (z : α→ℂ)
    {K : ℕ} {u : α} (hu : u∈S) (hm : 0 < m u) (hc : ∑ a∈S,m a≤K) :
    ∃ j : ℕ,K+1≤j ∧ j≤2*K ∧ (1/144:ℝ)^K*‖z u‖^j≤‖∑ a∈S,(m a:ℂ)*z a^j‖ := by
  classical
  let X := Σ a : S, Fin (m a)
  have hcard : Fintype.card X≤K := by simpa [X,Fintype.card_sigma,sum_attach] using hc
  obtain ⟨j,h1,h2,H⟩ := padded (ι:=X) (fun a=>z a.1) ⟨⟨u,hu⟩,⟨0,hm⟩⟩ K hcard
  refine ⟨j,h1,h2,?_⟩
  rw [←S.sum_attach (fun a=> (m a:ℂ)*z a^j)]
  simpa [X,Fintype.sum_sigma,nsmul_eq_mul] using H
end GreenLocalGrid
namespace GreenLocalGrid
open Real Complex
theorem moment {α : Type*} [DecidableEq α] (S : Finset α) (m : α→ℕ) (z : α→ℂ)
    {K : ℕ} (hK : 1≤K) (hE : (∑ a∈S,(m a:ℝ)*‖z a‖^2)≤K)
    {u : α} (hu : u∈S) (hm : 0 < m u) (hZ : 576≤‖z u‖) :
    ∃ j : ℕ,K+1≤j ∧ j≤2*K ∧ 2*(K:ℝ)+1≤‖∑ a∈S,(m a:ℂ)*z a^j‖ := by
  classical
  let A := S.filter (fun a=>1≤‖z a‖)
  let B := S.filter (fun a=>¬1≤‖z a‖)
  have energy (U : Finset α) (h : U⊆S) : (∑ a∈U,(m a:ℝ)*‖z a‖^2)≤K :=
    (sum_le_sum_of_subset_of_nonneg h (by intros; positivity)).trans hE
  have count : ∑ a∈A,m a≤K := by
    exact_mod_cast (show (∑ a∈A,(m a:ℝ))≤K from (sum_le_sum fun a ha=>
      le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (mem_filter.mp ha).2)).trans (energy A (filter_subset ..)))
  obtain ⟨j,hj,hj',h⟩ := weighted A m z (mem_filter.mpr ⟨hu,by linarith⟩) hm count
  have head : (4:ℝ)^j≤‖∑ a∈A,(m a:ℂ)*z a^j‖ := by
    rw [show (4:ℝ)=(1/144)*576 by norm_num,mul_pow]
    exact (mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : K≤j))
      (pow_le_pow_left₀ (by norm_num) hZ j) (by positivity) (by positivity)).trans h
  have tail : ‖∑ a∈B,(m a:ℂ)*z a^j‖ ≤ K := by
    apply (norm_sum_le ..).trans ((sum_le_sum ?_).trans (energy B (filter_subset ..)))
    intro a ha; rw [norm_mul,Complex.norm_natCast,norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) (lt_of_not_ge (mem_filter.mp ha).2).le (by omega : 2≤j)) (by positivity)
  have split := sum_filter_add_sum_filter_not S (fun a=>1≤‖z a‖) (fun a=>(m a:ℂ)*z a^j)
  have ht := norm_sub_le (∑ a∈S,(m a:ℂ)*z a^j) (∑ a∈B,(m a:ℂ)*z a^j)
  rw [←split,add_sub_cancel_right] at ht
  have hpow : 1+3*(j:ℝ) ≤ (4:ℝ)^j := by
    simpa only [show (1:ℝ)+3=4 by norm_num,mul_comm (j:ℝ) 3] using one_add_mul_le_pow (by norm_num : (-2:ℝ)≤3) j
  refine ⟨j,hj,hj',?_⟩
  rw [←split]
  linarith only [head,tail,ht,hpow,show (K:ℝ)≤j by exact_mod_cast (show K≤j by omega)]
end GreenLocalGrid
namespace GreenLocalGrid
open Complex ArithmeticFunction
theorem der_zero : ∃ D : ℝ, 1≤D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t r : ℝ),
    0<r → r≤1 → ‖GreenMean.logDerivativeSeries (fun n : ℕ=>χ (n:ZMod q)) 0 ((1+r:ℝ)+(t:ℂ)*I)‖≤D/r := by
  refine ⟨12,by norm_num,?_⟩
  intro q _ χ t r hr hr1
  let s := ((1+r:ℝ):ℂ)+(t:ℂ)*I
  let c (n : ℕ) := (Λ n:ℂ)*χ (n:ZMod q)*(n:ℂ)^(-s)
  obtain ⟨F,H⟩ := GreenHybrid.mangoldt_mass (by linarith : 1<1+r)
  have hc (n : ℕ) : ‖c n‖≤Λ n*(n:ℝ)^(-(1+r)) := by
    rcases eq_or_ne n 0 with rfl|hn
    · simp [c]
    have hn0 : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn
    simp only [c,norm_mul,norm_real,Real.norm_of_nonneg vonMangoldt_nonneg]
    rw [← ofReal_natCast n,norm_cpow_eq_rpow_re_of_pos hn0]
    simp only [s,neg_re,add_re,ofReal_re,mul_I_re,ofReal_im,neg_zero,add_zero]
    gcongr
    exact mul_le_of_le_one_right vonMangoldt_nonneg (χ.norm_le_one _)
  have G := F.of_nonneg_of_le (fun n=>norm_nonneg (c n)) hc
  have h : GreenMean.logDerivativeSeries (fun n : ℕ=>χ (n:ZMod q)) 0 s=∑' n,c n := by simp [GreenMean.logDerivativeSeries,c]
  rw [h]
  apply (norm_tsum_le_tsum_norm G).trans ((G.tsum_le_tsum hc F).trans (H.trans ?_))
  rw [add_sub_cancel_left,div_le_div_iff_of_pos_right hr]
  linarith
theorem moment_energy {α : Type*} (S : Finset α) (m : α→ℕ) (s : ℂ) (w : α→ℂ)
    {r D C L : ℝ} (hr : 0<r) (hL : 1≤r*L) (hD : 0≤D)
    (hs : ∀ a∈S,r≤(s-w a).re) (f p : ℂ) (hf : ‖f‖≤D/r) (hp : ‖p‖≤1)
    (h0 : ‖f-p+(∑ a∈S,(m a:ℂ)/(s-w a))‖≤C*L) (hr1 : r≤1) :
    (∑ a∈S,(m a:ℝ)*‖(r:ℂ)/(s-w a)‖^2) ≤ (D+1+C)*(r*L) := by
  have each (a) (ha : a∈S) : (m a:ℝ)*‖(r:ℂ)/(s-w a)‖^2 ≤ r*((m a:ℂ)/(s-w a)).re := by
    have hn : s-w a≠0 := fun e=>by simpa [e,hr.not_ge] using hs a ha
    have hnorm : 0<normSq (s-w a) := Complex.normSq_pos.mpr hn
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le,div_pow,Complex.sq_norm,Complex.div_re]
    simp only [natCast_re,natCast_im,zero_mul]
    field_simp; nlinarith only [mul_le_mul_of_nonneg_left (hs a ha) (Nat.cast_nonneg (m a))]
  let z := ∑ a∈S,(m a:ℂ)/(s-w a)
  have hZ : z.re ≤ C*L+D/r+1 := by
    have h := (re_le_norm (f-p+z)).trans h0
    simp only [add_re,sub_re] at h
    linarith [abs_re_le_norm f,re_le_norm p,neg_le_abs f.re]
  calc ∑ a∈S,(m a:ℝ)*‖(r:ℂ)/(s-w a)‖^2 ≤ r*z.re := by
         dsimp [z]; rw [re_sum,mul_sum]; exact sum_le_sum each
       _ ≤ r*(C*L+D/r+1) := mul_le_mul_of_nonneg_left hZ hr.le
       _ ≤ _ := by
         have e : r*(C*L+D/r+1)=C*(r*L)+D+r := by field_simp
         rw [e]; nlinarith [mul_le_mul_of_nonneg_left hL hD]
end GreenLocalGrid
namespace GreenLocalGrid
open Complex Real
theorem recover {α : Type*} (S : Finset α) (m : α→ℕ) (s : ℂ) (w : α→ℂ)
    (F P : ℕ→ℂ) (hP : ∀ k, ‖P k‖≤1) {C B r L : ℝ}
    (hB : 1≤B) (hr : 0<r) (hsmall : r*B ≤ (1/1152:ℝ)^2)
    (hL : 1≤r*L) {K : ℕ} (hK : 1≤K) (hKL : (C+1)*(r*L)≤K)
    (hE : (1152:ℝ)^2*(∑ a∈S,(m a:ℝ)*‖(r:ℂ)/(s-w a)‖^2)≤K)
    {u : α} (hu : u∈S) (hm : 0 < m u) (hnear : 1/2≤‖(r:ℂ)/(s-w u)‖)
    (hF : ∀ k, ‖F k-P k+∑ a∈S,(m a:ℂ)/(s-w a)^(k+1)‖≤C*L*B^k) :
    ∃ k : ℕ,K≤k ∧ k≤2*K ∧ 1/(1152*r)^(k+1)≤‖F k‖ := by
  classical
  let t (a : α) := (1152:ℂ)*((r:ℂ)/(s-w a))
  have mass : (∑ a∈S,(m a:ℝ)*‖t a‖^2)≤K := by
    apply le_trans (le_of_eq ?_) hE; rw [mul_sum]; apply sum_congr rfl
    intro a _; dsimp [t]; rw [norm_mul]; norm_num; ring
  have close : 576≤‖t u‖ := by dsimp [t]; rw [norm_mul,show ‖(1152:ℂ)‖=1152 by norm_num]; linarith
  obtain ⟨j,hj,h2j,hSum⟩ := moment S m t hK mass hu hm close
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
  have hk : 1≤k := by omega
  let z := ∑ a∈S,(m a:ℂ)/(s-w a)^(k+1)
  have eq : ∑ a∈S,(m a:ℂ)*(t a)^(k+1)=((1152*r:ℝ):ℂ)^(k+1)*z := by
    rw [mul_sum]; apply sum_congr rfl; intro a _; dsimp [t]; push_cast; rw [mul_pow,div_pow,mul_pow]; ring
  rw [eq,norm_mul,norm_pow,norm_real,norm_of_nonneg (by positivity : 0≤1152*r)] at hSum
  have tri : ‖z‖ ≤ ‖F k‖ + (C*L*B^k+1) := by
    have h := norm_sub_le (F k-P k+z) (F k-P k)
    rw [add_sub_cancel_left] at h
    linarith [norm_sub_le (F k) (P k),hP k,hF k]
  have hr1 : r≤1 := by nlinarith [mul_le_mul_of_nonneg_left hB hr.le]
  have hL1 : 1≤L := by by_contra! he; nlinarith [mul_lt_mul_of_pos_left he hr]
  have hB1 : 1≤B^k := one_le_pow₀ hB
  have hCoef : r*(C*L*B^k+1) ≤ (K:ℝ)*B^k := by
    have H := mul_le_mul_of_nonneg_right hKL (show 0≤B^k by positivity)
    have H1 : 1≤L*B^k := one_le_mul_of_one_le_of_one_le hL1 hB1
    nlinarith only [H,mul_le_mul_of_nonneg_left H1 hr.le]
  have small : 1152*r*B ≤ 1/1152 := by nlinarith only [hsmall]
  have err : (1152*r)^(k+1)*(C*L*B^k+1) ≤ K := by
    calc _ = 1152*((1152*r)^k*(r*(C*L*B^k+1))) := by ring
         _ ≤ 1152*((1152*r)^k*(K*B^k)) := by gcongr
         _ = 1152*(K*(1152*r*B)^k) := by rw [mul_pow]; ring
         _ ≤ 1152*(K*(1/1152:ℝ)^k) := by gcongr
         _ ≤ 1152*(K*(1/1152:ℝ)^1) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk) (by positivity)) (by norm_num)
         _ = _ := by ring
  refine ⟨k,by omega,by omega,?_⟩
  rw [div_le_iff₀' (pow_pos (by positivity : 0<1152*r) _)]
  have h := mul_le_mul_of_nonneg_left tri (by positivity : 0≤(1152*r)^(k+1))
  rw [mul_add] at h
  linarith only [hSum,h,err,show (0:ℝ)≤K by positivity]
end GreenLocalGrid
open Complex
namespace GreenLocalGrid
def Expansion (R C B : ℝ) := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (σ t : ℝ),
    1<σ → σ≤2 → (diskZeros χ (2+t*I) R).Finite ∧ ∀ k : ℕ,
      ‖GreenMean.logDerivativeSeries (fun n : ℕ=>χ (n:ZMod q)) k (σ+t*I) -
        (if χ=1 then 1/((σ:ℂ)+t*I-1)^(k+1) else 0) +
        ∑ᶠ w ∈ diskZeros χ (2+t*I) R,(multiplicity χ w:ℂ)/((σ:ℂ)+t*I-w)^(k+1)‖
        ≤ C*Real.log (q*(|t|+2))*B^k
end GreenLocalGrid
end

namespace GlobalTheory.Lin

variable {q : ℕ} [NeZero q]
section
variable (χ : DirichletCharacter ℂ q)
def zerosBox (σ T : ℝ) : Set ℂ :=
  fun z => σ ≤ z.re ∧ z.re < 1 ∧ |z.im| ≤ T ∧ χ.LFunction z = 0
def ord (w : ℂ) := analyticOrderNatAt (LFunction χ) w
def zerosDisc := GreenLocalGrid.diskZeros χ
end
def derSeries := GreenMean.logDerivativeSeries
end GlobalTheory.Lin

namespace GreenLevel
open Complex GlobalTheory.Lin
open scoped Topology
theorem zero_order {m M : ℕ} [NeZero m] [NeZero M] (h : m ∣ M) (χ : DirichletCharacter ℂ m)
    {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    (LFunction (changeLevel h χ) s = 0 ↔ LFunction χ s = 0) ∧
      ord (changeLevel h χ) s = ord χ s := by
  let E (z : ℂ) := ∏ p ∈ M.primeFactors, (1 - χ p * (p:ℂ)^(-z))
  have ha : Differentiable ℂ E := by
    intro z
    apply DifferentiableAt.fun_finsetProd
    intro p hp
    have : NeZero p := ⟨(Nat.prime_of_mem_primeFactors hp).ne_zero⟩
    fun_prop
  have he : E s ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hnorm : ‖χ (p:ZMod m) * (p:ℂ)^(-s)‖ < 1 := by
      rw [norm_mul, norm_natCast_cpow_of_pos hprime.pos, neg_re]
      exact (mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg p) _) (χ.norm_le_one _)).trans_lt
        (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hprime.one_lt) (neg_lt_zero.mpr hs))
    exact sub_ne_zero.mpr (fun eq ↦ (by simpa [←eq] using hnorm : False))
  have hg : LFunction (changeLevel h χ) =ᶠ[𝓝 s] LFunction χ * E := by
    filter_upwards [eventually_ne_nhds h1] with z hz using LFunction_changeLevel h χ (.inr hz)
  refine ⟨by rw [hg.eq_of_nhds]; simp [he], ?_⟩
  have hL : AnalyticAt ℂ (LFunction χ) s :=
    (show DifferentiableOn ℂ (LFunction χ) ({1}:Set ℂ)ᶜ from fun z hz ↦
      (χ.differentiableAt_LFunction z (.inl hz)).differentiableWithinAt).analyticOnNhd isOpen_compl_singleton s h1
  simp only [ord, analyticOrderNatAt, analyticOrderAt_congr hg, analyticOrderAt_mul hL (ha.analyticAt s),
    (ha.analyticAt s).analyticOrderAt_eq_zero.mpr he, add_zero]
end GreenLevel

namespace GreenDisk
open Complex
theorem center_lower {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s.re = 2) :
    1/4 ≤ ‖χ.LFunction s‖ := by
  have hr : 1 < s.re := by rw [hs]; norm_num
  let f := LSeries.term (fun n : ℕ ↦ χ n) s
  have hsum : Summable f := χ.LSeriesSummable_of_one_lt_re hr
  have hf : χ.LFunction s = 1 + ∑' n : ℕ, f (n+2) := by
    rw [χ.LFunction_eq_LSeries hr, LSeries, ← hsum.sum_add_tsum_nat_add 2]
    congr 1
    simp [f, sum_range_succ]
  let b := fun n : ℕ ↦ 1 / (n : ℝ)^2
  have hζ : HasSum b (Real.pi^2/6) := hasSum_zeta_two
  have hshift : Summable (fun n : ℕ ↦ b (n+2)) := (summable_nat_add_iff 2).mpr hζ.summable
  have hz := hζ.summable.sum_add_tsum_nat_add 2
  rw [hζ.tsum_eq] at hz
  have hinit : ∑ n ∈ range 2, b n = 1 := by simp [b, sum_range_succ]
  rw [hinit] at hz
  have htail := tsum_of_norm_bounded hshift.hasSum (f := fun n : ℕ ↦ f (n+2)) (fun n ↦ by
    change ‖LSeries.term (fun n : ℕ ↦ χ n) s (n+2)‖ ≤ 1 / ((n+2 : ℕ):ℝ)^2
    rw [LSeries.norm_term_eq, if_neg (by omega), hs, Real.rpow_two]
    exact div_le_div_of_nonneg_right (χ.norm_le_one _) (by positivity))
  have h1 : (1 : ℝ) ≤ ‖χ.LFunction s‖ + ‖∑' n : ℕ, f (n+2)‖ := by
    calc
      _ = ‖χ.LFunction s - ∑' n : ℕ, f (n+2)‖ := by rw [hf, add_sub_cancel_right]; norm_num
      _ ≤ _ := norm_sub_le _ _
  nlinarith [Real.pi_lt_d2, Real.pi_pos, mul_nonneg (sub_nonneg.mpr Real.pi_lt_d2.le)
    (show 0 ≤ Real.pi + 3.15 by positivity)]
end GreenDisk

namespace GreenDisk

noncomputable def prefixSum (q : ℕ) (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  ∑ k ∈ range n, χ (k+1 : ℕ)
section
variable {q : ℕ} (χ : DirichletCharacter ℂ q)
noncomputable def average : ℂ := prefixSum q χ q / q
theorem prefixSum_Icc (n : ℕ) :
    prefixSum q χ n = ∑ k ∈ Icc 1 n, χ k := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    rw [prefixSum, sum_range_succ, ← prefixSum, ih, sum_Icc_succ_top (by omega : 1 ≤ n+1)]
theorem prefixSum_norm (n : ℕ) : ‖prefixSum q χ n‖ ≤ n := by
  calc
    _ ≤ ∑ _ ∈ range n, (1 : ℝ) := (norm_sum_le _ _).trans (sum_le_sum fun k _ ↦ χ.norm_le_one _)
    _ = _ := by simp
end
theorem discrepancy {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {t : ℝ} (ht : 0 ≤ t) :
    ‖prefixSum q χ ⌊t⌋₊ - average χ * (t : ℂ)‖ ≤ 3 * q := by
  let A := fun n : ℕ ↦ prefixSum q χ n - average χ * (n:ℂ)
  have hq : 0 < q := NeZero.pos _
  have hmean : ‖average χ‖ ≤ 1 := by
    rw [average, norm_div, Complex.norm_natCast, div_le_one (by positivity : (0:ℝ) < q)]
    exact prefixSum_norm χ _
  have hper : Function.Periodic A q := by
    intro n
    have hp : prefixSum q χ (n+q) = prefixSum q χ q + prefixSum q χ n := by
      rw [Nat.add_comm n q, prefixSum, sum_range_add]
      simp [prefixSum, Nat.cast_add]
    dsimp only [A]
    rw [hp, Nat.cast_add, mul_add, average]
    field_simp [(Nat.cast_ne_zero.mpr hq.ne' : (q:ℂ) ≠ 0)]
    ring
  have hAn (n : ℕ) : ‖A n‖ ≤ 2*q := by
    rw [← hper.map_mod_nat n]
    have hb : ((n%q : ℕ) : ℝ) ≤ q := by exact_mod_cast (Nat.mod_lt n hq).le
    calc
      _ ≤ ‖prefixSum q χ (n%q)‖ + ‖average χ * ((n%q:ℕ):ℂ)‖ := norm_sub_le _ _
      _ ≤ ((n%q:ℕ):ℝ) + ((n%q:ℕ):ℝ) := by
        rw [norm_mul, Complex.norm_natCast]
        exact add_le_add (prefixSum_norm χ _) (mul_le_of_le_one_left (by positivity) hmean)
      _ ≤ _ := by linarith
  have hfrac : ‖(⌊t⌋₊ : ℂ) - (t:ℂ)‖ ≤ 1 := by
    change ‖((⌊t⌋₊ : ℝ) : ℂ) - (t:ℂ)‖ ≤ 1
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [Nat.floor_le ht, Nat.lt_floor_add_one t]
  calc
    _ = ‖A ⌊t⌋₊ + average χ * ((⌊t⌋₊ : ℂ) - (t:ℂ))‖ := by congr 1; dsimp [A]; ring
    _ ≤ ‖A ⌊t⌋₊‖ + ‖average χ * ((⌊t⌋₊ : ℂ)-(t:ℂ))‖ := norm_add_le _ _
    _ ≤ 2 * q + 1 := by rw [norm_mul]; gcongr <;> first | exact hAn _ | exact mul_le_one₀ hmean (norm_nonneg _) hfrac
    _ ≤ _ := by
      have : (1:ℝ) ≤ q := by exact_mod_cast hq
      linarith
end GreenDisk

namespace GreenDisk
open Set Complex Asymptotics
open scoped Topology
noncomputable def tail (g : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ t in Set.Ioi (1:ℝ), g t * (t : ℂ) ^ (-(s+1))
theorem differentiable_tail {g : ℝ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hg : Measurable g) (h : ∀ t ∈ Set.Ioi 1, ‖g t‖ ≤ C) :
    DifferentiableOn ℂ (tail g) {s | 0 < s.re} := by
  let G := (Set.Ioi 1).indicator g
  have hmG : Measurable G := hg.indicator measurableSet_Ioi
  have hG (t : ℝ) : ‖G t‖ ≤ C := by
    by_cases ht : 1 < t
    · change ‖(Set.Ioi 1).indicator g t‖ ≤ C
      rw [indicator_of_mem (show t ∈ Set.Ioi 1 from ht)]
      exact h t ht
    · simp [G, ht, hC]
  have hloc : LocallyIntegrableOn G (Set.Ioi 0) :=
    (locallyIntegrableOn_const C).mono hmG.aestronglyMeasurable (.of_forall fun t ↦
      (hG t).trans (le_abs_self _))
  have htop : G =O[atTop] fun t : ℝ ↦ t ^ (-(0:ℝ)) :=
    IsBigO.of_bound C (.of_forall fun t ↦ by simpa using hG t)
  have heq : tail g = fun s ↦ mellin G (-s) := by
    ext1 s
    rw [tail, mellin]
    simp_rw [G, ← indicator_smul, integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 1)),
      smul_eq_mul, mul_comm (g _) _, neg_add']
  rw [heq]
  intro s hs
  have hbot : G =O[𝓝[>] 0] fun t : ℝ ↦ t ^ (-((-s).re - 1)) :=
    IsBigO.of_bound 0 (by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with t ht
      dsimp only [G]
      rw [indicator_of_notMem (s := Set.Ioi (1:ℝ)) (not_lt.mpr ht.2.le : t ∉ Set.Ioi 1)]
      simp)
  have hdiff := mellin_differentiableAt_of_isBigO_rpow (s := -s) hloc htop
    (by simpa using hs) hbot (sub_one_lt _)
  exact (hdiff.comp s differentiableAt_id.neg).differentiableWithinAt
section
variable {g : ℝ → ℂ} {C a : ℝ}
private theorem ae_norm_mul_cpow_le_of_bound (ha : 0 < a)
    (hg : ∀ t ∈ Set.Ioi a, ‖g t‖ ≤ C) (s : ℂ) :
    ∀ᵐ t ∂volume.restrict (Set.Ioi a), ‖g t * (t : ℂ) ^ (-(s + 1))‖ ≤ C * t ^ (-(s.re + 1)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (ha.trans ht)]
  simp only [neg_re, add_re, one_re]
  exact mul_le_mul_of_nonneg_right (hg t ht) (Real.rpow_nonneg (ha.trans ht).le _)
/-- If `g` is measurable with `‖g t‖ ≤ C` on `(a, ∞)`, `a > 0`, then `t ↦ g t * t ^ (-(s + 1))` is
integrable on `(a, ∞)` for `0 < Re s`. -/
theorem integrableOn_mul_cpow_of_bound (ha : 0 < a)
    (hgm : AEStronglyMeasurable g (volume.restrict (Set.Ioi a)))
    (hg : ∀ t ∈ Set.Ioi a, ‖g t‖ ≤ C) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ g t * (t : ℂ) ^ (-(s + 1))) (Set.Ioi a) :=
  Integrable.mono' ((integrableOn_Ioi_rpow_of_lt (by linarith : -(s.re + 1) < -1) ha).const_mul C)
    (hgm.mul (measurable_ofReal.pow_const _).aestronglyMeasurable)
    (ae_norm_mul_cpow_le_of_bound ha hg s)
/-- If `‖g t‖ ≤ C` on `(a, ∞)`, `a > 0`, then
`‖∫ t in Set.Ioi a, g t * t ^ (-(s + 1))‖ ≤ C * a ^ (-s.re) / s.re` on `Re(s) > 0`. -/
theorem norm_integral_mul_cpow_le_of_bound (ha : 0 < a)
    (hg : ∀ t ∈ Set.Ioi a, ‖g t‖ ≤ C) {s : ℂ} (hs : 0 < s.re) :
    ‖∫ t in Set.Ioi a, g t * (t : ℂ) ^ (-(s + 1))‖ ≤ C * a ^ (-s.re) / s.re := by
  calc
    _ ≤ ∫ t in Set.Ioi a, C * t ^ (-(s.re + 1)) :=
      norm_integral_le_of_norm_le ((integrableOn_Ioi_rpow_of_lt
        (by linarith : -(s.re + 1) < -1) ha).const_mul C) (ae_norm_mul_cpow_le_of_bound ha hg s)
    _ = C * a ^ (-s.re) / s.re := by
      have hexp : -(s.re + 1) + 1 = -s.re := by ring
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) ha, hexp, neg_div_neg_eq,
        mul_div_assoc]
end
end GreenDisk

namespace GreenDisk
open Complex Set Asymptotics
open scoped Topology
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
noncomputable def regular (s : ℂ) : ℂ := if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ q s
  else (s-1) * χ.LFunction s
theorem regular_diff : Differentiable ℂ (regular χ) := by
  change Differentiable ℂ (fun s ↦ regular χ s)
  by_cases h : χ = 1
  · simpa [regular, h] using DirichletCharacter.differentiable_LFunctionTrivChar₁ q
  · simp only [regular, if_neg h]
    exact (differentiable_id.sub_const (1:ℂ)).fun_mul (DirichletCharacter.differentiable_LFunction h)
theorem regular_eq {s : ℂ} (hs : s ≠ 1) : regular χ s = (s-1)*χ.LFunction s := by
  by_cases h : χ = 1
  · simp [regular, h, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs, DirichletCharacter.LFunctionTrivChar]
  · simp [regular, h]
noncomputable def residual (t : ℝ) : ℂ := prefixSum q χ ⌊t⌋₊ - average χ * (t:ℂ)
theorem residual_measurable : Measurable (residual χ) :=
  ((measurable_of_countable (prefixSum q χ)).comp Nat.measurable_floor).sub (measurable_const.mul measurable_ofReal)
theorem regular_integral {s : ℂ} (hs : 0 < s.re) :
    regular χ s = s * average χ + (s-1)*s*tail (residual χ) s := by
  have hd := differentiable_tail (show 0 ≤ 3*(q:ℝ) by positivity) (residual_measurable χ)
    (fun t ht ↦ discrepancy χ (zero_le_one.trans (le_of_lt ht)))
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hR : DifferentiableOn ℂ (fun s : ℂ ↦ s*average χ + (s-1)*s*tail (residual χ) s) {s | 0 < s.re} :=
    (differentiableOn_id.mul_const _).add (((differentiableOn_id.sub_const _).mul differentiableOn_id).mul hd)
  apply (regular_diff χ).differentiableOn.analyticOnNhd hopen |>.eqOn_of_preconnected_of_eventuallyEq
    (hR.analyticOnNhd hopen) (convex_halfSpace_re_gt 0).isPreconnected
    (by norm_num : (2:ℂ) ∈ {s : ℂ | 0 < s.re}) _ hs
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num : (2:ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
  change 1 < z.re at hz
  have h0 : z ≠ 1 := by rintro rfl; norm_num at hz
  have hs' : (-z).re < -1 := by simpa using hz
  have hO : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, χ k) =O[atTop] fun n : ℕ ↦ (n:ℝ)^((1:ℝ)) :=
    IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ by simpa [← prefixSum_Icc] using prefixSum_norm χ n)
  have hsum := LSeries_eq_mul_integral (fun n : ℕ ↦ χ n) zero_le_one hz (χ.LSeriesSummable_of_one_lt_re hz) hO
  have hdecomp : (∫ t in Set.Ioi (1:ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, χ k) * (t:ℂ)^(-(z+1))) =
      tail (residual χ) z + average χ * ∫ t in Set.Ioi (1:ℝ), (t:ℂ)^(-z) := by
    rw [tail, ← integral_const_mul, ← integral_add]
    · apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have ht0 : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
      dsimp only [Pi.add_apply, residual]
      rw [prefixSum_Icc, neg_add', cpow_sub _ _ ht0, cpow_one]
      field_simp
      ring
    · exact integrableOn_mul_cpow_of_bound one_pos ((residual_measurable χ).aestronglyMeasurable)
        (fun t ht ↦ discrepancy χ (zero_le_one.trans (le_of_lt ht))) (zero_lt_one.trans hz)
    · exact (integrableOn_Ioi_cpow_of_lt hs' zero_lt_one).const_mul _
  rw [regular_eq χ h0, χ.LFunction_eq_LSeries hz, hsum, hdecomp,
    integral_Ioi_cpow_of_lt hs' one_pos, ofReal_one, one_cpow]
  rw [show -z + 1 = -(z-1) by ring, neg_div_neg_eq]
  field_simp [sub_ne_zero.mpr h0]
  ring
theorem regular_bound {s : ℂ} (hs : (1:ℝ)/4 ≤ s.re) :
    ‖regular χ s‖ ≤ 13 * q * (‖s‖ + 1)^2 := by
  have hsp : 0 < s.re := by linarith
  have hb := norm_integral_mul_cpow_le_of_bound (g := residual χ) one_pos
    (fun t ht ↦ discrepancy χ (zero_le_one.trans (le_of_lt ht))) hsp
  simp only [Real.one_rpow, mul_one] at hb
  have hbound : ‖tail (residual χ) s‖ ≤ 12*q := hb.trans ((div_le_iff₀ hsp).mpr (by nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg q : (0:ℝ) ≤ q)]))
  have hq : (1:ℝ) ≤ q := by exact_mod_cast (NeZero.one_le (n := q))
  have hmean : ‖average χ‖ ≤ 1 := by
    rw [average, norm_div, norm_natCast, div_le_one (by positivity : (0:ℝ) < q)]
    exact prefixSum_norm χ _
  rw [regular_integral χ hsp]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul]
  calc
    _ ≤ ‖s‖ * 1 + ((‖s‖+1) * ‖s‖) * (12*q) := by
      gcongr
      simpa using norm_sub_le s 1
    _ ≤ _ := by nlinarith [norm_nonneg s, mul_nonneg (norm_nonneg s) (sub_nonneg.mpr hq),
      mul_nonneg (sq_nonneg ‖s‖) (Nat.cast_nonneg q : (0:ℝ) ≤ q)]
end GreenDisk

section
open Set Function
open scoped Topology
theorem AnalyticOnNhd.meromorphicOrderAt_ne_top_of_exists_ne_zero
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {U : Set 𝕜} {f : 𝕜 → E} (hf : AnalyticOnNhd 𝕜 f U) (hU : IsConnected U)
    (h0 : ∃ z ∈ U, f z ≠ 0) {z : 𝕜} (hz : z ∈ U) : meromorphicOrderAt f z ≠ ⊤ := by
  have hfin := (hf.meromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall hU).mp
  have hex : ∃ z : U, meromorphicOrderAt f z ≠ ⊤ := by
    obtain ⟨z, hz, hzero⟩ := h0
    refine ⟨⟨z, hz⟩, ?_⟩
    rw [(hf z hz).meromorphicOrderAt_eq, (hf z hz).analyticOrderAt_eq_zero.mpr hzero]
    simp
  exact hfin hex ⟨z, hz⟩
namespace GreenDisk
open MeromorphicOn Function
/-- Remove the inner disk's zeros by putting the quotient in meromorphic normal form on
the outer disk. Its local order there is the order of the function minus the inner divisor. -/
theorem factor {f : ℂ → ℂ} {c : ℂ} {r R : ℝ} (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hsub : r≤R) (hR : 0≤R) (hc : f c≠0) :
    let D := divisor f (closedBall c r)
    let P : ℂ→ℂ := ∏ᶠ w, (fun z:ℂ => z-w)^D w
    ∃ g : ℂ→ℂ, AnalyticOnNhd ℂ g (closedBall c R) ∧
      (∀ z∈closedBall c r, g z≠0) ∧ f=P*g := by
  classical
  let U := closedBall c r
  let V := closedBall c R
  let D := divisor f U
  let P : ℂ→ℂ := ∏ᶠ w, (fun z:ℂ=>z-w)^D w
  let Q := P⁻¹*f
  let g := toMeromorphicNFOn Q V
  have hUV : U⊆V := closedBall_subset_closedBall hsub
  have hP (z : ℂ) : AnalyticAt ℂ P z := Function.FactorizedRational.analyticAt ((hf.mono hUV).divisor_nonneg z)
  have horder (z : ℂ) : meromorphicOrderAt P z=(D z:WithTop ℤ) :=
    Function.FactorizedRational.meromorphicOrderAt_eq _ (D.finiteSupport (isCompact_closedBall _ _))
  have hQ : MeromorphicOn Q V := fun z hz=>(hP z).meromorphicAt.inv.mul (hf z hz).meromorphicAt
  have hnf : MeromorphicNFOn g V := meromorphicNFOn_toMeromorphicNFOn _ _
  have ho (z : ℂ) (hz : z∈V) : meromorphicOrderAt g z= -(D z:WithTop ℤ)+meromorphicOrderAt f z := by
    rw [meromorphicOrderAt_toMeromorphicNFOn hQ hz,meromorphicOrderAt_mul (hP z).meromorphicAt.inv (hf z hz).meromorphicAt,
      meromorphicOrderAt_inv,horder]
  have hinner (z : ℂ) (hz : z∈U) : meromorphicOrderAt g z=0 := by
    have hconn := (convex_closedBall c R).isConnected ⟨c,mem_closedBall_self hR⟩
    have hn := hf.meromorphicOrderAt_ne_top_of_exists_ne_zero hconn ⟨c,mem_closedBall_self hR,hc⟩ (hUV hz)
    rw [ho z (hUV hz),(hf.mono hUV).meromorphicOn.divisor_apply hz,WithTop.coe_untop₀_of_ne_top hn]
    obtain ⟨m,hm⟩ := WithTop.ne_top_iff_exists.mp hn
    rw [←hm]; simp
  have hg : AnalyticOnNhd ℂ g V := by
    intro z hz
    apply (hnf hz).meromorphicOrderAt_nonneg_iff_analyticAt.mp
    by_cases hm : z∈U
    · exact (hinner z hm).ge
    · rw [ho z hz,Function.notMem_support.mp (fun h=>hm (D.supportWithinDomain h))]
      simpa using (hf z hz).meromorphicOrderAt_nonneg
  refine ⟨g,hg,fun z hz=>(hnf (hUV hz)).meromorphicOrderAt_eq_zero_iff.mp (hinner z hz),?_⟩
  funext z
  by_cases hz : z∈V
  · apply ((hf z hz).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE ((hP z).mul (hg z hz)).continuousAt).mp ?_ |>.eq_of_nhds
    have hp := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hP z).meromorphicAt).mp (by rw [horder]; simp)
    filter_upwards [hQ.toMeromorphicNFOn_eq_self_on_nhdsNE hz,hp] with w hw hn
    change f w=P w*g w
    rw [show g w=Q w from hw]; simp [Q,hn]
  · have hn : P z≠0 := Function.FactorizedRational.ne_zero
      (Function.notMem_support.mp (fun h=>hz (hUV (D.supportWithinDomain h))))
    change f z=P z*g z
    rw [show g z=Q z from toMeromorphicNFOn_eq_self_on_compl hQ hz]; simp [Q,hn]
end GreenDisk
namespace Function.FactorizedRational
open scoped Topology
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {d : 𝕜 → ℤ}
/-- The value at `y` of the finitely supported product `∏ᶠ u, (· - u) ^ d u`, as a finite
product over the support of `d`. -/
theorem finprod_apply_eq_prod (hd : d.support.Finite) (y : 𝕜) :
    (∏ᶠ u, (· - u) ^ d u) y = ∏ u ∈ hd.toFinset, (y - u) ^ d u :=
  (congrFun (finprod_eq_fun hd) y).trans <|
    finprod_eq_prod_of_mulSupport_subset _ fun u hu ↦
      hd.mem_toFinset.2 fun h ↦ hu (by simp [h])
/-- **Logarithmic derivative of a factorized rational function.** If `d` has finite support,
then at a point `z` with `d z = 0` the logarithmic derivative of `∏ᶠ u, (· - u) ^ d u` is
`∑ᶠ u, d u / (z - u)`. -/
theorem logDeriv_eq_finsum (hd : d.support.Finite) {z : 𝕜} (hz : d z = 0) :
    logDeriv (∏ᶠ u, (· - u) ^ d u) z = ∑ᶠ u, (d u : 𝕜) / (z - u) := by
  classical
  have hzu (u : 𝕜) (hu : u ∈ hd.toFinset) : z - u ≠ 0 :=
    sub_ne_zero.2 fun h ↦ hd.mem_toFinset.1 hu (h ▸ hz)
  rw [show (∏ᶠ u, (· - u) ^ d u) = fun w ↦ ∏ u ∈ hd.toFinset, (w - u) ^ d u from
    funext (finprod_apply_eq_prod hd)]
  rw [logDeriv_prod (f := fun u w ↦ (w - u) ^ d u) (fun u hu ↦ zpow_ne_zero _ (hzu u hu))
      fun u hu ↦ (differentiableAt_id.sub_const u).zpow (.inl (hzu u hu)),
    finsum_eq_sum_of_support_subset (s := hd.toFinset)]
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [logDeriv_fun_zpow (f := fun w ↦ w - u) (by fun_prop)]
    simp [logDeriv_apply, div_eq_mul_inv]
  · exact fun u hu ↦ hd.mem_toFinset.2 fun h ↦ hu (by simp [h])
/-- A local factorization into a factorized rational function and a differentiable nonzero
cofactor identifies the remaining logarithmic derivative, with the same integer multiplicities
as the factorization. -/
theorem logDeriv_sub_sum_eq {f g : 𝕜 → 𝕜} (hd : d.support.Finite) {z : 𝕜}
    (hdz : d z = 0) (hg : DifferentiableAt 𝕜 g z) (hg₀ : g z ≠ 0)
    (hfg : f =ᶠ[𝓝 z] (∏ᶠ u, (· - u) ^ d u) * g) :
    logDeriv f z - ∑ u ∈ hd.toFinset, (d u : 𝕜) / (z - u) = logDeriv g z := by
  rw [(logDeriv_congr_nhds hfg).eq_of_nhds, Pi.mul_def,
    logDeriv_mul (f := ∏ᶠ u, (· - u) ^ d u) z (ne_zero hdz) hg₀
      (analyticAt (by simp [hdz])).differentiableAt hg,
    logDeriv_eq_finsum hd hdz,
    finsum_eq_sum_of_support_subset _ (s := hd.toFinset)
      (fun u hu ↦ hd.mem_toFinset.mpr fun hzero ↦ hu (by simp [hzero]))]
  simp
end Function.FactorizedRational
end

namespace GreenDisk
open Set Complex MeromorphicOn
open scoped Topology
theorem divisor_factor_bounds {f : ℂ → ℂ} {c : ℂ} {A : ℝ} (hA : 0 < A)
    (hf : AnalyticOnNhd ℂ f (closedBall c (7/4)))
    (hc : Real.exp (-A) ≤ ‖f c‖) (hm : ∀ z ∈ sphere c (7/4), ‖f z‖ ≤ Real.exp A) :
    let D := divisor f (closedBall c (27/16))
    let S := (D.finiteSupport (isCompact_closedBall _ _)).toFinset
    let n := ∑ u ∈ S, (D u).toNat
    let P : ℂ → ℂ := ∏ᶠ u, (fun z : ℂ ↦ z - u) ^ D u
    (n : ℝ) ≤ 2 * A / Real.log (28/27) ∧
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall c (7/4)) ∧
      (∀ z ∈ closedBall c (27/16), g z ≠ 0) ∧ f = P * g ∧
      ∀ z ∈ ball c (27/16), ‖g z‖ ≤ Real.exp ((2 + 2 * Real.log 32 / Real.log (28/27)) * A) * ‖g c‖ := by
  classical
  let D := divisor f (closedBall c (27/16))
  let hfin := D.finiteSupport (isCompact_closedBall _ _)
  let S := hfin.toFinset
  let n := ∑ u ∈ S, (D u).toNat
  let P : ℂ → ℂ := ∏ᶠ u, (fun z : ℂ ↦ z - u) ^ D u
  have hsub := closedBall_subset_closedBall (x := c) (by norm_num : (27:ℝ)/16 ≤ 7/4)
  have hD (u : ℂ) : 0 ≤ D u := (hf.mono hsub).divisor_nonneg u
  have hn (u : ℂ) : ((D u).toNat : ℤ) = D u := Int.toNat_of_nonneg (hD u)
  have hf0 := (Real.exp_pos (-A)).trans_le hc
  have h0 := norm_pos_iff.mp hf0
  have hcount : (n : ℝ) ≤ 2 * A / Real.log (28/27) := by
    have hj := AnalyticOnNhd.sum_divisor_le (r := 27/16) (R := 7/4)
      (by norm_num) (by norm_num) (Real.one_le_exp hA.le) (by simpa only [abs_of_pos (by norm_num : (0:ℝ) < 7/4)] using hf) h0 (by simpa only [abs_of_pos (by norm_num : (0:ℝ) < 7/4)] using hm)
    norm_num [abs_of_pos (by norm_num : (0:ℝ) < 27/16)] at hj
    rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 27/16)] at hj
    change ((∑ᶠ u, D u : ℤ) : ℝ) ≤ _ at hj
    rw [show (∑ᶠ u, D u) = (n : ℤ) from by
      rw [finsum_eq_sum_of_support_subset _ (s := S) (by simp [S])]
      simp [n, hn]] at hj
    push_cast at hj
    have hlog := Real.log_le_log (Real.exp_pos _) hc
    rw [Real.log_exp] at hlog
    rw [Real.log_div (Real.exp_ne_zero _) hf0.ne', Real.log_exp] at hj
    exact hj.trans (div_le_div_of_nonneg_right (by linarith) (Real.log_nonneg (by norm_num)))
  obtain ⟨g,hg,hg0,he⟩ := factor hf (by norm_num : (27:ℝ)/16≤7/4) (by norm_num) h0
  refine ⟨hcount, g, hg, hg0, he, ?_⟩
  have heval (w : ℂ) : ‖P w‖ = ∏ u ∈ S, dist w u ^ (D u).toNat := by
    rw [show P w = _ from Function.FactorizedRational.finprod_apply_eq_prod hfin w, norm_prod]
    refine Finset.prod_congr rfl fun u hu ↦ ?_
    rw [← hn u, zpow_natCast, norm_pow, dist_eq_norm, Int.toNat_natCast]
  have hroot (u : ℂ) (hu : u ∈ S) : dist u c ≤ 27/16 :=
    D.supportWithinDomain (hfin.mem_toFinset.mp hu)
  have hcen : ‖P c‖ ≤ 2^n := by
    rw [heval, ← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod (fun _ _ ↦ by positivity)
    intro u hu
    rw [dist_comm]; gcongr
    linarith [hroot u hu]
  have hb (w : ℂ) (hw : w ∈ sphere c (7/4)) : (1/16 : ℝ)^n ≤ ‖P w‖ := by
    rw [heval, ← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod (fun _ _ ↦ by positivity)
    intro u hu
    gcongr
    linarith [dist_triangle w u c, hroot u hu, mem_sphere.mp hw]
  have hgw (w : ℂ) (hw : w ∈ sphere c (7/4)) : ‖g w‖ ≤ Real.exp A * 16^n := by
    have hb' := mul_le_mul_of_nonneg_right (hb w hw) (norm_nonneg (g w))
    have hmw := hm w hw
    rw [he, Pi.mul_apply, norm_mul] at hmw
    have h := hb'.trans hmw
    rw [one_div, inv_pow, inv_mul_eq_div, div_le_iff₀ (by positivity)] at h
    exact h
  have hfg : ‖f c‖ ≤ 2^n * ‖g c‖ := by
    nth_rw 1 [he]; rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right hcen (norm_nonneg _)
  have hgc : 1 ≤ Real.exp A * (2^n * ‖g c‖) := by
    have h := mul_le_mul_of_nonneg_left (hc.trans hfg) (Real.exp_pos A).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  intro z hz
  have hgw' := norm_le_of_forall_mem_frontier_norm_le (isBounded_ball (x := c) (r := 7/4))
    (hg.differentiableOn.diffContOnCl_ball Subset.rfl)
    (fun w hw ↦ hgw w (frontier_ball_subset_sphere hw))
    (subset_closure (ball_subset_ball (by norm_num : (27:ℝ)/16 ≤ 7/4) hz))
  have hh := mul_le_mul_of_nonneg_left hgc (show 0 ≤ Real.exp A * 16^n by positivity)
  have he' : Real.exp A * 16^n * (Real.exp A * (2^n * ‖g c‖)) =
      Real.exp (2*A + n * Real.log 32) * ‖g c‖ := by
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num), two_mul, Real.exp_add]
    rw [show (32:ℝ)^n = 16^n * 2^n from by rw [← mul_pow]; norm_num]
    ring
  rw [mul_one, he'] at hh
  refine (hgw'.trans hh).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _))
  calc
    _ ≤ 2 * A + (2*A / Real.log (28/27)) * Real.log 32 := by gcongr
    _ = _ := by ring
end GreenDisk

namespace GreenDisk
open Complex Set
open scoped Topology
section
variable {g : ℂ → ℂ} {c : ℂ}
theorem primitive_log {r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (ball c r)) (hn : ∀ z ∈ ball c r, g z ≠ 0) :
    ∃ H : ℂ → ℂ, H c = 0 ∧ (∀ z ∈ ball c r, HasDerivAt H (logDeriv g z) z) ∧
      ∀ z ∈ ball c r, g z = g c * exp (H z) := by
  have hd : DifferentiableOn ℂ (logDeriv g) (ball c r) := (hg.deriv isOpen_ball).div hg hn
  obtain ⟨H, hc, hH⟩ := hd.isExactOn_ball.with_val_at c 0
  refine ⟨H, hc, hH, ?_⟩
  have hzero (z : ℂ) (hz : z ∈ ball c r) :
      HasDerivAt (fun w ↦ g w * exp (-H w)) 0 z := by
    have h := ((hg z hz).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.mul
      (hH z hz).neg.cexp
    have heq : deriv g z * exp (-H z) + g z * (exp (-H z) * -logDeriv g z) = 0 := by
      rw [logDeriv_apply]
      field_simp [hn z hz]
      ring
    exact heq ▸ h
  have hconst : EqOn (fun w ↦ g w * exp (-H w)) (fun _ ↦ g c) (ball c r) :=
    isOpen_ball.eqOn_of_deriv_eq (convex_ball c r).isPreconnected
      (fun z hz ↦ (hzero z hz).differentiableAt.differentiableWithinAt)
      (differentiableOn_const _) (fun z hz ↦ by rw [(hzero z hz).deriv]; simp)
      (mem_ball_self hr) (by simp [hc])
  intro z hz
  have := hconst hz
  simp only [exp_neg] at this
  exact (mul_inv_eq_iff_eq_mul₀ (exp_ne_zero _)).mp this
theorem log_envelope {r t A : ℝ}
    (ht : 0 < t) (htr : t < r) (hA : 0 < A)
    (hg : DifferentiableOn ℂ g (ball c r)) (hn : ∀ z ∈ ball c r, g z ≠ 0)
    (hM : ∀ z ∈ ball c r, ‖g z‖ ≤ Real.exp A * ‖g c‖) :
    ∃ H : ℂ → ℂ, (∀ z ∈ ball c r, HasDerivAt H (logDeriv g z) z) ∧
      ∀ z ∈ closedBall c t, ‖H z‖ ≤ 2 * A * t / (r - t) := by
  have hr := ht.trans htr
  obtain ⟨H, hc, hH, hE⟩ := primitive_log hr hg hn
  refine ⟨H, hH, ?_⟩
  let F := fun w : ℂ ↦ H (w + c)
  have hmem (w : ℂ) (hw : w ∈ ball 0 r) : w + c ∈ ball c r := by
    simpa [mem_ball, dist_eq_norm] using hw
  have hF : DifferentiableOn ℂ F (ball 0 r) := fun w hw ↦
    ((hH _ (hmem w hw)).differentiableAt.comp w (differentiableAt_id.add_const c)).differentiableWithinAt
  have hRe : MapsTo F (ball 0 r) {z | z.re ≤ A} := by
    intro w hw
    have hb := hM _ (hmem w hw)
    rw [hE _ (hmem w hw), norm_mul, norm_exp, mul_comm] at hb
    exact Real.exp_le_exp.mp (le_of_mul_le_mul_right hb (norm_pos_iff.mpr (hn _ (mem_ball_self hr))))
  intro z hz
  have hzt := mem_closedBall_iff_norm.mp hz
  have hz' : z - c ∈ ball 0 r := mem_ball_zero_iff.mpr (hzt.trans_lt htr)
  have h := borelCaratheodory_zero hA hF hRe hr hz' (by simpa [F] using hc)
  simpa [F] using h.trans (div_le_div₀ (by positivity) (by gcongr) (by linarith) (by linarith) :
    2 * A * ‖z - c‖ / (r - ‖z - c‖) ≤ 2 * A * t / (r - t))
end
end GreenDisk

namespace GreenDisk
open Complex Set
theorem log_taylor {g : ℂ → ℂ} {c s : ℂ} {A d : ℝ} (hA : 0 < A) (hd : 0 < d)
    (hs : d + dist s c ≤ 8 / 5)
    (hg : DifferentiableOn ℂ g (ball c (27/16)))
    (hn : ∀ z ∈ ball c (27/16), g z ≠ 0)
    (hM : ∀ z ∈ ball c (27/16), ‖g z‖ ≤ Real.exp A * ‖g c‖) (k : ℕ) :
    ‖iteratedDeriv k (logDeriv g) s / (k.factorial : ℂ)‖ ≤ 3392 * A / d ^ k := by
  obtain ⟨H, hH, hB⟩ := log_envelope (t := 53/32) (by norm_num) (by norm_num) hA hg hn hM
  have hH' : DifferentiableOn ℂ H (ball c (27/16)) := fun z hz ↦
    (hH z hz).differentiableAt.differentiableWithinAt
  have hbound (z : ℂ) (hz : dist z c ≤ 8/5) : ‖logDeriv g z‖ ≤ 3392 * A := by
    have hm : z ∈ ball c (27/16) := by rw [mem_ball]; linarith
    rw [← (hH z hm).deriv]
    have h := norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ) < 1/32)
      (hH'.diffContOnCl_ball (closedBall_subset_ball' (by linarith : 1/32 + dist z c < 27/16)))
      (fun w hw ↦ hB w (by
        rw [mem_closedBall]
        linarith [dist_triangle w z c, mem_sphere.mp hw]))
    convert h using 1 <;> ring
  have hdiff : DifferentiableOn ℂ (logDeriv g) (ball c (27/16)) :=
    (hg.deriv isOpen_ball).div hg hn
  have h := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hd
    (hdiff.diffContOnCl_ball (closedBall_subset_ball' (by linarith : d + dist s c < 27/16)))
    (fun z hz ↦ hbound z (by linarith [dist_triangle z s c, mem_sphere.mp hz]))
  rw [norm_div, norm_natCast, div_le_iff₀ (by positivity)]
  exact h.trans_eq (by ring)
end GreenDisk

section
open scoped Nat
namespace TauCeti
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
@[simp]
theorem iteratedDeriv_const_div (k : ℕ) (c x : 𝕜) :
    iteratedDeriv k (fun y ↦ c / y) x = (-1) ^ k * k ! * c / x ^ (k + 1) := by
  simp_rw [div_eq_mul_inv c, iteratedDeriv_const_mul_field, iteratedDeriv_eq_iterate,
    iter_deriv_inv]
  rw [show (-1 - k : ℤ) = -((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
  ring
end TauCeti
open scoped Nat
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
private theorem contDiffAt_div_sub (a ρ c : 𝕜) (n : WithTop ℕ∞) (h : ρ = c → a = 0) :
    ContDiffAt 𝕜 n (fun z ↦ a / (z - ρ)) c := by
  by_cases hρ : ρ = c
  · simp [hρ, h hρ, contDiffAt_const]
  · have hne := sub_ne_zero.mpr (Ne.symm hρ)
    fun_prop
namespace Finset
section
variable (S : Finset 𝕜) (m : 𝕜 → 𝕜) (c : 𝕜)
/-- A finite partial-fraction sum `z ↦ ∑ ρ ∈ S, m ρ / (z - ρ)` is `C^n` at `c`, provided any pole
at `c` itself has weight `m c = 0`. -/
theorem contDiffAt_sum_div_sub (n : WithTop ℕ∞)
    (hc : c ∈ S → m c = 0) : ContDiffAt 𝕜 n (fun z ↦ ∑ ρ ∈ S, m ρ / (z - ρ)) c :=
  ContDiffAt.sum fun ρ hρ ↦ contDiffAt_div_sub _ _ _ _ (by rintro rfl; exact hc hρ)
/-- The `k`-th iterated derivative of `z ↦ ∑ ρ ∈ S, m ρ / (z - ρ)` at `c` is
`(-1) ^ k * k ! * ∑ ρ ∈ S, m ρ / (c - ρ) ^ (k + 1)`. A pole at `c` itself is allowed when its
weight `m c` is zero. -/
theorem iteratedDeriv_sum_div_sub (k : ℕ)
    (hc : c ∈ S → m c = 0) :
    iteratedDeriv k (fun z ↦ ∑ ρ ∈ S, m ρ / (z - ρ)) c =
      ((-1 : 𝕜) ^ k * k !) * ∑ ρ ∈ S, m ρ / (c - ρ) ^ (k + 1) := by
  have ha (ρ : 𝕜) (hρ : ρ ∈ S) : ContDiffAt 𝕜 k (fun z ↦ m ρ / (z - ρ)) c :=
    contDiffAt_div_sub _ _ _ _ (by rintro rfl; exact hc hρ)
  rw [iteratedDeriv_fun_sum ha, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ρ _
  rw [congrFun (iteratedDeriv_comp_sub_const (n := k) (f := fun y ↦ m ρ / y) (s := ρ)) c,
    TauCeti.iteratedDeriv_const_div]
  ring
end
end Finset
end

namespace GreenDisk
open Set Complex MeromorphicOn
open scoped Topology
theorem expansion {f : ℂ → ℂ} {c s : ℂ} {A d : ℝ} (hA : 0 < A) (hd : 0 < d)
    (hs : d + dist s c ≤ 8 / 5) (hfs : f s ≠ 0)
    (hf : AnalyticOnNhd ℂ f (closedBall c (7/4)))
    (hc : Real.exp (-A) ≤ ‖f c‖) (hm : ∀ z ∈ sphere c (7/4), ‖f z‖ ≤ Real.exp A) (k : ℕ) :
    let D := divisor f (closedBall c (27/16))
    let S := (D.finiteSupport (isCompact_closedBall _ _)).toFinset
    (∑ u ∈ S, ((D u).toNat : ℝ)) ≤ 2 * A / Real.log (28/27) ∧
    ‖(-1 : ℂ)^k * iteratedDeriv k (logDeriv f) s / (k.factorial : ℂ) -
        ∑ u ∈ S, (D u : ℂ) / (s-u)^(k+1)‖ ≤
      3392 * ((2 + 2 * Real.log 32 / Real.log (28/27)) * A) / d^k := by
  classical
  let D := divisor f (closedBall c (27/16))
  let hfin := D.finiteSupport (isCompact_closedBall _ _)
  let S := hfin.toFinset
  obtain ⟨hcount, g, hg, hgn, hfg, hgb⟩ := divisor_factor_bounds hA hf hc hm
  refine ⟨by simpa [Nat.cast_sum] using hcount, ?_⟩
  have hin : s ∈ ball c (27/16) := by rw [mem_ball]; linarith
  have hsub := closedBall_subset_closedBall (x := c) (by norm_num : (27:ℝ)/16 ≤ 7/4)
  have hfr := hf.mono hsub
  have hzD (z : ℂ) (hz : z ∈ closedBall c (27/16)) (h0 : f z ≠ 0) : D z = 0 := by
    dsimp only [D]
    rw [hfr.meromorphicOn.divisor_apply hz, (hfr z hz).meromorphicOrderAt_eq,
      (hfr z hz).analyticOrderAt_eq_zero.mpr h0]
    simp
  have hfs' := hfr s (ball_subset_closedBall hin)
  have hgs := hg s (hsub (ball_subset_closedBall hin))
  have hcoef := log_taylor (g := g) (c := c) (by positivity) hd hs
    (hg.differentiableOn.mono (ball_subset_closedBall.trans hsub))
    (fun z hz ↦ hgn z (ball_subset_closedBall hz)) hgb k
  let V := fun z ↦ ∑ u ∈ S, (D u : ℂ) / (z-u)
  have heq : (fun z ↦ logDeriv f z - V z) =ᶠ[𝓝 s] logDeriv g := by
    filter_upwards [isOpen_ball.mem_nhds hin, hfs'.continuousAt.eventually_ne hfs] with z hz h0
    exact Function.FactorizedRational.logDeriv_sub_sum_eq hfin (hzD z (ball_subset_closedBall hz) h0)
      (hg z (hsub (ball_subset_closedBall hz))).differentiableAt (hgn z (ball_subset_closedBall hz))
      (.of_eq hfg)
  have hsn : s ∈ S → (D s : ℂ) = 0 := fun _ ↦ by simp [hzD s (ball_subset_closedBall hin) hfs]
  have hlog : ContDiffAt ℂ k (logDeriv f) s := (hfs'.deriv.div hfs' hfs).contDiffAt
  have hpol : ContDiffAt ℂ k V s := S.contDiffAt_sum_div_sub (fun u ↦ (D u : ℂ)) s k hsn
  have hiter := heq.iteratedDeriv_eq (n := k)
  rw [iteratedDeriv_fun_sub hlog hpol] at hiter
  change iteratedDeriv k (logDeriv f) s - iteratedDeriv k (fun z ↦ ∑ u ∈ S, (D u : ℂ) / (z-u)) s
      = iteratedDeriv k (logDeriv g) s at hiter
  rw [S.iteratedDeriv_sum_div_sub _ s k hsn] at hiter
  have sign : (-1:ℂ)^k * (-1:ℂ)^k = 1 := by rw [← mul_pow]; simp
  have hk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  calc
    _ = ‖(-1 : ℂ)^k * (iteratedDeriv k (logDeriv g) s / (k.factorial : ℂ))‖ := by
      rw [← hiter, ← mul_div_assoc, mul_sub, sub_div]
      simp only [← mul_assoc, sign, one_mul, mul_div_cancel_left₀ _ hk]
      rfl
    _ ≤ _ := by simpa using hcoef
end GreenDisk

namespace GreenDisk
open Complex Set
open scoped Topology
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
noncomputable def entire : ℂ → ℂ :=
  if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ q else χ.LFunction
theorem entire_diff : Differentiable ℂ (entire χ) := by
  by_cases h : χ = 1
  · simpa [entire, h] using DirichletCharacter.differentiable_LFunctionTrivChar₁ q
  · simpa [entire, h] using DirichletCharacter.differentiable_LFunction h
theorem entire_growth {s : ℂ} (hs : (1:ℝ)/4 ≤ s.re) :
    ‖entire χ s‖ ≤ 200 * q * (‖s‖+1)^2 := by
  by_cases hχ : χ = 1
  · have h := regular_bound χ hs
    simpa only [entire, regular, if_pos hχ] using h.trans
      (show 13 * q * (‖s‖+1)^2 ≤ 200 * q * (‖s‖+1)^2 by gcongr; norm_num)
  rw [entire, if_neg hχ]
  have haway (w : ℂ) (hw : (1:ℝ)/4 ≤ w.re) (hw' : 1/2 ≤ ‖w-1‖) :
      ‖χ.LFunction w‖ ≤ 26*q*(‖w‖+1)^2 := by
    have h := regular_bound χ hw
    rw [regular, if_neg hχ, norm_mul] at h
    nlinarith [mul_le_mul_of_nonneg_right hw' (norm_nonneg (χ.LFunction w))]
  by_cases h : 1/2 ≤ ‖s-1‖
  · exact (haway s hs h).trans (by gcongr; norm_num)
  have hb (w : ℂ) (hw : w ∈ sphere 1 (1/2)) : ‖χ.LFunction w‖ ≤ 200*q := by
    have hd := mem_sphere_iff_norm.mp hw
    have hr := (abs_le.mp (abs_re_le_norm (w-1))).1
    have hwre : 1/4 ≤ w.re := by simp only [sub_re, one_re, hd] at hr; linarith
    have hwN : ‖w‖+1 ≤ 5/2 := by linarith [norm_le_norm_sub_add w 1, norm_one (α := ℂ)]
    refine (haway w hwre hd.ge).trans ?_
    calc
      _ ≤ 26*q*((5/2:ℝ)^2) := by gcongr
      _ ≤ _ := by nlinarith [Nat.cast_nonneg q (α := ℝ)]
  have hsmall := norm_le_of_forall_mem_frontier_norm_le (isBounded_ball (x := (1:ℂ)) (r := 1/2))
    (DirichletCharacter.differentiable_LFunction hχ).diffContOnCl
    (fun w hw ↦ hb w (frontier_ball_subset_sphere hw))
    (subset_closure (mem_ball_iff_norm.mpr (lt_of_not_ge h)))
  exact hsmall.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith [norm_nonneg s])))
theorem disk_data (t : ℝ) :
    let c : ℂ := 2 + t*I
    let L := Real.log ((q:ℝ)*(|t|+2))
    Real.exp (-(13*L)) ≤ ‖entire χ c‖ ∧
      ∀ z ∈ sphere c (7/4), ‖entire χ z‖ ≤ Real.exp (13*L) := by
  let c : ℂ := 2+t*I
  let U : ℝ := q*(|t|+2)
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast (NeZero.one_le (n := q))
  have ht : 2 ≤ |t|+2 := by linarith [abs_nonneg t]
  have hu : |t|+2 ≤ U := le_mul_of_one_le_left (by linarith) hq
  have hU : 2 ≤ U := ht.trans hu
  have hu0 : 0 < U := by linarith
  have he : Real.exp (13*Real.log U) = U^(13:ℕ) := by
    rw [show (13:ℝ) = ((13:ℕ):ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hu0]
  have hc : c.re = 2 := by simp [c]
  have hcim : c.im = t := by simp [c]
  have hmul : |t| + 2 ≤ U := hu
  have hpow : (2:ℝ)^10 ≤ U^10 := pow_le_pow_left₀ (by norm_num) hU _
  constructor
  · have h4 : (4:ℝ) ≤ U^13 := by
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hU 13
      norm_num at this
      linarith
    have hL := center_lower χ hc
    have hlower : 1/4 ≤ ‖entire χ c‖ := by
      by_cases hχ : χ = 1
      · have hne : c ≠ 1 := by intro heq; rw [heq] at hc; norm_num at hc
        have hreg := regular_eq χ hne
        rw [regular, if_pos hχ] at hreg
        rw [entire, if_pos hχ, hreg, norm_mul]
        exact hL.trans (le_mul_of_one_le_left (norm_nonneg _) (by
          have h := re_le_norm (c-1)
          norm_num [sub_re, hc] at h
          exact h))
      · simpa [entire, hχ] using hL
    change Real.exp (-(13*Real.log U)) ≤ ‖entire χ c‖
    rw [Real.exp_neg, he]
    simpa only [one_div] using (one_div_le_one_div_of_le (by norm_num) h4).trans hlower
  · intro z hz
    have hz' := mem_sphere_iff_norm.mp hz
    change ‖z-c‖ = 7/4 at hz'
    have hr := (abs_le.mp (abs_re_le_norm (z-c))).1
    have hre : 1/4 ≤ z.re := by simp only [sub_re, hc, hz'] at hr; linarith
    have hcen : ‖c‖ ≤ |t|+2 := by simpa [hc,hcim,add_comm] using norm_le_abs_re_add_abs_im c
    have hn : ‖z‖+1 ≤ 3*(|t|+2) := by linarith [norm_le_norm_sub_add z c]
    change ‖entire χ z‖ ≤ Real.exp (13*Real.log U)
    rw [he]
    calc
      _ ≤ 200*q*(‖z‖+1)^2 := entire_growth χ hre
      _ ≤ 200*q*(3*(|t|+2))^2 := by gcongr
      _ = 1800*U*(|t|+2) := by unfold U; ring
      _ ≤ 1800*U*U := by gcongr
      _ ≤ U^13 := by
        have h11 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hU 11
        norm_num at h11
        calc 1800*U*U ≤ U^11*(U*U) := by
               rw [mul_assoc]
               gcongr
               linarith
             _ = _ := by ring
end GreenDisk

namespace GreenDisk
open Complex ArithmeticFunction Set GlobalTheory.Lin
open scoped Topology
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
private noncomputable abbrev coeff (n : ℕ) : ℂ := χ n * (vonMangoldt n : ℂ)
private noncomputable def pole : ℂ := if χ=1 then 1 else 0
theorem entire_pole {z : ℂ} (hz : z ≠ 1) (hL : χ.LFunction z ≠ 0) :
    logDeriv (entire χ) z = pole χ / (z-1) + logDeriv χ.LFunction z := by
  by_cases hχ : χ=1
  · have he : entire χ =ᶠ[𝓝 z] ((fun w : ℂ ↦ w-1)*χ.LFunction) := by
      filter_upwards [eventually_ne_nhds hz] with w hw
      simpa [entire, regular, hχ] using (show regular χ w = _ from regular_eq χ hw)
    rw [(logDeriv_congr_nhds he).eq_of_nhds, Pi.mul_def, logDeriv_mul (f := fun w : ℂ ↦ w-1) (g := χ.LFunction) z (sub_ne_zero.mpr hz) hL
      (differentiableAt_id.sub_const _) (χ.differentiableAt_LFunction _ (.inl hz))]
    simp [pole, hχ, logDeriv_apply, deriv_sub_const]
  · simp [entire, pole, hχ]
theorem regularized_taylor {s : ℂ} (hs : 1<s.re) (k : ℕ) :
    (-1 : ℂ)^k * iteratedDeriv k (logDeriv (entire χ)) s / (k.factorial:ℂ) =
      (if χ=1 then 1/(s-1)^(k+1) else 0) - derSeries (fun n : ℕ ↦ χ n) k s := by
  have hsn : s ≠ 1 := by rintro rfl; norm_num at hs
  have heq : logDeriv (entire χ) =ᶠ[𝓝 s] fun z ↦ pole χ / (z-1) - LSeries (coeff χ) z := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs] with z hz
    have h1 : z ≠ 1 := by rintro rfl; norm_num at hz
    rw [entire_pole χ h1 (χ.LFunction_ne_zero_of_one_le_re (.inr h1) hz.le),
      show LSeries (coeff χ) z = _ from χ.LSeries_twist_vonMangoldt_eq hz, logDeriv_apply,
      χ.deriv_LFunction_eq_deriv_LSeries hz, χ.LFunction_eq_LSeries hz, neg_div, sub_neg_eq_add]
  have habs : LSeries.abscissaOfAbsConv (coeff χ) < s.re :=
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (x := (1:ℝ))
      (fun u hu ↦ χ.LSeriesSummable_twist_vonMangoldt (by simpa using hu))).trans_lt (by exact_mod_cast hs)
  have hptr : ContDiffAt ℂ k (fun z : ℂ ↦ pole χ / (z-1)) s := by fun_prop (disch := exact sub_ne_zero.mpr hsn)
  have hr := heq.iteratedDeriv_eq (n := k)
  rw [iteratedDeriv_fun_sub hptr ((LSeries_analyticOnNhd _ s habs).contDiffAt), LSeries_iteratedDeriv k habs,
    congrFun (iteratedDeriv_comp_sub_const (n := k) (f := fun y ↦ pole χ / y) (s := 1)) s,
    TauCeti.iteratedDeriv_const_div] at hr
  have hpow (j n : ℕ) : (LSeries.logMul^[j] (coeff χ)) n = Complex.log n^j*coeff χ n := by
    induction j with
    | zero => simp
    | succ j ih => simp only [Function.iterate_succ_apply', LSeries.logMul, ih, pow_succ]; ring
  have hDS : LSeries (LSeries.logMul^[k] (coeff χ)) s / (k.factorial:ℂ) =
      derSeries (fun n : ℕ ↦ χ n) k s := by
    rw [LSeries, derSeries, ← tsum_div_const]
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn, hpow, coeff, cpow_neg,
        ← ofReal_natCast n, ← ofReal_log (Nat.cast_nonneg n)]
      ring
  have hsign : (-1:ℂ)^k * (-1:ℂ)^k = 1 := by rw [← mul_pow]; simp
  rw [hr, ← hDS]
  have hk : (k.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  by_cases hχ : χ=1 <;> simp only [pole, hχ, if_true, if_false, mul_sub, sub_div, mul_div_assoc',
      ← mul_assoc, hsign, one_mul, mul_one, mul_zero, zero_div]
  all_goals field_simp
end GreenDisk

namespace GreenDisk
open Complex Set GlobalTheory.Lin MeromorphicOn
open scoped Topology
section
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
theorem analytic_L :
    AnalyticOnNhd ℂ χ.LFunction ({1}ᶜ : Set ℂ) :=
  (show DifferentiableOn ℂ χ.LFunction {1}ᶜ from fun w hw =>
    (χ.differentiableAt_LFunction w (.inl hw)).differentiableWithinAt).analyticOnNhd isClosed_singleton.isOpen_compl
theorem order_finite {w : ℂ} (h1 : w≠1) :
    analyticOrderAt χ.LFunction w≠⊤ := by
  apply (analytic_L χ).analyticOrderAt_ne_top_of_isPreconnected
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1:ℂ)).isPreconnected (x:=2) (by simp) h1
  rw [((analytic_L χ) 2 (by simp)).analyticOrderAt_eq_zero.mpr
    (χ.LFunction_ne_zero_of_one_le_re (.inr (by norm_num)) (by norm_num))]
  simp
theorem entire_one : entire χ 1≠0 := by
  by_cases h : χ=1
  · simpa [entire,h] using LFunctionTrivChar₁_apply_one_ne_zero q
  · simpa [entire,h] using LFunction_apply_one_ne_zero h
theorem entire_zero_iff {w : ℂ} (h1 : w≠1) :
    entire χ w=0 ↔ χ.LFunction w=0 := by
  by_cases h : χ=1
  · have he := regular_eq χ h1
    rw [regular,if_pos h] at he
    rw [entire,if_pos h,he]
    simp [sub_ne_zero.mpr h1]
  · simp [entire,h]
theorem divisor_order {w c : ℂ} {r : ℝ}
    (hw : w ∈ closedBall c r) (h1 : w ≠ 1) :
    (divisor (entire χ) (closedBall c r) w).toNat = ord χ w := by
  have hD := (entire_diff χ).analyticAt w
  have hU : AnalyticOnNhd ℂ (entire χ) (closedBall c r) := fun z _ ↦ (entire_diff χ).analyticAt z
  have hdiv : divisor (entire χ) (closedBall c r) w = (analyticOrderNatAt (entire χ) w : ℤ) := by
    rw [hU.meromorphicOn.divisor_apply hw, hD.meromorphicOrderAt_eq, analyticOrderNatAt]
    cases analyticOrderAt (entire χ) w <;> simp
  rw [hdiv, Int.toNat_natCast]
  change (analyticOrderAt (entire χ) w).toNat=(analyticOrderAt χ.LFunction w).toNat
  by_cases hχ : χ = 1
  · have hev : entire χ =ᶠ[𝓝 w] ((fun z : ℂ ↦ z-1)*χ.LFunction) := by
      filter_upwards [eventually_ne_nhds h1] with z hz
      simpa [entire, regular, hχ] using regular_eq χ hz
    have hL := analytic_L χ w h1
    have ha : AnalyticAt ℂ (fun z : ℂ ↦ z-1) w := analyticAt_id.sub analyticAt_const
    rw [analyticOrderAt_congr hev, analyticOrderAt_mul ha hL, ha.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr h1), zero_add]
  · simp [entire, hχ]
theorem divisor_support (t : ℝ) :
    let c := (2:ℂ)+t*I
    let D := divisor (entire χ) (closedBall c (27/16))
    let S := (D.finiteSupport (isCompact_closedBall _ _)).toFinset
    (S : Set ℂ) = zerosDisc χ c (27/16) ∧
      ∀ w ∈ S, (D w).toNat = ord χ w ∧ (D w : ℂ) = (ord χ w : ℂ) := by
  classical
  let c := (2:ℂ)+t*I
  let D := divisor (entire χ) (closedBall c (27/16))
  let S := (D.finiteSupport (isCompact_closedBall _ _)).toFinset
  have hreg := entire_diff χ
  have hU : AnalyticOnNhd ℂ (entire χ) (closedBall c (27/16)) := fun z _ ↦ hreg.analyticAt z
  have hconn := (convex_closedBall c (27/16:ℝ)).isConnected ⟨c,mem_closedBall_self (by norm_num)⟩
  obtain ⟨hl,hu⟩ := disk_data χ t
  have hf0 : entire χ c ≠ 0 := norm_pos_iff.mp ((Real.exp_pos _).trans_le hl)
  have hz0 := hU.meromorphicNFOn.zero_set_eq_divisor_support (fun w ↦
    hU.meromorphicOrderAt_ne_top_of_exists_ne_zero hconn ⟨c,mem_closedBall_self (by norm_num),hf0⟩ w.property)
  have hS : (S : Set ℂ) = zerosDisc χ c (27/16) := by
    ext w
    change w ∈ (D.finiteSupport (isCompact_closedBall _ _)).toFinset ↔ _
    rw [Set.Finite.mem_toFinset]
    change w ∈ Function.support ((divisor (entire χ) (closedBall c (27/16))) : ℂ → ℤ) ↔ _
    rw [← hz0]
    change (w ∈ closedBall c (27/16) ∧ entire χ w=0) ↔ ‖w-c‖≤27/16 ∧ (χ≠1 ∨ w≠1) ∧ χ.LFunction w=0
    rw [mem_closedBall_iff_norm]
    by_cases hw : w=1
    · subst w
      simp [entire_one χ]
      exact fun _ hχ=>LFunction_apply_one_ne_zero hχ
    · simp [entire_zero_iff χ hw,hw]
  have hmult {w : ℂ} (hw : w∈S) : (D w).toNat=ord χ w := by
    have hZ : w∈zerosDisc χ c (27/16) := hS ▸ Finset.mem_coe.mpr hw
    exact divisor_order χ (mem_closedBall_iff_norm.mpr hZ.1)
      (fun e=>χ.LFunction_ne_zero_of_one_le_re hZ.2.1 (by simp [e]) hZ.2.2)
  have hcast {w : ℂ} (hw : w ∈ S) : (D w : ℂ) = (ord χ w : ℂ) := by
    have hh : D w = (ord χ w : ℤ) := (Int.toNat_of_nonneg (hU.divisor_nonneg w)).symm.trans (congrArg (fun n : ℕ ↦ (n:ℤ)) (hmult hw))
    exact_mod_cast hh
  exact ⟨hS, fun _ hw ↦ ⟨hmult hw, hcast hw⟩⟩
theorem one_le_order {w : ℂ}
    (h1 : w ≠ 1) (hz : χ.LFunction w = 0) : 1 ≤ ord χ w := by
  exact ENat.toNat_pos (fun h=>(analytic_L χ w h1).analyticOrderAt_eq_zero.mp h hz) (order_finite χ h1)
theorem box_finite {σ T : ℝ} (hσ : 0<σ) :
    (zerosBox χ σ T).Finite := by
  let D := divisor (entire χ) (closedBall 0 (1+T))
  apply (D.finiteSupport (isCompact_closedBall ..)).subset
  intro z hz
  obtain ⟨hl,hr,hi,hz⟩ := hz
  have h1 : z≠1 := fun e => by simp [e] at hr
  have hm : z∈closedBall (0:ℂ) (1+T) := by
    rw [mem_closedBall_zero_iff]
    exact (norm_le_abs_re_add_abs_im z).trans (by rw [abs_of_nonneg (hσ.le.trans hl)]; linarith)
  have he : (D z).toNat = ord χ z := divisor_order χ hm h1
  change D z ≠ 0
  intro e
  have hp := one_le_order χ h1 hz
  rw [e] at he
  simp at he
  omega
end
end GreenDisk

namespace GreenDisk
open Complex Set GlobalTheory.Lin MeromorphicOn
open scoped Topology
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
noncomputable def diskConstant : ℝ := 13*(2/Real.log (28/27) +
    2*3392*(2 + 2*Real.log 32/Real.log (28/27)))
theorem diskConstant_pos : 0 < diskConstant := by unfold diskConstant; positivity
theorem entire_ne {s : ℂ} (h1 : s≠1) (hL : χ.LFunction s≠0) : entire χ s≠0 := by
  exact mt (entire_zero_iff χ h1).mp hL
theorem entire_expansion (t : ℝ) (k : ℕ) {s : ℂ} {d : ℝ} (hd : 0<d)
    (hsub : d+dist s (2+t*I)≤8/5) (hs : entire χ s≠0) :
    let Z := zerosDisc χ (2+t*I) (27/16)
    Z.Finite ∧ (∑ᶠ w∈Z,(ord χ w:ℝ))≤diskConstant*Real.log (q*(|t|+2)) ∧
      ‖(-1:ℂ)^k*iteratedDeriv k (logDeriv (entire χ)) s / (k.factorial:ℂ) -
        ∑ᶠ w∈Z,(ord χ w:ℂ)/(s-w)^(k+1)‖ ≤ diskConstant*Real.log (q*(|t|+2))/d^k := by
  classical
  let c := (2:ℂ)+t*I
  let A := Real.log ((q:ℝ)*(|t|+2))
  have hA : 0<A := Real.log_pos (by
    have hq : (1:ℝ) ≤ q := by exact_mod_cast (NeZero.one_le (n := q))
    have ht : 1 < |t|+2 := by linarith [abs_nonneg t]
    exact lt_of_lt_of_le ht (le_mul_of_one_le_left (by linarith) hq))
  let D := divisor (entire χ) (closedBall c (27/16))
  let S := (D.finiteSupport (isCompact_closedBall _ _)).toFinset
  have hreg := entire_diff χ
  obtain ⟨hl,hu⟩ := disk_data χ t
  obtain ⟨hS,hm⟩ := divisor_support χ t
  change (S : Set ℂ) = zerosDisc χ c (27/16) at hS
  have hfin : (zerosDisc χ c (27/16)).Finite := hS ▸ S.finite_toSet
  have hset : hfin.toFinset = S := by ext w; simpa using Set.ext_iff.mp hS.symm w
  have hb := expansion (A := 13*A) (by positivity) hd hsub hs
    (fun w _ ↦ hreg.analyticAt w) hl hu k
  obtain ⟨hcount,herr⟩ := hb
  change (∑ w ∈ S, ((D w).toNat:ℝ)) ≤ _ at hcount
  change ‖_ - ∑ w ∈ S, (D w : ℂ) / (s-w)^(k+1)‖ ≤ _ at herr
  rw [Finset.sum_congr rfl (fun w hw ↦ congrArg ((↑):ℕ→ℝ) (hm w hw).1)] at hcount
  rw [Finset.sum_congr rfl (fun w hw ↦ congrArg (· / (s-w)^(k+1)) (hm w hw).2)] at herr
  refine ⟨hfin, ?_, ?_⟩
  · rw [finsum_mem_eq_finite_toFinset_sum _ hfin,hset]
    apply hcount.trans
    change 2*(13*A)/Real.log (28/27) ≤ diskConstant*A
    unfold diskConstant
    have hpos : 0≤2*3392*(2+2*Real.log 32/Real.log (28/27))*A := by positivity
    simp only [div_eq_mul_inv] at hpos ⊢
    nlinarith only [hpos]
  · rw [finsum_mem_eq_finite_toFinset_sum _ hfin,hset]
    apply herr.trans (div_le_div_of_nonneg_right ?_ (pow_nonneg hd.le _))
    change 3392*((2+2*Real.log 32/Real.log (28/27))*(13*A)) ≤ diskConstant*A
    unfold diskConstant
    have h0 : 0 ≤ 2/Real.log (28/27)*A := by positivity
    have haux : 0 ≤ 3392*(2+2*Real.log 32/Real.log (28/27))*A := by positivity
    simp only [div_eq_mul_inv] at h0 haux ⊢
    nlinarith only [h0,haux]
theorem detector_expansion (σ t : ℝ) (k : ℕ) (hσ : 1 < σ) (hσ2 : σ ≤ 2) :
    let c := (2:ℂ) + t*I
    let s := (σ:ℂ) + t*I
    let Z := zerosDisc χ c (27/16)
    Z.Finite ∧ (∑ᶠ w ∈ Z, (ord χ w : ℝ)) ≤ diskConstant*Real.log (q*(|t|+2)) ∧
    ‖derSeries (fun n : ℕ ↦ χ n) k s - (if χ=1 then 1/(s-1)^(k+1) else 0) +
      ∑ᶠ w ∈ Z, (ord χ w : ℂ)/(s-w)^(k+1)‖ ≤
      diskConstant*Real.log (q*(|t|+2)) / (σ-2/5)^k := by
  classical
  let c := (2:ℂ)+t*I
  let s := (σ:ℂ)+t*I
  have hsr : s.re=σ := by simp [s]
  have hsn : s≠1 := by intro h; rw [h] at hsr; norm_num at hsr; linarith
  have hsL := χ.LFunction_ne_zero_of_one_le_re (s := s) (.inr hsn) (by linarith)
  have hsub : σ-2/5 + dist s c ≤ 8/5 := by
    rw [dist_eq_norm, show s-c = ((σ-2:ℝ):ℂ) by dsimp [s,c]; push_cast; ring,
      norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  obtain ⟨hfin,hct,hh⟩ := entire_expansion χ t k (by linarith : 0<σ-2/5) hsub (entire_ne χ hsn hsL)
  refine ⟨hfin,hct,?_⟩
  rw [regularized_taylor χ (by linarith : 1<s.re) k] at hh
  rw [←norm_neg]
  rw [neg_add_rev,neg_sub,add_comm,←sub_eq_add_neg]
  exact hh
end GreenDisk

namespace GreenLocalGrid
open Complex GlobalTheory.Lin
theorem positive_expansion : Expansion (27/16) GreenDisk.diskConstant (5/3) := by
  intro q _ χ σ t hσ hσ2
  refine ⟨(GreenDisk.detector_expansion χ σ t 0 hσ hσ2).1,?_⟩
  intro k
  have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have h0 := mul_nonneg GreenDisk.diskConstant_pos.le (Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq (by linarith [abs_nonneg t]) : 1≤(q:ℝ)*(|t|+2)))
  have h := (GreenDisk.detector_expansion χ σ t k hσ hσ2).2.2
  apply h.trans
  rw [div_eq_mul_inv,←inv_pow]
  apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr (by linarith : 0≤σ-2/5)) _ _) h0
  rw [inv_eq_one_div,div_le_iff₀ (by linarith)]
  linarith
end GreenLocalGrid

namespace GreenFamilyDetector
open Complex ArithmeticFunction GlobalTheory.Lin
open scoped Classical
theorem count_le (Z : Finset ℂ) (w : ℂ → ℝ) (F : ℝ → ℝ) (U h δ M : ℝ) (hh : 0 ≤ h) (hU : 0 ≤ U)
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hZ : ∀ ρ ∈ Z, |ρ.im| + h ≤ U)
    (hF : IntervalIntegrable F volume (-U) U) (hF0 : ∀ τ, 0 ≤ F τ)
    (h1 : ∀ ρ ∈ Z, ∀ τ, |τ - ρ.im| ≤ h → δ ≤ F τ ∧
      ∑ z ∈ Z.filter (fun z => |τ - z.im| ≤ h), w z ≤ M) :
    δ * (2 * h) * ∑ ρ ∈ Z, w ρ ≤ M * ∫ τ in (-U)..U, F τ := by
  have hU' : -U ≤ U := by linarith
  set g : ℂ → ℝ → ℝ := fun ρ => (Set.Icc (ρ.im - h) (ρ.im + h)).indicator (fun _ => δ * w ρ) with hg
  have hgi : ∀ ρ, IntegrableOn (g ρ) (Set.Icc (-U) U) := fun ρ =>
    (integrableOn_const (by simp)).indicator measurableSet_Icc
  have hint : ∀ ρ ∈ Z, ∫ τ in Set.Icc (-U) U, g ρ τ = δ * (2 * h) * w ρ := by
    intro ρ hρ
    have := hZ ρ hρ
    have h2 := le_abs_self ρ.im
    have h3 := neg_abs_le ρ.im
    rw [hg]
    simp only
    rw [setIntegral_indicator measurableSet_Icc,
      Set.inter_eq_self_of_subset_right (Set.Icc_subset_Icc (by linarith) (by linarith))]
    simp only [setIntegral_const, smul_eq_mul]
    rw [Real.volume_real_Icc_of_le (by linarith)]
    ring
  rw [Finset.mul_sum, ← Finset.sum_congr rfl hint, ← integral_finset_sum _ (fun ρ _ => hgi ρ),
    ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hU',
    ← integral_Icc_eq_integral_Ioc]
  refine integral_mono (integrable_finset_sum _ (fun ρ _ => hgi ρ)) ?_ fun τ => ?_
  · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hU').1 hF).const_mul M
  · have he : ∑ ρ ∈ Z, g ρ τ = δ * ∑ z ∈ Z.filter (fun z => |τ - z.im| ≤ h), w z := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      simp only [hg, Set.indicator, Set.mem_Icc]
      congr 1
      rw [abs_le]
      apply propext
      constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
    simp only
    rw [he]
    rcases (Z.filter (fun z => |τ - z.im| ≤ h)).eq_empty_or_nonempty with h0 | ⟨ρ, hρ⟩
    · rw [h0]; simpa using mul_nonneg hM (hF0 τ)
    · obtain ⟨a, b⟩ := Finset.mem_filter.1 hρ
      obtain ⟨c, d⟩ := h1 ρ a τ b
      calc _ ≤ δ * M := mul_le_mul_of_nonneg_left d hδ
        _ ≤ F τ * M := mul_le_mul_of_nonneg_right c hM
        _ = _ := mul_comm _ _
theorem norm_cpow_le (n : ℕ) (τ : ℝ) : ‖(n : ℂ) ^ (-(τ * I))‖ ≤ 1 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · by_cases h : (-(τ * I) : ℂ) = 0
    · rw [h]; simp
    · rw [Nat.cast_zero, zero_cpow h]; simp
  · rw [norm_natCast_cpow_of_pos hn]; simp
theorem derSeries_twist {q : ℕ} (χ : DirichletCharacter ℂ q) (k : ℕ) (x τ : ℝ) :
    derSeries (fun n : ℕ => χ (n : ZMod q)) k ((x : ℝ) + τ * I) =
      derSeries (fun n : ℕ => χ (n : ZMod q) * (n : ℂ) ^ (-(τ * I))) k (x : ℝ) := by
  unfold derSeries
  refine tsum_congr fun n => ?_
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · rw [neg_add, cpow_add _ _ (by exact_mod_cast hn.ne')]
    ring
theorem finite_zerosBox {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {σ : ℝ} (T : ℝ) (hσ : 0 < σ) :
    (zerosBox χ σ T).Finite := GreenDisk.box_finite χ hσ
open Finset in
theorem principal_height : ∃ η : ℝ, 0 < η ∧ ∀ (q : ℕ) [NeZero q] (s : ℂ), 1 - η ≤ s.re → s.re < 1 →
    LFunction (1 : DirichletCharacter ℂ q) s = 0 → 3 ≤ |s.im| := by
  classical
  let B := (finite_zerosBox (1 : DirichletCharacter ℂ 1) 3
    (σ:=1/2) (by norm_num)).toFinset
  let S := insert (1/2:ℂ) B
  have hn : S.Nonempty := insert_nonempty ..
  let m := S.sup' hn Complex.re
  have hm : m<1 := by
    simp only [m,sup'_lt_iff]
    intro z hz; rcases mem_insert.mp hz with rfl|hb
    · norm_num
    · simp only [B,Set.Finite.mem_toFinset] at hb; exact hb.2.1
  refine ⟨(1-m)/2,by linarith,?_⟩
  intro q _ z hre hr hz
  by_contra! ht
  have hhalf : (1/2:ℝ) ≤ m := by simpa using S.le_sup' Complex.re (mem_insert_self ..)
  have hz1 := (GreenLevel.zero_order (one_dvd q) (1:DirichletCharacter ℂ 1) (s:=z) (by linarith) (by rintro rfl; simpa using hr)).1.mp (by simpa using hz)
  have hb : z∈B := by simp only [B,Set.Finite.mem_toFinset]; exact ⟨by linarith,hr,ht.le,hz1⟩
  have := S.le_sup' Complex.re (mem_insert_of_mem hb)
  linarith
theorem near {ρ : ℂ} {σ r τ : ℝ} (h1 : σ ≤ ρ.re) (h2 : ρ.re < 1) (h3 : 2 * (1 - σ) ≤ r)
    (h4 : |τ - ρ.im| ≤ r / 2) : ‖ρ - (1 + τ * I)‖ ≤ r := by
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  have e1 : (ρ - (1 + τ * I)).re = ρ.re - 1 := by simp
  have e2 : (ρ - (1 + τ * I)).im = ρ.im - τ := by simp
  rw [e1, e2, abs_sub_comm ρ.im, abs_of_neg (by linarith)]
  linarith
end GreenFamilyDetector

namespace GreenPureClip
open GreenMean Complex Real ArithmeticFunction
open scoped Classical
theorem off_point (c : ℕ→ℂ) (hc : ∀ n, ‖c n‖≤1) {H r : ℝ} (hH : 1≤H) (hr : 0<r)
    (hrH : 4*r≤1/H) {K k : ℕ} (hk : K≤k) (hk' : k≤2*K) (n : ℕ) (hm : n∉span H K r) :
    ‖raw c k r n‖ ≤ (1/H)^k * (Λ n*(n:ℝ)^(-(1+r/4)) + pp n*(n:ℝ)^(-(3/4:ℝ))) := by
  have hH0 : 0<H := by linarith
  have hp : 0≤pp n := by unfold pp; split <;> simp
  by_cases hn : n=0
  · subst n; simp [raw,pp]
  have hn0 : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hn1 : (1:ℝ)≤n := by exact_mod_cast Nat.pos_of_ne_zero hn
  let x := r*Real.log n
  have hx : 0≤x := mul_nonneg hr.le (log_natCast_nonneg _)
  have hw : 0≤w k (r*Real.log n) := w_nonneg k hx
  have hc' : ‖((Λ n:ℝ):ℂ)*c n/n‖ ≤ Λ n/n := by
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg vonMangoldt_nonneg,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left (hc n) vonMangoldt_nonneg) hn0.le
  have fpos : 0≤Λ n*(n:ℝ)^(-(1+r/4)) := by positivity
  have gpos : 0≤pp n*(n:ℝ)^(-(3/4:ℝ)) := by positivity
  have nfull : Λ n/n*Real.exp (-x/4) = Λ n*(n:ℝ)^(-(1+r/4)) := by
    rw [show -(1+r/4)=(-1)+(-r/4) by ring,rpow_add hn0,rpow_neg_one,rpow_def_of_pos hn0]
    dsimp [x]; rw [show Real.log n*(-r/4)= -(r*Real.log n)/4 by ring]; ring
  by_cases prime : n.Prime
  · have hg : pp n=0 := by simp [pp,prime]
    rw [hg,zero_mul,add_zero]
    let lo := (K:ℝ)/(4*H)
    let hi := 16*H*K
    have iffmem : n∈span H K r ↔ lo<x ∧ x≤hi := by
      unfold span primeWindow
      rw [mem_filter,mem_Ioc,and_iff_left prime,Nat.floor_lt (exp_nonneg _),Nat.le_floor_iff (exp_nonneg _),
         ←Real.log_lt_log_iff (Real.exp_pos _) hn0,←Real.log_le_log_iff hn0 (Real.exp_pos _),Real.log_exp,Real.log_exp]
      dsimp [x,lo,hi]
      rw [div_lt_iff₀ hr,le_div_iff₀ hr]; ring_nf
    have h : w k x ≤ (1/H)^k*Real.exp (-x/4) := by
      by_cases hlo : lo<x
      · apply kernel_large hH hk'; by_contra! he; exact hm (iffmem.mpr ⟨hlo,he.le⟩)
      · exact kernel_small hH hx hk (le_of_not_gt hlo)
    rw [raw,norm_mul,norm_real,norm_of_nonneg hw,←nfull]
    exact (mul_le_mul hc' h hw (by positivity)).trans_eq (by ring)
  · have wpp : w k x ≤ (1/H)^k * (n:ℝ)^(1/4:ℝ) := by
      have h := tilt k (t:=1/(4*r)) (by positivity) hx
      rw [one_div_one_div] at h
      rw [rpow_def_of_pos hn0]
      refine h.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) hrH _) (Real.exp_le_exp.mpr ?_) (exp_nonneg _) (by positivity))
      dsimp [x]
      rw [sub_mul,one_mul,show 1/(4*r)*(r*Real.log n)=Real.log n/4 by field_simp]
      linarith only [hx]
    have h := mul_le_mul hc' wpp hw (by positivity)
    simp only [raw,norm_mul,norm_real,norm_of_nonneg hw]
    apply h.trans
    apply le_trans (le_of_eq (b:=(1/H)^k*(pp n*(n:ℝ)^(-(3/4:ℝ)))) ?_) (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left fpos) (by positivity))
    rw [pp,if_neg prime,show -(3/4:ℝ) = (-1)+(1/4) by norm_num,rpow_add hn0,rpow_neg_one]; ring
theorem clipped {D : ℝ} (mass : ∀ r : ℝ, 0<r → r≤1 →
    let f := fun n : ℕ => Λ n*(n:ℝ)^(-(1+r/4))
    let g := fun n : ℕ => pp n*(n:ℝ)^(-(3/4:ℝ))
    Summable f ∧ Summable g ∧ (∑' n,f n)+(∑' n,g n) ≤ D/r)
    {H r : ℝ} (hH : 1≤H) (hr : 0<r) (hr1 : r≤1) (hrH : 4*r≤1/H)
    (c : ℕ→ℂ) (hc : ∀ n,‖c n‖≤1) {K k : ℕ} (hk : K≤k) (hk' : k≤2*K) :
    ‖(r:ℂ)^k*logDerivativeSeries c k (1+(r:ℂ)) - ∑ n∈span H K r,raw c k r n‖ ≤ (1/H)^k*(D/r) := by
  obtain ⟨F,G,hm⟩ := mass r hr hr1
  let f (n : ℕ) := if n∈span H K r then raw c k r n else 0
  let E := fun n => raw c k r n-f n
  have C := ((F.hasSum.add G.hasSum).mul_left ((1/H)^k))
  have B (n : ℕ) : ‖E n‖ ≤ (1/H)^k * (Λ n*(n:ℝ)^(-(1+r/4)) + pp n*(n:ℝ)^(-(3/4:ℝ))) := by
    by_cases hm : n∈span H K r
    · simp only [E,f,if_pos hm,sub_self,norm_zero]
      have hpp : 0≤pp n := by unfold pp; split <;> simp
      positivity
    · simpa [E,f,hm] using off_point c hc hH hr hrH hk hk' n hm
  have S : Summable E := Summable.of_norm_bounded C.summable B
  have J : HasSum f (∑ n∈span H K r,raw c k r n) := by
    have J₀ : HasSum f (∑ n∈span H K r,f n) := hasSum_sum_of_ne_finset_zero (fun n hn=>by simp [f,hn])
    exact (sum_congr rfl fun n hn=>by simp [f,hn] : (∑ n∈span H K r,f n)=∑ n∈span H K r,raw c k r n) ▸ J₀
  have P := S.hasSum.add J
  have e (n : ℕ) : E n+f n=raw c k r n := by simp [E]
  simp_rw [e] at P
  rw [←raw_series c k r,P.tsum_eq,add_sub_cancel_right]
  have Sn := S.norm
  apply (norm_tsum_le_tsum_norm Sn).trans
  exact (Sn.tsum_le_tsum B C.summable).trans (C.tsum_eq ▸ mul_le_mul_of_nonneg_left hm (by positivity))
end GreenPureClip

namespace GreenSharedDisk
open Complex GlobalTheory.Lin GreenLocalGrid
variable {q : ℕ} [NeZero q]
def center (x t : ℝ) : ℂ := x+t*I
section
variable (χ : DirichletCharacter ℂ q)
include χ
def wide (t : ℝ) := zerosDisc χ (center 2 t) (27/16)
theorem finite (t:ℝ) : (wide χ t).Finite :=
  (GreenDisk.detector_expansion χ 2 t 0 (by norm_num) (by norm_num)).1
def W (t : ℝ) := (finite χ t).toFinset
def P (s : ℂ) (k : ℕ) := if χ=1 then 1/(s-1)^(k+1) else 0
def F (s : ℂ) (k : ℕ) := derSeries (fun n : ℕ=>χ (n:ZMod q)) k s
end
section
variable {χ : DirichletCharacter ℂ q}
theorem pole {r t : ℝ} (ht : χ≠1 ∨ 2≤|t|) (k : ℕ) :
    ‖P χ (center (1+r) t) k‖≤1 := by
  by_cases hc : χ=1
  · have he : 1≤‖center (1+r) t-1‖ := by
      have hi := abs_im_le_norm (center (1+r) t-1)
      rw [show (center (1+r) t-1).im=t by simp [center]] at hi; linarith [ht.resolve_left (by simp [hc])]
    rw [P,if_pos hc,norm_div,norm_one,norm_pow,div_le_one (by positivity)]
    exact one_le_pow₀ he
  · simp [P,hc]
theorem distance {r t : ℝ} {w : ℂ} (hw : w∈W χ t) :
    r≤(center (1+r) t-w).re := by
  obtain ⟨_,hm,hz⟩ := (finite χ t).mem_toFinset.mp hw
  have := lt_of_not_ge (fun hg=>LFunction_ne_zero_of_one_le_re χ hm hg hz)
  simp [center]; linarith
theorem inc {t r : ℝ} (hr : r≤1/2) :
    zerosDisc χ (1+t*I) r ⊆ wide χ t := by
  rintro w ⟨hw,hp,hz⟩
  refine ⟨?_,hp,hz⟩
  have d := norm_sub_le_norm_sub_add_norm_sub w (1+t*I) (center 2 t)
  rw [show (1+(t:ℂ)*I)-center 2 t= -1 by dsimp [center]; push_cast; ring,norm_neg,norm_one] at d
  linarith
theorem near_score {t r : ℝ} {w : ℂ} (hr : 0<r)
    (hw : w∈W χ t) (hd : ‖w-(1+t*I)‖≤r) : 1/2≤‖(r:ℂ)/(center (1+r) t-w)‖ := by
  let s := center (1+r) t
  have hpos : 0<‖s-w‖ := hr.trans_le ((distance hw).trans (re_le_norm _))
  have d := norm_sub_le_norm_sub_add_norm_sub s (1+t*I) w
  rw [show s-(1+t*I)=(r:ℂ) by dsimp [s,center]; push_cast; ring,norm_real,Real.norm_of_nonneg hr.le,norm_sub_rev (1+t*I)] at d
  change 1/2≤‖(r:ℂ)/(s-w)‖
  rw [norm_div,norm_real,Real.norm_of_nonneg hr.le,le_div_iff₀ hpos]; linarith
end
theorem expansion (χ : DirichletCharacter ℂ q) {r t L : ℝ} (hr : 0<r) (hr1 : r≤1)
    (hL : Real.log (q*(|t|+2))≤L) (k : ℕ) :
    let s := center (1+r) t
    ‖F χ s k-P χ s k+∑ w∈W χ t,(ord χ w:ℂ)/(s-w)^(k+1)‖≤GreenDisk.diskConstant*L*(5/3)^k := by
  obtain ⟨hf,H⟩ := positive_expansion q χ (1+r) t (by linarith) (by linarith)
  have h := (H k).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL GreenDisk.diskConstant_pos.le) (by positivity))
  rw [finsum_mem_eq_finite_toFinset_sum _ hf] at h; exact h
theorem score_energy (χ : DirichletCharacter ℂ q) {r t L D : ℝ} (hr : 0<r) (hr1 : r≤1)
    (hL : Real.log (q*(|t|+2))≤L) (hL0 : 0≤L) (ht : χ≠1 ∨ 2≤|t|) (hD : 0≤D)
    (hd : ‖F χ (center (1+r) t) 0‖≤D/r) :
    let s := center (1+r) t
    ∑ w∈W χ t,(ord χ w:ℝ)*‖(r:ℂ)/(s-w)‖^2 ≤ (D+1+GreenDisk.diskConstant)*(1+r*L) := by
  let s := center (1+r) t
  let U := 1/r+L
  have hu : r*U=1+r*L := by dsimp [U]; field_simp
  have hx : 1≤r*U := by rw [hu]; linarith [mul_nonneg hr.le hL0]
  have he := expansion χ hr hr1 (hL.trans (le_add_of_nonneg_left (one_div_nonneg.mpr hr.le) : L≤U)) 0
  simp only [Nat.zero_add,pow_one,pow_zero,mul_one] at he
  have E := moment_energy (W χ t) (ord χ) s id hr hx hD (fun _ hw=>distance hw)
    (F χ s 0) (P χ s 0) hd (pole ht 0) he hr1
  rwa [hu] at E
end GreenSharedDisk

namespace GreenSharedDisk
open Complex GlobalTheory.Lin GreenLocalGrid
theorem detected : ∃ A J r₀ : ℝ, 1≤A ∧ 0<J ∧ 0<r₀ ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (t r L : ℝ) (K : ℕ) (u : ℂ), (χ≠1 ∨ 2≤|t|) → Real.log (q*(|t|+2))≤L →
      1/L≤r → r≤r₀ → J*r*L≤K → LFunction χ u=0 → ‖u-(1+t*I)‖≤r →
      ∃ k : ℕ,K≤k ∧ k≤2*K ∧ 1/(A*r)^(k+1)≤‖derSeries (fun n : ℕ=>χ (n:ZMod q)) k ((1+r:ℝ)+t*I)‖ := by
  obtain ⟨D,hD,dh⟩ := der_zero
  let C := GreenDisk.diskConstant
  have hC : 0<C := GreenDisk.diskConstant_pos
  let J := 2*1152^2*(D+1+C)
  refine ⟨1152,J,(1/1152)^2/(5/3),by norm_num,by dsimp [J]; positivity,by norm_num,?_⟩
  intro q _ χ t r L K u ht hL hl hr hK hz hn
  have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hL0 : 0<L := (Real.log_pos (one_lt_mul_of_le_of_lt hq (by linarith [abs_nonneg t]))).trans_le hL
  have hr0 := (one_div_pos.mpr hL0).trans_le hl
  have hRL : 1≤r*L := (div_le_iff₀ hL0).mp hl
  have hr2 : r≤1/2 := by linarith
  have neq : u≠1 := by
    rintro rfl
    rcases ht with hc|hc
    · exact LFunction_apply_one_ne_zero hc hz
    · simp [show (1:ℂ)-(1+t*I)= -(t*I) by ring,Real.norm_eq_abs] at hn; linarith
  have hw : u∈W χ t := (finite χ t).mem_toFinset.mpr (inc hr2 (show u∈zerosDisc χ (1+t*I) r from ⟨hn,Or.inr neq,hz⟩))
  let s := center (1+r) t
  have E := score_energy χ hr0 (by linarith) hL hL0.le ht (by linarith : 0≤D) (dh q χ t r hr0 (by linarith))
  have he : 1152^2*(∑ w∈W χ t,(ord χ w:ℝ)*‖(r:ℂ)/(s-w)‖^2) ≤ K := by
    apply (mul_le_mul_of_nonneg_left E (by norm_num : (0:ℝ)≤1152^2)).trans
    calc _ ≤ 1152^2*((D+1+C)*(2*(r*L))) := by gcongr; linarith
         _ = J*r*L := by dsimp [J]; ring
         _ ≤ _ := hK
  have hJ : C+1≤J := by dsimp [J]; linarith
  have hCoeff : (C+1)*(r*L)≤K := (mul_le_mul_of_nonneg_right hJ (by positivity)).trans (by simpa [mul_assoc] using hK)
  have hK1 : 1≤(K:ℝ) := (one_le_mul_of_one_le_of_one_le (by linarith : 1≤C+1) hRL).trans hCoeff
  exact recover (W χ t) (ord χ) s id (F χ s) (P χ s) (pole ht) (by norm_num : (1:ℝ)≤5/3) hr0
    (by linarith) hRL (by exact_mod_cast hK1) hCoeff he hw (GreenDisk.one_le_order χ neq hz)
    (near_score hr0 hw hn) (expansion χ hr0 (by linarith) hL)
theorem few : ∃ C : ℝ, 0<C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t r : ℝ),
    (χ≠1 ∨ 2≤|t|) → 0<r → r≤1/2 → (zerosDisc χ (1+t*I) r).Finite ∧
      (∑ᶠ w ∈ zerosDisc χ (1+t*I) r,(ord χ w:ℝ))≤C*(1+r*Real.log (q*(|t|+2))) := by
  obtain ⟨D,hD,dh⟩ := der_zero
  have hC := GreenDisk.diskConstant_pos
  refine ⟨4*(D+1+GreenDisk.diskConstant),by positivity,?_⟩
  intro q _ χ t r ht hr hr2
  let L := Real.log (q*(|t|+2))
  have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hL : 0≤L := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq (by linarith [abs_nonneg t]))
  have hy := (finite χ t).subset (inc hr2)
  have sub : hy.toFinset ⊆ W χ t := fun _ hw => (finite χ t).mem_toFinset.mpr (inc hr2 (hy.mem_toFinset.mp hw))
  refine ⟨hy,?_⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ hy]
  let wgt (w:ℂ) := (ord χ w:ℝ)*‖(r:ℂ)/(center (1+r) t-w)‖^2
  have E := score_energy χ hr (by linarith) le_rfl hL ht (by linarith : 0≤D) (dh q χ t r hr (by linarith))
  calc ∑ w∈hy.toFinset,(ord χ w:ℝ) ≤ ∑ w∈hy.toFinset,4*wgt w := by
         apply sum_le_sum; intro w hw
         have s := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) (near_score hr (sub hw) (hy.mem_toFinset.mp hw).1) 2
         dsimp [wgt]; nlinarith only [mul_le_mul_of_nonneg_left s (Nat.cast_nonneg (ord χ w))]
       _ ≤ 4*∑ w∈W χ t,wgt w := by rw [←mul_sum]; apply mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by unfold wgt; positivity)) (by norm_num)
       _ ≤ _ := (mul_le_mul_of_nonneg_left E (by norm_num : (0:ℝ)≤4)).trans_eq (by ring)
end GreenSharedDisk

namespace GreenPolynomialDetector
open Complex ArithmeticFunction GlobalTheory.Lin GreenMean
open scoped Classical
def coeff (H r : ℝ) (K k p : ℕ) : ℂ :=
  (Real.log p/p*w k (r*Real.log p):ℝ)
section
variable {q : ℕ} (χ : DirichletCharacter ℂ q) (H r : ℝ)
def polynomial (K k : ℕ) (t : ℝ) : ℂ :=
  ∑ p∈span H K r, coeff H r K k p*χ p*(p:ℂ)^(-(t:ℂ)*I)
def energy (K : ℕ) (t : ℝ) :=
  ∑ k∈range (2*K+1), ‖polynomial χ H r K k t‖^2
end
theorem coeff_bound {H r : ℝ} (hH : 0≤H) (hr : 0≤r) (K k p : ℕ) :
    ‖coeff H r K k p‖ ≤ Real.log p/p := by
  have h₁ : 0≤r*Real.log p := mul_nonneg hr (Real.log_natCast_nonneg _)
  rw [coeff,norm_real,Real.norm_of_nonneg (by positivity [w_nonneg k h₁])]
  exact mul_le_of_le_one_right (by positivity) (kernel_le_one k h₁)
theorem polynomial_lower : ∃ A H C r₀ : ℝ, 1≤A ∧ 1≤H ∧ 0<C ∧ 0<r₀ ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (τ r L : ℝ) (K:ℕ) (ρ:ℂ),
    (χ≠1 ∨ 2≤|τ|) → Real.log (q*(|τ|+2))≤L → 0<r → 1/L≤r → r≤r₀ → C*r*L≤K → 1≤K →
    LFunction χ ρ=0 → ‖ρ-(1+τ*I)‖≤r →
    ((1/A)^(2*K)/(2*A*r))^2 ≤ energy χ H r K τ := by
  obtain ⟨A,C,r₁,hA,hC,hr₁,det⟩ := GreenSharedDisk.detected
  obtain ⟨D,hD,mass⟩ := masses
  let H := 2*A^2*D
  have hH : 1≤H := by dsimp [H]; nlinarith [mul_le_mul (show 1≤A^2 by nlinarith [sq_nonneg (A-1)]) hD (by norm_num) (by positivity)]
  have hH0 : 0<H := by linarith
  refine ⟨A,H,C,min r₁ (1/(4*H)),hA,hH,hC,lt_min hr₁ (by positivity),?_⟩
  intro q _ χ τ r L K ρ hχ hlog hr hrL hrr hKC hK hzero hnear
  obtain ⟨k,lo,hi,hk⟩ := det q χ τ r L K ρ hχ hlog hrL (hrr.trans (min_le_left _ _)) hKC hzero hnear
  rw [GreenFamilyDetector.derSeries_twist] at hk
  let c (n:ℕ) := χ (n:ZMod q)*(n:ℂ)^(-((τ:ℂ)*I))
  have hc (n:ℕ) : ‖c n‖≤1 := by dsimp only [c]; rw [norm_mul]; exact mul_le_one₀ (χ.norm_le_one _) (norm_nonneg _) (GreenFamilyDetector.norm_cpow_le n τ)
  have hr4 := hrr.trans (min_le_right _ _)
  have hrH : 4*r≤1/H := by field_simp at hr4 ⊢; linarith only [hr4]
  have hr1 : r≤1 := hr4.trans ((div_le_one (by positivity)).mpr (by linarith))
  have low := lower_clip hA hD hr (H:=H) rfl (by omega : 0<k) hi (by simpa [c,derSeries,logDerivativeSeries] using hk)
    (GreenPureClip.clipped mass hH hr hr1 hrH c hc lo hi)
  have eq : (∑ p∈span H K r,raw c k r p)=polynomial χ H r K k τ := by
    apply sum_congr rfl; intro p hp
    rw [raw,vonMangoldt_apply_prime (mem_filter.mp hp).2]
    simp only [coeff,c,ofReal_mul,ofReal_div,ofReal_natCast,neg_mul]; ring
  rw [eq] at low
  exact (pow_le_pow_left₀ (by positivity) low 2).trans (single_le_sum (f:=fun j=>‖polynomial χ H r K j τ‖^2) (fun _ _=>sq_nonneg _) (mem_range.mpr (by omega)))
end GreenPolynomialDetector

namespace GreenPrimeModel
open Complex
open scoped ComplexConjugate
/-- Frequency coefficient after restricting the correcting divisor to size at most D.
S contains the prime factors of the reduced frequency denominator. -/
def coefficient (S : Finset ℕ) (D : ℕ) (L H : ℕ → ℂ) : ℂ :=
  ∑ t ∈ S.powerset.filter (fun t => ∏ p ∈ t, p ≤ D),
    (∏ p ∈ t, H p) * ∏ p ∈ S \ t, L p
theorem coefficient_small {S : Finset ℕ} {D : ℕ} (hp : ∀ p ∈ S, 1 ≤ p)
    (hq : ∏ p ∈ S, p ≤ D) (L H : ℕ → ℂ) :
    coefficient S D L H = ∏ p ∈ S, (H p + L p) := by
  unfold coefficient
  rw [filter_eq_self.mpr, prod_add]
  intro t ht
  apply le_trans _ hq
  first | apply prod_le_prod_of_subset_of_one_le₀ (mem_powerset.mp ht) (fun _ _ => Nat.zero_le _) | apply prod_le_prod_of_subset_of_one_le (mem_powerset.mp ht) (fun _ _ => Nat.zero_le _)
  exact fun _ h _ => hp _ h
theorem coefficient_norm (S : Finset ℕ) (D : ℕ) (L H : ℕ → ℂ) :
    ‖coefficient S D L H‖ ≤ ∏ p ∈ S, (‖H p‖ + ‖L p‖) := by
  unfold coefficient
  rw [prod_add]
  apply (norm_sum_le ..).trans
  simp only [norm_mul, norm_prod]
  apply sum_le_sum_of_subset_of_nonneg (filter_subset ..)
  intros; positivity
theorem sqrt_loss (S : Finset ℕ) (hp : ∀ p ∈ S, 1 ≤ p) :
    ∏ p ∈ S, ((8:ℝ) / p) ≤ 8^64 / Real.sqrt (∏ p ∈ S, (p:ℝ)) := by
  have hs (p : ℕ) (h : p ∈ S) : 0 < (p:ℝ) := by exact_mod_cast (hp p h)
  rw [le_div_iff₀ (Real.sqrt_pos.mpr (prod_pos hs)), Real.sqrt_prod _ (fun _ _ => Nat.cast_nonneg _),
      ← prod_mul_distrib]
  calc
    _ ≤ ∏ p ∈ S, (if p < 64 then (8:ℝ) else 1) := by
      first | apply prod_le_prod₀ (fun _ _ => by positivity) | apply prod_le_prod (fun _ _ => by positivity)
      intro p h
      have h1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp p h
      have ht := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) p)
      have h2 := Real.sqrt_nonneg (p:ℝ)
      split_ifs with small
      · rw [div_mul_eq_mul_div, div_le_iff₀ (hs p h)]
        nlinarith [sq_nonneg (Real.sqrt (p:ℝ)-1)]
      · have h64 : 64 ≤ (p:ℝ) := by exact_mod_cast le_of_not_gt small
        rw [div_mul_eq_mul_div, div_le_iff₀ (hs p h)]
        nlinarith [sq_nonneg (Real.sqrt (p:ℝ)-8)]
    _ = (8:ℝ)^(S.filter (· < 64)).card := by simp [prod_ite]
    _ ≤ _ := by
      apply pow_le_pow_right₀ (by norm_num)
      exact (card_le_card (show S.filter (· < 64) ⊆ range 64 from fun p h => mem_range.mpr (mem_filter.mp h).2)).trans_eq (card_range 64)
end GreenPrimeModel

namespace GreenPrimeModel
open Complex
open scoped ComplexConjugate
variable {p : ℕ} [Fact p.Prime]
private def delta (a x : ZMod p) : ℂ := if a = x then 1 else 0
private def scale (p : ℕ) : ℝ := if (1:ZMod p) = -1 then 1/2 else 1
/-- The symmetric model has zero weight on both forbidden residues. -/
def symmetricDensity (x : ZMod p) : ℂ :=
  1 + (scale p:ℂ) * (2*delta 0 x - delta 1 x - delta (-1) x)
def localCorrection (x : ZMod p) : ℂ := ((p:ℂ)-1)/p * symmetricDensity x - 1
def fourier (f : ZMod p → ℂ) (k : ZMod p) : ℂ :=
  (∑ x, f x * ZMod.stdAddChar (k*x)) / p
private lemma hp' : 2 ≤ p := (Fact.out : p.Prime).two_le
private lemma pnz : (p:ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
theorem symmetric_forbidden : symmetricDensity (-1 : ZMod p) = 0 := by
  have hn : (0:ZMod p) ≠ -1 := (neg_ne_zero.mpr one_ne_zero).symm
  simp only [symmetricDensity,scale,delta,ite_true,hn,if_false,mul_zero]
  split_ifs <;> norm_num
private lemma delta_sum (a k : ZMod p) :
    ∑ x, delta a x * ZMod.stdAddChar (k*x) = ZMod.stdAddChar (k*a) := by
  simp [delta, ite_mul]
section
variable (k : ZMod p)
lemma char_sum : ∑ x, ZMod.stdAddChar (k*x) = if k = 0 then (p:ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p h)
theorem symmetric_fourier : fourier symmetricDensity k =
    if k = 0 then 1 else ((scale p * (2 - 2*(ZMod.stdAddChar k).re) / p : ℝ) : ℂ) := by
  unfold fourier symmetricDensity
  simp_rw [add_mul, one_mul, mul_assoc, sub_mul, mul_assoc, sum_add_distrib,
    ← mul_sum, sum_sub_distrib, ← mul_sum]
  simp only [delta_sum, mul_zero, mul_one, mul_neg, AddChar.map_zero_eq_one, char_sum]
  have hconj : ZMod.stdAddChar (-k) = conj (ZMod.stdAddChar k) := by
    rw [ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, ZMod.stdAddChar_apply]
  by_cases h : k=0
  · norm_num [h, pnz (p:=p)]
  · simp only [if_neg h, zero_add, hconj]
    push_cast
    rw [show (2:ℂ) - ZMod.stdAddChar k - conj (ZMod.stdAddChar k) =
      2-2*((ZMod.stdAddChar k).re:ℂ) by
        have hh := add_conj (ZMod.stdAddChar k); push_cast at hh; linear_combination -hh]
theorem symmetric_range (hk : k ≠ 0) :
    ∃ b : ℝ, 0≤b ∧ b≤4/(p:ℝ) ∧ fourier symmetricDensity k=b := by
  have h := abs_re_le_norm (ZMod.stdAddChar k)
  rw [AddChar.norm_apply,abs_le] at h
  have hs : 0 ≤ scale p ∧ scale p ≤ 1 := by unfold scale; split_ifs <;> norm_num
  have hc : 0 ≤ 2-2*(ZMod.stdAddChar k).re := by linarith
  rw [symmetric_fourier,if_neg hk]
  refine ⟨_,div_nonneg (mul_nonneg hs.1 hc) (Nat.cast_nonneg _),?_,rfl⟩
  gcongr
  nlinarith [mul_le_mul_of_nonneg_right hs.2 hc]
theorem symmetric_bound (hk : k ≠ 0) : ‖fourier symmetricDensity k‖ ≤ 4/(p:ℝ) := by
  obtain ⟨b,hb,hu,e⟩ := symmetric_range k hk
  simpa [e,Real.norm_eq_abs,abs_of_nonneg hb] using hu
end
open scoped ComplexOrder in
theorem local_nonneg (k : ZMod p) : 0 ≤ fourier symmetricDensity k := by
  by_cases hk : k=0
  · simp [symmetric_fourier,hk]
  · obtain ⟨b,hb,_,e⟩ := symmetric_range k hk
    simpa only [e,zero_le_real] using hb
theorem correction_norm (x : ZMod p) : ‖localCorrection x‖ ≤ 4 := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp' (p:=p)
  have hr : ‖((p:ℂ)-1)/p‖ ≤ 1 := by
    rw [norm_div,norm_natCast,←ofReal_one,←ofReal_natCast,
      ←ofReal_sub,norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith),
      div_le_one (by positivity)]
    linarith
  have hs : ‖symmetricDensity x‖ ≤ 3 := by
    unfold symmetricDensity scale delta
    split_ifs <;> norm_num [norm_def,normSq_apply]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_one]
  linarith [mul_le_mul hr hs (norm_nonneg _) zero_le_one]
end GreenPrimeModel

namespace GreenPrimeModel

def divisorWeight (d n : ℕ) : ℂ := ∏ p ∈ d.primeFactors,
  if h : p.Prime then @localCorrection p ⟨h⟩ (n : ZMod p) else 0
def mirrorWeight (d n : ℕ) : ℂ := divisorWeight d (-(n : ZMod d)).val
def correctingWeight (D n : ℕ) : ℂ :=
  ∑ d ∈ (Icc 1 D).filter Squarefree, mirrorWeight d n
theorem divisor_period {n m d : ℕ} (h : n ≡ m [MOD d]) : divisorWeight d n = divisorWeight d m := by
  unfold divisorWeight
  apply prod_congr rfl
  intro p hp
  simp only [dif_pos (Nat.prime_of_mem_primeFactors hp)]
  congr 1
  exact (ZMod.natCast_eq_natCast_iff ..).mpr (h.of_dvd (Nat.dvd_of_mem_primeFactors hp))
theorem divisor_norm (d n : ℕ) (hd : Squarefree d) : ‖divisorWeight d n‖ ≤ (d:ℝ)^2 := by
  unfold divisorWeight
  rw [norm_prod]
  conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hd, Nat.cast_prod, ← prod_pow]
  first | apply prod_le_prod₀ (fun _ _ => norm_nonneg _) | apply prod_le_prod (fun _ _ => norm_nonneg _)
  intro p hp
  have h := Nat.prime_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨h⟩
  simp only [dif_pos h]
  apply (correction_norm _).trans
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast h.two_le
  nlinarith
def unitMean (m : ℕ) [NeZero m] (F : ZMod m → ℂ) :=
  (∑ u : (ZMod m)ˣ, F u) / (m.totient:ℂ)
def mainCoeff (d q : ℕ) [NeZero q] (a : ZMod q) : ℂ :=
  if hd : d = 0 then 0 else
    letI : NeZero (d.lcm q) := ⟨Nat.lcm_ne_zero hd (NeZero.ne _)⟩
    unitMean (d.lcm q) fun u =>
      divisorWeight d (ZMod.castHom (Nat.dvd_lcm_left d q) (ZMod d) (u-1)).val *
      ZMod.stdAddChar (a * ZMod.castHom (Nat.dvd_lcm_right d q) (ZMod q) (u-1))
def totalCoeff (D q : ℕ) [NeZero q] (a : ZMod q) : ℂ :=
  ∑ d ∈ (Icc 1 D).filter Squarefree, mainCoeff d q a
end GreenPrimeModel

namespace GreenPrimeModel
open Complex
variable {p : ℕ} [Fact p.Prime]
private theorem shift_mean (f : ZMod p → ℂ) :
    unitMean p (fun u => f (u-1)) = ((∑ x, f x) - f (-1)) / (p-1) := by
  have hp : p.Prime := Fact.out
  rw [unitMean,GreenUnitAverage.sum_units_ring (fun u : ZMod p => f (u-1)),
    ← Equiv.sum_comp (Equiv.addRight (1:ZMod p)),Nat.totient_prime hp,Nat.cast_sub hp.one_le,Nat.cast_one]
  congr 1
  rw [←sum_erase_add univ f (mem_univ (-1)),add_sub_cancel_right]
  rw [←sum_filter]
  refine sum_congr ?_ (fun x hx => by simp)
  ext x
  simp only [mem_filter,mem_univ,true_and,mem_erase, and_true,isUnit_iff_ne_zero]
  change x+1 ≠ 0 ↔ x ≠ -1
  simp [eq_neg_iff_add_eq_zero]
section
variable (k : ZMod p)
def primeTerm (c : Bool) := unitMean p fun u =>
  (if c then localCorrection (u-1) else 1) * ZMod.stdAddChar (k*(u-1))
theorem base_term : primeTerm k false =
    if k=0 then 1 else -ZMod.stdAddChar (-k)/(p-1) := by
  have h1 : (p:ℂ)-1≠0 := sub_ne_zero.mpr (by exact_mod_cast (Fact.out : p.Prime).ne_one)
  simp only [primeTerm,Bool.false_eq_true,if_false,one_mul]
  rw [shift_mean (fun x => ZMod.stdAddChar (k*x)),char_sum]
  by_cases h : k=0 <;> simp [h,h1]
theorem both_terms : primeTerm k true + primeTerm k false = fourier symmetricDensity k := by
  have hp : p.Prime := Fact.out
  have hz : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h1 : (p:ℂ)-1≠0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  have add (f g : ZMod p → ℂ) : unitMean p f + unitMean p g = unitMean p (fun u => f u + g u) := by
    simp [unitMean,add_div,sum_add_distrib]
  simp only [primeTerm,if_true,Bool.false_eq_true,if_false,one_mul,add]
  have h (x : ZMod p) : localCorrection x * ZMod.stdAddChar (k*x) + ZMod.stdAddChar (k*x) =
      ((p:ℂ)-1)/p * (symmetricDensity x * ZMod.stdAddChar (k*x)) := by unfold localCorrection; ring
  simp_rw [h]
  rw [shift_mean (fun x => _ * (symmetricDensity x * ZMod.stdAddChar (k*x))),←mul_sum,symmetric_forbidden]
  unfold fourier
  field
theorem term_size (hk : k ≠ 0) : ‖primeTerm k true‖ + ‖primeTerm k false‖ ≤ 8/(p:ℝ) := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have h0 : 0 < (p:ℝ) := by linarith
  have hb : ‖primeTerm k false‖ ≤ 2/(p:ℝ) := by
    rw [base_term,if_neg hk,norm_div,norm_neg,AddChar.norm_apply,←ofReal_one,
      ←ofReal_natCast,←ofReal_sub,norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]
    exact (div_le_div_iff₀ (by linarith) h0).mpr (by linarith)
  have hsum := both_terms k
  have hp := norm_sub_le (fourier symmetricDensity k) (primeTerm k false)
  rw [←hsum,add_sub_cancel_right] at hp
  rw [hsum] at hp
  calc _ ≤ 4/(p:ℝ) + 2/p + 2/p := by linarith only [hp,symmetric_bound k hk,hb]
       _ = _ := by ring
end
end GreenPrimeModel

namespace GreenPrimeModel
open Complex
open UniqueFactorizationMonoid (radical)
open scoped BigOperators ComplexOrder
def primeCoordinates {q : ℕ} (hq : Squarefree q) : ZMod q ≃+* ((p : q.primeFactors) → ZMod p.1) :=
    (ZMod.ringEquivCongr (show q = ∏ p : q.primeFactors, p.1 by
      exact (Nat.prod_primeFactors_of_squarefree hq).symm.trans (prod_coe_sort _ id).symm)).trans
    (ZMod.prodEquivPi _ (by
      intro i j hij
      exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors i.2)
        (Nat.prime_of_mem_primeFactors j.2)).mpr (fun h => hij (Subtype.ext h))))
theorem coordinate_val {q : ℕ} [NeZero q] (hq : Squarefree q) (x : ZMod q) (i : q.primeFactors) :
    primeCoordinates hq x i = (x.val:ZMod i.val) := by
  calc _ = primeCoordinates hq (x.val:ZMod q) i := by rw [ZMod.natCast_zmod_val]
       _ = _ := by rw [map_natCast]; rfl
private def phaseAt (p : ℕ) (k x : ZMod p) : ℂ :=
  if h : p.Prime then @ZMod.stdAddChar p ⟨h.ne_zero⟩ (k*x) else 1
private theorem factors_for_unit {q : ℕ} [NeZero q] (hq : Squarefree q) (a : (ZMod q)ˣ) :
    ∃ k : (p : ℕ) → ZMod p, (∀ p ∈ q.primeFactors, k p ≠ 0) ∧
      (∀ p ∉ q.primeFactors, k p = 0) ∧
      ∀ n : ℕ, ZMod.stdAddChar (a.val*(n:ZMod q)) = ∏ p ∈ q.primeFactors, phaseAt p (k p) n := by
  classical
  let (p : q.primeFactors) : NeZero p.1 := ⟨(Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
  let E := primeCoordinates hq
  let χ := (ZMod.stdAddChar.mulShift a.val).compAddMonoidHom E.symm.toAddMonoidHom
  let χp (p : q.primeFactors) : AddChar (ZMod p.1) ℂ :=
    χ.compAddMonoidHom (AddMonoidHom.single (fun i : q.primeFactors => ZMod i.1) p)
  let k (p : q.primeFactors) := (AddChar.zmodAddEquiv (n:=p.1)).symm (χp p)
  have hloc (p : q.primeFactors) (x : ZMod p.1) :
      ZMod.stdAddChar (k p*x) = χ (Pi.single p x) := by
    exact DFunLike.congr_fun ((AddChar.zmodAddEquiv (n:=p.1)).apply_symm_apply (χp p)) x
  let K (p : ℕ) : ZMod p := if h : p∈q.primeFactors then k ⟨p,h⟩ else 0
  refine ⟨K,?_,fun p h => by simp only [K,dif_neg h],?_⟩
  · intro j hj
    let p : q.primeFactors := ⟨j,hj⟩
    simp only [K,dif_pos hj]
    intro h
    change k p=0 at h
    let : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors hj⟩
    have inj : Function.Injective χ :=
      ZMod.injective_stdAddChar.comp (a.isUnit.mul_right_injective.comp E.symm.injective)
    have hz : Pi.single p (1:ZMod p.1) = 0 := inj (by simpa [h] using (hloc p 1).symm)
    simpa using congrFun hz p
  · intro n
    let v (p : q.primeFactors) : (i:q.primeFactors) → ZMod i.1 := Pi.single p (n: ZMod p.1)
    have hh : χ (∑ i, v i) = ∏ i, χ (v i) := by
      change χ.toMonoidHom (Multiplicative.ofAdd (∑ i, v i)) = _
      rw [ofAdd_sum,map_prod]
      rfl
    dsimp only [v] at hh
    rw [univ_sum_single] at hh
    simp_rw [← hloc] at hh
    rw [←prod_coe_sort q.primeFactors]
    simp only [K,phaseAt,dif_pos (Subtype.property _),dif_pos (Nat.prime_of_mem_primeFactors (Subtype.property _))]
    convert hh using 1
    change ZMod.stdAddChar (a.val*(n:ZMod q)) = ZMod.stdAddChar (a.val * E.symm (fun p => (n:ZMod p.1)))
    have hn : (fun p : q.primeFactors => (n:ZMod p.1)) = (n : (p:q.primeFactors) → ZMod p.1) := rfl
    rw [hn,map_natCast]
private def correctionAt (p : ℕ) (x : ZMod p) : ℂ :=
  if h : p.Prime then @localCorrection p ⟨h⟩ x else 0
theorem unit_tensor (m : ℕ) [NeZero m] (hm : Squarefree m) (f : (p : ℕ) → ZMod p → ℂ) :
    unitMean m (fun u => ∏ p ∈ m.primeFactors, f p (u-1).val) =
      ∏ i : m.primeFactors, @unitMean i.1 ⟨(Nat.prime_of_mem_primeFactors i.2).ne_zero⟩
        (fun u => f i.1 (u-1)) := by
  classical
  letI (i : m.primeFactors) : NeZero i.1 := ⟨(Nat.prime_of_mem_primeFactors i.2).ne_zero⟩
  let E := primeCoordinates hm
  let e := (Units.mapEquiv E.toMulEquiv).trans MulEquiv.piUnits
  have co (u : (ZMod m)ˣ) (i : m.primeFactors) :
      (↑(e u i) : ZMod i.1)-1 = ((((u:ZMod m)-1).val:ℕ):ZMod i.1) := by
    change E (u:ZMod m) i - 1 = _
    calc _ = E ((u:ZMod m)-1) i := by rw [map_sub,map_one]; rfl
         _ = _ := coordinate_val hm _ i
  have card := Fintype.card_congr e.toEquiv
  simp only [ZMod.card_units_eq_totient,Fintype.card_pi] at card
  simp only [unitMean,prod_div_distrib,← Nat.cast_prod,← card]
  congr 1
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv e.toEquiv
  intro u
  rw [←prod_coe_sort m.primeFactors (fun p => f p (((u:ZMod m)-1).val:ZMod p))]
  exact prod_congr rfl fun i _ => congrArg (f i.val) (co u i).symm
private lemma primeFactors_union {d q : ℕ} (hd : d ≠ 0) (hq : q ≠ 0) :
    (d.lcm q).primeFactors = d.primeFactors ∪ q.primeFactors := by
  ext p
  simp only [Nat.mem_primeFactors_of_ne_zero (Nat.lcm_ne_zero hd hq),
    Nat.mem_primeFactors_of_ne_zero hd, Nat.mem_primeFactors_of_ne_zero hq, mem_union]
  by_cases hp : p.Prime <;> simp [hp]
  exact hp.dvd_lcm
theorem lcm_squarefree {d q : ℕ} (hd : Squarefree d) (hq : Squarefree q) :
    Squarefree (d.lcm q) := by
  apply Nat.squarefree_of_factorization_le_one (Nat.lcm_ne_zero hd.ne_zero hq.ne_zero)
  intro p
  rw [Nat.factorization_lcm hd.ne_zero hq.ne_zero]
  exact sup_le (hd.natFactorization_le_one p) (hq.natFactorization_le_one p)
/-- Plain and corrected factors at a prime coordinate. -/
def primeFactorFourier (p : ℕ) (k : ZMod p) (c : Bool) : ℂ :=
  if hp : p.Prime then @primeTerm p ⟨hp⟩ k c else 0
theorem extended_prod {R : Type*} [CommMonoid R] {S T : Finset ℕ} (h : S ⊆ T) (f : ℕ → R) :
    (∏ i ∈ T, if i ∈ S then f i else 1) = ∏ i ∈ S, f i := by
  rw [← prod_filter]
  congr 1
  ext; simp only [mem_filter]; exact ⟨And.right,fun hi => ⟨h hi,hi⟩⟩
private theorem factor_zero (p : ℕ) (hp : p.Prime) : primeFactorFourier p 0 true = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have h := both_terms (p:=p) 0
  simpa [primeFactorFourier,hp,base_term,symmetric_fourier] using h
/-- All correcting divisors combine to the truncated product at a squarefree denominator. -/
theorem totalCoeff_eq_coefficient {q : ℕ} [NeZero q] (hq : Squarefree q) (a : (ZMod q)ˣ) :
    ∃ k : (p : ℕ) → ZMod p, (∀ p ∈ q.primeFactors, k p ≠ 0) ∧ ∀ D,
      totalCoeff D q a.val = coefficient q.primeFactors D
        (fun p => primeFactorFourier p (k p) false) (fun p => primeFactorFourier p (k p) true) := by
  classical
  obtain ⟨k,hk,h0,hphase⟩ := factors_for_unit hq a
  have factors (d : ℕ) (hd : Squarefree d) :
      mainCoeff d q a.val =
        ∏ p ∈ (d.lcm q).primeFactors, primeFactorFourier p (k p) (decide (p ∈ d.primeFactors)) := by
    let m := d.lcm q
    have hm := lcm_squarefree hd hq
    have h1 := Nat.primeFactors_mono (Nat.dvd_lcm_left d q) hm.ne_zero
    have h2 := Nat.primeFactors_mono (Nat.dvd_lcm_right d q) hm.ne_zero
    letI : NeZero m := ⟨hm.ne_zero⟩
    let f (p : ℕ) (x : ZMod p) := (if p ∈ d.primeFactors then correctionAt p x else 1) * phaseAt p (k p) x
    have cast {v : ℕ} (h : v∣m) (z : ZMod m) : ZMod.castHom h (ZMod v) z = (z.val:ZMod v) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val z, map_natCast]
    have he (z : ZMod m) :
        divisorWeight d (ZMod.castHom (Nat.dvd_lcm_left d q) (ZMod d) (z-1)).val *
          ZMod.stdAddChar (a.val*ZMod.castHom (Nat.dvd_lcm_right d q) (ZMod q) (z-1)) =
        ∏ p∈m.primeFactors, f p (z-1).val := by
      rw [cast,cast,hphase]
      have per := divisor_period (d:=d) (Nat.mod_modEq (z-1).val d)
      rw [ZMod.val_natCast,per]
      change (∏ p∈d.primeFactors, correctionAt p (z-1).val) * _ = _
      rw [←extended_prod h1,←extended_prod h2,←prod_mul_distrib]
      apply prod_congr rfl; intro p hp
      by_cases h : p∈q.primeFactors
      · simp only [f,if_pos h]
      · simp [h,h0 p h,f,phaseAt,Nat.prime_of_mem_primeFactors hp]
    rw [mainCoeff,dif_neg hd.ne_zero,congrArg (unitMean m) (funext he),unit_tensor m hm]
    rw [← prod_coe_sort m.primeFactors]
    apply prod_congr rfl
    intro i _
    letI : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.2⟩
    have hp : i.val.Prime := Fact.out
    by_cases h : i.val ∣ d <;>
      simp [f,primeFactorFourier,primeTerm,correctionAt,phaseAt,h,hp,hd.ne_zero,Nat.mem_primeFactors]
  have selected (d : ℕ) (hd : Squarefree d) :
      mainCoeff d q a.val = if d.primeFactors ⊆ q.primeFactors then
        (∏ p ∈ d.primeFactors, primeFactorFourier p (k p) true) *
        ∏ p ∈ q.primeFactors \ d.primeFactors, primeFactorFourier p (k p) false else 0 := by
    rw [factors d hd, primeFactors_union hd.ne_zero hq.ne_zero]
    split_ifs with h
    · rw [union_eq_right.mpr h, ← prod_sdiff h]
      rw [prod_congr rfl (fun p (hp : p ∈ d.primeFactors) => by
          rw [decide_eq_true hp]),
        prod_congr rfl (fun p (hp : p ∈ q.primeFactors \ d.primeFactors) => by
          rw [decide_eq_false (mem_sdiff.mp hp).2])]
      exact mul_comm ..
    · obtain ⟨p,hdp,hqp⟩ := not_subset.mp h
      apply prod_eq_zero (mem_union_left _ hdp)
      rw [h0 p hqp, decide_eq_true hdp]
      exact factor_zero _ (Nat.prime_of_mem_primeFactors hdp)
  refine ⟨k,hk,?_⟩
  intro D
  unfold totalCoeff coefficient
  rw [sum_congr rfl fun d hd => selected d (mem_filter.mp hd).2, ← sum_filter]
  have supports : (((Icc 1 D).filter Squarefree).filter fun d => d.primeFactors ⊆ q.primeFactors) =
      (q.divisors.filter Squarefree).filter (· ≤ D) := by
    ext d
    by_cases hs : Squarefree d
    · have he : d.primeFactors ⊆ q.primeFactors ↔ d∣q := by
        rw [← Nat.prod_primeFactors_dvd_iff hq.ne_zero,Nat.prod_primeFactors_of_squarefree hs]
      simp [hs,he,Nat.mem_divisors,hq.ne_zero,show 1≤d from Nat.one_le_iff_ne_zero.mpr hs.ne_zero,and_comm]
    · simp [hs]
  rw [supports,sum_filter,Nat.sum_divisors_filter_squarefree hq.ne_zero,Nat.factors_eq,sum_filter]
  apply sum_congr rfl
  intro t ht
  have hp := Nat.primeFactors_prod (fun p (h : p ∈ t) => Nat.prime_of_mem_primeFactors (mem_powerset.mp ht h))
  simp only [prod_val,id_eq,hp]
private theorem unitMean_zero {m : ℕ} [NeZero m] (f : ZMod m → ℂ) (r : ZMod m)
    (hr : IsNilpotent r) {c : ℂ} (hc : c ≠ 1) (h : ∀ x, f (x+r) = f x*c) : unitMean m f = 0 := by
  let F (x : ZMod m) := if IsUnit x then f x else 0
  have shift (x) : F (x+r) = F x*c := by
    have iff : IsUnit (x+r) ↔ IsUnit x :=
      ⟨fun h => by simpa using hr.neg.isUnit_add_left_of_commute h (Commute.all ..),
        fun h => hr.isUnit_add_left_of_commute h (Commute.all ..)⟩
    simp only [F,iff,h,ite_mul,zero_mul]
  have hsum := Equiv.sum_comp (Equiv.addRight r) F
  change ∑ x, F (x+r) = ∑ x, F x at hsum
  simp_rw [shift,←sum_mul] at hsum
  rw [unitMean,GreenUnitAverage.sum_units_ring]
  change (∑ x, F x) / _ = 0
  simp [eq_zero_of_mul_eq_self_right hc hsum]
theorem mainCoeff_nonsquarefree {q d : ℕ} [NeZero q] (hd : Squarefree d) (hq : ¬ Squarefree q)
    (a : (ZMod q)ˣ) : mainCoeff d q a.val = 0 := by
  classical
  let m := d.lcm q
  letI : NeZero m := ⟨Nat.lcm_ne_zero hd.ne_zero (NeZero.ne _)⟩
  let R := radical m
  have hdR : d ∣ R := (UniqueFactorizationMonoid.dvd_radical_iff hd.isRadical (NeZero.ne m)).mpr (Nat.dvd_lcm_left ..)
  have hn : IsNilpotent (R : ZMod m) := ⟨m,by
    rw [←Nat.cast_pow,ZMod.natCast_eq_zero_iff]; exact Nat.dvd_radical_pow_self (NeZero.ne m)⟩
  rw [mainCoeff,dif_neg hd.ne_zero]
  apply unitMean_zero _ (R:ZMod m) hn (c:=ZMod.stdAddChar (a.val*(R:ZMod q)))
  · intro h
    have hz := ZMod.injective_stdAddChar (h.trans ZMod.stdAddChar.map_zero_eq_one.symm)
    have h0 : (R:ZMod q) = 0 := a.isUnit.mul_right_inj.mp (by simpa using hz)
    exact hq (UniqueFactorizationMonoid.squarefree_radical.squarefree_of_dvd ((ZMod.natCast_eq_zero_iff ..).mp h0))
  · intro x
    have h0 := (ZMod.natCast_eq_zero_iff ..).2 hdR
    simp only [show x+R-1 = x-1+R by ring,map_add,map_natCast,h0,add_zero,mul_add,AddChar.map_add_eq_mul]
    ring
theorem totalCoeff_nonsquarefree {q : ℕ} [NeZero q] (hq : ¬Squarefree q)
    (a : (ZMod q)ˣ) (D : ℕ) : totalCoeff D q a.val = 0 := by
  unfold totalCoeff
  apply sum_eq_zero
  intro d hd
  exact mainCoeff_nonsquarefree (mem_filter.mp hd).2 hq a
/-- For denominator at most D the complete arithmetic main coefficient is nonnegative and real. -/
theorem totalCoeff_small {q D : ℕ} [NeZero q] (a : (ZMod q)ˣ) (h : q ≤ D) :
    ∃ b : ℝ, 0 ≤ b ∧ totalCoeff D q a.val = b := by
  by_cases hq : Squarefree q
  · obtain ⟨k,_,H⟩ := totalCoeff_eq_coefficient hq a
    have pos : 0 ≤ totalCoeff D q a.val := by
      rw [H,coefficient_small (fun p hp => (Nat.prime_of_mem_primeFactors hp).one_le)
        ((Nat.prod_primeFactors_of_squarefree hq).trans_le h)]
      apply prod_nonneg
      intro p hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      let : Fact p.Prime := ⟨hp'⟩
      simpa [primeFactorFourier,hp',both_terms] using local_nonneg (k p)
    exact ⟨_,(Complex.nonneg_iff.mp pos).1,eq_re_of_ofReal_le (r:=0) (by simpa using pos)⟩
  · exact ⟨0,le_rfl,by simp [totalCoeff_nonsquarefree hq a]⟩
theorem totalCoeff_one {D : ℕ} (hD : 1 ≤ D) (a : (ZMod 1)ˣ) : totalCoeff D 1 a.val = 1 := by
  obtain ⟨k,hk,H⟩ := totalCoeff_eq_coefficient (q:=1) squarefree_one a
  rw [H, coefficient_small] <;> simp_all
section
variable {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) (D : ℕ)
/-- At larger conductors the entire complex coefficient has power-saving size. -/
theorem totalCoeff_decay :
    ‖totalCoeff D q a.val‖ ≤ 8^64 / Real.sqrt q := by
  by_cases hq : Squarefree q
  · obtain ⟨k,hk,H⟩ := totalCoeff_eq_coefficient hq a
    rw [H]
    apply (coefficient_norm ..).trans
    have hb (p : ℕ) (hp : p ∈ q.primeFactors) : ‖primeFactorFourier p (k p) true‖ +
        ‖primeFactorFourier p (k p) false‖ ≤ 8/(p:ℝ) := by
      have hp' := Nat.prime_of_mem_primeFactors hp
      let : Fact p.Prime := ⟨hp'⟩
      simpa only [primeFactorFourier,dif_pos hp', Bool.false_eq_true,if_false,if_true] using term_size (k p) (hk p hp)
    trans ∏ p ∈ q.primeFactors, ((8:ℝ)/p)
    · gcongr with p hp
      exact hb p hp
    have e : (∏ p ∈ q.primeFactors, (p:ℝ)) = q := by
      exact (Nat.cast_prod (R:=ℝ) (fun p : ℕ => p) q.primeFactors).symm.trans
        (congrArg (fun n : ℕ => (n:ℝ)) (Nat.prod_primeFactors_of_squarefree hq))
    rw [← e]; exact sqrt_loss q.primeFactors (fun p hp => (Nat.prime_of_mem_primeFactors hp).one_le)
  · rw [totalCoeff_nonsquarefree hq a, norm_zero]; positivity
theorem totalCoeff_norm :
    ‖totalCoeff D q a.val‖ ≤ 8^64 := by
  apply (totalCoeff_decay a D).trans
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
  have hsq : 1 ≤ Real.sqrt q := by simpa using Real.sqrt_le_sqrt hq
  exact div_le_self (by positivity) hsq
end
theorem totalCoeff_large {q D : ℕ} [NeZero q] (a : (ZMod q)ˣ) (hD : 0 < D) (h : D < q) :
    ‖totalCoeff D q a.val‖ ≤ 8^64 / Real.sqrt D :=
  (totalCoeff_decay a D).trans (div_le_div_of_nonneg_left (by positivity)
    (Real.sqrt_pos.mpr (by exact_mod_cast hD)) (Real.sqrt_le_sqrt (by exact_mod_cast h.le)))
end GreenPrimeModel

namespace GreenAmplifier
open Real Nat
def conductors (D : ℕ) := (Icc 1 D).filter Squarefree
def mass (D : ℕ) := ∑ d ∈ conductors D, (d:ℝ)⁻¹
theorem mass_lower (x : ℝ) (hx : 0 ≤ x) :
    log x ≤ (π^2/6)*mass ⌊x⌋₊ := by
  let D := ⌊x⌋₊
  have hh := log_le_harmonic_floor x hx
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at hh
  apply hh.trans
  choose r s h using sq_mul_squarefree
  let f (n : ℕ) := (r n,s n)
  have inj : Function.Injective f := by
    intro i j he
    exact (h i).1.symm.trans ((congrArg (fun z : ℕ×ℕ => z.2^2*z.1) he).trans (h j).1)
  have subset : (Icc 1 D).image f ⊆ conductors D ×ˢ Icc 1 D := by
    rintro z hz
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
    obtain ⟨eq,hs⟩ := h n
    obtain ⟨hn0,hN⟩ := mem_Icc.mp hn
    have hpos : 0 < s n := by by_contra! hn; simp [show s n=0 by omega] at eq; omega
    have hr := le_of_dvd hn0 (show r n ∣ n from ⟨s n^2, by simpa [mul_comm] using eq.symm⟩)
    have hle := le_of_dvd hn0 (show s n ∣ n by exact ⟨s n*r n, by simpa [sq,mul_assoc] using eq.symm⟩)
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hs.ne_zero.bot_lt,hr.trans hN⟩,hs⟩,
      mem_Icc.mpr ⟨hpos,hle.trans hN⟩⟩
  let F (z : ℕ × ℕ) := (z.1:ℝ)⁻¹*(1/(z.2:ℝ)^2)
  have add := sum_le_sum_of_subset_of_nonneg (f:=F) subset (by intro _ _ _; dsimp [F]; positivity)
  rw [sum_image inj.injOn, sum_product] at add
  calc _ = ∑ n ∈ Icc 1 D, F (f n) := by
          apply sum_congr rfl; intro n _
          dsimp [F,f]
          have hn := congrArg (fun j : ℕ => (j:ℝ)) (h n).1
          push_cast at hn
          rw [←hn,mul_inv_rev,one_div]
       _ ≤ _ := add
       _ = mass D * (∑ k ∈ Icc 1 D, 1/(k:ℝ)^2) := by
          simp only [F,mass,←mul_sum,←sum_mul]
       _ ≤ _ := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (sum_le_hasSum _ (by intros; positivity) hasSum_zeta_two)
            (sum_nonneg fun _ _ => by positivity)
end GreenAmplifier

namespace GreenRamanujan
open GreenPrimeModel
open scoped Classical
def kernel (p : ℕ) (x : ZMod p) : ℝ := (p:ℝ)⁻¹ - if x=0 then 1 else 0
def row (d n : ℕ) : ℝ := ∏ p ∈ d.primeFactors, kernel p n
theorem kernel_norm {p : ℕ} (hp : p.Prime) (x : ZMod p) : |kernel p x| ≤ 1 := by
  have h0 := inv_pos.mpr (Nat.cast_pos (α:=ℝ).mpr hp.pos)
  have h1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hp.one_le : 1≤(p:ℝ))
  simp only [kernel,abs_le]; split_ifs <;> constructor <;> linarith
theorem row_norm (d n : ℕ) : |row d n| ≤ 1 := by
  rw [row,abs_prod]
  exact prod_le_one (fun _ _ => abs_nonneg _) fun p hp => kernel_norm (Nat.prime_of_mem_primeFactors hp) _
theorem row_rough {D d n : ℕ} (hd : d ∈ GreenAmplifier.conductors D)
    (rough : ∀ r ∈ Icc 1 D, r∣n → r=1) : row d n = (d:ℝ)⁻¹ := by
  obtain ⟨hD,hs⟩ := mem_filter.mp hd
  unfold row
  calc _ = ∏ p∈d.primeFactors, (p:ℝ)⁻¹ := by
          apply prod_congr rfl; intro p hp
          have h := Nat.mem_primeFactors.mp hp
          have hn : ¬p∣n := fun he => h.1.ne_one (rough p
            (mem_Icc.mpr ⟨h.1.one_le,(Nat.le_of_dvd (mem_Icc.mp hD).1 h.2.1).trans (mem_Icc.mp hD).2⟩) he)
          simp [kernel,ZMod.natCast_eq_zero_iff,hn]
       _ = _ := by rw [prod_inv_distrib,←Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hs]
theorem prime_tensor {m : ℕ} [NeZero m] (hm : Squarefree m) (f : (p : ℕ) → ZMod p → ℝ) :
    (∑ x : ZMod m, ∏ p ∈ m.primeFactors, f p x.val) =
      ∏ i : m.primeFactors, (letI : NeZero i.val := ⟨(Nat.prime_of_mem_primeFactors i.2).ne_zero⟩;
        ∑ x : ZMod i.val, f i.val x) := by
  letI (i : m.primeFactors) : NeZero i.val := ⟨(Nat.prime_of_mem_primeFactors i.2).ne_zero⟩
  let E := primeCoordinates hm
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv E.toEquiv
  intro x
  rw [←prod_coe_sort m.primeFactors (fun p => f p x.val)]
  exact prod_congr rfl fun i _ => congrArg (f i.val) (coordinate_val hm x i).symm
private theorem kernel_mean {p : ℕ} [NeZero p] : ∑ x : ZMod p, kernel p x = 0 := by
  simp [kernel,sum_sub_distrib,(Nat.cast_ne_zero.mpr (NeZero.ne p) : (p:ℝ)≠0)]
private theorem kernel_square {p : ℕ} [NeZero p] :
    ∑ x : ZMod p, (kernel p x)^2 = 1 - (p:ℝ)⁻¹ := by
  have h (x : ZMod p) : (kernel p x)^2 = (p:ℝ)⁻¹ ^2 + if x=0 then 1-2*(p:ℝ)⁻¹ else 0 := by
    unfold kernel; split_ifs <;> ring
  simp only [h,sum_add_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,sum_ite_eq',mem_univ,if_true]
  field_simp [Nat.cast_ne_zero.mpr (NeZero.ne p)]; ring
theorem row_period {d m n : ℕ} (hd : d∣m) : row d (n:ZMod m).val = row d n := by
  apply prod_congr rfl; intro p hp
  apply congrArg (kernel p)
  rw [ZMod.val_natCast]
  exact (ZMod.natCast_eq_natCast_iff ..).mpr ((Nat.mod_modEq n m).of_dvd ((Nat.dvd_of_mem_primeFactors hp).trans hd))
theorem total {d r : ℕ} (hd : Squarefree d) (hr : Squarefree r) :
    letI : NeZero (d.lcm r) := ⟨Nat.lcm_ne_zero hd.ne_zero hr.ne_zero⟩
    (∑ x : ZMod (d.lcm r), row d x.val * row r x.val) ≤ if d=r then 1 else 0 := by
  let m := d.lcm r
  letI : NeZero m := ⟨Nat.lcm_ne_zero hd.ne_zero hr.ne_zero⟩
  have hm : Squarefree m := lcm_squarefree hd hr
  have hd' := Nat.primeFactors_mono (Nat.dvd_lcm_left d r) hm.ne_zero
  have hr' := Nat.primeFactors_mono (Nat.dvd_lcm_right d r) hm.ne_zero
  let f (p : ℕ) (x : ZMod p) := (if p∈d.primeFactors then kernel p x else 1) *
    (if p∈r.primeFactors then kernel p x else 1)
  have e (n : ℕ) : row d n * row r n = ∏ p∈m.primeFactors, f p n := by
    simp only [f,prod_mul_distrib,row]
    rw [extended_prod (T:=m.primeFactors) hd' (fun p => kernel p n),extended_prod (T:=m.primeFactors) hr' (fun p => kernel p n)]
  simp_rw [e]
  rw [prime_tensor hm f]
  by_cases h : d=r
  · subst r; rw [if_pos rfl]
    have hs (i : m.primeFactors) : i.val ∈ d.primeFactors := by simpa [m] using i.2
    letI (i : m.primeFactors) : NeZero i.val := ⟨(Nat.prime_of_mem_primeFactors i.2).ne_zero⟩
    simp_rw [f,if_pos (hs _),←sq,kernel_square]
    apply prod_le_one
    · intro i _; exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Nat.prime_of_mem_primeFactors i.2).one_le))
    · intros; simp
  · have hdif : ¬ ∀ p, p∈d.primeFactors ↔ p∈r.primeFactors := fun e => h <|
      (Nat.prod_primeFactors_of_squarefree hd).symm.trans ((congrArg (fun t : Finset ℕ => ∏ p∈t,p)
        (ext e)).trans (Nat.prod_primeFactors_of_squarefree hr))
    obtain ⟨p,hp⟩ := not_forall.mp hdif
    have hm' : p∈m.primeFactors := by
      by_cases hp' : p∈d.primeFactors
      · exact hd' hp'
      · exact hr' (by tauto)
    let i : m.primeFactors := ⟨p,hm'⟩
    rw [if_neg h, prod_eq_zero (mem_univ i)]
    letI : NeZero p := ⟨(Nat.prime_of_mem_primeFactors hm').ne_zero⟩
    change (∑ x : ZMod p, f p x)=0
    by_cases h1 : p∈d.primeFactors <;> by_cases h2 : p∈r.primeFactors <;> simp_all [f,kernel_mean]
end GreenRamanujan

namespace GreenAmplifier
open Nat
section
variable {P : ℕ} [NeZero P]
theorem periodic_blocks {R : Type*} [AddCommMonoid R]
    (F : ZMod P → R) (M U : ℕ) :
    ∑ n ∈ Ioc M U, F n = ((U-M)/P) • (∑ x, F x) +
      ∑ j ∈ range ((U-M)%P), F ((M+1+P*((U-M)/P)+j:ℕ):ZMod P) := by
  have cycle (a : ℕ) : ∑ n ∈ range P, F ((a+n:ℕ):ZMod P) = ∑ x,F x := by
    simp only [cast_add]
    have e (f : ZMod P → R) : ∑ j∈range P, f j = ∑ j, f j := by
      cases P with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ P =>
        calc _ = ∑ j : ZMod (P+1), f (j.val:ZMod (P+1)) := (Fin.sum_univ_eq_sum_range ..).symm
             _ = _ := by simp
    rw [e (fun j => F (a+j))]
    exact Equiv.sum_comp (Equiv.addLeft (a:ZMod P)) F
  have blocks (a b : ℕ) : ∑ n ∈ range (P*b), F ((a+n:ℕ):ZMod P) = b • ∑ x, F x := by
    induction b with
    | zero => simp
    | succ b hb =>
      rw [mul_succ,sum_range_add,hb,succ_nsmul]
      simpa only [add_assoc] using congrArg (fun t => b • (∑ x,F x) + t) (cycle (a+P*b))
  rw [show Ioc M U=Ico (M+1) (U+1) by ext; simp,sum_Ico_eq_sum_range,Nat.add_sub_add_right]
  conv_lhs => rw [←div_add_mod (U-M) P,sum_range_add,blocks]
  simp only [add_assoc]
theorem periodic_Ioc (F : ZMod P → ℂ) (hn : ∀ a, ‖F a‖ ≤ 1)
    (hc : ∑ a, F a = 0) (M U : ℕ) : ‖∑ n ∈ Ioc M U, F n‖ ≤ P := by
  rw [periodic_blocks,hc,nsmul_zero,zero_add]
  exact (norm_sum_le ..).trans ((sum_le_sum fun j _ => hn _).trans <| by
    simpa using (cast_le (α:=ℝ)).mpr (mod_lt (U-M) (NeZero.pos P)).le)
theorem periodic_major (F : ZMod P → ℝ) (hn : ∀ a, F a ≤ 1)
    {C : ℝ} (hC : 0≤C) (hc : ∑ a, F a ≤ C) {M U : ℕ} (hm : M≤U) :
    ∑ n ∈ Ioc M U, F n ≤ ((U:ℝ)-M)/P*C+P := by
  rw [periodic_blocks,nsmul_eq_mul]
  apply _root_.add_le_add
  · rw [←cast_sub hm]
    exact (mul_le_mul_of_nonneg_left hc (cast_nonneg _)).trans (mul_le_mul_of_nonneg_right cast_div_le hC)
  · exact (sum_le_sum fun j _ => hn _).trans <| by
      simpa using (cast_le (α:=ℝ)).mpr (mod_lt (U-M) (NeZero.pos P)).le
end
end GreenAmplifier

namespace GreenAmplifier
open Nat
open scoped Classical
def Family (Q : ℕ) := (q : Icc 1 Q) × {χ : DirichletCharacter ℂ q.val // χ.IsPrimitive}
noncomputable instance (Q : ℕ) : Fintype (Family Q) :=
  letI (q : Icc 1 Q) : NeZero (q:ℕ) := ⟨(show 0<(q:ℕ) from (mem_Icc.mp q.property).1).ne'⟩
  inferInstanceAs (Fintype ((q : Icc 1 Q) × {χ : DirichletCharacter ℂ q.val // χ.IsPrimitive}))
instance (Q : ℕ) : DecidableEq (Family Q) := Classical.decEq _
section
variable {Q : ℕ} (u : Family Q) (n : ℕ)
def Family.val : ℂ := u.2.val (n:ZMod u.1.val)
theorem Family.bound : ‖u.val n‖ ≤ 1 := by
  letI : NeZero u.1.val := ⟨(show 0<u.1.val from (mem_Icc.mp u.1.property).1).ne'⟩
  exact u.2.val.norm_le_one _
end
theorem family_card (Q : ℕ) : Fintype.card (Family Q) ≤ Q^2 := by
  letI (q : Icc 1 Q) : NeZero (q:ℕ) := ⟨(show 0<(q:ℕ) from (mem_Icc.mp q.property).1).ne'⟩
  change Fintype.card ((q : Icc 1 Q) × {χ : DirichletCharacter ℂ q.val // χ.IsPrimitive}) ≤ _
  rw [Fintype.card_sigma]
  calc _ ≤ ∑ _q : Icc 1 Q, Q := by
          apply sum_le_sum; intro q _
          exact (Fintype.card_subtype_le _).trans (by
            rw [←card_eq_fintype_card,card_eq_totient_of_hasEnoughRootsOfUnity ℂ]
            exact (totient_le _).trans (mem_Icc.mp q.property).2)
       _ = _ := by simp [sq]
theorem separating_unit {Q m : ℕ} [NeZero m] (u v : Family Q) (hne : u≠v)
    (hu : u.1.val∣m) (hv : v.1.val∣m) :
    ∃ z : (ZMod m)ˣ, u.2.val (ZMod.castHom hu _ z) * star (v.2.val (ZMod.castHom hv _ z)) ≠ 1 := by
  obtain ⟨⟨q,hq⟩,χ,hχ⟩ := u
  obtain ⟨⟨r,hr⟩,ψ,hψ⟩ := v
  letI : NeZero q := ⟨(show 0<q from (mem_Icc.mp hq).1).ne'⟩
  letI : NeZero r := ⟨(show 0<r from (mem_Icc.mp hr).1).ne'⟩
  let Z := changeLevel hu χ*(changeLevel hv ψ)⁻¹
  have hn : Z≠1 := by
    intro e
    have he := mul_inv_eq_one.mp e
    have hc := congrArg conductor he
    simp only [conductor_changeLevel] at hc
    change χ.conductor=q at hχ
    change ψ.conductor=r at hψ
    rw [hχ,hψ] at hc
    subst r
    have hh := changeLevel_injective hu he
    subst ψ; exact hne rfl
  obtain ⟨z,hz⟩ := MulChar.ne_one_iff.mp hn
  exact ⟨z,by simpa only [Z,MulChar.mul_apply,←MulChar.star_apply',changeLevel_eq_cast_of_dvd,ZMod.castHom_apply] using hz⟩
end GreenAmplifier

namespace GreenRamanujan
open GreenAmplifier
open scoped Classical
private theorem cast_val {p m : ℕ} [NeZero m] (h : p∣m) (x : ZMod m) :
    (x.val:ZMod p) = ZMod.castHom h (ZMod p) x := by
  conv_rhs => rw [←ZMod.natCast_zmod_val x,map_natCast]
theorem row_invariant {d m : ℕ} [NeZero m] (hd : d∣m) (u : (ZMod m)ˣ) (x : ZMod m) :
    row d ((u:ZMod m)*x).val = row d x.val := by
  apply prod_congr rfl; intro p hp
  have h := (Nat.dvd_of_mem_primeFactors hp).trans hd
  rw [cast_val h,cast_val h,map_mul]
  have hu := u.isUnit.map (ZMod.castHom h (ZMod p))
  simp only [kernel,hu.mul_right_eq_zero]
theorem offdiag {Q d r M U : ℕ} (u v : Family Q) (hne : u≠v)
    (hd : 0<d) (hr : 0<r) :
    ‖∑ n ∈ Ioc M U, (row d n:ℂ)*row r n*(u.val n*star (v.val n))‖ ≤ (Q:ℝ)^2*(d*r) := by
  let q := u.1.val*v.1.val
  let m := q*(d*r)
  have hq : q∣m := dvd_mul_right ..
  have hdm : d∣m := (dvd_mul_right d r).trans (dvd_mul_left ..)
  have hrm : r∣m := (dvd_mul_left r d).trans (dvd_mul_left ..)
  letI : NeZero m := ⟨(Nat.mul_pos (Nat.mul_pos (mem_Icc.mp u.1.2).1 (mem_Icc.mp v.1.2).1) (Nat.mul_pos hd hr)).ne'⟩
  have hu : u.1.val∣m := (dvd_mul_right ..).trans hq
  have hv : v.1.val∣m := (dvd_mul_left ..).trans hq
  letI : NeZero u.1.val := ⟨(show 0<u.1.val from (mem_Icc.mp u.1.2).1).ne'⟩
  letI : NeZero v.1.val := ⟨(show 0<v.1.val from (mem_Icc.mp v.1.2).1).ne'⟩
  let X (x : ZMod m) := u.2.val (ZMod.castHom hu _ x)*star (v.2.val (ZMod.castHom hv _ x))
  let g (x : ZMod m) : ℂ := (row d x.val:ℂ)*row r x.val*X x
  obtain ⟨z,hz⟩ := separating_unit u v hne hu hv
  have map (x : ZMod m) : g ((z:ZMod m)*x) = X z*g x := by
    simp only [g,X,row_invariant hdm,row_invariant hrm,map_mul,star_mul]; ring
  have zero : ∑ x, g x = 0 := by
    apply eq_zero_of_mul_eq_self_left hz
    simpa only [mul_sum,map] using z.mulLeft_bijective.sum_comp g
  have H := periodic_Ioc g (fun x => by
    simp only [g,X,norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_one₀ (mul_le_one₀ (row_norm ..) (abs_nonneg _) (row_norm ..)) (by positivity)
      (mul_le_one₀ (u.2.val.norm_le_one _) (norm_nonneg _) (v.2.val.norm_le_one _))) zero M U
  have nat (n : ℕ) : g n = (row d n:ℂ)*row r n*(u.val n*star (v.val n)) := by
    simp only [g,X,row_period hdm,row_period hrm,map_natCast,Family.val]
  simp_rw [nat] at H
  apply H.trans
  change ((u.1.val*v.1.val*(d*r):ℕ):ℝ) ≤ _
  push_cast
  rw [sq]
  gcongr
  · exact_mod_cast (mem_Icc.mp u.1.2).2
  · exact_mod_cast (mem_Icc.mp v.1.2).2
theorem diagonal {d r M U : ℕ} (hd : Squarefree d) (hr : Squarefree r) (hm : M≤U) :
    ∑ n∈Ioc M U,row d n*row r n ≤ (if d=r then ((U:ℝ)-M)/d else 0)+(d:ℝ)*r := by
  let m := d.lcm r
  letI : NeZero m := ⟨Nat.lcm_ne_zero hd.ne_zero hr.ne_zero⟩
  let f (x : ZMod m) := row d x.val * row r x.val
  have hbound (x : ZMod m) : f x ≤ 1 := by
    apply (le_abs_self _).trans
    dsimp only [f]
    rw [abs_mul]
    exact mul_le_one₀ (row_norm ..) (abs_nonneg _) (row_norm ..)
  have h := periodic_major f hbound
    (show (0:ℝ) ≤ if d=r then 1 else 0 by split <;> norm_num) (total hd hr) hm
  simp only [f,row_period (Nat.dvd_lcm_left d r),row_period (Nat.dvd_lcm_right d r)] at h
  apply h.trans
  apply add_le_add
  · by_cases he : d=r <;> simp [m,he]
  · exact_mod_cast Nat.lcm_le_mul hd.ne_zero.bot_lt hr.ne_zero.bot_lt
end GreenRamanujan

namespace GreenRamanujan
open GreenAmplifier
open scoped Classical
def amp (D n : ℕ) := ∑ d∈conductors D,row d n
theorem rough {D n : ℕ} (h : ∀ r ∈ Icc 1 D, r∣n → r=1) : amp D n = mass D :=
  sum_congr rfl fun _ hd => row_rough hd h
private theorem expand {R : Type*} [CommSemiring R] (I S : Finset ℕ)
    (f : ℕ → ℕ → R) (g : ℕ → R) :
    ∑ n∈I,(∑ d∈S,f d n)^2*g n = ∑ d∈S,∑ r∈S,∑ n∈I,f d n*f r n*g n := by
  simp only [sq,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro i _
  rw [sum_comm]
  simp_rw [mul_comm (f i _)]
private theorem cost (D : ℕ) : ∑ d∈conductors D,(d:ℝ) ≤ (D:ℝ)^2 := by
  calc _ ≤ ∑ d∈Icc 1 D,(d:ℝ) := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros; positivity)
       _ ≤ ∑ _d∈Icc 1 D,(D:ℝ) := sum_le_sum fun _ hd => Nat.cast_le.mpr (mem_Icc.mp hd).2
       _ = _ := by simp [sq]
theorem energy {M U : ℕ} (hm : M≤U) (D : ℕ) :
    ∑ n∈Ioc M U, (amp D n)^2 ≤ ((U:ℝ)-M)*mass D+((D:ℝ)^2)^2 := by
  have e := expand (Ioc M U) (conductors D) row (fun _ => (1:ℝ))
  simp only [mul_one] at e
  unfold amp
  rw [e]
  calc _ ≤ ∑ d∈conductors D, ∑ r∈conductors D,
              ((if d=r then ((U:ℝ)-M)/d else 0)+(d:ℝ)*r) :=
            sum_le_sum fun d hd => sum_le_sum fun r hr => diagonal (mem_filter.mp hd).2 (mem_filter.mp hr).2 hm
       _ = ((U:ℝ)-M)*(mass D) + (∑ d∈conductors D,(d:ℝ))^2 := by
           simp only [sum_add_distrib,sum_ite_eq',sum_ite_eq,sq,←mul_sum,←sum_mul]
           simp [mass,div_eq_mul_inv,mul_sum]
       _ ≤ _ := by gcongr; exact cost D
theorem pair_sum {Q M U : ℕ} (u v : Family Q) (hne : u≠v) (D : ℕ) :
    ‖∑ n∈Ioc M U, (amp D n:ℂ)^2*(u.val n*star (v.val n))‖ ≤ ((D:ℝ)^2)^2*(Q:ℝ)^2 := by
  unfold amp
  simp only [Complex.ofReal_sum]
  rw [expand]
  apply (norm_sum_le ..).trans
  calc _ ≤ ∑ d∈conductors D, ∑ r∈conductors D, (Q:ℝ)^2*(d*r) := by
          apply sum_le_sum; intro d hd
          apply (norm_sum_le ..).trans
          exact sum_le_sum fun r hr => offdiag u v hne (mem_Icc.mp (mem_filter.mp hd).1).1 (mem_Icc.mp (mem_filter.mp hr).1).1
       _ = (Q:ℝ)^2*(∑ d∈conductors D,(d:ℝ))^2 := by
          simp_rw [←mul_sum,sq,←sum_mul]
       _ ≤ _ := by rw [mul_comm]; gcongr; exact cost D
end GreenRamanujan

namespace GreenAmplifier
open Nat Real Matrix GreenRamanujan
open scoped Classical
theorem interval_sieve {M U Q D : ℕ} (hm : M≤U) (S : Finset ℕ) (hs : S⊆Ioc M U) (a : ℕ → ℂ)
    (support : ∀ n ∈ S, amp D n=mass D) :
    (mass D)^2*(∑ u : Family Q, ‖∑ n ∈ S, a n*u.val n‖^2) ≤
      (((U:ℝ)-M)*mass D + ((D:ℝ)^2)^2*(1+(Q:ℝ)^4))*(∑ n ∈ S, ‖a n‖^2) := by
  let I := Ioc M U
  have inter : I ∩ S = S := inter_eq_right.mpr hs
  let F : Matrix (Family Q) I ℂ := fun u n => (amp D n:ℂ)*u.val n
  let L := (U:ℝ)-M
  let B := ((D:ℝ)^2)^2
  have hB : 0 ≤ B := sq_nonneg _
  have hmass : 0 ≤ mass D := sum_nonneg fun _ _ => by positivity
  have hL : 0≤L := sub_nonneg.mpr (Nat.cast_le.mpr hm)
  have gram (u v : Family Q) : (F*Fᴴ) u v =
      ∑ n ∈ I, (amp D n:ℂ)^2*(u.val n*star (v.val n)) := by
    rw [mul_apply]
    change (∑ n : I, ((amp D n:ℂ)*u.val n)*star ((amp D n:ℂ)*v.val n)) = _
    rw [←sum_coe_sort I (fun n => (amp D n:ℂ)^2*(u.val n*star (v.val n)))]
    apply sum_congr rfl; intro n _
    simp only [star_mul',Complex.star_def,Complex.conj_ofReal]; ring
  have diag (u : Family Q) : ‖(F*Fᴴ) u u‖ ≤ L*mass D+B := by
    rw [gram]; apply (norm_sum_le ..).trans
    apply le_trans _ (energy hm D)
    apply sum_le_sum; intro n _
    rw [norm_mul,norm_pow,norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    have h := u.bound n
    simpa using mul_le_mul_of_nonneg_left (mul_le_mul h h (norm_nonneg _) zero_le_one) (sq_nonneg (amp D n))
  have off (u v : Family Q) (hne : u≠v) : ‖(F*Fᴴ) u v‖ ≤ B*(Q:ℝ)^2 := by
    rw [gram]
    exact pair_sum u v hne D
  let b (n : ℕ) := if n∈S then a n else 0
  have h := GreenWeakSieve.gram_bound F (fun n => b n) (add_nonneg (mul_nonneg hL hmass) hB)
    (mul_nonneg hB (sq_nonneg (Q:ℝ))) diag off
  have row (u : Family Q) : ∑ n : I, F u n*b n = (mass D:ℂ)*∑ n ∈ S, a n*u.val n := by
    rw [sum_coe_sort I (fun n => (amp D n:ℂ)*u.val n*b n),mul_sum]
    simp only [b,mul_ite,mul_zero,sum_ite_mem,inter]
    exact sum_congr rfl fun n hn => by rw [support n hn]; ring
  simp_rw [row,norm_mul,mul_pow] at h
  rw [←mul_sum,Complex.norm_real,Real.norm_eq_abs,sq_abs,sum_coe_sort I (fun n => ‖b n‖^2)] at h
  have norms : ∑ n∈I, ‖b n‖^2 = ∑ n∈S, ‖a n‖^2 := by
    simp [b,apply_ite (fun z : ℂ => ‖z‖^2),inter]
  rw [norms] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
  have hn : (Fintype.card (Family Q):ℝ) ≤ (Q:ℝ)^2 := by exact_mod_cast family_card Q
  dsimp only [L,B] at *
  nlinarith only [mul_le_mul_of_nonneg_right hn (mul_nonneg hB (sq_nonneg (Q:ℝ)))]
end GreenAmplifier

namespace GreenAmplifier
open Nat Real
open scoped Classical
theorem prime_interval_sieve (Q : ℝ) (hQ : 1≤Q) (M U : ℕ) (hm : M≤U)
    (S : Finset ℕ) (hs : S ⊆ Ioc M U) (hp : ∀ n∈S, n.Prime ∧ Q<n) (a : ℕ → ℂ) :
    Real.log Q * (∑ u : Family ⌊Q⌋₊, ‖∑ n ∈ S, a n*u.val n‖^2) ≤
      2*(((U:ℝ)-M)+2*Q^8)*(∑ n ∈ S, ‖a n‖^2) := by
  let K := ⌊Q⌋₊
  have hK' : (K:ℝ)≤Q := floor_le (by linarith)
  have main := interval_sieve (Q:=K) (D:=K) hm S hs a (fun n hn => GreenRamanujan.rough (by
    intro r hr h
    rcases (dvd_prime (hp n hn).1).mp h with h|rfl
    · exact h
    · exact ((hp _ hn).2.not_ge ((Nat.cast_le.mpr (mem_Icc.mp hr).2).trans hK')).elim))
  have hK : 1≤K := (one_le_floor_iff _).mpr hQ
  let Y := ∑ u : Family K, ‖∑ n∈S, a n*u.val n‖^2
  let A := ∑ n ∈ S, ‖a n‖^2
  let L : ℝ := U-M
  let c := π^2/6
  change mass K ^ 2*Y ≤ (L*mass K+((K:ℝ)^2)^2*(1+(K:ℝ)^4))*A at main
  have hmass : 1≤ mass K := by
    have hmem : 1 ∈ conductors K := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hK⟩,squarefree_one⟩
    simpa [mass] using (single_le_sum (f:=fun n:ℕ => (n:ℝ)⁻¹) (fun _ _ => by positivity) hmem)
  have hl := mass_lower Q (by linarith)
  have hπ : c < 5/3 := by dsimp [c]; nlinarith [pi_lt_d4,pi_pos]
  have hA : 0≤A := sum_nonneg (fun _ _ => sq_nonneg _)
  have hY : 0≤Y := sum_nonneg (fun _ _ => sq_nonneg _)
  have hE : ((K:ℝ)^2)^2*(1+(K:ℝ)^4) ≤ 2*Q^8 := by
    calc _ ≤ (Q^2)^2*(1+Q^4) := by gcongr
         _ ≤ _ := by nlinarith only [pow_le_pow_right₀ hQ (by decide : 4≤8)]
  have hl' : log Q ≤ 2*mass K := hl.trans (mul_le_mul_of_nonneg_right (by linarith : c≤2) (by linarith))
  have he := mul_le_mul_of_nonneg_right hE hA
  have hmQ : 0≤2*Q^8*A := by positivity
  have HB : mass K*Y ≤ (L+2*Q^8)*A := by
    apply le_of_mul_le_mul_left (a:=mass K) _ (by linarith)
    nlinarith only [main,he,mul_le_mul_of_nonneg_right hmass hmQ]
  change log Q*Y ≤ 2*(L+2*Q^8)*A
  nlinarith only [HB,mul_le_mul_of_nonneg_right hl' hY]
end GreenAmplifier

namespace GreenHybrid
open FourierTransform Real Set
open scoped SchwartzMap Classical ContDiff
section
variable {f : ℝ → ℂ} (h1 : Integrable f) (h2 : MemLp f 2)
include f h1 h2
private theorem fourier_ae :
    𝓕 f =ᵐ[volume] ⇑(𝓕 h2.toLp : Lp ℂ 2 volume) := by
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (show Continuous (𝓕 f) by rw [← fourierTransform_toLp (memLp_one_iff_integrable.mpr h1)]; exact BoundedContinuousFunction.continuous _).locallyIntegrable
  · exact (Lp.memLp _).locallyIntegrable (by norm_num)
  intro g hg hc
  let H := (show HasCompactSupport (Complex.ofRealCLM ∘ g) from hc.comp_left rfl).toSchwartzMap
    (show ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) by fun_prop)
  have hf := congrArg (fun d : 𝓢'(ℝ,ℂ) => d H) (Lp.fourier_toTemperedDistribution_eq h2.toLp)
  simp only [TemperedDistribution.fourier_apply,Lp.toTemperedDistribution_apply,smul_eq_mul] at hf
  have swap : (∫ t, 𝓕 H t * f t) = ∫ x, H x * 𝓕 f x := by
    simpa using! VectorFourier.integral_bilin_fourierIntegral_eq_flip
      (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ ℝ) continuous_fourierChar continuous_inner H.integrable h1
  have hh : (∫ t, 𝓕 H t * (h2.toLp) t) = ∫ t, 𝓕 H t * f t := by
    apply integral_congr_ae; filter_upwards [h2.coeFn_toLp] with t ht; rw [ht]
  simpa [H] using swap.symm.trans (hh.symm.trans hf)
private theorem integral_sq_fourier :
    (∫ t, ‖𝓕 f t‖^2) = ∫ t, ‖f t‖^2 := by
  have eqn (g : Lp ℂ 2 (volume : Measure ℝ)) : (∫ t, ‖g t‖^2) = ‖g‖^2 := by
    have h := congrArg (RCLike.re (K := ℂ)) (L2.inner_def g g)
    rw [← integral_re] at h
    · simpa only [← norm_sq_eq_re_inner] using h.symm
    · exact L2.integrable_inner g g
  calc _ = ∫ t, ‖(𝓕 h2.toLp : Lp ℂ 2 volume) t‖^2 := by
          apply integral_congr_ae; filter_upwards [fourier_ae h1 h2] with t ht; rw [ht]
       _ = ∫ t, ‖(h2.toLp) t‖^2 := by rw [eqn,eqn,Lp.norm_fourier_eq]
       _ = _ := by apply integral_congr_ae; filter_upwards [h2.coeFn_toLp] with t ht; rw [ht]
end
private def wave (t x : ℝ) : ℂ := Complex.exp (((-t*x : ℝ):ℂ)*Complex.I)
private lemma wave_add (t x y : ℝ) : wave t (x+y) = wave t x * wave t y := by
  simp [wave,mul_add,add_mul,Complex.exp_add]
private def box (h x : ℝ) := Ico (x-h/2) (x+h/2)
section
variable (s : Finset ℕ) (b : ℕ → ℂ)
private def windows (h u : ℝ) :=
  ∑ n ∈ s, (box h (log n)).indicator (fun _ => b n) u
private lemma windows_lp (h : ℝ) (p : ENNReal) :
    MemLp (windows s b h) p volume := by
  apply memLp_finsetSum; intro n _
  exact memLp_indicator_const _ measurableSet_Ico _ (.inr measure_Ico_lt_top.ne)
private lemma window_transform {h : ℝ} (hh : 0 ≤ h) (t : ℝ) :
    𝓕 (windows s b h) (t/(2*π)) =
    (∫ y in -(h/2)..h/2, wave t y) * ∑ n ∈ s, b n * wave t (log n) := by
  rw [fourier_real_eq_integral_exp_smul]
  have he (u : ℝ) : Complex.exp (↑(-2 * π * u * (t / (2*π))) * Complex.I) = wave t u := by
    unfold wave; congr 2; congr 1; field_simp
  simp_rw [he,smul_eq_mul,windows,mul_sum]
  have hi (n : ℕ) (u : ℝ) := @indicator_mul_right ℝ ℂ _ u (box h (log n))
    (wave t) (fun _ => b n)
  simp_rw [← hi]; rw [integral_finsetSum]
  · apply sum_congr rfl; intro n _
    rw [box,integral_indicator measurableSet_Ico,integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : log n-h/2 ≤ log n+h/2)]
    rw [sub_eq_add_neg,← intervalIntegral.integral_comp_add_left]
    simp_rw [wave_add]
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul]; ring
  · intro n _
    apply (integrable_indicator_iff measurableSet_Ico).mpr
    apply IntegrableOn.mono_set _ Set.Ico_subset_Icc_self
    apply Continuous.integrableOn_Icc; unfold wave; fun_prop
private lemma kernel_lower {t h : ℝ} (hh : 0 ≤ h) (ht : |t| * h≤1) :
    3*h/4 ≤ ‖∫ y in -(h/2)..h/2, wave t y‖ := by
  have hw : Continuous (wave t) := by unfold wave; fun_prop
  apply le_trans _ (Complex.re_le_norm _)
  change _ ≤ RCLike.re (∫ y in -(h/2)..h/2, wave t y)
  rw [← intervalIntegral.intervalIntegral_re (hw.intervalIntegrable _ _)]
  have c := intervalIntegral.integral_mono_on (μ:=volume) (by linarith : -(h/2) ≤ h/2)
    (f:=fun _ : ℝ => 3/4) intervalIntegrable_const ((Complex.continuous_re.comp hw).intervalIntegrable ..) (fun y hy => by
      have hy' : |y|≤h/2 := abs_le.mpr hy
      have hty : |t*y|≤1/2 := by rw [abs_mul]; linarith [mul_le_mul_of_nonneg_left hy' (abs_nonneg t)]
      change 3/4 ≤ (wave t y).re
      rw [show (wave t y).re=cos (t*y) by simp [wave,Complex.exp_re,neg_mul]]
      nlinarith [one_sub_sq_div_two_le_cos (x:=t*y),sq_abs (t*y),sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤1/2) |>.mpr hty])
  rw [intervalIntegral.integral_const,smul_eq_mul] at c
  change 3*h/4 ≤ ∫ x in -(h/2)..h/2, (Complex.re ∘ wave t) x
  linarith only [c]
private theorem gallagher {T h : ℝ}
    (hh : 0 < h) (hTh : T*h ≤ 1) :
    (3*h/4)^2 * (∫ t in Set.Ioc (-T) T, ‖∑ n ∈ s, b n * wave t (log n)‖^2) ≤
      2*π * ∫ u, ‖windows s b h u‖^2 := by
  let f := windows s b h
  have h1 := memLp_one_iff_integrable.mp (windows_lp s b h 1)
  have h2 := windows_lp s b h 2
  have hi : Integrable (fun t => ‖𝓕 f t‖^2) := by
    apply ((Lp.memLp (𝓕 h2.toLp : Lp ℂ 2 volume)).integrable_norm_pow (p := 2) (by decide)).congr
    filter_upwards [fourier_ae h1 h2] with t ht; rw [← ht]
  have hs := hi.comp_div (by positivity : 2*π ≠ 0)
  rw [← integral_sq_fourier h1 h2, ← smul_eq_mul (2*π),
    ← abs_of_pos (by positivity : 0 < 2*π), ← Measure.integral_comp_div]
  apply le_trans _ (setIntegral_le_integral (s := Set.Ioc (-T) T) hs (Filter.Eventually.of_forall fun _ => sq_nonneg _))
  rw [← integral_const_mul]
  refine setIntegral_mono_on ?_ hs.integrableOn measurableSet_Ioc ?_
  · apply Continuous.integrableOn_Icc _ |>.mono_set Set.Ioc_subset_Icc_self
    unfold wave; fun_prop
  · intro t ht
    change _ ≤ ‖𝓕 (windows s b h) (t/(2*π))‖^2
    rw [window_transform _ _ hh.le,norm_mul,mul_pow (‖_‖ : ℝ) ‖_‖]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply pow_le_pow_left₀ (by positivity)
    exact kernel_lower hh.le ((mul_le_mul_of_nonneg_right (abs_le.mpr ⟨ht.1.le,ht.2⟩) hh.le).trans hTh)
end
theorem prime_family {U : ℝ} (hU : 3 ≤ U) (s : Finset ℕ)
    (hs : ∀ n∈s, n.Prime ∧ 4*U^10≤(n:ℝ)) (a : ℕ→ℂ) :
    (∑ q∈Finset.Icc 1 ⌊U⌋₊, ∑ χ : {χ : DirichletCharacter ℂ q // χ.IsPrimitive},
      ∫ t in Set.Ioc (-U) U, ‖∑ n∈s, a n*χ.val n*(n:ℂ)^(-(t:ℂ)*Complex.I)‖^2) ≤
      100/log U * ∑ n∈s, (n:ℝ)*‖a n‖^2 := by
  let h := U⁻¹
  have hU0 : 0<U := by linarith
  have hh : 0<h := inv_pos.mpr hU0
  have hsmall : h≤1 := inv_le_one_of_one_le₀ (by linarith)
  have hlu : 0<log U := log_pos (by linarith)
  have hpow : U≤U^10 := by simpa using pow_le_pow_right₀ (by linarith : 1≤U) (show 1≤10 by decide)
  let Row := GreenAmplifier.Family ⌊U⌋₊
  let W (i : Row) := windows s (fun n ↦ a n*i.val n) h
  let R (n : ℕ) := (box h (log n)).indicator (fun _ : ℝ ↦ 6*(n:ℝ)*h*‖a n‖^2)
  have hi (n : ℕ) : Integrable (R n) := (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (by simp [box]))
  have Ws (u : ℝ) : log U * ∑ i : Row, ‖W i u‖^2 ≤ ∑ n∈s, R n u := by
    let M := ⌊exp (u-h/2)⌋₊
    let N := ⌊exp (u+h/2)⌋₊
    let A := s.filter (fun n : ℕ ↦ u∈box h (log n))
    have hM : M≤N := Nat.floor_mono (exp_le_exp.mpr (by linarith))
    have hsub : A⊆Finset.Ioc M N := by
      intro n hn
      obtain ⟨hn,hb⟩ := mem_filter.mp hn
      have hn0 : (0:ℝ)<n := by exact_mod_cast (hs n hn).1.pos
      exact mem_Ioc.mpr ⟨(Nat.floor_lt (exp_pos _).le).mpr ((lt_log_iff_exp_lt hn0).mp (by linarith [hb.2])),
        Nat.le_floor ((log_le_iff_le_exp hn0).mp (by linarith [hb.1]))⟩
    have prime (n : ℕ) (hn : n∈A) : n.Prime ∧ U<(n:ℝ) := by
      have hp := hs n (mem_filter.mp hn).1
      exact ⟨hp.1,by nlinarith [hp.2,pow_pos hU0 10]⟩
    have H := GreenAmplifier.prime_interval_sieve U (by linarith) M N hM A hsub prime a
    have coef (i : Row) : W i u = ∑ n∈A,a n*i.val n := by simp [W,windows,A,sum_filter,indicator_apply]
    simp_rw [coef]
    apply H.trans
    change _ ≤ ∑ n∈s, (box h (log n)).indicator (fun _ ↦ 6*(n:ℝ)*h*‖a n‖^2) u
    simp only [indicator_apply,←sum_filter,mul_sum]
    apply sum_le_sum; intro n hn
    obtain ⟨hn,hb⟩ := mem_filter.mp hn
    have hw : (N:ℝ)-M ≤ n*(2*h)+1 := by
      have hbase := Real.exp_le_exp.mpr (show u-h/2≤log n by linarith [hb.2])
      rw [exp_log (by exact_mod_cast (hs n hn).1.pos)] at hbase
      have he : exp h -1 ≤ 2*h := (le_abs_self _).trans (by simpa [abs_of_pos hh] using abs_exp_sub_one_le (x:=h) (by simpa [abs_of_pos hh] using hsmall))
      have hlen := mul_le_mul hbase he (sub_nonneg.mpr (one_le_exp hh.le)) (Nat.cast_nonneg n)
      rw [mul_sub_one,←exp_add,show u-h/2+h=u+h/2 by ring] at hlen
      dsimp only [M,N]; linarith [Nat.floor_le (exp_pos (u+h/2)).le,Nat.lt_floor_add_one (exp (u-h/2))]
    have had : 1+2*U^8≤n*h := by
      rw [show (n:ℝ)*h=n/U by rfl,le_div_iff₀ hU0]
      nlinarith only [hpow,(hs n hn).2,pow_le_pow_right₀ (by linarith : 1≤U) (by decide : 9≤10)]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  let P (i : Row) (t : ℝ) := ∑ n∈s, a n*i.val n*(n:ℂ)^(-(t:ℂ)*Complex.I)
  have offset (i : Row) : (3*h/4)^2*(∫ t in Set.Ioc (-U) U, ‖P i t‖^2) ≤ 2*π*(∫ u,‖W i u‖^2) := by
    have e (t : ℝ) : P i t = ∑ n∈s, a n*i.val n*wave t (log n) := by
      apply sum_congr rfl; intro n hn
      congr 1
      have hn0 := (hs n hn).1.pos
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn0.ne'),←Complex.ofReal_natCast,←Complex.ofReal_log (by positivity)]
      unfold wave; push_cast; congr 1; ring
    simp_rw [e]
    exact gallagher s _ hh (by dsimp [h]; simp [hU0.ne'])
  have hF := sum_le_sum (s:=univ (α:=Row)) (fun i _ ↦ offset i)
  rw [←mul_sum,←mul_sum] at hF
  have hI (i : Row) : Integrable (fun u ↦ ‖W i u‖^2) := (windows_lp s _ h 2).integrable_norm_pow (p:=2) (by decide)
  have Wint := integral_mono_of_nonneg (g:=fun u ↦ ∑ n∈s, R n u)
    (Filter.Eventually.of_forall (fun u ↦ mul_nonneg hlu.le (sum_nonneg fun _ _ ↦ sq_nonneg _)))
    (integrable_finsetSum _ fun n _ ↦ hi n) (Filter.Eventually.of_forall Ws)
  rw [integral_const_mul,integral_finsetSum _ (fun i _ ↦ hI i),integral_finsetSum _ (fun n _ ↦ hi n)] at Wint
  have hvol (n : ℕ) : ∫ u,R n u = 6*h^2*((n:ℝ)*‖a n‖^2) := by
    dsimp only [R,box]
    rw [integral_indicator_const _ measurableSet_Ico]
    simp only [volume_real_Ico_of_le (by linarith : log n-h/2≤log n+h/2),smul_eq_mul]
    ring
  simp_rw [hvol] at Wint
  rw [←mul_sum] at Wint
  let H (q : ℕ) := ∑ χ : {χ : DirichletCharacter ℂ q // χ.IsPrimitive},
    ∫ t in Set.Ioc (-U) U, ‖∑ n∈s, a n*χ.val n*(n:ℂ)^(-(t:ℂ)*Complex.I)‖^2
  have index : (∑ i : Row, ∫ t in Set.Ioc (-U) U, ‖P i t‖^2) = ∑ q∈Finset.Icc 1 ⌊U⌋₊, H q := by
    rw [←sum_coe_sort _ H]; exact Fintype.sum_sigma _
  change (∑ q∈_, H q) ≤ _
  rw [←index]
  rw [div_mul_eq_mul_div,le_div_iff₀ hlu]
  have H := mul_le_mul_of_nonneg_left hF hlu.le
  have H' := mul_le_mul_of_nonneg_left Wint (show 0≤2*π by positivity)
  have hS : 0≤∑ n∈s, (n:ℝ)*‖a n‖^2 := sum_nonneg fun _ _ => by positivity
  have hπ := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (mul_nonneg (sq_nonneg h) hS)
  apply le_of_mul_le_mul_left (a:=h^2) _ (sq_pos_of_pos hh)
  nlinarith only [H,H',hπ,mul_nonneg (sq_nonneg h) hS]
end GreenHybrid

namespace GreenHybrid
open Real ArithmeticFunction
theorem prime_weight_bound (s : Finset ℕ) {M : ℝ} (hM : 1≤Real.log M)
    (hs : ∀ n∈s, n.Prime ∧ (n:ℝ)≤M) :
    ∑ p∈s, (Real.log p)^2/p ≤ 36*(Real.log M)^2 := by
  let l := Real.log M
  have hl : 1≤l := hM
  have hl0 : 0<l := by linarith
  let c := 1+1/l
  have hc : 1<c := lt_add_of_pos_right _ (by positivity)
  have hc2 : c≤2 := by dsimp [c]; linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hl]
  obtain ⟨hA,hB⟩ := mangoldt_mass hc
  have htail := Summable.sum_le_tsum s (fun n _ ↦ mul_nonneg (vonMangoldt_nonneg (n:=n)) (rpow_nonneg (Nat.cast_nonneg n) (-c))) hA
  have hpoint (n : ℕ) (hn : n∈s) : (Real.log n)^2/n ≤ (3*l)*(Λ n*(n:ℝ)^(-c)) := by
    obtain ⟨hp,hnM⟩ := hs n hn
    have hn0 : (0:ℝ)<n := by exact_mod_cast hp.pos
    have hnL := log_le_log hn0 hnM
    have H : (n:ℝ)^(1/l)≤3 := by
      rw [rpow_def_of_pos hn0]
      have he := exp_le_exp.mpr (show Real.log n*(1/l)≤1 by rw [mul_one_div,div_le_one hl0]; exact hnL)
      linarith [exp_one_lt_d9]
    have hpow : (n:ℝ)^c=n*(n:ℝ)^(1/l) := by dsimp only [c]; rw [rpow_add hn0,rpow_one]
    rw [vonMangoldt_apply_prime hp,rpow_neg hn0.le,←div_eq_mul_inv,←mul_div_assoc,hpow,div_le_div_iff₀ hn0 (mul_pos hn0 (rpow_pos_of_pos hn0 _))]
    have hh := mul_le_mul hnL H (rpow_nonneg hn0.le _) (by linarith : 0≤l)
    nlinarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg (log_natCast_nonneg n) hn0.le)]
  calc _ ≤ ∑ n∈s,(3*l)*(Λ n*(n:ℝ)^(-c)) := sum_le_sum hpoint
       _ = (3*l)*∑ n∈s, Λ n*(n:ℝ)^(-c) := by rw [mul_sum]
       _ ≤ (3*l)*(c*6/(c-1)) := mul_le_mul_of_nonneg_left (htail.trans hB) (by positivity)
       _ ≤ _ := by rw [show c-1=1/l by dsimp [c]; ring,div_div_eq_mul_div,div_one]
                   change _ ≤ 36*l^2
                   nlinarith only [mul_le_mul_of_nonneg_right hc2 (sq_nonneg l)]
end GreenHybrid

namespace GreenPolynomialDetector
open Real GreenMean
open scoped Classical
section
variable {q : ℕ} (χ : DirichletCharacter ℂ q) (H r : ℝ)
theorem poly_cont (K k : ℕ) :
    Continuous (polynomial χ H r K k) := by
  unfold polynomial
  apply continuous_finsetSum
  intro p hp
  have h : (p:ℂ)≠0 := by exact_mod_cast (mem_filter.mp hp).2.ne_zero
  exact continuous_const.mul ((show Continuous (fun t:ℝ => -(t:ℂ)*Complex.I) by fun_prop).const_cpow (Or.inl h))
theorem energy_cont (K : ℕ) :
    Continuous (energy χ H r K) :=
  continuous_finsetSum _ fun k _=> (poly_cont χ H r K k).norm.pow 2
end
theorem sieve {U H r : ℝ} {K : ℕ} (hU : 3≤U) (hH : 1≤H) (hr : 0<r) (hK : 1≤K)
    (hn : 4*U^10≤exp ((K:ℝ)/(4*H)/r)) (hm : 1≤16*H*K/r) :
    (∑ q∈Icc 1 ⌊U⌋₊, ∑ χ : {χ : DirichletCharacter ℂ q // χ.IsPrimitive},
      ∫ t in (-U)..U, energy χ.val H r K t) ≤
      10800/log U*K*(16*H*K/r)^2 := by
  let N := exp ((K:ℝ)/(4*H)/r)
  let M := exp (16*H*K/r)
  let S := span H K r
  have hU0 : 0<U := by linarith
  have hlog : 0<log U := log_pos (by linarith)
  have hH0 : 0<H := by linarith
  have k0 := Nat.cast_nonneg (α:=ℝ) K
  have hp (p) (hs : p∈S) : p.Prime ∧ N<(p:ℝ) := ⟨(mem_filter.mp hs).2,(Nat.floor_lt (exp_pos _).le).mp (mem_Ioc.mp (mem_filter.mp hs).1).1⟩
  have E := GreenHybrid.prime_weight_bound S (M:=M) (by simpa [M] using hm) fun p hs =>
    ⟨(hp p hs).1, (Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hs).1).2).trans (Nat.floor_le (exp_pos _).le)⟩
  have sqsum : ∑ p∈S, (log p)^2/p ≤ 36*(16*H*K/r)^2 := by simpa [M] using E
  have oneK (k : ℕ) : (∑ q∈Icc 1 ⌊U⌋₊,∑ χ : {χ : DirichletCharacter ℂ q // χ.IsPrimitive},
      ∫ t in Set.Ioc (-U) U, ‖polynomial χ.val H r K k t‖^2) ≤
      3600/log U*(16*H*K/r)^2 := by
    apply (GreenHybrid.prime_family hU S (fun p hp' => ⟨(hp p hp').1,hn.trans (hp p hp').2.le⟩) (coeff H r K k)).trans
    have hterms : ∑ p∈S, (p:ℝ)*‖coeff H r K k p‖^2 ≤ ∑ p∈S,(log p)^2/p := by
      apply sum_le_sum; intro p hp'
      have hp0 : (0:ℝ)<p := by exact_mod_cast (hp p hp').1.pos
      calc _ ≤ (p:ℝ)*(log p/p)^2 := by gcongr; exact coeff_bound hH0.le hr.le K k p
           _ = _ := by field_simp
    apply (mul_le_mul_of_nonneg_left (hterms.trans sqsum) (by positivity : 0≤100/log U)).trans
    apply le_of_eq; ring
  have hC : 0≤3600/log U*(16*H*K/r)^2 := by positivity
  have intE {q : ℕ} (χ : DirichletCharacter ℂ q) : (∫ t in (-U)..U, energy χ H r K t) =
      ∑ k∈range (2*K+1), ∫ t in Set.Ioc (-U) U, ‖polynomial χ H r K k t‖^2 := by
    rw [intervalIntegral.integral_of_le (by linarith : -U≤U)]
    exact integral_finsetSum _ fun k _ => ((poly_cont χ H r K k).norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  simp_rw [intE]
  simp_rw [sum_comm (s:=univ) (t:=range (2*K+1))]
  rw [sum_comm (s:=Icc 1 ⌊U⌋₊) (t:=range (2*K+1))]
  apply (sum_le_sum fun k _ => oneK k).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  push_cast
  have k1 : 1≤(K:ℝ) := by exact_mod_cast hK
  calc _ ≤ (3*K:ℝ)*(3600/log U*(16*H*K/r)^2) := by gcongr; linarith
       _ = _ := by ring
end GreenPolynomialDetector

namespace GreenFamilyDetector
open Real GlobalTheory.Lin
open scoped Classical
def zeroWeight {q : ℕ} (χ : DirichletCharacter ℂ q) (σ T : ℝ) : ℝ :=
  if h : q = 0 then 0 else
    haveI : NeZero q := ⟨h⟩
    ∑ᶠ ρ ∈ zerosBox χ σ T, (ord χ ρ : ℝ)
def total (U σ T : ℝ) : ℝ :=
  ∑ q ∈ Icc 1 ⌊U⌋₊, ∑ χ : {χ : DirichletCharacter ℂ q // χ.IsPrimitive}, zeroWeight χ.val σ T
end GreenFamilyDetector

namespace GreenDisk
open Complex Set GlobalTheory.Lin
section
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
theorem rect_mem {z : ℂ} (t : ℝ)
    {a b : ℝ} (hr : a^2+b^2≤(27/16:ℝ)^2) (hx : |z.re-2|≤a) (hy : |z.im-t|≤b)
    (hr' : z.re<1) (hz' : χ.LFunction z=0) : z∈zerosDisc χ (2+t*I) (27/16) := by
  refine ⟨?_,.inr (fun e=>by simp [e] at hr'),hz'⟩
  have hn := Complex.sq_norm (z-(2+t*I))
  simp [normSq_apply] at hn
  have hx' := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hy' := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at hx' hy'
  nlinarith
theorem rect_count (t : ℝ)
    (S : Finset ℂ) {a b : ℝ} (hr : a^2+b^2≤(27/16:ℝ)^2)
    (hS : ∀ z∈S, |z.re-2|≤a ∧ |z.im-t|≤b ∧ z.re<1 ∧ χ.LFunction z=0) :
    (∑ z∈S,(ord χ z:ℝ))≤diskConstant*Real.log (q*(|t|+2)) := by
  obtain ⟨hf,h,_⟩ := detector_expansion χ 2 t 0 (by norm_num) le_rfl
  rw [finsum_mem_eq_finite_toFinset_sum _ hf] at h
  refine (sum_le_sum_of_subset_of_nonneg (s:=S) (t:=hf.toFinset) ?_ (by intros; positivity)).trans h
  intro z hz
  obtain ⟨hx,hy,hr',hz'⟩ := hS z hz
  exact hf.mem_toFinset.mpr (rect_mem χ t hr hx hy hr' hz')
theorem precise_count : ∃ C : ℝ, 0<C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ),
    2≤T → ∃ h : (zerosBox χ (1/2) T).Finite, ∑ w ∈ h.toFinset, (ord χ w:ℝ) ≤ C*T*Real.log (3*q*T) := by
  classical
  refine ⟨4*diskConstant, mul_pos (by norm_num) diskConstant_pos, ?_⟩
  intro q hq χ T hT
  let M : ℤ := ⌈T+1/2⌉
  let V := Finset.Icc (-M) M
  have hM : T+1/2 ≤ (M:ℝ) := Int.le_ceil _
  have hM' : (M:ℝ) < T+1/2+1 := Int.ceil_lt_add_one _
  have hM0 : 0 ≤ M := by exact_mod_cast (show 0 ≤ (M:ℝ) by linarith)
  have hcard : (V.card:ℝ) ≤ 4*T := by
    have hh : (V.card:ℤ) = M+1-(-M) := Int.card_Icc_of_le (-M) M (by omega)
    have hh' : (V.card:ℝ) = (M:ℝ)+1-(-(M:ℝ)) := by exact_mod_cast hh
    linarith
  let f := fun w : ℂ ↦ round w.im
  have hV (w : ℂ) (hw : w∈zerosBox χ (1/2) T) : f w∈V := by
    obtain ⟨_, _, hwi, _⟩ := hw
    have hround := abs_le.mp (abs_sub_round w.im)
    have hi := abs_le.mp hwi
    apply Finset.mem_Icc.mpr
    have hl : -(M:ℝ) ≤ (round w.im : ℝ) := by linarith [hi.1, hround.2]
    have hr : (round w.im : ℝ) ≤ (M:ℝ) := by linarith [hi.2, hround.1]
    exact ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩
  have hf := box_finite (T:=T) χ (by norm_num : 0<(1/2:ℝ))
  refine ⟨hf,?_⟩
  rw [← sum_fiberwise_of_maps_to (fun w hw => hV w (hf.mem_toFinset.mp hw))]
  have hbound (j : ℤ) (hj : j ∈ V) :
      ∑ w ∈ hf.toFinset with f w = j, (ord χ w : ℝ) ≤ diskConstant*Real.log (3*q*T) := by
    have hc := rect_count χ (j:ℝ) (hf.toFinset.filter (fun w => f w=j)) (a:=3/2) (b:=1/2) (by norm_num) (by
      intro w hw
      obtain ⟨hs,hj⟩ := mem_filter.mp hw
      obtain ⟨hl,hr,_,h0⟩ := hf.mem_toFinset.mp hs
      exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,hj ▸ abs_sub_round w.im,hr,h0⟩)
    apply hc.trans
    apply mul_le_mul_of_nonneg_left _ diskConstant_pos.le
    have hbj := Finset.mem_Icc.mp hj
    have hj' : |(j:ℝ)|≤M := abs_le.mpr ⟨by exact_mod_cast hbj.1, by exact_mod_cast hbj.2⟩
    apply Real.log_le_log (mul_pos (by exact_mod_cast NeZero.pos q) (by linarith [abs_nonneg (j:ℝ)]))
    calc _ ≤ (q:ℝ)*(3*T) := by gcongr; linarith
         _ = _ := by ring
  calc
    _ ≤ ∑ _ ∈ V, diskConstant*Real.log (3*q*T) := sum_le_sum hbound
    _ = V.card*(diskConstant*Real.log (3*q*T)) := by simp
    _ ≤ (4*T)*(diskConstant*Real.log (3*q*T)) := by
      have hq : 1≤(q:ℝ) := by exact_mod_cast NeZero.one_le
      apply mul_le_mul_of_nonneg_right hcard
      exact mul_nonneg diskConstant_pos.le (Real.log_nonneg (by nlinarith [mul_le_mul_of_nonneg_right hq (by linarith : 0≤T)]))
    _ = _ := by ring
theorem finite_box (T : ℝ)
    {σ : ℝ} (hσ : 1/2≤σ) : (zerosBox χ σ T).Finite := box_finite χ (by linarith)
end
end GreenDisk

namespace GreenPolynomialDetector
open Real GlobalTheory.Lin GreenFamilyDetector
open scoped Classical
theorem per_character : ∃ A H C₂ C₃ r₀ η : ℝ,
    1≤A ∧ 1≤H ∧ 0<C₂ ∧ 0<C₃ ∧ 0<r₀ ∧ 0<η ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T σ r L : ℝ) (K : ℕ),
      2≤T → 1-η≤σ → 2*(1-σ)≤r → 0<r → r≤r₀ → 1/L≤r →
      Real.log (q*(T+3))≤L → C₃*r*L≤K → 1≤K →
      ((1/A)^(2*K)/(2*A*r))^2*(2*(r/2))*(∑ᶠ ρ ∈ zerosBox χ σ T, (ord χ ρ : ℝ)) ≤
        C₂*(1+r*L)*∫ τ in (-(T+1))..(T+1), energy χ H r K τ := by
  obtain ⟨η,hη,H1⟩ := principal_height
  obtain ⟨C2,hC2,H2⟩ := GreenSharedDisk.few
  obtain ⟨A,H,C3,r0,hA,hH,hC3,hr0,H3⟩ := polynomial_lower
  refine ⟨A,H,C2,C3,min (1/2) r0,min η (1/2),hA,hH,hC2,hC3,by positivity,by positivity,?_⟩
  intro q _ χ T σ r L K hT hσ hσr hr hrr hL hqL hK3 hK0
  have hr2 : r ≤ 1/2 := hrr.trans (min_le_left _ _)
  have hσp : 0 < σ := by linarith [min_le_right η (1/2)]
  have hση : 1-η ≤ σ := by linarith [min_le_left η (1/2)]
  have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hL0 : 0 ≤ L := (log_nonneg (by nlinarith : 1 ≤ (q:ℝ)*(T+3))).trans hqL
  have hfin := GreenDisk.finite_box χ T (σ:=σ) (by linarith [min_le_right η (1/2)])
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine count_le _ _ _ _ _ _ _ (by positivity) (by linarith) (by positivity) (by positivity)
    (fun ρ hρ => ?_) ?_ (fun τ => ?_) (fun ρ hρ τ hτ => ?_)
  · have := (hfin.mem_toFinset.1 hρ).2.2.1
    linarith
  · exact (energy_cont χ H r K).intervalIntegrable _ _
  · exact sum_nonneg fun _ _=>sq_nonneg _
  · obtain ⟨z1, z2, z3, z4⟩ := hfin.mem_toFinset.1 hρ
    have t1 := abs_sub_abs_le_abs_sub τ ρ.im
    have t2 := abs_sub_abs_le_abs_sub ρ.im τ
    rw [abs_sub_comm] at t2
    have hc : χ ≠ 1 ∨ 2 ≤ |τ| := by
      by_cases h : χ = 1
      · subst h
        have := H1 q ρ (hση.trans z1) z2 z4
        right; linarith
      · exact Or.inl h
    have hlog : Real.log (q * (|τ| + 2)) ≤ L :=
      (log_le_log (by positivity) (by gcongr ?_ * ?_; linarith)).trans hqL
    refine ⟨H3 q χ τ r L K ρ hc hlog hr hL (hrr.trans (min_le_right _ _)) hK3 hK0 z4
      (near z1 z2 hσr hτ), ?_⟩
    obtain ⟨f1, f2⟩ := H2 q χ τ r hc hr hr2
    rw [finsum_mem_eq_finite_toFinset_sum _ f1] at f2
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Nat.cast_nonneg _)
      (f2.trans (by gcongr))
    intro z hz
    obtain ⟨y0, y5⟩ := mem_filter.1 hz
    obtain ⟨y1, y2, -, y4⟩ := hfin.mem_toFinset.1 y0
    refine f1.mem_toFinset.2 ⟨near y1 y2 hσr y5, Or.inr ?_, y4⟩
    rintro rfl
    simp at y2
theorem family_param :
    ∃ a b C D C₃ r₀ K₀ η : ℝ,
    0 < a ∧ a < b ∧ 0 < C ∧ 0 < D ∧ 0 < C₃ ∧ 0 < r₀ ∧ 0 < η ∧
    ∀ (U σ r : ℝ) (K : ℕ), 3 ≤ U → 1-η ≤ σ → 2*(1-σ) ≤ r → 0 < r → r ≤ r₀ →
      1/(4*log U) ≤ r → C₃*r*(4*log U) ≤ K → K₀ ≤ K →
      4*U^10 ≤ exp (a*K/r) → 1 ≤ b*K/r →
      total U σ (U-1) ≤ D * exp (C*K) * (K:ℝ)^3 := by
  obtain ⟨A,H,C₂,C₃,r₀,η,hA,hH,hC₂,hC₃,hr₀,hη,hper⟩ := per_character
  have hA0 : 0<A := by linarith
  have hH0 : 0<H := by linarith
  let a := 1/(4*H)
  let b := 16*H
  let C := 4*log A+1
  have ha : 0<a := by dsimp [a]; positivity
  have hb : 0<b := by dsimp [b]; positivity
  have hab : a<b := by dsimp [a,b]; rw [div_lt_iff₀ (by positivity)]; nlinarith [sq_nonneg (H-1)]
  have hC : 0<C := by dsimp [C]; linarith [log_nonneg hA]
  refine ⟨a,b,C,345600*A^2*C₂*b^2,C₃,r₀,1,η,ha,hab,hC,by positivity,hC₃,hr₀,hη,?_⟩
  intro U σ r K hU hσ hσr hr hrr hrL hKC hK₀ hN hM
  have hK : 1≤K := by exact_mod_cast hK₀
  have hu : 0<U := by linarith
  have hl : 0<log U := log_pos (by linarith)
  have hL : 0<4*log U := by positivity
  have hrlog : 1≤r*(4*log U) := (div_le_iff₀ hL).mp hrL
  let V (q : ℕ) (χ : DirichletCharacter ℂ q) := ∫ t in (-U)..U, energy χ H r K t
  let v := ((1/A)^(2*K)/(2*A*r))^2*(2*(r/2))
  let w := C₂*(1+r*(4*log U))
  have hw : 0≤w := by dsimp [w]; positivity
  have hchar (q : ℕ) (hq : q ∈ Icc 1 ⌊U⌋₊) (χ : DirichletCharacter ℂ q) :
      v * zeroWeight χ σ (U-1) ≤ w * V q χ := by
    have hq0 := (mem_Icc.mp hq).1
    haveI : NeZero q := ⟨by omega⟩
    have hq' := (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans (Nat.floor_le hu.le)
    have hlog : log (q*((U-1)+3)) ≤ 4*log U := by
      have hp : 4*log U = log (U^4) := by rw [log_pow]; norm_num
      rw [hp]
      have hqR : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
      apply log_le_log (mul_pos hqR (by linarith))
      have h₂ : U + 2 ≤ U^3 := by nlinarith [sq_nonneg U,mul_nonneg (by linarith : 0 ≤ U-1) (sq_nonneg U)]
      calc _ = (q:ℝ)*(U+2) := by ring
           _ ≤ U*(U+2) := mul_le_mul_of_nonneg_right hq' (by linarith)
           _ ≤ U*U^3 := by gcongr
           _ = _ := by ring
    have hχ := hper q χ (U-1) σ r (4*log U) K (by linarith) hσ hσr hr hrr hrL hlog hKC hK
    simpa [v,w,V,zeroWeight,NeZero.ne q] using hχ
  have bound : v * total U σ (U-1) ≤ w * (∑ q ∈ Icc 1 ⌊U⌋₊,
      ∑ χ : {χ : DirichletCharacter ℂ q // χ.IsPrimitive}, V q χ.val) := by
    simp only [total,mul_sum]
    exact sum_le_sum fun q hq => sum_le_sum fun χ _ => hchar q hq χ.val
  have hn' : 4*U^10≤exp ((K:ℝ)/(4*H)/r) := by simpa only [a,one_div_mul_eq_div,mul_comm (4*H)⁻¹ (K:ℝ)] using hN
  have hh := sieve hU hH hr hK hn' hM
  have small : 1+r*(4*log U) ≤ 8*(r*log U) := by linarith
  have hv : 0<v := by dsimp [v]; positivity
  apply (mul_le_mul_iff_right₀ hv).mp
  apply (bound.trans (mul_le_mul_of_nonneg_left hh hw)).trans
  have hc : A^(4*K) ≤ exp (C*K) := by
    calc _ = exp (((4*K:ℕ):ℝ)*log A) := by rw [exp_nat_mul,exp_log hA0]
         _ ≤ _ := by apply exp_le_exp.mpr; dsimp [C]; push_cast; nlinarith [Nat.cast_nonneg (α:=ℝ) K]
  have inv : ((1/A)^(2*K))^2 * A^(4*K) = 1 := by
    rw [div_pow,one_pow,div_pow,one_pow,←pow_mul,show 2*K*2=4*K by omega]; field_simp
  dsimp only [w]
  calc C₂*(1+r*(4*log U)) * (10800/log U*K*(16*H*K/r)^2)
      ≤ C₂*(8*(r*log U)) * (10800/log U*K*(16*H*K/r)^2) := by gcongr
    _ = v*(345600*A^2*C₂*b^2*A^(4*K)*(K:ℝ)^3) := by
        calc _ = (86400*C₂*b^2*K^3/r)*1 := by dsimp [b]; field_simp; ring
             _ = _ := by rw [←inv]; dsimp [v]; field_simp; ring
    _ ≤ _ := by gcongr
end GreenPolynomialDetector

namespace GreenFamilyDetector
open Real
open scoped Classical Topology
theorem growing_box :
    ∃ A C η : ℝ, 0 < A ∧ 0 < C ∧ 0 < η ∧ η ≤ 1 ∧
      ∀ᶠ U : ℝ in atTop, ∀ σ : ℝ, 1-η ≤ σ → σ ≤ 1 →
        total U σ (U-1) ≤ C * U^(A*(1-σ)) := by
  obtain ⟨a,b,C,D,C₃,r₀,K₀,η,ha,hab,hC,hD,hC₃,hr₀,hη,H⟩ := GreenPolynomialDetector.family_param
  let E := C₃+|K₀|+4/a+1
  let B := C*(E+1)+3
  have habs := abs_nonneg K₀
  have hdiv : 0 < 4/a := by positivity
  have hE : 0 < E := by dsimp [E]; linarith
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨8*B,D*(E+1)^3*exp B,min 1 (min η (r₀/2)),by positivity,by positivity,
    by positivity,min_le_left _ _,?_⟩
  filter_upwards [eventually_ge_atTop (max 4000 (exp (1/r₀)))] with U hU σ hσ hσ1
  have hu : 4000 ≤ U := (le_max_left _ _).trans hU
  have hU0 : 0 < U := by linarith
  have hU1 : 1 ≤ U := by linarith
  have hlog := log_le_log (exp_pos _) ((le_max_right _ _).trans hU)
  rw [log_exp] at hlog
  have hlog0 : 0 < log U := log_pos (by linarith)
  let L := 4*log U
  have hl : 0 < L := by dsimp [L]; positivity
  let r := max (2*(1-σ)) (1/L)
  have h₁ : 2*(1-σ) ≤ r := le_max_left _ _
  have h₂ : 1/L ≤ r := le_max_right _ _
  have hr : 0 < r := lt_of_lt_of_le (by positivity) h₂
  have hmin := (min_le_right 1 (min η (r₀/2))).trans (min_le_right _ _)
  have hηmin := (min_le_right 1 (min η (r₀/2))).trans (min_le_left _ _)
  have hrr : r ≤ r₀ := by
    apply max_le (by linarith)
    rw [div_le_comm₀ hl hr₀]
    dsimp [L]; linarith
  let x := r*L
  have hx : 1 ≤ x := (div_le_iff₀ hl).mp h₂
  have hx0 : 0 < x := by linarith
  have hxU : x ≤ 1+8*(1-σ)*log U := by
    rcases max_choice (2*(1-σ)) (1/L) with H | H
    · dsimp [x,r]; rw [H]; dsimp [L]; linarith
    · dsimp [x,r]; rw [H,one_div_mul_cancel hl.ne']
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1-σ) hlog0.le]
  let K := ⌈E*x⌉₊
  have hk : E*x ≤ K := Nat.le_ceil _
  have hk' : (K:ℝ) ≤ (E+1)*x := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ E*x)
    dsimp [K]; nlinarith
  have hk₀ : K₀ ≤ K := by
    have he₀ : K₀ ≤ E := by dsimp [E]; linarith [le_abs_self K₀]
    exact he₀.trans ((le_mul_of_one_le_right hE.le hx).trans hk)
  have hCK : C₃*r*L ≤ K := by
    calc _ = C₃*x := by dsimp [x]; ring
         _ ≤ E*x := by gcongr; dsimp [E]; linarith
         _ ≤ _ := hk
  have hnt : 12*log U ≤ a*K/r := by
    apply (le_div_iff₀ hr).mpr
    have hh : (4/a)*x ≤ K := (mul_le_mul_of_nonneg_right
      (show 4/a ≤ E by dsimp [E]; linarith) hx0.le).trans hk
    have hhh := mul_le_mul_of_nonneg_left hh ha.le
    have eqn : a*((4/a)*x) = 16*log U*r := by dsimp [x,L]; field_simp; ring
    rw [eqn] at hhh
    nlinarith [mul_nonneg hlog0.le hr.le]
  have hn : 4*U^10 ≤ exp (a*K/r) := by
    calc _ ≤ U^2*U^10 := by gcongr; nlinarith
         _ = exp (12*log U) := by rw [show (12:ℝ)=(12:ℕ) by norm_num,exp_nat_mul,exp_log hU0]; ring
         _ ≤ _ := exp_le_exp.mpr hnt
  have hm : 1 ≤ b*K/r := by
    have e1 : a*K/r ≤ b*K/r := by gcongr
    have hh : 1 ≤ log U := by
      have hh := log_le_log (by norm_num : (0:ℝ) < 4) (by linarith : (4:ℝ) ≤ U)
      have h4 : log (4:ℝ) = 2*log 2 := by rw [show (4:ℝ) = 2^2 by norm_num,log_pow]; norm_num
      rw [h4] at hh
      linarith [log_two_gt_d9]
    linarith
  have z := H U σ r K (by linarith) (by linarith) h₁ hr hrr h₂ hCK hk₀ hn hm
  apply z.trans
  have hh : x ≤ exp x := by linarith [add_one_le_exp x]
  calc D*exp (C*K)*(K:ℝ)^3 ≤ D*exp (C*((E+1)*x))*((E+1)*exp x)^3 := by
           gcongr
           exact hk'.trans (by gcongr)
       _ = D*(E+1)^3*exp (B*x) := by
           rw [show B*x = C*((E+1)*x)+x+x+x by dsimp [B]; ring]
           simp only [Real.exp_add]; ring
       _ ≤ D*(E+1)^3*exp (B*(1+8*(1-σ)*log U)) := by gcongr
       _ = _ := by
           rw [rpow_def_of_pos hU0,← mul_assoc, mul_assoc _ (Real.exp B),← Real.exp_add]
           congr 2; ring
theorem grand_log_free :
    ∃ A C η : ℝ, 0 < A ∧ 0 < C ∧ 0 < η ∧
      ∀ᶠ T : ℝ in atTop, ∀ σ : ℝ, 1-η ≤ σ → σ ≤ 1 →
        total T σ T ≤ C * T^(A*(1-σ)) := by
  obtain ⟨A,C,η,hA,hC,hη,hη1,H⟩ := growing_box
  refine ⟨A,C*2^A,η,hA,by positivity,hη,?_⟩
  have ht : Tendsto (fun T : ℝ => T+1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  filter_upwards [ht.eventually H,eventually_ge_atTop (1:ℝ)] with T hT hT1 σ hσ hσ1
  have h := hT σ hσ hσ1
  rw [add_sub_cancel_right] at h
  have hinj : total T σ T ≤ total (T+1) σ T := by
    apply sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.floor_mono (by linarith)))
    intro q _ _
    apply sum_nonneg
    intro χ _
    dsimp [zeroWeight]
    split_ifs
    · rfl
    · exact finsum_nonneg fun z => finsum_nonneg fun _ => Nat.cast_nonneg _
  have hs : 0 ≤ A*(1-σ) := by positivity
  calc _ ≤ _ := hinj.trans h
       _ ≤ C*(2*T)^(A*(1-σ)) := by gcongr <;> linarith
       _ ≤ _ := by
           rw [mul_rpow (by norm_num) (by linarith)]
           have : (2:ℝ)^(A*(1-σ)) ≤ 2^A := by
             apply rpow_le_rpow_of_exponent_le (by norm_num)
             nlinarith [mul_nonneg hA.le (by linarith : 0 ≤ σ)]
           rw [← mul_assoc]; gcongr
end GreenFamilyDetector

namespace GreenDensity
open Real
theorem weighted_zero_mass {A C lam c ε : ℝ} (hC : 0 < C) (hlam : 0 < lam)
    (hc : 0 < c) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ {ι : Type*} (s : Finset ι) (m : ι → ℕ) (v : ι → ℝ) (y : ℝ), 0 < y →
      (∀ t, (∑ i ∈ s.filter (fun i => v i ≤ t), (m i:ℝ)) ≤ C * exp (A*t)) →
      (∀ i ∈ s, lam ≤ v i ∧ c * log (c/y) ≤ v i) →
      (∑ i ∈ s, m i * exp (-B*v i)) ≤ ε*y := by
  classical
  let K := |A|+1
  let D := max 0 (log (C*K/(ε*c))/lam)
  have hK : 0<K := by dsimp [K]; positivity
  have hD : 0≤D := le_max_left .. 
  have hDL : log (C*K/(ε*c))≤D*lam := (div_le_iff₀ hlam).mp (le_max_right ..)
  refine ⟨K+(1/c+D),?_⟩
  intro ι s m v y hy hn hv
  have V := layer s (fun i ↦ (m i:ℝ)) v (a:=0) (fun t ↦ exp (-K*t)) (fun t ↦ C*exp (-t))
    (fun i hi ↦ hlam.le.trans (hv i hi).1) (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hK) _)
    ((integrableOn_exp_neg_Ioi _).const_mul C) (by
      intro t ht
      have sub : s.filter (fun i ↦ v i<t) ⊆ s.filter (fun i ↦ v i≤t) :=
        fun i hi ↦ mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.le⟩
      apply (mul_le_mul_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ ↦ by positivity)).trans (hn t)) (exp_pos _).le).trans
      rw [mul_assoc,←exp_add]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
        dsimp [K]; nlinarith [mul_le_mul_of_nonneg_right (le_abs_self A) ht.le])) hC.le)
  simp_rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hK),neg_div_neg_eq,←mul_div_assoc,←sum_div] at V
  rw [integral_const_mul,integral_exp_neg_Ioi_zero,mul_one] at V
  have total := (div_le_iff₀ hK).mp V
  have point (i) (hi : i∈s) : exp (-(K+(1/c+D))*v i) ≤ exp (-K*v i)/(C*K/(ε*y)) := by
    rw [show -(K+(1/c+D))*v i= -K*v i-(1/c+D)*v i by ring,exp_sub]
    apply div_le_div_of_nonneg_left (exp_pos _).le (by positivity)
    apply (log_le_iff_le_exp (by positivity)).mp
    rw [show C*K/(ε*y)=(c/y)*(C*K/(ε*c)) by field_simp, log_mul (by positivity : c/y≠0) (by positivity : C*K/(ε*c)≠0)]
    have hm := (le_div_iff₀ hc).mpr (by simpa [mul_comm] using (hv i hi).2)
    rw [add_mul,one_div_mul_eq_div]
    exact add_le_add hm (hDL.trans (mul_le_mul_of_nonneg_left (hv i hi).1 hD))
  calc _ ≤ ∑ i∈s, (m i:ℝ)* (exp (-K*v i)/(C*K/(ε*y))) :=
        sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (point i hi) (Nat.cast_nonneg _)
       _ ≤ _ := by simp_rw [←mul_div_assoc,←sum_div]; rw [div_le_iff₀ (by positivity),show ε*y*(C*K/(ε*y))=C*K by field_simp]; exact total
end GreenDensity

namespace GreenFamilyDetector
open Real GlobalTheory.Lin
open scoped Classical
abbrev ZeroLabel := Σ q : ℕ, Σ _ : {χ : DirichletCharacter ℂ q // χ.IsPrimitive}, ℂ
private def roots {q : ℕ} (χ : DirichletCharacter ℂ q) (σ T : ℝ) (hσ : 0 < σ) : Finset ℂ :=
  if h : q=0 then ∅ else
    have : NeZero q := ⟨h⟩
    (finite_zerosBox χ T hσ).toFinset
def zeroLabels (Q σ T : ℝ) (hσ : 0 < σ) : Finset ZeroLabel :=
  (Icc 1 ⌊Q⌋₊).sigma (fun q => univ.sigma (fun χ : {χ : DirichletCharacter ℂ q // χ.IsPrimitive} =>
    roots χ.val σ T hσ))
def multiplicity (a : ZeroLabel) : ℕ :=
  if h : a.1=0 then 0 else
    have : NeZero a.1 := ⟨h⟩
    ord a.2.1.val a.2.2
def realPart (a : ZeroLabel) : ℝ := a.2.2.re
theorem total_as_sum (Q σ T : ℝ) (hσ : 0 < σ) :
    total Q σ T = ∑ a ∈ zeroLabels Q σ T hσ, (multiplicity a:ℝ) := by
  simp only [total, zeroLabels, sum_sigma]
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro χ _
  have hn : q ≠ 0 := by have := (mem_Icc.mp hq).1; omega
  have : NeZero q := ⟨hn⟩
  simp only [zeroWeight, roots, multiplicity, dif_neg hn]
  exact finsum_mem_eq_finite_toFinset_sum _ (finite_zerosBox χ.val T hσ)
theorem label_filter {Q σ s T : ℝ} (hσ : 0 < σ) (hs : σ ≤ s) :
    (zeroLabels Q σ T hσ).filter (fun a => s ≤ realPart a) = zeroLabels Q s T (hσ.trans_le hs) := by
  apply ext
  rintro ⟨q,χ,ρ⟩
  rw [mem_filter]
  by_cases hq : q=0
  · simp [zeroLabels,roots,hq]
  have : NeZero q := ⟨hq⟩
  simp only [zeroLabels, mem_sigma, mem_univ, true_and, roots, dif_neg hq,
    Set.Finite.mem_toFinset, zerosBox, Set.mem_ofPred_eq, realPart]
  constructor
  · rintro ⟨⟨hq,_,hr⟩,hsr⟩
    exact ⟨hq,hsr,hr⟩
  · rintro ⟨hq,hsr,hr⟩
    exact ⟨⟨hq,hs.trans hsr,hr⟩,hsr⟩
theorem label_range {Q σ T : ℝ} {hσ : 0 < σ} {a : ZeroLabel} (ha : a ∈ zeroLabels Q σ T hσ) :
    σ ≤ realPart a ∧ realPart a < 1 := by
  obtain ⟨q,χ,ρ⟩ := a
  have hn : 1 ≤ q := (mem_Icc.mp (mem_sigma.mp ha).1).1
  have hq : q ≠ 0 := by omega
  have : NeZero q := ⟨hq⟩
  have h := (mem_sigma.mp (mem_sigma.mp ha).2).2
  simp only [roots,dif_neg hq,Set.Finite.mem_toFinset] at h
  exact ⟨h.1,h.2.1⟩
theorem labels_mono {T U σ : ℝ} (h : U≤T) (hσ : 0<σ) :
    zeroLabels U σ U hσ ⊆ zeroLabels T σ T hσ := by
  rintro ⟨q,χ,ρ⟩ ha
  have hq : 1≤q ∧ q≤⌊U⌋₊ := mem_Icc.mp (mem_sigma.mp ha).1
  have hn : q≠0 := by omega
  let : NeZero q := ⟨hn⟩
  simp only [zeroLabels,mem_sigma,mem_univ,true_and,roots,dif_neg hn,Set.Finite.mem_toFinset,
    zerosBox,Set.mem_ofPred_eq] at ha ⊢
  exact ⟨mem_Icc.mpr ⟨hq.1,hq.2.trans (Nat.floor_le_floor h)⟩,ha.2.1,ha.2.2.1,
    ha.2.2.2.1.trans h,ha.2.2.2.2⟩
section
variable {T σ : ℝ} {hσ : 0 < σ} {a : ZeroLabel}
include T σ hσ a
theorem label_level (ha : a ∈ zeroLabels T σ T hσ) :
    1 ≤ a.1 ∧ a.1 ≤ ⌊T⌋₊ := mem_Icc.mp (mem_sigma.mp ha).1
theorem label_zero [NeZero a.1]
    (ha : a ∈ zeroLabels T σ T hσ) :
    |a.2.2.im| ≤ T ∧ LFunction a.2.1.val a.2.2 = 0 := by
  have h := (mem_sigma.mp (mem_sigma.mp ha).2).2
  simp only [roots,dif_neg (NeZero.ne a.1),Set.Finite.mem_toFinset] at h
  exact h.2.2
end
def defect (T : ℝ) (a : ZeroLabel) := (1-realPart a)*log T
theorem count_defects {T σ A C : ℝ} (hT : 1 < T) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hn : ∀ s, σ ≤ s → s ≤ 1 → total T s T ≤ C*T^(A*(1-s)))
    (S : Finset ZeroLabel) (hS : S ⊆ zeroLabels T σ T hσ) (t : ℝ) :
    ∑ a ∈ S.filter (fun a => defect T a ≤ t), (multiplicity a:ℝ) ≤ C*exp (A*t) := by
  have hL := log_pos hT
  by_cases ht : 0 ≤ t
  · let s := max σ (1-t/log T)
    have hs : σ ≤ s := le_max_left .. 
    have hs1 : s ≤ 1 := max_le hσ1 (sub_le_self _ (div_nonneg ht hL.le))
    have subset : S.filter (fun a => defect T a ≤ t) ⊆ zeroLabels T s T (hσ.trans_le hs) := by
      rw [← label_filter hσ hs]
      intro a ha
      obtain ⟨hm,hv⟩ := mem_filter.mp ha
      refine mem_filter.mpr ⟨hS hm, max_le (label_range (hS hm)).1 ?_⟩
      have he := (le_div_iff₀ hL).mpr hv
      linarith
    apply (sum_le_sum_of_subset_of_nonneg subset (fun a _ _ => Nat.cast_nonneg _)).trans
    rw [← total_as_sum]
    apply (hn s hs hs1).trans
    rw [rpow_def_of_pos (by linarith : 0 < T)]
    apply mul_le_mul_of_nonneg_left _ hC
    apply exp_le_exp.mpr
    have he : (1-s)*log T ≤ t := by
      apply (le_div_iff₀ hL).mp
      have : 1-t/log T ≤ s := le_max_right .. 
      linarith
    nlinarith [mul_le_mul_of_nonneg_left he hA]
  · have he : S.filter (fun a => defect T a ≤ t) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨hm,hv⟩ := mem_filter.mp ha
      exact ht ((mul_pos (sub_pos.mpr (label_range (hS hm)).2) hL).le.trans hv)
    rw [he,sum_empty]
    positivity
theorem spectral_mass {lam c ε : ℝ} (hlam : 0 < lam) (hc : 0 < c) (hε : 0 < ε) :
    ∃ σ B : ℝ, ∃ hσ : 0 < σ, 1/2 ≤ σ ∧ σ < 1 ∧
      ∀ᶠ T : ℝ in atTop, ∀ S ⊆ zeroLabels T σ T hσ, ∀ y : ℝ, 0 < y →
      (∀ a ∈ S, lam ≤ defect T a ∧ c * log (c/y) ≤ defect T a) →
      ∑ a ∈ S, (multiplicity a:ℝ)*exp (-B * defect T a) ≤ ε*y := by
  obtain ⟨A,C,η,hA,hC,hη,H⟩ := grand_log_free
  let σ := max (1/2:ℝ) (1-η)
  have hσ : 0 < σ := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_left ..)
  have hσ1 : σ < 1 := max_lt (by norm_num) (by linarith)
  obtain ⟨B,hB⟩ := GreenDensity.weighted_zero_mass (A:=A) hC hlam hc hε
  refine ⟨σ,B,hσ,le_max_left ..,hσ1,?_⟩
  filter_upwards [H, eventually_gt_atTop (1:ℝ)] with T hT hT1
  intro S hS y hy hrep
  exact hB S multiplicity (defect T) y hy (count_defects hT1 hσ hσ1.le hA.le hC.le
    (fun s hs => hT s ((le_max_right ..).trans hs)) S hS) hrep
end GreenFamilyDetector

namespace GreenProjectedInverse
open Set Complex GreenFamilyDetector
theorem root_phase (z : ℂ) {x : ℝ} (hx : 0 < x) :
    (decay (1-z.re) x:ℂ)*GreenMellin.oscillation z.im 0 x = (x:ℂ)^(z-1) := by
  rw [decay,Real.rpow_def_of_pos hx,ofReal_exp,GreenMellin.oscillation,←Complex.exp_add,
    cpow_def_of_ne_zero (by exact_mod_cast hx.ne'),←ofReal_log hx.le]
  congr 1
  conv_rhs => rw [←re_add_im z]
  push_cast
  ring
def lifted {M : ℕ} (a : ZeroLabel) (hd : a.1∣M) : DirichletCharacter ℂ M :=
  changeLevel hd a.2.1.val
def rootWeight (T : ℝ) (a : ZeroLabel) : ℂ := (multiplicity a:ℂ)*GreenRamp.zeroMultiplier T a.2.2
section
variable (T : ℝ) {M : ℕ} {X : ℝ}
section
variable (hX : 1<X) (a : ZeroLabel) (hd : a.1∣M) (ha : realPart a ≤ 1)
include hX a hd ha
def rootAtom :
    ℂ × Atom M X :=
  (-rootWeight T a*(decay (1-realPart a) X:ℂ),
   ⟨(lifted a hd)⁻¹,a.2.2.im,zeroEnvelope hX (sub_nonneg.mpr ha)⟩)
theorem root_mass :
    ‖(rootAtom T hX a hd ha).1‖ = ‖rootWeight T a‖*decay (1-realPart a) X := by
  have hp : 0 < decay (1-realPart a) X := Real.rpow_pos_of_pos (zero_lt_one.trans hX) _
  simp [rootAtom,norm_mul,Real.norm_of_nonneg hp.le]
theorem root_value
    {x : ℝ} (hx : 0<x) (u : (ZMod M)ˣ) :
    (rootAtom T hX a hd ha).1 * Atom.value x u (rootAtom T hX a hd ha).2 =
      -rootWeight T a*(lifted a hd) ((u:ZMod M)⁻¹)*(x:ℂ)^(a.2.2-1) := by
  have hp : (decay (1-realPart a) X:ℂ) ≠ 0 := by exact_mod_cast (Real.rpow_pos_of_pos (zero_lt_one.trans hX) (-(1-realPart a))).ne'
  rw [←root_phase _ hx]
  simp only [rootAtom,Atom.value,zeroEnvelope_val hX _ hx,Complex.ofReal_div,GreenFamilyDetector.realPart,MulChar.inv_apply,Ring.inverse_unit,ZMod.inv_coe_unit]
  change (decay (1-a.2.2.re) X:ℂ) ≠ 0 at hp
  field_simp
end
section
variable (hX : 1<X) (S : Finset ZeroLabel) (hd : ∀ a∈S, a.1∣M) (hr : ∀ a∈S, realPart a ≤ 1)
include hX S hd hr
def rootSeries : Series (Atom M X) :=
  S.attach.toList.map fun (a : ↥S) => rootAtom T hX a.val (hd a a.property) (hr a a.property)
theorem rootSeries_mass :
    mass (rootSeries T hX S hd hr) = ∑ a∈S,‖rootWeight T a‖*decay (1-realPart a) X := by
  simp only [mass,rootSeries,List.map_map,Function.comp_def,sum_map_toList,root_mass]
  exact sum_attach S (fun a => ‖rootWeight T a‖*decay (1-realPart a) X)
theorem rootSeries_value {x : ℝ} (hx : 0<x) (u : (ZMod M)ˣ) :
    eval (Atom.value x u) (rootSeries T hX S hd hr) = ∑ a∈S.attach,
      -rootWeight T a.val*(lifted a.val (hd a a.property)) ((u:ZMod M)⁻¹)*(x:ℂ)^(a.val.2.2-1) := by
  simp only [eval,rootSeries,List.map_map,Function.comp_def,sum_map_toList,root_value _ _ _ _ _ hx]
end
end
theorem rootSeries_budget {M : ℕ} {X T B : ℝ} (hX : 1<X) (hT : 0<T) (hx : T^B ≤ X)
    (S : Finset ZeroLabel) (hd : ∀ a∈S, a.1∣M) (hr : ∀ a∈S, realPart a ≤ 1) (hl : ∀ a∈S, 0≤realPart a) :
    mass (rootSeries T hX S hd hr) ≤ ∑ a∈S,(multiplicity a:ℝ)*Real.exp (-B * defect T a) := by
  rw [rootSeries_mass]
  apply sum_le_sum; intro a ha
  apply mul_le_mul ?_ ?_ (Real.rpow_nonneg (zero_lt_one.trans hX).le _) (Nat.cast_nonneg _)
  · simpa [rootWeight,norm_mul] using mul_le_mul_of_nonneg_left
      (GreenRamp.zeroMultiplier_norm (T:=T) (hl a ha)) (Nat.cast_nonneg (α:=ℝ) (multiplicity a))
  calc decay (1-realPart a) X ≤ (T^B)^(-(1-realPart a)) :=
         Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hT B) hx (by linarith [hr a ha])
       _ = _ := by rw [←Real.rpow_mul hT.le,Real.rpow_def_of_pos hT]; unfold defect; congr 1; ring
end GreenProjectedInverse

namespace GreenContourHeight
open Set Complex
open scoped Classical
theorem gap (S : Finset ℝ) (T : ℝ) : ∃ t ∈ Set.Icc T (T+1),
    ∀ x ∈ S, 1/(2*((S.card:ℝ)+1)) ≤ |x-t| := by
  let d := 1/(2*((S.card:ℝ)+1))
  by_contra! bad
  have cover : Set.Icc T (T+1) ⊆ ⋃ x ∈ S, ball x d := by
    intro y hy
    obtain ⟨x,hx,h⟩ := bad y hy
    exact Set.mem_iUnion₂.mpr ⟨x,hx, by simpa [d,mem_ball,Real.dist_eq,abs_sub_comm] using h⟩
  have h := (measure_mono (μ:=volume) cover).trans (measure_biUnion_finset_le S _)
  simp only [Real.volume_Icc,add_sub_cancel_left,ENNReal.ofReal_one,Real.volume_ball,sum_const,nsmul_eq_mul] at h
  have htr := ENNReal.toReal_mono (by finiteness) h
  have hd : 0 ≤ 2*d := by dsimp [d]; positivity
  simp only [ENNReal.toReal_one,ENNReal.toReal_mul,ENNReal.toReal_natCast, ENNReal.toReal_ofReal hd] at htr
  dsimp [d] at htr
  field_simp at htr
  linarith
end GreenContourHeight

namespace GreenRamp
open GreenDisk Set Complex GlobalTheory.Lin
open scoped Classical
theorem separated {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) {W : ℝ} (hW : 0≤W)
    (h1 : s≠1) (hs : dist s (2+s.im*I)≤3/2)
    (hsep : ∀ w : ℂ, w≠1 → LFunction χ w=0 → 1≤W*‖s-w‖) :
    LFunction χ s≠0 ∧ ‖logDeriv (LFunction χ) s‖ ≤
      (1+W)*(diskConstant*Real.log (q*(|s.im|+2)))+‖(s-1)⁻¹‖ := by
  have hz : LFunction χ s≠0 := fun hz => by have hh := hsep s h1 hz; norm_num at hh
  refine ⟨hz,?_⟩
  let J := Real.log ((q:ℝ)*(|s.im|+2))
  obtain ⟨hf,ct,he⟩ := entire_expansion χ s.im 0 (by norm_num : (0:ℝ)<1/10) (by linarith : 1/10+dist s (2+s.im*I)≤8/5) (entire_ne χ h1 hz)
  rw [finsum_mem_eq_finite_toFinset_sum _ hf] at he ct
  simp only [pow_zero,one_mul,iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,div_one,Nat.zero_add,pow_one] at he
  let V := ∑ w∈hf.toFinset,(ord χ w:ℂ)/(s-w)
  have hV : ‖V‖ ≤ W*(diskConstant*J) := calc
    _ ≤ ∑ w∈hf.toFinset, ‖(ord χ w:ℂ)/(s-w)‖ := norm_sum_le _ _
    _ ≤ ∑ w∈hf.toFinset, W*(ord χ w:ℝ) := by
      apply sum_le_sum; intro w hw
      obtain ⟨_,h1,hz⟩ := hf.mem_toFinset.mp hw
      have h := hsep w (fun e => LFunction_ne_zero_of_one_le_re χ h1 (by simp [e]) hz) hz
      have hd : 0<‖s-w‖ := by by_contra! hn; nlinarith [mul_nonpos_of_nonneg_of_nonpos hW hn]
      rw [norm_div,norm_natCast,div_le_iff₀ hd]
      nlinarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (ord χ w) : (0:ℝ)≤_)]
    _ ≤ _ := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left ct hW
  change ‖logDeriv (entire χ) s-V‖ ≤ diskConstant*J at he
  have hx := norm_le_norm_sub_add (logDeriv (entire χ) s) V
  have hpol := entire_pole χ h1 hz
  change logDeriv (entire χ) s=(if χ=1 then (1:ℂ) else 0)/(s-1)+logDeriv (LFunction χ) s at hpol
  change ‖logDeriv (LFunction χ) s‖ ≤ _
  have hb : ‖logDeriv (LFunction χ) s‖ ≤ ‖logDeriv (entire χ) s‖+‖(s-1)⁻¹‖ := by
    split_ifs at hpol with hp
    · rw [one_div] at hpol
      calc _ = ‖logDeriv (entire χ) s - (s-1)⁻¹‖ := by rw [hpol,add_sub_cancel_left]
           _ ≤ _ := norm_sub_le _ _
    · simpa [hpol] using le_add_of_nonneg_right (a:=‖logDeriv (LFunction χ) s‖) (norm_nonneg ((s-1)⁻¹))
  change ‖_‖ ≤ (1+W)*(diskConstant*J)+_
  nlinarith only [hb,hx,he,hV]
end GreenRamp

namespace GreenRamp
open Complex GlobalTheory.Lin GreenContourHeight
open scoped Classical
theorem boundary_lines : ∃ D : ℝ, 0<D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (H : ℝ), 5≤H → ∃ a τ : ℝ, 54/64≤a ∧ a≤55/64 ∧ H≤τ ∧ τ≤H+1 ∧
    ∀ s : ℂ, a ≤ s.re → s.re≤2 → |s.im|≤τ → (s.re=a ∨ |s.im|=τ) →
    LFunction χ s≠0 ∧ ‖deriv (LFunction χ) s/LFunction χ s‖ ≤ D*H*Real.log (3*q*(H+3))^2 := by
  obtain ⟨C,hC,box⟩ := GreenDisk.precise_count
  let K := GreenDisk.diskConstant
  have hK : 0<K := GreenDisk.diskConstant_pos
  refine ⟨(512*C+129)*K+16,by positivity,?_⟩
  intro q _ χ H hH
  obtain ⟨hf,hct⟩ := box q χ (H+3) (by linarith)
  let S := hf.toFinset
  let X := (S.image (fun z => 64*z.re-54)) ∪ (S.image (fun z => |z.im|-H))
  obtain ⟨y,hy,sep⟩ := gap X 0
  let a := (54+y)/64
  let τ := H+y
  have hy0 : 0≤y := hy.1
  have hy1 : y≤1 := by simpa using hy.2
  refine ⟨a,τ,by dsimp [a]; linarith,by dsimp [a]; linarith,by dsimp [τ]; linarith,by dsimp [τ]; linarith,?_⟩
  intro s hsr hsr' hsi edge
  let W : ℝ := 128*(X.card+1)
  have hW : 128≤W := by dsimp [W]; linarith [Nat.cast_nonneg X.card (α:=ℝ)]
  have ha : 54/64 ≤ s.re := by dsimp [a] at hsr; linarith
  have hh : |s.im|≤H+1 := by dsimp [τ] at hsi; linarith
  have hdist (w : ℂ) (hw1 : w≠1) (hw : LFunction χ w=0) : 1≤W*‖s-w‖ := by
    have hre : |w.re-s.re|≤‖s-w‖ := by simpa [abs_sub_comm,sub_re] using abs_re_le_norm (s-w)
    have him : abs (|w.im|-|s.im|)≤‖s-w‖ := (abs_abs_sub_abs_le_abs_sub ..).trans
      (by simpa [abs_sub_comm,sub_im] using abs_im_le_norm (s-w))
    by_cases hm : w∈S
    · have hx : 0<2*((X.card:ℝ)+1) := by positivity
      rcases edge with he|he
      · have h := (div_le_iff₀ hx).mp (sep _ (mem_union_left _ (mem_image_of_mem _ hm)))
        rw [show 64*w.re-54-y=64*(w.re-s.re) by rw [he]; dsimp [a]; ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<64)] at h
        dsimp [W]
        nlinarith only [h,mul_le_mul_of_nonneg_right hre (by positivity : 0≤(X.card:ℝ)+1)]
      · have h := (div_le_iff₀ hx).mp (sep _ (mem_union_right _ (mem_image_of_mem _ hm)))
        rw [show |w.im|-H-y=|w.im|-|s.im| by rw [he]; dsimp [τ]; ring] at h
        dsimp [W]
        nlinarith only [h,mul_le_mul_of_nonneg_right him (by positivity : 0≤(X.card:ℝ)+1),mul_nonneg (norm_nonneg (s-w)) (by positivity : 0≤(X.card:ℝ)+1)]
    have dist : 1/4≤‖s-w‖ := by
      by_contra! near
      have mid := lt_of_not_ge (fun h => LFunction_ne_zero_of_one_le_re χ (.inr hw1) h hw)
      exact hm (hf.mem_toFinset.mpr ⟨by linarith [(abs_le.mp (hre.trans near.le)).1],
        mid,by linarith [(abs_le.mp (him.trans near.le)).2],hw⟩)
    nlinarith only [mul_le_mul hW dist (by norm_num : (0:ℝ)≤1/4) (by linarith : 0≤W)]
  have hgap : 1/16≤‖s-1‖ := by
    rcases edge with e | e
    · have h := abs_re_le_norm (s-1)
      rw [sub_re,one_re,e,abs_of_nonpos (by dsimp [a]; linarith)] at h
      dsimp [a] at h; linarith
    · have h := abs_im_le_norm (s-1); simp only [sub_im,one_im,sub_zero,e] at h
      dsimp [τ] at h; linarith
  have h1 : s≠1 := by rintro rfl; simp at hgap; linarith
  have hn : dist s (2+s.im*I) ≤ 3/2 := by
    rw [dist_eq_norm,show s-(2+s.im*I)=((s.re-2:ℝ):ℂ) by apply Complex.ext <;> simp,
      norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith)]; linarith
  have bd := separated χ s (by linarith : 0≤W) h1 hn hdist
  refine ⟨bd.1,bd.2.trans ?_⟩
  let L := Real.log (3*q*(H+3))
  have hq : 1≤(q:ℝ) := by exact_mod_cast NeZero.one_le
  have hL : 1≤L := by
    apply (Real.le_log_iff_exp_le (by positivity)).2
    nlinarith [Real.exp_one_lt_three,mul_le_mul_of_nonneg_right hq (by linarith : 0≤H+3)]
  have card : (S.card:ℝ)≤C*(H+3)*L := by
    have h := sum_le_sum (s:=S) (f:=fun _ => (1:ℝ)) (g:=fun z => (ord χ z:ℝ)) (fun z hz => ?_)
    · simpa using h.trans hct
    · obtain ⟨_,hr,_,hz'⟩ := hf.mem_toFinset.mp hz
      exact_mod_cast GreenDisk.one_le_order χ (fun e => by simp [e] at hr) hz'
  have cardX : (X.card:ℝ) ≤ S.card+S.card := by
    exact_mod_cast (card_union_le ..).trans (add_le_add (card_image_le ..) (card_image_le ..))
  have N : 1+W ≤ (512*C+129)*(H*L) := by
    have hHL : 1≤H*L := one_le_mul_of_one_le_of_one_le (by linarith) hL
    dsimp [W]
    nlinarith only [card,cardX,hHL,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith : H+3≤2*H) (by linarith : 0≤L)) hC.le]
  have hlog : Real.log ((q:ℝ)*(|s.im|+2))≤L := by
    apply Real.log_le_log (mul_pos (by linarith) (by linarith [abs_nonneg s.im]))
    nlinarith only [mul_le_mul_of_nonneg_left hh (by linarith : 0≤(q:ℝ)),mul_nonneg (by linarith : 0≤(q:ℝ)) (by linarith : 0≤H+3)]
  have hlog0 := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq (by linarith [abs_nonneg s.im] : 1≤|s.im|+2))
  have p := mul_le_mul N (mul_le_mul_of_nonneg_left hlog hK.le) (mul_nonneg hK.le hlog0) (by positivity)
  have inv : ‖(s-1)⁻¹‖≤16 := by
    rw [norm_inv,inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  change (1+W)*(K*_)+_ ≤ ((512*C+129)*K+16)*H*L^2
  nlinarith only [p,inv,one_le_mul_of_one_le_of_one_le (by linarith : 1≤H) (one_le_pow₀ hL (n:=2))]
end GreenRamp

namespace GreenRamp
open Complex Real Set
def hat (x : ℝ) : ℂ := (Set.Ioc 0 1).indicator (fun y : ℝ => 1 - (y:ℂ)) x
theorem transform {s : ℂ} (hs : 0<s.re) : HasMellin hat s (1/(s*(s+1))) := by
  have h := hasMellin_one_Ioc hs
  have j := hasMellin_cpow_Ioc 1 (show 0<s.re+(1:ℂ).re by simp; linarith)
  have e : hat = fun t => (Set.Ioc 0 1).indicator (fun _ : ℝ => (1:ℂ)) t -
      (Set.Ioc 0 1).indicator (fun t :ℝ => (t:ℂ)^(1:ℂ)) t := by
    funext t
    by_cases ht : t ∈ Ioc (0:ℝ) 1 <;> simp [hat,ht]
  rw [e]
  have H := hasMellin_sub h.1 j.1
  rw [h.2,j.2] at H
  refine ⟨H.1,H.2.trans ?_⟩
  have h₁ : s ≠ 0 := fun e => by simpa [e] using hs
  have h₂ : s+1 ≠ 0 := fun e => by have := congrArg Complex.re e; simp at this; linarith
  field_simp
  ring
def line (b t : ℝ) : ℂ := b+t*I
theorem kernel_norm {b : ℝ} (hb : 1≤b) (t : ℝ) :
    ‖1/(line b t*(line b t+1))‖ ≤ (1+t^2)⁻¹ := by
  have hs : 1+t^2 ≤ ‖line b t‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [line]; nlinarith
  have ht : ‖line b t‖ ≤ ‖line b t+1‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    simp only [Complex.sq_norm,Complex.normSq_apply]
    simp [line]; nlinarith
  simp only [one_div,norm_inv,norm_mul]
  apply inv_anti₀ (by positivity)
  nlinarith only [hs,mul_le_mul_of_nonneg_left ht (norm_nonneg (line b t))]
theorem inversion {b v : ℝ} (hb : 1≤b) (hv : 0<v) :
    (1/(2*Real.pi):ℝ) • (∫ t : ℝ, (v:ℂ)^(-line b t)/(line b t*(line b t+1))) = hat v := by
  have htr (t : ℝ) := (transform (s:=line b t) (by simpa [line] using (zero_lt_one.trans_le hb))).2
  have hn (t : ℝ) : line b t ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [line] at this; linarith
  have hn' (t : ℝ) : line b t+1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [line] at this; linarith
  have hi : VerticalIntegrable (mellin hat) b := by
    change Integrable fun t : ℝ => mellin hat (line b t)
    simp_rw [htr]
    apply integrable_inv_one_add_sq.mono' _ (ae_of_all _ (kernel_norm hb))
    exact (show Continuous fun t : ℝ => (1:ℂ)/(line b t*(line b t+1)) by
      apply Continuous.div (by fun_prop) (by unfold line; fun_prop)
      exact fun t => mul_ne_zero (hn t) (hn' t)).aestronglyMeasurable
  have hc : ContinuousAt hat v := by
    have he : hat =ᶠ[nhds v] fun y => ((max 0 (1-y):ℝ):ℂ) := by
      filter_upwards [lt_mem_nhds hv] with y hy
      by_cases h : y ≤ 1
      · simp [hat, hy, h, max_eq_right (sub_nonneg.mpr h)]
      · simp [hat,h,max_eq_left (sub_nonpos.mpr (le_of_not_ge h))]
    exact (show ContinuousAt (fun y : ℝ => ((max 0 (1-y):ℝ):ℂ)) v by fun_prop).congr_of_eventuallyEq he
  have h := mellinInv_mellin_eq b hat hv (transform (s:=(b:ℂ)) (by simpa using (zero_lt_one.trans_le hb))).1 hi hc
  change (1 / (2 * Real.pi) : ℝ) • (∫ y : ℝ, (v:ℂ)^(-line b y) • mellin hat (line b y)) = _ at h
  simpa only [htr, smul_eq_mul, mul_one_div] using h
end GreenRamp

namespace GreenRamp
open Complex Real Set ArithmeticFunction
open scoped BigOperators
def coeff {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ := χ (n:ZMod q)*(Λ n:ℂ)
def weight (x b t : ℝ) : ℂ := (x:ℂ)^(line b t)/(line b t*(line b t+1))
theorem expansion {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {b x : ℝ} (hb : 1<b) (hx : 0<x) :
    let G := fun t : ℝ => -(deriv (LFunction χ) (line b t)/LFunction χ (line b t))*weight x b t
    AEStronglyMeasurable G ∧ (∀ t, ‖G t‖ ≤ (b*6/(b-1)*x^b)*(1+t^2)⁻¹) ∧
    HasSum (fun n : ℕ => coeff χ n*hat (n/x))
      ((1/(2*Real.pi):ℝ) • ∫ t : ℝ, -(deriv (LFunction χ) (line b t)/LFunction χ (line b t))*weight x b t) := by
  let c := coeff χ
  let A := fun n : ℕ => ‖LSeries.term c (b:ℂ) n‖*x^b
  let F := fun (n : ℕ) (t : ℝ) => LSeries.term c (line b t) n*weight x b t
  have hbs : 1 < (b:ℂ).re := hb
  have hsum : Summable A := (LSeriesSummable_twist_vonMangoldt χ hbs).norm.mul_right _
  have eq (n : ℕ) (hn : n ≠ 0) (t : ℝ) : F n t =
      c n*(((n/x:ℝ):ℂ)^(-line b t)/(line b t*(line b t+1))) := by
    dsimp only [F]
    rw [LSeries.term_of_ne_zero hn,weight,ofReal_div,cpow_neg,
      div_cpow_ofReal_nonneg (Nat.cast_nonneg n) hx.le]
    push_cast; simp only [inv_div]; ring
  have hmeas (n : ℕ) : AEStronglyMeasurable (F n) := by
    by_cases hn : n=0
    · simpa [hn,F,LSeries.term_zero] using (aestronglyMeasurable_const (b:=(0:ℂ)))
    have hp : (0:ℝ)<n/x := div_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) hx
    letI : NeZero (((n/x:ℝ):ℂ)) := ⟨by exact_mod_cast hp.ne'⟩
    simp_rw [funext (eq n hn)]
    apply Continuous.aestronglyMeasurable
    apply continuous_const.mul
    apply Continuous.div
    · exact (continuous_const_cpow _).comp (by unfold line; fun_prop)
    · unfold line; fun_prop
    · intro t
      apply mul_ne_zero <;> intro h <;> have he := congrArg Complex.re h <;> simp [line] at he <;> linarith
  have hcost (n : ℕ) (t : ℝ) : ‖F n t‖ ≤ A n*(1+t^2)⁻¹ := by
    have hW : ‖weight x b t‖ ≤ x^b*(1+t^2)⁻¹ := by
      rw [weight,←mul_one_div,norm_mul,norm_cpow_eq_rpow_re_of_pos hx]
      simpa [line] using mul_le_mul_of_nonneg_left (kernel_norm hb.le t) (rpow_nonneg hx.le b)
    dsimp only [F]
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_left hW (norm_nonneg _)).trans_eq
    simp [A,LSeries.norm_term_eq,line,mul_assoc]
  have lim (t : ℝ) : HasSum (fun n => F n t) (-(deriv (LFunction χ) (line b t)/LFunction χ (line b t))*weight x b t) := by
    have hs : 1<(line b t).re := by simpa [line] using hb
    rw [LFunction_eq_LSeries χ hs,deriv_LFunction_eq_deriv_LSeries χ hs,←neg_div,←LSeries_twist_vonMangoldt_eq χ hs]
    exact (LSeriesSummable_twist_vonMangoldt χ hs).hasSum.mul_right _
  refine ⟨?_,?_,?_⟩
  · exact (show AEStronglyMeasurable (fun t => ∑' n, F n t) from .tsum hmeas).congr (ae_of_all _ (fun t => (lim t).tsum_eq))
  · intro t
    have hW : Summable (fun n => A n*(1+t^2)⁻¹) := hsum.mul_right _
    have hC : (∑' n, A n) ≤ b*6/(b-1)*x^b := by
      simp only [A,tsum_mul_right]
      apply mul_le_mul_of_nonneg_right _ (rpow_nonneg hx.le _)
      obtain ⟨hm,hbnd⟩ := GreenHybrid.mangoldt_mass hb
      apply le_trans _ hbnd
      apply ((LSeriesSummable_twist_vonMangoldt χ hbs).norm).tsum_le_tsum _ hm
      intro n
      rw [LSeries.norm_term_eq]
      by_cases hn : n = 0
      · simp [hn]
      · simp only [hn,if_false,ofReal_re,rpow_neg (Nat.cast_nonneg n),←div_eq_mul_inv]
        apply div_le_div_of_nonneg_right _ (rpow_nonneg (Nat.cast_nonneg _) _)
        simp [c,coeff,norm_mul,norm_of_nonneg vonMangoldt_nonneg,mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)]
    apply ((lim t).norm_le_of_bounded hW.hasSum (fun n => hcost n t)).trans
    rw [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right hC (by positivity)
  have H := hasSum_integral_of_dominated_convergence (fun n t => A n*(1+t^2)⁻¹) hmeas
    (fun n => ae_of_all _ (hcost n)) (ae_of_all _ (fun t => hsum.mul_right _))
    (by simpa only [tsum_mul_right] using integrable_inv_one_add_sq.const_mul (∑' n, A n))
    (ae_of_all _ lim)
  apply (H.const_smul (1/(2*Real.pi):ℝ)).congr_fun
  intro n
  by_cases hn : n=0
  · simp [hn,coeff,F,LSeries.term_zero]
  have hp : (0:ℝ)<n/x := div_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) hx
  rw [←inversion hb.le hp,show (∫ t : ℝ, F n t) = _ from integral_congr_ae (ae_of_all _ (eq n hn)),integral_const_mul]
  exact Algebra.mul_smul_comm ..
end GreenRamp

namespace GreenRamp
open Set Complex Real
theorem tail {f : ℝ → ℂ} {C T : ℝ} (hT : 0<T) (hC : 0≤C)
    (hm : AEStronglyMeasurable f) (hc : ∀ t, ‖f t‖ ≤ C*(1+t^2)⁻¹) :
    ‖(∫ t, f t) - ∫ t in (-T)..T, f t‖ ≤ 2*C/T := by
  have hi := (integrable_inv_one_add_sq.const_mul C).mono' hm (ae_of_all _ hc)
  have h₁ : -T≤T := by linarith
  rw [intervalIntegral.integral_of_le h₁,← setIntegral_compl measurableSet_Ioc hi,compl_Ioc,
    setIntegral_union (Iic_disjoint_Ioi h₁) measurableSet_Ioi hi.integrableOn hi.integrableOn]
  have measure (g : ℝ → ℂ) (hg : Integrable g) (hb : ∀ t, ‖g t‖≤C*(1+t^2)⁻¹) :
      ‖∫ t in Set.Ioi T, g t‖ ≤ C/T := by
    apply (norm_integral_le_integral_norm _).trans
    calc _ ≤ ∫ t : ℝ in Set.Ioi T, C*t^(-2:ℝ) := by
           refine setIntegral_mono_on hg.norm.integrableOn ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hT).const_mul C) measurableSet_Ioi fun t ht => (hb t).trans ?_
           apply mul_le_mul_of_nonneg_left _ hC
           rw [rpow_neg (hT.trans ht).le,rpow_two]
           apply inv_anti₀ (sq_pos_of_pos (hT.trans ht)); linarith
         _ = _ := by rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) hT]; norm_num [rpow_neg_one,div_eq_mul_inv]
  have hr := measure f hi hc
  have hl := measure (fun t => f (-t)) (hi.comp_neg) (fun t => by simpa using hc (-t))
  rw [integral_comp_neg_Ioi] at hl
  apply (norm_add_le ..).trans
  exact (add_le_add hl hr).trans_eq (by ring)
end GreenRamp

namespace GreenRamp
open Complex Real ArithmeticFunction
def rampSum {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, coeff χ n * (x - n : ℂ)
section
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
def raw (x b T : ℝ) : ℂ :=
  (x:ℂ) * ((1/(2*Real.pi):ℝ) • ∫ t in (-T)..T, -(deriv (LFunction χ) (line b t)/LFunction χ (line b t))*weight x b t)
theorem truncated {x b T : ℝ}
    (hx : 0<x) (hb : 1<b) (hT : 0<T) :
    ‖rampSum χ x - raw χ x b T‖ ≤ x*(2*(b*6/(b-1)*x^b)/T) := by
  classical
  obtain ⟨hm,hy,H⟩ := expansion χ hb hx
  have term (n : ℕ) : (x:ℂ)*(coeff χ n*hat (n/x)) =
      if n∈Icc 1 ⌊x⌋₊ then coeff χ n*(x-n:ℂ) else 0 := by
    by_cases hn : n=0
    · simp [hn,hat,coeff]
    have hn0 : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have nz : (x:ℂ)≠0 := by exact_mod_cast hx.ne'
    by_cases h : (n:ℝ)≤x
    · have hi : n∈Icc 1 ⌊x⌋₊ := mem_Icc.mpr ⟨by omega,Nat.le_floor h⟩
      have hv : (n:ℝ)/x ∈ Set.Ioc 0 1 := ⟨div_pos hn0 hx,(div_le_one hx).2 h⟩
      simp [hat,hi,hv]; field_simp
    · have hi : n∉Icc 1 ⌊x⌋₊ := fun m => h ((Nat.le_floor_iff hx.le).mp (mem_Icc.mp m).2)
      have hv : (n:ℝ)/x ∉ Set.Ioc 0 1 := fun m => h ((div_le_one hx).mp m.2)
      simp [hi,hv,hat]
  have finite (s : Finset ℕ) (f : ℕ → ℂ) : HasSum (fun n => if n∈s then f n else 0) (∑ n∈s, f n) := by
    simpa using hasSum_sum_of_ne_finset_zero (s:=s) (f:=fun n => if n∈s then f n else 0) (fun n hn => if_neg hn)
  have eq := ((H.mul_left (x:ℂ)).congr_fun (fun n => (term n).symm)).unique (finite (Icc 1 ⌊x⌋₊) (fun n : ℕ => coeff χ n*(x-n:ℂ)))
  rw [rampSum,←eq,raw,←mul_sub,←smul_sub,norm_mul,Complex.norm_of_nonneg hx.le,norm_smul]
  have hr : ‖(1/(2*Real.pi):ℝ)‖ ≤ 1 := by
    rw [norm_of_nonneg (by positivity),div_le_one (by positivity)]
    linarith [pi_gt_three]
  apply mul_le_mul_of_nonneg_left _ hx.le
  exact (mul_le_of_le_one_left (norm_nonneg _) hr).trans (tail hT (by positivity) hm hy)
theorem unsmooth {x h : ℝ} (hx : 1≤x) (hh : 0≤h) :
    ‖rampSum χ (x+h) - rampSum χ x - (h:ℂ)*(∑ n∈Icc 1 ⌊x+h⌋₊, coeff χ n)‖ ≤
      (h+1)*(h*Real.log (x+h)) := by
  classical
  let A := Icc 1 ⌊x⌋₊
  let B := Icc 1 ⌊x+h⌋₊
  have hxb : ⌊x⌋₊≤⌊x+h⌋₊ := Nat.floor_mono (by linarith)
  have hs : A⊆B := Icc_subset_Icc_right hxb
  have remove : rampSum χ (x+h) - rampSum χ x - (h:ℂ)*(∑ n∈B, coeff χ n) =
      ∑ n∈B\A, coeff χ n*(x-n:ℂ) := by
    unfold rampSum
    push_cast
    change (∑ n∈B, coeff χ n*(x+h-n:ℂ))-(∑ n∈A, coeff χ n*(x-n:ℂ))-(h:ℂ)*(∑ n∈B, coeff χ n)=_
    have merge : (∑ n∈B, coeff χ n*(x+h-n:ℂ)) =
        (∑ n∈B, coeff χ n*(x-n:ℂ))+(h:ℂ)*(∑ n∈B, coeff χ n) := by
      rw [mul_sum,←sum_add_distrib]; apply sum_congr rfl; intro n hn; ring
    rw [merge,←sum_sdiff hs (f:=fun n => coeff χ n*(x-n:ℂ))]; abel
  rw [remove]
  apply (norm_sum_le ..).trans
  have hlog := log_nonneg (show 1≤x+h by linarith)
  have hd (n : ℕ) (hn : n∈B\A) : x<(n:ℝ) ∧ (n:ℝ)≤x+h := by
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hn
    obtain ⟨hl,hr⟩ := mem_Icc.mp hi
    exact ⟨lt_of_not_ge fun hn' => hn (mem_Icc.mpr ⟨hl,Nat.le_floor hn'⟩),(Nat.le_floor_iff (by linarith : 0≤x+h)).mp hr⟩
  calc _ ≤ ∑ _n∈B\A, h*Real.log (x+h) := by
         apply sum_le_sum; intro n hn
         obtain ⟨hl,hr⟩ := hd n hn
         have hln := (vonMangoldt_le_log (n:=n)).trans (log_le_log (by linarith) hr)
         have hn' : ‖coeff χ n‖ ≤ Real.log (x+h) := by
           rw [coeff,norm_mul,norm_real,norm_of_nonneg vonMangoldt_nonneg]
           exact (mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)).trans hln
         have he : ‖(x-n:ℂ)‖ = n-x := by
           norm_cast; rw [Real.norm_eq_abs,abs_of_nonpos (by linarith : x-(n:ℝ)≤0)]; ring
         rw [norm_mul,he,mul_comm h]
         exact mul_le_mul hn' (by linarith) (sub_nonneg.mpr hl.le) hlog
       _ ≤ _ := by
         rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset hs]
         apply mul_le_mul_of_nonneg_right _ (mul_nonneg hh hlog)
         simp [A,B,Nat.card_Icc,Nat.cast_sub hxb]
         linarith [Nat.floor_le (show 0≤x+h by linarith),Nat.lt_floor_add_one x]
end
end GreenRamp

namespace GreenCharacterPoles
open Complex
open scoped Topology
theorem mul_pole {p v : ℂ} {f w : ℂ→ℂ} (hw : AnalyticAt ℂ w p) (h :
    ∃ g : ℂ→ℂ, AnalyticAt ℂ g p ∧ ∀ᶠ s in 𝓝[≠] p,f s=v/(s-p)+g s) :
    ∃ g : ℂ→ℂ, AnalyticAt ℂ g p ∧ ∀ᶠ s in 𝓝[≠] p, f s*w s=(v*w p)/(s-p)+g s := by
  obtain ⟨g,hg,he⟩ := h
  have hw' := hw
  obtain ⟨P,hP⟩ := hw'
  have hQ : AnalyticAt ℂ (dslope w p) p := hP.has_fpower_series_dslope_fslope.analyticAt
  refine ⟨fun s=>v*dslope w p s+g s*w s,(analyticAt_const.mul hQ).add (hg.mul hw),?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with s hs hs'
  have hn : s≠p := hs'
  rw [hs,dslope_of_ne w hn,slope_def_field]; field_simp; ring
theorem negative_log_pole {p : ℂ} {f : ℂ→ℂ} (hf : AnalyticAt ℂ f p)
    (horder : analyticOrderAt f p≠⊤) :
    ∃ g : ℂ→ℂ, AnalyticAt ℂ g p ∧ ∀ᶠ s in 𝓝[≠] p,
      -logDeriv f s= -(analyticOrderNatAt f p:ℂ)/(s-p)+g s := by
  obtain ⟨a,ha,hap,h⟩ := hf.analyticOrderAt_ne_top.mp horder
  let n := analyticOrderNatAt f p
  let d := fun s : ℂ => s-p
  have hfg : f=ᶠ[𝓝 p] (fun s=> d s^n*a s) := h
  have hlog := logDeriv_congr_nhds hfg
  refine ⟨fun z=> -logDeriv a z,(ha.deriv.div ha hap).neg,?_⟩
  filter_upwards [hlog.filter_mono nhdsWithin_le_nhds,ha.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    (ha.continuousAt.eventually_ne hap).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs has hn hs'
  have ds : DifferentiableAt ℂ d s := differentiableAt_id.sub_const _
  have hd : d s≠0 := sub_ne_zero.mpr hs'
  rw [hs,logDeriv_mul (f:=fun x=>d x^n) (g:=a) s (pow_ne_zero n hd) hn (ds.pow n) has.differentiableAt,
    logDeriv_fun_pow ds]
  simp [d,logDeriv_apply,n]; ring
end GreenCharacterPoles

namespace GreenRectangle
open Complex Set
open scoped Interval
def corner (x y : ℝ) : ℂ := x+y*I
def boundary (a b c d : ℝ) (f : ℂ → ℂ) : ℂ :=
  (∫ x in a..b, f (corner x c)) - (∫ x in a..b, f (corner x d)) +
    I*(∫ y in c..d, f (corner b y)) - I*(∫ y in c..d, f (corner a y))
private theorem along {f : ℂ→ℂ} {v z : ℂ} {a b : ℝ}
    (hf : ∀ x∈uIcc a b, HasDerivAt f (z+x*v)⁻¹ (z+x*v))
    (hz : ∀ x∈uIcc a b, z+x*v≠0) :
    v*(∫ x in a..b, (z+x*v)⁻¹) = f (z+b*v) - f (z+a*v) := by
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    have hh := (hf x hx).comp (𝕜:=ℂ) (x:ℂ) (((hasDerivAt_id (x:ℂ)).mul_const v).const_add z)
    simpa [mul_comm] using hh.comp_ofReal
  · apply ContinuousOn.intervalIntegrable
    exact continuousOn_const.mul ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn.inv₀ hz)
theorem kernel {a b c d : ℝ} {p : ℂ}
    (ha : a<p.re) (hb : p.re<b) (hc : c<p.im) (hd : p.im<d) :
    boundary a b c d (fun z => (z-p)⁻¹) = 2*Real.pi*I := by
  let H (y : ℝ) := (y:ℂ)*I-p
  let V (x : ℝ) := (x:ℂ)-p
  have hx (x y : ℝ) : H y+x*1=corner x y-p := by dsimp [H,corner]; ring
  have hy (x y : ℝ) : V x+y*I=corner x y-p := by dsimp [V,corner]; ring
  have re (x y : ℝ) : (corner x y-p).re=x-p.re := by simp [corner]
  have im (x y : ℝ) : (corner x y-p).im=y-p.im := by simp [corner]
  have hor (y : ℝ) (ne : y≠p.im) :
      (∫ x in a..b, (corner x y-p)⁻¹) = log (corner b y-p)-log (corner a y-p) := by
    have cut (x : ℝ) : H y+(x:ℂ)*1 ∈ slitPlane := by rw [hx,mem_slitPlane_iff]; exact Or.inr (by rw [im]; exact sub_ne_zero.mpr ne)
    simpa only [hx,one_mul] using along (v:=1) (z:=H y) (a:=a) (b:=b)
      (fun x _ => hasDerivAt_log (cut x)) (fun x _ => slitPlane_ne_zero (cut x))
  have right (y : ℝ) : V b+(y:ℂ)*I ∈ slitPlane := by rw [hy,mem_slitPlane_iff]; exact Or.inl (by rw [re]; linarith)
  have hr := along (v:=I) (z:=V b) (a:=c) (b:=d) (fun y _ => hasDerivAt_log (right y)) (fun y _ => slitPlane_ne_zero (right y))
  simp only [hy] at hr
  have left (y : ℝ) : -(V a+(y:ℂ)*I) ∈ slitPlane := by rw [hy,mem_slitPlane_iff,neg_re,re]; exact Or.inl (by linarith)
  have hD (y : ℝ) : HasDerivAt (fun z : ℂ => log (-z)) (V a+y*I)⁻¹ (V a+y*I) := by
    simpa only [id_eq,Function.comp_def,inv_neg,mul_neg_one,neg_neg] using (hasDerivAt_log (left y)).comp _ (hasDerivAt_id _).neg
  have hl := along (v:=I) (z:=V a) (a:=c) (b:=d) (fun y _ => hD y) (fun y _ h => slitPlane_ne_zero (left y) (by rw [h,neg_zero]))
  simp only [hy] at hl
  have low := arg_neg_eq_arg_add_pi_of_im_neg (show (corner a c-p).im<0 by rw [im]; linarith)
  have high := arg_neg_eq_arg_sub_pi_of_im_pos (show 0<(corner a d-p).im by rw [im]; linarith)
  rw [boundary,hor c hc.ne,hor d hd.ne',hr,hl]
  simp only [Complex.log,norm_neg,low,high,ofReal_add,ofReal_sub]
  ring
end GreenRectangle

namespace GreenRectangle
open Complex Set
open scoped Topology Interval
private theorem subtract_pole {f g : ℂ→ℂ} {p r : ℂ} {a b c d : ℝ}
    (hab : a<b) (hcd : c<d) (ha : a<p.re) (hb : p.re<b) (hc : c<p.im) (hd : p.im<d)
    (h : ∀ z, z≠p → f z=g z+r/(z-p))
    (hG : ∀ z, z∈ Set.Icc a b ×ℂ Set.Icc c d →
        (z.re=a ∨ z.re=b ∨ z.im=c ∨ z.im=d) → ContinuousAt g z) :
    boundary a b c d f = boundary a b c d g + r*(2*Real.pi*I) := by
  let Q := Set.Icc a b ×ℂ Set.Icc c d
  let B := fun z : ℂ => z.re=a ∨ z.re=b ∨ z.im=c ∨ z.im=d
  have line {l u : ℝ} (γ : ℝ→ℂ) (cont : Continuous γ)
      (edge : ∀ x ∈ uIcc l u, γ x∈Q ∧ B (γ x)) :
      (∫ x in l..u, f (γ x)) = (∫ x in l..u, g (γ x))+r*(∫ x in l..u, (γ x-p)⁻¹) := by
    have ne (x : ℝ) (hx : x∈uIcc l u) : γ x≠p := by
      intro e; have hh := (edge x hx).2; rw [e] at hh
      rcases hh with hh|hh|hh|hh <;> linarith
    have co : ContinuousOn (fun x => g (γ x)) (uIcc l u) := fun x hx =>
      ((hG _ (edge x hx).1 (edge x hx).2).comp cont.continuousAt).continuousWithinAt
    have ci : ContinuousOn (fun x => r*(γ x-p)⁻¹) (uIcc l u) :=
      continuousOn_const.mul ((cont.sub continuous_const).continuousOn.inv₀ (fun x hx => sub_ne_zero.mpr (ne x hx)))
    rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add co.intervalIntegrable ci.intervalIntegrable]
    exact intervalIntegral.integral_congr (fun x hx => by simpa only [div_eq_mul_inv] using h _ (ne x hx))
  have hr (x y : ℝ) : (corner x y).re=x ∧ (corner x y).im=y := by simp [corner]
  have hxy (x y : ℝ) : corner x y∈Q ↔ x∈Set.Icc a b ∧ y∈Set.Icc c d := by simp [Q,mem_reProdIm,(hr x y).1,(hr x y).2]
  have e₁ := line (l:=a) (u:=b) (fun x => corner x c) (by unfold corner; fun_prop) (fun x hx =>
    ⟨(hxy _ _).mpr ⟨uIcc_of_le hab.le ▸ hx,le_rfl,hcd.le⟩,Or.inr (Or.inr (Or.inl (hr x c).2))⟩)
  have e₂ := line (l:=a) (u:=b) (fun x => corner x d) (by unfold corner; fun_prop) (fun x hx =>
    ⟨(hxy _ _).mpr ⟨uIcc_of_le hab.le ▸ hx,hcd.le,le_rfl⟩,Or.inr (Or.inr (Or.inr (hr x d).2))⟩)
  have e₃ := line (l:=c) (u:=d) (fun y => corner b y) (by unfold corner; fun_prop) (fun y hy =>
    ⟨(hxy _ _).mpr ⟨⟨hab.le,le_rfl⟩,uIcc_of_le hcd.le ▸ hy⟩,Or.inr (Or.inl (hr b y).1)⟩)
  have e₄ := line (l:=c) (u:=d) (fun y => corner a y) (by unfold corner; fun_prop) (fun y hy =>
    ⟨(hxy _ _).mpr ⟨⟨le_rfl,hab.le⟩,uIcc_of_le hcd.le ▸ hy⟩,Or.inl (hr a y).1⟩)
  rw [←kernel ha hb hc hd]
  unfold boundary
  rw [e₁,e₂,e₃,e₄]
  ring
theorem simple (f : ℂ→ℂ) (a b c d : ℝ) (S : Finset ℂ) (r : ℂ→ℂ) (hab : a<b) (hcd : c<d)
    (inside : ∀ p∈S, a<p.re ∧ p.re<b ∧ c<p.im ∧ p.im<d)
    (reg : ∀ z ∈ Set.Icc a b ×ℂ Set.Icc c d, z∉S → DifferentiableAt ℂ f z)
    (principal : ∀ p∈S, ∃ g : ℂ→ℂ, AnalyticAt ℂ g p ∧
      ∀ᶠ z in 𝓝[≠] p, f z=r p/(z-p)+g z) :
    boundary a b c d f = (2*Real.pi*I) * ∑ p∈S, r p := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty =>
    have hh := integral_boundary_rect_eq_zero_of_differentiableOn f (⟨a,c⟩:ℂ) ⟨b,d⟩
      (by change DifferentiableOn ℂ f (uIcc a b ×ℂ uIcc c d)
          rw [uIcc_of_le hab.le,uIcc_of_le hcd.le]
          exact fun z hz => (reg z hz (notMem_empty z)).differentiableWithinAt)
    simpa [boundary,corner,smul_eq_mul] using hh
  | @insert p S hp IH =>
    obtain ⟨g,hg,hfg⟩ := principal p (mem_insert_self _ _)
    let F := Function.update (fun z => f z-r p/(z-p)) p (g p)
    have off {z : ℂ} (hz : z≠p) : F =ᶠ[𝓝 z] fun w => f w-r p/(w-p) := by
      filter_upwards [eventually_ne_nhds hz] with w hw using Function.update_of_ne hw _ _
    have atp : F =ᶠ[𝓝 p] g := by
      filter_upwards [eventually_nhdsWithin_iff.mp hfg] with w hw
      by_cases h : w=p
      · simp [F,h]
      · simp [F,h,hw h]
    have interior := inside p (mem_insert_self _ _)
    have interiorS := fun z (hz : z∈S) => inside z (mem_insert_of_mem hz)
    have regular (z : ℂ) (hz : z∈Set.Icc a b ×ℂ Set.Icc c d) (hn : z∉S) : DifferentiableAt ℂ F z := by
      by_cases e : z=p
      · subst z; exact hg.differentiableAt.congr_of_eventuallyEq atp
      · exact ((reg z hz (by simp [e,hn])).sub ((differentiableAt_const (r p)).div
          (differentiableAt_id.sub_const p) (sub_ne_zero.mpr e))).congr_of_eventuallyEq (off e)
    have expansion (z : ℂ) (hz : z∈S) : ∃ G : ℂ→ℂ, AnalyticAt ℂ G z ∧
        ∀ᶠ w in 𝓝[≠] z, F w=r z/(w-z)+G w := by
      obtain ⟨v,hv,h⟩ := principal z (mem_insert_of_mem hz)
      have ne : z≠p := fun e => hp (e ▸ hz)
      refine ⟨fun w => v w-r p/(w-p),hv.sub (analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr ne)),?_⟩
      filter_upwards [h,(off ne).filter_mono nhdsWithin_le_nhds] with w hw he
      rw [he,hw]; ring
    rw [subtract_pole hab hcd interior.1 interior.2.1 interior.2.2.1 interior.2.2.2
      (g:=F) (r:=r p) (fun w hw => by simp [F,hw]) (fun z hz hedge => (regular z hz (fun h => by
        obtain ⟨l,u,l',u'⟩ := interiorS z h
        rcases hedge with h|h|h|h <;> linarith)).continuousAt),
      IH F interiorS regular expansion,sum_insert hp]
    ring
end GreenRectangle

namespace GreenCharacterPoles
open Complex
open scoped Topology
def enclosed {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a b T : ℝ) (z : ℂ) :=
  z.re ∈ Set.Icc a b ∧ |z.im|≤T ∧ z≠1 ∧ LFunction χ z=0
end GreenCharacterPoles

namespace GreenRamp
open Complex
open scoped Topology
section
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
private theorem principal :
    ∃ g : ℂ→ℂ, AnalyticAt ℂ g 1 ∧ ∀ᶠ s in 𝓝[≠] (1:ℂ), -logDeriv (LFunction χ) s=(if χ=1 then 1 else 0)/(s-1)+g s := by
  have hE := (GreenDisk.entire_diff χ).analyticAt (1:ℂ)
  have hE1 := GreenDisk.entire_one χ
  let v : ℂ := if χ=1 then 1 else 0

  refine ⟨fun z=> -logDeriv (GreenDisk.entire χ) z,(hE.deriv.div hE hE1).neg,?_⟩
  filter_upwards [(hE.continuousAt.eventually_ne hE1).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs hs'
  have h1 : s≠1 := hs'
  have hL := mt (GreenDisk.entire_zero_iff χ h1).mpr hs
  have H := GreenDisk.entire_pole χ h1 hL
  change logDeriv (GreenDisk.entire χ) s = v/(s-1)+logDeriv (LFunction χ) s at H
  rw [H]; ring
theorem rectangle
    (w : ℂ→ℂ) (hw : ∀ z : ℂ, 0<z.re → AnalyticAt ℂ w z)
    {a b T : ℝ} (ha : 0<a) (ha' : a<1) (hb : 1<b) (hT : 0<T)
    (Z : Finset ℂ) (hZ : ∀ z,z∈Z ↔ GreenCharacterPoles.enclosed χ a b T z)
    (inside : ∀ z∈Z,a<z.re ∧ z.re<b ∧ |z.im|<T) :
    GreenRectangle.boundary a b (-T) T (fun s => -logDeriv (LFunction χ) s*w s) =
      (2*Real.pi*I)*((if χ=1 then w 1 else 0)-∑ z∈Z,(analyticOrderNatAt (LFunction χ) z:ℂ)*w z) := by
  classical
  let R (z : ℂ) := if z=1 then (if χ=1 then w 1 else 0) else -(analyticOrderNatAt (LFunction χ) z:ℂ)*w z
  have hn : (1:ℂ)∉Z := fun h=>((hZ _).mp h).2.2.1 rfl
  have hi (z : ℂ) (hz : z∈insert 1 Z) : a<z.re ∧ z.re<b ∧ -T<z.im ∧ z.im<T := by
    rcases mem_insert.mp hz with rfl|h
    · simpa using And.intro ha' (And.intro hb (And.intro (neg_lt_zero.mpr hT) hT))
    · obtain ⟨h1,h2,h3⟩ := inside z h; exact ⟨h1,h2,abs_lt.mp h3⟩
  have reg (z : ℂ) (hz : z∈Set.Icc a b ×ℂ Set.Icc (-T) T) (h : z∉insert 1 Z) : DifferentiableAt ℂ (fun s => -logDeriv (LFunction χ) s*w s) z := by
    obtain ⟨hr,ht⟩ := mem_reProdIm.mp hz
    have h1 : z≠1 := fun e=>h (by simp [e])
    have hN : LFunction χ z≠0 := fun e=>h (mem_insert_of_mem ((hZ z).mpr ⟨hr,abs_le.mpr ht,h1,e⟩))
    have hA := GreenDisk.analytic_L χ z h1
    exact (hA.deriv.div hA hN).neg.differentiableAt.mul (hw z (ha.trans_le hr.1)).differentiableAt
  have princ (z : ℂ) (hz : z∈insert 1 Z) : ∃ g : ℂ→ℂ,AnalyticAt ℂ g z ∧ ∀ᶠ s in 𝓝[≠] z,-logDeriv (LFunction χ) s*w s=R z/(s-z)+g s := by
    rcases mem_insert.mp hz with rfl|h
    · have h := GreenCharacterPoles.mul_pole (hw 1 (by simp)) (principal χ)
      split_ifs at h ⊢ <;> simpa [R, *] using h
    · obtain ⟨hr,_,h1,_⟩ := (hZ z).mp h
      simpa [R,h1,neg_mul] using GreenCharacterPoles.mul_pole (hw z (ha.trans_le hr.1))
        (GreenCharacterPoles.negative_log_pole (GreenDisk.analytic_L χ z h1) (GreenDisk.order_finite χ h1))
  rw [GreenRectangle.simple _ _ _ _ _ _ R (ha'.trans hb) (by linarith) hi reg princ,sum_insert hn]
  have total : ∑ z∈Z,R z= -(∑ z∈Z,(analyticOrderNatAt (LFunction χ) z:ℂ)*w z) := by
    rw [←sum_neg_distrib]; apply sum_congr rfl; intro z hz
    have h1 := ((hZ z).mp hz).2.2.1
    simp [R,h1]
  rw [total]; simp [R,sub_eq_add_neg]
end
end GreenRamp

namespace GreenRamp
open Complex
open scoped Interval
def riesz (x : ℝ) (s : ℂ) : ℂ := (x:ℂ)^(s+1)/(s*(s+1))
private theorem side_error (A B C D M : ℂ)
    (h : A-B+I*C-I*D = 2*Real.pi*I*M) :
    ‖(1/(2*Real.pi):ℂ)*C-M‖ ≤ ‖A‖+‖B‖+‖D‖ := by
  have e : C - (2*Real.pi)*M = I*(A-B)+D := by
    have k := congrArg (fun x:ℂ => (-I)*x) h
    change -I*(A-B+I*C-I*D) = -I*(2*Real.pi*I*M) at k
    ring_nf at k ⊢
    simp only [I_sq,neg_mul,one_mul,neg_neg] at k
    linear_combination k
  have hp : (2*(Real.pi:ℂ)) ≠ 0 := by exact_mod_cast (show (2:ℝ)*Real.pi ≠ 0 by positivity)
  have f : (1/(2*Real.pi):ℂ)*C-M = (1/(2*Real.pi):ℂ)*(C-(2*Real.pi)*M) := by field_simp
  have hnorm : ‖(1/(2*Real.pi):ℂ)‖ ≤ 1 := by
    have hπ := Real.pi_gt_three
    have hn : ‖(2*(Real.pi:ℂ))‖ = 2*Real.pi := by simp [norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    rw [norm_div,norm_one,hn,div_le_one (by positivity)]; linarith
  rw [f,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) hnorm).trans
  rw [e]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_I,one_mul]
  linarith [norm_sub_le A B]
theorem shift {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {x a b T H V : ℝ}
    (hx : 1≤x) (ha : 0<a) (ha' : a<1) (hb : 1<b) (hT : 0<T) (hH : 0≤H) (hV : 0≤V)
    (Z : Finset ℂ) (hZ : ∀ z,z∈Z ↔ GreenCharacterPoles.enclosed χ a b T z)
    (inside : ∀ z∈Z,a<z.re ∧ z.re<b ∧ |z.im|<T)
    (HH : ∀ s : ℂ, a ≤ s.re → s.re≤b → |s.im|=T → ‖logDeriv (LFunction χ) s‖ ≤ H)
    (HV : ∀ s : ℂ, s.re=a → |s.im|≤T → ‖logDeriv (LFunction χ) s‖ ≤ V) :
    ‖raw χ x b T - ((if χ=1 then (x:ℂ)^2/2 else 0) -
      ∑ z∈Z,(analyticOrderNatAt (LFunction χ) z:ℂ)*riesz x z)‖ ≤
      2*(H*(x^b*x)/(T*T))*(b-a)+(V*(x^a*x)/a)*(2*T) := by
  let F := fun s => -logDeriv (LFunction χ) s*riesz x s
  have hxp := zero_lt_one.trans_le hx
  have hn : (x:ℂ)≠0 := by exact_mod_cast hxp.ne'
  let : NeZero (x:ℂ) := ⟨hn⟩
  have aW (z : ℂ) (hz : 0<z.re) : AnalyticAt ℂ (riesz x) z := by
    apply AnalyticAt.div
    · exact ((differentiable_const_cpow_of_neZero (x:ℂ)).analyticAt _).comp (analyticAt_id.add analyticAt_const)
    · exact analyticAt_id.mul (analyticAt_id.add analyticAt_const)
    · apply mul_ne_zero <;> intro he <;> have he' := congrArg Complex.re he <;> simp at he' <;> linarith
  have hc := rectangle χ _ aW ha ha' hb hT _ hZ inside
  have he := side_error _ _ _ _ _ hc
  have h1 : riesz x 1 = (x:ℂ)^2/2 := by norm_num [riesz]
  have hey : raw χ x b T = (1/(2*Real.pi):ℂ)*(∫ t in (-T)..T, F (line b t)) := by
    rw [raw,real_smul,ofReal_div,ofReal_one,ofReal_mul,ofReal_ofNat,mul_left_comm,←intervalIntegral.integral_const_mul]
    congr 1
    apply intervalIntegral.integral_congr; intro t _
    simp [F,riesz,weight,cpow_add _ _ hn,logDeriv_apply]; ring
  rw [hey,←h1]
  apply he.trans
  change ‖∫ v in a..b, F (line v (-T))‖ + ‖∫ v in a..b, F (line v T)‖ + ‖∫ t in (-T)..T, F (line a t)‖ ≤ _
  have bound (s : ℂ) {M σ d : ℝ} (hσ : s.re≤σ) (hM : ‖logDeriv (LFunction χ) s‖≤M)
      (hd : 0<d) (hnorm : d ≤ ‖s‖*‖s+1‖) : ‖F s‖ ≤ M*(x^σ*x)/d := by
    rw [show F s = -logDeriv (LFunction χ) s*riesz x s from rfl,riesz,norm_mul,norm_neg,norm_div,norm_mul,
      norm_cpow_eq_rpow_re_of_pos hxp,add_re,one_re,Real.rpow_add hxp,Real.rpow_one]
    rw [←mul_div_assoc]
    exact div_le_div₀ (mul_nonneg ((norm_nonneg _).trans hM) (by positivity)) (mul_le_mul hM (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx hσ) hxp.le) (by positivity) ((norm_nonneg _).trans hM)) hd hnorm
  have hor (y : ℝ) (hy : |y|=T) : ‖∫ v in a..b, F (line v y)‖ ≤ (H*(x^b*x)/(T*T))*(b-a) := by
    have e := intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=b) (f:=fun v : ℝ => F (line v y)) (C:=H*(x^b*x)/(T*T)) (fun v hv => ?_)
    · simpa [abs_of_nonneg (sub_nonneg.mpr (ha'.trans hb).le)] using e
    · rw [Set.uIoc_of_le (ha'.trans hb).le] at hv
      apply bound _ (by simpa [line] using hv.2) (HH _ (by simpa [line] using hv.1.le) (by simpa [line] using hv.2) (by simpa [line] using hy)) (by positivity)
      apply mul_le_mul _ _ hT.le (norm_nonneg _)
      · simpa [line,hy] using abs_im_le_norm (line v y)
      · simpa [line,hy] using abs_im_le_norm (line v y+1)
  have ver : ‖∫ t in (-T)..T,F (line a t)‖ ≤ (V*(x^a*x)/a)*(2*T) := by
    have e := intervalIntegral.norm_integral_le_of_norm_le_const (a:=-T) (b:=T) (f:=fun t : ℝ => F (line a t)) (C:=V*(x^a*x)/a) (fun t ht => ?_)
    · simpa [abs_of_pos (add_pos hT hT),two_mul] using e
    · rw [Set.uIoc_of_le (by linarith)] at ht
      apply bound _ (by simp [line]) (HV _ (by simp [line]) (by simpa [line] using abs_le.mpr ⟨ht.1.le,ht.2⟩)) ha
      have h₁ : a≤‖line a t‖ := by simpa [line] using re_le_norm (line a t)
      have h₂ : a+1≤‖line a t+1‖ := by simpa [line] using re_le_norm (line a t+1)
      exact h₁.trans (le_mul_of_one_le_right (norm_nonneg _) (by linarith))
  linarith only [hor (-T) (by simp [abs_of_pos hT]),hor T (abs_of_pos hT),ver]
end GreenRamp

namespace GreenArithmetic
open Complex
theorem LSeries_term_vertical (c : ℕ → ℂ) (n : ℕ) (hn : n ≠ 0) (σ t : ℝ) :
    LSeries.term c ((σ : ℂ) + (t : ℂ) * I) n =
      c n * ((n : ℝ) ^ (-σ) : ℝ) * (n : ℂ) ^ (-(t : ℂ) * I) := by
  rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← cpow_neg]
  rw [show -((σ : ℂ) + (t : ℂ) * I) = (-(σ : ℝ) : ℂ) + (-(t : ℂ) * I) by ring,
    cpow_add _ _ (by exact_mod_cast hn)]
  have hr : (n : ℂ) ^ (-(σ : ℂ)) = ((n : ℝ) ^ (-σ) : ℝ) := by
    simpa using (ofReal_cpow (Nat.cast_nonneg n) (-σ)).symm
  rw [hr]
  ring
theorem complex_character_polynomial_nonneg (v : ℂ) (hv : ‖v‖ ≤ 1) :
    0 ≤ 3 + 4 * v.re + (v * v).re := by
  have hsq := Complex.sq_norm v
  have hn := norm_nonneg v
  simp only [normSq_apply] at hsq
  rw [Complex.mul_re]
  nlinarith [sq_nonneg (v.re + 1)]
end GreenArithmetic

namespace GreenDerivativeEuler
open Complex ArithmeticFunction
section
variable {q : ℕ}
section
variable (χ : DirichletCharacter ℂ q)
include χ
private def coeff (n : ℕ) : ℂ :=
  χ n * (vonMangoldt n : ℂ)
private def term (k : ℕ) (s : ℂ) (n : ℕ) : ℂ :=
  ((Real.log n^k/(k.factorial:ℝ):ℝ):ℂ) * LSeries.term (coeff χ) s n
private theorem factor (k : ℕ) (s : ℂ) (n : ℕ) :
    term χ k s n = ((vonMangoldt n:ℝ):ℂ)*χ n*((Real.log n:ℂ)^k/(k.factorial:ℂ))*(n:ℂ)^(-s) := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [term]
  simp only [term,coeff,LSeries.term_of_ne_zero hn.ne', div_eq_mul_inv, ← cpow_neg,
    ofReal_div,ofReal_pow,ofReal_natCast,ofReal_mul,ofReal_inv]
  ring
end
private theorem summable [NeZero q] (χ : DirichletCharacter ℂ q) (k : ℕ) {s : ℂ}
    (hs : 1<s.re) : Summable (term χ k s) := by
  have hconv : LSeries.abscissaOfAbsConv (coeff χ) ≤ ((1:ℝ):EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (fun y hy => χ.LSeriesSummable_twist_vonMangoldt (by simpa using hy))
  have hh : LSeriesSummable (LSeries.logMul^[k] (coeff χ)) s :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hconv.trans_lt (show ((1:ℝ):EReal)<s.re by exact_mod_cast hs))
  have hi (j n : ℕ) : (LSeries.logMul^[j] (coeff χ)) n = Complex.log n^j*coeff χ n := by
    induction j with
    | zero => simp
    | succ j ih => simp only [Function.iterate_succ_apply',LSeries.logMul,ih,pow_succ]; ring
  refine (hh.div_const (k.factorial:ℂ)).congr fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [term]
  simp only [term,LSeries.term_of_ne_zero hn.ne',hi,ofReal_div,ofReal_pow,ofReal_natCast]
  rw [←ofReal_natCast n, ← ofReal_log (Nat.cast_nonneg n)]
  ring
private def weight (k : ℕ) (σ : ℝ) (n : ℕ) : ℝ :=
  Real.log n ^ k / k.factorial * vonMangoldt n * (n:ℝ)^(-σ)
private def wave (χ : DirichletCharacter ℂ q) (n : ℕ) (t : ℝ) : ℂ :=
  χ n*(n:ℂ)^(-(t:ℂ)*I)
private theorem wave_le (χ : DirichletCharacter ℂ q) {n : ℕ} (hn : 0<n) (t : ℝ) :
    ‖wave χ n t‖ ≤ 1 := by
  simpa [wave,norm_mul,norm_natCast_cpow_of_pos hn] using χ.norm_le_one (n:ZMod q)
private theorem weight_pos (k : ℕ) (σ : ℝ) (n : ℕ) : 0≤weight k σ n := by
  unfold weight; positivity
private theorem row_sum [NeZero q] (χ : DirichletCharacter ℂ q) (k : ℕ)
    {σ : ℝ} (hs : 1<σ) (t : ℝ) :
    HasSum (fun n => weight k σ n*(wave χ n t).re)
      (GlobalTheory.Lin.derSeries (fun n => χ (n:ZMod q)) k ((σ:ℂ)+t*I)).re := by
  let s := (σ:ℂ)+t*I
  have H := (summable χ k (s:=s) (by simpa [s] using hs)).hasSum
  have he : ∑' n, term χ k s n = GlobalTheory.Lin.derSeries (fun n => χ (n:ZMod q)) k s :=
    tsum_congr fun n => factor χ k s n
  rw [←he]
  convert (hasSum_re H) using 1
  funext n
  symm
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [term,weight]
  unfold term coeff s
  rw [GreenArithmetic.LSeries_term_vertical _ n hn.ne' σ t]
  change _ = weight k σ n*(wave χ n t).re
  dsimp only [weight,wave]
  simp only [←re_ofReal_mul,ofReal_mul]
  congr 1; ring
private theorem sum_pos {f : ℕ→ℝ} {s : ℝ} (hf : HasSum f s) (h : ∀ n, 0 ≤ f n) : 0 ≤ s :=
  hf.tsum_eq ▸ tsum_nonneg h
theorem positive [NeZero q] (ε χ : DirichletCharacter ℂ q) (hε : ε^2=1) (k : ℕ) (t : ℝ) :
    let D (ψ : DirichletCharacter ℂ q) (v : ℝ) :=
      GlobalTheory.Lin.derSeries (fun n => ψ (n:ZMod q)) k (2+v*I)
    0≤(D 1 0+D ε 0+D χ t+D (χ*ε) t).re := by
  let r (ψ : DirichletCharacter ℂ q) (v : ℝ) := row_sum ψ k (σ:=2) (by norm_num) v
  dsimp only; simp only [add_re]
  apply sum_pos ((((r 1 0).add (r ε 0)).add (r χ t)).add (r (χ*ε) t))
  intro n
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [weight]
  simp only [←mul_add]
  apply mul_nonneg (weight_pos ..)
  by_cases hu : IsUnit (n:ZMod q)
  · have he : ε n^2=1 := by rw [← MulChar.pow_apply' _ two_ne_zero,hε,MulChar.one_apply hu]
    have hR := (abs_le.mp ((abs_re_le_norm _).trans (wave_le χ hn t))).1
    rcases sq_eq_one_iff.mp he with h|h
    · simpa [wave,MulChar.mul_apply,MulChar.one_apply hu,h] using (show 0≤1+1+(wave χ n t).re+(wave χ n t).re by linarith)
    · simp [wave,MulChar.mul_apply,MulChar.one_apply hu,h]
  · simp [wave,MulChar.map_nonunit _ hu]
theorem three_four_one [NeZero q] (χ : DirichletCharacter ℂ q) (σ t : ℝ) (hs : 1<σ) :
    0≤3*(GlobalTheory.Lin.derSeries (fun n => (1:DirichletCharacter ℂ 1) (n:ZMod 1)) 0 ((σ:ℂ)+0*I)).re+
      4*(GlobalTheory.Lin.derSeries (fun n => χ (n:ZMod q)) 0 ((σ:ℂ)+t*I)).re+
      (GlobalTheory.Lin.derSeries (fun n => (χ^2) (n:ZMod q)) 0 ((σ:ℂ)+(2*t:ℝ)*I)).re := by
  apply sum_pos ((((row_sum (1:DirichletCharacter ℂ 1) 0 hs 0).mul_left 3).add
    ((row_sum χ 0 hs t).mul_left 4)).add (row_sum (χ^2) 0 hs (2*t)))
  intro n
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [weight]
  have h := GreenArithmetic.complex_character_polynomial_nonneg _ (wave_le χ hn t)
  have h2 : wave (χ^2) n (2*t) = wave χ n t * wave χ n t := by
    dsimp only [wave]
    rw [show -((2*t:ℝ):ℂ)*I = -(t:ℂ)*I + -(t:ℂ)*I by push_cast; ring,
      cpow_add _ _ (by exact_mod_cast hn.ne')]
    simp [pow_two]; ring
  simp only [h2,show wave (1:DirichletCharacter ℂ 1) n 0=1 by simp [wave,MulChar.one_apply (isUnit_of_subsingleton _)],one_re,mul_one]
  nlinarith only [mul_nonneg (weight_pos 0 σ n) h]
end
end GreenDerivativeEuler

namespace GreenFejerMoment
open Complex
private theorem powers_close {x y : ℂ} (hx : ‖x‖≤1) (hy : ‖y‖≤1) (k : ℕ) :
    ‖x^k-y^k‖ ≤ k * ‖x-y‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ, add_mul, one_mul]
    rw [show x^k*x-y^k*y = (x^k-y^k)*x + y^k*(x-y) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hx).trans ih)
      (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hy))
private theorem pole_atom_le_one {α : ℝ} (hα : 0 < α) {u : ℂ} (hu : α ≤ u.re) :
    ‖(α:ℂ)/u‖ ≤ 1 := by
  have h := hu.trans (re_le_norm u)
  rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hα]
  exact (div_le_one (hα.trans_le h)).mpr h
theorem pole_cancel {α δ : ℝ} (hα : 0 < α) (hδ : 0 ≤ δ)
    {u : ℂ} (hu : α ≤ u.re) (k : ℕ) :
    ‖((α:ℂ)/u)^k - ((α:ℂ)/(u+δ))^k‖ ≤ k * (δ/α) := by
  have huv : α ≤ (u+(δ:ℂ)).re := by simp; linarith
  have h1 := pole_atom_le_one hα hu
  have h2 := pole_atom_le_one hα huv
  have hnu : (0:ℝ) < ‖u‖ := hα.trans_le (hu.trans (re_le_norm _))
  have hnv : α ≤ ‖u+(δ:ℂ)‖ := huv.trans (re_le_norm _)
  have unz := norm_pos_iff.mp hnu
  have vnz := norm_pos_iff.mp (hα.trans_le hnv)
  apply (powers_close h1 h2 k).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [show (α:ℂ)/u-α/(u+δ) = (α/u)*δ/(u+δ) by field_simp; ring, norm_div, norm_mul,
    norm_real, Real.norm_eq_abs, abs_of_nonneg hδ]
  calc
    _ ≤ δ / ‖u+(δ:ℂ)‖ := by gcongr; simpa using mul_le_mul_of_nonneg_right h1 hδ
    _ ≤ _ := by gcongr
end GreenFejerMoment

namespace GreenCancelledRows
open Complex Multiset GlobalTheory.Lin
open scoped Classical
def centre (t : ℝ) : ℂ := 2+(t:ℂ)*I
def atom (t : ℝ) (w : ℂ) : ℂ := (centre t - w)⁻¹
def moment (k : ℕ) (W : Multiset ℂ) : ℝ := ((W.map (·^k)).sum).re
def principal {q : ℕ} (ψ : DirichletCharacter ℂ q) (t : ℝ) (j : ℕ) : ℝ :=
  if ψ=1 then (atom t 1^j).re else 0
structure LocalZeros {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (t L : ℝ) where
  zeros : Multiset ℂ
  multiplicity : ∀ w, ‖centre t-w‖≤27/16 → w≠1 → LFunction ψ w=0 → zeros.count w=ord ψ w
  mass : (zeros.card:ℝ)≤L
  estimate : ∀ k, (derSeries (fun n => ψ (n:ZMod q)) k (centre t)).re +
    moment (k+1) (zeros.map (atom t)) ≤ principal ψ t (k+1)+L*(5/8:ℝ)^(k+1)
private theorem near_pole {β t : ℝ} (hβ : β≤1) (j : ℕ) :
    (atom t 1^j).re - (atom t β^j).re ≤ j*(1-β) := by
  let u := centre t-1
  have hu : 1≤u.re := by norm_num [u,centre]
  have h := GreenFejerMoment.pole_cancel zero_lt_one (sub_nonneg.mpr hβ) hu j
  have rel : u + ((1-β:ℝ):ℂ) = centre t-β := by dsimp [u]; push_cast; ring
  rw [rel] at h
  simpa [atom,u,sub_re] using (re_le_norm _).trans h
section
variable {q : ℕ} [NeZero q] (ε ψ : DirichletCharacter ℂ q)
section
variable (β : ℝ) {t L : ℝ} (W : LocalZeros ψ t L)
include β t L W
def row : Multiset ℂ :=
  (if ψ=ε then W.zeros.erase β else W.zeros).map (atom t)
theorem row_card : ((row ε ψ β W).card:ℝ) ≤ L := by
  unfold row
  rw [Multiset.card_map]; split_ifs
  · exact (Nat.cast_le.mpr Multiset.card_erase_le).trans W.mass
  · exact W.mass
end
theorem row_step {β t L : ℝ}
    (W : LocalZeros ψ t L) (hβ' : β<1)
    (hord : 1≤ord ε (β:ℂ)) (hz : LFunction ε β=0) (k : ℕ) :
    (derSeries (fun n => ψ (n:ZMod q)) k (centre t)).re + moment (k+1) (row ε ψ β W) +
      (if ψ=ε then (atom t 1^(k+1)).re else 0) ≤ principal ψ t (k+1) +
      (k+1)*(1-β)+(L+1)*(5/8:ℝ)^(k+1) := by
  have he := W.estimate k
  have hd : 0≤((k:ℝ)+1)*(1-β) := mul_nonneg (by positivity) (sub_nonneg.mpr hβ'.le)
  have hrem := pow_nonneg (by norm_num : (0:ℝ)≤5/8) (k+1)
  by_cases hχ : ψ=ε
  · subst ψ
    simp only [row,if_true] at *
    have hh := near_pole (t:=t) hβ'.le (k+1)
    push_cast at hh ⊢
    by_cases hm : (β:ℂ)∈W.zeros
    · have hs : moment (k+1) (W.zeros.map (atom t)) =
          (atom t β^(k+1)).re + moment (k+1) ((W.zeros.erase β).map (atom t)) := by
        conv_lhs => rw [←cons_erase hm]
        simp [moment]
      linarith
    · have far : 27/16 < ‖centre t-(β:ℂ)‖ := by
        by_contra! h
        have hm' := W.multiplicity β h (by exact_mod_cast hβ'.ne) hz
        exact hm (Multiset.one_le_count_iff_mem.mp (hm'.symm ▸ hord))
      have hlim : (atom t β^(k+1)).re ≤ (5/8:ℝ)^(k+1) := (re_le_norm _).trans (by
        rw [norm_pow]; apply pow_le_pow_left₀ (norm_nonneg _) _ (k+1)
        rw [atom,norm_inv,inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith)
      rw [erase_of_notMem hm]
      linarith
  · simp only [row,if_neg hχ,add_zero]; linarith
end
end GreenCancelledRows

namespace GreenPrimeModel

theorem periodic_expansion {d : ℕ} [NeZero d] (w : ZMod d → ℂ) {B : ℝ}
    (hw : ∀ r, ‖w r‖ ≤ B) : ∃ c : ZMod d → ℂ, (∀ k, ‖c k‖ ≤ B) ∧
    ∀ x, w x = ∑ k, c k * ZMod.stdAddChar (k*x) := by
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  let c (k : ZMod d) := (ZMod.dft w k)/(d:ℂ)
  refine ⟨c,?_,?_⟩
  · intro k
    dsimp [c]; rw [norm_div, Complex.norm_natCast, div_le_iff₀ hd, ZMod.dft_apply]
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _ : ZMod d, B := by
        apply sum_le_sum; intro j _
        simpa [norm_smul, ZMod.stdAddChar_apply, Circle.norm_coe] using hw j
      _ = _ := by simp [mul_comm]
  · intro x
    have h := congrFun (ZMod.dft.symm_apply_apply w) x
    rw [ZMod.invDFT_apply] at h
    rw [← h, smul_eq_mul, mul_sum]
    apply sum_congr rfl; intro k _
    simp only [c, smul_eq_mul, div_eq_mul_inv]; ring
end GreenPrimeModel

namespace GreenPrimeModel
open Real Complex
def triangle (N n : ℕ) : ℝ := 1 - (n:ℝ)/(N+1)
def phase (t : ℝ) : ℂ := Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)
end GreenPrimeModel

namespace GreenPrimeModel
open Complex
open scoped ZMod
theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  unfold phase; rw [← Complex.exp_add]; congr 1; push_cast; ring
theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 := by simp [phase,Complex.norm_exp]
theorem rational_phase {d : ℕ} [NeZero d] (k : ZMod d) (n : ℕ) :
    phase ((n:ℝ)*(k.val/d)) = ZMod.stdAddChar (k*(n:ZMod d)) := by
  have h := ZMod.stdAddChar_coe (N:=d) (((k.val*n:ℕ):ℤ))
  push_cast at h
  rw [ZMod.natCast_zmod_val] at h
  rw [h]
  unfold phase
  push_cast; congr 1; ring
/-- Multiplication by a periodic weight uses only d frequency shifts. -/
theorem periodic_bound {d : ℕ} [NeZero d] (S : Finset ℕ) (f : ℕ → ℂ)
    (w : ZMod d → ℂ) {B E : ℝ} (hw : ∀ r, ‖w r‖ ≤ B)
    (hf : ∀ k : ZMod d, ‖∑ n ∈ S, f n * ZMod.stdAddChar (k*(n:ZMod d))‖ ≤ E) :
    ‖∑ n ∈ S, f n * w (n:ZMod d)‖ ≤ d*B*E := by
  obtain ⟨c,hc,inv⟩ := periodic_expansion w hw
  simp_rw [inv, mul_sum]
  rw [sum_comm]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _ : ZMod d, B*E := by
      apply sum_le_sum; intro k _
      rw [show (∑ n ∈ S, f n * (c k * ZMod.stdAddChar (k*(n:ZMod d)))) =
        c k * ∑ n ∈ S, f n * ZMod.stdAddChar (k*(n:ZMod d)) by
          rw [mul_sum]; apply sum_congr rfl; intros; ring, norm_mul]
      exact mul_le_mul (hc k) (hf k) (norm_nonneg _) ((norm_nonneg _).trans (hc k))
    _ = _ := by simp [mul_assoc]
end GreenPrimeModel

section
open Complex Real
namespace GreenPrimeModel
theorem sum_one_to (N : ℕ) {R : Type*} [AddCommMonoid R] (f : ℕ → R) :
    ∑ n ∈ Icc 1 N, f n = ∑ i ∈ range N, f (i+1) := by
  rw [show Icc 1 N = Ico 1 (N+1) by ext; simp, sum_Ico_eq_sum_range]
  simp [add_comm]
theorem tri_nonneg {N n : ℕ} (hn : n ≤ N+1) : 0 ≤ triangle N n := by
  have h : (n:ℝ) ≤ N+1 := by exact_mod_cast hn
  exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr h)
theorem tri_le (N n : ℕ) : triangle N n ≤ 1 := by unfold triangle; linarith [div_nonneg (Nat.cast_nonneg (α:=ℝ) n) (show 0 ≤ (N+1:ℝ) by positivity)]
end GreenPrimeModel
namespace GreenPrimeModel
end GreenPrimeModel
end

namespace GreenFejerBound
open Real GreenPrimeModel
open scoped ComplexConjugate
section
variable (K : ℕ)
def poly (z : ℂ) : ℂ := ∑ k ∈ Icc 1 K, (triangle K k : ℂ) * z^k
private def F (z : ℂ) : ℝ :=
  ∑ k ∈ range K, ((K:ℝ)-k)*(z^(k+1)).re
private theorem poly_re (z : ℂ) :
    (poly K z).re*((K:ℝ)+1) = F K z := by
  simp only [poly,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,sum_one_to,sum_mul,F]
  apply sum_congr rfl
  intro k _
  unfold triangle
  push_cast
  field_simp
  ring
private theorem F_succ (z : ℂ) :
    F (K+1) z = F K z + (z * ∑ k∈range (K+1), z^k).re := by
  simp only [F,Nat.cast_succ,mul_sum,Complex.re_sum,←pow_succ']
  rw [sum_range_succ, sum_range_succ (f:=fun k => (z^(k+1)).re)]
  simp only [add_sub_cancel_left,one_mul]
  rw [←add_assoc,←sum_add_distrib]
  congr 1
  apply sum_congr rfl; intro i _; ring
theorem poly_one : poly K 1 = (K:ℂ)/2 := by
  have he : F K 1 = (K:ℝ)*(K+1)/2 := by
    induction K with
    | zero => simp [F]
    | succ k ih => rw [F_succ,ih]; simp; ring
  apply Complex.ext
  · have h := poly_re K 1
    rw [he] at h
    simp
    apply mul_right_cancel₀ (by positivity : (K:ℝ)+1 ≠ 0)
    rw [h]; ring
  · simp [poly, Complex.im_sum]
theorem poly_lower {z : ℂ} (hz : ‖z‖ ≤ 1) : -(1/2:ℝ) ≤ (poly K z).re := by
  have hs : ∀ n : ℕ, Complex.normSq (∑ k∈range (n+1),z^k) ≤ n+1+2*F n z := by
    intro n
    induction n with
    | zero => simp [F]
    | succ k ih =>
      let G := ∑ i∈range (k+1),z^i
      have e : ∑ i∈range (k+1+1),z^i = 1+z*G := by
        rw [sum_range_succ']; simp [G,mul_sum,pow_succ',add_comm]
      have h := mul_le_of_le_one_left (Complex.normSq_nonneg G)
        (show Complex.normSq z≤1 by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z])
      rw [e,Complex.normSq_add,Complex.normSq_mul,F_succ]
      simp only [Complex.normSq_one,one_mul,Complex.conj_re,Nat.cast_succ]
      change Complex.normSq G ≤ _ at ih
      change 1+Complex.normSq z*Complex.normSq G+2*(z*G).re ≤ _+2*(_+(z*G).re)
      linarith
  have non := (Complex.normSq_nonneg _).trans (hs K)
  rw [←poly_re] at non
  exact le_of_mul_le_mul_right (by linarith only [non] : -(1/2:ℝ)*(K+1) ≤ (poly K z).re*(K+1)) (by positivity)
private def boosted (u z : ℂ) : ℝ :=
  (poly K z).re + ((poly K (z*u)).re + (poly K (z*conj u)).re)/2
private theorem boosted_lower {u z : ℂ} (hu : ‖u‖=1) (hz : ‖z‖≤1) :
    -1 ≤ boosted K u z := by
  unfold boosted
  linarith [poly_lower K hz, poly_lower K (z:=z*u) (by simpa [norm_mul,hu] using hz),
    poly_lower K (z:=z*conj u) (by simpa [norm_mul,hu] using hz)]
private theorem boosted_peak {u : ℂ} (hu : ‖u‖=1) :
    (K:ℝ)/4 - 3/4 ≤ boosted K u u := by
  unfold boosted
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
  norm_num [poly_one]
  linarith [poly_lower K hu.le, poly_lower K (z:=u*u) (by simp [hu])]
private theorem boosted_expand (u z : ℂ) :
    boosted K u z = ∑ k ∈ Icc 1 K, triangle K k * (1+(u^k).re) * (z^k).re := by
  unfold boosted poly
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, mul_pow, ← map_pow, Complex.conj_re, Complex.conj_im]
  rw [← sum_add_distrib, sum_div, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  ring
end
theorem dual {ι : Type*} (s : Finset ι) (w : ι → ℝ) (z : ι → ℂ)
    (a : ι) (ha : a ∈ s) (hw : ∀ i ∈ s, 0 ≤ w i) (hwa : 1 ≤ w a)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ 1) (hza : ‖z a‖ = 1) (K : ℕ) :
    ∃ c : ℕ → ℝ, (∀ k ∈ Icc 1 K, 0≤c k ∧ c k≤2) ∧
      (K:ℝ)/4 ≤ (∑ i ∈ s, w i) + ∑ k ∈ Icc 1 K, c k * ∑ i ∈ s, w i * (z i^k).re := by
  let B := boosted K (z a)
  have hn (i) (hi : i ∈ s) : 0 ≤ B (z i) + 1 := by
    linarith [boosted_lower K hza (hz i hi)]
  have hl : (K:ℝ)/4 + 1/4 ≤ ∑ i ∈ s, w i * (B (z i)+1) := calc
    _ ≤ B (z a) + 1 := by linarith [boosted_peak K hza]
    _ ≤ w a * (B (z a)+1) := le_mul_of_one_le_left (hn a ha) hwa
    _ ≤ _ := single_le_sum (fun i hi => mul_nonneg (hw i hi) (hn i hi)) ha
  simp_rw [mul_add, mul_one] at hl
  rw [sum_add_distrib] at hl
  let c := fun k => triangle K k * (1 + ((z a)^k).re)
  have hcoeff (k : ℕ) (hk : k ∈ Icc 1 K) : 0 ≤ c k ∧ c k ≤ 2 := by
    have hr := Complex.abs_re_le_norm ((z a)^k)
    rw [norm_pow, hza, one_pow, abs_le] at hr
    have htr : 0≤triangle K k ∧ triangle K k≤1 := ⟨tri_nonneg (Nat.le_succ_of_le (mem_Icc.mp hk).2),tri_le K k⟩
    exact ⟨mul_nonneg htr.1 (by linarith), by
      calc
        c k ≤ 1 * (1+((z a)^k).re) := mul_le_mul_of_nonneg_right htr.2 (by linarith)
        _ ≤ 2 := by linarith⟩
  have he : ∑ i ∈ s, w i * B (z i) = ∑ k ∈ Icc 1 K, c k * ∑ i ∈ s, w i * ((z i)^k).re := by
    simp only [B, boosted_expand, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro i _
    unfold c
    ring
  rw [he] at hl
  exact ⟨c,hcoeff,by linarith⟩
end GreenFejerBound

namespace GreenFejerBound
open Real Complex
/-- A residual term with geometric ratio 5/8 still permits the full competing-zero
range x ≤ 1/2. The error in the normalized sums has ratio at most 15/16. -/
theorem repulsion {ι : Type*} (s : Finset ι) (z : ι → ℂ) (b : ι → ℕ) (i : ι)
    {L δ x : ℝ} (hi : i∈s) (hb : 1≤b i) (hL : 1≤L) (hδ : 0<δ)
    (hx : 0≤x) (hx' : x≤1/2) (hz : 1/(1+x) ≤ ‖z i‖)
    (hS : ∑ j ∈ s, (b j:ℝ) ≤ L)
    (hp : ∀ k : ℕ, 1≤k → (∑ j ∈ s, (b j:ℂ)*z j^k).re ≤ 2*k*δ+L*(5/8:ℝ)^k) :
    Real.log (1/(10000*L*δ))/(10000*L) ≤ x := by
  classical
  let y (j : ι) := if b j = 0 then (0:ℂ) else z j
  obtain ⟨a,ha,H⟩ := s.exists_max_image (fun j => ‖y j‖) ⟨i,hi⟩
  let R := ‖y a‖
  have hbase : 1/(1+x) ≤ R := hz.trans (by simpa [y,show b i≠0 by omega,R] using H i hi)
  have hR : 0<R := lt_of_lt_of_le (by positivity) hbase
  have hba : b a≠0 := by intro h; simp [R,y,h] at hR
  let K := ⌈256*L⌉₊
  have hlo : 256*L ≤ (K:ℝ) := Nat.le_ceil _
  have hhi : (K:ℝ)≤257*L := by have := Nat.ceil_lt_add_one (by linarith : 0≤256*L); dsimp [K]; linarith
  have hkp : 0<(K:ℝ) := by linarith
  have hd (j) : ‖y j/(R:ℂ)‖=‖y j‖/R := by simp [Real.norm_eq_abs,abs_of_pos hR]
  obtain ⟨c,hc,hdul⟩ := dual s (fun j => (b j:ℝ)) (fun j => y j/(R:ℂ)) a ha
    (fun j _ => Nat.cast_nonneg _) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hba)
    (fun j hj => (hd j).trans_le ((div_le_one hR).mpr (H j hj)))
    (by rw [hd,show ‖y a‖=R from rfl,div_self hR.ne']) K
  have hcoef (j : ι) (k : ℕ) : (b j:ℝ)*(y j^k).re = ((b j:ℂ)*z j^k).re := by
    by_cases h : b j=0 <;> simp [y,h,Complex.mul_re]
  have hsum (k : ℕ) : ∑ j ∈ s, (b j:ℝ)*((y j/(R:ℂ))^k).re =
      (∑ j ∈ s, (b j:ℂ)*z j^k).re/R^k := by
    simp only [div_pow,←ofReal_pow,div_ofReal_re,←mul_div_assoc,hcoef,
      ←sum_div,re_sum]
  simp_rw [hsum] at hdul
  have hRinv : R⁻¹≤1+x := by rw [inv_le_comm₀ hR (by positivity),←one_div]; exact hbase
  have ht (k : ℕ) (hk : k∈Icc 1 K) :
      c k*((∑ j ∈ s, (b j:ℂ)*z j^k).re/R^k) ≤
      4*K*δ*(1+x)^K + 2*L*(15/16:ℝ)^k := by
    have hk' := mem_Icc.mp hk
    have hrp : R⁻¹^k ≤ (1+x)^k := pow_le_pow_left₀ (by positivity) hRinv _
    have hA := hrp.trans (pow_le_pow_right₀ (by linarith : 1≤1+x) hk'.2)
    have hq : (5/8:ℝ)*R⁻¹ ≤ 15/16 := by linarith
    have hB := pow_le_pow_left₀ (by positivity) hq k
    have hnr : (k:ℝ)≤K := by exact_mod_cast hk'.2
    calc _ ≤ 2*((2*k*δ+L*(5/8:ℝ)^k)*R⁻¹^k) := by
           rw [div_eq_mul_inv,←inv_pow]
           exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hp k hk'.1) (by positivity)) (hc k hk).1).trans
             (mul_le_mul_of_nonneg_right (hc k hk).2 (by positivity))
         _ = 2*((2*k*δ)*R⁻¹^k)+2*L*((5/8:ℝ)*R⁻¹)^k := by rw [mul_pow]; ring
         _ ≤ _ := by
           have h1 := mul_le_mul (mul_le_mul_of_nonneg_right (by linarith : 2*(k:ℝ)≤2*K) hδ.le)
             hA (by positivity) (by positivity)
           have h2 := mul_le_mul_of_nonneg_left hB (by positivity : 0≤2*L)
           linarith
  have hs := sum_le_sum ht
  simp only [sum_add_distrib,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,←mul_sum] at hs
  have hgeo : ∑ j ∈ Icc 1 K, (15/16:ℝ)^j ≤ 15 := by
    rw [show Icc 1 K=Ico 1 (K+1) by ext; simp,geom_sum_Ico (by norm_num : (15/16:ℝ)≠1) (by omega)]
    rw [div_eq_mul_inv]
    norm_num
    linarith only [pow_nonneg (by norm_num : (0:ℝ)≤15/16) (K+1)]
  have hcost := mul_le_mul_of_nonneg_left hgeo (by positivity : 0≤2*L)
  have hfirst : (K:ℝ) ≤ K*(32*K*δ*(1+x)^K) := by nlinarith only [hdul,hs,hlo,hS,hcost]
  have hone : 1 ≤ 32*K*δ*(1+x)^K := le_of_mul_le_mul_left (by simpa using hfirst) hkp
  have he : (1+x)^K ≤ Real.exp ((K:ℝ)*x) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp x]) _
  have hbound : 1 ≤ (10000*L*δ)*Real.exp ((K:ℝ)*x) := hone.trans
    (mul_le_mul (mul_le_mul_of_nonneg_right (by linarith : 32*(K:ℝ)≤10000*L) hδ.le) he
      (by positivity) (by positivity))
  rw [div_le_iff₀ (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (by linarith : (K:ℝ)≤10000*L) hx |>.trans_eq (mul_comm ..))
  apply (log_le_iff_le_exp (by positivity)).mpr
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact hbound
end GreenFejerBound

namespace GreenCancelledRows
open Complex Real Multiset GlobalTheory.Lin
open scoped Classical
private theorem multiset_step (W : Multiset ℂ) {z : ℂ} (hz : z∈W) {L δ x : ℝ}
    (hL : 1≤L) (hδ : 0<δ) (hx : 0≤x) (hx' : x≤1/2) (hsize : 1/(1+x)≤‖z‖)
    (hcard : (W.card:ℝ)≤L) (hupper : ∀ k : ℕ, 1≤k → moment k W≤2*k*δ+L*(5/8:ℝ)^k) :
    Real.log (1/(10000*L*δ))/(10000*L)≤x := by
  apply GreenFejerBound.repulsion W.toFinset id W.count z (Multiset.mem_toFinset.mpr hz)
    (Multiset.one_le_count_iff_mem.mpr hz) hL hδ hx hx' hsize
  · rw [←W.toFinset_sum_count_eq] at hcard
    exact_mod_cast hcard
  · intro k hk
    have h := hupper k hk
    simpa [moment,Finset.sum_multiset_map_count,nsmul_eq_mul] using h
private theorem mem_row {q : ℕ} [NeZero q] (ε ψ : DirichletCharacter ℂ q) {β t L : ℝ}
    (W : LocalZeros ψ t L) {w : ℂ} (hw : ‖centre t-w‖≤27/16) (hw1 : w≠1)
    (hz : LFunction ψ w=0) (ho : 1≤ord ψ w) (hd : ψ≠ε ∨ w≠β ∨ 2≤ord ψ w) :
    atom t w ∈ row ε ψ β W := by
  apply Multiset.mem_map_of_mem
  have he := W.multiplicity w hw hw1 hz
  have hm : w∈W.zeros := one_le_count_iff_mem.mp (he.symm ▸ ho)
  split_ifs with h
  · rcases hd.resolve_left (not_not.mpr h) with hne|hmult
    · exact (mem_erase_of_ne hne).mpr hm
    · by_cases hx : w=(β:ℂ)
      · subst w; rw [←one_le_count_iff_mem,count_erase_self,he]; omega
      · exact (mem_erase_of_ne hx).mpr hm
  · exact hm
private theorem sum_moment (j : ℕ) (A B : Multiset ℂ) :
    moment j (A+B)=moment j A+moment j B := by simp [moment]
theorem repulsion_of_rows {C : ℝ} (hC : 1≤C)
    (localZeros : ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q) (t L : ℝ),
      Real.log ((q:ℝ)*(|t|+2))≤L → Nonempty (LocalZeros ψ t (C*L)))
    (order : ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q) (w : ℂ),
      w≠1 → LFunction ψ w=0 → 1≤ord ψ w) :
    ∃ c : ℝ, 0<c ∧ ∀ (q : ℕ) [NeZero q] (ε χ : DirichletCharacter ℂ q)
      (β L : ℝ) (ρ : ℂ), ε≠1 → ε^2=1 → β<1 → 1/2≤β → LFunction ε β=0 →
      LFunction χ ρ=0 → 1/2≤ρ.re → ρ.re<1 → (χ≠ε ∨ ρ≠β ∨ 2≤ord ε β) →
      Real.log ((q:ℝ)*(|ρ.im|+2))≤L → c*Real.log (c/((1-β)*L))/L ≤ 1-ρ.re := by
  let D := 4*C+8
  have hD : 12≤D := by dsimp [D]; linarith
  let c := 1/(20000*D)
  have hc : 0<c := by dsimp [c]; positivity
  refine ⟨c,hc,?_⟩
  intro q _ ε χ β L ρ hne hquad hb hb0 hβ hρ hσ hσ' hdist hL
  let t := ρ.im
  have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
  have h0 : Real.log ((q:ℝ)*(|(0:ℝ)|+2))≤L := by
    apply le_trans _ hL
    apply log_le_log (by positivity)
    rw [abs_zero]; gcongr; positivity
  have hhalf : 1/2 ≤ L := by
    have h2 : Real.log 2 ≤ Real.log ((q:ℝ)*(|(0:ℝ)|+2)) := log_le_log (by norm_num) (by rw [abs_zero]; linarith)
    linarith [log_two_gt_d9]
  have hLp : 0<L := by linarith
  have hd : 0<1-β := by linarith
  obtain ⟨A⟩ := localZeros q 1 0 L h0
  obtain ⟨B⟩ := localZeros q ε 0 L h0
  obtain ⟨U⟩ := localZeros q χ t L hL
  obtain ⟨V⟩ := localZeros q (χ*ε) t L hL
  let W := row ε 1 β A + row ε ε β B + row ε χ β U + row ε (χ*ε) β V
  have hcent : centre t-ρ = ((2-ρ.re:ℝ):ℂ) := by apply Complex.ext <;> simp [centre,t]
  have hw : ‖centre t-ρ‖≤27/16 := by rw [hcent,norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]; linarith
  have hnρ : ρ≠1 := by rintro rfl; simp at hσ'
  have front := mem_row ε χ (β:=β) U hw hnρ hρ (order q χ ρ hnρ hρ) (by
    rcases hdist with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · by_cases he : χ=ε <;> by_cases hz : ρ=(β:ℂ)
      all_goals first | exact Or.inl he | exact Or.inr (Or.inl hz) | exact Or.inr (Or.inr (by simpa [he,hz] using h)))
  have mem : atom t ρ∈W := by simp [W,front]
  have hge : 1/(1+(1-ρ.re))≤‖atom t ρ‖ := by
    simp only [atom,norm_inv,hcent,norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0<2-ρ.re),one_div,show 1+(1-ρ.re)=2-ρ.re by ring,le_refl]
  have hbudget : 1≤D*L := by nlinarith [mul_nonneg (show 0≤D-12 by linarith) (show 0≤L-1/2 by linarith)]
  have hcard : (W.card:ℝ)≤D*L := by
    simp only [W,card_add,Nat.cast_add]
    dsimp [D]; linarith [row_card ε 1 β A,row_card ε ε β B,row_card ε χ β U,row_card ε (χ*ε) β V]
  have hb1 : (β:ℂ)≠1 := by exact_mod_cast hb.ne
  have hbOrd := order q ε β hb1 hβ
  have hmul1 : χ*ε=1 ↔ χ=ε := by
    constructor
    · intro h; have he := congrArg (· * ε) h; simpa [mul_assoc,←sq,hquad] using he
    · rintro rfl; simpa [sq] using hquad
  have hmulε : χ*ε=ε ↔ χ=1 := by simpa only [one_mul] using (mul_left_inj ε : χ*ε=1*ε ↔ χ=1)
  have moments (j : ℕ) (hj : 1≤j) : moment j W ≤ 2*j*(2*(1-β))+(D*L)*(5/8:ℝ)^j := by
    cases j with
    | zero => omega
    | succ k =>
      have aa := row_step ε 1 A hb hbOrd hβ k
      have bb := row_step ε ε B hb hbOrd hβ k
      have uu := row_step ε χ U hb hbOrd hβ k
      have vv := row_step ε (χ*ε) V hb hbOrd hβ k
      have pp := GreenDerivativeEuler.positive ε χ hquad k t
      change 0≤(derSeries _ k (centre 0)+derSeries _ k (centre 0)+derSeries _ k (centre t)+derSeries _ k (centre t)).re at pp
      simp only [principal, if_pos rfl,if_neg hne,if_neg (Ne.symm hne),hmul1,hmulε,ite_true,add_re] at aa bb uu vv pp
      have tail : 4*(C*L+1) ≤ D*L := by dsimp [D]; linarith
      have cost := mul_le_mul_of_nonneg_right tail (pow_nonneg (by norm_num : (0:ℝ)≤5/8) (k+1))
      simp only [W,sum_moment,Nat.cast_succ]
      have hh := add_le_add (add_le_add aa bb) (add_le_add uu vv)
      by_cases hχ : χ=1
      · simp only [if_pos hχ] at hh
        linear_combination hh + pp + cost
      · simp only [if_neg hχ] at hh
        linear_combination hh + pp + cost
  have key := multiset_step W mem hbudget (show 0<2*(1-β) by positivity)
    (sub_nonneg.mpr hσ'.le) (show 1-ρ.re≤1/2 by linarith) hge hcard moments
  rw [div_le_iff₀ (by positivity)] at key
  have harg : c/((1-β)*L)=1/(10000*(D*L)*(2*(1-β))) := by dsimp [c]; field_simp; ring
  rw [harg,div_le_iff₀ hLp]
  dsimp [c]
  rw [one_div_mul_eq_div,div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hσ'.le) (show 0≤10000*(D*L) by positivity)]
end GreenCancelledRows

namespace GreenCancelledRows
open Multiset Complex GlobalTheory.Lin
open scoped Classical
section
variable (Z : Finset ℂ) (m : ℂ→ℕ)
private def withOrders : Multiset ℂ :=
  ∑ w ∈ Z, replicate (m w) w
private theorem withOrders_moment (t : ℝ) (k : ℕ) :
    moment k ((withOrders Z m).map (atom t)) =
      (∑ w ∈ Z,(m w:ℂ)/(centre t-w)^k).re := by
  unfold withOrders moment
  induction Z using Finset.induction_on with
  | empty => simp
  | @insert a Z ha ih =>
    rw [sum_insert ha, sum_insert ha,map_add,map_add,sum_add,add_re,add_re,ih]
    simp [atom,div_eq_mul_inv]
end
theorem of_finite_set {q : ℕ} [NeZero q] {ψ : DirichletCharacter ℂ q} {t L : ℝ} (Z : Finset ℂ)
    (cover : ∀ w, ‖centre t-w‖≤27/16 → w≠1 → LFunction ψ w=0 → w∈Z)
    (total : ∑ w ∈ Z,(ord ψ w:ℝ) ≤ L)
    (err : ∀ k, (derSeries (fun n => ψ (n:ZMod q)) k (centre t)).re +
      (∑ w ∈ Z,(ord ψ w:ℂ)/(centre t-w)^(k+1)).re ≤ principal ψ t (k+1)+L*(5/8:ℝ)^(k+1)) :
    Nonempty (LocalZeros ψ t L) := by
  refine ⟨⟨withOrders Z (ord ψ),?_,?_,?_⟩⟩
  · intro w hd hw hz
    simp [withOrders,count_sum',count_replicate,cover w hd hw hz]
  · simpa [withOrders,card_sum] using total
  · intro k; rw [withOrders_moment]; exact err k
end GreenCancelledRows

namespace GreenCancelledRows
open Multiset Complex GlobalTheory.Lin
open scoped Classical
theorem lists_from_positive_disc : ∃ C : ℝ, 1≤C ∧ ∀ (q : ℕ) [NeZero q]
    (ψ : DirichletCharacter ℂ q) (t L : ℝ), Real.log ((q:ℝ)*(|t|+2))≤L →
    Nonempty (LocalZeros ψ t (C*L)) := by
  let A := GreenDisk.diskConstant
  have hA : 0 < A := GreenDisk.diskConstant_pos
  refine ⟨2*A+1,by linarith,?_⟩
  intro q _ ψ t L hL
  let J := Real.log ((q:ℝ)*(|t|+2))
  have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
  have hJ : 0≤J := Real.log_nonneg (by nlinarith [abs_nonneg t,mul_nonneg (show (0:ℝ)≤q by positivity) (abs_nonneg t)])
  have hL0 := hJ.trans hL
  obtain ⟨fin,count,_⟩ := GreenDisk.detector_expansion ψ 2 t 0 (by norm_num) le_rfl
  apply of_finite_set fin.toFinset
  · intro w hw hne hz
    apply fin.mem_toFinset.mpr
    exact ⟨(by simpa [centre, norm_sub_rev] using hw), Or.inr hne, hz⟩
  · rw [finsum_mem_eq_finite_toFinset_sum _ fin] at count
    exact count.trans (by change A*J ≤ (2*A+1)*L; nlinarith [mul_nonneg hA.le (sub_nonneg.mpr hL),mul_nonneg hA.le hL0])
  · intro k
    obtain ⟨_,_,h⟩ := GreenDisk.detector_expansion ψ 2 t k (by norm_num) le_rfl
    rw [finsum_mem_eq_finite_toFinset_sum _ fin] at h
    have bound := (re_le_norm _).trans h
    have hcoef : A*J/(2-2/5)^k ≤ ((2*A+1)*L)*(5/8:ℝ)^(k+1) := by
      have hev : (2-2/5:ℝ)⁻¹ = 5/8 := by norm_num
      rw [div_eq_mul_inv, ← inv_pow, hev, pow_succ]
      have hconst : A*J ≤ (2*A+1)*L*(5/8) := by nlinarith [mul_nonneg hA.le (sub_nonneg.mpr hL)]
      nlinarith only [mul_le_mul_of_nonneg_right hconst (pow_nonneg (by norm_num : 0 ≤ (5/8:ℝ)) k)]
    simp only [ofReal_ofNat,add_re,sub_re,apply_ite Complex.re,zero_re] at bound
    simp only [principal,atom,centre,inv_pow,one_div] at *
    linarith
end GreenCancelledRows

section
open Complex GlobalTheory.Lin
theorem GlobalTheory.T.one_sub_re_ge_of_exceptional_zero_repulsion : ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q] (χ₁ χ : DirichletCharacter ℂ q) (β L : ℝ) (ρ : ℂ), χ₁ ≠ 1 → χ₁ ^ 2 = 1 → β < 1 → 1 / 2 ≤ β → LFunction χ₁ β = 0 → LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 → (χ ≠ χ₁ ∨ ρ ≠ β ∨ 2 ≤ ord χ₁ β) → Real.log (q * (|ρ.im| + 2)) ≤ L → c * Real.log (c / ((1 - β) * L)) / L ≤ 1 - ρ.re := by
  obtain ⟨C,hC,H⟩ := GreenCancelledRows.lists_from_positive_disc
  exact GreenCancelledRows.repulsion_of_rows hC H (fun _ _ ψ _ hw hz => GreenDisk.one_le_order ψ hw hz)
end

section
open Real
open LeanLab.PNTPort.LargeSieve (e norm_e)
open LeanLab.PNTPort.Vinogradov (S dirichlet_reduced)
open ArithmeticFunction
namespace GreenMinor
/-- Frequency avoids all reduced rationals with small denominator, including all integer translates. -/
def Away (N : ℕ) (δ θ : ℝ) : Prop :=
  ∀ (q : ℕ) (a : ℤ), 1 ≤ q → (q:ℝ) ≤ (N:ℝ)^δ → IsCoprime a (q:ℤ) →
    (N:ℝ)^(-1+δ) < |θ - a / q|
/-- The prime-only Fourier sum. -/
noncomputable def primes (m : ℕ) (θ : ℝ) : ℂ :=
  ∑ k ∈ (Icc 1 m).filter Nat.Prime, (Real.log k : ℂ)*e (k*θ)
end GreenMinor
namespace GreenMinor
/-- The wider denominator cutoff reserves room for all shifts k/d, d ≤ D. -/
def Outside (N D : ℕ) (δ θ : ℝ) : Prop :=
  ∀ r : ℚ, (r.den:ℝ) ≤ D*(N:ℝ)^δ → (N:ℝ)^(-1+δ) < |θ-(r:ℝ)|
theorem away_add_rat {N D d : ℕ} {δ θ : ℝ} (h : Outside N D δ θ)
    (hd : 1 ≤ d) (hdD : d ≤ D) (k : ℕ) : Away N δ (θ+k/d) := by
  intro q a hq hqN _
  let r : ℚ := Rat.divInt (a*(d:ℤ)-(k:ℤ)*q) ((d*q:ℕ):ℤ)
  have hden : r.den ∣ d*q := by unfold r; exact_mod_cast Rat.den_dvd (a*(d:ℤ)-(k:ℤ)*q) (d*q:ℕ)
  have hr : (r.den:ℝ) ≤ D*(N:ℝ)^δ := by
    calc _ ≤ ((d*q:ℕ):ℝ) := by exact_mod_cast Nat.le_of_dvd (by positivity : 0 < d*q) hden
         _ ≤ _ := by push_cast; gcongr
  have he : (r:ℝ) = (a:ℝ)/q - k/d := by
    simp only [r, Rat.cast_divInt, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    field_simp
  simpa only [he, sub_sub_eq_add_sub] using h r hr
end GreenMinor
end

namespace GreenFiniteCosine
def transform (N : ℕ) (w : ℕ → ℂ) (θ : ℝ) :=
  ∑ n∈Icc 1 N, w n*GreenPrimeModel.phase (((n+2:ℕ):ℝ)*θ)
end GreenFiniteCosine

namespace GreenPrimeTarget
open Real
open scoped Pointwise
def TransformBounds (a b : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∃ w : ℕ → ℂ,
    (∀ n ∈ Icc 1 N, w n ≠ 0 → (n+1).Prime) ∧
    (∀ θ, -(N:ℝ)^(1-a) ≤ (GreenFiniteCosine.transform N w θ).re) ∧
    (N:ℝ)^(1-b) ≤ (GreenFiniteCosine.transform N w 0).re
end GreenPrimeTarget

section
open Complex GlobalTheory.Lin
namespace GreenShort
end GreenShort
open Complex GlobalTheory.Lin
namespace GreenShort
end GreenShort
open Complex ArithmeticFunction
open scoped Interval
namespace GreenShort
end GreenShort
open Complex ArithmeticFunction GlobalTheory.Lin
namespace GreenShort
noncomputable def fixedZeros {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (η T : ℝ) (hη : η ≤ 1/8) : Finset ℂ :=
  (GreenDisk.finite_box χ T (σ:=1-η) (by linarith)).toFinset
@[simp] theorem mem_fixedZeros {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    {η T : ℝ} {hη : η≤1/8} {z : ℂ} : z∈fixedZeros χ η T hη ↔ z∈zerosBox χ (1-η) T :=
  Set.Finite.mem_toFinset _
end GreenShort
open Complex ArithmeticFunction
namespace GreenShort
/-- A primitive's retained zero list applies to every endpoint on every relevant dyadic interval. -/
theorem transfer_power {T u B d m : ℝ} (hT : 1≤T) (hu : T^B≤u) (hd : 0≤d) (hm : m≤B*d) :
    T^m≤u^d :=
  (Real.rpow_le_rpow_of_exponent_le hT hm).trans ((Real.rpow_mul (zero_le_one.trans hT) B d) ▸
    Real.rpow_le_rpow (Real.rpow_nonneg (zero_le_one.trans hT) B) hu hd)
end GreenShort
end

namespace GreenRamp
open Complex Real ArithmeticFunction
def nativeModel {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (Z : Finset ℂ) (x : ℝ) : ℂ :=
  (if χ=1 then (x:ℂ)^2/2 else 0) - ∑ z∈Z, (analyticOrderNatAt (LFunction χ) z:ℂ)*riesz x z
theorem native_raw : ∃ C : ℝ, 0<C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (T : ℝ), 5≤T → (q:ℝ)≤T → ∃ a τ : ℝ, ∃ Z : Finset ℂ,
    54/64≤a ∧ a≤55/64 ∧ T≤τ ∧ τ≤T+1 ∧
    (∀ z : ℂ, z∈Z ↔ a<z.re ∧ z.re<1 ∧ |z.im|≤τ ∧ LFunction χ z=0) ∧
    ∀ x : ℝ, T^3≤x → T^3≤x^(9/64:ℝ) →
      ‖rampSum χ x - nativeModel χ Z x‖ ≤ C*(Real.log x)^2*(x^2/T) := by
  classical
  obtain ⟨D,hD,HD⟩ := boundary_lines
  refine ⟨72+80*D,by positivity,?_⟩
  intro q _ χ T hT hqT
  have hT0 : 0<T := by linarith
  have hT1 : 1≤T := by linarith
  have hT2 : 6≤T^2 := by nlinarith [sq_nonneg (T-1)]
  obtain ⟨a,τ,ha,ha',ht,ht',VA⟩ := HD q χ T hT
  let Z := (GreenDisk.finite_box χ τ (σ:=1/2) le_rfl).toFinset.filter (fun z => a<z.re)
  have hz (z : ℂ) : z∈Z ↔ a<z.re ∧ z.re<1 ∧ |z.im|≤τ ∧ LFunction χ z=0 := by
    simp only [Z,mem_filter,Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨⟨_,h1,h2,h3⟩,hr⟩; exact ⟨hr,h1,h2,h3⟩
    · rintro ⟨hr,h1,h2,h3⟩; exact ⟨⟨by linarith,h1,h2,h3⟩,hr⟩
  refine ⟨a,τ,Z,ha,ha',ht,ht',hz,?_⟩
  intro u hu hg
  have huT := (le_self_pow₀ hT1 (by decide : 3≠0)).trans hu
  have hu1 := hT1.trans huT
  have hu0 := hT0.trans_le huT
  have hl : 1≤Real.log u := by rw [le_log_iff_exp_le hu0]; linarith [exp_one_lt_three]
  let b := 1+1/Real.log u
  have hb : 1<b := lt_add_of_pos_right _ (one_div_pos.mpr (by linarith))
  have hb2 : b≤2 := by dsimp [b]; linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hl]
  have ht0 : 0<τ := hT0.trans_le ht
  have h₁ := truncated χ hu0 hb ht0
  have h₂ := shift χ (x:=u) (a:=a) (b:=b) (T:=τ) (H:=D*T*Real.log (3*q*(T+3))^2) (V:=D*T*Real.log (3*q*(T+3))^2)
    hu1 (by linarith) (by linarith) hb ht0 (by positivity) (by positivity) Z
    (fun z => by
      rw [hz]; constructor
      · rintro ⟨hr,h1,hi,hl⟩; exact ⟨⟨hr.le,(h1.trans hb).le⟩,hi,fun e => by simp [e] at h1,hl⟩
      · rintro ⟨hr,hi,he,hz⟩; exact ⟨lt_of_le_of_ne hr.1 (fun e => (VA z hr.1 (hr.2.trans hb2) hi (Or.inl e.symm)).1 hz),
          lt_of_not_ge (fun e => LFunction_ne_zero_of_one_le_re χ (.inr he) e hz),hi,hz⟩)
    (fun z h => by obtain ⟨hr,h1,hi,hl⟩ := (hz z).mp h; exact ⟨hr,h1.trans hb,lt_of_le_of_ne hi (fun e => (VA z hr.le (by linarith) hi (Or.inr e)).1 hl)⟩)
    (fun z hl hr hi => (VA z hl (hr.trans hb2) hi.le (Or.inr hi)).2)
    (fun z hr hi => (VA z hr.ge (by linarith) hi (Or.inl hr)).2)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (raw χ u b τ) _).trans
  change ‖rampSum χ u-raw χ u b τ‖+‖raw χ u b τ-nativeModel χ Z u‖≤_
  apply (add_le_add h₁ h₂).trans
  have hxb : u^b ≤ 3*u := by
    dsimp [b]; rw [rpow_add hu0,rpow_one,rpow_def_of_pos hu0,mul_one_div,div_self (by linarith : Real.log u≠0)]
    nlinarith only [mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le hu0.le]
  have hxa : u^a ≤ u^(55/64:ℝ) := rpow_le_rpow_of_exponent_le hu1 ha'
  have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hlog0 := log_nonneg (one_le_mul_of_one_le_of_one_le (show 1≤(3:ℝ)*q by linarith) (show 1≤T+3 by linarith))
  have hlog : Real.log (3*(q:ℝ)*(T+3)) ≤ 2*Real.log u := by
    have hp : 3*(q:ℝ)*(T+3) ≤ u^2 := by
      calc _ ≤ (3*T)*(2*T) := by gcongr <;> linarith
           _ ≤ u^2 := by
             have ht' : (3*T)≤u := by nlinarith only [hu,hT0.le,mul_le_mul_of_nonneg_right hT2 hT0.le]
             have ht'' : 2*T≤u := by linarith
             exact (mul_le_mul ht' ht'' (by positivity) hu0.le).trans_eq (sq u).symm
    simpa [log_pow] using log_le_log (by positivity : 0<3*(q:ℝ)*(T+3)) hp
  have hτ : τ≤2*T := by linarith
  have he : b*6/(b-1) ≤ 12*Real.log u := by
    rw [show b-1=1/Real.log u by dsimp [b]; ring,div_div_eq_mul_div,div_one]
    nlinarith only [mul_le_mul_of_nonneg_right hb2 (by linarith : 0≤Real.log u)]
  have h3 : 72*(Real.log u)*(u^2/T) ≤ 72*(Real.log u)^2*(u^2/T) := by gcongr; nlinarith
  have hcut : u*(2*(b*6/(b-1)*u^b)/τ) ≤ 72*(Real.log u)*(u^2/T) := by
    calc _ ≤ u*(2*((12*Real.log u)*(3*u))/T) := by gcongr
         _ = _ := by ring
  let V := D*T*Real.log (3*q*(T+3))^2
  have hV : V ≤ D*T*(2*Real.log u)^2 := by dsimp [V]; gcongr
  have hhor : 2*(V*(u^b*u)/(τ*τ))*(b-a) ≤ 48*D*Real.log u^2*(u^2/T) := by
    calc _ ≤ 2*((D*T*(2*Real.log u)^2)*((3*u)*u)/(T*T))*2 := by gcongr <;> linarith
         _ = _ := by field_simp; ring
  have hv : (V*(u^a*u)/a)*(2*τ) ≤ 32*D*Real.log u^2*(u^2/T) := by
    rw [show 32*D*Real.log u^2*(u^2/T)=32*D*Real.log u^2*u^2/T by ring,le_div_iff₀ hT0]
    calc _ ≤ ((D*T*(2*Real.log u)^2)*(u^(55/64:ℝ)*u)/(1/2))*(2*(2*T))*T := by gcongr <;> linarith
         _ = 32*D*Real.log u^2*u*(T^3*u^(55/64:ℝ)) := by ring
         _ ≤ 32*D*Real.log u^2*u*(u^(9/64:ℝ)*u^(55/64:ℝ)) := by gcongr
         _ = _ := by rw [←rpow_add hu0]; norm_num; ring
  change _+(2*(V*_/_)*(b-a)+(V*_/_)*(2*τ))≤_
  nlinarith only [hcut,h3,hhor,hv]
end GreenRamp

namespace GreenRamp
open Complex ArithmeticFunction GlobalTheory.Lin
def normalTerm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (u : ℝ) (g : ℂ→ℂ) (z : ℂ) :=
  (ord χ z:ℂ)*g z*((u:ℂ)^z/z)
theorem native_sharp : ∃ K : ℝ, 0<K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (T : ℝ), 5≤T → (q:ℝ)≤T → ∃ a τ : ℝ, ∃ Z : Finset ℂ,
    54/64≤a ∧ a≤55/64 ∧ T≤τ ∧ τ≤T+1 ∧
    (∀ z : ℂ, z∈Z ↔ a<z.re ∧ z.re<1 ∧ |z.im|≤τ ∧ LFunction χ z=0) ∧
    ∀ u : ℝ, T≤u → T^3≤u-u*step T → T^3≤(u-u*step T)^(9/64:ℝ) →
    ‖(∑ n∈Icc 1 ⌊u⌋₊, (Λ n:ℂ)*χ (n:ZMod q)) -
      ((if χ=1 then (u:ℂ) else 0)- ∑ z∈Z, normalTerm χ u (zeroMultiplier T) z)‖ ≤ K*Real.log u^2*(u/Real.sqrt T) := by
  obtain ⟨K,hK,H⟩ := native_raw
  refine ⟨2*K+3,by positivity,?_⟩
  intro q _ χ T hT hq
  obtain ⟨a,τ,Z,ha,hb,ht,ht',hz,H⟩ := H q χ T hT hq
  refine ⟨a,τ,Z,ha,hb,ht,ht',hz,?_⟩
  intro u hu hv hg
  let h := u*step T
  let v := u-h
  have T0 : 0<T := by linarith
  have u0 : 0<u := by linarith
  have hs := Real.sqrt_pos.mpr T0
  have hs2 : 2≤Real.sqrt T := (Real.le_sqrt (by norm_num : (0:ℝ)≤2) T0.le).mpr (by linarith)
  have hd : h=u/Real.sqrt T := by simp [h,step,max_eq_right hs2,div_eq_mul_inv]
  have h₁ : 1≤h := by rw [hd,one_le_div hs]; exact (Real.sqrt_le_self_iff.mpr (.inr (by linarith))).trans hu
  have hh := zero_lt_one.trans_le h₁
  have v1 : 1≤v := (one_le_pow₀ (by linarith : 1≤T)).trans hv
  have vu : v≤u := by dsimp [v]; linarith
  have v0 := zero_lt_one.trans_le v1
  have Lv := Real.log_nonneg v1
  have Lvu := Real.log_le_log v0 vu
  have L : 1≤Real.log u := by rw [Real.le_log_iff_exp_le u0]; linarith [Real.exp_one_lt_three]
  have hsq : h^2=u^2/T := by rw [hd,div_pow,Real.sq_sqrt T0.le]
  let P := ∑ n∈Icc 1 ⌊u⌋₊, coeff χ n
  let S := ∑ z∈Z, normalTerm χ u (zeroMultiplier T) z
  let M : ℂ := if χ=1 then (u:ℂ) else 0
  have q1 := H u (hv.trans vu) (hg.trans (Real.rpow_le_rpow v0.le vu (by norm_num)))
  have q2 : ‖rampSum χ v-nativeModel χ Z v‖≤K*Real.log u^2*h^2 := by
    rw [hsq]; apply (H v hv hg).trans; gcongr
  rw [←hsq] at q1
  have cut := unsmooth χ v1 hh.le
  rw [show v+h=u by dsimp [v]; ring] at cut
  have err : ‖(h:ℂ)*P-(nativeModel χ Z u-nativeModel χ Z v)‖≤(2*K+2)*Real.log u^2*h^2 := by
    rw [show (h:ℂ)*P-(nativeModel χ Z u-nativeModel χ Z v)=(rampSum χ u-nativeModel χ Z u)-
      (rampSum χ v-nativeModel χ Z v)-(rampSum χ u-rampSum χ v-(h:ℂ)*P) by ring]
    apply ((norm_sub_le ..).trans (add_le_add (norm_sub_le ..) le_rfl)).trans
    have cut' := cut.trans (mul_le_mul_of_nonneg_right (by linarith : h+1≤2*h) (show 0≤h*Real.log u by positivity))
    change ‖_‖+‖_‖+‖_‖≤_
    nlinarith only [q1,q2,cut',mul_le_mul_of_nonneg_right (le_self_pow₀ L (by decide : 2≠0)) (sq_nonneg h)]
  let m : ℂ := if χ=1 then (u:ℂ)-h/2 else 0
  have nz : (h:ℂ)≠0 := by exact_mod_cast hh.ne'
  have e : (nativeModel χ Z u-nativeModel χ Z v)/(h:ℂ)=m-S := by
    have princ : ((if χ=1 then (u:ℂ)^2/2 else 0)-(if χ=1 then (v:ℂ)^2/2 else 0))/(h:ℂ)=m := by
      by_cases hχ : χ=1
      · simp only [hχ,if_true,m,v,ofReal_sub]; field_simp; ring
      · simp [hχ,m]
    unfold nativeModel
    rw [show ((if χ=1 then (u:ℂ)^2/2 else 0)-_ - ((if χ=1 then (v:ℂ)^2/2 else 0)-_))/(h:ℂ) =
      (((if χ=1 then (u:ℂ)^2/2 else 0)-(if χ=1 then (v:ℂ)^2/2 else 0))/(h:ℂ))-
      ((∑ z∈Z, (ord χ z:ℂ)*riesz u z)-(∑ z∈Z, (ord χ z:ℂ)*riesz v z))/(h:ℂ) by unfold ord; ring,princ]
    congr 1
    rw [←sum_sub_distrib,sum_div]
    apply sum_congr rfl; intro z hm
    have sec := back_secant (T:=T) u0 (show 0<z.re by linarith [((hz z).mp hm).1])
    change (ord χ z*riesz u z-ord χ z*riesz v z)/(h:ℂ)=_
    simp only [normalTerm,←mul_sub,mul_div_assoc,riesz,v,h,sec,mul_assoc]
  have he : ‖P-(m-S)‖≤(2*K+2)*Real.log u^2*h := by
    rw [←e,show P-_ = ((h:ℂ)*P-(nativeModel χ Z u-nativeModel χ Z v))/(h:ℂ) by field_simp,
      norm_div,norm_real,Real.norm_of_nonneg hh.le,div_le_iff₀ hh]
    exact err.trans_eq (by ring)
  have dm : ‖m-M‖≤h := by
    by_cases hχ : χ=1
    · simp [M,m,hχ,norm_real,abs_of_pos hh]; linarith
    · simp [M,m,hχ,hh.le]
  have pe : (∑ n∈Icc 1 ⌊u⌋₊, (Λ n:ℂ)*χ (n:ZMod q))=P := by simp [P,coeff,mul_comm]
  rw [pe,←hd]
  change ‖P-(M-S)‖≤_
  rw [show P-(M-S)=(P-(m-S))+(m-M) by ring]
  apply (norm_add_le ..).trans ((add_le_add he dm).trans ?_)
  nlinarith only [le_mul_of_one_le_left hh.le (one_le_pow₀ L (n:=2))]
end GreenRamp

namespace GreenRamp
open Complex ArithmeticFunction GlobalTheory.Lin GreenShort
private theorem high_norm {T : ℝ} {z : ℂ} (hT : 5≤T) (h : T≤|z.im|) (hz : 0≤z.re) :
    ‖zeroMultiplier T z‖ ≤ 2/Real.sqrt T := by
  obtain ⟨ha,hb⟩ := step_bounds T
  have T0 : 0<T := by linarith
  have hs := Real.sqrt_pos.mpr T0
  have hs2 : 2≤Real.sqrt T := (Real.le_sqrt (by norm_num : (0:ℝ)≤2) T0.le).mpr (by linarith)
  have he : ‖((1-step T:ℝ):ℂ)^(z+1)‖≤1 := by
    rw [norm_cpow_eq_rpow_re_of_pos (by linarith)]
    apply Real.rpow_le_one (by linarith) (by linarith); simp; linarith
  have den : T≤‖z+1‖ := h.trans (by simpa using abs_im_le_norm (z+1))
  rw [zeroMultiplier,integral_cpow (.inl (by linarith : -1<z.re)),ofReal_one,one_cpow,
    norm_div,norm_div,norm_real,Real.norm_of_nonneg ha.le]
  have hb' := (norm_sub_le (1:ℂ) _).trans (add_le_add (le_of_eq norm_one) he)
  calc _ ≤ (1+1)/T/step T := by gcongr
       _ = _ := by rw [step,max_eq_right hs2]; field_simp; nlinarith [Real.sq_sqrt T0.le]
theorem native_trim : ∃ C : ℝ, 0<C ∧ ∀ (η : ℝ) (hη : η ≤ 1/8),
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), ∀ T : ℝ, 5≤T → (q:ℝ)≤T →
    ∀ u : ℝ, T≤u → T^3≤u-u*step T → T^3≤(u-u*step T)^(9/64:ℝ) → T^4≤u^η →
      ‖(∑ n∈Icc 1 ⌊u⌋₊, ((Λ n:ℝ):ℂ)*χ (n:ZMod q)) -
        ((if χ=1 then (u:ℂ) else 0) - ∑ z∈fixedZeros χ η T hη, normalTerm χ u (zeroMultiplier T) z)‖ ≤
      C*(Real.log u^2*(u/Real.sqrt T)) := by
  classical
  obtain ⟨C,hC,H⟩ := native_sharp
  obtain ⟨D,hD,box⟩ := GreenDisk.precise_count
  refine ⟨C+16*D,by positivity,?_⟩
  intro η hη q _ χ T hT hq
  obtain ⟨a,τ,S,ha,hb,ht,ht',hS,hs⟩ := H q χ T hT hq
  let R := fixedZeros χ η T hη
  have sub : R⊆S := by
    intro z hz
    obtain ⟨hl,hr,hi,hz⟩ := mem_fixedZeros.mp hz
    exact (hS z).mpr ⟨by linarith,hr,hi.trans ht,hz⟩
  intro u hTu hu hv he
  have T0 : 0<T := by linarith
  have u0 : 0<u := by linarith
  have hsqrt := Real.sqrt_pos.mpr T0
  have sqrtT : Real.sqrt T≤T := Real.sqrt_le_self_iff.mpr (.inr (by linarith))
  have L : 1≤Real.log u := by rw [Real.le_log_iff_exp_le u0]; linarith [Real.exp_one_lt_three]
  obtain ⟨hf,hct⟩ := box q χ (T+1) (by linarith)
  let f := normalTerm χ u (zeroMultiplier T)
  let W := 2/Real.sqrt T*(u/T)
  have sw (z : ℂ) (hz : z∈S\R) : ‖f z‖≤(ord χ z:ℝ)*W := by
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hz
    obtain ⟨hl,hr,hi,hz⟩ := (hS z).mp hm
    have hx : 0≤z.re := by linarith
    rw [show f z=(ord χ z:ℂ)*(zeroMultiplier T z*((u:ℂ)^z/z)) by dsimp [f,normalTerm]; ring,
      norm_mul,norm_natCast,norm_mul,norm_div,norm_cpow_eq_rpow_re_of_pos u0]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    by_cases high : T≤|z.im|
    · apply mul_le_mul (high_norm hT high hx) _ (by positivity) (by positivity)
      apply div_le_div₀ (by positivity) _ T0 (high.trans (abs_im_le_norm z))
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤u) hr.le
    have low : z.re≤1-η := le_of_not_ge fun e => hn (mem_fixedZeros.mpr ⟨e,hr,(lt_of_not_ge high).le,hz⟩)
    have hden : (1:ℝ)/2≤‖z‖ := (show 1/2≤z.re by linarith).trans (re_le_norm z)
    apply (mul_le_of_le_one_left (by positivity) (zeroMultiplier_norm hx)).trans
    apply (div_le_div₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤u) low) (by norm_num : 0<(1/2:ℝ)) hden).trans
    have pow : T*Real.sqrt T ≤ u^η := by
      apply le_trans _ he
      calc _ ≤ T^2 := by rw [sq]; gcongr
           _ ≤ T^4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    dsimp [W]
    field_simp
    calc _ ≤ u^(1-η)*u^η := by nlinarith only [mul_le_mul_of_nonneg_left pow (Real.rpow_nonneg u0.le (1-η))]
         _ = _ := by rw [←Real.rpow_add u0]; simp
  have incl : S\R⊆hf.toFinset := by
    intro z hz
    obtain ⟨hl,hr,hi,hz⟩ := (hS z).mp (mem_sdiff.mp hz).1
    exact hf.mem_toFinset.mpr ⟨by linarith,hr,hi.trans ht',hz⟩
  have mass := (sum_le_sum_of_subset_of_nonneg incl (f:=fun z=>(ord χ z:ℝ)) (by intros; positivity)).trans hct
  have qpos : 0<(q:ℝ) := by exact_mod_cast NeZero.pos q
  have logbd : Real.log (3*q*(T+1))≤4*Real.log u := by
    rw [show 4*Real.log u=Real.log (u^4) by rw [Real.log_pow]; norm_num]
    apply Real.log_le_log (by positivity)
    calc _ ≤ 3*u*(2*u) := by gcongr <;> linarith
         _ ≤ u^4 := by nlinarith only [mul_le_mul_of_nonneg_right (show 6≤u^2 by nlinarith [sq_nonneg (u-2)]) (sq_nonneg u)]
  have q1 : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have log0 : 0≤Real.log (3*q*(T+1)) := Real.log_nonneg (by nlinarith [mul_le_mul_of_nonneg_left (show 1≤T+1 by linarith) (show 0≤(q:ℝ) by positivity)])
  have log2 := logbd.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ L (by decide : 2≠0)) (by norm_num : (0:ℝ)≤4))
  have rem : ‖∑ z∈S\R,f z‖≤16*D*Real.log u^2*(u/Real.sqrt T) := by
    apply (norm_sum_le ..).trans ((sum_le_sum sw).trans ?_)
    rw [←sum_mul]
    have W0 : 0≤W := by dsimp [W]; positivity
    refine (mul_le_mul_of_nonneg_right mass W0).trans ?_
    calc _ ≤ D*(2*T)*(4*Real.log u^2)*W := by
           gcongr <;> linarith
         _ = _ := by dsimp [W]; field_simp; ring
  have diff := sum_sdiff sub (f:=f)
  have gain := hs u hTu hu hv
  let P := (∑ n∈Icc 1 ⌊u⌋₊, (Λ n:ℂ)*χ (n:ZMod q))-(if χ=1 then (u:ℂ) else 0)
  rw [sub_sub_eq_add_sub,←sub_add_eq_add_sub]
  change ‖P + ∑ z∈R,f z‖ ≤ _ 
  have ga : ‖P+∑ z∈S,f z‖ ≤ C*Real.log u^2*(u/Real.sqrt T) := by simpa only [P,f,sub_sub_eq_add_sub,sub_add_eq_add_sub] using gain
  rw [show P+∑ z∈R,f z=(P+∑ z∈S,f z)-∑ z∈S\R,f z by rw [←diff]; abel]
  exact (norm_sub_le ..).trans ((add_le_add ga rem).trans_eq (by ring))
end GreenRamp

namespace GreenRamp
open Complex ArithmeticFunction GreenShort
theorem native_formula {η B : ℝ} (hη : 0<η) (hη' : η ≤ 1/8) (hB : 100≤B) (hBη : 4≤B*η) :
    ∀ᶠ T : ℝ in atTop, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      (q:ℝ) ≤ T → ∀ u : ℝ, T^B≤u → u≤T^(2*B) →
      ‖(∑ n∈Icc 1 ⌊u⌋₊, ((Λ n:ℝ):ℂ)*χ (n:ZMod q)) -
        ((if χ=1 then (u:ℂ) else 0) - ∑ z∈fixedZeros χ η T hη', normalTerm χ u (zeroMultiplier T) z)‖ ≤ u/T^(9/20:ℝ) := by
  obtain ⟨C,hC,H⟩ := native_trim
  let A := C*(2*B)^2
  have hA : 0≤A := by dsimp [A]; positivity
  have hlog := ((isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ)<1/20 by norm_num)).const_mul_left A).bound
    (c:=1) (by norm_num)
  filter_upwards [hlog,eventually_ge_atTop (5:ℝ)] with T hl hT
  intro q hq χ hqT
  have E := H η hη' q χ T hT hqT
  intro u hu hu'
  have hT0 : 0<T := by linarith
  have hT1 : 1≤T := by linarith
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have huT : T≤u := (by simpa using Real.rpow_le_rpow_of_exponent_le hT1 (show 1≤B by linarith) : T≤T^B).trans hu
  have hu0 : 0<u := hT0.trans_le huT
  have hlog1 : 1≤Real.log T := by rw [Real.le_log_iff_exp_le hT0]; linarith [Real.exp_one_lt_d9]
  have hbudget : A * Real.log T^2 ≤ T^(1/20:ℝ) := by
    simpa [Real.norm_eq_abs,Real.rpow_two,abs_of_nonneg hA,abs_of_nonneg (mul_nonneg hA (sq_nonneg (Real.log T))),abs_of_nonneg (Real.rpow_nonneg hT0.le _)] using hl
  have hL := Real.log_le_log hu0 hu'
  rw [Real.log_rpow hT0] at hL
  have hw : T^(B-1)≤u-u*step T := by
    rw [Real.rpow_sub hT0,Real.rpow_one]
    apply (div_le_div_of_nonneg_right hu hT0.le).trans
    apply (div_le_div_of_nonneg_left hu0.le (by norm_num : (0:ℝ)<2) (by linarith : 2≤T)).trans
    linarith only [mul_le_mul_of_nonneg_left (step_bounds T).2 hu0.le]
  have hv : T^3 ≤ (u-u*step T)^(9/64:ℝ) := by exact_mod_cast transfer_power hT1 hw (by norm_num : (0:ℝ)≤9/64) (by linarith : (3:ℝ)≤(B-1)*(9/64))
  have he : T^4 ≤ u^η := by exact_mod_cast transfer_power hT1 hu hη.le hBη
  have hu2 : T^3≤u-u*step T := by exact_mod_cast (Real.rpow_le_rpow_of_exponent_le hT1 (show 3≤B-1 by linarith)).trans hw
  apply (E u huT hu2 hv he).trans
  have hlog0 : 0≤Real.log u := Real.log_nonneg (by linarith)
  apply le_trans (b:=(A*Real.log T^2)*(u/Real.sqrt T))
  · calc _ ≤ C*((2*B*Real.log T)^2*(u/Real.sqrt T)) := by gcongr
         _ = _ := by dsimp [A]; ring
  apply (mul_le_mul_of_nonneg_right hbudget (show 0≤u/Real.sqrt T by positivity)).trans_eq
  rw [eq_div_iff (Real.rpow_pos_of_pos hT0 _).ne',div_eq_mul_inv]
  calc _ = (T^(1/20:ℝ)*T^(9/20:ℝ))*(u*(Real.sqrt T)⁻¹) := by ring
       _ = _ := by rw [←Real.rpow_add hT0,show (1/20:ℝ)+9/20=1/2 by norm_num,←Real.sqrt_eq_rpow]; field_simp
end GreenRamp

namespace GreenShort
open Complex ArithmeticFunction
section
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
noncomputable def primeSum (u : ℝ) : ℂ :=
  ∑ n∈(Icc 1 ⌊u⌋₊).filter Nat.Prime, (Real.log (n:ℝ):ℂ)*χ (n:ZMod q)
private theorem prime_power_error {u : ℝ} (hu : 1≤u) :
    ‖primeSum χ u - ∑ n∈Icc 1 ⌊u⌋₊, ((Λ n:ℝ):ℂ)*χ (n:ZMod q)‖ ≤
      Chebyshev.psi u - Chebyshev.theta u := by
  classical
  have he : primeSum χ u = ∑ n∈(Icc 1 ⌊u⌋₊).filter Nat.Prime, ((Λ n:ℝ):ℂ)*χ (n:ZMod q) := by
    exact sum_congr rfl (fun n hn => by rw [vonMangoldt_apply_prime (mem_filter.mp hn).2])
  let S : ℂ := ∑ n∈Icc 1 ⌊u⌋₊, ((Λ n:ℝ):ℂ)*χ (n:ZMod q)
  have hΨ : ‖primeSum χ u-S‖ ≤ Chebyshev.psi u - Chebyshev.theta u := by
    rw [he,norm_sub_rev]
    dsimp [S]
    rw [←sum_filter_add_sum_filter_not (Icc 1 ⌊u⌋₊) Nat.Prime,add_sub_cancel_left]
    apply (norm_sum_le _ _).trans
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
    have hI : Ioc 0 ⌊u⌋₊ = Icc 1 ⌊u⌋₊ := by ext n; simp; omega
    rw [hI]
    refine sum_le_sum fun n _ => ?_
    rw [norm_mul,norm_real,Real.norm_of_nonneg vonMangoldt_nonneg]
    exact mul_le_of_le_one_right vonMangoldt_nonneg (χ.norm_le_one _)
  exact hΨ
private theorem prime_powers {B : ℝ} (hB : 100≤B) :
    ∀ᶠ T : ℝ in atTop, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (u : ℝ), T^B≤u →
      ‖primeSum χ u-∑ n∈Icc 1 ⌊u⌋₊,((Λ n:ℝ):ℂ)*χ (n:ZMod q)‖ ≤ u/T := by
  obtain ⟨D,hD⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  filter_upwards [eventually_ge_atTop (max D 2)] with T hT q _ χ u hu
  have hT2 := (le_max_right D 2).trans hT
  have hT0 : 0<T := by linarith
  have u1 : 1≤u := (Real.one_le_rpow (by linarith : 1≤T) (by linarith : 0≤B)).trans hu
  have u0 : 0≤u := by linarith
  have hh : T^2≤u^(1/2:ℝ) := by exact_mod_cast transfer_power (by linarith : 1≤T) hu (by norm_num : (0:ℝ)≤1/2) (by linarith : (2:ℝ)≤B*(1/2))
  rw [←Real.sqrt_eq_rpow] at hh
  apply ((prime_power_error χ u1).trans (hD u)).trans
  rw [le_div_iff₀ hT0]
  have fact : D*T≤Real.sqrt u := (by nlinarith only [mul_le_mul_of_nonneg_right ((le_max_left D 2).trans hT) hT0.le] : D*T≤T^2).trans hh
  nlinarith only [mul_le_mul_of_nonneg_right fact (Real.sqrt_nonneg u),Real.sq_sqrt u0]
private theorem zero_sum_primitive
    (η T u : ℝ) (hη : η≤1/8) :
    letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    (∑ z∈fixedZeros χ η T hη,GreenRamp.normalTerm χ u (GreenRamp.zeroMultiplier T) z)=
      ∑ z∈fixedZeros χ.primitiveCharacter η T hη,GreenRamp.normalTerm χ.primitiveCharacter u (GreenRamp.zeroMultiplier T) z := by
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hh {z:ℂ} (ha : 1-η ≤ z.re) (hb : z.re<1) :=
    GreenLevel.zero_order χ.conductor_dvd_level χ.primitiveCharacter (s:=z) (by linarith) (fun e=>by simp [e] at hb)
  apply sum_congr
  · ext z
    simp only [mem_fixedZeros]
    change (_ ∧ _ ∧ _ ∧ χ.LFunction z=0) ↔ (_ ∧ _ ∧ _ ∧ χ.primitiveCharacter.LFunction z=0)
    constructor
    · rintro ⟨ha,hb,ht,hz⟩
      have h := (hh ha hb).1; rw [changeLevel_primitiveCharacter] at h
      exact ⟨ha,hb,ht,h.mp hz⟩
    · rintro ⟨ha,hb,ht,hz⟩
      have h := (hh ha hb).1; rw [changeLevel_primitiveCharacter] at h
      exact ⟨ha,hb,ht,h.mpr hz⟩
  · intro z hz
    obtain ⟨ha,hb,_,_⟩ := mem_fixedZeros.mp hz
    have h := (hh ha hb).2; rw [changeLevel_primitiveCharacter] at h
    simp only [GreenRamp.normalTerm,h]
end
/-- For every character and every endpoint in the range, the prime prefix is modeled by
the primitive character's zeros in the same closed rectangle at height T. -/
theorem prime_closed_model {η B : ℝ} (hη : 0<η) (hη' : η≤1/8) (hB : 100≤B) (hBη : 4≤B*η) :
    ∀ᶠ T : ℝ in atTop, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
      (q:ℝ)≤T → ∀ u : ℝ, T^B≤u → u≤T^(2*B) →
      ‖primeSum χ u - ((if χ=1 then (u:ℂ) else 0) -
        ∑ z∈fixedZeros χ.primitiveCharacter η T hη', GreenRamp.normalTerm χ.primitiveCharacter u (GreenRamp.zeroMultiplier T) z)‖ ≤
        3*(u/T^(9/20:ℝ)) := by
  filter_upwards [GreenRamp.native_formula hη hη' hB hBη,prime_powers hB,eventually_ge_atTop (1:ℝ)] with T H HP hT
  intro q _ χ hq u hu hb
  haveI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  rw [←zero_sum_primitive χ]
  have h := H q χ hq u hu hb
  have h0 : 0≤u := (Real.rpow_nonneg (by linarith : 0≤T) B).trans hu
  have h1 : T^(9/20:ℝ)≤T := by simpa using Real.rpow_le_rpow_of_exponent_le hT (by norm_num : (9/20:ℝ)≤1)
  have he := (HP q χ u hu).trans (div_le_div_of_nonneg_left h0 (Real.rpow_pos_of_pos (by linarith) _) h1)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add he h).trans
    (by linarith [div_nonneg h0 (Real.rpow_nonneg (by linarith : 0≤T) (9/20:ℝ))]))
end GreenShort

namespace GreenPrefixTransfer
open intervalIntegral
def partialSum (w : ℕ → ℂ) (x : ℝ) := ∑ n ∈ Icc 0 ⌊x⌋₊, w n
theorem weighted (w : ℕ → ℂ) {a b E : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (F P g : ℝ → ℂ)
    (hF : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ F x)
    (hP : ∀ x ∈ Set.Icc a b, HasDerivAt P (g x) x)
    (hd : ContinuousOn (deriv F) (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (hE : ∀ x ∈ Set.Icc a b, ‖partialSum w x-P x‖ ≤ E) :
    ‖(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, F n * w n) - ∫ x in a..b, F x*g x‖ ≤
      E * (‖F a‖ + ‖F b‖ + ∫ x in a..b, ‖deriv F x‖) := by
  have hFc : ContinuousOn F (Set.Icc a b) := fun x hx => (hF x hx).continuousAt.continuousWithinAt
  have hPc : ContinuousOn P (Set.Icc a b) := fun x hx => (hP x hx).continuousAt.continuousWithinAt
  have hdi : IntegrableOn (deriv F) (Set.Icc a b) volume := hd.integrableOn_Icc
  have disc := sum_mul_eq_sub_sub_integral_mul w ha hab hF hdi
  rw [← intervalIntegral.integral_of_le hab] at disc
  change (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, F n*w n) =
    F b*partialSum w b-F a*partialSum w a-∫ x in a..b, deriv F x*partialSum w x at disc
  have cont := integral_deriv_mul_eq_sub_of_hasDerivAt (u:=F) (v:=P)
    (by rwa [Set.uIcc_of_le hab]) (by rwa [Set.uIcc_of_le hab])
    (fun x hx => (hF _ (by rw [min_eq_left hab,max_eq_right hab] at hx; exact Set.Ioo_subset_Icc_self hx)).hasDerivAt)
    (fun x hx => hP _ (by rw [min_eq_left hab,max_eq_right hab] at hx; exact Set.Ioo_subset_Icc_self hx))
    (hd.intervalIntegrable_of_Icc hab) (hg.intervalIntegrable_of_Icc hab)
  have i1 : IntervalIntegrable (fun x => deriv F x*P x) volume a b := (hd.mul hPc).intervalIntegrable_of_Icc hab
  have i2 : IntervalIntegrable (fun x => F x*g x) volume a b := (hFc.mul hg).intervalIntegrable_of_Icc hab
  rw [intervalIntegral.integral_add i1 i2] at cont
  have i3 : IntervalIntegrable (fun x => deriv F x*partialSum w x) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (integrableOn_mul_sum_Icc w ha hdi)
  let d := fun x => partialSum w x - P x
  have Id : IntervalIntegrable (fun x => deriv F x*d x) volume a b := by
    simpa [d,mul_sub] using i3.sub i1
  have deq : (∫ x in a..b, deriv F x*d x) = (∫ x in a..b, deriv F x*partialSum w x) -
      ∫ x in a..b, deriv F x*P x := by simp only [d,mul_sub,intervalIntegral.integral_sub i3 i1]
  have Eq : (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, F n*w n) - (∫ x in a..b, F x*g x) =
      F b*d b - F a*d a - ∫ x in a..b, deriv F x*d x := by
    rw [deq,disc]; dsimp [d]; linear_combination -cont
  have hInt : ‖∫ x in a..b, deriv F x*d x‖ ≤ (∫ x in a..b, ‖deriv F x‖)*E := by
    apply (intervalIntegral.norm_integral_le_integral_norm hab).trans
    rw [← intervalIntegral.integral_mul_const]
    apply integral_mono_on hab Id.norm ((hd.intervalIntegrable_of_Icc hab).norm.mul_const E)
    intro x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hE x hx) (norm_nonneg _)
  rw [Eq]
  calc
    _ ≤ (‖F b*d b‖ + ‖F a*d a‖) + ‖∫ x in a..b, deriv F x*d x‖ :=
      (norm_sub_le ..).trans (add_le_add (norm_sub_le ..) le_rfl)
    _ ≤ (‖F b‖*E+‖F a‖*E) + (∫ x in a..b, ‖deriv F x‖)*E := by
      simp only [norm_mul]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hE _ (Set.right_mem_Icc.mpr hab)) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (hE _ (Set.left_mem_Icc.mpr hab)) (norm_nonneg _))) hInt
    _ = _ := by ring
end GreenPrefixTransfer

namespace GreenShort
open Complex GlobalTheory.Lin
def primeCoeff {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  if n.Prime then (Real.log (n:ℝ):ℂ)*χ (n:ZMod q) else 0
section
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
private theorem partialSum_prime (x : ℝ) :
    GreenPrefixTransfer.partialSum (primeCoeff χ) x = primeSum χ x := by
  unfold GreenPrefixTransfer.partialSum primeCoeff primeSum
  rw [← sum_filter]
  congr 1
def zeroSlope (T x : ℝ) (z : ℂ) : ℂ :=
  ((ord χ z:ℂ)*GreenRamp.zeroMultiplier T z) * (x:ℂ)^(z-1)
private theorem zeroTerm_deriv
    (T : ℝ) {x : ℝ} (hx : 0 < x) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun y => GreenRamp.normalTerm χ y (GreenRamp.zeroMultiplier T) z) (zeroSlope χ T x z) x := by
  have h := (hasDerivAt_ofReal_cpow_const hx.ne' hz).div_const z
  simpa [GreenRamp.normalTerm,zeroSlope,mul_div_cancel_left₀ _ hz] using h.const_mul ((ord χ z:ℂ)*GreenRamp.zeroMultiplier T z)
def zeroProfile (η T : ℝ)
    (hη : η≤1/8) (x : ℝ) : ℂ :=
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  (if χ=1 then 1 else 0) - ∑ z ∈ fixedZeros χ.primitiveCharacter η T hη,
    zeroSlope χ.primitiveCharacter T x z
end
theorem prime_weighted_model {η B : ℝ} (hη : 0 < η) (hη' : η ≤ 1/8)
    (hB : 100 ≤ B) (hBη : 4 ≤ B*η) :
    ∀ᶠ T : ℝ in atTop, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q:ℝ)≤T →
    ∀ (a b : ℝ), T^B≤a → a≤b → b≤T^(2*B) → ∀ (F : ℝ → ℂ),
    (∀ x ∈ Set.Icc a b, DifferentiableAt ℝ F x) → ContinuousOn (deriv F) (Set.Icc a b) →
    ‖(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, F n * primeCoeff χ n) -
      ∫ x in a..b, F x * zeroProfile χ η T hη' x‖ ≤
      3*(b/T^(9/20:ℝ)) * (‖F a‖ + ‖F b‖ + ∫ x in a..b, ‖deriv F x‖) := by
  filter_upwards [prime_closed_model hη hη' hB hBη, eventually_gt_atTop (1:ℝ)] with T H hT
  intro q _ χ hq a b ha hab hb F hF hdF
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  let ψ := χ.primitiveCharacter
  let Z := fixedZeros ψ η T hη'
  let P := fun x : ℝ => (if χ=1 then (x:ℂ) else 0) - ∑ z ∈ Z, GreenRamp.normalTerm ψ x (GreenRamp.zeroMultiplier T) z
  have hx {x : ℝ} (h : x ∈ Set.Icc a b) : 0 < x :=
    (Real.rpow_pos_of_pos (by linarith : 0<T) B).trans_le (ha.trans h.1)
  have hz (z : ℂ) (h : z ∈ Z) : z ≠ 0 := by
    have hh := (mem_fixedZeros.mp h).1
    rintro rfl; norm_num at hh; linarith
  apply GreenPrefixTransfer.weighted (primeCoeff χ) (hx (Set.left_mem_Icc.mpr hab)).le hab F P
    (zeroProfile χ η T hη') hF _ hdF
  · apply ContinuousOn.sub
    · exact continuousOn_const
    · apply continuousOn_finsetSum
      intro z _
      apply continuousOn_const.mul
      intro y hy
      exact ((continuousAt_cpow_const (ofReal_mem_slitPlane.mpr (hx hy))).comp
        continuous_ofReal.continuousAt).continuousWithinAt
  · intro x h
    rw [partialSum_prime]
    exact (H q χ hq x (ha.trans h.1) (h.2.trans hb)).trans (by gcongr; exact h.2)
  · intro x h
    have hmain : HasDerivAt (fun y : ℝ => if χ=1 then (y:ℂ) else 0) (if χ=1 then 1 else 0) x := by
      by_cases hh : χ=1
      · simpa [hh] using (hasDerivAt_id x).ofReal_comp
      · simpa only [if_neg hh] using (hasDerivAt_const x (0:ℂ))
    exact hmain.sub (HasDerivAt.fun_sum (fun z h' => zeroTerm_deriv ψ T (hx h) (hz z h')))
end GreenShort

namespace GreenPeriodicTransfer

variable {m : ℕ} [NeZero m]
section
variable (f : (ZMod m)ˣ → ℂ)
def coefficient (χ : DirichletCharacter ℂ m) :=
  (∑ u, f u * χ ((u:ZMod m)⁻¹)) / (m.totient:ℂ)
theorem expansion (v : (ZMod m)ˣ) :
    ∑ χ : DirichletCharacter ℂ m, coefficient f χ * χ v = f v := by
  have hφ : (m.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos m)).ne'
  simp only [coefficient, div_mul_eq_mul_div, ← sum_div]
  rw [div_eq_iff hφ]
  simp_rw [sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum]
  simp only [sum_char_inv_mul_char_eq ℂ (Units.isUnit _), Units.val_inj, mul_ite, mul_zero]
  simp
theorem coefficient_bound {C : ℝ} (h : ∀ u, ‖f u‖≤C)
    (χ : DirichletCharacter ℂ m) : ‖coefficient f χ‖ ≤ C := by
  rw [coefficient,norm_div,Complex.norm_natCast,div_le_iff₀ (by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos m))]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _ : (ZMod m)ˣ, C := sum_le_sum fun u _ => by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans (h u)
    _ = _ := by simp [ZMod.card_units_eq_totient,mul_comm]
end
end GreenPeriodicTransfer

section
open Complex GlobalTheory.Lin GreenFamilyDetector GreenProjectedInverse
namespace GreenShort
def charLabel {m : ℕ} (χ : DirichletCharacter ℂ m) (z : ℂ) : ZeroLabel :=
  ⟨χ.conductor, ⟨χ.primitiveCharacter, χ.primitiveCharacter_isPrimitive⟩, z⟩
def liftTo (M : ℕ) (a : ZeroLabel) : DirichletCharacter ℂ M :=
  if h : a.1∣M then lifted a h else 1
theorem mem_charLabel {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) (z : ℂ)
    {η T : ℝ} (hη : η≤1/8) (hm : (m:ℝ)≤T) :
    charLabel χ z ∈ zeroLabels T (1-η) T (by linarith) ↔
      (have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
       z∈fixedZeros χ.primitiveCharacter η T hη) := by
  classical
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hq : χ.conductor∈Icc 1 ⌊T⌋₊ := mem_Icc.mpr ⟨NeZero.one_le,Nat.le_floor
    ((show (χ.conductor:ℝ) ≤ m by exact_mod_cast Nat.le_of_dvd (NeZero.pos m) χ.conductor_dvd_level).trans hm)⟩
  simp only [charLabel,zeroLabels,mem_sigma,mem_univ,true_and,hq]
  change z∈(if h:χ.conductor=0 then ∅ else _) ↔ _
  rw [dif_neg χ.conductor_ne_zero]
  rfl
theorem lift_charLabel {m M : ℕ} (hm : m∣M) (χ : DirichletCharacter ℂ m) (z : ℂ) :
    liftTo M (charLabel χ z) = changeLevel hm χ := by
  change (if h:χ.conductor∣M then changeLevel h χ.primitiveCharacter else 1)=_
  rw [dif_pos (χ.conductor_dvd_level.trans hm),changeLevel_trans _ χ.conductor_dvd_level hm,changeLevel_primitiveCharacter]
theorem lift_eq_iff_label {m M : ℕ} [NeZero M] (hm : m∣M)
    (χ : DirichletCharacter ℂ m) (a : ZeroLabel) (ha : a.1∣M) :
    changeLevel hm χ = liftTo M a ↔ a=charLabel χ a.2.2 := by
  rcases a with ⟨q,φ,z⟩
  change q∣M at ha
  simp only [liftTo,dif_pos ha,lifted]
  constructor
  · intro h
    have hc := congrArg conductor h
    simp only [conductor_changeLevel] at hc
    have hφ : φ.val.conductor=q := φ.property
    have hq : q=χ.conductor := hφ.symm.trans hc.symm
    subst q
    have he : φ.val=χ.primitiveCharacter := by
      apply changeLevel_injective ha
      rw [changeLevel_trans χ.primitiveCharacter χ.conductor_dvd_level hm,changeLevel_primitiveCharacter] at *
      exact h.symm
    obtain ⟨φ,hφ⟩ := φ
    cases he
    rfl
  · intro h
    have e := congrArg (liftTo M) h
    rw [lift_charLabel hm] at e
    simpa only [liftTo, dif_pos ha,lifted] using e.symm
end GreenShort
open Complex GlobalTheory.Lin GreenFamilyDetector GreenProjectedInverse
open scoped Classical
namespace GreenShort
theorem unit_ortho {M : ℕ} [NeZero M] (χ ψ : DirichletCharacter ℂ M) :
    (∑ u : (ZMod M)ˣ, χ u * ψ ((u:ZMod M)⁻¹))/(M.totient:ℂ) = if χ=ψ then 1 else 0 := by
  classical
  have hφ : (M.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos M)).ne'
  have h := gauss_units (χ*ψ⁻¹) (1 : AddChar (ZMod M) ℂ)
  simp [MulChar.mul_apply,MulChar.inv_apply] at h
  simp [ZMod.inv_coe_unit]
  rw [← h]
  by_cases he : χ=ψ
  · subst ψ
    simp [gaussSum_one_one,Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,hφ]
  · rw [gaussSum_one_right (mt mul_inv_eq_one.mp he),zero_div,if_neg he]
section
variable {M m : ℕ} [NeZero M] [NeZero m]
section
variable (hm : m∣M) (χ : DirichletCharacter ℂ m) {η T : ℝ} (hη : η≤1/8) (hmT : (m:ℝ)≤T) (hd : ∀ a∈zeroLabels T (1-η) T (by linarith), a.1∣M)
include hm χ η T hη hmT hd
private theorem filter_roots :
    ((zeroLabels T (1-η) T (by linarith)).filter fun a => changeLevel hm χ=liftTo M a) =
      (have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
       (fixedZeros χ.primitiveCharacter η T hη).image (charLabel χ)) := by
  classical
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  ext a
  rw [mem_filter,mem_image]
  constructor
  · rintro ⟨ha,he⟩
    have h := (lift_eq_iff_label hm χ a (hd a ha)).mp he
    exact ⟨a.2.2,(mem_charLabel χ _ hη hmT).mp (h ▸ ha),h.symm⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨(mem_charLabel χ _ hη hmT).mpr hz,(lift_charLabel hm χ z).symm⟩
theorem profile_fibre (x : ℝ) :
    zeroProfile χ η T hη x = (if χ=1 then 1 else 0) -
      ∑ a∈zeroLabels T (1-η) T (by linarith), if changeLevel hm χ=liftTo M a then
        rootWeight T a*(x:ℂ)^(a.2.2-1) else 0 := by
  classical
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  dsimp only [zeroProfile]
  apply congrArg (fun y : ℂ => (if χ=1 then 1 else 0)-y)
  rw [←sum_filter,filter_roots hm χ hη hmT hd,sum_image]
  · apply sum_congr rfl
    intro z _
    simp [zeroSlope,rootWeight,charLabel,GreenFamilyDetector.multiplicity,χ.conductor_ne_zero]
  · intro a _ b _ h; exact congrArg (fun c : ZeroLabel => c.2.2) h
end
end
end GreenShort
open Complex GlobalTheory.Lin GreenFamilyDetector GreenProjectedInverse
open scoped Classical
namespace GreenShort
section
variable {M : ℕ} [NeZero M]
private def unitMean (f : (ZMod M)ˣ → ℂ) : ℂ :=
  (∑ u, f u)/(M.totient:ℂ)
private theorem unitMean_sub (f g : (ZMod M)ˣ → ℂ) :
    unitMean (fun u => f u-g u) = unitMean f-unitMean g := by
  unfold unitMean
  rw [sum_sub_distrib,sub_div]
private theorem mean_distribute {α : Type*} (s : Finset α)
    (c : α → ℂ) (f : α → (ZMod M)ˣ → ℂ) :
    unitMean (fun u => ∑ a∈s,c a*f a u) = ∑ a∈s, c a*unitMean (f a) := by
  unfold unitMean
  rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro a _
  rw [←mul_sum,mul_div_assoc]
end
section
variable {M m : ℕ} [NeZero M] [NeZero m] (hm : m∣M)
include M m hm
theorem haar_profile
    (χ : DirichletCharacter ℂ m) {η T X : ℝ} (hη : η≤1/8) (hmT : (m:ℝ)≤T) (hX : 1<X)
    (hd : ∀ a∈zeroLabels T (1-η) T (by linarith), a.1∣M)
    (hr : ∀ a∈zeroLabels T (1-η) T (by linarith), realPart a≤1) {x : ℝ} (hx : 0<x) :
    (∑ u : (ZMod M)ˣ, (changeLevel hm χ) u * (1+eval (Atom.value x u)
      (rootSeries T hX (zeroLabels T (1-η) T (by linarith)) hd hr)))/(M.totient:ℂ) =
      zeroProfile χ η T hη x := by
  let S := zeroLabels T (1-η) T (show 0<1-η by linarith)
  let A := changeLevel hm χ
  let c := fun (a : ZeroLabel) => rootWeight T a*(x:ℂ)^(a.2.2-1)
  let W := rootSeries T hX S hd hr
  have hroot (u : (ZMod M)ˣ) : eval (Atom.value x u) W =
      -(∑ a∈S, c a * liftTo M a ((u:ZMod M)⁻¹)) := by
    rw [rootSeries_value T hX S hd hr hx,←sum_attach S (fun a => c a * liftTo M a ((u:ZMod M)⁻¹)),←sum_neg_distrib]
    apply sum_congr rfl
    intro a _
    simp only [c,liftTo,dif_pos (hd a a.property)]
    ring
  have ho := unit_ortho A 1
  simp only [MulChar.one_apply (Units.isUnit _), ZMod.inv_coe_unit, mul_one] at ho
  change unitMean (fun u : (ZMod M)ˣ => A u*(1+eval (Atom.value x u) W)) = _
  simp_rw [hroot,←sub_eq_add_neg,mul_sub,mul_one,mul_sum,mul_left_comm (A _)]
  rw [unitMean_sub,mean_distribute,profile_fibre hm χ hη hmT hd]
  unfold unitMean
  simp_rw [unit_ortho]
  simpa [A,c,S, mul_ite] using congrArg (fun t : ℂ => t - ∑ a ∈ S,
    if A=liftTo M a then c a else 0) ho
theorem haar_zeroProfile
    (f : (ZMod m)ˣ → ℂ) {η T X : ℝ} (hη : η≤1/8) (hmT : (m:ℝ)≤T) (hX : 1<X)
    (hd : ∀ a∈zeroLabels T (1-η) T (by linarith), a.1∣M)
    (hr : ∀ a∈zeroLabels T (1-η) T (by linarith), realPart a≤1) {x : ℝ} (hx : 0<x) :
    ∑ χ : DirichletCharacter ℂ m, GreenPeriodicTransfer.coefficient f χ * zeroProfile χ η T hη x =
      (∑ u : (ZMod M)ˣ, f (ZMod.unitsMap hm u) * (1+eval (Atom.value x u)
        (rootSeries T hX (zeroLabels T (1-η) T (by linarith)) hd hr)))/(M.totient:ℂ) := by
  let S := zeroLabels T (1-η) T (show 0<1-η by linarith)
  let W := rootSeries T hX S hd hr
  let c := GreenPeriodicTransfer.coefficient f
  let g := fun (χ : DirichletCharacter ℂ m) (u : (ZMod M)ˣ) => changeLevel hm χ u*(1+eval (Atom.value x u) W)
  have e (χ : DirichletCharacter ℂ m) : unitMean (g χ)=zeroProfile χ η T hη x := haar_profile hm χ hη hmT hX hd hr hx
  simp_rw [←e]
  rw [←mean_distribute univ c g]
  unfold unitMean
  congr 1; apply sum_congr rfl
  intro u _
  dsimp only [g]
  simp_rw [←mul_assoc]
  rw [←sum_mul]
  congr 1
  convert GreenPeriodicTransfer.expansion f (ZMod.unitsMap hm u) using 2 with χ
  rw [changeLevel_eq_cast_of_dvd, ZMod.unitsMap_val]
end
end GreenShort
end

namespace GreenMellin
open Complex Set intervalIntegral
def test (A : ℝ → ℝ) (t u x : ℝ) := (A x:ℂ)*oscillation t u x
theorem test_control {X a b p : ℝ} (hX : 0<X) (ha : X≤a) (hab : a≤b)
    (hp : 0≤p) (t u : ℝ) :
    let F := test (amplitude p X) t u
    (∀ x ∈ Icc a b, DifferentiableAt ℝ F x) ∧ ContinuousOn (deriv F) (Icc a b) ∧
    ‖F a‖+‖F b‖+(∫ x in a..b, ‖deriv F x‖) ≤ 3+(b/X)*|t|+b*|u| := by
  let A := amplitude p X
  let f := oscillation t u
  let F := test A t u
  let D := |t|/X+|u|
  have hpos {x : ℝ} (hx : x∈Icc a b) := hX.trans_le (ha.trans hx.1)
  have hA {x : ℝ} (hx : x∈Icc a b) := amp_bounds hp hX (ha.trans hx.1)
  have hf (x : ℝ) (hx : 0<x) := (amp_deriv p X hx).ofReal_comp.mul (oscillation_hasDerivAt t u hx)
  have hcd : ContDiffOn ℝ 1 F (Set.Ioi 0) := by
    have hlog : ContDiffOn ℝ 1 Real.log (Set.Ioi 0) := Real.contDiffOn_log.mono (show Set.Ioi (0:ℝ) ⊆ {0}ᶜ by intro x hx; exact hx.ne')
    have : ContDiff ℝ 1 ((↑) : ℝ → ℂ) := ofRealCLM.contDiff
    change ContDiffOn ℝ 1 (fun x : ℝ => (Real.exp (p*(Real.log X-Real.log x)):ℂ)*Complex.exp ((t*Real.log x+u*x:ℝ)*I)) (Set.Ioi 0)
    fun_prop
  have hF : ContinuousOn (deriv F) (Icc a b) := (hcd.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).mono
    fun _ hx => hpos hx
  refine ⟨fun x hx => (hf x (hpos hx)).differentiableAt,hF,?_⟩
  have hnorm (x : ℝ) : ‖F x‖=A x := by simp [F,A,test,amplitude,oscillation,norm_exp,abs_of_pos (Real.exp_pos _)]
  have Dpos : 0≤D := by dsimp [D]; positivity
  let g := fun x => x*D-A x
  have hg (x : ℝ) (hx : 0<x) := ((hasDerivAt_id x).mul_const D).sub (amp_deriv p X hx)
  have hI : (∫ x in a..b, ‖deriv F x‖) ≤ g b-g a := by
    apply integral_le_sub_of_hasDeriv_right_of_le hab
      (fun x hx => (hg x (hpos hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hg x (hpos ⟨hx.1.le,hx.2.le⟩)).hasDerivWithinAt) (hF.norm.integrableOn_Icc)
    intro x hx
    have hh : x∈Icc a b := ⟨hx.1.le,hx.2.le⟩
    have x0 := hpos hh
    have hn : ‖f x‖=1 := by simp [f,oscillation,norm_exp]
    rw [show deriv F x = _ from (hf x x0).deriv]
    apply (norm_add_le ..).trans
    simp only [norm_mul,norm_real,Real.norm_eq_abs,norm_I,
      show ‖oscillation t u x‖=1 from hn,one_mul,mul_one,abs_neg,
      abs_of_nonneg (hA hh).1,abs_of_nonneg (mul_nonneg (div_nonneg hp x0.le) (hA hh).1)]
    have hfreq : |t/x+u|≤D := (abs_add_le ..).trans (by
      dsimp [D]; rw [abs_div,abs_of_pos x0]; gcongr; exact ha.trans hh.1)
    linarith only [mul_le_of_le_one_left (abs_nonneg (t/x+u)) (hA hh).2,hfreq]
  change _ ≤ _ at hI
  dsimp only [g] at hI
  change ‖F a‖+‖F b‖+_ ≤ _
  rw [hnorm,hnorm]
  have he : b*D = (b/X)*|t|+b*|u| := by dsimp [D]; ring
  have hA0 := hX.trans_le ha
  nlinarith only [hI,(hA (left_mem_Icc.mpr hab)).2,mul_nonneg hA0.le Dpos,he]
end GreenMellin

namespace GreenShort
open Complex GreenPeriodicTransfer GreenMellin
def unitValue {q : ℕ} (H : (ZMod q)ˣ → ℂ) (n : ℕ) : ℂ :=
  if hn : n.Coprime q then H (ZMod.unitOfCoprime n hn) else 0
theorem unitValue_expansion {q : ℕ} [NeZero q] (H : (ZMod q)ˣ → ℂ) (n : ℕ) :
    ∑ χ : DirichletCharacter ℂ q, coefficient H χ * χ (n:ZMod q) = unitValue H n := by
  by_cases hn : n.Coprime q
  · rw [unitValue,dif_pos hn]
    simpa only [ZMod.coe_unitOfCoprime] using expansion H (ZMod.unitOfCoprime n hn)
  · have ha : ¬ IsUnit (n:ZMod q) := by rwa [ZMod.isUnit_iff_coprime]
    simp [unitValue,hn, fun χ : DirichletCharacter ℂ q => MulChar.map_nonunit χ ha]
theorem periodic_prime_model {η B : ℝ} (hη : 0 < η) (hη' : η ≤ 1/8)
    (hB : 100 ≤ B) (hBη : 4 ≤ B*η) :
    ∀ᶠ T : ℝ in atTop, ∀ (q : ℕ) [NeZero q], (q:ℝ)≤T → ∀ (a b : ℝ), T^B≤a → a≤b →
    b≤T^(2*B) → ∀ (F : ℝ → ℂ), (∀ x ∈ Set.Icc a b, DifferentiableAt ℝ F x) →
    ContinuousOn (deriv F) (Set.Icc a b) → ∀ (H : (ZMod q)ˣ → ℂ) (C : ℝ), 0≤C → (∀ x, ‖H x‖≤C) →
    ‖(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, F n * (if n.Prime then (Real.log (n:ℝ):ℂ) * unitValue H n else 0)) -
      ∑ χ : DirichletCharacter ℂ q, coefficient H χ * ∫ x in a..b, F x*zeroProfile χ η T hη' x‖ ≤
      C * (q.totient * (3*(b/T^(9/20:ℝ))*(‖F a‖+‖F b‖+∫ x in a..b, ‖deriv F x‖))) := by
  filter_upwards [prime_weighted_model hη hη' hB hBη] with T hT
  intro q _ hq a b ha hab hb F hF hd H C hC hH
  let E := 3*(b/T^(9/20:ℝ))*(‖F a‖+‖F b‖+∫ x in a..b, ‖deriv F x‖)
  have he (n : ℕ) :
      F n * (if n.Prime then (Real.log (n:ℝ):ℂ) * unitValue H n else 0) =
      ∑ χ : DirichletCharacter ℂ q, coefficient H χ * (F n*primeCoeff χ n) := by
    by_cases hn : n.Prime
    · simp only [if_pos hn,primeCoeff,← unitValue_expansion,mul_sum]
      apply sum_congr rfl; intro χ _; ring
    · simp [hn,primeCoeff]
  simp_rw [he]
  rw [sum_comm,← sum_sub_distrib]
  simp_rw [← mul_sum, ← mul_sub]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _ : DirichletCharacter ℂ q, C*E := sum_le_sum fun χ _ => by
      rw [norm_mul]
      exact mul_le_mul (coefficient_bound H hH χ) (hT q χ hq a b ha hab hb F hF hd) (norm_nonneg _) hC
    _ = _ := by simp [E,← Nat.card_eq_fintype_card,card_eq_totient_of_hasEnoughRootsOfUnity,mul_left_comm]
end GreenShort

namespace GreenShort
open Complex GreenProjectedInverse GreenFamilyDetector
open scoped Classical
theorem sum_weighted_integral {ι : Type*} [Fintype ι] {a b : ℝ} (hab : a≤b)
    (c : ι → ℂ) (g : ι → ℝ → ℂ) (hg : ∀ i, ContinuousOn (g i) (Set.Icc a b)) :
    (∑ i, c i*∫ x in a..b, g i x) = ∫ x in a..b, ∑ i, c i*g i x := by
  simp_rw [←intervalIntegral.integral_const_mul]
  exact (intervalIntegral.integral_finsetSum fun i _ =>
    ((continuousOn_const.mul (hg i)).intervalIntegrable_of_Icc hab)).symm
theorem integral_haar_zeroProfile {M m : ℕ} [NeZero M] [NeZero m] (hm : m∣M)
    (H : (ZMod m)ˣ → ℂ) {η T X : ℝ} (hη : η≤1/8) (hmT : (m:ℝ)≤T) (hX : 1<X)
    (hd : ∀ z∈zeroLabels T (1-η) T (by linarith), z.1∣M)
    (hr : ∀ z∈zeroLabels T (1-η) T (by linarith), realPart z≤1)
    {a b : ℝ} (ha : 0<a) (hab : a≤b) (F : ℝ → ℂ) (hF : ContinuousOn F (Set.Icc a b)) :
    (∑ χ : DirichletCharacter ℂ m, GreenPeriodicTransfer.coefficient H χ * ∫ x in a..b, F x*zeroProfile χ η T hη x) =
      ∫ x in a..b, F x*((∑ u : (ZMod M)ˣ, H (ZMod.unitsMap hm u)*(1+eval (Atom.value x u)
        (rootSeries T hX (zeroLabels T (1-η) T (by linarith)) hd hr)))/(M.totient:ℂ)) := by
  rw [sum_weighted_integral hab (GreenPeriodicTransfer.coefficient H)
    (fun χ x => F x*zeroProfile χ η T hη x)]
  · apply intervalIntegral.integral_congr; intro x hx
    rw [Set.uIcc_of_le hab] at hx
    dsimp only
    rw [←haar_zeroProfile hm H hη hmT hX hd hr (ha.trans_le hx.1),mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · intro χ
    apply hF.mul
    apply continuousOn_const.sub
    apply continuousOn_finsetSum
    intro z _
    apply continuousOn_const.mul
    intro x hx
    exact ((continuousAt_cpow_const (ofReal_mem_slitPlane.mpr (ha.trans_le hx.1))).comp
      continuous_ofReal.continuousAt).continuousWithinAt
end GreenShort

namespace GreenMinor
open Real LeanLab.PNTPort.Vinogradov LeanLab.PNTPort.LargeSieve
private def residueWeight {q : ℕ} (M : ℝ) (v : ZMod q) : ℝ :=
  (if v=0 then M else 0) + 2*q*((v.val:ℝ)⁻¹+((-v).val:ℝ)⁻¹)
section
variable {q : ℕ} [NeZero q]
private theorem residue_one (M : ℝ) (hm : 0<M) (t : ℤ) (x : ℝ)
    (hc : |x-(t:ℝ)/q| *M ≤ 1) : G M x ≤ residueWeight M (t:ZMod q) := by
  have hq : 0<(q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  let z := t - q*round x
  have hmod : (z:ZMod q) = t := by simp [z]
  by_cases hzero : (t:ZMod q)=0
  · simpa [residueWeight,hzero] using G_le M x
  let g := G M x
  have hg : 0≤g := G_nonneg hm.le _
  have hdx : g*dist0 x ≤ 1/2 := by
    by_cases h : dist0 x=0
    · simp [h]
    have hd := lt_of_le_of_ne (dist0_nonneg x) (Ne.symm h)
    have hh : G M x*(2*dist0 x) ≤ 1 := (le_div_iff₀ (by positivity : 0<2*dist0 x)).mp
      (G_le_inv (Y:=M) (lt_of_le_of_ne (dist0_nonneg _) (Ne.symm h)))
    dsimp [g]; linarith
  have ha : |(z:ℝ)| ≤ q*(dist0 x + |x-(t:ℝ)/q|) := by
    have he : (z:ℝ) = (q:ℝ)*((x-round x) + ((t:ℝ)/q-x)) := by
      dsimp [z]; push_cast; field_simp; ring
    rw [he,abs_mul,abs_of_pos hq,dist0,abs_sub_comm x ((t:ℝ)/q)]
    gcongr; exact abs_add_le _ _
  have bound : g*|(z:ℝ)| ≤ 2*q := by
    have he := mul_le_mul_of_nonneg_left ha hg
    have hu := (mul_le_mul_of_nonneg_left (G_le M x) (abs_nonneg (x-(t:ℝ)/q))).trans hc
    change |x-(t:ℝ)/q| *g ≤ 1 at hu
    nlinarith only [he,mul_le_mul_of_nonneg_left hdx hq.le,mul_le_mul_of_nonneg_left hu hq.le,hq]
  let v : ZMod q := t
  have hp : 0<(v.val:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero v).mp hzero)
  have hn : 0<((-v).val:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero (-v)).mp (neg_ne_zero.mpr hzero))
  have hmin : min (v.val:ℝ) ((-v).val:ℝ) ≤ |(z:ℝ)| := by
    have h := ZMod.natAbs_min_of_le_div_two q v.valMinAbs z (v.coe_valMinAbs.trans hmod.symm) v.natAbs_valMinAbs_le
    rw [←Nat.cast_min,ZMod.neg_val,if_neg hzero,←ZMod.valMinAbs_natAbs_eq_min]
    exact (Nat.cast_le (α:=ℝ) |>.mpr h).trans_eq (by rw [Nat.cast_natAbs, Int.cast_abs])
  have h := (le_div_iff₀ (lt_min hp hn)).mpr ((mul_le_mul_of_nonneg_left hmin hg).trans bound)
  rw [residueWeight,if_neg hzero,zero_add]
  apply h.trans
  rw [div_eq_mul_inv]
  gcongr
  rcases le_total (v.val:ℝ) ((-v).val:ℝ) with h|h
  · rw [min_eq_left h]; exact le_add_of_nonneg_right (by positivity)
  · rw [min_eq_right h]; exact le_add_of_nonneg_left (by positivity)
private theorem harmonic_residues :
    (∑ v : ZMod q, (v.val:ℝ)⁻¹) ≤ 1+log q := by
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    change (∑ v : Fin (n+1), ((v:ℕ):ℝ)⁻¹) ≤ _
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (i:ℝ)⁻¹),sum_range_succ']
    simp only [Nat.cast_zero,inv_zero,add_zero]
    have H := harmonic_le_one_add_log n
    rw [harmonic] at H
    push_cast at H ⊢
    have hl : log (n:ℝ) ≤ log ((n:ℝ)+1) := by simpa using log_le_of_le (Nat.le_succ n)
    linarith only [H,hl]
private theorem sum_residueWeight (M : ℝ) :
    ∑ v : ZMod q, residueWeight M v ≤ M+4*q*(1+log q) := by
  simp only [residueWeight,sum_add_distrib,←mul_sum]
  have H := Equiv.sum_comp (Equiv.neg (ZMod q)) (fun v : ZMod q => (v.val:ℝ)⁻¹)
  change (∑ x : ZMod q, ((-x).val:ℝ)⁻¹) = _ at H
  rw [H]
  simp only [sum_ite_eq',mem_univ,if_true]
  nlinarith [mul_le_mul_of_nonneg_left (harmonic_residues (q:=q)) (Nat.cast_nonneg (α:=ℝ) q)]
end
private theorem count_residues {q K : ℕ} [NeZero q] (a : ZMod q) (hu : IsUnit a) (j : ℕ)
    (f : ZMod q → ℝ) (hf : ∀ v, 0≤f v) :
    (∑ k ∈ Icc 1 K, f (a*((j:ZMod q)-k))) ≤ ((K:ℝ)/q+1) * ∑ v, f v := by
  let g (k : ℕ) := (k/q, a*((j:ZMod q)-k))
  have inj : Set.InjOn g (Icc 1 K : Finset ℕ) := by
    intro x _ y _ h
    have h1 : x/q=y/q := congrArg Prod.fst h
    have h2 := hu.mul_left_cancel (show a*((j:ZMod q)-x)=a*((j:ZMod q)-y) from congrArg Prod.snd h)
    have he : (x:ZMod q)=(y:ZMod q) := sub_right_inj.mp h2
    have hm := (ZMod.natCast_eq_natCast_iff x y q).mp he
    simpa [Nat.mod_add_div] using congrArg₂ (·+·) hm (congrArg (q*·) h1)
  have sub : (Icc 1 K).image g ⊆ range (K/q+1) ×ˢ (univ : Finset (ZMod q)) := by
    rintro v hv
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp hk).2)),mem_univ _⟩
  have h := sum_le_sum_of_subset_of_nonneg (f:=fun v : ℕ × ZMod q => f v.2) sub (fun v _ _ => hf _)
  rw [sum_image inj, sum_product] at h
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ] at h
  exact h.trans (mul_le_mul_of_nonneg_right (add_le_add_left (Nat.cast_div_le (α:=ℝ)) 1) (sum_nonneg fun i _ => hf i))
/-- A geometric-sum row on a hyperbolic block, uniformly up to its product cutoff. -/
theorem rational_row {q N M K : ℕ} (hq : 0<q) (hM : 0<M) (hMK : M*K≤N)
    {a : ℤ} (ha : IsCoprime a (q:ℤ)) {α : ℝ} (he : |α-(a:ℝ)/q| * N ≤ 1)
    {j : ℕ} (hj : j≤K) :
    ∑ k ∈ Icc 1 K, G M (α*((j:ℝ)-k)) ≤ ((K:ℝ)/q+1)*(M+4*q*(1+log q)) := by
  letI : NeZero q := ⟨hq.ne'⟩
  have hm : (0:ℝ)<M := Nat.cast_pos.mpr hM
  have hu : IsUnit (a:ZMod q) := by
    have h := ha.map (Int.castRingHom (ZMod q))
    exact isCoprime_zero_right.mp (by simpa using h)
  have bound (k : ℕ) (hk : k ∈ Icc 1 K) :
      G M (α*((j:ℝ)-k)) ≤ residueWeight (q:=q) M ((a:ZMod q)*((j:ZMod q)-(k:ZMod q))) := by
    let t : ℤ := a*((j:ℤ)-k)
    have ha' : |(j:ℝ)-k| ≤ K := by
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) j,Nat.cast_nonneg (α:=ℝ) k,
        (Nat.cast_le (α:=ℝ)).mpr hj,(Nat.cast_le (α:=ℝ)).mpr (mem_Icc.mp hk).2]
    have hprod : |(j:ℝ)-k| * M ≤ N := by
      exact (mul_le_mul_of_nonneg_right ha' hm.le).trans (by exact_mod_cast (Nat.mul_comm K M).le.trans hMK)
    have heq : α*((j:ℝ)-k)-(t:ℝ)/q=(α-(a:ℝ)/q)*((j:ℝ)-k) := by dsimp [t]; push_cast; ring
    have := residue_one M hm t (α*((j:ℝ)-k)) (by
      rw [heq,abs_mul,mul_assoc]
      exact (mul_le_mul_of_nonneg_left hprod (abs_nonneg _)).trans he)
    simpa only [t,Int.cast_mul,Int.cast_sub,Int.cast_natCast] using this
  apply (sum_le_sum bound).trans
  have hf (v : ZMod q) : 0 ≤ residueWeight M v := by unfold residueWeight; split_ifs <;> positivity
  exact (count_residues _ hu j _ hf).trans (mul_le_mul_of_nonneg_left (sum_residueWeight M) (by positivity))
end GreenMinor

namespace GreenMinor
open Matrix Real LeanLab.PNTPort.Vinogradov LeanLab.PNTPort.LargeSieve
open scoped Matrix.Norms.L2Operator
theorem gram_block (A b : ℕ → ℝ) (N M : ℕ) (α : ℝ) {W : ℝ} (hW₀ : 0 ≤ W)
    (hW : ∀ j ∈ Icc 1 (N/M), ∑ k ∈ Icc 1 (N/M), G M (α*((j:ℝ)-k)) ≤ W) :
    ‖∑ m ∈ Ioc M (M+M), ∑ k ∈ Icc 1 (N/m), ((A m*b k:ℝ):ℂ)*e ((m*k:ℕ)*α)‖^2 ≤
      (∑ m ∈ Ioc M (M+M), A m^2)*(∑ k ∈ Icc 1 (N/M), b k^2)*W := by
  let D := Ioc M (M+M)
  let K := Icc 1 (N/M)
  let H (m k : ℕ) := if m*k ≤ N then e ((m*k:ℕ)*α) else 0
  let F : Matrix K D ℂ := fun k m => H m k
  let v := (EuclideanSpace.equiv D ℂ).symm (fun m => ((A m : ℝ):ℂ))
  have entries (j k : K) : ‖(F*Fᴴ) j k‖ ≤ G M (α*((j:ℝ)-k)) := by
    let s := D.filter (fun m => m*(j:ℕ) ≤ N ∧ m*(k:ℕ) ≤ N)
    have he : (F*Fᴴ) j k = ∑ m ∈ s, e (m*(α*((j:ℝ)-k))) := by
      rw [mul_apply]
      change (∑ m : D, H m j * star (H m k)) = _
      rw [sum_coe_sort D (fun m => H m j * star (H m k))]
      dsimp only [s]
      rw [sum_filter]
      apply sum_congr rfl; intro m hm
      by_cases hj : m*(j:ℕ) ≤ N <;> by_cases hk : m*(k:ℕ) ≤ N <;> simp [H,hj,hk,e_mul_conj]
      congr 1; ring
    rw [he]
    dsimp [s,D]
    rw [filter_Ioc_eq _ _ _ _ (mem_Icc.mp j.property).1 (mem_Icc.mp k.property).1]
    apply (norm_sum_Ioc_e_le _ _ _).trans; apply G_mono; exact_mod_cast min_le_left _ _
  have rows (j : K) : ∑ k, ‖(F*Fᴴ) j k‖ ≤ W := by
    apply (sum_le_sum fun k _ => entries j k).trans
    rw [sum_coe_sort K (fun k => G M (α*((j:ℝ)-k)))]; exact hW j j.property
  have hb := pow_le_pow_left₀ (norm_nonneg _) (F.l2_opNorm_mulVec v) 2
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq] at hb
  have hv : (∑ m : D, ‖v m‖^2) = ∑ m ∈ D, A m^2 := by
    change (∑ m : D, ‖(A m:ℂ)‖^2) = _
    simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using (sum_coe_sort D (fun m => A m^2))
  rw [hv] at hb
  have hG := hb.trans (mul_le_mul_of_nonneg_right
    (GreenWeakSieve.norm_sq_of_gram_rows F hW₀ rows) (sum_nonneg fun _ _ => sq_nonneg _))
  have heq : ∑ m ∈ D, ∑ k ∈ Icc 1 (N/m), ((A m*b k:ℝ):ℂ)*e ((m*k:ℕ)*α)
      = ∑ k : K, (b k:ℂ) * (F.mulVec v) k := by
    simp only [mulVec, dotProduct, mul_sum]
    rw [sum_comm (s:=univ) (t:=univ)]
    change _ = ∑ m : D, ∑ k : K, (b k:ℂ)*(H m k*(A m:ℂ))
    rw [sum_coe_sort D (fun m => ∑ k : K, (b k:ℂ)*(H m k*(A m:ℂ)))]
    apply sum_congr rfl; intro m hm
    have hm' := mem_Ioc.mp hm
    have hf : K.filter (fun k => m*k≤N) = Icc 1 (N/m) := by
      ext k
      simp only [K,mem_filter,mem_Icc]
      rw [← Nat.mul_comm k m, ← Nat.le_div_iff_mul_le (by omega : 0 < m)]
      have := Nat.div_le_div_left (a:=N) hm'.1.le (by omega : 0 < M)
      omega
    rw [←hf,sum_filter]
    rw [sum_coe_sort K (fun k => (b k:ℂ)*(H m k*(A m:ℂ)))]
    apply sum_congr rfl; intro k _
    by_cases h : m*k ≤ N <;> simp [H,h,mul_comm,mul_left_comm,mul_assoc]
  rw [heq]
  have ht := norm_sum_le (univ:Finset K) (fun k => (b k:ℂ)*(F.mulVec v) k)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs] at ht
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun k : K => |b k|) (fun k => ‖(F.mulVec v) k‖)
  simp only [sq_abs] at hc
  have hk : (∑ k : K, b k^2) = ∑ k ∈ K, b k^2 := sum_coe_sort K (fun k => b k^2)
  rw [hk] at hc
  calc _ ≤ _ := (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans hc
       _ ≤ _ := mul_le_mul_of_nonneg_left hG (sum_nonneg fun _ _ => sq_nonneg _)
       _ = _ := by ring
end GreenMinor

namespace GreenMinor
open ArithmeticFunction Real
private theorem divisor_square (n : ℕ) : (sigma 0 n)^2 ≤ (sigma 0 * sigma 0) n := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p j hp =>
    rw [sigma_zero_apply_prime_pow hp,mul_apply,
      Nat.sum_divisorsAntidiagonal (fun x y => sigma 0 x * sigma 0 y),Nat.sum_divisors_prime_pow hp]
    calc (j+1)^2 = ∑ _k ∈ range (j+1), (j+1) := by simp [sq]
         _ ≤ _ := by
           apply sum_le_sum
           intro k hk
           have h : k ≤ j := by simpa using hk
           rw [Nat.pow_div h hp.pos,sigma_zero_apply_prime_pow hp,sigma_zero_apply_prime_pow hp]
           have hj : j=k+(j-k) := by omega
           nlinarith
  | coprime a b _ _ h ha hb =>
    rw [isMultiplicative_sigma.map_mul_of_coprime h,mul_pow,
      (isMultiplicative_sigma.mul isMultiplicative_sigma).map_mul_of_coprime h]
    exact Nat.mul_le_mul ha hb
private theorem mean_zeta (k X : ℕ) :
    (↑(∑ n ∈ Ioc 0 X, (zeta^(k+1)) n):ℝ) ≤ X*(1+Real.log X)^k := by
  induction k generalizing X with
  | zero => simp only [Nat.zero_add,pow_one,pow_zero,mul_one,sum_Ioc_zeta,le_refl]
  | succ k ih =>
    rw [pow_succ' zeta (k+1),sum_Ioc_mul_eq_sum_sum,Nat.cast_sum]
    have hL := log_natCast_nonneg X
    calc _ ≤ ∑ d ∈ Ioc 0 X, ((d:ℝ)⁻¹)*(X*(1+Real.log X)^k) := by
           apply sum_le_sum; intro d hd
           have hd0 := (mem_Ioc.mp hd).1
           rw [zeta_apply,if_neg hd0.ne',one_mul]
           apply (ih (X/d)).trans
           calc _ ≤ ((X:ℝ)/d)*(1+Real.log X)^k := by
                  apply mul_le_mul Nat.cast_div_le (pow_le_pow_left₀ (by linarith [log_natCast_nonneg (X/d)])
                    (add_le_add_right (LeanLab.PNTPort.Vinogradov.log_le_of_le (Nat.div_le_self ..)) 1) _)
                    (by positivity) (by positivity)
                _ = _ := by ring
         _ = (∑ d ∈ Icc 1 X, (d:ℝ)⁻¹)*(X*(1+Real.log X)^k) := by
            rw [←sum_mul]; congr 2
         _ ≤ _ := by
           have h := mul_le_mul_of_nonneg_right (LeanLab.HeathBrown1985.sum_inv_Icc_le_log X)
             (show 0 ≤ (X:ℝ)*(1+Real.log X)^k by positivity)
           simpa only [pow_succ,mul_assoc,mul_left_comm,mul_comm] using h
theorem divisor_coeff_mean (v K : ℕ) :
    ∑ k ∈ Icc 1 K, LeanLab.PNTPort.Vinogradov.bII v k ^ 2 ≤ K*(1+Real.log K)^3 := by
  have hζ : sigma 0 = zeta^2 := by rw [←zeta_mul_pow_eq_sigma,pow_zero_eq_zeta,sq]
  calc _ ≤ ∑ k ∈ Icc 1 K, ((((sigma 0 * sigma 0) k):ℕ):ℝ) := by
         apply sum_le_sum; intro k _
         apply le_trans _ (Nat.cast_le.mpr (divisor_square k))
         rw [Nat.cast_pow,sigma_zero_apply]
         unfold LeanLab.PNTPort.Vinogradov.bII
         split_ifs
         · rw [←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (LeanLab.PNTPort.BV.abs_gV_le v k) 2
         · simp
       _ ≤ _ := by
         rw [hζ,←pow_add,←Nat.cast_sum,show Icc 1 K=Ioc 0 K by ext; simp; omega]
         exact mean_zeta 3 K
end GreenMinor

namespace GreenMinor
open Real ArithmeticFunction LeanLab.PNTPort.Vinogradov
theorem rational_typeII {N m q u : ℕ} (hu : 0 < u) (hq : 0 < q) (hm : m ≤ N) {a : ℤ}
    (ha : IsCoprime a (q:ℤ)) {α P F : ℝ} (he : |α-(a:ℝ)/q| * m ≤ 1)
    (hP : 0 ≤ P) (hF : 0 ≤ F) (hprod : (N:ℝ)*P=F^2) (huP : (m:ℝ)/u ≤ 2*P)
    (hqP : (q:ℝ) ≤ P) (hmq : (m:ℝ)/q ≤ P) (hqN : (q:ℝ) ≤ N) :
    ‖T4 m u u α‖ ≤ 40*F*(1+Real.log N)^4 := by
  let L := 1+Real.log N
  have hL : 1 ≤ L := by simpa [L] using log_natCast_nonneg N
  have hqr := Nat.cast_pos (α:=ℝ).mpr hq
  have hur := Nat.cast_pos (α:=ℝ).mpr hu
  have hN := Nat.cast_le (α:=ℝ).mpr hm
  let J := Nat.log 2 m + 1
  have hJ : m ≤ u*2^J := (Nat.lt_pow_succ_log_self (b:=2) (by decide) m).le.trans (Nat.le_mul_of_pos_left _ hu)
  rw [T4_eq_blocks m u u α hJ]
  have hB (j : ℕ) : ‖blockII m u (u*2^j) α‖ ≤ 4*F*L^3 := by
    let M := u*2^j
    let K := m/M
    have huM : u ≤ M := Nat.le_mul_of_pos_right _ (by positivity)
    have hMr : 0 < (M:ℝ) := Nat.cast_pos.mpr (hu.trans_le huM)
    have hKM : K * M ≤ m := Nat.div_mul_le_self m M
    have hMKr := Nat.cast_le (α:=ℝ).mpr hKM
    push_cast at hMKr
    let W := ((K:ℝ)/q+1)*(M+4*q*(1+Real.log q))
    have hrow (k : ℕ) (hk : k ∈ Icc 1 K) := rational_row hq (hu.trans_le huM)
      (show M*K ≤ m by simpa [Nat.mul_comm] using hKM) ha he (mem_Icc.mp hk).2
    have hW0 : 0 ≤ W := by dsimp [W]; have := log_natCast_nonneg q; positivity
    have h := gram_block (fun n => Λ n) (bII u) m M α (W:=W) hW0 hrow
    change ‖blockII m u M α‖^2 ≤ _ at h
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 4*F*L^3)).mp
    by_cases hk : K ≤ u
    · rw [sum_bII_sq_eq_zero hk,mul_zero,zero_mul] at h
      exact h.trans (sq_nonneg _)
    have huM' := Nat.cast_le (α:=ℝ).mpr huM
    have huK' : (u:ℝ) ≤ K := by exact_mod_cast (by omega : u ≤ K)
    have hK : (K:ℝ) ≤ 2*P := (le_div_iff₀ hur).mpr (by nlinarith [mul_le_mul_of_nonneg_left huM' (Nat.cast_nonneg (α:=ℝ) K)]) |>.trans huP
    have hM : (M:ℝ) ≤ 2*P := (le_div_iff₀ hur).mpr (by nlinarith [mul_le_mul_of_nonneg_right huK' hMr.le]) |>.trans huP
    have hMKq : (K:ℝ)*M/q ≤ P := (div_le_div_of_nonneg_right hMKr hqr.le).trans hmq
    have hLq : 1+Real.log q ≤ L := add_le_add_right (log_le_log hqr hqN) 1
    have hW : W ≤ 16*P*L := by
      calc W ≤ ((K:ℝ)/q+1)*(M+4*q*L) := by dsimp [W]; gcongr
           _ = (K:ℝ)*M/q + M + 4*K*L + 4*q*L := by field_simp; ring
           _ ≤ _ := by nlinarith only [hMKq,hM,mul_le_mul_of_nonneg_right hK (by linarith : 0 ≤ L),
             mul_le_mul_of_nonneg_right hqP (by linarith : 0 ≤ L),mul_le_mul_of_nonneg_left hL hP]
    have hMNm : M ≤ m := (Nat.le_mul_of_pos_left _ (by omega : 0 < K)).trans hKM
    have hA : ∑ d ∈ Ioc M (M+M), Λ d^2 ≤ M*L^2 := by
      calc ∑ d ∈ Ioc M (M+M), Λ d^2 ≤ ∑ _d ∈ Ioc M (M+M), L^2 := by
            apply sum_le_sum; intro d hd
            apply pow_le_pow_left₀ vonMangoldt_nonneg
            apply vonMangoldt_le_log.trans
            have hdmax := (mem_Ioc.mp hd).2
            have hdn : (d:ℝ) ≤ 2*N := by exact_mod_cast (by omega : d ≤ 2*N)
            have hd0 : 0 < d := (Nat.zero_le M).trans_lt (mem_Ioc.mp hd).1
            have hN0 : (0:ℝ) < N := hMr.trans_le (by exact_mod_cast hMNm.trans hm)
            have hlog := log_le_log (Nat.cast_pos.mpr hd0) hdn
            rw [Real.log_mul (by norm_num) hN0.ne'] at hlog
            dsimp [L]; linarith [log_two_lt_d9]
           _ = M*L^2 := by simp
    have hK' : K ≤ N := (Nat.div_le_self ..).trans hm
    have hB' : ∑ k ∈ Icc 1 K, bII u k^2 ≤ K*L^3 := (divisor_coeff_mean u K).trans (by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact pow_le_pow_left₀ (by linarith [log_natCast_nonneg K]) (add_le_add_right (log_le_of_le hK') 1) _)
    calc _ ≤ _ := h
         _ ≤ ((M:ℝ)*L^2)*(K*L^3)*(16*P*L) := mul_le_mul
           (mul_le_mul hA hB' (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
           hW hW0 (by positivity)
         _ = ((K:ℝ)*M)*(16*P*L^6) := by ring
         _ ≤ (N:ℝ)*(16*P*L^6) := mul_le_mul_of_nonneg_right (hMKr.trans hN) (by positivity)
         _ = (4*F*L^3)^2 := by linear_combination 16*L^6*hprod
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun j _ => hB j)).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  have hJr : (J:ℝ) ≤ 2*L := by dsimp [J,L]; push_cast; linarith [natLog_le m,log_le_of_le hm]
  calc _ ≤ 2*L*(4*F*L^3) := mul_le_mul_of_nonneg_right hJr (by positivity)
       _ ≤ _ := by dsimp [L]; nlinarith only [mul_nonneg hF (pow_nonneg (by linarith [log_natCast_nonneg N] : 0 ≤ 1+Real.log N) 4)]
end GreenMinor

namespace GreenMinor
open Real LeanLab.PNTPort.LargeSieve LeanLab.PNTPort.Vinogradov
theorem away_geom_sum {N U : ℕ} {δ α : ℝ} (hN : 0<N) (h : Away N δ α)
    (hU : (U:ℝ)≤N^δ) (Y : ℕ → ℝ) :
    ∑ d ∈ Icc 1 U, G (Y d) (α*d) ≤ (N:ℝ)^(1-δ)*(1+log U) := by
  have hn : 0<(N:ℝ) := Nat.cast_pos.mpr hN
  have single (d : ℕ) (hd : d ∈ Icc 1 U) :
      G (Y d) (α*d) ≤ (N:ℝ)^(1-δ)*(d:ℝ)⁻¹ := by
    have hp : 0<d := (mem_Icc.mp hd).1
    have hdr : 0<(d:ℝ) := Nat.cast_pos.mpr hp
    let j := round (α*d)
    let r := Rat.divInt j (d:ℤ)
    have hden : r.den∣d := by exact_mod_cast Rat.den_dvd j (d:ℤ)
    have hrat : (r:ℝ)=(j:ℝ)/d := by simp only [r,Rat.cast_divInt,Int.cast_natCast]
    have ha := h r.den r.num r.den_pos (show (r.den:ℝ)≤N^δ from
      (Nat.cast_le.mpr ((Nat.le_of_dvd hp hden).trans (mem_Icc.mp hd).2)).trans hU) r.isCoprime_num_den
    rw [← Rat.cast_def,hrat] at ha
    have hd0 : (N:ℝ)^(-1+δ)*d ≤ dist0 (α*d) := by
      have he : dist0 (α*d) = |α-(j:ℝ)/d| * d := by
        rw [←abs_of_pos hdr,←abs_mul,abs_of_pos hdr]
        unfold dist0
        congr 1; field_simp; ring
      rw [he]
      exact mul_le_mul_of_nonneg_right ha.le hdr.le
    apply (G_le_inv (lt_of_lt_of_le (by positivity) hd0)).trans
    have he : (N:ℝ)^(1-δ)*((N:ℝ)^(-1+δ))=1 := by rw [←rpow_add hn]; ring_nf; simp
    have hz : 0 < dist0 (α*d) := lt_of_lt_of_le (by positivity) hd0
    rw [div_le_iff₀ (by positivity)]
    calc (1:ℝ) = (N:ℝ)^(1-δ)*(d:ℝ)⁻¹*((N:ℝ)^(-1+δ)*d) := by field_simp; linarith
         _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hd0,hz]) (by positivity)
  apply (sum_le_sum single).trans
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa [harmonic_eq_sum_Icc] using harmonic_le_one_add_log U
end GreenMinor

namespace GreenMinor
open Real ArithmeticFunction
open LeanLab.PNTPort.LargeSieve LeanLab.PNTPort.Vinogradov LeanLab.PNTPort.BV
open scoped ArithmeticFunction.Moebius
private theorem typeI_rows {N m D : ℕ} {δ α C : ℝ} (hN : 0<N) (h : Away N δ α)
    (hD : (D:ℝ)≤(N:ℝ)^δ) (hC : 0≤C) (f : ℕ → ℂ)
    (hf : ∀ t∈Icc 1 m, ‖f t‖ ≤ (if t≤D then C*G ((m:ℝ)/t) (α*t) else 0)) :
    ‖∑ t∈Icc 1 m,f t‖ ≤ C*((N:ℝ)^(1-δ)*(1+Real.log D)) := by
  apply (norm_sum_le ..).trans ((sum_le_sum hf).trans ?_)
  rw [←sum_filter,←mul_sum]
  apply mul_le_mul_of_nonneg_left _ hC
  apply le_trans _ (away_geom_sum hN h hD (fun t => (m:ℝ)/t))
  apply sum_le_sum_of_subset_of_nonneg
  · intro t ht; simp only [mem_filter,mem_Icc] at ht ⊢; omega
  · intro t _ _; exact G_nonneg (by positivity) _
section
variable {N : ℕ} {δ α : ℝ}
theorem small_T2 (hN : 0<N) (h : Away N δ α) (m u v : ℕ)
    (huv : ((u*v:ℕ):ℝ) ≤ (N:ℝ)^δ) :
    ‖T2 m u v α‖ ≤ Real.log m * ((N:ℝ)^(1-δ)*(1+Real.log (u*v:ℕ))) := by
  unfold T2
  have hlN := log_natCast_nonneg m
  apply typeI_rows hN h huv hlN
  intro t ht
  have ht' := mem_Icc.1 ht
  rw [← mul_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  split_ifs with h
  · have h1 := (abs_cT2_le u v t).trans (log_le_of_le ht'.2)
    have h2 := (norm_sum_e_Icc_le (m / t) t α).trans (G_floor_le m t _)
    exact mul_le_mul h1 h2 (norm_nonneg _) hlN
  · rw [cT2_eq_zero (by omega), abs_zero, zero_mul]
theorem small_T3 (hN : 0<N) (h : Away N δ α) (m v : ℕ)
    (hv : (v:ℝ) ≤ (N:ℝ)^δ) :
    ‖T3 m v α‖ ≤ 2*Real.log m * ((N:ℝ)^(1-δ)*(1+Real.log v)) := by
  unfold T3
  have hlN := log_natCast_nonneg m
  apply typeI_rows hN h hv (mul_nonneg (by norm_num) hlN)
  intro d hd
  have hd' := mem_Icc.1 hd
  split_ifs with h
  · have e1 : ∑ h ∈ Icc 1 (m / d), (((μ d : ℝ) * Real.log h : ℝ) : ℂ) * e ((d * h : ℕ) * α) =
        (μ d : ℂ) * ∑ h ∈ Icc 1 (m / d), (Real.log h : ℂ) * e ((d * h : ℕ) * α) := by
      rw [mul_sum]; refine sum_congr rfl fun h _ => ?_; push_cast; ring
    rw [e1, norm_mul]
    have hμ : ‖(μ d : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one
    have hB : ∀ k ≤ m / d, ‖∑ h ∈ Icc 1 k, e ((d * h : ℕ) * α)‖ ≤ G ((m : ℝ) / d) (α * d) := by
      intro k hk
      refine (norm_sum_e_Icc_le k d α).trans ((G_mono ?_ _))
      exact (Nat.cast_le.2 hk).trans Nat.cast_div_le
    have h2 := norm_sum_log_le' (fun h => e ((d * h : ℕ) * α)) _ (m / d) hB
    have h3 : Real.log ((m / d : ℕ) : ℝ) ≤ Real.log m := log_le_of_le (Nat.div_le_self m d)
    have hG := G_nonneg (Y := (m : ℝ) / d) (by positivity) (α * d)
    calc ‖(μ d : ℂ)‖ * ‖∑ h ∈ Icc 1 (m / d), (Real.log h : ℂ) * e ((d * h : ℕ) * α)‖
        ≤ 1 * (2 * Real.log ((m / d : ℕ) : ℝ) * G ((m : ℝ) / d) (α * d)) :=
          mul_le_mul hμ h2 (norm_nonneg _) zero_le_one
      _ ≤ 2 * Real.log m * G ((m : ℝ) / d) (α * d) := by nlinarith
  · simp
end
end GreenMinor

namespace GreenMinor
open Real LeanLab.PNTPort.Vinogradov LeanLab.PNTPort.LargeSieve
theorem partial_small {N m : ℕ} (hN : 1≤N) (hm : m≤N) {δ α : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1/4) (hα : Away N δ α) :
    ‖S m α‖ ≤ 100*(N:ℝ)^(1-δ/4)*(1+Real.log N)^4 := by
  let x : ℝ := N
  let L := 1+log x
  let P := x^(1-δ/2)
  let F := x^(1-δ/4)
  let u := ⌊x^(δ/2)⌋₊
  let Q := ⌊x^(1-δ)⌋₊
  have h1 : 1≤x := by dsimp [x]; exact_mod_cast hN
  have hx : 0<x := by linarith
  have mono {a b : ℝ} (h : a≤b) := rpow_le_rpow_of_exponent_le h1 h
  have hL : 1≤L := by dsimp [L]; linarith [log_nonneg h1]
  have hu1 : 1≤x^(δ/2) := one_le_rpow h1 (by positivity)
  have hu : 1≤u := (Nat.one_le_floor_iff _).mpr hu1
  have hUf : (u:ℝ)≤x^(δ/2) := Nat.floor_le (by positivity)
  have huu : ((u*u:ℕ):ℝ) ≤ x^δ := by
    rw [Nat.cast_mul,show δ=δ/2+δ/2 by ring,rpow_add hx]
    exact mul_le_mul hUf hUf (by positivity) (by positivity)
  have hQ : 1≤Q := (Nat.one_le_floor_iff _).mpr (one_le_rpow h1 (by linarith))
  obtain ⟨a,q,hq,hqQ,hcop,ha⟩ := dirichlet_reduced α hQ
  have hqr : 0<(q:ℝ) := Nat.cast_pos.mpr hq
  have hqx : (q:ℝ) ≤ x^(1-δ) := (Nat.cast_le.mpr hqQ).trans (Nat.floor_le (by positivity))
  have hq1 : 1≤(q:ℝ) := by exact_mod_cast hq
  have hqlo : x^δ ≤ q := by
    by_contra! he
    have h := hα q a hq he.le hcop
    change x^(-1+δ) < _ at h
    rw [show -1+δ= -(1-δ) by ring,rpow_neg hx.le,←one_div] at h
    have hQ' : x^(1-δ) ≤ (Q:ℝ)+1 := (Nat.lt_floor_add_one _).le
    have hd := hQ'.trans (le_mul_of_one_le_left (by positivity) hq1)
    linarith [ha.trans (one_div_le_one_div_of_le (rpow_pos_of_pos hx _) hd)]
  have hmX : (m:ℝ)≤x := by dsimp [x]; exact_mod_cast hm
  have hqN : (q:ℝ) ≤ x := hqx.trans (by simpa using mono (show 1-δ≤1 by linarith))
  have hlogm : log m ≤ log x := log_le_of_le hm
  have hlogq := log_le_log hqr hqN
  have hP0 : 0≤P := rpow_nonneg hx.le _
  have hF0 : 0≤F := rpow_nonneg hx.le _
  have hqP : (q:ℝ)≤P := hqx.trans (mono (by linarith))
  have hdu : (m:ℝ)/u ≤ 2*P := by
    rw [div_le_iff₀ (by exact_mod_cast hu : (0:ℝ)<u)]
    have hhalf := floor_ge_half hu1
    have hXeq : P*x^(δ/2) = x := by dsimp [P]; rw [←rpow_add hx]; ring_nf; simp
    nlinarith only [hmX,mul_le_mul_of_nonneg_left hhalf hP0,hXeq]
  have hdq : (m:ℝ)/q ≤ P := by
    rw [div_le_iff₀ hqr]
    have hmon := (mono (show δ/2≤δ by linarith)).trans hqlo
    calc (m:ℝ) ≤ x := hmX
         _ = P*x^(δ/2) := by dsimp [P]; rw [←rpow_add hx]; ring_nf; simp
         _ ≤ _ := mul_le_mul_of_nonneg_left hmon hP0
  have heq : x*P = F^2 := by dsimp [P,F]; rw [mul_comm x,←rpow_mul_natCast hx.le,←rpow_add_one hx.ne']; congr 1; push_cast; ring
  have hclose : |α-(a:ℝ)/q| * m ≤ 1 := by
    have hQ' : x^(1-δ) ≤ (Q:ℝ)+1 := (Nat.lt_floor_add_one _).le
    have hx' : x = x^δ*x^(1-δ) := by rw [←rpow_add hx]; ring_nf; simp
    have hsize : (m:ℝ) ≤ q*((Q:ℝ)+1) := hmX.trans (hx'.le.trans (mul_le_mul hqlo hQ' (by positivity) (by positivity)))
    calc _ ≤ (1/((q:ℝ)*((Q:ℝ)+1)))*((q:ℝ)*((Q:ℝ)+1)) := mul_le_mul ha hsize (Nat.cast_nonneg _) (by positivity)
         _ = 1 := by field_simp
  have h4' := rational_typeII hu hq hm hcop hclose hP0 hF0 heq hdu hqP hdq hqN
  change ‖T4 m u u α‖ ≤ 40*F*L^4 at h4'
  have hlog4 := log4_bounds.2
  have h1' := norm_T1_le m u α
  have huF : (u:ℝ) ≤ F := hUf.trans (mono (by linarith))
  have h2 := small_T2 hN hα m u u huu
  have h3 := small_T3 hN hα m u (hUf.trans (mono (by linarith)))
  have huuN : u*u≤N := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    exact huu.trans (by simpa using mono (show δ≤1 by linarith))
  have hlogu := log_le_of_le (show u≤N from (Nat.le_mul_of_pos_right u hu).trans huuN)
  have hloguu := log_le_of_le huuN
  have hpF : x^(1-δ) ≤ F := mono (by linarith)
  have h2' : ‖T2 m u u α‖ ≤ F*L^2 := by
    apply h2.trans
    calc _ ≤ L*(F*L) := by gcongr <;> dsimp [L,x] at * <;> linarith
         _ = _ := by ring
  have h3' : ‖T3 m u α‖ ≤ 2*F*L^2 := by
    apply h3.trans
    calc _ ≤ 2*L*(F*L) := by gcongr <;> dsimp [L,x] at * <;> linarith
         _ = _ := by ring
  rw [S_decomp m u u hu α]
  change _ ≤ 100*F*L^4
  calc _ ≤ ‖T1 m u α‖+‖T2 m u u α‖+‖T3 m u α‖+‖T4 m u u α‖ := by
         exact (norm_sub_le ..).trans (add_le_add_left ((norm_add_le ..).trans (add_le_add_left (norm_sub_le ..) _)) _)
       _ ≤ _ := by
         nlinarith only [h1',h2',h3',h4',huF,mul_le_mul_of_nonneg_right (by linarith : log 4+4≤6) (Nat.cast_nonneg (α:=ℝ) u),
           mul_le_mul_of_nonneg_left (one_le_pow₀ hL (n:=4)) hF0,mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (show 2≤4 by decide)) hF0]
end GreenMinor

namespace GreenMinor
open Real
open LeanLab.PNTPort.LargeSieve (e norm_e)
open LeanLab.PNTPort.Vinogradov (S dirichlet_reduced)
open ArithmeticFunction
private theorem small_prime_powers (m : ℕ) (θ : ℝ) :
    ‖primes m θ - S m θ‖ ≤ Chebyshev.psi m - Chebyshev.theta m := by
  classical
  rw [norm_sub_rev, primes, S]
  have hr : ∑ k ∈ (Icc 1 m).filter Nat.Prime, (Real.log k : ℂ)*e (k*θ) =
      ∑ k ∈ (Icc 1 m).filter Nat.Prime, (vonMangoldt k : ℂ)*e (k*θ) := by
    apply sum_congr rfl
    intro k hk
    rw [vonMangoldt_apply_prime (mem_filter.mp hk).2]
  rw [hr, ← sum_filter_add_sum_filter_not (Icc 1 m) Nat.Prime, add_sub_cancel_left]
  apply (norm_sum_le ..).trans
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
  have he : Ioc 0 m = Icc 1 m := by ext i; simp; omega
  simp [he,norm_e,abs_of_nonneg vonMangoldt_nonneg]
theorem small_primes_log {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ N) {δ θ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1/4) (hθ : Away N δ θ) :
    ‖primes m θ‖ ≤ 102*(N:ℝ)^(1-δ/4)*(1+Real.log N)^4 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · simp [primes]; positivity
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hm1' : (1:ℝ) ≤ m := by exact_mod_cast hm1
  have hmr : (m:ℝ) ≤ N := by exact_mod_cast hm
  have hpow : √(m:ℝ) ≤ (N:ℝ)^(1-δ/4) := by
    rw [sqrt_eq_rpow]
    exact (rpow_le_rpow (by positivity) hmr (by norm_num)).trans
      (rpow_le_rpow_of_exponent_le h1 (by linarith))
  have hlog : Real.log m ≤ (1+Real.log N)^4 := by
    have hl := log_natCast_nonneg N
    calc Real.log m ≤ Real.log N := log_le_log (by linarith) hmr
         _ ≤ (1+Real.log N)^1 := by simp
         _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  have h := (small_prime_powers m θ).trans (Chebyshev.psi_sub_theta_le hm1')
  have h' : ‖primes m θ - S m θ‖ ≤ 2*(N:ℝ)^(1-δ/4)*(1+Real.log N)^4 := by
    apply h.trans; gcongr
  linarith [norm_le_insert' (primes m θ) (S m θ), partial_small hN hm hδ hδ' hθ]
/-- Uniform in the prefix length and frequency. -/
theorem primes_partial_relaxed {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/4) :
    ∀ᶠ N : ℕ in atTop, ∀ m ≤ N, ∀ θ, Away N δ θ → ‖primes m θ‖ ≤ (N:ℝ)^(1-δ/5) := by
  have hε := ((isLittleO_log_rpow_rpow_atTop 4 (show 0 < δ/20 by linarith)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).bound (show 0 < (1/1632:ℝ) by norm_num)
  filter_upwards [hε, (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1,
    eventually_ge_atTop 1] with N hN hL h1
  intro m hm θ hθ
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  change ‖Real.log (N:ℝ) ^ (4:ℝ)‖ ≤ (1/1632:ℝ)*‖(N:ℝ)^(δ/20)‖ at hN
  rw [rpow_ofNat, norm_of_nonneg (by positivity),norm_of_nonneg (by positivity)] at hN
  change 1 ≤ Real.log (N:ℝ) at hL
  have hlogs : 102 * (1+Real.log N)^4 ≤ (N:ℝ)^(δ/20) := by
    have : (1+Real.log N)^4 ≤ (2*Real.log N)^4 := by gcongr; linarith
    nlinarith [this]
  calc
    _ ≤ _ := small_primes_log h1 hm hδ hδ' hθ
    _ ≤ (N:ℝ)^(1-δ/4) * (N:ℝ)^(δ/20) := by
      rw [mul_right_comm, mul_comm (102*_)]
      exact mul_le_mul_of_nonneg_left hlogs (by positivity)
    _ = _ := by rw [← rpow_add hn]; congr 1; ring
end GreenMinor

namespace GreenDyadicMinor
open Real GreenPrimeModel
open GreenProjectedInverse
/-- A single family of arcs serves every dyadic interval. -/
def Major (N T θ : ℝ) : Prop :=
  ∃ r : ℚ, (r.den:ℝ) ≤ T^(1/5:ℝ) ∧ |θ - (r:ℝ)| ≤ T^(1/5:ℝ)/N
theorem outside {N T θ δ : ℝ} {Y P : ℕ} (hθ : ¬ Major N T θ)
    (hden : (P:ℝ)*(Y:ℝ)^δ ≤ T^(1/5:ℝ))
    (hwidth : (Y:ℝ)^(-1+δ) ≤ T^(1/5:ℝ)/N) : GreenMinor.Outside Y P δ θ := by
  intro r hr
  exact lt_of_not_ge (fun h => hθ ⟨r,hr.trans hden,h.trans hwidth⟩)
def logPrime (n : ℕ) : ℂ := if n.Prime then (Real.log n:ℂ) else 0
private theorem prime_prefix (j : ℕ) (θ : ℝ) :
    ∑ n ∈ range (j+1), logPrime n * phase (n*θ) = GreenMinor.primes j θ := by
  simp only [logPrime,ite_mul,zero_mul,←sum_filter,GreenMinor.primes]
  have h : (range (j+1)).filter Nat.Prime = (Icc 1 j).filter Nat.Prime := by
    ext n; simp only [mem_filter,mem_range,mem_Icc]; exact ⟨fun ⟨hn,hp⟩ => ⟨⟨hp.pos,by omega⟩,hp⟩, fun ⟨hn,hp⟩ => ⟨by omega,hp⟩⟩
  simp only [h,phase,LeanLab.PNTPort.LargeSieve.e,mul_comm (2*Real.pi),mul_comm Complex.I]
theorem periodic_prefix {δ : ℝ} (hδ : 0<δ) (hδ' : δ ≤ 1/4) :
    ∀ᶠ Y : ℕ in atTop, ∀ (P d j : ℕ) [NeZero d] (w : ZMod d → ℂ) (C θ : ℝ),
    d ≤ P → j ≤ Y → (∀ r, ‖w r‖ ≤ C) → GreenMinor.Outside Y P δ θ →
    ‖∑ n ∈ range (j+1), logPrime n * phase (n*θ) * w (n:ZMod d)‖ ≤
        d*C*(Y:ℝ)^(1-δ/5) := by
  filter_upwards [GreenMinor.primes_partial_relaxed hδ hδ'] with Y H
  intro P d j _ w C θ hd hj hw ho
  apply (periodic_bound _ _ w (E := (Y:ℝ)^(1-δ/5)) hw _).trans_eq
  · ring
  · intro k
    have h := H j hj _ (GreenMinor.away_add_rat ho (NeZero.pos d) hd k.val)
    rw [← prime_prefix] at h
    simpa only [mul_add,phase_add,rational_phase,←mul_assoc] using h
def archWeight {X : ℝ} (A : Envelope X) (t : ℝ) (n : ℕ) : ℂ :=
  (A.val n:ℂ) * GreenMellin.oscillation t 0 n
theorem dyadic_abel {X : ℝ} (hX : 1<X) (A : Envelope X) (t : ℝ) (f : ℕ→ℂ)
    {l u : ℕ} (hl : X≤l) {B : ℝ} (hB : 0≤B)
    (h : ∀ j≤u, ‖∑ n∈range (j+1), f n‖≤B) :
    ‖∑ n∈Ioc l u, archWeight A t n*f n‖ ≤ (3+(u:ℝ)/X*|t|)*B := by
  by_cases hle : l≤u
  · have hab : (l:ℝ)≤u := by exact_mod_cast hle
    obtain ⟨hF,hD,hV⟩ := GreenMellin.test_control (zero_lt_one.trans hX) hl hab A.rate.2 t 0
    have sums (x : ℝ) (hx : x∈Set.Icc (l:ℝ) u) : ‖GreenPrefixTransfer.partialSum f x - 0‖≤B := by
      simpa [GreenPrefixTransfer.partialSum,Nat.range_succ_eq_Icc_zero] using
        h ⌊x⌋₊ (Nat.floor_le_of_le hx.2)
    have H := GreenPrefixTransfer.weighted f (Nat.cast_nonneg l) hab _ (fun _ => 0) (fun _ => 0) hF
      (fun x _ => hasDerivAt_const x 0) hD continuousOn_const sums
    simp only [mul_zero,intervalIntegral.integral_zero,sub_zero,Nat.floor_natCast] at H
    change ‖∑ n∈Ioc l u, GreenMellin.test A.val t 0 n*f n‖≤_
    apply H.trans
    simp only [abs_zero,mul_zero,add_zero] at hV
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hV hB
  · rw [Ioc_eq_empty (by omega),sum_empty,norm_zero]; positivity
private def rowWeight {r d : ℕ} (χ : DirichletCharacter ℂ r) (k : ZMod (r*d)) : ℂ :=
  χ (ZMod.castHom (dvd_mul_right r d) (ZMod r) k) *
    divisorWeight d (-(ZMod.castHom (dvd_mul_left d r) (ZMod d) k+1)).val
private theorem row_eval {r d p : ℕ} [NeZero d] (χ : DirichletCharacter ℂ r) (hp : 1 ≤ p) :
    rowWeight (d:=d) χ (p:ZMod (r*d)) = χ (p:ZMod r) * mirrorWeight d (p+1) := by
  simp [rowWeight,mirrorWeight]
private theorem row_norm {r d : ℕ} (χ : DirichletCharacter ℂ r) (hs : Squarefree d) (k : ZMod (r*d)) :
    ‖rowWeight χ k‖ ≤ (d:ℝ)^2 := by
  rw [rowWeight,norm_mul]
  exact (mul_le_mul (χ.norm_le_one _) (divisor_norm _ _ hs) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
def shiftedRow {r : ℕ} {X : ℝ} (χ : DirichletCharacter ℂ r) (A : Envelope X) (t θ : ℝ)
    (D l u : ℕ) : ℂ :=
  ∑ n ∈ Ioc l u, archWeight A t n * logPrime n * phase (((n:ℝ)+1)*θ) *
      χ (n:ZMod r) * correctingWeight D (n+1)
theorem sum_divisor_errors (D : ℕ) (f : ℕ → ℂ) {e : ℝ} (he : 0≤e)
    (h : ∀ d ∈ (Icc 1 D).filter Squarefree, ‖f d‖ ≤ (d:ℝ)^3*e) :
    ‖∑ d ∈ (Icc 1 D).filter Squarefree, f d‖ ≤ (D:ℝ)^4*e := by
  apply (norm_sum_le ..).trans
  calc _ ≤ ∑ _d ∈ (Icc 1 D).filter Squarefree, (D:ℝ)^3*e := sum_le_sum fun d hd =>
            (h d hd).trans (by gcongr; exact (mem_Icc.mp (mem_filter.mp hd).1).2)
       _ ≤ _ := by
          simp only [sum_const,nsmul_eq_mul]
          have hc : ((Icc 1 D).filter Squarefree).card ≤ D := by simpa using card_filter_le (Icc 1 D) Squarefree
          calc _ ≤ (D:ℝ)*((D:ℝ)^3*e) := by gcongr
               _ = _ := by ring
theorem corrected_subintervals {δ : ℝ} (hδ : 0<δ) (hδ' : δ ≤ 1/4) :
    ∀ᶠ Y : ℕ in atTop, ∀ (D r l u : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r)
      (X t θ : ℝ) (A : Envelope X), 1<X → X ≤ l → u ≤ Y →
      GreenMinor.Outside Y (r*D) δ θ →
    ‖shiftedRow χ A t θ D l u‖ ≤
      (3+(u:ℝ)/X*|t|)*(r:ℝ)*D^4*(Y:ℝ)^(1-δ/5) := by
  filter_upwards [periodic_prefix hδ hδ'] with Y H
  intro D r l u _ χ X t θ A hX hl hY hout
  simp only [shiftedRow,correctingWeight,mul_sum]
  rw [sum_comm]
  rw [show (3+(u:ℝ)/X*|t|)*(r:ℝ)*D^4*(Y:ℝ)^(1-δ/5) = (D:ℝ)^4*((3+(u:ℝ)/X*|t|)*r*(Y:ℝ)^(1-δ/5)) by ring]
  apply sum_divisor_errors _ _ (by positivity)
  intro d hd
  obtain ⟨hi,hs⟩ := mem_filter.mp hd
  obtain ⟨hd₁,hd₂⟩ := mem_Icc.mp hi
  let : NeZero d := ⟨by omega⟩
  let w := fun k => phase θ * rowWeight (d:=d) χ k
  let f (n : ℕ) := logPrime n * phase (n*θ) * w (n:ZMod (r*d))
  have eqn (n : ℕ) (hn : n ∈ Ioc l u) :
      archWeight A t n * logPrime n * phase (((n:ℝ)+1)*θ) * χ (n:ZMod r) * mirrorWeight d (n+1) =
      archWeight A t n * f n := by
    dsimp [f,w]
    rw [row_eval χ (by have := (mem_Ioc.mp hn).1; omega),add_mul,one_mul,phase_add]
    ring
  rw [sum_congr rfl eqn]
  apply (dyadic_abel hX A t f hl (B:=(r*d:ℕ)*((d:ℝ)^2)*(Y:ℝ)^(1-δ/5)) (by positivity)
    (fun j hj => H _ _ j w _ θ (Nat.mul_le_mul_left r hd₂) (hj.trans hY) (fun k => by simpa [w,norm_mul,norm_phase] using row_norm χ hs k) hout)).trans
  push_cast
  exact le_of_eq (by ring)
theorem conductor_row {M D l u : ℕ} [NeZero M] {X : ℝ} (χ : DirichletCharacter ℂ M)
    (A : Envelope X) (t θ : ℝ) (small : ∀ p, p.Prime → p ∣ M → p ≤ l) :
    shiftedRow χ A t θ D l u = shiftedRow χ.primitiveCharacter A t θ D l u := by
  apply sum_congr rfl
  intro p hp
  by_cases prime : p.Prime
  · have hcop : p.Coprime M := prime.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt (mem_Ioc.mp hp).1) (small p prime h))
    have hh := χ.primitiveCharacter_apply_of_isCoprime (a:=(p:ℤ)) (Nat.isCoprime_iff_coprime.mpr hcop)
    simp only [Int.cast_natCast] at hh
    rw [hh]
  · simp [logPrime,prime]
def atomNat {M : ℕ} {X : ℝ} (p : ℕ) (a : Atom M X) : ℂ :=
  archWeight a.envelope a.height p * a.character (p:ZMod M)
def seriesRow {M : ℕ} {X : ℝ} (V : Series (Atom M X)) (θ : ℝ) (D l u : ℕ) : ℂ :=
  ∑ p ∈ Ioc l u, logPrime p * phase (((p:ℝ)+1)*θ) * correctingWeight D (p+1) * eval (atomNat p) V
theorem series_linear {M D l u : ℕ} {X : ℝ} (θ : ℝ) (V : Series (Atom M X)) :
    seriesRow V θ D l u =
      eval (fun a : Atom M X => shiftedRow a.character a.envelope a.height θ D l u) V := by
  induction V with
  | nil => simp [seriesRow]
  | cons a v ih =>
    rw [eval_cons,←ih]
    simp only [seriesRow,eval_cons,mul_add,sum_add_distrib,shiftedRow,mul_sum]
    congr 1
    apply sum_congr rfl; intros; dsimp [atomNat]; ring
end GreenDyadicMinor

namespace GreenFamily
open Complex GlobalTheory.Lin
abbrev Character := (q : ℕ) × DirichletCharacter ℂ q
theorem lift_zero_order {q M : ℕ} [NeZero q] [NeZero M] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (h : q ∣ M) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    (LFunction (changeLevel h χ) s = 0 ↔ LFunction χ s = 0) ∧
      ord (changeLevel h χ) s = ord χ s :=
  GreenLevel.zero_order h χ hs hs1
end GreenFamily

namespace GreenFamilyDetector
open Real GlobalTheory.Lin GreenFamily
open scoped Classical
def charLabel (a : ZeroLabel) : Character := ⟨a.1,a.2.1.val⟩
theorem ext_label {a b : ZeroLabel} (hc : charLabel a = charLabel b)
    (hz : a.2.2 = b.2.2) : a = b := by
  rcases a with ⟨q,⟨χ,hχ⟩,s⟩
  rcases b with ⟨r,⟨ψ,hψ⟩,t⟩
  cases hc
  cases hz
  rfl
def zeroMass (T B : ℝ) (S : Finset ZeroLabel) :=
  ∑ a ∈ S, (multiplicity a:ℝ) * rexp (-B*defect T a)
end GreenFamilyDetector

namespace GreenFamily
open Complex GlobalTheory.Lin
private theorem realCore {q M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (h : q ∣ M) :
    (⟨(changeLevel h χ).conductor, (changeLevel h χ).primitiveCharacter⟩ : Character) = ⟨q, χ⟩ := by
  suffices H : ∀ (ψ : DirichletCharacter ℂ M), ψ.conductor = q → changeLevel h χ = ψ →
        (⟨ψ.conductor, ψ.primitiveCharacter⟩ : Character) = ⟨q, χ⟩ by
    exact H _ ((conductor_changeLevel χ h).trans hp) rfl
  intro ψ he hψ
  subst q
  have hh := changeLevel_injective h ((changeLevel_primitiveCharacter ψ).trans hψ.symm)
  rw [hh]
private theorem realLift {q r M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ q}
    {ψ : DirichletCharacter ℂ r} (hp : χ.IsPrimitive) (hp' : ψ.IsPrimitive)
    (hq : q ∣ M) (hr : r ∣ M) (he : changeLevel hq χ = changeLevel hr ψ) :
    (⟨q,χ⟩ : Character) = ⟨r,ψ⟩ := by
  calc _ = ⟨(changeLevel hq χ).conductor, (changeLevel hq χ).primitiveCharacter⟩ := (realCore χ hp hq).symm
       _ = ⟨(changeLevel hr ψ).conductor, (changeLevel hr ψ).primitiveCharacter⟩ := by rw [he]
       _ = _ := realCore ψ hp' hr
theorem real_budget {T x t : ℝ} (hT : 3≤T) (hx : 0<x) (hX : x≤T^2) (ht : |t|≤2*T) :
    Real.log (x*(|t|+2))≤4*Real.log T := by
  rw [show 4*Real.log T=Real.log (T^4) by rw [Real.log_pow]; norm_num]
  apply Real.log_le_log (by positivity)
  calc _ ≤ T^2*T^2 := mul_le_mul hX (by nlinarith [sq_nonneg (T-2)]) (by positivity) (by positivity)
       _ = _ := by ring
theorem real_repulsion : ∃ c : ℝ, 0 < c ∧ c≤1 ∧ ∀ (T : ℝ) (q r : ℕ) [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (β : ℝ) (ρ : ℂ),
    3≤T → (q:ℝ) ≤ T → (r:ℝ) ≤ T → |ρ.im| ≤ T → χ.IsPrimitive → ψ.IsPrimitive →
    χ ≠ 1 → χ^2 = 1 → β < 1 → 1/2 ≤ β → LFunction χ β = 0 →
    LFunction ψ ρ = 0 → 1/2 ≤ ρ.re → ρ.re < 1 →
    ((⟨q,χ⟩ : Character) ≠ ⟨r,ψ⟩ ∨ ρ ≠ β ∨ 2 ≤ ord χ β) →
    c * Real.log (c / ((1 - β) * Real.log T)) ≤ (1 - ρ.re)*Real.log T := by
  obtain ⟨c,hc,H⟩ := GlobalTheory.T.one_sub_re_ge_of_exceptional_zero_repulsion
  let K := 4+c
  have hk : 0<K := by dsimp [K]; positivity
  refine ⟨c/K,div_pos hc hk,(div_le_one hk).mpr (by dsimp [K]; linarith),?_⟩
  intro T q r _ _ χ ψ β ρ hT hq hr ht hp hp' hn hc2 hb hb2 hbz hz hρ hρ1 hd
  have a : q ∣ q*r := dvd_mul_right q r
  have b : r ∣ q*r := dvd_mul_left r q
  have hbn : (β:ℂ) ≠ 1 := by exact_mod_cast hb.ne
  have hρn : ρ ≠ 1 := by rintro rfl; norm_num at hρ1
  obtain ⟨Z,O⟩ := lift_zero_order χ hp a (s := β) (by simpa using (show (0:ℝ) < β by linarith)) hbn
  obtain ⟨Z',_⟩ := lift_zero_order ψ hp' b (by linarith : 0 < ρ.re) hρn
  have hl := Real.log_pos (by linarith : 1<T)
  have hM : (q*r:ℝ)≤T^2 := by rw [sq]; gcongr
  have hqr : 0<(q*r:ℕ) := Nat.mul_pos (NeZero.pos _) (NeZero.pos _)
  have budget : Real.log (((q*r:ℕ):ℝ)*(|ρ.im|+2))≤K*Real.log T := by
    push_cast
    exact (real_budget hT (by exact_mod_cast hqr) hM (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) hl.le)
  have sep : changeLevel b ψ≠changeLevel a χ ∨ ρ≠β ∨ 2≤ord (changeLevel a χ) β := by
    rcases hd with hd|hd|hd
    · exact Or.inl (fun h => hd (realLift hp hp' a b h.symm))
    · exact Or.inr (Or.inl hd)
    · exact Or.inr (Or.inr (O ▸ hd))
  have z := H (q*r) (changeLevel a χ) (changeLevel b ψ) β (K*Real.log T) ρ
    (by simpa using hn) (by rw [←map_pow,hc2,map_one]) hb hb2 (Z.2 hbz) (Z'.2 hz) hρ hρ1 sep budget
  rw [show c/((1-β)*(K*Real.log T))=(c/K)/((1-β)*Real.log T) by field_simp [hk.ne',hl.ne',sub_ne_zero.mpr hb.ne']] at z
  rw [div_mul_eq_mul_div,div_le_iff₀ hk]
  linarith only [(div_le_iff₀ (mul_pos hk hl)).mp z]
end GreenFamily

namespace GreenArithmetic
open Complex
open scoped Topology ComplexConjugate
theorem lSeries_conj (f : ℕ → ℂ) (s : ℂ) :
    LSeries (fun n => conj (f n)) (conj s) = conj (LSeries f s) := by
  rw [LSeries, LSeries, conj_tsum]
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · simp [hn]
  · simp only [LSeries.term_of_ne_zero hn, map_div₀]
    rw [cpow_conj _ _ (by simp [Real.pi_ne_zero.symm])]
    simp
theorem lFunction_conj {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) :
    DirichletCharacter.LFunction χ⁻¹ (conj s) =
      conj (DirichletCharacter.LFunction χ s) := by
  have hi : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ
  have hf := differentiable_LFunction hi
  have hg : Differentiable ℂ
      (conj ∘ DirichletCharacter.LFunction χ ∘ conj) := by
    intro z
    simpa using
      (differentiable_LFunction hχ (conj z)).conj_conj
  have heq : DirichletCharacter.LFunction χ⁻¹ =
      conj ∘ DirichletCharacter.LFunction χ ∘ conj := by
    apply (hf.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
      (hg.differentiableOn.analyticOnNhd isOpen_univ)
    have hn : {z : ℂ | 1 < z.re} ∈ nhds (2 : ℂ) :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
    filter_upwards [hn] with z hz
    simp only [Function.comp_apply]
    rw [DirichletCharacter.LFunction_eq_LSeries χ⁻¹ hz,
      DirichletCharacter.LFunction_eq_LSeries χ (by simpa using hz)]
    have hc : (fun n : ℕ => χ⁻¹ (n : ZMod q)) =
        (fun n : ℕ => conj (χ (n : ZMod q))) := by
      funext n
      simpa using (MulChar.star_apply' χ (n : ZMod q)).symm
    rw [hc, ← lSeries_conj, conj_conj]
  simpa using congrFun heq (conj s)
theorem quadratic_zero_conj {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hn : χ ≠ 1) (hχ : χ^2 = 1) {z : ℂ} (hz : LFunction χ z = 0) :
    LFunction χ (conj z) = 0 := by
  have h := lFunction_conj χ hn z
  rw [(MulChar.isQuadratic_iff_sq_eq_one.mpr hχ).inv,hz,map_zero] at h
  exact h
end GreenArithmetic

namespace GreenArithmetic
open Complex GlobalTheory.Lin
open scoped ComplexConjugate
noncomputable def kernel (x y : ℝ) := x/(x^2+y^2)
theorem near_disc {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {z : ℂ} {t : ℝ}
    (hb : 9/10 ≤ z.re) (hβ : z.re < 1) (hd : |z.im-t| ≤ 1/2) (hz : LFunction χ z = 0) :
    z∈zerosDisc χ (2+t*I) (27/16) := by
  refine ⟨?_, Or.inr (fun e => by simpa [e] using hβ),hz⟩
  have h := norm_le_abs_re_add_abs_im (z-(2+t*I))
  have h' : ‖z-(2+t*I)‖ ≤ |z.re-2|+|z.im-t| := by simpa using h
  rw [abs_of_nonpos (by linarith : z.re-2 ≤ 0)] at h'
  linarith
theorem kernel_axis {δ : ℝ} (hd : δ≠0) : kernel δ 0 = 1/δ := by
  unfold kernel; field_simp; ring
theorem kernel_large_im {δ t : ℝ} (hd : 0<δ) (hsmall : δ≤1) (ht : 3≤|t|) :
    δ*kernel δ t ≤ 1/10 := by
  have ht2 : 9≤t^2 := by nlinarith [sq_abs t]
  unfold kernel
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (1-δ),mul_nonneg hd.le (sub_nonneg.mpr hsmall)]
theorem kernel_double {δ t : ℝ} (hd : 0<δ) (ht : δ/2≤|t|) :
    δ*kernel δ (2*t) ≤ 1/2 := by
  have ht2 : δ^2 ≤ 4*t^2 := by nlinarith [sq_abs t]
  unfold kernel
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith
theorem kernel_pair {δ x y : ℝ} (hd : 0<δ) (hx : δ≤x) (hx' : x≤21/20*δ) (hy : |y|≤δ/2) :
    7/10 ≤ δ*kernel x y := by
  have hx0 : 0<x := hd.trans_le hx
  unfold kernel
  rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
  nlinarith [mul_self_le_mul_self hx0.le hx',mul_self_le_mul_self (abs_nonneg y) hy,
    sq_abs y,mul_le_mul_of_nonneg_left hx hd.le,abs_mul_abs_self y,sq_pos_of_pos hd]
theorem kernel_pole {δ x : ℝ} (hd : 0<δ) (hx : δ≤x) (hx' : x≤21/20*δ) :
    18/5 ≤ 4*(δ*kernel x 0) := by
  have hx0 := hd.trans_le hx
  rw [kernel_axis hx0.ne']
  field_simp
  linarith
noncomputable def score {q : ℕ} (χ : DirichletCharacter ℂ q) (σ t : ℝ) :=
  (derSeries (fun n => χ (n:ZMod q)) 0 ((σ:ℂ)+t*I)).re
theorem score_three_four_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (σ t : ℝ) (hs : 1<σ) :
    0≤3*score (1:DirichletCharacter ℂ 1) σ 0 + 4*score χ σ t + score (χ^2) σ (2*t) := by
  simpa only [score,ofReal_zero] using GreenDerivativeEuler.three_four_one χ σ t hs
theorem score_upper : ∃ C : ℝ, 0<C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (σ t : ℝ), 1<σ → σ≤2 → ∀ S : Finset ℂ,
    (∀ z∈S, z ∈ zerosDisc χ (2+t*I) (27/16)) →
    score χ σ t + ∑ z∈S, kernel (σ-z.re) (t-z.im) ≤
      (if χ=1 then kernel (σ-1) t else 0) + C*Real.log (q*(|t|+2)) := by
  let C := GreenDisk.diskConstant
  refine ⟨C, GreenDisk.diskConstant_pos,?_⟩
  intro q _ χ σ t hσ hσ2 S hS
  obtain ⟨hZ,_,he⟩ := GreenDisk.detector_expansion χ σ t 0 hσ hσ2
  let s := (σ:ℂ)+t*I
  let K (z : ℂ) := kernel (σ-z.re) (t-z.im)
  have hk (z : ℂ) : (1/(s-z)).re = K z := by
    simp [s,K,kernel,one_div,inv_re,normSq_apply,sq]
  have hre (z : ℂ) (hz : z∈hZ.toFinset) : z.re<1 := by
    have hj : z∈zerosDisc χ (2+t*I) (27/16) := hZ.mem_toFinset.mp hz
    exact lt_of_not_ge fun hr => LFunction_ne_zero_of_one_le_re χ hj.2.1 hr hj.2.2
  have hK (z : ℂ) (hz : z∈hZ.toFinset) : 0≤K z := div_nonneg (by linarith [hre z hz]) (by positivity)
  have sub : S ⊆ hZ.toFinset := fun z hz => hZ.mem_toFinset.mpr (hS z hz)
  have hU : ∑ z∈S, K z ≤ ∑ z∈hZ.toFinset, (ord χ z:ℝ)*K z := by
    apply (sum_le_sum_of_subset_of_nonneg sub (fun z hz _ => hK z hz)).trans
    apply sum_le_sum
    intro z hz
    have hj := hZ.mem_toFinset.mp hz
    apply le_mul_of_one_le_left (hK z hz)
    have hn : z≠1 := fun e => by simpa [e] using hre z hz
    exact_mod_cast GreenDisk.one_le_order χ hn hj.2.2
  have hterm (z : ℂ) : ((ord χ z:ℂ)/(s-z)).re = (ord χ z:ℝ)*K z := by
    rw [div_eq_mul_one_div,←ofReal_natCast,re_ofReal_mul,hk]
  have hp : (if χ=1 then 1/(s-1) else 0:ℂ).re = if χ=1 then kernel (σ-1) t else 0 := by
    split_ifs
    · exact (hk 1).trans (by simp [K])
    · rfl
  have bound := (re_le_norm _).trans he
  rw [finsum_mem_eq_finite_toFinset_sum _ hZ] at bound
  simp only [Nat.zero_add,pow_one,pow_zero,div_one] at bound
  change (derSeries (fun n => χ (n:ZMod q)) 0 s - (if χ=1 then 1/(s-1) else 0) +
    ∑ z∈hZ.toFinset, (ord χ z:ℂ)/(s-z)).re ≤ _ at bound
  rw [add_re,sub_re,re_sum,hp] at bound
  simp_rw [hterm] at bound
  change (derSeries _ 0 s).re + ∑ z∈S, K z ≤ _
  linarith only [bound,hU]
theorem real_classification : ∃ c : ℝ, 0<c ∧ ∀ T : ℝ, 3≤T →
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
    (q:ℝ)≤T → |z.im|≤T → z.re<1 → (1-z.re)*Real.log T<c → LFunction χ z=0 →
    z.im=0 ∧ χ≠1 ∧ χ^2=1 := by
  obtain ⟨C,hC,A⟩ := score_upper
  obtain ⟨η,hη,B⟩ := GreenFamilyDetector.principal_height
  let d := min (min 1 η) (1/(1000*(C+1)))
  have hd : 0<d := lt_min (lt_min one_pos hη) (by positivity)
  have hd1 : d≤1 := (min_le_left ..).trans (min_le_left ..)
  have hdη : d≤η := (min_le_left ..).trans (min_le_right ..)
  have hcd : d*C≤1/1000 := by
    have h := (le_div_iff₀ (show 0<1000*(C+1) by positivity)).mp
      (min_le_right (min 1 η) (1/(1000*(C+1))))
    dsimp only [d] at *
    nlinarith
  refine ⟨d/80,by positivity,?_⟩
  intro T hT q _ χ z hq hTz hb hnear hz
  classical
  let L := 4*Real.log T
  have hp : 0<T := by linarith
  have hlog : 1≤Real.log T := (Real.le_log_iff_exp_le hp).mpr (by linarith [Real.exp_one_lt_d9])
  have hL1 : 1≤L := by dsimp [L]; linarith
  have hLp : 0<L := by linarith
  let δ := d/L
  let E := C*L
  have hδd : δ≤d := div_le_self hd.le hL1
  have hd1 := hδd.trans hd1
  have hcost : δ*E≤1/1000 := by rwa [show δ*E=d*C by dsimp [δ,E]; field_simp]
  have hδ : 0<δ := div_pos hd hLp
  have hnear : 1-δ/20≤z.re := by
    have H := (lt_div_iff₀ (by linarith : 0<Real.log T)).mpr hnear
    dsimp [δ,L]; linarith [show d/(4*Real.log T)/20=d/80/Real.log T by ring]
  have hlarge (h : χ=1) := B q z (by linarith) hb (h ▸ hz)
  have test {m : ℕ} [NeZero m] (ψ : DirichletCharacter ℂ m) (v : ℝ) (S : Finset ℂ)
      (hm : (m:ℝ)≤T) (hv : |v|≤2*|z.im|) (hS : ∀ w∈S,w∈zerosDisc ψ (2+v*I) (27/16)) := by
    have hmpos : 0<(m:ℝ) := by exact_mod_cast NeZero.pos m
    have hmon := GreenFamily.real_budget hT hmpos (hm.trans (by nlinarith [sq_nonneg (T-2)])) (by linarith : |v|≤2*T)
    have H := A m ψ (1+δ) v (by linarith) (by linarith) S hS
    rw [add_sub_cancel_left] at H
    exact H.trans (add_le_add_right (mul_le_mul_of_nonneg_left hmon hC.le) _)
  have hL := abs_nonneg z.im
  let a := 1+δ-z.re
  have hb' : 9/10≤z.re := by linarith
  have ha : δ≤a := by dsimp only [a]; linarith
  have ha' : a≤21/20*δ := by dsimp only [a]; linarith
  have base := test (1:DirichletCharacter ℂ 1) 0 ∅ (by norm_num; linarith) (by simp <;> linarith) (by simp)
  simp only [sum_empty,add_zero,if_true,kernel_axis hδ.ne'] at base
  have bound (t : ℝ) (S : Finset ℂ) (ht : |t|≤|z.im|) (hS : ∀ w∈S, w∈zerosDisc χ (2+t*I) (27/16)) :
      4*(δ*∑ w∈S,kernel (1+δ-w.re) (t-w.im)) ≤ 3 + 4*(δ*(if χ=1 then kernel δ t else 0)) +
        δ*(if χ^2=1 then kernel δ (2*t) else 0) + 8*(δ*E) := by
    have A := test χ t S hq (by linarith) hS
    have B := test (χ^2) (2*t) ∅ hq (by rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]; linarith) (by simp)
    simp only [sum_empty,add_zero] at B
    have T := score_three_four_one χ (1+δ) t (by linarith)
    have hp : δ*(1/δ)=1 := by field_simp
    linarith only [mul_le_mul_of_nonneg_left A hδ.le,mul_le_mul_of_nonneg_left B hδ.le,
      mul_le_mul_of_nonneg_left base hδ.le,mul_nonneg hδ.le T,hp]
  have basic := bound z.im {z} le_rfl (by simpa using near_disc χ hb' hb (by simp) hz)
  simp only [sum_singleton,sub_self] at basic
  have near := kernel_pole hδ ha ha'
  change 4*(δ*kernel a 0)≤_ at basic
  have hnon : χ≠1 := by
    intro h
    have ht := hlarge h
    rw [h,one_pow,if_pos rfl,if_pos rfl] at basic
    have q1 := kernel_large_im hδ hd1 ht
    have q2 := kernel_large_im hδ hd1 (show 3≤|2*z.im| by rw [abs_mul]; norm_num; linarith)
    linarith
  rw [if_neg hnon,mul_zero,mul_zero,add_zero] at basic
  have hquad : χ^2=1 := by
    by_contra h
    rw [if_neg h,mul_zero,add_zero] at basic
    linarith
  rw [if_pos hquad] at basic
  have ht0 : |z.im|≤δ/2 := le_of_not_ge (fun h => by linarith [kernel_double hδ h])
  refine ⟨?_,hnon,hquad⟩
  by_contra hnonreal
  have hc := quadratic_zero_conj hnon hquad hz
  have neq : z ≠ conj z := fun he => hnonreal (by
    have hh := congrArg Complex.im he
    simp at hh
    linarith)
  have K {w : ℂ} (hr : w.re=z.re) (hi : |w.im|=|z.im|) (hw : LFunction χ w=0) :=
    near_disc (t:=0) χ (hr ▸ hb') (hr ▸ hb) (by simpa [hi] using ht0.trans (by linarith : δ/2≤1/2)) hw
  have both := bound 0 {z,conj z} (by simp) (by
    intro w hw; rcases Finset.mem_insert.mp hw with rfl|h
    · exact K rfl rfl hz
    · rw [mem_singleton.mp h]; exact K (by simp) (by simp) hc)
  simp only [sum_insert (by simpa using neq : z∉({conj z}:Finset ℂ)),sum_singleton,
    conj_re,conj_im,zero_sub,neg_neg,if_neg hnon,if_pos hquad,mul_zero,add_zero,kernel_axis hδ.ne'] at both
  have hp : δ*(1/δ)=1 := by field_simp
  have hh := kernel_pair hδ ha ha' ht0
  have he : kernel a (-z.im)=kernel a z.im := by simp [kernel]
  change 4*(δ*(kernel a (-z.im)+kernel a z.im))≤_ at both
  rw [he] at both
  nlinarith only [both,hp,hh,hcost]
end GreenArithmetic

namespace GreenFamilyDetector
open Real GlobalTheory.Lin GreenFamily
open scoped Classical
private theorem power_small {s a : ℝ} (hs : 0<s) (ha : 0<a) :
    ∀ᶠ T : ℝ in atTop, T^(-s)≤a :=
  (tendsto_rpow_neg_atTop hs).eventually (eventually_le_nhds ha)
/-- A fixed competing zero makes the Deuring–Heilbronn bound ineffective but arbitrarily strong. -/
theorem siegel_defect {σ d s : ℝ} (hσ : 0<σ) (hd : 0<d) (hs : 0<s) :
    ∀ᶠ T : ℝ in atTop, ∀ a∈zeroLabels T σ T hσ,
      (∀ b∈zeroLabels T σ T hσ, b≠a → d*log (d/defect T a) ≤ defect T b) →
      T^(-s) ≤ defect T a := by
  let S (T : ℝ) := zeroLabels T σ T hσ
  have hhalf : 0<s/2 := half_pos hs
  have he : 0<d*(s/2) := mul_pos hd hhalf
  by_cases existsNear : ∃ U : ℝ, ∃ b∈S U, 1-realPart b < d*(s/2)
  · obtain ⟨U,b,hb,hclose⟩ := existsNear
    have hbpos := sub_pos.mpr (label_range hb).2
    filter_upwards [eventually_ge_atTop U,eventually_ge_atTop (exp 1),
      power_small hs hbpos,power_small hhalf hd] with T hU hT hfixed hsmall
    intro a ha repel
    have hp := (exp_pos 1).trans_le hT
    have hl := (le_log_iff_exp_le hp).mpr hT
    by_cases heq : b=a
    · rw [←heq]
      exact hfixed.trans (by simpa [defect] using mul_le_mul_of_nonneg_left hl hbpos.le)
    have hr := repel b (labels_mono hU hσ hb) heq
    have hpos : 0<defect T a := mul_pos (sub_pos.mpr (label_range ha).2) (show 0<log T by linarith)
    have hlb : log (d/defect T a) ≤ log T * (s/2) := by
      change d*_ ≤ (1-realPart b)*_ at hr
      apply le_of_mul_le_mul_left _ hd
      nlinarith only [hr,mul_le_mul_of_nonneg_right hclose.le (show 0≤log T by linarith)]
    have hratio : d/defect T a ≤ T^(s/2) := by
      rw [rpow_def_of_pos hp]; exact (log_le_iff_le_exp (div_pos hd hpos)).mp hlb
    have hbnd := (div_le_iff₀ hpos).mp hratio
    calc T^(-s) = T^(-(s/2))*T^(-(s/2)) := by rw [←rpow_add hp]; congr 1; ring
         _ ≤ d*T^(-(s/2)) := mul_le_mul_of_nonneg_right hsmall (rpow_nonneg hp.le _)
         _ ≤ defect T a := by
           rw [rpow_neg hp.le]; apply (mul_inv_le_iff₀ (rpow_pos_of_pos hp _)).mpr
           simpa [mul_comm] using hbnd
  · push Not at existsNear
    filter_upwards [eventually_ge_atTop (exp 1),power_small hs he] with T hT ht
    intro a ha _
    have hl := (le_log_iff_exp_le ((exp_pos 1).trans_le hT)).mpr hT
    have hgap := existsNear T a ha
    exact ht.trans (hgap.trans (by simpa [defect] using mul_le_mul_of_nonneg_left hl (he.le.trans hgap)))
theorem siegel_mass {s : ℝ} (hs : 0<s) :
    ∃ σ B : ℝ, ∃ hσ : 0<σ, 1/2≤σ ∧ σ<1 ∧ 0<B ∧
      ∀ᶠ T : ℝ in atTop, zeroMass T B (zeroLabels T σ T hσ) ≤ 1-T^(-s) := by
  classical
  obtain ⟨u,hu,L⟩ := GreenArithmetic.real_classification
  obtain ⟨d,hd,hd1,R⟩ := real_repulsion
  let lam := min (min 1 u) (d/4)
  have hl : 0 < lam := lt_min (lt_min one_pos (by positivity)) (by positivity)
  obtain ⟨σ,B,hσ,hσ2,hσ1,hm⟩ := spectral_mass hl hd (show (0:ℝ)<1/16 by norm_num)
  refine ⟨σ,max B 1,hσ,hσ2,hσ1,lt_of_lt_of_le one_pos (le_max_right ..),?_⟩
  filter_upwards [hm,siegel_defect hσ hd (half_pos hs),power_small (half_pos hs) (show (0:ℝ)<1/4 by norm_num),eventually_ge_atTop (3:ℝ)] with T hm hgap ht hT
  let S := zeroLabels T σ T hσ
  have hlog := log_pos (by linarith : 1<T)
  have mono (A : Finset ZeroLabel) (hA : A ⊆ S) : zeroMass T (max B 1) A ≤ zeroMass T B A := by
    apply sum_le_sum
    intro a ha
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply exp_le_exp.mpr
    have hg := mul_nonneg (sub_nonneg.mpr (label_range (hA ha)).2.le) hlog.le
    exact mul_le_mul_of_nonneg_right (neg_le_neg (le_max_left ..)) hg
  have level (a : ZeroLabel) (ha : a ∈ S) : (a.1:ℝ)≤T := (Nat.cast_le.mpr (label_level ha).2).trans (Nat.floor_le (by linarith))
  have hsq : T^(-s) = T^(-(s/2))*T^(-(s/2)) := by
    rw [←rpow_add (by linarith : 0<T)]; congr 1; ring
  by_cases HX : ∃ a ∈ S, defect T a < lam
  · obtain ⟨a,ha,hclose⟩ := HX
    have aPos := (label_level ha).1
    let : NeZero a.1 := ⟨by omega⟩
    obtain ⟨him,hn,hquad⟩ := L T hT _ _ _ (level a ha) (label_zero ha).1 (label_range ha).2
      (hclose.trans_le ((min_le_left ..).trans (min_le_right ..))) (label_zero ha).2
    have hre : (realPart a : ℂ) = a.2.2 := by apply Complex.ext <;> simp [realPart,him]
    obtain ⟨_,hza⟩ := label_zero ha
    have hza' : LFunction a.2.1.val (realPart a) = 0 := hre ▸ hza
    have hp : 0 < defect T a := mul_pos (sub_pos.mpr (label_range ha).2) hlog
    have hsmall := hclose.trans_le (min_le_right ..)
    have hrepl : lam ≤ d*log (d/defect T a) := by
      have he : exp 1 ≤ d / defect T a := (le_div_iff₀ hp).2 (by
        nlinarith [mul_le_mul_of_nonneg_right Real.exp_one_lt_d9.le hp.le])
      have h1 := (le_log_iff_exp_le (div_pos hd hp)).2 he
      have hd4 : lam ≤ d/4 := min_le_right .. 
      nlinarith [mul_le_mul_of_nonneg_left h1 hd.le]
    have repel (b : ZeroLabel) (hb : b∈S)
        (sep : charLabel a ≠ charLabel b ∨ b.2.2 ≠ (realPart a:ℂ) ∨ 2 ≤ ord a.2.1.val (realPart a)) :
        d*log (d/defect T a) ≤ defect T b := by
      have bPos := (label_level hb).1
      let : NeZero b.1 := ⟨by omega⟩
      obtain ⟨ht,hz⟩ := label_zero hb
      exact R T _ _ a.2.1.val b.2.1.val (realPart a) b.2.2 hT (level a ha) (level b hb)
        ht a.2.1.property b.2.1.property hn hquad (label_range ha).2 (hσ2.trans (label_range ha).1)
        hza' hz (hσ2.trans (label_range hb).1) (label_range hb).2 sep
    have simple : multiplicity a = 1 := by
      have hne : a.2.2 ≠ 1 := by intro h; simpa [realPart,h] using (label_range ha).2
      have h1 := GreenDisk.one_le_order _ hne hza
      have h2 : ¬ 2 ≤ ord a.2.1.val a.2.2 := fun h =>
        (not_le_of_gt hclose) (hrepl.trans (repel a ha (Or.inr (Or.inr (hre ▸ h)))))
      simpa [multiplicity,NeZero.ne a.1] using (show ord a.2.1.val a.2.2 = 1 by omega)
    have h1 : defect T a≤1 := hclose.le.trans ((min_le_left ..).trans (min_le_left ..))
    have repel' (b : ZeroLabel) (hb : b∈S) (hne : b≠a) := repel b hb (by
      by_contra! he
      exact hne (ext_label he.1.symm (he.2.1.trans hre)))
    have hm' := (mono (S.erase a) (erase_subset ..)).trans
      (hm _ (erase_subset ..) _ hp (fun b hb => by
        have hh := repel' b (mem_of_mem_erase hb) (mem_erase.mp hb).1
        exact ⟨hrepl.trans hh,hh⟩))
    have hg := hgap a ha repel'
    have hpow : T^(-s)≤defect T a/4 := by
      rw [hsq]; calc _ ≤ 1/4*defect T a := mul_le_mul ht hg (rpow_nonneg (by linarith) _) (by norm_num)
                     _ = _ := by ring
    have he : exp (-(max B 1)*defect T a) ≤ 1-defect T a/2 := by
      calc _ ≤ exp (-defect T a) := exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right (le_max_right B 1) hp.le])
           _ ≤ 1/(1+defect T a) := by rw [exp_neg,one_div]; apply inv_anti₀ (by linarith) (by linarith [add_one_le_exp (defect T a)])
           _ ≤ _ := (div_le_iff₀ (by linarith)).mpr (by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr h1)])
    have hadd := S.add_sum_erase (fun b => (multiplicity b:ℝ)*exp (-(max B 1)*defect T b)) ha
    change zeroMass T (max B 1) S ≤ _
    rw [simple] at hadd
    change zeroMass T (max B 1) (S.erase a) ≤ 1/16*defect T a at hm'
    unfold zeroMass at *
    push_cast at hadd
    linarith only [hadd,he,hm',hpow,hp]
  · push Not at HX
    apply (mono S (Subset.rfl)).trans
    apply le_trans _ (show (1/16:ℝ) ≤ 1-T^(-s) by rw [hsq]; nlinarith [mul_le_mul ht ht (rpow_nonneg (by linarith : 0≤T) _) (by norm_num : (0:ℝ)≤1/4)])
    have hn : d * log (d/1) ≤ 0 := by
      rw [div_one]
      exact mul_nonpos_of_nonneg_of_nonpos hd.le (log_nonpos hd.le hd1)
    simpa [zeroMass] using hm S (Subset.rfl) 1 one_pos (fun a ha => ⟨HX a ha,
      hn.trans (mul_nonneg (sub_nonneg.mpr (label_range ha).2.le) hlog.le)⟩)
end GreenFamilyDetector

namespace GreenProjectedInverse
open Set GreenFamilyDetector Real
open scoped Classical
def commonLevel (T : ℝ) := (⌊T⌋₊).factorial
instance (T : ℝ) : NeZero (commonLevel T) := ⟨(Nat.factorial_pos _).ne'⟩
theorem dvd_common {m : ℕ} {T : ℝ} (hm : 0 < m) (h : (m:ℝ) ≤ T) : m ∣ commonLevel T :=
  Nat.dvd_factorial hm (Nat.le_floor h)
theorem label_dvd_common {T σ : ℝ} {hσ : 0 < σ} {a : ZeroLabel}
    (ha : a ∈ zeroLabels T σ T hσ) : a.1 ∣ commonLevel T :=
  Nat.dvd_factorial (label_level ha).1 (label_level ha).2
end GreenProjectedInverse

namespace GreenProjectedInverse
open Set GreenFamilyDetector Real
open scoped Classical
open Atom
structure Models {M : ℕ} [NeZero M] {X : ℝ} (Z W : Series (Atom M X))
    (Q : ℕ) (H L E : ℝ) : Prop where
  mass_le : mass W ≤ L
  support : ∀ a ∈ W, a.2.character.conductor ≤ Q^3 ∧ |a.2.height| ≤ H
  test : ∀ (q : ℕ) [NeZero q] (h : q∣M) (e : AddChar (ZMod q) ℂ), e.IsPrimitive →
    ∀ {l u : ℝ} (β : ℝ), X≤l → l≤u →
      let F := kernel h e l u β
      ‖eval F (mul product ((1,unit M X)::Z) W)-F (unit M X)‖ ≤ E
private theorem eval_identity_row {M : ℕ} {X : ℝ} (f : Atom M X → ℂ) (R W : Series (Atom M X)) :
    eval f (mul product ((1,unit M X)::R) W) = eval f W+eval f (mul product R W) := by
  simp only [adjoint]
  have he (a : Atom M X) : product (unit M X) a=a := by
    rcases a with ⟨χ,t,⟨v⟩⟩; simp [Atom.product,Atom.unit,Envelope.mul,Envelope.unit]
  induction W with
  | nil => simp
  | cons a W ih => simp only [eval_cons,one_mul,he] at ih ⊢; rw [ih]; ring
theorem raw_model {M : ℕ} [NeZero M] {X : ℝ} (hX : 1<X)
    (R : Series (Atom M X)) {r : ℝ} (hR : mass R ≤ r) (hr1 : r<1) {Q : ℕ} {H d : ℝ}
    (hQ : 0<Q) (hH : 1≤H) (hd : 0≤d)
    (hc : 216 ≤ (Q:ℝ)*d^4) (ht : 24 ≤ d*Real.sqrt H) (K : ℕ) :
    ∃ W, Models R W Q H (1/(1-r)) (r^(K+1)+r/(1-r)*d) := by
  have hr := (mass_nonneg R).trans hR
  let S := approx product (keep Q H) (unit M X) R K
  have hunit : keep Q H (unit M X) = true := by
    simp [keep,Atom.unit,conductor_one,Nat.one_le_iff_ne_zero.mpr hQ.ne',show 0≤H by linarith]
  have hQQ : Q ≤ Q^3 := Nat.le_self_pow (by decide) _
  refine ⟨S,⟨?_,?_,?_⟩⟩
  · exact (mass_approx product (keep Q H) (unit M X) R hr hR K).trans (geometric_bound hr hr1 K)
  · intro a ha
    have hs : a.2.character.conductor ≤ Q ∧ |a.2.height| ≤ H :=
      of_decide_eq_true (approx_support product (keep Q H) (unit M X) R hunit K a ha)
    exact ⟨hs.1.trans hQQ,hs.2⟩
  · intro q _ h e he l u β hl hlu
    let F := kernel (X:=X) h e l u β
    change ‖eval F (mul product ((1,unit M X)::R) S)-F (unit M X)‖ ≤ _
    rw [eval_identity_row]
    exact model_approximation h e he β hX hl hlu hQ hH hd hc ht R hr hr1 hR K
end GreenProjectedInverse

namespace GreenProjectedInverse
open GreenPrimeModel
open Atom
section
variable {M : ℕ} [NeZero M]
private theorem nat_val_char (e : AddChar (ZMod M) ℂ) (n : ℕ) :
    e (n:ZMod M) = e 1 ^ n := by
  simpa only [nsmul_eq_mul,mul_one] using e.map_nsmul_eq_pow n (1:ZMod M)
theorem primitive_pull (e : AddChar (ZMod M) ℂ) :
    ∃ q : ℕ, ∃ hq : NeZero q, ∃ h : q∣M, ∃ ψ : AddChar (ZMod q) ℂ,
      ψ.IsPrimitive ∧ pullAdd h ψ = e := by
  let ζ := e 1
  have hζ : ζ^M = 1 := by rw [← nat_val_char, ZMod.natCast_self,AddChar.map_zero_eq_one]
  let q := orderOf ζ
  have hd : q ∣ M := orderOf_dvd_of_pow_eq_one hζ
  haveI : NeZero q := ⟨fun he => (NeZero.ne M) (zero_dvd_iff.mp (he ▸ hd))⟩
  let ψ := AddChar.zmodChar q (pow_orderOf_eq_one ζ)
  refine ⟨q,inferInstance,hd,ψ,AddChar.zmodChar_primitive_of_primitive_root q (IsPrimitiveRoot.orderOf ζ),?_⟩
  ext x
  rw [← ZMod.natCast_zmod_val x]
  change ψ (ZMod.castHom hd (ZMod q) (↑x.val)) = _
  rw [map_natCast,AddChar.zmodChar_apply',nat_val_char]
def response {X : ℝ} (s : Series (Atom M X)) (H : ZMod M → ℂ)
    (l u β : ℝ) : ℂ :=
  (∑ z : (ZMod M)ˣ, H z * ∫ x in l..u, eval (value x z) s * GreenMellin.oscillation 0 β x)/(M.totient:ℂ)
private theorem normalized_response {X l u : ℝ} (hX : 1<X)
    (hl : X≤l) (hlu : l≤u) (s : Series (Atom M X)) {q : ℕ} (h : q∣M)
    (e : AddChar (ZMod q) ℂ) (β : ℝ) :
    response s (pullAdd h e) l u β = eval (kernel h e l u β) s * (u:ℂ) := by
  rw [tested_integral s h e β hX hl hlu]
  unfold response
  have hx : (u:ℂ) ≠ 0 := by exact_mod_cast ((zero_lt_one.trans hX).trans_le (hl.trans hlu)).ne'
  rw [← div_div,mul_comm _ (u:ℂ),mul_div_cancel₀ _ hx]
theorem additive_response {X l u H L E : ℝ} {Q : ℕ}
    (hX : 1<X) (hl : X≤l) (hlu : l≤u) (Z W : Series (Atom M X))
    (hm : Models Z W Q H L E) (e : AddChar (ZMod M) ℂ) (β : ℝ) :
    ‖response (mul product ((1,unit M X)::Z) W) e l u β - response [(1,unit M X)] e l u β‖ ≤ u*E := by
  obtain ⟨q,hq,h,ψ,hψ,rfl⟩ := primitive_pull e
  rw [normalized_response hX hl hlu,normalized_response hX hl hlu,←sub_mul,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg ((zero_lt_one.trans hX).trans_le (hl.trans hlu)).le,mul_comm u]
  apply mul_le_mul_of_nonneg_right _ ((zero_lt_one.trans hX).trans_le (hl.trans hlu)).le
  simpa only [eval_cons,eval_nil,one_mul,add_zero] using hm.test q h ψ hψ β hl hlu
end
end GreenProjectedInverse

namespace GreenShort
open Complex GreenProjectedInverse GreenFamilyDetector GreenMellin GreenDyadicMinor
open scoped Classical
def atomPeriod {M k : ℕ} (χ : DirichletCharacter ℂ M) (H : ZMod k→ℂ)
    (v : (ZMod (Nat.lcm k χ.conductor))ˣ) : ℂ :=
  H (ZMod.unitsMap (Nat.dvd_lcm_left ..) v) *
    χ.primitiveCharacter (ZMod.unitsMap (Nat.dvd_lcm_right ..) v)
theorem atomPeriod_unit {M k : ℕ} (hk : k∣M) (χ : DirichletCharacter ℂ M) (H : ZMod k→ℂ)
    (v : (ZMod M)ˣ) :
    atomPeriod χ H (ZMod.unitsMap (Nat.lcm_dvd hk χ.conductor_dvd_level) v) = H (ZMod.unitsMap hk v)*χ v := by
  have comp {m t : ℕ} (hm : m∣t) (ht : t∣M) : ZMod.unitsMap hm (ZMod.unitsMap ht v)=ZMod.unitsMap (hm.trans ht) v :=
    DFunLike.congr_fun (ZMod.unitsMap_comp hm ht) v
  unfold atomPeriod
  rw [comp,comp]
  congr 1
  have he := changeLevel_eq_cast_of_dvd χ.primitiveCharacter χ.conductor_dvd_level v
  rw [changeLevel_primitiveCharacter] at he
  simpa only [ZMod.unitsMap_val] using he.symm
private theorem unit_reduction {m M n : ℕ} (h : m∣M) (hn : n.Coprime M) :
    ZMod.unitsMap h (ZMod.unitOfCoprime n hn)= ZMod.unitOfCoprime n (hn.coprime_dvd_right h) := by
  apply Units.ext
  simp [ZMod.unitsMap_def]
theorem atomPeriod_nat {M k n : ℕ} (hk : k∣M) (χ : DirichletCharacter ℂ M) (H : ZMod k→ℂ)
    (hn : n.Coprime M) : unitValue (atomPeriod χ H) n = H n*χ (n:ZMod M) := by
  have h := atomPeriod_unit hk χ H (ZMod.unitOfCoprime n hn)
  rw [unit_reduction,unit_reduction,ZMod.coe_unitOfCoprime] at h
  have hm' : n.Coprime (k.lcm χ.conductor) := hn.coprime_dvd_right (Nat.lcm_dvd hk χ.conductor_dvd_level)
  rw [unitValue,dif_pos hm']
  exact h
theorem split_test {X : ℝ} (A : Envelope X) (t β x : ℝ) :
    test A.val t β x = ((A.val x:ℂ)*oscillation t 0 x)*oscillation 0 β x := by
  rw [test,mul_assoc,Atom.phase_product]
section
variable {M k : ℕ}
include M k
def actualRow {X : ℝ} (H : ZMod k→ℂ) (β a b : ℝ) (v : Atom M X) : ℂ :=
  ∑ p∈Ioc ⌊a⌋₊ ⌊b⌋₊, logPrime p*H p*oscillation 0 β p*atomNat p v
def modelRow [NeZero M] (hk : k∣M) {X : ℝ} (H : ZMod k→ℂ) (β a b : ℝ)
    (Z : Series (Atom M X)) (v : Atom M X) : ℂ :=
  (∑ u : (ZMod M)ˣ, H (ZMod.unitsMap hk u)*∫ x in a..b, oscillation 0 β x *
    (1+eval (Atom.value x u) Z)*Atom.value x u v)/(M.totient:ℂ)
private theorem physical_row [NeZero M] (hk : k∣M) {X a b : ℝ}
    (H : ZMod k→ℂ) (β : ℝ) (hX : 1<X) (ha : X≤a) (hab : a≤b)
    (Z : Series (Atom M X)) (v : Atom M X) :
    (∫ x in a..b, test v.envelope.val v.height β x*((∑ u : (ZMod M)ˣ,
      atomPeriod v.character H (ZMod.unitsMap (Nat.lcm_dvd hk v.character.conductor_dvd_level) u)*
      (1+eval (Atom.value x u) Z))/(M.totient:ℂ))) = modelRow hk H β a b Z v := by
  rw [modelRow,sum_weighted_integral hab (fun u => H (ZMod.unitsMap hk u)),←intervalIntegral.integral_div]
  · apply intervalIntegral.integral_congr; intro x _
    dsimp only
    rw [←mul_div_assoc,mul_sum]
    congr 1; apply sum_congr rfl; intro u _
    rw [atomPeriod_unit hk,split_test]
    dsimp only [Atom.value]; ring
  · intro u
    exact ((Atom.phase_continuous _ _ (by linarith)).mul (continuousOn_const.add
      (Atom.eval_cont (hX.trans_le ha) Z u))).mul (Atom.value_cont (hX.trans_le ha) v u)
private theorem actual_row (hk : k∣M) {X a b : ℝ} (H : ZMod k→ℂ)
    (β : ℝ) (v : Atom M X) (small : ∀ p, p.Prime → p∣M → p≤⌊a⌋₊) :
    (∑ p∈Ioc ⌊a⌋₊ ⌊b⌋₊, test v.envelope.val v.height β p*
      (if p.Prime then (Real.log (p:ℝ):ℂ)*unitValue (atomPeriod v.character H) p else 0)) =
      actualRow H β a b v := by
  apply sum_congr rfl
  intro p hp
  by_cases prime : p.Prime
  · have cop := prime.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt (mem_Ioc.mp hp).1) (small p prime h))
    rw [if_pos prime,atomPeriod_nat hk _ _ cop,split_test]
    simp only [logPrime,prime,if_true,atomNat,archWeight]; ring
  · simp [prime,logPrime]
end
section
variable {M k : ℕ} {X : ℝ} (H : ZMod k→ℂ) (β a b : ℝ) (W : Series (Atom M X))
def actualSeries : ℂ :=
  ∑ p∈Ioc ⌊a⌋₊ ⌊b⌋₊, logPrime p*H p*oscillation 0 β p*eval (atomNat p) W
private theorem actual_eval :
    actualSeries H β a b W=eval (actualRow H β a b) W := by
  induction W with
  | nil => simp [actualSeries]
  | cons w s ih =>
    rw [eval_cons,←ih]
    simp only [actualSeries,eval_cons,mul_add,sum_add_distrib,actualRow,mul_sum]
    congr 1; apply sum_congr rfl; intros; ring
end
private theorem model_eval {M k : ℕ} [NeZero M] (hk : k∣M) {X a b : ℝ} (ha : 1<a) (hab : a≤b)
    (H : ZMod k→ℂ) (β : ℝ) (Z W : Series (Atom M X)) :
    response (mul Atom.product ((1,Atom.unit M X)::Z) W) (fun y => H (ZMod.castHom hk (ZMod k) y)) a b β =
      eval (modelRow hk H β a b Z) W := by
  let G := fun (u : (ZMod M)ˣ) (x : ℝ) => oscillation 0 β x*(1+eval (Atom.value x u) Z)
  have hc (u : (ZMod M)ˣ) : ContinuousOn (G u) (Set.Icc a b) := by
    apply ContinuousOn.mul _ (continuousOn_const.add (Atom.eval_cont ha Z u))
    exact Atom.phase_continuous _ _ (by linarith)
  apply Eq.trans _ (Atom.integral_rows ha hab W (fun z => H (ZMod.unitsMap hk z)) G hc (M.totient:ℂ))
  unfold response
  congr 1; apply sum_congr rfl; intro u _
  congr 1
  apply intervalIntegral.integral_congr; intro x _
  dsimp only [G]
  rw [eval_mul Atom.product _ (Atom.value_product _ _),eval_cons,Atom.value_unit]
  ring
private theorem eval_error {ι : Type*} (s : Series ι) (f g : ι→ℂ) (E : ℝ)
    (h : ∀ w∈s, ‖f w.2-g w.2‖≤E) : ‖eval f s-eval g s‖ ≤ mass s*E := by
  have hsub : eval f s-eval g s = eval (fun x => f x-g x) s := by
    clear h
    induction s with
    | nil => simp
    | cons a s ih => simp only [eval_cons]; linear_combination ih
  rw [hsub]; exact norm_eval _ s h
theorem series_response {η B : ℝ} (hη : 0<η) (hη' : η≤1/8) (hB : 100≤B) (hBη : 4≤B*η) :
    ∀ᶠ T : ℝ in atTop, ∀ (M k : ℕ) [NeZero M] [NeZero k] (hk : k∣M),
    ∀ (X a b : ℝ) (hX : 1<X), T^B≤a → X≤a → a≤b → b≤T^(2*B) →
    (∀ p, p.Prime → p∣M → p≤⌊a⌋₊) → ∀ (H : ZMod k→ℂ) (C : ℝ), 0<C → (∀ u : (ZMod k)ˣ, ‖H u‖≤C) →
    ∀ (hd : ∀ z∈zeroLabels T (1-η) T (by linarith), z.1∣M)
      (hr : ∀ z∈zeroLabels T (1-η) T (by linarith), realPart z≤1) (β J K : ℝ) (W : Series (Atom M X)),
      J≤T → (∀ w∈W, (k.lcm w.2.character.conductor:ℝ)≤J ∧ |w.2.height|≤K) →
      let Z := rootSeries T hX (zeroLabels T (1-η) T (by linarith)) hd hr
      ‖actualSeries H β a b W -
        response (mul Atom.product ((1,Atom.unit M X)::Z) W) (fun y => H (ZMod.castHom hk (ZMod k) y)) a b β‖
        ≤ mass W*(C*J*(3*(b/T^(9/20:ℝ)))*(3+(b/X)*K+b*|β|)) := by
  filter_upwards [periodic_prime_model hη hη' hB hBη,eventually_gt_atTop (1:ℝ)] with T hR hT
  intro M k _ _ hk X a b hX hTa ha hab hbT small H C hC hH hd hr β J K W hJ hW
  let Z := rootSeries T hX (zeroLabels T (1-η) T (show 0<1-η by linarith)) hd hr
  dsimp only
  rw [actual_eval,model_eval hk (hX.trans_le ha) hab]
  apply eval_error
  intro w hw
  obtain ⟨hc,ht⟩ := hW w hw
  let v := w.2
  let m := k.lcm v.character.conductor
  let : NeZero m := ⟨Nat.lcm_ne_zero (NeZero.ne k) v.character.conductor_ne_zero⟩
  have hm : m ∣ M := Nat.lcm_dvd hk v.character.conductor_dvd_level
  have hmT : (m:ℝ) ≤ T := hc.trans hJ
  obtain ⟨hF',hFc,hvar⟩ := test_control (zero_lt_one.trans hX) ha hab v.envelope.rate.2 v.height β
  let P := atomPeriod v.character H
  have bound (u) : ‖P u‖ ≤ C := by
    rw [show P u = _ * _ from rfl, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (v.character.primitiveCharacter.norm_le_one _)).trans (hH _)
  have h := hR m hmT a b hTa hab hbT (test v.envelope.val v.height β) hF' hFc P C hC.le bound
  rw [integral_haar_zeroProfile hm P hη' hmT hX hd hr ((zero_lt_one.trans hX).trans_le ha) hab (test v.envelope.val v.height β)
    (fun x hx => (hF' x hx).continuousAt.continuousWithinAt)] at h
  dsimp only [P] at h
  rw [actual_row hk H β v small,physical_row hk H β hX ha hab] at h
  have hf : (((k.lcm w.2.character.conductor).totient):ℝ)≤J := (by exact_mod_cast Nat.totient_le (k.lcm w.2.character.conductor) :
      (((k.lcm w.2.character.conductor).totient):ℝ) ≤ k.lcm w.2.character.conductor).trans hc
  have hJ0 := (Nat.cast_nonneg (k.lcm w.2.character.conductor) : (0:ℝ)≤_).trans hc
  have h0 : 0≤X := (zero_lt_one.trans hX).le
  have hb0 := (h0.trans ha).trans hab
  have hT0 := (zero_lt_one.trans hT).le
  have area := intervalIntegral.integral_nonneg (μ:=volume) hab (fun x _ => norm_nonneg (deriv (test v.envelope.val v.height β) x))
  change ‖test v.envelope.val v.height β a‖+‖test v.envelope.val v.height β b‖+(∫ x in a..b,‖deriv (test v.envelope.val v.height β) x‖) ≤ _ at hvar
  have control := hvar.trans (show 3+(b/X)*|v.height|+b*|β| ≤ 3+(b/X)*K+b*|β| by gcongr)
  apply h.trans
  calc _ ≤ C*(J*(3*(b/T^(9/20:ℝ))*(3+(b/X)*K+b*|β|))) := by
              gcongr
       _ = _ := by ring
end GreenShort

namespace GreenProjectedInverse
open GreenPrimeModel
def rowTest {d q M : ℕ} [NeZero q] (hd : d∣M) (hq : q∣M) (a : ZMod q) (z : ZMod M) : ℂ :=
  divisorWeight d ((ZMod.castHom hd (ZMod d)) (z-1)).val *
    pullAdd hq (ZMod.stdAddChar.mulShift a) (z-1)
theorem rowTest_cast {d q M m : ℕ} [NeZero q] (hd : d∣m) (hq : q∣m) (h : m∣M)
    (a : ZMod q) (z : ZMod M) :
    rowTest hd hq a (ZMod.castHom h (ZMod m) z) = rowTest (hd.trans h) (hq.trans h) a z := by
  have cast {k : ℕ} (hk : k∣m) (x : ZMod M) :
      ZMod.castHom hk (ZMod k) (ZMod.castHom h (ZMod m) x) = ZMod.castHom (hk.trans h) (ZMod k) x :=
    DFunLike.congr_fun (ZMod.castHom_comp hk h) x
  change divisorWeight d _ * ZMod.stdAddChar (a * ZMod.castHom hq (ZMod q) (_ - 1)) =
    divisorWeight d _ * ZMod.stdAddChar (a * ZMod.castHom (hq.trans h) (ZMod q) (z-1))
  rw [←map_one (ZMod.castHom h (ZMod m)),←map_sub,cast,cast]
theorem rowTest_main {d q M : ℕ} [NeZero q] [NeZero M] (hd0 : 0<d)
    (hd : d∣M) (hq : q∣M) (a : ZMod q) :
    (∑ z : (ZMod M)ˣ, rowTest hd hq a z)/(M.totient:ℂ) = mainCoeff d q a := by
  classical
  let m := d.lcm q
  haveI : NeZero m := ⟨Nat.lcm_ne_zero hd0.ne' (NeZero.ne _)⟩
  have hd' : d∣m := Nat.dvd_lcm_left _ _
  have hq' : q∣m := Nat.dvd_lcm_right _ _
  have h : m∣M := Nat.lcm_dvd hd hq
  let f : ZMod m → ℂ := rowTest hd' hq' a
  have push := push_average (ZMod.unitsMap h) (ZMod.unitsMap_surjective h) (fun u => f u)
  simp only [ZMod.card_units_eq_totient,ZMod.unitsMap_val] at push
  change (∑ z : (ZMod M)ˣ, f (ZMod.castHom h (ZMod m) z))/_ = _ at push
  simp only [f,rowTest_cast] at push
  rw [push,mainCoeff,dif_neg hd0.ne']
  rfl
end GreenProjectedInverse

namespace GreenProjectedInverse
open GreenPrimeModel
open scoped ZMod
open Atom
def responseMap {M : ℕ} [NeZero M] {X : ℝ} (s : Series (Atom M X)) (l u β : ℝ) :
    (ZMod M → ℂ) →ₗ[ℂ] ℂ where
  toFun H := response s H l u β
  map_add' f g := by simp only [response,Pi.add_apply,add_mul,sum_add_distrib,add_div]
  map_smul' c f := by simp only [response,Pi.smul_apply,smul_eq_mul,mul_assoc,←mul_sum,RingHom.id_apply]; ring
section
variable {M d q : ℕ} [NeZero M]
theorem row_bound [NeZero q] [NeZero d] (hd : d∣M) (hq : q∣M)
    (a : ZMod q) (hs : Squarefree d) (μ : (ZMod M → ℂ) →ₗ[ℂ] ℂ) {E : ℝ}
    (hμ : ∀ e : AddChar (ZMod M) ℂ, ‖μ e‖ ≤ E) : ‖μ (rowTest hd hq a)‖ ≤ (d:ℝ)^3*E := by
  let w (r : ZMod d) := divisorWeight d r.val
  obtain ⟨c,hc,inv⟩ := periodic_expansion w (fun j => divisor_norm d j.val hs)
  let e (k : ZMod d) := (pullAdd hd (ZMod.stdAddChar.mulShift k)) * (pullAdd hq (ZMod.stdAddChar.mulShift a))
  have decomp : rowTest hd hq a = ∑ k : ZMod d, (c k*e k (-1)) • (e k : ZMod M → ℂ) := by
    funext z
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    change w (ZMod.castHom hd (ZMod d) (z-1)) * _ = _
    rw [inv,sum_mul]
    apply sum_congr rfl
    intro k _
    have hz := (e k).map_add_eq_mul (-1) z
    rw [show -1+z=z-1 by ring] at hz
    simp only [mul_assoc,← hz]
    rfl
  rw [decomp,map_sum]
  apply (norm_sum_le ..).trans
  calc _ ≤ ∑ _ : ZMod d, (d:ℝ)^2*E := by
         apply sum_le_sum; intro k _
         rw [map_smul,smul_eq_mul,norm_mul,norm_mul,AddChar.norm_apply,mul_one]
         exact mul_le_mul (hc _) (hμ _) (norm_nonneg _) (sq_nonneg _)
       _ = _ := by simp; ring
private def reflectMap : (ZMod M → ℂ) →ₗ[ℂ] (ZMod M → ℂ) where
  toFun f x := f (-x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem reflected_row_bound [NeZero q] [NeZero d] (hd : d ∣ M) (hq : q ∣ M)
    (a : ZMod q) (hs : Squarefree d) (μ : (ZMod M → ℂ) →ₗ[ℂ] ℂ) {E : ℝ}
    (hμ : ∀ e : AddChar (ZMod M) ℂ, ‖μ e‖ ≤ E) :
    ‖μ (fun z => rowTest hd hq a (-z))‖ ≤ (d : ℝ)^3 * E := by
  apply row_bound hd hq a hs (μ.comp reflectMap)
  intro e
  exact hμ (e.compAddMonoidHom (-(AddMonoidHom.id (ZMod M))))

theorem reflected_row_mean [NeZero q] (hd0 : 0 < d) (hd : d ∣ M) (hq : q ∣ M)
    (a : ZMod q) :
    (∑ z : (ZMod M)ˣ, rowTest hd hq a (-(z : ZMod M))) / (M.totient : ℂ) =
      mainCoeff d q a := by
  rw [← rowTest_main hd0 hd hq a]
  congr 1
  exact Equiv.sum_comp (Equiv.neg (ZMod M)ˣ) (fun z : (ZMod M)ˣ => rowTest hd hq a (z : ZMod M))

theorem reflected_divisor_response [NeZero d] [NeZero q]
    (hd : d∣M) (hq : q∣M) (a : ZMod q) (hs : Squarefree d)
    {X l u H L E : ℝ} {Q : ℕ} (hX : 1<X) (hl : X≤l) (hlu : l≤u)
    (Z W : Series (Atom M X)) (hm : Models Z W Q H L E) (β : ℝ) :
    ‖response (mul product ((1,unit M X)::Z) W) (fun z => rowTest hd hq a (-z)) l u β -
      mainCoeff d q a * ∫ x in l..u, GreenMellin.oscillation 0 β x‖ ≤ (d:ℝ)^3*(u*E) := by
  let s := mul product ((1,unit M X)::Z) W
  let H₀ := fun z => rowTest hd hq a (-z)
  have h := reflected_row_bound hd hq a hs (responseMap s l u β - responseMap [(1,unit M X)] l u β)
    (additive_response hX hl hlu Z W hm · β)
  change ‖response s H₀ l u β - response [(1,unit M X)] H₀ l u β‖ ≤ _ at h
  have hbase : response [(1,unit M X)] H₀ l u β = mainCoeff d q a * ∫ x in l..u, GreenMellin.oscillation 0 β x := by
    simp only [response,eval_cons,eval_nil,value_unit,one_mul,add_zero,← sum_mul]
    rw [← reflected_row_mean (NeZero.pos d) hd hq a]
    dsimp only [H₀]; ring
  exact hbase ▸ h
end
end GreenProjectedInverse

namespace GreenMajorRows
open GreenPrimeModel GreenDyadicMinor GreenShort GreenProjectedInverse
theorem numerator_unit (r : ℚ) : IsUnit (r.num : ZMod r.den) := by
  simpa [isCoprime_zero_right] using r.isCoprime_num_den.map (Int.castRingHom (ZMod r.den))
theorem phase_rat (r : ℚ) (n : ℕ) :
    phase (n*(r:ℝ)) = @ZMod.stdAddChar r.den ⟨r.den_nz⟩ ((r.num:ZMod r.den)*n) := by
  let : NeZero r.den := ⟨r.den_nz⟩
  have h := ZMod.stdAddChar_coe (N:=r.den) (r.num*n)
  push_cast at h
  rw [h]
  unfold phase
  rw [Rat.cast_def]
  push_cast; congr 1; ring
def baseTest (d q : ℕ) [NeZero q] (a : ZMod q) : ZMod (d.lcm q) → ℂ :=
  fun z => rowTest (Nat.dvd_lcm_left ..) (Nat.dvd_lcm_right ..) (-a) (-z)
theorem base_bound {d q : ℕ} [NeZero q] (hs : Squarefree d) (a : ZMod q) (x : ZMod (d.lcm q)) :
    ‖baseTest d q a x‖ ≤ (d:ℝ)^2 := by
  let : NeZero (d.lcm q) := ⟨Nat.lcm_ne_zero hs.ne_zero (NeZero.ne _)⟩
  simpa only [baseTest,rowTest,norm_mul,AddChar.norm_apply,mul_one] using divisor_norm d
    ((ZMod.castHom (Nat.dvd_lcm_left d q) (ZMod d)) (-x-1)).val hs
theorem base_nat {d q p : ℕ} [NeZero q] (a : ZMod q) (hp : 0<p) :
    baseTest d q a p = mirrorWeight d (p+1) * ZMod.stdAddChar (a*((p+1:ℕ):ZMod q)) := by
  change divisorWeight d ((ZMod.castHom (Nat.dvd_lcm_left d q) (ZMod d)) (-(p:ZMod (d.lcm q))-1)).val *
    ZMod.stdAddChar ((-a) * ZMod.castHom (Nat.dvd_lcm_right d q) (ZMod q) (-(p:ZMod (d.lcm q))-1)) = _
  simp only [map_sub,map_neg,map_natCast,map_one,mirrorWeight,Nat.cast_add,Nat.cast_one]
  rw [show -(p:ZMod d)-1 = -((p:ZMod d)+1) by ring,
    show (-a)*(-(p:ZMod q)-1) = a*((p:ZMod q)+1) by ring]
theorem osc_phase (β x : ℝ) : GreenMellin.oscillation 0 (2*Real.pi*β) x = phase (x*β) := by
  unfold GreenMellin.oscillation phase
  simp only [zero_mul,zero_add]
  congr 3 <;> ring
def raw {M : ℕ} {X : ℝ} (W : Series (Atom M X)) (r : ℚ) (β : ℝ) (d l u : ℕ) : ℂ :=
  have : NeZero r.den := ⟨r.den_nz⟩
  ∑ p∈Ioc l u, logPrime p * baseTest d r.den (r.num:ZMod r.den) p *
    GreenMellin.oscillation 0 (2*Real.pi*β) p * eval (atomNat p) W
theorem seriesRow_eq {M D l u : ℕ} {X : ℝ} (W : Series (Atom M X)) (r : ℚ) (β : ℝ) :
    seriesRow W ((r:ℝ)+β) D l u = phase β * ∑ d ∈ (Icc 1 D).filter Squarefree, raw W r β d l u := by
  have : NeZero r.den := ⟨r.den_nz⟩
  unfold raw seriesRow correctingWeight
  rw [sum_comm,mul_sum]
  apply sum_congr rfl; intro p hp
  simp only [mul_sum,sum_mul]
  by_cases hprime : p.Prime
  swap
  · simp [logPrime,hprime]
  apply sum_congr rfl; intro d hd
  rw [base_nat _ hprime.pos,←phase_rat,osc_phase,Nat.cast_add,Nat.cast_one]
  have hphase : phase (((p:ℝ)+1)*((r:ℝ)+β))=phase β*phase (((p:ℝ)+1)*(r:ℝ))*phase ((p:ℝ)*β) := by
    rw [←phase_add,←phase_add]; congr 1; ring
  rw [hphase]
  ring
theorem main_integral (β a b : ℝ) (c : ℂ) :
    phase β*(c*∫ x in a..b, GreenMellin.oscillation 0 (2*Real.pi*β) x) =
      ∫ x in a..b, c*phase ((x+1)*β) := by
  rw [← mul_assoc,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr; intro x _
  dsimp only
  rw [osc_phase,show (x+1)*β=β+x*β by ring,phase_add]
  ring
theorem combine {M D l v : ℕ} {X b : ℝ} (W : Series (Atom M X)) (r : ℚ) (β : ℝ) {e : ℝ}
    (he : 0≤e)
    (est : ∀ d ∈ (Icc 1 D).filter Squarefree,
      ‖raw W r β d l v - @mainCoeff d r.den ⟨r.den_nz⟩ (-(r.num:ZMod r.den)) *
        ∫ x in (l:ℝ)..b, GreenMellin.oscillation 0 (2*Real.pi*β) x‖ ≤ (d:ℝ)^3*e) :
    ‖seriesRow W ((r:ℝ)+β) D l v -
      ∫ x in (l:ℝ)..b, @totalCoeff D r.den ⟨r.den_nz⟩ (-(r.num:ZMod r.den)) * phase ((x+1)*β)‖ ≤ (D:ℝ)^4*e := by
  have : NeZero r.den := ⟨r.den_nz⟩
  rw [seriesRow_eq _ _ _,← main_integral,←mul_sub,norm_mul,norm_phase,one_mul,totalCoeff,sum_mul,←sum_sub_distrib]
  exact sum_divisor_errors D _ he est
end GreenMajorRows

namespace GreenProjectedInverse
open Real GreenFamilyDetector
open scoped Classical
private theorem absorb_scale (C : ℝ) {a b : ℝ} (hab : a<b) :
    ∀ᶠ T : ℝ in atTop, C*T^a ≤ T^b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr hab)).eventually (eventually_ge_atTop C),
    eventually_gt_atTop (0:ℝ)] with T hC hT
  conv_rhs => rw [show b=(b-a)+a by ring,rpow_add hT]
  exact mul_le_mul_of_nonneg_right hC (rpow_nonneg hT.le _)
private theorem floor_half {y : ℝ} (hy : 1≤y) : y/2 ≤ (⌊y⌋₊:ℝ) := by
  have h := Nat.lt_floor_add_one y
  have hh : (1:ℝ)≤⌊y⌋₊ := by exact_mod_cast (Nat.one_le_floor_iff y).mpr hy
  linarith
def closedSeries (T η : ℝ) (hη : η≤1/8) {X : ℝ} (hX : 1<X) : Series (Atom (commonLevel T) X) :=
  have hσ : 0<1-η := by linarith
  rootSeries T hX (zeroLabels T (1-η) T hσ) (fun _ h => label_dvd_common h)
    (fun _ h => (label_range h).2.le)
theorem corrected_projection_loss {T θ : ℝ} (hT : 1≤T) (hθ : 0≤θ) :
    (⌊T^(θ/100)⌋₊:ℝ)^4*T^(-θ/6) ≤ T^(-θ/8) := by
  have hT0 := zero_lt_one.trans_le hT
  calc _ ≤ (T^(θ/100))^4*T^(-θ/6) := by gcongr; exact Nat.floor_le (by positivity)
       _ = T^((θ/100)*4+(-θ/6)) := by rw [← rpow_mul_natCast hT0.le, ← rpow_add hT0]; norm_num
       _ ≤ _ := rpow_le_rpow_of_exponent_le hT (by linarith)
theorem projected_prime_scale :
    ∃ η B θ : ℝ, ∃ hη : η≤1/8, 0<η ∧ 100≤B ∧ 4≤B*η ∧ 0<θ ∧ θ≤1/10000 ∧
      ∀ᶠ T : ℝ in atTop, ∀ {X : ℝ} (hX : 1<X), T^B ≤ X →
        ∃ W, Models (closedSeries T η hη hX) W ⌊T^θ⌋₊ (T^θ) (T^(1/1000:ℝ)) (T^(-θ/6)) := by
  let s : ℝ := 1/1000000
  obtain ⟨σ,B₀,hσ,_,hσ1,hB₀,HW⟩ := siegel_mass (show 0<s by norm_num [s])
  let η := min (1/8:ℝ) (1-σ)
  let B := max (max 100 B₀) (4/η)
  let θ : ℝ := 1/10000
  have hη : 0 < η := lt_min (by norm_num) (by linarith)
  have hη' : η≤1/8 := min_le_left ..
  have hB : 100 ≤ B := (le_max_left ..).trans (le_max_left ..)
  have hB' : B₀ ≤ B := (le_max_right ..).trans (le_max_left ..)
  have hBη : 4≤B*η := (div_le_iff₀ hη).mp (le_max_right ..)
  have hθ : 0<θ := by dsimp [θ]; positivity
  have Hθ : θ≤1/10000 := le_rfl
  have hησ : σ≤1-η := by have hh : η≤1-σ := min_le_right ..; linarith
  refine ⟨η,B,θ,hη',hη,hB,hBη,hθ,Hθ,?_⟩
  filter_upwards [HW,absorb_scale 2 (show s-θ/5 < -θ/6 by norm_num [s,θ]),
    (tendsto_rpow_atTop (show 0<θ/5 by linarith)).eventually (eventually_ge_atTop (432:ℝ)),
    (tendsto_rpow_atTop (show 0<3*θ/10 by linarith)).eventually (eventually_ge_atTop (24:ℝ)),
    eventually_gt_atTop (1:ℝ)] with T hw herr hgauss htime hT
  intro X hX hXB
  let Q := ⌊T^θ⌋₊
  let d := T^(-θ/5)
  have hp := zero_lt_one.trans hT
  have hQ' : 1≤T^θ := one_le_rpow hT.le hθ.le
  have hQ : 0<Q := (Nat.one_le_floor_iff _).mpr hQ'
  have hd : 0<d := rpow_pos_of_pos hp _
  have hc : 216 ≤ (Q:ℝ)*d^4 := by
    have hh := mul_le_mul_of_nonneg_right (floor_half hQ') (pow_nonneg hd.le 4)
    calc 216 ≤ T^(θ/5)/2 := by linarith
         _ = T^θ/2*d^4 := by
           dsimp [d]; rw [div_mul_eq_mul_div,← rpow_mul_natCast hp.le, ←rpow_add hp]
           congr 2; norm_num
         _ ≤ _ := hh
  have ht : 24 ≤ d*Real.sqrt (T^θ) := by
    dsimp [d]; rw [sqrt_eq_rpow, ←rpow_mul hp.le, ←rpow_add hp]
    rwa [show -θ/5 + θ*(1/2) = 3*θ/10 by ring]
  have hS : zeroLabels T (1-η) T (by linarith : 0<1-η) ⊆ zeroLabels T σ T hσ := by
    rw [←label_filter hσ hησ]
    exact filter_subset .. 
  let R := closedSeries T η hη' hX
  let r := 1-T^(-s)
  have hr1 : r<1 := by dsimp [r]; linarith [rpow_pos_of_pos hp (-s)]
  have hR : mass R ≤ r := by
    have h := rootSeries_budget hX hp ((rpow_le_rpow_of_exponent_le hT.le hB').trans hXB)
      (zeroLabels T (1-η) T (by linarith : 0<1-η)) (fun _ ha => label_dvd_common ha)
      (fun _ ha => (label_range ha).2.le) (fun _ ha => (by linarith : 0≤1-η).trans (label_range ha).1)
    apply h.trans
    exact (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => mul_nonneg (by positivity) (exp_pos _).le)).trans hw
  have hr := (mass_nonneg R).trans hR
  have hcost : 1/(1-r) = T^s := by simp [r,rpow_neg hp.le]
  obtain ⟨K,hK⟩ := exists_pow_lt_of_lt_one hd hr1
  have hK' : r^(K+1) ≤ d := by rw [pow_succ]; exact (mul_le_of_le_one_right (pow_nonneg hr K) hr1.le).trans hK.le
  obtain ⟨W,hW⟩ := raw_model hX R hR hr1 hQ hQ' hd.le hc ht K
  refine ⟨W,hW.mass_le.trans (hcost.le.trans (rpow_le_rpow_of_exponent_le hT.le (by norm_num [s]))),hW.support,?_⟩
  intro q _ h e he l u β hl hlu
  apply (hW.test q h e he β hl hlu).trans
  apply le_trans _ herr
  have h' : r/(1-r) ≤ T^s := (div_le_div_of_nonneg_right hr1.le (by linarith)).trans_eq hcost
  have h1 : 1 ≤ T^s := one_le_rpow hT.le (by norm_num [s])
  calc r^(K+1)+r/(1-r)*d ≤ T^s*d+T^s*d := add_le_add (hK'.trans (le_mul_of_one_le_left hd.le h1)) (mul_le_mul_of_nonneg_right h' hd.le)
       _ = 2*T^(s-θ/5) := by dsimp [d]; rw [sub_eq_add_neg,rpow_add hp]; ring
end GreenProjectedInverse

namespace GreenProjectedInverse
open Real
theorem primes_common {T : ℝ} {l p : ℕ} (hl : ⌊T⌋₊ ≤ l) (hp : p.Prime)
    (h : p∣commonLevel T) : p≤l := (hp.dvd_factorial.mp h).trans hl
theorem arc_budgets {B θ : ℝ} (hB : 100≤B) (hθ : 0<θ) (hθ' : θ≤1/10000) :
    let δ := 1/(12*B)
    0<δ ∧ δ≤1/4 ∧ ∀ᶠ T : ℝ in atTop,
      let Q := ⌊T^θ⌋₊
      let D := ⌊T^(θ/100)⌋₊
      ((Q^3*D:ℕ):ℝ) ≤ T^(3/100:ℝ) ∧
      (T^(1/5:ℝ)*Q^3*D ≤ T^(21/100:ℝ)) ∧
      (T^(1/1000:ℝ)*D^4*T^(21/100:ℝ)*(3+T^(θ/3+θ)+10*T^(1/5:ℝ))*6/T^(9/20:ℝ) ≤ T^(-3/100:ℝ)) ∧
      ∀ {X : ℝ}, T^B≤X → X≤T^(2*B) →
        X^δ ≤ T^(17/100:ℝ) ∧ (3+T^(θ/3+θ))*Q^3*D^4 ≤ X^(δ/16) ∧
        T^(1/1000:ℝ)*X^(1-δ/8) ≤ X*T^(-1/200:ℝ) := by
  let δ := 1/(12*B)
  have hBp : 0 < B := by linarith
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hδ' : δ≤1/4 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  refine ⟨hδ,hδ',?_⟩
  filter_upwards [(tendsto_rpow_atTop (show (0:ℝ)<1/1000 by norm_num)).eventually
    (eventually_ge_atTop (100:ℝ)),eventually_ge_atTop (1:ℝ)] with T h100 hT
  let Q := ⌊T^θ⌋₊
  let D := ⌊T^(θ/100)⌋₊
  have hp := zero_lt_one.trans_le hT
  have mono {a b : ℝ} (h : a≤b) := rpow_le_rpow_of_exponent_le hT h
  let ε : ℝ := 1/1000
  have floor_pow {a : ℝ} {n : ℕ} (ha : a*n≤ε) : (⌊T^a⌋₊:ℝ)^n ≤ T^ε := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) n).trans
    rw [←rpow_mul_natCast hp.le]
    exact mono ha
  have q3 : (Q:ℝ)^3 ≤ T^ε := floor_pow (by dsimp [ε]; linarith)
  have d1 : (D:ℝ) ≤ T^ε := (Nat.floor_le (by positivity)).trans (mono (by dsimp [ε]; linarith))
  have d4 : (D:ℝ)^4 ≤ T^ε := floor_pow (by dsimp [ε]; linarith)
  have absorb {C a b : ℝ} (hc : C≤100) (hab : 1/1000+a≤b) : C*T^a ≤ T^b :=
    (mul_le_mul_of_nonneg_right (hc.trans h100) (rpow_nonneg hp.le a)).trans
      ((rpow_add hp _ _).symm.le.trans (mono hab))
  have cross : (Q:ℝ)^3*D ≤ T^(ε+ε) := by rw [rpow_add hp]; gcongr
  refine ⟨?_,?_,?_,?_⟩
  · push_cast; exact cross.trans (mono (by norm_num [ε]))
  · change T^(1/5:ℝ)*(Q:ℝ)^3*D ≤ _
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left cross (by positivity)).trans
      ((rpow_add hp ..).symm.le.trans (mono (by norm_num [ε])))
  · have v : 3+T^(θ/3+θ)+10*T^(1/5:ℝ) ≤ 14*T^(1/5:ℝ) := by
      linarith [one_le_rpow hT (show 0≤(1/5:ℝ) by norm_num),mono (show θ/3+θ≤1/5 by linarith)]
    rw [div_le_iff₀ (rpow_pos_of_pos hp _),←rpow_add hp]
    calc _ ≤ T^(1/1000:ℝ)*T^ε*T^(21/100:ℝ)*(14*T^(1/5:ℝ))*6 := by gcongr
         _ = 84*T^(1/1000+ε+21/100+1/5) := by simp only [rpow_add hp]; ring
         _ ≤ _ := absorb (by norm_num) (by norm_num [ε])
  · intro X hX hY
    have hXp := (rpow_pos_of_pos hp B).trans_le hX
    have low {a : ℝ} (ha : 0≤a) : T^(B*a) ≤ X^a := by
      rw [rpow_mul hp.le]; exact rpow_le_rpow (rpow_nonneg hp.le _) hX ha
    have hBδ : B*δ=1/12 := by dsimp [δ]; field_simp
    refine ⟨?_,?_,?_⟩
    · apply (rpow_le_rpow hXp.le hY hδ.le).trans
      rw [←rpow_mul hp.le]; apply mono; linarith only [hBδ]
    · have hc : 3+T^(θ/3+θ) ≤ 4*T^ε := by
        linarith [one_le_rpow hT (show 0≤ε by norm_num [ε]),mono (show θ/3+θ≤ε by dsimp [ε]; linarith)]
      calc (3+T^(θ/3+θ))*(Q:ℝ)^3*D^4 ≤ (4*T^ε)*T^ε*T^ε := by gcongr
           _ = 4*T^(ε+ε+ε) := by simp only [rpow_add hp]; ring
           _ ≤ T^(B*(δ/16)) := absorb (by norm_num) (by dsimp [ε]; linarith only [hBδ])
           _ ≤ _ := low (by positivity)
    · have lhs : T^(1/1000:ℝ) ≤ T^(-1/200:ℝ)*X^(δ/8) := by
        apply le_trans _ (mul_le_mul_of_nonneg_left (low (a:=δ/8) (by positivity)) (by positivity))
        rw [←rpow_add hp]
        exact mono (by linarith only [hBδ])
      rw [rpow_sub hXp,rpow_one]
      rw [show T^(1/1000:ℝ)*(X/X^(δ/8))=X*(T^(1/1000:ℝ)/X^(δ/8)) by ring]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (rpow_pos_of_pos hXp _)).mpr lhs) hXp.le
end GreenProjectedInverse

namespace GreenMajorRows
open Real GreenProjectedInverse GreenFamilyDetector
open GreenPrimeModel GreenDyadicMinor GreenShort
open scoped Classical
/-- Cost of translating the oscillation from x-1 to x+1. -/
theorem plus_integral_shift {l b β : ℝ} (hl : 0 ≤ l) (hlb : l ≤ b) (c : ℂ) :
    ‖(∫ x in l..b, c * phase ((x+1)*β)) - ∫ x in l..b, c * phase ((x-1)*β)‖ ≤
      ‖c‖ * (16 * |β|) * b := by
  have hphase : ‖phase (2*β) - 1‖ ≤ 16 * |β| := by
    have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x:=2*Real.pi*(2*β))
    rw [mul_comm Complex.I] at h
    apply h.trans
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_of_pos Real.pi_pos]
    simp only [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    nlinarith [mul_nonneg (le_of_lt (sub_pos.mpr Real.pi_lt_four)) (abs_nonneg β)]
  rw [← intervalIntegral.integral_sub ((by unfold phase; fun_prop : Continuous _).intervalIntegrable ..)
    ((by unfold phase; fun_prop : Continuous _).intervalIntegrable ..)]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=‖c‖*(16*|β|))
    (a:=l) (b:=b) (f:=fun x => c * phase ((x+1)*β) - c * phase ((x-1)*β)) ?_).trans
  · rw [abs_of_nonneg (sub_nonneg.mpr hlb)]
    exact mul_le_mul_of_nonneg_left (sub_le_self b hl) (by positivity)
  · intro x _
    rw [show (x+1)*β=(x-1)*β+2*β by ring,phase_add]
    rw [show c*(phase ((x-1)*β)*phase (2*β))-c*phase ((x-1)*β) =
      (c * phase ((x-1)*β))*(phase (2*β)-1) by ring, norm_mul,norm_mul,norm_phase,mul_one]
    exact mul_le_mul_of_nonneg_left hphase (norm_nonneg _)

theorem plus_beta_budget {T B θ N β : ℝ}
    (hT : 16 * (8:ℝ)^64 ≤ T) (hB : 100 ≤ B) (hθ : θ ≤ 1/10000)
    (hN : T^B ≤ N) (hβ : |β| ≤ T^(1/5:ℝ)/N) :
    (8:ℝ)^64*(16*|β|) ≤ T^(-θ/8) := by
  have ht : 1 ≤ T := (by norm_num : (1:ℝ) ≤ 16*8^64).trans hT
  have hp : 0 < T := zero_lt_one.trans_le ht
  have hn : 0 < N := (rpow_pos_of_pos hp _).trans_le hN
  calc
    (8:ℝ)^64*(16*|β|) = (16*8^64)*|β| := by ring
    _ ≤ (16*8^64)*(T^(1/5:ℝ)/N) := by gcongr
    _ ≤ _ := by
      rw [← mul_div_assoc,div_le_iff₀ hn]
      calc
        16*8^64*T^(1/5:ℝ) ≤ T^(1:ℝ)*T^(1/5:ℝ) := by rw [rpow_one]; gcongr
        _ ≤ T^(-θ/8)*T^B := by
          rw [← rpow_add hp,← rpow_add hp]
          exact rpow_le_rpow_of_exponent_le ht (by linarith)
        _ ≤ _ := mul_le_mul_of_nonneg_left hN (rpow_nonneg hp.le _)


theorem scaled_major {η B θ : ℝ} (hη : 0<η) (hη' : η≤1/8) (hB : 100≤B)
    (hBη : 4≤B*η) (hθ : 0<θ) (hθ' : θ≤1/10000) :
    ∀ᶠ T : ℝ in atTop, ∀ (N : ℝ) (l : ℕ) (b : ℝ) (hl : 1<(l:ℝ)),
      0<N → T^B≤l → (l:ℝ)≤b → b≤N → N≤(l:ℝ)*T^(θ/3) → N≤T^(2*B) → ⌊T⌋₊≤l →
      ∀ W, Models (closedSeries T η hη' hl) W ⌊T^θ⌋₊ (T^θ) (T^(1/1000:ℝ)) (T^(-θ/6)) →
      ∀ (r : ℚ) (β : ℝ), (r.den:ℝ)≤T^(1/5:ℝ) → |β|≤T^(1/5:ℝ)/N →
      ‖seriesRow W ((r:ℝ)+β) ⌊T^(θ/100)⌋₊ l ⌊b⌋₊ -
        ∫ x in (l:ℝ)..b, @totalCoeff ⌊T^(θ/100)⌋₊ r.den ⟨r.den_nz⟩ (-(r.num:ZMod r.den)) * phase ((x-1)*β)‖ ≤
        b*(3*T^(-θ/8)) := by
  filter_upwards [series_response hη hη' hB hBη,(arc_budgets hB hθ hθ').2.2,eventually_gt_atTop (1:ℝ),eventually_ge_atTop (16*(8:ℝ)^64)] with T hP hbudget hT hBig
  intro N l b hl hN hTl hlb hbN hR hNT hfloor W hm r β hq hβ
  let D := ⌊T^(θ/100)⌋₊
  let Q := ⌊T^θ⌋₊
  let J := T^(21/100:ℝ)
  let V := 3+T^(θ/3+θ)+10*T^(1/5:ℝ)
  let E := T^(1/1000:ℝ)*J*(6*(b/T^(9/20:ℝ)))*V
  let Z := closedSeries T η hη' hl
  let M := commonLevel T
  have hM : NeZero M := inferInstanceAs (NeZero (commonLevel T))
  have : NeZero r.den := ⟨r.den_nz⟩
  have hT0 := zero_lt_one.trans hT
  have hD0 : (0:ℝ)≤D := Nat.cast_nonneg _
  have hQ1 : 1≤(Q:ℝ)^3 := one_le_pow₀ (by exact_mod_cast (Nat.one_le_floor_iff _).mpr (one_le_rpow hT.le hθ.le))
  have hJ : J≤T := by simpa [J] using rpow_le_rpow_of_exponent_le hT.le (by norm_num : (21/100:ℝ)≤1)
  have hJ0 : 0≤J := rpow_nonneg hT0.le _
  have hV : 0≤V := by dsimp [V]; positivity
  have hb0 := (Nat.cast_nonneg l : (0:ℝ)≤l).trans hlb
  have hE : 0≤E := by dsimp [E]; positivity
  have hb' : b*|2*Real.pi*β| ≤ 10*T^(1/5:ℝ) := by
    have hβN := (le_div_iff₀ hN).mp hβ
    have ha := mul_le_mul_of_nonneg_left hbN (abs_nonneg β)
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*Real.pi)]
    calc b*(2*Real.pi*|β|) = (2*Real.pi)*(b*|β|) := by ring
         _ ≤ 10*T^(1/5:ℝ) := mul_le_mul (by linarith [pi_lt_four])
              (by linarith only [ha,hβN]) (by positivity) (by norm_num)
  have period {d c : ℕ} (hd : 0<d) (hD : d≤D) (hc : 0<c) (hQ : c≤Q^3) :
      ((d.lcm r.den).lcm c:ℝ) ≤ J := calc
    _ ≤ ((d.lcm r.den):ℝ)*c := by exact_mod_cast Nat.lcm_le_mul (Nat.lcm_pos hd r.den_pos) hc
    _ ≤ ((d:ℝ)*r.den)*c := by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      exact_mod_cast Nat.lcm_le_mul hd r.den_pos
    _ ≤ ((D:ℝ)*T^(1/5:ℝ))*(Q:ℝ)^3 := by gcongr; exact_mod_cast hQ
    _ = T^(1/5:ℝ)*(Q:ℝ)^3*D := by ring
    _ ≤ _ := hbudget.2.1
  have DQ {d : ℕ} (hd : 0<d) (hD : d≤D) : (d.lcm r.den:ℝ)≤T := by
    have h := period hd hD (c:=1) (by norm_num) (by exact_mod_cast hQ1)
    simpa using h.trans hJ
  have small (p : ℕ) (hp : p.Prime) (h : p∣M) : p≤l := primes_common hfloor hp h
  have row {d : ℕ} (hd : d∈(Icc 1 D).filter Squarefree) :
      ‖raw W r β d l ⌊b⌋₊ - mainCoeff d r.den (-(r.num:ZMod r.den)) * ∫ x in (l:ℝ)..b, GreenMellin.oscillation 0 (2*Real.pi*β) x‖ ≤
        (d:ℝ)^3*(E+b*T^(-θ/6)) := by
    obtain ⟨hrange,hs⟩ := mem_filter.mp hd
    obtain ⟨hd1,hD⟩ := mem_Icc.mp hrange
    have hd0 : 0<d := hd1
    have : NeZero d := ⟨hd0.ne'⟩
    have : NeZero (d.lcm r.den) := ⟨(Nat.lcm_pos hd0 r.den_pos).ne'⟩
    let hk := dvd_common (Nat.lcm_pos hd0 r.den_pos) (DQ hd0 hD)
    let H := baseTest d r.den (r.num:ZMod r.den)
    have hp := hP M (d.lcm r.den) hk l l b hl hTl le_rfl hlb (hbN.trans hNT)
      (fun p hp he => by simpa using small p hp he) H ((d:ℝ)^2) (by positivity) (fun u => base_bound hs _ _)
      (fun _ h => label_dvd_common h) (fun _ h => (label_range h).2.le)
      (2*Real.pi*β) J (T^θ) W hJ (fun w hw => ⟨period hd0 hD (Nat.pos_of_ne_zero w.2.character.conductor_ne_zero) (hm.support w hw).1,(hm.support w hw).2⟩)
    change ‖actualSeries _ _ (l:ℝ) b W - response _ (fun y => rowTest _ _ _ (-(ZMod.castHom hk _ y))) _ _ _‖ ≤ _ at hp
    simp_rw [←map_neg,rowTest_cast] at hp
    have he := reflected_divisor_response ((Nat.dvd_lcm_left d r.den).trans hk) ((Nat.dvd_lcm_right d r.den).trans hk)
      (-(r.num:ZMod r.den)) hs hl le_rfl hlb Z W hm (2*Real.pi*β)
    have changeRaw : actualSeries H (2*Real.pi*β) l b W = raw W r β d l ⌊b⌋₊ := by
      simp only [actualSeries,raw,Nat.floor_natCast,H]
    rw [changeRaw] at hp
    have ratio : b/(l:ℝ) ≤ T^(θ/3) :=
      (div_le_iff₀ (zero_lt_one.trans hl)).mpr ((hbN.trans hR).trans_eq (mul_comm ..))
    have hvr : 3+b/l*T^θ+b*|2*Real.pi*β| ≤ V := by
      dsimp [V]; rw [rpow_add hT0]
      gcongr
    have hs : (d:ℝ)^2≤(d:ℝ)^3 := pow_le_pow_right₀ (by exact_mod_cast hd1) (by norm_num)
    have herr : mass W*((d:ℝ)^2*J*(3*(b/T^(9/20:ℝ)))*(3+b/l*T^θ+b*|2*Real.pi*β|)) ≤ (d:ℝ)^3*E := by
      calc _ ≤ T^(1/1000:ℝ)*((d:ℝ)^3*J*(6*(b/T^(9/20:ℝ)))*V) := by
                 gcongr <;> first | exact hm.mass_le | norm_num
           _ = _ := by dsimp [E]; ring
    rw [mul_add]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (hp.trans herr) he)
  have ans := combine W r β (v:=⌊b⌋₊) (b:=b) (he:=add_nonneg hE (mul_nonneg hb0 (rpow_nonneg hT0.le _)))
    (fun d hd => row hd)
  have hE' : (D:ℝ)^4*E ≤ b*T^(-3/100:ℝ) := calc
    _ = b*(T^(1/1000:ℝ)*(D:ℝ)^4*T^(21/100:ℝ)*V*6/T^(9/20:ℝ)) := by dsimp [E,J]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbudget.2.2.1 hb0
  have hE'' : b*T^(-3/100:ℝ) ≤ b*T^(-θ/8) :=
    mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hT.le (by linarith)) hb0
  have hD' := mul_le_mul_of_nonneg_left (corrected_projection_loss hT.le hθ.le) hb0
  change b*((D:ℝ)^4*T^(-θ/6))≤_ at hD'
  let c := @totalCoeff D r.den ⟨r.den_nz⟩ (-(r.num:ZMod r.den))
  obtain ⟨aa, haa⟩ := (numerator_unit r).neg
  have hc : ‖c‖ ≤ 8^64 := by dsimp [c]; rw [← haa]; exact totalCoeff_norm aa D
  have hbta := plus_beta_budget hBig hB hθ' ((hTl.trans hlb).trans hbN) hβ
  have hshift := plus_integral_shift (l:=(l:ℝ)) (β:=β) (Nat.cast_nonneg _) hlb c
  have hsmall : ‖c‖ * (16 * |β|) * b ≤ b * T^(-θ/8) := by
    rw [mul_comm b]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hc (by positivity)).trans hbta) hb0
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add ans (hshift.trans hsmall) |>.trans (by nlinarith only [hE',hE'',hD']))
end GreenMajorRows

namespace GreenProjectedInverse
open Real
open GreenDyadicMinor
theorem scaled_minor {B θ : ℝ} (hB : 100≤B) (hθ : 0<θ) (hθ' : θ≤1/10000) :
    ∀ᶠ T : ℝ in atTop, ∀ {X : ℝ} {N : ℕ} (hX : 1<X), T^B≤X → X≤N → (N:ℝ)≤X*T^(θ/3) → (N:ℝ)≤T^(2*B) →
    ∀ {η : ℝ} (hη : η≤1/8) (W : Series (Atom (commonLevel T) X)),
      Models (closedSeries T η hη hX) W ⌊T^θ⌋₊ (T^θ) (T^(1/1000:ℝ)) (T^(-θ/6)) →
    ∀ (α : ℝ), ¬ Major N T α → ∀ (l u : ℕ), ⌊T⌋₊≤l → X≤l → u≤N →
      ‖seriesRow W α ⌊T^(θ/100)⌋₊ l u‖ ≤ N*T^(-1/200:ℝ) := by
  let δ := 1/(12*B)
  obtain ⟨hδ,hδ',hA⟩ := arc_budgets hB hθ hθ'
  obtain ⟨Y₀,hY₀⟩ := eventually_atTop.mp (corrected_subintervals hδ hδ')
  filter_upwards [hA,eventually_ge_atTop (Y₀:ℝ),eventually_ge_atTop (1:ℝ)] with T hscale hT₀ hT
  intro X N hX hXB hXN hNX hNmax η hη W hW α hα l u hlf hl hu
  have hXp := zero_lt_one.trans hX
  have hn0 := hXp.trans_le hXN
  have hTp := zero_lt_one.trans_le hT
  have hTN : T≤N := (by simpa using rpow_le_rpow_of_exponent_le hT (show 1≤B by linarith) : T≤T^B).trans (hXB.trans hXN)
  obtain ⟨hper,_,_,HD⟩ := hscale
  obtain ⟨hsize,hminor,hfinal⟩ := HD (hXB.trans hXN) hNmax
  let Q := ⌊T^θ⌋₊
  let D := ⌊T^(θ/100)⌋₊
  have H := hY₀ N (by exact_mod_cast hT₀.trans hTN)
  rw [series_linear]
  apply le_trans _ ((mul_le_mul_of_nonneg_right hW.mass_le (by positivity)).trans hfinal)
  apply norm_eval
  intro z hz
  obtain ⟨hq,ht⟩ := hW.support z hz
  let r := z.2.character.conductor
  let : NeZero r := ⟨z.2.character.conductor_ne_zero⟩
  have hp : ((r*D:ℕ):ℝ) ≤ T^(3/100:ℝ) := (by exact_mod_cast Nat.mul_le_mul_right D hq : ((r*D:ℕ):ℝ) ≤ (Q^3*D:ℕ)).trans hper
  have ho := outside hα (calc (r*D:ℕ)*(N:ℝ)^δ ≤ T^(3/100:ℝ)*T^(17/100:ℝ) := by gcongr
                               _ = _ := by rw [←rpow_add hTp]; norm_num)
    (by rw [show -1+δ=δ-1 by ring,rpow_sub hn0,rpow_one]
        gcongr; exact hsize.trans (rpow_le_rpow_of_exponent_le hT (by norm_num)))
  have h := H D r l u z.2.character.primitiveCharacter X z.2.height α z.2.envelope hX hl hu ho
  rw [conductor_row _ _ _ _ (fun p hp h => primes_common hlf hp h)]
  apply h.trans
  have hR : (u:ℝ)/X ≤ T^(θ/3) := (div_le_iff₀ hXp).mpr ((Nat.cast_le.mpr hu).trans (hNX.trans_eq (mul_comm ..)))
  have loss : (3+(u:ℝ)/X*|z.2.height|)*(r:ℝ)*D^4 ≤ (N:ℝ)^(δ/16) := by
    apply le_trans _ hminor
    rw [rpow_add hTp]
    gcongr; exact_mod_cast hq
  calc _ ≤ (N:ℝ)^(δ/16)*(N:ℝ)^(1-δ/5) := by gcongr
       _ ≤ (N:ℝ)^(1-δ/8) := by
         rw [←rpow_add hn0]; exact rpow_le_rpow_of_exponent_le (hX.le.trans hXN) (by linarith)
end GreenProjectedInverse

namespace GreenContinuousKernel
open Complex Set intervalIntegral GreenPrimeModel
def kernel (L u : ℝ) : ℂ :=
  ∫ x in (0:ℝ)..L, ((1-x/L:ℝ):ℂ) * Complex.exp ((u*x:ℝ)*I)
section
variable {L : ℝ}
section
variable (hL : 0<L)
include hL
theorem at_zero : kernel L 0 = (L/2:ℝ) := by
  simp only [kernel,zero_mul,ofReal_zero,Complex.exp_zero,mul_one,intervalIntegral.integral_ofReal]
  congr 1
  rw [intervalIntegral.integral_sub intervalIntegrable_const ((by fun_prop : Continuous (fun x : ℝ => x/L)).intervalIntegrable 0 L),
      intervalIntegral.integral_const, intervalIntegral.integral_div, integral_id]
  simp [smul_eq_mul]; field_simp; ring
theorem nonneg (u : ℝ) : 0 ≤ (kernel L u).re := by
  by_cases hu : u=0
  · rw [hu,at_zero hL,ofReal_re]; positivity
  let f : ℝ → ℂ := fun x => ((1-x/L:ℝ):ℂ)*Complex.exp ((u*x:ℝ)*I)
  have hc : Continuous f := by unfold f; fun_prop
  have hre : (kernel L u).re = ∫ x in (0:ℝ)..L, (1-x/L)*Real.cos (u*x) := by
    simpa only [kernel,f,RCLike.re_to_complex,re_ofReal_mul,exp_ofReal_mul_I_re] using
      (intervalIntegral.intervalIntegral_re (hc.intervalIntegrable (a:=0) (b:=L) (μ:=volume))).symm
  let G (x : ℝ) := (1-x/L)*Real.sin (u*x)/u - Real.cos (u*x)/(L*u^2)
  have hder (x : ℝ) : HasDerivAt G ((1-x/L)*Real.cos (u*x)) x := by
    have hu' : HasDerivAt (fun y : ℝ => u*y) u x := by simpa using (hasDerivAt_id x).const_mul u
    have hA : HasDerivAt (fun y : ℝ => 1-y/L) (0-1/L) x := (hasDerivAt_const _ _).sub ((hasDerivAt_id x).div_const L)
    convert! ((hA.mul hu'.sin).div_const u).sub (hu'.cos.div_const (L*u^2)) using 1 <;> first | rfl | (dsimp only [Pi.sub_apply,Pi.mul_apply,id_eq]; field_simp <;> ring) | (field_simp <;> ring)
  rw [hre, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have he : G L-G 0 = (1-Real.cos (u*L))/(L*u^2) := by
    dsimp [G]; simp [hL.ne']; ring
  rw [he]
  exact div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (by positivity)
theorem norm_kernel (u : ℝ) : ‖kernel L u‖ ≤ L := by
  apply (intervalIntegral.norm_integral_le_integral_norm hL.le).trans
  calc
    _ ≤ ∫ _ in (0:ℝ)..L, (1:ℝ) := by
      apply integral_mono_on hL.le (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const
      intro x hx
      rw [norm_mul,norm_real,Real.norm_eq_abs,norm_exp]
      simp only [mul_I_re,ofReal_im,neg_zero,Real.exp_zero,mul_one]
      have ht := (div_le_one hL).mpr hx.2
      rw [abs_of_nonneg (by linarith)]
      exact sub_le_self _ (div_nonneg hx.1 hL.le)
    _ = _ := by simp
theorem arithmetic_lower {D q : ℕ} [NeZero q] (hD : 0<D)
    (a : (ZMod q)ˣ) (u : ℝ) :
    -(L*(8^64 / Real.sqrt D)) ≤ (kernel L u * totalCoeff D q a.val).re := by
  by_cases hq : q ≤ D
  · obtain ⟨b,hb,he⟩ := totalCoeff_small a hq
    rw [he,re_mul_ofReal]
    exact (neg_nonpos.mpr (by positivity)).trans (mul_nonneg (nonneg hL u) hb)
  · have h := mul_le_mul (norm_kernel hL u) (totalCoeff_large a hD (lt_of_not_ge hq)) (norm_nonneg _) hL.le
    rw [← norm_mul] at h
    exact (neg_le_neg h).trans (neg_le_of_abs_le (abs_re_le_norm _))
end
end
theorem shifted (L β : ℝ) :
    (∫ x in (1:ℝ)..L+1, ((1-(x-1)/L:ℝ):ℂ)*phase ((x-1)*β)) =
      kernel L (2*Real.pi*β) := by
  let f (x : ℝ) := ((1-x/L:ℝ):ℂ)*phase (x*β)
  change (∫ x in (1:ℝ)..L+1, f (x-1)) = _
  rw [intervalIntegral.integral_comp_sub_right,sub_self,add_sub_cancel_right]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only [f,phase]
  congr 3 <;> ring
end GreenContinuousKernel

namespace GreenCosineAssembly
open Real intervalIntegral GreenPrimeModel
def triangleWeight (N : ℕ) (x : ℝ) : ℝ := 1-(x-1)/N
def transform (N : ℕ) (W : ℕ → ℂ) (θ : ℝ) : ℂ :=
  ∑ p ∈ Ioc 1 (N+1), (triangleWeight N p:ℂ)*(W p * phase (((p:ℝ)+1)*θ))
def model (c : ℂ) (β x : ℝ) : ℂ := c * phase ((x-1)*β)
private theorem model_cont (c : ℂ) (β : ℝ) : Continuous (model c β) := by
  unfold model phase; fun_prop
private theorem triangle_deriv {N : ℕ} (x : ℝ) :
    HasDerivAt (fun y => (triangleWeight N y:ℂ)) (-(1/(N:ℝ)):ℝ) x := by
  have h := (hasDerivAt_const x (1:ℝ)).sub (((hasDerivAt_id x).sub_const 1).div_const (N:ℝ))
  convert h.ofReal_comp using 1 <;> first | rfl | simp
private theorem kernel_eq (N : ℕ) (c : ℂ) (β : ℝ) :
    (∫ x in (1:ℝ)..(N+1:ℕ), (triangleWeight N x:ℂ)*model c β x) =
      GreenContinuousKernel.kernel N (2*π*β)*c := by
  rw [← GreenContinuousKernel.shifted,← intervalIntegral.integral_mul_const,Nat.cast_succ]
  apply integral_congr
  intro x _
  dsimp [triangleWeight,model]
  ring
def weight (Y : ℕ) (w : ℕ → ℂ) (p : ℕ) : ℂ := if Y<p then w p else 0
def PrefixModel (N Y : ℕ) (w : ℕ → ℂ) (θ E : ℝ) (c : ℂ) (β : ℝ) : Prop :=
  ∀ x : ℝ, Y≤x → x≤(N+1:ℕ) →
    ‖(∑ p ∈ Ioc Y ⌊x⌋₊, w p * phase (((p:ℝ)+1)*θ)) - ∫ y in (Y:ℝ)..x, model c β y‖ ≤ E
theorem transform_error {N Y : ℕ} (hN : 1≤N) (w : ℕ → ℂ) (hY : 1≤Y)
    {E θ β : ℝ} {c : ℂ} (hE : 0≤E) (block : PrefixModel N Y w θ E c β) :
    ‖transform N (weight Y w) θ - GreenContinuousKernel.kernel N (2*π*β)*c‖ ≤ 2*(E+‖c‖*Y) := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hy : (1:ℝ)≤Y := by exact_mod_cast hY
  have small {x : ℝ} (hl : 1≤x) (hu : x≤Y) : ‖∫ y in (1:ℝ)..x,model c β y‖ ≤ ‖c‖*Y := by
    apply (norm_integral_le_of_norm_le_const (f:=model c β) (a:=1) (b:=x) (C:=‖c‖) (fun y _ => by simp [model,phase,Complex.norm_exp])).trans
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    gcongr; linarith
  have hp (x : ℝ) (hx : x∈Set.Icc (1:ℝ) (N+1:ℕ)) :
      ‖GreenPrefixTransfer.partialSum (fun p => weight Y w p * phase (((p:ℝ)+1)*θ)) x -
        ∫ y in (1:ℝ)..x,model c β y‖ ≤ E+‖c‖*Y := by
    have cut : (Icc 0 ⌊x⌋₊).filter (fun n => Y<n) = Ioc Y ⌊x⌋₊ := by ext; simp [and_comm]
    simp only [GreenPrefixTransfer.partialSum,weight,ite_mul,zero_mul,←sum_filter,cut]
    by_cases h : (Y:ℝ)≤x
    · have h' := norm_sub_le ((∑ p∈Ioc Y ⌊x⌋₊,w p*phase (((p:ℝ)+1)*θ))-∫ y in (Y:ℝ)..x,model c β y)
          (∫ y in (1:ℝ)..Y,model c β y)
      rw [←integral_add_adjacent_intervals (a:=(1:ℝ)) (b:=(Y:ℝ)) (c:=x)
        ((model_cont c β).intervalIntegrable ..) ((model_cont c β).intervalIntegrable ..),
        add_comm (∫ y in (1:ℝ)..Y,model c β y),←sub_sub]
      exact h'.trans (add_le_add (block x h hx.2) (small hy le_rfl))
    · have hfloor : ⌊x⌋₊≤Y := Nat.floor_le_of_le (not_le.mp h).le
      simpa [Finset.Ioc_eq_empty_of_le hfloor] using (small hx.1 (not_le.mp h).le).trans (le_add_of_nonneg_left hE)
  have hf (x : ℝ) : deriv (fun y => (triangleWeight N y:ℂ)) x = (-(1/(N:ℝ)):ℝ) :=
    (triangle_deriv x).deriv
  have H := GreenPrefixTransfer.weighted (fun p => weight Y w p * phase (((p:ℝ)+1)*θ))
    (a:=1) (b:=(N+1:ℕ)) (by norm_num) (by simp)
    (fun x => (triangleWeight N x:ℂ)) (fun x => ∫ y in (1:ℝ)..x, model c β y) (model c β)
    (fun x _ => (triangle_deriv x).differentiableAt)
    (fun x _ => integral_hasDerivAt_right ((model_cont c β).intervalIntegrable ..)
      (model_cont c β).stronglyMeasurable.stronglyMeasurableAtFilter (model_cont c β).continuousAt)
    (by simp only [funext hf]; exact continuousOn_const) (model_cont c β).continuousOn hp
  rw [kernel_eq] at H
  simp only [Nat.floor_natCast,Nat.floor_one] at H
  change ‖transform N (weight Y w) θ - _‖ ≤ _ at H
  have VI : (∫ x in (1:ℝ)..(N+1:ℕ), ‖deriv (fun y => (triangleWeight N y:ℂ)) x‖) = 1 := by
    simp_rw [hf]
    rw [intervalIntegral.integral_const,Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_pos (one_div_pos.mpr hn)]
    push_cast
    simp [smul_eq_mul,hn.ne']
  apply H.trans_eq
  rw [VI]
  simp [triangleWeight,hn.ne']
  ring
private theorem shift_transform (N : ℕ) (W : ℕ → ℂ) (θ : ℝ) :
    GreenFiniteCosine.transform N (fun n => (triangleWeight N (n+1:ℕ):ℂ)*W (n+1)) θ = transform N W θ := by
  have shift (f : ℕ → ℂ) : ∑ p ∈ Ioc 1 (N+1), f p = ∑ n ∈ Icc 1 N, f (n+1) := by
    rw [show Ioc 1 (N+1) = Ico (1+1) (N+1+1) by ext p; simp; omega,
      show Icc 1 N = Ico 1 (N+1) by ext p; simp, sum_Ico_add']
  simp [GreenFiniteCosine.transform,transform,shift,mul_assoc,Nat.cast_add,add_assoc,show (1:ℝ)+1=2 by norm_num]
theorem cosineBounds_of_prefixes {κ₁ κ₂ : ℝ}
    (H : ∀ᶠ N : ℕ in atTop, ∃ (D Y : ℕ) (w : ℕ → ℂ) (E : ℝ),
      0 < D ∧ 1 ≤ Y ∧ 0 ≤ E ∧
      (∀ p,w p≠0 → p.Prime) ∧
      (N:ℝ)*(8^64/Real.sqrt D) + 2*(E + 8^64*Y) ≤ (N:ℝ)^(1-κ₁) ∧
      (N:ℝ)^(1-κ₂) + 2*(E + Y) ≤ N/2 ∧
      PrefixModel N Y w 0 E 1 0 ∧
      ∀ θ : ℝ, PrefixModel N Y w θ E 0 0 ∨
        ∃ (q : ℕ) (_ : NeZero q) (a : (ZMod q)ˣ) (β : ℝ),
          PrefixModel N Y w θ E (totalCoeff D q a.val) β) :
    GreenPrimeTarget.TransformBounds κ₁ κ₂ := by
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with N H hN
  obtain ⟨D,Y,w,E,hD,hY,hE,hs,herr,hsize,hzero,hall⟩ := H
  let W := weight Y w
  have bound {θ β : ℝ} {c : ℂ} (h : PrefixModel N Y w θ E c β) :
      (GreenContinuousKernel.kernel N (2*π*β)*c).re - 2*(E + ‖c‖*Y) ≤ (transform N W θ).re := by
    have hb := transform_error hN w hY hE h
    have hr := (neg_le_neg hb).trans (neg_le_of_abs_le (Complex.abs_re_le_norm _))
    rw [Complex.sub_re] at hr; linarith
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  refine ⟨fun n => (triangleWeight N (n+1:ℕ):ℂ)*W (n+1),?_,?_,?_⟩
  · intro n _ h
    apply hs
    intro he; exact h (by simp [W,weight,he])
  · intro θ
    rw [shift_transform]
    rcases hall θ with h|⟨q,hq,a,β,h⟩
    · have lo := bound h
      simp only [mul_zero,norm_zero,zero_mul,add_zero,Complex.zero_re] at lo
      nlinarith [mul_nonneg (by positivity : (0:ℝ)≤8^64 / Real.sqrt D) hn.le,
        mul_nonneg (by norm_num : (0:ℝ)≤8^64) (Nat.cast_nonneg (α:=ℝ) Y)]
    · have lo := bound h
      have hf := GreenContinuousKernel.arithmetic_lower hn hD a (2*π*β)
      linarith [mul_le_mul_of_nonneg_right (totalCoeff_norm a D) (Nat.cast_nonneg (α:=ℝ) Y)]
  · rw [shift_transform]
    have hz := bound hzero
    simp only [mul_zero,GreenContinuousKernel.at_zero hn,mul_one,Complex.ofReal_re,norm_one,one_mul] at hz
    linarith
end GreenCosineAssembly

namespace GreenCosineAssembly
open Real
def master (B : ℝ) (N : ℕ) : ℝ := (N:ℝ)^(2/(3*B))
def firstEdge (T θ : ℝ) (N : ℕ) := ⌈(N:ℝ)*T^(-θ/4)⌉₊
def cutoff (T θ : ℝ) := ⌊T^(θ/100)⌋₊
def exponent (B θ : ℝ) := (2/(3*B))*(θ/200)/2
theorem master_tendsto {B : ℝ} (hB : 0<B) : Tendsto (master B) atTop atTop :=
  (tendsto_rpow_atTop (by positivity : 0 < 2/(3*B))).comp tendsto_natCast_atTop_atTop
structure ScaleFacts (N Y D : ℕ) (T B θ : ℝ) : Prop where
  first : 1<(Y:ℝ)
  cut_pos : 0<D
  lower : T^B≤Y
  period : ⌊T⌋₊≤Y
  upper : ((N+1:ℕ):ℝ)≤T^(2*B)
  first_le : Y≤N+1
  ratio : ((N+1:ℕ):ℝ)≤Y*T^(θ/3)
  kernel_error : (N:ℝ)*(8^64/Real.sqrt D) +
      2*(3*T^(-θ/8)*(N+1:ℕ) + 8^64*Y) ≤ (N:ℝ)^(1-exponent B θ)
  mass_lower : (N:ℝ)^(1-exponent B θ/2) + 2*(3*T^(-θ/8)*(N+1:ℕ) + Y) ≤ N/2
set_option maxHeartbeats 1200000 in
theorem prepare_scales {B θ : ℝ} (hB : 100 ≤ B) (hθ : 0 < θ) (hθ' : θ ≤ 1/10000) :
    0 < exponent B θ ∧
    ∀ᶠ N : ℕ in atTop, let T := master B N
      ScaleFacts N (firstEdge T θ N) (cutoff T θ) T B θ := by
  let t := 2/(3*B)
  let s := θ/200
  let k := exponent B θ
  have hBp : 0<B := by linarith
  have ht : 0<t := by dsimp [t]; positivity
  have hs : 0<s := by dsimp [s]; positivity
  have hk : 0<k := by dsimp [k,exponent]; positivity
  refine ⟨hk,?_⟩
  have Tt := master_tendsto hBp
  have Nt : Tendsto (fun N:ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hA := ((tendsto_rpow_atTop (by positivity : 0 < θ/100)).comp Tt).eventually (eventually_ge_atTop (2:ℝ))
  have hK := ((tendsto_rpow_atTop hk).comp Nt).eventually (eventually_ge_atTop (24+6*8^64:ℝ))
  have hK' := ((tendsto_rpow_atTop (by positivity : 0<k/2)).comp Nt).eventually (eventually_ge_atTop (4:ℝ))
  filter_upwards [Tt.eventually (eventually_ge_atTop (4:ℝ)),hA,hK,hK',eventually_ge_atTop (2:ℕ)] with N hT hA hK hK' hN
  let T := master B N
  let Y := firstEdge T θ N
  let D := cutoff T θ
  change 4≤T at hT
  change 2≤T^(θ/100) at hA
  change 24+6*8^64 ≤ (N:ℝ)^k at hK
  change 4 ≤ (N:ℝ)^(k/2) at hK'
  have hp : 0<T := by linarith
  have ht1' : 1≤T := by linarith
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : 0 < (N:ℝ) := by linarith
  have hpow (v : ℝ) : T^v = (N:ℝ)^(t*v) := (rpow_mul hn0.le _ _).symm
  have he : T^(3*B/2) = (N:ℝ) := by
    rw [hpow,show t*(3*B/2)=1 by dsimp [t]; field_simp]
    exact rpow_one _
  have hbase : T^B ≤ (N:ℝ)*T^(-θ/4) := by
    rw [← he,← rpow_add hp]
    exact rpow_le_rpow_of_exponent_le ht1' (by linarith)
  have hB1 : 1 ≤ T^B := one_le_rpow ht1' hBp.le
  have hlower : (N:ℝ)*T^(-θ/4) ≤ Y := Nat.le_ceil _
  have hYu : (Y:ℝ) ≤ 2*((N:ℝ)*T^(-θ/4)) := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ (N:ℝ)*T^(-θ/4))
    change ((⌈(N:ℝ)*T^(-θ/4)⌉₊:ℕ):ℝ) ≤ _
    linarith [hB1.trans hbase]
  have hYN : Y ≤ N := Nat.ceil_le.mpr (by
    apply mul_le_of_le_one_right hn0.le
    exact rpow_le_one_of_one_le_of_nonpos ht1' (by linarith))
  have hXY := hbase.trans hlower
  have hD : T^(θ/100) ≤ 2*(D:ℝ) := by
    have hf := Nat.lt_floor_add_one (T^(θ/100))
    change T^(θ/100) ≤ 2*⌊T^(θ/100)⌋₊
    linarith
  have hDpos : 0<D := Nat.floor_pos.mpr (by linarith)
  have hlarge : 2*(N:ℝ) ≤ T^(2*B) := by
    rw [← he,show 2*B=B/2+3*B/2 by ring,rpow_add hp]
    gcongr
    exact (by linarith : (2:ℝ)≤T).trans (by simpa using rpow_le_rpow_of_exponent_le ht1' (by linarith : 1≤B/2))
  have hTY : T≤Y := (by simpa using rpow_le_rpow_of_exponent_le ht1' (by linarith : 1≤B) : T≤T^B).trans hXY
  have hr : (N:ℝ) ≤ Y*T^(θ/4) := by
    rw [show -θ/4=-(θ/4) by ring,rpow_neg hp.le,←div_eq_mul_inv] at hlower
    exact (div_le_iff₀ (rpow_pos_of_pos hp _)).mp hlower
  have hbig : 2≤T^(θ/12) := hA.trans (rpow_le_rpow_of_exponent_le ht1' (by linarith))
  have hratio : ((N+1:ℕ):ℝ) ≤ Y*T^(θ/3) := by
    calc _ ≤ (N:ℝ)*2 := by push_cast; linarith
         _ ≤ Y*T^(θ/4)*T^(θ/12) := by gcongr
         _ = _ := by rw [mul_assoc,←rpow_add hp]; congr 2; ring
  refine ⟨by linarith,hDpos,hXY,Nat.floor_le_of_le (by exact_mod_cast hTY),
    (by push_cast; linarith),hYN.trans (Nat.le_succ _),hratio,?_,?_⟩
  all_goals
    have hErr : (N:ℝ)*(8^64/Real.sqrt D) + 2*(3*T^(-θ/8)*(N+1:ℕ)+8^64*Y) ≤ (N:ℝ)^(1-k) := by
      have hd := sq_sqrt (Nat.cast_nonneg (α:=ℝ) D)
      have hsqr : (T^s)^2 = T^(θ/100) := by rw [←rpow_natCast,←rpow_mul hp.le]; congr 1; dsimp [s]; norm_num; ring
      have hspos := rpow_pos_of_pos hp s
      have hds : T^s ≤ 2*sqrt D := by nlinarith [sqrt_nonneg (D:ℝ)]
      have hdsp : 0<sqrt (D:ℝ) := sqrt_pos.mpr (by exact_mod_cast hDpos)
      have hx : (8^64:ℝ)/sqrt D ≤ 2*8^64*T^(-s) := by
        rw [rpow_neg hp.le,←div_eq_mul_inv, div_le_div_iff₀ hdsp hspos]
        linear_combination (8^64:ℝ)*hds
      have hE : T^(-θ/8) ≤ T^(-s) := rpow_le_rpow_of_exponent_le ht1' (by dsimp [s]; linarith)
      have htail : T^(-θ/4) ≤ T^(-s) := rpow_le_rpow_of_exponent_le ht1' (by dsimp [s]; linarith)
      have hjr : ((N+1:ℕ):ℝ) ≤ 4*N := by push_cast; linarith
      calc _ ≤ N*(2*8^64*T^(-s)) + 2*(3*T^(-s)*(4*N)+8^64*(2*(N*T^(-s)))) := by
             gcongr
             exact hYu.trans (by gcongr)
           _ = (24+6*8^64)*(N*T^(-s)) := by ring
           _ ≤ (N:ℝ)^k * (N*T^(-s)) := by gcongr
           _ = _ := by
             rw [hpow,mul_comm (N:ℝ) ((N:ℝ)^(t*(-s))),←rpow_add_one hn0.ne',←rpow_add hn0]
             congr 1
             change t*s/2+(t*(-s)+1)=1-t*s/2
             ring
  · exact hErr
  · have hb : 2*(3*T^(-θ/8)*(N+1:ℕ)+Y) ≤ (N:ℝ)^(1-k) := by
      nlinarith [mul_nonneg hn0.le (show 0 ≤ 8^64/sqrt (D:ℝ) by positivity),Nat.cast_nonneg (α:=ℝ) Y]
    have hquarter : (N:ℝ)^(1-k/2) ≤ (N:ℝ)/4 := by
      rw [rpow_sub hn0,rpow_one,div_le_div_iff₀ (rpow_pos_of_pos hn0 _) (by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_left hK' hn0.le]
    have hmono : (N:ℝ)^(1-k) ≤ (N:ℝ)^(1-k/2) := rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    linarith
end GreenCosineAssembly

namespace GreenPrimeAssembly
open Real GreenPrimeModel GreenProjectedInverse GreenDyadicMinor
open GreenCosineAssembly GreenMajorRows
private def rawWeight {M : ℕ} {X : ℝ} (D : ℕ) (V : Series (Atom M X)) (p : ℕ) :=
  logPrime p * correctingWeight D (p+1) * eval (atomNat p) V
private theorem weight_sum {M D l u : ℕ} {X : ℝ} (V : Series (Atom M X)) (α : ℝ) :
    ∑ p∈Ioc l u, rawWeight D V p * phase (((p:ℝ)+1)*α) = seriesRow V α D l u := by
  apply sum_congr rfl
  intro p _
  unfold rawWeight
  ring
theorem plus_transform : ∃ a b : ℝ, b < a ∧ GreenPrimeTarget.TransformBounds a b := by
  obtain ⟨η,B,θ,hη',hη,hB,hBη,hθ,hθ',HW⟩ := projected_prime_scale
  obtain ⟨hk,HS⟩ := prepare_scales hB hθ hθ'
  refine ⟨exponent B θ, exponent B θ / 2, by linarith, ?_⟩
  apply cosineBounds_of_prefixes
  have ht := master_tendsto (show 0<B by linarith)
  filter_upwards [HS,ht.eventually HW,ht.eventually (scaled_minor hB hθ hθ'),
    ht.eventually (scaled_major hη hη' hB hBη hθ hθ'),ht.eventually (eventually_ge_atTop (2:ℝ))] with N hs hw hmin hmaj hT
  let T := master B N
  let Y := firstEdge T θ N
  let D := cutoff T θ
  let U := N+1
  let E := 3*T^(-θ/8)*(U:ℝ)
  change ScaleFacts N Y D T B θ at hs
  change 2≤T at hT
  obtain ⟨V,hV⟩ := hw hs.first hs.lower
  let w := rawWeight D V
  have hU : (0:ℝ)<U := by exact_mod_cast Nat.zero_lt_succ N
  have HM (r : ℚ) (β : ℝ) (hq : (r.den:ℝ) ≤ T^(1/5:ℝ)) (hβ : |β|≤T^(1/5:ℝ)/U) :
      PrefixModel N Y w ((r:ℝ)+β) E (@totalCoeff D r.den ⟨r.den_nz⟩ (-(r.num:ZMod r.den))) β := by
    intro x hl hx
    have H := hmaj (U:ℝ) Y x hs.first hU hs.lower hl hx hs.ratio hs.upper hs.period V hV r β hq hβ
    change ‖(∑ p∈Ioc Y ⌊x⌋₊,rawWeight D V p * _) - _‖ ≤ _
    rw [weight_sum]
    apply H.trans
    dsimp only [E]
    rw [mul_comm x]
    gcongr
  refine ⟨D,Y,w,E,hs.cut_pos,(by exact_mod_cast hs.first.le),(by dsimp [E]; positivity),?_,
    hs.kernel_error,hs.mass_lower,?_,?_⟩
  · intro p hp
    by_contra hn
    exact hp (by simp [w,rawWeight,logPrime,hn])
  · have hq : ((0:ℚ).den:ℝ) ≤ T^(1/5:ℝ) := by simpa using one_le_rpow (by linarith : 1≤T) (by norm_num : (0:ℝ)≤1/5)
    have hzero := HM 0 0 hq (by rw [abs_zero]; positivity)
    have hcoef (a : ZMod 1) : totalCoeff D 1 a = 1 := by
      rw [Subsingleton.elim a 1]; simpa using totalCoeff_one hs.cut_pos (1 : (ZMod 1)ˣ)
    simpa only [Rat.cast_zero,add_zero,Rat.den_zero,Rat.num_zero,hcoef] using hzero
  · intro α
    by_cases h : Major U T α
    · obtain ⟨r,hq,hβ⟩ := h
      obtain ⟨a,ha⟩ := (numerator_unit r).neg
      refine Or.inr ⟨r.den,⟨r.den_nz⟩,a,α-(r:ℝ),?_⟩
      rw [ha]
      simpa only [add_sub_cancel] using HM r (α-(r:ℝ)) hq hβ
    left
    intro x hl hx
    have H := hmin hs.first hs.lower (by exact_mod_cast hs.first_le) hs.ratio hs.upper hη' V hV α h Y ⌊x⌋₊ hs.period le_rfl (Nat.floor_le_of_le hx)
    change ‖(∑ p∈Ioc Y ⌊x⌋₊,rawWeight D V p * _) - _‖ ≤ _
    rw [weight_sum]
    simp only [model,zero_mul,intervalIntegral.integral_zero,sub_zero]
    apply H.trans
    dsimp only [E]
    rw [mul_comm (3*_)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have he := rpow_le_rpow_of_exponent_le (by linarith : 1≤T) (show -(1/200:ℝ) ≤ -θ/8 by linarith)
    linarith [rpow_pos_of_pos (by linarith : 0<T) (-θ/8)]
end GreenPrimeAssembly

namespace ShiftedPrimePlus

private theorem symmetrize (N : ℕ) (w : ℕ → ℂ) (θ : ℝ) :
    (GreenFiniteCosine.transform N w θ).re + (GreenFiniteCosine.transform N w (-θ)).re =
      2 * ∑ n ∈ Icc 1 N, (w n).re * Real.cos (2 * Real.pi * ((n+2 : ℕ) : ℝ) * θ) := by
  simp only [GreenFiniteCosine.transform, Complex.re_sum, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro n _
  simp only [Complex.mul_re, GreenPrimeModel.phase, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, mul_neg, Real.cos_neg, Real.sin_neg, ← mul_assoc]
  ring

/-- Extract the normalized real cosine polynomial at the original prime indices. -/
theorem from_transform {a b : ℝ} (hab : b < a) (H : GreenPrimeTarget.TransformBounds a b) :
    OMA.R_opg_2_accessibility_of_primes_R1.H2 := by
  classical
  intro ε hε
  have grow := ((tendsto_rpow_atTop (sub_pos.mpr hab)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (1 / ε))
  obtain ⟨N, hW, hg, hN⟩ := (H.and (grow.and (eventually_ge_atTop (1 : ℕ)))).exists
  obtain ⟨w, hs, hf, hm⟩ := hW
  change 1 / ε ≤ (N : ℝ) ^ (a - b) at hg
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let M := (GreenFiniteCosine.transform N w 0).re
  have hM : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hn _) hm
  have mass : (∑ n ∈ Icc 1 N, (w n).re) = M := by
    have h := symmetrize N w 0
    simp only [neg_zero, mul_zero, Real.cos_zero, mul_one] at h
    dsimp [M]
    linarith
  have hscale : (N : ℝ) ^ (1 - a) ≤ ε * M := by
    have h₁ := (div_le_iff₀ hε).mp hg
    have h₂ := mul_le_mul_of_nonneg_right h₁ (Real.rpow_pos_of_pos hn (1-a)).le
    have hp : (N : ℝ) ^ (a-b) * (N : ℝ) ^ (1-a) = (N : ℝ) ^ (1-b) := by
      rw [← Real.rpow_add hn]
      congr 1
      ring
    calc
      (N : ℝ) ^ (1 - a) ≤ ε * ((N : ℝ) ^ (a-b) * (N : ℝ) ^ (1-a)) := by linarith only [h₂]
      _ = ε * (N : ℝ) ^ (1-b) := by rw [hp]
      _ ≤ ε * M := mul_le_mul_of_nonneg_left hm hε.le
  let S := (Icc 1 N).filter (fun n : ℕ => (n + 1).Prime)
  let F := S.image (fun n : ℕ => n + 1)
  have image_sum (g : ℕ → ℝ) :
      (∑ p ∈ F, (w (p-1)).re * g p) = ∑ n ∈ Icc 1 N, (w n).re * g (n+1) := by
    dsimp [F]
    rw [sum_image (by intro x _ y _ he; simpa using he)]
    simp only [Nat.add_sub_cancel]
    apply sum_subset (filter_subset ..)
    intro n hn' hns
    have hz : w n = 0 := by
      by_contra h
      exact hns (mem_filter.mpr ⟨hn', hs n hn' h⟩)
    simp [hz]
  refine ⟨F, fun p => (w (p-1)).re / M, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨n, hn', rfl⟩ := mem_image.mp hp
    exact (mem_filter.mp hn').2
  · rw [← sum_div, div_eq_one_iff_eq hM.ne', ← mass]
    simpa only [mul_one] using image_sum (fun _ => 1)
  · intro θ
    simp_rw [div_mul_eq_mul_div]
    rw [← sum_div, le_div_iff₀ hM]
    rw [image_sum (fun p => Real.cos (2 * Real.pi * ((p+1 : ℕ) : ℝ) * θ))]
    have he := symmetrize N w θ
    linarith [hf θ, hf (-θ)]

end ShiftedPrimePlus
theorem ShiftedPrimePlus.unrestricted : OMA.R_opg_2_accessibility_of_primes_R1.H2 := by
  obtain ⟨a, b, hab, h⟩ := GreenPrimeAssembly.plus_transform
  exact ShiftedPrimePlus.from_transform hab h

theorem OMA.solution : OMA.R_opg_2_accessibility_of_primes_R1_H2_R1.H2 := by
  intro n hn
  have h : 0 < n := by omega
  exact ShiftedPrimePlus.unrestricted (1 / (n : ℝ)) (by positivity)
