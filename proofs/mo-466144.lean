import OMAStatements.S_mo_466144
import Mathlib

/-!
# Balanced ternary Goldbach representations

The Hardy–Littlewood circle method counts prime triples in `(n/4, 5n/12]`.
Siegel–Walfisz controls the major arcs, and Vaughan’s identity gives a
logarithmic saving on the minor arcs. The lattice contribution on the central
arc and the truncated singular series both have positive lower bounds.
-/

-- Siegel–Walfisz, Vaughan’s identity, and the major-arc model are adapted from
-- Erdos287.erdos_287.variants.prime_conjecture.R1.H1.R1.H1.R1.H1 (Apache-2.0).
-- That proof draws on OpenAI, openai/math, commit 3344da59991ed94f9ba711217b29c1d760badfa6.

section

/-! ## Siegel–Walfisz and Vaughan’s identity -/

namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics Topology
open scoped Classical Convolution Pointwise ComplexConjugate

noncomputable def residueSlice (f : ℕ → ℝ) (L U q c : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Ioc L U).filter (fun n => n % q = c), f n
noncomputable def residuePrefix (f : ℕ → ℝ) (Y q c : ℕ) : ℝ :=
  residueSlice f 0 Y q c

noncomputable def primeCharacterPrefix (x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n∈Finset.Ioc 0 ⌊x⌋₊, χ (n:ZMod q)*(ArithmeticFunction.vonMangoldt n:ℂ)
noncomputable def primeCharacterError (x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  primeCharacterPrefix x χ-if χ=1 then (x:ℂ) else 0
theorem character_prefix_orthogonality (x : ℝ) {q c : ℕ} (hq : 0<q)
    (hc : c<q) (hcop : Nat.Coprime c q) :
    ∑ χ : DirichletCharacter ℂ q, χ (c:ZMod q)⁻¹*primeCharacterPrefix x χ=
      (q.totient:ℂ)*(residuePrefix ArithmeticFunction.vonMangoldt ⌊x⌋₊ q c:ℂ) := by
  classical
  have : NeZero q := ⟨ne_of_gt hq⟩
  have hu : IsUnit (c:ZMod q) := (ZMod.isUnit_iff_coprime c q).mpr hcop
  have he (n : ℕ) : (c:ZMod q)=(n:ZMod q) ↔ n%q=c := by
    rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hc]
    exact eq_comm
  unfold primeCharacterPrefix
  simp_rw [Finset.mul_sum,←mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [←Finset.sum_mul,DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu,he]
  simp only [residuePrefix,residueSlice,Complex.ofReal_sum,Finset.sum_filter,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  split_ifs <;> simp
theorem character_error_orthogonality (x : ℝ) {q c : ℕ} (hq : 0<q)
    (hc : c<q) (hcop : Nat.Coprime c q) :
    ∑ χ : DirichletCharacter ℂ q, χ (c:ZMod q)⁻¹*primeCharacterError x χ=
      (q.totient:ℂ)*((residuePrefix ArithmeticFunction.vonMangoldt ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ) := by
  classical
  have : NeZero q := ⟨ne_of_gt hq⟩
  have hu : IsUnit (c:ZMod q) := (ZMod.isUnit_iff_coprime c q).mpr hcop
  have huinv : IsUnit (c:ZMod q)⁻¹ := by
    obtain ⟨u,hu⟩ := hu
    rw [←hu,ZMod.inv_coe_unit]
    exact (u⁻¹).isUnit
  have ht : (q.totient:ℂ)≠0 := by exact_mod_cast ne_of_gt (Nat.totient_pos.mpr hq)
  simp only [primeCharacterError,mul_sub,Finset.sum_sub_distrib]
  rw [character_prefix_orthogonality x hq hc hcop]
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,MulChar.one_apply huinv,one_mul]
  push_cast
  field_simp
theorem endpointClassError_le_character_sum (x : ℝ) {q c : ℕ} (hq : 0<q)
    (hc : c<q) (hcop : Nat.Coprime c q) :
    |residuePrefix ArithmeticFunction.vonMangoldt ⌊x⌋₊ q c-x/q.totient|≤
      (∑ χ : DirichletCharacter ℂ q, ‖primeCharacterError x χ‖)/(q.totient:ℝ) := by
  have hphi : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  apply (le_div_iff₀ hphi).mpr
  have hh := character_error_orthogonality x hq hc hcop
  calc
    _ = ‖(q.totient:ℂ)*((residuePrefix ArithmeticFunction.vonMangoldt ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ)‖ := by
      rw [norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,mul_comm]
    _ = ‖∑ χ : DirichletCharacter ℂ q, χ (c:ZMod q)⁻¹*primeCharacterError x χ‖ := congrArg norm hh.symm
    _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖χ (c:ZMod q)⁻¹*primeCharacterError x χ‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro χ _
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)

theorem vonMangoldt_noncoprime_sum_le (X : ℕ) {q : ℕ} (hq : 0<q) :
    (∑ n∈(Finset.Ioc 0 X).filter (fun n => ¬Nat.Coprime n q),
      ArithmeticFunction.vonMangoldt n)≤(Nat.log 2 X:ℝ)*Real.log q := by
  classical
  let S := (Finset.Ioc 0 X).filter (fun n => ¬Nat.Coprime n q ∧ ArithmeticFunction.vonMangoldt n≠0)
  have he : (∑ n∈(Finset.Ioc 0 X).filter (fun n => ¬Nat.Coprime n q),
      ArithmeticFunction.vonMangoldt n)=∑ n∈S,ArithmeticFunction.vonMangoldt n := by
    simp only [S,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hcop : Nat.Coprime n q <;> by_cases hn : ArithmeticFunction.vonMangoldt n=0 <;> simp [hcop,hn]
  rw [he]
  have hsub : S⊆(q^(Nat.log 2 X)).divisors := by
    intro n hn
    obtain ⟨hnI,hnq,hnv⟩ := Finset.mem_filter.mp hn
    obtain ⟨p,k,hp,_hk,hpkn⟩ := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hnv
    have hp' : p.Prime := Nat.prime_iff.mpr hp
    have hdp : p∣q := by
      by_contra hd
      have hc := (hp'.coprime_iff_not_dvd).mpr hd
      exact hnq (hpkn ▸ hc.pow_left k)
    have hkX : k≤Nat.log 2 X := by
      apply Nat.le_log_of_pow_le (by norm_num : 1<2)
      calc
        2^k≤p^k := Nat.pow_le_pow_left hp'.two_le k
        _ = n := hpkn
        _ ≤ X := (Finset.mem_Ioc.mp hnI).2
    apply Nat.mem_divisors.mpr
    refine ⟨?_,pow_ne_zero _ (ne_of_gt hq)⟩
    rw [←hpkn]
    exact (pow_dvd_pow_of_dvd hdp k).trans (pow_dvd_pow q hkX)
  calc
    _ ≤ ∑ n∈(q^(Nat.log 2 X)).divisors,ArithmeticFunction.vonMangoldt n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = Real.log ((q^(Nat.log 2 X):ℕ):ℝ) := ArithmeticFunction.vonMangoldt_sum
    _ = _ := by rw [Nat.cast_pow,Real.log_pow]
theorem primitiveCharacter_eq_one_iff {q : ℕ} (hq : 0<q) (χ : DirichletCharacter ℂ q) :
    χ.primitiveCharacter=1 ↔ χ=1 := by
  have : NeZero q := ⟨ne_of_gt hq⟩
  constructor
  · intro h
    rw [←DirichletCharacter.changeLevel_primitiveCharacter χ,h,DirichletCharacter.changeLevel_one]
  · rintro rfl
    exact DirichletCharacter.primitiveCharacter_one
theorem primeCharacterPrefix_primitive_difference (x : ℝ) {q : ℕ} (hq : 0<q)
    (χ : DirichletCharacter ℂ q) :
    ‖primeCharacterPrefix x χ-primeCharacterPrefix x χ.primitiveCharacter‖≤
      (Nat.log 2 ⌊x⌋₊:ℝ)*Real.log q := by
  have hsame (n : ℕ) (hn : Nat.Coprime n q) :
      χ.primitiveCharacter (n:ZMod χ.conductor)=χ (n:ZMod q) := by
    simpa only [Int.cast_natCast] using χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime
  have hzero (n : ℕ) (hn : ¬Nat.Coprime n q) : χ (n:ZMod q)=0 :=
    χ.map_nonunit (fun h => hn ((ZMod.isUnit_iff_coprime n q).mp h))
  calc
    _ = ‖∑ n∈Finset.Ioc 0 ⌊x⌋₊,(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
        (ArithmeticFunction.vonMangoldt n:ℂ)‖ := by
      congr 1
      simp only [primeCharacterPrefix,sub_mul,Finset.sum_sub_distrib]
    _ ≤ ∑ n∈Finset.Ioc 0 ⌊x⌋₊,‖(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
        (ArithmeticFunction.vonMangoldt n:ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ n∈(Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬Nat.Coprime n q),ArithmeticFunction.vonMangoldt n := by
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro n _
      by_cases hn : Nat.Coprime n q
      · simp [hn,hsame n hn]
      · simp only [if_pos hn,hzero n hn,zero_sub,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg
          (χ.primitiveCharacter.norm_le_one _)
    _ ≤ _ := vonMangoldt_noncoprime_sum_le _ hq
theorem primeCharacterError_primitive_difference (x : ℝ) {q : ℕ} (hq : 0<q)
    (χ : DirichletCharacter ℂ q) :
    ‖primeCharacterError x χ-primeCharacterError x χ.primitiveCharacter‖≤
      (Nat.log 2 ⌊x⌋₊:ℝ)*Real.log q := by
  have he : primeCharacterError x χ-primeCharacterError x χ.primitiveCharacter=
      primeCharacterPrefix x χ-primeCharacterPrefix x χ.primitiveCharacter := by
    simp only [primeCharacterError,primitiveCharacter_eq_one_iff hq χ]
    ring
  rw [he]
  exact primeCharacterPrefix_primitive_difference x hq χ
theorem primeCharacterError_le_primitive (x : ℝ) {q : ℕ} (hq : 0<q)
    (χ : DirichletCharacter ℂ q) :
    ‖primeCharacterError x χ‖≤‖primeCharacterError x χ.primitiveCharacter‖+
      (Nat.log 2 ⌊x⌋₊:ℝ)*Real.log q := by
  have hn := norm_add_le (primeCharacterError x χ.primitiveCharacter)
    (primeCharacterError x χ-primeCharacterError x χ.primitiveCharacter)
  rw [add_sub_cancel] at hn
  exact hn.trans (add_le_add_right (primeCharacterError_primitive_difference x hq χ) _)

noncomputable def arithmeticCutoff (T : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n≤T then f n else 0,by simp⟩
@[simp] theorem arithmeticCutoff_apply (T n : ℕ) (f : ArithmeticFunction ℝ) :
    arithmeticCutoff T f n=if n≤T then f n else 0 := rfl
theorem vaughan_identity (U V : ℕ) :
    ArithmeticFunction.vonMangoldt =
      arithmeticCutoff U ArithmeticFunction.vonMangoldt+
      arithmeticCutoff V (ArithmeticFunction.moebius:ArithmeticFunction ℝ)*ArithmeticFunction.log-
      arithmeticCutoff V (ArithmeticFunction.moebius:ArithmeticFunction ℝ)*
        arithmeticCutoff U ArithmeticFunction.vonMangoldt*(ArithmeticFunction.zeta:ArithmeticFunction ℝ)+
      ((ArithmeticFunction.moebius:ArithmeticFunction ℝ)-arithmeticCutoff V ArithmeticFunction.moebius)*
        (ArithmeticFunction.vonMangoldt-arithmeticCutoff U ArithmeticFunction.vonMangoldt)*
        (ArithmeticFunction.zeta:ArithmeticFunction ℝ) := by
  rw [←ArithmeticFunction.vonMangoldt_mul_zeta]
  have hmu : (ArithmeticFunction.moebius:ArithmeticFunction ℝ)*ArithmeticFunction.zeta=1 :=
    ArithmeticFunction.coe_moebius_mul_coe_zeta
  linear_combination
    (arithmeticCutoff U ArithmeticFunction.vonMangoldt-ArithmeticFunction.vonMangoldt)*hmu
noncomputable def vaughanSecondCoefficient (U : ℕ) : ArithmeticFunction ℝ :=
  (ArithmeticFunction.vonMangoldt-arithmeticCutoff U ArithmeticFunction.vonMangoldt)*
    (ArithmeticFunction.zeta:ArithmeticFunction ℝ)
theorem vaughanSecondCoefficient_eq (U n : ℕ) :
    vaughanSecondCoefficient U n=
      ∑ d∈n.divisors,if U<d then ArithmeticFunction.vonMangoldt d else 0 := by
  rw [vaughanSecondCoefficient,ArithmeticFunction.coe_mul_zeta_apply]
  apply Finset.sum_congr rfl
  intro d _
  change ArithmeticFunction.vonMangoldt d-(if d≤U then ArithmeticFunction.vonMangoldt d else 0)=_
  by_cases hd : d≤U
  · simp [hd,not_lt_of_ge hd]
  · simp [hd,lt_of_not_ge hd]
theorem vaughanSecondCoefficient_nonneg (U n : ℕ) :
    0≤vaughanSecondCoefficient U n := by
  rw [vaughanSecondCoefficient_eq]
  exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)
theorem vaughanSecondCoefficient_le_log (U n : ℕ) :
    vaughanSecondCoefficient U n≤Real.log n := by
  rw [vaughanSecondCoefficient_eq,←ArithmeticFunction.vonMangoldt_sum]
  apply Finset.sum_le_sum
  intro d _
  split_ifs
  · rfl
  · exact ArithmeticFunction.vonMangoldt_nonneg
theorem vaughanSecondCoefficient_zero_of_le {U n : ℕ} (hn : n≤U) :
    vaughanSecondCoefficient U n=0 := by
  rw [vaughanSecondCoefficient_eq]
  apply Finset.sum_eq_zero
  intro d hd
  have hdle := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
    (Nat.mem_divisors.mp hd).1
  exact if_neg (by omega)

theorem sum_divisorsAntidiagonal_hyperbola (X : ℕ) (F : ℕ→ℕ→ℂ) :
    (∑ n∈Finset.Icc 1 X,∑ p∈n.divisorsAntidiagonal,F p.1 p.2)=
      ∑ d∈Finset.Icc 1 X,∑ m∈Finset.Icc 1 (X/d),F d m := by
  rw [Finset.sum_sigma',Finset.sum_sigma']
  apply Finset.sum_bij (fun x _ => (⟨x.2.1,x.2.2⟩ : (d:ℕ)×ℕ))
  · rintro ⟨n,d,m⟩ hx
    obtain ⟨hn,hdm⟩:=Finset.mem_sigma.mp hx
    obtain ⟨hn1,hnX⟩:=Finset.mem_Icc.mp hn
    obtain ⟨hdm,hn0⟩:=Nat.mem_divisorsAntidiagonal.mp hdm
    dsimp only at hn1 hnX hdm hn0
    have hd : 0 < d := by
      by_contra hh
      have he : d=0 := by omega
      simp only [he,zero_mul] at hdm
      omega
    have hm : 0 < m := by
      by_contra hh
      have he : m=0 := by omega
      simp only [he,mul_zero] at hdm
      omega
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd,by nlinarith⟩,
      Finset.mem_Icc.mpr ⟨hm,(Nat.le_div_iff_mul_le hd).mpr (by nlinarith)⟩⟩
  · rintro ⟨n,d,m⟩ hx ⟨n',d',m'⟩ hy he
    have hv:(d,m)=(d',m'):=by simpa using congrArg (fun x:(d:ℕ)×ℕ=>(x.1,x.2)) he
    have hd:d=d':=congrArg Prod.fst hv
    have hm:m=m':=congrArg Prod.snd hv
    have hn: d*m = n := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hx).2).1
    have hn': d'*m' = n' := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hy).2).1
    subst d'; subst m'
    have hnn:n=n':=hn.symm.trans hn'
    cases hnn; rfl
  · rintro ⟨d,m⟩ hy
    obtain ⟨hd,hm⟩:=Finset.mem_sigma.mp hy
    obtain ⟨hd1,hdX⟩:=Finset.mem_Icc.mp hd
    obtain ⟨hm1,hmX⟩:=Finset.mem_Icc.mp hm
    refine ⟨⟨d*m,(d,m)⟩,?_,rfl⟩
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith,
      by have h: m*d ≤ X:=(Nat.le_div_iff_mul_le hd1).mp hmX; nlinarith⟩,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,by positivity⟩⟩
  · intro x _; rfl

theorem sum_Ioc_dyadic {A : Type*} [AddCommMonoid A] (F : ℕ→A) (r n : ℕ) :
    (∑ d∈Finset.Ioc (2^r) (2^(r+n)),F d)=
      ∑ j∈Finset.range n,∑ d∈Finset.Ioc (2^(r+j)) (2^(r+j+1)),F d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,←ih]
    exact (Finset.sum_Ioc_consecutive F (show 2^r ≤ 2^(r+n) from
      pow_le_pow_right₀ (by omega) (by omega))
      (show 2^(r+n) ≤ 2^(r+n+1) from pow_le_pow_right₀ (by omega) (by omega))).symm

open Filter Topology
def SiegelWalfisz : Prop :=
  ∀ A B : ℝ, 0 < A → 0 < B → ∃ M : ℝ, 0 < M ∧ ∃ x₀ : ℝ, 1 < x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → ∀ d : ℕ, 0 < d → (d:ℝ) ≤ (Real.log x)^B →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ‖primeCharacterError x χ‖ ≤ M*x*(Real.log x)^(-A)

noncomputable def dyadicExponent (x : ℝ) : ℕ := Nat.log 2 ⌊x⌋₊+1
theorem dyadicExponent_mono : Monotone dyadicExponent := by
  intro x y hxy
  exact Nat.add_le_add_right (Nat.log_mono_right (Nat.floor_mono hxy)) 1
theorem dyadicUpper_bounds {x : ℝ} (hx : 1 ≤ x) :
    x < ((2^(dyadicExponent x):ℕ):ℝ) ∧ ((2^(dyadicExponent x):ℕ):ℝ) ≤ 2*x := by
  have hf : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr hx
  have hlo := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊x⌋₊
  have hup := Nat.pow_log_le_self 2 (by omega : ⌊x⌋₊ ≠ 0)
  constructor
  · apply (Nat.lt_floor_add_one x).trans_le
    exact_mod_cast hlo
  · unfold dyadicExponent
    rw [pow_succ]
    push_cast
    have hh : ((2^(Nat.log 2 ⌊x⌋₊):ℕ):ℝ) ≤ x :=
      (by exact_mod_cast hup : ((2^(Nat.log 2 ⌊x⌋₊):ℕ):ℝ) ≤ ⌊x⌋₊).trans
        (Nat.floor_le (by linarith))
    push_cast at hh
    nlinarith
theorem log_add_one_le_twice {X : ℕ} (hX : 2 ≤ X) :
    Real.log (X+1:ℕ) ≤ 2*Real.log (X:ℝ) := by
  have hx : (2:ℝ) ≤ X := by exact_mod_cast hX
  calc
    _ ≤ Real.log ((X:ℝ)^2) := Real.log_le_log (by positivity) (by push_cast; nlinarith)
    _ = _ := by rw [Real.log_pow]; ring
theorem vaughanBinaryExponent_bounds {X : ℕ} (hX : 2 ≤ X) (hL : 1 ≤ Real.log (X:ℝ)) :
    X+1 ≤ 2^(dyadicExponent (X+1:ℕ)) ∧
      (dyadicExponent (X+1:ℕ):ℝ) ≤ 6*Real.log (X:ℝ) := by
  constructor
  · exact_mod_cast (dyadicUpper_bounds (show (1:ℝ) ≤ (X+1:ℕ) by exact_mod_cast (by omega : 1 ≤ X+1))).1.le
  · rw [dyadicExponent, Nat.floor_natCast]
    push_cast
    have hn := Real.natLog_le_logb (X+1) 2
    have hl2 : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hd : Real.log (X+1:ℕ)/Real.log 2 ≤ 4*Real.log (X:ℝ) := by
      apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
      have h := log_add_one_le_twice hX
      nlinarith
    norm_num only [Real.logb, Nat.cast_ofNat] at hn
    linarith

theorem eventually_log_rpow_le_rpow (a : ℝ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ x : ℝ in atTop, (Real.log x)^a ≤ x^s := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop a hs).bound (by norm_num : (0:ℝ)<1),
    eventually_ge_atTop (1:ℝ)] with x h hx
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx) _),
    abs_of_nonneg (Real.rpow_nonneg (by linarith : 0≤x) _),one_mul] using h

open Complex Filter Topology
noncomputable def poleRemovedL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ → ℂ :=
  if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ q else χ.LFunction
noncomputable def primeLogDerivativeRegular {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  -deriv (poleRemovedL χ) s / poleRemovedL χ s
theorem poleRemovedL_differentiable {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) : Differentiable ℂ (poleRemovedL χ) := by
  unfold poleRemovedL
  split_ifs with hχ
  · exact DirichletCharacter.differentiable_LFunctionTrivChar₁ q
  · exact DirichletCharacter.differentiable_LFunction hχ
theorem poleRemovedL_ne_zero {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 ≤ s.re) :
    poleRemovedL χ s ≠ 0 := by
  unfold poleRemovedL
  split_ifs with hχ
  · rcases eq_or_ne s 1 with rfl | hs1
    · exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q
    · rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1]
      refine mul_ne_zero (sub_ne_zero.mpr hs1) ?_
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re 1 (.inr hs1) hs
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs
theorem primeLogDerivativeRegular_analyticAt {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : poleRemovedL χ s ≠ 0) :
    AnalyticAt ℂ (primeLogDerivativeRegular χ) s := by
  have h := (poleRemovedL_differentiable χ).analyticAt s
  exact h.deriv.neg.div h hs
theorem primeLogDerivativeRegular_eq {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    primeLogDerivativeRegular χ s =
      LSeries (fun n : ℕ => χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) s -
        (if χ = 1 then 1 / (s - 1) else 0) := by
  have hs1 : s ≠ 1 := by intro h; simp [h] at hs
  have hL := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
  change LSeries (fun n : ℕ => χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) s =
    -deriv (LSeries (fun n : ℕ => χ (n : ZMod q))) s /
      LSeries (fun n : ℕ => χ (n : ZMod q)) s at hL
  rw [hL, ← DirichletCharacter.LFunction_eq_LSeries χ hs,
    ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs]
  by_cases hχ : χ = 1
  · subst χ
    have hn := DirichletCharacter.LFunction_ne_zero_of_one_le_re
      (1 : DirichletCharacter ℂ q) (.inr hs1) hs.le
    simp only [primeLogDerivativeRegular, poleRemovedL, ↓reduceIte]
    rw [DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one q hs1,
      DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1]
    change -((s-1)*deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q)) s +
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s) /
      ((s-1)*DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s) = _
    field_simp
    ring
  · simp [primeLogDerivativeRegular, poleRemovedL, hχ]
end LargePrimeGaps
end OAI
-- DirichletGrowth
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
open Filter Topology
open Complex Filter Topology
open Complex Filter Topology Set MeasureTheory Asymptotics
noncomputable def discrepancyTail (A : ℝ → ℂ) (u : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Ioi u, A t * (t:ℂ)^(-(s+1))
lemma discrepancyTail_integrable {A : ℝ → ℂ} {u D : ℝ} (hu : 0 < u) (hD : 0 ≤ D)
    (hA : Measurable A) (hbound : ∀ t, u < t → ‖A t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t => A t * (t:ℂ)^(-(s+1))) (Ioi u) := by
  have hp : (-(s+1)).re < -1 := by simp only [neg_re,add_re,one_re]; linarith
  have hi := (integrableOn_Ioi_norm_cpow_of_lt hp hu).const_mul D
  have hm := (integrableOn_Ioi_cpow_of_lt hp hu).aestronglyMeasurable
  refine hi.mono (hA.aestronglyMeasurable.restrict.mul hm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hD (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg _)
lemma discrepancyTail_norm_le {A : ℝ → ℂ} {u D : ℝ} (hu : 0 < u) (_hD : 0 ≤ D)
    (_hA : Measurable A) (hbound : ∀ t, u < t → ‖A t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    ‖discrepancyTail A u s‖ ≤ D * u^(-s.re)/s.re := by
  have hi := (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re-1 < -1) hu).const_mul D
  calc
    _ ≤ ∫ t in Ioi u, D*t^(-s.re-1) := by
      apply norm_integral_le_of_norm_le hi
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (hu.trans ht)]
      simp only [neg_re,add_re,one_re,neg_add_rev]
      have he : -1 + -s.re = -s.re-1 := by ring
      rw [he]
      exact mul_le_mul_of_nonneg_right (hbound t ht) (Real.rpow_nonneg (hu.trans ht).le _)
    _ = _ := by
      rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith : -s.re-1 < -1) hu]
      ring_nf
lemma discrepancyTail_eq_mellin {A : ℝ → ℂ} {u : ℝ} (hu : 0 ≤ u) (s : ℂ) :
    discrepancyTail A u s = mellin ((Ioi u).indicator A) (-s) := by
  rw [mellin]
  simp_rw [←Set.indicator_smul]
  rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
  have he : Ioi u ∩ Ioi 0 = Ioi u := Set.inter_eq_left.mpr (fun t ht => hu.trans_lt ht)
  rw [he]
  unfold discrepancyTail
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 2
  ring
lemma discrepancyTail_differentiableAt {A : ℝ → ℂ} {u D : ℝ} (hu : 0 < u) (hD : 0 ≤ D)
    (hA : Measurable A) (hbound : ∀ t, u < t → ‖A t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (discrepancyTail A u) s := by
  let B := (Ioi u).indicator A
  have hm : Measurable B := hA.indicator measurableSet_Ioi
  have hb : ∀ t, ‖B t‖ ≤ D := by
    intro t
    by_cases ht : u < t
    · simpa [B,ht] using hbound t ht
    · simpa [B,ht] using hD
  have hloc : LocallyIntegrableOn B (Ioi 0) :=
    ((locallyIntegrable_const D).mono hm.aestronglyMeasurable
      (.of_forall (fun t => (hb t).trans (le_abs_self D)))).locallyIntegrableOn _
  have htop : B =O[atTop] (fun t : ℝ => t^(-(0:ℝ))) := by
    refine isBigO_iff.mpr ⟨D,Eventually.of_forall ?_⟩
    intro t
    simpa using hb t
  have hbot : B =O[𝓝[>] 0] (fun t : ℝ => t^(-(-s.re-1))) := by
    refine isBigO_iff.mpr ⟨0,?_⟩
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hu)] with t ht
    simp [B,not_lt.mpr ht.le]
  have hd := mellin_differentiableAt_of_isBigO_rpow hloc htop
    (by simpa using hs : (-s).re < 0) hbot (by simp : -s.re-1 < (-s).re)
  have he : discrepancyTail A u = fun z => mellin B (-z) := funext (discrepancyTail_eq_mellin hu.le)
  rw [he]
  exact hd.comp s differentiableAt_id.neg
open Finset
lemma periodic_sum_norm_le {f : ℕ → ℂ} {q : ℕ} (hq : 0 < q)
    (hp : ∀ n, f (q+n) = f n) (hz : ∑ n ∈ range q, f n = 0)
    (hb : ∀ n, ‖f n‖ ≤ 1) (N : ℕ) : ‖∑ n ∈ range N, f n‖ ≤ q := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hN : N < q
    · calc
        _ ≤ ∑ n ∈ range N, ‖f n‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ range N, (1:ℝ) := sum_le_sum (fun n _ => hb n)
        _ = N := by simp
        _ ≤ q := by exact_mod_cast hN.le
    · have he : q+(N-q) = N := Nat.add_sub_of_le (not_lt.mp hN)
      rw [←he, sum_range_add, hz, zero_add]
      simp_rw [hp]
      exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)
lemma char_sum_range_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) : ∑ n ∈ range q, χ (n : ZMod q) = 0 := by
  rw [←Fin.sum_univ_eq_sum_range]
  have he := (ZMod.finEquiv q).toEquiv.sum_comp χ
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q =>
    have hz := he.trans (MulChar.sum_eq_zero_of_ne_one hχ)
    change (∑ i : Fin (q+1), χ i) = 0 at hz
    calc
      _ = ∑ i : Fin (q+1), χ (i : Fin (q+1)) := by
        apply Finset.sum_congr rfl
        intro i hi
        congr 1
        exact Fin.cast_val_eq_self i
      _ = 0 := hz
lemma char_sum_Icc_norm_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (N : ℕ) : ‖∑ n ∈ Icc 1 N, χ (n : ZMod q)‖ ≤ q+1 := by
  have hr := periodic_sum_norm_le (NeZero.pos q)
    (f := fun n => χ (n : ZMod q)) (by intro n; simp)
    (char_sum_range_zero hχ) (fun n => χ.norm_le_one _) (N+1)
  have he : ∑ n ∈ range (N+1), χ (n : ZMod q) =
      χ (0 : ZMod q) + ∑ n ∈ Icc 1 N, χ (n : ZMod q) := by
    rw [Nat.range_succ_eq_Icc_zero, ←Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le N)]
    simp
  rw [he] at hr
  calc
    _ = ‖(χ (0 : ZMod q) + ∑ n ∈ Icc 1 N, χ (n : ZMod q)) - χ 0‖ := by congr 1; ring
    _ ≤ ‖χ (0 : ZMod q) + ∑ n ∈ Icc 1 N, χ (n : ZMod q)‖ + ‖χ 0‖ := norm_sub_le _ _
    _ ≤ q+1 := add_le_add hr (χ.norm_le_one _)
noncomputable def seriesDiscrepancy (f : ℕ → ℂ) (c : ℂ) (t : ℝ) : ℂ :=
  (∑ n ∈ Icc 1 ⌊t⌋₊, f n) - c*t
lemma measurable_seriesDiscrepancy (f : ℕ → ℂ) (c : ℂ) :
    Measurable (seriesDiscrepancy f c) := by
  exact ((measurable_of_countable (fun N : ℕ => ∑ n ∈ Icc 1 N, f n)).comp
    Nat.measurable_floor).sub (measurable_const.mul Complex.continuous_ofReal.measurable)
noncomputable def regularSeries (f : ℕ → ℂ) (c : ℂ) (s : ℂ) : ℂ :=
  c+s*discrepancyTail (seriesDiscrepancy f c) 1 s
lemma regularSeries_differentiableAt {f : ℕ → ℂ} {c : ℂ} {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ t, 1 < t → ‖seriesDiscrepancy f c t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (regularSeries f c) s := by
  exact (differentiableAt_const c).add (differentiableAt_id.mul
    (discrepancyTail_differentiableAt zero_lt_one hD (measurable_seriesDiscrepancy f c) hb hs))
lemma regularSeries_eq_LSeries_sub {f : ℕ → ℂ} {c : ℂ} {D : ℝ}
    (hf : ∀ n, ‖f n‖ ≤ 1) (hD : 0 ≤ D)
    (hb : ∀ t, 1 < t → ‖seriesDiscrepancy f c t‖ ≤ D) {s : ℂ} (hs : 1 < s.re) :
    regularSeries f c s = LSeries f s - c/(s-1) := by
  have hO : (fun n => ∑ k ∈ Icc 1 n, ‖f k‖) =O[atTop] (fun n => (n:ℝ)^(1:ℝ)) := by
    refine isBigO_iff.mpr ⟨1, .of_forall (fun n => ?_)⟩
    simp only [Real.rpow_one, one_mul, Real.norm_eq_abs]
    rw [abs_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _))]
    calc
      _ ≤ ∑ _k ∈ Icc 1 n, (1:ℝ) := sum_le_sum (fun n _ => hf n)
      _ ≤ |(n:ℝ)| := by simp
  rw [LSeries_eq_mul_integral' f zero_le_one hs hO]
  have hiA := discrepancyTail_integrable zero_lt_one hD (measurable_seriesDiscrepancy f c) hb
    (zero_lt_one.trans hs)
  have hi := integrableOn_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs : (-s).re < -1) zero_lt_one
  have he (t : ℝ) (ht : 1 < t) :
      (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * (t:ℂ)^(-(s+1)) =
      seriesDiscrepancy f c t * (t:ℂ)^(-(s+1)) + c*(t:ℂ)^(-s) := by
    have ht0 : (t:ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans ht).ne'
    have ht1 : (t:ℂ)*(t:ℂ)^(-(s+1)) = (t:ℂ)^(-s) := by
      nth_rw 1 [←Complex.cpow_one (t:ℂ)]
      rw [←Complex.cpow_add _ _ ht0]
      congr 1
      ring
    dsimp [seriesDiscrepancy]
    rw [sub_mul, mul_assoc c, ht1]
    ring
  have hs0 : s-1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hv : ∫ t in Ioi (1:ℝ), (t:ℂ)^(-s) = 1/(s-1) := by
    rw [integral_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs : (-s).re < -1) zero_lt_one]
    simp only [ofReal_one, one_cpow]
    have he : -s+1 = -(s-1) := by ring
    rw [he, neg_div_neg_eq]
  rw [setIntegral_congr_fun measurableSet_Ioi he,
    integral_add hiA (hi.const_mul c), integral_const_mul, hv]
  dsimp [regularSeries,discrepancyTail]
  field_simp [hs0]
  ring
lemma sum_Icc_zero_eq {f : ℕ → ℂ} (hf : f 0 = 0) (N : ℕ) :
    ∑ k ∈ Icc 0 N, f k = ∑ k ∈ Icc 1 N, f k := by
  rw [←Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le N)]
  simp [hf]
lemma weighted_sum_abel {f : ℕ → ℂ} (hf : f 0 = 0) {N : ℕ} (hN : 1 ≤ N)
    {s : ℂ} (hs : 0 < s.re) :
    ∑ n ∈ Icc 1 N, f n * (n:ℂ)^(-s) =
      (∑ n ∈ Icc 1 N, f n)*(N:ℂ)^(-s) +
        s*∫ t in (1:ℝ)..N, (∑ n ∈ Icc 1 ⌊t⌋₊, f n)*(t:ℂ)^(-(s+1)) := by
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos hs
  have hd (t:ℝ) (ht : t ∈ Set.Icc 1 (N:ℝ)) :
      HasDerivAt (fun t : ℝ => (t:ℂ)^(-s)) ((-s)*(t:ℂ)^(-(s+1))) t := by
    rw [show -(s+1) = -s-1 by ring]
    exact hasDerivAt_ofReal_cpow_const ((zero_lt_one.trans_le ht.1).ne') (neg_ne_zero.mpr hs0)
  have hcont : ContinuousOn (fun t : ℝ => (-s)*(t:ℂ)^(-(s+1))) (Set.Icc 1 (N:ℝ)) := by
    intro t ht
    exact (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const _ _
      (.inr (zero_lt_one.trans_le ht.1).ne'))).continuousWithinAt
  have hi : IntegrableOn (deriv (fun t:ℝ => (t:ℂ)^(-s))) (Set.Icc 1 (N:ℝ)) :=
    hcont.integrableOn_Icc.congr_fun (fun t ht => (hd t ht).deriv.symm) measurableSet_Icc
  have ha := sum_mul_eq_sub_sub_integral_mul' f hN (fun t ht => (hd t (by simpa using ht)).differentiableAt) (by simpa using hi)
  have he : (insert 1 (Finset.Ioc 1 N) : Finset ℕ) = Finset.Icc 1 N := by
    ext k
    simp only [Finset.mem_insert,Finset.mem_Ioc,Finset.mem_Icc]
    omega
  have hint : (∫ t in Set.Ioc (1:ℝ) (N:ℝ),
      deriv (fun t:ℝ => (t:ℂ)^(-s)) t * ∑ k ∈ Icc 0 ⌊t⌋₊, f k) =
      (-s)*∫ t in (1:ℝ)..N, (∑ k ∈ Icc 1 ⌊t⌋₊, f k)*(t:ℂ)^(-(s+1)) := by
    rw [intervalIntegral.integral_of_le hNR, ←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [(hd t ⟨ht.1.le,ht.2⟩).deriv,sum_Icc_zero_eq hf]
    ring
  simp only [Nat.cast_one, Complex.ofReal_natCast, Complex.ofReal_one] at ha
  rw [hint] at ha
  simp only [one_cpow,one_mul,sum_Icc_zero_eq hf,Finset.Icc_self,sum_singleton] at ha
  conv_lhs => rw [←he,sum_insert (by simp)]
  simp only [Nat.cast_one,one_cpow,mul_one]
  simp_rw [mul_comm (f _) ((_:ℂ)^(-s))]
  rw [ha]
  ring
lemma cpow_sub_eq_mul_intervalIntegral {N : ℝ} (hN : 1 ≤ N) (s : ℂ) :
    (N:ℂ)^(1-s)-1 = (1-s)*∫ t in (1:ℝ)..N, (t:ℂ)^(-s) := by
  by_cases hs : s = 1
  · subst s
    simp
  · have hn : (0:ℝ) ∉ Set.uIcc 1 N := by rw [Set.uIcc_of_le hN]; simp
    rw [integral_cpow (.inr ⟨by simpa using hs,hn⟩)]
    simp only [Complex.ofReal_one,one_cpow]
    have he : -s+1 = 1-s := by ring
    rw [he]
    field_simp
lemma regularSeries_cutoff {f : ℕ → ℂ} {c : ℂ} {D : ℝ} (hf : f 0 = 0)
    (hD : 0 ≤ D) (hb : ∀ t, 1 < t → ‖seriesDiscrepancy f c t‖ ≤ D)
    {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    regularSeries f c s = (∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) -
      seriesDiscrepancy f c N * (N:ℂ)^(-s) +
      s*discrepancyTail (seriesDiscrepancy f c) N s -
      c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s) := by
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (N:ℂ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN).ne'
  have hi := discrepancyTail_integrable zero_lt_one hD (measurable_seriesDiscrepancy f c) hb hs
  have htail := intervalIntegral.integral_Ioi_sub_Ioi hi hNR
  have hp : ∀ t ∈ Set.Icc (1:ℝ) (N:ℝ),
      (t:ℂ)*(t:ℂ)^(-(s+1)) = (t:ℂ)^(-s) := by
    intro t ht
    have ht0 : (t:ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le ht.1).ne'
    nth_rw 1 [←Complex.cpow_one (t:ℂ)]
    rw [←Complex.cpow_add _ _ ht0]
    congr 1
    ring
  have hip : IntervalIntegrable (fun t:ℝ => (t:ℂ)^(-s)) volume 1 N :=
    intervalIntegral.intervalIntegrable_cpow (.inr (by rw [Set.uIcc_of_le hNR]; simp))
  have hiA : IntervalIntegrable (fun t:ℝ => seriesDiscrepancy f c t*(t:ℂ)^(-(s+1))) volume 1 N :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hNR).mpr (hi.mono_set Set.Ioc_subset_Ioi_self)
  have hint : (∫ t in (1:ℝ)..N, (∑ n ∈ Icc 1 ⌊t⌋₊, f n)*(t:ℂ)^(-(s+1))) =
      (∫ t in (1:ℝ)..N, seriesDiscrepancy f c t*(t:ℂ)^(-(s+1))) +
        c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s) := by
    rw [←intervalIntegral.integral_const_mul, ←intervalIntegral.integral_add hiA (hip.const_mul c)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hNR] at ht
    dsimp [seriesDiscrepancy]
    rw [sub_mul,mul_assoc c,hp t ht]
    ring
  have hab := weighted_sum_abel hf hN hs
  rw [hint, ←htail] at hab
  have hpow : (N:ℂ)*(N:ℂ)^(-s) = (N:ℂ)^(1-s) := by
    nth_rw 1 [←Complex.cpow_one (N:ℂ)]
    rw [←Complex.cpow_add _ _ hn0]
    congr 1
  have hc := cpow_sub_eq_mul_intervalIntegral hNR s
  simp only [Complex.ofReal_natCast] at hc
  dsimp [regularSeries,discrepancyTail]
  rw [hab]
  simp only [seriesDiscrepancy,Nat.floor_natCast,Complex.ofReal_natCast]
  rw [sub_mul,mul_assoc c,hpow,sub_eq_iff_eq_add.mp hc]
  ring
lemma sum_cpow_norm_le {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) {ε : ℝ} (hε : 0 < ε)
    {s : ℂ} (hs : 1-ε ≤ s.re) {N : ℕ} (_hN : 1 ≤ N) :
    ‖∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)‖ ≤
      (∑' n : ℕ, (n:ℝ)^(-1-ε)) * (N:ℝ)^(2*ε) := by
  have hsumm : Summable (fun n : ℕ => (n:ℝ)^(-1-ε)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ‖f n*(n:ℂ)^(-s)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Icc 1 N, (n:ℝ)^(-1-ε)*(N:ℝ)^(2*ε) := by
      apply sum_le_sum
      intro n hn
      have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
      have hnN : (n:ℝ) ≤ N := by exact_mod_cast (mem_Icc.mp hn).2
      have hn0 := zero_lt_one.trans_le hn1
      rw [norm_mul]
      have hn0C : (n:ℂ) = ((n:ℝ):ℂ) := by simp
      rw [hn0C,Complex.norm_cpow_eq_rpow_re_of_pos hn0,Complex.neg_re]
      calc
        _ ≤ (n:ℝ)^(-s.re) := by
          simpa using mul_le_mul_of_nonneg_right (hf n) (Real.rpow_nonneg hn0.le (-s.re))
        _ ≤ (n:ℝ)^(-1+ε) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
        _ = (n:ℝ)^(-1-ε)*(n:ℝ)^(2*ε) := by rw [←Real.rpow_add hn0]; congr 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn0.le hnN (by positivity))
          (Real.rpow_nonneg hn0.le _)
    _ = (∑ n ∈ Icc 1 N, (n:ℝ)^(-1-ε))*(N:ℝ)^(2*ε) := by rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hsumm.sum_le_tsum _ (fun n _ => Real.rpow_nonneg n.cast_nonneg _))
      (Real.rpow_nonneg N.cast_nonneg _)
lemma norm_intervalIntegral_cpow_le {ε N : ℝ} (hε : 0 < ε) (hN : 1 ≤ N)
    {s : ℂ} (hs : 1-ε ≤ s.re) :
    ‖∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ ≤ N^ε/ε := by
  have hn : (0:ℝ) ∉ Set.uIcc 1 N := by rw [Set.uIcc_of_le hN]; simp
  calc
    _ ≤ ∫ t in (1:ℝ)..N, t^(-1+ε) := by
      apply intervalIntegral.norm_integral_le_of_norm_le hN
        (.of_forall (fun t ht => ?_)) (intervalIntegral.intervalIntegrable_rpow (.inr hn))
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht.1),Complex.neg_re]
      exact Real.rpow_le_rpow_of_exponent_le ht.1.le (by linarith)
    _ = (N^ε-1)/ε := by
      rw [integral_rpow (.inl (by linarith : -1 < -1+ε))]
      have he : -1+ε+1 = ε := by ring
      simp [he]
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hε.le
lemma regularSeries_norm_cutoff {f : ℕ → ℂ} {c : ℂ} {D ε : ℝ}
    (hf0 : f 0 = 0) (hf : ∀ n, ‖f n‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hD : 0 ≤ D)
    (hb : ∀ t, 1 ≤ t → ‖seriesDiscrepancy f c t‖ ≤ D)
    (hε : 0 < ε) (hε1 : ε ≤ 1/2) {N : ℕ} (hN : 1 ≤ N) {s : ℂ}
    (hs : 1-ε ≤ s.re) (hNs : D*(1+‖s‖) ≤ N) :
    ‖regularSeries f c s‖ ≤ ((∑' n : ℕ, (n:ℝ)^(-1-ε))+2+1/ε)*(N:ℝ)^(2*ε) := by
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hNP := zero_lt_one.trans_le hNR
  have hs0 : 0 < s.re := by linarith
  have hhalf : 1/2 ≤ s.re := by linarith
  have htail := discrepancyTail_norm_le hNP hD (measurable_seriesDiscrepancy f c)
    (fun t ht => hb t (hNR.trans ht.le)) hs0
  have hboundary : ‖seriesDiscrepancy f c N * (N:ℂ)^(-s)‖ ≤ D*(N:ℝ)^(-s.re) := by
    rw [norm_mul, ←Complex.ofReal_natCast N, Complex.norm_cpow_eq_rpow_re_of_pos hNP,Complex.neg_re]
    exact mul_le_mul_of_nonneg_right (hb _ hNR) (Real.rpow_nonneg hNP.le _)
  have hsmall : ‖seriesDiscrepancy f c N * (N:ℂ)^(-s)‖ +
      ‖s*discrepancyTail (seriesDiscrepancy f c) N s‖ ≤ 2*(N:ℝ)^ε := by
    have ht : D*(N:ℝ)^(-s.re)/s.re ≤ 2*D*(N:ℝ)^(-s.re) := by
      apply (div_le_iff₀ hs0).mpr
      have hn := Real.rpow_nonneg hNP.le (-s.re)
      nlinarith [mul_nonneg hD hn,mul_nonneg (mul_nonneg hD hn) (sub_nonneg.mpr hhalf)]
    have he : (N:ℝ)*(N:ℝ)^(-s.re) ≤ (N:ℝ)^ε := by
      nth_rw 1 [←Real.rpow_one (N:ℝ)]
      rw [←Real.rpow_add hNP]
      apply Real.rpow_le_rpow_of_exponent_le hNR
      linarith
    calc
      _ ≤ D*(N:ℝ)^(-s.re) + ‖s‖*(2*D*(N:ℝ)^(-s.re)) := by
        nth_rw 2 [norm_mul]
        exact add_le_add hboundary (mul_le_mul_of_nonneg_left (htail.trans ht) (norm_nonneg s))
      _ ≤ 2*(N:ℝ)*(N:ℝ)^(-s.re) := by
        have hcoeff : D+2*‖s‖*D ≤ 2*(N:ℝ) := by nlinarith
        nlinarith [mul_nonneg (sub_nonneg.mpr hcoeff) (Real.rpow_nonneg hNP.le (-s.re))]
      _ ≤ _ := by nlinarith [he]
  have hi : ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ ≤ (N:ℝ)^ε/ε := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans (by
      simpa using norm_intervalIntegral_cpow_le hε hNR hs)
  have hp : (N:ℝ)^ε ≤ (N:ℝ)^(2*ε) := Real.rpow_le_rpow_of_exponent_le hNR (by linarith)
  rw [regularSeries_cutoff hf0 hD (fun t ht => hb t ht.le) hN hs0]
  calc
    _ ≤ ‖∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)‖ +
        (‖seriesDiscrepancy f c N * (N:ℂ)^(-s)‖ +
        ‖s*discrepancyTail (seriesDiscrepancy f c) N s‖) +
        ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ := by
      calc
        _ ≤ ‖(∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) - seriesDiscrepancy f c N * (N:ℂ)^(-s) +
             s*discrepancyTail (seriesDiscrepancy f c) N s‖ +
             ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ := norm_sub_le _ _
        _ ≤ (‖(∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) - seriesDiscrepancy f c N * (N:ℂ)^(-s)‖ +
             ‖s*discrepancyTail (seriesDiscrepancy f c) N s‖) +
             ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ := add_le_add (norm_add_le _ _) le_rfl
        _ ≤ _ := by
          have htri := norm_sub_le (∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) (seriesDiscrepancy f c N * (N:ℂ)^(-s))
          linarith
    _ ≤ ((∑' n : ℕ, (n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
      2*(N:ℝ)^ε+(N:ℝ)^ε/ε := add_le_add (add_le_add (sum_cpow_norm_le hf hε hs hN) hsmall) hi
    _ ≤ ((∑' n : ℕ, (n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
      2*(N:ℝ)^(2*ε)+(N:ℝ)^(2*ε)/ε := by
        linarith [div_le_div_of_nonneg_right hp hε.le]
    _ = _ := by ring
lemma regularSeries_norm_small_power {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : ℕ → ℂ) (c : ℂ) (D : ℝ),
      f 0 = 0 → (∀ n, ‖f n‖ ≤ 1) → ‖c‖ ≤ 1 → 0 ≤ D →
      (∀ t, 1 ≤ t → ‖seriesDiscrepancy f c t‖ ≤ D) →
      ∀ s : ℂ, 1-ε ≤ s.re →
      ‖regularSeries f c s‖ ≤ K*((D+1)*(‖s‖+2))^(2*ε) := by
  let K₀ := (∑' n : ℕ, (n:ℝ)^(-1-ε))+2+1/ε
  have hK₀ : 0 < K₀ := by
    have ht : 0 ≤ ∑' n : ℕ, (n:ℝ)^(-1-ε) := tsum_nonneg (fun n => Real.rpow_nonneg n.cast_nonneg _)
    dsimp [K₀]
    positivity
  refine ⟨K₀*2^(2*ε), by positivity, ?_⟩
  intro f c D hf0 hf hc hD hb s hs
  let B := (D+1)*(‖s‖+2)
  have hB : 1 ≤ B := by dsimp [B]; nlinarith [norm_nonneg s]
  let N := ⌈B⌉₊
  have hBN : B ≤ (N:ℝ) := Nat.le_ceil B
  have hN : 1 ≤ N := by exact_mod_cast (hB.trans hBN)
  have hN2 : (N:ℝ) ≤ 2*B := by
    have := Nat.ceil_lt_add_one (zero_lt_one.trans_le hB).le
    change (N:ℝ) < B+1 at this
    linarith
  have hcut := regularSeries_norm_cutoff hf0 hf hc hD hb hε hε1 hN hs
    (show D*(1+‖s‖) ≤ (N:ℝ) from (by dsimp [B] at hBN; nlinarith [norm_nonneg s]))
  calc
    _ ≤ K₀*(N:ℝ)^(2*ε) := hcut
    _ ≤ K₀*(2*B)^(2*ε) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow N.cast_nonneg hN2 (by positivity)) hK₀.le
    _ = _ := by rw [Real.mul_rpow (by norm_num) (by linarith : 0 ≤ B)]; ring
def positiveCoefficients (f : ℕ → ℂ) (n : ℕ) : ℂ := if n = 0 then 0 else f n
lemma positiveCoefficients_zero (f : ℕ → ℂ) : positiveCoefficients f 0 = 0 := by simp [positiveCoefficients]
lemma positiveCoefficients_norm_le {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (n : ℕ) :
    ‖positiveCoefficients f n‖ ≤ 1 := by
  by_cases hn : n=0 <;> simp [positiveCoefficients,hn,hf]
lemma sum_positiveCoefficients (f : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, positiveCoefficients f n = ∑ n ∈ Icc 1 N, f n := by
  apply sum_congr rfl
  intro n hn
  simp [positiveCoefficients,show n ≠ 0 from Nat.ne_of_gt (mem_Icc.mp hn).1]
lemma LSeries_positiveCoefficients (f : ℕ → ℂ) (s : ℂ) :
    LSeries (positiveCoefficients f) s = LSeries f s := by
  apply LSeries_congr
  intro n hn
  simp [positiveCoefficients,hn]
lemma discrepancy_character_bound {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (t : ℝ) :
    ‖seriesDiscrepancy (positiveCoefficients (fun n => χ (n : ZMod q))) 0 t‖ ≤ q+1 := by
  simpa [seriesDiscrepancy,sum_positiveCoefficients] using char_sum_Icc_norm_le hχ ⌊t⌋₊
lemma discrepancy_constant_bound {t : ℝ} (ht : 1 ≤ t) :
    ‖seriesDiscrepancy (positiveCoefficients (fun _ => 1)) 1 t‖ ≤ 1 := by
  simp only [seriesDiscrepancy,sum_positiveCoefficients,Finset.sum_const,nsmul_eq_mul,
    mul_one,Nat.card_Icc,Nat.add_sub_cancel,one_mul]
  rw [←Complex.ofReal_natCast,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have ht0 := (show (0:ℝ) ≤ t by linarith)
  rw [abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le ht0))]
  have := Nat.lt_floor_add_one t
  linarith
lemma regularSeries_character_eq {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    regularSeries (positiveCoefficients (fun n => χ (n : ZMod q))) 0 s = χ.LFunction s := by
  let f := positiveCoefficients (fun n => χ (n : ZMod q))
  have hfrac : AnalyticOnNhd ℂ (regularSeries f 0) {s : ℂ | 0 < s.re} := by
    apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
    intro s hs
    exact (regularSeries_differentiableAt (by positivity : (0:ℝ) ≤ q+1)
      (fun t _ => discrepancy_character_bound hχ t) hs).differentiableWithinAt
  have hL : AnalyticOnNhd ℂ χ.LFunction {s : ℂ | 0 < s.re} :=
    fun s _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt s
  have he : regularSeries f 0 =ᶠ[𝓝 (2:ℂ)] χ.LFunction := by
    filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually (lt_mem_nhds (by norm_num : (1:ℝ) < (2:ℂ).re))] with z hz
    rw [regularSeries_eq_LSeries_sub (positiveCoefficients_norm_le (fun n => χ.norm_le_one _))
      (by positivity : (0:ℝ) ≤ q+1) (fun t _ => discrepancy_character_bound hχ t) hz]
    simp only [zero_div,sub_zero]
    rw [LSeries_positiveCoefficients,DirichletCharacter.LFunction_eq_LSeries χ hz]
  exact hfrac.eqOn_of_preconnected_of_eventuallyEq hL (convex_halfSpace_re_gt 0).isPreconnected
    (show (2:ℂ) ∈ {s:ℂ | 0<s.re} by norm_num) he hs
lemma LFunction_norm_small_power {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 1-ε ≤ s.re →
      ‖χ.LFunction s‖ ≤ K*((q+2)*(‖s‖+2))^(2*ε) := by
  obtain ⟨K,hK,h⟩ := regularSeries_norm_small_power hε hε1
  refine ⟨K,hK,fun q _ χ hχ s hs => ?_⟩
  have he := h _ 0 (q+1) (positiveCoefficients_zero _) (positiveCoefficients_norm_le (fun n => χ.norm_le_one _))
    (by simp) (by positivity) (fun t _ => discrepancy_character_bound hχ t) s hs
  rw [regularSeries_character_eq hχ (by linarith)] at he
  convert he using 1
  congr 3
  ring
lemma regularSeries_deriv_norm_small_power {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : ℕ → ℂ) (c : ℂ) (D : ℝ),
      f 0 = 0 → (∀ n, ‖f n‖ ≤ 1) → ‖c‖ ≤ 1 → 0 ≤ D →
      (∀ t, 1 ≤ t → ‖seriesDiscrepancy f c t‖ ≤ D) →
      ∀ s : ℂ, 1-ε/2 ≤ s.re →
      ‖deriv (regularSeries f c) s‖ ≤ K*((D+1)*(‖s‖+2))^(2*ε) := by
  obtain ⟨K,hK,h⟩ := regularSeries_norm_small_power hε hε1
  refine ⟨K*2^(2*ε)/(ε/2),by positivity,?_⟩
  intro f c D hf0 hf hc hD hb s hs
  have hε2 : 0 < ε/2 := by positivity
  have hre (z:ℂ) (hz : dist z s ≤ ε/2) : 1-ε ≤ z.re := by
    have hd := Complex.re_le_norm (s-z)
    rw [Complex.sub_re,←dist_eq_norm,dist_comm] at hd
    linarith
  have hd : DiffContOnCl ℂ (regularSeries f c) (Metric.ball s (ε/2)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hε2.ne']
    intro z hz
    exact (regularSeries_differentiableAt hD (fun t ht => hb t ht.le) (by
      have := hre z (Metric.mem_closedBall.mp hz)
      linarith)).differentiableWithinAt
  have hbnd (z:ℂ) (hz : z ∈ Metric.sphere s (ε/2)) :
      ‖regularSeries f c z‖ ≤ K*2^(2*ε)*((D+1)*(‖s‖+2))^(2*ε) := by
    have hdist := Metric.mem_sphere.mp hz
    have hzR := hre z hdist.le
    have hnorm : ‖z‖+2 ≤ 2*(‖s‖+2) := by
      have : ‖z‖ ≤ dist z s + ‖s‖ := by simpa [dist_eq_norm] using norm_add_le (z-s) s
      rw [hdist] at this
      nlinarith [norm_nonneg s]
    calc
      _ ≤ K*((D+1)*(‖z‖+2))^(2*ε) := h f c D hf0 hf hc hD hb z hzR
      _ ≤ K*(2*((D+1)*(‖s‖+2)))^(2*ε) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)) hK.le
      _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity)]; ring
  have hder := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hε2 hd hbnd
  convert hder using 1
  ring
end LargePrimeGaps
end OAI
-- TaylorBounds
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
open Filter Topology
open Complex Filter Topology
open Complex Filter Topology Set MeasureTheory Asymptotics
open Finset
open Complex Filter Topology Finset
lemma power_series_tail_bound {a : ℕ → ℝ} {M r z : ℝ} (_hM : 0 ≤ M)
    (hr : 0 < r) (hz : 0 ≤ z) (hzr : z < r)
    (hb : ∀ n, |a n| ≤ M/r^n) (N : ℕ) :
    |∑' n : ℕ, a (n+N)*z^(n+N)| ≤ M*(z/r)^N/(1-z/r) := by
  have hρ : 0 ≤ z/r := div_nonneg hz hr.le
  have hρ1 : z/r < 1 := (div_lt_one hr).mpr hzr
  have hg := (summable_geometric_of_lt_one hρ hρ1).mul_left (M*(z/r)^N)
  have hbound (n : ℕ) : ‖a (n+N)*z^(n+N)‖ ≤ (M*(z/r)^N)*(z/r)^n := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hz _)]
    calc
      _ ≤ (M/r^(n+N))*z^(n+N) := mul_le_mul_of_nonneg_right (hb _) (pow_nonneg hz _)
      _ = M*(z/r)^(n+N) := by rw [div_pow]; ring
      _ = _ := by rw [pow_add]; ring
  have hn := hg.of_nonneg_of_le (fun n => norm_nonneg _) hbound
  calc
    _ = ‖∑' n : ℕ, a (n+N)*z^(n+N)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' n : ℕ, ‖a (n+N)*z^(n+N)‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n : ℕ, (M*(z/r)^N)*(z/r)^n := hn.tsum_le_tsum hbound hg
    _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one hρ hρ1]; rfl
lemma residue_lower_bound_of_taylor {a : ℕ → ℝ} {R M r z : ℝ} {N : ℕ}
    (hM : 0 ≤ M) (hr : 0 < r) (hz : 1 < z) (hzr : z < r)
    (hb : ∀ n, |a n| ≤ M/r^n) (ha0 : 1-R ≤ a 0)
    (ha : ∀ n, -R ≤ a n) (hN : 1 ≤ N)
    (hvalue : (∑' n : ℕ, a n*z^n) ≤ R/(z-1))
    (htail : M*(z/r)^N/(1-z/r) ≤ 1/2) :
    (z-1)/2 ≤ R*z^N := by
  have heach : ∀ n, (if n=0 then 1 else (0:ℝ)) - R*z^n ≤ a n*z^n := by
    intro n
    by_cases hn : n=0
    · simpa [hn] using ha0
    · simp only [hn,↓reduceIte,zero_sub]
      nlinarith [mul_le_mul_of_nonneg_right (ha n) (pow_nonneg (zero_lt_one.trans hz).le n)]
  have hsum := Finset.sum_le_sum (s := range N) (fun n _ => heach n)
  have hzero : (∑ n ∈ range N, if n=0 then 1 else (0:ℝ)) = 1 := by
    simp [show 0 < N by omega]
  rw [sum_sub_distrib,hzero,←mul_sum] at hsum
  have htail' := power_series_tail_bound hM hr (zero_lt_one.trans hz).le hzr hb N
  have ht : -(1/2:ℝ) ≤ ∑' n : ℕ, a (n+N)*z^(n+N) := by
    have := (abs_le.mp (htail'.trans htail)).1
    linarith
  have hs : Summable (fun n : ℕ => a n*z^n) := by
    have hρ : 0 ≤ z/r := by positivity
    have hρ1 : z/r < 1 := (div_lt_one hr).mpr hzr
    apply ((summable_geometric_of_lt_one hρ hρ1).mul_left M).of_norm_bounded
    intro n
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg (zero_lt_one.trans hz).le _)]
    calc
      _ ≤ (M/r^n)*z^n := mul_le_mul_of_nonneg_right (hb _) (pow_nonneg (zero_lt_one.trans hz).le _)
      _ = M*(z/r)^n := by rw [div_mul_eq_mul_div,div_pow]; ring
  have hdecomp := hs.sum_add_tsum_nat_add N
  have hm : 1/2 ≤ R/(z-1)+R*(∑ n ∈ range N, z^n) := by linarith
  have hgeom := geom_sum_mul z N
  have hv := (le_div_iff₀ (sub_pos.mpr hz)).mp
    (show (1/2:ℝ) ≤ (R+R*(∑ n ∈ range N, z^n)*(z-1))/(z-1) from by
      rw [add_div,mul_div_cancel_right₀ _ (sub_pos.mpr hz).ne']
      exact hm)
  have hid : R+R*(∑ n ∈ range N, z^n)*(z-1) = R*z^N := by
    rw [mul_assoc R, hgeom]
    ring
  rw [hid] at hv
  linarith
noncomputable def signedTaylorCoeff (H : ℂ → ℂ) (n : ℕ) : ℝ :=
  (((-1:ℂ)^n)*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2).re
lemma signedTaylorCoeff_hasSum {H : ℂ → ℂ} {r z : ℝ}
    (hf : DifferentiableOn ℂ H (Metric.ball 2 r)) (hz : |z| < r) :
    HasSum (fun n => signedTaylorCoeff H n*z^n) (H ((2-z:ℝ):ℂ)).re := by
  have hmem : ((2-z:ℝ):ℂ) ∈ Metric.ball (2:ℂ) r := by
    rw [Metric.mem_ball,dist_eq_norm]
    have he : ((2-z:ℝ):ℂ)-(2:ℂ) = -(z:ℂ) := by push_cast; ring
    simpa [he,Complex.norm_real,Real.norm_eq_abs] using hz
  have hs := (Complex.hasSum_taylorSeries_on_ball hf hmem).map Complex.reCLM Complex.continuous_re
  change HasSum (fun n => ((n.factorial:ℂ)⁻¹ *
    ((((2-z:ℝ):ℂ)-2)^n * iteratedDeriv n H 2)).re) (H ((2-z:ℝ):ℂ)).re at hs
  convert hs using 1
  funext n
  dsimp [signedTaylorCoeff]
  have he : ((2-z:ℝ):ℂ)-(2:ℂ) = -(z:ℂ) := by push_cast; ring
  rw [he, show (-(z:ℂ))^n = (-1:ℂ)^n * (z:ℂ)^n by rw [←mul_pow]; congr 1; ring]
  have hmul : (n.factorial:ℂ)⁻¹*((-1:ℂ)^n*(z:ℂ)^n*iteratedDeriv n H 2) =
      ((-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2)*(z:ℂ)^n := by ring
  rw [hmul]
  simp only [←Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero]
lemma signedTaylorCoeff_norm_bound {H : ℂ → ℂ} {r M : ℝ} (hr : 0 < r)
    (hf : DiffContOnCl ℂ H (Metric.ball 2 r))
    (hb : ∀ s ∈ Metric.sphere 2 r, ‖H s‖ ≤ M) (n : ℕ) :
    |signedTaylorCoeff H n| ≤ M/r^n := by
  have hder := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hb
  have hfact : (n.factorial:ℝ) ≠ 0 := by positivity
  calc
    _ ≤ ‖(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2‖ := Complex.abs_re_le_norm _
    _ = (n.factorial:ℝ)⁻¹*‖iteratedDeriv n H 2‖ := by simp [norm_pow]
    _ ≤ (n.factorial:ℝ)⁻¹*((n.factorial:ℝ)*M/r^n) := by gcongr
    _ = _ := by field_simp
lemma signedTaylorCoeff_pole (R : ℝ) (n : ℕ) :
    signedTaylorCoeff (fun s : ℂ => (R:ℂ)/(s-1)) n = R := by
  unfold signedTaylorCoeff
  simp only [div_eq_mul_inv,iteratedDeriv_const_mul_field]
  have hi : iteratedDeriv n (fun s : ℂ => (s-1)⁻¹) 2 = (-1:ℂ)^n*n.factorial := by
    rw [iteratedDeriv_eq_iterate]
    simpa only [one_mul,one_pow, show (2:ℂ)-1=1 by norm_num, one_zpow,mul_one] using
      congrFun (iter_deriv_inv_linear_sub n (1:ℂ) 1) 2
  rw [hi]
  have hf : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hp : (-1:ℂ)^n*(-1:ℂ)^n = 1 := by rw [←mul_pow]; simp
  have he : (-1:ℂ)^n*(n.factorial:ℂ)⁻¹*((R:ℂ)*((-1:ℂ)^n*n.factorial)) = R := by
    calc
      _ = ((-1:ℂ)^n*(-1:ℂ)^n)*(R:ℂ)*((n.factorial:ℂ)⁻¹*n.factorial) := by ring
      _ = _ := by rw [hp,inv_mul_cancel₀ hf]; ring
  rw [he,Complex.ofReal_re]
lemma signedTaylorCoeff_sub {F G : ℂ → ℂ} (hF : AnalyticAt ℂ F 2)
    (hG : AnalyticAt ℂ G 2) (n : ℕ) :
    signedTaylorCoeff (fun s => F s-G s) n = signedTaylorCoeff F n-signedTaylorCoeff G n := by
  unfold signedTaylorCoeff
  have hd := iteratedDeriv_sub (n:=n) hF.contDiffAt hG.contDiffAt
  change iteratedDeriv n (fun s => F s-G s) 2 = _ at hd
  rw [hd,mul_sub,Complex.sub_re]
open scoped ComplexOrder in
lemma signedTaylorCoeff_LSeries_nonneg {a : ℕ → ℂ} (ha : ∀ n, 0 ≤ a n)
    (hc : LSeries.abscissaOfAbsConv a < (2:ℝ)) (n : ℕ) :
    0 ≤ signedTaylorCoeff (LSeries a) n := by
  have h := LSeries.iteratedDeriv_alternating ha hc n
  have hf : (0:ℝ) ≤ (n.factorial:ℝ)⁻¹ := by positivity
  have hr := (Complex.nonneg_iff.mp h).1
  unfold signedTaylorCoeff
  have he : (-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n (LSeries a) 2 =
      (n.factorial:ℂ)⁻¹*((-1:ℂ)^n*iteratedDeriv n (LSeries a) 2) := by ring
  rw [he]
  simpa using mul_nonneg hf hr
open scoped ComplexOrder in
lemma LSeries_two_re_ge_one {a : ℕ → ℂ} (ha : ∀ n, 0 ≤ a n)
    (ha1 : 1 ≤ a 1) (hc : LSeries.abscissaOfAbsConv a < (2:ℝ)) :
    1 ≤ (LSeries a 2).re := by
  have hs : LSeriesSummable a 2 := LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hc)
  have hl := hs.le_tsum 1 (fun n _ => LSeries.term_nonneg (ha n) 2)
  have hterm : LSeries.term a 2 1 = a 1 := by simp
  rw [hterm] at hl
  exact (Complex.le_def.mp (ha1.trans hl)).1
open scoped ComplexOrder in
lemma signedTaylorCoeff_regular_nonneg {H : ℂ → ℂ} {a : ℕ → ℂ} {R : ℝ}
    (ha : ∀ n, 0 ≤ a n) (ha1 : 1 ≤ a 1)
    (hc : LSeries.abscissaOfAbsConv a < (2:ℝ))
    (he : H =ᶠ[𝓝 (2:ℂ)] fun s => LSeries a s-(R:ℂ)/(s-1)) :
    1-R ≤ (H 2).re ∧ ∀ n, -R ≤ signedTaylorCoeff H n := by
  have hL : AnalyticAt ℂ (LSeries a) 2 := LSeries_analyticOnNhd a 2 (by simpa using hc)
  have hP : AnalyticAt ℂ (fun s : ℂ => (R:ℂ)/(s-1)) 2 :=
    analyticAt_const.div (analyticAt_id.sub analyticAt_const) (by norm_num)
  constructor
  · rw [he.self_of_nhds]
    have h := LSeries_two_re_ge_one ha ha1 hc
    simp only [show (2:ℂ)-1=1 by norm_num,div_one,Complex.sub_re,Complex.ofReal_re]
    linarith
  · intro n
    unfold signedTaylorCoeff
    rw [he.iteratedDeriv_eq]
    change -R ≤ signedTaylorCoeff (fun s => LSeries a s-(R:ℂ)/(s-1)) n
    rw [signedTaylorCoeff_sub hL hP,signedTaylorCoeff_pole]
    linarith [signedTaylorCoeff_LSeries_nonneg ha hc n]
lemma residue_polynomial_lower {a : ℕ → ℝ} {R A Q z ε : ℝ}
    (hA : 0 ≤ A) (hQ : 2 ≤ Q) (hQA : 12*A ≤ Q)
    (hz : 1 < z) (hz1 : z ≤ 5/4) (hzε : 60*(z-1) ≤ ε)
    (hb : ∀ n, |a n| ≤ (A*Q^4)/(3/2)^n)
    (ha0 : 1-R ≤ a 0) (ha : ∀ n, -R ≤ a n)
    (hv : (∑' n : ℕ, a n*z^n) ≤ R/(z-1)) :
    ((z-1)/(2*z))*Q^(-ε) ≤ R := by
  have hQ0 : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hlogQ : 0 < Real.log Q := Real.log_pos (by linarith)
  have hz0 : 0 < z := by linarith
  have hlogz : 0 < Real.log z := Real.log_pos hz
  let N : ℕ := ⌈60*Real.log Q⌉₊
  have hNlo : 60*Real.log Q ≤ (N:ℝ) := Nat.le_ceil _
  have hNhi : (N:ℝ) < 60*Real.log Q+1 := Nat.ceil_lt_add_one (by positivity)
  have hN : 1 ≤ N := by
    have : 0 < (N:ℝ) := lt_of_lt_of_le (by positivity) hNlo
    exact_mod_cast (show 1 ≤ N from Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast this.ne'))
  have hρ : 0 ≤ z/(3/2) := by positivity
  have hρ1 : z/(3/2) ≤ 5/6 := by linarith
  have hlogρ : Real.log (5/6:ℝ) ≤ -(1/6:ℝ) := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5/6)
    linarith
  have hdecay : (z/(3/2))^N ≤ Q^(-10:ℝ) := by
    calc
      _ ≤ (5/6:ℝ)^N := pow_le_pow_left₀ hρ hρ1 N
      _ = Real.exp (Real.log (5/6:ℝ)*(N:ℝ)) := by
        rw [←Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 5/6)]
      _ ≤ Real.exp (Real.log Q*(-10)) := by
        apply Real.exp_le_exp.mpr
        have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
        nlinarith [mul_le_mul_of_nonneg_right hlogρ hN0]
      _ = _ := (Real.rpow_def_of_pos hQ0 _).symm
  have htail : (A*Q^4)*(z/(3/2))^N/(1-z/(3/2)) ≤ 1/2 := by
    have hden : 0 < 1-z/(3/2) := by linarith
    have hpow : Q^4*Q^(-10:ℝ) ≤ Q⁻¹ := by
      calc
        _ = Q^(-6:ℝ) := by
          rw [←Real.rpow_natCast,←Real.rpow_add hQ0]
          norm_num
        _ ≤ Q^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
        _ = Q⁻¹ := Real.rpow_neg_one Q
    have hp : (A*Q^4)*(z/(3/2))^N ≤ A/Q := by
      calc
        _ ≤ (A*Q^4)*Q^(-10:ℝ) := mul_le_mul_of_nonneg_left hdecay (by positivity)
        _ ≤ A*Q⁻¹ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpow hA
        _ = _ := by rw [div_eq_mul_inv]
    have hAQ : A/Q ≤ 1/12 := (div_le_iff₀ hQ0).mpr (by linarith)
    apply (div_le_iff₀ hden).mpr
    nlinarith
  have hres := residue_lower_bound_of_taylor (by positivity : (0:ℝ) ≤ A*Q^4)
    (by norm_num : (0:ℝ) < 3/2) hz (by linarith : z < 3/2) hb ha0 ha hN hv htail
  have hzpow : z^N ≤ z*Q^ε := by
    have hlogz' : 60*Real.log z ≤ ε := by
      have := Real.log_le_sub_one_of_pos hz0
      linarith
    calc
      _ = Real.exp (Real.log z*(N:ℝ)) := by rw [←Real.rpow_natCast,Real.rpow_def_of_pos hz0]
      _ ≤ Real.exp (Real.log z+(Real.log Q)*ε) := by
        apply Real.exp_le_exp.mpr
        have h1 := mul_le_mul_of_nonneg_left hNhi.le hlogz.le
        have h2 := mul_le_mul_of_nonneg_left hlogz' hlogQ.le
        nlinarith
      _ = _ := by rw [Real.exp_add,Real.exp_log hz0,Real.rpow_def_of_pos hQ0]
  have hR : 0 ≤ R := by
    by_contra! h
    have := mul_neg_of_neg_of_pos h (pow_pos hz0 N)
    linarith
  have hres' : (z-1)/2 ≤ R*(z*Q^ε) := hres.trans (mul_le_mul_of_nonneg_left hzpow hR)
  rw [Real.rpow_neg hQ0.le,←div_eq_mul_inv]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hQ0 ε)).mpr
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 2*z)).mpr
  nlinarith
open Complex Filter Topology Finset Set MeasureTheory
noncomputable def zetaRegular : ℂ → ℂ :=
  regularSeries (positiveCoefficients (fun _ => 1)) 1
lemma zetaRegular_differentiableAt {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ zetaRegular s :=
  regularSeries_differentiableAt zero_le_one (fun _ ht => discrepancy_constant_bound ht.le) hs
lemma zetaRegular_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    zetaRegular s = riemannZeta s-1/(s-1) := by
  rw [zetaRegular,regularSeries_eq_LSeries_sub (positiveCoefficients_norm_le (by simp))
    zero_le_one (fun _ ht => discrepancy_constant_bound ht.le) hs,LSeries_positiveCoefficients]
  rw [show (fun _ : ℕ => (1:ℂ)) = 1 from rfl,LSeries_one_eq_riemannZeta hs]
lemma poleRemovedZeta_eq {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunctionTrivChar₁ 1 s = (s-1)*zetaRegular s+1 := by
  have hF : AnalyticOnNhd ℂ (DirichletCharacter.LFunctionTrivChar₁ 1) {s : ℂ | 0 < s.re} :=
    fun z _ => (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).analyticAt z
  have hG : AnalyticOnNhd ℂ (fun s : ℂ => (s-1)*zetaRegular s+1) {s : ℂ | 0 < s.re} := by
    apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
    intro z hz
    exact (((differentiableAt_id.sub_const 1).mul (zetaRegular_differentiableAt hz)).add_const 1).differentiableWithinAt
  have he : DirichletCharacter.LFunctionTrivChar₁ 1 =ᶠ[𝓝 (2:ℂ)]
      fun s : ℂ => (s-1)*zetaRegular s+1 := by
    filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
      (lt_mem_nhds (by norm_num : (1:ℝ) < (2:ℂ).re))] with z hz
    have hz1 : z ≠ 1 := by intro h; simp [h] at hz
    rw [DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne hz1,
      DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq,
      zetaRegular_eq_of_one_lt_re hz]
    field_simp
    ring
  exact hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_gt 0).isPreconnected
    (show (2:ℂ) ∈ {s : ℂ | 0 < s.re} by norm_num) he hs
lemma zetaRegular_eq {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    zetaRegular s = riemannZeta s-1/(s-1) := by
  have h := poleRemovedZeta_eq hs
  rw [DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne hs1,
    DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq] at h
  have hn : s-1 ≠ 0 := sub_ne_zero.mpr hs1
  apply (mul_left_cancel₀ hn)
  rw [mul_sub,mul_div_cancel₀ _ hn]
  linear_combination -h
lemma regularSeries_norm_simple {f : ℕ → ℂ} {c : ℂ} {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ t, 1 < t → ‖seriesDiscrepancy f c t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    ‖regularSeries f c s‖ ≤ ‖c‖+‖s‖*D/s.re := by
  have h := discrepancyTail_norm_le zero_lt_one hD (measurable_seriesDiscrepancy f c) hb hs
  simp only [Real.one_rpow,mul_one] at h
  calc
    _ ≤ ‖c‖+‖s*discrepancyTail (seriesDiscrepancy f c) 1 s‖ := norm_add_le _ _
    _ ≤ ‖c‖+‖s‖*(D/s.re) := by rw [norm_mul]; gcongr
    _ = _ := by ring
lemma closedBall_two_re_norm {s : ℂ} (hs : s ∈ Metric.closedBall 2 (7/4:ℝ)) :
    (1/4:ℝ) ≤ s.re ∧ ‖s‖ ≤ 4 := by
  have hd := Metric.mem_closedBall.mp hs
  have hr := Complex.re_le_norm ((2:ℂ)-s)
  rw [Complex.sub_re,←dist_eq_norm,dist_comm] at hr
  have hn : ‖s‖ ≤ dist s 2+‖(2:ℂ)‖ := by simpa [dist_eq_norm] using norm_add_le (s-2) (2:ℂ)
  norm_num at hr hn
  constructor <;> linarith
lemma zetaRegular_norm_le_seventeen {s : ℂ} (hs : s ∈ Metric.closedBall 2 (7/4:ℝ)) :
    ‖zetaRegular s‖ ≤ 17 := by
  obtain ⟨hre,hnorm⟩ := closedBall_two_re_norm hs
  have hp : 0 < s.re := by linarith
  have h := regularSeries_norm_simple zero_le_one (fun _ ht => discrepancy_constant_bound ht.le) hp
  change ‖zetaRegular s‖ ≤ _ at h
  norm_num at h
  have hq : ‖s‖/s.re ≤ 16 := (div_le_iff₀ hp).mpr (by linarith)
  linarith
lemma LFunction_norm_polynomial {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs : s ∈ Metric.closedBall 2 (7/4:ℝ)) :
    ‖χ.LFunction s‖ ≤ 16*((q:ℝ)+1) := by
  obtain ⟨hre,hnorm⟩ := closedBall_two_re_norm hs
  have hp : 0 < s.re := by linarith
  have hb := regularSeries_norm_simple (by positivity : (0:ℝ) ≤ q+1)
    (fun t _ => discrepancy_character_bound hχ t) hp
  rw [regularSeries_character_eq hχ hp] at hb
  simp only [norm_zero,zero_add] at hb
  apply hb.trans
  apply (div_le_iff₀ hp).mpr
  nlinarith [Nat.cast_nonneg (α:=ℝ) q]
noncomputable def regularizedZetaProduct (P : ℂ → ℂ) (s : ℂ) : ℂ :=
  zetaRegular s*P s+dslope P 1 s
lemma regularizedZetaProduct_differentiableOn {P : ℂ → ℂ}
    (hP : DifferentiableOn ℂ P {s : ℂ | 0 < s.re}) :
    DifferentiableOn ℂ (regularizedZetaProduct P) {s : ℂ | 0 < s.re} := by
  have hs : {s : ℂ | 0 < s.re} ∈ 𝓝 (1:ℂ) :=
    (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num)
  have hd := (Complex.differentiableOn_dslope hs).mpr hP
  have hz : DifferentiableOn ℂ zetaRegular {s : ℂ | 0 < s.re} :=
    fun s hs => (zetaRegular_differentiableAt hs).differentiableWithinAt
  exact (hz.mul hP).add hd
lemma regularizedZetaProduct_eq {P : ℂ → ℂ} {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    regularizedZetaProduct P s = riemannZeta s*P s-P 1/(s-1) := by
  rw [regularizedZetaProduct,zetaRegular_eq hs hs1,dslope_of_ne P hs1,slope_def_field]
  ring
lemma regularizedZetaProduct_bound {P : ℂ → ℂ} {B : ℝ}
    (hP : DifferentiableOn ℂ P {s : ℂ | 0 < s.re}) (_hB : 0 ≤ B)
    (hb : ∀ s ∈ Metric.closedBall (2:ℂ) (7/4:ℝ), ‖P s‖ ≤ B) :
    DiffContOnCl ℂ (regularizedZetaProduct P) (Metric.ball 2 (3/2:ℝ)) ∧
      ∀ s ∈ Metric.closedBall (2:ℂ) (3/2:ℝ), ‖regularizedZetaProduct P s‖ ≤ 21*B := by
  have hsRe (s : ℂ) (hs : s ∈ Metric.closedBall 2 (7/4:ℝ)) : 0 < s.re := by
    have := (closedBall_two_re_norm hs).1
    linarith
  have hder (s : ℂ) (hs : s ∈ Metric.closedBall 2 (3/2:ℝ)) : ‖deriv P s‖ ≤ 4*B := by
    have hsub : Metric.closedBall s (1/4:ℝ) ⊆ Metric.closedBall (2:ℂ) (7/4:ℝ) := by
      intro z hz
      have hdist := dist_triangle z s (2:ℂ)
      have hz' := Metric.mem_closedBall.mp hz
      have hs' := Metric.mem_closedBall.mp hs
      apply Metric.mem_closedBall.mpr
      linarith
    have hdiff : DiffContOnCl ℂ P (Metric.ball s (1/4:ℝ)) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ (by norm_num : (1/4:ℝ) ≠ 0)]
      exact hP.mono (fun z hz => hsRe z (hsub hz))
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ) < 1/4)
      hdiff (fun z hz => hb z (hsub (Metric.sphere_subset_closedBall hz)))
    convert h using 1; ring
  have hone : (1:ℂ) ∈ Metric.closedBall (2:ℂ) (3/2:ℝ) := by
    norm_num [Metric.mem_closedBall,dist_eq_norm]
  have hdslope (s : ℂ) (hs : s ∈ Metric.closedBall 2 (3/2:ℝ)) : ‖dslope P 1 s‖ ≤ 4*B := by
    by_cases hs1 : s = 1
    · subst s
      simpa only [dslope_same] using hder 1 hone
    · rw [dslope_of_ne P hs1,slope_def_field,norm_div]
      have hd := (convex_closedBall (2:ℂ) (3/2:ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun z hz => (hP z (hsRe z (Metric.closedBall_subset_closedBall (by norm_num) hz))).differentiableAt
          ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds
            (hsRe z (Metric.closedBall_subset_closedBall (by norm_num) hz)))) hder hone hs
      exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs1))).mpr hd
  constructor
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by norm_num : (3/2:ℝ) ≠ 0)]
    exact (regularizedZetaProduct_differentiableOn hP).mono
      (fun z hz => hsRe z (Metric.closedBall_subset_closedBall (by norm_num) hz))
  · intro s hs
    have hs' := Metric.closedBall_subset_closedBall (by norm_num : (3/2:ℝ) ≤ 7/4) hs
    calc
      _ ≤ ‖zetaRegular s*P s‖+‖dslope P 1 s‖ := norm_add_le _ _
      _ ≤ 17*B+4*B := by rw [norm_mul]; gcongr; exact zetaRegular_norm_le_seventeen hs'; exact hb s hs'; exact hdslope s hs
      _ = _ := by ring
open Complex Finset ArithmeticFunction
open scoped ComplexOrder
def PrimePowerEq (p : ℕ) (f g : ArithmeticFunction ℂ) : Prop :=
  ∀ k : ℕ, f (p^k) = g (p^k)
lemma PrimePowerEq.refl (p : ℕ) (f : ArithmeticFunction ℂ) : PrimePowerEq p f f := fun _ => rfl
lemma PrimePowerEq.mul {p : ℕ} (hp : p.Prime) {f f' g g' : ArithmeticFunction ℂ}
    (hf : PrimePowerEq p f f') (hg : PrimePowerEq p g g') : PrimePowerEq p (f*g) (f'*g') := by
  intro k
  simp only [ArithmeticFunction.mul_apply]
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨i,hi,hxi⟩ := (Nat.dvd_prime_pow hp).mp (Nat.mem_divisors.mp
    (Nat.fst_mem_divisors_of_mem_antidiagonal hx)).1
  obtain ⟨j,hj,hxj⟩ := (Nat.dvd_prime_pow hp).mp (Nat.mem_divisors.mp
    (Nat.snd_mem_divisors_of_mem_antidiagonal hx)).1
  rw [hxi,hxj,hf,hg]
lemma primePower_zeta {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (ArithmeticFunction.zeta : ArithmeticFunction ℂ) (p^k) = 1 := by
  simp [hp.ne_zero]
lemma primePower_one {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (1 : ArithmeticFunction ℂ) (p^k) = (0:ℂ)^k := by
  cases k with
  | zero => simp
  | succ k =>
    have hn : p^(k+1) ≠ 1 := by
      have h : 1 < p^(k+1) := one_lt_pow₀ hp.one_lt (by omega)
      omega
    simp [hp.ne_one]
lemma primePower_character {q p : ℕ} (χ : DirichletCharacter ℂ q) (hp : p.Prime) (k : ℕ) :
    toArithmeticFunction (χ ·) (p^k) = χ (p : ZMod q)^k := by
  simp [toArithmeticFunction,hp.ne_zero]
lemma arithmetic_convolution_nonneg {f g : ArithmeticFunction ℂ}
    (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) (n : ℕ) : 0 ≤ (f*g) n := by
  rw [ArithmeticFunction.mul_apply]
  exact Finset.sum_nonneg (fun x _ => mul_nonneg (hf x.1) (hg x.2))
noncomputable def biquadraticCoefficients {q r : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) : ArithmeticFunction ℂ :=
  ArithmeticFunction.zeta * toArithmeticFunction (χ ·) * toArithmeticFunction (ψ ·) *
    (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))
lemma biquadraticCoefficients_multiplicative {q r : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) :
    (biquadraticCoefficients χ ψ).IsMultiplicative := by
  exact ((isMultiplicative_zeta.natCast.mul (DirichletCharacter.isMultiplicative_toArithmeticFunction χ)).mul
    (DirichletCharacter.isMultiplicative_toArithmeticFunction ψ)).mul
    ((DirichletCharacter.isMultiplicative_toArithmeticFunction χ).pmul (DirichletCharacter.isMultiplicative_toArithmeticFunction ψ))
lemma biquadraticCoefficients_comm {q r : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) :
    biquadraticCoefficients χ ψ = biquadraticCoefficients ψ χ := by
  unfold biquadraticCoefficients
  rw [ArithmeticFunction.pmul_comm]
  ring
lemma biquadratic_prime_zero {q r p : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (hp : p.Prime)
    (hχ : χ (p : ZMod q) = 0) :
    PrimePowerEq p (biquadraticCoefficients χ ψ) ψ.zetaMul := by
  have hf : PrimePowerEq p (toArithmeticFunction (χ ·)) 1 := by
    intro k
    rw [primePower_character χ hp, hχ,primePower_one hp]
  have hh : PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))) 1 := by
    intro k
    rw [ArithmeticFunction.pmul_apply,primePower_character χ hp,primePower_character ψ hp,
      hχ,←mul_pow,zero_mul,primePower_one hp]
  have h := ((PrimePowerEq.refl p (ArithmeticFunction.zeta : ArithmeticFunction ℂ)).mul hp hf).mul hp
    (PrimePowerEq.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
  simpa only [mul_one,biquadraticCoefficients,DirichletCharacter.zetaMul] using h
lemma biquadratic_prime_one {q r p : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (hp : p.Prime)
    (hχ : χ (p : ZMod q) = 1) :
    PrimePowerEq p (biquadraticCoefficients χ ψ) (ψ.zetaMul*ψ.zetaMul) := by
  have hf : PrimePowerEq p (toArithmeticFunction (χ ·)) ArithmeticFunction.zeta := by
    intro k
    rw [primePower_character χ hp,hχ,one_pow,primePower_zeta hp]
  have hh : PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
      (toArithmeticFunction (ψ ·)) := by
    intro k
    rw [ArithmeticFunction.pmul_apply,primePower_character χ hp,hχ,one_pow,one_mul]
  have h := ((PrimePowerEq.refl p (ArithmeticFunction.zeta : ArithmeticFunction ℂ)).mul hp hf).mul hp
    (PrimePowerEq.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
  have he : (ArithmeticFunction.zeta : ArithmeticFunction ℂ)*ArithmeticFunction.zeta*
      toArithmeticFunction (ψ ·)*toArithmeticFunction (ψ ·) = ψ.zetaMul*ψ.zetaMul := by
    unfold DirichletCharacter.zetaMul
    ring
  simpa only [he,biquadraticCoefficients] using h
lemma biquadratic_prime_neg_one {q r p : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (hp : p.Prime)
    (hχ : χ (p : ZMod q) = -1) (hψ : ψ (p : ZMod r) = -1) :
    PrimePowerEq p (biquadraticCoefficients χ ψ) (χ.zetaMul*χ.zetaMul) := by
  have hg : PrimePowerEq p (toArithmeticFunction (ψ ·)) (toArithmeticFunction (χ ·)) := by
    intro k
    rw [primePower_character ψ hp,primePower_character χ hp,hχ,hψ]
  have hh : PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
      ArithmeticFunction.zeta := by
    intro k
    rw [ArithmeticFunction.pmul_apply,primePower_character χ hp,primePower_character ψ hp,
      hχ,hψ,←mul_pow,neg_mul_neg,one_mul,one_pow,primePower_zeta hp]
  have h := ((PrimePowerEq.refl p (ArithmeticFunction.zeta : ArithmeticFunction ℂ)).mul hp
    (PrimePowerEq.refl p (toArithmeticFunction (χ ·)))).mul hp hg |>.mul hp hh
  have he : (ArithmeticFunction.zeta : ArithmeticFunction ℂ)*toArithmeticFunction (χ ·)*
      toArithmeticFunction (χ ·)*ArithmeticFunction.zeta = χ.zetaMul*χ.zetaMul := by
    unfold DirichletCharacter.zetaMul
    ring
  simpa only [he,biquadraticCoefficients] using h
lemma biquadraticCoefficients_nonneg {q r : ℕ} {χ : DirichletCharacter ℂ q}
    {ψ : DirichletCharacter ℂ r} (hχ : χ^2=1) (hψ : ψ^2=1) (n : ℕ) :
    0 ≤ biquadraticCoefficients χ ψ n := by
  have hp (p : ℕ) (hp : p.Prime) (k : ℕ) : 0 ≤ biquadraticCoefficients χ ψ (p^k) := by
    rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ (p:ZMod q) with h0|h1|hm
    · rw [biquadratic_prime_zero χ ψ hp h0 k]
      exact DirichletCharacter.zetaMul_nonneg hψ _
    · rw [biquadratic_prime_one χ ψ hp h1 k]
      exact arithmetic_convolution_nonneg (DirichletCharacter.zetaMul_nonneg hψ)
        (DirichletCharacter.zetaMul_nonneg hψ) _
    · rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hψ (p:ZMod r) with h0|h1|hm'
      · rw [biquadraticCoefficients_comm χ ψ,biquadratic_prime_zero ψ χ hp h0 k]
        exact DirichletCharacter.zetaMul_nonneg hχ _
      · rw [biquadraticCoefficients_comm χ ψ,biquadratic_prime_one ψ χ hp h1 k]
        exact arithmetic_convolution_nonneg (DirichletCharacter.zetaMul_nonneg hχ)
          (DirichletCharacter.zetaMul_nonneg hχ) _
      · rw [biquadratic_prime_neg_one χ ψ hp hm hm' k]
        exact arithmetic_convolution_nonneg (DirichletCharacter.zetaMul_nonneg hχ)
          (DirichletCharacter.zetaMul_nonneg hχ) _
  rcases eq_or_ne n 0 with rfl|hn
  · simp
  · simpa only [(biquadraticCoefficients_multiplicative χ ψ).multiplicative_factorization _ hn,
      Finsupp.prod, Nat.support_factorization] using
      Finset.prod_nonneg (fun p hp' => hp p (Nat.prime_of_mem_primeFactors hp') _)
end LargePrimeGaps
end OAI
-- SiegelBounds
namespace OAI
namespace LargePrimeGaps
section
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
lemma quadratic_character_im {q : ℕ} {χ : DirichletCharacter ℂ q} (hχ : χ^2=1)
    (a : ZMod q) : (χ a).im = 0 := by
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ a with h|h|h <;> simp [h]
lemma regularSeries_im_zero {f : ℕ → ℂ} {c : ℂ} {D : ℝ}
    (hf : ∀ n, (f n).im=0) (hc : c.im=0) (hD : 0 ≤ D)
    (hb : ∀ t, 1<t → ‖seriesDiscrepancy f c t‖ ≤ D) {x : ℝ} (hx : 0<x) :
    (regularSeries f c x).im=0 := by
  have hi := discrepancyTail_integrable zero_lt_one hD (measurable_seriesDiscrepancy f c) hb
    (show 0<(x:ℂ).re from hx)
  have he : (discrepancyTail (seriesDiscrepancy f c) 1 x).im=0 := by
    unfold discrepancyTail
    change RCLike.im (∫ t in Ioi (1:ℝ), seriesDiscrepancy f c t*(t:ℂ)^(-((x:ℂ)+1)))=0
    rw [←integral_im hi]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp : ((t:ℂ)^(-((x:ℂ)+1))).im=0 := by
      rw [show -((x:ℂ)+1)= (-(x+1):ℝ) by push_cast; rfl,
        ←Complex.ofReal_cpow (by exact (zero_lt_one.trans ht).le : 0≤t)]
      rfl
    change (seriesDiscrepancy f c t * (t:ℂ)^(-((x:ℂ)+1))).im=0
    rw [Complex.mul_im,hp,mul_zero,zero_add]
    have hz : (seriesDiscrepancy f c t).im=0 := by simp [seriesDiscrepancy,Complex.mul_im,hc,hf]
    rw [hz,zero_mul]
  simp [regularSeries,Complex.mul_im,hc,he]
lemma quadratic_LFunction_im {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) (hχ2 : χ^2=1) {x : ℝ} (hx : 0<x) : (χ.LFunction x).im=0 := by
  rw [←regularSeries_character_eq hχ hx]
  apply regularSeries_im_zero _ (by simp) (by positivity : (0:ℝ)≤q+1)
    (fun t _ => discrepancy_character_bound hχ t) hx
  intro n
  simp only [positiveCoefficients]
  split_ifs <;> simp [quadratic_character_im hχ2]
lemma LSeries_character_summable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) :
    LSeriesSummable (toArithmeticFunction (fun n : ℕ => χ (n : ZMod q))) s := by
  apply (LSeriesSummable_congr _ (fun h => (χ.apply_eq_toArithmeticFunction_apply h).symm)).mpr
  exact ZMod.LSeriesSummable_of_one_lt_re χ hs
lemma LSeries_character_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) :
    LSeries (toArithmeticFunction (fun n : ℕ => χ (n : ZMod q))) s = χ.LFunction s := by
  rw [χ.LFunction_eq_LSeries hs]
  exact (LSeries_congr χ.apply_eq_toArithmeticFunction_apply s).symm
lemma LSeries_zeta_complex_eq {s : ℂ} (hs : 1<s.re) :
    LSeries (ArithmeticFunction.zeta : ArithmeticFunction ℂ) s=riemannZeta s := by
  rw [←LSeries_one_eq_riemannZeta hs]
  apply LSeries_congr
  intro n hn
  simp [hn]
lemma LSeries_zetaMul_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) : LSeries χ.zetaMul s=riemannZeta s*χ.LFunction s := by
  have hz : LSeriesSummable (ArithmeticFunction.zeta : ArithmeticFunction ℂ) s := by
    apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
    intro n hn
    simp [hn]
  rw [DirichletCharacter.zetaMul,ArithmeticFunction.LSeries_mul' hz
    (LSeries_character_summable χ hs),LSeries_character_eq χ hs,LSeries_zeta_complex_eq hs]
open scoped ComplexOrder in
lemma quadratic_LFunction_re_pos_of_one_lt {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ2 : χ^2=1) {x : ℝ} (hx : 1<x) :
    0<(χ.LFunction x).re := by
  have hp := LSeries.positive (DirichletCharacter.zetaMul_nonneg hχ2)
    (χ.isMultiplicative_zetaMul.map_one ▸ zero_lt_one)
    (lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (fun s hs => χ.LSeriesSummable_zetaMul hs)) (show (1:EReal)<x by exact_mod_cast hx))
  rw [LSeries_zetaMul_eq χ hx] at hp
  have hr := (Complex.pos_iff.mp hp).1
  rw [Complex.mul_re,riemannZeta_im_eq_zero_of_one_lt hx,zero_mul,sub_zero] at hr
  exact (mul_pos_iff.mp hr).resolve_right (fun h => (riemannZeta_re_pos_of_one_lt hx).not_ge h.1.le) |>.2
lemma quadratic_LFunction_re_pos_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) (hχ2 : χ^2=1) : 0<(χ.LFunction 1).re := by
  have hc : Continuous (fun x : ℝ => (χ.LFunction x).re) :=
    Complex.continuous_re.comp ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp
      Complex.continuous_ofReal)
  have hn : 0≤(χ.LFunction 1).re := by
    apply ge_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto (fun x : ℝ => (χ.LFunction x).re) (𝓝[>] 1) (𝓝 ((χ.LFunction 1).re)))
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (quadratic_LFunction_re_pos_of_one_lt hχ2 hx).le
  refine lt_of_le_of_ne hn ?_
  intro he
  apply DirichletCharacter.LFunction_apply_one_ne_zero hχ
  apply Complex.ext
  · simpa using he.symm
  · simpa using quadratic_LFunction_im hχ hχ2 (x:=1) zero_lt_one
lemma quadratic_LFunction_re_pos_of_no_root {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ≠1) (hχ2 : χ^2=1)
    {β : ℝ} (hβ : 0<β) (hβ1 : β≤1)
    (hz : ∀ x ∈ Set.Icc β 1, χ.LFunction x≠0) : 0<(χ.LFunction β).re := by
  by_contra! hn
  have hc : Continuous (fun x : ℝ => (χ.LFunction x).re) :=
    Complex.continuous_re.comp ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp
      Complex.continuous_ofReal)
  obtain ⟨x,hx,hxe⟩ := intermediate_value_Icc hβ1 hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc ((χ.LFunction β).re) ((χ.LFunction 1).re) from
      ⟨hn,(quadratic_LFunction_re_pos_one hχ hχ2).le⟩)
  apply hz x hx
  apply Complex.ext
  · simpa using hxe
  · simpa using quadratic_LFunction_im hχ hχ2 (hβ.trans_le hx.1)
end
section
open Complex Finset ArithmeticFunction
noncomputable def productCharacter {q r : ℕ} (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ r) : DirichletCharacter ℂ (q*r) :=
  χ.changeLevel (dvd_mul_right q r) * ψ.changeLevel (dvd_mul_left r q)
lemma changeLevel_natCast {q m : ℕ} (χ : DirichletCharacter ℂ q) (hqm : q∣m)
    {n : ℕ} (hn : n.Coprime m) :
    χ.changeLevel hqm (n : ZMod m)=χ (n : ZMod q) := by
  have h := χ.changeLevel_eq_cast_of_dvd hqm (ZMod.unitOfCoprime n hn)
  simp only [ZMod.coe_unitOfCoprime] at h
  rw [ZMod.cast_natCast hqm] at h
  exact h
lemma productCharacter_apply {q r n : ℕ} (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ r) : productCharacter χ ψ (n : ZMod (q*r))=
      χ (n : ZMod q)*ψ (n : ZMod r) := by
  by_cases hn : n.Coprime (q*r)
  · simp only [productCharacter,MulChar.mul_apply,changeLevel_natCast _ _ hn]
  · rw [MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])]
    by_cases hq : n.Coprime q
    · have hr : ¬n.Coprime r := fun hr => hn (hq.mul_right hr)
      rw [ψ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),mul_zero]
    · rw [χ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),zero_mul]
lemma productCharacter_quadratic {q r : ℕ} {χ : DirichletCharacter ℂ q}
    {ψ : DirichletCharacter ℂ r} (hχ : χ^2=1) (hψ : ψ^2=1) :
    (productCharacter χ ψ)^2=1 := by
  simp [productCharacter,mul_pow,←map_pow,hχ,hψ]
lemma productCharacter_ne_one_of_levels_ne {q r : ℕ} [NeZero q] [NeZero r]
    {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
    (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive) (hψ2 : ψ^2=1) (hqr : q≠r) :
    productCharacter χ ψ≠1 := by
  intro h
  have h2 : (ψ.changeLevel (dvd_mul_left r q))^2=1 := by rw [←map_pow,hψ2,map_one]
  have he : χ.changeLevel (dvd_mul_right q r) = ψ.changeLevel (dvd_mul_left r q) := by
    calc
      _ = (χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q))*
          ψ.changeLevel (dvd_mul_left r q) := by rw [mul_assoc,←pow_two,h2,mul_one]
      _ = _ := by rw [show χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q)=1 from h,one_mul]
  have hc := congrArg DirichletCharacter.conductor he
  rw [DirichletCharacter.conductor_changeLevel,DirichletCharacter.conductor_changeLevel,
    hχ,hψ] at hc
  exact hqr hc
lemma productCharacter_toArithmeticFunction {q r : ℕ} (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ r) :
    toArithmeticFunction (productCharacter χ ψ ·)=
      (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)) := by
  ext n
  by_cases hn : n=0
  · simp [hn]
  · rw [ArithmeticFunction.pmul_apply]
    simp [toArithmeticFunction,hn,productCharacter_apply]
end
section
open Complex Filter Topology Set MeasureTheory Finset
open scoped ComplexOrder in
lemma zeta_product_residue_lower {P : ℂ → ℂ} {a : ℕ → ℂ} {A B Q β ε : ℝ}
    (hP : DifferentiableOn ℂ P {s : ℂ | 0<s.re})
    (hB : 0≤B) (hb : ∀ s ∈ Metric.closedBall (2:ℂ) (7/4:ℝ), ‖P s‖≤B)
    (hA : 0≤A) (hQ : 2≤Q) (hQA : 12*A≤Q) (hBQ : 21*B≤A*Q^4)
    (hβ : 3/4≤β) (hβ1 : β<1) (hβε : 60*(1-β)≤ε)
    (ha : ∀ n, 0≤a n) (ha1 : 1≤a 1) (haC : LSeries.abscissaOfAbsConv a≤1)
    (haP : ∀ s : ℂ, 1<s.re → LSeries a s=riemannZeta s*P s)
    (hvalue : (riemannZeta β*P β).re≤0) (hreal : (P 1).im=0) :
    ((1-β)/(2*(2-β)))*Q^(-ε)≤(P 1).re := by
  let H := regularizedZetaProduct P
  have hR : P 1=((P 1).re:ℂ) := by apply Complex.ext <;> simp [hreal]
  obtain ⟨hf,hbound⟩ := regularizedZetaProduct_bound hP hB hb
  have he : H =ᶠ[𝓝 (2:ℂ)] fun s => LSeries a s-((P 1).re:ℂ)/(s-1) := by
    filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
      (lt_mem_nhds (by norm_num : (1:ℝ)<(2:ℂ).re))] with s hs
    have hs1 : s≠1 := by intro h; simp [h] at hs
    rw [show H s=regularizedZetaProduct P s from rfl,regularizedZetaProduct_eq (by linarith) hs1,
      ←haP s hs,hR]
    simp only [Complex.ofReal_re]
  have hac : LSeries.abscissaOfAbsConv a<(2:ℝ) := haC.trans_lt (by exact_mod_cast (show (1:ℝ)<2 by norm_num))
  obtain ⟨ha0,han⟩ := signedTaylorCoeff_regular_nonneg ha ha1 hac he
  have hz : 1<2-β := by linarith
  have hz0 : 0<2-β := by linarith
  have hzr : 2-β<(3/2:ℝ) := by linarith
  have hv : (∑' n : ℕ, signedTaylorCoeff H n*(2-β)^n)≤(P 1).re/((2-β)-1) := by
    rw [(signedTaylorCoeff_hasSum hf.differentiableOn (by rwa [abs_of_pos hz0])).tsum_eq]
    have hβ0 : 0<β := by linarith
    have hβne : (β:ℂ)≠1 := by intro h; have := congrArg Complex.re h; simp at this; linarith
    rw [show (2-(2-β):ℝ)=β by ring]
    change (regularizedZetaProduct P β).re≤_
    rw [regularizedZetaProduct_eq hβ0 hβne,Complex.sub_re,hR,
      ←Complex.ofReal_one,←Complex.ofReal_sub,←Complex.ofReal_div,Complex.ofReal_re]
    have hid : (P 1).re/(β-1) = -(P 1).re/((2-β)-1) := by
      rw [show β-1 = -((2-β)-1) by ring,div_neg,neg_div]
    simp only [Complex.ofReal_one,Complex.ofReal_re]
    rw [hid,neg_div,sub_neg_eq_add]
    exact add_le_of_nonpos_left hvalue
  have hn (n : ℕ) : |signedTaylorCoeff H n|≤(A*Q^4)/(3/2)^n := by
    apply (signedTaylorCoeff_norm_bound (by norm_num : (0:ℝ)<3/2) hf
      (fun s hs => (hbound s (Metric.sphere_subset_closedBall hs)).trans hBQ) n)
  have hr := residue_polynomial_lower (ε:=ε) hA hQ hQA hz (by linarith) (by linarith) hn
    (by simpa [signedTaylorCoeff] using ha0) han hv
  convert hr using 1
  congr 2
  ring
lemma zeta_re_neg_near_one {β : ℝ} (hβ : 99/100≤β) (hβ1 : β<1) :
    (riemannZeta β).re<0 := by
  have hβ0 : 0<β := by linarith
  have hβne : (β:ℂ)≠1 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hmem : (β:ℂ) ∈ Metric.closedBall 2 (7/4:ℝ) := by
    rw [Metric.mem_closedBall,dist_eq_norm,←Complex.ofReal_ofNat,←Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_neg (by linarith : β-2<0)]
    linarith
  have hb := (Complex.re_le_norm (zetaRegular β)).trans (zetaRegular_norm_le_seventeen hmem)
  rw [zetaRegular_eq hβ0 hβne,Complex.sub_re,←Complex.ofReal_one,
    ←Complex.ofReal_sub,←Complex.ofReal_div,Complex.ofReal_re] at hb
  have hd : 1/(β-1)≤-100 := (div_le_iff_of_neg (by linarith : β-1<0)).mpr (by linarith)
  linarith
end
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
lemma LSeries_zeta_complex_summable {s : ℂ} (hs : 1<s.re) :
    LSeriesSummable (ArithmeticFunction.zeta : ArithmeticFunction ℂ) s := by
  apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
  intro n hn
  simp [hn]
lemma biquadraticCoefficients_summable {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) {s : ℂ} (hs : 1<s.re) :
    LSeriesSummable (biquadraticCoefficients χ ψ) s := by
  rw [biquadraticCoefficients,←productCharacter_toArithmeticFunction]
  exact ArithmeticFunction.LSeriesSummable_mul
    (ArithmeticFunction.LSeriesSummable_mul
      (ArithmeticFunction.LSeriesSummable_mul (LSeries_zeta_complex_summable hs) (LSeries_character_summable χ hs))
      (LSeries_character_summable ψ hs)) (LSeries_character_summable (productCharacter χ ψ) hs)
lemma LSeries_biquadratic_eq {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) {s : ℂ} (hs : 1<s.re) :
    LSeries (biquadraticCoefficients χ ψ) s=
      riemannZeta s*(χ.LFunction s*ψ.LFunction s*(productCharacter χ ψ).LFunction s) := by
  have hz := LSeries_zeta_complex_summable hs
  have hχ := LSeries_character_summable χ hs
  have hψ := LSeries_character_summable ψ hs
  have hp := LSeries_character_summable (productCharacter χ ψ) hs
  rw [biquadraticCoefficients,←productCharacter_toArithmeticFunction,
    ArithmeticFunction.LSeries_mul' (ArithmeticFunction.LSeriesSummable_mul (ArithmeticFunction.LSeriesSummable_mul hz hχ) hψ) hp,
    ArithmeticFunction.LSeries_mul' (ArithmeticFunction.LSeriesSummable_mul hz hχ) hψ,
    ArithmeticFunction.LSeries_mul' hz hχ,LSeries_zeta_complex_eq hs,
    LSeries_character_eq χ hs,LSeries_character_eq ψ hs,
    LSeries_character_eq (productCharacter χ ψ) hs]
  ring
lemma quadratic_residue_lower_of_no_root {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ≠1) (hχ2 : χ^2=1)
    {β ε : ℝ} (hβ : 99/100≤β) (hβ1 : β<1) (hβε : 60*(1-β)≤ε)
    (hq : (4032:ℝ)≤q+1) (hz : ∀ x ∈ Set.Icc β 1, χ.LFunction x≠0) :
    ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖ := by
  have hQ : (2:ℝ)≤q+1 := by linarith
  have hpow : (q:ℝ)+1≤((q:ℝ)+1)^4 := le_self_pow₀ (by linarith) (by norm_num)
  have hv : (riemannZeta β*χ.LFunction β).re≤0 := by
    rw [Complex.mul_re,quadratic_LFunction_im hχ hχ2 (by linarith),mul_zero,sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (zeta_re_neg_near_one hβ hβ1).le
      (quadratic_LFunction_re_pos_of_no_root hχ hχ2 (by linarith) hβ1.le hz).le
  apply le_trans _ (Complex.re_le_norm _)
  apply zeta_product_residue_lower (a:=χ.zetaMul) (A:=336) (B:=16*((q:ℝ)+1))
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn (by positivity)
    (fun s hs => LFunction_norm_polynomial hχ hs) (by norm_num) hQ
    (by norm_num; exact hq) (by nlinarith) (by linarith) hβ1 hβε
    (DirichletCharacter.zetaMul_nonneg hχ2)
    (by simp only [χ.isMultiplicative_zetaMul.map_one,le_refl])
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun s hs => χ.LSeriesSummable_zetaMul hs))
    (fun s hs => LSeries_zetaMul_eq χ hs) hv
    (by simpa using quadratic_LFunction_im hχ hχ2 (x:=1) zero_lt_one)
lemma biquadratic_norm_bound {q r : ℕ} [NeZero q] [NeZero r]
    {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
    (hχ : χ≠1) (hψ : ψ≠1) (hp : productCharacter χ ψ≠1)
    {s : ℂ} (hs : s ∈ Metric.closedBall 2 (7/4:ℝ)) :
    ‖χ.LFunction s*ψ.LFunction s*(productCharacter χ ψ).LFunction s‖≤
      16^3*((q:ℝ)+1)^2*((r:ℝ)+1)^2 := by
  have hq0 : (0:ℝ)≤q := Nat.cast_nonneg q
  have hr0 : (0:ℝ)≤r := Nat.cast_nonneg r
  have hp' := LFunction_norm_polynomial hp hs
  simp only [Nat.cast_mul] at hp'
  calc
    _ ≤ (16*((q:ℝ)+1))*(16*((r:ℝ)+1))*(16*((q:ℝ)*r+1)) := by
      simp only [norm_mul]
      gcongr
      · exact LFunction_norm_polynomial hχ hs
      · exact LFunction_norm_polynomial hψ hs
    _ ≤ _ := by nlinarith [mul_nonneg hq0 hr0]
lemma biquadratic_residue_lower_of_root {q r : ℕ} [NeZero q] [NeZero r]
    {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
    (hχ : χ≠1) (hχ2 : χ^2=1) (hψ : ψ≠1) (hψ2 : ψ^2=1)
    (hp : productCharacter ψ χ≠1) {β ε : ℝ}
    (hβ : 3/4≤β) (hβ1 : β<1) (hβε : 60*(1-β)≤ε)
    (hq : (12*(21*16^3*((r:ℝ)+1)^2))≤q+1) (hq1 : (2:ℝ)≤q+1)
    (hz : ψ.LFunction β=0) :
    ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤
      ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(productCharacter ψ χ).LFunction 1‖ := by
  let P := fun s => ψ.LFunction s*χ.LFunction s*(productCharacter ψ χ).LFunction s
  have hd : Differentiable ℂ P :=
    ((DirichletCharacter.differentiable_LFunction hψ).mul
      (DirichletCharacter.differentiable_LFunction hχ)).mul
      (DirichletCharacter.differentiable_LFunction hp)
  have hpow : ((q:ℝ)+1)^2≤((q:ℝ)+1)^4 :=
    pow_le_pow_right₀ (by linarith) (by norm_num)
  have hb : ∀ s ∈ Metric.closedBall (2:ℂ) (7/4:ℝ),
      ‖P s‖≤16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2 := fun s hs => biquadratic_norm_bound hψ hχ hp hs
  have hiψ : (ψ.LFunction 1).im=0 := by simpa using quadratic_LFunction_im hψ hψ2 (x:=1) zero_lt_one
  have hiχ : (χ.LFunction 1).im=0 := by simpa using quadratic_LFunction_im hχ hχ2 (x:=1) zero_lt_one
  have hip : ((productCharacter ψ χ).LFunction 1).im=0 := by
    simpa using quadratic_LFunction_im hp (productCharacter_quadratic hψ2 hχ2) (x:=1) zero_lt_one
  have hreal : (P 1).im=0 := by simp [P,Complex.mul_im,hiψ,hiχ,hip]
  have hR := zeta_product_residue_lower (P:=P) (a:=biquadraticCoefficients ψ χ)
    (A:=21*16^3*((r:ℝ)+1)^2) (B:=16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2)
    hd.differentiableOn (by positivity) hb (by positivity) hq1 hq
    (by nlinarith [mul_le_mul_of_nonneg_left hpow (by positivity : (0:ℝ)≤21*16^3*((r:ℝ)+1)^2)])
    hβ hβ1 hβε (biquadraticCoefficients_nonneg hψ2 hχ2)
    (by simp only [(biquadraticCoefficients_multiplicative ψ χ).map_one,le_refl])
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (fun s hs => biquadraticCoefficients_summable ψ χ hs))
    (fun s hs => LSeries_biquadratic_eq ψ χ hs) (by simp [P,hz]) hreal
  have := hR.trans (Complex.re_le_norm (P 1))
  simpa only [P,norm_mul] using this
lemma quadratic_siegel_eventual {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c Q₀ : ℝ, 0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → χ^2=1 → Q₀≤(q:ℝ)+1 → c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖ := by
  classical
  let β₀ : ℝ := 1-ε/240
  have hβ₀ : 99/100≤β₀ := by dsimp [β₀]; linarith
  have hβ₀1 : β₀<1 := by dsimp [β₀]; linarith
  by_cases hex : ∃ r : ℕ, ∃ ψ : DirichletCharacter ℂ (r+1),
      ψ.IsPrimitive ∧ ψ≠1 ∧ ψ^2=1 ∧ ∃ β ∈ Set.Icc β₀ 1, ψ.LFunction β=0
  · obtain ⟨r,ψ,hψprim,hψ,hψ2,β,hβI,hzero⟩ := hex
    have hβ1 : β<1 := lt_of_le_of_ne hβI.2 (by
      intro he
      apply DirichletCharacter.LFunction_apply_one_ne_zero hψ
      simpa [he] using hzero)
    have hβ : 99/100≤β := hβ₀.trans hβI.1
    have hβε : 60*(1-β)≤ε/2 := by dsimp [β₀] at hβI; linarith [hβI.1]
    obtain ⟨K,hK,hgrowth⟩ := LFunction_norm_small_power (by linarith : 0<ε/4)
      (by linarith : ε/4≤1/2)
    let D : ℝ := 3*((r:ℝ)+3)
    let U : ℝ := ‖ψ.LFunction 1‖*K*D^(ε/2)
    have hD : 0<D := by dsimp [D]; positivity
    have hU : 0<U := by
      exact mul_pos (mul_pos (norm_pos_iff.mpr (DirichletCharacter.LFunction_apply_one_ne_zero hψ)) hK)
        (Real.rpow_pos_of_pos hD _)
    let c : ℝ := (1-β)/(2*(2-β))/U
    have hc : 0<c := div_pos (div_pos (by linarith) (by linarith)) hU
    refine ⟨c,max (12*(21*16^3*(((r+1:ℕ):ℝ)+1)^2)) ((r:ℝ)+3),hc,?_⟩
    intro q _ χ hχprim hχ hχ2 hq
    have hq1 : (2:ℝ)≤q+1 := by have := (le_max_right _ _).trans hq; have : (0:ℝ)≤r := Nat.cast_nonneg r; linarith
    have hqr : r+1≠q := by
      have hr := (le_max_right _ _).trans hq
      intro he
      rw [←he] at hr
      push_cast at hr
      linarith
    have hp : productCharacter ψ χ≠1 :=
      productCharacter_ne_one_of_levels_ne hψprim hχprim hχ2 hqr
    have hl := biquadratic_residue_lower_of_root hχ hχ2 hψ hψ2 hp
      (by linarith) hβ1 hβε ((le_max_left _ _).trans hq) hq1 hzero
    have hb := hgrowth ((r+1)*q) (productCharacter ψ χ) hp 1 (by simp; linarith)
    have hQ0 : 0<(q:ℝ)+1 := by positivity
    have he : 2*(ε/4)=ε/2 := by ring
    rw [he] at hb
    have hbase : (((r+1)*q:ℕ):ℝ)+2≤((r:ℝ)+3)*((q:ℝ)+1) := by push_cast; nlinarith [Nat.cast_nonneg (α:=ℝ) q,Nat.cast_nonneg (α:=ℝ) r]
    have hb' : ‖(productCharacter ψ χ).LFunction 1‖≤K*D^(ε/2)*((q:ℝ)+1)^(ε/2) := by
      apply hb.trans
      simp only [norm_one]
      calc
        K*(((((r+1)*q:ℕ):ℝ)+2)*(1+2))^(ε/2) ≤ K*(D*((q:ℝ)+1))^(ε/2) := by
          apply mul_le_mul_of_nonneg_left _ hK.le
          apply Real.rpow_le_rpow (by positivity) _ (by linarith)
          dsimp [D]
          nlinarith
        _ = _ := by rw [Real.mul_rpow hD.le hQ0.le]; ring
    have hupper : ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(productCharacter ψ χ).LFunction 1‖≤
        U*((q:ℝ)+1)^(ε/2)*‖χ.LFunction 1‖ := by
      calc
        _ ≤ ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*(K*D^(ε/2)*((q:ℝ)+1)^(ε/2)) := by gcongr
        _ = _ := by dsimp [U]; ring
    have hlow := hl.trans hupper
    have hQp : 0<((q:ℝ)+1)^(ε/2) := Real.rpow_pos_of_pos hQ0 _
    have hexp : ((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)=((q:ℝ)+1)^(-(ε/2)) := by
      rw [←Real.rpow_add hQ0]; congr 1; ring
    have hfinal : U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)) ≤
        U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)) := by
      calc
        U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)) =
            ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-(ε/2)) := by
          rw [mul_assoc c,hexp]
          dsimp [c]
          field_simp
        _ ≤ U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)) := by simpa only [mul_assoc,mul_left_comm,mul_comm] using hlow
    exact (mul_le_mul_iff_left₀ hQp).mp ((mul_le_mul_iff_right₀ hU).mp hfinal)
  · refine ⟨(1-β₀)/(2*(2-β₀)),4032,div_pos (by linarith) (by linarith),?_⟩
    intro q hq χ hχprim hχ hχ2 hqbig
    apply quadratic_residue_lower_of_no_root hχ hχ2 hβ₀ hβ₀1
      (by dsimp [β₀]; linarith) hqbig
    intro x hx hz
    apply hex
    cases q with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ q => exact ⟨q,χ,hχprim,hχ,hχ2,x,hx,hz⟩
lemma finite_positive_lower {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i∈S,0<f i) : ∃ c : ℝ, 0<c ∧ ∀ i∈S,c≤f i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert a S ha ih =>
    obtain ⟨c,hc,hcb⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine ⟨min c (f a),lt_min hc (hf a (Finset.mem_insert_self _ _)),?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hcb i hi)
lemma LFunction_one_finite_lower (N : ℕ) :
    ∃ c : ℝ, 0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      q≤N → χ≠1 → c≤‖χ.LFunction 1‖ := by
  classical
  induction N with
  | zero => exact ⟨1,zero_lt_one,fun q _ χ hq _ => (NeZero.ne q (Nat.eq_zero_of_le_zero hq)).elim⟩
  | succ N ih =>
    obtain ⟨c,hc,hcb⟩ := ih
    obtain ⟨d,hd,hdb⟩ := finite_positive_lower
      ((Finset.univ : Finset (DirichletCharacter ℂ (N+1))).filter (·≠1))
      (fun χ => ‖χ.LFunction 1‖) (fun χ hχ =>
        norm_pos_iff.mpr (DirichletCharacter.LFunction_apply_one_ne_zero (Finset.mem_filter.mp hχ).2))
    refine ⟨min c d,lt_min hc hd,?_⟩
    intro q _ χ hq hχ
    rcases Nat.le_succ_iff_eq_or_le.mp hq with rfl|hq
    · exact (min_le_right _ _).trans (hdb χ (by simp [hχ]))
    · exact (min_le_left _ _).trans (hcb q χ hq hχ)
theorem quadratic_siegel {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c : ℝ, 0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → χ^2=1 → c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖ := by
  obtain ⟨c,Q₀,hc,hcb⟩ := quadratic_siegel_eventual hε hε1
  obtain ⟨d,hd,hdb⟩ := LFunction_one_finite_lower ⌈Q₀⌉₊
  refine ⟨min c d,lt_min hc hd,?_⟩
  intro q _ χ hχp hχ hχ2
  by_cases hq : Q₀≤(q:ℝ)+1
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (by positivity) _)).trans
      (hcb q χ hχp hχ hχ2 hq)
  · have hqn : q≤⌈Q₀⌉₊ := by
      have := Nat.le_ceil Q₀
      have : (q:ℝ)≤(⌈Q₀⌉₊:ℝ) := by linarith
      exact_mod_cast this
    have hp : ((q:ℝ)+1)^(-ε)≤1 := Real.rpow_le_one_of_one_le_of_nonpos (by have := Nat.cast_nonneg (α:=ℝ) q; linarith) (by linarith)
    exact (mul_le_of_le_one_right (le_of_lt (lt_min hc hd)) hp).trans
      ((min_le_right _ _).trans (hdb q χ hqn hχ))
end LargePrimeGaps
end OAI
-- ZeroFreeBounds
namespace OAI
namespace LargePrimeGaps
section
open Complex Filter Topology Set MeasureTheory Finset
lemma periodic_sum_norm_le_mul {f : ℕ → ℂ} {q : ℕ} {D : ℝ} (hq : 0<q) (hD : 0≤D)
    (hp : ∀ n,f (q+n)=f n) (hz : ∑ n∈range q,f n=0)
    (hb : ∀ n,‖f n‖≤D) (N : ℕ) : ‖∑ n∈range N,f n‖≤q*D := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hN : N<q
    · calc
        _ ≤ ∑ n∈range N,‖f n‖ := norm_sum_le _ _
        _ ≤ ∑ _n∈range N,D := sum_le_sum (fun n _ => hb n)
        _ = N*D := by simp
        _ ≤ q*D := mul_le_mul_of_nonneg_right (by exact_mod_cast hN.le) hD
    · have he : q+(N-q)=N := Nat.add_sub_of_le (not_lt.mp hN)
      rw [←he,sum_range_add,hz,zero_add]
      simp_rw [hp]
      exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)
noncomputable def characterMean {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  (∑ n∈range q,χ (n : ZMod q))/(q:ℂ)
lemma characterMean_norm_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ‖characterMean χ‖≤1 := by
  rw [characterMean,norm_div,Complex.norm_natCast]
  apply (div_le_one (by exact_mod_cast NeZero.pos q : (0:ℝ)<q)).mpr
  calc
    _ ≤ ∑ n∈range q,‖χ (n : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ _n∈range q,(1:ℝ) := sum_le_sum (fun n _ => χ.norm_le_one _)
    _ = q := by simp
lemma characterMean_eq_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ≠1) :
    characterMean χ=0 := by simp [characterMean,char_sum_range_zero hχ]
lemma discrepancy_characterMean_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {t : ℝ} (ht : 1≤t) :
    ‖seriesDiscrepancy (positiveCoefficients (fun n => χ (n : ZMod q))) (characterMean χ) t‖≤2*q+3 := by
  let c := characterMean χ
  have hc : ‖c‖≤1 := characterMean_norm_le χ
  have hb (n : ℕ) : ‖χ (n : ZMod q)-c‖≤2 := (norm_sub_le _ _).trans (by linarith [χ.norm_le_one (n : ZMod q)])
  have hz : ∑ n∈range q,(χ (n : ZMod q)-c)=0 := by
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    dsimp [c,characterMean]
    have hq : (q:ℂ)≠0 := by exact_mod_cast NeZero.ne q
    field_simp
    ring
  have hr := periodic_sum_norm_le_mul (NeZero.pos q) (by norm_num : (0:ℝ)≤2)
    (f:=fun n => χ (n : ZMod q)-c) (by intro n; simp) hz hb (⌊t⌋₊+1)
  have he : ∑ n∈range (⌊t⌋₊+1),(χ (n : ZMod q)-c) =
      χ (0 : ZMod q)-c+ ∑ n∈Icc 1 ⌊t⌋₊,(χ (n : ZMod q)-c) := by
    rw [Nat.range_succ_eq_Icc_zero,←Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le ⌊t⌋₊)]
    simp
    ring
  have ht0 : 0≤t := by linarith
  have hfloor : ‖(⌊t⌋₊:ℂ)-(t:ℂ)‖≤1 := by
    rw [←Complex.ofReal_natCast,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le ht0))]
    have := Nat.lt_floor_add_one t
    linarith
  have heq : seriesDiscrepancy (positiveCoefficients (fun n => χ (n : ZMod q))) c t =
      (∑ n∈range (⌊t⌋₊+1),(χ (n : ZMod q)-c))-(χ 0-c)+c*((⌊t⌋₊:ℂ)-(t:ℂ)) := by
    rw [he]
    simp only [seriesDiscrepancy,sum_positiveCoefficients,sum_sub_distrib,sum_const,Nat.card_Icc,
      Nat.add_sub_cancel,nsmul_eq_mul]
    ring
  rw [heq]
  calc
    _ ≤ ‖∑ n∈range (⌊t⌋₊+1),(χ (n : ZMod q)-c)‖+‖χ 0-c‖+‖c*((⌊t⌋₊:ℂ)-(t:ℂ))‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (q:ℝ)*2+2+1 := by
      gcongr
      · simpa using hb 0
      · rw [norm_mul]; exact (mul_le_mul hc hfloor (norm_nonneg _) zero_le_one).trans_eq (by ring)
    _ = _ := by ring
lemma LFunction_regularSeries_characterMean {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) :
    χ.LFunction s = regularSeries (positiveCoefficients (fun n => χ (n : ZMod q))) (characterMean χ) s+
      characterMean χ/(s-1) := by
  rw [regularSeries_eq_LSeries_sub (positiveCoefficients_norm_le (fun n => χ.norm_le_one _))
    (by positivity : (0:ℝ)≤2*q+3) (fun t ht => discrepancy_characterMean_bound χ ht.le) hs,
    sub_add_cancel,LSeries_positiveCoefficients,←χ.LFunction_eq_LSeries hs]
lemma LFunction_deriv_norm_small_power {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1/2) :
    ∃ K : ℝ,0<K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),χ≠1 →
      ∀ s : ℂ,1-ε/2 ≤ s.re → ‖deriv χ.LFunction s‖≤K*((q+2)*(‖s‖+2))^(2*ε) := by
  obtain ⟨K,hK,h⟩ := regularSeries_deriv_norm_small_power hε hε1
  refine ⟨K,hK,?_⟩
  intro q _ χ hχ s hs
  have he : regularSeries (positiveCoefficients (fun n => χ (n : ZMod q))) 0 =ᶠ[𝓝 s] χ.LFunction := by
    filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds (by linarith : 0<s.re))] with z hz
    exact regularSeries_character_eq hχ hz
  rw [←he.deriv_eq]
  have hb := h _ 0 (q+1) (positiveCoefficients_zero _) (positiveCoefficients_norm_le (fun n => χ.norm_le_one _))
    (by simp) (by positivity) (fun t _ => discrepancy_character_bound hχ t) s hs
  convert hb using 1
  congr 3
  ring
noncomputable def characterRegular {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ → ℂ :=
  regularSeries (positiveCoefficients (fun n => χ (n : ZMod q))) (characterMean χ)
lemma character_line_bounds {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1/2) :
    ∃ K : ℝ,1≤K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ),
      (∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
        ‖characterRegular χ s‖≤K*((q+2)*(|t|+2))^(2*ε)) ∧
      (χ≠1 → ∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
        ‖deriv χ.LFunction s‖≤K*((q+2)*(|t|+2))^(2*ε)) := by
  obtain ⟨K₀,hK₀,h₀⟩ := regularSeries_norm_small_power hε hε1
  obtain ⟨K₁,hK₁,h₁⟩ := LFunction_deriv_norm_small_power hε hε1
  let K := 1+K₀*8^(2*ε)+K₁*4^(2*ε)
  have hp₀ : 0≤K₀*8^(2*ε) := by positivity
  have hp₁ : 0≤K₁*4^(2*ε) := by positivity
  have hK : 1≤K := by dsimp [K]; linarith
  refine ⟨K,hK,?_⟩
  intro q _ χ t
  have hq : (0:ℝ)≤q := Nat.cast_nonneg q
  have ht : 0≤|t| := abs_nonneg t
  have hp : 0≤((q:ℝ)+2)*(|t|+2) := by positivity
  have he : 0≤2*ε := by positivity
  constructor
  · intro s hs hn
    have hb := h₀ _ (characterMean χ) (2*q+3) (positiveCoefficients_zero _)
      (positiveCoefficients_norm_le (fun n => χ.norm_le_one _)) (characterMean_norm_le χ)
      (by positivity) (fun t ht => discrepancy_characterMean_bound χ ht) s (by linarith)
    change ‖characterRegular χ s‖≤_ at hb
    have hb' : (2*q+3+1)*(‖s‖+2)≤8*(((q:ℝ)+2)*(|t|+2)) := by
      nlinarith [mul_nonneg (show (0:ℝ)≤2*q+4 by positivity) (sub_nonneg.mpr hn)]
    calc
      _ ≤ K₀*((2*q+3+1)*(‖s‖+2))^(2*ε) := hb
      _ ≤ K₀*(8*(((q:ℝ)+2)*(|t|+2)))^(2*ε) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hb' he) hK₀.le
      _ = (K₀*8^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε) := by rw [Real.mul_rpow (by norm_num) hp]; ring
      _ ≤ _ := by gcongr; dsimp [K]; linarith
  · intro hχ s hs hn
    have hb := h₁ q χ hχ s (by linarith)
    have hb' : (q+2)*(‖s‖+2)≤4*(((q:ℝ)+2)*(|t|+2)) := by
      nlinarith [mul_nonneg (show (0:ℝ)≤q+2 by positivity) (sub_nonneg.mpr hn)]
    calc
      _ ≤ K₁*((q+2)*(‖s‖+2))^(2*ε) := hb
      _ ≤ K₁*(4*(((q:ℝ)+2)*(|t|+2)))^(2*ε) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hb' he) hK₁.le
      _ = (K₁*4^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε) := by rw [Real.mul_rpow (by norm_num) hp]; ring
      _ ≤ _ := by gcongr; dsimp [K]; linarith
lemma line_growth_lipschitz {f : ℂ → ℂ} {t D : ℝ} (hf : Differentiable ℂ f)
    (hb : ∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv f s‖≤D)
    {z w : ℂ} (hz : 1 ≤ z.re) (hw : 1 ≤ w.re)
    (hzn : ‖z‖+2≤4*(|t|+2)) (hwn : ‖w‖+2≤4*(|t|+2)) :
    ‖f z-f w‖≤D*‖z-w‖ := by
  let S := {s : ℂ | 1 ≤ s.re} ∩ Metric.closedBall 0 (4*(|t|+2)-2)
  have hS : Convex ℝ S := (convex_halfSpace_re_ge 1).inter (convex_closedBall 0 _)
  apply Convex.norm_image_sub_le_of_norm_deriv_le (s:=S) (fun z _ => hf z) ?_ hS
      ⟨hw,by simp [Metric.mem_closedBall,dist_zero_right]; linarith⟩
      ⟨hz,by simp [Metric.mem_closedBall,dist_zero_right]; linarith⟩
  intro s hs
  exact hb s hs.1 (by have := hs.2; simp only [Metric.mem_closedBall,dist_zero_right] at this; linarith)
end
lemma three_four_one_lower {a D E : ℝ} (ha : 0≤a) (hD : 1≤D) (hE : 1≤E)
    (h : ∀ δ : ℝ,0<δ → δ≤1 → 1≤(2*D/δ)^3*(a+D*δ)^4*E) :
    1/(256*D^6*E)≤a := by
  have hD0 : 0<D := by linarith
  have hE0 : 0<E := by linarith
  let δ := 1/(256*D^7*E)
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hδ1 : δ≤1 := by
    have hp : (1:ℝ)≤D^7 := one_le_pow₀ hD
    have hp' : (1:ℝ)≤D^7*E := one_le_mul_of_one_le_of_one_le hp hE
    dsimp [δ]
    apply (div_le_one (by positivity)).mpr
    linarith
  have he : 1/(256*D^6*E)=D*δ := by dsimp [δ]; field_simp
  rw [he]
  by_contra! han
  have hb : a+D*δ≤2*D*δ := by linarith
  have hh := h δ hδ hδ1
  have hu : (2*D/δ)^3*(a+D*δ)^4*E≤(2*D/δ)^3*(2*D*δ)^4*E := by gcongr
  have hv : (2*D/δ)^3*(2*D*δ)^4*E=1/2 := by dsimp [δ]; field_simp; norm_num
  rw [hv] at hu
  linarith
open Complex Filter Topology Finset
lemma line_sample_norm {δ t u : ℝ} (hδ : 0≤δ) (hδ1 : δ≤1) (hu : |u|≤2*|t|) :
    ‖(1:ℂ)+δ+I*u‖+2≤4*(|t|+2) := by
  have h := Complex.norm_le_abs_re_add_abs_im ((1:ℂ)+δ+I*u)
  simp only [Complex.add_re,Complex.one_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
    Complex.I_im,Complex.ofReal_im,mul_zero,zero_mul,sub_self,add_zero,Complex.add_im,
    Complex.one_im,Complex.mul_im,one_mul,zero_add] at h
  rw [abs_of_nonneg (by linarith : (0:ℝ)≤1+δ)] at h
  linarith [abs_nonneg t]
lemma LFunction_norm_le_regular_add_pole {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) :
    ‖χ.LFunction s‖≤‖characterRegular χ s‖+1/‖s-1‖ := by
  rw [LFunction_regularSeries_characterMean χ hs]
  apply (norm_add_le _ _).trans
  dsimp [characterRegular]
  apply add_le_add le_rfl
  rw [norm_div]
  exact div_le_div_of_nonneg_right (characterMean_norm_le χ) (norm_nonneg _)
lemma characterRegular_eq_nonprincipal {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) {s : ℂ} (hs : 0<s.re) : characterRegular χ s=χ.LFunction s := by
  rw [characterRegular,characterMean_eq_zero hχ,regularSeries_character_eq hχ hs]
lemma nonprincipal_line_lower_aux {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) {t c K P : ℝ} (hc : 0<c) (_hc1 : c≤1) (hK : 1≤K) (hP : 1≤P)
    (hr : ∀ ψ : DirichletCharacter ℂ q,∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
      ‖characterRegular ψ s‖≤K*P)
    (hd : ∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv χ.LFunction s‖≤K*P)
    (hsi : χ^2=1 → c/P≤‖χ.LFunction 1‖) :
    min (c/2) (1/(256*K^6*(K+K/c)))/P^8≤‖χ.LFunction (1+I*t)‖ := by
  have hK0 : 0<K := by linarith
  have hP0 : 0<P := by linarith
  have hhc : 0<K+K/c := by positivity
  have hKP : 1≤K*P := one_le_mul_of_one_le_of_one_le hK hP
  have hn0 : ‖(1:ℂ)+I*t‖+2≤4*(|t|+2) := by
    simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
  have hn1 : ‖(1:ℂ)‖+2≤4*(|t|+2) := by norm_num; linarith [abs_nonneg t]
  by_cases hsmall : χ^2=1 ∧ |t|≤c/(2*K*P^2)
  · have hdiff := line_growth_lipschitz (DirichletCharacter.differentiable_LFunction hχ) hd
      (z:=1) (w:=1+I*t) (by simp) (by simp) hn1 hn0
    have hnorm : ‖(1:ℂ)-(1+I*t)‖=|t| := by
      rw [show (1:ℂ)-(1+I*t)=-(I*t) by ring,norm_neg,norm_mul,Complex.norm_I,one_mul,
        Complex.norm_real,Real.norm_eq_abs]
    rw [hnorm] at hdiff
    have hdiff' : ‖χ.LFunction 1-χ.LFunction (1+I*t)‖≤c/(2*P) := by
      calc
        _ ≤ K*P*|t| := hdiff
        _ ≤ K*P*(c/(2*K*P^2)) := mul_le_mul_of_nonneg_left hsmall.2 (by positivity)
        _ = _ := by field_simp
    have hval : c/(2*P)≤‖χ.LFunction (1+I*t)‖ := by
      have htri := norm_add_le (χ.LFunction 1-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
      rw [sub_add_cancel] at htri
      have he : c/P=2*(c/(2*P)) := by ring
      have hsi' := hsi hsmall.1
      rw [he] at hsi'
      linarith
    have hP8 : P≤P^8 := by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤8 by norm_num)
    calc
      _ ≤ (c/2)/P^8 := div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ (c/2)/P := div_le_div_of_nonneg_left (by positivity) hP0 hP8
      _ = c/(2*P) := by ring
      _ ≤ _ := hval
  · have hLo : 1/(256*(K*P)^6*((K+K/c)*P^2))≤‖χ.LFunction (1+I*t)‖ := by
      apply three_four_one_lower (norm_nonneg _) hKP
        (one_le_mul_of_one_le_of_one_le (by linarith [div_pos hK0 hc]) (one_le_pow₀ hP))
      intro δ hδ hδ1
      have hrδ : ((1:ℂ)+δ+I*t).re=1+δ := by simp
      have hrδ2 : ((1:ℂ)+δ+2*I*t).re=1+δ := by simp
      have hnδ := line_sample_norm hδ.le hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
      have hnδ2 : ‖(1:ℂ)+δ+2*I*t‖+2≤4*(|t|+2) := by
        simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
          line_sample_norm hδ.le hδ1 (t:=t) (u:=2*t) (by rw [abs_mul]; norm_num)
      have hL0 : ‖DirichletCharacter.LFunctionTrivChar q (1+δ)‖≤2*(K*P)/δ := by
        have hn : ‖(1:ℂ)+δ‖+2≤4*(|t|+2) := by
          simpa using line_sample_norm hδ.le hδ1 (t:=t) (u:=0) (by simp)
        have hreg := hr (1:DirichletCharacter ℂ q) (1+δ) (by simp; linarith) hn
        have hp := LFunction_norm_le_regular_add_pole (1:DirichletCharacter ℂ q)
          (s:=1+δ) (by simp; linarith)
        have hden : ‖(1:ℂ)+δ-1‖=δ := by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
        rw [hden] at hp
        change ‖DirichletCharacter.LFunction (1:DirichletCharacter ℂ q) (1+δ)‖≤_
        apply (hp.trans (add_le_add hreg le_rfl)).trans
        apply (le_div_iff₀ hδ).mpr
        have hd : (K*P)*δ≤K*P := mul_le_of_le_one_right (by positivity) hδ1
        field_simp
        nlinarith
      have hLχ : ‖χ.LFunction (1+δ+I*t)‖≤‖χ.LFunction (1+I*t)‖+(K*P)*δ := by
        have hl := line_growth_lipschitz (DirichletCharacter.differentiable_LFunction hχ) hd
          (z:=1+δ+I*t) (w:=1+I*t) (by simp; linarith) (by simp) hnδ hn0
        have hden : ‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ := by
          rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
        rw [hden] at hl
        have ht := norm_add_le (χ.LFunction (1+δ+I*t)-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
        rw [sub_add_cancel] at ht
        linarith
      have hL2 : ‖(χ^2).LFunction (1+δ+2*I*t)‖≤(K+K/c)*P^2 := by
        by_cases hχ2 : χ^2=1
        · have ht : c/(2*K*P^2)< |t| := lt_of_not_ge (fun ht => hsmall ⟨hχ2,ht⟩)
          have ht0 : 0< |t| := (by positivity : 0<c/(2*K*P^2)).trans ht
          have hp := LFunction_norm_le_regular_add_pole (χ^2) (s:=1+δ+2*I*t) (by rw [hrδ2]; linarith)
          have hn : 2*|t|≤‖(1:ℂ)+δ+2*I*t-1‖ := by
            have h := Complex.abs_im_le_norm ((1:ℂ)+δ+2*I*t-1)
            simpa [abs_mul] using h
          have hfrac : 1/‖(1:ℂ)+δ+2*I*t-1‖≤K*P^2/c := by
            apply (div_le_div_of_nonneg_left zero_le_one (by positivity : 0<2*|t|) hn).trans
            apply (div_le_iff₀ (by positivity : 0<2*|t|)).mpr
            have ht' := (div_lt_iff₀ (by positivity : 0<2*K*P^2)).mp ht
            rw [div_mul_eq_mul_div]
            apply (le_div_iff₀ hc).mpr
            nlinarith
          have hreg := hr (χ^2) (1+δ+2*I*t) (by rw [hrδ2]; linarith) hnδ2
          have hP2 : P≤P^2 := by nlinarith
          have h := hp.trans (add_le_add hreg hfrac)
          apply h.trans
          calc
            K*P+K*P^2/c ≤ K*P^2+K*P^2/c := add_le_add (mul_le_mul_of_nonneg_left hP2 hK0.le) le_rfl
            _ = _ := by ring
        · have hreg := hr (χ^2) (1+δ+2*I*t) (by rw [hrδ2]; linarith) hnδ2
          rw [characterRegular_eq_nonprincipal hχ2 (by rw [hrδ2]; linarith)] at hreg
          have hP2 : P≤P^2 := by nlinarith
          exact hreg.trans (by nlinarith [mul_le_mul_of_nonneg_left hP2 hK0.le,div_pos hK0 hc])
      have hprod := χ.norm_LFunction_product_ge_one hδ t
      simp only [norm_mul,norm_pow] at hprod
      exact hprod.trans (by gcongr)
    calc
      _ ≤ (1/(256*K^6*(K+K/c)))/P^8 := div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = 1/(256*(K*P)^6*((K+K/c)*P^2)) := by field_simp
      _ ≤ _ := hLo
lemma nonprincipal_line_lower {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c : ℝ,0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → ∀ t : ℝ,
        c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (1+I*t)‖ := by
  obtain ⟨K,hK,hgrowth⟩ := character_line_bounds (by linarith : 0<ε/16) (by linarith : ε/16≤1/2)
  obtain ⟨c₀,hc₀,hsiegel⟩ := quadratic_siegel (by linarith : 0<ε/8) (by linarith : ε/8≤1)
  let c := min c₀ 1
  have hc : 0<c := lt_min hc₀ zero_lt_one
  have hc1 : c≤1 := min_le_right _ _
  let d := min (c/2) (1/(256*K^6*(K+K/c)))
  have hK0 : 0<K := by linarith
  have hd : 0<d := by dsimp [d]; positivity
  refine ⟨d,hd,?_⟩
  intro q _ χ hχp hχ t
  let X : ℝ := ((q:ℝ)+2)*(|t|+2)
  let P : ℝ := X^(ε/8)
  have hX : 1≤X := by dsimp [X]; nlinarith [Nat.cast_nonneg (α:=ℝ) q,abs_nonneg t]
  have hX0 : 0<X := by linarith
  have hP : 1≤P := Real.one_le_rpow hX (by positivity)
  have he : 2*(ε/16)=ε/8 := by ring
  have hsi : χ^2=1 → c/P≤‖χ.LFunction 1‖ := by
    intro hχ2
    have hq : (q:ℝ)+1≤X := by dsimp [X]; nlinarith [Nat.cast_nonneg (α:=ℝ) q,abs_nonneg t]
    calc
      c/P = c*X^(-(ε/8)) := by rw [Real.rpow_neg hX0.le]; rfl
      _ ≤ c₀*((q:ℝ)+1)^(-(ε/8)) := by
        apply mul_le_mul (min_le_left _ _) (Real.rpow_le_rpow_of_nonpos (by positivity) hq (by linarith))
          (Real.rpow_nonneg hX0.le _) hc₀.le
      _ ≤ _ := hsiegel q χ hχp hχ hχ2
  have hh := nonprincipal_line_lower_aux hχ hc hc1 hK hP
    (fun ψ s hs hn => by simpa only [he] using (hgrowth q ψ t).1 s hs hn)
    (fun s hs hn => by simpa only [he] using (hgrowth q χ t).2 hχ s hs hn) hsi
  have hP8 : P^8=X^ε := by
    dsimp [P]
    rw [←Real.rpow_mul_natCast hX0.le]
    congr 1
    norm_num
  change d/P^8≤_ at hh
  rw [hP8] at hh
  change d*X^(-ε)≤_
  simpa only [Real.rpow_neg hX0.le,div_eq_mul_inv] using hh
lemma character_interior_lower {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {t K P δ : ℝ} (hK : 1≤K) (hP : 1≤P) (hδ : 0<δ) (hδ1 : δ≤1)
    (hr : ∀ ψ : DirichletCharacter ℂ q,∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
      ‖characterRegular ψ s‖≤K*P) :
    δ/(2*K*P)≤‖χ.LFunction (1+δ+I*t)‖ := by
  have hKP : 1≤K*P := one_le_mul_of_one_le_of_one_le hK hP
  have hKP0 : 0<K*P := by linarith
  have hb (ψ : DirichletCharacter ℂ q) (u : ℝ) (hu : |u|≤2*|t|) :
      ‖ψ.LFunction (1+δ+I*u)‖≤2*K*P/δ := by
    have hp := LFunction_norm_le_regular_add_pole ψ (s:=1+δ+I*u) (by simp; linarith)
    have hn : δ≤‖(1:ℂ)+δ+I*u-1‖ := by
      simpa using Complex.re_le_norm ((1:ℂ)+δ+I*u-1)
    have hreg := hr ψ (1+δ+I*u) (by simp; linarith) (line_sample_norm hδ.le hδ1 hu)
    have hfrac := div_le_div_of_nonneg_left zero_le_one hδ hn
    apply (hp.trans (add_le_add hreg hfrac)).trans
    apply (le_div_iff₀ hδ).mpr
    have hd := mul_le_of_le_one_right hKP0.le hδ1
    have he : (K*P+1/δ)*δ=K*P*δ+1 := by field_simp
    rw [he]
    nlinarith
  have h0 : ‖DirichletCharacter.LFunctionTrivChar q (1+δ)‖≤2*K*P/δ := by
    simpa using hb (1:DirichletCharacter ℂ q) 0 (by simp)
  have h2 : ‖(χ^2).LFunction (1+δ+2*I*t)‖≤2*K*P/δ := by
    simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using hb (χ^2) (2*t) (by rw [abs_mul]; norm_num)
  have hh := χ.norm_LFunction_product_ge_one hδ t
  simp only [norm_mul,norm_pow] at hh
  have hu : 1≤(2*K*P/δ)^3*‖χ.LFunction (1+δ+I*t)‖^4*(2*K*P/δ) := hh.trans (by gcongr)
  have hp : (1:ℝ)^4≤((2*K*P/δ)*‖χ.LFunction (1+δ+I*t)‖)^4 := by convert hu using 1 <;> ring
  have hv := le_of_pow_le_pow_left₀ (by norm_num : (4:ℕ)≠0) (by positivity) hp
  apply (div_le_iff₀ (by positivity : 0<2*K*P)).mpr
  have he : (2*K*P/δ)*‖χ.LFunction (1+δ+I*t)‖=(‖χ.LFunction (1+δ+I*t)‖*(2*K*P))/δ := by ring
  rw [he] at hv
  simpa only [one_mul] using (le_div_iff₀ hδ).mp hv
lemma nonprincipal_strip_lower_aux {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) {t c K P δ : ℝ} (hc : 0<c) (hK : 1≤K) (hP : 1≤P)
    (hδ : 0≤δ) (hδ1 : δ≤1)
    (hr : ∀ ψ : DirichletCharacter ℂ q,∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
      ‖characterRegular ψ s‖≤K*P)
    (hd : ∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv χ.LFunction s‖≤K*P)
    (hl : c/P≤‖χ.LFunction (1+I*t)‖) :
    (c/(4*K^2))/P^3≤‖χ.LFunction (1+δ+I*t)‖ := by
  have hK0 : 0<K := by linarith
  have hP0 : 0<P := by linarith
  by_cases hnear : δ≤c/(2*K*P^2)
  · have hn0 : ‖(1:ℂ)+I*t‖+2≤4*(|t|+2) := by
      simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
    have hnδ := line_sample_norm hδ hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
    have hdif := line_growth_lipschitz (DirichletCharacter.differentiable_LFunction hχ) hd
      (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp; linarith) hn0 hnδ
    have hnorm : ‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ := by
      rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hδ]
    rw [hnorm] at hdif
    have hdb : ‖χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)‖≤c/(2*P) := by
      apply hdif.trans
      calc
        K*P*δ ≤ K*P*(c/(2*K*P^2)) := mul_le_mul_of_nonneg_left hnear (by positivity)
        _ = _ := by field_simp
    have htri := norm_add_le (χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)) (χ.LFunction (1+δ+I*t))
    rw [sub_add_cancel] at htri
    have hva : c/(2*P)≤‖χ.LFunction (1+δ+I*t)‖ := by
      have he : c/P=2*(c/(2*P)) := by ring
      rw [he] at hl
      linarith
    apply le_trans ?_ hva
    rw [div_div]
    apply div_le_div_of_nonneg_left hc.le (by positivity)
    have hP3 : P≤P^3 := by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤3 by norm_num)
    have hK2 : 1≤K^2 := one_le_pow₀ hK
    nlinarith [mul_le_mul_of_nonneg_left hP3 (show (0:ℝ)≤4*K^2 by positivity)]
  · have hδ0 : 0<δ := (by positivity : 0<c/(2*K*P^2)).trans (lt_of_not_ge hnear)
    apply le_trans ?_ (character_interior_lower χ hK hP hδ0 hδ1 hr)
    calc
      (c/(4*K^2))/P^3 = (c/(2*K*P^2))/(2*K*P) := by field_simp; norm_num
      _ ≤ δ/(2*K*P) := div_le_div_of_nonneg_right (le_of_not_ge hnear) (by positivity)
lemma nonprincipal_strip_lower {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c : ℝ,0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → ∀ σ t : ℝ, 1≤σ → σ≤2 →
        c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (σ+I*t)‖ := by
  obtain ⟨K,hK,hg⟩ := character_line_bounds (by linarith : 0<ε/6) (by linarith : ε/6≤1/2)
  obtain ⟨c,hc,hl⟩ := nonprincipal_line_lower (by linarith : 0<ε/3) (by linarith : ε/3≤1)
  have hK0 : 0<K := by linarith
  refine ⟨c/(4*K^2),by positivity,?_⟩
  intro q _ χ hχp hχ σ t hσ hσ2
  let X : ℝ := ((q:ℝ)+2)*(|t|+2)
  let P : ℝ := X^(ε/3)
  have hX : 1≤X := by dsimp [X]; nlinarith [Nat.cast_nonneg (α:=ℝ) q,abs_nonneg t]
  have hX0 : 0<X := by linarith
  have hP : 1≤P := Real.one_le_rpow hX (by positivity)
  have he : 2*(ε/6)=ε/3 := by ring
  have hl' : c/P≤‖χ.LFunction (1+I*t)‖ := by
    have hh := hl q χ hχp hχ t
    change c*X^(-(ε/3))≤_ at hh
    change c/X^(ε/3)≤_
    simpa only [Real.rpow_neg hX0.le,div_eq_mul_inv] using hh
  have hb := nonprincipal_strip_lower_aux hχ hc hK hP (δ:=σ-1) (by linarith) (by linarith)
    (fun ψ s hs hn => by simpa only [he] using (hg q ψ t).1 s hs hn)
    (fun s hs hn => by simpa only [he] using (hg q χ t).2 hχ s hs hn) hl'
  have hP3 : P^3=X^ε := by dsimp [P]; rw [←Real.rpow_mul_natCast hX0.le]; congr 1; norm_num
  rw [hP3] at hb
  have hs : (1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t := by push_cast; ring
  rw [hs] at hb
  change (c/(4*K^2))*X^(-ε)≤_
  simpa only [Real.rpow_neg hX0.le,div_eq_mul_inv] using hb
end LargePrimeGaps
end OAI
-- PrincipalGrowth
namespace OAI
namespace LargePrimeGaps
open Complex Filter Topology
lemma zetaRegular_bounds {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ s : ℂ, 1-ε/2 ≤ s.re →
      ‖zetaRegular s‖ ≤ K*(‖s‖+2)^(2*ε) ∧
      ‖deriv zetaRegular s‖ ≤ K*(‖s‖+2)^(2*ε) := by
  obtain ⟨K₀,hK₀,h₀⟩ := regularSeries_norm_small_power hε hε1
  obtain ⟨K₁,hK₁,h₁⟩ := regularSeries_deriv_norm_small_power hε hε1
  let K := 1+(K₀+K₁)*2^(2*ε)
  have hK : 1 ≤ K := by dsimp [K]; linarith [show 0 < (K₀+K₁)*2^(2*ε) by positivity]
  refine ⟨K,hK,?_⟩
  intro s hs
  have hb₀ := h₀ _ 1 1 (positiveCoefficients_zero _) (positiveCoefficients_norm_le (by simp))
    (by simp) zero_le_one (fun t ht => discrepancy_constant_bound ht) s (by linarith)
  have hb₁ := h₁ _ 1 1 (positiveCoefficients_zero _) (positiveCoefficients_norm_le (by simp))
    (by simp) zero_le_one (fun t ht => discrepancy_constant_bound ht) s hs
  change ‖zetaRegular s‖ ≤ _ at hb₀
  change ‖deriv zetaRegular s‖ ≤ _ at hb₁
  norm_num only [one_add_one_eq_two] at hb₀ hb₁
  rw [Real.mul_rpow (by norm_num) (by positivity)] at hb₀ hb₁
  constructor
  · apply hb₀.trans
    have hc : K₀*2^(2*ε) ≤ K := by dsimp [K]; nlinarith [Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) (2*ε)]
    calc
      _ = (K₀*2^(2*ε))*(‖s‖+2)^(2*ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
  · apply hb₁.trans
    have hc : K₁*2^(2*ε) ≤ K := by dsimp [K]; nlinarith [Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) (2*ε)]
    calc
      _ = (K₁*2^(2*ε))*(‖s‖+2)^(2*ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
lemma zeta_deriv_eq_regular {s : ℂ} (hs : 0 < s.re) (hs1 : s≠1) :
    deriv riemannZeta s = deriv zetaRegular s-1/(s-1)^2 := by
  have he : riemannZeta =ᶠ[𝓝 s] fun z => zetaRegular z+1/(z-1) := by
    filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs),
      eventually_ne_nhds hs1] with z hz hz1
    rw [zetaRegular_eq hz hz1,sub_add_cancel]
  rw [he.deriv_eq]
  have hd := (hasDerivAt_const s (1:ℂ)).div ((hasDerivAt_id s).sub_const 1) (sub_ne_zero.mpr hs1)
  have hh := (zetaRegular_differentiableAt hs).hasDerivAt.add hd
  simpa only [Pi.add_def, Pi.div_def, id_eq, zero_mul, one_mul, zero_sub, neg_div, sub_eq_add_neg, zero_add] using hh.deriv
lemma horizontal_growth_lipschitz {f : ℂ → ℂ} {t D : ℝ}
    (hf : ∀ s : ℂ, 1 ≤ s.re → s.im=t → DifferentiableAt ℂ f s)
    (hb : ∀ s : ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) → ‖deriv f s‖ ≤ D)
    {z w : ℂ} (hz : 1 ≤ z.re) (hw : 1 ≤ w.re) (hzt : z.im=t) (hwt : w.im=t)
    (hzn : ‖z‖+2 ≤ 4*(|t|+2)) (hwn : ‖w‖+2 ≤ 4*(|t|+2)) :
    ‖f z-f w‖ ≤ D*‖z-w‖ := by
  let S := ({s : ℂ | 1 ≤ s.re} ∩ {s : ℂ | s.im=t}) ∩ Metric.closedBall 0 (4*(|t|+2)-2)
  have hi : Convex ℝ {s : ℂ | s.im=t} := convex_hyperplane (.mk Complex.add_im Complex.smul_im) t
  have hS : Convex ℝ S := ((convex_halfSpace_re_ge 1).inter hi).inter (convex_closedBall 0 _)
  apply Convex.norm_image_sub_le_of_norm_deriv_le (s:=S) (fun z hz => hf z hz.1.1 hz.1.2) ?_ hS
    ⟨⟨hw,hwt⟩,by simp [Metric.mem_closedBall,dist_zero_right]; linarith⟩
    ⟨⟨hz,hzt⟩,by simp [Metric.mem_closedBall,dist_zero_right]; linarith⟩
  intro s hs
  exact hb s hs.1.1 hs.1.2 (by have := hs.2; simp only [Metric.mem_closedBall,dist_zero_right] at this; linarith)
lemma zeta_high_line_bounds {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ t : ℝ, 1 ≤ |t| →
      (∀ ψ : DirichletCharacter ℂ 1, ∀ s : ℂ, 1 ≤ s.re → ‖s‖+2 ≤ 4*(|t|+2) →
        ‖characterRegular ψ s‖ ≤ K*(|t|+2)^(2*ε)) ∧
      (∀ s : ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) →
        ‖deriv riemannZeta s‖ ≤ K*(|t|+2)^(2*ε)) := by
  obtain ⟨K₀,hK₀,h₀⟩ := character_line_bounds hε hε1
  obtain ⟨K₁,hK₁,h₁⟩ := zetaRegular_bounds hε hε1
  let K := K₀*3^(2*ε)+K₁*4^(2*ε)+1
  have hK₀' : 0 < K₀ := by linarith
  have hK₁' : 0 < K₁ := by linarith
  have hK : 1 ≤ K := by dsimp [K]; linarith [show 0 < K₀*3^(2*ε) by positivity, show 0 < K₁*4^(2*ε) by positivity]
  refine ⟨K,hK,?_⟩
  intro t ht
  have hP : 1 ≤ (|t|+2)^(2*ε) := Real.one_le_rpow (by linarith [abs_nonneg t]) (by positivity)
  constructor
  · intro ψ s hs hn
    have hb := (h₀ 1 ψ t).1 s hs hn
    norm_num only [Nat.cast_one,show (1:ℝ)+2=3 by norm_num] at hb
    rw [Real.mul_rpow (by norm_num) (by positivity)] at hb
    apply hb.trans
    have hc : K₀*3^(2*ε) ≤ K := by dsimp [K]; linarith [show 0 < K₁*4^(2*ε) by positivity]
    convert mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (|t|+2)^(2*ε)) using 1
    ring
  · intro s hs him hn
    have hs1 : s≠1 := by intro h; simp [h] at him; rw [←him] at ht; norm_num at ht
    have hd := (h₁ s (by linarith)).2
    have hden : 1 ≤ ‖s-1‖ := by
      have h := Complex.abs_im_le_norm (s-1)
      simp only [Complex.sub_im,Complex.one_im,sub_zero,him] at h
      exact ht.trans h
    have hfrac : ‖(1:ℂ)/(s-1)^2‖ ≤ 1 := by
      simp only [norm_div,norm_one,norm_pow]
      exact div_le_one_of_le₀ (one_le_pow₀ hden) (by positivity)
    rw [zeta_deriv_eq_regular (by linarith) hs1]
    apply (norm_sub_le _ _).trans
    have hnorm := Real.rpow_le_rpow (by positivity : 0 ≤ ‖s‖+2) hn (by positivity : 0 ≤ 2*ε)
    rw [Real.mul_rpow (by norm_num) (by positivity)] at hnorm
    have hc : K₁*4^(2*ε)+1 ≤ K := by dsimp [K]; linarith [show 0 < K₀*3^(2*ε) by positivity]
    calc
      _ ≤ K₁*(‖s‖+2)^(2*ε)+1 := add_le_add hd hfrac
      _ ≤ (K₁*4^(2*ε))*(|t|+2)^(2*ε)+(|t|+2)^(2*ε) := by nlinarith
      _ = (K₁*4^(2*ε)+1)*(|t|+2)^(2*ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
lemma zeta_high_line_lower_aux {t K P : ℝ} (ht : 1 ≤ |t|) (hK : 1 ≤ K) (hP : 1 ≤ P)
    (hr : ∀ ψ : DirichletCharacter ℂ 1, ∀ s : ℂ, 1 ≤ s.re → ‖s‖+2 ≤ 4*(|t|+2) →
      ‖characterRegular ψ s‖ ≤ K*P)
    (hd : ∀ s : ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) → ‖deriv riemannZeta s‖ ≤ K*P) :
    (1/(512*K^7))/P^7 ≤ ‖riemannZeta (1+I*t)‖ := by
  have hK0 : 0 < K := by linarith
  have hP0 : 0 < P := by linarith
  have hKP : 1 ≤ K*P := one_le_mul_of_one_le_of_one_le hK hP
  have hh : 1/(256*(K*P)^6*(2*K*P)) ≤ ‖riemannZeta (1+I*t)‖ := by
    apply three_four_one_lower (norm_nonneg _) hKP (by linarith)
    intro δ hδ hδ1
    have hn0 : ‖(1:ℂ)+I*t‖+2 ≤ 4*(|t|+2) := by
      simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
    have hnδ := line_sample_norm hδ.le hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
    have hL0 : ‖DirichletCharacter.LFunctionTrivChar 1 (1+δ)‖ ≤ 2*(K*P)/δ := by
      have hn : ‖(1:ℂ)+δ‖+2 ≤ 4*(|t|+2) := by
        simpa using line_sample_norm hδ.le hδ1 (t:=t) (u:=0) (by simp)
      have hreg := hr 1 (1+δ) (by simp; linarith) hn
      have hp := LFunction_norm_le_regular_add_pole (1:DirichletCharacter ℂ 1)
        (s:=1+δ) (by simp; linarith)
      have hden : ‖(1:ℂ)+δ-1‖=δ := by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
      rw [hden] at hp
      change ‖DirichletCharacter.LFunction (1:DirichletCharacter ℂ 1) (1+δ)‖ ≤ _
      apply (hp.trans (add_le_add hreg le_rfl)).trans
      apply (le_div_iff₀ hδ).mpr
      have hd := mul_le_of_le_one_right (by positivity : 0 ≤ K*P) hδ1
      field_simp
      nlinarith
    have hL1 : ‖riemannZeta (1+δ+I*t)‖ ≤ ‖riemannZeta (1+I*t)‖+(K*P)*δ := by
      have hf (s : ℂ) (_hs : 1 ≤ s.re) (him : s.im=t) : DifferentiableAt ℂ riemannZeta s := by
        apply differentiableAt_riemannZeta
        intro hs
        simp [hs] at him
        rw [←him] at ht
        norm_num at ht
      have hl := horizontal_growth_lipschitz hf hd (z:=1+δ+I*t) (w:=1+I*t)
        (by simp; linarith) (by simp) (by simp) (by simp) hnδ hn0
      have hden : ‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ := by
        rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
      rw [hden] at hl
      have hh := norm_add_le (riemannZeta (1+δ+I*t)-riemannZeta (1+I*t)) (riemannZeta (1+I*t))
      rw [sub_add_cancel] at hh
      linarith
    have hL2 : ‖riemannZeta (1+δ+2*I*t)‖ ≤ 2*K*P := by
      have hn : ‖(1:ℂ)+δ+2*I*t‖+2 ≤ 4*(|t|+2) := by
        simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
          line_sample_norm hδ.le hδ1 (t:=t) (u:=2*t) (by rw [abs_mul]; norm_num)
      have hp := LFunction_norm_le_regular_add_pole (1:DirichletCharacter ℂ 1)
        (s:=1+δ+2*I*t) (by simp; linarith)
      rw [DirichletCharacter.LFunction_modOne_eq] at hp
      have hreg := hr 1 (1+δ+2*I*t) (by simp; linarith) hn
      have hden : 1 ≤ ‖(1:ℂ)+δ+2*I*t-1‖ := by
        have hb := Complex.abs_im_le_norm ((1:ℂ)+δ+2*I*t-1)
        simp [abs_mul] at hb
        linarith
      have hfrac : 1/‖(1:ℂ)+δ+2*I*t-1‖ ≤ 1 := div_le_one_of_le₀ hden (norm_nonneg _)
      linarith
    have hprod := (1:DirichletCharacter ℂ 1).norm_LFunction_product_ge_one hδ t
    simp only [one_pow,DirichletCharacter.LFunction_modOne_eq,norm_mul,norm_pow] at hprod
    have hL0' : ‖riemannZeta (1+δ)‖ ≤ 2*(K*P)/δ := by
      simpa only [DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq] using hL0
    exact hprod.trans (by gcongr)
  convert hh using 1
  field_simp
  ring
lemma zeta_high_line_lower {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ |t| →
      c*(|t|+2)^(-ε) ≤ ‖riemannZeta (1+I*t)‖ := by
  obtain ⟨K,hK,hg⟩ := zeta_high_line_bounds (by linarith : 0 < ε/14) (by linarith : ε/14 ≤ 1/2)
  have hK0 : 0 < K := by linarith
  refine ⟨1/(512*K^7),by positivity,?_⟩
  intro t ht
  let P : ℝ := (|t|+2)^(ε/7)
  have hP : 1 ≤ P := Real.one_le_rpow (by linarith [abs_nonneg t]) (by positivity)
  have he : 2*(ε/14)=ε/7 := by ring
  have hh := zeta_high_line_lower_aux ht hK hP
    (fun ψ s hs hn => by simpa only [he] using (hg t ht).1 ψ s hs hn)
    (fun s hs him hn => by simpa only [he] using (hg t ht).2 s hs him hn)
  have hP7 : P^7=(|t|+2)^ε := by
    dsimp [P]
    rw [←Real.rpow_mul_natCast (by positivity : 0 ≤ |t|+2)]
    congr 1
    norm_num
  rw [hP7] at hh
  simpa only [Real.rpow_neg (by positivity : 0 ≤ |t|+2),div_eq_mul_inv] using hh
lemma zeta_high_strip_lower_aux {t c K P δ : ℝ} (ht : 1 ≤ |t|) (hc : 0<c) (hK : 1≤K) (hP : 1≤P)
    (hδ : 0≤δ) (hδ1 : δ≤1)
    (hr : ∀ ψ : DirichletCharacter ℂ 1,∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
      ‖characterRegular ψ s‖≤K*P)
    (hd : ∀ s : ℂ,1 ≤ s.re → s.im=t → ‖s‖+2≤4*(|t|+2) → ‖deriv riemannZeta s‖≤K*P)
    (hl : c/P≤‖riemannZeta (1+I*t)‖) :
    (c/(4*K^2))/P^3≤‖riemannZeta (1+δ+I*t)‖ := by
  have hK0 : 0<K := by linarith
  have hP0 : 0<P := by linarith
  by_cases hnear : δ≤c/(2*K*P^2)
  · have hn0 : ‖(1:ℂ)+I*t‖+2≤4*(|t|+2) := by
      simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
    have hnδ := line_sample_norm hδ hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
    have hf (s : ℂ) (_hs : 1 ≤ s.re) (him : s.im=t) : DifferentiableAt ℂ riemannZeta s := by
      apply differentiableAt_riemannZeta
      intro hs
      simp [hs] at him
      rw [←him] at ht
      norm_num at ht
    have hdif := horizontal_growth_lipschitz hf hd
      (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp; linarith) (by simp) (by simp) hn0 hnδ
    have hnorm : ‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ := by
      rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hδ]
    rw [hnorm] at hdif
    have hdb : ‖riemannZeta (1+I*t)-riemannZeta (1+δ+I*t)‖≤c/(2*P) := by
      apply hdif.trans
      calc
        K*P*δ ≤ K*P*(c/(2*K*P^2)) := mul_le_mul_of_nonneg_left hnear (by positivity)
        _ = _ := by field_simp
    have htri := norm_add_le (riemannZeta (1+I*t)-riemannZeta (1+δ+I*t)) (riemannZeta (1+δ+I*t))
    rw [sub_add_cancel] at htri
    have hva : c/(2*P)≤‖riemannZeta (1+δ+I*t)‖ := by
      have he : c/P=2*(c/(2*P)) := by ring
      rw [he] at hl
      linarith
    apply le_trans ?_ hva
    rw [div_div]
    apply div_le_div_of_nonneg_left hc.le (by positivity)
    have hP3 : P≤P^3 := by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤3 by norm_num)
    have hK2 : 1≤K^2 := one_le_pow₀ hK
    nlinarith [mul_le_mul_of_nonneg_left hP3 (show (0:ℝ)≤4*K^2 by positivity)]
  · have hδ0 : 0<δ := (by positivity : 0<c/(2*K*P^2)).trans (lt_of_not_ge hnear)
    have hInt := character_interior_lower (1:DirichletCharacter ℂ 1) hK hP hδ0 hδ1 hr
    rw [DirichletCharacter.LFunction_modOne_eq] at hInt
    apply le_trans ?_ hInt
    calc
      (c/(4*K^2))/P^3 = (c/(2*K*P^2))/(2*K*P) := by field_simp; norm_num
      _ ≤ δ/(2*K*P) := div_le_div_of_nonneg_right (le_of_not_ge hnear) (by positivity)
lemma zeta_high_strip_lower {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c : ℝ,0<c ∧ ∀ σ t : ℝ, 1≤σ → σ≤2 → 1 ≤ |t| →
        c*(|t|+2)^(-ε)≤‖riemannZeta (σ+I*t)‖ := by
  obtain ⟨K,hK,hg⟩ := zeta_high_line_bounds (by linarith : 0<ε/6) (by linarith : ε/6≤1/2)
  obtain ⟨c,hc,hl⟩ := zeta_high_line_lower (by linarith : 0<ε/3) (by linarith : ε/3≤1)
  have hK0 : 0<K := by linarith
  refine ⟨c/(4*K^2),by positivity,?_⟩
  intro σ t hσ hσ2 ht
  let X : ℝ := (|t|+2)
  let P : ℝ := X^(ε/3)
  have hX : 1≤X := by dsimp [X]; linarith [abs_nonneg t]
  have hX0 : 0<X := by linarith
  have hP : 1≤P := Real.one_le_rpow hX (by positivity)
  have he : 2*(ε/6)=ε/3 := by ring
  have hl' : c/P≤‖riemannZeta (1+I*t)‖ := by
    have hh := hl t ht
    change c*X^(-(ε/3))≤_ at hh
    change c/X^(ε/3)≤_
    simpa only [Real.rpow_neg hX0.le,div_eq_mul_inv] using hh
  have hb := zeta_high_strip_lower_aux ht hc hK hP (δ:=σ-1) (by linarith) (by linarith)
    (fun ψ s hs hn => by simpa only [he] using (hg t ht).1 ψ s hs hn)
    (fun s hs him hn => by simpa only [he] using (hg t ht).2 s hs him hn) hl'
  have hP3 : P^3=X^ε := by dsimp [P]; rw [←Real.rpow_mul_natCast hX0.le]; congr 1; norm_num
  rw [hP3] at hb
  have hs : (1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t := by push_cast; ring
  rw [hs] at hb
  change (c/(4*K^2))*X^(-ε)≤_
  simpa only [Real.rpow_neg hX0.le,div_eq_mul_inv] using hb
lemma principal_deriv_eq_regular {s : ℂ} (hs : 0 < s.re) :
    deriv (poleRemovedL (1:DirichletCharacter ℂ 1)) s = zetaRegular s+(s-1)*deriv zetaRegular s := by
  have he : poleRemovedL (1:DirichletCharacter ℂ 1) =ᶠ[𝓝 s] (fun z => (z-1)*zetaRegular z+1) := by
    filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs)] with z hz
    simpa only [poleRemovedL,ite_true] using poleRemovedZeta_eq hz
  have hh := (((hasDerivAt_id s).sub_const 1).mul (zetaRegular_differentiableAt hs).hasDerivAt).add_const 1
  rw [he.deriv_eq]
  simpa only [id_eq,one_mul,Pi.mul_apply] using hh.deriv
lemma principal_deriv_growth {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℂ, 1-ε/4 ≤ s.re →
      ‖deriv (poleRemovedL (1:DirichletCharacter ℂ 1)) s‖ ≤ K*(‖s‖+2)*(‖s‖+2)^ε := by
  obtain ⟨K,hK,hb⟩ := zetaRegular_bounds (by linarith : 0 < ε/2) (by linarith : ε/2 ≤ 1/2)
  have hK0 : 0 < K := by linarith
  refine ⟨K,hK0,?_⟩
  intro s hs
  obtain ⟨hl,hd⟩ := hb s (by linarith)
  rw [show 2*(ε/2)=ε by ring] at hl hd
  rw [principal_deriv_eq_regular (by linarith)]
  have hn : ‖s-1‖ ≤ ‖s‖+1 := by simpa using norm_sub_le s 1
  calc
    _ ≤ ‖zetaRegular s‖+‖s-1‖*‖deriv zetaRegular s‖ := by
      apply (norm_add_le _ _).trans_eq
      rw [norm_mul]
    _ ≤ K*(‖s‖+2)^ε+(‖s‖+1)*(K*(‖s‖+2)^ε) := by gcongr
    _ = _ := by ring
lemma principal_strip_lower {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
      c*(|t|+2)/((|t|+2)^ε) ≤ ‖poleRemovedL (1:DirichletCharacter ℂ 1) (σ+I*t)‖ := by
  obtain ⟨c₀,hc₀,hl⟩ := zeta_high_strip_lower hε hε1
  let F := poleRemovedL (1:DirichletCharacter ℂ 1)
  let S : Set ℂ := (fun p : ℝ×ℝ => (p.1:ℂ)+I*p.2) '' (Set.Icc 1 2 ×ˢ Set.Icc (-1) 1)
  have hS : IsCompact S := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hmem (z : ℂ) : z∈S ↔ 1 ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ 1 := by
    constructor
    · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
      simpa [abs_le,and_assoc] using And.intro hu hv
    · rintro ⟨h₁,h₂,h₃⟩
      refine ⟨(z.re,z.im),⟨⟨h₁,h₂⟩,abs_le.mp h₃⟩,?_⟩
      simpa only [mul_comm] using Complex.re_add_im z
  have hc : ContinuousOn (fun z => (F z)⁻¹) S := by
    intro z hz
    exact (((poleRemovedL_differentiable 1).continuous.continuousAt).inv₀
      (poleRemovedL_ne_zero 1 ((hmem z).mp hz).1)).continuousWithinAt
  obtain ⟨M,hM⟩ := hS.exists_bound_of_continuousOn hc
  let D := max M 1
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let c := min (c₀/3) (1/(3*D))
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c,hc,?_⟩
  intro σ t hσ hσ2
  let z : ℂ := (σ:ℂ)+I*t
  have hz : 1 ≤ z.re := by simpa [z] using hσ
  have hT : 1 ≤ |t|+2 := by linarith [abs_nonneg t]
  have hP : 1 ≤ (|t|+2)^ε := Real.one_le_rpow hT hε.le
  by_cases ht : 1 ≤ |t|
  · have hz1 : z≠1 := by intro hh; have hi := congrArg Complex.im hh; simp [z] at hi; simp [hi] at ht; norm_num at ht
    have he : F z=(z-1)*riemannZeta z := by
      simp only [F,poleRemovedL,ite_true,DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne hz1,
        DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq]
    have hnorm : (|t|+2)/3 ≤ ‖z-1‖ := by
      have hi := Complex.abs_im_le_norm (z-1)
      simp [z] at hi
      linarith
    have hlow := hl σ t hσ hσ2 ht
    rw [Real.rpow_neg (by positivity : 0 ≤ |t|+2),←div_eq_mul_inv] at hlow
    change c*(|t|+2)/( |t|+2)^ε ≤ ‖F z‖
    rw [he,norm_mul]
    calc
      _ ≤ (c₀/3)*(|t|+2)/(|t|+2)^ε := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) (by positivity)
      _ = ((|t|+2)/3)*(c₀/(|t|+2)^ε) := by ring
      _ ≤ _ := mul_le_mul hnorm hlow (by positivity) (norm_nonneg _)
  · have ht1 : |t| ≤ 1 := le_of_not_ge ht
    have hzS : z∈S := (hmem z).mpr ⟨hz,by simpa [z] using hσ2,by simpa [z] using ht1⟩
    have hb := (hM z hzS).trans (le_max_left M 1)
    have hn : 0 < ‖F z‖ := norm_pos_iff.mpr (poleRemovedL_ne_zero 1 hz)
    rw [norm_inv,inv_eq_one_div] at hb
    have hlow : 1/D ≤ ‖F z‖ := by
      apply (div_le_iff₀ hD).mpr
      have hh := (div_le_iff₀ hn).mp hb
      nlinarith
    change c*(|t|+2)/(|t|+2)^ε ≤ ‖F z‖
    apply le_trans ?_ hlow
    calc
      _ ≤ c*(|t|+2) := div_le_self (by positivity) hP
      _ ≤ (1/(3*D))*3 := mul_le_mul (min_le_right _ _) (by linarith) (by positivity) (by positivity)
      _ = 1/D := by ring
end LargePrimeGaps
end OAI
-- RieszBounds
namespace OAI
namespace LargePrimeGaps
open Complex Filter Topology
noncomputable def logRiesz (f : ℂ → ℂ) (s : ℂ) : ℂ := (-deriv f s / f s)/(s*(s+1))
lemma near_line_denominator {z w : ℂ} {r : ℝ} (hz : 1 ≤  z.re) (hr : r ≤ 1/4)
    (hw : w∈Metric.closedBall z r) :
    w≠0 ∧ w+1≠0 ∧ (|z.im|+2)^2 ≤ 16*‖w‖*‖w+1‖ := by
  have hd : ‖w-z‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hw
  have hre := Complex.re_le_norm (z-w)
  rw [Complex.sub_re,norm_sub_rev] at hre
  have hwre : 3/4 ≤ w.re := by linarith
  have hw0 : w≠0 := by intro h; simp [h] at hwre; norm_num at hwre
  have hw1 : w+1≠0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hna : 3/4 ≤ ‖w‖ := hwre.trans (Complex.re_le_norm w)
  have hnb : 3/4 ≤ ‖w+1‖ := by
    have h := Complex.re_le_norm (w+1)
    simp only [Complex.add_re,Complex.one_re] at h
    linarith
  have ha : |z.im| ≤ ‖w‖+r := by
    have ht := norm_add_le (z-w) w
    rw [sub_add_cancel,norm_sub_rev] at ht
    linarith [Complex.abs_im_le_norm z]
  have hb : |z.im| ≤ ‖w+1‖+r := by
    have ht := norm_add_le (z-w) (w+1)
    rw [show z-w+(w+1)=z+1 by ring,norm_sub_rev] at ht
    have hi := Complex.abs_im_le_norm (z+1)
    simp only [Complex.add_im,Complex.one_im,add_zero] at hi
    linarith
  have ha' : |z.im|+2 ≤ 4*‖w‖ := by linarith
  have hb' : |z.im|+2 ≤ 4*‖w+1‖ := by linarith
  refine ⟨hw0,hw1,?_⟩
  have hp := mul_le_mul ha' hb' (by positivity : 0 ≤ |z.im|+2) (by positivity : 0 ≤ 4*‖w‖)
  nlinarith
lemma logRiesz_local {f : ℂ → ℂ} {z : ℂ} {r m M : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1/4) (hm : 0 < m) (hM : 0 ≤ M) (hz : 1 ≤  z.re)
    (hf : ∀ w∈Metric.closedBall z r,AnalyticAt ℂ f w)
    (hb : ∀ w∈Metric.closedBall z r,‖deriv f w‖ ≤ M)
    (hl : m ≤ ‖f z‖) (hMr : M*r ≤ m/2) :
    (∀ w∈Metric.closedBall z r,f w≠0) ∧
      DiffContOnCl ℂ (logRiesz f) (Metric.ball z r) ∧
      ∀ w∈Metric.closedBall z r,‖logRiesz f w‖ ≤ (32*M/m)/(|z.im|+2)^2 := by
  have hmem : z∈Metric.closedBall z r := Metric.mem_closedBall_self hr.le
  have hlo (w : ℂ) (hw : w∈Metric.closedBall z r) : m/2 ≤ ‖f w‖ := by
    have hd := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun w hw => (hf w hw).differentiableAt) hb (convex_closedBall z r) hw hmem
    have hdist : ‖z-w‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev] using hw
    have hd' := hd.trans (mul_le_mul_of_nonneg_left hdist hM)
    have ht := norm_add_le (f z-f w) (f w)
    rw [sub_add_cancel] at ht
    linarith
  have hne (w : ℂ) (hw : w∈Metric.closedBall z r) : f w≠0 := by
    exact norm_pos_iff.mp ((by positivity : 0 < m/2).trans_le (hlo w hw))
  refine ⟨hne,?_,?_⟩
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr.ne']
    intro w hw
    obtain ⟨hw0,hw1,_⟩ := near_line_denominator hz hr1 hw
    exact (((hf w hw).deriv.neg.div (hf w hw) (hne w hw)).div
      (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero hw0 hw1)).differentiableWithinAt
  · intro w hw
    obtain ⟨hw0,hw1,hden⟩ := near_line_denominator hz hr1 hw
    have hnorm : 0 < ‖w‖*‖w+1‖ := mul_pos (norm_pos_iff.mpr hw0) (norm_pos_iff.mpr hw1)
    have hb₀ : ‖deriv f w‖/‖f w‖ ≤ 2*M/m := by
      apply (div_le_div₀ hM (hb w hw) (by positivity : 0 < m/2) (hlo w hw)).trans_eq
      ring
    have hb₁ : 1/(‖w‖*‖w+1‖) ≤ 16/(|z.im|+2)^2 := by
      apply (div_le_div_iff₀ hnorm (by positivity)).mpr
      nlinarith
    simp only [logRiesz,norm_div,norm_neg,norm_mul]
    calc
      _ = (‖deriv f w‖/‖f w‖)*(1/(‖w‖*‖w+1‖)) := by ring
      _  ≤  (2*M/m)*(16/(|z.im|+2)^2) := mul_le_mul hb₀ hb₁ (by positivity) (by positivity)
      _ = _ := by ring
lemma logRiesz_iteratedDeriv_bound {f : ℂ → ℂ} {z : ℂ} {r m M : ℝ}
    (n : ℕ) (hr : 0 < r) (hr1 : r ≤ 1/4) (hm : 0 < m) (hM : 0 ≤ M) (hz : 1 ≤  z.re)
    (hf : ∀ w∈Metric.closedBall z r,AnalyticAt ℂ f w)
    (hb : ∀ w∈Metric.closedBall z r,‖deriv f w‖ ≤ M)
    (hl : m ≤ ‖f z‖) (hMr : M*r ≤ m/2) :
    ‖iteratedDeriv n (logRiesz f) z‖ ≤ (n.factorial:ℝ)*((32*M/m)/(|z.im|+2)^2)/r^n := by
  have hh := logRiesz_local hr hr1 hm hM hz hf hb hl hMr
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hh.2.1
    (fun w hw => hh.2.2 w (Metric.sphere_subset_closedBall hw))
lemma logRiesz_power_bound {f : ℂ → ℂ} {z : ℂ} {P W c K d : ℝ} (n : ℕ)
    (hP : 1 ≤ P) (hW : 0 < W) (hc : 0 < c) (hK : 0 < K) (hd : 0 < d)
    (hd1 : d ≤ 1/4) (hKd : K*d ≤ c/2) (hz : 1 ≤ z.re)
    (hf : ∀ w∈Metric.closedBall z (d/P^2), AnalyticAt ℂ f w)
    (hb : ∀ w∈Metric.closedBall z (d/P^2), ‖deriv f w‖ ≤ K*W*P)
    (hl : c*W/P ≤ ‖f z‖) :
    ‖iteratedDeriv n (logRiesz f) z‖ ≤
      ((n.factorial:ℝ)*(32*K/c)/d^n)*P^(2*n+2)/(|z.im|+2)^2 := by
  have hP0 : 0 < P := by linarith
  have hr1 : d/P^2 ≤ 1/4 := by
    apply (div_le_self hd.le (one_le_pow₀ hP)).trans hd1
  have hMr : (K*W*P)*(d/P^2) ≤ (c*W/P)/2 := by
    calc
      _ = (K*d)*W/P := by field_simp
      _ ≤ (c/2)*W/P := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKd hW.le) hP0.le
      _ = _ := by ring
  have hh := logRiesz_iteratedDeriv_bound n (by positivity : 0 < d/P^2) hr1
    (by positivity : 0 < c*W/P) (by positivity : 0 ≤ K*W*P) hz hf hb hl hMr
  apply hh.trans_eq
  rw [div_pow,pow_add,pow_mul]
  field_simp
lemma near_strip_geometry {σ t d P η : ℝ} (hσ : 1 ≤ σ) (hσ2 : σ ≤ 2)
    (hP : 1 ≤ P) (hd : 0 ≤ d) (hd1 : d ≤ 1/4) (hdη : d ≤ η/4)
    {w : ℂ} (hw : w∈Metric.closedBall ((σ:ℂ)+I*t) (d/P^2)) :
    1-η/4 ≤ w.re ∧ ‖w‖+2 ≤ 3*(|t|+2) := by
  have hr : d/P^2 ≤ d := div_le_self hd (one_le_pow₀ hP)
  have hdist : ‖w-((σ:ℂ)+I*t)‖ ≤ d/P^2 := by
    simpa only [Metric.mem_closedBall,dist_eq_norm] using hw
  have hre := Complex.re_le_norm (((σ:ℂ)+I*t)-w)
  simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
    Complex.I_re,Complex.I_im,Complex.ofReal_im,mul_zero,zero_mul,sub_self,add_zero,norm_sub_rev] at hre
  have hnorm := norm_add_le (w-((σ:ℂ)+I*t)) ((σ:ℂ)+I*t)
  rw [sub_add_cancel] at hnorm
  have hnz := Complex.norm_le_abs_re_add_abs_im ((σ:ℂ)+I*t)
  simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,
    one_mul,sub_self,zero_add,add_zero,abs_of_nonneg (by linarith : 0 ≤ σ)] at hnz
  constructor <;> linarith [abs_nonneg t]
lemma nonprincipal_logRiesz_bound (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        ‖iteratedDeriv n (logRiesz χ.LFunction) (σ+I*t)‖ ≤
          D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)) := by
  let ε : ℝ := 1/(4*(n+1:ℕ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 := by
    dsimp [ε]
    apply (div_le_one (by positivity : 0 < 4*((n+1:ℕ):ℝ))).mpr
    have hn : (1:ℝ) ≤ (n+1:ℕ) := by exact_mod_cast (Nat.succ_pos n)
    linarith
  obtain ⟨c,hc,hl⟩ := nonprincipal_strip_lower hε hε1
  obtain ⟨K₀,hK₀,hb⟩ := LFunction_deriv_norm_small_power (by linarith : 0 < ε/2) (by linarith : ε/2 ≤ 1/2)
  let K := K₀*3^ε
  have hK : 0 < K := by dsimp [K]; positivity
  let d := min (min (1/4) (ε/4)) (c/(2*K))
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : d ≤ 1/4 := (min_le_left _ _).trans (min_le_left _ _)
  have hdε : d ≤ ε/4 := (min_le_left _ _).trans (min_le_right _ _)
  have hKd : K*d ≤ c/2 := by
    have h := min_le_right (min (1/4) (ε/4)) (c/(2*K))
    change d ≤ c/(2*K) at h
    have hh := mul_le_mul_of_nonneg_left h hK.le
    have he : K*(c/(2*K))=c/2 := by field_simp
    rwa [he] at hh
  let D := (n.factorial:ℝ)*(32*K/c)/d^n
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D,hD,?_⟩
  intro q _ χ hχp hχ σ t hσ hσ2
  let X : ℝ := ((q:ℝ)+2)*(|t|+2)
  let P : ℝ := X^ε
  have hX : 1 ≤ X := by dsimp [X]; nlinarith [Nat.cast_nonneg (α:=ℝ) q,abs_nonneg t]
  have hX0 : 0 < X := by linarith
  have hP : 1 ≤ P := Real.one_le_rpow hX hε.le
  have hlow : c*1/P ≤ ‖χ.LFunction (σ+I*t)‖ := by
    have h := hl q χ hχp hχ σ t hσ hσ2
    change c*X^(-ε) ≤ _ at h
    simpa only [mul_one,Real.rpow_neg hX0.le,div_eq_mul_inv] using h
  have hbound : ∀ w∈Metric.closedBall ((σ:ℂ)+I*t) (d/P^2), ‖deriv χ.LFunction w‖ ≤ K*1*P := by
    intro w hw
    obtain ⟨hre,hnorm⟩ := near_strip_geometry hσ hσ2 hP hd.le hd1 hdε hw
    have h := hb q χ hχ w (by linarith)
    rw [show 2*(ε/2)=ε by ring] at h
    have hn : ((q:ℝ)+2)*(‖w‖+2) ≤ 3*X := by
      dsimp [X]
      nlinarith [mul_nonneg (show (0:ℝ) ≤ q+2 by positivity) (sub_nonneg.mpr hnorm)]
    calc
      _ ≤ K₀*((q+2)*(‖w‖+2))^ε := h
      _ ≤ K₀*(3*X)^ε := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hn hε.le) hK₀.le
      _ = K*1*P := by rw [Real.mul_rpow (by norm_num) hX0.le]; dsimp [K,P]; ring
  have hh := logRiesz_power_bound n hP zero_lt_one hc hK hd hd1 hKd (by simpa using hσ)
    (fun w _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt w) hbound hlow
  have he : ε*(2*n+2:ℕ)=1/2 := by
    dsimp [ε]
    push_cast
    field_simp
    ring
  have hpow : P^(2*n+2)=X^(1/2:ℝ) := by
    dsimp [P]
    rw [←Real.rpow_mul_natCast hX0.le,he]
  simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,Complex.I_im,
    zero_mul,one_mul,zero_add] at hh
  change ‖iteratedDeriv n (logRiesz χ.LFunction) (σ+I*t)‖ ≤ D*P^(2*n+2)/(|t|+2)^2 at hh
  rw [hpow] at hh
  apply hh.trans_eq
  dsimp [X]
  rw [Real.mul_rpow (by positivity) (by positivity),Real.rpow_neg (by positivity : 0 ≤ |t|+2)]
  have ht : (|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2 := by
    rw [←Real.rpow_add (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
    norm_num
  field_simp
  rw [←ht]
end LargePrimeGaps
end OAI
-- MellinSmoothing
namespace OAI
namespace LargePrimeGaps
open Complex Real Set MeasureTheory Filter Topology
noncomputable def rieszKernel : ℝ → ℂ := (Ioc 0 1).indicator (fun t => 1-(t:ℂ))
lemma hasMellin_rieszKernel {s : ℂ} (hs : 0<s.re) :
    HasMellin rieszKernel s (1/(s*(s+1))) := by
  have h₀ := hasMellin_one_Ioc hs
  have h₁ := hasMellin_cpow_Ioc 1 (by simp; linarith : 0<s.re+(1:ℂ).re)
  have hh := hasMellin_sub h₀.1 h₁.1
  rw [h₀.2,h₁.2] at hh
  have he : (fun t : ℝ => (Ioc 0 1).indicator (fun _ : ℝ => (1:ℂ)) t-
      (Ioc 0 1).indicator (fun t : ℝ => (t:ℂ)^(1:ℂ)) t)=rieszKernel := by
    ext t
    by_cases ht : t∈Ioc (0:ℝ) 1 <;> simp [rieszKernel,ht]
  rw [he] at hh
  have hs0 : s≠0 := by intro h; simp [h] at hs
  have hs1 : s+1≠0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have heval : 1/s-1/(s+1)=1/(s*(s+1)) := by field_simp; ring
  rwa [heval] at hh
lemma rieszKernel_eq_max {x : ℝ} (hx : 0<x) : rieszKernel x=(max (1-x) 0:ℝ) := by
  by_cases hx1 : x≤1
  · simp [rieszKernel,Set.mem_Ioc,hx,hx1]
  · simp [rieszKernel,Set.mem_Ioc,hx,hx1,max_eq_right (by linarith : 1-x≤(0:ℝ))]
lemma rieszKernel_continuousAt {x : ℝ} (hx : 0<x) : ContinuousAt rieszKernel x := by
  have he : rieszKernel =ᶠ[𝓝 x] (fun x : ℝ => ((max (1-x) 0:ℝ):ℂ)) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact rieszKernel_eq_max hy
  exact (show ContinuousAt (fun x : ℝ => ((max (1-x) 0:ℝ):ℂ)) x by fun_prop).congr he.symm
lemma rieszDenominator_bound {s : ℂ} (hs : 1≤ s.re) :
    ‖1/(s*(s+1))‖≤2/(1+s.im^2) := by
  have ha : 1≤‖s‖ := hs.trans (Complex.re_le_norm s)
  have hb : 1≤‖s+1‖ := by have h := Complex.re_le_norm (s+1); simp at h; linarith
  have hai : |s.im|≤‖s‖ := Complex.abs_im_le_norm s
  have hbi : |s.im|≤‖s+1‖ := by simpa using Complex.abs_im_le_norm (s+1)
  have hp : 1≤‖s‖*‖s+1‖ := one_le_mul_of_one_le_of_one_le ha hb
  have hpi : s.im^2≤‖s‖*‖s+1‖ := by
    simpa only [←sq, sq_abs] using mul_le_mul hai hbi (abs_nonneg _) (norm_nonneg _)
  rw [norm_div,norm_one,norm_mul]
  apply (div_le_div_iff₀ (by positivity : 0<‖s‖*‖s+1‖) (by positivity : 0<1+s.im^2)).mpr
  nlinarith
lemma rieszDenominator_verticalIntegrable {σ : ℝ} (hσ : 1≤σ) :
    VerticalIntegrable (fun s : ℂ => 1/(s*(s+1))) σ := by
  have hne (t : ℝ) : (σ:ℂ)+(t:ℂ)*I≠0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hne1 (t : ℝ) : (σ:ℂ)+(t:ℂ)*I+1≠0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hm : Continuous (fun t : ℝ => 1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))) := by
    apply Continuous.div continuous_const (by fun_prop)
    intro t
    exact mul_ne_zero (hne t) (hne1 t)
  apply (integrable_inv_one_add_sq.const_mul 2).mono' hm.aestronglyMeasurable
  filter_upwards [] with t
  have hb := rieszDenominator_bound (s:=(σ:ℂ)+t*I) (by simpa using hσ)
  simpa only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,mul_zero,
    Complex.ofReal_re,Complex.I_im,mul_one,add_zero,zero_add,div_eq_mul_inv] using hb
lemma rieszKernel_mellinInv {σ x : ℝ} (hσ : 1≤σ) (hx : 0<x) :
    mellinInv σ (fun s : ℂ => 1/(s*(s+1))) x=rieszKernel x := by
  have hσ0 : (0:ℝ)<σ := by linarith
  have hm (t : ℝ) : mellin rieszKernel (σ+t*I)=1/((σ+t*I)*(σ+t*I+1)) :=
    (hasMellin_rieszKernel (by simpa using hσ0)).2
  have hF : VerticalIntegrable (mellin rieszKernel) σ := by
    unfold VerticalIntegrable
    simp_rw [hm]
    exact rieszDenominator_verticalIntegrable hσ
  rw [←mellinInv_mellin_eq σ rieszKernel hx (hasMellin_rieszKernel (by simpa using hσ0)).1 hF
    (rieszKernel_continuousAt hx)]
  simp only [mellinInv,hm]
open Complex Filter Topology
lemma principal_logRiesz_bound (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        ‖iteratedDeriv n (logRiesz (poleRemovedL (1:DirichletCharacter ℂ 1))) (σ+I*t)‖ ≤
          D*(|t|+2)^(-(3/2:ℝ)) := by
  let ε : ℝ := 1/(4*(n+1:ℕ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 := by
    dsimp [ε]
    apply (div_le_one (by positivity : 0 < 4*((n+1:ℕ):ℝ))).mpr
    have hn : (1:ℝ) ≤ (n+1:ℕ) := by exact_mod_cast (Nat.succ_pos n)
    linarith
  obtain ⟨c,hc,hl⟩ := principal_strip_lower hε hε1
  obtain ⟨K₀,hK₀,hb⟩ := principal_deriv_growth hε hε1
  let K := 3*K₀*3^ε
  have hK : 0 < K := by dsimp [K]; positivity
  let d := min (min (1/4) (ε/4)) (c/(2*K))
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : d ≤ 1/4 := (min_le_left _ _).trans (min_le_left _ _)
  have hdε : d ≤ ε/4 := (min_le_left _ _).trans (min_le_right _ _)
  have hKd : K*d ≤ c/2 := by
    have h := min_le_right (min (1/4) (ε/4)) (c/(2*K))
    change d ≤ c/(2*K) at h
    have hh := mul_le_mul_of_nonneg_left h hK.le
    have he : K*(c/(2*K))=c/2 := by field_simp
    rwa [he] at hh
  let D := (n.factorial:ℝ)*(32*K/c)/d^n
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D,hD,?_⟩
  intro σ t hσ hσ2
  let X : ℝ := (|t|+2)
  let P : ℝ := X^ε
  have hX : 1 ≤ X := by dsimp [X]; linarith [abs_nonneg t]
  have hX0 : 0 < X := by linarith
  have hP : 1 ≤ P := Real.one_le_rpow hX hε.le
  have hlow : c*(|t|+2)/P ≤ ‖poleRemovedL (1:DirichletCharacter ℂ 1) (σ+I*t)‖ := hl σ t hσ hσ2
  have hbound : ∀ w∈Metric.closedBall ((σ:ℂ)+I*t) (d/P^2),
      ‖deriv (poleRemovedL (1:DirichletCharacter ℂ 1)) w‖ ≤ K*(|t|+2)*P := by
    intro w hw
    obtain ⟨hre,hnorm⟩ := near_strip_geometry hσ hσ2 hP hd.le hd1 hdε hw
    have h := hb w hre
    calc
      _ ≤ K₀*(‖w‖+2)*(‖w‖+2)^ε := h
      _ ≤ K₀*(3*X)*(3*X)^ε := by gcongr
      _ = K*(|t|+2)*P := by rw [Real.mul_rpow (by norm_num) hX0.le]; dsimp [K,P,X]; ring
  have hh := logRiesz_power_bound n hP (by positivity : 0 < |t|+2) hc hK hd hd1 hKd (by simpa using hσ)
    (fun w _ => (poleRemovedL_differentiable (1:DirichletCharacter ℂ 1)).analyticAt w) hbound hlow
  have he : ε*(2*n+2:ℕ)=1/2 := by
    dsimp [ε]
    push_cast
    field_simp
    ring
  have hpow : P^(2*n+2)=X^(1/2:ℝ) := by
    dsimp [P]
    rw [←Real.rpow_mul_natCast hX0.le,he]
  simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,Complex.I_im,
    zero_mul,one_mul,zero_add] at hh
  change ‖iteratedDeriv n (logRiesz (poleRemovedL (1:DirichletCharacter ℂ 1))) (σ+I*t)‖ ≤ D*P^(2*n+2)/(|t|+2)^2 at hh
  rw [hpow] at hh
  apply hh.trans_eq
  dsimp [X]
  rw [Real.rpow_neg (by positivity : 0 ≤ |t|+2)]
  have ht : (|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2 := by
    rw [←Real.rpow_add (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
    norm_num
  field_simp
  rw [←ht]
lemma primitive_logRiesz_bound (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        ‖iteratedDeriv n (logRiesz (poleRemovedL χ)) (σ+I*t)‖ ≤
          D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)) := by
  obtain ⟨D₀,hD₀,h₀⟩ := nonprincipal_logRiesz_bound n
  obtain ⟨D₁,hD₁,h₁⟩ := principal_logRiesz_bound n
  refine ⟨max D₀ D₁,lt_of_lt_of_le hD₀ (le_max_left _ _),?_⟩
  intro q _ χ hχp σ t hσ hσ2
  have hq : 1 ≤ ((q:ℝ)+2)^(1/2:ℝ) := Real.one_le_rpow (by linarith [Nat.cast_nonneg (α:=ℝ) q]) (by norm_num)
  by_cases hχ : χ=1
  · subst χ
    have hq1 : q=1 := by simpa [DirichletCharacter.IsPrimitive,DirichletCharacter.conductor_one] using hχp.symm
    subst q
    have hq' : 1 ≤ ((1:ℝ)+2)^(1/2:ℝ) := by simpa only [Nat.cast_one] using hq
    have hb := h₁ σ t hσ hσ2
    apply hb.trans
    have hc : D₁ ≤ max D₀ D₁*((1:ℝ)+2)^(1/2:ℝ) := by
      calc
        D₁ ≤ max D₀ D₁ := le_max_right _ _
        _ ≤ _ := le_mul_of_one_le_right (le_trans hD₀.le (le_max_left _ _)) hq'
    simpa only [Nat.cast_one] using mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (|t|+2)^(-(3/2:ℝ)))
  · have hb := h₀ q χ hχp hχ σ t hσ hσ2
    simp only [poleRemovedL,hχ,ite_false]
    apply hb.trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)
lemma logRiesz_poleRemoved_analyticAt {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 ≤ s.re) : AnalyticAt ℂ (logRiesz (poleRemovedL χ)) s := by
  have h₀ : s≠0 := by intro h; simp [h] at hs; norm_num at hs
  have h₁ : s+1≠0 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  exact (primeLogDerivativeRegular_analyticAt χ (poleRemovedL_ne_zero χ hs)).div
    (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero h₀ h₁)
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
lemma analyticAt_iteratedDeriv_local {f : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ f z) (n : ℕ) :
    AnalyticAt ℂ (iteratedDeriv n f) z := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv
lemma vertical_contDiff {f : ℂ → ℂ} {z a : ℂ}
    (hf : ∀ t : ℝ, AnalyticAt ℂ f (z+a*t)) :
    ContDiff ℝ ⊤ (fun t : ℝ => f (z+a*t)) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  have hr : ContDiffAt ℝ ⊤ (fun t : ℝ => (t:ℂ)) t := Complex.ofRealCLM.contDiff.contDiffAt
  exact ((hf t).contDiffAt.restrict_scalars ℝ).comp t
    (contDiffAt_const.add (contDiffAt_const.mul hr))
lemma vertical_iteratedDeriv {f : ℂ → ℂ} {z a : ℂ}
    (hf : ∀ t : ℝ, AnalyticAt ℂ f (z+a*t)) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => f (z+a*t)) =
      fun t : ℝ => a^n * iteratedDeriv n f (z+a*t) := by
  induction n with
  | zero => ext t; simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext t
    have ha : HasDerivAt (fun t : ℝ => z+a*t) a t := by
      convert (((hasDerivAt_id (t:ℂ)).const_mul a).const_add z).comp_ofReal using 1 <;> simp
    have hd := ((analyticAt_iteratedDeriv_local (hf t) n).differentiableAt.hasDerivAt.comp t ha).const_mul (a^n)
    rw [iteratedDeriv_succ]
    simpa only [Function.comp_def,pow_succ,mul_assoc,mul_comm,mul_left_comm] using hd.deriv
noncomputable def decayMajorant (t : ℝ) : ℝ := (1+|t|)^(-(3/2:ℝ))
lemma decayMajorant_integrable : Integrable decayMajorant := by
  change Integrable (fun t : ℝ => (1+|t|)^(-(3/2:ℝ)))
  simpa only [Real.norm_eq_abs] using
    (integrable_one_add_norm (E:=ℝ) (by norm_num : (Module.finrank ℝ ℝ:ℝ) < 3/2))
lemma integrable_of_decay_bound {g : ℝ → ℂ} {M : ℝ} (hg : Continuous g)
    (hb : ∀ t, ‖g t‖ ≤ M*decayMajorant t) : Integrable g := by
  exact (decayMajorant_integrable.const_mul M).mono' hg.aestronglyMeasurable (Filter.Eventually.of_forall hb)
lemma integral_norm_le_of_decay_bound {g : ℝ → ℂ} {M : ℝ} (hg : Continuous g)
    (hb : ∀ t, ‖g t‖ ≤ M*decayMajorant t) :
    ∫ t, ‖g t‖ ≤ M*(∫ t, decayMajorant t) := by
  rw [←integral_const_mul]
  exact integral_mono (integrable_of_decay_bound hg hb).norm
    (decayMajorant_integrable.const_mul M) hb
lemma fourierInv_decay {g : ℝ → ℂ} (hg : ContDiff ℝ ⊤ g)
    (hi : ∀ n : ℕ, Integrable (iteratedDeriv n g)) (n : ℕ) {M u : ℝ}
    (hb : (∫ t, ‖iteratedDeriv n g t‖) ≤ M) (hu : 0 < |u|) :
    ‖𝓕⁻ g u‖ ≤ M/|u|^n := by
  have he := congrFun (Real.fourier_iteratedDeriv (N:=⊤) (hg.of_le le_top) (fun n _ => hi n) (n:=n) (by simp)) (-u)
  have hn := VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
    (innerₗ ℝ) (iteratedDeriv n g) (-u)
  change ‖𝓕 (iteratedDeriv n g) (-u)‖ ≤ _ at hn
  have hn' := hn.trans hb
  rw [he,norm_smul,norm_pow] at hn'
  have hc : ‖(2:ℂ)*Real.pi*I*(-u)‖=2*Real.pi*|u| := by
    simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  simp only [Complex.ofReal_neg] at hn'
  rw [hc] at hn'
  rw [Real.fourierInv_eq_fourier_neg]
  apply (le_div_iff₀ (pow_pos hu n)).mpr
  have hπ : (1:ℝ) ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  have hpow : |u|^n ≤ (2*Real.pi*|u|)^n := by
    gcongr
    exact le_mul_of_one_le_left hu.le hπ
  nlinarith [mul_le_mul_of_nonneg_right hpow (norm_nonneg (𝓕 g (-u)))]
open Complex Real Set MeasureTheory Filter Topology
lemma mellinInv_const_mul (σ : ℝ) (f : ℂ → ℂ) (a : ℂ) (x : ℝ) :
    mellinInv σ (fun s => a*f s) x=a*mellinInv σ f x := by
  simp [mellinInv,smul_eq_mul,Complex.real_smul,mul_left_comm,integral_const_mul,mul_assoc]
lemma mellinInv_term_riesz {σ y : ℝ} (hσ : 1≤σ) (hy : 0<y)
    (a : ℕ → ℂ) (n : ℕ) :
    mellinInv σ (fun s => LSeries.term a s n/(s*(s+1))) y=
      if n=0 then 0 else a n*rieszKernel ((n:ℝ)*y) := by
  by_cases hn : n=0
  · simp [hn,mellinInv]
  rw [if_neg hn]
  have hi := rieszKernel_mellinInv hσ (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hy)
  rw [←hi]
  simp only [mellinInv,LSeries.term_of_ne_zero hn,smul_eq_mul,Complex.real_smul]
  rw [mul_left_comm (a n) ((1/(2*π):ℝ):ℂ)]
  congr 1
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg n) hy.le]
  simp only [Complex.ofReal_natCast,Complex.cpow_neg]
  ring
lemma riesz_inverse_integrand_norm {σ y : ℝ} (hy : 0<y) (a : ℕ → ℂ) (n : ℕ) (t : ℝ) :
    ‖(y:ℂ)^(-((σ:ℂ)+t*I))*(LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖=
      (y^(-σ)*‖LSeries.term a (σ:ℂ) n‖)*‖1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))‖ := by
  simp only [norm_mul,norm_div,norm_one,Complex.norm_cpow_eq_rpow_re_of_pos hy,
    Complex.neg_re,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero,LSeries.norm_term_eq]
  ring
lemma riesz_inverse_integrand_summable {σ y : ℝ} (hσ : 1≤σ) (hy : 0<y)
    (a : ℕ → ℂ) (ha : LSeriesSummable a (σ:ℂ)) :
    (∀ n : ℕ, Integrable (fun t : ℝ => (y:ℂ)^(-((σ:ℂ)+t*I))*
        (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))))) ∧
    Summable (fun n : ℕ => ∫ t : ℝ, ‖(y:ℂ)^(-((σ:ℂ)+t*I))*
        (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖) := by
  have hc (n : ℕ) : Continuous (fun t : ℝ => (y:ℂ)^(-((σ:ℂ)+t*I))*
      (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))) := by
    have hz (t : ℝ) : (σ:ℂ)+t*I≠0 := by
      intro hh; have := congrArg Complex.re hh; simp at this; linarith
    have hz1 (t : ℝ) : (σ:ℂ)+t*I+1≠0 := by
      intro hh; have := congrArg Complex.re hh; simp at this; linarith
    have hd : Continuous (fun t : ℝ => ((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)) := by fun_prop
    have he : Continuous (fun t : ℝ => -((σ:ℂ)+t*I)) := by fun_prop
    apply (he.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hy.ne'))).mul
    apply Continuous.div _ hd (fun t => mul_ne_zero (hz t) (hz1 t))
    by_cases hn : n=0
    · simpa [hn] using (continuous_const : Continuous (fun _t : ℝ => (0:ℂ)))
    · simp only [LSeries.term_of_ne_zero hn]
      apply continuous_const.div
      · exact (show Continuous (fun t : ℝ => (σ:ℂ)+t*I) by fun_prop).const_cpow
          (.inl (Nat.cast_ne_zero.mpr hn))
      · intro t; exact Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr hn))
  have hnorm (n : ℕ) : Integrable (fun t : ℝ => ‖(y:ℂ)^(-((σ:ℂ)+t*I))*
      (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖) := by
    simp_rw [riesz_inverse_integrand_norm hy]
    exact (rieszDenominator_verticalIntegrable hσ).norm.const_mul _
  refine ⟨fun n => (integrable_norm_iff (hc n).aestronglyMeasurable).mp (hnorm n), ?_⟩
  simp_rw [riesz_inverse_integrand_norm hy,integral_const_mul]
  exact (ha.norm.mul_left (y^(-σ))).mul_right _
lemma mellinInv_LSeries_riesz {σ y : ℝ} (hσ : 1≤σ) (hy : 0<y)
    (a : ℕ → ℂ) (ha : LSeriesSummable a (σ:ℂ)) :
    mellinInv σ (fun s => LSeries a s/(s*(s+1))) y=
      ∑' n : ℕ, if n=0 then 0 else a n*rieszKernel ((n:ℝ)*y) := by
  obtain ⟨hi,hs⟩ := riesz_inverse_integrand_summable hσ hy a ha
  have he := integral_tsum_of_summable_integral_norm hi hs
  simp only [mellinInv,smul_eq_mul,Complex.real_smul]
  simp only [LSeries,←tsum_div_const,←tsum_mul_left]
  rw [←he,←tsum_mul_left]
  apply tsum_congr
  intro n
  exact mellinInv_term_riesz hσ hy a n
noncomputable def rieszSum (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n*(1-(n:ℂ)/(x:ℂ))
lemma rieszKernel_tsum_eq {x : ℝ} (hx : 0<x) (a : ℕ → ℂ) :
    (∑' n : ℕ, if n=0 then 0 else a n*rieszKernel ((n:ℝ)*(1/x)))=rieszSum a x := by
  classical
  rw [tsum_eq_sum (s:=Finset.Ioc 0 ⌊x⌋₊)]
  · apply Finset.sum_congr rfl
    intro n hn
    obtain ⟨hn0,hnx⟩ := Finset.mem_Ioc.mp hn
    have hn0' : (0:ℝ)<n := by exact_mod_cast hn0
    have hnx' : (n:ℝ)≤x := (Nat.le_floor_iff hx.le).mp hnx
    have hm0 : 0<(n:ℝ)*(1/x) := mul_pos hn0' (one_div_pos.mpr hx)
    have hm1 : (n:ℝ)*(1/x)≤1 := by rw [mul_one_div]; exact (div_le_one hx).mpr hnx'
    rw [if_neg (by omega : n≠0),rieszKernel,
      Set.indicator_of_mem (show (n:ℝ)*(1/x)∈Ioc (0:ℝ) 1 from ⟨hm0,hm1⟩)]
    push_cast
    ring
  · intro n hn
    by_cases hn0 : n=0
    · simp [hn0]
    have hnx : x<(n:ℝ) := by
      have hnot : ¬n≤⌊x⌋₊ := by intro h; exact hn (Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hn0,h⟩)
      exact lt_of_not_ge (fun h => hnot ((Nat.le_floor_iff hx.le).mpr h))
    have hm1 : ¬(n:ℝ)*(1/x)≤1 := by rw [mul_one_div]; exact not_le.mpr ((lt_div_iff₀ hx).mpr (by simpa using hnx))
    rw [if_neg hn0,rieszKernel,
      Set.indicator_of_notMem (show (n:ℝ)*(1/x)∉Ioc (0:ℝ) 1 from fun h => hm1 h.2),mul_zero]
lemma rieszSum_mellinInv {σ x : ℝ} (hσ : 1≤σ) (hx : 0<x)
    (a : ℕ → ℂ) (ha : LSeriesSummable a (σ:ℂ)) :
    mellinInv σ (fun s => LSeries a s/(s*(s+1))) (1/x)=rieszSum a x := by
  rw [mellinInv_LSeries_riesz hσ (one_div_pos.mpr hx) a ha,rieszKernel_tsum_eq hx]
open Complex Real Set MeasureTheory Filter Topology
noncomputable def poleRieszKernel (y : ℝ) : ℂ :=
  (1/2:ℂ)*((y:ℂ)^(-1:ℂ)*rieszKernel y-rieszKernel y)
lemma hasMellin_poleRieszKernel {s : ℂ} (hs : 1<s.re) :
    HasMellin poleRieszKernel s (1/((s-1)*s*(s+1))) := by
  have h₀ := hasMellin_rieszKernel (s:=s) (by linarith)
  have h₁ := hasMellin_rieszKernel (s:=s+(-1)) (by simp; linarith)
  have hshift : MellinConvergent (fun t : ℝ => (t:ℂ)^(-1:ℂ) • rieszKernel t) s :=
    MellinConvergent.cpow_smul.mpr h₁.1
  have hm := mellin_cpow_smul rieszKernel s (-1)
  have hh := hasMellin_sub hshift h₀.1
  rw [hm,h₁.2,h₀.2] at hh
  have hhalf := hasMellin_const_smul hh.1 (1/2:ℂ)
  rw [hh.2] at hhalf
  have he : (1/2:ℂ) • (1/((s+-1)*(s+-1+1))-1/(s*(s+1)))=
      1/((s-1)*s*(s+1)) := by
    have hs0 : s≠0 := by intro h; simp [h] at hs; norm_num at hs
    have hs1 : s-1≠0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
    have hs2 : s+1≠0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
    rw [show s+-1+1=s by ring,←sub_eq_add_neg]
    simp only [smul_eq_mul]
    field_simp [hs0,hs1,hs2]
    ring
  rw [he] at hhalf
  change HasMellin (fun t : ℝ => (1/2:ℂ)*((t:ℂ)^(-1:ℂ)*rieszKernel t-rieszKernel t)) s _
  simpa only [smul_eq_mul] using hhalf
lemma poleRieszKernel_continuousAt {y : ℝ} (hy : 0<y) :
    ContinuousAt poleRieszKernel y := by
  apply continuousAt_const.mul
  apply ContinuousAt.sub _ (rieszKernel_continuousAt hy)
  apply ContinuousAt.mul _ (rieszKernel_continuousAt hy)
  simp only [Complex.cpow_neg_one]
  have hr : ContinuousAt (fun t : ℝ => (t:ℂ)) y := Complex.continuous_ofReal.continuousAt
  exact hr.inv₀ (Complex.ofReal_ne_zero.mpr hy.ne')
lemma poleRiesz_verticalIntegrable {σ : ℝ} (hσ : 1<σ) :
    VerticalIntegrable (fun s : ℂ => 1/((s-1)*s*(s+1))) σ := by
  have hn (t : ℝ) : ((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)≠0 := by
    apply mul_ne_zero
    · apply mul_ne_zero
      · intro h; have := congrArg Complex.re h; simp at this; linarith
      · intro h; have := congrArg Complex.re h; simp at this; linarith
    · intro h; have := congrArg Complex.re h; simp at this; linarith
  have hc : Continuous (fun t : ℝ => 1/(((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))) :=
    continuous_const.div (by fun_prop) hn
  apply ((rieszDenominator_verticalIntegrable hσ.le).norm.const_mul (1/(σ-1))).mono'
    hc.aestronglyMeasurable
  filter_upwards [] with t
  rw [norm_div,norm_one,norm_mul,norm_mul]
  have hl : σ-1 ≤ ‖(σ:ℂ)+t*I-1‖ := by simpa using Complex.re_le_norm ((σ:ℂ)+t*I-1)
  have hn0 : 0<‖(σ:ℂ)+t*I-1‖ := lt_of_lt_of_le (by linarith) hl
  have hh : 1/‖(σ:ℂ)+t*I-1‖ ≤ 1/(σ-1) := one_div_le_one_div_of_le (by linarith) hl
  simpa only [norm_div,norm_one,norm_mul,div_eq_mul_inv,mul_inv_rev,norm_inv,mul_assoc,mul_comm,mul_left_comm,one_mul,mul_one]
    using mul_le_mul_of_nonneg_right hh (norm_nonneg (1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))))
lemma poleRiesz_mellinInv {σ y : ℝ} (hσ : 1<σ) (hy : 0<y) :
    mellinInv σ (fun s : ℂ => 1/((s-1)*s*(s+1))) y=poleRieszKernel y := by
  have hm (t : ℝ) : mellin poleRieszKernel (σ+t*I)=1/((σ+t*I-1)*(σ+t*I)*(σ+t*I+1)) :=
    (hasMellin_poleRieszKernel (by simpa using hσ)).2
  have hf : VerticalIntegrable (mellin poleRieszKernel) σ := by
    unfold VerticalIntegrable
    simp_rw [hm]
    exact poleRiesz_verticalIntegrable hσ
  rw [←mellinInv_mellin_eq σ poleRieszKernel hy
    (hasMellin_poleRieszKernel (by simpa using hσ)).1 hf (poleRieszKernel_continuousAt hy)]
  simp only [mellinInv,hm]
lemma poleRieszKernel_inv {x : ℝ} (hx : 1≤x) :
    poleRieszKernel (1/x)=((x/2-1+1/(2*x):ℝ):ℂ) := by
  have hx0 : 0<x := by linarith
  have hy : 0<1/x := one_div_pos.mpr hx0
  have hy1 : 1/x≤1 := (div_le_one hx0).mpr hx
  rw [poleRieszKernel,rieszKernel_eq_max hy,max_eq_left (by linarith : 0≤1-1/x)]
  simp only [Complex.cpow_neg_one,Complex.ofReal_div,Complex.ofReal_one,inv_div,div_one,
    Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat]
  have hn : (x:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hx0.ne'
  field_simp
  ring
lemma mellinInv_integrable {σ y : ℝ} (hy : 0<y) {f : ℂ → ℂ}
    (hf : VerticalIntegrable f σ) :
    Integrable (fun t : ℝ => (y:ℂ)^(-((σ:ℂ)+t*I))*f ((σ:ℂ)+t*I)) := by
  have he : Continuous (fun t : ℝ => -((σ:ℂ)+t*I)) := by fun_prop
  have hc := he.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hy.ne'))
  apply (hf.norm.const_mul (y^(-σ))).mono' (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards [] with t
  change ‖(y:ℂ)^(-((σ:ℂ)+t*I))*f ((σ:ℂ)+t*I)‖ ≤ y^(-σ)*‖f ((σ:ℂ)+t*I)‖
  simp only [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hy,Complex.neg_re,
    Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    mul_zero,zero_mul,sub_self,add_zero,le_refl]
lemma mellinInv_add_of_verticalIntegrable {σ y : ℝ} (hy : 0<y) {f g : ℂ → ℂ}
    (hf : VerticalIntegrable f σ) (hg : VerticalIntegrable g σ) :
    mellinInv σ (fun s => f s+g s) y=mellinInv σ f y+mellinInv σ g y := by
  simp only [mellinInv,smul_eq_mul,Complex.real_smul,mul_add]
  rw [integral_add (mellinInv_integrable hy hf) (mellinInv_integrable hy hg),mul_add]
open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform
end LargePrimeGaps
end OAI
-- RieszDecay
namespace OAI
namespace LargePrimeGaps
open Complex Real Set MeasureTheory Filter Topology
open Complex Filter Topology
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform
noncomputable def logRieszVertical {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (σ t : ℝ) : ℂ := logRiesz (poleRemovedL χ) (σ+2*π*t*I)
lemma logRieszVertical_contDiff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1≤σ) : ContDiff ℝ ⊤ (logRieszVertical χ σ) := by
  have h : ∀ t : ℝ, AnalyticAt ℂ (logRiesz (poleRemovedL χ)) ((σ:ℂ)+(2*π*I)*(t:ℂ)) := by
    intro t
    apply logRiesz_poleRemoved_analyticAt
    simpa using hσ
  convert vertical_contDiff h using 1
  ext t
  dsimp [logRieszVertical]
  congr 1
  ring
lemma logRieszVertical_iteratedDeriv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1≤σ) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (logRieszVertical χ σ) t=
      ((2:ℂ)*π*I)^n*iteratedDeriv n (logRiesz (poleRemovedL χ)) (σ+2*π*t*I) := by
  have h : ∀ t : ℝ, AnalyticAt ℂ (logRiesz (poleRemovedL χ)) ((σ:ℂ)+(2*π*I)*(t:ℂ)) := by
    intro t
    apply logRiesz_poleRemoved_analyticAt
    simpa using hσ
  have he : logRieszVertical χ σ=(fun t : ℝ => logRiesz (poleRemovedL χ) ((σ:ℂ)+(2*π*I)*(t:ℂ))) := by
    ext t
    dsimp [logRieszVertical]
    congr 1
    ring
  simpa only [he,mul_assoc,mul_comm,mul_left_comm] using congrFun (vertical_iteratedDeriv h n) t
lemma logRieszVertical_bound (n : ℕ) :
    ∃ D : ℝ, 0<D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ σ t : ℝ, 1≤σ → σ≤2 →
        ‖iteratedDeriv n (logRieszVertical χ σ) t‖ ≤
          (D*((q:ℝ)+2)^(1/2:ℝ))*decayMajorant t := by
  obtain ⟨D,hD,hb⟩ := primitive_logRiesz_bound n
  refine ⟨(2*π)^n*D,by positivity,?_⟩
  intro q _ χ hp σ t hσ hσ2
  have he : (σ:ℂ)+2*π*t*I=(σ:ℂ)+I*((2*π*t:ℝ):ℂ) := by push_cast; ring
  rw [logRieszVertical_iteratedDeriv χ hσ,norm_mul,norm_pow,he]
  have hc : ‖(2:ℂ)*π*I‖=2*π := by simp [abs_of_pos pi_pos]
  rw [hc]
  have ht : (|2*π*t|+2)^(-(3/2:ℝ)) ≤ decayMajorant t := by
    dsimp [decayMajorant]
    apply Real.rpow_le_rpow_of_nonpos (by positivity)
    · rw [abs_mul,abs_mul,abs_of_pos pi_pos]
      norm_num
      nlinarith [abs_nonneg t,pi_gt_three]
    · norm_num
  calc
    _ ≤ (2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*(|2*π*t|+2)^(-(3/2:ℝ))) :=
      mul_le_mul_of_nonneg_left (hb q χ hp σ (2*π*t) hσ hσ2) (by positivity)
    _ ≤ (2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*decayMajorant t) := by gcongr
    _ = _ := by ring
lemma logRieszVertical_integrable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) {σ : ℝ} (hσ : 1≤σ) (hσ2 : σ≤2) (n : ℕ) :
    Integrable (iteratedDeriv n (logRieszVertical χ σ)) := by
  obtain ⟨D,hD,hb⟩ := logRieszVertical_bound n
  exact integrable_of_decay_bound
    ((logRieszVertical_contDiff χ hσ).continuous_iteratedDeriv n (by simp))
    (hb q χ hp σ · hσ hσ2)
lemma logRiesz_mellinInv_bound (n : ℕ) :
    ∃ D : ℝ, 0<D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ σ x : ℝ, 1≤σ → σ≤2 → 1<x →
        ‖mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)‖ ≤
          D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(Real.log x)^n := by
  obtain ⟨D,hD,hb⟩ := logRieszVertical_bound n
  let J : ℝ := ∫ t, decayMajorant t
  refine ⟨D*(|J|+1),by dsimp [J]; positivity,?_⟩
  intro q _ χ hp σ x hσ hσ2 hx
  have hx0 : 0<x := by linarith
  have hlog : 0<Real.log x := Real.log_pos hx
  have hi := logRieszVertical_integrable χ hp hσ hσ2
  have hg := logRieszVertical_contDiff χ hσ
  have hb' : (∫ t, ‖iteratedDeriv n (logRieszVertical χ σ) t‖) ≤ D*((q:ℝ)+2)^(1/2:ℝ)*J :=
    integral_norm_le_of_decay_bound (hg.continuous_iteratedDeriv n (by simp)) (hb q χ hp σ · hσ hσ2)
  have hf := fourierInv_decay hg hi n hb' (u:=Real.log x) (by rwa [abs_of_pos hlog])
  rw [mellinInv_eq_fourierInv σ _ (one_div_pos.mpr hx0),norm_smul,
    Complex.norm_cpow_eq_rpow_re_of_pos (one_div_pos.mpr hx0)]
  have he : -(Real.log (1/x))=Real.log x := by simp
  rw [he]
  change (1/x)^(-σ)*‖𝓕⁻ (logRieszVertical χ σ) (Real.log x)‖ ≤ _
  rw [one_div,Real.inv_rpow hx0.le,←Real.rpow_neg hx0.le,neg_neg]
  have hJ : J ≤ |J|+1 := by linarith [le_abs_self J]
  have hfac : 0≤ D*((q:ℝ)+2)^(1/2:ℝ) := by positivity
  calc
    _ ≤ x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*J/|Real.log x|^n) := mul_le_mul_of_nonneg_left hf (by positivity)
    _ ≤ x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*(|J|+1)/(Real.log x)^n) := by
      rw [abs_of_pos hlog]
      gcongr
    _ = _ := by ring
open Complex Real Set MeasureTheory Filter Topology
noncomputable def primeCoefficients {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ (n:ZMod q)*(ArithmeticFunction.vonMangoldt n:ℂ)
noncomputable def characterMain {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ := by
  classical
  exact if χ=1 then 1 else 0
lemma characterMain_norm_le {q : ℕ} (χ : DirichletCharacter ℂ q) : ‖characterMain χ‖≤1 := by
  unfold characterMain
  split_ifs <;> norm_num
lemma primeCoefficients_summable {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1<s.re) :
    LSeriesSummable (primeCoefficients χ) s := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
lemma primeCoefficients_norm_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖primeCoefficients χ n‖≤Real.log n := by
  rw [primeCoefficients,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)).trans
    ArithmeticFunction.vonMangoldt_le_log
lemma primeRiesz_identity {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1<s.re) :
    LSeries (primeCoefficients χ) s/(s*(s+1))=
      logRiesz (poleRemovedL χ) s+characterMain χ*(1/((s-1)*s*(s+1))) := by
  have he := primeLogDerivativeRegular_eq χ hs
  change primeLogDerivativeRegular χ s=LSeries (primeCoefficients χ) s-_ at he
  have hlog : logRiesz (poleRemovedL χ) s=primeLogDerivativeRegular χ s/(s*(s+1)) := rfl
  have hs0 : s≠0 := by intro h; simp [h] at hs; norm_num at hs
  have hs1 : s-1≠0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hs2 : s+1≠0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  rw [hlog,he,characterMain]
  split_ifs <;> field_simp <;> ring
lemma logRiesz_verticalIntegrable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) {σ : ℝ} (hσ : 1≤σ) (hσ2 : σ≤2) :
    VerticalIntegrable (logRiesz (poleRemovedL χ)) σ := by
  have hπ : (2*π:ℝ)≠0 := by positivity
  have hi := (logRieszVertical_integrable χ hp hσ hσ2 0).comp_mul_left' (inv_ne_zero hπ)
  simp only [iteratedDeriv_zero] at hi
  have he : (fun t : ℝ => logRieszVertical χ σ ((2*π)⁻¹*t))=
      (fun t : ℝ => logRiesz (poleRemovedL χ) (σ+t*I)) := by
    ext t
    dsimp [logRieszVertical]
    congr 1
    push_cast
    field_simp
  rwa [he] at hi
lemma primeRiesz_mellinInv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) {σ x : ℝ} (hσ : 1<σ) (hσ2 : σ≤2) (hx : 0<x) :
    mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)=
      rieszSum (primeCoefficients χ) x-characterMain χ*poleRieszKernel (1/x) := by
  have he : rieszSum (primeCoefficients χ) x=
      mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)+characterMain χ*poleRieszKernel (1/x) := by
    rw [←rieszSum_mellinInv hσ.le hx _ (primeCoefficients_summable χ (by simpa using hσ))]
    calc
      _ = mellinInv σ (fun s => logRiesz (poleRemovedL χ) s+
          characterMain χ*(1/((s-1)*s*(s+1)))) (1/x) := by
        unfold mellinInv
        congr 1
        apply integral_congr_ae
        filter_upwards [] with t
        rw [primeRiesz_identity χ (by simpa using hσ)]
      _ = mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)+
          mellinInv σ (fun s => characterMain χ*(1/((s-1)*s*(s+1)))) (1/x) :=
        mellinInv_add_of_verticalIntegrable (one_div_pos.mpr hx)
          (logRiesz_verticalIntegrable χ hp hσ.le hσ2) ((poleRiesz_verticalIntegrable hσ).const_mul _)
      _ = _ := by rw [mellinInv_const_mul,poleRiesz_mellinInv hσ (one_div_pos.mpr hx)]
  linear_combination -he
lemma primeRiesz_error_bound (n : ℕ) :
    ∃ D : ℝ, 0<D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ σ x : ℝ, 1<σ → σ≤2 → 1<x →
        ‖rieszSum (primeCoefficients χ) x-characterMain χ*(x:ℂ)/2‖ ≤
          D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(Real.log x)^n+1 := by
  obtain ⟨D,hD,hb⟩ := logRiesz_mellinInv_bound n
  refine ⟨D,hD,?_⟩
  intro q _ χ hp σ x hσ hσ2 hx
  have he := primeRiesz_mellinInv χ hp hσ hσ2 (by linarith : 0<x)
  rw [poleRieszKernel_inv hx.le] at he
  have he' : rieszSum (primeCoefficients χ) x-characterMain χ*(x:ℂ)/2=
      mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)+characterMain χ*((-1+1/(2*x):ℝ):ℂ) := by
    push_cast at he ⊢
    linear_combination -he
  rw [he']
  apply (norm_add_le _ _).trans
  apply add_le_add (hb q χ hp σ x hσ.le hσ2 hx)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have ht : |-1+1/(2*x)|≤1 := by
    rw [abs_le]
    have hx0 : 0<x := by linarith
    have ht0 : 0≤1/(2*x) := by positivity
    have ht1 : 1/(2*x)≤1 := (div_le_one (by positivity)).mpr (by linarith)
    constructor <;> linarith
  exact (mul_le_mul (characterMain_norm_le χ) ht (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
open Complex Real Set MeasureTheory Filter Topology
noncomputable def weightedPrefix (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n∈Finset.Ioc 0 ⌊x⌋₊, ((x-(n:ℝ):ℝ):ℂ)*a n
lemma weightedPrefix_difference {x h : ℝ} (hh : 0≤h) (a : ℕ → ℂ) :
    weightedPrefix a (x+h)-weightedPrefix a x=
      (h:ℂ)*(∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n)+
      ∑ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n := by
  classical
  have hfloor : ⌊x⌋₊≤⌊x+h⌋₊ := Nat.floor_mono (by linarith)
  have he : Finset.Ioc 0 ⌊x+h⌋₊=Finset.Ioc 0 ⌊x⌋₊ ∪ Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊ := by
    ext n
    simp only [Finset.mem_Ioc,Finset.mem_union]
    omega
  have hd : Disjoint (Finset.Ioc 0 ⌊x⌋₊) (Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊) := by
    rw [Finset.disjoint_left]
    intro n h₁ h₂
    simp only [Finset.mem_Ioc] at h₁ h₂
    omega
  unfold weightedPrefix
  rw [he,Finset.sum_union hd]
  have hs : (∑ n∈Finset.Ioc 0 ⌊x⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n)=
      (h:ℂ)*(∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n)+
      ∑ n∈Finset.Ioc 0 ⌊x⌋₊, ((x-(n:ℝ):ℝ):ℂ)*a n := by
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    push_cast
    ring
  rw [hs]
  ring
lemma weightedPrefix_tail_bound {x h L : ℝ} (hx : 0≤x) (hh : 0≤h) (hL : 0≤L)
    (a : ℕ → ℂ) (ha : ∀ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, ‖a n‖≤L) :
    ‖∑ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n‖ ≤ (h+1)*(h*L) := by
  have hfloor : ⌊x⌋₊≤⌊x+h⌋₊ := Nat.floor_mono (by linarith)
  have hn (n : ℕ) (hn : n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊) :
      0≤x+h-(n:ℝ) ∧ x+h-(n:ℝ)≤h := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ioc.mp hn
    have hlo : x<(n:ℝ) := by
      have hn' : (⌊x⌋₊:ℝ)+1≤n := by exact_mod_cast h₁
      linarith [Nat.lt_floor_add_one x]
    have hup : (n:ℝ)≤x+h := (Nat.le_floor_iff (by linarith)).mp h₂
    constructor <;> linarith
  have hc : ((Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ) ≤ h+1 := by
    rw [Nat.card_Ioc,Nat.cast_sub hfloor]
    have hlo := Nat.lt_floor_add_one x
    have hup := Nat.floor_le (by linarith : 0≤x+h)
    linarith
  calc
    _ ≤ ∑ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, ‖((x+h-(n:ℝ):ℝ):ℂ)*a n‖ := norm_sum_le _ _
    _ ≤ ∑ _n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, h*L := by
      apply Finset.sum_le_sum
      intro n hn'
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn n hn').1]
      exact mul_le_mul (hn n hn').2 (ha n hn') (norm_nonneg _) hh
    _ = ((Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ)*(h*L) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (mul_nonneg hh hL)
lemma prefix_unsmoothing {x h L : ℝ} (hx : 0≤x) (hh : 0<h) (hL : 0≤L)
    (a : ℕ → ℂ) (δ : ℂ) (ha : ∀ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, ‖a n‖≤L) :
    ‖(∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n)-δ*(x:ℂ)‖ ≤
      (‖weightedPrefix a (x+h)-δ*((x+h:ℝ):ℂ)^2/2‖+
        ‖weightedPrefix a x-δ*(x:ℂ)^2/2‖)/h+(h+1)*L+‖δ‖*h/2 := by
  let T := ∑ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n
  let E (y : ℝ) := weightedPrefix a y-δ*(y:ℂ)^2/2
  have he : (h:ℂ)*((∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n)-δ*(x:ℂ))=
      (E (x+h)-E x)-T+δ*(h:ℂ)^2/2 := by
    have hd := weightedPrefix_difference (x:=x) hh.le a
    change weightedPrefix a (x+h)-weightedPrefix a x = _+T at hd
    dsimp [E]
    push_cast
    linear_combination -hd
  have hn : h*‖(∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n)-δ*(x:ℂ)‖ ≤
      (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2 := by
    calc
      _ = ‖(h:ℂ)*((∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n)-δ*(x:ℂ))‖ := by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
      _ = ‖(E (x+h)-E x)-T+δ*(h:ℂ)^2/2‖ := congrArg norm he
      _ ≤ ‖E (x+h)-E x‖+‖T‖+‖δ*(h:ℂ)^2/2‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2 := by
        have hT : ‖T‖≤(h+1)*(h*L) := weightedPrefix_tail_bound hx hh.le hL a ha
        have hδ : ‖δ*(h:ℂ)^2/2‖=‖δ‖*h^2/2 := by
          simp [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
        rw [hδ]
        exact add_le_add (add_le_add (norm_sub_le _ _) hT) le_rfl
  have hd : h*((‖E (x+h)‖+‖E x‖)/h+(h+1)*L+‖δ‖*h/2)=
      (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2 := by field_simp
  dsimp [E] at hn hd
  apply (mul_le_mul_iff_left₀ hh).mp
  rw [mul_comm _ h, mul_comm _ h, hd]
  exact hn
open Complex Real Set MeasureTheory Filter Topology
lemma weightedPrefix_eq_mul_rieszSum (a : ℕ → ℂ) {x : ℝ} (hx : 0<x) :
    weightedPrefix a x=(x:ℂ)*rieszSum a x := by
  unfold weightedPrefix rieszSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hx0 : (x:ℂ)≠0 := by exact_mod_cast hx.ne'
  push_cast
  field_simp
lemma rpow_one_add_inv_log {x : ℝ} (hx : 1<x) :
    x^(1+1/Real.log x)=Real.exp 1*x := by
  have hx0 : 0<x := by linarith
  have hlog : Real.log x≠0 := (Real.log_pos hx).ne'
  rw [Real.rpow_add hx0,Real.rpow_one,Real.rpow_def_of_pos hx0]
  rw [mul_one_div_cancel hlog]
  ring
lemma primeWeighted_error_bound (a : ℝ) :
    ∃ D : ℝ, 0<D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ x : ℝ, 1<x → 1≤Real.log x →
        ‖weightedPrefix (primeCoefficients χ) x-characterMain χ*(x:ℂ)^2/2‖ ≤
          D*((q:ℝ)+2)^(1/2:ℝ)*x^2*(Real.log x)^(-a)+x := by
  obtain ⟨D,hD,hb⟩ := primeRiesz_error_bound ⌈a⌉₊
  refine ⟨D*Real.exp 1,by positivity,?_⟩
  intro q _ χ hp x hx hL
  have hx0 : 0<x := by linarith
  have hlog : 0<Real.log x := Real.log_pos hx
  have hσ : 1<1+1/Real.log x := by linarith [one_div_pos.mpr hlog]
  have hσ2 : 1+1/Real.log x≤2 := by
    have : 1/Real.log x≤1 := (div_le_one hlog).mpr hL
    linarith
  have he : weightedPrefix (primeCoefficients χ) x-characterMain χ*(x:ℂ)^2/2=
      (x:ℂ)*(rieszSum (primeCoefficients χ) x-characterMain χ*(x:ℂ)/2) := by
    rw [weightedPrefix_eq_mul_rieszSum _ hx0]
    ring
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx0]
  calc
    _ ≤ x*(D*((q:ℝ)+2)^(1/2:ℝ)*x^(1+1/Real.log x)/(Real.log x)^⌈a⌉₊+1) :=
      mul_le_mul_of_nonneg_left (hb q χ hp _ x hσ hσ2 hx) hx0.le
    _ = D*Real.exp 1*((q:ℝ)+2)^(1/2:ℝ)*x^2*(Real.log x)^(-(⌈a⌉₊:ℝ))+x := by
      rw [rpow_one_add_inv_log hx,Real.rpow_neg hlog.le,Real.rpow_natCast]
      ring
    _ ≤ _ := by
      have hn : a≤(⌈a⌉₊:ℝ) := Nat.le_ceil a
      gcongr
end LargePrimeGaps
end OAI
-- Main
namespace OAI
namespace LargePrimeGaps
open Complex Real Set MeasureTheory Filter Topology
open Complex Filter Topology
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
lemma primeCharacterError_log_bound (A B : ℝ) (hA : 0<A) (hB : 0<B) :
    ∃ M : ℝ, 0<M ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ x : ℝ, 2≤x → 1≤Real.log x → (Real.log x)^(2*A+2)≤x →
        (q:ℝ)≤(Real.log x)^B →
        ‖primeCharacterError x χ‖≤M*x*(Real.log x)^(-A) := by
  obtain ⟨D,hD,hb⟩ := primeWeighted_error_bound (B+2*A+2)
  refine ⟨15*D+8,by positivity,?_⟩
  intro q _ χ hp x hx hL hpower hq
  let L := Real.log x
  let K := A+2
  let a := B+2*A+2
  let Q := ((q:ℝ)+2)^(1/2:ℝ)
  let h := x/L^K
  have hx0 : 0<x := by linarith
  have hx1 : 1<x := by linarith
  have hL0 : 0<L := lt_of_lt_of_le zero_lt_one hL
  have hK : 0<K := by dsimp [K]; linarith
  have ha : 0<a := by dsimp [a]; linarith
  have hpK : 0<L^K := Real.rpow_pos_of_pos hL0 _
  have hh0 : 0<h := div_pos hx0 hpK
  have hK1 : 1≤L^K := Real.one_le_rpow hL hK.le
  have hhx : h≤x := (div_le_self hx0.le hK1)
  have hKh : L^K≤x := by
    apply (Real.rpow_le_rpow_of_exponent_le hL (show K≤2*A+2 by dsimp [K]; linarith)).trans
    exact hpower
  have hh1 : 1≤h := (le_div_iff₀ hpK).mpr (by simpa using hKh)
  have hyx : x≤x+h := by linarith
  have hy : 1<x+h := by linarith
  have hy2 : x+h≤2*x := by linarith
  have hLy : L≤Real.log (x+h) := Real.log_le_log hx0 hyx
  have hLy1 : 1≤Real.log (x+h) := hL.trans hLy
  have hLy2 : Real.log (x+h)≤2*L := by
    calc
      _ ≤ Real.log (x^2) := Real.log_le_log (by linarith) (by nlinarith)
      _ = _ := by rw [Real.log_pow]; rfl
  have hQ0 : 0≤Q := by dsimp [Q]; positivity
  have hQ : Q≤3*L^B := by
    have hq2 : 1≤(q:ℝ)+2 := by have := Nat.cast_nonneg (α:=ℝ) q; linarith
    have hqpow : Q≤(q:ℝ)+2 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hq2 (show (1/2:ℝ)≤1 by norm_num)
    have hLB : 1≤L^B := Real.one_le_rpow hL hB.le
    linarith
  let E (y : ℝ) := ‖weightedPrefix (primeCoefficients χ) y-characterMain χ*(y:ℂ)^2/2‖
  have hEx : E x≤D*Q*x^2*L^(-a)+x := hb q χ hp x hx1 hL
  have hEy : E (x+h)≤4*D*Q*x^2*L^(-a)+2*x := by
    calc
      _ ≤ D*Q*(x+h)^2*(Real.log (x+h))^(-a)+(x+h) := hb q χ hp (x+h) hy hLy1
      _ ≤ D*Q*(2*x)^2*L^(-a)+2*x := by
        apply add_le_add _ hy2
        apply mul_le_mul _ (Real.rpow_le_rpow_of_nonpos hL0 hLy (neg_nonpos.mpr ha.le)) (by positivity) (by positivity)
        gcongr
      _ = _ := by ring
  have hcoeff (n : ℕ) (hn : n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊) :
      ‖primeCoefficients χ n‖≤2*L := by
    have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by have := (Finset.mem_Ioc.mp hn).1; omega)
    have hnx : (n:ℝ)≤x+h := (Nat.le_floor_iff (by linarith : 0≤x+h)).mp (Finset.mem_Ioc.mp hn).2
    exact (primeCoefficients_norm_le χ n).trans ((Real.log_le_log hn0 hnx).trans hLy2)
  have heq : primeCharacterError x χ=
      (∑ n∈Finset.Ioc 0 ⌊x⌋₊, primeCoefficients χ n)-characterMain χ*(x:ℂ) := by
    classical
    simp only [primeCharacterError,primeCharacterPrefix,primeCoefficients,characterMain]
    split_ifs <;> simp
  rw [heq]
  have hu := prefix_unsmoothing hx0.le hh0 (show 0≤2*L by positivity)
    (primeCoefficients χ) (characterMain χ) hcoeff
  change _≤(E (x+h)+E x)/h+(h+1)*(2*L)+‖characterMain χ‖*h/2 at hu
  have hδ : ‖characterMain χ‖*h/2≤h := by
    have := mul_le_mul_of_nonneg_right (characterMain_norm_le χ) hh0.le
    linarith
  have htail : (h+1)*(2*L)≤4*h*L := by nlinarith
  have herr : (E (x+h)+E x)/h ≤ 15*D*x*L^(-A)+3*x*L^(-A) := by
    calc
      _ ≤ (5*D*Q*x^2*L^(-a)+3*x)/h := by
        apply div_le_div_of_nonneg_right _ hh0.le
        linarith
      _ ≤ (5*D*(3*L^B)*x^2*L^(-a)+3*x)/h := by gcongr
      _ = (15*D*L^B*x^2*L^(-a)+3*x)/h := by ring
      _ = 15*D*x*L^(-A)+3*L^K := by
        dsimp [h]
        rw [div_eq_mul_inv,inv_div]
        have hr : L^B*L^(-a)*L^K=L^(-A) := by
          rw [←Real.rpow_add hL0,←Real.rpow_add hL0]
          congr 1
          dsimp [a,K]
          ring
        field_simp
        linear_combination 15*D*x*hr
      _ ≤ _ := by
        have ht : L^K≤x*L^(-A) := by
          calc
            _ = L^(2*A+2)*L^(-A) := by rw [←Real.rpow_add hL0]; congr 1; dsimp [K]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hpower (by positivity)
        nlinarith [ht]
  have hsmall : h≤x*L^(-A) := by
    dsimp [h]
    rw [div_eq_mul_inv,←Real.rpow_neg hL0.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL (show -K≤-A by dsimp [K]; linarith)) hx0.le
  have htail' : 4*h*L≤4*x*L^(-A) := by
    calc
      _ = 4*x*L^(1-K) := by
        dsimp [h]
        rw [div_eq_mul_inv,Real.rpow_sub hL0,Real.rpow_one]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL (show 1-K≤-A by dsimp [K]; linarith)) (by positivity)
  calc
    _ ≤ (E (x+h)+E x)/h+(h+1)*(2*L)+‖characterMain χ‖*h/2 := hu
    _ ≤ (15*D*x*L^(-A)+3*x*L^(-A))+4*x*L^(-A)+x*L^(-A) :=
      add_le_add (add_le_add herr (htail.trans htail')) (hδ.trans hsmall)
    _ = _ := by ring
theorem siegelWalfisz : SiegelWalfisz := by
  intro A B hA hB
  obtain ⟨M,hM,hb⟩ := primeCharacterError_log_bound A B hA hB
  have hevent : ∀ᶠ x : ℝ in atTop, 2≤x ∧ 1≤Real.log x ∧ (Real.log x)^(2*A+2)≤x := by
    filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (Real.exp 1),
      eventually_log_rpow_le_rpow (2*A+2) (by norm_num : (0:ℝ)<1)] with x hx hex hp
    refine ⟨hx,?_,by simpa only [Real.rpow_one] using hp⟩
    rw [←Real.log_exp (1:ℝ)]
    exact Real.log_le_log (Real.exp_pos _) hex
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.mp hevent
  refine ⟨M,hM,max x₀ 2,by have := le_max_right x₀ (2:ℝ); linarith,?_⟩
  intro x hx d hd hdlog χ hχ
  let : NeZero d := ⟨ne_of_gt hd⟩
  obtain ⟨hx2,hlog,hpower⟩ := hx₀ x ((le_max_left _ _).trans hx)
  exact hb d χ hχ x hx2 hlog hpower hdlog

end LargePrimeGaps
end OAI

end

section

/-! ## Exponential sums near rational phases -/

open Filter MeasureTheory Set
open scoped BigOperators Interval

namespace Erdos287MajorArcs

/-- The error in approximating a complex weighted counting function by a constant density. -/
noncomputable def discrepancy (c : ℕ → ℂ) (density : ℂ) (t : ℝ) : ℂ :=
  (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) - density * (t : ℂ)

/-- Abel summation compared directly with the continuous density. -/
theorem abel_difference (c : ℕ → ℂ) (density : ℂ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) {f f' : ℝ → ℂ}
    (hder : ∀ t, HasDerivAt f (f' t) t) (hc : Continuous f') :
    (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f k * c k) - density * (∫ t in Set.Ioc a b, f t) =
      f b * discrepancy c density b - f a * discrepancy c density a -
        ∫ t in Set.Ioc a b, f' t * discrepancy c density t := by
  have hdf : deriv f = f' := funext fun t => (hder t).deriv
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun t => (hder t).continuousAt
  have hd : Continuous (fun t : ℝ => density * (t : ℂ)) :=
    continuous_const.mul Complex.continuous_ofReal
  have hcount : IntegrableOn (fun t => f' t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) (Set.Ioc a b) :=
    (integrableOn_mul_sum_Icc c ha hc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hlinear : IntegrableOn (fun t : ℝ => f' t * (density * (t : ℂ))) (Set.Ioc a b) :=
    (hc.mul hd).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hconst : IntegrableOn (fun t : ℝ => density * f t) (Set.Ioc a b) :=
    (continuous_const.mul hcont).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have habel := sum_mul_eq_sub_sub_integral_mul c ha hab
    (fun t _ => (hder t).differentiableAt) (hdf.symm ▸ hc.integrableOn_Icc)
  rw [hdf] at habel
  have hlinDeriv (t : ℝ) : HasDerivAt (fun u : ℝ => density * (u : ℂ)) density t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul density
  have hprim (t : ℝ) : HasDerivAt (fun u : ℝ => f u * (density * (u : ℂ)))
      (f' t * (density * (t : ℂ)) + density * f t) t := by
    simpa only [add_comm, mul_comm] using! (hder t).fun_mul (hlinDeriv t)
  have hcontPrim : Continuous (fun t : ℝ => f' t * (density * (t : ℂ)) + density * f t) :=
    (hc.mul hd).add (continuous_const.mul hcont)
  have hlinearAbel :
      (∫ t in Set.Ioc a b, f' t * (density * (t : ℂ))) +
        density * (∫ t in Set.Ioc a b, f t) =
          f b * (density * (b : ℂ)) - f a * (density * (a : ℂ)) := by
    rw [← integral_const_mul, ← integral_add hlinear hconst, ← intervalIntegral.integral_of_le hab]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hprim t)
      (hcontPrim.intervalIntegrable a b)
  have hint : (∫ t in Set.Ioc a b, f' t * discrepancy c density t) =
      (∫ t in Set.Ioc a b, f' t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) -
        (∫ t in Set.Ioc a b, f' t * (density * (t : ℂ))) := by
    simp only [discrepancy, mul_sub]
    exact integral_sub hcount hlinear
  rw [habel, hint]
  simp only [discrepancy, mul_sub]
  linear_combination -hlinearAbel

/-- A uniform counting discrepancy transfers to an oscillatory integral estimate. -/
theorem abel_difference_norm (c : ℕ → ℂ) (density : ℂ) {a b ε M : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hM : 0 ≤ M) {f f' : ℝ → ℂ}
    (hder : ∀ t, HasDerivAt f (f' t) t) (hc : Continuous f')
    (hf : ∀ t ∈ Set.Icc a b, ‖f t‖ ≤ 1) (hf' : ∀ t ∈ Set.Icc a b, ‖f' t‖ ≤ M)
    (hD : ∀ t ∈ Set.Icc a b, ‖discrepancy c density t‖ ≤ ε) :
    ‖(∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f k * c k) - density * (∫ t in Set.Ioc a b, f t)‖ ≤
      ε * (2 + M * (b - a)) := by
  have ha' : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hb' : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  have hbound (t : ℝ) (ht : t ∈ Set.Icc a b) : ‖f t * discrepancy c density t‖ ≤ ε := by
    rw [norm_mul, ← one_mul ε]
    exact mul_le_mul (hf t ht) (hD t ht) (norm_nonneg _) zero_le_one
  have hint : ‖∫ t in Set.Ioc a b, f' t * discrepancy c density t‖ ≤ M * ε * (b - a) := by
    rw [← intervalIntegral.integral_of_le hab, ← abs_of_nonneg (sub_nonneg.mpr hab)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [Set.uIoc_of_le hab] at ht
    rw [norm_mul]
    exact mul_le_mul (hf' t (Set.Ioc_subset_Icc_self ht))
      (hD t (Set.Ioc_subset_Icc_self ht)) (norm_nonneg _) hM
  rw [abel_difference c density ha hab hder hc]
  calc
    _ ≤ ‖f b * discrepancy c density b - f a * discrepancy c density a‖ +
        ‖∫ t in Set.Ioc a b, f' t * discrepancy c density t‖ := norm_sub_le _ _
    _ ≤ ε + ε + M * ε * (b - a) :=
      add_le_add ((norm_sub_le _ _).trans (add_le_add (hbound b hb') (hbound a ha'))) hint
    _ = _ := by ring

/-- A phase of angular frequency `frequency`. -/
noncomputable def angularPhase (frequency t : ℝ) : ℂ :=
  Complex.exp (((frequency * t : ℝ) : ℂ) * Complex.I)

theorem norm_angularPhase (frequency t : ℝ) : ‖angularPhase frequency t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (frequency * t)

theorem exponential_discrepancy_bound (c : ℕ → ℂ) (density : ℂ) {a b ε : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (frequency : ℝ)
    (hD : ∀ t ∈ Set.Icc a b, ‖discrepancy c density t‖ ≤ ε) :
    ‖(∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, angularPhase frequency k * c k) -
      density * (∫ t in Set.Ioc a b, angularPhase frequency t)‖ ≤ ε * (2 + |frequency| * (b - a)) := by
  have hf (t : ℝ) : HasDerivAt (angularPhase frequency)
      (angularPhase frequency t * ((frequency : ℂ) * Complex.I)) t := by
    have hmul : HasDerivAt (fun u : ℝ => frequency * u) frequency t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul frequency
    exact (hmul.ofReal_comp.mul_const Complex.I).cexp
  have hcont : Continuous (angularPhase frequency) :=
    continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  apply abel_difference_norm c density ha hab (abs_nonneg _) hf
    (hcont.mul continuous_const) _ _ hD
  · intro t _
    rw [norm_angularPhase]
  · intro t _
    rw [norm_mul, norm_angularPhase, one_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]

end Erdos287MajorArcs



open scoped BigOperators

namespace Erdos287MajorArcs

private theorem nthRoots_sum (n : ℕ) (hn : 0 < n) :
    (∑ z ∈ Polynomial.nthRootsFinset n (1 : ℂ), z) = if n = 1 then 1 else 0 := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  let z := Complex.exp (2 * Real.pi * Complex.I / (n:ℂ))
  have hz : IsPrimitiveRoot z n := Complex.isPrimitiveRoot_exp n hn.ne'
  have himage : Polynomial.nthRootsFinset n (1:ℂ) = (Finset.range n).image (z ^ ·) := by
    ext x
    rw [Polynomial.mem_nthRootsFinset hn, Finset.mem_image]
    constructor
    · intro hx
      obtain ⟨i, hi, he⟩ := hz.eq_pow_of_pow_eq_one hx
      exact ⟨i, Finset.mem_range.mpr hi, he⟩
    · rintro ⟨i, -, rfl⟩
      rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  rw [himage, Finset.sum_image hz.injOn_pow]
  split_ifs with h
  · subst n
    simp
  · have H := geom_sum_mul z n
    rw [hz.pow_eq_one, sub_self] at H
    exact (mul_eq_zero.mp H).resolve_right (sub_ne_zero.mpr (hz.ne_one (by omega)))

private theorem primitive_sum (n : ℕ) (hn : 0 < n) :
    (∑ z ∈ primitiveRoots n ℂ, z) = (ArithmeticFunction.moebius n : ℂ) := by
  classical
  let f (k : ℕ) : ℂ := ∑ z ∈ primitiveRoots k ℂ, z
  let g (k : ℕ) : ℂ := if k = 1 then 1 else 0
  have hg (k : ℕ) (hk : 0 < k) : ∑ d ∈ k.divisors, f d = g k := by
    have h := nthRoots_sum k hk
    rw [IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots, Finset.sum_biUnion] at h
    · exact h
    · intro i hi j hj hij
      exact IsPrimitiveRoot.disjoint hij
  have hm := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hg) n hn
  change f n = _
  rw [← hm, Finset.sum_eq_single (n,1)]
  · simp [g]
  · intro a ha hne
    have hprod := (Nat.mem_divisorsAntidiagonal.mp ha).1
    have hsnd : a.2 ≠ 1 := by
      intro h
      apply hne
      apply Prod.ext
      · simpa [h] using hprod
      · exact h
    simp [g, hsnd]
  · intro h
    exact (h (Nat.mem_divisorsAntidiagonal.mpr ⟨by simp, hn.ne'⟩)).elim

/-- The full complex sum for any primitive additive phase. -/
theorem primitive_phase_sum {b : ℕ} (hb : 0 < b) {z : ℂ} (hz : IsPrimitiveRoot z b) :
    (∑ r ∈ (Finset.range b).filter (fun r => Nat.Coprime r b), z ^ r) =
      (ArithmeticFunction.moebius b : ℂ) := by
  classical
  let : NeZero b := ⟨hb.ne'⟩
  have himage : primitiveRoots b ℂ =
      ((Finset.range b).filter (fun r => Nat.Coprime r b)).image (z ^ ·) := by
    ext x
    rw [mem_primitiveRoots hb, hz.isPrimitiveRoot_iff, Finset.mem_image]
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, hc, hx⟩
      exact ⟨i, ⟨hi, hc⟩, hx⟩
    · rintro ⟨i, ⟨hi, hc⟩, hx⟩
      exact ⟨i, hi, hc, hx⟩
  have hsub : (↑((Finset.range b).filter (fun r => Nat.Coprime r b)) : Set ℕ) ⊆
      ↑(Finset.range b) := fun _ hm => Finset.mem_of_mem_filter _ hm
  simpa only [himage, Finset.sum_image (hz.injOn_pow.mono hsub)] using primitive_sum b hb

/-- Transport reduced-residue counting errors to the associated additive phase. -/
theorem primitive_phase_discrepancy {b : ℕ} (hb : 0 < b) {z : ℂ} (hz : IsPrimitiveRoot z b)
    (s : Finset ℕ) (weight : ℕ → ℂ) (density : ℂ) (E : ℝ)
    (hE : ∀ r < b, Nat.Coprime r b →
      ‖(∑ n ∈ s.filter (fun n => n % b = r), weight n) - density‖ ≤ E) :
    ‖(∑ n ∈ s, z ^ n * weight n) - (ArithmeticFunction.moebius b : ℂ) * density‖ ≤
      ((Finset.range b).filter (fun r => Nat.Coprime r b)).card * E +
        ∑ n ∈ s.filter (fun n => ¬Nat.Coprime n b), ‖weight n‖ := by
  classical
  let R := (Finset.range b).filter (fun r => Nat.Coprime r b)
  let S := s.filter (fun n => Nat.Coprime n b)
  let T := s.filter (fun n => ¬Nat.Coprime n b)
  have hcop (n : ℕ) : Nat.Coprime (n % b) b ↔ Nat.Coprime n b := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]
  have hmap : ∀ n ∈ S, n % b ∈ R := by
    intro n hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hb),
      (hcop n).mpr (Finset.mem_filter.mp hn).2⟩
  have hphase (n : ℕ) : z ^ n = z ^ (n % b) := by
    calc
      _ = z ^ (n % b + b * (n / b)) := congrArg (z ^ ·) (Nat.mod_add_div n b).symm
      _ = _ := by rw [pow_add, pow_mul, hz.pow_eq_one, one_pow, mul_one]
  have hfiber (r : ℕ) (hr : r ∈ R) : S.filter (fun n => n % b = r) = s.filter (fun n => n % b = r) := by
    ext n
    simp only [S, Finset.mem_filter, and_assoc]
    constructor
    · rintro ⟨hn, _, hmod⟩
      exact ⟨hn, hmod⟩
    · rintro ⟨hn, hmod⟩
      exact ⟨hn, (hcop n).mp (hmod.symm ▸ (Finset.mem_filter.mp hr).2), hmod⟩
  have hsum : (∑ n ∈ S, z ^ n * weight n) =
      ∑ r ∈ R, z ^ r * ∑ n ∈ s.filter (fun n => n % b = r), weight n := by
    rw [← Finset.sum_fiberwise_of_maps_to hmap (fun n => z ^ n * weight n)]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mul_sum, ← hfiber r hr]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hphase, (Finset.mem_filter.mp hn).2]
  have hmain : (∑ r ∈ R, z ^ r * density) = (ArithmeticFunction.moebius b : ℂ) * density := by
    rw [← Finset.sum_mul]
    rw [primitive_phase_sum hb hz]
  have hpartition : (∑ n ∈ S, z ^ n * weight n) + (∑ n ∈ T, z ^ n * weight n) =
      ∑ n ∈ s, z ^ n * weight n := Finset.sum_filter_add_sum_filter_not _ _ _
  have hzNorm (n : ℕ) : ‖z ^ n‖ = 1 := by
    rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one hb.ne', one_pow]
  rw [← hpartition, hsum, ← hmain, add_sub_right_comm, ← Finset.sum_sub_distrib]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _r ∈ R, E := by
        refine Finset.sum_le_sum fun r hr => ?_
        rw [← mul_sub, norm_mul, hzNorm, one_mul]
        exact hE r (Finset.mem_range.mp (Finset.mem_filter.mp hr).1) (Finset.mem_filter.mp hr).2
      _ = _ := by simp [R, nsmul_eq_mul]
  · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => by
      rw [norm_mul, hzNorm, one_mul])

end Erdos287MajorArcs



open Filter
open scoped BigOperators

namespace Erdos287MajorArcs

/-- Removing prime powers from a residue class costs at most the total weight of nonprimes. -/
theorem residue_prime_power_error {x : ℝ} (hx : 1 ≤ x) (b r : ℕ) :
    let s := (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => n % b = r)
    |(∑ p ∈ s.filter Nat.Prime, Real.log p) -
       ∑ n ∈ s, ArithmeticFunction.vonMangoldt n| ≤ 2 * Real.sqrt x * Real.log x := by
  intro s
  classical
  let W := ArithmeticFunction.vonMangoldt
  have hprime : (∑ p ∈ s.filter Nat.Prime, Real.log p) = ∑ n ∈ s.filter Nat.Prime, W n := by
    apply Finset.sum_congr rfl
    intro n hn
    exact (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hn).2).symm
  have hpartition := Finset.sum_filter_add_sum_filter_not (s := s) (p := Nat.Prime) (f := W)
  have hsplit : (∑ p ∈ s.filter Nat.Prime, Real.log p) - ∑ n ∈ s, W n =
      -(∑ n ∈ s.filter (fun n => ¬n.Prime), W n) := by
    rw [hprime, ← hpartition]
    ring
  rw [hsplit, abs_neg, abs_of_nonneg (Finset.sum_nonneg (fun n _ => by simp [W]))]
  apply le_trans _ (Chebyshev.psi_sub_theta_le hx)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    have hh := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hh.1).1, hh.2⟩
  · intro n _ _
    simp [W]

/-- The total logarithmic weight of primes excluded by a modulus is at most its logarithm. -/
theorem prime_divisor_log_bound {b : ℕ} (hb : 0 < b) (s : Finset ℕ) :
    (∑ p ∈ s.filter (fun p => p.Prime ∧ ¬p.Coprime b), Real.log (p : ℝ)) ≤ Real.log b := by
  classical
  have hsub : s.filter (fun p => p.Prime ∧ ¬p.Coprime b) ⊆ b.primeFactors := by
    intro p hp
    obtain ⟨_, hprime, hnot⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hprime, by
      by_contra hndvd
      exact hnot (hprime.coprime_iff_not_dvd.mpr hndvd), hb.ne'⟩
  have hpositive (p : ℕ) (hp : p ∈ b.primeFactors) : (0 : ℝ) < p := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  calc
    _ ≤ ∑ p ∈ b.primeFactors, Real.log (p : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => Real.log_nonneg ?_
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
    _ = Real.log (∏ p ∈ b.primeFactors, (p : ℝ)) :=
      (Real.log_prod fun p hp => (hpositive p hp).ne').symm
    _ ≤ _ := by
      apply Real.log_le_log (Finset.prod_pos hpositive)
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd hb (Nat.prod_primeFactors_dvd b)

end Erdos287MajorArcs



open MeasureTheory Set
open scoped Interval ComplexConjugate

namespace Erdos287MajorArcs

/-- Integrating a uniform error of size `E` over an arc of radius `δ` costs at most `2δ E`. -/
theorem integrate_uniform_error {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {δ E : ℝ} (hδ : 0 ≤ δ) (hE : ∀ t ∈ Set.Icc (-δ) δ, |f t - g t| ≤ E) :
    |(∫ t in Set.Icc (-δ) δ, f t) - (∫ t in Set.Icc (-δ) δ, g t)| ≤ 2 * δ * E := by
  rw [← integral_sub hf.integrableOn_Icc hg.integrableOn_Icc, ← Real.norm_eq_abs]
  have hle : -δ ≤ δ := by linarith
  calc
    _ ≤ E * volume.real (Set.Icc (-δ) δ) :=
      norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top (fun t ht => by
        change ‖f t - g t‖ ≤ E
        exact (Real.norm_eq_abs _).trans_le (hE t ht))
    _ = _ := by rw [Real.volume_real_Icc_of_le hle]; ring

/-- A conjugation-symmetric integrand contributes only a real scalar to the arc model. -/
theorem symmetric_phase_factor {f : ℝ → ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hI : IntegrableOn f (Set.Icc (-δ) δ))
    (hneg : ∀ t, f (-t) = conj (f t)) (a : ℂ) :
    (∫ t in Set.Icc (-δ) δ, (a * f t).re) =
      a.re * (∫ t in Set.Icc (-δ) δ, (f t).re) := by
  have hle : -δ ≤ δ := by linarith
  have him (t : ℝ) : (f (-t)).im = -(f t).im := by rw [hneg, Complex.conj_im]
  have hs : (∫ t in (-δ)..δ, (f (-t)).im) = ∫ t in (-δ)..δ, (f t).im := by
    simpa only [neg_neg] using
      (intervalIntegral.integral_comp_neg (a := -δ) (b := δ) (fun t => (f t).im))
  simp only [him, intervalIntegral.integral_neg] at hs
  have hzero : (∫ t in Set.Icc (-δ) δ, (f t).im) = 0 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
    linarith
  calc
    _ = (∫ t in Set.Icc (-δ) δ, a * f t).re := integral_re (hI.const_mul a)
    _ = _ := by
      rw [integral_const_mul, Complex.mul_re]
      have hr : (∫ t in Set.Icc (-δ) δ, (f t).re) = (∫ t in Set.Icc (-δ) δ, f t).re :=
        integral_re hI
      have hi : (∫ t in Set.Icc (-δ) δ, (f t).im) = (∫ t in Set.Icc (-δ) δ, f t).im :=
        integral_im hI
      rw [← hr, ← hi, hzero, mul_zero, sub_zero]

/-- A pointwise complex major-arc estimate gives the integrated real estimate. -/
theorem integrate_phase_model {f model : ℝ → ℂ} (hf : Continuous f) (hm : Continuous model)
    {δ E : ℝ} (hδ : 0 ≤ δ) (a : ℂ) (hneg : ∀ t, model (-t) = conj (model t))
    (hE : ∀ t ∈ Set.Icc (-δ) δ, ‖f t - a * model t‖ ≤ E) :
    |(∫ t in Set.Icc (-δ) δ, (f t).re) - a.re * (∫ t in Set.Icc (-δ) δ, (model t).re)| ≤
      2 * δ * E := by
  rw [← symmetric_phase_factor hδ hm.integrableOn_Icc hneg]
  apply integrate_uniform_error (Complex.continuous_re.comp hf)
    (Complex.continuous_re.comp (continuous_const.mul hm)) hδ
  intro t ht
  change |(f t).re - (a * model t).re| ≤ E
  rw [← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (hE t ht)

end Erdos287MajorArcs

open MeasureTheory Set
open scoped BigOperators

namespace Erdos287MajorArcs

/-- A residue-class estimate on a real interval yields a uniform discrete-to-continuous
approximation for prime exponential sums centered at a primitive rational phase. -/
theorem prime_exponential_error {b : ℕ} (hb : 0 < b) {z : ℂ} (hz : IsPrimitiveRoot z b)
    {u v E : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hE : 0 ≤ E)
    (density : ℂ) (freq : ℝ)
    (hcount : ∀ t ∈ Set.Icc u v, ∀ r < b, Nat.Coprime r b →
      ‖(∑ p ∈ ((Finset.Icc 0 ⌊t⌋₊).filter Nat.Prime).filter (fun p => p % b = r),
        (Real.log (p : ℝ) : ℂ)) - density * (t : ℂ)‖ ≤ E) :
    ‖(∑ p ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime,
        angularPhase freq p * (z ^ p * (Real.log (p : ℝ) : ℂ))) -
      (ArithmeticFunction.moebius b : ℂ) * density * (∫ x in Set.Ioc u v, angularPhase freq x)‖ ≤
        ((b : ℝ) * E + Real.log b) * (2 + |freq| * (v - u)) := by
  classical
  let c (p : ℕ) : ℂ := if p.Prime then z ^ p * (Real.log (p : ℝ) : ℂ) else 0
  have hD (t : ℝ) (ht : t ∈ Set.Icc u v) :
      ‖discrepancy c ((ArithmeticFunction.moebius b : ℂ) * density) t‖ ≤ (b : ℝ) * E + Real.log b := by
    let s := (Finset.Icc 0 ⌊t⌋₊).filter Nat.Prime
    have h := primitive_phase_discrepancy hb hz s (fun p => (Real.log (p : ℝ) : ℂ))
      (density * (t : ℂ)) E (hcount t ht)
    have hsum : (∑ p ∈ Finset.Icc 0 ⌊t⌋₊, c p) =
        ∑ p ∈ s, z ^ p * (Real.log (p : ℝ) : ℂ) := by
      simp only [s, c, Finset.sum_filter]
    have hbad : (∑ p ∈ s.filter (fun p => ¬p.Coprime b), ‖(Real.log (p : ℝ) : ℂ)‖) ≤ Real.log b := by
      have hsets : s.filter (fun p => ¬p.Coprime b) =
          (Finset.Icc 0 ⌊t⌋₊).filter (fun p => p.Prime ∧ ¬p.Coprime b) := by
        simp only [s, Finset.filter_filter]
      rw [hsets]
      refine le_trans ?_ (prime_divisor_log_bound hb (Finset.Icc 0 ⌊t⌋₊))
      apply Finset.sum_le_sum
      intro p hp
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
      exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.1.one_lt.le)
    unfold discrepancy
    rw [hsum, mul_assoc]
    refine h.trans (add_le_add ?_ hbad)
    apply mul_le_mul_of_nonneg_right _ hE
    exact_mod_cast ((Finset.card_filter_le (Finset.range b) _).trans_eq (Finset.card_range b))
  have hsum : (∑ k ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, angularPhase freq k * c k) =
      ∑ p ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime,
        angularPhase freq p * (z ^ p * (Real.log (p : ℝ) : ℂ)) := by
    simp only [c, Finset.sum_filter, mul_ite, mul_zero]
  simpa only [hsum] using exponential_discrepancy_bound c _ hu huv freq hD

end Erdos287MajorArcs



open Filter MeasureTheory Set
open scoped Interval ComplexConjugate

namespace Erdos287MajorArcs

noncomputable def wave (a t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * (a * t) : ℝ) : ℂ) * Complex.I)

theorem wave_add (a b t : ℝ) : wave (a + b) t = wave a t * wave b t := by
  unfold wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem wave_comm (a t : ℝ) : wave a t = wave t a := by
  unfold wave
  rw [mul_comm a t]

theorem wave_add_right (a t u : ℝ) : wave a (t + u) = wave a t * wave a u := by
  rw [wave_comm a (t + u), wave_add, wave_comm t a, wave_comm u a]

theorem wave_flip (a t : ℝ) : wave a (-t) = conj (wave a t) := by
  unfold wave
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem wave_re (a t : ℝ) : (wave a t).re = Real.cos (2 * Real.pi * (a * t)) :=
  Complex.exp_ofReal_mul_I_re _

theorem wave_norm (a t : ℝ) : ‖wave a t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem continuous_wave_right (a : ℝ) : Continuous (wave a) := by
  unfold wave
  fun_prop

end Erdos287MajorArcs

open Filter Set MeasureTheory
open scoped BigOperators Interval ComplexConjugate

namespace Erdos287MajorArcs

theorem wave_pow (x t : ℝ) (k : ℕ) : (wave x t) ^ k = wave (k * x) t := by
  unfold wave
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem wave_eq_angularPhase (x t : ℝ) : wave x t = angularPhase (2 * Real.pi * t) x := by
  unfold wave angularPhase
  congr 2
  ring

theorem primitive_wave_root {a b : ℕ} (hb : 0 < b) (ha : Nat.Coprime a b) :
    IsPrimitiveRoot (wave 1 ((a : ℝ) / b)) b := by
  have hroot : IsPrimitiveRoot (wave 1 (1 / (b : ℝ))) b := by
    have h : wave 1 (1 / (b : ℝ)) = Complex.exp (2 * Real.pi * Complex.I / (b : ℂ)) := by
      unfold wave
      congr 1
      push_cast
      ring
    rw [h]
    exact Complex.isPrimitiveRoot_exp b hb.ne'
  have h := hroot.pow_of_coprime a ha
  rw [wave_pow, mul_one] at h
  have he : wave (a : ℝ) (1 / (b : ℝ)) = wave 1 ((a : ℝ) / b) := by
    unfold wave
    congr 2
    ring
  rwa [he] at h

noncomputable def primeWave (s : Finset ℕ) (t : ℝ) : ℂ :=
  ∑ p ∈ s.filter Nat.Prime, (Real.log (p : ℝ) : ℂ) * wave p t

/-- The major-arc model of one prime sum on an interval open at the left end. -/
theorem prime_wave_model {b n m : ℕ} (hb : 0 < b) {α : ℝ}
    (hz : IsPrimitiveRoot (wave 1 α) b) (hnm : n ≤ m)
    {E : ℝ} (hE : 0 ≤ E) (β : ℝ)
    (hc : ∀ t ∈ Set.Icc (n : ℝ) m, ∀ r < b, Nat.Coprime r b →
      ‖(∑ p ∈ ((Finset.Icc 0 ⌊t⌋₊).filter Nat.Prime).filter (fun p => p % b = r),
        (Real.log (p : ℝ) : ℂ)) - (1 / (b.totient : ℂ)) * (t : ℂ)‖ ≤ E) :
    ‖primeWave (Finset.Ioc n m) (α + β) -
      (ArithmeticFunction.moebius b : ℂ) / (b.totient : ℂ) *
        (∫ x in Set.Icc (n : ℝ) m, wave x β)‖ ≤
      ((b : ℝ) * E + Real.log b) * (2 + |2 * Real.pi * β| * ((m : ℝ) - n)) := by
  have h := prime_exponential_error hb hz (u := (n : ℝ))
    (v := (m : ℝ)) (Nat.cast_nonneg _) (Nat.cast_le.mpr hnm) hE (1 / (b.totient : ℂ))
    (2 * Real.pi * β) hc
  have hsum : primeWave (Finset.Ioc n m) (α + β) =
      ∑ p ∈ (Finset.Ioc n m).filter Nat.Prime,
        angularPhase (2 * Real.pi * β) p * ((wave 1 α) ^ p * (Real.log (p : ℝ) : ℂ)) := by
    unfold primeWave
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [wave_add_right, wave_pow, mul_one, ← wave_eq_angularPhase]
    ring
  rw [Nat.floor_natCast, Nat.floor_natCast, ← hsum] at h
  simp only [← wave_eq_angularPhase, ← integral_Icc_eq_integral_Ioc,
    div_eq_mul_inv, one_mul] at h
  simpa only [div_eq_mul_inv] using h

end Erdos287MajorArcs

open Set MeasureTheory
open scoped BigOperators Interval ComplexConjugate

namespace Erdos287MajorArcs

theorem wave_scale (d x t : ℝ) : wave x (d * t) = wave (d * x) t := by
  unfold wave
  congr 2
  ring

end Erdos287MajorArcs

open Filter MeasureTheory Set Asymptotics
open scoped Topology BigOperators

namespace Erdos287MajorArcs

noncomputable def apWeight (w : ℕ → ℝ) (x : ℝ) (b r : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun p => p % b = r), w p

noncomputable def primeWeight (x : ℝ) (b r : ℕ) : ℝ :=
  ∑ p ∈ ((Finset.Icc 0 ⌊x⌋₊).filter Nat.Prime).filter (fun p => p % b = r), Real.log p

theorem primeWeight_Ioc (x : ℝ) (b r : ℕ) :
    primeWeight x b r = ∑ p ∈ ((Finset.Ioc 0 ⌊x⌋₊).filter (fun p => p % b = r)).filter Nat.Prime,
      Real.log p := by
  unfold primeWeight
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Nat.zero_le, true_and]
  constructor
  · rintro ⟨⟨hp, hprime⟩, hr⟩
    exact ⟨⟨⟨hprime.pos, hp⟩, hr⟩, hprime⟩
  · rintro ⟨⟨⟨_, hp⟩, hr⟩, hprime⟩
    exact ⟨⟨hp, hprime⟩, hr⟩

end Erdos287MajorArcs

end

section

/-! ## Geometric exponential sums -/

namespace BalancedGoldbach
open Finset
open scoped BigOperators
open Erdos287MajorArcs (wave wave_add wave_add_right wave_flip wave_norm wave_pow wave_scale)

lemma circle_int (m : ℤ) : ((m : ℝ) : UnitAddCircle) = 0 := by
  have h := AddCircle.coe_zsmul (1 : ℝ) (n := m) (x := (1 : ℝ))
  simpa [zsmul_eq_mul, AddCircle.coe_period] using h

lemma wave_int (m : ℤ) : wave 1 m = 1 := by
  unfold wave
  convert Complex.exp_int_mul_two_pi_mul_I m using 2
  push_cast
  ring

lemma circle_le (t : ℝ) : ‖(t : UnitAddCircle)‖ ≤ |t| := by
  rw [UnitAddCircle.norm_eq]
  simpa using round_le t (0 : ℤ)

lemma norm_wave_sub_one (t : ℝ) : 4 * ‖(t : UnitAddCircle)‖ ≤ ‖wave 1 t - 1‖ := by
  let r := t - round t
  have htr : t = r + (round t : ℝ) := by dsimp [r]; ring
  have hc : ‖(t : UnitAddCircle)‖ = |r| := UnitAddCircle.norm_eq
  have hr : |r| ≤ 1 / 2 := by
    rw [← hc]
    simpa using (AddCircle.norm_le_half_period (p := (1 : ℝ)) (x := (t : UnitAddCircle)) one_ne_zero)
  have he : wave 1 t = wave 1 r := by rw [htr, wave_add_right, wave_int, mul_one]
  rw [he, hc]
  have hform : wave 1 r = Complex.exp (Complex.I * (↑(2 * Real.pi * r) : ℂ)) := by
    unfold wave
    congr 1
    push_cast
    ring
  rw [hform, Complex.norm_exp_I_mul_ofReal_sub_one]
  have hs := Real.mul_abs_le_abs_sin (x := Real.pi * r) (by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [mul_le_mul_of_nonneg_left hr Real.pi_pos.le])
  have hp : (2 / Real.pi) * |Real.pi * r| = 2 * |r| := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    field_simp [Real.pi_ne_zero]
  rw [hp] at hs
  have harg : 2 * Real.pi * r / 2 = Real.pi * r := by ring
  rw [harg, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

noncomputable def geomBound (M : ℝ) (t : ℝ) : ℝ :=
  if ‖(t : UnitAddCircle)‖ = 0 then M else min M ‖(t : UnitAddCircle)‖⁻¹

lemma geomBound_nonneg {M : ℝ} (hM : 0 ≤ M) (t : ℝ) : 0 ≤ geomBound M t := by
  unfold geomBound
  split <;> positivity

lemma geomBound_le (M t : ℝ) : geomBound M t ≤ M := by
  unfold geomBound
  split
  · rfl
  · exact min_le_left _ _

lemma geomBound_le_of_gap (M : ℝ) {t d : ℝ} (hd : 0 < d)
    (ht : d ≤ ‖(t : UnitAddCircle)‖) : geomBound M t ≤ d⁻¹ := by
  rw [geomBound, if_neg (hd.trans_le ht).ne']
  exact (min_le_right _ _).trans (inv_anti₀ hd ht)

lemma geomBound_neg (M t : ℝ) : geomBound M (-t) = geomBound M t := by
  simp [geomBound]

lemma geom_le_length (l u : ℕ) (t : ℝ) :
    ‖∑ j ∈ Ioc l u, wave j t‖ ≤ (u - l : ℕ) := by
  refine (norm_sum_le _ _).trans_eq ?_
  simp [wave_norm]

lemma geom_product_bound (l u : ℕ) (t : ℝ) :
    ‖∑ j ∈ Ioc l u, wave j t‖ * ‖wave 1 t - 1‖ ≤ 2 := by
  by_cases h : l ≤ u
  · have heq : Ioc l u = Ico (l + 1) (u + 1) := by
      ext i
      simp only [mem_Ioc, mem_Ico]
      omega
    have hpow (j : ℕ) : wave j t = wave 1 t ^ j := by rw [wave_pow, mul_one]
    rw [heq, ← norm_mul, sum_congr rfl fun j _ => hpow j,
      geom_sum_Ico_mul (wave 1 t) (Nat.succ_le_succ h)]
    exact (norm_sub_le _ _).trans_eq (by norm_num [norm_pow, wave_norm])
  · simp [Ioc_eq_empty (by omega : ¬ l < u)]

lemma geom_le_bound {l u : ℕ} {M : ℝ} (hM : ((u - l : ℕ) : ℝ) ≤ M) (t : ℝ) :
    ‖∑ j ∈ Ioc l u, wave j t‖ ≤ geomBound M t := by
  have h₁ := (geom_le_length l u t).trans hM
  unfold geomBound
  split_ifs with h
  · exact h₁
  apply le_min h₁
  have hp := mul_le_mul_of_nonneg_left (norm_wave_sub_one t) (norm_nonneg (∑ j ∈ Ioc l u, wave j t))
  have hb := geom_product_bound l u t
  have hd : 0 < ‖(t : UnitAddCircle)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
  rw [← one_div, le_div_iff₀ hd]
  nlinarith only [hp, hb]

lemma circle_div_nat (m q : ℕ) :
    ‖(((m : ℝ) / (q : ℝ)) : UnitAddCircle)‖ = (↑(min (m % q) (q - m % q)) : ℝ) / (q : ℝ) := by
  let : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  simpa using (AddCircle.norm_div_natCast (p := (1 : ℝ)) (m := m) (n := q))

lemma circle_div_int (v : ℤ) {q : ℕ} (hq : 0 < q) :
    (((v : ℝ) / (q : ℝ)) : UnitAddCircle) =
      (((((v % (q : ℤ)).toNat : ℕ) : ℝ) / (q : ℝ)) : UnitAddCircle) := by
  have hn : (0 : ℤ) ≤ v % (q : ℤ) := Int.emod_nonneg _ (by omega)
  have hv := Int.emod_add_mul_ediv v (q : ℤ)
  have hqR : (q : ℝ) ≠ 0 := by positivity
  have hcast : (v : ℝ) / (q : ℝ) = ((v % (q : ℤ)).toNat : ℝ) / (q : ℝ) + ((v / (q : ℤ) : ℤ) : ℝ) := by
    have hvr := congrArg (fun z : ℤ => (z : ℝ)) hv
    push_cast at hvr
    have hr : ((v % (q : ℤ)).toNat : ℝ) = ((v % (q : ℤ) : ℤ) : ℝ) := by
      simpa only [Int.cast_natCast] using
        congrArg (fun z : ℤ => (z : ℝ)) (Int.toNat_of_nonneg hn)
    rw [hr]
    field_simp [hqR]
    nlinarith only [hvr]
  rw [hcast, AddCircle.coe_add, circle_int, add_zero]

end BalancedGoldbach

end

section

namespace BalancedGoldbach
open Finset
open scoped BigOperators

lemma sum_le_sum_of_injOn {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β} {f : α → ℝ} {g : β → ℝ}
    (i : α → β) (hi : ∀ a ∈ s, i a ∈ t) (hij : Set.InjOn i (↑s : Set α))
    (hg : ∀ b ∈ t, b ∉ s.image i → 0 ≤ g b) (hfg : ∀ a ∈ s, f a ≤ g (i a)) :
    (∑ a ∈ s, f a) ≤ ∑ b ∈ t, g b := by
  calc
    _ ≤ ∑ a ∈ s, g (i a) := sum_le_sum hfg
    _ = ∑ b ∈ s.image i, g b := (sum_image hij).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun b hb => by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
      exact hi a ha) hg

def shiftedResidue (q : ℕ) (a z : ℤ) (k : ℕ) : ℕ := ((a * k + z) % (q : ℤ)).toNat

lemma shiftedResidue_lt {q : ℕ} (hq : 0 < q) (a z : ℤ) (k : ℕ) :
    shiftedResidue q a z k < q := by
  have h := Int.emod_lt_of_pos (a * k + z) (show (0 : ℤ) < q by exact_mod_cast hq)
  unfold shiftedResidue
  omega

lemma shiftedResidue_inj {q : ℕ} {a : ℤ} (ha : a.natAbs.Coprime q) (hq : 0 < q)
    (z : ℤ) : Set.InjOn (shiftedResidue q a z) (↑(range q) : Set ℕ) := by
  intro k hk l hl h
  have hkq := mem_range.mp (show k ∈ range q from hk)
  have hlq := mem_range.mp (show l ∈ range q from hl)
  unfold shiftedResidue at h
  have hn (j : ℕ) : 0 ≤ (a * j + z) % (q : ℤ) := Int.emod_nonneg _ (by omega)
  have hmod : a * (k : ℤ) + z ≡ a * (l : ℤ) + z [ZMOD (q : ℤ)] := by
    change (a * (k : ℤ) + z) % (q : ℤ) = (a * (l : ℤ) + z) % (q : ℤ)
    have hc := congrArg (fun n : ℕ => (n : ℤ)) h
    rw [Int.toNat_of_nonneg (hn k), Int.toNat_of_nonneg (hn l)] at hc
    exact hc
  have hmul := (Int.ModEq.refl z).add_right_cancel hmod
  have hb : Int.gcd a (q : ℤ) = 1 := by
    change a.natAbs.Coprime q at ha
    simpa [Int.gcd, Nat.Coprime] using ha
  have hbez := Int.gcd_eq_gcd_ab a (q : ℤ)
  rw [hb] at hbez
  have hd : (q : ℤ) ∣ a * ((l : ℤ) - k) := by
    rw [Int.mul_sub]
    exact Int.modEq_iff_dvd.mp hmul
  have hdl : (q : ℤ) ∣ (l : ℤ) - k := by
    rcases hd with ⟨j, hj⟩
    refine ⟨Int.gcdA a (q : ℤ) * j + Int.gcdB a (q : ℤ) * ((l : ℤ) - k), ?_⟩
    linear_combination ((l : ℤ) - k) * hbez + Int.gcdA a (q : ℤ) * hj
  have hkl : (k : ℤ) ≡ (l : ℤ) [ZMOD (q : ℤ)] := Int.modEq_iff_dvd.mpr hdl
  exact (Int.natCast_modEq_iff.mp hkl).eq_of_lt_of_lt hkq hlq

lemma rational_circle_norm {q : ℕ} (hq : 0 < q) (v : ℤ) :
    ‖(((v : ℝ) / (q : ℝ)) : UnitAddCircle)‖ =
      (↑(min ((v % (q : ℤ)).toNat) (q - (v % (q : ℤ)).toNat)) : ℝ) / q := by
  rw [circle_div_int v hq, circle_div_nat]
  have hr : (v % (q : ℤ)).toNat < q := by
    have := Int.emod_lt_of_pos v (show (0 : ℤ) < q by exact_mod_cast hq)
    omega
  rw [Nat.mod_eq_of_lt hr]

lemma circle_lower (u v : ℝ) :
    ‖(u : UnitAddCircle)‖ - |u - v| ≤ ‖(v : UnitAddCircle)‖ := by
  have h : ‖(u : UnitAddCircle)‖ - ‖(v : UnitAddCircle)‖ ≤ ‖((u-v : ℝ) : UnitAddCircle)‖ := by
    rw [AddCircle.coe_sub]
    exact norm_sub_norm_le _ _
  linarith [circle_le (u-v)]

lemma geom_small_index {q d : ℕ} {a : ℤ} {t M : ℝ}
    (ha : a.natAbs.Coprime q) (hd : 0 < d) (hdq : 2 * d < q)
    (ht : |t - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ)^2) :
    geomBound M (d * t) ≤ 2 * q := by
  have hq : 0 < q := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  let r := shiftedResidue q a 0 d
  have hrq : r < q := shiftedResidue_lt hq _ _ _
  have hr : 0 < r := by
    by_contra! h
    have hzero : shiftedResidue q a 0 0 = 0 := by simp [shiftedResidue]
    exact hd.ne' (shiftedResidue_inj ha hq 0 (mem_range.mpr (by omega))
      (mem_range.mpr hq) (by change r = _; omega))
  have hnorm := rational_circle_norm hq (a * d)
  have hnorm' : 1 / (q : ℝ) ≤ ‖((((a : ℝ) * (d : ℝ)) / (q : ℝ)) : UnitAddCircle)‖ := by
    rw [Int.cast_mul, Int.cast_natCast] at hnorm
    rw [hnorm]
    have hrdef : r = (a * (d : ℤ) % (q : ℤ)).toNat := by simp [r, shiftedResidue]
    rw [← hrdef]
    have hm : 1 ≤ min r (q-r) := by omega
    gcongr
    exact_mod_cast hm
  have herror : |(a : ℝ) * d / (q : ℝ) - d * t| ≤ 1 / (2 * q) := by
    rw [show (a : ℝ) * d / (q : ℝ) - d*t = -((d : ℝ) * (t - (a : ℝ)/q)) by ring,
      abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    calc
      _ ≤ ((q : ℝ) / 2) * (1 / (q : ℝ)^2) := mul_le_mul
        (by
          have hh : (2 : ℝ) * d < q := by exact_mod_cast hdq
          linarith) ht (abs_nonneg _) (by positivity)
      _ = _ := by field_simp [hqR.ne']
  have hgap : 1 / (2 * (q : ℝ)) ≤ ‖((↑d*t : ℝ) : UnitAddCircle)‖ := by
    have h := circle_lower ((a : ℝ) * d / (q : ℝ)) (d*t)
    rw [show (1 : ℝ) / q = 2 * (1 / (2 * q)) by ring] at hnorm'
    linarith
  simpa using (geomBound_le_of_gap M (by positivity : 0 < 1 / (2 * (q : ℝ))) hgap)

noncomputable def residueBound (q : ℕ) (M : ℝ) (r : ℕ) : ℝ :=
  if r ≤ 3 then M else 2 * (q : ℝ) * (r : ℝ)⁻¹

lemma residueBound_nonneg (q : ℕ) {M : ℝ} (hM : 0 ≤ M) (r : ℕ) :
    0 ≤ residueBound q M r := by
  unfold residueBound
  split <;> positivity

lemma geom_by_residue {q k B : ℕ} {a : ℤ} {t M : ℝ}
    (hq : 0 < q) (hk : k < q) (hM : 0 ≤ M)
    (ht : |t - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ)^2) :
    let r := shiftedResidue q a ⌊(q : ℝ) * ((B : ℝ) * t)⌋ k
    geomBound M ((B + k : ℕ) * t) ≤ residueBound q M r + residueBound q M (q-r) := by
  let z := ⌊(q : ℝ) * ((B : ℝ) * t)⌋
  let r := shiftedResidue q a z k
  let d := min r (q-r)
  change _ ≤ _ + residueBound q M (q-r)
  suffices hh : geomBound M ((B + k : ℕ) * t) ≤ residueBound q M d by
    rcases le_total r (q-r) with h | h
    · rw [show d = r from min_eq_left h] at hh
      linarith [residueBound_nonneg q hM (q-r)]
    · rw [show d = q-r from min_eq_right h] at hh
      linarith [residueBound_nonneg q hM r]
  by_cases hd : d ≤ 3
  · rw [residueBound, if_pos hd]
    exact geomBound_le _ _
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hzlo : (z : ℝ) ≤ (q : ℝ) * (B * t) := Int.floor_le _
  have hzhi : (q : ℝ) * (B * t) < (z : ℝ) + 1 := Int.lt_floor_add_one _
  have hz : |B * t - (z : ℝ) / q| ≤ 1 / q := by
    have h₀ : 0 ≤ (B : ℝ) * t - (z : ℝ) / q := sub_nonneg.mpr <|
      (div_le_iff₀ hqR).mpr (by linarith)
    rw [abs_of_nonneg h₀, sub_le_iff_le_add, ← add_div, le_div_iff₀ hqR]
    linarith
  have hkerror : |(k : ℝ) * (t - (a : ℝ) / q)| ≤ 1 / q := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    calc
      _ ≤ (q : ℝ) * (1 / (q : ℝ)^2) := mul_le_mul (by exact_mod_cast hk.le) ht (abs_nonneg _) hqR.le
      _ = _ := by field_simp [hqR.ne']
  have herr : |((B + k : ℕ) : ℝ) * t - ((a : ℝ)*k+z)/q| ≤ 2 / q := by
    rw [show ((B + k : ℕ) : ℝ) * t - ((a : ℝ)*k+z)/q =
        (B*t - z/q) + k*(t - a/q) by push_cast; ring]
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ 1/(q : ℝ) + 1/(q : ℝ) := add_le_add hz hkerror
      _ = _ := by ring
  have hnorm := rational_circle_norm hq (a * k + z)
  rw [Int.cast_add, Int.cast_mul, Int.cast_natCast] at hnorm
  change _ = (d : ℝ) / q at hnorm
  have hdiff := circle_lower (((a : ℝ)*k+z)/q) (((B+k : ℕ) : ℝ)*t)
  rw [hnorm, abs_sub_comm] at hdiff
  have hdR : (4 : ℝ) ≤ d := by exact_mod_cast (show 4 ≤ d by omega)
  have hgap : (d : ℝ) / (2 * q) ≤ ‖((((B+k : ℕ) : ℝ)*t) : UnitAddCircle)‖ := by
    have hh : (d : ℝ) / (2 * q) ≤ (d : ℝ) / q - 2 / q := by
      rw [← sub_div, show (d : ℝ) / (2 * q) = ((d : ℝ) / 2) / q by ring]
      exact div_le_div_of_nonneg_right (by linarith) hqR.le
    linarith
  have hdpos : (0 : ℝ) < d := by linarith
  rw [residueBound, if_neg hd]
  convert geomBound_le_of_gap M (by positivity : 0 < (d : ℝ) / (2*q)) hgap using 1
  field_simp [hdpos.ne']

lemma sum_reciprocal (q : ℕ) :
    (∑ j ∈ range (q+1), (j : ℝ)⁻¹) = (harmonic q : ℝ) := by
  rw [Finset.sum_range_succ', harmonic, Rat.cast_sum]
  simp

lemma residueBound_sum (q : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    (∑ r ∈ range (q+1), residueBound q M r) ≤ 4 * M + 2 * q * (1 + Real.log q) := by
  calc
    _ ≤ ∑ r ∈ range (q+1), ((if r ∈ range 4 then M else 0) + 2 * q * (r : ℝ)⁻¹) := by
      apply sum_le_sum
      intro r _
      simp only [mem_range, residueBound]
      simp only [show r < 4 ↔ r ≤ 3 by omega]
      split_ifs
      · exact le_add_of_nonneg_right (by positivity)
      · rw [zero_add]
    _ = (∑ r ∈ (range (q+1)).filter (· ∈ range 4), M) + 2 * q * (harmonic q : ℝ) := by
      rw [sum_add_distrib, sum_filter, ← mul_sum, sum_reciprocal]
    _ ≤ _ := by
      apply add_le_add
      · have h := sum_le_sum_of_subset_of_nonneg (s := (range (q+1)).filter (· ∈ range 4))
          (t := range 4) (f := fun _ => M) (fun _ hr => (mem_filter.mp hr).2) (fun _ _ _ => hM)
        simpa using h
      · exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log q) (by positivity)

lemma geom_block {q : ℕ} {a : ℤ} {t M : ℝ} (hq : 0 < q) (ha : a.natAbs.Coprime q)
    (ht : |t - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ)^2) (hM : 0 ≤ M) (B : ℕ) :
    (∑ k ∈ range q, geomBound M ((B+k : ℕ)*t)) ≤ 8*M+4*q*(1+Real.log q) := by
  let z := ⌊(q : ℝ) * ((B : ℝ) * t)⌋
  let r := shiftedResidue q a z
  have hn : ∀ j, 0 ≤ residueBound q M j := residueBound_nonneg q hM
  have hinj := shiftedResidue_inj ha hq z
  have hmem : ∀ k ∈ range q, r k ∈ range (q+1) := by
    intro k _
    exact mem_range.mpr (Nat.lt_succ_of_lt (shiftedResidue_lt hq a z k))
  have hmem' : ∀ k ∈ range q, q - r k ∈ range (q+1) := fun _ _ => mem_range.mpr (by omega)
  have hinj' : Set.InjOn (fun k => q-r k) (↑(range q) : Set ℕ) := by
    intro x hx y hy h
    apply hinj hx hy
    have h₁ := shiftedResidue_lt hq a z x
    have h₂ := shiftedResidue_lt hq a z y
    change q - shiftedResidue q a z x = q - shiftedResidue q a z y at h
    omega
  calc
    _ ≤ ∑ k ∈ range q, (residueBound q M (r k) + residueBound q M (q-r k)) := by
      apply sum_le_sum
      intro k hk
      exact geom_by_residue hq (mem_range.mp hk) hM ht
    _ ≤ 2 * ∑ j ∈ range (q+1), residueBound q M j := by
      rw [sum_add_distrib, two_mul]
      exact add_le_add
        (sum_le_sum_of_injOn r hmem hinj (fun j _ _ => hn j) (fun _ _ => le_rfl))
        (sum_le_sum_of_injOn (fun k => q-r k) hmem' hinj' (fun j _ _ => hn j) (fun _ _ => le_rfl))
    _ ≤ _ := by linarith [residueBound_sum q hM]

lemma geom_spacing {q : ℕ} {a : ℤ} {t M : ℝ} (hq : 0 < q) (ha : a.natAbs.Coprime q)
    (ht : |t - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ)^2) (hM : 0 ≤ M) (H : ℕ) :
    (∑ h ∈ range (H+1), geomBound M ((h : ℝ)*t)) ≤
      ((H : ℝ)/q + 1) * (8*M + 4*q*(1+Real.log q)) := by
  let S := range (H/q + 1) ×ˢ range q
  let G (j : ℕ × ℕ) := geomBound M (((j.1 * q + j.2 : ℕ) : ℝ)*t)
  let f (h : ℕ) := (h/q,h%q)
  have hf (h : ℕ) : (f h).1*q + (f h).2 = h := by
    simpa [f, add_comm, mul_comm] using Nat.mod_add_div h q
  have hmap (h : ℕ) (hh : h ∈ range (H+1)) : f h ∈ S := by
    simp only [S, f, mem_product, mem_range] at *
    exact ⟨Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)), Nat.mod_lt _ hq⟩
  have hinj : Set.InjOn f (↑(range (H+1)) : Set ℕ) := by
    intro x _ y _ h
    rw [← hf x, ← hf y, h]
  let C := 8*M+4*q*(1+Real.log q)
  have hC : 0 ≤ C := by
    have hl := Real.log_nonneg (show (1 : ℝ) ≤ q by exact_mod_cast hq)
    dsimp [C]
    positivity
  calc
    _ ≤ ∑ j ∈ S, G j := sum_le_sum_of_injOn f hmap hinj (fun _ _ _ => geomBound_nonneg hM _)
      (fun h _ => by
        change _ ≤ geomBound M (↑((f h).1*q+(f h).2)*t)
        rw [hf])
    _ ≤ ((H/q : ℕ) + 1 : ℕ) * C := by
      dsimp only [S]
      rw [sum_product]
      refine (sum_le_sum (g := fun _ => C) fun j _ => geom_block hq ha ht hM (j*q)).trans_eq ?_
      simp [nsmul_eq_mul]
    _ ≤ _ := by
      push_cast
      refine mul_le_mul_of_nonneg_right (add_le_add ?_ le_rfl) hC
      exact (le_div_iff₀ (by exact_mod_cast hq : (0:ℝ) < q)).mpr (by exact_mod_cast Nat.div_mul_le_self H q)

end BalancedGoldbach

end

section

namespace BalancedGoldbach
open Finset ArithmeticFunction OAI.LargePrimeGaps
open scoped BigOperators
open Erdos287MajorArcs (wave wave_norm wave_scale)

lemma weighted_geom_difference {u : ℕ} (c : ℕ → ℝ) (hc : Monotone c) (M : ℝ)
    (hM : (u : ℝ) ≤ M) (t : ℝ) (l : ℕ) (hl : l ≤ u) :
    ‖∑ j ∈ Ioc l u, ((c j - c l : ℝ) : ℂ)*wave j t‖ ≤ (c u-c l)*geomBound M t := by
  induction h : u-l using Nat.strong_induction_on generalizing l with
  | h d ih =>
    by_cases hlt : l < u
    · have hls : l+1 ≤ u := by omega
      have hh := ih (u-(l+1)) (by omega) (l+1) hls rfl
      have he : (∑ j ∈ Ioc l u, ((c j - c l : ℝ) : ℂ)*wave j t) =
          (∑ j ∈ Ioc (l+1) u, ((c j - c (l+1) : ℝ) : ℂ)*wave j t) +
            (↑(c (l+1)-c l : ℝ) : ℂ)*(∑ j ∈ Ioc l u, wave j t) := by
        have hs : Ioc (l+1) u ⊆ Ioc l u := by
          intro j hj
          exact mem_Ioc.mpr ⟨by have := (mem_Ioc.mp hj).1; omega, (mem_Ioc.mp hj).2⟩
        have h0 := sum_subset hs (f := fun j => ((c j - c (l+1) : ℝ) : ℂ)*wave j t)
          (fun j hj hj' => by
            have hj1 : j=l+1 := by simp only [mem_Ioc] at hj hj'; omega
            rw [hj1,sub_self,Complex.ofReal_zero,zero_mul])
        rw [h0,mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro j _
        push_cast
        ring
      rw [he]
      have hc0 : 0 ≤ c (l+1)-c l := sub_nonneg.mpr (hc (by omega))
      have hg := geom_le_bound ((Nat.cast_le.mpr (Nat.sub_le u l)).trans hM) t
      calc
        _ ≤ _ := norm_add_le _ _
        _ ≤ (c u-c (l+1))*geomBound M t + (c (l+1)-c l)*geomBound M t := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0]
          exact add_le_add hh (mul_le_mul_of_nonneg_left hg hc0)
        _ = _ := by ring
    · have he : l=u := by omega
      subst l
      simp

lemma weighted_geom {u : ℕ} (c : ℕ → ℝ) (hc : Monotone c) (hc0 : 0 ≤ c 0)
    (M : ℝ) (hM : (u : ℝ) ≤ M) (t : ℝ) :
    ‖∑ j ∈ Ioc 0 u, (c j : ℂ)*wave j t‖ ≤ c u*geomBound M t := by
  have he : (∑ j ∈ Ioc 0 u, (c j : ℂ)*wave j t) =
      (∑ j ∈ Ioc 0 u, ((c j - c 0 : ℝ) : ℂ)*wave j t) + (c 0 : ℂ)*(∑ j ∈ Ioc 0 u, wave j t) := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    push_cast
    ring
  rw [he]
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ (c u - c 0)*geomBound M t + c 0*geomBound M t := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0]
      refine add_le_add (weighted_geom_difference c hc M hM t 0 (Nat.zero_le _)) ?_
      exact mul_le_mul_of_nonneg_left (geom_le_bound (by simpa using hM) t) hc0
    _ = _ := by ring

noncomputable def arithWave (Y : ℕ) (f : ArithmeticFunction ℝ) (t : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 Y, (f n : ℂ)*wave n t

lemma arithWave_convolution (Y : ℕ) (f g : ArithmeticFunction ℝ) (t : ℝ) :
    arithWave Y (f*g) t = ∑ d ∈ Icc 1 Y, (f d : ℂ)*
      ∑ m ∈ Icc 1 (Y/d), (g m : ℂ)*wave m ((d : ℝ)*t) := by
  unfold arithWave
  simp only [ArithmeticFunction.mul_apply, Complex.ofReal_sum, sum_mul]
  have he (n : ℕ) (hn : n ∈ Icc 1 Y) :
      (∑ p ∈ n.divisorsAntidiagonal, ((f p.1*g p.2 : ℝ) : ℂ)*wave n t) =
        ∑ p ∈ n.divisorsAntidiagonal, (f p.1 : ℂ)*((g p.2 : ℂ)*wave p.2 ((p.1 : ℝ)*t)) := by
    apply sum_congr rfl
    intro p hp
    rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1, Nat.cast_mul, wave_scale]
    push_cast
    ring
  rw [sum_congr rfl he, sum_divisorsAntidiagonal_hyperbola Y
    (fun d m => (f d : ℂ)*((g m : ℂ)*wave m ((d : ℝ)*t)))]
  simp only [mul_sum]

lemma arithWave_add (Y : ℕ) (f g : ArithmeticFunction ℝ) (t : ℝ) :
    arithWave Y (f+g) t = arithWave Y f t + arithWave Y g t := by
  simp [arithWave, add_mul, sum_add_distrib]

lemma arithWave_sub (Y : ℕ) (f g : ArithmeticFunction ℝ) (t : ℝ) :
    arithWave Y (f-g) t = arithWave Y f t - arithWave Y g t := by
  unfold arithWave
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  change ((f n-g n : ℝ) : ℂ)*wave n t = _
  push_cast
  ring

lemma Icc_one_eq_Ioc_zero (u : ℕ) : Icc 1 u = Ioc 0 u := by
  ext j
  simp only [mem_Icc,mem_Ioc]
  omega

lemma norm_of_cutoff {f : ArithmeticFunction ℝ} {Y D : ℕ} {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ d, D < d → f d = 0) (hB : ∀ d ≤ Y, ‖f d‖ ≤ A) (t : ℝ) :
    ‖arithWave Y f t‖ ≤ D*A := by
  have hs : Icc 1 (min Y D) ⊆ Icc 1 Y := by
    intro d hd
    exact mem_Icc.mpr ⟨(mem_Icc.mp hd).1, ((mem_Icc.mp hd).2).trans (min_le_left _ _)⟩
  unfold arithWave
  rw [← sum_subset hs (fun d hd hd' => by
    rw [hf d (by simp only [mem_Icc,le_min_iff] at hd hd'; omega), Complex.ofReal_zero, zero_mul])]
  calc
    _ ≤ ∑ d ∈ Icc 1 (min Y D), ‖(f d : ℂ)*wave d t‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ Icc 1 (min Y D), A := by
      apply sum_le_sum
      intro d hd
      rw [norm_mul, wave_norm, mul_one, Complex.norm_real]
      exact hB d (mem_Icc.mp (hs hd)).2
    _ ≤ _ := by
      rw [Icc_one_eq_Ioc_zero, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right Y D) hA

lemma typeI_bound {Y D q : ℕ} {a : ℤ} {t A B : ℝ} {f g : ArithmeticFunction ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : a.natAbs.Coprime q) (hD : 2*D < q)
    (ht : |t - (a : ℝ)/(q : ℝ)| ≤ 1/(q : ℝ)^2)
    (hf : ∀ d, D < d → f d = 0) (hf' : ∀ d ≤ Y, ‖f d‖ ≤ A)
    (hg : Monotone g) (hg' : g Y ≤ B) :
    ‖arithWave Y (f*g) t‖ ≤ D*A*B*(2*q) := by
  have hs : Icc 1 (min Y D) ⊆ Icc 1 Y := by
    intro d hd
    exact mem_Icc.mpr ⟨(mem_Icc.mp hd).1, ((mem_Icc.mp hd).2).trans (min_le_left _ _)⟩
  rw [arithWave_convolution, ← sum_subset hs (fun d hd hd' => by
    rw [hf d (by simp only [mem_Icc,le_min_iff] at hd hd'; omega), Complex.ofReal_zero, zero_mul])]
  calc
    _ ≤ ∑ d ∈ Icc 1 (min Y D), ‖(f d : ℂ)* (∑ m ∈ Icc 1 (Y/d), (g m : ℂ)*wave m ((d : ℝ)*t))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _d ∈ Icc 1 (min Y D), A*B*(2*q) := by
      apply sum_le_sum
      intro d hd
      rw [norm_mul, Complex.norm_real, Icc_one_eq_Ioc_zero]
      have hd' := mem_Icc.mp hd
      have hc : 0 ≤ g (Y/d) := by simpa using hg (Nat.zero_le (Y/d))
      have hh := weighted_geom g hg (by simp) (Y/d : ℕ) le_rfl ((d : ℝ)*t)
      have hp := geom_small_index (M := ((Y/d : ℕ) : ℝ)) ha hd'.1
        (by have := hd'.2.trans (min_le_right Y D); omega) ht
      have hy : g (Y/d) ≤ B := (hg (Nat.div_le_self _ _)).trans hg'
      have hh' := mul_le_mul hy hp (geomBound_nonneg (Nat.cast_nonneg _) _) hB
      rw [mul_assoc]
      exact mul_le_mul (hf' d (mem_Icc.mp (hs hd)).2) (hh.trans hh') (norm_nonneg _) hA
    _ ≤ _ := by
      rw [Icc_one_eq_Ioc_zero, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
      calc
        _ ≤ (D : ℝ)*(A*B*(2*q)) := mul_le_mul_of_nonneg_right
          (by exact_mod_cast min_le_right Y D) (by positivity)
        _ = _ := by ring

lemma log_mono : Monotone (ArithmeticFunction.log : ℕ → ℝ) := by
  intro a b hab
  change Real.log (a : ℝ) ≤ Real.log (b : ℝ)
  by_cases ha : a=0
  · subst a
    simp only [Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg b
  · exact Real.log_le_log (by positivity) (Nat.cast_le.mpr hab)

lemma zeta_mono : Monotone ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) : ℕ → ℝ) := by
  intro a b hab
  by_cases ha : a=0
  · subst a
    simp only [ArithmeticFunction.map_zero]
    simp [ArithmeticFunction.zeta_apply]
    split_ifs <;> norm_num
  · have hb : b ≠ 0 := by omega
    simp [ArithmeticFunction.zeta_apply, ha, hb]

noncomputable def shortVaughan (U V : ℕ) : ArithmeticFunction ℝ :=
  arithmeticCutoff V (ArithmeticFunction.moebius : ArithmeticFunction ℝ) * arithmeticCutoff U vonMangoldt

lemma shortVaughan_zero {U V d : ℕ} (hd : U*V < d) : shortVaughan U V d = 0 := by
  rw [shortVaughan, ArithmeticFunction.mul_apply]
  apply sum_eq_zero
  intro p hp
  have he := (Nat.mem_divisorsAntidiagonal.mp hp).1
  by_cases h₁ : p.1 ≤ V
  · have h₂ : ¬ p.2 ≤ U := by
      intro h₂
      have := Nat.mul_le_mul h₁ h₂
      rw [he, mul_comm V U] at this
      omega
    simp [arithmeticCutoff_apply, h₂]
  · simp [arithmeticCutoff_apply, h₁]

lemma norm_moebius_cast (d : ℕ) : ‖(ArithmeticFunction.moebius d : ℝ)‖ ≤ 1 := by
  rw [Real.norm_eq_abs]
  exact_mod_cast abs_moebius_le_one (n := d)

lemma shortVaughan_bound (U V d : ℕ) : ‖shortVaughan U V d‖ ≤ Real.log d := by
  rw [shortVaughan, ArithmeticFunction.mul_apply]
  calc
    _ ≤ ∑ p ∈ d.divisorsAntidiagonal,
        ‖arithmeticCutoff V (ArithmeticFunction.moebius : ArithmeticFunction ℝ) p.1 *
          arithmeticCutoff U vonMangoldt p.2‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ d.divisorsAntidiagonal, vonMangoldt p.2 := by
      apply sum_le_sum
      intro p hp
      have h₁ : ‖arithmeticCutoff V (ArithmeticFunction.moebius : ArithmeticFunction ℝ) p.1‖ ≤ 1 := by
        rw [arithmeticCutoff_apply]
        split_ifs
        · exact norm_moebius_cast _
        · simp
      have h₂ : ‖arithmeticCutoff U vonMangoldt p.2‖ ≤ vonMangoldt p.2 := by
        rw [arithmeticCutoff_apply]
        split_ifs <;> simp [Real.norm_of_nonneg vonMangoldt_nonneg, vonMangoldt_nonneg]
      rw [norm_mul, ← one_mul (vonMangoldt p.2)]
      exact mul_le_mul h₁ h₂ (norm_nonneg _) zero_le_one
    _ = _ := by
      rw [← vonMangoldt_sum]
      rw [← Nat.map_div_left_divisors, sum_map]
      rfl

end BalancedGoldbach

end

section

namespace BalancedGoldbach
open Finset
open scoped BigOperators ComplexConjugate
open Erdos287MajorArcs (wave wave_add wave_add_right wave_flip wave_norm wave_scale)

lemma sum_geom_diff {M : ℝ} (hM : 0 ≤ M) (t : ℝ) {j N : ℕ} (hj : j ≤ N)
    {s : Finset ℕ} (hs : s ⊆ range (N+1)) :
    (∑ k ∈ s, geomBound M (((j : ℝ)-k)*t)) ≤
      2 * ∑ d ∈ range (N+1), geomBound M ((d : ℝ)*t) := by
  rw [← sum_filter_add_sum_filter_not (p := fun k => k ≤ j), two_mul]
  apply add_le_add
  · apply sum_le_sum_of_injOn (fun k => j-k) _ _ (fun d _ _ => geomBound_nonneg hM _) _
    · intro k hk
      exact mem_range.mpr (by omega)
    · intro k hk l hl h
      have hk' := (mem_filter.mp hk).2
      have hl' := (mem_filter.mp hl).2
      change j-k = j-l at h
      omega
    · intro k hk
      rw [Nat.cast_sub (mem_filter.mp hk).2]
  · apply sum_le_sum_of_injOn (fun k => k-j) _ _ (fun d _ _ => geomBound_nonneg hM _) _
    · intro k hk
      have hk' := mem_range.mp (hs (mem_filter.mp hk).1)
      exact mem_range.mpr (by omega)
    · intro k hk l hl h
      have hk' := (mem_filter.mp hk).2
      have hl' := (mem_filter.mp hl).2
      change k-j = l-j at h
      omega
    · intro k hk
      have hjk : j ≤ k := by have := (mem_filter.mp hk).2; omega
      rw [Nat.cast_sub hjk, show ((j : ℝ)-k)*t = -(((k : ℝ)-j)*t) by ring, geomBound_neg]

noncomputable def innerWave (s : Finset ℕ) (b : ℕ → ℂ) (d : ℕ → ℕ) (t : ℝ) (m : ℕ) : ℂ :=
  ∑ j ∈ s, if m ≤ d j then b j * wave m ((j : ℝ)*t) else 0

lemma wave_mul_conj (m j k : ℕ) (t : ℝ) :
    wave m ((j : ℝ)*t) * conj (wave m ((k : ℝ)*t)) = wave m (((j : ℝ)-k)*t) := by
  rw [← wave_flip, ← wave_add_right]
  congr 1
  ring

lemma innerWave_energy {b : ℕ → ℂ} {s : Finset ℕ} (hb : ∀ j ∈ s, ‖b j‖ ≤ 1) (d : ℕ → ℕ)
    (M : ℕ) (t : ℝ) :
    (∑ m ∈ Ioc M (2*M), ‖innerWave s b d t m‖^2) ≤
      ∑ j ∈ s, ∑ k ∈ s, geomBound M (((j : ℝ)-k)*t) := by
  let T := Ioc M (2*M)
  let C (j k m : ℕ) : ℂ := if m ≤ min (d j) (d k) then
    (b j * conj (b k)) * wave m (((j : ℝ)-k)*t) else 0
  have he (m : ℕ) : ((‖innerWave s b d t m‖^2 : ℝ) : ℂ) = ∑ j ∈ s, ∑ k ∈ s, C j k m := by
    rw [Complex.sq_norm, ← Complex.mul_conj]
    unfold innerWave
    rw [map_sum, sum_mul_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    simp only [C, le_min_iff]
    by_cases hj : m ≤ d j <;> by_cases hk : m ≤ d k
    · rw [if_pos hj, if_pos hk, if_pos ⟨hj,hk⟩, map_mul, mul_mul_mul_comm, wave_mul_conj]
    · simp [hj,hk]
    · simp [hj,hk]
    · simp [hj,hk]
  have he' : ((↑(∑ m ∈ T, ‖innerWave s b d t m‖^2) : ℝ) : ℂ) =
      ∑ j ∈ s, ∑ k ∈ s, ∑ m ∈ T, C j k m := by
    simp only [Complex.ofReal_sum, he]
    rw [sum_comm (s := T)]
    exact sum_congr rfl fun j _ => sum_comm
  have hnn : 0 ≤ ∑ m ∈ T, ‖innerWave s b d t m‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hf (j k : ℕ) : (T.filter fun m => m ≤ min (d j) (d k)) = Ioc M (min (2*M) (min (d j) (d k))) := by
    ext m
    simp [T, and_assoc]
  calc
    _ = ‖((↑(∑ m ∈ T, ‖innerWave s b d t m‖^2) : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
    _ ≤ ∑ j ∈ s, ∑ k ∈ s, ‖∑ m ∈ T, C j k m‖ := by
      rw [he']
      exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ _ := by
      refine sum_le_sum fun j hj => sum_le_sum fun k hk => ?_
      dsimp only [C]
      rw [← sum_filter, hf, ← mul_sum, norm_mul, norm_mul, Complex.norm_conj]
      have hlen : min (2*M) (min (d j) (d k)) - M ≤ M := by
        have := min_le_left (2*M) (min (d j) (d k))
        omega
      have hc : ‖b j‖ * ‖b k‖ ≤ 1 := by
        simpa using mul_le_mul (hb j hj) (hb k hk) (norm_nonneg _) zero_le_one
      exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans
        (geom_le_bound (Nat.cast_le.mpr hlen) _)

lemma bilinear_block {q : ℕ} {a : ℤ} {t L : ℝ} (hq : 0 < q) (ha : a.natAbs.Coprime q)
    (ht : |t - (a : ℝ)/(q : ℝ)| ≤ 1/(q : ℝ)^2) {s : Finset ℕ} {N : ℕ}
    (hs : s ⊆ Ioc 0 N) (M : ℕ) (d : ℕ → ℕ) (u b : ℕ → ℂ)
    (hu : ∀ m ∈ Ioc M (2*M), ‖u m‖ ≤ L) (hb : ∀ k ∈ s, ‖b k‖ ≤ 1) :
    ‖∑ m ∈ Ioc M (2*M), u m * innerWave s b d t m‖^2 ≤
      ((M : ℝ)*L^2) * (2*(N : ℝ)*((N : ℝ)/q+1) * (8*M+4*q*(1+Real.log q))) := by
  let T := Ioc M (2*M)
  let F := innerWave s b d t
  have hT : T.card = M := by simp [T]; omega
  have hcount : (s.card : ℝ) ≤ N := by exact_mod_cast (show s.card ≤ N by simpa using card_le_card hs)
  have hs' : s ⊆ range (N+1) := fun j hj => mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp (hs hj)).2)
  have hX : (∑ m ∈ T, ‖u m‖^2) ≤ (M : ℝ)*L^2 := by
    calc
      _ ≤ ∑ _m ∈ T, L^2 := sum_le_sum fun m hm => pow_le_pow_left₀ (norm_nonneg _) (hu m hm) _
      _ = _ := by rw [sum_const, nsmul_eq_mul, hT]
  let B := ((N : ℝ)/q+1) * (8*M+4*q*(1+Real.log q))
  have hB : 0 ≤ B := le_trans (sum_nonneg fun _ _ => geomBound_nonneg (Nat.cast_nonneg M) _)
    (geom_spacing hq ha ht (Nat.cast_nonneg M) N)
  have hy : (∑ m ∈ T, ‖F m‖^2) ≤ 2*(N : ℝ)*B := by
    calc
      _ ≤ ∑ j ∈ s, ∑ k ∈ s, geomBound M (((j : ℝ)-k)*t) := innerWave_energy hb d M t
      _ ≤ ∑ _j ∈ s, 2*B := by
        refine sum_le_sum fun j hj => (sum_geom_diff (Nat.cast_nonneg M) t
          (mem_Ioc.mp (hs hj)).2 hs').trans ?_
        exact mul_le_mul_of_nonneg_left (geom_spacing hq ha ht (Nat.cast_nonneg M) N) (by norm_num)
      _ = 2*(s.card : ℝ)*B := by rw [sum_const,nsmul_eq_mul]; ring
      _ ≤ _ := by gcongr
  have hnorm : ‖∑ m ∈ T, u m * F m‖ ≤ ∑ m ∈ T, ‖u m‖ * ‖F m‖ := by
    simpa only [norm_mul] using norm_sum_le T (fun m => u m * F m)
  calc
    _ ≤ (∑ m ∈ T, ‖u m‖ * ‖F m‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hnorm _
    _ ≤ (∑ m ∈ T, ‖u m‖^2) * ∑ m ∈ T, ‖F m‖^2 :=
      sum_mul_sq_le_sq_mul_sq T (fun m => ‖u m‖) (fun m => ‖F m‖)
    _ ≤ (M : ℝ)*L^2*(2*(N : ℝ)*B) := mul_le_mul hX hy (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = _ := by dsimp [B]; ring

lemma bilinear_block_small {X L U : ℝ} {M N q : ℕ} {z : ℂ}
    (hX : 0 < X) (hL : 1 ≤ L) (hU : L^20 ≤ U)
    (hM : (M : ℝ) ≤ X/U) (hN : (N : ℝ) ≤ X/U) (hMN : (M : ℝ)*N ≤ X)
    (hqL : L^60 ≤ (q : ℝ)) (hqX : (q : ℝ) ≤ X/L^60) (hlog : Real.log q ≤ L)
    (hz : ‖z‖^2 ≤ ((M : ℝ)*L^2) * (2*(N : ℝ)*((N : ℝ)/q+1) * (8*M+4*q*(1+Real.log q)))) :
    ‖z‖ ≤ 12*X/L^8 := by
  have hLp : 0 < L := by linarith
  have h20 : 0 < L^20 := by positivity
  have h20' : L^20 ≤ L^60 := pow_le_pow_right₀ hL (by decide : 20 ≤ 60)
  have hq : 0 < (q : ℝ) := h20.trans_le (h20'.trans hqL)
  have hqM : (q : ℝ) ≤ X/L^20 := hqX.trans (div_le_div_of_nonneg_left hX.le h20 h20')
  have hM' := hM.trans (div_le_div_of_nonneg_left hX.le h20 hU)
  have hN' := hN.trans (div_le_div_of_nonneg_left hX.le h20 hU)
  have hq' := div_le_div_of_nonneg_left hX.le h20 (h20'.trans hqL)
  have hm : (M : ℝ)*N/q + M ≤ 2*(X/L^20) := by
    linarith [div_le_div_of_nonneg_right hMN hq.le]
  have hn : (N : ℝ)+q ≤ 2*(X/L^20) := by linarith
  have hlog0 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by exact_mod_cast hq))
  have hl : 1 + Real.log q ≤ 2*L := by linarith
  have hp := mul_le_mul hn hl (by linarith) (by positivity)
  have hb : 8*((M : ℝ)*N/q+M)+4*((N : ℝ)+q)*(1+Real.log q) ≤ 32*L*(X/L^20) := by
    nlinarith only [hm, hp, mul_le_mul_of_nonneg_right hL (show 0 ≤ X/L^20 by positivity)]
  have he : ((M : ℝ)*L^2)*(2*(N : ℝ)*((N : ℝ)/q+1)*(8*M+4*q*(1+Real.log q))) =
      (M*N:ℝ)*(2*L^2)*(8*((M : ℝ)*N/q+M)+4*((N : ℝ)+q)*(1+Real.log q)) := by
    field_simp [hq.ne']
  rw [he] at hz
  have hnon : 0 ≤ 8*((M : ℝ)*N/q+M)+4*((N : ℝ)+q)*(1+Real.log q) := by positivity
  have hc := mul_le_mul (mul_le_mul_of_nonneg_right hMN (show 0 ≤ 2*L^2 by positivity))
    hb hnon (show 0 ≤ X*(2*L^2) by positivity)
  have hd : X*(2*L^2)*(32*L*(X/L^20)) ≤ (12*X/L^8)^2 := by
    apply (le_of_mul_le_mul_right _ (show 0 < L^20 by positivity))
    have heq : X * (2 * L^2) * (32 * L*(X/L^20))*L^20 = 64*X^2*L^3 := by
      field_simp [hLp.ne']; ring
    have heq' : (12*X/L^8)^2 * L^20 = 144*X^2*L^4 := by field_simp [hLp.ne']; ring
    rw [heq,heq']
    have hpL : L^3 ≤ L^4 := pow_le_pow_right₀ hL (by decide)
    nlinarith only [mul_le_mul_of_nonneg_left hpL (show 0 ≤ X^2 by positivity),
      show 0 ≤ X^2*L^4 by positivity]
  have hz' := hz.trans (hc.trans hd)
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hz'

end BalancedGoldbach

end

section

/-! ## The minor-arc estimate for von Mangoldt weights -/

namespace BalancedGoldbach
open Finset ArithmeticFunction OAI.LargePrimeGaps
open scoped BigOperators
open Erdos287MajorArcs (wave wave_norm wave_scale primeWave)

lemma restrict_innerWave {Y K U m : ℕ} (hm : 0 < m) (hK : Y/m ≤ K) (t : ℝ)
    (b : ℕ → ℂ) (hb : ∀ j ≤ U, b j = 0) :
    (∑ j ∈ Icc 1 (Y/m), b j * wave j ((m : ℝ)*t)) =
      innerWave (Ioc U K) b (Y / ·) t m := by
  have hs : Ioc U (Y/m) ⊆ Icc 1 (Y/m) := by
    intro j hj
    exact mem_Icc.mpr ⟨by have := (mem_Ioc.mp hj).1; omega, (mem_Ioc.mp hj).2⟩
  have he : ((Ioc U K).filter (fun j => m ≤ Y/j)) = Ioc U (Y/m) := by
    ext j
    simp only [mem_filter,mem_Ioc]
    constructor
    · rintro ⟨⟨hj,_⟩,hmj⟩
      have hj' : 0 < j := by omega
      rw [Nat.le_div_iff_mul_le hj', mul_comm, ← Nat.le_div_iff_mul_le hm] at hmj
      exact ⟨hj,hmj⟩
    · rintro ⟨hj,hmj⟩
      have hj' : 0 < j := by omega
      have hcap : j ≤ K := hmj.trans hK
      have hmj' : m ≤ Y/j := (Nat.le_div_iff_mul_le hj').mpr (by
        simpa [mul_comm] using (Nat.le_div_iff_mul_le hm).mp hmj)
      exact ⟨⟨hj,hcap⟩,hmj'⟩
  rw [← sum_subset hs (fun j hj hj' => by
    rw [hb j (by simp only [mem_Icc,mem_Ioc] at hj hj'; omega), zero_mul]),
    innerWave, ← sum_filter, he]
  apply sum_congr rfl
  intro j _
  rw [wave_scale, wave_scale, mul_comm (j : ℝ) m]

lemma arithWave_typeII {X Y U q : ℕ} {a : ℤ} {t : ℝ} {f g : ArithmeticFunction ℝ}
    (hX : 2 ≤ X) (hY : Y ≤ X) (hL : 1 ≤ Real.log X)
    (h20 : Real.log X ^ 20 ≤ (X : ℝ))
    (hUd : U = 2 ^ dyadicExponent (Real.log X ^ 20))
    (hqL : Real.log X ^ 60 ≤ (q : ℝ)) (hqX : (q : ℝ) ≤ (X : ℝ)/Real.log X^60)
    (ha : a.natAbs.Coprime q) (ht : |t - (a : ℝ)/(q : ℝ)| ≤ 1/(q : ℝ)^2)
    (hf : ∀ n ≤ X, ‖f n‖ ≤ Real.log X) (hf0 : ∀ n ≤ U, f n = 0)
    (hg : ∀ n, ‖g n‖ ≤ 1) (hg0 : ∀ n ≤ U, g n = 0) :
    ‖arithWave Y (f*g) t‖ ≤ 72*(X : ℝ)/Real.log X^7 := by
  let L := Real.log (X : ℝ)
  let r := dyadicExponent (L^20)
  let k := dyadicExponent (X+1:ℕ)
  have hrk : r ≤ k := dyadicExponent_mono (by push_cast; linarith)
  have hk := vaughanBinaryExponent_bounds hX hL
  have hkX : X ≤ 2^k := (Nat.le_succ X).trans hk.1
  have hU : 0 < U := by rw [hUd]; positivity
  have hU' : L^20 ≤ (U : ℝ) := by
    rw [hUd]
    exact (dyadicUpper_bounds (show 1 ≤ L^20 from one_le_pow₀ hL)).1.le
  have hq : 0 < q := by
    have h : (0:ℝ) < q := lt_of_lt_of_le (by positivity : 0 < L^60) hqL
    exact_mod_cast h
  have hq' : q ≤ X := by
    have hp : (1:ℝ) ≤ L^60 := one_le_pow₀ hL
    exact_mod_cast hqX.trans (div_le_self (Nat.cast_nonneg X) hp)
  have hlogq : Real.log q ≤ L := Real.log_le_log (by positivity) (by exact_mod_cast hq')
  let b (j : ℕ) : ℂ := g j
  let u (m : ℕ) : ℂ := if m ≤ X then (f m : ℂ) else 0
  let F (m : ℕ) : ℂ := u m * innerWave (Ioc U X) b (Y / ·) t m
  have hu (m : ℕ) : ‖u m‖ ≤ L := by
    dsimp [u,L]
    split_ifs with h
    · rw [Complex.norm_real]
      exact hf m h
    · simp; linarith
  have hb (j : ℕ) : ‖b j‖ ≤ 1 := by rw [show b j = ((g j : ℝ) : ℂ) from rfl, Complex.norm_real]; exact hg j
  have hb0 (j : ℕ) (hj : j ≤ U) : b j = 0 := by simp [b,hg0 j hj]
  have hsum : arithWave Y (f*g) t = ∑ m ∈ Ioc U (2^k), F m := by
    rw [arithWave_convolution]
    have hs : Ioc U Y ⊆ Icc 1 Y := by
      intro m hm
      obtain ⟨hm₀,hm₁⟩ := mem_Ioc.mp hm
      exact mem_Icc.mpr ⟨by omega,hm₁⟩
    rw [← sum_subset hs (fun m hm hm' => by
      have hmU : m ≤ U := by simp only [mem_Ioc,mem_Icc] at hm hm'; omega
      rw [hf0 m hmU,Complex.ofReal_zero,zero_mul])]
    have hl : Ioc U Y ⊆ Ioc U (2^k) := fun j hj => mem_Ioc.mpr
      ⟨(mem_Ioc.mp hj).1, (mem_Ioc.mp hj).2.trans (hY.trans hkX)⟩
    rw [← sum_subset hl (fun m hm hm' => by
      have hmY : Y < m := by simp only [mem_Ioc] at hm hm'; omega
      dsimp [F, innerWave]
      rw [sum_eq_zero (fun j hj => by
        have hj' : 0 < j := by have := (mem_Ioc.mp hj).1; omega
        rw [if_neg (by have := Nat.div_le_self Y j; omega)]), mul_zero])]
    apply sum_congr rfl
    intro m hm
    obtain ⟨hmU,hmY⟩ := mem_Ioc.mp hm
    have hmX := hmY.trans hY
    rw [restrict_innerWave (by omega : 0 < m) ((Nat.div_le_self Y m).trans hY) t b hb0]
    simp [F, u, hmX]
  have hblock (j : ℕ) (hj : j ∈ range (k-r)) :
      ‖∑ m ∈ Ioc (2^(r+j)) (2^(r+j+1)), F m‖ ≤ 12*(X : ℝ)/L^8 := by
    let M : ℕ := 2^(r+j)
    have hM : 0 < M := by dsimp [M]; positivity
    have hUM : U ≤ M := by
      rw [hUd]
      change (2:ℕ)^r ≤ 2^(r+j)
      exact pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) (by omega)
    rw [show 2^(r+j+1) = 2*M by rw [pow_succ]; exact mul_comm _ _]
    by_cases hcut : M ≤ X/U
    · let N := X/M
      have hM' : (M : ℝ) ≤ (X : ℝ)/(U : ℝ) := by
        apply (le_div_iff₀ (by positivity : (0:ℝ) < U)).mpr
        exact_mod_cast (Nat.le_div_iff_mul_le hU).mp hcut
      have hN' : (N : ℝ) ≤ (X : ℝ)/(U : ℝ) := by
        apply (le_div_iff₀ (by positivity : (0:ℝ) < U)).mpr
        have hh : N*M ≤ X := Nat.div_mul_le_self X M
        exact_mod_cast (Nat.mul_le_mul_left N hUM).trans hh
      have hMN : (M : ℝ)*N ≤ X := by
        rw [mul_comm]
        exact_mod_cast Nat.div_mul_le_self X M
      have hrow (m : ℕ) (hm : m ∈ Ioc M (2*M)) :
          F m = u m * innerWave (Ioc U N) b (Y / ·) t m := by
        have hm₀ : 0 < m := by have := (mem_Ioc.mp hm).1; omega
        have hle : Y/m ≤ N := (Nat.div_le_div_right hY).trans (Nat.div_le_div_left (mem_Ioc.mp hm).1.le hM)
        dsimp only [F]
        rw [← restrict_innerWave hm₀ ((Nat.div_le_self Y m).trans hY) t b hb0,
          restrict_innerWave hm₀ hle t b hb0]
      rw [sum_congr rfl hrow]
      have hs : Ioc U N ⊆ Ioc 0 N := fun j hj => mem_Ioc.mpr
        ⟨by have := (mem_Ioc.mp hj).1; omega,(mem_Ioc.mp hj).2⟩
      exact bilinear_block_small (by positivity) hL hU' hM' hN' hMN hqL hqX hlogq
        (bilinear_block hq ha ht hs M (Y / ·) u b (fun m _ => hu m) (fun n _ => hb n))
    · have hrow (m : ℕ) (hm : m ∈ Ioc M (2*M)) : F m = 0 := by
        dsimp [F, innerWave]
        rw [sum_eq_zero (fun j hj => by
          have hj' : U ≤ j := (mem_Ioc.mp hj).1.le
          have hj'' : Y/j ≤ X/U := (Nat.div_le_div_right hY).trans (Nat.div_le_div_left hj' hU)
          rw [if_neg (by have := (mem_Ioc.mp hm).1; omega)]), mul_zero]
      rw [sum_eq_zero hrow, norm_zero]
      positivity
  rw [hsum, show U = 2^r from hUd, show k = r+(k-r) by omega, sum_Ioc_dyadic]
  calc
    _ ≤ ∑ j ∈ range (k-r), ‖∑ m ∈ Ioc (2^(r+j)) (2^(r+j+1)), F m‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ range (k-r), 12*(X : ℝ)/L^8 := sum_le_sum hblock
    _ ≤ _ := by
      rw [sum_const, card_range, nsmul_eq_mul]
      have hcast : ((k-r : ℕ) : ℝ) ≤ 6*L :=
        (Nat.cast_le.mpr (Nat.sub_le k r)).trans hk.2
      calc
        _ ≤ (6*L)*(12*(X : ℝ)/L^8) := mul_le_mul_of_nonneg_right hcast (by positivity)
        _ = _ := by
          change (6*L)*(12*(X : ℝ)/L^8) = 72*(X : ℝ)/L^7
          field_simp [show L ≠ 0 by linarith]
          ring

set_option maxHeartbeats 1000000 in
lemma minor_vonMangoldt {X Y q : ℕ} {a : ℤ} {t : ℝ}
    (hX : 2 ≤ X) (hY : Y ≤ X) (hL : 2 ≤ Real.log X) (hbig : Real.log X ^ 28 ≤ (X : ℝ))
    (hqL : Real.log X ^ 60 ≤ (q : ℝ)) (hqX : (q : ℝ) ≤ (X : ℝ)/Real.log X^60)
    (ha : a.natAbs.Coprime q) (ht : |t - (a : ℝ)/(q : ℝ)| ≤ 1/(q : ℝ)^2) :
    ‖arithWave Y vonMangoldt t‖ ≤ 100 * (X : ℝ) / Real.log X ^ 7 := by
  let L := Real.log (X : ℝ)
  have hL₁ : 1 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  let U : ℕ := 2 ^ dyadicExponent (L^20)
  have h20 := pow_le_pow_right₀ hL₁ (by decide : 20 ≤ 28)
  have h20' := h20.trans hbig
  have hU : (U : ℝ) ≤ 2*L^20 := (dyadicUpper_bounds (one_le_pow₀ hL₁ : 1 ≤ L^20)).2
  have hs : (↑(U*U) : ℝ) ≤ 4*L^40 := by
    rw [Nat.cast_mul, ← pow_two]
    calc
      _ ≤ (2*L^20)^2 := pow_le_pow_left₀ (Nat.cast_nonneg U) hU _
      _ = _ := by ring
  have hUpos : 0 < U := by dsimp [U]; positivity
  have hsmall : 2*(U*U) < q := by
    have hL20 : (2:ℝ)^20 ≤ L^20 := pow_le_pow_left₀ (by norm_num) hL _
    have hL40 : 0 < L^40 := by positivity
    have hp : 8*L^40 < L^60 := by
      rw [show L^60 = L^20 * L^40 by ring]
      exact mul_lt_mul_of_pos_right (by norm_num at hL20 ⊢; linarith) hL40
    exact_mod_cast (show (2:ℝ)*(↑(U*U) : ℝ) < q by linarith [hp.trans_le hqL])
  have hsmall' : 2*U < q := (Nat.mul_le_mul_left 2 (show U ≤ U*U by exact Nat.le_mul_of_pos_right _ hUpos)).trans_lt hsmall
  have hlog (d : ℕ) (hd : d ≤ X) : Real.log d ≤ L := by
    by_cases hd0 : d=0
    · subst d
      simp; linarith
    · exact Real.log_le_log (by positivity) (by exact_mod_cast hd)
  let g : ArithmeticFunction ℝ := ArithmeticFunction.moebius - arithmeticCutoff U ArithmeticFunction.moebius
  let f := vaughanSecondCoefficient U
  let c := shortVaughan U U
  have hg (n : ℕ) : g n = if n ≤ U then 0 else (ArithmeticFunction.moebius n : ℝ) := by
    change (ArithmeticFunction.moebius n : ℝ) - arithmeticCutoff U ArithmeticFunction.moebius n = _
    simp only [arithmeticCutoff_apply, ArithmeticFunction.intCoe_apply]
    split_ifs <;> simp
  have hv : arithWave Y vonMangoldt t =
      arithWave Y (arithmeticCutoff U vonMangoldt) t +
      arithWave Y (arithmeticCutoff U ArithmeticFunction.moebius * ArithmeticFunction.log) t -
      arithWave Y (c * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) t +
      arithWave Y (f*g) t := by
    have hlast : g * (vonMangoldt-arithmeticCutoff U vonMangoldt) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ) = f*g := by
      dsimp only [f,vaughanSecondCoefficient]
      ac_rfl
    conv_lhs => rw [vaughan_identity U U]
    rw [arithWave_add, arithWave_sub, arithWave_add]
    exact congrArg (fun z => arithWave Y (arithmeticCutoff U vonMangoldt) t +
      arithWave Y (arithmeticCutoff U ArithmeticFunction.moebius * ArithmeticFunction.log) t -
      arithWave Y (c * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) t + arithWave Y z t) hlast
  have h0 := norm_of_cutoff (D := U) (A := L) (Y := Y) hLp.le
    (f := arithmeticCutoff U vonMangoldt) (fun d hd => by simp [arithmeticCutoff_apply, hd.not_ge])
    (fun d hd => by
      rw [arithmeticCutoff_apply]
      split_ifs
      · rw [Real.norm_of_nonneg vonMangoldt_nonneg]
        exact vonMangoldt_le_log.trans (hlog d (hd.trans hY))
      · simpa using hLp.le) t
  have h1 := typeI_bound (Y := Y) (A := 1) (B := L) (f := arithmeticCutoff U ArithmeticFunction.moebius)
    (g := ArithmeticFunction.log) zero_le_one hLp.le ha hsmall' ht
    (fun d hd => by simp [arithmeticCutoff_apply, hd.not_ge])
    (fun d _ => by rw [arithmeticCutoff_apply]; split_ifs; exact norm_moebius_cast _; simp)
    log_mono (hlog Y hY)
  have h2 := typeI_bound (Y := Y) (A := L) (B := 1) (f := c) (g := ArithmeticFunction.zeta)
    hLp.le zero_le_one ha hsmall ht (fun d hd => shortVaughan_zero hd)
    (fun d hd => (shortVaughan_bound U U d).trans (hlog d (hd.trans hY))) zeta_mono (by
      by_cases hy : Y=0 <;> simp [ArithmeticFunction.zeta_apply,hy])
  have h3 := arithWave_typeII hX hY hL₁ h20' rfl hqL hqX ha ht
    (f := f) (g := g) (fun n hn => by
      rw [Real.norm_of_nonneg (vaughanSecondCoefficient_nonneg U n)]
      exact (vaughanSecondCoefficient_le_log U n).trans (hlog n hn))
    (fun n hn => vaughanSecondCoefficient_zero_of_le hn)
    (fun n => by rw [hg]; split_ifs; simp; exact norm_moebius_cast _)
    (fun n hn => by
      change n ≤ U at hn
      rw [hg, if_pos hn])
  have hsum : ‖arithWave Y vonMangoldt t‖ ≤ (U : ℝ)*L + (U : ℝ)*1*L*(2*q) +
      (↑(U*U) : ℝ)*L*1*(2*q) + 72*(X : ℝ)/L^7 := by
    rw [hv]
    exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add h0 h1)) h2)) h3)
  have hqX' : (q : ℝ)*L^60 ≤ (X : ℝ) := (le_div_iff₀ (pow_pos hLp _)).mp hqX
  have h₀ : (U : ℝ)*L ≤ 2*(X : ℝ)/L^7 := by
    apply (le_div_iff₀ (pow_pos hLp _)).mpr
    have := mul_le_mul_of_nonneg_right hU (show 0 ≤ L*L^7 by positivity)
    have hEq : 2*L^20*(L*L^7) = 2*L^28 := by ring
    rw [hEq] at this
    nlinarith only [this,hbig]
  have h₁ : (U : ℝ)*1*L*(2*q) ≤ 4*(X : ℝ)/L^7 := by
    apply (le_div_iff₀ (pow_pos hLp _)).mpr
    have hpow : L^28 ≤ L^60 := pow_le_pow_right₀ hL₁ (by decide)
    have hmul := mul_le_mul_of_nonneg_right hU (show 0 ≤ L*(2*(q:ℝ))*L^7 by positivity)
    have hEq : 2*L^20*(L*(2*(q:ℝ))*L^7) = 4*((q:ℝ)*L^28) := by ring
    rw [hEq] at hmul
    nlinarith only [hmul,mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg q : (0:ℝ) ≤ q), hqX']
  have h₂ : (↑(U*U) : ℝ)*L*1*(2*q) ≤ 8*(X : ℝ)/L^7 := by
    apply (le_div_iff₀ (pow_pos hLp _)).mpr
    have hpow : L^48 ≤ L^60 := pow_le_pow_right₀ hL₁ (by decide)
    have hmul := mul_le_mul_of_nonneg_right hs (show 0 ≤ L*(2*(q:ℝ))*L^7 by positivity)
    have hEq : 4*L^40*(L*(2*(q:ℝ))*L^7) = 8*((q:ℝ)*L^48) := by ring
    rw [hEq] at hmul
    nlinarith only [hmul,mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg q : (0:ℝ) ≤ q), hqX']
  calc
    _ ≤ 2*(X : ℝ)/L^7 + 4*(X : ℝ)/L^7 + 8*(X : ℝ)/L^7 + 72*(X : ℝ)/L^7 :=
      hsum.trans (add_le_add (add_le_add (add_le_add h₀ h₁) h₂) le_rfl)
    _ = 86*(X : ℝ)/L^7 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg X)) (by positivity)

end BalancedGoldbach

end

section

namespace BalancedGoldbach
open Finset ArithmeticFunction
open scoped BigOperators
open Erdos287MajorArcs (wave wave_add_right wave_flip wave_norm)

lemma squareReciprocalSum (Q : ℕ) :
    (∑ k ∈ Ioc 0 Q, ((k : ℝ)⁻¹)^2) ≤ 7/4 := by
  have hstrong (j : ℕ) : (∑ k ∈ Ioc 0 (j+2), ((k : ℝ)⁻¹)^2) ≤ 7/4 - (↑(j+2) : ℝ)⁻¹ := by
    induction j with
    | zero =>
      have hs : Ioc 0 (0+2) = ({1, 2} : Finset ℕ) := by decide
      rw [hs]
      norm_num
    | succ j ih =>
      rw [show j.succ + 2 = (j+2)+1 by omega, sum_Ioc_succ_top (Nat.zero_le _)]
      have hj : 0 < (↑(j+2) : ℝ) := by positivity
      have hj' : 0 < ((↑(j+2) : ℝ)+1) := by positivity
      have hd : (((↑(j+2) : ℝ)+1)⁻¹)^2 ≤ (↑(j+2) : ℝ)⁻¹ - ((↑(j+2) : ℝ)+1)⁻¹ := by
        have h₀ : (↑(j+2) : ℝ)⁻¹ ≥ ((↑(j+2) : ℝ)+1)⁻¹ := inv_anti₀ hj (by linarith)
        have h₁ := mul_le_mul_of_nonneg_right h₀ (inv_nonneg.mpr hj'.le)
        have he : (↑(j+2) : ℝ)⁻¹ * ((↑(j+2) : ℝ)+1)⁻¹ =
            (↑(j+2) : ℝ)⁻¹ - ((↑(j+2) : ℝ)+1)⁻¹ := by field_simp [hj.ne', hj'.ne']; ring
        nlinarith only [h₁,he]
      rw [Nat.cast_add, Nat.cast_one]
      linarith
  cases Q with
  | zero => simp; norm_num
  | succ Q =>
    cases Q with
    | zero =>
      have h : Ioc 0 1 = ({1} : Finset ℕ) := by decide
      rw [h]
      norm_num
    | succ j =>
      change _ ≤ (7/4 : ℝ)
      exact (hstrong j).trans (sub_le_self _ (by positivity))

noncomputable def primeSeriesWeight (p : ℕ) : ℝ := ((p : ℝ)-1)⁻¹ ^ 2

lemma oddPrimeWeight_sum (Q : ℕ) :
    (∑ p ∈ (Icc 3 Q).filter Nat.Prime, primeSeriesWeight p) ≤ 7/16 := by
  let P := (Icc 3 Q).filter Nat.Prime
  let f (p : ℕ) := (p-1)/2
  have hf (p : ℕ) (hp : p ∈ P) : 2 * f p + 1 = p := by
    obtain ⟨hp',hpP⟩ := mem_filter.mp hp
    have hl := (mem_Icc.mp hp').1
    obtain ⟨k,hk⟩ := hpP.odd_of_ne_two (by omega)
    dsimp [f]
    omega
  calc
    _ ≤ ∑ k ∈ Ioc 0 Q, (1/4 : ℝ) * ((k : ℝ)⁻¹)^2 := by
      refine sum_le_sum_of_injOn f ?_ ?_ (fun _ _ _ => by positivity) ?_
      · intro p hp
        have hpQ := (mem_Icc.mp (mem_filter.mp hp).1).2
        have hp3 := (mem_Icc.mp (mem_filter.mp hp).1).1
        exact mem_Ioc.mpr ⟨by have := hf p hp; omega, by have := hf p hp; omega⟩
      · intro p hp q hq h
        have := hf p hp
        have := hf q hq
        omega
      · intro p hp
        have hh : (p : ℝ) = 2 * (f p : ℝ) + 1 := by exact_mod_cast (hf p hp).symm
        rw [primeSeriesWeight, hh]
        have hx : 0 < f p := (mem_Ioc.mp (show f p ∈ Ioc 0 Q from mem_Ioc.mpr
          ⟨by have := hf p hp; have := (mem_Icc.mp (mem_filter.mp hp).1).1; omega, by
            have := hf p hp; have := (mem_Icc.mp (mem_filter.mp hp).1).2; omega⟩)).1
        have hne : (f p : ℝ) ≠ 0 := by positivity
        rw [show 2*(f p : ℝ)+1-1 = 2*(f p : ℝ) by ring, mul_inv_rev]
        exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum]
      linarith [mul_le_mul_of_nonneg_left (squareReciprocalSum Q) (by norm_num : (0 : ℝ) ≤ 1/4)]

noncomputable def seriesWeight (q : ℕ) : ℝ :=
  if Squarefree q then ((q.totient : ℝ)⁻¹)^2 else 0

lemma squarefree_totient_prod {q : ℕ} (h : Squarefree q) :
    q.totient = ∏ p ∈ q.primeFactors, (p-1) := by
  have hprod := Nat.prod_primeFactors_of_squarefree h
  have hφ := Nat.totient_mul_prod_primeFactors q
  rw [hprod, mul_comm q.totient] at hφ
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h.ne_zero) hφ

lemma seriesWeight_sum {Q : ℕ} (hQ : 2 ≤ Q) :
    (∑ q ∈ Icc 1 Q, seriesWeight q) ≤ 7/2 := by
  classical
  let P := (Icc 2 Q).filter Nat.Prime
  let R := (Icc 3 Q).filter Nat.Prime
  have hP : P = insert 2 R := by
    ext p
    simp only [P,R,mem_filter,mem_Icc,mem_insert]
    constructor
    · rintro ⟨⟨hp, hpQ⟩,hpP⟩
      by_cases h : p=2
      · exact Or.inl h
      · exact Or.inr ⟨⟨by omega,hpQ⟩,hpP⟩
    · rintro (rfl | ⟨⟨hp, hpQ⟩,hpP⟩)
      · exact ⟨⟨le_rfl,hQ⟩,Nat.prime_two⟩
      · exact ⟨⟨by omega,hpQ⟩,hpP⟩
  have hR : 2 ∉ R := by simp [R]
  calc
    _ = ∑ q ∈ (Icc 1 Q).filter Squarefree, seriesWeight q := by
      rw [sum_filter]
      refine sum_congr rfl fun q _ => ?_
      by_cases h : Squarefree q <;> simp [seriesWeight,h]
    _ ≤ ∑ s ∈ P.powerset, ∏ p ∈ s, primeSeriesWeight p := by
      refine sum_le_sum_of_injOn Nat.primeFactors ?_ ?_ (fun _ _ _ => prod_nonneg fun _ _ => by
        unfold primeSeriesWeight; positivity) ?_
      · intro q hq
        obtain ⟨hqI,hqS⟩ := mem_filter.mp hq
        apply mem_powerset.mpr
        intro p hp
        have ⟨hpP,hpq,_⟩ := Nat.mem_primeFactors.mp hp
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpP.two_le,
          (Nat.le_of_dvd hqS.ne_zero.bot_lt hpq).trans (mem_Icc.mp hqI).2⟩, hpP⟩
      · intro q hq r hr h
        rw [← Nat.prod_primeFactors_of_squarefree (mem_filter.mp hq).2, h,
          Nat.prod_primeFactors_of_squarefree (mem_filter.mp hr).2]
      · intro q hq
        rw [seriesWeight, if_pos (mem_filter.mp hq).2, squarefree_totient_prod (mem_filter.mp hq).2,
          Nat.cast_prod, ← Finset.prod_inv_distrib, ← Finset.prod_pow]
        exact le_of_eq (prod_congr rfl fun p hp => by
          rw [primeSeriesWeight, Nat.cast_sub (Nat.mem_primeFactors.mp hp).1.one_lt.le, Nat.cast_one])
    _ = 2 * ∏ p ∈ R, (1 + primeSeriesWeight p) := by
      rw [← prod_one_add, hP, prod_insert hR]
      norm_num [primeSeriesWeight]
    _ ≤ _ := by
      have hE := Real.prod_one_add_le_exp_sum R (f := primeSeriesWeight) fun i => by
        unfold primeSeriesWeight; positivity
      have hI := Real.exp_le_exp.mpr (oddPrimeWeight_sum Q)
      have hnum := Real.exp_le_two_add_div_two_sub (x := (7/16 : ℝ)) (by norm_num) (by norm_num)
      have h := hE.trans (hI.trans hnum)
      norm_num at h
      linarith

noncomputable def density (q : ℕ) : ℝ := (moebius q : ℝ) / (q.totient : ℝ)

lemma density_abs_le {q : ℕ} (hq : 0 < q) : |density q| ≤ 1 := by
  have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hμ : |(moebius q : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := q))
  have hφ0 : |(q.totient : ℝ)| = (q.totient : ℝ) := abs_of_nonneg (by positivity)
  rw [density, abs_div, hφ0, div_le_one (by linarith)]
  exact hμ.trans hφ

noncomputable def ramanujanTerm (n q : ℕ) : ℝ :=
  ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
    density q ^ 3 * (wave (-(n : ℝ)) ((a : ℝ)/q)).re

lemma term_abs_bound (n q : ℕ) (hq : 0 < q) : |ramanujanTerm n q| ≤ seriesWeight q := by
  by_cases hs : Squarefree q
  · have hμ : |(moebius q : ℝ)| = 1 := by exact_mod_cast abs_moebius_eq_one_of_squarefree hs
    have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
    have hcard : ((range q).filter (fun a => Nat.Coprime a q)).card = q.totient := by simp [Nat.totient_eq_card_coprime, Nat.coprime_comm]
    rw [seriesWeight, if_pos hs, ramanujanTerm]
    calc
      _ ≤ ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
          |density q ^ 3 * (wave (-(n : ℝ)) ((a : ℝ)/q)).re| := by
        simpa only [Real.norm_eq_abs] using norm_sum_le ((range q).filter (fun a => Nat.Coprime a q))
          (fun a => density q ^ 3 * (wave (-(n : ℝ)) ((a : ℝ)/q)).re)
      _ ≤ ∑ _a ∈ (range q).filter (fun a => Nat.Coprime a q), ((q.totient : ℝ)⁻¹)^3 := by
        refine sum_le_sum fun a _ => ?_
        have hr : |(wave (-(n : ℝ)) ((a : ℝ)/q)).re| ≤ 1 :=
          (Complex.abs_re_le_norm _).trans_eq (wave_norm _ _)
        rw [abs_mul, abs_pow, density, abs_div, hμ, abs_of_pos hφ, one_div]
        exact mul_le_of_le_one_right (by positivity) hr
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, hcard]
        field_simp [hφ.ne']
  · simp [ramanujanTerm, seriesWeight, density, hs, moebius_eq_zero_of_not_squarefree hs]

lemma ramanujan_one (n : ℕ) : ramanujanTerm n 1 = 1 := by
  have h : (range 1).filter (fun a => Nat.Coprime a 1) = ({0} : Finset ℕ) := by decide
  rw [ramanujanTerm,h,sum_singleton]
  norm_num [density, wave]

lemma ramanujan_two (n : ℕ) (hn : Odd n) : ramanujanTerm n 2 = 1 := by
  have h : (range 2).filter (fun a => Nat.Coprime a 2) = ({1} : Finset ℕ) := by decide
  rw [ramanujanTerm,h,sum_singleton]
  have hμ := moebius_apply_prime Nat.prime_two
  have hφ : Nat.totient 2 = 1 := by decide
  have hd : density 2 = -1 := by simp [density, hφ, hμ]
  have he : wave (-(n : ℝ)) (1/2) = (-1 : ℂ) := by
    obtain ⟨k,hk⟩ := hn
    have hc : -(n : ℝ) * (1/2) = ((-(k : ℤ) : ℤ) : ℝ) + -(1/2) := by
      rw [hk]; push_cast; ring
    have hw : wave (-(n : ℝ)) (1/2) = wave 1 ((-(k : ℤ) : ℤ) + (-(1/2) : ℝ)) := by
      unfold wave
      congr 2
      rw [← hc]
      ring
    rw [hw,wave_add_right,wave_int,one_mul]
    unfold wave
    have he : (↑(2 * Real.pi * (1 * (-(1/2))) : ℝ) : ℂ) * Complex.I = -(Real.pi * Complex.I) := by
      push_cast
      ring
    rw [he,Complex.exp_neg,Complex.exp_pi_mul_I]
    norm_num
  norm_num [hd, he]

lemma singularSeries_lower {Q n : ℕ} (hQ : 2 ≤ Q) (hn : Odd n) :
    1/2 ≤ ∑ q ∈ Icc 1 Q, ramanujanTerm n q := by
  have h : ∀ q ∈ Icc 1 Q, (if q ≤ 2 then (2 : ℝ) else 0) - seriesWeight q ≤ ramanujanTerm n q := by
    intro q hq
    have hqP := (mem_Icc.mp hq).1
    by_cases hq' : q ≤ 2
    · rw [if_pos hq']
      obtain h | h : q=1 ∨ q=2 := by omega
      · subst q
        rw [ramanujan_one]
        norm_num [seriesWeight]
      · subst q
        rw [ramanujan_two _ hn]
        have hS : Squarefree 2 := Nat.prime_two.squarefree
        have hφ : Nat.totient 2 = 1 := by decide
        norm_num [seriesWeight,hS,hφ]
    · rw [if_neg hq',zero_sub]
      exact (abs_le.mp (term_abs_bound n q hqP)).1
  have hs := sum_le_sum h
  rw [sum_sub_distrib, ← sum_filter] at hs
  have hfilter : (Icc 1 Q).filter (fun q => q ≤ 2) = Icc 1 2 := by
    ext q
    simp only [mem_filter,mem_Icc]
    omega
  rw [hfilter] at hs
  have h4 : (∑ _q ∈ Icc 1 2, (2 : ℝ)) = 4 := by
    rw [sum_const, show (Icc 1 2 : Finset ℕ).card = 2 by decide]
    norm_num
  rw [h4] at hs
  linarith [seriesWeight_sum hQ]

end BalancedGoldbach

end

section

/-! ## Fourier orthogonality and the balanced interval -/

namespace BalancedGoldbach
open Finset MeasureTheory
open scoped BigOperators ComplexConjugate Interval
open Erdos287MajorArcs (wave wave_add wave_add_right wave_flip wave_norm wave_re wave_scale
  continuous_wave_right)

noncomputable def trigSum (s : Finset ℕ) (u : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ k ∈ s, (u k : ℂ) * wave k t

noncomputable def trigCube (s : Finset ℕ) (u : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  trigSum s u t ^ 3 * wave (-(n : ℝ)) t

lemma continuous_trigSum (s : Finset ℕ) (u : ℕ → ℝ) : Continuous (trigSum s u) :=
  continuous_finsetSum _ (fun k _ => continuous_const.mul (continuous_wave_right (k : ℝ)))

lemma continuous_trigCube (s : Finset ℕ) (u : ℕ → ℝ) (n : ℕ) : Continuous (trigCube s u n) :=
  ((continuous_trigSum s u).pow 3).mul (continuous_wave_right _)

lemma trigCube_flip (s : Finset ℕ) (u : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    trigCube s u n (-t) = conj (trigCube s u n t) := by
  simp [trigCube, trigSum, wave_flip, map_sum, map_mul, map_pow]

lemma integral_re_wave_int (k : ℤ) (l : ℝ) :
    (∫ t in Set.Icc l (l+1), (wave k t).re) = if k=0 then 1 else 0 := by
  have hw : wave (k : ℝ) 1 = 1 := by
    rw [show wave (k : ℝ) 1 = wave 1 (k : ℝ) by
      unfold wave
      congr 1
      push_cast
      ring, wave_int]
  have hp : Function.Periodic (fun t => (wave (k : ℝ) t).re) 1 := by
    intro t
    change (wave (k : ℝ) (t+1)).re = (wave (k : ℝ) t).re
    rw [wave_add_right,hw,mul_one]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : l ≤ l+1),
    hp.intervalIntegral_add_eq l 0, zero_add]
  simp only [wave_re, ← mul_assoc]
  by_cases hk : k=0
  · simp [hk]
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hcoef : 2*Real.pi*(k : ℝ) ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left Real.cos hcoef, integral_cos]
  rw [mul_one,mul_zero,Real.sin_zero,sub_zero,if_neg hk]
  have hsin : Real.sin (2*Real.pi*(k : ℝ)) = 0 := by
    convert Real.sin_int_mul_pi (2*k) using 2
    push_cast
    ring
  rw [hsin,smul_zero]

lemma trigSum_sq_integral (s : Finset ℕ) (u : ℕ → ℝ) (l : ℝ) :
    (∫ t in Set.Icc l (l+1), ‖trigSum s u t‖^2) = ∑ j ∈ s, u j ^ 2 := by
  classical
  have hp (t : ℝ) : ‖trigSum s u t‖^2 =
      ∑ j ∈ s, ∑ k ∈ s, u j * u k * (wave (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) t).re := by
    have he : (((‖trigSum s u t‖^2 : ℝ)) : ℂ) = trigSum s u t * conj (trigSum s u t) := by
      rw [Complex.sq_norm, Complex.mul_conj]
    rw [trigSum, map_sum, sum_mul_sum] at he
    have hr := congrArg Complex.re he
    simp only [Complex.ofReal_re, Complex.re_sum, map_mul, Complex.conj_ofReal, ← wave_flip] at hr
    rw [trigSum,hr]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    rw [mul_mul_mul_comm, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
    have he : wave (k : ℝ) (-t) = wave (-(k : ℝ)) t := by
      unfold wave
      congr 1
      push_cast
      ring
    rw [he, ← wave_add]
    push_cast
    rfl
  simp_rw [hp]
  have hcont (j k : ℕ) : Continuous (fun t => u j*u k *
      (wave (((j : ℤ)-(k : ℤ) : ℤ) : ℝ) t).re) :=
    (Complex.continuous_re.comp (continuous_wave_right _)).const_mul _
  rw [integral_finsetSum s (fun j _ => (continuous_finsetSum s (fun k _ => hcont j k)).integrableOn_Icc)]
  apply sum_congr rfl
  intro j hj
  rw [integral_finsetSum s (fun k _ => (hcont j k).integrableOn_Icc)]
  rw [sum_eq_single_of_mem j hj]
  · rw [integral_const_mul, integral_re_wave_int]
    simp [pow_two]
  · intro k _ hk
    rw [integral_const_mul, integral_re_wave_int, if_neg (by omega : (j : ℤ)-(k : ℤ) ≠ 0), mul_zero]

lemma trigCube_integral (s : Finset ℕ) (u : ℕ → ℝ) (n : ℕ) (l : ℝ) :
    (∫ t in Set.Icc l (l+1), (trigCube s u n t).re) =
      ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, if i+j+k=n then u i*u j*u k else 0 := by
  classical
  have he (t : ℝ) : (trigCube s u n t).re = ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s,
      u i*u j*u k*(wave (((i : ℤ)+(j : ℤ)+(k : ℤ)-(n : ℤ) : ℤ) : ℝ) t).re := by
    rw [trigCube,trigSum,show (3:ℕ) = 2+1 by decide, pow_succ,pow_two, sum_mul_sum, sum_mul_sum]
    simp only [sum_mul,Complex.re_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    have hp : (u i : ℂ)*wave i t * ((u j : ℂ)*wave j t) * ((u k : ℂ)*wave k t) *
        wave (-(n : ℝ)) t =
          ((u i*u j*u k : ℝ) : ℂ)*wave (((i : ℤ)+(j : ℤ)+(k : ℤ)-(n : ℤ) : ℤ) : ℝ) t := by
      rw [show (u i : ℂ)*wave i t * ((u j : ℂ)*wave j t) * ((u k : ℂ)*wave k t) * wave (-(n : ℝ)) t =
        ((u i*u j*u k : ℝ) : ℂ)*(wave i t * wave j t * wave k t * wave (-(n : ℝ)) t) by push_cast; ring]
      rw [← wave_add, ← wave_add, ← wave_add]
      push_cast
      rfl
    rw [← Complex.re_ofReal_mul, ← hp]
    congr 1
    ring
  simp_rw [he]
  have hcont (i j k : ℕ) : Continuous (fun t => u i*u j*u k *
      (wave (((i : ℤ)+(j : ℤ)+(k : ℤ)-(n : ℤ) : ℤ) : ℝ) t).re) :=
    (Complex.continuous_re.comp (continuous_wave_right _)).const_mul _
  rw [integral_finsetSum s (fun i _ => (continuous_finsetSum _ fun j _ =>
    continuous_finsetSum _ fun k _ => hcont i j k).integrableOn_Icc)]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum s (fun j _ => (continuous_finsetSum _ fun k _ => hcont i j k).integrableOn_Icc)]
  apply sum_congr rfl
  intro j _
  rw [integral_finsetSum s (fun k _ => (hcont i j k).integrableOn_Icc)]
  apply sum_congr rfl
  intro k _
  rw [integral_const_mul, integral_re_wave_int]
  simp [show (i : ℤ)+(j : ℤ)+(k : ℤ)-(n : ℤ) = 0 ↔ i+j+k=n by omega]

def lowerEnd (n : ℕ) : ℕ := n/4
def upperEnd (n : ℕ) : ℕ := 5*n/12
def balancedInterval (n : ℕ) : Finset ℕ := Ioc (lowerEnd n) (upperEnd n)

lemma window_order (n : ℕ) : lowerEnd n ≤ upperEnd n ∧ upperEnd n ≤ n := by
  unfold lowerEnd upperEnd
  omega

lemma window_mem_real {n p : ℕ} (h : p ∈ balancedInterval n) :
    (n : ℝ)/6 < p ∧ (p : ℝ) < (n : ℝ)/2 := by
  have hh := mem_Ioc.mp h
  unfold lowerEnd upperEnd at hh
  have ha : n < 6*p := by omega
  have hb : 2*p < n := by omega
  have ha' : (n : ℝ) < 6*(p : ℝ) := by exact_mod_cast ha
  have hb' : (2 : ℝ)*(p : ℝ) < n := by exact_mod_cast hb
  constructor <;> linarith

noncomputable def primeLog (k : ℕ) : ℝ := if Nat.Prime k then Real.log k else 0

lemma primeLog_nonneg (k : ℕ) : 0 ≤ primeLog k := by
  unfold primeLog
  split_ifs
  · exact Real.log_natCast_nonneg k
  · rfl

lemma primeLog_le {k n : ℕ} (hk : k ≤ n) : primeLog k ≤ Real.log n := by
  unfold primeLog
  split_ifs with hp
  · exact Real.log_le_log (by have := hp.pos; positivity) (by exact_mod_cast hk)
  · exact Real.log_natCast_nonneg n

lemma prime_trigSum (n : ℕ) (t : ℝ) : trigSum (balancedInterval n) primeLog t =
    Erdos287MajorArcs.primeWave (balancedInterval n) t := by
  rw [trigSum, Erdos287MajorArcs.primeWave, sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases hp : Nat.Prime p <;> simp [primeLog,hp]

lemma trigSum_norm_bound (s : Finset ℕ) (u : ℕ → ℝ) {C : ℝ}
    (hC : ∀ j ∈ s, |u j| ≤ C) (t : ℝ) : ‖trigSum s u t‖ ≤ s.card*C := by
  unfold trigSum
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro j hj
  rw [norm_mul, wave_norm, mul_one, Complex.norm_real,Real.norm_eq_abs]
  exact hC j hj

lemma balancedIntegral_nonzero {n : ℕ} {l : ℝ}
    (h : 0 < ∫ t in Set.Icc l (l+1), (trigCube (balancedInterval n) primeLog n t).re) :
    ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ n = p₁+p₂+p₃ ∧
        (n : ℝ)/6 < p₁ ∧ (p₁ : ℝ) < (n : ℝ)/2 ∧
        (n : ℝ)/6 < p₂ ∧ (p₂ : ℝ) < (n : ℝ)/2 ∧
        (n : ℝ)/6 < p₃ ∧ (p₃ : ℝ) < (n : ℝ)/2 := by
  classical
  by_contra hn
  rw [trigCube_integral] at h
  have hz : (∑ i ∈ balancedInterval n, ∑ j ∈ balancedInterval n, ∑ k ∈ balancedInterval n,
      if i+j+k=n then primeLog i*primeLog j*primeLog k else 0) = 0 := by
    apply sum_eq_zero
    intro i hi
    apply sum_eq_zero
    intro j hj
    apply sum_eq_zero
    intro k hk
    by_cases hsum : i+j+k=n
    · by_cases hiP : i.Prime <;> by_cases hjP : j.Prime <;> by_cases hkP : k.Prime
      · have ⟨hl,hu⟩ := window_mem_real hi
        have ⟨hl',hu'⟩ := window_mem_real hj
        have ⟨hl'',hu''⟩ := window_mem_real hk
        exact (hn ⟨i,j,k,hiP,hjP,hkP,hsum.symm,hl,hu,hl',hu',hl'',hu''⟩).elim
      all_goals simp [primeLog,hiP,hjP,hkP]
    · simp [hsum]
  linarith

lemma latticeIntegral_lower {n : ℕ} (hn : 96 ≤ n) (l : ℝ) :
    (n : ℝ)^2/9216 ≤ ∫ t in Set.Icc l (l+1), (trigCube (balancedInterval n) (fun _ => 1) n t).re := by
  classical
  let R := Ioc (5*n/16) (n/3)
  let W := balancedInterval n
  have hsub : R ⊆ W := by
    intro a ha
    obtain ⟨ha₀,ha₁⟩ := mem_Ioc.mp ha
    unfold W balancedInterval lowerEnd upperEnd
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  have hcard : (n : ℝ)/96 ≤ (R.card : ℝ) := by
    rw [show R.card = n/3 - 5*n/16 by simp [R] ]
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 96)).mpr
    exact_mod_cast (show n ≤ (n/3 - 5*n/16)*96 by omega)
  have hmass (i j : ℕ) (hi : i ∈ R) (hj : j ∈ R) :
      (1 : ℝ) ≤ ∑ k ∈ W, if i+j+k=n then 1 else 0 := by
    obtain ⟨hi₀,hi₁⟩ := mem_Ioc.mp hi
    obtain ⟨hj₀,hj₁⟩ := mem_Ioc.mp hj
    let k := n-i-j
    have hk : k ∈ W := by
      unfold W balancedInterval lowerEnd upperEnd
      apply mem_Ioc.mpr
      dsimp [k]
      omega
    have hsum : i+j+k=n := by dsimp [k]; omega
    simpa [hsum] using (single_le_sum (f := fun k => if i+j+k=n then (1:ℝ) else 0)
      (fun a _ => by split_ifs <;> norm_num) hk)
  rw [trigCube_integral]
  simp only [mul_one]
  have hsq : (n : ℝ)^2/9216 ≤ (R.card : ℝ)^2 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ (n : ℝ)/96) hcard 2
    linarith only [h, show ((n : ℝ)/96)^2 = (n : ℝ)^2/9216 by ring]
  refine hsq.trans ?_
  calc
    _ = ∑ _i ∈ R, ∑ _j ∈ R, (1 : ℝ) := by simp [pow_two]
    _ ≤ ∑ i ∈ R, ∑ j ∈ R, ∑ k ∈ W, if i+j+k=n then (1 : ℝ) else 0 :=
      sum_le_sum fun i hi => sum_le_sum fun j hj => hmass i j hi hj
    _ ≤ _ := by
      apply (sum_le_sum fun i hi => sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => ?_)).trans
      · exact sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => sum_nonneg fun j _ =>
          sum_nonneg fun k _ => by split_ifs <;> norm_num)
      · exact sum_nonneg fun k _ => by split_ifs <;> norm_num

lemma cubeIntegral_set_bound {s : Finset ℕ} {u : ℕ → ℝ} {n : ℕ} {l C : ℝ} {A : Set ℝ}
    (hA : MeasurableSet A) (hsub : A ⊆ Set.Icc l (l+1)) (hC : 0 ≤ C)
    (hb : ∀ t ∈ A, ‖trigSum s u t‖ ≤ C) :
    |∫ t in A, (trigCube s u n t).re| ≤ C * ∑ j ∈ s, u j ^ 2 := by
  have hcont : Continuous (fun t => ‖trigSum s u t‖^2) := (continuous_trigSum s u).norm.pow 2
  have hInt : IntegrableOn (fun t => ‖trigSum s u t‖^2) (Set.Icc l (l+1)) := hcont.integrableOn_Icc
  calc
    _ ≤ ∫ t in A, ‖(trigCube s u n t).re‖ := by rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ t in A, C * ‖trigSum s u t‖^2 := by
      apply setIntegral_mono_on (((Complex.continuous_re.comp (continuous_trigCube s u n)).norm.integrableOn_Icc).mono_set hsub)
        ((hcont.const_mul C).integrableOn_Icc.mono_set hsub) hA
      intro t ht
      rw [Real.norm_eq_abs]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [trigCube,norm_mul,wave_norm,mul_one,norm_pow,show (3:ℕ)=1+2 by decide,pow_add,pow_one]
      exact mul_le_mul_of_nonneg_right (hb t ht) (sq_nonneg _)
    _ ≤ _ := by
      rw [integral_const_mul, ← trigSum_sq_integral s u l]
      refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hInt (ae_of_all _ fun t => sq_nonneg _) hsub.eventuallyLE) hC

end BalancedGoldbach

end

section

open Filter MeasureTheory Asymptotics
open scoped BigOperators Topology ComplexConjugate

namespace Erdos287MajorArcs

lemma balanced_log_power_le_rpow (a : ℝ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ x : ℝ in atTop, (Real.log x)^a ≤ x^s := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop a hs).bound (by norm_num : (0:ℝ)<1),
    eventually_ge_atTop (1:ℝ)] with x h hx
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx) _),
    abs_of_nonneg (Real.rpow_nonneg (by linarith : 0≤x) _), one_mul] using h

open OAI.LargePrimeGaps in
theorem uniform_siegel_walfisz_prefix :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ t ∈ Set.Icc (0 : ℝ) (2 * (N : ℝ)),
      ∀ b : ℕ, 0 < b → (b : ℝ) ≤ Real.log (N : ℝ) ^ 60 → ∀ r < b, Nat.Coprime r b →
      |primeWeight t b r - t / b.totient| ≤ C * (N : ℝ) / Real.log (N : ℝ) ^ 500 := by
  obtain ⟨M, hM, x₀, hx₀, hSW⟩ := siegelWalfisz 500 61 (by norm_num) (by norm_num)
  have hlog := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hsqrt := Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hsmall := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually
    (balanced_log_power_le_rpow 501 (by norm_num : (0 : ℝ) < 1/2))
  let C := M * 2 ^ 501 + 16 + (Real.log 4 + 1)
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  filter_upwards [hlog.eventually_ge_atTop ((2 : ℝ)^61), hsqrt.eventually_ge_atTop x₀, hsmall,
    eventually_ge_atTop (2 : ℕ)] with N hL hcut hs hN
  intro t ht b hb hbL r hr hcop
  let X := (N : ℝ)
  let L := Real.log X
  change (2 : ℝ)^61 ≤ L at hL
  have hX : 2 ≤ X := by
    change (2 : ℝ) ≤ (N : ℝ)
    exact_mod_cast hN
  have hXpos : 0 < X := by linarith
  have hL1 : 1 ≤ L := by norm_num at hL ⊢; linarith
  have hLp : 0 < L := by linarith
  have hLpow : 0 < L ^ 500 := pow_pos hLp _
  have hs' : L ^ 501 ≤ Real.sqrt X := by
    simpa [L, X, Real.sqrt_eq_rpow] using hs
  have hphi : 1 ≤ (b.totient : ℝ) := by exact_mod_cast (Nat.totient_pos.mpr hb)
  by_cases hnear : t ≤ Real.sqrt X
  · have hweight : 0 ≤ primeWeight t b r := by
      apply Finset.sum_nonneg
      intro p hp
      exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.one_lt.le)
    have htheta : primeWeight t b r ≤ Chebyshev.theta t := by
      unfold primeWeight
      rw [Chebyshev.theta_eq_sum_Icc]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le)
    have hw := htheta.trans (Chebyshev.theta_le_log4_mul_x ht.1)
    have ht0 : 0 ≤ t / (b.totient : ℝ) := div_nonneg ht.1 (by linarith)
    have ht1 : t / (b.totient : ℝ) ≤ t := div_le_self ht.1 hphi
    have hdiff : |primeWeight t b r - t / b.totient| ≤ (Real.log 4 + 1) * t := by
      apply abs_le.mpr
      constructor <;> nlinarith [mul_nonneg hlog4 ht.1]
    have hL16 : L ^ 500 ≤ Real.sqrt X :=
      (pow_le_pow_right₀ hL1 (by decide : 500 ≤ 501)).trans hs'
    have hsmall' : Real.sqrt X ≤ X / L ^ 500 := by
      apply (le_div_iff₀ hLpow).mpr
      calc
        _ ≤ Real.sqrt X * Real.sqrt X := mul_le_mul_of_nonneg_left hL16 (Real.sqrt_nonneg _)
        _ = X := Real.mul_self_sqrt hXpos.le
    refine hdiff.trans ((mul_le_mul_of_nonneg_left (hnear.trans hsmall') (by positivity)).trans ?_)
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (show Real.log 4 + 1 ≤ C by
      dsimp [C]; exact le_add_of_nonneg_left (by positivity)) (by positivity)
  · have hfar := lt_of_not_ge hnear
    have ht₀ : x₀ ≤ t := hcut.trans hfar.le
    have htpos : 0 < t := by linarith
    have hLt : L / 2 ≤ Real.log t := by
      rw [← Real.log_sqrt hXpos.le]
      exact Real.log_le_log (Real.sqrt_pos.2 hXpos) hfar.le
    have hLtp : 0 < Real.log t := by linarith
    have hcube : L ^ 60 ≤ Real.log t ^ 61 := by
      have hh : L ≤ 2 * Real.log t := by linarith
      have hbig : (2 : ℝ)^60 ≤ Real.log t := by norm_num at hL ⊢; linarith
      calc
        _ ≤ (2 * Real.log t)^60 := pow_le_pow_left₀ hLp.le hh _
        _ = (2 : ℝ)^60 * Real.log t ^ 60 := by rw [mul_pow]
        _ ≤ Real.log t * Real.log t ^ 60 := mul_le_mul_of_nonneg_right hbig (by positivity)
        _ = _ := by ring
    have hchar (χ : DirichletCharacter ℂ b) : ‖primeCharacterError t χ‖ ≤
        M * t * Real.log t ^ (-(500 : ℝ)) + (Nat.log 2 ⌊t⌋₊ : ℝ) * Real.log b := by
      have hdvd := χ.conductor_dvd_level
      have hcon := Nat.pos_of_dvd_of_pos hdvd hb
      have hconb : (χ.conductor : ℝ) ≤ b := Nat.cast_le.mpr (Nat.le_of_dvd hb hdvd)
      exact (primeCharacterError_le_primitive t hb χ).trans (add_le_add
        (hSW t ht₀ χ.conductor hcon (hconb.trans (hbL.trans (by
          rw [Real.rpow_ofNat]; exact hcube))) χ.primitiveCharacter χ.primitiveCharacter_isPrimitive) le_rfl)
    have hclass : |apWeight ArithmeticFunction.vonMangoldt t b r - t / b.totient| ≤
        M * t * Real.log t ^ (-(500 : ℝ)) + (Nat.log 2 ⌊t⌋₊ : ℝ) * Real.log b := by
      change |residuePrefix ArithmeticFunction.vonMangoldt ⌊t⌋₊ b r - t / b.totient| ≤ _
      refine (endpointClassError_le_character_sum t hb hr hcop).trans ?_
      let : NeZero b := ⟨hb.ne'⟩
      have hcard : Fintype.card (DirichletCharacter ℂ b) = b.totient := by
        simpa only [Nat.card_eq_fintype_card] using
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ b
      apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hphi)).mpr
      exact (Finset.sum_le_sum (fun χ _ => hchar χ)).trans_eq (by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcard, mul_comm])
    have hscale : M * t * Real.log t ^ (-(500 : ℝ)) ≤ (M * 2 ^ 501) * X / L ^ 500 := by
      rw [Real.rpow_neg hLtp.le, Real.rpow_ofNat, ← div_eq_mul_inv]
      calc
        _ ≤ M * (2 * X) / (L / 2)^500 := by
          have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ L / 2) hLt 500
          gcongr
          exact ht.2
        _ = _ := by field_simp [hLp.ne']
    have hlogt : Real.log t ≤ 2 * L := by
      calc
        _ ≤ Real.log (2 * X) := Real.log_le_log htpos ht.2
        _ = Real.log 2 + L := Real.log_mul (by norm_num) hXpos.ne'
        _ ≤ _ := by linarith [Real.log_le_log (by norm_num : (0:ℝ) < 2) hX]
    have hroot : Real.sqrt t ≤ 2 * Real.sqrt X := by
      calc
        _ ≤ Real.sqrt (2 * X) := Real.sqrt_le_sqrt ht.2
        _ = Real.sqrt 2 * Real.sqrt X := Real.sqrt_mul (by norm_num) X
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
          rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
    have htail : 2 * Real.sqrt t * Real.log t ≤ 8 * X / L ^ 500 := by
      calc
        _ ≤ 2 * (2 * Real.sqrt X) * (2 * L) := by gcongr
        _ ≤ _ := by
          apply (le_div_iff₀ hLpow).mpr
          have h := mul_le_mul_of_nonneg_left hs' (Real.sqrt_nonneg X)
          rw [Real.mul_self_sqrt hXpos.le] at h
          nlinarith only [h]
    have hcost : (Nat.log 2 ⌊t⌋₊ : ℝ) * Real.log b ≤ 8 * X / L ^ 500 := by
      have hbt : (b : ℝ) ≤ t :=
        (hbL.trans ((pow_le_pow_right₀ hL1 (by decide : 60 ≤ 501)).trans hs')).trans hfar.le
      have hlogb := (Real.log_le_log (Nat.cast_pos.mpr hb) hbt).trans hlogt
      have hnorm := Real.natLog_le_logb ⌊t⌋₊ 2
      change (Nat.log 2 ⌊t⌋₊ : ℝ) ≤ Real.log (⌊t⌋₊ : ℕ) / Real.log 2 at hnorm
      have hden : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have ht1 : 1 ≤ t := by linarith
      have htfloor : (0 : ℝ) < (⌊t⌋₊ : ℕ) := Nat.cast_pos.mpr (Nat.le_floor (by simpa using ht1))
      have hnum := (Real.log_le_log htfloor (Nat.floor_le htpos.le)).trans hlogt
      have hlog2 : (Nat.log 2 ⌊t⌋₊ : ℝ) ≤ 4 * L := by
        apply hnorm.trans ((div_le_iff₀ hden).mpr (hnum.trans ?_))
        have h := mul_nonneg hLp.le (show 0 ≤ Real.log 2 - 1/2 by linarith [Real.log_two_gt_d9])
        nlinarith only [h]
      have hsmall₂ : L^2 ≤ X/L^500 := by
        apply (le_div_iff₀ hLpow).mpr
        calc
          _ ≤ Real.sqrt X * Real.sqrt X := mul_le_mul
            ((pow_le_pow_right₀ hL1 (by decide : 2 ≤ 501)).trans hs')
            ((pow_le_pow_right₀ hL1 (by decide : 500 ≤ 501)).trans hs') (by positivity) (Real.sqrt_nonneg _)
          _ = X := Real.mul_self_sqrt hXpos.le
      calc
        _ ≤ (4 * L) * (2 * L) := mul_le_mul hlog2 hlogb (Real.log_natCast_nonneg _) (by positivity)
        _ = 8 * L^2 := by ring
        _ ≤ _ := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left hsmall₂ (by norm_num)
    have hprime := residue_prime_power_error (by linarith : 1 ≤ t) b r
    dsimp only at hprime
    rw [← primeWeight_Ioc] at hprime
    calc
      _ ≤ |primeWeight t b r - apWeight ArithmeticFunction.vonMangoldt t b r| +
          |apWeight ArithmeticFunction.vonMangoldt t b r - t / b.totient| := abs_sub_le _ _ _
      _ ≤ 8 * X / L ^ 500 + ((M * 2 ^ 501) * X / L ^ 500 + 8 * X / L ^ 500) :=
        add_le_add (hprime.trans htail) (hclass.trans (add_le_add hscale hcost))
      _ ≤ _ := by
        change 8 * X / L ^ 500 + ((M * 2 ^ 501) * X / L ^ 500 + 8 * X / L ^ 500) ≤ C * X / L ^ 500
        rw [← add_div, ← add_div, ← add_mul, ← add_mul]
        apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hXpos.le) hLpow.le
        rw [add_left_comm (8 : ℝ), show (8 : ℝ) + 8 = 16 by norm_num]
        exact le_add_of_nonneg_right (by positivity)


end Erdos287MajorArcs

end

section

open Filter MeasureTheory Asymptotics
open scoped BigOperators Topology ComplexConjugate

namespace BalancedGoldbach
open Finset
open Erdos287MajorArcs

lemma card_window (n : ℕ) : (balancedInterval n).card ≤ n := by
  rw [balancedInterval,Nat.card_Ioc]
  exact (Nat.sub_le _ _).trans (window_order n).2

lemma discrete_model {l u : ℕ} (hlu : l ≤ u) (β : ℝ) :
    ‖trigSum (Ioc l u) (fun _ => 1) β - (∫ x in Set.Icc (l : ℝ) u, wave x β)‖ ≤
      2 + |2*Real.pi*β| * ((u:ℝ)-l) := by
  have hd (t : ℝ) (ht : t ∈ Set.Icc (l : ℝ) u) : ‖discrepancy (fun _ => 1) 1 t‖ ≤ 1 := by
    have ht0 : 0 ≤ t := (Nat.cast_nonneg l).trans ht.1
    have ht₀ := Nat.floor_le ht0
    have ht₁ := Nat.lt_floor_add_one t
    rw [discrepancy, sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul, mul_one, one_mul]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real,Real.norm_eq_abs]
    push_cast
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h := exponential_discrepancy_bound (fun _ => 1) 1 (Nat.cast_nonneg l)
    (Nat.cast_le.mpr hlu) (2*Real.pi*β) hd
  simpa only [Nat.floor_natCast, mul_one, one_mul, trigSum, Complex.ofReal_one,
    ← wave_eq_angularPhase, ← integral_Icc_eq_integral_Ioc] using h

lemma norm_cube_diff {r : ℝ} {a b : ℂ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) :
    ‖a^3-b^3‖ ≤ ‖a-b‖*(3*r^2) := by
  have hr : 0 ≤ r := (norm_nonneg _).trans ha
  rw [show a^3-b^3 = (a-b)*(a^2+a*b+b^2) by ring, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have h1 := (norm_add_le (a^2+a*b) (b^2)).trans (add_le_add (norm_add_le _ _) le_rfl)
  refine h1.trans ?_
  rw [norm_pow, norm_mul, norm_pow]
  have haa := pow_le_pow_left₀ (norm_nonneg _) ha 2
  have hbb := pow_le_pow_left₀ (norm_nonneg _) hb 2
  have hab := mul_le_mul ha hb (norm_nonneg _) hr
  linarith

noncomputable def primeCubic (n : ℕ) : ℝ → ℂ := trigCube (balancedInterval n) primeLog n
noncomputable def latticeCubic (n : ℕ) : ℝ → ℂ := trigCube (balancedInterval n) (fun _ => 1) n

noncomputable def majorRadius (n : ℕ) : ℝ := Real.log n ^ 60 / n
noncomputable def majorCutoff (n : ℕ) : ℕ := ⌊Real.log n ^ 60⌋₊

noncomputable def latticeLocal (n : ℕ) : ℝ :=
  ∫ β in Set.Icc (-(majorRadius n)) (majorRadius n), (latticeCubic n β).re

lemma norm_lattice (n : ℕ) (t : ℝ) : ‖trigSum (balancedInterval n) (fun _ => 1) t‖ ≤ (n : ℝ) := by
  have h := trigSum_norm_bound (balancedInterval n) (fun _ => 1) (C := 1) (fun _ _ => by norm_num) t
  simpa using h.trans (by simpa using (Nat.cast_le.mpr (card_window n) : ((balancedInterval n).card : ℝ) ≤ n))

lemma norm_prime (n : ℕ) (t : ℝ) : ‖trigSum (balancedInterval n) primeLog t‖ ≤ (n : ℝ)*Real.log n := by
  refine (trigSum_norm_bound (balancedInterval n) primeLog (fun j hj => ?_) t).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_window n)) (Real.log_natCast_nonneg n))
  rw [abs_of_nonneg (primeLog_nonneg _)]
  exact primeLog_le ((mem_Ioc.mp hj).2.trans (window_order n).2)

set_option maxHeartbeats 1000000 in
lemma eventual_major_phase : ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
    ∀ q a : ℕ, 0 < q → q ≤ majorCutoff n → Nat.Coprime a q →
      let α := (a : ℝ) / q
      ∀ β ∈ Set.Icc (-(majorRadius n)) (majorRadius n),
        ‖primeCubic n (α+β) - ((density q ^ 3 : ℝ) : ℂ)*wave (-(n : ℝ)) α * latticeCubic n β‖ ≤
          K * (n : ℝ)^3 / Real.log n ^ 378 := by
  obtain ⟨C,hC,hprefix⟩ := uniform_siegel_walfisz_prefix
  let K := 3*(C+2)*(2+2*Real.pi)
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hn
  have hp := hn.eventually (balanced_log_power_le_rpow 441 one_pos)
  filter_upwards [hprefix, hlog.eventually_ge_atTop 1, hp, eventually_ge_atTop (1:ℕ)] with n hprefix hL hp hn1
  let X := (n : ℝ)
  let L := Real.log X
  change 1 ≤ L at hL
  have hX : 0 < X := Nat.cast_pos.mpr (by omega : 0 < n)
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hp' : L^441 ≤ X := by simpa [L,X] using hp
  intro q a hq hqL hcop α β hβ
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqL' : (q : ℝ) ≤ L^60 := (Nat.le_floor_iff (by positivity)).mp hqL
  have hqX : (q : ℝ) ≤ X := hqL'.trans ((pow_le_pow_right₀ hL (by decide : 60 ≤ 441)).trans hp')
  have hlogq : Real.log q ≤ L := Real.log_le_log hqR hqX
  let l := lowerEnd n
  let u := upperEnd n
  let E := C*X/L^500
  let V := trigSum (balancedInterval n) (fun _ => 1) β
  let W := ∫ x in Set.Icc (l : ℝ) u, wave x β
  have hl : l ≤ u := (window_order n).1
  have hu : u ≤ n := (window_order n).2
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hc : ∀ t ∈ Set.Icc (l : ℝ) u, ∀ r < q, Nat.Coprime r q →
      ‖(∑ p ∈ ((Icc 0 ⌊t⌋₊).filter Nat.Prime).filter (fun p => p % q = r),
        (Real.log (p : ℝ) : ℂ)) - (1 / (q.totient : ℂ)) * (t : ℂ)‖ ≤ E := by
    intro t ht r hr hcop'
    have ht' : t ∈ Set.Icc (0 : ℝ) (2*X) := ⟨(Nat.cast_nonneg _).trans ht.1, by
      have h := ht.2.trans (Nat.cast_le.mpr hu); linarith⟩
    have hb := hprefix t ht' q hq hqL' r hr hcop'
    have heq : (((primeWeight t q r - t / (q.totient : ℝ) : ℝ)) : ℂ) =
        (∑ p ∈ ((Icc 0 ⌊t⌋₊).filter Nat.Prime).filter (fun p => p % q = r),
          (Real.log (p : ℝ) : ℂ)) - (1 / (q.totient : ℂ)) * (t : ℂ) := by
      push_cast [primeWeight]
      ring
    rw [← heq, Complex.norm_real, Real.norm_eq_abs]
    exact hb
  let P := trigSum (balancedInterval n) primeLog (α+β)
  let d := density q
  have hdm : (d : ℂ) = (ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ) := by
    simp [d,density]
  have h1 : ‖P-(d : ℂ)*W‖ ≤ ((q : ℝ)*E+Real.log q)*(2+|2*Real.pi*β| *((u:ℝ)-l)) := by
    dsimp only [P,W]
    rw [prime_trigSum,hdm]
    exact prime_wave_model hq (primitive_wave_root hq hcop) hl hE β hc
  have h2 : ‖V-W‖ ≤ 2+|2*Real.pi*β| *((u:ℝ)-l) := discrete_model hl β
  have hd : ‖(d : ℂ)‖ ≤ 1 := by rw [Complex.norm_real,Real.norm_eq_abs]; exact density_abs_le hq
  let D := (C+2)*(2+2*Real.pi)
  have hDiff : ‖P-(d : ℂ)*V‖ ≤ D*X/L^380 := by
    have hβ' := abs_le.mpr hβ
    have hx : |β| * X ≤ L^60 := (le_div_iff₀ hX).mp (show |β| ≤ L^60/X from hβ')
    have hlen : (u : ℝ)-l ≤ X := by linarith [show (u:ℝ) ≤ X from Nat.cast_le.mpr hu, show (0:ℝ) ≤ l from Nat.cast_nonneg l]
    have hlen' : 0 ≤ (u : ℝ)-l := sub_nonneg.mpr (Nat.cast_le.mpr hl)
    have hphase : 2+|2*Real.pi*β| *((u:ℝ)-l) ≤ (2+2*Real.pi)*L^60 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
      have hmul := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hlen (abs_nonneg β)).trans hx)
        (show 0 ≤ 2*Real.pi by positivity)
      rw [← mul_assoc] at hmul
      calc
        _ ≤ 2*L^60+2*Real.pi*L^60 := add_le_add
          (by have hh := mul_le_mul_of_nonneg_left (one_le_pow₀ hL (n := 60)) (by norm_num : (0:ℝ) ≤ 2); simpa using hh)
          hmul
        _ = _ := by ring
    have hcap : L ≤ X/L^440 := by
      rw [le_div_iff₀ (pow_pos hLp _), ← pow_succ']
      exact hp'
    have hbE : (q : ℝ)*E ≤ C*X/L^440 := by
      refine (mul_le_mul_of_nonneg_right hqL' hE).trans_eq ?_
      dsimp [E]
      field_simp [hLp.ne']
    have hnormdiff : ‖(d : ℂ)*W-(d : ℂ)*V‖ ≤ 2+|2*Real.pi*β| *((u:ℝ)-l) := by
      rw [← mul_sub, norm_mul, norm_sub_rev]
      exact (mul_le_of_le_one_left (norm_nonneg _) hd).trans h2
    calc
      _ ≤ ‖P-(d : ℂ)*W‖ + ‖(d : ℂ)*W-(d : ℂ)*V‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ((q : ℝ)*E+Real.log q+1)*(2+|2*Real.pi*β| *((u:ℝ)-l)) := by
        linarith only [h1,hnormdiff]
      _ ≤ ((C+2)*X/L^440)*((2+2*Real.pi)*L^60) := by
        apply mul_le_mul _ hphase (by positivity) (by positivity)
        have hAb : Real.log q + 1 ≤ 2*L := by linarith only [hlogq,hL]
        calc
          _ ≤ C*X/L^440 + 2*(X/L^440) := by
            rw [add_assoc]
            exact add_le_add hbE (hAb.trans (mul_le_mul_of_nonneg_left hcap (by norm_num)))
          _ = _ := by ring
      _ = _ := by dsimp [D]; field_simp [hLp.ne']
  have hP : ‖P‖ ≤ X*L := norm_prime n _
  have hV : ‖(d : ℂ)*V‖ ≤ X*L := by
    rw [norm_mul]
    exact ((mul_le_of_le_one_left (norm_nonneg _) hd).trans (norm_lattice n β)).trans
      (le_mul_of_one_le_right hX.le hL)
  have hpow := norm_cube_diff hP hV
  have he : primeCubic n (α+β) - ((d ^ 3 : ℝ) : ℂ)*wave (-(n : ℝ)) α * latticeCubic n β =
      (P^3-((d : ℂ)*V)^3)*wave (-(n : ℝ)) (α+β) := by
    dsimp [primeCubic,latticeCubic,trigCube,P,V]
    simp only [wave_add_right, Complex.ofReal_pow]
    ring
  rw [he,norm_mul,wave_norm,mul_one]
  refine hpow.trans ((mul_le_mul_of_nonneg_right hDiff (by positivity)).trans_eq ?_)
  change D*X/L^380*(3*(X*L)^2) = K*X^3/L^378
  dsimp [D,K]
  field_simp [hLp.ne']

lemma eventual_local_approx : ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
    ∀ q a : ℕ, 0 < q → q ≤ majorCutoff n → Nat.Coprime a q →
      let α := (a : ℝ) / q
      |(∫ β in Set.Icc (-(majorRadius n)) (majorRadius n), (primeCubic n (α+β)).re) -
        (density q ^ 3 * (wave (-(n : ℝ)) α).re) * latticeLocal n| ≤
          K * (n : ℝ)^2 / Real.log n ^ 318 := by
  obtain ⟨K,hK,h⟩ := eventual_major_phase
  refine ⟨2*K,by positivity,?_⟩
  have hX : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL := Real.tendsto_log_atTop.comp hX
  filter_upwards [h,hL.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with n h hlog hn
  intro q a hq hqL ha α
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hlog' : 0 < Real.log n := zero_lt_one.trans_le hlog
  have hδ : 0 ≤ majorRadius n := by unfold majorRadius; positivity
  have hcontP : Continuous (fun β => primeCubic n (α+β)) :=
    (continuous_trigCube _ _ _).comp (continuous_const.add continuous_id)
  have hcontL : Continuous (latticeCubic n) := continuous_trigCube _ _ _
  have hmod := integrate_phase_model hcontP hcontL hδ (a := ((density q^3 : ℝ):ℂ)*wave (-(n : ℝ)) α)
    (trigCube_flip _ _ _) (h q a hq hqL ha)
  refine (by simpa only [Complex.re_ofReal_mul, latticeLocal] using hmod : _ ≤ _).trans_eq ?_
  unfold majorRadius
  field_simp [hn'.ne',hlog'.ne']

end BalancedGoldbach

end

section

namespace BalancedGoldbach
open Finset Filter MeasureTheory
open scoped BigOperators Topology Interval Function
open Erdos287MajorArcs (wave balanced_log_power_le_rpow)

-- Separation of reduced fractions from Erdos287.erdos_287.variants.prime_conjecture.R1.H1.R1.H1.R1.
private theorem reduced_fraction_unique {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d)
    (hab : Nat.Coprime a b) (hcd : Nat.Coprime c d) (h : a*d = c*b) :
    a = c ∧ b = d := by
  have hbd : b ∣ d := hab.symm.dvd_of_dvd_mul_left ⟨c, h.trans (mul_comm _ _)⟩
  have hdb : d ∣ b := hcd.symm.dvd_of_dvd_mul_left ⟨a, h.symm.trans (mul_comm _ _)⟩
  have he := Nat.dvd_antisymm hbd hdb
  subst d
  exact ⟨Nat.eq_of_mul_eq_mul_right hb h, rfl⟩

private theorem arcs_disjoint {L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 ≤ δ)
    (hgap : 2 * δ * L ^ 2 < 1) {a b c d : ℕ}
    (hb : 0 < b) (hd : 0 < d) (hbL : (b : ℝ) ≤ L) (hdL : (d : ℝ) ≤ L)
    (hab : Nat.Coprime a b) (hcd : Nat.Coprime c d) (hne : b ≠ d ∨ a ≠ c) :
    Disjoint (Set.Icc ((a:ℝ)/b-δ) ((a:ℝ)/b+δ)) (Set.Icc ((c:ℝ)/d-δ) ((c:ℝ)/d+δ)) := by
  rw [Set.disjoint_left]
  intro θ hθ hθ'
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hprod : (b : ℝ) * d ≤ L ^ 2 := by
    rw [pow_two]
    exact mul_le_mul hbL hdL hd'.le hL
  have hdist : (a : ℝ)/b - (c : ℝ)/d ≤ 2*δ := by linarith [hθ.1, hθ'.2]
  have hdist' : (c : ℝ)/d - (a : ℝ)/b ≤ 2*δ := by linarith [hθ'.1, hθ.2]
  have hid : ((a : ℝ)/b - (c : ℝ)/d)*((b:ℝ)*d) = (a:ℝ)*d - (c:ℝ)*b := by
    field_simp [hb'.ne', hd'.ne']
  have hcap := (mul_le_mul_of_nonneg_left hprod (show 0 ≤ 2*δ by positivity)).trans_lt hgap
  have hp := (mul_le_mul_of_nonneg_right hdist (mul_nonneg hb'.le hd'.le)).trans_lt hcap
  have hp' := (mul_le_mul_of_nonneg_right hdist' (mul_nonneg hb'.le hd'.le)).trans_lt hcap
  rw [hid] at hp
  have hh : (a:ℝ)*d < (c:ℝ)*b + 1 := by linarith
  have hh' : (c:ℝ)*b < (a:ℝ)*d + 1 := by
    have hneg : ((c : ℝ)/d - (a : ℝ)/b)*((b:ℝ)*d) =
        -(((a : ℝ)/b - (c : ℝ)/d)*((b:ℝ)*d)) := by ring
    rw [hneg, hid] at hp'
    linarith
  have h1 : a*d < c*b + 1 := by exact_mod_cast hh
  have h2 : c*b < a*d + 1 := by exact_mod_cast hh'
  obtain ⟨hA, hB⟩ := reduced_fraction_unique hb hd hab hcd (by omega)
  exact hne.elim (fun h => h hB) (fun h => h hA)

noncomputable def majorIndices (n : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Icc 1 (majorCutoff n)).sigma fun q => (range q).filter (fun a => Nat.Coprime a q)

lemma mem_majorIndices {n q a : ℕ} : (⟨q,a⟩ : Σ _ : ℕ, ℕ) ∈ majorIndices n ↔
    0 < q ∧ q ≤ majorCutoff n ∧ a < q ∧ Nat.Coprime a q := by
  simp [majorIndices, mem_sigma, Nat.succ_le_iff, and_assoc]

noncomputable def arc (n : ℕ) (i : Σ _ : ℕ, ℕ) : Set ℝ :=
  Set.Icc ((i.2 : ℝ) / i.1 - majorRadius n) ((i.2 : ℝ) / i.1 + majorRadius n)

noncomputable def majorSet (n : ℕ) : Set ℝ := ⋃ i ∈ majorIndices n, arc n i

noncomputable def periodInterval (n : ℕ) : Set ℝ :=
  Set.Icc (-(majorRadius n)) (-(majorRadius n)+1)

lemma majorSet_measurable (n : ℕ) : MeasurableSet (majorSet n) := by
  apply MeasurableSet.iUnion
  intro i
  apply MeasurableSet.iUnion
  intro _
  exact measurableSet_Icc

lemma radius_sep {n : ℕ} (hL : 2 ≤ Real.log n) (hbig : Real.log n ^ 182 ≤ (n : ℝ)) :
    2 * majorRadius n * (Real.log n ^ 60)^2 < 1 := by
  let L := Real.log (n : ℝ)
  have hLp : 0 < L := by linarith
  have hn : (0:ℝ) < n := (pow_pos hLp 182).trans_le hbig
  have h₀ : (4 : ℝ) ≤ L^2 := by nlinarith only [hL, show 0 ≤ (L-2)^2 by positivity]
  have ht : 2*L^180 < 4*L^180 := by gcongr; norm_num
  have hh : 4*L^180 ≤ (n : ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_right h₀ (by positivity)) ?_
    exact (by ring : L^2*L^180 = L^182).le.trans hbig
  unfold majorRadius
  apply (lt_of_mul_lt_mul_right _ hn.le)
  change 2*(L^60/(n:ℝ))*(L^60)^2*(n:ℝ) < 1*(n:ℝ)
  have he : 2*(L^60/(n:ℝ))*(L^60)^2*(n:ℝ) = 2*L^180 := by
    field_simp [hn.ne']
  rw [he,one_mul]
  exact ht.trans_le hh

lemma radius_pos {n : ℕ} (hL : 2 ≤ Real.log n) (hn : 0 < n) : 0 < majorRadius n := by
  unfold majorRadius
  have h : 0 < Real.log n := by linarith
  positivity

lemma two_radius_le {n : ℕ} (hL : 2 ≤ Real.log n) (hn : 0 < n)
    (hsep : 2*majorRadius n*(Real.log n ^ 60)^2 < 1) : 2*majorRadius n ≤ 1 := by
  have h : (1:ℝ) ≤ (Real.log n^60)^2 := one_le_pow₀ (one_le_pow₀ (by linarith))
  exact ((le_mul_of_one_le_right (by have := radius_pos hL hn; positivity) h).trans_lt hsep).le

lemma arc_subset_period {n : ℕ} (hL : 2 ≤ Real.log n) (hn : 0 < n)
    (hsep : 2*majorRadius n*(Real.log n ^ 60)^2 < 1) {i : Σ _ : ℕ, ℕ} (hi : i ∈ majorIndices n) :
    arc n i ⊆ periodInterval n := by
  rcases i with ⟨q,a⟩
  obtain ⟨hq,hqn,ha,_⟩ := mem_majorIndices.mp hi
  let P := Real.log (n : ℝ)^60
  let δ := majorRadius n
  have hP : 1 ≤ P := one_le_pow₀ (by linarith)
  have hδ : 0 ≤ δ := (radius_pos hL hn).le
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hqP : (q : ℝ) ≤ P := (Nat.le_floor_iff (by positivity)).mp hqn
  have hq2 : (q : ℝ) ≤ P^2 := hqP.trans (le_self_pow₀ hP (by decide))
  have hsep' : 2 * δ * P^2 < 1 := hsep
  have hδq : 2*δ*(q : ℝ) < 1 :=
    (mul_le_mul_of_nonneg_left hq2 (mul_nonneg (by norm_num) hδ)).trans_lt hsep'
  have haq : (a : ℝ)+1 ≤ q := by exact_mod_cast ha
  have hb : (a : ℝ)/q + 2*δ ≤ 1 := by
    apply (le_of_mul_le_mul_right _ hqR)
    rw [add_mul,div_mul_cancel₀ _ hqR.ne',one_mul]
    linarith
  intro t ht
  exact ⟨(by positivity : 0 ≤ (a:ℝ)/q) |> fun h => (by linarith [ht.1]), by linarith [ht.2]⟩

lemma majorSet_subset {n : ℕ} (hL : 2 ≤ Real.log n) (hn : 0 < n)
    (hsep : 2*majorRadius n*(Real.log n ^ 60)^2 < 1) : majorSet n ⊆ periodInterval n := by
  intro t ht
  obtain ⟨i,hi,ht⟩ := by simpa only [majorSet,Set.mem_iUnion] using ht
  exact arc_subset_period hL hn hsep hi ht

lemma arc_disjointness {n : ℕ} (hL : 2 ≤ Real.log n) (hn : 0 < n)
    (hsep : 2*majorRadius n*(Real.log n ^ 60)^2 < 1) :
    Set.Pairwise (↑(majorIndices n) : Set (Σ _ : ℕ, ℕ)) (Disjoint on arc n) := by
  rintro ⟨q,a⟩ hi ⟨r,b⟩ hj hij
  obtain ⟨hq,hqN,_,ha⟩ := mem_majorIndices.mp hi
  obtain ⟨hr,hrN,_,hb⟩ := mem_majorIndices.mp hj
  have hP : 0 ≤ Real.log n^60 := by positivity
  apply arcs_disjoint hP (radius_pos hL hn).le hsep hq hr
    ((Nat.le_floor_iff hP).mp hqN) ((Nat.le_floor_iff hP).mp hrN) ha hb
  by_contra! h
  obtain ⟨hqr,hab⟩ := h
  change q=r at hqr
  change a=b at hab
  subst r
  subst b
  exact hij rfl

lemma majorIndices_card (n : ℕ) : (majorIndices n).card ≤ (majorCutoff n)^2 := by
  unfold majorIndices
  rw [card_sigma]
  calc
    _ ≤ ∑ _q ∈ Icc 1 (majorCutoff n), majorCutoff n := by
      apply sum_le_sum
      intro q hq
      exact (card_filter_le _ _).trans (by simpa using (mem_Icc.mp hq).2)
    _ = _ := by simp [Nat.card_Icc,pow_two]

lemma integral_arc_translate (n : ℕ) (i : Σ _ : ℕ, ℕ) (hδ : 0 ≤ majorRadius n) (f : ℝ → ℝ) :
    (∫ θ in arc n i, f θ) =
      ∫ β in Set.Icc (-(majorRadius n)) (majorRadius n), f ((i.2 : ℝ)/i.1 + β) := by
  let α := (i.2 : ℝ)/i.1
  let δ := majorRadius n
  change (∫ θ in Set.Icc (α-δ) (α+δ), f θ) = ∫ β in Set.Icc (-δ) δ, f (α+β)
  simp only [integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le (by linarith : α - δ ≤ α + δ),
    ← intervalIntegral.integral_of_le (by linarith : -δ ≤ δ)]
  have h := intervalIntegral.integral_comp_add_right (a := -δ) (b := δ) f α
  rw [neg_add_eq_sub, add_comm δ α] at h
  rw [← h]
  exact intervalIntegral.integral_congr (fun t _ => by rw [add_comm t α])

lemma circle_norm_in_period {δ t : ℝ} (hδ : 0 ≤ δ) (ht₁ : δ ≤ t) (ht₂ : t ≤ 1-δ) :
    δ ≤ ‖(t : UnitAddCircle)‖ := by
  by_cases ht : t ≤ 1/2
  · have h : ‖(t : UnitAddCircle)‖ = |t| :=
      (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr (by
        rwa [abs_of_nonneg (hδ.trans ht₁),abs_one])
    rw [h,abs_of_nonneg (hδ.trans ht₁)]
    exact ht₁
  · have h1 : t ≤ 1 := by linarith
    have h2 : |t-1| ≤ 1/2 := by rw [abs_of_nonpos (by linarith : t-1 ≤ 0)]; linarith
    have h : ‖((t-1 : ℝ) : UnitAddCircle)‖ = |t-1| :=
      (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr (by simpa using h2)
    have hco : (((1:ℝ)) : UnitAddCircle) = 0 := by simp
    rw [AddCircle.coe_sub,hco,sub_zero] at h
    rw [h,abs_of_nonpos (by linarith : t-1 ≤ 0)]
    linarith

lemma latticeLocal_lower {n : ℕ} (hn : 96 ≤ n) (hL : 2 ≤ Real.log n)
    (hsep : 2*majorRadius n*(Real.log n ^ 60)^2 < 1) :
    (n : ℝ)^2/18432 ≤ latticeLocal n := by
  let δ := majorRadius n
  let A := Set.Icc (-δ) δ
  have hn' : 0 < n := by omega
  have hδ : 0 < δ := radius_pos hL hn'
  have hδb := two_radius_le hL hn' hsep
  have hcont : Continuous (fun t => (latticeCubic n t).re) :=
    Complex.continuous_re.comp (continuous_trigCube _ _ _)
  have hsub : A ⊆ periodInterval n := fun t ht => ⟨ht.1,by linarith [ht.2]⟩
  have hInt : IntegrableOn (fun t => (latticeCubic n t).re) (periodInterval n) := hcont.integrableOn_Icc
  have hs := setIntegral_sdiff (μ := volume) measurableSet_Icc hInt hsub
  have htail (t : ℝ) (ht : t ∈ periodInterval n \ A) :
      ‖trigSum (balancedInterval n) (fun _ => 1) t‖ ≤ δ⁻¹ := by
    have ht₁ : δ ≤ t := by
      have h := ht.1.1
      by_contra! ht'
      exact ht.2 ⟨h,ht'.le⟩
    have ht₂ : t ≤ 1-δ := by linarith [ht.1.2]
    unfold trigSum balancedInterval
    simp only [Complex.ofReal_one,one_mul]
    have hlen : ((upperEnd n - lowerEnd n : ℕ) : ℝ) ≤ n :=
      Nat.cast_le.mpr ((Nat.sub_le _ _).trans (window_order n).2)
    exact (geom_le_bound hlen t).trans
      (geomBound_le_of_gap _ hδ (circle_norm_in_period hδ.le ht₁ ht₂))
  have hb := cubeIntegral_set_bound (s := balancedInterval n) (u := fun _ => 1) (n := n)
    (l := -δ) (measurableSet_Icc.diff measurableSet_Icc) Set.sdiff_subset
    (inv_nonneg.mpr hδ.le) htail
  have hE : |∫ t in periodInterval n \ A, (latticeCubic n t).re| ≤ δ⁻¹*(n:ℝ) := by
    refine hb.trans ?_
    simp only [one_pow,sum_const,nsmul_eq_mul,mul_one]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_window n)) (by positivity)
  have hX : (0:ℝ) < n := by exact_mod_cast hn'
  have hp : (18432:ℝ) ≤ Real.log n^60 := by
    refine le_trans (show (18432:ℝ) ≤ 2^60 by norm_num) (pow_le_pow_left₀ (by norm_num) hL _)
  have hEn : δ⁻¹*(n:ℝ) ≤ (n:ℝ)^2/18432 := by
    change (Real.log n^60/(n:ℝ))⁻¹*(n:ℝ) ≤ (n:ℝ)^2/18432
    rw [inv_div,div_mul_eq_mul_div, ← pow_two]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hp
  have htotal := latticeIntegral_lower hn (-δ)
  have htail' := (abs_le.mp (hE.trans hEn)).2
  change (∫ t in periodInterval n \ A, (latticeCubic n t).re) = _ at hs
  change (∫ t in periodInterval n \ A, (latticeCubic n t).re) ≤ _ at htail'
  change _ ≤ ∫ t in periodInterval n, (latticeCubic n t).re at htotal
  change _ ≤ ∫ t in A, (latticeCubic n t).re
  linarith only [htotal,htail',hs]

lemma eventual_major_total : ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
    |(∫ θ in majorSet n, (primeCubic n θ).re) -
      (∑ q ∈ Icc 1 (majorCutoff n), ramanujanTerm n q) * latticeLocal n| ≤
      K*(n:ℝ)^2/Real.log n^198 := by
  obtain ⟨K,hK,hlocal⟩ := eventual_local_approx
  refine ⟨K,hK,?_⟩
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hn
  have hpow := hn.eventually (balanced_log_power_le_rpow 182 one_pos)
  filter_upwards [hlocal,hlog.eventually_ge_atTop 2,hpow,eventually_ge_atTop (1:ℕ)] with n hl hL hp hn1
  let L := Real.log (n : ℝ)
  change 2 ≤ L at hL
  have hLp : 0 < L := by linarith
  have hn' : 0 < n := by omega
  have hsep := radius_sep hL (by simpa using hp)
  have hδ := (radius_pos hL hn').le
  let f (t : ℝ) := (primeCubic n t).re
  let J := latticeLocal n
  let w (i : Σ _ : ℕ, ℕ) := density i.1 ^ 3 * (wave (-(n:ℝ)) ((i.2 : ℝ)/i.1)).re
  let E := K*(n:ℝ)^2/L^318
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hcont : Continuous f := Complex.continuous_re.comp (continuous_trigCube _ _ _)
  have hsum : ∫ t in majorSet n, f t = ∑ i ∈ majorIndices n, ∫ t in arc n i, f t := by
    exact integral_biUnion_finset (majorIndices n) (fun _ _ => measurableSet_Icc)
      (arc_disjointness hL hn' hsep) (fun _ _ => hcont.integrableOn_Icc)
  have hmodel : (∑ i ∈ majorIndices n, w i * J) = (∑ q ∈ Icc 1 (majorCutoff n), ramanujanTerm n q)*J := by
    rw [← sum_mul, majorIndices, sum_sigma]
    rfl
  have hsmall (i : Σ _ : ℕ, ℕ) (hi : i ∈ majorIndices n) :
      |(∫ t in arc n i, f t)-w i*J| ≤ E := by
    rcases i with ⟨q,a⟩
    obtain ⟨hq,hqN,_,hcop⟩ := mem_majorIndices.mp hi
    rw [integral_arc_translate n ⟨q,a⟩ hδ]
    exact hl q a hq hqN hcop
  change |(∫ t in majorSet n, f t) - _ * J| ≤ _
  rw [hsum,← hmodel,← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ majorIndices n, |(∫ t in arc n i, f t)-w i*J| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le (majorIndices n)
        (fun i => (∫ t in arc n i, f t)-w i*J)
    _ ≤ ∑ _i ∈ majorIndices n, E := sum_le_sum hsmall
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have hcap : ((majorIndices n).card : ℝ) ≤ L^120 := by
        have h1 : (majorCutoff n : ℝ) ≤ L^60 := Nat.floor_le (by positivity)
        calc
          _ ≤ (majorCutoff n : ℝ)^2 := by exact_mod_cast majorIndices_card n
          _ ≤ (L^60)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 _
          _ = _ := by ring
      refine (mul_le_mul_of_nonneg_right hcap hE).trans_eq ?_
      change L^120*(K*(n:ℝ)^2/L^318) = K*(n:ℝ)^2/L^198
      field_simp [hLp.ne']

end BalancedGoldbach

end

section

/-! ## Positivity of the weighted prime count -/

namespace BalancedGoldbach
open Finset Filter MeasureTheory ArithmeticFunction
open scoped BigOperators Topology
open Erdos287MajorArcs (wave wave_norm balanced_log_power_le_rpow)

lemma minor_rational {n : ℕ} (hL : 2 ≤ Real.log n) (hbig : Real.log n ^ 182 ≤ (n : ℝ))
    {t : ℝ} (ht : t ∈ periodInterval n \ majorSet n) :
    ∃ (q : ℕ) (a : ℤ), Real.log n ^ 60 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (n : ℝ)/Real.log n^60 ∧
      a.natAbs.Coprime q ∧ |t - (a : ℝ)/(q : ℝ)| ≤ 1/(q : ℝ)^2 := by
  let X := (n : ℝ)
  let L := Real.log X
  let P := L^60
  let δ := majorRadius n
  let B := ⌊X/P⌋₊
  have hL₁ : 1 ≤ L := by linarith
  have hP₁ : 1 ≤ P := one_le_pow₀ hL₁
  have hP : 0 < P := zero_lt_one.trans_le hP₁
  have hX : 0 < X := hP.trans_le ((pow_le_pow_right₀ hL₁ (by decide : 60 ≤ 182)).trans hbig)
  have hδ : 0 < δ := by dsimp [δ,majorRadius]; positivity
  have hB : 0 < B := by
    change 1 ≤ ⌊X/P⌋₊
    exact Nat.le_floor (by rw [Nat.cast_one,le_div_iff₀ hP,one_mul]; exact
      (pow_le_pow_right₀ hL₁ (by decide : 60 ≤ 182)).trans hbig)
  obtain ⟨r, hr, hrB⟩ := Real.exists_rat_abs_sub_le_and_den_le t hB
  let q := r.den
  let a := r.num
  have hq : 0 < q := r.pos
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hqB : (q : ℝ) ≤ B := by exact_mod_cast hrB
  have hc : (r : ℝ) = (a : ℝ)/(q : ℝ) := Rat.cast_def _
  have hu : (q : ℝ) ≤ X/P := hqB.trans (Nat.floor_le (by positivity))
  have hr' : |t-(r : ℝ)| ≤ 1/(q : ℝ)^2 := by
    refine hr.trans ?_
    apply one_div_le_one_div_of_le (by positivity)
    have hb : (q : ℝ) ≤ (B : ℝ)+1 := by linarith
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right hb hq'.le
  have hhalf : |t-(r : ℝ)| < δ := by
    refine hr.trans_lt ?_
    have hh : X/P < (B : ℝ)+1 := Nat.lt_floor_add_one _
    have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from hq)
    have hmul : X/P < ((B : ℝ)+1)*(q : ℝ) :=
      hh.trans_le (le_mul_of_one_le_right (by positivity) hq₁)
    change 1 / (((B : ℝ)+1)*(q : ℝ)) < P/X
    simpa only [one_div, inv_div] using one_div_lt_one_div_of_lt (div_pos hX hP) hmul
  have hlarge : ¬ q ≤ majorCutoff n := by
    intro hqN
    have hqP : (q : ℝ) ≤ P := (Nat.le_floor_iff hP.le).mp hqN
    have hsep : 2 * δ * P^2 < 1 := radius_sep hL hbig
    have hqδ : 2*δ*(q : ℝ) < 1 := (mul_le_mul_of_nonneg_left
      (hqP.trans (le_self_pow₀ hP₁ (by decide : 2 ≠ 0)))
      (mul_nonneg (by norm_num) hδ.le)).trans_lt hsep
    have ht₀ : -δ ≤ t := ht.1.1
    have ht₁ : t ≤ -δ+1 := ht.1.2
    have hr₀ : -2*δ < (r : ℝ) := by linarith [(abs_lt.mp hhalf).2]
    have hr₁ : (r : ℝ) < 1 := by linarith [(abs_lt.mp hhalf).1]
    have ha₀ : 0 ≤ a := by
      by_contra! ha₀
      have ha' : (a : ℝ) ≤ -1 := by exact_mod_cast (show a ≤ -1 by omega)
      have h := div_le_div_of_nonneg_right ha' hq'.le
      have h' : (r : ℝ) ≤ -1/(q : ℝ) := by rw [hc]; exact h
      have hδ' : 2*δ < 1/(q : ℝ) := (lt_div_iff₀ hq').mpr hqδ
      rw [neg_div] at h'
      linarith only [h',hδ',hr₀]
    let b := a.toNat
    have hb : (b : ℤ) = a := Int.toNat_of_nonneg ha₀
    have hbR : (b : ℝ) = (a : ℝ) := by exact_mod_cast hb
    have hbq : b < q := by
      rw [hc, div_lt_one hq', ← hbR] at hr₁
      exact_mod_cast hr₁
    have hbC : Nat.Coprime b q := by
      have hbc : a.natAbs = b := by simpa using congrArg Int.natAbs hb.symm
      have hred : a.natAbs.Coprime q := r.reduced
      rwa [hbc] at hred
    have hindex := mem_majorIndices.mpr ⟨hq,hqN,hbq,hbC⟩
    have hin : t ∈ arc n (⟨q,b⟩ : Σ _ : ℕ, ℕ) := by
      rw [hc, ← hbR] at hhalf
      rcases abs_lt.mp hhalf with ⟨hl, hu⟩
      change (b : ℝ) / q - δ ≤ t ∧ t ≤ (b : ℝ) / q + δ
      exact ⟨by linarith only [hl], by linarith only [hu]⟩
    exact ht.2 (by exact Set.mem_iUnion.mpr ⟨⟨q,b⟩,Set.mem_iUnion.mpr ⟨hindex,hin⟩⟩)
  have hqL : P ≤ (q : ℝ) := by
    by_contra! hqL
    exact hlarge ((Nat.le_floor_iff hP.le).mpr hqL.le)
  exact ⟨q,a,hqL,hu,r.reduced,by rw [← hc]; exact hr'⟩

lemma prime_mangoldt_window {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ‖trigSum (balancedInterval n) primeLog t - trigSum (balancedInterval n) vonMangoldt t‖ ≤
      2*Real.sqrt n*Real.log n := by
  classical
  let s := balancedInterval n
  have he : trigSum s primeLog t - trigSum s vonMangoldt t =
      -(∑ j ∈ s.filter (fun j => ¬ j.Prime), (vonMangoldt j : ℂ)*wave j t) := by
    rw [trigSum,trigSum, ← sum_sub_distrib, ← sum_neg_distrib, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j.Prime
    · simp [primeLog,hj,vonMangoldt_apply_prime hj]
    · simp [primeLog,hj]
  rw [he,norm_neg]
  have hu := Chebyshev.psi_sub_theta_le (by exact_mod_cast hn : (1:ℝ) ≤ n)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast] at hu
  calc
    _ ≤ ∑ j ∈ s.filter (fun j => ¬ j.Prime), vonMangoldt j := by
      simpa [norm_mul, wave_norm, Complex.norm_real,Real.norm_of_nonneg vonMangoldt_nonneg] using
        norm_sum_le (s.filter (fun j => ¬ j.Prime)) (fun j => (vonMangoldt j : ℂ)*wave j t)
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (fun j hj => by
      obtain ⟨hj,hp⟩ := mem_filter.mp hj
      have hjs := mem_Ioc.mp hj
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hjs.2.trans (window_order n).2⟩,hp⟩)
      (fun _ _ _ => vonMangoldt_nonneg)).trans hu

lemma mangoldt_window_diff (n : ℕ) (t : ℝ) : trigSum (balancedInterval n) vonMangoldt t =
    arithWave (upperEnd n) vonMangoldt t - arithWave (lowerEnd n) vonMangoldt t := by
  unfold trigSum balancedInterval arithWave
  simp only [Icc_one_eq_Ioc_zero]
  rw [← sum_Ioc_consecutive _ (Nat.zero_le _) (window_order n).1, add_sub_cancel_left]

lemma minor_prime_bound {n : ℕ} (hn : 2 ≤ n) (hL : 2 ≤ Real.log n)
    (hbig : Real.log n^182 ≤ (n : ℝ)) {t : ℝ} (ht : t ∈ periodInterval n \ majorSet n) :
    ‖trigSum (balancedInterval n) primeLog t‖ ≤ 210*(n : ℝ)/Real.log n^7 := by
  let X := (n : ℝ)
  let L := Real.log X
  have hX : 0 < X := Nat.cast_pos.mpr (by omega : 0 < n)
  have hL₁ : 1 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  have hsmall : L^28 ≤ X := (pow_le_pow_right₀ hL₁ (by decide)).trans hbig
  obtain ⟨q,a,hqL,hqX,hcop,happrox⟩ := minor_rational hL hbig ht
  have hA := minor_vonMangoldt (Y := upperEnd n) hn (window_order n).2 hL hsmall hqL hqX hcop happrox
  have hB := minor_vonMangoldt (Y := lowerEnd n) hn ((window_order n).1.trans (window_order n).2)
    hL hsmall hqL hqX hcop happrox
  have hW : ‖trigSum (balancedInterval n) vonMangoldt t‖ ≤ 200*X/L^7 := by
    rw [mangoldt_window_diff]
    exact (norm_sub_le _ _).trans ((add_le_add hA hB).trans_eq (by ring))
  have htail := prime_mangoldt_window (show 1 ≤ n by omega) t
  have hsqrt : L^8 ≤ Real.sqrt X := by
    rw [Real.le_sqrt (by positivity) hX.le, ← pow_mul]
    exact (pow_le_pow_right₀ hL₁ (by decide : 16 ≤ 182)).trans hbig
  have htail' : 2*Real.sqrt X*L ≤ 2*X/L^7 := by
    apply (le_div_iff₀ (pow_pos hLp _)).mpr
    have h := mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg X)
    rw [Real.mul_self_sqrt hX.le] at h
    nlinarith only [h]
  have h := norm_add_le
    (trigSum (balancedInterval n) primeLog t - trigSum (balancedInterval n) vonMangoldt t)
    (trigSum (balancedInterval n) vonMangoldt t)
  rw [sub_add_cancel] at h
  calc
    _ ≤ 2*X/L^7+200*X/L^7 := h.trans (add_le_add (htail.trans htail') hW)
    _ = 202*X/L^7 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) hX.le) (by positivity)

lemma minorIntegral_bound {n : ℕ} (hn : 2 ≤ n) (hL : 2 ≤ Real.log n)
    (hbig : Real.log n^182 ≤ (n : ℝ)) :
    |∫ t in periodInterval n \ majorSet n, (primeCubic n t).re| ≤ 210*(n : ℝ)^2/Real.log n^5 := by
  let X := (n : ℝ)
  let L := Real.log X
  have hLp : 0 < L := by linarith
  let C := 210*X/L^7
  have ht := cubeIntegral_set_bound (s := balancedInterval n) (u := primeLog) (n := n) (l := -majorRadius n)
    (A := periodInterval n \ majorSet n) (measurableSet_Icc.diff (majorSet_measurable n)) Set.sdiff_subset
    (C := C) (by dsimp [C]; positivity) (fun t ht => minor_prime_bound hn hL hbig ht)
  have hs : (∑ j ∈ balancedInterval n, primeLog j^2) ≤ X*L^2 := by
    calc
      _ ≤ ∑ _j ∈ balancedInterval n, L^2 := by
        apply sum_le_sum
        intro j hj
        exact pow_le_pow_left₀ (primeLog_nonneg j) (primeLog_le ((mem_Ioc.mp hj).2.trans (window_order n).2)) _
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_window n)) (sq_nonneg _)
  refine ht.trans ((mul_le_mul_of_nonneg_left hs (by dsimp [C]; positivity)).trans_eq ?_)
  change 210*X/L^7*(X*L^2) = 210*X^2/L^5
  field_simp [hLp.ne']

set_option maxHeartbeats 1000000 in
lemma eventual_balanced : ∀ᶠ n : ℕ in atTop, Odd n →
    ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ n = p₁+p₂+p₃ ∧
        (n : ℝ)/6 < p₁ ∧ (p₁ : ℝ) < (n : ℝ)/2 ∧
        (n : ℝ)/6 < p₂ ∧ (p₂ : ℝ) < (n : ℝ)/2 ∧
        (n : ℝ)/6 < p₃ ∧ (p₃ : ℝ) < (n : ℝ)/2 := by
  obtain ⟨K,hK,hmajor⟩ := eventual_major_total
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hn
  have hpow := hn.eventually (balanced_log_power_le_rpow 182 one_pos)
  filter_upwards [hmajor,hlog.eventually_ge_atTop (max 42000000 (100000*K)),hpow,
    eventually_ge_atTop (96:ℕ)] with n hmajor hlarge hpow hn hOdd
  let X := (n : ℝ)
  let L := Real.log X
  have hX : 0 < X := Nat.cast_pos.mpr (by omega : 0 < n)
  have hbig : L^182 ≤ X := by simpa [L,X] using hpow
  have hlog₀ : 42000000 ≤ L := (le_max_left _ _).trans hlarge
  have hlogK : 100000*K ≤ L := (le_max_right _ _).trans hlarge
  have hL : 2 ≤ L := by linarith
  have hL₁ : 1 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  have hsep := radius_sep hL hbig
  have hJ := latticeLocal_lower hn hL hsep
  have hQ : 2 ≤ majorCutoff n := Nat.le_floor (by
    push_cast
    exact (by norm_num : (2:ℝ) ≤ 2^60).trans (pow_le_pow_left₀ (by norm_num) hL _))
  have hS := singularSeries_lower hQ hOdd
  have hprod := mul_le_mul hS hJ (by positivity : 0 ≤ X^2/18432) (by linarith : 0 ≤ ∑ q ∈ Icc 1 (majorCutoff n), ramanujanTerm n q)
  have hprod' : (X^2/36864) ≤ (∑ q ∈ Icc 1 (majorCutoff n), ramanujanTerm n q)*latticeLocal n :=
    (show X^2/36864 = (1/2 : ℝ) * (X^2/18432) by ring).le.trans hprod
  have hmajor' : K*X^2/L^198 ≤ X^2/100000 := by
    have hz : L ≤ L^198 := le_self_pow₀ hL₁ (by decide)
    calc
      _ ≤ (K*X^2)/(100000*K) := div_le_div_of_nonneg_left (by positivity) (by positivity) (hlogK.trans hz)
      _ = _ := by field_simp [hK.ne']
  have hM : X^2/36864-X^2/100000 ≤ ∫ t in majorSet n, (primeCubic n t).re := by
    have h := (abs_le.mp (hmajor.trans hmajor')).1
    linarith only [h,hprod']
  have hminor := minorIntegral_bound (show 2 ≤ n by omega) hL hbig
  have hminor' : 210*X^2/L^5 ≤ X^2/100000 := by
    have h : (210*100000 : ℝ) ≤ L^5 := by
      exact (by norm_num : (210*100000:ℝ) ≤ 42000000).trans
        (hlog₀.trans (le_self_pow₀ hL₁ (by decide)))
    calc
      _ ≤ (210*X^2)/(210*100000) := div_le_div_of_nonneg_left (by positivity) (by norm_num) h
      _ = _ := by ring
  have hsub := majorSet_subset hL (show 0 < n by omega) hsep
  have hcont : Continuous (fun t => (primeCubic n t).re) := Complex.continuous_re.comp (continuous_trigCube _ _ _)
  have hI : IntegrableOn (fun t => (primeCubic n t).re) (periodInterval n) := hcont.integrableOn_Icc
  have hs := setIntegral_sdiff (μ := volume) (majorSet_measurable n) hI hsub
  have hpos : 0 < ∫ t in periodInterval n, (primeCubic n t).re := by
    have h := (abs_le.mp (hminor.trans hminor')).1
    nlinarith only [hs,hM,h,show 0 < X^2 by positivity]
  exact balancedIntegral_nonzero (l := -majorRadius n) hpos

end BalancedGoldbach

theorem OMA.solution : type_of% @OMA.S_mo_466144.main := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp BalancedGoldbach.eventual_balanced
  exact ⟨N,fun n hOdd hn => hN n hn.le hOdd⟩

end
