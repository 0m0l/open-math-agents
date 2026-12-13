import OMAStatements.S_mo_310443
import Mathlib


namespace Mo310443Proof

open scoped BigOperators
open Complex Finset Matrix

section BasicZeta

/-- Standard primitive `p`-th root of unity `ζ = exp(2πi / p)`. -/
noncomputable def zeta (p : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / p)

lemma zeta_isPrimitiveRoot {p : ℕ} (hp : p ≠ 0) : IsPrimitiveRoot (zeta p) p :=
  Complex.isPrimitiveRoot_exp p hp

lemma zeta_ne_zero (p : ℕ) : zeta p ≠ 0 :=
  Complex.exp_ne_zero _

variable {p : ℕ} [Fact p.Prime]

lemma zeta_pow_p : zeta p ^ p = 1 :=
  (zeta_isPrimitiveRoot (Fact.out : p.Prime).ne_zero).pow_eq_one

lemma zeta_ne_one : zeta p ≠ 1 :=
  (zeta_isPrimitiveRoot (Fact.out : p.Prime).ne_zero).ne_one (Fact.out : p.Prime).one_lt

lemma zeta_zpow_p : (zeta p) ^ (p : ℤ) = 1 := by
  rw [zpow_natCast, zeta_pow_p]

lemma zeta_zpow_mod (a b : ℤ) (h : a ≡ b [ZMOD p]) :
    (zeta p) ^ a = (zeta p) ^ b := by
  have hdiv : (p : ℤ) ∣ a - b := Int.modEq_iff_dvd.mp h.symm
  rcases hdiv with ⟨k, hk⟩
  have ha : a = b + (p : ℤ) * k := by linarith
  rw [ha, zpow_add₀ (zeta_ne_zero p), _root_.zpow_mul, zeta_zpow_p, _root_.one_zpow, mul_one]

lemma zeta_zpow_eq_one_iff (a : ℤ) : (zeta p) ^ a = 1 ↔ (p : ℤ) ∣ a := by
  have hprim := zeta_isPrimitiveRoot (Fact.out : p.Prime).ne_zero
  constructor
  · intro h
    have hp0 : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have h1 := Int.emod_nonneg a hp0.ne'
    have h2 := Int.emod_lt_of_pos a hp0
    have hm : (a % p).toNat < p := by omega
    have hpow : (zeta p) ^ (a % p).toNat = 1 := by
      rw [← zpow_natCast, Int.toNat_of_nonneg h1]
      rw [← zeta_zpow_mod a (a % p) (Int.mod_modEq a p).symm]
      exact h
    have hd : p ∣ (a % p).toNat := hprim.dvd_of_pow_eq_one _ hpow
    have hzero : (a % p).toNat = 0 := Nat.eq_zero_of_dvd_of_lt hd hm
    have hmod0 : a % p = 0 := by omega
    exact Int.dvd_of_emod_eq_zero hmod0
  · rintro ⟨k, rfl⟩
    rw [_root_.zpow_mul, zeta_zpow_p, _root_.one_zpow]

lemma geom_sum_zeta (a : ℤ) :
    ∑ k ∈ Finset.range p, (zeta p) ^ (a * (k : ℤ)) = if (p : ℤ) ∣ a then (p : ℂ) else 0 := by
  split_ifs with h
  · have h1 : ∀ k ∈ Finset.range p, (zeta p) ^ (a * (k : ℤ)) = 1 := by
      intro k _
      exact (zeta_zpow_eq_one_iff _).mpr (dvd_mul_of_dvd_left h _)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · have hne : (zeta p) ^ a ≠ 1 := by
      intro heq
      exact h ((zeta_zpow_eq_one_iff a).mp heq)
    have hmul : ∑ k ∈ Finset.range p, ((zeta p) ^ a) ^ k =
        (((zeta p) ^ a) ^ p - 1) / ((zeta p) ^ a - 1) :=
      geom_sum_eq hne p
    have hrew : ∀ k ∈ Finset.range p, (zeta p) ^ (a * (k : ℤ)) = ((zeta p) ^ a) ^ k := by
      intro k _
      rw [_root_.zpow_mul, zpow_natCast]
    rw [Finset.sum_congr rfl hrew, hmul]
    have hp1 : ((zeta p) ^ a) ^ p = 1 := by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zeta_zpow_p, _root_.one_zpow]
    rw [hp1, sub_self, zero_div]

lemma prod_X_sub_zeta :
    (Polynomial.X ^ p - 1 : Polynomial ℂ) =
      ∏ k ∈ Finset.range p, (Polynomial.X - Polynomial.C ((zeta p) ^ k)) := by
  have hp : p.Prime := Fact.out
  have hprim := zeta_isPrimitiveRoot hp.ne_zero
  have hroots : ∀ k ∈ Finset.range p,
      Polynomial.IsRoot (Polynomial.X ^ p - 1 : Polynomial ℂ) ((zeta p) ^ k) := by
    intro k _
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, ← pow_mul, mul_comm k p, pow_mul, zeta_pow_p, one_pow, sub_self]
  have hdiv : (∏ k ∈ Finset.range p, (Polynomial.X - Polynomial.C ((zeta p) ^ k))) ∣
      (Polynomial.X ^ p - 1 : Polynomial ℂ) := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro a ha b hb hab
      have hne : (zeta p) ^ a ≠ (zeta p) ^ b := fun h => hab (hprim.injOn_pow ha hb h)
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))
    · intro k hk
      exact Polynomial.dvd_iff_isRoot.mpr (hroots k hk)
  have hmon1 : (Polynomial.X ^ p - 1 : Polynomial ℂ).Monic :=
    Polynomial.monic_X_pow_sub_C 1 hp.ne_zero
  have hmon2 : (∏ k ∈ Finset.range p, (Polynomial.X - Polynomial.C ((zeta p) ^ k))).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun k _ => Polynomial.monic_X_sub_C _)
  have hdeg1 : (Polynomial.X ^ p - 1 : Polynomial ℂ).natDegree = p :=
    Polynomial.natDegree_X_pow_sub_C
  have hdeg2 : (∏ k ∈ Finset.range p, (Polynomial.X - Polynomial.C ((zeta p) ^ k))).natDegree = p := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun k _ => Polynomial.monic_X_sub_C _)]
    have h1 : ∀ k ∈ Finset.range p, (Polynomial.X - Polynomial.C ((zeta p) ^ k)).natDegree = 1 :=
      fun k _ => Polynomial.natDegree_X_sub_C _
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmon2 hmon1 hdiv (by omega)

lemma prod_one_sub_zeta :
    ∏ k ∈ Finset.Ico 1 p, (1 - (zeta p) ^ k) = (p : ℂ) := by
  have hp : p.Prime := Fact.out
  have hfac1 : (Polynomial.X ^ p - 1 : Polynomial ℂ) =
      (Polynomial.X - 1) * ∑ j ∈ Finset.range p, Polynomial.X ^ j := by
    rw [mul_comm, geom_sum_mul]
  have hfac2 : (∏ k ∈ Finset.range p, (Polynomial.X - Polynomial.C ((zeta p) ^ k))) =
      (Polynomial.X - 1) * ∏ k ∈ Finset.Ico 1 p, (Polynomial.X - Polynomial.C ((zeta p) ^ k)) := by
    rw [← Finset.prod_range_mul_prod_Ico _ hp.pos]
    simp
  have heq : (∑ j ∈ Finset.range p, Polynomial.X ^ j : Polynomial ℂ) =
      ∏ k ∈ Finset.Ico 1 p, (Polynomial.X - Polynomial.C ((zeta p) ^ k)) := by
    have hne : (Polynomial.X - 1 : Polynomial ℂ) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
    exact mul_left_cancel₀ hne (by rw [← hfac1, prod_X_sub_zeta, hfac2])
  have heval := congrArg (Polynomial.eval 1) heq
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_C] at heval
  exact heval.symm

/-- The quadratic Gauss sum `τ = ∑_{k=1}^{p-1} (k/p) ζ^k`. -/
noncomputable def gaussSum (p : ℕ) [Fact p.Prime] : ℂ :=
  ∑ k ∈ Finset.Ico 1 p, (legendreSym p k : ℂ) * (zeta p) ^ k

lemma sum_range_eq_sum_zmod {M : Type*} [AddCommMonoid M] (f : ZMod p → M) :
    ∑ k ∈ Finset.range p, f (k : ZMod p) = ∑ x : ZMod p, f x := by
  refine Finset.sum_bij (fun k _ => (k : ZMod p)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb hab
    have ha' : a < p := Finset.mem_range.mp ha
    have hb' : b < p := Finset.mem_range.mp hb
    have hv := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at hv
  · intro x _
    exact ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩

lemma sum_Ico_eq_sum_zmod {M : Type*} [AddCommMonoid M] (f : ZMod p → M) (hf0 : f 0 = 0) :
    ∑ k ∈ Finset.Ico 1 p, f (k : ZMod p) = ∑ x : ZMod p, f x := by
  have hp : p.Prime := Fact.out
  have h1 : ∑ k ∈ Finset.range p, f (k : ZMod p) = ∑ k ∈ Finset.Ico 1 p, f (k : ZMod p) := by
    rw [← Finset.sum_range_add_sum_Ico _ hp.pos]
    simp [hf0]
  rw [← h1]
  exact sum_range_eq_sum_zmod f

lemma sum_quadraticChar_eq_zero (hp2 : p ≠ 2) :
    ∑ x : ZMod p, quadraticChar (ZMod p) x = 0 := by
  have hne : quadraticChar (ZMod p) ≠ 1 := by
    intro h
    have hnt := quadraticChar_ne_one (F := ZMod p) (by
      rw [ZMod.ringChar_zmod_n]; exact hp2)
    exact hnt h
  exact MulChar.sum_eq_zero_of_ne_one hne

/-- Helper: `zeta p` raised to a `ZMod p` exponent (via `.val`). -/
noncomputable def zetaZ (p : ℕ) (x : ZMod p) : ℂ := (zeta p) ^ (x.val : ℤ)

lemma zetaZ_intCast (a : ℤ) : zetaZ p (a : ZMod p) = (zeta p) ^ a := by
  unfold zetaZ
  apply zeta_zpow_mod
  rw [← ZMod.intCast_eq_intCast_iff]
  simp

lemma zetaZ_add (x y : ZMod p) : zetaZ p (x + y) = zetaZ p x * zetaZ p y := by
  unfold zetaZ
  rw [← zpow_add₀ (zeta_ne_zero p)]
  apply zeta_zpow_mod
  rw [← ZMod.intCast_eq_intCast_iff]
  simp

lemma legendreSym_eq_qchar (a : ℤ) : legendreSym p a = quadraticChar (ZMod p) (a : ZMod p) := rfl

lemma gaussSum_eq_sum_zmod :
    gaussSum p = ∑ x : ZMod p, (quadraticChar (ZMod p) x : ℂ) * zetaZ p x := by
  unfold gaussSum
  have hcongr : ∑ k ∈ Finset.Ico 1 p, (legendreSym p k : ℂ) * (zeta p) ^ k =
      ∑ k ∈ Finset.Ico 1 p, (quadraticChar (ZMod p) (k : ZMod p) : ℂ) * zetaZ p (k : ZMod p) := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hlt : k < p := (Finset.mem_Ico.mp hk).2
    simp [legendreSym_eq_qchar, zetaZ, ZMod.val_natCast_of_lt hlt]
  rw [hcongr]
  exact sum_Ico_eq_sum_zmod (fun x => (quadraticChar (ZMod p) x : ℂ) * zetaZ p x) (by simp)

lemma gaussSum_twist (hp2 : p ≠ 2) (a : ℤ) :
    ∑ k ∈ Finset.Ico 1 p, (legendreSym p k : ℂ) * (zeta p) ^ (a * (k : ℤ)) =
      (legendreSym p a : ℂ) * gaussSum p := by
  have hp : p.Prime := Fact.out
  by_cases ha : (p : ℤ) ∣ a
  · have hleg0 : legendreSym p a = 0 := by
      rw [legendreSym.eq_zero_iff]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mpr ha
    rw [hleg0, Int.cast_zero, zero_mul]
    have h1 : ∀ k ∈ Finset.Ico 1 p, (zeta p) ^ (a * (k : ℤ)) = 1 := fun k _ =>
      (zeta_zpow_eq_one_iff _).mpr (dvd_mul_of_dvd_left ha _)
    rw [Finset.sum_congr rfl (fun k hk => by rw [h1 k hk, mul_one])]
    have hsum0 : ∑ k ∈ Finset.Ico 1 p, legendreSym p k = 0 := by
      have hcongr : ∑ k ∈ Finset.Ico 1 p, legendreSym p k =
          ∑ k ∈ Finset.Ico 1 p, quadraticChar (ZMod p) (k : ZMod p) :=
        Finset.sum_congr rfl (fun k _ => by simp [legendreSym_eq_qchar])
      rw [hcongr, sum_Ico_eq_sum_zmod (quadraticChar (ZMod p)) (by simp)]
      exact sum_quadraticChar_eq_zero hp2
    exact_mod_cast hsum0
  · have haZ : (a : ZMod p) ≠ 0 := by
      rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hrew : ∑ k ∈ Finset.Ico 1 p, (legendreSym p k : ℂ) * (zeta p) ^ (a * (k : ℤ)) =
        ∑ x : ZMod p, (quadraticChar (ZMod p) x : ℂ) * zetaZ p ((a : ZMod p) * x) := by
      have hcongr : ∑ k ∈ Finset.Ico 1 p, (legendreSym p k : ℂ) * (zeta p) ^ (a * (k : ℤ)) =
          ∑ k ∈ Finset.Ico 1 p, (quadraticChar (ZMod p) (k : ZMod p) : ℂ) *
            zetaZ p ((a : ZMod p) * (k : ZMod p)) := by
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hz : zetaZ p ((a : ZMod p) * (k : ZMod p)) = (zeta p) ^ (a * (k : ℤ)) := by
          rw [← Int.cast_natCast k, ← Int.cast_mul, zetaZ_intCast]
        rw [hz, legendreSym_eq_qchar]
        simp
      rw [hcongr]
      exact sum_Ico_eq_sum_zmod
        (fun x => (quadraticChar (ZMod p) x : ℂ) * zetaZ p ((a : ZMod p) * x)) (by simp)
    rw [hrew, gaussSum_eq_sum_zmod, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft₀ (a : ZMod p) haZ) _ _ (fun x => ?_)
    simp only [Equiv.mulLeft₀_apply]
    have hleg : (legendreSym p a : ℤ) * quadraticChar (ZMod p) ((a : ZMod p) * x) =
        quadraticChar (ZMod p) x := by
      rw [legendreSym_eq_qchar, map_mul, ← mul_assoc, ← sq, quadraticChar_sq_one haZ, one_mul]
    rw [← mul_assoc]
    congr 1
    exact_mod_cast hleg.symm

lemma gaussSum_sq (hp2 : p ≠ 2) :
    (gaussSum p) ^ 2 = (legendreSym p (-1) : ℂ) * (p : ℂ) := by
  have hp : p.Prime := Fact.out
  rw [sq, gaussSum_eq_sum_zmod, Finset.sum_mul]
  have h1 : ∀ x : ZMod p, (quadraticChar (ZMod p) x : ℂ) * zetaZ p x *
      (∑ y : ZMod p, (quadraticChar (ZMod p) y : ℂ) * zetaZ p y) =
      ∑ y : ZMod p, (quadraticChar (ZMod p) (x * y) : ℂ) * zetaZ p (x + y) := by
    intro x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [zetaZ_add, map_mul, Int.cast_mul]
    ring
  simp_rw [h1]
  have h2 : ∑ x : ZMod p, ∑ y : ZMod p, (quadraticChar (ZMod p) (x * y) : ℂ) * zetaZ p (x + y) =
      ∑ t : ZMod p, (∑ x : ZMod p, (quadraticChar (ZMod p) (x * (t - x)) : ℂ)) * zetaZ p t := by
    have hshift : ∀ x : ZMod p,
        ∑ y : ZMod p, (quadraticChar (ZMod p) (x * y) : ℂ) * zetaZ p (x + y) =
        ∑ t : ZMod p, (quadraticChar (ZMod p) (x * (t - x)) : ℂ) * zetaZ p t := by
      intro x
      refine Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun y => ?_)
      simp
    simp_rw [hshift]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [Finset.sum_mul]
  rw [h2]
  have hinner : ∀ t : ZMod p,
      ∑ x : ZMod p, (quadraticChar (ZMod p) (x * (t - x)) : ℂ) =
        if t = 0 then (p - 1 : ℂ) * (legendreSym p (-1) : ℂ) else -(legendreSym p (-1) : ℂ) := by
    intro t
    split_ifs with ht
    · subst ht
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
      rw [zero_mul, MulChar.map_zero, Int.cast_zero, zero_add]
      have hconst : ∀ x ∈ Finset.univ.erase (0 : ZMod p),
          (quadraticChar (ZMod p) (x * (0 - x)) : ℂ) = (legendreSym p (-1) : ℂ) := by
        intro x hx
        have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
        have heq : x * (0 - x) = (-1) * x ^ 2 := by ring
        rw [heq, map_mul, map_pow, quadraticChar_sq_one hx0, mul_one, legendreSym_eq_qchar]
        simp
      rw [Finset.sum_congr rfl hconst, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
        nsmul_eq_mul, Nat.cast_sub hp.pos, Nat.cast_one]
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
      rw [zero_mul, MulChar.map_zero, Int.cast_zero, zero_add]
      have hrew : ∀ x ∈ Finset.univ.erase (0 : ZMod p),
          (quadraticChar (ZMod p) (x * (t - x)) : ℂ) = (quadraticChar (ZMod p) (t * x⁻¹ - 1) : ℂ) := by
        intro x hx
        have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
        have heq : x * (t - x) = x ^ 2 * (t * x⁻¹ - 1) := by field_simp [hx0]
        rw [heq, map_mul, map_pow, quadraticChar_sq_one hx0, one_mul]
      rw [Finset.sum_congr rfl hrew]
      have hbij : ∑ x ∈ Finset.univ.erase (0 : ZMod p), (quadraticChar (ZMod p) (t * x⁻¹ - 1) : ℂ) =
          ∑ u ∈ Finset.univ.erase (-1 : ZMod p), (quadraticChar (ZMod p) u : ℂ) := by
        refine Finset.sum_bij (fun x _ => t * x⁻¹ - 1) ?_ ?_ ?_ ?_
        · intro x hx
          have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
          rw [Finset.mem_erase]
          refine ⟨?_, Finset.mem_univ _⟩
          intro h
          have : t * x⁻¹ = 0 := by linear_combination h
          exact mul_ne_zero ht (inv_ne_zero hx0) this
        · intro x₁ hx₁ x₂ hx₂ h
          have hx1 : x₁ ≠ 0 := (Finset.mem_erase.mp hx₁).1
          have hx2 : x₂ ≠ 0 := (Finset.mem_erase.mp hx₂).1
          have h1 : t * x₁⁻¹ = t * x₂⁻¹ := by linear_combination h
          have h2 : x₁⁻¹ = x₂⁻¹ := mul_left_cancel₀ ht h1
          exact inv_injective h2
        · intro u hu
          have hu1 : u ≠ -1 := (Finset.mem_erase.mp hu).1
          have hu0 : u + 1 ≠ 0 := by intro h; exact hu1 (by linear_combination h)
          refine ⟨t * (u + 1)⁻¹, Finset.mem_erase.mpr ⟨mul_ne_zero ht (inv_ne_zero hu0), Finset.mem_univ _⟩, ?_⟩
          field_simp [ht, hu0]
          ring
        · intro _ _; rfl
      rw [hbij]
      have htot : ∑ u : ZMod p, (quadraticChar (ZMod p) u : ℂ) = 0 := by
        exact_mod_cast sum_quadraticChar_eq_zero hp2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (-1 : ZMod p))] at htot
      have hlegm1 : (quadraticChar (ZMod p) (-1) : ℂ) = (legendreSym p (-1) : ℂ) := by
        rw [legendreSym_eq_qchar]; simp
      rw [hlegm1] at htot
      linear_combination htot
  simp_rw [hinner]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
  simp only [↓reduceIte]
  have hz0 : zetaZ p 0 = 1 := by simp [zetaZ]
  rw [hz0, mul_one]
  have herase : ∀ t ∈ Finset.univ.erase (0 : ZMod p),
      (if t = 0 then (p - 1 : ℂ) * (legendreSym p (-1) : ℂ) else -(legendreSym p (-1) : ℂ)) *
        zetaZ p t = -(legendreSym p (-1) : ℂ) * zetaZ p t := by
    intro t ht
    rw [if_neg (Finset.mem_erase.mp ht).1]
  rw [Finset.sum_congr rfl herase, ← Finset.mul_sum]
  have hsum_z : ∑ t ∈ Finset.univ.erase (0 : ZMod p), zetaZ p t = -1 := by
    have htot : ∑ t : ZMod p, zetaZ p t = 0 := by
      rw [← sum_range_eq_sum_zmod (zetaZ p)]
      have h1 : ∑ k ∈ Finset.range p, zetaZ p (k : ZMod p) =
          ∑ k ∈ Finset.range p, (zeta p) ^ ((1 : ℤ) * (k : ℤ)) := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [← Int.cast_natCast k, zetaZ_intCast, one_mul]
      rw [h1, geom_sum_zeta 1, if_neg (by
        intro hd
        have := Int.le_of_dvd (by norm_num) hd
        have := hp.two_le
        omega)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))] at htot
    rw [hz0] at htot
    linear_combination htot
  rw [hsum_z]
  ring

lemma gaussSum_ne_zero (hp2 : p ≠ 2) : gaussSum p ≠ 0 := by
  intro h
  have hsq := gaussSum_sq hp2
  rw [h, zero_pow two_ne_zero] at hsq
  have hp : p.Prime := Fact.out
  have h1 : (legendreSym p (-1) : ℂ) ≠ 0 := by
    have hne : ((-1 : ℤ) : ZMod p) ≠ 0 := by
      rw [Int.cast_neg, Int.cast_one, neg_ne_zero]
      exact one_ne_zero
    have hleg := legendreSym.eq_zero_iff p (-1)
    have : legendreSym p (-1) ≠ 0 := fun h0 => hne (hleg.mp h0)
    exact_mod_cast this
  have h2 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  exact mul_ne_zero h1 h2 hsq.symm

/-- Quadratic Gauss sum via squares: `∑_{x : ZMod p} ζ^{a x^2} = (a/p) τ` for `p ∤ a`. -/
lemma sum_zeta_sq (hp2 : p ≠ 2) (a : ℤ) (ha : ¬ (p : ℤ) ∣ a) :
    ∑ x : ZMod p, zetaZ p ((a : ZMod p) * x ^ 2) = (legendreSym p a : ℂ) * gaussSum p := by
  have hp : p.Prime := Fact.out
  have hcount : ∀ y : ZMod p,
      ((Finset.univ.filter fun x : ZMod p => x ^ 2 = y).card : ℂ) =
        1 + (quadraticChar (ZMod p) y : ℂ) := by
    intro y
    by_cases hy : y = 0
    · subst hy
      have hf : (Finset.univ.filter fun x : ZMod p => x ^ 2 = 0) = {0} := by
        ext x; simp
      rw [hf, Finset.card_singleton]; simp
    · by_cases hsq : IsSquare y
      · rcases hsq with ⟨r, rfl⟩
        have hr0 : r ≠ 0 := by intro h; subst h; simp at hy
        have hnr : r ≠ -r := by
          intro h
          have h2r : (2 : ZMod p) * r = 0 := by linear_combination h
          have h2ne : (2 : ZMod p) ≠ 0 := by
            intro h2
            have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
            have hle := Nat.le_of_dvd (by norm_num) hd
            have h2p := hp.two_le
            omega
          exact mul_ne_zero h2ne hr0 h2r
        have hf : (Finset.univ.filter fun x : ZMod p => x ^ 2 = r * r) = {r, -r} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, ← sq, sq_eq_sq_iff_eq_or_eq_neg]
        rw [hf, Finset.card_pair hnr]
        have hq : quadraticChar (ZMod p) (r * r) = 1 := by
          rw [← sq, map_pow]; exact quadraticChar_sq_one hr0
        rw [hq]; norm_num
      · have hf : (Finset.univ.filter fun x : ZMod p => x ^ 2 = y) = ∅ := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro hx
          exact hsq ⟨x, by rw [← hx, sq]⟩
        rw [hf, Finset.card_empty]
        have hq : quadraticChar (ZMod p) y = -1 :=
          (quadraticChar_neg_one_iff_not_isSquare).mpr hsq
        rw [hq]; norm_num
  have hgroup : ∑ x : ZMod p, zetaZ p ((a : ZMod p) * x ^ 2) =
      ∑ y : ZMod p, ((Finset.univ.filter fun x : ZMod p => x ^ 2 = y).card : ℂ) *
        zetaZ p ((a : ZMod p) * y) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ZMod p => x ^ 2)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    have hconst : ∀ x ∈ Finset.univ.filter (fun x : ZMod p => x ^ 2 = y),
        zetaZ p ((a : ZMod p) * x ^ 2) = zetaZ p ((a : ZMod p) * y) := by
      intro x hx; rw [(Finset.mem_filter.mp hx).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hgroup]
  simp_rw [hcount, add_mul, one_mul, Finset.sum_add_distrib]
  have hzero : ∑ y : ZMod p, zetaZ p ((a : ZMod p) * y) = 0 := by
    rw [← sum_range_eq_sum_zmod (fun y => zetaZ p ((a : ZMod p) * y))]
    have h1 : ∑ k ∈ Finset.range p, zetaZ p ((a : ZMod p) * (k : ZMod p)) =
        ∑ k ∈ Finset.range p, (zeta p) ^ (a * (k : ℤ)) := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [← Int.cast_natCast k, ← Int.cast_mul, zetaZ_intCast]
    rw [h1, geom_sum_zeta a, if_neg ha]
  rw [hzero, zero_add]
  have htw := gaussSum_twist hp2 a
  rw [← htw]
  symm
  have hcongr : ∑ k ∈ Finset.Ico 1 p, (legendreSym p k : ℂ) * (zeta p) ^ (a * (k : ℤ)) =
      ∑ k ∈ Finset.Ico 1 p, (quadraticChar (ZMod p) (k : ZMod p) : ℂ) *
        zetaZ p ((a : ZMod p) * (k : ZMod p)) := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hz : zetaZ p ((a : ZMod p) * (k : ZMod p)) = (zeta p) ^ (a * (k : ℤ)) := by
      rw [← Int.cast_natCast k, ← Int.cast_mul, zetaZ_intCast]
    rw [hz, legendreSym_eq_qchar]; simp
  rw [hcongr]
  exact sum_Ico_eq_sum_zmod
    (fun y => (quadraticChar (ZMod p) y : ℂ) * zetaZ p ((a : ZMod p) * y)) (by simp)

/-- Half-sum form: `-1 + 2 ∑_{k=0}^{(p-1)/2} ζ^{a k^2} = (a/p) τ` for `p ∤ a`. -/
lemma gaussSum_half_sum (hp2 : p ≠ 2) (a : ℤ) (ha : ¬ (p : ℤ) ∣ a) :
    -1 + 2 * ∑ k ∈ Finset.range ((p - 1) / 2 + 1), (zeta p) ^ (a * ((k : ℤ) ^ 2)) =
      (legendreSym p a : ℂ) * gaussSum p := by
  have hp : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := Nat.Prime.eq_two_or_odd hp |>.resolve_left hp2
  set n := (p - 1) / 2
  have h2n : 2 * n + 1 = p := by omega
  rw [← sum_zeta_sq hp2 a ha]
  have hsum_range : ∑ x : ZMod p, zetaZ p ((a : ZMod p) * x ^ 2) =
      ∑ k ∈ Finset.range p, (zeta p) ^ (a * ((k : ℤ) ^ 2)) := by
    rw [← sum_range_eq_sum_zmod (fun x => zetaZ p ((a : ZMod p) * x ^ 2))]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← Int.cast_natCast k, ← Int.cast_pow, ← Int.cast_mul, zetaZ_intCast]
  rw [hsum_range]
  have hsplit1 : ∑ k ∈ Finset.range p, (zeta p) ^ (a * ((k : ℤ) ^ 2)) =
      ∑ k ∈ Finset.range (n + 1), (zeta p) ^ (a * ((k : ℤ) ^ 2)) +
      ∑ k ∈ Finset.Ico (n + 1) p, (zeta p) ^ (a * ((k : ℤ) ^ 2)) :=
    (Finset.sum_range_add_sum_Ico _ (by omega)).symm
  have hsplit2 : ∑ k ∈ Finset.Ico (n + 1) p, (zeta p) ^ (a * ((k : ℤ) ^ 2)) =
      ∑ k ∈ Finset.Ico 1 (n + 1), (zeta p) ^ (a * ((k : ℤ) ^ 2)) := by
    refine Finset.sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Ico] at hk₁ hk₂; omega
    · intro j hj
      rw [Finset.mem_Ico] at hj
      refine ⟨p - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Ico] at hk
      apply zeta_zpow_mod
      have hcast : ((p - k : ℕ) : ℤ) = (p : ℤ) - (k : ℤ) := Nat.cast_sub (by omega)
      rw [hcast]
      exact Int.modEq_iff_dvd.mpr ⟨a * (p - 2 * k), by ring⟩
  have hsplit0 : ∑ k ∈ Finset.range (n + 1), (zeta p) ^ (a * ((k : ℤ) ^ 2)) =
      1 + ∑ k ∈ Finset.Ico 1 (n + 1), (zeta p) ^ (a * ((k : ℤ) ^ 2)) := by
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_pos n)]
    simp
  rw [hsplit1, hsplit2, hsplit0]
  ring

/-- Helper for Schur's proof: `ζ^k - ζ^j = 2 * I * sin(π(k-j)/p) * exp(I * π * (k+j)/p)`. -/
lemma zeta_pow_sub_zeta_pow (j k : ℕ) :
    (zeta p) ^ k - (zeta p) ^ j =
      (2 * Real.sin (Real.pi * ((k : ℝ) - j) / p) : ℂ) * Complex.I *
        Complex.exp (Complex.I * Real.pi * ((k : ℝ) + j) / p) := by
  unfold zeta
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have h1 : (k : ℂ) * (2 * Real.pi * Complex.I / p) =
      Complex.I * Real.pi * ((k : ℝ) + j) / p + Complex.I * (Real.pi * ((k : ℝ) - j) / p) := by
    push_cast; ring
  have h2 : (j : ℂ) * (2 * Real.pi * Complex.I / p) =
      Complex.I * Real.pi * ((k : ℝ) + j) / p - Complex.I * (Real.pi * ((k : ℝ) - j) / p) := by
    push_cast; ring
  rw [h1, h2, Complex.exp_add, Complex.exp_sub]
  have hsin : Complex.exp (Complex.I * ↑(Real.pi * ((k : ℝ) - j) / p)) -
      (Complex.exp (Complex.I * ↑(Real.pi * ((k : ℝ) - j) / p)))⁻¹ =
      2 * Complex.I * (Real.sin (Real.pi * ((k : ℝ) - j) / p) : ℂ) := by
    rw [← Complex.exp_neg, Complex.ofReal_sin, Complex.sin]
    have hmul : (↑(Real.pi * ((k : ℝ) - j) / p) : ℂ) * Complex.I =
        Complex.I * ↑(Real.pi * ((k : ℝ) - j) / p) := mul_comm _ _
    have hmul2 : -(↑(Real.pi * ((k : ℝ) - j) / p) : ℂ) * Complex.I =
        -(Complex.I * ↑(Real.pi * ((k : ℝ) - j) / p)) := by ring
    rw [hmul, hmul2]
    field_simp [Complex.I_ne_zero]
    ring_nf
    simp [Complex.I_sq]; ring
  have hrew : Complex.exp (Complex.I * Real.pi * ((k : ℝ) + j) / p) /
      Complex.exp (Complex.I * (Real.pi * ((k : ℝ) - j) / p)) =
      Complex.exp (Complex.I * Real.pi * ((k : ℝ) + j) / p) *
      (Complex.exp (Complex.I * (Real.pi * ((k : ℝ) - j) / p)))⁻¹ := div_eq_mul_inv _ _
  rw [hrew, ← mul_sub]
  have harg : Complex.I * (Real.pi * ((k : ℝ) - j) / p : ℂ) =
      Complex.I * ↑(Real.pi * ((k : ℝ) - j) / p) := by push_cast; rfl
  rw [harg, hsin]
  push_cast; ring

/-- Schur's theorem for the sign of the quadratic Gauss sum when `p ≡ 3 (mod 4)`:
`gaussSum p = I * √p`. -/
lemma gaussSum_eq_I_mul_sqrt (hp3 : p % 4 = 3) :
    gaussSum p = Complex.I * (Real.sqrt p : ℂ) := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hlegm1 : legendreSym p (-1) = -1 := by
    rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_three_mod_four hp3]
  have hsq : (gaussSum p) ^ 2 = -(p : ℂ) := by
    rw [gaussSum_sq hp2, hlegm1]; simp
  have hsqrt_sq : (Complex.I * (Real.sqrt p : ℂ)) ^ 2 = -(p : ℂ) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
    simp
  have hpm : gaussSum p = Complex.I * (Real.sqrt p : ℂ) ∨
      gaussSum p = -(Complex.I * (Real.sqrt p : ℂ)) := by
    have hdiff : (gaussSum p - Complex.I * (Real.sqrt p : ℂ)) *
        (gaussSum p + Complex.I * (Real.sqrt p : ℂ)) = 0 := by
      linear_combination hsq - hsqrt_sq
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · left; linear_combination h1
    · right; linear_combination h2
  rcases hpm with hpos | hneg
  · exact hpos
  · exfalso
    let s : ℂ := (Real.sqrt p : ℂ)
    have hs_ne : s ≠ 0 := by
      dsimp [s]
      exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp.pos)).ne'
    have hs_sq : s ^ 2 = (p : ℂ) := by
      dsimp [s]; rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast]
    let F : Matrix (Fin p) (Fin p) ℂ := Matrix.of fun j k => (zeta p) ^ (j.val * k.val)
    let A : Matrix (Fin p) (Fin p) ℂ := s⁻¹ • F
    let P : Matrix (Fin p) (Fin p) ℂ := Matrix.of fun j k =>
      if (j.val + k.val) % p = 0 then 1 else 0
    have hA2 : A * A = P := by
      ext j k
      simp only [A, F, P, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      have hsum : ∑ m : Fin p, s⁻¹ * zeta p ^ (j.val * m.val) * (s⁻¹ * zeta p ^ (m.val * k.val)) =
          (s ^ 2)⁻¹ * ∑ m ∈ Finset.range p, (zeta p) ^ (((j.val + k.val : ℕ) : ℤ) * (m : ℤ)) := by
        rw [Fin.sum_univ_eq_sum_range (fun m => s⁻¹ * zeta p ^ (j.val * m) * (s⁻¹ * zeta p ^ (m * k.val)))]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [← zpow_natCast, ← zpow_natCast]
        have he : ((j.val + k.val : ℕ) : ℤ) * (m : ℤ) = (j.val * m : ℕ) + (m * k.val : ℕ) := by
          push_cast; ring
        rw [he, zpow_add₀ (zeta_ne_zero p)]
        ring
      rw [hsum, geom_sum_zeta, hs_sq]
      have hdvd : (p : ℤ) ∣ ((j.val + k.val : ℕ) : ℤ) ↔ (j.val + k.val) % p = 0 := by
        rw [Int.natCast_dvd_natCast, Nat.dvd_iff_mod_eq_zero]
      by_cases hc : (j.val + k.val) % p = 0
      · rw [if_pos (hdvd.mpr hc), if_pos hc]
        exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero)
      · rw [if_neg (fun h => hc (hdvd.mp h)), if_neg hc, mul_zero]
    have hP2 : P * P = 1 := by
      ext j k
      simp only [P, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
      let m0 : Fin p := ⟨(p - j.val) % p, Nat.mod_lt _ hp.pos⟩
      have hm0 : (j.val + m0.val) % p = 0 := by
        have hjlt : j.val < p := j.isLt
        by_cases hj0 : j.val = 0
        · simp [m0, hj0]
        · have hsub : (p - j.val) % p = p - j.val := Nat.mod_eq_of_lt (by omega)
          have hval : m0.val = p - j.val := hsub
          rw [hval, Nat.add_sub_of_le hjlt.le, Nat.mod_self]
      have huniq : ∀ m : Fin p, (j.val + m.val) % p = 0 → m = m0 := by
        intro m hm
        ext
        have hjlt : j.val < p := j.isLt
        have hmlt : m.val < p := m.isLt
        by_cases hj0 : j.val = 0
        · rw [hj0, zero_add, Nat.mod_eq_of_lt hmlt] at hm
          simp [m0, hj0, hm]
        · have hsub : (p - j.val) % p = p - j.val := Nat.mod_eq_of_lt (by omega)
          have hval : m0.val = p - j.val := hsub
          rw [hval]
          have hd : p ∣ j.val + m.val := Nat.dvd_of_mod_eq_zero hm
          rcases hd with ⟨q, hq⟩
          have hpos : 0 < j.val + m.val := by omega
          have hq1 : q = 1 := by nlinarith
          subst hq1; omega
      rw [Finset.sum_eq_single m0]
      · rw [if_pos hm0, one_mul]
        have hiff : (m0.val + k.val) % p = 0 ↔ j = k := by
          constructor
          · intro hk
            have hjlt : j.val < p := j.isLt
            have hklt : k.val < p := k.isLt
            have h1 : (j.val + m0.val) % p = (k.val + m0.val) % p := by
              rw [hm0, add_comm, hk]
            have h2' : (j.val : ZMod p) + m0.val = (k.val : ZMod p) + m0.val := by
              have := (ZMod.natCast_eq_natCast_iff _ _ p).mpr h1
              simpa using this
            have h3 : (j.val : ZMod p) = (k.val : ZMod p) := add_right_cancel h2'
            have h4 := congrArg ZMod.val h3
            rw [ZMod.val_natCast_of_lt hjlt, ZMod.val_natCast_of_lt hklt] at h4
            exact Fin.ext h4
          · rintro rfl
            rw [add_comm]; exact hm0
        by_cases h1 : (m0.val + k.val) % p = 0
        · rw [if_pos h1, if_pos (hiff.mp h1)]
        · rw [if_neg h1, if_neg (fun h => h1 (hiff.mpr h))]
      · intro m _ hm
        rw [if_neg (fun h => hm (huniq m h)), zero_mul]
      · intro h; exact absurd (Finset.mem_univ m0) h
    have hA4 : A * (A * A * A) = 1 := by
      calc A * (A * A * A) = (A * A) * (A * A) := by noncomm_ring
        _ = P * P := by rw [hA2]
        _ = 1 := hP2
    -- 2. Traces of I, A, A^2, A^3
    have htrI : Matrix.trace (1 : Matrix (Fin p) (Fin p) ℂ) = (p : ℂ) := by
      simp [Matrix.trace]
    have htrA : Matrix.trace A = -Complex.I := by
      simp only [Matrix.trace, Matrix.diag_apply, A, F, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul, ← Finset.mul_sum]
      have hsum : ∑ i : Fin p, zeta p ^ (i.val * i.val) = gaussSum p := by
        have h1 : ∑ i : Fin p, zeta p ^ (i.val * i.val) =
            ∑ k ∈ Finset.range p, (zeta p) ^ ((1 : ℤ) * ((k : ℤ) ^ 2)) := by
          rw [Fin.sum_univ_eq_sum_range (fun k => zeta p ^ (k * k))]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [one_mul, ← zpow_natCast, sq]; norm_cast
        have h2 : ∑ k ∈ Finset.range p, (zeta p) ^ ((1 : ℤ) * ((k : ℤ) ^ 2)) =
            ∑ x : ZMod p, zetaZ p (((1 : ℤ) : ZMod p) * x ^ 2) := by
          rw [← sum_range_eq_sum_zmod (fun x => zetaZ p (((1 : ℤ) : ZMod p) * x ^ 2))]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          have hz := zetaZ_intCast (p := p) ((1 : ℤ) * ((k : ℤ) ^ 2))
          simpa using hz.symm
        rw [h1, h2, sum_zeta_sq hp2 1 (by
          intro hd; have := Int.le_of_dvd (by norm_num) hd; have := hp.two_le; omega)]
        simp
      rw [hsum, hneg]
      have : -(Complex.I * (Real.sqrt p : ℂ)) = -(Complex.I * s) := rfl
      rw [this]
      field_simp [hs_ne]
    have htrA2 : Matrix.trace (A * A) = 1 := by
      rw [hA2]
      simp only [Matrix.trace, Matrix.diag_apply, P, Matrix.of_apply]
      rw [Finset.sum_eq_single (⟨0, hp.pos⟩ : Fin p)]
      · simp
      · intro j _ hj
        rw [if_neg]
        intro h
        have hjlt : j.val < p := j.isLt
        have hd : p ∣ 2 * j.val := Nat.dvd_of_mod_eq_zero (by rwa [← two_mul] at h)
        have hdj : p ∣ j.val := (hp.dvd_mul.mp hd).resolve_left (by
          intro h2; have := Nat.le_of_dvd (by norm_num) h2; omega)
        have hj0 : j.val = 0 := Nat.eq_zero_of_dvd_of_lt hdj hjlt
        exact hj (Fin.ext hj0)
      · intro h; exact absurd (Finset.mem_univ _) h
    have htrA3 : Matrix.trace (A * A * A) = Complex.I := by
      have hPA : A * A * A = P * A := by rw [hA2]
      rw [hPA]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, P, A, F,
        Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      have hdiag : ∀ j : Fin p,
          ∑ k : Fin p, (if (j.val + k.val) % p = 0 then (1 : ℂ) else 0) *
            (s⁻¹ * zeta p ^ (k.val * j.val)) = s⁻¹ * (zeta p) ^ ((-1 : ℤ) * ((j.val : ℤ) ^ 2)) := by
        intro j
        let k0 : Fin p := ⟨(p - j.val) % p, Nat.mod_lt _ hp.pos⟩
        have hk0 : (j.val + k0.val) % p = 0 := by
          have hjlt : j.val < p := j.isLt
          by_cases hj0 : j.val = 0
          · simp [k0, hj0]
          · have hval : k0.val = p - j.val := Nat.mod_eq_of_lt (by omega)
            rw [hval, Nat.add_sub_of_le hjlt.le, Nat.mod_self]
        rw [Finset.sum_eq_single k0]
        · rw [if_pos hk0, one_mul]
          congr 1
          rw [← zpow_natCast]
          apply zeta_zpow_mod
          have hmod : ((k0.val : ℤ) + (j.val : ℤ)) ≡ 0 [ZMOD p] := by
            rw [add_comm, ← Nat.cast_add]
            exact Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero hk0))
          have hk0_eq : (k0.val : ℤ) ≡ -(j.val : ℤ) [ZMOD p] := by
            have := hmod.sub_right (j.val : ℤ)
            simpa using this
          have hmul := hk0_eq.mul_right (j.val : ℤ)
          simpa [sq, mul_comm] using hmul
        · intro k _ hk
          rw [if_neg, zero_mul]
          intro h
          have hjlt : j.val < p := j.isLt
          have hklt : k.val < p := k.isLt
          apply hk; ext
          by_cases hj0 : j.val = 0
          · rw [hj0, zero_add, Nat.mod_eq_of_lt hklt] at h; simp [k0, hj0, h]
          · have hval : k0.val = p - j.val := Nat.mod_eq_of_lt (by omega)
            rw [hval]
            have hd : p ∣ j.val + k.val := Nat.dvd_of_mod_eq_zero h
            rcases hd with ⟨q, hq⟩
            have hpos : 0 < j.val + k.val := by omega
            have hq1 : q = 1 := by nlinarith
            subst hq1; omega
        · intro h; exact absurd (Finset.mem_univ k0) h
      simp_rw [hdiag, ← Finset.mul_sum]
      have hsum : ∑ j : Fin p, (zeta p) ^ ((-1 : ℤ) * ((j.val : ℤ) ^ 2)) =
          (legendreSym p (-1) : ℂ) * gaussSum p := by
        rw [Fin.sum_univ_eq_sum_range (fun k => (zeta p) ^ ((-1 : ℤ) * ((k : ℤ) ^ 2)))]
        have h2 : ∑ k ∈ Finset.range p, (zeta p) ^ ((-1 : ℤ) * ((k : ℤ) ^ 2)) =
            ∑ x : ZMod p, zetaZ p (((-1 : ℤ) : ZMod p) * x ^ 2) := by
          rw [← sum_range_eq_sum_zmod (fun x => zetaZ p (((-1 : ℤ) : ZMod p) * x ^ 2))]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          have hz := zetaZ_intCast (p := p) ((-1 : ℤ) * ((k : ℤ) ^ 2))
          simpa using hz.symm
        rw [h2, sum_zeta_sq hp2 (-1) (by
          intro hd; have := Int.le_of_dvd (by norm_num) (dvd_neg.mp hd); have := hp.two_le; omega)]
      rw [hsum, hlegm1, hneg]
      have : -(Complex.I * (Real.sqrt p : ℂ)) = -(Complex.I * s) := rfl
      rw [this]
      simp only [Int.cast_neg, Int.cast_one]
      field_simp [hs_ne]
    -- 3. Spectral projections Q_r for eigenvalues ![1, -1, I, -I]
    let wList : Fin 4 → ℂ := ![1, -1, Complex.I, -Complex.I]
    let Q : Fin 4 → Matrix (Fin p) (Fin p) ℂ := fun r =>
      (1 / 4 : ℂ) • (1 + (wList r)⁻¹ • A + ((wList r)⁻¹ ^ 2) • (A * A) +
        ((wList r)⁻¹ ^ 3) • (A * A * A))
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    have hI4 : Complex.I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num
    have hA_mul_Q : ∀ r : Fin 4, A * Q r = wList r • Q r := by
      intro r
      have hw4 : (wList r) ^ 4 = 1 := by
        fin_cases r <;> simp [wList, hI4] <;> norm_num
      have hw0 : wList r ≠ 0 := by fin_cases r <;> simp [wList]
      have hwi4 : (wList r)⁻¹ ^ 4 = 1 := by rw [inv_pow, hw4, inv_one]
      dsimp only [Q]
      rw [Matrix.mul_smul]
      conv_rhs => rw [smul_smul, mul_comm (wList r) (1 / 4 : ℂ), ← smul_smul]
      congr 1
      simp only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, smul_add, smul_smul]
      rw [hA4]
      have c1 : wList r * (wList r)⁻¹ = 1 := mul_inv_cancel₀ hw0
      have c2 : wList r * (wList r)⁻¹ ^ 2 = (wList r)⁻¹ := by
        rw [sq, ← mul_assoc, c1, one_mul]
      have c3 : wList r * (wList r)⁻¹ ^ 3 = (wList r)⁻¹ ^ 2 := by
        rw [pow_succ', ← mul_assoc, c1, one_mul]
      have c4 : (wList r)⁻¹ ^ 3 = wList r := by
        calc (wList r)⁻¹ ^ 3 = (wList r * (wList r)⁻¹) * (wList r)⁻¹ ^ 3 := by rw [c1, one_mul]
          _ = wList r * ((wList r)⁻¹ ^ 4) := by rw [mul_assoc, ← pow_succ']
          _ = wList r := by rw [hwi4, mul_one]
      rw [c1, c2, c3, c4, one_smul]
      have hA3 : A * (A * A) = A * A * A := (Matrix.mul_assoc A A A).symm
      rw [hA3]
      abel
    have hQ_sum : ∑ r : Fin 4, Q r = 1 := by
      rw [Fin.sum_univ_four]
      dsimp [Q, wList]
      ext j k
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      ring_nf
      simp [Complex.I_sq, hI3]
    have hQ_mul : ∀ r t : Fin 4, Q r * Q t = if r = t then Q r else 0 := by
      intro r t
      have hA2Q : (A * A) * Q t = (wList t ^ 2) • Q t := by
        rw [Matrix.mul_assoc, hA_mul_Q, Matrix.mul_smul, hA_mul_Q, smul_smul, sq]
      have hA3Q : (A * A * A) * Q t = (wList t ^ 3) • Q t := by
        calc (A * A * A) * Q t = A * ((A * A) * Q t) := by noncomm_ring
          _ = A * (wList t ^ 2 • Q t) := by rw [hA2Q]
          _ = wList t ^ 2 • (A * Q t) := Matrix.mul_smul _ _ _
          _ = (wList t ^ 3) • Q t := by rw [hA_mul_Q, smul_smul, ← pow_succ]
      have hQr : Q r * Q t =
          ((1 / 4 : ℂ) * (1 + (wList r)⁻¹ * wList t +
            (wList r)⁻¹ ^ 2 * wList t ^ 2 + (wList r)⁻¹ ^ 3 * wList t ^ 3)) • Q t := by
        change ((1 / 4 : ℂ) • (1 + (wList r)⁻¹ • A + ((wList r)⁻¹ ^ 2) • (A * A) +
          ((wList r)⁻¹ ^ 3) • (A * A * A))) * Q t = _
        simp only [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, hA_mul_Q, hA2Q, hA3Q,
          smul_smul, one_smul]
        ext j k
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [hQr]
      have hcoeff : (1 / 4 : ℂ) * (1 + (wList r)⁻¹ * wList t +
          (wList r)⁻¹ ^ 2 * wList t ^ 2 + (wList r)⁻¹ ^ 3 * wList t ^ 3) =
          if r = t then 1 else 0 := by
        fin_cases r <;> fin_cases t <;> simp [wList] <;> ring_nf <;> simp [Complex.I_sq, hI3, hI4] <;> norm_num
      rw [hcoeff]
      split_ifs with hrt
      · subst hrt; simp
      · simp
    -- Traces of Q r
    let m : Fin 4 → ℕ := ![(p + 1) / 4, (p + 1) / 4, (p - 3) / 4, (p + 1) / 4]
    have htrQ : ∀ r : Fin 4, Matrix.trace (Q r) = (m r : ℂ) := by
      intro r
      have hp1 : (((p + 1) / 4 : ℕ) : ℂ) = ((p : ℂ) + 1) / 4 := by
        have hdiv : 4 ∣ p + 1 := by omega
        have hmul : ((p + 1) / 4 : ℕ) * 4 = p + 1 := Nat.div_mul_cancel hdiv
        have hC : (((p + 1) / 4 : ℕ) : ℂ) * 4 = (p : ℂ) + 1 := by exact_mod_cast hmul
        linear_combination hC / 4
      have hp3' : (((p - 3) / 4 : ℕ) : ℂ) = ((p : ℂ) - 3) / 4 := by
        have hdiv : 4 ∣ p - 3 := by omega
        have hmul : ((p - 3) / 4 : ℕ) * 4 = p - 3 := Nat.div_mul_cancel hdiv
        have hC : (((p - 3) / 4 : ℕ) : ℂ) * 4 = (p : ℂ) - 3 := by
          have hsub : ((p - 3 : ℕ) : ℂ) = (p : ℂ) - 3 := by
            rw [Nat.cast_sub (by omega)]; norm_num
          rw [← hsub]; exact_mod_cast hmul
        linear_combination hC / 4
      dsimp only [Q]
      simp only [Matrix.trace_smul, Matrix.trace_add, htrI, htrA, htrA2, htrA3, smul_eq_mul]
      fin_cases r <;> simp [wList, m, hp1, hp3'] <;> ring_nf <;> simp [Complex.I_sq, hI3, hI4] <;> ring
    -- 4. Direct sum decomposition of V = Fin p → ℂ into ranges of Q r
    let V := Fin p → ℂ
    let W : Fin 4 → Submodule ℂ V := fun r => LinearMap.range (Q r).mulVecLin
    have hW_mem : ∀ (r : Fin 4) (v : V), v ∈ W r ↔ (Q r).mulVec v = v := by
      intro r v
      constructor
      · rintro ⟨u, rfl⟩
        show (Q r).mulVec ((Q r).mulVec u) = (Q r).mulVec u
        rw [Matrix.mulVec_mulVec, hQ_mul, if_pos rfl]
      · intro hv; exact ⟨v, hv⟩
    have hW_orth : ∀ (r t : Fin 4) (v : V), r ≠ t → v ∈ W t → (Q r).mulVec v = 0 := by
      intro r t v hrt hv
      rw [hW_mem] at hv
      rw [← hv, Matrix.mulVec_mulVec, hQ_mul, if_neg hrt, Matrix.zero_mulVec]
    have hdisj : DirectSum.IsInternal W := by
      rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
      constructor
      · rw [iSupIndep_def]
        intro r
        rw [Submodule.disjoint_def]
        intro v hv1 hv2
        -- v ∈ W r so Q r * v = v; v ∈ ⨆ t ≠ r, W t so Q r * v = 0
        have h1 : (Q r).mulVec v = v := (hW_mem r v).mp hv1
        have h2 : (Q r).mulVec v = 0 := by
          have hker : (⨆ (t : Fin 4) (_ : t ≠ r), W t) ≤ LinearMap.ker (Q r).mulVecLin := by
            refine iSup₂_le (fun t htr => ?_)
            intro u hu
            exact hW_orth r t u htr.symm hu
          exact hker hv2
        rw [← h1, h2]
      · rw [eq_top_iff]
        intro v _
        have hv : v = ∑ r : Fin 4, (Q r).mulVec v := by
          have := congrArg (fun M : Matrix (Fin p) (Fin p) ℂ => M.mulVec v) hQ_sum
          simp only [Matrix.one_mulVec, Matrix.sum_mulVec] at this
          exact this.symm
        rw [hv]
        exact Submodule.sum_mem _ (fun r _ => Submodule.mem_iSup_of_mem r ⟨v, rfl⟩)
    -- Pick a basis of each W r and combine them into a basis of V
    let bW : ∀ r : Fin 4, Module.Basis (Fin (Module.finrank ℂ (W r))) ℂ (W r) :=
      fun r => Module.finBasis ℂ (W r)
    let B : Module.Basis (Σ r : Fin 4, Fin (Module.finrank ℂ (W r))) ℂ V :=
      hdisj.collectedBasis bW
    have htoMat_std : ∀ M : Matrix (Fin p) (Fin p) ℂ,
        LinearMap.toMatrix (Pi.basisFun ℂ (Fin p)) (Pi.basisFun ℂ (Fin p)) M.mulVecLin = M := by
      intro M
      ext i j
      simp [LinearMap.toMatrix_apply, Matrix.mulVec_single]
    have hB_mem : ∀ (t : Fin 4) (k : Fin (Module.finrank ℂ (W t))), B ⟨t, k⟩ ∈ W t := by
      intro t k
      have hB : B ⟨t, k⟩ = (bW t k : V) := congrFun (DirectSum.IsInternal.collectedBasis_coe hdisj bW) ⟨t, k⟩
      rw [hB]; exact (bW t k).2
    -- In basis B, Q r is diagonal with 1 on block r and 0 elsewhere, so trace(Q r) = finrank (W r)!
    have hfinrank : ∀ r : Fin 4, Module.finrank ℂ (W r) = m r := by
      intro r
      have htr1 : LinearMap.trace ℂ V (Q r).mulVecLin = Matrix.trace (Q r) := by
        rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin p)), htoMat_std]
      have htr2 : LinearMap.trace ℂ V (Q r).mulVecLin = (Module.finrank ℂ (W r) : ℂ) := by
        rw [LinearMap.trace_eq_matrix_trace ℂ B]
        simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply]
        have hdiag : ∀ x : (Σ t : Fin 4, Fin (Module.finrank ℂ (W t))),
            B.repr ((Q r).mulVecLin (B x)) x = if x.1 = r then 1 else 0 := by
          intro ⟨t, k⟩
          have hmem : B ⟨t, k⟩ ∈ W t := hB_mem t k
          by_cases htr : t = r
          · subst htr
            rw [if_pos rfl]
            have hfix : (Q t).mulVecLin (B ⟨t, k⟩) = B ⟨t, k⟩ := (hW_mem t _).mp hmem
            rw [hfix, B.repr_self, Finsupp.single_eq_same]
          · rw [if_neg htr]
            have hzero : (Q r).mulVecLin (B ⟨t, k⟩) = 0 := hW_orth r t _ (Ne.symm htr) hmem
            rw [hzero, map_zero, Finsupp.zero_apply]
        simp_rw [hdiag]
        rw [Fintype.sum_sigma]
        rw [Finset.sum_eq_single r]
        · simp
        · intro t _ ht
          simp [if_neg ht]
        · intro h; exact absurd (Finset.mem_univ r) h
      have heq : (Module.finrank ℂ (W r) : ℂ) = (m r : ℂ) := by
        rw [← htr2, htr1, htrQ]
      exact Nat.cast_injective heq
    -- In basis B, A is diagonal with eigenvalue wList r on block r!
    have hdetA_eig : A.det = ∏ r : Fin 4, (wList r) ^ (m r) := by
      have hdet1 : LinearMap.det A.mulVecLin = A.det := by
        rw [← LinearMap.det_toMatrix (Pi.basisFun ℂ (Fin p)), htoMat_std]
      rw [← hdet1, ← LinearMap.det_toMatrix B]
      have hmat : LinearMap.toMatrix B B A.mulVecLin =
          Matrix.diagonal (fun x : (Σ r : Fin 4, Fin (Module.finrank ℂ (W r))) => wList x.1) := by
        ext ⟨r, i⟩ ⟨t, j⟩
        rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
        have hmem : B ⟨t, j⟩ ∈ W t := hB_mem t j
        have heig : A.mulVecLin (B ⟨t, j⟩) = wList t • B ⟨t, j⟩ := by
          have hfix : (Q t).mulVec (B ⟨t, j⟩) = B ⟨t, j⟩ := (hW_mem t _).mp hmem
          show A.mulVec (B ⟨t, j⟩) = wList t • B ⟨t, j⟩
          rw [← hfix, Matrix.mulVec_mulVec, hA_mul_Q, Matrix.smul_mulVec]
        rw [heig, map_smul, B.repr_self, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
        by_cases h : (⟨r, i⟩ : Σ r : Fin 4, Fin (Module.finrank ℂ (W r))) = ⟨t, j⟩
        · rw [if_pos h.symm, if_pos h, mul_one]
          exact congrArg wList (congrArg Sigma.fst h).symm
        · rw [if_neg (Ne.symm h), if_neg h, mul_zero]
      rw [hmat, Matrix.det_diagonal, Fintype.prod_sigma]
      refine Finset.prod_congr rfl (fun r _ => ?_)
      dsimp only
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hfinrank r]
    -- Evaluate ∏ r, (wList r) ^ (m r) explicitly!
    have hdetA_val : A.det = (-1 : ℂ) ^ ((p + 1) / 4) * (-Complex.I) := by
      rw [hdetA_eig, Fin.prod_univ_four]
      simp only [wList, m, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_pow,
        one_mul]
      have hk : (p + 1) / 4 = (p - 3) / 4 + 1 := by omega
      have hII : Complex.I ^ ((p - 3) / 4) * (-Complex.I) ^ ((p - 3) / 4) = 1 := by
        rw [← mul_pow]
        have : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
        rw [this, one_pow]
      rw [hk, pow_succ (-Complex.I)]
      calc (-1 : ℂ) ^ ((p - 3) / 4 + 1) * Complex.I ^ ((p - 3) / 4) * ((-Complex.I) ^ ((p - 3) / 4) * -Complex.I)
          = (-1 : ℂ) ^ ((p - 3) / 4 + 1) * (Complex.I ^ ((p - 3) / 4) * (-Complex.I) ^ ((p - 3) / 4)) * (-Complex.I) := by ring
        _ = (-1 : ℂ) ^ ((p - 3) / 4 + 1) * (-Complex.I) := by rw [hII, mul_one]
    -- 5. Compute A.det via Vandermonde and sin > 0!
    have hdetF : F.det = ∏ j : Fin p, ∏ k ∈ Finset.univ.filter (j < ·), ((zeta p) ^ k.val - (zeta p) ^ j.val) := by
      have hF_vand : F = (Matrix.vandermonde (fun j : Fin p => (zeta p) ^ j.val))ᵀ := by
        ext j k
        simp only [F, Matrix.transpose_apply, Matrix.vandermonde_apply, Matrix.of_apply,
          ← pow_mul, mul_comm]
      rw [hF_vand, Matrix.det_transpose, Matrix.det_vandermonde]
      refine Finset.prod_congr rfl (fun j _ => Finset.prod_congr (by ext k; simp) (fun _ _ => rfl))
    have hdetA_vand : ∃ R : ℝ, 0 < R ∧ A.det = (R : ℂ) * Complex.I ^ (p * (p - 1) / 2) := by
      have hdet_smul : A.det = (s⁻¹) ^ p * F.det := by
        dsimp [A]
        rw [Matrix.det_smul, Fintype.card_fin]
      rw [hdet_smul, hdetF]
      simp_rw [zeta_pow_sub_zeta_pow]
      -- Separate the product into positive real part, I's, and exp(...)
      let S : Finset (Fin p × Fin p) := (Finset.univ ×ˢ Finset.univ).filter (fun jk => jk.1 < jk.2)
      have hprod_eq : ∀ f : Fin p → Fin p → ℂ,
          (∏ j : Fin p, ∏ k ∈ Finset.univ.filter (j < ·), f j k) = ∏ jk ∈ S, f jk.1 jk.2 := by
        intro f
        rw [Finset.prod_filter, Finset.prod_product]
        refine Finset.prod_congr rfl (fun j _ => ?_)
        rw [Finset.prod_filter]
      rw [hprod_eq (fun j k => (2 * Real.sin (Real.pi * ((k.val : ℝ) - j.val) / p) : ℂ) *
        Complex.I * Complex.exp (Complex.I * Real.pi * ((k.val : ℝ) + j.val) / p))]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      -- Card of S is p * (p - 1) / 2
      have hcardS : S.card = p * (p - 1) / 2 := by
        have h1 : S.card = ∑ j : Fin p, (Finset.univ.filter (fun k : Fin p => j < k)).card := by
          dsimp [S]
          rw [Finset.card_filter, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Finset.card_filter]
        rw [h1]
        have h2 : ∀ j : Fin p, (Finset.univ.filter (fun k : Fin p => j < k)).card = p - 1 - j.val := by
          intro j
          have hbij : (Finset.univ.filter (fun k : Fin p => j < k)).card =
              (Finset.Ioo j.val p).card := by
            refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
            · intro k hk
              rw [Finset.mem_filter] at hk
              exact Finset.mem_Ioo.mpr ⟨hk.2, k.isLt⟩
            · intro k₁ _ k₂ _ h; exact Fin.ext h
            · intro m hm
              rw [Finset.mem_Ioo] at hm
              exact ⟨⟨m, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩, rfl⟩
          rw [hbij, Nat.card_Ioo]; omega
        simp_rw [h2]
        rw [Fin.sum_univ_eq_sum_range (fun j => p - 1 - j)]
        have hrev : ∑ j ∈ Finset.range p, (p - 1 - j) = ∑ j ∈ Finset.range p, j := by
          refine Finset.sum_bij (fun j _ => p - 1 - j) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
          · intro a ha b hb h; rw [Finset.mem_range] at ha hb; omega
          · intro y hy; rw [Finset.mem_range] at hy
            exact ⟨p - 1 - y, Finset.mem_range.mpr (by omega), by omega⟩
          · intro j _; rfl
        rw [hrev, Finset.sum_range_id]
      -- Product of exp(I * π * (k + j) / p) over S is 1!
      have hexp1 : (∏ jk ∈ S, Complex.exp (Complex.I * Real.pi * ((jk.2.val : ℝ) + jk.1.val) / p)) = 1 := by
        rw [← Complex.exp_sum]
        have hsum_nat : ∑ jk ∈ S, (jk.2.val + jk.1.val) = p * ((p - 1) / 2) * (p - 1) := by
          -- Double count: ∑_{j < k} (k + j) = (1/2) * ∑_{j ≠ k} (k + j) = (p - 1) * ∑_j j
          have h2sum : 2 * ∑ jk ∈ S, (jk.2.val + jk.1.val) =
              ∑ j : Fin p, ∑ k : Fin p, (if j = k then 0 else j.val + k.val) := by
            let S' : Finset (Fin p × Fin p) := (Finset.univ ×ˢ Finset.univ).filter (fun jk => jk.2 < jk.1)
            have hS' : ∑ jk ∈ S', (jk.1.val + jk.2.val) = ∑ jk ∈ S, (jk.2.val + jk.1.val) := by
              refine Finset.sum_bij (fun jk _ => (jk.2, jk.1)) ?_ ?_ ?_ ?_
              · intro jk hjk; simp [S, S'] at hjk ⊢; exact hjk
              · intro a _ b _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
              · intro jk hjk; exact ⟨(jk.2, jk.1), by simp [S, S'] at hjk ⊢; exact hjk, rfl⟩
              · intro jk _; rfl
            have hunion : S ∪ S' = (Finset.univ ×ˢ Finset.univ).filter (fun jk : Fin p × Fin p => jk.1 ≠ jk.2) := by
              ext ⟨j, k⟩; simp only [S, S', Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]; exact ne_iff_lt_or_gt.symm
            have hdisjS : Disjoint S S' := by
              rw [Finset.disjoint_left]
              intro ⟨j, k⟩ h1 h2; simp [S, S'] at h1 h2; exact absurd h1 (not_lt.mpr h2.le)
            rw [two_mul]
            have hS_comm : ∑ jk ∈ S, (jk.2.val + jk.1.val) = ∑ jk ∈ S, (jk.1.val + jk.2.val) :=
              Finset.sum_congr rfl (fun jk _ => add_comm _ _)
            have hS_eq : ∑ jk ∈ S, (jk.2.val + jk.1.val) + ∑ jk ∈ S, (jk.2.val + jk.1.val) = ∑ jk ∈ S, (jk.1.val + jk.2.val) + ∑ jk ∈ S', (jk.1.val + jk.2.val) := by rw [← hS_comm, ← hS']
            rw [hS_eq, ← Finset.sum_union hdisjS, hunion, Finset.sum_filter, Finset.univ_product_univ, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
            split_ifs <;> simp_all
          have hrhs : ∑ j : Fin p, ∑ k : Fin p, (if j = k then 0 else j.val + k.val) =
              2 * (p - 1) * ∑ j : Fin p, j.val := by
            have h1 : ∀ j : Fin p, ∑ k : Fin p, (if j = k then 0 else j.val + k.val) =
                (p - 1) * j.val + (∑ k : Fin p, k.val) - j.val := by
              intro j
              have hsplit : ∑ k : Fin p, (if j = k then 0 else j.val + k.val) =
                  ∑ k ∈ Finset.univ.erase j, (j.val + k.val) := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
                simp only [↓reduceIte, zero_add]
                refine Finset.sum_congr rfl (fun k hk => if_neg (Ne.symm (Finset.mem_erase.mp hk).1))
              rw [hsplit, Finset.sum_add_distrib, Finset.sum_const,
                Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
                smul_eq_mul]
              have hle : j.val ≤ ∑ k : Fin p, k.val :=
                Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
              have her : ∑ k ∈ Finset.univ.erase j, k.val = (∑ k : Fin p, k.val) - j.val := by
                have := Finset.add_sum_erase Finset.univ (fun k : Fin p => k.val) (Finset.mem_univ j)
                omega
              rw [her]; omega
            simp_rw [h1]
            have h2 : ∑ j : Fin p, ((p - 1) * j.val + (∑ k : Fin p, k.val) - j.val) =
                (p - 1) * (∑ j : Fin p, j.val) + p * (∑ k : Fin p, k.val) - ∑ j : Fin p, j.val := by
              have hle2 : ∀ j : Fin p, j.val ≤ (p - 1) * j.val + ∑ k : Fin p, k.val := by
                intro j
                have hle_j : j.val ≤ ∑ k : Fin p, k.val := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
                omega
              have hadd : (∑ j : Fin p, ((p - 1) * j.val + (∑ k : Fin p, k.val) - j.val)) + ∑ j : Fin p, j.val =
                  (p - 1) * (∑ j : Fin p, j.val) + p * (∑ k : Fin p, k.val) := by
                rw [← Finset.sum_add_distrib]
                have hcongr : ∑ j : Fin p, (((p - 1) * j.val + (∑ k : Fin p, k.val) - j.val) + j.val) =
                    ∑ j : Fin p, ((p - 1) * j.val + ∑ k : Fin p, k.val) :=
                  Finset.sum_congr rfl (fun j _ => Nat.sub_add_cancel (hle2 j))
                rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
                  Finset.card_univ, Fintype.card_fin, smul_eq_mul]
              omega
            rw [h2]
            have hp2' := hp.two_le
            have htot_eq : (p - 1) * (∑ j : Fin p, j.val) + p * (∑ k : Fin p, k.val) - ∑ j : Fin p, j.val =
                2 * (p - 1) * ∑ j : Fin p, j.val := by
              have h1' : p * (∑ k : Fin p, k.val) = (p - 1) * (∑ j : Fin p, j.val) + ∑ j : Fin p, j.val := by
                have hp_eq : p = (p - 1) + 1 := by omega
                calc p * (∑ k : Fin p, k.val)
                    = ((p - 1) + 1) * (∑ k : Fin p, k.val) := congrArg (· * _) hp_eq
                  _ = (p - 1) * (∑ j : Fin p, j.val) + ∑ j : Fin p, j.val := by rw [add_mul, one_mul]
              rw [h1']
              have hsub : (p - 1) * (∑ j : Fin p, j.val) + ((p - 1) * (∑ j : Fin p, j.val) + ∑ j : Fin p, j.val) - ∑ j : Fin p, j.val =
                  (p - 1) * (∑ j : Fin p, j.val) + (p - 1) * (∑ j : Fin p, j.val) := by omega
              rw [hsub]; ring
            exact htot_eq
          have htot : ∑ j : Fin p, j.val = p * ((p - 1) / 2) := by
            rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => j), Finset.sum_range_id]
            have hdiv : 2 ∣ p - 1 := by omega
            exact Nat.mul_div_assoc p hdiv
          have hmul_eq : 2 * ∑ jk ∈ S, (jk.2.val + jk.1.val) = 2 * (p * ((p - 1) / 2) * (p - 1)) := by
            rw [h2sum, hrhs, htot]; ring
          exact Nat.eq_of_mul_eq_mul_left two_pos hmul_eq
        have hsum_eq : ∑ jk ∈ S, Complex.I * Real.pi * ((jk.2.val : ℝ) + jk.1.val) / p =
            ((p - 1) / 2 * ((p - 1) / 2) : ℕ) * (2 * Real.pi * Complex.I) := by
          have h1 : ∑ jk ∈ S, Complex.I * Real.pi * ((jk.2.val : ℝ) + jk.1.val) / p =
              Complex.I * Real.pi / p * ((∑ jk ∈ S, (jk.2.val + jk.1.val) : ℕ) : ℂ) := by
            rw [Nat.cast_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun jk _ => ?_)
            push_cast; ring
          rw [h1, hsum_nat]
          have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
          have h2n : ((p - 1 : ℕ) : ℂ) = 2 * (((p - 1) / 2 : ℕ) : ℂ) := by
            have : p - 1 = 2 * ((p - 1) / 2) := by omega
            exact_mod_cast this
          push_cast
          rw [h2n]
          field_simp [hp0]
        rw [hsum_eq, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
      rw [hexp1, mul_one, Finset.prod_const, hcardS]
      -- Real positive part R = (√p)^(-p) * ∏_{jk ∈ S} (2 sin(π(k-j)/p))
      refine ⟨(Real.sqrt p)⁻¹ ^ p * ∏ jk ∈ S, (2 * Real.sin (Real.pi * ((jk.2.val : ℝ) - jk.1.val) / p)), ?_, ?_⟩
      · refine mul_pos (pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp.pos))) p) ?_
        refine Finset.prod_pos (fun jk hjk => ?_)
        have hlt : jk.1.val < jk.2.val := (Finset.mem_filter.mp hjk).2
        have h2lt : jk.2.val < p := jk.2.isLt
        have hpos : 0 < Real.pi * ((jk.2.val : ℝ) - jk.1.val) / p := by
          apply div_pos
          · exact mul_pos Real.pi_pos (sub_pos.mpr (Nat.cast_lt.mpr hlt))
          · exact Nat.cast_pos.mpr hp.pos
        have hlt_pi : Real.pi * ((jk.2.val : ℝ) - jk.1.val) / p < Real.pi := by
          rw [div_lt_iff₀ (Nat.cast_pos.mpr hp.pos)]
          have hdiff : ((jk.2.val : ℝ) - jk.1.val) < p := by
            have : (jk.2.val : ℝ) < p := Nat.cast_lt.mpr h2lt
            have : (0 : ℝ) ≤ jk.1.val := Nat.cast_nonneg _
            linarith
          nlinarith [Real.pi_pos]
        exact mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi hpos hlt_pi)
      · push_cast [s]
        ring
    -- 6. Compare the two values of A.det!
    rcases hdetA_vand with ⟨R, hR_pos, hdetA_R⟩
    have hIpow : Complex.I ^ (p * (p - 1) / 2) = (-1 : ℂ) ^ ((p + 1) / 4) * Complex.I := by
      -- p = 4q + 3 => p*(p-1)/2 = (4q+3)*(2q+1) = 4*(2q^2 + 2q) + (2q + 3)
      -- Wait: (p + 1)/4 = q + 1, so (-1)^(q+1) * I = I^(2q+3) = I^(p*(p-1)/2)!
      let q := (p - 3) / 4
      have hpq : p = 4 * q + 3 := by omega
      have hq1 : (p + 1) / 4 = q + 1 := by omega
      have hexp : p * (p - 1) / 2 = 4 * (2 * q ^ 2 + 2 * q) + 2 * q + 3 := by
        rw [hpq]
        have : (4 * q + 3) * (4 * q + 3 - 1) = 2 * (4 * (2 * q ^ 2 + 2 * q) + 2 * q + 3) := by
          have : 4 * q + 3 - 1 = 4 * q + 2 := by omega
          rw [this]; ring
        omega
      rw [hexp, hq1, pow_add, pow_add, pow_mul, hI4, one_pow, one_mul, pow_mul, Complex.I_sq, hI3]
      rw [pow_succ (-1 : ℂ)]
      ring
    rw [hIpow] at hdetA_R
    rw [hdetA_val] at hdetA_R
    -- (-1)^k * (-I) = R * ((-1)^k * I) with R > 0 => -1 = R, contradiction!
    have hne : (-1 : ℂ) ^ ((p + 1) / 4) * Complex.I ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) Complex.I_ne_zero
    have hR_eq : (R : ℂ) = -1 := by
      have h1 : ((R : ℂ) + 1) * ((-1 : ℂ) ^ ((p + 1) / 4) * Complex.I) = 0 := by
        linear_combination -hdetA_R
      have h2 := (mul_eq_zero.mp h1).resolve_right hne
      linear_combination h2
    have hR_real : R = -1 := by
      have := congrArg Complex.re hR_eq
      simpa using this
    linarith

end BasicZeta


-- ============================================================================
-- MODULE 2A: A0 * B^T Determinant Identities & Integrality Mod p
-- ============================================================================

section Module2A

variable {p : ℕ} [Fact p.Prime]

/-- Any rational number lying in `ℤ[ζ_p] ⊆ ℂ` is an integer. -/
lemma rat_mem_adjoin_zeta_isInt (q : ℚ)
    (hq : (q : ℂ) ∈ Algebra.adjoin ℤ ({zeta p} : Set ℂ)) :
    ∃ z : ℤ, (z : ℚ) = q := by
  have hp : p.Prime := Fact.out
  have hzeta_int : IsIntegral ℤ (zeta p) := by
    refine ⟨Polynomial.X ^ p - 1, Polynomial.monic_X_pow_sub_C 1 hp.ne_zero, ?_⟩
    simp [zeta_pow_p]
  have hle : Algebra.adjoin ℤ ({zeta p} : Set ℂ) ≤ integralClosure ℤ ℂ := by
    rw [Algebra.adjoin_le_iff]
    intro x hx
    simp only [Set.mem_singleton_iff] at hx
    subst hx
    exact hzeta_int
  have hqC_int : IsIntegral ℤ (q : ℂ) := hle hq
  have hq_int : IsIntegral ℤ q := by
    rcases hqC_int with ⟨P, hP_monic, hP_eval⟩
    refine ⟨P, hP_monic, ?_⟩
    have hcomp : Polynomial.eval₂ (algebraMap ℤ ℂ) (q : ℂ) P =
        ((Polynomial.eval₂ (algebraMap ℤ ℚ) q P : ℚ) : ℂ) := by
      have h1 : (algebraMap ℤ ℂ) = (Rat.castHom ℂ).comp (algebraMap ℤ ℚ) := by
        ext; simp
      rw [h1]
      exact (Polynomial.hom_eval₂ P (algebraMap ℤ ℚ) (Rat.castHom ℂ) q).symm
    rw [hcomp] at hP_eval
    exact_mod_cast hP_eval
  rw [IsIntegrallyClosed.isIntegral_iff] at hq_int
  rcases hq_int with ⟨z, hz⟩
  exact ⟨z, by simpa using hz⟩

/-- General row-operation determinant identity: if `X` has all-1s in row 0, and `Y` has row 0 = 1
and row `i ≥ 1` equal to `c * (2 * X i j - 1)`, then `Y.det = (2 * c) ^ n * X.det`. -/
lemma det_row_scale_sub_row0 {n : ℕ} (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (c : ℂ)
    (hX0 : ∀ j, X 0 j = 1)
    (hY0 : ∀ j, Y 0 j = 1)
    (hYi : ∀ i : Fin (n + 1), i ≠ 0 → ∀ j, Y i j = c * (2 * X i j - 1)) :
    Y.det = (2 * c) ^ n * X.det := by
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun i k =>
    if i = 0 then (if k = 0 then 1 else 0)
    else if k = 0 then -1 else if k = i then 2 else 0
  let D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.diagonal fun i =>
    if i = 0 then 1 else c
  have hYeq : Y = D * L * X := by
    ext i j
    rw [Matrix.mul_assoc, Matrix.diagonal_mul]
    simp only [D, L, Matrix.mul_apply, Matrix.of_apply]
    by_cases hi : i = 0
    · subst hi
      rw [if_pos rfl, one_mul, hY0 j]
      rw [Finset.sum_eq_single (0 : Fin (n + 1))]
      · simp [hX0 j]
      · intro k _ hk; simp [if_neg hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hi, hYi i hi j]
      congr 1
      have hsplit : ∑ k : Fin (n + 1), (if k = 0 then (-1 : ℂ) else if k = i then 2 else 0) * X k j =
          (-1) * X 0 j + 2 * X i j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1)))]
        simp only [↓reduceIte]
        congr 1
        rw [Finset.sum_eq_single i]
        · simp [if_neg hi]
        · intro k hk hki
          have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
          simp [if_neg hk0, if_neg hki]
        · intro h; exact absurd (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩) h
      simp only [if_neg hi]
      rw [hsplit, hX0 j]
      ring
  have hLtri : Lᵀ.BlockTriangular id := by
    intro k i hki
    simp only [id_eq] at hki
    simp only [L, Matrix.transpose_apply, Matrix.of_apply]
    have hk0 : k ≠ 0 := by
      intro h; subst h; exact absurd hki (not_lt.mpr (Fin.zero_le i))
    have hki' : k ≠ i := ne_of_gt hki
    split_ifs <;> simp_all
  have hLdet : L.det = 2 ^ n := by
    rw [← Matrix.det_transpose, Matrix.det_of_upperTriangular hLtri]
    simp only [Matrix.transpose_apply]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin (n + 1)))]
    have h0 : L 0 0 = 1 := by simp [L]
    rw [h0, one_mul]
    have hrest : ∀ i ∈ Finset.univ.erase (0 : Fin (n + 1)), L i i = 2 := by
      intro i hi
      have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
      simp [L, hi0]
    rw [Finset.prod_congr rfl hrest, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    simp
  have hDdet : D.det = c ^ n := by
    rw [Matrix.det_diagonal]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin (n + 1)))]
    simp only [↓reduceIte, one_mul]
    have hrest : ∀ i ∈ Finset.univ.erase (0 : Fin (n + 1)), (if i = 0 then (1 : ℂ) else c) = c := by
      intro i hi; exact if_neg (Finset.mem_erase.mp hi).1
    rw [Finset.prod_congr rfl hrest, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    simp
  rw [hYeq, Matrix.det_mul, Matrix.det_mul, hDdet, hLdet]
  ring

/-- The `(n+1) × (n+1)` matrix `A0` with row `0` = `(1, 0, ..., 0)` and row `i ≥ 1` col `k` = `ζ^{i k^2}`. -/
noncomputable def A0_mat (p : ℕ) : Matrix (Fin ((p - 1) / 2 + 1)) (Fin ((p - 1) / 2 + 1)) ℂ :=
  Matrix.of fun i k =>
    if i = 0 then (if k = 0 then 1 else 0)
    else (zeta p) ^ (i.val * k.val ^ 2)

/-- The `(n+1) × (n+1)` matrix `Bp` with entry `(j, k) = ζ^{j k^2}`. -/
noncomputable def Bp_mat (p : ℕ) : Matrix (Fin ((p - 1) / 2 + 1)) (Fin ((p - 1) / 2 + 1)) ℂ :=
  Matrix.of fun j k => (zeta p) ^ (j.val * k.val ^ 2)

/-- The `(n+1) × (n+1)` matrix `Bm` with entry `(j, k) = ζ^{-j k^2}`. -/
noncomputable def Bm_mat (p : ℕ) : Matrix (Fin ((p - 1) / 2 + 1)) (Fin ((p - 1) / 2 + 1)) ℂ :=
  Matrix.of fun j k => (zeta p) ^ (-((j.val * k.val ^ 2 : ℕ) : ℤ))

/-- The perturbed matrix `tildeM_p` agreeing with `M_p` off the diagonal `i = j ≥ 1`, where
its diagonal entry is `(-1/p) * gaussSum p = p / gaussSum p`. -/
noncomputable def tildeM_mat (p : ℕ) [Fact p.Prime] :
    Matrix (Fin ((p - 1) / 2 + 1)) (Fin ((p - 1) / 2 + 1)) ℂ :=
  Matrix.of fun i j =>
    if i = 0 then 1
    else if i = j then (legendreSym p (-1) : ℂ) * gaussSum p
    else (legendreSym p ((i : ℤ) - j) : ℂ)

lemma det_Mplus_factored (hp2 : p ≠ 2) :
    ((OMA.S_mo_310443.Mplus p).det : ℂ) =
      (2 / gaussSum p) ^ ((p - 1) / 2) * (A0_mat p).det * (Bp_mat p).det := by
  have hp : p.Prime := Fact.out
  let X := A0_mat p * (Bp_mat p)ᵀ
  let Y := (OMA.S_mo_310443.Mplus p).map (Int.cast : ℤ → ℂ)
  have hYdet : Y.det = ((OMA.S_mo_310443.Mplus p).det : ℂ) := by
    simpa [Y] using ((Int.castRingHom ℂ).map_det (OMA.S_mo_310443.Mplus p)).symm
  rw [← hYdet]
  have hX0 : ∀ j, X 0 j = 1 := by
    intro j
    simp only [X, A0_mat, Bp_mat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (0 : Fin ((p - 1) / 2 + 1))]
    · simp
    · intro k _ hk; simp [if_neg hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hY0 : ∀ j, Y 0 j = 1 := by
    intro j; simp [Y, OMA.S_mo_310443.Mplus]
  have hYi : ∀ i : Fin ((p - 1) / 2 + 1), i ≠ 0 → ∀ j, Y i j = (gaussSum p)⁻¹ * (2 * X i j - 1) := by
    intro i hi j
    simp only [Y, OMA.S_mo_310443.Mplus, Matrix.map_apply, Matrix.of_apply, if_neg hi]
    have hXij : X i j = ∑ k ∈ Finset.range ((p - 1) / 2 + 1),
        (zeta p) ^ (((i.val : ℤ) + j.val) * (k : ℤ) ^ 2) := by
      simp only [X, A0_mat, Bp_mat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        if_neg hi]
      rw [Fin.sum_univ_eq_sum_range (fun k => zeta p ^ (i.val * k ^ 2) * zeta p ^ (j.val * k ^ 2))]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [← pow_add, ← zpow_natCast]
      congr 1; push_cast; ring
    have hndvd : ¬ ((p : ℤ) ∣ ((i.val : ℤ) + j.val)) := by
      have hi1 : 1 ≤ i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
      have hi2 : i.val ≤ (p - 1) / 2 := Nat.lt_succ_iff.mp i.isLt
      have hj2 : j.val ≤ (p - 1) / 2 := Nat.lt_succ_iff.mp j.isLt
      intro hd
      have hpos : (0 : ℤ) < (i.val : ℤ) + j.val := by omega
      have hle := Int.le_of_dvd hpos hd
      omega
    have hhalf := gaussSum_half_sum hp2 ((i.val : ℤ) + j.val) hndvd
    rw [hXij]
    have h2X : 2 * (∑ k ∈ Finset.range ((p - 1) / 2 + 1),
        (zeta p) ^ (((i.val : ℤ) + j.val) * (k : ℤ) ^ 2)) - 1 =
        (legendreSym p ((i.val : ℤ) + j.val) : ℂ) * gaussSum p := by
      linear_combination hhalf
    rw [h2X]
    have hne := gaussSum_ne_zero hp2
    field_simp [hne]
  have hdet := det_row_scale_sub_row0 X Y (gaussSum p)⁻¹ hX0 hY0 hYi
  rw [hdet]
  simp only [X, Matrix.det_mul, Matrix.det_transpose, div_eq_mul_inv]
  ring

lemma det_tildeM_factored (hp2 : p ≠ 2) :
    (tildeM_mat p).det =
      (2 / gaussSum p) ^ ((p - 1) / 2) * (A0_mat p).det * (Bm_mat p).det := by
  have hp : p.Prime := Fact.out
  let X := A0_mat p * (Bm_mat p)ᵀ
  have hX0 : ∀ j, X 0 j = 1 := by
    intro j
    simp only [X, A0_mat, Bm_mat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (0 : Fin ((p - 1) / 2 + 1))]
    · simp
    · intro k _ hk; simp [if_neg hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hY0 : ∀ j, tildeM_mat p 0 j = 1 := by
    intro j; simp [tildeM_mat]
  have hYi : ∀ i : Fin ((p - 1) / 2 + 1), i ≠ 0 → ∀ j,
      tildeM_mat p i j = (gaussSum p)⁻¹ * (2 * X i j - 1) := by
    intro i hi j
    simp only [tildeM_mat, Matrix.of_apply, if_neg hi]
    have hXij : X i j = ∑ k ∈ Finset.range ((p - 1) / 2 + 1),
        (zeta p) ^ (((i.val : ℤ) - j.val) * (k : ℤ) ^ 2) := by
      simp only [X, A0_mat, Bm_mat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        if_neg hi]
      rw [Fin.sum_univ_eq_sum_range (fun k =>
        zeta p ^ (i.val * k ^ 2) * zeta p ^ (-((j.val * k ^ 2 : ℕ) : ℤ)))]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [← zpow_natCast, ← zpow_add₀ (zeta_ne_zero p)]
      congr 1; push_cast; ring
    rw [hXij]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      simp only [sub_self, zero_mul, _root_.zpow_zero, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one]
      have h2n : 2 * (((p - 1) / 2 + 1 : ℕ) : ℂ) - 1 = (p : ℂ) := by
        have hnat : 2 * ((p - 1) / 2 + 1) = p + 1 := by
          have hodd := hp.eq_two_or_odd.resolve_left hp2
          omega
        have hC : (2 : ℂ) * (((p - 1) / 2 + 1 : ℕ) : ℂ) = (p : ℂ) + 1 := by exact_mod_cast hnat
        linear_combination hC
      rw [h2n]
      have hsq := gaussSum_sq hp2
      have hleg2 : (legendreSym p (-1) : ℂ) ^ 2 = 1 := by
        have h1 : legendreSym p (-1) = 1 ∨ legendreSym p (-1) = -1 := by
          rw [legendreSym.at_neg_one hp2]
          rcases hp.eq_two_or_odd.resolve_left hp2 with hodd
          by_cases h4 : p % 4 = 1
          · left; rw [ZMod.χ₄_nat_one_mod_four h4]
          · right; rw [ZMod.χ₄_nat_three_mod_four (by omega)]
        rcases h1 with h1 | h1 <;> simp [h1]
      have hne := gaussSum_ne_zero hp2
      field_simp [hne]
      linear_combination (legendreSym p (-1) : ℂ) * hsq + (p : ℂ) * hleg2
    · rw [if_neg hij]
      have hndvd : ¬ ((p : ℤ) ∣ ((i.val : ℤ) - j.val)) := by
        have hi2 : i.val ≤ (p - 1) / 2 := Nat.lt_succ_iff.mp i.isLt
        have hj2 : j.val ≤ (p - 1) / 2 := Nat.lt_succ_iff.mp j.isLt
        intro hd
        have hne : (i.val : ℤ) - j.val ≠ 0 := by
          intro h; apply hij; exact Fin.ext (by omega)
        have habs : (0 : ℤ) < |(i.val : ℤ) - j.val| := abs_pos.mpr hne
        have hdabs : (p : ℤ) ∣ |(i.val : ℤ) - j.val| := by
          rcases abs_cases ((i.val : ℤ) - j.val) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
          · exact hd
          · exact dvd_neg.mpr hd
        have hle := Int.le_of_dvd habs hdabs
        have hlt : |(i.val : ℤ) - j.val| < p := by
          rw [abs_lt]; omega
        omega
      have hhalf := gaussSum_half_sum hp2 ((i.val : ℤ) - j.val) hndvd
      have h2X : 2 * (∑ k ∈ Finset.range ((p - 1) / 2 + 1),
          (zeta p) ^ (((i.val : ℤ) - j.val) * (k : ℤ) ^ 2)) - 1 =
          (legendreSym p ((i.val : ℤ) - j.val) : ℂ) * gaussSum p := by
        linear_combination hhalf
      rw [h2X]
      have hne := gaussSum_ne_zero hp2
      field_simp [hne]
  have hdet := det_row_scale_sub_row0 X (tildeM_mat p) (gaussSum p)⁻¹ hX0 hY0 hYi
  rw [hdet]
  simp only [X, Matrix.det_mul, Matrix.det_transpose, div_eq_mul_inv]
  ring

/-- `gaussSum p` lies in `Algebra.adjoin ℤ {zeta p}`. -/
lemma gaussSum_mem_adjoin_zeta : gaussSum p ∈ Algebra.adjoin ℤ ({zeta p} : Set ℂ) := by
  unfold gaussSum
  refine Subalgebra.sum_mem _ (fun a _ => ?_)
  refine Subalgebra.mul_mem _ ?_ ?_
  · exact Subalgebra.intCast_mem _ _
  · exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) a

/-- If `tildeM_mat p` has integer determinant `d_minus`, then `p ∣ d_minus - (M p).det`. -/
lemma det_M_mod_p_of_tildeM (hp2 : p ≠ 2) (d_minus : ℤ)
    (hdet : (tildeM_mat p).det = (d_minus : ℂ)) :
    (p : ℤ) ∣ (d_minus - (OMA.S_mo_310443.M p).det) := by
  have hp : p.Prime := Fact.out
  let R := Algebra.adjoin ℤ ({zeta p} : Set ℂ)
  let τ := gaussSum p
  have hτR : τ ∈ R := gaussSum_mem_adjoin_zeta
  let M0 := (OMA.S_mo_310443.M p).map (Int.cast : ℤ → ℂ)
  have hM0_det : M0.det = ((OMA.S_mo_310443.M p).det : ℂ) := by
    simpa [M0] using ((Int.castRingHom ℂ).map_det (OMA.S_mo_310443.M p)).symm
  -- Every entry of tildeM_mat p - M0 is a multiple of τ in R
  have hentry : ∀ i j, ∃ c ∈ R, tildeM_mat p i j = M0 i j + τ * c := by
    intro i j
    simp only [tildeM_mat, M0, OMA.S_mo_310443.M, Matrix.map_apply, Matrix.of_apply]
    by_cases hi : i = 0
    · subst hi; exact ⟨0, Subalgebra.zero_mem R, by simp⟩
    · rw [if_neg hi, if_neg hi]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl]
        have hzero : legendreSym p ((i : ℤ) - i) = 0 := by simp
        rw [hzero, Int.cast_zero]
        exact ⟨(legendreSym p (-1) : ℂ), Subalgebra.intCast_mem R _, by ring⟩
      · rw [if_neg hij]
        exact ⟨0, Subalgebra.zero_mem R, by simp⟩
  -- For any finite product of `(a_i + τ * c_i)` with `a_i, c_i ∈ R`, the difference from `∏ a_i` is in `τ * R`.
  have hprod_diff : ∀ (s : Finset (Fin ((p - 1) / 2 + 1)))
      (a b : Fin ((p - 1) / 2 + 1) → ℂ),
      (∀ i ∈ s, a i ∈ R) →
      (∀ i ∈ s, ∃ c ∈ R, b i = a i + τ * c) →
      ∃ y ∈ R, (∏ i ∈ s, b i) - (∏ i ∈ s, a i) = τ * y := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      intro a b _ _
      exact ⟨0, Subalgebra.zero_mem R, by simp⟩
    | cons x s hx ih =>
      intro a b ha hb
      have ha_s : ∀ i ∈ s, a i ∈ R := fun i hi => ha i (Finset.mem_cons_of_mem hi)
      have hb_s : ∀ i ∈ s, ∃ c ∈ R, b i = a i + τ * c := fun i hi => hb i (Finset.mem_cons_of_mem hi)
      rcases ih a b ha_s hb_s with ⟨ys, hysR, hys⟩
      rcases hb x (Finset.mem_cons_self x s) with ⟨cx, hcxR, hbx⟩
      have haxR : a x ∈ R := ha x (Finset.mem_cons_self x s)
      have hpsR : (∏ i ∈ s, a i) ∈ R := Subalgebra.prod_mem R ha_s
      have hbxR : b x ∈ R := by
        rw [hbx]
        exact Subalgebra.add_mem R haxR (Subalgebra.mul_mem R hτR hcxR)
      refine ⟨b x * ys + cx * (∏ i ∈ s, a i),
        Subalgebra.add_mem R (Subalgebra.mul_mem R hbxR hysR) (Subalgebra.mul_mem R hcxR hpsR), ?_⟩
      rw [Finset.prod_cons, Finset.prod_cons]
      have h1 : b x * ∏ i ∈ s, b i - a x * ∏ i ∈ s, a i =
          b x * (∏ i ∈ s, b i - ∏ i ∈ s, a i) + (b x - a x) * ∏ i ∈ s, a i := by ring
      rw [h1, hys, hbx]
      ring
  -- Apply Leibniz formula to get det(tildeM) - det(M0) = τ * y for some y ∈ R
  have hdet_diff : ∃ y ∈ R, (tildeM_mat p).det - M0.det = τ * y := by
    rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
    have hterm : ∀ σ : Equiv.Perm (Fin ((p - 1) / 2 + 1)),
        ∃ y ∈ R, (Equiv.Perm.sign σ : ℤ) • ∏ i, tildeM_mat p (σ i) i -
          (Equiv.Perm.sign σ : ℤ) • ∏ i, M0 (σ i) i = τ * y := by
      intro σ
      rcases hprod_diff Finset.univ (fun i => M0 (σ i) i) (fun i => tildeM_mat p (σ i) i)
        (fun i _ => by simp only [M0, Matrix.map_apply]; exact Subalgebra.intCast_mem R _)
        (fun i _ => hentry (σ i) i) with ⟨yσ, hyσR, hyσ⟩
      refine ⟨(Equiv.Perm.sign σ : ℂ) * yσ,
        Subalgebra.mul_mem R (Subalgebra.intCast_mem R _) hyσR, ?_⟩
      simp only [zsmul_eq_mul, ← mul_sub, hyσ]
      ring
    choose y hyR hy using hterm
    refine ⟨∑ σ, y σ, Subalgebra.sum_mem R (fun σ _ => hyR σ), ?_⟩
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun σ _ => hy σ)
  rcases hdet_diff with ⟨y, hyR, hy⟩
  rw [hdet, hM0_det] at hy
  -- Square both sides: ((d_minus - M.det)^2 : ℚ) / p ∈ R
  let D : ℤ := d_minus - (OMA.S_mo_310443.M p).det
  have hD : (D : ℂ) = τ * y := by
    dsimp [D]; rw [Int.cast_sub]; exact hy
  have hDsq : ((D : ℂ) ^ 2) = (legendreSym p (-1) : ℂ) * (p : ℂ) * y ^ 2 := by
    calc (D : ℂ) ^ 2 = (τ * y) ^ 2 := by rw [hD]
      _ = τ ^ 2 * y ^ 2 := by ring
      _ = (legendreSym p (-1) : ℂ) * (p : ℂ) * y ^ 2 := by rw [gaussSum_sq hp2]
  have hq_mem : ((((D ^ 2 : ℤ) : ℚ) / (p : ℚ) : ℚ) : ℂ) ∈ R := by
    have hval : ((((D ^ 2 : ℤ) : ℚ) / (p : ℚ) : ℚ) : ℂ) =
        (legendreSym p (-1) : ℂ) * y ^ 2 := by
      push_cast
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      field_simp [hp0]
      linear_combination hDsq
    rw [hval]
    exact Subalgebra.mul_mem R (Subalgebra.intCast_mem R _) (Subalgebra.pow_mem R hyR 2)
  rcases rat_mem_adjoin_zeta_isInt (((D ^ 2 : ℤ) : ℚ) / (p : ℚ)) hq_mem with ⟨z, hz⟩
  have hdvd_sq : (p : ℤ) ∣ D ^ 2 := by
    refine ⟨z, ?_⟩
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hq : ((D ^ 2 : ℤ) : ℚ) = (p : ℚ) * (z : ℚ) := by
      have := (div_eq_iff hp0).mp hz.symm
      linarith
    exact_mod_cast hq
  have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  exact hp_int.dvd_of_dvd_pow hdvd_sq

end Module2A

-- ============================================================================
-- MODULE 2B: Vandermonde Factorization & Jacobsthal Evaluation of f1 and |V|^2
-- ============================================================================

section Module2B

variable {p : ℕ} [Fact p.Prime]

/-- The `n = (p - 1)/2` quadratic-residue powers `η_k = ζ^{(k+1)^2}` for `k : Fin ((p - 1) / 2)`. -/
noncomputable def eta (p : ℕ) (k : Fin ((p - 1) / 2)) : ℂ :=
  (zeta p) ^ ((k.val + 1) ^ 2)

/-- `f1 p = ∏_{k=1}^{(p-1)/2} (1 - ζ^{k^2})`. -/
noncomputable def f1 (p : ℕ) : ℂ :=
  ∏ k : Fin ((p - 1) / 2), (1 - eta p k)

/-- `Veta p = ∏_{1 ≤ j < k ≤ (p-1)/2} (ζ^{k^2} - ζ^{j^2})`. -/
noncomputable def Veta (p : ℕ) : ℂ :=
  ∏ j : Fin ((p - 1) / 2), ∏ k ∈ Finset.Ioi j, (eta p k - eta p j)

/-- For prime `p > 3`, `p ∣ ∑_{k=1}^{(p-1)/2} k^2`, so `∏_{k=1}^{(p-1)/2} ζ^{k^2} = 1`. -/
lemma prod_eta_eq_one (hp3 : 3 < p) :
    ∏ k : Fin ((p - 1) / 2), eta p k = 1 := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  let n := (p - 1) / 2
  have h2n : 2 * n + 1 = p := by omega
  have hprod : ∏ k : Fin n, eta p k = (zeta p) ^ (∑ k : Fin n, (k.val + 1) ^ 2) := by
    simp only [eta, Finset.prod_pow_eq_pow_sum]
  rw [hprod]
  -- 6 * ∑_{k=1}^n k^2 = n * (n + 1) * (2 * n + 1) = n * (n + 1) * p
  have hsum_sq : ∀ m : ℕ, 6 * (∑ k ∈ Finset.range m, (k + 1) ^ 2) = m * (m + 1) * (2 * m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have h6 : 6 * (∑ k : Fin n, (k.val + 1) ^ 2) = n * (n + 1) * p := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (k + 1) ^ 2), hsum_sq n, h2n]
  have hdvd : p ∣ ∑ k : Fin n, (k.val + 1) ^ 2 := by
    have hd6 : p ∣ 6 * (∑ k : Fin n, (k.val + 1) ^ 2) := ⟨n * (n + 1), by rw [h6]; ring⟩
    refine (hp.dvd_mul.mp hd6).resolve_left ?_
    intro h6p
    have hle := Nat.le_of_dvd (by norm_num) h6p
    have hcases : p = 4 ∨ p = 5 ∨ p = 6 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact absurd hp (by norm_num)
    · norm_num at h6p
    · exact absurd hp (by norm_num)
  rcases hdvd with ⟨q, hq⟩
  rw [hq, pow_mul, zeta_pow_p, one_pow]

/-- `(A0_mat p).det = Veta p` for prime `p > 3`. -/
lemma det_A0_eq (hp3 : 3 < p) : (A0_mat p).det = Veta p := by
  let n := (p - 1) / 2
  -- Expand along row 0 (where only column 0 is nonzero, equal to 1)
  rw [Matrix.det_succ_row_zero]
  rw [Finset.sum_eq_single (0 : Fin (n + 1))]
  · simp only [Fin.val_zero, pow_zero, one_mul]
    have h00 : A0_mat p 0 0 = 1 := by simp [A0_mat]
    rw [h00, one_mul]
    -- Submatrix is (i, k) ↦ (eta p k) ^ (i.val + 1) = eta p k * (eta p k) ^ i.val
    let S := (A0_mat p).submatrix Fin.succ Fin.succ
    have hS : S = (Matrix.vandermonde (eta p))ᵀ * Matrix.diagonal (eta p) := by
      ext i k
      simp only [S, A0_mat, eta, Matrix.submatrix_apply, Matrix.of_apply,
        Fin.succ_ne_zero, ↓reduceIte, Matrix.mul_diagonal, Matrix.transpose_apply,
        Matrix.vandermonde_apply, Fin.val_succ]
      rw [← pow_succ, ← pow_mul, mul_comm]
    change S.det = Veta p
    rw [hS, Matrix.det_mul, Matrix.det_transpose, Matrix.det_vandermonde,
      Matrix.det_diagonal, prod_eta_eq_one hp3, mul_one]
    rfl
  · intro k _ hk
    have h0k : A0_mat p 0 k = 0 := by simp [A0_mat, hk]
    rw [h0k, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `(Bp_mat p).det = (-1) ^ ((p - 1) / 2) * f1 p * Veta p`. -/
lemma det_Bp_eq : (Bp_mat p).det = (-1 : ℂ) ^ ((p - 1) / 2) * f1 p * Veta p := by
  let n := (p - 1) / 2
  let v : Fin (n + 1) → ℂ := fun k => (zeta p) ^ (k.val ^ 2)
  have hBp : Bp_mat p = (Matrix.vandermonde v)ᵀ := by
    ext j k
    simp only [Bp_mat, v, Matrix.transpose_apply, Matrix.vandermonde_apply, Matrix.of_apply,
      ← pow_mul, mul_comm]
  rw [hBp, Matrix.det_transpose, Matrix.det_vandermonde]
  rw [Fin.prod_univ_succ]
  -- First factor: ∏ k ∈ Ioi 0, (v k - v 0) = (-1)^n * f1 p
  have hfirst : (∏ k ∈ Finset.Ioi (0 : Fin (n + 1)), (v k - v 0)) =
      (-1 : ℂ) ^ n * f1 p := by
    have hbij : (∏ k ∈ Finset.Ioi (0 : Fin (n + 1)), (v k - v 0)) =
        ∏ k : Fin n, (eta p k - 1) := by
      refine Finset.prod_bij (fun k _ => k.pred (by
        intro h; subst h; simp at *)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb h
        have ha0 : a ≠ 0 := ne_of_gt (Finset.mem_Ioi.mp ha)
        have hb0 : b ≠ 0 := ne_of_gt (Finset.mem_Ioi.mp hb)
        rw [← Fin.succ_pred a ha0, ← Fin.succ_pred b hb0, h]
      · intro k _
        exact ⟨k.succ, Finset.mem_Ioi.mpr (Fin.succ_pos k), Fin.pred_succ k⟩
      · intro k hk
        have hk0 : k ≠ 0 := ne_of_gt (Finset.mem_Ioi.mp hk)
        simp only [v, eta, Fin.val_zero, zero_pow two_ne_zero, pow_zero]
        have hv : (k.pred hk0).val + 1 = k.val := by
          have := Fin.val_succ (k.pred hk0)
          rw [Fin.succ_pred k hk0] at this
          exact this.symm
        rw [hv]
    rw [hbij]
    have hneg : ∀ k : Fin n, eta p k - 1 = (-1 : ℂ) * (1 - eta p k) := fun k => by ring
    simp_rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rfl
  -- Second factor: ∏ j : Fin n, ∏ k ∈ Ioi j.succ, (v k - v j.succ) = Veta p
  have hsecond : (∏ j : Fin n, ∏ k ∈ Finset.Ioi j.succ, (v k - v j.succ)) = Veta p := by
    refine Finset.prod_congr rfl (fun j _ => ?_)
    refine Finset.prod_bij (fun k hk => k.pred (by
      intro h; subst h; have := Finset.mem_Ioi.mp hk; exact absurd this (not_lt.mpr (Fin.zero_le _))))
      ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Ioi] at hk ⊢
      have hk0 : k ≠ 0 := ne_of_gt (lt_trans (Fin.succ_pos j) hk)
      have hsucc : j.succ < (k.pred hk0).succ := by rwa [Fin.succ_pred]
      exact Fin.succ_lt_succ_iff.mp hsucc
    · intro a ha b hb h
      have ha0 : a ≠ 0 := ne_of_gt (lt_trans (Fin.succ_pos j) (Finset.mem_Ioi.mp ha))
      have hb0 : b ≠ 0 := ne_of_gt (lt_trans (Fin.succ_pos j) (Finset.mem_Ioi.mp hb))
      rw [← Fin.succ_pred a ha0, ← Fin.succ_pred b hb0, h]
    · intro k hk
      rw [Finset.mem_Ioi] at hk
      exact ⟨k.succ, Finset.mem_Ioi.mpr (Fin.succ_lt_succ_iff.mpr hk), Fin.pred_succ k⟩
    · intro k hk
      have hk0 : k ≠ 0 := ne_of_gt (lt_trans (Fin.succ_pos j) (Finset.mem_Ioi.mp hk))
      simp only [v, eta, Fin.val_succ]
      have hv : (k.pred hk0).val + 1 = k.val := by
        have := Fin.val_succ (k.pred hk0)
        rw [Fin.succ_pred k hk0] at this
        exact this.symm
      rw [hv]
  rw [hfirst, hsecond, mul_assoc]

/-- `conj (zeta p) = (zeta p)⁻¹`. -/
lemma conj_zeta : starRingEnd ℂ (zeta p) = (zeta p)⁻¹ := by
  unfold zeta
  rw [← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp [Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

/-- `(Bm_mat p).det = (-1) ^ ((p - 1) / 2) * conj (f1 p) * conj (Veta p)`. -/
lemma det_Bm_eq :
    (Bm_mat p).det = (-1 : ℂ) ^ ((p - 1) / 2) * starRingEnd ℂ (f1 p) * starRingEnd ℂ (Veta p) := by
  have hBm : Bm_mat p = (Bp_mat p).map (starRingEnd ℂ) := by
    ext j k
    simp only [Bm_mat, Bp_mat, Matrix.map_apply, Matrix.of_apply, map_pow, conj_zeta,
      _root_.zpow_neg, zpow_natCast, inv_pow]
  have hdet_conj : ((Bp_mat p).map (starRingEnd ℂ)).det = starRingEnd ℂ (Bp_mat p).det :=
    ((starRingEnd ℂ).map_det (Bp_mat p)).symm
  rw [hBm, hdet_conj, det_Bp_eq]
  simp only [map_mul, map_pow, map_neg, map_one]

/-- `conj (Veta p) = (-1)^(n*(n-1)/2) * Veta p` for prime `p > 3`. -/
lemma conj_Veta (hp3 : 3 < p) :
    starRingEnd ℂ (Veta p) =
      (-1 : ℂ) ^ (((p - 1) / 2) * ((p - 1) / 2 - 1) / 2) * Veta p := by
  let n := (p - 1) / 2
  have heta_conj : ∀ k : Fin n, starRingEnd ℂ (eta p k) = (eta p k)⁻¹ := by
    intro k; simp only [eta, map_pow, conj_zeta, inv_pow]
  have heta_ne : ∀ k : Fin n, eta p k ≠ 0 := fun k => pow_ne_zero _ (zeta_ne_zero p)
  have hfactor : ∀ j k : Fin n,
      starRingEnd ℂ (eta p k - eta p j) =
        (-1 : ℂ) * ((eta p k)⁻¹ * (eta p j)⁻¹) * (eta p k - eta p j) := by
    intro j k
    rw [map_sub, heta_conj, heta_conj]
    field_simp [heta_ne k, heta_ne j]
    ring
  unfold Veta
  simp only [map_prod, hfactor]
  simp_rw [Finset.prod_mul_distrib]
  -- Count pairs (j < k) = n * (n - 1) / 2
  have hneg_prod : (∏ j : Fin n, ∏ _k ∈ Finset.Ioi j, (-1 : ℂ)) =
      (-1 : ℂ) ^ (n * (n - 1) / 2) := by
    simp only [Finset.prod_const]
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    have hcard : ∀ j : Fin n, (Finset.Ioi j).card = n - 1 - j.val := by
      intro j
      have hbij : (Finset.Ioi j).card = (Finset.Ioo j.val n).card := by
        refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
        · intro k hk; exact Finset.mem_Ioo.mpr ⟨Fin.lt_def.mp (Finset.mem_Ioi.mp hk), k.isLt⟩
        · intro a _ b _ h; exact Fin.ext h
        · intro m hm
          rw [Finset.mem_Ioo] at hm
          exact ⟨⟨m, hm.2⟩, Finset.mem_Ioi.mpr hm.1, rfl⟩
      rw [hbij, Nat.card_Ioo]; omega
    simp_rw [hcard]
    rw [Fin.sum_univ_eq_sum_range (fun j => n - 1 - j)]
    have hrev : ∑ j ∈ Finset.range n, (n - 1 - j) = ∑ j ∈ Finset.range n, j := by
      refine Finset.sum_bij (fun j _ => n - 1 - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
      · intro a ha b hb h; rw [Finset.mem_range] at ha hb; omega
      · intro y hy; rw [Finset.mem_range] at hy
        exact ⟨n - 1 - y, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j _; rfl
    rw [hrev, Finset.sum_range_id]
  -- Product of (eta k)⁻¹ * (eta j)⁻¹ over j < k equals (∏ eta) ^ (-(n-1)) = 1
  have hinv_prod : (∏ j : Fin n, ∏ k ∈ Finset.Ioi j, ((eta p k)⁻¹ * (eta p j)⁻¹)) = 1 := by
    have hsq : (∏ j : Fin n, ∏ k ∈ Finset.Ioi j, ((eta p k)⁻¹ * (eta p j)⁻¹)) =
        ((∏ k : Fin n, eta p k)⁻¹) ^ (n - 1) := by
      have hcount : (∏ j : Fin n, ∏ k ∈ Finset.Ioi j, ((eta p k)⁻¹ * (eta p j)⁻¹)) =
          ∏ m : Fin n, ((eta p m)⁻¹) ^ (n - 1) := by
        have h1 : (∏ j : Fin n, ∏ k ∈ Finset.Ioi j, (eta p k)⁻¹) =
            ∏ m : Fin n, ((eta p m)⁻¹) ^ m.val := by
          have hswap : (∏ j : Fin n, ∏ k ∈ Finset.Ioi j, (eta p k)⁻¹) =
              ∏ m : Fin n, ∏ _j ∈ Finset.Iio m, (eta p m)⁻¹ := by
            have hL : ∀ j : Fin n, (∏ k ∈ Finset.Ioi j, (eta p k)⁻¹) =
                ∏ k : Fin n, if j < k then (eta p k)⁻¹ else 1 := fun j => by
              rw [← Finset.prod_filter]; congr 1; ext k; simp
            have hR : ∀ m : Fin n, (∏ _j ∈ Finset.Iio m, (eta p m)⁻¹) =
                ∏ j : Fin n, if j < m then (eta p m)⁻¹ else 1 := fun m => by
              rw [← Finset.prod_filter]; congr 1; ext j; simp
            simp_rw [hL, hR]
            exact Finset.prod_comm
          rw [hswap]
          refine Finset.prod_congr rfl (fun m _ => ?_)
          rw [Finset.prod_const]
          congr 1
          have hbij : (Finset.Iio m).card = (Finset.range m.val).card := by
            refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
            · intro j hj; exact Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_Iio.mp hj))
            · intro a _ b _ h; exact Fin.ext h
            · intro r hr
              rw [Finset.mem_range] at hr
              exact ⟨⟨r, lt_trans hr m.isLt⟩, Finset.mem_Iio.mpr hr, rfl⟩
          rw [hbij, Finset.card_range]
        have h2 : (∏ j : Fin n, ∏ _k ∈ Finset.Ioi j, (eta p j)⁻¹) =
            ∏ m : Fin n, ((eta p m)⁻¹) ^ (n - 1 - m.val) := by
          refine Finset.prod_congr rfl (fun m _ => ?_)
          rw [Finset.prod_const]
          congr 1
          have hbij : (Finset.Ioi m).card = (Finset.Ioo m.val n).card := by
            refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
            · intro k hk; exact Finset.mem_Ioo.mpr ⟨Fin.lt_def.mp (Finset.mem_Ioi.mp hk), k.isLt⟩
            · intro a _ b _ h; exact Fin.ext h
            · intro r hr
              rw [Finset.mem_Ioo] at hr
              exact ⟨⟨r, hr.2⟩, Finset.mem_Ioi.mpr hr.1, rfl⟩
          rw [hbij, Nat.card_Ioo]; omega
        simp_rw [Finset.prod_mul_distrib]
        rw [h1, h2, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl (fun m _ => ?_)
        rw [← pow_add]
        congr 1
        have := m.isLt
        omega
      rw [hcount, Finset.prod_pow, Finset.prod_inv_distrib]
    rw [hsq, prod_eta_eq_one hp3, inv_one, one_pow]
  have hpair : (∏ x : Fin n, ∏ y ∈ Finset.Ioi x, (eta p y)⁻¹) * (∏ x : Fin n, ∏ y ∈ Finset.Ioi x, (eta p x)⁻¹) = 1 := by
    rw [← Finset.prod_mul_distrib]
    simp_rw [← Finset.prod_mul_distrib]
    exact hinv_prod
  rw [hneg_prod, hpair, mul_one]

/-- The set of quadratic residues in `ZMod p`. -/
def QRset (p : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  Finset.univ.filter (fun x : ZMod p => quadraticChar (ZMod p) x = 1)

/-- The map `k ↦ ((k.val + 1)^2 : ZMod p)` is a bijection from `Fin ((p-1)/2)` to `QRset p`. -/
lemma eta_bij_QRset (hp2 : p ≠ 2) :
    ∀ x : ZMod p, x ∈ QRset p ↔ ∃! k : Fin ((p - 1) / 2), (((k.val + 1) ^ 2 : ℕ) : ZMod p) = x := by
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  intro x
  constructor
  · intro hx
    rw [QRset, Finset.mem_filter] at hx
    have hx0 : x ≠ 0 := by
      intro h; subst h; simp at hx
    have hsq : IsSquare x := by
      rcases (quadraticChar_one_iff_isSquare hx0).mp hx.2 with h
      exact h
    rcases hsq with ⟨y, hy⟩
    have hy0 : y ≠ 0 := by intro h; subst h; simp at hy; exact hx0 hy
    have hylt : y.val < p := ZMod.val_lt y
    have hypos : 0 < y.val := Nat.pos_of_ne_zero (fun h => hy0 ((ZMod.val_eq_zero y).mp h))
    -- Pick representative r ∈ {1, ..., (p-1)/2} from {y.val, p - y.val}
    let r := if y.val ≤ (p - 1) / 2 then y.val else p - y.val
    have hr1 : 1 ≤ r := by dsimp [r]; split_ifs <;> omega
    have hr2 : r ≤ (p - 1) / 2 := by dsimp [r]; split_ifs <;> omega
    let k0 : Fin ((p - 1) / 2) := ⟨r - 1, by omega⟩
    have hk0 : (((k0.val + 1) ^ 2 : ℕ) : ZMod p) = x := by
      have hval : k0.val + 1 = r := by dsimp [k0]; omega
      rw [hval, hy, ← sq]
      dsimp [r]
      split_ifs with h
      · simp
      · have : ((p - y.val : ℕ) : ZMod p) = -y := by
          rw [Nat.cast_sub hylt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
        rw [Nat.cast_pow, this, neg_sq]
    refine ⟨k0, hk0, ?_⟩
    intro k hk
    have hsq_eq : (((k.val + 1 : ℕ) : ZMod p)) ^ 2 = (((k0.val + 1 : ℕ) : ZMod p)) ^ 2 := by
      rw [← Nat.cast_pow, ← Nat.cast_pow, hk, hk0]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with h1 | h2
    · have hlt1 : k.val + 1 < p := by have := k.isLt; omega
      have hlt2 : k0.val + 1 < p := by have := k0.isLt; omega
      have hv := congrArg ZMod.val h1
      rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
      exact Fin.ext (by omega)
    · have hsum0 : (((k.val + 1) + (k0.val + 1) : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_add]; exact add_eq_zero_iff_eq_neg.mpr h2
      have hlt : (k.val + 1) + (k0.val + 1) < p := by
        have := k.isLt; have := k0.isLt; omega
      have hv := congrArg ZMod.val hsum0
      rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
      omega
  · rintro ⟨k, rfl, -⟩
    rw [QRset, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hlt : k.val + 1 < p := by have := k.isLt; omega
    have hne : ((k.val + 1 : ℕ) : ZMod p) ≠ 0 := by
      intro h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
      omega
    rw [Nat.cast_pow, map_pow]
    exact quadraticChar_sq_one hne

/-- `f1 p = ∏ r ∈ QRset p, (1 - zetaZ p r)`. -/
lemma f1_eq_prod_QRset (hp2 : p ≠ 2) :
    f1 p = ∏ r ∈ QRset p, (1 - zetaZ p r) := by
  unfold f1
  refine Finset.prod_bij (fun k _ => (((k.val + 1) ^ 2 : ℕ) : ZMod p)) ?_ ?_ ?_ ?_
  · intro k _
    exact (eta_bij_QRset hp2 _).mpr ⟨k, rfl, fun k' hk' => by
      have hlt1 : k'.val + 1 < p := by have := k'.isLt; omega
      have hlt2 : k.val + 1 < p := by have := k.isLt; omega
      have hsq : (((k'.val + 1 : ℕ) : ZMod p)) ^ 2 = (((k.val + 1 : ℕ) : ZMod p)) ^ 2 := by
        rw [← Nat.cast_pow, ← Nat.cast_pow, hk']
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h2
      · have hv := congrArg ZMod.val h1
        rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
        exact Fin.ext (by omega)
      · have hsum0 : (((k'.val + 1) + (k.val + 1) : ℕ) : ZMod p) = 0 := by
          rw [Nat.cast_add]; exact add_eq_zero_iff_eq_neg.mpr h2
        have hlt : (k'.val + 1) + (k.val + 1) < p := by
          have := k'.isLt; have := k.isLt; omega
        have hv := congrArg ZMod.val hsum0
        rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
        omega⟩
  · intro a _ b _ h
    have huniq := (eta_bij_QRset hp2 (((b.val + 1) ^ 2 : ℕ) : ZMod p)).mp (by
      exact (eta_bij_QRset hp2 _).mpr ⟨b, rfl, fun c hc => by
        have := (eta_bij_QRset hp2 (((b.val + 1) ^ 2 : ℕ) : ZMod p))
        have hlt1 : c.val + 1 < p := by have := c.isLt; omega
        have hlt2 : b.val + 1 < p := by have := b.isLt; omega
        have hsq : (((c.val + 1 : ℕ) : ZMod p)) ^ 2 = (((b.val + 1 : ℕ) : ZMod p)) ^ 2 := by
          rw [← Nat.cast_pow, ← Nat.cast_pow, hc]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h2
        · have hv := congrArg ZMod.val h1
          rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
          exact Fin.ext (by omega)
        · have hsum0 : (((c.val + 1) + (b.val + 1) : ℕ) : ZMod p) = 0 := by
            rw [Nat.cast_add]; exact add_eq_zero_iff_eq_neg.mpr h2
          have hlt : (c.val + 1) + (b.val + 1) < p := by
            have := c.isLt; have := b.isLt; omega
          have hv := congrArg ZMod.val hsum0
          rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
          omega⟩)
    rcases huniq with ⟨k0, -, hk0⟩
    rw [hk0 a h, hk0 b rfl]
  · intro r hr
    rcases (eta_bij_QRset hp2 r).mp hr with ⟨k, hk, -⟩
    exact ⟨k, Finset.mem_univ k, hk⟩
  · intro k _
    congr 1
    unfold eta zetaZ
    rw [← zpow_natCast]
    apply zeta_zpow_mod
    have := ZMod.natCast_zmod_val (((k.val + 1) ^ 2 : ℕ) : ZMod p)
    have hmod : (((((k.val + 1) ^ 2 : ℕ) : ZMod p).val : ℕ) : ℤ) ≡ ((k.val + 1) ^ 2 : ℕ) [ZMOD p] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      simpa using this
    exact hmod.symm

/-- `Veta p * conj (Veta p) = ∏_{r ∈ QRset p} ∏_{s ∈ QRset p, s ≠ r} (1 - zetaZ p (r - s))`. -/
lemma normSq_Veta_eq_prod_QR_diff (hp2 : p ≠ 2) :
    Veta p * starRingEnd ℂ (Veta p) =
      ∏ r ∈ QRset p, ∏ s ∈ (QRset p).erase r, (1 - zetaZ p (r - s)) := by
  let n := (p - 1) / 2
  have heta_conj : ∀ k : Fin n, starRingEnd ℂ (eta p k) = (eta p k)⁻¹ := by
    intro k; simp only [eta, map_pow, conj_zeta, inv_pow]
  have heta_ne : ∀ k : Fin n, eta p k ≠ 0 := fun k => pow_ne_zero _ (zeta_ne_zero p)
  -- First express Veta * conj(Veta) = ∏_{j ≠ k} (1 - eta k / eta j)
  have h1 : Veta p * starRingEnd ℂ (Veta p) =
      ∏ j : Fin n, ∏ k ∈ Finset.univ.erase j, (1 - eta p j * (eta p k)⁻¹) := by
    unfold Veta
    rw [map_prod, ← Finset.prod_mul_distrib]
    have hinner : ∀ j : Fin ((p - 1) / 2),
        (∏ k ∈ Finset.Ioi j, (eta p k - eta p j)) *
          starRingEnd ℂ (∏ k ∈ Finset.Ioi j, (eta p k - eta p j)) =
        ∏ k ∈ Finset.Ioi j, ((1 - eta p j * (eta p k)⁻¹) * (1 - eta p k * (eta p j)⁻¹)) := by
      intro j
      rw [map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun k _ => ?_)
      rw [map_sub, heta_conj, heta_conj]
      field_simp [heta_ne k, heta_ne j]
    simp_rw [hinner]
    have hsplit : ∀ j : Fin ((p - 1) / 2), ∏ k ∈ Finset.Ioi j, ((1 - eta p j * (eta p k)⁻¹) * (1 - eta p k * (eta p j)⁻¹)) = (∏ k ∈ Finset.Ioi j, (1 - eta p j * (eta p k)⁻¹)) * (∏ k ∈ Finset.Ioi j, (1 - eta p k * (eta p j)⁻¹)) := fun j => Finset.prod_mul_distrib
    simp_rw [hsplit]
    rw [Finset.prod_mul_distrib]
    -- ∏ j, ∏ k > j, (1 - η_j / η_k) * ∏ j, ∏ k > j, (1 - η_k / η_j) = ∏ j, ∏ k ≠ j, (1 - η_j / η_k)
    have hswap : (∏ j : Fin ((p - 1) / 2), ∏ k ∈ Finset.Ioi j, (1 - eta p k * (eta p j)⁻¹)) =
        ∏ j : Fin ((p - 1) / 2), ∏ k ∈ Finset.Iio j, (1 - eta p j * (eta p k)⁻¹) := by
      have hL : ∀ j : Fin ((p - 1) / 2), (∏ k ∈ Finset.Ioi j, (1 - eta p k * (eta p j)⁻¹)) =
          ∏ k : Fin ((p - 1) / 2), if j < k then (1 - eta p k * (eta p j)⁻¹) else 1 := fun j => by
        rw [← Finset.prod_filter]; congr 1; ext k; simp
      have hR : ∀ k : Fin ((p - 1) / 2), (∏ j ∈ Finset.Iio k, (1 - eta p k * (eta p j)⁻¹)) =
          ∏ j : Fin ((p - 1) / 2), if j < k then (1 - eta p k * (eta p j)⁻¹) else 1 := fun k => by
        rw [← Finset.prod_filter]; congr 1; ext j; simp
      simp_rw [hL, hR]
      exact Finset.prod_comm
    rw [hswap, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    have hunion : Finset.Ioi j ∪ Finset.Iio j = Finset.univ.erase j := by
      ext k; simp only [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio, Finset.mem_erase, Finset.mem_univ, and_true]; exact (or_comm.trans ne_iff_lt_or_gt.symm)
    have hdisj : Disjoint (Finset.Ioi j) (Finset.Iio j) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      exact absurd (Finset.mem_Ioi.mp h1) (not_lt.mpr (Finset.mem_Iio.mp h2).le)
    rw [← Finset.prod_union hdisj, hunion]
  rw [h1]
  -- Now transport via the bijection φ : Fin n → QRset p
  let φ : Fin n → ZMod p := fun k => (((k.val + 1) ^ 2 : ℕ) : ZMod p)
  have hφ_mem : ∀ k : Fin n, φ k ∈ QRset p := fun k => by
    have hbij := (eta_bij_QRset hp2 (φ k)).mpr
    apply hbij
    refine ⟨k, rfl, fun k' hk' => ?_⟩
    have hlt1 : k'.val + 1 < p := by have := k'.isLt; omega
    have hlt2 : k.val + 1 < p := by have := k.isLt; omega
    have hsq : (((k'.val + 1 : ℕ) : ZMod p)) ^ 2 = (((k.val + 1 : ℕ) : ZMod p)) ^ 2 := by
      rw [← Nat.cast_pow, ← Nat.cast_pow, hk']
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h2
    · have hv := congrArg ZMod.val h1
      rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
      exact Fin.ext (by omega)
    · have hsum0 : (((k'.val + 1) + (k.val + 1) : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_add]; exact add_eq_zero_iff_eq_neg.mpr h2
      have hlt : (k'.val + 1) + (k.val + 1) < p := by
        have := k'.isLt; have := k.isLt; omega
      have hv := congrArg ZMod.val hsum0
      rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
      omega
  have hφ_inj : Function.Injective φ := by
    intro a b h
    rcases (eta_bij_QRset hp2 (φ b)).mp (hφ_mem b) with ⟨k0, -, hk0⟩
    rw [hk0 a h, hk0 b rfl]
  have hφ_surj : ∀ r ∈ QRset p, ∃ k : Fin n, φ k = r := by
    intro r hr
    rcases (eta_bij_QRset hp2 r).mp hr with ⟨k, hk, -⟩
    exact ⟨k, hk⟩
  refine Finset.prod_bij (fun j _ => φ j) (fun j _ => hφ_mem j)
    (fun a _ b _ h => hφ_inj h) (fun r hr => let ⟨k, hk⟩ := hφ_surj r hr; ⟨k, Finset.mem_univ k, hk⟩) ?_
  intro j _
  refine Finset.prod_bij (fun k _ => φ k) ?_ ?_ ?_ ?_
  · intro k hk
    exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hk).1 (hφ_inj h), hφ_mem k⟩
  · intro a _ b _ h; exact hφ_inj h
  · intro s hs
    rcases Finset.mem_erase.mp hs with ⟨hsne, hsmem⟩
    rcases hφ_surj s hsmem with ⟨k, hk⟩
    exact ⟨k, Finset.mem_erase.mpr ⟨fun h => hsne (by rw [← hk, h]), Finset.mem_univ k⟩, hk⟩
  · intro k _
    congr 1
    have heq : eta p j * (eta p k)⁻¹ = zetaZ p (φ j - φ k) := by
      unfold eta
      rw [← zpow_natCast, ← zpow_natCast, ← _root_.zpow_neg, ← zpow_add₀ (zeta_ne_zero p)]
      have hz := zetaZ_intCast (p := p) (((j.val + 1) ^ 2 : ℕ) + -(((k.val + 1) ^ 2 : ℕ) : ℤ))
      rw [← hz]
      congr 1
      simp only [φ]
      push_cast; ring
    exact heq

/-- Jacobsthal's count of pairs `(r, s) ∈ QRset p × QRset p` with `r - s = d` (for `d ≠ 0`):
`4 * N(d) = p - 3 - χ(d) - χ(-d)`. -/
lemma jacobsthal_qr_diff (hp2 : p ≠ 2) (d : ZMod p) (hd : d ≠ 0) :
    4 * (((QRset p).filter (fun s => s + d ∈ QRset p)).card : ℤ) =
      (p : ℤ) - 3 - quadraticChar (ZMod p) d - quadraticChar (ZMod p) (-d) := by
  have hp : p.Prime := Fact.out
  let χ := quadraticChar (ZMod p)
  -- For s ∈ ZMod p with s ≠ 0 and s ≠ -d, (1 + χ s) * (1 + χ (s + d)) = 4 if s, s+d ∈ QR else 0.
  let U := (Finset.univ : Finset (ZMod p)).erase 0 |>.erase (-d)
  have hcard : 4 * (((QRset p).filter (fun s => s + d ∈ QRset p)).card : ℤ) =
      ∑ s ∈ U, (1 + χ s) * (1 + χ (s + d)) := by
    have hterm : ∀ s ∈ U, (1 + χ s) * (1 + χ (s + d)) =
        if s ∈ QRset p ∧ s + d ∈ QRset p then (4 : ℤ) else 0 := by
      intro s hs
      have hsnd : s ≠ -d := (Finset.mem_erase.mp hs).1
      have hs0 : s ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
      have hsd0 : s + d ≠ 0 := by intro h; apply hsnd; linear_combination h
      have hχs : χ s = 1 ∨ χ s = -1 := by
        rcases quadraticChar_dichotomy hs0 with h | h <;> [left; right] <;> exact h
      have hχsd : χ (s + d) = 1 ∨ χ (s + d) = -1 := by
        rcases quadraticChar_dichotomy hsd0 with h | h <;> [left; right] <;> exact h
      simp only [QRset, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hχs with h1 | h1 <;> rcases hχsd with h2 | h2 <;> simp [χ, h1, h2]
    rw [Finset.sum_congr rfl hterm]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    norm_cast
    congr 1
    ext s
    simp only [U, QRset, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
    constructor
    · rintro ⟨h2, h3⟩
      refine ⟨⟨?_, ?_⟩, h2, h3⟩
      · intro hsnd; rw [hsnd, neg_add_cancel, quadraticChar_zero] at h3; exact absurd h3 (by decide)
      · intro hs0; rw [hs0, quadraticChar_zero] at h2; exact absurd h2 (by decide)
    · rintro ⟨-, h2, h3⟩
      exact ⟨h2, h3⟩
  rw [hcard]
  -- Expand ∑_{s ∈ U} (1 + χ s + χ (s+d) + χ (s*(s+d)))
  have hexp : ∑ s ∈ U, (1 + χ s) * (1 + χ (s + d)) =
      (∑ _s ∈ U, (1 : ℤ)) + (∑ s ∈ U, χ s) + (∑ s ∈ U, χ (s + d)) + (∑ s ∈ U, χ (s * (s + d))) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [map_mul]; ring
  rw [hexp]
  have hnd0 : (-d : ZMod p) ≠ 0 := neg_ne_zero.mpr hd
  have hUcard : (∑ _s ∈ U, (1 : ℤ)) = (p : ℤ) - 2 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hmem : (-d : ZMod p) ∈ (Finset.univ : Finset (ZMod p)).erase 0 :=
      Finset.mem_erase.mpr ⟨hnd0, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card]
    have := hp.two_le; omega
  have hsum_χ : ∑ s : ZMod p, χ s = 0 := sum_quadraticChar_eq_zero hp2
  have hUχ : ∑ s ∈ U, χ s = -χ (-d) := by
    have hmem : (-d : ZMod p) ∈ (Finset.univ : Finset (ZMod p)).erase 0 :=
      Finset.mem_erase.mpr ⟨hnd0, Finset.mem_univ _⟩
    have h1 := Finset.add_sum_erase ((Finset.univ : Finset (ZMod p)).erase 0) χ hmem
    have h2 := Finset.add_sum_erase (Finset.univ : Finset (ZMod p)) χ (Finset.mem_univ (0 : ZMod p))
    have h0 : χ 0 = 0 := quadraticChar_zero
    change ∑ s ∈ ((Finset.univ : Finset (ZMod p)).erase 0).erase (-d), χ s = -χ (-d)
    linarith
  have hUχd : ∑ s ∈ U, χ (s + d) = -χ d := by
    have htot : ∑ s : ZMod p, χ (s + d) = 0 := by
      rw [← hsum_χ]
      exact Equiv.sum_comp (Equiv.addRight d) χ
    have hmem : (-d : ZMod p) ∈ (Finset.univ : Finset (ZMod p)).erase 0 :=
      Finset.mem_erase.mpr ⟨hnd0, Finset.mem_univ _⟩
    have h1 := Finset.add_sum_erase ((Finset.univ : Finset (ZMod p)).erase 0) (fun s => χ (s + d)) hmem
    have h2 := Finset.add_sum_erase (Finset.univ : Finset (ZMod p)) (fun s => χ (s + d)) (Finset.mem_univ (0 : ZMod p))
    have h0 : χ (-d + d) = 0 := by rw [neg_add_cancel]; exact quadraticChar_zero
    have h0' : χ (0 + d) = χ d := by rw [zero_add]
    change ∑ s ∈ ((Finset.univ : Finset (ZMod p)).erase 0).erase (-d), χ (s + d) = -χ d
    linarith
  have hUprod : ∑ s ∈ U, χ (s * (s + d)) = -1 := by
    -- For s ∈ U, s ≠ 0, so χ(s*(s+d)) = χ(s^2 * (1 + d * s⁻¹)) = χ(1 + d * s⁻¹).
    -- As s ranges over U (i.e. s ≠ 0, -d), u = 1 + d * s⁻¹ ranges over (ZMod p) \ {0, 1}!
    have hrew : ∑ s ∈ U, χ (s * (s + d)) = ∑ s ∈ U, χ (1 + d * s⁻¹) := by
      refine Finset.sum_congr rfl (fun s hs => ?_)
      have hs0 : s ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
      have hfactor : s * (s + d) = s ^ 2 * (1 + d * s⁻¹) := by
        field_simp [hs0]
      rw [hfactor, map_mul, map_pow, quadraticChar_sq_one hs0, one_mul]
    rw [hrew]
    let V := ((Finset.univ : Finset (ZMod p)).erase 0).erase 1
    have hbij : ∑ s ∈ U, χ (1 + d * s⁻¹) = ∑ u ∈ V, χ u := by
      refine Finset.sum_bij (fun s _ => 1 + d * s⁻¹) ?_ ?_ ?_ ?_
      · intro s hs
        have hsnd : s ≠ -d := (Finset.mem_erase.mp hs).1
        have hs0 : s ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
        · intro h1
          have : d * s⁻¹ = 0 := by linear_combination h1
          exact (mul_ne_zero hd (inv_ne_zero hs0)) this
        · intro h0
          apply hsnd
          have hmul : (1 + d * s⁻¹) * s = 0 := by rw [h0, zero_mul]
          have hsd : s + d = 0 := by
            have : (1 + d * s⁻¹) * s = s + d := by field_simp [hs0]
            rwa [this] at hmul
          linear_combination hsd
      · intro a ha b hb hab
        have ha0 : a ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
        have hb0 : b ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
        have hinv : a⁻¹ = b⁻¹ := by
          have : d * a⁻¹ = d * b⁻¹ := by linear_combination hab
          exact mul_left_cancel₀ hd this
        exact inv_injective hinv
      · intro u hu
        have hu1 : u ≠ 1 := (Finset.mem_erase.mp hu).1
        have hu0 : u ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
        let s := d * (u - 1)⁻¹
        have hs0 : s ≠ 0 := mul_ne_zero hd (inv_ne_zero (sub_ne_zero.mpr hu1))
        have hsnd : s ≠ -d := by
          intro h
          have h1 : (u - 1)⁻¹ = -1 := by
            have : d * (u - 1)⁻¹ = d * (-1) := by simpa [s] using h
            exact mul_left_cancel₀ hd this
          have h2 : u - 1 = -1 := by
            have := congrArg Inv.inv h1
            simpa using this
          exact hu0 (by linear_combination h2)
        refine ⟨s, Finset.mem_erase.mpr ⟨hsnd, Finset.mem_erase.mpr ⟨hs0, Finset.mem_univ _⟩⟩, ?_⟩
        dsimp [s]
        have hu1' : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
        field_simp [hd, hu1']
        ring
      · intro _ _; rfl
    rw [hbij]
    have h10 : (1 : ZMod p) ≠ 0 := one_ne_zero
    have hmem : (1 : ZMod p) ∈ (Finset.univ : Finset (ZMod p)).erase 0 :=
      Finset.mem_erase.mpr ⟨h10, Finset.mem_univ _⟩
    have h1 := Finset.add_sum_erase ((Finset.univ : Finset (ZMod p)).erase 0) χ hmem
    have h2 := Finset.add_sum_erase (Finset.univ : Finset (ZMod p)) χ (Finset.mem_univ (0 : ZMod p))
    have h0 : χ 0 = 0 := quadraticChar_zero
    have h1' : χ 1 = 1 := map_one χ
    change ∑ u ∈ ((Finset.univ : Finset (ZMod p)).erase 0).erase 1, χ u = -1
    linarith
  rw [hUcard, hUχ, hUχd, hUprod]
  ring

/-- `∏_{d ∈ (ZMod p) \ {0}} (1 - zetaZ p d) = p`. -/
lemma prod_one_sub_zetaZ_nonzero :
    ∏ d ∈ (Finset.univ : Finset (ZMod p)).erase 0, (1 - zetaZ p d) = (p : ℂ) := by
  have hp : p.Prime := Fact.out
  rw [← prod_one_sub_zeta]
  refine Finset.prod_bij (fun d _ => d.val) ?_ ?_ ?_ ?_
  · intro d hd
    have hd0 : d ≠ 0 := (Finset.mem_erase.mp hd).1
    have hpos : 1 ≤ d.val := Nat.pos_of_ne_zero (fun h => hd0 ((ZMod.val_eq_zero d).mp h))
    exact Finset.mem_Ico.mpr ⟨hpos, ZMod.val_lt d⟩
  · intro a _ b _ h; exact ZMod.val_injective p h
  · intro k hk
    rw [Finset.mem_Ico] at hk
    refine ⟨(k : ZMod p), Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ZMod.val_natCast_of_lt hk.2⟩
    intro h0
    have := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt hk.2, ZMod.val_zero] at this
    omega
  · intro d _; rfl

/-- For `p ≡ 1 (mod 4)`, `f1 p` is real (`conj (f1 p) = f1 p`) and
`f1 p * (Veta p * conj (Veta p)) = p ^ ((p - 1) / 4)`. -/
lemma f1_and_normSq_Veta_mod4_eq_1 (hp1 : p % 4 = 1) :
    starRingEnd ℂ (f1 p) = f1 p ∧
      f1 p * (Veta p * starRingEnd ℂ (Veta p)) = (p : ℂ) ^ ((p - 1) / 4) := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hneg1 : quadraticChar (ZMod p) (-1) = 1 := by
    have hleg : legendreSym p (-1) = 1 := by
      rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_one_mod_four hp1]
    simpa [legendreSym] using hleg
  constructor
  · -- conj (f1 p) = f1 p via r ↦ -r on QRset p
    rw [f1_eq_prod_QRset hp2, map_prod]
    refine Finset.prod_bij (fun r _ => -r) ?_ ?_ ?_ ?_
    · intro r hr
      rw [QRset, Finset.mem_filter] at hr ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← neg_one_mul, map_mul, hneg1, hr.2, one_mul]
    · intro a _ b _ h; exact neg_injective h
    · intro r hr
      refine ⟨-r, ?_, neg_neg r⟩
      rw [QRset, Finset.mem_filter] at hr ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← neg_one_mul, map_mul, hneg1, hr.2, one_mul]
    · intro r _
      rw [map_sub, map_one]
      congr 1
      unfold zetaZ
      rw [map_zpow₀, conj_zeta, _root_.inv_zpow, ← _root_.zpow_neg]
      apply zeta_zpow_mod
      have hmod : ((-(r.val : ℤ) : ZMod p)) = ((-r).val : ZMod p) := by
        simp [ZMod.natCast_zmod_val]
      exact (ZMod.intCast_eq_intCast_iff _ _ p).mp (by simpa using hmod)
  · -- Group ∏_{r ∈ QR} ∏_{s ∈ QR, s ≠ r} (1 - ζ^{r-s}) by d = r - s ≠ 0
    rw [f1_eq_prod_QRset hp2, normSq_Veta_eq_prod_QR_diff hp2]
    -- Rewrite the double product as ∏_{d ≠ 0} (1 - zetaZ p d) ^ N(d)
    have hgroup : (∏ r ∈ QRset p, ∏ s ∈ (QRset p).erase r, (1 - zetaZ p (r - s))) =
        ∏ d ∈ (Finset.univ : Finset (ZMod p)).erase 0,
          (1 - zetaZ p d) ^ ((QRset p).filter (fun s => s + d ∈ QRset p)).card := by

      let S := (QRset p ×ˢ QRset p).filter (fun x => x.1 ≠ x.2)
      have hS : (∏ r ∈ QRset p, ∏ s ∈ (QRset p).erase r, (1 - zetaZ p (r - s))) =
          ∏ x ∈ S, (1 - zetaZ p (x.1 - x.2)) := by
        dsimp only [S]
        rw [Finset.prod_filter, Finset.prod_product]
        refine Finset.prod_congr rfl (fun r _ => ?_)
        rw [← Finset.prod_filter]
        refine Finset.prod_congr ?_ (fun _ _ => rfl)
        ext s; simp only [Finset.mem_erase, Finset.mem_filter, ne_comm, and_comm]
      rw [hS]
      rw [← Finset.prod_fiberwise_of_maps_to (g := fun x : ZMod p × ZMod p => x.1 - x.2)
        (t := (Finset.univ : Finset (ZMod p)).erase 0) (fun x hx => by
          rw [Finset.mem_erase]
          exact ⟨sub_ne_zero.mpr (Finset.mem_filter.mp hx).2, Finset.mem_univ _⟩)]
      refine Finset.prod_congr rfl (fun d hd => ?_)
      have hcongr : ∀ x ∈ S.filter (fun x => x.1 - x.2 = d),
          (1 - zetaZ p (x.1 - x.2)) = (1 - zetaZ p d) := by
        intro x hx; rw [(Finset.mem_filter.mp hx).2]
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
      congr 1
      refine Finset.card_bij (fun x _ => x.2) ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxS, hxd⟩
        rcases Finset.mem_filter.mp hxS with ⟨hxP, -⟩
        rcases Finset.mem_product.mp hxP with ⟨hx1, hx2⟩
        refine Finset.mem_filter.mpr ⟨hx2, ?_⟩
        have : x.2 + d = x.1 := by rw [← hxd]; ring
        rwa [this]
      · intro a ha b hb h
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        exact Prod.ext (by rw [← sub_add_cancel a.1 a.2, ha', h, ← hb', sub_add_cancel]) h
      · intro s hs
        rcases Finset.mem_filter.mp hs with ⟨hs1, hs2⟩
        have hd0 : d ≠ 0 := (Finset.mem_erase.mp hd).1
        refine ⟨(s + d, s), ?_, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs2, hs1⟩,
          fun h => hd0 (by have h' := sub_eq_zero.mpr h; simpa using h')⟩, by ring⟩
    rw [hgroup]
    -- Multiply f1 = ∏_{d ∈ QRset p} (1 - zetaZ p d) into the product over d ≠ 0!
    have hQR_sub : QRset p ⊆ (Finset.univ : Finset (ZMod p)).erase 0 := by
      intro d hd
      rw [QRset, Finset.mem_filter] at hd
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro h0; subst h0; simp at hd
    have hf1_all : (∏ r ∈ QRset p, (1 - zetaZ p r)) =
        ∏ d ∈ (Finset.univ : Finset (ZMod p)).erase 0,
          (1 - zetaZ p d) ^ (if d ∈ QRset p then 1 else 0) := by
      have hite : ∀ d ∈ (Finset.univ : Finset (ZMod p)).erase 0,
          (1 - zetaZ p d) ^ (if d ∈ QRset p then 1 else 0) =
            if d ∈ QRset p then (1 - zetaZ p d) else 1 := by
        intro d _; by_cases h : d ∈ QRset p
        · rw [if_pos h, if_pos h, pow_one]
        · rw [if_neg h, if_neg h, pow_zero]
      rw [Finset.prod_congr rfl hite, ← Finset.prod_filter]
      refine Finset.prod_congr ?_ (fun _ _ => rfl)
      ext d
      simp only [Finset.mem_filter]
      exact ⟨fun hd => ⟨hQR_sub hd, hd⟩, fun h => h.2⟩
    rw [hf1_all, ← Finset.prod_mul_distrib]
    have hexp_eq : ∀ d ∈ (Finset.univ : Finset (ZMod p)).erase 0,
        (1 - zetaZ p d) ^ (if d ∈ QRset p then 1 else 0) *
          (1 - zetaZ p d) ^ ((QRset p).filter (fun s => s + d ∈ QRset p)).card =
        (1 - zetaZ p d) ^ ((p - 1) / 4) := by
      intro d hd
      rw [← pow_add]
      congr 1
      have hd0 : d ≠ 0 := (Finset.mem_erase.mp hd).1
      have hj := jacobsthal_qr_diff hp2 d hd0
      have hnegd : quadraticChar (ZMod p) (-d) = quadraticChar (ZMod p) d := by
        rw [← neg_one_mul, map_mul, hneg1, one_mul]
      rw [hnegd] at hj
      by_cases hQR : d ∈ QRset p
      · rw [if_pos hQR]
        have hχd : quadraticChar (ZMod p) d = 1 := (Finset.mem_filter.mp hQR).2
        rw [hχd] at hj
        omega
      · rw [if_neg hQR]
        have hχd : quadraticChar (ZMod p) d = -1 := by
          rcases quadraticChar_dichotomy hd0 with h | h
          · exfalso; exact hQR (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          · exact h
        rw [hχd] at hj
        omega
    rw [Finset.prod_congr rfl hexp_eq, Finset.prod_pow, prod_one_sub_zetaZ_nonzero]

/-- For `p ≡ 3 (mod 4)`, `Veta p * conj (Veta p) = p ^ ((p - 3) / 4)`. -/
lemma normSq_Veta_mod4_eq_3 (hp3 : p % 4 = 3) :
    Veta p * starRingEnd ℂ (Veta p) = (p : ℂ) ^ ((p - 3) / 4) := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hneg1 : quadraticChar (ZMod p) (-1) = -1 := by
    have hleg : legendreSym p (-1) = -1 := by
      rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_three_mod_four hp3]
    simpa [legendreSym] using hleg
  rw [normSq_Veta_eq_prod_QR_diff hp2]
  let S := (QRset p ×ˢ QRset p).filter (fun x => x.1 ≠ x.2)
  have hS : (∏ r ∈ QRset p, ∏ s ∈ (QRset p).erase r, (1 - zetaZ p (r - s))) =
      ∏ x ∈ S, (1 - zetaZ p (x.1 - x.2)) := by
    dsimp only [S]
    rw [Finset.prod_filter, Finset.prod_product]
    refine Finset.prod_congr rfl (fun r _ => ?_)
    rw [← Finset.prod_filter]
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext s; simp only [Finset.mem_erase, Finset.mem_filter, ne_comm, and_comm]
  rw [hS]
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun x : ZMod p × ZMod p => x.1 - x.2)
    (t := (Finset.univ : Finset (ZMod p)).erase 0) (fun x hx => by
      rw [Finset.mem_erase]
      exact ⟨sub_ne_zero.mpr (Finset.mem_filter.mp hx).2, Finset.mem_univ _⟩)]
  have hexp_eq : ∀ d ∈ (Finset.univ : Finset (ZMod p)).erase 0,
      (∏ x ∈ S.filter (fun x => x.1 - x.2 = d), (1 - zetaZ p (x.1 - x.2))) =
        (1 - zetaZ p d) ^ ((p - 3) / 4) := by
    intro d hd
    have hcongr : ∀ x ∈ S.filter (fun x => x.1 - x.2 = d),
        (1 - zetaZ p (x.1 - x.2)) = (1 - zetaZ p d) := by
      intro x hx; rw [(Finset.mem_filter.mp hx).2]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
    congr 1
    have hcard_eq : (S.filter (fun x => x.1 - x.2 = d)).card =
        ((QRset p).filter (fun s => s + d ∈ QRset p)).card := by
      refine Finset.card_bij (fun x _ => x.2) ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxS, hxd⟩
        rcases Finset.mem_filter.mp hxS with ⟨hxP, -⟩
        rcases Finset.mem_product.mp hxP with ⟨hx1, hx2⟩
        refine Finset.mem_filter.mpr ⟨hx2, ?_⟩
        have : x.2 + d = x.1 := by rw [← hxd]; ring
        rwa [this]
      · intro a ha b hb h
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        exact Prod.ext (by rw [← sub_add_cancel a.1 a.2, ha', h, ← hb', sub_add_cancel]) h
      · intro s hs
        rcases Finset.mem_filter.mp hs with ⟨hs1, hs2⟩
        have hd0 : d ≠ 0 := (Finset.mem_erase.mp hd).1
        refine ⟨(s + d, s), ?_, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs2, hs1⟩,
          fun h => hd0 (by have h' := sub_eq_zero.mpr h; simpa using h')⟩, by ring⟩
    rw [hcard_eq]
    have hd0 : d ≠ 0 := (Finset.mem_erase.mp hd).1
    have hj := jacobsthal_qr_diff hp2 d hd0
    have hnegd : quadraticChar (ZMod p) (-d) = -quadraticChar (ZMod p) d := by
      rw [← neg_one_mul, map_mul, hneg1, neg_one_mul]
    rw [hnegd] at hj
    omega
  rw [Finset.prod_congr rfl hexp_eq, Finset.prod_pow, prod_one_sub_zetaZ_nonzero]

end Module2B


-- ============================================================================
-- MODULE 2C: p ≡ 3 (mod 4) Class Number Positivity (h p ≥ 1) & Exact f1
-- ============================================================================

section Module2C

variable {p : ℕ} [Fact p.Prime]


lemma norm_legendreSym_le_one (a : ℤ) : ‖(legendreSym p a : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  by_cases hz : (a : ZMod p) = 0
  · have h0 : legendreSym p a = 0 := by
      change quadraticChar (ZMod p) (a : ZMod p) = 0
      rw [hz, quadraticChar_zero]
    simp [h0]
  · rcases quadraticChar_dichotomy hz with h | h
    · have h1 : legendreSym p a = 1 := h
      simp [h1]
    · have h1 : legendreSym p a = -1 := h
      simp [h1]

lemma legendreSym_two_eq_one (hp2 : p ≠ 2) (h8 : p % 8 = 1 ∨ p % 8 = 7) :
    legendreSym p 2 = 1 := by
  rw [legendreSym.at_two hp2, ZMod.χ₈_nat_mod_eight]
  rcases h8 with h | h <;> rw [h] <;> decide

lemma legendreSym_two_eq_neg_one (hp2 : p ≠ 2) (h8 : p % 8 = 3 ∨ p % 8 = 5) :
    legendreSym p 2 = -1 := by
  rw [legendreSym.at_two hp2, ZMod.χ₈_nat_mod_eight]
  rcases h8 with h | h <;> rw [h] <;> decide

/-- For prime `p ≡ 3 (mod 4)` (`3 < p`), `(2 - (2/p)) * (-T) = p * S`, where
`S = ∑_{k=1}^{(p-1)/2} (k/p)` and `T = ∑_{k=1}^{p-1} k * (k/p)`.
Hence `(2 - (2/p)) ∣ S`, `h p * (2 - (2/p)) = S`, and `h p * p = -T`. -/
lemma h_identities (hp3 : 3 < p) (hmod : p % 4 = 3) :
    let S := ∑ k ∈ Finset.Icc 1 ((p - 1) / 2), legendreSym p k
    let T := ∑ k ∈ Finset.Ico 1 p, (k : ℤ) * legendreSym p k
    (2 - legendreSym p 2) * (-T) = (p : ℤ) * S ∧
      OMA.S_mo_310443.h p * (2 - legendreSym p 2) = S ∧
      OMA.S_mo_310443.h p * (p : ℤ) = -T := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hneg1 : legendreSym p (-1) = -1 := by
    rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_three_mod_four hmod]
  let n := (p - 1) / 2
  let S := ∑ k ∈ Finset.Icc 1 n, legendreSym p k
  let T := ∑ k ∈ Finset.Ico 1 p, (k : ℤ) * legendreSym p k
  -- Step 1: ∑_{k ∈ Ico (n+1) p} (k/p) = -S
  have hupper_sum : ∑ k ∈ Finset.Ico (n + 1) p, legendreSym p k = -S := by
    have hbij : ∑ k ∈ Finset.Ico (n + 1) p, legendreSym p k =
        ∑ k ∈ Finset.Icc 1 n, legendreSym p ((p - k : ℕ) : ℤ) := by
      refine Finset.sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_Icc]; omega
      · intro a ha b hb h; rw [Finset.mem_Ico] at ha hb; omega
      · intro k hk; rw [Finset.mem_Icc] at hk
        exact ⟨p - k, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro k hk; rw [Finset.mem_Ico] at hk
        congr 2; omega
    rw [hbij]
    have hneg : ∀ k ∈ Finset.Icc 1 n, legendreSym p ((p - k : ℕ) : ℤ) = -legendreSym p k := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hsub : ((p - k : ℕ) : ℤ) = (p : ℤ) + (-(k : ℤ)) := by omega
      rw [hsub, legendreSym.mod, Int.add_emod_left, ← legendreSym.mod,
        ← neg_one_mul, legendreSym.mul, hneg1, neg_one_mul]
    rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib]
  -- Step 2: Reindex T by k ↦ (2 * k) % p on Ico 1 p
  have hT_reindex : T = ∑ k ∈ Finset.Ico 1 p, (((2 * k) % p : ℕ) : ℤ) * legendreSym p ((2 * k : ℕ) : ℤ) := by
    refine (Finset.sum_bij (fun k _ => (2 * k) % p) ?_ ?_ ?_ ?_).symm
    · intro k hk
      rw [Finset.mem_Ico] at hk ⊢
      refine ⟨?_, Nat.mod_lt _ hp.pos⟩
      by_contra h0
      have hmod0 : (2 * k) % p = 0 := by omega
      have hd : p ∣ 2 * k := Nat.dvd_of_mod_eq_zero hmod0
      have hdk : p ∣ k := (hp.dvd_mul.mp hd).resolve_left (by
        intro h; have := Nat.le_of_dvd (by norm_num) h; omega)
      have := Nat.le_of_dvd (by omega) hdk
      omega
    · intro a ha b hb h
      rw [Finset.mem_Ico] at ha hb
      have hZ : ((2 * a : ℕ) : ZMod p) = ((2 * b : ℕ) : ZMod p) :=
        (ZMod.natCast_eq_natCast_iff _ _ p).mpr h
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h0
        have h2c : ((2 : ℕ) : ZMod p) = 0 := by simpa using h0
        have := congrArg ZMod.val h2c
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this
        omega
      have haZ : (a : ZMod p) = (b : ZMod p) := mul_left_cancel₀ h2ne (by simpa using hZ)
      have hv := congrArg ZMod.val haZ
      rw [ZMod.val_natCast_of_lt ha.2, ZMod.val_natCast_of_lt hb.2] at hv
      exact hv
    · intro m hm
      rw [Finset.mem_Ico] at hm
      let k := if m % 2 = 0 then m / 2 else (m + p) / 2
      have hk_mem : k ∈ Finset.Ico 1 p := by
        rw [Finset.mem_Ico]; dsimp [k]; split_ifs <;> omega
      refine ⟨k, hk_mem, ?_⟩
      dsimp [k]; split_ifs with hev
      · have h2k : 2 * (m / 2) = m := by omega
        rw [h2k, Nat.mod_eq_of_lt hm.2]
      · have h2k : 2 * ((m + p) / 2) = m + p := by omega
        rw [h2k, Nat.add_mod_right, Nat.mod_eq_of_lt hm.2]
    · intro k _
      congr 1
      rw [legendreSym.mod, Int.natCast_emod, ← legendreSym.mod]
  -- Step 3: Split Ico 1 p = Icc 1 n ∪ Ico (n+1) p
  have hsplit_set : Finset.Ico 1 p = Finset.Icc 1 n ∪ Finset.Ico (n + 1) p := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj_set : Disjoint (Finset.Icc 1 n) (Finset.Ico (n + 1) p) := by
    rw [Finset.disjoint_left]; intro k h1 h2
    rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ico] at h2; omega
  have hT_eq : T = legendreSym p 2 * (2 * T + (p : ℤ) * S) := by
    conv_lhs => rw [hT_reindex]
    have hmul2 : ∀ k ∈ Finset.Ico 1 p,
        (((2 * k) % p : ℕ) : ℤ) * legendreSym p ((2 * k : ℕ) : ℤ) =
          legendreSym p 2 * ((((2 * k) % p : ℕ) : ℤ) * legendreSym p k) := by
      intro k _
      rw [Nat.cast_mul, Nat.cast_ofNat, legendreSym.mul]
      ring
    rw [Finset.sum_congr rfl hmul2, ← Finset.mul_sum]
    congr 1
    rw [hsplit_set, Finset.sum_union hdisj_set]
    have hlow : ∑ k ∈ Finset.Icc 1 n, (((2 * k) % p : ℕ) : ℤ) * legendreSym p k =
        ∑ k ∈ Finset.Icc 1 n, (2 * (k : ℤ)) * legendreSym p k := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [Finset.mem_Icc] at hk
      rw [Nat.mod_eq_of_lt (by omega)]; push_cast; ring
    have hhigh : ∑ k ∈ Finset.Ico (n + 1) p, (((2 * k) % p : ℕ) : ℤ) * legendreSym p k =
        ∑ k ∈ Finset.Ico (n + 1) p, (2 * (k : ℤ) - p) * legendreSym p k := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [Finset.mem_Ico] at hk
      have hmod_eq : (2 * k) % p = 2 * k - p := by
        have h1 : 2 * k = (2 * k - p) + p := by omega
        conv_lhs => rw [h1]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod_eq, Nat.cast_sub (by omega)]; push_cast; ring
    rw [hlow, hhigh]
    have hhigh2 : ∑ k ∈ Finset.Ico (n + 1) p, (2 * (k : ℤ) - p) * legendreSym p k =
        (∑ k ∈ Finset.Ico (n + 1) p, (2 * (k : ℤ)) * legendreSym p k) -
          (p : ℤ) * (∑ k ∈ Finset.Ico (n + 1) p, legendreSym p k) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    rw [hhigh2, hupper_sum]
    have h2T : (∑ k ∈ Finset.Icc 1 n, (2 * (k : ℤ)) * legendreSym p k) +
        (∑ k ∈ Finset.Ico (n + 1) p, (2 * (k : ℤ)) * legendreSym p k) = 2 * T := by
      rw [← Finset.sum_union hdisj_set, ← hsplit_set]
      dsimp only [T]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    linarith
  -- Multiply by legendreSym p 2 (whose square is 1)
  have hleg2_sq : legendreSym p 2 ^ 2 = 1 := by
    have h2 : legendreSym p 2 = 1 ∨ legendreSym p 2 = -1 := by
      by_cases h8 : p % 8 = 3
      · right; exact legendreSym_two_eq_neg_one hp2 (Or.inl h8)
      · left; exact legendreSym_two_eq_one hp2 (Or.inr (by omega))
    rcases h2 with h2 | h2 <;> simp [h2]
  have hmain : (2 - legendreSym p 2) * (-T) = (p : ℤ) * S := by
    have h1 : legendreSym p 2 * T = 2 * T + (p : ℤ) * S := by
      calc legendreSym p 2 * T
          = legendreSym p 2 * (legendreSym p 2 * (2 * T + (p : ℤ) * S)) := by rw [← hT_eq]
        _ = (legendreSym p 2 ^ 2) * (2 * T + (p : ℤ) * S) := by ring
        _ = 2 * T + (p : ℤ) * S := by rw [hleg2_sq, one_mul]
    linarith
  -- Deduce (2 - legendreSym p 2) ∣ S since gcd(p, 2 - (2/p)) = 1 for p > 3
  have hden_pos : 0 < 2 - legendreSym p 2 := by
    have h2 : legendreSym p 2 = 1 ∨ legendreSym p 2 = -1 := by
      by_cases h8 : p % 8 = 3
      · right; exact legendreSym_two_eq_neg_one hp2 (Or.inl h8)
      · left; exact legendreSym_two_eq_one hp2 (Or.inr (by omega))
    rcases h2 with h2 | h2 <;> omega
  have hdvd_S : (2 - legendreSym p 2) ∣ S := by
    have hdvd_pS : (2 - legendreSym p 2) ∣ (p : ℤ) * S := ⟨-T, hmain.symm⟩
    have hcop : IsCoprime (2 - legendreSym p 2) (p : ℤ) := by
      have h2 : legendreSym p 2 = 1 ∨ legendreSym p 2 = -1 := by
        by_cases h8 : p % 8 = 3
        · right; exact legendreSym_two_eq_neg_one hp2 (Or.inl h8)
        · left; exact legendreSym_two_eq_one hp2 (Or.inr (by omega))
      rcases h2 with h2 | h2
      · rw [h2]; norm_num; exact isCoprime_one_left
      · rw [h2]
        have h3 : (2 : ℤ) - (-1) = 3 := by norm_num
        rw [h3]
        have hcop_nat : Nat.Coprime 3 p := by
          rw [Nat.Prime.coprime_iff_not_dvd (by norm_num)]
          intro h3p
          have h3eq := (hp.dvd_iff_eq (by norm_num)).mp h3p
          omega
        exact_mod_cast hcop_nat.isCoprime
    exact hcop.dvd_of_dvd_mul_left hdvd_pS
  have hh_mul : OMA.S_mo_310443.h p * (2 - legendreSym p 2) = S := by
    unfold OMA.S_mo_310443.h
    exact Int.ediv_mul_cancel hdvd_S
  have hh_p : OMA.S_mo_310443.h p * (p : ℤ) = -T := by
    have hmul : (2 - legendreSym p 2) * (OMA.S_mo_310443.h p * (p : ℤ)) =
        (2 - legendreSym p 2) * (-T) := by
      rw [hmain, ← hh_mul]; ring
    exact mul_left_cancel₀ (by omega) hmul
  exact ⟨hmain, hh_mul, hh_p⟩

/-- For `1 ≤ k ≤ p - 1`, `Complex.log (1 - (zeta p)^k) = Real.log (2 * sin(π k / p)) + I * (π k / p - π / 2)`. -/
lemma clog_one_sub_zeta_pow (hp2 : p ≠ 2) {k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p) :
    Complex.log (1 - (zeta p) ^ k) =
      (Real.log (2 * Real.sin (Real.pi * (k : ℝ) / p)) : ℂ) +
        Complex.I * ((Real.pi * (k : ℝ) / p - Real.pi / 2 : ℝ) : ℂ) := by
  have hp : p.Prime := Fact.out
  have hθ_pos : 0 < Real.pi * (k : ℝ) / p := by
    apply div_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr (by omega))) (Nat.cast_pos.mpr hp.pos)
  have hθ_lt : Real.pi * (k : ℝ) / p < Real.pi := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hp.pos)]
    have : (k : ℝ) < p := Nat.cast_lt.mpr hkp
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < 2 * Real.sin (Real.pi * (k : ℝ) / p) :=
    mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt)
  -- Express 1 - ζ^k = (2 sin(π k / p)) * exp(I * (π k / p - π / 2))
  have hexp_eq : 1 - (zeta p) ^ k =
      ((2 * Real.sin (Real.pi * (k : ℝ) / p) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Real.pi * (k : ℝ) / p - Real.pi / 2 : ℝ) : ℂ)) := by
    have hdiff := zeta_pow_sub_zeta_pow (p := p) 0 k
    simp only [pow_zero, Nat.cast_zero, sub_zero, add_zero] at hdiff
    have h1 : 1 - (zeta p) ^ k = -((zeta p) ^ k - 1) := by ring
    rw [h1, hdiff]
    have hIexp : Complex.exp (Complex.I * (-(Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
      rw [show Complex.I * (-(Real.pi / 2 : ℝ) : ℂ) = -(Real.pi / 2 * Complex.I) by push_cast; ring,
        Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
    have hsplit : Complex.I * ((Real.pi * (k : ℝ) / p - Real.pi / 2 : ℝ) : ℂ) =
        Complex.I * Real.pi * (k : ℝ) / p + Complex.I * (-(Real.pi / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hsplit, Complex.exp_add, hIexp]
    push_cast; ring
  -- Now apply Complex.log_eq_iff or Complex.exp_log:
  -- exp(RHS) = 1 - ζ^k and Im(RHS) = π k / p - π / 2 ∈ (-π, π]
  have hRHS_exp : Complex.exp ((Real.log (2 * Real.sin (Real.pi * (k : ℝ) / p)) : ℂ) +
      Complex.I * ((Real.pi * (k : ℝ) / p - Real.pi / 2 : ℝ) : ℂ)) = 1 - (zeta p) ^ k := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hsin_pos, hexp_eq]
  have hIm_gt : -Real.pi < ((Real.log (2 * Real.sin (Real.pi * (k : ℝ) / p)) : ℂ) +
      Complex.I * ((Real.pi * (k : ℝ) / p - Real.pi / 2 : ℝ) : ℂ)).im := by
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add, add_zero]
    linarith [Real.pi_pos]
  have hIm_le : ((Real.log (2 * Real.sin (Real.pi * (k : ℝ) / p)) : ℂ) +
      Complex.I * ((Real.pi * (k : ℝ) / p - Real.pi / 2 : ℝ) : ℂ)).im ≤ Real.pi := by
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add, add_zero]
    linarith [Real.pi_pos]
  rw [← hRHS_exp, Complex.log_exp hIm_gt hIm_le]

/-- For prime `p ≡ 3 (mod 4)` (`3 < p`), `1 ≤ OMA.S_mo_310443.h p` (Dirichlet's class number positivity). -/
lemma h_pos (hp3 : 3 < p) (hmod : p % 4 = 3) : 1 ≤ OMA.S_mo_310443.h p := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hneg1 : legendreSym p (-1) = -1 := by
    rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_three_mod_four hmod]
  -- Define χ : DirichletCharacter ℂ p from quadraticChar (ZMod p)
  let χ : DirichletCharacter ℂ p := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  have hχ_apply : ∀ n : ℕ, χ (n : ZMod p) = (legendreSym p n : ℂ) := fun n => by
    simp [χ, legendreSym]
  have hχ_ne_one : χ ≠ 1 := by
    intro h1
    have hval := congrArg (fun f : DirichletCharacter ℂ p => f (-1 : ZMod p)) h1
    have hL : χ (-1 : ZMod p) = -1 := by
      have : (-1 : ZMod p) = ((-1 : ℤ) : ZMod p) := by simp
      rw [this]
      change ((quadraticChar (ZMod p) ((-1 : ℤ) : ZMod p) : ℤ) : ℂ) = -1
      have : quadraticChar (ZMod p) ((-1 : ℤ) : ZMod p) = -1 := hneg1
      rw [this]; norm_num
    have hR : (1 : DirichletCharacter ℂ p) (-1 : ZMod p) = 1 :=
      MulChar.one_apply (isUnit_one.neg)
    rw [hL, hR] at hval
    norm_num at hval
  -- Step 1: (LFunction χ 1).re > 0 via IVT on [1, 3]
  have hL1_pos : 0 < (DirichletCharacter.LFunction χ 1).re := by
    let f : ℝ → ℝ := fun x => (DirichletCharacter.LFunction χ (x : ℂ)).re
    have hcont : ContinuousOn f (Set.Icc 1 3) := by
      have hdiff : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
        DirichletCharacter.differentiable_LFunction hχ_ne_one
      exact (Complex.continuous_re.comp (hdiff.continuous.comp Complex.continuous_ofReal)).continuousOn
    have hreal : ∀ x : ℝ, 1 < x → (DirichletCharacter.LFunction χ (x : ℂ)).im = 0 := by
      intro x hx
      rw [DirichletCharacter.LFunction_eq_LSeries χ (by simpa using hx)]
      unfold LSeries
      have hsum : Summable (fun n : ℕ => LSeries.term (fun k => χ k) (x : ℂ) n) :=
        (DirichletCharacter.LSeriesSummable_of_one_lt_re χ (by simpa using hx))
      rw [Complex.im_tsum hsum]
      have hterm0 : ∀ n : ℕ, (LSeries.term (fun k => χ k) (x : ℂ) n).im = 0 := by
        intro n
        unfold LSeries.term
        split_ifs with hn
        · simp
        · dsimp only
          rw [hχ_apply n, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n),
            ← Complex.ofReal_intCast, ← Complex.ofReal_div, Complex.ofReal_im]
      simp_rw [hterm0, tsum_zero]
    have hreal1 : (DirichletCharacter.LFunction χ 1).im = 0 := by
      have hdiff : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
        DirichletCharacter.differentiable_LFunction hχ_ne_one
      have htend : Filter.Tendsto (fun x : ℝ => (DirichletCharacter.LFunction χ (x : ℂ)).im)
          (nhdsWithin 1 (Set.Ioi 1)) (nhds (DirichletCharacter.LFunction χ 1).im) := by
        have h1 : Filter.Tendsto (fun x : ℝ => (DirichletCharacter.LFunction χ (x : ℂ)).im)
            (nhds 1) (nhds (DirichletCharacter.LFunction χ ((1 : ℝ) : ℂ)).im) :=
          (Complex.continuous_im.comp (hdiff.continuous.comp Complex.continuous_ofReal)).continuousAt
        simpa using h1.mono_left nhdsWithin_le_nhds
      have hzero : Filter.Tendsto (fun x : ℝ => (DirichletCharacter.LFunction χ (x : ℂ)).im)
          (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) :=
        tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin (fun x hx => (hreal x hx).symm))
      exact tendsto_nhds_unique htend hzero
    have hf_ne : ∀ x ∈ Set.Icc (1 : ℝ) 3, f x ≠ 0 := by
      intro x hx hfx
      have hne := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (s := (x : ℂ)) (Or.inl hχ_ne_one) (by simpa using hx.1)
      apply hne
      apply Complex.ext
      · simpa [f] using hfx
      · rcases hx.1.eq_or_lt with rfl | hlt
        · simpa using hreal1
        · exact hreal x hlt
    -- Bound f(3) > 0: |LSeries χ 3 - 1| ≤ ∑_{n ≥ 2} 1/n^3 ≤ 1/2
    have hf3_pos : 0 < f 3 := by
      dsimp only [f]
      rw [DirichletCharacter.LFunction_eq_LSeries χ (by norm_num : (1 : ℝ) < ((3 : ℝ) : ℂ).re)]
      unfold LSeries
      have hsum : Summable (fun n : ℕ => LSeries.term (fun k => χ k) ((3 : ℝ) : ℂ) n) :=
        DirichletCharacter.LSeriesSummable_of_one_lt_re χ (by norm_num)
      have hnorm : Summable (fun n : ℕ => ‖LSeries.term (fun k => χ k) ((3 : ℝ) : ℂ) n‖) :=
        hsum.norm
      -- Split off n = 0, 1
      have hsplit : (∑' n : ℕ, LSeries.term (fun k => χ k) ((3 : ℝ) : ℂ) n) =
          1 + ∑' k : ℕ, LSeries.term (fun m => χ m) ((3 : ℝ) : ℂ) (k + 2) := by
        have hsum1 : Summable (fun b : ℕ => LSeries.term (fun k => χ k) ((3 : ℝ) : ℂ) (b + 1)) :=
          hsum.comp_injective Nat.succ_injective
        rw [hsum.tsum_eq_zero_add, hsum1.tsum_eq_zero_add]
        have h0 : LSeries.term (fun k => χ k) ((3 : ℝ) : ℂ) 0 = 0 := by simp [LSeries.term]
        have h1 : LSeries.term (fun k => χ k) ((3 : ℝ) : ℂ) 1 = 1 := by simp [LSeries.term]
        rw [h0, h1, zero_add]
      rw [hsplit, Complex.add_re, Complex.one_re]
      -- Bound |Re(tail)| ≤ ∑' k, ‖term (k+2)‖ ≤ ∑' k, 1/(2*(k+1)*(k+2)) = 1/2
      have htail_le : ‖∑' k : ℕ, LSeries.term (fun m => χ m) ((3 : ℝ) : ℂ) (k + 2)‖ ≤ 1 / 2 := by
        have hsum2 : Summable (fun k : ℕ => ‖LSeries.term (fun m => χ m) ((3 : ℝ) : ℂ) (k + 2)‖) :=
          hnorm.comp_injective (fun a b h => by omega)
        have htele : HasSum (fun k : ℕ => (1 : ℝ) / (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2))) (1 / 2) := by
          have h1 : ∀ N : ℕ, ∑ k ∈ Finset.range N, (1 : ℝ) / (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) =
              1 / 2 - 1 / (2 * ((N : ℝ) + 1)) := by
            intro N
            induction N with
            | zero => norm_num
            | succ N ih =>
              rw [Finset.sum_range_succ, ih]
              push_cast
              have h1' : (N : ℝ) + 1 ≠ 0 := by positivity
              have h2' : (N : ℝ) + 1 + 1 ≠ 0 := by positivity
              field_simp [h1', h2']
              ring
          rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by positivity)]
          simp_rw [h1]
          have hlim : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / (2 * ((N : ℝ) + 1))) Filter.atTop (nhds 0) := by
            have hinv := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
            have hmul := hinv.const_mul (1 / 2 : ℝ)
            simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hmul
          simpa using tendsto_const_nhds.sub hlim
        calc ‖∑' k : ℕ, LSeries.term (fun m => χ m) ((3 : ℝ) : ℂ) (k + 2)‖
            ≤ ∑' k : ℕ, ‖LSeries.term (fun m => χ m) ((3 : ℝ) : ℂ) (k + 2)‖ := norm_tsum_le_tsum_norm hsum2
          _ ≤ ∑' k : ℕ, (1 : ℝ) / (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
            refine hsum2.tsum_le_tsum (fun k => ?_) htele.summable
            unfold LSeries.term
            dsimp only
            rw [if_neg (by omega), norm_div, hχ_apply (k + 2)]
            have hleg_le : ‖(legendreSym p (k + 2 : ℕ) : ℂ)‖ ≤ 1 := norm_legendreSym_le_one _
            have hdenom : ‖(((k + 2 : ℕ) : ℂ) ^ ((3 : ℝ) : ℂ))‖ = ((k : ℝ) + 2) ^ 3 := by
              rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg _),
                Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
                show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
              push_cast; rfl
            rw [hdenom]
            have hpos1 : (0 : ℝ) < 2 * ((k : ℝ) + 1) * ((k : ℝ) + 2) := by positivity
            have hpos2 : (0 : ℝ) < ((k : ℝ) + 2) ^ 3 := by positivity
            have hcmp : 2 * ((k : ℝ) + 1) * ((k : ℝ) + 2) ≤ ((k : ℝ) + 2) ^ 3 := by
              nlinarith
            calc ‖(legendreSym p (k + 2 : ℕ) : ℂ)‖ / ((k : ℝ) + 2) ^ 3
                ≤ 1 / ((k : ℝ) + 2) ^ 3 := div_le_div_of_nonneg_right hleg_le hpos2.le
              _ ≤ 1 / (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := one_div_le_one_div_of_le hpos1 hcmp
          _ = 1 / 2 := htele.tsum_eq
      have hre_ge : -(1 / 2 : ℝ) ≤ (∑' k : ℕ, LSeries.term (fun m => χ m) ((3 : ℝ) : ℂ) (k + 2)).re := by
        have := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans htail_le)
        exact this
      linarith
    by_contra hle
    push_neg at hle
    have h0mem : (0 : ℝ) ∈ Set.Icc (f 1) (f 3) := ⟨hle, hf3_pos.le⟩
    rcases intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 3) hcont h0mem with ⟨x, hx, hfx⟩
    exact hf_ne x hx hfx
  -- Step 2: Partial sums of χ are bounded by p, so ∑_{n=1}^N χ(n)/n converges to L = LFunction χ 1
  let S_part : ℕ → ℂ := fun N => ∑ n ∈ Finset.range N, if n = 0 then 0 else (legendreSym p n : ℂ)
  have hS_bound : ∀ N : ℕ, ‖S_part N‖ ≤ (p : ℝ) := by
    intro N
    have hper : ∀ m : ℕ, ∑ k ∈ Finset.range p, (if m * p + k = 0 then (0 : ℂ) else (legendreSym p (m * p + k) : ℂ)) = 0 := by
      intro m
      have hcongr : ∀ k ∈ Finset.range p,
          (if m * p + k = 0 then (0 : ℂ) else (legendreSym p (m * p + k) : ℂ)) =
            (quadraticChar (ZMod p) (k : ZMod p) : ℂ) := by
        intro k _
        by_cases h0 : m * p + k = 0
        · have hk0 : k = 0 := by omega
          rw [if_pos h0, hk0, Nat.cast_zero, quadraticChar_zero, Int.cast_zero]
        · rw [if_neg h0]
          have hcast : (((m * p + k : ℕ) : ℤ) : ZMod p) = (k : ZMod p) := by
            push_cast; simp [ZMod.natCast_self]
          change ((quadraticChar (ZMod p) (((m * p + k : ℕ) : ℤ) : ZMod p) : ℤ) : ℂ) = _
          rw [hcast]
      rw [Finset.sum_congr rfl hcongr, ← Int.cast_sum, sum_range_eq_sum_zmod,
        sum_quadraticChar_eq_zero hp2, Int.cast_zero]
    -- Write N = q * p + r with r < p
    let q := N / p
    let r := N % p
    have hN : N = q * p + r := by dsimp [q, r]; rw [mul_comm]; exact (Nat.div_add_mod N p).symm
    have hqp_all : ∀ m : ℕ, S_part (m * p) = 0 := by
      intro m
      induction m with
      | zero => simp [S_part]
      | succ m ih =>
        have hsplit : S_part ((m + 1) * p) = S_part (m * p) +
            ∑ k ∈ Finset.range p, (if m * p + k = 0 then (0 : ℂ) else (legendreSym p (m * p + k) : ℂ)) := by
          dsimp only [S_part]
          rw [show (m + 1) * p = m * p + p by ring]
          exact Finset.sum_range_add (fun n => if n = 0 then (0 : ℂ) else (legendreSym p n : ℂ)) (m * p) p
        rw [hsplit, ih, hper m, add_zero]
    have hqp : S_part (q * p) = 0 := hqp_all q
    have hSN : S_part N = ∑ k ∈ Finset.range r, (if q * p + k = 0 then (0 : ℂ) else (legendreSym p (q * p + k) : ℂ)) := by
      have h1 : S_part N = S_part (q * p) + ∑ k ∈ Finset.range r, (if q * p + k = 0 then (0 : ℂ) else (legendreSym p (q * p + k) : ℂ)) := by
        dsimp only [S_part]
        rw [hN]
        exact Finset.sum_range_add (fun n => if n = 0 then (0 : ℂ) else (legendreSym p n : ℂ)) (q * p) r
      rw [h1, hqp, zero_add]
    rw [hSN]
    calc ‖∑ k ∈ Finset.range r, (if q * p + k = 0 then (0 : ℂ) else (legendreSym p (q * p + k) : ℂ))‖
        ≤ ∑ k ∈ Finset.range r, ‖if q * p + k = 0 then (0 : ℂ) else (legendreSym p (q * p + k) : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range r, (1 : ℝ) := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        split_ifs
        · simp
        · exact norm_legendreSym_le_one _
      _ = (r : ℝ) := by simp
      _ ≤ (p : ℝ) := Nat.cast_le.mpr (Nat.mod_lt N hp.pos).le
  -- Summation by parts: for any real s ≥ 1, ∑_{n=1}^{N-1} χ(n)/n^s = S_N / (N-1)^s + ∑_{n=1}^{N-2} S_{n+1} * (1/n^s - 1/(n+1)^s)
  let a : ℕ → ℂ := fun n => if n = 0 then 0 else (legendreSym p n : ℂ) / (n : ℂ)
  -- For any real s ≥ 1 and n ≥ 1, |1/n^s - 1/(n+1)^s| ≤ s / n^2
  have hdiff_bound : ∀ (s : ℝ), 1 ≤ s → s ≤ 2 → ∀ n : ℕ, 1 ≤ n →
      ‖((n : ℂ) ^ (s : ℂ))⁻¹ - (((n + 1 : ℕ) : ℂ) ^ (s : ℂ))⁻¹‖ ≤ 2 / ((n : ℝ) ^ 2) := by
    intro s hs1 hs2 n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hreal_eq : ((n : ℂ) ^ (s : ℂ))⁻¹ - (((n + 1 : ℕ) : ℂ) ^ (s : ℂ))⁻¹ =
        (((n : ℝ) ^ (-s) - ((n : ℝ) + 1) ^ (-s) : ℝ) : ℂ) := by
      have h1 : (n : ℂ) ^ (s : ℂ) = (((n : ℝ) ^ s : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow hn_pos.le, Complex.ofReal_natCast]
      have h2 : ((n + 1 : ℕ) : ℂ) ^ (s : ℂ) = ((((n : ℝ) + 1) ^ s : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow hn1_pos.le]; push_cast; rfl
      rw [h1, h2, Real.rpow_neg hn_pos.le, Real.rpow_neg hn1_pos.le]
      push_cast; rfl
    rw [hreal_eq, Complex.norm_real, Real.norm_of_nonneg (by
      have : ((n : ℝ) + 1) ^ (-s) ≤ (n : ℝ) ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos hn_pos (by linarith) (by linarith)
      linarith)]
    -- By MVT on g(t) = t^(-s) on [n, n+1]: g(n) - g(n+1) = s * c^(-s-1) ≤ s * n^(-s-1) ≤ 2 / n^2
    have hderiv : ∀ t ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1),
        HasDerivAt (fun x : ℝ => x ^ (-s)) ((-s) * t ^ (-s - 1)) t := by
      intro t ht
      exact Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hn_pos ht.1).ne')
    have hmvt := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ (-s)) (fun x => (-s) * x ^ (-s - 1))
      (by linarith : (n : ℝ) < (n : ℝ) + 1)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => hderiv t ⟨ht.1.le, ht.2.le⟩)
    rcases hmvt with ⟨c, hc, hceq⟩
    have hc_pos : 0 < c := lt_trans hn_pos hc.1
    have hdiff_eq : (n : ℝ) ^ (-s) - ((n : ℝ) + 1) ^ (-s) = s * c ^ (-s - 1) := by
      rw [add_sub_cancel_left, div_one] at hceq
      have hneg : (-s) * c ^ (-s - 1) = -(s * c ^ (-s - 1)) := by ring
      linarith
    rw [hdiff_eq]
    have hc_le : c ^ (-s - 1) ≤ (n : ℝ) ^ (-2 : ℝ) := by
      calc c ^ (-s - 1) ≤ (n : ℝ) ^ (-s - 1) :=
            Real.rpow_le_rpow_of_nonpos hn_pos hc.1.le (by linarith)
        _ ≤ (n : ℝ) ^ (-2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
    have hn2 : (n : ℝ) ^ (-2 : ℝ) = 1 / ((n : ℝ) ^ 2) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le,
        Real.rpow_natCast, one_div]
    rw [hn2] at hc_le
    calc s * c ^ (-s - 1) ≤ 2 * (1 / (n : ℝ) ^ 2) := mul_le_mul hs2 hc_le (Real.rpow_nonneg hc_pos.le _) (by norm_num)
      _ = 2 / (n : ℝ) ^ 2 := by ring
  -- By summation by parts, let b(s, n) = S_part (n+1) * (n^(-s) - (n+1)^(-s)) for n ≥ 1 (0 for n = 0)
  let b : ℝ → ℕ → ℂ := fun s n =>
    if n = 0 then 0 else S_part (n + 1) * (((n : ℂ) ^ (s : ℂ))⁻¹ - (((n + 1 : ℕ) : ℂ) ^ (s : ℂ))⁻¹)
  have hsum_b : ∀ s : ℝ, 1 ≤ s → s ≤ 2 → Summable (b s) := by
    intro s hs1 hs2
    have hmaj : Summable (fun n : ℕ => (p : ℝ) * (2 / ((n : ℝ) ^ 2))) := by
      have hsq : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := by
        simpa [Real.rpow_two] using Real.summable_nat_rpow_inv.mpr (by norm_num : 1 < (2 : ℝ))
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hsq.mul_left ((p : ℝ) * 2)
    refine Summable.of_norm_bounded hmaj (fun n => ?_)
    dsimp only [b]
    split_ifs with hn
    · simp; positivity
    · rw [norm_mul]
      exact mul_le_mul (hS_bound (n + 1)) (hdiff_bound s hs1 hs2 n (by omega)) (norm_nonneg _) (Nat.cast_nonneg p)
  -- Partial sum identity: ∑_{n < N+1} χ(n)/n^s = S_part (N+1) * N^(-s) + ∑_{n < N} b s n
  have hsbp : ∀ (s : ℝ) (N : ℕ), 1 ≤ N →
      (∑ n ∈ Finset.range (N + 1), if n = 0 then (0 : ℂ) else (legendreSym p n : ℂ) / ((n : ℂ) ^ (s : ℂ))) =
        S_part (N + 1) * ((N : ℂ) ^ (s : ℂ))⁻¹ + ∑ n ∈ Finset.range N, b s n := by
    intro s N hN
    induction N with
    | zero => omega
    | succ N ih =>
      rcases eq_or_ne N 0 with rfl | hN0
      · simp [S_part, b, Finset.sum_range_succ, Complex.one_cpow]
      · rw [Finset.sum_range_succ, ih (by omega), Finset.sum_range_succ]
        have hSsucc : S_part (N + 1 + 1) = S_part (N + 1) + (legendreSym p (N + 1) : ℂ) := by
          conv_lhs => dsimp only [S_part]; rw [Finset.sum_range_succ, if_neg (by omega)]
          rfl
        rw [hSsucc]
        dsimp only [b]
        rw [if_neg (by omega), if_neg hN0, div_eq_mul_inv]
        push_cast
        ring
  -- For s > 1 (s ≤ 2), LFunction χ s = ∑' n, b s n
  have hL_eq_tsum_b : ∀ s : ℝ, 1 < s → s ≤ 2 → DirichletCharacter.LFunction χ (s : ℂ) = ∑' n, b s n := by
    intro s hs1 hs2
    rw [DirichletCharacter.LFunction_eq_LSeries χ (by simpa using hs1)]
    unfold LSeries
    have hsumL : Summable (fun n : ℕ => LSeries.term (fun k => χ k) (s : ℂ) n) :=
      DirichletCharacter.LSeriesSummable_of_one_lt_re χ (by simpa using hs1)
    have htend1 : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1),
        LSeries.term (fun k => χ k) (s : ℂ) n) Filter.atTop
        (nhds (∑' n, LSeries.term (fun k => χ k) (s : ℂ) n)) :=
      (hsumL.hasSum.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
    have htend2 : Filter.Tendsto (fun N : ℕ => S_part (N + 1) * ((N : ℂ) ^ (s : ℂ))⁻¹ +
        ∑ n ∈ Finset.range N, b s n) Filter.atTop (nhds (0 + ∑' n, b s n)) := by
      refine Filter.Tendsto.add ?_ (hsum_b s hs1.le hs2).hasSum.tendsto_sum_nat
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) (by
        have hinv := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
        simpa [one_div] using hinv.const_mul (p : ℝ))
      by_cases hN : N = 0
      · subst hN
        have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast (by linarith : s ≠ 0)
        simp [Complex.zero_cpow hs0]
      · rw [norm_mul, norm_inv]
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
        have hnormN : ‖((N : ℂ) ^ (s : ℂ))‖ = (N : ℝ) ^ s := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow hNpos.le, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_nonneg hNpos.le _)]
        rw [hnormN]
        have hle : (N : ℝ) ≤ (N : ℝ) ^ s := by
          calc (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (N : ℝ) ^ s := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) hs1.le
        exact mul_le_mul (hS_bound (N + 1)) (inv_anti₀ hNpos hle) (inv_nonneg.mpr (Real.rpow_nonneg hNpos.le _)) (Nat.cast_nonneg p)
    have heq_ev : ∀ᶠ N in Filter.atTop,
        (∑ n ∈ Finset.range (N + 1), LSeries.term (fun k => χ k) (s : ℂ) n) =
        S_part (N + 1) * ((N : ℂ) ^ (s : ℂ))⁻¹ + ∑ n ∈ Finset.range N, b s n := by
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hcongr : ∀ n ∈ Finset.range (N + 1),
          LSeries.term (fun k => χ k) (s : ℂ) n =
            if n = 0 then (0 : ℂ) else (legendreSym p n : ℂ) / ((n : ℂ) ^ (s : ℂ)) := by
        intro n _; unfold LSeries.term; split_ifs <;> simp [hχ_apply]
      rw [Finset.sum_congr rfl hcongr, hsbp s N hN]
    have huniq := tendsto_nhds_unique (htend1.congr' heq_ev) htend2
    simpa using huniq
  -- Take s → 1⁺ by dominated convergence: LFunction χ 1 = ∑' n, b 1 n
  have hL1_eq_b1 : DirichletCharacter.LFunction χ 1 = ∑' n, b 1 n := by
    have hdiff : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
      DirichletCharacter.differentiable_LFunction hχ_ne_one
    have htendL : Filter.Tendsto (fun s : ℝ => DirichletCharacter.LFunction χ (s : ℂ))
        (nhdsWithin (1 : ℝ) (Set.Ioo (1 : ℝ) 2)) (nhds (DirichletCharacter.LFunction χ 1)) := by
      have h1 : Filter.Tendsto (fun s : ℝ => DirichletCharacter.LFunction χ (s : ℂ))
          (nhds 1) (nhds (DirichletCharacter.LFunction χ ((1 : ℝ) : ℂ))) :=
        (hdiff.continuous.comp Complex.continuous_ofReal).continuousAt
      simpa using h1.mono_left nhdsWithin_le_nhds
    have hmaj : Summable (fun n : ℕ => (p : ℝ) * (2 / ((n : ℝ) ^ 2))) := by
      have hsq : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := by
        simpa [Real.rpow_two] using Real.summable_nat_rpow_inv.mpr (by norm_num : 1 < (2 : ℝ))
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hsq.mul_left ((p : ℝ) * 2)
    have htendR : Filter.Tendsto (fun s : ℝ => ∑' n, b s n)
        (nhdsWithin (1 : ℝ) (Set.Ioo (1 : ℝ) 2)) (nhds (∑' n, b 1 n)) := by
      refine tendsto_tsum_of_dominated_convergence hmaj (fun n => ?_) ?_
      · dsimp only [b]
        split_ifs with hn
        · exact tendsto_const_nhds
        · have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
          have hn1_ne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hn_slit : (n : ℂ) ∈ Complex.slitPlane :=
            Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; omega))
          have hn1_slit : ((n + 1 : ℕ) : ℂ) ∈ Complex.slitPlane :=
            Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; positivity))
          have hc1 : ContinuousAt (fun s : ℝ => ((n : ℂ) ^ (s : ℂ))⁻¹) 1 :=
            (ContinuousAt.cpow continuousAt_const Complex.continuous_ofReal.continuousAt hn_slit).inv₀
              (Complex.cpow_ne_zero_iff.mpr (Or.inl hn_ne))
          have hc2 : ContinuousAt (fun s : ℝ => (((n + 1 : ℕ) : ℂ) ^ (s : ℂ))⁻¹) 1 :=
            (ContinuousAt.cpow continuousAt_const Complex.continuous_ofReal.continuousAt hn1_slit).inv₀
              (Complex.cpow_ne_zero_iff.mpr (Or.inl hn1_ne))
          exact ((hc1.sub hc2).const_mul (S_part (n + 1))).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs n
        dsimp only [b]
        split_ifs with hn
        · simp; positivity
        · rw [norm_mul]
          exact mul_le_mul (hS_bound (n + 1)) (hdiff_bound s hs.1.le hs.2.le n (by omega))
            (norm_nonneg _) (Nat.cast_nonneg p)
    have heq_ev : ∀ᶠ (s : ℝ) in nhdsWithin (1 : ℝ) (Set.Ioo (1 : ℝ) (2 : ℝ)),
        DirichletCharacter.LFunction χ (s : ℂ) = ∑' n, b s n := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact hL_eq_tsum_b s hs.1 hs.2.le
    have hneBot1 : Filter.NeBot (nhdsWithin (1 : ℝ) (Set.Ioo (1 : ℝ) (2 : ℝ))) :=
      mem_closure_iff_nhdsWithin_neBot.mp (by
        rw [closure_Ioo (by norm_num : (1 : ℝ) ≠ 2)]; exact ⟨le_rfl, by norm_num⟩)
    haveI := hneBot1
    exact tendsto_nhds_unique (htendL.congr' heq_ev) htendR
  -- Show ∑_{n < N} a n → ∑' n, b 1 n = LFunction χ 1
  have ha_tendsto : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, a n) Filter.atTop
      (nhds (DirichletCharacter.LFunction χ 1)) := by
    rw [hL1_eq_b1]
    have hshift : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), a n) Filter.atTop
        (nhds (∑' n, b 1 n)) := by
      have htend2 : Filter.Tendsto (fun N : ℕ => S_part (N + 1) * ((N : ℂ) ^ ((1 : ℝ) : ℂ))⁻¹ +
          ∑ n ∈ Finset.range N, b 1 n) Filter.atTop (nhds (0 + ∑' n, b 1 n)) := by
        refine Filter.Tendsto.add ?_ (hsum_b 1 le_rfl (by norm_num)).hasSum.tendsto_sum_nat
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) (by
          have hinv := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
          simpa [one_div] using hinv.const_mul (p : ℝ))
        by_cases hN : N = 0
        · subst hN; simp [Complex.zero_cpow (by norm_num : ((1 : ℝ) : ℂ) ≠ 0)]
        · rw [norm_mul, norm_inv]
          simp only [Complex.ofReal_one, Complex.cpow_one, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_right (hS_bound (N + 1)) (by positivity)
      have heq_ev : ∀ᶠ N in Filter.atTop,
          (∑ n ∈ Finset.range (N + 1), a n) =
          S_part (N + 1) * ((N : ℂ) ^ ((1 : ℝ) : ℂ))⁻¹ + ∑ n ∈ Finset.range N, b 1 n := by
        filter_upwards [Filter.eventually_ge_atTop 1] with N hN
        have hcongr : ∀ n ∈ Finset.range (N + 1),
            a n = if n = 0 then (0 : ℂ) else (legendreSym p n : ℂ) / ((n : ℂ) ^ ((1 : ℝ) : ℂ)) := by
          intro n _; dsimp [a]; simp
        rw [Finset.sum_congr rfl hcongr, hsbp 1 N hN]
      simpa using htend2.congr' (heq_ev.mono fun _ h => h.symm)
    exact (Filter.tendsto_add_atTop_iff_nat 1).mp hshift
  -- Step 3: Abel's limit theorem + log Taylor series + Gauss sum!
  have habel : Filter.Tendsto (fun r : ℝ => ∑' n : ℕ, a n * (r : ℂ) ^ n)
      (nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ))) (nhds (DirichletCharacter.LFunction χ 1)) := by
    have h := Complex.tendsto_tsum_powerSeries_nhdsWithin_lt ha_tendsto
    exact Filter.tendsto_map'_iff.mp h
  -- For r ∈ (0, 1), evaluate ∑' n, a n * r^n = -(gaussSum p)⁻¹ * ∑_{k=1}^{p-1} (k/p) * log(1 - r * ζ^k)
  have hpow_eval : ∀ r : ℝ, 0 < r → r < 1 →
      (∑' n : ℕ, a n * (r : ℂ) ^ n) =
        -(gaussSum p)⁻¹ * ∑ k ∈ Finset.Ico 1 p, (legendreSym p k : ℂ) * Complex.log (1 - (r : ℂ) * (zeta p) ^ k) := by
    intro r hr0 hr1
    have hτne := gaussSum_ne_zero hp2
    have hterm_log : ∀ k ∈ Finset.Ico 1 p,
        HasSum (fun n : ℕ => ((r : ℂ) * (zeta p) ^ k) ^ n / (n : ℂ))
          (-Complex.log (1 - (r : ℂ) * (zeta p) ^ k)) := by
      intro k _
      have hnorm : ‖(r : ℂ) * (zeta p) ^ k‖ < 1 := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        have hz1 : ‖zeta p‖ = 1 := by
          unfold zeta
          rw [show 2 * ↑Real.pi * Complex.I / ↑p = (2 * Real.pi / p : ℝ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        rw [hz1, one_pow, mul_one]; exact hr1
      exact Complex.hasSum_taylorSeries_neg_log hnorm
    have hsum_all : HasSum (fun n : ℕ => (gaussSum p)⁻¹ *
        ∑ k ∈ Finset.Ico 1 p, (legendreSym p k : ℂ) * (((r : ℂ) * (zeta p) ^ k) ^ n / (n : ℂ)))
        ((gaussSum p)⁻¹ * ∑ k ∈ Finset.Ico 1 p, (legendreSym p k : ℂ) * (-Complex.log (1 - (r : ℂ) * (zeta p) ^ k))) := by
      refine HasSum.mul_left (gaussSum p)⁻¹ ?_
      refine hasSum_sum (fun k hk => (hterm_log k hk).mul_left _)
    have heq_fn : (fun n : ℕ => a n * (r : ℂ) ^ n) =
        (fun n : ℕ => (gaussSum p)⁻¹ *
          ∑ k ∈ Finset.Ico 1 p, (legendreSym p k : ℂ) * (((r : ℂ) * (zeta p) ^ k) ^ n / (n : ℂ))) := by
      funext n
      dsimp only [a]
      by_cases hn : n = 0
      · subst hn; rw [if_pos rfl, zero_mul]; simp
      · rw [if_neg hn]
        have htw := gaussSum_twist hp2 (n : ℤ)
        have hsum_k : (∑ k ∈ Finset.Ico 1 p, (legendreSym p k : ℂ) * (((r : ℂ) * (zeta p) ^ k) ^ n / (n : ℂ))) =
            ((r : ℂ) ^ n / (n : ℂ)) * ∑ k ∈ Finset.Ico 1 p, (legendreSym p k : ℂ) * (zeta p) ^ ((n : ℤ) * (k : ℤ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [mul_pow, ← pow_mul, mul_comm k n, ← zpow_natCast (zeta p) (n * k), Nat.cast_mul]
          ring
        rw [hsum_k, htw]
        field_simp [hτne]
    rw [heq_fn, hsum_all.tsum_eq]
    simp only [mul_neg, Finset.sum_neg_distrib, neg_mul]
  -- Take r → 1⁻: 1 - ζ^k ∈ slitPlane (since Re(1 - ζ^k) = 1 - cos(2π k/p) > 0)
  have htend_log : Filter.Tendsto (fun r : ℝ =>
      -(gaussSum p)⁻¹ * ∑ k ∈ Finset.Ico 1 p, (legendreSym p k : ℂ) * Complex.log (1 - (r : ℂ) * (zeta p) ^ k))
      (nhdsWithin (1 : ℝ) (Set.Ioo (0 : ℝ) 1))
      (nhds (-(gaussSum p)⁻¹ * ∑ k ∈ Finset.Ico 1 p, (legendreSym p k : ℂ) * Complex.log (1 - (zeta p) ^ k))) := by
    have hcont : ContinuousAt (fun r : ℝ =>
        -(gaussSum p)⁻¹ * ∑ k ∈ Finset.Ico 1 p, (legendreSym p k : ℂ) * Complex.log (1 - (r : ℂ) * (zeta p) ^ k)) 1 := by
      refine ContinuousAt.mul continuousAt_const ?_
      change Filter.Tendsto _ (nhds 1) (nhds _)
      refine tendsto_finset_sum _ (fun k hk => ?_)
      rw [Finset.mem_Ico] at hk
      refine Filter.Tendsto.mul tendsto_const_nhds ?_
      have harg_cont : ContinuousAt (fun r : ℝ => 1 - (r : ℂ) * (zeta p) ^ k) 1 :=
        continuousAt_const.sub (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
      have hslit : (1 - ((1 : ℝ) : ℂ) * (zeta p) ^ k) ∈ Complex.slitPlane := by
        rw [Complex.ofReal_one, one_mul, Complex.mem_slitPlane_iff]
        left
        have hre : (1 - (zeta p) ^ k).re = 1 - Real.cos (2 * Real.pi * (k : ℝ) / p) := by
          unfold zeta
          rw [← Complex.exp_nat_mul]
          have harg : (k : ℕ) * (2 * ↑Real.pi * Complex.I / ↑p) =
              ((2 * Real.pi * (k : ℝ) / p : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [harg, Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re]
        rw [hre]
        have hθ_pos : 0 < 2 * Real.pi * (k : ℝ) / p := by
          apply div_pos (mul_pos (mul_pos two_pos Real.pi_pos) (Nat.cast_pos.mpr (by omega)))
            (Nat.cast_pos.mpr hp.pos)
        have hθ_lt : 2 * Real.pi * (k : ℝ) / p < 2 * Real.pi := by
          rw [div_lt_iff₀ (Nat.cast_pos.mpr hp.pos)]
          have : (k : ℝ) < p := Nat.cast_lt.mpr hk.2
          nlinarith [Real.pi_pos]
        have hcos_lt : Real.cos (2 * Real.pi * (k : ℝ) / p) < 1 := by
          by_contra hge
          push_neg at hge
          have hcos1 : Real.cos (2 * Real.pi * (k : ℝ) / p) = 1 :=
            le_antisymm (Real.cos_le_one _) hge
          rw [Real.cos_eq_one_iff] at hcos1
          rcases hcos1 with ⟨m, hm⟩
          have hm1 : (m : ℝ) = (k : ℝ) / p := by
            have hpi : 2 * Real.pi ≠ 0 := by positivity
            have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
            have : (m : ℝ) * (2 * Real.pi) = ((k : ℝ) / p) * (2 * Real.pi) := by
              rw [hm]; field_simp [hp0]
            exact mul_right_cancel₀ hpi this
          have hm0 : (0 : ℝ) < m := by rw [hm1]; exact div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hp.pos)
          have hmlt1 : (m : ℝ) < 1 := by
            rw [hm1, div_lt_one (Nat.cast_pos.mpr hp.pos)]; exact Nat.cast_lt.mpr hk.2
          have hm_gt : 0 < m := by exact_mod_cast hm0
          have hm_lt : m < 1 := by exact_mod_cast hmlt1
          omega
        linarith
      exact ((continuousAt_clog hslit).comp (f := fun r : ℝ => 1 - (r : ℂ) * (zeta p) ^ k) harg_cont).tendsto
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hneBot0 : Filter.NeBot (nhdsWithin (1 : ℝ) (Set.Ioo (0 : ℝ) (1 : ℝ))) :=
    mem_closure_iff_nhdsWithin_neBot.mp (by
      rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]; exact ⟨by norm_num, le_rfl⟩)
  have hL1_log : DirichletCharacter.LFunction χ 1 =
      -(gaussSum p)⁻¹ * ∑ k ∈ Finset.Ico 1 p, (legendreSym p k : ℂ) * Complex.log (1 - (zeta p) ^ k) := by
    have habel' : Filter.Tendsto (fun r : ℝ => ∑' n : ℕ, a n * (r : ℂ) ^ n)
        (nhdsWithin (1 : ℝ) (Set.Ioo (0 : ℝ) 1)) (nhds (DirichletCharacter.LFunction χ 1)) :=
      habel.mono_left (nhdsWithin_mono 1 (fun _ h => h.2))
    have heq_ev : ∀ᶠ (r : ℝ) in nhdsWithin (1 : ℝ) (Set.Ioo (0 : ℝ) (1 : ℝ)),
        (∑' n : ℕ, a n * (r : ℂ) ^ n) =
        -(gaussSum p)⁻¹ * ∑ k ∈ Finset.Ico 1 p, (legendreSym p k : ℂ) * Complex.log (1 - (r : ℂ) * (zeta p) ^ k) := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact hpow_eval r hr.1 hr.2
    haveI := hneBot0
    exact tendsto_nhds_unique (habel'.congr' heq_ev) htend_log
  -- Evaluate the log sum explicitly in terms of T!
  let T := ∑ k ∈ Finset.Ico 1 p, (k : ℤ) * legendreSym p k
  have hL1_T : DirichletCharacter.LFunction χ 1 =
      -((Real.pi / ((p : ℝ) * Real.sqrt p) : ℝ) : ℂ) * (T : ℂ) := by
    rw [hL1_log]
    have hlog_sum : ∑ k ∈ Finset.Ico 1 p, (legendreSym p k : ℂ) * Complex.log (1 - (zeta p) ^ k) =
        (Complex.I * Real.pi / p) * (T : ℂ) := by
      have hcongr : ∀ k ∈ Finset.Ico 1 p,
          (legendreSym p k : ℂ) * Complex.log (1 - (zeta p) ^ k) =
            (legendreSym p k : ℂ) * (Real.log (2 * Real.sin (Real.pi * (k : ℝ) / p)) : ℂ) +
            (legendreSym p k : ℂ) * (Complex.I * (Real.pi * (k : ℝ) / p)) -
            (legendreSym p k : ℂ) * (Complex.I * (Real.pi / 2)) := by
        intro k hk
        rw [Finset.mem_Ico] at hk
        rw [clog_one_sub_zeta_pow hp2 hk.1 hk.2]
        push_cast; ring
      rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      -- First sum = 0 by k ↦ p - k
      have hsum1 : ∑ k ∈ Finset.Ico 1 p,
          (legendreSym p k : ℂ) * (Real.log (2 * Real.sin (Real.pi * (k : ℝ) / p)) : ℂ) = 0 := by
        have hrev : ∑ k ∈ Finset.Ico 1 p,
            (legendreSym p k : ℂ) * (Real.log (2 * Real.sin (Real.pi * (k : ℝ) / p)) : ℂ) =
            -(∑ k ∈ Finset.Ico 1 p,
              (legendreSym p k : ℂ) * (Real.log (2 * Real.sin (Real.pi * (k : ℝ) / p)) : ℂ)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
          · intro a ha b hb h; rw [Finset.mem_Ico] at ha hb; omega
          · intro k hk; rw [Finset.mem_Ico] at hk
            exact ⟨p - k, Finset.mem_Ico.mpr (by omega), by omega⟩
          · intro k hk
            rw [Finset.mem_Ico] at hk
            have hleg : legendreSym p ((p - k : ℕ) : ℤ) = -legendreSym p k := by
              have hsub : ((p - k : ℕ) : ℤ) = (p : ℤ) + (-(k : ℤ)) := by omega
              rw [hsub, legendreSym.mod, Int.add_emod_left, ← legendreSym.mod,
                ← neg_one_mul, legendreSym.mul, hneg1, neg_one_mul]
            have hsin : Real.sin (Real.pi * ((p - k : ℕ) : ℝ) / p) = Real.sin (Real.pi * (k : ℝ) / p) := by
              rw [Nat.cast_sub hk.2.le]
              have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
              have harg : Real.pi * ((p : ℝ) - k) / p = Real.pi - Real.pi * (k : ℝ) / p := by
                field_simp [hp0]
              rw [harg, Real.sin_pi_sub]
            rw [hleg, hsin]; push_cast; ring
        have : 2 * (∑ k ∈ Finset.Ico 1 p,
            (legendreSym p k : ℂ) * (Real.log (2 * Real.sin (Real.pi * (k : ℝ) / p)) : ℂ)) = 0 := by
          linear_combination hrev
        exact (mul_eq_zero.mp this).resolve_left two_ne_zero
      -- Third sum = 0 since ∑_{k=1}^{p-1} (k/p) = 0
      have hsum3 : ∑ k ∈ Finset.Ico 1 p, (legendreSym p k : ℂ) * (Complex.I * (Real.pi / 2)) = 0 := by
        rw [← Finset.sum_mul]
        have h0 : ∑ k ∈ Finset.Ico 1 p, (legendreSym p k : ℂ) = 0 := by
          have h1 : ∑ k ∈ Finset.Ico 1 p, (legendreSym p k : ℂ) =
              ∑ k ∈ Finset.Ico 1 p, (quadraticChar (ZMod p) (k : ZMod p) : ℂ) :=
            Finset.sum_congr rfl (fun k _ => by simp [legendreSym])
          rw [h1, sum_Ico_eq_sum_zmod (f := fun x : ZMod p => (quadraticChar (ZMod p) x : ℂ)) (by simp), ← Int.cast_sum, sum_quadraticChar_eq_zero hp2, Int.cast_zero]
        rw [h0, zero_mul]
      -- Second sum = (I * π / p) * T
      have hsum2 : ∑ k ∈ Finset.Ico 1 p, (legendreSym p k : ℂ) * (Complex.I * (Real.pi * (k : ℝ) / p)) =
          (Complex.I * Real.pi / p) * (T : ℂ) := by
        dsimp only [T]
        rw [Int.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        push_cast; ring
      rw [hsum1, hsum2, hsum3]; ring
    rw [hlog_sum, gaussSum_eq_I_mul_sqrt hmod]
    have hsqrt_ne : (Real.sqrt p : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp.pos)).ne'
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    push_cast
    field_simp [Complex.I_ne_zero, hsqrt_ne, hp0]
  -- Conclude T < 0, hence h p ≥ 1!
  rw [hL1_T] at hL1_pos
  have hre : (-((Real.pi / ((p : ℝ) * Real.sqrt p) : ℝ) : ℂ) * (T : ℂ)).re =
      -(Real.pi / ((p : ℝ) * Real.sqrt p)) * (T : ℝ) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre] at hL1_pos
  have hcoeff_pos : 0 < Real.pi / ((p : ℝ) * Real.sqrt p) :=
    div_pos Real.pi_pos (mul_pos (Nat.cast_pos.mpr hp.pos) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp.pos)))
  have hT_neg : (T : ℝ) < 0 := by nlinarith
  have hT_neg_int : T < 0 := by exact_mod_cast hT_neg
  have ⟨_, _, hhp⟩ := h_identities hp3 hmod
  have hhp_pos : 0 < OMA.S_mo_310443.h p * (p : ℤ) := by
    change OMA.S_mo_310443.h p * (p : ℤ) = -T at hhp
    omega
  have hp_pos_int : (0 : ℤ) < p := Nat.cast_pos.mpr hp.pos
  have hh_gt0 : 0 < OMA.S_mo_310443.h p := pos_of_mul_pos_left hhp_pos hp_pos_int.le
  omega

/-- For prime `p ≡ 3 (mod 4)` (`3 < p`), `f1 p = (-1)^((h p + 1) / 2).toNat * I * √p`. -/
lemma f1_eq_mod4_eq_3 (hp3 : 3 < p) (hmod : p % 4 = 3) :
    f1 p = (-1 : ℂ) ^ ((OMA.S_mo_310443.h p + 1) / 2).toNat * Complex.I * (Real.sqrt p : ℂ) := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hneg1 : legendreSym p (-1) = -1 := by
    rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_three_mod_four hmod]
  have hneg1_qc : quadraticChar (ZMod p) (-1) = -1 := by simpa [legendreSym] using hneg1
  let n := (p - 1) / 2
  -- Step 1: f1 p * conj (f1 p) = p
  have hnormSq : f1 p * starRingEnd ℂ (f1 p) = (p : ℂ) := by
    rw [f1_eq_prod_QRset hp2, map_prod]
    have hconj_QR : starRingEnd ℂ (∏ r ∈ QRset p, (1 - zetaZ p r)) =
        ∏ r ∈ (Finset.univ : Finset (ZMod p)).filter (fun x => quadraticChar (ZMod p) x = -1),
          (1 - zetaZ p r) := by
      rw [map_prod]
      refine Finset.prod_bij (fun r _ => -r) ?_ ?_ ?_ ?_
      · intro r hr
        rw [QRset, Finset.mem_filter] at hr
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← neg_one_mul, map_mul, hneg1_qc, hr.2, neg_one_mul]
      · intro a _ b _ h; exact neg_injective h
      · intro r hr
        rw [Finset.mem_filter] at hr
        refine ⟨-r, ?_, neg_neg r⟩
        rw [QRset, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← neg_one_mul, map_mul, hneg1_qc, hr.2]; norm_num
      · intro r _
        rw [map_sub, map_one]; congr 1
        unfold zetaZ
        rw [map_zpow₀, conj_zeta, _root_.inv_zpow, ← _root_.zpow_neg]
        apply zeta_zpow_mod
        have hmod' : ((-(r.val : ℤ) : ZMod p)) = ((-r).val : ZMod p) := by
          simp [ZMod.natCast_zmod_val]
        exact (ZMod.intCast_eq_intCast_iff _ _ p).mp (by simpa using hmod')
    rw [← map_prod, hconj_QR]
    have hdisj : Disjoint (QRset p)
        ((Finset.univ : Finset (ZMod p)).filter (fun x => quadraticChar (ZMod p) x = -1)) := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      rw [QRset, Finset.mem_filter] at h1
      rw [Finset.mem_filter] at h2
      omega
    have hunion : QRset p ∪
        ((Finset.univ : Finset (ZMod p)).filter (fun x => quadraticChar (ZMod p) x = -1)) =
        (Finset.univ : Finset (ZMod p)).erase 0 := by
      ext x
      simp only [QRset, Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
        true_and, and_true]
      constructor
      · rintro (h | h) <;> (intro hx0; subst hx0; rw [quadraticChar_zero] at h; omega)
      · intro hx0
        rcases quadraticChar_dichotomy hx0 with h | h
        · left; exact h
        · right; exact h
    rw [← Finset.prod_union hdisj, hunion, prod_one_sub_zetaZ_nonzero]
  -- Step 2: Express f1 p = R1 * (-I)^n * exp(I * π * S_QR / p) with R1 > 0
  let S_QR : ℕ := ∑ r ∈ QRset p, r.val
  have hf1_polar : ∃ R1 : ℝ, 0 < R1 ∧
      f1 p = (R1 : ℂ) * (-Complex.I) ^ n * Complex.exp (Complex.I * Real.pi * (S_QR : ℝ) / p) := by
    rw [f1_eq_prod_QRset hp2]
    have hterm : ∀ r ∈ QRset p,
        1 - zetaZ p r =
          ((2 * Real.sin (Real.pi * (r.val : ℝ) / p) : ℝ) : ℂ) *
            (-Complex.I) * Complex.exp (Complex.I * Real.pi * (r.val : ℝ) / p) := by
      intro r _
      unfold zetaZ
      rw [zpow_natCast]
      have hdiff := zeta_pow_sub_zeta_pow (p := p) 0 r.val
      simp only [pow_zero, Nat.cast_zero, sub_zero, add_zero] at hdiff
      push_cast at hdiff ⊢
      linear_combination -hdiff
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    have hcard_QR : (QRset p).card = n := by
      have hbij : (QRset p).card = (Finset.univ : Finset (Fin n)).card := by
        refine Finset.card_bij (fun r hr => Classical.choose ((eta_bij_QRset hp2 r).mp hr)) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a ha b hb h
          have ha' := (Classical.choose_spec ((eta_bij_QRset hp2 a).mp ha)).1
          have hb' := (Classical.choose_spec ((eta_bij_QRset hp2 b).mp hb)).1
          rw [← ha', ← hb', h]
        · intro k _
          let r : ZMod p := (((k.val + 1) ^ 2 : ℕ) : ZMod p)
          have hr : r ∈ QRset p := (eta_bij_QRset hp2 r).mpr ⟨k, rfl, fun k' hk' => by
            have hlt1 : k'.val + 1 < p := by have := k'.isLt; omega
            have hlt2 : k.val + 1 < p := by have := k.isLt; omega
            have hsq : (((k'.val + 1 : ℕ) : ZMod p)) ^ 2 = (((k.val + 1 : ℕ) : ZMod p)) ^ 2 := by
              rw [← Nat.cast_pow, ← Nat.cast_pow, hk']
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h2
            · have hv := congrArg ZMod.val h1
              rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
              exact Fin.ext (by omega)
            · have hsum0 : (((k'.val + 1) + (k.val + 1) : ℕ) : ZMod p) = 0 := by
                rw [Nat.cast_add]; exact add_eq_zero_iff_eq_neg.mpr h2
              have hlt : (k'.val + 1) + (k.val + 1) < p := by
                have := k'.isLt; have := k.isLt; omega
              have hv := congrArg ZMod.val hsum0
              rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
              omega⟩
          refine ⟨r, hr, ?_⟩
          exact (Classical.choose_spec ((eta_bij_QRset hp2 r).mp hr)).2 k rfl |>.symm
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    rw [Finset.prod_const, hcard_QR, ← Complex.exp_sum]
    have hexp_arg : ∑ r ∈ QRset p, Complex.I * Real.pi * (r.val : ℝ) / p =
        Complex.I * Real.pi * (S_QR : ℝ) / p := by
      dsimp only [S_QR]
      rw [Nat.cast_sum, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_div]
    rw [hexp_arg]
    refine ⟨∏ r ∈ QRset p, (2 * Real.sin (Real.pi * (r.val : ℝ) / p)), ?_, ?_⟩
    · refine Finset.prod_pos (fun r hr => ?_)
      rw [QRset, Finset.mem_filter] at hr
      have hr0 : r ≠ 0 := by intro h; subst h; rw [quadraticChar_zero] at hr; omega
      have hr_pos : 0 < r.val := Nat.pos_of_ne_zero (fun h => hr0 ((ZMod.val_eq_zero r).mp h))
      have hr_lt : r.val < p := ZMod.val_lt r
      have hθ_pos : 0 < Real.pi * (r.val : ℝ) / p :=
        div_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr hr_pos)) (Nat.cast_pos.mpr hp.pos)
      have hθ_lt : Real.pi * (r.val : ℝ) / p < Real.pi := by
        rw [div_lt_iff₀ (Nat.cast_pos.mpr hp.pos)]
        have : (r.val : ℝ) < p := Nat.cast_lt.mpr hr_lt
        nlinarith [Real.pi_pos]
      exact mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt)
    · push_cast; rfl
  rcases hf1_polar with ⟨R1, hR1_pos, hf1_eq⟩
  -- Deduce R1 = √p from f1 * conj(f1) = p
  have hR1_eq : R1 = Real.sqrt p := by
    have hnorm_f1 : ‖f1 p‖ ^ 2 = (p : ℝ) := by
      have h1 : ((‖f1 p‖ ^ 2 : ℝ) : ℂ) = f1 p * starRingEnd ℂ (f1 p) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hnormSq] at h1
      exact_mod_cast h1
    have hnorm_rhs : ‖f1 p‖ = R1 := by
      rw [hf1_eq, norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hR1_pos.le]
      have hexp1 : ‖Complex.exp (Complex.I * Real.pi * (S_QR : ℝ) / p)‖ = 1 := by
        rw [show Complex.I * Real.pi * (S_QR : ℝ) / p =
          ((Real.pi * (S_QR : ℝ) / p : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [hexp1, mul_one]
    rw [hnorm_rhs] at hnorm_f1
    rw [← Real.sqrt_sq hR1_pos.le, hnorm_f1]
  -- Step 3: p ∣ S_QR and compute S_QR mod 2 in terms of N = #{k ∈ Icc 1 n : (k/p) = -1}
  have hp_dvd_SQR : p ∣ S_QR := by
    have hZ : (S_QR : ZMod p) = 0 := by
      dsimp only [S_QR]
      rw [Nat.cast_sum]
      have hcongr : ∑ r ∈ QRset p, (r.val : ZMod p) = ∑ r ∈ QRset p, r :=
        Finset.sum_congr rfl (fun r _ => ZMod.natCast_zmod_val r)
      rw [hcongr]
      have hbij : ∑ r ∈ QRset p, r = ∑ k : Fin n, (((k.val + 1) ^ 2 : ℕ) : ZMod p) := by
        refine (Finset.sum_bij (fun k _ => (((k.val + 1) ^ 2 : ℕ) : ZMod p)) ?_ ?_ ?_ ?_).symm
        · intro k _
          exact (eta_bij_QRset hp2 _).mpr ⟨k, rfl, fun k' hk' => by
            have hlt1 : k'.val + 1 < p := by have := k'.isLt; omega
            have hlt2 : k.val + 1 < p := by have := k.isLt; omega
            have hsq : (((k'.val + 1 : ℕ) : ZMod p)) ^ 2 = (((k.val + 1 : ℕ) : ZMod p)) ^ 2 := by
              rw [← Nat.cast_pow, ← Nat.cast_pow, hk']
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h2
            · have hv := congrArg ZMod.val h1
              rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
              exact Fin.ext (by omega)
            · have hsum0 : (((k'.val + 1) + (k.val + 1) : ℕ) : ZMod p) = 0 := by
                rw [Nat.cast_add]; exact add_eq_zero_iff_eq_neg.mpr h2
              have hlt : (k'.val + 1) + (k.val + 1) < p := by
                have := k'.isLt; have := k.isLt; omega
              have hv := congrArg ZMod.val hsum0
              rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
              omega⟩
        · intro a _ b _ h
          rcases (eta_bij_QRset hp2 (((b.val + 1) ^ 2 : ℕ) : ZMod p)).mp (by
            exact (eta_bij_QRset hp2 _).mpr ⟨b, rfl, fun c hc => by
              have hlt1 : c.val + 1 < p := by have := c.isLt; omega
              have hlt2 : b.val + 1 < p := by have := b.isLt; omega
              have hsq : (((c.val + 1 : ℕ) : ZMod p)) ^ 2 = (((b.val + 1 : ℕ) : ZMod p)) ^ 2 := by
                rw [← Nat.cast_pow, ← Nat.cast_pow, hc]
              rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h2
              · have hv := congrArg ZMod.val h1
                rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
                exact Fin.ext (by omega)
              · have hsum0 : (((c.val + 1) + (b.val + 1) : ℕ) : ZMod p) = 0 := by
                  rw [Nat.cast_add]; exact add_eq_zero_iff_eq_neg.mpr h2
                have hlt : (c.val + 1) + (b.val + 1) < p := by
                  have := c.isLt; have := b.isLt; omega
                have hv := congrArg ZMod.val hsum0
                rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
                omega⟩) with ⟨k0, -, hk0⟩
          rw [hk0 a h, hk0 b rfl]
        · intro r hr
          rcases (eta_bij_QRset hp2 r).mp hr with ⟨k, hk, -⟩
          exact ⟨k, Finset.mem_univ k, hk⟩
        · intro _ _; rfl
      rw [hbij, ← Nat.cast_sum]
      -- We know 6 * ∑ (k+1)^2 = n * (n+1) * p
      have hsum_sq : ∀ m : ℕ, 6 * (∑ k ∈ Finset.range m, (k + 1) ^ 2) = m * (m + 1) * (2 * m + 1) := by
        intro m; induction m with | zero => simp | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
      have h6 : 6 * (∑ k : Fin n, (k.val + 1) ^ 2) = n * (n + 1) * p := by
        rw [Fin.sum_univ_eq_sum_range (fun k => (k + 1) ^ 2), hsum_sq n]
        have : 2 * n + 1 = p := by omega
        rw [this]
      have hdvd : p ∣ ∑ k : Fin n, (k.val + 1) ^ 2 := by
        have hd6 : p ∣ 6 * (∑ k : Fin n, (k.val + 1) ^ 2) := ⟨n * (n + 1), by rw [h6]; ring⟩
        refine (hp.dvd_mul.mp hd6).resolve_left ?_
        intro h6p
        have hle := Nat.le_of_dvd (by norm_num) h6p
        have hcases : p = 4 ∨ p = 5 ∨ p = 6 := by omega
        rcases hcases with rfl | rfl | rfl
        · exact absurd hp (by norm_num)
        · norm_num at h6p
        · exact absurd hp (by norm_num)
      exact (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
    exact (ZMod.natCast_eq_zero_iff S_QR p).mp hZ
  -- Express S_QR via k ∈ Icc 1 n: either k ∈ QR or p - k ∈ QR
  let N : ℕ := ((Finset.Icc (1 : ℕ) n).filter (fun (k : ℕ) => legendreSym p (k : ℤ) = -1)).card
  have hSQR_eq : S_QR = ∑ k ∈ Finset.Icc (1 : ℕ) n, (if legendreSym p (k : ℤ) = 1 then k else p - k) := by
    dsimp only [S_QR]
    refine (Finset.sum_bij (s := Finset.Icc (1 : ℕ) n) (t := QRset p) (fun k _ => if legendreSym p (k : ℤ) = 1 then (k : ZMod p) else ((p - k : ℕ) : ZMod p))
      ?_ ?_ ?_ ?_).symm
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [QRset, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      split_ifs with h1
      · simpa [legendreSym] using h1
      · have hk0 : (k : ZMod p) ≠ 0 := by
          intro h0; have := congrArg ZMod.val h0
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this; omega
        have hk_neg : quadraticChar (ZMod p) (k : ZMod p) = -1 := by
          rcases quadraticChar_dichotomy hk0 with h | h
          · exact absurd (by simpa [legendreSym] using h) h1
          · exact h
        have hsub : ((p - k : ℕ) : ZMod p) = -(k : ZMod p) := by
          rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
        rw [hsub, ← neg_one_mul, map_mul, hneg1_qc, hk_neg]; ring
    · intro a ha b hb h
      rw [Finset.mem_Icc] at ha hb
      split_ifs at h with h1 h2 h2
      · have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; exact hv
      · have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; omega
      · have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; omega
      · have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; omega
    · intro r hr
      rw [QRset, Finset.mem_filter] at hr
      have hr0 : r ≠ 0 := by intro h; subst h; rw [quadraticChar_zero] at hr; omega
      have hr_pos : 1 ≤ r.val := Nat.pos_of_ne_zero (fun h => hr0 ((ZMod.val_eq_zero r).mp h))
      have hr_lt : r.val < p := ZMod.val_lt r
      by_cases hle : r.val ≤ n
      · refine ⟨r.val, Finset.mem_Icc.mpr ⟨hr_pos, hle⟩, ?_⟩
        have h1 : legendreSym p (r.val : ℤ) = 1 := by
          simp only [legendreSym, Int.cast_natCast, ZMod.natCast_zmod_val]; exact hr.2
        rw [if_pos h1, ZMod.natCast_zmod_val]
      · refine ⟨p - r.val, Finset.mem_Icc.mpr (by omega), ?_⟩
        have hneg : legendreSym p ((p - r.val : ℕ) : ℤ) = -1 := by
          simp only [legendreSym, Int.cast_natCast]
          rw [Nat.cast_sub hr_lt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val,
            ← neg_one_mul, map_mul, hneg1_qc, hr.2]; norm_num
        rw [if_neg (by omega), Nat.sub_sub_self hr_lt.le, ZMod.natCast_zmod_val]
    · intro k hk
      rw [Finset.mem_Icc] at hk
      split_ifs
      · exact (ZMod.val_natCast_of_lt (by omega)).symm
      · exact (ZMod.val_natCast_of_lt (by omega)).symm
  -- Compute S_QR mod 2: S_QR ≡ N + n*(n+1)/2 (mod 2)
  have hSQR_mod2 : S_QR % 2 = (N + n * (n + 1) / 2) % 2 := by
    have hZ2 : (S_QR : ZMod 2) = ((N + n * (n + 1) / 2 : ℕ) : ZMod 2) := by
      rw [hSQR_eq, Nat.cast_sum]
      have hterm : ∀ k ∈ Finset.Icc (1 : ℕ) n,
          ((if legendreSym p (k : ℤ) = 1 then k else p - k : ℕ) : ZMod 2) =
            (k : ZMod 2) + (if legendreSym p (k : ℤ) = -1 then (1 : ZMod 2) else 0) := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        have hk0 : (k : ZMod p) ≠ 0 := by
          intro h0; have := congrArg ZMod.val h0
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this; omega
        have hp_odd : (p : ZMod 2) = 1 := by
          have : p % 2 = 1 := by omega
          exact (ZMod.natCast_eq_natCast_iff p 1 2).mpr this
        rcases quadraticChar_dichotomy hk0 with h1 | h1
        · have hleg : legendreSym p k = 1 := by simpa [legendreSym] using h1
          rw [if_pos hleg, if_neg (by omega), add_zero]
        · have hleg : legendreSym p k = -1 := by simpa [legendreSym] using h1
          rw [if_neg (by omega), if_pos hleg, Nat.cast_sub (by omega), hp_odd]
          -- In ZMod 2, 1 - k = k + 1
          have hsub2 : ∀ x : ZMod 2, 1 - x = x + 1 := by decide
          exact hsub2 (k : ZMod 2)
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hsum_k : ∑ k ∈ Finset.Icc (1 : ℕ) n, (k : ZMod 2) = ((n * (n + 1) / 2 : ℕ) : ZMod 2) := by
        rw [← Nat.cast_sum]
        have hgauss : ∀ m : ℕ, ∑ k ∈ Finset.Icc (1 : ℕ) m, k = m * (m + 1) / 2 := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_Icc_succ_top (by omega), ih]
            have hdiv : 2 ∣ m * (m + 1) := Nat.even_mul_succ_self m |>.two_dvd
            have hdiv2 : 2 ∣ (m + 1) * (m + 1 + 1) := Nat.even_mul_succ_self (m + 1) |>.two_dvd
            have h2 : 2 * (m * (m + 1) / 2 + (m + 1)) = 2 * ((m + 1) * (m + 1 + 1) / 2) := by
              rw [mul_add, Nat.mul_div_cancel' hdiv, Nat.mul_div_cancel' hdiv2]; ring
            exact Nat.eq_of_mul_eq_mul_left two_pos h2
        rw [hgauss n]
      have hsum_N : ∑ k ∈ Finset.Icc (1 : ℕ) n, (if legendreSym p (k : ℤ) = -1 then (1 : ZMod 2) else 0) = (N : ZMod 2) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsum_k, hsum_N, Nat.cast_add, add_comm]
    exact (ZMod.natCast_eq_natCast_iff _ _ 2).mp hZ2
  -- Relate N mod 2 to ((h p + 1) / 2).toNat mod 2
  have hN_mod2 : N % 2 = ((OMA.S_mo_310443.h p + 1) / 2).toNat % 2 := by
    have ⟨_, hh_mul, _⟩ := h_identities hp3 hmod
    have hh_pos := h_pos hp3 hmod
    have hS_eq : ∑ k ∈ Finset.Icc (1 : ℕ) n, legendreSym p (k : ℤ) = (n : ℤ) - 2 * (N : ℤ) := by
      have hterm : ∀ k ∈ Finset.Icc (1 : ℕ) n,
          legendreSym p (k : ℤ) = 1 - 2 * (if legendreSym p (k : ℤ) = -1 then (1 : ℤ) else 0) := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        have hk0 : (k : ZMod p) ≠ 0 := by
          intro h0; have := congrArg ZMod.val h0
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this; omega
        rcases quadraticChar_dichotomy hk0 with h1 | h1
        · have hleg : legendreSym p (k : ℤ) = 1 := by simpa [legendreSym] using h1
          rw [hleg, if_neg (by omega)]; norm_num
        · have hleg : legendreSym p (k : ℤ) = -1 := by simpa [legendreSym] using h1
          rw [hleg, if_pos rfl]; norm_num
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
        nsmul_eq_mul, mul_one, ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const,
        nsmul_eq_mul, mul_one]
      have hcard_n : n + 1 - 1 = n := by omega
      rw [hcard_n]
    change OMA.S_mo_310443.h p * (2 - legendreSym p 2) = ∑ k ∈ Finset.Icc 1 n, legendreSym p k at hh_mul
    rw [hS_eq] at hh_mul
    by_cases h8 : p % 8 = 3
    · have h2 : legendreSym p 2 = -1 := by
        exact legendreSym_two_eq_neg_one hp2 (Or.inl h8)
      rw [h2] at hh_mul
      omega
    · have h2 : legendreSym p 2 = 1 := by
        exact legendreSym_two_eq_one hp2 (Or.inr (by omega))
      rw [h2] at hh_mul
      omega
  -- Combine: (-I)^n * exp(I * π * (S_QR / p)) = (-1)^N * I = (-1)^((h p + 1)/2).toNat * I!
  rcases hp_dvd_SQR with ⟨m, hm⟩
  have hm_mod2 : m % 2 = (N + (n + 1) / 2) % 2 := by
    have hp_odd : p % 2 = 1 := by omega
    have h1 : (p * m) % 2 = m % 2 := by rw [Nat.mul_mod, hp_odd, one_mul, Nat.mod_mod]
    have hnn : (n * (n + 1) / 2) % 2 = ((n + 1) / 2) % 2 := by
      have hn_odd : n % 2 = 1 := by omega
      have hdiv : 2 ∣ n + 1 := by omega
      rw [Nat.mul_div_assoc n hdiv, Nat.mul_mod, hn_odd, one_mul, Nat.mod_mod]
    omega
  have hexp_val : Complex.exp (Complex.I * Real.pi * (S_QR : ℝ) / p) = (-1 : ℂ) ^ m := by
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have harg : Complex.I * Real.pi * (S_QR : ℝ) / p = (m : ℕ) * (Real.pi * Complex.I) := by
      rw [hm]; push_cast; field_simp [hp0]
    rw [harg, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  have hnegI_pow : (-Complex.I) ^ n = (-1 : ℂ) ^ ((n + 1) / 2) * Complex.I := by
    have hn_eq : n = 2 * ((n - 1) / 2) + 1 := by omega
    have hn1 : (n + 1) / 2 = (n - 1) / 2 + 1 := by omega
    calc (-Complex.I) ^ n = (-Complex.I) ^ (2 * ((n - 1) / 2) + 1) := congrArg ((-Complex.I) ^ ·) hn_eq
      _ = ((-Complex.I) ^ 2) ^ ((n - 1) / 2) * (-Complex.I) := by rw [pow_succ, pow_mul]
      _ = (-1 : ℂ) ^ ((n - 1) / 2) * (-Complex.I) := by rw [neg_sq, Complex.I_sq]
      _ = (-1 : ℂ) ^ ((n - 1) / 2 + 1) * Complex.I := by rw [pow_succ]; ring
      _ = (-1 : ℂ) ^ ((n + 1) / 2) * Complex.I := by rw [hn1]
  rw [hf1_eq, hR1_eq, hexp_val, hnegI_pow]
  have hsign : (-1 : ℂ) ^ ((n + 1) / 2) * (-1 : ℂ) ^ m =
      (-1 : ℂ) ^ ((OMA.S_mo_310443.h p + 1) / 2).toNat := by
    rw [← pow_add]
    have hpar : ((n + 1) / 2 + m) % 2 = ((OMA.S_mo_310443.h p + 1) / 2).toNat % 2 := by omega
    rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := ((OMA.S_mo_310443.h p + 1) / 2).toNat), hpar]
  calc (Real.sqrt p : ℂ) * ((-1 : ℂ) ^ ((n + 1) / 2) * Complex.I) * (-1 : ℂ) ^ m
      = ((-1 : ℂ) ^ ((n + 1) / 2) * (-1 : ℂ) ^ m) * Complex.I * (Real.sqrt p : ℂ) := by ring
    _ = (-1 : ℂ) ^ ((OMA.S_mo_310443.h p + 1) / 2).toNat * Complex.I * (Real.sqrt p : ℂ) := by rw [hsign]

end Module2C

-- ============================================================================
-- MODULE 2D: Exact det M_p^+ and det M_p (mod p) for ALL Primes p > 3
-- ============================================================================

section Module2D

variable {p : ℕ} [Fact p.Prime]

/-- Target sign for `mo-310443`. -/
def targetSign (p : ℕ) [Fact p.Prime] : ℤ :=
  if p % 4 = 1 then (-1) ^ ((p - 1) / 4) else (-1) ^ ((OMA.S_mo_310443.h p - 1) / 2).toNat

/-- Exact evaluation of `(Mplus p).det` AND `(M p).det ≡ targetSign p (mod p)` for all primes `p > 3`. -/
theorem det_Mplus_and_M_mod_p (hp3 : 3 < p) :
    (OMA.S_mo_310443.Mplus p).det = 2 ^ ((p - 1) / 2) * targetSign p ∧
      (p : ℤ) ∣ (targetSign p - (OMA.S_mo_310443.M p).det) := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  let n := (p - 1) / 2
  -- Euler's criterion: p ∣ (2^n - legendreSym p 2)
  have heuler2 : (p : ℤ) ∣ (2 ^ n - legendreSym p 2) := by
    have hZ : ((2 ^ n : ℤ) : ZMod p) = (legendreSym p 2 : ZMod p) := by
      have h := legendreSym.eq_pow p (2 : ℤ)
      have hdiv : p / 2 = n := by dsimp [n]; omega
      rw [hdiv] at h
      simpa using h.symm
    have hsub : (((2 ^ n - legendreSym p 2 : ℤ)) : ZMod p) = 0 := by
      rw [Int.cast_sub, hZ, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hsub
  by_cases h4 : p % 4 = 1
  · -- Case p ≡ 1 (mod 4)
    have htarget : targetSign p = (-1 : ℤ) ^ ((p - 1) / 4) := by simp [targetSign, h4]
    rw [htarget]
    have hlegm1 : legendreSym p (-1) = 1 := by
      rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_one_mod_four h4]
    have hτ2 : (gaussSum p) ^ 2 = (p : ℂ) := by
      rw [gaussSum_sq hp2, hlegm1]; simp
    have hτn : (gaussSum p) ^ n = (p : ℂ) ^ ((p - 1) / 4) := by
      have hn : n = 2 * ((p - 1) / 4) := by omega
      rw [hn, pow_mul, hτ2]
    have hneg1_n : (-1 : ℂ) ^ n = 1 := by
      have hn : n = 2 * ((p - 1) / 4) := by omega
      rw [hn, pow_mul]; norm_num
    have hVconj : starRingEnd ℂ (Veta p) = (-1 : ℂ) ^ ((p - 1) / 4) * Veta p := by
      rw [conj_Veta hp3]
      have hpar : (n * (n - 1) / 2) % 2 = ((p - 1) / 4) % 2 := by
        have hn : n = 2 * ((p - 1) / 4) := by omega
        have hdiv : 2 ∣ n := by omega
        have h1 : n * (n - 1) / 2 = (n / 2) * (n - 1) := (Nat.div_mul_right_comm hdiv (n - 1)).symm
        have hn2 : n / 2 = (p - 1) / 4 := by omega
        have hn1_odd : (n - 1) % 2 = 1 := by omega
        rw [h1, hn2, Nat.mul_mod, hn1_odd, mul_one, Nat.mod_mod]
      rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := (p - 1) / 4), hpar]
    have hV2 : Veta p * Veta p = (-1 : ℂ) ^ ((p - 1) / 4) * (Veta p * starRingEnd ℂ (Veta p)) := by
      rw [hVconj]
      have hsq : (-1 : ℂ) ^ ((p - 1) / 4) * (-1 : ℂ) ^ ((p - 1) / 4) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc Veta p * Veta p = 1 * (Veta p * Veta p) := (one_mul _).symm
        _ = ((-1 : ℂ) ^ ((p - 1) / 4) * (-1 : ℂ) ^ ((p - 1) / 4)) * (Veta p * Veta p) := by rw [hsq]
        _ = (-1 : ℂ) ^ ((p - 1) / 4) * (Veta p * ((-1 : ℂ) ^ ((p - 1) / 4) * Veta p)) := by ring
    have ⟨hf1_real, hf1_V⟩ := f1_and_normSq_Veta_mod4_eq_1 h4
    have hp_ne : (p : ℂ) ^ ((p - 1) / 4) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
    constructor
    · -- Exact det Mplus p
      have hC : ((OMA.S_mo_310443.Mplus p).det : ℂ) = ((2 ^ n * (-1 : ℤ) ^ ((p - 1) / 4) : ℤ) : ℂ) := by
        rw [det_Mplus_factored hp2, det_A0_eq hp3, det_Bp_eq]
        change (2 / gaussSum p) ^ n * Veta p * ((-1 : ℂ) ^ n * f1 p * Veta p) = _
        rw [div_pow, hτn, hneg1_n]
        have hmul : (2 : ℂ) ^ n / (p : ℂ) ^ ((p - 1) / 4) * Veta p * (1 * f1 p * Veta p) =
            (2 : ℂ) ^ n / (p : ℂ) ^ ((p - 1) / 4) * (f1 p * (Veta p * Veta p)) := by ring
        rw [hmul, hV2]
        have hmul2 : f1 p * ((-1 : ℂ) ^ ((p - 1) / 4) * (Veta p * starRingEnd ℂ (Veta p))) =
            (-1 : ℂ) ^ ((p - 1) / 4) * (f1 p * (Veta p * starRingEnd ℂ (Veta p))) := by ring
        rw [hmul2, hf1_V]
        push_cast
        field_simp [hp_ne]
      exact_mod_cast hC
    · -- det M p ≡ (-1)^((p-1)/4) (mod p)
      have htilde : (tildeM_mat p).det = ((2 ^ n : ℤ) : ℂ) := by
        rw [det_tildeM_factored hp2, det_A0_eq hp3, det_Bm_eq]
        change (2 / gaussSum p) ^ n * Veta p * ((-1 : ℂ) ^ n * starRingEnd ℂ (f1 p) * starRingEnd ℂ (Veta p)) = _
        rw [div_pow, hτn, hneg1_n, hf1_real]
        have hmul : (2 : ℂ) ^ n / (p : ℂ) ^ ((p - 1) / 4) * Veta p * (1 * f1 p * starRingEnd ℂ (Veta p)) =
            (2 : ℂ) ^ n / (p : ℂ) ^ ((p - 1) / 4) * (f1 p * (Veta p * starRingEnd ℂ (Veta p))) := by ring
        rw [hmul, hf1_V]
        push_cast
        field_simp [hp_ne]
      have hdvd1 := det_M_mod_p_of_tildeM hp2 (2 ^ n) htilde
      have hleg2_eq : legendreSym p 2 = (-1 : ℤ) ^ ((p - 1) / 4) := by
        by_cases h8 : p % 8 = 1
        · rw [legendreSym_two_eq_one hp2 (Or.inl h8)]
          have hev : ((p - 1) / 4) % 2 = 0 := by omega
          rw [neg_one_pow_eq_pow_mod_two, hev, pow_zero]
        · rw [legendreSym_two_eq_neg_one hp2 (Or.inr (by omega))]
          have hodd4 : ((p - 1) / 4) % 2 = 1 := by omega
          rw [neg_one_pow_eq_pow_mod_two, hodd4, pow_one]
      rw [← hleg2_eq]
      have hdiff : legendreSym p 2 - (OMA.S_mo_310443.M p).det =
          (2 ^ n - (OMA.S_mo_310443.M p).det) - (2 ^ n - legendreSym p 2) := by ring
      rw [hdiff]
      exact dvd_sub hdvd1 heuler2
  · -- Case p ≡ 3 (mod 4)
    have hmod : p % 4 = 3 := by omega
    have htarget : targetSign p = (-1 : ℤ) ^ ((OMA.S_mo_310443.h p - 1) / 2).toNat := by
      simp [targetSign, h4]
    rw [htarget]
    have hh_pos := h_pos hp3 hmod
    have hτ := gaussSum_eq_I_mul_sqrt hmod
    have hf1 := f1_eq_mod4_eq_3 hp3 hmod
    have hVnorm := normSq_Veta_mod4_eq_3 hmod
    have hneg1_n : (-1 : ℂ) ^ n = -1 := by
      have hn_odd : n % 2 = 1 := by omega
      rw [neg_one_pow_eq_pow_mod_two, hn_odd, pow_one]
    have hτn : (gaussSum p) ^ n =
        (-1 : ℂ) ^ ((p - 3) / 4) * Complex.I * (p : ℂ) ^ ((p - 3) / 4) * (Real.sqrt p : ℂ) := by
      rw [hτ, mul_pow]
      have hn_eq : n = 2 * ((p - 3) / 4) + 1 := by omega
      rw [hn_eq, pow_succ Complex.I, pow_mul, Complex.I_sq,
        pow_succ (Real.sqrt p : ℂ), pow_mul, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p),
        Complex.ofReal_natCast]
      ring
    have hVconj : starRingEnd ℂ (Veta p) = (-1 : ℂ) ^ ((p - 3) / 4) * Veta p := by
      rw [conj_Veta hp3]
      have hpar : (n * (n - 1) / 2) % 2 = ((p - 3) / 4) % 2 := by
        have hdiv : 2 ∣ n - 1 := by omega
        have h1 : n * (n - 1) / 2 = n * ((n - 1) / 2) := Nat.mul_div_assoc n hdiv
        have hn1 : (n - 1) / 2 = (p - 3) / 4 := by omega
        have hn_odd : n % 2 = 1 := by omega
        rw [h1, hn1, Nat.mul_mod, hn_odd, one_mul, Nat.mod_mod]
      rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := (p - 3) / 4), hpar]
    have hV2 : Veta p * Veta p = (-1 : ℂ) ^ ((p - 3) / 4) * (p : ℂ) ^ ((p - 3) / 4) := by
      have hsq : (-1 : ℂ) ^ ((p - 3) / 4) * (-1 : ℂ) ^ ((p - 3) / 4) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc Veta p * Veta p = 1 * (Veta p * Veta p) := (one_mul _).symm
        _ = ((-1 : ℂ) ^ ((p - 3) / 4) * (-1 : ℂ) ^ ((p - 3) / 4)) * (Veta p * Veta p) := by rw [hsq]
        _ = (-1 : ℂ) ^ ((p - 3) / 4) * (Veta p * ((-1 : ℂ) ^ ((p - 3) / 4) * Veta p)) := by ring
        _ = (-1 : ℂ) ^ ((p - 3) / 4) * (Veta p * starRingEnd ℂ (Veta p)) := by rw [← hVconj]
        _ = (-1 : ℂ) ^ ((p - 3) / 4) * (p : ℂ) ^ ((p - 3) / 4) := by rw [hVnorm]
    have hhp1 : ((OMA.S_mo_310443.h p + 1) / 2).toNat = ((OMA.S_mo_310443.h p - 1) / 2).toNat + 1 := by
      omega
    have hsign_f1 : (-1 : ℂ) ^ ((OMA.S_mo_310443.h p + 1) / 2).toNat =
        -((-1 : ℂ) ^ ((OMA.S_mo_310443.h p - 1) / 2).toNat) := by
      rw [hhp1, pow_succ]; ring
    have hden_ne : (-1 : ℂ) ^ ((p - 3) / 4) * Complex.I * (p : ℂ) ^ ((p - 3) / 4) * (Real.sqrt p : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) Complex.I_ne_zero)
        (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)))
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp.pos)).ne')
    constructor
    · -- Exact det Mplus p
      have hC : ((OMA.S_mo_310443.Mplus p).det : ℂ) =
          ((2 ^ n * (-1 : ℤ) ^ ((OMA.S_mo_310443.h p - 1) / 2).toNat : ℤ) : ℂ) := by
        rw [det_Mplus_factored hp2, det_A0_eq hp3, det_Bp_eq]
        change (2 / gaussSum p) ^ n * Veta p * ((-1 : ℂ) ^ n * f1 p * Veta p) = _
        rw [div_pow, hτn, hneg1_n, hf1, hsign_f1]
        have hmul : (2 : ℂ) ^ n / ((-1 : ℂ) ^ ((p - 3) / 4) * Complex.I * (p : ℂ) ^ ((p - 3) / 4) * (Real.sqrt p : ℂ)) *
            Veta p * (-1 * (-(-1 : ℂ) ^ ((OMA.S_mo_310443.h p - 1) / 2).toNat * Complex.I * (Real.sqrt p : ℂ)) * Veta p) =
            (2 : ℂ) ^ n / ((-1 : ℂ) ^ ((p - 3) / 4) * Complex.I * (p : ℂ) ^ ((p - 3) / 4) * (Real.sqrt p : ℂ)) *
            ((-1 : ℂ) ^ ((OMA.S_mo_310443.h p - 1) / 2).toNat * Complex.I * (Real.sqrt p : ℂ) * (Veta p * Veta p)) := by ring
        rw [hmul, hV2]
        simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
        have h1ne : (-1 : ℂ) ^ ((p - 3) / 4) ≠ 0 := pow_ne_zero _ (by norm_num)
        have hpne : (p : ℂ) ^ ((p - 3) / 4) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
        have hsqrtne : (Real.sqrt p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp.pos)).ne'
        field_simp [h1ne, Complex.I_ne_zero, hpne, hsqrtne]
      exact_mod_cast hC
    · -- det M p ≡ (-1)^((h p - 1)/2).toNat (mod p)
      have hleg2_eq : legendreSym p 2 = -((-1 : ℤ) ^ ((p - 3) / 4)) := by
        by_cases h8 : p % 8 = 3
        · rw [legendreSym_two_eq_neg_one hp2 (Or.inl h8)]
          have hev : ((p - 3) / 4) % 2 = 0 := by omega
          rw [neg_one_pow_eq_pow_mod_two, hev, pow_zero]
        · rw [legendreSym_two_eq_one hp2 (Or.inr (by omega))]
          have hodd4 : ((p - 3) / 4) % 2 = 1 := by omega
          rw [neg_one_pow_eq_pow_mod_two, hodd4, pow_one]; norm_num
      have hf1_conj : starRingEnd ℂ (f1 p) = -f1 p := by
        rw [hf1]
        simp only [map_mul, map_pow, map_neg, map_one, Complex.conj_I, Complex.conj_ofReal]
        ring
      have htilde : (tildeM_mat p).det =
          ((legendreSym p 2 * 2 ^ n * (-1 : ℤ) ^ ((OMA.S_mo_310443.h p - 1) / 2).toNat : ℤ) : ℂ) := by
        rw [det_tildeM_factored hp2, det_A0_eq hp3, det_Bm_eq]
        change (2 / gaussSum p) ^ n * Veta p * ((-1 : ℂ) ^ n * starRingEnd ℂ (f1 p) * starRingEnd ℂ (Veta p)) = _
        rw [div_pow, hτn, hneg1_n, hf1_conj, hf1, hsign_f1]
        have hmul : (2 : ℂ) ^ n / ((-1 : ℂ) ^ ((p - 3) / 4) * Complex.I * (p : ℂ) ^ ((p - 3) / 4) * (Real.sqrt p : ℂ)) *
            Veta p * (-1 * -(-(-1 : ℂ) ^ ((OMA.S_mo_310443.h p - 1) / 2).toNat * Complex.I * (Real.sqrt p : ℂ)) * starRingEnd ℂ (Veta p)) =
            -((2 : ℂ) ^ n / ((-1 : ℂ) ^ ((p - 3) / 4) * Complex.I * (p : ℂ) ^ ((p - 3) / 4) * (Real.sqrt p : ℂ)) *
              ((-1 : ℂ) ^ ((OMA.S_mo_310443.h p - 1) / 2).toNat * Complex.I * (Real.sqrt p : ℂ) * (Veta p * starRingEnd ℂ (Veta p)))) := by ring
        rw [hmul, hVnorm, hleg2_eq]
        have hsq : (-1 : ℂ) ^ ((p - 3) / 4) * (-1 : ℂ) ^ ((p - 3) / 4) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
        have h1ne : (-1 : ℂ) ^ ((p - 3) / 4) ≠ 0 := pow_ne_zero _ (by norm_num)
        have hpne : (p : ℂ) ^ ((p - 3) / 4) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
        have hsqrtne : (Real.sqrt p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp.pos)).ne'
        field_simp [h1ne, Complex.I_ne_zero, hpne, hsqrtne]
        rcases neg_one_pow_eq_or ℂ ((p - 3) / 4) with h | h <;> rw [h] <;> ring
      have hdvd1 := det_M_mod_p_of_tildeM hp2
        (legendreSym p 2 * 2 ^ n * (-1 : ℤ) ^ ((OMA.S_mo_310443.h p - 1) / 2).toNat) htilde
      have hleg2_sq : legendreSym p 2 * legendreSym p 2 = 1 := by
        have : legendreSym p 2 = 1 ∨ legendreSym p 2 = -1 := by
          rw [hleg2_eq]; rcases neg_one_pow_eq_or ℤ ((p - 3) / 4) with h | h <;> simp [h]
        rcases this with h | h <;> simp [h]
      have hdiff : (-1 : ℤ) ^ ((OMA.S_mo_310443.h p - 1) / 2).toNat - (OMA.S_mo_310443.M p).det =
          (legendreSym p 2 * 2 ^ n * (-1 : ℤ) ^ ((OMA.S_mo_310443.h p - 1) / 2).toNat - (OMA.S_mo_310443.M p).det) -
          legendreSym p 2 * (-1 : ℤ) ^ ((OMA.S_mo_310443.h p - 1) / 2).toNat * (2 ^ n - legendreSym p 2) := by
        linear_combination -((-1 : ℤ) ^ ((OMA.S_mo_310443.h p - 1) / 2).toNat * hleg2_sq)
      rw [hdiff]
      exact dvd_sub hdvd1 (dvd_mul_of_dvd_right heuler2 _)

end Module2D


-- ============================================================================
-- MODULE 3A: Cyclotomic Unit Toolkit in ℤ[ζ_p]
-- ============================================================================

section Module3A

variable {p : ℕ} [Fact p.Prime]

/-- `zeta p ^ a ∈ Algebra.adjoin ℤ {zeta p}` for ANY integer `a : ℤ`. -/
lemma zeta_zpow_mem_adjoin (a : ℤ) :
    (zeta p) ^ a ∈ Algebra.adjoin ℤ ({zeta p} : Set ℂ) := by
  have hp : p.Prime := Fact.out
  have hmod : a ≡ ((a % (p : ℤ)).toNat : ℤ) [ZMOD p] := by
    have hnn : 0 ≤ a % (p : ℤ) := Int.emod_nonneg a (Nat.cast_ne_zero.mpr hp.ne_zero)
    rw [Int.toNat_of_nonneg hnn]
    exact (Int.mod_modEq a p).symm
  rw [zeta_zpow_mod _ _ hmod, zpow_natCast]
  exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) _

/-- For any integers `a, b` not divisible by `p`, `(1 - ζ^a) / (1 - ζ^b) ∈ ℤ[ζ_p]`. -/
lemma one_sub_zeta_div_mem_adjoin (ha : ¬ (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b) :
    (1 - (zeta p) ^ a) / (1 - (zeta p) ^ b) ∈ Algebra.adjoin ℤ ({zeta p} : Set ℂ) := by
  have hp : p.Prime := Fact.out
  have hbZ : (b : ZMod p) ≠ 0 := by
    intro h0; exact hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp h0)
  let m : ℕ := ((a : ZMod p) * (b : ZMod p)⁻¹).val
  have hbm : b * (m : ℤ) ≡ a [ZMOD p] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    dsimp only [m]
    rw [ZMod.natCast_zmod_val, mul_comm (b : ZMod p), mul_assoc, inv_mul_cancel₀ hbZ, mul_one]
  have hpow : (zeta p) ^ a = ((zeta p) ^ b) ^ m := by
    rw [← zpow_natCast, ← _root_.zpow_mul, zeta_zpow_mod _ _ hbm]
  have hden_ne : 1 - (zeta p) ^ b ≠ 0 := by
    intro h0
    have h1 : (zeta p) ^ b = 1 := by linear_combination -h0
    exact hb ((zeta_zpow_eq_one_iff b).mp h1)
  have hgeom : (1 - (zeta p) ^ a) / (1 - (zeta p) ^ b) = ∑ t ∈ Finset.range m, ((zeta p) ^ b) ^ t := by
    rw [hpow, div_eq_iff hden_ne]
    have hg := geom_sum_mul ((zeta p) ^ b) m
    linear_combination hg
  rw [hgeom]
  refine Subalgebra.sum_mem _ (fun t _ => Subalgebra.pow_mem _ (zeta_zpow_mem_adjoin b) t)

/-- For odd prime `p` and `p ∤ a`, both `1 + ζ^a` and `(1 + ζ^a)⁻¹` lie in `ℤ[ζ_p]`. -/
lemma one_add_zeta_mem_adjoin (a : ℤ) :
    1 + (zeta p) ^ a ∈ Algebra.adjoin ℤ ({zeta p} : Set ℂ) :=
  Subalgebra.add_mem _ (Subalgebra.one_mem _) (zeta_zpow_mem_adjoin a)

lemma one_add_zeta_ne_zero (hp2 : p ≠ 2) {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    1 + (zeta p) ^ a ≠ 0 := by
  have hp : p.Prime := Fact.out
  intro h0
  have h1 : (zeta p) ^ a = -1 := by linear_combination h0
  have h2 : (zeta p) ^ (2 * a) = 1 := by
    rw [mul_comm, _root_.zpow_mul, h1]; norm_num
  have hd2a : (p : ℤ) ∣ 2 * a := (zeta_zpow_eq_one_iff (2 * a)).mp h2
  have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  rcases hp_int.dvd_or_dvd hd2a with h2p | hap
  · have hle := Int.le_of_dvd (by norm_num) h2p
    have := hp.two_le; omega
  · exact ha hap

lemma one_add_zeta_inv_mem_adjoin (hp2 : p ≠ 2) {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    (1 + (zeta p) ^ a)⁻¹ ∈ Algebra.adjoin ℤ ({zeta p} : Set ℂ) := by
  have hp : p.Prime := Fact.out
  have h2a : ¬ (p : ℤ) ∣ 2 * a := by
    intro hd
    have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    rcases hp_int.dvd_or_dvd hd with h2p | hap
    · have hle := Int.le_of_dvd (by norm_num) h2p
      have := hp.two_le; omega
    · exact ha hap
  have hden_ne : 1 - (zeta p) ^ (2 * a) ≠ 0 := by
    intro h0; exact h2a ((zeta_zpow_eq_one_iff (2 * a)).mp (by linear_combination -h0))
  have h1_ne : 1 + (zeta p) ^ a ≠ 0 := one_add_zeta_ne_zero hp2 ha
  have heq : (1 + (zeta p) ^ a)⁻¹ = (1 - (zeta p) ^ a) / (1 - (zeta p) ^ (2 * a)) := by
    rw [inv_eq_one_div, div_eq_div_iff h1_ne hden_ne]
    have hsq : (zeta p) ^ (2 * a) = ((zeta p) ^ a) ^ 2 := by
      rw [mul_comm, _root_.zpow_mul]; norm_cast
    rw [hsq]; ring
  rw [heq]
  exact one_sub_zeta_div_mem_adjoin ha h2a

/-- Equal-count ratio lemma: if `s` and `t` have the same cardinality and all exponents
`f x` (`x ∈ s`) and `g y` (`y ∈ t`) are not divisible by `p`, then
`(∏ x ∈ s, (1 - ζ^(f x))) / (∏ y ∈ t, (1 - ζ^(g y))) ∈ ℤ[ζ_p]`. -/
lemma prod_one_sub_zeta_div_mem_adjoin {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → ℤ) (g : β → ℤ)
    (hcard : s.card = t.card)
    (hf : ∀ x ∈ s, ¬ (p : ℤ) ∣ f x)
    (hg : ∀ y ∈ t, ¬ (p : ℤ) ∣ g y) :
    (∏ x ∈ s, (1 - (zeta p) ^ (f x))) / (∏ y ∈ t, (1 - (zeta p) ^ (g y))) ∈
      Algebra.adjoin ℤ ({zeta p} : Set ℂ) := by
  have hcard' : Fintype.card s = Fintype.card t := by simpa using hcard
  let e : s ≃ t := Fintype.equivOfCardEq hcard'
  have hnum : (∏ x ∈ s, (1 - (zeta p) ^ (f x))) = ∏ x : s, (1 - (zeta p) ^ (f x.1)) :=
    (Finset.prod_attach s (fun x => 1 - (zeta p) ^ (f x))).symm
  have hden : (∏ y ∈ t, (1 - (zeta p) ^ (g y))) = ∏ x : s, (1 - (zeta p) ^ (g (e x).1)) := by
    rw [← Finset.prod_attach t (fun y => 1 - (zeta p) ^ (g y))]
    exact (Equiv.prod_comp e (fun y : t => 1 - (zeta p) ^ (g y.1))).symm
  rw [hnum, hden, ← Finset.prod_div_distrib]
  refine Subalgebra.prod_mem _ (fun x _ => one_sub_zeta_div_mem_adjoin (hf x.1 x.2) (hg (e x).1 (e x).2))

end Module3A

-- ============================================================================
-- MODULE 3B: Cauchy Determinant Lemma 2.1
-- ============================================================================

section Module3B

/-- Cauchy determinant lemma:
`det [1 / (1 + u_i * v_j)] = (∏_{i < j} (u_i - u_j)(v_j - v_i)) / (∏_{i, j} (1 + u_i * v_j))`. -/
lemma det_cauchy_one_add : ∀ {m : ℕ} (u v : Fin m → ℂ),
    (∀ i j, 1 + u i * v j ≠ 0) →
    (Matrix.of fun i j => (1 + u i * v j)⁻¹).det =
      (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (u i - u j) * (v j - v i)) /
        (∏ i : Fin m, ∏ j : Fin m, (1 + u i * v j))
  | 0, u, v, _ => by simp
  | m + 1, u, v, hne => by
    let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.of fun i j => (1 + u i * v j)⁻¹
    -- Step 1: Subtract row 0 from rows 1..m (left-multiply by lower-triangular L1 with det 1)
    let L1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.of fun i k =>
      if k = i then 1 else if k = 0 then -1 else 0
    -- Step 2: Subtract (1 + u 0 * v 0)/(1 + u 0 * v j) times col 0 from col j (j ≥ 1)
    -- (right-multiply by upper-triangular R1 with det 1)
    let R1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.of fun k j =>
      if k = j then 1
      else if k = 0 then -(1 + u 0 * v 0) * (1 + u 0 * v j)⁻¹
      else 0
    have hL1_det : L1.det = 1 := by
      have htri : L1ᵀ.BlockTriangular id := by
        intro k i hki
        simp only [id_eq] at hki
        simp only [L1, Matrix.transpose_apply, Matrix.of_apply]
        have hk0 : k ≠ 0 := by intro h; subst h; exact absurd hki (not_lt.mpr (Fin.zero_le i))
        have hki' : k ≠ i := ne_of_gt hki
        rw [if_neg hki', if_neg hk0]
      rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular htri]
      simp [L1]
    have hR1_det : R1.det = 1 := by
      have htri : R1.BlockTriangular id := by
        intro k j hjk
        simp only [id_eq] at hjk
        simp only [R1, Matrix.of_apply]
        have hk0 : k ≠ 0 := by intro h; subst h; exact absurd hjk (not_lt.mpr (Fin.zero_le j))
        have hkj : k ≠ j := ne_of_gt hjk
        rw [if_neg hkj, if_neg hk0]
      rw [Matrix.det_of_isUpperTriangular htri]
      simp [R1]
    let B := L1 * A * R1
    have hB_det : B.det = A.det := by
      simp only [B, Matrix.det_mul, hL1_det, hR1_det, one_mul, mul_one]
    -- Compute entries of B = L1 * A * R1
    have hLA : ∀ i j, (L1 * A) i j = if i = 0 then A 0 j else A i j - A 0 j := by
      intro i j
      simp only [L1, Matrix.mul_apply, Matrix.of_apply]
      by_cases hi : i = 0
      · subst hi
        rw [if_pos rfl]
        rw [Finset.sum_eq_single (0 : Fin (m + 1))]
        · simp
        · intro k _ hk; simp [if_neg hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hi]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1)))]
        rw [if_neg (Ne.symm hi), if_pos rfl, neg_one_mul]
        have hrest : ∑ k ∈ Finset.univ.erase (0 : Fin (m + 1)),
            (if k = i then (1 : ℂ) else if k = 0 then -1 else 0) * A k j = A i j := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro k hk hki
            have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
            rw [if_neg hki, if_neg hk0, zero_mul]
          · intro h; exact absurd (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩) h
        rw [hrest]; ring
    have hB0 : ∀ j, B 0 j = if j = 0 then (1 + u 0 * v 0)⁻¹ else 0 := by
      intro j
      simp only [B, Matrix.mul_apply, hLA, ↓reduceIte, R1, Matrix.of_apply]
      by_cases hj : j = 0
      · subst hj
        rw [if_pos rfl]
        rw [Finset.sum_eq_single (0 : Fin (m + 1))]
        · simp [A]
        · intro k _ hk; rw [if_neg hk, if_neg hk, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hj]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1)))]
        rw [if_neg (Ne.symm hj), if_pos rfl]
        have hrest : ∑ k ∈ Finset.univ.erase (0 : Fin (m + 1)),
            A 0 k * (if k = j then (1 : ℂ) else if k = 0 then -(1 + u 0 * v 0) * (1 + u 0 * v j)⁻¹ else 0) = A 0 j := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro k hk hkj
            have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
            rw [if_neg hkj, if_neg hk0, mul_zero]
          · intro h; exact absurd (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) h
        rw [hrest]
        simp only [A, Matrix.of_apply]
        have h00 := hne 0 0
        have h0j := hne 0 j
        field_simp [h00, h0j]
        ring
    have hBsucc : ∀ (i j : Fin m),
        B i.succ j.succ =
          ((u 0 - u i.succ) * (1 + u i.succ * v 0)⁻¹) *
            ((v j.succ - v 0) * (1 + u 0 * v j.succ)⁻¹) *
            (1 + u i.succ * v j.succ)⁻¹ := by
      intro i j
      simp only [B, Matrix.mul_apply, hLA, Fin.succ_ne_zero, ↓reduceIte, R1, Matrix.of_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1)))]
      rw [if_neg (Fin.succ_ne_zero j).symm, if_pos rfl]
      have hrest : ∑ k ∈ Finset.univ.erase (0 : Fin (m + 1)),
          (A i.succ k - A 0 k) * (if k = j.succ then (1 : ℂ) else if k = 0 then -(1 + u 0 * v 0) * (1 + u 0 * v j.succ)⁻¹ else 0) =
          A i.succ j.succ - A 0 j.succ := by
        rw [Finset.sum_eq_single j.succ]
        · simp
        · intro k hk hkj
          have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
          rw [if_neg hkj, if_neg hk0, mul_zero]
        · intro h; exact absurd (Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, Finset.mem_univ _⟩) h
      rw [hrest]
      simp only [A, Matrix.of_apply]
      have h00 : 1 + u 0 * v 0 ≠ 0 := hne 0 0
      have hi0 : 1 + u i.succ * v 0 ≠ 0 := hne i.succ 0
      have h0j : 1 + u 0 * v j.succ ≠ 0 := hne 0 j.succ
      have hij : 1 + u i.succ * v j.succ ≠ 0 := hne i.succ j.succ
      have h00' : 1 + v 0 * u 0 ≠ 0 := by rwa [mul_comm]
      have hi0' : 1 + v 0 * u i.succ ≠ 0 := by rwa [mul_comm]
      have h0j' : 1 + v j.succ * u 0 ≠ 0 := by rwa [mul_comm]
      have hij' : 1 + v j.succ * u i.succ ≠ 0 := by rwa [mul_comm]
      simp only [inv_eq_one_div]
      field_simp [h00, hi0, h0j, hij, h00', hi0', h0j', hij']
      ring
    -- Expand B.det along row 0
    rw [← hB_det, Matrix.det_succ_row_zero]
    rw [Finset.sum_eq_single (0 : Fin (m + 1))]
    · simp only [Fin.val_zero, pow_zero, one_mul, hB0, ↓reduceIte]
      -- Factor B.submatrix Fin.succ Fin.succ = diag(rowFac) * A' * diag(colFac)
      let rowFac : Fin m → ℂ := fun i => (u 0 - u i.succ) * (1 + u i.succ * v 0)⁻¹
      let colFac : Fin m → ℂ := fun j => (v j.succ - v 0) * (1 + u 0 * v j.succ)⁻¹
      let A' : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j => (1 + u i.succ * v j.succ)⁻¹
      have hsub : B.submatrix Fin.succ Fin.succ =
          Matrix.diagonal rowFac * A' * Matrix.diagonal colFac := by
        ext i j
        simp only [Matrix.submatrix_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
          A', rowFac, colFac, Matrix.of_apply]
        rw [hBsucc i j]; ring
      rw [Fin.succAbove_zero, hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
      rw [det_cauchy_one_add (fun i => u i.succ) (fun j => v j.succ) (fun i j => hne i.succ j.succ)]
      -- Match the products over Fin (m + 1)
      have hnum : (∏ i : Fin (m + 1), ∏ j ∈ Finset.Ioi i, (u i - u j) * (v j - v i)) =
          (∏ i : Fin m, (u 0 - u i.succ)) * (∏ j : Fin m, (v j.succ - v 0)) *
            (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (u i.succ - u j.succ) * (v j.succ - v i.succ)) := by
        rw [Fin.prod_univ_succ]
        have hfirst : (∏ j ∈ Finset.Ioi (0 : Fin (m + 1)), (u 0 - u j) * (v j - v 0)) =
            (∏ i : Fin m, (u 0 - u i.succ)) * (∏ j : Fin m, (v j.succ - v 0)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_bij (fun j hj => j.pred (ne_of_gt (Finset.mem_Ioi.mp hj))) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a ha b hb h
            rw [← Fin.succ_pred a (ne_of_gt (Finset.mem_Ioi.mp ha)),
              ← Fin.succ_pred b (ne_of_gt (Finset.mem_Ioi.mp hb)), h]
          · intro i _; exact ⟨i.succ, Finset.mem_Ioi.mpr (Fin.succ_pos i), Fin.pred_succ i⟩
          · intro j hj; rw [Fin.succ_pred j (ne_of_gt (Finset.mem_Ioi.mp hj))]
        have hsec : (∏ i : Fin m, ∏ j ∈ Finset.Ioi i.succ, (u i.succ - u j) * (v j - v i.succ)) =
            ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (u i.succ - u j.succ) * (v j.succ - v i.succ) := by
          refine Finset.prod_congr rfl (fun i _ => ?_)
          refine Finset.prod_bij (fun j hj => j.pred (ne_of_gt (lt_trans (Fin.succ_pos i) (Finset.mem_Ioi.mp hj))))
            ?_ ?_ ?_ ?_
          · intro j hj
            rw [Finset.mem_Ioi] at hj ⊢
            have hj0 := ne_of_gt (lt_trans (Fin.succ_pos i) hj)
            exact Fin.succ_lt_succ_iff.mp (by rwa [Fin.succ_pred])
          · intro a ha b hb h
            have ha0 := ne_of_gt (lt_trans (Fin.succ_pos i) (Finset.mem_Ioi.mp ha))
            have hb0 := ne_of_gt (lt_trans (Fin.succ_pos i) (Finset.mem_Ioi.mp hb))
            rw [← Fin.succ_pred a ha0, ← Fin.succ_pred b hb0, h]
          · intro j hj
            rw [Finset.mem_Ioi] at hj
            exact ⟨j.succ, Finset.mem_Ioi.mpr (Fin.succ_lt_succ_iff.mpr hj), Fin.pred_succ j⟩
          · intro j hj
            have hj0 := ne_of_gt (lt_trans (Fin.succ_pos i) (Finset.mem_Ioi.mp hj))
            rw [Fin.succ_pred j hj0]
        rw [hfirst, hsec]
      have hden : (∏ i : Fin (m + 1), ∏ j : Fin (m + 1), (1 + u i * v j)) =
          (1 + u 0 * v 0) * (∏ j : Fin m, (1 + u 0 * v j.succ)) *
            (∏ i : Fin m, (1 + u i.succ * v 0)) *
            (∏ i : Fin m, ∏ j : Fin m, (1 + u i.succ * v j.succ)) := by
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
        simp_rw [Fin.prod_univ_succ, Finset.prod_mul_distrib]
        ring
      rw [hnum, hden]
      simp only [rowFac, colFac, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
      have h1ne : 1 + u 0 * v 0 ≠ 0 := hne 0 0
      have h2ne : (∏ j : Fin m, (1 + u 0 * v j.succ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun j _ => hne 0 j.succ)
      have h3ne : (∏ i : Fin m, (1 + u i.succ * v 0)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun i _ => hne i.succ 0)
      have h4ne : (∏ i : Fin m, ∏ j : Fin m, (1 + u i.succ * v j.succ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun i _ => Finset.prod_ne_zero_iff.mpr (fun j _ => hne i.succ j.succ))
      field_simp [h1ne, h2ne, h3ne, h4ne]
    · intro j _ hj; rw [hB0 j, if_neg hj, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

end Module3B


-- ============================================================================
-- MODULE 3C: Vsemirnov's Factorization C_p = λ · V · D · U · D · V
-- ============================================================================

section Module3C

variable {p : ℕ} [Fact p.Prime]

/-- Interpolation nodes `x_k = ζ^{2k}` for `0 ≤ k ≤ (p - 1) / 2`. -/
noncomputable def x_val (p : ℕ) (k : Fin ((p - 1) / 2 + 1)) : ℂ :=
  (zeta p) ^ (2 * k.val)

lemma x_val_inj (hp2 : p ≠ 2) : Function.Injective (x_val p) := by
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  intro a b h
  have h1 : (zeta p) ^ ((2 * (a.val : ℤ) - 2 * (b.val : ℤ))) = 1 := by
    rw [zpow_sub₀ (zeta_ne_zero p)]
    have ha : (zeta p) ^ (2 * (a.val : ℤ)) = x_val p a := by
      unfold x_val; rw [← zpow_natCast]; push_cast; rfl
    have hb : (zeta p) ^ (2 * (b.val : ℤ)) = x_val p b := by
      unfold x_val; rw [← zpow_natCast]; push_cast; rfl
    rw [ha, hb, h, div_self (by unfold x_val; exact pow_ne_zero _ (zeta_ne_zero p))]
  have hd : (p : ℤ) ∣ (2 * (a.val : ℤ) - 2 * (b.val : ℤ)) := (zeta_zpow_eq_one_iff _).mp h1
  have hd2 : (p : ℤ) ∣ 2 * ((a.val : ℤ) - b.val) := by
    convert hd using 1; ring
  have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hdab : (p : ℤ) ∣ (a.val : ℤ) - b.val := (hp_int.dvd_or_dvd hd2).resolve_left (by
    intro h2p; have := Int.le_of_dvd (by norm_num) h2p; have := hp.two_le; omega)
  have ha_lt := a.isLt
  have hb_lt := b.isLt
  by_contra hne
  have hab_ne : (a.val : ℤ) - b.val ≠ 0 := by intro h0; apply hne; exact Fin.ext (by omega)
  have habs : (0 : ℤ) < |(a.val : ℤ) - b.val| := abs_pos.mpr hab_ne
  have hdabs : (p : ℤ) ∣ |(a.val : ℤ) - b.val| := by
    rcases abs_cases ((a.val : ℤ) - b.val) with ⟨h0, _⟩ | ⟨h0, _⟩ <;> rw [h0]
    · exact hdab
    · exact dvd_neg.mpr hdab
  have hle := Int.le_of_dvd habs hdabs
  have hlt : |(a.val : ℤ) - b.val| < p := by rw [abs_lt]; omega
  omega

/-- Diagonal entries `d_i = (∏_{k ≠ i} (x_i - x_k))⁻¹`. -/
noncomputable def d_val (p : ℕ) (i : Fin ((p - 1) / 2 + 1)) : ℂ :=
  (∏ k ∈ Finset.univ.erase i, (x_val p i - x_val p k))⁻¹

lemma d_val_ne_zero (hp2 : p ≠ 2) (i : Fin ((p - 1) / 2 + 1)) : d_val p i ≠ 0 := by
  unfold d_val
  refine inv_ne_zero (Finset.prod_ne_zero_iff.mpr (fun k hk => ?_))
  exact sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hk).1 (x_val_inj hp2 h).symm)

/-- Vandermonde matrix `V_{i, j} = ζ^{2ij}` of order `(p-1)/2 + 1`. -/
noncomputable def V_mat (p : ℕ) : Matrix (Fin ((p - 1) / 2 + 1)) (Fin ((p - 1) / 2 + 1)) ℂ :=
  Matrix.of fun i j => (zeta p) ^ (2 * i.val * j.val)

/-- Diagonal matrix `D = diag(d_i)`. -/
noncomputable def D_mat (p : ℕ) : Matrix (Fin ((p - 1) / 2 + 1)) (Fin ((p - 1) / 2 + 1)) ℂ :=
  Matrix.diagonal (d_val p)

/-- Chapman's matrix `C_p = [(j - i / p)]_{0 ≤ i, j ≤ (p-1)/2}`. -/
noncomputable def C_mat (p : ℕ) [Fact p.Prime] :
    Matrix (Fin ((p - 1) / 2 + 1)) (Fin ((p - 1) / 2 + 1)) ℂ :=
  Matrix.of fun i j => (legendreSym p ((j.val : ℤ) - i.val) : ℂ)

/-- Vsemirnov's matrix `U` of order `(p-1)/2 + 1`. -/
noncomputable def U_mat (p : ℕ) [Fact p.Prime] :
    Matrix (Fin ((p - 1) / 2 + 1)) (Fin ((p - 1) / 2 + 1)) ℂ :=
  Matrix.of fun i j =>
    ((legendreSym p (i.val : ℤ) : ℂ) * (zeta p) ^ (-(j.val : ℤ) - 2 * i.val) +
      (legendreSym p (-(j.val : ℤ)) : ℂ) * (zeta p) ^ (-2 * (j.val : ℤ) - i.val)) /
    ((zeta p) ^ (-(i.val : ℤ) - j.val) +
      (legendreSym p (i.val : ℤ) : ℂ) * (legendreSym p (-(j.val : ℤ)) : ℂ))

/-- Scalar `λ = (-1/p) * (2/p) * τ * ζ^{(p^2 - 1)/4}`. -/
noncomputable def lam_val (p : ℕ) [Fact p.Prime] : ℂ :=
  (legendreSym p (-1) : ℂ) * ((legendreSym p 2 : ℂ) * gaussSum p) *
    (zeta p) ^ ((p ^ 2 - 1) / 4)

/-- Lagrange basis polynomial `L_i(X) = d_i * ∏_{k ≠ i} (X - x_k)`. -/
noncomputable def L_poly (p : ℕ) (i : Fin ((p - 1) / 2 + 1)) : Polynomial ℂ :=
  Polynomial.C (d_val p i) * ∏ k ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (x_val p k))

lemma L_poly_eval (i : Fin ((p - 1) / 2 + 1)) (y : ℂ) :
    (L_poly p i).eval y = d_val p i * ∏ k ∈ Finset.univ.erase i, (y - x_val p k) := by
  unfold L_poly
  simp [Polynomial.eval_prod]

lemma L_poly_eval_node (hp2 : p ≠ 2) (i j : Fin ((p - 1) / 2 + 1)) :
    (L_poly p i).eval (x_val p j) = if i = j then 1 else 0 := by
  rw [L_poly_eval]
  by_cases h : i = j
  · subst h
    rw [if_pos rfl]
    unfold d_val
    exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mpr (fun k hk =>
      sub_ne_zero.mpr (fun heq => (Finset.mem_erase.mp hk).1 (x_val_inj hp2 heq).symm)))
  · rw [if_neg h]
    have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ j⟩
    rw [Finset.prod_eq_zero hmem (sub_self _), mul_zero]

lemma L_poly_natDegree_le (i : Fin ((p - 1) / 2 + 1)) :
    (L_poly p i).natDegree ≤ (p - 1) / 2 := by
  unfold L_poly
  calc (Polynomial.C (d_val p i) * ∏ k ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (x_val p k))).natDegree
      ≤ (Polynomial.C (d_val p i)).natDegree +
          (∏ k ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (x_val p k))).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ 0 + ∑ k ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (x_val p k)).natDegree := by
        rw [Polynomial.natDegree_C]
        exact Nat.add_le_add_left (Polynomial.natDegree_prod_le _ _) 0
    _ = ∑ _k ∈ Finset.univ.erase i, 1 := by
        rw [zero_add]
        exact Finset.sum_congr rfl (fun k _ => Polynomial.natDegree_X_sub_C (x_val p k))
    _ = (p - 1) / 2 := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_one]; omega

/-- Coefficient matrix `W_{i, r} = coeff (L_poly p i) r`, which is `V_mat⁻¹`. -/
noncomputable def W_mat (p : ℕ) : Matrix (Fin ((p - 1) / 2 + 1)) (Fin ((p - 1) / 2 + 1)) ℂ :=
  Matrix.of fun i r => (L_poly p i).coeff r.val

lemma W_mat_row_eval (i : Fin ((p - 1) / 2 + 1)) (y : ℂ) :
    ∑ r : Fin ((p - 1) / 2 + 1), W_mat p i r * y ^ r.val = (L_poly p i).eval y := by
  simp only [W_mat, Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun r => (L_poly p i).coeff r * y ^ r)]
  rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (L_poly_natDegree_le i) (Nat.lt_succ_self _))]

lemma W_mat_mul_V_mat (hp2 : p ≠ 2) : W_mat p * V_mat p = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.one_apply, V_mat, Matrix.of_apply]
  have hpow : ∀ r : Fin ((p - 1) / 2 + 1), (zeta p) ^ (2 * r.val * j.val) = (x_val p j) ^ r.val := by
    intro r; unfold x_val; rw [← pow_mul]; congr 1; ring
  simp_rw [hpow]
  rw [W_mat_row_eval, L_poly_eval_node hp2]

lemma V_mat_transpose : (V_mat p)ᵀ = V_mat p := by
  ext i j; simp only [V_mat, Matrix.transpose_apply, Matrix.of_apply]; congr 1; ring

lemma V_mat_mul_W_mat (hp2 : p ≠ 2) : V_mat p * W_mat p = 1 :=
  mul_eq_one_comm.mp (W_mat_mul_V_mat hp2)

lemma W_mat_transpose_mul_V_mat (hp2 : p ≠ 2) : (W_mat p)ᵀ * V_mat p = 1 := by
  have h := congrArg Matrix.transpose (V_mat_mul_W_mat hp2)
  rw [Matrix.transpose_mul, V_mat_transpose, Matrix.transpose_one] at h
  exact h

/-- Key product identity for `1 ≤ j ≤ (p - 1) / 2`:
`(∏_{m=0}^n (ζ^{-2j} - ζ^{2m})) * (∏_{m ≠ j} (ζ^{2j} - ζ^{2m})) = (-1)^n * p * ζ^{(p^2-1)/4 - j} * (ζ^{-2j} - 1)`. -/
lemma P_mul_dinv (hp2 : p ≠ 2) (j : Fin ((p - 1) / 2 + 1)) (hj : j ≠ 0) :
    (∏ m : Fin ((p - 1) / 2 + 1), ((zeta p) ^ (-(2 * j.val : ℤ)) - x_val p m)) *
      (d_val p j)⁻¹ =
      (-1 : ℂ) ^ ((p - 1) / 2) * (p : ℂ) *
        (zeta p) ^ (((p ^ 2 - 1) / 4 : ℤ) - j.val) *
        ((zeta p) ^ (-(2 * j.val : ℤ)) - 1) := by
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  let n := (p - 1) / 2
  have h2n : 2 * n + 1 = p := by omega
  have hdinv : (d_val p j)⁻¹ = ∏ m ∈ Finset.univ.erase j, (x_val p j - x_val p m) := by
    unfold d_val; rw [inv_inv]
  rw [hdinv]
  -- Pull m = 0 out of the first product: (ζ^{-2j} - 1) * ∏_{m ∈ erase 0} (ζ^{-2j} - ζ^{2m})
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin (n + 1)))]
  have hx0 : x_val p 0 = 1 := by simp [x_val]
  rw [hx0]
  -- Rewrite each factor in ∏_{m ≠ 0} (ζ^{-2j} - ζ^{2m}) as (-ζ^{-2j} * ζ^{2m}) * (ζ^{2j} - ζ^{-2m})
  have hfac : ∀ m ∈ Finset.univ.erase (0 : Fin (n + 1)),
      (zeta p) ^ (-(2 * j.val : ℤ)) - x_val p m =
        (-1 : ℂ) * ((zeta p) ^ (-(2 * j.val : ℤ)) * (zeta p) ^ (2 * m.val)) *
          (x_val p j - (zeta p) ^ (-(2 * m.val : ℤ))) := by
    intro m _
    unfold x_val
    rw [← zpow_natCast (zeta p) (2 * j.val), ← zpow_natCast (zeta p) (2 * m.val)]
    have hz := zeta_ne_zero p
    have h1 : (zeta p) ^ (-(2 * j.val : ℤ)) * (zeta p) ^ ((2 * j.val : ℕ) : ℤ) = 1 := by
      rw [← zpow_add₀ hz]; push_cast; simp
    have h2 : (zeta p) ^ ((2 * m.val : ℕ) : ℤ) * (zeta p) ^ (-(2 * m.val : ℤ)) = 1 := by
      rw [← zpow_add₀ hz]; push_cast; simp
    calc (zeta p) ^ (-(2 * j.val : ℤ)) - (zeta p) ^ ((2 * m.val : ℕ) : ℤ)
        = (zeta p) ^ (-(2 * j.val : ℤ)) * 1 - 1 * (zeta p) ^ ((2 * m.val : ℕ) : ℤ) := by ring
      _ = (zeta p) ^ (-(2 * j.val : ℤ)) * ((zeta p) ^ ((2 * m.val : ℕ) : ℤ) * (zeta p) ^ (-(2 * m.val : ℤ))) -
          ((zeta p) ^ (-(2 * j.val : ℤ)) * (zeta p) ^ ((2 * j.val : ℕ) : ℤ)) * (zeta p) ^ ((2 * m.val : ℕ) : ℤ) := by
            rw [h1, h2]
      _ = (-1 : ℂ) * ((zeta p) ^ (-(2 * j.val : ℤ)) * (zeta p) ^ ((2 * m.val : ℕ) : ℤ)) *
          ((zeta p) ^ ((2 * j.val : ℕ) : ℤ) - (zeta p) ^ (-(2 * m.val : ℤ))) := by ring
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  -- Evaluate the prefactors:
  have hneg_p : (∏ _m ∈ Finset.univ.erase (0 : Fin (n + 1)), (-1 : ℂ)) = (-1 : ℂ) ^ n := by
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    simp
  have hz1_p : (∏ _m ∈ Finset.univ.erase (0 : Fin (n + 1)), (zeta p) ^ (-(2 * j.val : ℤ))) =
      (zeta p) ^ (j.val : ℤ) := by
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hcard : n + 1 - 1 = n := by omega
    rw [hcard, ← zpow_natCast, ← _root_.zpow_mul]
    apply zeta_zpow_mod _ _
    have hmod : -(2 * (j.val : ℤ)) * (n : ℤ) - (j.val : ℤ) = -(j.val : ℤ) * (p : ℤ) := by
      have hp_eq : (p : ℤ) = 2 * n + 1 := by omega
      rw [hp_eq]; ring
    exact Int.modEq_iff_dvd.mpr ⟨(j.val : ℤ), by linarith⟩
  have hz2_p : (∏ m ∈ Finset.univ.erase (0 : Fin (n + 1)), (zeta p) ^ (2 * m.val)) =
      (zeta p) ^ (((p ^ 2 - 1) / 4 : ℤ)) := by
    rw [Finset.prod_pow_eq_pow_sum, ← zpow_natCast]
    have hsum : ∑ m ∈ Finset.univ.erase (0 : Fin (n + 1)), 2 * m.val = (p ^ 2 - 1) / 4 := by
      have htot : ∑ m : Fin (n + 1), 2 * m.val = 2 * ∑ m : Fin (n + 1), m.val :=
        (Finset.mul_sum _ _ _).symm
      have hadd := Finset.add_sum_erase Finset.univ (fun m : Fin (n + 1) => 2 * m.val) (Finset.mem_univ 0)
      simp only [Fin.val_zero, mul_zero, zero_add] at hadd
      rw [hadd, htot, Fin.sum_univ_eq_sum_range (fun k : ℕ => k), Finset.sum_range_id]
      have hdiv : 2 ∣ (n + 1) * n := by
        rw [mul_comm]; exact (Nat.even_mul_succ_self n).two_dvd
      have h1 : 2 * ((n + 1) * n / 2) = (n + 1) * n := Nat.mul_div_cancel' hdiv
      have h2 : p ^ 2 - 1 = 4 * ((n + 1) * n) := by
        have hp_eq : p = 2 * n + 1 := by omega
        rw [hp_eq]
        have : (2 * n + 1) ^ 2 = 4 * ((n + 1) * n) + 1 := by ring
        omega
      rw [Nat.add_sub_cancel, h1, h2, Nat.mul_div_right _ (by norm_num)]
    rw [hsum]
    congr 1
    have hdiv4 : 4 ∣ p ^ 2 - 1 := by
      have hp_eq : p = 2 * n + 1 := by omega
      refine ⟨(n + 1) * n, ?_⟩
      rw [hp_eq]
      have : (2 * n + 1) ^ 2 = 4 * ((n + 1) * n) + 1 := by ring
      omega
    have hnn : (0 : ℤ) ≤ (p : ℤ) ^ 2 - 1 := by nlinarith [hp.two_le]
    have hcast : (((p ^ 2 - 1) / 4 : ℕ) : ℤ) = ((p : ℤ) ^ 2 - 1) / 4 := by
      have hmul : ((p ^ 2 - 1) / 4) * 4 = p ^ 2 - 1 := Nat.div_mul_cancel hdiv4
      have hmulZ : (((p ^ 2 - 1) / 4 : ℕ) : ℤ) * 4 = (p : ℤ) ^ 2 - 1 := by
        have : ((p ^ 2 - 1 : ℕ) : ℤ) = (p : ℤ) ^ 2 - 1 := by
          rw [Nat.cast_sub (by nlinarith [hp.two_le])]; push_cast; rfl
        rw [← this]; exact_mod_cast hmul
      omega
    exact hcast
  -- Now combine the two (ζ^{2j} - ζ^r) products into ∏_{r ∈ (ZMod p) \ {2j}} (ζ^{2j} - ζ^r) = ζ^{-2j} * p!
  have hcomb : (∏ m ∈ Finset.univ.erase (0 : Fin (n + 1)), (x_val p j - (zeta p) ^ (-(2 * m.val : ℤ)))) *
      (∏ m ∈ Finset.univ.erase j, (x_val p j - x_val p m)) =
      (zeta p) ^ (-(2 * j.val : ℤ)) * (p : ℂ) := by
    let jZ : ZMod p := ((2 * j.val : ℕ) : ZMod p)
    let S1 : Finset (ZMod p) := (Finset.univ.erase (0 : Fin (n + 1))).image (fun m => -((2 * m.val : ℕ) : ZMod p))
    let S2 : Finset (ZMod p) := (Finset.univ.erase j).image (fun m => ((2 * m.val : ℕ) : ZMod p))
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      have h2c : ((2 : ℕ) : ZMod p) = 0 := by simpa using h0
      have := congrArg ZMod.val h2c
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this; omega
    have hinj_pos : Function.Injective (fun m : Fin (n + 1) => ((2 * m.val : ℕ) : ZMod p)) := by
      intro a b h
      have ha : (a.val : ZMod p) = (b.val : ZMod p) := mul_left_cancel₀ h2ne (by simpa using h)
      have hv := congrArg ZMod.val ha
      rw [ZMod.val_natCast_of_lt (by have := a.isLt; omega),
        ZMod.val_natCast_of_lt (by have := b.isLt; omega)] at hv
      exact Fin.ext hv
    have hP1 : (∏ m ∈ Finset.univ.erase (0 : Fin (n + 1)), (x_val p j - (zeta p) ^ (-(2 * m.val : ℤ)))) =
        ∏ r ∈ S1, (zetaZ p jZ - zetaZ p r) := by
      refine Finset.prod_bij (fun m _ => -((2 * m.val : ℕ) : ZMod p))
        (fun m hm => Finset.mem_image_of_mem _ hm)
        (fun a _ b _ h => hinj_pos (neg_injective h))
        (fun r hr => let ⟨m, hm, hmr⟩ := Finset.mem_image.mp hr; ⟨m, hm, hmr⟩) ?_
      intro m _
      congr 1
      · unfold x_val; rw [← zpow_natCast, ← zetaZ_intCast]; simp [jZ]
      · rw [← zetaZ_intCast]; simp
    have hP2 : (∏ m ∈ Finset.univ.erase j, (x_val p j - x_val p m)) =
        ∏ r ∈ S2, (zetaZ p jZ - zetaZ p r) := by
      refine Finset.prod_bij (fun m _ => ((2 * m.val : ℕ) : ZMod p))
        (fun m hm => Finset.mem_image_of_mem _ hm)
        (fun a _ b _ h => hinj_pos h)
        (fun r hr => let ⟨m, hm, hmr⟩ := Finset.mem_image.mp hr; ⟨m, hm, hmr⟩) ?_
      intro m _
      congr 1
      · unfold x_val; rw [← zpow_natCast, ← zetaZ_intCast]; simp [jZ]
      · unfold x_val; rw [← zpow_natCast, ← zetaZ_intCast]; simp
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      rcases Finset.mem_image.mp hr1 with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hr2 with ⟨b, hb, hab⟩
      have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
      have hsum0 : (2 : ZMod p) * ((a.val + b.val : ℕ) : ZMod p) = 0 := by
        push_cast at hab ⊢; linear_combination hab
      have hab0 : ((a.val + b.val : ℕ) : ZMod p) = 0 := (mul_eq_zero.mp hsum0).resolve_left h2ne
      have hlt : a.val + b.val < p := by have := a.isLt; have := b.isLt; omega
      have hv := congrArg ZMod.val hab0
      rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
      exact ha0 (Fin.ext (by rw [Fin.val_zero]; have h0' : a.val + b.val = 0 := hv; omega))
    have hunion : S1 ∪ S2 = (Finset.univ : Finset (ZMod p)).erase jZ := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro r hr
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        rcases Finset.mem_union.mp hr with hr1 | hr2
        · rcases Finset.mem_image.mp hr1 with ⟨a, ha, rfl⟩
          intro heq
          have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
          have hsum0 : (2 : ZMod p) * ((a.val + j.val : ℕ) : ZMod p) = 0 := by
            dsimp only [jZ] at heq; push_cast at heq ⊢; linear_combination -heq
          have haj0 : ((a.val + j.val : ℕ) : ZMod p) = 0 := (mul_eq_zero.mp hsum0).resolve_left h2ne
          have hlt : a.val + j.val < p := by have := a.isLt; have := j.isLt; omega
          have hv := congrArg ZMod.val haj0
          rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
          exact ha0 (Fin.ext (by rw [Fin.val_zero]; have h0' : a.val + j.val = 0 := hv; omega))
        · rcases Finset.mem_image.mp hr2 with ⟨b, hb, rfl⟩
          intro heq
          exact (Finset.mem_erase.mp hb).1 (hinj_pos heq)
      · rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (fun a b h => hinj_pos (neg_injective h)),
          Finset.card_image_of_injective _ hinj_pos,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Finset.card_univ,
          Fintype.card_fin, ZMod.card]
        omega
    rw [hP1, hP2, ← Finset.prod_union hdisj, hunion]
    -- Factor out zetaZ p jZ from each of the p - 1 terms!
    have hfact : ∀ r ∈ (Finset.univ : Finset (ZMod p)).erase jZ,
        zetaZ p jZ - zetaZ p r = zetaZ p jZ * (1 - zetaZ p (r - jZ)) := by
      intro r _
      have hmul : zetaZ p jZ * zetaZ p (r - jZ) = zetaZ p r := by
        rw [← zetaZ_add, add_sub_cancel]
      linear_combination hmul
    rw [Finset.prod_congr rfl hfact, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    have hshift : (∏ r ∈ (Finset.univ : Finset (ZMod p)).erase jZ, (1 - zetaZ p (r - jZ))) = (p : ℂ) := by
      rw [← prod_one_sub_zetaZ_nonzero]
      refine Finset.prod_bij (fun r _ => r - jZ) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro r hr; exact Finset.mem_erase.mpr ⟨sub_ne_zero.mpr (Finset.mem_erase.mp hr).1, Finset.mem_univ _⟩
      · intro a _ b _ h; linear_combination h
      · intro d hd
        exact ⟨d + jZ, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hd).1 (by linear_combination h), Finset.mem_univ _⟩, by ring⟩
    rw [hshift]
    congr 1
    have hjZ_eq : zetaZ p jZ = (zeta p) ^ (2 * j.val : ℤ) := by
      rw [← zetaZ_intCast]; simp [jZ]
    rw [hjZ_eq, ← zpow_natCast, ← _root_.zpow_mul]
    apply zeta_zpow_mod _ _
    have hmod : (-(2 * (j.val : ℤ))) - (2 * (j.val : ℤ)) * ((p - 1 : ℕ) : ℤ) = (p : ℤ) * (-(2 * (j.val : ℤ))) := by
      rw [Nat.cast_sub hp.one_le]; push_cast; ring
    exact Int.modEq_iff_dvd.mpr ⟨-(2 * (j.val : ℤ)), hmod⟩
  rw [hneg_p, hz1_p, hz2_p]
  have hassoc : ((zeta p) ^ (-(2 * j.val : ℤ)) - 1) *
      ((-1 : ℂ) ^ n * ((zeta p) ^ (j.val : ℤ) * (zeta p) ^ (((p ^ 2 - 1) / 4 : ℤ))) *
        ∏ m ∈ Finset.univ.erase (0 : Fin (n + 1)), (x_val p j - (zeta p) ^ (-(2 * m.val : ℤ)))) *
      ∏ m ∈ Finset.univ.erase j, (x_val p j - x_val p m) =
      (-1 : ℂ) ^ n * ((zeta p) ^ (j.val : ℤ) * (zeta p) ^ (((p ^ 2 - 1) / 4 : ℤ))) *
        ((∏ m ∈ Finset.univ.erase (0 : Fin (n + 1)), (x_val p j - (zeta p) ^ (-(2 * m.val : ℤ)))) *
          ∏ m ∈ Finset.univ.erase j, (x_val p j - x_val p m)) *
        ((zeta p) ^ (-(2 * j.val : ℤ)) - 1) := by ring
  rw [hassoc, hcomb]
  have hzpow : (zeta p) ^ (j.val : ℤ) * (zeta p) ^ (((p ^ 2 - 1) / 4 : ℤ)) * (zeta p) ^ (-(2 * j.val : ℤ)) =
      (zeta p) ^ (((p ^ 2 - 1) / 4 : ℤ) - j.val) := by
    rw [← zpow_add₀ (zeta_ne_zero p), ← zpow_add₀ (zeta_ne_zero p)]
    congr 1; ring
  calc (-1 : ℂ) ^ n * ((zeta p) ^ (j.val : ℤ) * (zeta p) ^ (((p ^ 2 - 1) / 4 : ℤ))) *
        ((zeta p) ^ (-(2 * j.val : ℤ)) * (p : ℂ)) * ((zeta p) ^ (-(2 * j.val : ℤ)) - 1)
      = (-1 : ℂ) ^ n * (p : ℂ) *
        ((zeta p) ^ (j.val : ℤ) * (zeta p) ^ (((p ^ 2 - 1) / 4 : ℤ)) * (zeta p) ^ (-(2 * j.val : ℤ))) *
        ((zeta p) ^ (-(2 * j.val : ℤ)) - 1) := by ring
    _ = (-1 : ℂ) ^ n * (p : ℂ) * (zeta p) ^ (((p ^ 2 - 1) / 4 : ℤ) - j.val) *
        ((zeta p) ^ (-(2 * j.val : ℤ)) - 1) := by rw [hzpow]

/-- Vsemirnov's factorization: `C_p = lam_val p • (V_mat p * D_mat p * U_mat p * D_mat p * V_mat p)`. -/
lemma C_mat_eq_VDUVD (hp2 : p ≠ 2) :
    C_mat p = lam_val p • (V_mat p * D_mat p * U_mat p * D_mat p * V_mat p) := by
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  let n := (p - 1) / 2
  have h2n : 2 * n + 1 = p := by omega
  let τ2 : ℂ := (legendreSym p 2 : ℂ) * gaussSum p
  have hleg2_sq : (legendreSym p 2 : ℂ) ^ 2 = 1 := by
    have h2 : legendreSym p 2 = 1 ∨ legendreSym p 2 = -1 := by
      rw [legendreSym.at_two hp2, ZMod.χ₈_nat_mod_eight]
      have hcases : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
      rcases hcases with h | h | h | h <;> rw [h] <;> decide
    rcases h2 with h2 | h2 <;> simp [h2]
  have hlegm1_sq : (legendreSym p (-1) : ℂ) ^ 2 = 1 := by
    have h1 : legendreSym p (-1) = 1 ∨ legendreSym p (-1) = -1 := by
      rw [legendreSym.at_neg_one hp2]
      by_cases h4 : p % 4 = 1
      · left; rw [ZMod.χ₄_nat_one_mod_four h4]
      · right; rw [ZMod.χ₄_nat_three_mod_four (by omega)]
    rcases h1 with h1 | h1 <;> simp [h1]
  have hlegm1_eq : (legendreSym p (-1) : ℂ) = (-1 : ℂ) ^ n := by
    rw [legendreSym.at_neg_one hp2]
    by_cases h4 : p % 4 = 1
    · rw [ZMod.χ₄_nat_one_mod_four h4]
      have hev : n % 2 = 0 := by omega
      rw [neg_one_pow_eq_pow_mod_two, hev]; norm_num
    · rw [ZMod.χ₄_nat_three_mod_four (by omega)]
      have hoddn : n % 2 = 1 := by omega
      rw [neg_one_pow_eq_pow_mod_two, hoddn]; norm_num
  have hτ2_ne : τ2 ≠ 0 := by
    refine mul_ne_zero ?_ (gaussSum_ne_zero hp2)
    intro h0; rw [h0] at hleg2_sq; norm_num at hleg2_sq
  have hτ2_sq : τ2 ^ 2 = (legendreSym p (-1) : ℂ) * (p : ℂ) := by
    dsimp only [τ2]
    rw [mul_pow, hleg2_sq, one_mul, gaussSum_sq hp2]
  -- Prove W * C * Wᵀ = lam • (D * U * D), then multiply left & right by V!
  suffices hWCW : W_mat p * C_mat p * (W_mat p)ᵀ = lam_val p • (D_mat p * U_mat p * D_mat p) by
    calc C_mat p = (V_mat p * W_mat p) * C_mat p * ((W_mat p)ᵀ * V_mat p) := by
            rw [V_mat_mul_W_mat hp2, W_mat_transpose_mul_V_mat hp2, Matrix.one_mul, Matrix.mul_one]
      _ = V_mat p * (W_mat p * C_mat p * (W_mat p)ᵀ) * V_mat p := by noncomm_ring
      _ = V_mat p * (lam_val p • (D_mat p * U_mat p * D_mat p)) * V_mat p := by rw [hWCW]
      _ = lam_val p • (V_mat p * D_mat p * U_mat p * D_mat p * V_mat p) := by
            rw [Matrix.mul_smul, Matrix.smul_mul]; congr 1; noncomm_ring
  ext i j
  -- Express C_mat r s = τ2⁻¹ * ∑_{k=1}^{p-1} (k/p) * (ζ^{-2k})^r * (ζ^{2k})^s
  have hC_gauss : ∀ r s : Fin ((p - 1) / 2 + 1),
      C_mat p r s = τ2⁻¹ * ∑ k ∈ Finset.Ico 1 p,
        (legendreSym p k : ℂ) * ((zeta p) ^ (-(2 * k : ℤ))) ^ r.val * ((zeta p) ^ (2 * k)) ^ s.val := by
    intro r s
    simp only [C_mat, Matrix.of_apply]
    have htw := gaussSum_twist hp2 (2 * ((s.val : ℤ) - r.val))
    have hleg_mul : (legendreSym p (2 * ((s.val : ℤ) - r.val)) : ℂ) =
        (legendreSym p 2 : ℂ) * (legendreSym p ((s.val : ℤ) - r.val) : ℂ) := by
      rw [legendreSym.mul]; push_cast; rfl
    have hsum_eq : ∑ k ∈ Finset.Ico 1 p,
        (legendreSym p k : ℂ) * ((zeta p) ^ (-(2 * k : ℤ))) ^ r.val * ((zeta p) ^ (2 * k)) ^ s.val =
        ∑ k ∈ Finset.Ico 1 p, (legendreSym p k : ℂ) * (zeta p) ^ ((2 * ((s.val : ℤ) - r.val)) * (k : ℤ)) := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [mul_assoc]; congr 1
      rw [← zpow_natCast ((zeta p) ^ (-(2 * k : ℤ))) r.val, ← _root_.zpow_mul,
        ← pow_mul, ← zpow_natCast (zeta p) (2 * k * s.val), ← zpow_add₀ (zeta_ne_zero p)]
      congr 1; push_cast; ring
    rw [hsum_eq, htw, hleg_mul]
    have hmul : (legendreSym p 2 : ℂ) * (legendreSym p ((s.val : ℤ) - r.val) : ℂ) * gaussSum p =
        τ2 * (legendreSym p ((s.val : ℤ) - r.val) : ℂ) := by dsimp only [τ2]; ring
    rw [hmul, inv_mul_cancel_left₀ hτ2_ne]
  -- Compute (W * C * Wᵀ) i j = τ2⁻¹ * ∑_{k=1}^{p-1} (k/p) * L_i(ζ^{-2k}) * L_j(ζ^{2k})
  have hLHS : (W_mat p * C_mat p * (W_mat p)ᵀ) i j =
      τ2⁻¹ * ∑ k ∈ Finset.Ico 1 p,
        (legendreSym p k : ℂ) * (L_poly p i).eval ((zeta p) ^ (-(2 * k : ℤ))) *
          (L_poly p j).eval ((zeta p) ^ (2 * k)) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    have h1 : ∀ s : Fin ((p - 1) / 2 + 1),
        (∑ r : Fin (n + 1), W_mat p i r * C_mat p r s) =
          τ2⁻¹ * ∑ k ∈ Finset.Ico 1 p, (legendreSym p k : ℂ) *
            (L_poly p i).eval ((zeta p) ^ (-(2 * k : ℤ))) * ((zeta p) ^ (2 * k)) ^ s.val := by
      intro s
      have hr : ∀ r : Fin ((p - 1) / 2 + 1), W_mat p i r * C_mat p r s =
          τ2⁻¹ * ∑ k ∈ Finset.Ico 1 p, W_mat p i r * ((legendreSym p k : ℂ) *
            ((zeta p) ^ (-(2 * k : ℤ))) ^ r.val * ((zeta p) ^ (2 * k)) ^ s.val) := by
        intro r; rw [hC_gauss r s, ← mul_assoc, mul_comm (W_mat p i r), mul_assoc, Finset.mul_sum]
      simp_rw [hr]
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [← W_mat_row_eval i ((zeta p) ^ (-(2 * k : ℤ))), Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun r _ => by ring)
    have hs : ∀ s : Fin ((p - 1) / 2 + 1),
        (∑ r : Fin (n + 1), W_mat p i r * C_mat p r s) * W_mat p j s =
          τ2⁻¹ * ∑ k ∈ Finset.Ico 1 p, (legendreSym p k : ℂ) *
            (L_poly p i).eval ((zeta p) ^ (-(2 * k : ℤ))) * (W_mat p j s * ((zeta p) ^ (2 * k)) ^ s.val) := by
      intro s; rw [h1 s, mul_assoc, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl (fun k _ => by ring)
    rw [Finset.sum_congr rfl (fun s _ => hs s), ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← W_mat_row_eval j ((zeta p) ^ (2 * k)), Finset.mul_sum]
  rw [hLHS]
  -- Split Ico 1 p = Icc 1 n ∪ Ico (n+1) p: only k = j (if j ≠ 0) and k = p - i (if i ≠ 0) survive!
  have hsplit_set : Finset.Ico 1 p = Finset.Icc 1 n ∪ Finset.Ico (n + 1) p := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj_set : Disjoint (Finset.Icc 1 n) (Finset.Ico (n + 1) p) := by
    rw [Finset.disjoint_left]; intro k h1 h2; rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ico] at h2; omega
  rw [hsplit_set, Finset.sum_union hdisj_set]
  -- First sum (1 ≤ k ≤ n): L_j(ζ^{2k}) = δ_{j, k}
  have hsum1 : ∑ k ∈ Finset.Icc 1 n,
      (legendreSym p k : ℂ) * (L_poly p i).eval ((zeta p) ^ (-(2 * k : ℤ))) *
        (L_poly p j).eval ((zeta p) ^ (2 * k)) =
      if j = 0 then 0 else (legendreSym p j.val : ℂ) * (L_poly p i).eval ((zeta p) ^ (-(2 * j.val : ℤ))) := by
    by_cases hj : j = 0
    · subst hj
      rw [if_pos rfl]
      refine Finset.sum_eq_zero (fun k hk => ?_)
      rw [Finset.mem_Icc] at hk
      let kf : Fin (n + 1) := ⟨k, by omega⟩
      have hev : (L_poly p 0).eval ((zeta p) ^ (2 * k)) = (L_poly p 0).eval (x_val p kf) := rfl
      rw [hev, L_poly_eval_node hp2, if_neg (by intro h; have := congrArg Fin.val h; simp [kf] at this; omega), mul_zero]
    · rw [if_neg hj]
      have hj_mem : j.val ∈ Finset.Icc 1 n := by
        rw [Finset.mem_Icc]
        have hjpos : 1 ≤ j.val := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
        have hjlt := j.isLt
        omega
      rw [Finset.sum_eq_single j.val]
      · have hev : (L_poly p j).eval ((zeta p) ^ (2 * j.val)) = (L_poly p j).eval (x_val p j) := rfl
        rw [hev, L_poly_eval_node hp2, if_pos rfl, mul_one]
      · intro k hk hkj
        rw [Finset.mem_Icc] at hk
        let kf : Fin (n + 1) := ⟨k, by omega⟩
        have hev : (L_poly p j).eval ((zeta p) ^ (2 * k)) = (L_poly p j).eval (x_val p kf) := rfl
        rw [hev, L_poly_eval_node hp2, if_neg (fun h => hkj (congrArg Fin.val h).symm), mul_zero]
      · intro h; exact absurd hj_mem h
  -- Second sum (n + 1 ≤ k ≤ p - 1): set m = p - k ∈ Icc 1 n, L_i(ζ^{-2k}) = L_i(ζ^{2m}) = δ_{i, m}
  have hsum2 : ∑ k ∈ Finset.Ico (n + 1) p,
      (legendreSym p k : ℂ) * (L_poly p i).eval ((zeta p) ^ (-(2 * k : ℤ))) *
        (L_poly p j).eval ((zeta p) ^ (2 * k)) =
      if i = 0 then 0 else (legendreSym p (-(i.val : ℤ)) : ℂ) * (L_poly p j).eval ((zeta p) ^ (-(2 * i.val : ℤ))) := by
    have hbij : ∑ k ∈ Finset.Ico (n + 1) p,
        (legendreSym p k : ℂ) * (L_poly p i).eval ((zeta p) ^ (-(2 * k : ℤ))) *
          (L_poly p j).eval ((zeta p) ^ (2 * k)) =
        ∑ m ∈ Finset.Icc 1 n,
          (legendreSym p (-(m : ℤ)) : ℂ) * (L_poly p i).eval ((zeta p) ^ (2 * m)) *
            (L_poly p j).eval ((zeta p) ^ (-(2 * m : ℤ))) := by
      refine Finset.sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_Icc]; omega
      · intro a ha b hb h; rw [Finset.mem_Ico] at ha hb; omega
      · intro m hm; rw [Finset.mem_Icc] at hm; exact ⟨p - m, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro k hk
        rw [Finset.mem_Ico] at hk
        have hleg : legendreSym p (k : ℤ) = legendreSym p (-((p - k : ℕ) : ℤ)) := by
          have hsub : (k : ℤ) = (p : ℤ) + (-((p - k : ℕ) : ℤ)) := by omega
          rw [hsub, legendreSym.mod, Int.add_emod_left, ← legendreSym.mod]
        have hz1 : (zeta p) ^ (-(2 * k : ℤ)) = (zeta p) ^ (2 * (p - k)) := by
          rw [← zpow_natCast]
          apply zeta_zpow_mod _ _
          exact Int.modEq_iff_dvd.mpr ⟨2, by rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hk.2.le]; ring⟩
        have hz2 : (zeta p) ^ (2 * k) = (zeta p) ^ (-(2 * (p - k : ℕ) : ℤ)) := by
          rw [← zpow_natCast]
          apply zeta_zpow_mod _ _
          exact Int.modEq_iff_dvd.mpr ⟨-2, by rw [Nat.cast_sub hk.2.le]; push_cast; ring⟩
        rw [hleg, hz1, hz2]
    rw [hbij]
    by_cases hi : i = 0
    · subst hi
      rw [if_pos rfl]
      refine Finset.sum_eq_zero (fun m hm => ?_)
      rw [Finset.mem_Icc] at hm
      let mf : Fin (n + 1) := ⟨m, by omega⟩
      have hev : (L_poly p 0).eval ((zeta p) ^ (2 * m)) = (L_poly p 0).eval (x_val p mf) := rfl
      rw [hev, L_poly_eval_node hp2, if_neg (by intro h; have := congrArg Fin.val h; simp [mf] at this; omega), mul_zero, zero_mul]
    · rw [if_neg hi]
      have hi_mem : i.val ∈ Finset.Icc 1 n := by
        rw [Finset.mem_Icc]
        have hipos : 1 ≤ i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
        have hilt := i.isLt
        omega
      rw [Finset.sum_eq_single i.val]
      · have hev : (L_poly p i).eval ((zeta p) ^ (2 * i.val)) = (L_poly p i).eval (x_val p i) := rfl
        rw [hev, L_poly_eval_node hp2, if_pos rfl, mul_one]
      · intro m hm hmi
        rw [Finset.mem_Icc] at hm
        let mf : Fin (n + 1) := ⟨m, by omega⟩
        have hev : (L_poly p i).eval ((zeta p) ^ (2 * m)) = (L_poly p i).eval (x_val p mf) := rfl
        rw [hev, L_poly_eval_node hp2, if_neg (fun h => hmi (congrArg Fin.val h).symm), mul_zero, zero_mul]
      · intro h; exact absurd hi_mem h
  rw [hsum1, hsum2]
  -- Simplify RHS: lam_val p * (d_val p i * U_mat p i j * d_val p j)
  simp only [Matrix.smul_apply, smul_eq_mul, D_mat, Matrix.diagonal_mul, Matrix.mul_diagonal]
  -- Helper for each of the two terms using P_mul_dinv!
  have hterm_eval : ∀ (a b : Fin (n + 1)), b ≠ 0 →
      τ2⁻¹ * ((legendreSym p b.val : ℂ) * (L_poly p a).eval ((zeta p) ^ (-(2 * b.val : ℤ)))) =
        lam_val p * d_val p a * d_val p b *
          ((legendreSym p (-(b.val : ℤ)) : ℂ) * (zeta p) ^ (-(b.val : ℤ)) *
            ((zeta p) ^ (-(2 * b.val : ℤ)) - 1) / ((zeta p) ^ (-(2 * b.val : ℤ)) - x_val p a)) := by
    intro a b hb
    have hdiff_ne : (zeta p) ^ (-(2 * b.val : ℤ)) - x_val p a ≠ 0 := by
      intro h0
      have h1 : (zeta p) ^ (-(2 * b.val : ℤ) - 2 * a.val) = 1 := by
        rw [zpow_sub₀ (zeta_ne_zero p)]
        have ha : (zeta p) ^ (2 * (a.val : ℤ)) = x_val p a := by
          unfold x_val; rw [← zpow_natCast]; push_cast; rfl
        rw [ha, sub_eq_zero.mp h0, div_self (by unfold x_val; exact pow_ne_zero _ (zeta_ne_zero p))]
      have hd := (zeta_zpow_eq_one_iff _).mp h1
      have hd2 : (p : ℤ) ∣ 2 * ((a.val : ℤ) + b.val) := by
        have : 2 * ((a.val : ℤ) + b.val) = -(-(2 * (b.val : ℤ)) - 2 * a.val) := by ring
        rw [this]; exact dvd_neg.mpr hd
      have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
      have hdab : (p : ℤ) ∣ (a.val : ℤ) + b.val := (hp_int.dvd_or_dvd hd2).resolve_left (by
        intro h2p; have := Int.le_of_dvd (by norm_num) h2p; have := hp.two_le; omega)
      have hbpos : 1 ≤ b.val := Nat.pos_of_ne_zero (fun h => hb (Fin.ext h))
      have hpos : (0 : ℤ) < (a.val : ℤ) + b.val := by omega
      have hle := Int.le_of_dvd hpos hdab
      have := a.isLt; have := b.isLt; omega
    have hL_eq : (L_poly p a).eval ((zeta p) ^ (-(2 * b.val : ℤ))) =
        d_val p a * (∏ m : Fin (n + 1), ((zeta p) ^ (-(2 * b.val : ℤ)) - x_val p m)) /
          ((zeta p) ^ (-(2 * b.val : ℤ)) - x_val p a) := by
      rw [L_poly_eval, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
      field_simp [hdiff_ne]
      ring
    have hPd := P_mul_dinv hp2 b hb
    have hdb_ne := d_val_ne_zero hp2 b
    have hP_eq : (∏ m : Fin (n + 1), ((zeta p) ^ (-(2 * b.val : ℤ)) - x_val p m)) =
        d_val p b * ((-1 : ℂ) ^ n * (p : ℂ) * (zeta p) ^ (((p ^ 2 - 1) / 4 : ℤ) - b.val) *
          ((zeta p) ^ (-(2 * b.val : ℤ)) - 1)) := by
      have h1 : (∏ m : Fin ((p - 1) / 2 + 1), ((zeta p) ^ (-(2 * b.val : ℤ)) - x_val p m)) =
          d_val p b * ((∏ m : Fin (n + 1), ((zeta p) ^ (-(2 * b.val : ℤ)) - x_val p m)) * (d_val p b)⁻¹) := by
        calc (∏ m : Fin ((p - 1) / 2 + 1), ((zeta p) ^ (-(2 * b.val : ℤ)) - x_val p m))
            = (∏ m : Fin ((p - 1) / 2 + 1), ((zeta p) ^ (-(2 * b.val : ℤ)) - x_val p m)) * ((d_val p b)⁻¹ * d_val p b) := by
                rw [inv_mul_cancel₀ hdb_ne, mul_one]
          _ = d_val p b * ((∏ m : Fin ((p - 1) / 2 + 1), ((zeta p) ^ (-(2 * b.val : ℤ)) - x_val p m)) * (d_val p b)⁻¹) := by ring
      change (∏ m : Fin ((p - 1) / 2 + 1), ((zeta p) ^ (-(2 * b.val : ℤ)) - x_val p m)) * (d_val p b)⁻¹ = _ at hPd
      rw [h1, hPd]
    rw [hL_eq, hP_eq]
    have hleg_neg : (legendreSym p (-(b.val : ℤ)) : ℂ) =
        (legendreSym p (-1) : ℂ) * (legendreSym p b.val : ℂ) := by
      rw [← neg_one_mul, legendreSym.mul]; push_cast; rfl
    have hz_split : (zeta p) ^ (((p ^ 2 - 1) / 4 : ℤ) - b.val) =
        (zeta p) ^ ((p ^ 2 - 1) / 4) * (zeta p) ^ (-(b.val : ℤ)) := by
      have hcast : (((p ^ 2 - 1) / 4 : ℕ) : ℤ) = ((p : ℤ) ^ 2 - 1) / 4 := by
        have hdiv4 : 4 ∣ p ^ 2 - 1 := by
          have hp_eq : p = 2 * n + 1 := by omega
          refine ⟨(n + 1) * n, ?_⟩
          rw [hp_eq]
          have : (2 * n + 1) ^ 2 = 4 * ((n + 1) * n) + 1 := by ring
          omega
        have hmul : ((p ^ 2 - 1) / 4) * 4 = p ^ 2 - 1 := Nat.div_mul_cancel hdiv4
        have hmulZ : (((p ^ 2 - 1) / 4 : ℕ) : ℤ) * 4 = (p : ℤ) ^ 2 - 1 := by
          have : ((p ^ 2 - 1 : ℕ) : ℤ) = (p : ℤ) ^ 2 - 1 := by
            rw [Nat.cast_sub (by nlinarith [hp.two_le])]; push_cast; rfl
          rw [← this]; exact_mod_cast hmul
        omega
      rw [← hcast, ← zpow_natCast, ← zpow_add₀ (zeta_ne_zero p), sub_eq_add_neg]
    rw [hz_split, hleg_neg, ← hlegm1_eq]
    unfold lam_val
    have hp_eq : (p : ℂ) = (legendreSym p (-1) : ℂ) * τ2 ^ 2 := by
      rw [hτ2_sq]; linear_combination -(p : ℂ) * hlegm1_sq
    rw [hp_eq]
    have hleg_cases : (legendreSym p (-1) : ℂ) = 1 ∨ (legendreSym p (-1) : ℂ) = -1 := by
      rcases sq_eq_one_iff.mp hlegm1_sq with h | h <;> [left; right] <;> exact h
    change τ2⁻¹ * _ = _
    field_simp [hτ2_ne, hdiff_ne]
    rcases hleg_cases with h | h <;> rw [h] <;> ring
  -- Now finish all 4 cases (i = 0 / i ≠ 0, j = 0 / j ≠ 0)!
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · subst hi; subst hj
    simp [U_mat]
  · subst hi
    rw [if_neg hj, if_pos rfl, add_zero, hterm_eval 0 j hj]
    simp only [U_mat, Matrix.of_apply, Fin.val_zero, Nat.cast_zero, legendreSym.at_zero,
      Int.cast_zero, zero_mul, zero_add, neg_zero, zero_sub, x_val, mul_zero, pow_zero]
    have hdiff_ne : (zeta p) ^ (-(2 * j.val : ℤ)) - 1 ≠ 0 := by
      intro h0
      have hd := (zeta_zpow_eq_one_iff _).mp (sub_eq_zero.mp h0)
      have hd2 : (p : ℤ) ∣ 2 * (j.val : ℤ) := by
        have : 2 * (j.val : ℤ) = -( -(2 * (j.val : ℤ))) := by ring
        rw [this]; exact dvd_neg.mpr hd
      have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
      have hdj : (p : ℤ) ∣ (j.val : ℤ) := (hp_int.dvd_or_dvd hd2).resolve_left (by
        intro h2p; have := Int.le_of_dvd (by norm_num) h2p; have := hp.two_le; omega)
      have hjpos : 1 ≤ j.val := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
      have hle := Int.le_of_dvd (by omega) hdj
      have := j.isLt; omega
    have hzj_ne : (zeta p) ^ (-(j.val : ℤ)) ≠ 0 := zpow_ne_zero _ (zeta_ne_zero p)
    have h2j : (zeta p) ^ (-2 * (j.val : ℤ) - 0) = (zeta p) ^ (-(j.val : ℤ)) * (zeta p) ^ (-(j.val : ℤ)) := by
      rw [← zpow_add₀ (zeta_ne_zero p)]; congr 1; ring
    rw [add_zero, h2j]
    field_simp [hdiff_ne, hzj_ne]
  · subst hj
    rw [if_pos rfl, if_neg hi, zero_add]
    -- Apply hterm_eval 0 i hi with legendreSym p (-i) = (-1/p) * (i/p)
    have hleg_neg : (legendreSym p (-(i.val : ℤ)) : ℂ) =
        (legendreSym p (-1) : ℂ) * (legendreSym p i.val : ℂ) := by
      rw [← neg_one_mul, legendreSym.mul]; push_cast; rfl
    have h2 := congrArg ((legendreSym p (-1) : ℂ) * ·) (hterm_eval 0 i hi)
    have hL2 : τ2⁻¹ * ((legendreSym p (-(i.val : ℤ)) : ℂ) * (L_poly p 0).eval ((zeta p) ^ (-(2 * i.val : ℤ)))) =
        (legendreSym p (-1) : ℂ) * (τ2⁻¹ * ((legendreSym p i.val : ℂ) * (L_poly p 0).eval ((zeta p) ^ (-(2 * i.val : ℤ))))) := by
      rw [hleg_neg]; ring
    rw [hL2, h2]
    simp only [U_mat, Matrix.of_apply, Fin.val_zero, Nat.cast_zero, neg_zero, legendreSym.at_zero,
      Int.cast_zero, zero_mul, add_zero, zero_sub, sub_zero, x_val, mul_zero, pow_zero]
    have hdiff_ne : (zeta p) ^ (-(2 * i.val : ℤ)) - 1 ≠ 0 := by
      intro h0
      have hd := (zeta_zpow_eq_one_iff _).mp (sub_eq_zero.mp h0)
      have hd2 : (p : ℤ) ∣ 2 * (i.val : ℤ) := by
        have : 2 * (i.val : ℤ) = -(-(2 * (i.val : ℤ))) := by ring
        rw [this]; exact dvd_neg.mpr hd
      have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
      have hdi : (p : ℤ) ∣ (i.val : ℤ) := (hp_int.dvd_or_dvd hd2).resolve_left (by
        intro h2p; have := Int.le_of_dvd (by norm_num) h2p; have := hp.two_le; omega)
      have hipos : 1 ≤ i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
      have hle := Int.le_of_dvd (by omega) hdi
      have := i.isLt; omega
    have hzi_ne : (zeta p) ^ (-(i.val : ℤ)) ≠ 0 := zpow_ne_zero _ (zeta_ne_zero p)
    have h2i : (zeta p) ^ (-(2 * (i.val : ℤ))) = (zeta p) ^ (-(i.val : ℤ)) * (zeta p) ^ (-(i.val : ℤ)) := by
      rw [← zpow_add₀ (zeta_ne_zero p)]; congr 1; ring
    rw [hleg_neg]
    have h2i' : (zeta p) ^ (-(2 * (i.val : ℤ))) = (zeta p) ^ (-(i.val : ℤ)) * (zeta p) ^ (-(i.val : ℤ)) := by
      rw [← zpow_add₀ (zeta_ne_zero p)]; congr 1; ring
    have hleg_cases : (legendreSym p (-1) : ℂ) = 1 ∨ (legendreSym p (-1) : ℂ) = -1 := by
      rcases sq_eq_one_iff.mp hlegm1_sq with h | h <;> [left; right] <;> exact h
    rw [show -(2 * (i.val : ℤ)) = -(2 * (i.val : ℤ)) from rfl]
    field_simp [hdiff_ne, hzi_ne]
    rw [h2i']
    rcases hleg_cases with h | h <;> rw [h] <;> ring
  · -- Main case: i ≠ 0 and j ≠ 0!
    rw [if_neg hj, if_neg hi, mul_add, hterm_eval i j hj]
    have hleg_neg_i : (legendreSym p (-(i.val : ℤ)) : ℂ) =
        (legendreSym p (-1) : ℂ) * (legendreSym p i.val : ℂ) := by
      rw [← neg_one_mul, legendreSym.mul]; push_cast; rfl
    have h2 := congrArg ((legendreSym p (-1) : ℂ) * ·) (hterm_eval j i hi)
    have hL2 : τ2⁻¹ * ((legendreSym p (-(i.val : ℤ)) : ℂ) * (L_poly p j).eval ((zeta p) ^ (-(2 * i.val : ℤ)))) =
        (legendreSym p (-1) : ℂ) * (τ2⁻¹ * ((legendreSym p i.val : ℂ) * (L_poly p j).eval ((zeta p) ^ (-(2 * i.val : ℤ))))) := by
      rw [hleg_neg_i]; ring
    rw [hL2, h2]
    -- Let a = ζ^{-i}, b = ζ^{-j}, ε1 = (i/p), ε2 = (-j/p)!
    let a : ℂ := (zeta p) ^ (-(i.val : ℤ))
    let b : ℂ := (zeta p) ^ (-(j.val : ℤ))
    let ε1 : ℂ := (legendreSym p i.val : ℂ)
    let ε2 : ℂ := (legendreSym p (-(j.val : ℤ)) : ℂ)
    have ha_ne : a ≠ 0 := zpow_ne_zero _ (zeta_ne_zero p)
    have hb_ne : b ≠ 0 := zpow_ne_zero _ (zeta_ne_zero p)
    have hε1_sq : ε1 ^ 2 = 1 := by
      dsimp only [ε1]
      have hipos : 1 ≤ i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
      have hiZ : ((i.val : ℤ) : ZMod p) ≠ 0 := by
        intro h0; have := congrArg ZMod.val h0
        have hilt : i.val < p := by have := i.isLt; omega
        rw [Int.cast_natCast, ZMod.val_natCast_of_lt hilt, ZMod.val_zero] at this; omega
      rcases quadraticChar_dichotomy hiZ with h | h
      · have : legendreSym p (i.val : ℤ) = 1 := by simpa [legendreSym] using h
        simp [this]
      · have : legendreSym p (i.val : ℤ) = -1 := by simpa [legendreSym] using h
        simp [this]
    have hε2_sq : ε2 ^ 2 = 1 := by
      dsimp only [ε2]
      have hjpos : 1 ≤ j.val := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
      have hjZ : ((-(j.val : ℤ)) : ZMod p) ≠ 0 := by
        intro h0
        have h0' : ((j.val : ℕ) : ZMod p) = 0 := by
          have : (-(j.val : ℤ) : ZMod p) = -((j.val : ℕ) : ZMod p) := by simp
          rw [this, neg_eq_zero] at h0; exact h0
        have := congrArg ZMod.val h0'
        have hjlt : j.val < p := by have := j.isLt; omega
        rw [ZMod.val_natCast_of_lt hjlt, ZMod.val_zero] at this; omega
      rcases quadraticChar_dichotomy hjZ with h | h
      · have : legendreSym p (-(j.val : ℤ)) = 1 := by simpa [legendreSym] using h
        simp [this]
      · have : legendreSym p (-(j.val : ℤ)) = -1 := by simpa [legendreSym] using h
        simp [this]
    have hab_ne1 : a * b ≠ 1 := by
      intro h1
      have hz1 : (zeta p) ^ (-(i.val : ℤ) - j.val) = 1 := by
        have : (zeta p) ^ (-(i.val : ℤ) - j.val) = a * b := by
          dsimp only [a, b]; rw [← zpow_add₀ (zeta_ne_zero p)]; rfl
        rwa [this]
      have hd := (zeta_zpow_eq_one_iff _).mp hz1
      have hd' : (p : ℤ) ∣ (i.val : ℤ) + j.val := by
        have : (i.val : ℤ) + j.val = -(-(i.val : ℤ) - j.val) := by ring
        rw [this]; exact dvd_neg.mpr hd
      have hipos : 1 ≤ i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
      have hjpos : 1 ≤ j.val := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
      have hle := Int.le_of_dvd (by omega) hd'
      have := i.isLt; have := j.isLt; omega
    have hab_ne_neg1 : a * b ≠ -1 := by
      intro h1
      have hndvd : ¬ (p : ℤ) ∣ (-(i.val : ℤ) - j.val) := by
        intro hd
        have hd' : (p : ℤ) ∣ (i.val : ℤ) + j.val := by
          have : (i.val : ℤ) + j.val = -(-(i.val : ℤ) - j.val) := by ring
          rw [this]; exact dvd_neg.mpr hd
        have hipos : 1 ≤ i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
        have hjpos : 1 ≤ j.val := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
        have hle := Int.le_of_dvd (by omega) hd'
        have := i.isLt; have := j.isLt; omega
      have hne := one_add_zeta_ne_zero hp2 hndvd
      apply hne
      have : (zeta p) ^ (-(i.val : ℤ) - j.val) = a * b := by
        dsimp only [a, b]; rw [← zpow_add₀ (zeta_ne_zero p)]; rfl
      rw [this, h1]; ring
    have ha2 : (zeta p) ^ (-(2 * i.val : ℤ)) = a ^ 2 := by
      dsimp only [a]; rw [sq, ← zpow_add₀ (zeta_ne_zero p)]; congr 1; ring
    have hb2 : (zeta p) ^ (-(2 * j.val : ℤ)) = b ^ 2 := by
      dsimp only [b]; rw [sq, ← zpow_add₀ (zeta_ne_zero p)]; congr 1; ring
    have hxa : x_val p i = (a ^ 2)⁻¹ := by
      unfold x_val; rw [← ha2, ← _root_.zpow_neg, neg_neg, ← zpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
    have hxb : x_val p j = (b ^ 2)⁻¹ := by
      unfold x_val; rw [← hb2, ← _root_.zpow_neg, neg_neg, ← zpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
    have hU_eq : U_mat p i j = (ε1 * a ^ 2 * b + ε2 * a * b ^ 2) / (a * b + ε1 * ε2) := by
      simp only [U_mat, Matrix.of_apply]
      have hz1 : (zeta p) ^ (-(j.val : ℤ) - 2 * i.val) = a ^ 2 * b := by
        dsimp only [a, b]; rw [sq, ← zpow_add₀ (zeta_ne_zero p), ← zpow_add₀ (zeta_ne_zero p)]; congr 1; ring
      have hz2 : (zeta p) ^ (-2 * (j.val : ℤ) - i.val) = a * b ^ 2 := by
        dsimp only [a, b]; rw [sq, ← zpow_add₀ (zeta_ne_zero p), ← zpow_add₀ (zeta_ne_zero p)]; congr 1; ring
      have hz3 : (zeta p) ^ (-(i.val : ℤ) - j.val) = a * b := by
        dsimp only [a, b]; rw [← zpow_add₀ (zeta_ne_zero p)]; rfl
      rw [hz1, hz2, hz3]; dsimp only [ε1, ε2]; ring
    rw [hU_eq, ha2, hb2, hxa, hxb, hleg_neg_i]
    have hleg_cancel : (legendreSym p (-1) : ℂ) * ((legendreSym p (-1) : ℂ) * ε1) = ε1 := by
      linear_combination ε1 * hlegm1_sq
    have hden1 : b ^ 2 - (a ^ 2)⁻¹ ≠ 0 := by
      intro h0
      have h1 : (a * b - 1) * (a * b + 1) = 0 := by
        have hmul : a ^ 2 * (b ^ 2 - (a ^ 2)⁻¹) = 0 := by rw [h0, mul_zero]
        have : a ^ 2 * (b ^ 2 - (a ^ 2)⁻¹) = a ^ 2 * b ^ 2 - 1 := by
          rw [mul_sub, mul_inv_cancel₀ (pow_ne_zero 2 ha_ne)]
        rw [this] at hmul; linear_combination hmul
      rcases mul_eq_zero.mp h1 with h | h
      · exact hab_ne1 (sub_eq_zero.mp h)
      · exact hab_ne_neg1 (by linear_combination h)
    have hden2 : a ^ 2 - (b ^ 2)⁻¹ ≠ 0 := by
      intro h0
      have h1 : (a * b - 1) * (a * b + 1) = 0 := by
        have hmul : b ^ 2 * (a ^ 2 - (b ^ 2)⁻¹) = 0 := by rw [h0, mul_zero]
        have : b ^ 2 * (a ^ 2 - (b ^ 2)⁻¹) = a ^ 2 * b ^ 2 - 1 := by
          rw [mul_sub, mul_inv_cancel₀ (pow_ne_zero 2 hb_ne)]; ring
        rw [this] at hmul; linear_combination hmul
      rcases mul_eq_zero.mp h1 with h | h
      · exact hab_ne1 (sub_eq_zero.mp h)
      · exact hab_ne_neg1 (by linear_combination h)
    have hden3 : a * b + ε1 * ε2 ≠ 0 := by
      have hε : ε1 * ε2 = 1 ∨ ε1 * ε2 = -1 := by
        have hsq : (ε1 * ε2) ^ 2 = 1 := by rw [mul_pow, hε1_sq, hε2_sq, one_mul]
        rcases sq_eq_one_iff.mp hsq with h | h <;> [left; right] <;> exact h
      rcases hε with h | h <;> rw [h]
      · intro h0; exact hab_ne_neg1 (by linear_combination h0)
      · intro h0; exact hab_ne1 (by linear_combination h0)
    -- Pure algebra!
    have halg : ε2 * b * (b ^ 2 - 1) / (b ^ 2 - (a ^ 2)⁻¹) + ε1 * a * (a ^ 2 - 1) / (a ^ 2 - (b ^ 2)⁻¹) =
        (ε1 * a ^ 2 * b + ε2 * a * b ^ 2) / (a * b + ε1 * ε2) := by
      have ha2_ne : a ^ 2 ≠ 0 := pow_ne_zero 2 ha_ne
      have hb2_ne : b ^ 2 ≠ 0 := pow_ne_zero 2 hb_ne
      have hε1_cases : ε1 = 1 ∨ ε1 = -1 := sq_eq_one_iff.mp hε1_sq
      have hε2_cases : ε2 = 1 ∨ ε2 = -1 := sq_eq_one_iff.mp hε2_sq
      have hden1' : b ^ 2 * a ^ 2 - 1 ≠ 0 := by
        intro h0; apply hden1
        have : a ^ 2 * (b ^ 2 - (a ^ 2)⁻¹) = b ^ 2 * a ^ 2 - 1 := by
          rw [mul_sub, mul_inv_cancel₀ ha2_ne]; ring
        exact (mul_eq_zero.mp (by rw [this, h0])).resolve_left ha2_ne
      have hden2' : a ^ 2 * b ^ 2 - 1 ≠ 0 := by
        intro h0; apply hden1'; linear_combination h0
      have hrew1 : ε2 * b * (b ^ 2 - 1) / (b ^ 2 - (a ^ 2)⁻¹) =
          ε2 * a ^ 2 * b * (b ^ 2 - 1) / (a ^ 2 * b ^ 2 - 1) := by
        rw [div_eq_div_iff hden1 hden2']
        field_simp [ha2_ne]
      have hrew2 : ε1 * a * (a ^ 2 - 1) / (a ^ 2 - (b ^ 2)⁻¹) =
          ε1 * a * b ^ 2 * (a ^ 2 - 1) / (a ^ 2 * b ^ 2 - 1) := by
        rw [div_eq_div_iff hden2 hden2']
        field_simp [hb2_ne]
      rw [hrew1, hrew2, ← add_div, div_eq_div_iff hden2' hden3]
      rcases hε1_cases with h1 | h1 <;> rcases hε2_cases with h2 | h2 <;> rw [h1, h2] <;> ring
    -- Wait: let's check halg cleanly with ring after linear_combination!
    calc lam_val p * d_val p i * d_val p j * (ε2 * b * (b ^ 2 - 1) / (b ^ 2 - (a ^ 2)⁻¹)) +
          (legendreSym p (-1) : ℂ) * (lam_val p * d_val p j * d_val p i *
            ((legendreSym p (-1) : ℂ) * ε1 * a * (a ^ 2 - 1) / (a ^ 2 - (b ^ 2)⁻¹)))
        = lam_val p * d_val p i * d_val p j *
          (ε2 * b * (b ^ 2 - 1) / (b ^ 2 - (a ^ 2)⁻¹) +
            ((legendreSym p (-1) : ℂ) * ((legendreSym p (-1) : ℂ) * ε1)) * a * (a ^ 2 - 1) / (a ^ 2 - (b ^ 2)⁻¹)) := by ring
      _ = lam_val p * d_val p i * d_val p j *
          (ε2 * b * (b ^ 2 - 1) / (b ^ 2 - (a ^ 2)⁻¹) + ε1 * a * (a ^ 2 - 1) / (a ^ 2 - (b ^ 2)⁻¹)) := by
            rw [hleg_cancel]
      _ = lam_val p * d_val p i * d_val p j * ((ε1 * a ^ 2 * b + ε2 * a * b ^ 2) / (a * b + ε1 * ε2)) := by
            rw [halg]
      _ = lam_val p * (d_val p i * ((ε1 * a ^ 2 * b + ε2 * a * b ^ 2) / (a * b + ε1 * ε2)) * d_val p j) := by ring

end Module3C


-- ============================================================================
-- MODULE 3D: Wang & Wu Section 2 (det M_p ∈ {-1, 1}) & Final Theorem
-- ============================================================================

section Module3D

variable {p : ℕ} [Fact p.Prime]

/-- `Mminus_mat p` is `C_mat p` with row `0` replaced by all `1`s. -/
noncomputable def Mminus_mat (p : ℕ) [Fact p.Prime] :
    Matrix (Fin ((p - 1) / 2 + 1)) (Fin ((p - 1) / 2 + 1)) ℂ :=
  Matrix.of fun i j => if i = 0 then 1 else C_mat p i j

/-- `((M p).det : ℂ) ^ 2 = (Mminus_mat p).det ^ 2`. -/
lemma det_M_sq_eq_det_Mminus_sq (hp2 : p ≠ 2) :
    ((OMA.S_mo_310443.M p).det : ℂ) ^ 2 = (Mminus_mat p).det ^ 2 := by
  let M0 := (OMA.S_mo_310443.M p).map (Int.cast : ℤ → ℂ)
  have hM0 : M0.det = ((OMA.S_mo_310443.M p).det : ℂ) := by
    simpa [M0] using ((Int.castRingHom ℂ).map_det (OMA.S_mo_310443.M p)).symm
  rw [← hM0]
  let S : Matrix (Fin ((p - 1) / 2 + 1)) (Fin ((p - 1) / 2 + 1)) ℂ :=
    Matrix.diagonal (fun i => if i = 0 then 1 else (legendreSym p (-1) : ℂ))
  have hM0_eq : M0 = S * Mminus_mat p := by
    ext i j
    simp only [M0, S, Mminus_mat, C_mat, OMA.S_mo_310443.M, Matrix.map_apply,
      Matrix.diagonal_mul, Matrix.of_apply]
    by_cases hi : i = 0
    · subst hi; simp
    · rw [if_neg hi, if_neg hi, if_neg hi]
      have hsub : (i.val : ℤ) - j.val = (-1) * ((j.val : ℤ) - i.val) := by ring
      rw [hsub, legendreSym.mul]; push_cast; rfl
  have hlegm1_sq : (legendreSym p (-1) : ℂ) ^ 2 = 1 := by
    have hp : p.Prime := Fact.out
    have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
    rw [legendreSym.at_neg_one hp2]
    by_cases h4 : p % 4 = 1
    · rw [ZMod.χ₄_nat_one_mod_four h4]; norm_num
    · rw [ZMod.χ₄_nat_three_mod_four (by omega)]; norm_num
  have hSdet_sq : S.det ^ 2 = 1 := by
    rw [Matrix.det_diagonal, ← Finset.prod_pow]
    refine Finset.prod_eq_one (fun i _ => ?_)
    split_ifs <;> simp [hlegm1_sq]
  rw [hM0_eq, Matrix.det_mul, mul_pow, hSdet_sq, one_mul]

/-- `H_mat p` is `U_mat p` with column `0` replaced by `k ↦ ζ^{-2k}`. -/
noncomputable def H_mat (p : ℕ) [Fact p.Prime] :
    Matrix (Fin ((p - 1) / 2 + 1)) (Fin ((p - 1) / 2 + 1)) ℂ :=
  Matrix.of fun i j => if j = 0 then (zeta p) ^ (-(2 * i.val : ℤ)) else U_mat p i j

/-- Lagrange interpolation identity: for any polynomial `Q` of degree `≤ (p-1)/2`,
`∑ k, Q.eval (x_val p k) • L_poly p k = Q`. -/
lemma sum_eval_smul_L_poly (hp2 : p ≠ 2) (Q : Polynomial ℂ) (hdeg : Q.natDegree ≤ (p - 1) / 2) :
    ∑ k : Fin ((p - 1) / 2 + 1), Polynomial.C (Q.eval (x_val p k)) * L_poly p k = Q := by
  let n := (p - 1) / 2
  let R := (∑ k : Fin (n + 1), Polynomial.C (Q.eval (x_val p k)) * L_poly p k) - Q
  suffices hR : R = 0 by exact sub_eq_zero.mp hR
  by_contra hne
  have hdegR : R.natDegree ≤ n := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ hdeg)
    refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le n, fun k _ => ?_⟩
    refine le_trans Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_C, zero_add]
    exact L_poly_natDegree_le k
  have hroots : ∀ j : Fin (n + 1), R.IsRoot (x_val p j) := by
    intro j
    rw [Polynomial.IsRoot.def]
    simp only [R, Polynomial.eval_sub, Polynomial.eval_finset_sum, Polynomial.eval_mul,
      Polynomial.eval_C, L_poly_eval_node hp2]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; rw [if_neg hkj, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hcard_le : (Finset.univ.image (x_val p)).card ≤ R.roots.card := by
    have hsub : (Finset.univ.image (x_val p)).val ⊆ R.roots := by
      intro y hy
      rw [Finset.mem_val, Finset.mem_image] at hy
      rcases hy with ⟨j, -, rfl⟩
      exact (Polynomial.mem_roots hne).mpr (hroots j)
    exact Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hsub)
  have hcard_img : (Finset.univ.image (x_val p)).card = n + 1 := by
    rw [Finset.card_image_of_injective _ (x_val_inj hp2), Finset.card_univ, Fintype.card_fin]
  have hroots_le : R.roots.card ≤ R.natDegree := Polynomial.card_roots' R
  omega

/-- Key vector identity: `(V_mat p * D_mat p).mulVec (fun k => ζ^{-2k})` equals
`((-1)^n * ζ^{-n(n+1)}, 0, ..., 0)`. -/
lemma V_D_mulVec_zeta_neg_two (hp2 : p ≠ 2) :
    ∀ i : Fin ((p - 1) / 2 + 1),
      ∑ k : Fin ((p - 1) / 2 + 1), (V_mat p * D_mat p) i k * (zeta p) ^ (-(2 * k.val : ℤ)) =
        if i = 0 then (-1 : ℂ) ^ ((p - 1) / 2) * (zeta p) ^ (-((((p - 1) / 2) * ((p - 1) / 2 + 1) : ℕ) : ℤ))
        else 0 := by
  let n := (p - 1) / 2
  intro i
  simp only [V_mat, D_mat, Matrix.mul_diagonal, Matrix.of_apply]
  by_cases hi : i = 0
  · subst hi
    rw [if_pos rfl]
    simp only [Fin.val_zero, mul_zero, zero_mul, pow_zero, one_mul]
    -- Evaluate ∑ k, L_poly p k = 1 at X = 0!
    have hsum1 := congrArg (Polynomial.eval (0 : ℂ)) (sum_eval_smul_L_poly hp2 (1 : Polynomial ℂ) (by simp))
    simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_one, one_mul] at hsum1
    have hprod_x : ∏ m : Fin (n + 1), x_val p m = (zeta p) ^ (n * (n + 1)) := by
      unfold x_val
      rw [Finset.prod_pow_eq_pow_sum]
      congr 1
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k : ℕ => k), Finset.sum_range_id]
      have hdiv : 2 ∣ (n + 1) * n := by rw [mul_comm]; exact (Nat.even_mul_succ_self n).two_dvd
      rw [Nat.add_sub_cancel, Nat.mul_div_cancel' hdiv, mul_comm]
    have hLk0 : ∀ k : Fin (n + 1),
        (L_poly p k).eval 0 = (-1 : ℂ) ^ n * (zeta p) ^ (n * (n + 1)) * (d_val p k * (zeta p) ^ (-(2 * k.val : ℤ))) := by
      intro k
      rw [L_poly_eval]
      have hneg : ∀ m ∈ Finset.univ.erase k, (0 : ℂ) - x_val p m = (-1 : ℂ) * x_val p m := fun _ _ => by ring
      rw [Finset.prod_congr rfl hneg, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
      have hcard : n + 1 - 1 = n := by omega
      rw [hcard]
      have hxk_ne : x_val p k ≠ 0 := by unfold x_val; exact pow_ne_zero _ (zeta_ne_zero p)
      have hprod_er : ∏ m ∈ Finset.univ.erase k, x_val p m = (zeta p) ^ (n * (n + 1)) * (zeta p) ^ (-(2 * k.val : ℤ)) := by
        have h1 := Finset.mul_prod_erase Finset.univ (x_val p) (Finset.mem_univ k)
        rw [hprod_x] at h1
        have hxk_inv : x_val p k * (zeta p) ^ (-(2 * k.val : ℤ)) = 1 := by
          unfold x_val; rw [← zpow_natCast, ← zpow_add₀ (zeta_ne_zero p)]; push_cast; simp
        calc ∏ m ∈ Finset.univ.erase k, x_val p m
            = (x_val p k * (zeta p) ^ (-(2 * k.val : ℤ))) * ∏ m ∈ Finset.univ.erase k, x_val p m := by rw [hxk_inv, one_mul]
          _ = (x_val p k * ∏ m ∈ Finset.univ.erase k, x_val p m) * (zeta p) ^ (-(2 * k.val : ℤ)) := by ring
          _ = (zeta p) ^ (n * (n + 1)) * (zeta p) ^ (-(2 * k.val : ℤ)) := by rw [h1]
      rw [hprod_er]; ring
    simp_rw [hLk0, ← Finset.mul_sum] at hsum1
    have hfac_inv : ((-1 : ℂ) ^ n * (zeta p) ^ (-(n * (n + 1) : ℤ))) * ((-1 : ℂ) ^ n * (zeta p) ^ (n * (n + 1))) = 1 := by
      have h1 : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have h2 : (zeta p) ^ (-(n * (n + 1) : ℤ)) * (zeta p) ^ (n * (n + 1)) = 1 := by
        rw [← zpow_natCast, ← zpow_add₀ (zeta_ne_zero p)]; push_cast; simp
      calc ((-1 : ℂ) ^ n * (zeta p) ^ (-(n * (n + 1) : ℤ))) * ((-1 : ℂ) ^ n * (zeta p) ^ (n * (n + 1)))
          = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * ((zeta p) ^ (-(n * (n + 1) : ℤ)) * (zeta p) ^ (n * (n + 1))) := by ring
        _ = 1 := by rw [h1, h2, mul_one]
    calc ∑ k : Fin (n + 1), d_val p k * (zeta p) ^ (-(2 * k.val : ℤ))
        = 1 * ∑ k : Fin (n + 1), d_val p k * (zeta p) ^ (-(2 * k.val : ℤ)) := (one_mul _).symm
      _ = ((-1 : ℂ) ^ n * (zeta p) ^ (-(n * (n + 1) : ℤ))) *
          ((-1 : ℂ) ^ n * (zeta p) ^ (n * (n + 1)) * ∑ k : Fin (n + 1), d_val p k * (zeta p) ^ (-(2 * k.val : ℤ))) := by
            rw [← mul_assoc ((-1 : ℂ) ^ n * (zeta p) ^ (-(n * (n + 1) : ℤ))), hfac_inv, one_mul]
      _ = (-1 : ℂ) ^ n * (zeta p) ^ (-(n * (n + 1) : ℤ)) := by rw [hsum1, mul_one]
      _ = (-1 : ℂ) ^ ((p - 1) / 2) * (zeta p) ^ (-((((p - 1) / 2) * ((p - 1) / 2 + 1) : ℕ) : ℤ)) := by push_cast; rfl
  · rw [if_neg hi]
    -- For i ≥ 1, take coeff of X^n in ∑ k, (x_val p k)^(i-1) * L_poly p k = X^(i-1)!
    have hipos : 1 ≤ i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
    have hilt : i.val - 1 < n := by have := i.isLt; omega
    have hsumX := congrArg (fun P : Polynomial ℂ => P.coeff n)
      (sum_eval_smul_L_poly hp2 (Polynomial.X ^ (i.val - 1)) (by rw [Polynomial.natDegree_X_pow]; omega))
    rw [Polynomial.coeff_X_pow, if_neg (ne_of_gt hilt), Polynomial.finset_sum_coeff] at hsumX
    have hcoeff_k : ∀ k : Fin (n + 1),
        (Polynomial.C ((Polynomial.X ^ (i.val - 1)).eval (x_val p k)) * L_poly p k).coeff n =
          (zeta p) ^ (2 * i.val * k.val) * d_val p k * (zeta p) ^ (-(2 * k.val : ℤ)) := by
      intro k
      rw [Polynomial.coeff_C_mul, Polynomial.eval_pow, Polynomial.eval_X]
      -- (L_poly p k).coeff n = d_val p k because ∏_{m ≠ k} (X - x_m) is monic of degree n!
      have hLcoeff : (L_poly p k).coeff n = d_val p k := by
        unfold L_poly
        rw [Polynomial.coeff_C_mul]
        have hmonic : (∏ m ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (x_val p m))).Monic :=
          Polynomial.monic_prod_of_monic _ _ (fun m _ => Polynomial.monic_X_sub_C _)
        have hdeg_prod : (∏ m ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (x_val p m))).natDegree = n := by
          rw [Polynomial.natDegree_prod_of_monic _ _ (fun m _ => Polynomial.monic_X_sub_C _)]
          simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one]
          omega
        rw [← hdeg_prod, hmonic.coeff_natDegree, mul_one]
      rw [hLcoeff]
      have hzpow : x_val p k ^ (i.val - 1) = (zeta p) ^ (2 * i.val * k.val) * (zeta p) ^ (-(2 * k.val : ℤ)) := by
        unfold x_val
        rw [← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (zeta_ne_zero p)]
        congr 1
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hipos]
        push_cast; ring
      rw [hzpow]; ring
    simp_rw [hcoeff_k] at hsumX
    exact hsumX

/-- `(V_mat p).det ≠ 0`. -/
lemma V_mat_det_ne_zero (hp2 : p ≠ 2) : (V_mat p).det ≠ 0 := by
  have h := congrArg Matrix.det (W_mat_mul_V_mat hp2)
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact right_ne_zero_of_mul_eq_one h

/-- `(D_mat p).det ^ 2 * (V_mat p).det ^ 4 = 1`. -/
lemma det_D_sq_mul_det_V_pow_four (hp2 : p ≠ 2) :
    (D_mat p).det ^ 2 * (V_mat p).det ^ 4 = 1 := by
  let n := (p - 1) / 2
  have hV : V_mat p = (Matrix.vandermonde (x_val p))ᵀ := by
    ext i j; simp only [V_mat, x_val, Matrix.transpose_apply, Matrix.vandermonde_apply, Matrix.of_apply,
      ← pow_mul]; congr 1; ring
  have hVdet : (V_mat p).det = ∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, (x_val p j - x_val p i) := by
    rw [hV, Matrix.det_transpose, Matrix.det_vandermonde]
  have hDdet : (D_mat p).det = (∏ i : Fin (n + 1), ∏ k ∈ Finset.univ.erase i, (x_val p i - x_val p k))⁻¹ := by
    rw [D_mat, Matrix.det_diagonal]
    simp only [d_val]
    rw [← Finset.prod_inv_distrib]
  -- ∏_i ∏_{k ≠ i} (x_i - x_k) = (-1)^(n*(n+1)/2) * (V_mat p).det ^ 2
  have hprod_eq : (∏ i : Fin (n + 1), ∏ k ∈ Finset.univ.erase i, (x_val p i - x_val p k)) ^ 2 =
      ((V_mat p).det ^ 2) ^ 2 := by
    have hsplit : ∀ i : Fin (n + 1),
        ∏ k ∈ Finset.univ.erase i, (x_val p i - x_val p k) =
          (∏ k ∈ Finset.Ioi i, (x_val p i - x_val p k)) * (∏ k ∈ Finset.Iio i, (x_val p i - x_val p k)) := by
      intro i
      have hu : Finset.Ioi i ∪ Finset.Iio i = Finset.univ.erase i := by
        ext k; simp only [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio, Finset.mem_erase,
          Finset.mem_univ, and_true]; exact or_comm.trans ne_iff_lt_or_gt.symm
      have hd : Disjoint (Finset.Ioi i) (Finset.Iio i) := by
        rw [Finset.disjoint_left]; intro k h1 h2
        exact absurd (Finset.mem_Ioi.mp h1) (not_lt.mpr (Finset.mem_Iio.mp h2).le)
      rw [← Finset.prod_union hd, hu]
    simp_rw [hsplit, Finset.prod_mul_distrib]
    have h1 : (∏ i : Fin (n + 1), ∏ k ∈ Finset.Ioi i, (x_val p i - x_val p k)) ^ 2 = (V_mat p).det ^ 2 := by
      rw [hVdet, ← Finset.prod_pow, ← Finset.prod_pow]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [← Finset.prod_pow, ← Finset.prod_pow]
      exact Finset.prod_congr rfl (fun k _ => by ring)
    have h2 : (∏ i : Fin (n + 1), ∏ k ∈ Finset.Iio i, (x_val p i - x_val p k)) = (V_mat p).det := by
      rw [hVdet]
      have hL : ∀ i : Fin (n + 1), (∏ k ∈ Finset.Iio i, (x_val p i - x_val p k)) =
          ∏ k : Fin (n + 1), if k < i then (x_val p i - x_val p k) else 1 := fun i => by
        rw [← Finset.prod_filter]; congr 1; ext k; simp
      have hR : ∀ k : Fin (n + 1), (∏ i ∈ Finset.Ioi k, (x_val p i - x_val p k)) =
          ∏ i : Fin (n + 1), if k < i then (x_val p i - x_val p k) else 1 := fun k => by
        rw [← Finset.prod_filter]; congr 1; ext i; simp
      simp_rw [hL, hR]
      exact Finset.prod_comm
    rw [mul_pow, h1, h2]; ring
  rw [hDdet, inv_pow, hprod_eq]
  have hne : (V_mat p).det ^ 4 ≠ 0 := pow_ne_zero 4 (V_mat_det_ne_zero hp2)
  have h4 : ((V_mat p).det ^ 2) ^ 2 = (V_mat p).det ^ 4 := by ring
  rw [h4, inv_mul_cancel₀ hne]

/-- Main Wang–Wu relation:
`(Mminus_mat p).det = (d_val p 0)⁻¹ * (lam_val p) ^ n * c0⁻¹ * (V_mat p).det ^ 2 * (D_mat p).det ^ 2 * (H_mat p).det`. -/
lemma det_Mminus_eq (hp2 : p ≠ 2) :
    let n := (p - 1) / 2
    let c0 : ℂ := (-1 : ℂ) ^ n * (zeta p) ^ (-((n * (n + 1) : ℕ) : ℤ))
    (Mminus_mat p).det =
      (d_val p 0)⁻¹ * (lam_val p) ^ n * c0⁻¹ *
        (V_mat p).det ^ 2 * (D_mat p).det ^ 2 * (H_mat p).det := by
  let n := (p - 1) / 2
  let c0 : ℂ := (-1 : ℂ) ^ n * (zeta p) ^ (-((n * (n + 1) : ℕ) : ℤ))
  let Dinv : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.diagonal (fun k => (d_val p k)⁻¹)
  have hD_mul_Dinv : D_mat p * Dinv = 1 := by
    ext i j
    simp only [D_mat, Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · subst h; exact mul_inv_cancel₀ (d_val_ne_zero hp2 i)
    · rfl
  let Q := Mminus_mat p * W_mat p * Dinv
  have hQ0 : ∀ j, Q 0 j = if j = 0 then (d_val p 0)⁻¹ else 0 := by
    intro j
    have h1 : Q 0 j = (Mminus_mat p * W_mat p) 0 j * (d_val p j)⁻¹ := by
      dsimp only [Q, Dinv]; rw [Matrix.mul_diagonal]
    rw [h1]
    have hrow0 : (Mminus_mat p * W_mat p) 0 j = (V_mat p * W_mat p) 0 j := by
      simp only [Matrix.mul_apply, Mminus_mat, V_mat, Matrix.of_apply, ↓reduceIte, Fin.val_zero,
        mul_zero, zero_mul, pow_zero]
    rw [hrow0, V_mat_mul_W_mat hp2, Matrix.one_apply]
    by_cases hj : j = 0
    · subst hj; simp
    · rw [if_neg (Ne.symm hj), if_neg hj, zero_mul]
  have hQi : ∀ (i : Fin n) (j : Fin (n + 1)),
      Q i.succ j = lam_val p * (V_mat p * D_mat p * U_mat p) i.succ j := by
    intro i j
    have hrow : ∀ k, Mminus_mat p i.succ k = C_mat p i.succ k := fun k => by
      simp [Mminus_mat, Fin.succ_ne_zero]
    have hQeq : Q i.succ j = (C_mat p * W_mat p * Dinv) i.succ j := by
      simp only [Q, Dinv, Matrix.mul_diagonal, Matrix.mul_apply, hrow]
    rw [hQeq, C_mat_eq_VDUVD hp2]
    have hcancel : (lam_val p • (V_mat p * D_mat p * U_mat p * D_mat p * V_mat p)) * W_mat p * Dinv =
        lam_val p • (V_mat p * D_mat p * U_mat p) := by
      rw [Matrix.smul_mul, Matrix.smul_mul]
      congr 1
      simp only [Matrix.mul_assoc, V_mat_mul_W_mat hp2, Matrix.one_mul, hD_mul_Dinv, Matrix.mul_one]
    rw [hcancel]; rfl
  -- Expand Q.det along row 0
  have hQdet : Q.det = (d_val p 0)⁻¹ * (lam_val p) ^ n *
      ((V_mat p * D_mat p * U_mat p).submatrix Fin.succ Fin.succ).det := by
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (0 : Fin (n + 1))]
    · simp only [Fin.val_zero, pow_zero, one_mul, hQ0, ↓reduceIte, Fin.succAbove_zero]
      have hsub : Q.submatrix Fin.succ Fin.succ =
          lam_val p • (V_mat p * D_mat p * U_mat p).submatrix Fin.succ Fin.succ := by
        ext i j; exact hQi i j.succ
      rw [hsub, Matrix.det_smul, Fintype.card_fin]; ring
    · intro j _ hj; rw [hQ0 j, if_neg hj, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Expand (V * D * H).det along col 0!
  let R := V_mat p * D_mat p * H_mat p
  have hR0 : ∀ i, R i 0 = if i = 0 then c0 else 0 := by
    intro i
    simp only [R, Matrix.mul_apply, H_mat, Matrix.of_apply, ↓reduceIte]
    exact V_D_mulVec_zeta_neg_two hp2 i
  have hRj : ∀ (i : Fin (n + 1)) (j : Fin n),
      R i j.succ = (V_mat p * D_mat p * U_mat p) i j.succ := by
    intro i j
    simp only [R, Matrix.mul_apply, H_mat, Matrix.of_apply, Fin.succ_ne_zero, ↓reduceIte]
  have hRdet : R.det = c0 * ((V_mat p * D_mat p * U_mat p).submatrix Fin.succ Fin.succ).det := by
    rw [← Matrix.det_transpose, Matrix.det_succ_row_zero, Finset.sum_eq_single (0 : Fin (n + 1))]
    · simp only [Fin.val_zero, pow_zero, one_mul, Matrix.transpose_apply, hR0, ↓reduceIte,
        Fin.succAbove_zero]
      have hsub : Rᵀ.submatrix Fin.succ Fin.succ =
          ((V_mat p * D_mat p * U_mat p).submatrix Fin.succ Fin.succ)ᵀ := by
        ext i j; exact hRj j.succ i
      rw [hsub, Matrix.det_transpose]
    · intro i _ hi; rw [Matrix.transpose_apply, hR0 i, if_neg hi, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Combine hQdet and hRdet!
  have hc0_ne : c0 ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (zpow_ne_zero _ (zeta_ne_zero p))
  have hWdet : (W_mat p).det * (V_mat p).det = 1 := by
    rw [← Matrix.det_mul, W_mat_mul_V_mat hp2, Matrix.det_one]
  have hDinv_det : (D_mat p).det * Dinv.det = 1 := by
    rw [← Matrix.det_mul, hD_mul_Dinv, Matrix.det_one]
  have hQ_lhs : Q.det = (Mminus_mat p).det * (W_mat p).det * Dinv.det := by
    simp only [Q, Matrix.det_mul]
  have hR_lhs : R.det = (V_mat p).det * (D_mat p).det * (H_mat p).det := by
    simp only [R, Matrix.det_mul]
  have hminor : ((V_mat p * D_mat p * U_mat p).submatrix Fin.succ Fin.succ).det =
      c0⁻¹ * ((V_mat p).det * (D_mat p).det * (H_mat p).det) := by
    rw [← hR_lhs, hRdet, inv_mul_cancel_left₀ hc0_ne]
  rw [hminor] at hQdet
  calc (Mminus_mat p).det
      = ((Mminus_mat p).det * (W_mat p).det * Dinv.det) * ((V_mat p).det * (D_mat p).det) := by
          calc (Mminus_mat p).det = (Mminus_mat p).det * 1 * 1 := by ring
            _ = (Mminus_mat p).det * ((W_mat p).det * (V_mat p).det) * ((D_mat p).det * Dinv.det) := by
                rw [hWdet, hDinv_det]
            _ = ((Mminus_mat p).det * (W_mat p).det * Dinv.det) * ((V_mat p).det * (D_mat p).det) := by ring
    _ = Q.det * ((V_mat p).det * (D_mat p).det) := by rw [← hQ_lhs]
    _ = (d_val p 0)⁻¹ * (lam_val p) ^ n * (c0⁻¹ * ((V_mat p).det * (D_mat p).det * (H_mat p).det)) *
        ((V_mat p).det * (D_mat p).det) := by rw [hQdet]
    _ = (d_val p 0)⁻¹ * (lam_val p) ^ n * c0⁻¹ * (V_mat p).det ^ 2 * (D_mat p).det ^ 2 * (H_mat p).det := by ring

/-- `(V_mat p).det ^ 4 / (p : ℂ) ^ ((p - 1) / 2 + 1) ∈ ℤ[ζ_p]`. -/
lemma det_V_pow_four_div_p_mem_adjoin (hp2 : p ≠ 2) :
    (V_mat p).det ^ 4 / (p : ℂ) ^ ((p - 1) / 2 + 1) ∈ Algebra.adjoin ℤ ({zeta p} : Set ℂ) := by
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  let n := (p - 1) / 2
  let R := Algebra.adjoin ℤ ({zeta p} : Set ℂ)
  -- Express (V_mat p).det ^ 4 as (unit in R) * ∏_{x ∈ S} (1 - ζ^{f x}) where |S| = (n+1) * (p-1)
  have hV : V_mat p = (Matrix.vandermonde (x_val p))ᵀ := by
    ext i j; simp only [V_mat, x_val, Matrix.transpose_apply, Matrix.vandermonde_apply, Matrix.of_apply,
      ← pow_mul]; congr 1; ring
  have hVdet : (V_mat p).det = ∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, (x_val p j - x_val p i) := by
    rw [hV, Matrix.det_transpose, Matrix.det_vandermonde]
  -- Factor out x_val p j from each (x_val p j - x_val p i) = x_val p j * (1 - ζ^{2(i - j)})
  let S0 : Finset (Fin (n + 1) × Fin (n + 1)) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun ij => ij.1 < ij.2)
  have hV_S0 : (V_mat p).det = (∏ ij ∈ S0, x_val p ij.2) *
      ∏ ij ∈ S0, (1 - (zeta p) ^ (2 * ((ij.1.val : ℤ) - ij.2.val))) := by
    rw [hVdet, ← Finset.prod_mul_distrib]
    have hprod_S0 : (∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, (x_val p j - x_val p i)) =
        ∏ ij ∈ S0, (x_val p ij.2 - x_val p ij.1) := by
      dsimp only [S0]
      rw [Finset.prod_filter, Finset.prod_product]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [← Finset.prod_filter]
      congr 1; ext j; simp [Finset.mem_Ioi]
    rw [hprod_S0]
    refine Finset.prod_congr rfl (fun ij _ => ?_)
    unfold x_val
    rw [← zpow_natCast (zeta p) (2 * ij.2.val), ← zpow_natCast (zeta p) (2 * ij.1.val),
      mul_sub, mul_one, ← zpow_add₀ (zeta_ne_zero p)]
    congr 2; push_cast; ring
  have hcard_S0 : S0.card = (n + 1) * n / 2 := by
    have h1 : S0.card = ∑ i : Fin (n + 1), (Finset.Ioi i).card := by
      dsimp only [S0]
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      dsimp only
      rw [← Finset.card_filter]
      congr 1; ext j; simp [Finset.mem_Ioi]
    rw [h1]
    have hc : ∀ i : Fin (n + 1), (Finset.Ioi i).card = n - i.val := by
      intro i
      have hbij : (Finset.Ioi i).card = (Finset.Ioo i.val (n + 1)).card := by
        refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
        · intro k hk; exact Finset.mem_Ioo.mpr ⟨Fin.lt_def.mp (Finset.mem_Ioi.mp hk), k.isLt⟩
        · intro a _ b _ h; exact Fin.ext h
        · intro m hm; rw [Finset.mem_Ioo] at hm; exact ⟨⟨m, hm.2⟩, Finset.mem_Ioi.mpr hm.1, rfl⟩
      rw [hbij, Nat.card_Ioo]; omega
    simp_rw [hc]
    rw [Fin.sum_univ_eq_sum_range (fun i => n - i)]
    have hrev : ∑ i ∈ Finset.range (n + 1), (n - i) = ∑ i ∈ Finset.range (n + 1), i := by
      refine Finset.sum_bij (fun i _ => n - i) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
      · intro a ha b hb h; rw [Finset.mem_range] at ha hb; omega
      · intro y hy; rw [Finset.mem_range] at hy; exact ⟨n - y, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hrev, Finset.sum_range_id, Nat.add_sub_cancel]
  -- Now (V_mat p).det ^ 4 = (∏ ij ∈ S0, x_val p ij.2)^4 * ∏ x ∈ Fin 4 ×ˢ S0, (1 - ζ^{2(x.2.1 - x.2.2)})
  -- And p^(n+1) = ∏ y ∈ Fin (n+1) ×ˢ Ico 1 p, (1 - ζ^y.2)!
  let S := (Finset.univ : Finset (Fin 4)) ×ˢ S0
  let T := (Finset.univ : Finset (Fin (n + 1))) ×ˢ Finset.Ico 1 p
  have hcard_eq : S.card = T.card := by
    rw [Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin, Nat.card_Ico, hcard_S0]
    have hdiv : 2 ∣ (n + 1) * n := by rw [mul_comm]; exact (Nat.even_mul_succ_self n).two_dvd
    have h2 : 4 * ((n + 1) * n / 2) = 2 * (2 * ((n + 1) * n / 2)) := by ring
    rw [h2, Nat.mul_div_cancel' hdiv]
    have hp1 : p - 1 = 2 * n := by omega
    rw [hp1]; ring
  have hS_prod : (∏ ij ∈ S0, (1 - (zeta p) ^ (2 * ((ij.1.val : ℤ) - ij.2.val)))) ^ 4 =
      ∏ x ∈ S, (1 - (zeta p) ^ (2 * ((x.2.1.val : ℤ) - x.2.2.val))) := by
    dsimp only [S]
    rw [Finset.prod_product]
    dsimp only
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hT_prod : (p : ℂ) ^ (n + 1) = ∏ y ∈ T, (1 - (zeta p) ^ (y.2 : ℤ)) := by
    dsimp only [T]
    rw [Finset.prod_product]
    dsimp only
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [← prod_one_sub_zeta]
    exact Finset.prod_congr rfl (fun k _ => by rw [zpow_natCast])
  have hnum_ndvd : ∀ x ∈ S, ¬ (p : ℤ) ∣ (2 * ((x.2.1.val : ℤ) - x.2.2.val)) := by
    intro x hx hd
    have hxS0 : x.2 ∈ S0 := (Finset.mem_product.mp hx).2
    have hlt : x.2.1.val < x.2.2.val := Fin.lt_def.mp (Finset.mem_filter.mp hxS0).2
    have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    have hd1 : (p : ℤ) ∣ (x.2.1.val : ℤ) - x.2.2.val := (hp_int.dvd_or_dvd hd).resolve_left (by
      intro h2p; have := Int.le_of_dvd (by norm_num) h2p; have := hp.two_le; omega)
    have hd2 : (p : ℤ) ∣ (x.2.2.val : ℤ) - x.2.1.val := by
      have : (x.2.2.val : ℤ) - x.2.1.val = -((x.2.1.val : ℤ) - x.2.2.val) := by ring
      rw [this]; exact dvd_neg.mpr hd1
    have hle := Int.le_of_dvd (by omega) hd2
    have := x.2.2.isLt; omega
  have hden_ndvd : ∀ y ∈ T, ¬ (p : ℤ) ∣ (y.2 : ℤ) := by
    intro y hy hd
    have hyI := Finset.mem_Ico.mp (Finset.mem_product.mp hy).2
    have hle := Int.le_of_dvd (by omega) hd
    omega
  have hratio_mem : (∏ x ∈ S, (1 - (zeta p) ^ (2 * ((x.2.1.val : ℤ) - x.2.2.val)))) /
      (∏ y ∈ T, (1 - (zeta p) ^ (y.2 : ℤ))) ∈ R :=
    prod_one_sub_zeta_div_mem_adjoin S T _ _ hcard_eq hnum_ndvd hden_ndvd
  have hx_mem : (∏ ij ∈ S0, x_val p ij.2) ^ 4 ∈ R := by
    refine Subalgebra.pow_mem R (Subalgebra.prod_mem R (fun ij _ => ?_)) 4
    unfold x_val
    exact Subalgebra.pow_mem R (Algebra.subset_adjoin (Set.mem_singleton _)) _
  have heq : (V_mat p).det ^ 4 / (p : ℂ) ^ (n + 1) =
      (∏ ij ∈ S0, x_val p ij.2) ^ 4 *
        ((∏ x ∈ S, (1 - (zeta p) ^ (2 * ((x.2.1.val : ℤ) - x.2.2.val)))) /
          (∏ y ∈ T, (1 - (zeta p) ^ (y.2 : ℤ)))) := by
    rw [hV_S0, mul_pow, hS_prod, hT_prod, mul_div_assoc]
  rw [heq]
  exact Subalgebra.mul_mem R hx_mem hratio_mem

/-- `((H_mat p).det)⁻¹ ∈ ℤ[ζ_p]` via Wang–Wu's `G H G` reduction and Cauchy determinant Lemma 2.1. -/
lemma det_H_inv_mem_adjoin (hp2 : p ≠ 2) :
    ((H_mat p).det)⁻¹ ∈ Algebra.adjoin ℤ ({zeta p} : Set ℂ) := by
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  let n := (p - 1) / 2
  have h2n : 2 * n + 1 = p := by omega
  let R := Algebra.adjoin ℤ ({zeta p} : Set ℂ)
  have hlegm1_sq : (legendreSym p (-1) : ℂ) ^ 2 = 1 := by
    rw [legendreSym.at_neg_one hp2]
    by_cases h4 : p % 4 = 1
    · rw [ZMod.χ₄_nat_one_mod_four h4]; norm_num
    · rw [ZMod.χ₄_nat_three_mod_four (by omega)]; norm_num
  have hlegm1_cases : (legendreSym p (-1) : ℂ) = 1 ∨ (legendreSym p (-1) : ℂ) = -1 :=
    sq_eq_one_iff.mp hlegm1_sq
  have hleg_fin_sq : ∀ i : Fin n, (legendreSym p (i.val + 1 : ℕ) : ℂ) ^ 2 = 1 := by
    intro i
    have hiZ : (((i.val + 1 : ℕ) : ℤ) : ZMod p) ≠ 0 := by
      intro h0; have := congrArg ZMod.val h0
      have hilt : i.val + 1 < p := by have := i.isLt; omega
      rw [Int.cast_natCast, ZMod.val_natCast_of_lt hilt, ZMod.val_zero] at this; omega
    rcases quadraticChar_dichotomy hiZ with h | h
    · have h1 : legendreSym p ((i.val + 1 : ℕ) : ℤ) = 1 := by simpa [legendreSym] using h
      rw [h1]; norm_num
    · have h1 : legendreSym p ((i.val + 1 : ℕ) : ℤ) = -1 := by simpa [legendreSym] using h
      rw [h1]; norm_num
  -- Define G_mat = diag(1, (1/p)ζ, ..., (n/p)ζ^n)
  let G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.diagonal fun i =>
    if i = 0 then 1 else (legendreSym p i.val : ℂ) * (zeta p) ^ i.val
  -- Define u_i = ((i+1)/p) * ζ^{i+1}, v_j = (-1/p) * ((j+1)/p) * ζ^{j+1} for i, j : Fin n
  let u : Fin n → ℂ := fun i => (legendreSym p (i.val + 1 : ℕ) : ℂ) * (zeta p) ^ (i.val + 1)
  let v : Fin n → ℂ := fun j =>
    (legendreSym p (-1) : ℂ) * (legendreSym p (j.val + 1 : ℕ) : ℂ) * (zeta p) ^ (j.val + 1)
  have huv_ne : ∀ i j : Fin n, 1 + u i * v j ≠ 0 := by
    intro i j
    have hndvd : ¬ (p : ℤ) ∣ ((i.val + 1 : ℤ) + (j.val + 1)) := by
      intro hd; have hle := Int.le_of_dvd (by omega) hd; have := i.isLt; have := j.isLt; omega
    have hmul : u i * v j =
        ((legendreSym p (-1) : ℂ) * (legendreSym p (i.val + 1 : ℕ) : ℂ) * (legendreSym p (j.val + 1 : ℕ) : ℂ)) *
          (zeta p) ^ ((i.val + 1 : ℤ) + (j.val + 1)) := by
      dsimp only [u, v]
      rw [← zpow_natCast (zeta p) (i.val + 1), ← zpow_natCast (zeta p) (j.val + 1)]
      have hz : (zeta p) ^ ((i.val + 1 : ℕ) : ℤ) * (zeta p) ^ ((j.val + 1 : ℕ) : ℤ) =
          (zeta p) ^ ((i.val + 1 : ℤ) + (j.val + 1)) := by
        rw [← zpow_add₀ (zeta_ne_zero p)]; push_cast; rfl
      calc (legendreSym p (i.val + 1 : ℕ) : ℂ) * (zeta p) ^ ((i.val + 1 : ℕ) : ℤ) *
            ((legendreSym p (-1) : ℂ) * (legendreSym p (j.val + 1 : ℕ) : ℂ) * (zeta p) ^ ((j.val + 1 : ℕ) : ℤ))
          = ((legendreSym p (-1) : ℂ) * (legendreSym p (i.val + 1 : ℕ) : ℂ) * (legendreSym p (j.val + 1 : ℕ) : ℂ)) *
            ((zeta p) ^ ((i.val + 1 : ℕ) : ℤ) * (zeta p) ^ ((j.val + 1 : ℕ) : ℤ)) := by ring
        _ = _ := by rw [hz]
    rw [hmul]
    have hsgn : (legendreSym p (-1) : ℂ) * (legendreSym p (i.val + 1 : ℕ) : ℂ) * (legendreSym p (j.val + 1 : ℕ) : ℂ) = 1 ∨
        (legendreSym p (-1) : ℂ) * (legendreSym p (i.val + 1 : ℕ) : ℂ) * (legendreSym p (j.val + 1 : ℕ) : ℂ) = -1 := by
      have hsq : ((legendreSym p (-1) : ℂ) * (legendreSym p (i.val + 1 : ℕ) : ℂ) * (legendreSym p (j.val + 1 : ℕ) : ℂ)) ^ 2 = 1 := by
        rw [mul_pow, mul_pow, hlegm1_sq, hleg_fin_sq i, hleg_fin_sq j]; norm_num
      exact sq_eq_one_iff.mp hsq
    rcases hsgn with h | h <;> rw [h]
    · rw [one_mul]; exact one_add_zeta_ne_zero hp2 hndvd
    · rw [neg_one_mul, ← sub_eq_add_neg]
      intro h0; exact hndvd ((zeta_zpow_eq_one_iff _).mp (sub_eq_zero.mp h0).symm)
  -- Right-multiply G * H * G by upper-triangular E (det 1) that subtracts (-1/p) * col 0 from cols 1..n
  let E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun k j =>
    if k = j then 1 else if k = 0 then -(legendreSym p (-1) : ℂ) else 0
  have hE_det : E.det = 1 := by
    have htri : E.BlockTriangular id := by
      intro k j hjk
      simp only [id_eq] at hjk
      simp only [E, Matrix.of_apply]
      have hk0 : k ≠ 0 := by intro h; subst h; exact absurd hjk (not_lt.mpr (Fin.zero_le j))
      rw [if_neg (ne_of_gt hjk), if_neg hk0]
    rw [Matrix.det_of_isUpperTriangular htri]; simp [E]
  -- Compute entries of GHG := G * H * G
  have hGHG00 : (G * H_mat p * G) 0 0 = 1 := by
    simp [G, H_mat]
  have hGHG0j : ∀ j : Fin n, (G * H_mat p * G) 0 j.succ = (legendreSym p (-1) : ℂ) := by
    intro j
    simp only [G, H_mat, U_mat, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply,
      ↓reduceIte, Fin.succ_ne_zero, Fin.val_zero, Nat.cast_zero, legendreSym.at_zero, Int.cast_zero,
      zero_mul, zero_add, neg_zero, zero_sub, one_mul, Fin.val_succ]
    have hleg_neg : (legendreSym p (-((j.val + 1 : ℕ) : ℤ)) : ℂ) =
        (legendreSym p (-1) : ℂ) * (legendreSym p (j.val + 1 : ℕ) : ℂ) := by
      rw [← neg_one_mul, legendreSym.mul]; push_cast; rfl
    have hz1 : (zeta p) ^ (-2 * ((j.val + 1 : ℕ) : ℤ) - 0) =
        (zeta p) ^ (-((j.val + 1 : ℕ) : ℤ)) * (zeta p) ^ (-((j.val + 1 : ℕ) : ℤ)) := by
      rw [← zpow_add₀ (zeta_ne_zero p)]; congr 1; ring
    have hz2 : (zeta p) ^ (-((j.val + 1 : ℕ) : ℤ)) * (zeta p) ^ (j.val + 1) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ (zeta_ne_zero p)]; simp
    have hzj_ne : (zeta p) ^ (-((j.val + 1 : ℕ) : ℤ)) ≠ 0 := zpow_ne_zero _ (zeta_ne_zero p)
    have hlj_cases := sq_eq_one_iff.mp (hleg_fin_sq j)
    rw [hleg_neg, hz1, add_zero]
    field_simp [hzj_ne]
    rw [hleg_fin_sq j, mul_one, mul_assoc, hz2, mul_one]
  have hGHGi0 : ∀ i : Fin n,
      (G * H_mat p * G) i.succ 0 = (legendreSym p (i.val + 1 : ℕ) : ℂ) * (zeta p) ^ (-((i.val + 1 : ℕ) : ℤ)) := by
    intro i
    simp only [G, H_mat, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply,
      Fin.succ_ne_zero, ↓reduceIte, mul_one, Fin.val_succ]
    rw [mul_assoc]; congr 1
    rw [← zpow_natCast, ← zpow_add₀ (zeta_ne_zero p)]; congr 1; push_cast; ring
  have hGHGij : ∀ i j : Fin n,
      (G * H_mat p * G) i.succ j.succ - (legendreSym p (-1) : ℂ) * (G * H_mat p * G) i.succ 0 =
        ((legendreSym p (-1) : ℂ) * (legendreSym p (i.val + 1 : ℕ) : ℂ) *
          (zeta p) ^ (-((i.val + 1 : ℕ) : ℤ)) * ((zeta p) ^ (2 * (i.val + 1)) - 1)) *
        (1 + u i * v j)⁻¹ := by
    intro i j
    rw [hGHGi0 i]
    simp only [G, H_mat, U_mat, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply,
      Fin.succ_ne_zero, ↓reduceIte, Fin.val_succ]
    have hleg_neg : (legendreSym p (-((j.val + 1 : ℕ) : ℤ)) : ℂ) =
        (legendreSym p (-1) : ℂ) * (legendreSym p (j.val + 1 : ℕ) : ℂ) := by
      rw [← neg_one_mul, legendreSym.mul]; push_cast; rfl
    let zi : ℂ := (zeta p) ^ (i.val + 1)
    let zj : ℂ := (zeta p) ^ (j.val + 1)
    have hzi_ne : zi ≠ 0 := pow_ne_zero _ (zeta_ne_zero p)
    have hzj_ne : zj ≠ 0 := pow_ne_zero _ (zeta_ne_zero p)
    have hzi_inv : (zeta p) ^ (-((i.val + 1 : ℕ) : ℤ)) = zi⁻¹ := by
      dsimp only [zi]; rw [← zpow_natCast, _root_.zpow_neg]
    have h2i : (zeta p) ^ (2 * (i.val + 1)) = zi ^ 2 := by
      dsimp only [zi]; rw [← pow_mul, mul_comm]
    have hnum1 : (zeta p) ^ (-((j.val + 1 : ℕ) : ℤ) - 2 * ((i.val + 1 : ℕ) : ℤ)) = (zi ^ 2 * zj)⁻¹ := by
      dsimp only [zi, zj]
      rw [← pow_mul, ← pow_add, ← zpow_natCast (zeta p), ← _root_.zpow_neg]
      congr 1; push_cast; ring
    have hnum2 : (zeta p) ^ (-2 * ((j.val + 1 : ℕ) : ℤ) - ((i.val + 1 : ℕ) : ℤ)) = (zi * zj ^ 2)⁻¹ := by
      dsimp only [zi, zj]
      rw [← pow_mul, ← pow_add, ← zpow_natCast (zeta p), ← _root_.zpow_neg]
      congr 1; push_cast; ring
    have hden_z : (zeta p) ^ (-((i.val + 1 : ℕ) : ℤ) - ((j.val + 1 : ℕ) : ℤ)) = (zi * zj)⁻¹ := by
      dsimp only [zi, zj]
      rw [← pow_add, ← zpow_natCast (zeta p), ← _root_.zpow_neg]
      congr 1; push_cast; ring
    rw [hleg_neg, hzi_inv, h2i, hnum1, hnum2, hden_z]
    dsimp only [u, v]
    change ((legendreSym p (i.val + 1 : ℕ) : ℂ) * zi) * (((legendreSym p (i.val + 1 : ℕ) : ℂ) * (zi ^ 2 * zj)⁻¹ + ((legendreSym p (-1) : ℂ) * (legendreSym p (j.val + 1 : ℕ) : ℂ)) * (zi * zj ^ 2)⁻¹) / ((zi * zj)⁻¹ + (legendreSym p (i.val + 1 : ℕ) : ℂ) * ((legendreSym p (-1) : ℂ) * (legendreSym p (j.val + 1 : ℕ) : ℂ)))) * ((legendreSym p (j.val + 1 : ℕ) : ℂ) * zj) - (legendreSym p (-1) : ℂ) * ((legendreSym p (i.val + 1 : ℕ) : ℂ) * zi⁻¹) = ((legendreSym p (-1) : ℂ) * (legendreSym p (i.val + 1 : ℕ) : ℂ) * zi⁻¹ * (zi ^ 2 - 1)) * (1 + (legendreSym p (i.val + 1 : ℕ) : ℂ) * zi * ((legendreSym p (-1) : ℂ) * (legendreSym p (j.val + 1 : ℕ) : ℂ) * zj))⁻¹
    have hden_ne := huv_ne i j
    dsimp only [u, v] at hden_ne
    change 1 + (legendreSym p (i.val + 1 : ℕ) : ℂ) * zi * ((legendreSym p (-1) : ℂ) * (legendreSym p (j.val + 1 : ℕ) : ℂ) * zj) ≠ 0 at hden_ne
    have hden_eq : (zi * zj)⁻¹ + (legendreSym p (i.val + 1 : ℕ) : ℂ) *
        ((legendreSym p (-1) : ℂ) * (legendreSym p (j.val + 1 : ℕ) : ℂ)) =
        (zi * zj)⁻¹ * (1 + (legendreSym p (i.val + 1 : ℕ) : ℂ) * zi *
          ((legendreSym p (-1) : ℂ) * (legendreSym p (j.val + 1 : ℕ) : ℂ) * zj)) := by
      field_simp [hzi_ne, hzj_ne]
    rw [hden_eq]
    have hli_cases := sq_eq_one_iff.mp (hleg_fin_sq i)
    have hlj_cases := sq_eq_one_iff.mp (hleg_fin_sq j)
    let D : ℂ := 1 + (legendreSym p (i.val + 1 : ℕ) : ℂ) * zi *
      ((legendreSym p (-1) : ℂ) * (legendreSym p (j.val + 1 : ℕ) : ℂ) * zj)
    have hD_ne : D ≠ 0 := hden_ne
    have hzz_ne : zi * zj ≠ 0 := mul_ne_zero hzi_ne hzj_ne
    have hfrac : ((legendreSym p (i.val + 1 : ℕ) : ℂ) * (zi ^ 2 * zj)⁻¹ +
        ((legendreSym p (-1) : ℂ) * (legendreSym p (j.val + 1 : ℕ) : ℂ)) * (zi * zj ^ 2)⁻¹) /
        ((zi * zj)⁻¹ * D) =
        ((legendreSym p (i.val + 1 : ℕ) : ℂ) * zi⁻¹ +
          ((legendreSym p (-1) : ℂ) * (legendreSym p (j.val + 1 : ℕ) : ℂ)) * zj⁻¹) / D := by
      have hnum : (legendreSym p (i.val + 1 : ℕ) : ℂ) * (zi ^ 2 * zj)⁻¹ +
          ((legendreSym p (-1) : ℂ) * (legendreSym p (j.val + 1 : ℕ) : ℂ)) * (zi * zj ^ 2)⁻¹ =
          (zi * zj)⁻¹ * ((legendreSym p (i.val + 1 : ℕ) : ℂ) * zi⁻¹ +
            ((legendreSym p (-1) : ℂ) * (legendreSym p (j.val + 1 : ℕ) : ℂ)) * zj⁻¹) := by
        rw [sq, sq, mul_inv, mul_inv, mul_inv, mul_inv, mul_inv]; ring
      rw [hnum, mul_div_mul_left _ _ (inv_ne_zero hzz_ne)]
    change ((legendreSym p (i.val + 1 : ℕ) : ℂ) * zi) *
        (((legendreSym p (i.val + 1 : ℕ) : ℂ) * (zi ^ 2 * zj)⁻¹ +
          ((legendreSym p (-1) : ℂ) * (legendreSym p (j.val + 1 : ℕ) : ℂ)) * (zi * zj ^ 2)⁻¹) /
          ((zi * zj)⁻¹ * D)) * ((legendreSym p (j.val + 1 : ℕ) : ℂ) * zj) -
        (legendreSym p (-1) : ℂ) * ((legendreSym p (i.val + 1 : ℕ) : ℂ) * zi⁻¹) =
        ((legendreSym p (-1) : ℂ) * (legendreSym p (i.val + 1 : ℕ) : ℂ) * zi⁻¹ * (zi ^ 2 - 1)) * D⁻¹
    rw [hfrac]
    refine mul_right_cancel₀ (mul_ne_zero hzi_ne hD_ne) ?_
    have hL : (((legendreSym p (i.val + 1 : ℕ) : ℂ) * zi) *
        (((legendreSym p (i.val + 1 : ℕ) : ℂ) * zi⁻¹ +
          ((legendreSym p (-1) : ℂ) * (legendreSym p (j.val + 1 : ℕ) : ℂ)) * zj⁻¹) / D) *
        ((legendreSym p (j.val + 1 : ℕ) : ℂ) * zj) -
        (legendreSym p (-1) : ℂ) * ((legendreSym p (i.val + 1 : ℕ) : ℂ) * zi⁻¹)) * (zi * D) =
        ((legendreSym p (i.val + 1 : ℕ) : ℂ) ^ 2 * (legendreSym p (j.val + 1 : ℕ) : ℂ) * zi * zj +
          (legendreSym p (-1) : ℂ) * (legendreSym p (i.val + 1 : ℕ) : ℂ) * (legendreSym p (j.val + 1 : ℕ) : ℂ) ^ 2 * zi ^ 2) -
        (legendreSym p (-1) : ℂ) * (legendreSym p (i.val + 1 : ℕ) : ℂ) * D := by
      have h1 : (((legendreSym p (i.val + 1 : ℕ) : ℂ) * zi) *
          (((legendreSym p (i.val + 1 : ℕ) : ℂ) * zi⁻¹ +
            ((legendreSym p (-1) : ℂ) * (legendreSym p (j.val + 1 : ℕ) : ℂ)) * zj⁻¹) / D) *
          ((legendreSym p (j.val + 1 : ℕ) : ℂ) * zj)) * (zi * D) =
          (legendreSym p (i.val + 1 : ℕ) : ℂ) * (legendreSym p (j.val + 1 : ℕ) : ℂ) * zi *
            ((legendreSym p (i.val + 1 : ℕ) : ℂ) * (zi * zi⁻¹) * zj +
              (legendreSym p (-1) : ℂ) * (legendreSym p (j.val + 1 : ℕ) : ℂ) * zi * (zj * zj⁻¹)) * (D / D) := by
        ring
      rw [sub_mul, h1, mul_inv_cancel₀ hzi_ne, mul_inv_cancel₀ hzj_ne, div_self hD_ne]
      have h2 : (legendreSym p (-1) : ℂ) * ((legendreSym p (i.val + 1 : ℕ) : ℂ) * zi⁻¹) * (zi * D) =
          (legendreSym p (-1) : ℂ) * (legendreSym p (i.val + 1 : ℕ) : ℂ) * (zi⁻¹ * zi) * D := by ring
      rw [h2, inv_mul_cancel₀ hzi_ne]; ring
    have hR : ((legendreSym p (-1) : ℂ) * (legendreSym p (i.val + 1 : ℕ) : ℂ) * zi⁻¹ * (zi ^ 2 - 1)) * D⁻¹ * (zi * D) =
        (legendreSym p (-1) : ℂ) * (legendreSym p (i.val + 1 : ℕ) : ℂ) * (zi ^ 2 - 1) := by
      have h1 : ((legendreSym p (-1) : ℂ) * (legendreSym p (i.val + 1 : ℕ) : ℂ) * zi⁻¹ * (zi ^ 2 - 1)) * D⁻¹ * (zi * D) =
          (legendreSym p (-1) : ℂ) * (legendreSym p (i.val + 1 : ℕ) : ℂ) * (zi ^ 2 - 1) * (zi⁻¹ * zi) * (D⁻¹ * D) := by ring
      rw [h1, inv_mul_cancel₀ hzi_ne, inv_mul_cancel₀ hD_ne]; ring
    rw [hL, hR]
    dsimp only [D]
    rcases hlegm1_cases with hm | hm <;> rcases hli_cases with hi' | hi' <;> rcases hlj_cases with hj' | hj' <;>
      rw [hm, hi', hj'] <;> ring
  -- Expand (G * H * G * E).det along row 0!
  let N : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => (1 + u i * v j)⁻¹
  have hGHGE_det : (G * H_mat p * G * E).det =
      (∏ i : Fin n, ((legendreSym p (-1) : ℂ) * (legendreSym p (i.val + 1 : ℕ) : ℂ) *
        (zeta p) ^ (-((i.val + 1 : ℕ) : ℤ)) * (-1 : ℂ))) *
      (∏ i : Fin n, (1 - (zeta p) ^ (2 * (i.val + 1)))) * N.det := by
    let GHG := G * H_mat p * G
    change (GHG * E).det = _
    have hrow0 : ∀ j, (GHG * E) 0 j = if j = 0 then 1 else 0 := by
      intro j
      simp only [Matrix.mul_apply, E, Matrix.of_apply]
      by_cases hj : j = 0
      · subst hj; rw [if_pos rfl]
        rw [Finset.sum_eq_single (0 : Fin (n + 1))]
        · simp only [↓reduceIte, mul_one]; exact hGHG00
        · intro k _ hk; rw [if_neg hk, if_neg hk, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hj]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1)))]
        rw [if_neg (Ne.symm hj), if_pos rfl]
        have h00 : GHG 0 0 = 1 := hGHG00
        rw [h00]
        have hrest : ∑ k ∈ Finset.univ.erase (0 : Fin (n + 1)),
            GHG 0 k * (if k = j then 1 else if k = 0 then -(legendreSym p (-1) : ℂ) else 0) =
            GHG 0 j := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro k hk hkj; rw [if_neg hkj, if_neg (Finset.mem_erase.mp hk).1, mul_zero]
          · intro h; exact absurd (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩) h
        rw [hrest]
        have hj_eq : j = (j.pred hj).succ := (Fin.succ_pred j hj).symm
        dsimp only [GHG]; rw [hj_eq, hGHG0j]; ring
    have hsub : (GHG * E).submatrix Fin.succ Fin.succ =
        Matrix.diagonal (fun i : Fin n =>
          (legendreSym p (-1) : ℂ) * (legendreSym p (i.val + 1 : ℕ) : ℂ) *
            (zeta p) ^ (-((i.val + 1 : ℕ) : ℤ)) * (-1 : ℂ) * (1 - (zeta p) ^ (2 * (i.val + 1)))) * N := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.diagonal_mul, N, Matrix.of_apply]
      simp only [Matrix.mul_apply, E, Matrix.of_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1)))]
      rw [if_neg (Fin.succ_ne_zero j).symm, if_pos rfl]
      have hrest : ∑ k ∈ Finset.univ.erase (0 : Fin (n + 1)),
          GHG i.succ k *
            (if k = j.succ then 1 else if k = 0 then -(legendreSym p (-1) : ℂ) else 0) =
          GHG i.succ j.succ := by
        rw [Finset.sum_eq_single j.succ]
        · simp
        · intro k hk hkj; rw [if_neg hkj, if_neg (Finset.mem_erase.mp hk).1, mul_zero]
        · intro h; exact absurd (Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, Finset.mem_univ _⟩) h
      rw [hrest]
      have heq : GHG i.succ 0 * -(legendreSym p (-1) : ℂ) + GHG i.succ j.succ =
          GHG i.succ j.succ - (legendreSym p (-1) : ℂ) * GHG i.succ 0 := by ring
      rw [heq, hGHGij i j]; ring
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (0 : Fin (n + 1))]
    · simp only [Fin.val_zero, pow_zero, one_mul, hrow0, ↓reduceIte, Fin.succAbove_zero]
      rw [hsub, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_mul_distrib]
    · intro j _ hj; rw [hrow0 j, if_neg hj, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Now prove ((∏ i : Fin n, (1 - (zeta p) ^ (2 * (i.val + 1)))) * N.det)⁻¹ ∈ R using Cauchy Lemma 2.1!
  have hPN_inv_mem : ((∏ i : Fin n, (1 - (zeta p) ^ (2 * (i.val + 1)))) * N.det)⁻¹ ∈ R := by
    have hNdet : N.det =
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (u i - u j) * (v j - v i)) /
          (∏ i : Fin n, ∏ j : Fin n, (1 + u i * v j)) :=
      det_cauchy_one_add u v huv_ne
    -- Simplify numerator and denominator of N.det:
    -- v j - v i = (-1/p) * (u j - u i) = -(-1/p) * (u i - u j)
    -- So (u i - u j) * (v j - v i) = -(-1/p) * (u j - u i)^2!
    let S_lt : Finset (Fin n × Fin n) := (Finset.univ ×ˢ Finset.univ).filter (fun ij => ij.1 < ij.2)
    have hnum_eq : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (u i - u j) * (v j - v i)) =
        (∏ _ij ∈ S_lt, (-(legendreSym p (-1) : ℂ))) *
        (∏ ij ∈ S_lt, (u ij.2 - u ij.1)) ^ 2 := by
      have h1 : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (u i - u j) * (v j - v i)) =
          ∏ ij ∈ S_lt, ((-(legendreSym p (-1) : ℂ)) * (u ij.2 - u ij.1) ^ 2) := by
        dsimp only [S_lt]
        rw [Finset.prod_filter, Finset.prod_product]
        refine Finset.prod_congr rfl (fun i _ => ?_)
        rw [← Finset.prod_filter]
        have hset : Finset.univ.filter (fun j : Fin n => i < j) = Finset.Ioi i := by ext j; simp
        rw [hset]
        refine Finset.prod_congr rfl (fun j _ => ?_)
        have hv : v j - v i = (legendreSym p (-1) : ℂ) * (u j - u i) := by dsimp only [u, v]; ring
        rw [hv]; ring
      rw [h1, Finset.prod_mul_distrib, Finset.prod_pow]
    have hden_eq : (∏ i : Fin n, ∏ j : Fin n, (1 + u i * v j)) =
        (∏ j : Fin n, (1 + (legendreSym p (-1) : ℂ) * (zeta p) ^ (2 * (j.val + 1)))) *
        (∏ ij ∈ S_lt, (1 + u ij.1 * v ij.2)) ^ 2 := by
      -- Split Fin n × Fin n into diag, i < j, and j < i (symmetric since u i * v j = u j * v i)!
      have hsym : ∀ i j : Fin n, u i * v j = u j * v i := fun i j => by dsimp only [u, v]; ring
      have hdiag : ∀ j : Fin n, 1 + u j * v j = 1 + (legendreSym p (-1) : ℂ) * (zeta p) ^ (2 * (j.val + 1)) := by
        intro j; dsimp only [u, v]
        have hz : (zeta p) ^ (j.val + 1) * (zeta p) ^ (j.val + 1) = (zeta p) ^ (2 * (j.val + 1)) := by
          rw [← pow_add]; congr 1; ring
        calc 1 + (legendreSym p (j.val + 1 : ℕ) : ℂ) * (zeta p) ^ (j.val + 1) *
              ((legendreSym p (-1) : ℂ) * (legendreSym p (j.val + 1 : ℕ) : ℂ) * (zeta p) ^ (j.val + 1))
            = 1 + (legendreSym p (-1) : ℂ) * ((legendreSym p (j.val + 1 : ℕ) : ℂ) ^ 2) *
              ((zeta p) ^ (j.val + 1) * (zeta p) ^ (j.val + 1)) := by ring
          _ = 1 + (legendreSym p (-1) : ℂ) * (zeta p) ^ (2 * (j.val + 1)) := by
              rw [hleg_fin_sq j, hz]; ring
      let S_gt : Finset (Fin n × Fin n) := (Finset.univ ×ˢ Finset.univ).filter (fun ij => ij.2 < ij.1)
      let S_eq : Finset (Fin n × Fin n) := (Finset.univ ×ˢ Finset.univ).filter (fun ij => ij.1 = ij.2)
      have hpart : (Finset.univ : Finset (Fin n)) ×ˢ Finset.univ = S_eq ∪ (S_lt ∪ S_gt) := by
        ext ⟨i, j⟩
        simp only [S_eq, S_lt, S_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
          Finset.mem_univ, true_and]
        exact ⟨fun _ => by rcases lt_trichotomy i j with h | h | h <;> [right; left; right] <;> [left; skip; right] <;> exact h,
          fun _ => trivial⟩
      have hd1 : Disjoint S_lt S_gt := by
        rw [Finset.disjoint_left]; intro ⟨i, j⟩ h1 h2
        simp [S_lt, S_gt] at h1 h2; exact absurd h1 (not_lt.mpr h2.le)
      have hd2 : Disjoint S_eq (S_lt ∪ S_gt) := by
        rw [Finset.disjoint_left]; intro ⟨i, j⟩ h1 h2
        simp only [S_eq, S_lt, S_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at h1 h2; subst h1; rcases h2 with h | h <;> exact lt_irrefl _ h
      have hpp : (∏ i : Fin n, ∏ j : Fin n, (1 + u i * v j)) = ∏ ij ∈ (Finset.univ : Finset (Fin n)) ×ˢ Finset.univ, (1 + u ij.1 * v ij.2) := by
        rw [Finset.prod_product]
      rw [hpp, hpart, Finset.prod_union hd2, Finset.prod_union hd1]
      have hSeq : (∏ ij ∈ S_eq, (1 + u ij.1 * v ij.2)) =
          ∏ j : Fin n, (1 + (legendreSym p (-1) : ℂ) * (zeta p) ^ (2 * (j.val + 1))) := by
        refine Finset.prod_bij (fun ij _ => ij.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro a ha b hb h
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          exact Prod.ext h (by rw [← ha', ← hb', h])
        · intro j _; exact ⟨(j, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩, rfl⟩
        · intro ij hij; rw [← (Finset.mem_filter.mp hij).2, hdiag]
      have hSgt : (∏ ij ∈ S_gt, (1 + u ij.1 * v ij.2)) = ∏ ij ∈ S_lt, (1 + u ij.1 * v ij.2) := by
        refine Finset.prod_bij (fun ij _ => (ij.2, ij.1)) ?_ ?_ ?_ ?_
        · intro ij hij; simp [S_gt, S_lt] at hij ⊢; exact hij
        · intro a _ b _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro ij hij; exact ⟨(ij.2, ij.1), by simp [S_gt, S_lt] at hij ⊢; exact hij, rfl⟩
        · intro ij _; rw [hsym]
      rw [hSeq, hSgt, sq]
    -- Factor u j - u i = ((j+1)/p) * ζ^{j+1} * (1 - ((i+1)/p)((j+1)/p) ζ^{i - j})
    let ε : Fin n → Fin n → ℤ := fun i j => legendreSym p (i.val + 1 : ℕ) * legendreSym p (j.val + 1 : ℕ)
    have hε_cases : ∀ i j : Fin n, ε i j = 1 ∨ ε i j = -1 := by
      intro i j
      have hsq : ((ε i j : ℤ) : ℂ) ^ 2 = 1 := by
        dsimp only [ε]; rw [Int.cast_mul, mul_pow, hleg_fin_sq i, hleg_fin_sq j]; norm_num
      rcases sq_eq_one_iff.mp hsq with h | h <;> [left; right] <;> exact_mod_cast h
    have hnum_fac : ∀ ij ∈ S_lt,
        u ij.2 - u ij.1 =
          ((legendreSym p (ij.2.val + 1 : ℕ) : ℂ) * (zeta p) ^ (ij.2.val + 1)) *
            (1 - (ε ij.1 ij.2 : ℂ) * (zeta p) ^ ((ij.1.val : ℤ) - ij.2.val)) := by
      intro ij _
      dsimp only [u, ε]
      rw [Int.cast_mul]
      have hz : (zeta p) ^ (ij.2.val + 1) * (zeta p) ^ ((ij.1.val : ℤ) - ij.2.val) = (zeta p) ^ (ij.1.val + 1) := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (zeta_ne_zero p)]; congr 1; push_cast; ring
      calc (legendreSym p (ij.2.val + 1 : ℕ) : ℂ) * (zeta p) ^ (ij.2.val + 1) -
            (legendreSym p (ij.1.val + 1 : ℕ) : ℂ) * (zeta p) ^ (ij.1.val + 1)
          = (legendreSym p (ij.2.val + 1 : ℕ) : ℂ) * (zeta p) ^ (ij.2.val + 1) -
            ((legendreSym p (ij.2.val + 1 : ℕ) : ℂ) ^ 2) * (legendreSym p (ij.1.val + 1 : ℕ) : ℂ) *
            ((zeta p) ^ (ij.2.val + 1) * (zeta p) ^ ((ij.1.val : ℤ) - ij.2.val)) := by
              rw [hleg_fin_sq ij.2, hz, one_mul]
        _ = _ := by ring
    have hden_fac : ∀ ij ∈ S_lt,
        1 + u ij.1 * v ij.2 =
          1 + (legendreSym p (-1) : ℂ) * (ε ij.1 ij.2 : ℂ) * (zeta p) ^ ((ij.1.val + 1 : ℤ) + (ij.2.val + 1)) := by
      intro ij _
      dsimp only [u, v, ε]; rw [Int.cast_mul]
      have hz : (zeta p) ^ (ij.1.val + 1) * (zeta p) ^ (ij.2.val + 1) =
          (zeta p) ^ ((ij.1.val + 1 : ℤ) + (ij.2.val + 1)) := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (zeta_ne_zero p)]; push_cast; rfl
      calc 1 + (legendreSym p (ij.1.val + 1 : ℕ) : ℂ) * (zeta p) ^ (ij.1.val + 1) *
            ((legendreSym p (-1) : ℂ) * (legendreSym p (ij.2.val + 1 : ℕ) : ℂ) * (zeta p) ^ (ij.2.val + 1))
          = 1 + (legendreSym p (-1) : ℂ) * ((legendreSym p (ij.1.val + 1 : ℕ) : ℂ) * (legendreSym p (ij.2.val + 1 : ℕ) : ℂ)) *
            ((zeta p) ^ (ij.1.val + 1) * (zeta p) ^ (ij.2.val + 1)) := by ring
        _ = _ := by rw [hz]
    have hdiff_ndvd : ∀ ij ∈ S_lt, ¬ (p : ℤ) ∣ ((ij.1.val : ℤ) - ij.2.val) := by
      intro ij hij hd
      have hlt : ij.1.val < ij.2.val := Fin.lt_def.mp (Finset.mem_filter.mp hij).2
      have hd' : (p : ℤ) ∣ (ij.2.val : ℤ) - ij.1.val := by
        have : (ij.2.val : ℤ) - ij.1.val = -((ij.1.val : ℤ) - ij.2.val) := by ring
        rw [this]; exact dvd_neg.mpr hd
      have hle := Int.le_of_dvd (by omega) hd'
      have := ij.2.isLt; omega
    have hsum_ndvd : ∀ ij ∈ S_lt, ¬ (p : ℤ) ∣ ((ij.1.val + 1 : ℤ) + (ij.2.val + 1)) := by
      intro ij _ hd
      have hle := Int.le_of_dvd (by omega) hd
      have := ij.1.isLt; have := ij.2.isLt; omega
    -- Now split by p % 4 = 3 vs p % 4 = 1!
    have hpref_inv_mem : ((∏ _ij ∈ S_lt, (-(legendreSym p (-1) : ℂ))) *
        (∏ ij ∈ S_lt, ((legendreSym p (ij.2.val + 1 : ℕ) : ℂ) * (zeta p) ^ (ij.2.val + 1))) ^ 2)⁻¹ ∈ R := by
      have hinv1 : (∏ _ij ∈ S_lt, (-(legendreSym p (-1) : ℂ)))⁻¹ = ∏ _ij ∈ S_lt, (-(legendreSym p (-1) : ℂ)) := by
        rw [← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl (fun _ _ => ?_)
        rcases hlegm1_cases with h | h <;> rw [h] <;> norm_num
      have hinv2 : ((∏ ij ∈ S_lt, ((legendreSym p (ij.2.val + 1 : ℕ) : ℂ) * (zeta p) ^ (ij.2.val + 1))) ^ 2)⁻¹ =
          (∏ ij ∈ S_lt, ((legendreSym p (ij.2.val + 1 : ℕ) : ℂ) * (zeta p) ^ (-((ij.2.val + 1 : ℕ) : ℤ)))) ^ 2 := by
        rw [← inv_pow, ← Finset.prod_inv_distrib]
        congr 1
        refine Finset.prod_congr rfl (fun ij _ => ?_)
        rw [mul_inv, ← zpow_natCast, ← _root_.zpow_neg]
        congr 1
        rcases sq_eq_one_iff.mp (hleg_fin_sq ij.2) with h | h <;> rw [h] <;> norm_num
      rw [mul_inv, hinv1, hinv2]
      refine Subalgebra.mul_mem R (Subalgebra.prod_mem R (fun _ _ => Subalgebra.neg_mem R (Subalgebra.intCast_mem R _))) ?_
      refine Subalgebra.pow_mem R (Subalgebra.prod_mem R (fun ij _ =>
        Subalgebra.mul_mem R (Subalgebra.intCast_mem R _) (zeta_zpow_mem_adjoin _))) 2
    by_cases h4 : p % 4 = 3
    · -- Case p ≡ 3 (mod 4): (-1/p) = -1, so diag factor cancels ∏ (1 - ζ^{2j}) COMPLETELY!
      have hm1 : (legendreSym p (-1) : ℂ) = -1 := by
        rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_three_mod_four h4]; norm_num
      have hratio_each : ∀ ij ∈ S_lt,
          (1 + u ij.1 * v ij.2) / (1 - (ε ij.1 ij.2 : ℂ) * (zeta p) ^ ((ij.1.val : ℤ) - ij.2.val)) ∈ R := by
        intro ij hij
        rw [hden_fac ij hij, hm1]
        rcases hε_cases ij.1 ij.2 with hε | hε <;> rw [hε]
        · push_cast
          have h1 : 1 + -1 * 1 * (zeta p) ^ ((ij.1.val + 1 : ℤ) + (ij.2.val + 1)) =
              1 - (zeta p) ^ ((ij.1.val + 1 : ℤ) + (ij.2.val + 1)) := by ring
          have h2 : 1 - 1 * (zeta p) ^ ((ij.1.val : ℤ) - ij.2.val) =
              1 - (zeta p) ^ ((ij.1.val : ℤ) - ij.2.val) := by ring
          rw [h1, h2]
          exact one_sub_zeta_div_mem_adjoin (hsum_ndvd ij hij) (hdiff_ndvd ij hij)
        · push_cast
          have h1 : 1 + -1 * -1 * (zeta p) ^ ((ij.1.val + 1 : ℤ) + (ij.2.val + 1)) =
              1 + (zeta p) ^ ((ij.1.val + 1 : ℤ) + (ij.2.val + 1)) := by ring
          have h2 : 1 - -1 * (zeta p) ^ ((ij.1.val : ℤ) - ij.2.val) =
              1 + (zeta p) ^ ((ij.1.val : ℤ) - ij.2.val) := by ring
          rw [h1, h2, div_eq_mul_inv]
          exact Subalgebra.mul_mem R (one_add_zeta_mem_adjoin _) (one_add_zeta_inv_mem_adjoin hp2 (hdiff_ndvd ij hij))
      have hdiag_cancel : (∏ j : Fin n, (1 + (legendreSym p (-1) : ℂ) * (zeta p) ^ (2 * (j.val + 1)))) =
          ∏ j : Fin n, (1 - (zeta p) ^ (2 * (j.val + 1))) := by
        refine Finset.prod_congr rfl (fun j _ => by rw [hm1]; ring)
      have hdiag_ne : (∏ j : Fin n, (1 - (zeta p) ^ (2 * (j.val + 1)))) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr (fun j _ => ?_)
        intro h0
        have h1 : (zeta p) ^ ((2 * (j.val + 1) : ℕ) : ℤ) = 1 := by rw [zpow_natCast]; linear_combination -h0
        have hd := (zeta_zpow_eq_one_iff _).mp h1
        have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
        have hd2 : (p : ℤ) ∣ 2 * ((j.val + 1 : ℕ) : ℤ) := by rw [← Nat.cast_ofNat, ← Nat.cast_mul]; exact hd
        have hd1 : (p : ℤ) ∣ ((j.val + 1 : ℕ) : ℤ) := (hp_int.dvd_or_dvd hd2).resolve_left (by
          intro h2p; have := Int.le_of_dvd (by norm_num) h2p; have := hp.two_le; omega)
        have hle := Int.le_of_dvd (by omega) hd1
        have := j.isLt; omega
      have hfull_eq : ((∏ i : Fin n, (1 - (zeta p) ^ (2 * (i.val + 1)))) * N.det)⁻¹ =
          ((∏ _ij ∈ S_lt, (-(legendreSym p (-1) : ℂ))) *
            (∏ ij ∈ S_lt, ((legendreSym p (ij.2.val + 1 : ℕ) : ℂ) * (zeta p) ^ (ij.2.val + 1))) ^ 2)⁻¹ *
          (∏ ij ∈ S_lt, ((1 + u ij.1 * v ij.2) / (1 - (ε ij.1 ij.2 : ℂ) * (zeta p) ^ ((ij.1.val : ℤ) - ij.2.val)))) ^ 2 := by
        rw [hNdet, hnum_eq, hden_eq, hdiag_cancel, Finset.prod_congr rfl hnum_fac, Finset.prod_mul_distrib,
          mul_pow, Finset.prod_div_distrib, div_pow]
        have h1 : (∏ i : Fin n, (1 - (zeta p) ^ (2 * (i.val + 1)))) *
            ((∏ _ij ∈ S_lt, -(legendreSym p (-1) : ℂ)) *
              ((∏ ij ∈ S_lt, (legendreSym p (ij.2.val + 1 : ℕ) : ℂ) * (zeta p) ^ (ij.2.val + 1)) ^ 2 *
                (∏ ij ∈ S_lt, (1 - (ε ij.1 ij.2 : ℂ) * (zeta p) ^ ((ij.1.val : ℤ) - ij.2.val))) ^ 2) /
              ((∏ j : Fin n, (1 - (zeta p) ^ (2 * (j.val + 1)))) * (∏ ij ∈ S_lt, (1 + u ij.1 * v ij.2)) ^ 2)) =
            ((∏ _ij ∈ S_lt, -(legendreSym p (-1) : ℂ)) *
              (∏ ij ∈ S_lt, (legendreSym p (ij.2.val + 1 : ℕ) : ℂ) * (zeta p) ^ (ij.2.val + 1)) ^ 2) *
            ((∏ ij ∈ S_lt, (1 - (ε ij.1 ij.2 : ℂ) * (zeta p) ^ ((ij.1.val : ℤ) - ij.2.val))) ^ 2 /
              (∏ ij ∈ S_lt, (1 + u ij.1 * v ij.2)) ^ 2) := by
          generalize (∏ i : Fin n, (1 - (zeta p) ^ (2 * (i.val + 1)))) = D0 at hdiag_ne ⊢
          generalize (∏ _ij ∈ S_lt, -(legendreSym p (-1) : ℂ)) = P1
          generalize (∏ ij ∈ S_lt, (legendreSym p (ij.2.val + 1 : ℕ) : ℂ) * (zeta p) ^ (ij.2.val + 1)) = P2
          generalize (∏ ij ∈ S_lt, (1 - (ε ij.1 ij.2 : ℂ) * (zeta p) ^ ((ij.1.val : ℤ) - ij.2.val))) = P3
          generalize (∏ ij ∈ S_lt, (1 + u ij.1 * v ij.2)) = P4
          rw [mul_div_assoc', mul_div_mul_left _ _ hdiag_ne, ← mul_assoc, mul_div_assoc]
        rw [h1, mul_inv, inv_div]
      rw [hfull_eq]
      exact Subalgebra.mul_mem R hpref_inv_mem (Subalgebra.pow_mem R (Subalgebra.prod_mem R hratio_each) 2)
    · -- Case p ≡ 1 (mod 4): (-1/p) = +1! Equal-count ratio lemma on S_neg vs S_pos!
      have hmod1 : p % 4 = 1 := by omega
      have hm1 : (legendreSym p (-1) : ℂ) = 1 := by
        rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_one_mod_four hmod1]; norm_num
      -- Split S_lt into S_pos = {ε = 1} and S_neg = {ε = -1}
      let S_pos := S_lt.filter (fun ij => ε ij.1 ij.2 = 1)
      let S_neg := S_lt.filter (fun ij => ε ij.1 ij.2 = -1)
      -- Count |{i : Fin n | (i+1/p) = 1}| = n / 2 (since (-1/p) = 1 pairs k with p - k!)
      let Q1 : Finset (Fin n) := Finset.univ.filter (fun i => legendreSym p (i.val + 1 : ℕ) = 1)
      let Qm : Finset (Fin n) := Finset.univ.filter (fun i => legendreSym p (i.val + 1 : ℕ) = -1)
      have hQ_disj : Disjoint Q1 Qm := by
        rw [Finset.disjoint_left]; intro i h1 h2; simp [Q1, Qm] at h1 h2; omega
      have hQ_union : Q1 ∪ Qm = Finset.univ := by
        ext i; simp only [Q1, Qm, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rcases sq_eq_one_iff.mp (hleg_fin_sq i) with h | h <;> [left; right] <;> exact_mod_cast h
      have hQ_sum_card : Q1.card + Qm.card = n := by
        rw [← Finset.card_union_of_disjoint hQ_disj, hQ_union, Finset.card_univ, Fintype.card_fin]
      -- Since (-1/p) = 1, ∑_{k=1}^n (k/p) = 0, so Q1.card = Qm.card = n / 2!
      have hQ_diff : (Q1.card : ℤ) - Qm.card = 0 := by
        have hsum_half : ∑ i : Fin n, legendreSym p (i.val + 1 : ℕ) = (Q1.card : ℤ) - Qm.card := by
          rw [← hQ_union, Finset.sum_union hQ_disj]
          have h1 : ∑ i ∈ Q1, legendreSym p (i.val + 1 : ℕ) = (Q1.card : ℤ) := by
            rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2), Finset.sum_const, nsmul_eq_mul, mul_one]
          have h2 : ∑ i ∈ Qm, legendreSym p (i.val + 1 : ℕ) = -(Qm.card : ℤ) := by
            rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2), Finset.sum_const, nsmul_eq_mul]; ring
          rw [h1, h2]; ring
        rw [← hsum_half]
        -- 2 * ∑_{k=1}^n (k/p) = ∑_{k=1}^{p-1} (k/p) = 0 since ((p-k)/p) = (k/p)!
        have htot0 : ∑ k ∈ Finset.Ico 1 p, legendreSym p (k : ℤ) = 0 := by
          have h1 : ∑ k ∈ Finset.Ico 1 p, (legendreSym p (k : ℤ) : ℂ) = 0 := by
            have h2 : ∑ k ∈ Finset.Ico 1 p, (legendreSym p (k : ℤ) : ℂ) =
                ∑ k ∈ Finset.Ico 1 p, (quadraticChar (ZMod p) (k : ZMod p) : ℂ) :=
              Finset.sum_congr rfl (fun k _ => by simp [legendreSym])
            rw [h2, sum_Ico_eq_sum_zmod (f := fun x : ZMod p => (quadraticChar (ZMod p) x : ℂ)) (by simp),
              ← Int.cast_sum, sum_quadraticChar_eq_zero hp2, Int.cast_zero]
          exact_mod_cast h1
        have hsplit_I : Finset.Ico 1 p = Finset.Icc 1 n ∪ Finset.Ico (n + 1) p := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc]; omega
        have hdisj_I : Disjoint (Finset.Icc 1 n) (Finset.Ico (n + 1) p) := by
          rw [Finset.disjoint_left]; intro k h1 h2; rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ico] at h2; omega
        have hupper : ∑ k ∈ Finset.Ico (n + 1) p, legendreSym p (k : ℤ) =
            ∑ k ∈ Finset.Icc 1 n, legendreSym p (k : ℤ) := by
          refine Finset.sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_Icc]; omega
          · intro a ha b hb h; rw [Finset.mem_Ico] at ha hb; omega
          · intro k hk; rw [Finset.mem_Icc] at hk; exact ⟨p - k, Finset.mem_Ico.mpr (by omega), by omega⟩
          · intro k hk
            rw [Finset.mem_Ico] at hk
            have hsub : (k : ℤ) = (p : ℤ) + (-((p - k : ℕ) : ℤ)) := by omega
            have hm1Z : legendreSym p (-1) = 1 := by
              rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_one_mod_four hmod1]
            rw [hsub, legendreSym.mod, Int.add_emod_left, ← legendreSym.mod,
              ← neg_one_mul, legendreSym.mul, hm1Z, one_mul]
        have hfin_Icc : ∑ i : Fin n, legendreSym p (i.val + 1 : ℕ) =
            ∑ k ∈ Finset.Icc 1 n, legendreSym p (k : ℤ) := by
          refine Finset.sum_bij (fun i _ => i.val + 1) ?_ ?_ ?_ ?_
          · intro i _; rw [Finset.mem_Icc]; have := i.isLt; omega
          · intro a _ b _ h; exact Fin.ext (by omega)
          · intro k hk; rw [Finset.mem_Icc] at hk; exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
          · intro _ _; rfl
        rw [hsplit_I, Finset.sum_union hdisj_I, hupper] at htot0
        rw [hfin_Icc]; linarith
      have hQ1_card : Q1.card = n / 2 := by omega
      have hQm_card : Qm.card = n / 2 := by omega
      -- Now count S_neg.card = Q1.card * Qm.card = (n/2)^2 and S_pos.card + S_neg.card = n*(n-1)/2!
      have hS_disj : Disjoint S_pos S_neg := by
        rw [Finset.disjoint_left]; intro ij h1 h2; simp [S_pos, S_neg] at h1 h2; omega
      have hS_union : S_pos ∪ S_neg = S_lt := by
        ext ij; simp only [S_pos, S_neg, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (h | h) <;> exact h.1
        · intro h; rcases hε_cases ij.1 ij.2 with h1 | h1 <;> [left; right] <;> exact ⟨h, h1⟩
      have hS_neg_card : S_neg.card = Q1.card * Qm.card := by
        -- Bijection between S_neg and Q1 × Qm: send (i, j) to (if i ∈ Q1 then (i, j) else (j, i))
        have hbij : S_neg.card = (Q1 ×ˢ Qm).card := by
          refine Finset.card_bij (fun ij _ => if ij.1 ∈ Q1 then (ij.1, ij.2) else (ij.2, ij.1)) ?_ ?_ ?_
          · intro ij hij
            rcases Finset.mem_filter.mp hij with ⟨_, hε⟩
            dsimp only [ε] at hε
            split_ifs with h1
            · refine Finset.mem_product.mpr ⟨h1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
              have hi1 : legendreSym p (ij.1.val + 1 : ℕ) = 1 := (Finset.mem_filter.mp h1).2
              rw [hi1, one_mul] at hε; exact hε
            · have hi_m : legendreSym p (ij.1.val + 1 : ℕ) = -1 := by
                rcases sq_eq_one_iff.mp (hleg_fin_sq ij.1) with h | h
                · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by exact_mod_cast h⟩) h1
                · exact_mod_cast h
              refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_m⟩⟩
              rw [hi_m] at hε; linarith
          · intro a ha b hb hab
            have halt : a.1 < a.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
            have hblt : b.1 < b.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
            split_ifs at hab with h1 h2 h2
            · exact Prod.ext (congrArg Prod.fst hab) (congrArg Prod.snd hab)
            · have hfst := congrArg Prod.fst hab; have hsnd := congrArg Prod.snd hab
              dsimp at hfst hsnd; exact absurd (lt_trans halt (by rw [hsnd, hfst]; exact hblt)) (lt_irrefl _)
            · have hfst := congrArg Prod.fst hab; have hsnd := congrArg Prod.snd hab
              dsimp at hfst hsnd; exact absurd (lt_trans hblt (by rw [← hsnd, ← hfst]; exact halt)) (lt_irrefl _)
            · exact Prod.ext (congrArg Prod.snd hab) (congrArg Prod.fst hab)
          · intro ab hab
            rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
            have ha1 : legendreSym p (ab.1.val + 1 : ℕ) = 1 := (Finset.mem_filter.mp ha).2
            have hb1 : legendreSym p (ab.2.val + 1 : ℕ) = -1 := (Finset.mem_filter.mp hb).2
            have hne : ab.1 ≠ ab.2 := fun h => by rw [h] at ha1; omega
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · refine ⟨(ab.1, ab.2), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨
                Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hlt⟩,
                by dsimp [ε]; rw [← Nat.cast_add_one, ← Nat.cast_add_one, ha1, hb1]; norm_num⟩, ?_⟩
              simp [ha]
            · have hb_not : ab.2 ∉ Q1 := fun h => by have := (Finset.mem_filter.mp h).2; omega
              refine ⟨(ab.2, ab.1), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨
                Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hgt⟩,
                by dsimp [ε]; rw [← Nat.cast_add_one, ← Nat.cast_add_one, ha1, hb1]; norm_num⟩, ?_⟩
              simp [hb_not]
        rw [hbij, Finset.card_product]
      have hS_lt_card : S_lt.card = n * (n - 1) / 2 := by
        have h1 : S_lt.card = ∑ i : Fin n, (Finset.Ioi i).card := by
          dsimp only [S_lt]
          rw [Finset.card_filter, Finset.sum_product]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          dsimp only; rw [← Finset.card_filter]; congr 1; ext j; simp [Finset.mem_Ioi]
        rw [h1]
        have hc : ∀ i : Fin n, (Finset.Ioi i).card = n - 1 - i.val := by
          intro i
          have hbij : (Finset.Ioi i).card = (Finset.Ioo i.val n).card := by
            refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
            · intro k hk; exact Finset.mem_Ioo.mpr ⟨Fin.lt_def.mp (Finset.mem_Ioi.mp hk), k.isLt⟩
            · intro a _ b _ h; exact Fin.ext h
            · intro m hm; rw [Finset.mem_Ioo] at hm; exact ⟨⟨m, hm.2⟩, Finset.mem_Ioi.mpr hm.1, rfl⟩
          rw [hbij, Nat.card_Ioo]; omega
        simp_rw [hc]
        rw [Fin.sum_univ_eq_sum_range (fun i => n - 1 - i)]
        have hrev : ∑ i ∈ Finset.range n, (n - 1 - i) = ∑ i ∈ Finset.range n, i := by
          refine Finset.sum_bij (fun i _ => n - 1 - i) ?_ ?_ ?_ ?_
          · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
          · intro a ha b hb h; rw [Finset.mem_range] at ha hb; omega
          · intro y hy; rw [Finset.mem_range] at hy; exact ⟨n - 1 - y, Finset.mem_range.mpr (by omega), by omega⟩
          · intro _ _; rfl
        rw [hrev, Finset.sum_range_id]
      -- Crucial cardinality match: 2 * S_neg.card = n + 2 * S_pos.card!
      have hcard_match : 2 * S_neg.card = n + 2 * S_pos.card := by
        have hsum := Finset.card_union_of_disjoint hS_disj
        rw [hS_union, hS_lt_card] at hsum
        rw [hS_neg_card, hQ1_card, hQm_card] at hsum ⊢
        let m := n / 2
        have hn_ev : n = 2 * m := by omega
        have h2lt : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
          have hdiv : 2 ∣ n * (n - 1) := dvd_mul_of_dvd_left ⟨m, hn_ev⟩ _
          exact Nat.mul_div_cancel' hdiv
        have hmul : 2 * S_pos.card + 2 * (m * m) = n * (n - 1) := by
          have h2 := congrArg (2 * ·) hsum
          rw [mul_add, h2lt] at h2
          exact h2.symm
        have hnn : n * (n - 1) + n = 4 * (m * m) := by
          have hp2' := hp.two_le
          have h1 : 1 ≤ n := by omega
          calc n * (n - 1) + n = n * (n - 1 + 1) := by ring
            _ = n * n := by rw [Nat.sub_add_cancel h1]
            _ = (2 * m) * (2 * m) := by rw [hn_ev]
            _ = 4 * (m * m) := by ring
        linarith
      -- Separate unit (1 + ζ^c) factors from (1 - ζ^c) factors!
      let A_num : Finset (Fin 2 × (Fin n × Fin n)) := Finset.univ ×ˢ S_neg
      let B_den : Finset (Sum (Fin n) (Fin 2 × (Fin n × Fin n))) :=
        (Finset.univ.image Sum.inl) ∪ ((Finset.univ ×ˢ S_pos).image Sum.inr)
      have hAB_card : A_num.card = B_den.card := by
        have hd : Disjoint (Finset.univ.image (Sum.inl : Fin n → _))
            (((Finset.univ : Finset (Fin 2)) ×ˢ S_pos).image Sum.inr) := by
          rw [Finset.disjoint_left]; intro x h1 h2
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
          exact Sum.inl_ne_inr h.symm
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin,
          Finset.card_union_of_disjoint hd,
          Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ Sum.inr_injective,
          Finset.card_univ, Fintype.card_fin, Finset.card_product, Finset.card_univ, Fintype.card_fin]
        exact hcard_match
      let fA : Fin 2 × (Fin n × Fin n) → ℤ := fun x => (x.2.1.val + 1 : ℤ) + (x.2.2.val + 1)
      let gB : Sum (Fin n) (Fin 2 × (Fin n × Fin n)) → ℤ := fun y =>
        match y with
        | Sum.inl j => 2 * (j.val + 1 : ℤ)
        | Sum.inr x => (x.2.1.val : ℤ) - x.2.2.val
      have hAB_ratio : (∏ x ∈ A_num, (1 - (zeta p) ^ (fA x))) / (∏ y ∈ B_den, (1 - (zeta p) ^ (gB y))) ∈ R := by
        refine prod_one_sub_zeta_div_mem_adjoin A_num B_den fA gB hAB_card ?_ ?_
        · intro x hx; exact hsum_ndvd x.2 (Finset.mem_filter.mp (Finset.mem_product.mp hx).2).1
        · intro y hy
          rcases Finset.mem_union.mp hy with hy1 | hy2
          · rcases Finset.mem_image.mp hy1 with ⟨j, _, rfl⟩
            intro hd
            have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
            have hd1 : (p : ℤ) ∣ (j.val + 1 : ℤ) := (hp_int.dvd_or_dvd hd).resolve_left (by
              intro h2p; have := Int.le_of_dvd (by norm_num) h2p; have := hp.two_le; omega)
            have hle := Int.le_of_dvd (by omega) hd1
            have := j.isLt; omega
          · rcases Finset.mem_image.mp hy2 with ⟨x, hx, rfl⟩
            exact hdiff_ndvd x.2 (Finset.mem_filter.mp (Finset.mem_product.mp hx).2).1
      -- Remaining factors are all (1 + ζ^c) or (1 + ζ^c)⁻¹ — all in R!
      have hunit1 : (∏ j : Fin n, (1 + (zeta p) ^ (2 * (j.val + 1) : ℤ))) ∈ R :=
        Subalgebra.prod_mem R (fun j _ => one_add_zeta_mem_adjoin _)
      have hunit2 : (∏ ij ∈ S_pos, (1 + (zeta p) ^ ((ij.1.val + 1 : ℤ) + (ij.2.val + 1)))) ^ 2 ∈ R :=
        Subalgebra.pow_mem R (Subalgebra.prod_mem R (fun ij _ => one_add_zeta_mem_adjoin _)) 2
      have hunit3 : ((∏ ij ∈ S_neg, (1 + (zeta p) ^ ((ij.1.val : ℤ) - ij.2.val))) ^ 2)⁻¹ ∈ R := by
        rw [← inv_pow, ← Finset.prod_inv_distrib]
        exact Subalgebra.pow_mem R (Subalgebra.prod_mem R (fun ij hij =>
          one_add_zeta_inv_mem_adjoin hp2 (hdiff_ndvd ij (Finset.mem_filter.mp hij).1))) 2
      -- Assemble ((∏ (1 - ζ^{2j})) * N.det)⁻¹ as product of these 5 elements of R!
      have hfull_eq : ((∏ i : Fin n, (1 - (zeta p) ^ (2 * (i.val + 1)))) * N.det)⁻¹ =
          ((∏ _ij ∈ S_lt, (-(legendreSym p (-1) : ℂ))) *
            (∏ ij ∈ S_lt, ((legendreSym p (ij.2.val + 1 : ℕ) : ℂ) * (zeta p) ^ (ij.2.val + 1))) ^ 2)⁻¹ *
          (∏ j : Fin n, (1 + (zeta p) ^ (2 * (j.val + 1) : ℤ))) *
          (∏ ij ∈ S_pos, (1 + (zeta p) ^ ((ij.1.val + 1 : ℤ) + (ij.2.val + 1)))) ^ 2 *
          ((∏ ij ∈ S_neg, (1 + (zeta p) ^ ((ij.1.val : ℤ) - ij.2.val))) ^ 2)⁻¹ *
          ((∏ x ∈ A_num, (1 - (zeta p) ^ (fA x))) / (∏ y ∈ B_den, (1 - (zeta p) ^ (gB y)))) := by
        have hA_eq : (∏ x ∈ A_num, (1 - (zeta p) ^ (fA x))) =
            (∏ ij ∈ S_neg, (1 - (zeta p) ^ ((ij.1.val + 1 : ℤ) + (ij.2.val + 1)))) ^ 2 := by
          dsimp only [A_num, fA]
          rw [Finset.prod_product]
          dsimp only
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hB_eq : (∏ y ∈ B_den, (1 - (zeta p) ^ (gB y))) =
            (∏ j : Fin n, (1 - (zeta p) ^ (2 * (j.val + 1)))) *
            (∏ ij ∈ S_pos, (1 - (zeta p) ^ ((ij.1.val : ℤ) - ij.2.val))) ^ 2 := by
          have hd : Disjoint (Finset.univ.image (Sum.inl : Fin n → _))
              (((Finset.univ : Finset (Fin 2)) ×ˢ S_pos).image Sum.inr) := by
            rw [Finset.disjoint_left]; intro x h1 h2
            rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
            exact Sum.inl_ne_inr h.symm
          dsimp only [B_den, gB]
          rw [Finset.prod_union hd, Finset.prod_image (fun _ _ _ _ h => Sum.inl_injective h),
            Finset.prod_image (fun _ _ _ _ h => Sum.inr_injective h),
            Finset.prod_product]
          dsimp only
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          congr 1
        have hSlt_num : (∏ ij ∈ S_lt, (1 - (ε ij.1 ij.2 : ℂ) * (zeta p) ^ ((ij.1.val : ℤ) - ij.2.val))) =
            (∏ ij ∈ S_pos, (1 - (zeta p) ^ ((ij.1.val : ℤ) - ij.2.val))) *
            (∏ ij ∈ S_neg, (1 + (zeta p) ^ ((ij.1.val : ℤ) - ij.2.val))) := by
          rw [← hS_union, Finset.prod_union hS_disj]
          congr 1
          · exact Finset.prod_congr rfl (fun ij hij => by rw [(Finset.mem_filter.mp hij).2]; push_cast; ring)
          · exact Finset.prod_congr rfl (fun ij hij => by rw [(Finset.mem_filter.mp hij).2]; push_cast; ring)
        have hSlt_den : (∏ ij ∈ S_lt, (1 + u ij.1 * v ij.2)) =
            (∏ ij ∈ S_pos, (1 + (zeta p) ^ ((ij.1.val + 1 : ℤ) + (ij.2.val + 1)))) *
            (∏ ij ∈ S_neg, (1 - (zeta p) ^ ((ij.1.val + 1 : ℤ) + (ij.2.val + 1)))) := by
          rw [← hS_union, Finset.prod_union hS_disj]
          congr 1
          · exact Finset.prod_congr rfl (fun ij hij => by
              rw [hden_fac ij (Finset.mem_filter.mp hij).1, hm1, (Finset.mem_filter.mp hij).2]; push_cast; ring)
          · exact Finset.prod_congr rfl (fun ij hij => by
              rw [hden_fac ij (Finset.mem_filter.mp hij).1, hm1, (Finset.mem_filter.mp hij).2]; push_cast; ring)
        have hdiag1 : (∏ j : Fin n, (1 + (legendreSym p (-1) : ℂ) * (zeta p) ^ (2 * (j.val + 1)))) =
            ∏ j : Fin n, (1 + (zeta p) ^ (2 * (j.val + 1) : ℤ)) := by
          refine Finset.prod_congr rfl (fun j _ => by rw [hm1, one_mul, ← zpow_natCast]; congr 2)
        rw [hNdet, hnum_eq, hden_eq, hdiag1, Finset.prod_congr rfl hnum_fac, Finset.prod_mul_distrib,
          hSlt_num, hSlt_den, hA_eq, hB_eq]
        generalize (∏ i : Fin n, (1 - (zeta p) ^ (2 * (i.val + 1)))) = D0
        generalize (∏ _ij ∈ S_lt, -(legendreSym p (-1) : ℂ)) = P1
        generalize (∏ ij ∈ S_lt, (legendreSym p (ij.2.val + 1 : ℕ) : ℂ) * (zeta p) ^ (ij.2.val + 1)) = P2
        generalize (∏ j : Fin n, (1 + (zeta p) ^ (2 * (j.val + 1) : ℤ))) = U1
        generalize (∏ ij ∈ S_pos, (1 - (zeta p) ^ ((ij.1.val : ℤ) - ij.2.val))) = A1
        generalize (∏ ij ∈ S_neg, (1 + (zeta p) ^ ((ij.1.val : ℤ) - ij.2.val))) = A2
        generalize (∏ ij ∈ S_pos, (1 + (zeta p) ^ ((ij.1.val + 1 : ℤ) + (ij.2.val + 1)))) = B1
        generalize (∏ ij ∈ S_neg, (1 - (zeta p) ^ ((ij.1.val + 1 : ℤ) + (ij.2.val + 1)))) = B2
        simp only [mul_pow, mul_inv, inv_div, div_eq_mul_inv, inv_inv, inv_pow]
        ring
      rw [hfull_eq]
      exact Subalgebra.mul_mem R (Subalgebra.mul_mem R (Subalgebra.mul_mem R
        (Subalgebra.mul_mem R hpref_inv_mem hunit1) hunit2) hunit3) hAB_ratio
  -- Finally relate ((H_mat p).det)⁻¹ to ((∏ (1 - ζ^{2j})) * N.det)⁻¹ via (G * H * G * E).det!
  have hGdet_sq_mem : (G.det) ^ 2 ∈ R := by
    dsimp only [G]; rw [Matrix.det_diagonal]
    refine Subalgebra.pow_mem R (Subalgebra.prod_mem R (fun i _ => ?_)) 2
    split_ifs
    · exact Subalgebra.one_mem R
    · exact Subalgebra.mul_mem R (Subalgebra.intCast_mem R _)
        (Subalgebra.pow_mem R (Algebra.subset_adjoin (Set.mem_singleton _)) _)
  have hGdet_ne : G.det ≠ 0 := by
    dsimp only [G]; rw [Matrix.det_diagonal]
    refine Finset.prod_ne_zero_iff.mpr (fun i _ => ?_)
    split_ifs with hi
    · exact one_ne_zero
    · have hi' : i = (i.pred hi).succ := (Fin.succ_pred i hi).symm
      refine mul_ne_zero ?_ (pow_ne_zero _ (zeta_ne_zero p))
      intro h0
      have hsq := hleg_fin_sq (i.pred hi)
      have hval : (i.pred hi).val + 1 = i.val := by
        have := Fin.val_succ (i.pred hi); rw [Fin.succ_pred i hi] at this; exact this.symm
      rw [hval, h0] at hsq; norm_num at hsq
  have hprefH_inv_mem : (∏ i : Fin n, ((legendreSym p (-1) : ℂ) * (legendreSym p (i.val + 1 : ℕ) : ℂ) *
      (zeta p) ^ (-((i.val + 1 : ℕ) : ℤ)) * (-1 : ℂ)))⁻¹ ∈ R := by
    rw [← Finset.prod_inv_distrib]
    refine Subalgebra.prod_mem R (fun i _ => ?_)
    have hinv_i : ((legendreSym p (-1) : ℂ) * (legendreSym p (i.val + 1 : ℕ) : ℂ) *
        (zeta p) ^ (-((i.val + 1 : ℕ) : ℤ)) * (-1 : ℂ))⁻¹ =
        (legendreSym p (-1) : ℂ) * (legendreSym p (i.val + 1 : ℕ) : ℂ) *
        (zeta p) ^ (i.val + 1) * (-1 : ℂ) := by
      have hz : (zeta p) ^ (-((i.val + 1 : ℕ) : ℤ)) * (zeta p) ^ (i.val + 1) = 1 := by
        rw [← zpow_natCast, ← zpow_add₀ (zeta_ne_zero p)]; simp
      refine inv_eq_of_mul_eq_one_right ?_
      calc ((legendreSym p (-1) : ℂ) * (legendreSym p (i.val + 1 : ℕ) : ℂ) *
            (zeta p) ^ (-((i.val + 1 : ℕ) : ℤ)) * (-1 : ℂ)) *
            ((legendreSym p (-1) : ℂ) * (legendreSym p (i.val + 1 : ℕ) : ℂ) * (zeta p) ^ (i.val + 1) * (-1 : ℂ))
          = ((legendreSym p (-1) : ℂ) ^ 2) * ((legendreSym p (i.val + 1 : ℕ) : ℂ) ^ 2) *
            ((zeta p) ^ (-((i.val + 1 : ℕ) : ℤ)) * (zeta p) ^ (i.val + 1)) * 1 := by ring
        _ = 1 := by rw [hlegm1_sq, hleg_fin_sq i, hz]; ring
    rw [hinv_i]
    exact Subalgebra.mul_mem R (Subalgebra.mul_mem R (Subalgebra.mul_mem R
      (Subalgebra.intCast_mem R _) (Subalgebra.intCast_mem R _))
      (Subalgebra.pow_mem R (Algebra.subset_adjoin (Set.mem_singleton _)) _))
      (Subalgebra.neg_mem R (Subalgebra.one_mem R))
  have hH_inv_eq : ((H_mat p).det)⁻¹ =
      (G.det) ^ 2 *
      (∏ i : Fin n, ((legendreSym p (-1) : ℂ) * (legendreSym p (i.val + 1 : ℕ) : ℂ) *
        (zeta p) ^ (-((i.val + 1 : ℕ) : ℤ)) * (-1 : ℂ)))⁻¹ *
      ((∏ i : Fin n, (1 - (zeta p) ^ (2 * (i.val + 1)))) * N.det)⁻¹ := by
    have h1 : (G * H_mat p * G * E).det = (G.det) ^ 2 * (H_mat p).det := by
      simp only [Matrix.det_mul, hE_det, mul_one]; ring
    rw [h1] at hGHGE_det
    have h2 : (H_mat p).det = (G.det ^ 2)⁻¹ *
        ((∏ i : Fin n, ((legendreSym p (-1) : ℂ) * (legendreSym p (i.val + 1 : ℕ) : ℂ) *
          (zeta p) ^ (-((i.val + 1 : ℕ) : ℤ)) * (-1 : ℂ))) *
        (∏ i : Fin n, (1 - (zeta p) ^ (2 * (i.val + 1)))) * N.det) := by
      rw [← hGHGE_det, inv_mul_cancel_left₀ (pow_ne_zero 2 hGdet_ne)]
    rw [h2, mul_inv, inv_inv, mul_assoc ((∏ i : Fin n, ((legendreSym p (-1) : ℂ) * (legendreSym p (i.val + 1 : ℕ) : ℂ) * (zeta p) ^ (-((i.val + 1 : ℕ) : ℤ)) * (-1 : ℂ)))), mul_inv]; ring
  rw [hH_inv_eq]
  exact Subalgebra.mul_mem R (Subalgebra.mul_mem R hGdet_sq_mem hprefH_inv_mem) hPN_inv_mem

/-- Theorem: `(M p).det = 1 ∨ (M p).det = -1` for every prime `p > 3`. -/
theorem det_M_eq_pm_one (hp3 : 3 < p) :
    (OMA.S_mo_310443.M p).det = 1 ∨ (OMA.S_mo_310443.M p).det = -1 := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  let n := (p - 1) / 2
  let R := Algebra.adjoin ℤ ({zeta p} : Set ℂ)
  -- First note (M p).det ≠ 0 from Module 2D (det M ≡ targetSign p ≠ 0 mod p)!
  have hM_ne : (OMA.S_mo_310443.M p).det ≠ 0 := by
    have hdvd := (det_Mplus_and_M_mod_p hp3).2
    intro h0
    rw [h0, sub_zero] at hdvd
    have ht_pm : targetSign p = 1 ∨ targetSign p = -1 := by
      unfold targetSign
      split_ifs
      · exact neg_one_pow_eq_or ℤ _
      · exact neg_one_pow_eq_or ℤ _
    rcases ht_pm with ht | ht <;> rw [ht] at hdvd
    · have := Int.le_of_dvd (by norm_num) hdvd; omega
    · have := Int.le_of_dvd (by norm_num) (dvd_neg.mp hdvd); omega
  -- Show (((M p).det : ℂ) ^ 2)⁻¹ ∈ R!
  have hM_sq_inv_mem : (((OMA.S_mo_310443.M p).det : ℂ) ^ 2)⁻¹ ∈ R := by
    rw [det_M_sq_eq_det_Mminus_sq hp2, det_Mminus_eq hp2]
    -- Compute ((d_val p 0)⁻¹) ^ 2 = (-1)^n * ζ^{n*(n+1)} * p!
    have hd0_sq : ((d_val p 0)⁻¹) ^ 2 = (-1 : ℂ) ^ n * (zeta p) ^ (n * (n + 1)) * (p : ℂ) := by
      have hd0 : (d_val p 0)⁻¹ = ∏ k ∈ Finset.univ.erase (0 : Fin (n + 1)), (1 - x_val p k) := by
        unfold d_val; rw [inv_inv]
        refine Finset.prod_congr rfl (fun k _ => by simp [x_val])
      rw [hd0, sq]
      -- Second factor: 1 - ζ^{2k} = -ζ^{2k} * (1 - ζ^{-2k})
      have hfac2 : (∏ k ∈ Finset.univ.erase (0 : Fin (n + 1)), (1 - x_val p k)) =
          (-1 : ℂ) ^ n * (zeta p) ^ (n * (n + 1)) *
            ∏ k ∈ Finset.univ.erase (0 : Fin (n + 1)), (1 - (zeta p) ^ (-(2 * k.val : ℤ))) := by
        have h1 : ∀ k ∈ Finset.univ.erase (0 : Fin (n + 1)),
            1 - x_val p k = (-1 : ℂ) * x_val p k * (1 - (zeta p) ^ (-(2 * k.val : ℤ))) := by
          intro k _
          unfold x_val
          have hz : (zeta p) ^ (2 * k.val) * (zeta p) ^ (-(2 * k.val : ℤ)) = 1 := by
            rw [← zpow_natCast, ← zpow_add₀ (zeta_ne_zero p)]; push_cast; simp
          linear_combination -hz
        rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
          Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        have hcard : n + 1 - 1 = n := by omega
        rw [hcard]
        have hprod_x : ∏ k ∈ Finset.univ.erase (0 : Fin (n + 1)), x_val p k = (zeta p) ^ (n * (n + 1)) := by
          have htot : ∏ k : Fin (n + 1), x_val p k = (zeta p) ^ (n * (n + 1)) := by
            unfold x_val; rw [Finset.prod_pow_eq_pow_sum]; congr 1
            rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k : ℕ => k), Finset.sum_range_id]
            have hdiv : 2 ∣ (n + 1) * n := by rw [mul_comm]; exact (Nat.even_mul_succ_self n).two_dvd
            rw [Nat.add_sub_cancel, Nat.mul_div_cancel' hdiv, mul_comm]
          have h1 := Finset.mul_prod_erase Finset.univ (x_val p) (Finset.mem_univ (0 : Fin (n + 1)))
          have h0 : x_val p 0 = 1 := by simp [x_val]
          rw [h0, one_mul] at h1
          rw [h1, htot]
        rw [hprod_x]
      conv_lhs => arg 2; rw [hfac2]
      -- Combine ∏_{k=1}^n (1 - ζ^{2k}) * ∏_{k=1}^n (1 - ζ^{-2k}) = ∏_{r ≠ 0} (1 - ζ^r) = p!
      have hcomb_p : (∏ k ∈ Finset.univ.erase (0 : Fin (n + 1)), (1 - x_val p k)) *
          (∏ k ∈ Finset.univ.erase (0 : Fin (n + 1)), (1 - (zeta p) ^ (-(2 * k.val : ℤ)))) = (p : ℂ) := by
        let S1 : Finset (ZMod p) := (Finset.univ.erase (0 : Fin (n + 1))).image (fun m => ((2 * m.val : ℕ) : ZMod p))
        let S2 : Finset (ZMod p) := (Finset.univ.erase (0 : Fin (n + 1))).image (fun m => -((2 * m.val : ℕ) : ZMod p))
        have h2ne : (2 : ZMod p) ≠ 0 := by
          intro h0; have h2c : ((2 : ℕ) : ZMod p) = 0 := by simpa using h0
          have := congrArg ZMod.val h2c; rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this; omega
        have hinj : Function.Injective (fun m : Fin (n + 1) => ((2 * m.val : ℕ) : ZMod p)) := by
          intro a b h
          have ha : (a.val : ZMod p) = (b.val : ZMod p) := mul_left_cancel₀ h2ne (by simpa using h)
          have hv := congrArg ZMod.val ha
          rw [ZMod.val_natCast_of_lt (by have := a.isLt; omega),
            ZMod.val_natCast_of_lt (by have := b.isLt; omega)] at hv
          exact Fin.ext hv
        have hP1 : (∏ k ∈ Finset.univ.erase (0 : Fin (n + 1)), (1 - x_val p k)) = ∏ r ∈ S1, (1 - zetaZ p r) := by
          refine Finset.prod_bij (fun m _ => ((2 * m.val : ℕ) : ZMod p))
            (fun m hm => Finset.mem_image_of_mem _ hm) (fun a _ b _ h => hinj h)
            (fun r hr => let ⟨m, hm, hmr⟩ := Finset.mem_image.mp hr; ⟨m, hm, hmr⟩) ?_
          intro m _; congr 1; unfold x_val; rw [← zpow_natCast, ← zetaZ_intCast]; simp
        have hP2 : (∏ k ∈ Finset.univ.erase (0 : Fin (n + 1)), (1 - (zeta p) ^ (-(2 * k.val : ℤ)))) =
            ∏ r ∈ S2, (1 - zetaZ p r) := by
          refine Finset.prod_bij (fun m _ => -((2 * m.val : ℕ) : ZMod p))
            (fun m hm => Finset.mem_image_of_mem _ hm) (fun a _ b _ h => hinj (neg_injective h))
            (fun r hr => let ⟨m, hm, hmr⟩ := Finset.mem_image.mp hr; ⟨m, hm, hmr⟩) ?_
          intro m _; congr 1; rw [← zetaZ_intCast]; simp
        have hdisj : Disjoint S1 S2 := by
          rw [Finset.disjoint_left]; intro r hr1 hr2
          rcases Finset.mem_image.mp hr1 with ⟨a, ha, rfl⟩
          rcases Finset.mem_image.mp hr2 with ⟨b, hb, hab⟩
          have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
          have hsum0 : (2 : ZMod p) * ((a.val + b.val : ℕ) : ZMod p) = 0 := by
            push_cast at hab ⊢; linear_combination -hab
          have hab0 : ((a.val + b.val : ℕ) : ZMod p) = 0 := (mul_eq_zero.mp hsum0).resolve_left h2ne
          have hlt : a.val + b.val < p := by have := a.isLt; have := b.isLt; omega
          have hv := congrArg ZMod.val hab0
          rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
          exact ha0 (Fin.ext (by rw [Fin.val_zero]; have h0' : a.val + b.val = 0 := hv; omega))
        have hunion : S1 ∪ S2 = (Finset.univ : Finset (ZMod p)).erase 0 := by
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro r hr
            rw [Finset.mem_erase]; refine ⟨?_, Finset.mem_univ _⟩
            rcases Finset.mem_union.mp hr with hr1 | hr2
            · rcases Finset.mem_image.mp hr1 with ⟨a, ha, rfl⟩
              intro h0
              have ha0 : (a.val : ZMod p) = 0 := (mul_eq_zero.mp (by simpa using h0)).resolve_left h2ne
              have hv := congrArg ZMod.val ha0
              rw [ZMod.val_natCast_of_lt (by have := a.isLt; omega), ZMod.val_zero] at hv
              exact (Finset.mem_erase.mp ha).1 (Fin.ext hv)
            · rcases Finset.mem_image.mp hr2 with ⟨a, ha, rfl⟩
              intro h0
              rw [neg_eq_zero] at h0
              have ha0 : (a.val : ZMod p) = 0 := (mul_eq_zero.mp (by simpa using h0)).resolve_left h2ne
              have hv := congrArg ZMod.val ha0
              rw [ZMod.val_natCast_of_lt (by have := a.isLt; omega), ZMod.val_zero] at hv
              exact (Finset.mem_erase.mp ha).1 (Fin.ext hv)
          · rw [Finset.card_union_of_disjoint hdisj,
              Finset.card_image_of_injective _ hinj,
              Finset.card_image_of_injective _ (fun a b h => hinj (neg_injective h)),
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, Finset.card_univ, Fintype.card_fin, ZMod.card]
            omega
        rw [hP1, hP2, ← Finset.prod_union hdisj, hunion, prod_one_sub_zetaZ_nonzero]
      calc (∏ k ∈ Finset.univ.erase (0 : Fin (n + 1)), (1 - x_val p k)) *
            ((-1 : ℂ) ^ n * (zeta p) ^ (n * (n + 1)) *
              ∏ k ∈ Finset.univ.erase (0 : Fin (n + 1)), (1 - (zeta p) ^ (-(2 * k.val : ℤ))))
          = (-1 : ℂ) ^ n * (zeta p) ^ (n * (n + 1)) *
            ((∏ k ∈ Finset.univ.erase (0 : Fin (n + 1)), (1 - x_val p k)) *
              ∏ k ∈ Finset.univ.erase (0 : Fin (n + 1)), (1 - (zeta p) ^ (-(2 * k.val : ℤ)))) := by ring
        _ = (-1 : ℂ) ^ n * (zeta p) ^ (n * (n + 1)) * (p : ℂ) := by rw [hcomb_p]
    -- Compute (lam_val p) ^ (2 * n) = (-1/p)^n * p^n * ζ^(2*n*((p^2-1)/4))
    have hlam_sq : (lam_val p) ^ 2 = (legendreSym p (-1) : ℂ) * (p : ℂ) * (zeta p) ^ (2 * ((p ^ 2 - 1) / 4)) := by
      unfold lam_val
      have hleg2_sq : (legendreSym p 2 : ℂ) ^ 2 = 1 := by
        have h2 : legendreSym p 2 = 1 ∨ legendreSym p 2 = -1 := by
          rw [legendreSym.at_two hp2, ZMod.χ₈_nat_mod_eight]
          have hcases : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
          rcases hcases with h | h | h | h <;> rw [h] <;> decide
        rcases h2 with h2 | h2 <;> simp [h2]
      have hlegm1_sq : (legendreSym p (-1) : ℂ) ^ 2 = 1 := by
        rw [legendreSym.at_neg_one hp2]
        by_cases h4 : p % 4 = 1
        · rw [ZMod.χ₄_nat_one_mod_four h4]; norm_num
        · rw [ZMod.χ₄_nat_three_mod_four (by omega)]; norm_num
      calc ((legendreSym p (-1) : ℂ) * ((legendreSym p 2 : ℂ) * gaussSum p) * (zeta p) ^ ((p ^ 2 - 1) / 4)) ^ 2
          = ((legendreSym p (-1) : ℂ) ^ 2) * ((legendreSym p 2 : ℂ) ^ 2) * (gaussSum p) ^ 2 *
            ((zeta p) ^ ((p ^ 2 - 1) / 4)) ^ 2 := by ring
        _ = (legendreSym p (-1) : ℂ) * (p : ℂ) * (zeta p) ^ (2 * ((p ^ 2 - 1) / 4)) := by
            rw [hlegm1_sq, hleg2_sq, gaussSum_sq hp2, ← pow_mul, mul_comm ((p ^ 2 - 1) / 4) 2]; ring
    have hVD_sq : ((V_mat p).det ^ 2 * (D_mat p).det ^ 2) ^ 2 = ((V_mat p).det ^ 4)⁻¹ := by
      have h := det_D_sq_mul_det_V_pow_four hp2
      have hne : (V_mat p).det ^ 4 ≠ 0 := pow_ne_zero 4 (V_mat_det_ne_zero hp2)
      have hD4 : ((D_mat p).det ^ 2) ^ 2 * ((V_mat p).det ^ 4) ^ 2 = 1 := by
        calc ((D_mat p).det ^ 2) ^ 2 * ((V_mat p).det ^ 4) ^ 2
            = ((D_mat p).det ^ 2 * (V_mat p).det ^ 4) ^ 2 := by ring
          _ = 1 := by rw [h, one_pow]
      refine (inv_eq_of_mul_eq_one_left ?_).symm
      calc ((V_mat p).det ^ 2 * (D_mat p).det ^ 2) ^ 2 * (V_mat p).det ^ 4
          = ((D_mat p).det ^ 2) ^ 2 * ((V_mat p).det ^ 4) ^ 2 := by ring
        _ = 1 := hD4
    -- Assemble (((Mminus_mat p).det) ^ 2)⁻¹ as product of units in R, (V.det^4 / p^(n+1)), and (H.det⁻¹)^2!
    let c0 : ℂ := (-1 : ℂ) ^ n * (zeta p) ^ (-((n * (n + 1) : ℕ) : ℤ))
    have hc0_sq : c0 ^ 2 = (zeta p) ^ (-(2 * (n * (n + 1) : ℤ))) := by
      dsimp only [c0]
      rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, neg_one_sq, one_pow, one_mul,
        ← zpow_natCast _ 2, ← _root_.zpow_mul]; congr 1; push_cast; ring
    have hsq_eq : (((d_val p 0)⁻¹ * (lam_val p) ^ n * c0⁻¹ *
        (V_mat p).det ^ 2 * (D_mat p).det ^ 2 * (H_mat p).det) ^ 2)⁻¹ =
        ((-1 : ℂ) ^ n * (legendreSym p (-1) : ℂ) ^ n *
          (zeta p) ^ (-((n * (n + 1) : ℤ)) - 2 * (n * (((p ^ 2 - 1) / 4 : ℕ) : ℤ)) - 2 * (n * (n + 1) : ℤ))) *
        ((V_mat p).det ^ 4 / (p : ℂ) ^ (n + 1)) *
        (((H_mat p).det)⁻¹) ^ 2 := by
      have hlam_2n : ((lam_val p) ^ n) ^ 2 =
          (legendreSym p (-1) : ℂ) ^ n * (p : ℂ) ^ n * (zeta p) ^ (2 * n * ((p ^ 2 - 1) / 4)) := by
        rw [← pow_mul, mul_comm n 2, pow_mul, hlam_sq, mul_pow, mul_pow, ← pow_mul]
        congr 1; ring
      have hrew : ((d_val p 0)⁻¹ * (lam_val p) ^ n * c0⁻¹ *
          (V_mat p).det ^ 2 * (D_mat p).det ^ 2 * (H_mat p).det) ^ 2 =
          ((d_val p 0)⁻¹) ^ 2 * ((lam_val p) ^ n) ^ 2 * (c0 ^ 2)⁻¹ *
          ((V_mat p).det ^ 2 * (D_mat p).det ^ 2) ^ 2 * (H_mat p).det ^ 2 := by ring
      rw [hrew, hd0_sq, hlam_2n, hc0_sq, hVD_sq]
      have hneg1_inv : ((-1 : ℂ) ^ n)⁻¹ = (-1 : ℂ) ^ n := by
        rcases neg_one_pow_eq_or ℂ n with h | h <;> rw [h] <;> norm_num
      have hlegm1_inv : ((legendreSym p (-1) : ℂ) ^ n)⁻¹ = (legendreSym p (-1) : ℂ) ^ n := by
        have h1 : (legendreSym p (-1) : ℂ) = 1 ∨ (legendreSym p (-1) : ℂ) = -1 := by
          rw [legendreSym.at_neg_one hp2]
          by_cases h4 : p % 4 = 1
          · left; rw [ZMod.χ₄_nat_one_mod_four h4]; norm_num
          · right; rw [ZMod.χ₄_nat_three_mod_four (by omega)]; norm_num
        rcases h1 with h | h <;> rw [h]
        · simp
        · rcases neg_one_pow_eq_or ℂ n with h2 | h2 <;> rw [h2] <;> norm_num
      have hz_inv : ((zeta p) ^ (n * (n + 1)) * (zeta p) ^ (2 * n * ((p ^ 2 - 1) / 4)) *
          ((zeta p) ^ (-(2 * (n * (n + 1) : ℤ))))⁻¹)⁻¹ =
          (zeta p) ^ (-((n * (n + 1) : ℤ)) - 2 * (n * (((p ^ 2 - 1) / 4 : ℕ) : ℤ)) - 2 * (n * (n + 1) : ℤ)) := by
        rw [mul_inv, mul_inv, inv_inv, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_neg,
          ← _root_.zpow_neg, ← zpow_add₀ (zeta_ne_zero p), ← zpow_add₀ (zeta_ne_zero p)]
        congr 1; push_cast; ring
      have hp_pow : (p : ℂ) * (p : ℂ) ^ n = (p : ℂ) ^ (n + 1) := by rw [pow_succ, mul_comm]
      have hgroup : (-1 : ℂ) ^ n * (zeta p) ^ (n * (n + 1)) * (p : ℂ) *
          ((legendreSym p (-1) : ℂ) ^ n * (p : ℂ) ^ n * (zeta p) ^ (2 * n * ((p ^ 2 - 1) / 4))) *
          ((zeta p) ^ (-(2 * (n * (n + 1) : ℤ))))⁻¹ * ((V_mat p).det ^ 4)⁻¹ * (H_mat p).det ^ 2 =
          ((-1 : ℂ) ^ n * (legendreSym p (-1) : ℂ) ^ n) *
          ((zeta p) ^ (n * (n + 1)) * (zeta p) ^ (2 * n * ((p ^ 2 - 1) / 4)) *
            ((zeta p) ^ (-(2 * (n * (n + 1) : ℤ))))⁻¹) *
          (((p : ℂ) ^ (n + 1)) * ((V_mat p).det ^ 4)⁻¹) * (H_mat p).det ^ 2 := by
        rw [← hp_pow]; ring
      rw [hgroup, mul_inv, mul_inv, mul_inv, mul_inv, hneg1_inv, hlegm1_inv, hz_inv, mul_inv, inv_inv,
        inv_pow, div_eq_mul_inv]
      ring
    rw [hsq_eq]
    refine Subalgebra.mul_mem R (Subalgebra.mul_mem R ?_ (det_V_pow_four_div_p_mem_adjoin hp2))
      (Subalgebra.pow_mem R (det_H_inv_mem_adjoin hp2) 2)
    exact Subalgebra.mul_mem R (Subalgebra.mul_mem R
      (Subalgebra.pow_mem R (Subalgebra.neg_mem R (Subalgebra.one_mem R)) n)
      (Subalgebra.pow_mem R (Subalgebra.intCast_mem R _) n))
      (zeta_zpow_mem_adjoin _)
  -- Apply rat_mem_adjoin_zeta_isInt to (((M p).det : ℚ) ^ 2)⁻¹!
  have hq_mem : (((((OMA.S_mo_310443.M p).det : ℚ) ^ 2)⁻¹ : ℚ) : ℂ) ∈ R := by
    simpa using hM_sq_inv_mem
  rcases rat_mem_adjoin_zeta_isInt ((((OMA.S_mo_310443.M p).det : ℚ) ^ 2)⁻¹) hq_mem with ⟨z, hz⟩
  have hmul1 : (OMA.S_mo_310443.M p).det ^ 2 * z = 1 := by
    have hq : ((OMA.S_mo_310443.M p).det : ℚ) ^ 2 * (z : ℚ) = 1 := by
      rw [hz]
      exact mul_inv_cancel₀ (pow_ne_zero 2 (Int.cast_ne_zero.mpr hM_ne))
    exact_mod_cast hq
  have hsq1 : (OMA.S_mo_310443.M p).det ^ 2 = 1 := by
    have hge1 : 1 ≤ (OMA.S_mo_310443.M p).det ^ 2 := by
      have : (OMA.S_mo_310443.M p).det ^ 2 > 0 := sq_pos_of_ne_zero hM_ne
      omega
    have hz_pos : 0 < z := by nlinarith
    nlinarith
  exact sq_eq_one_iff.mp hsq1

/-- Final Theorem for `mo-310443`! -/
theorem mo310443_main :
    ∀ p : ℕ, (hp : p.Prime) → 3 < p →
      haveI := Fact.mk hp
      (OMA.S_mo_310443.M p).det =
        (if p % 4 = 1 then (-1) ^ ((p - 1) / 4) else (-1) ^ ((OMA.S_mo_310443.h p - 1) / 2).toNat) ∧
      (OMA.S_mo_310443.Mplus p).det = 2 ^ ((p - 1) / 2) * (OMA.S_mo_310443.M p).det := by
  intro p hp hp3
  haveI : Fact p.Prime := Fact.mk hp
  have ⟨hMplus, hmod⟩ := det_Mplus_and_M_mod_p hp3
  have hpm := det_M_eq_pm_one hp3
  have hMeq : (OMA.S_mo_310443.M p).det = targetSign p := by
    have ht_pm : targetSign p = 1 ∨ targetSign p = -1 := by
      unfold targetSign
      split_ifs
      · exact neg_one_pow_eq_or ℤ _
      · exact neg_one_pow_eq_or ℤ _
    rcases hpm with hM | hM <;> rcases ht_pm with ht | ht
    · rw [hM, ht]
    · exfalso; rw [hM, ht] at hmod
      have h2 : (p : ℤ) ∣ 2 := by
        have : (2 : ℤ) = -(-1 - 1) := by norm_num
        rw [this]; exact dvd_neg.mpr hmod
      have hle := Int.le_of_dvd (by norm_num : (0 : ℤ) < 2) h2
      omega
    · exfalso; rw [hM, ht] at hmod
      have h2 : (p : ℤ) ∣ 2 := by
        have : (2 : ℤ) = 1 - -1 := by norm_num
        rw [this]; exact hmod
      have hle := Int.le_of_dvd (by norm_num : (0 : ℤ) < 2) h2
      omega
    · rw [hM, ht]
  refine ⟨by simpa [targetSign] using hMeq, ?_⟩
  rw [hMplus, hMeq]

end Module3D

end Mo310443Proof

theorem OMA.solution : type_of% @OMA.S_mo_310443.main :=
  Mo310443Proof.mo310443_main
