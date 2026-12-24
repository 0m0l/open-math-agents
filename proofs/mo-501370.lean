import OMAStatements.S_mo_501370
import Mathlib

namespace OMA_H_O
open scoped ModularForm MatrixGroups
open UpperHalfPlane ModularForm ModularFormClass EisensteinSeries PowerSeries

noncomputable def mp : PowerSeries ℤ →+* PowerSeries ℂ := PowerSeries.map (Int.castRingHom ℂ)

lemma mp_inj : Function.Injective mp := by
  intro a b h
  ext n
  have := congrArg (PowerSeries.coeff n) h
  simpa [mp] using this

lemma mp_coeff (P : PowerSeries ℤ) (n : ℕ) : (mp P).coeff n = ((P.coeff n : ℤ) : ℂ) := by
  simp [mp]

def B (k : ℤ) (P : PowerSeries ℤ) : Prop := ∃ b : ModularForm 𝒮ℒ k, qExpansion 1 b = mp P

lemma B.mul {k l : ℤ} {P Q : PowerSeries ℤ} (h : B k P) (h' : B l Q) : B (k + l) (P * Q) := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  exact ⟨f.mul g, by rw [ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL, hf, hg, map_mul]⟩

noncomputable def sA : PowerSeries ℤ := PowerSeries.mk fun n => (ArithmeticFunction.sigma 3 n : ℤ)
noncomputable def sB : PowerSeries ℤ := PowerSeries.mk fun n => (ArithmeticFunction.sigma 5 n : ℤ)

lemma qE4 : qExpansion 1 E₄ = mp (1 + 240 * sA) := by
  ext n
  rw [E_qExpansion_coeff _ ⟨2, rfl⟩, mp_coeff, show (240 : PowerSeries ℤ) = PowerSeries.C 240 from rfl,
    map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_one, show bernoulli 4 = -1 / 30 by decide +kernel]
  by_cases h : n = 0
  · simp [h, sA]
  · simp [h, sA]; norm_num

lemma qE6 : qExpansion 1 E₆ = mp (1 - 504 * sB) := by
  ext n
  rw [E_qExpansion_coeff _ ⟨3, rfl⟩, mp_coeff, show (504 : PowerSeries ℤ) = PowerSeries.C 504 from rfl,
    map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_one, show bernoulli 6 = 1 / 42 by decide +kernel]
  by_cases h : n = 0
  · simp [h, sB]
  · simp [h, sB]; norm_num

lemma dvd12 (d : ℤ) : (12 : ℤ) ∣ 5 * d ^ 3 + 7 * d ^ 5 := by
  have : ∀ x : ZMod 12, 5 * x ^ 3 + 7 * x ^ 5 = 0 := by decide
  have h := this (d : ZMod 12)
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).1 (by push_cast; exact h)

lemma exS : ∃ S : PowerSeries ℤ, 5 * sA + 7 * sB = 12 * S := by
  have : ∀ n, ∃ s : ℤ, 5 * (ArithmeticFunction.sigma 3 n : ℤ) + 7 * (ArithmeticFunction.sigma 5 n : ℤ) = 12 * s := by
    intro n
    change (12 : ℤ) ∣ _
    simp only [ArithmeticFunction.sigma_apply]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.dvd_sum fun d _ => dvd12 d
  choose s hs using this
  refine ⟨PowerSeries.mk s, ?_⟩
  ext n
  rw [show (5 : PowerSeries ℤ) = PowerSeries.C 5 from rfl, show (7 : PowerSeries ℤ) = PowerSeries.C 7 from rfl,
    show (12 : PowerSeries ℤ) = PowerSeries.C 12 from rfl]
  simp only [map_add, PowerSeries.coeff_C_mul, sA, sB, PowerSeries.coeff_mk]
  exact hs n

lemma qD0 : (1728 : ℂ) • qExpansion 1 CuspForm.discriminant = qExpansion 1 E₄ ^ 3 - qExpansion 1 E₆ ^ 2 := by
  rw [← ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    ← ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    ← ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
    ← ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL]
  congr 1
  ext z
  have := discriminant_eq_E₄_cube_sub_E₆_sq z
  change (1728 : ℂ) * ModularForm.discriminant z = (E₄.pow 3) z - (E₆.pow 2) z
  rw [this]
  simp only [ModularForm.coe_pow, Pi.pow_apply]
  ring

lemma exU : ∃ U : PowerSeries ℤ, PowerSeries.constantCoeff U = 1 ∧
    qExpansion 1 CuspForm.discriminant = mp (PowerSeries.X * U) := by
  obtain ⟨S, hS⟩ := exS
  have hD : qExpansion 1 CuspForm.discriminant = mp (S + 100 * sA ^ 2 + 8000 * sA ^ 3 - 147 * sB ^ 2) := by
    have h := qD0
    rw [qE4, qE6, ← map_pow, ← map_pow, ← map_sub,
      show (1 + 240 * sA) ^ 3 - (1 - 504 * sB) ^ 2 =
        1728 * (S + 100 * sA ^ 2 + 8000 * sA ^ 3 - 147 * sB ^ 2) by linear_combination 144 * hS,
      map_mul, map_ofNat] at h
    have h2 : (1728 : PowerSeries ℂ) * qExpansion 1 CuspForm.discriminant = 
       (1728 : ℂ) • qExpansion 1 CuspForm.discriminant := by
      rw [PowerSeries.smul_eq_C_mul]; rfl
    refine mul_left_cancel₀ (a := (1728 : PowerSeries ℂ)) ?_ (h2.trans h)
    rw [show (1728 : PowerSeries ℂ) = PowerSeries.C 1728 from rfl]
    simp
  generalize S + 100 * sA ^ 2 + 8000 * sA ^ 3 - 147 * sB ^ 2 = D at hD
  have h0 : D.coeff 0 = 0 := by
    have := CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL
    rw [hD, mp_coeff] at this
    exact_mod_cast this
  obtain ⟨U, rfl⟩ := PowerSeries.X_dvd_iff.2 (by simpa using h0)
  refine ⟨U, ?_, hD⟩
  have := discriminant_qExpansion_coeff_one
  rw [← CuspForm.coe_discriminant, hD, mp_coeff, show 1 = 0 + 1 from rfl, PowerSeries.coeff_succ_X_mul] at this
  simpa using this

lemma B4 : B 4 (1 + 240 * sA) := ⟨E₄, qE4⟩
lemma B6 : B 6 (1 - 504 * sB) := ⟨E₆, qE6⟩

lemma cA : PowerSeries.constantCoeff sA = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, sA, PowerSeries.coeff_mk]; simp
lemma cB : PowerSeries.constantCoeff sB = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, sB, PowerSeries.coeff_mk]; simp

lemma exG (k : ℕ) (hk : Even k) (h2 : k ≠ 2) : ∃ P, PowerSeries.constantCoeff P = 1 ∧ B k P := by
  induction k using Nat.strong_induction_on with | _ k ih =>
  have c4 : PowerSeries.constantCoeff (1 + 240 * sA) = 1 := by
    rw [map_add, map_mul, cA, mul_zero, add_zero, map_one]
  by_cases h0 : k = 0
  · subst h0
    exact ⟨1, map_one _, ModularForm.mcast (by simp) (1 : ModularForm 𝒮ℒ 0), by
      rw [map_one, ModularForm.qExpansion_mcast]; exact ModularForm.qExpansion_one⟩
  by_cases h6 : k = 6
  · subst h6
    exact ⟨_, by rw [map_sub, map_mul, cB, mul_zero, sub_zero, map_one], B6⟩
  have h4 : 4 ≤ k := by grind
  obtain ⟨P, hP, hB⟩ := ih (k - 4) (by omega) (by grind) (by omega)
  refine ⟨P * (1 + 240 * sA), by rw [map_mul, hP, c4, one_mul], ?_⟩
  have := hB.mul B4
  rwa [show ((k - 4 : ℕ) : ℤ) + 4 = k by omega] at this

lemma BD {U : PowerSeries ℤ} (hU : qExpansion 1 CuspForm.discriminant = mp (PowerSeries.X * U)) :
    B 12 (PowerSeries.X * U) :=
  ⟨CuspForm.toModularFormₗ CuspForm.discriminant, hU⟩

lemma exB (i : ℕ) (k : ℕ) (hk : Even k) (h2 : k ≠ 2) :
    ∃ Q, PowerSeries.constantCoeff Q = 1 ∧ B ((k + 12 * i : ℕ) : ℤ) (PowerSeries.X ^ i * Q) := by
  induction i with
  | zero => simpa using exG k hk h2
  | succ i ih =>
    obtain ⟨U, hU1, hU⟩ := exU
    obtain ⟨Q, hQ, hB⟩ := ih
    refine ⟨Q * U, by simp [hQ, hU1], ?_⟩
    have := hB.mul (BD hU)
    rw [show ((k + 12 * i : ℕ) : ℤ) + 12 = ((k + 12 * (i + 1) : ℕ) : ℤ) by push_cast; ring] at this
    rwa [show PowerSeries.X ^ (i + 1) * (Q * U) = PowerSeries.X ^ i * Q * (PowerSeries.X * U) by ring]

lemma Bzero {k : ℤ} {P : PowerSeries ℤ} (h : B k P) (h0 : ∀ f : ModularForm 𝒮ℒ k, f = 0) : P = 0 := by
  obtain ⟨f, hf⟩ := h
  apply mp_inj
  rw [← hf, h0 f, map_zero]
  exact qExpansion_zero 1

lemma Bsub {k : ℤ} {P Q : PowerSeries ℤ} (h : B k P) (h' : B k Q) (c : ℤ) :
    B k (P - PowerSeries.C c * Q) := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  refine ⟨f - (c : ℂ) • g, ?_⟩
  have e : qExpansion 1 (⇑f - ⇑((c : ℂ) • g)) = qExpansion 1 f - qExpansion 1 ((c : ℂ) • g) :=
    ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL f ((c : ℂ) • g)
  have e2 : qExpansion 1 ((c : ℂ) • ⇑g) = (c : ℂ) • qExpansion 1 g :=
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL (c : ℂ) g
  refine e.trans ?_
  refine (congrArg (fun t => qExpansion 1 f - t) e2).trans ?_
  simp only [hf, hg, map_sub, map_mul, PowerSeries.smul_eq_C_mul]
  simp [mp]

lemma key (m : ℤ) (k : ℕ) (P : PowerSeries ℤ) (hB : B k P) (h : ∀ n ≤ k / 12, m ∣ P.coeff n) :
    ∀ n, m ∣ P.coeff n := by
  induction k using Nat.strong_induction_on generalizing P with | _ k ih =>
  by_cases hk : Even k
  swap
  · rw [Bzero hB (fun f => levelOne_odd_weight_eq_zero (by exact_mod_cast Nat.not_even_iff_odd.1 hk) f)]
    simp
  by_cases h2 : k = 2
  · subst h2
    rw [Bzero hB (fun f => rank_zero_iff_forall_zero.mp levelOne_weight_two_rank_zero f)]
    simp
  obtain ⟨G, hG, hBG⟩ := exG k hk h2
  set c := P.coeff 0 with hc
  have hmc : m ∣ c := h 0 (Nat.zero_le _)
  have hR := Bsub hB hBG c
  have hR0 : (P - PowerSeries.C c * G).coeff 0 = 0 := by
    rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply G, hG]; simp [hc]
  suffices H : ∀ n, m ∣ (P - PowerSeries.C c * G).coeff n by
    intro n
    have := H n
    rw [map_sub, PowerSeries.coeff_C_mul] at this
    exact (dvd_sub_left (hmc.mul_right _)).1 this
  have hRd : ∀ n ≤ k / 12, m ∣ (P - PowerSeries.C c * G).coeff n := by
    intro n hn
    rw [map_sub, PowerSeries.coeff_C_mul]
    exact dvd_sub (h n hn) (hmc.mul_right _)
  generalize P - PowerSeries.C c * G = R at hR hR0 hRd
  obtain ⟨T, rfl⟩ := PowerSeries.X_dvd_iff.2 (by simpa using hR0)
  obtain ⟨U, hU1, hU⟩ := exU
  obtain ⟨V, hV⟩ : ∃ V, U * V = 1 := ⟨_, PowerSeries.mul_invOfUnit U 1 (by simpa using hU1)⟩
  obtain ⟨f, hf⟩ := hR
  have hf0 : (qExpansion 1 f).coeff 0 = 0 := by rw [hf, mp_coeff, hR0]; simp
  have hq := qExpansion_eq_qExpansion_discriminant_mul f hf0
  rw [← CuspForm.coe_discriminant, hU, hf] at hq
  have hS : B ((k : ℤ) - 12) (V * T) := by
    refine ⟨CuspForm.discriminantEquiv (toCuspForm f hf0), ?_⟩
    refine mul_left_cancel₀ (a := mp (PowerSeries.X * U)) ?_ (hq.symm.trans ?_)
    · rw [← map_zero mp]
      refine mp_inj.ne (mul_ne_zero PowerSeries.X_ne_zero ?_)
      rintro rfl
      simp at hU1
    · rw [← map_mul]
      congr 1
      linear_combination (-PowerSeries.X * T) * hV
  have hT : T = U * (V * T) := by rw [← mul_assoc, hV, one_mul]
  have main : ∀ n, m ∣ (V * T).coeff n := by
    by_cases h12 : k < 12
    · rw [Bzero hS (fun f => rank_zero_iff_forall_zero.mp (levelOne_neg_weight_rank_zero (by omega)) f)]
      simp
    · rw [show (k : ℤ) - 12 = ((k - 12 : ℕ) : ℤ) by omega] at hS
      refine ih (k - 12) (by omega) _ hS ?_
      intro n hn
      rw [PowerSeries.coeff_mul]
      refine Finset.dvd_sum fun p hp => Dvd.dvd.mul_left ?_ _
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      have := hRd (p.2 + 1) (by omega)
      rwa [PowerSeries.coeff_succ_X_mul] at this
  intro n
  rw [hT, ← mul_assoc, PowerSeries.coeff_mul]
  exact Finset.dvd_sum fun p hp => Dvd.dvd.mul_left (main _) _

end OMA_H_O

open OMA_H_O in
theorem OMA.solution : type_of% @OMA.S_mo_501370.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k f h
    apply ModularForm.sturm_bound_levelOne_nat
    refine lt_of_lt_of_le (b := ((k / 12 + 1 : ℕ) : ℕ∞)) (by exact_mod_cast Nat.lt_succ_self _) ?_
    exact PowerSeries.nat_le_order _ _ fun i hi => h i (by omega)
  · intro k hk h2 i hi h3
    obtain ⟨Q, hQ, hb⟩ := exB i (k - 12 * i) (by grind) h3
    rw [show k - 12 * i + 12 * i = k by omega] at hb
    obtain ⟨b, hb⟩ := hb
    refine ⟨b, fun n => ⟨_, by rw [hb, mp_coeff]⟩, fun j hj => ?_, ?_⟩
    · rw [hb, mp_coeff, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]; simp
    · rw [hb, mp_coeff, PowerSeries.coeff_X_pow_mul', if_pos le_rfl]; simp [hQ]
  · intro k m f hf h
    choose z hz using hf
    have hB : B k (PowerSeries.mk z) := ⟨f, by ext n; rw [mp_coeff, hz]; simp⟩
    have := key m k _ hB (by
      intro n hn
      obtain ⟨w, hw, hd⟩ := h n hn
      rw [hz] at hw
      have : z n = w := by exact_mod_cast hw
      simpa [this] using hd)
    intro n
    exact ⟨z n, hz n, by simpa using this n⟩
