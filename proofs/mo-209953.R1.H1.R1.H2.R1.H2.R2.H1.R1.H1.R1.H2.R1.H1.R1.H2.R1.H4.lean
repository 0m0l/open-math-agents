import OMAReductions.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
The uniqueness theorem of Bender and Glauberman (9.2 to 9.6) from Theorems 7.6, 8.1 and 9.1, with a
new short proof. Theorem 5.7 is proved again here because the last step uses it.
-/
-- Credit: @bigdegenenergy

namespace Unq

section
open Matrix
open scoped commutatorElement
namespace Fit57

theorem par {F : Type*} [Field F] (R X : Matrix (Fin 2) (Fin 2) F)
    (hns : ¬ (R 0 1 = 0 ∧ R 1 0 = 0 ∧ R 0 0 = R 1 1)) (h : X * R = R * X) :
    ∃ l m : F, X = l • R + m • 1 := by
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10
  by_cases hb : R 0 1 = 0
  · by_cases hc : R 1 0 = 0
    · have hw : R 0 0 - R 1 1 ≠ 0 := fun e => hns ⟨hb, hc, sub_eq_zero.1 e⟩
      have f0 : X 0 1 = 0 := by
        refine (mul_eq_zero.1 ?_).resolve_left hw
        rw [hb] at h01; linear_combination -h01
      have g0 : X 1 0 = 0 := by
        refine (mul_eq_zero.1 ?_).resolve_left hw
        rw [hc] at h10; linear_combination h10
      refine ⟨(X 0 0 - X 1 1) / (R 0 0 - R 1 1),
        X 0 0 - (X 0 0 - X 1 1) / (R 0 0 - R 1 1) * R 0 0, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hb, hc, f0, g0]
      field_simp
      ring
    · refine ⟨X 1 0 / R 1 0, X 0 0 - X 1 0 / R 1 0 * R 0 0, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hc]
      · rw [hb] at h00 ⊢
        have : X 0 1 * R 1 0 = 0 := by linear_combination h00
        simpa [hc] using this
      · field_simp
        linear_combination h10
  · refine ⟨X 0 1 / R 0 1, X 0 0 - X 0 1 / R 0 1 * R 0 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hb]
    · field_simp
      linear_combination -h00
    · field_simp
      linear_combination -h01

theorem line {F : Type*} [Field F] (E : Matrix (Fin 2) (Fin 2) F) (hE : E ≠ 0) (v y : Fin 2 → F)
    (hv0 : v ≠ 0) (hv : E *ᵥ v = 0) (hy : E *ᵥ y = 0) : ∃ c : F, y = c • v := by
  have key : v 0 * y 1 = v 1 * y 0 := by
    by_contra hne
    apply hE
    have hne' : v 0 * y 1 - v 1 * y 0 ≠ 0 := sub_ne_zero.2 hne
    ext i j
    have h1 := congrFun hv i
    have h2 := congrFun hy i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at h1 h2
    fin_cases j
    · refine (mul_eq_zero.1 ?_).resolve_right hne'
      simp only [Fin.zero_eta]
      linear_combination y 1 * h1 - v 1 * h2
    · refine (mul_eq_zero.1 ?_).resolve_right hne'
      simp only [Fin.mk_one]
      linear_combination v 0 * h2 - y 0 * h1
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := fun h1 => hv0 (by ext i; fin_cases i <;> simp [h0, h1])
    refine ⟨y 1 / v 1, ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul, h0, mul_zero]
      rw [h0, zero_mul] at key
      exact (mul_eq_zero.1 key.symm).resolve_left h1
    · simp [h1]
  · refine ⟨y 0 / v 0, ?_⟩
    ext i
    fin_cases i
    · simp [h0]
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination key

/-- In a solvable group of odd order of invertible matrices of size two, commutators have
trace two. -/
theorem trace_two {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {H : Type*} [Group H] [Finite H]
    [Group.IsSolvable H] (hodd : Odd (Nat.card H)) (ρ : H →* Matrix (Fin 2) (Fin 2) F)
    (hinj : Function.Injective ρ) : ∀ x ∈ commutator H, (ρ x).trace = 2 := by
  classical
  have hdet : ∀ x ∈ commutator H, (ρ x).det = 1 := by
    intro x hx
    have := Abelianization.commutator_subset_ker ((Matrix.detMonoidHom.comp ρ).toHomUnits) hx
    exact congrArg Units.val (MonoidHom.mem_ker.1 this)
  have hroot : ∀ h : H, h ^ 2 = 1 → h = 1 := by
    intro h hh
    exact orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes hodd.coprime_two_left
      (orderOf_dvd_of_pow_eq_one hh) (orderOf_dvd_natCard h))
  have hsq : ∀ h n : H, (h ^ 2) * n = n * h ^ 2 → h * n = n * h := by
    intro h n hc
    obtain ⟨m, hm⟩ := hodd
    have h4 : (h ^ 2) ^ (m + 1) = h := by
      rw [← pow_mul, show 2 * (m + 1) = Nat.card H + 1 by omega, pow_succ, pow_card_eq_one',
        one_mul]
    have h5 : Commute ((h ^ 2) ^ (m + 1)) n := Commute.pow_left hc _
    rw [h4] at h5
    exact h5
  by_cases hab : commutator H = ⊥
  · intro x hx
    rw [hab, Subgroup.mem_bot] at hx
    rw [hx, map_one, Matrix.trace_one]; simp
  -- a nontrivial commutative normal subgroup in the commutator subgroup
  obtain ⟨N, hNn, hNle, hNb, hNc⟩ : ∃ N : Subgroup H, N.Normal ∧ N ≤ commutator H ∧ N ≠ ⊥ ∧
      ∀ a ∈ N, ∀ b ∈ N, a * b = b * a := by
    have hs : ∃ n, derivedSeries H n = ⊥ := (inferInstance : Group.IsSolvable H).solvable
    let k := Nat.find hs
    have hk : derivedSeries H k = ⊥ := Nat.find_spec hs
    have hk1 : 2 ≤ k := by
      by_contra hlt
      apply hab
      have h1 : derivedSeries H 1 ≤ derivedSeries H k := derivedSeries_antitone H (by omega)
      rw [hk, derivedSeries_one] at h1
      exact le_bot_iff.1 h1
    refine ⟨derivedSeries H (k - 1), derivedSeries_normal H _, ?_, ?_, ?_⟩
    · rw [← derivedSeries_one]; exact derivedSeries_antitone H (by omega)
    · exact Nat.find_min hs (by omega)
    · intro a ha b hb
      have h1 : ⁅a, b⁆ ∈ derivedSeries H k := by
        rw [show k = (k - 1) + 1 by omega, derivedSeries_succ]
        exact Subgroup.commutator_mem_commutator ha hb
      rw [hk, Subgroup.mem_bot] at h1
      exact commutatorElement_eq_one_iff_mul_comm.1 h1
  have hcom : ∀ a ∈ N, ∀ b ∈ N, ρ a * ρ b = ρ b * ρ a := fun a ha b hb => by
    rw [← map_mul, hNc a ha b hb, map_mul]
  have hm1 : ∀ x, (ρ x).trace = ρ x 0 0 + ρ x 1 1 := fun x => Matrix.trace_fin_two _
  by_cases hA : ∃ n ∈ N, (ρ n).trace ≠ 2
  · exfalso
    obtain ⟨n, hn, hs⟩ := hA
    have hd := hdet n (hNle hn)
    have hs2 : (ρ n).trace ≠ -2 := by
      intro hs2
      have h0 : (ρ n + 1).det = 0 := by
        rw [hm1] at hs2
        rw [Matrix.det_fin_two] at hd ⊢
        simp
        linear_combination hd + hs2
      obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
      have h1 : ρ n *ᵥ v = -v := by
        rw [Matrix.add_mulVec, Matrix.one_mulVec] at hv
        exact eq_neg_of_add_eq_zero_left hv
      have hk : ∀ k : ℕ, ρ (n ^ k) *ᵥ v = (-1 : F) ^ k • v := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', map_mul, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, h1, pow_succ]
          simp
      have h3 := hk (Nat.card H)
      rw [pow_card_eq_one', map_one, Matrix.one_mulVec, hodd.neg_one_pow] at h3
      apply hv0
      ext i
      have h4 := congrFun h3 i
      simp only [Pi.smul_apply, smul_eq_mul] at h4
      refine (mul_eq_zero.1 ?_).resolve_left h2
      linear_combination h4
    have hk : (ρ n).trace ^ 2 - 4 ≠ 0 := by
      intro h
      have : ((ρ n).trace - 2) * ((ρ n).trace + 2) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h | h
      · exact hs (sub_eq_zero.1 h)
      · exact hs2 (eq_neg_of_add_eq_zero_left h)
    have hns : ¬ (ρ n 0 1 = 0 ∧ ρ n 1 0 = 0 ∧ ρ n 0 0 = ρ n 1 1) := by
      rintro ⟨hb, hc, he⟩
      apply hk
      rw [Matrix.det_fin_two, hb, he] at hd
      rw [hm1, he]
      linear_combination 4 * hd
    have hcent : ∀ h : H, h * n = n * h := by
      intro h
      have hmN : h * n * h⁻¹ ∈ N := hNn.conj_mem n hn h
      obtain ⟨l, m, hlm⟩ := par (ρ n) (ρ (h * n * h⁻¹)) hns (hcom _ hmN _ hn)
      have ht : (ρ (h * n * h⁻¹)).trace = (ρ n).trace := by
        rw [map_mul, Matrix.trace_mul_comm, ← map_mul]
        congr 2; group
      have hd' := hdet _ (hNle hmN)
      rw [hlm, hm1] at ht
      rw [hlm] at hd'
      rw [hm1] at hk
      rw [Matrix.det_fin_two] at hd hd'
      simp [Matrix.trace_fin_two] at ht hd'
      have hl : (l - 1) * (l + 1) = 0 := by
        refine (mul_eq_zero.1 ?_).resolve_left hk
        generalize ρ n 0 0 = a at *
        generalize ρ n 1 1 = d at *
        generalize ρ n 0 1 = b at *
        generalize ρ n 1 0 = c at *
        linear_combination (-4 : F) * hd' + 4 * l ^ 2 * hd + (2 * m + l * (a + d) + (a + d)) * ht
      rcases mul_eq_zero.1 hl with h1 | h1
      · have hl1 : l = 1 := sub_eq_zero.1 h1
        rw [hl1] at ht
        have hm : m = 0 := by
          refine (mul_eq_zero.1 ?_).resolve_left h2
          linear_combination ht
        rw [hl1, hm] at hlm
        have h3 := hinj (hlm.trans (by simp : (1 : F) • ρ n + (0 : F) • (1 : Matrix (Fin 2) (Fin 2) F) = ρ n))
        exact mul_inv_eq_iff_eq_mul.1 h3
      · have hl1 : l = -1 := eq_neg_of_add_eq_zero_left h1
        rw [hl1] at ht
        have hm : m = ρ n 0 0 + ρ n 1 1 := by
          have : 2 * (m - (ρ n 0 0 + ρ n 1 1)) = 0 := by linear_combination ht
          exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h2)
        have h3 : ρ (h * n * h⁻¹ * n) = ρ 1 := by
          rw [map_mul, hlm, hl1, hm, map_one]
          ext i j
          fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
          · linear_combination hd
          · ring
          · ring
          · linear_combination hd
        have h4 : h * n * h⁻¹ = n⁻¹ := eq_inv_of_mul_eq_one_left (hinj h3)
        apply hsq
        have h5 : h ^ 2 * n * (h ^ 2)⁻¹ = n := by
          calc h ^ 2 * n * (h ^ 2)⁻¹ = h * (h * n * h⁻¹) * h⁻¹ := by
                simp only [pow_two, _root_.mul_inv_rev, mul_assoc]
            _ = h * n⁻¹ * h⁻¹ := by rw [h4]
            _ = (h * n * h⁻¹)⁻¹ := by simp only [_root_.mul_inv_rev, inv_inv, mul_assoc]
            _ = n := by rw [h4, inv_inv]
        exact mul_inv_eq_iff_eq_mul.1 h5
    apply hab
    rw [eq_bot_iff, commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
    apply hinj
    obtain ⟨l, m, e1⟩ := par (ρ n) (ρ a) hns (by rw [← map_mul, hcent, map_mul])
    obtain ⟨l', m', e2⟩ := par (ρ n) (ρ b) hns (by rw [← map_mul, hcent, map_mul])
    rw [map_mul, map_mul, e1, e2]
    simp only [mul_add, add_mul, smul_mul_smul_comm, mul_one, one_mul, mul_comm]
    abel
  · push Not at hA
    obtain ⟨⟨n, hn⟩, hn1'⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hNb
    have hn1 : n ≠ 1 := fun e => hn1' (Subtype.ext e)
    have hR1 : ρ n ≠ 1 := fun e => hn1 (hinj (e.trans (map_one ρ).symm))
    have ht := hA n hn
    have hd := hdet n (hNle hn)
    have hns : ¬ (ρ n 0 1 = 0 ∧ ρ n 1 0 = 0 ∧ ρ n 0 0 = ρ n 1 1) := by
      rintro ⟨hb, hc, he⟩
      rw [hm1, he] at ht
      have h1 : ρ n 1 1 = 1 := by
        have : 2 * (ρ n 1 1 - 1) = 0 := by linear_combination ht
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h2)
      apply hR1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hb, hc, he, h1]
    have hE0 : ρ n - 1 ≠ 0 := fun h => hR1 (sub_eq_zero.1 h)
    have hEd : (ρ n - 1).det = 0 := by
      rw [hm1] at ht
      rw [Matrix.det_fin_two] at hd ⊢
      simp
      linear_combination hd - ht
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hEd
    have hnv : ρ n *ᵥ v = v := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hv
      exact sub_eq_zero.1 hv
    have hfix : ∀ m ∈ N, ρ m *ᵥ v = v := by
      intro m hm
      obtain ⟨l, k, hlk⟩ := par (ρ n) (ρ m) hns (hcom _ hm _ hn)
      have h1 := hA m hm
      rw [hlk, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, ht, Matrix.trace_one] at h1
      simp at h1
      have h3 : l + k = 1 := by
        have : 2 * (l + k - 1) = 0 := by linear_combination h1
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h2)
      rw [hlk, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hnv, Matrix.one_mulVec,
        ← add_smul, h3, one_smul]
    have hline : ∀ h : H, ∃ c : F, ρ h *ᵥ v = c • v := by
      intro h
      refine line (ρ n - 1) hE0 v _ hv0 hv ?_
      have hm : h⁻¹ * n * h ∈ N := by simpa using hNn.conj_mem n hn h⁻¹
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, Matrix.mulVec_mulVec, ← map_mul,
        show n * h = h * (h⁻¹ * n * h) by group, map_mul, ← Matrix.mulVec_mulVec, hfix _ hm]
    choose χ hχ using hline
    have hcan : ∀ a b : F, a • v = b • v → a = b := fun a b h => smul_left_injective F hv0 h
    let X : H →* F :=
      { toFun := χ
        map_one' := hcan _ _ (by rw [← hχ, map_one, Matrix.one_mulVec, one_smul])
        map_mul' := fun a b => hcan _ _ (by
          rw [← hχ, map_mul, ← Matrix.mulVec_mulVec, hχ, Matrix.mulVec_smul, hχ, smul_smul,
            mul_comm]) }
    intro x hx
    have h1 : χ x = 1 :=
      congrArg Units.val (MonoidHom.mem_ker.1 (Abelianization.commutator_subset_ker X.toHomUnits hx))
    have h3 : (ρ x - 1).det = 0 := by
      refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv0, ?_⟩
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hχ, h1, one_smul, sub_self]
    have h4 := hdet x hx
    rw [hm1]
    rw [Matrix.det_fin_two] at h3 h4
    simp at h3
    linear_combination h4 - h3

theorem unip {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {H : Type*} [Group H] [Finite H]
    [Group.IsSolvable H] (hodd : Odd (Nat.card H)) (ρ : H →* Matrix (Fin 2) (Fin 2) F)
    (hinj : Function.Injective ρ) : ∀ x ∈ commutator H, (ρ x - 1) * (ρ x - 1) = 0 := by
  intro x hx
  have h1 := trace_two h2 hodd ρ hinj x hx
  have h3 : (ρ x).det = 1 :=
    congrArg Units.val (MonoidHom.mem_ker.1
      (Abelianization.commutator_subset_ker ((Matrix.detMonoidHom.comp ρ).toHomUnits) hx))
  rw [Matrix.trace_fin_two] at h1
  rw [Matrix.det_fin_two] at h3
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination ρ x 0 0 * h1 - h3
  · linear_combination ρ x 0 1 * h1
  · linear_combination ρ x 1 0 * h1
  · linear_combination ρ x 1 1 * h1 - h3

theorem cyc {V : Type*} [Group V] (h : IsCyclic V) (f g : MulAut V) : f * g = g * f := by
  obtain ⟨v, hv⟩ := h.exists_generator
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hv (f v))
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hv (g v))
  ext w
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hv w)
  simp only [MulAut.mul_apply, map_zpow, ← hm, ← hn, ← _root_.zpow_mul]
  congr 1; ring

/-- A solvable group of odd order that acts on an elementary abelian group of order at most
`p ^ 2`: the elements of the commutator subgroup act as unipotent maps. -/
theorem plane {V : Type*} [Group V] [Finite V] {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : k ≤ 2)
    (hV : Nat.card V = p ^ k) (hcomm : ∀ a b : V, a * b = b * a) (hexp : ∀ a : V, a ^ p = 1)
    {A : Type*} [Group A] [Finite A] [Group.IsSolvable A] (hodd : Odd (Nat.card A))
    (θ : A →* MulAut V) : ∀ x ∈ commutator A, ∀ d, θ x (d⁻¹ * θ x d) = d⁻¹ * θ x d := by
  intro x hx d
  have : Fact p.Prime := ⟨hp⟩
  by_cases hk1 : k ≤ 1
  · have hc : IsCyclic V := by
      have : k = 0 ∨ k = 1 := by omega
      rcases this with h | h
      · rw [h, pow_zero] at hV
        have := (Nat.card_eq_one_iff_unique.1 hV).1
        exact isCyclic_of_subsingleton
      · rw [h, pow_one] at hV
        exact isCyclic_of_prime_card hV
    have h1 : commutator A ≤ θ.ker := by
      rw [commutator_def, Subgroup.commutator_le]
      intro a _ b _
      rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact cyc hc _ _
    have h2 : θ x = 1 := h1 hx
    rw [h2]; rfl
  have hk2 : k = 2 := by omega
  subst hk2
  let _ : CommGroup V := { ‹Group V› with mul_comm := hcomm }
  let _ : Module (ZMod p) (Additive V) := AddCommGroup.zmodModule (n := p) fun a => hexp a.toMul
  have hfr : Module.finrank (ZMod p) (Additive V) = 2 := by
    have h1 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := Additive V)
    rw [Nat.card_zmod, show Nat.card (Additive V) = p ^ 2 from hV] at h1
    exact (Nat.pow_right_injective hp.two_le h1).symm
  let b := Module.finBasisOfFinrankEq (ZMod p) (Additive V) hfr
  let f : MulAut V →* Module.End (ZMod p) (Additive V) :=
    { toFun := fun φ => AddMonoidHom.toZModLinearMap p (MonoidHom.toAdditive φ.toMonoidHom)
      map_one' := LinearMap.ext fun _ => rfl
      map_mul' := fun _ _ => LinearMap.ext fun _ => rfl }
  have hf : ∀ (φ : MulAut V) (v : V), f φ (Additive.ofMul v) = Additive.ofMul (φ v) :=
    fun _ _ => rfl
  let g := LinearMap.toMatrixAlgEquiv b
  let ρ : θ.range →* Matrix (Fin 2) (Fin 2) (ZMod p) :=
    (g : Module.End (ZMod p) (Additive V) →* Matrix (Fin 2) (Fin 2) (ZMod p)).comp
      (f.comp θ.range.subtype)
  have hρ : ∀ y : θ.range, ρ y = g (f y) := fun _ => rfl
  have hinj : Function.Injective ρ := by
    intro y z hyz
    rw [hρ, hρ] at hyz
    have h1 := g.injective hyz
    apply Subtype.ext
    ext v
    have h2 := congrArg (fun T : Module.End (ZMod p) (Additive V) => T (Additive.ofMul v)) h1
    exact h2
  have hs : Group.IsSolvable θ.range := Group.isSolvable_of_surjective θ.rangeRestrict_surjective
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h1 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h1
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h1)
  have hx' : θ.rangeRestrict x ∈ commutator θ.range := by
    have h1 : (commutator A).map θ.rangeRestrict ≤ commutator θ.range := by
      rw [commutator_def, Subgroup.map_commutator, commutator_def]
      exact Subgroup.commutator_mono le_top le_top
    exact h1 ⟨x, hx, rfl⟩
  have h3 := unip h2 (hodd.of_dvd_nat (Subgroup.card_range_dvd θ)) ρ hinj _ hx'
  have h4 : (f (θ x) - 1) * (f (θ x) - 1) = 0 := by
    apply g.injective
    rw [map_mul, map_sub, map_one, map_zero]
    exact h3
  have h5 := congrArg (fun T : Module.End (ZMod p) (Additive V) => T (Additive.ofMul d)) h4
  have h6 : θ x (θ x d / d) / (θ x d / d) = 1 := h5
  have h7 : d⁻¹ * θ x d = θ x d / d := by rw [div_eq_mul_inv, mul_comm]
  rw [h7]
  exact div_eq_one.1 h6
end Fit57
end

section
namespace Fit57
/-- If an automorphism `φ` with `φ ^ r = 1`, `r ≠ p`, moves an element `x` of a `p`-group by a
fixed element, then it fixes `x`. -/
theorem fix_of_step {D : Type*} [Group D] {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hrp : r ≠ p)
    (hD : IsPGroup p D) (φ : MulAut D) (hφ : φ ^ r = 1) {x : D}
    (h : φ (x⁻¹ * φ x) = x⁻¹ * φ x) : φ x = x := by
  have hk : ∀ k : ℕ, (φ ^ k) x = x * (x⁻¹ * φ x) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_pow, h, pow_succ', ← mul_assoc,
        mul_inv_cancel_left]
  have h1 := hk r
  rw [hφ, MulAut.one_apply] at h1
  have h2 : (x⁻¹ * φ x) ^ r = 1 := (mul_eq_left.mp h1.symm)
  obtain ⟨j, hj⟩ := hD (x⁻¹ * φ x)
  have hc : Nat.Coprime r (p ^ j) := Nat.Coprime.pow_right _ ((Nat.coprime_primes hr hp).mpr hrp)
  have h3 : x⁻¹ * φ x = 1 := by
    have h4 := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h2) (orderOf_dvd_of_pow_eq_one hj)
    rw [hc.gcd_eq_one] at h4
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp h4)
  exact (inv_mul_eq_one.mp h3).symm

/-- Powers of a product in class two. -/
theorem class_two_pow {D : Type*} [Group D] {a b z : D} (hz : ∀ g, z * g = g * z)
    (h : b * a = a * b * z) (n : ℕ) : (a * b) ^ n = a ^ n * b ^ n * z ^ (n * (n - 1) / 2) := by
  have hz' : ∀ (k : ℕ) (g : D), z ^ k * g = g * z ^ k := fun k g =>
    (Commute.pow_left (show Commute z g from hz g) k)
  have h1 : ∀ n : ℕ, b ^ n * a = a * b ^ n * z ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc b ^ (n + 1) * a = b ^ n * (b * a) := by rw [pow_succ, mul_assoc]
        _ = (b ^ n * a) * b * z := by rw [h]; simp only [mul_assoc]
        _ = a * b ^ n * (z ^ n * b) * z := by rw [ih]; simp only [mul_assoc]
        _ = a * b ^ (n + 1) * z ^ (n + 1) := by rw [hz']; simp only [pow_succ, mul_assoc]
  induction n with
  | zero => simp
  | succ n ih =>
    have ht : (n + 1) * (n + 1 - 1) / 2 = n + n * (n - 1) / 2 := by
      rw [← Finset.sum_range_id_mul_two, ← Finset.sum_range_id_mul_two,
        Nat.mul_div_cancel _ two_pos, Nat.mul_div_cancel _ two_pos, Finset.sum_range_succ, add_comm]
    calc (a * b) ^ (n + 1) = a ^ n * b ^ n * (z ^ (n * (n - 1) / 2) * (a * b)) := by
          rw [pow_succ, ih]; simp only [mul_assoc]
      _ = a ^ n * (b ^ n * a) * b * z ^ (n * (n - 1) / 2) := by rw [hz']; simp only [mul_assoc]
      _ = a ^ n * a * b ^ n * (z ^ n * b) * z ^ (n * (n - 1) / 2) := by
          rw [h1]; simp only [mul_assoc]
      _ = _ := by rw [hz', ht, pow_add z, pow_succ a, pow_succ b]; simp only [mul_assoc]

/-- Elementary abelian subgroups have order at most `p ^ 2` if none has order `p ^ 3`. -/
theorem ea_card {D : Type*} [Group D] [Finite D] {p : ℕ} (hp : p.Prime)
    (hE : ∀ E : Subgroup D, (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) → (∀ a ∈ E, a ^ p = 1) →
      Nat.card E ≠ p ^ 3) (E : Subgroup D) (h1 : ∀ a ∈ E, ∀ b ∈ E, a * b = b * a)
    (h2 : ∀ a ∈ E, a ^ p = 1) : ∃ k ≤ 2, Nat.card E = p ^ k := by
  have : Fact p.Prime := ⟨hp⟩
  have hP : IsPGroup p E := fun a => ⟨1, by
    rw [pow_one]; exact Subtype.ext (h2 a a.2)⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hP
  refine ⟨k, ?_, hk⟩
  by_contra hlt
  obtain ⟨F, hF⟩ := Sylow.exists_subgroup_card_pow_prime (G := E) p (n := 3)
    (hk ▸ pow_dvd_pow p (by omega))
  refine hE (F.map E.subtype) ?_ ?_ ?_
  · rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩
    exact h1 _ a.2 _ b.2
  · rintro _ ⟨a, -, rfl⟩
    exact h2 _ a.2
  · rw [Subgroup.card_map_of_injective E.subtype_injective, hF]

/-- A nontrivial finite `p`-group has a proper subgroup that contains all `p`-th powers and all
commutators. -/
theorem exists_max {D : Type*} [Group D] [Finite D] [Nontrivial D] {p : ℕ} (hp : p.Prime)
    (hD : IsPGroup p D) : ∃ M : Subgroup D, M ≠ ⊤ ∧ (∀ x : D, x ^ p ∈ M) ∧
      ∀ a b : D, a * b * a⁻¹ * b⁻¹ ∈ M := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hD
  have hk0 : k ≠ 0 := by
    rintro rfl
    have := Finite.one_lt_card (α := D)
    rw [hk, pow_zero] at this
    omega
  obtain ⟨M, hM⟩ := Sylow.exists_subgroup_card_pow_prime (G := D) p (n := k - 1)
    (hk ▸ pow_dvd_pow p (by omega))
  have hi : M.index = p := by
    have h1 := M.index_mul_card
    rw [hM, hk] at h1
    have h2 : p ^ k = p * p ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
    rw [h2] at h1
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) h1
  have hn : M.Normal := by
    apply Subgroup.normal_of_index_eq_minFac_card
    rw [hi, hk, hp.pow_minFac hk0]
  refine ⟨M, ?_, ?_, ?_⟩
  · rintro rfl
    rw [Subgroup.index_top] at hi
    exact hp.one_lt.ne hi
  · intro x
    have := M.pow_index_mem x
    rwa [hi] at this
  · intro a b
    have hc : Nat.card (D ⧸ M) = p := hi
    have := isCyclic_of_prime_card hc
    rw [← QuotientGroup.eq_one_iff]
    have h1 := (IsCyclic.isMulCommutative (α := D ⧸ M)).is_comm.comm (a : D ⧸ M) (b : D ⧸ M)
    change (a : D ⧸ M) * b * (a : D ⧸ M)⁻¹ * (b : D ⧸ M)⁻¹ = 1
    rw [h1]
    group


/-- Restriction of an action to an invariant subgroup. -/
theorem exists_res {A D : Type*} [Group A] [Group D] (θ : A →* MulAut D) (K : Subgroup D)
    (h : ∀ a, ∀ y ∈ K, θ a y ∈ K) : ∃ r : A →* MulAut K, ∀ a (x : K), ((r a x : K) : D) = θ a x :=
  ⟨MonoidHom.mk' (fun a =>
    { toFun := fun y => ⟨θ a y, h a y y.2⟩
      invFun := fun y => ⟨θ a⁻¹ y, h a⁻¹ y y.2⟩
      left_inv := fun y => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp)
      map_mul' := fun y z => Subtype.ext (by simp) })
    fun a b => MulEquiv.ext fun y => Subtype.ext (by
      change θ (a * b) y = θ a (θ b y)
      rw [map_mul]; rfl), fun _ _ => rfl⟩

/-- A solvable group `A` of odd order acts on a `p`-group `D`, `p` odd, without elementary abelian
subgroups of order `p ^ 3`. An element of the commutator subgroup of `A` that acts with order
dividing a prime `r ≠ p` acts trivially. -/
theorem act_prime {A : Type*} [Group A] [Finite A] [Group.IsSolvable A] (hodd : Odd (Nat.card A))
    {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hp2 : p ≠ 2) (hrp : r ≠ p) :
    ∀ n : ℕ, ∀ (D : Type) [Group D] [Finite D], Nat.card D = n → IsPGroup p D →
      (∀ E : Subgroup D, (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) → (∀ a ∈ E, a ^ p = 1) →
        Nat.card E ≠ p ^ 3) → ∀ θ : A →* MulAut D, ∀ g ∈ commutator A, (θ g) ^ r = 1 →
        θ g = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
  intro D _ _ hn hD hE θ g hg hφ
  have : Fact p.Prime := ⟨hp⟩
  by_contra hne
  have hnt : Nontrivial D := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hne (MulEquiv.ext fun x => Subsingleton.elim _ _)
  have hstep : ∀ x, θ g (x⁻¹ * θ g x) = x⁻¹ * θ g x → θ g x = x := fun x h =>
    fix_of_step hp hr hrp hD (θ g) hφ h
  -- proper invariant subgroups are fixed
  have hfix : ∀ K : Subgroup D, K ≠ ⊤ → (∀ a, ∀ x ∈ K, θ a x ∈ K) → ∀ x ∈ K, θ g x = x := by
    intro K hK hinv
    have hlt : Nat.card K < n := by
      rw [← hn]
      exact lt_of_le_of_ne (Subgroup.card_le_card_group K) fun h =>
        hK (Subgroup.eq_top_of_card_eq K h)
    obtain ⟨ρ, hρ⟩ := exists_res θ K hinv
    have hpw : ∀ (k : ℕ) (x : K), (((ρ g ^ k) x : K) : D) = (θ g ^ k) x := by
      intro k
      induction k with
      | zero => intro x; simp
      | succ k ihk =>
        intro x
        rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply, ← ihk]; exact hρ _ _
    have h1 := ih _ hlt K rfl (hD.to_subgroup K) (by
      intro E h1 h2 h3
      refine hE (E.map K.subtype) ?_ ?_ ?_
      · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        exact congrArg Subtype.val (h1 a ha b hb)
      · rintro _ ⟨a, ha, rfl⟩
        exact congrArg Subtype.val (h2 a ha)
      · rw [Subgroup.card_map_of_injective K.subtype_injective, h3]) ρ g hg (by
      ext x
      rw [hpw, hφ]; rfl)
    intro x hx
    exact (hρ g ⟨x, hx⟩).symm.trans (congrArg (fun f : MulAut K => ((f ⟨x, hx⟩ : K) : D)) h1)
  have hfix' : ∀ K : Subgroup D, K ≠ ⊤ → (∀ a, ∀ x ∈ K, θ a x ∈ K) → ∀ a, ∀ x ∈ K,
      θ (a * g * a⁻¹) x = x := by
    intro K hK hinv a x hx
    have h1 := hfix K hK hinv _ (hinv a⁻¹ x hx)
    rw [map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply, h1, ← MulAut.mul_apply, ← map_mul,
      mul_inv_cancel, map_one, MulAut.one_apply]
  -- the elements `x⁻¹ * φ x`, for the conjugates `φ` of `θ g`, generate
  have hgen : Subgroup.closure (Set.range fun q : A × D => q.2⁻¹ * θ (q.1 * g * q.1⁻¹) q.2) = ⊤ := by
    by_contra hL
    refine hne (MulEquiv.ext fun x => hstep x ?_)
    refine hfix _ hL ?_ _ (Subgroup.subset_closure ⟨(1, x), by simp⟩)
    intro a y hy
    induction hy using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨⟨b, x⟩, rfl⟩ := hy
      refine Subgroup.subset_closure ⟨(a * b, θ a x), ?_⟩
      change (θ a x)⁻¹ * θ (a * b * g * (a * b)⁻¹) (θ a x) = θ a (x⁻¹ * θ (b * g * b⁻¹) x)
      rw [map_mul (θ a), map_inv, ← MulAut.mul_apply, ← MulAut.mul_apply, ← map_mul, ← map_mul]
      congr 3; group
    | one => rw [map_one]; exact Subgroup.one_mem _
    | mul a b _ _ ha hb => rw [map_mul]; exact Subgroup.mul_mem _ ha hb
    | inv a _ ha => rw [map_inv]; exact Subgroup.inv_mem _ ha
  -- proper normal invariant subgroups are central
  have hcen : ∀ K : Subgroup D, K ≠ ⊤ → (∀ a, ∀ x ∈ K, θ a x ∈ K) →
      (∀ x ∈ K, ∀ g, g * x * g⁻¹ ∈ K) → ∀ x ∈ K, ∀ g, g * x = x * g := by
    intro K hK hinv hnor x hx
    have h1 : Subgroup.closure (Set.range fun q : A × D => q.2⁻¹ * θ (q.1 * g * q.1⁻¹) q.2) ≤
        Subgroup.centralizer {x} := by
      rw [Subgroup.closure_le]
      rintro _ ⟨⟨a, d⟩, rfl⟩
      have h2 := hfix' K hK hinv a _ (hnor x hx d)
      rw [map_mul (θ _), map_mul (θ _), map_inv (θ _), hfix' K hK hinv a x hx] at h2
      refine Subgroup.mem_centralizer_singleton_iff.mpr ?_
      change d⁻¹ * θ (a * g * a⁻¹) d * x = x * (d⁻¹ * θ (a * g * a⁻¹) d)
      generalize θ (a * g * a⁻¹) d = e at h2 ⊢
      have h3 : e * x = d * x * d⁻¹ * e := by rw [← h2]; group
      rw [mul_assoc, h3]; group
    intro g
    exact Subgroup.mem_centralizer_singleton_iff.mp (h1 (hgen ▸ Subgroup.mem_top g))
  -- the subgroup generated by powers and commutators
  let S : Set D := (Set.range fun x : D => x ^ p) ∪
    Set.range fun q : D × D => q.1 * q.2 * q.1⁻¹ * q.2⁻¹
  let N : Subgroup D := Subgroup.closure S
  have hNt : N ≠ ⊤ := by
    obtain ⟨M, hM, h1, h2⟩ := exists_max hp hD
    intro h
    apply hM
    rw [eq_top_iff, ← h, Subgroup.closure_le]
    rintro _ (⟨x, rfl⟩ | ⟨q, rfl⟩)
    · exact h1 x
    · exact h2 _ _
  have hNmap : ∀ f : D →* D, ∀ x ∈ N, f x ∈ N := by
    intro f y hy
    induction hy using Subgroup.closure_induction with
    | mem y hy =>
      apply Subgroup.subset_closure
      rcases hy with ⟨x, rfl⟩ | ⟨q, rfl⟩
      · exact Or.inl ⟨f x, by simp⟩
      · exact Or.inr ⟨(f q.1, f q.2), by simp⟩
    | one => rw [map_one]; exact Subgroup.one_mem _
    | mul a b _ _ ha hb => rw [map_mul]; exact Subgroup.mul_mem _ ha hb
    | inv a _ ha => rw [map_inv]; exact Subgroup.inv_mem _ ha
  have hNi : ∀ a, ∀ x ∈ N, θ a x ∈ N := fun a => hNmap (θ a).toMonoidHom
  have hNn : ∀ x ∈ N, ∀ g, g * x * g⁻¹ ∈ N := fun x hx g =>
    hNmap (MulAut.conj g).toMonoidHom x hx
  have hNc := hcen N hNt hNi hNn
  have hpow : ∀ x : D, x ^ p ∈ N := fun x => Subgroup.subset_closure (Or.inl ⟨x, rfl⟩)
  have hcom : ∀ a b : D, a * b * a⁻¹ * b⁻¹ ∈ N := fun a b =>
    Subgroup.subset_closure (Or.inr ⟨(a, b), rfl⟩)
  have hdiv : p ∣ p * (p - 1) / 2 := by
    obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp2
    refine ⟨m, ?_⟩
    have : p - 1 = m * 2 := by omega
    rw [this, ← mul_assoc, Nat.mul_div_cancel _ two_pos]
  -- `p`-th power is multiplicative
  have hmul : ∀ a b : D, (a * b) ^ p = a ^ p * b ^ p := by
    intro a b
    let z := b⁻¹ * a⁻¹ * b⁻¹⁻¹ * a⁻¹⁻¹
    have hzN : z ∈ N := hcom b⁻¹ a⁻¹
    have hz : ∀ g, z * g = g * z := fun g => (hNc z hzN g).symm
    have h1 : b * a = a * b * z := by simp only [z]; group
    have hzp : z ^ p = 1 := by
      have h2 := class_two_pow (a := a) (b := b) hz h1
      have h3 : ∀ n : ℕ, b * a ^ n = a ^ n * b * z ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          have h5 : z ^ n * a = a * z ^ n := Commute.pow_left (show Commute z a from hz a) n
          calc b * a ^ (n + 1) = (b * a ^ n) * a := by rw [pow_succ, mul_assoc]
            _ = a ^ n * b * (z ^ n * a) := by rw [ihn]; simp only [mul_assoc]
            _ = a ^ n * (b * a) * z ^ n := by rw [h5]; simp only [mul_assoc]
            _ = a ^ n * a * b * (z * z ^ n) := by rw [h1]; simp only [mul_assoc]
            _ = _ := by rw [← pow_succ', ← pow_succ]
      have h4 := h3 p
      rw [hNc _ (hpow a) b] at h4
      exact (mul_eq_left.mp h4.symm)
    rw [class_two_pow hz h1 p]
    obtain ⟨m, hm⟩ := hdiv
    rw [hm, pow_mul, hzp, one_pow, mul_one]
  have hexp : ∀ x : D, x ^ p = 1 := by
    intro x
    have hx : x ∈ Subgroup.closure (Set.range fun q : A × D => q.2⁻¹ * θ (q.1 * g * q.1⁻¹) q.2) :=
      hgen ▸ Subgroup.mem_top x
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨⟨a, x⟩, rfl⟩ := hy
      change (x⁻¹ * θ (a * g * a⁻¹) x) ^ p = 1
      rw [hmul, ← map_pow (θ _), hfix' N hNt hNi a _ (hpow x), inv_pow, inv_mul_cancel]
    | one => exact one_pow _
    | mul a b _ _ ha hb => rw [hmul, ha, hb, one_mul]
    | inv a _ ha => rw [inv_pow, ha, inv_one]
  by_cases hab : ∀ a b : D, a * b = b * a
  · obtain ⟨k, hk, hc⟩ := ea_card hp hE ⊤ (fun a _ b _ => hab a b) fun a _ => hexp a
    rw [Subgroup.card_top] at hc
    exact hne (MulEquiv.ext fun d => hstep d (plane hp hp2 hk hc hab hexp hodd θ g hg d))
  push Not at hab
  obtain ⟨x, b, hxb⟩ := hab
  let Z := Subgroup.center D
  have hZm : ∀ z ∈ Z, ∀ g, g * z = z * g := fun z hz g => Subgroup.mem_center_iff.mp hz g
  have hxZ : x ∉ Z := fun h => hxb (hZm x h b).symm
  have hbig : ∀ T : Set D, (∀ a ∈ T, ∀ b ∈ T, a * b = b * a) →
      ∃ k ≤ 2, Nat.card (Subgroup.closure T) = p ^ k := by
    intro T hT
    refine ea_card hp hE _ ?_ fun a _ => hexp a
    intro a ha b hb
    have := Subgroup.isMulCommutative_closure hT
    exact congrArg Subtype.val (this.is_comm.comm (⟨a, ha⟩ : Subgroup.closure T) ⟨b, hb⟩)
  let E := Subgroup.closure ((Z : Set D) ∪ {x})
  have hZE : Z ≤ E := fun z hz => Subgroup.subset_closure (Or.inl hz)
  have hxE : x ∈ E := Subgroup.subset_closure (Or.inr rfl)
  obtain ⟨k, hk, hkE⟩ := hbig ((Z : Set D) ∪ {x}) (by
    rintro a (ha | rfl) b (hb | rfl)
    · exact hZm b hb a
    · exact (hZm a ha _).symm
    · exact hZm b hb _
    · rfl)
  have hkE' : Nat.card E = p ^ k := hkE
  have hZpos : 1 < Nat.card Z := by
    have := hD.center_nontrivial
    exact Finite.one_lt_card
  obtain ⟨j, hj⟩ := IsPGroup.iff_card.mp (hD.to_subgroup Z)
  have hj1 : j ≠ 0 := by rintro rfl; rw [hj] at hZpos; simp at hZpos
  have hjk : j < k := by
    have h1 : Nat.card Z < Nat.card E := by
      refine lt_of_le_of_ne (Subgroup.card_le_of_le hZE) fun h => hxZ ?_
      rw [Subgroup.eq_of_le_of_card_ge hZE h.ge]
      exact hxE
    rw [hj, hkE'] at h1
    exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp h1
  have hj' : j = 1 := by omega
  have hk' : k = 2 := by omega
  subst hj' hk'
  have hCE : Subgroup.centralizer {x} ≤ E := by
    intro w hw
    have hw' := Subgroup.mem_centralizer_singleton_iff.mp hw
    let E' := Subgroup.closure ((Z : Set D) ∪ {x, w})
    obtain ⟨m, hm, hmE⟩ := hbig ((Z : Set D) ∪ {x, w}) (by
      rintro a (ha | rfl | rfl) b (hb | rfl | rfl)
      · exact hZm b hb a
      · exact (hZm a ha _).symm
      · exact (hZm a ha _).symm
      · exact hZm b hb _
      · rfl
      · exact hw'.symm
      · exact hZm b hb _
      · exact hw'
      · rfl)
    have hEE : E ≤ E' := Subgroup.closure_mono (by
      rintro a (ha | rfl)
      · exact Or.inl ha
      · exact Or.inr (Or.inl rfl))
    have : E = E' := Subgroup.eq_of_le_of_card_ge hEE (by
      rw [hkE']
      exact hmE.le.trans (Nat.pow_le_pow_right hp.pos hm))
    rw [this]
    exact Subgroup.subset_closure (Or.inr (Or.inr rfl))
  have hNZ : N ≤ Z := fun z hz => Subgroup.mem_center_iff.mpr (hNc z hz)
  let f : D →* Z := MonoidHom.mk' (fun d => ⟨d * x * d⁻¹ * x⁻¹, hNZ (hcom d x)⟩) (by
    intro a b
    apply Subtype.ext
    change a * b * x * (a * b)⁻¹ * x⁻¹ = a * x * a⁻¹ * x⁻¹ * (b * x * b⁻¹ * x⁻¹)
    have h1 := hNc _ (hcom b x) (a * x * a⁻¹ * x⁻¹)
    have h2 := hNc _ (hcom b x) a
    rw [h1]
    calc a * b * x * (a * b)⁻¹ * x⁻¹ = (a * (b * x * b⁻¹ * x⁻¹)) * (x * a⁻¹ * x⁻¹) := by group
      _ = _ := by rw [h2]; group)
  have hker : f.ker ≤ E := by
    intro d hd
    apply hCE
    have h1 : d * x * d⁻¹ * x⁻¹ = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hd)
    exact Subgroup.mem_centralizer_singleton_iff.mpr (by
      have h2 := mul_inv_eq_one.mp h1
      exact mul_inv_eq_iff_eq_mul.mp h2)
  have hcD : Nat.card D ≤ p ^ 3 := by
    have h1 := f.ker.index_mul_card
    rw [Subgroup.index_ker] at h1
    have h2 : Nat.card f.range ≤ p := by
      have := Subgroup.card_le_card_group f.range
      rwa [hj, pow_one] at this
    have h3 : Nat.card f.ker ≤ p ^ 2 := hkE' ▸ Subgroup.card_le_of_le hker
    calc Nat.card D = Nat.card f.range * Nat.card f.ker := h1.symm
      _ ≤ p * p ^ 2 := Nat.mul_le_mul h2 h3
      _ = p ^ 3 := by ring
  have hZi : ∀ a, ∀ z ∈ Z, θ a z ∈ Z := by
    intro a z hz
    refine Subgroup.mem_center_iff.mpr fun g => ?_
    obtain ⟨g, rfl⟩ := (θ a).surjective g
    rw [← map_mul, ← map_mul, hZm z hz g]
  have hZt : Z ≠ ⊤ := fun h => hxZ (h ▸ Subgroup.mem_top x)
  have hmapZ : ∀ a, Z.map (θ a).toMonoidHom = Z := by
    intro a
    refine Subgroup.eq_of_le_of_card_ge ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact hZi a z hz
    · exact (Subgroup.card_map_of_injective (θ a).injective).ge
  let Θ : A →* MulAut (D ⧸ Z) := MonoidHom.mk' (fun a => QuotientGroup.congr Z Z (θ a) (hmapZ a))
    fun a b => MulEquiv.ext fun d => by
      induction d using QuotientGroup.induction_on with
      | H d =>
        change ((θ (a * b) d : D) : D ⧸ Z) = ((θ a (θ b d) : D) : D ⧸ Z)
        rw [map_mul]; rfl
  obtain ⟨i, hi⟩ := IsPGroup.iff_card.mp (hD.to_quotient Z)
  have hi2 : i ≤ 2 := by
    have h1 := Z.index_mul_card
    change Nat.card (D ⧸ Z) * Nat.card Z = _ at h1
    rw [hi, hj, ← pow_add] at h1
    rw [← h1] at hcD
    have := (Nat.pow_le_pow_iff_right hp.one_lt).mp hcD
    omega
  refine hne (MulEquiv.ext fun d => hstep d (hstep _ ?_))
  refine hfix Z hZt hZi _ ?_
  have h1 := plane (V := D ⧸ Z) hp hp2 hi2 hi (by
    intro a b
    induction a using QuotientGroup.induction_on with
    | H a =>
      induction b using QuotientGroup.induction_on with
      | H b =>
        rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
        have h2 := hNZ (hcom b⁻¹ a⁻¹)
        have h3 : (a * b)⁻¹ * (b * a) = b⁻¹ * a⁻¹ * b⁻¹⁻¹ * a⁻¹⁻¹ := by group
        rw [h3]; exact h2) (by
    intro a
    induction a using QuotientGroup.induction_on with
    | H a => rw [← QuotientGroup.mk_pow, hexp]; rfl) hodd Θ g hg (d : D ⧸ Z)
  exact QuotientGroup.eq.mp h1.symm

/-- The same for an element that acts with order prime to `p`. -/
theorem act_pow {A : Type*} [Group A] [Finite A] [Group.IsSolvable A] (hodd : Odd (Nat.card A))
    {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hp2 : p ≠ 2) (hrp : r ≠ p)
    (D : Type) [Group D] [Finite D] (hD : IsPGroup p D)
    (hE : ∀ E : Subgroup D, (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) → (∀ a ∈ E, a ^ p = 1) →
        Nat.card E ≠ p ^ 3) (θ : A →* MulAut D) :
    ∀ k : ℕ, ∀ g ∈ commutator A, g ^ r ^ k = 1 → θ g = 1 := by
  intro k
  induction k with
  | zero => intro g _ h; rw [pow_zero, pow_one] at h; rw [h, map_one]
  | succ k ih =>
    intro g hg h
    refine act_prime hodd hp hr hp2 hrp _ D rfl hD hE θ g hg ?_
    rw [← map_pow]
    exact ih _ (Subgroup.pow_mem _ hg r) (by rw [← pow_mul, ← pow_succ']; exact h)
end Fit57
end

section
open Subgroup
open scoped commutatorElement
namespace Fit57

theorem top_of_sylow {K : Type*} [Group K] [Finite K] (H : Subgroup K)
    (h : ∀ p : ℕ, p.Prime → ∃ P : Sylow p K, (P : Subgroup K) ≤ H) : H = ⊤ := by
  by_contra hH
  have h1 : H.index ≠ 1 := fun h => hH (Subgroup.index_eq_one.1 h)
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h1
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, hP⟩ := h p hp
  exact P.not_dvd_index (hd.trans (Subgroup.index_dvd_of_le hP))

theorem nil_of_comm {T : Type*} [Group T] [Finite T]
    (h : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → ∀ a b : T, (∃ k : ℕ, a ^ p ^ k = 1) →
      (∃ k : ℕ, b ^ q ^ k = 1) → a * b = b * a) : Group.IsNilpotent T := by
  refine (Group.isNilpotent_of_finite_tfae (G := T)).out 0 3 rfl rfl |>.2 ?_
  intro p hp P
  refine Subgroup.normalizer_eq_top_iff.1 (top_of_sylow _ fun q hq => ?_)
  by_cases hqp : q = p
  · subst hqp
    exact ⟨P, Subgroup.le_normalizer⟩
  · have : Fact q.Prime := ⟨hq⟩
    refine ⟨default, fun x hx => ?_⟩
    have hc : ∀ y ∈ (P : Subgroup T), x * y = y * x := by
      intro y hy
      obtain ⟨i, hi⟩ := (default : Sylow q T).isPGroup' ⟨x, hx⟩
      obtain ⟨j, hj⟩ := P.isPGroup' ⟨y, hy⟩
      exact h q p hq hp.out hqp x y ⟨i, congrArg Subtype.val hi⟩ ⟨j, congrArg Subtype.val hj⟩
    refine Subgroup.mem_normalizer_iff.2 fun y => ⟨fun hy => ?_, fun hy => ?_⟩
    · rw [hc y hy, mul_inv_cancel_right]; exact hy
    · have h1 := hc _ hy
      have h2 : x * y * x⁻¹ = y := by
        have h3 : x * y * x⁻¹ * x = x * y := by group
        rw [h3] at h1
        exact mul_left_cancel h1
      rwa [h2] at hy

theorem cent_le {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] (F : Subgroup G) [F.Normal]
    (hmax : ∀ N : Subgroup G, N.Normal → Group.IsNilpotent N → N ≤ F) :
    centralizer (F : Set G) ≤ F := by
  classical
  by_contra hC
  let C := centralizer (F : Set G)
  have hCn : C.Normal := inferInstance
  let D : ℕ → Subgroup G := fun k => (derivedSeries C k).map C.subtype
  have hD : ∀ k, (D k).Normal := fun k => by
    have : (derivedSeries C k).Characteristic := inferInstance
    exact ConjAct.normal_of_characteristic_of_normal
  have hDC : ∀ k, D k ≤ C := fun k => Subgroup.map_subtype_le _
  have hs : ∃ k, D k ≤ F := by
    obtain ⟨n, hn⟩ := (inferInstance : Group.IsSolvable C).solvable
    refine ⟨n, ?_⟩
    change (derivedSeries C n).map C.subtype ≤ F
    rw [hn, Subgroup.map_bot]; exact bot_le
  have hk := Nat.find_spec hs
  have hk0 : Nat.find hs ≠ 0 := by
    intro h
    rw [h] at hk
    apply hC
    change (derivedSeries C 0).map C.subtype ≤ F at hk
    rw [derivedSeries_zero, ← MonoidHom.range_eq_map, Subgroup.range_subtype] at hk
    exact hk
  have hk1 := Nat.find_min hs (m := Nat.find hs - 1) (by omega)
  apply hk1
  refine hmax _ (hD _) ?_
  set K := D (Nat.find hs - 1) with hK
  have hcK : ∀ a ∈ K, ∀ b ∈ K, ⁅a, b⁆ ∈ F := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    apply hk
    refine ⟨⁅a, b⁆, ?_, by simp⟩
    rw [show Nat.find hs = (Nat.find hs - 1) + 1 by omega]
    exact Subgroup.commutator_mem_commutator ha hb
  refine Subgroup.isNilpotent_of_ker_le_center (Abelianization.of (G := K)) ?_
  rw [Abelianization.ker_of, commutator_def, Subgroup.commutator_le]
  intro a _ b _
  refine Subgroup.mem_center_iff.2 fun c => Subtype.ext ?_
  exact (Subgroup.mem_centralizer_iff.1 (hDC _ c.2) _ (hcK a a.2 b b.2)).symm

theorem pel {G : Type*} [Group G] [Finite G] {F O : Subgroup G} [O.Normal] {p k : ℕ}
    (hp : p.Prime) {a b : G} (ha : a ^ p ^ k = 1) (hc : ⁅a, b⁆ ∈ F)
    (hcomm : ∀ v ∈ F, ¬ p ∣ orderOf v → a * v = v * a) (hO : IsPGroup p O)
    (hFO : ∀ u ∈ F, (∃ j : ℕ, u ^ p ^ j = 1) → u ∈ O) : ∃ j : ℕ, ⁅a, b⁆ ^ p ^ j = 1 := by
  set c := ⁅a, b⁆ with hcdef
  obtain ⟨e, m, hm, hem⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos c).ne' p hp.ne_one
  have hco : (p ^ e).Coprime m := Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hm)
  obtain ⟨s, t, hst⟩ := Nat.isCoprime_iff_coprime.2 hco
  have hN : c ^ ((p ^ e : ℕ) * (m : ℕ) : ℤ) = 1 := by
    rw [← Nat.cast_mul, ← hem, zpow_natCast, pow_orderOf_eq_one]
  let v := c ^ (s * (p ^ e : ℕ))
  let u := c ^ (t * (m : ℕ))
  have hcuv : c = u * v := by
    change c = c ^ (t * (m : ℕ)) * c ^ (s * (p ^ e : ℕ))
    rw [← zpow_add, add_comm, hst, zpow_one]
  have hvm : v ^ m = 1 := by
    change (c ^ (s * (p ^ e : ℕ))) ^ m = 1
    rw [← zpow_natCast, ← zpow_mul, mul_assoc, mul_comm, zpow_mul, hN, one_zpow]
  have hup : u ^ p ^ e = 1 := by
    change (c ^ (t * (m : ℕ))) ^ p ^ e = 1
    rw [← zpow_natCast, ← zpow_mul, mul_assoc, mul_comm, mul_comm (m : ℤ), zpow_mul, hN, one_zpow]
  have hvF : v ∈ F := F.zpow_mem hc _
  have huF : u ∈ F := F.zpow_mem hc _
  have hvo : ¬ p ∣ orderOf v := fun h => hm (h.trans (orderOf_dvd_of_pow_eq_one hvm))
  have hav : Commute a v := hcomm v hvF hvo
  have huv : Commute u v := (Commute.refl c).zpow_zpow _ _
  have huO := hFO u huF ⟨e, hup⟩
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (u⁻¹ * a) ^ p ^ j = 1 := by
    have h1 : (u⁻¹ * a) ^ p ^ k ∈ O := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, QuotientGroup.mk_mul,
        (QuotientGroup.eq_one_iff _).2 (O.inv_mem huO), one_mul, ← QuotientGroup.mk_pow, ha]
      rfl
    obtain ⟨i, hi⟩ := hO ⟨_, h1⟩
    refine ⟨k + i, ?_⟩
    rw [pow_add, pow_mul]
    exact congrArg Subtype.val hi
  have hbab : b * a * b⁻¹ = v⁻¹ * (u⁻¹ * a) := by
    have h1 : b * a * b⁻¹ = c⁻¹ * a := by rw [hcdef, commutatorElement_def]; group
    rw [h1, hcuv, mul_inv_rev, mul_assoc]
  have hvw : Commute v⁻¹ (u⁻¹ * a) :=
    (huv.symm.inv_right.mul_right hav.symm).inv_left
  have h2 : v⁻¹ ^ p ^ (k + j) = 1 := by
    have h3 : (b * a * b⁻¹) ^ p ^ (k + j) = 1 := by
      rw [conj_pow, pow_add, pow_mul, ha, one_pow]; group
    rw [hbab, hvw.mul_pow, add_comm, pow_add, pow_mul (u⁻¹ * a), hj, one_pow, mul_one] at h3
    rw [add_comm, pow_add]; exact h3
  have hv1 : v = 1 := by
    rw [inv_pow, inv_eq_one] at h2
    refine orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes
      (Nat.Coprime.pow_left (k + j) ((Nat.Prime.coprime_iff_not_dvd hp).2 hvo))
      (orderOf_dvd_of_pow_eq_one h2) dvd_rfl)
  exact ⟨e, by rw [hcuv, hv1, mul_one]; exact hup⟩
end Fit57
end

section
open Subgroup
open scoped commutatorElement
namespace Fit57
theorem five7 (G : Type) [Group G] [Finite G] (hodd : Odd (Nat.card G)) (hsol : Group.IsSolvable G)
    (F : Subgroup G) (hFn : F.Normal) (hFnil : Group.IsNilpotent F)
    (hmax : ∀ N : Subgroup G, N.Normal → Group.IsNilpotent N → N ≤ F)
    (hrank : ∀ (p : ℕ) (E : Subgroup G), p.Prime → E ≤ F → (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) →
      (∀ a ∈ E, a ^ p = 1) → Nat.card E < p ^ 3) : commutator G ≤ F := by
  classical
  -- the Sylow subgroups of `F`
  have hex : ∀ l : ℕ, l.Prime → ∃ O : Subgroup G, O.Normal ∧ O ≤ F ∧ IsPGroup l O ∧
      (∃ P : Sylow l F, ∀ x ∈ (P : Subgroup F), (x : G) ∈ O) ∧
      (∀ u ∈ F, (∃ j : ℕ, u ^ l ^ j = 1) → u ∈ O) := by
    intro l hl
    have : Fact l.Prime := ⟨hl⟩
    let P : Sylow l F := default
    have hPn : (P : Subgroup F).Normal :=
      (Group.isNilpotent_of_finite_tfae (G := F)).out 0 3 rfl rfl |>.1 hFnil l ⟨hl⟩ P
    have hPc : (P : Subgroup F).Characteristic := P.characteristic_of_normal hPn
    refine ⟨(P : Subgroup F).map F.subtype, ConjAct.normal_of_characteristic_of_normal,
      Subgroup.map_subtype_le _, P.isPGroup'.map _, ⟨P, fun x hx => ⟨x, hx, rfl⟩⟩, ?_⟩
    rintro u hu ⟨j, hj⟩
    have h1 : IsPGroup l (zpowers (⟨u, hu⟩ : F)) := by
      rintro ⟨_, i, rfl⟩
      refine ⟨j, Subtype.ext (Subtype.ext ?_)⟩
      change (u ^ i) ^ l ^ j = 1
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hj, one_zpow]
    obtain ⟨Q, hQ⟩ := h1.exists_le_sylow
    have h2 : Q = P := by
      have := P.unique_of_normal hPn
      exact Subsingleton.elim _ _
    exact ⟨⟨u, hu⟩, h2 ▸ hQ (mem_zpowers _), rfl⟩
  choose! O hOn hOF hOp hOs hOe using hex
  -- coprime elements of the commutator subgroup centralize them
  have hact : ∀ l r : ℕ, l.Prime → r.Prime → r ≠ l → ∀ x ∈ commutator G, (∃ k : ℕ, x ^ r ^ k = 1) →
      x ∈ centralizer (O l : Set G) := by
    rintro l r hl hr hrl x hx ⟨k, hk⟩
    have : Fact l.Prime := ⟨hl⟩
    have hn := hOn l hl
    by_cases hl2 : l = 2
    · obtain ⟨j, hj⟩ := IsPGroup.iff_card.1 (hOp l hl)
      have h1 : Nat.card (O l) = 1 := by
        refine Nat.eq_one_of_dvd_coprimes (hodd.coprime_two_left.pow_left j) ?_
          (Subgroup.card_subgroup_dvd_card (O l))
        rw [hj, hl2]
      rw [Subgroup.card_eq_one.1 h1]
      refine mem_centralizer_iff.2 fun y hy => ?_
      rw [Subgroup.mem_bot.1 hy, one_mul, mul_one]
    · have h1 := act_pow hodd hl hr hl2 hrl (O l) (hOp l hl) (by
        intro E h1 h2 h3
        have h4 := hrank l (E.map (O l).subtype) hl
          ((Subgroup.map_subtype_le _).trans (hOF l hl)) (by
            rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
            exact congrArg Subtype.val (h1 a ha b hb)) (by
            rintro _ ⟨a, ha, rfl⟩
            exact congrArg Subtype.val (h2 a ha))
        rw [Subgroup.card_map_of_injective (O l).subtype_injective, h3] at h4
        exact lt_irrefl _ h4) (MulAut.conjNormal (H := O l)) k x hx hk
      refine mem_centralizer_iff.2 fun y hy => ?_
      have h2 := congrArg (fun f : MulAut (O l) => ((f ⟨y, hy⟩ : O l) : G)) h1
      have h3 : x * y * x⁻¹ = y := h2
      exact (mul_inv_eq_iff_eq_mul.1 h3).symm
  -- elements of `F` of order prime to `p` commute with `p`-elements of the commutator subgroup
  have hcop : ∀ p : ℕ, p.Prime → ∀ x ∈ commutator G, (∃ k : ℕ, x ^ p ^ k = 1) → ∀ v ∈ F,
      ¬ p ∣ orderOf v → x * v = v * x := by
    intro p hp x hx hxk v hv hpv
    have h1 : (centralizer {x}).subgroupOf (zpowers v) = ⊤ := by
      refine top_of_sylow _ fun l hl => ⟨default, fun y hy => ?_⟩
      have : Fact l.Prime := ⟨hl⟩
      obtain ⟨j, hj⟩ := (default : Sylow l (zpowers v)).isPGroup' ⟨y, hy⟩
      have hj' : (y : G) ^ l ^ j = 1 := congrArg (fun t => ((t : zpowers v) : G)) (congrArg Subtype.val hj)
      rw [Subgroup.mem_subgroupOf, mem_centralizer_singleton_iff]
      by_cases hlp : l = p
      · have h2 : (y : G) = 1 := by
          refine orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes
            (Nat.Coprime.pow_left j ((Nat.Prime.coprime_iff_not_dvd hp).2 hpv))
            (hlp ▸ orderOf_dvd_of_pow_eq_one hj') (orderOf_dvd_of_mem_zpowers y.2))
        rw [h2, one_mul, mul_one]
      · have h2 := hOe l hl y ((zpowers_le.2 hv) y.2) ⟨j, hj'⟩
        exact mem_centralizer_iff.1 (hact l p hl hp (Ne.symm hlp) x hx hxk) _ h2
    have h2 : (⟨v, mem_zpowers v⟩ : zpowers v) ∈ (centralizer {x}).subgroupOf (zpowers v) :=
      h1 ▸ Subgroup.mem_top _
    exact (mem_centralizer_singleton_iff.1 (Subgroup.mem_subgroupOf.1 h2)).symm
  refine hmax _ inferInstance (nil_of_comm ?_)
  rintro p q hp hq hpq ⟨a, ha⟩ ⟨b, hb⟩ ⟨k, hk⟩ ⟨m, hm⟩
  have hk' : a ^ p ^ k = 1 := congrArg Subtype.val hk
  have hm' : b ^ q ^ m = 1 := congrArg Subtype.val hm
  apply Subtype.ext
  change a * b = b * a
  have hcC : ∀ l, l.Prime → ⁅a, b⁆ ∈ centralizer (O l : Set G) := by
    intro l hl
    have := hOn l hl
    have hCn : (centralizer (O l : Set G)).Normal := inferInstance
    by_cases hlp : p = l
    · have h1 := hact l q hl hq (fun h => hpq (hlp.trans h.symm)) b hb ⟨m, hm'⟩
      rw [commutatorElement_def]
      exact mul_mem (hCn.conj_mem _ h1 a) (inv_mem h1)
    · have h1 := hact l p hl hp hlp a ha ⟨k, hk'⟩
      rw [commutatorElement_def, show a * b * a⁻¹ * b⁻¹ = a * (b * a⁻¹ * b⁻¹) by group]
      exact mul_mem h1 (hCn.conj_mem _ (inv_mem h1) b)
  have hcF : ⁅a, b⁆ ∈ F := by
    apply cent_le F hmax
    have h1 : (centralizer {⁅a, b⁆}).subgroupOf F = ⊤ := by
      refine top_of_sylow _ fun l hl => ?_
      obtain ⟨P, hP⟩ := hOs l hl
      refine ⟨P, fun y hy => ?_⟩
      rw [Subgroup.mem_subgroupOf, mem_centralizer_singleton_iff]
      exact mem_centralizer_iff.1 (hcC l hl) _ (hP y hy)
    refine mem_centralizer_iff.2 fun y hy => ?_
    have h2 : (⟨y, hy⟩ : F) ∈ (centralizer {⁅a, b⁆}).subgroupOf F := h1 ▸ Subgroup.mem_top _
    exact mem_centralizer_singleton_iff.1 (Subgroup.mem_subgroupOf.1 h2)
  have := hOn p hp
  have := hOn q hq
  obtain ⟨i, hi⟩ := pel hp hk' hcF (hcop p hp a ha ⟨k, hk'⟩) (hOp p hp) (hOe p hp)
  have hcF' : ⁅b, a⁆ ∈ F := by rw [← commutatorElement_inv]; exact F.inv_mem hcF
  obtain ⟨j, hj⟩ := pel hq hm' hcF' (hcop q hq b hb ⟨m, hm'⟩) (hOp q hq) (hOe q hq)
  rw [← commutatorElement_inv, inv_pow, inv_eq_one] at hj
  rw [← commutatorElement_eq_one_iff_mul_comm]
  exact orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes
    (Nat.Coprime.pow i j ((Nat.coprime_primes hp hq).2 hpq))
    (orderOf_dvd_of_pow_eq_one hi) (orderOf_dvd_of_pow_eq_one hj))
end Fit57
end

section
open Subgroup
namespace Aut
/-- An automorphism of prime order `q` of a group of order `p` or `p ^ 2`, `q ≠ p`, forces
`q ∣ p ^ 2 - 1`, by counting fixed points. -/
theorem prime_dvd_of_aut {P : Type*} [Group P] [Finite P] {p q k : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hqp : q ≠ p) (hk : k ≤ 2) (hP : Nat.card P = p ^ k) (φ : MulAut P)
    (hφ : orderOf φ = q) : q ∣ p ^ 2 - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hz : IsPGroup q (zpowers φ) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hφ, pow_one])
  have hmod := hz.card_modEq_card_fixedPoints P
  let F : Subgroup P := MonoidHom.eqLocus φ.toMonoidHom (MonoidHom.id P)
  have hF : Nat.card (MulAction.fixedPoints (zpowers φ) P) = Nat.card F := by
    apply Nat.card_congr
    refine Equiv.subtypeEquivRight fun a => ⟨fun h => h ⟨φ, mem_zpowers φ⟩, fun h g => ?_⟩
    have h1 : φ ∈ MulAction.stabilizer (MulAut P) a := h
    exact (Subgroup.zpowers_le.mpr h1) g.2
  rw [hF, hP] at hmod
  obtain ⟨j, hj, hjc⟩ := (Nat.dvd_prime_pow hp).mp (hP ▸ Subgroup.card_subgroup_dvd_card F)
  rw [hjc] at hmod
  have hlt : j ≠ k := by
    intro h
    have htop : F = ⊤ := Subgroup.eq_top_of_card_eq F (by rw [hjc, hP, h])
    have h1 : φ = 1 := by
      ext a
      have ha : a ∈ F := htop ▸ Subgroup.mem_top a
      exact ha
    rw [h1, orderOf_one] at hφ
    exact hq.one_lt.ne hφ
  have hd : q ∣ p ^ k - p ^ j := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_right hp.pos hj)).mp hmod.symm
  have hfac : p ^ k - p ^ j = p ^ j * (p ^ (k - j) - 1) := by
    rw [Nat.mul_sub, ← pow_add, Nat.add_sub_cancel' hj, mul_one]
  rw [hfac] at hd
  rcases hq.dvd_mul.mp hd with h | h
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)) hqp
  · refine h.trans ?_
    have h2 : k - j ∣ 2 := by
      have : k - j = 1 ∨ k - j = 2 := by omega
      rcases this with h | h <;> simp [h]
    exact Nat.pow_sub_one_dvd_pow_sub_one p h2

/-- If an automorphism `φ` with `φ ^ r = 1`, `r ≠ p`, moves an element `x` of a `p`-group by a
fixed element, then it fixes `x`. -/
theorem fix_of_step {D : Type*} [Group D] {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hrp : r ≠ p)
    (hD : IsPGroup p D) (φ : MulAut D) (hφ : φ ^ r = 1) {x : D}
    (h : φ (x⁻¹ * φ x) = x⁻¹ * φ x) : φ x = x := by
  have hk : ∀ k : ℕ, (φ ^ k) x = x * (x⁻¹ * φ x) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_pow, h, pow_succ', ← mul_assoc,
        mul_inv_cancel_left]
  have h1 := hk r
  rw [hφ, MulAut.one_apply] at h1
  have h2 : (x⁻¹ * φ x) ^ r = 1 := (mul_eq_left.mp h1.symm)
  obtain ⟨j, hj⟩ := hD (x⁻¹ * φ x)
  have hc : Nat.Coprime r (p ^ j) := Nat.Coprime.pow_right _ ((Nat.coprime_primes hr hp).mpr hrp)
  have h3 : x⁻¹ * φ x = 1 := by
    have h4 := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h2) (orderOf_dvd_of_pow_eq_one hj)
    rw [hc.gcd_eq_one] at h4
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp h4)
  exact (inv_mul_eq_one.mp h3).symm

/-- An automorphism of prime order `r > p`, `p` odd, of a group of order at most `p ^ 2` is
trivial. -/
theorem small_aut {D : Type*} [Group D] [Finite D] {p r k : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hp2 : p ≠ 2) (hrp : p < r) (hk : k ≤ 2) (hD : Nat.card D = p ^ k) (φ : MulAut D)
    (hφ : φ ^ r = 1) : φ = 1 := by
  by_contra hne
  have ho : orderOf φ = r :=
    ((Nat.dvd_prime hr).mp (orderOf_dvd_of_pow_eq_one hφ)).resolve_left
      (fun h => hne (orderOf_eq_one_iff.mp h))
  have h1 := prime_dvd_of_aut hp hr hrp.ne' hk hD φ ho
  have h2 : p ^ 2 - 1 = (p + 1) * (p - 1) := by
    have := Nat.sq_sub_sq p 1
    simpa using this
  have hp3 := hp.two_le
  rw [h2] at h1
  rcases hr.dvd_mul.mp h1 with h | h
  · have h3 : r = p + 1 := le_antisymm (Nat.le_of_dvd (by omega) h) hrp
    have h4 := hp.odd_of_ne_two hp2
    have h5 := hr.odd_of_ne_two (by omega)
    rw [h3] at h5
    exact (Nat.not_odd_iff_even.mpr h4.add_one) h5
  · have := Nat.le_of_dvd (by omega) h
    omega

/-- Powers of a product in class two. -/
theorem class_two_pow {D : Type*} [Group D] {a b z : D} (hz : ∀ g, z * g = g * z)
    (h : b * a = a * b * z) (n : ℕ) : (a * b) ^ n = a ^ n * b ^ n * z ^ (n * (n - 1) / 2) := by
  have hz' : ∀ (k : ℕ) (g : D), z ^ k * g = g * z ^ k := fun k g =>
    (Commute.pow_left (show Commute z g from hz g) k)
  have h1 : ∀ n : ℕ, b ^ n * a = a * b ^ n * z ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc b ^ (n + 1) * a = b ^ n * (b * a) := by rw [pow_succ, mul_assoc]
        _ = (b ^ n * a) * b * z := by rw [h]; simp only [mul_assoc]
        _ = a * b ^ n * (z ^ n * b) * z := by rw [ih]; simp only [mul_assoc]
        _ = a * b ^ (n + 1) * z ^ (n + 1) := by rw [hz']; simp only [pow_succ, mul_assoc]
  induction n with
  | zero => simp
  | succ n ih =>
    have ht : (n + 1) * (n + 1 - 1) / 2 = n + n * (n - 1) / 2 := by
      rw [← Finset.sum_range_id_mul_two, ← Finset.sum_range_id_mul_two,
        Nat.mul_div_cancel _ two_pos, Nat.mul_div_cancel _ two_pos, Finset.sum_range_succ, add_comm]
    calc (a * b) ^ (n + 1) = a ^ n * b ^ n * (z ^ (n * (n - 1) / 2) * (a * b)) := by
          rw [pow_succ, ih]; simp only [mul_assoc]
      _ = a ^ n * (b ^ n * a) * b * z ^ (n * (n - 1) / 2) := by rw [hz']; simp only [mul_assoc]
      _ = a ^ n * a * b ^ n * (z ^ n * b) * z ^ (n * (n - 1) / 2) := by
          rw [h1]; simp only [mul_assoc]
      _ = _ := by rw [hz', ht, pow_add z, pow_succ a, pow_succ b]; simp only [mul_assoc]

/-- Elementary abelian subgroups have order at most `p ^ 2` if none has order `p ^ 3`. -/
theorem ea_card {D : Type*} [Group D] [Finite D] {p : ℕ} (hp : p.Prime)
    (hE : ∀ E : Subgroup D, (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) → (∀ a ∈ E, a ^ p = 1) →
      Nat.card E ≠ p ^ 3) (E : Subgroup D) (h1 : ∀ a ∈ E, ∀ b ∈ E, a * b = b * a)
    (h2 : ∀ a ∈ E, a ^ p = 1) : ∃ k ≤ 2, Nat.card E = p ^ k := by
  have : Fact p.Prime := ⟨hp⟩
  have hP : IsPGroup p E := fun a => ⟨1, by
    rw [pow_one]; exact Subtype.ext (h2 a a.2)⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hP
  refine ⟨k, ?_, hk⟩
  by_contra hlt
  obtain ⟨F, hF⟩ := Sylow.exists_subgroup_card_pow_prime (G := E) p (n := 3)
    (hk ▸ pow_dvd_pow p (by omega))
  refine hE (F.map E.subtype) ?_ ?_ ?_
  · rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩
    exact h1 _ a.2 _ b.2
  · rintro _ ⟨a, -, rfl⟩
    exact h2 _ a.2
  · rw [Subgroup.card_map_of_injective E.subtype_injective, hF]

/-- A nontrivial finite `p`-group has a proper subgroup that contains all `p`-th powers and all
commutators. -/
theorem exists_max {D : Type*} [Group D] [Finite D] [Nontrivial D] {p : ℕ} (hp : p.Prime)
    (hD : IsPGroup p D) : ∃ M : Subgroup D, M ≠ ⊤ ∧ (∀ x : D, x ^ p ∈ M) ∧
      ∀ a b : D, a * b * a⁻¹ * b⁻¹ ∈ M := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hD
  have hk0 : k ≠ 0 := by
    rintro rfl
    have := Finite.one_lt_card (α := D)
    rw [hk, pow_zero] at this
    omega
  obtain ⟨M, hM⟩ := Sylow.exists_subgroup_card_pow_prime (G := D) p (n := k - 1)
    (hk ▸ pow_dvd_pow p (by omega))
  have hi : M.index = p := by
    have h1 := M.index_mul_card
    rw [hM, hk] at h1
    have h2 : p ^ k = p * p ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
    rw [h2] at h1
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) h1
  have hn : M.Normal := by
    apply Subgroup.normal_of_index_eq_minFac_card
    rw [hi, hk, hp.pow_minFac hk0]
  refine ⟨M, ?_, ?_, ?_⟩
  · rintro rfl
    rw [Subgroup.index_top] at hi
    exact hp.one_lt.ne hi
  · intro x
    have := M.pow_index_mem x
    rwa [hi] at this
  · intro a b
    have hc : Nat.card (D ⧸ M) = p := hi
    have := isCyclic_of_prime_card hc
    rw [← QuotientGroup.eq_one_iff]
    have h1 := (IsCyclic.isMulCommutative (α := D ⧸ M)).is_comm.comm (a : D ⧸ M) (b : D ⧸ M)
    change (a : D ⧸ M) * b * (a : D ⧸ M)⁻¹ * (b : D ⧸ M)⁻¹ = 1
    rw [h1]
    group

/-- An automorphism of prime order `r > p` of a finite `p`-group, `p` odd, without elementary
abelian subgroups of order `p ^ 3` is trivial. -/
theorem aut_trivial {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hp2 : p ≠ 2) (hrp : p < r) :
    ∀ n : ℕ, ∀ (D : Type) [Group D] [Finite D], Nat.card D = n → IsPGroup p D →
      (∀ E : Subgroup D, (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) → (∀ a ∈ E, a ^ p = 1) →
        Nat.card E ≠ p ^ 3) → ∀ φ : MulAut D, φ ^ r = 1 → φ = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
  intro D _ _ hn hD hE φ hφ
  have : Fact p.Prime := ⟨hp⟩
  by_contra hne
  have hnt : Nontrivial D := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hne (MulEquiv.ext fun x => Subsingleton.elim _ _)
  have hstep : ∀ x, φ (x⁻¹ * φ x) = x⁻¹ * φ x → φ x = x := fun x h =>
    fix_of_step hp hr hrp.ne' hD φ hφ h
  -- proper invariant subgroups are fixed
  have hfix : ∀ K : Subgroup D, K ≠ ⊤ → (∀ x ∈ K, φ x ∈ K) → ∀ x ∈ K, φ x = x := by
    intro K hK hinv
    let g : K →* K := (φ.toMonoidHom.comp K.subtype).codRestrict K fun x => hinv x x.2
    have hg : ∀ x : K, ((g x : K) : D) = φ x := fun x => rfl
    have hinj : Function.Injective g := fun a b hab => Subtype.ext
      (φ.injective (by rw [← hg, ← hg, hab]))
    let ψ : MulAut K := MulEquiv.ofBijective g (Finite.injective_iff_bijective.mp hinj)
    have hψ : ∀ x : K, ((ψ x : K) : D) = φ x := fun x => rfl
    have hψk : ∀ (k : ℕ) (x : K), (((ψ ^ k) x : K) : D) = (φ ^ k) x := by
      intro k
      induction k with
      | zero => intro x; simp
      | succ k ihk =>
        intro x
        rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply, hψ, ihk]
    have hlt : Nat.card K < n := by
      rw [← hn]
      exact lt_of_le_of_ne (Subgroup.card_le_card_group K) fun h =>
        hK (Subgroup.eq_top_of_card_eq K h)
    have h1 := ih _ hlt K rfl (hD.to_subgroup K) (by
      intro E h1 h2 h3
      refine hE (E.map K.subtype) ?_ ?_ ?_
      · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        exact congrArg Subtype.val (h1 a ha b hb)
      · rintro _ ⟨a, ha, rfl⟩
        exact congrArg Subtype.val (h2 a ha)
      · rw [Subgroup.card_map_of_injective K.subtype_injective, h3]) ψ (by
      ext x
      rw [hψk, hφ]; rfl)
    intro x hx
    have h2 := hψ ⟨x, hx⟩
    rw [h1] at h2
    exact h2.symm
  -- the elements `x⁻¹ * φ x` generate
  have hgen : Subgroup.closure (Set.range fun x => x⁻¹ * φ x) = ⊤ := by
    by_contra hL
    refine hne (MulEquiv.ext fun x => hstep x ?_)
    refine hfix _ hL ?_ _ (Subgroup.subset_closure ⟨x, rfl⟩)
    intro y hy
    induction hy using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨x, rfl⟩ := hy
      exact Subgroup.subset_closure ⟨φ x, by simp⟩
    | one => rw [map_one]; exact Subgroup.one_mem _
    | mul a b _ _ ha hb => rw [map_mul]; exact Subgroup.mul_mem _ ha hb
    | inv a _ ha => rw [map_inv]; exact Subgroup.inv_mem _ ha
  -- proper normal invariant subgroups are central
  have hcen : ∀ K : Subgroup D, K ≠ ⊤ → (∀ x ∈ K, φ x ∈ K) → (∀ x ∈ K, ∀ g, g * x * g⁻¹ ∈ K) →
      ∀ x ∈ K, ∀ g, g * x = x * g := by
    intro K hK hinv hnor x hx
    have h1 : Subgroup.closure (Set.range fun x => x⁻¹ * φ x) ≤ Subgroup.centralizer {x} := by
      rw [Subgroup.closure_le]
      rintro _ ⟨g, rfl⟩
      have h2 := hfix K hK hinv _ (hnor x hx g)
      rw [map_mul, map_mul, map_inv, hfix K hK hinv x hx] at h2
      refine Subgroup.mem_centralizer_singleton_iff.mpr ?_
      have h3 : φ g * x = g * x * g⁻¹ * φ g := by rw [← h2]; group
      change g⁻¹ * φ g * x = x * (g⁻¹ * φ g)
      rw [mul_assoc, h3]; group
    intro g
    exact Subgroup.mem_centralizer_singleton_iff.mp (h1 (hgen ▸ Subgroup.mem_top g))
  -- the subgroup generated by powers and commutators
  let S : Set D := (Set.range fun x : D => x ^ p) ∪
    Set.range fun q : D × D => q.1 * q.2 * q.1⁻¹ * q.2⁻¹
  let N : Subgroup D := Subgroup.closure S
  have hNt : N ≠ ⊤ := by
    obtain ⟨M, hM, h1, h2⟩ := exists_max hp hD
    intro h
    apply hM
    rw [eq_top_iff, ← h, Subgroup.closure_le]
    rintro _ (⟨x, rfl⟩ | ⟨q, rfl⟩)
    · exact h1 x
    · exact h2 _ _
  have hNmap : ∀ f : D →* D, ∀ x ∈ N, f x ∈ N := by
    intro f y hy
    induction hy using Subgroup.closure_induction with
    | mem y hy =>
      apply Subgroup.subset_closure
      rcases hy with ⟨x, rfl⟩ | ⟨q, rfl⟩
      · exact Or.inl ⟨f x, by simp⟩
      · exact Or.inr ⟨(f q.1, f q.2), by simp⟩
    | one => rw [map_one]; exact Subgroup.one_mem _
    | mul a b _ _ ha hb => rw [map_mul]; exact Subgroup.mul_mem _ ha hb
    | inv a _ ha => rw [map_inv]; exact Subgroup.inv_mem _ ha
  have hNi : ∀ x ∈ N, φ x ∈ N := hNmap φ.toMonoidHom
  have hNn : ∀ x ∈ N, ∀ g, g * x * g⁻¹ ∈ N := fun x hx g =>
    hNmap (MulAut.conj g).toMonoidHom x hx
  have hNc := hcen N hNt hNi hNn
  have hpow : ∀ x : D, x ^ p ∈ N := fun x => Subgroup.subset_closure (Or.inl ⟨x, rfl⟩)
  have hcom : ∀ a b : D, a * b * a⁻¹ * b⁻¹ ∈ N := fun a b =>
    Subgroup.subset_closure (Or.inr ⟨(a, b), rfl⟩)
  have hdiv : p ∣ p * (p - 1) / 2 := by
    obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp2
    refine ⟨m, ?_⟩
    have : p - 1 = m * 2 := by omega
    rw [this, ← mul_assoc, Nat.mul_div_cancel _ two_pos]
  -- `p`-th power is multiplicative
  have hmul : ∀ a b : D, (a * b) ^ p = a ^ p * b ^ p := by
    intro a b
    let z := b⁻¹ * a⁻¹ * b⁻¹⁻¹ * a⁻¹⁻¹
    have hzN : z ∈ N := hcom b⁻¹ a⁻¹
    have hz : ∀ g, z * g = g * z := fun g => (hNc z hzN g).symm
    have h1 : b * a = a * b * z := by simp only [z]; group
    have hzp : z ^ p = 1 := by
      have h2 := class_two_pow (a := a) (b := b) hz h1
      have h3 : ∀ n : ℕ, b * a ^ n = a ^ n * b * z ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          have h5 : z ^ n * a = a * z ^ n := Commute.pow_left (show Commute z a from hz a) n
          calc b * a ^ (n + 1) = (b * a ^ n) * a := by rw [pow_succ, mul_assoc]
            _ = a ^ n * b * (z ^ n * a) := by rw [ihn]; simp only [mul_assoc]
            _ = a ^ n * (b * a) * z ^ n := by rw [h5]; simp only [mul_assoc]
            _ = a ^ n * a * b * (z * z ^ n) := by rw [h1]; simp only [mul_assoc]
            _ = _ := by rw [← pow_succ', ← pow_succ]
      have h4 := h3 p
      rw [hNc _ (hpow a) b] at h4
      exact (mul_eq_left.mp h4.symm)
    rw [class_two_pow hz h1 p]
    obtain ⟨m, hm⟩ := hdiv
    rw [hm, pow_mul, hzp, one_pow, mul_one]
  have hexp : ∀ x : D, x ^ p = 1 := by
    intro x
    have hx : x ∈ Subgroup.closure (Set.range fun x => x⁻¹ * φ x) := hgen ▸ Subgroup.mem_top x
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨x, rfl⟩ := hy
      change (x⁻¹ * φ x) ^ p = 1
      rw [hmul, ← map_pow, hfix N hNt hNi _ (hpow x), inv_pow, inv_mul_cancel]
    | one => exact one_pow _
    | mul a b _ _ ha hb => rw [hmul, ha, hb, one_mul]
    | inv a _ ha => rw [inv_pow, ha, inv_one]
  by_cases hab : ∀ a b : D, a * b = b * a
  · obtain ⟨k, hk, hc⟩ := ea_card hp hE ⊤ (fun a _ b _ => hab a b) fun a _ => hexp a
    rw [Subgroup.card_top] at hc
    exact hne (small_aut hp hr hp2 hrp hk hc φ hφ)
  push Not at hab
  obtain ⟨x, b, hxb⟩ := hab
  let Z := Subgroup.center D
  have hZm : ∀ z ∈ Z, ∀ g, g * z = z * g := fun z hz g => Subgroup.mem_center_iff.mp hz g
  have hxZ : x ∉ Z := fun h => hxb (hZm x h b).symm
  have hbig : ∀ T : Set D, (∀ a ∈ T, ∀ b ∈ T, a * b = b * a) →
      ∃ k ≤ 2, Nat.card (Subgroup.closure T) = p ^ k := by
    intro T hT
    refine ea_card hp hE _ ?_ fun a _ => hexp a
    intro a ha b hb
    have := Subgroup.isMulCommutative_closure hT
    exact congrArg Subtype.val (this.is_comm.comm (⟨a, ha⟩ : Subgroup.closure T) ⟨b, hb⟩)
  let E := Subgroup.closure ((Z : Set D) ∪ {x})
  have hZE : Z ≤ E := fun z hz => Subgroup.subset_closure (Or.inl hz)
  have hxE : x ∈ E := Subgroup.subset_closure (Or.inr rfl)
  obtain ⟨k, hk, hkE⟩ := hbig ((Z : Set D) ∪ {x}) (by
    rintro a (ha | rfl) b (hb | rfl)
    · exact hZm b hb a
    · exact (hZm a ha _).symm
    · exact hZm b hb _
    · rfl)
  have hkE' : Nat.card E = p ^ k := hkE
  have hZpos : 1 < Nat.card Z := by
    have := hD.center_nontrivial
    exact Finite.one_lt_card
  obtain ⟨j, hj⟩ := IsPGroup.iff_card.mp (hD.to_subgroup Z)
  have hj1 : j ≠ 0 := by rintro rfl; rw [hj] at hZpos; simp at hZpos
  have hjk : j < k := by
    have h1 : Nat.card Z < Nat.card E := by
      refine lt_of_le_of_ne (Subgroup.card_le_of_le hZE) fun h => hxZ ?_
      rw [Subgroup.eq_of_le_of_card_ge hZE h.ge]
      exact hxE
    rw [hj, hkE'] at h1
    exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp h1
  have hj' : j = 1 := by omega
  have hk' : k = 2 := by omega
  subst hj' hk'
  have hCE : Subgroup.centralizer {x} ≤ E := by
    intro w hw
    have hw' := Subgroup.mem_centralizer_singleton_iff.mp hw
    let E' := Subgroup.closure ((Z : Set D) ∪ {x, w})
    obtain ⟨m, hm, hmE⟩ := hbig ((Z : Set D) ∪ {x, w}) (by
      rintro a (ha | rfl | rfl) b (hb | rfl | rfl)
      · exact hZm b hb a
      · exact (hZm a ha _).symm
      · exact (hZm a ha _).symm
      · exact hZm b hb _
      · rfl
      · exact hw'.symm
      · exact hZm b hb _
      · exact hw'
      · rfl)
    have hEE : E ≤ E' := Subgroup.closure_mono (by
      rintro a (ha | rfl)
      · exact Or.inl ha
      · exact Or.inr (Or.inl rfl))
    have : E = E' := Subgroup.eq_of_le_of_card_ge hEE (by
      rw [hkE']
      exact hmE.le.trans (Nat.pow_le_pow_right hp.pos hm))
    rw [this]
    exact Subgroup.subset_closure (Or.inr (Or.inr rfl))
  have hNZ : N ≤ Z := fun z hz => Subgroup.mem_center_iff.mpr (hNc z hz)
  let f : D →* Z := MonoidHom.mk' (fun d => ⟨d * x * d⁻¹ * x⁻¹, hNZ (hcom d x)⟩) (by
    intro a b
    apply Subtype.ext
    change a * b * x * (a * b)⁻¹ * x⁻¹ = a * x * a⁻¹ * x⁻¹ * (b * x * b⁻¹ * x⁻¹)
    have h1 := hNc _ (hcom b x) (a * x * a⁻¹ * x⁻¹)
    have h2 := hNc _ (hcom b x) a
    rw [h1]
    calc a * b * x * (a * b)⁻¹ * x⁻¹ = (a * (b * x * b⁻¹ * x⁻¹)) * (x * a⁻¹ * x⁻¹) := by group
      _ = _ := by rw [h2]; group)
  have hker : f.ker ≤ E := by
    intro d hd
    apply hCE
    have h1 : d * x * d⁻¹ * x⁻¹ = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hd)
    exact Subgroup.mem_centralizer_singleton_iff.mpr (by
      have h2 := mul_inv_eq_one.mp h1
      exact mul_inv_eq_iff_eq_mul.mp h2)
  have hcD : Nat.card D ≤ p ^ 3 := by
    have h1 := f.ker.index_mul_card
    rw [Subgroup.index_ker] at h1
    have h2 : Nat.card f.range ≤ p := by
      have := Subgroup.card_le_card_group f.range
      rwa [hj, pow_one] at this
    have h3 : Nat.card f.ker ≤ p ^ 2 := hkE' ▸ Subgroup.card_le_of_le hker
    calc Nat.card D = Nat.card f.range * Nat.card f.ker := h1.symm
      _ ≤ p * p ^ 2 := Nat.mul_le_mul h2 h3
      _ = p ^ 3 := by ring
  have hZi : ∀ z ∈ Z, φ z ∈ Z := by
    intro z hz
    refine Subgroup.mem_center_iff.mpr fun g => ?_
    obtain ⟨g, rfl⟩ := φ.surjective g
    rw [← map_mul, ← map_mul, hZm z hz g]
  have hZt : Z ≠ ⊤ := fun h => hxZ (h ▸ Subgroup.mem_top x)
  have hmapZ : Z.map φ.toMonoidHom = Z := by
    refine Subgroup.eq_of_le_of_card_ge ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact hZi z hz
    · rw [Subgroup.card_map_of_injective φ.injective]
  let ψ : MulAut (D ⧸ Z) := QuotientGroup.congr Z Z φ hmapZ
  have hψ : ∀ d : D, ψ (d : D ⧸ Z) = ((φ d : D) : D ⧸ Z) := fun d => rfl
  have hψk : ∀ (k : ℕ) (d : D), (ψ ^ k) (d : D ⧸ Z) = (((φ ^ k) d : D) : D ⧸ Z) := by
    intro k
    induction k with
    | zero => intro d; simp
    | succ k ihk =>
      intro d
      rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply, ihk, hψ]
  obtain ⟨i, hi⟩ := IsPGroup.iff_card.mp (hD.to_quotient Z)
  have hi2 : i ≤ 2 := by
    have h1 := Z.index_mul_card
    change Nat.card (D ⧸ Z) * Nat.card Z = _ at h1
    rw [hi, hj, ← pow_add] at h1
    rw [← h1] at hcD
    have := (Nat.pow_le_pow_iff_right hp.one_lt).mp hcD
    omega
  have hψ1 : ψ = 1 := small_aut hp hr hp2 hrp hi2 hi ψ (by
    ext d
    induction d using QuotientGroup.induction_on with
    | H d => rw [hψk, hφ]; rfl)
  refine hne (MulEquiv.ext fun d => hstep d ?_)
  refine hfix Z hZt hZi _ ?_
  have h1 := hψ d
  rw [hψ1] at h1
  exact QuotientGroup.eq.mp h1

end Aut
end

section
open Subgroup Finset
open scoped commutatorElement
namespace Uq

/-- `E` is elementary abelian for the prime `p`. -/
def EA {G : Type*} [Group G] (p : ℕ) (E : Subgroup G) : Prop :=
  (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) ∧ ∀ a ∈ E, a ^ p = 1

/-- `M` is the only maximal subgroup that contains `K`. -/
def UM {G : Type*} [Group G] (K M : Subgroup G) : Prop :=
  IsCoatom M ∧ K ≤ M ∧ ∀ L : Subgroup G, IsCoatom L → K ≤ L → L = M

theorem frob {U : Type*} [CommGroup U] {p : ℕ} (hp : p.Prime) (s t : MulAut U)
    (hst : s * t = t * s) (hs : s ^ p = 1) (ht : t ^ p = 1)
    (h : ∀ i j : ℕ, ¬ (p ∣ i ∧ p ∣ j) → ∀ v, (s ^ i * t ^ j) v = v → v = 1) (v : U) :
    v ^ p = 1 := by
  have hN : ∀ a : MulAut U, a ^ p = 1 → (∀ v, a v = v → v = 1) →
      ∀ v : U, ∏ i ∈ range p, (a ^ i) v = 1 := by
    intro a ha hf v
    refine hf _ ?_
    rw [map_prod]
    have h1 := Finset.prod_range_succ (fun i => (a ^ i) v) p
    rw [Finset.prod_range_succ', ha, pow_zero] at h1
    refine (Finset.prod_congr rfl fun i _ => ?_).trans (mul_right_cancel h1)
    rw [pow_succ', MulAut.mul_apply]
  have hc : ∀ i, Commute s (t ^ i) := fun i => Commute.pow_right hst i
  have h1 : ∏ i ∈ range p, ∏ k ∈ range p, ((s * t ^ i) ^ k) v = 1 :=
    Finset.prod_eq_one fun i _ => hN _ (by
      rw [(hc i).mul_pow, hs, ← pow_mul, mul_comm i p, pow_mul, ht, one_pow, one_mul])
      (fun v hv => h 1 i (fun h => hp.one_lt.ne' (Nat.dvd_one.1 h.1)) v (by rwa [pow_one])) v
  rw [Finset.prod_comm, Finset.prod_eq_single_of_mem 0 (mem_range.2 hp.pos)] at h1
  · simpa using h1
  · intro k hk hk0
    have h2 := hN (t ^ k) (by rw [← pow_mul, mul_comm, pow_mul, ht, one_pow])
      (fun v hv => h 0 k (fun h => absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) h.2)
        (not_le.2 (mem_range.1 hk))) v (by rwa [pow_zero, one_mul])) v
    rw [← map_one (s ^ k), ← h2, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [(hc i).mul_pow, MulAut.mul_apply, ← pow_mul, ← pow_mul, mul_comm i k]

theorem lift {G : Type*} [Group G] [Finite G] {q : ℕ} (hq : q.Prime) {g k : G} (hg : g ^ q = 1)
    {J : Subgroup G} (hJ : ¬ q ∣ Nat.card J) (hgJ : g ∈ normalizer (J : Set G))
    (hk : k⁻¹ * (g * k * g⁻¹) ∈ J) : ∃ h ∈ J, g * (k * h) = (k * h) * g := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have hiff : ∀ m : G, k⁻¹ * m ∈ J ↔ k⁻¹ * ((MulAut.conj g).toEquiv m) ∈ J := by
    intro m
    have h1 : k⁻¹ * ((MulAut.conj g).toEquiv m) =
        (k⁻¹ * (g * k * g⁻¹)) * (g * (k⁻¹ * m) * g⁻¹) := by
      change k⁻¹ * (g * m * g⁻¹) = _
      group
    rw [h1, J.mul_mem_cancel_left hk]
    exact Subgroup.mem_normalizer_iff.1 hgJ _
  let e : {m : G // k⁻¹ * m ∈ J} ≃ J :=
    { toFun := fun m => ⟨k⁻¹ * m.1, m.2⟩
      invFun := fun j => ⟨k * j.1, by simp⟩
      left_inv := fun m => Subtype.ext (by simp)
      right_inv := fun j => Subtype.ext (by simp) }
  let _ : Fintype {m : G // k⁻¹ * m ∈ J} := Fintype.ofFinite _
  let σ : Equiv.Perm {m : G // k⁻¹ * m ∈ J} :=
    { toFun := fun m => ⟨g * m.1 * g⁻¹, (hiff m.1).1 m.2⟩
      invFun := fun m => ⟨g⁻¹ * m.1 * g, (hiff _).2 (by
        change k⁻¹ * (g * (g⁻¹ * m.1 * g) * g⁻¹) ∈ J
        have : g * (g⁻¹ * m.1 * g) * g⁻¹ = m.1 := by group
        rw [this]; exact m.2)⟩
      left_inv := fun m => Subtype.ext (by simp [mul_assoc])
      right_inv := fun m => Subtype.ext (by simp [mul_assoc]) }
  have hpow : ∀ n : ℕ, ∀ m, ((σ ^ n) m).1 = g ^ n * m.1 * (g ^ n)⁻¹ := by
    intro n
    induction n with
    | zero => intro m; simp
    | succ n ih =>
      intro m
      rw [pow_succ', Equiv.Perm.mul_apply]
      change g * ((σ ^ n) m).1 * g⁻¹ = _
      rw [ih m, pow_succ' g n]
      group
  obtain ⟨m, hm⟩ := Equiv.Perm.exists_fixed_point_of_prime (p := q) (n := 1)
    (by rw [← Nat.card_eq_fintype_card, Nat.card_congr e]; exact hJ) (σ := σ)
    (Equiv.ext fun m => Subtype.ext (by rw [hpow, pow_one, hg]; simp))
  refine ⟨k⁻¹ * m.1, m.2, ?_⟩
  have h1 : g * m.1 * g⁻¹ = m.1 := congrArg Subtype.val hm
  rw [mul_inv_cancel_left]
  exact mul_inv_eq_iff_eq_mul.1 h1

/-- Coprime generation: a `q'`-group with an action of two commuting elements of order `q` is
generated by the fixed points of the nontrivial products. -/
theorem gen {G : Type*} [Group G] [Finite G] {q : ℕ} (hq : q.Prime) {H : Subgroup G} {x y : G}
    (hxy : x * y = y * x) (hx : x ^ q = 1) (hy : y ^ q = 1)
    (hxH : x ∈ normalizer (H : Set G)) (hyH : y ∈ normalizer (H : Set G)) :
    ∀ n : ℕ, ∀ K : Subgroup G, Nat.card K = n → Group.IsSolvable K → ¬ q ∣ Nat.card K →
    x ∈ normalizer (K : Set G) → y ∈ normalizer (K : Set G) →
    (∀ i j : ℕ, ¬ (q ∣ i ∧ q ∣ j) → ∀ k ∈ K, (x ^ i * y ^ j) * k = k * (x ^ i * y ^ j) → k ∈ H) →
    K ≤ H := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
  intro K hn hsol hqK hxK hyK h
  by_cases hbot : K = ⊥
  · rw [hbot]; exact bot_le
  have hnt : Nontrivial K := (Subgroup.nontrivial_iff_ne_bot K).2 hbot
  let D : Subgroup G := ⁅K, K⁆
  have hDK : D ≤ K := Subgroup.commutator_le_self K
  have hDmap : (commutator K).map K.subtype = D := by
    rw [commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  have hDlt : Nat.card D < Nat.card K := by
    refine lt_of_le_of_ne (Subgroup.card_le_of_le hDK) fun he => ?_
    have h1 := Subgroup.eq_of_le_of_card_ge hDK he.ge
    have h2 : commutator K = ⊤ := by
      apply Subgroup.map_injective K.subtype_injective
      rw [hDmap, h1, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    exact (Group.IsSolvable.commutator_lt_top_of_nontrivial K).ne h2
  have hnD : normalizer (K : Set G) ≤ normalizer (D : Set G) := by
    intro g hg
    have h1 : ∀ g ∈ normalizer (K : Set G), ∀ d ∈ D, g * d * g⁻¹ ∈ D := by
      intro g hg d hd
      have h2 : K.map (MulAut.conj g).toMonoidHom = K := by
        ext z
        constructor
        · rintro ⟨w, hw, rfl⟩
          exact (Subgroup.mem_normalizer_iff.1 hg w).1 hw
        · intro hz
          refine ⟨g⁻¹ * z * g, (Subgroup.mem_normalizer_iff.1 hg _).2 (by
            have : g * (g⁻¹ * z * g) * g⁻¹ = z := by group
            rw [this]; exact hz), ?_⟩
          change g * (g⁻¹ * z * g) * g⁻¹ = z
          group
      have h3 : D.map (MulAut.conj g).toMonoidHom = D := by
        change (⁅K, K⁆ : Subgroup G).map _ = _
        rw [Subgroup.map_commutator, h2]
      have h4 := Subgroup.mem_map_of_mem (MulAut.conj g).toMonoidHom hd
      rw [h3] at h4
      exact h4
    refine Subgroup.mem_normalizer_iff.2 fun d => ⟨h1 g hg d, fun hd => ?_⟩
    have := h1 g⁻¹ (inv_mem hg) _ hd
    have h5 : g⁻¹ * (g * d * g⁻¹) * g⁻¹⁻¹ = d := by group
    rwa [h5] at this
  have hDH : D ≤ H := ih _ (hn ▸ hDlt) D rfl
    (Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hDK))
    (fun hd => hqK (hd.trans (Subgroup.card_dvd_of_le hDK))) (hnD hxK) (hnD hyK)
    fun i j hij k hk hc => h i j hij k (hDK hk) hc
  let J : Subgroup K := H.subgroupOf K
  have hJc : commutator K ≤ J := fun z hz =>
    Subgroup.mem_subgroupOf.2 (hDH (hDmap ▸ Subgroup.mem_map_of_mem K.subtype hz))
  have hJn : J.Normal := Subgroup.Normal.of_commutator_le (G := K) (H := J) hJc
  let _ : CommGroup (K ⧸ J) :=
    { (inferInstance : Group (K ⧸ J)) with
      mul_comm := by
        intro a b
        induction a using QuotientGroup.induction_on with | H a => ?_
        induction b using QuotientGroup.induction_on with | H b => ?_
        change ((a * b : K) : K ⧸ J) = ((b * a : K) : K ⧸ J)
        rw [QuotientGroup.eq]
        refine hJc ?_
        have h1 : (a * b)⁻¹ * (b * a) = ⁅b⁻¹, a⁻¹⁆ := by rw [commutatorElement_def]; group
        rw [h1]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _) }
  let N : Subgroup G := normalizer (K : Set G) ⊓ normalizer (H : Set G)
  let c : N →* MulAut K := K.normalizerMonoidHom.comp (Subgroup.inclusion inf_le_left)
  have hc : ∀ (g : N) (k : K), ((c g k : K) : G) = g * k * (g : G)⁻¹ := fun g k => rfl
  have hcJ : ∀ g : N, ∀ k, k ∈ J ↔ c g k ∈ J := by
    intro g k
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, hc]
    exact Subgroup.mem_normalizer_iff.1 g.2.2 _
  have he : ∀ g : N, J.map (c g).toMonoidHom = J := by
    intro g
    ext z
    rw [Subgroup.mem_map_equiv, hcJ g]
    simp
  let θ : N →* MulAut (K ⧸ J) := MonoidHom.mk' (fun g => QuotientGroup.congr J J (c g) (he g)) (by
    intro a b
    ext z
    induction z using QuotientGroup.induction_on with | H z => ?_
    change ((c (a * b) z : K) : K ⧸ J) = ((c a (c b z) : K) : K ⧸ J)
    rw [map_mul]; rfl)
  have hθ : ∀ (g : N) (k : K), θ g (k : K ⧸ J) = ((c g k : K) : K ⧸ J) := fun g k => rfl
  let X : N := ⟨x, hxK, hxH⟩
  let Y : N := ⟨y, hyK, hyH⟩
  have hXY : X * Y = Y * X := Subtype.ext hxy
  have hX : X ^ q = 1 := Subtype.ext hx
  have hY : Y ^ q = 1 := Subtype.ext hy
  have hqJ : ¬ q ∣ Nat.card (H ⊓ K : Subgroup G) := fun hd =>
    hqK (hd.trans (Subgroup.card_dvd_of_le inf_le_right))
  have hfix : ∀ i j : ℕ, ¬ (q ∣ i ∧ q ∣ j) → ∀ v, ((θ X) ^ i * (θ Y) ^ j) v = v → v = 1 := by
    intro i j hij v hv
    induction v using QuotientGroup.induction_on with | H k => ?_
    rw [← map_pow, ← map_pow, ← map_mul, hθ, eq_comm, QuotientGroup.eq,
      Subgroup.mem_subgroupOf] at hv
    set g : N := X ^ i * Y ^ j with hgdef
    have hgG : (g : G) = x ^ i * y ^ j := rfl
    have hgq : (g : G) ^ q = 1 := by
      have : g ^ q = 1 := by
        rw [hgdef, (((show Commute X Y from hXY).pow_left i).pow_right j).mul_pow, ← pow_mul,
          ← pow_mul, mul_comm i, mul_comm j, pow_mul, pow_mul, hX, hY, one_pow, one_pow, one_mul]
      exact congrArg Subtype.val this
    have hv2 : (k : G)⁻¹ * (g * k * (g : G)⁻¹) ∈ H ⊓ K := ⟨hv, K.mul_mem (K.inv_mem k.2)
      ((Subgroup.mem_normalizer_iff.1 g.2.1 _).1 k.2)⟩
    have hgn : (g : G) ∈ normalizer ((H ⊓ K : Subgroup G) : Set G) :=
      Subgroup.mem_normalizer_iff.2 fun z =>
        and_congr (Subgroup.mem_normalizer_iff.1 g.2.2 z) (Subgroup.mem_normalizer_iff.1 g.2.1 z)
    obtain ⟨u, hu, hcu⟩ := lift hq hgq hqJ hgn hv2
    have h1 := h i j hij (k * u) (K.mul_mem k.2 hu.2) hcu
    refine (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2 ?_)
    exact (H.mul_mem_cancel_right hu.1).1 h1
  intro k hk
  have h1 := frob hq (θ X) (θ Y) (by rw [← map_mul, hXY, map_mul]) (by rw [← map_pow, hX, map_one])
    (by rw [← map_pow, hY, map_one]) hfix ((⟨k, hk⟩ : K) : K ⧸ J)
  have h2 : (⟨k, hk⟩ : K) ^ q ∈ J := (QuotientGroup.eq_one_iff _).1 h1
  have h3 : k ^ q ∈ H := h2
  have hco : (orderOf k).Coprime q := by
    refine ((Nat.Prime.coprime_iff_not_dvd hq).2 fun hd => hqK (hd.trans ?_)).symm
    have := orderOf_dvd_natCard (⟨k, hk⟩ : K)
    rwa [← Subgroup.orderOf_coe] at this
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hco.symm
  rw [← hm]
  exact H.pow_mem h3 m

/-- `V⟨x⟩` for `x` that commutes with `V`. -/
def adj {G : Type*} [Group G] (V : Subgroup G) (x : G) (h : ∀ v ∈ V, v * x = x * v) :
    Subgroup G where
  carrier := {g | ∃ v ∈ V, ∃ i : ℤ, g = v * x ^ i}
  one_mem' := ⟨1, V.one_mem, 0, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨v, hv, i, rfl⟩ ⟨w, hw, j, rfl⟩
    refine ⟨v * w, V.mul_mem hv hw, i + j, ?_⟩
    have := ((show Commute w x from h w hw).zpow_right i).eq
    rw [zpow_add, mul_assoc v w, ← mul_assoc w, this]
    simp only [mul_assoc]
  inv_mem' := by
    rintro _ ⟨v, hv, i, rfl⟩
    refine ⟨v⁻¹, V.inv_mem hv, -i, ?_⟩
    have := ((show Commute v⁻¹ x from h _ (V.inv_mem hv)).zpow_right (-i)).eq
    rw [mul_inv_rev, this, zpow_neg]

theorem adj_le {G : Type*} [Group G] {V : Subgroup G} {x : G} (h : ∀ v ∈ V, v * x = x * v) :
    V ≤ adj V x h := fun v hv => ⟨v, hv, 0, by simp⟩

theorem mem_adj {G : Type*} [Group G] {V : Subgroup G} {x : G} (h : ∀ v ∈ V, v * x = x * v) :
    x ∈ adj V x h := ⟨1, V.one_mem, 1, by simp⟩

theorem adj_comm {G : Type*} [Group G] {V : Subgroup G} {x : G} (h : ∀ v ∈ V, v * x = x * v)
    (hV : ∀ a ∈ V, ∀ b ∈ V, a * b = b * a) :
    ∀ a ∈ adj V x h, ∀ b ∈ adj V x h, a * b = b * a := by
  rintro _ ⟨v, hv, i, rfl⟩ _ ⟨w, hw, j, rfl⟩
  have h1 : Commute v w := hV v hv w hw
  have h2 : Commute v (x ^ j) := (show Commute v x from h v hv).zpow_right j
  have h3 : Commute (x ^ i) w := ((show Commute w x from h w hw).zpow_right i).symm
  have h4 : Commute (x ^ i) (x ^ j) := (Commute.refl x).zpow_zpow i j
  exact ((h1.mul_right h2).mul_left (h3.mul_right h4)).eq

theorem adj_ea {G : Type*} [Group G] {p : ℕ} {V : Subgroup G} {x : G}
    (h : ∀ v ∈ V, v * x = x * v) (hV : EA p V) (hx : x ^ p = 1) : EA p (adj V x h) := by
  refine ⟨adj_comm h hV.1, ?_⟩
  rintro _ ⟨v, hv, i, rfl⟩
  have h2 : Commute v (x ^ i) := (show Commute v x from h v hv).zpow_right i
  rw [h2.mul_pow, hV.2 v hv, one_mul, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
    hx, one_zpow]

theorem adj_card {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) {V : Subgroup G} {x : G}
    (h : ∀ v ∈ V, v * x = x * v) (hx : x ^ p = 1) : Nat.card (adj V x h) ≤ Nat.card V * p := by
  have h1 : Nat.card (zpowers x) ≤ p := by
    rw [Nat.card_zpowers]; exact Nat.le_of_dvd hp.pos (orderOf_dvd_of_pow_eq_one hx)
  refine le_trans ?_ (Nat.mul_le_mul_left _ h1)
  rw [← Nat.card_prod]
  refine Nat.card_le_card_of_surjective (fun z : V × zpowers x =>
    (⟨z.1 * z.2, by
      obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 z.2.2
      exact ⟨z.1, z.1.2, i, by rw [hi]⟩⟩ : adj V x h)) ?_
  rintro ⟨_, v, hv, i, rfl⟩
  exact ⟨(⟨v, hv⟩, ⟨x ^ i, zpow_mem (mem_zpowers x) i⟩), rfl⟩

theorem ea_pow {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) {E : Subgroup G}
    (hE : EA p E) : ∃ k, Nat.card E = p ^ k := by
  have : Fact p.Prime := ⟨hp⟩
  exact IsPGroup.iff_card.1 (fun a => ⟨1, by rw [pow_one]; exact Subtype.ext (hE.2 a a.2)⟩)

theorem lt_mul {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) {V W : Subgroup G}
    (hW : EA p W) (h : V < W) : Nat.card V * p ≤ Nat.card W := by
  obtain ⟨k, hk⟩ := ea_pow hp hW
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1 (hk ▸ Subgroup.card_dvd_of_le h.le)
  have h1 : Nat.card V < Nat.card W := lt_of_le_of_ne (Subgroup.card_le_of_le h.le) fun he =>
    h.ne (Subgroup.eq_of_le_of_card_ge h.le he.ge)
  rw [hk, hj] at h1 ⊢
  rw [← pow_succ]
  exact Nat.pow_le_pow_right hp.pos ((Nat.pow_lt_pow_iff_right hp.one_lt).1 h1)

/-- Two elements of `B` that are independent modulo `Z`. -/
theorem pick {G : Type*} [Group G] [Finite G] {q : ℕ} (hq : q.Prime) {B Z : Subgroup G}
    (hB : EA q B) (hZ : Z ≤ B) (hc : Nat.card Z * q ^ 2 ≤ Nat.card B) :
    ∃ x ∈ B, ∃ y ∈ B, ∀ i j : ℕ, x ^ i * y ^ j ∈ Z → q ∣ i ∧ q ∣ j := by
  have hpos : 0 < Nat.card Z := Nat.card_pos
  have h2 := hq.two_le
  have key : ∀ (T : Subgroup G) (u : G), u ^ q = 1 → u ∉ T → ∀ j : ℕ, u ^ j ∈ T → q ∣ j := by
    intro T u hu huT j hj
    by_contra hd
    have hco : (orderOf u).Coprime j :=
      Nat.Coprime.coprime_dvd_left (orderOf_dvd_of_pow_eq_one hu)
        ((Nat.Prime.coprime_iff_not_dvd hq).2 hd)
    obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hco.symm
    exact huT (hm ▸ T.pow_mem hj m)
  obtain ⟨x, hxB, hxZ⟩ : ∃ x ∈ B, x ∉ Z := by
    by_contra h
    push Not at h
    have h3 := Subgroup.card_le_of_le (show B ≤ Z from h)
    have h4 : Nat.card Z * 1 < Nat.card Z * q ^ 2 :=
      Nat.mul_lt_mul_of_pos_left (Nat.one_lt_pow two_ne_zero hq.one_lt) hpos
    omega
  have hcx : ∀ v ∈ Z, v * x = x * v := fun v hv => hB.1 v (hZ hv) x hxB
  have hlt := adj_card hq hcx (hB.2 x hxB)
  obtain ⟨y, hyB, hyZ⟩ : ∃ y ∈ B, y ∉ adj Z x hcx := by
    by_contra h
    push Not at h
    have h3 := Subgroup.card_le_of_le (show B ≤ adj Z x hcx from h)
    have h4 : 0 < Nat.card Z * q := Nat.mul_pos hpos hq.pos
    nlinarith
  refine ⟨x, hxB, y, hyB, fun i j hij => ?_⟩
  have h5 : y ^ j ∈ adj Z x hcx := by
    have h6 := (adj Z x hcx).mul_mem (inv_mem (pow_mem (mem_adj hcx) i)) (adj_le hcx hij)
    rwa [inv_mul_cancel_left] at h6
  have hj := key _ y (hB.2 y hyB) hyZ j h5
  refine ⟨key Z x (hB.2 x hxB) hxZ i ?_, hj⟩
  obtain ⟨m, rfl⟩ := hj
  rwa [pow_mul, hB.2 y hyB, one_pow, mul_one] at hij

end Uq
end

section
open Subgroup
namespace Uq

/-- A nontrivial normal section of a `p`-group has a nontrivial central element. -/
theorem cmod {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G)
    (A C : Subgroup G) (hA : A.Normal) (hC : C.Normal) (h : A < C) :
    ∃ c ∈ C, c ∉ A ∧ ∀ g, g * c * g⁻¹ * c⁻¹ ∈ A := by
  have : Fact p.Prime := ⟨hp⟩
  let π := QuotientGroup.mk' A
  let D : Subgroup (G ⧸ A) := C.map π
  have hD : D.Normal := hC.map π (QuotientGroup.mk'_surjective A)
  obtain ⟨u, huC, huA⟩ := Set.exists_of_ssubset h
  have hDp : IsPGroup p D := (hG.to_quotient A).to_subgroup D
  have hnt : Nontrivial D := by
    refine ⟨⟨⟨π u, Subgroup.mem_map_of_mem π huC⟩, 1, fun he => huA ?_⟩⟩
    exact (QuotientGroup.eq_one_iff u).1 (congrArg Subtype.val he)
  let _ : MulAction (G ⧸ A) D := MulAction.compHom D (MulAut.conjNormal (H := D))
  have hact : ∀ (g : G ⧸ A) (d : D), ((g • d : D) : G ⧸ A) = g * d * g⁻¹ := fun g d => rfl
  have hdvd : p ∣ Nat.card D := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hDp
    have h1 := Finite.one_lt_card (α := D)
    rw [hk] at h1 ⊢
    refine dvd_pow_self p ?_
    rintro rfl
    simp at h1
  obtain ⟨d, hd, hne⟩ := (hG.to_quotient A).exists_fixed_point_of_prime_dvd_card_of_fixed_point D
    hdvd (a := 1) (fun g => Subtype.ext (by rw [hact]; simp))
  obtain ⟨c, hc, hcd⟩ := d.2
  refine ⟨c, hc, fun hcA => hne (Subtype.ext ?_), fun g => ?_⟩
  · rw [← hcd]; exact ((QuotientGroup.eq_one_iff c).2 hcA).symm
  · have h1 := congrArg Subtype.val (hd (π g))
    rw [hact, ← hcd] at h1
    refine (QuotientGroup.eq_one_iff _).1 ?_
    change π g * π c * (π g)⁻¹ * (π c)⁻¹ = 1
    rw [h1, mul_inv_cancel]

theorem class_two_pow {D : Type*} [Group D] {a b z : D} (hz : ∀ g, z * g = g * z)
    (h : b * a = a * b * z) (n : ℕ) : (a * b) ^ n = a ^ n * b ^ n * z ^ (n * (n - 1) / 2) := by
  have hz' : ∀ (k : ℕ) (g : D), z ^ k * g = g * z ^ k := fun k g =>
    (Commute.pow_left (show Commute z g from hz g) k)
  have h1 : ∀ n : ℕ, b ^ n * a = a * b ^ n * z ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc b ^ (n + 1) * a = b ^ n * (b * a) := by rw [pow_succ, mul_assoc]
        _ = (b ^ n * a) * b * z := by rw [h]; simp only [mul_assoc]
        _ = a * b ^ n * (z ^ n * b) * z := by rw [ih]; simp only [mul_assoc]
        _ = a * b ^ (n + 1) * z ^ (n + 1) := by
          rw [hz' n b, pow_succ b, pow_succ z]; simp only [mul_assoc]
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : (n + 1) * (n + 1 - 1) / 2 = n * (n - 1) / 2 + n := by
      rw [← Finset.sum_range_id_mul_two, ← Finset.sum_range_id_mul_two,
        Nat.mul_div_cancel _ two_pos, Nat.mul_div_cancel _ two_pos, Finset.sum_range_succ]
    calc (a * b) ^ (n + 1) = a ^ n * b ^ n * (z ^ (n * (n - 1) / 2) * a) * b := by
          rw [pow_succ, ih]; simp only [mul_assoc]
      _ = a ^ n * (b ^ n * a) * (z ^ (n * (n - 1) / 2) * b) := by
          rw [hz' _ a]; simp only [mul_assoc]
      _ = a ^ (n + 1) * b ^ n * (z ^ n * b) * z ^ (n * (n - 1) / 2) := by
          rw [h1, hz' _ b, pow_succ a]; simp only [mul_assoc]
      _ = _ := by
          rw [hz' n b, h2, pow_succ b, pow_add z]; simp only [mul_assoc]
          rw [hz' n (z ^ (n * (n - 1) / 2))]

theorem mul_pow_odd {G : Type*} [Group G] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {s t w : G}
    (hs : s ^ p = 1) (ht : t ^ p = 1) (hw : w ^ p = 1) (h1 : w * s = s * w) (h2 : w * t = t * w)
    (h : s * t = t * s * w) : (t * s) ^ p = 1 := by
  let D := centralizer ({w} : Set G)
  let S : D := ⟨s, Subgroup.mem_centralizer_singleton_iff.2 h1.symm⟩
  let T : D := ⟨t, Subgroup.mem_centralizer_singleton_iff.2 h2.symm⟩
  let W : D := ⟨w, Subgroup.mem_centralizer_singleton_iff.2 rfl⟩
  have h3 := class_two_pow (a := T) (b := S) (z := W)
    (fun g => Subtype.ext (Subgroup.mem_centralizer_singleton_iff.1 g.2).symm) (Subtype.ext h) p
  have h4 := congrArg Subtype.val h3
  change (t * s) ^ p = t ^ p * s ^ p * w ^ (p * (p - 1) / 2) at h4
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp2
  have h5 : p * (p - 1) / 2 = p * m := by
    rw [show p - 1 = 2 * m by omega, mul_left_comm, Nat.mul_div_cancel_left _ two_pos]
  rw [h4, hs, ht, h5, pow_mul, hw]; simp

theorem grow {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hG : IsPGroup p G) (V : Subgroup G) (hVn : V.Normal) (hV : EA p V) {x₀ : G} (h0 : x₀ ∉ V)
    (h1 : x₀ ^ p = 1) (h2 : ∀ v ∈ V, v * x₀ = x₀ * v) :
    ∃ x, x ∉ V ∧ x ^ p = 1 ∧ (∀ v ∈ V, v * x = x * v) ∧ ∀ g, g * x * g⁻¹ * x⁻¹ ∈ V := by
  have : Fact p.Prime := ⟨hp⟩
  have key : ∀ n : ℕ, ∀ N : Subgroup G, Nat.card G - Nat.card N = n → V ≤ N →
      (∃ x ∈ N, x ∉ V ∧ x ^ p = 1 ∧ (∀ v ∈ V, v * x = x * v) ∧ ∀ g ∈ N, g * x * g⁻¹ * x⁻¹ ∈ V) →
      ∃ x, x ∉ V ∧ x ^ p = 1 ∧ (∀ v ∈ V, v * x = x * v) ∧ ∀ g, g * x * g⁻¹ * x⁻¹ ∈ V := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
    intro N hn hVN hx
    by_cases hNt : N = ⊤
    · subst hNt
      obtain ⟨x, -, hx1, hx2, hx3, hx4⟩ := hx
      exact ⟨x, hx1, hx2, hx3, fun g => hx4 g (Subgroup.mem_top g)⟩
    have hnil : Group.IsNilpotent G := hG.isNilpotent
    have hlt : N < normalizer (N : Set G) :=
      Group.normalizerCondition_of_isNilpotent N (lt_top_iff_ne_top.2 hNt)
    let T : Subgroup G :=
      { carrier := {t | t ∈ N ∧ t ^ p = 1 ∧ (∀ v ∈ V, v * t = t * v) ∧
          ∀ g ∈ N, g * t * g⁻¹ * t⁻¹ ∈ V}
        one_mem' := ⟨N.one_mem, one_pow _, fun v _ => by simp, fun g _ => by simp⟩
        mul_mem' := by
          rintro t s ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩
          refine ⟨N.mul_mem a1 b1, ?_, fun v hv => ?_, fun g hg => ?_⟩
          · have hw := a4 s b1
            refine mul_pow_odd hp hp2 b2 a2 (hV.2 _ hw) (b3 _ hw) (a3 _ hw) ?_
            rw [mul_assoc t s, ← b3 _ hw, ← mul_assoc, ← a3 _ hw]
            group
          · rw [← mul_assoc, a3 v hv, mul_assoc, b3 v hv, mul_assoc]
          · have h3 : g * (t * s) * g⁻¹ * (t * s)⁻¹ =
                (g * t * g⁻¹ * t⁻¹) * (t * (g * s * g⁻¹ * s⁻¹) * t⁻¹) := by group
            rw [h3]
            exact V.mul_mem (a4 g hg) (hVn.conj_mem _ (b4 g hg) t)
        inv_mem' := by
          rintro t ⟨a1, a2, a3, a4⟩
          refine ⟨N.inv_mem a1, by rw [inv_pow, a2, inv_one], fun v hv => ?_, fun g hg => ?_⟩
          · exact ((show Commute v t from a3 v hv).inv_right).eq
          · have h3 : g * t⁻¹ * g⁻¹ * t⁻¹⁻¹ = t⁻¹ * (g * t * g⁻¹ * t⁻¹)⁻¹ * t⁻¹⁻¹ := by group
            rw [h3]
            exact hVn.conj_mem _ (V.inv_mem (a4 g hg)) _ }
    have hVT : V ≤ T := fun v hv => ⟨hVN hv, hV.2 v hv, fun w hw => hV.1 w hw v hv, fun g _ =>
      V.mul_mem (hVn.conj_mem v hv g) (V.inv_mem hv)⟩
    obtain ⟨x, hxN, hx1, hx2, hx3, hx4⟩ := hx
    have hTN : T ≤ normalizer (N : Set G) := fun t ht => hlt.le ht.1
    let N1 := normalizer (N : Set G)
    have hTn : (T.subgroupOf N1).Normal := by
      refine ⟨fun t ht n => ?_⟩
      obtain ⟨a1, a2, a3, a4⟩ := Subgroup.mem_subgroupOf.1 ht
      refine Subgroup.mem_subgroupOf.2 ?_
      change (n : G) * t * (n : G)⁻¹ ∈ T
      have hninv : ∀ g ∈ N, (n : G)⁻¹ * g * n ∈ N := fun g hg => by
        have := (Subgroup.mem_normalizer_iff.1 (inv_mem n.2) g).1 hg
        rwa [inv_inv] at this
      refine ⟨(Subgroup.mem_normalizer_iff.1 n.2 _).1 a1, by rw [conj_pow, a2]; simp,
        fun v hv => ?_, fun g hg => ?_⟩
      · have h3 := a3 _ (hVn.conj_mem v hv (n : G)⁻¹)
        rw [inv_inv] at h3
        calc v * ((n : G) * t * (n : G)⁻¹) = n * (((n : G)⁻¹ * v * n) * t) * (n : G)⁻¹ := by group
          _ = n * (t * ((n : G)⁻¹ * v * n)) * (n : G)⁻¹ := by rw [h3]
          _ = _ := by group
      · have h3 := hVn.conj_mem _ (a4 _ (hninv g hg)) n
        have h4 : (n : G) * ((n : G)⁻¹ * g * n * t * ((n : G)⁻¹ * g * n)⁻¹ * (t : G)⁻¹) * (n : G)⁻¹ =
          g * (n * t * (n : G)⁻¹) * g⁻¹ * (n * t * (n : G)⁻¹)⁻¹ := by group
        rwa [h4] at h3
    have hVn1 : (V.subgroupOf N1).Normal := inferInstance
    obtain ⟨c, hcT, hcV, hc⟩ := cmod hp (hG.to_subgroup N1) (V.subgroupOf N1) (T.subgroupOf N1)
      hVn1 hTn (lt_of_le_of_ne (fun v hv => hVT hv) fun he => hx1 (by
        have h3 : (⟨x, hlt.le hxN⟩ : N1) ∈ T.subgroupOf N1 :=
          Subgroup.mem_subgroupOf.2 ⟨hxN, hx2, hx3, hx4⟩
        rw [← he] at h3
        exact h3))
    obtain ⟨a1, a2, a3, a4⟩ := Subgroup.mem_subgroupOf.1 hcT
    have hcard : Nat.card N < Nat.card N1 := lt_of_le_of_ne (Subgroup.card_le_of_le hlt.le)
      fun he => hlt.ne (Subgroup.eq_of_le_of_card_ge hlt.le he.ge)
    have hcard2 : Nat.card N1 ≤ Nat.card G := Subgroup.card_le_card_group N1
    exact ih _ (by omega) N1 rfl (hVN.trans hlt.le)
      ⟨c, c.2, fun h => hcV (Subgroup.mem_subgroupOf.2 h), a2, a3,
        fun g hg => Subgroup.mem_subgroupOf.1 (hc ⟨g, hg⟩)⟩
  refine key _ (adj V x₀ h2) rfl (adj_le h2) ⟨x₀, mem_adj h2, h0, h1, h2, ?_⟩
  rintro _ ⟨v, hv, i, rfl⟩
  have h3 : Commute (v * x₀ ^ i) x₀ :=
    (show Commute v x₀ from h2 v hv).mul_left ((Commute.refl x₀).zpow_left i)
  rw [h3.eq, mul_inv_cancel_right, mul_inv_cancel]; exact V.one_mem

theorem adj_normal {G : Type*} [Group G] {V : Subgroup G} (hV : V.Normal) {x : G}
    (h : ∀ v ∈ V, v * x = x * v) (hx : ∀ g, g * x * g⁻¹ * x⁻¹ ∈ V) : (adj V x h).Normal := by
  refine ⟨?_⟩
  rintro _ ⟨v, hv, i, rfl⟩ g
  have h1 : g * (v * x ^ i) * g⁻¹ = (g * v * g⁻¹) * (g * x * g⁻¹) ^ i := by
    rw [conj_zpow]; group
  rw [h1]
  refine (adj V x h).mul_mem (adj_le h (hV.conj_mem v hv g)) (zpow_mem ?_ i)
  have h2 : g * x * g⁻¹ = (g * x * g⁻¹ * x⁻¹) * x := by group
  rw [h2]
  exact (adj V x h).mul_mem (adj_le h (hx g)) (mem_adj h)

/-- An odd `p`-group with an elementary abelian subgroup of order `p ^ 3`. -/
theorem scn {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hG : IsPGroup p G) (E : Subgroup G) (hE : EA p E) (hEc : p ^ 3 ≤ Nat.card E) :
    (∃ V : Subgroup G, EA p V ∧ p ^ 2 ≤ Nat.card V ∧
      ∀ F : Subgroup G, Nat.card F ≤ p * Nat.card (F ⊓ centralizer (V : Set G) : Subgroup G)) ∧
    ∃ A X : Subgroup G, A.Normal ∧ (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
      (∀ g, (∀ a ∈ A, a * g = g * a) → g ∈ A) ∧ X ≤ A ∧ EA p X ∧ p ^ 3 ≤ Nat.card X := by
  have hp1 := hp.one_lt
  have hout : ∀ V : Subgroup G, Nat.card V < Nat.card E → ∃ x ∈ E, x ∉ V := by
    intro V hV
    by_contra h
    push Not at h
    exact absurd (Subgroup.card_le_of_le (show E ≤ V from h)) (not_le.2 hV)
  have hEA0 : EA p (⊥ : Subgroup G) := ⟨fun a ha b hb => by
    rw [Subgroup.mem_bot.1 ha, Subgroup.mem_bot.1 hb], fun a ha => by
    rw [Subgroup.mem_bot.1 ha, one_pow]⟩
  obtain ⟨e1, he1, he1'⟩ := hout ⊥ (by
    rw [Subgroup.card_bot]; exact lt_of_lt_of_le (Nat.one_lt_pow (by norm_num) hp1) hEc)
  obtain ⟨x1, a1, a2, a3, a4⟩ := grow hp hp2 hG ⊥ inferInstance hEA0 he1' (hE.2 e1 he1)
    (fun v hv => by rw [Subgroup.mem_bot.1 hv]; simp)
  have hx1c : ∀ g, g * x1 = x1 * g := fun g => by
    have := Subgroup.mem_bot.1 (a4 g)
    rwa [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
  let V1 := adj ⊥ x1 a3
  have hV1n : V1.Normal := adj_normal inferInstance a3 a4
  have hV1 : EA p V1 := adj_ea a3 hEA0 a2
  have hV1c : ∀ v ∈ V1, ∀ g, g * v = v * g := by
    rintro _ ⟨v, hv, i, rfl⟩ g
    rw [Subgroup.mem_bot.1 hv, one_mul]
    exact ((show Commute g x1 from hx1c g).zpow_right i).eq
  have hV1card : Nat.card V1 ≤ p := by
    have := adj_card hp a3 a2
    rwa [Subgroup.card_bot, one_mul] at this
  obtain ⟨e2, he2, he2'⟩ := hout V1 (lt_of_le_of_lt hV1card (lt_of_lt_of_le (by
    calc p = p ^ 1 := (pow_one p).symm
      _ < p ^ 3 := Nat.pow_lt_pow_right hp1 (by norm_num)) hEc))
  obtain ⟨x2, b1, b2, b3, b4⟩ := grow hp hp2 hG V1 hV1n hV1 he2' (hE.2 e2 he2)
    (fun v hv => (hV1c v hv e2).symm)
  let V2 := adj V1 x2 b3
  have hV2n : V2.Normal := adj_normal hV1n b3 b4
  have hV2 : EA p V2 := adj_ea b3 hV1 b2
  have hV1low : p ≤ Nat.card V1 := by
    have h1 : (⊥ : Subgroup G) < V1 := bot_lt_iff_ne_bot.2 fun h => a1 (h ▸ mem_adj a3)
    have := lt_mul hp hV1 h1
    rwa [Subgroup.card_bot, one_mul] at this
  have hV2low : p ^ 2 ≤ Nat.card V2 := by
    have h1 : V1 < V2 := lt_of_le_of_ne (adj_le b3) fun h => b1 (h ▸ mem_adj b3)
    have := lt_mul hp hV2 h1
    nlinarith
  have hV2up : Nat.card V2 ≤ p ^ 2 := by
    have := adj_card hp b3 b2
    nlinarith
  have hhalf : ∀ F : Subgroup G,
      Nat.card F ≤ p * Nat.card (F ⊓ centralizer (V2 : Set G) : Subgroup G) := by
    intro F
    let φ : F →* V1 := MonoidHom.mk' (fun f => ⟨f * x2 * (f : G)⁻¹ * x2⁻¹, b4 f⟩) (by
      intro f f'
      refine Subtype.ext ?_
      change (f : G) * f' * x2 * ((f : G) * f')⁻¹ * x2⁻¹ =
        (f * x2 * (f : G)⁻¹ * x2⁻¹) * (f' * x2 * (f' : G)⁻¹ * x2⁻¹)
      have h5 := hV1c _ (b4 f') f
      calc (f : G) * f' * x2 * ((f : G) * f')⁻¹ * x2⁻¹
          = (f * (f' * x2 * (f' : G)⁻¹ * x2⁻¹)) * (x2 * (f : G)⁻¹ * x2⁻¹) := by group
        _ = (f' * x2 * (f' : G)⁻¹ * x2⁻¹) * (f * x2 * (f : G)⁻¹ * x2⁻¹) := by rw [h5]; group
        _ = _ := (hV1c _ (b4 f') _).symm)
    have h1 : Nat.card F = Nat.card φ.ker * Nat.card φ.range := by
      rw [← Subgroup.index_ker, Subgroup.card_mul_index]
    have h2 : Nat.card φ.range ≤ p := (Subgroup.card_le_card_group _).trans hV1card
    have h3 : Nat.card φ.ker ≤ Nat.card (F ⊓ centralizer (V2 : Set G) : Subgroup G) := by
      refine Nat.card_le_card_of_injective (fun f => ⟨((f : F) : G), (f : F).2, ?_⟩) ?_
      · have h4 : ((f : F) : G) * x2 * ((f : F) : G)⁻¹ * x2⁻¹ = 1 :=
          congrArg Subtype.val (MonoidHom.mem_ker.1 f.2)
        rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h4
        refine Subgroup.mem_centralizer_iff.2 ?_
        rintro _ ⟨v, hv, i, rfl⟩
        exact (((show Commute ((f : F) : G) v from hV1c v hv _).mul_right
          ((show Commute ((f : F) : G) x2 from h4).zpow_right i)).eq).symm
      · intro f f' hf
        have h4 := congrArg (fun z : (F ⊓ centralizer (V2 : Set G) : Subgroup G) => (z : G)) hf
        exact Subtype.ext (Subtype.ext h4)
    rw [h1, mul_comm]
    exact Nat.mul_le_mul h2 h3
  refine ⟨⟨V2, hV2, hV2low, hhalf⟩, ?_⟩
  obtain ⟨e3, he3, he3C, he3'⟩ : ∃ x ∈ E, x ∈ centralizer (V2 : Set G) ∧ x ∉ V2 := by
    by_contra h
    push Not at h
    have h1 : E ⊓ centralizer (V2 : Set G) ≤ V2 := fun x hx => h x hx.1 hx.2
    have h2 := hhalf E
    have h3 : Nat.card V2 ≤ Nat.card (E ⊓ centralizer (V2 : Set G) : Subgroup G) := by
      have h4 : p * p ^ 2 ≤ p * Nat.card (E ⊓ centralizer (V2 : Set G) : Subgroup G) := by
        rw [← pow_succ']; exact hEc.trans h2
      exact hV2up.trans (Nat.le_of_mul_le_mul_left h4 hp.pos)
    have h5 := Subgroup.eq_of_le_of_card_ge h1 h3
    have h6 : V2 ≤ E := h5 ▸ inf_le_left
    have h7 : E ≤ V2 := fun x hx => h x hx (Subgroup.mem_centralizer_iff.2 fun v hv =>
      hE.1 v (h6 hv) x hx)
    have h8 := (hEc.trans (Subgroup.card_le_of_le h7)).trans hV2up
    exact absurd h8 (not_le.2 (Nat.pow_lt_pow_right hp1 (by norm_num)))
  obtain ⟨x3, c1, c2, c3, c4⟩ := grow hp hp2 hG V2 hV2n hV2 he3' (hE.2 e3 he3)
    (fun v hv => Subgroup.mem_centralizer_iff.1 he3C v hv)
  let V3 := adj V2 x3 c3
  have hV3n : V3.Normal := adj_normal hV2n c3 c4
  have hV3 : EA p V3 := adj_ea c3 hV2 c2
  have hV3low : p ^ 3 ≤ Nat.card V3 := by
    have h1 : V2 < V3 := lt_of_le_of_ne (adj_le c3) fun h => c1 (h ▸ mem_adj c3)
    have := lt_mul hp hV3 h1
    calc p ^ 3 = p ^ 2 * p := pow_succ p 2
      _ ≤ Nat.card V2 * p := Nat.mul_le_mul_right p hV2low
      _ ≤ _ := this
  obtain ⟨A, hVA, hA⟩ := Finite.exists_le_maximal
    (p := fun A : Subgroup G => A.Normal ∧ ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (a := V3)
    ⟨hV3n, hV3.1⟩
  refine ⟨A, V3, hA.prop.1, hA.prop.2, ?_, hVA, hV3, hV3low⟩
  intro g hg
  by_contra hgA
  have hAn := hA.prop.1
  have hAC : A < centralizer (A : Set G) := lt_of_le_of_ne
    (fun a ha => Subgroup.mem_centralizer_iff.2 fun b hb => hA.prop.2 b hb a ha)
    fun h => hgA (by rw [h]; exact Subgroup.mem_centralizer_iff.2 fun a ha => hg a ha)
  obtain ⟨c, d1, d2, d3⟩ := cmod hp hG A (centralizer (A : Set G)) hAn inferInstance hAC
  have d4 : ∀ v ∈ A, v * c = c * v := fun v hv => Subgroup.mem_centralizer_iff.1 d1 v hv
  have h9 := hA.le_of_ge (y := adj A c d4) ⟨adj_normal hAn d4 d3, adj_comm d4 hA.prop.2⟩ (adj_le d4)
  exact d2 (h9 (mem_adj d4))

end Uq
end

section
open Subgroup
namespace Uq

/-- The data of a minimal simple group of odd order, with the known inputs. -/
structure Hyp (S : Type) [Group S] [Finite S] : Prop where
  odd : Odd (Nat.card S)
  smp : ∀ N : Subgroup S, N.Normal → N = ⊥ ∨ N = ⊤
  sol : ∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K
  ns : ¬ Group.IsSolvable S
  h81 : ∀ (M N : Subgroup S) (p : ℕ) (E : Subgroup S), IsCoatom M → N ≤ M →
    M ≤ normalizer (N : Set S) → Group.IsNilpotent N → p.Prime → E ≤ N → EA p E →
    p ^ 3 ≤ Nat.card E → ∃ U E' L : Subgroup S, UM U L ∧ EA p E' ∧ p ^ 3 ≤ Nat.card E' ∧
      ∀ u ∈ U, ∀ e ∈ E', e * u = u * e
  h91 : ∀ (M : Subgroup S) (p : ℕ) (B : Subgroup S), IsCoatom M → p.Prime → B ≤ M → EA p B →
    p ^ 2 ≤ Nat.card B → (∀ K : Subgroup S, B ≤ normalizer (K : Set S) → ¬ p ∣ Nat.card K → K ≤ M) →
    UM B M
  ht : ∀ (p q : ℕ) (P : Sylow p S) (A E Q R : Subgroup S), p.Prime → q.Prime → q ≠ p →
    A ≤ P → P ≤ normalizer (A : Set S) → (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) →
    (P : Subgroup S) ⊓ centralizer (A : Set S) ≤ A →
    E ≤ A → (∀ e ∈ E, e ^ p = 1) → p ^ 3 ≤ Nat.card E →
    (IsPGroup q Q ∧ A ≤ normalizer (Q : Set S) ∧
      ∀ T : Subgroup S, IsPGroup q T → A ≤ normalizer (T : Set S) → Q ≤ T → T = Q) →
    (IsPGroup q R ∧ A ≤ normalizer (R : Set S) ∧
      ∀ T : Subgroup S, IsPGroup q T → A ≤ normalizer (T : Set S) → R ≤ T → T = R) →
    ∃ K : Subgroup S, K ≤ centralizer (A : Set S) ∧
      centralizer (A : Set S) ≤ normalizer (K : Set S) ∧ ¬ p ∣ Nat.card K ∧
      ∃ k ∈ K, ∀ x, x ∈ R ↔ k⁻¹ * x * k ∈ Q

variable {S : Type} [Group S] [Finite S]

theorem Hyp.ntop (H : Hyp S) {K : Subgroup S} (h : Group.IsSolvable K) : K ≠ ⊤ := by
  rintro rfl
  exact H.ns (Group.isSolvable_of_isSolvable_injective
    (f := (Subgroup.topEquiv (G := S)).symm.toMonoidHom) (Subgroup.topEquiv (G := S)).symm.injective)

theorem Hyp.ntop_nil (H : Hyp S) {K : Subgroup S} (h : Group.IsNilpotent K) : K ≠ ⊤ :=
  H.ntop inferInstance

theorem Hyp.ntop_p (H : Hyp S) {K : Subgroup S} {p : ℕ} (hp : p.Prime) (h : IsPGroup p K) :
    K ≠ ⊤ := by
  have : Fact p.Prime := ⟨hp⟩
  exact H.ntop_nil h.isNilpotent

theorem Hyp.ntop_comm (H : Hyp S) {K : Subgroup S} (h : ∀ a ∈ K, ∀ b ∈ K, a * b = b * a) :
    K ≠ ⊤ := by
  refine H.ntop ?_
  let _ : CommGroup K := { (inferInstance : Group K) with
    mul_comm := fun a b => Subtype.ext (h a a.2 b b.2) }
  infer_instance

theorem ea_pg {G : Type*} [Group G] {p : ℕ} {E : Subgroup G} (hE : EA p E) : IsPGroup p E :=
  fun a => ⟨1, by rw [pow_one]; exact Subtype.ext (hE.2 a a.2)⟩

theorem Hyp.cz (H : Hyp S) {x : S} (hx : x ≠ 1) : centralizer ({x} : Set S) ≠ ⊤ := by
  intro h
  have hc : x ∈ center S := Subgroup.mem_center_iff.2 fun g =>
    Subgroup.mem_centralizer_singleton_iff.1 (h ▸ Subgroup.mem_top g)
  rcases H.smp (center S) inferInstance with h1 | h1
  · rw [h1] at hc; exact hx (Subgroup.mem_bot.1 hc)
  · refine H.ntop_comm (K := ⊤) (fun a _ b _ => ?_) rfl
    exact (Subgroup.mem_center_iff.1 (h1 ▸ Subgroup.mem_top b) a)

theorem Hyp.nz (H : Hyp S) {K : Subgroup S} (h1 : K ≠ ⊥) (h2 : K ≠ ⊤) :
    normalizer (K : Set S) ≠ ⊤ := by
  intro h
  rcases H.smp K (Subgroup.normalizer_eq_top_iff.1 h) with h3 | h3
  exacts [h1 h3, h2 h3]

theorem coat {K : Subgroup S} (h : K ≠ ⊤) : ∃ M : Subgroup S, IsCoatom M ∧ K ≤ M :=
  (eq_top_or_exists_le_coatom K).resolve_left h

theorem UM.up {K L M : Subgroup S} (h : UM K M) (hKL : K ≤ L) (hL : L ≠ ⊤) : L ≤ M ∧ UM L M := by
  obtain ⟨N, hN, hLN⟩ := coat hL
  have h1 := h.2.2 N hN (hKL.trans hLN)
  subst h1
  exact ⟨hLN, hN, hLN, fun T hT hLT => h.2.2 T hT (hKL.trans hLT)⟩

theorem ea_ne {p : ℕ} (hp : p.Prime) {E : Subgroup S} {n : ℕ} (hn : n ≠ 0)
    (h : p ^ n ≤ Nat.card E) : E ≠ ⊥ := by
  rintro rfl
  rw [Subgroup.card_bot] at h
  exact absurd h (not_le.2 (Nat.one_lt_pow hn hp.one_lt))

theorem ea_dvd {p : ℕ} (hp : p.Prime) {E : Subgroup S} (hE : EA p E) {n : ℕ} (hn : n ≠ 0)
    (h : p ^ n ≤ Nat.card E) : p ∣ Nat.card E := by
  obtain ⟨k, hk⟩ := ea_pow hp hE
  rw [hk] at h ⊢
  refine dvd_pow_self p ?_
  rintro rfl
  rw [pow_zero] at h
  exact absurd h (not_le.2 (Nat.one_lt_pow hn hp.one_lt))

theorem Hyp.unq (H : Hyp S) {M B : Subgroup S} (hM : IsCoatom M) {q : ℕ} (hq : q.Prime)
    (hB : EA q B) (hBc : q ^ 2 ≤ Nat.card B)
    (key : ∀ b ∈ B, b ≠ 1 → centralizer ({b} : Set S) ≤ M) : UM B M := by
  have hBM : B ≤ M := by
    intro b hb
    by_cases h : b = 1
    · rw [h]; exact M.one_mem
    · exact key b hb h (Subgroup.mem_centralizer_singleton_iff.2 rfl)
  refine H.h91 M q B hM hq hBM hB hBc fun K hK hqK => ?_
  obtain ⟨x, hx, y, hy, hxy⟩ := pick hq hB (Z := ⊥) bot_le (by rwa [Subgroup.card_bot, one_mul])
  have hKt : K ≠ ⊤ := by
    rintro rfl
    rw [Subgroup.card_top] at hqK
    exact hqK ((ea_dvd hq hB two_ne_zero hBc).trans (Subgroup.card_subgroup_dvd_card B))
  refine gen hq (hB.1 x hx y hy) (hB.2 x hx) (hB.2 y hy) (Subgroup.le_normalizer (hBM hx))
    (Subgroup.le_normalizer (hBM hy)) _ K rfl (H.sol K hKt) hqK (hK hx) (hK hy) ?_
  intro i j hij k _ hk
  refine key (x ^ i * y ^ j) (B.mul_mem (B.pow_mem hx i) (B.pow_mem hy j)) (fun h => hij ?_)
    (Subgroup.mem_centralizer_singleton_iff.2 hk.symm)
  exact hxy i j (Subgroup.mem_bot.2 h)

/-- BG 9.2. -/
theorem Hyp.cent2 (H : Hyp S) {L M B : Subgroup S} (hL : UM L M) {q : ℕ} (hq : q.Prime)
    (hB : EA q B) (hBc : q ^ 2 ≤ Nat.card B) (hc : ∀ l ∈ L, ∀ b ∈ B, b * l = l * b) : UM B M :=
  H.unq hL.1 hq hB hBc fun b hb hb1 =>
    (hL.up (fun l hl => Subgroup.mem_centralizer_singleton_iff.2 (hc l hl b hb).symm)
      (H.cz hb1)).1

theorem UM.conj {K M : Subgroup S} (h : UM K M) (g : S) :
    UM (K.map (MulAut.conj g).toMonoidHom) (M.map (MulAut.conj g).toMonoidHom) := by
  let e : Subgroup S ≃o Subgroup S := (MulAut.conj g).mapSubgroup
  have he : ∀ X : Subgroup S, e X = X.map (MulAut.conj g).toMonoidHom := fun X => rfl
  refine ⟨?_, Subgroup.map_mono h.2.1, fun L hL hKL => ?_⟩
  · rw [← he]; exact (e.isCoatom_iff M).2 h.1
  · rw [← he] at hKL ⊢
    have h1 : IsCoatom (e.symm L) := (e.symm.isCoatom_iff L).2 hL
    rw [← h.2.2 _ h1 ((OrderIso.le_symm_apply e).2 hKL), OrderIso.apply_symm_apply]

theorem conj_ea {p : ℕ} {E : Subgroup S} (hE : EA p E) (g : S) :
    EA p (E.map (MulAut.conj g).toMonoidHom) := by
  constructor
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [← map_mul, ← map_mul, hE.1 a ha b hb]
  · rintro _ ⟨a, ha, rfl⟩
    rw [← map_pow, hE.2 a ha, map_one]

theorem conj_card (E : Subgroup S) (g : S) :
    Nat.card (E.map (MulAut.conj g).toMonoidHom) = Nat.card E :=
  Subgroup.card_map_of_injective (MulAut.conj g).injective

theorem conj_conj (E : Subgroup S) (g : S) :
    (E.map (MulAut.conj g).toMonoidHom).map (MulAut.conj g⁻¹).toMonoidHom = E := by
  ext z
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    change g⁻¹ * (g * a * g⁻¹) * g⁻¹⁻¹ ∈ E
    have : g⁻¹ * (g * a * g⁻¹) * g⁻¹⁻¹ = a := by group
    rw [this]; exact ha
  · intro hz
    refine ⟨_, ⟨z, hz, rfl⟩, ?_⟩
    change g⁻¹ * (g * z * g⁻¹) * g⁻¹⁻¹ = z
    group

/-- A `p`-subgroup of `N` can be conjugated in `N` into a Sylow subgroup contained in `N`. -/
theorem into_syl {p : ℕ} (hp : p.Prime) (P : Sylow p S) (N T : Subgroup S) (hP : (P : Subgroup S) ≤ N)
    (hT : T ≤ N) (hTp : IsPGroup p T) : ∃ n ∈ N, ∀ t ∈ T, n * t * n⁻¹ ∈ P := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : IsPGroup p (T.subgroupOf N) :=
    hTp.of_injective (Subgroup.subgroupOfEquivOfLe hT).toMonoidHom
      (Subgroup.subgroupOfEquivOfLe hT).injective
  obtain ⟨Q, hQ⟩ := h1.exists_le_sylow
  obtain ⟨n, hn⟩ := MulAction.exists_smul_eq N Q (P.subtype hP)
  refine ⟨n, n.2, fun t ht => ?_⟩
  have h2 : (⟨t, hT ht⟩ : N) ∈ (Q : Subgroup N) := hQ (Subgroup.mem_subgroupOf.2 ht)
  have h3 : n * ⟨t, hT ht⟩ * n⁻¹ ∈ ((n • Q : Sylow p N) : Subgroup N) :=
    ⟨⟨t, hT ht⟩, h2, rfl⟩
  rw [hn] at h3
  exact h3

theorem Hyp.p2 (H : Hyp S) {p : ℕ} (hd : p ∣ Nat.card S) : p ≠ 2 := by
  rintro rfl
  exact (Nat.not_even_iff_odd.2 H.odd) (even_iff_two_dvd.2 hd)

theorem sub_ea {G : Type*} [Group G] {p : ℕ} {E F : Subgroup G} (hE : EA p E) (h : F ≤ E) :
    EA p F := ⟨fun a ha b hb => hE.1 a (h ha) b (h hb), fun a ha => hE.2 a (h ha)⟩

/-- BG 9.3: one uniquely embedded elementary abelian subgroup of order at least `p ^ 3` gives all. -/
theorem Hyp.chain (H : Hyp S) {p : ℕ} (hp : p.Prime) {E F : Subgroup S} (hE : EA p E)
    (hEc : p ^ 3 ≤ Nat.card E) (hF : EA p F) (hFc : p ^ 3 ≤ Nat.card F) (hU : ∃ M, UM E M) :
    ∃ M, UM F M := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, hEP⟩ := (ea_pg hE).exists_le_sylow
  have hp2 : p ≠ 2 := H.p2 ((ea_dvd hp hE three_ne_zero hEc).trans
    (Subgroup.card_subgroup_dvd_card E))
  obtain ⟨g, -, hg⟩ := into_syl hp P ⊤ F le_top le_top (ea_pg hF)
  set F' := F.map (MulAut.conj g).toMonoidHom with hF'
  have hF'e : EA p F' := conj_ea hF g
  have hF'c : p ^ 3 ≤ Nat.card F' := by rw [hF', conj_card]; exact hFc
  have hF'P : F' ≤ P := by
    rintro _ ⟨t, ht, rfl⟩
    exact hg t ht
  suffices h : ∃ M, UM F' M by
    obtain ⟨M, hM⟩ := h
    have := hM.conj g⁻¹
    rw [hF', conj_conj] at this
    exact ⟨_, this⟩
  have hcE : ∀ X : Subgroup S, X ≤ P → Nat.card (X.subgroupOf P) = Nat.card X := fun X hX =>
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hX).toEquiv
  obtain ⟨⟨V, hV, hVc, hhalf⟩, -⟩ := scn hp hp2 P.isPGroup' (E.subgroupOf P)
    ⟨fun a ha b hb => Subtype.ext (hE.1 _ (Subgroup.mem_subgroupOf.1 ha) _
      (Subgroup.mem_subgroupOf.1 hb)), fun a ha => Subtype.ext (hE.2 _
      (Subgroup.mem_subgroupOf.1 ha))⟩ (by rw [hcE E hEP]; exact hEc)
  let V' : Subgroup S := V.map (P : Subgroup S).subtype
  have hV' : EA p V' := by
    constructor
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact congrArg Subtype.val (hV.1 a ha b hb)
    · rintro _ ⟨a, ha, rfl⟩
      exact congrArg Subtype.val (hV.2 a ha)
  have hV'c : p ^ 2 ≤ Nat.card V' := by
    rw [Subgroup.card_map_of_injective (P : Subgroup S).subtype_injective]; exact hVc
  have hW : ∀ X : Subgroup S, X ≤ P → p ^ 3 ≤ Nat.card X →
      p ^ 2 ≤ Nat.card (X ⊓ centralizer (V' : Set S) : Subgroup S) := by
    intro X hXP hX
    have h1 := hhalf (X.subgroupOf P)
    rw [hcE X hXP] at h1
    have h2 : Nat.card (X.subgroupOf P ⊓ centralizer (V : Set P) : Subgroup P) ≤
        Nat.card (X ⊓ centralizer (V' : Set S) : Subgroup S) := by
      refine Nat.card_le_card_of_injective (fun z => ⟨((z : P) : S), z.2.1, ?_⟩) ?_
      · refine Subgroup.mem_centralizer_iff.2 ?_
        rintro _ ⟨v, hv, rfl⟩
        exact congrArg Subtype.val (Subgroup.mem_centralizer_iff.1 z.2.2 v hv)
      · intro z z' h
        have h4 := congrArg (fun z : (X ⊓ centralizer (V' : Set S) : Subgroup S) => (z : S)) h
        exact Subtype.ext (Subtype.ext h4)
    refine Nat.le_of_mul_le_mul_left ?_ hp.pos
    calc p * p ^ 2 = p ^ 3 := (pow_succ' p 2).symm
      _ ≤ _ := hX.trans (h1.trans (Nat.mul_le_mul_left p h2))
  obtain ⟨M, hM⟩ := hU
  have h1 : UM (E ⊓ centralizer (V' : Set S)) M :=
    H.cent2 hM hp (sub_ea hE inf_le_left) (hW E hEP hEc) fun l hl b hb => hE.1 b hb.1 l hl
  have h2 : UM V' M := H.cent2 h1 hp hV' hV'c fun l hl b hb =>
    Subgroup.mem_centralizer_iff.1 hl.2 b hb
  have h3 : UM (F' ⊓ centralizer (V' : Set S)) M :=
    H.cent2 h2 hp (sub_ea hF'e inf_le_left) (hW F' hF'P hF'c) fun l hl b hb =>
      (Subgroup.mem_centralizer_iff.1 hb.2 l hl).symm
  exact ⟨M, H.cent2 h3 hp hF'e ((Nat.pow_le_pow_right hp.pos (by norm_num)).trans hF'c)
    fun l hl b hb => hF'e.1 b hb l hl.1⟩

/-- BG 9.4. -/
theorem Hyp.nine4 (H : Hyp S) {M N E F : Subgroup S} {p : ℕ} (hM : IsCoatom M) (hNM : N ≤ M)
    (hMN : M ≤ normalizer (N : Set S)) (hN : Group.IsNilpotent N) (hp : p.Prime) (hEN : E ≤ N)
    (hE : EA p E) (hEc : p ^ 3 ≤ Nat.card E) (hF : EA p F) (hFc : p ^ 3 ≤ Nat.card F) :
    ∃ L, UM F L := by
  obtain ⟨U, E', L, h1, h2, h3, h4⟩ := H.h81 M N p E hM hNM hMN hN hp hEN hE hEc
  exact H.chain hp h2 h3 hF hFc ⟨L, H.cent2 h1 hp h2
    ((Nat.pow_le_pow_right hp.pos (by norm_num)).trans h3) h4⟩

end Uq
end

section
open Subgroup
open scoped commutatorElement
namespace Uq

theorem zp {G : Type*} [Group G] {l : ℕ} {u : G} {j : ℕ} (hj : u ^ l ^ j = 1) :
    IsPGroup l (zpowers u) := by
  rintro ⟨_, i, rfl⟩
  refine ⟨j, Subtype.ext ?_⟩
  change (u ^ i) ^ l ^ j = 1
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hj, one_zpow]

/-- The Sylow subgroup of a normal nilpotent subgroup. -/
theorem oq {G : Type*} [Group G] [Finite G] (F : Subgroup G) (hFn : F.Normal)
    (hFnil : Group.IsNilpotent F) (l : ℕ) (hl : l.Prime) :
    ∃ O : Subgroup G, O.Normal ∧ O ≤ F ∧ IsPGroup l O ∧
      (∃ P : Sylow l F, ∀ x ∈ (P : Subgroup F), (x : G) ∈ O) ∧
      (∀ u ∈ F, (∃ j : ℕ, u ^ l ^ j = 1) → u ∈ O) := by
  have : Fact l.Prime := ⟨hl⟩
  let P : Sylow l F := default
  have hPn : (P : Subgroup F).Normal :=
    (Group.isNilpotent_of_finite_tfae (G := F)).out 0 3 rfl rfl |>.1 hFnil l ⟨hl⟩ P
  have hPc : (P : Subgroup F).Characteristic := P.characteristic_of_normal hPn
  refine ⟨(P : Subgroup F).map F.subtype, ConjAct.normal_of_characteristic_of_normal,
    Subgroup.map_subtype_le _, P.isPGroup'.map _, ⟨P, fun x hx => ⟨x, hx, rfl⟩⟩, ?_⟩
  rintro u hu ⟨j, hj⟩
  have h1 : IsPGroup l (zpowers (⟨u, hu⟩ : F)) := zp (j := j) (Subtype.ext hj)
  obtain ⟨Q, hQ⟩ := h1.exists_le_sylow
  have h2 : Q = P := by
    have := P.unique_of_normal hPn
    exact Subsingleton.elim _ _
  exact ⟨⟨u, hu⟩, h2 ▸ hQ (mem_zpowers _), rfl⟩

/-- An element that commutes with the `l`-elements of `F`, `l ≠ p`, commutes with each element of
`F` of order prime to `p`. -/
theorem cop {G : Type*} [Group G] [Finite G] {F : Subgroup G} {p : ℕ} (hp : p.Prime) {x : G}
    (h : ∀ l : ℕ, l.Prime → l ≠ p → ∀ u ∈ F, (∃ j : ℕ, u ^ l ^ j = 1) → u * x = x * u) :
    ∀ v ∈ F, ¬ p ∣ orderOf v → x * v = v * x := by
  intro v hv hpv
  have h1 : (centralizer {x}).subgroupOf (zpowers v) = ⊤ := by
    refine Fit57.top_of_sylow _ fun l hl => ⟨default, fun y hy => ?_⟩
    have : Fact l.Prime := ⟨hl⟩
    obtain ⟨j, hj⟩ := (default : Sylow l (zpowers v)).isPGroup' ⟨y, hy⟩
    have hj' : (y : G) ^ l ^ j = 1 :=
      congrArg (fun t => ((t : zpowers v) : G)) (congrArg Subtype.val hj)
    rw [Subgroup.mem_subgroupOf, mem_centralizer_singleton_iff]
    by_cases hlp : l = p
    · have h2 : (y : G) = 1 := by
        refine orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes
          (Nat.Coprime.pow_left j ((Nat.Prime.coprime_iff_not_dvd hp).2 hpv))
          (hlp ▸ orderOf_dvd_of_pow_eq_one hj') (orderOf_dvd_of_mem_zpowers y.2))
      rw [h2, one_mul, mul_one]
    · exact h l hl hlp y ((zpowers_le.2 hv) y.2) ⟨j, hj'⟩
  have h2 : (⟨v, mem_zpowers v⟩ : zpowers v) ∈ (centralizer {x}).subgroupOf (zpowers v) :=
    h1 ▸ Subgroup.mem_top _
  exact (mem_centralizer_singleton_iff.1 (Subgroup.mem_subgroupOf.1 h2)).symm

theorem norm_le_syl {G : Type*} [Group G] [Finite G] {l : ℕ} {N : Subgroup G}
    (hN : N.Normal) (hNl : IsPGroup l N) (P : Sylow l G) : N ≤ P := by
  have h1 : IsPGroup l (N ⊔ P : Subgroup G) := IsPGroup.to_sup_of_normal_left hNl P.isPGroup'
  rw [← P.is_maximal' h1 le_sup_right]
  exact le_sup_left

/-- The Fitting subgroup. -/
theorem fit (G : Type*) [Group G] [Finite G] : ∃ F : Subgroup G, F.Normal ∧ Group.IsNilpotent F ∧
    ∀ N : Subgroup G, N.Normal → Group.IsNilpotent N → N ≤ F := by
  classical
  let I := {l : ℕ // l ∈ (Nat.card G).primeFactors}
  have hI : ∀ i : I, Fact (i.1).Prime := fun i => ⟨Nat.prime_of_mem_primeFactors i.2⟩
  let O : I → Subgroup G := fun i => ((default : Sylow i.1 G) : Subgroup G).normalCore
  have hOn : ∀ i, (O i).Normal := fun i => Subgroup.normalCore_normal _
  have hOp : ∀ i, IsPGroup i.1 (O i) := fun i =>
    (default : Sylow i.1 G).isPGroup'.to_le (Subgroup.normalCore_le _)
  have hcomm : Pairwise fun i j => ∀ x y : G, x ∈ O i → y ∈ O j → Commute x y := by
    intro i j hij x y hx hy
    have hd : Disjoint (O i) (O j) :=
      IsPGroup.disjoint_of_ne i.1 j.1 (fun h => hij (Subtype.ext h)) _ _ (hOp i) (hOp j)
    exact Subgroup.commute_of_normal_of_disjoint _ _ (hOn i) (hOn j) hd x y hx hy
  have hnil : ∀ i, Group.IsNilpotent (O i) := fun i => (hOp i).isNilpotent
  refine ⟨⨆ i, O i, Subgroup.iSup_normal _ , ?_, fun N hN hNn => ?_⟩
  · rw [← Subgroup.noncommPiCoprod_range (hcomm := hcomm)]
    exact Group.nilpotent_of_surjective _ (MonoidHom.rangeRestrict_surjective _)
  · have h1 : (⨆ i, O i).subgroupOf N = ⊤ := by
      refine Fit57.top_of_sylow _ fun l hl => ?_
      have : Fact l.Prime := ⟨hl⟩
      obtain ⟨Q, hQn, hQN, hQl, ⟨P, hP⟩, -⟩ := oq N hN hNn l hl
      refine ⟨P, fun x hx => Subgroup.mem_subgroupOf.2 ?_⟩
      by_cases hd : l ∣ Nat.card G
      · have hi : l ∈ (Nat.card G).primeFactors :=
          Nat.mem_primeFactors.2 ⟨hl, hd, Nat.card_pos.ne'⟩
        refine (le_iSup O ⟨l, hi⟩) ?_
        exact (Subgroup.normal_le_normalCore.2 (norm_le_syl hQn hQl _)) (hP x hx)
      · have h2 : (x : G) = 1 := by
          obtain ⟨j, hj⟩ := P.isPGroup' ⟨x, hx⟩
          have hj' : (x : G) ^ l ^ j = 1 :=
            congrArg (fun t => ((t : N) : G)) (congrArg Subtype.val hj)
          exact orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes
            (Nat.Coprime.pow_left j ((Nat.Prime.coprime_iff_not_dvd hl).2 hd))
            (orderOf_dvd_of_pow_eq_one hj') (orderOf_dvd_natCard _))
        rw [h2]; exact one_mem _
    intro x hx
    have h2 : (⟨x, hx⟩ : N) ∈ (⨆ i, O i).subgroupOf N := h1 ▸ Subgroup.mem_top _
    exact h2

theorem odd_ne {G : Type*} [Group G] [Finite G] (hodd : Odd (Nat.card G)) {O : Subgroup G} {l : ℕ}
    (hl : l.Prime) (hO : IsPGroup l O) (h : O ≠ ⊥) : l ≠ 2 ∧ l ∣ Nat.card G := by
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨j, hj⟩ := IsPGroup.iff_card.1 hO
  have h1 : l ∣ Nat.card G := by
    refine dvd_trans ?_ (Subgroup.card_subgroup_dvd_card O)
    rw [hj]
    refine dvd_pow_self l ?_
    rintro rfl
    rw [pow_zero] at hj
    exact h (Subgroup.card_eq_one.1 hj)
  refine ⟨?_, h1⟩
  rintro rfl
  exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 h1)

theorem rk {G : Type*} [Group G] {l : ℕ} {O : Subgroup G}
    (h : ∀ E : Subgroup G, E ≤ O → EA l E → Nat.card E < l ^ 3) :
    ∀ E : Subgroup O, (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) → (∀ a ∈ E, a ^ l = 1) →
      Nat.card E ≠ l ^ 3 := by
  intro E h1 h2 h3
  have h4 := h (E.map O.subtype) (Subgroup.map_subtype_le _) ⟨by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact congrArg Subtype.val (h1 a ha b hb), by
    rintro _ ⟨a, ha, rfl⟩
    exact congrArg Subtype.val (h2 a ha)⟩
  rw [Subgroup.card_map_of_injective O.subtype_injective, h3] at h4
  exact lt_irrefl _ h4

/-- A solvable group of odd order whose Fitting subgroup has rank at most two has a normal Sylow
subgroup, for its largest prime. -/
theorem low (G : Type) [Group G] [Finite G] (hnt : Nontrivial G) (hodd : Odd (Nat.card G))
    (F : Subgroup G) (hFn : F.Normal) (hFnil : Group.IsNilpotent F) (hc : commutator G ≤ F)
    (hr : ∀ (l : ℕ) (E : Subgroup G), l.Prime → E ≤ F → EA l E → Nat.card E < l ^ 3) :
    ∃ q : ℕ, q.Prime ∧ q ∣ Nat.card G ∧ ∃ Q : Sylow q G, (Q : Subgroup G).Normal := by
  classical
  have hne : (Nat.card G).primeFactors.Nonempty :=
    Nat.nonempty_primeFactors.2 (Finite.one_lt_card (α := G))
  obtain ⟨q, hqm, hmax⟩ := (Nat.card G).primeFactors.exists_max_image id hne
  have hq := Nat.prime_of_mem_primeFactors hqm
  have : Fact q.Prime := ⟨hq⟩
  refine ⟨q, hq, Nat.dvd_of_mem_primeFactors hqm, default, ?_⟩
  set Q : Sylow q G := default
  obtain ⟨Oq, hOn, hOF, hOq, -, hOe⟩ := oq F hFn hFnil q hq
  have hOQ : Oq ≤ Q := norm_le_syl hOn hOq Q
  have hQp : ∀ s ∈ Q, ∃ k : ℕ, s ^ q ^ k = 1 := by
    intro s hs
    obtain ⟨k, hk⟩ := Q.isPGroup' ⟨s, hs⟩
    exact ⟨k, congrArg Subtype.val hk⟩
  have hcen : ∀ s ∈ Q, ∀ v ∈ F, ¬ q ∣ orderOf v → s * v = v * s := by
    intro s hs
    refine cop hq fun l hl hlq u hu huj => ?_
    obtain ⟨O, hO1, hO2, hO3, -, hO5⟩ := oq F hFn hFnil l hl
    have huO := hO5 u hu huj
    by_cases hbot : O = ⊥
    · rw [hbot] at huO
      rw [Subgroup.mem_bot.1 huO, one_mul, mul_one]
    obtain ⟨hl2, hld⟩ := odd_ne hodd hl hO3 hbot
    have hlt : l < q := lt_of_le_of_ne
      (hmax l (Nat.mem_primeFactors.2 ⟨hl, hld, Nat.card_pos.ne'⟩)) hlq
    obtain ⟨k, hk⟩ := hQp s hs
    have h1 : ∀ k : ℕ, ∀ φ : MulAut O, φ ^ q ^ k = 1 → φ = 1 := by
      intro k
      induction k with
      | zero => intro φ h; simpa using h
      | succ k ih =>
        intro φ h
        refine ih φ (Aut.aut_trivial hl hq hl2 hlt _ O rfl hO3
          (rk fun E hE hE' => hr l E hl (hE.trans hO2) hE') _ ?_)
        rw [← pow_mul, ← pow_succ]; exact h
    have h2 := h1 k (MulAut.conjNormal (H := O) s) (by rw [← map_pow, hk, map_one])
    have h3 := congrArg (fun f : MulAut O => ((f ⟨u, huO⟩ : O) : G)) h2
    have h4 : s * u * s⁻¹ = u := h3
    exact (mul_inv_eq_iff_eq_mul.1 h4).symm
  refine ⟨fun s hs m => ?_⟩
  obtain ⟨k, hk⟩ := hQp s⁻¹ (inv_mem hs)
  have h1 : ⁅s⁻¹, m⁆ ∈ F :=
    hc (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
  have h2 := hOe _ h1 (Fit57.pel hq hk h1 (hcen _ (inv_mem hs)) hOq hOe)
  have h3 : m * s * m⁻¹ = s * ⁅s⁻¹, m⁆ := by rw [commutatorElement_def]; group
  rw [h3]
  exact mul_mem hs (hOQ h2)

/-- In a group with `commutator G ≤ F`, a subgroup normalized by the `p`-elements of `F`, by the
normalizer of a Sylow subgroup and centralized by the other elements of `F` is normal. -/
theorem fratt {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (P : Sylow p G)
    (F : Subgroup G) (hFn : F.Normal) (hFnil : Group.IsNilpotent F) (hc : commutator G ≤ F)
    (R : Subgroup G) (hR : normalizer (P : Set G) ≤ R)
    (h : ∀ v ∈ F, ¬ p ∣ orderOf v → v ∈ R) : R = ⊤ := by
  have : Fact p.Prime := ⟨hp⟩
  have hFR : F ≤ R := by
    have h1 : R.subgroupOf F = ⊤ := by
      refine Fit57.top_of_sylow _ fun l hl => ?_
      have : Fact l.Prime := ⟨hl⟩
      obtain ⟨O, hO1, hO2, hO3, ⟨Q, hQ⟩, -⟩ := oq F hFn hFnil l hl
      refine ⟨Q, fun x hx => Subgroup.mem_subgroupOf.2 ?_⟩
      by_cases hlp : l = p
      · subst hlp
        exact hR (Subgroup.le_normalizer (norm_le_syl hO1 hO3 P (hQ x hx)))
      · refine h x x.2 fun hd => ?_
        obtain ⟨j, hj⟩ := hO3 ⟨x, hQ x hx⟩
        have hj' : (x : G) ^ l ^ j = 1 := congrArg Subtype.val hj
        have h2 := hd.trans (orderOf_dvd_of_pow_eq_one hj')
        exact hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 (hp.dvd_of_dvd_pow h2)).symm
    intro x hx
    have h2 : (⟨x, hx⟩ : F) ∈ R.subgroupOf F := h1 ▸ Subgroup.mem_top _
    exact h2
  have hn : (F ⊔ P : Subgroup G).Normal :=
    Subgroup.Normal.of_commutator_le (G := G) (H := F ⊔ P) (hc.trans le_sup_left)
  have h3 := Sylow.normalizer_sup_eq_top' P (N := F ⊔ P) le_sup_right
  rw [eq_top_iff, ← h3]
  exact sup_le hR (sup_le hFR (Subgroup.le_normalizer.trans hR))

/-- `p`-elements of the commutator subgroup centralize the elements of order prime to `p` in a
normal nilpotent subgroup of rank at most two. -/
theorem triv (G : Type) [Group G] [Finite G] (hsol : Group.IsSolvable G) (hodd : Odd (Nat.card G))
    (K : Subgroup G) (hKn : K.Normal) (hKnil : Group.IsNilpotent K) {p : ℕ} (hp : p.Prime)
    (hr : ∀ (l : ℕ) (E : Subgroup G), l.Prime → l ≠ p → E ≤ K → EA l E → Nat.card E < l ^ 3)
    {x : G} (hx : x ∈ commutator G) {k : ℕ} (hk : x ^ p ^ k = 1) :
    ∀ v ∈ K, ¬ p ∣ orderOf v → x * v = v * x := by
  refine cop hp fun l hl hlp u hu huj => ?_
  obtain ⟨O, hO1, hO2, hO3, -, hO5⟩ := oq K hKn hKnil l hl
  have huO := hO5 u hu huj
  by_cases hbot : O = ⊥
  · rw [hbot] at huO
    rw [Subgroup.mem_bot.1 huO, one_mul, mul_one]
  obtain ⟨hl2, -⟩ := odd_ne hodd hl hO3 hbot
  have h1 := Fit57.act_pow hodd hl hp hl2 (Ne.symm hlp) O hO3
    (rk fun E hE hE' => hr l E hl hlp (hE.trans hO2) hE') (MulAut.conjNormal (H := O)) k x hx hk
  have h3 := congrArg (fun f : MulAut O => ((f ⟨u, huO⟩ : O) : G)) h1
  have h4 : x * u * x⁻¹ = u := h3
  exact (mul_inv_eq_iff_eq_mul.1 h4).symm

end Uq
end

section
open Subgroup
open scoped commutatorElement
namespace Uq

theorem mm {G : Type*} [Group G] (K : Subgroup G) (a b : G) :
    (K.map (MulAut.conj b).toMonoidHom).map (MulAut.conj a).toMonoidHom =
      K.map (MulAut.conj (a * b)).toMonoidHom := by
  rw [Subgroup.map_map]; congr 1; ext x; simp [mul_assoc]

theorem m1 {G : Type*} [Group G] (K : Subgroup G) : K.map (MulAut.conj 1).toMonoidHom = K := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩; simpa using hy
  · intro hx; exact ⟨x, hx, by simp⟩

theorem nm {G : Type*} [Group G] {K : Subgroup G} {g : G} (hg : g ∈ normalizer (K : Set G)) :
    K.map (MulAut.conj g).toMonoidHom = K := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (Subgroup.mem_normalizer_iff.1 hg w).1 hw
  · intro hz
    have h1 : g * (g⁻¹ * z * g) * g⁻¹ = z := by group
    exact ⟨g⁻¹ * z * g, (Subgroup.mem_normalizer_iff.1 hg _).2 (by rw [h1]; exact hz), h1⟩

theorem mn {G : Type*} [Group G] {K : Subgroup G} {g : G}
    (h : K.map (MulAut.conj g).toMonoidHom = K) : g ∈ normalizer (K : Set G) := by
  refine Subgroup.mem_normalizer_iff.2 fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · rw [← h]; exact ⟨x, hx, rfl⟩
  · rw [← h] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    have : y = x := (MulAut.conj g).injective hxy
    exact this ▸ hy

theorem eam {G G' : Type*} [Group G] [Group G'] {p : ℕ} {E : Subgroup G} (hE : EA p E)
    (f : G →* G') : EA p (E.map f) := by
  constructor
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [← map_mul, ← map_mul, hE.1 a ha b hb]
  · rintro _ ⟨a, ha, rfl⟩
    rw [← map_pow, hE.2 a ha, map_one]

theorem nmap {G : Type*} [Group G] {M : Subgroup G} {F : Subgroup M} (hF : F.Normal) :
    M ≤ normalizer (F.map M.subtype : Set G) := by
  have h1 : ∀ m ∈ M, ∀ x ∈ F.map M.subtype, m * x * m⁻¹ ∈ F.map M.subtype := by
    rintro m hm _ ⟨x, hx, rfl⟩
    exact ⟨⟨m, hm⟩ * x * ⟨m, hm⟩⁻¹, hF.conj_mem x hx _, rfl⟩
  intro m hm
  refine Subgroup.mem_normalizer_iff.2 fun x => ⟨h1 m hm x, fun hx => ?_⟩
  have h2 := h1 m⁻¹ (M.inv_mem hm) _ hx
  have h3 : m⁻¹ * (m * x * m⁻¹) * m⁻¹⁻¹ = x := by group
  rwa [h3] at h2

theorem nilmap {G : Type*} [Group G] {M : Subgroup G} {F : Subgroup M} (hF : Group.IsNilpotent F) :
    Group.IsNilpotent (F.map M.subtype) :=
  Group.nilpotent_of_mulEquiv (F.equivMapOfInjective M.subtype M.subtype_injective)

theorem commap {G : Type*} [Group G] (K : Subgroup G) : (commutator K).map K.subtype = ⁅K, K⁆ := by
  rw [commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

variable {S : Type} [Group S] [Finite S]

/-- The local step: `p`-elements of `(L ∩ M)'` centralize the `p'`-elements of `F ∩ L`. -/
theorem Hyp.nine11 (H : Hyp S) {M L F : Subgroup S} (hM : IsCoatom M) (hL : IsCoatom L) (hLM : L ≠ M)
    (hFM : F ≤ M) (hMF : M ≤ normalizer (F : Set S)) (hF : Group.IsNilpotent F) {p k : ℕ}
    (hp : p.Prime) {x v : S} (hx : x ∈ ⁅L ⊓ M, L ⊓ M⁆) (hk : x ^ p ^ k = 1) (hv : v ∈ F)
    (hvL : v ∈ L) (hpv : ¬ p ∣ orderOf v) : x * v = v * x := by
  let G' := (L ⊓ M : Subgroup S)
  let K : Subgroup G' := F.subgroupOf G'
  have hKn : K.Normal := Subgroup.normal_subgroupOf_of_le_normalizer (inf_le_right.trans hMF)
  have hKnil : Group.IsNilpotent K := by
    let f : K →* F := MonoidHom.mk' (fun z => ⟨((z : G') : S), z.2⟩) fun a b => rfl
    have hf : Function.Injective f := fun a b h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : F => (z : S)) h))
    exact Group.nilpotent_of_mulEquiv (MonoidHom.ofInjective hf).symm
  have hGt : (L ⊓ M : Subgroup S) ≠ ⊤ := fun h => hM.1 (top_le_iff.1 (h ▸ inf_le_right))
  rw [← commap] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have h1 := triv G' (H.sol _ hGt) (H.odd.of_dvd_nat (Subgroup.card_subgroup_dvd_card _)) K hKn hKnil
    hp (by
      intro l E hl _ hEK hE
      by_contra hc
      rw [not_lt] at hc
      have hE' : E.map G'.subtype ≤ F := by
        rintro _ ⟨e, he, rfl⟩; exact hEK he
      have hcard : l ^ 3 ≤ Nat.card (E.map G'.subtype) := by
        rwa [Subgroup.card_map_of_injective G'.subtype_injective]
      obtain ⟨T, hT⟩ := H.nine4 hM hFM hMF hF hl hE' (eam hE _) hcard (eam hE _) hcard
      have h2 := hT.2.2 M hM (hE'.trans hFM)
      have h3 := hT.2.2 L hL ((Subgroup.map_subtype_le E).trans inf_le_left)
      exact hLM (h3.trans h2.symm)) hy (k := k) (Subtype.ext hk) ⟨v, hvL, hFM hv⟩ hv (by
      rwa [← Subgroup.orderOf_coe])
  exact congrArg Subtype.val h1

/-- The configuration of BG 9.5: `A` is a self-centralizing normal abelian subgroup of the Sylow
subgroup `P`, it contains `X` of order at least `p ^ 3`, and no such `X` is uniquely embedded. -/
structure Cfg {S : Type} [Group S] [Finite S] (p : ℕ) (P : Sylow p S) (A X : Subgroup S) : Prop where
  hp : p.Prime
  hAP : A ≤ P
  hPA : (P : Subgroup S) ≤ normalizer (A : Set S)
  hab : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a
  hself : (P : Subgroup S) ⊓ centralizer (A : Set S) ≤ A
  hXA : X ≤ A
  hX : EA p X
  hXc : p ^ 3 ≤ Nat.card X
  nb : ∀ F : Subgroup S, EA p F → p ^ 3 ≤ Nat.card F → ¬ ∃ M, UM F M

variable {p : ℕ} {P : Sylow p S} {A X : Subgroup S}

theorem Cfg.hAC (C : Cfg p P A X) : A ≤ centralizer (A : Set S) := fun a ha =>
  Subgroup.mem_centralizer_iff.2 fun b hb => C.hab b hb a ha

theorem Cfg.noB (C : Cfg p P A X) (H : Hyp S) {B : Subgroup S} (hBA : B ≤ A) (hB : EA p B)
    (hBc : p ^ 2 ≤ Nat.card B) {M : Subgroup S} : ¬ UM B M := fun h =>
  C.nb X C.hX C.hXc ⟨M, H.cent2 h C.hp C.hX
    ((Nat.pow_le_pow_right C.hp.pos (by norm_num)).trans C.hXc)
    fun l hl b hb => C.hab b (C.hXA hb) l (hBA hl)⟩

theorem Cfg.wit (C : Cfg p P A X) (H : Hyp S) {B : Subgroup S} (hBA : B ≤ A) (hB : EA p B)
    (hBc : p ^ 2 ≤ Nat.card B) {M : Subgroup S} (hM : IsCoatom M) :
    ∃ c ∈ B, ∃ L, IsCoatom L ∧ centralizer ({c} : Set S) ≤ L ∧ centralizer (A : Set S) ≤ L ∧
      L ≠ M := by
  by_contra hcon
  push Not at hcon
  refine C.noB H hBA hB hBc (H.unq hM C.hp hB hBc fun b hb hb1 => ?_)
  obtain ⟨L, hL, hbL⟩ := coat (H.cz hb1)
  have h1 := hcon b hb L hL hbL ((Subgroup.centralizer_le (by
    intro z hz; rw [Set.mem_singleton_iff.1 hz]; exact hBA hb)).trans hbL)
  exact h1 ▸ hbL

/-- `P₀ = [P, N(P)]` centralizes the `p'`-elements of `F(M)`. -/
theorem Cfg.c911 (C : Cfg p P A X) (H : Hyp S)
    (hNP : ∀ M : Subgroup S, IsCoatom M → centralizer (A : Set S) ≤ M →
      normalizer (P : Set S) ≤ M)
    (hXR : X ≤ normalizer ((⁅(P : Subgroup S), normalizer (P : Set S)⁆ : Subgroup S) : Set S))
    {M : Subgroup S} (hM : IsCoatom M) (hCM : centralizer (A : Set S) ≤ M) {F : Subgroup M}
    (hFn : F.Normal) (hFnil : Group.IsNilpotent F) {x : S}
    (hx : x ∈ ⁅(P : Subgroup S), normalizer (P : Set S)⁆) (hxP : x ∈ P) :
    ∀ v ∈ F, ¬ p ∣ orderOf v → x * v = v * x := by
  have hp := C.hp
  have hp1 := hp.one_lt
  set R : Subgroup S := ⁅(P : Subgroup S), normalizer (P : Set S)⁆ with hR
  have hRP : ∀ y ∈ R, ∃ k : ℕ, y ^ p ^ k = 1 := by
    intro y hy
    have h1 : R ≤ P := by
      rw [hR, Subgroup.commutator_comm]
      exact Subgroup.commutator_le.2 fun a ha b hb => by
        rw [commutatorElement_def]
        exact mul_mem ((Subgroup.mem_normalizer_iff.1 ha b).1 hb) (inv_mem hb)
    obtain ⟨k, hk⟩ := P.isPGroup' ⟨y, h1 hy⟩
    exact ⟨k, congrArg Subtype.val hk⟩
  -- reduce to the Sylow subgroups of `F`
  have hxM : x ∈ M := hNP M hM hCM (Subgroup.le_normalizer hxP)
  suffices h : ∀ v ∈ F, ¬ p ∣ orderOf v → (⟨x, hxM⟩ : M) * v = v * ⟨x, hxM⟩ from
    fun v hv hpv => congrArg Subtype.val (h v hv hpv)
  refine cop hp fun l hl hlp u hu huj => ?_
  obtain ⟨O, hO1, hO2, hO3, -, hO5⟩ := oq F hFn hFnil l hl
  let O' : Subgroup S := O.map M.subtype
  have hO'M : O' ≤ M := Subgroup.map_subtype_le _
  have hMO' : M ≤ normalizer (O' : Set S) := nmap hO1
  have hO'l : IsPGroup l O' := hO3.map _
  have hordl : ∀ v ∈ O', ¬ p ∣ orderOf v := by
    intro v hv hd
    obtain ⟨j, hj⟩ := hO'l ⟨v, hv⟩
    have h2 := hd.trans (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hj : v ^ l ^ j = 1))
    exact hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 (hp.dvd_of_dvd_pow h2)).symm
  have hO'c : ¬ p ∣ Nat.card O' := by
    have : Fact l.Prime := ⟨hl⟩
    obtain ⟨j, hj⟩ := IsPGroup.iff_card.1 hO'l
    rw [hj]
    exact fun hd => hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 (hp.dvd_of_dvd_pow hd)).symm
  have hO'nil : Group.IsNilpotent O' := by
    have : Fact l.Prime := ⟨hl⟩
    exact hO'l.isNilpotent
  have hXM : X ≤ M := C.hXA.trans (C.hAC.trans hCM)
  have hXH : X ≤ normalizer (centralizer (R : Set S) : Set S) := by
    intro a ha
    refine Subgroup.mem_normalizer_iff.2 fun z => ?_
    have key : ∀ a ∈ normalizer (R : Set S), ∀ z ∈ centralizer (R : Set S),
        a * z * a⁻¹ ∈ centralizer (R : Set S) := by
      intro a ha z hz
      refine Subgroup.mem_centralizer_iff.2 fun r hr => ?_
      have h1 : a⁻¹ * r * a ∈ R := by
        have := (Subgroup.mem_normalizer_iff.1 (inv_mem ha) r).1 hr
        rwa [inv_inv] at this
      have h2 := Subgroup.mem_centralizer_iff.1 hz _ h1
      calc r * (a * z * a⁻¹) = a * ((a⁻¹ * r * a) * z) * a⁻¹ := by group
        _ = a * (z * (a⁻¹ * r * a)) * a⁻¹ := by rw [h2]
        _ = _ := by group
    refine ⟨key a (hXR ha) z, fun hz => ?_⟩
    have h1 := key a⁻¹ (inv_mem (hXR ha)) _ hz
    have h2 : a⁻¹ * (a * z * a⁻¹) * a⁻¹⁻¹ = z := by group
    rwa [h2] at h1
  have hsolO : ∀ K : Subgroup S, K ≤ O' → Group.IsSolvable K := fun K hK =>
    H.sol K fun h => H.ntop_nil hO'nil (top_le_iff.1 (h ▸ hK))
  have hgoal : O' ≤ centralizer (R : Set S) := by
    obtain ⟨a₁, ha₁, a₂, ha₂, h12⟩ := pick hp C.hX (Z := ⊥) bot_le (by
      rw [Subgroup.card_bot, one_mul]
      exact (Nat.pow_le_pow_right hp.pos (by norm_num)).trans C.hXc)
    refine gen hp (C.hX.1 a₁ ha₁ a₂ ha₂) (C.hX.2 a₁ ha₁) (C.hX.2 a₂ ha₂) (hXH ha₁) (hXH ha₂) _ O' rfl
      (hsolO _ le_rfl) hO'c (hMO' (hXM ha₁)) (hMO' (hXM ha₂)) ?_
    intro i j hij z hz hza
    set a := a₁ ^ i * a₂ ^ j with ha
    have haX : a ∈ X := X.mul_mem (X.pow_mem ha₁ i) (X.pow_mem ha₂ j)
    have ha1 : a ≠ 1 := fun h => hij (h12 i j (Subgroup.mem_bot.2 h))
    have hZX : zpowers a ≤ X := Subgroup.zpowers_le.2 haX
    have hZc : Nat.card (zpowers a) ≤ p := by
      rw [Nat.card_zpowers]
      exact Nat.le_of_dvd hp.pos (orderOf_dvd_of_pow_eq_one (C.hX.2 a haX))
    obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ := pick hp C.hX hZX (by
      refine le_trans ?_ C.hXc
      calc Nat.card (zpowers a) * p ^ 2 ≤ p * p ^ 2 := Nat.mul_le_mul_right _ hZc
        _ = p ^ 3 := (pow_succ' p 2).symm)
    have hnC : ∀ b ∈ X, b ∈ normalizer ((O' ⊓ centralizer {a} : Subgroup S) : Set S) := by
      intro b hb
      have h1 : b ∈ centralizer ({a} : Set S) :=
        Subgroup.mem_centralizer_singleton_iff.2 (C.hX.1 b hb a haX)
      exact Subgroup.mem_normalizer_iff.2 fun w => and_congr
        (Subgroup.mem_normalizer_iff.1 (hMO' (hXM hb)) w)
        (Subgroup.mem_normalizer_iff.1 (Subgroup.le_normalizer h1) w)
    refine gen hp (C.hX.1 b₁ hb₁ b₂ hb₂) (C.hX.2 b₁ hb₁) (C.hX.2 b₂ hb₂) (hXH hb₁) (hXH hb₂) _
      (O' ⊓ centralizer {a}) rfl (hsolO _ inf_le_left)
      (fun hd => hO'c (hd.trans (Subgroup.card_dvd_of_le inf_le_left))) (hnC b₁ hb₁) (hnC b₂ hb₂) ?_
      ⟨hz, Subgroup.mem_centralizer_singleton_iff.2 hza.symm⟩
    intro i' j' hij' w hw hwb
    set b := b₁ ^ i' * b₂ ^ j' with hb
    have hbX : b ∈ X := X.mul_mem (X.pow_mem hb₁ i') (X.pow_mem hb₂ j')
    have hbZ : b ∉ zpowers a := fun h => hij' (hb12 i' j' h)
    have hcb : ∀ v ∈ zpowers a, v * b = b * v := fun v hv => C.hX.1 v (hZX hv) b hbX
    let B := adj (zpowers a) b hcb
    have hBX : B ≤ X := by
      rintro _ ⟨v, hv, i, rfl⟩
      exact X.mul_mem (hZX hv) (X.zpow_mem hbX i)
    have hBe : EA p B := sub_ea C.hX hBX
    have hBc : p ^ 2 ≤ Nat.card B := by
      have h1 : (⊥ : Subgroup S) < zpowers a := bot_lt_iff_ne_bot.2 fun h =>
        ha1 (Subgroup.zpowers_eq_bot.1 h)
      have h2 := lt_mul hp (sub_ea C.hX hZX) h1
      have h3 : zpowers a < B := lt_of_le_of_ne (adj_le hcb) fun h => hbZ (h ▸ mem_adj hcb)
      have h4 := lt_mul hp hBe h3
      rw [Subgroup.card_bot, one_mul] at h2
      nlinarith
    obtain ⟨c, hcB, L, hL, hcL, hAL, hLM⟩ := C.wit H (hBX.trans C.hXA) hBe hBc hM
    have hwL : w ∈ L := by
      refine hcL (Subgroup.mem_centralizer_singleton_iff.2 ?_)
      obtain ⟨v, hv, i, rfl⟩ := hcB
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hv
      have h1 : Commute w a := Subgroup.mem_centralizer_singleton_iff.1 hw.2
      have h2 : Commute w b := (show Commute b w from hwb).symm
      exact ((h1.zpow_right m).mul_right (h2.zpow_right i)).eq
    refine Subgroup.mem_centralizer_iff.2 fun r hr => ?_
    obtain ⟨k, hk⟩ := hRP r hr
    have hNLM : normalizer (P : Set S) ≤ L ⊓ M := le_inf (hNP L hL hAL) (hNP M hM hCM)
    exact H.nine11 hM hL hLM hO'M hMO' hO'nil hp
      (Subgroup.commutator_mono (Subgroup.le_normalizer.trans hNLM) hNLM hr) hk hw.1 hwL
      (hordl w hw.1)
  have h9 := Subgroup.mem_centralizer_iff.1 (hgoal ⟨u, hO5 u hu huj, rfl⟩) x hx
  exact Subtype.ext h9.symm

end Uq
end

section
open Subgroup
open scoped commutatorElement
namespace Uq
variable {S : Type} [Group S] [Finite S] {p : ℕ} {P : Sylow p S} {A X : Subgroup S}

/-- Maximal `A`-invariant `q`-subgroups. -/
def Om {S : Type} [Group S] (A : Subgroup S) (q : ℕ) (Q : Subgroup S) : Prop :=
  IsPGroup q Q ∧ A ≤ normalizer (Q : Set S) ∧
    ∀ T : Subgroup S, IsPGroup q T → A ≤ normalizer (T : Set S) → Q ≤ T → T = Q

theorem Om.above {q : ℕ} {T : Subgroup S} (h1 : IsPGroup q T) (h2 : A ≤ normalizer (T : Set S)) :
    ∃ Q, T ≤ Q ∧ Om A q Q := by
  obtain ⟨Q, hTQ, hQ⟩ := Finite.exists_le_maximal
    (p := fun T : Subgroup S => IsPGroup q T ∧ A ≤ normalizer (T : Set S)) (a := T) ⟨h1, h2⟩
  exact ⟨Q, hTQ, hQ.prop.1, hQ.prop.2, fun R h3 h4 h5 => le_antisymm (hQ.le_of_ge ⟨h3, h4⟩ h5) h5⟩

theorem conjinv {T : Subgroup S} {n : S} (hn : n ∈ normalizer (A : Set S))
    (h : A ≤ normalizer (T : Set S)) :
    A ≤ normalizer (T.map (MulAut.conj n).toMonoidHom : Set S) := by
  intro a ha
  refine mn ?_
  have h1 : n⁻¹ * a * n ∈ A := by
    have := (Subgroup.mem_normalizer_iff.1 (inv_mem hn) a).1 ha
    rwa [inv_inv] at this
  rw [mm, show a * n = n * (n⁻¹ * a * n) by group, ← mm, nm (h h1)]

theorem Om.conj {q : ℕ} {Q : Subgroup S} (hQ : Om A q Q) {n : S}
    (hn : n ∈ normalizer (A : Set S)) : Om A q (Q.map (MulAut.conj n).toMonoidHom) := by
  refine ⟨hQ.1.map _, conjinv hn hQ.2.1, fun T h1 h2 h3 => ?_⟩
  have h4 := hQ.2.2 (T.map (MulAut.conj n⁻¹).toMonoidHom) (h1.map _) (conjinv (inv_mem hn) h2) (by
    have := Subgroup.map_mono (f := (MulAut.conj n⁻¹).toMonoidHom) h3
    rwa [mm, inv_mul_cancel, m1] at this)
  rw [← h4, mm, mul_inv_cancel, m1]

theorem Cfg.tr (C : Cfg p P A X) (H : Hyp S) {q : ℕ} (hq : q.Prime) (hqp : q ≠ p)
    {Q R : Subgroup S} (hQ : Om A q Q) (hR : Om A q R) :
    ∃ k ∈ centralizer (A : Set S), Q.map (MulAut.conj k).toMonoidHom = R := by
  obtain ⟨K, hK, -, -, k, hk, h⟩ := H.ht p q P A X Q R C.hp hq hqp C.hAP C.hPA C.hab C.hself C.hXA
    C.hX.2 C.hXc hQ hR
  refine ⟨k, hK hk, ?_⟩
  ext x
  rw [h x]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have h1 : k⁻¹ * (k * y * k⁻¹) * k = y := by group
    change k⁻¹ * (k * y * k⁻¹) * k ∈ Q
    rwa [h1]
  · intro hx
    exact ⟨_, hx, by change k * (k⁻¹ * x * k) * k⁻¹ = x; group⟩

theorem cenle (A : Subgroup S) : centralizer (A : Set S) ≤ normalizer (A : Set S) := by
  intro c hc
  refine Subgroup.mem_normalizer_iff.2 fun a => ⟨fun ha => ?_, fun ha => ?_⟩
  · rw [← Subgroup.mem_centralizer_iff.1 hc a ha, mul_inv_cancel_right]; exact ha
  · have h1 := Subgroup.mem_centralizer_iff.1 hc _ ha
    have h2 : c * a * c⁻¹ = a := by
      have h3 : c * a = c * (c * a * c⁻¹) := by rw [← h1]; group
      exact (mul_left_cancel h3).symm
    rwa [h2] at ha

/-- `A` contains the `p`-elements of its centralizer. -/
theorem Cfg.pel (C : Cfg p P A X) {c : S} (hc : c ∈ centralizer (A : Set S)) {j : ℕ}
    (hj : c ^ p ^ j = 1) : c ∈ A := by
  have : Fact p.Prime := ⟨C.hp⟩
  obtain ⟨n, hn, h⟩ := into_syl C.hp P (normalizer (A : Set S)) (zpowers c) C.hPA
    (Subgroup.zpowers_le.2 (cenle A hc)) (zp hj)
  have h1 : n * c * n⁻¹ ∈ A := by
    refine C.hself ⟨h c (mem_zpowers c), Subgroup.mem_centralizer_iff.2 fun a ha => ?_⟩
    have h2 : n⁻¹ * a * n ∈ A := by
      have := (Subgroup.mem_normalizer_iff.1 (inv_mem hn) a).1 ha
      rwa [inv_inv] at this
    have h3 := Subgroup.mem_centralizer_iff.1 hc _ h2
    calc a * (n * c * n⁻¹) = n * ((n⁻¹ * a * n) * c) * n⁻¹ := by group
      _ = n * (c * (n⁻¹ * a * n)) * n⁻¹ := by rw [h3]
      _ = _ := by group
  exact (Subgroup.mem_normalizer_iff.1 hn c).2 h1

theorem Cfg.index (C : Cfg p P A X) : ¬ p ∣ (A.subgroupOf (centralizer (A : Set S))).index := by
  have : Fact p.Prime := ⟨C.hp⟩
  intro hd
  let Z := A.subgroupOf (centralizer (A : Set S))
  have hZ : Z.Normal := Subgroup.normal_subgroupOf_of_le_normalizer (cenle A)
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := centralizer (A : Set S) ⧸ Z) p hd
  induction z using QuotientGroup.induction_on with | H c => ?_
  have h1 : c ^ p ∈ Z := (QuotientGroup.eq_one_iff _).1 (by
    rw [QuotientGroup.mk_pow, ← hz, pow_orderOf_eq_one])
  have h2 : (c : S) ^ p ∈ A := h1
  obtain ⟨j, hj⟩ := P.isPGroup' ⟨_, C.hAP h2⟩
  have hj' : ((c : S) ^ p) ^ p ^ j = 1 := congrArg Subtype.val hj
  have h3 : (c : S) ∈ A := C.pel c.2 (j := j + 1) (by rw [pow_succ', pow_mul]; exact hj')
  have h4 : (c : centralizer (A : Set S) ⧸ Z) = 1 := (QuotientGroup.eq_one_iff _).2 h3
  rw [h4, orderOf_one] at hz
  exact C.hp.one_lt.ne hz

theorem Cfg.fixed (C : Cfg p P A X) (H : Hyp S) {q : ℕ} (hq : q.Prime) (hqp : q ≠ p)
    {Q : Subgroup S} (hQ : Om A q Q) :
    ∃ R, Om A q R ∧ (P : Subgroup S) ≤ normalizer (R : Set S) := by
  have : Fact p.Prime := ⟨C.hp⟩
  let i1 : MulAction S (Subgroup S) :=
    { smul := fun g K => K.map (MulAut.conj g).toMonoidHom
      one_smul := fun K => m1 K
      mul_smul := fun a b K => (mm K a b).symm }
  have hsm : ∀ (g : S) (K : Subgroup S), g • K = K.map (MulAut.conj g).toMonoidHom := fun _ _ => rfl
  let CA := centralizer (A : Set S)
  have horb : MulAction.orbit CA Q = {R | Om A q R} := by
    ext R
    constructor
    · rintro ⟨k, rfl⟩
      exact hQ.conj (cenle A k.2)
    · intro hR
      obtain ⟨k, hk, h⟩ := C.tr H hq hqp hQ hR
      exact ⟨⟨k, hk⟩, h⟩
  have hcard : ¬ p ∣ Nat.card {R // Om A q R} := by
    intro hd
    refine C.index ?_
    have h1 : A.subgroupOf CA ≤ MulAction.stabilizer CA Q := by
      intro a ha
      exact MulAction.mem_stabilizer_iff.2 (nm (hQ.2.1 (Subgroup.mem_subgroupOf.1 ha)))
    refine dvd_trans ?_ (Subgroup.index_dvd_of_le h1)
    rw [MulAction.index_stabilizer, horb]
    exact hd
  let i2 : MulAction P {R // Om A q R} :=
    { smul := fun g R => ⟨R.1.map (MulAut.conj (g : S)).toMonoidHom, R.2.conj (C.hPA g.2)⟩
      one_smul := fun R => Subtype.ext (m1 R.1)
      mul_smul := fun a b R => Subtype.ext (mm R.1 a b).symm }
  obtain ⟨R, hR⟩ := P.isPGroup'.nonempty_fixed_point_of_prime_not_dvd_card _ hcard
  exact ⟨R.1, R.2, fun g hg => mn (congrArg Subtype.val (hR ⟨g, hg⟩))⟩

theorem Cfg.npof (C : Cfg p P A X) (H : Hyp S) {q : ℕ} (hq : q.Prime) (hqp : q ≠ p)
    {Q M : Subgroup S} (hQ : Om A q Q) (hQM : normalizer (Q : Set S) ≤ M)
    (hCM : centralizer (A : Set S) ≤ M) : normalizer (P : Set S) ≤ M := by
  obtain ⟨R, hR, hPR⟩ := C.fixed H hq hqp hQ
  obtain ⟨k, hk, hkR⟩ := C.tr H hq hqp hQ hR
  intro g hg
  let R' := R.map (MulAut.conj g).toMonoidHom
  have hAR' : A ≤ normalizer (R' : Set S) := by
    intro a ha
    refine mn ?_
    have h1 : g⁻¹ * a * g ∈ P := by
      have := (Subgroup.mem_normalizer_iff.1 (inv_mem hg) a).1 (C.hAP ha)
      rwa [inv_inv] at this
    change (R.map _).map _ = R.map _
    rw [mm, show a * g = g * (g⁻¹ * a * g) by group, ← mm, nm (hPR h1)]
  obtain ⟨T, hT, hTm⟩ := Om.above (A := A) (hR.1.map (MulAut.conj g).toMonoidHom) hAR'
  obtain ⟨k', hk', hkT⟩ := C.tr H hq hqp hR hTm
  have h2 : R' = T := Subgroup.eq_of_le_of_card_ge hT (by
    rw [← hkT, conj_card]; exact (conj_card R g).ge)
  -- `R' = R ^ k'`
  have h3 : k'⁻¹ * g ∈ normalizer (R : Set S) := by
    refine mn ?_
    rw [← mm]
    change R'.map _ = R
    rw [h2, ← hkT, mm, inv_mul_cancel, m1]
  have h4 : k⁻¹ * (k'⁻¹ * g) * k ∈ normalizer (Q : Set S) := by
    refine mn ?_
    rw [← mm, hkR, ← mm, nm h3, ← hkR, mm, inv_mul_cancel, m1]
  have h5 := M.mul_mem (M.mul_mem (M.mul_mem (hCM hk') (hCM hk)) (hQM h4)) (M.inv_mem (hCM hk))
  have h6 : k' * k * (k⁻¹ * (k'⁻¹ * g) * k) * k⁻¹ = g := by group
  rwa [h6] at h5

theorem Cfg.Xne (C : Cfg p P A X) : X ≠ ⊥ := ea_ne C.hp three_ne_zero C.hXc

/-- A subgroup of rank at least three in the Fitting subgroup. -/
theorem Cfg.high (C : Cfg p P A X) (H : Hyp S) {M : Subgroup S} (hM : IsCoatom M) {F : Subgroup M}
    (hFn : F.Normal) (hFnil : Group.IsNilpotent F) {l : ℕ} (hl : l.Prime) {E : Subgroup M}
    (hEF : E ≤ F) (hE : EA l E) (hEc : l ^ 3 ≤ Nat.card E) :
    l ≠ p ∧ UM (E.map M.subtype) M := by
  have hc : l ^ 3 ≤ Nat.card (E.map M.subtype) := by
    rwa [Subgroup.card_map_of_injective M.subtype_injective]
  obtain ⟨T, hT⟩ := H.nine4 hM (Subgroup.map_subtype_le F) (nmap hFn) (nilmap hFnil) hl
    (Subgroup.map_mono hEF) (eam hE _) hc (eam hE M.subtype) hc
  have h1 := hT.2.2 M hM (Subgroup.map_subtype_le E)
  refine ⟨?_, h1 ▸ hT⟩
  rintro rfl
  exact C.nb _ (eam hE _) hc ⟨T, hT⟩

theorem Cfg.np (C : Cfg p P A X) (H : Hyp S) {M : Subgroup S} (hM : IsCoatom M)
    (hCM : centralizer (A : Set S) ≤ M) : normalizer (P : Set S) ≤ M := by
  have hp := C.hp
  have : Fact p.Prime := ⟨hp⟩
  have hAM : A ≤ M := C.hAC.trans hCM
  have hXM : X ≤ M := C.hXA.trans hAM
  have hoddM : Odd (Nat.card M) := H.odd.of_dvd_nat (Subgroup.card_subgroup_dvd_card _)
  obtain ⟨F, hFn, hFnil, hFmax⟩ := fit M
  by_cases hr : ∀ (l : ℕ) (E : Subgroup M), l.Prime → E ≤ F → EA l E → Nat.card E < l ^ 3
  · have hcF := Fit57.five7 M hoddM (H.sol M hM.1) F hFn hFnil hFmax
      fun l E h1 h2 h3 h4 => hr l E h1 h2 ⟨h3, h4⟩
    have hnt : Nontrivial M := by
      obtain ⟨x, hx⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 C.Xne
      exact ⟨⟨⟨x, hXM x.2⟩, 1, fun h => hx (Subtype.ext (congrArg (fun z : M => (z : S)) h))⟩⟩
    obtain ⟨q, hq, hqd, Q, hQn⟩ := low M hnt hoddM F hFn hFnil hcF hr
    have : Fact q.Prime := ⟨hq⟩
    have hQun : ∀ x ∈ M, (∃ j : ℕ, x ^ q ^ j = 1) → x ∈ (Q : Subgroup M).map M.subtype := by
      rintro x hx ⟨j, hj⟩
      obtain ⟨Q', hQ'⟩ := (zp (l := q) (u := (⟨x, hx⟩ : M)) (j := j) (Subtype.ext hj)).exists_le_sylow
      have h2 : Q' = Q := by
        have := Q.unique_of_normal hQn
        exact Subsingleton.elim _ _
      exact ⟨⟨x, hx⟩, h2 ▸ hQ' (mem_zpowers _), rfl⟩
    have hQnil : Group.IsNilpotent (Q : Subgroup M) := Q.isPGroup'.isNilpotent
    set Q0 := (Q : Subgroup M).map M.subtype with hQ0
    have hQ0M : Q0 ≤ M := Subgroup.map_subtype_le _
    have hMQ0 : M ≤ normalizer (Q0 : Set S) := nmap hQn
    have hQ0q : IsPGroup q Q0 := Q.isPGroup'.map _
    have hqp : q ≠ p := by
      rintro rfl
      have hXQ : X ≤ Q0 := fun x hx => hQun x (hXM hx) ⟨1, by rw [pow_one]; exact C.hX.2 x hx⟩
      exact C.nb X C.hX C.hXc (H.nine4 hM hQ0M hMQ0 (nilmap hQnil) hq hXQ C.hX C.hXc C.hX C.hXc)
    have hQ0b : Q0 ≠ ⊥ := by
      intro h
      have h1 := Q.ne_bot_of_dvd_card hqd
      exact h1 ((Subgroup.map_eq_bot_iff_of_injective _ M.subtype_injective).1 h)
    have hNQ : normalizer (Q0 : Set S) = M := by
      by_contra hne
      exact H.nz hQ0b (H.ntop_p hq hQ0q) (hM.2 _ (lt_of_le_of_ne hMQ0 (Ne.symm hne)))
    refine C.npof H hq hqp (Q := Q0) ⟨hQ0q, hAM.trans hMQ0, fun T hT hAT hQT => ?_⟩ hNQ.le hCM
    by_contra hne
    have hTn : Group.IsNilpotent T := hT.isNilpotent
    have h1 : Q0.subgroupOf T < ⊤ := lt_top_iff_ne_top.2 fun h =>
      hne (le_antisymm (Subgroup.subgroupOf_eq_top.1 h) hQT)
    obtain ⟨y, hy, hyQ⟩ := Set.exists_of_ssubset (Group.normalizerCondition_of_isNilpotent _ h1)
    refine hyQ (Subgroup.mem_subgroupOf.2 (hQun y ?_ ?_))
    · rw [← hNQ]
      refine Subgroup.mem_normalizer_iff.2 fun z => ⟨fun hz => ?_, fun hz => ?_⟩
      · exact (Subgroup.mem_normalizer_iff.1 hy ⟨z, hQT hz⟩).1 hz
      · have hzT : z ∈ T := by
          have h2 := T.mul_mem (T.mul_mem (T.inv_mem y.2) (hQT hz)) y.2
          have h3 : (y : S)⁻¹ * (y * z * (y : S)⁻¹) * y = z := by group
          rwa [h3] at h2
        exact (Subgroup.mem_normalizer_iff.1 hy ⟨z, hzT⟩).2 hz
    · obtain ⟨j, hj⟩ := hT y
      exact ⟨j, congrArg Subtype.val hj⟩
  · push Not at hr
    obtain ⟨l, E, hl, hEF, hE, hEc⟩ := hr
    obtain ⟨hlp, hU⟩ := C.high H hM hFn hFnil hl hEF hE hEc
    obtain ⟨O, hO1, hO2, hO3, -, hO5⟩ := oq F hFn hFnil l hl
    have hEO : E ≤ O := fun e he => hO5 e (hEF he) ⟨1, by rw [pow_one]; exact hE.2 e he⟩
    obtain ⟨Q, hOQ, hQ⟩ := Om.above (A := A) (hO3.map M.subtype) (hAM.trans (nmap hO1))
    have hEQ : E.map M.subtype ≤ Q := (Subgroup.map_mono hEO).trans hOQ
    have hQt := H.ntop_p hl hQ.1
    have hQb : Q ≠ ⊥ := fun h => ea_ne (E := E.map M.subtype) hl three_ne_zero (by
      rwa [Subgroup.card_map_of_injective M.subtype_injective]) (le_bot_iff.1 (h ▸ hEQ))
    exact C.npof H hl hlp hQ (hU.up (hEQ.trans Subgroup.le_normalizer) (H.nz hQb hQt)).1 hCM

theorem Hyp.p0ne (H : Hyp S) {p : ℕ} (hp : p.Prime) (P : Sylow p S) (hd : p ∣ Nat.card S) :
    ⁅(P : Subgroup S), normalizer (P : Set S)⁆ ≠ ⊥ := by
  intro h
  have : Fact p.Prime := ⟨hp⟩
  have hP : normalizer (P : Set S) ≤ centralizer (P : Set S) := by
    rw [Subgroup.commutator_comm] at h
    exact Subgroup.commutator_eq_bot_iff_le_centralizer.1 h
  have hc := MonoidHom.ker_transferSylow_isComplement' P hP
  have hdP : p ∣ Nat.card P := P.dvd_card_of_dvd_card hd
  rcases H.smp _ (inferInstance : (MonoidHom.transferSylow P hP).ker.Normal) with hb | ht
  · rw [hb, Subgroup.isComplement'_bot_left] at hc
    exact H.ntop_p hp P.isPGroup' hc
  · rw [ht, Subgroup.isComplement'_top_left] at hc
    have h1 : Nat.card (P : Subgroup S) = 1 := by rw [hc, Subgroup.card_bot]
    rw [show Nat.card P = 1 from h1] at hdP
    exact hp.one_lt.ne' (Nat.dvd_one.1 hdP)

/-- BG 9.5, final contradiction. -/
theorem Cfg.false (C : Cfg p P A X) (H : Hyp S) : False := by
  have hp := C.hp
  have : Fact p.Prime := ⟨hp⟩
  have hd : p ∣ Nat.card S := (ea_dvd hp C.hX three_ne_zero C.hXc).trans
    (Subgroup.card_subgroup_dvd_card X)
  set R : Subgroup S := ⁅(P : Subgroup S), normalizer (P : Set S)⁆ with hR
  have hRb : R ≠ ⊥ := H.p0ne hp P hd
  have hRP : R ≤ P := by
    rw [hR, Subgroup.commutator_comm]
    exact Subgroup.commutator_le.2 fun a ha b hb => by
      rw [commutatorElement_def]
      exact mul_mem ((Subgroup.mem_normalizer_iff.1 ha b).1 hb) (inv_mem hb)
  have hRt : normalizer (R : Set S) ≠ ⊤ := H.nz hRb fun h =>
    H.ntop_p hp P.isPGroup' (top_le_iff.1 (h ▸ hRP))
  have hNR : normalizer (P : Set S) ≤ normalizer (R : Set S) := by
    intro g hg
    refine mn ?_
    rw [hR, Subgroup.map_commutator, nm hg, nm (Subgroup.le_normalizer hg)]
  have hPR : (P : Subgroup S) ≤ normalizer (R : Set S) := Subgroup.le_normalizer.trans hNR
  have hXR : X ≤ normalizer (R : Set S) := (C.hXA.trans C.hAP).trans hPR
  have key : ∀ M : Subgroup S, IsCoatom M → centralizer (A : Set S) ≤ M →
      UM (normalizer (R : Set S)) M := by
    intro M hM hCM
    have hNM := C.np H hM hCM
    have hPM : (P : Subgroup S) ≤ M := Subgroup.le_normalizer.trans hNM
    obtain ⟨F, hFn, hFnil, hFmax⟩ := fit M
    have h911 : ∀ x ∈ R, ∀ v ∈ F, ¬ p ∣ orderOf v → x * v = v * x := fun x hx =>
      C.c911 H (fun M hM hCM => C.np H hM hCM) hXR hM hCM hFn hFnil hx (hRP hx)
    by_cases hr : ∀ (l : ℕ) (E : Subgroup M), l.Prime → E ≤ F → EA l E → Nat.card E < l ^ 3
    · have hcF := Fit57.five7 M (H.odd.of_dvd_nat (Subgroup.card_subgroup_dvd_card _))
        (H.sol M hM.1) F hFn hFnil hFmax fun l E h1 h2 h3 h4 => hr l E h1 h2 ⟨h3, h4⟩
      have h1 : (normalizer (R : Set S)).subgroupOf M = ⊤ := by
        refine fratt hp (P.subtype hPM) F hFn hFnil hcF _ ?_ ?_
        · intro g hg
          refine Subgroup.mem_subgroupOf.2 (hNR ?_)
          refine Subgroup.mem_normalizer_iff.2 fun z => ⟨fun hz => ?_, fun hz => ?_⟩
          · exact (Subgroup.mem_normalizer_iff.1 hg ⟨z, hPM hz⟩).1 hz
          · have hzM : z ∈ M := by
              have h2 := M.mul_mem (M.mul_mem (M.inv_mem g.2) (hPM hz)) g.2
              have h3 : (g : S)⁻¹ * (g * z * (g : S)⁻¹) * g = z := by group
              rwa [h3] at h2
            exact (Subgroup.mem_normalizer_iff.1 hg ⟨z, hzM⟩).2 hz
        · intro v hv hpv
          refine Subgroup.mem_subgroupOf.2 (Subgroup.centralizer_le_normalizer _ ?_)
          exact Subgroup.mem_centralizer_iff.2 fun x hx => h911 x hx v hv hpv
      have h2 : normalizer (R : Set S) = M := by
        by_contra hne
        exact hRt (hM.2 _ (lt_of_le_of_ne (Subgroup.subgroupOf_eq_top.1 h1) (Ne.symm hne)))
      rw [h2]
      exact ⟨hM, le_rfl, fun L hL hML => by
        by_contra hne
        exact hL.1 (hM.2 _ (lt_of_le_of_ne hML (Ne.symm hne)))⟩
    · push Not at hr
      obtain ⟨l, E, hl, hEF, hE, hEc⟩ := hr
      obtain ⟨hlp, hU⟩ := C.high H hM hFn hFnil hl hEF hE hEc
      refine (hU.up ?_ hRt).2
      rintro _ ⟨e, he, rfl⟩
      refine Subgroup.centralizer_le_normalizer _ (Subgroup.mem_centralizer_iff.2 fun x hx => ?_)
      refine h911 x hx e (hEF he) fun hde => hlp ?_
      exact ((Nat.prime_dvd_prime_iff_eq hp hl).1
        (hde.trans (orderOf_dvd_of_pow_eq_one (hE.2 e he)))).symm
  have hXc2 : p ^ 2 ≤ Nat.card X := (Nat.pow_le_pow_right hp.pos (by norm_num)).trans C.hXc
  have hCt : centralizer (A : Set S) ≠ ⊤ := by
    obtain ⟨x, hx⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 C.Xne
    intro h
    refine H.cz (x := (x : S)) (fun h => hx (Subtype.ext h)) (top_le_iff.1 (h ▸ ?_))
    exact Subgroup.centralizer_le (by
      intro z hz; rw [Set.mem_singleton_iff.1 hz]; exact C.hXA x.2)
  obtain ⟨M, hM, hCM⟩ := coat hCt
  obtain ⟨c, -, L, hL, -, hAL, hLM⟩ := C.wit H C.hXA C.hX hXc2 hM
  exact hLM ((key M hM hCM).2.2 L hL (key L hL hAL).2.1)

/-- BG 9.5 and 9.3: elementary abelian subgroups of order at least `p ^ 3` are uniquely embedded. -/
theorem Hyp.nine5 (H : Hyp S) {p : ℕ} (hp : p.Prime) {E : Subgroup S} (hE : EA p E)
    (hEc : p ^ 3 ≤ Nat.card E) : ∃ M, UM E M := by
  by_contra hbad
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, hEP⟩ := (ea_pg hE).exists_le_sylow
  have hp2 : p ≠ 2 := H.p2 ((ea_dvd hp hE three_ne_zero hEc).trans
    (Subgroup.card_subgroup_dvd_card E))
  obtain ⟨-, A, X, hAn, hab, hself, hXA, hX, hXc⟩ := scn hp hp2 P.isPGroup' (E.subgroupOf P)
    ⟨fun a ha b hb => Subtype.ext (hE.1 _ (Subgroup.mem_subgroupOf.1 ha) _
      (Subgroup.mem_subgroupOf.1 hb)), fun a ha => Subtype.ext (hE.2 _
      (Subgroup.mem_subgroupOf.1 ha))⟩
    (by rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hEP).toEquiv]; exact hEc)
  refine Cfg.false (p := p) (P := P) (A := A.map (P : Subgroup S).subtype)
    (X := X.map (P : Subgroup S).subtype) ⟨hp, Subgroup.map_subtype_le _, nmap hAn, ?_, ?_,
      Subgroup.map_mono hXA, eam hX _, ?_, fun F hF hFc hU => hbad (H.chain hp hF hFc hE hEc hU)⟩ H
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact congrArg Subtype.val (hab a ha b hb)
  · rintro x ⟨hxP, hx⟩
    refine ⟨⟨x, hxP⟩, hself _ fun a ha => Subtype.ext ?_, rfl⟩
    exact Subgroup.mem_centralizer_iff.1 hx a ⟨a, ha, rfl⟩
  · rwa [Subgroup.card_map_of_injective (P : Subgroup S).subtype_injective]

/-- The uniqueness theorem. -/
theorem Hyp.uniq (H : Hyp S) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {E B : Subgroup S}
    (hE : EA p E) (hEc : p ^ 3 ≤ Nat.card E) (hB : EA q B) (hBc : q ^ 2 ≤ Nat.card B)
    (hc : E ≤ centralizer (B : Set S)) : ∃ M, UM B M := by
  obtain ⟨M, hM⟩ := H.nine5 hp hE hEc
  exact ⟨M, H.cent2 hM hq hB hBc fun l hl b hb => Subgroup.mem_centralizer_iff.1 (hc hl) b hb⟩

end Uq
end

open Subgroup

theorem final :
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Odd (Nat.card S) → (∀ K : Subgroup S, K ≠
  ⊤ → Group.IsSolvable K) → (∃ a b : S, a * b ≠ b * a) → (∀ (p q : ℕ) (P : Sylow p S) (A E Q R :
  Subgroup S), p.Prime → q.Prime → q ≠ p → A ≤ P → P ≤ normalizer (A : Set S) → (∀ a ∈ A, ∀ b ∈
  A, a * b = b * a) → P.1 ⊓ centralizer A ≤ A → E ≤ A → (∀ e ∈ E, e ^ p = 1) → p ^ 3 ≤ Nat.card
  E → (IsPGroup q Q ∧ A ≤ normalizer Q ∧ ∀ T : Subgroup S, IsPGroup q T → A ≤ normalizer T → Q ≤
  T → T = Q) → (IsPGroup q R ∧ A ≤ normalizer R ∧ ∀ T : Subgroup S, IsPGroup q T → A ≤
  normalizer T → R ≤ T → T = R) → ∃ K : Subgroup S, K ≤ centralizer (A : Set S) ∧ centralizer (A
  : Set S) ≤ normalizer (K : Set S) ∧ ¬ p ∣ Nat.card K ∧ ∃ k ∈ K, ∀ x, x ∈ R ↔ k⁻¹ * x * k ∈ Q)
  → (∀ (M N : Subgroup S) (p : ℕ) (E : Subgroup S), IsCoatom M → N ≤ M → M ≤ normalizer N →
  Group.IsNilpotent N → p.Prime → E ≤ N → (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) → (∀ a ∈ E, a ^ p =
  1) → p ^ 3 ≤ Nat.card E → ∃ U D : Subgroup S, (∃! L : Subgroup S, IsCoatom L ∧ U ≤ L) ∧ (∀ a ∈
  D, ∀ b ∈ D, a * b = b * a) ∧ (∀ a ∈ D, a ^ p = 1) ∧ p ^ 3 ≤ Nat.card D ∧ ∀ u ∈ U, ∀ d ∈ D, d *
  u = u * d) → (∀ (M : Subgroup S) (p : ℕ) (B : Subgroup S), IsCoatom M → p.Prime → B ≤ M → (∀ a
  ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ a ∈ B, a ^ p = 1) → p ^ 2 ≤ Nat.card B → (∀ K : Subgroup S,
  B ≤ normalizer K → ¬ p ∣ Nat.card K → K ≤ M) → ∃! L : Subgroup S, IsCoatom L ∧ B ≤ L) → ∀ (p q
  : ℕ) (A B : Subgroup S), p.Prime → q.Prime → (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → (∀ a ∈ A, a ^
  p = 1) → p ^ 3 ≤ Nat.card A → (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ b ∈ B, b ^ q = 1) → q ^ 2
  ≤ Nat.card B → A ≤ centralizer B → ∃! M : Subgroup S, IsCoatom M ∧ B ≤ M := by
  intro S _ _ _ hodd hsol hnc ht h81 h91
  have um : ∀ K : Subgroup S, (∃! M : Subgroup S, IsCoatom M ∧ K ≤ M) → ∃ M, Uq.UM K M := by
    rintro K ⟨M, hM, hu⟩
    exact ⟨M, hM.1, hM.2, fun L hL hKL => hu L ⟨hL, hKL⟩⟩
  have H : Uq.Hyp S :=
    { odd := hodd
      smp := fun N hN => hN.eq_bot_or_eq_top
      sol := hsol
      ns := fun h => by
        obtain ⟨a, b, hab⟩ := hnc
        exact hab (IsSimpleGroup.comm_iff_isSolvable.2 h a b)
      h81 := fun M N p E a1 a2 a3 a4 a5 a6 a7 a8 => by
        obtain ⟨U, D, b5, b6, b7, b8, b9⟩ :=
          h81 M N p E a1 a2 a3 a4 a5 a6 a7.1 a7.2 a8
        obtain ⟨L, hL⟩ := um U b5
        exact ⟨U, D, L, hL, ⟨b6, b7⟩, b8, b9⟩
      h91 := fun M p B hM hp hBM hB hBc hK => by
        obtain ⟨L, hL⟩ := um B (h91 M p B hM hp hBM hB.1 hB.2 hBc hK)
        rw [hL.2.2 M hM hBM]
        exact hL
      ht := ht }
  intro p q A B hp hq hA hA2 hAc hB hB2 hBc hAB
  obtain ⟨M, hM⟩ := H.uniq hp hq ⟨hA, hA2⟩ hAc ⟨hB, hB2⟩ hBc hAB
  exact ⟨M, ⟨hM.1, hM.2.1⟩, fun L hL => hM.2.2 L hL.1 hL.2⟩

end Unq

theorem OMA.solution : OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := Unq.final
