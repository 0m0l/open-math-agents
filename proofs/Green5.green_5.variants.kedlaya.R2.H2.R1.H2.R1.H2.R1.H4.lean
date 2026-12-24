import OMAReductions.R_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Lemma 9.5 of Bender and Glauberman (Local Analysis for the Odd Order Theorem)

`A` is a self-centralizing normal abelian subgroup of a Sylow `p`-subgroup `P`, with an elementary
abelian subgroup `E` of order at least `p ^ 3`. Then `A` is in only one maximal subgroup.

1. `six`: each maximal `M` over `A` contains the normalizer of a maximal `A`-invariant `q`-subgroup.
   Then the transitivity theorem gives `N(P) ≤ M` if `C(A) ≤ M` (`np_le`).
2. `cen`: `P0 = [P, N(P)]` centralizes the `q`-part of the Fitting subgroup of `M` for `q ≠ p`.
3. In `lemma95`, `key`: `M` is the only maximal subgroup over `N(P0)`. This is a contradiction,
   because two different maximal subgroups contain `C(A)`.
-/

-- Credit: @bigdegenenergy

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
def res {A D : Type*} [Group A] [Group D] (θ : A →* MulAut D) (K : Subgroup D)
    (h : ∀ a, ∀ y ∈ K, θ a y ∈ K) : A →* MulAut K :=
  MonoidHom.mk' (fun a =>
    { toFun := fun y => ⟨θ a y, h a y y.2⟩
      invFun := fun y => ⟨θ a⁻¹ y, h a⁻¹ y y.2⟩
      left_inv := fun y => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp)
      map_mul' := fun y z => Subtype.ext (by simp) })
    fun a b => MulEquiv.ext fun y => Subtype.ext (by
      change θ (a * b) y = θ a (θ b y)
      rw [map_mul]; rfl)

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
    have hpw : ∀ (k : ℕ) (x : K), (((res θ K hinv g ^ k) x : K) : D) = (θ g ^ k) x := by
      intro k
      induction k with
      | zero => intro x; simp
      | succ k ihk =>
        intro x
        rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply, ← ihk]; rfl
    have h1 := ih _ hlt K rfl (hD.to_subgroup K) (by
      intro E h1 h2 h3
      refine hE (E.map K.subtype) ?_ ?_ ?_
      · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        exact congrArg Subtype.val (h1 a ha b hb)
      · rintro _ ⟨a, ha, rfl⟩
        exact congrArg Subtype.val (h2 a ha)
      · rw [Subgroup.card_map_of_injective K.subtype_injective, h3]) (res θ K hinv) g hg (by
      ext x
      rw [hpw, hφ]; rfl)
    intro x hx
    exact congrArg (fun f : MulAut K => ((f ⟨x, hx⟩ : K) : D)) h1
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
namespace Uniq9

/-- A coset of a subgroup of order prime to `p` that is invariant under an element `b` with
`b ^ p = 1` contains an element that commutes with `b`. -/
theorem fix_coset {S : Type*} [Group S] [Finite S] {p : ℕ} (hp : p.Prime) {b w : S}
    (hb : b ^ p = 1) (Q : Subgroup S) (hQ : ∀ x ∈ Q, b * x * b⁻¹ ∈ Q) (hpQ : ¬ p ∣ Nat.card Q)
    (hw : w⁻¹ * (b * w * b⁻¹) ∈ Q) : ∃ x, w⁻¹ * x ∈ Q ∧ b * x = x * b := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let X := {x : S // w⁻¹ * x ∈ Q}
  let _ : Fintype X := Fintype.ofFinite X
  have hf : ∀ x : S, w⁻¹ * x ∈ Q → w⁻¹ * (b * x * b⁻¹) ∈ Q := by
    intro x hx
    have h1 := Q.mul_mem hw (hQ _ hx)
    have h2 : w⁻¹ * (b * w * b⁻¹) * (b * (w⁻¹ * x) * b⁻¹) = w⁻¹ * (b * x * b⁻¹) := by group
    rwa [h2] at h1
  let f : X → X := fun x => ⟨b * x * b⁻¹, hf x x.2⟩
  have hinj : Function.Injective f := by
    intro x y h
    have h1 : b * (x : S) * b⁻¹ = b * y * b⁻¹ := congrArg Subtype.val h
    exact Subtype.ext (mul_left_cancel (mul_right_cancel h1))
  let σ : Equiv.Perm X := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj)
  have hs : ∀ (n : ℕ) (x : X), (((σ ^ n) x : X) : S) = b ^ n * x * (b ^ n)⁻¹ := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply]
      change b * ((σ ^ n) x : X) * b⁻¹ = _
      rw [ih, pow_succ' b]; group
  have hσ : σ ^ p ^ 1 = 1 := by
    ext x
    rw [pow_one, hs, hb]; simp
  have hc : ¬ p ∣ Fintype.card X := by
    rw [← Nat.card_eq_fintype_card]
    have e : X ≃ Q :=
      { toFun := fun x => ⟨w⁻¹ * x, x.2⟩
        invFun := fun y => ⟨w * y, by simp⟩
        left_inv := fun x => Subtype.ext (by simp)
        right_inv := fun y => Subtype.ext (by simp) }
    rwa [Nat.card_congr e]
  obtain ⟨x, hx⟩ := Equiv.Perm.exists_fixed_point_of_prime hc hσ
  refine ⟨x, x.2, ?_⟩
  have h1 : b * (x : S) * b⁻¹ = x := congrArg Subtype.val hx
  exact mul_inv_eq_iff_eq_mul.1 h1

/-- **Coprime generation.** A noncyclic elementary abelian `p`-group `B` acts on a solvable group
`K` of order prime to `p`. If `M` contains `B` and the centralizer in `K` of each nontrivial element
of `B`, then `M` contains `K`. -/
theorem gen {S : Type*} [Group S] [Finite S] {p : ℕ} (hp : p.Prime) (B M : Subgroup S)
    (hBc : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a) (hBp : ∀ a ∈ B, a ^ p = 1) (hB : p ^ 2 ≤ Nat.card B)
    (hBM : B ≤ M) : ∀ (n : ℕ) (K : Subgroup S), Nat.card K = n → Group.IsSolvable K →
      (∀ b ∈ B, ∀ k ∈ K, b * k * b⁻¹ ∈ K) → ¬ p ∣ Nat.card K →
      (∀ b ∈ B, b ≠ 1 → ∀ k ∈ K, b * k = k * b → k ∈ M) → K ≤ M := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
  intro K hn hsol hBK hpK hc
  by_contra hKM
  have hKb : K ≠ ⊥ := by rintro rfl; exact hKM bot_le
  have hnt : Nontrivial K := (Subgroup.nontrivial_iff_ne_bot K).2 hKb
  have hlt : ⁅K, K⁆ < K := by
    have h1 := Group.IsSolvable.commutator_lt_top_of_nontrivial K
    have h2 : (commutator K).map K.subtype = ⁅K, K⁆ := Subgroup.map_subtype_commutator K
    refine lt_of_le_of_ne ?_ fun h => ?_
    · rw [← h2]; exact Subgroup.map_subtype_le _
    · refine h1.ne (Subgroup.map_injective K.subtype_injective ?_)
      rw [h2, h, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  have hKK : ⁅K, K⁆ ≤ M := by
    refine ih (Nat.card (⁅K, K⁆ : Subgroup S)) ?_ ⁅K, K⁆ rfl ?_ ?_ ?_ fun b hb hb1 k hk => hc b hb hb1 k (hlt.le hk)
    · rw [← hn]
      refine lt_of_le_of_ne (Subgroup.card_le_of_le hlt.le) fun h => hlt.ne ?_
      exact Subgroup.eq_of_le_of_card_ge hlt.le h.ge
    · have := hsol
      exact Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hlt.le)
    · intro b hb k hk
      have h1 : ⁅K, K⁆ ≤ (⁅K, K⁆).comap (MulAut.conj b).toMonoidHom := by
        rw [Subgroup.commutator_le]
        intro x hx y hy
        rw [Subgroup.mem_comap, map_commutatorElement]
        exact Subgroup.commutator_mem_commutator (hBK b hb x hx) (hBK b hb y hy)
      exact h1 hk
    · exact fun h => hpK (h.trans (Subgroup.card_dvd_of_le hlt.le))
  let Q : Subgroup S := K ⊓ M
  have hQB : ∀ b ∈ B, ∀ x ∈ Q, b * x * b⁻¹ ∈ Q := fun b hb x hx =>
    ⟨hBK b hb x hx.1, M.mul_mem (M.mul_mem (hBM hb) hx.2) (M.inv_mem (hBM hb))⟩
  have hpQ : ¬ p ∣ Nat.card Q := fun h => hpK (h.trans (Subgroup.card_dvd_of_le inf_le_left))
  have hQK : ∀ x ∈ K, ∀ y ∈ K, x * y * x⁻¹ * y⁻¹ ∈ Q := fun x hx y hy =>
    ⟨K.mul_mem (K.mul_mem (K.mul_mem hx hy) (K.inv_mem hx)) (K.inv_mem hy),
      hKK (Subgroup.commutator_mem_commutator hx hy)⟩
  let Q' : Subgroup K := Q.subgroupOf K
  have hQn : Q'.Normal := ⟨fun x hx g => by
    have h1 := Q.mul_mem (hQK g g.2 x x.2) (Subgroup.mem_subgroupOf.1 hx)
    rw [inv_mul_cancel_right] at h1
    exact Subgroup.mem_subgroupOf.2 h1⟩
  let _ : CommGroup (K ⧸ Q') :=
    { (inferInstance : Group (K ⧸ Q')) with
      mul_comm := by
        intro a b
        induction a using QuotientGroup.induction_on with | H a => ?_
        induction b using QuotientGroup.induction_on with | H b => ?_
        change ((a * b : K) : K ⧸ Q') = ((b * a : K) : K ⧸ Q')
        rw [QuotientGroup.eq]
        refine Subgroup.mem_subgroupOf.2 ?_
        have h1 := hQK _ (K.inv_mem b.2) _ (K.inv_mem a.2)
        have h2 : (((a * b)⁻¹ * (b * a) : K) : S) =
            (b : S)⁻¹ * (a : S)⁻¹ * ((b : S)⁻¹)⁻¹ * ((a : S)⁻¹)⁻¹ := by
          push_cast; group
        rw [h2]; exact h1 }
  let π : K →* K ⧸ Q' := QuotientGroup.mk' Q'
  have hπ : ∀ x : K, π x = 1 ↔ (x : S) ∈ Q := fun x => by
    rw [← Subgroup.mem_subgroupOf]; exact QuotientGroup.eq_one_iff x
  let a (b : B) : K →* K :=
    { toFun := fun k => ⟨b * k * (b : S)⁻¹, hBK b b.2 k k.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by push_cast; group) }
  have haa : ∀ (b c : B) (k : K), a b (a c k) = a (b * c) k := fun b c k =>
    Subtype.ext (by change (b : S) * (c * k * (c : S)⁻¹) * (b : S)⁻¹ = _ * k * _; push_cast; group)
  have ha1 : ∀ k : K, a 1 k = k := fun k => Subtype.ext (by change (1 : S) * k * (1 : S)⁻¹ = k; simp)
  let ψ (b : B) : (K ⧸ Q') →* (K ⧸ Q') := QuotientGroup.map Q' Q' (a b) fun x hx => by
    change a b x ∈ Q'
    exact Subgroup.mem_subgroupOf.2 (hQB b b.2 x (Subgroup.mem_subgroupOf.1 hx))
  have hψ : ∀ (b : B) (k : K), ψ b (π k) = π (a b k) := fun b k => rfl
  have hBp' : ∀ b : B, b ^ p = 1 := fun b => Subtype.ext (hBp b b.2)
  have hBc' : ∀ b c : B, b * c = c * b := fun b c => Subtype.ext (hBc b b.2 c c.2)
  have hN : ∀ b : B, b ≠ 1 → ∀ v : K, ∏ i ∈ Finset.range p, π (a (b ^ i) v) = 1 := by
    intro b hb v
    obtain ⟨w, hw⟩ := QuotientGroup.mk'_surjective Q' (∏ i ∈ Finset.range p, π (a (b ^ i) v))
    change π w = _ at hw
    have h1 : π (a b w) = π w := by
      rw [← hψ, hw, map_prod]
      have h2 := Finset.prod_range_succ (fun i => π (a (b ^ i) v)) p
      rw [Finset.prod_range_succ', hBp' b, pow_zero] at h2
      refine (Finset.prod_congr rfl fun i _ => ?_).trans (mul_right_cancel h2)
      rw [hψ, haa, ← pow_succ']
    have h3 : (w : S)⁻¹ * (b * w * (b : S)⁻¹) ∈ Q := by
      have h4 : π (w⁻¹ * a b w) = 1 := by rw [map_mul, h1, map_inv, inv_mul_cancel]
      exact (hπ _).1 h4
    obtain ⟨x, hx, hxb⟩ := fix_coset hp (hBp b b.2) Q (hQB b b.2) hpQ h3
    have hxK : x ∈ K := by
      have := K.mul_mem w.2 hx.1
      rwa [mul_inv_cancel_left] at this
    have hxM := hc b b.2 (fun h => hb (Subtype.ext h)) x hxK hxb
    rw [← hw, hπ]
    have h5 := Q.mul_mem (⟨hxK, hxM⟩ : x ∈ Q) (Q.inv_mem hx)
    have h6 : x * ((w : S)⁻¹ * x)⁻¹ = w := by group
    rwa [h6] at h5
  have hnt : Nontrivial B := by
    rw [← Finite.one_lt_card_iff_nontrivial]
    exact lt_of_lt_of_le (Nat.one_lt_pow two_ne_zero hp.one_lt) hB
  obtain ⟨t, ht⟩ := exists_ne (1 : B)
  have hot : orderOf t = p := orderOf_eq_prime (hBp' t) ht (hp := ⟨hp⟩)
  obtain ⟨s, hs⟩ : ∃ s : B, s ∉ Subgroup.zpowers t := by
    by_contra h
    push Not at h
    have h1 : Subgroup.zpowers t = ⊤ := top_unique fun x _ => h x
    have h2 := Nat.card_zpowers t
    rw [h1, Subgroup.card_top, hot] at h2
    rw [h2] at hB
    have := hp.one_lt
    nlinarith
  have hpow : ∀ v : K, (π v) ^ p = 1 := by
    intro v
    have h1 : ∏ i ∈ Finset.range p, ∏ k ∈ Finset.range p, π (a ((s * t ^ i) ^ k) v) = 1 :=
      Finset.prod_eq_one fun i _ => hN _ (fun h => hs (by
        rw [eq_inv_of_mul_eq_one_left h]
        exact inv_mem (pow_mem (Subgroup.mem_zpowers t) i))) v
    rw [Finset.prod_comm, Finset.prod_eq_single_of_mem 0 (Finset.mem_range.2 hp.pos)] at h1
    · simpa [ha1] using h1
    · intro k hk hk0
      have h2 := hN (t ^ k) (pow_ne_one_of_lt_orderOf hk0 (hot ▸ Finset.mem_range.1 hk)) v
      rw [← map_one (ψ (s ^ k)), ← h2, map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hcm : Commute s (t ^ i) := hBc' _ _
      rw [hcm.mul_pow, hψ, haa, ← pow_mul, ← pow_mul, mul_comm i k]
  refine hKM fun v hv => ?_
  have h1 : (⟨v, hv⟩ : K) ^ p ∈ Q' := by
    have := hpow ⟨v, hv⟩
    rw [← map_pow] at this
    exact (QuotientGroup.eq_one_iff _).1 this
  have h2 : Nat.Coprime p (orderOf (⟨v, hv⟩ : K)) :=
    (hp.coprime_iff_not_dvd).2 fun h => hpK (h.trans (orderOf_dvd_natCard _))
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime h2
  have h3 := Q'.pow_mem h1 m
  rw [hm] at h3
  exact (Subgroup.mem_subgroupOf.1 h3).2

/-- **Corollary 9.2.** An elementary abelian group of order at least `q ^ 2` that centralizes a
subgroup in exactly one maximal subgroup is in exactly one maximal subgroup. -/
theorem nine2 {S : Type*} [Group S] [Finite S]
    (hsol : ∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K)
    (hz : ∀ x : S, x ≠ 1 → centralizer {x} ≠ ⊤)
    (h91 : ∀ (M : Subgroup S) (p : ℕ) (B : Subgroup S), IsCoatom M → p.Prime → B ≤ M →
      (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ a ∈ B, a ^ p = 1) → p ^ 2 ≤ Nat.card B →
      (∀ K : Subgroup S, B ≤ normalizer (K : Set S) → ¬ p ∣ Nat.card K → K ≤ M) →
      ∃! L : Subgroup S, IsCoatom L ∧ B ≤ L)
    {q : ℕ} (hq : q.Prime) (U B : Subgroup S) (hU : ∃! L : Subgroup S, IsCoatom L ∧ U ≤ L)
    (hBc : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a) (hBp : ∀ a ∈ B, a ^ q = 1) (hB : q ^ 2 ≤ Nat.card B)
    (hBU : ∀ b ∈ B, ∀ u ∈ U, b * u = u * b) : ∃! L : Subgroup S, IsCoatom L ∧ B ≤ L := by
  obtain ⟨L, ⟨hL, hUL⟩, huniq⟩ := hU
  have hc : ∀ b ∈ B, b ≠ 1 → centralizer {b} ≤ L := by
    intro b hb hb1
    obtain ⟨L', hL', hle⟩ := (eq_top_or_exists_le_coatom (centralizer {b})).resolve_left (hz b hb1)
    have h1 : U ≤ L' := fun u hu =>
      hle (Subgroup.mem_centralizer_singleton_iff.2 (hBU b hb u hu).symm)
    rwa [← huniq L' ⟨hL', h1⟩]
  have hnt : Nontrivial B := by
    rw [← Finite.one_lt_card_iff_nontrivial]
    exact lt_of_lt_of_le (Nat.one_lt_pow two_ne_zero hq.one_lt) hB
  obtain ⟨t, ht⟩ := exists_ne (1 : B)
  have ht1 : (t : S) ≠ 1 := fun h => ht (Subtype.ext h)
  have hBL : B ≤ L := fun b hb =>
    hc t t.2 ht1 (Subgroup.mem_centralizer_singleton_iff.2 (hBc b hb t t.2))
  refine h91 L q B hL hq hBL hBc hBp hB fun K hK hqK => ?_
  have hKt : K ≠ ⊤ := by
    rintro rfl
    refine hqK ?_
    rw [Subgroup.card_top, ← orderOf_eq_prime (hBp t t.2) ht1 (hp := ⟨hq⟩)]
    exact orderOf_dvd_natCard _
  exact gen hq B L hBc hBp hB hBL _ K rfl (hsol K hKt)
    (fun b hb k hk => (Subgroup.mem_normalizer_iff.1 (hK hb) k).1 hk) hqK
    fun b hb hb1 k _ hbk => hc b hb hb1 (Subgroup.mem_centralizer_singleton_iff.2 hbk.symm)

end Uniq9
end

section
open Subgroup
open scoped commutatorElement
namespace Uniq9

/-- In a nilpotent group, a subgroup `N` that is normalized by `R` and not contained in `K` has an
element outside `K` whose commutators with `R` are in `K`. -/
theorem hits {P : Type*} [Group P] (hnil : Group.IsNilpotent P) (R N K : Subgroup P)
    (hRN : ∀ r ∈ R, ∀ n ∈ N, r * n * r⁻¹ ∈ N) (h : ¬ N ≤ K) :
    ∃ y ∈ N, y ∉ K ∧ ∀ g ∈ R, y * g * y⁻¹ * g⁻¹ ∈ K := by
  classical
  let L : ℕ → Subgroup P := fun i => (fun X : Subgroup P => ⁅X, R⁆)^[i] N
  have hL : ∀ i, L (i + 1) = ⁅L i, R⁆ := fun i => Function.iterate_succ_apply' _ _ _
  have h1 : ∀ i, L i ≤ N := by
    intro i
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      rw [hL, Subgroup.commutator_le]
      intro x hx r hr
      have h2 : ⁅x, r⁆ = x * (r * x⁻¹ * r⁻¹) := by rw [commutatorElement_def]; group
      rw [h2]
      exact N.mul_mem (ih hx) (hRN r hr _ (N.inv_mem (ih hx)))
  have h2 : ∀ i, L i ≤ (⊤ : Subgroup P).lowerCentralSeries i := by
    intro i
    induction i with
    | zero => exact le_top
    | succ i ih =>
      rw [hL, Subgroup.lowerCentralSeries_succ]
      exact Subgroup.commutator_mono ih le_top
  obtain ⟨n, hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.1 hnil
  have h3 : ∃ i, L i ≤ K := ⟨n, (h2 n).trans (hn ▸ bot_le)⟩
  have h4 : Nat.find h3 ≠ 0 := fun h0 => h (by have := Nat.find_spec h3; rw [h0] at this; exact this)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h4
  have h5 : ¬ L m ≤ K := Nat.find_min h3 (by omega)
  have h6 : L (m + 1) ≤ K := by have := Nat.find_spec h3; rwa [hm] at this
  obtain ⟨y, hy, hyK⟩ := SetLike.not_le_iff_exists.1 h5
  refine ⟨y, h1 m hy, hyK, fun g hg => h6 ?_⟩
  rw [hL]
  exact Subgroup.commutator_mem_commutator hy hg

/-- A product of two elements of order `p`, `p` odd, that commute with their commutator. -/
theorem pow_mul_one {P : Type*} [Group P] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {y z : P}
    (hy : y ^ p = 1) (hz : z ^ p = 1) (h1 : Commute (z * y * z⁻¹ * y⁻¹) y)
    (h2 : Commute (z * y * z⁻¹ * y⁻¹) z) : (y * z) ^ p = 1 := by
  set c := z * y * z⁻¹ * y⁻¹ with hc
  have h0 : z * y = c * (y * z) := by rw [hc]; group
  have h3 : ∀ n : ℕ, z ^ n * y = c ^ n * (y * z ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc z ^ (n + 1) * y = z ^ n * (z * y) := by rw [pow_succ, mul_assoc]
        _ = (z ^ n * c) * y * z := by rw [h0]; simp only [mul_assoc]
        _ = c * (z ^ n * y) * z := by rw [← (h2.pow_right n).eq]; simp only [mul_assoc]
        _ = c ^ (n + 1) * (y * z ^ (n + 1)) := by
          rw [ih, pow_succ' c, pow_succ z]; simp only [mul_assoc]
  have h4 : ∀ n : ℕ, (y * z) ^ n = c ^ (n.choose 2) * (y ^ n * z ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h5 : (n + 1).choose 2 = n.choose 2 + n := by
        rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right, add_comm]
      calc (y * z) ^ (n + 1) = c ^ (n.choose 2) * (y ^ n * (z ^ n * y) * z) := by
            rw [pow_succ, ih]; simp only [mul_assoc]
        _ = c ^ (n.choose 2) * ((y ^ n * c ^ n) * (y * z ^ n) * z) := by
            rw [h3]; simp only [mul_assoc]
        _ = c ^ (n.choose 2) * ((c ^ n * y ^ n) * (y * z ^ n) * z) := by
            rw [((h1.pow_left n).pow_right n).eq]
        _ = _ := by rw [h5, pow_add, pow_succ y, pow_succ z]; simp only [mul_assoc]
  have h6 : c ^ p = 1 := by
    have h7 := h3 p
    rw [hz, one_mul, mul_one] at h7
    exact (mul_eq_right.1 h7.symm)
  rw [h4, hy, hz, mul_one, mul_one]
  obtain ⟨k, hk⟩ := hp.dvd_choose_self (k := 2) two_ne_zero (lt_of_le_of_ne hp.two_le (Ne.symm hp2))
  rw [hk, pow_mul, h6, one_pow]

/-- `V` is normal in a `p`-group, `p` odd. If some element of order `p` outside `V` centralizes `V`,
then such an element exists that is central modulo `V`. -/
theorem ext_normal {P : Type*} [Group P] [Finite P] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hnil : Group.IsNilpotent P) (V : Subgroup P) [hVn : V.Normal]
    (hVc : ∀ a ∈ V, ∀ b ∈ V, a * b = b * a)
    (hVp : ∀ a ∈ V, a ^ p = 1) {x : P} (hx : x ∉ V) (hxp : x ^ p = 1)
    (hxV : ∀ v ∈ V, x * v = v * x) :
    ∃ y, y ∉ V ∧ y ^ p = 1 ∧ (∀ v ∈ V, y * v = v * y) ∧ ∀ g, y * g * y⁻¹ * g⁻¹ ∈ V := by
  classical
  let T : Subgroup P → Prop := fun N => V ≤ N ∧ ∃ y ∈ N, y ∉ V ∧ y ^ p = 1 ∧
    (∀ v ∈ V, y * v = v * y) ∧ ∀ g ∈ N, y * g * y⁻¹ * g⁻¹ ∈ V
  have h0 : T (V ⊔ zpowers x) := by
    refine ⟨le_sup_left, x, (le_sup_right : zpowers x ≤ _) (mem_zpowers x), hx, hxp, hxV, ?_⟩
    intro g hg
    have h1 : V ⊔ zpowers x ≤ centralizer {x} := by
      refine sup_le (fun v hv => ?_) ?_
      · exact mem_centralizer_singleton_iff.2 (hxV v hv).symm
      · rw [zpowers_le]; exact mem_centralizer_singleton_iff.2 rfl
    have h2 := mem_centralizer_singleton_iff.1 (h1 hg)
    rw [← h2, mul_inv_cancel_right, mul_inv_cancel]
    exact V.one_mem
  obtain ⟨N, -, hN⟩ := Finite.exists_le_maximal (p := T) h0
  obtain ⟨hVN, y, hyN, hyV, hyp, hyc, hyg⟩ := hN.prop
  by_cases hNt : N = ⊤
  · exact ⟨y, hyV, hyp, hyc, fun g => hyg g (hNt ▸ mem_top g)⟩
  exfalso
  have hlt : N < normalizer (N : Set P) :=
    Group.normalizerCondition_of_isNilpotent N (lt_top_iff_ne_top.2 hNt)
  let M : Subgroup P :=
    { carrier := {y | y ∈ N ∧ y ^ p = 1 ∧ (∀ v ∈ V, y * v = v * y) ∧
        ∀ g ∈ N, y * g * y⁻¹ * g⁻¹ ∈ V}
      one_mem' := ⟨N.one_mem, one_pow _, fun v _ => by simp, fun g _ => by simp⟩
      mul_mem' := by
        rintro a b ⟨ha1, ha2, ha3, ha4⟩ ⟨hb1, hb2, hb3, hb4⟩
        have hc := hb4 a ha1
        refine ⟨N.mul_mem ha1 hb1, ?_, fun v hv => ?_, fun g hg => ?_⟩
        · exact pow_mul_one hp hp2 ha2 hb2 (ha3 _ hc).symm (hb3 _ hc).symm
        · rw [mul_assoc, hb3 v hv, ← mul_assoc, ha3 v hv, mul_assoc]
        · have h1 := V.mul_mem (hVn.conj_mem _ (hb4 g hg) a) (ha4 g hg)
          have h2 : a * (b * g * b⁻¹ * g⁻¹) * a⁻¹ * (a * g * a⁻¹ * g⁻¹) =
              a * b * g * (a * b)⁻¹ * g⁻¹ := by group
          rwa [h2] at h1
      inv_mem' := by
        rintro a ⟨ha1, ha2, ha3, ha4⟩
        refine ⟨N.inv_mem ha1, by rw [inv_pow, ha2, inv_one], fun v hv => ?_, fun g hg => ?_⟩
        · exact ((show Commute a v from ha3 v hv).inv_left).eq
        · have h1 := hVn.conj_mem _ (V.inv_mem (ha4 g hg)) a⁻¹
          have h2 : a⁻¹ * (a * g * a⁻¹ * g⁻¹)⁻¹ * a⁻¹⁻¹ = a⁻¹ * g * a⁻¹⁻¹ * g⁻¹ := by group
          rwa [h2] at h1 }
  have hRM : ∀ r ∈ normalizer (N : Set P), ∀ m ∈ M, r * m * r⁻¹ ∈ M := by
    rintro r hr m ⟨h1, h2, h3, h4⟩
    refine ⟨(mem_normalizer_iff.1 hr m).1 h1, by rw [conj_pow, h2, mul_one, mul_inv_cancel],
      fun v hv => ?_, fun g hg => ?_⟩
    · have h5 := h3 (r⁻¹ * v * r⁻¹⁻¹) (hVn.conj_mem v hv r⁻¹)
      calc r * m * r⁻¹ * v = r * (m * (r⁻¹ * v * r⁻¹⁻¹)) * r⁻¹ := by group
        _ = v * (r * m * r⁻¹) := by rw [h5]; group
    · have h5 : r⁻¹ * g * r ∈ N := (mem_normalizer_iff''.1 hr g).1 hg
      have h6 := hVn.conj_mem _ (h4 _ h5) r
      have h7 : r * (m * (r⁻¹ * g * r) * m⁻¹ * (r⁻¹ * g * r)⁻¹) * r⁻¹ =
          r * m * r⁻¹ * g * (r * m * r⁻¹)⁻¹ * g⁻¹ := by group
      rwa [h7] at h6
  obtain ⟨z, ⟨hz1, hz2, hz3, hz4⟩, hzV, hzg⟩ := hits hnil _ M V hRM
    fun h => hyV (h ⟨hyN, hyp, hyc, hyg⟩)
  exact hlt.not_ge (hN.le_of_ge ⟨hVN.trans hlt.le, z, hlt.le hz1, hzV, hz2, hz3, hzg⟩ hlt.le)

/-- Adjoin one element to a normal elementary abelian subgroup. -/
theorem adj {P : Type*} [Group P] [Finite P] {p : ℕ} (hp : p.Prime) (hP : IsPGroup p P)
    (V : Subgroup P) [hVn : V.Normal] (hVc : ∀ a ∈ V, ∀ b ∈ V, a * b = b * a)
    (hVp : ∀ a ∈ V, a ^ p = 1) {y : P} (hy : y ∉ V) (hyp : y ^ p = 1)
    (hyV : ∀ v ∈ V, y * v = v * y) (hyg : ∀ g, y * g * y⁻¹ * g⁻¹ ∈ V) :
    (V ⊔ zpowers y).Normal ∧ (∀ a ∈ V ⊔ zpowers y, ∀ b ∈ V ⊔ zpowers y, a * b = b * a) ∧
      (∀ a ∈ V ⊔ zpowers y, a ^ p = 1) ∧ p * Nat.card V ≤ Nat.card (V ⊔ zpowers y : Subgroup P) ∧
      Nat.card (V ⊔ zpowers y : Subgroup P) ≤ p * Nat.card V := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hyW : y ∈ V ⊔ zpowers y := (le_sup_right : zpowers y ≤ _) (mem_zpowers y)
  have hmem : ∀ a ∈ V ⊔ zpowers y, ∃ v ∈ V, ∃ i : ℤ, a = v * y ^ i := by
    intro a ha
    obtain ⟨v, hv, z, ⟨i, rfl⟩, h⟩ := mem_sup_of_normal_left.1 ha
    exact ⟨v, hv, i, h.symm⟩
  have hcz : ∀ (i : ℤ), ∀ v ∈ V, y ^ i * v = v * y ^ i := fun i v hv =>
    ((show Commute y v from hyV v hv).zpow_left i).eq
  refine ⟨⟨fun a ha g => ?_⟩, fun a ha b hb => ?_, fun a ha => ?_, ?_, ?_⟩
  · have h1 : V ⊔ zpowers y ≤ (V ⊔ zpowers y).comap (MulAut.conj g).toMonoidHom := by
      refine sup_le (fun v hv => ?_) ?_
      · exact (le_sup_left : V ≤ V ⊔ zpowers y) (hVn.conj_mem v hv g)
      · rw [zpowers_le]
        change g * y * g⁻¹ ∈ V ⊔ zpowers y
        have h2 := mul_mem ((le_sup_left : V ≤ V ⊔ zpowers y) (V.inv_mem (hyg g))) hyW
        have h3 : (y * g * y⁻¹ * g⁻¹)⁻¹ * y = g * y * g⁻¹ := by group
        rwa [h3] at h2
    exact h1 ha
  · obtain ⟨v, hv, i, rfl⟩ := hmem a ha
    obtain ⟨w, hw, j, rfl⟩ := hmem b hb
    calc v * y ^ i * (w * y ^ j) = v * (y ^ i * w) * y ^ j := by group
      _ = (v * w) * (y ^ i * y ^ j) := by rw [hcz i w hw]; simp only [mul_assoc]
      _ = w * (v * y ^ j) * y ^ i := by
        rw [hVc v hv w hw, ← zpow_add, add_comm, zpow_add]; simp only [mul_assoc]
      _ = _ := by rw [← hcz j v hv]; simp only [mul_assoc]
  · obtain ⟨v, hv, i, rfl⟩ := hmem a ha
    have h1 : Commute v (y ^ i) := (hcz i v hv).symm
    rw [h1.mul_pow, hVp v hv, one_mul, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      hyp, one_zpow]
  · obtain ⟨a, ha⟩ := IsPGroup.iff_card.1 (hP.to_subgroup V)
    obtain ⟨b, hb⟩ := IsPGroup.iff_card.1 (hP.to_subgroup (V ⊔ zpowers y))
    have hlt : Nat.card V < Nat.card (V ⊔ zpowers y : Subgroup P) := by
      refine lt_of_le_of_ne (Subgroup.card_le_of_le le_sup_left) fun h => hy ?_
      rw [Subgroup.eq_of_le_of_card_ge (le_sup_left : V ≤ V ⊔ zpowers y) h.ge]
      exact hyW
    rw [ha, hb] at hlt ⊢
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hp.pos ((Nat.pow_lt_pow_iff_right hp.one_lt).1 hlt)
  · have h1 : Nat.card (zpowers y) ≤ p := by
      rw [Nat.card_zpowers]; exact Nat.le_of_dvd hp.pos (orderOf_dvd_of_pow_eq_one hyp)
    let f : zpowers y × V → (V ⊔ zpowers y : Subgroup P) := fun t =>
      ⟨t.2 * t.1, mul_mem ((le_sup_left : V ≤ _) t.2.2) ((le_sup_right : zpowers y ≤ _) t.1.2)⟩
    have hf : Function.Surjective f := by
      rintro ⟨a, ha⟩
      obtain ⟨v, hv, i, rfl⟩ := hmem a ha
      exact ⟨(⟨y ^ i, i, rfl⟩, ⟨v, hv⟩), rfl⟩
    refine (Nat.card_le_card_of_surjective f hf).trans ?_
    rw [Nat.card_prod]
    exact Nat.mul_le_mul_right _ h1

/-- A `p`-group, `p` odd, that has an elementary abelian subgroup of order `p ^ 3` has a normal
abelian subgroup `A` that is its own centralizer and contains elementary abelian subgroups `V ≤ W`
of order at least `p ^ 2` and `p ^ 3`. The centralizer of `V` meets each large elementary abelian
subgroup in a subgroup of order at least `p ^ 2`. -/
theorem scn {P : Type*} [Group P] [Finite P] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hP : IsPGroup p P) (E : Subgroup P) (hEc : ∀ a ∈ E, ∀ b ∈ E, a * b = b * a)
    (hEp : ∀ a ∈ E, a ^ p = 1) (hE : p ^ 3 ≤ Nat.card E) :
    ∃ V W A : Subgroup P, V ≤ W ∧ W ≤ A ∧ A.Normal ∧ (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
      centralizer (A : Set P) ≤ A ∧ (∀ a ∈ W, a ^ p = 1) ∧ p ^ 2 ≤ Nat.card V ∧
      p ^ 3 ≤ Nat.card W ∧
      ∀ B : Subgroup P, (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ a ∈ B, a ^ p = 1) →
        p ^ 3 ≤ Nat.card B → p ^ 2 ≤ Nat.card (B ⊓ centralizer (V : Set P) : Subgroup P) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hnil : Group.IsNilpotent P := hP.isNilpotent
  have hp1 := hp.one_lt
  have hout : ∀ (E V : Subgroup P), Nat.card V < Nat.card E → ∃ x ∈ E, x ∉ V := by
    intro E V h
    by_contra hcon
    push Not at hcon
    exact absurd (Subgroup.card_le_of_le (show E ≤ V from hcon)) (not_le.2 h)
  -- a central subgroup of order `p`
  obtain ⟨x, hxE, hx⟩ := hout E ⊥ (by
    rw [Subgroup.card_bot]; exact lt_of_lt_of_le (Nat.one_lt_pow (by norm_num) hp1) hE)
  obtain ⟨y1, hy1, hy1p, hy1V, hy1g⟩ := ext_normal hp hp2 hnil ⊥ (by simp) (by simp) hx (hEp x hxE)
    (by simp)
  obtain ⟨n1, c1, p1, l1, u1⟩ := adj hp hP ⊥ (by simp) (by simp) hy1 hy1p hy1V hy1g
  set V1 : Subgroup P := ⊥ ⊔ zpowers y1 with hV1
  rw [Subgroup.card_bot, mul_one] at l1 u1
  have hV1c : ∀ v ∈ V1, ∀ g, v * g = g * v := by
    have h1 : V1 ≤ center P := by
      rw [hV1, bot_sup_eq, zpowers_le, mem_center_iff]
      intro g
      have := mem_bot.1 (hy1g g)
      exact (mul_inv_eq_iff_eq_mul.1 (by rwa [mul_inv_eq_one] at this)).symm
    exact fun v hv g => (mem_center_iff.1 (h1 hv) g).symm
  -- a normal subgroup of order `p ^ 2`
  obtain ⟨x, hxE, hx⟩ := hout E V1 (lt_of_le_of_lt u1 (lt_of_lt_of_le
    (lt_self_pow₀ hp1 (by norm_num)) hE))
  obtain ⟨y2, hy2, hy2p, hy2V, hy2g⟩ := ext_normal hp hp2 hnil V1 c1 p1 hx (hEp x hxE)
    (fun v hv => (hV1c v hv x).symm)
  obtain ⟨n2, c2, p2, l2, u2⟩ := adj hp hP V1 c1 p1 hy2 hy2p hy2V hy2g
  set V : Subgroup P := V1 ⊔ zpowers y2 with hV
  have hV2 : p ^ 2 ≤ Nat.card V := by nlinarith
  have hV2' : Nat.card V ≤ p ^ 2 := by nlinarith
  have hB : ∀ B : Subgroup P, (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ a ∈ B, a ^ p = 1) →
        p ^ 3 ≤ Nat.card B → p ^ 2 ≤ Nat.card (B ⊓ centralizer (V : Set P) : Subgroup P) := by
    intro B _ _ hB3
    let f : B →* V1 := MonoidHom.mk' (fun b => ⟨y2 * b * y2⁻¹ * (b : P)⁻¹, hy2g b⟩) (by
      intro b c
      refine Subtype.ext ?_
      change y2 * ((b * c : B) : P) * y2⁻¹ * ((b * c : B) : P)⁻¹ =
        (y2 * b * y2⁻¹ * (b : P)⁻¹) * (y2 * c * y2⁻¹ * (c : P)⁻¹)
      have h1 := hV1c _ (hy2g c) (b : P)⁻¹
      calc y2 * ((b * c : B) : P) * y2⁻¹ * ((b * c : B) : P)⁻¹
          = (y2 * b * y2⁻¹) * ((y2 * c * y2⁻¹ * (c : P)⁻¹) * (b : P)⁻¹) := by push_cast; group
        _ = _ := by rw [h1]; group)
    have h1 := f.ker.index_mul_card
    have h2 : f.ker.index ≤ p := by
      rw [Subgroup.index_ker]; exact (Subgroup.card_le_card_group _).trans u1
    have h3 : f.ker.map B.subtype ≤ B ⊓ centralizer (V : Set P) := by
      rintro _ ⟨b, hb, rfl⟩
      refine ⟨b.2, ?_⟩
      have h4 : y2 * b * y2⁻¹ * (b : P)⁻¹ = 1 := congrArg Subtype.val (MonoidHom.mem_ker.1 hb)
      have h5 : y2 * b = b * y2 := by
        rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h4; exact h4
      have h6 : V ≤ centralizer {(b : P)} := by
        rw [hV]
        refine sup_le (fun v hv => mem_centralizer_singleton_iff.2 (hV1c v hv b)) ?_
        rw [zpowers_le]; exact mem_centralizer_singleton_iff.2 h5
      exact mem_centralizer_iff.2 fun v hv => mem_centralizer_singleton_iff.1 (h6 hv)
    have h4 := Subgroup.card_le_of_le h3
    rw [Subgroup.card_map_of_injective B.subtype_injective] at h4
    refine le_trans ?_ h4
    have h5 : p * p ^ 2 ≤ p * Nat.card f.ker := by
      calc p * p ^ 2 = p ^ 3 := by ring
        _ ≤ Nat.card B := hB3
        _ = f.ker.index * Nat.card f.ker := h1.symm
        _ ≤ _ := Nat.mul_le_mul_right _ h2
    exact Nat.le_of_mul_le_mul_left h5 hp.pos
  -- a normal subgroup of order `p ^ 3`
  obtain ⟨x, hx, hxV, hxp⟩ : ∃ x, x ∉ V ∧ (∀ v ∈ V, x * v = v * x) ∧ x ^ p = 1 := by
    by_contra hcon
    push Not at hcon
    have h1 : E ⊓ centralizer (V : Set P) ≤ V := by
      intro x hx
      by_contra hxV
      exact hcon x hxV (fun v hv => (mem_centralizer_iff.1 hx.2 v hv).symm) (hEp x hx.1)
    have h2 := Subgroup.eq_of_le_of_card_ge h1 (hV2'.trans (hB E hEc hEp hE))
    have h3 : V ≤ E := h2 ▸ inf_le_left
    obtain ⟨x, hxE, hx⟩ := hout E V (lt_of_le_of_lt hV2'
      (lt_of_lt_of_le (Nat.pow_lt_pow_right hp1 (by norm_num)) hE))
    exact hcon x hx (fun v hv => hEc x hxE v (h3 hv)) (hEp x hxE)
  obtain ⟨y3, hy3, hy3p, hy3V, hy3g⟩ := ext_normal hp hp2 hnil V c2 p2 hx hxp hxV
  obtain ⟨n3, c3, p3, l3, -⟩ := adj hp hP V c2 p2 hy3 hy3p hy3V hy3g
  -- a maximal normal abelian subgroup
  obtain ⟨A, hWA, hA⟩ := Finite.exists_le_maximal
    (p := fun A : Subgroup P => A.Normal ∧ ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ⟨n3, c3⟩
  have hAn := hA.prop.1
  refine ⟨V, V ⊔ zpowers y3, A, le_sup_left, hWA, hAn, hA.prop.2, ?_, p3, hV2, by nlinarith, hB⟩
  by_contra hcon
  obtain ⟨y, hy, hyA, hyg⟩ := hits hnil ⊤ (centralizer (A : Set P)) A
    (fun r _ n hn => (inferInstance : (centralizer (A : Set P)).Normal).conj_mem n hn r) hcon
  have hyc : ∀ a ∈ A, y * a = a * y := fun a ha => (mem_centralizer_iff.1 hy a ha).symm
  have hyW : y ∈ A ⊔ zpowers y := (le_sup_right : zpowers y ≤ _) (mem_zpowers y)
  have h1 : (A ⊔ zpowers y).Normal := ⟨fun a ha g => by
    have h1 : A ⊔ zpowers y ≤ (A ⊔ zpowers y).comap (MulAut.conj g).toMonoidHom := by
      refine sup_le (fun v hv => ?_) ?_
      · exact (le_sup_left : A ≤ A ⊔ zpowers y) (hAn.conj_mem v hv g)
      · rw [zpowers_le]
        change g * y * g⁻¹ ∈ A ⊔ zpowers y
        have h2 := mul_mem ((le_sup_left : A ≤ A ⊔ zpowers y) (A.inv_mem (hyg g (mem_top g)))) hyW
        have h3 : (y * g * y⁻¹ * g⁻¹)⁻¹ * y = g * y * g⁻¹ := by group
        rwa [h3] at h2
    exact h1 ha⟩
  have h2 : ∀ a ∈ A ⊔ zpowers y, ∀ b ∈ A ⊔ zpowers y, a * b = b * a := by
    have h3 : A ⊔ zpowers y ≤ centralizer ((A ⊔ zpowers y : Subgroup P) : Set P) := by
      have h4 : A ⊔ zpowers y ≤ centralizer {y} := by
        refine sup_le (fun v hv => mem_centralizer_singleton_iff.2 (hyc v hv).symm) ?_
        rw [zpowers_le]; exact mem_centralizer_singleton_iff.2 rfl
      refine sup_le (fun v hv => mem_centralizer_iff.2 fun w hw => ?_) ?_
      · have h5 : A ⊔ zpowers y ≤ centralizer {v} := by
          refine sup_le (fun u hu => mem_centralizer_singleton_iff.2 (hA.prop.2 u hu v hv)) ?_
          rw [zpowers_le]; exact mem_centralizer_singleton_iff.2 (hyc v hv)
        exact mem_centralizer_singleton_iff.1 (h5 hw)
      · rw [zpowers_le]
        exact mem_centralizer_iff.2 fun w hw => mem_centralizer_singleton_iff.1 (h4 hw)
    exact fun a ha b hb => (mem_centralizer_iff.1 (h3 ha) b hb).symm
  exact hyA (hA.le_of_ge ⟨h1, h2⟩ le_sup_left hyW)

end Uniq9
end

section
open Subgroup
open scoped commutatorElement
namespace Uniq9

/-- Conjugation keeps the number of maximal overgroups. -/
theorem uniq_conj {S : Type*} [Group S] (g : S) (B : Subgroup S)
    (h : ∃! L : Subgroup S, IsCoatom L ∧ B.map (MulAut.conj g).toMonoidHom ≤ L) :
    ∃! L : Subgroup S, IsCoatom L ∧ B ≤ L := by
  let e : Subgroup S ≃o Subgroup S := (MulAut.conj g).mapSubgroup
  have he : ∀ L : Subgroup S, B ≤ L ↔ B.map (MulAut.conj g).toMonoidHom ≤ e L := fun L =>
    (e.le_iff_le (x := B) (y := L)).symm
  obtain ⟨L, ⟨h1, h2⟩, h3⟩ := h
  refine ⟨e.symm L, ⟨(e.symm.isCoatom_iff L).2 h1, (he _).2 (by rwa [e.apply_symm_apply])⟩, ?_⟩
  rintro L' ⟨h4, h5⟩
  rw [← h3 (e L') ⟨(e.isCoatom_iff L').2 h4, (he _).1 h5⟩, e.symm_apply_apply]

theorem pgroup_of_pow {S : Type*} [Group S] {p : ℕ} (B : Subgroup S) (h : ∀ a ∈ B, a ^ p = 1) :
    IsPGroup p B := fun a => ⟨1, by rw [pow_one]; exact Subtype.ext (h a a.2)⟩

/-- The statement of Corollary 9.2. -/
def C92 (S : Type*) [Group S] : Prop :=
  ∀ (q : ℕ) (U B : Subgroup S), q.Prime → (∃! L : Subgroup S, IsCoatom L ∧ U ≤ L) →
    (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ a ∈ B, a ^ q = 1) → q ^ 2 ≤ Nat.card B →
    (∀ b ∈ B, ∀ u ∈ U, b * u = u * b) → ∃! L : Subgroup S, IsCoatom L ∧ B ≤ L

/-- The subgroups of `scn` in a Sylow subgroup. -/
theorem scnS {S : Type*} [Group S] [Finite S] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (P : Sylow p S)
    (E : Subgroup S) (hEP : E ≤ P) (hEc : ∀ a ∈ E, ∀ b ∈ E, a * b = b * a)
    (hEp : ∀ a ∈ E, a ^ p = 1) (hE : p ^ 3 ≤ Nat.card E) :
    ∃ V W A : Subgroup S, V ≤ W ∧ W ≤ A ∧ A ≤ P ∧ (P : Subgroup S) ≤ normalizer (A : Set S) ∧
      (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧ (P : Subgroup S) ⊓ centralizer (A : Set S) ≤ A ∧
      (∀ a ∈ W, a ^ p = 1) ∧ p ^ 2 ≤ Nat.card V ∧ p ^ 3 ≤ Nat.card W ∧
      ∀ B : Subgroup S, B ≤ P → (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ a ∈ B, a ^ p = 1) →
        p ^ 3 ≤ Nat.card B → p ^ 2 ≤ Nat.card (B ⊓ centralizer (V : Set S) : Subgroup S) := by
  have hsub : ∀ B : Subgroup S, B ≤ P → (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) →
      (∀ a ∈ B, a ^ p = 1) → p ^ 3 ≤ Nat.card B →
      (∀ a ∈ B.subgroupOf P, ∀ b ∈ B.subgroupOf P, a * b = b * a) ∧
      (∀ a ∈ B.subgroupOf P, a ^ p = 1) ∧ p ^ 3 ≤ Nat.card (B.subgroupOf P) := by
    intro B hBP h1 h2 h3
    refine ⟨fun a ha b hb => Subtype.ext (h1 a (mem_subgroupOf.1 ha) b (mem_subgroupOf.1 hb)),
      fun a ha => Subtype.ext (h2 a (mem_subgroupOf.1 ha)), ?_⟩
    rwa [Nat.card_congr (subgroupOfEquivOfLe hBP).toEquiv]
  obtain ⟨e1, e2, e3⟩ := hsub E hEP hEc hEp hE
  obtain ⟨V, W, A, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := scn hp hp2 P.isPGroup' _ e1 e2 e3
  have hc : ∀ X : Subgroup P, Nat.card (X.map (P : Subgroup S).subtype) = Nat.card X := fun X =>
    Subgroup.card_map_of_injective (P : Subgroup S).subtype_injective
  refine ⟨V.map (P : Subgroup S).subtype, W.map (P : Subgroup S).subtype,
    A.map (P : Subgroup S).subtype, map_mono h1, map_mono h2, map_subtype_le _, ?_, ?_, ?_, ?_,
    by rwa [hc], by rwa [hc], ?_⟩
  · have := h3
    have h10 := le_normalizer_map (H := A) (P : Subgroup S).subtype
    rwa [normalizer_eq_top_iff.2 h3, ← MonoidHom.range_eq_map, range_subtype] at h10
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact congrArg Subtype.val (h4 a ha b hb)
  · rintro x ⟨hx, hxA⟩
    refine ⟨⟨x, hx⟩, h5 (mem_centralizer_iff.2 fun a ha => Subtype.ext ?_), rfl⟩
    exact mem_centralizer_iff.1 hxA _ ⟨a, ha, rfl⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact congrArg Subtype.val (h6 a ha)
  · intro B hBP b1 b2 b3
    obtain ⟨e1, e2, e3⟩ := hsub B hBP b1 b2 b3
    refine (h9 _ e1 e2 e3).trans ?_
    rw [← hc]
    refine Subgroup.card_le_of_le ?_
    rintro _ ⟨a, ⟨ha, haV⟩, rfl⟩
    refine ⟨mem_subgroupOf.1 ha, mem_centralizer_iff.2 ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact congrArg Subtype.val (mem_centralizer_iff.1 haV v hv)

/-- **Corollary 9.3.** If the normal subgroup `V` of order at least `p ^ 2` is in exactly one maximal
subgroup, then so is each elementary abelian group of order at least `p ^ 3`. -/
theorem spread {S : Type*} [Group S] [Finite S] {p : ℕ} (hp : p.Prime) (hn2 : C92 S)
    (P : Sylow p S) (V : Subgroup S) (hV : ∃! L : Subgroup S, IsCoatom L ∧ V ≤ L)
    (hVB : ∀ B : Subgroup S, B ≤ P → (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ a ∈ B, a ^ p = 1) →
        p ^ 3 ≤ Nat.card B → p ^ 2 ≤ Nat.card (B ⊓ centralizer (V : Set S) : Subgroup S))
    (B : Subgroup S) (h1 : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a) (h2 : ∀ a ∈ B, a ^ p = 1)
    (h3 : p ^ 3 ≤ Nat.card B) : ∃! L : Subgroup S, IsCoatom L ∧ B ≤ L := by
  have : Fact p.Prime := ⟨hp⟩
  have key : ∀ B : Subgroup S, B ≤ P → (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ a ∈ B, a ^ p = 1) →
      p ^ 3 ≤ Nat.card B → ∃! L : Subgroup S, IsCoatom L ∧ B ≤ L := by
    intro B hBP h1 h2 h3
    have h4 := hn2 p V (B ⊓ centralizer (V : Set S)) hp hV
      (fun a ha b hb => h1 a ha.1 b hb.1) (fun a ha => h2 a ha.1) (hVB B hBP h1 h2 h3)
      (fun b hb v hv => (mem_centralizer_iff.1 hb.2 v hv).symm)
    exact hn2 p _ B hp h4 h1 h2 ((Nat.pow_le_pow_right hp.pos (by norm_num)).trans h3)
      (fun b hb u hu => h1 b hb u hu.1)
  obtain ⟨Q, hQ⟩ := (pgroup_of_pow B h2).exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq S Q P
  refine uniq_conj g B (key _ ?_ ?_ ?_ ?_)
  · rw [← hg]
    exact map_mono hQ
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [← map_mul, h1 a ha b hb, map_mul]
  · rintro _ ⟨a, ha, rfl⟩
    rw [← map_pow, h2 a ha, map_one]
  · rwa [Subgroup.card_map_of_injective (MulAut.conj g).injective]

/-- If one elementary abelian group of order at least `p ^ 3` is in exactly one maximal subgroup,
then so are all. -/
theorem all_of_one {S : Type*} [Group S] [Finite S] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hn2 : C92 S) (E : Subgroup S) (hE : ∃! L : Subgroup S, IsCoatom L ∧ E ≤ L)
    (hEc : ∀ a ∈ E, ∀ b ∈ E, a * b = b * a) (hEp : ∀ a ∈ E, a ^ p = 1) (hE3 : p ^ 3 ≤ Nat.card E)
    (B : Subgroup S) (h1 : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a) (h2 : ∀ a ∈ B, a ^ p = 1)
    (h3 : p ^ 3 ≤ Nat.card B) : ∃! L : Subgroup S, IsCoatom L ∧ B ≤ L := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, hP⟩ := (pgroup_of_pow E hEp).exists_le_sylow
  obtain ⟨V, W, A, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := scnS hp hp2 P E hP hEc hEp hE3
  have h4 := hn2 p E (E ⊓ centralizer (V : Set S)) hp hE
    (fun a ha b hb => hEc a ha.1 b hb.1) (fun a ha => hEp a ha.1) (a10 E hP hEc hEp hE3)
    (fun b hb v hv => hEc b hb.1 v hv)
  have h5 := hn2 p _ V hp h4 (fun a ha b hb => a5 a (a2 (a1 ha)) b (a2 (a1 hb)))
    (fun a ha => a7 a (a1 ha)) a8 (fun b hb u hu => mem_centralizer_iff.1 hu.2 b hb)
  exact spread hp hn2 P V h5 a10 B h1 h2 h3

theorem ne_two {S : Type*} [Group S] [Finite S] (hodd : Odd (Nat.card S)) {p : ℕ} (hp : p.Prime)
    (E : Subgroup S) (hEp : ∀ a ∈ E, a ^ p = 1) (hE : p ^ 3 ≤ Nat.card E) : p ≠ 2 := by
  rintro rfl
  have hnt : Nontrivial E := by
    rw [← Finite.one_lt_card_iff_nontrivial]
    omega
  obtain ⟨t, ht⟩ := exists_ne (1 : E)
  have h1 : orderOf (t : S) = 2 :=
    orderOf_eq_prime (hEp t t.2) (fun h => ht (Subtype.ext h)) (hp := ⟨hp⟩)
  have h2 := h1 ▸ orderOf_dvd_natCard (t : S)
  exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 h2)

theorem cent_ne_top {S : Type*} [Group S] [IsSimpleGroup S] (hnc : ∃ a b : S, a * b ≠ b * a) (x : S)
    (hx : x ≠ 1) : centralizer {x} ≠ ⊤ := by
  intro h
  have h1 : x ∈ center S := mem_center_iff.2 fun g =>
    mem_centralizer_singleton_iff.1 (h ▸ mem_top g)
  rcases (inferInstance : (center S).Normal).eq_bot_or_eq_top with h2 | h2
  · rw [h2] at h1; exact hx (mem_bot.1 h1)
  · obtain ⟨a, b, hab⟩ := hnc
    exact hab (mem_center_iff.1 (h2 ▸ mem_top b) a)

end Uniq9
end

section
open Subgroup
open scoped commutatorElement
namespace L95

theorem gen {S : Type*} [Group S] [Finite S] {p : ℕ} (hp : p.Prime) (B M : Subgroup S)
    (hBc : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a) (hBp : ∀ a ∈ B, a ^ p = 1) (hB : p ^ 2 ≤ Nat.card B)
    (hBM : ∀ b ∈ B, ∀ x ∈ M, b * x * b⁻¹ ∈ M) : ∀ (n : ℕ) (K : Subgroup S), Nat.card K = n → Group.IsSolvable K →
      (∀ b ∈ B, ∀ k ∈ K, b * k * b⁻¹ ∈ K) → ¬ p ∣ Nat.card K →
      (∀ b ∈ B, b ≠ 1 → ∀ k ∈ K, b * k = k * b → k ∈ M) → K ≤ M := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
  intro K hn hsol hBK hpK hc
  by_contra hKM
  have hKb : K ≠ ⊥ := by rintro rfl; exact hKM bot_le
  have hnt : Nontrivial K := (Subgroup.nontrivial_iff_ne_bot K).2 hKb
  have hlt : ⁅K, K⁆ < K := by
    have h1 := Group.IsSolvable.commutator_lt_top_of_nontrivial K
    have h2 : (commutator K).map K.subtype = ⁅K, K⁆ := Subgroup.map_subtype_commutator K
    refine lt_of_le_of_ne ?_ fun h => ?_
    · rw [← h2]; exact Subgroup.map_subtype_le _
    · refine h1.ne (Subgroup.map_injective K.subtype_injective ?_)
      rw [h2, h, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  have hKK : ⁅K, K⁆ ≤ M := by
    refine ih (Nat.card (⁅K, K⁆ : Subgroup S)) ?_ ⁅K, K⁆ rfl ?_ ?_ ?_ fun b hb hb1 k hk => hc b hb hb1 k (hlt.le hk)
    · rw [← hn]
      refine lt_of_le_of_ne (Subgroup.card_le_of_le hlt.le) fun h => hlt.ne ?_
      exact Subgroup.eq_of_le_of_card_ge hlt.le h.ge
    · have := hsol
      exact Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hlt.le)
    · intro b hb k hk
      have h1 : ⁅K, K⁆ ≤ (⁅K, K⁆).comap (MulAut.conj b).toMonoidHom := by
        rw [Subgroup.commutator_le]
        intro x hx y hy
        rw [Subgroup.mem_comap, map_commutatorElement]
        exact Subgroup.commutator_mem_commutator (hBK b hb x hx) (hBK b hb y hy)
      exact h1 hk
    · exact fun h => hpK (h.trans (Subgroup.card_dvd_of_le hlt.le))
  let Q : Subgroup S := K ⊓ M
  have hQB : ∀ b ∈ B, ∀ x ∈ Q, b * x * b⁻¹ ∈ Q := fun b hb x hx =>
    ⟨hBK b hb x hx.1, hBM b hb x hx.2⟩
  have hpQ : ¬ p ∣ Nat.card Q := fun h => hpK (h.trans (Subgroup.card_dvd_of_le inf_le_left))
  have hQK : ∀ x ∈ K, ∀ y ∈ K, x * y * x⁻¹ * y⁻¹ ∈ Q := fun x hx y hy =>
    ⟨K.mul_mem (K.mul_mem (K.mul_mem hx hy) (K.inv_mem hx)) (K.inv_mem hy),
      hKK (Subgroup.commutator_mem_commutator hx hy)⟩
  let Q' : Subgroup K := Q.subgroupOf K
  have hQn : Q'.Normal := ⟨fun x hx g => by
    have h1 := Q.mul_mem (hQK g g.2 x x.2) (Subgroup.mem_subgroupOf.1 hx)
    rw [inv_mul_cancel_right] at h1
    exact Subgroup.mem_subgroupOf.2 h1⟩
  let _ : CommGroup (K ⧸ Q') :=
    { (inferInstance : Group (K ⧸ Q')) with
      mul_comm := by
        intro a b
        induction a using QuotientGroup.induction_on with | H a => ?_
        induction b using QuotientGroup.induction_on with | H b => ?_
        change ((a * b : K) : K ⧸ Q') = ((b * a : K) : K ⧸ Q')
        rw [QuotientGroup.eq]
        refine Subgroup.mem_subgroupOf.2 ?_
        have h1 := hQK _ (K.inv_mem b.2) _ (K.inv_mem a.2)
        have h2 : (((a * b)⁻¹ * (b * a) : K) : S) =
            (b : S)⁻¹ * (a : S)⁻¹ * ((b : S)⁻¹)⁻¹ * ((a : S)⁻¹)⁻¹ := by
          push_cast; group
        rw [h2]; exact h1 }
  let π : K →* K ⧸ Q' := QuotientGroup.mk' Q'
  have hπ : ∀ x : K, π x = 1 ↔ (x : S) ∈ Q := fun x => by
    rw [← Subgroup.mem_subgroupOf]; exact QuotientGroup.eq_one_iff x
  let a (b : B) : K →* K :=
    { toFun := fun k => ⟨b * k * (b : S)⁻¹, hBK b b.2 k k.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by push_cast; group) }
  have haa : ∀ (b c : B) (k : K), a b (a c k) = a (b * c) k := fun b c k =>
    Subtype.ext (by change (b : S) * (c * k * (c : S)⁻¹) * (b : S)⁻¹ = _ * k * _; push_cast; group)
  have ha1 : ∀ k : K, a 1 k = k := fun k => Subtype.ext (by change (1 : S) * k * (1 : S)⁻¹ = k; simp)
  let ψ (b : B) : (K ⧸ Q') →* (K ⧸ Q') := QuotientGroup.map Q' Q' (a b) fun x hx => by
    change a b x ∈ Q'
    exact Subgroup.mem_subgroupOf.2 (hQB b b.2 x (Subgroup.mem_subgroupOf.1 hx))
  have hψ : ∀ (b : B) (k : K), ψ b (π k) = π (a b k) := fun b k => rfl
  have hBp' : ∀ b : B, b ^ p = 1 := fun b => Subtype.ext (hBp b b.2)
  have hBc' : ∀ b c : B, b * c = c * b := fun b c => Subtype.ext (hBc b b.2 c c.2)
  have hN : ∀ b : B, b ≠ 1 → ∀ v : K, ∏ i ∈ Finset.range p, π (a (b ^ i) v) = 1 := by
    intro b hb v
    obtain ⟨w, hw⟩ := QuotientGroup.mk'_surjective Q' (∏ i ∈ Finset.range p, π (a (b ^ i) v))
    change π w = _ at hw
    have h1 : π (a b w) = π w := by
      rw [← hψ, hw, map_prod]
      have h2 := Finset.prod_range_succ (fun i => π (a (b ^ i) v)) p
      rw [Finset.prod_range_succ', hBp' b, pow_zero] at h2
      refine (Finset.prod_congr rfl fun i _ => ?_).trans (mul_right_cancel h2)
      rw [hψ, haa, ← pow_succ']
    have h3 : (w : S)⁻¹ * (b * w * (b : S)⁻¹) ∈ Q := by
      have h4 : π (w⁻¹ * a b w) = 1 := by rw [map_mul, h1, map_inv, inv_mul_cancel]
      exact (hπ _).1 h4
    obtain ⟨x, hx, hxb⟩ := Uniq9.fix_coset hp (hBp b b.2) Q (hQB b b.2) hpQ h3
    have hxK : x ∈ K := by
      have := K.mul_mem w.2 hx.1
      rwa [mul_inv_cancel_left] at this
    have hxM := hc b b.2 (fun h => hb (Subtype.ext h)) x hxK hxb
    rw [← hw, hπ]
    have h5 := Q.mul_mem (⟨hxK, hxM⟩ : x ∈ Q) (Q.inv_mem hx)
    have h6 : x * ((w : S)⁻¹ * x)⁻¹ = w := by group
    rwa [h6] at h5
  have hnt : Nontrivial B := by
    rw [← Finite.one_lt_card_iff_nontrivial]
    exact lt_of_lt_of_le (Nat.one_lt_pow two_ne_zero hp.one_lt) hB
  obtain ⟨t, ht⟩ := exists_ne (1 : B)
  have hot : orderOf t = p := orderOf_eq_prime (hBp' t) ht (hp := ⟨hp⟩)
  obtain ⟨s, hs⟩ : ∃ s : B, s ∉ Subgroup.zpowers t := by
    by_contra h
    push Not at h
    have h1 : Subgroup.zpowers t = ⊤ := top_unique fun x _ => h x
    have h2 := Nat.card_zpowers t
    rw [h1, Subgroup.card_top, hot] at h2
    rw [h2] at hB
    have := hp.one_lt
    nlinarith
  have hpow : ∀ v : K, (π v) ^ p = 1 := by
    intro v
    have h1 : ∏ i ∈ Finset.range p, ∏ k ∈ Finset.range p, π (a ((s * t ^ i) ^ k) v) = 1 :=
      Finset.prod_eq_one fun i _ => hN _ (fun h => hs (by
        rw [eq_inv_of_mul_eq_one_left h]
        exact inv_mem (pow_mem (Subgroup.mem_zpowers t) i))) v
    rw [Finset.prod_comm, Finset.prod_eq_single_of_mem 0 (Finset.mem_range.2 hp.pos)] at h1
    · simpa [ha1] using h1
    · intro k hk hk0
      have h2 := hN (t ^ k) (pow_ne_one_of_lt_orderOf hk0 (hot ▸ Finset.mem_range.1 hk)) v
      rw [← map_one (ψ (s ^ k)), ← h2, map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hcm : Commute s (t ^ i) := hBc' _ _
      rw [hcm.mul_pow, hψ, haa, ← pow_mul, ← pow_mul, mul_comm i k]
  refine hKM fun v hv => ?_
  have h1 : (⟨v, hv⟩ : K) ^ p ∈ Q' := by
    have := hpow ⟨v, hv⟩
    rw [← map_pow] at this
    exact (QuotientGroup.eq_one_iff _).1 this
  have h2 : Nat.Coprime p (orderOf (⟨v, hv⟩ : K)) :=
    (hp.coprime_iff_not_dvd).2 fun h => hpK (h.trans (orderOf_dvd_natCard _))
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime h2
  have h3 := Q'.pow_mem h1 m
  rw [hm] at h3
  exact (Subgroup.mem_subgroupOf.1 h3).2


end L95
end

section
open Subgroup
namespace Fit57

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

/-- An automorphism of a group of order at most `p ^ 2` of prime order `r > p` is trivial. -/
theorem plane2 {V : Type*} [Group V] [Finite V] {p r k : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hp2 : p ≠ 2) (hlt : p < r) (hk : k ≤ 2) (hV : Nat.card V = p ^ k) (φ : MulAut V)
    (hφ : φ ^ r = 1) (d : V) : φ d = d := by
  by_cases h1 : φ = 1
  · rw [h1]; rfl
  exfalso
  have ho : orderOf φ = r := orderOf_eq_prime hφ h1 (hp := ⟨hr⟩)
  have h2 := prime_dvd_of_aut hp hr hlt.ne' hk hV φ ho
  have h3 : p ^ 2 - 1 = (p + 1) * (p - 1) := by
    have := Nat.sq_sub_sq p 1
    rwa [one_pow] at this
  rw [h3] at h2
  have hp3 := hp.two_le
  rcases hr.dvd_mul.1 h2 with h | h
  · have h4 := Nat.le_of_dvd (by omega) h
    have h5 : r = p + 1 := by omega
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two hp2
    obtain ⟨b, hb⟩ := hr.odd_of_ne_two (by omega)
    omega
  · have h4 := Nat.le_of_dvd (by omega) h
    omega

/-- An automorphism of prime order `r > p` of a `p`-group, `p` odd, without elementary abelian
subgroups of order `p ^ 3` is trivial. -/
theorem act_big {A : Type*} [Group A]
    {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hp2 : p ≠ 2) (hlt : p < r) :
    ∀ n : ℕ, ∀ (D : Type) [Group D] [Finite D], Nat.card D = n → IsPGroup p D →
      (∀ E : Subgroup D, (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) → (∀ a ∈ E, a ^ p = 1) →
        Nat.card E ≠ p ^ 3) → ∀ (θ : A →* MulAut D) (g : A), g ^ r = 1 → θ g = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
  intro D _ _ hn hD hE θ g hgr
  have hrp : r ≠ p := hlt.ne'
  have hφ : (θ g) ^ r = 1 := by rw [← map_pow, hgr, map_one]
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
    have hlK : Nat.card K < n := by
      rw [← hn]
      exact lt_of_le_of_ne (Subgroup.card_le_card_group K) fun h =>
        hK (Subgroup.eq_top_of_card_eq K h)
    have h1 := ih _ hlK K rfl (hD.to_subgroup K) (by
      intro E h1 h2 h3
      refine hE (E.map K.subtype) ?_ ?_ ?_
      · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        exact congrArg Subtype.val (h1 a ha b hb)
      · rintro _ ⟨a, ha, rfl⟩
        exact congrArg Subtype.val (h2 a ha)
      · rw [Subgroup.card_map_of_injective K.subtype_injective, h3]) (res θ K hinv) g hgr
    intro x hx
    exact congrArg (fun f : MulAut K => ((f ⟨x, hx⟩ : K) : D)) h1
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
    exact hne (MulEquiv.ext fun d => hstep d (plane2 hp hr hp2 hlt hk hc (θ g) hφ _))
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
  refine hne (MulEquiv.ext fun d => hstep d ?_)
  refine hfix Z hZt hZi _ ?_
  have h1 := plane2 (V := D ⧸ Z) hp hr hp2 hlt hi2 hi (Θ g) (by rw [← map_pow, hgr, map_one])
    (d : D ⧸ Z)
  exact QuotientGroup.eq.mp h1.symm

/-- The same for an element whose order is a power of `r`. -/
theorem act_big_pow {A : Type*} [Group A] {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hp2 : p ≠ 2)
    (hlt : p < r) (D : Type) [Group D] [Finite D] (hD : IsPGroup p D)
    (hE : ∀ E : Subgroup D, (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) → (∀ a ∈ E, a ^ p = 1) →
        Nat.card E ≠ p ^ 3) (θ : A →* MulAut D) (k : ℕ) (g : A) (hg : g ^ r ^ k = 1) : θ g = 1 := by
  have key : ∀ (k : ℕ) (φ : MulAut D), φ ^ r ^ k = 1 → φ = 1 := by
    intro k
    induction k with
    | zero => intro φ h; rwa [pow_zero, pow_one] at h
    | succ k ih =>
      intro φ h
      refine act_big hp hr hp2 hlt _ D rfl hD hE (MonoidHom.id (MulAut D)) φ ?_
      exact ih _ (by rw [← pow_mul, ← pow_succ']; exact h)
  exact key k _ (by rw [← map_pow, hg, map_one])

/-- Burnside transfer: in a nonabelian simple group no nontrivial Sylow subgroup is central in
its normalizer. -/
theorem sylow_not_central {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (hnc : ¬ IsMulCommutative G) {p : ℕ} (hp : p.Prime) (hd : p ∣ Nat.card G) (P : Sylow p G) :
    ¬ normalizer (P : Set G) ≤ centralizer (P : Set G) := by
  intro hP
  have : Fact p.Prime := ⟨hp⟩
  have hc := MonoidHom.ker_transferSylow_isComplement' P hP
  have hdP : p ∣ Nat.card P := P.dvd_card_of_dvd_card hd
  rcases (inferInstance : (MonoidHom.transferSylow P hP).ker.Normal).eq_bot_or_eq_top with hb | ht
  · rw [hb, Subgroup.isComplement'_bot_left] at hc
    refine hnc ⟨⟨fun a b => ?_⟩⟩
    have hm : ∀ c : G, c ∈ (P : Subgroup G) := fun c => by rw [hc]; exact Subgroup.mem_top c
    exact (Subgroup.mem_centralizer_iff.mp (hP (Subgroup.le_normalizer (hm b))) a (hm a))
  · rw [ht, Subgroup.isComplement'_top_left] at hc
    have h1 : Nat.card (P : Subgroup G) = 1 := by rw [hc, Subgroup.card_bot]
    rw [show Nat.card P = 1 from h1] at hdP
    exact hp.one_lt.ne' (Nat.dvd_one.mp hdP)

end Fit57
end

section
open Subgroup
open scoped commutatorElement
namespace L95

/-- The Sylow `l`-subgroup of a normal nilpotent subgroup, as a normal subgroup of the group. -/
theorem comp {G : Type*} [Group G] [Finite G] (F : Subgroup G) (hFn : F.Normal)
    (hF : Group.IsNilpotent F) (l : ℕ) (hl : l.Prime) :
    ∃ O : Subgroup G, O.Normal ∧ O ≤ F ∧ IsPGroup l O ∧ ¬ l ∣ O.relIndex F ∧
      (∀ u ∈ F, (∃ j : ℕ, u ^ l ^ j = 1) → u ∈ O) := by
  have : Fact l.Prime := ⟨hl⟩
  let P : Sylow l F := default
  have hPn : (P : Subgroup F).Normal :=
    (Group.isNilpotent_of_finite_tfae (G := F)).out 0 3 rfl rfl |>.1 hF l ⟨hl⟩ P
  have hPc : (P : Subgroup F).Characteristic := P.characteristic_of_normal hPn
  refine ⟨(P : Subgroup F).map F.subtype, ConjAct.normal_of_characteristic_of_normal,
    Subgroup.map_subtype_le _, P.isPGroup'.map _, ?_, ?_⟩
  · have h1 : ((P : Subgroup F).map F.subtype).subgroupOf F = P :=
      Subgroup.comap_map_eq_self_of_injective F.subtype_injective _
    rw [Subgroup.relIndex, h1]
    exact P.not_dvd_index
  · rintro u hu ⟨j, hj⟩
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

/-- Fitting: the product of two normal nilpotent subgroups is nilpotent. -/
theorem sup_nil {G : Type*} [Group G] [Finite G] (N K : Subgroup G) (hNn : N.Normal) (hKn : K.Normal)
    (hN : Group.IsNilpotent N) (hK : Group.IsNilpotent K) :
    Group.IsNilpotent (N ⊔ K : Subgroup G) := by
  refine (Group.isNilpotent_of_finite_tfae (G := (N ⊔ K : Subgroup G))).out 0 3 rfl rfl |>.2 ?_
  intro p hp P
  obtain ⟨X, x1, x2, x3, x4, -⟩ := comp N hNn hN p hp.out
  obtain ⟨Y, y1, y2, y3, y4, -⟩ := comp K hKn hK p hp.out
  let Z := X ⊔ Y
  have hZn : Z.Normal := inferInstance
  have hZp : IsPGroup p Z := x3.to_sup_of_normal_right y3
  have hZT : Z ≤ N ⊔ K := sup_le_sup x2 y2
  have h1 : ¬ p ∣ Z.relIndex (N ⊔ K) := by
    have e1 : Z.relIndex (N ⊔ Z) * (N ⊔ Z).relIndex (K ⊔ (N ⊔ Z)) = Z.relIndex (K ⊔ (N ⊔ Z)) :=
      Subgroup.relIndex_mul_relIndex _ _ _ le_sup_right le_sup_right
    have e2 : K ⊔ (N ⊔ Z) = N ⊔ K := by
      refine le_antisymm (sup_le le_sup_right (sup_le le_sup_left hZT)) ?_
      exact sup_le (le_sup_left.trans le_sup_right) le_sup_left
    rw [Subgroup.relIndex_sup_right, Subgroup.relIndex_sup_right, e2] at e1
    rw [← e1, hp.out.dvd_mul]
    rintro (h | h)
    · exact x4 (h.trans (Subgroup.relIndex_dvd_of_le_left N (le_sup_left : X ≤ Z)))
    · exact y4 (h.trans (Subgroup.relIndex_dvd_of_le_left K
        ((le_sup_right : Y ≤ Z).trans le_sup_right)))
  have hZp' : IsPGroup p (Z.subgroupOf (N ⊔ K)) :=
    hZp.of_equiv (Subgroup.subgroupOfEquivOfLe hZT).symm
  let Q : Sylow p (N ⊔ K : Subgroup G) := hZp'.toSylow h1
  have hQn : (Q : Subgroup (N ⊔ K : Subgroup G)).Normal := by
    change (Z.subgroupOf (N ⊔ K)).Normal
    infer_instance
  have := Q.unique_of_normal hQn
  rw [Subsingleton.elim P Q]
  exact hQn

/-- The largest normal nilpotent subgroup. -/
theorem fit_ex (G : Type*) [Group G] [Finite G] : ∃ F : Subgroup G, F.Normal ∧ Group.IsNilpotent F ∧
    ∀ N : Subgroup G, N.Normal → Group.IsNilpotent N → N ≤ F := by
  obtain ⟨F, -, hF⟩ := Finite.exists_le_maximal
    (p := fun F : Subgroup G => F.Normal ∧ Group.IsNilpotent F)
    (a := ⊥) ⟨inferInstance, inferInstance⟩
  refine ⟨F, hF.prop.1, hF.prop.2, fun N h1 h2 => ?_⟩
  have h3 := hF.prop.1
  exact le_sup_right.trans (hF.le_of_ge (y := F ⊔ N)
    ⟨inferInstance, sup_nil F N hF.prop.1 h1 hF.prop.2 h2⟩ le_sup_left)

/-- The Fitting subgroup of `M` and its Sylow subgroups, as subgroups of the group. -/
theorem fitS {S : Type*} [Group S] [Finite S] (M : Subgroup S) :
    ∃ (F : Subgroup S) (O : ℕ → Subgroup S), F ≤ M ∧ M ≤ normalizer (F : Set S) ∧
      Group.IsNilpotent F ∧ (∀ N : Subgroup S, N ≤ M → M ≤ normalizer (N : Set S) →
        Group.IsNilpotent N → N ≤ F) ∧
      (∀ X : Subgroup S, (∀ l, l.Prime → O l ≤ X) → F ≤ X) ∧
      ∀ l, l.Prime → O l ≤ F ∧ M ≤ normalizer (O l : Set S) ∧ IsPGroup l (O l) ∧
        ∀ u ∈ F, (∃ j : ℕ, u ^ l ^ j = 1) → u ∈ O l := by
  classical
  obtain ⟨F, f1, f2, f3⟩ := fit_ex M
  have hc := comp F f1 f2
  choose! O o1 o2 o3 o4 o5 using hc
  have hnor : ∀ X : Subgroup M, X.Normal → M ≤ normalizer (X.map M.subtype : Set S) := by
    intro X hX
    have h10 := le_normalizer_map (H := X) M.subtype
    rwa [normalizer_eq_top_iff.2 hX, ← MonoidHom.range_eq_map, range_subtype] at h10
  refine ⟨F.map M.subtype, fun l => (O l).map M.subtype, map_subtype_le _, hnor F f1,
    Group.nilpotent_of_mulEquiv (F.equivMapOfInjective M.subtype M.subtype_injective), ?_, ?_, ?_⟩
  · intro N h1 h2 h3
    rw [← map_subgroupOf_eq_of_le h1]
    exact map_mono (f3 _ (normal_subgroupOf_of_le_normalizer h2)
      (Group.nilpotent_of_mulEquiv (subgroupOfEquivOfLe h1).symm))
  · intro X hX
    have h1 : (X.comap M.subtype).subgroupOf F = ⊤ := by
      refine Fit57.top_of_sylow _ fun l hl => ⟨default, fun y hy => ?_⟩
      have : Fact l.Prime := ⟨hl⟩
      obtain ⟨j, hj⟩ := (default : Sylow l F).isPGroup' ⟨y, hy⟩
      have h2 := o5 l hl y y.2 ⟨j, congrArg Subtype.val (congrArg Subtype.val hj)⟩
      exact hX l hl ⟨_, h2, rfl⟩
    rintro _ ⟨y, hy, rfl⟩
    have h2 : (⟨y, hy⟩ : F) ∈ (X.comap M.subtype).subgroupOf F := h1 ▸ mem_top _
    exact h2
  · intro l hl
    refine ⟨map_mono (o2 l hl), hnor _ (o1 l hl), (o3 l hl).map _, ?_⟩
    rintro _ ⟨y, hy, rfl⟩ ⟨j, hj⟩
    exact ⟨y, o5 l hl y hy ⟨j, Subtype.ext hj⟩, rfl⟩

end L95
end

section
open Subgroup
open scoped commutatorElement Pointwise
namespace L95

/-- `Q` is a maximal `A`-invariant `q`-subgroup. -/
abbrev Mx {S : Type*} [Group S] (q : ℕ) (A Q : Subgroup S) : Prop :=
  IsPGroup q Q ∧ A ≤ normalizer (Q : Set S) ∧
    ∀ T : Subgroup S, IsPGroup q T → A ≤ normalizer (T : Set S) → Q ≤ T → T = Q

theorem mx_ex {S : Type*} [Group S] [Finite S] {q : ℕ} {A X : Subgroup S} (h1 : IsPGroup q X)
    (h2 : A ≤ normalizer (X : Set S)) : ∃ Q, X ≤ Q ∧ Mx q A Q := by
  obtain ⟨Q, hXQ, hQ⟩ := Finite.exists_le_maximal
    (p := fun Q : Subgroup S => IsPGroup q Q ∧ A ≤ normalizer (Q : Set S)) ⟨h1, h2⟩
  exact ⟨Q, hXQ, hQ.prop.1, hQ.prop.2, fun T t1 t2 t3 =>
    le_antisymm (hQ.le_of_ge ⟨t1, t2⟩ t3) t3⟩

theorem mem_conj {S : Type*} [Group S] (g x : S) (Q : Subgroup S) :
    x ∈ MulAut.conj g • Q ↔ g⁻¹ * x * g ∈ Q := by
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def, MulAut.conj_apply,
    inv_inv]

theorem conj_norm {S : Type*} [Group S] {g : S} {A Q : Subgroup S}
    (h : ∀ a ∈ A, g⁻¹ * a * g ∈ normalizer (Q : Set S)) :
    A ≤ normalizer ((MulAut.conj g • Q : Subgroup S) : Set S) := by
  intro a ha
  refine mem_normalizer_iff.2 fun x => ?_
  rw [mem_conj, mem_conj,
    mem_normalizer_iff.1 (h a ha)]
  have : g⁻¹ * a * g * (g⁻¹ * x * g) * (g⁻¹ * a * g)⁻¹ = g⁻¹ * (a * x * a⁻¹) * g := by group
  rw [this]

theorem conj_p {S : Type*} [Group S] {q : ℕ} {Q : Subgroup S} (h : IsPGroup q Q) (g : S) :
    IsPGroup q (MulAut.conj g • Q : Subgroup S) := h.map _

theorem mx_conj {S : Type*} [Group S] {q : ℕ} {A Q : Subgroup S} (h : Mx q A Q) {g : S}
    (hg : g ∈ normalizer (A : Set S)) : Mx q A (MulAut.conj g • Q) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨conj_p h1 g, conj_norm fun a ha => h2 ((mem_normalizer_iff''.1 hg a).1 ha), ?_⟩
  intro T t1 t2 t3
  have h4 := h3 (MulAut.conj g⁻¹ • T) (conj_p t1 _)
    (conj_norm fun a ha => t2 (by
      rw [inv_inv]; exact (mem_normalizer_iff.1 hg a).1 ha)) (by
    intro x hx
    rw [mem_conj]
    refine t3 ((mem_conj _ _ _).2 ?_)
    have : g⁻¹ * (g⁻¹⁻¹ * x * g⁻¹) * g = x := by group
    rwa [this])
  rw [← h4, smul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]

theorem sup_p' {S : Type*} [Group S] [Finite S] {p : ℕ} (hp : p.Prime) (N K : Subgroup S)
    (hKn : K.Normal) (hN : ¬ p ∣ Nat.card N) (hK : ¬ p ∣ Nat.card K) :
    ¬ p ∣ Nat.card (N ⊔ K : Subgroup S) := by
  have h1 : Nat.card K * K.relIndex (N ⊔ K) = Nat.card (N ⊔ K : Subgroup S) := by
    have h2 := (K.subgroupOf (N ⊔ K)).card_mul_index
    rwa [Nat.card_congr (subgroupOfEquivOfLe (le_sup_right : K ≤ N ⊔ K)).toEquiv] at h2
  rw [← h1, hp.dvd_mul, relIndex_sup_right]
  rintro (h | h)
  · exact hK h
  · exact hN (h.trans (Subgroup.relIndex_dvd_card K N))

/-- The transitivity theorem with one group that acts transitively. -/
theorem unif {S : Type*} [Group S] [Finite S] {p : ℕ} (hp : p.Prime) {q : ℕ} {A : Subgroup S}
    (htr : ∀ Q R, Mx q A Q → Mx q A R → ∃ K : Subgroup S, K ≤ centralizer (A : Set S) ∧
      centralizer (A : Set S) ≤ normalizer (K : Set S) ∧ ¬ p ∣ Nat.card K ∧
      ∃ k ∈ K, ∀ x, x ∈ R ↔ k⁻¹ * x * k ∈ Q) :
    ∃ K : Subgroup S, K ≤ centralizer (A : Set S) ∧ ¬ p ∣ Nat.card K ∧
      ∀ Q R, Mx q A Q → Mx q A R → ∃ k ∈ K, R = MulAut.conj k • Q := by
  let C := centralizer (A : Set S)
  obtain ⟨K, -, hK⟩ := Finite.exists_le_maximal
    (p := fun K : Subgroup C => K.Normal ∧ ¬ p ∣ Nat.card K) (a := ⊥)
    ⟨inferInstance, by rw [Subgroup.card_bot]; exact hp.not_dvd_one⟩
  refine ⟨K.map C.subtype, map_subtype_le _, ?_, ?_⟩
  · rw [Subgroup.card_map_of_injective C.subtype_injective]; exact hK.prop.2
  · intro Q R hQ hR
    obtain ⟨L, l1, l2, l3, k, hk, h⟩ := htr Q R hQ hR
    have h1 : (L.subgroupOf C).Normal := normal_subgroupOf_of_le_normalizer l2
    have h2 : ¬ p ∣ Nat.card (L.subgroupOf C) := by
      rwa [Nat.card_congr (subgroupOfEquivOfLe l1).toEquiv]
    have h3 := hK.prop.1
    have h4 : L.subgroupOf C ≤ K := le_sup_left.trans (hK.le_of_ge (y := L.subgroupOf C ⊔ K)
      ⟨inferInstance, sup_p' hp _ _ hK.prop.1 h2 hK.prop.2⟩ le_sup_right)
    refine ⟨k, ⟨⟨k, l1 hk⟩, h4 (mem_subgroupOf.2 hk), rfl⟩, ?_⟩
    ext x
    rw [mem_conj]; exact h x

/-- A `p`-group that normalizes `A` leaves some maximal `A`-invariant `q`-subgroup invariant. -/
theorem fixed {S : Type*} [Group S] [Finite S] {p : ℕ} (hp : p.Prime) {q : ℕ} {A P K : Subgroup S}
    (hP : IsPGroup p P) (hPA : P ≤ normalizer (A : Set S)) (hKA : K ≤ centralizer (A : Set S))
    (hK : ¬ p ∣ Nat.card K) (htr : ∀ Q R, Mx q A Q → Mx q A R → ∃ k ∈ K, R = MulAut.conj k • Q)
    {Q0 : Subgroup S} (hQ0 : Mx q A Q0) : ∃ Q, Mx q A Q ∧ P ≤ normalizer (Q : Set S) := by
  have : Fact p.Prime := ⟨hp⟩
  have hKN : K ≤ normalizer (A : Set S) := hKA.trans (centralizer_le_normalizer _)
  let Ω := {Q : Subgroup S // Mx q A Q}
  let act (H : Subgroup S) (hH : H ≤ normalizer (A : Set S)) : MulAction H Ω :=
    { smul := fun g Q => ⟨MulAut.conj (g : S) • (Q : Subgroup S), mx_conj Q.2 (hH g.2)⟩
      one_smul := fun Q => Subtype.ext (by
        change MulAut.conj ((1 : H) : S) • (Q : Subgroup S) = Q
        rw [OneMemClass.coe_one, map_one, one_smul])
      mul_smul := fun g h Q => Subtype.ext (by
        change MulAut.conj ((g * h : H) : S) • (Q : Subgroup S) =
          MulAut.conj (g : S) • MulAut.conj (h : S) • (Q : Subgroup S)
        rw [Subgroup.coe_mul, map_mul, mul_smul]) }
  have hc : ¬ p ∣ Nat.card Ω := by
    let _ := act K hKN
    have ht : MulAction.IsPretransitive K Ω := ⟨fun Q R => by
      obtain ⟨k, hk, h⟩ := htr Q R Q.2 R.2
      exact ⟨⟨k, hk⟩, Subtype.ext h.symm⟩⟩
    rw [← MulAction.index_stabilizer_of_transitive (G := K) (⟨Q0, hQ0⟩ : Ω)]
    exact fun h => hK (h.trans (Subgroup.index_dvd_card _))
  let _ := act P hPA
  obtain ⟨Q, hQ⟩ := hP.nonempty_fixed_point_of_prime_not_dvd_card Ω hc
  refine ⟨Q, Q.2, fun g hg => mem_normalizer_iff''.2 fun x => ?_⟩
  have h1 : MulAut.conj g • (Q : Subgroup S) = Q := congrArg Subtype.val (hQ ⟨g, hg⟩)
  rw [← mem_conj, h1]

/-- **Step 1.** If `N(Q)` is in `M` for one maximal `A`-invariant `q`-subgroup `Q`, then `N(P)` is in
`M`. -/
theorem np_le {S : Type*} [Group S] [Finite S] {p : ℕ} (hp : p.Prime) {q : ℕ} {A P M : Subgroup S}
    (hP : IsPGroup p P) (hAP : A ≤ P) (hPA : P ≤ normalizer (A : Set S))
    (htr : ∀ Q R, Mx q A Q → Mx q A R → ∃ K : Subgroup S, K ≤ centralizer (A : Set S) ∧
      centralizer (A : Set S) ≤ normalizer (K : Set S) ∧ ¬ p ∣ Nat.card K ∧
      ∃ k ∈ K, ∀ x, x ∈ R ↔ k⁻¹ * x * k ∈ Q)
    (hCM : centralizer (A : Set S) ≤ M) {Q0 : Subgroup S} (hQ0 : Mx q A Q0)
    (hNQ : normalizer (Q0 : Set S) ≤ M) : normalizer (P : Set S) ≤ M := by
  obtain ⟨K, k1, k2, k3⟩ := unif hp htr
  obtain ⟨Q, hQ, hPQ⟩ := fixed hp hP hPA k1 k2 k3 hQ0
  have hmem : ∀ (g : S) (X : Subgroup S), MulAut.conj g • X = X → g ∈ normalizer (X : Set S) := by
    intro g X h
    refine mem_normalizer_iff''.2 fun x => ?_
    rw [← mem_conj, h]
  intro n hn
  -- the conjugate of `Q` by `n` is maximal
  have h1 : A ≤ normalizer ((MulAut.conj n • Q : Subgroup S) : Set S) :=
    conj_norm fun a ha => hPQ ((mem_normalizer_iff''.1 hn a).1 (hAP ha))
  obtain ⟨R, hR, hRm⟩ := mx_ex (conj_p hQ.1 n) h1
  have hcard : ∀ (g : S) (X : Subgroup S), Nat.card (MulAut.conj g • X : Subgroup S) = Nat.card X :=
    fun g X => Subgroup.card_map_of_injective (MulAut.conj g).injective
  obtain ⟨k, hk, hkR⟩ := k3 Q R hQ hRm
  have h2 : MulAut.conj n • Q = R := Subgroup.eq_of_le_of_card_ge hR (by rw [hkR, hcard, hcard])
  obtain ⟨j, hj, hjQ⟩ := k3 Q0 Q hQ0 hQ
  have h3 : (k * j)⁻¹ * (n * j) ∈ normalizer (Q0 : Set S) := by
    apply hmem
    have h4 : MulAut.conj (n * j) • Q0 = MulAut.conj (k * j) • Q0 := by
      rw [map_mul, map_mul, mul_smul, mul_smul, ← hjQ, h2, hkR]
    rw [map_mul, mul_smul, h4, smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  have hkM := hCM (k1 hk)
  have hjM := hCM (k1 hj)
  have h5 := M.mul_mem (M.mul_mem (M.mul_mem hkM hjM) (hNQ h3)) (M.inv_mem hjM)
  have h6 : k * j * ((k * j)⁻¹ * (n * j)) * j⁻¹ = n := by group
  rwa [h6] at h5

end L95
end

section
open Subgroup
open scoped commutatorElement
namespace L95

/-- An abelian group of exponent `p`. -/
abbrev EA {S : Type*} [Group S] (p : ℕ) (E : Subgroup S) : Prop :=
  (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) ∧ ∀ a ∈ E, a ^ p = 1

theorem pgrp_ne_top {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ∃ a b : S, a * b ≠ b * a) {q : ℕ} (hq : q.Prime) {Q : Subgroup S} (hQ : IsPGroup q Q) :
    Q ≠ ⊤ := by
  rintro rfl
  have : Fact q.Prime := ⟨hq⟩
  have h1 : IsPGroup q S := hQ.of_equiv Subgroup.topEquiv
  have h2 := h1.center_nontrivial
  obtain ⟨a, b, h⟩ := hnc
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (center S) inferInstance with h3 | h3
  · exact (Subgroup.nontrivial_iff_ne_bot _).1 h2 h3
  · exact h (mem_center_iff.1 (h3 ▸ mem_top b) a)

theorem norm_ne_top {S : Type*} [Group S] [IsSimpleGroup S] {N : Subgroup S} (h1 : N ≠ ⊥)
    (h2 : N ≠ ⊤) : normalizer (N : Set S) ≠ ⊤ := fun h => by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal N (normalizer_eq_top_iff.1 h) with h3 | h3
  · exact h1 h3
  · exact h2 h3

theorem coatom_over {S : Type*} [Group S] [Finite S] {N : Subgroup S} (h : N ≠ ⊤) :
    ∃ M, IsCoatom M ∧ N ≤ M := (eq_top_or_exists_le_coatom N).resolve_left h

theorem no_two {S : Type*} [Group S] [Finite S] (hodd : Odd (Nat.card S)) {q : ℕ} {x : S}
    (hx : x ≠ 1) {k : ℕ} (hk : x ^ q ^ k = 1) : q ≠ 2 := by
  rintro rfl
  have h1 : orderOf x ∣ 2 ^ k := orderOf_dvd_of_pow_eq_one hk
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h1
  have h2 : orderOf x ∣ Nat.card S := orderOf_dvd_natCard x
  rcases j with _ | j
  · rw [pow_zero] at hj; exact hx (orderOf_eq_one_iff.1 hj)
  · rw [hj] at h2
    have h3 : 2 ∣ Nat.card S := (dvd_pow_self 2 j.succ_ne_zero).trans h2
    exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 h3)

theorem rank_sub {S : Type*} [Group S] {q : ℕ} {D : Subgroup S}
    (hE : ∀ E ≤ D, EA q E → Nat.card E ≠ q ^ 3) (E : Subgroup D)
    (h1 : ∀ a ∈ E, ∀ b ∈ E, a * b = b * a) (h2 : ∀ a ∈ E, a ^ q = 1) : Nat.card E ≠ q ^ 3 := by
  have h3 := hE (E.map D.subtype) (map_subtype_le _) ⟨?_, ?_⟩
  · rwa [Subgroup.card_map_of_injective D.subtype_injective] at h3
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact congrArg Subtype.val (h1 a ha b hb)
  · rintro _ ⟨a, ha, rfl⟩
    exact congrArg Subtype.val (h2 a ha)

theorem eq_of_aut {S : Type*} [Group S] {D : Subgroup S} {g : S}
    (hg : g ∈ normalizer (D : Set S)) (h : normalizerMonoidHom D ⟨g, hg⟩ = 1) :
    ∀ d ∈ D, g * d = d * g := by
  intro d hd
  have h1 := congrArg Subtype.val (DFunLike.congr_fun h ⟨d, hd⟩)
  have h2 : g * d * g⁻¹ = d := h1
  exact mul_inv_eq_iff_eq_mul.1 h2

/-- Elements of order a power of `r` in the commutator subgroup centralize small `q`-groups. -/
theorem triv1 {S : Type} [Group S] [Finite S] (hodd : Odd (Nat.card S)) {D H : Subgroup S}
    (hHD : H ≤ normalizer (D : Set S)) (hH : Group.IsSolvable H) {q r : ℕ} (hq : q.Prime)
    (hr : r.Prime) (hrq : r ≠ q) (hD : IsPGroup q D) (hE : ∀ E ≤ D, EA q E → Nat.card E ≠ q ^ 3)
    {g : S} (hg : g ∈ ⁅H, H⁆) {k : ℕ} (hk : g ^ r ^ k = 1) : ∀ d ∈ D, g * d = d * g := by
  by_cases hD1 : ∀ d ∈ D, d = 1
  · intro d hd; rw [hD1 d hd, mul_one, one_mul]
  push Not at hD1
  obtain ⟨x, hx, hx1⟩ := hD1
  obtain ⟨j, hj⟩ := hD ⟨x, hx⟩
  have hq2 := no_two hodd hx1 (congrArg Subtype.val hj)
  have hHo : Odd (Nat.card H) := hodd.of_dvd_nat (Subgroup.card_subgroup_dvd_card H)
  rw [← Subgroup.map_subtype_commutator H] at hg
  obtain ⟨g, hg, rfl⟩ := hg
  have h1 := Fit57.act_pow hHo hq hr hq2 hrq D hD (rank_sub hE)
    ((normalizerMonoidHom D).comp (Subgroup.inclusion hHD)) k g hg (Subtype.ext hk)
  exact eq_of_aut (hHD g.2) h1

theorem triv2 {S : Type} [Group S] [Finite S] (hodd : Odd (Nat.card S)) {D : Subgroup S}
    {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hrq : q < r) (hD : IsPGroup q D)
    (hE : ∀ E ≤ D, EA q E → Nat.card E ≠ q ^ 3) {g : S} (hg : g ∈ normalizer (D : Set S)) {k : ℕ}
    (hk : g ^ r ^ k = 1) : ∀ d ∈ D, g * d = d * g := by
  by_cases hD1 : ∀ d ∈ D, d = 1
  · intro d hd; rw [hD1 d hd, mul_one, one_mul]
  push Not at hD1
  obtain ⟨x, hx, hx1⟩ := hD1
  obtain ⟨j, hj⟩ := hD ⟨x, hx⟩
  have hq2 := no_two hodd hx1 (congrArg Subtype.val hj)
  exact eq_of_aut hg (Fit57.act_big_pow hq hr hq2 hrq D hD (rank_sub hE)
    (normalizerMonoidHom D) k ⟨g, hg⟩ (Subtype.ext hk))

/-- The data that `fitS` gives. -/
structure Fit {S : Type*} [Group S] (M F : Subgroup S) (O : ℕ → Subgroup S) : Prop where
  le : F ≤ M
  nor : M ≤ normalizer (F : Set S)
  nil : Group.IsNilpotent F
  big : ∀ N : Subgroup S, N ≤ M → M ≤ normalizer (N : Set S) → Group.IsNilpotent N → N ≤ F
  gen : ∀ X : Subgroup S, (∀ l, l.Prime → O l ≤ X) → F ≤ X
  ole : ∀ l, l.Prime → O l ≤ F
  onor : ∀ l, l.Prime → M ≤ normalizer (O l : Set S)
  op : ∀ l, l.Prime → IsPGroup l (O l)
  mem : ∀ l, l.Prime → ∀ u ∈ F, (∃ j : ℕ, u ^ l ^ j = 1) → u ∈ O l

/-- In the case of small rank the commutator subgroup of `M` is in the Fitting subgroup. -/
theorem comm_in {S : Type} [Group S] [Finite S] (hodd : Odd (Nat.card S))
    (h57 : ∀ (G : Type) [Group G] [Finite G], Odd (Nat.card G) → Group.IsSolvable G →
      ∀ F : Subgroup G, F.Normal → Group.IsNilpotent F →
      (∀ N : Subgroup G, N.Normal → Group.IsNilpotent N → N ≤ F) →
      (∀ (p : ℕ) (E : Subgroup G), p.Prime → E ≤ F → (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) →
        (∀ a ∈ E, a ^ p = 1) → Nat.card E < p ^ 3) → commutator G ≤ F)
    {M F : Subgroup S} {O : ℕ → Subgroup S} (hF : Fit M F O) (hM : Group.IsSolvable M)
    (low : ∀ l E, l.Prime → E ≤ F → EA l E → Nat.card E < l ^ 3) :
    ∀ x ∈ M, ∀ y ∈ M, x * y * x⁻¹ * y⁻¹ ∈ F := by
  have hinj := M.subtype_injective
  have h1 := h57 M (hodd.of_dvd_nat (Subgroup.card_subgroup_dvd_card M)) hM (F.subgroupOf M)
    (normal_subgroupOf_of_le_normalizer hF.nor)
    (by have := hF.nil; exact Group.nilpotent_of_mulEquiv (subgroupOfEquivOfLe hF.le).symm)
    (fun N n1 n2 => by
      refine Subgroup.map_le_iff_le_comap.1 (hF.big _ (map_subtype_le _) ?_
        (Group.nilpotent_of_mulEquiv (N.equivMapOfInjective M.subtype hinj)))
      have h10 := le_normalizer_map (H := N) M.subtype
      rwa [normalizer_eq_top_iff.2 n1, ← MonoidHom.range_eq_map, range_subtype] at h10)
    (fun p E hp e1 e2 e3 => by
      rw [← Subgroup.card_map_of_injective hinj]
      refine low p _ hp (Subgroup.map_le_iff_le_comap.2 e1) ⟨?_, ?_⟩
      · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        exact congrArg Subtype.val (e2 a ha b hb)
      · rintro _ ⟨a, ha, rfl⟩
        exact congrArg Subtype.val (e3 a ha))
  intro x hx y hy
  exact h1 (commutator_mem_commutator (mem_top (⟨x, hx⟩ : M)) (mem_top (⟨y, hy⟩ : M)))

end L95
end

section
open Subgroup
open scoped commutatorElement
namespace L95

theorem pow_l {S : Type*} [Group S] {l : ℕ} {E : Subgroup S} (h : EA l E) :
    ∀ u ∈ E, ∃ j : ℕ, u ^ l ^ j = 1 := fun u hu => ⟨1, by rw [pow_one]; exact h.2 u hu⟩

theorem fit_of {S : Type*} [Group S] [Finite S] (M : Subgroup S) : ∃ F O, Fit M F O := by
  obtain ⟨F, O, h1, h2, h3, h4, h5, h6⟩ := fitS M
  exact ⟨F, O, h1, h2, h3, h4, h5, fun l hl => (h6 l hl).1, fun l hl => (h6 l hl).2.1,
    fun l hl => (h6 l hl).2.2.1, fun l hl => (h6 l hl).2.2.2⟩

/-- A `q`-subgroup of `M` that normalizes a Sylow `q`-subgroup of `M` is in it. -/
theorem in_sylow {S : Type*} [Group S] [Finite S] {q : ℕ} (hq : q.Prime) {M : Subgroup S}
    (T : Sylow q M) {X : Subgroup S} (hXM : X ≤ M) (hX : IsPGroup q X)
    (hXT : X ≤ normalizer ((T : Subgroup M).map M.subtype : Set S)) :
    X ≤ (T : Subgroup M).map M.subtype := by
  have : Fact q.Prime := ⟨hq⟩
  have h1 : IsPGroup q (X.subgroupOf M) := hX.of_equiv (subgroupOfEquivOfLe hXM).symm
  have h2 := h1.inf_normalizer_sylow T
  intro x hx
  have h3 : (⟨x, hXM hx⟩ : M) ∈ normalizer ((T : Subgroup M) : Set M) := by
    refine mem_normalizer_iff.2 fun y => ?_
    have h4 := mem_normalizer_iff.1 (hXT hx) y
    have h5 : ∀ z : M, (z : S) ∈ (T : Subgroup M).map M.subtype ↔ z ∈ (T : Subgroup M) := by
      intro z
      exact Subgroup.mem_map_iff_mem M.subtype_injective
    rw [h5] at h4
    exact h4.trans (h5 (⟨x, hXM hx⟩ * y * ⟨x, hXM hx⟩⁻¹))
  have h6 : (⟨x, hXM hx⟩ : M) ∈ X.subgroupOf M ⊓ normalizer ((T : Subgroup M) : Set M) :=
    ⟨mem_subgroupOf.2 hx, h3⟩
  have h7 := h2.le h6
  exact ⟨_, h7.2, rfl⟩

/-- **Step 2, small rank.** The Sylow subgroup for the largest prime is normal. -/
theorem big_normal {S : Type} [Group S] [Finite S] (hodd : Odd (Nat.card S))
    {M F : Subgroup S} {O : ℕ → Subgroup S} (hF : Fit M F O)
    (low : ∀ l E, l.Prime → E ≤ F → EA l E → Nat.card E < l ^ 3)
    (hc : ∀ x ∈ M, ∀ y ∈ M, x * y * x⁻¹ * y⁻¹ ∈ F) {q : ℕ} (hq : q.Prime)
    (hmax : ∀ l, l.Prime → l ∣ Nat.card M → l ≤ q) (T : Sylow q M) :
    M ≤ normalizer ((T : Subgroup M).map M.subtype : Set S) := by
  have : Fact q.Prime := ⟨hq⟩
  set U : Subgroup S := (T : Subgroup M).map M.subtype with hU
  have hUM : U ≤ M := map_subtype_le _
  have hUp : IsPGroup q U := T.isPGroup'.map _
  -- the Fitting subgroup normalizes `U`
  have h1 : F ≤ normalizer (U : Set S) := by
    refine hF.gen _ fun l hl => ?_
    by_cases hlq : l = q
    · subst hlq
      -- `O l` is normal, so it is in the Sylow subgroup
      have h2 : ((O l).subgroupOf M).Normal := normal_subgroupOf_of_le_normalizer (hF.onor l hl)
      have h3 : IsPGroup l ((O l).subgroupOf M) :=
        (hF.op l hl).of_equiv (subgroupOfEquivOfLe ((hF.ole l hl).trans hF.le)).symm
      have h4 : (O l).subgroupOf M ≤ T := by
        have h5 := T.is_maximal' (Q := (O l).subgroupOf M ⊔ T) (h3.to_sup_of_normal_left T.isPGroup')
          le_sup_right
        exact le_sup_left.trans h5.le
      refine le_trans ?_ le_normalizer
      intro x hx
      exact ⟨⟨x, hF.le (hF.ole l hl hx)⟩, h4 (mem_subgroupOf.2 hx), rfl⟩
    · by_cases hb : O l = ⊥
      · rw [hb]; exact bot_le
      have hd : l ∣ Nat.card M := by
        have : Fact l.Prime := ⟨hl⟩
        have : Nontrivial (O l) := (Subgroup.nontrivial_iff_ne_bot _).2 hb
        obtain ⟨n, hn, h⟩ := (hF.op l hl).nontrivial_iff_card.1 this
        exact ((dvd_pow_self l hn.ne').trans h.symm.dvd).trans
          (Subgroup.card_dvd_of_le ((hF.ole l hl).trans hF.le))
      have hlt : l < q := lt_of_le_of_ne (hmax l hl hd) hlq
      have h6 : ∀ u ∈ U, ∀ d ∈ O l, u * d = d * u := by
        intro u hu
        obtain ⟨j, hj⟩ := hUp ⟨u, hu⟩
        exact triv2 hodd hl hq hlt (hF.op l hl)
          (fun E e1 e2 => (low l E hl (e1.trans (hF.ole l hl)) e2).ne)
          (hF.onor l hl (hUM hu)) (congrArg Subtype.val hj)
      refine le_trans ?_ (centralizer_le_normalizer _)
      intro d hd
      exact mem_centralizer_iff.2 fun u hu => h6 u hu d hd
  intro m hm
  have h7 : ∀ m ∈ M, ∀ x ∈ U, m * x * m⁻¹ ∈ U := by
    intro m hm x hx
    have h8 : m * x * m⁻¹ ∈ normalizer (U : Set S) := by
      have h9 := (normalizer (U : Set S)).mul_mem (h1 (hc m hm x (hUM hx))) (le_normalizer hx)
      have : m * x * m⁻¹ * x⁻¹ * x = m * x * m⁻¹ := by group
      rwa [this] at h9
    have h10 : zpowers (m * x * m⁻¹) ≤ U := by
      refine in_sylow hq T ?_ ?_ ?_
      · rw [zpowers_le]; exact M.mul_mem (M.mul_mem hm (hUM hx)) (M.inv_mem hm)
      · have h11 : zpowers (m * x * m⁻¹) ≤ U.map (MulAut.conj m).toMonoidHom := by
          rw [zpowers_le]; exact ⟨x, hx, rfl⟩
        exact (hUp.map _).to_le h11
      · rw [zpowers_le]; exact h8
    exact h10 (mem_zpowers _)
  refine mem_normalizer_iff.2 fun x => ⟨h7 m hm x, fun h => ?_⟩
  have h12 := h7 m⁻¹ (M.inv_mem hm) _ h
  have : m⁻¹ * (m * x * m⁻¹) * m⁻¹⁻¹ = x := by group
  rwa [this] at h12

/-- **Step 2.** For each maximal `M` over `A` there is a maximal `A`-invariant `q`-subgroup with
normalizer in `M`. -/
theorem six {S : Type} [Group S] [Finite S] [IsSimpleGroup S] (hodd : Odd (Nat.card S))
    (hsol : ∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) (hnc : ∃ a b : S, a * b ≠ b * a)
    (h57 : ∀ (G : Type) [Group G] [Finite G], Odd (Nat.card G) → Group.IsSolvable G →
      ∀ F : Subgroup G, F.Normal → Group.IsNilpotent F →
      (∀ N : Subgroup G, N.Normal → Group.IsNilpotent N → N ≤ F) →
      (∀ (p : ℕ) (E : Subgroup G), p.Prime → E ≤ F → (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) →
        (∀ a ∈ E, a ^ p = 1) → Nat.card E < p ^ 3) → commutator G ≤ F)
    (h94 : ∀ (M N : Subgroup S) (p : ℕ) (E : Subgroup S), IsCoatom M → N ≤ M →
      M ≤ normalizer (N : Set S) → Group.IsNilpotent N → p.Prime → E ≤ N →
      (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) → (∀ a ∈ E, a ^ p = 1) → p ^ 3 ≤ Nat.card E →
      ∀ B : Subgroup S, (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ a ∈ B, a ^ p = 1) →
        p ^ 3 ≤ Nat.card B → ∃! L : Subgroup S, IsCoatom L ∧ B ≤ L)
    {p : ℕ} (hp : p.Prime) {A E M : Subgroup S} (hM : IsCoatom M) (hAM : A ≤ M)
    (hA : IsPGroup p A) (hEA : E ≤ A) (hE : EA p E) (hE3 : p ^ 3 ≤ Nat.card E)
    (hno : ∀ M N E' : Subgroup S, IsCoatom M → N ≤ M → M ≤ normalizer (N : Set S) →
      Group.IsNilpotent N → E' ≤ N → EA p E' → Nat.card E' < p ^ 3) :
    ∃ q, q.Prime ∧ q ≠ p ∧ ∃ Q, Mx q A Q ∧ normalizer (Q : Set S) ≤ M := by
  classical
  obtain ⟨F, O, hF⟩ := fit_of M
  by_cases low : ∀ l E, l.Prime → E ≤ F → EA l E → Nat.card E < l ^ 3
  · have hMs := hsol M hM.1
    have hc := comm_in hodd h57 hF hMs low
    have hEb : p ∣ Nat.card E := by
      have : Fact p.Prime := ⟨hp⟩
      have h1 : IsPGroup p E := hA.to_le hEA
      obtain ⟨n, hn⟩ := (IsPGroup.iff_card).1 h1
      rcases n with _ | n
      · rw [hn, pow_zero] at hE3
        exact absurd hE3 (not_le.2 (Nat.one_lt_pow (by norm_num) hp.one_lt))
      · rw [hn]; exact dvd_pow_self p n.succ_ne_zero
    have hpM : p ∣ Nat.card M := hEb.trans (Subgroup.card_dvd_of_le (hEA.trans hAM))
    have hM0 : Nat.card M ≠ 0 := Nat.card_pos.ne'
    obtain ⟨q, hq1, hq2⟩ := (Nat.card M).primeFactors.exists_max_image id
      ⟨p, Nat.mem_primeFactors.2 ⟨hp, hpM, hM0⟩⟩
    have hq := Nat.prime_of_mem_primeFactors hq1
    have hqM := Nat.dvd_of_mem_primeFactors hq1
    have : Fact q.Prime := ⟨hq⟩
    let T : Sylow q M := default
    have hN := big_normal hodd hF low hc hq
      (fun l hl hd => hq2 l (Nat.mem_primeFactors.2 ⟨hl, hd, hM0⟩)) T
    set U : Subgroup S := (T : Subgroup M).map M.subtype with hU
    have hUM : U ≤ M := map_subtype_le _
    have hUp : IsPGroup q U := T.isPGroup'.map _
    have hU1 : U ≠ ⊥ := by
      intro h
      have h1 : (T : Subgroup M) = ⊥ := by
        rw [← Subgroup.map_eq_bot_iff_of_injective _ M.subtype_injective]; exact h
      have h2 := T.dvd_card_of_dvd_card hqM
      rw [h1, Subgroup.card_bot] at h2
      exact hq.not_dvd_one h2
    have hUt : normalizer (U : Set S) ≠ ⊤ := norm_ne_top hU1 (pgrp_ne_top hnc hq hUp)
    have hNM : normalizer (U : Set S) = M := (hM.le_iff.1 hN).resolve_left hUt
    refine ⟨q, hq, ?_, U, ⟨hUp, hAM.trans hN, ?_⟩, hNM.le⟩
    · rintro rfl
      have h1 : A ≤ U := in_sylow hq T hAM hA (hAM.trans hN)
      have h2 : Group.IsNilpotent U := hUp.isNilpotent
      exact absurd (hno M U E hM hUM hN h2 (hEA.trans h1) hE) (not_lt.2 hE3)
    · intro R hR _ hUR
      by_contra hne
      have h1 : Group.IsNilpotent R := hR.isNilpotent
      have h2 : U.subgroupOf R < ⊤ := lt_top_iff_ne_top.2 fun h =>
        hne (le_antisymm (subgroupOf_eq_top.1 h) hUR)
      have h3 := Group.normalizerCondition_of_isNilpotent (G := R) _ h2
      obtain ⟨x, hx1, hx2⟩ := SetLike.exists_of_lt h3
      have h4 : (x : S) ∈ normalizer (U : Set S) := by
        refine mem_normalizer_iff.2 fun y => ?_
        constructor
        · intro hy
          exact (mem_normalizer_iff.1 hx1 ⟨y, hUR hy⟩).1 hy
        · intro hy
          have h5 : y ∈ R := by
            have h6 := R.mul_mem (R.mul_mem (R.inv_mem x.2) (hUR hy)) x.2
            have : (x : S)⁻¹ * (x * y * (x : S)⁻¹) * x = y := by group
            rwa [this] at h6
          exact (mem_normalizer_iff.1 hx1 ⟨y, h5⟩).2 hy
      have h7 : zpowers (x : S) ≤ U := by
        refine in_sylow hq T ?_ (hR.to_le ?_) ?_
        · rw [zpowers_le]; exact hNM ▸ h4
        · rw [zpowers_le]; exact x.2
        · rw [zpowers_le]; exact h4
      exact hx2 (h7 (mem_zpowers _))
  · push Not at low
    obtain ⟨l, E', hl, e1, e2, e3⟩ := low
    have hlp : l ≠ p := by
      rintro rfl
      exact absurd (hno M F E' hM hF.le hF.nor hF.nil e1 e2) (not_lt.2 e3)
    have hEO : E' ≤ O l := fun u hu => hF.mem l hl u (e1 hu) (pow_l e2 u hu)
    obtain ⟨Q, hQ1, hQ⟩ := mx_ex (hF.op l hl) (hAM.trans (hF.onor l hl))
    refine ⟨l, hl, hlp, Q, hQ, ?_⟩
    have hun := h94 M F l E' hM hF.le hF.nor hF.nil hl e1 e2.1 e2.2 e3 E' e2.1 e2.2 e3
    have hQ0 : Q ≠ ⊥ := by
      rintro rfl
      have h1 : E' = ⊥ := le_bot_iff.1 (hEO.trans hQ1)
      rw [h1, Subgroup.card_bot] at e3
      exact absurd e3 (not_le.2 (Nat.one_lt_pow (by norm_num) hl.one_lt))
    obtain ⟨L, hL, hQL⟩ := coatom_over (norm_ne_top hQ0 (pgrp_ne_top hnc hl hQ.1))
    have h2 : L = M := hun.unique ⟨hL, (hEO.trans hQ1).trans (le_normalizer.trans hQL)⟩
      ⟨hM, e1.trans hF.le⟩
    exact h2 ▸ hQL

end L95
end

section
open Subgroup
open scoped commutatorElement
namespace L95

theorem line_card {S : Type*} [Group S] [Finite S] {p : ℕ} (hp : p.Prime) {E : Subgroup S}
    (hE : EA p E) {b c : S} (hb : b ∈ E) (hc : c ∈ E) (hb1 : b ≠ 1) (hcb : c ∉ zpowers b) :
    p ^ 2 ≤ Nat.card (zpowers b ⊔ zpowers c : Subgroup S) := by
  have : Fact p.Prime := ⟨hp⟩
  have hle : zpowers b ⊔ zpowers c ≤ E := sup_le (zpowers_le.2 hb) (zpowers_le.2 hc)
  have h1 : IsPGroup p (zpowers b ⊔ zpowers c : Subgroup S) :=
    (Uniq9.pgroup_of_pow E hE.2).to_le hle
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card).1 h1
  have h2 : Nat.card (zpowers b) = p := by
    rw [Nat.card_zpowers]; exact orderOf_eq_prime (hE.2 b hb) hb1
  have h3 : p < Nat.card (zpowers b ⊔ zpowers c : Subgroup S) := by
    refine lt_of_le_of_ne (h2 ▸ Subgroup.card_le_of_le le_sup_left) fun h => hcb ?_
    have h4 := Subgroup.eq_of_le_of_card_ge (le_sup_left : zpowers b ≤ zpowers b ⊔ zpowers c)
      (by rw [h2, ← h])
    rw [h4]; exact (le_sup_right : zpowers c ≤ zpowers b ⊔ zpowers c) (mem_zpowers c)
  rw [hn] at h3 ⊢
  refine Nat.pow_le_pow_right hp.pos ?_
  by_contra h5
  have h6 : p ^ n ≤ p ^ 1 := Nat.pow_le_pow_right hp.pos (by omega)
  rw [pow_one] at h6
  exact absurd h3 (not_lt.2 h6)

theorem mem_of_zpow {S : Type*} [Group S] {p : ℕ} (hp : p.Prime) {X : Subgroup S} {x : S}
    (hx : x ^ p = 1) {i : ℤ} (hi : x ^ i ∈ X) (h1 : x ^ i ≠ 1) : x ∈ X := by
  have h2 : IsCoprime i (p : ℤ) := by
    rw [isCoprime_comm]
    refine (Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 ?_
    rintro ⟨j, rfl⟩
    exact h1 (by rw [zpow_mul, zpow_natCast, hx, one_zpow])
  obtain ⟨u, v, h⟩ := h2
  have h3 : x = (x ^ i) ^ u := by
    rw [← zpow_mul, mul_comm i u]
    conv_lhs => rw [← zpow_one x, ← h, zpow_add, mul_comm v, zpow_mul x p v, zpow_natCast, hx,
      one_zpow, mul_one]
  rw [h3]; exact X.zpow_mem hi u

theorem compl {S : Type*} [Group S] [Finite S] {p : ℕ} (hp : p.Prime) {E : Subgroup S}
    (hE : EA p E) (hE3 : p ^ 3 ≤ Nat.card E) {b : S} (hb : b ∈ E) (hb1 : b ≠ 1) :
    ∃ B ≤ E, b ∉ B ∧ p ^ 2 ≤ Nat.card B := by
  obtain ⟨B, -, hB⟩ := Finite.exists_le_maximal (p := fun B : Subgroup S => B ≤ E ∧ b ∉ B)
    (a := ⊥) ⟨bot_le, fun h => hb1 (mem_bot.1 h)⟩
  have hBE := hB.prop.1
  have hbB := hB.prop.2
  refine ⟨B, hBE, hbB, ?_⟩
  have hcomm : ∀ x ∈ E, ∀ y, y ∈ B ⊔ zpowers x ↔ ∃ c ∈ B, ∃ i : ℤ, c * x ^ i = y := by
    intro x hx y
    have h1 : zpowers x ≤ normalizer (B : Set S) := by
      rw [zpowers_le]
      refine mem_normalizer_iff.2 fun z => ?_
      constructor
      · intro hz
        rw [hE.1 x hx z (hBE hz), mul_inv_cancel_right]; exact hz
      · intro hz
        have h2 := hE.1 x hx _ (hBE hz)
        have h3 : x * z * x⁻¹ = z := by
          have h4 : x * (x * z * x⁻¹) = x * z := by rw [h2]; group
          exact mul_left_cancel h4
        rwa [h3] at hz
    rw [← SetLike.mem_coe, Subgroup.coe_mul_of_right_le_normalizer_left B (zpowers x) h1, Set.mem_mul]
    constructor
    · rintro ⟨c, hc, _, ⟨i, rfl⟩, h⟩; exact ⟨c, hc, i, h⟩
    · rintro ⟨c, hc, i, h⟩; exact ⟨c, hc, _, ⟨i, rfl⟩, h⟩
  have hsup : E ≤ B ⊔ zpowers b := by
    intro x hx
    by_contra hxB
    have h1 : b ∈ B ⊔ zpowers x := by
      by_contra h2
      have h3 := hB.le_of_ge (y := B ⊔ zpowers x) ⟨sup_le hBE (zpowers_le.2 hx), h2⟩ le_sup_left
      exact hxB (le_sup_left (a := B) (h3 (le_sup_right (a := B) (mem_zpowers x))))
    obtain ⟨c, hc, i, h⟩ := (hcomm x hx b).1 h1
    have h4 : x ^ i = c⁻¹ * b := by rw [← h]; group
    refine hxB (mem_of_zpow hp (hE.2 x hx) (i := i) ?_ ?_)
    · rw [h4]
      exact mul_mem (le_sup_left (a := B) (B.inv_mem hc)) (le_sup_right (a := B) (mem_zpowers b))
    · intro h5
      rw [h5, mul_one] at h
      exact hbB (h ▸ hc)
  -- the product map is onto
  have h5 : Nat.card E ≤ Nat.card B * p := by
    have h6 : Nat.card (zpowers b) = p := by
      rw [Nat.card_zpowers]
      have : Fact p.Prime := ⟨hp⟩
      exact orderOf_eq_prime (hE.2 b hb) hb1
    rw [← h6, ← Nat.card_prod]
    have h7 : ∀ x : E, ∃ y : B × zpowers b, (y.1 : S) * y.2 = x := by
      rintro ⟨x, hx⟩
      obtain ⟨c, hc, i, h⟩ := (hcomm b hb x).1 (hsup hx)
      exact ⟨(⟨c, hc⟩, ⟨_, i, rfl⟩), h⟩
    choose f hf using h7
    refine Nat.card_le_card_of_injective f fun x y hxy => Subtype.ext ?_
    rw [← hf x, ← hf y, hxy]
  refine Nat.le_of_mul_le_mul_right ?_ hp.pos
  rw [← pow_succ]; exact hE3.trans h5

theorem not_dvd_q {S : Type*} [Group S] [Finite S] {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q ≠ p) {O : Subgroup S} (hO : IsPGroup q O) : ¬ p ∣ Nat.card O := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card).1 hO
  rw [hn]
  exact fun h => hqp ((Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow h)).symm

/-- **Step 3.** Coprime generation, used two times. -/
theorem cen {S : Type*} [Group S] [Finite S] {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q ≠ p)
    {E X O : Subgroup S} (hE : EA p E) (hE3 : p ^ 3 ≤ Nat.card E)
    (hEX : ∀ b ∈ E, ∀ x ∈ X, b * x * b⁻¹ ∈ X) (hO : IsPGroup q O)
    (hEO : ∀ b ∈ E, ∀ k ∈ O, b * k * b⁻¹ ∈ O)
    (hg : ∀ B ≤ E, p ^ 2 ≤ Nat.card B → ∃ e ∈ B, e ≠ 1 ∧ ∀ k ∈ O, e * k = k * e → k ∈ X) :
    O ≤ X := by
  have : Fact q.Prime := ⟨hq⟩
  have h23 : p ^ 2 ≤ p ^ 3 := Nat.pow_le_pow_right hp.pos (by norm_num)
  have hsolv : ∀ K ≤ O, Group.IsSolvable K := fun K hK => by
    have h1 : Group.IsNilpotent K := (hO.to_le hK).isNilpotent
    infer_instance
  refine gen hp E X hE.1 hE.2 (h23.trans hE3) hEX _ O rfl (hsolv O le_rfl) hEO
    (not_dvd_q hp hq hqp hO) ?_
  intro b hb hb1 k hk hbk
  obtain ⟨B, hBE, hbB, hB⟩ := compl hp hE hE3 hb hb1
  have hK : O ⊓ centralizer {b} ≤ X := by
    refine gen hp B X (fun a ha c hc => hE.1 a (hBE ha) c (hBE hc)) (fun a ha => hE.2 a (hBE ha)) hB
      (fun c hc => hEX c (hBE hc)) _ (O ⊓ centralizer {b}) rfl (hsolv _ inf_le_left) ?_
      (not_dvd_q hp hq hqp (hO.to_le inf_le_left)) ?_
    · rintro c hc x ⟨hx1, hx2⟩
      refine ⟨hEO c (hBE hc) x hx1, ?_⟩
      have h1 : c ∈ centralizer {b} := mem_centralizer_singleton_iff.2 (hE.1 c (hBE hc) b hb)
      exact (centralizer {b}).mul_mem ((centralizer {b}).mul_mem h1 hx2) ((centralizer {b}).inv_mem h1)
    · rintro c hc hc1 x ⟨hx1, hx2⟩ hcx
      have hcb : c ∉ zpowers b := by
        rintro ⟨i, hi⟩
        have hi : b ^ i = c := hi
        exact hbB (mem_of_zpow hp (hE.2 b hb) (i := i) (hi ▸ hc) (hi ▸ hc1))
      obtain ⟨e, he, -, h⟩ := hg _ (sup_le (zpowers_le.2 hb) (zpowers_le.2 (hBE hc)))
        (line_card hp hE hb (hBE hc) hb1 hcb)
      refine h x hx1 ?_
      have h2 : zpowers b ⊔ zpowers c ≤ centralizer {x} := by
        refine sup_le (zpowers_le.2 ?_) (zpowers_le.2 (mem_centralizer_singleton_iff.2 hcx))
        exact mem_centralizer_singleton_iff.2 (mem_centralizer_singleton_iff.1 hx2).symm
      exact mem_centralizer_singleton_iff.1 (h2 he)
  exact hK ⟨hk, mem_centralizer_singleton_iff.2 hbk.symm⟩

theorem good {S : Type*} [Group S] [Finite S]
    (hsol : ∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K)
    (h91 : ∀ (M : Subgroup S) (p : ℕ) (B : Subgroup S), IsCoatom M → p.Prime → B ≤ M →
      (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ a ∈ B, a ^ p = 1) → p ^ 2 ≤ Nat.card B →
      (∀ K : Subgroup S, B ≤ normalizer (K : Set S) → ¬ p ∣ Nat.card K → K ≤ M) →
      ∃! L : Subgroup S, IsCoatom L ∧ B ≤ L)
    {p : ℕ} (hp : p.Prime) {M B : Subgroup S} (hM : IsCoatom M) (hBM : B ≤ M) (hB : EA p B)
    (hB2 : p ^ 2 ≤ Nat.card B) (hn : ¬ ∃! L : Subgroup S, IsCoatom L ∧ B ≤ L) :
    ∃ e ∈ B, e ≠ 1 ∧ ¬ centralizer {e} ≤ M := by
  by_contra hcon
  push Not at hcon
  have hpB : p ∣ Nat.card B := by
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨n, hn⟩ := (IsPGroup.iff_card).1 (Uniq9.pgroup_of_pow B hB.2)
    rcases n with _ | n
    · rw [hn, pow_zero] at hB2
      exact absurd hB2 (not_le.2 (Nat.one_lt_pow (by norm_num) hp.one_lt))
    · rw [hn]; exact dvd_pow_self p n.succ_ne_zero
  refine hn (h91 M p B hM hp hBM hB.1 hB.2 hB2 fun K hK hpK => ?_)
  refine Uniq9.gen hp B M hB.1 hB.2 hB2 hBM _ K rfl (hsol K ?_)
    (fun b hb k hk => (mem_normalizer_iff.1 (hK hb) k).1 hk) hpK
    fun b hb hb1 k _ hbk => hcon b hb hb1 (mem_centralizer_singleton_iff.2 hbk.symm)
  rintro rfl
  rw [Subgroup.card_top] at hpK
  exact hpK (hpB.trans (Subgroup.card_subgroup_dvd_card B))

end L95
end

section
open Subgroup
open scoped commutatorElement
namespace L95

theorem nor_of {S : Type*} [Group S] {H N : Subgroup S}
    (h : ∀ m ∈ H, ∀ x ∈ N, m * x * m⁻¹ ∈ N) : H ≤ normalizer (N : Set S) := by
  intro m hm
  refine mem_normalizer_iff.2 fun x => ⟨h m hm x, fun h1 => ?_⟩
  have h2 := h m⁻¹ (H.inv_mem hm) _ h1
  have : m⁻¹ * (m * x * m⁻¹) * m⁻¹⁻¹ = x := by group
  rwa [this] at h2

/-- Frattini: if `M' ≤ F` then `M` is in every subgroup that contains `F` and `N(P)`. -/
theorem frat {S : Type*} [Group S] [Finite S] {p : ℕ} (hp : p.Prime) (P : Sylow p S)
    {M F X : Subgroup S} (hPM : (P : Subgroup S) ≤ M) (hFM : F ≤ M)
    (hc : ∀ x ∈ M, ∀ y ∈ M, x * y * x⁻¹ * y⁻¹ ∈ F) (hFX : F ≤ X)
    (hPX : normalizer ((P : Subgroup S) : Set S) ≤ X) : M ≤ X := by
  have : Fact p.Prime := ⟨hp⟩
  let N : Subgroup M := (F ⊔ P).subgroupOf M
  have hN : N.Normal := ⟨fun n hn g => by
    refine mem_subgroupOf.2 ?_
    have h1 : (g : S) * n * (g : S)⁻¹ * (n : S)⁻¹ ∈ F ⊔ (P : Subgroup S) :=
      le_sup_left (a := F) (hc g g.2 n n.2)
    have h2 := (F ⊔ (P : Subgroup S)).mul_mem h1 (mem_subgroupOf.1 hn)
    rwa [inv_mul_cancel_right] at h2⟩
  let Q : Sylow p M := P.subtype hPM
  have hQ : ∀ y : M, y ∈ (Q : Subgroup M) ↔ (y : S) ∈ (P : Subgroup S) := fun y => Iff.rfl
  have h3 := Sylow.normalizer_sup_eq_top' (N := N) Q fun y hy =>
    mem_subgroupOf.2 (le_sup_right (a := F) ((hQ y).1 hy))
  have h4 : normalizer ((Q : Subgroup M) : Set M) ⊔ N ≤ X.comap M.subtype := by
    refine sup_le ?_ ?_
    · intro x hx
      refine hPX (mem_normalizer_iff.2 fun y => ?_)
      constructor
      · intro hy
        exact (mem_normalizer_iff.1 hx ⟨y, hPM hy⟩).1 hy
      · intro hy
        have h5 : y ∈ M := by
          have h6 : (x : S)⁻¹ * (x * y * (x : S)⁻¹) * x ∈ M :=
            M.mul_mem (M.mul_mem (M.inv_mem x.2) (hPM hy)) x.2
          have : (x : S)⁻¹ * (x * y * (x : S)⁻¹) * x = y := by group
          rwa [this] at h6
        exact (mem_normalizer_iff.1 hx ⟨y, h5⟩).2 hy
    · intro x hx
      exact sup_le hFX (le_normalizer.trans hPX) (mem_subgroupOf.1 hx)
  intro m hm
  have h7 : (⟨m, hm⟩ : M) ∈ normalizer ((Q : Subgroup M) : Set M) ⊔ N := by
    have h8 : (⟨m, hm⟩ : M) ∈ (⊤ : Subgroup M) := mem_top _
    rw [← h3] at h8; exact h8
  exact h4 h7

theorem lemma95 (S : Type) [Group S] [Finite S] [IsSimpleGroup S] (hodd : Odd (Nat.card S))
    (hsol : ∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) (hnc : ∃ a b : S, a * b ≠ b * a)
    (ht : ∀ (p q : ℕ) (P : Sylow p S) (A E Q R : Subgroup S), p.Prime → q.Prime → q ≠ p → A ≤ P →
      P.1 ≤ normalizer A → (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → P.1 ⊓ centralizer A ≤ A → E ≤ A →
      (∀ e ∈ E, e ^ p = 1) → p ^ 3 ≤ Nat.card E → Mx q A Q → Mx q A R →
      ∃ K : Subgroup S, K ≤ centralizer A ∧ centralizer A ≤ normalizer (K : Set S) ∧
        ¬ p ∣ Nat.card K ∧ ∃ k ∈ K, ∀ x, x ∈ R ↔ k⁻¹ * x * k ∈ Q)
    (h57 : ∀ (G : Type) [Group G] [Finite G], Odd (Nat.card G) → Group.IsSolvable G →
      ∀ F : Subgroup G, F.Normal → Group.IsNilpotent F →
      (∀ N : Subgroup G, N.Normal → Group.IsNilpotent N → N ≤ F) →
      (∀ (p : ℕ) (E : Subgroup G), p.Prime → E ≤ F → (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) →
        (∀ a ∈ E, a ^ p = 1) → Nat.card E < p ^ 3) → commutator G ≤ F)
    (h94 : ∀ (M N : Subgroup S) (p : ℕ) (E : Subgroup S), IsCoatom M → N ≤ M →
      M ≤ normalizer (N : Set S) → Group.IsNilpotent N → p.Prime → E ≤ N →
      (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) → (∀ a ∈ E, a ^ p = 1) → p ^ 3 ≤ Nat.card E →
      ∀ B : Subgroup S, (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ a ∈ B, a ^ p = 1) →
        p ^ 3 ≤ Nat.card B → ∃! L : Subgroup S, IsCoatom L ∧ B ≤ L)
    (h91 : ∀ (M : Subgroup S) (p : ℕ) (B : Subgroup S), IsCoatom M → p.Prime → B ≤ M →
      (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ a ∈ B, a ^ p = 1) → p ^ 2 ≤ Nat.card B →
      (∀ K : Subgroup S, B ≤ normalizer (K : Set S) → ¬ p ∣ Nat.card K → K ≤ M) →
      ∃! L : Subgroup S, IsCoatom L ∧ B ≤ L)
    (p : ℕ) (P : Sylow p S) (A E : Subgroup S) (hp : p.Prime) (hAP : A ≤ P)
    (hPA : P.1 ≤ normalizer A) (hAc : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hself : P.1 ⊓ centralizer A ≤ A) (hEA : E ≤ A) (hEp : ∀ e ∈ E, e ^ p = 1)
    (hE3 : p ^ 3 ≤ Nat.card E) : ∃! L : Subgroup S, IsCoatom L ∧ A ≤ L := by
  classical
  by_contra hnu
  have : Fact p.Prime := ⟨hp⟩
  have hE : EA p E := ⟨fun a ha b hb => hAc a (hEA ha) b (hEA hb), hEp⟩
  have hPp : IsPGroup p (P : Subgroup S) := P.isPGroup'
  have hAp : IsPGroup p A := hPp.to_le hAP
  have h23 : p ^ 2 ≤ p ^ 3 := Nat.pow_le_pow_right hp.pos (by norm_num)
  -- no subgroup of `A` is in only one maximal subgroup
  have hnB : ∀ B ≤ A, ¬ ∃! L : Subgroup S, IsCoatom L ∧ B ≤ L := by
    rintro B hB ⟨L, ⟨h1, h2⟩, h3⟩
    obtain ⟨L0, k1, k2⟩ := coatom_over (pgrp_ne_top hnc hp hAp)
    have h4 := h3 L0 ⟨k1, hB.trans k2⟩
    exact hnu ⟨L, ⟨h1, h4 ▸ k2⟩, fun L' h => h3 L' ⟨h.1, hB.trans h.2⟩⟩
  have hno : ∀ M N E' : Subgroup S, IsCoatom M → N ≤ M → M ≤ normalizer (N : Set S) →
      Group.IsNilpotent N → E' ≤ N → EA p E' → Nat.card E' < p ^ 3 := by
    intro M N E' h1 h2 h3 h4 h5 h6
    by_contra h7
    exact hnB E hEA (h94 M N p E' h1 h2 h3 h4 hp h5 h6.1 h6.2 (not_lt.1 h7) E hE.1 hE.2 hE3)
  have hAC : A ≤ centralizer (A : Set S) := fun a ha =>
    mem_centralizer_iff.2 fun b hb => hAc b hb a ha
  -- step 1
  have hNP : ∀ M : Subgroup S, IsCoatom M → centralizer (A : Set S) ≤ M →
      normalizer ((P : Subgroup S) : Set S) ≤ M := by
    intro M hM hCM
    obtain ⟨q, hq, hqp, Q, hQ, hNQ⟩ :=
      six hodd hsol hnc h57 h94 hp hM (hAC.trans hCM) hAp hEA hE hE3 hno
    exact np_le hp hPp hAP hPA (fun Q R hQ hR => ht p q P A E Q R hp hq hqp hAP hPA hAc hself hEA
      hEp hE3 hQ hR) hCM hQ hNQ
  let N : Subgroup S := normalizer ((P : Subgroup S) : Set S)
  have hPN : (P : Subgroup S) ≤ N := le_normalizer
  let P0 : Subgroup S := ⁅(P : Subgroup S), N⁆
  have hP0P : P0 ≤ P := by
    refine Subgroup.commutator_le.2 fun x hx n hn => ?_
    have h1 := (P : Subgroup S).mul_mem hx
      ((mem_normalizer_iff.1 hn x⁻¹).1 ((P : Subgroup S).inv_mem hx))
    have h2 : ⁅x, n⁆ = x * (n * x⁻¹ * n⁻¹) := by rw [commutatorElement_def]; group
    rw [h2]; exact h1
  have hNP0 : N ≤ normalizer (P0 : Set S) := by
    refine nor_of fun n hn x hx => ?_
    have h1 : P0 ≤ P0.comap (MulAut.conj n).toMonoidHom := by
      refine Subgroup.commutator_le.2 fun a ha b hb => ?_
      rw [Subgroup.mem_comap, map_commutatorElement]
      exact Subgroup.commutator_mem_commutator ((mem_normalizer_iff.1 hn a).1 ha)
        (N.mul_mem (N.mul_mem hn hb) (N.inv_mem hn))
    exact h1 hx
  have hpS : p ∣ Nat.card S := by
    refine dvd_trans ?_ (Subgroup.card_subgroup_dvd_card E)
    obtain ⟨n, hn⟩ := (IsPGroup.iff_card).1 (hAp.to_le hEA)
    rcases n with _ | n
    · rw [hn, pow_zero] at hE3
      exact absurd hE3 (not_le.2 (Nat.one_lt_pow (by norm_num) hp.one_lt))
    · rw [hn]; exact dvd_pow_self p n.succ_ne_zero
  have hP01 : P0 ≠ ⊥ := by
    intro h
    have hnc' : ¬ IsMulCommutative S := fun hc => by
      obtain ⟨a, b, hab⟩ := hnc
      exact hab (hc.is_comm.comm a b)
    refine Fit57.sylow_not_central hnc' hp hpS P ?_
    have h1 := Subgroup.commutator_eq_bot_iff_le_centralizer.1 h
    intro n hn
    exact mem_centralizer_iff.2 fun x hx => (mem_centralizer_iff.1 (h1 hx) n hn).symm
  have hP0p : IsPGroup p P0 := hPp.to_le hP0P
  have hEX : ∀ b ∈ E, ∀ x ∈ centralizer (P0 : Set S), b * x * b⁻¹ ∈ centralizer (P0 : Set S) := by
    intro b hb x hx
    have hbN := hNP0 (hPN (hAP (hEA hb)))
    refine mem_centralizer_iff.2 fun y hy => ?_
    have h1 := mem_centralizer_iff.1 hx _ ((mem_normalizer_iff''.1 hbN y).1 hy)
    have h2 : y * (b * x * b⁻¹) = b * ((b⁻¹ * y * b) * x) * b⁻¹ := by group
    have h3 : b * x * b⁻¹ * y = b * (x * (b⁻¹ * y * b)) * b⁻¹ := by group
    rw [h2, h3, h1]
  have hCe : ∀ e ∈ E, centralizer (A : Set S) ≤ centralizer {e} := fun e he =>
    centralizer_le (Set.singleton_subset_iff.2 (hEA he))
  -- step 4: `M` is the only maximal subgroup over the normalizer of `P0`
  have key : ∀ M : Subgroup S, IsCoatom M → centralizer (A : Set S) ≤ M →
      ∀ L : Subgroup S, IsCoatom L → normalizer (P0 : Set S) ≤ L → L = M := by
    intro M hM hCM L hL hPL
    obtain ⟨F, O, hF⟩ := fit_of M
    have hNM := hNP M hM hCM
    have hAM := hAC.trans hCM
    have cenO : ∀ q, q.Prime → q ≠ p → O q ≤ centralizer (P0 : Set S) := by
      intro q hq hqp
      refine cen hp hq hqp hE hE3 hEX (hF.op q hq) (fun b hb k hk =>
        (mem_normalizer_iff.1 (hF.onor q hq (hAM (hEA hb))) k).1 hk) ?_
      intro B hBE hB
      obtain ⟨e, he, he1, h⟩ := good hsol h91 hp hM (hBE.trans (hEA.trans hAM))
        ⟨fun a ha b hb => hE.1 a (hBE ha) b (hBE hb), fun a ha => hE.2 a (hBE ha)⟩ hB
        (hnB B (hBE.trans hEA))
      refine ⟨e, he, he1, fun k hk hek => ?_⟩
      obtain ⟨L', hL', hCL⟩ := coatom_over (Uniq9.cent_ne_top hnc e he1)
      have hNL := hNP L' hL' ((hCe e (hBE he)).trans hCL)
      have hne : L' ≠ M := fun h' => h (h' ▸ hCL)
      have hkL : k ∈ L' := hCL (mem_centralizer_singleton_iff.2 hek.symm)
      have hHD : M ⊓ L' ≤ normalizer ((O q ⊓ L' : Subgroup S) : Set S) := by
        refine nor_of fun m hm x hx => ⟨?_, ?_⟩
        · exact (mem_normalizer_iff.1 (hF.onor q hq hm.1) x).1 hx.1
        · exact L'.mul_mem (L'.mul_mem hm.2 hx.2) (L'.inv_mem hm.2)
      refine mem_centralizer_iff.2 fun g hg => ?_
      obtain ⟨j, hj⟩ := hP0p ⟨g, hg⟩
      refine triv1 hodd hHD (hsol _ fun h' => hM.1 (top_le_iff.1 (h' ▸ inf_le_left))) hq hp hqp.symm
        ((hF.op q hq).to_le inf_le_left) ?_
        (Subgroup.commutator_mono (le_inf (hPN.trans hNM) (hPN.trans hNL)) (le_inf hNM hNL) hg)
        (congrArg Subtype.val hj) k ⟨hk, hkL⟩
      intro E1 e1 e2 e3
      have e4 := (e1.trans inf_le_left).trans (hF.ole q hq)
      have e5 := h94 M F q E1 hM hF.le hF.nor hF.nil hq e4 e2.1 e2.2 e3.ge E1 e2.1 e2.2 e3.ge
      exact hne (e5.unique ⟨hL', e1.trans inf_le_right⟩ ⟨hM, e4.trans hF.le⟩)
    by_cases low : ∀ l E, l.Prime → E ≤ F → EA l E → Nat.card E < l ^ 3
    · have hc := comm_in hodd h57 hF (hsol M hM.1) low
      have hML : M ≤ L := by
        refine (frat hp P (hPN.trans hNM) hF.le hc (X := normalizer (P0 : Set S)) ?_ hNP0).trans hPL
        refine hF.gen _ fun l hl => ?_
        by_cases hlp : l = p
        · subst hlp
          have h1 : IsPGroup l (O l ⊔ (P : Subgroup S) : Subgroup S) :=
            (hF.op l hl).to_sup_of_normal_left' hPp ((hPN.trans hNM).trans (hF.onor l hl))
          have h2 := P.is_maximal' h1 le_sup_right
          exact (le_sup_left.trans h2.le).trans (hPN.trans hNP0)
        · exact (cenO l hl hlp).trans (centralizer_le_normalizer _)
      exact (hM.le_iff.1 hML).resolve_left hL.1
    · push Not at low
      obtain ⟨l, E', hl, e1, e2, e3⟩ := low
      have hlp : l ≠ p := by
        rintro rfl
        exact absurd (hno M F E' hM hF.le hF.nor hF.nil e1 e2) (not_lt.2 e3)
      have hEO : E' ≤ O l := fun u hu => hF.mem l hl u (e1 hu) (pow_l e2 u hu)
      have e5 := h94 M F l E' hM hF.le hF.nor hF.nil hl e1 e2.1 e2.2 e3 E' e2.1 e2.2 e3
      exact e5.unique ⟨hL, ((hEO.trans (cenO l hl hlp)).trans (centralizer_le_normalizer _)).trans
        hPL⟩ ⟨hM, e1.trans hF.le⟩
  -- the contradiction
  have hE1 : ∃ e ∈ E, e ≠ 1 := by
    by_contra h
    push Not at h
    have h1 : E = ⊥ := (eq_bot_iff_forall _).2 h
    rw [h1, Subgroup.card_bot] at hE3
    exact absurd hE3 (not_le.2 (Nat.one_lt_pow (by norm_num) hp.one_lt))
  obtain ⟨e0, h1, h2⟩ := hE1
  obtain ⟨M, hM, hCM⟩ := coatom_over (Uniq9.cent_ne_top hnc e0 h2)
  have hCM := (hCe e0 h1).trans hCM
  obtain ⟨e, he, he1, h⟩ := good hsol h91 hp hM (hEA.trans (hAC.trans hCM)) hE (h23.trans hE3)
    (hnB E hEA)
  obtain ⟨M', hM', hCM'⟩ := coatom_over (Uniq9.cent_ne_top hnc e he1)
  obtain ⟨L, hL, hPL⟩ := coatom_over (norm_ne_top hP01 (pgrp_ne_top hnc hp hP0p))
  have h3 := key M hM hCM L hL hPL
  have h4 := key M' hM' ((hCe e he).trans hCM') L hL hPL
  exact h (h3 ▸ h4 ▸ hCM')

end L95
end

theorem OMA.solution : OMA.R_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1_H2_R1.H4 := by
  intro S _ _ _ hodd hsol hnc ht h57 h94 h91 p P A E hp h1 h2 h3 h4 h5 h6 h7
  exact L95.lemma95 S hodd hsol hnc ht h57 h94 h91 p P A E hp h1 h2 h3 h4 h5 h6 h7
