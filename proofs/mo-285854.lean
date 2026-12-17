import OMAStatements.S_mo_285854
import Mathlib

open MvPolynomial

namespace OMA.P285854

variable {K : Type} [Field K] [DecidableEq K]

private lemma eval_smul_of_hom {F : MvPolynomial (Fin 4) K} (hF : F.IsHomogeneous 3) (c : K)
    (x : Fin 4 → K) : eval (c • x) F = c ^ 3 * eval x F := by
  simp only [eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i ∈ d.support, d i = 3 := by
    have := hF (mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdeg]
  ring

/-- The first nonzero coordinate (or `3`). -/
def lead (x : Fin 4 → K) : Fin 4 :=
  if x 0 ≠ 0 then 0 else if x 1 ≠ 0 then 1 else if x 2 ≠ 0 then 2 else 3

private lemma lead_spec {x : Fin 4 → K} (hx : x ≠ 0) :
    x (lead x) ≠ 0 ∧ ∀ j < lead x, x j = 0 := by
  unfold lead
  split_ifs with h0 h1 h2
  · exact ⟨h0, fun j hj => absurd hj (Fin.not_lt_zero j)⟩
  · push_neg at h0
    refine ⟨h1, fun j hj => ?_⟩
    fin_cases j <;> simp_all <;> exact absurd hj (by decide)
  · push_neg at h0 h1
    refine ⟨h2, fun j hj => ?_⟩
    fin_cases j <;> simp_all <;> exact absurd hj (by decide)
  · push_neg at h0 h1 h2
    have h3 : x 3 ≠ 0 := by
      intro h3; apply hx; funext j; fin_cases j <;> simp_all
    refine ⟨h3, fun j hj => ?_⟩
    fin_cases j <;> simp_all

private lemma lead_eq {x : Fin 4 → K} {i : Fin 4} (hi : x i ≠ 0) (hj : ∀ j < i, x j = 0) :
    lead x = i := by
  unfold lead
  fin_cases i
  · simp_all
  · have := hj 0 (by decide); simp_all
  · have := hj 0 (by decide); have := hj 1 (by decide); simp_all
  · have := hj 0 (by decide); have := hj 1 (by decide); have := hj 2 (by decide); simp_all

end OMA.P285854

open OMA.P285854 in
theorem OMA.solution : type_of% @OMA.S_mo_285854.main := by
  intro K _ _ _ F hF
  set p := ringChar K with hp
  haveI : CharP K p := ringChar.charP K
  have hpp : p.Prime := CharP.char_is_prime K p
  set Nn := Finset.univ.filter (fun x : Fin 4 → K =>
    eval x F = 0 ∧ ∃ i, x i = 1 ∧ ∀ j < i, x j = 0) with hNn
  set Z := Finset.univ.filter (fun x : Fin 4 → K => eval x F = 0) with hZ
  set Zs := Finset.univ.filter (fun x : Fin 4 → K => eval x F = 0 ∧ x ≠ 0) with hZs
  -- Chevalley-Warning
  have hCW : p ∣ Z.card := by
    have h := char_dvd_card_solutions (K := K) (σ := Fin 4) p (f := F)
      (by have := hF.totalDegree_le; simp; omega)
    rwa [Fintype.card_subtype] at h
  -- zero is a zero
  have h0c : constantCoeff F = 0 := by
    rw [constantCoeff_eq]
    exact hF.coeff_eq_zero (by simp)
  have h0 : eval (0 : Fin 4 → K) F = 0 := by
    rw [eval_zero]; exact h0c
  have hZcard : Z.card = Zs.card + 1 := by
    have : Z = insert 0 Zs := by
      ext x; by_cases hx : x = 0 <;> simp [hZ, hZs, hx, h0, h0c]
    rw [this, Finset.card_insert_of_notMem (by simp [hZs])]
  -- orbits
  have hZs_card : Zs.card = (Fintype.card K - 1) * Nn.card := by
    rw [← Fintype.card_units, ← Finset.card_univ, ← Finset.card_product]
    symm
    refine Finset.card_nbij' (fun cn => (cn.1 : K) • cn.2)
      (fun x => if h : x (lead x) = 0 then (1, x) else (Units.mk0 _ h, (x (lead x))⁻¹ • x))
      ?_ ?_ ?_ ?_
    · rintro ⟨c, n⟩ hcn
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_univ, Set.mem_univ, true_and,
        Finset.mem_coe, hNn, Finset.mem_filter, Finset.mem_univ] at hcn
      obtain ⟨hn, i, hi, hj⟩ := hcn
      simp only [Finset.mem_coe, hZs, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by rw [eval_smul_of_hom hF, hn, mul_zero], fun h => ?_⟩
      have := congrFun h i
      simp [hi] at this
    · intro x hx
      simp only [Finset.mem_coe, hZs, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨hx, hx0⟩ := hx
      obtain ⟨hl, hlj⟩ := lead_spec hx0
      simp only [dif_neg hl, Finset.coe_product, Set.mem_prod, Finset.coe_univ, Set.mem_univ,
        true_and, Finset.mem_coe, hNn, Finset.mem_filter, Finset.mem_univ]
      refine ⟨by rw [eval_smul_of_hom hF, hx, mul_zero], lead x, ?_, fun j hj => ?_⟩
      · simp [hl]
      · simp [hlj j hj]
    · rintro ⟨c, n⟩ hcn
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_univ, Set.mem_univ, true_and,
        Finset.mem_coe, hNn, Finset.mem_filter, Finset.mem_univ] at hcn
      obtain ⟨-, i, hi, hj⟩ := hcn
      have hc : (c : K) ≠ 0 := c.ne_zero
      have hl : lead ((c : K) • n) = i :=
        lead_eq (by simp [hi, hc]) (fun j hj' => by simp [hj j hj'])
      have hv : ((c : K) • n) (lead ((c : K) • n)) = c := by rw [hl]; simp [hi]
      simp only [hv, dif_neg hc]
      refine Prod.ext (Units.ext (by simp)) ?_
      simp [smul_smul, hc]
    · intro x hx
      simp only [Finset.mem_coe, hZs, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨-, hx0⟩ := hx
      have hl := (lead_spec hx0).1
      simp [dif_neg hl, smul_smul, hl]
  -- arithmetic
  have hq : p ∣ Fintype.card K := by
    obtain ⟨n, hn, hcard⟩ := FiniteField.card K p
    rw [hcard]; exact dvd_pow_self p n.ne_zero
  have hq1 : 1 ≤ Fintype.card K := Fintype.card_pos
  have hmod : Nn.card ≡ 1 [MOD p] := by
    rw [Nat.modEq_iff_dvd]
    have h1 : (p : ℤ) ∣ ((Fintype.card K - 1) * Nn.card + 1 : ℕ) := by
      rw [← hZs_card, ← hZcard]; exact_mod_cast hCW
    have h2 : (p : ℤ) ∣ (Fintype.card K : ℤ) := by exact_mod_cast hq
    have := dvd_sub (h2.mul_right Nn.card) h1
    push_cast [Nat.cast_sub hq1] at this
    have e : (1 : ℤ) - Nn.card = -((Fintype.card K : ℤ) * Nn.card -
        (((Fintype.card K : ℤ) - 1) * Nn.card + 1)) := by ring
    push_cast
    rw [e]; exact this.neg_right
  rw [hmod, Nat.mod_eq_of_lt hpp.one_lt]
