import FormalConjectures.ErdosProblems.«325»
import Mathlib

-- Credit: @bigdegenenergy

open Filter Asymptotics Erdos325 Finset AddCircle MeasureTheory

namespace OMA.R_Erdos325_erdos_325_variants_wooley_R3

-- Fixed-parameter smooth number density (Dickman, at integer argument d).
def H1 : Prop :=
  ∀ d : ℕ, 0 < d → ∃ c : ℝ, 0 < c ∧ ∀ᶠ P : ℕ in atTop,
    c * P ≤ (((Icc 1 P).filter (fun n => ∀ p ∈ n.primeFactors, p ^ d ≤ P)).card : ℝ)

-- Smooth cubic sixth moment: use Wooley's associated exponent 0.24871567
-- with epsilon 0.00000002 and choose 1/d sufficiently small.
def H2 : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ P : ℕ in atTop,
    let A := (Icc 1 P).filter (fun n => ∀ p ∈ n.primeFactors, p ^ d ≤ P)
    (∫ t : AddCircle 1, ‖∑ a ∈ A, fourier ((a ^ 3 : ℕ) : ℤ) t‖ ^ 6 ∂haarAddCircle) ≤
      C * (P : ℝ) ^ (3.24871569 : ℝ)

-- Orthogonality after cubing a finite exponential sum.
def H3 : Prop :=
  ∀ (A : Finset ℕ) (g : ℕ → ℕ),
    let S := A ×ˢ (A ×ˢ A)
    let f := fun u : ℕ × ℕ × ℕ => g u.1 + g u.2.1 + g u.2.2
    (∑ n ∈ S.image f, ((S.filter (fun u => f u = n)).card : ℝ) ^ 2) =
      ∫ t : AddCircle 1, ‖∑ a ∈ A, fourier (g a : ℤ) t‖ ^ 6 ∂haarAddCircle

lemma support_bound (h : H3) (A : Finset ℕ) (P x : ℕ) (hA : ∀ a ∈ A, a ≤ P)
    (hx : 3 * P ^ 3 ≤ x) :
    (A.card : ℝ) ^ 6 ≤ (cardIsSumThreePowerBelow 3 x : ℝ) *
      (∫ t : AddCircle 1, ‖∑ a ∈ A, fourier ((a ^ 3 : ℕ) : ℤ) t‖ ^ 6 ∂haarAddCircle) := by
  let S := A ×ˢ (A ×ˢ A)
  let f := fun u : ℕ × ℕ × ℕ => u.1 ^ 3 + u.2.1 ^ 3 + u.2.2 ^ 3
  let r := fun n => ((S.filter (fun u => f u = n)).card : ℝ)
  have hm : ∑ n ∈ S.image f, r n = (S.card : ℝ) := by
    have he := card_eq_sum_card_fiberwise (s := S) (t := S.image f)
      (f := f) (fun a ha => mem_image_of_mem f ha)
    unfold r
    rw [← Nat.cast_sum, ← he]
  have hc : (S.image f).card ≤ cardIsSumThreePowerBelow 3 x := by
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard _ (Set.finite_Iic x |>.subset (fun _ h => h.1))
    intro n hn
    obtain ⟨⟨a,b,c⟩, hu, rfl⟩ := mem_image.mp hn
    simp only [S, mem_product] at hu
    refine ⟨?_, a, b, c, rfl⟩
    change a^3 + b^3 + c^3 ≤ x
    have ha := Nat.pow_le_pow_left (hA a hu.1) 3
    have hb := Nat.pow_le_pow_left (hA b hu.2.1) 3
    have hd := Nat.pow_le_pow_left (hA c hu.2.2) 3
    omega
  have cs := sq_sum_le_card_mul_sum_sq (s := S.image f) (f := r)
  rw [hm] at cs
  calc
    _ = (S.card : ℝ) ^ 2 := by simp only [S, card_product, Nat.cast_mul]; ring
    _ ≤ _ := cs
    _ ≤ (cardIsSumThreePowerBelow 3 x : ℝ) * ∑ n ∈ S.image f, r n ^ 2 :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (sum_nonneg fun _ _ => sq_nonneg _)
    _ = _ := congrArg (fun z : ℝ => (cardIsSumThreePowerBelow 3 x : ℝ) * z)
      (h A (fun a => a ^ 3))

lemma scale (x N : ℕ) (hN : 1 ≤ N) (hx : 3*N^3 ≤ x) :
    ∃ P : ℕ, N ≤ P ∧ 3*P^3 ≤ x ∧ x ≤ 24*P^3 := by
  have hex : ∃ m : ℕ, x < 3*m^3 := by
    refine ⟨x+1, ?_⟩
    have h := Nat.pow_le_pow_right (show 1 ≤ x+1 by omega) (show 1 ≤ 3 by decide)
    rw [pow_one] at h
    omega
  let m := Nat.find hex
  have hm : x < 3*m^3 := Nat.find_spec hex
  have hl : N < m := by
    by_contra! h
    exact hm.not_ge ((Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left h 3)).trans hx)
  let P := m-1
  have hp : N ≤ P := by unfold P; omega
  refine ⟨P, hp, le_of_not_gt (Nat.find_min hex (show P < m by unfold P; omega)), ?_⟩
  have hle : m ≤ 2*P := by unfold P; omega
  calc
    x ≤ 3 * m^3 := hm.le
    _ ≤ 3 * (2*P)^3 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hle 3)
    _ = _ := by ring

theorem main : H1 → H2 → H3 → type_of% @Erdos325.erdos_325.variants.wooley := by
  intro density moment orth
  obtain ⟨d,hd,C,hC,hM⟩ := moment
  obtain ⟨c,hc,hD⟩ := density d hd
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hD.and hM)
  let b : ℝ := 0.91709477
  let e : ℝ := 3.24871569
  have hb : 0 ≤ b := by unfold b; norm_num
  refine IsBigO.of_bound ((24 : ℝ)^b * (C / c^6)) ?_
  filter_upwards [eventually_ge_atTop (3 * (max N 1)^3)] with x hx
  obtain ⟨P,hP0,hP1,hP2⟩ := scale x (max N 1) (le_max_right _ _) hx
  have hp : 0 < P := (le_max_right N 1).trans hP0
  have hP : (0 : ℝ) < P := by exact_mod_cast hp
  obtain ⟨hcard, hI⟩ := hN P ((le_max_left _ _).trans hP0)
  let A := (Icc 1 P).filter (fun n => ∀ p ∈ n.primeFactors, p ^ d ≤ P)
  let F : ℝ := cardIsSumThreePowerBelow 3 x
  have hF : 0 ≤ F := by unfold F; positivity
  have hh : c^6 * (P : ℝ)^6 ≤ F * (C * (P : ℝ)^e) := by
    calc
      _ = (c * (P : ℝ))^6 := (mul_pow _ _ _).symm
      _ ≤ (A.card : ℝ)^6 := pow_le_pow_left₀ (by positivity) hcard _
      _ ≤ _ := support_bound orth A P x (fun _ ha => (mem_Icc.mp (mem_filter.mp ha).1).2) hP1
      _ ≤ _ := mul_le_mul_of_nonneg_left hI hF
  have hsplit : (P : ℝ)^6 = (P : ℝ)^(3*b) * (P : ℝ)^e := by
    rw [← Real.rpow_add hP, show 3*b + e = 6 by unfold b e; norm_num]
    norm_num
  rw [hsplit, ← mul_assoc, ← mul_assoc] at hh
  have hh' := le_of_mul_le_mul_right hh (Real.rpow_pos_of_pos hP _)
  have hmain : (P : ℝ)^(3*b) ≤ (C / c^6) * F := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < c^6)]
    simpa only [mul_comm] using hh'
  change ‖(x : ℝ)^b‖ ≤ _ * ‖F‖
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), Real.norm_of_nonneg hF]
  have hxP : (x : ℝ) ≤ 24 * (P : ℝ)^3 := by exact_mod_cast hP2
  calc
    _ ≤ (24 * (P : ℝ)^3)^b := Real.rpow_le_rpow (by positivity) hxP hb
    _ = (24 : ℝ)^b * (P : ℝ)^(3*b) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast_mul hP.le]
      norm_num
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hmain (by positivity)

end OMA.R_Erdos325_erdos_325_variants_wooley_R3
