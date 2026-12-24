import OMAStatements.S_mo_225314
import Mathlib.Tactic
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

open OMA.S_mo_225314

namespace OMA.P_mo_225314

lemma unordered {K : Type*} [Field K] {a b c d : K}
    (hs : a + b = c + d) (hp : a * b = c * d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have h : (c - a) * (c - b) = 0 := by linear_combination -c * hs + hp
  rcases mul_eq_zero.mp h with h | h
  · have hc := sub_eq_zero.mp h
    exact Or.inl ⟨hc.symm, by linear_combination hs + hc⟩
  · have hc := sub_eq_zero.mp h
    exact Or.inr ⟨by linear_combination hs + hc, hc.symm⟩

lemma aligned {K : Type*} [Field K] {g : ℕ} {a : Fin (2 * g + 2) → K}
    {p q r s : K × K} (hp : OnCurve a p) (hq : OnCurve a q)
    (hr : OnCurve a r) (hs : OnCurve a s) (hx : p.1 = r.1) (hy : q.1 = s.1)
    (hz : p.2 * q.2 = r.2 * s.2) :
    (r = p ∧ s = q) ∨ (r = hypInv p ∧ s = hypInv q) := by
  unfold OnCurve at hp hq hr hs
  have hu : r.2 ^ 2 = p.2 ^ 2 := (by rw [← hx] at hr; exact hr.trans hp.symm)
  have hv : s.2 ^ 2 = q.2 ^ 2 := (by rw [← hy] at hs; exact hs.trans hq.symm)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu with hu | hu
  · by_cases h : p.2 = 0
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv with hv | hv
      · exact Or.inl ⟨Prod.ext hx.symm hu, Prod.ext hy.symm hv⟩
      · exact Or.inr ⟨Prod.ext hx.symm (by simpa [hypInv, h] using hu),
          Prod.ext hy.symm hv⟩
    · exact Or.inl ⟨Prod.ext hx.symm hu,
        Prod.ext hy.symm (mul_left_cancel₀ h (by simpa only [hu] using hz.symm))⟩
  · by_cases h : p.2 = 0
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv with hv | hv
      · exact Or.inl ⟨Prod.ext hx.symm (by simpa [h] using hu), Prod.ext hy.symm hv⟩
      · exact Or.inr ⟨Prod.ext hx.symm hu, Prod.ext hy.symm hv⟩
    · have he : (-p.2) * s.2 = (-p.2) * (-q.2) := by
        simpa only [neg_mul_neg, hu] using hz.symm
      exact Or.inr ⟨Prod.ext hx.symm hu, Prod.ext hy.symm (mul_left_cancel₀ (neg_ne_zero.mpr h) he)⟩

lemma line_factor {K : Type*} [Field K] {g : ℕ} (a : Fin (2 * g + 2) → K)
    (i : Fin (2 * g + 2)) (x y : K) :
    branchLine a i (x + y) (x * y) = (x - a i) * (y - a i) := by
  unfold branchLine
  ring

lemma fixed_y {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {x : K} (h : -x = x) :
    x = 0 := by
  exact (mul_eq_zero.mp (show (2 : K) * x = 0 by linear_combination -h)).resolve_left h2

lemma twice_pairs (g : ℕ) (hg : 1 ≤ g) :
    (pairCount g : ℤ) * 2 = (g : ℤ) * ((g : ℤ) - 1) := by
  have h : pairCount g * 2 = g * (g - 1) :=
    Nat.div_mul_cancel (Nat.even_mul_pred_self g).two_dvd
  have hZ : (pairCount g : ℤ) * 2 = (g : ℤ) * ((g - 1 : ℕ) : ℤ) := by
    exact_mod_cast h
  simpa only [Nat.cast_sub hg, Nat.cast_one] using hZ

lemma nodes (g : ℕ) : nodeCount g = (g + 1) * (2 * g + 1) := by
  have h := twice_pairs (2 * g + 2) (by omega)
  change (nodeCount g : ℤ) * 2 = _ at h
  push_cast at h ⊢
  have hh : (nodeCount g : ℤ) = ((g : ℤ) + 1) * (2 * (g : ℤ) + 1) := by
    nlinarith
  exact_mod_cast hh

end OMA.P_mo_225314

open OMA.P_mo_225314

theorem OMA.solution : type_of% @OMA.S_mo_225314.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ _ g a
    have swap (p q : K × K) : quotientMap q p = quotientMap p q := by
      simp [quotientMap, add_comm, mul_comm]
    have inv (p q : K × K) : quotientMap (hypInv p) (hypInv q) = quotientMap p q := by
      simp [quotientMap, hypInv]
    constructor
    · intro p q hp hq
      refine ⟨?_, swap p q, inv p q⟩
      simp only [OnDoublePlane, quotientMap, mul_pow, show p.2 ^ 2 = _ from hp,
        show q.2 ^ 2 = _ from hq, branchPoly, branchSurfacePoly,
        ← Finset.prod_mul_distrib, line_factor]
    · intro p q r s hp hq hr hs
      constructor
      · intro h
        obtain ⟨ha, hb⟩ := Prod.ext_iff.mp h
        obtain ⟨hb, hc⟩ := Prod.ext_iff.mp hb
        rcases unordered ha hb with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · rcases aligned hp hq hr hs hx hy hc with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · rcases aligned hq hp hr hs hy hx ((mul_comm _ _).trans hc) with h | h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
      · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) <;> rw [h₁, h₂]
        · exact (inv p q).symm
        · exact (swap p q).symm
        · exact ((inv q p).trans (swap p q)).symm
  · intro K _ h2 g a hinj
    have tangent (i : Fin (2 * g + 2)) (t : K) :
        branchLine a i (2 * t) (t ^ 2) = (t - a i) ^ 2 := by unfold branchLine; ring
    refine ⟨fun i t => ⟨by unfold OnDiscConic; ring, tangent i t⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      have hab : a i - a j ≠ 0 := sub_ne_zero.mpr (fun h => hij (hinj h))
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro u v
        constructor
        · rintro ⟨hi, hj⟩
          unfold branchLine at hi hj
          have hu : (a i - a j) * (u - (a i + a j)) = 0 := by linear_combination hj - hi
          have hsum := sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left hab)
          exact Prod.ext hsum (show v = a i * a j by linear_combination hi + a i * hsum)
        · rintro h
          cases h
          simp [nodePoint, line_factor]
      · change (a i + a j) ^ 2 - 4 * (a i * a j) ≠ 0
        convert pow_ne_zero 2 hab using 1 <;> ring
      · intro k hki hkj
        simp only [nodePoint, line_factor]
        exact mul_ne_zero (sub_ne_zero.mpr (fun h => hki (hinj h.symm)))
          (sub_ne_zero.mpr (fun h => hkj (hinj h.symm)))
      · intro i' j' _
        constructor
        · intro h
          rcases unordered (congrArg Prod.fst h) (congrArg Prod.snd h) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
          · exact Or.inl ⟨hinj h₁, hinj h₂⟩
          · exact Or.inr ⟨hinj h₁, hinj h₂⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · rfl
          · simp [nodePoint, add_comm, mul_comm]
    · rw [Fintype.card_product_filter_lt, Fintype.card_fin, Nat.choose_two_right, nodeCount, pairCount]
    · intro t z
      refine ⟨?_, ?_⟩
      · simp only [OnDoublePlane, branchSurfacePoly, tangent, branchPoly, Finset.prod_pow,
          sq_eq_sq_iff_eq_or_eq_neg]
      · have hz : branchPoly a t = 0 ↔ ∃ i, t = a i := by
          simp [branchPoly, Finset.prod_eq_zero_iff, sub_eq_zero]
        exact ⟨fun h => hz.mp (fixed_y h2 h.symm), fun h => by simp [hz.mpr h]⟩
    · intro p hp
      change p.2 ^ 2 = branchPoly a p.1 at hp
      simp only [quotientMap, hypInv, ← two_mul, ← pow_two, mul_neg, hp, and_self]
    · intro p q
      constructor
      · rintro (⟨hp, hq⟩ | ⟨hp, _⟩)
        · exact Or.inr ⟨fixed_y h2 (congrArg Prod.snd hp), fixed_y h2 (congrArg Prod.snd hq)⟩
        · exact Or.inl hp.symm
      · rintro (rfl | ⟨hp, hq⟩)
        · exact Or.inr ⟨rfl, by simp [hypInv]⟩
        · exact Or.inl ⟨Prod.ext rfl (by simp [hypInv, hp]), Prod.ext rfl (by simp [hypInv, hq])⟩
  · refine ⟨?_, by decide, ?_⟩
    · intro g hg
      have hn := nodes g
      have hnZ : (nodeCount g : ℤ) = ((g : ℤ) + 1) * (2 * (g : ℤ) + 1) := by exact_mod_cast hn
      have hp := twice_pairs g (by omega)
      have he : topEulerChar g = 4 * (g : ℤ) ^ 2 + 2 * (g : ℤ) + 4 := by
        unfold topEulerChar
        rw [hnZ]
        ring
      have hgZ : (2 : ℤ) ≤ g := by exact_mod_cast hg
      refine ⟨hn, by unfold contractedSelfInt g21SelfInt; ring, he, ?_, ?_⟩
      · rw [he]
        unfold holEulerChar geometricGenus canonicalSquare
        nlinarith
      · rw [he]
        unfold canonicalSquare
        nlinarith [sq_nonneg (g : ℤ)]
    · intro g hg
      have hgZ : (3 : ℤ) ≤ g := by exact_mod_cast hg
      have hp := twice_pairs g (by omega)
      unfold canonicalSquare geometricGenus contractedSelfInt
      exact ⟨by nlinarith [sq_nonneg ((g : ℤ) - 3)],
        by nlinarith [sq_nonneg ((g : ℤ) - 3)], by omega⟩
