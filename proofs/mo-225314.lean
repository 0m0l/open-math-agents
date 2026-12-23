import OMAStatements.S_mo_225314
import Mathlib.Tactic
import Mathlib.Data.Finset.Prod

namespace OMA.S_mo_225314_aux

open OMA.S_mo_225314

private lemma pair_sum_mul_eq {K : Type*} [Field K] {x₁ y₁ x₂ y₂ : K}
    (hsum : x₁ + y₁ = x₂ + y₂) (hmul : x₁ * y₁ = x₂ * y₂) :
    (x₁ = x₂ ∧ y₁ = y₂) ∨ (x₁ = y₂ ∧ y₁ = x₂) := by
  have hprod : (x₁ - x₂) * (x₁ - y₂) = 0 := by
    calc
      (x₁ - x₂) * (x₁ - y₂) = x₁ ^ 2 - (x₂ + y₂) * x₁ + x₂ * y₂ := by ring
      _ = x₁ ^ 2 - (x₁ + y₁) * x₁ + x₁ * y₁ := by rw [← hsum, ← hmul]
      _ = 0 := by ring
  rcases mul_eq_zero.mp hprod with hx | hx
  · have hx' := sub_eq_zero.mp hx
    exact Or.inl ⟨hx', by linear_combination hsum - hx'⟩
  · have hx' := sub_eq_zero.mp hx
    exact Or.inr ⟨hx', by linear_combination hsum - hx'⟩

private lemma branchLine_mul {K : Type*} [CommRing K] {g : ℕ}
    (a : Fin (2 * g + 2) → K) (i : Fin (2 * g + 2)) (x₁ x₂ : K) :
    branchLine a i (x₁ + x₂) (x₁ * x₂) = (x₁ - a i) * (x₂ - a i) := by
  unfold branchLine
  ring

private lemma branchSurfacePoly_quotient {K : Type*} [CommRing K] {g : ℕ}
    (a : Fin (2 * g + 2) → K) (x₁ x₂ : K) :
    branchSurfacePoly a (x₁ + x₂) (x₁ * x₂) = branchPoly a x₁ * branchPoly a x₂ := by
  unfold branchSurfacePoly branchPoly
  simp only [branchLine_mul, Finset.prod_mul_distrib]

private lemma quotientMap_comm {K : Type*} [CommRing K] (p q : K × K) :
    quotientMap q p = quotientMap p q := by
  simp [quotientMap, add_comm, mul_comm]

private lemma quotientMap_hypInv {K : Type*} [CommRing K] (p q : K × K) :
    quotientMap (hypInv p) (hypInv q) = quotientMap p q := by
  simp [quotientMap, hypInv]

private lemma eq_neg_self_iff {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (x : K) :
    x = -x ↔ x = 0 := by
  constructor
  · intro h
    have h2x : (2 : K) * x = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2x).resolve_left h2
  · rintro rfl
    simp

private lemma hypInv_self_iff {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (p : K × K) :
    hypInv p = p ↔ p.2 = 0 := by
  rw [hypInv, Prod.ext_iff]
  simp only [true_and]
  rw [eq_comm, eq_neg_self_iff h2]

private lemma orbit_same_fst {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {g : ℕ} {a : Fin (2 * g + 2) → K} {p₁ q₁ p₂ q₂ : K × K}
    (hp₁ : OnCurve a p₁) (hq₁ : OnCurve a q₁) (hp₂ : OnCurve a p₂) (hq₂ : OnCurve a q₂)
    (hx : p₁.1 = p₂.1) (hy : q₁.1 = q₂.1) (hymul : p₁.2 * q₁.2 = p₂.2 * q₂.2) :
    (p₂ = p₁ ∧ q₂ = q₁) ∨ (p₂ = hypInv p₁ ∧ q₂ = hypInv q₁) := by
  unfold OnCurve at hp₁ hq₁ hp₂ hq₂
  have hp_sq : p₂.2 ^ 2 = p₁.2 ^ 2 := by rw [hp₂, hp₁, hx]
  have hq_sq : q₂.2 ^ 2 = q₁.2 ^ 2 := by rw [hq₂, hq₁, hy]
  have zero_factor (h : p₁.2 * q₁.2 = -(p₁.2 * q₁.2)) : p₁.2 = 0 ∨ q₁.2 = 0 :=
    mul_eq_zero.mp ((eq_neg_self_iff h2 _).mp h)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hp_sq with hp_eq | hp_neg <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hq_sq with hq_eq | hq_neg
  · exact Or.inl ⟨Prod.ext hx.symm hp_eq, Prod.ext hy.symm hq_eq⟩
  · rw [hp_eq, hq_neg, mul_neg] at hymul
    rcases zero_factor hymul with hp0 | hq0
    · exact Or.inr ⟨Prod.ext hx.symm (by simp [hypInv, hp_eq, hp0]), Prod.ext hy.symm hq_neg⟩
    · exact Or.inl ⟨Prod.ext hx.symm hp_eq, Prod.ext hy.symm (by simp [hq_neg, hq0])⟩
  · rw [hp_neg, hq_eq, neg_mul] at hymul
    rcases zero_factor hymul with hp0 | hq0
    · exact Or.inl ⟨Prod.ext hx.symm (by simp [hp_neg, hp0]), Prod.ext hy.symm hq_eq⟩
    · exact Or.inr ⟨Prod.ext hx.symm hp_neg, Prod.ext hy.symm (by simp [hypInv, hq_eq, hq0])⟩
  · exact Or.inr ⟨Prod.ext hx.symm hp_neg, Prod.ext hy.symm hq_neg⟩

private lemma two_mul_pairCount (n : ℕ) : 2 * pairCount n = n * (n - 1) := by
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd

private lemma card_lt_fin (n : ℕ) :
    (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).card = pairCount n := by
  simpa [Nat.choose_two_right, pairCount] using
    (Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin n))))

end OMA.S_mo_225314_aux

open OMA.S_mo_225314 OMA.S_mo_225314_aux in
theorem OMA.solution : type_of% @OMA.S_mo_225314.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ h2 g a
    refine ⟨?_, ?_⟩
    · intro p q hp hq
      refine ⟨?_, quotientMap_comm p q, quotientMap_hypInv p q⟩
      unfold OnCurve at hp hq
      change (p.2 * q.2) ^ 2 = branchSurfacePoly a (p.1 + q.1) (p.1 * q.1)
      rw [branchSurfacePoly_quotient, ← hp, ← hq]
      ring
    · intro p₁ q₁ p₂ q₂ hp₁ hq₁ hp₂ hq₂
      constructor
      · intro hqm
        unfold quotientMap at hqm
        rcases Prod.ext_iff.mp hqm with ⟨hsum, hrest⟩
        rcases Prod.ext_iff.mp hrest with ⟨hmul, hymul⟩
        rcases pair_sum_mul_eq hsum hmul with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · rcases orbit_same_fst h2 hp₁ hq₁ hp₂ hq₂ hx hy hymul with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · rcases orbit_same_fst h2 hp₁ hq₁ hq₂ hp₂ hx hy
            (hymul.trans (mul_comm p₂.2 q₂.2)) with ⟨hp, hq⟩ | ⟨hp, hq⟩
          · exact Or.inr (Or.inr (Or.inl ⟨hq, hp⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨hq, hp⟩))
      · intro horbit
        rcases horbit with ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩
        · rw [hp, hq]
        · rw [hp, hq, quotientMap_hypInv]
        · rw [hp, hq, quotientMap_comm p₁ q₁]
        · rw [hp, hq, quotientMap_hypInv, quotientMap_comm p₁ q₁]
  · intro K _ h2 g a hinj
    refine ⟨?_, ?_, card_lt_fin (2 * g + 2), ?_, ?_, ?_⟩
    · intro i t
      unfold OnDiscConic branchLine
      constructor <;> ring
    · intro i j hij
      have hne : a i - a j ≠ 0 := sub_ne_zero.mpr (hinj.ne hij)
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro u v
        constructor
        · rintro ⟨hi, hj⟩
          unfold branchLine at hi hj
          have hlin : (a i - a j) * (u - (a i + a j)) = 0 := by
            linear_combination hj - hi
          have hu : u = a i + a j :=
            sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left hne)
          have hv : v = a i * a j := by linear_combination hi + a i * hu
          exact Prod.ext hu hv
        · intro huv
          have hu : u = a i + a j := congrArg Prod.fst huv
          have hv : v = a i * a j := congrArg Prod.snd huv
          rw [hu, hv, branchLine_mul, branchLine_mul]
          simp
      · change (a i + a j) ^ 2 - 4 * (a i * a j) ≠ 0
        rw [show (a i + a j) ^ 2 - 4 * (a i * a j) = (a i - a j) ^ 2 by ring]
        exact pow_ne_zero 2 hne
      · intro k hki hkj
        change branchLine a k (a i + a j) (a i * a j) ≠ 0
        rw [branchLine_mul]
        exact mul_ne_zero (sub_ne_zero.mpr (hinj.ne hki.symm))
          (sub_ne_zero.mpr (hinj.ne hkj.symm))
      · intro i' j' _
        constructor
        · intro hnp
          have hsum : a i + a j = a i' + a j' := congrArg Prod.fst hnp
          have hmul : a i * a j = a i' * a j' := congrArg Prod.snd hnp
          rcases pair_sum_mul_eq hsum hmul with ⟨hi, hj⟩ | ⟨hi, hj⟩
          · exact Or.inl ⟨hinj hi, hinj hj⟩
          · exact Or.inr ⟨hinj hi, hinj hj⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · rfl
          · simp [nodePoint, add_comm, mul_comm]
    · intro t z
      constructor
      · change z ^ 2 = branchSurfacePoly a (2 * t) (t ^ 2) ↔ _
        rw [show 2 * t = t + t by ring, pow_two t, branchSurfacePoly_quotient,
          ← pow_two (branchPoly a t)]
        exact sq_eq_sq_iff_eq_or_eq_neg
      · rw [eq_neg_self_iff h2]
        unfold branchPoly
        rw [Finset.prod_eq_zero_iff]
        simp [sub_eq_zero]
    · intro p hp
      unfold OnCurve at hp
      constructor
      · apply Prod.ext (by change p.1 + p.1 = 2 * p.1; ring)
        apply Prod.ext (by change p.1 * p.1 = p.1 ^ 2; ring)
        simpa [quotientMap, pow_two] using hp
      · apply Prod.ext (by change p.1 + p.1 = 2 * p.1; ring)
        apply Prod.ext (by change p.1 * p.1 = p.1 ^ 2; ring)
        simpa [quotientMap, hypInv, pow_two] using congrArg Neg.neg hp
    · intro p q
      rw [hypInv_self_iff h2 p, hypInv_self_iff h2 q]
      constructor
      · rintro (⟨hp, hq⟩ | ⟨hpq, _⟩)
        · exact Or.inr ⟨hp, hq⟩
        · exact Or.inl hpq.symm
      · rintro (rfl | ⟨hp, hq⟩)
        · exact Or.inr ⟨rfl, by simp [hypInv]⟩
        · exact Or.inl ⟨hp, hq⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro g hg
      have hnc : nodeCount g = (g + 1) * (2 * g + 1) := by
        unfold nodeCount pairCount
        rw [show 2 * g + 2 - 1 = 2 * g + 1 by omega]
        rw [show (2 * g + 2) * (2 * g + 1) = 2 * ((g + 1) * (2 * g + 1)) by ring]
        omega
      have htop : topEulerChar g = 4 * (g : ℤ) ^ 2 + 2 * (g : ℤ) + 4 := by
        unfold topEulerChar
        rw [hnc]
        push_cast
        ring
      refine ⟨hnc, ?_, htop, ?_, ?_⟩
      · unfold contractedSelfInt g21SelfInt
        ring
      · rw [htop]
        unfold holEulerChar geometricGenus canonicalSquare
        have hcast : (2 : ℤ) * (pairCount g : ℤ) = (g : ℤ) * ((g - 1 : ℕ) : ℤ) := by
          exact_mod_cast two_mul_pairCount g
        rw [Nat.cast_sub (show 1 ≤ g by omega), Nat.cast_one] at hcast
        linear_combination 6 * hcast
      · rw [htop]
        unfold canonicalSquare
        nlinarith [sq_nonneg (g : ℤ), show (0 : ℤ) ≤ g by positivity]
    · norm_num [nodeCount, pairCount, contractedSelfInt, canonicalSquare, geometricGenus,
        holEulerChar, topEulerChar]
    · intro g hg
      refine ⟨?_, ?_, ?_⟩
      · unfold canonicalSquare
        have h : (0 : ℤ) < (g : ℤ) - 2 := by omega
        exact mul_pos (by norm_num) (pow_pos h 2)
      · have hprod : 3 * 2 ≤ g * (g - 1) := Nat.mul_le_mul hg (by omega)
        have hcount := two_mul_pairCount g
        have hgen : 3 ≤ pairCount g := by omega
        unfold geometricGenus
        exact_mod_cast hgen
      · unfold contractedSelfInt
        omega
