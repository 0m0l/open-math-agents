import OMAStatements.S_arxiv_2508_16885
import Mathlib

open Polynomial Complex
open scoped BigOperators ComplexConjugate

lemma oma_count (K : Type) [Field K] [Fintype K] [DecidableEq K] (h2 : ringChar K ≠ 2)
    (g : K → K) :
    (Nat.card {pt : K × K // pt.2 ^ 2 = g pt.1} : ℤ)
      = (Fintype.card K : ℤ) + ∑ x : K, quadraticChar K (g x) := by
  have e : {pt : K × K // pt.2 ^ 2 = g pt.1} ≃ Σ x : K, {y : K // y ^ 2 = g x} :=
    { toFun := fun p => ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun s => ⟨(s.1, s.2.1), s.2.2⟩
      left_inv := fun p => rfl
      right_inv := fun s => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  push_cast
  have h : ∀ x : K, (Fintype.card {y : K // y ^ 2 = g x} : ℤ) = quadraticChar K (g x) + 1 := by
    intro x
    rw [← quadraticChar_card_sqrts h2 (g x), Set.toFinset_card]
    rfl
  simp only [h]
  rw [Finset.sum_add_distrib]
  simp [add_comm]

lemma oma_count2 (K : Type) [Field K] [Finite K] [CharP K 7] [Algebra (ZMod 7) K]
    (hK : Nat.card K = 49) :
    Nat.card {pt : K × K // pt.2 ^ 2 = pt.1 ^ 7 - pt.1} = 91 := by
  classical
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  haveI := Fintype.ofFinite K
  have hc : Fintype.card K = 49 := by rw [← Nat.card_eq_fintype_card]; exact hK
  have h2 : ringChar K ≠ 2 := by
    rw [ringChar.eq K 7]; norm_num
  have hchi : ∀ x : K, quadraticChar K (x ^ 7 - x) = if x ^ 7 = x then 0 else 1 := by
    intro x
    split_ifs with h
    · rw [h, sub_self]; simp
    · have hz : x ^ 7 - x ≠ 0 := sub_ne_zero.mpr h
      rw [quadraticChar_one_iff_isSquare hz, FiniteField.isSquare_iff h2 hz, hc]
      have h49 : x ^ 49 = x := by
        have := FiniteField.pow_card x
        rwa [hc] at this
      have h7 : (x ^ 7 - x) ^ 7 = -(x ^ 7 - x) := by
        rw [sub_pow_char, ← pow_mul]
        norm_num [h49]
      have h6 : (x ^ 7 - x) ^ 6 = -1 := by
        have : (x ^ 7 - x) ^ 6 * (x ^ 7 - x) = (-1) * (x ^ 7 - x) := by
          rw [← pow_succ, neg_one_mul]
          exact h7
        exact mul_right_cancel₀ hz this
      show (x ^ 7 - x) ^ (6 * 4) = 1
      rw [pow_mul, h6]
      norm_num
  have himg : (Finset.univ.image (algebraMap (ZMod 7) K))
      = Finset.univ.filter (fun x : K => x ^ 7 = x) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← map_pow, ZMod.pow_card]
    · rw [Finset.card_image_of_injective _ (algebraMap (ZMod 7) K).injective]
      have hne : (X ^ 7 - X : K[X]) ≠ 0 :=
        FiniteField.X_pow_card_sub_X_ne_zero K (by norm_num : 1 < 7)
      have hsub : Finset.univ.filter (fun x : K => x ^ 7 = x)
          ⊆ (X ^ 7 - X : K[X]).roots.toFinset := by
        intro x hx
        rw [Finset.mem_filter] at hx
        rw [Multiset.mem_toFinset, mem_roots hne]
        simp [hx.2]
      have hd : (X ^ 7 - X : K[X]).natDegree = 7 :=
        FiniteField.X_pow_card_sub_X_natDegree_eq K (by norm_num : 1 < 7)
      have := (Finset.card_le_card hsub).trans
        ((Multiset.toFinset_card_le _).trans (card_roots' _))
      rw [hd] at this
      simpa using this
  have h7 : (Finset.univ.filter (fun x : K => x ^ 7 = x)).card = 7 := by
    rw [← himg, Finset.card_image_of_injective _ (algebraMap (ZMod 7) K).injective]
    simp
  have hne : (Finset.univ.filter (fun x : K => ¬ x ^ 7 = x)).card = 42 := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset K))
      (fun x : K => x ^ 7 = x)
    rw [h7, Finset.card_univ, hc] at this
    omega
  have hsum : ∑ x : K, quadraticChar K (x ^ 7 - x) = 42 := by
    simp only [hchi]
    rw [Finset.sum_ite]
    simp [hne]
  have := oma_count K h2 (fun x => x ^ 7 - x)
  rw [hsum, hc] at this
  exact_mod_cast this

lemma oma_count3 (K : Type) [Field K] [Finite K] [CharP K 7]
    (hK : Nat.card K = 343) :
    Nat.card {pt : K × K // pt.2 ^ 2 = pt.1 ^ 7 - pt.1} = 343 := by
  classical
  haveI := Fintype.ofFinite K
  have hc : Fintype.card K = 343 := by rw [← Nat.card_eq_fintype_card]; exact hK
  have h2 : ringChar K ≠ 2 := by
    rw [ringChar.eq K 7]; norm_num
  have hm : quadraticChar K (-1) = -1 := by
    rw [quadraticChar_neg_one h2, hc]
    decide
  have hsum : ∑ x : K, quadraticChar K (x ^ 7 - x) = 0 := by
    have h1 : ∑ x : K, quadraticChar K ((-x) ^ 7 - (-x))
        = ∑ x : K, quadraticChar K (x ^ 7 - x) :=
      Equiv.sum_comp (Equiv.neg K) (fun x => quadraticChar K (x ^ 7 - x))
    have h3 : ∀ x : K, quadraticChar K ((-x) ^ 7 - (-x)) = - quadraticChar K (x ^ 7 - x) := by
      intro x
      have : (-x) ^ 7 - (-x) = (-1) * (x ^ 7 - x) := by ring
      rw [this, map_mul, hm, neg_one_mul]
    simp only [h3, Finset.sum_neg_distrib] at h1
    omega
  have := oma_count K h2 (fun x => x ^ 7 - x)
  rw [hsum, hc] at this
  simpa using (by exact_mod_cast this :
    Nat.card {pt : K × K // pt.2 ^ 2 = pt.1 ^ 7 - pt.1} = 343 + 0)

lemma oma_count1 [Fact (Nat.Prime 7)] :
    Nat.card {pt : ZMod 7 × ZMod 7 // pt.2 ^ 2 = pt.1 ^ 7 - pt.1} = 7 := by
  have e : {pt : ZMod 7 × ZMod 7 // pt.2 ^ 2 = pt.1 ^ 7 - pt.1} ≃ ZMod 7 :=
    { toFun := fun p => p.1.1
      invFun := fun x => ⟨(x, 0), by simp [ZMod.pow_card]⟩
      left_inv := by
        rintro ⟨⟨x, y⟩, h⟩
        have hy : y = 0 := by
          have h' : y ^ 2 = 0 := by
            simpa [ZMod.pow_card] using h
          exact pow_eq_zero_iff (two_ne_zero) |>.mp h'
        subst hy
        rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_zmod]

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2508_16885.main) := by
  intro H
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hF : Nat.card (ZMod 7) = 7 := Nat.card_zmod 7
  have h2 : Nat.card (GaloisField 7 2) = 49 := by
    rw [GaloisField.card 7 2 (by norm_num)]
    norm_num
  have h3 : Nat.card (GaloisField 7 3) = 343 := by
    rw [GaloisField.card 7 3 (by norm_num)]
    norm_num
  set f : (ZMod 7)[X] := X ^ 7 - X with hf
  have hsep : f.Separable := galois_poly_separable 7 7 dvd_rfl
  have hdeg : f.natDegree = 7 :=
    FiniteField.X_pow_card_sub_X_natDegree_eq (ZMod 7) (by norm_num : 1 < 7)
  have hev : ∀ (E : Type) [Field E] [Algebra (ZMod 7) E],
      OMA.S_arxiv_2508_16885.pointCount (ZMod 7) E f
        = Nat.card {pt : E × E // pt.2 ^ 2 = pt.1 ^ 7 - pt.1} + 1 := by
    intro E _ _
    unfold OMA.S_arxiv_2508_16885.pointCount
    rw [if_pos hdeg]
    simp [hf]
  have p1 : OMA.S_arxiv_2508_16885.pointCount (ZMod 7) (ZMod 7) f = 8 := by
    rw [hev (ZMod 7), oma_count1]
  have p2 : OMA.S_arxiv_2508_16885.pointCount (ZMod 7) (GaloisField 7 2) f = 92 := by
    rw [hev (GaloisField 7 2), oma_count2 (GaloisField 7 2) h2]
  have p3 : OMA.S_arxiv_2508_16885.pointCount (ZMod 7) (GaloisField 7 3) f = 344 := by
    rw [hev (GaloisField 7 3), oma_count3 (GaloisField 7 3) h3]
  set z : ℂ := Complex.I * (Real.sqrt 7 : ℂ) with hz
  have hz2 : z ^ 2 = -7 := by
    rw [hz, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hzc : conj z = -z := by
    rw [hz, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  have hzn : normSq z = 7 := by
    rw [hz, Complex.normSq_mul, Complex.normSq_I, Complex.normSq_ofReal, one_mul,
      Real.mul_self_sqrt (by norm_num)]
  have key := H (ZMod 7) (GaloisField 7 2) (GaloisField 7 3) 7 1 2
    (by norm_num) (by decide) (by norm_num) (by norm_num)
    (by rw [hF]; norm_num) (by rw [h2, hF]; norm_num) (by rw [h3, hF]; norm_num)
    f hsep (Or.inl hdeg) (fun _ => z)
    (by intro i; rw [hF]; exact_mod_cast hzn)
    (by
      rw [p1, hF]
      unfold OMA.S_arxiv_2508_16885.powerSum
      simp only [Fin.sum_univ_three, hzc]
      push_cast
      ring)
    (by
      rw [p2, hF]
      unfold OMA.S_arxiv_2508_16885.powerSum
      simp only [Fin.sum_univ_three, hzc, neg_sq, hz2]
      norm_num)
    (by
      rw [p3, hF]
      unfold OMA.S_arxiv_2508_16885.powerSum
      have hodd : (-z) ^ 3 = -(z ^ 3) := by ring
      simp only [Fin.sum_univ_three, hzc, hodd]
      push_cast
      ring)
    (fun _ => 14) monotone_const
    (by
      intro i
      simp only [hzc, neg_sq, hz2]
      norm_num)
    (by intro i; norm_num)
  apply key
  right
  constructor <;> norm_num
