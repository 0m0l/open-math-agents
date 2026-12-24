import OMAReductions.R_Green5_green_5_variants_kedlaya_R2
import Mathlib

/-!
# Product-free sets in groups without an index-two subgroup: the three deep cases

The bound is proved here from three statements on finite nonabelian simple groups.

* `H1`: odd order, nilpotent centralizers (Suzuki 1957; Feit, Hall and Thompson 1960).
* `H2`: odd order, some centralizer of an element of prime order is not nilpotent
  (Feit and Thompson 1963).
* `H3`: even order. A large group that is not alternating, has no small projective representation
  over a finite field, and has only small Sylow normalizers, has a small conjugacy class. By the
  classification only the families F4, 2E6, 2F4 and E8 remain here. There the class of a long root
  element has the correct size (degrees in `q`: 16, 22, 11, 58).

Proved in this file: the reduction to a simple quotient, the abelian case, Kedlaya's product-free
union of cosets for a subgroup of given index, groups of bounded order, alternating groups, groups
with a small projective representation, groups with a large Sylow normalizer, and the induction to
minimal simple groups of odd order.

Source: https://arxiv.org/abs/0708.2295, Sections 2 and 3.
The simple quotient and coset steps are adapted from the merged files for
`Green5.green_5.variants.kedlaya.R1` (reduction by @justusklocke-cloud) and its `H2`.
Credit: @bigdegenenergy
-/

namespace OMA.R_Green5_green_5_variants_kedlaya_R2_H2_R1

section Coset

open Finset

private lemma card_fiber_smul {Q : Type} [Group Q] [Fintype Q] (H : Subgroup Q)
    [Fintype H] (u v : Q ⧸ H) [DecidablePred fun x : Q => x • u = v] :
    (Finset.univ.filter fun x : Q => x • u = v).card = Fintype.card H := by
  classical
  obtain ⟨a, rfl⟩ := Quotient.exists_rep u
  obtain ⟨b, rfl⟩ := Quotient.exists_rep v
  have hiff : ∀ x : Q, x • (a : Q ⧸ H) = (b : Q ⧸ H) ↔ ∃ h : H, x = b * (h : Q) * a⁻¹ := by
    intro x
    change ((x * a : Q) : Q ⧸ H) = (b : Q ⧸ H) ↔ _
    rw [QuotientGroup.eq]
    constructor
    · intro hx
      refine ⟨⟨((x * a)⁻¹ * b)⁻¹, H.inv_mem hx⟩, ?_⟩
      group
    · rintro ⟨h, rfl⟩
      have heq : (b * (h : Q) * a⁻¹ * a)⁻¹ * b = (h : Q)⁻¹ := by group
      rw [heq]
      exact H.inv_mem h.2
  let f : H → {x : Q // x • (a : Q ⧸ H) = (b : Q ⧸ H)} :=
    fun h => ⟨b * (h : Q) * a⁻¹, (hiff _).2 ⟨h, rfl⟩⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · intro h1 h2 heq
      have heq' : b * (h1 : Q) * a⁻¹ = b * (h2 : Q) * a⁻¹ := congrArg Subtype.val heq
      apply Subtype.ext
      calc
        (h1 : Q) = b⁻¹ * (b * (h1 : Q) * a⁻¹) * a := by group
        _ = b⁻¹ * (b * (h2 : Q) * a⁻¹) * a := by rw [heq']
        _ = (h2 : Q) := by group
    · rintro ⟨x, hx⟩
      obtain ⟨h, rfl⟩ := (hiff x).1 hx
      exact ⟨h, rfl⟩
  calc
    (Finset.univ.filter fun x : Q => x • (a : Q ⧸ H) = (b : Q ⧸ H)).card
        = Fintype.card {x : Q // x • (a : Q ⧸ H) = (b : Q ⧸ H)} := (Fintype.card_subtype _).symm
    _ = Fintype.card H := (Fintype.card_of_bijective hf_bij).symm

private lemma card_fun_zero {X : Type*} [Fintype X] [DecidableEq X] (q : ℕ) [NeZero q]
    (U : Finset X) :
    (Finset.univ.filter fun f : X → Fin q => ∀ u ∈ U, f u = 0).card =
      q ^ (Fintype.card X - U.card) := by
  classical
  let A := {f : X → Fin q // ∀ u ∈ U, f u = 0}
  let B := {x : X // x ∉ U} → Fin q
  let φ : A → B := fun f x => f.1 x.1
  let ψ : B → A := fun g => ⟨fun x => if hx : x ∈ U then 0 else g ⟨x, hx⟩, fun u hu => by simp [hu]⟩
  have heq : Equiv A B :=
    { toFun := φ
      invFun := ψ
      left_inv := fun f => by
        apply Subtype.ext
        funext x
        dsimp [φ, ψ]
        by_cases hx : x ∈ U
        · simp [hx, f.2 x hx]
        · simp [hx]
      right_inv := fun g => by
        funext x
        dsimp [φ, ψ]
        simp [x.2] }
  have hcardB : Fintype.card {x : X // x ∉ U} = Fintype.card X - U.card := by
    rw [Fintype.card_subtype]
    have hsplit := Finset.card_sdiff_add_card_inter (Finset.univ : Finset X) U
    simp only [Finset.univ_inter] at hsplit
    have hfilter : Finset.univ.filter (fun x : X => x ∉ U) = Finset.univ \ U := by
      ext x; simp
    rw [hfilter]
    rw [Finset.card_univ] at hsplit
    omega
  calc
    (Finset.univ.filter fun f : X → Fin q => ∀ u ∈ U, f u = 0).card
        = Fintype.card A := (Fintype.card_subtype _).symm
    _ = Fintype.card B := Fintype.card_congr heq
    _ = q ^ Fintype.card {x : X // x ∉ U} := by
        rw [Fintype.card_fun, Fintype.card_fin]
    _ = q ^ (Fintype.card X - U.card) := by rw [hcardB]

private lemma kedlaya_index_two (Q : Type) [Group Q] [Fintype Q] (H : Subgroup Q)
    (hm2 : H.index = 2) :
    ∃ T : Finset Q, IsProductFree (T : Set Q) ∧
      ((7 : ℝ) / 384) * Fintype.card Q / (H.index : ℝ) ^ ((1 : ℝ) / 2) ≤ (T.card : ℝ) := by
  classical
  have hN : H.Normal := Subgroup.normal_of_index_eq_two hm2
  let T : Finset Q := Finset.univ.filter fun x => x ∉ H
  refine ⟨T, isProductFree_iff.2 ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, T, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy hxy
    have hx1 : (x : Q ⧸ H) ≠ 1 := by rwa [ne_eq, QuotientGroup.eq_one_iff]
    have hy1 : (y : Q ⧸ H) ≠ 1 := by rwa [ne_eq, QuotientGroup.eq_one_iff]
    have hcardX : Fintype.card (Q ⧸ H) = 2 := by
      rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card H, hm2]
    have hx_eq_y : (x : Q ⧸ H) = (y : Q ⧸ H) := by
      by_contra hne
      have h3 : ({1, (x : Q ⧸ H), (y : Q ⧸ H)} : Finset (Q ⧸ H)).card = 3 := by
        simp [hx1.symm, hy1.symm, hne]
      have hle := Finset.card_le_univ ({1, (x : Q ⧸ H), (y : Q ⧸ H)} : Finset (Q ⧸ H))
      rw [hcardX] at hle
      omega
    have hy_inv : (y : Q ⧸ H)⁻¹ = (y : Q ⧸ H) := by
      have hy1' : (y : Q ⧸ H)⁻¹ ≠ 1 := by simp [hy1]
      by_contra hne
      have h3 : ({1, (y : Q ⧸ H), (y : Q ⧸ H)⁻¹} : Finset (Q ⧸ H)).card = 3 := by
        simp [hy1.symm, hy1'.symm, Ne.symm hne]
      have hle := Finset.card_le_univ ({1, (y : Q ⧸ H), (y : Q ⧸ H)⁻¹} : Finset (Q ⧸ H))
      rw [hcardX] at hle
      omega
    have hmul : ((x * y : Q) : Q ⧸ H) = 1 := by
      change (x : Q ⧸ H) * (y : Q ⧸ H) = 1
      rw [hx_eq_y]
      conv_lhs => arg 1; rw [← hy_inv]
      rw [inv_mul_cancel]
    rw [QuotientGroup.eq_one_iff] at hmul
    exact hxy hmul
  · have hH_mul := Subgroup.index_mul_card H
    rw [hm2, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hH_mul
    have hH_card : (Finset.univ.filter fun x : Q => x ∈ H).card = Fintype.card H := by
      rw [← Fintype.card_subtype]
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Q)) (p := fun x : Q => x ∈ H)
    rw [Finset.card_univ, hH_card] at hpart
    have hT_eq : T.card = Fintype.card H := by
      dsimp [T]
      omega
    have hT2 : 2 * T.card = Fintype.card Q := by omega
    have hT2R : (2 : ℝ) * (T.card : ℝ) = (Fintype.card Q : ℝ) := by exact_mod_cast hT2
    have hsq2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 2) := by
      simpa using Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [hm2]
    calc
      ((7 : ℝ) / 384) * Fintype.card Q / ((2 : ℕ) : ℝ) ^ ((1 : ℝ) / 2)
          ≤ ((7 : ℝ) / 384) * Fintype.card Q / 1 := by
              apply div_le_div_of_nonneg_left (by positivity) zero_lt_one
              exact_mod_cast hsq2
      _ = ((7 : ℝ) / 192) * (T.card : ℝ) := by rw [← hT2R]; ring
      _ ≤ (T.card : ℝ) := by
          have h0 : (0 : ℝ) ≤ (T.card : ℝ) := Nat.cast_nonneg _
          nlinarith

/-- Kedlaya's product-free set from a proper subgroup of given index. -/
theorem coset_bound : ∃ b > (0 : ℝ), ∀ (Q : Type) [Group Q] [Fintype Q] (H : Subgroup Q), H ≠ ⊤ →
    ∃ T : Finset Q, IsProductFree (T : Set Q) ∧
      b * Fintype.card Q / (H.index : ℝ) ^ ((1 : ℝ) / 2) ≤ (T.card : ℝ) := by
  classical
  refine ⟨(7 : ℝ) / 384, by norm_num, fun Q _ _ H hH => ?_⟩
  set m : ℕ := H.index
  have hm1 : 1 < m := H.one_lt_index_of_ne_top hH
  by_cases hm2 : m = 2
  · exact kedlaya_index_two Q H hm2
  have hm3 : 3 ≤ m := by omega
  let q : ℕ := 4 * (Nat.sqrt m + 1)
  have hsqrt1 : 1 ≤ Nat.sqrt m := by
    rw [Nat.le_sqrt]; omega
  have hq8 : 8 ≤ q := by dsimp [q]; omega
  have hq_pos : 0 < q := by omega
  let : NeZero q := ⟨hq_pos.ne'⟩
  have h16m_lt : 16 * m < q ^ 2 := by
    have hlt := Nat.lt_succ_sqrt m
    dsimp [q]
    nlinarith
  have hq2_le : q ^ 2 ≤ 64 * m := by
    have hle := Nat.sqrt_le m
    have h2 : Nat.sqrt m + 1 ≤ 2 * Nat.sqrt m := by omega
    calc
      q ^ 2 = 16 * (Nat.sqrt m + 1) * (Nat.sqrt m + 1) := by dsimp [q]; ring
      _ ≤ 16 * (2 * Nat.sqrt m) * (2 * Nat.sqrt m) := by gcongr
      _ = 64 * (Nat.sqrt m * Nat.sqrt m) := by ring
      _ ≤ 64 * m := Nat.mul_le_mul_left 64 hle
  have hX_card : Fintype.card (Q ⧸ H) = m := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card H]
  have hH_mul : m * Fintype.card H = Fintype.card Q := by
    have := Subgroup.index_mul_card H
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at this
  let s0 : Q ⧸ H := (1 : Q)
  let Fix (x : Q) : Finset (Q ⧸ H) := Finset.univ.filter fun u : Q ⧸ H => x • u = u
  let Q0 : Finset Q := Finset.univ.filter fun x : Q => x • s0 ≠ s0 ∧ (Fix x).card ≤ 2
  have hQ0_ge : Fintype.card Q ≤ 3 * Q0.card := by
    let Bad1 : Finset Q := Finset.univ.filter fun x : Q => x • s0 = s0
    let Bad2 : Finset Q := Finset.univ.filter fun x : Q => 3 ≤ (Fix x).card
    have hBad1 : Bad1.card = Fintype.card H := card_fiber_smul H s0 s0
    have hsum_fix : ∑ x : Q, (Fix x).card = Fintype.card Q := by
      have heq : ∑ x : Q, (Fix x).card =
          ∑ x : Q, ∑ u : Q ⧸ H, if x • u = u then 1 else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp [Fix]
      rw [heq, Finset.sum_comm]
      calc
        ∑ u : Q ⧸ H, ∑ x : Q, (if x • u = u then 1 else 0)
            = ∑ u : Q ⧸ H, (Finset.univ.filter fun x : Q => x • u = u).card := by
              refine Finset.sum_congr rfl fun u _ => by simp
        _ = ∑ _u : Q ⧸ H, Fintype.card H := by
            refine Finset.sum_congr rfl fun u _ => card_fiber_smul H u u
        _ = Fintype.card (Q ⧸ H) * Fintype.card H := by simp
        _ = Fintype.card Q := by rw [hX_card, hH_mul]
    have hBad2 : 3 * Bad2.card ≤ Fintype.card Q := by
      calc
        3 * Bad2.card = ∑ _x ∈ Bad2, 3 := by simp [mul_comm]
        _ ≤ ∑ x ∈ Bad2, (Fix x).card := Finset.sum_le_sum fun x hx => (Finset.mem_filter.1 hx).2
        _ ≤ ∑ x : Q, (Fix x).card := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ = Fintype.card Q := hsum_fix
    have huniv_sub : (Finset.univ : Finset Q) ⊆ Q0 ∪ (Bad1 ∪ Bad2) := by
      intro x _
      simp only [Finset.mem_union, Q0, Bad1, Bad2, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1 : x • s0 = s0
      · simp [h1]
      · by_cases h2 : 3 ≤ (Fix x).card
        · simp [h2]
        · left; exact ⟨h1, by omega⟩
    have hcard_univ := Finset.card_le_card huniv_sub
    have hunion : (Q0 ∪ (Bad1 ∪ Bad2)).card ≤ Q0.card + Bad1.card + Bad2.card :=
      (Finset.card_union_le _ _).trans (by
        have := Finset.card_union_le Bad1 Bad2
        omega)
    rw [Finset.card_univ] at hcard_univ
    have hBad1_le : 3 * Bad1.card ≤ Fintype.card Q := by
      rw [hBad1, ← hH_mul]
      exact Nat.mul_le_mul_right _ hm3
    omega
  let T (f : (Q ⧸ H) → Fin q) : Finset Q :=
    Finset.univ.filter fun x : Q => f (x • s0) = 0 ∧ ∀ u : Q ⧸ H, ¬ (f u = 0 ∧ f (x • u) = 0)
  have hT_pf : ∀ f : (Q ⧸ H) → Fin q, IsProductFree (T f : Set Q) := by
    intro f
    rw [isProductFree_iff]
    intro x hx y hy hxy
    simp only [Finset.mem_coe, T, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy hxy
    have hxy' : f (x • (y • s0)) = 0 := by simpa [mul_smul] using hxy.1
    exact hx.2 (y • s0) ⟨hy.1, hxy'⟩
  have hx_count : ∀ x ∈ Q0, 7 * q ^ (m - 1) ≤
      16 * (Finset.univ.filter fun f : (Q ⧸ H) → Fin q => x ∈ T f).card := by
    intro x hx
    have hx_prop : x • s0 ≠ s0 ∧ (Fix x).card ≤ 2 := (Finset.mem_filter.1 hx).2
    let Good : Finset ((Q ⧸ H) → Fin q) := Finset.univ.filter fun f => f (x • s0) = 0
    let Bad (u : Q ⧸ H) : Finset ((Q ⧸ H) → Fin q) :=
      Finset.univ.filter fun f => f (x • s0) = 0 ∧ f u = 0 ∧ f (x • u) = 0
    have hGood_card : Good.card = q ^ (m - 1) := by
      have hsub : Good = Finset.univ.filter fun f : (Q ⧸ H) → Fin q => ∀ y ∈ ({x • s0} : Finset (Q ⧸ H)), f y = 0 := by
        ext f; simp [Good]
      rw [hsub, card_fun_zero, hX_card, Finset.card_singleton]
    have hsub_good : Good \ (Finset.univ.biUnion Bad) ⊆
        Finset.univ.filter fun f : (Q ⧸ H) → Fin q => x ∈ T f := by
      intro f hf
      simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_filter, Good, Bad, T] at hf ⊢
      push Not at hf
      exact ⟨hf.1, fun u ⟨h1, h2⟩ => hf.2 u hf.1 h1 h2⟩
    have hcard_diff : Good.card - (Finset.univ.biUnion Bad).card ≤
        (Finset.univ.filter fun f : (Q ⧸ H) → Fin q => x ∈ T f).card := by
      have hsub2 : Good ⊆ (Good \ (Finset.univ.biUnion Bad)) ∪ (Finset.univ.biUnion Bad) :=
        fun f hf => by by_cases h : f ∈ Finset.univ.biUnion Bad <;> simp [hf, h]
      have hc1 : Good.card ≤ (Good \ (Finset.univ.biUnion Bad)).card +
          (Finset.univ.biUnion Bad).card :=
        (Finset.card_le_card hsub2).trans (Finset.card_union_le _ _)
      have hc2 := Finset.card_le_card hsub_good
      omega
    have hBad_sum : (Finset.univ.biUnion Bad).card ≤ ∑ u : Q ⧸ H, (Bad u).card :=
      Finset.card_biUnion_le
    have hBad_card : ∀ u : Q ⧸ H, (Bad u).card =
        q ^ (m - ({x • s0, u, x • u} : Finset (Q ⧸ H)).card) := by
      intro u
      have hsub : Bad u = Finset.univ.filter fun f : (Q ⧸ H) → Fin q =>
          ∀ y ∈ ({x • s0, u, x • u} : Finset (Q ⧸ H)), f y = 0 := by
        ext f; simp [Bad]
      rw [hsub, card_fun_zero, hX_card]
    have hfix_ne : ∀ u ∈ Fix x, u ≠ x • s0 := by
      intro u hu heq
      have hfix : x • u = u := (Finset.mem_filter.1 hu).2
      rw [heq] at hfix
      have hinj : x • s0 = s0 := smul_left_cancel x hfix
      exact hx_prop.1 hinj
    have hBad_bound : ∑ u : Q ⧸ H, (Bad u).card ≤ 4 * q ^ (m - 2) + m * q ^ (m - 3) := by
      let S2 : Finset (Q ⧸ H) := Fix x ∪ {x • s0, s0}
      have hS2_card : S2.card ≤ 4 := by
        dsimp only [S2]
        have := Finset.card_union_le (Fix x) ({x • s0, s0} : Finset (Q ⧸ H))
        have h2 : ({x • s0, s0} : Finset (Q ⧸ H)).card ≤ 2 := Finset.card_le_two
        omega
      have hS2_bd : ∀ u ∈ S2, (Bad u).card ≤ q ^ (m - 2) := by
        intro u hu
        rw [hBad_card u]
        refine Nat.pow_le_pow_right hq_pos (Nat.sub_le_sub_left ?_ m)
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, S2] at hu
        rcases hu with hu_fix | rfl | rfl
        · have hne := hfix_ne u hu_fix
          have h2 : ({x • s0, u} : Finset (Q ⧸ H)).card = 2 := by simp [hne.symm]
          rw [← h2]
          refine Finset.card_le_card fun z hz => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          tauto
        · have hx_ne_xx : x • (x • s0) ≠ x • s0 := fun h => hx_prop.1 (smul_left_cancel x h)
          have h2 : ({x • s0, x • (x • s0)} : Finset (Q ⧸ H)).card = 2 := by simp [hx_ne_xx.symm]
          rw [← h2]
          refine Finset.card_le_card fun z hz => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          tauto
        · have h2 : ({x • s0, s0} : Finset (Q ⧸ H)).card = 2 := by simp [hx_prop.1]
          rw [← h2]
          refine Finset.card_le_card fun z hz => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          tauto
      have hcompl_bd : ∀ u ∉ S2, (Bad u).card ≤ q ^ (m - 3) := by
        intro u hu
        rw [hBad_card u]
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, S2, Fix,
          Finset.mem_filter, Finset.mem_univ, true_and] at hu
        push Not at hu
        have h1 : x • s0 ≠ u := Ne.symm hu.2.1
        have h2 : x • s0 ≠ x • u := fun h => hu.2.2 (smul_left_cancel x h.symm)
        have h3 : u ≠ x • u := Ne.symm hu.1
        have hcard3 : ({x • s0, u, x • u} : Finset (Q ⧸ H)).card = 3 := by
          simp [h1, h2, h3]
        rw [hcard3]
      calc
        ∑ u : Q ⧸ H, (Bad u).card
            = (∑ u ∈ S2, (Bad u).card) + ∑ u ∈ Finset.univ \ S2, (Bad u).card := by
              rw [← Finset.sum_sdiff (Finset.subset_univ S2), add_comm]
        _ ≤ (∑ _u ∈ S2, q ^ (m - 2)) + ∑ _u ∈ Finset.univ \ S2, q ^ (m - 3) := by
              gcongr
              · exact hS2_bd _ ‹_›
              · exact hcompl_bd _ (Finset.mem_sdiff.1 ‹_›).2
        _ = S2.card * q ^ (m - 2) + (Finset.univ \ S2).card * q ^ (m - 3) := by simp
        _ ≤ 4 * q ^ (m - 2) + m * q ^ (m - 3) := by
            have hle_m : (Finset.univ \ S2).card ≤ m := by
              calc
                (Finset.univ \ S2).card ≤ (Finset.univ : Finset (Q ⧸ H)).card :=
                  Finset.card_le_card Finset.sdiff_subset
                _ = m := by rw [Finset.card_univ, hX_card]
            gcongr
    have hpow1 : q ^ (m - 1) = q ^ 2 * q ^ (m - 3) := by
      rw [← pow_add]; congr 1; omega
    have hpow2 : q ^ (m - 2) = q * q ^ (m - 3) := by
      conv_lhs => rw [show m - 2 = 1 + (m - 3) by omega, pow_add, pow_one]
    have hpoly : 7 * q ^ 2 + 16 * (4 * q + m) ≤ 16 * q ^ 2 := by
      have hq8' : 0 ≤ q - 8 := by omega
      nlinarith [hq8, h16m_lt]
    have hscale : 7 * q ^ (m - 1) + 16 * (Finset.univ.biUnion Bad).card ≤ 16 * Good.card := by
      calc
        7 * q ^ (m - 1) + 16 * (Finset.univ.biUnion Bad).card
            ≤ 7 * q ^ (m - 1) + 16 * (4 * q ^ (m - 2) + m * q ^ (m - 3)) := by
              gcongr; exact hBad_sum.trans hBad_bound
        _ = (7 * q ^ 2 + 16 * (4 * q + m)) * q ^ (m - 3) := by rw [hpow1, hpow2]; ring
        _ ≤ (16 * q ^ 2) * q ^ (m - 3) := Nat.mul_le_mul_right _ hpoly
        _ = 16 * Good.card := by rw [hGood_card, hpow1]; ring
    omega
  have hsum_all : 7 * (Fintype.card Q) * q ^ m ≤ 48 * q * ∑ f : (Q ⧸ H) → Fin q, (T f).card := by
    have hswap : ∑ f : (Q ⧸ H) → Fin q, (T f).card =
        ∑ x : Q, (Finset.univ.filter fun f : (Q ⧸ H) → Fin q => x ∈ T f).card := by
      have h1 : ∀ f : (Q ⧸ H) → Fin q, (T f).card =
          ∑ x : Q, if x ∈ T f then 1 else 0 := fun f => by simp
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => by simp
    calc
      7 * Fintype.card Q * q ^ m
          ≤ 7 * (3 * Q0.card) * q ^ m := by gcongr
      _ = 3 * q * (Q0.card * (7 * q ^ (m - 1))) := by
          have : q ^ m = q * q ^ (m - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ']
          rw [this]; ring
      _ ≤ 3 * q * ∑ x ∈ Q0, (16 * (Finset.univ.filter fun f : (Q ⧸ H) → Fin q => x ∈ T f).card) := by
          gcongr
          calc
            Q0.card * (7 * q ^ (m - 1)) = ∑ _x ∈ Q0, 7 * q ^ (m - 1) := by simp
            _ ≤ ∑ x ∈ Q0, 16 * (Finset.univ.filter fun f : (Q ⧸ H) → Fin q => x ∈ T f).card :=
                Finset.sum_le_sum fun x hx => hx_count x hx
      _ = 48 * q * ∑ x ∈ Q0, (Finset.univ.filter fun f : (Q ⧸ H) → Fin q => x ∈ T f).card := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 48 * q * ∑ x : Q, (Finset.univ.filter fun f : (Q ⧸ H) → Fin q => x ∈ T f).card :=
          Nat.mul_le_mul_left _ (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
      _ = 48 * q * ∑ f : (Q ⧸ H) → Fin q, (T f).card := by rw [hswap]
  have hex_f : ∃ f : (Q ⧸ H) → Fin q, 7 * Fintype.card Q ≤ 48 * q * (T f).card := by
    by_contra hlt
    push Not at hlt
    have hsum_lt : 48 * q * ∑ f : (Q ⧸ H) → Fin q, (T f).card <
        ∑ _f : (Q ⧸ H) → Fin q, 7 * Fintype.card Q := by
      rw [Finset.mul_sum]
      exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun f _ => hlt f
    have hcard_fn : (Finset.univ : Finset ((Q ⧸ H) → Fin q)).card = q ^ m := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hX_card]
    simp only [Finset.sum_const, hcard_fn, smul_eq_mul] at hsum_lt
    rw [mul_comm (q ^ m)] at hsum_lt
    omega
  obtain ⟨f, hf⟩ := hex_f
  refine ⟨T f, hT_pf f, ?_⟩
  have hfR : (7 : ℝ) * (Fintype.card Q : ℝ) ≤ 48 * (q : ℝ) * ((T f).card : ℝ) := by
    exact_mod_cast hf
  have hqR : (q : ℝ) ≤ 8 * (m : ℝ) ^ ((1 : ℝ) / 2) := by
    have hsq_le : ((q : ℝ)) ^ 2 ≤ (8 * (m : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg m)]
      norm_num
      exact_mod_cast hq2_le
    nlinarith [Real.rpow_nonneg (Nat.cast_nonneg m) ((1 : ℝ) / 2)]
  have hm_posR : (0 : ℝ) < (m : ℝ) ^ ((1 : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < m)) _
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  calc
    ((7 : ℝ) / 384) * (Fintype.card Q : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 2)
        = (7 * (Fintype.card Q : ℝ)) / (48 * (8 * (m : ℝ) ^ ((1 : ℝ) / 2))) := by ring
    _ ≤ (7 * (Fintype.card Q : ℝ)) / (48 * (q : ℝ)) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        linarith
    _ ≤ ((T f).card : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        linarith

end Coset

private theorem abelian_simple (Q : Type) [Group Q] [Fintype Q] (hs : IsSimpleGroup Q)
    (hc : ∀ x y : Q, x * y = y * x) :
    ∃ T : Finset Q, IsProductFree (T : Set Q) ∧
      (1 / 4 : ℝ) * Fintype.card Q ≤ (T.card : ℝ) := by
  classical
  let : CommGroup Q := { ‹Group Q› with mul_comm := hc }
  obtain ⟨p, hp, ⟨e⟩⟩ := exists_prime_addEquiv_ZMod (G := Q)
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp2 : 2 ≤ p := hp.two_le
  let I := Finset.Icc (p / 3 + 1) (2 * p / 3)
  let f : Q ≃ ZMod p := Additive.ofMul.trans e.toEquiv
  have f_mul (x y : Q) : f (x * y) = f x + f y :=
    e.map_add (Additive.ofMul x) (Additive.ofMul y)
  let g (m : ℕ) : Q := f.symm (m : ZMod p)
  have fg (m : ℕ) : f (g m) = (m : ZMod p) := f.apply_symm_apply _
  have mlt {m : ℕ} (hm : m ∈ I) : m < p := by
    have hr := (Finset.mem_Icc.mp hm).2
    omega
  have val (m : ℕ) (hm : m ∈ I) : (f (g m)).val = m := by
    rw [fg, ZMod.val_natCast_of_lt (mlt hm)]
  let T := I.image g
  refine ⟨T, ?_, ?_⟩
  · rw [isProductFree_iff]
    intro x hx y hy hxy
    change x ∈ I.image g at hx
    change y ∈ I.image g at hy
    change x * y ∈ I.image g at hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp hxy
    have hsum : f (g c) = f (g a) + f (g b) := (congrArg f heq).trans (f_mul _ _)
    have hbounda := Finset.mem_Icc.mp ha
    have hboundb := Finset.mem_Icc.mp hb
    have hboundc := Finset.mem_Icc.mp hc
    have he := congrArg ZMod.val hsum
    rw [val c hc] at he
    by_cases hab : a + b < p
    · rw [ZMod.val_add_of_lt (by rwa [val a ha, val b hb]), val a ha, val b hb] at he
      omega
    · rw [ZMod.val_add_of_le (by rw [val a ha, val b hb]; omega), val a ha, val b hb] at he
      omega
  · have hT : T.card = I.card := Finset.card_image_of_injOn fun a ha b hb hab => by
      have he := congrArg (fun q : Q => (f q).val) hab
      rwa [val a ha, val b hb] at he
    have hQ : Fintype.card Q = p := (Fintype.card_congr f).trans (ZMod.card p)
    have hN : p ≤ 4 * I.card := by
      rw [Nat.card_Icc]
      rcases (show p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 from by omega) with h | h | h <;>
        omega
    have hR : (p : ℝ) ≤ 4 * (I.card : ℝ) := by exact_mod_cast hN
    rw [hQ, hT]
    linarith

private theorem combine_index {a b n m s : ℝ} (ha : 0 < a) (hn : 0 < n) (hm : 0 < m)
    (hindex : m ≤ a * n ^ ((3 : ℝ) / 7))
    (hsize : b * n / m ^ ((1 : ℝ) / 2) ≤ s) (hs : 0 ≤ s) :
    (b / a ^ ((1 : ℝ) / 2)) * n ^ ((11 : ℝ) / 14) ≤ s := by
  have hmroot := Real.rpow_pos_of_pos hm ((1 : ℝ) / 2)
  have haroot := Real.rpow_pos_of_pos ha ((1 : ℝ) / 2)
  have hnpow := Real.rpow_pos_of_pos hn ((3 : ℝ) / 14)
  have hroot : m ^ ((1 : ℝ) / 2) ≤ a ^ ((1 : ℝ) / 2) * n ^ ((3 : ℝ) / 14) := by
    calc
      _ ≤ (a * n ^ ((3 : ℝ) / 7)) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow hm.le hindex (by norm_num)
      _ = _ := by
        rw [Real.mul_rpow ha.le (Real.rpow_nonneg hn.le _), ← Real.rpow_mul hn.le]
        norm_num
  apply le_of_mul_le_mul_right _ (mul_pos haroot hnpow)
  calc
    (b / a ^ ((1 : ℝ) / 2) * n ^ ((11 : ℝ) / 14)) *
        (a ^ ((1 : ℝ) / 2) * n ^ ((3 : ℝ) / 14)) =
        b * (n ^ ((11 : ℝ) / 14) * n ^ ((3 : ℝ) / 14)) := by
      field_simp
    _ = b * n := by rw [← Real.rpow_add hn]; norm_num
    _ ≤ s * m ^ ((1 : ℝ) / 2) := (div_le_iff₀ hmroot).mp hsize
    _ ≤ s * (a ^ ((1 : ℝ) / 2) * n ^ ((3 : ℝ) / 14)) :=
      mul_le_mul_of_nonneg_left hroot hs

private theorem pullback_product_free {G Q : Type} [Group G] [Fintype G] [Group Q] [Fintype Q]
    (f : G →* Q) (hf : Function.Surjective f) {c : ℝ} (hc : 0 ≤ c)
    (T : Finset Q) (hT : IsProductFree (T : Set Q))
    (hcard : c * (Fintype.card Q : ℝ) ^ ((11 : ℝ) / 14) ≤ (T.card : ℝ)) :
    ∃ S : Finset G, IsProductFree (S : Set G) ∧
      c * (Fintype.card G : ℝ) ^ ((11 : ℝ) / 14) ≤ (S.card : ℝ) := by
  classical
  let S : Finset G := Finset.univ.filter (fun g => f g ∈ T)
  let k := (Finset.univ.filter (fun g : G => f g = 1)).card
  have hk : 1 ≤ k := by
    exact Finset.card_pos.mpr ⟨1, by simp⟩
  have hcount (U : Finset Q) :
      (Finset.univ.filter (fun g : G => f g ∈ U)).card = U.card * k := by
    rw [← Finset.sum_card_fiberwise_eq_card_filter Finset.univ U (fun g : G => f g)]
    apply Finset.sum_const_nat
    intro u _
    exact MonoidHom.card_fiber_eq_of_mem_range f (hf u) (hf 1)
  have hS : S.card = T.card * k := hcount T
  have hG : Fintype.card G = Fintype.card Q * k := by
    simpa using hcount Finset.univ
  refine ⟨S, isProductFree_iff.mpr ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and, map_mul] at hx hy hxy
    exact isProductFree_iff.mp hT (f x) hx (f y) hy hxy
  · have hkpow : (k : ℝ) ^ ((11 : ℝ) / 14) ≤ (k : ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk) (by norm_num : (11 : ℝ) / 14 ≤ 1)
    rw [hG, hS, Nat.cast_mul, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity), ← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hkpow (by positivity)).trans
      (mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg _))

private theorem simple_quotient (G : Type) [Group G] [Fintype G] (hG : Nontrivial G) :
    ∃ (N : Subgroup G) (_ : N.Normal), IsSimpleGroup (G ⧸ N) := by
  classical
  let : Nontrivial G := hG
  let : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  let S : Set (Subgroup G) := {H | H.Normal ∧ H ≠ ⊤}
  have hb : (⊥ : Subgroup G) ∈ S := ⟨inferInstance, bot_ne_top⟩
  obtain ⟨N, -, hN⟩ := S.toFinite.exists_le_maximal hb
  have hn : N.Normal := hN.prop.1
  let f := QuotientGroup.mk' N
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective N
  have : Nontrivial (G ⧸ N) := not_subsingleton_iff_nontrivial.mp fun h =>
    hN.prop.2 (QuotientGroup.subgroup_eq_top_of_subsingleton N h)
  refine ⟨N, hn, ⟨?_⟩⟩
  intro H hH
  by_cases htop : H = ⊤
  · exact Or.inr htop
  left
  have hproper : H.comap f ≠ ⊤ := by
    intro heq
    exact htop ((Subgroup.comap_injective hf) (heq.trans (Subgroup.comap_top f).symm))
  have hcomap : H.comap f = N := (hN.eq_of_le ⟨hH.comap f, hproper⟩
    (QuotientGroup.le_comap_mk' N H)).symm
  apply Subgroup.comap_injective hf
  simpa [f] using hcomap

/-- The bound for all groups from the index bound for nonabelian simple groups. -/
theorem of_index (h1 : ∃ a > (0 : ℝ), ∀ (Q : Type) [Group Q] [Fintype Q], IsSimpleGroup Q →
      (¬ ∀ x y : Q, x * y = y * x) →
      ∃ H : Subgroup Q, H ≠ ⊤ ∧
        (H.index : ℝ) ≤ a * (Fintype.card Q : ℝ) ^ ((3 : ℝ) / 7)) :
    ∃ c > (0 : ℝ), ∀ (G : Type) [Group G] [Fintype G], Nontrivial G →
      ∃ S : Finset G, IsProductFree (S : Set G) ∧
        c * (Fintype.card G : ℝ) ^ ((11 : ℝ) / 14) ≤ (S.card : ℝ) := by
  classical
  obtain ⟨a, ha, hindex⟩ := h1
  obtain ⟨b, hb, hcoset⟩ := coset_bound
  let c := min (b / a ^ ((1 : ℝ) / 2)) (1 / 4)
  have hc : 0 < c := lt_min (div_pos hb (Real.rpow_pos_of_pos ha _)) (by norm_num)
  refine ⟨c, hc, ?_⟩
  intro G _ _ hG
  obtain ⟨N, hN, hsimple⟩ := simple_quotient G hG
  let : N.Normal := hN
  let : Fintype (G ⧸ N) := Fintype.ofFinite _
  have hq : (0 : ℝ) < Fintype.card (G ⧸ N) := by exact_mod_cast Fintype.card_pos
  have hq1 : (1 : ℝ) ≤ Fintype.card (G ⧸ N) := by
    exact_mod_cast Fintype.card_pos
  obtain ⟨T, hT, hTc⟩ : ∃ T : Finset (G ⧸ N), IsProductFree (T : Set (G ⧸ N)) ∧
      c * (Fintype.card (G ⧸ N) : ℝ) ^ ((11 : ℝ) / 14) ≤ (T.card : ℝ) := by
    by_cases hcomm : ∀ x y : G ⧸ N, x * y = y * x
    · obtain ⟨T, hT, hsize⟩ := abelian_simple (G ⧸ N) hsimple hcomm
      have hpow : (Fintype.card (G ⧸ N) : ℝ) ^ ((11 : ℝ) / 14) ≤
          (Fintype.card (G ⧸ N) : ℝ) := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num : (11 : ℝ) / 14 ≤ 1)
      exact ⟨T, hT, (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
        ((mul_le_mul_of_nonneg_left hpow (by norm_num)).trans hsize)⟩
    · obtain ⟨H, hH, hm⟩ := hindex (G ⧸ N) hsimple hcomm
      obtain ⟨T, hT, hsize⟩ := hcoset (G ⧸ N) H hH
      have hmpos : (0 : ℝ) < (H.index : ℝ) := by
        exact_mod_cast (zero_lt_one.trans (H.one_lt_index_of_ne_top hH))
      have hbound := combine_index ha hq hmpos hm hsize (Nat.cast_nonneg _)
      exact ⟨T, hT, (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans hbound⟩
  exact pullback_product_free (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
    hc.le T hT hTc

section Index

open scoped LinearAlgebra.Projectivization

/-- A nontrivial action on a finite set gives a proper subgroup of small index. -/
theorem small_index_of_action {S X : Type} [Group S] [Finite X] [MulAction S X]
    (s : S) (x : X) (h : s • x ≠ x) :
    ∃ H : Subgroup S, H ≠ ⊤ ∧ H.index ≤ Nat.card X := by
  refine ⟨MulAction.stabilizer S x, fun ht => h ?_, ?_⟩
  · have : s ∈ MulAction.stabilizer S x := ht ▸ Subgroup.mem_top s
    exact this
  · rw [MulAction.index_stabilizer]
    exact Set.ncard_le_card _

/-- A point stabilizer in an alternating group. -/
theorem alternating_index {S : Type} [Group S] {n : ℕ} (e : S ≃* alternatingGroup (Fin n))
    (hS : 12 < Nat.card S) :
    ∃ H : Subgroup S, H ≠ ⊤ ∧ H.index ^ 7 ≤ 512 * Nat.card S ^ 3 := by
  classical
  have hcard : Nat.card S = Nat.card (alternatingGroup (Fin n)) := Nat.card_congr e.toEquiv
  have hn : 5 ≤ n := by
    by_contra hlt
    have hle : Nat.card (alternatingGroup (Fin n)) ≤ 12 := by
      have : n < 5 := by omega
      rw [Nat.card_eq_fintype_card]
      interval_cases n <;> decide +kernel
    omega
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have h2 : 2 * Nat.card S = n.factorial := by
    rw [hcard, two_mul_nat_card_alternatingGroup, Nat.card_perm, Nat.card_fin]
  have hfac : n ^ 3 ≤ 2 * n.factorial := by
    clear h2 hcard e
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      have ih' : m ^ 3 ≤ 2 * m.factorial := ih
      rw [Nat.factorial_succ]
      have h1 : (m + 1) ^ 2 ≤ m ^ 3 := by nlinarith [Nat.mul_le_mul hm hm]
      calc (m + 1) ^ 3 = (m + 1) * (m + 1) ^ 2 := by ring
        _ ≤ (m + 1) * (2 * m.factorial) := Nat.mul_le_mul_left _ (h1.trans ih')
        _ = _ := by ring
  let : MulAction S (Fin n) :=
    MulAction.compHom (Fin n) ((alternatingGroup (Fin n)).subtype.comp e.toMonoidHom)
  have hmove : ∃ (s : S) (x : Fin n), s • x ≠ x := by
    by_contra hall
    push Not at hall
    have : Subsingleton S := ⟨fun s t => by
      apply e.injective
      apply Subtype.ext
      ext x
      have hs : ((e s : alternatingGroup (Fin n)) : Equiv.Perm (Fin n)) x = x := hall s x
      have ht : ((e t : alternatingGroup (Fin n)) : Equiv.Perm (Fin n)) x = x := hall t x
      rw [hs, ht]⟩
    have := Nat.card_of_subsingleton (1 : S)
    omega
  obtain ⟨s, x, hx⟩ := hmove
  obtain ⟨H, hH, hi⟩ := small_index_of_action s x hx
  rw [Nat.card_fin] at hi
  refine ⟨H, hH, ?_⟩
  have h3 : n ^ 3 ≤ 4 * Nat.card S := by omega
  calc H.index ^ 7 ≤ n ^ 7 := Nat.pow_le_pow_left hi 7
    _ ≤ n ^ 9 := Nat.pow_le_pow_right (by omega) (by norm_num)
    _ = (n ^ 3) ^ 3 := by ring
    _ ≤ (4 * Nat.card S) ^ 3 := Nat.pow_le_pow_left h3 3
    _ = 64 * Nat.card S ^ 3 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by norm_num)

/-- The projective space of `F ^ n` has at most `2 * |F| ^ (n - 1)` points. -/
theorem card_projective_le (F : Type) [Field F] [Finite F] (n : ℕ) :
    Nat.card (ℙ F (Fin n → F)) ≤ 2 * Nat.card F ^ (n - 1) := by
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have h := Projectivization.card' F (Fin n → F)
  rw [Nat.card_fun, Nat.card_fin] at h
  generalize Nat.card (ℙ F (Fin n → F)) = P at h ⊢
  generalize Nat.card F = q at h hq ⊢
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 2 := ⟨q - 2, by omega⟩
  have hr : r + 2 - 1 = r + 1 := by omega
  rw [hr] at h
  cases n with
  | zero =>
    have h0 : P * (r + 1) = 0 := by simpa using h.symm
    have hP : P = 0 := (Nat.mul_eq_zero.mp h0).resolve_right (by omega)
    simp [hP]
  | succ m =>
    rw [Nat.add_sub_cancel]
    rw [pow_succ] at h
    by_contra hlt
    push Not at hlt
    nlinarith [Nat.mul_le_mul_right (r + 1) hlt.le]

/-- An element of the projective linear group which fixes all points is trivial. -/
theorem pgl_faithful {F : Type} [Field F] {n : ℕ} (g : Matrix.ProjGenLinGroup (Fin n) F)
    (hg : ∀ x : ℙ F (Fin n → F), g • x = x) : g = 1 := by
  induction g using Matrix.ProjGenLinGroup.induction_on with
  | mk g =>
    rw [Matrix.ProjGenLinGroup.mk_eq_one,
      Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
    obtain ⟨a, ha⟩ := (Matrix.toLin' g.val).exists_eq_smul_id_of_forall_notLinearIndependent
      fun v => by
        by_cases hv : v = 0
        · simp [hv, linearIndependent_fin2]
        · have h := hg (.mk F v hv)
          rw [Projectivization.PGL.mk_smul_mk, Projectivization.mk_eq_mk_iff'] at h
          obtain ⟨b, hb⟩ := h
          rw [LinearIndependent.pair_iff' hv]
          push Not
          exact ⟨b, hb⟩
    refine ⟨a, ?_⟩
    have h1 : g.val = LinearMap.toMatrix' (Matrix.toLin' g.val) :=
      (LinearMap.toMatrix'_toLin' _).symm
    rw [h1, ha]
    exact (LinearMap.toMatrix'_algebraMap a).symm

/-- A nontrivial projective representation gives a proper subgroup of small index. -/
theorem linear_index {S F : Type} [Group S] [Field F] [Finite F] {n : ℕ}
    (f : S →* Matrix.ProjGenLinGroup (Fin n) F) (hf : f ≠ 1) {C : ℕ}
    (hC : Nat.card F ^ (7 * (n - 1)) ≤ C * Nat.card S ^ 3) :
    ∃ H : Subgroup S, H ≠ ⊤ ∧ H.index ^ 7 ≤ (128 * C) * Nat.card S ^ 3 := by
  let : MulAction S (ℙ F (Fin n → F)) := MulAction.compHom _ f
  have hmove : ∃ (s : S) (x : ℙ F (Fin n → F)), s • x ≠ x := by
    by_contra hall
    push Not at hall
    exact hf (MonoidHom.ext fun s => pgl_faithful (f s) (hall s))
  have : Finite (ℙ F (Fin n → F)) := (Projectivization.finite_iff_of_finite F (Fin n → F)).mpr inferInstance
  obtain ⟨s, x, hx⟩ := hmove
  obtain ⟨H, hH, hi⟩ := small_index_of_action s x hx
  refine ⟨H, hH, ?_⟩
  calc H.index ^ 7 ≤ (2 * Nat.card F ^ (n - 1)) ^ 7 :=
        Nat.pow_le_pow_left (hi.trans (card_projective_le F n)) 7
    _ = 128 * Nat.card F ^ (7 * (n - 1)) := by rw [mul_pow, ← pow_mul, mul_comm (n - 1) 7]; norm_num
    _ ≤ 128 * (C * Nat.card S ^ 3) := Nat.mul_le_mul_left _ hC
    _ = _ := by ring

/-- A Sylow normalizer in a finite nonabelian simple group is proper. -/
theorem sylow_normalizer_ne_top {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    (hS : ¬ IsMulCommutative S) {p : ℕ} (hp : p.Prime) (hd : p ∣ Nat.card S) (P : Sylow p S) :
    Subgroup.normalizer ((P : Subgroup S) : Set S) ≠ ⊤ := by
  have : Fact p.Prime := ⟨hp⟩
  intro hN
  have hPn : (P : Subgroup S).Normal := Subgroup.normalizer_eq_top_iff.mp hN
  rcases hPn.eq_bot_or_eq_top with h | h
  · exact P.ne_bot_of_dvd_card hd h
  · have hpS : IsPGroup p S := by
      have h1 : IsPGroup p (⊤ : Subgroup S) := h ▸ P.isPGroup'
      exact h1.of_equiv Subgroup.topEquiv
    have hc : Nontrivial (Subgroup.center S) := hpS.center_nontrivial
    rcases (inferInstance : (Subgroup.center S).Normal).eq_bot_or_eq_top with hb | ht
    · rw [hb] at hc
      exact not_subsingleton _ (inferInstance : Subsingleton (⊥ : Subgroup S))
    · exact hS ⟨⟨fun a b => by
        have ha : a ∈ Subgroup.center S := ht ▸ Subgroup.mem_top a
        exact (Subgroup.mem_center_iff.mp ha b).symm⟩⟩

/-- A small nontrivial conjugacy class gives a proper subgroup of small index. -/
theorem small_class {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    (hS : ¬ IsMulCommutative S) {k : ℕ}
    (h : ∃ x : S, x ≠ 1 ∧ (Subgroup.centralizer {x}).index ^ 7 ≤ k) :
    ∃ H : Subgroup S, H ≠ ⊤ ∧ H.index ^ 7 ≤ k := by
  obtain ⟨x, hx, hi⟩ := h
  refine ⟨_, fun ht => ?_, hi⟩
  have hxc : x ∈ Subgroup.center S := Subgroup.mem_center_iff.mpr fun g =>
    Subgroup.mem_centralizer_singleton_iff.mp (ht ▸ Subgroup.mem_top g)
  rcases (inferInstance : (Subgroup.center S).Normal).eq_bot_or_eq_top with hb | hc
  · exact hx (Subgroup.mem_bot.mp (hb ▸ hxc))
  · exact hS ⟨⟨fun a b => by
      have ha : a ∈ Subgroup.center S := hc ▸ Subgroup.mem_top a
      exact (Subgroup.mem_center_iff.mp ha b).symm⟩⟩

end Index

section Odd

open Subgroup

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

/-- The odd order theorem follows from its statement for a minimal simple group. -/
theorem odd_solvable (h1 : ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S],
    Odd (Nat.card S) → (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) → IsMulCommutative S) :
    ∀ k : ℕ, ∀ (G : Type) [Group G] [Finite G], Nat.card G = k → Odd k → Group.IsSolvable G := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro G _ _ hk hodd
    have hsub : ∀ K : Subgroup G, K ≠ ⊤ → Group.IsSolvable K := by
      intro K hK
      have hdvd : Nat.card K ∣ k := hk ▸ Subgroup.card_subgroup_dvd_card K
      have hlt : Nat.card K < k := by
        rw [← hk]
        refine lt_of_le_of_ne (Subgroup.card_le_card_group K) fun he => hK ?_
        exact Subgroup.eq_top_of_card_eq K he
      exact ih _ hlt K rfl (hodd.of_dvd_nat hdvd)
    by_cases hs : ∃ K : Subgroup G, K.Normal ∧ K ≠ ⊥ ∧ K ≠ ⊤
    · obtain ⟨K, hKn, hKb, hKt⟩ := hs
      have hK := hsub K hKt
      have hmul : K.index * Nat.card K = k := by rw [K.index_mul_card, hk]
      have hK1 : 1 < Nat.card K := (Subgroup.one_lt_card_iff_ne_bot K).mpr hKb
      have hi : 0 < K.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
      have : Group.IsSolvable K := hK
      have hq : Group.IsSolvable (G ⧸ K) :=
        ih K.index (by nlinarith) (G ⧸ K) rfl (hodd.of_dvd_nat (Dvd.intro _ hmul))
      exact Group.isSolvable_of_ker_le_range K.subtype (QuotientGroup.mk' K) (by simp)
    · push Not at hs
      rcases subsingleton_or_nontrivial G with hG | hG
      · infer_instance
      · have : IsSimpleGroup G := ⟨fun K hK => by
          by_cases hb : K = ⊥
          · exact Or.inl hb
          · exact Or.inr (hs K hK hb)⟩
        have hc := h1 G (hk ▸ hodd) hsub
        exact Group.isSolvable_of_comm fun a b => hc.is_comm.comm a b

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

/-- If a nontrivial Sylow `p`-subgroup is not central in its normalizer, then `p ^ 3` divides the
group order, or some prime divisor of the group order divides `p ^ 2 - 1`. -/
theorem cube_dvd_or {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (P : Sylow p G)
    (hP : ¬ normalizer (P : Set G) ≤ centralizer (P : Set G)) :
    p ^ 3 ∣ Nat.card G ∨ ∃ q, q.Prime ∧ q ∣ Nat.card G ∧ q ∣ p ^ 2 - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨h3, hno⟩ := hcon
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp P.isPGroup'
  have hk2 : k ≤ 2 := by
    by_contra h
    exact h3 (((pow_dvd_pow p (by omega)).trans hk.symm.dvd).trans
      (Subgroup.card_subgroup_dvd_card (P : Subgroup G)))
  have hcomm : IsMulCommutative P := by
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with h | h | h
    · rw [h, pow_zero] at hk
      have := (Nat.card_eq_one_iff_unique.mp hk).1
      exact ⟨⟨fun a b => Subsingleton.elim _ _⟩⟩
    · rw [h, pow_one] at hk
      have := isCyclic_of_prime_card hk
      exact IsCyclic.isMulCommutative
    · rw [h] at hk
      exact IsPGroup.isMulCommutative_of_card_eq_prime_sq hk
  have hPC : (P : Subgroup G) ≤ centralizer (P : Set G) := fun a ha =>
    Subgroup.mem_centralizer_iff.mpr fun b hb =>
      congrArg Subtype.val (hcomm.is_comm.comm (⟨b, hb⟩ : P) ⟨a, ha⟩)
  apply hP
  let f := (P : Subgroup G).normalizerMonoidHom
  have hker : f.ker = (centralizer (P : Set G)).subgroupOf (normalizer (P : Set G)) :=
    (P : Subgroup G).normalizerMonoidHom_ker
  have hcard : Nat.card f.range = (centralizer (P : Set G)).relIndex (normalizer (P : Set G)) := by
    rw [← Subgroup.index_ker, hker]; rfl
  have hone : Nat.card f.range = 1 := by
    by_contra hne
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨φ, hφ⟩ := exists_prime_orderOf_dvd_card' (G := f.range) q hqd
    rw [← Subgroup.orderOf_coe] at hφ
    have hqp : q ≠ p := by
      rintro rfl
      rw [hcard] at hqd
      have h1 := hqd.trans (Subgroup.relIndex_dvd_of_le_left (normalizer (P : Set G)) hPC)
      have h2 := Subgroup.relIndex_mul_index (Subgroup.le_normalizer (H := (P : Subgroup G)))
      exact P.not_dvd_index (h2 ▸ h1.mul_right _)
    refine hno q hq ?_ (prime_dvd_of_aut hp hq hqp hk2 hk φ hφ)
    exact hqd.trans ((Subgroup.card_range_dvd f).trans (Subgroup.card_subgroup_dvd_card _))
  rw [hcard] at hone
  exact Subgroup.relIndex_eq_one.mp hone

/-- If the centralizer of some nontrivial element is not nilpotent, then this holds for an element
of prime order. -/
theorem exists_prime_order {G : Type*} [Group G] [Finite G] {x : G} (hx : x ≠ 1)
    (hn : ¬ Group.IsNilpotent (centralizer {x})) :
    ∃ y : G, (orderOf y).Prime ∧ ¬ Group.IsNilpotent (centralizer {y}) := by
  have h1 : orderOf x ≠ 1 := fun h => hx (orderOf_eq_one_iff.mp h)
  obtain ⟨p, hp, m, hm⟩ := Nat.exists_prime_and_dvd h1
  have hpos := orderOf_pos x
  have hm0 : m ≠ 0 := by rintro rfl; omega
  have ho : orderOf (x ^ m) = p := by
    rw [orderOf_pow_of_dvd hm0 ⟨p, by rw [hm, mul_comm]⟩, hm]
    exact Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hm0)
  refine ⟨x ^ m, ho ▸ hp, fun h => hn ?_⟩
  have hle : centralizer {x} ≤ centralizer {x ^ m} := fun g hg =>
    Subgroup.mem_centralizer_singleton_iff.mpr
      (show Commute g (x ^ m) from
        Commute.pow_right (Subgroup.mem_centralizer_singleton_iff.mp hg) m)
  have := h
  have h2 : Group.IsNilpotent ((centralizer {x}).subgroupOf (centralizer {x ^ m})) :=
    inferInstance
  exact Group.nilpotent_of_mulEquiv (Subgroup.subgroupOfEquivOfLe hle)

/-- **Nilpotent centralizers** (Suzuki; Feit, Hall and Thompson). A finite simple group of odd
order with solvable proper subgroups is commutative if the centralizer of each nontrivial element
is nilpotent. -/
def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Odd (Nat.card S) →
  (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) →
  (∀ x : S, x ≠ 1 → Group.IsNilpotent (centralizer {x})) → IsMulCommutative S

/-- **The general case** (Feit and Thompson). There is no finite nonabelian simple group of odd
order with solvable proper subgroups in which some element of prime order has a centralizer that
is not nilpotent. -/
def H2 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Odd (Nat.card S) →
  (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) →
  (∀ p, p.Prime → p ∣ Nat.card S → (∀ P : Sylow p S, ¬ normalizer P ≤ centralizer (P : Set S)) ∧
    (p ^ 3 ∣ Nat.card S ∨ ∃ q, q.Prime ∧ q ∣ Nat.card S ∧ q ∣ p ^ 2 - 1)) →
  ¬ ∃ x : S, (orderOf x).Prime ∧ ¬ Group.IsNilpotent (centralizer {x})

end Odd

/-- **Small conjugacy class** (corollary of the classification). A large finite nonabelian simple
group of even order that is not alternating, has no small projective representation over a finite
field, and has only small Sylow normalizers, has a small nontrivial conjugacy class. -/
def H3 : Prop :=
  ∃ C N : ℕ, ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S],
    ¬ IsMulCommutative S → Even (Nat.card S) → N < Nat.card S →
    (∀ n : ℕ, IsEmpty (S ≃* alternatingGroup (Fin n))) →
    (∀ (F : Type) [Field F] [Finite F] (n : ℕ) (f : S →* Matrix.ProjGenLinGroup (Fin n) F),
      f ≠ 1 → C * Nat.card S ^ 3 < Nat.card F ^ (7 * (n - 1))) →
    (∀ p : ℕ, p.Prime → p ∣ Nat.card S → ∀ P : Sylow p S,
      C * Nat.card S ^ 3 < (Subgroup.normalizer ((P : Subgroup S) : Set S)).index ^ 7) →
    ∃ x : S, x ≠ 1 ∧ (Subgroup.centralizer {x}).index ^ 7 ≤ C * Nat.card S ^ 3

/-- The odd order theorem for simple groups, from `H1` and `H2`. -/
theorem even_of_simple (h1 : H1) (h2 : H2) : ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S],
    ¬ IsMulCommutative S → Even (Nat.card S) := by
  have key : ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Odd (Nat.card S) →
      (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) → IsMulCommutative S := by
    intro S _ _ _ hodd hsol
    by_contra hnc
    have hloc : ∀ p, p.Prime → p ∣ Nat.card S →
        (∀ P : Sylow p S, ¬ Subgroup.normalizer P ≤ Subgroup.centralizer (P : Set S)) ∧
        (p ^ 3 ∣ Nat.card S ∨ ∃ q, q.Prime ∧ q ∣ Nat.card S ∧ q ∣ p ^ 2 - 1) := by
      intro p hp hd
      have hP := fun P : Sylow p S => sylow_not_central hnc hp hd P
      exact ⟨hP, cube_dvd_or hp default (hP default)⟩
    by_cases hcn : ∀ x : S, x ≠ 1 → Group.IsNilpotent (Subgroup.centralizer {x})
    · exact hnc (h1 S hodd hsol hcn)
    · push Not at hcn
      obtain ⟨x, hx, hn⟩ := hcn
      exact h2 S hodd hsol hloc (exists_prime_order hx hn)
  intro S _ _ _ hnc
  by_contra hS
  rw [Nat.not_even_iff_odd] at hS
  exact hnc (key S hS fun K _ =>
    odd_solvable key _ K rfl (hS.of_dvd_nat (Subgroup.card_subgroup_dvd_card K)))

/-- The index bound for nonabelian simple groups, from the three hypotheses. -/
theorem index_bound (heven : ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S],
    ¬ IsMulCommutative S → Even (Nat.card S)) (h3 : H3) :
    ∃ a > (0 : ℝ), ∀ (Q : Type) [Group Q] [Fintype Q], IsSimpleGroup Q →
      (¬ ∀ x y : Q, x * y = y * x) →
      ∃ H : Subgroup Q, H ≠ ⊤ ∧
        (H.index : ℝ) ≤ a * (Fintype.card Q : ℝ) ^ ((3 : ℝ) / 7) := by
  classical
  obtain ⟨C, N, hcore⟩ := h3
  let D : ℕ := 512 + 128 * C + (N + 12) ^ 4
  have hD : (0 : ℝ) < D := by
    have : 0 < D := by positivity
    exact_mod_cast this
  refine ⟨(D : ℝ) ^ ((1 : ℝ) / 7), Real.rpow_pos_of_pos hD _, ?_⟩
  intro Q _ _ hs hnc
  have hnc' : ¬ IsMulCommutative Q := fun h => hnc fun x y => h.is_comm.comm x y
  have key : ∃ H : Subgroup Q, H ≠ ⊤ ∧ H.index ^ 7 ≤ D * Nat.card Q ^ 3 := by
    have weaken {E : ℕ} (hE : E ≤ D)
        (h : ∃ H : Subgroup Q, H ≠ ⊤ ∧ H.index ^ 7 ≤ E * Nat.card Q ^ 3) :
        ∃ H : Subgroup Q, H ≠ ⊤ ∧ H.index ^ 7 ≤ D * Nat.card Q ^ 3 := by
      obtain ⟨H, h1, h2⟩ := h
      exact ⟨H, h1, h2.trans (Nat.mul_le_mul_right _ hE)⟩
    by_cases hsmall : Nat.card Q ≤ N + 12
    · refine weaken (E := (N + 12) ^ 4) (by simp only [D]; omega) ⟨⊥, bot_ne_top, ?_⟩
      rw [Subgroup.index_bot]
      calc Nat.card Q ^ 7 = Nat.card Q ^ 4 * Nat.card Q ^ 3 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hsmall 4)
    push Not at hsmall
    by_cases halt : ∃ n : ℕ, Nonempty (Q ≃* alternatingGroup (Fin n))
    · obtain ⟨n, ⟨e⟩⟩ := halt
      exact weaken (by simp only [D]; omega) (alternating_index e (by omega))
    by_cases hlin : ∃ (F : Type) (_ : Field F) (_ : Finite F) (n : ℕ)
        (f : Q →* Matrix.ProjGenLinGroup (Fin n) F), f ≠ 1 ∧
          Nat.card F ^ (7 * (n - 1)) ≤ C * Nat.card Q ^ 3
    · obtain ⟨F, _, _, n, f, hf, hle⟩ := hlin
      exact weaken (by simp only [D]; omega) (linear_index f hf hle)
    by_cases hsyl : ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card Q ∧ ∃ P : Sylow p Q,
        (Subgroup.normalizer ((P : Subgroup Q) : Set Q)).index ^ 7 ≤ C * Nat.card Q ^ 3
    · obtain ⟨p, hp, hd, P, hP⟩ := hsyl
      exact weaken (by simp only [D]; omega) ⟨_, sylow_normalizer_ne_top hnc' hp hd P, hP⟩
    refine weaken (E := C) (by simp only [D]; omega)
      (small_class hnc' (hcore Q hnc' (heven Q hnc') (by omega) ?_ ?_ ?_))
    · intro n
      exact not_nonempty_iff.mp fun h => halt ⟨n, h⟩
    · intro F _ _ n f hf
      by_contra h
      exact hlin ⟨F, _, inferInstance, n, f, hf, not_lt.mp h⟩
    · intro p hp hd P
      by_contra h
      exact hsyl ⟨p, hp, hd, P, not_lt.mp h⟩
  obtain ⟨H, hH, hi⟩ := key
  refine ⟨H, hH, ?_⟩
  rw [← Nat.card_eq_fintype_card]
  have hiR : (H.index : ℝ) ^ 7 ≤ (D : ℝ) * (Nat.card Q : ℝ) ^ 3 := by exact_mod_cast hi
  have hx : (0 : ℝ) ≤ (Nat.card Q : ℝ) := Nat.cast_nonneg _
  calc (H.index : ℝ) = ((H.index : ℝ) ^ 7) ^ ((1 : ℝ) / 7) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
        norm_num
    _ ≤ ((D : ℝ) * (Nat.card Q : ℝ) ^ 3) ^ ((1 : ℝ) / 7) :=
        Real.rpow_le_rpow (by positivity) hiR (by norm_num)
    _ = (D : ℝ) ^ ((1 : ℝ) / 7) * (Nat.card Q : ℝ) ^ ((3 : ℝ) / 7) := by
        rw [Real.mul_rpow hD.le (by positivity), ← Real.rpow_natCast (Nat.card Q : ℝ) 3,
          ← Real.rpow_mul hx]
        norm_num

theorem main : H1 → H2 → H3 → OMA.R_Green5_green_5_variants_kedlaya_R2.H2 := by
  intro h1 h2 h3
  obtain ⟨c, hc, h⟩ := of_index (index_bound (even_of_simple h1 h2) h3)
  exact ⟨c, hc, fun G _ _ hG _ => h G hG⟩

end OMA.R_Green5_green_5_variants_kedlaya_R2_H2_R1
