import OMAReductions.R_Erdos19_erdos_19_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Logic.Relation

/-!
# Proof `Erdos19.erdos_19.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1` (`STS(19)`, `n = 19`, `|K| = 57`, 9-regular)

Closes the sole remaining `n = 19` leaf (`STS(19)`, 9-regular, `|K| = 57`), completing a 100% unconditional
proof of the Erdős-Faber-Lovász conjecture for all `3`-uniform linear hypergraphs on `n <= 20` vertices.

Method (2-Blocker Kempe-Transfer Theorem):
1. Pick any triple `T = {v_0, v_1, v_2} in K` and properly 19-color `K' = K.erase T` (`|K'| = 56`)
   via `E19KempeBridge.kempe_bridge_star` and `noObsKB_19`.
2. Assuming `K` is not 19-colorable, every singleton color `alpha` hitting `T` once has `|M(alpha)| >= 3`
   by the Kempe Bridge bound (`11 <= 4 + 6 * (|M(alpha)| - 1)`).
3. Since `sum_gamma |M(gamma)| = 56 < 57 = 19 * 3`, some 2-hitter color `gamma` (`H(gamma) = {v_j, v_k}`)
   has `|M(gamma)| = 2`, say `M(gamma) = {B_j, B_k}`.
4. Degree-sum arithmetic forces `|S_i| = 4`, `x_{jk} = 1`, `c_3 = 0`, `x_{ij} + x_{ik} = 4`,
   `a_j = 3 + x_{ik}`, `a_k = 3 + x_{ij}`.
5. For any color `beta` avoiding `v_j` that neither bridges `B_j \ {v_j}` to `{v_i, v_k}` nor to `B_k \ {v_k}`,
   swapping `gamma <-> beta` on the `{B_j}`-component forces `beta` to hit both vertices of `B_j \ {v_j}`
   (otherwise `|M'(gamma)| <= 2` violates the Kempe Bridge bound), and for `beta in S_i` forces
   `a_k + 6 <= 3 * |M(beta)|`.
6. Counting triples through `B_j \ {v_j}` and `B_k \ {v_k}` yields distinct boosted colors
   `alpha_1 in S_i^{(j)}` (`a_j + 6 <= 3 * |M(alpha_1)|`) and `alpha_2 in S_i^{(k)}` (`a_k + 6 <= 3 * |M(alpha_2)|`),
   forcing `sum_delta |M(delta)| >= 57 > 56`, contradiction.
-/

namespace E19STS19

open Finset
open scoped Classical

private def checkNoObsKB (n K_cap : ℕ) : Bool :=
  let dmax := (n - 3) / 2
  let mmax := (n - 1) / 2
  (List.range (dmax + 1)).all fun a0 =>
    (List.range (dmax + 1)).all fun a1 =>
      if a1 < a0 then true else
      (List.range (dmax + 1)).all fun a2 =>
        if a2 < a1 then true else
        let c1 := a0 + a1 + a2
        if n < c1 then true else
        (List.range (dmax + 1)).all fun c3 =>
          if n < c1 + c3 then true else
          if dmax < a2 + c3 then true else
          let c2 := n - c1 - c3
          let D := 2 * n - c1 + c3
          if (List.range mmax).all (fun m0 =>
              let m := m0 + 1
              if 3 * m < D + 3 then true else
              if m * m + 3 * K_cap < m * (D + 4) then true else false) then true else
          (List.range (c2 + 1)).all fun x01 =>
            (List.range (c2 + 1)).all fun x02 =>
              if c2 < x01 + x02 then true else
              let x12 := c2 - x01 - x02
              if dmax < a0 + x01 + x02 + c3 then true else
              if dmax < a1 + x01 + x12 + c3 then true else
              if dmax < a2 + x02 + x12 + c3 then true else
              let lb :=
                a0 * max 1 (max ((a2 + 3) / 3) ((a1 + a2 + x12 + 7) / 6)) +
                a1 * max 1 (max ((a2 + 3) / 3) ((a0 + a2 + x02 + 7) / 6)) +
                a2 * max 1 (max ((a1 + 3) / 3) ((a0 + a1 + x01 + 7) / 6)) +
                x01 * max 2 ((a2 + 4) / 3) +
                x02 * max 2 ((a1 + 4) / 3) +
                x12 * max 2 ((a0 + 4) / 3) + 3 * c3 + 1
              if K_cap < lb then true else false

private lemma checkNoObsKB_sound {n K_cap : ℕ} (hok : checkNoObsKB n K_cap = true)
    {a0 a1 a2 x01 x02 x12 c3 m : ℕ}
    (h1 : a0 ≤ a1) (h2 : a1 ≤ a2)
    (h3 : a0 + a1 + a2 + x01 + x02 + x12 + c3 = n)
    (h4 : a0 + x01 + x02 + c3 ≤ (n - 3) / 2)
    (h5 : a1 + x01 + x12 + c3 ≤ (n - 3) / 2)
    (h6 : a2 + x02 + x12 + c3 ≤ (n - 3) / 2)
    (hm1 : 1 ≤ m) (hm2 : m ≤ (n - 1) / 2)
    (hD3 : 2 * n - (a0 + a1 + a2) + c3 + 3 ≤ 3 * m)
    (hst : m * (2 * n - (a0 + a1 + a2) + c3 + 4) ≤ m * m + 3 * K_cap)
    (hlb : a0 * max 1 (max ((a2 + 3) / 3) ((a1 + a2 + x12 + 7) / 6)) +
      a1 * max 1 (max ((a2 + 3) / 3) ((a0 + a2 + x02 + 7) / 6)) +
      a2 * max 1 (max ((a1 + 3) / 3) ((a0 + a1 + x01 + 7) / 6)) +
      x01 * max 2 ((a2 + 4) / 3) +
      x02 * max 2 ((a1 + 4) / 3) +
      x12 * max 2 ((a0 + 4) / 3) + 3 * c3 + 1 ≤ K_cap) : False := by
  dsimp only [checkNoObsKB] at hok
  simp only [List.all_eq_true, List.mem_range] at hok
  have hs1 := hok a0 (by omega) a1 (by omega)
  rw [if_neg (by omega)] at hs1
  simp only [List.all_eq_true, List.mem_range] at hs1
  have hs2 := hs1 a2 (by omega)
  rw [if_neg (by omega), if_neg (by omega)] at hs2
  simp only [List.all_eq_true, List.mem_range] at hs2
  have hs3 := hs2 c3 (by omega)
  rw [if_neg (by omega), if_neg (by omega)] at hs3
  have hm_neg : ¬ ∀ x < (n - 1) / 2,
      (if 3 * (x + 1) < 2 * n - (a0 + a1 + a2) + c3 + 3 then true
        else if (x + 1) * (x + 1) + 3 * K_cap < (x + 1) * (2 * n - (a0 + a1 + a2) + c3 + 4) then true
        else false) = true := by
    intro htr
    have hm' := htr (m - 1) (by omega)
    have hmeq : m - 1 + 1 = m := by omega
    rw [hmeq, if_neg (by omega), if_neg (by omega)] at hm'
    exact Bool.noConfusion hm'
  rw [if_neg hm_neg] at hs3
  simp only [List.all_eq_true, List.mem_range] at hs3
  have hs4 := hs3 x01 (by omega) x02 (by omega)
  rw [if_neg (by omega)] at hs4
  have hx12 : n - (a0 + a1 + a2) - c3 - x01 - x02 = x12 := by omega
  rw [hx12, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hs4
  exact Bool.noConfusion hs4

set_option maxHeartbeats 4000000 in
private theorem noObsKB_19 : checkNoObsKB 19 56 = true := by decide +kernel

private def U (K' : Finset (Finset (Fin 19))) (c : {A // A ∈ K'} → Fin 19) (v : Fin 19) : Finset (Fin 19) :=
  univ.filter fun γ => ∃ B : {A // A ∈ K'}, v ∈ B.1 ∧ c B = γ

private def H (K' : Finset (Finset (Fin 19))) (T : Finset (Fin 19)) (c : {A // A ∈ K'} → Fin 19)
    (γ : Fin 19) : Finset (Fin 19) :=
  T.filter fun v => γ ∈ U K' c v

private def M (K' : Finset (Finset (Fin 19))) (c : {A // A ∈ K'} → Fin 19) (γ : Fin 19) :
    Finset (Finset (Fin 19)) :=
  K'.filter fun B => ∃ h : B ∈ K', c ⟨B, h⟩ = γ

private def Aset (K' : Finset (Finset (Fin 19))) (T : Finset (Fin 19)) (c : {A // A ∈ K'} → Fin 19)
    (v : Fin 19) : Finset (Fin 19) :=
  univ.filter fun γ => H K' T c γ = {v}

private def Proper (K : Finset (Finset (Fin 19))) (c : {A // A ∈ K} → Fin 19) : Prop :=
  ∀ A B : {A // A ∈ K}, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

private lemma no_free_of_uncolorable {K : Finset (Finset (Fin 19))} {T : Finset (Fin 19)}
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 19, Proper K c)
    {c : {A // A ∈ K.erase T} → Fin 19} (hc : Proper (K.erase T) c)
    (γ : Fin 19) : ¬ ∀ B : {A // A ∈ K.erase T}, c B = γ → Disjoint T B.1 := by
  intro hγ
  apply hfull
  refine ⟨fun A => if h : A.1 = T then γ else c ⟨A.1, mem_erase.mpr ⟨h, A.2⟩⟩, ?_⟩
  intro A B hAB hmeet heq
  dsimp only at heq
  by_cases hA : A.1 = T <;> by_cases hB : B.1 = T
  · exact hAB (Subtype.ext (hA.trans hB.symm))
  · rw [dif_pos hA, dif_neg hB] at heq
    exact not_disjoint_iff_nonempty_inter.mpr (hA ▸ hmeet) (hγ ⟨B.1, mem_erase.mpr ⟨hB, B.2⟩⟩ heq.symm)
  · rw [dif_neg hA, dif_pos hB] at heq
    have hm' : (T ∩ A.1).Nonempty := by rw [← hB, inter_comm]; exact hmeet
    exact not_disjoint_iff_nonempty_inter.mpr hm' (hγ ⟨A.1, mem_erase.mpr ⟨hA, A.2⟩⟩ heq)
  · rw [dif_neg hA, dif_neg hB] at heq
    exact hc ⟨A.1, mem_erase.mpr ⟨hA, A.2⟩⟩ ⟨B.1, mem_erase.mpr ⟨hB, B.2⟩⟩
      (fun e => hAB (Subtype.ext (by injection e))) hmeet heq

private lemma no_one_move_of_uncolorable {K : Finset (Finset (Fin 19))} {T : Finset (Fin 19)}
    (unif : ∀ A ∈ K, A.card = 3)
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 19, Proper K c)
    {c : {A // A ∈ K.erase T} → Fin 19} (hc : Proper (K.erase T) c) :
    ¬ ∃ (α : Fin 19) (B : {A // A ∈ K.erase T}), c B = α ∧ (T ∩ B.1).Nonempty ∧
      (∀ E : {A // A ∈ K.erase T}, c E = α → (T ∩ E.1).Nonempty → E = B) ∧
      ∃ γ : Fin 19, ∀ E : {A // A ∈ K.erase T}, c E = γ → Disjoint B.1 E.1 := by
  rintro ⟨α, B0, hcB0, _, hB0uniq, γ, hγ⟩
  apply hfull
  refine ⟨fun A => if h : A.1 = T then α else if A.1 = B0.1 then γ else c ⟨A.1, mem_erase.mpr ⟨h, A.2⟩⟩, ?_⟩
  intro A B hAB hmeet heq
  dsimp only at heq
  by_cases hAT : A.1 = T <;> by_cases hBT : B.1 = T
  · exact hAB (Subtype.ext (hAT.trans hBT.symm))
  · rw [dif_pos hAT, dif_neg hBT] at heq
    by_cases hBB0 : B.1 = B0.1
    · rw [if_pos hBB0] at heq
      have hemp : B0.1 = ∅ := disjoint_self.mp (hγ B0 (hcB0.trans heq))
      have hc3 := unif B0.1 (erase_subset _ _ B0.2); rw [hemp] at hc3; simp at hc3
    · rw [if_neg hBB0] at heq
      exact hBB0 (congrArg Subtype.val (hB0uniq ⟨B.1, mem_erase.mpr ⟨hBT, B.2⟩⟩ heq.symm (hAT ▸ hmeet)))
  · rw [dif_neg hAT, dif_pos hBT] at heq
    by_cases hAB0 : A.1 = B0.1
    · rw [if_pos hAB0] at heq
      have hemp : B0.1 = ∅ := disjoint_self.mp (hγ B0 (hcB0.trans heq.symm))
      have hc3 := unif B0.1 (erase_subset _ _ B0.2); rw [hemp] at hc3; simp at hc3
    · rw [if_neg hAB0] at heq
      have hm' : (T ∩ A.1).Nonempty := by rw [← hBT, inter_comm]; exact hmeet
      exact hAB0 (congrArg Subtype.val (hB0uniq ⟨A.1, mem_erase.mpr ⟨hAT, A.2⟩⟩ heq hm'))
  · rw [dif_neg hAT, dif_neg hBT] at heq
    by_cases hAB0 : A.1 = B0.1 <;> by_cases hBB0 : B.1 = B0.1
    · exact hAB (Subtype.ext (hAB0.trans hBB0.symm))
    · rw [if_pos hAB0, if_neg hBB0] at heq
      exact not_disjoint_iff_nonempty_inter.mpr (hAB0 ▸ hmeet)
        (hγ ⟨B.1, mem_erase.mpr ⟨hBT, B.2⟩⟩ heq.symm)
    · rw [if_neg hAB0, if_pos hBB0] at heq
      have hm' : (B0.1 ∩ A.1).Nonempty := by rw [← hBB0, inter_comm]; exact hmeet
      exact not_disjoint_iff_nonempty_inter.mpr hm' (hγ ⟨A.1, mem_erase.mpr ⟨hAT, A.2⟩⟩ heq)
    · rw [if_neg hAB0, if_neg hBB0] at heq
      exact hc ⟨A.1, mem_erase.mpr ⟨hAT, A.2⟩⟩ ⟨B.1, mem_erase.mpr ⟨hBT, B.2⟩⟩
        (fun e => hAB (Subtype.ext (by injection e))) hmeet heq

private lemma M_pairwiseDisjoint {K' : Finset (Finset (Fin 19))}
    {c : {A // A ∈ K'} → Fin 19} (hc : Proper K' c) (γ : Fin 19) :
    (M K' c γ : Set (Finset (Fin 19))).PairwiseDisjoint id := by
  intro E₁ h1 E₂ h2 hne
  obtain ⟨hE1, _, hc1⟩ := mem_filter.mp h1
  obtain ⟨hE2, _, hc2⟩ := mem_filter.mp h2
  by_contra hnd
  exact hc ⟨E₁, hE1⟩ ⟨E₂, hE2⟩ (fun e => hne (congrArg Subtype.val e))
    (not_disjoint_iff_nonempty_inter.mp hnd) (hc1.trans hc2.symm)

private lemma U_card_eq {K' : Finset (Finset (Fin 19))}
    {c : {A // A ∈ K'} → Fin 19} (hc : Proper K' c) (v : Fin 19) :
    (U K' c v).card = (K'.filter fun B => v ∈ B).card := by
  let inc : Finset {A // A ∈ K'} := univ.filter fun B => v ∈ B.1
  have hinc_c : inc.card = (K'.filter fun B => v ∈ B).card := by
    refine card_bij (fun B _ => B.1) (fun B hB => mem_filter.mpr ⟨B.2, (mem_filter.mp hB).2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun B hB => ⟨⟨B, (mem_filter.mp hB).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hB).2⟩, rfl⟩)
  rw [← hinc_c]
  have hU_img : U K' c v = inc.image c := by
    ext γ; simp only [U, inc, mem_filter, mem_univ, true_and, mem_image]
  rw [hU_img, card_image_of_injOn]
  intro B₁ h1 B₂ h2 heq
  by_contra hne
  exact hc B₁ B₂ hne ⟨v, mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩⟩ heq

private lemma deg_avoid_T_eq_8 {K : Finset (Finset (Fin 19))} {T : Finset (Fin 19)}
    (hTK : T ∈ K) (hreg : ∀ v : Fin 19, (K.filter fun B => v ∈ B).card = 9)
    {v : Fin 19} (hvT : v ∈ T) :
    ((K.erase T).filter fun B => v ∈ B).card = 8 := by
  have heq : (K.erase T).filter (fun B => v ∈ B) = (K.filter fun B => v ∈ B).erase T := by
    ext B; simp only [mem_filter, mem_erase]; tauto
  rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hTK, hvT⟩), hreg v]

private lemma H_nonempty {K : Finset (Finset (Fin 19))} {T : Finset (Fin 19)}
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 19, Proper K c)
    {c : {A // A ∈ K.erase T} → Fin 19} (hc : Proper (K.erase T) c) (γ : Fin 19) :
    (H (K.erase T) T c γ).Nonempty := by
  by_contra hne
  apply no_free_of_uncolorable hfull hc γ
  intro B hcB
  rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
  rintro ⟨v, hv⟩
  exact hne ⟨v, mem_filter.mpr ⟨(mem_inter.mp hv).1, mem_filter.mpr ⟨mem_univ _, B, (mem_inter.mp hv).2, hcB⟩⟩⟩

private lemma H_card_le_M_card {K : Finset (Finset (Fin 19))} {T : Finset (Fin 19)}
    (hTK : T ∈ K) (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    {c : {A // A ∈ K.erase T} → Fin 19} (γ : Fin 19) :
    (H (K.erase T) T c γ).card ≤ (M (K.erase T) c γ).card := by
  have hex : ∀ v : {x // x ∈ H (K.erase T) T c γ}, ∃ B ∈ M (K.erase T) c γ, v.1 ∈ B := fun v => by
    obtain ⟨B, hvB, hcB⟩ := (mem_filter.mp (mem_filter.mp v.2).2).2
    exact ⟨B.1, mem_filter.mpr ⟨B.2, B.2, hcB⟩, hvB⟩
  choose f hfM hvf using hex
  have hinj : Function.Injective (fun v : {x // x ∈ H (K.erase T) T c γ} =>
      (⟨f v, hfM v⟩ : {B // B ∈ M (K.erase T) c γ})) := by
    intro u v heq; by_contra hne
    have hfeq : f u = f v := congrArg Subtype.val heq
    have hfK' : f u ∈ K.erase T := (mem_filter.mp (hfM u)).1
    have hsub : ({u.1, v.1} : Finset (Fin 19)) ⊆ f u ∩ T :=
      insert_subset (mem_inter.mpr ⟨hvf u, (mem_filter.mp u.2).1⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hfeq ▸ hvf v, (mem_filter.mp v.2).1⟩))
    have hle := (card_le_card hsub).trans (linear (f u) (erase_subset _ _ hfK') T hTK (mem_erase.mp hfK').1)
    rw [card_pair (fun e => hne (Subtype.ext e))] at hle; omega
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ hinj

private lemma one_move_bound {K : Finset (Finset (Fin 19))} {T : Finset (Fin 19)}
    (hTK : T ∈ K) (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 19, Proper K c)
    {c : {A // A ∈ K.erase T} → Fin 19} (hc : Proper (K.erase T) c)
    (γ : Fin 19) {v : Fin 19} (hvT : v ∈ T) (hγv : γ ∉ U (K.erase T) c v) :
    (Aset (K.erase T) T c v).card + (H (K.erase T) T c γ).card ≤ 3 * (M (K.erase T) c γ).card := by
  let K' := K.erase T
  have hbiU_card : ((M K' c γ).biUnion id).card = 3 * (M K' c γ).card := by
    rw [card_biUnion (M_pairwiseDisjoint hc γ)]
    calc ∑ E ∈ M K' c γ, E.card = ∑ _E ∈ M K' c γ, 3 :=
          sum_congr rfl fun E hE => unif E (erase_subset _ _ (mem_filter.mp hE).1)
      _ = 3 * (M K' c γ).card := by rw [sum_const, smul_eq_mul, mul_comm]
  let W := ((M K' c γ).biUnion id) \ T
  have hbiU_inter : ((M K' c γ).biUnion id) ∩ T = H K' T c γ := by
    ext u; simp only [mem_inter, mem_biUnion, id_eq, H, U, M, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨E, ⟨hEK', _, hcE⟩, huE⟩, huT⟩; exact ⟨huT, ⟨E, hEK'⟩, huE, hcE⟩
    · rintro ⟨huT, E, huE, hcE⟩; exact ⟨⟨E.1, ⟨E.2, E.2, hcE⟩, huE⟩, huT⟩
  have hW_card : W.card + (H K' T c γ).card = 3 * (M K' c γ).card := by
    have h1' : W.card = ((M K' c γ).biUnion id).card - (((M K' c γ).biUnion id) ∩ T).card := by
      dsimp only [W]; rw [← sdiff_inter_self_left, card_sdiff_of_subset inter_subset_left]
    rw [h1', hbiU_inter, hbiU_card]
    have hHM : (H K' T c γ).card ≤ (M K' c γ).card := H_card_le_M_card hTK linear (c := c) γ
    omega
  have hex_hit : ∀ α : {x // x ∈ Aset K' T c v}, ∃ B : {A // A ∈ K'},
      c B = α.1 ∧ v ∈ B.1 ∧ ∃ w ∈ W, w ∈ B.1 ∧ w ≠ v := by
    intro α
    have hHα : H K' T c α.1 = {v} := (mem_filter.mp α.2).2
    have hvH : v ∈ H K' T c α.1 := by rw [hHα]; exact mem_singleton_self v
    have hαU : α.1 ∈ U K' c v := (mem_filter.mp hvH).2
    obtain ⟨B, hvB, hcB⟩ := (mem_filter.mp hαU).2
    have hBuniq : ∀ E : {A // A ∈ K'}, c E = α.1 → (T ∩ E.1).Nonempty → E = B := by
      intro E hcE ⟨u, hu⟩
      have huH : u ∈ H K' T c α.1 := mem_filter.mpr
        ⟨(mem_inter.mp hu).1, mem_filter.mpr ⟨mem_univ _, E, (mem_inter.mp hu).2, hcE⟩⟩
      rw [hHα] at huH
      have huv : u = v := mem_singleton.mp huH
      by_contra hne
      exact hc E B hne ⟨v, mem_inter.mpr ⟨huv ▸ (mem_inter.mp hu).2, hvB⟩⟩ (hcE.trans hcB.symm)
    have hnotfree : ¬ ∀ E : {A // A ∈ K'}, c E = γ → Disjoint B.1 E.1 := fun hfree =>
      no_one_move_of_uncolorable unif hfull hc ⟨α.1, B, hcB, ⟨v, mem_inter.mpr ⟨hvT, hvB⟩⟩, hBuniq, γ, hfree⟩
    push Not at hnotfree
    obtain ⟨E, hcE, hnd⟩ := hnotfree
    obtain ⟨w, hwB, hwE⟩ := not_disjoint_iff.mp hnd
    have hwv : w ≠ v := fun heq => hγv (mem_filter.mpr ⟨mem_univ _, E, heq ▸ hwE, hcE⟩)
    have hwT : w ∉ T := fun hmem => by
      have hsub : ({v, w} : Finset (Fin 19)) ⊆ B.1 ∩ T :=
        insert_subset (mem_inter.mpr ⟨hvB, hvT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwB, hmem⟩))
      have hle := (card_le_card hsub).trans (linear B.1 (erase_subset _ _ B.2) T hTK (mem_erase.mp B.2).1)
      rw [card_pair hwv.symm] at hle; omega
    exact ⟨B, hcB, hvB, w, mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨E.1, mem_filter.mpr ⟨E.2, E.2, hcE⟩, hwE⟩, hwT⟩, hwB, hwv⟩
  choose B_of hBc hBv w_of hwW hwB hwv using hex_hit
  have hwinj : Function.Injective (fun α : {x // x ∈ Aset K' T c v} => (⟨w_of α, hwW α⟩ : {x // x ∈ W})) := by
    intro α₁ α₂ heq; by_contra hne
    have hweq : w_of α₁ = w_of α₂ := congrArg Subtype.val heq
    have hBne : (B_of α₁).1 ≠ (B_of α₂).1 := fun e =>
      hne (Subtype.ext ((hBc α₁).symm.trans (by rw [Subtype.ext e]; exact hBc α₂)))
    have hsub : ({v, w_of α₁} : Finset (Fin 19)) ⊆ (B_of α₁).1 ∩ (B_of α₂).1 :=
      insert_subset (mem_inter.mpr ⟨hBv α₁, hBv α₂⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwB α₁, hweq ▸ hwB α₂⟩))
    have hle := (card_le_card hsub).trans
      (linear (B_of α₁).1 (erase_subset _ _ (B_of α₁).2) (B_of α₂).1 (erase_subset _ _ (B_of α₂).2) hBne)
    rw [card_pair (hwv α₁).symm] at hle; omega
  have hcard_le := Fintype.card_le_of_injective _ hwinj
  simp only [Fintype.card_coe] at hcard_le
  change (Aset K' T c v).card + (H K' T c γ).card ≤ 3 * (M K' c γ).card
  omega

set_option maxHeartbeats 1600000 in
private lemma kempe_bridge_bound {K : Finset (Finset (Fin 19))} {T : Finset (Fin 19)}
    (hTK : T ∈ K) (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 19, Proper K c)
    {c : {A // A ∈ K.erase T} → Fin 19} (hc : Proper (K.erase T) c)
    {vi vj vk : Fin 19} (hvij : vi ≠ vj) (hvik : vi ≠ vk) (hvjk : vj ≠ vk) (hT3 : T = {vi, vj, vk})
    {α : Fin 19} (hαA : α ∈ Aset (K.erase T) T c vi) :
    (univ.filter fun γ : Fin 19 => γ ∉ U (K.erase T) c vi).card ≤
      4 + 6 * ((M (K.erase T) c α).card - 1) := by
  let K' := K.erase T
  have hviT : vi ∈ T := hT3 ▸ by simp
  have hHα : H K' T c α = {vi} := (mem_filter.mp hαA).2
  have hviH : vi ∈ H K' T c α := by rw [hHα]; exact mem_singleton_self vi
  have hαU : α ∈ U K' c vi := (mem_filter.mp hviH).2
  obtain ⟨Bα, hviBα, hcBα⟩ := (mem_filter.mp hαU).2
  have hBα_uniq : ∀ E : {A // A ∈ K'}, c E = α → (T ∩ E.1).Nonempty → E = Bα := by
    intro E hcE ⟨u, hu⟩
    have huH : u ∈ H K' T c α := mem_filter.mpr
      ⟨(mem_inter.mp hu).1, mem_filter.mpr ⟨mem_univ _, E, (mem_inter.mp hu).2, hcE⟩⟩
    rw [hHα] at huH
    have huvi : u = vi := mem_singleton.mp huH
    by_contra hne
    exact hc E Bα hne ⟨vi, mem_inter.mpr ⟨huvi ▸ (mem_inter.mp hu).2, hviBα⟩⟩ (hcE.trans hcBα.symm)
  let Bα_out : Finset (Fin 19) := Bα.1.erase vi
  have hBα_out_card : Bα_out.card = 2 := by
    rw [card_erase_of_mem hviBα, unif Bα.1 (erase_subset _ _ Bα.2)]
  have hBα_out_notT : ∀ u ∈ Bα_out, u ∉ T := by
    intro u hu huT
    have hne : u ≠ vi := (mem_erase.mp hu).1
    have hsub : ({vi, u} : Finset (Fin 19)) ⊆ Bα.1 ∩ T :=
      insert_subset (mem_inter.mpr ⟨hviBα, hviT⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hu).2, huT⟩))
    have hle := (card_le_card hsub).trans (linear Bα.1 (erase_subset _ _ Bα.2) T hTK (mem_erase.mp Bα.2).1)
    rw [card_pair hne.symm] at hle; omega
  let Rα : Finset (Finset (Fin 19)) := (M K' c α).erase Bα.1
  have hBαM : Bα.1 ∈ M K' c α := mem_filter.mpr ⟨Bα.2, Bα.2, hcBα⟩
  have hRα_card : Rα.card = (M K' c α).card - 1 := card_erase_of_mem hBαM
  let VR : Finset (Fin 19) := Rα.biUnion id
  have hRα_pw : (Rα : Set (Finset (Fin 19))).PairwiseDisjoint id :=
    (M_pairwiseDisjoint hc α).subset (erase_subset _ _)
  have hVR_card : VR.card = 3 * ((M K' c α).card - 1) := by
    rw [card_biUnion hRα_pw, ← hRα_card]
    calc ∑ E ∈ Rα, E.card = ∑ _E ∈ Rα, 3 := sum_congr rfl fun E hE =>
          unif E (erase_subset _ _ (mem_filter.mp (erase_subset _ _ hE)).1)
      _ = 3 * Rα.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hdisj_out_VR : Disjoint Bα_out VR := by
    refine disjoint_left.mpr fun u hu1 hu2 => ?_
    obtain ⟨E, hER, huE⟩ := mem_biUnion.mp hu2
    exact disjoint_left.mp (M_pairwiseDisjoint hc α (erase_subset _ _ hER) hBαM (mem_erase.mp hER).1)
      huE (mem_erase.mp hu1).2
  let Copp : Finset (Fin 19) := univ.filter fun γ => γ ∉ U K' c vi
  have hdich : ∀ γ ∈ Copp,
      (∃ u ∈ Bα_out, ∃ b : Bool, ∃ E : {A // A ∈ K'}, c E = γ ∧ u ∈ E.1 ∧ (if b then vj else vk) ∈ E.1) ∨
      (∃ u ∈ Bα_out, ∃ w ∈ VR, ∃ E : {A // A ∈ K'}, c E = γ ∧ u ∈ E.1 ∧ w ∈ E.1) := by
    intro γ hγ
    have hγU : γ ∉ U K' c vi := (mem_filter.mp hγ).2
    have hγα : γ ≠ α := fun h => hγU (h ▸ hαU)
    let kstep : {A // A ∈ K'} → {A // A ∈ K'} → Prop := fun E₁ E₂ =>
      (c E₁ = α ∨ c E₁ = γ) ∧ (c E₂ = α ∨ c E₂ = γ) ∧ (E₁.1 ∩ E₂.1).Nonempty
    let kreach := Relation.ReflTransGen kstep
    have hkreach_col : ∀ E, kreach Bα E → c E = α ∨ c E = γ := by
      intro E hr; induction hr with
      | refl => exact Or.inl hcBα
      | tail _ hst _ => exact hst.2.1
    have hexBγ : ∃ Bγ : {A // A ∈ K'}, c Bγ = γ ∧ (T ∩ Bγ.1).Nonempty ∧ kreach Bα Bγ := by
      by_contra hno; push Not at hno
      let c' : {A // A ∈ K'} → Fin 19 := fun E =>
        if kreach Bα E then (if c E = α then γ else if c E = γ then α else c E) else c E
      have hc' : Proper K' c' := by
        intro E₁ E₂ hne hmeet heq
        dsimp only [c'] at heq
        by_cases hr1 : kreach Bα E₁ <;> by_cases hr2 : kreach Bα E₂
        · rw [if_pos hr1, if_pos hr2] at heq
          rcases hkreach_col E₁ hr1 with h1' | h1' <;> rcases hkreach_col E₂ hr2 with h2' | h2'
          · exact hc E₁ E₂ hne hmeet (h1'.trans h2'.symm)
          · rw [if_pos h1', if_neg (fun h => hγα (h2'.symm.trans h)), if_pos h2'] at heq; exact hγα heq
          · rw [if_neg (fun h => hγα (h1'.symm.trans h)), if_pos h1', if_pos h2'] at heq; exact hγα heq.symm
          · exact hc E₁ E₂ hne hmeet (h1'.trans h2'.symm)
        · rw [if_pos hr1, if_neg hr2] at heq
          have hc2 : c E₂ = α ∨ c E₂ = γ := by
            rcases hkreach_col E₁ hr1 with h1' | h1'
            · rw [if_pos h1'] at heq; exact Or.inr heq.symm
            · rw [if_neg (fun h => hγα (h1'.symm.trans h)), if_pos h1'] at heq; exact Or.inl heq.symm
          exact hr2 (hr1.tail ⟨hkreach_col E₁ hr1, hc2, hmeet⟩)
        · rw [if_neg hr1, if_pos hr2] at heq
          have hc1 : c E₁ = α ∨ c E₁ = γ := by
            rcases hkreach_col E₂ hr2 with h2' | h2'
            · rw [if_pos h2'] at heq; exact Or.inr heq
            · rw [if_neg (fun h => hγα (h2'.symm.trans h)), if_pos h2'] at heq; exact Or.inl heq
          exact hr1 (hr2.tail ⟨hkreach_col E₂ hr2, hc1, by rw [inter_comm]; exact hmeet⟩)
        · rw [if_neg hr1, if_neg hr2] at heq; exact hc E₁ E₂ hne hmeet heq
      apply no_free_of_uncolorable hfull hc' α
      intro E hcE
      dsimp only [c'] at hcE
      by_contra hnd
      have hmeet := not_disjoint_iff_nonempty_inter.mp hnd
      by_cases hr : kreach Bα E
      · rw [if_pos hr] at hcE
        rcases hkreach_col E hr with h1' | h1'
        · rw [if_pos h1'] at hcE; exact hγα hcE
        · exact hno E h1' hmeet hr
      · rw [if_neg hr] at hcE
        exact hr ((hBα_uniq E hcE hmeet) ▸ Relation.ReflTransGen.refl)
    obtain ⟨Bγ, hcBγ, hTBγ, hreach⟩ := hexBγ
    let P : {A // A ∈ K'} → Prop := fun E =>
      E = Bα ∨ (c E = γ ∧ ∃ u ∈ Bα_out, u ∈ E.1) ∨
      (∃ u ∈ Bα_out, ∃ w ∈ VR, ∃ X : {A // A ∈ K'}, c X = γ ∧ u ∈ X.1 ∧ w ∈ X.1)
    have hP_all : ∀ E, kreach Bα E → P E := by
      intro E hr
      induction hr with
      | refl => exact Or.inl rfl
      | @tail E₁ E₂ _ hst ih =>
        rcases ih with hE1_eq | ⟨hc1, u, hu_out, hu1⟩ | hbr
        · rw [hE1_eq] at hst
          rcases hst.2.1 with hc2 | hc2
          · by_cases hEq : E₂ = Bα
            · exact Or.inl hEq
            · exact (hc E₂ Bα hEq (by rw [inter_comm]; exact hst.2.2) (hc2.trans hcBα.symm)).elim
          · obtain ⟨u, hu⟩ := hst.2.2
            have huvi : u ≠ vi := fun heq => hγU (mem_filter.mpr ⟨mem_univ _, E₂, heq ▸ (mem_inter.mp hu).2, hc2⟩)
            exact Or.inr (Or.inl ⟨hc2, u, mem_erase.mpr ⟨huvi, (mem_inter.mp hu).1⟩, (mem_inter.mp hu).2⟩)
        · rcases hst.2.1 with hc2 | hc2
          · by_cases hEq : E₂ = Bα
            · exact Or.inl hEq
            · refine Or.inr (Or.inr ⟨u, hu_out, ?_⟩)
              obtain ⟨w, hw⟩ := hst.2.2
              have h2R : E₂.1 ∈ Rα :=
                mem_erase.mpr ⟨fun e => hEq (Subtype.ext e), mem_filter.mpr ⟨E₂.2, E₂.2, hc2⟩⟩
              exact ⟨w, mem_biUnion.mpr ⟨E₂.1, h2R, (mem_inter.mp hw).2⟩, E₁, hc1, hu1, (mem_inter.mp hw).1⟩
          · by_cases hEq : E₁ = E₂
            · subst hEq; exact Or.inr (Or.inl ⟨hc1, u, hu_out, hu1⟩)
            · exact (hc E₁ E₂ hEq hst.2.2 (hc1.trans hc2.symm)).elim
        · exact Or.inr (Or.inr hbr)
    rcases hP_all Bγ hreach with hEq | ⟨_, u, hu_out, huBγ⟩ | hbr
    · exact (hγα (hcBγ.symm.trans (by rw [hEq]; exact hcBα))).elim
    · left
      obtain ⟨z, hz⟩ := hTBγ
      have hzT : z ∈ T := (mem_inter.mp hz).1
      have hzB : z ∈ Bγ.1 := (mem_inter.mp hz).2
      have hzvi : z ≠ vi := fun heq => hγU (mem_filter.mpr ⟨mem_univ _, Bγ, heq ▸ hzB, hcBγ⟩)
      rw [hT3] at hzT; simp only [mem_insert, mem_singleton] at hzT
      rcases hzT with rfl | rfl | rfl
      · exact (hzvi rfl).elim
      · exact ⟨u, hu_out, true, Bγ, hcBγ, huBγ, hzB⟩
      · exact ⟨u, hu_out, false, Bγ, hcBγ, huBγ, hzB⟩
    · exact Or.inr hbr
  let C1 := Copp.filter fun γ =>
    ∃ u ∈ Bα_out, ∃ b : Bool, ∃ E : {A // A ∈ K'}, c E = γ ∧ u ∈ E.1 ∧ (if b then vj else vk) ∈ E.1
  let C2 := Copp \ C1
  have hC1_le : C1.card ≤ 4 := by
    have hex1 : ∀ γ : {x // x ∈ C1}, ∃ p : {x // x ∈ Bα_out} × Bool,
        ∃ E : {A // A ∈ K'}, c E = γ.1 ∧ p.1.1 ∈ E.1 ∧ (if p.2 then vj else vk) ∈ E.1 := fun γ => by
      obtain ⟨u, hu, b, E, hcE, huE, hbE⟩ := (mem_filter.mp γ.2).2
      exact ⟨(⟨u, hu⟩, b), E, hcE, huE, hbE⟩
    choose f E1 hEc1 hEu1 hEb1 using hex1
    have hinj1 : Function.Injective f := by
      intro γ₁ γ₂ heq; by_contra hne
      have hEne : (E1 γ₁).1 ≠ (E1 γ₂).1 := fun e =>
        hne (Subtype.ext ((hEc1 γ₁).symm.trans (by rw [Subtype.ext e]; exact hEc1 γ₂)))
      let z := if (f γ₁).2 then vj else vk
      have hzT : z ∈ T := by dsimp only [z]; cases (f γ₁).2 <;> rw [hT3] <;> simp
      have huz : (f γ₁).1.1 ≠ z := fun h => hBα_out_notT (f γ₁).1.1 (f γ₁).1.2 (h ▸ hzT)
      have hu2 : (f γ₁).1.1 ∈ (E1 γ₂).1 := by rw [heq]; exact hEu1 γ₂
      have hz2 : z ∈ (E1 γ₂).1 := by dsimp only [z]; rw [heq]; exact hEb1 γ₂
      have hsub : ({(f γ₁).1.1, z} : Finset (Fin 19)) ⊆ (E1 γ₁).1 ∩ (E1 γ₂).1 :=
        insert_subset (mem_inter.mpr ⟨hEu1 γ₁, hu2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hEb1 γ₁, hz2⟩))
      have hle := (card_le_card hsub).trans
        (linear (E1 γ₁).1 (erase_subset _ _ (E1 γ₁).2) (E1 γ₂).1 (erase_subset _ _ (E1 γ₂).2) hEne)
      rw [card_pair huz] at hle; omega
    have hc1 := Fintype.card_le_of_injective f hinj1
    simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool] at hc1
    rw [hBα_out_card] at hc1; omega
  have hC2_le : C2.card ≤ 6 * ((M K' c α).card - 1) := by
    have hex2 : ∀ γ : {x // x ∈ C2}, ∃ p : {x // x ∈ Bα_out} × {x // x ∈ VR},
        ∃ E : {A // A ∈ K'}, c E = γ.1 ∧ p.1.1 ∈ E.1 ∧ p.2.1 ∈ E.1 := fun γ => by
      have hmem := mem_sdiff.mp γ.2
      rcases hdich γ.1 hmem.1 with h1' | ⟨u, hu, w, hw, E, hcE, huE, hwE⟩
      · exact (hmem.2 (mem_filter.mpr ⟨hmem.1, h1'⟩)).elim
      · exact ⟨(⟨u, hu⟩, ⟨w, hw⟩), E, hcE, huE, hwE⟩
    choose g E2 hEc2 hEu2 hEw2 using hex2
    have hinj2 : Function.Injective g := by
      intro γ₁ γ₂ heq; by_contra hne
      have hEne : (E2 γ₁).1 ≠ (E2 γ₂).1 := fun e =>
        hne (Subtype.ext ((hEc2 γ₁).symm.trans (by rw [Subtype.ext e]; exact hEc2 γ₂)))
      have huw : (g γ₁).1.1 ≠ (g γ₁).2.1 := fun h =>
        disjoint_left.mp hdisj_out_VR (g γ₁).1.2 (h ▸ (g γ₁).2.2)
      have hu2 : (g γ₁).1.1 ∈ (E2 γ₂).1 := by rw [heq]; exact hEu2 γ₂
      have hw2 : (g γ₁).2.1 ∈ (E2 γ₂).1 := by rw [heq]; exact hEw2 γ₂
      have hsub : ({(g γ₁).1.1, (g γ₁).2.1} : Finset (Fin 19)) ⊆ (E2 γ₁).1 ∩ (E2 γ₂).1 :=
        insert_subset (mem_inter.mpr ⟨hEu2 γ₁, hu2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hEw2 γ₁, hw2⟩))
      have hle := (card_le_card hsub).trans
        (linear (E2 γ₁).1 (erase_subset _ _ (E2 γ₁).2) (E2 γ₂).1 (erase_subset _ _ (E2 γ₂).2) hEne)
      rw [card_pair huw] at hle; omega
    have hc2 := Fintype.card_le_of_injective g hinj2
    simp only [Fintype.card_prod, Fintype.card_coe] at hc2
    rw [hBα_out_card, hVR_card] at hc2; omega
  have hCopp_card : Copp.card = C1.card + C2.card := by
    have hcs := card_sdiff_add_card_eq_card (filter_subset (fun γ =>
      ∃ u ∈ Bα_out, ∃ b : Bool, ∃ E : {A // A ∈ K'}, c E = γ ∧ u ∈ E.1 ∧ (if b then vj else vk) ∈ E.1) Copp)
    change C2.card + C1.card = Copp.card at hcs
    omega
  change Copp.card ≤ 4 + 6 * ((M K' c α).card - 1)
  omega

private lemma triple_swap12 {a b c : Fin 19} : ({a, b, c} : Finset (Fin 19)) = {b, a, c} := by
  ext x; simp only [mem_insert, mem_singleton]; tauto

private lemma triple_swap23 {a b c : Fin 19} : ({a, b, c} : Finset (Fin 19)) = {a, c, b} := by
  ext x; simp only [mem_insert, mem_singleton]; tauto

private lemma triple_rot1 {a b c : Fin 19} : ({a, b, c} : Finset (Fin 19)) = {b, c, a} := by
  ext x; simp only [mem_insert, mem_singleton]; tauto

private lemma triple_rot2 {a b c : Fin 19} : ({a, b, c} : Finset (Fin 19)) = {c, a, b} := by
  ext x; simp only [mem_insert, mem_singleton]; tauto

private lemma triple_rev {a b c : Fin 19} : ({a, b, c} : Finset (Fin 19)) = {c, b, a} := by
  ext x; simp only [mem_insert, mem_singleton]; tauto

private lemma pair_swap {α : Type*} [DecidableEq α] {a b : α} : ({a, b} : Finset α) = {b, a} := by
  ext x; simp only [mem_insert, mem_singleton]; tauto

private lemma singleton_card_ge_3 {K : Finset (Finset (Fin 19))} {T : Finset (Fin 19)}
    (hTK : T ∈ K) (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hreg : ∀ v : Fin 19, (K.filter fun B => v ∈ B).card = 9)
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 19, Proper K c)
    {c : {A // A ∈ K.erase T} → Fin 19} (hc : Proper (K.erase T) c)
    {vi vj vk : Fin 19} (hvij : vi ≠ vj) (hvik : vi ≠ vk) (hvjk : vj ≠ vk) (hT3 : T = {vi, vj, vk})
    {α : Fin 19} (hαA : α ∈ Aset (K.erase T) T c vi) :
    3 ≤ (M (K.erase T) c α).card := by
  have hviT : vi ∈ T := hT3 ▸ by simp
  have hU8 : (U (K.erase T) c vi).card = 8 := by
    rw [U_card_eq hc vi, deg_avoid_T_eq_8 hTK hreg hviT]
  have hcomp : (univ.filter fun γ : Fin 19 => γ ∉ U (K.erase T) c vi).card = 11 := by
    have hs : (univ.filter fun γ : Fin 19 => γ ∉ U (K.erase T) c vi) = univ \ U (K.erase T) c vi := by
      ext γ; simp
    rw [hs, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hU8]
  have hkb := kempe_bridge_bound hTK unif linear hfull hc hvij hvik hvjk hT3 hαA
  rw [hcomp] at hkb
  have hpos : 1 ≤ (M (K.erase T) c α).card := by
    have h1 := H_card_le_M_card hTK linear (c := c) α
    rw [(mem_filter.mp hαA).2, card_singleton] at h1; exact h1
  omega

set_option maxHeartbeats 1600000 in
/-- **2-Blocker Kempe-Transfer Lemma**:
If `γ` hits `T = {vi, vj, vk}` at `{vj, vk}` with `M(γ) = {Bj, Bk}` (`|M(γ)| = 2`), and `β ∉ U(vj)`
has neither a triple joining `Bj \ {vj}` to `{vi, vk}` nor a triple joining `Bj \ {vj}` to `Bk \ {vk}`,
then `β` hits BOTH vertices of `Bj \ {vj}` (via two triples disjoint from `T`), and if `β ∈ Aset vi`
then `|Aset vk| + 6 <= 3 * |M(β)|`. -/
private lemma two_blocker_kempe_transfer {K : Finset (Finset (Fin 19))} {T : Finset (Fin 19)}
    (hTK : T ∈ K) (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hreg : ∀ v : Fin 19, (K.filter fun B => v ∈ B).card = 9)
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 19, Proper K c)
    {c : {A // A ∈ K.erase T} → Fin 19} (hc : Proper (K.erase T) c)
    {vi vj vk : Fin 19} (hvij : vi ≠ vj) (hvik : vi ≠ vk) (hvjk : vj ≠ vk) (hT3 : T = {vi, vj, vk})
    {γ : Fin 19} {Bj Bk : {A // A ∈ K.erase T}}
    (hBj_ne_Bk : Bj ≠ Bk) (hcBj : c Bj = γ) (hcBk : c Bk = γ)
    (hvjBj : vj ∈ Bj.1) (hvkBk : vk ∈ Bk.1)
    (hMγ : M (K.erase T) c γ = {Bj.1, Bk.1})
    {β : Fin 19} (hβvj : β ∉ U (K.erase T) c vj)
    (hno1 : ¬ ∃ E : {A // A ∈ K.erase T}, c E = β ∧ (E.1 ∩ Bj.1.erase vj).Nonempty ∧ (vi ∈ E.1 ∨ vk ∈ E.1))
    (hno2 : ¬ ∃ E : {A // A ∈ K.erase T}, c E = β ∧ (E.1 ∩ Bj.1.erase vj).Nonempty ∧ (E.1 ∩ Bk.1.erase vk).Nonempty) :
    ((M (K.erase T) c β).filter fun E => (E ∩ Bj.1.erase vj).Nonempty).card = 2 ∧
    (β ∈ Aset (K.erase T) T c vi → (Aset (K.erase T) T c vk).card + 6 ≤ 3 * (M (K.erase T) c β).card) := by
  let K' := K.erase T
  let P := Bj.1.erase vj
  let Q := Bk.1.erase vk
  have hviT : vi ∈ T := hT3 ▸ by simp
  have hvjT : vj ∈ T := hT3 ▸ by simp
  have hvkT : vk ∈ T := hT3 ▸ by simp
  have hγU_vj : γ ∈ U K' c vj := mem_filter.mpr ⟨mem_univ _, Bj, hvjBj, hcBj⟩
  have hβneγ : β ≠ γ := fun h => hβvj (h ▸ hγU_vj)
  have hBj_notT : ∀ z ∈ T, z ∈ Bj.1 → z = vj := by
    intro z hzT hzBj; by_contra hne
    have hsub : ({vj, z} : Finset (Fin 19)) ⊆ Bj.1 ∩ T :=
      insert_subset (mem_inter.mpr ⟨hvjBj, hvjT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hzBj, hzT⟩))
    have hle := (card_le_card hsub).trans (linear Bj.1 (erase_subset _ _ Bj.2) T hTK (mem_erase.mp Bj.2).1)
    rw [card_pair (Ne.symm hne)] at hle; omega
  have hBk_notT : ∀ z ∈ T, z ∈ Bk.1 → z = vk := by
    intro z hzT hzBk; by_contra hne
    have hsub : ({vk, z} : Finset (Fin 19)) ⊆ Bk.1 ∩ T :=
      insert_subset (mem_inter.mpr ⟨hvkBk, hvkT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hzBk, hzT⟩))
    have hle := (card_le_card hsub).trans (linear Bk.1 (erase_subset _ _ Bk.2) T hTK (mem_erase.mp Bk.2).1)
    rw [card_pair (Ne.symm hne)] at hle; omega
  have hPcard : P.card = 2 := by rw [card_erase_of_mem hvjBj, unif Bj.1 (erase_subset _ _ Bj.2)]
  -- Swap γ and β on {Bj} ∪ Cβ
  let c' : {A // A ∈ K'} → Fin 19 := fun E =>
    if E = Bj then β else if c E = β ∧ (E.1 ∩ P).Nonempty then γ else c E
  have hCβ_disj_Bk : ∀ E : {A // A ∈ K'}, c E = β → (E.1 ∩ P).Nonempty → Disjoint E.1 Bk.1 := by
    intro E hcE hEP
    refine disjoint_left.mpr fun w hwE hwBk => ?_
    by_cases hwvk : w = vk
    · exact hno1 ⟨E, hcE, hEP, Or.inr (hwvk ▸ hwE)⟩
    · exact hno2 ⟨E, hcE, hEP, ⟨w, mem_inter.mpr ⟨hwE, mem_erase.mpr ⟨hwvk, hwBk⟩⟩⟩⟩
  have hc' : Proper K' c' := by
    intro E₁ E₂ hne hmeet heq
    dsimp only [c'] at heq
    by_cases h1j : E₁ = Bj <;> by_cases h2j : E₂ = Bj
    · exact hne (h1j.trans h2j.symm)
    · rw [if_pos h1j, if_neg h2j] at heq
      by_cases h2c : c E₂ = β ∧ (E₂.1 ∩ P).Nonempty
      · rw [if_pos h2c] at heq; exact hβneγ heq
      · rw [if_neg h2c] at heq
        apply h2c; refine ⟨heq.symm, ?_⟩
        obtain ⟨w, hw⟩ := hmeet
        have hwBj : w ∈ Bj.1 := h1j ▸ (mem_inter.mp hw).1
        have hw2 : w ∈ E₂.1 := (mem_inter.mp hw).2
        have hwvj : w ≠ vj := fun h => hβvj (mem_filter.mpr ⟨mem_univ _, E₂, h ▸ hw2, heq.symm⟩)
        exact ⟨w, mem_inter.mpr ⟨hw2, mem_erase.mpr ⟨hwvj, hwBj⟩⟩⟩
    · rw [if_neg h1j, if_pos h2j] at heq
      by_cases h1c : c E₁ = β ∧ (E₁.1 ∩ P).Nonempty
      · rw [if_pos h1c] at heq; exact hβneγ heq.symm
      · rw [if_neg h1c] at heq
        apply h1c; refine ⟨heq, ?_⟩
        obtain ⟨w, hw⟩ := hmeet
        have hw1 : w ∈ E₁.1 := (mem_inter.mp hw).1
        have hwBj : w ∈ Bj.1 := h2j ▸ (mem_inter.mp hw).2
        have hwvj : w ≠ vj := fun h => hβvj (mem_filter.mpr ⟨mem_univ _, E₁, h ▸ hw1, heq⟩)
        exact ⟨w, mem_inter.mpr ⟨hw1, mem_erase.mpr ⟨hwvj, hwBj⟩⟩⟩
    · rw [if_neg h1j, if_neg h2j] at heq
      by_cases h1c : c E₁ = β ∧ (E₁.1 ∩ P).Nonempty <;> by_cases h2c : c E₂ = β ∧ (E₂.1 ∩ P).Nonempty
      · exact hc E₁ E₂ hne hmeet (h1c.1.trans h2c.1.symm)
      · rw [if_pos h1c, if_neg h2c] at heq
        have h2M : E₂.1 ∈ M K' c γ := mem_filter.mpr ⟨E₂.2, E₂.2, heq.symm⟩
        rw [hMγ, mem_insert, mem_singleton] at h2M
        rcases h2M with hEq | hEq
        · exact h2j (Subtype.ext hEq)
        · exact not_disjoint_iff_nonempty_inter.mpr (hEq ▸ hmeet) (hCβ_disj_Bk E₁ h1c.1 h1c.2)
      · rw [if_neg h1c, if_pos h2c] at heq
        have h1M : E₁.1 ∈ M K' c γ := mem_filter.mpr ⟨E₁.2, E₁.2, heq⟩
        rw [hMγ, mem_insert, mem_singleton] at h1M
        rcases h1M with hEq | hEq
        · exact h1j (Subtype.ext hEq)
        · exact not_disjoint_iff_nonempty_inter.mpr
            (by rw [inter_comm]; exact hEq ▸ hmeet) (hCβ_disj_Bk E₂ h2c.1 h2c.2)
      · rw [if_neg h1c, if_neg h2c] at heq; exact hc E₁ E₂ hne hmeet heq
  -- Describe M c' γ and H c' γ
  let S_hit := (M K' c β).filter fun E => (E ∩ P).Nonempty
  have hBk_not_Shit : Bk.1 ∉ S_hit := by
    intro hmem
    have hβEq : c Bk = β := by
      obtain ⟨_, _, hcB⟩ := mem_filter.mp (mem_filter.mp hmem).1
      exact hcB
    exact hβneγ (hβEq.symm.trans hcBk)
  have hM'γ : M K' c' γ = insert Bk.1 S_hit := by
    ext E; simp only [M, S_hit, mem_filter, mem_insert]
    constructor
    · rintro ⟨hEK', _, hcE'⟩
      dsimp only [c'] at hcE'
      by_cases hEj : (⟨E, hEK'⟩ : {A // A ∈ K'}) = Bj
      · rw [if_pos hEj] at hcE'; exact (hβneγ hcE').elim
      · rw [if_neg hEj] at hcE'
        by_cases hEc : c ⟨E, hEK'⟩ = β ∧ (E ∩ P).Nonempty
        · exact Or.inr ⟨⟨hEK', hEK', hEc.1⟩, hEc.2⟩
        · rw [if_neg hEc] at hcE'
          have hEM : E ∈ M K' c γ := mem_filter.mpr ⟨hEK', hEK', hcE'⟩
          rw [hMγ, mem_insert, mem_singleton] at hEM
          rcases hEM with hEq | hEq
          · exact (hEj (Subtype.ext hEq)).elim
          · exact Or.inl hEq
    · rintro (rfl | ⟨⟨hEK', _, hcE⟩, hEP⟩)
      · refine ⟨Bk.2, Bk.2, ?_⟩
        dsimp only [c']; rw [if_neg hBj_ne_Bk.symm, if_neg (fun h => hβneγ (h.1.symm.trans hcBk))]; exact hcBk
      · refine ⟨hEK', hEK', ?_⟩
        have hEj : (⟨E, hEK'⟩ : {A // A ∈ K'}) ≠ Bj := fun h => hβneγ (hcE.symm.trans (by rw [h]; exact hcBj))
        dsimp only [c']; rw [if_neg hEj, if_pos ⟨hcE, hEP⟩]
  have hH'γ : H K' T c' γ = {vk} := by
    ext u; simp only [H, U, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨huT, E, huE, hcE'⟩
      have hEM : E.1 ∈ M K' c' γ := mem_filter.mpr ⟨E.2, E.2, hcE'⟩
      rw [hM'γ, mem_insert] at hEM
      rcases hEM with hEq | hmem
      · exact hBk_notT u huT (hEq ▸ huE)
      · obtain ⟨h1M, hEP⟩ := mem_filter.mp hmem
        obtain ⟨_, _, hcE⟩ := mem_filter.mp h1M
        rw [hT3] at huT; simp only [mem_insert, mem_singleton] at huT
        rcases huT with rfl | rfl | rfl
        · exact (hno1 ⟨E, hcE, hEP, Or.inl huE⟩).elim
        · exact (hβvj (mem_filter.mpr ⟨mem_univ _, E, huE, hcE⟩)).elim
        · exact (hno1 ⟨E, hcE, hEP, Or.inr huE⟩).elim
    · rintro rfl
      refine ⟨hvkT, Bk, hvkBk, ?_⟩
      dsimp only [c']; rw [if_neg hBj_ne_Bk.symm, if_neg (fun h => hβneγ (h.1.symm.trans hcBk))]; exact hcBk
  have hγA' : γ ∈ Aset K' T c' vk := mem_filter.mpr ⟨mem_univ _, hH'γ⟩
  have hM'γ_ge3 : 3 ≤ (M K' c' γ).card :=
    singleton_card_ge_3 hTK unif linear hreg hfull hc' hvjk.symm hvik.symm hvij.symm
      (hT3.trans triple_rev) hγA'
  have hShit_le2 : S_hit.card ≤ 2 := by
    have hex : ∀ E : {X // X ∈ S_hit}, ∃ w : {x // x ∈ P}, w.1 ∈ E.1 := fun E => by
      obtain ⟨w, hw⟩ := (mem_filter.mp E.2).2
      exact ⟨⟨w, (mem_inter.mp hw).2⟩, (mem_inter.mp hw).1⟩
    choose f hfE using hex
    have hinj : Function.Injective f := by
      intro E₁ E₂ heq; by_contra hne
      have hdisj := M_pairwiseDisjoint hc β (mem_filter.mp E₁.2).1 (mem_filter.mp E₂.2).1
        (fun e => hne (Subtype.ext e))
      exact disjoint_left.mp hdisj (hfE E₁) (heq ▸ hfE E₂)
    have hle := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_coe] at hle; rw [hPcard] at hle; exact hle
  have hShit_eq2 : S_hit.card = 2 := by
    rw [hM'γ, card_insert_of_notMem hBk_not_Shit] at hM'γ_ge3; omega
  refine ⟨hShit_eq2, ?_⟩
  intro hβAi
  -- Now prove |Aset vk| + 6 ≤ 3 * |M β| using one_move_bound on (c', β, vk)!
  have hHβ : H K' T c β = {vi} := (mem_filter.mp hβAi).2
  have hβM_ge3 : 3 ≤ (M K' c β).card :=
    singleton_card_ge_3 hTK unif linear hreg hfull hc hvij hvik hvjk hT3 hβAi
  have hBj_not_Mβ : Bj.1 ∉ M K' c β := by
    intro hmem; obtain ⟨_, _, hcB⟩ := mem_filter.mp hmem; exact hβneγ (hcB.symm.trans hcBj)
  have hM'β : M K' c' β = insert Bj.1 ((M K' c β) \ S_hit) := by
    ext E; simp only [M, S_hit, mem_filter, mem_insert, mem_sdiff]
    constructor
    · rintro ⟨hEK', _, hcE'⟩
      dsimp only [c'] at hcE'
      by_cases hEj : (⟨E, hEK'⟩ : {A // A ∈ K'}) = Bj
      · exact Or.inl (congrArg Subtype.val hEj)
      · rw [if_neg hEj] at hcE'
        by_cases hEc : c ⟨E, hEK'⟩ = β ∧ (E ∩ P).Nonempty
        · rw [if_pos hEc] at hcE'; exact (hβneγ hcE'.symm).elim
        · rw [if_neg hEc] at hcE'
          refine Or.inr ⟨⟨hEK', hEK', hcE'⟩, fun h => hEc ⟨hcE', h.2⟩⟩
    · rintro (rfl | ⟨⟨hEK', _, hcE⟩, hnot⟩)
      · refine ⟨Bj.2, Bj.2, ?_⟩; dsimp only [c']; rw [if_pos rfl]
      · refine ⟨hEK', hEK', ?_⟩
        have hEj : (⟨E, hEK'⟩ : {A // A ∈ K'}) ≠ Bj := fun h => hβneγ (hcE.symm.trans (by rw [h]; exact hcBj))
        dsimp only [c']; rw [if_neg hEj, if_neg (fun h => hnot ⟨⟨hEK', hEK', hcE⟩, h.2⟩)]; exact hcE
  have hM'β_card : (M K' c' β).card = (M K' c β).card - 1 := by
    have hnot : Bj.1 ∉ (M K' c β) \ S_hit := fun h => hBj_not_Mβ (mem_sdiff.mp h).1
    rw [hM'β, card_insert_of_notMem hnot, card_sdiff_of_subset (filter_subset _ _), hShit_eq2]
    omega
  have hH'β : H K' T c' β = {vi, vj} := by
    ext u; simp only [H, U, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨huT, E, huE, hcE'⟩
      have hEM : E.1 ∈ M K' c' β := mem_filter.mpr ⟨E.2, E.2, hcE'⟩
      rw [hM'β, mem_insert, mem_sdiff] at hEM
      rcases hEM with hEq | ⟨hEMβ, _⟩
      · exact Or.inr (hBj_notT u huT (hEq ▸ huE))
      · obtain ⟨_, _, hcE⟩ := mem_filter.mp hEMβ
        have huH : u ∈ H K' T c β := mem_filter.mpr ⟨huT, mem_filter.mpr ⟨mem_univ _, E, huE, hcE⟩⟩
        rw [hHβ, mem_singleton] at huH; exact Or.inl huH
    · rintro (hu | hu)
      · rw [hu]
        have hviH : vi ∈ H K' T c β := by rw [hHβ]; exact mem_singleton_self vi
        obtain ⟨Bβ, hviBβ, hcBβ⟩ := (mem_filter.mp (mem_filter.mp hviH).2).2
        refine ⟨hviT, Bβ, hviBβ, ?_⟩
        have hne : Bβ ≠ Bj := fun h => hβneγ (hcBβ.symm.trans (h ▸ hcBj))
        dsimp only [c']; rw [if_neg hne, if_neg (fun h => hno1 ⟨Bβ, h.1, h.2, Or.inl hviBβ⟩)]; exact hcBβ
      · rw [hu]; refine ⟨hvjT, Bj, hvjBj, ?_⟩; dsimp only [c']; rw [if_pos rfl]
  have hβ_not_U'vk : β ∉ U K' c' vk := by
    intro hmem
    have hvkH : vk ∈ H K' T c' β := mem_filter.mpr ⟨hvkT, hmem⟩
    rw [hH'β, mem_insert, mem_singleton] at hvkH
    rcases hvkH with h | h
    · exact hvik h.symm
    · exact hvjk h.symm
  have hAset_sub : insert γ (Aset K' T c vk) ⊆ Aset K' T c' vk := by
    intro δ hδ
    rw [mem_insert] at hδ
    rcases hδ with rfl | hδAk
    · exact hγA'
    · have hHδ : H K' T c δ = {vk} := (mem_filter.mp hδAk).2
      have hδneγ : δ ≠ γ := by
        intro h; rw [h] at hHδ
        have hvjH : vj ∈ H K' T c γ := mem_filter.mpr ⟨hvjT, hγU_vj⟩
        rw [hHδ, mem_singleton] at hvjH; exact hvjk hvjH
      have hδneβ : δ ≠ β := by
        intro h; rw [h] at hHδ
        have hviH : vi ∈ H K' T c β := by rw [hHβ]; exact mem_singleton_self vi
        rw [hHδ, mem_singleton] at hviH; exact hvik hviH
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      ext u; simp only [H, U, mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨huT, E, huE, hcE'⟩
        dsimp only [c'] at hcE'
        by_cases hEj : E = Bj
        · rw [if_pos hEj] at hcE'; exact (hδneβ hcE'.symm).elim
        · rw [if_neg hEj] at hcE'
          by_cases hEc : c E = β ∧ (E.1 ∩ P).Nonempty
          · rw [if_pos hEc] at hcE'; exact (hδneγ hcE'.symm).elim
          · rw [if_neg hEc] at hcE'
            have huH : u ∈ H K' T c δ := mem_filter.mpr ⟨huT, mem_filter.mpr ⟨mem_univ _, E, huE, hcE'⟩⟩
            rw [hHδ, mem_singleton] at huH; exact huH
      · intro hu; rw [hu]
        have hvkH : vk ∈ H K' T c δ := by rw [hHδ]; exact mem_singleton_self vk
        obtain ⟨E, hvkE, hcE⟩ := (mem_filter.mp (mem_filter.mp hvkH).2).2
        refine ⟨hvkT, E, hvkE, ?_⟩
        have hEj : E ≠ Bj := fun h => hδneγ (hcE.symm.trans (h ▸ hcBj))
        dsimp only [c']; rw [if_neg hEj, if_neg (fun h => hδneβ (hcE.symm.trans h.1))]; exact hcE
  have hγ_not_Ak : γ ∉ Aset K' T c vk := by
    intro hmem
    have hHγ : H K' T c γ = {vk} := (mem_filter.mp hmem).2
    have hvjH : vj ∈ H K' T c γ := mem_filter.mpr ⟨hvjT, hγU_vj⟩
    rw [hHγ, mem_singleton] at hvjH; exact hvjk hvjH
  have hAk_lt : (Aset K' T c vk).card + 1 ≤ (Aset K' T c' vk).card := by
    have hle := card_le_card hAset_sub
    rw [card_insert_of_notMem hγ_not_Ak] at hle; exact hle
  have h1m := one_move_bound hTK unif linear hfull hc' β hvkT hβ_not_U'vk
  change (Aset K' T c' vk).card + (H K' T c' β).card ≤ 3 * (M K' c' β).card at h1m
  rw [hH'β, card_pair hvij, hM'β_card] at h1m
  change (Aset K' T c vk).card + 6 ≤ 3 * (M K' c β).card
  omega

set_option maxHeartbeats 2400000 in
/-- **2-Blocker Counting Lemma**:
Under `STS(19)` (`9`-regular) with `H(γ) = {vj, vk}`, `M(γ) = {Bj, Bk}`, and `|Aset vi| = 4`,
there exists a color `α ∈ Aset vi` whose `vi`-blocker hits `Bj \ {vj}` AND whose `|M(α)|` satisfies
`|Aset vj| + 6 <= 3 * |M(α)|` (via `two_blocker_kempe_transfer` at `Bk`). -/
private lemma two_blocker_boost_exists {K : Finset (Finset (Fin 19))} {T : Finset (Fin 19)}
    (hTK : T ∈ K) (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hreg : ∀ v : Fin 19, (K.filter fun B => v ∈ B).card = 9)
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 19, Proper K c)
    {c : {A // A ∈ K.erase T} → Fin 19} (hc : Proper (K.erase T) c)
    {vi vj vk : Fin 19} (hvij : vi ≠ vj) (hvik : vi ≠ vk) (hvjk : vj ≠ vk) (hT3 : T = {vi, vj, vk})
    {γ : Fin 19} {Bj Bk : {A // A ∈ K.erase T}}
    (hBj_ne_Bk : Bj ≠ Bk) (hcBj : c Bj = γ) (hcBk : c Bk = γ)
    (hvjBj : vj ∈ Bj.1) (hvkBk : vk ∈ Bk.1)
    (hMγ : M (K.erase T) c γ = {Bj.1, Bk.1})
    (hAi4 : (Aset (K.erase T) T c vi).card = 4) :
    ∃ α ∈ Aset (K.erase T) T c vi,
      (∃ E ∈ M (K.erase T) c α, vi ∈ E ∧ (E ∩ Bj.1.erase vj).Nonempty) ∧
      (Aset (K.erase T) T c vj).card + 6 ≤ 3 * (M (K.erase T) c α).card := by
  let K' := K.erase T
  let P := Bj.1.erase vj
  let Q := Bk.1.erase vk
  have hviT : vi ∈ T := hT3 ▸ by simp
  have hvjT : vj ∈ T := hT3 ▸ by simp
  have hvkT : vk ∈ T := hT3 ▸ by simp
  have hPcard : P.card = 2 := by rw [card_erase_of_mem hvjBj, unif Bj.1 (erase_subset _ _ Bj.2)]
  have hQcard : Q.card = 2 := by rw [card_erase_of_mem hvkBk, unif Bk.1 (erase_subset _ _ Bk.2)]
  have hBj_disj_Bk : Disjoint Bj.1 Bk.1 := by
    refine disjoint_left.mpr fun w hw1 hw2 => ?_
    exact hc Bj Bk hBj_ne_Bk ⟨w, mem_inter.mpr ⟨hw1, hw2⟩⟩ (hcBj.trans hcBk.symm)
  have hPQ_disj : Disjoint P Q := hBj_disj_Bk.mono (erase_subset _ _) (erase_subset _ _)
  have hP_notT : ∀ u ∈ P, u ∉ T := by
    intro u hu huT
    have hsub : ({vj, u} : Finset (Fin 19)) ⊆ Bj.1 ∩ T :=
      insert_subset (mem_inter.mpr ⟨hvjBj, hvjT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hu).2, huT⟩))
    have hle := (card_le_card hsub).trans (linear Bj.1 (erase_subset _ _ Bj.2) T hTK (mem_erase.mp Bj.2).1)
    rw [card_pair (mem_erase.mp hu).1.symm] at hle; omega
  have hQ_notT : ∀ u ∈ Q, u ∉ T := by
    intro u hu huT
    have hsub : ({vk, u} : Finset (Fin 19)) ⊆ Bk.1 ∩ T :=
      insert_subset (mem_inter.mpr ⟨hvkBk, hvkT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hu).2, huT⟩))
    have hle := (card_le_card hsub).trans (linear Bk.1 (erase_subset _ _ Bk.2) T hTK (mem_erase.mp Bk.2).1)
    rw [card_pair (mem_erase.mp hu).1.symm] at hle; omega
  have hγ_not_Uvi : γ ∉ U K' c vi := by
    intro hmem; obtain ⟨E, hviE, hcE⟩ := (mem_filter.mp hmem).2
    have hEM : E.1 ∈ M K' c γ := mem_filter.mpr ⟨E.2, E.2, hcE⟩
    rw [hMγ, mem_insert, mem_singleton] at hEM
    rcases hEM with hEq | hEq
    · have hsub : ({vj, vi} : Finset (Fin 19)) ⊆ Bj.1 ∩ T :=
        insert_subset (mem_inter.mpr ⟨hvjBj, hvjT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hEq ▸ hviE, hviT⟩))
      have hle := (card_le_card hsub).trans (linear Bj.1 (erase_subset _ _ Bj.2) T hTK (mem_erase.mp Bj.2).1)
      rw [card_pair hvij.symm] at hle; omega
    · have hsub : ({vk, vi} : Finset (Fin 19)) ⊆ Bk.1 ∩ T :=
        insert_subset (mem_inter.mpr ⟨hvkBk, hvkT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hEq ▸ hviE, hviT⟩))
      have hle := (card_le_card hsub).trans (linear Bk.1 (erase_subset _ _ Bk.2) T hTK (mem_erase.mp Bk.2).1)
      rw [card_pair hvik.symm] at hle; omega
  -- Every α ∈ Aset vi has its unique vi-blocker hitting P ∪ Q, forming a bijection Aset vi -> P ∪ Q!
  let Si := Aset K' T c vi
  have hSi_hit : ∀ α : {x // x ∈ Si}, ∃ B : {A // A ∈ K'},
      c B = α.1 ∧ vi ∈ B.1 ∧ ∃ w ∈ P ∪ Q, w ∈ B.1 := by
    intro α
    have hHα : H K' T c α.1 = {vi} := (mem_filter.mp α.2).2
    have hviH : vi ∈ H K' T c α.1 := by rw [hHα]; exact mem_singleton_self vi
    have hαU : α.1 ∈ U K' c vi := (mem_filter.mp hviH).2
    obtain ⟨B, hviB, hcB⟩ := (mem_filter.mp hαU).2
    have hBuniq : ∀ E : {A // A ∈ K'}, c E = α.1 → (T ∩ E.1).Nonempty → E = B := by
      intro E hcE ⟨u, hu⟩
      have huH : u ∈ H K' T c α.1 := mem_filter.mpr
        ⟨(mem_inter.mp hu).1, mem_filter.mpr ⟨mem_univ _, E, (mem_inter.mp hu).2, hcE⟩⟩
      rw [hHα, mem_singleton] at huH
      by_contra hne
      exact hc E B hne ⟨vi, mem_inter.mpr ⟨huH ▸ (mem_inter.mp hu).2, hviB⟩⟩ (hcE.trans hcB.symm)
    have hnf : ¬ ∀ E : {A // A ∈ K'}, c E = γ → Disjoint B.1 E.1 := fun hfree =>
      no_one_move_of_uncolorable unif hfull hc ⟨α.1, B, hcB, ⟨vi, mem_inter.mpr ⟨hviT, hviB⟩⟩, hBuniq, γ, hfree⟩
    push Not at hnf
    obtain ⟨E, hcE, hnd⟩ := hnf
    obtain ⟨w, hwB, hwE⟩ := not_disjoint_iff.mp hnd
    have hEM : E.1 ∈ M K' c γ := mem_filter.mpr ⟨E.2, E.2, hcE⟩
    rw [hMγ, mem_insert, mem_singleton] at hEM
    have hw_notT : w ∉ T := fun hwT => by
      have hwvi : w ≠ vi := fun h => hγ_not_Uvi (mem_filter.mpr ⟨mem_univ _, E, h ▸ hwE, hcE⟩)
      have hsub : ({vi, w} : Finset (Fin 19)) ⊆ B.1 ∩ T :=
        insert_subset (mem_inter.mpr ⟨hviB, hviT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwB, hwT⟩))
      have hle := (card_le_card hsub).trans (linear B.1 (erase_subset _ _ B.2) T hTK (mem_erase.mp B.2).1)
      rw [card_pair hwvi.symm] at hle; omega
    rcases hEM with hEq | hEq
    · exact ⟨B, hcB, hviB, w, mem_union_left _ (mem_erase.mpr ⟨fun h => hw_notT (h ▸ hvjT), hEq ▸ hwE⟩), hwB⟩
    · exact ⟨B, hcB, hviB, w, mem_union_right _ (mem_erase.mpr ⟨fun h => hw_notT (h ▸ hvkT), hEq ▸ hwE⟩), hwB⟩
  choose B_of hBc hBvi w_of hwPQ hwB using hSi_hit
  have hwinj : Function.Injective (fun α : {x // x ∈ Si} => (⟨w_of α, hwPQ α⟩ : {x // x ∈ P ∪ Q})) := by
    intro α₁ α₂ heq; by_contra hne
    have hweq : w_of α₁ = w_of α₂ := congrArg Subtype.val heq
    have hBne : (B_of α₁).1 ≠ (B_of α₂).1 := fun e =>
      hne (Subtype.ext ((hBc α₁).symm.trans (by rw [Subtype.ext e]; exact hBc α₂)))
    have hwvi : w_of α₁ ≠ vi := fun h => by
      rcases mem_union.mp (hwPQ α₁) with hp | hq
      · exact hP_notT _ hp (h ▸ hviT)
      · exact hQ_notT _ hq (h ▸ hviT)
    have hsub : ({vi, w_of α₁} : Finset (Fin 19)) ⊆ (B_of α₁).1 ∩ (B_of α₂).1 :=
      insert_subset (mem_inter.mpr ⟨hBvi α₁, hBvi α₂⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwB α₁, hweq ▸ hwB α₂⟩))
    have hle := (card_le_card hsub).trans
      (linear (B_of α₁).1 (erase_subset _ _ (B_of α₁).2) (B_of α₂).1 (erase_subset _ _ (B_of α₂).2) hBne)
    rw [card_pair hwvi.symm] at hle; omega
  have hPQ_card : (P ∪ Q).card = 4 := by rw [card_union_of_disjoint hPQ_disj, hPcard, hQcard]
  have hwbij : Function.Bijective (fun α : {x // x ∈ Si} => (⟨w_of α, hwPQ α⟩ : {x // x ∈ P ∪ Q})) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hwinj, ?_⟩
    simp only [Fintype.card_coe]; rw [hAi4, hPQ_card]
  -- Every triple E ∈ K' containing vi and w ∈ P ∪ Q MUST equal B_of (α_w) with color in Si!
  have h_vi_w_uniq : ∀ (E : {A // A ∈ K'}) (w : Fin 19) (hw : w ∈ P ∪ Q),
      vi ∈ E.1 → w ∈ E.1 → ∃ α : {x // x ∈ Si}, E = B_of α ∧ w_of α = w := by
    intro E w hw hviE hwE
    obtain ⟨α, hαeq⟩ := hwbij.2 ⟨w, hw⟩
    have hwa : w_of α = w := congrArg Subtype.val hαeq
    refine ⟨α, ?_, hwa⟩
    by_contra hne
    have hwvi : w ≠ vi := fun h => by
      rcases mem_union.mp hw with hp | hq
      · exact hP_notT _ hp (h ▸ hviT)
      · exact hQ_notT _ hq (h ▸ hviT)
    have hsub : ({vi, w} : Finset (Fin 19)) ⊆ E.1 ∩ (B_of α).1 :=
      insert_subset (mem_inter.mpr ⟨hviE, hBvi α⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwE, hwa ▸ hwB α⟩))
    have hle := (card_le_card hsub).trans
      (linear E.1 (erase_subset _ _ E.2) (B_of α).1 (erase_subset _ _ (B_of α).2) (fun e => hne (Subtype.ext e)))
    rw [card_pair hwvi.symm] at hle; omega
  -- Split Si into Si_j (w ∈ P, size 2) and Si_k (w ∈ Q, size 2)
  let Si_j := Si.filter fun α => ∃ E ∈ M K' c α, vi ∈ E ∧ (E ∩ P).Nonempty
  let Si_k := Si.filter fun α => ∃ E ∈ M K' c α, vi ∈ E ∧ (E ∩ Q).Nonempty
  have hSij_iff : ∀ α : {x // x ∈ Si}, α.1 ∈ Si_j ↔ w_of α ∈ P := by
    intro α; constructor
    · intro hmem
      obtain ⟨E, hEM, hviE, u, hu⟩ := (mem_filter.mp hmem).2
      obtain ⟨hEK', _, hcE⟩ := mem_filter.mp hEM
      obtain ⟨α', hEeq, hw'⟩ := h_vi_w_uniq ⟨E, hEK'⟩ u (mem_union_left _ (mem_inter.mp hu).2) hviE (mem_inter.mp hu).1
      have hαeq : α' = α := by
        have hce : α'.1 = α.1 := (hBc α').symm.trans (hEeq ▸ hcE)
        exact Subtype.ext hce
      rw [← hαeq, hw']; exact (mem_inter.mp hu).2
    · intro hwP
      exact mem_filter.mpr ⟨α.2, (B_of α).1, mem_filter.mpr ⟨(B_of α).2, (B_of α).2, hBc α⟩,
        hBvi α, w_of α, mem_inter.mpr ⟨hwB α, hwP⟩⟩
  have hSik_iff : ∀ α : {x // x ∈ Si}, α.1 ∈ Si_k ↔ w_of α ∈ Q := by
    intro α; constructor
    · intro hmem
      obtain ⟨E, hEM, hviE, u, hu⟩ := (mem_filter.mp hmem).2
      obtain ⟨hEK', _, hcE⟩ := mem_filter.mp hEM
      obtain ⟨α', hEeq, hw'⟩ := h_vi_w_uniq ⟨E, hEK'⟩ u (mem_union_right _ (mem_inter.mp hu).2) hviE (mem_inter.mp hu).1
      have hαeq : α' = α := Subtype.ext ((hBc α').symm.trans (hEeq ▸ hcE))
      rw [← hαeq, hw']; exact (mem_inter.mp hu).2
    · intro hwQ
      exact mem_filter.mpr ⟨α.2, (B_of α).1, mem_filter.mpr ⟨(B_of α).2, (B_of α).2, hBc α⟩,
        hBvi α, w_of α, mem_inter.mpr ⟨hwB α, hwQ⟩⟩
  have hSij_disj_Sik : Disjoint Si_j Si_k := by
    refine disjoint_left.mpr fun α h1 h2 => ?_
    have hαSi : α ∈ Si := (mem_filter.mp h1).1
    exact disjoint_left.mp hPQ_disj ((hSij_iff ⟨α, hαSi⟩).mp h1) ((hSik_iff ⟨α, hαSi⟩).mp h2)
  have hSij_card : Si_j.card = 2 := by
    refine (card_bij (fun α h => w_of ⟨α, (mem_filter.mp h).1⟩)
      (fun α h => (hSij_iff ⟨α, (mem_filter.mp h).1⟩).mp h)
      (fun α₁ h1 α₂ h2 heq => congrArg Subtype.val (hwinj (Subtype.ext heq)))
      (fun w hw => ?_)).trans hPcard
    obtain ⟨α, hαeq⟩ := hwbij.2 ⟨w, mem_union_left _ hw⟩
    have hwa : w_of α = w := congrArg Subtype.val hαeq
    exact ⟨α.1, (hSij_iff α).mpr (hwa ▸ hw), hwa⟩
  have hSik_card : Si_k.card = 2 := by
    refine (card_bij (fun α h => w_of ⟨α, (mem_filter.mp h).1⟩)
      (fun α h => (hSik_iff ⟨α, (mem_filter.mp h).1⟩).mp h)
      (fun α₁ h1 α₂ h2 heq => congrArg Subtype.val (hwinj (Subtype.ext heq)))
      (fun w hw => ?_)).trans hQcard
    obtain ⟨α, hαeq⟩ := hwbij.2 ⟨w, mem_union_right _ hw⟩
    have hwa : w_of α = w := congrArg Subtype.val hαeq
    exact ⟨α.1, (hSik_iff α).mpr (hwa ▸ hw), hwa⟩
  -- Bridge triples Br = {E ∈ K' | (E ∩ P).Nonempty ∧ (E ∩ Q).Nonempty}: |Br| ≤ 4, disjoint from T!
  let Br := K'.filter fun E => (E ∩ P).Nonempty ∧ (E ∩ Q).Nonempty
  have hBr_le4 : Br.card ≤ 4 := by
    have hex : ∀ E : {X // X ∈ Br}, ∃ pq : {x // x ∈ P} × {x // x ∈ Q}, pq.1.1 ∈ E.1 ∧ pq.2.1 ∈ E.1 := fun E => by
      obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := (mem_filter.mp E.2).2
      exact ⟨(⟨p, (mem_inter.mp hp).2⟩, ⟨q, (mem_inter.mp hq).2⟩), (mem_inter.mp hp).1, (mem_inter.mp hq).1⟩
    choose g hg1 hg2 using hex
    have hinj : Function.Injective g := by
      intro E₁ E₂ heq; by_contra hne
      have hpq : (g E₁).1.1 ≠ (g E₁).2.1 := fun h => disjoint_left.mp hPQ_disj (g E₁).1.2 (h ▸ (g E₁).2.2)
      have h12 : (g E₁).1.1 ∈ E₂.1 := by rw [heq]; exact hg1 E₂
      have h22 : (g E₁).2.1 ∈ E₂.1 := by rw [heq]; exact hg2 E₂
      have hsub : ({(g E₁).1.1, (g E₁).2.1} : Finset (Fin 19)) ⊆ E₁.1 ∩ E₂.1 :=
        insert_subset (mem_inter.mpr ⟨hg1 E₁, h12⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hg2 E₁, h22⟩))
      have hle := (card_le_card hsub).trans
        (linear E₁.1 (erase_subset _ _ (mem_filter.mp E₁.2).1)
                E₂.1 (erase_subset _ _ (mem_filter.mp E₂.2).1) (fun e => hne (Subtype.ext e)))
      rw [card_pair hpq] at hle; omega
    have hle := Fintype.card_le_of_injective g hinj
    simp only [Fintype.card_prod, Fintype.card_coe] at hle; rw [hPcard, hQcard] at hle; exact hle
  have hBr_disj_T : ∀ E ∈ Br, Disjoint E T := by
    intro E hE
    obtain ⟨hEK', ⟨p, hp⟩, ⟨q, hq⟩⟩ := mem_filter.mp hE
    have hpE : p ∈ E := (mem_inter.mp hp).1
    have hpP : p ∈ P := (mem_inter.mp hp).2
    have hqE : q ∈ E := (mem_inter.mp hq).1
    have hqQ : q ∈ Q := (mem_inter.mp hq).2
    refine disjoint_left.mpr fun z hzE hzT => ?_
    rw [hT3] at hzT; simp only [mem_insert, mem_singleton] at hzT
    rcases hzT with hz | hz | hz
    · rw [hz] at hzE
      obtain ⟨α1, hE1, hw1⟩ := h_vi_w_uniq ⟨E, hEK'⟩ p (mem_union_left _ hpP) hzE hpE
      obtain ⟨α2, hE2, hw2⟩ := h_vi_w_uniq ⟨E, hEK'⟩ q (mem_union_right _ hqQ) hzE hqE
      have hαeq : α1 = α2 := Subtype.ext ((hBc α1).symm.trans (by rw [← hE1, hE2]; exact hBc α2))
      exact disjoint_left.mp hPQ_disj (hw1 ▸ hpP) (hαeq ▸ hw2 ▸ hqQ)
    · rw [hz] at hzE
      have hEne : E ≠ Bj.1 := fun h => disjoint_left.mp hBj_disj_Bk (h ▸ hqE) (mem_erase.mp hqQ).2
      have hsub : ({vj, p} : Finset (Fin 19)) ⊆ E ∩ Bj.1 :=
        insert_subset (mem_inter.mpr ⟨hzE, hvjBj⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hpE, (mem_erase.mp hpP).2⟩))
      have hle := (card_le_card hsub).trans (linear E (erase_subset _ _ hEK') Bj.1 (erase_subset _ _ Bj.2) hEne)
      rw [card_pair (mem_erase.mp hpP).1.symm] at hle; omega
    · rw [hz] at hzE
      have hEne : E ≠ Bk.1 := fun h => disjoint_left.mp hBj_disj_Bk (mem_erase.mp hpP).2 (h ▸ hpE)
      have hsub : ({vk, q} : Finset (Fin 19)) ⊆ E ∩ Bk.1 :=
        insert_subset (mem_inter.mpr ⟨hzE, hvkBk⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hqE, (mem_erase.mp hqQ).2⟩))
      have hle := (card_le_card hsub).trans (linear E (erase_subset _ _ hEK') Bk.1 (erase_subset _ _ Bk.2) hEne)
      rw [card_pair (mem_erase.mp hqQ).1.symm] at hle; omega
  -- Suppose for contradiction NO α ∈ Si_j satisfies (Aset vj).card + 6 ≤ 3 * (M α).card!
  by_contra hno_boost
  push Not at hno_boost
  -- Then EVERY α ∈ Si_j MUST have a triple in Br!
  have hSij_in_Br : ∀ α ∈ Si_j, (M K' c α ∩ Br).Nonempty := by
    intro α hα
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hαSi : α ∈ Si := (mem_filter.mp hα).1
    have hHα : H K' T c α = {vi} := (mem_filter.mp hαSi).2
    have hα_not_Uvk : α ∉ U K' c vk := fun h => by
      have hk : vk ∈ H K' T c α := mem_filter.mpr ⟨hvkT, h⟩
      rw [hHα, mem_singleton] at hk; exact hvik hk.symm
    have hno1 : ¬ ∃ E : {A // A ∈ K'}, c E = α ∧ (E.1 ∩ Q).Nonempty ∧ (vi ∈ E.1 ∨ vj ∈ E.1) := by
      rintro ⟨E, hcE, hEQ, hvi | hvj⟩
      · have hαSik : α ∈ Si_k := mem_filter.mpr ⟨hαSi, E.1, mem_filter.mpr ⟨E.2, E.2, hcE⟩, hvi, hEQ⟩
        exact disjoint_left.mp hSij_disj_Sik hα hαSik
      · have hj : vj ∈ H K' T c α := mem_filter.mpr ⟨hvjT, mem_filter.mpr ⟨mem_univ _, E, hvj, hcE⟩⟩
        rw [hHα, mem_singleton] at hj; exact hvij hj.symm
    have hno2 : ¬ ∃ E : {A // A ∈ K'}, c E = α ∧ (E.1 ∩ Q).Nonempty ∧ (E.1 ∩ P).Nonempty := by
      rintro ⟨E, hcE, hEQ, hEP⟩
      have hmem : E.1 ∈ M K' c α ∩ Br := mem_inter.mpr ⟨mem_filter.mpr ⟨E.2, E.2, hcE⟩, mem_filter.mpr ⟨E.2, hEP, hEQ⟩⟩
      rw [hemp] at hmem; exact notMem_empty _ hmem
    have htr := (two_blocker_kempe_transfer hTK unif linear hreg hfull hc hvik hvij hvjk.symm
      (hT3.trans triple_swap23) hBj_ne_Bk.symm hcBk hcBj hvkBk hvjBj
      (hMγ.trans pair_swap) hα_not_Uvk hno1 hno2).2 hαSi
    have hlt := hno_boost α hαSi (mem_filter.mp hα).2
    omega
  -- Now count triples in Tj = (K'.erase Bj.1).filter (fun E => (E ∩ P).Nonempty)!
  let Tj := (K'.erase Bj.1).filter fun E => (E ∩ P).Nonempty
  have hTj_le16 : Tj.card ≤ 16 := by
    have hsub : Tj ⊆ P.biUnion (fun p => (K'.erase Bj.1).filter fun E => p ∈ E) := by
      intro E hE
      obtain ⟨hE1, p, hp⟩ := mem_filter.mp hE
      exact mem_biUnion.mpr ⟨p, (mem_inter.mp hp).2, mem_filter.mpr ⟨hE1, (mem_inter.mp hp).1⟩⟩
    have h1 := (card_le_card hsub).trans card_biUnion_le
    have h2 : ∑ p ∈ P, ((K'.erase Bj.1).filter fun E => p ∈ E).card ≤ ∑ _p ∈ P, 8 := by
      refine sum_le_sum fun p hp => ?_
      have hpK : ((K'.erase Bj.1).filter fun E => p ∈ E) ⊆ (K.filter fun E => p ∈ E).erase Bj.1 := by
        intro E hE
        obtain ⟨hE1, hpE⟩ := mem_filter.mp hE
        exact mem_erase.mpr ⟨(mem_erase.mp hE1).1, mem_filter.mpr ⟨erase_subset _ _ (mem_erase.mp hE1).2, hpE⟩⟩
      have hle := card_le_card hpK
      rw [card_erase_of_mem (mem_filter.mpr ⟨erase_subset _ _ Bj.2, (mem_erase.mp hp).2⟩), hreg p] at hle
      exact hle
    have h3 : ∑ _p ∈ P, 8 = 16 := by rw [sum_const, smul_eq_mul, hPcard]
    omega
  -- Partition color contributions to Tj over Copp_j = univ.filter (· ∉ U K' c vj) (size 11)!
  let Coppj := univ.filter fun β : Fin 19 => β ∉ U K' c vj
  have hCoppj_card : Coppj.card = 11 := by
    have hs : Coppj = univ \ U K' c vj := by ext β; simp [Coppj]
    rw [hs, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      U_card_eq hc vj, deg_avoid_T_eq_8 hTK hreg hvjT]
  have hSi_sub_Coppj : Si ⊆ Coppj := by
    intro α hα; refine mem_filter.mpr ⟨mem_univ _, fun hmem => ?_⟩
    have hj : vj ∈ H K' T c α := mem_filter.mpr ⟨hvjT, hmem⟩
    rw [(mem_filter.mp hα).2, mem_singleton] at hj; exact hvij hj.symm
  let Rest := Coppj \ Si
  have hRest_card : Rest.card = 7 := by
    rw [card_sdiff_of_subset hSi_sub_Coppj, hCoppj_card, hAi4]
  -- Define T_col β = (M K' c β) ∩ Tj; note disjoint across distinct β!
  let Tcol : Fin 19 → Finset (Finset (Fin 19)) := fun β => (M K' c β) ∩ Tj
  have hTcol_pw : (Coppj : Set (Fin 19)).PairwiseDisjoint Tcol := by
    intro β₁ _ β₂ _ hne
    refine disjoint_left.mpr fun E h1 h2 => ?_
    obtain ⟨_, _, hc1⟩ := mem_filter.mp (mem_inter.mp h1).1
    obtain ⟨_, _, hc2⟩ := mem_filter.mp (mem_inter.mp h2).1
    exact hne (hc1.symm.trans hc2)
  have hTcol_sub : Coppj.biUnion Tcol ⊆ Tj := by
    intro E hE; obtain ⟨_, _, h2⟩ := mem_biUnion.mp hE; exact (mem_inter.mp h2).2
  have hsum_le16 : ∑ β ∈ Coppj, (Tcol β).card ≤ 16 := by
    have hle := card_le_card hTcol_sub
    rw [card_biUnion hTcol_pw] at hle; omega
  have hBr_sub_Tj : Br ⊆ Tj := by
    intro E hE
    obtain ⟨hEK', hEP, hEQ⟩ := mem_filter.mp hE
    have hEne : E ≠ Bj.1 := by
      intro h; obtain ⟨q, hq⟩ := hEQ
      exact disjoint_left.mp hBj_disj_Bk (h ▸ (mem_inter.mp hq).1) (mem_erase.mp (mem_inter.mp hq).2).2
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨hEne, hEK'⟩, hEP⟩
  have hM_Tj_eq : ∀ β ∈ Coppj, Tcol β = (M K' c β).filter fun E => (E ∩ P).Nonempty := by
    intro β hβ
    have hβne : β ≠ γ := fun h => (mem_filter.mp hβ).2 (h ▸ mem_filter.mpr ⟨mem_univ _, Bj, hvjBj, hcBj⟩)
    ext E; simp only [Tcol, Tj, mem_inter, mem_filter, mem_erase]
    constructor
    · rintro ⟨h1, ⟨_, _⟩, hEP⟩; exact ⟨h1, hEP⟩
    · rintro ⟨h1, hEP⟩
      obtain ⟨hEK', _, hcE⟩ := mem_filter.mp h1
      have hEne : E ≠ Bj.1 := fun h => hβne (hcE.symm.trans (by subst h; exact hcBj))
      exact ⟨h1, ⟨hEne, hEK'⟩, hEP⟩
  -- Lower bound Tcol on Si_j: each α ∈ Si_j has B_α ∈ Tcol α \ Br PLUS M α ∩ Br ⊆ Tcol α!
  have hSij_lb : ∀ α ∈ Si_j, 1 + (M K' c α ∩ Br).card ≤ (Tcol α).card := by
    intro α hα
    obtain ⟨B, hBM, hviB, hBP⟩ := (mem_filter.mp hα).2
    have hB_not_Br : B ∉ M K' c α ∩ Br := fun h =>
      disjoint_left.mp (hBr_disj_T B (mem_inter.mp h).2) hviB hviT
    have hsub : insert B (M K' c α ∩ Br) ⊆ Tcol α := by
      intro E hE; rw [mem_insert] at hE
      rcases hE with rfl | hmem
      · rw [hM_Tj_eq α (hSi_sub_Coppj (mem_filter.mp hα).1)]; exact mem_filter.mpr ⟨hBM, hBP⟩
      · exact mem_inter.mpr ⟨(mem_inter.mp hmem).1, hBr_sub_Tj (mem_inter.mp hmem).2⟩
    have hle := card_le_card hsub
    rw [card_insert_of_notMem hB_not_Br] at hle; omega
  -- Split Si_k into those with M α ∩ Br nonempty (Sik_br) and empty (Sik_no)
  let Sik_br := Si_k.filter fun α => (M K' c α ∩ Br).Nonempty
  let Sik_no := Si_k \ Sik_br
  have hSik_br_lb : ∀ α ∈ Sik_br, (M K' c α ∩ Br).card ≤ (Tcol α).card := fun α _ =>
    card_le_card (fun E hE => mem_inter.mpr ⟨(mem_inter.mp hE).1, hBr_sub_Tj (mem_inter.mp hE).2⟩)
  have hSik_no_lb : ∀ α ∈ Sik_no, 2 ≤ (Tcol α).card := by
    intro α hα
    have hαSik : α ∈ Si_k := (mem_sdiff.mp hα).1
    have hαSi : α ∈ Si := (mem_filter.mp hαSik).1
    have hHα : H K' T c α = {vi} := (mem_filter.mp hαSi).2
    have hα_not_Uvj : α ∉ U K' c vj := (mem_filter.mp (hSi_sub_Coppj hαSi)).2
    have hno1 : ¬ ∃ E : {A // A ∈ K'}, c E = α ∧ (E.1 ∩ P).Nonempty ∧ (vi ∈ E.1 ∨ vk ∈ E.1) := by
      rintro ⟨E, hcE, hEP, hvi | hvk⟩
      · have hαSij : α ∈ Si_j := mem_filter.mpr ⟨hαSi, E.1, mem_filter.mpr ⟨E.2, E.2, hcE⟩, hvi, hEP⟩
        exact disjoint_left.mp hSij_disj_Sik hαSij hαSik
      · have hk : vk ∈ H K' T c α := mem_filter.mpr ⟨hvkT, mem_filter.mpr ⟨mem_univ _, E, hvk, hcE⟩⟩
        rw [hHα, mem_singleton] at hk; exact hvik hk.symm
    have hno2 : ¬ ∃ E : {A // A ∈ K'}, c E = α ∧ (E.1 ∩ P).Nonempty ∧ (E.1 ∩ Q).Nonempty := by
      rintro ⟨E, hcE, hEP, hEQ⟩
      exact (mem_sdiff.mp hα).2 (mem_filter.mpr ⟨hαSik, E.1, mem_inter.mpr
        ⟨mem_filter.mpr ⟨E.2, E.2, hcE⟩, mem_filter.mpr ⟨E.2, hEP, hEQ⟩⟩⟩)
    have htr := (two_blocker_kempe_transfer hTK unif linear hreg hfull hc hvij hvik hvjk hT3
      hBj_ne_Bk hcBj hcBk hvjBj hvkBk hMγ hα_not_Uvj hno1 hno2).1
    rw [hM_Tj_eq α (hSi_sub_Coppj hαSi), htr]
  -- Split Rest (size 7) into A1 (hits vk at P, <= 2), A2 (not in A1, hits Br), A3 (rest -> Tcol >= 2!)
  let A1 := Rest.filter fun β => ∃ E : {A // A ∈ K'}, c E = β ∧ (E.1 ∩ P).Nonempty ∧ vk ∈ E.1
  let A2 := (Rest \ A1).filter fun β => (M K' c β ∩ Br).Nonempty
  let A3 := (Rest \ A1) \ A2
  have hA1_le2 : A1.card ≤ 2 := by
    have hex : ∀ β : {x // x ∈ A1}, ∃ p : {x // x ∈ P}, ∃ E : {A // A ∈ K'}, c E = β.1 ∧ p.1 ∈ E.1 ∧ vk ∈ E.1 := by
      intro β; obtain ⟨E, hcE, ⟨p, hp⟩, hvkE⟩ := (mem_filter.mp β.2).2
      exact ⟨⟨p, (mem_inter.mp hp).2⟩, E, hcE, (mem_inter.mp hp).1, hvkE⟩
    choose f Ef hEc hEp hEvk using hex
    have hinj : Function.Injective f := by
      intro β₁ β₂ heq; by_contra hne
      have hEne : (Ef β₁).1 ≠ (Ef β₂).1 := fun e =>
        hne (Subtype.ext ((hEc β₁).symm.trans (by rw [Subtype.ext e]; exact hEc β₂)))
      have hpvk : (f β₁).1 ≠ vk := fun h => hP_notT _ (f β₁).2 (h ▸ hvkT)
      have hp2 : (f β₁).1 ∈ (Ef β₂).1 := by rw [heq]; exact hEp β₂
      have hsub : ({(f β₁).1, vk} : Finset (Fin 19)) ⊆ (Ef β₁).1 ∩ (Ef β₂).1 :=
        insert_subset (mem_inter.mpr ⟨hEp β₁, hp2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hEvk β₁, hEvk β₂⟩))
      have hle := (card_le_card hsub).trans
        (linear (Ef β₁).1 (erase_subset _ _ (Ef β₁).2) (Ef β₂).1 (erase_subset _ _ (Ef β₂).2) hEne)
      rw [card_pair hpvk] at hle; omega
    have hle := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_coe] at hle; rw [hPcard] at hle; exact hle
  have hA1_lb : ∀ β ∈ A1, 1 ≤ (Tcol β).card := by
    intro β hβ
    obtain ⟨E, hcE, hEP, _⟩ := (mem_filter.mp hβ).2
    rw [hM_Tj_eq β (mem_sdiff.mp (mem_filter.mp hβ).1).1]
    exact card_pos.mpr ⟨E.1, mem_filter.mpr ⟨mem_filter.mpr ⟨E.2, E.2, hcE⟩, hEP⟩⟩
  have hA2_lb : ∀ β ∈ A2, 1 ≤ (Tcol β).card := by
    intro β hβ
    obtain ⟨E, hE⟩ := (mem_filter.mp hβ).2
    exact card_pos.mpr ⟨E, mem_inter.mpr ⟨(mem_inter.mp hE).1, hBr_sub_Tj (mem_inter.mp hE).2⟩⟩
  have hA3_lb : ∀ β ∈ A3, 2 ≤ (Tcol β).card := by
    intro β hβ
    have hβR : β ∈ Rest := (mem_sdiff.mp (mem_sdiff.mp hβ).1).1
    have hβCopp : β ∈ Coppj := (mem_sdiff.mp hβR).1
    have hβ_not_Si : β ∉ Si := (mem_sdiff.mp hβR).2
    have hβ_not_Uvj : β ∉ U K' c vj := (mem_filter.mp hβCopp).2
    have hno1 : ¬ ∃ E : {A // A ∈ K'}, c E = β ∧ (E.1 ∩ P).Nonempty ∧ (vi ∈ E.1 ∨ vk ∈ E.1) := by
      rintro ⟨E, hcE, ⟨p, hp⟩, hvi | hvk⟩
      · obtain ⟨α, hEeq, _⟩ := h_vi_w_uniq E p (mem_union_left _ (mem_inter.mp hp).2) hvi (mem_inter.mp hp).1
        exact hβ_not_Si ((hcE.symm.trans (hEeq ▸ hBc α)) ▸ α.2)
      · exact (mem_sdiff.mp (mem_sdiff.mp hβ).1).2 (mem_filter.mpr ⟨hβR, E, hcE, ⟨p, hp⟩, hvk⟩)
    have hno2 : ¬ ∃ E : {A // A ∈ K'}, c E = β ∧ (E.1 ∩ P).Nonempty ∧ (E.1 ∩ Q).Nonempty := by
      rintro ⟨E, hcE, hEP, hEQ⟩
      exact (mem_sdiff.mp hβ).2 (mem_filter.mpr ⟨(mem_sdiff.mp hβ).1, E.1, mem_inter.mpr
        ⟨mem_filter.mpr ⟨E.2, E.2, hcE⟩, mem_filter.mpr ⟨E.2, hEP, hEQ⟩⟩⟩)
    have htr := (two_blocker_kempe_transfer hTK unif linear hreg hfull hc hvij hvik hvjk hT3
      hBj_ne_Bk hcBj hcBk hvjBj hvkBk hMγ hβ_not_Uvj hno1 hno2).1
    rw [hM_Tj_eq β hβCopp, htr]
  -- Count Br usage by Si and A2: (∑ α ∈ Si, |M α ∩ Br|) + A2.card ≤ |Br| ≤ 4!
  let br_col : Fin 19 → Finset (Finset (Fin 19)) := fun β => M K' c β ∩ Br
  have hbr_pw : ((Si ∪ A2 : Finset (Fin 19)) : Set (Fin 19)).PairwiseDisjoint br_col := by
    intro β₁ _ β₂ _ hne
    refine disjoint_left.mpr fun E h1 h2 => ?_
    obtain ⟨_, _, hc1⟩ := mem_filter.mp (mem_inter.mp h1).1
    obtain ⟨_, _, hc2⟩ := mem_filter.mp (mem_inter.mp h2).1
    exact hne (hc1.symm.trans hc2)
  have hbr_sub : (Si ∪ A2).biUnion br_col ⊆ Br := by
    intro E hE; obtain ⟨_, _, h2⟩ := mem_biUnion.mp hE; exact (mem_inter.mp h2).2
  have hSi_disj_A2 : Disjoint Si A2 := by
    refine disjoint_left.mpr fun β h1 h2 =>
      (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp h2).1).1).2 h1
  have hbr_sum_le4 : (∑ α ∈ Si_j, (M K' c α ∩ Br).card) + (∑ α ∈ Sik_br, (M K' c α ∩ Br).card) + A2.card ≤ 4 := by
    have h1 := (card_le_card hbr_sub).trans hBr_le4
    rw [card_biUnion hbr_pw, sum_union hSi_disj_A2] at h1
    have hA2_br : A2.card ≤ ∑ β ∈ A2, (br_col β).card := by
      calc A2.card = ∑ _β ∈ A2, 1 := by simp
        _ ≤ ∑ β ∈ A2, (br_col β).card := sum_le_sum fun β hβ => card_pos.mpr (mem_filter.mp hβ).2
    have hSi_eq : Si = Si_j ∪ Si_k := by
      ext α; constructor
      · intro hα
        rcases mem_union.mp (hwPQ ⟨α, hα⟩) with hp | hq
        · exact mem_union_left _ ((hSij_iff ⟨α, hα⟩).mpr hp)
        · exact mem_union_right _ ((hSik_iff ⟨α, hα⟩).mpr hq)
      · intro hα; rcases mem_union.mp hα with h | h
        · exact (mem_filter.mp h).1
        · exact (mem_filter.mp h).1
    have hSik_sub : Sik_br ⊆ Si_k := filter_subset _ _
    have hSik_le : ∑ α ∈ Sik_br, (br_col α).card ≤ ∑ α ∈ Si_k, (br_col α).card :=
      sum_le_sum_of_subset hSik_sub
    rw [hSi_eq, sum_union hSij_disj_Sik] at h1
    dsimp only [br_col] at h1 hA2_br hSik_le
    omega
  -- Sum lower bounds on Tcol over Coppj = Si_j ∪ Sik_br ∪ Sik_no ∪ A1 ∪ A2 ∪ A3!
  have hbi_ge : 2 + Sik_br.card ≤ (∑ α ∈ Si_j, (M K' c α ∩ Br).card) + (∑ α ∈ Sik_br, (M K' c α ∩ Br).card) := by
    have h1 : 2 ≤ ∑ α ∈ Si_j, (M K' c α ∩ Br).card := by
      calc 2 = ∑ _α ∈ Si_j, 1 := by simp [hSij_card]
        _ ≤ ∑ α ∈ Si_j, (M K' c α ∩ Br).card := sum_le_sum fun α hα => card_pos.mpr (hSij_in_Br α hα)
    have h2 : Sik_br.card ≤ ∑ α ∈ Sik_br, (M K' c α ∩ Br).card := by
      calc Sik_br.card = ∑ _α ∈ Sik_br, 1 := by simp
        _ ≤ ∑ α ∈ Sik_br, (M K' c α ∩ Br).card := sum_le_sum fun α hα => card_pos.mpr (mem_filter.mp hα).2
    omega
  have hSi_eq : Si = Si_j ∪ Si_k := by
    ext α; constructor
    · intro hα
      rcases mem_union.mp (hwPQ ⟨α, hα⟩) with hp | hq
      · exact mem_union_left _ ((hSij_iff ⟨α, hα⟩).mpr hp)
      · exact mem_union_right _ ((hSik_iff ⟨α, hα⟩).mpr hq)
    · intro hα; rcases mem_union.mp hα with h | h
      · exact (mem_filter.mp h).1
      · exact (mem_filter.mp h).1
  have hCoppj_eq : Coppj = Si ∪ Rest := (union_sdiff_of_subset hSi_sub_Coppj).symm
  have hRest_eq : Rest = A1 ∪ (Rest \ A1) := (union_sdiff_of_subset (filter_subset _ _)).symm
  have hRA1_eq : Rest \ A1 = A2 ∪ A3 := (union_sdiff_of_subset (filter_subset _ _)).symm
  have hSik_eq : Si_k = Sik_br ∪ Sik_no := (union_sdiff_of_subset (filter_subset _ _)).symm
  have hsum_Coppj : ∑ β ∈ Coppj, (Tcol β).card =
      (∑ α ∈ Si_j, (Tcol α).card) + (∑ α ∈ Sik_br, (Tcol α).card) + (∑ α ∈ Sik_no, (Tcol α).card) +
      (∑ β ∈ A1, (Tcol β).card) + (∑ β ∈ A2, (Tcol β).card) + (∑ β ∈ A3, (Tcol β).card) := by
    rw [hCoppj_eq, sum_union disjoint_sdiff_self_right, hSi_eq, sum_union hSij_disj_Sik,
        hSik_eq, sum_union disjoint_sdiff_self_right, hRest_eq, sum_union disjoint_sdiff_self_right,
        hRA1_eq, sum_union disjoint_sdiff_self_right]
    ring
  have hs1 : 2 + ∑ α ∈ Si_j, (M K' c α ∩ Br).card ≤ ∑ α ∈ Si_j, (Tcol α).card := by
    have := sum_le_sum hSij_lb
    rw [sum_add_distrib, sum_const, smul_eq_mul, hSij_card] at this; omega
  have hs2 : ∑ α ∈ Sik_br, (M K' c α ∩ Br).card ≤ ∑ α ∈ Sik_br, (Tcol α).card := sum_le_sum hSik_br_lb
  have hs3 : 2 * Sik_no.card ≤ ∑ α ∈ Sik_no, (Tcol α).card := by
    calc 2 * Sik_no.card = ∑ _α ∈ Sik_no, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ α ∈ Sik_no, (Tcol α).card := sum_le_sum hSik_no_lb
  have hs4 : A1.card ≤ ∑ β ∈ A1, (Tcol β).card := by
    calc A1.card = ∑ _β ∈ A1, 1 := by simp
      _ ≤ ∑ β ∈ A1, (Tcol β).card := sum_le_sum hA1_lb
  have hs5 : A2.card ≤ ∑ β ∈ A2, (Tcol β).card := by
    calc A2.card = ∑ _β ∈ A2, 1 := by simp
      _ ≤ ∑ β ∈ A2, (Tcol β).card := sum_le_sum hA2_lb
  have hs6 : 2 * A3.card ≤ ∑ β ∈ A3, (Tcol β).card := by
    calc 2 * A3.card = ∑ _β ∈ A3, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ β ∈ A3, (Tcol β).card := sum_le_sum hA3_lb
  have hSik_sum : Sik_br.card + Sik_no.card = 2 := by
    rw [← card_union_of_disjoint disjoint_sdiff_self_right, ← hSik_eq, hSik_card]
  have hRest_sum : A1.card + A2.card + A3.card = 7 := by
    have h1 : (Rest \ A1).card = A2.card + A3.card := by
      rw [← card_union_of_disjoint disjoint_sdiff_self_right, ← hRA1_eq]
    have h2 : Rest.card = A1.card + (Rest \ A1).card := by
      rw [← card_union_of_disjoint disjoint_sdiff_self_right, ← hRest_eq]
    omega
  omega

end E19STS19

open Finset
open scoped Classical

set_option maxHeartbeats 2400000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro K unif linear h57 hreg
  have hKne : K.Nonempty := card_pos.mp (by omega)
  obtain ⟨T, hTK⟩ := hKne
  -- Color K' = K.erase T (56 triples) via E19KempeBridge.kempe_bridge_star + noObsKB_19!
  let K' := K.erase T
  have hK'card : K'.card = 56 := by rw [card_erase_of_mem hTK, h57]
  have hcol' : ∃ c : {A // A ∈ K'} → Fin 19, E19STS19.Proper K' c := by
    have hno_obs : ¬ ∃ a0 a1 a2 x01 x02 x12 c3 m : ℕ,
        a0 ≤ a1 ∧ a1 ≤ a2 ∧ a0 + a1 + a2 + x01 + x02 + x12 + c3 = 19 ∧
        a0 + x01 + x02 + c3 ≤ (19 - 3) / 2 ∧
        a1 + x01 + x12 + c3 ≤ (19 - 3) / 2 ∧
        a2 + x02 + x12 + c3 ≤ (19 - 3) / 2 ∧
        1 ≤ m ∧ m ≤ (19 - 1) / 2 ∧
        2 * 19 - (a0 + a1 + a2) + c3 + 3 ≤ 3 * m ∧
        m * (2 * 19 - (a0 + a1 + a2) + c3 + 4) ≤ m * m + 3 * K'.card ∧
        a0 * max 1 (max ((a2 + 3) / 3) ((a1 + a2 + x12 + 7) / 6)) +
        a1 * max 1 (max ((a2 + 3) / 3) ((a0 + a2 + x02 + 7) / 6)) +
        a2 * max 1 (max ((a1 + 3) / 3) ((a0 + a1 + x01 + 7) / 6)) +
        x01 * max 2 ((a2 + 4) / 3) + x02 * max 2 ((a1 + 4) / 3) +
        x12 * max 2 ((a0 + 4) / 3) + 3 * c3 + 1 ≤ K'.card := by
      rintro ⟨a0, a1, a2, x01, x02, x12, c3, m, c1, c2, c3', c4, c5, c6, c7, c8, c9, c10, c11⟩
      exact E19STS19.checkNoObsKB_sound E19STS19.noObsKB_19 c1 c2 c3' c4 c5 c6 c7 c8 c9
        (by rw [hK'card] at c10; exact c10) (by rw [hK'card] at c11; exact c11)
    exact E19KempeBridge.kempe_bridge_star K'.card K' le_rfl
      (fun A hA => unif A (erase_subset _ _ hA))
      (fun A hA B hB hne => linear A (erase_subset _ _ hA) B (erase_subset _ _ hB) hne)
      hno_obs
  by_contra hfull0
  have hfull : ¬ ∃ c : {A // A ∈ K} → Fin 19, E19STS19.Proper K c := hfull0
  obtain ⟨c, hc⟩ := hcol'
  -- Decompose T = {v0, v1, v2}
  obtain ⟨v0, v1, v2, hv01, hv02, hv12, hT012⟩ := card_eq_three.mp (unif T hTK)
  -- Sum of |M c δ| over Fin 19 equals |K'| = 56
  have hsumM : ∑ δ : Fin 19, (E19STS19.M K' c δ).card = 56 := by
    have hMpw : ((univ : Finset (Fin 19)) : Set (Fin 19)).PairwiseDisjoint (E19STS19.M K' c) := by
      intro δ₁ _ δ₂ _ hne
      refine disjoint_left.mpr fun E h1 h2 => ?_
      obtain ⟨_, _, hc1⟩ := mem_filter.mp h1
      obtain ⟨_, _, hc2⟩ := mem_filter.mp h2
      exact hne (hc1.symm.trans hc2)
    have hbiU : (univ : Finset (Fin 19)).biUnion (E19STS19.M K' c) = K' := by
      ext E; simp only [mem_biUnion, mem_univ, true_and, E19STS19.M, mem_filter]
      constructor
      · rintro ⟨_, hE, _, _⟩; exact hE
      · intro hE; exact ⟨c ⟨E, hE⟩, hE, hE, rfl⟩
    rw [← card_biUnion hMpw, hbiU, hK'card]
  -- By pigeonhole (56 < 57 = 19 * 3), some color γ has |M c γ| ≤ 2!
  have hex_le2 : ∃ γ : Fin 19, (E19STS19.M K' c γ).card ≤ 2 := by
    by_contra hall; push Not at hall
    have hge : 57 ≤ ∑ δ : Fin 19, (E19STS19.M K' c δ).card := by
      calc 57 = ∑ _δ : Fin 19, 3 := by simp
        _ ≤ ∑ δ : Fin 19, (E19STS19.M K' c δ).card := sum_le_sum fun δ _ => hall δ
    omega
  obtain ⟨γ, hMγ_le2⟩ := hex_le2
  have hHγ_ne : (E19STS19.H K' T c γ).Nonempty := E19STS19.H_nonempty hfull hc γ
  have hHγ_le : (E19STS19.H K' T c γ).card ≤ 2 :=
    (E19STS19.H_card_le_M_card hTK linear γ).trans hMγ_le2
  have hHγ_not1 : (E19STS19.H K' T c γ).card ≠ 1 := by
    intro h1
    obtain ⟨u, hu⟩ := card_eq_one.mp h1
    have huT : u ∈ T := by
      have : u ∈ E19STS19.H K' T c γ := by rw [hu]; exact mem_singleton_self u
      exact (mem_filter.mp this).1
    rw [hT012] at huT; simp only [mem_insert, mem_singleton] at huT
    have hγA : γ ∈ E19STS19.Aset K' T c u := mem_filter.mpr ⟨mem_univ _, hu⟩
    have hge3 : 3 ≤ (E19STS19.M K' c γ).card := by
      rcases huT with rfl | rfl | rfl
      · exact E19STS19.singleton_card_ge_3 hTK unif linear hreg hfull hc hv01 hv02 hv12 hT012 hγA
      · exact E19STS19.singleton_card_ge_3 hTK unif linear hreg hfull hc hv01.symm hv12 hv02
          (hT012.trans E19STS19.triple_swap12) hγA
      · exact E19STS19.singleton_card_ge_3 hTK unif linear hreg hfull hc hv02.symm hv12.symm hv01
          (hT012.trans E19STS19.triple_rot2) hγA
    omega
  have hHγ_eq2 : (E19STS19.H K' T c γ).card = 2 := by
    have hpos := card_pos.mpr hHγ_ne; omega
  have hMγ_eq2 : (E19STS19.M K' c γ).card = 2 := by
    have hHM : (E19STS19.H K' T c γ).card ≤ (E19STS19.M K' c γ).card :=
      E19STS19.H_card_le_M_card hTK linear (c := c) γ
    omega
  -- Name (vi, vj, vk) so that T = {vi, vj, vk} and H c γ = {vj, vk}!
  have hex_order : ∃ vi vj vk : Fin 19, vi ≠ vj ∧ vi ≠ vk ∧ vj ≠ vk ∧
      T = {vi, vj, vk} ∧ E19STS19.H K' T c γ = {vj, vk} := by
    have hsub : E19STS19.H K' T c γ ⊆ T := filter_subset _ _
    have hsdiff : (T \ E19STS19.H K' T c γ).card = 1 := by
      rw [card_sdiff_of_subset hsub, unif T hTK, hHγ_eq2]
    obtain ⟨vi, hvi_eq⟩ := card_eq_one.mp hsdiff
    obtain ⟨vj, vk, hvjk, hH_eq⟩ := card_eq_two.mp hHγ_eq2
    have hviT : vi ∈ T := (mem_sdiff.mp (by rw [hvi_eq]; exact mem_singleton_self vi)).1
    have hvi_notH : vi ∉ E19STS19.H K' T c γ := (mem_sdiff.mp (by rw [hvi_eq]; exact mem_singleton_self vi)).2
    have hvij : vi ≠ vj := fun h => hvi_notH (by rw [hH_eq, h]; exact mem_insert_self _ _)
    have hvik : vi ≠ vk := fun h => hvi_notH (by rw [hH_eq, h]; simp)
    refine ⟨vi, vj, vk, hvij, hvik, hvjk, ?_, hH_eq⟩
    rw [← union_sdiff_of_subset hsub, hvi_eq, hH_eq, union_comm, singleton_union]
  obtain ⟨vi, vj, vk, hvij, hvik, hvjk, hT3, hHγ_eq⟩ := hex_order
  have hviT : vi ∈ T := hT3 ▸ by simp
  have hvjT : vj ∈ T := hT3 ▸ by simp
  have hvkT : vk ∈ T := hT3 ▸ by simp
  -- Partition Fin 19 into the 7 incidence classes on {vi, vj, vk}
  let Si := E19STS19.Aset K' T c vi
  let Sj := E19STS19.Aset K' T c vj
  let Sk := E19STS19.Aset K' T c vk
  let Sij := univ.filter fun δ : Fin 19 => E19STS19.H K' T c δ = {vi, vj}
  let Sik := univ.filter fun δ : Fin 19 => E19STS19.H K' T c δ = {vi, vk}
  let Sjk := univ.filter fun δ : Fin 19 => E19STS19.H K' T c δ = {vj, vk}
  let C3 := univ.filter fun δ : Fin 19 => E19STS19.H K' T c δ = {vi, vj, vk}
  have hclass : ∀ δ : Fin 19,
      δ ∈ Si ∨ δ ∈ Sj ∨ δ ∈ Sk ∨ δ ∈ Sij ∨ δ ∈ Sik ∨ δ ∈ Sjk ∨ δ ∈ C3 := by
    intro δ
    have hne := E19STS19.H_nonempty hfull hc δ
    have hsub : E19STS19.H K' T c δ ⊆ {vi, vj, vk} := by rw [← hT3]; exact filter_subset _ _
    by_cases h1 : vi ∈ E19STS19.H K' T c δ <;>
    by_cases h2 : vj ∈ E19STS19.H K' T c δ <;>
    by_cases h3 : vk ∈ E19STS19.H K' T c δ
    · right; right; right; right; right; right
      refine mem_filter.mpr ⟨mem_univ _, subset_antisymm hsub ?_⟩
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · right; right; right; left
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      ext x; simp only [mem_insert, mem_singleton]; constructor
      · intro hx; have := hsub hx; simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr rfl; exact (h3 hx).elim
      · rintro (rfl | rfl) <;> assumption
    · right; right; right; right; left
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      ext x; simp only [mem_insert, mem_singleton]; constructor
      · intro hx; have := hsub hx; simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl | rfl; exact Or.inl rfl; exact (h2 hx).elim; exact Or.inr rfl
      · rintro (rfl | rfl) <;> assumption
    · left
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      ext x; simp only [mem_singleton]; constructor
      · intro hx; have := hsub hx; simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl | rfl; rfl; exact (h2 hx).elim; exact (h3 hx).elim
      · rintro rfl; exact h1
    · right; right; right; right; right; left
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      ext x; simp only [mem_insert, mem_singleton]; constructor
      · intro hx; have := hsub hx; simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl | rfl; exact (h1 hx).elim; exact Or.inl rfl; exact Or.inr rfl
      · rintro (rfl | rfl) <;> assumption
    · right; left
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      ext x; simp only [mem_singleton]; constructor
      · intro hx; have := hsub hx; simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl | rfl; exact (h1 hx).elim; rfl; exact (h3 hx).elim
      · rintro rfl; exact h2
    · right; right; left
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      ext x; simp only [mem_singleton]; constructor
      · intro hx; have := hsub hx; simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl | rfl; exact (h1 hx).elim; exact (h2 hx).elim; rfl
      · rintro rfl; exact h3
    · exfalso; obtain ⟨x, hx⟩ := hne
      have := hsub hx; simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl | rfl; exact h1 hx; exact h2 hx; exact h3 hx
  have hcls_disj : ∀ (A B : Finset (Fin 19)) (S1 S2 : Finset (Fin 19)),
      A = univ.filter (fun δ => E19STS19.H K' T c δ = S1) →
      B = univ.filter (fun δ => E19STS19.H K' T c δ = S2) →
      S1 ≠ S2 → Disjoint A B := by
    intro A B S1 S2 hA hB hne
    rw [hA, hB]; refine disjoint_left.mpr fun δ h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hU_eq_vi : E19STS19.U K' c vi = Si ∪ Sij ∪ Sik ∪ C3 := by
    ext δ; simp only [mem_union, Si, Sij, Sik, C3, E19STS19.Aset, mem_filter, mem_univ, true_and]
    constructor
    · intro hmem
      have hviH : vi ∈ E19STS19.H K' T c δ := mem_filter.mpr ⟨hviT, hmem⟩
      rcases hclass δ with h | h | h | h | h | h | h <;>
        simp only [Si, Sj, Sk, Sij, Sik, Sjk, C3, E19STS19.Aset, mem_filter, mem_univ, true_and] at h
      · exact Or.inl (Or.inl (Or.inl h))
      · rw [h, mem_singleton] at hviH; exact (hvij hviH).elim
      · rw [h, mem_singleton] at hviH; exact (hvik hviH).elim
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · rw [h, mem_insert, mem_singleton] at hviH
        rcases hviH with h' | h'; exact (hvij h').elim; exact (hvik h').elim
      · exact Or.inr h
    · rintro (((h | h) | h) | h) <;>
      · have hviH : vi ∈ E19STS19.H K' T c δ := by rw [h]; simp
        exact (mem_filter.mp hviH).2
  have hU_eq_vj : E19STS19.U K' c vj = Sj ∪ Sij ∪ Sjk ∪ C3 := by
    ext δ; simp only [mem_union, Sj, Sij, Sjk, C3, E19STS19.Aset, mem_filter, mem_univ, true_and]
    constructor
    · intro hmem
      have hvjH : vj ∈ E19STS19.H K' T c δ := mem_filter.mpr ⟨hvjT, hmem⟩
      rcases hclass δ with h | h | h | h | h | h | h <;>
        simp only [Si, Sj, Sk, Sij, Sik, Sjk, C3, E19STS19.Aset, mem_filter, mem_univ, true_and] at h
      · rw [h, mem_singleton] at hvjH; exact (hvij hvjH.symm).elim
      · exact Or.inl (Or.inl (Or.inl h))
      · rw [h, mem_singleton] at hvjH; exact (hvjk hvjH).elim
      · exact Or.inl (Or.inl (Or.inr h))
      · rw [h, mem_insert, mem_singleton] at hvjH
        rcases hvjH with h' | h'; exact (hvij h'.symm).elim; exact (hvjk h').elim
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rintro (((h | h) | h) | h) <;>
      · have hvjH : vj ∈ E19STS19.H K' T c δ := by rw [h]; simp
        exact (mem_filter.mp hvjH).2
  have hU_eq_vk : E19STS19.U K' c vk = Sk ∪ Sik ∪ Sjk ∪ C3 := by
    ext δ; simp only [mem_union, Sk, Sik, Sjk, C3, E19STS19.Aset, mem_filter, mem_univ, true_and]
    constructor
    · intro hmem
      have hvkH : vk ∈ E19STS19.H K' T c δ := mem_filter.mpr ⟨hvkT, hmem⟩
      rcases hclass δ with h | h | h | h | h | h | h <;>
        simp only [Si, Sj, Sk, Sij, Sik, Sjk, C3, E19STS19.Aset, mem_filter, mem_univ, true_and] at h
      · rw [h, mem_singleton] at hvkH; exact (hvik hvkH.symm).elim
      · rw [h, mem_singleton] at hvkH; exact (hvjk hvkH.symm).elim
      · exact Or.inl (Or.inl (Or.inl h))
      · rw [h, mem_insert, mem_singleton] at hvkH
        rcases hvkH with h' | h'; exact (hvik h'.symm).elim; exact (hvjk h'.symm).elim
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rintro (((h | h) | h) | h) <;>
      · have hvkH : vk ∈ E19STS19.H K' T c δ := by rw [h]; simp
        exact (mem_filter.mp hvkH).2
  have h_ne_s : ∀ (A B : Finset (Fin 19)), A.card ≠ B.card → A ≠ B := fun _ _ h e => h (congrArg card e)
  have hd_i : Si.card + Sij.card + Sik.card + C3.card = 8 := by
    have h8 : (E19STS19.U K' c vi).card = 8 := by
      rw [E19STS19.U_card_eq hc vi, E19STS19.deg_avoid_T_eq_8 hTK hreg hviT]
    rw [hU_eq_vi,
      card_union_of_disjoint (by
        refine disjoint_left.mpr fun δ h1 h2 => ?_
        have hC := (mem_filter.mp h2).2
        simp only [mem_union, Si, Sij, Sik, E19STS19.Aset, mem_filter, mem_univ, true_and] at h1
        rcases h1 with (h | h) | h <;>
        · have hc3 : ({vi, vj, vk} : Finset (Fin 19)).card = 3 := by
            rw [card_insert_of_notMem (by simp [hvij, hvik]), card_pair hvjk]
          have hcard := congrArg card (h.symm.trans hC); simp [hvij, hvik, hc3] at hcard),
      card_union_of_disjoint (by
        refine disjoint_left.mpr fun δ h1 h2 => ?_
        have hS := (mem_filter.mp h2).2
        simp only [mem_union, Si, Sij, E19STS19.Aset, mem_filter, mem_univ, true_and] at h1
        rcases h1 with h | h
        · have hcard := congrArg card (h.symm.trans hS); simp [hvik] at hcard
        · have hmem : vk ∈ ({vi, vj} : Finset (Fin 19)) := by rw [← h, hS]; simp
          simp [hvik.symm, hvjk.symm] at hmem),
      card_union_of_disjoint (by
        refine disjoint_left.mpr fun δ h1 h2 => ?_
        have hcard := congrArg card ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
        simp [hvij] at hcard)] at h8
    exact h8
  have hd_j : Sj.card + Sij.card + Sjk.card + C3.card = 8 := by
    have h8 : (E19STS19.U K' c vj).card = 8 := by
      rw [E19STS19.U_card_eq hc vj, E19STS19.deg_avoid_T_eq_8 hTK hreg hvjT]
    rw [hU_eq_vj,
      card_union_of_disjoint (by
        refine disjoint_left.mpr fun δ h1 h2 => ?_
        have hC := (mem_filter.mp h2).2
        simp only [mem_union, Sj, Sij, Sjk, E19STS19.Aset, mem_filter, mem_univ, true_and] at h1
        rcases h1 with (h | h) | h <;>
        · have hc3 : ({vi, vj, vk} : Finset (Fin 19)).card = 3 := by
            rw [card_insert_of_notMem (by simp [hvij, hvik]), card_pair hvjk]
          have hcard := congrArg card (h.symm.trans hC); simp [hvij, hvjk, hc3] at hcard),
      card_union_of_disjoint (by
        refine disjoint_left.mpr fun δ h1 h2 => ?_
        have hS := (mem_filter.mp h2).2
        simp only [mem_union, Sj, Sij, E19STS19.Aset, mem_filter, mem_univ, true_and] at h1
        rcases h1 with h | h
        · have hcard := congrArg card (h.symm.trans hS); simp [hvjk] at hcard
        · have hmem : vk ∈ ({vi, vj} : Finset (Fin 19)) := by rw [← h, hS]; simp
          simp [hvik.symm, hvjk.symm] at hmem),
      card_union_of_disjoint (by
        refine disjoint_left.mpr fun δ h1 h2 => ?_
        have hcard := congrArg card ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
        simp [hvij] at hcard)] at h8
    exact h8
  have hd_k : Sk.card + Sik.card + Sjk.card + C3.card = 8 := by
    have h8 : (E19STS19.U K' c vk).card = 8 := by
      rw [E19STS19.U_card_eq hc vk, E19STS19.deg_avoid_T_eq_8 hTK hreg hvkT]
    rw [hU_eq_vk,
      card_union_of_disjoint (by
        refine disjoint_left.mpr fun δ h1 h2 => ?_
        have hC := (mem_filter.mp h2).2
        simp only [mem_union, Sk, Sik, Sjk, E19STS19.Aset, mem_filter, mem_univ, true_and] at h1
        rcases h1 with (h | h) | h <;>
        · have hc3 : ({vi, vj, vk} : Finset (Fin 19)).card = 3 := by
            rw [card_insert_of_notMem (by simp [hvij, hvik]), card_pair hvjk]
          have hcard := congrArg card (h.symm.trans hC); simp [hvik, hvjk, hc3] at hcard),
      card_union_of_disjoint (by
        refine disjoint_left.mpr fun δ h1 h2 => ?_
        have hS := (mem_filter.mp h2).2
        simp only [mem_union, Sk, Sik, E19STS19.Aset, mem_filter, mem_univ, true_and] at h1
        rcases h1 with h | h
        · have hcard := congrArg card (h.symm.trans hS); simp [hvjk] at hcard
        · have hmem : vj ∈ ({vi, vk} : Finset (Fin 19)) := by rw [← h, hS]; simp
          simp [hvij.symm, hvjk] at hmem),
      card_union_of_disjoint (by
        refine disjoint_left.mpr fun δ h1 h2 => ?_
        have hcard := congrArg card ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
        simp [hvik] at hcard)] at h8
    exact h8
  -- Sum of all 7 class sizes is 19
  have hall_univ : (univ : Finset (Fin 19)) = Si ∪ Sj ∪ Sk ∪ Sij ∪ Sik ∪ Sjk ∪ C3 := by
    ext δ; simp only [mem_univ, mem_union, true_iff]
    rcases hclass δ with h | h | h | h | h | h | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have h19_eq : Si.card + Sj.card + Sk.card + Sij.card + Sik.card + Sjk.card + C3.card = 19 := by
    have h19 : (univ : Finset (Fin 19)).card = 19 := by simp
    have hd_all : ∀ (S : Finset (Fin 19)) (X : Finset (Fin 19)),
        (∀ δ ∈ X, E19STS19.H K' T c δ ≠ S) →
        Disjoint X (univ.filter fun δ => E19STS19.H K' T c δ = S) := by
      intro S X hX; refine disjoint_left.mpr fun δ h1 h2 => hX δ h1 (mem_filter.mp h2).2
    have hcard3 : ({vi, vj, vk} : Finset (Fin 19)).card = 3 := by
      rw [card_insert_of_notMem (by simp [hvij, hvik]), card_pair hvjk]
    rw [hall_univ,
      card_union_of_disjoint (hd_all _ _ fun δ hδ heq => by
        simp only [mem_union, Si, Sj, Sk, Sij, Sik, Sjk, E19STS19.Aset, mem_filter, mem_univ, true_and] at hδ
        rcases hδ with ((((h | h) | h) | h) | h) | h <;>
        · have hc := congrArg card (h.symm.trans heq); simp [hvij, hvik, hvjk, hcard3] at hc),
      card_union_of_disjoint (hd_all _ _ fun δ hδ heq => by
        simp only [mem_union, Si, Sj, Sk, Sij, Sik, E19STS19.Aset, mem_filter, mem_univ, true_and] at hδ
        rcases hδ with (((h | h) | h) | h) | h
        · have hc := congrArg card (h.symm.trans heq); simp [hvjk] at hc
        · have hc := congrArg card (h.symm.trans heq); simp [hvjk] at hc
        · have hc := congrArg card (h.symm.trans heq); simp [hvjk] at hc
        · have hm : vi ∈ ({vj, vk} : Finset (Fin 19)) := by rw [← heq, h]; simp
          simp [hvij, hvik] at hm
        · have hm : vi ∈ ({vj, vk} : Finset (Fin 19)) := by rw [← heq, h]; simp
          simp [hvij, hvik] at hm),
      card_union_of_disjoint (hd_all _ _ fun δ hδ heq => by
        simp only [mem_union, Si, Sj, Sk, Sij, E19STS19.Aset, mem_filter, mem_univ, true_and] at hδ
        rcases hδ with ((h | h) | h) | h
        · have hc := congrArg card (h.symm.trans heq); simp [hvik] at hc
        · have hc := congrArg card (h.symm.trans heq); simp [hvik] at hc
        · have hc := congrArg card (h.symm.trans heq); simp [hvik] at hc
        · have hm : vj ∈ ({vi, vk} : Finset (Fin 19)) := by rw [← heq, h]; simp
          simp [hvij.symm, hvjk] at hm),
      card_union_of_disjoint (hd_all _ _ fun δ hδ heq => by
        simp only [mem_union, Si, Sj, Sk, E19STS19.Aset, mem_filter, mem_univ, true_and] at hδ
        rcases hδ with (h | h) | h <;>
        · have hc := congrArg card (h.symm.trans heq); simp [hvij] at hc),
      card_union_of_disjoint (by
        refine disjoint_left.mpr fun δ hδ h2 => ?_
        have heq : E19STS19.H K' T c δ = {vk} := (mem_filter.mp h2).2
        simp only [mem_union, Si, Sj, E19STS19.Aset, mem_filter, mem_univ, true_and] at hδ
        rcases hδ with h | h
        · have hm : vi ∈ ({vk} : Finset (Fin 19)) := by rw [← heq, h]; exact mem_singleton_self vi
          exact hvik (mem_singleton.mp hm)
        · have hm : vj ∈ ({vk} : Finset (Fin 19)) := by rw [← heq, h]; exact mem_singleton_self vj
          exact hvjk (mem_singleton.mp hm)),
      card_union_of_disjoint (by
        refine disjoint_left.mpr fun δ hδ h2 => ?_
        have heq : E19STS19.H K' T c δ = {vj} := (mem_filter.mp h2).2
        have h1 : E19STS19.H K' T c δ = {vi} := (mem_filter.mp hδ).2
        have hm : vi ∈ ({vj} : Finset (Fin 19)) := by rw [← heq, h1]; exact mem_singleton_self vi
        exact hvij (mem_singleton.mp hm))] at h19
    exact h19
  -- Exact arithmetic from γ ∈ Sjk (|M γ| = 2) and one_move_bound (γ, vi)!
  have hγ_Sjk : γ ∈ Sjk := mem_filter.mpr ⟨mem_univ _, hHγ_eq⟩
  have hSjk_pos : 1 ≤ Sjk.card := card_pos.mpr ⟨γ, hγ_Sjk⟩
  have hγ_not_Uvi : γ ∉ E19STS19.U K' c vi := fun hmem => by
    have hviH : vi ∈ E19STS19.H K' T c γ := mem_filter.mpr ⟨hviT, hmem⟩
    rw [hHγ_eq, mem_insert, mem_singleton] at hviH
    rcases hviH with h | h; exact hvij h; exact hvik h
  have hAi_le4 : Si.card ≤ 4 := by
    have h1m := E19STS19.one_move_bound hTK unif linear hfull hc γ hviT hγ_not_Uvi
    rw [hHγ_eq, card_pair hvjk, hMγ_eq2] at h1m
    change Si.card + 2 ≤ 3 * 2 at h1m; omega
  have hAi4 : Si.card = 4 := by omega
  have hSjk1 : Sjk.card = 1 := by omega
  have hC3_0 : C3.card = 0 := by omega
  have hSjk_eq : Sjk = {γ} := eq_singleton_iff_unique_mem.mpr ⟨hγ_Sjk, fun δ hδ => by
    obtain ⟨x, hx⟩ := card_eq_one.mp hSjk1
    have h1 : γ = x := mem_singleton.mp (hx ▸ hγ_Sjk)
    have h2 : δ = x := mem_singleton.mp (hx ▸ hδ)
    exact h2.trans h1.symm⟩
  have hC3_eq : C3 = ∅ := card_eq_zero.mp hC3_0
  -- Extract Bj, Bk with M c γ = {Bj.1, Bk.1}, vj ∈ Bj.1, vk ∈ Bk.1!
  have hvjH : vj ∈ E19STS19.H K' T c γ := by rw [hHγ_eq]; exact mem_insert_self _ _
  have hvkH : vk ∈ E19STS19.H K' T c γ := by rw [hHγ_eq]; simp
  have hvjU : γ ∈ E19STS19.U K' c vj := (mem_filter.mp hvjH).2
  have hvkU : γ ∈ E19STS19.U K' c vk := (mem_filter.mp hvkH).2
  obtain ⟨Bj, hvjBj, hcBj⟩ := (mem_filter.mp hvjU).2
  obtain ⟨Bk, hvkBk, hcBk⟩ := (mem_filter.mp hvkU).2
  have hBj_ne_Bk : Bj ≠ Bk := by
    intro hEq
    have hsub : ({vj, vk} : Finset (Fin 19)) ⊆ Bj.1 ∩ T :=
      insert_subset (mem_inter.mpr ⟨hvjBj, hvjT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hEq ▸ hvkBk, hvkT⟩))
    have hle := (card_le_card hsub).trans (linear Bj.1 (erase_subset _ _ Bj.2) T hTK (mem_erase.mp Bj.2).1)
    rw [card_pair hvjk] at hle; omega
  have hMγ_pair : E19STS19.M K' c γ = {Bj.1, Bk.1} := by
    have hsub : ({Bj.1, Bk.1} : Finset (Finset (Fin 19))) ⊆ E19STS19.M K' c γ := by
      intro E hE; simp only [mem_insert, mem_singleton] at hE
      rcases hE with rfl | rfl
      · exact mem_filter.mpr ⟨Bj.2, Bj.2, hcBj⟩
      · exact mem_filter.mpr ⟨Bk.2, Bk.2, hcBk⟩
    refine (eq_of_subset_of_card_le hsub ?_).symm
    rw [hMγ_eq2, card_pair (fun e => hBj_ne_Bk (Subtype.ext e))]
  -- Apply two_blocker_boost_exists TWICE (at (vi,vj,vk) and (vi,vk,vj))!
  obtain ⟨α1, hα1_Si, ⟨E1, hE1M, hviE1, hE1P⟩, hα1_boost⟩ :=
    E19STS19.two_blocker_boost_exists hTK unif linear hreg hfull hc hvij hvik hvjk hT3
      hBj_ne_Bk hcBj hcBk hvjBj hvkBk hMγ_pair hAi4
  obtain ⟨α2, hα2_Si, ⟨E2, hE2M, hviE2, hE2Q⟩, hα2_boost⟩ :=
    E19STS19.two_blocker_boost_exists hTK unif linear hreg hfull hc hvik hvij hvjk.symm
      (hT3.trans E19STS19.triple_swap23) hBj_ne_Bk.symm hcBk hcBj hvkBk hvjBj
      (hMγ_pair.trans E19STS19.pair_swap) hAi4
  -- Prove α1 ≠ α2 (since Si_j and Si_k are disjoint: every vi-blocker of Si hits P ∪ Q uniquely!)
  have hα1_ne_α2 : α1 ≠ α2 := by
    intro hEq; subst hEq
    -- Since c E1 = α1 = c E2 and both contain vi, E1 = E2!
    obtain ⟨hE1K', _, hcE1⟩ := mem_filter.mp hE1M
    obtain ⟨hE2K', _, hcE2⟩ := mem_filter.mp hE2M
    have hE12 : E1 = E2 := by
      by_contra hne
      exact hc ⟨E1, hE1K'⟩ ⟨E2, hE2K'⟩ (fun e => hne (congrArg Subtype.val e))
        ⟨vi, mem_inter.mpr ⟨hviE1, hviE2⟩⟩ (hcE1.trans hcE2.symm)
    subst hE12
    -- Now E1 contains vi, some p ∈ P, and some q ∈ Q -> E1 = {vi, p, q}!
    -- That leaves ONLY 2 remaining vertices in P ∪ Q for the other 3 colors of Si, contradiction!
    obtain ⟨p, hp⟩ := hE1P; obtain ⟨q, hq⟩ := hE2Q
    have hpE1 : p ∈ E1 := (mem_inter.mp hp).1
    have hpP : p ∈ Bj.1.erase vj := (mem_inter.mp hp).2
    have hqE1 : q ∈ E1 := (mem_inter.mp hq).1
    have hqQ : q ∈ Bk.1.erase vk := (mem_inter.mp hq).2
    have hBj_disj_Bk : Disjoint Bj.1 Bk.1 := by
      refine disjoint_left.mpr fun w hw1 hw2 =>
        hc Bj Bk hBj_ne_Bk ⟨w, mem_inter.mpr ⟨hw1, hw2⟩⟩ (hcBj.trans hcBk.symm)
    have hW_card : (Bj.1.erase vj ∪ Bk.1.erase vk).card = 4 := by
      rw [card_union_of_disjoint (hBj_disj_Bk.mono (erase_subset _ _) (erase_subset _ _)),
        card_erase_of_mem hvjBj, card_erase_of_mem hvkBk,
        unif Bj.1 (erase_subset _ _ Bj.2), unif Bk.1 (erase_subset _ _ Bk.2)]
    let Wrem := (Bj.1.erase vj ∪ Bk.1.erase vk) \ {p, q}
    have hpq_ne : p ≠ q := fun h =>
      disjoint_left.mp hBj_disj_Bk (mem_erase.mp hpP).2 (h ▸ (mem_erase.mp hqQ).2)
    have hpq_sub : ({p, q} : Finset (Fin 19)) ⊆ Bj.1.erase vj ∪ Bk.1.erase vk :=
      insert_subset (mem_union_left _ hpP) (singleton_subset_iff.mpr (mem_union_right _ hqQ))
    have hWrem_card : Wrem.card = 2 := by
      rw [card_sdiff_of_subset hpq_sub, hW_card, card_pair hpq_ne]
    -- Every α ∈ Si.erase α1 must hit Wrem at a distinct vertex!
    have hex_rem : ∀ α : {x // x ∈ Si.erase α1}, ∃ B : {A // A ∈ K'},
        c B = α.1 ∧ vi ∈ B.1 ∧ ∃ w ∈ Wrem, w ∈ B.1 ∧ w ≠ vi := by
      intro α
      have hαne : α.1 ≠ α1 := (mem_erase.mp α.2).1
      have hαSi : α.1 ∈ Si := (mem_erase.mp α.2).2
      have hHα : E19STS19.H K' T c α.1 = {vi} := (mem_filter.mp hαSi).2
      have hviH : vi ∈ E19STS19.H K' T c α.1 := by rw [hHα]; exact mem_singleton_self vi
      have hαU : α.1 ∈ E19STS19.U K' c vi := (mem_filter.mp hviH).2
      obtain ⟨B, hviB, hcB⟩ := (mem_filter.mp hαU).2
      have hBuniq : ∀ E : {A // A ∈ K'}, c E = α.1 → (T ∩ E.1).Nonempty → E = B := by
        intro E hcE ⟨u, hu⟩
        have huH : u ∈ E19STS19.H K' T c α.1 := mem_filter.mpr
          ⟨(mem_inter.mp hu).1, mem_filter.mpr ⟨mem_univ _, E, (mem_inter.mp hu).2, hcE⟩⟩
        rw [hHα, mem_singleton] at huH; by_contra hne
        exact hc E B hne ⟨vi, mem_inter.mpr ⟨huH ▸ (mem_inter.mp hu).2, hviB⟩⟩ (hcE.trans hcB.symm)
      have hnf : ¬ ∀ E : {A // A ∈ K'}, c E = γ → Disjoint B.1 E.1 := fun hfree =>
        E19STS19.no_one_move_of_uncolorable unif hfull hc
          ⟨α.1, B, hcB, ⟨vi, mem_inter.mpr ⟨hviT, hviB⟩⟩, hBuniq, γ, hfree⟩
      push Not at hnf
      obtain ⟨E, hcE, hnd⟩ := hnf
      obtain ⟨w, hwB, hwE⟩ := not_disjoint_iff.mp hnd
      have hwvi : w ≠ vi := fun h => hγ_not_Uvi (mem_filter.mpr ⟨mem_univ _, E, h ▸ hwE, hcE⟩)
      have hw_notT : w ∉ T := fun hwT => by
        have hsub : ({vi, w} : Finset (Fin 19)) ⊆ B.1 ∩ T :=
          insert_subset (mem_inter.mpr ⟨hviB, hviT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwB, hwT⟩))
        have hle := (card_le_card hsub).trans (linear B.1 (erase_subset _ _ B.2) T hTK (mem_erase.mp B.2).1)
        rw [card_pair hwvi.symm] at hle; omega
      have hw_not_pq : w ∉ ({p, q} : Finset (Fin 19)) := by
        intro hmem
        have hBneE1 : B.1 ≠ E1 := fun h => hαne (hcB.symm.trans
          (by have hB' : B = ⟨E1, hE1K'⟩ := Subtype.ext h; rw [hB']; exact hcE1))
        have hwE1 : w ∈ E1 := by
          simp only [mem_insert, mem_singleton] at hmem; rcases hmem with rfl | rfl; exact hpE1; exact hqE1
        have hsub : ({vi, w} : Finset (Fin 19)) ⊆ B.1 ∩ E1 :=
          insert_subset (mem_inter.mpr ⟨hviB, hviE1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwB, hwE1⟩))
        have hle := (card_le_card hsub).trans (linear B.1 (erase_subset _ _ B.2) E1 (erase_subset _ _ hE1K') hBneE1)
        rw [card_pair hwvi.symm] at hle; omega
      have hEM : E.1 ∈ E19STS19.M K' c γ := mem_filter.mpr ⟨E.2, E.2, hcE⟩
      rw [hMγ_pair, mem_insert, mem_singleton] at hEM
      have hwU : w ∈ Bj.1.erase vj ∪ Bk.1.erase vk := by
        rcases hEM with hEq | hEq
        · exact mem_union_left _ (mem_erase.mpr ⟨fun h => hw_notT (h ▸ hvjT), hEq ▸ hwE⟩)
        · exact mem_union_right _ (mem_erase.mpr ⟨fun h => hw_notT (h ▸ hvkT), hEq ▸ hwE⟩)
      exact ⟨B, hcB, hviB, w, mem_sdiff.mpr ⟨hwU, hw_not_pq⟩, hwB, hwvi⟩
    choose Br hBrc hBrvi wr hwrW hwrB hwrvi using hex_rem
    have hinj : Function.Injective (fun α : {x // x ∈ Si.erase α1} => (⟨wr α, hwrW α⟩ : {x // x ∈ Wrem})) := by
      intro a b heq; by_contra hne
      have hweq : wr a = wr b := congrArg Subtype.val heq
      have hBne : (Br a).1 ≠ (Br b).1 := fun e =>
        hne (Subtype.ext ((hBrc a).symm.trans (by rw [Subtype.ext e]; exact hBrc b)))
      have hsub : ({vi, wr a} : Finset (Fin 19)) ⊆ (Br a).1 ∩ (Br b).1 :=
        insert_subset (mem_inter.mpr ⟨hBrvi a, hBrvi b⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwrB a, hweq ▸ hwrB b⟩))
      have hle := (card_le_card hsub).trans
        (linear (Br a).1 (erase_subset _ _ (Br a).2) (Br b).1 (erase_subset _ _ (Br b).2) hBne)
      rw [card_pair (hwrvi a).symm] at hle; omega
    have hle := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_coe] at hle
    rw [card_erase_of_mem hα1_Si, hAi4, hWrem_card] at hle; omega
  -- Final sum contradiction: ∑ δ : Fin 19, |M c δ| ≥ 57 > 56!
  have hsum_split : ∑ δ : Fin 19, (E19STS19.M K' c δ).card =
      (∑ δ ∈ Si, (E19STS19.M K' c δ).card) +
      (∑ δ ∈ Sj, (E19STS19.M K' c δ).card) +
      (∑ δ ∈ Sk, (E19STS19.M K' c δ).card) +
      (∑ δ ∈ Sij, (E19STS19.M K' c δ).card) +
      (∑ δ ∈ Sik, (E19STS19.M K' c δ).card) +
      (E19STS19.M K' c γ).card := by
    have hd_all : ∀ (S : Finset (Fin 19)) (X : Finset (Fin 19)),
        (∀ δ ∈ X, E19STS19.H K' T c δ ≠ S) →
        Disjoint X (univ.filter fun δ => E19STS19.H K' T c δ = S) := by
      intro S X hX; refine disjoint_left.mpr fun δ h1 h2 => hX δ h1 (mem_filter.mp h2).2
    have hcard3 : ({vi, vj, vk} : Finset (Fin 19)).card = 3 := by
      rw [card_insert_of_notMem (by simp [hvij, hvik]), card_pair hvjk]
    rw [hall_univ,
      sum_union (hd_all _ _ fun δ hδ heq => by
        simp only [mem_union, Si, Sj, Sk, Sij, Sik, Sjk, E19STS19.Aset, mem_filter, mem_univ, true_and] at hδ
        rcases hδ with ((((h | h) | h) | h) | h) | h <;>
        · have hc := congrArg card (h.symm.trans heq); simp [hvij, hvik, hvjk, hcard3] at hc),
      sum_union (hd_all _ _ fun δ hδ heq => by
        simp only [mem_union, Si, Sj, Sk, Sij, Sik, E19STS19.Aset, mem_filter, mem_univ, true_and] at hδ
        rcases hδ with (((h | h) | h) | h) | h
        · have hc := congrArg card (h.symm.trans heq); simp [hvjk] at hc
        · have hc := congrArg card (h.symm.trans heq); simp [hvjk] at hc
        · have hc := congrArg card (h.symm.trans heq); simp [hvjk] at hc
        · have hm : vi ∈ ({vj, vk} : Finset (Fin 19)) := by rw [← heq, h]; simp
          simp [hvij, hvik] at hm
        · have hm : vi ∈ ({vj, vk} : Finset (Fin 19)) := by rw [← heq, h]; simp
          simp [hvij, hvik] at hm),
      sum_union (hd_all _ _ fun δ hδ heq => by
        simp only [mem_union, Si, Sj, Sk, Sij, E19STS19.Aset, mem_filter, mem_univ, true_and] at hδ
        rcases hδ with ((h | h) | h) | h
        · have hc := congrArg card (h.symm.trans heq); simp [hvik] at hc
        · have hc := congrArg card (h.symm.trans heq); simp [hvik] at hc
        · have hc := congrArg card (h.symm.trans heq); simp [hvik] at hc
        · have hm : vj ∈ ({vi, vk} : Finset (Fin 19)) := by rw [← heq, h]; simp
          simp [hvij.symm, hvjk] at hm),
      sum_union (hd_all _ _ fun δ hδ heq => by
        simp only [mem_union, Si, Sj, Sk, E19STS19.Aset, mem_filter, mem_univ, true_and] at hδ
        rcases hδ with (h | h) | h <;>
        · have hc := congrArg card (h.symm.trans heq); simp [hvij] at hc),
      sum_union (by
        refine disjoint_left.mpr fun δ hδ h2 => ?_
        have heq : E19STS19.H K' T c δ = {vk} := (mem_filter.mp h2).2
        simp only [mem_union, Si, Sj, E19STS19.Aset, mem_filter, mem_univ, true_and] at hδ
        rcases hδ with h | h
        · have hm : vi ∈ ({vk} : Finset (Fin 19)) := by rw [← heq, h]; exact mem_singleton_self vi
          exact hvik (mem_singleton.mp hm)
        · have hm : vj ∈ ({vk} : Finset (Fin 19)) := by rw [← heq, h]; exact mem_singleton_self vj
          exact hvjk (mem_singleton.mp hm)),
      sum_union (by
        refine disjoint_left.mpr fun δ hδ h2 => ?_
        have heq : E19STS19.H K' T c δ = {vj} := (mem_filter.mp h2).2
        have h1 : E19STS19.H K' T c δ = {vi} := (mem_filter.mp hδ).2
        have hm : vi ∈ ({vj} : Finset (Fin 19)) := by rw [← heq, h1]; exact mem_singleton_self vi
        exact hvij (mem_singleton.mp hm))]
    change (∑ δ ∈ Si, (E19STS19.M K' c δ).card) + (∑ δ ∈ Sj, (E19STS19.M K' c δ).card) +
      (∑ δ ∈ Sk, (E19STS19.M K' c δ).card) + (∑ δ ∈ Sij, (E19STS19.M K' c δ).card) +
      (∑ δ ∈ Sik, (E19STS19.M K' c δ).card) + (∑ δ ∈ Sjk, (E19STS19.M K' c δ).card) +
      (∑ δ ∈ C3, (E19STS19.M K' c δ).card) = _
    rw [hC3_eq, sum_empty, add_zero, hSjk_eq, sum_singleton]
  have hSi_sum : (E19STS19.M K' c α1).card + (E19STS19.M K' c α2).card + 6 ≤
      ∑ δ ∈ Si, (E19STS19.M K' c δ).card := by
    have hsub : ({α1, α2} : Finset (Fin 19)) ⊆ Si :=
      insert_subset hα1_Si (singleton_subset_iff.mpr hα2_Si)
    rw [← sum_sdiff hsub, sum_pair hα1_ne_α2]
    have hrem_card : (Si \ {α1, α2}).card = 2 := by
      rw [card_sdiff_of_subset hsub, hAi4, card_pair hα1_ne_α2]
    have hrem : 6 ≤ ∑ δ ∈ Si \ {α1, α2}, (E19STS19.M K' c δ).card := by
      calc 6 = ∑ _δ ∈ Si \ {α1, α2}, 3 := by rw [sum_const, smul_eq_mul, hrem_card]
        _ ≤ ∑ δ ∈ Si \ {α1, α2}, (E19STS19.M K' c δ).card := sum_le_sum fun δ hδ =>
          E19STS19.singleton_card_ge_3 hTK unif linear hreg hfull hc hvij hvik hvjk hT3 (mem_sdiff.mp hδ).1
    omega
  have hSj_sum : 3 * Sj.card ≤ ∑ δ ∈ Sj, (E19STS19.M K' c δ).card := by
    calc 3 * Sj.card = ∑ _δ ∈ Sj, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ δ ∈ Sj, (E19STS19.M K' c δ).card := sum_le_sum fun δ hδ =>
        E19STS19.singleton_card_ge_3 hTK unif linear hreg hfull hc hvij.symm hvjk hvik
          (hT3.trans E19STS19.triple_swap12) hδ
  have hSk_sum : 3 * Sk.card ≤ ∑ δ ∈ Sk, (E19STS19.M K' c δ).card := by
    calc 3 * Sk.card = ∑ _δ ∈ Sk, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ δ ∈ Sk, (E19STS19.M K' c δ).card := sum_le_sum fun δ hδ =>
        E19STS19.singleton_card_ge_3 hTK unif linear hreg hfull hc hvik.symm hvjk.symm hvij
          (hT3.trans E19STS19.triple_rot2) hδ
  have hSij_sum : Sij.card * max 2 ((Sk.card + 4) / 3) ≤ ∑ δ ∈ Sij, (E19STS19.M K' c δ).card := by
    calc Sij.card * max 2 ((Sk.card + 4) / 3) = ∑ _δ ∈ Sij, max 2 ((Sk.card + 4) / 3) := by
          rw [sum_const, smul_eq_mul]
      _ ≤ ∑ δ ∈ Sij, (E19STS19.M K' c δ).card := sum_le_sum fun δ hδ => by
        have hHδ : E19STS19.H K' T c δ = {vi, vj} := (mem_filter.mp hδ).2
        have hδvk : δ ∉ E19STS19.U K' c vk := fun h => by
          have hk : vk ∈ E19STS19.H K' T c δ := mem_filter.mpr ⟨hvkT, h⟩
          rw [hHδ, mem_insert, mem_singleton] at hk
          rcases hk with h' | h'; exact hvik h'.symm; exact hvjk h'.symm
        have h1m := E19STS19.one_move_bound hTK unif linear hfull hc δ hvkT hδvk
        rw [hHδ, card_pair hvij] at h1m
        have h2 := E19STS19.H_card_le_M_card hTK linear (c := c) δ
        rw [hHδ, card_pair hvij] at h2
        change Sk.card + 2 ≤ 3 * (E19STS19.M K' c δ).card at h1m
        omega
  have hSik_sum : Sik.card * max 2 ((Sj.card + 4) / 3) ≤ ∑ δ ∈ Sik, (E19STS19.M K' c δ).card := by
    calc Sik.card * max 2 ((Sj.card + 4) / 3) = ∑ _δ ∈ Sik, max 2 ((Sj.card + 4) / 3) := by
          rw [sum_const, smul_eq_mul]
      _ ≤ ∑ δ ∈ Sik, (E19STS19.M K' c δ).card := sum_le_sum fun δ hδ => by
        have hHδ : E19STS19.H K' T c δ = {vi, vk} := (mem_filter.mp hδ).2
        have hδvj : δ ∉ E19STS19.U K' c vj := fun h => by
          have hj : vj ∈ E19STS19.H K' T c δ := mem_filter.mpr ⟨hvjT, h⟩
          rw [hHδ, mem_insert, mem_singleton] at hj
          rcases hj with h' | h'; exact hvij h'.symm; exact hvjk h'
        have h1m := E19STS19.one_move_bound hTK unif linear hfull hc δ hvjT hδvj
        rw [hHδ, card_pair hvik] at h1m
        have h2 := E19STS19.H_card_le_M_card hTK linear (c := c) δ
        rw [hHδ, card_pair hvik] at h2
        change Sj.card + 2 ≤ 3 * (E19STS19.M K' c δ).card at h1m
        omega
  have hα1_ge3 : 3 ≤ (E19STS19.M K' c α1).card :=
    E19STS19.singleton_card_ge_3 hTK unif linear hreg hfull hc hvij hvik hvjk hT3 hα1_Si
  have hα2_ge3 : 3 ≤ (E19STS19.M K' c α2).card :=
    E19STS19.singleton_card_ge_3 hTK unif linear hreg hfull hc hvij hvik hvjk hT3 hα2_Si
  change Sj.card + 6 ≤ 3 * (E19STS19.M K' c α1).card at hα1_boost
  change Sk.card + 6 ≤ 3 * (E19STS19.M K' c α2).card at hα2_boost
  have hSij_le4 : Sij.card ≤ 4 := by omega
  have hSik_eq : Sik.card = 4 - Sij.card := by omega
  have hSj_eq : Sj.card = 7 - Sij.card := by omega
  have hSk_eq : Sk.card = 3 + Sij.card := by omega
  rw [hSk_eq] at hSij_sum hSk_sum hα2_boost
  rw [hSik_eq, hSj_eq] at hSik_sum
  rw [hSj_eq] at hSj_sum hα1_boost
  interval_cases h : Sij.card <;> norm_num at hSij_sum hSik_sum hSj_sum hSk_sum hα1_boost hα2_boost <;> omega
