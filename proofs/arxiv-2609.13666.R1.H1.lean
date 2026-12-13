import OMAReductions.R_arxiv_2609_13666_R1

-- Step arxiv-2609.13666.R1.H1: hypothesis H1 of reduction arxiv-2609.13666.R1
-- Credit: @aren209

open scoped BigOperators Matrix

namespace H1Proof

open OMA.S_arxiv_2609_13666
open OMA.R_arxiv_2609_13666_R1

/-! ### Section 1: Odd-wheel freeness and cycle embeddings -/

lemma isWheelFree_mono {n k : ℕ} {H G : SimpleGraph (Fin n)} (hHG : H ≤ G)
    (hG : IsWheelFree k G) : IsWheelFree k H := by
  rintro ⟨e, he⟩
  exact hG ⟨e, fun u v huv => hHG (he u v huv)⟩

lemma cycleGraph_adj_iff_mod {m : ℕ} (hm : 3 ≤ m) {i j : Fin m} :
    (SimpleGraph.cycleGraph m).Adj i j ↔
      j.val = (i.val + 1) % m ∨ i.val = (j.val + 1) % m := by
  have : NeZero m := ⟨by omega⟩
  rw [SimpleGraph.cycleGraph_adj']
  have hsub : ∀ a b : Fin m, (a - b).val = 1 ↔ a.val = (b.val + 1) % m := by
    intro a b
    have h1 : (a - b).val = 1 ↔ a - b = ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    rw [h1, sub_eq_iff_eq_add, Fin.ext_iff]
    simp [Fin.val_add, Nat.add_comm]
  rw [hsub i j, hsub j i, or_comm]

lemma not_isWheelFree_of_cycle_fn {n k : ℕ} (hk : 3 ≤ k) (G : SimpleGraph (Fin n))
    (v : Fin n) (c : Fin (2 * k) → Fin n) (hc_inj : Function.Injective c)
    (hv : ∀ i : Fin (2 * k), G.Adj v (c i))
    (hadj : ∀ i : Fin (2 * k),
      G.Adj (c i) (c ⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩)) :
    ¬ IsWheelFree k G := by
  intro hfree
  apply hfree
  have hne : ∀ i : Fin (2 * k), v ≠ c i := fun i => G.ne_of_adj (hv i)
  let f : Unit ⊕ Fin (2 * k) → Fin n := Sum.elim (fun _ => v) c
  have hf_inj : Function.Injective f := by
    rintro (_ | i) (_ | j) h
    · rfl
    · exact absurd h (hne j)
    · exact absurd h.symm (hne i)
    · exact congrArg Sum.inr (hc_inj h)
  refine ⟨⟨f, hf_inj⟩, fun a b hab => ?_⟩
  unfold Wheel at hab
  rw [SimpleGraph.fromRel_adj] at hab
  rcases a with _ | i <;> rcases b with _ | j
  · rcases hab with ⟨_, h | h⟩ <;> exact False.elim h
  · exact hv j
  · exact (hv i).symm
  · have hcyc : (SimpleGraph.cycleGraph (2 * k)).Adj i j := by
      rcases hab with ⟨_, h | h⟩
      · exact h
      · exact h.symm
    rw [cycleGraph_adj_iff_mod (by omega)] at hcyc
    rcases hcyc with h1 | h1
    · have h2 := hadj i
      have hj : (⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) = j :=
        Fin.ext h1.symm
      rwa [hj] at h2
    · have h2 := (hadj j).symm
      have hi : (⟨(j.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) = i :=
        Fin.ext h1.symm
      rwa [hi] at h2

lemma not_exists_Kkk_in_nbrs {n k : ℕ} (hk : 3 ≤ k) (G : SimpleGraph (Fin n))
    (hfree : IsWheelFree k G) (v : Fin n) (S₁ S₂ : Finset (Fin n))
    (hdisj : Disjoint S₁ S₂) (h1 : k ≤ S₁.card) (h2 : k ≤ S₂.card)
    (hv1 : ∀ a ∈ S₁, G.Adj v a) (hv2 : ∀ b ∈ S₂, G.Adj v b) :
    ∃ a ∈ S₁, ∃ b ∈ S₂, ¬ G.Adj a b := by
  by_contra h
  push Not at h
  obtain ⟨S₁', hS₁', hS₁c⟩ := Finset.exists_subset_card_eq h1
  obtain ⟨S₂', hS₂', hS₂c⟩ := Finset.exists_subset_card_eq h2
  obtain ⟨f₁, hf₁inj, hf₁mem⟩ := exists_inj_into S₁' hS₁c
  obtain ⟨f₂, hf₂inj, hf₂mem⟩ := exists_inj_into S₂' hS₂c
  let g : Fin (2 * k) → Fin n := fun t =>
    if Even t.val then f₁ ⟨t.val / 2, by omega⟩ else f₂ ⟨t.val / 2, by omega⟩
  have hg_inj : Function.Injective g := by
    intro t₁ t₂ ht
    dsimp only [g] at ht
    by_cases he1 : Even t₁.val <;> by_cases he2 : Even t₂.val
    · rw [if_pos he1, if_pos he2] at ht
      have hdiv : t₁.val / 2 = t₂.val / 2 := congrArg Fin.val (hf₁inj ht)
      rcases he1 with ⟨a, ha⟩
      rcases he2 with ⟨b, hb⟩
      exact Fin.ext (by omega)
    · rw [if_pos he1, if_neg he2] at ht
      have m1 : f₁ ⟨t₁.val / 2, by omega⟩ ∈ S₁ := hS₁' (hf₁mem _)
      have m2 : f₂ ⟨t₂.val / 2, by omega⟩ ∈ S₂ := hS₂' (hf₂mem _)
      rw [ht] at m1
      exact absurd m1 (Finset.disjoint_right.mp hdisj m2)
    · rw [if_neg he1, if_pos he2] at ht
      have m1 : f₂ ⟨t₁.val / 2, by omega⟩ ∈ S₂ := hS₂' (hf₂mem _)
      have m2 : f₁ ⟨t₂.val / 2, by omega⟩ ∈ S₁ := hS₁' (hf₁mem _)
      rw [← ht] at m2
      exact absurd m2 (Finset.disjoint_right.mp hdisj m1)
    · rw [if_neg he1, if_neg he2] at ht
      have hdiv : t₁.val / 2 = t₂.val / 2 := congrArg Fin.val (hf₂inj ht)
      rw [Nat.not_even_iff_odd] at he1 he2
      rcases he1 with ⟨a, ha⟩
      rcases he2 with ⟨b, hb⟩
      exact Fin.ext (by omega)
  refine not_isWheelFree_of_cycle_fn hk G v g hg_inj ?_ ?_ hfree
  · intro i
    dsimp only [g]
    split_ifs
    · exact hv1 _ (hS₁' (hf₁mem _))
    · exact hv2 _ (hS₂' (hf₂mem _))
  · intro i
    dsimp only [g]
    have hpar : Even i.val ↔ ¬ Even ((i.val + 1) % (2 * k)) := by
      have hlt : i.val < 2 * k := i.isLt
      by_cases hlast : i.val + 1 = 2 * k
      · rw [hlast, Nat.mod_self]
        have hodd : ¬ Even (2 * k - 1) := by
          rw [Nat.not_even_iff_odd]
          exact ⟨k - 1, by omega⟩
        have hi_eq : i.val = 2 * k - 1 := by omega
        rw [hi_eq]
        simp [hodd]
      · rw [Nat.mod_eq_of_lt (by omega), Nat.even_add_one]
        exact not_not.symm
    by_cases he : Even i.val
    · have ho : ¬ Even ((i.val + 1) % (2 * k)) := hpar.mp he
      rw [if_pos he, if_neg ho]
      exact h _ (hS₁' (hf₁mem _)) _ (hS₂' (hf₂mem _))
    · have he' : Even ((i.val + 1) % (2 * k)) := by
        by_contra hno
        exact he (hpar.mpr hno)
      rw [if_neg he, if_pos he']
      exact (h _ (hS₁' (hf₁mem _)) _ (hS₂' (hf₂mem _))).symm

lemma not_exists_star_edges_in_nbrs {n k : ℕ} (hk : 3 ≤ k) (G : SimpleGraph (Fin n))
    (hfree : IsWheelFree k G) (v : Fin n)
    (b : Fin (k - 1) → Fin n) (hb_inj : Function.Injective b)
    (a1 a1' a2 a2' : Fin n) (c : Fin (k - 3) → Fin n) (hc_inj : Function.Injective c)
    (hva : G.Adj v a1 ∧ G.Adj v a1' ∧ G.Adj v a2 ∧ G.Adj v a2')
    (hvb : ∀ i, G.Adj v (b i)) (hvc : ∀ i, G.Adj v (c i))
    (ha_adj : G.Adj a1 a1' ∧ G.Adj a2 a2')
    (hba : ∀ i, G.Adj (b i) a1 ∧ G.Adj (b i) a1' ∧ G.Adj (b i) a2 ∧ G.Adj (b i) a2')
    (hbc : ∀ i j, G.Adj (b i) (c j))
    (hdisj_a : a1 ≠ a1' ∧ a1 ≠ a2 ∧ a1 ≠ a2' ∧ a1' ≠ a2 ∧ a1' ≠ a2' ∧ a2 ≠ a2')
    (hdisj_ba : ∀ i, b i ≠ a1 ∧ b i ≠ a1' ∧ b i ≠ a2 ∧ b i ≠ a2')
    (hdisj_bc : ∀ i j, b i ≠ c j)
    (hdisj_ac : ∀ j, a1 ≠ c j ∧ a1' ≠ c j ∧ a2 ≠ c j ∧ a2' ≠ c j) :
    False := by
  let eval : Fin 4 ⊕ Fin (k - 1) ⊕ Fin (k - 3) → Fin n
    | Sum.inl 0 => a1
    | Sum.inl 1 => a1'
    | Sum.inl 2 => a2
    | Sum.inl 3 => a2'
    | Sum.inr (Sum.inl i) => b i
    | Sum.inr (Sum.inr j) => c j
  have heval_inj : Function.Injective eval := by
    rintro (i1 | i1 | i1) (i2 | i2 | i2) h
    · fin_cases i1 <;> fin_cases i2 <;> simp only [eval] at h
      · rfl
      · exact absurd h hdisj_a.1
      · exact absurd h hdisj_a.2.1
      · exact absurd h hdisj_a.2.2.1
      · exact absurd h.symm hdisj_a.1
      · rfl
      · exact absurd h hdisj_a.2.2.2.1
      · exact absurd h hdisj_a.2.2.2.2.1
      · exact absurd h.symm hdisj_a.2.1
      · exact absurd h.symm hdisj_a.2.2.2.1
      · rfl
      · exact absurd h hdisj_a.2.2.2.2.2
      · exact absurd h.symm hdisj_a.2.2.1
      · exact absurd h.symm hdisj_a.2.2.2.2.1
      · exact absurd h.symm hdisj_a.2.2.2.2.2
      · rfl
    · fin_cases i1 <;> simp only [eval] at h
      · exact absurd h.symm (hdisj_ba i2).1
      · exact absurd h.symm (hdisj_ba i2).2.1
      · exact absurd h.symm (hdisj_ba i2).2.2.1
      · exact absurd h.symm (hdisj_ba i2).2.2.2
    · fin_cases i1 <;> simp only [eval] at h
      · exact absurd h (hdisj_ac i2).1
      · exact absurd h (hdisj_ac i2).2.1
      · exact absurd h (hdisj_ac i2).2.2.1
      · exact absurd h (hdisj_ac i2).2.2.2
    · fin_cases i2 <;> simp only [eval] at h
      · exact absurd h (hdisj_ba i1).1
      · exact absurd h (hdisj_ba i1).2.1
      · exact absurd h (hdisj_ba i1).2.2.1
      · exact absurd h (hdisj_ba i1).2.2.2
    · exact congrArg (fun t => Sum.inr (Sum.inl t)) (hb_inj h)
    · exact absurd h (hdisj_bc i1 i2)
    · fin_cases i2 <;> simp only [eval] at h
      · exact absurd h.symm (hdisj_ac i1).1
      · exact absurd h.symm (hdisj_ac i1).2.1
      · exact absurd h.symm (hdisj_ac i1).2.2.1
      · exact absurd h.symm (hdisj_ac i1).2.2.2
    · exact absurd h.symm (hdisj_bc i2 i1)
    · exact congrArg (fun t => Sum.inr (Sum.inr t)) (hc_inj h)
  let codeNat : (t : ℕ) → t < 2 * k → Fin 4 ⊕ Fin (k - 1) ⊕ Fin (k - 3)
    | 0, _ => Sum.inr (Sum.inl ⟨0, by omega⟩)
    | 1, _ => Sum.inl 0
    | 2, _ => Sum.inl 1
    | 3, _ => Sum.inr (Sum.inl ⟨1, by omega⟩)
    | 4, _ => Sum.inl 2
    | 5, _ => Sum.inl 3
    | m + 6, hm =>
        if m % 2 = 0 then Sum.inr (Sum.inl ⟨m / 2 + 2, by omega⟩)
        else Sum.inr (Sum.inr ⟨m / 2, by omega⟩)
  let invCode : Fin 4 ⊕ Fin (k - 1) ⊕ Fin (k - 3) → ℕ
    | Sum.inl 0 => 1
    | Sum.inl 1 => 2
    | Sum.inl 2 => 4
    | Sum.inl 3 => 5
    | Sum.inr (Sum.inl i) => if i.val = 0 then 0 else if i.val = 1 then 3 else 2 * i.val + 2
    | Sum.inr (Sum.inr j) => 2 * j.val + 7
  have hleft : ∀ (t : ℕ) (ht : t < 2 * k), invCode (codeNat t ht) = t := by
    intro t ht
    rcases t with _ | _ | _ | _ | _ | _ | m
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · dsimp only [codeNat]
      have hmod := Nat.div_add_mod m 2
      have hm01 : m % 2 = 0 ∨ m % 2 = 1 := Nat.mod_two_eq_zero_or_one m
      split_ifs <;> simp only [invCode] <;> try split_ifs
      all_goals first | omega | (rcases hm01 with h0 | h1 <;> [exact absurd h0 ‹_›; linarith])
  let code : Fin (2 * k) → Fin 4 ⊕ Fin (k - 1) ⊕ Fin (k - 3) := fun t => codeNat t.val t.isLt
  have hcode_inj : Function.Injective code := by
    intro t1 t2 h
    have h1 := hleft t1.val t1.isLt
    have h2 := hleft t2.val t2.isLt
    exact Fin.ext (by rw [← h1, ← h2]; exact congrArg invCode h)
  let g : Fin (2 * k) → Fin n := fun t => eval (code t)
  have hg_inj : Function.Injective g := heval_inj.comp hcode_inj
  have hcode_congr : ∀ {a b : ℕ} (ha : a < 2 * k) (hb : b < 2 * k), a = b →
      codeNat a ha = codeNat b hb := by
    rintro a b ha hb rfl
    rfl
  refine not_isWheelFree_of_cycle_fn hk G v g hg_inj ?_ ?_ hfree
  · rintro ⟨iv, hiv⟩
    rcases iv with _ | _ | _ | _ | _ | _ | m
    · exact hvb _
    · exact hva.1
    · exact hva.2.1
    · exact hvb _
    · exact hva.2.2.1
    · exact hva.2.2.2
    · dsimp only [g, code, codeNat]
      split_ifs <;> [exact hvb _; exact hvc _]
  · rintro ⟨iv, hiv⟩
    dsimp only [g, code]
    rcases iv with _ | _ | _ | _ | _ | _ | m
    · have hj : (0 + 1) % (2 * k) = 1 := Nat.mod_eq_of_lt (by omega)
      rw [hcode_congr _ (by omega : 1 < 2 * k) hj]
      exact (hba _).1
    · have hj : (1 + 1) % (2 * k) = 2 := Nat.mod_eq_of_lt (by omega)
      rw [hcode_congr _ (by omega : 2 < 2 * k) hj]
      exact ha_adj.1
    · have hj : (2 + 1) % (2 * k) = 3 := Nat.mod_eq_of_lt (by omega)
      rw [hcode_congr _ (by omega : 3 < 2 * k) hj]
      exact (hba _).2.1.symm
    · have hj : (3 + 1) % (2 * k) = 4 := Nat.mod_eq_of_lt (by omega)
      rw [hcode_congr _ (by omega : 4 < 2 * k) hj]
      exact (hba _).2.2.1
    · have hj : (4 + 1) % (2 * k) = 5 := Nat.mod_eq_of_lt (by omega)
      rw [hcode_congr _ (by omega : 5 < 2 * k) hj]
      exact ha_adj.2
    · by_cases hk3 : k = 3
      · have hj : (5 + 1) % (2 * k) = 0 := by simp [hk3]
        rw [hcode_congr _ (by omega : 0 < 2 * k) hj]
        exact (hba _).2.2.2.symm
      · have hj : (5 + 1) % (2 * k) = 0 + 6 := Nat.mod_eq_of_lt (by omega)
        rw [hcode_congr _ (by omega : 0 + 6 < 2 * k) hj]
        have h02 : (0 : ℕ) % 2 = 0 := rfl
        dsimp only [codeNat]
        rw [if_pos h02]
        exact (hba _).2.2.2.symm
    · by_cases hm2 : m % 2 = 0
      · have hj : ((m + 6) + 1) % (2 * k) = (m + 1) + 6 := Nat.mod_eq_of_lt (by omega)
        rw [hcode_congr _ (by omega : (m + 1) + 6 < 2 * k) hj]
        have hm12 : (m + 1) % 2 ≠ 0 := by omega
        dsimp only [codeNat]
        rw [if_pos hm2, if_neg hm12]
        exact hbc _ _
      · by_cases hlast : (m + 6) + 1 = 2 * k
        · have hj : ((m + 6) + 1) % (2 * k) = 0 := by simp [hlast]
          rw [hcode_congr _ (by omega : 0 < 2 * k) hj]
          dsimp only [codeNat]
          rw [if_neg hm2]
          exact (hbc _ _).symm
        · have hj : ((m + 6) + 1) % (2 * k) = (m + 1) + 6 := Nat.mod_eq_of_lt (by omega)
          rw [hcode_congr _ (by omega : (m + 1) + 6 < 2 * k) hj]
          have hm12 : (m + 1) % 2 = 0 := by omega
          dsimp only [codeNat]
          rw [if_neg hm2, if_pos hm12]
          exact (hbc _ _).symm

lemma not_exists_star_P3_in_nbrs {n k d : ℕ} (hk : 3 ≤ k) (hd2 : 2 ≤ d) (hdk : d ≤ k - 1)
    (hk2d : k ≤ 2 * d) (G : SimpleGraph (Fin n)) (hfree : IsWheelFree k G) (v : Fin n)
    (b : Fin d → Fin n) (hb_inj : Function.Injective b)
    (x y z : Fin (k - d) → Fin n) (w : Fin (2 * d - k) → Fin n)
    (hvb : ∀ i, G.Adj v (b i))
    (hvx : ∀ i, G.Adj v (x i) ∧ G.Adj v (y i) ∧ G.Adj v (z i))
    (hvw : ∀ j, G.Adj v (w j))
    (hP3 : ∀ i, G.Adj (x i) (y i) ∧ G.Adj (y i) (z i))
    (hbp : ∀ i i', G.Adj (b i) (x i') ∧ G.Adj (b i) (y i') ∧ G.Adj (b i) (z i'))
    (hbw : ∀ i j, G.Adj (b i) (w j))
    (huniq_p : ∀ i i', i ≠ i' →
      x i ≠ x i' ∧ x i ≠ y i' ∧ x i ≠ z i' ∧
      y i ≠ x i' ∧ y i ≠ y i' ∧ y i ≠ z i' ∧
      z i ≠ x i' ∧ z i ≠ y i' ∧ z i ≠ z i')
    (hself_p : ∀ i, x i ≠ y i ∧ x i ≠ z i ∧ y i ≠ z i)
    (hwinj : Function.Injective w)
    (hpw : ∀ i j, x i ≠ w j ∧ y i ≠ w j ∧ z i ≠ w j)
    (hbp_ne : ∀ i i', b i ≠ x i' ∧ b i ≠ y i' ∧ b i ≠ z i')
    (hbw_ne : ∀ i j, b i ≠ w j) :
    False := by
  let eval : Fin (k - d) ⊕ Fin (k - d) ⊕ Fin (k - d) ⊕ Fin d ⊕ Fin (2 * d - k) → Fin n
    | Sum.inl i => x i
    | Sum.inr (Sum.inl i) => y i
    | Sum.inr (Sum.inr (Sum.inl i)) => z i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => b i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr j))) => w j
  have heval_inj : Function.Injective eval := by
    rintro (i1 | i1 | i1 | i1 | i1) (i2 | i2 | i2 | i2 | i2) h <;> simp only [eval] at h
    · by_cases hq : i1 = i2
      · subst hq; rfl
      · exact absurd h (huniq_p i1 i2 hq).1
    · by_cases hq : i1 = i2
      · subst hq; exact absurd h (hself_p i1).1
      · exact absurd h (huniq_p i1 i2 hq).2.1
    · by_cases hq : i1 = i2
      · subst hq; exact absurd h (hself_p i1).2.1
      · exact absurd h (huniq_p i1 i2 hq).2.2.1
    · exact absurd h.symm (hbp_ne i2 i1).1
    · exact absurd h (hpw i1 i2).1
    · by_cases hq : i1 = i2
      · subst hq; exact absurd h.symm (hself_p i1).1
      · exact absurd h (huniq_p i1 i2 hq).2.2.2.1
    · by_cases hq : i1 = i2
      · subst hq; rfl
      · exact absurd h (huniq_p i1 i2 hq).2.2.2.2.1
    · by_cases hq : i1 = i2
      · subst hq; exact absurd h (hself_p i1).2.2
      · exact absurd h (huniq_p i1 i2 hq).2.2.2.2.2.1
    · exact absurd h.symm (hbp_ne i2 i1).2.1
    · exact absurd h (hpw i1 i2).2.1
    · by_cases hq : i1 = i2
      · subst hq; exact absurd h.symm (hself_p i1).2.1
      · exact absurd h (huniq_p i1 i2 hq).2.2.2.2.2.2.1
    · by_cases hq : i1 = i2
      · subst hq; exact absurd h.symm (hself_p i1).2.2
      · exact absurd h (huniq_p i1 i2 hq).2.2.2.2.2.2.2.1
    · by_cases hq : i1 = i2
      · subst hq; rfl
      · exact absurd h (huniq_p i1 i2 hq).2.2.2.2.2.2.2.2
    · exact absurd h.symm (hbp_ne i2 i1).2.2
    · exact absurd h (hpw i1 i2).2.2
    · exact absurd h (hbp_ne i1 i2).1
    · exact absurd h (hbp_ne i1 i2).2.1
    · exact absurd h (hbp_ne i1 i2).2.2
    · exact congrArg (fun t => Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))) (hb_inj h)
    · exact absurd h (hbw_ne i1 i2)
    · exact absurd h.symm (hpw i2 i1).1
    · exact absurd h.symm (hpw i2 i1).2.1
    · exact absurd h.symm (hpw i2 i1).2.2
    · exact absurd h.symm (hbw_ne i2 i1)
    · exact congrArg (fun t => Sum.inr (Sum.inr (Sum.inr (Sum.inr t)))) (hwinj h)
  let codeNat : (t : ℕ) → t < 2 * k →
      Fin (k - d) ⊕ Fin (k - d) ⊕ Fin (k - d) ⊕ Fin d ⊕ Fin (2 * d - k) := fun t ht =>
    if ht4 : t < 4 * (k - d) then
      if t % 4 = 0 then Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨t / 4, by omega⟩)))
      else if t % 4 = 1 then Sum.inl ⟨t / 4, by omega⟩
      else if t % 4 = 2 then Sum.inr (Sum.inl ⟨t / 4, by omega⟩)
      else Sum.inr (Sum.inr (Sum.inl ⟨t / 4, by omega⟩))
    else
      if (t - 4 * (k - d)) % 2 = 0 then
        Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(k - d) + (t - 4 * (k - d)) / 2, by omega⟩)))
      else Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨(t - 4 * (k - d)) / 2, by omega⟩)))
  let invCode : Fin (k - d) ⊕ Fin (k - d) ⊕ Fin (k - d) ⊕ Fin d ⊕ Fin (2 * d - k) → ℕ
    | Sum.inl q => 4 * q.val + 1
    | Sum.inr (Sum.inl q) => 4 * q.val + 2
    | Sum.inr (Sum.inr (Sum.inl q)) => 4 * q.val + 3
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) =>
        if i.val < k - d then 4 * i.val else 4 * (k - d) + 2 * (i.val - (k - d))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr j))) => 4 * (k - d) + 2 * j.val + 1
  have hleft : ∀ (t : ℕ) (ht : t < 2 * k), invCode (codeNat t ht) = t := by
    intro t ht
    have h4 := Nat.div_add_mod t 4
    have h2 := Nat.div_add_mod (t - 4 * (k - d)) 2
    dsimp only [codeNat]
    split_ifs <;> simp only [invCode] <;> try split_ifs
    all_goals first | omega |
      (have : t % 4 = 0 := by omega; linarith) |
      (have : t % 4 = 1 := by omega; linarith) |
      (have : t % 4 = 2 := by omega; linarith) |
      (have : t % 4 = 3 := by omega; linarith) |
      (have : (t - 4 * (k - d)) % 2 = 0 := by omega; linarith) |
      (have : (t - 4 * (k - d)) % 2 = 1 := by omega; linarith)
  let code : Fin (2 * k) →
      Fin (k - d) ⊕ Fin (k - d) ⊕ Fin (k - d) ⊕ Fin d ⊕ Fin (2 * d - k) :=
    fun t => codeNat t.val t.isLt
  have hcode_inj : Function.Injective code := by
    intro t1 t2 h
    have h1 := hleft t1.val t1.isLt
    have h2 := hleft t2.val t2.isLt
    exact Fin.ext (by rw [← h1, ← h2]; exact congrArg invCode h)
  let g : Fin (2 * k) → Fin n := fun t => eval (code t)
  have hg_inj : Function.Injective g := heval_inj.comp hcode_inj
  refine not_isWheelFree_of_cycle_fn hk G v g hg_inj ?_ ?_ hfree
  · intro i
    dsimp only [g, code, codeNat]
    split_ifs <;> simp only [eval]
    · exact hvb _
    · exact (hvx _).1
    · exact (hvx _).2.1
    · exact (hvx _).2.2
    · exact hvb _
    · exact hvw _
  · rintro ⟨iv, hiv⟩
    let jv := (iv + 1) % (2 * k)
    have hjv : jv < 2 * k := Nat.mod_lt _ (by omega)
    show G.Adj (eval (codeNat iv hiv)) (eval (codeNat jv hjv))
    by_cases hi : iv < 4 * (k - d)
    · have hm4 : iv % 4 = 0 ∨ iv % 4 = 1 ∨ iv % 4 = 2 ∨ iv % 4 = 3 := by omega
      rcases hm4 with hr | hr | hr | hr
      · have hj_eq : jv = iv + 1 := Nat.mod_eq_of_lt (by omega)
        have hj4 : jv < 4 * (k - d) := by omega
        have hjr0 : jv % 4 ≠ 0 := by omega
        have hjr1 : jv % 4 = 1 := by omega
        dsimp only [codeNat]
        rw [dif_pos hi, if_pos hr, dif_pos hj4, if_neg hjr0, if_pos hjr1]
        exact (hbp _ _).1
      · have hj_eq : jv = iv + 1 := Nat.mod_eq_of_lt (by omega)
        have hj4 : jv < 4 * (k - d) := by omega
        have hjr0 : jv % 4 ≠ 0 := by omega
        have hjr1 : jv % 4 ≠ 1 := by omega
        have hjr2 : jv % 4 = 2 := by omega
        dsimp only [codeNat]
        rw [dif_pos hi, if_neg (by omega : iv % 4 ≠ 0), if_pos hr,
          dif_pos hj4, if_neg hjr0, if_neg hjr1, if_pos hjr2]
        have hq : (⟨iv / 4, by omega⟩ : Fin (k - d)) = ⟨jv / 4, by omega⟩ :=
          Fin.ext (by dsimp only; rw [hj_eq]; omega)
        simp only [eval, hq]
        exact (hP3 _).1
      · have hj_eq : jv = iv + 1 := Nat.mod_eq_of_lt (by omega)
        have hj4 : jv < 4 * (k - d) := by omega
        have hjr0 : jv % 4 ≠ 0 := by omega
        have hjr1 : jv % 4 ≠ 1 := by omega
        have hjr2 : jv % 4 ≠ 2 := by omega
        dsimp only [codeNat]
        rw [dif_pos hi, if_neg (by omega : iv % 4 ≠ 0), if_neg (by omega : iv % 4 ≠ 1),
          if_pos hr, dif_pos hj4, if_neg hjr0, if_neg hjr1, if_neg hjr2]
        have hq : (⟨iv / 4, by omega⟩ : Fin (k - d)) = ⟨jv / 4, by omega⟩ :=
          Fin.ext (by dsimp only; rw [hj_eq]; omega)
        simp only [eval, hq]
        exact (hP3 _).2
      · have hr0 : iv % 4 ≠ 0 := by omega
        have hr1 : iv % 4 ≠ 1 := by omega
        have hr2 : iv % 4 ≠ 2 := by omega
        by_cases hlast : iv + 1 = 2 * k
        · have hj_eq : jv = 0 := by simp [jv, hlast]
          have hj4 : jv < 4 * (k - d) := by omega
          have hjr0 : jv % 4 = 0 := by omega
          dsimp only [codeNat]
          rw [dif_pos hi, if_neg hr0, if_neg hr1, if_neg hr2, dif_pos hj4, if_pos hjr0]
          exact (hbp _ _).2.2.symm
        · have hj_eq : jv = iv + 1 := Nat.mod_eq_of_lt (by omega)
          by_cases hj4 : jv < 4 * (k - d)
          · have hjr0 : jv % 4 = 0 := by omega
            dsimp only [codeNat]
            rw [dif_pos hi, if_neg hr0, if_neg hr1, if_neg hr2, dif_pos hj4, if_pos hjr0]
            exact (hbp _ _).2.2.symm
          · have hjr0 : (jv - 4 * (k - d)) % 2 = 0 := by omega
            dsimp only [codeNat]
            rw [dif_pos hi, if_neg hr0, if_neg hr1, if_neg hr2, dif_neg hj4, if_pos hjr0]
            exact (hbp _ _).2.2.symm
    · have hm2 : (iv - 4 * (k - d)) % 2 = 0 ∨ (iv - 4 * (k - d)) % 2 = 1 := by omega
      rcases hm2 with hr | hr
      · have hj_eq : jv = iv + 1 := Nat.mod_eq_of_lt (by omega)
        have hj4 : ¬ (jv < 4 * (k - d)) := by omega
        have hjr : (jv - 4 * (k - d)) % 2 ≠ 0 := by omega
        dsimp only [codeNat]
        rw [dif_neg hi, if_pos hr, dif_neg hj4, if_neg hjr]
        exact hbw _ _
      · have hr0 : (iv - 4 * (k - d)) % 2 ≠ 0 := by omega
        by_cases hlast : iv + 1 = 2 * k
        · have hj_eq : jv = 0 := by simp [jv, hlast]
          have hj4 : jv < 4 * (k - d) := by omega
          have hjr0 : jv % 4 = 0 := by omega
          dsimp only [codeNat]
          rw [dif_neg hi, if_neg hr0, dif_pos hj4, if_pos hjr0]
          exact (hbw _ _).symm
        · have hj_eq : jv = iv + 1 := Nat.mod_eq_of_lt (by omega)
          have hj4 : ¬ (jv < 4 * (k - d)) := by omega
          have hjr0 : (jv - 4 * (k - d)) % 2 = 0 := by omega
          dsimp only [codeNat]
          rw [dif_neg hi, if_neg hr0, dif_neg hj4, if_pos hjr0]
          exact (hbw _ _).symm

/-! ### Section 2: Elementary Kovari-Sos-Turan for K_{k,k}-free graphs -/

lemma choose_ge_div_pow {d k : ℕ} (_hk : 1 ≤ k) (hdk : k ≤ d) :
    (d : ℝ) ^ k ≤ (k : ℝ) ^ k * (d.choose k : ℝ) := by
  have h1 : d.descFactorial k = k.factorial * d.choose k := Nat.descFactorial_eq_factorial_mul_choose d k
  have h2 : d ^ k * k.factorial ≤ k ^ k * d.descFactorial k := by
    have hprod : ∀ m : ℕ, m ≤ k → d ^ m * (∏ i ∈ Finset.range m, (k - i)) ≤
        k ^ m * (∏ i ∈ Finset.range m, (d - i)) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, pow_succ, Finset.prod_range_succ, Finset.prod_range_succ]
        have hih := ih (by omega)
        have hterm : d * (k - m) ≤ k * (d - m) := by
          have : m < k := hm
          nlinarith [Nat.sub_add_cancel (by omega : m ≤ k), Nat.sub_add_cancel (by omega : m ≤ d)]
        calc
          (d ^ m * d) * ((∏ i ∈ Finset.range m, (k - i)) * (k - m))
            = (d ^ m * ∏ i ∈ Finset.range m, (k - i)) * (d * (k - m)) := by ring
          _ ≤ (k ^ m * ∏ i ∈ Finset.range m, (d - i)) * (k * (d - m)) :=
            Nat.mul_le_mul hih hterm
          _ = (k ^ m * k) * ((∏ i ∈ Finset.range m, (d - i)) * (d - m)) := by ring
    have hp := hprod k le_rfl
    have hf1 : ∏ i ∈ Finset.range k, (k - i) = k.factorial := by
      rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]
    have hf2 : ∏ i ∈ Finset.range k, (d - i) = d.descFactorial k :=
      (Nat.descFactorial_eq_prod_range d k).symm
    rwa [hf1, hf2] at hp
  have h3 : d ^ k * k.factorial ≤ k ^ k * (k.factorial * d.choose k) := by
    rwa [← h1]
  have hfpos : 0 < k.factorial := Nat.factorial_pos k
  have h4 : d ^ k ≤ k ^ k * d.choose k := by
    have h3' : d ^ k * k.factorial ≤ (k ^ k * d.choose k) * k.factorial := by linarith
    exact Nat.le_of_mul_le_mul_right h3' hfpos
  exact_mod_cast h4

lemma kst_sum_choose {n k : ℕ} (hk : 1 ≤ k) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U W : Finset (Fin n))
    (hno : ∀ S ⊆ U, S.card = k → ∀ T ⊆ W, T.card = k → Disjoint S T →
      ∃ u ∈ S, ∃ w ∈ T, ¬ G.Adj u w) :
    ∑ u ∈ U, (W.filter (fun w => G.Adj u w)).card.choose k ≤ (k - 1) * W.card.choose k := by
  classical
  have hdouble : ∑ u ∈ U, (W.filter (fun w => G.Adj u w)).card.choose k =
      ∑ T ∈ W.powersetCard k, (U.filter (fun u => ∀ w ∈ T, G.Adj u w)).card := by
    calc
      ∑ u ∈ U, (W.filter (fun w => G.Adj u w)).card.choose k
        = ∑ u ∈ U, ((W.filter (fun w => G.Adj u w)).powersetCard k).card :=
            Finset.sum_congr rfl (fun u _ => (Finset.card_powersetCard _ _).symm)
      _ = ∑ u ∈ U, ∑ T ∈ W.powersetCard k, (if ∀ w ∈ T, G.Adj u w then 1 else 0) := by
            refine Finset.sum_congr rfl (fun u _ => ?_)
            rw [Finset.card_eq_sum_ones]
            symm
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext T
            simp only [Finset.mem_filter, Finset.mem_powersetCard]
            exact ⟨fun ⟨⟨hTW, hTc⟩, hadj⟩ =>
                ⟨fun w hw => Finset.mem_filter.mpr ⟨hTW hw, hadj w hw⟩, hTc⟩,
              fun ⟨hsub, hTc⟩ =>
                ⟨⟨fun w hw => (Finset.mem_filter.mp (hsub hw)).1, hTc⟩,
                  fun w hw => (Finset.mem_filter.mp (hsub hw)).2⟩⟩
      _ = ∑ T ∈ W.powersetCard k, ∑ u ∈ U, (if ∀ w ∈ T, G.Adj u w then 1 else 0) :=
            Finset.sum_comm
      _ = ∑ T ∈ W.powersetCard k, (U.filter (fun u => ∀ w ∈ T, G.Adj u w)).card := by
            refine Finset.sum_congr rfl (fun T _ => ?_)
            rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
  rw [hdouble]
  calc
    ∑ T ∈ W.powersetCard k, (U.filter (fun u => ∀ w ∈ T, G.Adj u w)).card
      ≤ ∑ T ∈ W.powersetCard k, (k - 1) := by
        refine Finset.sum_le_sum (fun T hT => ?_)
        rw [Finset.mem_powersetCard] at hT
        by_contra hlt
        push Not at hlt
        obtain ⟨S, hSU, hSc⟩ := Finset.exists_subset_card_eq (by omega : k ≤ (U.filter (fun u => ∀ w ∈ T, G.Adj u w)).card)
        have hSU' : S ⊆ U := hSU.trans (Finset.filter_subset _ _)
        have hadj : ∀ u ∈ S, ∀ w ∈ T, G.Adj u w := fun u hu w hw =>
          (Finset.mem_filter.mp (hSU hu)).2 w hw
        have hdisj : Disjoint S T := by
          rw [Finset.disjoint_left]
          intro u huS huT
          exact G.loopless.irrefl u (hadj u huS u huT)
        obtain ⟨u, huS, w, hwT, hno_adj⟩ := hno S hSU' hSc T hT.1 hT.2 hdisj
        exact hno_adj (hadj u huS w hwT)
    _ = (W.powersetCard k).card * (k - 1) := Finset.sum_const _
    _ = (k - 1) * W.card.choose k := by rw [Finset.card_powersetCard, mul_comm]

lemma kst_edge_pow_bound {n k : ℕ} (hk : 1 ≤ k) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U W : Finset (Fin n))
    (hno : ∀ S ⊆ U, S.card = k → ∀ T ⊆ W, T.card = k → Disjoint S T →
      ∃ u ∈ S, ∃ w ∈ T, ¬ G.Adj u w) :
    ∃ E₁ E₂ : ℝ, 0 ≤ E₁ ∧ 0 ≤ E₂ ∧
      (∑ u ∈ U, ((W.filter (fun w => G.Adj u w)).card : ℝ)) = E₁ + E₂ ∧
      E₁ ≤ (k - 1 : ℝ) * (U.card : ℝ) ∧
      E₂ ^ k ≤ (k : ℝ) ^ k * (U.card : ℝ) ^ (k - 1) * (W.card : ℝ) ^ k := by
  let U₁ := U.filter (fun u => (W.filter (fun w => G.Adj u w)).card < k)
  let U₂ := U.filter (fun u => k ≤ (W.filter (fun w => G.Adj u w)).card)
  refine ⟨∑ u ∈ U₁, ((W.filter (fun w => G.Adj u w)).card : ℝ),
    ∑ u ∈ U₂, ((W.filter (fun w => G.Adj u w)).card : ℝ), ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  · exact Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  · have hunion : U₁ ∪ U₂ = U := by
      ext u
      dsimp only [U₁, U₂]
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hlt : (W.filter (fun w => G.Adj u w)).card < k
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h, Nat.le_of_not_lt hlt⟩
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)), hunion]
  · calc
      ∑ u ∈ U₁, ((W.filter (fun w => G.Adj u w)).card : ℝ)
        ≤ ∑ u ∈ U₁, (k - 1 : ℝ) := by
          refine Finset.sum_le_sum (fun u hu => ?_)
          have hlt := (Finset.mem_filter.mp hu).2
          have : ((W.filter (fun w => G.Adj u w)).card : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.le_pred_of_lt hlt
          rwa [Nat.cast_sub hk, Nat.cast_one] at this
      _ = (U₁.card : ℝ) * (k - 1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (U.card : ℝ) * (k - 1 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _))
            (sub_nonneg.mpr (by exact_mod_cast hk))
      _ = (k - 1 : ℝ) * (U.card : ℝ) := by ring
  · have hkpos : 1 ≤ k := hk
    obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hpow := pow_sum_le_card_mul_sum_pow (s := U₂)
      (f := fun u => ((W.filter (fun w => G.Adj u w)).card : ℝ))
      (fun _ _ => Nat.cast_nonneg _) m
    rw [← hm] at hpow
    have hU₂ : (U₂.card : ℝ) ^ m ≤ (U.card : ℝ) ^ (k - 1) := by
      have hm_eq : m = k - 1 := by omega
      rw [hm_eq]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) _
    have hsum_ch : ∑ u ∈ U₂, ((W.filter (fun w => G.Adj u w)).card : ℝ) ^ k ≤
        (k : ℝ) ^ k * ∑ u ∈ U₂, ((W.filter (fun w => G.Adj u w)).card.choose k : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun u hu => ?_)
      exact choose_ge_div_pow hk (Finset.mem_filter.mp hu).2
    have hkst : ∑ u ∈ U₂, ((W.filter (fun w => G.Adj u w)).card.choose k : ℝ) ≤
        ((k - 1) * W.card.choose k : ℕ) := by
      have h1 : ∑ u ∈ U₂, (W.filter (fun w => G.Adj u w)).card.choose k ≤
          ∑ u ∈ U, (W.filter (fun w => G.Adj u w)).card.choose k :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      have h2 := kst_sum_choose hk G U W hno
      exact_mod_cast h1.trans h2
    have hWch : (((k - 1) * W.card.choose k : ℕ) : ℝ) ≤ (W.card : ℝ) ^ k := by
      have hch1 : W.card.choose k * k.factorial ≤ W.card ^ k := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow W.card k
      have hk_le : k - 1 ≤ k.factorial := by
        calc
          k - 1 ≤ k := Nat.sub_le _ _
          _ ≤ k.factorial := Nat.self_le_factorial k
      have hnat : (k - 1) * W.card.choose k ≤ W.card ^ k := by
        calc
          (k - 1) * W.card.choose k ≤ k.factorial * W.card.choose k :=
            Nat.mul_le_mul_right _ hk_le
          _ = W.card.choose k * k.factorial := mul_comm _ _
          _ ≤ W.card ^ k := hch1
      exact_mod_cast hnat
    have hsum_nn : 0 ≤ ∑ u ∈ U₂, ((W.filter (fun w => G.Adj u w)).card : ℝ) ^ k :=
      Finset.sum_nonneg (fun _ _ => pow_nonneg (Nat.cast_nonneg _) _)
    have hrhs_le : ∑ u ∈ U₂, ((W.filter (fun w => G.Adj u w)).card : ℝ) ^ k ≤
        (k : ℝ) ^ k * (W.card : ℝ) ^ k :=
      hsum_ch.trans (mul_le_mul_of_nonneg_left (hkst.trans hWch) (pow_nonneg (Nat.cast_nonneg _) _))
    calc
      (∑ u ∈ U₂, ((W.filter (fun w => G.Adj u w)).card : ℝ)) ^ k
        ≤ (U₂.card : ℝ) ^ m * ∑ u ∈ U₂, ((W.filter (fun w => G.Adj u w)).card : ℝ) ^ k := hpow
      _ ≤ (U.card : ℝ) ^ (k - 1) * ((k : ℝ) ^ k * (W.card : ℝ) ^ k) :=
          mul_le_mul hU₂ hrhs_le hsum_nn (pow_nonneg (Nat.cast_nonneg _) _)
      _ = (k : ℝ) ^ k * (U.card : ℝ) ^ (k - 1) * (W.card : ℝ) ^ k := by ring

/-! ### Section 3: Spectral radius and nonnegative eigenvectors -/

lemma quadForm_dec_congr {V : Type*} [Fintype V] (G : SimpleGraph V) (x : V → ℝ)
    (d1 d2 : DecidableRel G.Adj) :
    dotProduct x ((@SimpleGraph.adjMatrix ℝ V G d1 _ _).mulVec x) =
      dotProduct x ((@SimpleGraph.adjMatrix ℝ V G d2 _ _).mulVec x) := by
  simp only [dotProduct, Matrix.mulVec, SimpleGraph.adjMatrix_apply]
  refine Finset.sum_congr rfl (fun u _ => congrArg (x u * ·) (Finset.sum_congr rfl (fun v _ => ?_)))
  split_ifs <;> rfl

lemma quadForm_adjMatrix_eq {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → ℝ) :
    dotProduct x ((G.adjMatrix ℝ).mulVec x) =
      ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
  simp only [dotProduct, Matrix.mulVec, SimpleGraph.adjMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
  split_ifs <;> ring

lemma abs_quadForm_le {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → ℝ) :
    |dotProduct x ((G.adjMatrix ℝ).mulVec x)| ≤
      dotProduct (fun v => |x v|) ((G.adjMatrix ℝ).mulVec (fun v => |x v|)) := by
  rw [quadForm_adjMatrix_eq, quadForm_adjMatrix_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun u _ => ?_))
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun v _ => ?_))
  split_ifs with h
  · rw [abs_mul]
  · simp

lemma spectralRadius_bddAbove {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    BddAbove {a : ℝ | ∃ x : V → ℝ, (∑ v : V, x v ^ 2) = 1 ∧
      a = dotProduct x ((G.adjMatrix ℝ).mulVec x)} := by
  refine ⟨(Fintype.card V : ℝ), ?_⟩
  rintro a ⟨x, hx, rfl⟩
  rw [quadForm_adjMatrix_eq]
  calc
    ∑ u : V, ∑ v : V, (if G.Adj u v then x u * x v else 0)
      ≤ ∑ u : V, ∑ v : V, (x u ^ 2 + x v ^ 2) / 2 := by
        refine Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => ?_))
        split_ifs
        · nlinarith [sq_nonneg (x u - x v)]
        · exact div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)
    _ = (Fintype.card V : ℝ) * (∑ u : V, x u ^ 2) := by
        simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
        ring
    _ = Fintype.card V := by rw [hx, mul_one]

lemma rayleigh_le_spectralRadius {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → ℝ) (hx : 0 < ∑ v : V, x v ^ 2) :
    dotProduct x ((G.adjMatrix ℝ).mulVec x) ≤
      OMA.S_arxiv_2609_13666.spectralRadius G * ∑ v : V, x v ^ 2 := by
  let s := ∑ v : V, x v ^ 2
  let y : V → ℝ := fun v => x v / Real.sqrt s
  have hs : 0 < s := hx
  have hy : ∑ v : V, y v ^ 2 = 1 := by
    simp only [y, div_pow, Real.sq_sqrt (le_of_lt hs), ← Finset.sum_div]
    exact div_self (ne_of_gt hs)
  have hle : dotProduct y ((G.adjMatrix ℝ).mulVec y) ≤
      OMA.S_arxiv_2609_13666.spectralRadius G := by
    unfold OMA.S_arxiv_2609_13666.spectralRadius
    refine le_csSup (by convert @spectralRadius_bddAbove V _ G (Classical.decRel G.Adj)) ⟨y, hy, ?_⟩
    exact quadForm_dec_congr G y _ _
  have hscale : dotProduct y ((G.adjMatrix ℝ).mulVec y) =
      dotProduct x ((G.adjMatrix ℝ).mulVec x) / s := by
    simp only [y, dotProduct, Matrix.mulVec]
    have : ∀ u : V, (x u / Real.sqrt s) * ∑ v : V, (G.adjMatrix ℝ) u v * (x v / Real.sqrt s) =
        (x u * ∑ v : V, (G.adjMatrix ℝ) u v * x v) / s := by
      intro u
      simp_rw [mul_div_assoc', ← Finset.sum_div, div_mul_div_comm, Real.mul_self_sqrt (le_of_lt hs)]
    simp_rw [this, ← Finset.sum_div]
  rw [hscale, div_le_iff₀ hs] at hle
  exact hle

lemma dotProduct_le_spectralRadius_of_norm_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → ℝ) (hx : ∑ v : V, x v ^ 2 = 1) :
    dotProduct x ((G.adjMatrix ℝ).mulVec x) ≤ OMA.S_arxiv_2609_13666.spectralRadius G := by
  have h := rayleigh_le_spectralRadius G x (by rw [hx]; norm_num)
  rwa [hx, mul_one] at h

lemma spectralRadius_nonneg {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    0 ≤ OMA.S_arxiv_2609_13666.spectralRadius G := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let x : V → ℝ := Pi.single v₀ 1
  have hx : ∑ v : V, x v ^ 2 = 1 := by
    rw [Fintype.sum_eq_single v₀ (fun v hv => by simp [x, Pi.single_eq_of_ne hv])]
    simp [x]
  have h0 : dotProduct x ((G.adjMatrix ℝ).mulVec x) = 0 := by
    rw [quadForm_adjMatrix_eq, Fintype.sum_eq_single v₀ (fun u hu => by
      refine Finset.sum_eq_zero (fun v _ => ?_)
      split_ifs <;> simp [x, Pi.single_eq_of_ne hu])]
    rw [Fintype.sum_eq_single v₀ (fun v hv => by split_ifs <;> simp [x, Pi.single_eq_of_ne hv])]
    simp [x]
  have hle := dotProduct_le_spectralRadius_of_norm_one G x hx
  linarith

lemma spectralRadius_mono {V : Type*} [Fintype V] {H G : SimpleGraph V} (hHG : H ≤ G)
    [Nonempty V] :
    OMA.S_arxiv_2609_13666.spectralRadius H ≤ OMA.S_arxiv_2609_13666.spectralRadius G := by
  classical
  conv_lhs => unfold OMA.S_arxiv_2609_13666.spectralRadius
  refine csSup_le ?_ ?_
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    refine ⟨_, ⟨Pi.single v₀ 1, ?_, rfl⟩⟩
    rw [Fintype.sum_eq_single v₀ (fun v hv => by simp [Pi.single_eq_of_ne hv])]
    simp
  · rintro a ⟨x, hx, rfl⟩
    rw [quadForm_dec_congr H x _ (Classical.decRel H.Adj)]
    let y : V → ℝ := fun v => |x v|
    have hy : ∑ v : V, y v ^ 2 = 1 := by simpa [y, sq_abs] using hx
    have h1 : dotProduct x ((H.adjMatrix ℝ).mulVec x) ≤
        dotProduct y ((H.adjMatrix ℝ).mulVec y) :=
      (le_abs_self _).trans (abs_quadForm_le H x)
    have h2 : dotProduct y ((H.adjMatrix ℝ).mulVec y) ≤
        dotProduct y ((G.adjMatrix ℝ).mulVec y) := by
      rw [quadForm_adjMatrix_eq, quadForm_adjMatrix_eq]
      refine Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => ?_))
      split_ifs with hH hG hG
      · rfl
      · exact absurd (hHG hH) hG
      · exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
      · rfl
    exact h1.trans (h2.trans (dotProduct_le_spectralRadius_of_norm_one G y hy))

lemma spectralRadius_eq_of_pos_eigvec {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) (lam : ℝ)
    (hx_pos : ∀ v, 0 < x v)
    (hx_eig : (G.adjMatrix ℝ).mulVec x = lam • x) :
    OMA.S_arxiv_2609_13666.spectralRadius G = lam := by
  classical
  have hx_norm_pos : 0 < ∑ v : V, x v ^ 2 :=
    Finset.sum_pos (fun v _ => sq_pos_of_pos (hx_pos v)) Finset.univ_nonempty
  have hlower : lam ≤ OMA.S_arxiv_2609_13666.spectralRadius G := by
    have h := rayleigh_le_spectralRadius G x hx_norm_pos
    have hdot : dotProduct x ((G.adjMatrix ℝ).mulVec x) = lam * ∑ v : V, x v ^ 2 := by
      rw [hx_eig, dotProduct_smul, smul_eq_mul]
      congr 1
      simp [dotProduct, sq]
    rw [hdot] at h
    exact le_of_mul_le_mul_right h hx_norm_pos
  have hupper : OMA.S_arxiv_2609_13666.spectralRadius G ≤ lam := by
    unfold OMA.S_arxiv_2609_13666.spectralRadius
    refine csSup_le ?_ ?_
    · obtain ⟨v₀⟩ := ‹Nonempty V›
      refine ⟨_, ⟨Pi.single v₀ 1, ?_, rfl⟩⟩
      rw [Fintype.sum_eq_single v₀ (fun v hv => by simp [Pi.single_eq_of_ne hv])]
      simp
    · rintro a ⟨y, hy, rfl⟩
      rw [quadForm_dec_congr G y _ ‹DecidableRel G.Adj›]
      have hlam_sum : lam * ∑ u : V, y u ^ 2 =
          ∑ u : V, ∑ v : V, if G.Adj u v then (x v / x u) * y u ^ 2 else 0 := by
        have hcol : ∀ u : V, lam * x u = ∑ v : V, if G.Adj u v then x v else 0 := by
          intro u
          have := congrFun hx_eig u
          simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Pi.smul_apply, smul_eq_mul,
            ite_mul, one_mul, zero_mul] at this
          exact this.symm
        calc
          lam * ∑ u : V, y u ^ 2
            = ∑ u : V, (lam * x u) * (y u ^ 2 / x u) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun u _ => ?_)
              have hx0 : x u ≠ 0 := ne_of_gt (hx_pos u)
              field_simp
          _ = ∑ u : V, (∑ v : V, if G.Adj u v then x v else 0) * (y u ^ 2 / x u) := by
              refine Finset.sum_congr rfl (fun u _ => by rw [hcol u])
          _ = ∑ u : V, ∑ v : V, if G.Adj u v then (x v / x u) * y u ^ 2 else 0 := by
              refine Finset.sum_congr rfl (fun u _ => ?_)
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl (fun v _ => ?_)
              split_ifs <;> ring
      have hsym : ∑ u : V, ∑ v : V, (if G.Adj u v then (x v / x u) * y u ^ 2 else 0) =
          ∑ u : V, ∑ v : V, if G.Adj u v then (x u / x v) * y v ^ 2 else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun u _ => ?_))
        by_cases huv : G.Adj u v
        · simp [huv, huv.symm]
        · have hvu : ¬ G.Adj v u := fun h => huv h.symm
          simp [huv, hvu]
      have hdiff : 2 * (lam - dotProduct y ((G.adjMatrix ℝ).mulVec y)) =
          ∑ u : V, ∑ v : V, if G.Adj u v then
            x u * x v * (y u / x u - y v / x v) ^ 2 else 0 := by
        have h1 : lam = ∑ u : V, ∑ v : V, if G.Adj u v then (x v / x u) * y u ^ 2 else 0 := by
          rw [← hlam_sum, hy, mul_one]
        rw [quadForm_adjMatrix_eq]
        calc
          2 * (lam - ∑ u : V, ∑ v : V, if G.Adj u v then y u * y v else 0)
            = (∑ u : V, ∑ v : V, if G.Adj u v then (x v / x u) * y u ^ 2 else 0) +
              (∑ u : V, ∑ v : V, if G.Adj u v then (x u / x v) * y v ^ 2 else 0) -
              2 * ∑ u : V, ∑ v : V, if G.Adj u v then y u * y v else 0 := by
                conv_lhs => rw [h1]; rw [two_mul]
                nth_rw 2 [hsym]
                ring
          _ = ∑ u : V, ∑ v : V, if G.Adj u v then
                ((x v / x u) * y u ^ 2 + (x u / x v) * y v ^ 2 - 2 * (y u * y v)) else 0 := by
                simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
                split_ifs <;> ring
          _ = ∑ u : V, ∑ v : V, if G.Adj u v then
                x u * x v * (y u / x u - y v / x v) ^ 2 else 0 := by
                refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
                split_ifs
                · have hxu : x u ≠ 0 := ne_of_gt (hx_pos u)
                  have hxv : x v ≠ 0 := ne_of_gt (hx_pos v)
                  field_simp
                  ring
                · rfl
      have hnn : 0 ≤ 2 * (lam - dotProduct y ((G.adjMatrix ℝ).mulVec y)) := by
        rw [hdiff]
        refine Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun v _ => ?_))
        split_ifs
        · exact mul_nonneg (mul_nonneg (le_of_lt (hx_pos u)) (le_of_lt (hx_pos v))) (sq_nonneg _)
        · exact le_rfl
      linarith
  exact le_antisymm hupper hlower

lemma isHermitian_adjMatrix {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix ℝ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact G.transpose_adjMatrix

lemma exists_nonneg_eigvec {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∃ x : Fin n → ℝ, (∀ v, 0 ≤ x v) ∧ (∑ v : Fin n, x v ^ 2 = 1) ∧
      (G.adjMatrix ℝ).mulVec x = OMA.S_arxiv_2609_13666.spectralRadius G • x := by
  let A := G.adjMatrix ℝ
  have hA : A.IsHermitian := isHermitian_adjMatrix G
  let U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
  have hUU : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hUtU : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
    have h := hA.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using h
  have hquad_diag : ∀ y : Fin n → ℝ,
      dotProduct y (A.mulVec y) = ∑ j : Fin n, hA.eigenvalues j * (Uᵀ.mulVec y j) ^ 2 ∧
      ∑ v : Fin n, y v ^ 2 = ∑ j : Fin n, (Uᵀ.mulVec y j) ^ 2 ∧
      dotProduct (A.mulVec y) (A.mulVec y) =
        ∑ j : Fin n, hA.eigenvalues j ^ 2 * (Uᵀ.mulVec y j) ^ 2 := by
    intro y
    let c := Uᵀ.mulVec y
    have hnorm : ∑ v : Fin n, y v ^ 2 = ∑ j : Fin n, c j ^ 2 := by
      have hdot : dotProduct c c = dotProduct y y := by
        calc
          dotProduct c c = dotProduct (Uᵀ.mulVec y) (Uᵀ.mulVec y) := rfl
          _ = dotProduct y (U.mulVec (Uᵀ.mulVec y)) := by
              rw [Matrix.mulVec_transpose U y, ← Matrix.dotProduct_mulVec]
          _ = dotProduct y ((U * Uᵀ).mulVec y) := by rw [Matrix.mulVec_mulVec]
          _ = dotProduct y y := by rw [hUU, Matrix.one_mulVec]
      simpa [dotProduct, sq] using hdot.symm
    have hq : dotProduct y (A.mulVec y) = ∑ j : Fin n, hA.eigenvalues j * c j ^ 2 := by
      calc
        dotProduct y (A.mulVec y)
          = dotProduct y ((U * Matrix.diagonal hA.eigenvalues * Uᵀ).mulVec y) := by rw [← hspec]
        _ = dotProduct y (U.mulVec ((Matrix.diagonal hA.eigenvalues).mulVec c)) := by
              simp [c, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = dotProduct (Uᵀ.mulVec y) ((Matrix.diagonal hA.eigenvalues).mulVec c) := by
              rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose U y]
        _ = dotProduct c ((Matrix.diagonal hA.eigenvalues).mulVec c) := rfl
        _ = ∑ j : Fin n, c j * (hA.eigenvalues j * c j) := by
              simp [dotProduct, Matrix.mulVec_diagonal]
        _ = ∑ j : Fin n, hA.eigenvalues j * c j ^ 2 := by
              refine Finset.sum_congr rfl (fun j _ => by ring)
    have hAq : dotProduct (A.mulVec y) (A.mulVec y) =
        ∑ j : Fin n, hA.eigenvalues j ^ 2 * c j ^ 2 := by
      have hAc : Uᵀ.mulVec (A.mulVec y) = (Matrix.diagonal hA.eigenvalues).mulVec c := by
        calc
          Uᵀ.mulVec (A.mulVec y)
            = (Uᵀ * (U * Matrix.diagonal hA.eigenvalues * Uᵀ)).mulVec y := by
                rw [← hspec, Matrix.mulVec_mulVec]
          _ = ((Uᵀ * U) * Matrix.diagonal hA.eigenvalues * Uᵀ).mulVec y := by
                simp [Matrix.mul_assoc]
          _ = (Matrix.diagonal hA.eigenvalues).mulVec c := by
                rw [hUtU, Matrix.one_mul, Matrix.mulVec_mulVec]
      have hn2 : ∑ v : Fin n, (A.mulVec y v) ^ 2 = ∑ j : Fin n, (Uᵀ.mulVec (A.mulVec y) j) ^ 2 := by
        have hdot : dotProduct (Uᵀ.mulVec (A.mulVec y)) (Uᵀ.mulVec (A.mulVec y)) =
            dotProduct (A.mulVec y) (A.mulVec y) := by
          calc
            dotProduct (Uᵀ.mulVec (A.mulVec y)) (Uᵀ.mulVec (A.mulVec y))
              = dotProduct (A.mulVec y) (U.mulVec (Uᵀ.mulVec (A.mulVec y))) := by
                  conv_lhs => arg 1; rw [Matrix.mulVec_transpose U (A.mulVec y)]
                  rw [← Matrix.dotProduct_mulVec]
            _ = dotProduct (A.mulVec y) ((U * Uᵀ).mulVec (A.mulVec y)) := by
                  rw [Matrix.mulVec_mulVec]
            _ = dotProduct (A.mulVec y) (A.mulVec y) := by rw [hUU, Matrix.one_mulVec]
        simpa [dotProduct, sq] using hdot.symm
      calc
        dotProduct (A.mulVec y) (A.mulVec y)
          = ∑ v : Fin n, (A.mulVec y v) ^ 2 := by simp [dotProduct, sq]
        _ = ∑ j : Fin n, (Uᵀ.mulVec (A.mulVec y) j) ^ 2 := hn2
        _ = ∑ j : Fin n, ((Matrix.diagonal hA.eigenvalues).mulVec c j) ^ 2 := by rw [hAc]
        _ = ∑ j : Fin n, hA.eigenvalues j ^ 2 * c j ^ 2 := by
              refine Finset.sum_congr rfl (fun j _ => by simp [Matrix.mulVec_diagonal, mul_pow])
    exact ⟨hq, hnorm, hAq⟩
  haveI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_max_image Finset.univ hA.eigenvalues Finset.univ_nonempty
  have heig_mem : ∀ j : Fin n, hA.eigenvalues j ∈
      {a : ℝ | ∃ z : Fin n → ℝ, (∑ v : Fin n, z v ^ 2) = 1 ∧
        a = dotProduct z (A.mulVec z)} := by
    intro j
    let z : Fin n → ℝ := ⇑(hA.eigenvectorBasis j)
    have hz_norm : ∑ v : Fin n, z v ^ 2 = 1 := by
      have hn1 := hA.eigenvectorBasis.orthonormal.1 j
      have : ‖hA.eigenvectorBasis j‖ ^ 2 = ∑ v : Fin n, z v ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [z, Real.norm_eq_abs, sq_abs]
      rw [hn1, one_pow] at this
      exact this.symm
    have hz_eig : A.mulVec z = hA.eigenvalues j • z := hA.mulVec_eigenvectorBasis j
    have hdot : dotProduct z (A.mulVec z) = hA.eigenvalues j := by
      rw [hz_eig, dotProduct_smul, smul_eq_mul]
      have : dotProduct z z = 1 := by simpa [dotProduct, sq] using hz_norm
      rw [this, mul_one]
    exact ⟨z, hz_norm, hdot.symm⟩
  have hrho_eq : OMA.S_arxiv_2609_13666.spectralRadius G = hA.eigenvalues j₀ := by
    apply le_antisymm
    · unfold OMA.S_arxiv_2609_13666.spectralRadius
      refine csSup_le ?_ ?_
      · obtain ⟨z, hz_norm, hz_dot⟩ := heig_mem j₀
        exact ⟨hA.eigenvalues j₀, z, hz_norm, by
          rw [quadForm_dec_congr G z _ ‹DecidableRel G.Adj›]; exact hz_dot⟩
      · rintro a ⟨y, hy, rfl⟩
        rw [quadForm_dec_congr G y _ ‹DecidableRel G.Adj›]
        obtain ⟨hq, hnorm, _⟩ := hquad_diag y
        rw [hq]
        calc
          ∑ j : Fin n, hA.eigenvalues j * (Uᵀ.mulVec y j) ^ 2
            ≤ ∑ j : Fin n, hA.eigenvalues j₀ * (Uᵀ.mulVec y j) ^ 2 :=
              Finset.sum_le_sum (fun j _ =>
                mul_le_mul_of_nonneg_right (hj₀_max j (Finset.mem_univ j)) (sq_nonneg _))
          _ = hA.eigenvalues j₀ * ∑ j : Fin n, (Uᵀ.mulVec y j) ^ 2 := (Finset.mul_sum _ _ _).symm
          _ = hA.eigenvalues j₀ := by rw [← hnorm, hy, mul_one]
    · obtain ⟨z, hz_norm, hz_dot⟩ := heig_mem j₀
      rw [hz_dot]
      exact dotProduct_le_spectralRadius_of_norm_one G z hz_norm
  have habs_eig : ∀ j : Fin n, |hA.eigenvalues j| ≤ OMA.S_arxiv_2609_13666.spectralRadius G := by
    intro j
    obtain ⟨z, hz_norm, hz_dot⟩ := heig_mem j
    let az : Fin n → ℝ := fun v => |z v|
    have haz_norm : ∑ v : Fin n, az v ^ 2 = 1 := by simpa [az, sq_abs] using hz_norm
    have hle1 : |hA.eigenvalues j| ≤ dotProduct az (A.mulVec az) := by
      rw [hz_dot]
      exact abs_quadForm_le G z
    exact hle1.trans (dotProduct_le_spectralRadius_of_norm_one G az haz_norm)
  let z₀ : Fin n → ℝ := ⇑(hA.eigenvectorBasis j₀)
  have hz₀_norm : ∑ v : Fin n, z₀ v ^ 2 = 1 := by
    have hn1 := hA.eigenvectorBasis.orthonormal.1 j₀
    have : ‖hA.eigenvectorBasis j₀‖ ^ 2 = ∑ v : Fin n, z₀ v ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [z₀, Real.norm_eq_abs, sq_abs]
    rw [hn1, one_pow] at this
    exact this.symm
  have hz₀_dot : dotProduct z₀ (A.mulVec z₀) = hA.eigenvalues j₀ := by
    have hz_eig : A.mulVec z₀ = hA.eigenvalues j₀ • z₀ := hA.mulVec_eigenvectorBasis j₀
    rw [hz_eig, dotProduct_smul, smul_eq_mul]
    have : dotProduct z₀ z₀ = 1 := by simpa [dotProduct, sq] using hz₀_norm
    rw [this, mul_one]
  let x : Fin n → ℝ := fun v => |z₀ v|
  have hx_nn : ∀ v, 0 ≤ x v := fun v => abs_nonneg _
  have hx_norm : ∑ v : Fin n, x v ^ 2 = 1 := by
    simpa [x, sq_abs] using hz₀_norm
  have hx_dot : dotProduct x (A.mulVec x) = OMA.S_arxiv_2609_13666.spectralRadius G := by
    apply le_antisymm (dotProduct_le_spectralRadius_of_norm_one G x hx_norm)
    have hle : hA.eigenvalues j₀ ≤ |hA.eigenvalues j₀| := le_abs_self _
    rw [hrho_eq]
    exact hle.trans (by rw [← hz₀_dot]; exact abs_quadForm_le G z₀)
  obtain ⟨_, hnorm_c, hAq⟩ := hquad_diag x
  have hAnorm : dotProduct (A.mulVec x) (A.mulVec x) ≤
      OMA.S_arxiv_2609_13666.spectralRadius G ^ 2 := by
    rw [hAq]
    calc
      ∑ j : Fin n, hA.eigenvalues j ^ 2 * (Uᵀ.mulVec x j) ^ 2
        ≤ ∑ j : Fin n, OMA.S_arxiv_2609_13666.spectralRadius G ^ 2 * (Uᵀ.mulVec x j) ^ 2 := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          have hsq : hA.eigenvalues j ^ 2 ≤ OMA.S_arxiv_2609_13666.spectralRadius G ^ 2 := by
            rw [← sq_abs (hA.eigenvalues j)]
            exact pow_le_pow_left₀ (abs_nonneg _) (habs_eig j) 2
          exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = OMA.S_arxiv_2609_13666.spectralRadius G ^ 2 * ∑ j : Fin n, (Uᵀ.mulVec x j) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ = OMA.S_arxiv_2609_13666.spectralRadius G ^ 2 := by rw [← hnorm_c, hx_norm, mul_one]
  have hdiff_sq : ∑ v : Fin n, (A.mulVec x v - OMA.S_arxiv_2609_13666.spectralRadius G * x v) ^ 2 ≤ 0 := by
    have hexp : ∑ v : Fin n, (A.mulVec x v - OMA.S_arxiv_2609_13666.spectralRadius G * x v) ^ 2 =
        dotProduct (A.mulVec x) (A.mulVec x) -
          2 * OMA.S_arxiv_2609_13666.spectralRadius G * dotProduct x (A.mulVec x) +
          OMA.S_arxiv_2609_13666.spectralRadius G ^ 2 * ∑ v : Fin n, x v ^ 2 := by
      simp only [dotProduct, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.mul_sum, Finset.sum_mul]
      refine congrArg₂ (· + ·) (congrArg₂ (· - ·) ?_ ?_) ?_
      · refine Finset.sum_congr rfl (fun v _ => by ring)
      · refine Finset.sum_congr rfl (fun v _ => by ring)
      · refine Finset.sum_congr rfl (fun v _ => by ring)
    rw [hexp, hx_dot, hx_norm]
    linarith
  have heig : A.mulVec x = OMA.S_arxiv_2609_13666.spectralRadius G • x := by
    ext v
    have h0 : (A.mulVec x v - OMA.S_arxiv_2609_13666.spectralRadius G * x v) ^ 2 ≤ 0 := by
      have hv := Finset.single_le_sum
        (f := fun w => (A.mulVec x w - OMA.S_arxiv_2609_13666.spectralRadius G * x w) ^ 2)
        (fun w _ => sq_nonneg _) (Finset.mem_univ v)
      exact hv.trans hdiff_sq
    have hsq0 : A.mulVec x v - OMA.S_arxiv_2609_13666.spectralRadius G * x v = 0 :=
      sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _))
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  exact ⟨x, hx_nn, hx_norm, heig⟩

lemma sum_adj_eq_sum_edgeFinset {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Fin n → ℝ) (hcomm : ∀ u v, f u v = f v u) :
    (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then f u v else 0) =
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v => 2 * f u v, fun u v => by dsimp; rw [hcomm]⟩ e := by
  classical
  let w : Sym2 (Fin n) → ℝ := Sym2.lift ⟨fun u v => 2 * f u v, fun u v => by dsimp; rw [hcomm]⟩
  have h1 : (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then f u v else 0) =
      ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2),
        f p.1 p.2 := by
    rw [Finset.sum_filter, Finset.sum_product]
  rw [h1]
  have hmap : ∀ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2),
      s(p.1, p.2) ∈ G.edgeFinset := by
    intro p hp
    rw [G.mem_edgeFinset]
    exact (Finset.mem_filter.mp hp).2
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl (fun e he => ?_)
  induction e using Sym2.ind with
  | _ a b =>
    have hab : G.Adj a b := G.mem_edgeFinset.mp he
    have hne : a ≠ b := G.ne_of_adj hab
    have hfib : ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).filter
        (fun p : Fin n × Fin n => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
      constructor
      · rintro ⟨_, h | h⟩
        · exact Or.inl h
        · exact Or.inr h
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hab, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨hab.symm, Or.inr ⟨rfl, rfl⟩⟩
    rw [hfib, Finset.sum_pair (by intro h; apply hne; exact (Prod.mk.inj h).1)]
    dsimp only
    rw [Sym2.lift_mk, hcomm b a]
    ring

lemma quadForm_eq_sum_edgeFinset {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : Fin n → ℝ) :
    dotProduct x ((G.adjMatrix ℝ).mulVec x) =
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v => 2 * x u * x v, fun u v => by ring⟩ e := by
  rw [quadForm_adjMatrix_eq, sum_adj_eq_sum_edgeFinset G (fun u v => x u * x v) (fun u v => mul_comm _ _)]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  induction e using Sym2.ind with
  | _ a b => simp [Sym2.lift_mk, mul_assoc]

lemma card_edgeFinset_eq_ncard {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G.edgeFinset.card = G.edgeSet.ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  exact G.coe_edgeFinset

lemma spectralRadius_le_sqrt_two_edges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    OMA.S_arxiv_2609_13666.spectralRadius G ≤ Real.sqrt (2 * (G.edgeSet.ncard : ℝ)) := by
  by_cases hn : n = 0
  · subst hn
    have h0 : OMA.S_arxiv_2609_13666.spectralRadius G = 0 := by
      unfold OMA.S_arxiv_2609_13666.spectralRadius
      convert Real.sSup_empty
      ext a
      simp
    rw [h0]
    exact Real.sqrt_nonneg _
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn_pos
    obtain ⟨x, hx_nn, hx_norm, hx_eig⟩ := exists_nonneg_eigvec hn_pos G
    have hdot : OMA.S_arxiv_2609_13666.spectralRadius G = dotProduct x ((G.adjMatrix ℝ).mulVec x) := by
      rw [hx_eig, dotProduct_smul, smul_eq_mul]
      have : dotProduct x x = 1 := by simpa [dotProduct, sq] using hx_norm
      rw [this, mul_one]
    let w : Sym2 (Fin n) → ℝ := Sym2.lift ⟨fun u v => 2 * x u * x v, fun u v => by ring⟩
    let w2 : Sym2 (Fin n) → ℝ := Sym2.lift ⟨fun u v => 2 * x u ^ 2 * x v ^ 2, fun u v => by ring⟩
    have hsum_e : OMA.S_arxiv_2609_13666.spectralRadius G = ∑ e ∈ G.edgeFinset, w e := by
      rw [hdot, quadForm_eq_sum_edgeFinset]
    have hw_sq : ∀ e ∈ G.edgeFinset, (w e) ^ 2 = 2 * w2 e := by
      intro e _
      induction e using Sym2.ind with
      | _ a b => simp [w, w2, Sym2.lift_mk]; ring
    have hw2_le : ∑ e ∈ G.edgeFinset, w2 e ≤ 1 := by
      have heq : ∑ e ∈ G.edgeFinset, w2 e =
          ∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then x u ^ 2 * x v ^ 2 else 0 := by
        rw [sum_adj_eq_sum_edgeFinset G (fun u v => x u ^ 2 * x v ^ 2) (fun u v => mul_comm _ _)]
        refine Finset.sum_congr rfl (fun e _ => ?_)
        induction e using Sym2.ind with
        | _ a b => simp [w2, Sym2.lift_mk, mul_assoc]
      rw [heq]
      calc
        ∑ u : Fin n, ∑ v : Fin n, (if G.Adj u v then x u ^ 2 * x v ^ 2 else 0)
          ≤ ∑ u : Fin n, ∑ v : Fin n, x u ^ 2 * x v ^ 2 := by
            refine Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => ?_))
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
        _ = (∑ u : Fin n, x u ^ 2) * (∑ v : Fin n, x v ^ 2) := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        _ = 1 := by rw [hx_norm, mul_one]
    have hsq_le : OMA.S_arxiv_2609_13666.spectralRadius G ^ 2 ≤ 2 * (G.edgeSet.ncard : ℝ) := by
      rw [hsum_e, ← card_edgeFinset_eq_ncard G]
      calc
        (∑ e ∈ G.edgeFinset, w e) ^ 2
          ≤ (G.edgeFinset.card : ℝ) * ∑ e ∈ G.edgeFinset, (w e) ^ 2 := sq_sum_le_card_mul_sum_sq
        _ = (G.edgeFinset.card : ℝ) * ∑ e ∈ G.edgeFinset, 2 * w2 e := by
            congr 1; exact Finset.sum_congr rfl hw_sq
        _ = 2 * (G.edgeFinset.card : ℝ) * ∑ e ∈ G.edgeFinset, w2 e := by
            rw [← Finset.mul_sum]; ring
        _ ≤ 2 * (G.edgeFinset.card : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hw2_le (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
        _ = 2 * (G.edgeFinset.card : ℝ) := mul_one _
    exact Real.le_sqrt_of_sq_le hsq_le

lemma connected_component_eigvec {n : ℕ} (hn : 0 < n) (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] (hrho : 0 < OMA.S_arxiv_2609_13666.spectralRadius H) :
    ∃ (C : Finset (Fin n)) (x : Fin n → ℝ),
      C.Nonempty ∧
      (∀ v, 0 ≤ x v) ∧
      (∀ v, 0 < x v ↔ v ∈ C) ∧
      (∑ v : Fin n, x v ^ 2 = 1) ∧
      (H.adjMatrix ℝ).mulVec x = OMA.S_arxiv_2609_13666.spectralRadius H • x ∧
      (∀ u ∈ C, ∀ v, H.Adj u v → v ∈ C) ∧
      (∀ u v, u ∈ C → v ∉ C → ¬ H.Adj u v) := by
  classical
  obtain ⟨y, hy_nn, hy_norm, hy_eig⟩ := exists_nonneg_eigvec hn H
  have hy_ex : ∃ v₀ : Fin n, 0 < y v₀ := by
    by_contra h
    push Not at h
    have h0 : ∀ v, y v = 0 := fun v => le_antisymm (h v) (hy_nn v)
    have hs : ∑ v : Fin n, y v ^ 2 = 0 := Finset.sum_eq_zero (fun v _ => by simp [h0 v])
    linarith
  obtain ⟨v₀, hv₀⟩ := hy_ex
  let C : Finset (Fin n) := Finset.univ.filter (fun v => H.Reachable v₀ v)
  have hv₀C : v₀ ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl v₀⟩
  have hclosed : ∀ u ∈ C, ∀ v, H.Adj u v → v ∈ C := by
    intro u hu v huv
    rw [Finset.mem_filter] at hu ⊢
    exact ⟨Finset.mem_univ _, hu.2.trans huv.reachable⟩
  have hclosed_rev : ∀ u ∉ C, ∀ v, H.Adj u v → v ∉ C := by
    intro u hu v huv hvC
    exact hu (hclosed v hvC u huv.symm)
  let z : Fin n → ℝ := fun v => if v ∈ C then y v else 0
  have hz_eig : (H.adjMatrix ℝ).mulVec z = OMA.S_arxiv_2609_13666.spectralRadius H • z := by
    ext u
    simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hu : u ∈ C
    · have h1 : ∑ v : Fin n, (if H.Adj u v then (1 : ℝ) else 0) * z v =
          ∑ v : Fin n, (if H.Adj u v then (1 : ℝ) else 0) * y v := by
        refine Finset.sum_congr rfl (fun v _ => ?_)
        by_cases huv : H.Adj u v
        · have hv : v ∈ C := hclosed u hu v huv
          simp [z, huv, hv]
        · simp [huv]
      rw [h1]
      have h2 := congrFun hy_eig u
      simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Pi.smul_apply, smul_eq_mul] at h2
      simpa [z, hu] using h2
    · have h1 : ∑ v : Fin n, (if H.Adj u v then (1 : ℝ) else 0) * z v = 0 := by
        refine Finset.sum_eq_zero (fun v _ => ?_)
        by_cases huv : H.Adj u v
        · have hv : v ∉ C := hclosed_rev u hu v huv
          simp [z, huv, hv]
        · simp [huv]
      rw [h1]
      simp [z, hu]
  let s : ℝ := ∑ v : Fin n, z v ^ 2
  have hs_pos : 0 < s := by
    have hv₀_term : 0 < z v₀ ^ 2 := sq_pos_of_pos (by simpa [z, hv₀C] using hv₀)
    exact lt_of_lt_of_le hv₀_term
      (Finset.single_le_sum (f := fun v => z v ^ 2) (fun v _ => sq_nonneg _) (Finset.mem_univ v₀))
  let x : Fin n → ℝ := fun v => z v / Real.sqrt s
  have hx_nn : ∀ v, 0 ≤ x v := fun v =>
    div_nonneg (by dsimp [z]; split_ifs; exact hy_nn v; exact le_rfl) (Real.sqrt_nonneg _)
  have hx_norm : ∑ v : Fin n, x v ^ 2 = 1 := by
    simp only [x, div_pow, Real.sq_sqrt (le_of_lt hs_pos), ← Finset.sum_div]
    exact div_self (ne_of_gt hs_pos)
  have hx_eig : (H.adjMatrix ℝ).mulVec x = OMA.S_arxiv_2609_13666.spectralRadius H • x := by
    ext u
    have h2 := congrFun hz_eig u
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h2 ⊢
    calc
      ∑ v : Fin n, (H.adjMatrix ℝ) u v * (z v / Real.sqrt s)
        = (∑ v : Fin n, (H.adjMatrix ℝ) u v * z v) / Real.sqrt s := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl (fun v _ => by ring)
      _ = (OMA.S_arxiv_2609_13666.spectralRadius H * z u) / Real.sqrt s := by rw [h2]
      _ = OMA.S_arxiv_2609_13666.spectralRadius H * (z u / Real.sqrt s) := by ring
  have hwalk_pos : ∀ {a b : Fin n}, H.Walk a b → 0 < x a → 0 < x b := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons a u b hadj _ ih =>
      intro ha
      apply ih
      have hu_eig := congrFun hx_eig u
      simp only [Matrix.mulVec, SimpleGraph.adjMatrix_apply, Pi.smul_apply, smul_eq_mul] at hu_eig
      have hsum_pos : 0 < spectralRadius H * x u := by
        rw [← hu_eig]
        have hterm : 0 < (if H.Adj u a then (1 : ℝ) else 0) * x a := by
          simpa [hadj.symm] using ha
        exact lt_of_lt_of_le hterm
          (Finset.single_le_sum (f := fun v => (if H.Adj u v then (1 : ℝ) else 0) * x v)
            (fun v _ => mul_nonneg (by split_ifs <;> norm_num) (hx_nn v)) (Finset.mem_univ a))
      have hres : 0 < spectralRadius H * x u := hsum_pos
      rcases mul_pos_iff.mp hres with ⟨_, hu⟩ | ⟨hneg, _⟩
      · exact hu
      · linarith
  have hx_pos_iff : ∀ v, 0 < x v ↔ v ∈ C := by
    intro v
    constructor
    · intro hv
      by_contra hnot
      have hx0 : x v = 0 := by simp [x, z, hnot]
      linarith
    · intro hv
      rw [Finset.mem_filter] at hv
      obtain ⟨p⟩ := hv.2
      have hxv₀ : 0 < x v₀ := div_pos (by simpa [z, hv₀C] using hv₀) (Real.sqrt_pos.mpr hs_pos)
      exact hwalk_pos p hxv₀
  refine ⟨C, x, ⟨v₀, hv₀C⟩, hx_nn, hx_pos_iff, hx_norm, hx_eig, hclosed, ?_⟩
  intro u v hu hv huv
  exact hv (hclosed u hu v huv)

/-! ### Section 4: Spectral radius estimates for ExtremalGraph k q r -/

noncomputable def extPoly (k r : ℕ) (lam : ℝ) : ℝ :=
  lam ^ 2 - (k - 1 : ℝ) * lam -
    (r : ℝ) ^ 2 / ((k : ℝ) - ((r : ℝ) * (k - r : ℝ)) / (lam * (lam + 1)))

lemma extPoly_denom_pos {k r : ℕ} (hk : 3 ≤ k) (_hr1 : 1 ≤ r) (hrk : r < k)
    {lam : ℝ} (hlam : (k : ℝ) ≤ lam) :
    (k : ℝ) / 2 ≤ (k : ℝ) - ((r : ℝ) * (k - r : ℝ)) / (lam * (lam + 1)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hlam0 : 0 < lam := lt_of_lt_of_le hk0 hlam
  have hr_nn : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hkr_nn : (0 : ℝ) ≤ k - r := sub_nonneg.mpr (by exact_mod_cast hrk.le)
  have hprod : (r : ℝ) * ((k : ℝ) - r) ≤ (k : ℝ) ^ 2 := by
    have h1 : (r : ℝ) ≤ k := by exact_mod_cast hrk.le
    have h2 : (k : ℝ) - r ≤ k := by linarith
    nlinarith
  have hden : (k : ℝ) ^ 2 ≤ lam * (lam + 1) := by nlinarith
  have hdiv : ((r : ℝ) * ((k : ℝ) - r)) / (lam * (lam + 1)) ≤ 1 := by
    rw [div_le_one (mul_pos hlam0 (by linarith))]
    exact hprod.trans hden
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

lemma exists_root_extPoly {k q r : ℕ} (hk : 3 ≤ k) (hr1 : 1 ≤ r) (hrk : r < k) (hq : k ≤ q) :
    ∃ lam : ℝ,
      Real.sqrt ((k * q : ℕ) : ℝ) + ((k - 1 : ℝ) / 2) ≤ lam ∧
      lam ≤ Real.sqrt ((k * q : ℕ) : ℝ) + (k : ℝ) ∧
      extPoly k r lam = ((k * q : ℕ) : ℝ) := by
  let L : ℝ := Real.sqrt ((k * q : ℕ) : ℝ) + (k - 1 : ℝ) / 2
  let U : ℝ := Real.sqrt ((k * q : ℕ) : ℝ) + (k : ℝ)
  have hLU : L ≤ U := by
    dsimp only [L, U]
    have : (k : ℝ) ≥ 3 := by exact_mod_cast hk
    linarith
  have hL_ge_k : (k : ℝ) ≤ L := by
    dsimp only [L]
    have hk2 : k * k ≤ k * q := Nat.mul_le_mul_left k hq
    have hk_le_sq : (k : ℝ) ^ 2 ≤ ((k * q : ℕ) : ℝ) := by
      have hnat : ((k * k : ℕ) : ℝ) ≤ ((k * q : ℕ) : ℝ) := by exact_mod_cast hk2
      have hk1 : ((k * k : ℕ) : ℝ) = (k : ℝ) ^ 2 := by push_cast; ring
      linarith
    have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
    have hsq : ((k + 1 : ℝ) / 2) ^ 2 ≤ ((k * q : ℕ) : ℝ) := by nlinarith
    have h1 : (k + 1 : ℝ) / 2 ≤ Real.sqrt ((k * q : ℕ) : ℝ) := Real.le_sqrt_of_sq_le hsq
    linarith
  have hcont : ContinuousOn (extPoly k r) (Set.Icc L U) := by
    unfold extPoly
    refine ContinuousOn.sub ?_ ?_
    · exact (continuousOn_pow 2).sub (continuousOn_const.mul continuousOn_id)
    · refine continuousOn_const.div ?_ (fun x hx => ?_)
      · refine continuousOn_const.sub (continuousOn_const.div ?_ (fun x hx => ?_))
        · exact continuousOn_id.mul (continuousOn_id.add continuousOn_const)
        · have hxL : (k : ℝ) ≤ x := hL_ge_k.trans hx.1
          have hx0 : 0 < x := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < k)) hxL
          exact ne_of_gt (mul_pos hx0 (by linarith))
      · have hxL : (k : ℝ) ≤ x := hL_ge_k.trans hx.1
        have hpos := extPoly_denom_pos hk hr1 hrk hxL
        have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
        exact ne_of_gt (lt_of_lt_of_le (by linarith) hpos)
  have hfL : extPoly k r L ≤ ((k * q : ℕ) : ℝ) := by
    unfold extPoly
    have hsq : Real.sqrt ((k * q : ℕ) : ℝ) ^ 2 = ((k * q : ℕ) : ℝ) :=
      Real.sq_sqrt (Nat.cast_nonneg _)
    have h1 : L ^ 2 - (k - 1 : ℝ) * L = ((k * q : ℕ) : ℝ) - (k - 1 : ℝ) ^ 2 / 4 := by
      dsimp only [L]
      linear_combination hsq
    have hden := extPoly_denom_pos hk hr1 hrk hL_ge_k
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hfrac : 0 ≤ (r : ℝ) ^ 2 / ((k : ℝ) - ((r : ℝ) * (k - r : ℝ)) / (L * (L + 1))) :=
      div_nonneg (sq_nonneg _) (le_trans (by linarith) hden)
    linarith [sq_nonneg (k - 1 : ℝ)]
  have hfU : ((k * q : ℕ) : ℝ) ≤ extPoly k r U := by
    unfold extPoly
    have hsq : Real.sqrt ((k * q : ℕ) : ℝ) ^ 2 = ((k * q : ℕ) : ℝ) :=
      Real.sq_sqrt (Nat.cast_nonneg _)
    have h1 : U ^ 2 - (k - 1 : ℝ) * U =
        ((k * q : ℕ) : ℝ) + (k + 1 : ℝ) * Real.sqrt ((k * q : ℕ) : ℝ) + (k : ℝ) := by
      dsimp only [U]
      linear_combination hsq
    have hU_ge_k : (k : ℝ) ≤ U := hL_ge_k.trans hLU
    have hden := extPoly_denom_pos hk hr1 hrk hU_ge_k
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hrk' : (r : ℝ) ≤ k := by exact_mod_cast hrk.le
    have hfrac : (r : ℝ) ^ 2 / ((k : ℝ) - ((r : ℝ) * (k - r : ℝ)) / (U * (U + 1))) ≤ 2 * (k : ℝ) := by
      rw [div_le_iff₀ (lt_of_lt_of_le (by linarith) hden)]
      have h3 : (r : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hrk' 2
      have h4 : (k : ℝ) ^ 2 ≤ 2 * (k : ℝ) * ((k : ℝ) / 2) := by ring_nf; rfl
      exact h3.trans (h4.trans (mul_le_mul_of_nonneg_left hden (by linarith)))
    have hsqrt_ge : 1 ≤ Real.sqrt ((k * q : ℕ) : ℝ) := by
      refine Real.le_sqrt_of_sq_le ?_
      have : 1 ≤ k * q := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast this
    have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  obtain ⟨lam, hmem, hval⟩ := intermediate_value_Icc hLU hcont ⟨hfL, hfU⟩
  exact ⟨lam, hmem.1, hmem.2, hval⟩

lemma spectralRadius_extremalGraph_eq {k q r : ℕ} (hk : 3 ≤ k) (hr1 : 1 ≤ r) (hrk : r < k)
    (hq : k ≤ q) {lam : ℝ} (hL : (k : ℝ) ≤ lam) (hroot : extPoly k r lam = ((k * q : ℕ) : ℝ)) :
    OMA.S_arxiv_2609_13666.spectralRadius (ExtremalGraph k q r) = lam := by
  classical
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hlam0 : 0 < lam := lt_of_lt_of_le hk0 hL
  let b : ℝ := 1 - (r : ℝ) / (lam * (lam + 1))
  let S : ℝ := (r : ℝ) + ((k - r : ℕ) : ℝ) * b
  let c : ℝ := S / lam
  let d : ℝ := (r : ℝ) / lam
  have hb_pos : 0 < b := by
    dsimp only [b]
    rw [sub_pos, div_lt_one (mul_pos hlam0 (by linarith))]
    have hrk' : (r : ℝ) < k := by exact_mod_cast hrk
    have hlam2 : (k : ℝ) ≤ lam * (lam + 1) := by nlinarith
    linarith
  have hS_eq : S = (k : ℝ) - ((r : ℝ) * ((k : ℝ) - r)) / (lam * (lam + 1)) := by
    dsimp only [S, b]
    rw [Nat.cast_sub hrk.le]
    ring
  have hS_pos : 0 < S := by
    rw [hS_eq]
    have := extPoly_denom_pos hk hr1 hrk hL
    linarith
  have hc_pos : 0 < c := div_pos hS_pos hlam0
  have hd_pos : 0 < d := div_pos (by exact_mod_cast hr1) hlam0
  let x : Fin k ⊕ (Fin q ⊕ Unit) → ℝ := fun v =>
    match v with
    | Sum.inl i => if i.val < r then 1 else b
    | Sum.inr (Sum.inl _) => c
    | Sum.inr (Sum.inr _) => d
  have hx_pos : ∀ v, 0 < x v := by
    rintro (i | j | _)
    · dsimp [x]; split_ifs <;> [norm_num; exact hb_pos]
    · exact hc_pos
    · exact hd_pos
  have hE12 : (r : ℝ) * ((r - 1 : ℕ) + ((k - r : ℕ) : ℝ) * b + (q : ℝ) * c + d) +
      ((k - r : ℕ) : ℝ) * ((r : ℝ) + ((k - r - 1 : ℕ) : ℝ) * b + (q : ℝ) * c) =
      (r : ℝ) * lam + ((k - r : ℕ) : ℝ) * (lam * b) := by
    have h1 : extPoly k r lam = ((k * q : ℕ) : ℝ) := hroot
    unfold extPoly at h1
    rw [← hS_eq] at h1
    have hS0 : S ≠ 0 := ne_of_gt hS_pos
    have hlam_ne : lam ≠ 0 := ne_of_gt hlam0
    have hkr_sub : ((k - r : ℕ) : ℝ) = (k : ℝ) - r := by rw [Nat.cast_sub hrk.le]
    have hr1' : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1, Nat.cast_one]
    have hkr1' : ((k - r - 1 : ℕ) : ℝ) = (k : ℝ) - r - 1 := by
      have : 1 ≤ k - r := by omega
      rw [Nat.cast_sub this, Nat.cast_sub hrk.le, Nat.cast_one]
    rw [hr1', hkr1', hkr_sub]
    have hkq' : ((k * q : ℕ) : ℝ) = (k : ℝ) * (q : ℝ) := by push_cast; rfl
    rw [hkq'] at h1
    have hf : (lam ^ 2 - (k - 1 : ℝ) * lam - (k : ℝ) * q) * S = (r : ℝ) ^ 2 := by
      have : (r : ℝ) ^ 2 / S = lam ^ 2 - (k - 1 : ℝ) * lam - (k : ℝ) * q := by linarith
      rw [← this, div_mul_cancel₀ _ hS0]
    have hS' : (r : ℝ) + ((k : ℝ) - r) * b = S := by rw [← hkr_sub]
    have hc'2 : c * lam = S := div_mul_cancel₀ S hlam_ne
    have hd'2 : d * lam = r := div_mul_cancel₀ (r : ℝ) hlam_ne
    apply mul_right_cancel₀ hlam_ne
    have hLHS : ((r : ℝ) * ((r : ℝ) - 1 + ((k : ℝ) - r) * b + (q : ℝ) * c + d) +
        ((k : ℝ) - r) * ((r : ℝ) + ((k : ℝ) - r - 1) * b + (q : ℝ) * c)) * lam =
        ((k : ℝ) - 1) * S * lam + (k : ℝ) * q * S + (r : ℝ) ^ 2 := by
      calc
        ((r : ℝ) * ((r : ℝ) - 1 + ((k : ℝ) - r) * b + (q : ℝ) * c + d) +
            ((k : ℝ) - r) * ((r : ℝ) + ((k : ℝ) - r - 1) * b + (q : ℝ) * c)) * lam
          = (((r : ℝ) + ((k : ℝ) - r)) * ((r : ℝ) + ((k : ℝ) - r) * b) -
              ((r : ℝ) + ((k : ℝ) - r) * b)) * lam +
            ((k : ℝ) * q) * (c * lam) + (r : ℝ) * (d * lam) := by ring
        _ = (((r : ℝ) + ((k : ℝ) - r)) * S - S) * lam + (k : ℝ) * q * S + (r : ℝ) ^ 2 := by
            rw [hS', hc'2, hd'2, ← sq]
        _ = ((k : ℝ) - 1) * S * lam + (k : ℝ) * q * S + (r : ℝ) ^ 2 := by ring
    have hRHS : ((r : ℝ) * lam + ((k : ℝ) - r) * (lam * b)) * lam = S * lam ^ 2 := by
      calc
        ((r : ℝ) * lam + ((k : ℝ) - r) * (lam * b)) * lam
          = ((r : ℝ) + ((k : ℝ) - r) * b) * lam ^ 2 := by ring
        _ = S * lam ^ 2 := by rw [hS']
    rw [hLHS, hRHS]
    have hS_lam : S * lam ^ 2 - (((k : ℝ) - 1) * S * lam + (k : ℝ) * q * S + (r : ℝ) ^ 2) =
        (lam ^ 2 - (k - 1 : ℝ) * lam - (k : ℝ) * q) * S - (r : ℝ) ^ 2 := by ring
    linarith [hS_lam, hf]
  have hdiff12 : (((r - 1 : ℕ) : ℝ) + ((k - r : ℕ) : ℝ) * b + (q : ℝ) * c + d) -
      ((r : ℝ) + ((k - r - 1 : ℕ) : ℝ) * b + (q : ℝ) * c) = lam - lam * b := by
    have hkr_sub : ((k - r : ℕ) : ℝ) = (k : ℝ) - r := by rw [Nat.cast_sub hrk.le]
    have hr1' : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1, Nat.cast_one]
    have hkr1' : ((k - r - 1 : ℕ) : ℝ) = (k : ℝ) - r - 1 := by
      have : 1 ≤ k - r := by omega
      rw [Nat.cast_sub this, Nat.cast_sub hrk.le, Nat.cast_one]
    rw [hr1', hkr1', hkr_sub]
    have hlam_ne : lam ≠ 0 := ne_of_gt hlam0
    have hlam1 : lam + 1 ≠ 0 := by linarith
    dsimp only [b, d]
    field_simp
    ring
  have hE1 : ((r - 1 : ℕ) : ℝ) + ((k - r : ℕ) : ℝ) * b + (q : ℝ) * c + d = lam := by
    have h1 : (k : ℝ) * (((r - 1 : ℕ) : ℝ) + ((k - r : ℕ) : ℝ) * b + (q : ℝ) * c + d) =
        (k : ℝ) * lam := by
      have hkr_sub : ((k - r : ℕ) : ℝ) = (k : ℝ) - r := by rw [Nat.cast_sub hrk.le]
      rw [hkr_sub] at hE12 ⊢
      calc
        (k : ℝ) * (((r - 1 : ℕ) : ℝ) + ((k : ℝ) - r) * b + (q : ℝ) * c + d)
          = (r : ℝ) * (((r - 1 : ℕ) : ℝ) + ((k : ℝ) - r) * b + (q : ℝ) * c + d) +
            ((k : ℝ) - r) * ((r : ℝ) + ((k - r - 1 : ℕ) : ℝ) * b + (q : ℝ) * c) +
            ((k : ℝ) - r) * ((((r - 1 : ℕ) : ℝ) + ((k : ℝ) - r) * b + (q : ℝ) * c + d) -
              ((r : ℝ) + ((k - r - 1 : ℕ) : ℝ) * b + (q : ℝ) * c)) := by ring
        _ = ((r : ℝ) * lam + ((k : ℝ) - r) * (lam * b)) + ((k : ℝ) - r) * (lam - lam * b) := by
            rw [hE12]; congr 1; rw [← hkr_sub]; exact congrArg _ hdiff12
        _ = (k : ℝ) * lam := by ring
    exact mul_left_cancel₀ (ne_of_gt hk0) h1
  have hE2 : (r : ℝ) + ((k - r - 1 : ℕ) : ℝ) * b + (q : ℝ) * c = lam * b := by
    linarith
  have hlt_card : (Finset.univ.filter (fun i' : Fin k => i'.val < r)).card = r := by
    have : Finset.univ.filter (fun i' : Fin k => i'.val < r) =
        (Finset.range r).attach.map ⟨fun t => ⟨t.1, by have := Finset.mem_range.mp t.2; omega⟩,
          fun a b h => Subtype.ext (congrArg Fin.val h)⟩ := by
      ext i'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      exact ⟨fun h => ⟨i'.val, h, Fin.ext rfl⟩, fun ⟨a, ha, he⟩ => he ▸ ha⟩
    rw [this, Finset.card_map, Finset.card_attach, Finset.card_range]
  have hge_card : (Finset.univ.filter (fun i' : Fin k => ¬ (i'.val < r))).card = k - r := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun i' : Fin k => i'.val < r)
    rw [hlt_card, Finset.card_univ, Fintype.card_fin] at this
    omega
  have hsum_all : (∑ i' : Fin k, x (Sum.inl i')) = S := by
    have hsplit : (∑ i' : Fin k, x (Sum.inl i')) =
        (∑ i' ∈ Finset.univ.filter (fun i' : Fin k => i'.val < r), (1 : ℝ)) +
        (∑ i' ∈ Finset.univ.filter (fun i' : Fin k => ¬ (i'.val < r)), b) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i' : Fin k => i'.val < r)]
      congr 1
      · refine Finset.sum_congr rfl (fun i' hi' => ?_)
        simp [x, (Finset.mem_filter.mp hi').2]
      · refine Finset.sum_congr rfl (fun i' hi' => ?_)
        simp [x, (Finset.mem_filter.mp hi').2]
    rw [hsplit, Finset.sum_const, Finset.sum_const, hlt_card, hge_card, nsmul_eq_mul, nsmul_eq_mul,
      mul_one]
  have hx_eig : ((ExtremalGraph k q r).adjMatrix ℝ).mulVec x = lam • x := by
    ext v
    simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
    rcases v with i | j | _
    · have hadj1 : ∀ i' : Fin k, (ExtremalGraph k q r).Adj (Sum.inl i) (Sum.inl i') ↔ i ≠ i' := by
        intro i'
        unfold ExtremalGraph
        rw [SimpleGraph.fromRel_adj]
        constructor
        · rintro ⟨hne, _⟩ h; exact hne (congrArg Sum.inl h)
        · intro h; exact ⟨fun h' => h (Sum.inl.inj h'), Or.inl trivial⟩
      have hadj2 : ∀ j' : Fin q, (ExtremalGraph k q r).Adj (Sum.inl i) (Sum.inr (Sum.inl j')) := by
        intro j'; unfold ExtremalGraph; rw [SimpleGraph.fromRel_adj]; exact ⟨Sum.inl_ne_inr, Or.inl trivial⟩
      have hadj3 : (ExtremalGraph k q r).Adj (Sum.inl i) (Sum.inr (Sum.inr ())) ↔ i.val < r := by
        unfold ExtremalGraph; rw [SimpleGraph.fromRel_adj]
        exact ⟨fun ⟨_, h⟩ => h.elim id False.elim, fun h => ⟨Sum.inl_ne_inr, Or.inl h⟩⟩
      simp only [hadj1, hadj2, hadj3, ↓reduceIte, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsum_in : (∑ i' : Fin k, if i ≠ i' then x (Sum.inl i') else 0) =
          (∑ i' : Fin k, x (Sum.inl i')) - x (Sum.inl i) := by
        have := Finset.add_sum_erase Finset.univ (fun i' => x (Sum.inl i')) (Finset.mem_univ i)
        have h2 : (∑ i' : Fin k, if i ≠ i' then x (Sum.inl i') else 0) =
            ∑ i' ∈ Finset.univ.erase i, x (Sum.inl i') := by
          rw [← Finset.sum_filter]
          congr 1
          ext i'
          simp [ne_comm]
        rw [h2]; linarith
      rw [hsum_in, hsum_all]
      have hq_sum : (∑ _j' : Fin q, x (Sum.inr (Sum.inl (⟨0, by omega⟩ : Fin q)))) = (q : ℝ) * c := by
        simp [x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      by_cases hi : i.val < r
      · have hS_rep : S - 1 = ((r - 1 : ℕ) : ℝ) + ((k - r : ℕ) : ℝ) * b := by
          rw [Nat.cast_sub hr1, Nat.cast_one]
          dsimp only [S]; ring
        have hsumq : (∑ j' : Fin q, x (Sum.inr (Sum.inl j'))) = (q : ℝ) * c := by
          simp [x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp only [x, hi, ↓reduceIte, mul_one, hsumq]
        linarith [hS_rep, hE1]
      · have hS_rep : S - b = (r : ℝ) + ((k - r - 1 : ℕ) : ℝ) * b := by
          have : 1 ≤ k - r := by omega
          dsimp only [S]
          rw [Nat.cast_sub this, Nat.cast_sub hrk.le, Nat.cast_one]
          ring
        have hsumq : (∑ j' : Fin q, x (Sum.inr (Sum.inl j'))) = (q : ℝ) * c := by
          simp [x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp only [x, hi, ↓reduceIte, add_zero, hsumq]
        linarith [hS_rep, hE2]
    · have hadj1 : ∀ i' : Fin k, (ExtremalGraph k q r).Adj (Sum.inr (Sum.inl j)) (Sum.inl i') := by
        intro i'; unfold ExtremalGraph; rw [SimpleGraph.fromRel_adj]
        exact ⟨Sum.inr_ne_inl, Or.inr trivial⟩
      have hadj2 : ∀ j' : Fin q, ¬ (ExtremalGraph k q r).Adj (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl j')) := by
        intro j'; unfold ExtremalGraph; rw [SimpleGraph.fromRel_adj]; rintro ⟨_, h | h⟩ <;> exact h
      have hadj3 : ¬ (ExtremalGraph k q r).Adj (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr ())) := by
        unfold ExtremalGraph; rw [SimpleGraph.fromRel_adj]; rintro ⟨_, h | h⟩ <;> exact h
      simp only [hadj1, hadj2, hadj3, ↓reduceIte, one_mul, zero_mul, Finset.sum_const_zero, add_zero]
      rw [hsum_all]
      simp only [x]
      dsimp only [c]
      rw [mul_div_cancel₀ _ (ne_of_gt hlam0)]
    · have hadj1 : ∀ i' : Fin k, (ExtremalGraph k q r).Adj (Sum.inr (Sum.inr ())) (Sum.inl i') ↔ i'.val < r := by
        intro i'; unfold ExtremalGraph; rw [SimpleGraph.fromRel_adj]
        exact ⟨fun ⟨_, h⟩ => h.elim False.elim id, fun h => ⟨Sum.inr_ne_inl, Or.inr h⟩⟩
      have hadj2 : ∀ j' : Fin q, ¬ (ExtremalGraph k q r).Adj (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inl j')) := by
        intro j'; unfold ExtremalGraph; rw [SimpleGraph.fromRel_adj]; rintro ⟨_, h | h⟩ <;> exact h
      have hadj3 : ¬ (ExtremalGraph k q r).Adj (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inr ())) := by
        unfold ExtremalGraph; rw [SimpleGraph.fromRel_adj]; rintro ⟨h, _⟩; exact h rfl
      simp only [hadj1, hadj2, hadj3, ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_const_zero, add_zero]
      have hlt_sum : (∑ i' : Fin k, if i'.val < r then x (Sum.inl i') else 0) = (r : ℝ) := by
        have : (∑ i' : Fin k, if i'.val < r then x (Sum.inl i') else 0) =
            ∑ i' ∈ Finset.univ.filter (fun i' : Fin k => i'.val < r), (1 : ℝ) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr rfl (fun i' hi' => ?_)
          simp [x, (Finset.mem_filter.mp hi').2]
        rw [this, Finset.sum_const, hlt_card, nsmul_eq_mul, mul_one]
      rw [hlt_sum]
      simp only [x]
      dsimp only [d]
      rw [mul_div_cancel₀ _ (ne_of_gt hlam0)]
  exact spectralRadius_eq_of_pos_eigvec (ExtremalGraph k q r) x lam hx_pos hx_eig

noncomputable def extG (k r : ℕ) (x : ℝ) : ℝ :=
  (r : ℝ) ^ 2 / ((k : ℝ) - ((r : ℝ) * (k - r : ℝ)) / (x * (x + 1)))

lemma extG_pos {k r : ℕ} (hk : 3 ≤ k) (hr1 : 1 ≤ r) (hrk : r < k) {x : ℝ} (hx : (k : ℝ) ≤ x) :
    0 < extG k r x := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hden := extPoly_denom_pos hk hr1 hrk hx
  exact div_pos (sq_pos_of_pos (by exact_mod_cast hr1)) (lt_of_lt_of_le (by linarith) hden)

lemma extG_lt_km1 {k r : ℕ} (hk : 3 ≤ k) (hr1 : 1 ≤ r) (hrk : r < k) {x : ℝ}
    (hx : 2 * (k : ℝ) ≤ x) :
    extG k r x < (k : ℝ) - 1 := by
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hrk' : (r : ℝ) ≤ k - 1 := by
    have : (r : ℝ) + 1 ≤ k := by exact_mod_cast hrk
    linarith
  have hprod : (r : ℝ) * ((k : ℝ) - r) ≤ (k : ℝ) ^ 2 := by
    have h1 : (r : ℝ) ≤ k := by linarith
    have h2 : (k : ℝ) - r ≤ k := by linarith [Nat.cast_nonneg (α := ℝ) r]
    nlinarith
  have hx2 : 4 * (k : ℝ) ^ 2 ≤ x * (x + 1) := by nlinarith
  have hdiv : ((r : ℝ) * ((k : ℝ) - r)) / (x * (x + 1)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]
    nlinarith
  have hden_ge : (k : ℝ) - 1 / 4 ≤ (k : ℝ) - ((r : ℝ) * (k - r : ℝ)) / (x * (x + 1)) := by
    linarith
  have hden_pos : 0 < (k : ℝ) - ((r : ℝ) * (k - r : ℝ)) / (x * (x + 1)) := by linarith
  unfold extG
  rw [div_lt_iff₀ hden_pos]
  have h1 : (r : ℝ) ^ 2 ≤ ((k : ℝ) - 1) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hrk' 2
  nlinarith

lemma extG_diff_le {k r : ℕ} (hk : 3 ≤ k) (_hr1 : 1 ≤ r) (hrk : r < k) {lam0 lam1 : ℝ}
    (hlam0 : 9 * (k : ℝ) ≤ lam0) (hlam1 : lam0 ≤ lam1) :
    extG k r lam0 - extG k r lam1 ≤ 0.02 * (k : ℝ) := by
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_le0 : (k : ℝ) ≤ lam0 := by linarith
  have hk_le1 : (k : ℝ) ≤ lam1 := by linarith
  have hden0 := extPoly_denom_pos hk _hr1 hrk hk_le0
  have hden1 := extPoly_denom_pos hk _hr1 hrk hk_le1
  let D0 := (k : ℝ) - ((r : ℝ) * ((k : ℝ) - r)) / (lam0 * (lam0 + 1))
  let D1 := (k : ℝ) - ((r : ℝ) * ((k : ℝ) - r)) / (lam1 * (lam1 + 1))
  have hD0_pos : 0 < D0 := by linarith
  have hD1_pos : 0 < D1 := by linarith
  have hD_diff : D1 - D0 ≤ ((r : ℝ) * ((k : ℝ) - r)) / (lam0 * (lam0 + 1)) := by
    have hpos : 0 ≤ ((r : ℝ) * ((k : ℝ) - r)) / (lam1 * (lam1 + 1)) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hrk.le)))
        (mul_nonneg (by linarith) (by linarith))
    dsimp only [D0, D1]
    linarith
  have hrkr : (r : ℝ) * ((k : ℝ) - r) ≤ (k : ℝ) ^ 2 := by
    have h1 : (r : ℝ) ≤ k := by exact_mod_cast hrk.le
    have h2 : (k : ℝ) - r ≤ k := by linarith [Nat.cast_nonneg (α := ℝ) r]
    nlinarith
  have hlam0_sq : 81 * (k : ℝ) ^ 2 ≤ lam0 * (lam0 + 1) := by nlinarith
  have hD_diff2 : D1 - D0 ≤ 1 / 81 := by
    have hnum_le : (r : ℝ) * ((k : ℝ) - r) ≤ (k : ℝ) ^ 2 := hrkr
    have : ((r : ℝ) * ((k : ℝ) - r)) / (lam0 * (lam0 + 1)) ≤ 1 / 81 := by
      rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]
      nlinarith
    exact hD_diff.trans this
  have hg0 : extG k r lam0 = (r : ℝ) ^ 2 / D0 := rfl
  have hg1 : extG k r lam1 = (r : ℝ) ^ 2 / D1 := rfl
  have hg_id : extG k r lam0 - extG k r lam1 = (r : ℝ) ^ 2 * (D1 - D0) / (D0 * D1) := by
    rw [hg0, hg1]
    field_simp
  rw [hg_id, div_le_iff₀ (mul_pos hD0_pos hD1_pos)]
  have hr2 : (r : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hrk.le) 2
  have hD01 : (k : ℝ) ^ 2 / 4 ≤ D0 * D1 := by nlinarith
  have hnum : (r : ℝ) ^ 2 * (D1 - D0) ≤ (k : ℝ) ^ 2 * (1 / 81) := by
    by_cases hD : 0 ≤ D1 - D0
    · exact mul_le_mul hr2 hD_diff2 hD (sq_nonneg _)
    · push Not at hD
      have hneg : (r : ℝ) ^ 2 * (D1 - D0) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_lt hD)
      have hpos : (0 : ℝ) ≤ (k : ℝ) ^ 2 * (1 / 81) := by positivity
      linarith
  have hgoal : (k : ℝ) ^ 2 * (1 / 81) ≤ 0.02 * (k : ℝ) * ((k : ℝ) ^ 2 / 4) := by nlinarith
  have hright : 0.02 * (k : ℝ) * ((k : ℝ) ^ 2 / 4) ≤ 0.02 * (k : ℝ) * (D0 * D1) :=
    mul_le_mul_of_nonneg_left hD01 (by positivity)
  linarith

lemma extremalGraph_diff_lb {k q r : ℕ} (hk : 3 ≤ k) (hr1 : 1 ≤ r) (hrk : r < k) (hq : 100 * k ≤ q)
    {lam0 lam1 : ℝ}
    (h1_quad : lam1 ^ 2 - (k - 1 : ℝ) * lam1 = ((k * q : ℕ) : ℝ) + extG k r lam1)
    (h0_quad : lam0 ^ 2 - (k - 1 : ℝ) * lam0 = ((k * (q - 1) : ℕ) : ℝ) + extG k r lam0)
    (hlam0_ge : 9 * (k : ℝ) ≤ lam0) (hlam1_ge : 2 * (k : ℝ) ≤ lam1)
    {hr : ℝ} (h_ge : 100 * (k : ℝ) ^ 2 ≤ hr)
    (hupper : lam1 ^ 2 - (k - 1 : ℝ) * lam1 < hr) :
    (0.48 : ℝ) * (k : ℝ) / Real.sqrt hr ≤ lam1 - lam0 := by
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hkq_diff : ((k * q : ℕ) : ℝ) - ((k * (q - 1) : ℕ) : ℝ) = (k : ℝ) := by
    have h1 : k * (q - 1) + k = k * q := by
      have hq1 : 1 ≤ q := by omega
      zify [hq1]; ring
    have h2 : ((k * (q - 1) : ℕ) : ℝ) + (k : ℝ) = ((k * q : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  have hquad_diff : (lam1 - lam0) * (lam1 + lam0 - (k - 1 : ℝ)) =
      (k : ℝ) + (extG k r lam1 - extG k r lam0) := by
    calc
      (lam1 - lam0) * (lam1 + lam0 - (k - 1 : ℝ))
        = (lam1 ^ 2 - (k - 1 : ℝ) * lam1) - (lam0 ^ 2 - (k - 1 : ℝ) * lam0) := by ring
      _ = (((k * q : ℕ) : ℝ) + extG k r lam1) - (((k * (q - 1) : ℕ) : ℝ) + extG k r lam0) := by
          rw [h1_quad, h0_quad]
      _ = (k : ℝ) + (extG k r lam1 - extG k r lam0) := by linarith [hkq_diff]
  have hlam0_lt_lam1 : lam0 < lam1 := by
    have hkq0 : ((k * (q - 1) : ℕ) : ℝ) < ((k * q : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_lt_mul_of_pos_left (by omega : q - 1 < q) (by omega : 0 < k)
    by_contra hle
    push Not at hle
    have h12 : lam1 ^ 2 - (k - 1 : ℝ) * lam1 ≤ lam0 ^ 2 - (k - 1 : ℝ) * lam0 := by
      have : 0 ≤ (lam0 - lam1) * (lam0 + lam1 - (k - 1 : ℝ)) :=
        mul_nonneg (sub_nonneg.mpr hle) (by linarith)
      linarith
    have hg_anti : extG k r lam0 ≤ extG k r lam1 := by
      unfold extG
      have hden1 := extPoly_denom_pos hk hr1 hrk (by linarith : (k : ℝ) ≤ lam1)
      refine div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) ?_
      refine sub_le_sub_left ?_ _
      refine div_le_div_of_nonneg_left
        (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hrk.le)))
        (mul_pos (by linarith) (by linarith)) ?_
      nlinarith
    linarith
  have hg_diff_bound := extG_diff_le hk hr1 hrk hlam0_ge (le_of_lt hlam0_lt_lam1)
  have hsqrt_ge_10k : 10 * (k : ℝ) ≤ Real.sqrt hr := by
    refine Real.le_sqrt_of_sq_le ?_
    linarith
  have hh_pos : 0 < Real.sqrt hr := by linarith
  have hrt2 : Real.sqrt hr ^ 2 = hr := Real.sq_sqrt (by nlinarith)
  have hlam1_tight : lam1 ≤ Real.sqrt hr + ((k - 1 : ℝ) / 2) +
      ((k - 1 : ℝ) ^ 2 / (4 * Real.sqrt hr)) := by
    have hlhs : (lam1 - (k - 1 : ℝ) / 2) ^ 2 = lam1 ^ 2 - (k - 1 : ℝ) * lam1 + (k - 1 : ℝ) ^ 2 / 4 := by
      ring
    have hrhs : (Real.sqrt hr + (k - 1 : ℝ) ^ 2 / (4 * Real.sqrt hr)) ^ 2 =
        hr + (k - 1 : ℝ) ^ 2 / 2 + ((k - 1 : ℝ) ^ 2 / (4 * Real.sqrt hr)) ^ 2 := by
      field_simp
      rw [hrt2]
      ring
    have hpos_sq : 0 ≤ ((k - 1 : ℝ) ^ 2 / (4 * Real.sqrt hr)) ^ 2 := sq_nonneg _
    have hk2_pos : 0 < (k - 1 : ℝ) ^ 2 := sq_pos_of_pos (by linarith)
    have hsq : (lam1 - (k - 1 : ℝ) / 2) ^ 2 <
        (Real.sqrt hr + (k - 1 : ℝ) ^ 2 / (4 * Real.sqrt hr)) ^ 2 := by
      linarith
    have hpos_r : 0 ≤ Real.sqrt hr + (k - 1 : ℝ) ^ 2 / (4 * Real.sqrt hr) := by positivity
    have h1 : lam1 - (k - 1 : ℝ) / 2 < Real.sqrt hr + (k - 1 : ℝ) ^ 2 / (4 * Real.sqrt hr) := by
      by_contra hge
      push Not at hge
      have : (Real.sqrt hr + (k - 1 : ℝ) ^ 2 / (4 * Real.sqrt hr)) ^ 2 ≤
          (lam1 - (k - 1 : ℝ) / 2) ^ 2 := pow_le_pow_left₀ hpos_r hge 2
      linarith
    linarith
  have hk_sq : (k - 1 : ℝ) ^ 2 / (2 * Real.sqrt hr) ≤ 0.01 * Real.sqrt hr := by
    rw [div_le_iff₀ (by linarith)]
    have hsq1 : (k - 1 : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by nlinarith
    have hk2_le_hr : 100 * (k : ℝ) ^ 2 ≤ hr := h_ge
    have hsq2 : (k : ℝ) ^ 2 ≤ 0.01 * Real.sqrt hr ^ 2 := by
      rw [hrt2]
      linarith
    have hr_nn : 0 ≤ Real.sqrt hr ^ 2 := sq_nonneg _
    have hid : 0.01 * Real.sqrt hr * (2 * Real.sqrt hr) = 0.02 * Real.sqrt hr ^ 2 := by ring
    linarith [hsq1, hsq2, hid, hr_nn]
  have hsum_lam_ub : lam1 + lam0 - (k - 1 : ℝ) ≤ 2.01 * Real.sqrt hr := by
    have htwo : 2 * lam1 - (k - 1 : ℝ) ≤ 2 * Real.sqrt hr + (k - 1 : ℝ) ^ 2 / (2 * Real.sqrt hr) := by
      calc
        2 * lam1 - (k - 1 : ℝ) = 2 * (lam1 - (k - 1 : ℝ) / 2) := by ring
        _ ≤ 2 * (Real.sqrt hr + (k - 1 : ℝ) ^ 2 / (4 * Real.sqrt hr)) := by linarith [hlam1_tight]
        _ = 2 * Real.sqrt hr + (k - 1 : ℝ) ^ 2 / (2 * Real.sqrt hr) := by ring
    linarith
  rw [div_le_iff₀ hh_pos]
  have hnum_lb : 0.98 * (k : ℝ) ≤ (lam1 - lam0) * (lam1 + lam0 - (k - 1 : ℝ)) := by linarith
  have hlam_diff_nn : 0 ≤ lam1 - lam0 := sub_nonneg.mpr (le_of_lt hlam0_lt_lam1)
  have hprod_ub : (lam1 - lam0) * (lam1 + lam0 - (k - 1 : ℝ)) ≤
      (lam1 - lam0) * (2.01 * Real.sqrt hr) :=
    mul_le_mul_of_nonneg_left hsum_lam_ub hlam_diff_nn
  nlinarith

lemma extremalGraph_spectral_bounds {k q r : ℕ} (hk : 3 ≤ k) (hr1 : 1 ≤ r) (hrk : r < k)
    (hq : 100 * k ≤ q) :
    let h : ℕ := k.choose 2 + k * q + r
    let lam := OMA.S_arxiv_2609_13666.spectralRadius (ExtremalGraph k q r)
    (k : ℝ) ≤ lam ∧
    (h : ℝ) - (k : ℝ) ^ 2 < lam ^ 2 - (k - 1 : ℝ) * lam ∧
    lam ^ 2 - (k - 1 : ℝ) * lam < (h : ℝ) ∧
    Real.sqrt (h : ℝ) < lam ∧
    lam < Real.sqrt (h : ℝ) + (k : ℝ) ∧
    (0.48 : ℝ) * (k : ℝ) / Real.sqrt (h : ℝ) ≤
      lam - OMA.S_arxiv_2609_13666.spectralRadius (ExtremalGraph k (q - 1) r) := by
  intro h lam
  have hkq_ge : k ≤ q := by omega
  have hkm1_ge : k ≤ q - 1 := by omega
  obtain ⟨lam1, hL1, hU1, hroot1⟩ := exists_root_extPoly hk hr1 hrk hkq_ge
  obtain ⟨lam0, hL0, hU0, hroot0⟩ := exists_root_extPoly hk hr1 hrk hkm1_ge
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hlam1_ge_2k : 2 * (k : ℝ) ≤ lam1 := by
    have hsq : (2 * (k : ℝ)) ^ 2 ≤ ((k * q : ℕ) : ℝ) := by
      have h1 : 4 * k ^ 2 ≤ k * q := by nlinarith
      have hcast : ((4 * k ^ 2 : ℕ) : ℝ) ≤ ((k * q : ℕ) : ℝ) := by exact_mod_cast h1
      have h2 : ((4 * k ^ 2 : ℕ) : ℝ) = (2 * (k : ℝ)) ^ 2 := by push_cast; ring
      linarith
    have : 2 * (k : ℝ) ≤ Real.sqrt ((k * q : ℕ) : ℝ) := Real.le_sqrt_of_sq_le hsq
    linarith
  have hlam0_ge_9k : 9 * (k : ℝ) ≤ lam0 := by
    have hsq : (9 * (k : ℝ)) ^ 2 ≤ ((k * (q - 1) : ℕ) : ℝ) := by
      have h1 : 81 * k ≤ q - 1 := by omega
      have h2 : 81 * k ^ 2 ≤ k * (q - 1) := by nlinarith
      have hcast : ((81 * k ^ 2 : ℕ) : ℝ) ≤ ((k * (q - 1) : ℕ) : ℝ) := by exact_mod_cast h2
      have h3 : ((81 * k ^ 2 : ℕ) : ℝ) = (9 * (k : ℝ)) ^ 2 := by push_cast; ring
      linarith
    have : 9 * (k : ℝ) ≤ Real.sqrt ((k * (q - 1) : ℕ) : ℝ) := Real.le_sqrt_of_sq_le hsq
    linarith
  have hlam_eq : lam = lam1 :=
    spectralRadius_extremalGraph_eq hk hr1 hrk hkq_ge (by linarith) hroot1
  have hlam0_eq : OMA.S_arxiv_2609_13666.spectralRadius (ExtremalGraph k (q - 1) r) = lam0 :=
    spectralRadius_extremalGraph_eq hk hr1 hrk hkm1_ge (by linarith) hroot0
  rw [hlam_eq, hlam0_eq]
  have h1_quad : lam1 ^ 2 - (k - 1 : ℝ) * lam1 = ((k * q : ℕ) : ℝ) + extG k r lam1 := by
    have := hroot1; unfold extPoly at this; unfold extG; linarith
  have h0_quad : lam0 ^ 2 - (k - 1 : ℝ) * lam0 = ((k * (q - 1) : ℕ) : ℝ) + extG k r lam0 := by
    have := hroot0; unfold extPoly at this; unfold extG; linarith
  have hch_ge : (k : ℝ) ≤ ((k.choose 2 : ℕ) : ℝ) + r := by
    have h2 : k ≤ k.choose 2 + r := by
      rw [Nat.choose_two_right]
      have hmul : 2 * k ≤ k * (k - 1) := by
        nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ k)]
      have hdiv : k ≤ k * (k - 1) / 2 := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr (by linarith)
      omega
    exact_mod_cast h2
  have hh_cast : (h : ℝ) = ((k.choose 2 : ℕ) : ℝ) + ((k * q : ℕ) : ℝ) + r := by
    simp only [h]; push_cast; rfl
  have hch_lt_k2 : ((k.choose 2 : ℕ) : ℝ) + r < (k : ℝ) ^ 2 := by
    have hnat : k.choose 2 + r < k ^ 2 := by
      rw [Nat.choose_two_right]
      have hmul : 2 * (k * (k - 1) / 2) ≤ k * (k - 1) := Nat.mul_div_le _ 2
      have h1 : k * (k - 1) + k = k * k := by
        nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ k)]
      nlinarith
    exact_mod_cast hnat
  have hlower : (h : ℝ) - (k : ℝ) ^ 2 < lam1 ^ 2 - (k - 1 : ℝ) * lam1 := by
    have hg1 := extG_pos hk hr1 hrk (by linarith : (k : ℝ) ≤ lam1)
    rw [hh_cast]; linarith
  have hupper : lam1 ^ 2 - (k - 1 : ℝ) * lam1 < (h : ℝ) := by
    have hg1 := extG_lt_km1 hk hr1 hrk hlam1_ge_2k
    rw [hh_cast]; linarith
  have hsqrt_lt : Real.sqrt (h : ℝ) < lam1 := by
    have hlam1_pos : 0 < lam1 := by linarith
    have hsq_lt : (h : ℝ) < lam1 ^ 2 := by
      nlinarith [hlower, hlam1_ge_2k, hk3]
    exact (Real.sqrt_lt' hlam1_pos).mpr hsq_lt
  have hlt_sqrt_plus : lam1 < Real.sqrt (h : ℝ) + (k : ℝ) := by
    have hsq_le : ((k * q : ℕ) : ℝ) < (h : ℝ) := by
      rw [hh_cast]
      have : (0 : ℝ) < r := by exact_mod_cast hr1
      linarith [Nat.cast_nonneg (α := ℝ) (k.choose 2)]
    have hrt : Real.sqrt ((k * q : ℕ) : ℝ) < Real.sqrt (h : ℝ) :=
      Real.sqrt_lt_sqrt (Nat.cast_nonneg _) hsq_le
    linarith
  have hh_ge_100k2 : 100 * (k : ℝ) ^ 2 ≤ (h : ℝ) := by
    have hnat : 100 * k ^ 2 ≤ h := by
      simp only [h]; nlinarith
    have hcast : ((100 * k ^ 2 : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast hnat
    have h2 : ((100 * k ^ 2 : ℕ) : ℝ) = 100 * (k : ℝ) ^ 2 := by push_cast; ring
    linarith
  have hdiff_lb := extremalGraph_diff_lb hk hr1 hrk hq h1_quad h0_quad
    hlam0_ge_9k hlam1_ge_2k hh_ge_100k2 hupper
  exact ⟨by linarith, hlower, hupper, hsqrt_lt, hlt_sqrt_plus, hdiff_lb⟩

/-! ### Section 5 Helpers: Edge partitioning, vertex covers, and u* identities -/

lemma exists_vertexCover_of_edges {n : ℕ} (F : Finset (Sym2 (Fin n))) :
    ∃ K : Finset (Fin n), K.card ≤ F.card ∧
      ∀ u v : Fin n, s(u, v) ∈ F → u ∈ K ∨ v ∈ K := by
  classical
  refine ⟨F.image (fun e => (Quot.out e).1), Finset.card_image_le, fun u v huv => ?_⟩
  have hmem_out : (Quot.out s(u, v)).1 ∈ s(u, v) := by
    have hq : s((Quot.out s(u, v)).1, (Quot.out s(u, v)).2) = s(u, v) := Quot.out_eq s(u, v)
    have hm : (Quot.out s(u, v)).1 ∈ s((Quot.out s(u, v)).1, (Quot.out s(u, v)).2) := Sym2.mem_mk_left _ _
    rwa [hq] at hm
  rw [Sym2.mem_iff] at hmem_out
  rcases hmem_out with heq | heq
  · exact Or.inl (heq ▸ Finset.mem_image_of_mem _ huv)
  · exact Or.inr (heq ▸ Finset.mem_image_of_mem _ huv)

open Classical in
noncomputable def edgesWithin {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (S : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  H.edgeFinset.filter (fun e =>
    Sym2.lift ⟨fun u v => u ∈ S ∧ v ∈ S, fun _ _ => propext and_comm⟩ e)

open Classical in
noncomputable def edgesBetween {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (S T : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  H.edgeFinset.filter (fun e =>
    Sym2.lift ⟨fun u v => (u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S),
      fun _ _ => propext ⟨by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩,
        by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩⟩⟩ e)

lemma mem_edgesWithin {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (S : Finset (Fin n)) {u v : Fin n} :
    s(u, v) ∈ edgesWithin H S ↔ H.Adj u v ∧ u ∈ S ∧ v ∈ S := by
  simp only [edgesWithin, Finset.mem_filter, H.mem_edgeFinset, H.mem_edgeSet, Sym2.lift_mk]

lemma mem_edgesBetween {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (S T : Finset (Fin n)) {u v : Fin n} :
    s(u, v) ∈ edgesBetween H S T ↔ H.Adj u v ∧ ((u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S)) := by
  simp only [edgesBetween, Finset.mem_filter, H.mem_edgeFinset, H.mem_edgeSet, Sym2.lift_mk]

open Classical in
lemma edgesWithin_subset_edgeFinset {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (S : Finset (Fin n)) : edgesWithin H S ⊆ H.edgeFinset :=
  Finset.filter_subset _ _

lemma sum_within_weighted {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (S : Finset (Fin n)) (f : Fin n → Fin n → ℝ) (hcomm : ∀ u v, f u v = f v u) :
    (∑ u ∈ S, ∑ v ∈ S, if H.Adj u v then f u v else 0) =
      ∑ e ∈ edgesWithin H S, Sym2.lift ⟨fun u v => 2 * f u v, fun u v => by dsimp; rw [hcomm]⟩ e := by
  classical
  let w : Sym2 (Fin n) → ℝ :=
    Sym2.lift ⟨fun u v => 2 * f u v, fun u v => by dsimp; rw [hcomm]⟩
  have h1 : (∑ u ∈ S, ∑ v ∈ S, if H.Adj u v then f u v else 0) =
      ∑ p ∈ (S ×ˢ S).filter (fun p : Fin n × Fin n => H.Adj p.1 p.2), f p.1 p.2 := by
    rw [Finset.sum_filter, Finset.sum_product]
  rw [h1]
  have hmap : ∀ p ∈ (S ×ˢ S).filter (fun p : Fin n × Fin n => H.Adj p.1 p.2),
      s(p.1, p.2) ∈ edgesWithin H S := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    exact (mem_edgesWithin H S).mpr ⟨hp.2, hp.1.1, hp.1.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl (fun e he => ?_)
  induction e using Sym2.ind with
  | _ a b =>
    obtain ⟨hab, ha, hb⟩ := (mem_edgesWithin H S).mp he
    have hne : a ≠ b := H.ne_of_adj hab
    have hfib : ((S ×ˢ S).filter (fun p : Fin n × Fin n => H.Adj p.1 p.2)).filter
        (fun p : Fin n × Fin n => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq, Sym2.eq_iff]
      constructor
      · rintro ⟨_, h | h⟩
        · exact Or.inl h
        · exact Or.inr h
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨⟨ha, hb⟩, hab⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨⟨⟨hb, ha⟩, hab.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
    rw [hfib, Finset.sum_pair (by intro h; apply hne; exact (Prod.mk.inj h).1)]
    dsimp only [w]
    rw [Sym2.lift_mk, hcomm b a]
    ring

lemma two_mul_edgesWithin_card {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (S : Finset (Fin n)) :
    (∑ u ∈ S, ((S.filter (H.Adj u)).card : ℝ)) = 2 * ((edgesWithin H S).card : ℝ) := by
  have h1 := sum_within_weighted H S (fun _ _ => (1 : ℝ)) (fun _ _ => rfl)
  have hleft : (∑ u ∈ S, ((S.filter (H.Adj u)).card : ℝ)) =
      ∑ u ∈ S, ∑ v ∈ S, if H.Adj u v then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    push_cast
    rfl
  rw [hleft, h1]
  have hright : (∑ e ∈ edgesWithin H S,
      Sym2.lift ⟨fun _ _ => 2 * (1 : ℝ), fun _ _ => rfl⟩ e) =
      2 * ((edgesWithin H S).card : ℝ) := by
    have : ∀ e ∈ edgesWithin H S,
        Sym2.lift ⟨fun _ _ => 2 * (1 : ℝ), fun _ _ => rfl⟩ e = (2 : ℝ) := by
      intro e _
      induction e using Sym2.ind with
      | _ a b => simp [Sym2.lift_mk]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_comm]
  exact hright

lemma card_edgesBetween {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (S T : Finset (Fin n)) (hdisj : Disjoint S T) :
    (edgesBetween H S T).card = ∑ u ∈ S, (T.filter (H.Adj u)).card := by
  classical
  have h1 : ∑ u ∈ S, (T.filter (H.Adj u)).card =
      ((S ×ˢ T).filter (fun p : Fin n × Fin n => H.Adj p.1 p.2)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.card_filter]
  rw [h1]
  symm
  refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    exact (mem_edgesBetween H S T).mpr ⟨hp.2, Or.inl hp.1⟩
  · intro p1 hp1 p2 hp2 heq
    rw [Finset.mem_filter, Finset.mem_product] at hp1 hp2
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      exact Finset.disjoint_left.mp hdisj hp1.1.1 (h1 ▸ hp2.1.2)
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨hab, (⟨ha, hb⟩ | ⟨ha, hb⟩)⟩ := (mem_edgesBetween H S T).mp he
      · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩, rfl⟩
      · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hab.symm⟩,
          Sym2.eq_swap⟩

lemma card_edgesBetween_comm {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (S T : Finset (Fin n)) :
    edgesBetween H S T = edgesBetween H T S := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [mem_edgesBetween]
    tauto

lemma sum_between_weighted {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (S T : Finset (Fin n)) (hdisj : Disjoint S T)
    (f : Fin n → Fin n → ℝ) :
    (∑ u ∈ S, ∑ w ∈ T, if H.Adj u w then f u w else 0) =
      ∑ w ∈ T, ∑ u ∈ S, if H.Adj w u then f u w else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun u _ => ?_))
  by_cases h : H.Adj u w
  · simp [h, h.symm]
  · have h' : ¬ H.Adj w u := fun hs => h hs.symm
    simp [h, h']

lemma edgesWithin_partition_u_star {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (C : Finset (Fin n)) (u0 : Fin n) (hu0 : u0 ∈ C) :
    let U := C.filter (H.Adj u0)
    let W := (C.erase u0) \ U
    (edgesWithin H C).card =
      U.card + (edgesWithin H U).card + (∑ w ∈ W, (U.filter (H.Adj w)).card) +
        (edgesWithin H W).card := by
  intro U W
  classical
  have hu0U : u0 ∉ U := fun h => H.loopless.irrefl u0 (Finset.mem_filter.mp h).2
  have hu0W : u0 ∉ W := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
  have hdisj_UW : Disjoint U W := disjoint_sdiff_self_right
  have hdisj_u0U : Disjoint ({u0} : Finset (Fin n)) U := Finset.disjoint_singleton_left.mpr hu0U
  have hC_eq : C = insert u0 (U ∪ W) := by
    ext v
    simp only [Finset.mem_insert, Finset.mem_union, U, W, Finset.mem_sdiff, Finset.mem_erase,
      Finset.mem_filter]
    constructor
    · intro hv
      by_cases hvu : v = u0
      · exact Or.inl hvu
      · by_cases hadj : H.Adj u0 v
        · exact Or.inr (Or.inl ⟨hv, hadj⟩)
        · exact Or.inr (Or.inr ⟨⟨hvu, hv⟩, fun h => hadj h.2⟩)
    · rintro (rfl | ⟨hv, _⟩ | ⟨⟨_, hv⟩, _⟩) <;> assumption
  let E1 := edgesBetween H {u0} U
  let E2 := edgesWithin H U
  let E3 := edgesBetween H U W
  let E4 := edgesWithin H W
  have hE_eq : edgesWithin H C = E1 ∪ E2 ∪ E3 ∪ E4 := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Finset.mem_union, mem_edgesWithin, mem_edgesBetween, Finset.mem_singleton, E1, E2, E3, E4]
      constructor
      · rintro ⟨hab, haC, hbC⟩
        have hne : a ≠ b := H.ne_of_adj hab
        rw [hC_eq] at haC hbC
        rcases Finset.mem_insert.mp haC with rfl | haUW <;>
          rcases Finset.mem_insert.mp hbC with rfl | hbUW
        · exact absurd rfl hne
        · have hbU : b ∈ U := Finset.mem_filter.mpr ⟨by rw [hC_eq]; exact Finset.mem_insert_of_mem hbUW, hab⟩
          left; left; left; exact ⟨hab, Or.inl ⟨rfl, hbU⟩⟩
        · have haU : a ∈ U := Finset.mem_filter.mpr ⟨by rw [hC_eq]; exact Finset.mem_insert_of_mem haUW, hab.symm⟩
          left; left; left; exact ⟨hab, Or.inr ⟨haU, rfl⟩⟩
        · rcases Finset.mem_union.mp haUW with haU | haW <;>
            rcases Finset.mem_union.mp hbUW with hbU | hbW
          · left; left; right; exact ⟨hab, haU, hbU⟩
          · left; right; exact ⟨hab, Or.inl ⟨haU, hbW⟩⟩
          · left; right; exact ⟨hab, Or.inr ⟨haW, hbU⟩⟩
          · right; exact ⟨hab, haW, hbW⟩
      · rintro (((⟨hab, (⟨rfl, hb⟩ | ⟨ha, rfl⟩)⟩ | ⟨hab, ha, hb⟩) | ⟨hab, (⟨ha, hb⟩ | ⟨ha, hb⟩)⟩) | ⟨hab, ha, hb⟩)
        · exact ⟨hab, hu0, (Finset.mem_filter.mp hb).1⟩
        · exact ⟨hab, (Finset.mem_filter.mp ha).1, hu0⟩
        · exact ⟨hab, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp hb).1⟩
        · exact ⟨hab, (Finset.mem_filter.mp ha).1, (Finset.mem_erase.mp (Finset.mem_sdiff.mp hb).1).2⟩
        · exact ⟨hab, (Finset.mem_erase.mp (Finset.mem_sdiff.mp ha).1).2, (Finset.mem_filter.mp hb).1⟩
        · exact ⟨hab, (Finset.mem_erase.mp (Finset.mem_sdiff.mp ha).1).2,
            (Finset.mem_erase.mp (Finset.mem_sdiff.mp hb).1).2⟩
  have h12 : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨_, (⟨ha0, _⟩ | ⟨_, hb0⟩)⟩ := (mem_edgesBetween H {u0} U).mp h1
      · rw [Finset.mem_singleton] at ha0; subst ha0; exact hu0U ((mem_edgesWithin H U).mp h2).2.1
      · rw [Finset.mem_singleton] at hb0; subst hb0; exact hu0U ((mem_edgesWithin H U).mp h2).2.2
  have h12_3 : Disjoint (E1 ∪ E2) E3 := by
    rw [Finset.disjoint_left]
    intro e h12' h3
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨_, (⟨haU, hbW⟩ | ⟨haW, hbU⟩)⟩ := (mem_edgesBetween H U W).mp h3
      · rcases Finset.mem_union.mp h12' with h1 | h2
        · obtain ⟨_, (⟨ha0, _⟩ | ⟨_, hb0⟩)⟩ := (mem_edgesBetween H {u0} U).mp h1
          · rw [Finset.mem_singleton] at ha0; subst ha0; exact hu0U haU
          · rw [Finset.mem_singleton] at hb0; subst hb0; exact hu0W hbW
        · exact Finset.disjoint_left.mp hdisj_UW ((mem_edgesWithin H U).mp h2).2.2 hbW
      · rcases Finset.mem_union.mp h12' with h1 | h2
        · obtain ⟨_, (⟨ha0, _⟩ | ⟨_, hb0⟩)⟩ := (mem_edgesBetween H {u0} U).mp h1
          · rw [Finset.mem_singleton] at ha0; subst ha0; exact hu0W haW
          · rw [Finset.mem_singleton] at hb0; subst hb0; exact hu0U hbU
        · exact Finset.disjoint_left.mp hdisj_UW ((mem_edgesWithin H U).mp h2).2.1 haW
  have h123_4 : Disjoint (E1 ∪ E2 ∪ E3) E4 := by
    rw [Finset.disjoint_left]
    intro e h123 h4
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨_, haW, hbW⟩ := (mem_edgesWithin H W).mp h4
      rcases Finset.mem_union.mp h123 with h12' | h3
      · rcases Finset.mem_union.mp h12' with h1 | h2
        · obtain ⟨_, (⟨ha0, _⟩ | ⟨_, hb0⟩)⟩ := (mem_edgesBetween H {u0} U).mp h1
          · rw [Finset.mem_singleton] at ha0; subst ha0; exact hu0W haW
          · rw [Finset.mem_singleton] at hb0; subst hb0; exact hu0W hbW
        · exact Finset.disjoint_left.mp hdisj_UW ((mem_edgesWithin H U).mp h2).2.1 haW
      · obtain ⟨_, (⟨haU, _⟩ | ⟨_, hbU⟩)⟩ := (mem_edgesBetween H U W).mp h3
        · exact Finset.disjoint_left.mp hdisj_UW haU haW
        · exact Finset.disjoint_left.mp hdisj_UW hbU hbW
  rw [hE_eq, Finset.card_union_of_disjoint h123_4, Finset.card_union_of_disjoint h12_3,
    Finset.card_union_of_disjoint h12]
  have hE1_card : E1.card = U.card := by
    rw [card_edgesBetween H {u0} U hdisj_u0U, Finset.sum_singleton]
    congr 1
    exact Finset.filter_true_of_mem (fun v hv => (Finset.mem_filter.mp hv).2)
  have hE3_card : E3.card = ∑ w ∈ W, (U.filter (H.Adj w)).card := by
    dsimp only [E3]
    rw [card_edgesBetween_comm, card_edgesBetween H W U hdisj_UW.symm]
  rw [hE1_card, hE3_card]

lemma u_star_spectral_identities {n k : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (C : Finset (Fin n)) (x : Fin n → ℝ) (rho : ℝ)
    (hx_nn : ∀ v, 0 ≤ x v) (hx_pos : ∀ v, 0 < x v ↔ v ∈ C)
    (hx_eig : (H.adjMatrix ℝ).mulVec x = rho • x)
    (hclosed : ∀ u ∈ C, ∀ v, H.Adj u v → v ∈ C)
    (u0 : Fin n) (hu0 : u0 ∈ C) (hmax : ∀ v ∈ C, x v ≤ x u0) :
    let M := x u0
    let y : Fin n → ℝ := fun v => x v / M
    let U := C.filter (H.Adj u0)
    let W := (C.erase u0) \ U
    let hC := (edgesWithin H C).card
    0 < M ∧
    (∀ v, 0 ≤ y v) ∧
    (∀ v, y v ≤ 1) ∧
    y u0 = 1 ∧
    (∀ v, 0 < y v ↔ v ∈ C) ∧
    (H.adjMatrix ℝ).mulVec y = rho • y ∧
    (∑ v ∈ U, y v = rho) ∧
    (rho ^ 2 = (U.card : ℝ) + ∑ v ∈ U, ((U.filter (H.Adj v)).card : ℝ) * y v +
      ∑ w ∈ W, ((U.filter (H.Adj w)).card : ℝ) * y w) ∧
    (rho ^ 2 - (k - 1 : ℝ) * rho - (hC : ℝ) =
      (∑ v ∈ U, (((U.filter (H.Adj v)).card : ℝ) - (k - 1 : ℝ)) * y v -
        ((edgesWithin H U).card : ℝ)) -
      ∑ w ∈ W, ((U.filter (H.Adj w)).card : ℝ) * (1 - y w) -
      ((edgesWithin H W).card : ℝ)) ∧
    (rho ^ 2 ≤ (hC : ℝ) + ((edgesWithin H U).card : ℝ) - ((edgesWithin H W).card : ℝ)) := by
  intro M y U W hC
  classical
  have hM : 0 < M := (hx_pos u0).mpr hu0
  have hy_nn : ∀ v, 0 ≤ y v := fun v => div_nonneg (hx_nn v) (le_of_lt hM)
  have hy_le1 : ∀ v, y v ≤ 1 := by
    intro v
    by_cases hv : v ∈ C
    · exact (div_le_one hM).mpr (hmax v hv)
    · have hxv : x v = 0 := le_antisymm (le_of_not_gt (fun h => hv ((hx_pos v).mp h))) (hx_nn v)
      simp [y, hxv]
  have hy_u0 : y u0 = 1 := div_self (ne_of_gt hM)
  have hy_pos : ∀ v, 0 < y v ↔ v ∈ C := fun v => by
    rw [← hx_pos v]
    exact div_pos_iff_of_pos_right hM
  have hy_eig : (H.adjMatrix ℝ).mulVec y = rho • y := by
    ext u
    have h2 := congrFun hx_eig u
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h2 ⊢
    calc
      ∑ v : Fin n, (H.adjMatrix ℝ) u v * (x v / M)
        = (∑ v : Fin n, (H.adjMatrix ℝ) u v * x v) / M := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl (fun v _ => by ring)
      _ = (rho * x u) / M := by rw [h2]
      _ = rho * (x u / M) := by ring
  have hrow_C : ∀ u ∈ C, (∑ v ∈ C, if H.Adj u v then y v else 0) = rho * y u := by
    intro u hu
    have h1 := congrFun hy_eig u
    simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Pi.smul_apply, smul_eq_mul,
      ite_mul, one_mul, zero_mul] at h1
    rw [← h1, ← Finset.sum_subset (Finset.subset_univ C)]
    intro v _ hvC
    have hno : ¬ H.Adj u v := fun h => hvC (hclosed u hu v h)
    simp [hno]
  have hu0U : u0 ∉ U := fun h => H.loopless.irrefl u0 (Finset.mem_filter.mp h).2
  have hdisj_UW : Disjoint U W := disjoint_sdiff_self_right
  have hC_eq : C = insert u0 (U ∪ W) := by
    ext v
    simp only [Finset.mem_insert, Finset.mem_union, U, W, Finset.mem_sdiff, Finset.mem_erase,
      Finset.mem_filter]
    constructor
    · intro hv
      by_cases hvu : v = u0
      · exact Or.inl hvu
      · by_cases hadj : H.Adj u0 v
        · exact Or.inr (Or.inl ⟨hv, hadj⟩)
        · exact Or.inr (Or.inr ⟨⟨hvu, hv⟩, fun h => hadj h.2⟩)
    · rintro (rfl | ⟨hv, _⟩ | ⟨⟨_, hv⟩, _⟩) <;> assumption
  have hu0_notin_UW : u0 ∉ U ∪ W := by
    simp only [Finset.mem_union, U, W, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter]
    rintro (⟨_, h⟩ | ⟨⟨h, _⟩, _⟩)
    · exact H.loopless.irrefl u0 h
    · exact h rfl
  have hsum_U : ∑ v ∈ U, y v = rho := by
    have h0 := hrow_C u0 hu0
    rw [hy_u0, mul_one] at h0
    rw [← h0, hC_eq, Finset.sum_insert hu0_notin_UW, Finset.sum_union hdisj_UW]
    have h_u0 : (if H.Adj u0 u0 then y u0 else 0) = 0 := by simp [H.loopless.irrefl u0]
    have h_U : (∑ v ∈ U, if H.Adj u0 v then y v else 0) = ∑ v ∈ U, y v :=
      Finset.sum_congr rfl (fun v hv => if_pos (Finset.mem_filter.mp hv).2)
    have h_W : (∑ w ∈ W, if H.Adj u0 w then y w else 0) = 0 := by
      refine Finset.sum_eq_zero (fun w hw => ?_)
      have hnw : ¬ H.Adj u0 w := by
        intro hadj
        have hwC : w ∈ C := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).2
        exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_filter.mpr ⟨hwC, hadj⟩)
      simp [hnw]
    rw [h_u0, h_U, h_W, zero_add, add_zero]
  have hrho_sq : rho ^ 2 = (U.card : ℝ) + ∑ v ∈ U, ((U.filter (H.Adj v)).card : ℝ) * y v +
      ∑ w ∈ W, ((U.filter (H.Adj w)).card : ℝ) * y w := by
    have h1 : rho ^ 2 = ∑ v ∈ U, rho * y v := by
      rw [← Finset.mul_sum, hsum_U, sq]
    rw [h1]
    have hsplit : ∀ v ∈ U, rho * y v =
        1 + (∑ u ∈ U, if H.Adj v u then y u else 0) +
          (∑ w ∈ W, if H.Adj v w then y w else 0) := by
      intro v hv
      have hvC : v ∈ C := (Finset.mem_filter.mp hv).1
      have hva : H.Adj v u0 := (Finset.mem_filter.mp hv).2.symm
      rw [← hrow_C v hvC, hC_eq, Finset.sum_insert hu0_notin_UW, Finset.sum_union hdisj_UW]
      simp [hva, hy_u0, add_assoc]
    calc
      ∑ v ∈ U, rho * y v
        = ∑ v ∈ U, (1 + (∑ u ∈ U, if H.Adj v u then y u else 0) +
            (∑ w ∈ W, if H.Adj v w then y w else 0)) := Finset.sum_congr rfl hsplit
      _ = (U.card : ℝ) + (∑ v ∈ U, ∑ u ∈ U, if H.Adj v u then y u else 0) +
            (∑ v ∈ U, ∑ w ∈ W, if H.Adj v w then y w else 0) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = (U.card : ℝ) + (∑ u ∈ U, ((U.filter (H.Adj u)).card : ℝ) * y u) +
            (∑ w ∈ W, ((U.filter (H.Adj w)).card : ℝ) * y w) := by
          congr 1
          · congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun u _ => ?_)
            have heq : (∑ v ∈ U, if H.Adj v u then y u else 0) =
                ∑ v ∈ U, if H.Adj u v then y u else 0 := by
              refine Finset.sum_congr rfl (fun v _ => ?_)
              by_cases h : H.Adj v u
              · simp [h, h.symm]
              · have h' : ¬ H.Adj u v := fun hs => h hs.symm
                simp [h, h']
            rw [heq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          · rw [sum_between_weighted H U W hdisj_UW (fun _ w => y w)]
            refine Finset.sum_congr rfl (fun w _ => ?_)
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hpart := edgesWithin_partition_u_star H C u0 hu0
  dsimp only at hpart
  have hpart_r : (hC : ℝ) = (U.card : ℝ) + ((edgesWithin H U).card : ℝ) +
      (∑ w ∈ W, ((U.filter (H.Adj w)).card : ℝ)) + ((edgesWithin H W).card : ℝ) := by
    have hnat : hC = U.card + (edgesWithin H U).card + (∑ w ∈ W, (U.filter (H.Adj w)).card) +
        (edgesWithin H W).card := hpart
    exact_mod_cast hnat
  have hquad_id : rho ^ 2 - (k - 1 : ℝ) * rho - (hC : ℝ) =
      (∑ v ∈ U, (((U.filter (H.Adj v)).card : ℝ) - (k - 1 : ℝ)) * y v -
        ((edgesWithin H U).card : ℝ)) -
      ∑ w ∈ W, ((U.filter (H.Adj w)).card : ℝ) * (1 - y w) -
      ((edgesWithin H W).card : ℝ) := by
    have hkrho : (k - 1 : ℝ) * rho = ∑ v ∈ U, (k - 1 : ℝ) * y v := by
      rw [← Finset.mul_sum, hsum_U]
    have hU_sub : ∑ v ∈ U, (((U.filter (H.Adj v)).card : ℝ) - (k - 1 : ℝ)) * y v =
        (∑ v ∈ U, ((U.filter (H.Adj v)).card : ℝ) * y v) - (k - 1 : ℝ) * rho := by
      rw [hkrho, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun v _ => by ring)
    have hW_sub : ∑ w ∈ W, ((U.filter (H.Adj w)).card : ℝ) * (1 - y w) =
        (∑ w ∈ W, ((U.filter (H.Adj w)).card : ℝ)) -
          (∑ w ∈ W, ((U.filter (H.Adj w)).card : ℝ) * y w) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun w _ => by ring)
    rw [hrho_sq, hpart_r, hU_sub, hW_sub]
    ring
  have hsq_ub : rho ^ 2 ≤ (hC : ℝ) + ((edgesWithin H U).card : ℝ) - ((edgesWithin H W).card : ℝ) := by
    have h1 : ∑ v ∈ U, ((U.filter (H.Adj v)).card : ℝ) * y v ≤
        ∑ v ∈ U, ((U.filter (H.Adj v)).card : ℝ) := by
      refine Finset.sum_le_sum (fun v _ => ?_)
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hy_le1 v)
    have h1' : ∑ v ∈ U, ((U.filter (H.Adj v)).card : ℝ) = 2 * ((edgesWithin H U).card : ℝ) :=
      two_mul_edgesWithin_card H U
    have h2 : ∑ w ∈ W, ((U.filter (H.Adj w)).card : ℝ) * y w ≤
        ∑ w ∈ W, ((U.filter (H.Adj w)).card : ℝ) := by
      refine Finset.sum_le_sum (fun w _ => ?_)
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hy_le1 w)
    linarith [hrho_sq, hpart_r, h1, h1', h2]
  exact ⟨hM, hy_nn, hy_le1, hy_u0, hy_pos, hy_eig, hsum_U, hrho_sq, hquad_id, hsq_ub⟩

/-! ### Section 6: Bounded vertex cover when |A_{1/4}| ≤ 2000 k -/

def C0_sec6 (k : ℕ) : ℕ := 2000 * k

def R0_sec6 (k : ℕ) : ℕ :=
  (C0_sec6 k) ^ 2 + k * C0_sec6 k * (C0_sec6 k).choose k + k ^ 2 + 1

def C_sec6 (k : ℕ) : ℕ :=
  1 + C0_sec6 k + (k - 2 + 2 * R0_sec6 k + 16 * k * R0_sec6 k) + (5 * R0_sec6 k + k)

def M_sec6 (k : ℕ) : ℕ := (R0_sec6 k + C0_sec6 k * k + 1) ^ 2

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b := by
      have hs := Finset.sum_sdiff (Finset.subset_union_left : t a ⊆ t a ∪ s.biUnion t) (f := f)
      have hsub : (t a ∪ s.biUnion t) \ t a ⊆ s.biUnion t := fun b hb => by
        rcases Finset.mem_sdiff.mp hb with ⟨hb1, hb2⟩
        exact (Finset.mem_union.mp hb1).resolve_left hb2
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun b _ _ => hf b)
      linarith
    linarith

set_option maxHeartbeats 800000 in
lemma section6_small_A {k n : ℕ} (hk : 3 ≤ k) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hfree : IsWheelFree k H)
    (hM6 : (M_sec6 k : ℝ) ≤ (H.edgeSet.ncard : ℝ))
    (hsqrt_lt : Real.sqrt (H.edgeSet.ncard : ℝ) < OMA.S_arxiv_2609_13666.spectralRadius H)
    (hquad : (H.edgeSet.ncard : ℝ) - (k : ℝ) ^ 2 <
      OMA.S_arxiv_2609_13666.spectralRadius H ^ 2 -
        (k - 1 : ℝ) * OMA.S_arxiv_2609_13666.spectralRadius H)
    (C : Finset (Fin n)) (x : Fin n → ℝ)
    (hx_nn : ∀ v, 0 ≤ x v) (hx_pos : ∀ v, 0 < x v ↔ v ∈ C)
    (hx_eig : (H.adjMatrix ℝ).mulVec x = OMA.S_arxiv_2609_13666.spectralRadius H • x)
    (hclosed : ∀ u ∈ C, ∀ v, H.Adj u v → v ∈ C)
    (u0 : Fin n) (hu0 : u0 ∈ C) (hmax : ∀ v ∈ C, x v ≤ x u0)
    (hA_le : ((C.filter (H.Adj u0)).filter (fun v => (1 / 4 : ℝ) < x v / x u0)).card ≤ C0_sec6 k)
    (hout_edges : (H.edgeFinset \ edgesWithin H C).card ≤ k - 1) :
    ∃ K : Finset (Fin n), K.card ≤ C_sec6 k ∧ ∀ u v : Fin n, H.Adj u v → u ∈ K ∨ v ∈ K := by
  classical
  let rho := OMA.S_arxiv_2609_13666.spectralRadius H
  obtain ⟨hM, hy_nn, hy_le1, hy_u0, hy_pos, hy_eig, hsum_U, hrho_sq, hquad_id, _⟩ :=
    u_star_spectral_identities (k := k) H C x rho hx_nn hx_pos hx_eig hclosed u0 hu0 hmax
  let y : Fin n → ℝ := fun v => x v / x u0
  let U := C.filter (H.Adj u0)
  let W := (C.erase u0) \ U
  let A := U.filter (fun v => (1 / 4 : ℝ) < y v)
  let B := U \ A
  have hdisj_AB : Disjoint A B := disjoint_sdiff_self_right
  have hU_eq_AB : A ∪ B = U := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
  have hB_le : ∀ s ∈ B, y s ≤ (1 / 4 : ℝ) := by
    intro s hs
    have hsU : s ∈ U := (Finset.mem_sdiff.mp hs).1
    have hnot : ¬ (1 / 4 : ℝ) < y s := fun h => (Finset.mem_sdiff.mp hs).2 (Finset.mem_filter.mpr ⟨hsU, h⟩)
    exact le_of_not_gt hnot
  have hrho_pos : 0 < rho := lt_of_le_of_lt (Real.sqrt_nonneg _) hsqrt_lt
  have hC_le_h : ((edgesWithin H C).card : ℝ) ≤ (H.edgeSet.ncard : ℝ) := by
    rw [← card_edgeFinset_eq_ncard H]
    exact_mod_cast Finset.card_le_card (edgesWithin_subset_edgeFinset H C)
  have hquad_C : -(k : ℝ) ^ 2 < rho ^ 2 - (k - 1 : ℝ) * rho - ((edgesWithin H C).card : ℝ) := by
    linarith
  have hAB_sum_id : 2 * (∑ v ∈ U, ((U.filter (H.Adj v)).card : ℝ) * y v -
      ((edgesWithin H U).card : ℝ)) =
      ∑ u ∈ U, ∑ v ∈ U, if H.Adj u v then y u + y v - 1 else 0 := by
    have hdeg_sum : ∑ u ∈ U, ∑ v ∈ U, (if H.Adj u v then y u else 0) =
        ∑ u ∈ U, ((U.filter (H.Adj u)).card : ℝ) * y u := by
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hdeg_sum2 : ∑ u ∈ U, ∑ v ∈ U, (if H.Adj u v then y v else 0) =
        ∑ v ∈ U, ((U.filter (H.Adj v)).card : ℝ) * y v := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      have : (∑ u ∈ U, if H.Adj u v then y v else 0) = ∑ u ∈ U, if H.Adj v u then y v else 0 := by
        refine Finset.sum_congr rfl (fun u _ => ?_)
        by_cases h : H.Adj u v
        · simp [h, h.symm]
        · have h' : ¬ H.Adj v u := fun hs => h hs.symm
          simp [h, h']
      rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h1_sum : ∑ u ∈ U, ∑ v ∈ U, (if H.Adj u v then (1 : ℝ) else 0) =
        2 * ((edgesWithin H U).card : ℝ) := by
      have h0 := two_mul_edgesWithin_card H U
      rw [← h0]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcomb : (∑ u ∈ U, ∑ v ∈ U, if H.Adj u v then y u + y v - 1 else 0) =
        (∑ u ∈ U, ∑ v ∈ U, if H.Adj u v then y u else 0) +
        (∑ u ∈ U, ∑ v ∈ U, if H.Adj u v then y v else 0) -
        (∑ u ∈ U, ∑ v ∈ U, if H.Adj u v then (1 : ℝ) else 0) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
      split_ifs <;> ring
    rw [hcomb, hdeg_sum, hdeg_sum2, h1_sum]
    ring
  have hAA_ub : (∑ u ∈ A, ∑ v ∈ A, if H.Adj u v then y u + y v - 1 else 0) ≤
      ((C0_sec6 k : ℝ) ^ 2) := by
    calc
      ∑ u ∈ A, ∑ v ∈ A, (if H.Adj u v then y u + y v - 1 else 0)
        ≤ ∑ u ∈ A, ∑ v ∈ A, (1 : ℝ) := by
          refine Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => ?_))
          split_ifs
          · linarith [hy_le1 u, hy_le1 v]
          · norm_num
      _ = (A.card : ℝ) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul, sq]
      _ ≤ (C0_sec6 k : ℝ) ^ 2 := by
          gcongr
  have hAB_ub : (∑ u ∈ A, ∑ s ∈ B, if H.Adj u s then y u + y s - 1 else 0) ≤
      ∑ s ∈ B, ((A.filter (H.Adj s)).card : ℝ) * y s := by
    rw [sum_between_weighted H A B hdisj_AB (fun u s => y u + y s - 1)]
    refine Finset.sum_le_sum (fun s _ => ?_)
    calc
      ∑ u ∈ A, (if H.Adj s u then y u + y s - 1 else 0)
        ≤ ∑ u ∈ A, (if H.Adj s u then y s else 0) := by
          refine Finset.sum_le_sum (fun u _ => ?_)
          split_ifs
          · linarith [hy_le1 u]
          · rfl
      _ = ((A.filter (H.Adj s)).card : ℝ) * y s := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hBA_ub : (∑ s ∈ B, ∑ u ∈ A, if H.Adj s u then y s + y u - 1 else 0) ≤
      ∑ s ∈ B, ((A.filter (H.Adj s)).card : ℝ) * y s := by
    refine Finset.sum_le_sum (fun s _ => ?_)
    calc
      ∑ u ∈ A, (if H.Adj s u then y s + y u - 1 else 0)
        ≤ ∑ u ∈ A, (if H.Adj s u then y s else 0) := by
          refine Finset.sum_le_sum (fun u _ => ?_)
          split_ifs
          · linarith [hy_le1 u]
          · rfl
      _ = ((A.filter (H.Adj s)).card : ℝ) * y s := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hBB_ub : (∑ s ∈ B, ∑ t ∈ B, if H.Adj s t then y s + y t - 1 else 0) ≤
      -((edgesWithin H B).card : ℝ) := by
    have h1 : (∑ s ∈ B, ∑ t ∈ B, if H.Adj s t then y s + y t - 1 else 0) ≤
        ∑ s ∈ B, ∑ t ∈ B, (if H.Adj s t then (-(1 / 2 : ℝ)) else 0) := by
      refine Finset.sum_le_sum (fun s hs => Finset.sum_le_sum (fun t ht => ?_))
      split_ifs
      · linarith [hB_le s hs, hB_le t ht]
      · rfl
    have h2 : (∑ s ∈ B, ∑ t ∈ B, if H.Adj s t then (-(1 / 2 : ℝ)) else 0) =
        -((edgesWithin H B).card : ℝ) := by
      have h0 := two_mul_edgesWithin_card H B
      calc
        ∑ s ∈ B, ∑ t ∈ B, (if H.Adj s t then (-(1 / 2 : ℝ)) else 0)
          = (-(1 / 2 : ℝ)) * ∑ s ∈ B, ((B.filter (H.Adj s)).card : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun s _ => ?_)
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            ring
        _ = (-(1 / 2 : ℝ)) * (2 * ((edgesWithin H B).card : ℝ)) := by rw [h0]
        _ = -((edgesWithin H B).card : ℝ) := by ring
    exact h1.trans_eq h2
  have hU_term_ub : ∑ v ∈ U, (((U.filter (H.Adj v)).card : ℝ) - (k - 1 : ℝ)) * y v -
      ((edgesWithin H U).card : ℝ) ≤
      (C0_sec6 k : ℝ) ^ 2 / 2 +
        ∑ s ∈ B, (((A.filter (H.Adj s)).card : ℝ) - (k - 1 : ℝ)) * y s -
        ((edgesWithin H B).card : ℝ) / 2 := by
    have hsplit : (∑ u ∈ U, ∑ v ∈ U, if H.Adj u v then y u + y v - 1 else 0) =
        (∑ u ∈ A, ∑ v ∈ A, if H.Adj u v then y u + y v - 1 else 0) +
        (∑ u ∈ A, ∑ s ∈ B, if H.Adj u s then y u + y s - 1 else 0) +
        (∑ s ∈ B, ∑ u ∈ A, if H.Adj s u then y s + y u - 1 else 0) +
        (∑ s ∈ B, ∑ t ∈ B, if H.Adj s t then y s + y t - 1 else 0) := by
      rw [← hU_eq_AB, Finset.sum_union hdisj_AB]
      simp_rw [Finset.sum_union hdisj_AB]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      ring
    have hU_y : ∑ v ∈ U, (k - 1 : ℝ) * y v =
        ∑ v ∈ A, (k - 1 : ℝ) * y v + ∑ s ∈ B, (k - 1 : ℝ) * y s := by
      rw [← hU_eq_AB, Finset.sum_union hdisj_AB]
    have hA_y_nn : 0 ≤ ∑ v ∈ A, (k - 1 : ℝ) * y v :=
      Finset.sum_nonneg (fun v _ => mul_nonneg (by
        have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
        linarith) (hy_nn v))
    have hcomb_U : ∑ v ∈ U, (((U.filter (H.Adj v)).card : ℝ) - (k - 1 : ℝ)) * y v -
        ((edgesWithin H U).card : ℝ) =
        (∑ v ∈ U, ((U.filter (H.Adj v)).card : ℝ) * y v - ((edgesWithin H U).card : ℝ)) -
          ∑ v ∈ U, (k - 1 : ℝ) * y v := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    have hB_comb : ∑ s ∈ B, (((A.filter (H.Adj s)).card : ℝ) - (k - 1 : ℝ)) * y s =
        (∑ s ∈ B, ((A.filter (H.Adj s)).card : ℝ) * y s) - ∑ s ∈ B, (k - 1 : ℝ) * y s := by
      simp only [sub_mul, Finset.sum_sub_distrib]
    linarith [hAB_sum_id, hsplit, hAA_ub, hAB_ub, hBA_ub, hBB_ub, hU_y, hA_y_nn, hcomb_U, hB_comb]
  let B0 := B.filter (fun s => (A.filter (H.Adj s)).card = 0)
  let B1 := B.filter (fun s => 1 ≤ (A.filter (H.Adj s)).card ∧ (A.filter (H.Adj s)).card ≤ k - 1)
  let B2 := B.filter (fun s => k ≤ (A.filter (H.Adj s)).card)
  have hno_AB : ∀ S ⊆ B, S.card = k → ∀ T ⊆ A, T.card = k → Disjoint S T →
      ∃ u ∈ S, ∃ w ∈ T, ¬ H.Adj u w := by
    intro S hSB hSc T hTA hTc hdisj_ST
    exact not_exists_Kkk_in_nbrs hk H hfree u0 S T hdisj_ST (le_of_eq hSc.symm)
      (le_of_eq hTc.symm)
      (fun a ha => (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hSB ha)).1).2)
      (fun b hb => (Finset.mem_filter.mp (Finset.mem_filter.mp (hTA hb)).1).2)
  have hB2_card : B2.card ≤ (k - 1) * (C0_sec6 k).choose k := by
    have hk1 : 1 ≤ k := by omega
    have hkst := kst_sum_choose hk1 H B A hno_AB
    have h1 : B2.card ≤ ∑ s ∈ B2, (A.filter (H.Adj s)).card.choose k := by
      calc
        B2.card = ∑ _s ∈ B2, 1 := by simp
        _ ≤ ∑ s ∈ B2, (A.filter (H.Adj s)).card.choose k := by
          refine Finset.sum_le_sum (fun s hs => ?_)
          exact Nat.choose_pos (Finset.mem_filter.mp hs).2
    have h2 : ∑ s ∈ B2, (A.filter (H.Adj s)).card.choose k ≤
        ∑ s ∈ B, (A.filter (H.Adj s)).card.choose k :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have h3 : (k - 1) * A.card.choose k ≤ (k - 1) * (C0_sec6 k).choose k :=
      Nat.mul_le_mul_left _ (Nat.choose_le_choose k hA_le)
    exact h1.trans (h2.trans (hkst.trans h3))
  have hB_part_sum : ∑ s ∈ B, (((A.filter (H.Adj s)).card : ℝ) - (k - 1 : ℝ)) * y s ≤
      (k * C0_sec6 k * (C0_sec6 k).choose k : ℝ) -
        (k - 1 : ℝ) * ∑ s ∈ B0, y s := by
    have hB_union : B = B0 ∪ (B1 ∪ B2) := by
      ext s
      simp only [Finset.mem_union, Finset.mem_filter, B0, B1, B2]
      constructor
      · intro hs
        have hd := (A.filter (H.Adj s)).card
        by_cases h0 : (A.filter (H.Adj s)).card = 0
        · exact Or.inl ⟨hs, h0⟩
        · by_cases hk' : (A.filter (H.Adj s)).card ≤ k - 1
          · exact Or.inr (Or.inl ⟨hs, Nat.pos_of_ne_zero h0, hk'⟩)
          · exact Or.inr (Or.inr ⟨hs, by omega⟩)
      · rintro (⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
    have h012 : Disjoint B0 (B1 ∪ B2) := by
      rw [Finset.disjoint_left]
      intro s hs0 hs12
      have h0 := (Finset.mem_filter.mp hs0).2
      rcases Finset.mem_union.mp hs12 with hs1 | hs2
      · have := (Finset.mem_filter.mp hs1).2.1; omega
      · have := (Finset.mem_filter.mp hs2).2; omega
    have h12 : Disjoint B1 B2 := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      have h1 := (Finset.mem_filter.mp hs1).2.2
      have h2 := (Finset.mem_filter.mp hs2).2
      omega
    rw [hB_union, Finset.sum_union h012, Finset.sum_union h12]
    have hB0_eq : ∑ s ∈ B0, (((A.filter (H.Adj s)).card : ℝ) - (k - 1 : ℝ)) * y s =
        -(k - 1 : ℝ) * ∑ s ∈ B0, y s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun s hs => ?_)
      rw [(Finset.mem_filter.mp hs).2]
      simp
    have hB1_le : ∑ s ∈ B1, (((A.filter (H.Adj s)).card : ℝ) - (k - 1 : ℝ)) * y s ≤ 0 := by
      refine Finset.sum_nonpos (fun s hs => ?_)
      have hle : (A.filter (H.Adj s)).card ≤ k - 1 := (Finset.mem_filter.mp hs).2.2
      have hle_r : ((A.filter (H.Adj s)).card : ℝ) ≤ (k - 1 : ℝ) := by
        have : ((A.filter (H.Adj s)).card : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hle
        rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at this
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle_r) (hy_nn s)
    have hB2_le : ∑ s ∈ B2, (((A.filter (H.Adj s)).card : ℝ) - (k - 1 : ℝ)) * y s ≤
        (k * C0_sec6 k * (C0_sec6 k).choose k : ℝ) := by
      calc
        ∑ s ∈ B2, (((A.filter (H.Adj s)).card : ℝ) - (k - 1 : ℝ)) * y s
          ≤ ∑ _s ∈ B2, ((C0_sec6 k : ℝ)) := by
            refine Finset.sum_le_sum (fun s hs => ?_)
            have hsB : s ∈ B := (Finset.mem_filter.mp hs).1
            have hd_le : ((A.filter (H.Adj s)).card : ℝ) ≤ (C0_sec6 k : ℝ) := by
              exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans hA_le
            have hk_pos : (0 : ℝ) ≤ (k - 1 : ℝ) := by
              have : (3 : ℝ) ≤ k := by exact_mod_cast hk
              linarith
            have h1 : (((A.filter (H.Adj s)).card : ℝ) - (k - 1 : ℝ)) * y s ≤
                ((A.filter (H.Adj s)).card : ℝ) * 1 := by
              have hnn : 0 ≤ ((A.filter (H.Adj s)).card : ℝ) - (k - 1 : ℝ) := by
                have hk_s : k ≤ (A.filter (H.Adj s)).card := (Finset.mem_filter.mp hs).2
                have hle : ((k - 1 : ℕ) : ℝ) ≤ ((A.filter (H.Adj s)).card : ℝ) := by
                  exact_mod_cast (by omega : k - 1 ≤ (A.filter (H.Adj s)).card)
                rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hle
                linarith
              exact (mul_le_mul_of_nonneg_left (hy_le1 s) hnn).trans (by linarith)
            linarith
        _ = (B2.card : ℝ) * (C0_sec6 k : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (((k - 1) * (C0_sec6 k).choose k : ℕ) : ℝ) * (C0_sec6 k : ℝ) := by
            gcongr
        _ ≤ (k * C0_sec6 k * (C0_sec6 k).choose k : ℝ) := by
            rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
            have h1 : (k - 1 : ℝ) ≤ k := by linarith
            nlinarith [Nat.cast_nonneg (α := ℝ) ((C0_sec6 k).choose k), Nat.cast_nonneg (α := ℝ) (C0_sec6 k)]
    linarith
  have hR0_bound : ((edgesWithin H B).card : ℝ) / 2 + (k - 1 : ℝ) * ∑ s ∈ B0, y s +
      ((edgesWithin H W).card : ℝ) + ∑ w ∈ W, ((U.filter (H.Adj w)).card : ℝ) * (1 - y w) <
      (R0_sec6 k : ℝ) := by
    have hR0_cast : (R0_sec6 k : ℝ) = (C0_sec6 k : ℝ) ^ 2 +
        (k : ℝ) * (C0_sec6 k : ℝ) * ((C0_sec6 k).choose k : ℝ) + (k : ℝ) ^ 2 + 1 := by
      simp only [R0_sec6]; push_cast; rfl
    have hC0_nn : (0 : ℝ) ≤ (C0_sec6 k : ℝ) ^ 2 := sq_nonneg _
    linarith [hquad_C, hquad_id, hU_term_ub, hB_part_sum, hR0_cast, hC0_nn]
  have hnnB : (0 : ℝ) ≤ ((edgesWithin H B).card : ℝ) / 2 := by positivity
  have hnnB0 : 0 ≤ (k - 1 : ℝ) * ∑ s ∈ B0, y s :=
    mul_nonneg (by
      have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
      linarith) (Finset.sum_nonneg (fun s _ => hy_nn s))
  have hnnW : (0 : ℝ) ≤ ((edgesWithin H W).card : ℝ) := Nat.cast_nonneg _
  have hnnWloss : 0 ≤ ∑ w ∈ W, ((U.filter (H.Adj w)).card : ℝ) * (1 - y w) :=
    Finset.sum_nonneg (fun w _ => mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hy_le1 w)))
  have heB_lt : ((edgesWithin H B).card : ℝ) < 2 * (R0_sec6 k : ℝ) := by
    linarith only [hR0_bound, hnnB0, hnnW, hnnWloss]
  have heW_lt : ((edgesWithin H W).card : ℝ) < (R0_sec6 k : ℝ) := by
    linarith only [hR0_bound, hnnB, hnnB0, hnnWloss]
  have hB0_lt : (k - 1 : ℝ) * ∑ s ∈ B0, y s < (R0_sec6 k : ℝ) := by
    linarith only [hR0_bound, hnnB, hnnW, hnnWloss]
  have hW_loss_lt : ∑ w ∈ W, ((U.filter (H.Adj w)).card : ℝ) * (1 - y w) < (R0_sec6 k : ℝ) := by
    linarith only [hR0_bound, hnnB, hnnB0, hnnW]
  let W_gt := W.filter (fun w => (1 / 4 : ℝ) < y w)
  let W1 := W_gt.filter (fun w => 1 ≤ (W.filter (H.Adj w)).card)
  let W2 := W_gt.filter (fun w => (W.filter (H.Adj w)).card = 0 ∧
    ¬ (A ⊆ U.filter (H.Adj w) ∧ ∑ s ∈ B \ U.filter (H.Adj w), y s < 1 / (4 * (k : ℝ))))
  let Wss := W_gt.filter (fun w => (W.filter (H.Adj w)).card = 0 ∧
    A ⊆ U.filter (H.Adj w) ∧ ∑ s ∈ B \ U.filter (H.Adj w), y s < 1 / (4 * (k : ℝ)))
  have hW1_card : W1.card ≤ 2 * R0_sec6 k := by
    have h1 : (W1.card : ℝ) ≤ ∑ w ∈ W, ((W.filter (H.Adj w)).card : ℝ) := by
      have ha : W1.card ≤ ∑ w ∈ W1, (W.filter (H.Adj w)).card := by
        calc
          W1.card = ∑ _w ∈ W1, 1 := by simp
          _ ≤ ∑ w ∈ W1, (W.filter (H.Adj w)).card :=
            Finset.sum_le_sum (fun w hw => (Finset.mem_filter.mp hw).2)
      have hb : ∑ w ∈ W1, (W.filter (H.Adj w)).card ≤ ∑ w ∈ W, (W.filter (H.Adj w)).card :=
        Finset.sum_le_sum_of_subset ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
      exact_mod_cast ha.trans hb
    have h2 : ∑ w ∈ W, ((W.filter (H.Adj w)).card : ℝ) = 2 * ((edgesWithin H W).card : ℝ) :=
      two_mul_edgesWithin_card H W
    have hr : (W1.card : ℝ) < 2 * (R0_sec6 k : ℝ) := by linarith
    have hn : W1.card < 2 * R0_sec6 k := by exact_mod_cast hr
    omega
  have hrow_W : ∀ w ∈ W, (W.filter (H.Adj w)).card = 0 →
      (∑ v ∈ U.filter (H.Adj w), y v = rho * y w) ∧
      (∑ v ∈ U \ U.filter (H.Adj w), y v = rho * (1 - y w)) := by
    intro w hw hdw0
    have hwC : w ∈ C := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).2
    have hwu0 : w ≠ u0 := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).1
    have hnw_u0 : ¬ H.Adj w u0 := fun hadj =>
      (Finset.mem_sdiff.mp hw).2 (Finset.mem_filter.mpr ⟨hwC, hadj.symm⟩)
    have hC_eq : C = insert u0 (U ∪ W) := by
      ext v
      simp only [Finset.mem_insert, Finset.mem_union, U, W, Finset.mem_sdiff, Finset.mem_erase,
        Finset.mem_filter]
      constructor
      · intro hv
        by_cases hvu : v = u0
        · exact Or.inl hvu
        · by_cases hadj : H.Adj u0 v
          · exact Or.inr (Or.inl ⟨hv, hadj⟩)
          · exact Or.inr (Or.inr ⟨⟨hvu, hv⟩, fun h => hadj h.2⟩)
      · rintro (rfl | ⟨hv, _⟩ | ⟨⟨_, hv⟩, _⟩) <;> assumption
    have hdisj_UW : Disjoint U W := disjoint_sdiff_self_right
    have hu0_notin_UW : u0 ∉ U ∪ W := by
      simp only [Finset.mem_union, U, W, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter]
      rintro (⟨_, h⟩ | ⟨⟨h, _⟩, _⟩)
      · exact H.loopless.irrefl u0 h
      · exact h rfl
    have heig_w := congrFun hy_eig w
    simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Pi.smul_apply, smul_eq_mul,
      ite_mul, one_mul, zero_mul] at heig_w
    have hsumC : (∑ v ∈ C, if H.Adj w v then y v else 0) = rho * y w := by
      rw [← heig_w, ← Finset.sum_subset (Finset.subset_univ C)]
      intro v _ hvC
      have hno : ¬ H.Adj w v := fun h => hvC (hclosed w hwC v h)
      simp [hno]
    have hW_zero : (∑ w' ∈ W, if H.Adj w w' then y w' else 0) = 0 := by
      have hempty : W.filter (H.Adj w) = ∅ := Finset.card_eq_zero.mp hdw0
      refine Finset.sum_eq_zero (fun w' hw' => ?_)
      have : ¬ H.Adj w w' := fun h => by
        have : w' ∈ W.filter (H.Adj w) := Finset.mem_filter.mpr ⟨hw', h⟩
        rw [hempty] at this
        exact Finset.notMem_empty _ this
      simp [this]
    have hU_eq : (∑ v ∈ U, if H.Adj w v then y v else 0) = ∑ v ∈ U.filter (H.Adj w), y v := by
      rw [Finset.sum_filter (s := U) (p := H.Adj w)]
    rw [hC_eq, Finset.sum_insert hu0_notin_UW, Finset.sum_union hdisj_UW, hW_zero, hU_eq] at hsumC
    have h1 : ∑ v ∈ U.filter (H.Adj w), y v = rho * y w := by
      simp [hnw_u0] at hsumC
      exact hsumC
    have h2 : ∑ v ∈ U \ U.filter (H.Adj w), y v = rho * (1 - y w) := by
      have hU_split := Finset.sum_sdiff (Finset.filter_subset (H.Adj w) U) (f := y)
      rw [h1, hsum_U] at hU_split
      linarith
    exact ⟨h1, h2⟩
  have hW2_card : W2.card ≤ 16 * k * R0_sec6 k := by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hterm : ∀ w ∈ W2, (1 / (16 * (k : ℝ))) ≤ ((U.filter (H.Adj w)).card : ℝ) * (1 - y w) := by
      intro w hw
      have hw_gt := (Finset.mem_filter.mp hw).1
      have hwW : w ∈ W := (Finset.mem_filter.mp hw_gt).1
      have hyw : (1 / 4 : ℝ) < y w := (Finset.mem_filter.mp hw_gt).2
      obtain ⟨hdw0, hnot⟩ := (Finset.mem_filter.mp hw).2
      obtain ⟨hU1, hU2⟩ := hrow_W w hwW hdw0
      have he_lb : rho / 4 < ((U.filter (H.Adj w)).card : ℝ) := by
        have hlt_mul : rho / 4 < rho * y w := by
          rw [show rho / 4 = rho * (1 / 4 : ℝ) by ring]
          exact mul_lt_mul_of_pos_left hyw hrho_pos
        calc
          rho / 4 < rho * y w := hlt_mul
          _ = ∑ v ∈ U.filter (H.Adj w), y v := hU1.symm
          _ ≤ ∑ _v ∈ U.filter (H.Adj w), (1 : ℝ) := Finset.sum_le_sum (fun v _ => hy_le1 v)
          _ = ((U.filter (H.Adj w)).card : ℝ) := by simp
      have hmiss_lb : 1 / (4 * (k : ℝ)) ≤ rho * (1 - y w) := by
        rw [← hU2]
        by_cases hAsub : A ⊆ U.filter (H.Adj w)
        · have hB_ge : 1 / (4 * (k : ℝ)) ≤ ∑ s ∈ B \ U.filter (H.Adj w), y s := by
            by_contra hlt
            push Not at hlt
            exact hnot ⟨hAsub, hlt⟩
          have hsub : B \ U.filter (H.Adj w) ⊆ U \ U.filter (H.Adj w) :=
            Finset.sdiff_subset_sdiff Finset.sdiff_subset le_rfl
          exact hB_ge.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => hy_nn v))
        · rw [Finset.not_subset] at hAsub
          obtain ⟨a, haA, han⟩ := hAsub
          have haU : a ∈ U := (Finset.mem_filter.mp haA).1
          have hya : (1 / 4 : ℝ) < y a := (Finset.mem_filter.mp haA).2
          have ha_mem : a ∈ U \ U.filter (H.Adj w) := Finset.mem_sdiff.mpr ⟨haU, han⟩
          have h1 : (1 / (4 * (k : ℝ))) ≤ (1 / 4 : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have : (3 : ℝ) ≤ k := by exact_mod_cast hk
            linarith
          have h2 : y a ≤ ∑ v ∈ U \ U.filter (H.Adj w), y v :=
            Finset.single_le_sum (fun v _ => hy_nn v) ha_mem
          linarith
      have h1my : 1 / (4 * (k : ℝ) * rho) ≤ 1 - y w := by
        rw [div_le_iff₀ (by positivity)]
        have hmul := mul_le_mul_of_nonneg_left hmiss_lb (by positivity : (0 : ℝ) ≤ 4 * (k : ℝ))
        have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
        have h4 : 4 * (k : ℝ) * (1 / (4 * (k : ℝ))) = 1 := by field_simp
        nlinarith only [hmul, h4]
      have hprod : (rho / 4) * (1 / (4 * (k : ℝ) * rho)) ≤
          ((U.filter (H.Adj w)).card : ℝ) * (1 - y w) :=
        mul_le_mul (le_of_lt he_lb) h1my (by positivity) (Nat.cast_nonneg _)
      have hsimp : (rho / 4) * (1 / (4 * (k : ℝ) * rho)) = 1 / (16 * (k : ℝ)) := by
        have hrho_ne : rho ≠ 0 := ne_of_gt hrho_pos
        have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
        field_simp
        ring
      linarith [hprod, hsimp]
    have hsum_le : (W2.card : ℝ) * (1 / (16 * (k : ℝ))) < (R0_sec6 k : ℝ) := by
      have h1 : (W2.card : ℝ) * (1 / (16 * (k : ℝ))) ≤
          ∑ w ∈ W2, ((U.filter (H.Adj w)).card : ℝ) * (1 - y w) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum hterm
      have h2 : ∑ w ∈ W2, ((U.filter (H.Adj w)).card : ℝ) * (1 - y w) ≤
          ∑ w ∈ W, ((U.filter (H.Adj w)).card : ℝ) * (1 - y w) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
          (fun w _ _ => mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hy_le1 w)))
      linarith [h1, h2, hW_loss_lt]
    have hnat : (W2.card : ℝ) < (16 * k * R0_sec6 k : ℝ) := by
      rw [mul_one_div, div_lt_iff₀ (by positivity)] at hsum_le
      push_cast
      linarith
    have hnat' : W2.card < 16 * k * R0_sec6 k := by exact_mod_cast hnat
    omega
  have hWss_card : Wss.card ≤ k - 2 := by
    by_contra hge
    push Not at hge
    obtain ⟨T, hTWss, hTc⟩ := Finset.exists_subset_card_eq (by omega : k - 1 ≤ Wss.card)
    let B_com := B.filter (fun s => ∀ w ∈ T, H.Adj s w)
    have hB_diff_sub : B \ B_com ⊆ T.biUnion (fun w => B \ U.filter (H.Adj w)) := by
      intro s hs
      rw [Finset.mem_sdiff, Finset.mem_filter] at hs
      have hsB : s ∈ B := hs.1
      have hnot : ¬ ∀ w ∈ T, H.Adj s w := fun h => hs.2 ⟨hsB, h⟩
      push Not at hnot
      obtain ⟨w, hwT, hno⟩ := hnot
      rw [Finset.mem_biUnion]
      refine ⟨w, hwT, Finset.mem_sdiff.mpr ⟨hsB, fun hmem => hno (Finset.mem_filter.mp hmem).2.symm⟩⟩
    have hmiss_B : ∑ s ∈ B \ B_com, y s < (1 / 4 : ℝ) := by
      calc
        ∑ s ∈ B \ B_com, y s
          ≤ ∑ s ∈ T.biUnion (fun w => B \ U.filter (H.Adj w)), y s :=
            Finset.sum_le_sum_of_subset_of_nonneg hB_diff_sub (fun _ _ _ => hy_nn _)
        _ ≤ ∑ w ∈ T, ∑ s ∈ B \ U.filter (H.Adj w), y s :=
            sum_biUnion_le_of_nonneg T (fun w => B \ U.filter (H.Adj w)) y (fun _ => hy_nn _)
        _ < ∑ _w ∈ T, (1 / (4 * (k : ℝ))) := by
            refine Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by rw [hTc]; omega)) (fun w hw => ?_)
            have hwWss := hTWss hw
            exact (Finset.mem_filter.mp hwWss).2.2.2
        _ = ((k - 1 : ℕ) : ℝ) * (1 / (4 * (k : ℝ))) := by
            rw [Finset.sum_const, hTc, nsmul_eq_mul]
        _ < 1 / 4 := by
            rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
            have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
            rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
            linarith
    have hB_com_sum : rho - (C0_sec6 k : ℝ) - 1 / 4 < ∑ s ∈ B_com, y s := by
      have hA_sum : ∑ v ∈ A, y v ≤ (C0_sec6 k : ℝ) := by
        calc
          ∑ v ∈ A, y v ≤ ∑ _v ∈ A, (1 : ℝ) := Finset.sum_le_sum (fun v _ => hy_le1 v)
          _ = (A.card : ℝ) := by simp
          _ ≤ (C0_sec6 k : ℝ) := by exact_mod_cast hA_le
      have hB_sum : ∑ s ∈ B, y s = rho - ∑ v ∈ A, y v := by
        have := Finset.sum_union hdisj_AB (f := y)
        rw [hU_eq_AB, hsum_U] at this
        linarith
      have hsplit := Finset.sum_sdiff (Finset.filter_subset (fun s => ∀ w ∈ T, H.Adj s w) B) (f := y)
      linarith
    have hdeg_A_com : ∀ v ∈ A, (B_com.filter (H.Adj v)).card ≤ k - 1 := by
      intro v hvA
      by_contra hlt
      push Not at hlt
      obtain ⟨S2, hS2_sub, hS2_card⟩ :=
        Finset.exists_subset_card_eq (by omega : k ≤ (B_com.filter (H.Adj v)).card)
      let S1 := insert u0 T
      have hu0T : u0 ∉ T := by
        intro hmem
        have hwW := (Finset.mem_filter.mp (Finset.mem_filter.mp (hTWss hmem)).1).1
        exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hwW).1).1 rfl
      have hS1_card : S1.card = k := by
        rw [Finset.card_insert_of_notMem hu0T, hTc]
        omega
      have hdisj_S12 : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        have hzB : z ∈ B := (Finset.mem_filter.mp (Finset.mem_filter.mp (hS2_sub hz2)).1).1
        have hzU : z ∈ U := (Finset.mem_sdiff.mp hzB).1
        rcases Finset.mem_insert.mp hz1 with rfl | hzT
        · exact H.loopless.irrefl z (Finset.mem_filter.mp hzU).2
        · have hzW := (Finset.mem_filter.mp (Finset.mem_filter.mp (hTWss hzT)).1).1
          exact (Finset.mem_sdiff.mp hzW).2 hzU
      have hv1 : ∀ a ∈ S1, H.Adj v a := by
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | haT
        · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hvA).1).2.symm
        · have haA := (Finset.mem_filter.mp (hTWss haT)).2.2.1
          exact (Finset.mem_filter.mp (haA hvA)).2.symm
      have hv2 : ∀ b ∈ S2, H.Adj v b := fun b hb => (Finset.mem_filter.mp (hS2_sub hb)).2
      obtain ⟨a, ha1, b, hb2, hno_adj⟩ := not_exists_Kkk_in_nbrs hk H hfree v S1 S2 hdisj_S12
        (le_of_eq hS1_card.symm) (le_of_eq hS2_card.symm) hv1 hv2
      apply hno_adj
      have hb_com : b ∈ B_com := (Finset.mem_filter.mp (hS2_sub hb2)).1
      have hbU : b ∈ U := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb_com).1).1
      rcases Finset.mem_insert.mp ha1 with rfl | haT
      · exact (Finset.mem_filter.mp hbU).2
      · exact ((Finset.mem_filter.mp hb_com).2 a haT).symm
    let B_hit := B_com.filter (fun s => ∃ v ∈ A, H.Adj v s)
    have hB_hit_card : B_hit.card ≤ C0_sec6 k * (k - 1) := by
      have hsub : B_hit ⊆ A.biUnion (fun v => B_com.filter (H.Adj v)) := by
        intro s hs
        obtain ⟨_, v, hvA, hvs⟩ := Finset.mem_filter.mp hs
        exact Finset.mem_biUnion.mpr ⟨v, hvA, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1, hvs⟩⟩
      calc
        B_hit.card ≤ (A.biUnion (fun v => B_com.filter (H.Adj v))).card := Finset.card_le_card hsub
        _ ≤ ∑ v ∈ A, (B_com.filter (H.Adj v)).card := Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ A, (k - 1) := Finset.sum_le_sum (fun v hv => hdeg_A_com v hv)
        _ = A.card * (k - 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ C0_sec6 k * (k - 1) := Nat.mul_le_mul_right _ hA_le
    have hB_hit_sum : ∑ s ∈ B_hit, y s ≤ (C0_sec6 k * (k - 1) : ℝ) / 4 := by
      calc
        ∑ s ∈ B_hit, y s ≤ ∑ _s ∈ B_hit, (1 / 4 : ℝ) := by
            refine Finset.sum_le_sum (fun s hs => ?_)
            exact hB_le s (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1
        _ = (B_hit.card : ℝ) / 4 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (C0_sec6 k * (k - 1) : ℝ) / 4 := by
            have : (B_hit.card : ℝ) ≤ ((C0_sec6 k * (k - 1) : ℕ) : ℝ) := by exact_mod_cast hB_hit_card
            rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at this
            linarith
    have hB_rem_sub : B_com \ B_hit ⊆ B0 := by
      intro s hs
      rw [Finset.mem_sdiff] at hs
      have hsB : s ∈ B := (Finset.mem_filter.mp hs.1).1
      refine Finset.mem_filter.mpr ⟨hsB, ?_⟩
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hvA hadj
      exact hs.2 (Finset.mem_filter.mpr ⟨hs.1, v, hvA, hadj.symm⟩)
    have hB0_lb : rho - (C0_sec6 k : ℝ) - 1 / 4 - (C0_sec6 k * (k - 1) : ℝ) / 4 < ∑ s ∈ B0, y s := by
      have hsplit := Finset.sum_sdiff (Finset.filter_subset (fun s => ∃ v ∈ A, H.Adj v s) B_com) (f := y)
      have hle : ∑ s ∈ B_com \ B_hit, y s ≤ ∑ s ∈ B0, y s :=
        Finset.sum_le_sum_of_subset_of_nonneg hB_rem_sub (fun s _ _ => hy_nn s)
      linarith
    have hB0_ub : 2 * ∑ s ∈ B0, y s < (R0_sec6 k : ℝ) := by
      have hk2 : (2 : ℝ) ≤ (k - 1 : ℝ) := by
        have : (3 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      have hnn : 0 ≤ ∑ s ∈ B0, y s := Finset.sum_nonneg (fun _ _ => hy_nn _)
      nlinarith [hB0_lt]
    have hrho_contra : rho < (R0_sec6 k : ℝ) + (C0_sec6 k : ℝ) * (k : ℝ) + 1 := by
      have hC0_nn : (0 : ℝ) ≤ (C0_sec6 k : ℝ) := Nat.cast_nonneg _
      have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    have hsqrt_M6 : (R0_sec6 k : ℝ) + (C0_sec6 k : ℝ) * (k : ℝ) + 1 ≤
        Real.sqrt (H.edgeSet.ncard : ℝ) := by
      refine Real.le_sqrt_of_sq_le ?_
      have hM6' : (((R0_sec6 k + C0_sec6 k * k + 1) ^ 2 : ℕ) : ℝ) ≤ (H.edgeSet.ncard : ℝ) := by
        simpa only [M_sec6] using hM6
      push_cast at hM6'
      linarith
    linarith
  have hWgt_card : W_gt.card ≤ k - 2 + 2 * R0_sec6 k + 16 * k * R0_sec6 k := by
    have hsub : W_gt ⊆ W1 ∪ (W2 ∪ Wss) := by
      intro w hw
      simp only [Finset.mem_union, Finset.mem_filter, W1, W2, Wss]
      by_cases hd0 : (W.filter (H.Adj w)).card = 0
      · by_cases hgood : A ⊆ U.filter (H.Adj w) ∧ ∑ s ∈ B \ U.filter (H.Adj w), y s < 1 / (4 * (k : ℝ))
        · exact Or.inr (Or.inr ⟨hw, hd0, hgood⟩)
        · exact Or.inr (Or.inl ⟨hw, hd0, hgood⟩)
      · exact Or.inl ⟨hw, Nat.pos_of_ne_zero hd0⟩
    calc
      W_gt.card ≤ (W1 ∪ (W2 ∪ Wss)).card := Finset.card_le_card hsub
      _ ≤ W1.card + (W2 ∪ Wss).card := Finset.card_union_le _ _
      _ ≤ W1.card + (W2.card + Wss.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ 2 * R0_sec6 k + (16 * k * R0_sec6 k + (k - 2)) := by omega
      _ = k - 2 + 2 * R0_sec6 k + 16 * k * R0_sec6 k := by omega
  let K_core : Finset (Fin n) := insert u0 (A ∪ W_gt)
  let E_rem : Finset (Sym2 (Fin n)) := H.edgeFinset.filter (fun e =>
    Sym2.lift ⟨fun u v => u ∉ K_core ∧ v ∉ K_core, fun _ _ => propext and_comm⟩ e)
  have hWU_miss_card : (edgesBetween H (W \ W_gt) U).card < 2 * R0_sec6 k := by
    have hdisj_WU : Disjoint (W \ W_gt) U :=
      (disjoint_sdiff_self_right : Disjoint U W).symm.mono_left Finset.sdiff_subset
    have h1 : ((edgesBetween H (W \ W_gt) U).card : ℝ) =
        ∑ w ∈ W \ W_gt, ((U.filter (H.Adj w)).card : ℝ) := by
      exact_mod_cast card_edgesBetween H (W \ W_gt) U hdisj_WU
    have h2 : (3 / 4 : ℝ) * ∑ w ∈ W \ W_gt, ((U.filter (H.Adj w)).card : ℝ) ≤
        ∑ w ∈ W \ W_gt, ((U.filter (H.Adj w)).card : ℝ) * (1 - y w) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun w hw => ?_)
      have hwW : w ∈ W := (Finset.mem_sdiff.mp hw).1
      have hle : y w ≤ 1 / 4 := by
        by_contra hgt
        push Not at hgt
        exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_filter.mpr ⟨hwW, hgt⟩)
      have : 0 ≤ ((U.filter (H.Adj w)).card : ℝ) := Nat.cast_nonneg _
      nlinarith
    have h3 : ∑ w ∈ W \ W_gt, ((U.filter (H.Adj w)).card : ℝ) * (1 - y w) ≤
        ∑ w ∈ W, ((U.filter (H.Adj w)).card : ℝ) * (1 - y w) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun w _ _ => mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hy_le1 w)))
    have hr : ((edgesBetween H (W \ W_gt) U).card : ℝ) < 2 * (R0_sec6 k : ℝ) := by linarith
    exact_mod_cast hr
  have hE_rem_card : E_rem.card ≤ 5 * R0_sec6 k + k := by
    have hsub : E_rem ⊆ edgesWithin H B ∪ edgesWithin H W ∪ edgesBetween H (W \ W_gt) U ∪
        (H.edgeFinset \ edgesWithin H C) := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        simp only [E_rem, Finset.mem_filter, H.mem_edgeFinset, Sym2.lift_mk] at he
        rcases he with ⟨huv, hu_nc, hv_nc⟩
        simp only [Finset.mem_union, Finset.mem_sdiff, mem_edgesWithin, mem_edgesBetween,
          H.mem_edgeFinset]
        by_cases hC_mem : u ∈ C ∧ v ∈ C
        · have hC_eq : C = insert u0 (U ∪ W) := by
            ext z
            simp only [Finset.mem_insert, Finset.mem_union, U, W, Finset.mem_sdiff,
              Finset.mem_erase, Finset.mem_filter]
            constructor
            · intro hz
              by_cases hzu : z = u0
              · exact Or.inl hzu
              · by_cases hadj : H.Adj u0 z
                · exact Or.inr (Or.inl ⟨hz, hadj⟩)
                · exact Or.inr (Or.inr ⟨⟨hzu, hz⟩, fun h => hadj h.2⟩)
            · rintro (rfl | ⟨hz, _⟩ | ⟨⟨_, hz⟩, _⟩) <;> assumption
          have hu_sub : u ∈ B ∨ u ∈ W \ W_gt := by
            have hu' := hC_mem.1
            rw [hC_eq] at hu'
            rcases Finset.mem_insert.mp hu' with rfl | huUW
            · exact absurd (Finset.mem_insert_self _ _) hu_nc
            · rcases Finset.mem_union.mp huUW with huU | huW
              · exact Or.inl (Finset.mem_sdiff.mpr ⟨huU, fun h => hu_nc (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))⟩)
              · exact Or.inr (Finset.mem_sdiff.mpr ⟨huW, fun h => hu_nc (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))⟩)
          have hv_sub : v ∈ B ∨ v ∈ W \ W_gt := by
            have hv' := hC_mem.2
            rw [hC_eq] at hv'
            rcases Finset.mem_insert.mp hv' with rfl | hvUW
            · exact absurd (Finset.mem_insert_self _ _) hv_nc
            · rcases Finset.mem_union.mp hvUW with hvU | hvW
              · exact Or.inl (Finset.mem_sdiff.mpr ⟨hvU, fun h => hv_nc (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))⟩)
              · exact Or.inr (Finset.mem_sdiff.mpr ⟨hvW, fun h => hv_nc (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))⟩)
          rcases hu_sub with huB | huW <;> rcases hv_sub with hvB | hvW
          · left; left; left; exact ⟨huv, huB, hvB⟩
          · left; right; exact ⟨huv, Or.inr ⟨(Finset.mem_sdiff.mp huB).1, Finset.mem_sdiff.mp hvW⟩⟩
          · left; right; exact ⟨huv, Or.inl ⟨Finset.mem_sdiff.mp huW, (Finset.mem_sdiff.mp hvB).1⟩⟩
          · left; left; right; exact ⟨huv, (Finset.mem_sdiff.mp huW).1, (Finset.mem_sdiff.mp hvW).1⟩
        · right; exact ⟨huv, fun h => hC_mem h.2⟩
    have heB_nat : (edgesWithin H B).card < 2 * R0_sec6 k := by exact_mod_cast heB_lt
    have heW_nat : (edgesWithin H W).card < R0_sec6 k := by exact_mod_cast heW_lt
    calc
      E_rem.card ≤ (edgesWithin H B ∪ edgesWithin H W ∪ edgesBetween H (W \ W_gt) U ∪
          (H.edgeFinset \ edgesWithin H C)).card := Finset.card_le_card hsub
      _ ≤ (edgesWithin H B ∪ edgesWithin H W ∪ edgesBetween H (W \ W_gt) U).card +
            (H.edgeFinset \ edgesWithin H C).card := Finset.card_union_le _ _
      _ ≤ (edgesWithin H B ∪ edgesWithin H W).card + (edgesBetween H (W \ W_gt) U).card +
            (H.edgeFinset \ edgesWithin H C).card := by
            linarith [Finset.card_union_le (edgesWithin H B ∪ edgesWithin H W) (edgesBetween H (W \ W_gt) U)]
      _ ≤ (edgesWithin H B).card + (edgesWithin H W).card + (edgesBetween H (W \ W_gt) U).card +
            (H.edgeFinset \ edgesWithin H C).card := by
            linarith [Finset.card_union_le (edgesWithin H B) (edgesWithin H W)]
      _ ≤ 5 * R0_sec6 k + k := by omega
  obtain ⟨K_rem, hK_rem_card, hK_rem_cov⟩ := exists_vertexCover_of_edges E_rem
  refine ⟨K_core ∪ K_rem, ?_, ?_⟩
  · have hA_card : A.card ≤ C0_sec6 k := by
      dsimp only [A, U, y]
      exact hA_le
    have hcore : K_core.card ≤ 1 + C0_sec6 k + (k - 2 + 2 * R0_sec6 k + 16 * k * R0_sec6 k) := by
      have h1 : K_core.card ≤ (A ∪ W_gt).card + 1 := Finset.card_insert_le u0 (A ∪ W_gt)
      have h2 : (A ∪ W_gt).card ≤ A.card + W_gt.card := Finset.card_union_le A W_gt
      omega
    calc
      (K_core ∪ K_rem).card ≤ K_core.card + K_rem.card := Finset.card_union_le _ _
      _ ≤ 1 + C0_sec6 k + (k - 2 + 2 * R0_sec6 k + 16 * k * R0_sec6 k) + (5 * R0_sec6 k + k) := by
          omega
      _ = C_sec6 k := rfl
  · intro u v huv
    by_cases hu : u ∈ K_core
    · exact Or.inl (Finset.mem_union_left _ hu)
    · by_cases hv : v ∈ K_core
      · exact Or.inr (Finset.mem_union_left _ hv)
      · have he : s(u, v) ∈ E_rem := Finset.mem_filter.mpr
          ⟨H.mem_edgeFinset.mpr huv, by simp only [Sym2.lift_mk]; exact ⟨hu, hv⟩⟩
        rcases hK_rem_cov u v he with hu' | hv'
        · exact Or.inl (Finset.mem_union_right _ hu')
        · exact Or.inr (Finset.mem_union_right _ hv')

/-! ### Section 7: Contradiction when |A_{1/4}| > 2000 k -/

lemma weighted_jensen_pow {α : Type*} (S : Finset α) (w f : α → ℝ) (k : ℕ) (hk : 1 ≤ k)
    (hw : ∀ s ∈ S, 0 ≤ w s) (hf : ∀ s ∈ S, 0 ≤ f s) :
    (∑ s ∈ S, w s * f s) ^ k ≤ (∑ s ∈ S, w s) ^ (k - 1) * ∑ s ∈ S, w s * f s ^ k := by
  by_cases hW : ∑ s ∈ S, w s = 0
  · have hw0 : ∀ s ∈ S, w s = 0 := (Finset.sum_eq_zero_iff_of_nonneg hw).mp hW
    have hL : ∑ s ∈ S, w s * f s = 0 := Finset.sum_eq_zero (fun s hs => by simp [hw0 s hs])
    have hR : ∑ s ∈ S, w s * f s ^ k = 0 := Finset.sum_eq_zero (fun s hs => by simp [hw0 s hs])
    rw [hL, hR, zero_pow (by omega), mul_zero]
  · have hW_nn : 0 ≤ ∑ s ∈ S, w s := Finset.sum_nonneg hw
    have hW_pos : 0 < ∑ s ∈ S, w s := lt_of_le_of_ne hW_nn (Ne.symm hW)
    let W := ∑ s ∈ S, w s
    let p : α → ℝ := fun s => w s / W
    have hp_nn : ∀ s ∈ S, 0 ≤ p s := fun s hs => div_nonneg (hw s hs) (le_of_lt hW_pos)
    have hp_sum : ∑ s ∈ S, p s = 1 := by
      simp only [p, ← Finset.sum_div]
      exact div_self hW
    have hmem : ∀ s ∈ S, f s ∈ Set.Ici (0 : ℝ) := fun s hs => hf s hs
    have hj := (convexOn_pow k).map_sum_le hp_nn hp_sum hmem
    simp only [smul_eq_mul, p] at hj
    have hL : ∑ s ∈ S, w s / W * f s = (∑ s ∈ S, w s * f s) / W := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun s _ => by ring)
    have hR : ∑ s ∈ S, w s / W * f s ^ k = (∑ s ∈ S, w s * f s ^ k) / W := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun s _ => by ring)
    rw [hL, hR, div_pow, div_le_div_iff₀ (pow_pos hW_pos k) hW_pos] at hj
    have hk_eq : k - 1 + 1 = k := by omega
    have hpow : W ^ k = W ^ (k - 1) * W := by
      rw [← pow_succ, hk_eq]
    rw [hpow] at hj
    have hmul : (∑ s ∈ S, w s * f s) ^ k * W ≤
        ((∑ s ∈ S, w s) ^ (k - 1) * ∑ s ∈ S, w s * f s ^ k) * W := by
      nlinarith
    exact le_of_mul_le_mul_right hmul hW_pos

lemma light_verts_card_le {n k : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (C : Finset (Fin n)) (x : Fin n → ℝ) (rho : ℝ) (hrho : 0 < rho)
    (hx_pos : ∀ v, 0 < x v ↔ v ∈ C)
    (hx_eig : (H.adjMatrix ℝ).mulVec x = rho • x)
    (E_light : Finset (Sym2 (Fin n))) (hE_card : E_light.card ≤ k - 1)
    (V_bad_x : Finset (Fin n)) (hsub_C : V_bad_x ⊆ C)
    (hall_light : ∀ v ∈ V_bad_x, ∀ u : Fin n, H.Adj v u → s(v, u) ∈ E_light) :
    V_bad_x.card ≤ 2 * (k - 1) := by
  classical
  let K_l := E_light.image (fun e => (Quot.out e).1) ∪ E_light.image (fun e => (Quot.out e).2)
  have hsub : V_bad_x ⊆ K_l := by
    intro v hv
    have hvC : v ∈ C := hsub_C hv
    have hxv : 0 < x v := (hx_pos v).mpr hvC
    have heig := congrFun hx_eig v
    simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Pi.smul_apply, smul_eq_mul,
      ite_mul, one_mul, zero_mul] at heig
    have hpos_sum : 0 < ∑ u : Fin n, if H.Adj v u then x u else 0 := by
      rw [heig]
      exact mul_pos hrho hxv
    have hex : ∃ u : Fin n, H.Adj v u := by
      by_contra hno
      push Not at hno
      have hz : ∑ u : Fin n, (if H.Adj v u then x u else 0) = 0 :=
        Finset.sum_eq_zero (fun u _ => if_neg (hno u))
      linarith
    obtain ⟨u, hvu⟩ := hex
    have he : s(v, u) ∈ E_light := hall_light v hv u hvu
    have hmem : v ∈ s(v, u) := Sym2.mem_mk_left v u
    have hq : s((Quot.out s(v, u)).1, (Quot.out s(v, u)).2) = s(v, u) := Quot.out_eq s(v, u)
    rw [← hq, Sym2.mem_iff] at hmem
    rcases hmem with heq | heq
    · exact Finset.mem_union_left _ (heq ▸ Finset.mem_image_of_mem _ he)
    · exact Finset.mem_union_right _ (heq ▸ Finset.mem_image_of_mem _ he)
  calc
    V_bad_x.card ≤ K_l.card := Finset.card_le_card hsub
    _ ≤ (E_light.image (fun e => (Quot.out e).1)).card +
          (E_light.image (fun e => (Quot.out e).2)).card := Finset.card_union_le _ _
    _ ≤ E_light.card + E_light.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ ≤ 2 * (k - 1) := by omega

def C1_sec7 (k : ℕ) : ℕ := 521 * k + k * 521 ^ 2

def C2_sec7 (k : ℕ) : ℕ := 100 * C1_sec7 k

def Kboot (k : ℕ) : ℕ → ℕ
  | 0 => C2_sec7 k
  | t + 1 =>
      let prev := Kboot k t
      52100 * k + 2 + 8 * 10 ^ 13 * k ^ 3 * prev + 1200 * prev ^ 2

def Kstar_sec7 (k : ℕ) : ℕ := Kboot k (4 * k - 4)

def Kbad_sec7 (k : ℕ) : ℕ := Kstar_sec7 k + 10 ^ 13 * k ^ 3 * Kstar_sec7 k

def B7_sec7 (k : ℕ) : ℕ :=
  10 ^ 15 * k ^ 4 * (Kbad_sec7 k + 1) + (10000 * k) ^ k + 2 * Kstar_sec7 k + 2

def M_sec7 (k : ℕ) : ℕ := (B7_sec7 k) ^ (2 * k)

lemma sec7_p_props {k h : ℕ} (hk : 3 ≤ k) (hh1 : 1 ≤ h) :
    let p : ℝ := (h : ℝ) ^ (1 / (16 * (k : ℝ)))
    0 < p ∧ 1 ≤ p ∧ p ^ (16 * k) = (h : ℝ) ∧ p ^ (8 * k) = Real.sqrt (h : ℝ) ∧
    p ^ (4 * k) = Real.sqrt (Real.sqrt (h : ℝ)) := by
  intro p
  have hh_pos : (0 : ℝ) < h := by exact_mod_cast hh1
  have hh_ge1 : (1 : ℝ) ≤ h := by exact_mod_cast hh1
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hp_pos : 0 < p := Real.rpow_pos_of_pos hh_pos _
  have hp_ge1 : 1 ≤ p := Real.one_le_rpow hh_ge1 (by positivity)
  have hp_16k : p ^ (16 * k) = (h : ℝ) := by
    dsimp only [p]
    rw [← Real.rpow_natCast _ (16 * k), ← Real.rpow_mul (le_of_lt hh_pos)]
    have hexp : 1 / (16 * (k : ℝ)) * ((16 * k : ℕ) : ℝ) = 1 := by
      push_cast
      field_simp
    rw [hexp, Real.rpow_one]
  have hp_8k : p ^ (8 * k) = Real.sqrt (h : ℝ) := by
    symm
    refine (Real.sqrt_eq_iff_mul_self_eq_of_pos (pow_pos hp_pos _)).mpr ?_
    rw [← sq, ← pow_mul, show 8 * k * 2 = 16 * k by ring]
    exact hp_16k
  have hp_4k : p ^ (4 * k) = Real.sqrt (Real.sqrt (h : ℝ)) := by
    symm
    refine (Real.sqrt_eq_iff_mul_self_eq_of_pos (pow_pos hp_pos _)).mpr ?_
    rw [← sq, ← pow_mul, show 4 * k * 2 = 8 * k by ring]
    exact hp_8k
  exact ⟨hp_pos, hp_ge1, hp_16k, hp_8k, hp_4k⟩

lemma sec7_p_lower {k h : ℕ} (hk : 3 ≤ k) (hM7 : (M_sec7 k : ℝ) ≤ (h : ℝ)) :
    let p : ℝ := (h : ℝ) ^ (1 / (16 * (k : ℝ)))
    (B7_sec7 k : ℝ) ≤ p ^ 8 ∧ ((B7_sec7 k : ℝ) ^ k) ≤ p ^ (8 * k) := by
  intro p
  have hh1 : 1 ≤ h := by
    have h1 : 1 ≤ M_sec7 k := Nat.one_le_pow (2 * k) _ (by unfold B7_sec7; positivity)
    have h1r : (1 : ℝ) ≤ (M_sec7 k : ℝ) := by exact_mod_cast h1
    have hr : (1 : ℝ) ≤ (h : ℝ) := h1r.trans hM7
    exact_mod_cast hr
  obtain ⟨hp_pos, hp_ge1, hp_16k, _, _⟩ := sec7_p_props hk hh1
  have hp8 : (B7_sec7 k : ℝ) ≤ p ^ 8 := by
    have hpow : (B7_sec7 k : ℝ) ^ (2 * k) ≤ (p ^ 8) ^ (2 * k) := by
      rw [← pow_mul, show 8 * (2 * k) = 16 * k by ring, hp_16k]
      simpa only [M_sec7, Nat.cast_pow] using hM7
    exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (pow_nonneg (le_of_lt hp_pos) _)
      (by omega : 2 * k ≠ 0)).mp hpow
  have hp8k : (B7_sec7 k : ℝ) ^ k ≤ p ^ (8 * k) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hp8 k
  exact ⟨hp8, hp8k⟩

set_option maxHeartbeats 800000 in
open Classical in
lemma sec7_stage1 {k n : ℕ} (hk : 3 ≤ k) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hfree : IsWheelFree k H)
    (hM7 : (M_sec7 k : ℝ) ≤ (H.edgeSet.ncard : ℝ))
    (hsqrt_lt : Real.sqrt (H.edgeSet.ncard : ℝ) < OMA.S_arxiv_2609_13666.spectralRadius H)
    (hquad : (H.edgeSet.ncard : ℝ) - (k : ℝ) ^ 2 <
      OMA.S_arxiv_2609_13666.spectralRadius H ^ 2 -
        (k - 1 : ℝ) * OMA.S_arxiv_2609_13666.spectralRadius H)
    (C : Finset (Fin n)) (x : Fin n → ℝ)
    (hx_nn : ∀ v, 0 ≤ x v) (hx_pos : ∀ v, 0 < x v ↔ v ∈ C)
    (hx_norm : ∑ v : Fin n, x v ^ 2 = 1)
    (hx_eig : (H.adjMatrix ℝ).mulVec x = OMA.S_arxiv_2609_13666.spectralRadius H • x)
    (hclosed : ∀ u ∈ C, ∀ v, H.Adj u v → v ∈ C)
    (u0 : Fin n) (hu0 : u0 ∈ C) (hmax : ∀ v ∈ C, x v ≤ x u0)
    (hA_gt : C0_sec6 k < ((C.filter (H.Adj u0)).filter (fun v => (1 / 4 : ℝ) < x v / x u0)).card)
    (hlight : (H.edgeFinset.filter (fun e => Sym2.lift ⟨fun u v => 2 * x u * x v ≤
      0.45 / Real.sqrt (H.edgeSet.ncard : ℝ), fun _ _ => by dsimp; ring_nf⟩ e)).card ≤ k - 1) :
    let h := H.edgeSet.ncard
    let p : ℝ := (h : ℝ) ^ (1 / (16 * (k : ℝ)))
    let V0 := C.filter (fun v => (0.044 : ℝ) * p ^ (-4 * (k : ℤ)) ≤ x v)
    let U := C.filter (H.Adj u0)
    let W := (C.erase u0) \ U
    x u0 ≤ 5 * p ^ (-4 * (k : ℤ)) ∧
    (V0.card : ℝ) ≤ 520 * p ^ (8 * k) ∧
    (C \ V0).card ≤ 2 * (k - 1) ∧
    (C.card : ℝ) ≤ 521 * p ^ (8 * k) ∧
    ((edgesWithin H U).card + (edgesWithin H W).card : ℝ) ≤ (C1_sec7 k : ℝ) * p ^ (16 * k - 8) := by
  intro h p V0 U W
  classical
  let rho := OMA.S_arxiv_2609_13666.spectralRadius H
  let y : Fin n → ℝ := fun v => x v / x u0
  let A := U.filter (fun v => (1 / 4 : ℝ) < y v)
  let B := U \ A
  have hh1 : 1 ≤ h := by
    have h1 : 1 ≤ M_sec7 k := Nat.one_le_pow (2 * k) _ (by unfold B7_sec7; positivity)
    have h1r : (1 : ℝ) ≤ (M_sec7 k : ℝ) := by exact_mod_cast h1
    have hr : (1 : ℝ) ≤ (h : ℝ) := h1r.trans hM7
    exact_mod_cast hr
  obtain ⟨hp_pos, hp_ge1, hp_16k, hp_8k, hp_4k⟩ := sec7_p_props hk hh1
  obtain ⟨hp8, hp8k⟩ := sec7_p_lower hk hM7
  have hsqrt_pos : 0 < Real.sqrt (h : ℝ) := by rw [← hp_8k]; exact pow_pos hp_pos _
  have hrho_pos : 0 < rho := lt_trans hsqrt_pos hsqrt_lt
  have hB7_ge10k : ((10000 * k : ℕ) : ℝ) ^ k ≤ (B7_sec7 k : ℝ) := by
    have : (10000 * k) ^ k ≤ B7_sec7 k := by unfold B7_sec7; omega
    exact_mod_cast this
  have hsqrt_big : ((10000 * (k : ℝ)) ^ k) ≤ Real.sqrt (h : ℝ) := by
    rw [← hp_8k]
    have h1 : (10000 * (k : ℝ)) ^ k ≤ (B7_sec7 k : ℝ) := by simpa using hB7_ge10k
    have hB1 : (1 : ℝ) ≤ (B7_sec7 k : ℝ) := by
      exact_mod_cast (by unfold B7_sec7; omega : 1 ≤ B7_sec7 k)
    have h2 : (B7_sec7 k : ℝ) ≤ (B7_sec7 k : ℝ) ^ k :=
      le_self_pow₀ hB1 (by omega : k ≠ 0)
    exact h1.trans (h2.trans hp8k)
  have hrho_ge_big : (10000 * (k : ℝ)) ^ k < rho := lt_of_le_of_lt hsqrt_big hsqrt_lt
  have h1000k : 1000 * (k : ℝ) < rho := by
    have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
    have h1 : 1000 * (k : ℝ) ≤ (10000 * (k : ℝ)) ^ 1 := by rw [pow_one]; linarith
    have h2 : (10000 * (k : ℝ)) ^ 1 ≤ (10000 * (k : ℝ)) ^ k :=
      pow_le_pow_right₀ (by linarith) (by omega)
    linarith
  obtain ⟨hM, hy_nn, hy_le1, hy_u0, hy_pos, hy_eig, hsum_U, _, hquad_id, hsq_ub⟩ :=
    u_star_spectral_identities (k := k) H C x rho hx_nn hx_pos hx_eig hclosed u0 hu0 hmax
  have hC_le_h : ((edgesWithin H C).card : ℝ) ≤ (h : ℝ) := by
    dsimp only [h]
    rw [← card_edgeFinset_eq_ncard H]
    exact_mod_cast Finset.card_le_card (edgesWithin_subset_edgeFinset H C)
  have hrow_C : ∀ u ∈ C, (∑ v ∈ C, if H.Adj u v then y v else 0) = rho * y u := by
    intro u hu
    have h1 := congrFun hy_eig u
    simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Pi.smul_apply, smul_eq_mul,
      ite_mul, one_mul, zero_mul] at h1
    rw [← h1, ← Finset.sum_subset (Finset.subset_univ C)]
    intro v _ hvC
    have hno : ¬ H.Adj u v := fun h => hvC (hclosed u hu v h)
    simp [hno]
  let a := (A.card : ℝ)
  have ha_gt : (2000 * (k : ℝ)) < a := by
    dsimp only [a]
    exact_mod_cast hA_gt
  have ha_pos : 0 < a := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have ha_lt_8sqrt : a < 8 * Real.sqrt (h : ℝ) := by
    have h1 : a * (rho / 4) < ∑ v ∈ A, ((C.filter (H.Adj v)).card : ℝ) := by
      have hterm : ∀ v ∈ A, rho / 4 < ((C.filter (H.Adj v)).card : ℝ) := by
        intro v hv
        have hvC : v ∈ C := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
        have hyv : (1 / 4 : ℝ) < y v := (Finset.mem_filter.mp hv).2
        calc
          rho / 4 < rho * y v := by nlinarith
          _ = ∑ z ∈ C, (if H.Adj v z then y z else 0) := (hrow_C v hvC).symm
          _ ≤ ∑ z ∈ C, (if H.Adj v z then (1 : ℝ) else 0) := by
              refine Finset.sum_le_sum (fun z _ => ?_)
              split_ifs <;> [exact hy_le1 z; exact le_rfl]
          _ = ((C.filter (H.Adj v)).card : ℝ) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      calc
        a * (rho / 4) = ∑ _v ∈ A, (rho / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ < ∑ v ∈ A, ((C.filter (H.Adj v)).card : ℝ) := by
            have hA_pos_nat : 0 < A.card := by
              have hlt : 2000 * k < A.card := hA_gt
              omega
            exact Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hA_pos_nat) hterm
    have h2 : ∑ v ∈ A, ((C.filter (H.Adj v)).card : ℝ) ≤ 2 * (h : ℝ) := by
      have hsub : A ⊆ C := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      calc
        ∑ v ∈ A, ((C.filter (H.Adj v)).card : ℝ)
          ≤ ∑ v ∈ C, ((C.filter (H.Adj v)).card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
        _ = 2 * ((edgesWithin H C).card : ℝ) := two_mul_edgesWithin_card H C
        _ ≤ 2 * (h : ℝ) := by linarith
    have h3 : a * (Real.sqrt (h : ℝ) / 4) < 2 * (h : ℝ) := by
      have : a * (Real.sqrt (h : ℝ) / 4) < a * (rho / 4) := by nlinarith [hsqrt_lt, ha_pos]
      linarith
    have hsq_eq : (h : ℝ) = Real.sqrt (h : ℝ) * Real.sqrt (h : ℝ) :=
      (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
    have hmul : a * Real.sqrt (h : ℝ) < (8 * Real.sqrt (h : ℝ)) * Real.sqrt (h : ℝ) := by
      have h4 : a * Real.sqrt (h : ℝ) < 8 * (h : ℝ) := by linarith [h3]
      linarith [hsq_eq, h4]
    exact lt_of_mul_lt_mul_right hmul (le_of_lt hsqrt_pos)
  have ha_lt_8rho : a < 8 * rho := by linarith [ha_lt_8sqrt, hsqrt_lt]
  have hno_A : ∀ S ⊆ A, S.card = k → ∀ T ⊆ A, T.card = k → Disjoint S T →
      ∃ u ∈ S, ∃ w ∈ T, ¬ H.Adj u w := by
    intro S hSA hSc T hTA hTc hdisj_ST
    exact not_exists_Kkk_in_nbrs hk H hfree u0 S T hdisj_ST (le_of_eq hSc.symm)
      (le_of_eq hTc.symm)
      (fun u hu => (Finset.mem_filter.mp (Finset.mem_filter.mp (hSA hu)).1).2)
      (fun w hw => (Finset.mem_filter.mp (Finset.mem_filter.mp (hTA hw)).1).2)
  have hk_coeff : (k : ℝ) ^ k * (8 : ℝ) ^ (k - 1) ≤ (1 / 1000 : ℝ) ^ k * rho := by
    have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
    have hbig : (1000 * 8 * (k : ℝ)) ^ k ≤ rho := by
      have hle : (1000 * 8 * (k : ℝ)) ^ k ≤ (10000 * (k : ℝ)) ^ k :=
        pow_le_pow_left₀ (by positivity) (by linarith) k
      exact hle.trans (le_of_lt hrho_ge_big)
    calc
      (k : ℝ) ^ k * (8 : ℝ) ^ (k - 1)
        ≤ (k : ℝ) ^ k * (8 : ℝ) ^ k := by
          gcongr
          · norm_num
          · exact Nat.sub_le k 1
      _ = (1 / 1000 : ℝ) ^ k * (1000 * 8 * (k : ℝ)) ^ k := by
          rw [← mul_pow, show (k : ℝ) * 8 = (1 / 1000 : ℝ) * (1000 * 8 * (k : ℝ)) by ring, mul_pow]
      _ ≤ (1 / 1000 : ℝ) ^ k * rho := mul_le_mul_of_nonneg_left hbig (by positivity)
  have heA_ub : ((edgesWithin H A).card : ℝ) ≤ (1 / 1000 : ℝ) * a * rho := by
    obtain ⟨E1, E2, hE1_nn, hE2_nn, hsum_eq, hE1_ub, hE2_ub⟩ :=
      kst_edge_pow_bound (by omega : 1 ≤ k) H A A hno_A
    have h2e : 2 * ((edgesWithin H A).card : ℝ) = E1 + E2 := by
      rw [← two_mul_edgesWithin_card H A]
      exact hsum_eq
    have hE1_le : E1 ≤ (1 / 1000 : ℝ) * a * rho := by
      have hk_rho : (k - 1 : ℝ) ≤ (1 / 1000 : ℝ) * rho := by linarith [h1000k]
      have hmul : (k - 1 : ℝ) * a ≤ ((1 / 1000 : ℝ) * rho) * a :=
        mul_le_mul_of_nonneg_right hk_rho (le_of_lt ha_pos)
      calc
        E1 ≤ (k - 1 : ℝ) * (A.card : ℝ) := hE1_ub
        _ = (k - 1 : ℝ) * a := rfl
        _ ≤ ((1 / 1000 : ℝ) * rho) * a := hmul
        _ = (1 / 1000 : ℝ) * a * rho := by ring
    have hE2_le : E2 ≤ (1 / 1000 : ℝ) * a * rho := by
      have hpow_le : E2 ^ k ≤ ((1 / 1000 : ℝ) * a * rho) ^ k := by
        have h8 : (k : ℝ) ^ k * a ^ (k - 1) * a ^ k ≤
            ((k : ℝ) ^ k * (8 : ℝ) ^ (k - 1)) * rho ^ (k - 1) * a ^ k := by
          have ha_pow : a ^ (k - 1) ≤ (8 * rho) ^ (k - 1) :=
            pow_le_pow_left₀ (le_of_lt ha_pos) (le_of_lt ha_lt_8rho) _
          rw [mul_pow] at ha_pow
          calc
            (k : ℝ) ^ k * a ^ (k - 1) * a ^ k
              ≤ (k : ℝ) ^ k * ((8 : ℝ) ^ (k - 1) * rho ^ (k - 1)) * a ^ k :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_pow (by positivity))
                  (pow_nonneg (le_of_lt ha_pos) _)
            _ = ((k : ℝ) ^ k * (8 : ℝ) ^ (k - 1)) * rho ^ (k - 1) * a ^ k := by ring
        have hkm : rho ^ k = rho ^ (k - 1) * rho := by
          rw [← pow_succ, show k - 1 + 1 = k by omega]
        have h9 : ((k : ℝ) ^ k * (8 : ℝ) ^ (k - 1)) * rho ^ (k - 1) * a ^ k ≤
            ((1 / 1000 : ℝ) * a * rho) ^ k := by
          have hmul : ((k : ℝ) ^ k * (8 : ℝ) ^ (k - 1)) * rho ^ (k - 1) * a ^ k ≤
              ((1 / 1000 : ℝ) ^ k * rho) * rho ^ (k - 1) * a ^ k :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hk_coeff (pow_nonneg (le_of_lt hrho_pos) _))
              (pow_nonneg (le_of_lt ha_pos) _)
          calc
            ((k : ℝ) ^ k * (8 : ℝ) ^ (k - 1)) * rho ^ (k - 1) * a ^ k
              ≤ ((1 / 1000 : ℝ) ^ k * rho) * rho ^ (k - 1) * a ^ k := hmul
            _ = (1 / 1000 : ℝ) ^ k * a ^ k * (rho ^ (k - 1) * rho) := by ring
            _ = ((1 / 1000 : ℝ) * a * rho) ^ k := by rw [← hkm]; ring
        exact hE2_ub.trans (h8.trans h9)
      exact (pow_le_pow_iff_left₀ hE2_nn (by positivity) (by omega : k ≠ 0)).mp hpow_le
    linarith
  have hB_sum_ub : ∑ s ∈ B, ((A.filter (H.Adj s)).card : ℝ) * y s ≤ (2 / 1000 : ℝ) * a * rho := by
    let B_lt := B.filter (fun s => (A.filter (H.Adj s)).card ≤ k - 1)
    let B_ge := B.filter (fun s => k ≤ (A.filter (H.Adj s)).card)
    have hdisj_B : Disjoint B_lt B_ge :=
      Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
    have hB_eq : B_lt ∪ B_ge = B := by
      ext s
      simp only [Finset.mem_union, Finset.mem_filter, B_lt, B_ge]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hlt : (A.filter (H.Adj s)).card ≤ k - 1
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h, by omega⟩
    have hB_sum_le : ∑ s ∈ B, y s ≤ rho := by
      have hsub : B ⊆ U := Finset.sdiff_subset
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hy_nn _)).trans_eq hsum_U
    have hlt_ub : ∑ s ∈ B_lt, ((A.filter (H.Adj s)).card : ℝ) * y s ≤ (1 / 1000 : ℝ) * a * rho := by
      have h1 : ∑ s ∈ B_lt, ((A.filter (H.Adj s)).card : ℝ) * y s ≤
          (k - 1 : ℝ) * ∑ s ∈ B_lt, y s := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun s hs => ?_)
        have hs1 : ((A.filter (H.Adj s)).card : ℝ) ≤ (k - 1 : ℝ) := by
          have : ((A.filter (H.Adj s)).card : ℝ) ≤ ((k - 1 : ℕ) : ℝ) :=
            by exact_mod_cast (Finset.mem_filter.mp hs).2
          rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at this
        exact mul_le_mul_of_nonneg_right hs1 (hy_nn s)
      have h2 : ∑ s ∈ B_lt, y s ≤ rho :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => hy_nn _)).trans hB_sum_le
      have hk_nn : (0 : ℝ) ≤ (k - 1 : ℝ) := by
        have : (3 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      have h3 : (k - 1 : ℝ) * rho ≤ (1 / 1000 : ℝ) * a * rho := by
        have : (k - 1 : ℝ) ≤ (1 / 1000 : ℝ) * a := by linarith [ha_gt]
        exact mul_le_mul_of_nonneg_right this (le_of_lt hrho_pos)
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 hk_nn).trans h3)
    have hno_BA : ∀ S ⊆ B, S.card = k → ∀ T ⊆ A, T.card = k → Disjoint S T →
        ∃ u ∈ S, ∃ w ∈ T, ¬ H.Adj u w := by
      intro S hSB hSc T hTA hTc hdisj_ST
      exact not_exists_Kkk_in_nbrs hk H hfree u0 S T hdisj_ST (le_of_eq hSc.symm)
        (le_of_eq hTc.symm)
        (fun u hu => (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hSB hu)).1).2)
        (fun w hw => (Finset.mem_filter.mp (Finset.mem_filter.mp (hTA hw)).1).2)
    have hge_ub : ∑ s ∈ B_ge, ((A.filter (H.Adj s)).card : ℝ) * y s ≤ (1 / 1000 : ℝ) * a * rho := by
      have hj := weighted_jensen_pow B_ge y (fun s => ((A.filter (H.Adj s)).card : ℝ)) k
        (by omega : 1 ≤ k) (fun s _ => hy_nn s) (fun s _ => Nat.cast_nonneg _)
      have hW_le : ∑ s ∈ B_ge, y s ≤ rho :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => hy_nn _)).trans hB_sum_le
      have hsum_k : ∑ s ∈ B_ge, y s * ((A.filter (H.Adj s)).card : ℝ) ^ k ≤ (k : ℝ) ^ k * a ^ k := by
        calc
          ∑ s ∈ B_ge, y s * ((A.filter (H.Adj s)).card : ℝ) ^ k
            ≤ ∑ s ∈ B_ge, ((A.filter (H.Adj s)).card : ℝ) ^ k := by
              refine Finset.sum_le_sum (fun s _ => ?_)
              exact mul_le_of_le_one_left (pow_nonneg (Nat.cast_nonneg _) _) (hy_le1 s)
          _ ≤ (k : ℝ) ^ k * ∑ s ∈ B_ge, ((A.filter (H.Adj s)).card.choose k : ℝ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum (fun s hs => ?_)
              exact choose_ge_div_pow (by omega : 1 ≤ k) (Finset.mem_filter.mp hs).2
          _ ≤ (k : ℝ) ^ k * (((k - 1) * A.card.choose k : ℕ) : ℝ) := by
              gcongr
              have h1 : ∑ s ∈ B_ge, (A.filter (H.Adj s)).card.choose k ≤
                  ∑ s ∈ B, (A.filter (H.Adj s)).card.choose k :=
                Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
              exact_mod_cast h1.trans (kst_sum_choose (by omega : 1 ≤ k) H B A hno_BA)
          _ ≤ (k : ℝ) ^ k * a ^ k := by
              gcongr
              have hch : (k - 1) * A.card.choose k ≤ A.card ^ k := by
                have h1 : A.card.choose k * k.factorial ≤ A.card ^ k := by
                  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
                  exact Nat.descFactorial_le_pow A.card k
                have h2 : k - 1 ≤ k.factorial := (Nat.sub_le k 1).trans (Nat.self_le_factorial k)
                calc
                  (k - 1) * A.card.choose k ≤ k.factorial * A.card.choose k := Nat.mul_le_mul_right _ h2
                  _ = A.card.choose k * k.factorial := mul_comm _ _
                  _ ≤ A.card ^ k := h1
              dsimp only [a]
              exact_mod_cast hch
      have hkm : rho ^ k = rho ^ (k - 1) * rho := by
        rw [← pow_succ, show k - 1 + 1 = k by omega]
      have hpow_le : (∑ s ∈ B_ge, ((A.filter (H.Adj s)).card : ℝ) * y s) ^ k ≤
          ((1 / 1000 : ℝ) * a * rho) ^ k := by
        have hsum_comm : (∑ s ∈ B_ge, ((A.filter (H.Adj s)).card : ℝ) * y s) =
            ∑ s ∈ B_ge, y s * ((A.filter (H.Adj s)).card : ℝ) :=
          Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
        rw [hsum_comm]
        calc
          (∑ s ∈ B_ge, y s * ((A.filter (H.Adj s)).card : ℝ)) ^ k
            ≤ (∑ s ∈ B_ge, y s) ^ (k - 1) *
                ∑ s ∈ B_ge, y s * ((A.filter (H.Adj s)).card : ℝ) ^ k := hj
          _ ≤ rho ^ (k - 1) * ((k : ℝ) ^ k * a ^ k) :=
              mul_le_mul (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => hy_nn _)) hW_le _)
                hsum_k (Finset.sum_nonneg (fun _ _ => mul_nonneg (hy_nn _) (pow_nonneg (Nat.cast_nonneg _) _)))
                (pow_nonneg (le_of_lt hrho_pos) _)
          _ ≤ rho ^ (k - 1) * (((1 / 1000 : ℝ) ^ k * rho) * a ^ k) := by
              have hk_le : (k : ℝ) ^ k ≤ (1 / 1000 : ℝ) ^ k * rho := by
                have h8_nn : (1 : ℝ) ≤ (8 : ℝ) ^ (k - 1) := one_le_pow₀ (by norm_num)
                calc
                  (k : ℝ) ^ k ≤ (k : ℝ) ^ k * (8 : ℝ) ^ (k - 1) :=
                      le_mul_of_one_le_right (pow_nonneg (Nat.cast_nonneg _) _) h8_nn
                  _ ≤ (1 / 1000 : ℝ) ^ k * rho := hk_coeff
              gcongr
          _ = ((1 / 1000 : ℝ) * a * rho) ^ k := by
              rw [mul_pow, mul_pow, hkm]; ring
      exact (pow_le_pow_iff_left₀
        (Finset.sum_nonneg (fun s _ => mul_nonneg (Nat.cast_nonneg _) (hy_nn s)))
        (by positivity) (by omega : k ≠ 0)).mp hpow_le
    rw [← hB_eq, Finset.sum_union hdisj_B]
    linarith
  have hW_Ay_lb : (1 / 5 : ℝ) * a * rho ≤ ∑ w ∈ W, ((A.filter (H.Adj w)).card : ℝ) * y w := by
    have hdisj_AB : Disjoint A B := disjoint_sdiff_self_right
    have hU_eq_AB : A ∪ B = U := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
    have hdisj_UW : Disjoint U W := disjoint_sdiff_self_right
    have hC_eq : C = insert u0 (U ∪ W) := by
      ext v
      simp only [Finset.mem_insert, Finset.mem_union, U, W, Finset.mem_sdiff, Finset.mem_erase,
        Finset.mem_filter]
      constructor
      · intro hv
        by_cases hvu : v = u0
        · exact Or.inl hvu
        · by_cases hadj : H.Adj u0 v
          · exact Or.inr (Or.inl ⟨hv, hadj⟩)
          · exact Or.inr (Or.inr ⟨⟨hvu, hv⟩, fun h => hadj h.2⟩)
      · rintro (rfl | ⟨hv, _⟩ | ⟨⟨_, hv⟩, _⟩) <;> assumption
    have hu0_notin_UW : u0 ∉ U ∪ W := by
      simp only [Finset.mem_union, U, W, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter]
      rintro (⟨_, h⟩ | ⟨⟨h, _⟩, _⟩)
      · exact H.loopless.irrefl u0 h
      · exact h rfl
    have hdisj_AW : Disjoint A W := hdisj_UW.mono_left (Finset.filter_subset _ _)
    have hrow_sum : ∑ v ∈ A, rho * y v =
        a + (∑ u ∈ A, ∑ v ∈ A, if H.Adj u v then y v else 0) +
        (∑ u ∈ A, ∑ s ∈ B, if H.Adj u s then y s else 0) +
        (∑ u ∈ A, ∑ w ∈ W, if H.Adj u w then y w else 0) := by
      have h1 : ∀ v ∈ A, rho * y v =
          1 + (∑ u ∈ A, if H.Adj v u then y u else 0) +
          (∑ s ∈ B, if H.Adj v s then y s else 0) +
          (∑ w ∈ W, if H.Adj v w then y w else 0) := by
        intro v hv
        have hvU := (Finset.mem_filter.mp hv).1
        have hvC := (Finset.mem_filter.mp hvU).1
        have hvu0 : H.Adj v u0 := (Finset.mem_filter.mp hvU).2.symm
        have hU_sum : (∑ x_1 ∈ U, if H.Adj v x_1 then y x_1 else 0) =
            (∑ u ∈ A, if H.Adj v u then y u else 0) + (∑ s ∈ B, if H.Adj v s then y s else 0) := by
          rw [← hU_eq_AB, Finset.sum_union hdisj_AB]
        have hyu0_eq : y u0 = 1 := hy_u0
        rw [← hrow_C v hvC, hC_eq, Finset.sum_insert hu0_notin_UW, Finset.sum_union hdisj_UW, hU_sum,
          if_pos hvu0, hyu0_eq]
        ring
      calc
        ∑ v ∈ A, rho * y v
          = ∑ v ∈ A, (1 + (∑ u ∈ A, if H.Adj v u then y u else 0) +
              (∑ s ∈ B, if H.Adj v s then y s else 0) +
              (∑ w ∈ W, if H.Adj v w then y w else 0)) := Finset.sum_congr rfl h1
        _ = _ := by
            dsimp only [a]
            simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hA_lb : (1 / 4 : ℝ) * a * rho < ∑ v ∈ A, rho * y v := by
      have hterm : ∀ v ∈ A, (1 / 4 : ℝ) * rho < rho * y v := fun v hv => by
        have hyv : (1 / 4 : ℝ) < y v := (Finset.mem_filter.mp hv).2
        nlinarith only [hyv, hrho_pos]
      have hA_ne : A.Nonempty := Finset.card_pos.mp (by
        have hgt : C0_sec6 k < A.card := by dsimp only [A, U, y]; exact hA_gt
        omega)
      calc
        (1 / 4 : ℝ) * a * rho = ∑ _v ∈ A, ((1 / 4 : ℝ) * rho) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ < ∑ v ∈ A, rho * y v :=
          Finset.sum_lt_sum_of_nonempty hA_ne hterm
    have hAA : (∑ u ∈ A, ∑ v ∈ A, if H.Adj u v then y v else 0) ≤ 2 * ((edgesWithin H A).card : ℝ) := by
      have h1 : (∑ u ∈ A, ∑ v ∈ A, if H.Adj u v then y v else 0) ≤
          ∑ u ∈ A, ∑ v ∈ A, if H.Adj u v then (1 : ℝ) else 0 := by
        refine Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => ?_))
        split_ifs <;> [exact hy_le1 v; exact le_rfl]
      have h2 : (∑ u ∈ A, ∑ v ∈ A, if H.Adj u v then (1 : ℝ) else 0) =
          2 * ((edgesWithin H A).card : ℝ) := by
        rw [← two_mul_edgesWithin_card H A]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact h1.trans_eq h2
    have hAB : (∑ u ∈ A, ∑ s ∈ B, if H.Adj u s then y s else 0) =
        ∑ s ∈ B, ((A.filter (H.Adj s)).card : ℝ) * y s := by
      rw [sum_between_weighted H A B hdisj_AB (fun _ s => y s)]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hAW : (∑ u ∈ A, ∑ w ∈ W, if H.Adj u w then y w else 0) =
        ∑ w ∈ W, ((A.filter (H.Adj w)).card : ℝ) * y w := by
      rw [sum_between_weighted H A W hdisj_AW (fun _ w => y w)]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have ha_lt_rho : a < (1 / 1000 : ℝ) * a * rho := by
      have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith only [h1000k, ha_pos, hk3]
    linarith only [hrow_sum, hA_lb, hAA, hAB, hAW, heA_ub, hB_sum_ub, ha_lt_rho]
  have hW_loss_ub : ∑ w ∈ W, ((U.filter (H.Adj w)).card : ℝ) * (1 - y w) <
      (4 / 1000 : ℝ) * a * rho := by
    have hU_sum_ub : ∑ v ∈ U, (((U.filter (H.Adj v)).card : ℝ) - (k - 1 : ℝ)) * y v -
        ((edgesWithin H U).card : ℝ) ≤
        ((edgesWithin H A).card : ℝ) + ∑ s ∈ B, ((A.filter (H.Adj s)).card : ℝ) * y s := by
      have hdisj_AB : Disjoint A B := disjoint_sdiff_self_right
      have hU_eq_AB : A ∪ B = U := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
      have hB_le : ∀ s ∈ B, y s ≤ (1 / 4 : ℝ) := fun s hs =>
        le_of_not_gt (fun h => (Finset.mem_sdiff.mp hs).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hs).1, h⟩))
      have hAB_sum_id : 2 * (∑ v ∈ U, ((U.filter (H.Adj v)).card : ℝ) * y v -
          ((edgesWithin H U).card : ℝ)) =
          ∑ u ∈ U, ∑ v ∈ U, if H.Adj u v then y u + y v - 1 else 0 := by
        have hdeg_sum : ∑ u ∈ U, ∑ v ∈ U, (if H.Adj u v then y u else 0) =
            ∑ u ∈ U, ((U.filter (H.Adj u)).card : ℝ) * y u := by
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hdeg_sum2 : ∑ u ∈ U, ∑ v ∈ U, (if H.Adj u v then y v else 0) =
            ∑ v ∈ U, ((U.filter (H.Adj v)).card : ℝ) * y v := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun v _ => ?_)
          have : (∑ u ∈ U, if H.Adj u v then y v else 0) = ∑ u ∈ U, if H.Adj v u then y v else 0 := by
            refine Finset.sum_congr rfl (fun u _ => ?_)
            by_cases h : H.Adj u v <;> [simp [h, h.symm]; simp [h, show ¬ H.Adj v u from fun hs => h hs.symm]]
          rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have h1_sum : ∑ u ∈ U, ∑ v ∈ U, (if H.Adj u v then (1 : ℝ) else 0) =
            2 * ((edgesWithin H U).card : ℝ) := by
          rw [← two_mul_edgesWithin_card H U]
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hcomb : (∑ u ∈ U, ∑ v ∈ U, if H.Adj u v then y u + y v - 1 else 0) =
            (∑ u ∈ U, ∑ v ∈ U, if H.Adj u v then y u else 0) +
            (∑ u ∈ U, ∑ v ∈ U, if H.Adj u v then y v else 0) -
            (∑ u ∈ U, ∑ v ∈ U, if H.Adj u v then (1 : ℝ) else 0) := by
          simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
          split_ifs <;> ring
        rw [hcomb, hdeg_sum, hdeg_sum2, h1_sum]; ring
      have hAA_ub : (∑ u ∈ A, ∑ v ∈ A, if H.Adj u v then y u + y v - 1 else 0) ≤
          2 * ((edgesWithin H A).card : ℝ) := by
        calc
          ∑ u ∈ A, ∑ v ∈ A, (if H.Adj u v then y u + y v - 1 else 0)
            ≤ ∑ u ∈ A, ∑ v ∈ A, (if H.Adj u v then (1 : ℝ) else 0) := by
              refine Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => ?_))
              split_ifs <;> [linarith [hy_le1 u, hy_le1 v]; exact le_rfl]
          _ = 2 * ((edgesWithin H A).card : ℝ) := by
              rw [← two_mul_edgesWithin_card H A]
              refine Finset.sum_congr rfl (fun u _ => ?_)
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hAB_ub : (∑ u ∈ A, ∑ s ∈ B, if H.Adj u s then y u + y s - 1 else 0) ≤
          ∑ s ∈ B, ((A.filter (H.Adj s)).card : ℝ) * y s := by
        rw [sum_between_weighted H A B hdisj_AB (fun u s => y u + y s - 1)]
        refine Finset.sum_le_sum (fun s _ => ?_)
        calc
          ∑ u ∈ A, (if H.Adj s u then y u + y s - 1 else 0)
            ≤ ∑ u ∈ A, (if H.Adj s u then y s else 0) := by
              refine Finset.sum_le_sum (fun u _ => ?_)
              split_ifs <;> [linarith [hy_le1 u]; exact le_rfl]
          _ = ((A.filter (H.Adj s)).card : ℝ) * y s := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hBA_ub : (∑ s ∈ B, ∑ u ∈ A, if H.Adj s u then y s + y u - 1 else 0) ≤
          ∑ s ∈ B, ((A.filter (H.Adj s)).card : ℝ) * y s := by
        refine Finset.sum_le_sum (fun s _ => ?_)
        calc
          ∑ u ∈ A, (if H.Adj s u then y s + y u - 1 else 0)
            ≤ ∑ u ∈ A, (if H.Adj s u then y s else 0) := by
              refine Finset.sum_le_sum (fun u _ => ?_)
              split_ifs <;> [linarith [hy_le1 u]; exact le_rfl]
          _ = ((A.filter (H.Adj s)).card : ℝ) * y s := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hBB_ub : (∑ s ∈ B, ∑ t ∈ B, if H.Adj s t then y s + y t - 1 else 0) ≤ 0 := by
        refine Finset.sum_nonpos (fun s hs => Finset.sum_nonpos (fun t ht => ?_))
        split_ifs <;> [linarith [hB_le s hs, hB_le t ht]; exact le_rfl]
      have hsplit : (∑ u ∈ U, ∑ v ∈ U, if H.Adj u v then y u + y v - 1 else 0) =
          (∑ u ∈ A, ∑ v ∈ A, if H.Adj u v then y u + y v - 1 else 0) +
          (∑ u ∈ A, ∑ s ∈ B, if H.Adj u s then y u + y s - 1 else 0) +
          (∑ s ∈ B, ∑ u ∈ A, if H.Adj s u then y s + y u - 1 else 0) +
          (∑ s ∈ B, ∑ t ∈ B, if H.Adj s t then y s + y t - 1 else 0) := by
        rw [← hU_eq_AB, Finset.sum_union hdisj_AB]
        simp_rw [Finset.sum_union hdisj_AB]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        ring
      have hsub_nn : 0 ≤ ∑ v ∈ U, (k - 1 : ℝ) * y v :=
        Finset.sum_nonneg (fun v _ =>
          mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ k))) (hy_nn v))
      have hcomb_U : ∑ v ∈ U, (((U.filter (H.Adj v)).card : ℝ) - (k - 1 : ℝ)) * y v -
          ((edgesWithin H U).card : ℝ) =
          (∑ v ∈ U, ((U.filter (H.Adj v)).card : ℝ) * y v - ((edgesWithin H U).card : ℝ)) -
            ∑ v ∈ U, (k - 1 : ℝ) * y v := by
        simp only [sub_mul, Finset.sum_sub_distrib]; ring
      linarith [hAB_sum_id, hsplit, hAA_ub, hAB_ub, hBA_ub, hBB_ub, hsub_nn, hcomb_U]
    have hquad_C : -(k : ℝ) ^ 2 < rho ^ 2 - (k - 1 : ℝ) * rho - ((edgesWithin H C).card : ℝ) := by
      linarith
    have heW_nn : (0 : ℝ) ≤ ((edgesWithin H W).card : ℝ) := Nat.cast_nonneg _
    have hk2_lt : (k : ℝ) ^ 2 < (1 / 1000 : ℝ) * a * rho := by
      have hk_a : (k : ℝ) < a / 2000 := by linarith [ha_gt]
      have hk_rho : (k : ℝ) < rho / 1000 := by linarith [h1000k]
      nlinarith
    linarith [hquad_id, hquad_C, hU_sum_ub, heA_ub, hB_sum_ub, heW_nn, hk2_lt]
  let W_half := W.filter (fun w => (1 / 2 : ℝ) < y w)
  have hW_half_card : (1 / 6 : ℝ) * Real.sqrt (h : ℝ) < (W_half.card : ℝ) := by
    have hdisj_W : Disjoint W_half (W \ W_half) := disjoint_sdiff_self_right
    have hW_eq : W_half ∪ (W \ W_half) = W := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
    have hmiss_W : ∑ w ∈ W \ W_half, ((A.filter (H.Adj w)).card : ℝ) * y w <
        (4 / 1000 : ℝ) * a * rho := by
      have h1 : ∑ w ∈ W \ W_half, ((A.filter (H.Adj w)).card : ℝ) * y w ≤
          (1 / 2 : ℝ) * ∑ w ∈ W \ W_half, ((A.filter (H.Adj w)).card : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun w hw => ?_)
        have hw_le : y w ≤ 1 / 2 := by
          by_contra hgt
          push Not at hgt
          exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hw).1, hgt⟩)
        rw [mul_comm (1 / 2 : ℝ)]
        exact mul_le_mul_of_nonneg_left hw_le (Nat.cast_nonneg _)
      have h2 : (1 / 2 : ℝ) * ∑ w ∈ W \ W_half, ((A.filter (H.Adj w)).card : ℝ) ≤
          ∑ w ∈ W \ W_half, ((U.filter (H.Adj w)).card : ℝ) * (1 - y w) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun w hw => ?_)
        have hw_le : y w ≤ 1 / 2 := by
          by_contra hgt
          push Not at hgt
          exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hw).1, hgt⟩)
        have hd_le : ((A.filter (H.Adj w)).card : ℝ) ≤ ((U.filter (H.Adj w)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
        have hnnA : (0 : ℝ) ≤ ((A.filter (H.Adj w)).card : ℝ) := Nat.cast_nonneg _
        nlinarith only [hw_le, hd_le, hnnA]
      have h3 : ∑ w ∈ W \ W_half, ((U.filter (H.Adj w)).card : ℝ) * (1 - y w) ≤
          ∑ w ∈ W, ((U.filter (H.Adj w)).card : ℝ) * (1 - y w) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          (fun w _ _ => mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hy_le1 w)))
      linarith only [h1, h2, h3, hW_loss_ub]
    have hWh_sum : (1 / 6 : ℝ) * a * rho < ∑ w ∈ W_half, ((A.filter (H.Adj w)).card : ℝ) * y w := by
      have hsplit : ∑ w ∈ W, ((A.filter (H.Adj w)).card : ℝ) * y w =
          (∑ w ∈ W_half, ((A.filter (H.Adj w)).card : ℝ) * y w) +
          (∑ w ∈ W \ W_half, ((A.filter (H.Adj w)).card : ℝ) * y w) := by
        rw [← Finset.sum_union hdisj_W, hW_eq]
      linarith [hW_Ay_lb, hmiss_W, hsplit]
    have hWh_ub : ∑ w ∈ W_half, ((A.filter (H.Adj w)).card : ℝ) * y w ≤ (W_half.card : ℝ) * a := by
      calc
        ∑ w ∈ W_half, ((A.filter (H.Adj w)).card : ℝ) * y w
          ≤ ∑ _w ∈ W_half, a := by
            refine Finset.sum_le_sum (fun w _ => ?_)
            have hd : ((A.filter (H.Adj w)).card : ℝ) ≤ a := by
              dsimp only [a]
              exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
            calc
              ((A.filter (H.Adj w)).card : ℝ) * y w ≤ ((A.filter (H.Adj w)).card : ℝ) * 1 :=
                mul_le_mul_of_nonneg_left (hy_le1 w) (Nat.cast_nonneg _)
              _ ≤ a := by linarith
        _ = (W_half.card : ℝ) * a := by rw [Finset.sum_const, nsmul_eq_mul]
    have hWh_rho : (1 / 6 : ℝ) * a * rho < (W_half.card : ℝ) * a := hWh_sum.trans_le hWh_ub
    have hWh_gt_rho : (1 / 6 : ℝ) * rho < (W_half.card : ℝ) := by nlinarith only [hWh_rho, ha_pos]
    linarith only [hWh_gt_rho, hsqrt_lt]
  have hM_ub : x u0 ≤ 5 * p ^ (-4 * (k : ℤ)) := by
    have hsum_Wh : (W_half.card : ℝ) * (x u0 / 2) ^ 2 ≤ 1 := by
      have hterm : ∀ w ∈ W_half, (x u0 / 2) ^ 2 ≤ x w ^ 2 := fun w hw => by
        have hyw : (1 / 2 : ℝ) < x w / x u0 := (Finset.mem_filter.mp hw).2
        have hx0 : x u0 / 2 < x w := by
          rw [lt_div_iff₀ hM] at hyw
          linarith only [hyw]
        nlinarith only [hx0, hM, hx_nn w]
      calc
        (W_half.card : ℝ) * (x u0 / 2) ^ 2 = ∑ _w ∈ W_half, (x u0 / 2) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ w ∈ W_half, x w ^ 2 := Finset.sum_le_sum hterm
        _ ≤ ∑ v : Fin n, x v ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
        _ = 1 := hx_norm
    have hsq_M : (x u0 * p ^ (4 * k)) ^ 2 < 25 := by
      have hrt : p ^ (8 * k) = Real.sqrt (h : ℝ) := hp_8k
      have hpow2 : (p ^ (4 * k)) ^ 2 = p ^ (8 * k) := by
        rw [← pow_mul, show 4 * k * 2 = 8 * k by ring]
      have h1 : (1 / 24 : ℝ) * Real.sqrt (h : ℝ) * x u0 ^ 2 ≤ (W_half.card : ℝ) * (x u0 / 2) ^ 2 := by
        calc
          (1 / 24 : ℝ) * Real.sqrt (h : ℝ) * x u0 ^ 2
            = ((1 / 6 : ℝ) * Real.sqrt (h : ℝ)) * (x u0 / 2) ^ 2 := by ring
          _ ≤ (W_half.card : ℝ) * (x u0 / 2) ^ 2 := mul_le_mul_of_nonneg_right (le_of_lt hW_half_card) (sq_nonneg _)
      have h2 : (x u0 * p ^ (4 * k)) ^ 2 = x u0 ^ 2 * Real.sqrt (h : ℝ) := by
        rw [mul_pow, hpow2, hrt]
      linarith only [h1, h2, hsum_Wh]
    have hmul_lt : x u0 * p ^ (4 * k) < 5 := by
      by_contra hge
      push Not at hge
      have : 25 ≤ (x u0 * p ^ (4 * k)) ^ 2 := by nlinarith only [hge]
      linarith only [this, hsq_M]
    have hp4_pos : 0 < p ^ (4 * k) := pow_pos hp_pos _
    have hz : p ^ (-4 * (k : ℤ)) = (p ^ (4 * k))⁻¹ := by
      rw [show (-4 * (k : ℤ)) = -((4 * k : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
    rw [hz]
    calc
      x u0 = (x u0 * p ^ (4 * k)) * (p ^ (4 * k))⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt hp4_pos), mul_one]
      _ ≤ 5 * (p ^ (4 * k))⁻¹ := by gcongr
  have hV0_card : (V0.card : ℝ) ≤ 520 * p ^ (8 * k) := by
    have hsum : (V0.card : ℝ) * ((0.044 : ℝ) ^ 2 * (p ^ (-4 * (k : ℤ))) ^ 2) ≤ 1 := by
      have hterm : ∀ v ∈ V0, (0.044 : ℝ) ^ 2 * (p ^ (-4 * (k : ℤ))) ^ 2 ≤ x v ^ 2 := fun v hv => by
        have hv0 := (Finset.mem_filter.mp hv).2
        have : ((0.044 : ℝ) * p ^ (-4 * (k : ℤ))) ^ 2 ≤ x v ^ 2 :=
          pow_le_pow_left₀ (by positivity) hv0 2
        linarith only [this]
      calc
        (V0.card : ℝ) * ((0.044 : ℝ) ^ 2 * (p ^ (-4 * (k : ℤ))) ^ 2)
          = ∑ _v ∈ V0, ((0.044 : ℝ) ^ 2 * (p ^ (-4 * (k : ℤ))) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ V0, x v ^ 2 := Finset.sum_le_sum hterm
        _ ≤ ∑ v : Fin n, x v ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
        _ = 1 := hx_norm
    have hpow_neg : (p ^ (-4 * (k : ℤ))) ^ 2 = (p ^ (8 * k))⁻¹ := by
      rw [show (-4 * (k : ℤ)) = -((4 * k : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
        inv_pow, ← pow_mul, show 4 * k * 2 = 8 * k by ring]
    rw [hpow_neg] at hsum
    have hp8_pos : 0 < p ^ (8 * k) := pow_pos hp_pos _
    have h1 : (V0.card : ℝ) * (0.044 : ℝ) ^ 2 ≤ p ^ (8 * k) := by
      rw [← div_eq_mul_inv, mul_div_assoc', div_le_one hp8_pos] at hsum
      nlinarith only [hsum]
    linarith only [h1, show (0 : ℝ) ≤ (V0.card : ℝ) from Nat.cast_nonneg _]
  have hCmV0_card : (C \ V0).card ≤ 2 * (k - 1) := by
    let E_l := H.edgeFinset.filter (fun e => Sym2.lift ⟨fun u v => 2 * x u * x v ≤
      0.45 / Real.sqrt (h : ℝ), fun _ _ => by dsimp; ring_nf⟩ e)
    refine light_verts_card_le H C x rho hrho_pos hx_pos hx_eig E_l hlight (C \ V0) Finset.sdiff_subset ?_
    intro v hv u hvu
    have hvC : v ∈ C := (Finset.mem_sdiff.mp hv).1
    have hv_lt : x v < (0.044 : ℝ) * p ^ (-4 * (k : ℤ)) := by
      by_contra hge
      push Not at hge
      exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨hvC, hge⟩)
    have huC : u ∈ C := hclosed v hvC u hvu
    have hu_le : x u ≤ 5 * p ^ (-4 * (k : ℤ)) := (hmax u huC).trans hM_ub
    have hp_neg2 : p ^ (-4 * (k : ℤ)) * p ^ (-4 * (k : ℤ)) = (p ^ (8 * k))⁻¹ := by
      rw [← sq, show (-4 * (k : ℤ)) = -((4 * k : ℕ) : ℤ) by push_cast; ring, zpow_neg,
        zpow_natCast, inv_pow, ← pow_mul, show 4 * k * 2 = 8 * k by ring]
    have hprod : 2 * x v * x u ≤ 0.45 / Real.sqrt (h : ℝ) := by
      have hxvu : 2 * x v * x u ≤ 2 * ((0.044 : ℝ) * p ^ (-4 * (k : ℤ))) * (5 * p ^ (-4 * (k : ℤ))) := by
        have h1 : x v ≤ (0.044 : ℝ) * p ^ (-4 * (k : ℤ)) := le_of_lt hv_lt
        have h2 : 2 * x v ≤ 2 * ((0.044 : ℝ) * p ^ (-4 * (k : ℤ))) := by linarith only [h1]
        exact mul_le_mul h2 hu_le (hx_nn u) (by positivity)
      have hsimp : 2 * ((0.044 : ℝ) * p ^ (-4 * (k : ℤ))) * (5 * p ^ (-4 * (k : ℤ))) =
          0.44 * (p ^ (8 * k))⁻¹ := by
        calc
          2 * ((0.044 : ℝ) * p ^ (-4 * (k : ℤ))) * (5 * p ^ (-4 * (k : ℤ)))
            = 0.44 * (p ^ (-4 * (k : ℤ)) * p ^ (-4 * (k : ℤ))) := by ring
          _ = 0.44 * (p ^ (8 * k))⁻¹ := by rw [hp_neg2]
      rw [hp_8k, ← div_eq_mul_inv] at hsimp
      have h044 : 0.44 / Real.sqrt (h : ℝ) ≤ 0.45 / Real.sqrt (h : ℝ) :=
        div_le_div_of_nonneg_right (by norm_num) (le_of_lt hsqrt_pos)
      linarith only [hxvu, hsimp, h044]
    exact Finset.mem_filter.mpr ⟨H.mem_edgeFinset.mpr hvu, by simpa [Sym2.lift_mk] using hprod⟩
  have hC_card : (C.card : ℝ) ≤ 521 * p ^ (8 * k) := by
    have hsplit : C.card = V0.card + (C \ V0).card := by
      have hsub : V0 ⊆ C := Finset.filter_subset _ C
      have := Finset.card_sdiff_add_card_eq_card hsub
      omega
    have h2k_le : (2 * (k - 1) : ℝ) ≤ p ^ (8 * k) := by
      have hnat : 2 * (k - 1) ≤ (B7_sec7 k) ^ k := by
        have h1 : 2 * (k - 1) ≤ 10000 * k := by omega
        have h2 : 10000 * k ≤ (10000 * k) ^ k := by
          calc
            10000 * k = (10000 * k) ^ 1 := (pow_one _).symm
            _ ≤ (10000 * k) ^ k := Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ k)
        have h3 : (10000 * k) ^ k ≤ B7_sec7 k := by unfold B7_sec7; omega
        exact (h1.trans (h2.trans h3)).trans (Nat.le_self_pow (by omega : k ≠ 0) _)
      have hk_r : (2 * (k - 1 : ℝ)) ≤ (B7_sec7 k : ℝ) ^ k := by
        have h' : ((2 * (k - 1) : ℕ) : ℝ) ≤ (B7_sec7 k : ℝ) ^ k := by exact_mod_cast hnat
        rwa [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at h'
      exact hk_r.trans hp8k
    have hr : (C.card : ℝ) = (V0.card : ℝ) + ((C \ V0).card : ℝ) := by exact_mod_cast hsplit
    have hcm_r : ((C \ V0).card : ℝ) ≤ 2 * (k - 1 : ℝ) := by
      have : ((C \ V0).card : ℝ) ≤ ((2 * (k - 1) : ℕ) : ℝ) := by exact_mod_cast hCmV0_card
      rwa [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at this
    linarith only [hV0_card, h2k_le, hr, hcm_r]
  have heUW_ub : ((edgesWithin H U).card + (edgesWithin H W).card : ℝ) ≤
      (C1_sec7 k : ℝ) * p ^ (16 * k - 8) := by
    have hU_card : (U.card : ℝ) ≤ 521 * p ^ (8 * k) := by
      have : (U.card : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      exact this.trans hC_card
    have hno_U : ∀ S ⊆ U, S.card = k → ∀ T ⊆ U, T.card = k → Disjoint S T →
        ∃ u ∈ S, ∃ w ∈ T, ¬ H.Adj u w := by
      intro S hSU hSc T hTU hTc hdisj_ST
      exact not_exists_Kkk_in_nbrs hk H hfree u0 S T hdisj_ST (le_of_eq hSc.symm)
        (le_of_eq hTc.symm)
        (fun u hu => (Finset.mem_filter.mp (hSU hu)).2)
        (fun w hw => (Finset.mem_filter.mp (hTU hw)).2)
    obtain ⟨E1, E2, hE1_nn, hE2_nn, hsum_eq, hE1_ub, hE2_ub⟩ :=
      kst_edge_pow_bound (by omega : 1 ≤ k) H U U hno_U
    have h2e : 2 * ((edgesWithin H U).card : ℝ) = E1 + E2 := by
      rw [← two_mul_edgesWithin_card H U]
      exact hsum_eq
    have hp_exp_le : p ^ (8 * k) ≤ p ^ (16 * k - 8) :=
      pow_le_pow_right₀ hp_ge1 (by omega)
    have hE1_le : E1 ≤ (521 * k : ℝ) * p ^ (16 * k - 8) := by
      have h1 : (k - 1 : ℝ) * (U.card : ℝ) ≤ (k : ℝ) * (521 * p ^ (8 * k)) := by
        gcongr
        linarith only []
      calc
        E1 ≤ (k - 1 : ℝ) * (U.card : ℝ) := hE1_ub
        _ ≤ (521 * k : ℝ) * p ^ (8 * k) := by linarith only [h1]
        _ ≤ (521 * k : ℝ) * p ^ (16 * k - 8) := mul_le_mul_of_nonneg_left hp_exp_le (by positivity)
    have hE2_le : E2 ≤ (k * 521 ^ 2 : ℝ) * p ^ (16 * k - 8) := by
      have hpow_le : E2 ^ k ≤ ((k * 521 ^ 2 : ℝ) * p ^ (16 * k - 8)) ^ k := by
        have hU_pow : (U.card : ℝ) ^ (k - 1) * (U.card : ℝ) ^ k ≤
            (521 * p ^ (8 * k)) ^ (2 * k - 1) := by
          have h1 : (U.card : ℝ) ^ (k - 1) ≤ (521 * p ^ (8 * k)) ^ (k - 1) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hU_card _
          have h2 : (U.card : ℝ) ^ k ≤ (521 * p ^ (8 * k)) ^ k :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hU_card _
          calc
            (U.card : ℝ) ^ (k - 1) * (U.card : ℝ) ^ k
              ≤ (521 * p ^ (8 * k)) ^ (k - 1) * (521 * p ^ (8 * k)) ^ k :=
                mul_le_mul h1 h2 (pow_nonneg (Nat.cast_nonneg _) _) (by positivity)
            _ = (521 * p ^ (8 * k)) ^ (k - 1 + k) := (pow_add _ _ _).symm
            _ = (521 * p ^ (8 * k)) ^ (2 * k - 1) := by congr 1; omega
        have h521 : (521 : ℝ) ^ (2 * k - 1) ≤ (521 ^ 2 : ℝ) ^ k := by
          have : (521 : ℝ) ^ (2 * k - 1) ≤ (521 : ℝ) ^ (2 * k) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          rwa [show 2 * k = 2 * k from rfl, pow_mul] at this
        have hp_pow : (p ^ (8 * k)) ^ (2 * k - 1) = (p ^ (16 * k - 8)) ^ k := by
          rw [← pow_mul, ← pow_mul]
          congr 1
          zify [show 8 ≤ 16 * k by omega, show 1 ≤ 2 * k by omega]
          ring
        calc
          E2 ^ k ≤ (k : ℝ) ^ k * (U.card : ℝ) ^ (k - 1) * (U.card : ℝ) ^ k := hE2_ub
          _ = (k : ℝ) ^ k * ((U.card : ℝ) ^ (k - 1) * (U.card : ℝ) ^ k) := by ring
          _ ≤ (k : ℝ) ^ k * (521 * p ^ (8 * k)) ^ (2 * k - 1) :=
              mul_le_mul_of_nonneg_left hU_pow (by positivity)
          _ = (k : ℝ) ^ k * (521 : ℝ) ^ (2 * k - 1) * (p ^ (8 * k)) ^ (2 * k - 1) := by
              rw [mul_pow]; ring
          _ ≤ (k : ℝ) ^ k * (521 ^ 2 : ℝ) ^ k * (p ^ (16 * k - 8)) ^ k := by
              rw [hp_pow]
              gcongr
          _ = ((k * 521 ^ 2 : ℝ) * p ^ (16 * k - 8)) ^ k := by
              rw [mul_pow, mul_pow]
      exact (pow_le_pow_iff_left₀ hE2_nn (by positivity) (by omega : k ≠ 0)).mp hpow_le
    have heU_le : 2 * ((edgesWithin H U).card : ℝ) ≤ (C1_sec7 k : ℝ) * p ^ (16 * k - 8) := by
      have hC1 : (C1_sec7 k : ℝ) = (521 * k : ℝ) + (k * 521 ^ 2 : ℝ) := by
        simp only [C1_sec7]; push_cast; ring
      have hsum_add := add_le_add hE1_le hE2_le
      have hring : (521 * (k : ℝ)) * p ^ (16 * k - 8) + ((k : ℝ) * 521 ^ 2) * p ^ (16 * k - 8) =
          (C1_sec7 k : ℝ) * p ^ (16 * k - 8) := by rw [hC1]; ring
      linarith only [h2e, hsum_add, hring]
    have heW_le_U : ((edgesWithin H W).card : ℝ) ≤ ((edgesWithin H U).card : ℝ) := by
      have hlt_sq : (h : ℝ) < rho ^ 2 := by
        have hrt2 : Real.sqrt (h : ℝ) ^ 2 = (h : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
        nlinarith only [hsqrt_lt, hsqrt_pos, hrt2]
      linarith only [hsq_ub, hC_le_h, hlt_sq]
    linarith only [heU_le, heW_le_U]
  exact ⟨hM_ub, hV0_card, hCmV0_card, hC_card, heUW_ub⟩

noncomputable def sIn {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (x : Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ u ∈ S, ∑ v ∈ S, if H.Adj u v then x u * x v else 0

noncomputable def cutWt {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (C : Finset (Fin n)) (x : Fin n → ℝ) (A' : Finset (Fin n)) : ℝ :=
  ∑ u ∈ A', ∑ w ∈ C \ A', if H.Adj u w then 2 * x u * x w else 0

lemma sIn_cut_total {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (C : Finset (Fin n)) (x : Fin n → ℝ) (rho : ℝ)
    (hx_nn : ∀ v, 0 ≤ x v) (hx_pos : ∀ v, 0 < x v ↔ v ∈ C)
    (hx_norm : ∑ v : Fin n, x v ^ 2 = 1)
    (hx_eig : (H.adjMatrix ℝ).mulVec x = rho • x)
    (A' : Finset (Fin n)) (hA' : A' ⊆ C) :
    sIn H x A' + sIn H x (C \ A') + cutWt H C x A' = rho := by
  have hdot : dotProduct x ((H.adjMatrix ℝ).mulVec x) = rho := by
    rw [hx_eig, dotProduct_smul, smul_eq_mul]
    have : dotProduct x x = 1 := by simpa [dotProduct, sq] using hx_norm
    rw [this, mul_one]
  rw [quadForm_adjMatrix_eq] at hdot
  have hx0 : ∀ v ∉ C, x v = 0 := fun v hv =>
    le_antisymm (le_of_not_gt (fun h => hv ((hx_pos v).mp h))) (hx_nn v)
  have hC_sum : ∑ u : Fin n, ∑ v : Fin n, (if H.Adj u v then x u * x v else 0) =
      ∑ u ∈ C, ∑ v ∈ C, if H.Adj u v then x u * x v else 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ C)]
    · refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [← Finset.sum_subset (Finset.subset_univ C)]
      intro v _ hvC
      simp [hx0 v hvC]
    · intro u _ huC
      refine Finset.sum_eq_zero (fun v _ => ?_)
      simp [hx0 u huC]
  have hdisj : Disjoint A' (C \ A') := disjoint_sdiff_self_right
  have hU : A' ∪ (C \ A') = C := Finset.union_sdiff_of_subset hA'
  have hBA : (∑ w ∈ C \ A', ∑ u ∈ A', if H.Adj w u then x w * x u else 0) =
      ∑ u ∈ A', ∑ w ∈ C \ A', if H.Adj u w then x u * x w else 0 := by
    rw [sum_between_weighted H (C \ A') A' hdisj.symm (fun w u => x w * x u)]
    refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun w _ => ?_))
    split_ifs <;> ring
  have hsplit : (∑ u ∈ C, ∑ v ∈ C, if H.Adj u v then x u * x v else 0) =
      sIn H x A' + sIn H x (C \ A') + cutWt H C x A' := by
    have hU1 : (∑ u ∈ C, ∑ v ∈ C, if H.Adj u v then x u * x v else 0) =
        (∑ u ∈ A', ∑ v ∈ C, if H.Adj u v then x u * x v else 0) +
        (∑ u ∈ C \ A', ∑ v ∈ C, if H.Adj u v then x u * x v else 0) := by
      calc
        ∑ u ∈ C, (fun u => ∑ v ∈ C, if H.Adj u v then x u * x v else 0) u
          = ∑ u ∈ A' ∪ (C \ A'), (fun u => ∑ v ∈ C, if H.Adj u v then x u * x v else 0) u := by rw [hU]
        _ = _ := Finset.sum_union hdisj
    have hU2 : ∀ S : Finset (Fin n),
        (∑ u ∈ S, ∑ v ∈ C, if H.Adj u v then x u * x v else 0) =
        (∑ u ∈ S, ∑ v ∈ A', if H.Adj u v then x u * x v else 0) +
        (∑ u ∈ S, ∑ v ∈ C \ A', if H.Adj u v then x u * x v else 0) := by
      intro S
      calc
        (∑ u ∈ S, ∑ v ∈ C, if H.Adj u v then x u * x v else 0)
          = ∑ u ∈ S, ((∑ v ∈ A', if H.Adj u v then x u * x v else 0) +
              ∑ v ∈ C \ A', if H.Adj u v then x u * x v else 0) := by
            refine Finset.sum_congr rfl (fun u _ => ?_)
            have h1 : (∑ v ∈ A' ∪ (C \ A'), if H.Adj u v then x u * x v else 0) =
                (∑ v ∈ A', if H.Adj u v then x u * x v else 0) +
                ∑ v ∈ C \ A', if H.Adj u v then x u * x v else 0 := Finset.sum_union hdisj
            have h2 : (∑ v ∈ C, if H.Adj u v then x u * x v else 0) =
                ∑ v ∈ A' ∪ (C \ A'), if H.Adj u v then x u * x v else 0 := by
              rw [hU]
            exact h2.trans h1
        _ = (∑ u ∈ S, ∑ v ∈ A', if H.Adj u v then x u * x v else 0) +
            ∑ u ∈ S, ∑ v ∈ C \ A', if H.Adj u v then x u * x v else 0 := Finset.sum_add_distrib
    have hLHS : (∑ u ∈ C, ∑ v ∈ C, if H.Adj u v then x u * x v else 0) =
        (∑ u ∈ A', ∑ v ∈ A', if H.Adj u v then x u * x v else 0) +
        (∑ u ∈ A', ∑ w ∈ C \ A', if H.Adj u w then x u * x w else 0) +
        ((∑ w ∈ C \ A', ∑ u ∈ A', if H.Adj w u then x w * x u else 0) +
        (∑ u ∈ C \ A', ∑ v ∈ C \ A', if H.Adj u v then x u * x v else 0)) := by
      rw [hU1, hU2 A', hU2 (C \ A')]
    have hcut : 2 * ∑ u ∈ A', ∑ w ∈ C \ A', (if H.Adj u w then x u * x w else 0) =
        cutWt H C x A' := by
      unfold cutWt
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      split_ifs <;> ring
    rw [hLHS, hBA]
    unfold sIn
    linarith [hcut]
  linarith [hdot, hC_sum, hsplit]

lemma sec7_maxcut {k n : ℕ} (hk : 3 ≤ k) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (C : Finset (Fin n)) (x : Fin n → ℝ) (rho : ℝ) (p : ℝ)
    (hx_nn : ∀ v, 0 ≤ x v) (hx_pos : ∀ v, 0 < x v ↔ v ∈ C)
    (hx_norm : ∑ v : Fin n, x v ^ 2 = 1)
    (hx_eig : (H.adjMatrix ℝ).mulVec x = rho • x)
    (hclosed : ∀ u ∈ C, ∀ v, H.Adj u v → v ∈ C)
    (u0 : Fin n) (hu0 : u0 ∈ C)
    (hM_ub : x u0 ≤ 5 * p ^ (-4 * (k : ℤ)))
    (hmax : ∀ v ∈ C, x v ≤ x u0)
    (hp_pos : 0 < p)
    (heUW : ((edgesWithin H (C.filter (H.Adj u0))).card +
      (edgesWithin H ((C.erase u0) \ C.filter (H.Adj u0))).card : ℝ) ≤
      (C1_sec7 k : ℝ) * p ^ (16 * k - 8)) :
    ∃ A_mc B_mc : Finset (Fin n),
      A_mc ∪ B_mc = C ∧ Disjoint A_mc B_mc ∧
      sIn H x A_mc + sIn H x B_mc ≤ (C2_sec7 k : ℝ) * p ^ (8 * k - 8) ∧
      (∀ u ∈ A_mc, (rho / 2) * x u ≤ ∑ w ∈ B_mc, if H.Adj u w then x w else 0) ∧
      (∀ w ∈ B_mc, (rho / 2) * x w ≤ ∑ u ∈ A_mc, if H.Adj w u then x u else 0) := by
  classical
  let P_sets := C.powerset
  have hne : P_sets.Nonempty := ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  obtain ⟨A_mc, hA_mem, hA_max⟩ := Finset.exists_max_image P_sets (cutWt H C x) hne
  have hA_sub : A_mc ⊆ C := Finset.mem_powerset.mp hA_mem
  let B_mc := C \ A_mc
  have hdisj : Disjoint A_mc B_mc := disjoint_sdiff_self_right
  have hU_eq : A_mc ∪ B_mc = C := Finset.union_sdiff_of_subset hA_sub
  let U := C.filter (H.Adj u0)
  let W := (C.erase u0) \ U
  have hU_sub : U ⊆ C := Finset.filter_subset _ _
  have hCU_eq : C \ U = insert u0 W := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, U, W, Finset.mem_filter]
    constructor
    · rintro ⟨hvC, hnv⟩
      by_cases hvu : v = u0
      · exact Or.inl hvu
      · exact Or.inr ⟨⟨hvu, hvC⟩, hnv⟩
    · rintro (hvu | ⟨⟨_, hvC⟩, hnv⟩)
      · rw [hvu]; exact ⟨hu0, fun h => H.loopless.irrefl u0 h.2⟩
      · exact ⟨hvC, hnv⟩
  have heCU_eq : edgesWithin H (C \ U) = edgesWithin H W := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [mem_edgesWithin, hCU_eq, Finset.mem_insert]
      constructor
      · rintro ⟨hab, ha, hb⟩
        rcases ha with rfl | haW <;> rcases hb with rfl | hbW
        · exact absurd rfl (H.ne_of_adj hab)
        · have hbwC : b ∈ C := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hbW).1).2
          exact absurd (Finset.mem_filter.mpr ⟨hbwC, hab⟩) (Finset.mem_sdiff.mp hbW).2
        · have hawC : a ∈ C := (Finset.mem_erase.mp (Finset.mem_sdiff.mp haW).1).2
          exact absurd (Finset.mem_filter.mpr ⟨hawC, hab.symm⟩) (Finset.mem_sdiff.mp haW).2
        · exact ⟨hab, haW, hbW⟩
      · rintro ⟨hab, haW, hbW⟩
        exact ⟨hab, Or.inr haW, Or.inr hbW⟩
  have hsIn_ub : ∀ S ⊆ C, sIn H x S ≤ 2 * ((edgesWithin H S).card : ℝ) * (25 * p ^ (-8 * (k : ℤ))) := by
    intro S hSC
    unfold sIn
    rw [sum_within_weighted H S (fun u v => x u * x v) (fun u v => mul_comm _ _)]
    have hM2 : ∀ u ∈ C, ∀ v ∈ C, 2 * (x u * x v) ≤ 2 * (25 * p ^ (-8 * (k : ℤ))) := by
      intro u hu v hv
      have h1 : x u ≤ 5 * p ^ (-4 * (k : ℤ)) := (hmax u hu).trans hM_ub
      have h2 : x v ≤ 5 * p ^ (-4 * (k : ℤ)) := (hmax v hv).trans hM_ub
      have hp_neg2 : p ^ (-4 * (k : ℤ)) * p ^ (-4 * (k : ℤ)) = p ^ (-8 * (k : ℤ)) := by
        rw [← zpow_add₀ (ne_of_gt hp_pos)]
        congr 1; ring
      have hmul : x u * x v ≤ (5 * p ^ (-4 * (k : ℤ))) * (5 * p ^ (-4 * (k : ℤ))) :=
        mul_le_mul h1 h2 (hx_nn v) (by positivity)
      linarith
    calc
      ∑ e ∈ edgesWithin H S, Sym2.lift ⟨fun u v => 2 * (x u * x v), fun _ _ => by dsimp; ring⟩ e
        ≤ ∑ _e ∈ edgesWithin H S, (2 * (25 * p ^ (-8 * (k : ℤ)))) := by
          refine Finset.sum_le_sum (fun e he => ?_)
          induction e using Sym2.ind with
          | _ a b =>
            obtain ⟨_, ha, hb⟩ := (mem_edgesWithin H S).mp he
            simp only [Sym2.lift_mk]
            exact hM2 a (hSC ha) b (hSC hb)
      _ = 2 * ((edgesWithin H S).card : ℝ) * (25 * p ^ (-8 * (k : ℤ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hmc_sIn : sIn H x A_mc + sIn H x B_mc ≤ (C2_sec7 k : ℝ) * p ^ (8 * k - 8) := by
    have h1 := sIn_cut_total H C x rho hx_nn hx_pos hx_norm hx_eig A_mc hA_sub
    have h2 := sIn_cut_total H C x rho hx_nn hx_pos hx_norm hx_eig U hU_sub
    have hcut_le : cutWt H C x U ≤ cutWt H C x A_mc :=
      hA_max U (Finset.mem_powerset.mpr hU_sub)
    have hU_in := hsIn_ub U hU_sub
    have hCU_in := hsIn_ub (C \ U) Finset.sdiff_subset
    rw [heCU_eq] at hCU_in
    have hp_exp : p ^ (16 * k - 8 : ℕ) * p ^ (-8 * (k : ℤ)) = p ^ (8 * k - 8 : ℕ) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (ne_of_gt hp_pos)]
      congr 1
      zify [show 8 ≤ 16 * k by omega, show 8 ≤ 8 * k by omega]
      ring
    have hsum_in : sIn H x U + sIn H x (C \ U) ≤ (C2_sec7 k : ℝ) * p ^ (8 * k - 8) := by
      have hp_neg_nn : 0 ≤ 25 * p ^ (-8 * (k : ℤ)) := by positivity
      calc
        sIn H x U + sIn H x (C \ U)
          ≤ 2 * ((edgesWithin H U).card : ℝ) * (25 * p ^ (-8 * (k : ℤ))) +
            2 * ((edgesWithin H W).card : ℝ) * (25 * p ^ (-8 * (k : ℤ))) := by linarith
        _ = 50 * ((edgesWithin H U).card + (edgesWithin H W).card : ℝ) * p ^ (-8 * (k : ℤ)) := by ring
        _ ≤ 50 * ((C1_sec7 k : ℝ) * p ^ (16 * k - 8 : ℕ)) * p ^ (-8 * (k : ℤ)) := by
            gcongr
        _ = 50 * (C1_sec7 k : ℝ) * (p ^ (16 * k - 8 : ℕ) * p ^ (-8 * (k : ℤ))) := by ring
        _ = 50 * (C1_sec7 k : ℝ) * p ^ (8 * k - 8 : ℕ) := by rw [hp_exp]
        _ ≤ (C2_sec7 k : ℝ) * p ^ (8 * k - 8 : ℕ) := by
            have hC2 : (C2_sec7 k : ℝ) = 100 * (C1_sec7 k : ℝ) := by simp [C2_sec7]
            have hp_nn : 0 ≤ p ^ (8 * k - 8 : ℕ) := pow_nonneg (le_of_lt hp_pos) _
            have hC1_nn : (0 : ℝ) ≤ C1_sec7 k := Nat.cast_nonneg _
            nlinarith
    linarith
  have hrow_C : ∀ u ∈ C, (∑ v ∈ C, if H.Adj u v then x v else 0) = rho * x u := by
    intro u hu
    have h1 := congrFun hx_eig u
    simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Pi.smul_apply, smul_eq_mul,
      ite_mul, one_mul, zero_mul] at h1
    rw [← h1, ← Finset.sum_subset (Finset.subset_univ C)]
    intro v _ hvC
    have hno : ¬ H.Adj u v := fun h => hvC (hclosed u hu v h)
    simp [hno]
  have hsIn_erase : ∀ S ⊆ C, ∀ u ∈ S,
      sIn H x S - sIn H x (S.erase u) = 2 * x u * ∑ v ∈ S, if H.Adj u v then x v else 0 := by
    intro S _ u hu
    have hsplit : ∑ a ∈ S, (∑ b ∈ S, if H.Adj a b then x a * x b else 0) =
        (∑ b ∈ S, if H.Adj u b then x u * x b else 0) +
        ∑ a ∈ S.erase u, ∑ b ∈ S, if H.Adj a b then x a * x b else 0 :=
      (Finset.add_sum_erase S (fun a => ∑ b ∈ S, if H.Adj a b then x a * x b else 0) hu).symm
    have hsplit2 : ∑ a ∈ S.erase u, (∑ b ∈ S, if H.Adj a b then x a * x b else 0) =
        ∑ a ∈ S.erase u, ((if H.Adj a u then x a * x u else 0) +
          ∑ b ∈ S.erase u, if H.Adj a b then x a * x b else 0) := by
      refine Finset.sum_congr rfl (fun a _ => ?_)
      exact (Finset.add_sum_erase S (fun b => if H.Adj a b then x a * x b else 0) hu).symm
    have hself : (if H.Adj u u then x u * x u else 0) = 0 := by simp [H.loopless.irrefl u]
    have hsum_er : ∑ a ∈ S.erase u, (if H.Adj a u then x a * x u else 0) =
        ∑ a ∈ S, if H.Adj u a then x u * x a else 0 := by
      have h1 : (∑ a ∈ S, if H.Adj u a then x u * x a else 0) =
          (if H.Adj u u then x u * x u else 0) +
          ∑ a ∈ S.erase u, if H.Adj u a then x u * x a else 0 :=
        (Finset.add_sum_erase S (fun a => if H.Adj u a then x u * x a else 0) hu).symm
      rw [hself, zero_add] at h1
      rw [h1]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      by_cases hadj : H.Adj u a
      · simp [hadj, hadj.symm, mul_comm]
      · simp [hadj, show ¬ H.Adj a u from fun h => hadj h.symm]
    unfold sIn
    rw [hsplit, hsplit2, Finset.sum_add_distrib, hsum_er]
    have hmul_sum : (∑ v ∈ S, if H.Adj u v then x u * x v else 0) =
        x u * ∑ v ∈ S, if H.Adj u v then x v else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      split_ifs <;> ring
    rw [hmul_sum]
    ring
  have hsIn_insert : ∀ S ⊆ C, ∀ u ∈ C, u ∉ S →
      sIn H x (insert u S) - sIn H x S = 2 * x u * ∑ v ∈ S, if H.Adj u v then x v else 0 := by
    intro S hSC u huC huS
    have heq : (insert u S).erase u = S := Finset.erase_insert huS
    have h1 := hsIn_erase (insert u S) (Finset.insert_subset_iff.mpr ⟨huC, hSC⟩) u
      (Finset.mem_insert_self u S)
    rw [heq] at h1
    have hself : (if H.Adj u u then x u else 0) = 0 := by simp [H.loopless.irrefl u]
    have h2 : ∑ v ∈ insert u S, (if H.Adj u v then x v else 0) =
        ∑ v ∈ S, if H.Adj u v then x v else 0 := by
      rw [Finset.sum_insert huS, hself, zero_add]
    rw [h2] at h1
    exact h1
  have hmax_A : ∀ u ∈ A_mc, (rho / 2) * x u ≤ ∑ w ∈ B_mc, if H.Adj u w then x w else 0 := by
    intro u huA
    have huC : u ∈ C := hA_sub huA
    have hxu : 0 < x u := (hx_pos u).mpr huC
    have hA_er_sub : A_mc.erase u ⊆ C := (Finset.erase_subset u A_mc).trans hA_sub
    have hcut_le := hA_max (A_mc.erase u) (Finset.mem_powerset.mpr hA_er_sub)
    have h1 := sIn_cut_total H C x rho hx_nn hx_pos hx_norm hx_eig A_mc hA_sub
    have h2 := sIn_cut_total H C x rho hx_nn hx_pos hx_norm hx_eig (A_mc.erase u) hA_er_sub
    have hCU_er : C \ A_mc.erase u = insert u B_mc := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, B_mc]
      by_cases hzu : z = u
      · subst hzu; simp [huC]
      · simp [hzu]
    rw [hCU_er] at h2
    have huB : u ∉ B_mc := fun h => (Finset.mem_sdiff.mp h).2 huA
    have hdiffA := hsIn_erase A_mc hA_sub u huA
    have hdiffB := hsIn_insert B_mc Finset.sdiff_subset u huC huB
    have hdiff_le : 2 * x u * (∑ v ∈ A_mc, if H.Adj u v then x v else 0) ≤
        2 * x u * (∑ w ∈ B_mc, if H.Adj u w then x w else 0) := by linarith
    have hAB_le : (∑ v ∈ A_mc, if H.Adj u v then x v else 0) ≤
        ∑ w ∈ B_mc, if H.Adj u w then x w else 0 := by nlinarith
    have hsum_AB : (∑ v ∈ A_mc, if H.Adj u v then x v else 0) +
        (∑ w ∈ B_mc, if H.Adj u w then x w else 0) = rho * x u := by
      rw [← Finset.sum_union hdisj, hU_eq, hrow_C u huC]
    linarith
  have hmax_B : ∀ w ∈ B_mc, (rho / 2) * x w ≤ ∑ u ∈ A_mc, if H.Adj w u then x u else 0 := by
    intro w hwB
    have hwC : w ∈ C := (Finset.mem_sdiff.mp hwB).1
    have hnwA : w ∉ A_mc := (Finset.mem_sdiff.mp hwB).2
    have hxw : 0 < x w := (hx_pos w).mpr hwC
    have hA_ins_sub : insert w A_mc ⊆ C := Finset.insert_subset_iff.mpr ⟨hwC, hA_sub⟩
    have hcut_le := hA_max (insert w A_mc) (Finset.mem_powerset.mpr hA_ins_sub)
    have h1 := sIn_cut_total H C x rho hx_nn hx_pos hx_norm hx_eig A_mc hA_sub
    have h2 := sIn_cut_total H C x rho hx_nn hx_pos hx_norm hx_eig (insert w A_mc) hA_ins_sub
    have hCU_ins : C \ insert w A_mc = B_mc.erase w := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, B_mc]
      tauto
    rw [hCU_ins] at h2
    have hdiffA := hsIn_insert A_mc hA_sub w hwC hnwA
    have hdiffB := hsIn_erase B_mc Finset.sdiff_subset w hwB
    have hBA_le : (∑ v ∈ B_mc, if H.Adj w v then x v else 0) ≤
        ∑ u ∈ A_mc, if H.Adj w u then x u else 0 := by nlinarith
    have hsum_AB : (∑ u ∈ A_mc, if H.Adj w u then x u else 0) +
        (∑ v ∈ B_mc, if H.Adj w v then x v else 0) = rho * x w := by
      rw [← Finset.sum_union hdisj, hU_eq, hrow_C w hwC]
    linarith
  exact ⟨A_mc, B_mc, hU_eq, hdisj, hmc_sIn, hmax_A, hmax_B⟩

set_option maxHeartbeats 800000 in
open Classical in
lemma sec7_miss_and_deg {k n : ℕ} (hk : 3 ≤ k) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hfree : IsWheelFree k H) (h : ℕ) (p rho : ℝ)
    (hp_pos : 0 < p) (hp_16k : p ^ (16 * k) = (h : ℝ)) (hp_8k : p ^ (8 * k) = Real.sqrt (h : ℝ))
    (hH_ncard : H.edgeSet.ncard = h)
    (hp8k_big : (10 ^ 9 * (k : ℝ)) ≤ p ^ (8 * k))
    (hsqrt_lt : p ^ (8 * k) < rho)
    (C : Finset (Fin n)) (x : Fin n → ℝ)
    (hx_nn : ∀ v, 0 ≤ x v) (hx_norm : ∑ v : Fin n, x v ^ 2 = 1)
    (hM_ub : ∀ v ∈ C, x v ≤ 5 * p ^ (-4 * (k : ℤ)))
    (hC_card : (C.card : ℝ) ≤ 521 * p ^ (8 * k))
    (hlight : (H.edgeFinset.filter (fun e => Sym2.lift ⟨fun u v => 2 * x u * x v ≤
      0.45 / Real.sqrt (h : ℝ), fun _ _ => by dsimp; ring_nf⟩ e)).card ≤ k - 1)
    (A_p B_p : Finset (Fin n)) (hU : A_p ∪ B_p = C) (hdisj : Disjoint A_p B_p)
    (hmax_A : ∀ u ∈ A_p, (rho / 2) * x u ≤ ∑ w ∈ B_p, if H.Adj u w then x w else 0)
    (hmax_B : ∀ w ∈ B_p, (rho / 2) * x w ≤ ∑ u ∈ A_p, if H.Adj w u then x u else 0)
    (B_bound : ℝ) (hB_nn : 0 ≤ B_bound) (hB_small : B_bound ≤ p ^ (8 * k))
    (hsIn_ub : sIn H x A_p + sIn H x B_p ≤ B_bound)
    (hcut_eq : sIn H x A_p + sIn H x B_p + cutWt H C x A_p = rho) :
    let V0 := C.filter (fun v => (0.044 : ℝ) * p ^ (-4 * (k : ℤ)) ≤ x v)
    let A_miss := A_p.filter (fun u =>
      1 / (10 ^ 13 * (k : ℝ) ^ 3) ≤ ∑ w ∈ B_p, if H.Adj u w then 0 else x w ^ 2)
    let B_miss := B_p.filter (fun w =>
      1 / (10 ^ 13 * (k : ℝ) ^ 3) ≤ ∑ u ∈ A_p, if H.Adj w u then 0 else x u ^ 2)
    (∑ u ∈ A_miss, x u ^ 2 ≤ 10 ^ 13 * (k : ℝ) ^ 3 * B_bound * p ^ (-8 * (k : ℤ))) ∧
    (∑ w ∈ B_miss, x w ^ 2 ≤ 10 ^ 13 * (k : ℝ) ^ 3 * B_bound * p ^ (-8 * (k : ℤ))) ∧
    (∀ u ∈ A_p, ((A_p \ A_miss).filter (H.Adj u)).card ≤ k - 1) ∧
    (∀ w ∈ B_p, ((B_p \ B_miss).filter (H.Adj w)).card ≤ k - 1) := by
  intro V0 A_miss B_miss
  classical
  have hA_sub : A_p ⊆ C := by rw [← hU]; exact Finset.subset_union_left
  have hB_sub : B_p ⊆ C := by rw [← hU]; exact Finset.subset_union_right
  have hCA_eq : C \ A_p = B_p := by
    rw [← hU]
    exact Finset.union_sdiff_cancel_left hdisj
  have hp16_pos : 0 < p ^ (16 * k) := pow_pos hp_pos _
  have hmiss_prod : (∑ u ∈ A_p, x u ^ 2 * ∑ w ∈ B_p, if H.Adj u w then 0 else x w ^ 2) ≤
      B_bound * p ^ (-8 * (k : ℤ)) := by
    let E_AB := (A_p ×ˢ B_p).filter (fun q : Fin n × Fin n => H.Adj q.1 q.2)
    have hE_card : (E_AB.card : ℝ) ≤ p ^ (16 * k) := by
      have hinj : E_AB.card ≤ H.edgeFinset.card := by
        refine Finset.card_le_card_of_injOn (fun q => s(q.1, q.2)) ?_ ?_
        · intro q hq
          rw [Finset.mem_coe, Finset.mem_filter] at hq
          exact H.mem_edgeFinset.mpr hq.2
        · intro q1 hq1 q2 hq2 heq
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hq1 hq2
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Prod.ext h1 h2
          · exfalso; exact Finset.disjoint_left.mp hdisj hq1.1.1 (h1 ▸ hq2.1.2)
      rw [card_edgeFinset_eq_ncard H, hH_ncard] at hinj
      rw [hp_16k]
      exact_mod_cast hinj
    have hcut_lb : p ^ (8 * k) - B_bound ≤ cutWt H C x A_p := by linarith
    have hcut_eq2 : cutWt H C x A_p = 2 * ∑ q ∈ E_AB, x q.1 * x q.2 := by
      unfold cutWt
      rw [hCA_eq, ← Finset.sum_product']
      have : ∑ q ∈ A_p ×ˢ B_p, (if H.Adj q.1 q.2 then 2 * x q.1 * x q.2 else 0) =
          ∑ q ∈ E_AB, 2 * x q.1 * x q.2 := by
        rw [Finset.sum_filter]
      rw [this, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun q _ => by ring)
    have hhalf_lb : (p ^ (8 * k) - B_bound) / 2 ≤ ∑ q ∈ E_AB, x q.1 * x q.2 := by linarith
    have hhalf_nn : 0 ≤ (p ^ (8 * k) - B_bound) / 2 := by linarith
    have hcs := sq_sum_le_card_mul_sum_sq (s := E_AB) (f := fun q => x q.1 * x q.2)
    have hsq_lb : ((p ^ (8 * k) - B_bound) / 2) ^ 2 ≤
        p ^ (16 * k) * ∑ q ∈ E_AB, (x q.1 * x q.2) ^ 2 := by
      have h1 : ((p ^ (8 * k) - B_bound) / 2) ^ 2 ≤ (∑ q ∈ E_AB, x q.1 * x q.2) ^ 2 :=
        pow_le_pow_left₀ hhalf_nn hhalf_lb 2
      have h2 : (E_AB.card : ℝ) * ∑ q ∈ E_AB, (x q.1 * x q.2) ^ 2 ≤
          p ^ (16 * k) * ∑ q ∈ E_AB, (x q.1 * x q.2) ^ 2 :=
        mul_le_mul_of_nonneg_right hE_card (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      linarith
    have hquad_sig : (∑ u ∈ A_p, x u ^ 2) * (∑ w ∈ B_p, x w ^ 2) ≤ 1 / 4 := by
      have hsum1 : (∑ u ∈ A_p, x u ^ 2) + (∑ w ∈ B_p, x w ^ 2) ≤ 1 := by
        rw [← Finset.sum_union hdisj, hU, ← hx_norm]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
      have hsum_nn : 0 ≤ (∑ u ∈ A_p, x u ^ 2) + (∑ w ∈ B_p, x w ^ 2) := by positivity
      nlinarith [sq_nonneg ((∑ u ∈ A_p, x u ^ 2) - (∑ w ∈ B_p, x w ^ 2))]
    have hE_sum_eq : ∑ q ∈ E_AB, (x q.1 * x q.2) ^ 2 =
        (∑ u ∈ A_p, x u ^ 2) * (∑ w ∈ B_p, x w ^ 2) -
          ∑ u ∈ A_p, x u ^ 2 * ∑ w ∈ B_p, if H.Adj u w then 0 else x w ^ 2 := by
      have h1 : (∑ u ∈ A_p, x u ^ 2) * (∑ w ∈ B_p, x w ^ 2) =
          ∑ q ∈ A_p ×ˢ B_p, (x q.1 * x q.2) ^ 2 := by
        rw [Finset.sum_product]
        simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
      have h2 : ∑ q ∈ E_AB, (x q.1 * x q.2) ^ 2 =
          ∑ u ∈ A_p, ∑ w ∈ B_p, if H.Adj u w then (x u * x w) ^ 2 else 0 := by
        rw [Finset.sum_filter, Finset.sum_product]
      have h3 : (∑ u ∈ A_p, x u ^ 2 * ∑ w ∈ B_p, if H.Adj u w then 0 else x w ^ 2) =
          ∑ u ∈ A_p, ∑ w ∈ B_p, if H.Adj u w then 0 else (x u * x w) ^ 2 := by
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        split_ifs <;> ring
      have h4 : ∑ u ∈ A_p, (∑ w ∈ B_p, if H.Adj u w then (x u * x w) ^ 2 else 0) +
          ∑ u ∈ A_p, (∑ w ∈ B_p, if H.Adj u w then 0 else (x u * x w) ^ 2) =
          ∑ u ∈ A_p, ∑ w ∈ B_p, (x u * x w) ^ 2 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        split_ifs <;> ring
      have h1' : (∑ u ∈ A_p, x u ^ 2) * (∑ w ∈ B_p, x w ^ 2) =
          ∑ u ∈ A_p, ∑ w ∈ B_p, (x u * x w) ^ 2 := by
        rw [h1, Finset.sum_product]
      linarith [h2, h3, h4, h1']
    have hp_eq2 : p ^ (16 * k) = (p ^ (8 * k)) ^ 2 := by
      rw [← pow_mul, show 8 * k * 2 = 16 * k by ring]
    have hdiv : ((p ^ (8 * k) - B_bound) / 2) ^ 2 / p ^ (16 * k) ≤
        ∑ q ∈ E_AB, (x q.1 * x q.2) ^ 2 := (div_le_iff₀ hp16_pos).mpr (by linarith)
    have halg : 1 / 4 - ((p ^ (8 * k) - B_bound) / 2) ^ 2 / p ^ (16 * k) ≤
        B_bound * p ^ (-8 * (k : ℤ)) := by
      have hp_neg : p ^ (-8 * (k : ℤ)) = (p ^ (8 * k))⁻¹ := by
        rw [show (-8 * (k : ℤ)) = -((8 * k : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
      rw [hp_neg]
      have hp8_pos : 0 < p ^ (8 * k) := pow_pos hp_pos _
      rw [← div_eq_mul_inv, sub_le_iff_le_add]
      have hnum : 1 / 4 - (B_bound / p ^ (8 * k)) ≤ ((p ^ (8 * k) - B_bound) / 2) ^ 2 / p ^ (16 * k) := by
        rw [hp_eq2]
        field_simp
        nlinarith [sq_nonneg B_bound]
      linarith
    linarith
  have hmiss_prod_sym : (∑ w ∈ B_p, x w ^ 2 * ∑ u ∈ A_p, if H.Adj w u then 0 else x u ^ 2) ≤
      B_bound * p ^ (-8 * (k : ℤ)) := by
    have heq : (∑ w ∈ B_p, x w ^ 2 * ∑ u ∈ A_p, if H.Adj w u then 0 else x u ^ 2) =
        ∑ u ∈ A_p, x u ^ 2 * ∑ w ∈ B_p, if H.Adj u w then 0 else x w ^ 2 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun w _ => ?_))
      by_cases hadj : H.Adj u w
      · simp [hadj, hadj.symm]
      · simp [hadj, show ¬ H.Adj w u from fun h => hadj h.symm, mul_comm]
    rw [heq]
    exact hmiss_prod
  have hAmiss_ub : ∑ u ∈ A_miss, x u ^ 2 ≤
      10 ^ 13 * (k : ℝ) ^ 3 * B_bound * p ^ (-8 * (k : ℤ)) := by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have h1 : (1 / (10 ^ 13 * (k : ℝ) ^ 3)) * ∑ u ∈ A_miss, x u ^ 2 ≤
        ∑ u ∈ A_miss, x u ^ 2 * ∑ w ∈ B_p, if H.Adj u w then 0 else x w ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun u hu => ?_)
      have hu_ge := (Finset.mem_filter.mp hu).2
      rw [mul_comm (x u ^ 2)]
      exact mul_le_mul_of_nonneg_right hu_ge (sq_nonneg _)
    have h2 : (∑ u ∈ A_miss, x u ^ 2 * ∑ w ∈ B_p, if H.Adj u w then 0 else x w ^ 2) ≤
        ∑ u ∈ A_p, x u ^ 2 * ∑ w ∈ B_p, if H.Adj u w then 0 else x w ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun u _ _ => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)))
    have h3 : (1 / (10 ^ 13 * (k : ℝ) ^ 3)) * ∑ u ∈ A_miss, x u ^ 2 ≤ B_bound * p ^ (-8 * (k : ℤ)) :=
      h1.trans (h2.trans hmiss_prod)
    rw [one_div, inv_mul_le_iff₀ (by positivity)] at h3
    linarith
  have hBmiss_ub : ∑ w ∈ B_miss, x w ^ 2 ≤
      10 ^ 13 * (k : ℝ) ^ 3 * B_bound * p ^ (-8 * (k : ℤ)) := by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have h1 : (1 / (10 ^ 13 * (k : ℝ) ^ 3)) * ∑ w ∈ B_miss, x w ^ 2 ≤
        ∑ w ∈ B_miss, x w ^ 2 * ∑ u ∈ A_p, if H.Adj w u then 0 else x u ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun w hw => ?_)
      have hw_ge := (Finset.mem_filter.mp hw).2
      rw [mul_comm (x w ^ 2)]
      exact mul_le_mul_of_nonneg_right hw_ge (sq_nonneg _)
    have h2 : (∑ w ∈ B_miss, x w ^ 2 * ∑ u ∈ A_p, if H.Adj w u then 0 else x u ^ 2) ≤
        ∑ w ∈ B_p, x w ^ 2 * ∑ u ∈ A_p, if H.Adj w u then 0 else x u ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun w _ _ => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)))
    have h3 : (1 / (10 ^ 13 * (k : ℝ) ^ 3)) * ∑ w ∈ B_miss, x w ^ 2 ≤ B_bound * p ^ (-8 * (k : ℤ)) :=
      h1.trans (h2.trans hmiss_prod_sym)
    rw [one_div, inv_mul_le_iff₀ (by positivity)] at h3
    linarith
  have hdeg_side : ∀ (S1 S2 : Finset (Fin n)), S1 ⊆ C → S2 ⊆ C → Disjoint S1 S2 →
      (∀ u ∈ S1, (rho / 2) * x u ≤ ∑ w ∈ S2, if H.Adj u w then x w else 0) →
      ∀ u ∈ S1, ((S1 \ S1.filter (fun v => 1 / (10 ^ 13 * (k : ℝ) ^ 3) ≤
        ∑ w ∈ S2, if H.Adj v w then 0 else x w ^ 2)).filter (H.Adj u)).card ≤ k - 1 := by
    intro S1 S2 hS1C hS2C hdisjS hmaxS u huS1
    let S1_miss := S1.filter (fun v => 1 / (10 ^ 13 * (k : ℝ) ^ 3) ≤
      ∑ w ∈ S2, if H.Adj v w then 0 else x w ^ 2)
    by_cases huV0 : u ∈ V0
    · by_contra hlt
      push Not at hlt
      have hlt_nat : k ≤ ((S1 \ S1_miss).filter (H.Adj u)).card := by
        dsimp only [S1_miss] at hlt ⊢
        omega
      obtain ⟨T1, hT1_sub, hT1_card⟩ := Finset.exists_subset_card_eq hlt_nat
      let B_u := S2.filter (H.Adj u)
      have hxu : (0.044 : ℝ) * p ^ (-4 * (k : ℤ)) ≤ x u := (Finset.mem_filter.mp huV0).2
      have hBu_sum : (0.022 : ℝ) * p ^ (4 * (k : ℤ)) ≤ ∑ w ∈ B_u, x w := by
        have h1 := hmaxS u huS1
        have h2 : ∑ w ∈ S2, (if H.Adj u w then x w else 0) = ∑ w ∈ B_u, x w := by
          rw [Finset.sum_filter]
        have hp_neg_pos : (p ^ (8 * k)) * p ^ (-4 * (k : ℤ)) = p ^ (4 * (k : ℤ)) := by
          rw [← zpow_natCast, ← zpow_add₀ (ne_of_gt hp_pos)]
          congr 1; push_cast; ring
        have h3 : (0.022 : ℝ) * p ^ (4 * (k : ℤ)) ≤ (rho / 2) * x u := by
          have hp4_nn : 0 ≤ p ^ (-4 * (k : ℤ)) := by positivity
          calc
            (0.022 : ℝ) * p ^ (4 * (k : ℤ))
              = (p ^ (8 * k) / 2) * ((0.044 : ℝ) * p ^ (-4 * (k : ℤ))) := by
                  rw [← hp_neg_pos]; ring
            _ ≤ (rho / 2) * x u := by
                gcongr
                linarith [pow_pos hp_pos (8 * k), hsqrt_lt]
        linarith
      have hBu_card : (B_u.card : ℝ) ≤ 521 * p ^ (8 * k) := by
        have hBc : (B_u.card : ℝ) ≤ (C.card : ℝ) := by
          exact_mod_cast Finset.card_le_card ((Finset.filter_subset _ _).trans hS2C)
        exact hBc.trans hC_card
      have hBu_sq : (9e-7 : ℝ) ≤ ∑ w ∈ B_u, x w ^ 2 := by
        have hcs := sq_sum_le_card_mul_sum_sq (s := B_u) (f := x)
        have hsq_eq : (p ^ (4 * (k : ℤ))) ^ 2 = p ^ (8 * k) := by
          rw [← zpow_natCast (p ^ (4 * (k : ℤ))) 2, ← zpow_mul,
            show (4 * (k : ℤ)) * ((2 : ℕ) : ℤ) = ((8 * k : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
        have h1 : (484e-6 : ℝ) * p ^ (8 * k) ≤ (∑ w ∈ B_u, x w) ^ 2 := by
          have hp4_nn : 0 ≤ (0.022 : ℝ) * p ^ (4 * (k : ℤ)) := by positivity
          have hpow := pow_le_pow_left₀ hp4_nn hBu_sum 2
          rw [mul_pow, hsq_eq] at hpow
          linarith
        have hsum_nn : 0 ≤ ∑ w ∈ B_u, x w ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
        have h2 : (B_u.card : ℝ) * ∑ w ∈ B_u, x w ^ 2 ≤ 521 * p ^ (8 * k) * ∑ w ∈ B_u, x w ^ 2 :=
          mul_le_mul_of_nonneg_right hBu_card hsum_nn
        have hp8_pos : 0 < p ^ (8 * k) := pow_pos hp_pos _
        nlinarith
      let B_com := B_u.filter (fun w => ∀ v ∈ T1, H.Adj v w)
      have hmiss_Bu : ∑ w ∈ B_u \ B_com, x w ^ 2 < (1e-7 : ℝ) := by
        have hsub_u : B_u \ B_com ⊆ T1.biUnion (fun v => S2.filter (fun w => ¬ H.Adj v w)) := by
          intro w hw
          rcases Finset.mem_sdiff.mp hw with ⟨hwBu, hnc⟩
          have hwS2 : w ∈ S2 := (Finset.mem_filter.mp hwBu).1
          simp only [B_com, Finset.mem_filter, not_and] at hnc
          have hnot : ¬ ∀ v ∈ T1, H.Adj v w := fun h => hnc hwBu h
          push Not at hnot
          obtain ⟨v, hvT1, hno⟩ := hnot
          exact Finset.mem_biUnion.mpr ⟨v, hvT1, Finset.mem_filter.mpr ⟨hwS2, hno⟩⟩
        have hsum_bi : ∑ v ∈ T1, ∑ w ∈ S2.filter (fun w => ¬ H.Adj v w), x w ^ 2 <
            (k : ℝ) * (1 / (10 ^ 13 * (k : ℝ) ^ 3)) := by
          have hterm : ∀ v ∈ T1, ∑ w ∈ S2.filter (fun w => ¬ H.Adj v w), x w ^ 2 <
              1 / (10 ^ 13 * (k : ℝ) ^ 3) := by
            intro v hv
            have hvS1 : v ∈ S1 \ S1_miss := (Finset.mem_filter.mp (hT1_sub hv)).1
            have hv_not : ¬ (1 / (10 ^ 13 * (k : ℝ) ^ 3) ≤
                ∑ w ∈ S2, if H.Adj v w then 0 else x w ^ 2) :=
              fun hle => (Finset.mem_sdiff.mp hvS1).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hvS1).1, hle⟩)
            have heq : ∑ w ∈ S2.filter (fun w => ¬ H.Adj v w), x w ^ 2 =
                ∑ w ∈ S2, if H.Adj v w then 0 else x w ^ 2 := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl (fun w _ => ?_)
              split_ifs <;> rfl
            rw [heq]
            exact lt_of_not_ge hv_not
          calc
            ∑ v ∈ T1, ∑ w ∈ S2.filter (fun w => ¬ H.Adj v w), x w ^ 2
              < ∑ _v ∈ T1, (1 / (10 ^ 13 * (k : ℝ) ^ 3)) :=
                Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by rw [hT1_card]; omega)) hterm
            _ = (k : ℝ) * (1 / (10 ^ 13 * (k : ℝ) ^ 3)) := by
                rw [Finset.sum_const, hT1_card, nsmul_eq_mul]
        have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
        have hlt2 : (k : ℝ) * (1 / (10 ^ 13 * (k : ℝ) ^ 3)) ≤ (1e-7 : ℝ) := by
          rw [mul_one_div, div_le_iff₀ (by positivity)]
          have hk2 : (k : ℝ) ≤ (k : ℝ) ^ 3 := le_self_pow₀ (by linarith) (by omega : 3 ≠ 0)
          have h10 : (1e-7 : ℝ) * (10 ^ 13 * (k : ℝ) ^ 3) = 10 ^ 6 * (k : ℝ) ^ 3 := by ring
          linarith
        have hchain : ∑ w ∈ B_u \ B_com, x w ^ 2 ≤
            ∑ v ∈ T1, ∑ w ∈ S2.filter (fun w => ¬ H.Adj v w), x w ^ 2 :=
          (Finset.sum_le_sum_of_subset_of_nonneg hsub_u (fun _ _ _ => sq_nonneg _)).trans
            (sum_biUnion_le_of_nonneg T1 (fun v => S2.filter (fun w => ¬ H.Adj v w))
              (fun w => x w ^ 2) (fun _ => sq_nonneg _))
        linarith
      have hBcom_sq : (8e-7 : ℝ) ≤ ∑ w ∈ B_com, x w ^ 2 := by
        have hsplit := Finset.sum_sdiff (Finset.filter_subset (fun w => ∀ v ∈ T1, H.Adj v w) B_u)
          (f := fun w => x w ^ 2)
        linarith
      have hBcom_ub : ∑ w ∈ B_com, x w ^ 2 ≤ (B_com.card : ℝ) * (25 * p ^ (-8 * (k : ℤ))) := by
        calc
          ∑ w ∈ B_com, x w ^ 2 ≤ ∑ _w ∈ B_com, (25 * p ^ (-8 * (k : ℤ))) := by
            refine Finset.sum_le_sum (fun w hw => ?_)
            have hwC : w ∈ C := hS2C (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1
            have hle := hM_ub w hwC
            have hpow2 : (5 * p ^ (-4 * (k : ℤ))) ^ 2 = 25 * p ^ (-8 * (k : ℤ)) := by
              rw [mul_pow, ← zpow_natCast (p ^ (-4 * (k : ℤ))) 2, ← zpow_mul,
                show (-4 * (k : ℤ)) * ((2 : ℕ) : ℤ) = -8 * (k : ℤ) by push_cast; ring]
              norm_num
            have := pow_le_pow_left₀ (hx_nn w) hle 2
            linarith
          _ = (B_com.card : ℝ) * (25 * p ^ (-8 * (k : ℤ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hBcom_ge_k : k ≤ B_com.card := by
        have hp_neg : p ^ (-8 * (k : ℤ)) = (p ^ (8 * k))⁻¹ := by
          rw [show (-8 * (k : ℤ)) = -((8 * k : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
        have hp8_pos : 0 < p ^ (8 * k) := pow_pos hp_pos _
        have hmid : (8e-7 : ℝ) ≤ (B_com.card : ℝ) * (25 * (p ^ (8 * k))⁻¹) := by
          rw [← hp_neg]
          exact hBcom_sq.trans hBcom_ub
        have h1 : (8e-7 : ℝ) * p ^ (8 * k) ≤ 25 * (B_com.card : ℝ) := by
          have hdiv : (8e-7 : ℝ) ≤ ((B_com.card : ℝ) * 25) / p ^ (8 * k) := by
            calc
              (8e-7 : ℝ) ≤ (B_com.card : ℝ) * (25 * (p ^ (8 * k))⁻¹) := hmid
              _ = ((B_com.card : ℝ) * 25) / p ^ (8 * k) := by ring
          have := (le_div_iff₀ hp8_pos).mp hdiv
          linarith
        have hmul_big : (8e-7 : ℝ) * (10 ^ 9 * (k : ℝ)) ≤ (8e-7 : ℝ) * p ^ (8 * k) :=
          mul_le_mul_of_nonneg_left hp8k_big (by norm_num)
        have h2 : (k : ℝ) ≤ (B_com.card : ℝ) := by
          have hk_nn : (0 : ℝ) ≤ k := by positivity
          have hk_cmp : 25 * (k : ℝ) ≤ (8e-7 : ℝ) * (10 ^ 9 * (k : ℝ)) := by linarith only [hk_nn]
          linarith only [h1, hmul_big, hk_cmp]
        exact_mod_cast h2
      obtain ⟨T2, hT2_sub, hT2_card⟩ := Finset.exists_subset_card_eq hBcom_ge_k
      have hdisj_T : Disjoint T1 T2 := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        have hzS1 : z ∈ S1 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hT1_sub hz1)).1).1
        have hzS2 : z ∈ S2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (hT2_sub hz2)).1).1
        exact Finset.disjoint_left.mp hdisjS hzS1 hzS2
      obtain ⟨a, ha, b, hb, hno_adj⟩ := not_exists_Kkk_in_nbrs hk H hfree u T1 T2 hdisj_T
        (le_of_eq hT1_card.symm) (le_of_eq hT2_card.symm)
        (fun a ha => (Finset.mem_filter.mp (hT1_sub ha)).2)
        (fun b hb => (Finset.mem_filter.mp (Finset.mem_filter.mp (hT2_sub hb)).1).2)
      exact hno_adj ((Finset.mem_filter.mp (hT2_sub hb)).2 a ha)
    · let E_l := H.edgeFinset.filter (fun e => Sym2.lift ⟨fun u v => 2 * x u * x v ≤
        0.45 / Real.sqrt (h : ℝ), fun _ _ => by dsimp; ring_nf⟩ e)
      have huC : u ∈ C := hS1C huS1
      have hlight_u : ∀ v ∈ (S1 \ S1_miss).filter (H.Adj u), s(u, v) ∈ E_l := by
        intro v hv
        have huv : H.Adj u v := (Finset.mem_filter.mp hv).2
        have hvC : v ∈ C := hS1C (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1
        have hu_lt : x u < (0.044 : ℝ) * p ^ (-4 * (k : ℤ)) := by
          by_contra hge
          push Not at hge
          exact huV0 (Finset.mem_filter.mpr ⟨huC, hge⟩)
        have hv_le := hM_ub v hvC
        have hp_neg2 : p ^ (-4 * (k : ℤ)) * p ^ (-4 * (k : ℤ)) = (p ^ (8 * k))⁻¹ := by
          rw [← sq, show (-4 * (k : ℤ)) = -((4 * k : ℕ) : ℤ) by push_cast; ring, zpow_neg,
            zpow_natCast, inv_pow, ← pow_mul, show 4 * k * 2 = 8 * k by ring]
        have hprod : 2 * x u * x v ≤ 0.45 / Real.sqrt (h : ℝ) := by
          have h1 : 2 * x u * x v ≤ 2 * ((0.044 : ℝ) * p ^ (-4 * (k : ℤ))) * (5 * p ^ (-4 * (k : ℤ))) := by
            gcongr <;> exact hx_nn _
          have h2 : 2 * ((0.044 : ℝ) * p ^ (-4 * (k : ℤ))) * (5 * p ^ (-4 * (k : ℤ))) =
              0.44 / Real.sqrt (h : ℝ) := by
            calc
              2 * ((0.044 : ℝ) * p ^ (-4 * (k : ℤ))) * (5 * p ^ (-4 * (k : ℤ)))
                = 0.44 * (p ^ (-4 * (k : ℤ)) * p ^ (-4 * (k : ℤ))) := by ring
              _ = 0.44 * (p ^ (8 * k))⁻¹ := by rw [hp_neg2]
              _ = 0.44 / Real.sqrt (h : ℝ) := by rw [hp_8k, div_eq_mul_inv]
          have h3 : 0.44 / Real.sqrt (h : ℝ) ≤ 0.45 / Real.sqrt (h : ℝ) :=
            div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
          linarith
        exact Finset.mem_filter.mpr ⟨H.mem_edgeFinset.mpr huv, by simpa [Sym2.lift_mk] using hprod⟩
      have hcard_le : ((S1 \ S1_miss).filter (H.Adj u)).card ≤ E_l.card := by
        refine Finset.card_le_card_of_injOn (fun v => s(u, v)) (fun v hv => hlight_u v hv) ?_
        intro v1 hv1 v2 hv2 heq
        rw [Finset.mem_coe, Finset.mem_filter] at hv1 hv2
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact h2
        · exact absurd h2.symm (H.ne_of_adj hv1.2)
      exact hcard_le.trans hlight
  have hdegA := hdeg_side A_p B_p hA_sub hB_sub hdisj hmax_A
  have hdegB : ∀ w ∈ B_p, ((B_p \ B_miss).filter (H.Adj w)).card ≤ k - 1 := by
    intro w hw
    have h1 := hdeg_side B_p A_p hB_sub hA_sub hdisj.symm hmax_B w hw
    simpa only [B_miss] using h1
  exact ⟨hAmiss_ub, hBmiss_ub, hdegA, hdegB⟩

set_option maxHeartbeats 800000 in
open Classical in
lemma sec7_bootstrap_step {k n m : ℕ} (hk : 3 ≤ k) (hm1 : 1 ≤ m) (hm2 : m ≤ 4 * k - 4)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (hfree : IsWheelFree k H)
    (h : ℕ) (p rho : ℝ)
    (hp_pos : 0 < p) (hp_ge1 : 1 ≤ p)
    (hp_16k : p ^ (16 * k) = (h : ℝ)) (hp_8k : p ^ (8 * k) = Real.sqrt (h : ℝ))
    (hH_ncard : H.edgeSet.ncard = h)
    (hp8k_big : (10 ^ 9 * (k : ℝ)) ≤ p ^ (8 * k))
    (hsqrt_lt : p ^ (8 * k) < rho) (hrho_ub : rho ≤ 2 * p ^ (8 * k))
    (C : Finset (Fin n)) (x : Fin n → ℝ)
    (hx_nn : ∀ v, 0 ≤ x v) (hx_norm : ∑ v : Fin n, x v ^ 2 = 1)
    (hM_ub : ∀ v ∈ C, x v ≤ 5 * p ^ (-4 * (k : ℤ)))
    (hC_card : (C.card : ℝ) ≤ 521 * p ^ (8 * k))
    (hlight : (H.edgeFinset.filter (fun e => Sym2.lift ⟨fun u v => 2 * x u * x v ≤
      0.45 / Real.sqrt (h : ℝ), fun _ _ => by dsimp; ring_nf⟩ e)).card ≤ k - 1)
    (A_p B_p : Finset (Fin n)) (hU : A_p ∪ B_p = C) (hdisj : Disjoint A_p B_p)
    (hmax_A : ∀ u ∈ A_p, (rho / 2) * x u ≤ ∑ w ∈ B_p, if H.Adj u w then x w else 0)
    (hmax_B : ∀ w ∈ B_p, (rho / 2) * x w ≤ ∑ u ∈ A_p, if H.Adj w u then x u else 0)
    (K_in : ℕ) (hp8_ge : 2 * (K_in : ℝ) ≤ p ^ 8)
    (hsIn_ub : sIn H x A_p + sIn H x B_p ≤ (K_in : ℝ) * p ^ (2 * (m : ℤ)))
    (hcut_eq : sIn H x A_p + sIn H x B_p + cutWt H C x A_p = rho) :
    sIn H x A_p + sIn H x B_p ≤
      ((52100 * k + 2 + 8 * 10 ^ 13 * k ^ 3 * K_in + 1200 * K_in ^ 2 : ℕ) : ℝ) *
        p ^ (2 * ((m - 1 : ℕ) : ℤ)) := by
  classical
  have hB_small : (K_in : ℝ) * p ^ (2 * (m : ℤ)) ≤ p ^ (8 * k) := by
    have hp_exp : p ^ (2 * (m : ℤ)) ≤ p ^ (8 * k - 8 : ℕ) := by
      rw [show (2 * (m : ℤ)) = ((2 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
      exact pow_le_pow_right₀ hp_ge1 (by omega)
    have hmul : (K_in : ℝ) * p ^ (2 * (m : ℤ)) ≤ (K_in : ℝ) * p ^ (8 * k - 8 : ℕ) :=
      mul_le_mul_of_nonneg_left hp_exp (Nat.cast_nonneg _)
    have hp_eq : p ^ 8 * p ^ (8 * k - 8 : ℕ) = p ^ (8 * k) := by
      rw [← pow_add, show 8 + (8 * k - 8) = 8 * k by omega]
    nlinarith [pow_nonneg (le_of_lt hp_pos) (8 * k - 8)]
  obtain ⟨hAmiss_ub, hBmiss_ub, hdegA, hdegB⟩ := sec7_miss_and_deg hk H hfree h p rho hp_pos hp_16k hp_8k
    hH_ncard hp8k_big hsqrt_lt C x hx_nn hx_norm hM_ub hC_card hlight A_p B_p hU hdisj hmax_A hmax_B
    ((K_in : ℝ) * p ^ (2 * (m : ℤ))) (by positivity) hB_small hsIn_ub hcut_eq
  let V0 := C.filter (fun v => (0.044 : ℝ) * p ^ (-4 * (k : ℤ)) ≤ x v)
  have hA_sub : A_p ⊆ C := by rw [← hU]; exact Finset.subset_union_left
  have hB_sub : B_p ⊆ C := by rw [← hU]; exact Finset.subset_union_right
  have hside_ub : ∀ (S S_miss : Finset (Fin n)), S ⊆ C → S_miss ⊆ S →
      (∑ u ∈ S_miss, x u ^ 2 ≤ 10 ^ 13 * (k : ℝ) ^ 3 * ((K_in : ℝ) * p ^ (2 * (m : ℤ))) * p ^ (-8 * (k : ℤ))) →
      (∀ u ∈ S, ((S \ S_miss).filter (H.Adj u)).card ≤ k - 1) →
      sIn H x S ≤ (K_in : ℝ) * p ^ (2 * (m : ℤ)) →
      sIn H x S ≤ ((26050 * k + 1 + 4 * 10 ^ 13 * k ^ 3 * K_in + 600 * K_in ^ 2 : ℕ) : ℝ) *
        p ^ (2 * ((m - 1 : ℕ) : ℤ)) := by
    intro S S_miss hSC hSmS hSm_sq hdegS hsInS
    let delta : ℝ := p ^ (-2 : ℤ)
    let S_bad := S.filter (fun u => delta * rho * x u < ∑ v ∈ S, if H.Adj u v then x v else 0)
    have hdelta_pos : 0 < delta := zpow_pos hp_pos _
    have hSbad_sq : ∑ u ∈ S_bad, x u ^ 2 ≤ (K_in : ℝ) * p ^ (2 * (m : ℤ) + 2 - 8 * (k : ℤ)) := by
      have h1 : delta * rho * ∑ u ∈ S_bad, x u ^ 2 ≤ sIn H x S := by
        rw [Finset.mul_sum]
        calc
          ∑ u ∈ S_bad, delta * rho * x u ^ 2
            ≤ ∑ u ∈ S_bad, x u * ∑ v ∈ S, if H.Adj u v then x v else 0 := by
              refine Finset.sum_le_sum (fun u hu => ?_)
              have hlt := (Finset.mem_filter.mp hu).2
              have hle : delta * rho * x u * x u ≤ (∑ v ∈ S, if H.Adj u v then x v else 0) * x u :=
                mul_le_mul_of_nonneg_right (le_of_lt hlt) (hx_nn u)
              linarith
          _ = ∑ u ∈ S_bad, ∑ v ∈ S, if H.Adj u v then x u * x v else 0 := by
              refine Finset.sum_congr rfl (fun u _ => ?_)
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun v _ => by split_ifs <;> ring)
          _ ≤ ∑ u ∈ S, ∑ v ∈ S, if H.Adj u v then x u * x v else 0 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ =>
                Finset.sum_nonneg (fun _ _ => by split_ifs <;> [exact mul_nonneg (hx_nn _) (hx_nn _); exact le_rfl]))
      have h2 : delta * p ^ (8 * k) * ∑ u ∈ S_bad, x u ^ 2 ≤ (K_in : ℝ) * p ^ (2 * (m : ℤ)) := by
        have hnn : 0 ≤ delta * ∑ u ∈ S_bad, x u ^ 2 :=
          mul_nonneg (le_of_lt hdelta_pos) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
        have : delta * p ^ (8 * k) * ∑ u ∈ S_bad, x u ^ 2 ≤ delta * rho * ∑ u ∈ S_bad, x u ^ 2 := by
          nlinarith [hsqrt_lt]
        linarith
      have hp_inv : (delta * p ^ (8 * k))⁻¹ = p ^ (2 - 8 * (k : ℤ)) := by
        dsimp only [delta]
        rw [← zpow_natCast p (8 * k), ← zpow_add₀ (ne_of_gt hp_pos), ← zpow_neg]
        congr 1; push_cast; ring
      have h3 : ∑ u ∈ S_bad, x u ^ 2 ≤ ((K_in : ℝ) * p ^ (2 * (m : ℤ))) * (delta * p ^ (8 * k))⁻¹ :=
        (le_mul_inv_iff₀ (mul_pos hdelta_pos (pow_pos hp_pos _))).mpr (by linarith)
      rw [hp_inv, mul_assoc, ← zpow_add₀ (ne_of_gt hp_pos)] at h3
      convert h3 using 3
      ring
    have hSbadV0_card : ((S_bad ∩ V0).card : ℝ) ≤ 600 * (K_in : ℝ) * p ^ (2 * (m : ℤ) + 2) := by
      have hterm : ∀ u ∈ S_bad ∩ V0, (1 / 600 : ℝ) * p ^ (-8 * (k : ℤ)) ≤ x u ^ 2 := by
        intro u hu
        have huV0 := (Finset.mem_inter.mp hu).2
        have hu_lb : (0.044 : ℝ) * p ^ (-4 * (k : ℤ)) ≤ x u := (Finset.mem_filter.mp huV0).2
        have hp_sq : (p ^ (-4 * (k : ℤ))) ^ 2 = p ^ (-8 * (k : ℤ)) := by
          rw [← zpow_natCast _ 2, ← zpow_mul]; congr 1; ring
        have hsq := pow_le_pow_left₀ (by positivity) hu_lb 2
        rw [mul_pow, hp_sq] at hsq
        nlinarith [zpow_nonneg (le_of_lt hp_pos) (-8 * (k : ℤ))]
      have h1 : (1 / 600 : ℝ) * p ^ (-8 * (k : ℤ)) * ((S_bad ∩ V0).card : ℝ) ≤
          ∑ u ∈ S_bad, x u ^ 2 := by
        calc
          (1 / 600 : ℝ) * p ^ (-8 * (k : ℤ)) * ((S_bad ∩ V0).card : ℝ)
            = ∑ _u ∈ S_bad ∩ V0, ((1 / 600 : ℝ) * p ^ (-8 * (k : ℤ))) := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ ∑ u ∈ S_bad ∩ V0, x u ^ 2 := Finset.sum_le_sum hterm
          _ ≤ ∑ u ∈ S_bad, x u ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left (fun _ _ _ => sq_nonneg _)
      have hp_eq : p ^ (2 * (m : ℤ) + 2 - 8 * (k : ℤ)) * p ^ (8 * (k : ℤ)) = p ^ (2 * (m : ℤ) + 2) := by
        rw [← zpow_add₀ (ne_of_gt hp_pos)]; congr 1; ring
      have hp_inv : (p ^ (-8 * (k : ℤ)))⁻¹ = p ^ (8 * (k : ℤ)) := by
        rw [← zpow_neg]; congr 1; ring
      have h2 : (1 / 600 : ℝ) * ((S_bad ∩ V0).card : ℝ) ≤
          ((K_in : ℝ) * p ^ (2 * (m : ℤ) + 2 - 8 * (k : ℤ))) * p ^ (8 * (k : ℤ)) := by
        have hpos : 0 < p ^ (-8 * (k : ℤ)) := zpow_pos hp_pos _
        have h3 : (1 / 600 : ℝ) * p ^ (-8 * (k : ℤ)) * ((S_bad ∩ V0).card : ℝ) ≤
            (K_in : ℝ) * p ^ (2 * (m : ℤ) + 2 - 8 * (k : ℤ)) := h1.trans hSbad_sq
        calc
          (1 / 600 : ℝ) * ((S_bad ∩ V0).card : ℝ)
            = ((1 / 600 : ℝ) * p ^ (-8 * (k : ℤ)) * ((S_bad ∩ V0).card : ℝ)) * (p ^ (-8 * (k : ℤ)))⁻¹ := by
                field_simp
          _ ≤ (K_in : ℝ) * p ^ (2 * (m : ℤ) + 2 - 8 * (k : ℤ)) * p ^ (8 * (k : ℤ)) := by
                rw [← hp_inv]
                exact mul_le_mul_of_nonneg_right h3 (inv_nonneg.mpr (zpow_nonneg (le_of_lt hp_pos) _))
      rw [mul_assoc, hp_eq] at h2
      linarith
    let E_l := H.edgeFinset.filter (fun e => Sym2.lift ⟨fun u v => 2 * x u * x v ≤
      0.45 / Real.sqrt (h : ℝ), fun _ _ => by dsimp; ring_nf⟩ e)
    let f1 : Fin n → Fin n → ℝ := fun u v =>
      if H.Adj u v ∧ (u ∉ V0 ∨ v ∉ V0) then x u * x v else 0
    let f2 : Fin n → Fin n → ℝ := fun u v =>
      if H.Adj u v ∧ v ∈ S \ S_miss then x u * x v else 0
    let f3 : Fin n → Fin n → ℝ := fun u v =>
      if H.Adj u v ∧ u ∈ S \ S_miss then x u * x v else 0
    let f4 : Fin n → Fin n → ℝ := fun u v =>
      if H.Adj u v ∧ u ∈ S_miss ∧ u ∉ S_bad then x u * x v else 0
    let f5 : Fin n → Fin n → ℝ := fun u v =>
      if H.Adj u v ∧ v ∈ S_miss ∧ v ∉ S_bad then x u * x v else 0
    let f6 : Fin n → Fin n → ℝ := fun u v =>
      if H.Adj u v ∧ u ∈ S_bad ∩ V0 ∧ v ∈ S_bad ∩ V0 then x u * x v else 0
    have hpt : ∀ u ∈ S, ∀ v ∈ S, (if H.Adj u v then x u * x v else 0) ≤
        f1 u v + f2 u v + f3 u v + f4 u v + f5 u v + f6 u v := by
      intro u hu v hv
      have hnn : 0 ≤ x u * x v := mul_nonneg (hx_nn u) (hx_nn v)
      by_cases hadj : H.Adj u v
      · simp only [if_pos hadj]
        by_cases hV : u ∉ V0 ∨ v ∉ V0
        · have hf1 : f1 u v = x u * x v := if_pos ⟨hadj, hV⟩
          have hf2 : 0 ≤ f2 u v := by dsimp [f2]; split_ifs <;> [exact hnn; exact le_rfl]
          have hf3 : 0 ≤ f3 u v := by dsimp [f3]; split_ifs <;> [exact hnn; exact le_rfl]
          have hf4 : 0 ≤ f4 u v := by dsimp [f4]; split_ifs <;> [exact hnn; exact le_rfl]
          have hf5 : 0 ≤ f5 u v := by dsimp [f5]; split_ifs <;> [exact hnn; exact le_rfl]
          have hf6 : 0 ≤ f6 u v := by dsimp [f6]; split_ifs <;> [exact hnn; exact le_rfl]
          linarith
        · push Not at hV
          by_cases hvm : v ∈ S_miss
          · by_cases hum : u ∈ S_miss
            · by_cases hub : u ∈ S_bad
              · by_cases hvb : v ∈ S_bad
                · have hf6 : f6 u v = x u * x v :=
                    if_pos ⟨hadj, Finset.mem_inter.mpr ⟨hub, hV.1⟩, Finset.mem_inter.mpr ⟨hvb, hV.2⟩⟩
                  have hf1 : 0 ≤ f1 u v := by dsimp [f1]; split_ifs <;> [exact hnn; exact le_rfl]
                  have hf2 : 0 ≤ f2 u v := by dsimp [f2]; split_ifs <;> [exact hnn; exact le_rfl]
                  have hf3 : 0 ≤ f3 u v := by dsimp [f3]; split_ifs <;> [exact hnn; exact le_rfl]
                  have hf4 : 0 ≤ f4 u v := by dsimp [f4]; split_ifs <;> [exact hnn; exact le_rfl]
                  have hf5 : 0 ≤ f5 u v := by dsimp [f5]; split_ifs <;> [exact hnn; exact le_rfl]
                  linarith
                · have hf5 : f5 u v = x u * x v := if_pos ⟨hadj, hvm, hvb⟩
                  have hf1 : 0 ≤ f1 u v := by dsimp [f1]; split_ifs <;> [exact hnn; exact le_rfl]
                  have hf2 : 0 ≤ f2 u v := by dsimp [f2]; split_ifs <;> [exact hnn; exact le_rfl]
                  have hf3 : 0 ≤ f3 u v := by dsimp [f3]; split_ifs <;> [exact hnn; exact le_rfl]
                  have hf4 : 0 ≤ f4 u v := by dsimp [f4]; split_ifs <;> [exact hnn; exact le_rfl]
                  have hf6 : 0 ≤ f6 u v := by dsimp [f6]; split_ifs <;> [exact hnn; exact le_rfl]
                  linarith
              · have hf4 : f4 u v = x u * x v := if_pos ⟨hadj, hum, hub⟩
                have hf1 : 0 ≤ f1 u v := by dsimp [f1]; split_ifs <;> [exact hnn; exact le_rfl]
                have hf2 : 0 ≤ f2 u v := by dsimp [f2]; split_ifs <;> [exact hnn; exact le_rfl]
                have hf3 : 0 ≤ f3 u v := by dsimp [f3]; split_ifs <;> [exact hnn; exact le_rfl]
                have hf5 : 0 ≤ f5 u v := by dsimp [f5]; split_ifs <;> [exact hnn; exact le_rfl]
                have hf6 : 0 ≤ f6 u v := by dsimp [f6]; split_ifs <;> [exact hnn; exact le_rfl]
                linarith
            · have hf3 : f3 u v = x u * x v := if_pos ⟨hadj, Finset.mem_sdiff.mpr ⟨hu, hum⟩⟩
              have hf1 : 0 ≤ f1 u v := by dsimp [f1]; split_ifs <;> [exact hnn; exact le_rfl]
              have hf2 : 0 ≤ f2 u v := by dsimp [f2]; split_ifs <;> [exact hnn; exact le_rfl]
              have hf4 : 0 ≤ f4 u v := by dsimp [f4]; split_ifs <;> [exact hnn; exact le_rfl]
              have hf5 : 0 ≤ f5 u v := by dsimp [f5]; split_ifs <;> [exact hnn; exact le_rfl]
              have hf6 : 0 ≤ f6 u v := by dsimp [f6]; split_ifs <;> [exact hnn; exact le_rfl]
              linarith
          · have hf2 : f2 u v = x u * x v := if_pos ⟨hadj, Finset.mem_sdiff.mpr ⟨hv, hvm⟩⟩
            have hf1 : 0 ≤ f1 u v := by dsimp [f1]; split_ifs <;> [exact hnn; exact le_rfl]
            have hf3 : 0 ≤ f3 u v := by dsimp [f3]; split_ifs <;> [exact hnn; exact le_rfl]
            have hf4 : 0 ≤ f4 u v := by dsimp [f4]; split_ifs <;> [exact hnn; exact le_rfl]
            have hf5 : 0 ≤ f5 u v := by dsimp [f5]; split_ifs <;> [exact hnn; exact le_rfl]
            have hf6 : 0 ≤ f6 u v := by dsimp [f6]; split_ifs <;> [exact hnn; exact le_rfl]
            linarith
      · simp only [if_neg hadj]
        have hf1 : f1 u v = 0 := if_neg (fun h => hadj h.1)
        have hf2 : f2 u v = 0 := if_neg (fun h => hadj h.1)
        have hf3 : f3 u v = 0 := if_neg (fun h => hadj h.1)
        have hf4 : f4 u v = 0 := if_neg (fun h => hadj h.1)
        have hf5 : f5 u v = 0 := if_neg (fun h => hadj h.1)
        have hf6 : f6 u v = 0 := if_neg (fun h => hadj h.1)
        linarith
    have hp_exp_ge1 : 1 ≤ p ^ (2 * ((m - 1 : ℕ) : ℤ)) := by
      rw [show (2 * ((m - 1 : ℕ) : ℤ)) = ((2 * (m - 1) : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
      exact one_le_pow₀ hp_ge1
    have hf1_ub : (∑ u ∈ S, ∑ v ∈ S, f1 u v) ≤ 1 * p ^ (2 * ((m - 1 : ℕ) : ℤ)) := by
      have hsum_w : (∑ u ∈ S, ∑ v ∈ S, if H.Adj u v then
          (if u ∉ V0 ∨ v ∉ V0 then x u * x v else 0) else 0) =
          ∑ e ∈ edgesWithin H S, Sym2.lift ⟨fun u v =>
            2 * (if u ∉ V0 ∨ v ∉ V0 then x u * x v else 0), fun u v => by
            dsimp
            by_cases h1 : u ∉ V0 ∨ v ∉ V0 <;> by_cases h2 : v ∉ V0 ∨ u ∉ V0
            · simp [h1, h2]; ring
            · exfalso; exact h2 (h1.elim Or.inr Or.inl)
            · exfalso; exact h1 (h2.elim Or.inr Or.inl)
            · simp [h1, h2]⟩ e :=
        sum_within_weighted H S (fun u v => if u ∉ V0 ∨ v ∉ V0 then x u * x v else 0)
          (fun u v => by
            by_cases h1 : u ∉ V0 ∨ v ∉ V0 <;> by_cases h2 : v ∉ V0 ∨ u ∉ V0
            · simp [h1, h2]; ring
            · exfalso; exact h2 (h1.elim Or.inr Or.inl)
            · exfalso; exact h1 (h2.elim Or.inr Or.inl)
            · simp [h1, h2])
      have hf1_eq : (∑ u ∈ S, ∑ v ∈ S, f1 u v) =
          ∑ u ∈ S, ∑ v ∈ S, if H.Adj u v then (if u ∉ V0 ∨ v ∉ V0 then x u * x v else 0) else 0 := by
        refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
        by_cases hadj : H.Adj u v <;> by_cases hv : u ∉ V0 ∨ v ∉ V0 <;> simp [f1, hadj, hv]
      rw [hf1_eq, hsum_w]
      let E_s := (edgesWithin H S).filter (fun e => Sym2.lift ⟨fun u v => u ∉ V0 ∨ v ∉ V0,
        fun _ _ => propext or_comm⟩ e)
      have hE_sub : E_s ⊆ E_l := by
        intro e he
        induction e using Sym2.ind with
        | _ u v =>
          obtain ⟨heS, hV⟩ := Finset.mem_filter.mp he
          obtain ⟨huv, huS, hvS⟩ := (mem_edgesWithin H S).mp heS
          have hprod : 2 * x u * x v ≤ 0.45 / Real.sqrt (h : ℝ) := by
            have hbnd : ∀ a b, a ∈ S → b ∈ S → a ∉ V0 → 2 * x a * x b ≤ 0.45 / Real.sqrt (h : ℝ) := by
              intro a b haS hbS haV0
              have haC : a ∈ C := hSC haS
              have hbC : b ∈ C := hSC hbS
              have ha_lt : x a < (0.044 : ℝ) * p ^ (-4 * (k : ℤ)) := by
                by_contra hge; push Not at hge; exact haV0 (Finset.mem_filter.mpr ⟨haC, hge⟩)
              have hb_le := hM_ub b hbC
              have hp_neg2 : p ^ (-4 * (k : ℤ)) * p ^ (-4 * (k : ℤ)) = (p ^ (8 * k))⁻¹ := by
                rw [← sq, show (-4 * (k : ℤ)) = -((4 * k : ℕ) : ℤ) by push_cast; ring, zpow_neg,
                  zpow_natCast, inv_pow, ← pow_mul, show 4 * k * 2 = 8 * k by ring]
              have h1 : 2 * x a * x b ≤ 2 * ((0.044 : ℝ) * p ^ (-4 * (k : ℤ))) * (5 * p ^ (-4 * (k : ℤ))) := by
                gcongr <;> exact hx_nn _
              have h2 : 2 * ((0.044 : ℝ) * p ^ (-4 * (k : ℤ))) * (5 * p ^ (-4 * (k : ℤ))) =
                  0.44 / Real.sqrt (h : ℝ) := by
                calc
                  2 * ((0.044 : ℝ) * p ^ (-4 * (k : ℤ))) * (5 * p ^ (-4 * (k : ℤ)))
                    = 0.44 * (p ^ (-4 * (k : ℤ)) * p ^ (-4 * (k : ℤ))) := by ring
                  _ = 0.44 * (p ^ (8 * k))⁻¹ := by rw [hp_neg2]
                  _ = 0.44 / Real.sqrt (h : ℝ) := by rw [hp_8k, div_eq_mul_inv]
              have h3 : 0.44 / Real.sqrt (h : ℝ) ≤ 0.45 / Real.sqrt (h : ℝ) :=
                div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
              linarith
            rcases hV with ha | hb
            · exact hbnd u v huS hvS ha
            · have := hbnd v u hvS huS hb; linarith
          exact Finset.mem_filter.mpr ⟨H.mem_edgeFinset.mpr huv, by simpa [Sym2.lift_mk] using hprod⟩
      have hsub_light : (∑ e ∈ edgesWithin H S, Sym2.lift ⟨fun u v =>
            2 * (if u ∉ V0 ∨ v ∉ V0 then x u * x v else 0),
            fun _ _ => by dsimp; simp only [or_comm, mul_comm]⟩ e) ≤
          ∑ _e ∈ E_l, (0.45 : ℝ) / Real.sqrt (h : ℝ) := by
        calc
          ∑ e ∈ edgesWithin H S, Sym2.lift ⟨fun u v =>
              2 * (if u ∉ V0 ∨ v ∉ V0 then x u * x v else 0),
              fun _ _ => by dsimp; simp only [or_comm, mul_comm]⟩ e
            = ∑ e ∈ E_s, Sym2.lift ⟨fun u v => 2 * (x u * x v), fun _ _ => by dsimp; ring⟩ e := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl (fun e _ => ?_)
              induction e using Sym2.ind with
              | _ u v =>
                by_cases hV : u ∉ V0 ∨ v ∉ V0 <;> simp [hV]
          _ ≤ ∑ _e ∈ E_s, (0.45 : ℝ) / Real.sqrt (h : ℝ) := by
              refine Finset.sum_le_sum (fun e he => ?_)
              induction e using Sym2.ind with
              | _ u v =>
                have hel := (Finset.mem_filter.mp (hE_sub he)).2
                simp only [Sym2.lift_mk] at hel ⊢
                linarith
          _ ≤ ∑ _e ∈ E_l, (0.45 : ℝ) / Real.sqrt (h : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hE_sub (fun _ _ _ => div_nonneg (by norm_num) (Real.sqrt_nonneg _))
      have hEl_sum : ∑ _e ∈ E_l, (0.45 : ℝ) / Real.sqrt (h : ℝ) ≤ 1 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have h1 : (E_l.card : ℝ) ≤ k := by exact_mod_cast hlight.trans (Nat.sub_le k 1)
        have hsqrt_pos : 0 < Real.sqrt (h : ℝ) := by rw [← hp_8k]; exact pow_pos hp_pos _
        have hsqrt_ge_k : (k : ℝ) ≤ Real.sqrt (h : ℝ) := by
          rw [← hp_8k]
          have hk_le : (k : ℝ) ≤ 10 ^ 9 * (k : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
          exact hk_le.trans hp8k_big
        rw [mul_div_assoc', div_le_one hsqrt_pos]
        nlinarith [hsqrt_ge_k]
      linarith [hsub_light, hEl_sum, hp_exp_ge1]
    have hf2_ub : (∑ u ∈ S, ∑ v ∈ S, f2 u v) ≤ (13025 * (k : ℝ)) * p ^ (2 * ((m - 1 : ℕ) : ℤ)) := by
      have h1 : ∑ u ∈ S, ∑ v ∈ S, f2 u v ≤
          ∑ u ∈ S, (((S \ S_miss).filter (H.Adj u)).card : ℝ) * (25 * p ^ (-8 * (k : ℤ))) := by
        refine Finset.sum_le_sum (fun u hu => ?_)
        have hf2_eq : ∑ v ∈ S, f2 u v = ∑ v ∈ (S \ S_miss).filter (H.Adj u), x u * x v := by
          rw [← Finset.sum_subset Finset.sdiff_subset]
          · rw [Finset.sum_filter]
            refine Finset.sum_congr rfl (fun v hv => ?_)
            dsimp only [f2]
            by_cases h1 : H.Adj u v
            · rw [if_pos ⟨h1, hv⟩, if_pos h1]
            · rw [if_neg (fun h => h1 h.1), if_neg h1]
          · intro v hv hvn
            dsimp only [f2]
            rw [if_neg]
            rintro ⟨_, hvs⟩
            exact hvn hvs
        rw [hf2_eq]
        calc
          ∑ v ∈ (S \ S_miss).filter (H.Adj u), x u * x v
            ≤ ∑ _v ∈ (S \ S_miss).filter (H.Adj u), (25 * p ^ (-8 * (k : ℤ))) := by
              refine Finset.sum_le_sum (fun v hv => ?_)
              have hu_le := hM_ub u (hSC hu)
              have hv_le := hM_ub v (hSC (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1)
              have hp_neg2 : p ^ (-4 * (k : ℤ)) * p ^ (-4 * (k : ℤ)) = p ^ (-8 * (k : ℤ)) := by
                rw [← zpow_add₀ (ne_of_gt hp_pos)]; congr 1; ring
              calc
                x u * x v ≤ (5 * p ^ (-4 * (k : ℤ))) * (5 * p ^ (-4 * (k : ℤ))) :=
                  mul_le_mul hu_le hv_le (hx_nn v) (by positivity)
                _ = 25 * p ^ (-8 * (k : ℤ)) := by rw [← hp_neg2]; ring
          _ = (((S \ S_miss).filter (H.Adj u)).card : ℝ) * (25 * p ^ (-8 * (k : ℤ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have h2 : ∑ u ∈ S, (((S \ S_miss).filter (H.Adj u)).card : ℝ) * (25 * p ^ (-8 * (k : ℤ))) ≤
          (S.card : ℝ) * ((k : ℝ) * (25 * p ^ (-8 * (k : ℤ)))) := by
        calc
          ∑ u ∈ S, (((S \ S_miss).filter (H.Adj u)).card : ℝ) * (25 * p ^ (-8 * (k : ℤ)))
            ≤ ∑ _u ∈ S, ((k : ℝ) * (25 * p ^ (-8 * (k : ℤ)))) := by
              refine Finset.sum_le_sum (fun u hu => ?_)
              have hd : (((S \ S_miss).filter (H.Adj u)).card : ℝ) ≤ (k : ℝ) := by
                exact_mod_cast (hdegS u hu).trans (Nat.sub_le k 1)
              exact mul_le_mul_of_nonneg_right hd (by positivity)
          _ = (S.card : ℝ) * ((k : ℝ) * (25 * p ^ (-8 * (k : ℤ)))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hS_card : (S.card : ℝ) ≤ 521 * p ^ (8 * k) := by
        have hSc : (S.card : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast Finset.card_le_card hSC
        exact hSc.trans hC_card
      have hp_canc : p ^ (8 * k) * p ^ (-8 * (k : ℤ)) = 1 := by
        rw [← zpow_natCast, ← zpow_add₀ (ne_of_gt hp_pos),
          show ((8 * k : ℕ) : ℤ) + -8 * (k : ℤ) = 0 by push_cast; ring, zpow_zero]
      have h3 : (S.card : ℝ) * ((k : ℝ) * (25 * p ^ (-8 * (k : ℤ)))) ≤ 13025 * (k : ℝ) := by
        calc
          (S.card : ℝ) * ((k : ℝ) * (25 * p ^ (-8 * (k : ℤ))))
            ≤ (521 * p ^ (8 * k)) * ((k : ℝ) * (25 * p ^ (-8 * (k : ℤ)))) := by gcongr
          _ = 13025 * (k : ℝ) * (p ^ (8 * k) * p ^ (-8 * (k : ℤ))) := by ring
          _ = 13025 * (k : ℝ) := by rw [hp_canc, mul_one]
      have h4 : 13025 * (k : ℝ) ≤ 13025 * (k : ℝ) * p ^ (2 * ((m - 1 : ℕ) : ℤ)) :=
        le_mul_of_one_le_right (by positivity) hp_exp_ge1
      linarith
    have hf3_ub : (∑ u ∈ S, ∑ v ∈ S, f3 u v) ≤ (13025 * (k : ℝ)) * p ^ (2 * ((m - 1 : ℕ) : ℤ)) := by
      have hswap : (∑ u ∈ S, ∑ v ∈ S, f3 u v) = ∑ v ∈ S, ∑ u ∈ S, f2 v u := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun u _ => ?_))
        dsimp only [f2, f3]
        by_cases hadj : H.Adj u v
        · simp [hadj, hadj.symm, mul_comm]
        · simp [hadj, show ¬ H.Adj v u from fun h => hadj h.symm]
      rw [hswap]
      exact hf2_ub
    have hf4_ub : (∑ u ∈ S, ∑ v ∈ S, f4 u v) ≤
        (2 * 10 ^ 13 * (k : ℝ) ^ 3 * (K_in : ℝ)) * p ^ (2 * ((m - 1 : ℕ) : ℤ)) := by
      have h1 : (∑ u ∈ S, ∑ v ∈ S, f4 u v) ≤ ∑ u ∈ S_miss, delta * rho * x u ^ 2 := by
        have hsub_sum : (∑ u ∈ S, ∑ v ∈ S, f4 u v) = ∑ u ∈ S_miss \ S_bad, x u *
            ∑ v ∈ S, if H.Adj u v then x v else 0 := by
          rw [← Finset.sum_subset (Finset.sdiff_subset.trans hSmS)]
          · refine Finset.sum_congr rfl (fun u hu => ?_)
            have hmem := Finset.mem_sdiff.mp hu
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun v _ => ?_)
            dsimp only [f4]
            by_cases hadj : H.Adj u v
            · rw [if_pos ⟨hadj, hmem.1, hmem.2⟩, if_pos hadj]
            · rw [if_neg (fun h => hadj h.1), if_neg hadj, mul_zero]
          · intro u _ hu_not
            refine Finset.sum_eq_zero (fun v _ => ?_)
            dsimp only [f4]
            rw [if_neg]
            rintro ⟨_, hum, hub⟩
            exact hu_not (Finset.mem_sdiff.mpr ⟨hum, hub⟩)
        rw [hsub_sum]
        calc
          ∑ u ∈ S_miss \ S_bad, x u * ∑ v ∈ S, (if H.Adj u v then x v else 0)
            ≤ ∑ u ∈ S_miss \ S_bad, x u * (delta * rho * x u) := by
              refine Finset.sum_le_sum (fun u hu => ?_)
              have huS : u ∈ S := hSmS (Finset.mem_sdiff.mp hu).1
              have hnot : ¬ (delta * rho * x u < ∑ v ∈ S, if H.Adj u v then x v else 0) :=
                fun hlt => (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨huS, hlt⟩)
              exact mul_le_mul_of_nonneg_left (le_of_not_gt hnot) (hx_nn u)
          _ = ∑ u ∈ S_miss \ S_bad, delta * rho * x u ^ 2 := by
              refine Finset.sum_congr rfl (fun u _ => by ring)
          _ ≤ ∑ u ∈ S_miss, delta * rho * x u ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ =>
                mul_nonneg (mul_nonneg (le_of_lt hdelta_pos) (by linarith [pow_pos hp_pos (8 * k), hsqrt_lt]))
                  (sq_nonneg _))
      have hp_exp : p ^ (-2 : ℤ) * p ^ (8 * k) * p ^ (2 * (m : ℤ)) * p ^ (-8 * (k : ℤ)) =
          p ^ (2 * ((m - 1 : ℕ) : ℤ)) := by
        rw [← zpow_natCast p (8 * k), ← zpow_add₀ (ne_of_gt hp_pos), ← zpow_add₀ (ne_of_gt hp_pos),
          ← zpow_add₀ (ne_of_gt hp_pos)]
        congr 1
        zify [hm1]
        ring
      calc
        ∑ u ∈ S, ∑ v ∈ S, f4 u v
          ≤ delta * rho * ∑ u ∈ S_miss, x u ^ 2 := by rw [Finset.mul_sum]; exact h1
        _ ≤ (p ^ (-2 : ℤ) * (2 * p ^ (8 * k))) *
              (10 ^ 13 * (k : ℝ) ^ 3 * ((K_in : ℝ) * p ^ (2 * (m : ℤ))) * p ^ (-8 * (k : ℤ))) := by
              gcongr
        _ = 2 * 10 ^ 13 * (k : ℝ) ^ 3 * (K_in : ℝ) *
              (p ^ (-2 : ℤ) * p ^ (8 * k) * p ^ (2 * (m : ℤ)) * p ^ (-8 * (k : ℤ))) := by ring
        _ = (2 * 10 ^ 13 * (k : ℝ) ^ 3 * (K_in : ℝ)) * p ^ (2 * ((m - 1 : ℕ) : ℤ)) := by
            rw [hp_exp]
    have hf5_ub : (∑ u ∈ S, ∑ v ∈ S, f5 u v) ≤
        (2 * 10 ^ 13 * (k : ℝ) ^ 3 * (K_in : ℝ)) * p ^ (2 * ((m - 1 : ℕ) : ℤ)) := by
      have hswap : (∑ u ∈ S, ∑ v ∈ S, f5 u v) = ∑ v ∈ S, ∑ u ∈ S, f4 v u := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun u _ => ?_))
        dsimp only [f4, f5]
        by_cases hadj : H.Adj u v
        · simp [hadj, hadj.symm, mul_comm]
        · simp [hadj, show ¬ H.Adj v u from fun h => hadj h.symm]
      rw [hswap]
      exact hf4_ub
    have hf6_ub : (∑ u ∈ S, ∑ v ∈ S, f6 u v) ≤ (600 * (K_in : ℝ) ^ 2) * p ^ (2 * ((m - 1 : ℕ) : ℤ)) := by
      have h1 : (∑ u ∈ S, ∑ v ∈ S, f6 u v) ≤ (∑ u ∈ S_bad ∩ V0, x u) ^ 2 := by
        have h2 : (∑ u ∈ S, ∑ v ∈ S, f6 u v) = ∑ u ∈ S_bad ∩ V0, ∑ v ∈ S_bad ∩ V0,
            if H.Adj u v then x u * x v else 0 := by
          have hsub : S_bad ∩ V0 ⊆ S := Finset.inter_subset_left.trans (Finset.filter_subset _ _)
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl (fun u hu => ?_)
            rw [← Finset.sum_subset hsub]
            · refine Finset.sum_congr rfl (fun v hv => ?_)
              dsimp only [f6]
              by_cases hadj : H.Adj u v <;> simp [hadj, hu, hv]
            · intro v _ hvnot
              dsimp only [f6]; rw [if_neg]; rintro ⟨_, _, hv2⟩; exact hvnot hv2
          · intro u _ hunot
            refine Finset.sum_eq_zero (fun v _ => ?_)
            dsimp only [f6]; rw [if_neg]; rintro ⟨_, hu1, _⟩; exact hunot hu1
        rw [h2, sq, Finset.sum_mul]
        refine Finset.sum_le_sum (fun u _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun v _ => ?_)
        split_ifs <;> [exact le_rfl; exact mul_nonneg (hx_nn u) (hx_nn v)]
      have hcs := sq_sum_le_card_mul_sum_sq (s := S_bad ∩ V0) (f := x)
      have h3 : (∑ u ∈ S_bad ∩ V0, x u ^ 2) ≤ (K_in : ℝ) * p ^ (2 * (m : ℤ) + 2 - 8 * (k : ℤ)) :=
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left (fun _ _ _ => sq_nonneg _)).trans
          hSbad_sq
      have hp_exp : p ^ (2 * (m : ℤ) + 2) * p ^ (2 * (m : ℤ) + 2 - 8 * (k : ℤ)) ≤
          p ^ (2 * ((m - 1 : ℕ) : ℤ)) := by
        rw [← zpow_add₀ (ne_of_gt hp_pos)]
        refine zpow_le_zpow_right₀ hp_ge1 ?_
        zify [hm1]
        omega
      calc
        ∑ u ∈ S, ∑ v ∈ S, f6 u v ≤ (∑ u ∈ S_bad ∩ V0, x u) ^ 2 := h1
        _ ≤ ((S_bad ∩ V0).card : ℝ) * ∑ u ∈ S_bad ∩ V0, x u ^ 2 := hcs
        _ ≤ (600 * (K_in : ℝ) * p ^ (2 * (m : ℤ) + 2)) *
              ((K_in : ℝ) * p ^ (2 * (m : ℤ) + 2 - 8 * (k : ℤ))) := by
              gcongr
        _ = 600 * (K_in : ℝ) ^ 2 * (p ^ (2 * (m : ℤ) + 2) * p ^ (2 * (m : ℤ) + 2 - 8 * (k : ℤ))) := by
            ring
        _ ≤ 600 * (K_in : ℝ) ^ 2 * p ^ (2 * ((m - 1 : ℕ) : ℤ)) := by gcongr
    have hsum_all : sIn H x S ≤
        (∑ u ∈ S, ∑ v ∈ S, f1 u v) + (∑ u ∈ S, ∑ v ∈ S, f2 u v) +
        (∑ u ∈ S, ∑ v ∈ S, f3 u v) + (∑ u ∈ S, ∑ v ∈ S, f4 u v) +
        (∑ u ∈ S, ∑ v ∈ S, f5 u v) + (∑ u ∈ S, ∑ v ∈ S, f6 u v) := by
      unfold sIn
      have : (∑ u ∈ S, ∑ v ∈ S, (f1 u v + f2 u v + f3 u v + f4 u v + f5 u v + f6 u v)) =
          (∑ u ∈ S, ∑ v ∈ S, f1 u v) + (∑ u ∈ S, ∑ v ∈ S, f2 u v) +
          (∑ u ∈ S, ∑ v ∈ S, f3 u v) + (∑ u ∈ S, ∑ v ∈ S, f4 u v) +
          (∑ u ∈ S, ∑ v ∈ S, f5 u v) + (∑ u ∈ S, ∑ v ∈ S, f6 u v) := by
        simp only [Finset.sum_add_distrib]
      rw [← this]
      exact Finset.sum_le_sum (fun u hu => Finset.sum_le_sum (fun v hv => hpt u hu v hv))
    push_cast
    linarith [hsum_all, hf1_ub, hf2_ub, hf3_ub, hf4_ub, hf5_ub, hf6_ub]
  let A_miss := A_p.filter (fun u =>
    1 / (10 ^ 13 * (k : ℝ) ^ 3) ≤ ∑ w ∈ B_p, if H.Adj u w then 0 else x w ^ 2)
  let B_miss := B_p.filter (fun w =>
    1 / (10 ^ 13 * (k : ℝ) ^ 3) ≤ ∑ u ∈ A_p, if H.Adj w u then 0 else x u ^ 2)
  have hsIn_nnA : 0 ≤ sIn H x A_p :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> [exact mul_nonneg (hx_nn _) (hx_nn _); exact le_rfl]))
  have hsIn_nnB : 0 ≤ sIn H x B_p :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> [exact mul_nonneg (hx_nn _) (hx_nn _); exact le_rfl]))
  have hA := hside_ub A_p A_miss hA_sub (Finset.filter_subset _ _) hAmiss_ub hdegA (by linarith)
  have hB := hside_ub B_p B_miss hB_sub (Finset.filter_subset _ _) hBmiss_ub hdegB (by linarith)
  have hnat : 2 * (26050 * k + 1 + 4 * 10 ^ 13 * k ^ 3 * K_in + 600 * K_in ^ 2) =
      52100 * k + 2 + 8 * 10 ^ 13 * k ^ 3 * K_in + 1200 * K_in ^ 2 := by ring
  have hcoeff : ((52100 * k + 2 + 8 * 10 ^ 13 * k ^ 3 * K_in + 1200 * K_in ^ 2 : ℕ) : ℝ) =
      2 * ((26050 * k + 1 + 4 * 10 ^ 13 * k ^ 3 * K_in + 600 * K_in ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast hnat.symm
  calc
    sIn H x A_p + sIn H x B_p
      ≤ ((26050 * k + 1 + 4 * 10 ^ 13 * k ^ 3 * K_in + 600 * K_in ^ 2 : ℕ) : ℝ) *
          p ^ (2 * ((m - 1 : ℕ) : ℤ)) +
        ((26050 * k + 1 + 4 * 10 ^ 13 * k ^ 3 * K_in + 600 * K_in ^ 2 : ℕ) : ℝ) *
          p ^ (2 * ((m - 1 : ℕ) : ℤ)) := add_le_add hA hB
    _ = ((52100 * k + 2 + 8 * 10 ^ 13 * k ^ 3 * K_in + 1200 * K_in ^ 2 : ℕ) : ℝ) *
          p ^ (2 * ((m - 1 : ℕ) : ℤ)) := by rw [hcoeff]; ring

open Classical in
lemma sec7_bootstrap_iter {k n : ℕ} (hk : 3 ≤ k) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hfree : IsWheelFree k H) (h : ℕ) (p rho : ℝ)
    (hp_pos : 0 < p) (hp_ge1 : 1 ≤ p)
    (hp_16k : p ^ (16 * k) = (h : ℝ)) (hp_8k : p ^ (8 * k) = Real.sqrt (h : ℝ))
    (hH_ncard : H.edgeSet.ncard = h)
    (hp8k_big : (10 ^ 9 * (k : ℝ)) ≤ p ^ (8 * k))
    (hp8_Kstar : 2 * (Kstar_sec7 k : ℝ) ≤ p ^ 8)
    (hsqrt_lt : p ^ (8 * k) < rho) (hrho_ub : rho ≤ 2 * p ^ (8 * k))
    (C : Finset (Fin n)) (x : Fin n → ℝ)
    (hx_nn : ∀ v, 0 ≤ x v) (hx_norm : ∑ v : Fin n, x v ^ 2 = 1)
    (hM_ub : ∀ v ∈ C, x v ≤ 5 * p ^ (-4 * (k : ℤ)))
    (hC_card : (C.card : ℝ) ≤ 521 * p ^ (8 * k))
    (hlight : (H.edgeFinset.filter (fun e => Sym2.lift ⟨fun u v => 2 * x u * x v ≤
      0.45 / Real.sqrt (h : ℝ), fun _ _ => by dsimp; ring_nf⟩ e)).card ≤ k - 1)
    (A_mc B_mc : Finset (Fin n)) (hU : A_mc ∪ B_mc = C) (hdisj : Disjoint A_mc B_mc)
    (hmax_A : ∀ u ∈ A_mc, (rho / 2) * x u ≤ ∑ w ∈ B_mc, if H.Adj u w then x w else 0)
    (hmax_B : ∀ w ∈ B_mc, (rho / 2) * x w ≤ ∑ u ∈ A_mc, if H.Adj w u then x u else 0)
    (hinit : sIn H x A_mc + sIn H x B_mc ≤ (C2_sec7 k : ℝ) * p ^ (8 * k - 8))
    (hcut_eq : sIn H x A_mc + sIn H x B_mc + cutWt H C x A_mc = rho) :
    sIn H x A_mc + sIn H x B_mc ≤ (Kstar_sec7 k : ℝ) := by
  have hKboot_mono : ∀ a b : ℕ, a ≤ b → Kboot k a ≤ Kboot k b := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step b' _ ih =>
      refine ih.trans ?_
      dsimp only [Kboot]
      have hp2 : Kboot k b' ≤ 1200 * (Kboot k b') ^ 2 := by
        rcases Nat.eq_zero_or_pos (Kboot k b') with h0 | hpos
        · simp [h0]
        · calc
            Kboot k b' = 1 * Kboot k b' := (one_mul _).symm
            _ ≤ (1200 * Kboot k b') * Kboot k b' := Nat.mul_le_mul_right _ (by omega)
            _ = 1200 * (Kboot k b') ^ 2 := by ring
      omega
  have hinv : ∀ t : ℕ, t ≤ 4 * k - 4 →
      sIn H x A_mc + sIn H x B_mc ≤ (Kboot k t : ℝ) * p ^ (2 * ((4 * k - 4 - t : ℕ) : ℤ)) := by
    intro t ht
    induction t with
    | zero =>
      have hexp : 2 * ((4 * k - 4 - 0 : ℕ) : ℤ) = ((8 * k - 8 : ℕ) : ℤ) := by
        rw [Nat.sub_zero]
        zify [show 4 ≤ 4 * k by omega, show 8 ≤ 8 * k by omega]
        ring
      dsimp only [Kboot]
      rw [hexp, zpow_natCast]
      exact hinit
    | succ t ih =>
      have ht0 : t ≤ 4 * k - 4 := by omega
      have hm1 : 1 ≤ 4 * k - 4 - t := by omega
      have hm2 : 4 * k - 4 - t ≤ 4 * k - 4 := by omega
      have hKt_le : Kboot k t ≤ Kstar_sec7 k := hKboot_mono t (4 * k - 4) ht0
      have hp8_K : 2 * (Kboot k t : ℝ) ≤ p ^ 8 := by
        have : (Kboot k t : ℝ) ≤ (Kstar_sec7 k : ℝ) := by exact_mod_cast hKt_le
        linarith
      have hstep := sec7_bootstrap_step hk hm1 hm2 H hfree h p rho hp_pos hp_ge1 hp_16k hp_8k
        hH_ncard hp8k_big hsqrt_lt hrho_ub C x hx_nn hx_norm hM_ub hC_card hlight A_mc B_mc hU
        hdisj hmax_A hmax_B (Kboot k t) hp8_K (ih ht0) hcut_eq
      have hsub_eq : 4 * k - 4 - (t + 1) = (4 * k - 4 - t) - 1 := by omega
      rw [hsub_eq]
      exact hstep
  have hfin := hinv (4 * k - 4) le_rfl
  simpa [Kstar_sec7] using hfin

private lemma exists_inj_in_finset {n : ℕ} :
    ∀ (m : ℕ) (S : Finset (Fin n)), m ≤ S.card →
      ∃ f : Fin m → Fin n, Function.Injective f ∧ ∀ i, f i ∈ S
  | 0, _, _ => ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | m + 1, S, hcard => by
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha⟩ := hne
    have hcard' : m ≤ (S.erase a).card := by
      rw [Finset.card_erase_of_mem ha]
      omega
    obtain ⟨f, hf_inj, hf_mem⟩ := exists_inj_in_finset m (S.erase a) hcard'
    let g : Fin (m + 1) → Fin n := fun i => if h : i.val < m then f ⟨i.val, h⟩ else a
    refine ⟨g, ?_, ?_⟩
    · intro i j hij
      by_cases hi : i.val < m <;> by_cases hj : j.val < m
      · have hfeq : f ⟨i.val, hi⟩ = f ⟨j.val, hj⟩ := by simpa [g, hi, hj] using hij
        have hidx : (⟨i.val, hi⟩ : Fin m) = ⟨j.val, hj⟩ := hf_inj hfeq
        exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) hidx)
      · have hfa : f ⟨i.val, hi⟩ = a := by simpa [g, hi, hj] using hij
        exact False.elim ((Finset.mem_erase.mp (hf_mem ⟨i.val, hi⟩)).1 hfa)
      · have hfa : a = f ⟨j.val, hj⟩ := by simpa [g, hi, hj] using hij
        exact False.elim ((Finset.mem_erase.mp (hf_mem ⟨j.val, hj⟩)).1 hfa.symm)
      · exact Fin.ext (by omega)
    · intro i
      by_cases hi : i.val < m
      · simpa [g, hi] using Finset.erase_subset a S (hf_mem ⟨i.val, hi⟩)
      · simpa [g, hi] using ha

set_option maxHeartbeats 800000 in
lemma section7_contra_deg {k n : ℕ} (hk : 3 ≤ k) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hfree : IsWheelFree k H) (h : ℕ) (p : ℝ)
    (hp_pos : 0 < p) (hp_8k : p ^ (8 * k) = Real.sqrt (h : ℝ))
    (hp8k_big : (B7_sec7 k : ℝ) ^ k ≤ p ^ (8 * k))
    (C : Finset (Fin n)) (x : Fin n → ℝ) (hx_nn : ∀ v, 0 ≤ x v)
    (V0 : Finset (Fin n)) (hV0_lb : ∀ v ∈ V0, (0.044 : ℝ) * p ^ (-4 * (k : ℤ)) ≤ x v)
    (hCV0_card : (C \ V0).card ≤ 2 * (k - 1))
    (S1 S2 S1_miss S2_miss : Finset (Fin n))
    (hS1 : S1 ⊆ C) (hS2 : S2 ⊆ C) (hdisj : Disjoint S1 S2)
    (hS1m : S1_miss ⊆ S1) (hS2m : S2_miss ⊆ S2)
    (hmiss2 : ∀ w ∈ S2 \ S2_miss,
      (∑ u ∈ S1, if H.Adj w u then (0 : ℝ) else x u ^ 2) < 1 / (10 ^ 13 * (k : ℝ) ^ 3))
    (hdeg1 : ∀ u ∈ S1, ((S1 \ S1_miss).filter (H.Adj u)).card ≤ k - 1)
    (d1 d2 : ℕ) (hd1_lt : d1 < k) (hd2_lt : d2 < k) (hle : d1 ≤ d2) (hk_sum : k ≤ d1 + d2)
    (hT1 : (1 / (10 ^ 6 * (k : ℝ))) * p ^ (8 * k) ≤
      ((((S1 \ S1_miss) ∩ V0).filter (fun u =>
        d1 ≤ ((S1 \ S1_miss).filter (H.Adj u)).card)).card : ℝ))
    (hT2 : (1 / (10 ^ 6 * (k : ℝ))) * p ^ (8 * k) ≤
      ((((S2 \ S2_miss) ∩ V0).filter (fun w =>
        d2 ≤ ((S2 \ S2_miss).filter (H.Adj w)).card)).card : ℝ)) :
    False := by
  classical
  let S1_good := S1 \ S1_miss
  let S2_good := S2 \ S2_miss
  let S1_V0 := S1_good ∩ V0
  let S2_V0 := S2_good ∩ V0
  let T : ℝ := (1 / (10 ^ 6 * (k : ℝ))) * p ^ (8 * k)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hp8k_pos : 0 < p ^ (8 * k) := pow_pos hp_pos _
  have hB7_lb : 10 ^ 15 * (k : ℝ) ^ 4 ≤ (B7_sec7 k : ℝ) := by
    have hnat : 10 ^ 15 * k ^ 4 ≤ B7_sec7 k := by
      have hkbad : 1 ≤ Kbad_sec7 k + 1 := Nat.succ_pos _
      have hmul : 10 ^ 15 * k ^ 4 ≤ 10 ^ 15 * k ^ 4 * (Kbad_sec7 k + 1) :=
        Nat.le_mul_of_pos_right _ hkbad
      unfold B7_sec7
      omega
    exact_mod_cast hnat
  have hp8k_huge : (10 ^ 15 * (k : ℝ) ^ 4) ^ 3 ≤ p ^ (8 * k) := by
    have hpow3 : (10 ^ 15 * (k : ℝ) ^ 4) ^ 3 ≤ (B7_sec7 k : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hB7_lb 3
    have hB1 : (1 : ℝ) ≤ (B7_sec7 k : ℝ) := by
      have : (1 : ℝ) ≤ 10 ^ 15 * (k : ℝ) ^ 4 := by
        have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
        nlinarith [pow_le_pow_left₀ (by norm_num) hk3 4]
      linarith
    have hpowk : (B7_sec7 k : ℝ) ^ 3 ≤ (B7_sec7 k : ℝ) ^ k := pow_le_pow_right₀ hB1 hk
    exact hpow3.trans (hpowk.trans hp8k_big)
  have hT_big : 100 * (k : ℝ) ^ 2 ≤ T / 2 := by
    dsimp only [T]
    have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h1 : 200 * 10 ^ 6 * (k : ℝ) ^ 3 ≤ p ^ (8 * k) := by
      have h2 : 200 * 10 ^ 6 * (k : ℝ) ^ 3 ≤ (10 ^ 15 * (k : ℝ) ^ 4) ^ 3 := by
        have hkp : (1 : ℝ) ≤ (k : ℝ) ^ 9 := one_le_pow₀ (by linarith)
        nlinarith [pow_nonneg (le_of_lt hk_pos) 3]
      exact h2.trans hp8k_huge
    rw [le_div_iff₀ (by positivity)]
    calc
      100 * (k : ℝ) ^ 2 * 2 = (200 * 10 ^ 6 * (k : ℝ) ^ 3) / (10 ^ 6 * (k : ℝ)) := by
        field_simp; ring
      _ ≤ p ^ (8 * k) / (10 ^ 6 * (k : ℝ)) := div_le_div_of_nonneg_right h1 (by positivity)
      _ = 1 / (10 ^ 6 * (k : ℝ)) * p ^ (8 * k) := by ring
  have hT_ge1 : 1 ≤ T := by
    have : (1 : ℝ) ≤ 100 * (k : ℝ) ^ 2 := by
      have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    linarith
  have hS2_ne : (S2_V0.filter (fun w => d2 ≤ (S2_good.filter (H.Adj w)).card)).Nonempty := by
    rw [← Finset.card_pos]
    by_contra h0
    have hc : (S2_V0.filter (fun w => d2 ≤ (S2_good.filter (H.Adj w)).card)).card = 0 :=
      Nat.eq_zero_of_not_pos h0
    have hcard0 : ((((S2 \ S2_miss) ∩ V0).filter (fun w =>
        d2 ≤ ((S2 \ S2_miss).filter (H.Adj w)).card)).card : ℝ) = 0 := by
      have : (((S2 \ S2_miss) ∩ V0).filter (fun w =>
          d2 ≤ ((S2 \ S2_miss).filter (H.Adj w)).card)).card = 0 := by
        simpa [S2_V0, S2_good] using hc
      exact_mod_cast this
    have hT_pos : (0 : ℝ) < (1 / (10 ^ 6 * (k : ℝ))) * p ^ (8 * k) := by
      change 0 < T
      linarith only [hT_ge1]
    linarith only [hT2, hcard0, hT_pos]
  obtain ⟨v, hv_mem⟩ := hS2_ne
  have hv_V0 : v ∈ S2_V0 := (Finset.mem_filter.mp hv_mem).1
  have hv_good : v ∈ S2_good := (Finset.mem_inter.mp hv_V0).1
  have hv_deg : d2 ≤ (S2_good.filter (H.Adj v)).card := (Finset.mem_filter.mp hv_mem).2
  obtain ⟨Bs, hBs_sub, hBs_card⟩ := Finset.exists_subset_card_eq hv_deg
  obtain ⟨b, hb_inj, hb_mem⟩ := exists_inj_in_finset d2 Bs (by omega)
  have hvb : ∀ i, H.Adj v (b i) := fun i => (Finset.mem_filter.mp (hBs_sub (hb_mem i))).2
  have hb_good : ∀ i, b i ∈ S2_good := fun i => (Finset.mem_filter.mp (hBs_sub (hb_mem i))).1
  let S1_com := S1_V0.filter (fun u => H.Adj v u ∧ ∀ i : Fin d2, H.Adj (b i) u)
  have hmiss_cnt : ∀ w ∈ S2_good,
      ((S1_V0.filter (fun u => ¬ H.Adj w u)).card : ℝ) ≤
        (600 / (10 ^ 13 * (k : ℝ) ^ 3)) * p ^ (8 * k) := by
    intro w hw
    let Mw := S1_V0.filter (fun u => ¬ H.Adj w u)
    have hMw_S1 : Mw ⊆ S1 := by
      intro u hu
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hu).1).1).1
    have hp_neg_canc : (p ^ (-4 * (k : ℤ))) ^ 2 * p ^ (8 * k) = 1 := by
      rw [← zpow_natCast (p ^ (-4 * (k : ℤ))) 2, ← zpow_mul, ← zpow_natCast p (8 * k),
        ← zpow_add₀ (ne_of_gt hp_pos),
        show -4 * (k : ℤ) * ((2 : ℕ) : ℤ) + ((8 * k : ℕ) : ℤ) = 0 by push_cast; ring, zpow_zero]
    have hlow : ((Mw.card : ℝ) * ((1 / 600 : ℝ) * p ^ (-8 * (k : ℤ)))) ≤ ∑ u ∈ Mw, x u ^ 2 := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum (fun u hu => ?_)
      have huV0 : u ∈ V0 := (Finset.mem_inter.mp (Finset.mem_filter.mp hu).1).2
      have hxu_lb := hV0_lb u huV0
      have hsq : ((0.044 : ℝ) * p ^ (-4 * (k : ℤ))) ^ 2 ≤ x u ^ 2 :=
        pow_le_pow_left₀ (by positivity) hxu_lb 2
      have hnum : (1 / 600 : ℝ) * p ^ (-8 * (k : ℤ)) ≤ ((0.044 : ℝ) * p ^ (-4 * (k : ℤ))) ^ 2 := by
        have hp_neg_eq : (p ^ (-4 * (k : ℤ))) ^ 2 = p ^ (-8 * (k : ℤ)) := by
          rw [← zpow_natCast (p ^ (-4 * (k : ℤ))) 2, ← zpow_mul]
          congr 1; ring
        rw [mul_pow, hp_neg_eq]
        have hp_nn : 0 ≤ p ^ (-8 * (k : ℤ)) := zpow_nonneg (le_of_lt hp_pos) _
        nlinarith
      exact hnum.trans hsq
    have hsum_le : ∑ u ∈ Mw, x u ^ 2 ≤ ∑ u ∈ S1, if H.Adj w u then (0 : ℝ) else x u ^ 2 := by
      have h1 : ∑ u ∈ Mw, x u ^ 2 = ∑ u ∈ Mw, if H.Adj w u then (0 : ℝ) else x u ^ 2 := by
        refine Finset.sum_congr rfl (fun u hu => ?_)
        have hnot : ¬ H.Adj w u := (Finset.mem_filter.mp hu).2
        simp [hnot]
      rw [h1]
      exact Finset.sum_le_sum_of_subset_of_nonneg hMw_S1 (fun _ _ _ => by split_ifs <;> positivity)
    have hlt := hmiss2 w hw
    have hcomb : (Mw.card : ℝ) * ((1 / 600 : ℝ) * p ^ (-8 * (k : ℤ))) <
        1 / (10 ^ 13 * (k : ℝ) ^ 3) := lt_of_le_of_lt (hlow.trans hsum_le) hlt
    have hp_eq : p ^ (8 * k) * p ^ (-8 * (k : ℤ)) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ (ne_of_gt hp_pos),
        show ((8 * k : ℕ) : ℤ) + -8 * (k : ℤ) = 0 by push_cast; ring, zpow_zero]
    have hmul := mul_lt_mul_of_pos_right hcomb (show 0 < 600 * p ^ (8 * k) by positivity)
    have hlhs : (Mw.card : ℝ) * ((1 / 600 : ℝ) * p ^ (-8 * (k : ℤ))) * (600 * p ^ (8 * k)) =
        (Mw.card : ℝ) := by
      calc
        (Mw.card : ℝ) * ((1 / 600 : ℝ) * p ^ (-8 * (k : ℤ))) * (600 * p ^ (8 * k))
          = (Mw.card : ℝ) * (p ^ (8 * k) * p ^ (-8 * (k : ℤ))) := by ring
        _ = (Mw.card : ℝ) := by rw [hp_eq, mul_one]
    have hrhs : 1 / (10 ^ 13 * (k : ℝ) ^ 3) * (600 * p ^ (8 * k)) =
        (600 / (10 ^ 13 * (k : ℝ) ^ 3)) * p ^ (8 * k) := by ring
    linarith
  have hS1V0_miss : ((S1_V0 \ S1_com).card : ℝ) ≤ (600 / (10 ^ 13 * (k : ℝ) ^ 2)) * p ^ (8 * k) := by
    have hsub : S1_V0 \ S1_com ⊆
        (S1_V0.filter (fun u => ¬ H.Adj v u)) ∪
        Finset.univ.biUnion (fun i : Fin d2 => S1_V0.filter (fun u => ¬ H.Adj (b i) u)) := by
      intro u hu
      rcases Finset.mem_sdiff.mp hu with ⟨huV0, hnc⟩
      simp only [S1_com, Finset.mem_filter, not_and] at hnc
      by_cases hvu : H.Adj v u
      · have hnb : ¬ ∀ i : Fin d2, H.Adj (b i) u := hnc huV0 hvu
        push Not at hnb
        obtain ⟨i, hi⟩ := hnb
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          Finset.mem_filter.mpr ⟨huV0, hi⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huV0, hvu⟩)
    have hcard_nat : (S1_V0 \ S1_com).card ≤
        (S1_V0.filter (fun u => ¬ H.Adj v u)).card +
        ∑ i : Fin d2, (S1_V0.filter (fun u => ¬ H.Adj (b i) u)).card :=
      (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left Finset.card_biUnion_le _))
    have hcard_real : ((S1_V0 \ S1_com).card : ℝ) ≤
        ((S1_V0.filter (fun u => ¬ H.Adj v u)).card : ℝ) +
        ∑ i : Fin d2, ((S1_V0.filter (fun u => ¬ H.Adj (b i) u)).card : ℝ) := by
      exact_mod_cast hcard_nat
    have hsum_bi : ∑ i : Fin d2, ((S1_V0.filter (fun u => ¬ H.Adj (b i) u)).card : ℝ) ≤
        (d2 : ℝ) * ((600 / (10 ^ 13 * (k : ℝ) ^ 3)) * p ^ (8 * k)) := by
      calc
        ∑ i : Fin d2, ((S1_V0.filter (fun u => ¬ H.Adj (b i) u)).card : ℝ)
          ≤ ∑ _i : Fin d2, (600 / (10 ^ 13 * (k : ℝ) ^ 3)) * p ^ (8 * k) :=
            Finset.sum_le_sum (fun i _ => hmiss_cnt (b i) (hb_good i))
        _ = (d2 : ℝ) * ((600 / (10 ^ 13 * (k : ℝ) ^ 3)) * p ^ (8 * k)) := by
            simp
    have hv_cnt := hmiss_cnt v hv_good
    have hd2_le_k : (1 + (d2 : ℝ)) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 + d2 ≤ k)
    calc
      ((S1_V0 \ S1_com).card : ℝ)
        ≤ (1 + (d2 : ℝ)) * ((600 / (10 ^ 13 * (k : ℝ) ^ 3)) * p ^ (8 * k)) := by linarith
      _ ≤ (k : ℝ) * ((600 / (10 ^ 13 * (k : ℝ) ^ 3)) * p ^ (8 * k)) := by
          gcongr
      _ = (600 / (10 ^ 13 * (k : ℝ) ^ 2)) * p ^ (8 * k) := by
          field_simp
  let BadNbrs := (S1_good \ S1_com).biUnion (fun w => S1_good.filter (H.Adj w))
  let S1_deg1 := S1_V0.filter (fun u => d1 ≤ (S1_good.filter (H.Adj u)).card)
  let U_ok := S1_deg1 \ ((S1_V0 \ S1_com) ∪ BadNbrs)
  have hS1good_miss : ((S1_good \ S1_com).card : ℝ) ≤
      (600 / (10 ^ 13 * (k : ℝ) ^ 2)) * p ^ (8 * k) + 2 * (k : ℝ) := by
    have hsub : S1_good \ S1_com ⊆ (S1_V0 \ S1_com) ∪ (C \ V0) := by
      intro u hu
      rcases Finset.mem_sdiff.mp hu with ⟨hug, hnc⟩
      by_cases huV0 : u ∈ V0
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hug, huV0⟩, hnc⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hS1 (Finset.mem_sdiff.mp hug).1, huV0⟩)
    have hcn : (S1_good \ S1_com).card ≤ (S1_V0 \ S1_com).card + (C \ V0).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hcr : ((S1_good \ S1_com).card : ℝ) ≤
        ((S1_V0 \ S1_com).card : ℝ) + ((C \ V0).card : ℝ) := by exact_mod_cast hcn
    have hCV0_r : ((C \ V0).card : ℝ) ≤ 2 * (k : ℝ) := by
      exact_mod_cast (hCV0_card.trans (by omega : 2 * (k - 1) ≤ 2 * k))
    linarith
  have hBad_card : (BadNbrs.card : ℝ) ≤
      (k : ℝ) * ((600 / (10 ^ 13 * (k : ℝ) ^ 2)) * p ^ (8 * k) + 2 * (k : ℝ)) := by
    have h1 : BadNbrs.card ≤ ∑ w ∈ S1_good \ S1_com, (S1_good.filter (H.Adj w)).card :=
      Finset.card_biUnion_le
    have h2 : ∑ w ∈ S1_good \ S1_com, (S1_good.filter (H.Adj w)).card ≤
        ∑ _w ∈ S1_good \ S1_com, k := by
      refine Finset.sum_le_sum (fun w hw => ?_)
      have hwS1 : w ∈ S1 := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).1
      exact (hdeg1 w hwS1).trans (Nat.sub_le k 1)
    have h3 : (BadNbrs.card : ℝ) ≤ ((S1_good \ S1_com).card : ℝ) * (k : ℝ) := by
      have hnat : BadNbrs.card ≤ (S1_good \ S1_com).card * k := by
        simpa [Finset.sum_const, smul_eq_mul] using h1.trans h2
      exact_mod_cast hnat
    nlinarith
  have hRem_small : (((S1_V0 \ S1_com) ∪ BadNbrs).card : ℝ) ≤ T / 2 := by
    have h1 : (((S1_V0 \ S1_com) ∪ BadNbrs).card : ℝ) ≤
        ((S1_V0 \ S1_com).card : ℝ) + (BadNbrs.card : ℝ) := by
      exact_mod_cast Finset.card_union_le _ _
    have h2 : ((S1_V0 \ S1_com).card : ℝ) + (BadNbrs.card : ℝ) ≤
        (600 / (10 ^ 13 * (k : ℝ) ^ 2) + 600 / (10 ^ 13 * (k : ℝ))) * p ^ (8 * k) +
          2 * (k : ℝ) ^ 2 := by
      have hk_nz : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
      calc
        ((S1_V0 \ S1_com).card : ℝ) + (BadNbrs.card : ℝ)
          ≤ (600 / (10 ^ 13 * (k : ℝ) ^ 2)) * p ^ (8 * k) +
              (k : ℝ) * ((600 / (10 ^ 13 * (k : ℝ) ^ 2)) * p ^ (8 * k) + 2 * (k : ℝ)) := by
            linarith
        _ = (600 / (10 ^ 13 * (k : ℝ) ^ 2) + 600 / (10 ^ 13 * (k : ℝ))) * p ^ (8 * k) +
              2 * (k : ℝ) ^ 2 := by field_simp; ring
    have h3 : (600 / (10 ^ 13 * (k : ℝ) ^ 2) + 600 / (10 ^ 13 * (k : ℝ))) * p ^ (8 * k) ≤
        T / 4 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by linarith [show (3 : ℝ) ≤ k by exact_mod_cast hk]
      have hcoef : 600 / (10 ^ 13 * (k : ℝ) ^ 2) + 600 / (10 ^ 13 * (k : ℝ)) ≤
          1 / (4 * 10 ^ 6 * (k : ℝ)) := by
        have hk2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
        have h_1 : 600 / (10 ^ 13 * (k : ℝ) ^ 2) ≤ 600 / (10 ^ 13 * (k : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
        have hsum_same : 600 / (10 ^ 13 * (k : ℝ)) + 600 / (10 ^ 13 * (k : ℝ)) =
            1200 / (10 ^ 13 * (k : ℝ)) := by ring
        calc
          600 / (10 ^ 13 * (k : ℝ) ^ 2) + 600 / (10 ^ 13 * (k : ℝ))
            ≤ 600 / (10 ^ 13 * (k : ℝ)) + 600 / (10 ^ 13 * (k : ℝ)) := by linarith
          _ = 1200 / (10 ^ 13 * (k : ℝ)) := hsum_same
          _ ≤ 1 / (4 * 10 ^ 6 * (k : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
      calc
        (600 / (10 ^ 13 * (k : ℝ) ^ 2) + 600 / (10 ^ 13 * (k : ℝ))) * p ^ (8 * k)
          ≤ (1 / (4 * 10 ^ 6 * (k : ℝ))) * p ^ (8 * k) :=
            mul_le_mul_of_nonneg_right hcoef (le_of_lt hp8k_pos)
        _ = T / 4 := by dsimp only [T]; ring
    have h4 : 2 * (k : ℝ) ^ 2 ≤ T / 4 := by linarith [hT_big]
    linarith
  have hUok_card : T / 2 ≤ (U_ok.card : ℝ) := by
    have hT1' : T ≤ (S1_deg1.card : ℝ) := by
      dsimp only [T, S1_deg1, S1_V0, S1_good]
      exact hT1
    have hsub := Finset.card_sdiff_add_card_inter S1_deg1 ((S1_V0 \ S1_com) ∪ BadNbrs)
    have hle : S1_deg1.card ≤ U_ok.card + ((S1_V0 \ S1_com) ∪ BadNbrs).card := by
      have hinter := Finset.card_le_card
        (Finset.inter_subset_right : S1_deg1 ∩ ((S1_V0 \ S1_com) ∪ BadNbrs) ⊆ (S1_V0 \ S1_com) ∪ BadNbrs)
      dsimp only [U_ok]
      omega
    have hler : (S1_deg1.card : ℝ) ≤ (U_ok.card : ℝ) + (((S1_V0 \ S1_com) ∪ BadNbrs).card : ℝ) := by
      exact_mod_cast hle
    linarith only [hT1', hler, hRem_small]
  have hUok_big : 100 * (k : ℝ) ^ 2 ≤ (U_ok.card : ℝ) := hT_big.trans hUok_card
  have hUok_sub : U_ok ⊆ S1_com := by
    intro u hu
    have hu1 : u ∈ S1_deg1 := (Finset.mem_sdiff.mp hu).1
    have hu_V0 : u ∈ S1_V0 := (Finset.mem_filter.mp hu1).1
    have hu_ns : u ∉ S1_V0 \ S1_com := fun h => (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_left _ h)
    by_contra hnc
    exact hu_ns (Finset.mem_sdiff.mpr ⟨hu_V0, hnc⟩)
  have hUok_nbr : ∀ u ∈ U_ok, ∀ z ∈ S1_good, H.Adj u z → z ∈ S1_com := by
    intro u hu z hz huz
    by_contra hnc
    have hbad : u ∈ BadNbrs := Finset.mem_biUnion.mpr ⟨z, Finset.mem_sdiff.mpr ⟨hz, hnc⟩,
      Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).1).1,
        huz.symm⟩⟩
    exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_right _ hbad)
  have hS1com_S1 : S1_com ⊆ S1 := by
    intro u hu
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hu).1).1).1
  have hS1com_prop : ∀ u ∈ S1_com, H.Adj v u ∧ ∀ i : Fin d2, H.Adj (b i) u := by
    intro u hu
    exact (Finset.mem_filter.mp hu).2
  have hd1_ge1 : 1 ≤ d1 := by omega
  by_cases hd1_eq1 : d1 = 1
  · have hd2_km1 : d2 = k - 1 := by omega
    let b' : Fin (k - 1) → Fin n := fun i => b (i.cast hd2_km1.symm)
    have hb'_inj : Function.Injective b' := fun i j hij =>
      Fin.ext (by
        have hcast := congrArg Fin.val (hb_inj hij)
        simpa using hcast)
    have hvb' : ∀ i, H.Adj v (b' i) := fun i => hvb (i.cast hd2_km1.symm)
    have hb'_good : ∀ i, b' i ∈ S2_good := fun i => hb_good (i.cast hd2_km1.symm)
    have hUok_ne : U_ok.Nonempty := by
      rw [← Finset.card_pos]
      have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h100 : (1 : ℝ) ≤ 100 * (k : ℝ) ^ 2 := by nlinarith
      have : (1 : ℝ) ≤ (U_ok.card : ℝ) := h100.trans hUok_big
      exact_mod_cast this
    obtain ⟨a1, ha1_ok⟩ := hUok_ne
    have ha1_deg : 1 ≤ (S1_good.filter (H.Adj a1)).card :=
      hd1_ge1.trans (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha1_ok).1).2
    obtain ⟨a1', ha1'_mem⟩ := Finset.card_pos.mp ha1_deg
    have ha1'_good : a1' ∈ S1_good := (Finset.mem_filter.mp ha1'_mem).1
    have ha1_adj : H.Adj a1 a1' := (Finset.mem_filter.mp ha1'_mem).2
    have ha1_com : a1 ∈ S1_com := hUok_sub ha1_ok
    have ha1'_com : a1' ∈ S1_com := hUok_nbr a1 ha1_ok a1' ha1'_good ha1_adj
    let Forbid : Finset (Fin n) :=
      {a1, a1'} ∪ S1_good.filter (H.Adj a1) ∪ S1_good.filter (H.Adj a1')
    have hForbid_le : Forbid.card ≤ 2 * k := by
      have ha1_S1 : a1 ∈ S1 := hS1com_S1 ha1_com
      have ha1'_S1 : a1' ∈ S1 := hS1com_S1 ha1'_com
      have h1 : (S1_good.filter (H.Adj a1)).card ≤ k - 1 := hdeg1 a1 ha1_S1
      have h2 : (S1_good.filter (H.Adj a1')).card ≤ k - 1 := hdeg1 a1' ha1'_S1
      calc
        Forbid.card ≤ ({a1, a1'} ∪ S1_good.filter (H.Adj a1)).card +
            (S1_good.filter (H.Adj a1')).card := Finset.card_union_le _ _
        _ ≤ ({a1, a1'} : Finset (Fin n)).card + (S1_good.filter (H.Adj a1)).card +
            (S1_good.filter (H.Adj a1')).card := by
            linarith [Finset.card_union_le ({a1, a1'} : Finset (Fin n)) (S1_good.filter (H.Adj a1))]
        _ ≤ 2 + (k - 1) + (k - 1) := by
            have hc2 : ({a1, a1'} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
            omega
        _ = 2 * k := by omega
    have ha2_ne : (U_ok \ Forbid).Nonempty := by
      rw [← Finset.card_pos]
      have hU_gt : 2 * k < U_ok.card := by
        have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have h100 : (2 * (k : ℝ)) < 100 * (k : ℝ) ^ 2 := by nlinarith
        have hlt : (2 * k : ℝ) < (U_ok.card : ℝ) := h100.trans_le hUok_big
        exact_mod_cast hlt
      have hsub := Finset.card_sdiff_add_card_inter U_ok Forbid
      have hinter := Finset.card_le_card (Finset.inter_subset_right : U_ok ∩ Forbid ⊆ Forbid)
      omega
    obtain ⟨a2, ha2_mem⟩ := ha2_ne
    have ha2_ok : a2 ∈ U_ok := (Finset.mem_sdiff.mp ha2_mem).1
    have ha2_nf : a2 ∉ Forbid := (Finset.mem_sdiff.mp ha2_mem).2
    have ha2_deg : 1 ≤ (S1_good.filter (H.Adj a2)).card :=
      hd1_ge1.trans (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha2_ok).1).2
    obtain ⟨a2', ha2'_mem⟩ := Finset.card_pos.mp ha2_deg
    have ha2'_good : a2' ∈ S1_good := (Finset.mem_filter.mp ha2'_mem).1
    have ha2_adj : H.Adj a2 a2' := (Finset.mem_filter.mp ha2'_mem).2
    have ha2_com : a2 ∈ S1_com := hUok_sub ha2_ok
    have ha2'_com : a2' ∈ S1_com := hUok_nbr a2 ha2_ok a2' ha2'_good ha2_adj
    have ha2_good : a2 ∈ S1_good := (Finset.mem_inter.mp (Finset.mem_filter.mp ha2_com).1).1
    have hdisj_a : a1 ≠ a1' ∧ a1 ≠ a2 ∧ a1 ≠ a2' ∧ a1' ≠ a2 ∧ a1' ≠ a2' ∧ a2 ≠ a2' := by
      have h1 : a1 ≠ a1' := ha1_adj.ne
      have h6 : a2 ≠ a2' := ha2_adj.ne
      have ha2_nset : a2 ∉ ({a1, a1'} : Finset (Fin n)) := fun h =>
        ha2_nf (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have h2 : a1 ≠ a2 := fun h => ha2_nset (by simp [h])
      have h4 : a1' ≠ a2 := fun h => ha2_nset (by simp [h])
      have hna1a2 : ¬ H.Adj a1 a2 := fun h =>
        ha2_nf (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha2_good, h⟩)))
      have hna1'a2 : ¬ H.Adj a1' a2 := fun h =>
        ha2_nf (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha2_good, h⟩))
      have h3 : a1 ≠ a2' := fun h => hna1a2 (h ▸ ha2_adj.symm)
      have h5 : a1' ≠ a2' := fun h => hna1'a2 (h ▸ ha2_adj.symm)
      exact ⟨h1, h2, h3, h4, h5, h6⟩
    have hCs_card : k - 3 ≤ (S1_com \ {a1, a1', a2, a2'}).card := by
      have hsub := Finset.card_sdiff_add_card_inter S1_com ({a1, a1', a2, a2'} : Finset (Fin n))
      have hinter := Finset.card_le_card
        (Finset.inter_subset_right : S1_com ∩ ({a1, a1', a2, a2'} : Finset (Fin n)) ⊆ {a1, a1', a2, a2'})
      have h4 : ({a1, a1', a2, a2'} : Finset (Fin n)).card ≤ 4 := by
        have c1 := Finset.card_insert_le a1 ({a1', a2, a2'} : Finset (Fin n))
        have c2 := Finset.card_insert_le a1' ({a2, a2'} : Finset (Fin n))
        have c3 : ({a2, a2'} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
        omega
      have hS1com_ge : k + 1 ≤ S1_com.card := by
        have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have h1 : (k + 1 : ℝ) ≤ (U_ok.card : ℝ) := by nlinarith only [hUok_big, hk3]
        have h2 : (U_ok.card : ℝ) ≤ (S1_com.card : ℝ) := by exact_mod_cast Finset.card_le_card hUok_sub
        exact_mod_cast h1.trans h2
      omega
    obtain ⟨Cs, hCs_sub, hCs_eq⟩ := Finset.exists_subset_card_eq hCs_card
    obtain ⟨c, hc_inj, hc_mem⟩ := exists_inj_in_finset (k - 3) Cs (by omega)
    have hc_com : ∀ j, c j ∈ S1_com := fun j => (Finset.mem_sdiff.mp (hCs_sub (hc_mem j))).1
    have hdisj_ac : ∀ j, a1 ≠ c j ∧ a1' ≠ c j ∧ a2 ≠ c j ∧ a2' ≠ c j := by
      intro j
      have hnc := (Finset.mem_sdiff.mp (hCs_sub (hc_mem j))).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnc
      exact ⟨fun h => hnc.1 h.symm, fun h => hnc.2.1 h.symm, fun h => hnc.2.2.1 h.symm, fun h => hnc.2.2.2 h.symm⟩
    have hdisj_S12 : ∀ u ∈ S1, ∀ w ∈ S2, u ≠ w := fun u hu w hw h =>
      Finset.disjoint_left.mp hdisj hu (h ▸ hw)
    have hb'_S2 : ∀ i, b' i ∈ S2 := fun i => (Finset.mem_sdiff.mp (hb'_good i)).1
    exact not_exists_star_edges_in_nbrs hk H hfree v b' hb'_inj a1 a1' a2 a2' c hc_inj
      ⟨(hS1com_prop _ ha1_com).1, (hS1com_prop _ ha1'_com).1,
        (hS1com_prop _ ha2_com).1, (hS1com_prop _ ha2'_com).1⟩
      hvb'
      (fun j => (hS1com_prop _ (hc_com j)).1)
      ⟨ha1_adj, ha2_adj⟩
      (fun i => ⟨(hS1com_prop _ ha1_com).2 (i.cast hd2_km1.symm),
        (hS1com_prop _ ha1'_com).2 (i.cast hd2_km1.symm),
        (hS1com_prop _ ha2_com).2 (i.cast hd2_km1.symm),
        (hS1com_prop _ ha2'_com).2 (i.cast hd2_km1.symm)⟩)
      (fun i j => (hS1com_prop _ (hc_com j)).2 (i.cast hd2_km1.symm))
      hdisj_a
      (fun i => ⟨(hdisj_S12 _ (hS1com_S1 ha1_com) _ (hb'_S2 i)).symm,
        (hdisj_S12 _ (hS1com_S1 ha1'_com) _ (hb'_S2 i)).symm,
        (hdisj_S12 _ (hS1com_S1 ha2_com) _ (hb'_S2 i)).symm,
        (hdisj_S12 _ (hS1com_S1 ha2'_com) _ (hb'_S2 i)).symm⟩)
      (fun i j => (hdisj_S12 _ (hS1com_S1 (hc_com j)) _ (hb'_S2 i)).symm)
      hdisj_ac
  · have hd1_ge2 : 2 ≤ d1 := by omega
    have hd2_ge2 : 2 ≤ d2 := by omega
    have hd2_le : d2 ≤ k - 1 := by omega
    have hk2d : k ≤ 2 * d2 := by omega
    have hP3_build : ∀ m : ℕ, m ≤ k - d2 →
        ∃ (px py pz : Fin m → Fin n) (Used : Finset (Fin n)),
          Used ⊆ S1_com ∧ Used.card ≤ 3 * m ∧
          (∀ i, px i ∈ Used ∧ py i ∈ Used ∧ pz i ∈ Used) ∧
          (∀ i, H.Adj (px i) (py i) ∧ H.Adj (py i) (pz i)) ∧
          (∀ i, px i ≠ py i ∧ px i ≠ pz i ∧ py i ≠ pz i) ∧
          (∀ i j, i ≠ j →
            px i ≠ px j ∧ px i ≠ py j ∧ px i ≠ pz j ∧
            py i ≠ px j ∧ py i ≠ py j ∧ py i ≠ pz j ∧
            pz i ≠ px j ∧ pz i ≠ py j ∧ pz i ≠ pz j) := by
      intro m
      induction m with
      | zero =>
        intro _
        refine ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ∅,
          Finset.empty_subset _, by simp, fun i => i.elim0, fun i => i.elim0,
          fun i => i.elim0, fun i => i.elim0⟩
      | succ m ih =>
        intro hm
        obtain ⟨px, py, pz, Used, hUsed_sub, hUsed_card, hUsed_mem, hP3_prev, hself_prev, huniq_prev⟩ :=
          ih (by omega)
        let Avoid := Used ∪ Used.biUnion (fun u => S1_good.filter (H.Adj u))
        have hAvoid_card : Avoid.card ≤ 3 * k ^ 2 := by
          have hbi : (Used.biUnion (fun u => S1_good.filter (H.Adj u))).card ≤
              ∑ u ∈ Used, (S1_good.filter (H.Adj u)).card := Finset.card_biUnion_le
          have hsum_deg : ∑ u ∈ Used, (S1_good.filter (H.Adj u)).card ≤
              ∑ _u ∈ Used, (k - 1) := by
            refine Finset.sum_le_sum (fun u hu => hdeg1 u (hS1com_S1 (hUsed_sub hu)))
          have hbi2 : (Used.biUnion (fun u => S1_good.filter (H.Adj u))).card ≤ Used.card * (k - 1) := by
            simpa [Finset.sum_const, smul_eq_mul] using hbi.trans hsum_deg
          have hm_le_k : m ≤ k := by omega
          calc
            Avoid.card ≤ Used.card + (Used.biUnion (fun u => S1_good.filter (H.Adj u))).card :=
                Finset.card_union_le _ _
            _ ≤ Used.card + Used.card * (k - 1) := by omega
            _ = Used.card * k := by
                calc Used.card + Used.card * (k - 1)
                  = Used.card * 1 + Used.card * (k - 1) := by ring
                  _ = Used.card * (1 + (k - 1)) := by ring
                  _ = Used.card * k := by rw [Nat.add_sub_of_le (by omega : 1 ≤ k)]
            _ ≤ 3 * m * k := Nat.mul_le_mul_right k hUsed_card
            _ ≤ 3 * k * k := Nat.mul_le_mul_right k (Nat.mul_le_mul_left 3 hm_le_k)
            _ = 3 * k ^ 2 := by ring
        have hy_ne : (U_ok \ Avoid).Nonempty := by
          rw [← Finset.card_pos]
          have hU_gt : 3 * k ^ 2 < U_ok.card := by
            have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            have hlt : (3 * k ^ 2 : ℝ) < (U_ok.card : ℝ) := by nlinarith
            exact_mod_cast hlt
          have hsub := Finset.card_sdiff_add_card_inter U_ok Avoid
          have hinter := Finset.card_le_card (Finset.inter_subset_right : U_ok ∩ Avoid ⊆ Avoid)
          omega
        obtain ⟨y_new, hy_mem⟩ := hy_ne
        have hy_ok : y_new ∈ U_ok := (Finset.mem_sdiff.mp hy_mem).1
        have hy_nav : y_new ∉ Avoid := (Finset.mem_sdiff.mp hy_mem).2
        have hy_com : y_new ∈ S1_com := hUok_sub hy_ok
        have hy_good : y_new ∈ S1_good := (Finset.mem_inter.mp (Finset.mem_filter.mp hy_com).1).1
        have hy_deg : 2 ≤ (S1_good.filter (H.Adj y_new)).card :=
          hd1_ge2.trans (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy_ok).1).2
        obtain ⟨f, hf_inj, hf_mem⟩ := exists_inj_in_finset 2 (S1_good.filter (H.Adj y_new)) hy_deg
        let x_new := f 0
        let z_new := f 1
        have hx_good : x_new ∈ S1_good := (Finset.mem_filter.mp (hf_mem 0)).1
        have hz_good : z_new ∈ S1_good := (Finset.mem_filter.mp (hf_mem 1)).1
        have hyx : H.Adj y_new x_new := (Finset.mem_filter.mp (hf_mem 0)).2
        have hyz : H.Adj y_new z_new := (Finset.mem_filter.mp (hf_mem 1)).2
        have hx_com : x_new ∈ S1_com := hUok_nbr y_new hy_ok x_new hx_good hyx
        have hz_com : z_new ∈ S1_com := hUok_nbr y_new hy_ok z_new hz_good hyz
        have hxz_ne : x_new ≠ z_new := fun h => by
          have : ((0 : Fin 2) : ℕ) = ((1 : Fin 2) : ℕ) := congrArg Fin.val (hf_inj h)
          omega
        have hy_nU : y_new ∉ Used := fun h => hy_nav (Finset.mem_union_left _ h)
        have hx_nU : x_new ∉ Used := fun hxU =>
          hy_nav (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x_new, hxU,
            Finset.mem_filter.mpr ⟨hy_good, hyx.symm⟩⟩))
        have hz_nU : z_new ∉ Used := fun hzU =>
          hy_nav (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z_new, hzU,
            Finset.mem_filter.mpr ⟨hy_good, hyz.symm⟩⟩))
        let extF : (Fin m → Fin n) → Fin n → Fin (m + 1) → Fin n :=
          fun g a i => if h : i.val < m then g ⟨i.val, h⟩ else a
        let px' := extF px x_new
        let py' := extF py y_new
        let pz' := extF pz z_new
        let Used' := insert x_new (insert y_new (insert z_new Used))
        refine ⟨px', py', pz', Used', ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro u hu
          simp only [Used', Finset.mem_insert] at hu
          rcases hu with rfl | rfl | rfl | huU
          · exact hx_com
          · exact hy_com
          · exact hz_com
          · exact hUsed_sub huU
        · have h1 := Finset.card_insert_le x_new (insert y_new (insert z_new Used))
          have h2 := Finset.card_insert_le y_new (insert z_new Used)
          have h3 := Finset.card_insert_le z_new Used
          dsimp only [Used']
          omega
        · intro i
          by_cases hi : i.val < m
          · have hmem := hUsed_mem ⟨i.val, hi⟩
            simp only [px', py', pz', extF, hi, ↓reduceDIte, Used', Finset.mem_insert]
            exact ⟨Or.inr (Or.inr (Or.inr hmem.1)), Or.inr (Or.inr (Or.inr hmem.2.1)),
              Or.inr (Or.inr (Or.inr hmem.2.2))⟩
          · simp only [px', py', pz', extF, hi, ↓reduceDIte]
            exact ⟨Finset.mem_insert_self _ _,
              Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))⟩
        · intro i
          by_cases hi : i.val < m
          · simpa [px', py', pz', extF, hi] using hP3_prev ⟨i.val, hi⟩
          · simpa [px', py', pz', extF, hi] using And.intro hyx.symm hyz
        · intro i
          by_cases hi : i.val < m
          · simpa [px', py', pz', extF, hi] using hself_prev ⟨i.val, hi⟩
          · simpa [px', py', pz', extF, hi] using And.intro hyx.symm.ne (And.intro hxz_ne hyz.ne)
        · intro i j hij
          by_cases hi : i.val < m <;> by_cases hj : j.val < m
          · have hne : (⟨i.val, hi⟩ : Fin m) ≠ ⟨j.val, hj⟩ := fun heq =>
              hij (Fin.ext (show i.val = j.val from congrArg (@Fin.val m) heq))
            simpa [px', py', pz', extF, hi, hj] using huniq_prev ⟨i.val, hi⟩ ⟨j.val, hj⟩ hne
          · have hmi := hUsed_mem ⟨i.val, hi⟩
            simp only [px', py', pz', extF, hi, hj, ↓reduceDIte]
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · exact fun h => hx_nU (h ▸ hmi.1)
            · exact fun h => hy_nU (h ▸ hmi.1)
            · exact fun h => hz_nU (h ▸ hmi.1)
            · exact fun h => hx_nU (h ▸ hmi.2.1)
            · exact fun h => hy_nU (h ▸ hmi.2.1)
            · exact fun h => hz_nU (h ▸ hmi.2.1)
            · exact fun h => hx_nU (h ▸ hmi.2.2)
            · exact fun h => hy_nU (h ▸ hmi.2.2)
            · exact fun h => hz_nU (h ▸ hmi.2.2)
          · have hmj := hUsed_mem ⟨j.val, hj⟩
            simp only [px', py', pz', extF, hi, hj, ↓reduceDIte]
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · exact fun h => hx_nU (h.symm ▸ hmj.1)
            · exact fun h => hx_nU (h.symm ▸ hmj.2.1)
            · exact fun h => hx_nU (h.symm ▸ hmj.2.2)
            · exact fun h => hy_nU (h.symm ▸ hmj.1)
            · exact fun h => hy_nU (h.symm ▸ hmj.2.1)
            · exact fun h => hy_nU (h.symm ▸ hmj.2.2)
            · exact fun h => hz_nU (h.symm ▸ hmj.1)
            · exact fun h => hz_nU (h.symm ▸ hmj.2.1)
            · exact fun h => hz_nU (h.symm ▸ hmj.2.2)
          · exact False.elim (hij (Fin.ext (by omega)))
    obtain ⟨px, py, pz, Used, hUsed_sub, hUsed_card, hUsed_mem, hP3, hself, huniq⟩ :=
      hP3_build (k - d2) le_rfl
    have hW_card : 2 * d2 - k ≤ (S1_com \ Used).card := by
      have hsub := Finset.card_sdiff_add_card_inter S1_com Used
      have hinter := Finset.card_le_card (Finset.inter_subset_right : S1_com ∩ Used ⊆ Used)
      have hS1com_ge : 5 * k ≤ S1_com.card := by
        have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have h1 : (5 * k : ℝ) ≤ (U_ok.card : ℝ) := by nlinarith only [hUok_big, hk3]
        have h2 : (U_ok.card : ℝ) ≤ (S1_com.card : ℝ) := by exact_mod_cast Finset.card_le_card hUok_sub
        exact_mod_cast h1.trans h2
      omega
    obtain ⟨Ws, hWs_sub, hWs_eq⟩ := Finset.exists_subset_card_eq hW_card
    obtain ⟨w, hw_inj, hw_mem⟩ := exists_inj_in_finset (2 * d2 - k) Ws (by omega)
    have hw_com : ∀ j, w j ∈ S1_com := fun j => (Finset.mem_sdiff.mp (hWs_sub (hw_mem j))).1
    have hw_nU : ∀ j, w j ∉ Used := fun j => (Finset.mem_sdiff.mp (hWs_sub (hw_mem j))).2
    have hp_com : ∀ i, px i ∈ S1_com ∧ py i ∈ S1_com ∧ pz i ∈ S1_com := fun i =>
      ⟨hUsed_sub (hUsed_mem i).1, hUsed_sub (hUsed_mem i).2.1, hUsed_sub (hUsed_mem i).2.2⟩
    have hdisj_S12 : ∀ u ∈ S1, ∀ w' ∈ S2, u ≠ w' := fun u hu w' hw' h =>
      Finset.disjoint_left.mp hdisj hu (h ▸ hw')
    have hb_S2 : ∀ i, b i ∈ S2 := fun i => (Finset.mem_sdiff.mp (hb_good i)).1
    exact not_exists_star_P3_in_nbrs hk hd2_ge2 hd2_le hk2d H hfree v b hb_inj px py pz w hvb
      (fun i => ⟨(hS1com_prop _ (hp_com i).1).1, (hS1com_prop _ (hp_com i).2.1).1,
        (hS1com_prop _ (hp_com i).2.2).1⟩)
      (fun j => (hS1com_prop _ (hw_com j)).1)
      hP3
      (fun i i' => ⟨(hS1com_prop _ (hp_com i').1).2 i, (hS1com_prop _ (hp_com i').2.1).2 i,
        (hS1com_prop _ (hp_com i').2.2).2 i⟩)
      (fun i j => (hS1com_prop _ (hw_com j)).2 i)
      huniq
      hself
      hw_inj
      (fun i j => ⟨fun h => hw_nU j (h ▸ (hUsed_mem i).1),
        fun h => hw_nU j (h ▸ (hUsed_mem i).2.1),
        fun h => hw_nU j (h ▸ (hUsed_mem i).2.2)⟩)
      (fun i i' => ⟨(hdisj_S12 _ (hS1com_S1 (hp_com i').1) _ (hb_S2 i)).symm,
        (hdisj_S12 _ (hS1com_S1 (hp_com i').2.1) _ (hb_S2 i)).symm,
        (hdisj_S12 _ (hS1com_S1 (hp_com i').2.2) _ (hb_S2 i)).symm⟩)
      (fun i j => (hdisj_S12 _ (hS1com_S1 (hw_com j)) _ (hb_S2 i)).symm)

set_option maxHeartbeats 800000 in
private lemma sec7_sIn_side_bound {k n : ℕ} (hk : 3 ≤ k) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (h : ℕ) (p : ℝ) (hp_pos : 0 < p) (hp_8k : p ^ (8 * k) = Real.sqrt (h : ℝ))
    (hp8k_big : (B7_sec7 k : ℝ) ^ k ≤ p ^ (8 * k))
    (C : Finset (Fin n)) (x : Fin n → ℝ) (hx_nn : ∀ v, 0 ≤ x v)
    (hM_ub : ∀ v ∈ C, x v ≤ 5 * p ^ (-4 * (k : ℤ)))
    (V0 : Finset (Fin n)) (hV0_lb : ∀ v ∈ V0, (0.044 : ℝ) * p ^ (-4 * (k : ℤ)) ≤ x v)
    (hCV0_card : (C \ V0).card ≤ 2 * (k - 1))
    (S S_miss : Finset (Fin n)) (hSC : S ⊆ C) (hSmS : S_miss ⊆ S)
    (hSm_sq : ∑ u ∈ S_miss, x u ^ 2 ≤ (Kbad_sec7 k : ℝ) * p ^ (-8 * (k : ℤ)))
    (hdegS : ∀ u ∈ S, ((S \ S_miss).filter (H.Adj u)).card ≤ k - 1) :
    let S_good := S \ S_miss
    let S_V0 := S_good ∩ V0
    let T : ℝ := (1 / (10 ^ 6 * (k : ℝ))) * p ^ (8 * k)
    let F_deg := (Finset.range k).filter (fun d => T ≤
      ((S_V0.filter (fun u => d ≤ (S_good.filter (H.Adj u)).card)).card : ℝ))
    let d_S : ℕ := if hne : F_deg.Nonempty then F_deg.max' hne else 0
    d_S < k ∧
    (0 < d_S → T ≤ ((S_V0.filter (fun u => d_S ≤ (S_good.filter (H.Adj u)).card)).card : ℝ)) ∧
    sIn H x S ≤ (d_S : ℝ) * (∑ u ∈ S, x u ^ 2) + 0.0002 := by
  intro S_good S_V0 T F_deg d_S
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hp8k_pos : 0 < p ^ (8 * k) := pow_pos hp_pos _
  have hd_lt : d_S < k := by
    dsimp only [d_S]
    split_ifs with hne
    · exact Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem F_deg hne)).1
    · omega
  have hd_pos : 0 < d_S → T ≤ ((S_V0.filter (fun u => d_S ≤ (S_good.filter (H.Adj u)).card)).card : ℝ) := by
    intro hpos
    by_cases hne : F_deg.Nonempty
    · have hd_eq : d_S = F_deg.max' hne := by dsimp only [d_S]; simp [hne]
      rw [hd_eq]
      exact (Finset.mem_filter.mp (Finset.max'_mem F_deg hne)).2
    · have h0 : d_S = 0 := by dsimp only [d_S]; simp [hne]
      omega
  have hd_succ_lt : ((S_V0.filter (fun u => d_S + 1 ≤ (S_good.filter (H.Adj u)).card)).card : ℝ) < T := by
    by_cases hne : F_deg.Nonempty
    · have hd_eq : d_S = F_deg.max' hne := by dsimp only [d_S]; simp [hne]
      by_cases hkm1 : d_S + 1 = k
      · have hemp : S_V0.filter (fun u => d_S + 1 ≤ (S_good.filter (H.Adj u)).card) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro u hu
          have huS : u ∈ S := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu).1).1
          have hle := hdegS u huS
          dsimp only [S_good]
          omega
        rw [hemp, Finset.card_empty, Nat.cast_zero]
        dsimp only [T]; positivity
      · have hlt_k : d_S + 1 < k := by omega
        have hnm : d_S + 1 ∉ F_deg := fun hm => by
          have := Finset.le_max' F_deg (d_S + 1) hm
          omega
        simp only [F_deg, Finset.mem_filter, Finset.mem_range, not_and, not_le] at hnm
        exact hnm hlt_k
    · have h0nm : 0 ∉ F_deg := fun h => hne ⟨0, h⟩
      simp only [F_deg, Finset.mem_filter, Finset.mem_range, not_and, not_le] at h0nm
      have hT0 : (S_V0.card : ℝ) < T := by simpa using h0nm (by omega : 0 < k)
      have hsub : (S_V0.filter (fun u => d_S + 1 ≤ (S_good.filter (H.Adj u)).card)).card ≤ S_V0.card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have hsubr : ((S_V0.filter (fun u => d_S + 1 ≤ (S_good.filter (H.Adj u)).card)).card : ℝ) ≤
          (S_V0.card : ℝ) := by exact_mod_cast hsub
      linarith
  refine ⟨hd_lt, hd_pos, ?_⟩
  have hxy_le : ∀ u ∈ C, ∀ v ∈ C, x u * x v ≤ 25 * p ^ (-8 * (k : ℤ)) := by
    intro u hu v hv
    have hp_neg_eq : p ^ (-4 * (k : ℤ)) * p ^ (-4 * (k : ℤ)) = p ^ (-8 * (k : ℤ)) := by
      rw [← zpow_add₀ (ne_of_gt hp_pos)]; congr 1; ring
    calc
      x u * x v ≤ (5 * p ^ (-4 * (k : ℤ))) * (5 * p ^ (-4 * (k : ℤ))) :=
        mul_le_mul (hM_ub u hu) (hM_ub v hv) (hx_nn v) (by positivity)
      _ = 25 * p ^ (-8 * (k : ℤ)) := by rw [← hp_neg_eq]; ring
  have hB7_lb : 10 ^ 15 * (k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1) ≤ (B7_sec7 k : ℝ) := by
    have hnat : 10 ^ 15 * k ^ 4 * (Kbad_sec7 k + 1) ≤ B7_sec7 k := by unfold B7_sec7; omega
    exact_mod_cast hnat
  have hp8k_huge : (10 ^ 15 * (k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1)) ^ 3 ≤ p ^ (8 * k) := by
    have hpow3 : (10 ^ 15 * (k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1)) ^ 3 ≤ (B7_sec7 k : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hB7_lb 3
    have hB1 : (1 : ℝ) ≤ (B7_sec7 k : ℝ) := by
      have : (1 : ℝ) ≤ 10 ^ 15 * (k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1) := by
        have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
        have hkb : (1 : ℝ) ≤ (Kbad_sec7 k : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ Kbad_sec7 k by positivity]
        nlinarith [pow_le_pow_left₀ (by norm_num) hk3 4]
      linarith
    exact hpow3.trans ((pow_le_pow_right₀ hB1 hk).trans hp8k_big)
  have hp_canc : p ^ (8 * k) * p ^ (-8 * (k : ℤ)) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (ne_of_gt hp_pos),
      show ((8 * k : ℕ) : ℤ) + -8 * (k : ℤ) = 0 by push_cast; ring, zpow_zero]
  have hp_neg_pos : 0 < p ^ (-8 * (k : ℤ)) := zpow_pos hp_pos _
  have hSmiss_V0_card : ((S_miss ∩ V0).card : ℝ) ≤ 600 * (Kbad_sec7 k : ℝ) := by
    have hlow : ((S_miss ∩ V0).card : ℝ) * ((1 / 600 : ℝ) * p ^ (-8 * (k : ℤ))) ≤
        ∑ u ∈ S_miss ∩ V0, x u ^ 2 := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum (fun u hu => ?_)
      have huV0 : u ∈ V0 := (Finset.mem_inter.mp hu).2
      have hsq : ((0.044 : ℝ) * p ^ (-4 * (k : ℤ))) ^ 2 ≤ x u ^ 2 :=
        pow_le_pow_left₀ (by positivity) (hV0_lb u huV0) 2
      have hp_neg_eq : (p ^ (-4 * (k : ℤ))) ^ 2 = p ^ (-8 * (k : ℤ)) := by
        rw [← zpow_natCast (p ^ (-4 * (k : ℤ))) 2, ← zpow_mul]; congr 1; ring
      rw [mul_pow, hp_neg_eq] at hsq
      have hnum : (1 / 600 : ℝ) * p ^ (-8 * (k : ℤ)) ≤ (0.044 : ℝ) ^ 2 * p ^ (-8 * (k : ℤ)) := by
        nlinarith [zpow_nonneg (le_of_lt hp_pos) (-8 * (k : ℤ))]
      exact hnum.trans hsq
    have hle : ∑ u ∈ S_miss ∩ V0, x u ^ 2 ≤ ∑ u ∈ S_miss, x u ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left (fun _ _ _ => sq_nonneg _)
    have hlt := (hlow.trans hle).trans hSm_sq
    have hmul := mul_le_mul_of_nonneg_right hlt (show 0 ≤ 600 * p ^ (8 * k) by positivity)
    have hlhs : ((S_miss ∩ V0).card : ℝ) * ((1 / 600 : ℝ) * p ^ (-8 * (k : ℤ))) * (600 * p ^ (8 * k)) =
        ((S_miss ∩ V0).card : ℝ) := by
      calc
        ((S_miss ∩ V0).card : ℝ) * ((1 / 600 : ℝ) * p ^ (-8 * (k : ℤ))) * (600 * p ^ (8 * k))
          = ((S_miss ∩ V0).card : ℝ) * (p ^ (8 * k) * p ^ (-8 * (k : ℤ))) := by ring
        _ = ((S_miss ∩ V0).card : ℝ) := by rw [hp_canc, mul_one]
    have hrhs : (Kbad_sec7 k : ℝ) * p ^ (-8 * (k : ℤ)) * (600 * p ^ (8 * k)) =
        600 * (Kbad_sec7 k : ℝ) := by
      calc
        (Kbad_sec7 k : ℝ) * p ^ (-8 * (k : ℤ)) * (600 * p ^ (8 * k))
          = 600 * (Kbad_sec7 k : ℝ) * (p ^ (8 * k) * p ^ (-8 * (k : ℤ))) := by ring
        _ = 600 * (Kbad_sec7 k : ℝ) := by rw [hp_canc, mul_one]
    linarith
  have hSmiss_card : (S_miss.card : ℝ) ≤ 600 * (Kbad_sec7 k : ℝ) + 2 * (k : ℝ) := by
    have hsub : S_miss ⊆ (S_miss ∩ V0) ∪ (C \ V0) := by
      intro u hu
      by_cases huV0 : u ∈ V0
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu, huV0⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hSC (hSmS hu), huV0⟩)
    have hnat : S_miss.card ≤ (S_miss ∩ V0).card + (C \ V0).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hreal : (S_miss.card : ℝ) ≤ ((S_miss ∩ V0).card : ℝ) + ((C \ V0).card : ℝ) := by
      exact_mod_cast hnat
    have hCV0_r : ((C \ V0).card : ℝ) ≤ 2 * (k : ℝ) := by
      exact_mod_cast (hCV0_card.trans (by omega : 2 * (k - 1) ≤ 2 * k))
    linarith
  have hsIn_split_miss : sIn H x S ≤ sIn H x S_good +
      (2 * (S_miss.card : ℝ) * (k : ℝ) + (S_miss.card : ℝ) ^ 2) * (25 * p ^ (-8 * (k : ℤ))) := by
    have hsplit_u : ∀ f : Fin n → ℝ, ∑ u ∈ S, f u = ∑ u ∈ S_good, f u + ∑ u ∈ S_miss, f u := by
      intro f
      simpa [S_good, add_comm] using (Finset.sum_sdiff hSmS (f := f)).symm
    have h1 : sIn H x S = sIn H x S_good +
        ∑ u ∈ S_good, (∑ v ∈ S_miss, if H.Adj u v then x u * x v else 0) +
        ∑ u ∈ S_miss, (∑ v ∈ S_good, if H.Adj u v then x u * x v else 0) +
        ∑ u ∈ S_miss, (∑ v ∈ S_miss, if H.Adj u v then x u * x v else 0) := by
      unfold sIn
      rw [hsplit_u]
      simp_rw [hsplit_u]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      ring
    have hswap : ∑ u ∈ S_good, (∑ v ∈ S_miss, if H.Adj u v then x u * x v else 0) =
        ∑ v ∈ S_miss, ∑ u ∈ S_good, if H.Adj v u then x v * x u else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun u _ => ?_))
      by_cases hadj : H.Adj u v
      · simp [hadj, hadj.symm, mul_comm]
      · simp [hadj, show ¬ H.Adj v u from fun h => hadj h.symm]
    have hcross : ∑ u ∈ S_miss, (∑ v ∈ S_good, if H.Adj u v then x u * x v else 0) ≤
        (S_miss.card : ℝ) * (k : ℝ) * (25 * p ^ (-8 * (k : ℤ))) := by
      calc
        ∑ u ∈ S_miss, (∑ v ∈ S_good, if H.Adj u v then x u * x v else 0)
          = ∑ u ∈ S_miss, ∑ v ∈ S_good.filter (H.Adj u), x u * x v := by
            refine Finset.sum_congr rfl (fun u _ => by rw [Finset.sum_filter])
        _ ≤ ∑ u ∈ S_miss, ∑ _v ∈ S_good.filter (H.Adj u), (25 * p ^ (-8 * (k : ℤ))) := by
            refine Finset.sum_le_sum (fun u hu => Finset.sum_le_sum (fun v hv =>
              hxy_le u (hSC (hSmS hu)) v (hSC (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1)))
        _ = ∑ u ∈ S_miss, ((S_good.filter (H.Adj u)).card : ℝ) * (25 * p ^ (-8 * (k : ℤ))) := by
            refine Finset.sum_congr rfl (fun u _ => by rw [Finset.sum_const, nsmul_eq_mul])
        _ ≤ ∑ _u ∈ S_miss, (k : ℝ) * (25 * p ^ (-8 * (k : ℤ))) := by
            refine Finset.sum_le_sum (fun u hu => ?_)
            have hd : ((S_good.filter (H.Adj u)).card : ℝ) ≤ (k : ℝ) := by
              exact_mod_cast (hdegS u (hSmS hu)).trans (Nat.sub_le k 1)
            exact mul_le_mul_of_nonneg_right hd (by positivity)
        _ = (S_miss.card : ℝ) * (k : ℝ) * (25 * p ^ (-8 * (k : ℤ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hmm : ∑ u ∈ S_miss, (∑ v ∈ S_miss, if H.Adj u v then x u * x v else 0) ≤
        (S_miss.card : ℝ) ^ 2 * (25 * p ^ (-8 * (k : ℤ))) := by
      calc
        ∑ u ∈ S_miss, (∑ v ∈ S_miss, if H.Adj u v then x u * x v else 0)
          ≤ ∑ u ∈ S_miss, ∑ v ∈ S_miss, (25 * p ^ (-8 * (k : ℤ))) := by
            refine Finset.sum_le_sum (fun u hu => Finset.sum_le_sum (fun v hv => ?_))
            split_ifs
            · exact hxy_le u (hSC (hSmS hu)) v (hSC (hSmS hv))
            · positivity
        _ = (S_miss.card : ℝ) ^ 2 * (25 * p ^ (-8 * (k : ℤ))) := by
            simp only [Finset.sum_const, nsmul_eq_mul]; ring
    linarith
  have hmiss_err : (2 * (S_miss.card : ℝ) * (k : ℝ) + (S_miss.card : ℝ) ^ 2) *
      (25 * p ^ (-8 * (k : ℤ))) ≤ 0.0001 := by
    have hkb_pos : (1 : ℝ) ≤ (Kbad_sec7 k : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ Kbad_sec7 k by positivity]
    have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hsm_nn : (0 : ℝ) ≤ S_miss.card := Nat.cast_nonneg _
    have hbound1 : (S_miss.card : ℝ) ≤ 602 * (k : ℝ) * ((Kbad_sec7 k : ℝ) + 1) := by nlinarith
    have hbound2 : 2 * (S_miss.card : ℝ) * (k : ℝ) + (S_miss.card : ℝ) ^ 2 ≤
        4 * 10 ^ 5 * (k : ℝ) ^ 2 * ((Kbad_sec7 k : ℝ) + 1) ^ 2 := by
      have hs1 : (S_miss.card : ℝ) ^ 2 ≤ (602 * (k : ℝ) * ((Kbad_sec7 k : ℝ) + 1)) ^ 2 :=
        pow_le_pow_left₀ hsm_nn hbound1 2
      nlinarith
    have hbound3 : (2 * (S_miss.card : ℝ) * (k : ℝ) + (S_miss.card : ℝ) ^ 2) * 25 ≤
        10 ^ 7 * (k : ℝ) ^ 2 * ((Kbad_sec7 k : ℝ) + 1) ^ 2 := by linarith
    have hbound4 : 10 ^ 7 * (k : ℝ) ^ 2 * ((Kbad_sec7 k : ℝ) + 1) ^ 2 ≤
        0.0001 * p ^ (8 * k) := by
      let X : ℝ := (k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1)
      have hX_ge81 : 81 ≤ X := by
        have hk4 : (81 : ℝ) ≤ (k : ℝ) ^ 4 := by
          have := pow_le_pow_left₀ (by norm_num) hk3 4
          linarith
        dsimp only [X]
        nlinarith
      have hX_nn : 0 ≤ X := by linarith
      have hk2_le : (k : ℝ) ^ 2 * ((Kbad_sec7 k : ℝ) + 1) ^ 2 ≤ X ^ 2 := by
        have hk2_4 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by omega : 2 ≤ 4)
        have hm := mul_le_mul hk2_4 (le_rfl : ((Kbad_sec7 k : ℝ) + 1) ^ 2 ≤ _) (by positivity) (by positivity)
        calc
          (k : ℝ) ^ 2 * ((Kbad_sec7 k : ℝ) + 1) ^ 2 ≤ (k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1) ^ 2 := hm
          _ ≤ (k : ℝ) ^ 4 * ((k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1) ^ 2) := by
              have hk4 : (81 : ℝ) ≤ (k : ℝ) ^ 4 := by
                have := pow_le_pow_left₀ (by norm_num) hk3 4
                linarith
              have h1 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := by linarith only [hk4]
              have hmul := mul_le_mul_of_nonneg_right h1
                (by positivity : 0 ≤ (k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1) ^ 2)
              linarith only [hmul]
          _ = X ^ 2 := by dsimp only [X]; ring
      have hpow3_lb : (10 ^ 45 * 81 : ℝ) * X ^ 2 ≤ (10 ^ 15 * X) ^ 3 := by
        have h1 : 81 * X ^ 2 ≤ X ^ 3 := by
          have := mul_le_mul_of_nonneg_right hX_ge81 (sq_nonneg X)
          linarith
        calc
          (10 ^ 45 * 81 : ℝ) * X ^ 2 = 10 ^ 45 * (81 * X ^ 2) := by ring
          _ ≤ 10 ^ 45 * X ^ 3 := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (10 ^ 15 * X) ^ 3 := by ring
      have h10 : 10 ^ 7 * X ^ 2 ≤ 0.0001 * ((10 ^ 45 * 81 : ℝ) * X ^ 2) := by
        have : (0 : ℝ) ≤ X ^ 2 := sq_nonneg X
        nlinarith
      have hX_eq : (10 ^ 15 * (k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1)) ^ 3 = (10 ^ 15 * X) ^ 3 := by
        dsimp only [X]; ring
      calc
        10 ^ 7 * (k : ℝ) ^ 2 * ((Kbad_sec7 k : ℝ) + 1) ^ 2 ≤ 10 ^ 7 * X ^ 2 := by
          rw [mul_assoc (10 ^ 7 : ℝ)]
          exact mul_le_mul_of_nonneg_left hk2_le (by positivity)
        _ ≤ 0.0001 * ((10 ^ 45 * 81 : ℝ) * X ^ 2) := h10
        _ ≤ 0.0001 * (10 ^ 15 * X) ^ 3 := mul_le_mul_of_nonneg_left hpow3_lb (by norm_num)
        _ ≤ 0.0001 * p ^ (8 * k) := by
            rw [← hX_eq]
            exact mul_le_mul_of_nonneg_left hp8k_huge (by norm_num)
    calc
      (2 * (S_miss.card : ℝ) * (k : ℝ) + (S_miss.card : ℝ) ^ 2) * (25 * p ^ (-8 * (k : ℤ)))
        = ((2 * (S_miss.card : ℝ) * (k : ℝ) + (S_miss.card : ℝ) ^ 2) * 25) * p ^ (-8 * (k : ℤ)) := by
          ring
      _ ≤ (0.0001 * p ^ (8 * k)) * p ^ (-8 * (k : ℤ)) :=
          mul_le_mul_of_nonneg_right (hbound3.trans hbound4) (le_of_lt hp_neg_pos)
      _ = 0.0001 := by rw [mul_assoc, hp_canc, mul_one]
  let H_hi := S_good.filter (fun u => u ∉ V0 ∨ d_S + 1 ≤ (S_good.filter (H.Adj u)).card)
  let S_lo := S_good \ H_hi
  have hHhi_sub : H_hi ⊆ S_good := Finset.filter_subset _ _
  have hsIn_good_split : sIn H x S_good ≤
      sIn H x S_lo + 2 * (H_hi.card : ℝ) * (k : ℝ) * (25 * p ^ (-8 * (k : ℤ))) := by
    have hsplit_u : ∀ f : Fin n → ℝ, ∑ u ∈ S_good, f u = ∑ u ∈ S_lo, f u + ∑ u ∈ H_hi, f u := by
      intro f
      simpa [S_lo, add_comm] using (Finset.sum_sdiff hHhi_sub (f := f)).symm
    have h1 : sIn H x S_good = sIn H x S_lo +
        ∑ u ∈ S_lo, (∑ v ∈ H_hi, if H.Adj u v then x u * x v else 0) +
        ∑ u ∈ H_hi, (∑ v ∈ S_good, if H.Adj u v then x u * x v else 0) := by
      unfold sIn
      conv_lhs => rw [hsplit_u]
      simp_rw [hsplit_u]
      rw [Finset.sum_add_distrib]
    have hswap : ∑ u ∈ S_lo, (∑ v ∈ H_hi, if H.Adj u v then x u * x v else 0) =
        ∑ v ∈ H_hi, ∑ u ∈ S_lo, if H.Adj v u then x v * x u else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun u _ => ?_))
      by_cases hadj : H.Adj u v
      · simp [hadj, hadj.symm, mul_comm]
      · simp [hadj, show ¬ H.Adj v u from fun h => hadj h.symm]
    have hle_lo_hi : ∑ v ∈ H_hi, (∑ u ∈ S_lo, if H.Adj v u then x v * x u else 0) ≤
        ∑ v ∈ H_hi, ∑ u ∈ S_good, if H.Adj v u then x v * x u else 0 :=
      Finset.sum_le_sum (fun v _ => Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun u _ _ => by split_ifs <;> [exact mul_nonneg (hx_nn v) (hx_nn u); exact le_rfl]))
    have hhi_ub : ∑ u ∈ H_hi, (∑ v ∈ S_good, if H.Adj u v then x u * x v else 0) ≤
        (H_hi.card : ℝ) * (k : ℝ) * (25 * p ^ (-8 * (k : ℤ))) := by
      calc
        ∑ u ∈ H_hi, (∑ v ∈ S_good, if H.Adj u v then x u * x v else 0)
          = ∑ u ∈ H_hi, ∑ v ∈ S_good.filter (H.Adj u), x u * x v := by
            refine Finset.sum_congr rfl (fun u _ => by rw [Finset.sum_filter])
        _ ≤ ∑ u ∈ H_hi, ∑ _v ∈ S_good.filter (H.Adj u), (25 * p ^ (-8 * (k : ℤ))) := by
            refine Finset.sum_le_sum (fun u hu => Finset.sum_le_sum (fun v hv =>
              hxy_le u (hSC (Finset.mem_sdiff.mp (hHhi_sub hu)).1) v
                (hSC (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1)))
        _ = ∑ u ∈ H_hi, ((S_good.filter (H.Adj u)).card : ℝ) * (25 * p ^ (-8 * (k : ℤ))) := by
            refine Finset.sum_congr rfl (fun u _ => by rw [Finset.sum_const, nsmul_eq_mul])
        _ ≤ ∑ _u ∈ H_hi, (k : ℝ) * (25 * p ^ (-8 * (k : ℤ))) := by
            refine Finset.sum_le_sum (fun u hu => ?_)
            have huS : u ∈ S := (Finset.mem_sdiff.mp (hHhi_sub hu)).1
            have hd : ((S_good.filter (H.Adj u)).card : ℝ) ≤ (k : ℝ) := by
              exact_mod_cast (hdegS u huS).trans (Nat.sub_le k 1)
            exact mul_le_mul_of_nonneg_right hd (by positivity)
        _ = (H_hi.card : ℝ) * (k : ℝ) * (25 * p ^ (-8 * (k : ℤ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    linarith
  have hsIn_lo_ub : sIn H x S_lo ≤ (d_S : ℝ) * ∑ u ∈ S, x u ^ 2 := by
    have h2 : 2 * sIn H x S_lo ≤ ∑ u ∈ S_lo, ∑ v ∈ S_lo,
        if H.Adj u v then x u ^ 2 + x v ^ 2 else 0 := by
      unfold sIn
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun u _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun v _ => ?_)
      split_ifs
      · nlinarith [sq_nonneg (x u - x v)]
      · norm_num
    have hsum_sym : ∑ u ∈ S_lo, (∑ v ∈ S_lo, if H.Adj u v then x u ^ 2 + x v ^ 2 else 0) =
        2 * ∑ u ∈ S_lo, ((S_lo.filter (H.Adj u)).card : ℝ) * x u ^ 2 := by
      have hsplit : ∑ u ∈ S_lo, (∑ v ∈ S_lo, if H.Adj u v then x u ^ 2 + x v ^ 2 else 0) =
          (∑ u ∈ S_lo, ∑ v ∈ S_lo, if H.Adj u v then x u ^ 2 else 0) +
          (∑ u ∈ S_lo, ∑ v ∈ S_lo, if H.Adj u v then x v ^ 2 else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        split_ifs <;> ring
      have hfst : ∑ u ∈ S_lo, (∑ v ∈ S_lo, if H.Adj u v then x u ^ 2 else 0) =
          ∑ u ∈ S_lo, ((S_lo.filter (H.Adj u)).card : ℝ) * x u ^ 2 := by
        refine Finset.sum_congr rfl (fun u _ => ?_)
        have hs : (∑ v ∈ S_lo, if H.Adj u v then x u ^ 2 else 0) = ∑ _v ∈ S_lo.filter (H.Adj u), x u ^ 2 := by
          rw [Finset.sum_filter]
        rw [hs, Finset.sum_const, nsmul_eq_mul]
      have hsnd : ∑ u ∈ S_lo, (∑ v ∈ S_lo, if H.Adj u v then x v ^ 2 else 0) =
          ∑ v ∈ S_lo, ((S_lo.filter (H.Adj v)).card : ℝ) * x v ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        have hs : (∑ u ∈ S_lo, if H.Adj u v then x v ^ 2 else 0) = ∑ _u ∈ S_lo.filter (H.Adj v), x v ^ 2 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl (fun u _ => ?_)
          by_cases h : H.Adj u v
          · simp [h, h.symm]
          · simp [h, show ¬ H.Adj v u from fun hv => h hv.symm]
        rw [hs, Finset.sum_const, nsmul_eq_mul]
      rw [hsplit, hfst, hsnd, two_mul]
    have hdeg_lo : ∀ u ∈ S_lo, (S_lo.filter (H.Adj u)).card ≤ d_S := by
      intro u hu
      have hug : u ∈ S_good := (Finset.mem_sdiff.mp hu).1
      have hnhi : u ∉ H_hi := (Finset.mem_sdiff.mp hu).2
      simp only [H_hi, Finset.mem_filter, not_and, not_or, not_le] at hnhi
      have hlt := (hnhi hug).2
      exact (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans
        (by omega)
    have hsum_bound : ∑ u ∈ S_lo, ((S_lo.filter (H.Adj u)).card : ℝ) * x u ^ 2 ≤
        (d_S : ℝ) * ∑ u ∈ S, x u ^ 2 := by
      calc
        ∑ u ∈ S_lo, ((S_lo.filter (H.Adj u)).card : ℝ) * x u ^ 2
          ≤ ∑ u ∈ S_lo, (d_S : ℝ) * x u ^ 2 := by
            refine Finset.sum_le_sum (fun u hu => ?_)
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg_lo u hu) (sq_nonneg _)
        _ = (d_S : ℝ) * ∑ u ∈ S_lo, x u ^ 2 := by rw [Finset.mul_sum]
        _ ≤ (d_S : ℝ) * ∑ u ∈ S, x u ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.sdiff_subset.trans Finset.sdiff_subset) (fun _ _ _ => sq_nonneg _)
    linarith
  have hHhi_err : 2 * (H_hi.card : ℝ) * (k : ℝ) * (25 * p ^ (-8 * (k : ℤ))) ≤ 0.0001 := by
    have hsub : H_hi ⊆ (C \ V0) ∪ S_V0.filter (fun u => d_S + 1 ≤ (S_good.filter (H.Adj u)).card) := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨hug, hcond⟩
      rcases hcond with hnV0 | hd
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hSC (Finset.mem_sdiff.mp hug).1, hnV0⟩)
      · by_cases huV0 : u ∈ V0
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hug, huV0⟩, hd⟩)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hSC (Finset.mem_sdiff.mp hug).1, huV0⟩)
    have hcard_r : (H_hi.card : ℝ) ≤ 2 * (k : ℝ) + T := by
      have h1 : (H_hi.card : ℝ) ≤ ((C \ V0).card : ℝ) +
          ((S_V0.filter (fun u => d_S + 1 ≤ (S_good.filter (H.Adj u)).card)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hCV0_r : ((C \ V0).card : ℝ) ≤ 2 * (k : ℝ) := by
        exact_mod_cast (hCV0_card.trans (by omega : 2 * (k - 1) ≤ 2 * k))
      linarith
    have hk2_err : 100 * (k : ℝ) ^ 2 * p ^ (-8 * (k : ℤ)) ≤ 0.00005 := by
      have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hkb : (1 : ℝ) ≤ (Kbad_sec7 k : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ Kbad_sec7 k by positivity]
      have h1 : 100 * (k : ℝ) ^ 2 ≤ 0.00005 * p ^ (8 * k) := by
        have hk4 : (81 : ℝ) ≤ (k : ℝ) ^ 4 := by
          have := pow_le_pow_left₀ (by norm_num) hk3 4
          linarith only [this]
        have hk24 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by omega : 2 ≤ 4)
        have hk2_le : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1) := by
          calc
            (k : ℝ) ^ 2 = (k : ℝ) ^ 2 * 1 := (mul_one _).symm
            _ ≤ (k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1) := mul_le_mul hk24 hkb (by norm_num) (by positivity)
        have h1' : 100 * (k : ℝ) ^ 2 ≤ 0.00005 * (10 ^ 15 * (k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1)) := by
          have h_eq : 0.00005 * (10 ^ 15 * (k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1)) =
              5 * 10 ^ 10 * ((k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1)) := by ring
          linarith only [hk2_le, h_eq, sq_nonneg (k : ℝ)]
        have hge1 : 1 ≤ 10 ^ 15 * (k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1) := by nlinarith only [hk4, hkb]
        have hpow3 := le_self_pow₀ hge1 (by omega : 3 ≠ 0)
        calc
          100 * (k : ℝ) ^ 2 ≤ 0.00005 * (10 ^ 15 * (k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1)) := h1'
          _ ≤ 0.00005 * (10 ^ 15 * (k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1)) ^ 3 :=
              mul_le_mul_of_nonneg_left hpow3 (by norm_num)
          _ ≤ 0.00005 * p ^ (8 * k) := mul_le_mul_of_nonneg_left hp8k_huge (by norm_num)
      calc
        100 * (k : ℝ) ^ 2 * p ^ (-8 * (k : ℤ))
          ≤ (0.00005 * p ^ (8 * k)) * p ^ (-8 * (k : ℤ)) :=
            mul_le_mul_of_nonneg_right h1 (le_of_lt hp_neg_pos)
        _ = 0.00005 := by rw [mul_assoc, hp_canc, mul_one]
    have hk_nz : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
    calc
      2 * (H_hi.card : ℝ) * (k : ℝ) * (25 * p ^ (-8 * (k : ℤ)))
        ≤ 2 * (2 * (k : ℝ) + T) * (k : ℝ) * (25 * p ^ (-8 * (k : ℤ))) := by
          gcongr
      _ = 100 * (k : ℝ) ^ 2 * p ^ (-8 * (k : ℤ)) +
            50 * (k : ℝ) * (1 / (10 ^ 6 * (k : ℝ)) * p ^ (8 * k)) * p ^ (-8 * (k : ℤ)) := by
          dsimp only [T]; ring
      _ = 100 * (k : ℝ) ^ 2 * p ^ (-8 * (k : ℤ)) +
            (50 / 10 ^ 6 : ℝ) * (p ^ (8 * k) * p ^ (-8 * (k : ℤ))) := by
          field_simp
      _ = 100 * (k : ℝ) ^ 2 * p ^ (-8 * (k : ℤ)) + (50 / 10 ^ 6 : ℝ) := by rw [hp_canc, mul_one]
      _ ≤ 0.00005 + (50 / 10 ^ 6 : ℝ) := by linarith
      _ ≤ 0.0001 := by norm_num
  linarith

set_option maxHeartbeats 1200000 in
open Classical in
lemma section7_large_A_contra {k n : ℕ} (hk : 3 ≤ k) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hfree : IsWheelFree k H)
    (hM7 : (M_sec7 k : ℝ) ≤ (H.edgeSet.ncard : ℝ))
    (hsqrt_lt : Real.sqrt (H.edgeSet.ncard : ℝ) < OMA.S_arxiv_2609_13666.spectralRadius H)
    (hquad : (H.edgeSet.ncard : ℝ) - (k : ℝ) ^ 2 <
      OMA.S_arxiv_2609_13666.spectralRadius H ^ 2 -
        (k - 1 : ℝ) * OMA.S_arxiv_2609_13666.spectralRadius H)
    (C : Finset (Fin n)) (x : Fin n → ℝ)
    (hx_nn : ∀ v, 0 ≤ x v) (hx_pos : ∀ v, 0 < x v ↔ v ∈ C)
    (hx_norm : ∑ v : Fin n, x v ^ 2 = 1)
    (hx_eig : (H.adjMatrix ℝ).mulVec x = OMA.S_arxiv_2609_13666.spectralRadius H • x)
    (hclosed : ∀ u ∈ C, ∀ v, H.Adj u v → v ∈ C)
    (u0 : Fin n) (hu0 : u0 ∈ C) (hmax : ∀ v ∈ C, x v ≤ x u0)
    (hlight : (H.edgeFinset.filter (fun e => Sym2.lift ⟨fun u v => 2 * x u * x v ≤
      0.45 / Real.sqrt (H.edgeSet.ncard : ℝ), fun _ _ => by dsimp; ring_nf⟩ e)).card ≤ k - 1) :
    ((C.filter (H.Adj u0)).filter (fun v => (1 / 4 : ℝ) < x v / x u0)).card ≤ C0_sec6 k := by
  by_contra hA_gt
  push Not at hA_gt
  classical
  let h := H.edgeSet.ncard
  let p : ℝ := (h : ℝ) ^ (1 / (16 * (k : ℝ)))
  let rho := OMA.S_arxiv_2609_13666.spectralRadius H
  have hh1 : 1 ≤ h := by
    have h1 : 1 ≤ M_sec7 k := Nat.one_le_pow (2 * k) _ (by unfold B7_sec7; positivity)
    have h1r : (1 : ℝ) ≤ (M_sec7 k : ℝ) := by exact_mod_cast h1
    have hr : (1 : ℝ) ≤ (h : ℝ) := h1r.trans hM7
    exact_mod_cast hr
  obtain ⟨hp_pos, hp_ge1, hp_16k, hp_8k, _⟩ := sec7_p_props hk hh1
  obtain ⟨hp8_B7, hp8k_B7⟩ := sec7_p_lower hk hM7
  have hsqrt_pos : 0 < Real.sqrt (h : ℝ) := by rw [← hp_8k]; exact pow_pos hp_pos _
  have hB7_lb : 10 ^ 15 * (k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1) + 2 * (Kstar_sec7 k : ℝ) ≤
      (B7_sec7 k : ℝ) := by
    have hnat : 10 ^ 15 * k ^ 4 * (Kbad_sec7 k + 1) + 2 * Kstar_sec7 k ≤ B7_sec7 k := by
      unfold B7_sec7; omega
    exact_mod_cast hnat
  have hp8_Kstar : 2 * (Kstar_sec7 k : ℝ) ≤ p ^ 8 := by
    have : 2 * (Kstar_sec7 k : ℝ) ≤ (B7_sec7 k : ℝ) := by
      have : (0 : ℝ) ≤ 10 ^ 15 * (k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1) := by positivity
      linarith
    exact this.trans hp8_B7
  have hp8k_huge : (10 ^ 15 * (k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1)) ^ 3 ≤ p ^ (8 * k) := by
    have h1 : (1 : ℝ) ≤ (B7_sec7 k : ℝ) := by
      have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
      have hkb : (1 : ℝ) ≤ (Kbad_sec7 k : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ Kbad_sec7 k by positivity]
      have : (1 : ℝ) ≤ 10 ^ 15 * (k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1) := by
        nlinarith [pow_le_pow_left₀ (by norm_num) hk3 4]
      linarith
    have hpow3 : (10 ^ 15 * (k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1)) ^ 3 ≤ (B7_sec7 k : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith [show (0 : ℝ) ≤ 2 * (Kstar_sec7 k : ℝ) by positivity]) 3
    exact hpow3.trans ((pow_le_pow_right₀ h1 hk).trans hp8k_B7)
  have hp8k_big : (10 ^ 9 * (k : ℝ)) ≤ p ^ (8 * k) := by
    have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
    have hkb : (1 : ℝ) ≤ (Kbad_sec7 k : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ Kbad_sec7 k by positivity]
    have hk_le4 : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ (by linarith) (by omega : 4 ≠ 0)
    have h1' : (k : ℝ) ≤ (k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1) := by
      calc
        (k : ℝ) = (k : ℝ) * 1 := (mul_one _).symm
        _ ≤ (k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1) :=
          mul_le_mul hk_le4 hkb (by norm_num) (by positivity)
    have hpow1 : 10 ^ 9 * (k : ℝ) ≤ 10 ^ 15 * (k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1) := by nlinarith
    have hge1 : 1 ≤ 10 ^ 15 * (k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1) := by
      have : 1 ≤ (k : ℝ) := by linarith
      nlinarith [hk_le4]
    have hpow3 : 10 ^ 15 * (k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1) ≤
        (10 ^ 15 * (k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1)) ^ 3 := le_self_pow₀ hge1 (by omega : 3 ≠ 0)
    exact (hpow1.trans hpow3).trans hp8k_huge
  have hrho_ub : rho ≤ 2 * p ^ (8 * k) := by
    have hle := spectralRadius_le_sqrt_two_edges H
    have hs2 : Real.sqrt (2 * (h : ℝ)) = Real.sqrt 2 * Real.sqrt (h : ℝ) :=
      Real.sqrt_mul (by norm_num) _
    have hs2_lt : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hmul := mul_le_mul_of_nonneg_right hs2_lt (Real.sqrt_nonneg (h : ℝ))
    rw [← hs2, ← hp_8k] at hmul
    exact hle.trans hmul
  have hrho_lb : Real.sqrt (h : ℝ) + (k - 1 : ℝ) / 2 - (k : ℝ) ^ 2 / Real.sqrt (h : ℝ) < rho := by
    let s := Real.sqrt (h : ℝ)
    let r := s + (k - 1 : ℝ) / 2 - (k : ℝ) ^ 2 / s
    have hs_pos : 0 < s := hsqrt_pos
    have hs_big : (k : ℝ) ^ 2 ≤ s := by
      have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
      have hkb : (1 : ℝ) ≤ (Kbad_sec7 k : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ Kbad_sec7 k by positivity]
      have hk2_4 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by omega : 2 ≤ 4)
      have h1 : (k : ℝ) ^ 2 ≤ 10 ^ 15 * (k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1) := by
        have h1' : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1) := by
          calc
            (k : ℝ) ^ 2 = (k : ℝ) ^ 2 * 1 := (mul_one _).symm
            _ ≤ (k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1) :=
              mul_le_mul hk2_4 hkb (by norm_num) (by positivity)
        nlinarith
      have hge1 : 1 ≤ 10 ^ 15 * (k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1) := by nlinarith [show (1 : ℝ) ≤ (k : ℝ) ^ 2 by nlinarith]
      have hpow3 : 10 ^ 15 * (k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1) ≤
          (10 ^ 15 * (k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1)) ^ 3 := le_self_pow₀ hge1 (by omega : 3 ≠ 0)
      dsimp only [s]
      rw [← hp_8k]
      exact (h1.trans hpow3).trans hp8k_huge
    have hdel_le1 : (k : ℝ) ^ 2 / s ≤ 1 := (div_le_one hs_pos).mpr hs_big
    have hr_quad : r ^ 2 - (k - 1 : ℝ) * r ≤ (h : ℝ) - (k : ℝ) ^ 2 := by
      have hs2 : s ^ 2 = (h : ℝ) := Real.sq_sqrt (Nat.cast_nonneg h)
      have hprod : s * ((k : ℝ) ^ 2 / s) = (k : ℝ) ^ 2 := mul_div_cancel₀ _ (ne_of_gt hs_pos)
      have hdel_sq : ((k : ℝ) ^ 2 / s) ^ 2 ≤ 1 := by
        have h0 : 0 ≤ (k : ℝ) ^ 2 / s := by positivity
        nlinarith
      have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
      have hk2_ge9 : (9 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      have hid : r ^ 2 - (k - 1 : ℝ) * r =
          s ^ 2 - 2 * (s * ((k : ℝ) ^ 2 / s)) + ((k : ℝ) ^ 2 / s) ^ 2 - (k - 1 : ℝ) ^ 2 / 4 := by
        dsimp only [r]
        ring
      rw [hid, hs2, hprod]
      nlinarith [sq_nonneg (k - 1 : ℝ)]
    have hdiff_pos : 0 < (rho - r) * (rho + r - (k - 1 : ℝ)) := by
      have : (rho - r) * (rho + r - (k - 1 : ℝ)) =
          (rho ^ 2 - (k - 1 : ℝ) * rho) - (r ^ 2 - (k - 1 : ℝ) * r) := by ring
      rw [this]
      linarith
    have hsum_pos : 0 < rho + r - (k - 1 : ℝ) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      have hs_ge_k : (k : ℝ) ≤ s := by nlinarith only [hk1, hs_big]
      have hs_lt_rho : s < rho := hsqrt_lt
      dsimp only [r]
      linarith only [hk1, hs_ge_k, hs_lt_rho, hdel_le1]
    have hsub_pos : 0 < rho - r := by
      by_contra hle
      push Not at hle
      have hnonpos : (rho - r) * (rho + r - (k - 1 : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hsum_pos)
      linarith only [hdiff_pos, hnonpos]
    change r < rho
    linarith only [hsub_pos]
  obtain ⟨hx_max_ub, _, hCV0_card, hC_card, heUW⟩ := sec7_stage1 hk H hfree hM7 hsqrt_lt hquad C x
    hx_nn hx_pos hx_norm hx_eig hclosed u0 hu0 hmax hA_gt hlight
  have hM_ub : ∀ v ∈ C, x v ≤ 5 * p ^ (-4 * (k : ℤ)) := fun v hv => (hmax v hv).trans hx_max_ub
  obtain ⟨A_mc, B_mc, hU_mc, hdisj_mc, hsIn_init, hmax_A, hmax_B⟩ := sec7_maxcut hk H C x rho p
    hx_nn hx_pos hx_norm hx_eig hclosed u0 hu0 hx_max_ub hmax hp_pos heUW
  have hcut_eq : sIn H x A_mc + sIn H x B_mc + cutWt H C x A_mc = rho := by
    have h := sIn_cut_total H C x rho hx_nn hx_pos hx_norm hx_eig A_mc
      (by rw [← hU_mc]; exact Finset.subset_union_left)
    have hCB : C \ A_mc = B_mc := by
      rw [← hU_mc]
      exact Finset.union_sdiff_cancel_left hdisj_mc
    rwa [hCB] at h
  have hsIn_Kstar : sIn H x A_mc + sIn H x B_mc ≤ (Kstar_sec7 k : ℝ) :=
    sec7_bootstrap_iter hk H hfree h p rho hp_pos hp_ge1 hp_16k hp_8k rfl hp8k_big hp8_Kstar
      (by rwa [hp_8k]) hrho_ub C x hx_nn hx_norm hM_ub hC_card hlight A_mc B_mc hU_mc hdisj_mc
      hmax_A hmax_B hsIn_init hcut_eq
  obtain ⟨hAm_sq, hBm_sq, hdegA, hdegB⟩ := sec7_miss_and_deg hk H hfree h p rho hp_pos hp_16k hp_8k rfl
    hp8k_big (by rwa [hp_8k]) C x hx_nn hx_norm hM_ub hC_card hlight A_mc B_mc hU_mc hdisj_mc
    hmax_A hmax_B (Kstar_sec7 k : ℝ) (Nat.cast_nonneg _) (by
      have : (Kstar_sec7 k : ℝ) ≤ (B7_sec7 k : ℝ) := by exact_mod_cast (by unfold B7_sec7; omega : Kstar_sec7 k ≤ B7_sec7 k)
      have : (B7_sec7 k : ℝ) ≤ p ^ (8 * k) := by
        have h1 : (1 : ℝ) ≤ B7_sec7 k := by exact_mod_cast (by unfold B7_sec7; omega : 1 ≤ B7_sec7 k)
        exact (le_self_pow₀ h1 (by omega : k ≠ 0)).trans hp8k_B7
      linarith) hsIn_Kstar hcut_eq
  let V0 := C.filter (fun v => (0.044 : ℝ) * p ^ (-4 * (k : ℤ)) ≤ x v)
  let A_miss := A_mc.filter (fun u =>
    1 / (10 ^ 13 * (k : ℝ) ^ 3) ≤ ∑ w ∈ B_mc, if H.Adj u w then 0 else x w ^ 2)
  let B_miss := B_mc.filter (fun w =>
    1 / (10 ^ 13 * (k : ℝ) ^ 3) ≤ ∑ u ∈ A_mc, if H.Adj w u then 0 else x u ^ 2)
  have hV0_lb : ∀ v ∈ V0, (0.044 : ℝ) * p ^ (-4 * (k : ℤ)) ≤ x v := fun v hv =>
    (Finset.mem_filter.mp hv).2
  have hKbad_coef : 10 ^ 13 * (k : ℝ) ^ 3 * (Kstar_sec7 k : ℝ) ≤ (Kbad_sec7 k : ℝ) := by
    have hnat : 10 ^ 13 * k ^ 3 * Kstar_sec7 k ≤ Kbad_sec7 k := by unfold Kbad_sec7; omega
    exact_mod_cast hnat
  have hAm_sq' : ∑ u ∈ A_miss, x u ^ 2 ≤ (Kbad_sec7 k : ℝ) * p ^ (-8 * (k : ℤ)) := by
    refine hAm_sq.trans ?_
    exact mul_le_mul_of_nonneg_right hKbad_coef (zpow_nonneg (le_of_lt hp_pos) _)
  have hBm_sq' : ∑ w ∈ B_miss, x w ^ 2 ≤ (Kbad_sec7 k : ℝ) * p ^ (-8 * (k : ℤ)) := by
    refine hBm_sq.trans ?_
    exact mul_le_mul_of_nonneg_right hKbad_coef (zpow_nonneg (le_of_lt hp_pos) _)
  have hA_sub : A_mc ⊆ C := by rw [← hU_mc]; exact Finset.subset_union_left
  have hB_sub : B_mc ⊆ C := by rw [← hU_mc]; exact Finset.subset_union_right
  obtain ⟨hdA_lt, hdA_pos, hsIn_A_ub⟩ := sec7_sIn_side_bound hk H h p hp_pos hp_8k hp8k_B7 C x hx_nn
    hM_ub V0 hV0_lb hCV0_card A_mc A_miss hA_sub (Finset.filter_subset _ _) hAm_sq' hdegA
  obtain ⟨hdB_lt, hdB_pos, hsIn_B_ub⟩ := sec7_sIn_side_bound hk H h p hp_pos hp_8k hp8k_B7 C x hx_nn
    hM_ub V0 hV0_lb hCV0_card B_mc B_miss hB_sub (Finset.filter_subset _ _) hBm_sq' hdegB
  let d_A := if hne : ((Finset.range k).filter (fun d => (1 / (10 ^ 6 * (k : ℝ))) * p ^ (8 * k) ≤
      ((((A_mc \ A_miss) ∩ V0).filter (fun u => d ≤ ((A_mc \ A_miss).filter (H.Adj u)).card)).card : ℝ))).Nonempty
    then ((Finset.range k).filter (fun d => (1 / (10 ^ 6 * (k : ℝ))) * p ^ (8 * k) ≤
      ((((A_mc \ A_miss) ∩ V0).filter (fun u => d ≤ ((A_mc \ A_miss).filter (H.Adj u)).card)).card : ℝ))).max' hne
    else 0
  let d_B := if hne : ((Finset.range k).filter (fun d => (1 / (10 ^ 6 * (k : ℝ))) * p ^ (8 * k) ≤
      ((((B_mc \ B_miss) ∩ V0).filter (fun u => d ≤ ((B_mc \ B_miss).filter (H.Adj u)).card)).card : ℝ))).Nonempty
    then ((Finset.range k).filter (fun d => (1 / (10 ^ 6 * (k : ℝ))) * p ^ (8 * k) ≤
      ((((B_mc \ B_miss) ∩ V0).filter (fun u => d ≤ ((B_mc \ B_miss).filter (H.Adj u)).card)).card : ℝ))).max' hne
    else 0
  have hdAB_sum : d_A + d_B ≤ k - 1 := by
    by_contra hbig
    have hk_sum : k ≤ d_A + d_B := by omega
    have hmiss_B : ∀ w ∈ B_mc \ B_miss,
        (∑ u ∈ A_mc, if H.Adj w u then (0 : ℝ) else x u ^ 2) < 1 / (10 ^ 13 * (k : ℝ) ^ 3) := by
      intro w hw
      by_contra hge
      push Not at hge
      exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hw).1, hge⟩)
    have hmiss_A : ∀ u ∈ A_mc \ A_miss,
        (∑ w ∈ B_mc, if H.Adj u w then (0 : ℝ) else x w ^ 2) < 1 / (10 ^ 13 * (k : ℝ) ^ 3) := by
      intro u hu
      by_contra hge
      push Not at hge
      exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1, hge⟩)
    by_cases hle : d_A ≤ d_B
    · have hdA1 : 0 < d_A := by omega
      have hdB1 : 0 < d_B := by omega
      exact section7_contra_deg hk H hfree h p hp_pos hp_8k hp8k_B7 C x hx_nn V0 hV0_lb hCV0_card
        A_mc B_mc A_miss B_miss hA_sub hB_sub hdisj_mc (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        hmiss_B hdegA d_A d_B hdA_lt hdB_lt hle hk_sum (hdA_pos hdA1) (hdB_pos hdB1)
    · have hle' : d_B ≤ d_A := by omega
      have hk_sum' : k ≤ d_B + d_A := by omega
      have hdA1 : 0 < d_A := by omega
      have hdB1 : 0 < d_B := by omega
      exact section7_contra_deg hk H hfree h p hp_pos hp_8k hp8k_B7 C x hx_nn V0 hV0_lb hCV0_card
        B_mc A_mc B_miss A_miss hB_sub hA_sub hdisj_mc.symm (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        hmiss_A hdegB d_B d_A hdB_lt hdA_lt hle' hk_sum' (hdB_pos hdB1) (hdA_pos hdA1)
  let σ_A := ∑ u ∈ A_mc, x u ^ 2
  let σ_B := ∑ w ∈ B_mc, x w ^ 2
  have hσ_sum : σ_A + σ_B = 1 := by
    have hC_sum : ∑ v ∈ C, x v ^ 2 = 1 := by
      rw [← hx_norm, ← Finset.sum_subset (Finset.subset_univ C)]
      intro v _ hvC
      have hv0 : x v = 0 := le_antisymm (by
        by_contra hpos
        push Not at hpos
        exact hvC ((hx_pos v).mp hpos)) (hx_nn v)
      simp [hv0]
    dsimp only [σ_A, σ_B]
    rw [← Finset.sum_union hdisj_mc, hU_mc, hC_sum]
  have hσA_nn : 0 ≤ σ_A := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hσB_nn : 0 ≤ σ_B := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  let E_AB := (A_mc ×ˢ B_mc).filter (fun q : Fin n × Fin n => H.Adj q.1 q.2)
  let e_in := (edgesWithin H A_mc).card + (edgesWithin H B_mc).card
  have he_total : E_AB.card + e_in ≤ h := by
    have hE_eq : E_AB.card = (edgesBetween H A_mc B_mc).card := by
      rw [card_edgesBetween H A_mc B_mc hdisj_mc]
      have h1 : E_AB.card = ∑ u ∈ A_mc, ∑ w ∈ B_mc, if H.Adj u w then 1 else 0 := by
        dsimp only [E_AB]
        rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      rw [h1]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    have hsub : edgesBetween H A_mc B_mc ∪ edgesWithin H A_mc ∪ edgesWithin H B_mc ⊆ H.edgeFinset := by
      intro e he
      rcases Finset.mem_union.mp he with he1 | heB
      · rcases Finset.mem_union.mp he1 with heAB | heA
        · induction e using Sym2.ind with
          | _ u v => exact H.mem_edgeFinset.mpr ((mem_edgesBetween H A_mc B_mc).mp heAB).1
        · exact edgesWithin_subset_edgeFinset H A_mc heA
      · exact edgesWithin_subset_edgeFinset H B_mc heB
    have hd1 : Disjoint (edgesBetween H A_mc B_mc) (edgesWithin H A_mc) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      induction e using Sym2.ind with
      | _ u v =>
        rcases (mem_edgesBetween H A_mc B_mc).mp he1 with ⟨_, (⟨hu, hv⟩ | ⟨hu, hv⟩)⟩ <;>
          rcases (mem_edgesWithin H A_mc).mp he2 with ⟨_, huA, hvA⟩
        · exact Finset.disjoint_left.mp hdisj_mc hvA hv
        · exact Finset.disjoint_left.mp hdisj_mc huA hu
    have hd2 : Disjoint (edgesBetween H A_mc B_mc ∪ edgesWithin H A_mc) (edgesWithin H B_mc) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      induction e using Sym2.ind with
      | _ u v =>
        rcases (mem_edgesWithin H B_mc).mp he2 with ⟨_, huB, hvB⟩
        rcases Finset.mem_union.mp he1 with heAB | heA
        · rcases (mem_edgesBetween H A_mc B_mc).mp heAB with ⟨_, (⟨huA, _⟩ | ⟨_, hvA⟩)⟩
          · exact Finset.disjoint_left.mp hdisj_mc huA huB
          · exact Finset.disjoint_left.mp hdisj_mc hvA hvB
        · rcases (mem_edgesWithin H A_mc).mp heA with ⟨_, huA, _⟩
          exact Finset.disjoint_left.mp hdisj_mc huA huB
    have hcard_u : (edgesBetween H A_mc B_mc ∪ edgesWithin H A_mc ∪ edgesWithin H B_mc).card =
        (edgesBetween H A_mc B_mc).card + (edgesWithin H A_mc).card + (edgesWithin H B_mc).card := by
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
    have hle := Finset.card_le_card hsub
    rw [hcard_u, card_edgeFinset_eq_ncard H] at hle
    change (edgesBetween H A_mc B_mc).card + (edgesWithin H A_mc).card + (edgesWithin H B_mc).card ≤ h at hle
    dsimp only [e_in]
    omega
  have hcut_cs : cutWt H C x A_mc ≤ 2 * Real.sqrt (σ_A * σ_B) * Real.sqrt ((h - e_in : ℕ) : ℝ) := by
    have hCB : C \ A_mc = B_mc := by
      rw [← hU_mc]
      exact Finset.union_sdiff_cancel_left hdisj_mc
    have hcut_eq2 : cutWt H C x A_mc = 2 * ∑ q ∈ E_AB, x q.1 * x q.2 := by
      unfold cutWt
      rw [hCB, ← Finset.sum_product']
      have : ∑ q ∈ A_mc ×ˢ B_mc, (if H.Adj q.1 q.2 then 2 * x q.1 * x q.2 else 0) =
          ∑ q ∈ E_AB, 2 * x q.1 * x q.2 := by rw [Finset.sum_filter]
      rw [this, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun q _ => by ring)
    have hcs := sq_sum_le_card_mul_sum_sq (s := E_AB) (f := fun q => x q.1 * x q.2)
    have hE_sum_le : ∑ q ∈ E_AB, (x q.1 * x q.2) ^ 2 ≤ σ_A * σ_B := by
      calc
        ∑ q ∈ E_AB, (x q.1 * x q.2) ^ 2
          ≤ ∑ q ∈ A_mc ×ˢ B_mc, (x q.1 * x q.2) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
        _ = σ_A * σ_B := by
            dsimp only [σ_A, σ_B]
            rw [Finset.sum_product]
            simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
    have hE_le : (E_AB.card : ℝ) ≤ ((h - e_in : ℕ) : ℝ) := by
      exact_mod_cast (by omega : E_AB.card ≤ h - e_in)
    have hsq_ub : (∑ q ∈ E_AB, x q.1 * x q.2) ^ 2 ≤ ((h - e_in : ℕ) : ℝ) * (σ_A * σ_B) := by
      have h1 : (E_AB.card : ℝ) * ∑ q ∈ E_AB, (x q.1 * x q.2) ^ 2 ≤
          ((h - e_in : ℕ) : ℝ) * (σ_A * σ_B) :=
        mul_le_mul hE_le hE_sum_le (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)
      exact hcs.trans h1
    have hsum_ub : ∑ q ∈ E_AB, x q.1 * x q.2 ≤ Real.sqrt (σ_A * σ_B) * Real.sqrt ((h - e_in : ℕ) : ℝ) := by
      rw [← Real.sqrt_mul (mul_nonneg hσA_nn hσB_nn)]
      refine Real.le_sqrt_of_sq_le ?_
      linarith [hsq_ub]
    linarith
  have htwo_sqrt_le1 : 2 * Real.sqrt (σ_A * σ_B) ≤ 1 := by
    have hprod : 4 * (σ_A * σ_B) ≤ 1 := by nlinarith [sq_nonneg (σ_A - σ_B)]
    have hsqrt : Real.sqrt (σ_A * σ_B) ≤ 1 / 2 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    linarith
  have hcut_le_rem : cutWt H C x A_mc ≤ Real.sqrt ((h - e_in : ℕ) : ℝ) := by
    have hrhs : 2 * Real.sqrt (σ_A * σ_B) * Real.sqrt ((h - e_in : ℕ) : ℝ) ≤
        1 * Real.sqrt ((h - e_in : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right htwo_sqrt_le1 (Real.sqrt_nonneg _)
    linarith
  by_cases he_small : (e_in : ℝ) ≤ (1 / 1000 : ℝ) * Real.sqrt (h : ℝ)
  · have hsIn_small : sIn H x A_mc + sIn H x B_mc ≤ 0.05 := by
      have hside : ∀ S : Finset (Fin n), S ⊆ C →
          sIn H x S ≤ 2 * ((edgesWithin H S).card : ℝ) * (25 * p ^ (-8 * (k : ℤ))) := by
        intro S hSC
        have hw := sum_within_weighted H S (fun u v => x u * x v) (fun _ _ => by ring)
        calc
          sIn H x S = ∑ e ∈ edgesWithin H S, Sym2.lift ⟨fun u v => 2 * (x u * x v), fun _ _ => by ring⟩ e := hw
          _ ≤ ∑ _e ∈ edgesWithin H S, (2 * (25 * p ^ (-8 * (k : ℤ)))) := by
              refine Finset.sum_le_sum (fun e he => ?_)
              induction e using Sym2.ind with
              | _ u v =>
                rcases (mem_edgesWithin H S).mp he with ⟨_, huS, hvS⟩
                have hp_neg_eq : p ^ (-4 * (k : ℤ)) * p ^ (-4 * (k : ℤ)) = p ^ (-8 * (k : ℤ)) := by
                  rw [← zpow_add₀ (ne_of_gt hp_pos)]; congr 1; ring
                have huv : x u * x v ≤ 25 * p ^ (-8 * (k : ℤ)) := by
                  calc
                    x u * x v ≤ (5 * p ^ (-4 * (k : ℤ))) * (5 * p ^ (-4 * (k : ℤ))) :=
                      mul_le_mul (hM_ub u (hSC huS)) (hM_ub v (hSC hvS)) (hx_nn v) (by positivity)
                    _ = 25 * p ^ (-8 * (k : ℤ)) := by rw [← hp_neg_eq]; ring
                simp only [Sym2.lift_mk]
                linarith only [huv]
          _ = 2 * ((edgesWithin H S).card : ℝ) * (25 * p ^ (-8 * (k : ℤ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
      have hA_in := hside A_mc hA_sub
      have hB_in := hside B_mc hB_sub
      have hp_canc : p ^ (8 * k) * p ^ (-8 * (k : ℤ)) = 1 := by
        rw [← zpow_natCast, ← zpow_add₀ (ne_of_gt hp_pos),
          show ((8 * k : ℕ) : ℤ) + -8 * (k : ℤ) = 0 by push_cast; ring, zpow_zero]
      have hp_neg_nn : 0 ≤ p ^ (-8 * (k : ℤ)) := zpow_nonneg (le_of_lt hp_pos) _
      have hsum_id : 2 * ((edgesWithin H A_mc).card : ℝ) * (25 * p ^ (-8 * (k : ℤ))) +
          2 * ((edgesWithin H B_mc).card : ℝ) * (25 * p ^ (-8 * (k : ℤ))) =
          50 * (e_in : ℝ) * p ^ (-8 * (k : ℤ)) := by
        dsimp only [e_in]; push_cast; ring
      calc
        sIn H x A_mc + sIn H x B_mc
          ≤ 50 * (e_in : ℝ) * p ^ (-8 * (k : ℤ)) := by linarith only [hA_in, hB_in, hsum_id]
        _ ≤ 50 * ((1 / 1000 : ℝ) * Real.sqrt (h : ℝ)) * p ^ (-8 * (k : ℤ)) := by
            gcongr
        _ = 0.05 * (p ^ (8 * k) * p ^ (-8 * (k : ℤ))) := by rw [← hp_8k]; ring
        _ = 0.05 := by rw [hp_canc, mul_one]
    have hcut_le_sqrt : cutWt H C x A_mc ≤ Real.sqrt (h : ℝ) := by
      have h1 : Real.sqrt ((h - e_in : ℕ) : ℝ) ≤ Real.sqrt (h : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast (Nat.sub_le h e_in))
      exact hcut_le_rem.trans h1
    have hrho_le : rho ≤ Real.sqrt (h : ℝ) + 0.05 := by linarith only [hcut_eq, hsIn_small, hcut_le_sqrt]
    have hk_sq_small : (k : ℝ) ^ 2 / Real.sqrt (h : ℝ) ≤ 0.01 := by
      rw [div_le_iff₀ hsqrt_pos]
      have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
      have hkb : (1 : ℝ) ≤ (Kbad_sec7 k : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ Kbad_sec7 k by positivity]
      have hk24 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by omega : 2 ≤ 4)
      have hk2_le : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1) := by
        calc
          (k : ℝ) ^ 2 = (k : ℝ) ^ 2 * 1 := (mul_one _).symm
          _ ≤ (k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1) := mul_le_mul hk24 hkb (by norm_num) (by positivity)
      have hk4 : (81 : ℝ) ≤ (k : ℝ) ^ 4 := by
        have := pow_le_pow_left₀ (by norm_num) hk3 4
        linarith only [this]
      have hge1 : 1 ≤ 10 ^ 15 * (k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1) := by nlinarith only [hk4, hkb]
      have h1 : (k : ℝ) ^ 2 ≤ 0.01 * (10 ^ 15 * (k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1)) := by
        have h_eq : 0.01 * (10 ^ 15 * (k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1)) =
            10 ^ 13 * ((k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1)) := by ring
        linarith only [hk2_le, h_eq, sq_nonneg (k : ℝ)]
      have hpow3 := le_self_pow₀ hge1 (by omega : 3 ≠ 0)
      have h2 : (k : ℝ) ^ 2 ≤ 0.01 * p ^ (8 * k) := by
        calc
          (k : ℝ) ^ 2 ≤ 0.01 * (10 ^ 15 * (k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1)) := h1
          _ ≤ 0.01 * (10 ^ 15 * (k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1)) ^ 3 :=
              mul_le_mul_of_nonneg_left hpow3 (by norm_num)
          _ ≤ 0.01 * p ^ (8 * k) := mul_le_mul_of_nonneg_left hp8k_huge (by norm_num)
      rwa [hp_8k] at h2
    have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith only [hrho_lb, hrho_le, hk_sq_small, hk3]
  · push Not at he_small
    have he_le_h : e_in ≤ h := by omega
    have hσ_diff_sq : (σ_A - σ_B) ^ 2 ≤ 2 * (Kstar_sec7 k : ℝ) / Real.sqrt (h : ℝ) := by
      have h1 : Real.sqrt (h : ℝ) < (Kstar_sec7 k : ℝ) + 2 * Real.sqrt (σ_A * σ_B) * Real.sqrt (h : ℝ) := by
        have hcut_h : cutWt H C x A_mc ≤ 2 * Real.sqrt (σ_A * σ_B) * Real.sqrt (h : ℝ) := by
          have hs : Real.sqrt ((h - e_in : ℕ) : ℝ) ≤ Real.sqrt (h : ℝ) :=
            Real.sqrt_le_sqrt (by exact_mod_cast (Nat.sub_le h e_in))
          exact hcut_cs.trans (mul_le_mul_of_nonneg_left hs (by positivity))
        linarith [show Real.sqrt (h : ℝ) < rho by exact hsqrt_lt]
      have h2 : (1 - 2 * Real.sqrt (σ_A * σ_B)) * Real.sqrt (h : ℝ) < (Kstar_sec7 k : ℝ) := by linarith
      have h3 : 1 - 2 * Real.sqrt (σ_A * σ_B) < (Kstar_sec7 k : ℝ) / Real.sqrt (h : ℝ) :=
        (lt_div_iff₀ hsqrt_pos).mpr h2
      have hsq_sig : (Real.sqrt σ_A - Real.sqrt σ_B) ^ 2 = 1 - 2 * Real.sqrt (σ_A * σ_B) := by
        rw [sub_sq, Real.sq_sqrt hσA_nn, Real.sq_sqrt hσB_nn, Real.sqrt_mul hσA_nn]
        linarith
      have hsum_sqrt : (Real.sqrt σ_A + Real.sqrt σ_B) ^ 2 ≤ 2 := by
        rw [add_sq, Real.sq_sqrt hσA_nn, Real.sq_sqrt hσB_nn, mul_assoc 2, ← Real.sqrt_mul hσA_nn]
        nlinarith [htwo_sqrt_le1]
      have hfact : (σ_A - σ_B) ^ 2 = (Real.sqrt σ_A - Real.sqrt σ_B) ^ 2 * (Real.sqrt σ_A + Real.sqrt σ_B) ^ 2 := by
        have : σ_A - σ_B = (Real.sqrt σ_A - Real.sqrt σ_B) * (Real.sqrt σ_A + Real.sqrt σ_B) := by
          rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt hσA_nn, Real.sq_sqrt hσB_nn]
        rw [this, mul_pow]
      rw [hfact, hsq_sig]
      have hnn : 0 ≤ 1 - 2 * Real.sqrt (σ_A * σ_B) := by linarith
      have hmul : (1 - 2 * Real.sqrt (σ_A * σ_B)) * (Real.sqrt σ_A + Real.sqrt σ_B) ^ 2 ≤
          (Kstar_sec7 k : ℝ) / Real.sqrt (h : ℝ) * 2 :=
        mul_le_mul (le_of_lt h3) hsum_sqrt (sq_nonneg _) (by positivity)
      have hre : (Kstar_sec7 k : ℝ) / Real.sqrt (h : ℝ) * 2 = 2 * (Kstar_sec7 k : ℝ) / Real.sqrt (h : ℝ) := by ring
      linarith only [hmul, hre]
    have hσ_eps : (σ_A - σ_B) ^ 2 ≤ (1 / (5 * 10 ^ 5 * (k : ℝ))) ^ 2 := by
      have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
      have hkb : (1 : ℝ) ≤ (Kbad_sec7 k : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ Kbad_sec7 k by positivity]
      have hkb_nn : (0 : ℝ) ≤ (Kbad_sec7 k : ℝ) + 1 := by linarith only [hkb]
      have hK_le : (Kstar_sec7 k : ℝ) ≤ (Kbad_sec7 k : ℝ) := by
        exact_mod_cast (by unfold Kbad_sec7; omega : Kstar_sec7 k ≤ Kbad_sec7 k)
      have hnum : 2 * (Kstar_sec7 k : ℝ) * (5 * 10 ^ 5 * (k : ℝ)) ^ 2 ≤ p ^ (8 * k) := by
        have hk2_4 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by omega : 2 ≤ 4)
        have hk4 : (81 : ℝ) ≤ (k : ℝ) ^ 4 := by
          have := pow_le_pow_left₀ (by norm_num) hk3 4
          linarith only [this]
        have h1' : 5 * 10 ^ 11 * (k : ℝ) ^ 2 * ((Kbad_sec7 k : ℝ) + 1) ≤
            10 ^ 15 * (k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1) := by
          have hmul := mul_le_mul_of_nonneg_right hk2_4 hkb_nn
          have heq1 : 5 * 10 ^ 11 * (k : ℝ) ^ 2 * ((Kbad_sec7 k : ℝ) + 1) =
              5 * 10 ^ 11 * ((k : ℝ) ^ 2 * ((Kbad_sec7 k : ℝ) + 1)) := by ring
          have heq2 : 10 ^ 15 * (k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1) =
              10 ^ 15 * ((k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1)) := by ring
          have hprod_nn : 0 ≤ (k : ℝ) ^ 2 * ((Kbad_sec7 k : ℝ) + 1) := mul_nonneg (sq_nonneg _) hkb_nn
          linarith only [hmul, heq1, heq2, hprod_nn]
        have hge1 : 1 ≤ 10 ^ 15 * (k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1) := by nlinarith only [hk4, hkb]
        have h1 : 5 * 10 ^ 11 * (k : ℝ) ^ 2 * ((Kbad_sec7 k : ℝ) + 1) ≤
            (10 ^ 15 * (k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1)) ^ 3 :=
          h1'.trans (le_self_pow₀ hge1 (by omega : 3 ≠ 0))
        have hk2_nn : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg _
        have hK_cmp : 5 * 10 ^ 11 * (k : ℝ) ^ 2 * (Kstar_sec7 k : ℝ) ≤
            5 * 10 ^ 11 * (k : ℝ) ^ 2 * ((Kbad_sec7 k : ℝ) + 1) := by
          gcongr
          linarith only [hK_le]
        have h2 : 2 * (Kstar_sec7 k : ℝ) * (5 * 10 ^ 5 * (k : ℝ)) ^ 2 =
            5 * 10 ^ 11 * (k : ℝ) ^ 2 * (Kstar_sec7 k : ℝ) := by ring
        linarith only [hK_cmp, h1, h2, hp8k_huge]
      refine hσ_diff_sq.trans ?_
      rw [div_pow, one_pow, div_le_div_iff₀ hsqrt_pos (by positivity)]
      rw [← hp_8k]
      linarith only [hnum]
    have hσ_abs : |σ_A - σ_B| ≤ 1 / (5 * 10 ^ 5 * (k : ℝ)) := by
      rw [← Real.sqrt_sq_eq_abs, Real.sqrt_le_iff]
      exact ⟨by positivity, hσ_eps⟩
    have hhalf_eps : (1 / (5 * 10 ^ 5 * (k : ℝ))) = 2 * (1 / (10 ^ 6 * (k : ℝ))) := by ring
    have hσA_ub : σ_A ≤ 1 / 2 + 1 / (10 ^ 6 * (k : ℝ)) := by
      have : σ_A - σ_B ≤ 1 / (5 * 10 ^ 5 * (k : ℝ)) := (abs_le.mp hσ_abs).2
      linarith only [hσ_sum, this, hhalf_eps]
    have hσB_ub : σ_B ≤ 1 / 2 + 1 / (10 ^ 6 * (k : ℝ)) := by
      have : -(σ_A - σ_B) ≤ 1 / (5 * 10 ^ 5 * (k : ℝ)) := neg_le.mp (abs_le.mp hσ_abs).1
      linarith only [hσ_sum, this, hhalf_eps]
    have hsIn_total_ub : sIn H x A_mc + sIn H x B_mc ≤ (k - 1 : ℝ) / 2 + 0.000401 := by
      have hsIn_A_ub' : sIn H x A_mc ≤ (d_A : ℝ) * σ_A + 0.0002 := hsIn_A_ub
      have hsIn_B_ub' : sIn H x B_mc ≤ (d_B : ℝ) * σ_B + 0.0002 := hsIn_B_ub
      have hA_term : (d_A : ℝ) * σ_A ≤ (d_A : ℝ) * (1 / 2 + 1 / (10 ^ 6 * (k : ℝ))) :=
        mul_le_mul_of_nonneg_left hσA_ub (Nat.cast_nonneg _)
      have hB_term : (d_B : ℝ) * σ_B ≤ (d_B : ℝ) * (1 / 2 + 1 / (10 ^ 6 * (k : ℝ))) :=
        mul_le_mul_of_nonneg_left hσB_ub (Nat.cast_nonneg _)
      have hd_r : (d_A : ℝ) + (d_B : ℝ) ≤ (k - 1 : ℝ) := by
        have : ((d_A + d_B : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hdAB_sum
        rwa [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at this
      have hkm1_le_k : (k - 1 : ℝ) ≤ (k : ℝ) := by linarith
      have hk_nz : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      have hcomb : ((d_A : ℝ) + (d_B : ℝ)) * (1 / 2 + 1 / (10 ^ 6 * (k : ℝ))) ≤
          (k - 1 : ℝ) / 2 + 1 / 10 ^ 6 := by
        have hpos : 0 ≤ (1 / 2 + 1 / (10 ^ 6 * (k : ℝ))) := by positivity
        calc
          ((d_A : ℝ) + (d_B : ℝ)) * (1 / 2 + 1 / (10 ^ 6 * (k : ℝ)))
            ≤ (k - 1 : ℝ) * (1 / 2 + 1 / (10 ^ 6 * (k : ℝ))) :=
              mul_le_mul_of_nonneg_right hd_r hpos
          _ = (k - 1 : ℝ) / 2 + (k - 1 : ℝ) / (10 ^ 6 * (k : ℝ)) := by ring
          _ ≤ (k - 1 : ℝ) / 2 + (k : ℝ) / (10 ^ 6 * (k : ℝ)) := by gcongr
          _ = (k - 1 : ℝ) / 2 + 1 / 10 ^ 6 := by field_simp
      linarith only [hsIn_A_ub', hsIn_B_ub', hA_term, hB_term, hcomb]
    have hcut_sqrt_ub : Real.sqrt ((h - e_in : ℕ) : ℝ) ≤
        Real.sqrt (h : ℝ) - (e_in : ℝ) / (2 * Real.sqrt (h : ℝ)) := by
      have hsub_cast : ((h - e_in : ℕ) : ℝ) = (h : ℝ) - (e_in : ℝ) := by
        rw [Nat.cast_sub he_le_h]
      rw [hsub_cast]
      have hdiff_nn : 0 ≤ Real.sqrt (h : ℝ) - (e_in : ℝ) / (2 * Real.sqrt (h : ℝ)) := by
        have he_le_r : (e_in : ℝ) ≤ (h : ℝ) := by exact_mod_cast he_le_h
        have hsq : (h : ℝ) = Real.sqrt (h : ℝ) * Real.sqrt (h : ℝ) :=
          (Real.mul_self_sqrt (Nat.cast_nonneg h)).symm
        rw [sub_nonneg, div_le_iff₀ (by linarith only [hsqrt_pos])]
        have h_eq : Real.sqrt (h : ℝ) * (2 * Real.sqrt (h : ℝ)) = 2 * (h : ℝ) := by
          rw [mul_left_comm, ← hsq]
        linarith only [he_le_r, h_eq, Nat.cast_nonneg (α := ℝ) h]
      refine Real.sqrt_le_iff.mpr ⟨hdiff_nn, ?_⟩
      have hsq : Real.sqrt (h : ℝ) ^ 2 = (h : ℝ) := Real.sq_sqrt (Nat.cast_nonneg h)
      have hprod : Real.sqrt (h : ℝ) * ((e_in : ℝ) / (2 * Real.sqrt (h : ℝ))) = (e_in : ℝ) / 2 := by
        have hnz : Real.sqrt (h : ℝ) ≠ 0 := ne_of_gt hsqrt_pos
        field_simp
      rw [sub_sq, hsq, mul_assoc, hprod]
      have hsq_nn := sq_nonneg ((e_in : ℝ) / (2 * Real.sqrt (h : ℝ)))
      linarith only [hsq_nn]
    have hcut_lt_ub : cutWt H C x A_mc < Real.sqrt (h : ℝ) - 0.0005 := by
      have he_gt : (1 / 1000 : ℝ) * Real.sqrt (h : ℝ) < (e_in : ℝ) := he_small
      have hdiv_gt : 0.0005 < (e_in : ℝ) / (2 * Real.sqrt (h : ℝ)) := by
        rw [lt_div_iff₀ (by linarith only [hsqrt_pos])]
        linarith only [he_gt]
      linarith only [hcut_le_rem, hcut_sqrt_ub, hdiv_gt]
    have hk_sq_small : (k : ℝ) ^ 2 / Real.sqrt (h : ℝ) ≤ 0.00001 := by
      rw [div_le_iff₀ hsqrt_pos]
      have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
      have hkb : (1 : ℝ) ≤ (Kbad_sec7 k : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ Kbad_sec7 k by positivity]
      have hk2_4 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by omega : 2 ≤ 4)
      have hk4 : (81 : ℝ) ≤ (k : ℝ) ^ 4 := by
        have := pow_le_pow_left₀ (by norm_num) hk3 4
        linarith only [this]
      have hk2_le : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1) := by
        calc
          (k : ℝ) ^ 2 = (k : ℝ) ^ 2 * 1 := (mul_one _).symm
          _ ≤ (k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1) := mul_le_mul hk2_4 hkb (by norm_num) (by positivity)
      have h0 : (k : ℝ) ^ 2 ≤ 0.00001 * (10 ^ 15 * (k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1)) := by
        have h_eq : 0.00001 * (10 ^ 15 * (k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1)) =
            10 ^ 10 * ((k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1)) := by ring
        linarith only [hk2_le, h_eq, sq_nonneg (k : ℝ)]
      have hge1 : 1 ≤ 10 ^ 15 * (k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1) := by nlinarith only [hk4, hkb]
      have hpow3 := le_self_pow₀ hge1 (by omega : 3 ≠ 0)
      have h1 : (k : ℝ) ^ 2 ≤ 0.00001 * (10 ^ 15 * (k : ℝ) ^ 4 * ((Kbad_sec7 k : ℝ) + 1)) ^ 3 := by
        have hmul := mul_le_mul_of_nonneg_left hpow3 (by norm_num : (0 : ℝ) ≤ 0.00001)
        linarith only [h0, hmul]
      have h2 : (k : ℝ) ^ 2 ≤ 0.00001 * p ^ (8 * k) :=
        h1.trans (mul_le_mul_of_nonneg_left hp8k_huge (by norm_num))
      rwa [hp_8k] at h2
    linarith only [hrho_lb, hsIn_total_ub, hcut_lt_ub, hcut_eq, hk_sq_small]

/-! ### Section 5: Edge-deletion reduction and final assembly -/

set_option maxHeartbeats 800000 in
lemma section5_main : OMA.R_arxiv_2609_13666_R1.H1 := by
  intro k hk
  refine ⟨C_sec6 k, fun m₁ => ?_⟩
  let M₁ : ℕ := max m₁ (max (M_sec6 k) (max (M_sec7 k) (10000 * k ^ 2)))
  let m₀ : ℕ := 20000 * (M₁ + k ^ 2 + 1)
  refine ⟨m₀, fun q r hr1 hrk hm_ge n G hG_conn hG_ncard hG_free hG_spec => ?_⟩
  classical
  have hn : 0 < n := by
    have : 0 < Fintype.card (Fin n) := @Fintype.card_pos (Fin n) _ hG_conn.nonempty
    simpa using this
  let m : ℕ := k.choose 2 + k * q + r
  let P : ℕ → Prop := fun t =>
    t ≤ q ∧ ∃ H : SimpleGraph (Fin n),
      H ≤ G ∧
      H.edgeSet.ncard = k.choose 2 + k * t + r ∧
      (if t = q then
        OMA.S_arxiv_2609_13666.spectralRadius (ExtremalGraph k t r) ≤
          OMA.S_arxiv_2609_13666.spectralRadius H
      else
        OMA.S_arxiv_2609_13666.spectralRadius (ExtremalGraph k t r) +
          (0.02 : ℝ) * (Real.sqrt (m : ℝ) - Real.sqrt ((H.edgeSet.ncard : ℕ) : ℝ)) <
            OMA.S_arxiv_2609_13666.spectralRadius H)
  have hPq : P q := ⟨le_rfl, G, le_rfl, hG_ncard, by simp [hG_spec]⟩
  have hex : ∃ t, P t := ⟨q, hPq⟩
  let q' : ℕ := Nat.find hex
  obtain ⟨hq'_le, H, hHG, hH_ncard, hH_spec_if⟩ := Nat.find_spec hex
  let h : ℕ := k.choose 2 + k * q' + r
  have hH_ncard' : H.edgeSet.ncard = h := hH_ncard
  have hH_free : IsWheelFree k H := isWheelFree_mono hHG hG_free
  have hM1_ge_10k2 : 10000 * k ^ 2 ≤ M₁ :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hM1_ge_m1 : m₁ ≤ M₁ := le_max_left _ _
  have hM1_ge_M6 : M_sec6 k ≤ M₁ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM1_ge_M7 : M_sec7 k ≤ M₁ :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hM1_pos : 1 ≤ M₁ := by
    have : 1 ≤ 10000 * k ^ 2 := by nlinarith
    exact this.trans hM1_ge_10k2
  have hm_ge_20kM1 : 20000 * M₁ ≤ m := by
    have : 20000 * M₁ ≤ m₀ := by dsimp only [m₀]; omega
    exact this.trans hm_ge
  have hM1_le_h : M₁ ≤ h := by
    by_cases hqq : q' = q
    · have hm_eq_h : m = h := by dsimp only [m, h]; rw [hqq]
      have : M₁ ≤ m := by omega
      rwa [hm_eq_h] at this
    · by_contra hh_lt
      have hh_lt_M1 : h < M₁ := Nat.lt_of_not_ge hh_lt
      have hh_pos : 1 ≤ h := by dsimp only [h]; omega
      rw [if_neg hqq, hH_ncard'] at hH_spec_if
      have hlam_nn : 0 ≤ OMA.S_arxiv_2609_13666.spectralRadius (ExtremalGraph k q' r) :=
        spectralRadius_nonneg (ExtremalGraph k q' r)
      have hrho_ub : OMA.S_arxiv_2609_13666.spectralRadius H ≤ Real.sqrt (2 * (h : ℝ)) := by
        have hle := spectralRadius_le_sqrt_two_edges H
        rwa [hH_ncard'] at hle
      have hsqrt2h : Real.sqrt (2 * (h : ℝ)) ≤ 2 * Real.sqrt (h : ℝ) := by
        rw [Real.sqrt_mul (by norm_num)]
        have hs2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        exact mul_le_mul_of_nonneg_right hs2 (Real.sqrt_nonneg _)
      have hsqrt_ineq : (0.02 : ℝ) * Real.sqrt (m : ℝ) < 2.02 * Real.sqrt (h : ℝ) := by linarith
      have hsqrt_lt' : Real.sqrt (m : ℝ) < 101 * Real.sqrt (h : ℝ) := by linarith
      have hsq_lt : Real.sqrt (m : ℝ) ^ 2 < (101 * Real.sqrt (h : ℝ)) ^ 2 :=
        sq_lt_sq' (by linarith [Real.sqrt_nonneg (m : ℝ), Real.sqrt_nonneg (h : ℝ)]) hsqrt_lt'
      have hm_lt : (m : ℝ) < 10201 * (h : ℝ) := by
        rw [Real.sq_sqrt (Nat.cast_nonneg m), mul_pow, Real.sq_sqrt (Nat.cast_nonneg h)] at hsq_lt
        linarith
      have hm_r : 20000 * (M₁ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge_20kM1
      have hh_r : (h : ℝ) < (M₁ : ℝ) := by exact_mod_cast hh_lt_M1
      nlinarith
  have hm1_le_h : m₁ ≤ h := hM1_ge_m1.trans hM1_le_h
  have hM6_le_h : (M_sec6 k : ℝ) ≤ (h : ℝ) := by exact_mod_cast (hM1_ge_M6.trans hM1_le_h)
  have hM7_le_h : (M_sec7 k : ℝ) ≤ (h : ℝ) := by exact_mod_cast (hM1_ge_M7.trans hM1_le_h)
  have h10k2_le_h : 10000 * k ^ 2 ≤ h := hM1_ge_10k2.trans hM1_le_h
  have hq'_ge : 100 * k ≤ q' := by
    have hch2 : k.choose 2 ≤ k ^ 2 := by
      have : k.choose 2 ≤ k * (k - 1) / 2 := by
        rw [Nat.choose_two_right]
      have : k * (k - 1) ≤ k * k := Nat.mul_le_mul_left k (Nat.sub_le k 1)
      have : k * k = k ^ 2 := by ring
      omega
    have hrk2 : r ≤ k ^ 2 := by nlinarith
    have hk_q : 100 * k * k ≤ k * q' := by
      dsimp only [h] at h10k2_le_h
      nlinarith
    exact Nat.le_of_mul_le_mul_left (by linarith only [hk_q] : k * (100 * k) ≤ k * q') (by omega : 0 < k)
  have hq'_ge1 : 1 ≤ q' := by omega
  have hh_le_m : h ≤ m := by
    dsimp only [h, m]
    gcongr
  have hlam_bounds := extremalGraph_spectral_bounds hk hr1 hrk hq'_ge
  rcases hlam_bounds with ⟨hlam_ge_k, hlam_quad_lb, hlam_quad_ub, hlam_gt_sqrt, hlam_lt_sqrtk, hlam_gap⟩
  let lam := OMA.S_arxiv_2609_13666.spectralRadius (ExtremalGraph k q' r)
  let rho := OMA.S_arxiv_2609_13666.spectralRadius H
  have hgap_rel : lam + (0.02 : ℝ) * (Real.sqrt (m : ℝ) - Real.sqrt (h : ℝ)) ≤ rho := by
    by_cases hqq : q' = q
    · rw [if_pos hqq] at hH_spec_if
      have hm_eq_h : m = h := by dsimp only [m, h]; rw [hqq]
      rw [hm_eq_h, sub_self, mul_zero, add_zero]
      exact hH_spec_if
    · rw [if_neg hqq, hH_ncard'] at hH_spec_if
      exact le_of_lt hH_spec_if
  have hlam_le_rho : lam ≤ rho := by
    have hsqrt_diff : 0 ≤ Real.sqrt (m : ℝ) - Real.sqrt (h : ℝ) :=
      sub_nonneg.mpr (Real.sqrt_le_sqrt (by exact_mod_cast hh_le_m))
    nlinarith
  have hsqrt_lt_rho : Real.sqrt (h : ℝ) < rho := lt_of_lt_of_le hlam_gt_sqrt hlam_le_rho
  have hrho_pos : 0 < rho := lt_of_le_of_lt (Real.sqrt_nonneg _) hsqrt_lt_rho
  have hquad_rho : (h : ℝ) - (k : ℝ) ^ 2 < rho ^ 2 - (k - 1 : ℝ) * rho := by
    have hsum : 0 ≤ rho + lam - (k - 1 : ℝ) := by
      have : (k : ℝ) ≤ lam := hlam_ge_k
      linarith
    have hdiff : 0 ≤ rho - lam := sub_nonneg.mpr hlam_le_rho
    have hprod : 0 ≤ (rho - lam) * (rho + lam - (k - 1 : ℝ)) := mul_nonneg hdiff hsum
    have hid : (rho ^ 2 - (k - 1 : ℝ) * rho) - (lam ^ 2 - (k - 1 : ℝ) * lam) =
        (rho - lam) * (rho + lam - (k - 1 : ℝ)) := by ring
    linarith
  obtain ⟨C, x, hC_ne, hx_nn, hx_pos, hx_norm, hx_eig, hC_closed, hC_open⟩ :=
    connected_component_eigvec hn H hrho_pos
  obtain ⟨u0, hu0, hmax⟩ := C.exists_max_image x hC_ne
  let E_light := H.edgeFinset.filter (fun e =>
    Sym2.lift ⟨fun u v => 2 * x u * x v ≤ 0.45 / Real.sqrt (h : ℝ), fun _ _ => by dsimp; ring_nf⟩ e)
  have hlight_card : E_light.card ≤ k - 1 := by
    by_contra hbig
    have hk_le_light : k ≤ E_light.card := by omega
    obtain ⟨F, hF_sub, hF_card⟩ := Finset.exists_subset_card_eq hk_le_light
    have hF_H : F ⊆ H.edgeFinset := hF_sub.trans (Finset.filter_subset _ _)
    let H' : SimpleGraph (Fin n) := {
      Adj := fun u v => H.Adj u v ∧ s(u, v) ∉ F
      symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
      loopless := ⟨fun u h => H.loopless.irrefl u h.1⟩ }
    have hH'H : H' ≤ H := fun _ _ ⟨h1, _⟩ => h1
    have hH'G : H' ≤ G := hH'H.trans hHG
    have hH'_edges : H'.edgeFinset = H.edgeFinset \ F := by
      ext e
      induction e using Sym2.ind with
      | _ u v => simp [H', H.mem_edgeFinset]
    have hH'_card : H'.edgeSet.ncard = k.choose 2 + k * (q' - 1) + r := by
      rw [← card_edgeFinset_eq_ncard H', hH'_edges, Finset.card_sdiff, Finset.inter_eq_left.mpr hF_H,
        card_edgeFinset_eq_ncard H, hH_ncard', hF_card]
      dsimp only [h]
      have hk_mul : k * q' = k * (q' - 1) + k := by
        calc k * q' = k * ((q' - 1) + 1) := by congr 1; omega
          _ = k * (q' - 1) + k := by ring
      omega
    have hray_H : x ⬝ᵥ (H.adjMatrix ℝ).mulVec x = rho := by
      rw [hx_eig, dotProduct_smul, smul_eq_mul]
      have hdot1 : x ⬝ᵥ x = 1 := by
        simpa [dotProduct, sq] using hx_norm
      rw [hdot1, mul_one]
    have hq_H := quadForm_eq_sum_edgeFinset H x
    have hq_H' := quadForm_eq_sum_edgeFinset H' x
    have hF_sum_ub : ∑ e ∈ F, Sym2.lift ⟨fun u v => 2 * x u * x v, fun _ _ => by dsimp; ring⟩ e ≤
        0.45 * (k : ℝ) / Real.sqrt (h : ℝ) := by
      calc
        ∑ e ∈ F, Sym2.lift ⟨fun u v => 2 * x u * x v, fun _ _ => by dsimp; ring⟩ e
          ≤ ∑ _e ∈ F, (0.45 : ℝ) / Real.sqrt (h : ℝ) := by
            refine Finset.sum_le_sum (fun e he => ?_)
            induction e using Sym2.ind with
            | _ u v =>
              exact (Finset.mem_filter.mp (hF_sub he)).2
        _ = (F.card : ℝ) * ((0.45 : ℝ) / Real.sqrt (h : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = 0.45 * (k : ℝ) / Real.sqrt (h : ℝ) := by
            rw [hF_card]; ring
    have hsum_split : ∑ e ∈ H.edgeFinset, Sym2.lift ⟨fun u v => 2 * x u * x v, fun _ _ => by dsimp; ring⟩ e =
        ∑ e ∈ H'.edgeFinset, Sym2.lift ⟨fun u v => 2 * x u * x v, fun _ _ => by dsimp; ring⟩ e +
        ∑ e ∈ F, Sym2.lift ⟨fun u v => 2 * x u * x v, fun _ _ => by dsimp; ring⟩ e := by
      rw [hH'_edges]
      have hs := Finset.sum_sdiff hF_H (f := Sym2.lift ⟨fun u v => 2 * x u * x v, fun _ _ => by dsimp; ring⟩)
      linarith only [hs]
    have hray_H'_le : x ⬝ᵥ (H'.adjMatrix ℝ).mulVec x ≤ OMA.S_arxiv_2609_13666.spectralRadius H' :=
      dotProduct_le_spectralRadius_of_norm_one H' x hx_norm
    have hrho'_lb : rho - 0.45 * (k : ℝ) / Real.sqrt (h : ℝ) ≤
        OMA.S_arxiv_2609_13666.spectralRadius H' := by
      linarith [hq_H, hq_H', hsum_split, hF_sum_ub, hray_H, hray_H'_le]
    let h' : ℕ := k.choose 2 + k * (q' - 1) + r
    have hh'_eq : h' = h - k := by
      dsimp only [h', h]
      have hk_mul : k * q' = k * (q' - 1) + k := by
        calc k * q' = k * ((q' - 1) + 1) := by congr 1; omega
          _ = k * (q' - 1) + k := by ring
      omega
    have hsqrt_pos : 0 < Real.sqrt (h : ℝ) := Real.sqrt_pos.mpr (by
      have : 1 ≤ h := by omega
      exact_mod_cast this)
    have hsqrt_diff_ub : Real.sqrt (h : ℝ) - Real.sqrt (h' : ℝ) ≤ 0.6 * (k : ℝ) / Real.sqrt (h : ℝ) := by
      have hk_le_h : k ≤ h := by
        have : k ≤ 10000 * k ^ 2 := by nlinarith
        exact this.trans h10k2_le_h
      have hh'_real : (h' : ℝ) = (h : ℝ) - (k : ℝ) := by
        rw [hh'_eq, Nat.cast_sub hk_le_h]
      have h9_le_hp : 0.9 * Real.sqrt (h : ℝ) ≤ Real.sqrt (h' : ℝ) := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg h), hh'_real]
        have hk_r : (k : ℝ) ≤ 0.1 * (h : ℝ) := by
          have : 100 * (k : ℝ) ≤ (h : ℝ) := by
            have : 100 * k ≤ 10000 * k ^ 2 := by nlinarith
            exact_mod_cast this.trans h10k2_le_h
          linarith
        linarith
      have hprod : (Real.sqrt (h : ℝ) - Real.sqrt (h' : ℝ)) * (Real.sqrt (h : ℝ) + Real.sqrt (h' : ℝ)) =
          (k : ℝ) := by
        rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (Nat.cast_nonneg h), Real.sq_sqrt (Nat.cast_nonneg h'), hh'_real]
        ring
      have hden : 1.9 * Real.sqrt (h : ℝ) ≤ Real.sqrt (h : ℝ) + Real.sqrt (h' : ℝ) := by linarith
      have hdiff_nn : 0 ≤ Real.sqrt (h : ℝ) - Real.sqrt (h' : ℝ) :=
        sub_nonneg.mpr (Real.sqrt_le_sqrt (by exact_mod_cast (by omega : h' ≤ h)))
      have h1 : (Real.sqrt (h : ℝ) - Real.sqrt (h' : ℝ)) * (1.9 * Real.sqrt (h : ℝ)) ≤ (k : ℝ) := by
        calc
          (Real.sqrt (h : ℝ) - Real.sqrt (h' : ℝ)) * (1.9 * Real.sqrt (h : ℝ))
            ≤ (Real.sqrt (h : ℝ) - Real.sqrt (h' : ℝ)) * (Real.sqrt (h : ℝ) + Real.sqrt (h' : ℝ)) :=
              mul_le_mul_of_nonneg_left hden hdiff_nn
          _ = (k : ℝ) := hprod
      rw [le_div_iff₀ hsqrt_pos]
      nlinarith
    have hlam'_eq := hlam_gap
    have hk_pos_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hstrict_k : 0 < 0.015 * (k : ℝ) / Real.sqrt (h : ℝ) := by positivity
    have hP_prev : P (q' - 1) := by
      refine ⟨by omega, H', hH'G, hH'_card, ?_⟩
      have hne_q : q' - 1 ≠ q := by omega
      rw [if_neg hne_q, hH'_card]
      change OMA.S_arxiv_2609_13666.spectralRadius (ExtremalGraph k (q' - 1) r) +
        (0.02 : ℝ) * (Real.sqrt (m : ℝ) - Real.sqrt (h' : ℝ)) <
          OMA.S_arxiv_2609_13666.spectralRadius H'
      let d := (k : ℝ) / Real.sqrt (h : ℝ)
      have hd_pos : 0 < d := div_pos hk_pos_r hsqrt_pos
      have hlam'_eq' : 0.48 * d ≤ lam - OMA.S_arxiv_2609_13666.spectralRadius (ExtremalGraph k (q' - 1) r) := by
        dsimp only [d, lam]
        change _ ≤ _
        rw [show (0.48 : ℝ) * ((k : ℝ) / Real.sqrt (h : ℝ)) = 0.48 * (k : ℝ) / Real.sqrt (h : ℝ) by ring]
        exact hlam_gap
      have hrho'_lb' : rho - 0.45 * d ≤ OMA.S_arxiv_2609_13666.spectralRadius H' := by
        dsimp only [d]
        rw [show 0.45 * ((k : ℝ) / Real.sqrt (h : ℝ)) = 0.45 * (k : ℝ) / Real.sqrt (h : ℝ) by ring]
        exact hrho'_lb
      have hsqrt_diff_ub' : Real.sqrt (h : ℝ) - Real.sqrt (h' : ℝ) ≤ 0.6 * d := by
        dsimp only [d]
        rw [show 0.6 * ((k : ℝ) / Real.sqrt (h : ℝ)) = 0.6 * (k : ℝ) / Real.sqrt (h : ℝ) by ring]
        exact hsqrt_diff_ub
      linarith only [hlam'_eq', hgap_rel, hrho'_lb', hsqrt_diff_ub', hd_pos]
    have hlt : q' - 1 < q' := by omega
    exact Nat.find_min hex hlt hP_prev
  have hout_edges : (H.edgeFinset \ edgesWithin H C).card ≤ k - 1 := by
    refine (Finset.card_le_card ?_).trans hlight_card
    intro e he
    rcases Finset.mem_sdiff.mp he with ⟨heH, henC⟩
    refine Finset.mem_filter.mpr ⟨heH, ?_⟩
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Sym2.lift_mk]
      have huv : H.Adj u v := H.mem_edgeFinset.mp heH
      have hnot_both : ¬ (u ∈ C ∧ v ∈ C) := fun h =>
        henC ((mem_edgesWithin H C).mpr ⟨huv, h.1, h.2⟩)
      have hu_nc : u ∉ C := by
        intro huC
        exact hnot_both ⟨huC, hC_closed u huC v huv⟩
      have hu0' : x u = 0 := le_antisymm (by
        by_contra hpos
        push Not at hpos
        exact hu_nc ((hx_pos u).mp hpos)) (hx_nn u)
      have hh_pos : 0 < Real.sqrt (h : ℝ) := Real.sqrt_pos.mpr (by
        have : 1 ≤ h := by dsimp only [h]; omega
        exact_mod_cast this)
      rw [hu0', mul_zero, zero_mul]
      positivity
  have hA_le : ((C.filter (H.Adj u0)).filter (fun v => (1 / 4 : ℝ) < x v / x u0)).card ≤ C0_sec6 k := by
    have hM7' : (M_sec7 k : ℝ) ≤ (H.edgeSet.ncard : ℝ) := by rwa [hH_ncard']
    have hsqrt' : Real.sqrt (H.edgeSet.ncard : ℝ) < OMA.S_arxiv_2609_13666.spectralRadius H := by
      rwa [hH_ncard']
    have hquad' : (H.edgeSet.ncard : ℝ) - (k : ℝ) ^ 2 <
        OMA.S_arxiv_2609_13666.spectralRadius H ^ 2 -
          (k - 1 : ℝ) * OMA.S_arxiv_2609_13666.spectralRadius H := by
      rwa [hH_ncard']
    have hlight' : (H.edgeFinset.filter (fun e => Sym2.lift ⟨fun u v => 2 * x u * x v ≤
        0.45 / Real.sqrt (H.edgeSet.ncard : ℝ), fun _ _ => by dsimp; ring_nf⟩ e)).card ≤ k - 1 := by
      convert hlight_card
    exact section7_large_A_contra hk H hH_free hM7' hsqrt' hquad' C x hx_nn hx_pos hx_norm hx_eig
      hC_closed u0 hu0 hmax hlight'
  have hM6' : (M_sec6 k : ℝ) ≤ (H.edgeSet.ncard : ℝ) := by rwa [hH_ncard']
  have hsqrt' : Real.sqrt (H.edgeSet.ncard : ℝ) < OMA.S_arxiv_2609_13666.spectralRadius H := by
    rwa [hH_ncard']
  have hquad' : (H.edgeSet.ncard : ℝ) - (k : ℝ) ^ 2 <
      OMA.S_arxiv_2609_13666.spectralRadius H ^ 2 -
        (k - 1 : ℝ) * OMA.S_arxiv_2609_13666.spectralRadius H := by
    rwa [hH_ncard']
  obtain ⟨K, hK_card, hK_cov⟩ := section6_small_A hk H hH_free hM6' hsqrt' hquad' C x hx_nn hx_pos
    hx_eig hC_closed u0 hu0 hmax hA_le hout_edges
  by_cases hqq : q' = q
  · left
    refine ⟨K, hK_card, fun u v huv => ?_⟩
    have hsub : H.edgeFinset ⊆ G.edgeFinset := by
      intro e he
      induction e using Sym2.ind with
      | _ a b => exact G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr (hHG (H.mem_edgeSet.mp (H.mem_edgeFinset.mp he))))
    have hcard_eq : G.edgeFinset.card ≤ H.edgeFinset.card := by
      rw [card_edgeFinset_eq_ncard H, card_edgeFinset_eq_ncard G, hH_ncard', hG_ncard]
      dsimp only [h]
      rw [hqq]
    have heq : H.edgeFinset = G.edgeFinset := Finset.eq_of_subset_of_card_le hsub hcard_eq
    have heG : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr huv)
    rw [← heq] at heG
    exact hK_cov u v (H.mem_edgeSet.mp (H.mem_edgeFinset.mp heG))
  · right
    have hC_Sact : C ⊆ Finset.univ.filter (fun v => ∃ u : Fin n, H.Adj v u) := by
      intro v hvC
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hno
      push Not at hno
      have hrow0 : ((H.adjMatrix ℝ).mulVec x) v = 0 := by
        simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_eq_zero (fun u _ => ?_)
        simp [hno u]
      have hrow_pos : 0 < (rho • x) v := mul_pos hrho_pos ((hx_pos v).mpr hvC)
      have := congrFun hx_eig v
      linarith
    let S_act := Finset.univ.filter (fun v => ∃ u : Fin n, H.Adj v u)
    let n' := Fintype.card S_act
    let e : S_act ≃ Fin n' := Fintype.equivFin S_act
    let H_res : SimpleGraph (Fin n') := {
      Adj := fun a b => H.Adj (e.symm a).1 (e.symm b).1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => H.loopless.irrefl _ h⟩ }
    have hHres_deg : ∀ v : Fin n', ∃ u : Fin n', H_res.Adj v u := by
      intro v
      have hv_act : (e.symm v).1 ∈ S_act := (e.symm v).2
      obtain ⟨w, hvw⟩ := (Finset.mem_filter.mp hv_act).2
      have hw_act : w ∈ S_act := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e.symm v).1, hvw.symm⟩
      refine ⟨e ⟨w, hw_act⟩, ?_⟩
      dsimp only [H_res]
      rw [Equiv.symm_apply_apply]
      exact hvw
    let φ : Sym2 (Fin n') → Sym2 (Fin n) := Sym2.map (fun a : Fin n' => (e.symm a).1)
    have hφ_inj : Function.Injective φ := by
      intro s1 s2 hs
      induction s1 using Sym2.ind with
      | _ a1 b1 =>
        induction s2 using Sym2.ind with
        | _ a2 b2 =>
          simp only [φ, Sym2.map_mk, Sym2.eq_iff] at hs
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have ha : a1 = a2 := e.symm.injective (Subtype.ext h1)
            have hb : b1 = b2 := e.symm.injective (Subtype.ext h2)
            simp [ha, hb]
          · have ha : a1 = b2 := e.symm.injective (Subtype.ext h1)
            have hb : b1 = a2 := e.symm.injective (Subtype.ext h2)
            rw [ha, hb, Sym2.eq_swap]
    have himg_eq : H_res.edgeFinset.image φ = H.edgeFinset := by
      ext s
      induction s using Sym2.ind with
      | _ u v =>
        simp only [Finset.mem_image, H_res.mem_edgeFinset, H.mem_edgeFinset,
          H_res.mem_edgeSet, H.mem_edgeSet]
        constructor
        · rintro ⟨s', hs', hs_eq⟩
          induction s' using Sym2.ind with
          | _ a b =>
            simp only [φ, Sym2.map_mk, Sym2.eq_iff] at hs_eq
            rcases hs_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hs'
            · exact hs'.symm
        · intro huv
          have hu : u ∈ S_act := Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, huv⟩
          have hv : v ∈ S_act := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, huv.symm⟩
          refine ⟨s(e ⟨u, hu⟩, e ⟨v, hv⟩), ?_, ?_⟩
          · change H.Adj (e.symm (e ⟨u, hu⟩)).1 (e.symm (e ⟨v, hv⟩)).1
            simpa using huv
          · simp [φ, Sym2.map_mk]
    have hHres_edges : H_res.edgeSet.ncard = k.choose 2 + k * q' + r := by
      rw [← card_edgeFinset_eq_ncard H_res, ← Finset.card_image_of_injective H_res.edgeFinset hφ_inj,
        himg_eq, card_edgeFinset_eq_ncard H, hH_ncard']
    have hHres_free : IsWheelFree k H_res := by
      rintro ⟨ew, hew⟩
      apply hH_free
      let f_emb : Fin n' ↪ Fin n := ⟨fun a => (e.symm a).1, fun a b hab => e.symm.injective (Subtype.ext hab)⟩
      exact ⟨ew.trans f_emb, fun u v huv => hew u v huv⟩
    let K' : Finset (Fin n') := Finset.univ.filter (fun a => (e.symm a).1 ∈ K)
    have hK'_card : K'.card ≤ C_sec6 k := by
      have h1 : K'.card ≤ K.card := by
        refine Finset.card_le_card_of_injOn (fun a => (e.symm a).1) ?_ ?_
        · intro a ha; exact (Finset.mem_filter.mp ha).2
        · intro a _ b _ hab; exact e.symm.injective (Subtype.ext hab)
      exact h1.trans hK_card
    have hK'_cov : ∀ u v : Fin n', H_res.Adj u v → u ∈ K' ∨ v ∈ K' := by
      intro u v huv
      rcases hK_cov _ _ huv with hu | hv
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
    have hn'_pos : 0 < n' := by
      exact @Fintype.card_pos S_act _ ⟨⟨u0, hC_Sact hu0⟩⟩
    haveI : Nonempty (Fin n') := Fin.pos_iff_nonempty.mp hn'_pos
    let x' : Fin n' → ℝ := fun a => x (e.symm a).1
    have hx'_norm : ∑ a : Fin n', x' a ^ 2 = 1 := by
      have h1 : ∑ a : Fin n', x' a ^ 2 = ∑ v : S_act, x v.1 ^ 2 :=
        Fintype.sum_equiv e.symm (fun a => x (e.symm a).1 ^ 2) (fun v => x v.1 ^ 2) (fun _ => rfl)
      have h2 : ∑ v : S_act, x v.1 ^ 2 = ∑ v ∈ S_act, x v ^ 2 :=
        Finset.sum_coe_sort S_act (fun v => x v ^ 2)
      have h3 : ∑ v ∈ S_act, x v ^ 2 = ∑ v : Fin n, x v ^ 2 := by
        refine Finset.sum_subset (Finset.subset_univ S_act) (fun v _ hv_ns => ?_)
        have hv_nc : v ∉ C := fun hvC => hv_ns (hC_Sact hvC)
        have hv0 : x v = 0 := le_antisymm (by
          by_contra hpos
          push Not at hpos
          exact hv_nc ((hx_pos v).mp hpos)) (hx_nn v)
        simp [hv0]
      rw [h1, h2, h3, hx_norm]
    have hq_eq : x' ⬝ᵥ (H_res.adjMatrix ℝ).mulVec x' = x ⬝ᵥ (H.adjMatrix ℝ).mulVec x := by
      rw [quadForm_eq_sum_edgeFinset H_res x', quadForm_eq_sum_edgeFinset H x]
      have hterm : ∑ s ∈ H_res.edgeFinset, Sym2.lift ⟨fun a b => 2 * x' a * x' b, fun _ _ => by dsimp; ring⟩ s =
          ∑ s ∈ H_res.edgeFinset,
            Sym2.lift ⟨fun u v => 2 * x u * x v, fun _ _ => by dsimp; ring⟩ (φ s) := by
        refine Finset.sum_congr rfl (fun s _ => ?_)
        induction s using Sym2.ind with
        | _ a b => simp [φ, Sym2.map_mk, x']
      rw [hterm, ← Finset.sum_image (f := Sym2.lift ⟨fun u v => 2 * x u * x v, fun _ _ => by dsimp; ring⟩)
        (fun s1 _ s2 _ hs => hφ_inj hs), himg_eq]
    have hray_H : x ⬝ᵥ (H.adjMatrix ℝ).mulVec x = rho := by
      rw [hx_eig, dotProduct_smul, smul_eq_mul]
      have hdot1 : x ⬝ᵥ x = 1 := by simpa [dotProduct, sq] using hx_norm
      rw [hdot1, mul_one]
    have hrho_le_res : rho ≤ OMA.S_arxiv_2609_13666.spectralRadius H_res := by
      have h1 := dotProduct_le_spectralRadius_of_norm_one H_res x' hx'_norm
      linarith only [hq_eq, hray_H, h1]
    have hlam_lt_res : lam < OMA.S_arxiv_2609_13666.spectralRadius H_res := by
      have hsqrt_diff : 0 ≤ Real.sqrt (m : ℝ) - Real.sqrt (h : ℝ) :=
        sub_nonneg.mpr (Real.sqrt_le_sqrt (by exact_mod_cast hh_le_m))
      rw [if_neg hqq, hH_ncard'] at hH_spec_if
      change lam + (0.02 : ℝ) * (Real.sqrt (m : ℝ) - Real.sqrt (h : ℝ)) < rho at hH_spec_if
      have : lam < rho := by linarith only [hH_spec_if, hsqrt_diff]
      exact lt_of_lt_of_le this hrho_le_res
    exact ⟨q', n', H_res, hm1_le_h, hHres_edges, hHres_free, hHres_deg, ⟨K', hK'_card, hK'_cov⟩,
      hlam_lt_res⟩

end H1Proof

theorem OMA.solution : OMA.R_arxiv_2609_13666_R1.H1 := H1Proof.section5_main
