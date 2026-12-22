import OMAStatements.S_arxiv_2312_15956
import Mathlib

-- Credit: @dynamicwebpaige
/- Unconditional reduction for arxiv-2312.15956 (algebraicity of rainbow Turan densities
   for loopless multigraphs):
   1. When k < m, no rainbow copy exists because there are fewer colors than edges;
      taking all color graphs complete yields extremal value n.choose 2 and density 1.
   2. When m = 1 and 1 <= k, any nonempty color graph yields a rainbow copy for n >= v;
      hence the extremal value is 0 for all n >= v and density is 0.
   The remaining cases (2 <= m <= k) split into H1 (matchings and stars K_{1,m})
   and H2 (all other loopless multigraphs with 2 <= m <= k). -/

namespace OMA.R_arxiv_2312_15956_R1

open Filter
open scoped Topology

theorem exists_embedding_extending {v n : ℕ} (hvn : v ≤ n) (A : Finset (Fin v))
    (f : Fin v → Fin n) (hf : Set.InjOn f A) :
    ∃ place : Fin v ↪ Fin n, ∀ x ∈ A, place x = f x := by
  classical
  let B : Finset (Fin n) := A.image f
  have hBcard : B.card = A.card := Finset.card_image_of_injOn hf
  have hcompl : Aᶜ.card ≤ Bᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, Fintype.card_fin, Fintype.card_fin, hBcard]
    omega
  have hcard_le : Fintype.card {x : Fin v // x ∈ Aᶜ} ≤ Fintype.card {y : Fin n // y ∈ Bᶜ} := by
    rw [Fintype.card_coe, Fintype.card_coe]
    exact hcompl
  let eA : {x : Fin v // x ∈ Aᶜ} ≃ Fin (Fintype.card {x : Fin v // x ∈ Aᶜ}) :=
    Fintype.equivFin _
  let eB : {y : Fin n // y ∈ Bᶜ} ≃ Fin (Fintype.card {y : Fin n // y ∈ Bᶜ}) :=
    Fintype.equivFin _
  let g : {x : Fin v // x ∈ Aᶜ} ↪ {y : Fin n // y ∈ Bᶜ} :=
    eA.toEmbedding.trans ((Fin.castLEEmb hcard_le).trans eB.symm.toEmbedding)
  let placeFn : Fin v → Fin n := fun x =>
    if hx : x ∈ A then f x else (g ⟨x, Finset.mem_compl.mpr hx⟩).1
  refine ⟨⟨placeFn, ?_⟩, ?_⟩
  · intro x₁ x₂ heq
    dsimp [placeFn] at heq
    by_cases hx₁ : x₁ ∈ A <;> by_cases hx₂ : x₂ ∈ A
    · rw [dif_pos hx₁, dif_pos hx₂] at heq
      exact hf hx₁ hx₂ heq
    · rw [dif_pos hx₁, dif_neg hx₂] at heq
      have hmemB : f x₁ ∈ B := Finset.mem_image_of_mem f hx₁
      have hnotB : (g ⟨x₂, Finset.mem_compl.mpr hx₂⟩).1 ∉ B :=
        Finset.mem_compl.mp (g ⟨x₂, Finset.mem_compl.mpr hx₂⟩).2
      exact False.elim (hnotB (heq ▸ hmemB))
    · rw [dif_neg hx₁, dif_pos hx₂] at heq
      have hmemB : f x₂ ∈ B := Finset.mem_image_of_mem f hx₂
      have hnotB : (g ⟨x₁, Finset.mem_compl.mpr hx₁⟩).1 ∉ B :=
        Finset.mem_compl.mp (g ⟨x₁, Finset.mem_compl.mpr hx₁⟩).2
      exact False.elim (hnotB (heq.symm ▸ hmemB))
    · rw [dif_neg hx₁, dif_neg hx₂] at heq
      have hsub : g ⟨x₁, Finset.mem_compl.mpr hx₁⟩ = g ⟨x₂, Finset.mem_compl.mpr hx₂⟩ :=
        Subtype.ext heq
      exact congrArg Subtype.val (g.injective hsub)
  · intro x hx
    change placeFn x = f x
    exact dif_pos hx

theorem edgeSet_ncard_top (n : ℕ) :
    ((⊤ : SimpleGraph (Fin n)).edgeSet).ncard = n.choose 2 := by
  classical
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

theorem edgeSet_ncard_le_choose_two {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.edgeSet.ncard ≤ n.choose 2 := by
  classical
  rw [← edgeSet_ncard_top n]
  exact Set.ncard_le_ncard (SimpleGraph.edgeSet_mono le_top) (Set.toFinite _)

theorem bddAbove_rainbow_set {v m k n : ℕ} (hk : 0 < k) (left right : Fin m → Fin v) :
    BddAbove {d : ℕ | ∃ G : Fin k → SimpleGraph (Fin n),
      ¬ (∃ (place : Fin v ↪ Fin n) (color : Fin m ↪ Fin k),
          ∀ e, (G (color e)).Adj (place (left e)) (place (right e))) ∧
      ∀ i, d ≤ (G i).edgeSet.ncard} := by
  refine ⟨n.choose 2, ?_⟩
  rintro d ⟨G, -, hle⟩
  exact (hle ⟨0, hk⟩).trans (edgeSet_ncard_le_choose_two (G ⟨0, hk⟩))

theorem zero_mem_rainbow_set {v m k n : ℕ} (hm : 0 < m) (left right : Fin m → Fin v) :
    (0 : ℕ) ∈ {d : ℕ | ∃ G : Fin k → SimpleGraph (Fin n),
      ¬ (∃ (place : Fin v ↪ Fin n) (color : Fin m ↪ Fin k),
          ∀ e, (G (color e)).Adj (place (left e)) (place (right e))) ∧
      ∀ i, d ≤ (G i).edgeSet.ncard} := by
  refine ⟨fun _ => ⊥, ?_, fun _ => Nat.zero_le _⟩
  rintro ⟨place, color, hadj⟩
  exact hadj ⟨0, hm⟩

theorem case_lt_colors {v m : ℕ} (left right : Fin m → Fin v)
    (k : ℕ) (hk : 0 < k) (hkm : k < m) :
    ∃ density : ℝ, IsAlgebraic ℚ density ∧
      Tendsto
        (fun n : ℕ =>
          ((sSup {d : ℕ | ∃ G : Fin k → SimpleGraph (Fin n),
            ¬ (∃ (place : Fin v ↪ Fin n) (color : Fin m ↪ Fin k),
                ∀ e, (G (color e)).Adj (place (left e)) (place (right e))) ∧
            ∀ i, d ≤ (G i).edgeSet.ncard} : ℕ) : ℝ) / n.choose 2)
        atTop (𝓝 density) := by
  refine ⟨1, isAlgebraic_one, ?_⟩
  have hval : ∀ n : ℕ,
      sSup {d : ℕ | ∃ G : Fin k → SimpleGraph (Fin n),
        ¬ (∃ (place : Fin v ↪ Fin n) (color : Fin m ↪ Fin k),
            ∀ e, (G (color e)).Adj (place (left e)) (place (right e))) ∧
        ∀ i, d ≤ (G i).edgeSet.ncard} = n.choose 2 := by
    intro n
    apply le_antisymm
    · apply csSup_le
      · refine ⟨0, fun _ => ⊥, ?_, fun _ => Nat.zero_le _⟩
        rintro ⟨_, color, -⟩
        have hle := Fintype.card_le_of_injective color color.injective
        simp only [Fintype.card_fin] at hle
        omega
      · rintro d ⟨G, -, hle⟩
        exact (hle ⟨0, hk⟩).trans (edgeSet_ncard_le_choose_two (G ⟨0, hk⟩))
    · apply le_csSup (bddAbove_rainbow_set hk left right)
      refine ⟨fun _ => ⊤, ?_, fun _ => le_of_eq (edgeSet_ncard_top n).symm⟩
      rintro ⟨_, color, -⟩
      have hle := Fintype.card_le_of_injective color color.injective
      simp only [Fintype.card_fin] at hle
      omega
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [hval n]
  have hpos : (0 : ℝ) < (n.choose 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos hn
  exact (div_self (ne_of_gt hpos)).symm

theorem case_single_edge {v : ℕ} (left right : Fin 1 → Fin v)
    (hloop : ∀ e, left e ≠ right e) (k : ℕ) (hk : 0 < k) :
    ∃ density : ℝ, IsAlgebraic ℚ density ∧
      Tendsto
        (fun n : ℕ =>
          ((sSup {d : ℕ | ∃ G : Fin k → SimpleGraph (Fin n),
            ¬ (∃ (place : Fin v ↪ Fin n) (color : Fin 1 ↪ Fin k),
                ∀ e, (G (color e)).Adj (place (left e)) (place (right e))) ∧
            ∀ i, d ≤ (G i).edgeSet.ncard} : ℕ) : ℝ) / n.choose 2)
        atTop (𝓝 density) := by
  refine ⟨0, isAlgebraic_zero, ?_⟩
  have hval : ∀ n : ℕ, v ≤ n →
      sSup {d : ℕ | ∃ G : Fin k → SimpleGraph (Fin n),
        ¬ (∃ (place : Fin v ↪ Fin n) (color : Fin 1 ↪ Fin k),
            ∀ e, (G (color e)).Adj (place (left e)) (place (right e))) ∧
        ∀ i, d ≤ (G i).edgeSet.ncard} = 0 := by
    intro n hvn
    apply Nat.eq_zero_of_le_zero
    apply csSup_le ⟨0, zero_mem_rainbow_set Nat.one_pos left right⟩
    rintro d ⟨G, hfree, hle⟩
    have h0 : (G ⟨0, hk⟩).edgeSet.ncard = 0 := by
      by_contra hne
      have hnonempty : (G ⟨0, hk⟩).edgeSet.Nonempty := Set.nonempty_of_ncard_ne_zero hne
      obtain ⟨e, he⟩ := hnonempty
      revert he
      refine Sym2.ind ?_ e
      intro a b hab
      have hadj : (G ⟨0, hk⟩).Adj a b := hab
      have hab_ne : a ≠ b := (G ⟨0, hk⟩).ne_of_adj hadj
      let A : Finset (Fin v) := {left 0, right 0}
      let f : Fin v → Fin n := fun x => if x = left 0 then a else b
      have hfinj : Set.InjOn f A := by
        intro x₁ hx₁ x₂ hx₂ heq
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff, A] at hx₁ hx₂
        rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl
        · rfl
        · exfalso
          simp only [f, ↓reduceIte, Ne.symm (hloop 0)] at heq
          exact hab_ne heq
        · exfalso
          simp only [f, ↓reduceIte, Ne.symm (hloop 0)] at heq
          exact hab_ne heq.symm
        · rfl
      obtain ⟨place, hplace⟩ := exists_embedding_extending hvn A f hfinj
      have hpl : place (left 0) = a := by
        rw [hplace (left 0) (by simp [A])]
        simp [f]
      have hpr : place (right 0) = b := by
        rw [hplace (right 0) (by simp [A])]
        simp [f, Ne.symm (hloop 0)]
      let color : Fin 1 ↪ Fin k := ⟨fun _ => ⟨0, hk⟩, fun x y _ => Subsingleton.elim x y⟩
      apply hfree
      refine ⟨place, color, fun e => ?_⟩
      have he0 : e = 0 := Subsingleton.elim e 0
      subst he0
      change (G ⟨0, hk⟩).Adj (place (left 0)) (place (right 0))
      rw [hpl, hpr]
      exact hadj
    exact (hle ⟨0, hk⟩).trans h0.le
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop v] with n hn
  rw [hval n hn]
  simp

def H1 : Prop :=
  ∀ {v m : ℕ} (left right : Fin m → Fin v),
    2 ≤ m → (∀ e, left e ≠ right e) →
    ∀ k : ℕ, m ≤ k →
      ((∀ e₁ e₂ : Fin m, e₁ ≠ e₂ →
          left e₁ ≠ left e₂ ∧ left e₁ ≠ right e₂ ∧ right e₁ ≠ left e₂ ∧ right e₁ ≠ right e₂) ∨
        (∃ (c : Fin v) (leaf : Fin m ↪ Fin v),
          (∀ e, leaf e ≠ c) ∧
          ∀ e, (left e = c ∧ right e = leaf e) ∨ (right e = c ∧ left e = leaf e))) →
      ∃ density : ℝ, IsAlgebraic ℚ density ∧
        Filter.Tendsto
          (fun n : ℕ =>
            ((sSup {d : ℕ | ∃ G : Fin k → SimpleGraph (Fin n),
              ¬ (∃ (place : Fin v ↪ Fin n) (color : Fin m ↪ Fin k),
                  ∀ e, (G (color e)).Adj (place (left e)) (place (right e))) ∧
              ∀ i, d ≤ (G i).edgeSet.ncard} : ℕ) : ℝ) / n.choose 2)
          Filter.atTop (nhds density)

def H2 : Prop :=
  ∀ {v m : ℕ} (left right : Fin m → Fin v),
    2 ≤ m → (∀ e, left e ≠ right e) →
    ∀ k : ℕ, m ≤ k →
      ¬ ((∀ e₁ e₂ : Fin m, e₁ ≠ e₂ →
          left e₁ ≠ left e₂ ∧ left e₁ ≠ right e₂ ∧ right e₁ ≠ left e₂ ∧ right e₁ ≠ right e₂) ∨
        (∃ (c : Fin v) (leaf : Fin m ↪ Fin v),
          (∀ e, leaf e ≠ c) ∧
          ∀ e, (left e = c ∧ right e = leaf e) ∨ (right e = c ∧ left e = leaf e))) →
      ∃ density : ℝ, IsAlgebraic ℚ density ∧
        Filter.Tendsto
          (fun n : ℕ =>
            ((sSup {d : ℕ | ∃ G : Fin k → SimpleGraph (Fin n),
              ¬ (∃ (place : Fin v ↪ Fin n) (color : Fin m ↪ Fin k),
                  ∀ e, (G (color e)).Adj (place (left e)) (place (right e))) ∧
              ∀ i, d ≤ (G i).edgeSet.ncard} : ℕ) : ℝ) / n.choose 2)
          Filter.atTop (nhds density)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2312_15956.main := by
  intro h1 h2 v m left right hm hloop k hk
  by_cases hkm : k < m
  · exact case_lt_colors left right k hk hkm
  · by_cases hm1 : m = 1
    · subst hm1
      exact case_single_edge left right hloop k hk
    · have hm2 : 2 ≤ m := by omega
      have hmk : m ≤ k := by omega
      by_cases hms :
          (∀ e₁ e₂ : Fin m, e₁ ≠ e₂ →
            left e₁ ≠ left e₂ ∧ left e₁ ≠ right e₂ ∧ right e₁ ≠ left e₂ ∧ right e₁ ≠ right e₂) ∨
          (∃ (c : Fin v) (leaf : Fin m ↪ Fin v),
            (∀ e, leaf e ≠ c) ∧
            ∀ e, (left e = c ∧ right e = leaf e) ∨ (right e = c ∧ left e = leaf e))
      · exact h1 left right hm2 hloop k hmk hms
      · exact h2 left right hm2 hloop k hmk hms

end OMA.R_arxiv_2312_15956_R1
