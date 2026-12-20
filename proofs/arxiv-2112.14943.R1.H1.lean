import OMAReductions.R_arxiv_2112_14943_R1

-- Proof of OMA.R_arxiv_2112_14943_R1.H1 (reduction by @bigdegenenergy, PR #301162).
-- If F contains the pair of triples {012, 013} on four vertices, every F-free 3-uniform host has
-- each pair of vertices in at most one edge. Sending an edge to the pair left after deleting its
-- least vertex is then injective, so ex(n, F) ≤ C(n, 2), and the density is at most
-- C(n,2)/C(n,3) = 3/(n-2), which tends to 0.

namespace OMA.P_arxiv_2112_14943_R1_H1

open OMA.S_arxiv_2112_14943
open scoped Classical
open Filter

/-- The pair left after deleting the least vertex. -/
noncomputable def drop {n : ℕ} (e : Finset (Fin n)) : Finset (Fin n) :=
  if h : e.Nonempty then e.erase (e.min' h) else ∅

lemma drop_subset {n : ℕ} (e : Finset (Fin n)) : drop e ⊆ e := by
  unfold drop; split_ifs
  · exact Finset.erase_subset _ _
  · exact Finset.empty_subset _

lemma card_drop {n : ℕ} (e : Finset (Fin n)) (he : e.card = 3) : (drop e).card = 2 := by
  have hne : e.Nonempty := by rw [← Finset.card_pos]; omega
  unfold drop; rw [dif_pos hne, Finset.card_erase_of_mem (Finset.min'_mem e hne), he]

/-- Two different triples of a free host cannot share the pair `drop`. -/
lemma drop_injOn (F : Family) (hF : (⟨4, {{0, 1, 2}, {0, 1, 3}}⟩ : Σ m : ℕ, Finset (Finset (Fin m))) ∈ F)
    (n : ℕ) (E : Finset (Finset (Fin n))) (hE : ∀ e ∈ E, e.card = 3) (hfree : FamilyFree F n E) :
    Set.InjOn drop (E : Set (Finset (Fin n))) := by
  intro e₁ h₁ e₂ h₂ hd
  by_contra hne
  have c₁ := hE e₁ h₁; have c₂ := hE e₂ h₂
  obtain ⟨x, y, hxy, hpxy⟩ := Finset.card_eq_two.mp (card_drop e₁ c₁)
  have hs₁ : ({x, y} : Finset (Fin n)) ⊆ e₁ := hpxy ▸ drop_subset e₁
  have hs₂ : ({x, y} : Finset (Fin n)) ⊆ e₂ := (hd ▸ hpxy) ▸ drop_subset e₂
  obtain ⟨a, ha, rfl⟩ : ∃ a ∉ ({x, y} : Finset (Fin n)), insert a {x, y} = e₁ :=
    Finset.exists_eq_insert_iff.mpr ⟨hs₁, by rw [Finset.card_pair hxy, c₁]⟩
  obtain ⟨b, hb, rfl⟩ : ∃ b ∉ ({x, y} : Finset (Fin n)), insert b {x, y} = e₂ :=
    Finset.exists_eq_insert_iff.mpr ⟨hs₂, by rw [Finset.card_pair hxy, c₂]⟩
  have hab : a ≠ b := by rintro rfl; exact hne rfl
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hb
  have h₁' : insert a {x, y} ∈ E := h₁
  have h₂' : insert b {x, y} ∈ E := h₂
  let v : Fin 4 → Fin n := ![x, y, a, b]
  have hv : Function.Injective v := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [v] at hij ⊢ <;>
      first
        | exact hxy hij | exact hxy hij.symm | exact ha.1 hij | exact ha.1 hij.symm
        | exact ha.2 hij | exact ha.2 hij.symm | exact hb.1 hij | exact hb.1 hij.symm
        | exact hb.2 hij | exact hb.2 hij.symm | exact hab hij | exact hab hij.symm
  obtain ⟨e, he, hnot⟩ := hfree _ hF ⟨v, hv⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  have v0 : v 0 = x := rfl
  have v1 : v 1 = y := rfl
  have v2 : v 2 = a := rfl
  have v3 : v 3 = b := rfl
  rcases he with rfl | rfl
  · apply hnot
    convert h₁' using 2
    simp only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coeFn_mk, v0, v1, v2]
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> intro h <;> rcases h with h | h | h <;> simp only [h, true_or, or_true]
  · apply hnot
    convert h₂' using 2
    simp only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coeFn_mk, v0, v1, v3]
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> intro h <;> rcases h with h | h | h <;> simp only [h, true_or, or_true]

lemma exEdges_le (F : Family) (hF : (⟨4, {{0, 1, 2}, {0, 1, 3}}⟩ : Σ m : ℕ, Finset (Finset (Fin m))) ∈ F)
    (n : ℕ) : exEdges 3 F n ≤ n.choose 2 := by
  unfold exEdges
  apply Finset.sup_le
  intro E hE
  rw [Finset.mem_filter, Finset.mem_powerset] at hE
  obtain ⟨hsub, hfree⟩ := hE
  have hE3 : ∀ e ∈ E, e.card = 3 := fun e he => (Finset.mem_powersetCard.mp (hsub he)).2
  calc E.card ≤ ((Finset.univ : Finset (Fin n)).powersetCard 2).card := by
        apply Finset.card_le_card_of_injOn drop
        · intro e he
          exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_drop e (hE3 e he)⟩
        · exact drop_injOn F hF n E hE3 hfree
    _ = n.choose 2 := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma density_le (F : Family) (hF : (⟨4, {{0, 1, 2}, {0, 1, 3}}⟩ : Σ m : ℕ, Finset (Finset (Fin m))) ∈ F)
    (n : ℕ) (hn : 3 ≤ n) :
    (exEdges 3 F n : ℝ) / (n.choose 3 : ℝ) ≤ 3 / ((n : ℝ) - 2) := by
  have hc3 : 0 < (n.choose 3 : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have key : (n.choose 3 : ℝ) * 3 = (n.choose 2 : ℝ) * ((n : ℝ) - 2) := by
    have h := Nat.choose_succ_right_eq n 2
    have h2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    rw [← h2]; exact_mod_cast h
  rw [div_le_div_iff₀ hc3 hn2]
  have hle : (exEdges 3 F n : ℝ) ≤ (n.choose 2 : ℝ) := by exact_mod_cast exEdges_le F hF n
  nlinarith

theorem h1 : OMA.R_arxiv_2112_14943_R1.H1 := by
  intro F hF
  unfold turanDensity
  apply Tendsto.limsup_eq
  have hlim : Tendsto (fun n : ℕ => (3 : ℝ) / ((n : ℝ) - 2)) atTop (nhds 0) := by
    apply Tendsto.div_atTop tendsto_const_nhds
    exact tendsto_atTop_add_const_right atTop (-2) tendsto_natCast_atTop_atTop |>.congr
      (fun n => by ring)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall (fun n => by positivity)
  · filter_upwards [eventually_ge_atTop 3] with n hn
    exact density_le F hF n hn

end OMA.P_arxiv_2112_14943_R1_H1

theorem OMA.solution : OMA.R_arxiv_2112_14943_R1.H1 := OMA.P_arxiv_2112_14943_R1_H1.h1
