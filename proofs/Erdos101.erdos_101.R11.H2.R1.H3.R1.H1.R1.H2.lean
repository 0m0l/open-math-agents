import OMAReductions.R_Erdos101_erdos_101_R11_H2_R1_H3_R1_H1_R1

-- Credit: @NathanNT
open Finset

-- For a fixed vertex, distinct incident edges have disjoint remainders.
private lemma degree_bound {α : Type} [DecidableEq α] (Z : Finset α)
    (Q : Finset (Finset α)) (x : α)
    (edges : ∀ F ∈ Q, F ⊆ Z ∧ F.card = 4)
    (linear : ∀ F ∈ Q, ∀ G ∈ Q, ∀ u ∈ F, ∀ v ∈ F, u ≠ v → u ∈ G → v ∈ G → F = G) :
    (Q.filter (fun F => x ∈ F)).card ≤ Z.card := by
  classical
  have pick (F : Finset α) : ∃ y : α, F ∈ Q → x ∈ F → y ∈ F ∧ x ≠ y := by
    by_cases h : F ∈ Q ∧ x ∈ F
    · have hp : (F.erase x).Nonempty := by
        rw [← card_pos,card_erase_of_mem h.2,(edges F h.1).2]
        decide
      obtain ⟨y,hy⟩ := hp
      obtain ⟨hne,hy⟩ := mem_erase.mp hy
      exact ⟨y,fun _ _ => ⟨hy,hne.symm⟩⟩
    exact ⟨x,fun hF hx => (h ⟨hF,hx⟩).elim⟩
  choose v hv using pick
  apply card_le_card_of_injOn v
  · intro F hF
    obtain ⟨hf,hx⟩ := mem_filter.mp hF
    exact (edges F hf).1 (hv F hf hx).1
  intro F hF G hG heq
  obtain ⟨hf,hx⟩ := mem_filter.mp hF
  obtain ⟨hg,hy⟩ := mem_filter.mp hG
  obtain ⟨hz,hne⟩ := hv F hf hx
  exact linear F hf G hg x hx (v F) hz hne hy (heq.symm ▸ (hv G hg hy).1)

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R11_H2_R1_H3_R1_H1_R1.H2 := by
  classical
  intro η hη
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / (η / 8) ^ 4)
  refine ⟨N,?_⟩
  intro α inst Z Q hn edges linear deg S hS hs
  have small : (S.card : ℝ) ≤ η / 8 * Z.card := by
    have h : 1 ≤ (Z.card : ℝ) * (η/8)^4 :=
      (div_le_iff₀ (by positivity)).mp (hN.le.trans (by exact_mod_cast hn))
    apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (by positivity)
    calc
      _ ≤ (Z.card : ℝ) ^ 3 := by exact_mod_cast hs
      _ ≤ (Z.card : ℝ) ^ 3 * (Z.card * (η/8)^4) :=
        le_mul_of_one_le_right (by positivity) h
      _ = _ := by ring
  -- Sum the lower degree bounds, counting every edge four times.
  have many : (Z.card : ℝ) * (η * Z.card) ≤ Q.card * (4 : ℝ) := by
    calc
      _ = ∑ _x ∈ Z, η * Z.card := by simp
      _ ≤ ∑ x ∈ Z, ((Q.filter (fun F => x ∈ F)).card : ℝ) := sum_le_sum deg
      _ = ∑ _F ∈ Q, (4 : ℝ) := by
        simp only [← sum_boole]
        rw [sum_comm]
        apply sum_congr rfl
        intro F hF
        rw [sum_boole]
        have h : Z.filter (fun x => x ∈ F) = F := by
          ext x
          exact mem_filter.trans ⟨And.right,fun h => ⟨(edges F hF).1 h,h⟩⟩
        rw [h,(edges F hF).2]
        norm_num
      _ = _ := by simp
  let G := Q.filter (fun F => Disjoint F S)
  have cover : Q ⊆ G ∪ S.biUnion (fun x => Q.filter fun F => x ∈ F) := by
    intro F hF
    by_cases hd : Disjoint F S
    · exact mem_union_left _ (mem_filter.mpr ⟨hF,hd⟩)
    obtain ⟨x,hx,hxs⟩ := not_disjoint_iff.mp hd
    exact mem_union_right _ (mem_biUnion.mpr ⟨x,hxs,mem_filter.mpr ⟨hF,hx⟩⟩)
  have count : Q.card ≤ G.card + S.card * Z.card := by
    refine (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    exact card_biUnion_le.trans ((sum_le_sum
      (fun x _ => degree_bound Z Q x edges linear)).trans_eq (by simp))
  have loss : (S.card : ℝ) * Z.card ≤ Q.card / 2 := by
    linarith [mul_le_mul_of_nonneg_right small (show (0 : ℝ) ≤ Z.card by positivity)]
  have hc : (Q.card : ℝ) ≤ G.card + (S.card : ℝ) * Z.card := by exact_mod_cast count
  change Q.card ≤ 2 * G.card
  exact_mod_cast (show (Q.card : ℝ) ≤ 2 * G.card by linarith)
