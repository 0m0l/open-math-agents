import OMAStatements.S_mo_53542

open OMA.S_mo_53542
open scoped symmDiff

namespace OMA.P_mo_53542

def rows {n : ℕ} (s : Finset (Fin n)) (i j : Fin n) : ℝ :=
  if i ∈ s then 1 else 0

lemma rect_bound {n : ℕ} (A : Fin n → Fin n → ℝ) (I J : Finset (Fin n)) :
    |∑ i ∈ I, ∑ j ∈ J, A i j| ≤ cutNorm A := by
  unfold cutNorm
  exact le_csSup (Finite.bddAbove_range _) ⟨(I,J), rfl⟩

lemma directed_bound {n : ℕ} {ε : ℝ} {s t : Finset (Fin n)}
    {B : Fin n → Fin n → ℝ}
    (hs : cutNorm (fun i j => rows s i j - B i j) ≤ ε)
    (ht : cutNorm (fun i j => rows t i j - B i j) ≤ ε) :
    ((s \ t).card : ℝ) * n ≤ 2 * ε := by
  have hs' := abs_le.mp ((rect_bound _ (s \ t) Finset.univ).trans hs)
  have ht' := abs_le.mp ((rect_bound _ (s \ t) Finset.univ).trans ht)
  have he : (∑ i ∈ s \ t, ∑ j : Fin n, rows s i j) = ((s \ t).card : ℝ) * n := by
    calc
      _ = ∑ i ∈ s \ t, (n : ℝ) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [rows, (Finset.mem_sdiff.mp hi).1]
      _ = _ := by simp
  have hz : (∑ i ∈ s \ t, ∑ j : Fin n, rows t i j) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [rows, (Finset.mem_sdiff.mp hi).2]
  simp only [Finset.sum_sub_distrib, he, hz] at hs' ht'
  linarith [hs'.2, ht'.1]

lemma diff_bound {n : ℕ} {ε : ℝ} {s t : Finset (Fin n)}
    {B : Fin n → Fin n → ℝ}
    (hs : cutNorm (fun i j => rows s i j - B i j) ≤ ε)
    (ht : cutNorm (fun i j => rows t i j - B i j) ≤ ε) :
    (s ∆ t).card ≤ ⌊4 * ε / (n : ℝ)⌋₊ := by
  by_cases hn : n = 0
  · subst n
    have h : (s ∆ t).card ≤ (Finset.univ : Finset (Fin 0)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    have h' : (s ∆ t).card ≤ 0 := by
      simpa only [Finset.card_univ, Fintype.card_fin] using h
    exact h'.trans (Nat.zero_le _)
  have hp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  apply Nat.le_floor
  apply (le_div_iff₀ hp).2
  have h₁ := directed_bound hs ht
  have h₂ := directed_bound ht hs
  have hd : Disjoint (s \ t) (t \ s) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).1
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hd, Nat.cast_add, add_mul]
  linarith

end OMA.P_mo_53542

open OMA.P_mo_53542

theorem OMA.solution : type_of% @OMA.S_mo_53542.main := by
  classical
  intro n ε S hS
  have h : ∀ s : Finset (Fin n), ∃ B ∈ S,
      cutNorm (fun i j => rows s i j - B i j) ≤ ε := by
    intro s
    apply hS (rows s)
    intro i j
    by_cases hi : i ∈ s <;> simp [rows, hi]
  choose f hf using h
  let r : (Fin n → Fin n → ℝ) → Finset (Fin n) :=
    fun B => if hB : ∃ s, f s = B then Classical.choose hB else ∅
  have hr (s : Finset (Fin n)) : f (r (f s)) = f s := by
    unfold r
    rw [dif_pos (show ∃ t, f t = f s from ⟨s, rfl⟩)]
    exact Classical.choose_spec (show ∃ t, f t = f s from ⟨s, rfl⟩)
  let k := ⌊4 * ε / (n : ℝ)⌋₊
  let U : Finset (Finset (Fin n)) :=
    (Finset.range (k+1)).biUnion (fun i => (Finset.univ : Finset (Fin n)).powersetCard i)
  have hU : U.card ≤ ∑ i ∈ Finset.range (k+1), n.choose i := by
    unfold U
    calc
      _ ≤ ∑ i ∈ Finset.range (k+1), ((Finset.univ : Finset (Fin n)).powersetCard i).card :=
        Finset.card_biUnion_le
      _ = _ := by simp [Finset.card_powersetCard]
  let g (s : Finset (Fin n)) := (f s, s ∆ r (f s))
  have hg : Set.MapsTo g
      ↑((Finset.univ : Finset (Fin n)).powerset) ↑(S ×ˢ U) := by
    intro s hs
    apply Finset.mem_product.mpr
    refine ⟨(hf s).1, ?_⟩
    have ht := (hf (r (f s))).2
    rw [hr s] at ht
    have hd := diff_bound (hf s).2 ht
    apply Finset.mem_biUnion.mpr
    refine ⟨(s ∆ r (f s)).card, Finset.mem_range.mpr (Nat.lt_succ_of_le hd), ?_⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩
  have hi : Set.InjOn g ↑((Finset.univ : Finset (Fin n)).powerset) := by
    intro s hs t ht he
    have he₁ : f s = f t := congrArg Prod.fst he
    have he₂ : s ∆ r (f s) = t ∆ r (f t) := congrArg Prod.snd he
    rw [he₁] at he₂
    exact symmDiff_left_injective _ he₂
  have hc := Finset.card_le_card_of_injOn g hg hi
  rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin, Finset.card_product] at hc
  exact hc.trans (Nat.mul_le_mul_left _ hU)
