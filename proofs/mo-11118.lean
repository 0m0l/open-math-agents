import OMAStatements.S_mo_11118
import Mathlib

namespace OMAPort11118

open OMA.S_mo_11118

/-- The non-diagonal pairs. -/
def UU (n : ℕ) : Finset (Sym2 (Fin n)) :=
  (Finset.univ : Finset (Sym2 (Fin n))).filter (fun e => ¬ e.IsDiag)

theorem mem_UU {n : ℕ} (e : Sym2 (Fin n)) : e ∈ UU n ↔ ¬ e.IsDiag := by simp [UU]

theorem G_eq (n M : ℕ) : graphsWithEdges n M = (UU n).powersetCard M := rfl

theorem card_UU_le (n : ℕ) : (UU n).card ≤ n ^ 2 := by
  classical
  have h : UU n ⊆ (Finset.univ : Finset (Fin n × Fin n)).image (fun p => s(p.1, p.2)) := by
    intro e _
    induction e using Sym2.ind with
    | _ a b => exact Finset.mem_image.2 ⟨(a, b), Finset.mem_univ _, rfl⟩
  calc (UU n).card ≤ _ := Finset.card_le_card h
    _ ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_image_le
    _ = n ^ 2 := by simp [sq]

/-- Triangle-free edge sets with `M` edges. -/
noncomputable def A (n M : ℕ) : Finset (Finset (Sym2 (Fin n))) := by
  classical exact (graphsWithEdges n M).filter (fun E => ¬ HasClique 3 E)

theorem mem_A {n M : ℕ} (E : Finset (Sym2 (Fin n))) :
    E ∈ A n M ↔ (E ⊆ UU n ∧ E.card = M) ∧ ¬ HasClique 3 E := by
  classical
  unfold A
  rw [Finset.mem_filter, G_eq, Finset.mem_powersetCard]

theorem clique_mono {n : ℕ} {E E' : Finset (Sym2 (Fin n))} (h : E ⊆ E') (hc : HasClique 3 E) :
    HasClique 3 E' := by
  obtain ⟨S, hS, hall⟩ := hc
  exact ⟨S, hS, fun u hu v hv huv => h (hall u hu v hv huv)⟩

theorem tri {n : ℕ} (E : Finset (Sym2 (Fin n))) (a b c : Fin n) (hab : s(a, b) ∈ E)
    (hac : s(a, c) ∈ E) (hbc : s(b, c) ∈ E) (nab : a ≠ b) (nac : a ≠ c) (nbc : b ≠ c) :
    HasClique 3 E := by
  classical
  refine ⟨{a, b, c}, Finset.card_eq_three.2 ⟨a, b, c, nab, nac, nbc, rfl⟩, ?_⟩
  intro u hu x hx hne
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hx
  have hba : s(b, a) ∈ E := by rw [Sym2.eq_swap]; exact hab
  have hca : s(c, a) ∈ E := by rw [Sym2.eq_swap]; exact hac
  have hcb : s(c, b) ∈ E := by rw [Sym2.eq_swap]; exact hbc
  rcases hu with rfl | rfl | rfl <;> rcases hx with rfl | rfl | rfl <;>
    first | exact absurd rfl hne | assumption

/-- A triangle-free graph with at least `n * D` edges has `D - 1` non-edges, each of which
closes a triangle. -/
theorem key (n D M : ℕ) (hn : 0 < n) (hD : 1 ≤ D) (hM : n * D ≤ M)
    (E : Finset (Sym2 (Fin n))) (hE : E ∈ A n M) :
    ∃ B : Finset (Sym2 (Fin n)), D - 1 ≤ B.card ∧
      ∀ e ∈ B, e ∈ UU n ∧ e ∉ E ∧ HasClique 3 (insert e E) := by
  classical
  rw [mem_A] at hE
  obtain ⟨⟨hEU, hEc⟩, hfree⟩ := hE
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨v, _, hv⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := E) (t := (Finset.univ : Finset (Fin n))) (f := fun e => (Quot.out e).1) (n := D)
    (fun e _ => Finset.mem_univ _) Finset.univ_nonempty (by simpa [hEc] using hM)
  set W : Finset (Fin n) := Finset.univ.filter (fun w => s(v, w) ∈ E) with hW
  have hWmem : ∀ w, w ∈ W ↔ s(v, w) ∈ E := fun w => by simp [hW]
  have hsub : E.filter (fun e => (Quot.out e).1 = v) ⊆ W.image (fun w => s(v, w)) := by
    intro e he
    rw [Finset.mem_filter] at he
    have hve : v ∈ e := by
      rw [← he.2]
      exact Sym2.out_fst_mem e
    obtain ⟨w, rfl⟩ := hve
    exact Finset.mem_image.2 ⟨w, (hWmem w).2 he.1, rfl⟩
  have hWcard : D ≤ W.card :=
    hv.trans ((Finset.card_le_card hsub).trans Finset.card_image_le)
  have hWne : W.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨w₀, hw₀⟩ := hWne
  have hnd : ∀ w ∈ W, v ≠ w := by
    intro w hw hvw
    have h1 := hEU ((hWmem w).1 hw)
    rw [mem_UU] at h1
    exact h1 (Sym2.mk_isDiag_iff.2 hvw)
  refine ⟨(W.erase w₀).image (fun w => s(w₀, w)), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (fun a b hab => Sym2.congr_right.1 hab),
      Finset.card_erase_of_mem hw₀]
    omega
  · intro e he
    rw [Finset.mem_image] at he
    obtain ⟨w, hw, rfl⟩ := he
    rw [Finset.mem_erase] at hw
    obtain ⟨hne, hwW⟩ := hw
    have h0 : s(v, w₀) ∈ E := (hWmem w₀).1 hw₀
    have h1 : s(v, w) ∈ E := (hWmem w).1 hwW
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_UU, Sym2.mk_isDiag_iff]
      exact fun h => hne h.symm
    · intro hin
      exact hfree (tri E v w₀ w h0 h1 hin (hnd w₀ hw₀) (hnd w hwW) (fun h => hne h.symm))
    · exact tri _ v w₀ w (Finset.mem_insert_of_mem h0) (Finset.mem_insert_of_mem h1)
        (Finset.mem_insert_self _ _) (hnd w₀ hw₀) (hnd w hwW) (fun h => hne h.symm)

/-- Number of non-diagonal pairs. -/
def N (n : ℕ) : ℕ := (UU n).card

theorem below (n D M : ℕ) (hn : 0 < n) (hD : 1 ≤ D) (hM : n * D ≤ M)
    (E : Finset (Sym2 (Fin n))) (hE : E ∈ A n M) :
    M + (D - 1) ≤ N n ∧
    ∀ T : Finset (Finset (Sym2 (Fin n))), (∀ E' ∈ T, E' ∈ A n (M + 1) ∧ E ⊆ E') →
      T.card ≤ N n - M - (D - 1) := by
  classical
  obtain ⟨B, hBc, hB⟩ := key n D M hn hD hM E hE
  have hE' := (mem_A E).1 hE
  obtain ⟨⟨hEU, hEc⟩, hfree⟩ := hE'
  have hdisj : Disjoint E B := by
    rw [Finset.disjoint_left]
    intro e he heB
    exact (hB e heB).2.1 he
  have hBU : B ⊆ UU n := fun e he => (hB e he).1
  have hunion : (E ∪ B).card = M + B.card := by
    rw [Finset.card_union_of_disjoint hdisj, hEc]
  have hle : M + B.card ≤ N n := by
    rw [← hunion]
    exact Finset.card_le_card (Finset.union_subset hEU hBU)
  refine ⟨by omega, ?_⟩
  intro T hT
  have hTsub : T ⊆ (UU n \ (E ∪ B)).image (fun e => insert e E) := by
    intro E' hE'T
    obtain ⟨hA, hsub⟩ := hT E' hE'T
    rw [mem_A] at hA
    obtain ⟨⟨hU', hc'⟩, hfree'⟩ := hA
    have h1 : (E' \ E).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, hc', hEc]
      omega
    obtain ⟨e, he⟩ := Finset.card_eq_one.1 h1
    have heE' : e ∈ E' \ E := by rw [he]; exact Finset.mem_singleton_self e
    rw [Finset.mem_sdiff] at heE'
    have hins : insert e E = E' := by
      rw [← Finset.sdiff_union_of_subset hsub, he]
      rfl
    rw [Finset.mem_image]
    refine ⟨e, ?_, hins⟩
    rw [Finset.mem_sdiff, Finset.mem_union]
    refine ⟨hU' heE'.1, ?_⟩
    rintro (h | h)
    · exact heE'.2 h
    · apply hfree'
      rw [← hins]
      exact (hB e h).2.2
  have hcard : (UU n \ (E ∪ B)).card = N n - (M + B.card) := by
    rw [Finset.card_sdiff_of_subset (Finset.union_subset hEU hBU), hunion]
    rfl
  calc T.card ≤ _ := Finset.card_le_card hTsub
    _ ≤ (UU n \ (E ∪ B)).card := Finset.card_image_le
    _ ≤ N n - M - (D - 1) := by rw [hcard]; omega

theorem above (n M : ℕ) (E' : Finset (Sym2 (Fin n))) (hE' : E' ∈ A n (M + 1)) :
    ∃ T : Finset (Finset (Sym2 (Fin n))), T.card = M + 1 ∧ ∀ E ∈ T, E ∈ A n M ∧ E ⊆ E' := by
  classical
  rw [mem_A] at hE'
  obtain ⟨⟨hU', hc'⟩, hfree'⟩ := hE'
  refine ⟨E'.image (fun e => E'.erase e), ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, hc']
    intro a ha b hb hab
    by_contra hne
    have h1 : a ∈ E'.erase b := Finset.mem_erase.2 ⟨hne, ha⟩
    have h2 : E'.erase a = E'.erase b := hab
    rw [← h2] at h1
    exact Finset.notMem_erase a E' h1
  · intro E hE
    rw [Finset.mem_image] at hE
    obtain ⟨e, he, rfl⟩ := hE
    refine ⟨?_, Finset.erase_subset _ _⟩
    rw [mem_A]
    refine ⟨⟨(Finset.erase_subset _ _).trans hU', ?_⟩, ?_⟩
    · rw [Finset.card_erase_of_mem he, hc']
      rfl
    · exact fun h => hfree' (clique_mono (Finset.erase_subset _ _) h)

theorem count (n D M : ℕ) (hn : 0 < n) (hD : 1 ≤ D) (hM : n * D ≤ M) :
    (A n (M + 1)).card * (M + 1) ≤ (A n M).card * (N n - M - (D - 1)) := by
  classical
  apply Finset.card_mul_le_card_mul (fun E' E => E ⊆ E')
  · intro E' hE'
    obtain ⟨T, hTc, hT⟩ := above n M E' hE'
    rw [← hTc]
    apply Finset.card_le_card
    intro E hE
    rw [Finset.mem_bipartiteAbove]
    exact hT E hE
  · intro E hE
    apply (below n D M hn hD hM E hE).2
    intro E' hE'
    rw [Finset.mem_bipartiteBelow] at hE'
    exact hE'

/-- Probability of being triangle-free. -/
noncomputable def P (n M : ℕ) : ℝ := ((A n M).card : ℝ) / ((N n).choose M : ℝ)

theorem card_G (n M : ℕ) : (graphsWithEdges n M).card = (N n).choose M := by
  rw [G_eq, Finset.card_powersetCard]
  rfl

theorem card_A_le (n M : ℕ) : (A n M).card ≤ (N n).choose M := by
  classical
  rw [← card_G]
  apply Finset.card_le_card
  intro E hE
  rw [mem_A] at hE
  rw [G_eq, Finset.mem_powersetCard]
  exact hE.1

theorem P_nonneg (n M : ℕ) : 0 ≤ P n M := by
  unfold P
  positivity

theorem P_le_one (n M : ℕ) : P n M ≤ 1 := by
  unfold P
  apply div_le_one_of_le₀
  · exact_mod_cast card_A_le n M
  · positivity

theorem step (n D M : ℕ) (hn : 0 < n) (hD : 1 ≤ D) (hM : n * D ≤ M) (hMN : M + 1 ≤ N n) :
    P n (M + 1) ≤ P n M * (1 - ((D : ℝ) - 1) / (n : ℝ) ^ 2) := by
  have hc := count n D M hn hD hM
  have hg : (0 : ℝ) < ((N n).choose M : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hg' : (0 : ℝ) < ((N n).choose (M + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos hMN
  rcases Nat.eq_zero_or_pos (A n M).card with h0 | hpos
  · rw [h0, zero_mul] at hc
    have h1 : (A n (M + 1)).card = 0 := by
      rcases Nat.mul_eq_zero.1 (Nat.le_zero.1 hc) with h | h
      · exact h
      · omega
    unfold P
    rw [h0, h1]
    simp
  · obtain ⟨E, hE⟩ := Finset.card_pos.1 hpos
    have hb := (below n D M hn hD hM E hE).1
    have hNn : ((N n : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast card_UU_le n
    have hx : (0 : ℝ) < (N n : ℝ) - M := by
      have : ((M + 1 : ℕ) : ℝ) ≤ (N n : ℝ) := by exact_mod_cast hMN
      push_cast at this
      linarith
    have hK : (0 : ℝ) ≤ (D : ℝ) - 1 := by
      have : ((1 : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      push_cast at this
      linarith
    have h1 : ((A n (M + 1)).card : ℝ) * ((M : ℝ) + 1) ≤
        ((A n M).card : ℝ) * ((N n : ℝ) - M - ((D : ℝ) - 1)) := by
      have h := hc
      have e : ((N n - M - (D - 1) : ℕ) : ℝ) = (N n : ℝ) - M - ((D : ℝ) - 1) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub hD]
        simp
      rw [← e]
      exact_mod_cast h
    have h2 : ((N n).choose (M + 1) : ℝ) * ((M : ℝ) + 1) =
        ((N n).choose M : ℝ) * ((N n : ℝ) - M) := by
      have h := Nat.choose_succ_right_eq (N n) M
      have e : ((N n - M : ℕ) : ℝ) = (N n : ℝ) - M := Nat.cast_sub (by omega)
      rw [← e]
      exact_mod_cast h
    have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have h3 : (N n : ℝ) - M - ((D : ℝ) - 1) ≤
        (1 - ((D : ℝ) - 1) / (n : ℝ) ^ 2) * ((N n : ℝ) - M) := by
      have h4 : ((D : ℝ) - 1) / (n : ℝ) ^ 2 * ((N n : ℝ) - M) ≤ (D : ℝ) - 1 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hn2]
        have : (N n : ℝ) - M ≤ (n : ℝ) ^ 2 := by
          have : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
          linarith
        exact mul_le_mul_of_nonneg_left this hK
      linarith
    have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    unfold P
    have e1 : ((A n (M + 1)).card : ℝ) / ((N n).choose (M + 1) : ℝ) =
        (((A n (M + 1)).card : ℝ) * ((M : ℝ) + 1)) /
          (((N n).choose M : ℝ) * ((N n : ℝ) - M)) := by
      rw [← h2]
      field_simp
    rw [e1, div_le_iff₀ (mul_pos hg hx)]
    calc ((A n (M + 1)).card : ℝ) * ((M : ℝ) + 1)
        ≤ ((A n M).card : ℝ) * ((N n : ℝ) - M - ((D : ℝ) - 1)) := h1
      _ ≤ ((A n M).card : ℝ) * ((1 - ((D : ℝ) - 1) / (n : ℝ) ^ 2) * ((N n : ℝ) - M)) :=
          mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
      _ = ((A n M).card : ℝ) / ((N n).choose M : ℝ) * (1 - ((D : ℝ) - 1) / (n : ℝ) ^ 2) *
            (((N n).choose M : ℝ) * ((N n : ℝ) - M)) := by
          field_simp

theorem chain (n D M0 : ℕ) (hn : 0 < n) (hD : 1 ≤ D) (h0 : n * D ≤ M0)
    (hρ : (D : ℝ) - 1 ≤ (n : ℝ) ^ 2) :
    ∀ j : ℕ, M0 + j ≤ N n → P n (M0 + j) ≤ (1 - ((D : ℝ) - 1) / (n : ℝ) ^ 2) ^ j := by
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hρ0 : (0 : ℝ) ≤ 1 - ((D : ℝ) - 1) / (n : ℝ) ^ 2 := by
    rw [sub_nonneg, div_le_one hn2]
    exact hρ
  intro j
  induction j with
  | zero => intro _; simpa using P_le_one n M0
  | succ j ih =>
    intro hj
    have h1 := step n D (M0 + j) hn hD (by omega) (by omega)
    have h2 := ih (by omega)
    rw [← add_assoc, pow_succ]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hρ0)

theorem cp_eq (n M : ℕ) (hM : M ≤ N n) : cliqueProb n 3 M = 1 - P n M := by
  classical
  have hg : (0 : ℝ) < ((N n).choose M : ℝ) := by
    exact_mod_cast Nat.choose_pos hM
  have h := Finset.card_filter_add_card_filter_not (s := graphsWithEdges n M)
    (p := HasClique 3)
  rw [card_G] at h
  have h' : (((graphsWithEdges n M).filter (HasClique 3)).card : ℝ) +
      (((graphsWithEdges n M).filter (fun E => ¬ HasClique 3 E)).card : ℝ) =
      ((N n).choose M : ℝ) := by exact_mod_cast h
  unfold cliqueProb P A
  rw [card_G, eq_sub_iff_add_eq, ← add_div]
  rw [div_eq_one_iff_eq hg.ne']
  convert h' using 3

theorem cp_zero (n M : ℕ) (hM : N n < M) : cliqueProb n 3 M = 0 := by
  unfold cliqueProb
  rw [card_G, Nat.choose_eq_zero_of_lt hM]
  simp

theorem cp_le_one (n M : ℕ) : cliqueProb n 3 M ≤ 1 := by
  rcases le_or_gt M (N n) with h | h
  · rw [cp_eq n M h]
    linarith [P_nonneg n M]
  · rw [cp_zero n M h]
    exact zero_le_one

theorem incr_le (n M : ℕ) (hM : M ≤ N n) :
    cliqueProb n 3 (M + 1) - cliqueProb n 3 M ≤ P n M := by
  rw [cp_eq n M hM]
  linarith [cp_le_one n (M + 1)]

theorem exists_j (d n₀ : ℕ) : ∃ j : ℕ, n₀ + 2 ≤ j ∧
    Real.exp (-(j : ℝ)) < 1 / (((j : ℝ) + 2) ^ 4) ^ d := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (4 * d)).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 16 ^ d by positivity))
  have h' := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h
  obtain ⟨j, hj1, hj2⟩ := (h'.and (Filter.eventually_ge_atTop (n₀ + 2))).exists
  refine ⟨j, hj2, ?_⟩
  have hj : (2 : ℝ) ≤ (j : ℝ) := by
    have : ((2 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 2 ≤ j)
    simpa using this
  have hpos : (0 : ℝ) < (((j : ℝ) + 2) ^ 4) ^ d := by positivity
  rw [lt_div_iff₀ hpos]
  have h1 : (((j : ℝ) + 2) ^ 4) ^ d ≤ 16 ^ d * (j : ℝ) ^ (4 * d) := by
    rw [pow_mul, ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    calc ((j : ℝ) + 2) ^ 4 ≤ (2 * (j : ℝ)) ^ 4 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 4
      _ = 16 * (j : ℝ) ^ 4 := by ring
  have h16 : (0 : ℝ) < 16 ^ d := by positivity
  have h2 : (j : ℝ) ^ (4 * d) * Real.exp (-(j : ℝ)) < 1 / 16 ^ d := hj1
  rw [lt_div_iff₀ h16] at h2
  calc Real.exp (-(j : ℝ)) * (((j : ℝ) + 2) ^ 4) ^ d
      ≤ Real.exp (-(j : ℝ)) * (16 ^ d * (j : ℝ) ^ (4 * d)) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = (j : ℝ) ^ (4 * d) * Real.exp (-(j : ℝ)) * 16 ^ d := by ring
    _ < 1 := h2

end OMAPort11118

open OMAPort11118 OMA.S_mo_11118 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_11118.main) := by
  intro hmain
  obtain ⟨d, n₀, h⟩ := hmain 3 le_rfl (7 / 4) (by norm_num) (by norm_num)
  obtain ⟨j, hj, hexp⟩ := exists_j d n₀
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = j + 2 := ⟨_, rfl⟩
  have hm4 : 4 ≤ m := by omega
  have hmR : ((m : ℕ) : ℝ) = (j : ℝ) + 2 := by rw [hm]; push_cast; ring
  have hmpos : (0 : ℝ) < (m : ℝ) := by rw [hmR]; positivity
  have hmm : m ≤ m ^ 4 := Nat.le_self_pow (by norm_num) m
  have h46 : m ^ 4 ≤ m ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h6 : 4096 ≤ m ^ 6 := by
    calc 4096 = 4 ^ 6 := by norm_num
      _ ≤ m ^ 6 := Nat.pow_le_pow_left hm4 6
  set M : ℕ := m ^ 4 * (m ^ 2 + 1) + m ^ 6 * j with hMdef
  have e1 : m ^ 7 = m ^ 6 * j + 2 * m ^ 6 := by rw [hm]; ring
  have e2 : M = m ^ 6 + m ^ 4 + m ^ 6 * j := by
    show m ^ 4 * (m ^ 2 + 1) + m ^ 6 * j = _
    ring
  have hMle : M ≤ m ^ 7 := by
    omega
  have hspec := h (m ^ 4) M (by omega) (by
    omega) (by
    have e : (((m ^ 4 : ℕ) : ℝ)) ^ ((7 : ℝ) / 4) = (m : ℝ) ^ 7 := by
      push_cast
      rw [← Real.rpow_natCast, ← Real.rpow_mul hmpos.le]
      norm_num
    rw [e]
    exact_mod_cast hMle)
  have hnpos : 0 < m ^ 4 := by positivity
  have hlt : cliqueProb (m ^ 4) 3 (M + 1) - cliqueProb (m ^ 4) 3 M <
      1 / (((m ^ 4 : ℕ) : ℝ)) ^ d := by
    have hrhs : (0 : ℝ) < 1 / (((m ^ 4 : ℕ) : ℝ)) ^ d := by positivity
    rcases le_or_gt M (N (m ^ 4)) with hMN | hMN
    · have hch := chain (m ^ 4) (m ^ 2 + 1) (m ^ 4 * (m ^ 2 + 1)) hnpos (by omega) le_rfl
        (by
          push_cast
          have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
          have h2 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 8 := pow_le_pow_right₀ h1 (by norm_num)
          have e : ((m : ℝ) ^ 4) ^ 2 = (m : ℝ) ^ 8 := by ring
          rw [e]
          linarith) (m ^ 6 * j) hMN
      have hρ : 1 - (((m ^ 2 + 1 : ℕ) : ℝ) - 1) / (((m ^ 4 : ℕ) : ℝ)) ^ 2 ≤
          Real.exp (-(1 / (m : ℝ) ^ 6)) := by
        have e : (((m ^ 2 + 1 : ℕ) : ℝ) - 1) / (((m ^ 4 : ℕ) : ℝ)) ^ 2 = 1 / (m : ℝ) ^ 6 := by
          push_cast
          field_simp
          ring
        rw [e]
        have := Real.add_one_le_exp (-(1 / (m : ℝ) ^ 6))
        linarith
      have hρ0 : (0 : ℝ) ≤ 1 - (((m ^ 2 + 1 : ℕ) : ℝ) - 1) / (((m ^ 4 : ℕ) : ℝ)) ^ 2 := by
        have e : (((m ^ 2 + 1 : ℕ) : ℝ) - 1) / (((m ^ 4 : ℕ) : ℝ)) ^ 2 = 1 / (m : ℝ) ^ 6 := by
          push_cast
          field_simp
          ring
        rw [e, sub_nonneg, div_le_one (by positivity)]
        exact one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ m))
      have hpw : (1 - (((m ^ 2 + 1 : ℕ) : ℝ) - 1) / (((m ^ 4 : ℕ) : ℝ)) ^ 2) ^ (m ^ 6 * j) ≤
          Real.exp (-(j : ℝ)) := by
        refine (pow_le_pow_left₀ hρ0 hρ _).trans ?_
        rw [← Real.exp_nat_mul]
        apply le_of_eq
        congr 1
        push_cast
        field_simp
      have hexp' : Real.exp (-(j : ℝ)) < 1 / (((m ^ 4 : ℕ) : ℝ)) ^ d := by
        push_cast
        rw [hmR]
        exact hexp
      exact lt_of_le_of_lt ((incr_le _ _ hMN).trans (hch.trans hpw)) hexp'
    · rw [cp_zero _ _ hMN, cp_zero _ _ (by omega)]
      simpa using hrhs
  exact absurd hspec (not_le.2 hlt)
