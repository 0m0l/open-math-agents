import FormalConjectures.ErdosProblems.«713»

/-!
# Unconditional Proof for `q ≤ 3` and Connected vs. Disconnected Split for `Erdos713.erdos_713.parts.i`

For any bipartite graph `G` on `Fin q` with `2 ≤ G.edgeFinset.card`:
1. If `q ≤ 2`, then `G.edgeFinset.card ≤ 1`, a contradiction.
2. If `q = 3`, then `G` cannot be complete (since `K_3` is not bipartite), so `G` has exactly `2`
   edges sharing a center vertex (i.e., `G ≅ P_3 = K_{1,2}`). Consequently, a finite graph `H` is
   `G`-free iff every vertex of `H` has degree at most `1`, whence `extremalNumber n G = n / 2`
   for every `n : ℕ`, giving `extremalNumber n G ~ (1 / 2) * n ^ 1`.

This unconditionally discharges `q ≤ 3` and splits the remaining `4 ≤ q` regime into connected
bipartite graphs (`H1`) and disconnected bipartite graphs (`H2`).
-/

namespace OMA.R_Erdos713_erdos_713_parts_i_R6

open Filter SimpleGraph Finset
open scoped Classical

private lemma card_edgeFinset_le_one_of_le_two {q : ℕ} (hq : q ≤ 2) (G : SimpleGraph (Fin q))
    [DecidableRel G.Adj] : G.edgeFinset.card ≤ 1 := by
  have hdeg : ∀ v : Fin q, G.degree v ≤ 1 := by
    intro v
    have hlt : G.degree v < q := by
      simpa using G.degree_lt_card_verts v
    omega
  have hsum : 2 * G.edgeFinset.card = ∑ v : Fin q, G.degree v := by
    simpa [mul_comm] using (G.sum_degrees_eq_twice_card_edges).symm
  have hle : ∑ v : Fin q, G.degree v ≤ ∑ _v : Fin q, 1 :=
    Finset.sum_le_sum fun v _ => hdeg v
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hle
  omega

private lemma exists_center_of_bipartite_fin3 (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj]
    (hbip : G.IsBipartite) (he : 2 ≤ G.edgeFinset.card) :
    ∃ c a b : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.Adj c a ∧ G.Adj c b ∧ ¬ G.Adj a b := by
  have hnot_tri : ¬ (G.Adj 0 1 ∧ G.Adj 1 2 ∧ G.Adj 0 2) := by
    rintro ⟨h01, h12, h02⟩
    rcases hbip with ⟨col⟩
    have c01 : col 0 ≠ col 1 := col.valid h01
    have c12 : col 1 ≠ col 2 := col.valid h12
    have c02 : col 0 ≠ col 2 := col.valid h02
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    have h0 : col 0 = 0 ∨ col 0 = 1 := hfin2 (col 0)
    have h1 : col 1 = 0 ∨ col 1 = 1 := hfin2 (col 1)
    have h2 : col 2 = 0 ∨ col 2 = 1 := hfin2 (col 2)
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      simp_all
  have hsub : G.edgeFinset ⊆ ({s((0 : Fin 3), 1), s(1, 2), s(0, 2)} : Finset (Sym2 (Fin 3))) := by
    intro e hmem
    rw [mem_edgeFinset] at hmem
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := hmem
      have hne : u ≠ v := G.ne_of_adj huv
      fin_cases u <;> fin_cases v <;> simp_all [Sym2.eq_swap]
  by_cases h01 : G.Adj 0 1
  · by_cases h12 : G.Adj 1 2
    · have h02 : ¬ G.Adj 0 2 := fun h => hnot_tri ⟨h01, h12, h⟩
      exact ⟨1, 0, 2, by decide, by decide, by decide, h01.symm, h12, h02⟩
    · by_cases h02 : G.Adj 0 2
      · exact ⟨0, 1, 2, by decide, by decide, by decide, h01, h02, h12⟩
      · have hsub1 : G.edgeFinset ⊆ ({s((0 : Fin 3), 1)} : Finset (Sym2 (Fin 3))) := by
          intro e hmem
          have hm := hsub hmem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
          rcases hm with rfl | rfl | rfl
          · rfl
          · exfalso; exact h12 (mem_edgeFinset.mp hmem)
          · exfalso; exact h02 (mem_edgeFinset.mp hmem)
        have hcard : G.edgeFinset.card ≤ 1 :=
          (Finset.card_le_card hsub1).trans (by decide)
        omega
  · by_cases h12 : G.Adj 1 2
    · by_cases h02 : G.Adj 0 2
      · exact ⟨2, 0, 1, by decide, by decide, by decide, h02.symm, h12.symm, h01⟩
      · have hsub1 : G.edgeFinset ⊆ ({s((1 : Fin 3), 2)} : Finset (Sym2 (Fin 3))) := by
          intro e hmem
          have hm := hsub hmem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
          rcases hm with rfl | rfl | rfl
          · exfalso; exact h01 (mem_edgeFinset.mp hmem)
          · rfl
          · exfalso; exact h02 (mem_edgeFinset.mp hmem)
        have hcard : G.edgeFinset.card ≤ 1 :=
          (Finset.card_le_card hsub1).trans (by decide)
        omega
    · have hsub1 : G.edgeFinset ⊆ ({s((0 : Fin 3), 2)} : Finset (Sym2 (Fin 3))) := by
        intro e hmem
        have hm := hsub hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl
        · exfalso; exact h01 (mem_edgeFinset.mp hmem)
        · exfalso; exact h12 (mem_edgeFinset.mp hmem)
        · rfl
      have hcard : G.edgeFinset.card ≤ 1 :=
        (Finset.card_le_card hsub1).trans (by decide)
      omega

private lemma degree_le_one_of_free_star (G : SimpleGraph (Fin 3))
    {c a b : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hca : G.Adj c a) (hcb : G.Adj c b) (hnab : ¬ G.Adj a b)
    {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (hfree : G.Free H) :
    ∀ x : Fin n, H.degree x ≤ 1 := by
  intro x
  by_contra hgt
  have h2 : 2 ≤ (H.neighborFinset x).card := by
    rw [← H.card_neighborFinset_eq_degree] at hgt
    omega
  obtain ⟨y, hy, z, hz, hyz⟩ := Finset.one_lt_card.mp (by omega : 1 < (H.neighborFinset x).card)
  rw [mem_neighborFinset] at hy hz
  have hxy : x ≠ y := H.ne_of_adj hy
  have hxz : x ≠ z := H.ne_of_adj hz
  let f : Fin 3 → Fin n := fun i => if i = c then x else if i = a then y else z
  have hfinj : Function.Injective f := by
    intro i j hij
    have hi : i = c ∨ i = a ∨ i = b := by
      fin_cases c <;> fin_cases a <;> fin_cases b <;> fin_cases i <;> simp_all
    have hj : j = c ∨ j = a ∨ j = b := by
      fin_cases c <;> fin_cases a <;> fin_cases b <;> fin_cases j <;> simp_all
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
      simp [f, hac, hbc, hab, hac.symm, hbc.symm, hab.symm] at hij ⊢
    all_goals first | exact False.elim (hxy hij) | exact False.elim (hxz hij) |
      exact False.elim (hxy hij.symm) | exact False.elim (hxz hij.symm) |
      exact False.elim (hyz hij) | exact False.elim (hyz hij.symm)
  have hfmap : ∀ {u v : Fin 3}, G.Adj u v → H.Adj (f u) (f v) := by
    intro u v huv
    have hu : u = c ∨ u = a ∨ u = b := by
      fin_cases c <;> fin_cases a <;> fin_cases b <;> fin_cases u <;> simp_all
    have hv : v = c ∨ v = a ∨ v = b := by
      fin_cases c <;> fin_cases a <;> fin_cases b <;> fin_cases v <;> simp_all
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact False.elim (G.ne_of_adj huv rfl)
    · simpa [f, hac] using hy
    · simpa [f, hbc, hab.symm] using hz
    · simpa [f, hac] using hy.symm
    · exact False.elim (G.ne_of_adj huv rfl)
    · exact False.elim (hnab huv)
    · simpa [f, hbc, hab.symm] using hz.symm
    · exact False.elim (hnab huv.symm)
    · exact False.elim (G.ne_of_adj huv rfl)
  exact hfree ⟨⟨⟨f, hfmap⟩, hfinj⟩⟩

private def matchGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := (i.val % 2 = 0 ∧ j.val = i.val + 1) ∨ (j.val % 2 = 0 ∧ i.val = j.val + 1)
  symm := ⟨by intro i j h; rcases h with h | h; exact Or.inr h; exact Or.inl h⟩
  loopless := ⟨by intro i h; rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> omega⟩

private lemma matchGraph_free_star (G : SimpleGraph (Fin 3))
    {c a b : Fin 3} (hab : a ≠ b) (hca : G.Adj c a) (hcb : G.Adj c b) (n : ℕ) :
    G.Free (matchGraph n) := by
  rintro ⟨φ⟩
  have h1 : (matchGraph n).Adj (φ c) (φ a) := φ.toHom.map_rel' hca
  have h2 : (matchGraph n).Adj (φ c) (φ b) := φ.toHom.map_rel' hcb
  have hne : φ a ≠ φ b := fun h => hab (φ.injective h)
  have hval : (φ a).val ≠ (φ b).val := fun h => hne (Fin.ext h)
  rcases h1 with ⟨hc0, ha1⟩ | ⟨ha0, hc1⟩ <;> rcases h2 with ⟨hc0', hb1⟩ | ⟨hb0, hc1'⟩ <;> omega

private lemma matchGraph_card_edges (n : ℕ) [DecidableRel (matchGraph n).Adj] :
    (matchGraph n).edgeFinset.card = n / 2 := by
  have hsum : 2 * (matchGraph n).edgeFinset.card = ∑ v : Fin n, (matchGraph n).degree v := by
    simpa [mul_comm] using ((matchGraph n).sum_degrees_eq_twice_card_edges).symm
  have hdeg : ∀ v : Fin n, (matchGraph n).degree v = if v.val < 2 * (n / 2) then 1 else 0 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    split_ifs with hv
    · have hpair : ∃ w : Fin n, (matchGraph n).neighborFinset v = {w} := by
        by_cases hev : v.val % 2 = 0
        · refine ⟨⟨v.val + 1, by omega⟩, ?_⟩
          ext u
          rw [mem_neighborFinset]
          simp only [Finset.mem_singleton, matchGraph]
          constructor
          · rintro (⟨_, hu⟩ | ⟨hu0, hv1⟩)
            · exact Fin.ext hu
            · omega
          · rintro rfl
            exact Or.inl ⟨hev, by dsimp⟩
        · refine ⟨⟨v.val - 1, by omega⟩, ?_⟩
          ext u
          rw [mem_neighborFinset]
          simp only [Finset.mem_singleton, matchGraph]
          constructor
          · rintro (⟨hv0, _⟩ | ⟨_, hv1⟩)
            · omega
            · exact Fin.ext (by dsimp; omega)
          · rintro rfl
            exact Or.inr ⟨by dsimp; omega, by dsimp; omega⟩
      rcases hpair with ⟨w, hw⟩
      rw [hw, Finset.card_singleton]
    · have hempty : (matchGraph n).neighborFinset v = ∅ := by
        ext u
        rw [mem_neighborFinset]
        simp only [Finset.notMem_empty, iff_false, matchGraph]
        rintro (⟨hv0, hu1⟩ | ⟨hu0, hv1⟩) <;> omega
      rw [hempty, Finset.card_empty]
  have hcount : (∑ v : Fin n, (matchGraph n).degree v) = 2 * (n / 2) := by
    simp_rw [hdeg]
    rw [Finset.sum_boole, Nat.cast_id]
    have hflt : (Finset.univ.filter fun v : Fin n => v.val < 2 * (n / 2)).card = 2 * (n / 2) := by
      have hle : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
      have hbij : Finset.card (Finset.univ.filter fun v : Fin n => v.val < 2 * (n / 2)) =
          Finset.card (Finset.univ : Finset (Fin (2 * (n / 2)))) := by
        refine Finset.card_bij (fun v hv => ⟨v.val, (Finset.mem_filter.mp hv).2⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ h; exact Fin.ext (congrArg (fun x : Fin (2 * (n / 2)) => x.val) h)
        · intro b _
          exact ⟨⟨b.val, lt_of_lt_of_le b.isLt hle⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    exact hflt
  omega

private lemma extremalNumber_eq_div_two (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj]
    (hbip : G.IsBipartite) (he : 2 ≤ G.edgeFinset.card) (n : ℕ) :
    extremalNumber n G = n / 2 := by
  classical
  obtain ⟨c, a, b, hab, hac, hbc, hca, hcb, hnab⟩ := exists_center_of_bipartite_fin3 G hbip he
  have hne : G ≠ ⊥ := by
    intro h
    rw [edgeFinset_eq_empty.mpr h] at he
    simp at he
  have hle : extremalNumber n G ≤ n / 2 := by
    obtain ⟨H, dH, hH⟩ := exists_isExtremal_free (V := Fin n) hne
    let _ : DecidableRel H.Adj := dH
    have heq : H.edgeFinset.card = extremalNumber n G := by
      simpa using card_edgeFinset_of_isExtremal_free hH
    have hdeg : ∀ x : Fin n, H.degree x ≤ 1 :=
      degree_le_one_of_free_star G hab hac hbc hca hcb hnab H hH.prop
    have hsum : 2 * H.edgeFinset.card = ∑ x : Fin n, H.degree x := by
      simpa [mul_comm] using (H.sum_degrees_eq_twice_card_edges).symm
    have hbound : ∑ x : Fin n, H.degree x ≤ ∑ _x : Fin n, 1 :=
      Finset.sum_le_sum fun x _ => hdeg x
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hbound
    omega
  have hge : n / 2 ≤ extremalNumber n G := by
    have hfree := matchGraph_free_star G hab hca hcb n
    have hcard := matchGraph_card_edges n
    have hle' := card_edgeFinset_le_extremalNumber hfree
    simpa [Fintype.card_fin, hcard] using hle'
  omega

private lemma div_two_isEquivalent :
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ => ((n / 2 : ℕ) : ℝ))
      (fun n : ℕ => (1 / 2 : ℝ) * (n : ℝ) ^ (1 : ℝ)) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨⌈1 / ε⌉₊ + 2, fun n hn => ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 2 ≤ n := by omega
      exact_mod_cast (by omega : 0 < n)
    simp only [Pi.div_apply, Real.rpow_one, Real.dist_eq]
    have hdiv : ((n / 2 : ℕ) : ℝ) = ((n : ℝ) - ((n % 2 : ℕ) : ℝ)) / 2 := by
      have hmod : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
      have hmodR : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) + ((n % 2 : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast hmod
      linarith
    have hrem : ((n % 2 : ℕ) : ℝ) ≤ 1 := by
      have : n % 2 < 2 := Nat.mod_lt n (by omega)
      exact_mod_cast (by omega : n % 2 ≤ 1)
    have hrem0 : (0 : ℝ) ≤ ((n % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hdiff : ((n / 2 : ℕ) : ℝ) / ((1 / 2 : ℝ) * (n : ℝ)) - 1 =
        - (((n % 2 : ℕ) : ℝ) / (n : ℝ)) := by
      rw [hdiv]
      field_simp [hn_pos.ne']
      ring
    rw [hdiff, abs_neg, abs_of_nonneg (div_nonneg hrem0 hn_pos.le)]
    have hceil : 1 / ε < (n : ℝ) := by
      have h1 : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil (1 / ε)
      have h2 : (⌈1 / ε⌉₊ : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    calc
      ((n % 2 : ℕ) : ℝ) / (n : ℝ) ≤ 1 / (n : ℝ) := by gcongr
      _ < ε := by
        rw [div_lt_iff₀ hn_pos]
        have := (div_lt_iff₀ hε).mp hceil
        linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [Real.rpow_one]
    positivity

/-- Connected bipartite graphs on `4 ≤ q` vertices with at least two edges. -/
def H1 : Prop :=
  ∀ (q : ℕ), 4 ≤ q → ∀ (G : SimpleGraph (Fin q)),
    G.IsBipartite → G.Connected → 2 ≤ G.edgeFinset.card →
      ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
        Asymptotics.IsEquivalent atTop
          (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => c * (n : ℝ) ^ α)

/-- Disconnected bipartite graphs on `4 ≤ q` vertices with at least two edges. -/
def H2 : Prop :=
  ∀ (q : ℕ), 4 ≤ q → ∀ (G : SimpleGraph (Fin q)),
    G.IsBipartite → ¬ G.Connected → 2 ≤ G.edgeFinset.card →
      ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
        Asymptotics.IsEquivalent atTop
          (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => c * (n : ℝ) ^ α)

theorem main : H1 → H2 → type_of% @Erdos713.erdos_713.parts.i := by
  classical
  intro h1 h2 q G hbip he
  by_cases hq4 : 4 ≤ q
  · by_cases hconn : G.Connected
    · exact h1 q hq4 G hbip hconn he
    · exact h2 q hq4 G hbip hconn he
  · by_cases hq2 : q ≤ 2
    · exfalso
      have := card_edgeFinset_le_one_of_le_two hq2 G
      omega
    · have hq3 : q = 3 := by omega
      subst hq3
      refine ⟨1, 1 / 2, ⟨le_rfl, by norm_num⟩, by norm_num, ?_⟩
      have heq : (fun n : ℕ => (extremalNumber n G : ℝ)) = (fun n : ℕ => ((n / 2 : ℕ) : ℝ)) := by
        funext n
        exact_mod_cast extremalNumber_eq_div_two G hbip he n
      rw [heq]
      exact div_two_isEquivalent

end OMA.R_Erdos713_erdos_713_parts_i_R6
