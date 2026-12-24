import FormalConjectures.ErdosProblems.«810»

/-!
# Erdős 810 • A quadratic budget for conflicting pairs

The existence step H2 allows repeated colors on opposite edges. It is enough
that at most C n² unordered pairs of edges witness such repetitions, counting
each pair once. The same integer C bounds the reciprocal edge density.
The helper graph F may include extra pairs. The color classes are matchings.

H1 is the independent-set form of Turán's bound, proved below. Selecting an
independent set removes every conflict while retaining a positive fraction
of n² edges. This file leaves H2 open.
-/

namespace OMA.R_Erdos810_erdos_810_R3

open Filter SimpleGraph Finset

/-- A finite selection inequality with no division or nonemptiness convention. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (F : SimpleGraph V),
    ∃ S : Finset V, F.IsIndepSet (↑S : Set V) ∧
      Fintype.card V ^ 2 ≤ S.card * (Fintype.card V + 2 * F.edgeSet.ncard)

/-- Find dense, properly colored graphs with only quadratically many
pairs of identically colored edges opposite each other on a four-cycle. -/
def H2 : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∃ (G : SimpleGraph (Fin n)) (color : Fin n → Fin n → Fin n)
      (F : SimpleGraph G.edgeSet),
      n ^ 2 ≤ C * G.edgeSet.ncard ∧ F.edgeSet.ncard ≤ C * n ^ 2 ∧
      (∀ a b, G.Adj a b → color a b = color b a) ∧
      (∀ v x y, G.Adj v x → G.Adj v y → color v x = color v y → x = y) ∧
      (∀ a b c d (h : Erdos810.IsC4 G a b c d), color a b = color c d →
        F.Adj ⟨s(a,b), h.2.1⟩ ⟨s(c,d), h.2.2.2.1⟩)

/-- The independent-set form of Turán's inequality, with no division and
    including the empty graph. -/
theorem independent_bound {V : Type} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj] :
    ∃ S : Finset V, F.IsIndepSet (↑S : Set V) ∧
      (Fintype.card V)^2 ≤ S.card * (Fintype.card V + 2 * F.edgeFinset.card) := by
  classical
  obtain ⟨S, hS⟩ := F.exists_isNIndepSet_indepNum
  refine ⟨S, hS.isIndepSet, ?_⟩
  have cf : Fᶜ.CliqueFree (S.card + 1) := by
    intro T hT
    have h := (F.isNClique_compl.mp hT).isIndepSet.card_le_indepNum
    rw [hT.card_eq, hS.card_eq] at h
    exact Nat.not_succ_le_self _ h
  rcases Nat.eq_zero_or_pos S.card with hz | hp
  · rw [hz, zero_add, cliqueFree_one, ← Fintype.card_eq_zero_iff] at cf
    simp [cf]
  obtain ⟨H, _, hH⟩ := exists_isTuranMaximal (V := V) hp
  have hT : 2 * S.card * Fᶜ.edgeFinset.card ≤ (S.card - 1) * (Fintype.card V)^2 := by
    have hl := hH.2 cf
    rw [hH.nonempty_iso_turanGraph.some.card_edgeFinset_eq] at hl
    exact le_trans (Nat.mul_le_mul_left _ hl) mul_card_edgeFinset_turanGraph_le
  have hcount : 2 * F.edgeFinset.card + 2 * Fᶜ.edgeFinset.card + Fintype.card V =
      (Fintype.card V)^2 := by
    calc
      _ = ∑ v : V, (F.degree v + Fᶜ.degree v + 1) := by
        rw [sum_add_distrib, sum_add_distrib, F.sum_degrees_eq_twice_card_edges,
          Fᶜ.sum_degrees_eq_twice_card_edges]
        simp
      _ = ∑ _ : V, Fintype.card V := by
        refine sum_congr rfl fun v _ => ?_
        rw [F.degree_compl]
        have := F.degree_lt_card_verts v
        omega
      _ = _ := by simp [pow_two]
  have hr : S.card - 1 + 1 = S.card := Nat.sub_add_cancel hp
  have hcr := congrArg (fun a : ℕ => a * (Fintype.card V)^2) hr
  have hcs := congrArg (fun a : ℕ => S.card * a) hcount
  linarith only [hT, hcr, hcs]

theorem selection : H1 := by
  classical
  intro V _ F
  simpa only [F.edgeFinset_card, Set.fintypeCard_eq_ncard (s := F.edgeSet)]
    using independent_bound F

lemma density_transfer {n C m e k : ℕ} (hm : n ^ 2 ≤ C * m) (he : e ≤ C * n ^ 2)
    (hk : m ^ 2 ≤ k * (m + 2 * e)) : n ^ 2 ≤ C * (1 + 2 * C ^ 2) * k := by
  rcases Nat.eq_zero_or_pos m with hz | hpos
  · rw [hz, mul_zero] at hm
    exact hm.trans (Nat.zero_le _)
  have h2 : e ≤ C * (C * m) := he.trans (Nat.mul_le_mul_left C hm)
  have h3 : m * m ≤ ((1 + 2 * C ^ 2) * k) * m := by
    calc
      m * m = m ^ 2 := (sq _).symm
      _ ≤ k * (m + 2 * e) := hk
      _ ≤ k * (m + 2 * (C * (C * m))) := by gcongr
      _ = _ := by ring
  rw [mul_assoc]
  exact hm.trans (Nat.mul_le_mul_left C (Nat.le_of_mul_le_mul_right h3 hpos))

theorem main : H1 → H2 → type_of% @Erdos810.erdos_810 := by
  classical
  intro h1 h2
  obtain ⟨C, hC, hev⟩ := h2
  let K := C * (1 + 2 * C ^ 2)
  have hk : (0 : ℝ) < K := by unfold K; positivity
  refine ⟨(K : ℝ)⁻¹, inv_pos.mpr hk, ?_⟩
  filter_upwards [hev] with n hn
  obtain ⟨G, color, F, hm, he, hs, hp, ho⟩ := hn
  obtain ⟨S, hS, hcard⟩ := h1 G.edgeSet F
  rw [Set.fintypeCard_eq_ncard] at hcard
  have hsize : n ^ 2 ≤ K * S.card := density_transfer hm he hcard
  let E : Set (Sym2 (Fin n)) := Subtype.val '' (S : Set G.edgeSet)
  let H := fromEdgeSet E
  have hEG : E ⊆ G.edgeSet := by
    rintro _ ⟨e,_,rfl⟩
    exact e.property
  have hE : H.edgeSet = E :=
    (H.edgeSet_eq_iff E).mpr ⟨rfl, Set.disjoint_left.mpr
      (fun _ he => G.not_isDiag_of_mem_edgeSet (hEG he))⟩
  have sub : H ≤ G := edgeSet_subset_edgeSet.mp (hE ▸ hEG)
  have keep {a b} (ha : H.Adj a b) : (⟨s(a,b), sub ha⟩ : G.edgeSet) ∈ S := by
    obtain ⟨e, hmem, heq⟩ := ((fromEdgeSet_adj E).mp ha).1
    exact (show e = ⟨s(a,b), sub ha⟩ from Subtype.ext heq) ▸ hmem
  have opp : ∀ a b c d, Erdos810.IsC4 H a b c d → color a b ≠ color c d := by
    rintro a b c d ⟨hdis, ab, bc, cd, da⟩ hcol
    have hcycle : Erdos810.IsC4 G a b c d :=
      ⟨hdis, sub ab, sub bc, sub cd, sub da⟩
    have hf := ho a b c d hcycle hcol
    exact (F.isIndepSet_iff.mp hS) (keep ab) (keep cd) hf.ne hf
  refine ⟨H, color, ?_, fun a b hab => hs a b (sub hab), ?_⟩
  · have hnum : H.edgeSet.ncard = S.card := by
      rw [hE, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
    rw [hnum, inv_mul_le_iff₀ hk]
    exact_mod_cast hsize
  · intro a b c d h
    have hfirst := opp a b c d h
    obtain ⟨⟨hab,hac,had,hbc,hbd,hcd⟩, ab,bc,cd,da⟩ := h
    refine ⟨?_, hfirst, ?_, ?_, opp b c d a ?_, ?_⟩
    · exact fun e => hac (hp b a c (sub ab).symm (sub bc) ((hs a b (sub ab)).symm.trans e))
    · exact fun e => hbd (hp a b d (sub ab) (sub da).symm (e.trans (hs d a (sub da))))
    · exact fun e => hbd (hp c b d (sub bc).symm (sub cd) ((hs b c (sub bc)).symm.trans e))
    · exact ⟨⟨hbc,hbd,hab.symm,hcd,hac.symm,had.symm⟩, bc,cd,da,ab⟩
    · exact fun e => hac.symm (hp d c a (sub cd).symm (sub da)
        ((hs c d (sub cd)).symm.trans e))

end OMA.R_Erdos810_erdos_810_R3
