import OMAReductions.R_Erdos810_erdos_810_R3

/-!
# Erdős 810, R3.H2 via an uncolored host

Replace simultaneous choices of a coloring and a conflict graph by one
local requirement on a host. After an adversary forbids a small set of
edges, find one large matching with no two edges opposite on a host
four-cycle. Forbidden edges are unavailable as choices but remain in
the host for the four-cycle test.

The first step is a finite packing lemma, proved here. The second is the
remaining open existence question. The converse below shows that a
negative answer to this new step would also refute the parent step.
-/

namespace OMA.R_Erdos810_erdos_810_R3_H2_R1

open Finset SimpleGraph Filter

/-- A response to every small forbidden set yields a large union in n rounds. -/
def H1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (n L : ℕ) (P : Finset V → Prop), P ∅ →
    (∀ U : Finset V, L * U.card < n ^ 2 →
      ∃ S, P S ∧ Disjoint S U ∧ n ≤ L * S.card) →
    ∃ M : Fin n → Finset V, (∀ i, P (M i)) ∧
      n ^ 2 ≤ L * (univ.biUnion M).card

/-- One host must answer every forbidden set. Its safety test does not
change when edges are forbidden. The constant is uniform in the order. -/
def H2 : Prop :=
  ∃ L : ℕ, 0 < L ∧ ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
    ∀ U : Finset (Sym2 (Fin n)), L * U.card < n ^ 2 →
      ∃ S : Finset (Sym2 (Fin n)),
        ((↑S : Set (Sym2 (Fin n))) ⊆ G.edgeSet ∧
          (∀ v x y : Fin n, s(v,x) ∈ S → s(v,y) ∈ S → x = y) ∧
          (∀ a b c d : Fin n, Erdos810.IsC4 G a b c d → s(a,b) ∈ S → s(c,d) ∉ S)) ∧
        Disjoint S U ∧ n ≤ L * S.card

theorem packing : H1 := by
  intro V _ n L P h0 h
  have build (k : ℕ) (hk : k ≤ n) :
      ∃ M : Fin k → Finset V, (∀ i, P (M i)) ∧
        k * n ≤ L * (univ.biUnion M).card := by
    induction k with
    | zero => exact ⟨Fin.elim0, fun i => i.elim0, by simp⟩
    | succ k ih =>
      obtain ⟨M, hm, hb⟩ := ih (by omega)
      let U := univ.biUnion M
      have grow : ∃ S, P S ∧ (k+1)*n ≤ L * (S ∪ U).card := by
        by_cases small : L * U.card < n^2
        · obtain ⟨S, hs, hd, hl⟩ := h U small
          refine ⟨S, hs, ?_⟩
          change k*n ≤ L * U.card at hb
          rw [card_union_of_disjoint hd, mul_add, add_mul, one_mul]
          omega
        · refine ⟨∅, h0, ?_⟩
          rw [empty_union]
          exact (Nat.mul_le_mul_right n hk).trans (by rw [← sq]; exact le_of_not_gt small)
      obtain ⟨S, hs, hg⟩ := grow
      have hu : (univ.biUnion (Fin.cons S M : Fin (k+1) → Finset V)) = S ∪ U := by
        ext x
        constructor
        · intro hx
          obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
          cases i using Fin.cases with
          | zero => exact mem_union_left _ (by simpa using hi)
          | succ i => exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, by simpa using hi⟩)
        · intro hx
          rcases mem_union.mp hx with hS | hU
          · exact mem_biUnion.mpr ⟨0, mem_univ _, by simpa using hS⟩
          · obtain ⟨i, _, hi⟩ := mem_biUnion.mp hU
            exact mem_biUnion.mpr ⟨i.succ, mem_univ _, by simpa using hi⟩
      refine ⟨Fin.cons S M, ?_, hu.symm ▸ hg⟩
      intro i
      cases i using Fin.cases with
      | zero => simpa using hs
      | succ i => simpa using hm i
  simpa only [sq] using build n le_rfl

theorem main : H1 → H2 → OMA.R_Erdos810_erdos_810_R3.H2 := by
  classical
  rintro pack ⟨L, hL, ev⟩
  refine ⟨L, hL, ?_⟩
  filter_upwards [ev, eventually_gt_atTop 0] with n hn hn0
  obtain ⟨G, ha⟩ := hn
  let P := fun S : Finset (Sym2 (Fin n)) =>
    (↑S : Set (Sym2 (Fin n))) ⊆ G.edgeSet ∧
    (∀ v x y : Fin n, s(v,x) ∈ S → s(v,y) ∈ S → x = y) ∧
    (∀ a b c d : Fin n, Erdos810.IsC4 G a b c d → s(a,b) ∈ S → s(c,d) ∉ S)
  have hp : P ∅ := ⟨by simp, by simp, by simp⟩
  obtain ⟨M, hm, hd⟩ := pack _ n L P hp ha
  let U := univ.biUnion M
  let H := fromEdgeSet (↑U : Set (Sym2 (Fin n)))
  have hUG : (↑U : Set (Sym2 (Fin n))) ⊆ G.edgeSet := by
    intro e he
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp he
    exact (hm i).1 hi
  have hE : H.edgeSet = (↑U : Set (Sym2 (Fin n))) :=
    (H.edgeSet_eq_iff _).mpr ⟨rfl, Set.disjoint_left.mpr
      (fun _ he => G.not_isDiag_of_mem_edgeSet (hUG he))⟩
  have sub : H ≤ G := edgeSet_subset_edgeSet.mp (hE ▸ hUG)
  let owner : Sym2 (Fin n) → Fin n := fun e =>
    if he : e ∈ U then (mem_biUnion.mp he).choose else ⟨0, hn0⟩
  have chosen (e : Sym2 (Fin n)) (he : e ∈ U) : e ∈ M (owner e) := by
    simp only [owner, dif_pos he]
    exact (mem_biUnion.mp he).choose_spec.2
  let col : Fin n → Fin n → Fin n := fun a b => owner s(a,b)
  have keep {a b} (hab : H.Adj a b) : s(a,b) ∈ M (col a b) :=
    chosen _ ((fromEdgeSet_adj _).mp hab).1
  refine ⟨H, col, ⊥, ?_, by simp, ?_, ?_, ?_⟩
  · rw [hE, Set.ncard_coe_finset]
    exact hd
  · intro a b _
    unfold col
    rw [Sym2.eq_swap]
  · intro v x y hvx hvy he
    have hx := keep hvx
    rw [he] at hx
    exact (hm (col v y)).2.1 v x y hx (keep hvy)
  · intro a b c d t he
    have hx := keep t.2.1
    rw [he] at hx
    exact ((hm (col c d)).2.2 a b c d
      ⟨t.1, sub t.2.1, sub t.2.2.1, sub t.2.2.2.1, sub t.2.2.2.2⟩ hx
        (keep t.2.2.2.1)).elim

/-- The host criterion is necessary too. First take an independent set
of parent edges, before seeing the forbidden set. Some color then has
enough unused edges, still safe with respect to the original host. -/
theorem necessary : OMA.R_Erdos810_erdos_810_R3.H2 → H2 := by
  classical
  rintro ⟨C, hC, ev⟩
  let K := C * (1 + 2 * C ^ 2)
  refine ⟨2 * K, by unfold K; positivity, ?_⟩
  filter_upwards [ev, eventually_gt_atTop 0] with n hn hn0
  obtain ⟨G, col, F, hd, hf, hs, hp, ho⟩ := hn
  obtain ⟨I, hi, hb⟩ := OMA.R_Erdos810_erdos_810_R3.selection G.edgeSet F
  rw [Set.fintypeCard_eq_ncard] at hb
  have hi' : n ^ 2 ≤ K * I.card :=
    OMA.R_Erdos810_erdos_810_R3.density_transfer hd hf hb
  let T : Finset (Sym2 (Fin n)) := I.image Subtype.val
  have ht : T.card = I.card := card_image_of_injective _ Subtype.val_injective
  have htG : (↑T : Set (Sym2 (Fin n))) ⊆ G.edgeSet := by
    intro e he
    obtain ⟨a, _, rfl⟩ := mem_image.mp he
    exact a.property
  have keep (e : Sym2 (Fin n)) (he : e ∈ T) (h : e ∈ G.edgeSet) :
      (⟨e, h⟩ : G.edgeSet) ∈ I := by
    obtain ⟨x, hx, hxe⟩ := mem_image.mp he
    exact (show x = ⟨e, h⟩ from Subtype.ext hxe) ▸ hx
  refine ⟨G, ?_⟩
  intro U hu
  have size : n ^ 2 ≤ 2 * K * (T \ U).card := by
    rw [← ht] at hi'
    have hle := hi'.trans (Nat.mul_le_mul_left K
      (show T.card ≤ (T \ U).card + U.card from card_le_card_sdiff_add_card))
    rw [mul_add] at hle
    rw [mul_assoc] at hu ⊢
    omega
  let χ : Sym2 (Fin n) → Fin n :=
    Sym2.lift ⟨fun a b => min (col a b) (col b a), fun _ _ => min_comm _ _⟩
  let B := fun i => (T \ U).filter (fun e => χ e = i)
  have hsum : (∑ i, (B i).card) = (T \ U).card := by
    unfold B
    rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem (fun _ _ => mem_univ _)]
  have large : ∃ i ∈ (univ : Finset (Fin n)), n ≤ 2 * K * (B i).card := by
    have hn' : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn0⟩, mem_univ _⟩
    apply Finset.exists_le_of_sum_le hn' (f := fun _ => n)
      (g := fun i => 2 * K * (B i).card)
    rw [← Finset.mul_sum, hsum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← sq]
    exact size
  obtain ⟨i, _, big⟩ := large
  have hsub : B i ⊆ T := fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).1
  have colB {a b : Fin n} (h : s(a,b) ∈ B i) : G.Adj a b ∧ col a b = i := by
    have hab := G.mem_edgeSet.mp (htG (hsub h))
    exact ⟨hab, by simpa [χ, hs a b hab] using (mem_filter.mp h).2⟩
  refine ⟨B i, ⟨fun _ h => htG (hsub h), ?_, ?_⟩, ?_, big⟩
  · intro v x y hx hy
    exact hp v x y (colB hx).1 (colB hy).1 ((colB hx).2.trans (colB hy).2.symm)
  · intro a b c d t h₁ h₂
    have adj := ho a b c d t ((colB h₁).2.trans (colB h₂).2.symm)
    exact (F.isIndepSet_iff.mp hi) (keep _ (hsub h₁) t.2.1)
      (keep _ (hsub h₂) t.2.2.2.1) adj.ne adj
  · exact sdiff_disjoint.mono_left (filter_subset _ _)

theorem equivalence : OMA.R_Erdos810_erdos_810_R3.H2 ↔ H2 :=
  ⟨necessary, main packing⟩

end OMA.R_Erdos810_erdos_810_R3_H2_R1
