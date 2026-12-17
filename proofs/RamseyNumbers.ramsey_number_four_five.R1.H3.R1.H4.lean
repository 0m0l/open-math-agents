import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H3_R1

/-! Sparse triangle-free neighborhoods. Uses the merged R1 and R1.H3.R1 Ramsey reductions (Apache-2.0). -/
open Finset SimpleGraph
open OMA.R_RamseyNumbers_ramsey_number_four_five_R1
namespace SparseNeighborhood
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
private def nbr (T : Finset V) (x : V) := T.filter (G.Adj x)
private def rest (T : Finset V) (x : V) := (T.erase x).filter (fun y ↦ ¬ G.Adj x y)
private def mass (T : Finset V) := ∑ x ∈ T, (nbr G T x).card
private def Free (T : Finset V) (k : ℕ) := ∀ S ⊆ T, ¬ G.IsNClique k S

private lemma rest_free {T : Finset V} {v : V} (hv : v ∈ T) {k : ℕ}
    (h : Free Gᶜ T (k+1)) : Free Gᶜ (rest G T v) k := by
  intro S hS hc
  apply h (insert v S) (insert_subset hv (fun x hx ↦ mem_of_mem_erase (mem_filter.mp (hS hx)).1))
  apply hc.insert
  intro x hx
  obtain ⟨hm, hn⟩ := mem_filter.mp (hS hx)
  exact (G.compl_adj _ _).mpr ⟨(mem_erase.mp hm).1.symm, hn⟩

private lemma rest_sub (T : Finset V) (v : V) : rest G T v ⊆ T :=
  fun _ hx ↦ mem_of_mem_erase (mem_filter.mp hx).1

private lemma split_size {T : Finset V} {v : V} (hv : v ∈ T) :
    (nbr G T v).card + (rest G T v).card + 1 = T.card := by
  have h := card_filter_add_card_filter_not (s := T.erase v) (G.Adj v)
  have he : (T.erase v).filter (G.Adj v) = nbr G T v := by
    ext x
    simp only [nbr, mem_filter, mem_erase]
    exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨h.2.ne.symm, h.1⟩, h.2⟩⟩
  rw [he, card_erase_of_mem hv] at h
  have := card_pos.mpr ⟨v, hv⟩
  unfold rest
  omega

private lemma mass_split {T : Finset V} {v : V} (hv : v ∈ T) (tri : Free G T 3) :
    mass G T = mass G (rest G T v) + 2 * ∑ x ∈ nbr G T v, (nbr G T x).card := by
  let N := nbr G T v
  let B := T.filter (fun x ↦ ¬ G.Adj v x)
  let R := rest G T v
  have cut (f : V → ℕ) : (∑ x ∈ N, f x) + (∑ x ∈ B, f x) = ∑ x ∈ T, f x :=
    sum_filter_add_sum_filter_not T (G.Adj v) f
  have deg (x : V) : (nbr G N x).card + (nbr G B x).card = (nbr G T x).card := by
    simpa only [nbr, card_eq_sum_ones, sum_filter] using
      cut (fun y ↦ if G.Adj x y then 1 else 0)
  have onlyB (x : V) (hx : x ∈ N) : nbr G N x = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨hyN, hxy⟩ := mem_filter.mp hy
    obtain ⟨hyT, hvy⟩ := mem_filter.mp hyN
    obtain ⟨hxT, hvx⟩ := mem_filter.mp hx
    exact tri {v,x,y} (insert_subset hv (insert_subset hxT (singleton_subset_iff.mpr hyT))) (is3Clique_triple_iff.mpr ⟨hvx,hvy,hxy⟩)
  have eqN (x : V) (hx : x ∈ N) : (nbr G T x).card = (nbr G B x).card := by
    simpa [onlyB x hx] using (deg x).symm
  have swap : (∑ x ∈ N, (nbr G B x).card) = ∑ y ∈ B, (nbr G N y).card := by
    have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := N) (t := B) G.Adj
    refine h.trans (sum_congr rfl (fun y _ ↦ congrArg card ?_))
    ext x
    simp [bipartiteBelow, nbr, G.adj_comm y x]
  have er : B.erase v = R := by
    ext x
    simp only [B, R, rest, mem_erase, mem_filter, and_assoc]
  have erdeg (x : V) (hx : x ∈ B) : nbr G R x = nbr G B x := by
    rw [← er]
    ext y
    simp only [nbr, mem_filter, mem_erase]
    refine ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨?_, h.1⟩, h.2⟩⟩
    rintro rfl
    exact (mem_filter.mp hx).2 h.2.symm
  have ev : nbr G B v = ∅ := by
    ext x
    simp [nbr, B]
  have hB : v ∈ B := mem_filter.mpr ⟨hv, G.loopless.irrefl v⟩
  have eqB : (∑ x ∈ B, (nbr G B x).card) = mass G R := by
    unfold mass
    rw [← sum_erase_add _ _ hB, ev, card_empty, add_zero, er]
    exact sum_congr rfl (fun x hx ↦ congrArg card (erdeg x (mem_of_mem_erase (er.symm ▸ hx))).symm)
  have hpart := cut (fun x ↦ (nbr G T x).card)
  have he := sum_congr (s₁ := B) rfl (fun x _ ↦ (deg x).symm)
  rw [sum_add_distrib, ← swap, eqB, ← sum_congr (s₁ := N) rfl eqN] at he
  change mass G T = mass G R + 2 * ∑ x ∈ N, (nbr G T x).card
  unfold mass at *
  omega

private lemma sparse_rest {T : Finset V} (nonempty : T.Nonempty) (tri : Free G T 3)
    (d : ℕ) (hd : 2 ≤ d) (lo : ∀ v ∈ T, d ≤ (nbr G T v).card)
    (upper : mass G T ≤ T.card * d + 2) :
    ∃ v ∈ T, (nbr G T v).card = d ∧ mass G (rest G T v) + 2 * (d*d) ≤ T.card * d := by
  let D := fun x ↦ (nbr G T x).card
  let extra := fun x ↦ D x - d
  have rep (s : Finset V) (sub : s ⊆ T) :
      (∑ x ∈ s, D x) = s.card*d + ∑ x ∈ s, extra x := by
    have e (x : V) (hx : x ∈ s) : D x = d + extra x := by
      have := lo x (sub hx)
      dsimp [D, extra]
      omega
    simp only [sum_congr rfl e, sum_add_distrib, sum_const, smul_eq_mul]
  have all := rep T (Subset.rfl)
  change (∑ x ∈ T, D x) ≤ _ at upper
  have budget : (∑ x ∈ T, extra x) ≤ 2 := by omega
  have subN (x : V) : nbr G T x ⊆ T := filter_subset _ _
  by_cases high : ∃ y ∈ T, d < D y
  · obtain ⟨y, hy, dy⟩ := high
    obtain ⟨x, hx, dx⟩ : ∃ x ∈ nbr G T y, D x = d := by
      by_contra! bad
      have ones : ∀ x ∈ nbr G T y, 1 ≤ extra x := by
        intro x hx
        have ha := lo x (subN y hx)
        have hb := bad x hx
        change d ≤ D x at ha
        dsimp only [extra]
        omega
      have hle := sum_le_sum ones
      simp only [sum_const, smul_eq_mul, mul_one] at hle
      have hle' := sum_le_sum_of_subset (f := extra) (subN y)
      change d < (nbr G T y).card at dy
      omega
    have hxT := subN y hx
    have hyN : y ∈ nbr G T x := mem_filter.mpr ⟨hy, (mem_filter.mp hx).2.symm⟩
    have someEx := single_le_sum (f := extra) (fun i _ ↦ Nat.zero_le (extra i)) hyN
    have pos : 1 ≤ extra y := by dsimp only [extra]; omega
    have r := rep (nbr G T x) (subN x)
    change (nbr G T x).card = d at dx
    rw [dx] at r
    have hs := mass_split G hxT tri
    change (∑ i ∈ T, D i) = _ + 2 * ∑ i ∈ nbr G T x, D i at hs
    exact ⟨x,hxT,dx,by omega⟩
  · push Not at high
    have constD (x : V) (hx : x ∈ T) : D x = d := le_antisymm (high x hx) (lo x hx)
    obtain ⟨x, hx⟩ := nonempty
    have dx := constD x hx
    have hs := mass_split G hx tri
    change (∑ i ∈ T, D i) = _ + 2 * ∑ i ∈ nbr G T x, D i at hs
    rw [sum_congr rfl constD, sum_congr rfl (fun i hi ↦ constD i (subN x hi))] at hs
    simp only [sum_const, smul_eq_mul] at hs
    change (nbr G T x).card = d at dx
    rw [dx] at hs
    exact ⟨x,hx,dx,by omega⟩

private lemma rest_bound {n k m : ℕ} (rule : RamseyNumbers.IsGraphRamsey m 3 k)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {T : Finset (Fin n)} {v : Fin n}
    (hv : v ∈ T) (tri : Free G T 3) (ind : Free Gᶜ T (k+1)) :
    (rest G T v).card < m := by
  by_contra! h
  obtain ⟨f,hf⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin m)
    (s := rest G T v) (by simpa using h)
  let Q := G.comap f
  let e : Q ↪g G := SimpleGraph.Embedding.comap f G
  let ec : Qᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv e
  have sub (S : Finset (Fin m)) : S.map f ⊆ rest G T v := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_map.mp hz
    exact hf ⟨i,rfl⟩
  apply rule Q
  exact ⟨fun S hS ↦ tri _ ((sub S).trans (rest_sub G T v)) (map_clique e hS),
    fun S hS ↦ rest_free G hv ind _ (sub S) (map_clique ec hS)⟩

private lemma three_two : RamseyNumbers.IsGraphRamsey 3 3 2 := by
  rintro Q ⟨tri,ind⟩
  have h := cliqueFree_two.mp ind
  have e : Q = ⊤ := by simpa using congrArg (fun G : SimpleGraph (Fin 3) ↦ Gᶜ) h
  subst Q
  exact tri univ ⟨fun _ _ _ _ h ↦ h, by simp⟩

private lemma eight_mass {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {T : Finset (Fin n)} (size : T.card = 8) (tri : Free G T 3) (ind : Free Gᶜ T 4) :
    18 < mass G T := by
  by_contra! small
  have lo (v) (hv : v ∈ T) : 2 ≤ (nbr G T v).card := by
    have := rest_bound six_works hv tri ind
    have := split_size G hv
    omega
  obtain ⟨v,hv,dv,bound⟩ := sparse_rest G (card_pos.mp (by omega)) tri 2 (by decide) lo (by omega)
  let R := rest G T v
  have sr : R.card = 5 := by
    have := split_size G hv
    change (rest G T v).card = 5
    omega
  have triR : Free G R 3 := fun S hs ↦ tri S (hs.trans (rest_sub G T v))
  have indR : Free Gᶜ R 3 := rest_free G hv ind
  have loR (x) (hx : x ∈ R) : 2 ≤ (nbr G R x).card := by
    have := rest_bound three_two hx triR indR
    have := split_size G hx
    omega
  have hsum := sum_le_sum loR
  simp only [sum_const, smul_eq_mul, sr] at hsum
  change 5 * 2 ≤ mass G (rest G T v) at hsum
  omega

end SparseNeighborhood
open SparseNeighborhood

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H3_R1.H4 := by
  classical
  intro G _ noInd T size tri _ degrees _ count
  let D := fun v ↦ (nbr G T v).card
  have lo (v) (hv : v ∈ T) : 3 ≤ D v := (degrees v hv).1
  have hi (v) (hv : v ∈ T) : D v ≤ 4 := (degrees v hv).2.1
  have upper : mass G T ≤ T.card * 3 + 2 := by
    let p := fun x ↦ D x = 3
    have eq3 (x) (hx : x ∈ T.filter p) : D x = 3 := (mem_filter.mp hx).2
    have eq4 (x) (hx : x ∈ T.filter (fun v ↦ ¬p v)) : D x = 4 := by
      obtain ⟨hx,ne⟩ := mem_filter.mp hx
      have := lo x hx
      have := hi x hx
      change D x ≠ 3 at ne
      omega
    have h := sum_filter_add_sum_filter_not T p D
    rw [sum_congr rfl eq3, sum_congr rfl eq4] at h
    simp only [sum_const, smul_eq_mul] at h
    have hc := card_filter_add_card_filter_not (s := T) p
    change (T.filter p).card = 10 ∨ (T.filter p).card = 12 at count
    change (∑ v ∈ T, D v) ≤ _
    omega
  obtain ⟨v,hv,dv,b⟩ := sparse_rest G (card_pos.mp (by omega)) tri 3 (by decide) lo upper
  have sr : (rest G T v).card = 8 := by have := split_size G hv; omega
  have ind : Free Gᶜ T 5 := fun S _ h ↦ noInd S h
  have := eight_mass sr (fun S hs ↦ tri S (hs.trans (rest_sub G T v))) (rest_free G hv ind)
  omega
