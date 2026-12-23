import OMAReductions.R_Erdos1020_erdos_1020_R2

-- Reduction Erdos1020.erdos_1020.R2.H2.R1 of step Erdos1020.erdos_1020.R2.H2
-- Credit: @jaredsaintaubin

/-!
# Paying for proper traces at the first star point

On the core of size `m = r(s+1)-1`, the full edges `A` determine the family
`P` of unfillable punctures of size `r-1`. A positive proper trace belongs
to the maximal mixed family exactly when all its penultimate supersets are
punctures. The intersecting puncture case satisfies the bound by averaging.

The remaining goals compare all proper completions with the number of missing
full edges plus the excess of the star over the clique. Write `q = n-1-m` and
let `c` be the number of singleton traces. The missing singleton traces save
`(s-c) * q.choose (r-2)` between the last clique point and the first star point.
When this pays the previous clique lead, only a previous overweight completion
family or an overweight uniform row of rank between three and `r-1` can remain.

The trace lifting and fiber count are adapted from @andrewleber's merged
`Erdos1020.erdos_1020.R1.H2.R1.H2.R2` reduction. The parent reduction by
@aptimass supplies shifting, graph bounds and binomial comparisons, and uses
permutation-counting lemmas adapted from @Mapika.
-/

namespace OMA.R_Erdos1020_erdos_1020_R2_H2_R1

namespace CrossoverTrace

open Finset OMA.R_Erdos1020_erdos_1020_R2.Shifting

private lemma mem_support {n k : ℕ} {a : Fin k → Finset (Fin n)} {v : Fin n} :
    v ∈ (univ.biUnion a) ↔ ∃ i, v ∈ a i := by simp

private lemma collision_bound {n r k : ℕ} {a : Fin k → Finset (Fin n)}
    (hsize : ∀ i, (a i).card = r) {i j : Fin k} (hij : i ≠ j) {v : Fin n}
    (hi : v ∈ a i) (hj : v ∈ a j) : ((univ.biUnion a)).card < r * k := by
  classical
  let b := Function.update a i ((a i).erase v)
  have hsub : (univ.biUnion a) ⊆ (univ.biUnion b) := by
    intro x hx
    obtain ⟨s, hs⟩ := mem_support.1 hx
    apply mem_support.2
    by_cases hsi : s = i
    · subst s
      by_cases hxv : x = v
      · exact ⟨j, by simpa [b, hij.symm, hxv] using hj⟩
      · exact ⟨i, by simpa [b, hxv] using hs⟩
    · exact ⟨s, by simpa [b, hsi] using hs⟩
  have hlt : (∑ s, (b s).card) < ∑ s : Fin k, r := by
    apply sum_lt_sum
    · intro s _
      by_cases hsi : s = i
      · subst s; simp [b, card_erase_of_mem hi, hsize]
      · simp [b, hsi, hsize]
    · exact ⟨i, mem_univ _, by simpa [b, ← hsize i] using card_erase_lt_of_mem hi⟩
  have h := (card_le_card hsub).trans (card_biUnion_le (s := univ) (t := b))
  exact h.trans_lt (by simpa [Nat.mul_comm] using hlt)

private lemma improve {n r k : ℕ} {F : Finset (Finset (Fin n))} (hs : (∀ i j : Fin n, i < j → ∀ e ∈ F, j ∈ e → i ∉ e → insert i (e.erase j) ∈ F))
    {a : Fin k → Finset (Fin n)} (ha : ∀ i, a i ∈ F) (hr : ∀ i, (a i).card = r)
    (hsep : (∀ i j, i ≠ j → ∀ v ∈ a i, v ∈ a j → r*k-1 ≤ v.val)) {i j : Fin k} (hij : i ≠ j) {v : Fin n}
    (hi : v ∈ a i) (hj : v ∈ a j) :
    ∃ b : Fin k → Finset (Fin n), (∀ s, b s ∈ F) ∧ (∀ i j, i ≠ j → ∀ v ∈ b i, v ∈ b j → r*k-1 ≤ v.val) ∧
      ((univ.biUnion a)).card < ((univ.biUnion b)).card := by
  classical
  have hsmall := collision_bound hr hij hi hj
  have hlarge := hsep i j hij v hi hj
  have hnot : ¬Iic v ⊆ (univ.biUnion a) := by
    intro hsub
    have hcount := card_le_card hsub
    rw [Fin.card_Iic] at hcount
    omega
  obtain ⟨u, huv, hu⟩ := Finset.not_subset.1 hnot
  have hv : v ∈ (univ.biUnion a) := mem_support.2 ⟨i, hi⟩
  have huv' : u < v := lt_of_le_of_ne (mem_Iic.1 huv) (fun he => hu (he ▸ hv))
  have hau (s) : u ∉ a s := fun hh => hu (mem_support.2 ⟨s, hh⟩)
  let b := Function.update a i (insert u ((a i).erase v))
  have hback (s x) (hx : x ∈ b s) (hxu : x ≠ u) : x ∈ a s := by
    by_cases he : s = i
    · subst s
      exact (mem_erase.1 (show x ∈ (a i).erase v by simpa [b, hxu] using hx)).2
    · simpa [b, he] using hx
  have only (s) (hx : u ∈ b s) : s = i := by
    by_contra hsi
    exact hau s (by simpa [b, hsi] using hx)
  refine ⟨b, fun s => ?_, ?_, ?_⟩
  · by_cases he : s = i
    · subst s; simpa [b] using hs u v huv' (a i) (ha i) hi (hau i)
    · simpa [b, he] using ha s
  · intro s t hst x hxs hxt
    have hxu : x ≠ u := fun eh => by
      subst x
      exact hst ((only s hxs).trans (only t hxt).symm)
    exact hsep s t hst x (hback s x hxs hxu) (hback t x hxt hxu)
  · have hsub : insert u ((univ.biUnion a)) ⊆ (univ.biUnion b) := by
      intro x hx
      apply mem_support.2
      rcases mem_insert.1 hx with rfl | hx
      · exact ⟨i, by simp [b]⟩
      obtain ⟨s, hs'⟩ := mem_support.1 hx
      by_cases hsi : s = i
      · subst s
        by_cases hxv : x = v
        · exact ⟨j, by simpa [b, hij.symm, hxv] using hj⟩
        · exact ⟨i, by simp [b, hxv, hs']⟩
      · exact ⟨s, by simpa [b, hsi] using hs'⟩
    simpa [card_insert_of_notMem hu] using card_le_card hsub

/-- To detect a k-matching in a shifted r-uniform family, it suffices that the
k edges have pairwise disjoint traces on vertices 0 through rk−2. -/
private theorem matching_of_separated {n r k : ℕ} {F : Finset (Finset (Fin n))} (hs : (∀ i j : Fin n, i < j → ∀ e ∈ F, j ∈ e → i ∉ e → insert i (e.erase j) ∈ F))
    (hsize : (F : Set (Finset (Fin n))).Sized r) (hr : 0 < r)
    (a : Fin k → Finset (Fin n)) (ha : ∀ i, a i ∈ F) (hsep : (∀ i j, i ≠ j → ∀ v ∈ a i, v ∈ a j → r*k-1 ≤ v.val)) :
    F.HasHypergraphMatching k := by
  classical
  let U := univ.filter fun b : Fin k → Finset (Fin n) => (∀ i, b i ∈ F) ∧ (∀ i j, i ≠ j → ∀ v ∈ b i, v ∈ b j → r*k-1 ≤ v.val)
  have hau : a ∈ U := mem_filter.2 ⟨mem_univ _, ha, hsep⟩
  obtain ⟨b, hb, hmax⟩ := exists_max_image U (fun b => ((univ.biUnion b)).card) ⟨a, hau⟩
  obtain ⟨hbF,hbSep⟩ := (mem_filter.1 hb).2
  have hdis : Pairwise (fun i j => Disjoint (b i) (b j)) := by
    intro i j hij
    rw [disjoint_left]
    intro x hxi hxj
    obtain ⟨c, hc, hcs, hlt⟩ := improve hs hbF (fun i => hsize (hbF i)) hbSep hij hxi hxj
    exact hlt.not_ge (hmax c (mem_filter.2 ⟨mem_univ _, hc, hcs⟩))
  have hinj : Function.Injective b := by
    intro i j he
    by_contra hij
    have hd : Disjoint (b i) (b j) := hdis hij
    rw [he, disjoint_self] at hd
    have hh := hsize (hbF j)
    simp [show b j = ∅ from hd] at hh
    omega
  refine ⟨univ.image b, ?_, by simp [card_image_of_injective _ hinj], ?_⟩
  · intro e he
    obtain ⟨i, _, rfl⟩ := mem_image.1 he
    exact hbF i
  · intro s hs' t ht hst
    obtain ⟨i, _, rfl⟩ := mem_image.1 hs'
    obtain ⟨j, _, rfl⟩ := mem_image.1 ht
    exact hdis (fun he => hst (congrArg b he))

private theorem indexed_matching {n k : ℕ} {F : Finset (Finset (Fin n))}
    (hm : F.HasHypergraphMatching k) :
    ∃ a : Fin k → Finset (Fin n), (∀ i, a i ∈ F) ∧ Pairwise (fun i j => Disjoint (a i) (a j)) := by
  obtain ⟨M, hM, hcard, hdis⟩ := hm
  let e := (Fintype.equivFinOfCardEq (show Fintype.card (↑M : Type) = k by simpa using hcard)).symm
  refine ⟨fun i => (e i).val, fun i => hM (e i).prop, fun i j hij => ?_⟩
  exact hdis (e i).prop (e j).prop (fun he => hij (e.injective (Subtype.ext he)))

private theorem no_matching_traces {n r k : ℕ} {F : Finset (Finset (Fin n))} (hs : (∀ i j : Fin n, i < j → ∀ e ∈ F, j ∈ e → i ∉ e → insert i (e.erase j) ∈ F))
    (hsize : (F : Set (Finset (Fin n))).Sized r) (hr : 0 < r) (hm : ¬F.HasHypergraphMatching k)
    (w : Fin n) (hw : w.val = r*k-1) :
    ¬(F.image fun e => e ∩ Iio w).HasHypergraphMatching k := by
  intro ht
  obtain ⟨t, htF, hd⟩ := indexed_matching ht
  have hpre (i) := mem_image.1 (htF i)
  choose a ha hat using hpre
  apply hm (matching_of_separated hs hsize hr a ha ?_)
  intro i j hij v hi hj
  by_contra! hlow
  have hv : v ∈ Iio w := mem_Iio.2 (show v.val < w.val by omega)
  exact disjoint_left.1 (hd hij) (hat i ▸ mem_inter.2 ⟨hi, hv⟩) (hat j ▸ mem_inter.2 ⟨hj, hv⟩)

private theorem trace_nonempty {n r k : ℕ} {F : Finset (Finset (Fin n))} (hs : (∀ i j : Fin n, i < j → ∀ e ∈ F, j ∈ e → i ∉ e → insert i (e.erase j) ∈ F))
    (hsize : (F : Set (Finset (Fin n))).Sized r) (hr : 0 < r) (hm : ¬F.HasHypergraphMatching k)
    (w : Fin n) (hw : w.val = r*k-1) {e : Finset (Fin n)} (he : e ∈ F) :
    (e ∩ Iio w).Nonempty := by
  by_contra h0
  apply hm (matching_of_separated hs hsize hr (fun _ => e) (fun _ => he) ?_)
  intro _ _ _ v hv _
  by_contra! hlow
  exact h0 ⟨v, mem_inter.2 ⟨hv, mem_Iio.2 (show v.val < w.val by omega)⟩⟩

/-- Count the possible tails separately for every distinct trace. -/
private theorem trace_weight {n r : ℕ} (F : Finset (Finset (Fin n)))
    (hsize : (F : Set (Finset (Fin n))).Sized r) (B : Finset (Fin n)) :
    F.card ≤ ∑ t ∈ F.image (· ∩ B), (n - B.card).choose (r - t.card) := by
  classical
  conv_lhs => rw [card_eq_sum_card_image (· ∩ B) F]
  apply sum_le_sum
  intro t _
  let fiber := F.filter (fun e => e ∩ B = t)
  have hm : ∀ e ∈ fiber, e \ B ∈ Bᶜ.powersetCard (r - t.card) := by
    intro e he
    obtain ⟨heF, het⟩ := mem_filter.1 he
    apply mem_powersetCard.2
    refine ⟨fun x hx => mem_compl.2 (mem_sdiff.1 hx).2, ?_⟩
    have hh := card_sdiff_add_card_inter e B
    rw [het, hsize heF] at hh
    omega
  have hinj : Set.InjOn (fun e => e \ B) (fiber : Set (Finset (Fin n))) := by
    intro e he f hf hef
    have hte := (mem_filter.1 he).2
    have htf := (mem_filter.1 hf).2
    change e \ B = f \ B at hef
    rw [← sdiff_union_inter e B, ← sdiff_union_inter f B, hef, hte, htf]
  calc
    fiber.card = (fiber.image fun e => e \ B).card := (card_image_of_injOn hinj).symm
    _ ≤ (Bᶜ.powersetCard (r - t.card)).card := card_le_card (image_subset_iff.2 hm)
    _ = _ := by simp [card_compl]

/-- Replacing an outside point by an inside point extends any trace of size below r. -/
private theorem trace_extend {n r : ℕ} {F : Finset (Finset (Fin n))} (hs : (∀ i j : Fin n, i < j → ∀ e ∈ F, j ∈ e → i ∉ e → insert i (e.erase j) ∈ F))
    (hsize : (F : Set (Finset (Fin n))).Sized r) (w : Fin n)
    {t : Finset (Fin n)} (ht : t ∈ F.image (· ∩ Iio w)) (hsmall : t.card < r)
    {i : Fin n} (hi : i ∈ Iio w) (hit : i ∉ t) :
    insert i t ∈ F.image (· ∩ Iio w) := by
  obtain ⟨e,he,rfl⟩ := mem_image.1 ht
  have hne : i ∉ e := fun h => hit (mem_inter.2 ⟨h,hi⟩)
  have hsub : ¬e ⊆ Iio w := fun h => by
    rw [inter_eq_left.2 h, hsize he] at hsmall
    exact hsmall.false
  obtain ⟨j,hj,hjw⟩ := not_subset.1 hsub
  have hij : i < j := (mem_Iio.1 hi).trans_le (le_of_not_gt (fun h => hjw (mem_Iio.2 h)))
  refine mem_image.2 ⟨_, hs i j hij e he hj hne, ?_⟩
  ext x
  by_cases hx : x = i
  · subst x; simp [hi]
  by_cases hxj : x = j
  · subst x; simp [hx, hjw]
  · simp [hx, hxj]

/-- The traces of a shifted model are nonempty, stay closed under one-point extensions
up to rank `r`, and admit no `k`-matching. Their completion weights bound the original size. -/
theorem exists_weighted_trace {n r k : ℕ} (hr : 3 ≤ r) (hk : 2 ≤ k) (hn : r*k ≤ n)
    (F : Finset (Finset (Fin n))) (sized : ∀ e ∈ F, e.card = r)
    (free : ¬ F.HasHypergraphMatching k) :
    ∃ (B : Finset (Fin n)) (G : Finset (Finset (Fin n))), B.card = r*k-1 ∧
      (∀ t ∈ G, t ⊆ B ∧ t.Nonempty ∧ t.card ≤ r) ∧
      (∀ t ∈ G, t.card < r → ∀ x ∈ B, x ∉ t → insert x t ∈ G) ∧
      ¬ G.HasHypergraphMatching k ∧
      F.card ≤ ∑ t ∈ G, (n - B.card).choose (r - t.card) := by
  classical
  obtain ⟨S, hcard, hsize, hfree, hstable⟩ := exists_shifted r k F sized free
  have hshift (i j : Fin n) (hij : i < j) (e : Finset (Fin n)) (he : e ∈ S)
      (hj : j ∈ e) (hi : i ∉ e) : insert i (e.erase j) ∈ S := by
    have h := shifted_mem S hstable e he i j hij hi hj
    convert h using 1
    ext x
    by_cases hx : x = i
    · subst x
      simp [hij.ne]
    · simp [hx, and_comm]
  have hs : (S : Set (Finset (Fin n))).Sized r := fun e he => hsize e he
  have hr0 : 0 < r := by omega
  have hprod : 0 < r*k := Nat.mul_pos hr0 (by omega)
  let w : Fin n := ⟨r*k-1, by omega⟩
  let B := Iio w
  refine ⟨B, S.image (· ∩ B), by simp [B, w], ?_, ?_,
    no_matching_traces hshift hs hr0 hfree w rfl, ?_⟩
  · intro t ht
    obtain ⟨e, he, rfl⟩ := mem_image.mp ht
    exact ⟨inter_subset_right, trace_nonempty hshift hs hr0 hfree w rfl he,
      (card_le_card inter_subset_left).trans_eq (hsize e he)⟩
  · intro t ht small x hx fresh
    exact trace_extend hshift hs w ht small hx fresh
  · rw [← hcard]
    exact trace_weight S hs B

/-- A common weighted upper bound for the mixed trace families bounds the extremal number. -/
theorem f_le_of_weighted_trace {n r k bound : ℕ} (hr : 3 ≤ r) (hk : 2 ≤ k) (hn : r*k ≤ n)
    (weighted : ∀ (B : Finset (Fin n)) (G : Finset (Finset (Fin n))), B.card = r*k-1 →
      (∀ t ∈ G, t ⊆ B ∧ t.Nonempty ∧ t.card ≤ r) →
      (∀ t ∈ G, t.card < r → ∀ x ∈ B, x ∉ t → insert x t ∈ G) →
      ¬ G.HasHypergraphMatching k →
      (∑ t ∈ G, (n - B.card).choose (r - t.card)) ≤ bound) :
    Erdos1020.f n r k ≤ bound := by
  apply f_le_forall
  intro F sub free
  obtain ⟨B, G, cardB, rank, extend, matching, cardF⟩ :=
    exists_weighted_trace hr hk hn F (fun _ he => (mem_powersetCard.mp (sub he)).2) free
  exact cardF.trans (weighted B G cardB rank extend matching)

end CrossoverTrace

namespace UniformResiduals

open Finset
open scoped Classical

private theorem insert_disjoint_block {α : Type*} [DecidableEq α]
    {M : Finset (Finset α)} {E : Finset α}
    (h : (M : Set (Finset α)).Pairwise Disjoint) (hE : ∀ T ∈ M, Disjoint E T) :
    (↑(insert E M) : Set (Finset α)).Pairwise Disjoint := by
  intro A ha B hb hab
  rcases mem_insert.mp ha with rfl | haM <;> rcases mem_insert.mp hb with rfl | hbM
  · exact (hab rfl).elim
  · exact hE B hbM
  · exact (hE A haM).symm
  · exact h haM hbM hab

/-- Fit disjoint full blocks in any core with enough vertices. -/
private theorem full_layer_matching {α : Type*} [DecidableEq α] (Q : Finset α) (r s : ℕ)
    (hr : 0 < r) (room : r * s ≤ Q.card) : (Q.powersetCard r).HasHypergraphMatching s := by
  classical
  induction s generalizing Q with
  | zero => exact ⟨∅, empty_subset _, card_empty, by simp⟩
  | succ s ih =>
    rw [Nat.mul_succ] at room
    obtain ⟨E, hEQ, hEr⟩ := exists_subset_card_eq (s := Q) (n := r) (by omega)
    obtain ⟨M, hM, hc, hd⟩ := ih (Q \ E) (by rw [card_sdiff_of_subset hEQ, hEr]; omega)
    have avoid (T) (hT : T ∈ M) : Disjoint E T :=
      disjoint_left.mpr (fun _ he ht => (mem_sdiff.mp ((mem_powersetCard.mp (hM hT)).1 ht)).2 he)
    have E_not : E ∉ M := fun h => (card_pos.mp (hEr.trans_gt hr)).ne_empty
      (disjoint_self.mp (avoid E h))
    exact ⟨insert E M, insert_subset (mem_powersetCard.mpr ⟨hEQ, hEr⟩)
      (hM.trans (powersetCard_mono sdiff_subset)), by rw [card_insert_of_notMem E_not, hc],
      insert_disjoint_block hd avoid⟩

/-- A matching of short traces can be chosen full when unused core vertices
may be added to a trace. -/
private theorem fill_matching {α : Type*} [DecidableEq α] (Q : Finset α)
    (H : Finset (Finset α)) (r s : ℕ) (room : r * s ≤ Q.card)
    (sized : ∀ E ∈ H, E ⊆ Q ∧ E.card ≤ r)
    (up : ∀ E ∈ H, E.card < r → ∀ x ∈ Q, x ∉ E → insert x E ∈ H)
    (matching : H.HasHypergraphMatching s) :
    (H ∩ Q.powersetCard r).HasHypergraphMatching s := by
  classical
  let candidates := H.powerset.filter (fun M : Finset (Finset α) =>
    M.card = s ∧ (M : Set (Finset α)).Pairwise Disjoint)
  have existsM : candidates.Nonempty := by
    obtain ⟨M, hM, hc, hd⟩ := matching
    exact ⟨M, mem_filter.mpr ⟨mem_powerset.mpr hM, hc, hd⟩⟩
  obtain ⟨M, hm, maximal⟩ := candidates.exists_max_image (fun M => ∑ A ∈ M, A.card) existsM
  obtain ⟨hMH, hc, hd⟩ := mem_filter.mp hm
  have sub := mem_powerset.mp hMH
  refine ⟨M, ?_, hc, hd⟩
  intro E hE
  refine mem_inter.mpr ⟨sub hE, mem_powersetCard.mpr ⟨(sized E (sub hE)).1, ?_⟩⟩
  by_contra hbad
  have small : E.card < r := lt_of_le_of_ne (sized E (sub hE)).2 hbad
  have total : (M.biUnion id).card < Q.card := by
    have hsum : (∑ A ∈ M, A.card) < ∑ _A ∈ M, r :=
      sum_lt_sum (fun A h => (sized A (sub h)).2) ⟨E, hE, small⟩
    rw [sum_const, hc, smul_eq_mul, Nat.mul_comm] at hsum
    have hcount : (M.biUnion id).card = ∑ A ∈ M, A.card := card_biUnion hd
    omega
  obtain ⟨x, hxQ, hx⟩ := not_subset.mp (fun (h : Q ⊆ M.biUnion id) => total.not_ge (card_le_card h))
  have fresh (A) (hA : A ∈ M) : x ∉ A := fun h => hx (mem_biUnion.mpr ⟨A, hA, h⟩)
  let E' := insert x E
  have enlarged : E' ∈ H := up E (sub hE) small x hxQ (fresh E hE)
  have E'_not : E' ∉ M.erase E :=
    fun h => fresh E' (mem_of_mem_erase h) (mem_insert_self _ _)
  have separated (A) (hA : A ∈ M.erase E) : Disjoint E' A := by
    apply disjoint_left.mpr
    intro y hy hyA
    rcases mem_insert.mp hy with rfl | he
    · exact fresh A (mem_of_mem_erase hA) hyA
    · exact disjoint_left.mp (hd hE (mem_of_mem_erase hA) (ne_of_mem_erase hA).symm) he hyA
  have alt : insert E' (M.erase E) ∈ candidates := by
    apply mem_filter.mpr
    exact ⟨mem_powerset.mpr (insert_subset enlarged ((erase_subset _ _).trans sub)),
      by rw [card_insert_of_notMem E'_not, card_erase_add_one hE, hc],
      insert_disjoint_block (fun _ ha _ hb h => hd (mem_of_mem_erase ha) (mem_of_mem_erase hb) h)
        separated⟩
  have upper := maximal _ alt
  rw [sum_insert E'_not] at upper
  have old := sum_erase_add M (fun A : Finset α => A.card) hE
  have extra : E'.card = E.card + 1 := card_insert_of_notMem (fresh E hE)
  omega

/-- A matching outside a fixed set can be padded using only vertices outside that set. -/
private theorem fill_matching_avoiding {α : Type*} [DecidableEq α] (Q T : Finset α)
    (H : Finset (Finset α)) (r s : ℕ) (room : r * s ≤ (Q \ T).card)
    (sized : ∀ E ∈ H, E ⊆ Q ∧ E.card ≤ r)
    (up : ∀ E ∈ H, E.card < r → ∀ x ∈ Q, x ∉ E → insert x E ∈ H)
    (matching : (H.filter (Disjoint T)).HasHypergraphMatching s) :
    ((H ∩ Q.powersetCard r).filter (Disjoint T)).HasHypergraphMatching s := by
  classical
  have sub_out {E : Finset α} (h : E ∈ H.filter (Disjoint T)) : E ⊆ Q \ T := by
    obtain ⟨he, hd⟩ := mem_filter.mp h
    intro x hx
    exact mem_sdiff.mpr ⟨(sized E he).1 hx, fun hT => disjoint_left.mp hd hT hx⟩
  obtain ⟨M, hM, hc, hd⟩ := fill_matching (Q \ T) (H.filter (Disjoint T)) r s room
    (fun E he => ⟨sub_out he, (sized E (mem_filter.mp he).1).2⟩) (by
      intro E he small x hx fresh
      obtain ⟨hin, hdis⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨up E hin small x (mem_sdiff.mp hx).1 fresh,
        disjoint_left.mpr (fun y hy hy' => (mem_insert.mp hy').elim
          (fun hyx => (mem_sdiff.mp hx).2 (hyx ▸ hy)) (disjoint_left.mp hdis hy))⟩) matching
  refine ⟨M, ?_, hc, hd⟩
  intro E hE
  obtain ⟨hem, hrank⟩ := mem_inter.mp (hM hE)
  obtain ⟨hin, hdis⟩ := mem_filter.mp hem
  exact mem_filter.mpr ⟨mem_inter.mpr ⟨hin, powersetCard_mono sdiff_subset hrank⟩, hdis⟩

private theorem excludes_avoiding {α : Type*} [DecidableEq α] {H : Finset (Finset α)}
    {T : Finset α} {s : ℕ} (hT : T ∈ H) (hne : T.Nonempty)
    (free : ¬ H.HasHypergraphMatching (s + 1)) :
    ¬ (H.filter (Disjoint T)).HasHypergraphMatching s := by
  classical
  rintro ⟨M, hM, hc, hd⟩
  have sep (E) (he : E ∈ M) := (mem_filter.mp (hM he)).2
  have fresh : T ∉ M := fun h => hne.ne_empty (disjoint_self.mp (sep T h))
  apply free
  refine ⟨insert T M, insert_subset hT (hM.trans (filter_subset _ _)),
    by rw [card_insert_of_notMem fresh, hc], ?_⟩
  intro A ha B hb hab
  rcases mem_insert.mp ha with rfl | haM <;> rcases mem_insert.mp hb with rfl | hbM
  · exact (hab rfl).elim
  · exact sep B hbM
  · exact (sep A haM).symm
  · exact hd haM hbM hab

private theorem missing_witness {α : Type*} [DecidableEq α] {s : ℕ}
    (H : Finset (Finset α)) (free : ¬ H.HasHypergraphMatching (s + 1))
    (E : Finset α) (creates : (insert E H).HasHypergraphMatching (s + 1)) :
    (H.filter (Disjoint E)).HasHypergraphMatching s := by
  classical
  obtain ⟨M, hM, hc, hd⟩ := creates
  have uses : E ∈ M := by
    by_contra h
    apply free
    exact ⟨M, fun A hA => (mem_insert.mp (hM hA)).resolve_left (fun he => h (he ▸ hA)), hc, hd⟩
  refine ⟨M.erase E, ?_, by have := card_erase_add_one uses; omega, ?_⟩
  · intro A hA
    exact mem_filter.mpr ⟨(mem_insert.mp (hM (mem_of_mem_erase hA))).resolve_left (ne_of_mem_erase hA),
      hd uses (mem_of_mem_erase hA) (ne_of_mem_erase hA).symm⟩
  · intro A hA B hB hne
    exact hd (mem_of_mem_erase hA) (mem_of_mem_erase hB) hne

/-- Maximality among families on positive ranks forces closure under supersets. -/
private theorem maximal_extension {α : Type*} [DecidableEq α] (B : Finset α)
    (G : Finset (Finset α)) (r s : ℕ)
    (sized : ∀ T ∈ G, T ⊆ B ∧ T.Nonempty ∧ T.card ≤ r)
    (free : ¬ G.HasHypergraphMatching (s + 1)) :
    ∃ H : Finset (Finset α), G ⊆ H ∧
      (∀ T ∈ H, T ⊆ B ∧ T.Nonempty ∧ T.card ≤ r) ∧
      (∀ T ∈ H, ∀ D ⊆ B, T ⊆ D → D.card ≤ r → D ∈ H) ∧
      ¬ H.HasHypergraphMatching (s + 1) ∧
      ∀ T ⊆ B, T.Nonempty → T.card ≤ r → T ∉ H →
        (H.filter (Disjoint T)).HasHypergraphMatching s := by
  classical
  let U := B.powerset.filter (fun T => T.Nonempty ∧ T.card ≤ r)
  have memU (T) : T ∈ U ↔ T ⊆ B ∧ T.Nonempty ∧ T.card ≤ r := by simp [U]
  let candidates := U.powerset.filter (fun H => G ⊆ H ∧ ¬ H.HasHypergraphMatching (s + 1))
  have start : G ∈ candidates := mem_filter.mpr
    ⟨mem_powerset.mpr (fun T ht => (memU T).2 (sized T ht)), Subset.rfl, free⟩
  obtain ⟨H, hH, maximal⟩ := candidates.exists_max_image Finset.card ⟨G, start⟩
  obtain ⟨hHU, hGH, hfree⟩ := mem_filter.mp hH
  have sub := mem_powerset.mp hHU
  have witness (T) (ht : T ∈ U) (absent : T ∉ H) :
      (H.filter (Disjoint T)).HasHypergraphMatching s := by
    apply missing_witness H hfree
    by_contra safe
    have enlarged : insert T H ∈ candidates := mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset ht sub), hGH.trans (subset_insert _ _), safe⟩
    have le := maximal _ enlarged
    rw [card_insert_of_notMem absent] at le
    omega
  refine ⟨H, hGH, fun T ht => (memU T).1 (sub ht), ?_, hfree,
    fun T hT hne hcard => witness T ((memU T).2 ⟨hT, hne, hcard⟩)⟩
  intro T ht D hDB hTD hcard
  have hne := ((memU T).1 (sub ht)).2.1
  by_contra absent
  obtain ⟨M, hM, hc, hd⟩ := witness D ((memU D).2 ⟨hDB, hne.mono hTD, hcard⟩) absent
  apply excludes_avoiding ht hne hfree
  refine ⟨M, ?_, hc, hd⟩
  intro E he
  obtain ⟨hin, hdis⟩ := mem_filter.mp (hM he)
  exact mem_filter.mpr ⟨hin, hdis.mono_left hTD⟩

/-- The complement of a full matching avoiding `T` is a penultimate set containing `T`. -/
private theorem matching_residual {α : Type*} [DecidableEq α] {B T : Finset α}
    {A : Finset (Finset α)} {r s : ℕ} (core : B.card = r * (s + 1) - 1)
    (full : A ⊆ B.powersetCard r) (hT : T ⊆ B)
    (avoids : (A.filter (Disjoint T)).HasHypergraphMatching s) :
    ∃ R ∈ B.powersetCard (r - 1), T ⊆ R ∧ (A.filter (Disjoint R)).HasHypergraphMatching s := by
  classical
  obtain ⟨M, hM, hc, hd⟩ := avoids
  have rank (E) (he : E ∈ M) := mem_powersetCard.mp (full (mem_filter.mp (hM he)).1)
  have union_sub : M.biUnion id ⊆ B := by
    intro x hx
    obtain ⟨E, he, hxE⟩ := mem_biUnion.mp hx
    exact (rank E he).1 hxE
  have count : (M.biUnion id).card = ∑ E ∈ M, E.card := card_biUnion hd
  have total : ∑ E ∈ M, E.card = ∑ _E ∈ M, r := sum_congr rfl (fun E he => (rank E he).2)
  let R := B \ M.biUnion id
  refine ⟨R, mem_powersetCard.mpr ⟨sdiff_subset, ?_⟩, ?_, M, ?_, hc, hd⟩
  · simp only [R, card_sdiff_of_subset union_sub, count, total, sum_const, hc, smul_eq_mul]
    rw [core, Nat.mul_succ, Nat.mul_comm s r]
    omega
  · intro x hx
    refine mem_sdiff.mpr ⟨hT hx, ?_⟩
    rintro h
    obtain ⟨E, he, hxE⟩ := mem_biUnion.mp h
    exact disjoint_left.mp (mem_filter.mp (hM he)).2 hx hxE
  · intro E he
    refine mem_filter.mpr ⟨(mem_filter.mp (hM he)).1, disjoint_left.mpr ?_⟩
    intro x hx hxE
    exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨E, he, hxE⟩)

/-- A pair of uniform rows reconstructs a matching-free extension of any bounded
positive-rank family on the truncated core. All lower rows are specified by the
penultimate row. Membership in that row is determined by full matchings alone. -/
theorem exists_model {α : Type*} [DecidableEq α] (B : Finset α) (G : Finset (Finset α))
    (r s : ℕ) (hr : 0 < r) (core : B.card = r * (s + 1) - 1)
    (sized : ∀ T ∈ G, T ⊆ B ∧ T.Nonempty ∧ T.card ≤ r)
    (free : ¬ G.HasHypergraphMatching (s + 1)) :
    ∃ A P : Finset (Finset α),
      let K := A ∪ B.powerset.filter (fun T =>
        T.card < r ∧ ∀ R ∈ B.powersetCard (r - 1), T ⊆ R → R ∈ P)
      A ⊆ B.powersetCard r ∧ P ⊆ B.powersetCard (r - 1) ∧ A.HasHypergraphMatching s ∧
      (∀ R, R ∈ P ↔ R ∈ B.powersetCard (r - 1) ∧ ¬ (A.filter (Disjoint R)).HasHypergraphMatching s) ∧
      (∀ R ∈ P, ∀ D ∈ B.powersetCard r, R ⊆ D → D ∈ A) ∧ G ⊆ K ∧
      (∀ T ∈ K, T ⊆ B ∧ T.Nonempty ∧ T.card ≤ r) ∧
      (∀ T ∈ K, ∀ D ⊆ B, T ⊆ D → D.card ≤ r → D ∈ K) ∧
      ¬ K.HasHypergraphMatching (s + 1) ∧ K ∩ B.powersetCard r = A ∧
      K.filter (fun T => T.card = r - 1) = P := by
  classical
  obtain ⟨H, hGH, hsize, upper, hfree, witness⟩ := maximal_extension B G r s sized free
  let A := H ∩ B.powersetCard r
  let P := H ∩ B.powersetCard (r - 1)
  have room : r * s ≤ B.card := by rw [core, Nat.mul_succ]; omega
  have up (T) (ht : T ∈ H) (small : T.card < r) (x) (hx : x ∈ B) (fresh : x ∉ T) :
      insert x T ∈ H := by
    apply upper T ht (insert x T) (insert_subset hx (hsize T ht).1) (subset_insert _ _)
    rw [card_insert_of_notMem fresh]
    omega
  have size' (T) (ht : T ∈ H) := And.intro (hsize T ht).1 (hsize T ht).2.2
  have matching : A.HasHypergraphMatching s := by
    apply fill_matching B H r s room size' up
    by_cases all : B.powersetCard r ⊆ H
    · obtain ⟨M, hM, hc, hd⟩ := full_layer_matching B r s hr room
      exact ⟨M, hM.trans all, hc, hd⟩
    obtain ⟨D, hD, absent⟩ := not_subset.mp all
    obtain ⟨hDB, hDc⟩ := mem_powersetCard.mp hD
    obtain ⟨M, hM, hc, hd⟩ := witness D hDB (card_pos.mp (by omega)) hDc.le absent
    exact ⟨M, hM.trans (filter_subset _ _), hc, hd⟩
  have outside (T) (hT : T ⊆ B) (small : T.card < r) (absent : T ∉ H) :
      (A.filter (Disjoint T)).HasHypergraphMatching s := by
    by_cases empty : T = ∅
    · subst T
      simpa using matching
    have room' : r * s ≤ (B \ T).card := by
      rw [card_sdiff_of_subset hT, core, Nat.mul_succ]
      omega
    exact fill_matching_avoiding B T H r s room' size' up
      (witness T hT (nonempty_iff_ne_empty.mpr empty) small.le absent)
  have inside (T) (ht : T ∈ H) : ¬ (A.filter (Disjoint T)).HasHypergraphMatching s := by
    rintro ⟨M, hM, hc, hd⟩
    apply excludes_avoiding ht (hsize T ht).2.1 hfree
    refine ⟨M, ?_, hc, hd⟩
    intro E he
    obtain ⟨hin, hdis⟩ := mem_filter.mp (hM he)
    exact mem_filter.mpr ⟨(mem_inter.mp hin).1, hdis⟩
  have pcrit (R) : R ∈ P ↔ R ∈ B.powersetCard (r - 1) ∧
      ¬ (A.filter (Disjoint R)).HasHypergraphMatching s := by
    constructor
    · intro h
      exact ⟨(mem_inter.mp h).2, inside R (mem_inter.mp h).1⟩
    · rintro ⟨hrank, avoid⟩
      refine mem_inter.mpr ⟨?_, hrank⟩
      by_contra absent
      obtain ⟨hRB, hsizeR⟩ := mem_powersetCard.mp hrank
      exact avoid (outside R hRB (by omega) absent)
  let K := A ∪ B.powerset.filter (fun T =>
    T.card < r ∧ ∀ R ∈ B.powersetCard (r - 1), T ⊆ R → R ∈ P)
  have recover : K = H := by
    ext T
    simp only [K, mem_union, mem_filter, mem_powerset]
    constructor
    · intro ht
      rcases ht with full | ⟨hTB, small, every⟩
      · exact (mem_inter.mp full).1
      by_contra absent
      obtain ⟨R, hrank, sub, avoids⟩ := matching_residual core inter_subset_right hTB
        (outside T hTB small absent)
      exact ((pcrit R).mp (every R hrank sub)).2 avoids
    · intro ht
      obtain ⟨hTB, _, hc⟩ := hsize T ht
      rcases hc.lt_or_eq with small | full
      · refine Or.inr ⟨hTB, small, ?_⟩
        intro R hrank hTR
        obtain ⟨hRB, hRc⟩ := mem_powersetCard.mp hrank
        exact mem_inter.mpr ⟨upper T ht R hRB hTR (by omega), hrank⟩
      · exact Or.inl (mem_inter.mpr ⟨ht, mem_powersetCard.mpr ⟨hTB, full⟩⟩)
  refine ⟨A, P, inter_subset_right, inter_subset_right, matching, pcrit, ?_, ?_⟩
  · intro R hR D hD hRD
    obtain ⟨hDB, hDc⟩ := mem_powersetCard.mp hD
    exact mem_inter.mpr ⟨upper R (mem_inter.mp hR).1 D hDB hRD hDc.le, hD⟩
  · change G ⊆ K ∧ (∀ T ∈ K, T ⊆ B ∧ T.Nonempty ∧ T.card ≤ r) ∧
      (∀ T ∈ K, ∀ D ⊆ B, T ⊆ D → D.card ≤ r → D ∈ K) ∧
      ¬ K.HasHypergraphMatching (s + 1) ∧ K ∩ B.powersetCard r = A ∧
      K.filter (fun T => T.card = r - 1) = P
    rw [recover]
    refine ⟨hGH, hsize, upper, hfree, rfl, ?_⟩
    ext T
    constructor
    · intro h
      obtain ⟨ht, hc⟩ := mem_filter.mp h
      exact mem_inter.mpr ⟨ht, mem_powersetCard.mpr ⟨(hsize T ht).1, hc⟩⟩
    · intro h
      obtain ⟨ht, hrank⟩ := mem_inter.mp h
      exact mem_filter.mpr ⟨ht, (mem_powersetCard.mp hrank).2⟩

end UniformResiduals

namespace CliqueDeficit.RowCharge

open Finset OMA.R_Erdos1020_erdos_1020_R2

private theorem missing_cell {α : Type*} [DecidableEq α] {s : ℕ} [NeZero s]
    (H : Finset (Finset α)) (free : ¬ H.HasHypergraphMatching (s+1))
    (R : Fin (s+1) → Finset α) (X : Fin s → α) (inject : Function.Injective X)
    (apart : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (fresh : ∀ i j, X j ∉ R i)
    (u : Fin (s+1)) (hu : R u ∈ H) (t : Fin s) :
    ∃ j : Fin s, insert (X (j+t)) (R (u.succAbove j)) ∉ H := by
  classical
  by_contra! all
  let g (j : Fin s) := insert (X (j+t)) (R (u.succAbove j))
  have sep (j : Fin s) : Disjoint (R u) (g j) := by
    apply disjoint_left.mpr
    intro y hy h
    rcases mem_insert.mp h with rfl | h'
    · exact fresh _ _ hy
    · exact disjoint_left.mp (apart _ _ (u.ne_succAbove j)) hy h'
  have hpair (i j : Fin s) (hne : i ≠ j) : Disjoint (g i) (g j) := by
    apply disjoint_left.mpr
    intro y hi hj
    rcases mem_insert.mp hi with he | hr <;> rcases mem_insert.mp hj with he' | hr'
    · exact hne (add_right_cancel (inject (he.symm.trans he')))
    · exact fresh _ _ (he ▸ hr')
    · exact fresh _ _ (he' ▸ hr)
    · exact disjoint_left.mp (apart _ _ (Fin.succAbove_right_injective.ne hne)) hr hr'
  have nonempty (j : Fin s) : (g j).Nonempty := ⟨_, mem_insert_self _ _⟩
  have ginj : Function.Injective g := by
    intro i j eq
    by_contra ne
    have h := hpair i j ne
    rw [eq, disjoint_self_iff_empty] at h
    exact (nonempty j).ne_empty h
  have un : R u ∉ univ.image g := by
    rintro hm
    obtain ⟨j, _, eq⟩ := mem_image.mp hm
    exact fresh u (j+t) (eq ▸ (mem_insert_self _ _ : X (j+t) ∈ g j))
  apply free
  refine ⟨insert (R u) (univ.image g), insert_subset hu ?_, ?_, ?_⟩
  · exact image_subset_iff.mpr (fun j _ => all j)
  · rw [card_insert_of_notMem un, card_image_of_injective _ ginj, card_univ, Fintype.card_fin]
  · intro A ha B hb hne
    rcases mem_insert.mp ha with a0 | a1
    · subst A
      obtain ⟨j, _, rfl⟩ := mem_image.mp ((mem_insert.mp hb).resolve_left hne.symm)
      exact sep j
    · obtain ⟨i, _, rfl⟩ := mem_image.mp a1
      rcases mem_insert.mp hb with b0 | b1
      · subst B
        exact (sep i).symm
      · obtain ⟨j, _, rfl⟩ := mem_image.mp b1
        exact hpair i j (fun h => hne (congrArg g h))

/-- If the table has a proper trace in some row, all cyclic diagonals of the
square table obtained by removing that row contain a missing full edge. -/
theorem board_deficit {α : Type*} [DecidableEq α] {s : ℕ} [NeZero s]
    (H : Finset (Finset α)) (free : ¬ H.HasHypergraphMatching (s+1))
    (R : Fin (s+1) → Finset α) (X : Fin s → α) (inject : Function.Injective X)
    (apart : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (fresh : ∀ i j, X j ∉ R i)
    (u : Fin (s+1)) (hu : R u ∈ H) :
    s ≤ (univ.filter (fun p : Fin (s+1) × Fin s => insert (X p.2) (R p.1) ∉ H)).card := by
  classical
  choose hit hhit using missing_cell H free R X inject apart fresh u hu
  let cell (t : Fin s) : Fin (s+1) × Fin s := (u.succAbove (hit t), hit t + t)
  have inj : Function.Injective cell := by
    intro t v h
    have j := Fin.succAbove_right_injective (congrArg Prod.fst h)
    have e : hit t + t = hit v + v := congrArg Prod.snd h
    rw [j] at e
    exact add_left_cancel e
  simpa using card_le_card_of_injOn (s := univ) cell
    (t := univ.filter (fun p : Fin (s+1) × Fin s => insert (X p.2) (R p.1) ∉ H))
    (fun t _ => mem_filter.mpr ⟨mem_univ _, hhit t⟩) inj.injOn

private theorem weighted_count {α : Type*} [DecidableEq α] [Fintype α]
    (B : Finset α) (l : ℕ) (hB : B.card = l) (F : Finset (Finset α))
    (sizes : ∀ A ∈ F, A.card = l) :
    (∑ π : Equiv.Perm α, if B.map π.toEmbedding ∈ F then 1 else 0) *
      (Fintype.card α).choose l = F.card * (Fintype.card α).factorial := by
  classical
  let c := (univ.filter (fun π : Equiv.Perm α => B.map π.toEmbedding = B)).card
  have pos : 0 < (Fintype.card α).choose l :=
    Nat.choose_pos (hB ▸ card_le_univ B)
  have h := D_cnt_mul B B l hB hB
  change c * _ = _ at h
  rw [← card_filter, D_cnt_family B F c]
  · rw [Nat.mul_assoc, h]
  · intro A ha
    apply Nat.eq_of_mul_eq_mul_right pos
    exact (D_cnt_mul B A l hB (sizes A ha)).trans h.symm

private theorem average {α I : Type*} [DecidableEq α] [Fintype α] [Fintype I]
    (B : I → Finset α) (l : ℕ) (hB : ∀ i, (B i).card = l) (F : Finset (Finset α))
    (sizes : ∀ A ∈ F, A.card = l) :
    (∑ π : Equiv.Perm α, (univ.filter (fun i => (B i).map π.toEmbedding ∈ F)).card) *
      (Fintype.card α).choose l = Fintype.card I * F.card * (Fintype.card α).factorial := by
  classical
  simp only [card_filter]
  rw [sum_comm, sum_mul]
  simp_rw [weighted_count _ l (hB _) F sizes]
  simp [Nat.mul_assoc]

/-- In a core of size `(p+1)(s+1)-1`, let `b` bound the matching number of
the rank-`p` traces. Then each such trace costs at least `s/b` missing
rank-`p+1` edges on average. This uses neither shifting nor saturation. -/
theorem matching_number_charge {α : Type*} [DecidableEq α] [Fintype α] (p s b : ℕ)
    (hp : 0 < p) (hs : 0 < s) (size : Fintype.card α = (p+1)*(s+1)-1)
    (H : Finset (Finset α)) (free : ¬ H.HasHypergraphMatching (s+1))
    (bounded : ∀ M ⊆ H.filter (fun A => A.card = p),
      (M : Set (Finset α)).Pairwise Disjoint → M.card ≤ b) :
    s * (H.filter (fun A => A.card = p)).card ≤
      b * ((univ : Finset α).powersetCard (p+1) \ H).card := by
  classical
  let _ : NeZero s := ⟨hs.ne'⟩
  let e : (Fin (s+1) × Fin p ⊕ Fin s) ≃ α := Fintype.equivOfCardEq (by
    simp [size, Nat.mul_add, Nat.mul_comm]
    omega)
  let R (i : Fin (s+1)) := (univ : Finset (Fin p)).image (fun j => e (Sum.inl (i,j)))
  let X (j : Fin s) := e (Sum.inr j)
  have hR (i : Fin (s+1)) : (R i).card = p := by
    have hinj : Function.Injective (fun j : Fin p => e (Sum.inl (i,j))) :=
      fun _ _ h => (Prod.mk.inj (Sum.inl.inj (e.injective h))).2
    simp [R, card_image_of_injective _ hinj]
  have inject : Function.Injective X := fun _ _ h => Sum.inr.inj (e.injective h)
  have apart (i j : Fin (s+1)) (ne : i ≠ j) : Disjoint (R i) (R j) := by
    apply disjoint_left.mpr
    rintro _ ha hb
    obtain ⟨a, _, rfl⟩ := mem_image.mp ha
    obtain ⟨c, _, eq⟩ := mem_image.mp hb
    exact ne (Prod.mk.inj (Sum.inl.inj (e.injective eq))).1.symm
  have fresh (i : Fin (s+1)) (j : Fin s) : X j ∉ R i := by
    intro h
    obtain ⟨a, _, eq⟩ := mem_image.mp h
    cases e.injective eq
  have rInj : Function.Injective R := by
    intro i j eq
    by_contra ne
    have dis := apart i j ne
    rw [eq, disjoint_self_iff_empty] at dis
    have := hR j
    rw [dis, card_empty] at this
    omega
  let L := H.filter (fun A => A.card = p)
  let D := (univ : Finset α).powersetCard (p+1) \ H
  let C (ij : Fin (s+1) × Fin s) := insert (X ij.2) (R ij.1)
  have hC (ij) : (C ij).card = p+1 := by
    rw [show C ij = _ from rfl, card_insert_of_notMem (fresh _ _), hR]
  let rows (π : Equiv.Perm α) := univ.filter (fun i => (R i).map π.toEmbedding ∈ L)
  let holes (π : Equiv.Perm α) := univ.filter (fun ij => (C ij).map π.toEmbedding ∈ D)
  have localBound (π : Equiv.Perm α) : s * (rows π).card ≤ b * (holes π).card := by
    let R' (i : Fin (s+1)) := (R i).map π.toEmbedding
    let X' (j : Fin s) := π (X j)
    have apart' (i j : Fin (s+1)) (ne : i ≠ j) : Disjoint (R' i) (R' j) :=
      (disjoint_map _).mpr (apart i j ne)
    have fresh' (i : Fin (s+1)) (j : Fin s) : X' j ∉ R' i := by
      simpa [R', X'] using fresh i j
    have rb : (rows π).card ≤ b := by
      have hb : ((rows π).image R').card ≤ b := by
        apply bounded
        · exact image_subset_iff.mpr (fun i hi => (mem_filter.mp hi).2)
        · intro A ha B hb hne
          obtain ⟨i, _, rfl⟩ := mem_image.mp ha
          obtain ⟨j, _, rfl⟩ := mem_image.mp hb
          exact apart' i j (fun h => hne (congrArg R' h))
      have rinj : Function.Injective R' := (map_injective π.toEmbedding).comp rInj
      rwa [card_image_of_injective _ rinj] at hb
    by_cases existsRow : (rows π).Nonempty
    · obtain ⟨u, hu⟩ := existsRow
      have gap := board_deficit H free R' X' (π.injective.comp inject) apart' fresh' u
        (mem_filter.mp (mem_filter.mp hu).2).1
      have heq : holes π = univ.filter (fun ij : Fin (s+1) × Fin s =>
          insert (X' ij.2) (R' ij.1) ∉ H) := by
        ext ij
        have good : (C ij).map π.toEmbedding ∈ (univ : Finset α).powersetCard (p+1) :=
          mem_powersetCard.mpr ⟨subset_univ _, (card_map _).trans (hC _)⟩
        simp only [holes, D, mem_filter, mem_univ, true_and, mem_sdiff, good]
        simp [C, X', R']
      rw [← heq] at gap
      simpa [Nat.mul_comm] using Nat.mul_le_mul rb gap
    · simp [Finset.not_nonempty_iff_eq_empty.mp existsRow]
  have total := sum_le_sum (s := (univ : Finset (Equiv.Perm α))) (fun π _ => localBound π)
  rw [← mul_sum, ← mul_sum] at total
  have hL := average R p hR L (fun A h => (mem_filter.mp h).2)
  have hD := average C (p+1) hC D (fun A h => (mem_powersetCard.mp (mem_sdiff.mp h).1).2)
  simp only [Fintype.card_fin, Fintype.card_prod] at hL hD
  change (∑ π, (rows π).card) * _ = _ at hL
  change (∑ π, (holes π).card) * _ = _ at hD
  have ratio : (Fintype.card α).choose (p+1) = s * (Fintype.card α).choose p := by
    simpa [size] using clique_identity (p+1) (s+1) (by omega) (by omega)
  let factor := (s+1)*s*(Fintype.card α).factorial
  have pos : 0 < factor := Nat.mul_pos (Nat.mul_pos (by omega) hs) (Nat.factorial_pos _)
  apply Nat.le_of_mul_le_mul_left (c := factor) _ pos
  change factor*(s*L.card) ≤ factor*(b*D.card)
  calc
    factor*(s*L.card) = s*(s*((s+1)*L.card*(Fintype.card α).factorial)) := by dsimp [factor]; ring
    _ = (s * ∑ π, (rows π).card) * (Fintype.card α).choose (p+1) := by rw [← hL, ratio]; ring
    _ ≤ (b * ∑ π, (holes π).card) * (Fintype.card α).choose (p+1) := Nat.mul_le_mul_right _ total
    _ = b * ((∑ π, (holes π).card) * (Fintype.card α).choose (p+1)) := by ring
    _ = factor*(b*D.card) := by rw [hD]; dsimp [factor]; ring

/-- Version for a specified core `Q` inside a larger ambient type. -/
theorem matching_number_charge_on {α : Type*} [DecidableEq α] (Q : Finset α) (p s b : ℕ)
    (hp : 0 < p) (hs : 0 < s) (size : Q.card = (p+1)*(s+1)-1)
    (H : Finset (Finset α)) (inside : ∀ A ∈ H, A ⊆ Q)
    (free : ¬ H.HasHypergraphMatching (s+1))
    (bounded : ∀ M ⊆ H.filter (fun A => A.card = p),
      (M : Set (Finset α)).Pairwise Disjoint → M.card ≤ b) :
    s * (H.filter (fun A => A.card = p)).card ≤ b * (Q.powersetCard (p+1) \ H).card := by
  classical
  let e : ↥Q ↪ α := Function.Embedding.subtype _
  let lift : Finset ↥Q ↪ Finset α := (mapEmbedding e).toEmbedding
  let G := univ.filter (fun A : Finset ↥Q => lift A ∈ H)
  have eqH : G.map lift = H := by
    ext A
    constructor
    · rintro h
      obtain ⟨B, hB, rfl⟩ := mem_map.mp h
      exact (mem_filter.mp hB).2
    · intro h
      have hl : lift (A.subtype (· ∈ Q)) = A := subtype_map_of_mem (inside A h)
      exact mem_map.mpr ⟨_, mem_filter.mpr ⟨mem_univ _, by rwa [hl]⟩, hl⟩
  have eqL : (G.filter (fun A => A.card = p)).map lift = H.filter (fun A => A.card = p) := by
    rw [← eqH, filter_map]
    simp [lift]
  have eqU : (univ : Finset ↥Q).map e = Q := by
    ext x
    constructor
    · intro h
      obtain ⟨y, _, rfl⟩ := mem_map.mp h
      exact y.property
    · exact fun h => mem_map.mpr ⟨⟨x, h⟩, mem_univ _, rfl⟩
  have eqD : (((univ : Finset ↥Q).powersetCard (p+1) \ G).map lift) = Q.powersetCard (p+1) \ H := by
    rw [Finset.map_sdiff, eqH]
    exact congrArg (· \ H) ((powersetCard_map e (p+1) univ).symm.trans (by rw [eqU]))
  have mpair (M : Finset (Finset ↥Q)) (hd : (M : Set (Finset ↥Q)).Pairwise Disjoint) :
      ((M.map lift : Finset (Finset α)) : Set (Finset α)).Pairwise Disjoint := by
    intro A ha B hb hne
    obtain ⟨a, ain, rfl⟩ := mem_map.mp ha
    obtain ⟨b, bin, rfl⟩ := mem_map.mp hb
    exact (disjoint_map e).mpr (hd ain bin (fun h => hne (congrArg lift h)))
  have localFree : ¬ G.HasHypergraphMatching (s+1) := by
    rintro ⟨M, sub, hc, hd⟩
    exact free ⟨M.map lift, eqH ▸ (map_subset_map.mpr sub), (card_map _).trans hc, mpair M hd⟩
  have localBound (M : Finset (Finset ↥Q)) (sub : M ⊆ G.filter (fun A => A.card = p))
      (hd : (M : Set (Finset ↥Q)).Pairwise Disjoint) : M.card ≤ b := by
    simpa using bounded (M.map lift) (eqL ▸ (map_subset_map.mpr sub)) (mpair M hd)
  have h := matching_number_charge p s b hp hs (by simpa only [Fintype.card_coe] using size)
    G localFree localBound
  rwa [← eqL, ← eqD, card_map, card_map]

/-- The hypothesis can also be supplied as the absence of a matching of
size `b+1`, the form used for the original matching problem. -/
theorem matching_number_charge_of_free_layer {α : Type*} [DecidableEq α]
    (Q : Finset α) (p s b : ℕ) (hp : 0 < p) (hs : 0 < s)
    (size : Q.card = (p+1)*(s+1)-1) (H : Finset (Finset α))
    (inside : ∀ A ∈ H, A ⊆ Q) (free : ¬ H.HasHypergraphMatching (s+1))
    (shortFree : ¬ (H.filter (fun A => A.card = p)).HasHypergraphMatching (b+1)) :
    s * (H.filter (fun A => A.card = p)).card ≤ b * (Q.powersetCard (p+1) \ H).card := by
  apply matching_number_charge_on Q p s b hp hs size H inside free
  intro M sub hd
  by_contra! big
  obtain ⟨T, sm, card⟩ := exists_subset_card_eq (s := M) (n := b+1) big
  exact shortFree ⟨T, sm.trans sub, card, fun _ ha _ hb hne => hd (sm ha) (sm hb) hne⟩

theorem intersecting_layer_charge {α : Type*} [DecidableEq α]
    (Q : Finset α) (p s : ℕ) (hp : 0 < p) (hs : 0 < s)
    (size : Q.card = (p+1)*(s+1)-1) (H : Finset (Finset α))
    (inside : ∀ A ∈ H, A ⊆ Q) (free : ¬ H.HasHypergraphMatching (s+1))
    (shortFree : ¬ (H.filter (fun A => A.card = p)).HasHypergraphMatching 2) :
    s * (H.filter (fun A => A.card = p)).card ≤ (Q.powersetCard (p+1) \ H).card := by
  simpa using matching_number_charge_of_free_layer Q p s 1 hp hs size H inside free shortFree

end CliqueDeficit.RowCharge

namespace ProperTraceWeight

open Finset

/-- Count containments between two consecutive layers of an upward-closed
family on a core, allowing the ambient label type to be larger than the core. -/
theorem layer_growth {α : Type*} [DecidableEq α] (B : Finset α) (H : Finset (Finset α))
    (r s : ℕ) (hB : B.card = r*(s+1)-1) (inside : ∀ T ∈ H, T ⊆ B)
    (up : ∀ T ∈ H, T.card < r → ∀ x ∈ B, x ∉ T → insert x T ∈ H)
    (j : ℕ) (hj : j+1 < r) :
    s * (H.filter (fun T => T.card = j)).card ≤ (H.filter (fun T => T.card = j+1)).card := by
  classical
  let row := fun i => H.filter (fun T => T.card = i)
  have count : (row j).card * (B.card-j) ≤ (row (j+1)).card * (j+1) := by
    apply card_mul_le_card_mul (fun T U : Finset α => T ⊆ U)
    · intro T ht
      obtain ⟨hTH, hsize⟩ := mem_filter.mp ht
      have inj : Set.InjOn (fun x => insert x T) (↑(B \ T) : Set α) :=
        fun x hx y hy he => (insert_inj (mem_sdiff.mp hx).2).mp he
      have sub : (B \ T).image (fun x => insert x T) ⊆
          (row (j+1)).bipartiteAbove (fun A D : Finset α => A ⊆ D) T := by
        intro D hd
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
        obtain ⟨hxB, hxT⟩ := mem_sdiff.mp hx
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨up T hTH (by omega) x hxB hxT,
          by rw [card_insert_of_notMem hxT, hsize]⟩, subset_insert _ _⟩
      have := card_le_card sub
      rwa [card_image_of_injOn inj, card_sdiff_of_subset (inside T hTH), hsize] at this
    · intro D hd
      have sub : (row j).bipartiteBelow (fun A U : Finset α => A ⊆ U) D ⊆ D.powersetCard j :=
        fun _ ht => mem_powersetCard.mpr ⟨(mem_filter.mp ht).2,
          (mem_filter.mp (mem_filter.mp ht).1).2⟩
      have := card_le_card sub
      simpa [card_powersetCard, (mem_filter.mp hd).2] using this
  have prod := Nat.mul_le_mul_right (s+1) (show j+1 ≤ r by omega)
  rw [Nat.succ_mul, Nat.mul_succ j s] at prod
  have scale : s*(j+1) ≤ B.card-j := by rw [Nat.mul_succ, Nat.mul_comm s j]; omega
  have lower := Nat.mul_le_mul_left (row j).card scale
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos j)
  calc (s * (row j).card) * (j+1) = (row j).card * (s*(j+1)) := by ring
       _ ≤ _ := lower.trans count

/-- Each consecutive weighted layer is at least four times the one below it. -/
private theorem four_choose (q s d : ℕ) (hq : q ≤ s/2 + 1) (hd : 1 ≤ d) :
    4 * q.choose (d+1) ≤ s * q.choose d := by
  have hratio : 2 * (q-d) ≤ s := by omega
  calc 4 * q.choose (d+1) ≤ 2 * (q.choose (d+1) * (d+1)) := by
         have := Nat.mul_le_mul_left (q.choose (d+1)) (show 2 ≤ d+1 by omega)
         omega
       _ = 2 * (q.choose d * (q-d)) := by rw [Nat.choose_succ_right_eq]
       _ = (2 * (q-d)) * q.choose d := by ring
       _ ≤ s * q.choose d := Nat.mul_le_mul_right _ hratio

theorem weighted_proper_bound (r s q : ℕ) (hr : 1 ≤ r) (a : ℕ → ℕ)
    (up : ∀ j, j+1 < r → s * a j ≤ a (j+1))
    (hq : q ≤ s/2 + 1) (hscale : 4*q ≤ 3*s) :
    (∑ j ∈ range r, a j * q.choose (r-j)) ≤ s * a (r-1) := by
  let row := fun j => a j * q.choose (r-j)
  have step (j) (hj : j+1 < r) : 4 * row j ≤ row (j+1) := by
    let d := r-(j+1)
    have hd : 1 ≤ d := by dsimp [d]; omega
    have e : r-j = d+1 := by dsimp [d]; omega
    change 4*(a j * q.choose (r-j)) ≤ a (j+1) * q.choose d
    rw [e]
    calc 4*(a j*q.choose (d+1)) = a j*(4*q.choose (d+1)) := by ring
         _ ≤ a j*(s*q.choose d) := Nat.mul_le_mul_left _ (four_choose q s d hq hd)
         _ = (s*a j)*q.choose d := by ring
         _ ≤ a (j+1)*q.choose d := Nat.mul_le_mul_right _ (up j hj)
  have earlierRows (z : ℕ) (hz : z < r) : 3 * (∑ j ∈ range z, row j) ≤ row z := by
    induction z with
    | zero => simp
    | succ z ih =>
      have := ih (by omega)
      have := step z hz
      rw [sum_range_succ, Nat.mul_add]
      omega
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  change (∑ j ∈ range (p+1), row j) ≤ s * a ((p+1)-1)
  rw [Nat.add_sub_cancel, sum_range_succ]
  have pre := earlierRows p (by omega)
  have last : row p = a p * q := by simp [row]
  have scale := Nat.mul_le_mul_right (a p) hscale
  rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm q (a p)] at scale
  rw [last] at pre ⊢
  omega

/-- At the first star point with `s = 2`, one extra rank contributes, and
the excess of the star size over the clique size pays for that entire rank. -/
theorem two_tail_weight (r : ℕ) (hr : 2 ≤ r) (a : ℕ → ℕ) :
    (∑ j ∈ range r, a j * (2 : ℕ).choose (r-j)) = 2 * a (r-1) + a (r-2) := by
  obtain ⟨p, rfl⟩ : ∃ p, r = p+2 := ⟨r-2, by omega⟩
  rw [sum_range_succ, sum_range_succ]
  have h0 : (∑ j ∈ range p, a j * (2 : ℕ).choose (p+2-j)) = 0 := sum_eq_zero
    (fun j hj => by rw [Nat.choose_eq_zero_of_lt (by have := mem_range.mp hj; omega)]; simp)
  rw [h0]
  simp [show p+2-p=2 by omega, show p+2-(p+1)=1 by omega]
  omega

theorem two_tail_star_gap (r : ℕ) (hr : 2 ≤ r) :
    let m := r*3-1
    (m+2).choose r - m.choose r = m.choose r + m.choose (r-2) := by
  dsimp only
  let m := r*3-1
  change (m+2).choose r - m.choose r = m.choose r + m.choose (r-2)
  have a := Nat.choose_succ_succ (m+1) (r-1)
  have b := Nat.choose_succ_succ m (r-2)
  have c := Nat.choose_succ_succ m (r-1)
  rw [show (r-1).succ = r by omega] at a c
  rw [show (r-2).succ = r-1 by omega] at b
  change (m+2).choose r = (m+1).choose (r-1) + (m+1).choose r at a
  change (m+1).choose (r-1) = m.choose (r-2) + m.choose (r-1) at b
  change (m+1).choose r = m.choose (r-1) + m.choose r at c
  have id : m.choose r = 2 * m.choose (r-1) :=
    OMA.R_Erdos1020_erdos_1020_R2.clique_identity r 3 (by omega) (by decide)
  omega

end ProperTraceWeight

namespace StarDescent

open Finset OMA.R_Erdos1020_erdos_1020_R2

private lemma vandermonde_range (m q r : ℕ) :
    (m + q).choose r = ∑ j ∈ range (r + 1), m.choose j * q.choose (r - j) := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- The reference family decomposes into its layers on the core. -/
theorem star_layers (m s q r : ℕ) :
    (m + q).choose r - (m - s + q).choose r =
      ∑ j ∈ range (r + 1), (m.choose j - (m-s).choose j) * q.choose (r-j) := by
  have per (j : ℕ) :
      (m.choose j - (m-s).choose j) * q.choose (r-j) + (m-s).choose j * q.choose (r-j) =
      m.choose j * q.choose (r-j) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.choose_le_choose j (Nat.sub_le _ _))]
  have h := sum_congr (s₁ := range (r+1)) rfl (fun j _ => per j)
  rw [sum_add_distrib, ← vandermonde_range, ← vandermonde_range] at h
  omega

/-- Sum a function of cardinality over the proper traces. -/
theorem proper_layers {α : Type*} (H : Finset (Finset α)) (r : ℕ) (g : ℕ → ℕ) :
    (∑ T ∈ H.filter (fun A => A.card < r), g T.card) =
      ∑ j ∈ range r, (H.filter (fun T => T.card = j)).card * g j := by
  classical
  have per (j : ℕ) : (H.filter (fun T => T.card = j)).card * g j =
      ∑ T ∈ H, if T.card = j then g j else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul]
  rw [sum_congr rfl (fun j _ => per j), sum_comm, sum_filter]
  apply sum_congr rfl
  intro T hT
  simp [Finset.mem_range]

private lemma row_identity {a b x y : ℕ} (hab : a ≤ b) (hxy : x ≤ y) :
    a*y + b*x + (b-a)*(y-x) = a*x + b*y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hxy
  simp only [Nat.add_sub_cancel_left]
  ring

/-- If all proper trace layers are below their star sizes, the missing
singleton layer gives an additional explicit decrease in the excess. -/
theorem singleton_saving (a : ℕ → ℕ) (m s r q u : ℕ) (hs : s ≤ m) (hr : 1 < r) (hqu : q ≤ u)
    (empty_one : a 1 = 0) (cap : ∀ j < r, a j ≤ m.choose j - (m-s).choose j) :
    let W := fun t => ∑ j ∈ range r, a j * t.choose (r-j)
    let S := fun t => (m + t).choose r - (m - s + t).choose r
    W u + S q + s * (u.choose (r-1) - q.choose (r-1)) ≤ W q + S u := by
  classical
  let b := fun j => m.choose j - (m-s).choose j
  let debt := fun j => (b j - a j) * (u.choose (r-j) - q.choose (r-j))
  have row (j : ℕ) (hj : j ∈ range r) :
      a j * u.choose (r-j) + b j * q.choose (r-j) + debt j =
      a j * q.choose (r-j) + b j * u.choose (r-j) := by
    have ha : a j ≤ b j := cap j (mem_range.mp hj)
    have hq := Nat.choose_le_choose (r-j) hqu
    exact row_identity ha hq
  have sumRows := sum_congr (s₁ := range r) rfl row
  simp only [sum_add_distrib] at sumRows
  have single := single_le_sum (f := debt) (fun j _ => Nat.zero_le (debt j)) (mem_range.mpr hr)
  have b1 : b 1 = s := by simp [b]; omega
  simp only [debt, empty_one, Nat.sub_zero, b1] at single
  change s * (u.choose (r-1) - q.choose (r-1)) ≤ ∑ j ∈ range r, debt j at single
  dsimp only
  rw [star_layers m s q r, star_layers m s u r, sum_range_succ, sum_range_succ]
  simp only [Nat.sub_self, Nat.choose_zero_right, Nat.mul_one]
  change (∑ j ∈ range r, a j * u.choose (r-j)) +
    ((∑ j ∈ range r, b j * q.choose (r-j)) + b r) + _ ≤
    (∑ j ∈ range r, a j * q.choose (r-j)) + ((∑ j ∈ range r, b j * u.choose (r-j)) + b r)
  omega

/-- Relabel a single layer on the core, as in the project's merged trace reduction. -/
lemma layer_le_f {N : ℕ} (B : Finset (Fin N)) (H : Finset (Finset (Fin N)))
    (inside : ∀ T ∈ H, T ⊆ B) (k j : ℕ) (free : ¬ H.HasHypergraphMatching k) :
    (H.filter (fun T => T.card = j)).card ≤ Erdos1020.f B.card j k := by
  classical
  let C := H.filter (fun T => T.card = j)
  let e := (B.orderEmbOfFin (rfl : B.card = B.card)).toEmbedding
  have ground : univ.map e = B := B.map_orderEmbOfFin_univ rfl
  have sub : C ⊆ B.powersetCard j := fun _ ht =>
    mem_powersetCard.mpr ⟨inside _ (mem_filter.mp ht).1, (mem_filter.mp ht).2⟩
  rw [← ground, powersetCard_map] at sub
  obtain ⟨L, hL, heq⟩ := subset_map_iff.mp sub
  have noMatch : ¬ L.HasHypergraphMatching k := by
    rintro ⟨M, hM, hc, hd⟩
    apply free
    refine ⟨M.map (mapEmbedding e).toEmbedding, ?_, (card_map _).trans hc, ?_⟩
    · have hsub : M.map (mapEmbedding e).toEmbedding ⊆ L.map (mapEmbedding e).toEmbedding :=
        map_subset_map.mpr hM
      rw [← heq] at hsub
      exact hsub.trans (filter_subset _ _)
    · intro A ha D hd' hne
      obtain ⟨a, haM, rfl⟩ := mem_map.mp ha
      obtain ⟨d, hdM, rfl⟩ := mem_map.mp hd'
      exact (disjoint_map e).mpr (hd haM hdM (fun h => hne (h ▸ rfl)))
  change C.card ≤ _
  rw [heq, card_map]
  exact le_f L hL noMatch

end StarDescent

namespace IntersectingStar

open Finset OMA.R_Erdos1020_erdos_1020_R2

private theorem weight_layers {α : Type*} (H : Finset (Finset α)) (r q : ℕ)
    (rank : ∀ T ∈ H, T.card ≤ r) :
    (∑ T ∈ H, q.choose (r-T.card)) =
      (∑ j ∈ range r, (H.filter (fun T => T.card = j)).card * q.choose (r-j)) +
        (H.filter (fun T => T.card = r)).card := by
  classical
  have eq : (H.filter fun A => A.card < r+1) = H := filter_true_of_mem
    (fun A hA => by have := rank A hA; omega)
  have layers := StarDescent.proper_layers H (r+1) (fun j => q.choose (r-j))
  rwa [eq, sum_range_succ, Nat.sub_self, Nat.choose_zero_right, Nat.mul_one] at layers

/-- Throughout the crossover window the total weight is at most the larger of the
clique and star constructions. Only the two-tail case with `s = 2` uses the star allowance. -/
theorem window_bound {N : ℕ} (B : Finset (Fin N)) (H : Finset (Finset (Fin N)))
    (r s q : ℕ) (hr : 2 ≤ r) (hs : 1 ≤ s) (hB : B.card = r*(s+1)-1)
    (sized : ∀ T ∈ H, T ⊆ B ∧ T.card ≤ r)
    (up : ∀ T ∈ H, T.card < r → ∀ x ∈ B, x ∉ T → insert x T ∈ H)
    (free : ¬ H.HasHypergraphMatching (s+1))
    (inter : ¬ (H.filter (fun T => T.card = r-1)).HasHypergraphMatching 2)
    (window : q ≤ s/2+1) :
    (∑ T ∈ H, q.choose (r-T.card)) ≤
      max (B.card.choose r) ((B.card+q).choose r - (B.card-s+q).choose r) := by
  classical
  let a := fun j => (H.filter (fun T => T.card = j)).card
  have inside := fun T h => (sized T h).1
  have rr : (r-1)+1 = r := by omega
  have charge := CliqueDeficit.RowCharge.intersecting_layer_charge B (r-1) s (by omega)
    (by omega) (by rwa [rr]) H inside free inter
  rw [rr] at charge
  have eq : B.powersetCard r ∩ H = H.filter (fun T => T.card = r) := by
    ext T
    exact ⟨fun h => mem_filter.mpr ⟨(mem_inter.mp h).2,
      (mem_powersetCard.mp (mem_inter.mp h).1).2⟩, fun h =>
      mem_inter.mpr ⟨mem_powersetCard.mpr ⟨inside T (mem_filter.mp h).1, (mem_filter.mp h).2⟩,
        (mem_filter.mp h).1⟩⟩
  have split := card_sdiff_add_card_inter (B.powersetCard r) H
  rw [eq, card_powersetCard] at split
  have paid : s*a (r-1) + a r ≤ B.card.choose r := by dsimp [a]; omega
  rw [weight_layers H r q (fun T h => (sized T h).2)]
  change (∑ j ∈ range r, a j * q.choose (r-j)) + a r ≤ _
  by_cases scale : 4*q ≤ 3*s
  · apply le_max_of_le_left
    have h := ProperTraceWeight.weighted_proper_bound r s q (by omega) a
      (ProperTraceWeight.layer_growth B H r s hB inside up) window scale
    omega
  by_cases one : s = 1
  · subst s
    have hq : q = 1 := by omega
    subst q
    apply le_max_of_le_left
    obtain ⟨p, rfl⟩ : ∃ p, r = p+1 := ⟨r-1, by omega⟩
    rw [sum_range_succ]
    have zero : (∑ j ∈ range p, a j * (1 : ℕ).choose (p+1-j)) = 0 := sum_eq_zero
      (fun j hj => by rw [Nat.choose_eq_zero_of_lt (by have := mem_range.mp hj; omega)]; simp)
    simpa [zero] using paid
  · have hsq : s = 2 ∧ q = 2 := by omega
    obtain ⟨rfl, rfl⟩ := hsq
    apply le_max_of_le_right
    rw [ProperTraceWeight.two_tail_weight r hr a]
    have gap := ProperTraceWeight.two_tail_star_gap r hr
    dsimp only at gap
    rw [← hB] at gap
    have base : 2 ≤ B.card := by rw [hB]; omega
    rw [Nat.sub_add_cancel base]
    have cap : a (r-2) ≤ B.card.choose (r-2) := by
      rw [← card_powersetCard (s := B)]
      apply card_le_card
      intro T ht
      exact mem_powersetCard.mpr ⟨inside T (mem_filter.mp ht).1, (mem_filter.mp ht).2⟩
    omega

end IntersectingStar

namespace PrimaryStar

open Finset OMA.R_Erdos1020_erdos_1020_R2

private theorem card_le_f_on {N : ℕ} {Q : Finset (Fin N)} {F : Finset (Finset (Fin N))}
    {r k : ℕ} (sub : F ⊆ Q.powersetCard r) (free : ¬ F.HasHypergraphMatching k) :
    F.card ≤ Erdos1020.f Q.card r k := by
  classical
  let e := (Q.orderEmbOfFin (rfl : Q.card = Q.card)).toEmbedding
  have ground : univ.map e = Q := Q.map_orderEmbOfFin_univ rfl
  rw [← ground, powersetCard_map] at sub
  obtain ⟨L, hL, eq⟩ := subset_map_iff.mp sub
  rw [eq, card_map]
  apply le_f L hL
  rintro ⟨M, hm, card, dis⟩
  apply free
  refine ⟨M.map (mapEmbedding e).toEmbedding, eq ▸ map_subset_map.mpr hm, (card_map _).trans card, ?_⟩
  intro A ha D hd ne
  obtain ⟨a, inA, rfl⟩ := mem_map.mp ha
  obtain ⟨d, inD, rfl⟩ := mem_map.mp hd
  exact (disjoint_map e).mpr (dis inA inD fun h => ne (h ▸ rfl))

/-- Complete each trace by arbitrary tail vertices. A matching of completed
edges gives equally many distinct traces because all traces are nonempty. -/
theorem weight_le_extremal {N : ℕ} (B : Finset (Fin N)) (K : Finset (Finset (Fin N)))
    (r k q : ℕ) (room : B.card+q ≤ N)
    (sized : ∀ T ∈ K, T ⊆ B ∧ T.Nonempty ∧ T.card ≤ r)
    (free : ¬ K.HasHypergraphMatching k) :
    (∑ T ∈ K, q.choose (r-T.card)) ≤ Erdos1020.f (B.card+q) r k := by
  classical
  obtain ⟨Q, bq, _, cardQ⟩ := exists_subsuperset_card_eq (subset_univ B) (Nat.le_add_right B.card q)
    (by simpa using room)
  let C := Q \ B
  have cardC : C.card = q := by simp [C, card_sdiff_of_subset bq, cardQ]
  let row (T : Finset (Fin N)) := (C.powersetCard (r-T.card)).image (T ∪ ·)
  let F := K.biUnion row
  have parts (T) (hT : T ∈ K) (U) (hU : U ∈ C.powersetCard (r-T.card)) :
      (T ∪ U) ∩ B = T ∧ (T ∪ U) \ B = U := by
    have hTB := (sized T hT).1
    have hUout (x) (hx : x ∈ U) := (mem_sdiff.mp ((mem_powersetCard.mp hU).1 hx)).2
    constructor <;> ext x <;> simp only [mem_inter, mem_sdiff, mem_union] <;>
      have ht := fun (hx : x ∈ T) => hTB hx <;> have hu := hUout x <;> tauto
  have trace (T) (hT : T ∈ K) (E) (he : E ∈ row T) : E ∩ B = T := by
    obtain ⟨U, hU, rfl⟩ := mem_image.mp he
    exact (parts T hT U hU).1
  have exactCard : F.card = ∑ T ∈ K, q.choose (r-T.card) := by
    rw [show F = K.biUnion row from rfl, card_biUnion (fun T hT D hD ne =>
      disjoint_left.mpr fun E hE hE' => ne ((trace T hT E hE).symm.trans (trace D hD E hE')))]
    apply sum_congr rfl
    intro T ht
    change ((C.powersetCard (r-T.card)).image (T ∪ ·)).card = _
    rw [card_image_of_injOn, card_powersetCard, cardC]
    intro U hu V hv eq
    exact (parts T ht U hu).2.symm.trans ((congrArg (· \ B) eq).trans (parts T ht V hv).2)
  have sub : F ⊆ Q.powersetCard r := by
    intro E he
    obtain ⟨T, ht, hrow⟩ := mem_biUnion.mp he
    obtain ⟨U, hu, rfl⟩ := mem_image.mp hrow
    have subU := (mem_powersetCard.mp hu).1
    have subT := (sized T ht).1
    have dis : Disjoint T U := disjoint_left.mpr fun x hx hx' => (mem_sdiff.mp (subU hx')).2 (subT hx)
    apply mem_powersetCard.mpr
    refine ⟨union_subset (subT.trans bq) (subU.trans sdiff_subset), ?_⟩
    rw [card_union_of_disjoint dis, (mem_powersetCard.mp hu).2]
    have := (sized T ht).2.2
    omega
  have projects {E} (he : E ∈ F) : E ∩ B ∈ K := by
    obtain ⟨T, ht, hrow⟩ := mem_biUnion.mp he
    rwa [trace T ht E hrow]
  have noMatch : ¬ F.HasHypergraphMatching k := by
    rintro ⟨M, hM, card, dis⟩
    have inj : Set.InjOn (· ∩ B) (↑M : Set (Finset (Fin N))) := by
      intro E he D hd eq
      by_contra ne
      obtain ⟨x,hx⟩ := (sized _ (projects (hM he))).2.1
      change E ∩ B = D ∩ B at eq
      exact disjoint_left.mp (dis he hd ne) (mem_inter.mp hx).1 (mem_inter.mp (eq ▸ hx)).1
    apply free
    refine ⟨M.image (· ∩ B), image_subset_iff.mpr (fun _ h => projects (hM h)),
      (card_image_of_injOn inj).trans card, ?_⟩
    intro T ht U hu ne
    obtain ⟨E, he, rfl⟩ := mem_image.mp ht
    obtain ⟨D, hd, rfl⟩ := mem_image.mp hu
    exact (dis he hd (fun h => ne (h ▸ rfl))).mono inter_subset_left inter_subset_left
  rw [← exactCard, ← cardQ]
  exact card_le_f_on sub noMatch

theorem singleton_cap {α : Type*} [DecidableEq α] (K : Finset (Finset α)) (s : ℕ)
    (free : ¬ K.HasHypergraphMatching (s+1)) : (K.filter (fun T => T.card = 1)).card ≤ s := by
  classical
  by_contra! big
  obtain ⟨M, sub, card⟩ := exists_subset_card_eq (s := K.filter (fun T => T.card = 1))
    (n := s+1) big
  apply free
  refine ⟨M, sub.trans (filter_subset _ _), card, ?_⟩
  intro T ht D hd ne
  obtain ⟨x, rfl⟩ := card_eq_one.mp (mem_filter.mp (sub ht)).2
  obtain ⟨y, rfl⟩ := card_eq_one.mp (mem_filter.mp (sub hd)).2
  exact disjoint_singleton.mpr fun h => ne (h ▸ rfl)

theorem split_weight {α : Type*} (K : Finset (Finset α)) (r q : ℕ)
    (rank : ∀ T ∈ K, T.Nonempty ∧ T.card ≤ r) :
    let L := K.filter (fun T => 2 ≤ T.card)
    (∑ T ∈ K, q.choose (r-T.card)) =
      (∑ T ∈ L.filter (fun T => T.card < r), q.choose (r-T.card)) +
      (L.filter (fun T => T.card = r)).card +
      (K.filter (fun T => T.card = 1)).card * q.choose (r-1) := by
  classical
  let L := K.filter (fun T => 2 ≤ T.card)
  let w := fun T : Finset α => q.choose (r-T.card)
  have hL := sum_filter_add_sum_filter_not K (fun T => 2 ≤ T.card) w
  have hF := sum_filter_add_sum_filter_not L (fun T => T.card < r) w
  have singles : K.filter (fun T => ¬ 2 ≤ T.card) = K.filter (fun T => T.card = 1) :=
    filter_congr fun T ht => by have := (rank T ht).1.card_pos; omega
  have full : L.filter (fun T => ¬ T.card < r) = L.filter (fun T => T.card = r) :=
    filter_congr fun T ht => by have := (rank T (mem_filter.mp ht).1).2; omega
  have constant (j) (A : Finset (Finset α)) :
      (∑ T ∈ A.filter (fun T => T.card = j), w T) =
      (A.filter (fun T => T.card = j)).card * q.choose (r-j) := by
    rw [sum_congr rfl (fun T ht => show w T = q.choose (r-j) by simp only [w, (mem_filter.mp ht).2]),
      sum_const, smul_eq_mul]
  rw [singles, constant] at hL
  rw [full, constant, Nat.sub_self, Nat.choose_zero_right, Nat.mul_one] at hF
  change (∑ T ∈ L, w T) + _ = _ at hL
  change (∑ T ∈ K, w T) = (∑ T ∈ L.filter (fun A => A.card < r), w T) +
    (L.filter (fun T => T.card = r)).card + _
  rw [← hL, ← hF]

end PrimaryStar

open Finset OMA.R_Erdos1020_erdos_1020_R2

/-- If the preceding model and its proper uniform rows obey their bounds,
the singleton credit suffices for the next star estimate. -/
private theorem star_from_local_rows {N : ℕ} (B : Finset (Fin N)) (K : Finset (Finset (Fin N)))
    (r s q : ℕ) (hr : 3 ≤ r) (hs : 2 ≤ s) (core : B.card = r*(s+1)-1)
    (sized : ∀ T ∈ K, T ⊆ B ∧ T.Nonempty ∧ T.card ≤ r)
    (free : ¬ K.HasHypergraphMatching (s+1))
    (previous : (∑ T ∈ K, q.choose (r-T.card)) ≤ B.card.choose r)
    (caps : ∀ j, 3 ≤ j → j < r → (K.filter (fun T => T.card = j)).card ≤
      B.card.choose j - (B.card-s).choose j)
    (credit : B.card.choose r - ((B.card+q).choose r - (B.card-s+q).choose r) ≤
      (s-(K.filter (fun T => T.card = 1)).card) * q.choose (r-2)) :
    (∑ T ∈ K, (q+1).choose (r-T.card)) ≤
      (B.card+(q+1)).choose r - (B.card-s+(q+1)).choose r := by
  classical
  let L := K.filter (fun T => 2 ≤ T.card)
  let a := fun j => (L.filter (fun T => T.card = j)).card
  have rank (T) (ht : T ∈ K) := (sized T ht).2
  have base := Nat.mul_le_mul_right (s+1) hr
  have empty (j) (hj : j < 2) : a j = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro T ht
    obtain ⟨hT, hcard⟩ := mem_filter.mp ht
    have := (mem_filter.mp hT).2
    omega
  have bounds (j) (hj : j < r) : a j ≤ B.card.choose j - (B.card-s).choose j := by
    by_cases small : j < 2
    · rw [empty j small]; omega
    have sub : a j ≤ (K.filter (fun T => T.card = j)).card :=
      card_le_card (filter_subset_filter _ (filter_subset _ _))
    apply sub.trans
    by_cases graph : j = 2
    · subst j
      apply (StarDescent.layer_le_f B K (fun T ht => (sized T ht).1) (s+1) 2 free).trans
      rw [show B.card-s = B.card-(s+1)+1 by omega]
      apply Shifting.f_of_support 2 (s+1) B.card _ (by omega) (by omega)
      exact Shifting.support_two _ (by omega) B.card (by omega) le_rfl
    exact caps j (by omega) hj
  have saving := StarDescent.singleton_saving a B.card s r q (q+1) (by omega) (by omega)
    (by omega) (empty 1 (by omega)) bounds
  dsimp only at saving
  rw [← StarDescent.proper_layers L r (fun j => (q+1).choose (r-j)),
    ← StarDescent.proper_layers L r (fun j => q.choose (r-j))] at saving
  rw [PrimaryStar.split_weight K r q rank] at previous
  rw [PrimaryStar.split_weight K r (q+1) rank]
  let c := (K.filter (fun T => T.card = 1)).card
  have cap : c ≤ s := PrimaryStar.singleton_cap K s free
  have units : (s-c) * q.choose (r-2) + c * q.choose (r-2) = s * q.choose (r-2) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel cap]
  have pas := Nat.choose_succ_succ q (r-2)
  rw [show (r-2).succ = r-1 by omega] at pas
  change (q+1).choose (r-1) = q.choose (r-2) + q.choose (r-1) at pas
  rw [pas, Nat.add_sub_cancel_right] at saving
  rw [pas, Nat.mul_add]
  change _ ≤ (s-c) * _ at credit
  change (∑ T ∈ L.filter (fun T => T.card < r), q.choose (r-T.card)) +
    (L.filter (fun T => T.card = r)).card + c * q.choose (r-1) ≤ _ at previous
  change (∑ T ∈ L.filter (fun T => T.card < r), (q+1).choose (r-T.card)) +
    (L.filter (fun T => T.card = r)).card + (c * q.choose (r-2) + c * q.choose (r-1)) ≤ _
  omega

private theorem uniform_row_obstruction {N : ℕ} (B : Finset (Fin N)) (K : Finset (Finset (Fin N)))
    (r s j : ℕ) (hs : 2 ≤ s) (core : B.card = r*(s+1)-1) (hj : 3 ≤ j) (small : j < r)
    (inside : ∀ T ∈ K, T ⊆ B) (free : ¬ K.HasHypergraphMatching (s+1))
    (heavy : B.card.choose j - (B.card-s).choose j < (K.filter (fun T => T.card = j)).card) :
    max ((j*(s+1)-1).choose j) (B.card.choose j - (B.card-(s+1)+1).choose j) <
      Erdos1020.f B.card j (s+1) := by
  have scale := Nat.mul_le_mul_right (s+1) (show j+1 ≤ r by omega)
  have room := Nat.mul_le_mul_right (s+1) (show 2 ≤ r by omega)
  rw [Nat.succ_mul] at scale
  have region := star_large j (s+1) B.card (by omega) (by omega) (by omega)
  rw [max_eq_right region, show B.card-(s+1)+1 = B.card-s by omega]
  exact heavy.trans_le (StarDescent.layer_le_f B K inside (s+1) j free)

private theorem sum_full_proper {N r : ℕ} (B : Finset (Fin N)) (A D : Finset (Finset (Fin N)))
    (hA : A ⊆ B.powersetCard r) (short : ∀ T ∈ D, T.card < r) (q : ℕ) :
    (∑ T ∈ A ∪ D, q.choose (r-T.card)) = A.card + ∑ T ∈ D, q.choose (r-T.card) := by
  classical
  have dis : Disjoint A D := disjoint_left.mpr fun T ht hd =>
    (short T hd).ne (mem_powersetCard.mp (hA ht)).2
  rw [sum_union dis]
  have ones := sum_congr (s₁ := A) rfl (fun T ht =>
    show q.choose (r-T.card) = 1 by simp [(mem_powersetCard.mp (hA ht)).2])
  simp only [sum_const, smul_eq_mul, Nat.mul_one] at ones
  rw [ones]

open Finset

/-- The missing singleton contribution is smaller than the preceding clique lead. -/
def H1 : Prop := ∀ r s n : ℕ, 3 ≤ r → 2 ≤ s → r*(s+1) < n → n ≤ r*(s+1)+s/2 →
  (r*(s+1)-1).choose r ≤ n.choose r - (n-(s+1)+1).choose r →
  (n-1).choose r - (n-1-(s+1)+1).choose r < (r*(s+1)-1).choose r →
  ∀ (B : Finset (Fin n)) (A P : Finset (Finset (Fin n))), B.card = r*(s+1)-1 →
  A ⊆ B.powersetCard r → P ⊆ B.powersetCard (r-1) → A.HasHypergraphMatching s →
  (∀ R, R ∈ P ↔ R ∈ B.powersetCard (r-1) ∧ ¬ (A.filter (Disjoint R)).HasHypergraphMatching s) →
  (∀ R ∈ P, ∀ E ∈ B.powersetCard r, R ⊆ E → E ∈ A) → P.HasHypergraphMatching 2 →
  ∀ D : Finset (Finset (Fin n)), (∀ T, T ∈ D ↔ T ⊆ B ∧ T.card < r ∧
    ∀ R ∈ B.powersetCard (r-1), T ⊆ R → R ∈ P) →
  let K := A ∪ D
  let q := n-1-B.card
  let c := (K.filter (fun T => T.card = 1)).card
  let clique := B.card.choose r
  let oldStar := (n-1).choose r - (n-1-(s+1)+1).choose r
  let star := n.choose r - (n-(s+1)+1).choose r
  ¬ K.HasHypergraphMatching (s+1) →
  (s-c) * q.choose (r-2) < clique-oldStar →
  (∑ T ∈ D, (q+1).choose (r-T.card)) ≤ (B.powersetCard r \ A).card + (star-clique)

/-- If singleton credit pays the lead, only a previous model larger than the clique
or a proper uniform row larger than the corresponding star remains. -/
def H2 : Prop := ∀ r s n : ℕ, 3 ≤ r → 2 ≤ s → r*(s+1) < n → n ≤ r*(s+1)+s/2 →
  (r*(s+1)-1).choose r ≤ n.choose r - (n-(s+1)+1).choose r →
  (n-1).choose r - (n-1-(s+1)+1).choose r < (r*(s+1)-1).choose r →
  ∀ (B : Finset (Fin n)) (A P : Finset (Finset (Fin n))), B.card = r*(s+1)-1 →
  A ⊆ B.powersetCard r → P ⊆ B.powersetCard (r-1) → A.HasHypergraphMatching s →
  (∀ R, R ∈ P ↔ R ∈ B.powersetCard (r-1) ∧ ¬ (A.filter (Disjoint R)).HasHypergraphMatching s) →
  (∀ R ∈ P, ∀ E ∈ B.powersetCard r, R ⊆ E → E ∈ A) → P.HasHypergraphMatching 2 →
  ∀ D : Finset (Finset (Fin n)), (∀ T, T ∈ D ↔ T ⊆ B ∧ T.card < r ∧
    ∀ R ∈ B.powersetCard (r-1), T ⊆ R → R ∈ P) →
  let K := A ∪ D
  let q := n-1-B.card
  let c := (K.filter (fun T => T.card = 1)).card
  let clique := B.card.choose r
  let oldStar := (n-1).choose r - (n-1-(s+1)+1).choose r
  let star := n.choose r - (n-(s+1)+1).choose r
  ¬ K.HasHypergraphMatching (s+1) →
  clique-oldStar ≤ (s-c) * q.choose (r-2) →
  ((clique < A.card + (∑ T ∈ D, q.choose (r-T.card)) ∧
    clique < Erdos1020.f (n-1) r (s+1)) ∨
    ∃ j : ℕ, 3 ≤ j ∧ j < r ∧
      B.card.choose j - (B.card-s).choose j < (K.filter (fun T => T.card = j)).card ∧
      max ((j*(s+1)-1).choose j) (B.card.choose j - (B.card-(s+1)+1).choose j) <
        Erdos1020.f B.card j (s+1)) →
  (∑ T ∈ D, (q+1).choose (r-T.card)) ≤ (B.powersetCard r \ A).card + (star-clique)

theorem main : H1 → H2 → OMA.R_Erdos1020_erdos_1020_R2.H2 := by
  classical
  intro lowCredit highCredit r k n hr hk lo hi after before
  obtain ⟨s,rfl⟩ : ∃ s, k = s+1 := ⟨k-1, by omega⟩
  have hs : 2 ≤ s := by omega
  rw [Nat.add_sub_cancel] at hi
  apply CrossoverTrace.f_le_of_weighted_trace hr (by omega) lo.le
  intro B G core sized _ free
  obtain ⟨A,P,model⟩ := UniformResiduals.exists_model B G r s (by omega) core sized free
  extract_lets K at model
  obtain ⟨hA,hP,matchA,pcrit,extP,sub,ranks,upper,hfree,_,pen⟩ := model
  have mono := sum_le_sum_of_subset_of_nonneg (f := fun T : Finset (Fin n) =>
    (n-B.card).choose (r-T.card)) sub (fun _ _ _ => Nat.zero_le _)
  apply mono.trans
  let q := n-1-B.card
  have hq : B.card+q = n-1 := by dsimp [q]; omega
  have hq' : B.card+(q+1) = n := by omega
  have tail : n-B.card = q+1 := by omega
  have prod := Nat.mul_le_mul_right (s+1) (show 2 ≤ r by omega)
  have den : B.card-s+q = n-1-(s+1)+1 := by omega
  have den' : B.card-s+(q+1) = n-(s+1)+1 := by omega
  have dom : B.card.choose r ≤ n.choose r - (n-(s+1)+1).choose r := by rwa [core]
  have inside (T) (ht : T ∈ K) := (ranks T ht).1
  by_cases pair : P.HasHypergraphMatching 2
  · let D := B.powerset.filter (fun T => T.card < r ∧ ∀ R ∈ B.powersetCard (r-1), T ⊆ R → R ∈ P)
    have spec (T) : T ∈ D ↔ T ⊆ B ∧ T.card < r ∧ ∀ R ∈ B.powersetCard (r-1), T ⊆ R → R ∈ P := by
      simp only [D, mem_filter, mem_powerset]
    have unionK : A ∪ D = K := by ext T; simp only [K,D,mem_union,mem_filter]
    have split (v) := sum_full_proper B A D hA (fun T ht => ((spec T).mp ht).2.1) v
    simp only [unionK] at split
    have paid (h : (∑ T ∈ D, (q+1).choose (r-T.card)) ≤ (B.powersetCard r \ A).card +
        ((n.choose r - (n-(s+1)+1).choose r) - B.card.choose r)) :
        (∑ T ∈ K, (n-B.card).choose (r-T.card)) ≤ n.choose r - (n-(s+1)+1).choose r := by
      rw [tail, split]
      have size := card_sdiff_add_card_eq_card hA
      rw [card_powersetCard] at size
      omega
    let c := (K.filter (fun T => T.card = 1)).card
    by_cases low : (s-c) * q.choose (r-2) < B.card.choose r -
        ((n-1).choose r - (n-1-(s+1)+1).choose r)
    · apply paid
      have h := lowCredit r s n hr hs lo hi after before B A P core hA hP matchA pcrit extP pair D spec
      dsimp only at h
      rw [unionK] at h
      exact h hfree low
    have credit : B.card.choose r - ((B.card+q).choose r - (B.card-s+q).choose r) ≤
        (s-c) * q.choose (r-2) := by rwa [hq, den, ← not_lt]
    have h := highCredit r s n hr hs lo hi after before B A P core hA hP matchA pcrit extP pair D spec
    dsimp only at h
    rw [unionK] at h
    specialize h hfree (le_of_not_gt low)
    by_cases prev : B.card.choose r < A.card + ∑ T ∈ D, q.choose (r-T.card)
    · have overweight := (split q).symm ▸ prev
      have bound := PrimaryStar.weight_le_extremal B K r (s+1) q (by omega) ranks hfree
      rw [hq] at bound
      exact paid (h (Or.inl ⟨prev, lt_of_lt_of_le overweight bound⟩))
    by_cases heavy : ∃ j : ℕ, 3 ≤ j ∧ j < r ∧
        B.card.choose j - (B.card-s).choose j < (K.filter (fun T => T.card = j)).card
    · obtain ⟨j, hj, small, excess⟩ := heavy
      exact paid (h (Or.inr ⟨j,hj,small,excess,
        uniform_row_obstruction B K r s j hs core hj small inside hfree excess⟩))
    have bounded := star_from_local_rows B K r s q hr hs core ranks hfree
      (by rw [split]; omega)
      (fun j hj small => le_of_not_gt (fun excess => heavy ⟨j,hj,small,excess⟩)) credit
    rwa [hq', den', ← tail] at bounded
  · have limited : ¬ (K.filter (fun T => T.card = r-1)).HasHypergraphMatching 2 := by rwa [pen]
    have bound := IntersectingStar.window_bound B K r s (q+1) (by omega) (by omega) core
      (fun T ht => ⟨inside T ht, (ranks T ht).2.2⟩)
      (fun T ht small x hx fresh => upper T ht (insert x T) (insert_subset hx (inside T ht))
        (subset_insert _ _) (by rw [card_insert_of_notMem fresh]; omega)) hfree limited (by omega)
    rwa [hq', den', max_eq_right dom, ← tail] at bound

end OMA.R_Erdos1020_erdos_1020_R2_H2_R1
