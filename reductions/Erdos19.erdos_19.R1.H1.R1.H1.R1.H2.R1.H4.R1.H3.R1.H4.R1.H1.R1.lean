import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1

/-!
Represent the large blocks by a matrix. Each row lists the blocks through one point.
The pair blocks are exactly the pairs of rows with disjoint entries.

The matrix is normalized by block size and then by row. Rows with several entries
come first in decreasing order by their binary codes. The remaining rows
are singletons. Their multiplicities are determined by the block sizes.
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1

open Finset
open scoped Classical

private abbrev Points := Fin 12
private abbrev Blocks := Finset (Finset Points)
private abbrev Matrix (m : ℕ) := Points → Finset (Fin m)

private def column {m : ℕ} (R : Matrix m) (i : Fin m) : Finset Points :=
  univ.filter fun v => i ∈ R v

private def rowCode {m : ℕ} (s : Finset (Fin m)) : ℕ :=
  ∑ i ∈ s, 2 ^ i.val

private def rowKey {m : ℕ} (s : Finset (Fin m)) : ℕ :=
  2 * rowCode s + if 2 ≤ s.card then 2 ^ (m + 1) else 0

private def complete {m : ℕ} (R : Matrix m) : Blocks :=
  (univ.image (column R)) ∪
    ((univ : Finset Points).powersetCard 2).filter fun p =>
      ∀ v ∈ p, ∀ w ∈ p, v ≠ w → Disjoint (R v) (R w)

private structure Valid {m : ℕ} (R : Matrix m) : Prop where
  covered : ∀ v, (R v).Nonempty
  size : ∀ i, 3 ≤ (column R i).card ∧ (column R i).card ≤ 5
  columnOrder : Antitone fun i => (column R i).card
  rowOrder : Antitone fun v => rowKey (R v)
  linear : ∀ v w, v ≠ w → (R v ∩ R w).card ≤ 1
  hasLarge : ∃ i, 4 ≤ (column R i).card
  pentads : (univ.filter fun i => (column R i).card = 5).card ≤ 2
  excess : (∑ i, ((column R i).card.choose 2 - 1)) ≤ 30
  noFive : ¬ ∃ c : Fin m → Fin 5,
    ∀ i j, i ≠ j → (column R i ∩ column R j).Nonempty → c i ≠ c j

private abbrev Colorable (L : Blocks) : Prop :=
  ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

private lemma sortDescending {n : ℕ} (f : Fin n → ℕ) :
    ∃ e : Fin n ≃ Fin n, Antitone (f ∘ e) := by
  let g : Fin n → ℕᵒᵈ := fun i => OrderDual.toDual (n * f i + i.val)
  have hinj : Function.Injective g := by
    intro a b hab
    change n * f a + a.val = n * f b + b.val at hab
    apply Fin.ext
    have hm := congrArg (fun x : ℕ => x % n) hab
    simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt,
      Nat.mod_eq_of_lt b.isLt] using hm
  let S := (univ : Finset (Fin n)).image g
  have hcard : S.card = n := by simp [S, Finset.card_image_of_injective _ hinj]
  let e₁ : Fin n ≃ S := (S.orderIsoOfFin hcard).toEquiv
  let e₂ : Fin n ≃ S := Equiv.ofBijective
    (fun i => ⟨g i, mem_image_of_mem _ (mem_univ _)⟩)
    ⟨fun a b h => hinj (congrArg Subtype.val h), by
      intro t
      obtain ⟨a, _, ha⟩ := mem_image.mp t.property
      exact ⟨a, Subtype.ext ha⟩⟩
  let e := e₁.trans e₂.symm
  have he (i : Fin n) : g (e i) = (e₁ i).val := congrArg Subtype.val (e₂.apply_symm_apply (e₁ i))
  refine ⟨e, ?_⟩
  intro a b hab
  have h := (S.orderIsoOfFin hcard).monotone hab
  change (e₁ a).val ≤ (e₁ b).val at h
  rw [← he a, ← he b] at h
  change n * f (e b) + (e b).val ≤ n * f (e a) + (e a).val at h
  change f (e b) ≤ f (e a)
  by_contra! hc
  have hm := Nat.mul_le_mul_left n (show f (e a) + 1 ≤ f (e b) from hc)
  rw [Nat.mul_add, Nat.mul_one] at hm
  have ha := (e a).isLt
  omega

private theorem normalize (L : Blocks)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Points, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax5 : ∀ b ∈ L, b.card ≤ 5)
    (hhas4 : ∃ b ∈ L, 4 ≤ b.card)
    (hn5 : (L.filter fun b => b.card = 5).card ≤ 2)
    (h36 : 36 ≤ L.card)
    (hfull : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12)
    (hnot5 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 5,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    ∃ R : Matrix (L.filter fun b => 3 ≤ b.card).card,
      Valid R ∧ (Colorable (complete R) → Colorable L) := by
  let K := L.filter fun b => 3 ≤ b.card
  let m := K.card
  let a : Fin m ≃ K := (Finset.equivFin K).symm
  obtain ⟨σ, hσ⟩ := sortDescending (fun i => (a i).val.card)
  let b := σ.trans a
  let raw : Matrix m := fun v => univ.filter fun i => v ∈ (b i).val
  obtain ⟨τ, hτ⟩ := sortDescending (fun v => rowKey (raw v))
  let R : Matrix m := raw ∘ τ
  let lift : Finset Points → Finset Points := fun s => s.map τ.toEmbedding
  have hliftMem {s : Finset Points} {v : Points} : τ v ∈ lift s ↔ v ∈ s := by
    simp [lift]
  have hliftInj : Function.Injective lift := by
    intro s t h
    ext v
    rw [← hliftMem, h, hliftMem]
  have hcol (i : Fin m) : lift (column R i) = (b i).val := by
    ext v
    obtain ⟨w, rfl⟩ := τ.surjective v
    rw [hliftMem]
    simp [column, R, raw]
  have hcnt (i : Fin m) : (column R i).card = (b i).val.card := by
    rw [← hcol i]
    simp [lift]
  have hK' (i : Fin m) : (b i).val ∈ L ∧ 3 ≤ (b i).val.card :=
    mem_filter.mp (b i).property
  have hbNe {i j : Fin m} (h : i ≠ j) : (b i).val ≠ (b j).val :=
    fun he => h (b.injective (Subtype.ext he))
  have hfour : ∃ i, 4 ≤ (column R i).card := by
    obtain ⟨s, hs, hsc⟩ := hhas4
    have hsK : s ∈ K := mem_filter.mpr ⟨hs, by omega⟩
    obtain ⟨i, hi⟩ := b.surjective ⟨s, hsK⟩
    exact ⟨i, by rwa [hcnt, hi]⟩
  have himage : (univ : Finset (Fin m)).image (fun i => (b i).val) = K := by
    ext s
    simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (b i).property, fun hs => ⟨b.symm ⟨s, hs⟩, by simp⟩⟩
  have hpent : (univ.filter fun i => (column R i).card = 5).card ≤ 2 := by
    rw [← card_image_of_injective _ (show Function.Injective (fun i => (b i).val) from
      fun _ _ h => b.injective (Subtype.ext h))]
    convert hn5 using 1
    congr 1
    ext s
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨(hK' i).1, (hcnt i).symm.trans hi⟩
    · rintro ⟨hs, h5⟩
      obtain ⟨i, hi⟩ := b.surjective ⟨s, mem_filter.mpr ⟨hs, by omega⟩⟩
      exact ⟨i, by rwa [hcnt, hi], congrArg Subtype.val hi⟩
  have hex : (∑ i, ((column R i).card.choose 2 - 1)) ≤ 30 := by
    have h := E19H4Analytic.sum_excess_add_card L hsize hlin hcov
    have ht : (∑ i, ((column R i).card.choose 2 - 1)) =
        ∑ s ∈ K, (s.card.choose 2 - 1) := by
      rw [← himage, Finset.sum_image (fun _ _ _ _ he => b.injective (Subtype.ext he))]
      exact sum_congr rfl fun i _ => by rw [hcnt]
    rw [ht]
    have hsame : ∑ s ∈ K, (s.card.choose 2 - 1) =
        ∑ s ∈ L, (s.card.choose 2 - 1) := by
      change ∑ s ∈ L.filter (fun x => 3 ≤ x.card), (s.card.choose 2 - 1) = _
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro s hs
      split_ifs with h3
      · rfl
      · have h2 : s.card = 2 := by have := hsize s hs; omega
        rw [h2]
        decide
    rw [hsame]
    change (∑ s ∈ L, (s.card.choose 2 - 1)) + L.card = 66 at h
    omega
  have hvalid : Valid R := by
    refine ⟨?_, fun i => ⟨(hcnt i).trans_ge (hK' i).2, (hcnt i).trans_le (hmax5 _ (hK' i).1)⟩,
      ?_, hτ, ?_, hfour, hpent, hex, ?_⟩
    · intro v
      have he : K.biUnion id = univ := eq_univ_of_card _ (by simpa [K] using hfull)
      obtain ⟨s, hs, hvs⟩ := mem_biUnion.mp
        (show τ v ∈ K.biUnion id from he.symm ▸ mem_univ _)
      obtain ⟨i, hi⟩ := b.surjective ⟨s, hs⟩
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, by rwa [hi]⟩⟩
    · intro i j hij
      change (column R j).card ≤ (column R i).card
      rw [hcnt, hcnt]
      exact hσ hij
    · intro v w hvw
      by_contra! h
      obtain ⟨i, j, hi, hj, hij⟩ := one_lt_card_iff.mp h
      have hp : ({τ v, τ w} : Finset Points) ⊆ (b i).val ∩ (b j).val := by
        intro t ht
        have hi' := mem_inter.mp hi
        have hj' := mem_inter.mp hj
        rcases mem_insert.mp ht with rfl | ht
        · exact mem_inter.mpr ⟨(mem_filter.mp hi'.1).2, (mem_filter.mp hj'.1).2⟩
        · obtain rfl := mem_singleton.mp ht
          exact mem_inter.mpr ⟨(mem_filter.mp hi'.2).2, (mem_filter.mp hj'.2).2⟩
      have htwo := card_le_card hp
      rw [card_pair (τ.injective.ne hvw)] at htwo
      have hone := hlin _ (hK' i).1 _ (hK' j).1 (hbNe hij)
      omega
    · rintro ⟨c, hc⟩
      apply hnot5
      refine ⟨fun A => c (b.symm A), ?_⟩
      intro A B hAB hABmeet
      apply hc _ _ (b.symm.injective.ne hAB)
      obtain ⟨v, hv⟩ := hABmeet
      refine ⟨τ.symm v, mem_inter.mpr ⟨?_, ?_⟩⟩
      · rw [← hliftMem, hcol]
        simpa using (mem_inter.mp hv).1
      · rw [← hliftMem, hcol]
        simpa using (mem_inter.mp hv).2
  refine ⟨R, hvalid, ?_⟩
  intro hpaint
  have hback : ∀ s ∈ L, s.map τ.symm.toEmbedding ∈ complete R := by
    intro s hs
    have hmapped : lift (s.map τ.symm.toEmbedding) = s := by
      ext v
      obtain ⟨w, rfl⟩ := τ.surjective v
      rw [hliftMem]
      simp
    by_cases h3 : 3 ≤ s.card
    · have hsK : s ∈ K := mem_filter.mpr ⟨hs, h3⟩
      obtain ⟨i, hi⟩ := b.surjective ⟨s, hsK⟩
      have he : s.map τ.symm.toEmbedding = column R i := hliftInj (hmapped.trans (by rw [hcol, hi]))
      exact mem_union_left _ (mem_image.mpr ⟨i, mem_univ _, he.symm⟩)
    · have h2 : s.card = 2 := by have := hsize s hs; omega
      apply mem_union_right
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by simpa using h2⟩, ?_⟩
      intro v hv w hw hvw
      rw [disjoint_left]
      intro i hi hj
      have huv : τ v ∈ s ∧ τ w ∈ s := by
        rw [← hmapped, hliftMem, hliftMem]
        exact ⟨hv, hw⟩
      have hdiff : s ≠ (b i).val := fun h => by have := (hK' i).2; rw [← h] at this; omega
      have hsub : ({τ v, τ w} : Finset Points) ⊆ s ∩ (b i).val := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_inter.mpr ⟨huv.1, (mem_filter.mp hi).2⟩
        · obtain rfl := mem_singleton.mp hx
          exact mem_inter.mpr ⟨huv.2, (mem_filter.mp hj).2⟩
      have ht := card_le_card hsub
      rw [card_pair (τ.injective.ne hvw)] at ht
      have hl' := hlin s hs _ (hK' i).1 hdiff
      omega
  obtain ⟨c, hc⟩ := hpaint
  let f : L → complete R := fun A => ⟨A.val.map τ.symm.toEmbedding, hback A.val A.property⟩
  refine ⟨c ∘ f, fun A B hAB hmeet => hc _ _ ?_ ?_⟩
  · intro he
    apply hAB
    apply Subtype.ext
    exact Finset.map_injective _ (congrArg Subtype.val he)
  · obtain ⟨v, hv⟩ := hmeet
    exact ⟨τ.symm v, mem_inter.mpr ⟨mem_map.mpr ⟨v, (mem_inter.mp hv).1, rfl⟩,
      mem_map.mpr ⟨v, (mem_inter.mp hv).2, rfl⟩⟩⟩

private theorem six_columns_meet {R : Matrix 6} (h : Valid R) :
    ∀ i j, i ≠ j → (column R i ∩ column R j).Nonempty := by
  intro i j hij
  by_contra hd
  let V := (univ : Finset (Fin 6)).erase i
  let e : V ≃ Fin 5 := Finset.equivFinOfCardEq (by simp [V])
  let rep : Fin 6 → V := fun x =>
    if hx : x = i then ⟨j, mem_erase.mpr ⟨hij.symm, mem_univ _⟩⟩
    else ⟨x, mem_erase.mpr ⟨hx, mem_univ _⟩⟩
  apply h.noFive
  refine ⟨e ∘ rep, fun a b hab hmeet heq => ?_⟩
  have he : (rep a).val = (rep b).val := congrArg Subtype.val (e.injective heq)
  by_cases ha : a = i <;> by_cases hb : b = i
  · exact hab (ha.trans hb.symm)
  · simp [rep, ha, hb] at he
    rw [ha, ← he] at hmeet
    exact hd hmeet
  · simp [rep, ha, hb] at he
    rw [he, hb, inter_comm] at hmeet
    exact hd hmeet
  · exact hab (by simpa [rep, ha, hb] using he)

def H1 : Prop := ∀ R : Matrix 6, Valid R →
  (∀ i j, i ≠ j → (column R i ∩ column R j).Nonempty) → Colorable (complete R)

def H2 : Prop := ∀ R : Matrix 7, Valid R → Colorable (complete R)

def H3 : Prop := ∀ R : Matrix 8, Valid R →
  (∀ i, (column R i).card ≤ 4) → Colorable (complete R)

def H4 : Prop := ∀ R : Matrix 8, Valid R →
  (∃ i, (column R i).card = 5) → Colorable (complete R)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1.H1 := by
  intro h6 h7 h8a h8b L hsize hlin hcov hmax5 hhas4 hn5 h36 hlo hhi hfull hnot5
  obtain ⟨R, hR, hback⟩ := normalize L hsize hlin hcov hmax5 hhas4 hn5 h36 hfull hnot5
  apply hback
  clear hback
  generalize hm : (L.filter fun b => 3 ≤ b.card).card = m at R hR ⊢
  have hm' : m = 6 ∨ m = 7 ∨ m = 8 := by omega
  rcases hm' with rfl | rfl | rfl
  · exact h6 R hR (six_columns_meet hR)
  · exact h7 R hR
  · by_cases hp : ∃ i, (column R i).card = 5
    · exact h8b R hR hp
    · exact h8a R hR (fun i => by
        have := (hR.size i).2
        have : (column R i).card ≠ 5 := fun he => hp ⟨i, he⟩
        omega)

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1
