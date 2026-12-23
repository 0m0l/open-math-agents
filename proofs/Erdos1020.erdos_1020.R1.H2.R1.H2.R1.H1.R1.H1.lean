import OMAReductions.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H1_R1

-- Step Erdos1020.erdos_1020.R1.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos1020.erdos_1020.R1.H2.R1.H2.R1.H1.R1
-- Credit: @zepedroc
-- H1 := ∀ n k : ℕ, 3 ≤ k → 4 * k ≤ n →     Erdos1020.f n 3 k ≤ n.choose 3 - (n - k + 1).choose 3

/-!
# The star bound for triples on at least four times the matching size

The boundary proof follows Frankl, Rödl and Ruciński (2012), Section 2.
In a shifted family, the edge {1, 3k-1, 3k} lets us delete vertex 1 and
reduce the forbidden matching size. If that edge is absent, Hall's theorem
forces a collection of forbidden triples. The smallest and largest indices
in that collection give disjoint regions of missing triples. Comparing the
resulting count with the star bound is a polynomial inequality.
-/

-- Upward induction via the link of the last vertex and the shifted graph bound.
-- Adapted from @aptimass's Erdos1020 R2 reduction and its cited shifting infrastructure.
namespace Erdos1020FRR.Upward

open Finset UV FinsetFamily

section General

variable {α : Type*} [DecidableEq α]

private theorem swap_map_of_mem_notMem (i j : α) (B : Finset α) (hi : i ∈ B) (hj : j ∉ B) :
    B.map (Equiv.swap i j).toEmbedding = (B ∪ {j}) \ {i} := by
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  ext x
  simp only [mem_map_equiv, Equiv.symm_swap, mem_sdiff, mem_union, mem_singleton]
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · subst h1; simp [hj]
  · subst h2; simp [hi, Ne.symm hij]
  · simp [h1, h2]

private theorem swap_map_of_notMem_mem (i j : α) (B : Finset α) (hi : i ∉ B) (hj : j ∈ B) :
    B.map (Equiv.swap i j).toEmbedding = (B ∪ {i}) \ {j} := by
  rw [Equiv.swap_comm]
  exact swap_map_of_mem_notMem j i B hj hi

private theorem swap_map_of_notMem_notMem (i j : α) (B : Finset α) (hi : i ∉ B) (hj : j ∉ B) :
    B.map (Equiv.swap i j).toEmbedding = B := by
  ext x
  simp only [mem_map_equiv, Equiv.symm_swap]
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · subst h1; simp [hi, hj]
  · subst h2; simp [hi, hj]
  · rfl

private theorem matching_image (M : Finset (Finset α)) (hMd : (M : Set (Finset α)).Pairwise Disjoint)
    (τ : Equiv.Perm α) :
    ((M.image (fun B => B.map τ.toEmbedding) : Finset (Finset α)) : Set (Finset α)).Pairwise
      Disjoint := by
  rw [coe_image]
  rintro x ⟨B, hB, rfl⟩ y ⟨C, hC, rfl⟩ hxy
  rw [disjoint_map]
  exact hMd hB hC (fun h => hxy (by rw [h]))

/-- The (i, j)-shift does not create a k-matching. -/
private theorem nomatch_compression (i j : α) (_hij : i ≠ j) (F : Finset (Finset α)) (k : ℕ)
    (hF : ¬ F.HasHypergraphMatching k) : ¬ (𝓒 {i} {j} F).HasHypergraphMatching k := by
  rintro ⟨M, hMC, hMc, hMd⟩
  by_cases hN : ∀ B ∈ M, B ∈ F
  · exact hF ⟨M, hN, hMc, hMd⟩
  push Not at hN
  obtain ⟨B0, hB0M, hB0F⟩ := hN
  have hB0C := hMC hB0M
  have hiB0 : i ∈ B0 := singleton_subset_iff.mp (le_of_mem_compression_of_notMem hB0C hB0F)
  have hjB0 : j ∉ B0 := disjoint_singleton_left.mp (disjoint_of_mem_compression_of_notMem hB0C hB0F)
  set τ := Equiv.swap i j
  have hτ : ∀ B ∈ M, B.map τ.toEmbedding ∈ F := by
    intro B hB
    by_cases hBB0 : B = B0
    · subst hBB0
      rw [swap_map_of_mem_notMem i j B hiB0 hjB0]
      have := sup_sdiff_mem_of_mem_compression_of_notMem hB0C hB0F
      simpa using this
    have hdis : Disjoint B B0 := hMd hB hB0M hBB0
    have hiB : i ∉ B := fun h => disjoint_left.mp hdis h hiB0
    by_cases hjB : j ∈ B
    · rw [swap_map_of_notMem_mem i j B hiB hjB]
      have := sup_sdiff_mem_of_mem_compression (hMC hB) (singleton_subset_iff.mpr hjB)
        (disjoint_singleton_left.mpr hiB)
      simpa using this
    · rw [swap_map_of_notMem_notMem i j B hiB hjB]
      by_contra hBF
      exact hiB (singleton_subset_iff.mp (le_of_mem_compression_of_notMem (hMC hB) hBF))
  apply hF
  refine ⟨M.image (fun B => B.map τ.toEmbedding), ?_, ?_, matching_image M hMd τ⟩
  · intro x hx
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hx
    exact hτ B hB
  · rw [card_image_of_injective _ (map_injective τ.toEmbedding), hMc]

end General

section FinN

variable {n : ℕ}

/-- total weight of a family on Fin n -/
private theorem weight_compress (i j : Fin n) (A : Finset (Fin n)) (hi : i ∉ A) (hj : j ∈ A) :
    (∑ x ∈ (A ∪ {i}) \ {j}, (x : ℕ)) + (j : ℕ) = (∑ x ∈ A, (x : ℕ)) + (i : ℕ) := by
  have hij : i ≠ j := fun h => hi (h ▸ hj)
  have hset : (A ∪ {i}) \ {j} = insert i (A.erase j) := by
    ext x
    simp only [mem_sdiff, mem_union, mem_singleton, mem_insert, mem_erase]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact Or.inl h1
    · rintro (h | ⟨h1, h2⟩)
      · exact ⟨Or.inr h, h ▸ hij⟩
      · exact ⟨Or.inl h2, h1⟩
  rw [hset, sum_insert (fun h => hi (mem_of_mem_erase h))]
  have := sum_erase_add A (fun x : Fin n => (x : ℕ)) hj
  omega

private theorem weight_lt (i j : Fin n) (hij : i < j) (F : Finset (Finset (Fin n)))
    (hne : 𝓒 {i} {j} F ≠ F) :
    ∑ A ∈ 𝓒 {i} {j} F, ∑ x ∈ A, (x : ℕ) < ∑ A ∈ F, ∑ x ∈ A, (x : ℕ) := by
  set D := F.filter (fun a => compress {i} {j} a ∉ F) with hD
  set K := F.filter (fun a => compress {i} {j} a ∈ F) with hK
  have hC : 𝓒 {i} {j} F = K ∪ D.image (compress {i} {j}) := by
    rw [compression, filter_image]
  have hDne : D.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hDe
    apply hne
    rw [hC, hDe, image_empty, union_empty, hK]
    apply filter_true_of_mem
    intro a ha
    by_contra hca
    have : a ∈ D := mem_filter.mpr ⟨ha, hca⟩
    rw [hDe] at this
    simp at this
  have hdisj : Disjoint K (D.image (compress {i} {j})) := by
    rw [disjoint_left]
    intro a haK haD
    obtain ⟨b, hb, rfl⟩ := mem_image.mp haD
    exact (mem_filter.mp hb).2 (mem_filter.mp haK).1
  have hinj : Set.InjOn (compress {i} {j}) (D : Set (Finset (Fin n))) := compress_injOn
  rw [hC, sum_union hdisj, sum_image hinj]
  rw [← sum_filter_add_sum_filter_not F (fun a => compress {i} {j} a ∈ F)]
  apply Nat.add_lt_add_left
  apply sum_lt_sum_of_nonempty hDne
  intro A hA
  have hAF := (mem_filter.mp hA).1
  have hcA := (mem_filter.mp hA).2
  unfold compress at hcA ⊢
  split_ifs with h
  · have hiA : i ∉ A := disjoint_singleton_left.mp h.1
    have hjA : j ∈ A := singleton_subset_iff.mp h.2
    have := weight_compress i j A hiA hjA
    have hlt : (i : ℕ) < (j : ℕ) := hij
    simp only [sup_eq_union] at this ⊢
    omega
  · rw [if_neg h] at hcA
    exact absurd hAF hcA

private theorem exists_shifted_aux (r k : ℕ) : ∀ w : ℕ, ∀ F : Finset (Finset (Fin n)),
    ∑ A ∈ F, ∑ x ∈ A, (x : ℕ) = w → (∀ e ∈ F, e.card = r) → ¬ F.HasHypergraphMatching k →
    ∃ G : Finset (Finset (Fin n)), G.card = F.card ∧ (∀ e ∈ G, e.card = r) ∧
      ¬ G.HasHypergraphMatching k ∧ ∀ i j : Fin n, i < j → 𝓒 {i} {j} G = G := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro F hw hF hM
    by_cases hs : ∀ i j : Fin n, i < j → 𝓒 {i} {j} F = F
    · exact ⟨F, rfl, hF, hM, hs⟩
    push Not at hs
    obtain ⟨i, j, hij, hne⟩ := hs
    have hlt := weight_lt i j hij F hne
    have hF' : ∀ e ∈ 𝓒 {i} {j} F, e.card = r := by
      have hsz : (F : Set (Finset (Fin n))).Sized r := fun e he => hF e he
      have := hsz.uvCompression (u := {i}) (v := {j}) (by simp)
      exact fun e he => this he
    obtain ⟨G, hGc, hG⟩ := ih _ (hw ▸ hlt) (𝓒 {i} {j} F) rfl hF'
      (nomatch_compression i j (ne_of_lt hij) F k hM)
    exact ⟨G, by rw [hGc, card_compression], hG⟩

/-- Every r-uniform family on Fin n with no k-matching has a shifted counterpart of the same
size, still r-uniform and with no k-matching. -/
private theorem exists_shifted (r k : ℕ) (F : Finset (Finset (Fin n))) (hF : ∀ e ∈ F, e.card = r)
    (hM : ¬ F.HasHypergraphMatching k) :
    ∃ G : Finset (Finset (Fin n)), G.card = F.card ∧ (∀ e ∈ G, e.card = r) ∧
      ¬ G.HasHypergraphMatching k ∧ ∀ i j : Fin n, i < j → 𝓒 {i} {j} G = G :=
  exists_shifted_aux r k _ F rfl hF hM

/-- In a shifted family, replacing an element by a smaller absent one stays in the family. -/
private theorem shifted_mem (G : Finset (Finset (Fin n)))
    (hG : ∀ i j : Fin n, i < j → 𝓒 {i} {j} G = G) (A : Finset (Fin n)) (hA : A ∈ G)
    (i j : Fin n) (hij : i < j) (hi : i ∉ A) (hj : j ∈ A) : (A ∪ {i}) \ {j} ∈ G := by
  have hA' : A ∈ 𝓒 {i} {j} G := by rw [hG i j hij]; exact hA
  have := sup_sdiff_mem_of_mem_compression hA' (singleton_subset_iff.mpr hj)
    (disjoint_singleton_left.mpr hi)
  simpa using this

end FinN

end Erdos1020FRR.Upward

namespace Erdos1020FRR.Upward

open Finset UV FinsetFamily

section Induct

variable {n : ℕ}

private theorem card_lt (m : ℕ) (h : m ≤ n) :
    ((univ : Finset (Fin n)).filter (fun x : Fin n => (x : ℕ) < m)).card = m := by
  rw [Fin.card_filter_val_lt]
  omega

private theorem card_Ico (a b : ℕ) (hab : a ≤ b) (h : b ≤ n) :
    ((univ : Finset (Fin n)).filter (fun x : Fin n => a ≤ (x : ℕ) ∧ (x : ℕ) < b)).card = b - a := by
  have h1 : (univ : Finset (Fin n)).filter (fun x : Fin n => a ≤ (x : ℕ) ∧ (x : ℕ) < b) =
      (univ.filter (fun x : Fin n => (x : ℕ) < b)) \ (univ.filter (fun x : Fin n => (x : ℕ) < a)) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_sdiff, not_lt]
    tauto
  have h2 : (univ.filter (fun x : Fin n => (x : ℕ) < a)) ⊆ (univ.filter (fun x : Fin n => (x : ℕ) < b)) := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    omega
  rw [h1, card_sdiff_of_subset h2, card_lt b h, card_lt a (by omega)]

private theorem choose2_step (a B : ℕ) (hB : B ≤ a) : ∀ d, a.choose 2 + d * B ≤ (a + d).choose 2
  | 0 => by simp
  | d + 1 => by
    have ih := choose2_step a B hB d
    have h3 : (a + d + 1).choose 2 = (a + d).choose 1 + (a + d).choose 2 :=
      Nat.choose_succ_succ' (a + d) 1
    rw [show a + (d + 1) = a + d + 1 by ring, h3, Nat.choose_one_right, add_mul, one_mul]
    omega

private theorem choose2_odd (d : ℕ) : (2 * d + 1).choose 2 = d * (2 * d + 1) := by
  rw [Nat.choose_two_right, show 2 * d + 1 - 1 = 2 * d by omega]
  rw [show (2 * d + 1) * (2 * d) = 2 * (d * (2 * d + 1)) by ring]
  omega

/-- pairs within [m] meeting [t] -/
private theorem count_meet (m t : ℕ) (htm : t ≤ m) (hmn : m ≤ n) :
    ((((univ : Finset (Fin n)).filter (fun x : Fin n => (x : ℕ) < m)).powersetCard 2).filter
      (fun e : Finset (Fin n) => ∃ x ∈ e, (x : ℕ) < t)).card + (m - t).choose 2 ≤ m.choose 2 := by
  set Rm := (univ : Finset (Fin n)).filter (fun x : Fin n => (x : ℕ) < m)
  set Q := (univ : Finset (Fin n)).filter (fun x : Fin n => t ≤ (x : ℕ) ∧ (x : ℕ) < m)
  have hQ : Q.card = m - t := card_Ico t m htm hmn
  have hQR : Q ⊆ Rm := by
    intro x hx
    simp only [Q, Rm, mem_filter, mem_univ, true_and] at hx ⊢
    exact hx.2
  have hdis : Disjoint ((Rm.powersetCard 2).filter (fun e : Finset (Fin n) => ∃ x ∈ e, (x : ℕ) < t))
      (Q.powersetCard 2) := by
    rw [disjoint_left]
    intro e he he2
    obtain ⟨-, x, hx, hxt⟩ := mem_filter.mp he
    have := (mem_powersetCard.mp he2).1 hx
    simp only [Q, mem_filter, mem_univ, true_and] at this
    omega
  have hU := card_le_card (union_subset
    (filter_subset (fun e : Finset (Fin n) => ∃ x ∈ e, (x : ℕ) < t) (Rm.powersetCard 2))
    (powersetCard_mono hQR (n := 2)))
  rw [card_union_of_disjoint hdis, card_powersetCard, card_powersetCard, hQ,
    card_lt m hmn] at hU
  exact hU

/-- Erdős–Gallai for shifted graphs inside [m], in the star regime. -/
private theorem eg_shifted (m s : ℕ) (hm : 3 * s + 2 ≤ m) (hmn : m ≤ n) (L : Finset (Finset (Fin n)))
    (hL : ∀ e ∈ L, e.card = 2 ∧ ∀ x ∈ e, (x : ℕ) < m)
    (hsh : ∀ e ∈ L, ∀ i j : Fin n, i < j → i ∉ e → j ∈ e → (e ∪ {i}) \ {j} ∈ L)
    (hM : ¬ L.HasHypergraphMatching (s + 1)) :
    L.card + (m - s).choose 2 ≤ m.choose 2 := by
  -- some pattern pair {t, 2s+1-t} is missing
  have hpat : ∃ t, t ≤ s ∧ ∀ (ht1 : t < n) (ht2 : 2 * s + 1 - t < n),
      ({⟨t, ht1⟩, ⟨2 * s + 1 - t, ht2⟩} : Finset (Fin n)) ∉ L := by
    by_contra hcon
    push Not at hcon
    choose h1 h2 hmem using hcon
    apply hM
    let g : Fin (s + 1) → Finset (Fin n) := fun t =>
      {⟨t, h1 t (by omega)⟩, ⟨2 * s + 1 - t, h2 t (by omega)⟩}
    have hg : ∀ (t t' : Fin (s + 1)), t ≠ t' → Disjoint (g t) (g t') := by
      intro t t' htt
      have htt' : (t : ℕ) ≠ t' := fun h => htt (Fin.ext h)
      rw [disjoint_left]
      intro x hx hx'
      simp only [g, mem_insert, mem_singleton, Fin.ext_iff] at hx hx'
      have := t.isLt
      have := t'.isLt
      omega
    have hginj : Function.Injective g := by
      intro t t' h
      by_contra hne
      have hd := hg t t' hne
      rw [h, disjoint_self_iff_empty] at hd
      have : (⟨(t' : ℕ), h1 t' (by omega)⟩ : Fin n) ∈ g t' := by simp [g]
      rw [hd] at this
      simp at this
    refine ⟨univ.image g, ?_, ?_, ?_⟩
    · intro e he
      obtain ⟨t, -, rfl⟩ := mem_image.mp he
      exact hmem t (by omega)
    · rw [card_image_of_injective _ hginj, card_univ, Fintype.card_fin]
    · rw [coe_image]
      rintro x ⟨t, -, rfl⟩ y ⟨t', -, rfl⟩ hxy
      exact hg t t' (fun h => hxy (by rw [h]))
  obtain ⟨t, hts, hmiss⟩ := hpat
  have htn : t < n := by omega
  have hqn : 2 * s + 1 - t < n := by omega
  -- every edge meets [t] or lies in [t, 2s+1-t)
  have hcover : ∀ e ∈ L, (∃ x ∈ e, (x : ℕ) < t) ∨
      ∀ x ∈ e, t ≤ (x : ℕ) ∧ (x : ℕ) < 2 * s + 1 - t := by
    intro e he
    by_contra hcon
    push Not at hcon
    obtain ⟨hnot, y, hy, hyc⟩ := hcon
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (hL e he).1
    -- order the pair
    wlog hlt : a < b generalizing a b
    · exact this b a (Ne.symm hab) (by rw [pair_comm]; exact he) (by
        intro x hx; exact hnot x (by rw [pair_comm]; exact hx)) (by rw [pair_comm]; exact hy)
        (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hab))
    have hat : t ≤ (a : ℕ) := hnot a (by simp)
    have hbt : t ≤ (b : ℕ) := hnot b (by simp)
    have hab' : (a : ℕ) < b := hlt
    have hbq : 2 * s + 1 - t ≤ (b : ℕ) := by
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · have := hyc (hnot y (by simp)); omega
      · exact hyc (hnot y (by simp))
    set p : Fin n := ⟨t, htn⟩
    set q : Fin n := ⟨2 * s + 1 - t, hqn⟩
    -- step 1: move a down to t
    have h1 : ({p, b} : Finset (Fin n)) ∈ L := by
      by_cases hap : (a : ℕ) = t
      · have : a = p := Fin.ext hap
        rw [← this]; exact he
      · have hpa : p < a := by
          show (t : ℕ) < a
          omega
        have := hsh {a, b} he p a hpa (by
          simp only [mem_insert, mem_singleton, not_or, Fin.ext_iff]
          constructor <;> simp [p] <;> omega) (by simp)
        convert this using 1
        ext x
        simp only [mem_insert, mem_singleton, mem_sdiff, mem_union, Fin.ext_iff]
        simp only [p] at *
        omega
    -- step 2: move b down to 2s+1-t
    have h2 : ({p, q} : Finset (Fin n)) ∈ L := by
      by_cases hbq' : (b : ℕ) = 2 * s + 1 - t
      · have : b = q := Fin.ext hbq'
        rw [← this]; exact h1
      · have hqb : q < b := by
          show 2 * s + 1 - t < (b : ℕ)
          omega
        have := hsh {p, b} h1 q b hqb (by
          simp only [mem_insert, mem_singleton, not_or, Fin.ext_iff]
          simp only [p, q]
          omega) (by simp)
        convert this using 1
        ext x
        simp only [mem_insert, mem_singleton, mem_sdiff, mem_union, Fin.ext_iff]
        simp only [p, q] at *
        omega
    exact hmiss htn hqn h2
  -- count
  have hX := count_meet m t (by omega) hmn
  set Rm := (univ : Finset (Fin n)).filter (fun x : Fin n => (x : ℕ) < m)
  set X := (Rm.powersetCard 2).filter (fun e : Finset (Fin n) => ∃ x ∈ e, (x : ℕ) < t)
  set I := (univ : Finset (Fin n)).filter (fun x : Fin n => t ≤ (x : ℕ) ∧ (x : ℕ) < 2 * s + 1 - t)
  have hLXY : L ⊆ X ∪ I.powersetCard 2 := by
    intro e he
    rw [mem_union]
    rcases hcover e he with h | h
    · left
      rw [mem_filter, mem_powersetCard]
      refine ⟨⟨?_, (hL e he).1⟩, h⟩
      intro x hx
      simp only [Rm, mem_filter, mem_univ, true_and]
      exact (hL e he).2 x hx
    · right
      rw [mem_powersetCard]
      refine ⟨?_, (hL e he).1⟩
      intro x hx
      simp only [I, mem_filter, mem_univ, true_and]
      exact h x hx
  have hI : I.card = 2 * (s - t) + 1 := by
    rw [card_Ico t (2 * s + 1 - t) (by omega) (by omega)]
    omega
  have hcardL := (card_le_card hLXY).trans (card_union_le _ _)
  rw [card_powersetCard, hI, choose2_odd] at hcardL
  have hstep := choose2_step (m - s) (2 * (s - t) + 1) (by omega) (s - t)
  rw [show m - s + (s - t) = m - t by omega] at hstep
  have e1 : (s - t) * (2 * (s - t) + 1) = (s - t) * (2 * (s - t) + 1) := rfl
  generalize (s - t) * (2 * (s - t) + 1) = P at hcardL hstep
  omega

end Induct

end Erdos1020FRR.Upward

namespace Erdos1020FRR.Upward

open Finset UV FinsetFamily

section Gen

variable {n : ℕ}

private theorem map_preimage_eq (m : ℕ) (hmn : m ≤ n) (e : Finset (Fin n)) (he : ∀ x ∈ e, (x : ℕ) < m) :
    (e.preimage (Fin.castLEEmb hmn) (Fin.castLEEmb hmn).injective.injOn).map
      (Fin.castLEEmb hmn) = e := by
  ext x
  simp only [mem_map, mem_preimage]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    refine ⟨⟨x, he x hx⟩, ?_, ?_⟩
    · have : Fin.castLEEmb hmn ⟨x, he x hx⟩ = x := Fin.ext rfl
      rw [this]; exact hx
    · exact Fin.ext rfl

/-- A family on Fin n supported on [m] is counted by f m. -/
private theorem transport (m r k : ℕ) (hmn : m ≤ n) (G : Finset (Finset (Fin n)))
    (hG : ∀ e ∈ G, e.card = r ∧ ∀ x ∈ e, (x : ℕ) < m) (hM : ¬ G.HasHypergraphMatching k) :
    G.card ≤ Erdos1020.f m r k := by
  classical
  set emb := Fin.castLEEmb hmn
  let pre : Finset (Fin n) → Finset (Fin m) := fun e => e.preimage emb emb.injective.injOn
  have hpre : ∀ e ∈ G, (pre e).map emb = e := fun e he => map_preimage_eq m hmn e (hG e he).2
  set G' := G.image pre
  have hinj : Set.InjOn pre (G : Set (Finset (Fin n))) := by
    intro a ha b hb hab
    rw [← hpre a ha, ← hpre b hb]
    simp only [pre] at hab ⊢
    rw [hab]
  have hcard : G'.card = G.card := card_image_of_injOn hinj
  have hG'r : ∀ e' ∈ G', e'.card = r := by
    intro e' he'
    obtain ⟨e, he, rfl⟩ := mem_image.mp he'
    rw [← card_map emb, hpre e he]
    exact (hG e he).1
  have hM' : ¬ G'.HasHypergraphMatching k := by
    rintro ⟨M', hM'G, hM'c, hM'd⟩
    apply hM
    refine ⟨M'.image (fun e' => e'.map emb), ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨e', he', rfl⟩ := mem_image.mp hx
      obtain ⟨e, he, rfl⟩ := mem_image.mp (hM'G he')
      rw [hpre e he]; exact he
    · rw [card_image_of_injective _ (map_injective emb), hM'c]
    · rw [coe_image]
      rintro x ⟨a, ha, rfl⟩ y ⟨b, hb, rfl⟩ hxy
      rw [disjoint_map]
      exact hM'd ha hb (fun h => hxy (by rw [h]))
  rw [← hcard]
  unfold Erdos1020.f Hypergraph.extremalNumber
  apply le_sup (f := Finset.card)
  rw [@Finset.mem_filter _ (fun X : Finset (Finset (Fin m)) => ¬ X.HasHypergraphMatching k)
    (fun X => Classical.propDecidable (¬ X.HasHypergraphMatching k))]
  refine ⟨?_, hM'⟩
  rw [mem_powerset]
  intro e he
  rw [mem_powersetCard]
  exact ⟨subset_univ _, hG'r e he⟩

/-- the link of the top vertex v = m of a shifted family has no k-matching once 3k ≤ m -/
private theorem link_nomatch (m k r : ℕ) (hm : (r + 1) * k ≤ m) (hmn : m < n) (G : Finset (Finset (Fin n)))
    (hG : ∀ A ∈ G, ∀ i j : Fin n, i < j → i ∉ A → j ∈ A → (A ∪ {i}) \ {j} ∈ G) (hM : ¬ G.HasHypergraphMatching k)
    (L : Finset (Finset (Fin n)))
    (hL : ∀ e ∈ L, e.card = r ∧ (∀ x ∈ e, (x : ℕ) < m) ∧ insert (⟨m, hmn⟩ : Fin n) e ∈ G) :
    ¬ L.HasHypergraphMatching k := by
  classical
  rintro ⟨M, hML, hMc, hMd⟩
  set v : Fin n := ⟨m, hmn⟩ with hv
  set U := M.biUnion id with hUdef
  have hU : U.card ≤ r * k := by
    calc U.card ≤ ∑ e ∈ M, (id e).card := card_biUnion_le
      _ = ∑ _e ∈ M, r := sum_congr rfl (fun e he => (hL e (hML he)).1)
      _ = r * k := by rw [sum_const, smul_eq_mul, hMc, mul_comm]
  set Rm := (univ : Finset (Fin n)).filter (fun x : Fin n => (x : ℕ) < m)
  have hAv : k ≤ (Rm \ U).card := by
    have h1 := le_card_sdiff U Rm
    rw [card_lt m hmn.le] at h1
    have : (r + 1) * k = r * k + k := by ring
    generalize r * k = P at hU hm this
    omega
  obtain ⟨C, hCA, hCc⟩ := exists_subset_card_eq hAv
  have hcardeq : Fintype.card {x // x ∈ M} = Fintype.card {x // x ∈ C} := by
    rw [Fintype.card_coe, Fintype.card_coe, hMc, hCc]
  let g : {x // x ∈ M} ≃ {x // x ∈ C} := Fintype.equivOfCardEq hcardeq
  have hgC : ∀ e : {x // x ∈ M}, (g e).1 ∈ Rm ∧ (g e).1 ∉ U := by
    intro e
    have := hCA (g e).2
    exact mem_sdiff.mp this
  have hgnot : ∀ e e' : {x // x ∈ M}, (g e).1 ∉ e'.1 := by
    intro e e' hc
    exact (hgC e).2 (mem_biUnion.mpr ⟨e'.1, e'.2, hc⟩)
  let φ : {x // x ∈ M} → Finset (Fin n) := fun e => insert (g e).1 e.1
  have hφd : ∀ e1 e2 : {x // x ∈ M}, e1 ≠ e2 → Disjoint (φ e1) (φ e2) := by
    intro e1 e2 hne
    rw [disjoint_left]
    intro x hx1 hx2
    simp only [φ, mem_insert] at hx1 hx2
    rcases hx1 with h1 | h1 <;> rcases hx2 with h2 | h2
    · exact hne (g.injective (Subtype.ext (h1.symm.trans h2)))
    · exact hgnot e1 e2 (h1 ▸ h2)
    · exact hgnot e2 e1 (h2 ▸ h1)
    · exact disjoint_left.mp (hMd e1.2 e2.2 (fun h => hne (Subtype.ext h))) h1 h2
  have hφinj : Function.Injective φ := by
    intro e1 e2 h
    by_contra hne
    have hd := hφd e1 e2 hne
    rw [h, disjoint_self_iff_empty] at hd
    have : (g e2).1 ∈ φ e2 := mem_insert_self _ _
    rw [hd] at this
    simp at this
  have hφG : ∀ e : {x // x ∈ M}, φ e ∈ G := by
    intro e
    obtain ⟨-, hlt, hins⟩ := hL e.1 (hML e.2)
    set c := (g e).1
    have hcm : (c : ℕ) < m := by
      have := (hgC e).1
      simp only [Rm, mem_filter, mem_univ, true_and] at this
      exact this
    have hcv : c < v := by
      show (c : ℕ) < m
      exact hcm
    have hvnot : v ∉ e.1 := by
      intro hve
      have := hlt v hve
      simp [hv] at this
    have hcnot : c ∉ insert v e.1 := by
      rw [mem_insert, not_or]
      exact ⟨ne_of_lt hcv, hgnot e e⟩
    have := hG (insert v e.1) hins c v hcv hcnot (mem_insert_self _ _)
    convert this using 1
    ext x
    simp only [φ, mem_insert, mem_sdiff, mem_union, mem_singleton]
    constructor
    · rintro (h | h)
      · refine ⟨Or.inr h, ?_⟩
        rw [h]; exact ne_of_lt hcv
      · refine ⟨Or.inl (Or.inr h), ?_⟩
        rintro rfl; exact hvnot h
    · rintro ⟨(h | h) | h, hx⟩
      · exact absurd h hx
      · exact Or.inr h
      · exact Or.inl h
  apply hM
  refine ⟨M.attach.image φ, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨e, -, rfl⟩ := mem_image.mp hx
    exact hφG e
  · rw [card_image_of_injective _ hφinj, card_attach, hMc]
  · rw [coe_image]
    rintro x ⟨a, -, rfl⟩ y ⟨b, -, rfl⟩ hxy
    exact hφd a b (fun h => hxy (by rw [h]))

private theorem trace_step (k r : ℕ) (hk : 1 ≤ k) (a m0 : ℕ) (ham : a ≤ m0) (hm0 : (r + 1) * k ≤ m0)
    (hprev : ∀ m, a ≤ m → m ≤ n → ∀ L : Finset (Finset (Fin n)),
      (∀ e ∈ L, e.card = r ∧ ∀ x ∈ e, (x : ℕ) < m) →
      (∀ A ∈ L, ∀ i j : Fin n, i < j → i ∉ A → j ∈ A → (A ∪ {i}) \ {j} ∈ L) →
      ¬ L.HasHypergraphMatching k → L.card + (m - (k - 1)).choose r ≤ m.choose r)
    (hbase : Erdos1020.f m0 (r + 1) k + (m0 - (k - 1)).choose (r + 1) ≤ m0.choose (r + 1))
    (G : Finset (Finset (Fin n))) (hG3 : ∀ e ∈ G, e.card = r + 1)
    (hGM : ¬ G.HasHypergraphMatching k)
    (hG : ∀ A ∈ G, ∀ i j : Fin n, i < j → i ∉ A → j ∈ A → (A ∪ {i}) \ {j} ∈ G) :
    ∀ m, m0 ≤ m → m ≤ n →
      (G.filter (fun A : Finset (Fin n) => ∀ x ∈ A, (x : ℕ) < m)).card +
        (m - (k - 1)).choose (r + 1) ≤ m.choose (r + 1) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro hmn
    have := transport m0 (r + 1) k hmn (G.filter (fun A : Finset (Fin n) => ∀ x ∈ A, (x : ℕ) < m0))
      (fun e he => ⟨hG3 e (filter_subset _ _ he), (mem_filter.mp he).2⟩)
      (fun ⟨M, hMG, hMc, hMd⟩ => hGM ⟨M, hMG.trans (filter_subset _ _), hMc, hMd⟩)
    omega
  | succ m hm ih =>
    intro hmn
    have ih := ih (by omega)
    have hmlt : m < n := by omega
    set v : Fin n := ⟨m, hmlt⟩ with hv
    set Fm := G.filter (fun A : Finset (Fin n) => ∀ x ∈ A, (x : ℕ) < m) with hFm
    set Fm1 := G.filter (fun A : Finset (Fin n) => ∀ x ∈ A, (x : ℕ) < m + 1) with hFm1
    set Top := Fm1.filter (fun A => v ∈ A) with hTop
    have hrest : Fm1.filter (fun A => ¬ v ∈ A) = Fm := by
      ext A
      simp only [hFm, hFm1, mem_filter]
      constructor
      · rintro ⟨⟨hAG, hA⟩, hvA⟩
        refine ⟨hAG, fun x hx => ?_⟩
        have h1 := hA x hx
        have h2 : x ≠ v := fun h => hvA (h ▸ hx)
        have h3 : (x : ℕ) ≠ m := fun h => h2 (Fin.ext h)
        omega
      · rintro ⟨hAG, hA⟩
        refine ⟨⟨hAG, fun x hx => by have := hA x hx; omega⟩, fun hvA => ?_⟩
        have := hA v hvA
        simp [hv] at this
    have hsplit : Top.card + Fm.card = Fm1.card := by
      rw [← hrest]
      exact card_filter_add_card_filter_not _
    set L := Top.image (fun A => A.erase v) with hLdef
    have hLc : L.card = Top.card := by
      apply card_image_of_injOn
      intro A hA B hB h
      have hvA := (mem_filter.mp hA).2
      have hvB := (mem_filter.mp hB).2
      simp only at h
      rw [← insert_erase hvA, ← insert_erase hvB, h]
    have hL : ∀ e ∈ L, e.card = r ∧ (∀ x ∈ e, (x : ℕ) < m) ∧ insert v e ∈ G := by
      intro e he
      obtain ⟨A, hA, rfl⟩ := mem_image.mp he
      have hvA := (mem_filter.mp hA).2
      have hA1 := (mem_filter.mp hA).1
      have hAG := (mem_filter.mp hA1).1
      have hAlt := (mem_filter.mp hA1).2
      refine ⟨?_, ?_, ?_⟩
      · rw [card_erase_of_mem hvA, hG3 A hAG, Nat.add_sub_cancel]
      · intro x hx
        have h1 := hAlt x (mem_of_mem_erase hx)
        have h2 : x ≠ v := ne_of_mem_erase hx
        have h3 : (x : ℕ) ≠ m := fun h => h2 (Fin.ext h)
        omega
      · rw [insert_erase hvA]; exact hAG
    have hLnm := link_nomatch m k r (by omega) hmlt G hG hGM L hL
    have hLsh : ∀ e ∈ L, ∀ i j : Fin n, i < j → i ∉ e → j ∈ e → (e ∪ {i}) \ {j} ∈ L := by
      intro e he i j hij hie hje
      obtain ⟨he2, hlt, hins⟩ := hL e he
      have hjm : (j : ℕ) < m := hlt j hje
      have hiv : i ≠ v := by
        intro h
        have : (i : ℕ) = m := by rw [h]
        have : (i : ℕ) < j := hij
        omega
      have hjv : j ≠ v := by
        intro h
        have : (j : ℕ) = m := by rw [h]
        omega
      have hvnot : v ∉ e := by
        intro hve
        have := hlt v hve
        simp [hv] at this
      have hA' := hG (insert v e) hins i j hij
        (by rw [mem_insert, not_or]; exact ⟨hiv, hie⟩) (mem_insert_of_mem hje)
      rw [hLdef, mem_image]
      refine ⟨(insert v e ∪ {i}) \ {j}, ?_, ?_⟩
      · rw [hTop, mem_filter, hFm1, mem_filter]
        refine ⟨⟨hA', ?_⟩, ?_⟩
        · intro x hx
          simp only [mem_sdiff, mem_union, mem_insert, mem_singleton] at hx
          rcases hx.1 with (h | h) | h
          · rw [h]; simp [hv]
          · have := hlt x h; omega
          · rw [h]; have : (i : ℕ) < j := hij; omega
        · simp only [mem_sdiff, mem_union, mem_insert, mem_singleton]
          refine ⟨by simp, ?_⟩
          intro h
          exact hjv h.symm
      · ext x
        simp only [mem_erase, mem_sdiff, mem_union, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hxv, (h | h) | h, hxj⟩
          · exact absurd h hxv
          · exact ⟨Or.inl h, hxj⟩
          · exact ⟨Or.inr h, hxj⟩
        · rintro ⟨h | h, hxj⟩
          · exact ⟨fun hx => hvnot (hx ▸ h), Or.inl (Or.inr h), hxj⟩
          · exact ⟨fun hx => hiv (h ▸ hx), Or.inr h, hxj⟩
    have hEG := hprev m (by omega) (by omega) L
      (fun e he => ⟨(hL e he).1, (hL e he).2.1⟩) hLsh hLnm
    have p1 : (m + 1).choose (r + 1) = m.choose r + m.choose (r + 1) := Nat.choose_succ_succ' m r
    have hkr : k ≤ (r + 1) * k := Nat.le_mul_of_pos_left k (by omega)
    have p2 : (m + 1 - (k - 1)).choose (r + 1) =
        (m - (k - 1)).choose r + (m - (k - 1)).choose (r + 1) := by
      rw [show m + 1 - (k - 1) = (m - (k - 1)) + 1 by omega]
      exact Nat.choose_succ_succ' _ r
    omega

private theorem f_le_forall (n r k B : ℕ)
    (h : ∀ H : Finset (Finset (Fin n)), H ⊆ (univ : Finset (Fin n)).powersetCard r →
      ¬ H.HasHypergraphMatching k → H.card ≤ B) : Erdos1020.f n r k ≤ B := by
  classical
  unfold Erdos1020.f Hypergraph.extremalNumber
  apply Finset.sup_le
  intro H hH
  rw [@Finset.mem_filter _ (fun X : Finset (Finset (Fin n)) => ¬ X.HasHypergraphMatching k)
    (fun X => Classical.propDecidable (¬ X.HasHypergraphMatching k))] at hH
  exact h H (mem_powerset.mp hH.1) hH.2


/-- support form of the step: the claim for r on [a, n] and the base at m0 give the claim for r+1 -/
private theorem support_step (k r : ℕ) (hk : 1 ≤ k) (a m0 : ℕ) (ham : a ≤ m0) (hm0 : (r + 1) * k ≤ m0)
    (hprev : ∀ m, a ≤ m → m ≤ n → ∀ L : Finset (Finset (Fin n)),
      (∀ e ∈ L, e.card = r ∧ ∀ x ∈ e, (x : ℕ) < m) →
      (∀ A ∈ L, ∀ i j : Fin n, i < j → i ∉ A → j ∈ A → (A ∪ {i}) \ {j} ∈ L) →
      ¬ L.HasHypergraphMatching k → L.card + (m - (k - 1)).choose r ≤ m.choose r)
    (hbase : Erdos1020.f m0 (r + 1) k + (m0 - (k - 1)).choose (r + 1) ≤ m0.choose (r + 1)) :
    ∀ m, m0 ≤ m → m ≤ n → ∀ L : Finset (Finset (Fin n)),
      (∀ e ∈ L, e.card = r + 1 ∧ ∀ x ∈ e, (x : ℕ) < m) →
      (∀ A ∈ L, ∀ i j : Fin n, i < j → i ∉ A → j ∈ A → (A ∪ {i}) \ {j} ∈ L) →
      ¬ L.HasHypergraphMatching k → L.card + (m - (k - 1)).choose (r + 1) ≤ m.choose (r + 1) := by
  intro m hm hmn L hL hLsh hLM
  have := trace_step k r hk a m0 ham hm0 hprev hbase L (fun e he => (hL e he).1) hLM hLsh m hm hmn
  rwa [filter_true_of_mem (fun A hA => (hL A hA).2)] at this

/-- the graph case, unconditionally -/
private theorem support_two (k : ℕ) (hk : 1 ≤ k) :
    ∀ m, 2 * k + (k - 1) * (2 - 1) ≤ m → m ≤ n → ∀ L : Finset (Finset (Fin n)),
      (∀ e ∈ L, e.card = 2 ∧ ∀ x ∈ e, (x : ℕ) < m) →
      (∀ A ∈ L, ∀ i j : Fin n, i < j → i ∉ A → j ∈ A → (A ∪ {i}) \ {j} ∈ L) →
      ¬ L.HasHypergraphMatching k → L.card + (m - (k - 1)).choose 2 ≤ m.choose 2 := by
  intro m hm hmn L hL hLsh hLM
  exact eg_shifted m (k - 1) (by omega) hmn L hL hLsh (by rwa [show k - 1 + 1 = k by omega])

private theorem f_of_support (r k : ℕ) (n : ℕ)
    (hS : ∀ L : Finset (Finset (Fin n)),
      (∀ e ∈ L, e.card = r ∧ ∀ x ∈ e, (x : ℕ) < n) →
      (∀ A ∈ L, ∀ i j : Fin n, i < j → i ∉ A → j ∈ A → (A ∪ {i}) \ {j} ∈ L) →
      ¬ L.HasHypergraphMatching k → L.card + (n - (k - 1)).choose r ≤ n.choose r) (hk : 1 ≤ k)
    (hkn : k ≤ n) :
    Erdos1020.f n r k ≤ n.choose r - (n - k + 1).choose r := by
  apply f_le_forall
  intro H hH hM
  obtain ⟨G, hGc, hG3, hGM, hGs⟩ :=
    exists_shifted r k H (fun e he => (mem_powersetCard.mp (hH he)).2) hM
  have key := hS G (fun e he => ⟨hG3 e he, fun x _ => x.isLt⟩)
    (fun A hA i j hij hi hj => shifted_mem G hGs A hA i j hij hi hj) hGM
  rw [hGc, show n - (k - 1) = n - k + 1 by omega] at key
  omega

/-- triple systems: the star bound at one point m0 ≥ 3k propagates upward -/
private theorem from_base (k : ℕ) (hk : 1 ≤ k) (m0 : ℕ) (hm0 : 3 * k ≤ m0)
    (hbase : Erdos1020.f m0 3 k ≤ m0.choose 3 - (m0 - k + 1).choose 3) (n : ℕ) (hn : m0 ≤ n) :
    Erdos1020.f n 3 k ≤ n.choose 3 - (n - k + 1).choose 3 := by
  have hle : (m0 - k + 1).choose 3 ≤ m0.choose 3 := Nat.choose_le_choose 3 (by omega)
  have hb' : Erdos1020.f m0 (2 + 1) k + (m0 - (k - 1)).choose (2 + 1) ≤ m0.choose (2 + 1) := by
    rw [show m0 - (k - 1) = m0 - k + 1 by omega]
    show Erdos1020.f m0 3 k + (m0 - k + 1).choose 3 ≤ m0.choose 3
    omega
  apply f_of_support 3 k n _ hk (by omega)
  intro L hL hLsh hLM
  exact support_step (n := n) k 2 hk (2 * k + (k - 1) * (2 - 1)) m0 (by omega) (by omega)
    (support_two k hk) hb' n hn le_rfl L hL hLsh hLM

end Gen

end Erdos1020FRR.Upward

open Finset
namespace Erdos1020FRR

/-- `F` is shiftedfrom `m` on: replacing an element `j` of a member by a smaller element
`i ≥ m` not in that member gives a member. -/
private def Shifted (m : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ F, ∀ j ∈ A, ∀ i, m ≤ i → i < j → i ∉ A → insert i (A.erase j) ∈ F

-- Transport a shifted family to the one-based labels used in the boundary count.
-- The formulation with natural-number vertices is adapted from @Mapika's Erdos1020 proof.
private lemma f_le_of_shifted (n r k B : ℕ)
    (h : ∀ F : Finset (Finset ℕ), F ⊆ (Icc 1 n).powersetCard r →
      ¬ F.HasHypergraphMatching k → Shifted 1 F → F.card ≤ B) :
    Erdos1020.f n r k ≤ B := by
  classical
  apply Upward.f_le_forall
  intro H hH hM
  obtain ⟨G,hGc,hGu,hGn,hGs⟩ :=
    Upward.exists_shifted r k H
      (fun e he => (mem_powersetCard.mp (hH he)).2) hM
  let v : Fin n ↪ ℕ := ⟨fun i => i.val+1,
    fun i j he => Fin.ext (by change i.val+1 = j.val+1 at he; omega)⟩
  let e : Finset (Fin n) ↪ Finset ℕ := (Finset.mapEmbedding v).toEmbedding
  rw [← hGc, ← card_map e]
  apply h
  · intro A hA
    obtain ⟨A',hA',rfl⟩ := mem_map.mp hA
    refine mem_powersetCard.mpr ⟨?_,by change (A'.map v).card = r; rw [card_map]; exact hGu A' hA'⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    change y.val+1 ∈ Icc 1 n
    exact mem_Icc.mpr ⟨by omega,y.isLt⟩
  · rintro ⟨M,hMs,hMc,hMd⟩
    apply hGn
    let N := G.filter (fun A => e A ∈ M)
    have hNM : N.map e = M := by
      ext A
      constructor
      · intro hA
        obtain ⟨A',hA',rfl⟩ := mem_map.mp hA
        exact (mem_filter.mp hA').2
      · intro hA
        obtain ⟨A',hA',rfl⟩ := mem_map.mp (hMs hA)
        exact mem_map.mpr ⟨A',mem_filter.mpr ⟨hA',hA⟩,rfl⟩
    refine ⟨N,filter_subset _ _,by rw [← hMc,← hNM,card_map],?_⟩
    intro a ha b hb hab
    exact (disjoint_map v).mp
      (hMd (mem_filter.mp ha).2 (mem_filter.mp hb).2 (e.injective.ne hab))
  · intro A hA j hj i hi hij hiA
    obtain ⟨A',hA',rfl⟩ := mem_map.mp hA
    obtain ⟨j',hj',rfl⟩ := mem_map.mp hj
    have hjv : v j' = j'.val+1 := rfl
    let i' : Fin n := ⟨i-1,by have := j'.isLt; omega⟩
    have hiv : v i' = i := by change i-1+1 = i; omega
    have hi' : i' ∉ A' := by
      intro hx
      apply hiA
      exact mem_map.mpr ⟨i',hx,hiv⟩
    have hlt : i' < j' := by
      change i-1 < j'.val
      omega
    let A'' := (A' ∪ {i'}) \ {j'}
    have hA'' : A'' ∈ G :=
      Upward.shifted_mem G hGs A' hA' i' j' hlt hi' hj'
    refine mem_map.mpr ⟨A'',hA'',?_⟩
    change ((A' ∪ {i'}) \ {j'}).map v = insert i ((A'.map v).erase (v j'))
    rw [Finset.map_sdiff, Finset.map_union, map_singleton, map_singleton]
    calc
      (A'.map v ∪ {v i'}) \ {v j'} = insert (v i') ((A'.map v).erase (v j')) := by
        ext x
        simp only [mem_sdiff, mem_union, mem_singleton, mem_insert, mem_erase]
        have hne : v i' ≠ v j' := v.injective.ne hlt.ne
        constructor
        · rintro ⟨hx | hx, hxj⟩
          · exact Or.inr ⟨hxj, hx⟩
          · exact Or.inl hx
        · rintro (hx | ⟨hxj, hx⟩)
          · exact ⟨Or.inr hx, fun he => hne (hx.symm.trans he)⟩
          · exact ⟨Or.inl hx, hxj⟩
      _ = _ := congrArg (fun y => insert y ((A'.map v).erase (v j'))) hiv

private def triple (a b c : ℕ) : Finset ℕ := {a,b,c}

private lemma triple_inj {a b c x y z : ℕ} (hab : a < b) (hbc : b < c)
    (hxy : x < y) (hyz : y < z) (h : triple a b c = triple x y z) :
    a = x ∧ b = y ∧ c = z := by
  have ha : a ∈ triple x y z := by rw [← h]; simp [triple]
  have hb : b ∈ triple x y z := by rw [← h]; simp [triple]
  have hc : c ∈ triple x y z := by rw [← h]; simp [triple]
  have hx : x ∈ triple a b c := by rw [h]; simp [triple]
  have hz : z ∈ triple a b c := by rw [h]; simp [triple]
  simp only [triple, mem_insert, mem_singleton] at ha hb hc hx hz
  omega

private lemma sorted_triple {e : Finset ℕ} (he : e.card = 3) :
    ∃ a b c, a < b ∧ b < c ∧ e = triple a b c := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp he
  by_cases h₁ : x < y <;> by_cases h₂ : x < z <;> by_cases h₃ : y < z
  · exact ⟨x,y,z,h₁,h₃,rfl⟩
  · exact ⟨x,z,y,h₂,by omega,by ext w; simp only [triple, mem_insert, mem_singleton]; omega⟩
  · omega
  · exact ⟨z,x,y,by omega,h₁,by ext w; simp only [triple, mem_insert, mem_singleton]; omega⟩
  · exact ⟨y,x,z,by omega,h₂,by ext w; simp only [triple, mem_insert, mem_singleton]; omega⟩
  · omega
  · exact ⟨y,z,x,h₃,by omega,by ext w; simp only [triple, mem_insert, mem_singleton]; omega⟩
  · exact ⟨z,y,x,by omega,by omega,by ext w; simp only [triple, mem_insert, mem_singleton]; omega⟩

private lemma triple_down {F : Finset (Finset ℕ)} (hF : Shifted 1 F)
    {a b c x y z : ℕ} (ha : 1 ≤ a) (hab : a < b) (hbc : b < c)
    (hxy : x < y) (hyz : y < z) (hax : a ≤ x) (hby : b ≤ y) (hcz : c ≤ z)
    (he : triple x y z ∈ F) : triple a b c ∈ F := by
  have h₁ : triple a y z ∈ F := by
    rcases eq_or_lt_of_le hax with rfl | hl
    · exact he
    · have hnot : a ∉ triple x y z := by simp only [triple, mem_insert, mem_singleton]; omega
      have hs := hF _ he x (by simp [triple]) a ha hl hnot
      have heq : insert a ((triple x y z).erase x) = triple a y z := by
        ext v
        simp only [triple, mem_insert, mem_erase, mem_singleton]
        omega
      rwa [heq] at hs
  have h₂ : triple a b z ∈ F := by
    rcases eq_or_lt_of_le hby with rfl | hl
    · exact h₁
    · have hnot : b ∉ triple a y z := by simp only [triple, mem_insert, mem_singleton]; omega
      have hs := hF _ h₁ y (by simp [triple]) b (by omega) hl hnot
      have heq : insert b ((triple a y z).erase y) = triple a b z := by
        ext v
        simp only [triple, mem_insert, mem_erase, mem_singleton]
        omega
      rwa [heq] at hs
  rcases eq_or_lt_of_le hcz with rfl | hl
  · exact h₂
  · have hnot : c ∉ triple a b z := by simp only [triple, mem_insert, mem_singleton]; omega
    have hs := hF _ h₂ z (by simp [triple]) c (by omega) hl hnot
    have heq : insert c ((triple a b z).erase z) = triple a b c := by
      ext v
      simp only [triple, mem_insert, mem_erase, mem_singleton]
      omega
    rwa [heq] at hs

private lemma matching_of_indexed {ι : Type*} (S : Finset ι) (E : ι → Finset ℕ)
    (F : Finset (Finset ℕ)) (hsub : ∀ i ∈ S, E i ∈ F)
    (hne : ∀ i ∈ S, (E i).Nonempty)
    (hdisj : (S : Set ι).PairwiseDisjoint E) : F.HasHypergraphMatching S.card := by
  classical
  refine ⟨S.image E, ?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hl
    exact hsub i hi
  · apply card_image_of_injOn
    intro i hi j hj he
    by_contra hn
    obtain ⟨z,hz⟩ := hne i hi
    exact disjoint_left.mp (hdisj hi hj hn) hz (he ▸ hz)
  · intro a ha b hb hab
    obtain ⟨i, hi, rfl⟩ := mem_image.mp (mem_coe.mp ha)
    obtain ⟨j, hj, rfl⟩ := mem_image.mp (mem_coe.mp hb)
    exact hdisj hi hj (fun h => hab (congrArg E h))

private lemma hall_obstruction (F : Finset (Finset ℕ)) (k : ℕ) (hk : 0 < k)
    (hm : ¬ F.HasHypergraphMatching k) :
    ∃ t, 1 ≤ t ∧ t ≤ k ∧
      k-t+1 ≤ ((Icc 1 k).filter (fun i => triple i (2*k+1-i) (3*k-t+1) ∉ F)).card := by
  classical
  let N (z : Fin k) := (Icc 1 k).filter (fun i => triple i (2*k+1-i) (3*k-z.val) ∈ F)
  have hfail : ¬ ∀ z : Fin k, z.val+1 ≤ (N z).card := by
    intro hN
    have hHall (J : Finset (Fin k)) : J.card ≤ (J.biUnion N).card := by
      by_cases hj : J.Nonempty
      · let z := J.max' hj
        have hz : z ∈ J := max'_mem _ _
        have hsJ : J ⊆ Iic z := by
          intro w hw
          exact mem_Iic.mpr (le_max' _ _ hw)
        have hcard : J.card ≤ z.val+1 := by
          simpa only [Fin.card_Iic] using card_le_card hsJ
        exact hcard.trans ((hN z).trans (card_le_card
          (fun _ hw => mem_biUnion.mpr ⟨z,hz,hw⟩)))
      · simp [not_nonempty_iff_eq_empty.mp hj]
    obtain ⟨f, hf, hmem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective N).mp hHall
    let E (z : Fin k) := triple (f z) (2*k+1-f z) (3*k-z.val)
    have hM := matching_of_indexed univ E F
      (fun z _ => (mem_filter.mp (hmem z)).2)
      (fun z _ => ⟨f z, by simp [E, triple]⟩) ?_
    · exact hm (by simpa using hM)
    · intro a _ b _ hab
      have haf := mem_Icc.mp (mem_filter.mp (hmem a)).1
      have hbf := mem_Icc.mp (mem_filter.mp (hmem b)).1
      have ha := a.isLt
      have hb := b.isLt
      have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
      have hd := hf.ne hab
      change Disjoint (E a) (E b)
      rw [disjoint_left]
      simp only [E, triple, mem_insert, mem_singleton]
      omega
  push Not at hfail
  obtain ⟨z, hz⟩ := hfail
  refine ⟨z.val+1, by omega, z.isLt, ?_⟩
  have hsub : 3*k-(z.val+1)+1 = 3*k-z.val := by have := z.isLt; omega
  rw [hsub]
  have hC := card_filter_add_card_filter_not
    (s := Icc 1 k) (p := fun i => triple i (2*k+1-i) (3*k-z.val) ∈ F)
  change (N z).card + _ = _ at hC
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hC
  omega

private def pairs (a b : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc a b) ×ˢ (Icc a b)).filter (fun p => p.1 < p.2)

private def triples (a b : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Icc a b) ×ˢ ((Icc a b) ×ˢ (Icc a b))).filter
    (fun p => p.1 < p.2.1 ∧ p.2.1 < p.2.2)

private lemma mem_pairs {a b x y : ℕ} : (x,y) ∈ pairs a b ↔ a ≤ x ∧ x < y ∧ y ≤ b := by
  simp only [pairs, mem_filter, mem_product, mem_Icc]
  omega

private lemma mem_triples {a b x y z : ℕ} :
    (x,y,z) ∈ triples a b ↔ a ≤ x ∧ x < y ∧ y < z ∧ z ≤ b := by
  simp only [triples, mem_filter, mem_product, mem_Icc]
  omega

private lemma card_pairs (a b : ℕ) : (pairs a b).card = (b+1-a).choose 2 := by
  calc
    (pairs a b).card = ((Icc a b).powersetCard 2).card := by
      apply card_bij (fun p _ => ({p.1,p.2} : Finset ℕ))
      · rintro ⟨x,y⟩ h
        obtain ⟨h₁,h₂,h₃⟩ := mem_pairs.mp h
        rw [mem_powersetCard, card_pair h₂.ne]
        exact ⟨by simp [insert_subset_iff, mem_Icc]; omega, rfl⟩
      · rintro ⟨x,y⟩ h ⟨z,w⟩ ht he
        obtain ⟨_,h₂,_⟩ := mem_pairs.mp h
        obtain ⟨_,h₃,_⟩ := mem_pairs.mp ht
        change ({x,y} : Finset ℕ) = {z,w} at he
        have hx : x ∈ ({z,w} : Finset ℕ) := by rw [← he]; simp
        have hy : y ∈ ({z,w} : Finset ℕ) := by rw [← he]; simp
        have hz : z ∈ ({x,y} : Finset ℕ) := by rw [he]; simp
        simp only [mem_insert, mem_singleton] at hx hy hz
        have ex : x = z := by omega
        have ey : y = w := by omega
        simp [ex, ey]
      · intro e he
        obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp he
        obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hcard
        have h₁ := mem_Icc.mp (hsub (show x ∈ ({x,y} : Finset ℕ) by simp))
        have h₂ := mem_Icc.mp (hsub (show y ∈ ({x,y} : Finset ℕ) by simp))
        rcases lt_or_gt_of_ne hxy with hl | hl
        · exact ⟨(x,y),mem_pairs.mpr ⟨h₁.1,hl,h₂.2⟩,rfl⟩
        · exact ⟨(y,x),mem_pairs.mpr ⟨h₂.1,hl,h₁.2⟩,by ext z; simp [or_comm]⟩
    _ = _ := by rw [card_powersetCard, Nat.card_Icc]

private lemma triple_mem_powerset {a b x y z : ℕ} (h : (x,y,z) ∈ triples a b) :
    triple x y z ∈ (Icc a b).powersetCard 3 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_triples.mp h
  rw [mem_powersetCard, triple, card_triple_eq_three_iff]
  exact ⟨by simp [insert_subset_iff, mem_Icc]; omega, by omega⟩

private lemma card_triples (a b : ℕ) : (triples a b).card = (b+1-a).choose 3 := by
  calc
    (triples a b).card = ((Icc a b).powersetCard 3).card := by
      apply card_bij (fun p _ => triple p.1 p.2.1 p.2.2)
      · rintro ⟨x,y,z⟩ h
        exact triple_mem_powerset h
      · rintro ⟨a,b,c⟩ h ⟨x,y,z⟩ ht he
        obtain ⟨_,h₁,h₂,_⟩ := mem_triples.mp h
        obtain ⟨_,h₃,h₄,_⟩ := mem_triples.mp ht
        obtain ⟨rfl,rfl,rfl⟩ := triple_inj h₁ h₂ h₃ h₄ he
        rfl
      · intro e he
        obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp he
        obtain ⟨x,y,z,h₁,h₂,rfl⟩ := sorted_triple hcard
        have hx := mem_Icc.mp (hsub (show x ∈ triple x y z by simp [triple]))
        have hz := mem_Icc.mp (hsub (show z ∈ triple x y z by simp [triple]))
        exact ⟨(x,y,z),mem_triples.mpr ⟨hx.1,h₁,h₂,hz.2⟩,rfl⟩
    _ = _ := by rw [card_powersetCard, Nat.card_Icc]

private def extendLast (S : Finset (ℕ × ℕ)) (W : Finset ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (S ×ˢ W).map ⟨fun p => (p.1.1,p.1.2,p.2), by
    rintro ⟨⟨a,b⟩,c⟩ ⟨⟨x,y⟩,z⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    tauto⟩

private lemma mem_extendLast {S : Finset (ℕ × ℕ)} {W : Finset ℕ} {a b c : ℕ} :
    (a,b,c) ∈ extendLast S W ↔ (a,b) ∈ S ∧ c ∈ W := by
  constructor
  · intro h
    obtain ⟨⟨⟨x,y⟩,z⟩,hm,he⟩ := mem_map.mp h
    change (x,y,z) = (a,b,c) at he
    cases he
    exact mem_product.mp hm
  · exact fun h => mem_map.mpr ⟨((a,b),c),mem_product.mpr h,rfl⟩

private lemma card_extendLast (S : Finset (ℕ × ℕ)) (W : Finset ℕ) :
    (extendLast S W).card = S.card * W.card := by
  simp [extendLast]

private lemma card_pair_cut (a U n T : ℕ) (ha₀ : 1 ≤ a) (ha : a ≤ T) (ht : T ≤ U+1) (hu : U ≤ n) :
    ((pairs a n).filter (fun p => p.1 ≤ U ∧ T ≤ p.2)).card + (T-a).choose 2 =
      (U+1-a).choose 2 + (n-U)*(U+1-a) := by
  let L := pairs a U \ pairs a (T-1)
  let R := Icc a U ×ˢ Icc (U+1) n
  have he : (pairs a n).filter (fun p => p.1 ≤ U ∧ T ≤ p.2) = L ∪ R := by
    ext ⟨x,y⟩
    simp only [mem_filter, mem_pairs, mem_union, L, R, mem_sdiff, mem_product, mem_Icc]
    omega
  have hd : Disjoint L R := by
    rw [disjoint_left]
    rintro ⟨x,y⟩ h₁ h₂
    simp only [L, R, mem_sdiff, mem_pairs, mem_product, mem_Icc] at h₁ h₂
    omega
  have hsub : pairs a (T-1) ⊆ pairs a U := by
    rintro ⟨x,y⟩ h
    simp only [mem_pairs] at h ⊢
    omega
  have hL : L.card + (T-a).choose 2 = (U+1-a).choose 2 := by
    have hc := card_sdiff_add_card_eq_card hsub
    rw [card_pairs, card_pairs, show T-1+1-a = T-a by omega] at hc
    exact hc
  rw [he, card_union_of_disjoint hd, show R.card = (n-U)*(U+1-a) by
    simp [R, Nat.card_Icc, Nat.mul_comm]]
  omega

private lemma card_triple_cut (a U n T : ℕ) (ha : 1 ≤ a) (hat : a ≤ T) (ht : T ≤ U+1) (hu : U ≤ n) :
    ((triples a n).filter (fun p => p.2.1 ≤ U ∧ T ≤ p.2.2)).card + (T-a).choose 3 =
      (U+1-a).choose 3 + (n-U)*(U+1-a).choose 2 := by
  let L := triples a U \ triples a (T-1)
  let R := extendLast (pairs a U) (Icc (U+1) n)
  have he : (triples a n).filter (fun p => p.2.1 ≤ U ∧ T ≤ p.2.2) = L ∪ R := by
    ext ⟨x,y,z⟩
    simp only [mem_filter, mem_triples, mem_union, L, R, mem_sdiff, mem_extendLast,
      mem_pairs, mem_Icc]
    omega
  have hd : Disjoint L R := by
    rw [disjoint_left]
    rintro ⟨x,y,z⟩ h₁ h₂
    simp only [L, R, mem_sdiff, mem_triples, mem_extendLast, mem_pairs, mem_Icc] at h₁ h₂
    omega
  have hsub : triples a (T-1) ⊆ triples a U := by
    rintro ⟨x,y,z⟩ h
    simp only [mem_triples] at h ⊢
    omega
  have hL : L.card + (T-a).choose 3 = (U+1-a).choose 3 := by
    have hc := card_sdiff_add_card_eq_card hsub
    rw [card_triples, card_triples, show T-1+1-a = T-a by omega] at hc
    exact hc
  rw [he, card_union_of_disjoint hd, show R.card = (n-U)*(U+1-a).choose 2 by
    simp [R, card_extendLast, card_pairs, Nat.card_Icc, Nat.mul_comm]]
  omega

private def cone (a B U n T : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (triples a n).filter (fun p => B ≤ p.2.1 ∧ p.2.1 ≤ U ∧ T ≤ p.2.2)

private lemma mem_cone {a B U n T x y z : ℕ} :
    (x,y,z) ∈ cone a B U n T ↔ a ≤ x ∧ x < y ∧ y < z ∧ z ≤ n ∧ B ≤ y ∧ y ≤ U ∧ T ≤ z := by
  simp [cone, mem_triples, and_assoc]

private lemma card_cone (a B U n T : ℕ) (ha : 1 ≤ a) (hab : a ≤ B) (hbt : B ≤ T)
    (hbu : B ≤ U+1) (ht : T ≤ U+1) (hu : U ≤ n) :
    (cone a B U n T).card + (T-a).choose 3 + (n+1-T)*(B-a).choose 2 =
      (U+1-a).choose 3 + (n-U)*(U+1-a).choose 2 := by
  let Q := (triples a n).filter (fun p => p.2.1 ≤ U ∧ T ≤ p.2.2)
  let R := extendLast (pairs a (B-1)) (Icc T n)
  have he : Q = cone a B U n T ∪ R := by
    ext ⟨x,y,z⟩
    simp only [Q, R, mem_filter, mem_triples, mem_union, mem_cone, mem_extendLast,
      mem_pairs, mem_Icc]
    omega
  have hd : Disjoint (cone a B U n T) R := by
    rw [disjoint_left]
    rintro ⟨x,y,z⟩ h₁ h₂
    simp only [R, mem_cone, mem_extendLast, mem_pairs, mem_Icc] at h₁ h₂
    omega
  have hR : R.card = (n+1-T)*(B-a).choose 2 := by
    simp [R, card_extendLast, card_pairs, Nat.card_Icc, Nat.mul_comm,
      show B-1+1-a = B-a by omega]
  have h := card_triple_cut a U n T ha (hab.trans hbt) ht hu
  change Q.card + _ = _ at h
  rw [he, card_union_of_disjoint hd, hR] at h
  omega

-- Algebra for the missing-triple count of Frankl, Rödl and Ruciński (2012).
private def twiceChooseTwo (x : ℤ) : ℤ := x * (x - 1)
private def sixChooseThree (x : ℤ) : ℤ := x * (x - 1) * (x - 2)

private def needed (k : ℤ) : ℤ := 17*k^3 - 24*k^2 - 5*k + 12

private def single (k t j : ℤ) : ℤ :=
  sixChooseThree (3*k-1-j) - sixChooseThree (3*k-t+1-j) +
    3*(k+2)*twiceChooseTwo (3*k-1-j) - 3*(k+t)*twiceChooseTwo (2*k+1-2*j)

private def additional (k t i j : ℤ) : ℤ :=
  3*(j-i)*(twiceChooseTwo (k+i-2) - twiceChooseTwo (k-t+i) +
    2*(k+2)*(k+i-2))

private def endpointBound (k t j : ℤ) : ℤ := single k t j + additional k t (j-k+t) j

private lemma lower_of_chord {a b x m pa pb px : ℤ} (ha : a ≤ x) (hb : x ≤ b)
    (hpa : m ≤ pa) (hpb : m ≤ pb)
    (hchord : 0 ≤ (b-a)*px - (b-x)*pa - (x-a)*pb)
    (heq : a = b → px = pa) : m ≤ px := by
  by_cases hab : a = b
  · simpa [heq hab] using hpa
  by_contra! h
  have hn := mul_neg_of_pos_of_neg (show 0 < b-a by omega) (sub_neg.mpr h)
  have hl := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hpa)
  have hr := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hpb)
  nlinarith only [hn, hl, hr, hchord]

private lemma endpoint_chord (k t a b x : ℤ) :
    (b-a)*endpointBound k t x - (b-x)*endpointBound k t a -
      (x-a)*endpointBound k t b =
    9*(k+t)*(b-a)*(b-x)*(x-a) := by
  unfold endpointBound single additional sixChooseThree twiceChooseTwo
  ring

private lemma endpoint_right_chord (k a b x : ℤ) :
    (b-a)*endpointBound k x k - (b-x)*endpointBound k a k -
      (x-a)*endpointBound k b k =
    (2*(a+b+x) + 15*k - 3)*(b-a)*(b-x)*(x-a) := by
  unfold endpointBound single additional sixChooseThree twiceChooseTwo
  ring

private lemma endpoint_left_chord (k a b x : ℤ) :
    (b-a)*endpointBound k x (k-x+1) - (b-x)*endpointBound k a (k-a+1) -
      (x-a)*endpointBound k b (k-b+1) =
    (8*(a+b+x) + 12*(k-1))*(b-a)*(b-x)*(x-a) := by
  unfold endpointBound single additional sixChooseThree twiceChooseTwo
  ring

private lemma endpoint_bound (k t j : ℤ) (hk : 2 ≤ k) (ht : 2 ≤ t) (htk : t ≤ k)
    (hj : k-t+1 ≤ j) (hjk : j ≤ k) : needed k ≤ endpointBound k t j := by
  have hr : needed k ≤ endpointBound k t k := by
    refine lower_of_chord (pa := endpointBound k 2 k) (pb := endpointBound k k k) ht htk ?_ ?_ ?_ ?_
    · have h : 0 ≤ k - 2 := by omega
      have e : endpointBound k 2 k - needed k =
          (k-2)^3 + 36*(k-2)^2 + 83*(k-2) + 30 := by
        unfold endpointBound single additional sixChooseThree twiceChooseTwo needed
        ring
      rw [← sub_nonneg, e]
      positivity
    · have h : 0 ≤ k - 2 := by omega
      have e : endpointBound k k k - needed k =
          2*(k-2)^3 + 18*(k-2)^2 + 46*(k-2) + 30 := by
        unfold endpointBound single additional sixChooseThree twiceChooseTwo needed
        ring
      rw [← sub_nonneg, e]
      positivity
    · rw [endpoint_right_chord]
      have h : 0 ≤ 2*(2+k+t) + 15*k - 3 := by omega
      have h₁ : 0 ≤ k - 2 := by omega
      have h₂ : 0 ≤ k - t := by omega
      have h₃ : 0 ≤ t - 2 := by omega
      positivity
    · intro h
      have he : t = 2 := by omega
      rw [he]
  have hl : needed k ≤ endpointBound k t (k-t+1) := by
    refine lower_of_chord (pa := endpointBound k 2 (k-2+1)) (pb := endpointBound k k (k-k+1)) ht htk ?_ ?_ ?_ ?_
    · have h : 0 ≤ k - 2 := by omega
      have e : endpointBound k 2 (k-2+1) - needed k =
          (k-2)^3 + 42*(k-2)^2 + 107*(k-2) + 30 := by
        unfold endpointBound single additional sixChooseThree twiceChooseTwo needed
        ring
      rw [← sub_nonneg, e]
      positivity
    · have h : 0 ≤ k - 2 := by omega
      have e : endpointBound k k (k-k+1) - needed k =
          5*(k-2)^3 + 30*(k-2)^2 + 55*(k-2) + 30 := by
        unfold endpointBound single additional sixChooseThree twiceChooseTwo needed
        ring
      rw [← sub_nonneg, e]
      positivity
    · rw [endpoint_left_chord]
      have h : 0 ≤ 8*(2+k+t) + 12*(k-1) := by omega
      have h₁ : 0 ≤ k - 2 := by omega
      have h₂ : 0 ≤ k - t := by omega
      have h₃ : 0 ≤ t - 2 := by omega
      positivity
    · intro h
      have he : t = 2 := by omega
      rw [he]
  refine lower_of_chord hj hjk hl hr ?_ ?_
  · rw [endpoint_chord]
    have h₁ : 0 ≤ k - (k-t+1) := by omega
    have h₂ : 0 ≤ k - j := by omega
    have h₃ : 0 ≤ j - (k-t+1) := by omega
    positivity
  · intro h
    have he : j = k-t+1 := by omega
    rw [he]

private lemma two_cones (k t i j : ℤ) (hk : 2 ≤ k) (ht : 2 ≤ t) (htk : t ≤ k)
    (hi : 1 ≤ i) (hj : k-t+1 ≤ j) (hjk : j ≤ k) (hij : k-t ≤ j-i) :
    needed k ≤ single k t j + additional k t i j := by
  have he : additional k t i j - additional k t (j-k+t) j =
      3*(j-k+t-i)*(2*i*(k+t) + (t-2)*(2*k+t+1)) := by
    unfold additional twiceChooseTwo
    ring
  have h₁ : 0 ≤ j-k+t-i := by omega
  have h₂ : 0 ≤ t-2 := by omega
  have h₃ : 0 ≤ 2*i*(k+t) + (t-2)*(2*k+t+1) := by positivity
  have hh : 0 ≤ additional k t i j - additional k t (j-k+t) j := by rw [he]; positivity
  have h := endpoint_bound k t j hk ht htk hj hjk
  unfold endpointBound at h
  omega

private lemma t_one (k : ℤ) (hk : 2 ≤ k) :
    needed k ≤ 6*(k+1)*(k-1)*(3*k-2) := by
  have he : 6*(k+1)*(k-1)*(3*k-2) - needed k = k*(k-1)*(k+13) := by
    unfold needed
    ring
  rw [← sub_nonneg, he]
  have : 0 ≤ k-1 := by omega
  positivity

private lemma two_choose (n : ℕ) : 2 * (n.choose 2 : ℤ) = twiceChooseTwo (n : ℤ) := by
  by_cases hn : 1 ≤ n
  · have h := Nat.descFactorial_eq_factorial_mul_choose n 2
    norm_num [Nat.descFactorial_succ, Nat.descFactorial_zero] at h
    have hc : ((n-1 : ℕ) : ℤ) * (n : ℤ) = 2 * (n.choose 2 : ℤ) := by exact_mod_cast h
    rw [twiceChooseTwo, ← hc, Nat.cast_sub hn]
    ring
  · have : n = 0 := by omega
    subst n
    decide

private lemma six_choose (n : ℕ) : 6 * (n.choose 3 : ℤ) = sixChooseThree (n : ℤ) := by
  by_cases hn : 2 ≤ n
  · have h := Nat.descFactorial_eq_factorial_mul_choose n 3
    norm_num [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.mul_assoc] at h
    have hc : ((n-2 : ℕ) : ℤ) * (((n-1 : ℕ) : ℤ) * (n : ℤ)) = 6 * (n.choose 3 : ℤ) := by
      exact_mod_cast h
    rw [sixChooseThree, ← hc, Nat.cast_sub hn, Nat.cast_sub (show 1 ≤ n by omega)]
    ring
  · interval_cases n <;> decide

private def admissible (k : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (triples 1 (4*k)).filter (fun p => p.2.1 ≤ 3*k-2)

private def missing (k : ℕ) (F : Finset (Finset ℕ)) : Finset (ℕ × ℕ × ℕ) :=
  (admissible k).filter (fun p => triple p.1 p.2.1 p.2.2 ∉ F)

private lemma mem_missing {k : ℕ} {F : Finset (Finset ℕ)} {x y z : ℕ} :
    (x,y,z) ∈ missing k F ↔
      1 ≤ x ∧ x < y ∧ y < z ∧ z ≤ 4*k ∧ y ≤ 3*k-2 ∧ triple x y z ∉ F := by
  simp [missing, admissible, mem_triples, and_assoc]

private lemma count_boundary_missing (F : Finset (Finset ℕ)) (k : ℕ) (hk : 2 ≤ k)
    (hs : Shifted 1 F) (hm : ¬ F.HasHypergraphMatching k) :
    needed (k : ℤ) ≤ 6 * ((missing k F).card : ℤ) := by
  classical
  obtain ⟨t,ht,htk,hcard⟩ := hall_obstruction F k (by omega) hm
  let I := (Icc 1 k).filter (fun i => triple i (2*k+1-i) (3*k-t+1) ∉ F)
  have hc : k-t+1 ≤ I.card := hcard
  let U := 3*k-2
  let n := 4*k
  let T := 3*k-t+1
  let B (i : ℕ) := 2*k+1-i
  have huv : U + 2 = 3*k := by dsimp [U]; omega
  have hn : n-U = k+2 := by dsimp [n]; omega
  have htN : n+1-T = k+t := by dsimp [n,T]; omega
  have hno {i : ℕ} (hi : i ∈ I) : triple i (B i) T ∉ F := (mem_filter.mp hi).2
  have hir {i : ℕ} (hi : i ∈ I) : 1 ≤ i ∧ i ≤ k := mem_Icc.mp (mem_filter.mp hi).1
  have forbid {i x y z : ℕ} (hi : i ∈ I) (hix : i ≤ x) (hiy : B i ≤ y)
      (hiz : T ≤ z) (hxy : x < y) (hyz : y < z) : triple x y z ∉ F := by
    intro hz
    obtain ⟨hi₁,hi₂⟩ := hir hi
    have hab : i < B i := by dsimp [B]; omega
    have hbt : B i < T := by dsimp [B,T]; omega
    exact hno hi (triple_down hs hi₁ hab hbt hxy hyz hix hiy hiz hz)
  by_cases htt : t = 1
  · have hI : I = Icc 1 k := eq_of_subset_of_card_le (filter_subset _ _) (by
      rw [Nat.card_Icc, Nat.add_sub_cancel]
      omega)
    have h1 : 1 ∈ I := by rw [hI]; exact mem_Icc.mpr ⟨le_rfl,by omega⟩
    have hkI : k ∈ I := by rw [hI]; exact mem_Icc.mpr ⟨by omega,le_rfl⟩
    have hT : T = 3*k := by dsimp [T]; omega
    let A := extendLast (pairs k U) (Icc T n)
    let C := extendLast (Ico 1 k ×ˢ Icc (2*k) U) (Icc T n)
    have hA : A ⊆ missing k F := by
      rintro ⟨x,y,z⟩ h
      have hm : (k ≤ x ∧ x < y ∧ y ≤ U) ∧ (T ≤ z ∧ z ≤ n) := by
        simpa only [A,mem_extendLast,mem_pairs,mem_Icc] using h
      obtain ⟨⟨hx,hxy,hy⟩,hz,hzn⟩ := hm
      exact mem_missing.mpr ⟨by omega,hxy,by omega,hzn,hy,
        forbid hkI hx (by dsimp [B]; omega) hz hxy (by omega)⟩
    have hC : C ⊆ missing k F := by
      rintro ⟨x,y,z⟩ h
      have hm : ((1 ≤ x ∧ x < k) ∧ (2*k ≤ y ∧ y ≤ U)) ∧ (T ≤ z ∧ z ≤ n) := by
        simpa only [C,mem_extendLast,mem_product,mem_Ico,mem_Icc] using h
      obtain ⟨⟨⟨hx,hxk⟩,hyk,hy⟩,hz,hzn⟩ := hm
      exact mem_missing.mpr ⟨hx,by omega,by omega,hzn,hy,
        forbid h1 hx (by dsimp [B]; omega) hz (by omega) (by omega)⟩
    have hd : Disjoint A C := by
      rw [disjoint_left]
      rintro ⟨x,y,z⟩ h₁ h₂
      simp only [A,C,mem_extendLast,mem_product,mem_pairs,mem_Ico] at h₁ h₂
      omega
    have hAcard : A.card = (2*k-1).choose 2 * (k+1) := by
      rw [card_extendLast,card_pairs,Nat.card_Icc,htN,htt,
        show U+1-k = 2*k-1 by omega]
    have hCcard : C.card = (k-1)*(k-1)*(k+1) := by
      rw [card_extendLast,card_product,Nat.card_Ico,Nat.card_Icc,Nat.card_Icc,htN,htt,
        show U+1-2*k = k-1 by omega]
    have hcross := card_le_card (union_subset hA hC)
    rw [card_union_of_disjoint hd,hAcard,hCcard] at hcross
    have hcount : (2*k-1).choose 2 = (2*k-1)*(k-1) := by
      have h := two_choose (2*k-1)
      have hk₂ : 1 ≤ 2*k := by omega
      push_cast [Nat.cast_sub hk₂] at h
      rw [twiceChooseTwo] at h
      apply Int.ofNat_inj.mp
      push_cast [Nat.cast_sub hk₂, Nat.cast_sub (show 1 ≤ k by omega)]
      nlinarith only [h]
    rw [hcount, show (2*k-1)*(k-1)*(k+1)+(k-1)*(k-1)*(k+1) =
        (k+1)*(k-1)*(3*k-2) by
      zify [show 1 ≤ 2*k by omega, show 1 ≤ k by omega, show 2 ≤ 3*k by omega]
      ring] at hcross
    have hcast : 6*((k+1)*(k-1)*(3*k-2) : ℤ) ≤ 6*((missing k F).card : ℤ) := by
      have hh : (( (k+1)*(k-1)*(3*k-2) : ℕ) : ℤ) ≤ ((missing k F).card : ℤ) := by
        exact_mod_cast hcross
      push_cast [Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_sub (show 2 ≤ 3*k by omega)] at hh
      exact mul_le_mul_of_nonneg_left hh (by norm_num)
    exact (t_one k (by exact_mod_cast hk)).trans (by simpa only [mul_assoc] using hcast)
  · have ht₂ : 2 ≤ t := by omega
    have hIn : I.Nonempty := card_pos.mp (by omega)
    let i := I.min' hIn
    let j := I.max' hIn
    have hi := min'_mem I hIn
    have hj := max'_mem I hIn
    obtain ⟨hi₁,hi₂⟩ := hir hi
    obtain ⟨hj₁,hj₂⟩ := hir hj
    have hspan : k-t+1 ≤ j+1-i := by
      have hsub : I ⊆ Icc i j := fun x hx =>
        mem_Icc.mpr ⟨min'_le I x hx, le_max' I x hx⟩
      exact hc.trans (Nat.card_Icc i j ▸ card_le_card hsub)
    have hij : i ≤ j := min'_le I j hj
    have hjL : k-t+1 ≤ j := by omega
    have hB (l : ℕ) (hl1 : 1 ≤ l) (hl2 : l ≤ k) :
        l ≤ B l ∧ B l ≤ T ∧ B l ≤ U+1 := by dsimp [B,T]; omega
    have hTU : T ≤ U+1 := by dsimp [T]; omega
    let A := cone j (B j) U n T
    let P := (pairs (B i) n).filter (fun p => p.1 ≤ U ∧ T ≤ p.2)
    let C := Ico i j ×ˢ P
    have hA : A ⊆ missing k F := by
      rintro ⟨x,y,z⟩ h
      obtain ⟨hx,hxy,hyz,hzn,hy,hyU,hz⟩ := mem_cone.mp h
      exact mem_missing.mpr ⟨by omega,hxy,hyz,hzn,hyU,forbid hj hx hy hz hxy hyz⟩
    have hC : C ⊆ missing k F := by
      rintro ⟨x,y,z⟩ h
      obtain ⟨hx,hyz⟩ := mem_product.mp h
      obtain ⟨hx₁,hx₂⟩ := mem_Ico.mp hx
      obtain ⟨hp,hy₄,hz⟩ := mem_filter.mp hyz
      obtain ⟨hy₁,hy₂,hy₃⟩ := mem_pairs.mp hp
      have hxy : x < y := by dsimp [B] at hy₁; omega
      exact mem_missing.mpr ⟨by omega,hxy,hy₂,hy₃,hy₄,forbid hi hx₁ hy₁ hz hxy hy₂⟩
    have hd : Disjoint A C := by
      rw [disjoint_left]
      rintro ⟨x,y,z⟩ h₁ h₂
      exact (not_lt_of_ge (mem_cone.mp h₁).1) (mem_Ico.mp (mem_product.mp h₂).1).2
    have hAc := card_cone j (B j) U n T hj₁ (hB j hj₁ hj₂).1 (hB j hj₁ hj₂).2.1
      (hB j hj₁ hj₂).2.2 hTU (by omega)
    have hPc := card_pair_cut (B i) U n T (hi₁.trans (hB i hi₁ hi₂).1) (hB i hi₁ hi₂).2.1 hTU (by omega)
    have ha₁ : U+1-j = 3*k-1-j := by omega
    have ha₂ : T-j = 3*k-t+1-j := rfl
    have ha₃ : B j-j = 2*k+1-2*j := by dsimp [B]; omega
    rw [ha₁,ha₂,ha₃,hn,htN] at hAc
    have hp₁ : U+1-B i = k+i-2 := by dsimp [B]; omega
    have hp₂ : T-B i = k-t+i := by dsimp [T,B]; omega
    rw [hp₁,hp₂,hn] at hPc
    have hAsix : 6*(A.card : ℤ) = single k t j := by
      have hX : (A.card : ℤ) + ((3*k-t+1-j).choose 3 : ℤ) +
          ((k:ℤ)+t)*((2*k+1-2*j).choose 2 : ℤ) =
          ((3*k-1-j).choose 3 : ℤ) + ((k:ℤ)+2)*((3*k-1-j).choose 2 : ℤ) := by
        exact_mod_cast hAc
      calc
        6*(A.card : ℤ) =
            6*((3*k-1-j).choose 3 : ℤ) - 6*((3*k-t+1-j).choose 3 : ℤ) +
              3*((k:ℤ)+2)*(2*((3*k-1-j).choose 2 : ℤ)) -
              3*((k:ℤ)+t)*(2*((2*k+1-2*j).choose 2 : ℤ)) := by linear_combination 6*hX
        _ = _ := by
          rw [six_choose,six_choose,two_choose,two_choose,single]
          push_cast [Nat.cast_sub (show j ≤ 3*k-1 by omega),
            Nat.cast_sub (show 1 ≤ 3*k by omega),
            Nat.cast_sub (show j ≤ 3*k-t+1 by omega),
            Nat.cast_sub (show t ≤ 3*k by omega),
            Nat.cast_sub (show 2*j ≤ 2*k+1 by omega)]
          rfl
    have hPtwo : 2*(P.card : ℤ) =
        twiceChooseTwo ((k:ℤ)+i-2) - twiceChooseTwo ((k:ℤ)-t+i) +
          2*((k:ℤ)+2)*((k:ℤ)+i-2) := by
      have hX : (P.card : ℤ) + ((k-t+i).choose 2 : ℤ) =
          ((k+i-2).choose 2 : ℤ) + ((k:ℤ)+2)*((k+i-2 : ℕ) : ℤ) := by
        exact_mod_cast hPc
      calc
        2*(P.card : ℤ) = 2*((k+i-2).choose 2 : ℤ) - 2*((k-t+i).choose 2 : ℤ)
            + 2*((k:ℤ)+2)*((k+i-2 : ℕ) : ℤ) := by linear_combination 2*hX
        _ = _ := by
          rw [two_choose,two_choose]
          push_cast [Nat.cast_sub (show 2 ≤ k+i by omega),Nat.cast_sub htk]
          rfl
    have hCsix : 6*(C.card : ℤ) = additional k t i j := by
      rw [card_product,Nat.card_Ico]
      push_cast [Nat.cast_sub hij]
      unfold additional
      linear_combination (3*((j:ℤ)-i))*hPtwo
    have hcross := card_le_card (union_subset hA hC)
    rw [card_union_of_disjoint hd] at hcross
    have hh : (A.card : ℤ) + C.card ≤ (missing k F).card := by exact_mod_cast hcross
    have h := mul_le_mul_of_nonneg_left hh (show (0:ℤ) ≤ 6 by norm_num)
    rw [mul_add,hAsix,hCsix] at h
    refine (two_cones k t i j (by exact_mod_cast hk) (by exact_mod_cast ht₂)
      (by exact_mod_cast htk) (by exact_mod_cast hi₁) ?_ (by exact_mod_cast hj₂) ?_).trans h
    · have hcast : ((k-t+1 : ℕ) : ℤ) ≤ j := by exact_mod_cast hjL
      push_cast [Nat.cast_sub htk] at hcast
      exact hcast
    · have h' : k-t ≤ j-i := by omega
      have hc : ((k-t : ℕ) : ℤ) ≤ ((j-i : ℕ) : ℤ) := by exact_mod_cast h'
      simpa only [Nat.cast_sub htk, Nat.cast_sub hij] using hc

private lemma missing_bound (F : Finset (Finset ℕ)) (k : ℕ) (hk : 2 ≤ k)
    (hF : F ⊆ (Icc 1 (4*k)).powersetCard 3) (hs : Shifted 1 F)
    (hm : ¬ F.HasHypergraphMatching k) (hno : triple 1 (3*k-1) (3*k) ∉ F) :
    F.card + (3*k+1).choose 3 ≤ (4*k).choose 3 := by
  classical
  let A := admissible k
  let S := A.filter (fun p => triple p.1 p.2.1 p.2.2 ∈ F)
  have hS : S.card = F.card := by
    apply card_bij (fun p _ => triple p.1 p.2.1 p.2.2)
    · intro p hp
      exact (mem_filter.mp hp).2
    · rintro ⟨a,b,c⟩ h ⟨x,y,z⟩ ht he
      have ⟨_,h₁,h₂,_⟩ := mem_triples.mp (mem_filter.mp (mem_filter.mp h).1).1
      have ⟨_,h₃,h₄,_⟩ := mem_triples.mp (mem_filter.mp (mem_filter.mp ht).1).1
      obtain ⟨rfl,rfl,rfl⟩ := triple_inj h₁ h₂ h₃ h₄ he
      rfl
    · intro e he
      obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp (hF he)
      obtain ⟨x,y,z,h₁,h₂,rfl⟩ := sorted_triple hcard
      have hx := mem_Icc.mp (hsub (show x ∈ triple x y z by simp [triple]))
      have hz := mem_Icc.mp (hsub (show z ∈ triple x y z by simp [triple]))
      have hy : y ≤ 3*k-2 := by
        by_contra! h
        exact hno (triple_down hs le_rfl (by omega) (by omega) h₁ h₂
          hx.1 (by omega) (by omega) he)
      exact ⟨(x,y,z),mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_triples.mpr ⟨hx.1,h₁,h₂,hz.2⟩,hy⟩,he⟩,rfl⟩
  have hpartition := card_filter_add_card_filter_not (s := A)
    (p := fun p => triple p.1 p.2.1 p.2.2 ∈ F)
  change S.card + (missing k F).card = A.card at hpartition
  rw [hS] at hpartition
  have hA : A.card = (3*k-2).choose 3 + (k+2)*(3*k-2).choose 2 := by
    have h := card_triple_cut 1 (3*k-2) (4*k) 1 le_rfl le_rfl (by omega) (by omega)
    have he : (triples 1 (4*k)).filter (fun p => p.2.1 ≤ 3*k-2 ∧ 1 ≤ p.2.2) = A := by
      ext ⟨x,y,z⟩
      simp only [A, admissible, mem_filter, mem_triples]
      omega
    rw [he,show 3*k-2+1-1 = 3*k-2 by omega,show 4*k-(3*k-2) = k+2 by omega] at h
    simpa using h
  have hM := count_boundary_missing F k hk hs hm
  have hpoly :
      6*((3*k-2).choose 3 : ℤ) + 6*((k:ℤ)+2)*((3*k-2).choose 2 : ℤ) +
        6*((3*k+1).choose 3 : ℤ) = 6*((4*k).choose 3 : ℤ) + needed k := by
    calc
      _ = sixChooseThree (3*(k:ℤ)-2) + 3*((k:ℤ)+2)*twiceChooseTwo (3*(k:ℤ)-2) +
          sixChooseThree (3*(k:ℤ)+1) := by
        have h₁ := six_choose (3*k-2)
        have h₂ := two_choose (3*k-2)
        have h₃ := six_choose (3*k+1)
        push_cast [Nat.cast_sub (show 2 ≤ 3*k by omega)] at h₁ h₂ h₃
        linear_combination h₁ + 3*((k:ℤ)+2)*h₂ + h₃
      _ = _ := by
        have h := six_choose (4*k)
        push_cast at h
        rw [h]
        unfold sixChooseThree twiceChooseTwo needed
        ring
  have hAc : (A.card : ℤ) = ((3*k-2).choose 3 : ℤ) +
      ((k:ℤ)+2)*((3*k-2).choose 2 : ℤ) := by exact_mod_cast hA
  have hP : (F.card : ℤ) + (missing k F).card = A.card := by exact_mod_cast hpartition
  have hGoal : (F.card : ℤ) + ((3*k+1).choose 3 : ℤ) ≤ ((4*k).choose 3 : ℤ) := by
    linarith only [hM,hpoly,hAc,hP]
  exact_mod_cast hGoal

private lemma family_le_f {X : Finset ℕ} {F : Finset (Finset ℕ)} {r k : ℕ}
    (hF : F ⊆ X.powersetCard r) (hm : ¬ F.HasHypergraphMatching k) :
    F.card ≤ Erdos1020.f X.card r k := by
  classical
  let v : Fin X.card ↪ ℕ := (X.orderEmbOfFin rfl).toEmbedding
  let e : Finset (Fin X.card) ↪ Finset ℕ := (Finset.mapEmbedding v).toEmbedding
  let V := (univ : Finset (Fin X.card)).powersetCard r
  let G := V.filter (fun A => e A ∈ F)
  have heq : F = G.map e := by
    ext A
    constructor
    · intro hA
      obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp (hF hA)
      let A' := A.preimage v v.injective.injOn
      have hmap : e A' = A := by
        ext x
        change x ∈ A'.map v ↔ x ∈ A
        constructor
        · intro hx
          obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
          exact mem_preimage.mp hy
        · intro hx
          obtain ⟨y,hy⟩ : x ∈ Set.range (X.orderEmbOfFin rfl) := by
            rw [range_orderEmbOfFin]
            exact hsub hx
          exact mem_map.mpr ⟨y,mem_preimage.mpr (hy ▸ hx),hy⟩
      have hc : A'.card = r := by
        rw [← hcard, ← hmap]
        exact (card_map v).symm
      exact mem_map.mpr ⟨A',mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨subset_univ _,hc⟩, hmap ▸ hA⟩,hmap⟩
    · intro hA
      obtain ⟨A',hA',rfl⟩ := mem_map.mp hA
      exact (mem_filter.mp hA').2
  have hnG : ¬ G.HasHypergraphMatching k := by
    rintro ⟨M,hM,hMc,hMd⟩
    apply hm
    rw [heq]
    refine ⟨M.map e, map_subset_map.mpr hM, by simpa using hMc, ?_⟩
    intro a ha b hb hab
    obtain ⟨a',ha',rfl⟩ := mem_map.mp (mem_coe.mp ha)
    obtain ⟨b',hb',rfl⟩ := mem_map.mp (mem_coe.mp hb)
    exact (disjoint_map v).2 (hMd ha' hb' (fun h => hab (congrArg e h)))
  rw [heq, card_map]
  unfold Erdos1020.f Hypergraph.extremalNumber
  apply le_sup (f := card) (b := G)
  rw [@mem_filter _ (fun H : Finset (Finset (Fin X.card)) => ¬ H.HasHypergraphMatching k)
    (fun H => Classical.propDecidable (¬ H.HasHypergraphMatching k))]
  exact ⟨mem_powerset.mpr (filter_subset _ _),hnG⟩

private lemma compress_matching (F : Finset (Finset ℕ)) (hs : Shifted 1 F)
    (M : Finset (Finset ℕ)) (hM : M ⊆ F) (hsize : ∀ e ∈ M, e.card = 3)
    (hMd : (M : Set (Finset ℕ)).Pairwise Disjoint)
    (hlow : ∀ e ∈ M, ∀ x ∈ e, 2 ≤ x) :
    ∃ C ⊆ F.filter (fun e => e ⊆ Icc 2 (3*M.card+1)),
      C.card = M.card ∧ (C : Set (Finset ℕ)).Pairwise Disjoint := by
  classical
  let U := M.biUnion id
  have hU : U.card = 3*M.card := by
    rw [card_biUnion (show (M : Set (Finset ℕ)).PairwiseDisjoint id from hMd)]
    change ∑ e ∈ M, e.card = 3*M.card
    rw [sum_congr rfl (fun e he => hsize e he)]
    simp [Nat.mul_comm]
  let o := U.orderIsoOfFin hU
  let pack (x : ℕ) : ℕ := if h : x ∈ U then (o.symm ⟨x,h⟩).val+2 else 0
  have hUb : ∀ x ∈ U, 2 ≤ x := by
    intro x hx
    obtain ⟨e,he,hxe⟩ := mem_biUnion.mp hx
    exact hlow e he x hxe
  have hpack (x : ℕ) (hx : x ∈ U) :
      2 ≤ pack x ∧ pack x ≤ 3*M.card+1 ∧ pack x ≤ x := by
    let j := o.symm ⟨x,hx⟩
    have hj : j.val < 3*M.card := j.isLt
    have heq : pack x = j.val+2 := by simp [pack,hx,j]
    rw [heq]
    refine ⟨by omega,by omega,?_⟩
    have hsub : (Iic j).map (U.orderEmbOfFin hU).toEmbedding ⊆ Icc 2 x := by
      intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hy
      apply mem_Icc.mpr
      refine ⟨hUb _ (orderEmbOfFin_mem U hU i),?_⟩
      change ((o i : U) : ℕ) ≤ x
      have hl := o.monotone (mem_Iic.mp hi)
      have hr : o j = ⟨x,hx⟩ := o.apply_symm_apply _
      rw [hr] at hl
      exact hl
    have hc := card_le_card hsub
    rw [card_map, Fin.card_Iic, Nat.card_Icc] at hc
    have := hUb x hx
    omega
  have hmono : StrictMonoOn pack (U : Set ℕ) := by
    intro x hx y hy hxy
    have hl := o.symm.strictMono (show (⟨x,hx⟩ : U) < ⟨y,hy⟩ from hxy)
    change (o.symm ⟨x,hx⟩).val < (o.symm ⟨y,hy⟩).val at hl
    simpa [pack,mem_coe.mp hx,mem_coe.mp hy] using hl
  have hEU {e : Finset ℕ} (he : e ∈ M) : e ⊆ U :=
    fun _ hx => mem_biUnion.mpr ⟨e,he,hx⟩
  let C := F.filter (fun e => e ⊆ Icc 2 (3*M.card+1))
  have hsub (e : Finset ℕ) (he : e ∈ M) : e.image pack ∈ C := by
    apply mem_filter.mpr
    constructor
    · obtain ⟨a,b,c,hab,hbc,rfl⟩ := sorted_triple (hsize e he)
      have ha := hEU he (show a ∈ triple a b c by simp [triple])
      have hb := hEU he (show b ∈ triple a b c by simp [triple])
      have hc := hEU he (show c ∈ triple a b c by simp [triple])
      simpa only [triple, image_insert, image_singleton] using
        triple_down hs (by have := (hpack a ha).1; omega) (hmono ha hb hab) (hmono hb hc hbc)
          hab hbc (hpack a ha).2.2 (hpack b hb).2.2 (hpack c hc).2.2 (hM he)
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact mem_Icc.mpr ⟨(hpack y (hEU he hy)).1,(hpack y (hEU he hy)).2.1⟩
  apply matching_of_indexed M (fun e => e.image pack) C hsub
  · intro e he
    exact (card_pos.mp (by rw [hsize e he]; decide)).image _
  · intro e he g hg hne
    change Disjoint (e.image pack) (g.image pack)
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,hev⟩ := mem_image.mp hy
    have : v = u := hmono.injOn (hEU hg hv) (hEU he hu) hev
    exact disjoint_left.mp (hMd he hg hne) hu (this ▸ hv)

private lemma special_delete (F : Finset (Finset ℕ)) (k : ℕ) (hk : 2 ≤ k) (hs : Shifted 1 F)
    (hF : F ⊆ (Icc 1 (4*k)).powersetCard 3) (hm : ¬ F.HasHypergraphMatching k)
    (he : triple 1 (3*k-1) (3*k) ∈ F) :
    ¬ (F.filter (fun e => 1 ∉ e)).HasHypergraphMatching (k-1) := by
  classical
  rintro ⟨M,hM,hMc,hMd⟩
  have hM' : M ⊆ F := fun _ h => (mem_filter.mp (hM h)).1
  obtain ⟨C,hC,hCc,hCd⟩ := compress_matching F hs M hM'
    (fun e h => (mem_powersetCard.mp (hF (hM' h))).2) hMd (by
      intro e he' x hxe
      obtain ⟨heF,he1⟩ := mem_filter.mp (hM he')
      have hx := (mem_Icc.mp ((mem_powersetCard.mp (hF heF)).1 hxe)).1
      by_contra! h
      have : x = 1 := by omega
      exact he1 (this ▸ hxe))
  rw [hMc] at hC hCc
  let e := triple 1 (3*k-1) (3*k)
  have hdisj : ∀ A ∈ C, Disjoint A e := by
    intro A hA
    rw [disjoint_left]
    intro x hx hxe
    have hxb := mem_Icc.mp ((mem_filter.mp (hC hA)).2 hx)
    simp only [e, triple, mem_insert, mem_singleton] at hxe
    omega
  have hnot : e ∉ C := fun h => disjoint_left.mp (hdisj _ h)
    (show 1 ∈ e by simp [e,triple]) (show 1 ∈ e by simp [e,triple])
  apply hm
  refine ⟨insert e C, insert_subset_iff.mpr ⟨he, fun _ h => (mem_filter.mp (hC h)).1⟩,
    by rw [card_insert_of_notMem hnot, hCc]; omega, ?_⟩
  intro a ha b hb hab
  rcases mem_insert.mp (mem_coe.mp ha) with rfl | ha
  · exact (hdisj _ ((mem_insert.mp (mem_coe.mp hb)).resolve_left hab.symm)).symm
  · rcases mem_insert.mp (mem_coe.mp hb) with rfl | hb
    · exact hdisj _ ha
    · exact hCd ha hb hab

private lemma special_bound (F : Finset (Finset ℕ)) (k : ℕ) (hk : 2 ≤ k)
    (hF : F ⊆ (Icc 1 (4*k)).powersetCard 3) (hs : Shifted 1 F)
    (hm : ¬ F.HasHypergraphMatching k) (he : triple 1 (3*k-1) (3*k) ∈ F)
    (ih : Erdos1020.f (4*k-1) 3 (k-1) ≤ (4*k-1).choose 3 - (3*k+1).choose 3) :
    F.card + (3*k+1).choose 3 ≤ (4*k).choose 3 := by
  classical
  let D := F.filter (fun E => 1 ∉ E)
  let L := F.filter (fun E => 1 ∈ E)
  have hD : D ⊆ (Icc 2 (4*k)).powersetCard 3 := by
    intro E hE
    obtain ⟨hEF,hE1⟩ := mem_filter.mp hE
    obtain ⟨hEl,hEc⟩ := mem_powersetCard.mp (hF hEF)
    refine mem_powersetCard.mpr ⟨?_,hEc⟩
    intro x hx
    have hxb := mem_Icc.mp (hEl hx)
    exact mem_Icc.mpr ⟨by
      by_contra! h
      have heq : x = 1 := by omega
      exact hE1 (heq ▸ hx),hxb.2⟩
  have hDb := family_le_f hD (special_delete F k hk hs hF hm he)
  rw [Nat.card_Icc, show 4*k+1-2 = 4*k-1 by omega] at hDb
  have hLb : L.card ≤ ((Icc 2 (4*k)).powersetCard 2).card := by
    apply card_le_card_of_injOn (fun E => E.erase 1)
    · intro E hE
      obtain ⟨hEF,hE1⟩ := mem_filter.mp hE
      obtain ⟨hEl,hEc⟩ := mem_powersetCard.mp (hF hEF)
      refine mem_powersetCard.mpr ⟨?_, by rw [card_erase_of_mem hE1, hEc]⟩
      intro x hx
      have hxb := mem_Icc.mp (hEl (mem_of_mem_erase hx))
      have hx1 := (mem_erase.mp hx).1
      exact mem_Icc.mpr ⟨by omega,hxb.2⟩
    · intro E hE E' hE' h
      change E.erase 1 = E'.erase 1 at h
      rw [← insert_erase ((mem_filter.mp hE).2), ← insert_erase ((mem_filter.mp hE').2), h]
  rw [card_powersetCard, Nat.card_Icc, show 4*k+1-2 = 4*k-1 by omega] at hLb
  have htot := card_filter_add_card_filter_not (s := F) (p := fun E => 1 ∈ E)
  change L.card + D.card = F.card at htot
  have hmono : (3*k+1).choose 3 ≤ (4*k-1).choose 3 := Nat.choose_le_choose 3 (by omega)
  have hPascal : (4*k).choose 3 = (4*k-1).choose 2 + (4*k-1).choose 3 := by
    rw [← Nat.choose_succ_succ', show 4*k-1+1 = 4*k by omega]
  omega

private lemma star_all (k : ℕ) (hk : 1 ≤ k) :
    ∀ n : ℕ, 4*k ≤ n → Erdos1020.f n 3 k ≤ n.choose 3 - (n-k+1).choose 3 := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro n hn
    rw [show n-1+1 = n by omega, Nat.sub_self]
    apply f_le_of_shifted
    intro F _ hM _
    by_contra! h
    obtain ⟨e,he⟩ := card_pos.mp h
    exact hM ⟨{e}, singleton_subset_iff.mpr he, card_singleton _, by simp⟩
  | succ k hk ih =>
    intro n hn
    let s := k+1
    have hs : 2 ≤ s := by omega
    apply Upward.from_base s (by omega) (4*s) (by omega) ?_ n hn
    rw [show 4*s-s+1 = 3*s+1 by omega]
    apply f_le_of_shifted
    intro G hG hGM hGs
    have hbound : G.card + (3*s+1).choose 3 ≤ (4*s).choose 3 := by
      by_cases he : triple 1 (3*s-1) (3*s) ∈ G
      · apply special_bound G s hs hG hGs hGM he
        have h := ih (4*s-1) (by omega)
        simpa only [show s-1 = k by omega, show 4*s-1-k+1 = 3*s+1 by omega] using h
      · exact missing_bound G s hs hG hGs hGM he
    omega

end Erdos1020FRR

theorem OMA.solution : OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n k hk hn
  exact Erdos1020FRR.star_all k (by omega) n hn
