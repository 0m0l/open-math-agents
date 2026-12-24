import OMAReductions.R_Erdos1020_erdos_1020_R1
import Mathlib

-- Credit: @jaredsaintaubin
/-!
# An absolute matching-size cutoff from a uniform improvement at the switch

Write s = k-1. The first input is an explicit bound for each individual
rank. The second asks for an improvement of size δ/s at the two possible
switch points, relative to just two smaller matching parameters. The proof
below propagates a factor through all hosts and all ranks. Starting with
a crude constant and subtracting logarithmic increments then gives the
exact bound simultaneously in all ranks.

The third input covers the two switch points below the least certified
cutoff. Ranks remain unbounded there. We can also exclude the individual
range already covered by the first input. The fourth input is a
shared tail theorem used in the first two arguments. In particular the
proof of the absolute cutoff does not need the residual bound.

The shifting, permutation, packing and switch lemmas below are copied from
@aptimass, including the work of @Mapika, @rickmanelius, @dk8827 and @ivillar.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1020.erdos_1020.R2.lean
-/

namespace OMA.R_Erdos1020_erdos_1020_R1_H2_R3.Shifting

open Finset UV FinsetFamily

section General

variable {α : Type*} [DecidableEq α]

theorem swap_map_of_mem_notMem (i j : α) (B : Finset α) (hi : i ∈ B) (hj : j ∉ B) :
    B.map (Equiv.swap i j).toEmbedding = (B ∪ {j}) \ {i} := by
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  ext x
  simp only [mem_map_equiv, Equiv.symm_swap, mem_sdiff, mem_union, mem_singleton]
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · subst h1; simp [hj]
  · subst h2; simp [hi, Ne.symm hij]
  · simp [h1, h2]

theorem swap_map_of_notMem_mem (i j : α) (B : Finset α) (hi : i ∉ B) (hj : j ∈ B) :
    B.map (Equiv.swap i j).toEmbedding = (B ∪ {i}) \ {j} := by
  rw [Equiv.swap_comm]
  exact swap_map_of_mem_notMem j i B hj hi

theorem swap_map_of_notMem_notMem (i j : α) (B : Finset α) (hi : i ∉ B) (hj : j ∉ B) :
    B.map (Equiv.swap i j).toEmbedding = B := by
  ext x
  simp only [mem_map_equiv, Equiv.symm_swap]
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · subst h1; simp [hi, hj]
  · subst h2; simp [hi, hj]
  · rfl

theorem matching_image (M : Finset (Finset α)) (hMd : (M : Set (Finset α)).Pairwise Disjoint)
    (τ : Equiv.Perm α) :
    ((M.image (fun B => B.map τ.toEmbedding) : Finset (Finset α)) : Set (Finset α)).Pairwise
      Disjoint := by
  rw [coe_image]
  rintro x ⟨B, hB, rfl⟩ y ⟨C, hC, rfl⟩ hxy
  rw [disjoint_map]
  exact hMd hB hC (fun h => hxy (by rw [h]))

/-- The (i, j)-shift does not create a k-matching. -/
theorem nomatch_compression (i j : α) (_hij : i ≠ j) (F : Finset (Finset α)) (k : ℕ)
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
theorem weight_compress (i j : Fin n) (A : Finset (Fin n)) (hi : i ∉ A) (hj : j ∈ A) :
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

theorem weight_lt (i j : Fin n) (hij : i < j) (F : Finset (Finset (Fin n)))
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

theorem exists_shifted_aux (r k : ℕ) : ∀ w : ℕ, ∀ F : Finset (Finset (Fin n)),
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
theorem exists_shifted (r k : ℕ) (F : Finset (Finset (Fin n))) (hF : ∀ e ∈ F, e.card = r)
    (hM : ¬ F.HasHypergraphMatching k) :
    ∃ G : Finset (Finset (Fin n)), G.card = F.card ∧ (∀ e ∈ G, e.card = r) ∧
      ¬ G.HasHypergraphMatching k ∧ ∀ i j : Fin n, i < j → 𝓒 {i} {j} G = G :=
  exists_shifted_aux r k _ F rfl hF hM

/-- In a shifted family, replacing an element by a smaller absent one stays in the family. -/
theorem shifted_mem (G : Finset (Finset (Fin n)))
    (hG : ∀ i j : Fin n, i < j → 𝓒 {i} {j} G = G) (A : Finset (Fin n)) (hA : A ∈ G)
    (i j : Fin n) (hij : i < j) (hi : i ∉ A) (hj : j ∈ A) : (A ∪ {i}) \ {j} ∈ G := by
  have hA' : A ∈ 𝓒 {i} {j} G := by rw [hG i j hij]; exact hA
  have := sup_sdiff_mem_of_mem_compression hA' (singleton_subset_iff.mpr hj)
    (disjoint_singleton_left.mpr hi)
  simpa using this

end FinN

end OMA.R_Erdos1020_erdos_1020_R1_H2_R3.Shifting

namespace OMA.R_Erdos1020_erdos_1020_R1_H2_R3.Shifting

open Finset UV FinsetFamily

section Induct

variable {n : ℕ}

theorem card_lt (m : ℕ) (h : m ≤ n) :
    ((univ : Finset (Fin n)).filter (fun x : Fin n => (x : ℕ) < m)).card = m := by
  rw [Fin.card_filter_val_lt]
  omega

theorem card_Ico (a b : ℕ) (hab : a ≤ b) (h : b ≤ n) :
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

theorem choose2_step (a B : ℕ) (hB : B ≤ a) : ∀ d, a.choose 2 + d * B ≤ (a + d).choose 2
  | 0 => by simp
  | d + 1 => by
    have ih := choose2_step a B hB d
    have h3 : (a + d + 1).choose 2 = (a + d).choose 1 + (a + d).choose 2 :=
      Nat.choose_succ_succ' (a + d) 1
    rw [show a + (d + 1) = a + d + 1 by ring, h3, Nat.choose_one_right, add_mul, one_mul]
    omega

theorem choose2_odd (d : ℕ) : (2 * d + 1).choose 2 = d * (2 * d + 1) := by
  rw [Nat.choose_two_right, show 2 * d + 1 - 1 = 2 * d by omega]
  rw [show (2 * d + 1) * (2 * d) = 2 * (d * (2 * d + 1)) by ring]
  omega

/-- pairs within [m] meeting [t] -/
theorem count_meet (m t : ℕ) (htm : t ≤ m) (hmn : m ≤ n) :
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
theorem eg_shifted (m s : ℕ) (hm : 3 * s + 2 ≤ m) (hmn : m ≤ n) (L : Finset (Finset (Fin n)))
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

end OMA.R_Erdos1020_erdos_1020_R1_H2_R3.Shifting

namespace OMA.R_Erdos1020_erdos_1020_R1_H2_R3.Shifting

open Finset UV FinsetFamily

section Gen

variable {n : ℕ}

theorem map_preimage_eq (m : ℕ) (hmn : m ≤ n) (e : Finset (Fin n)) (he : ∀ x ∈ e, (x : ℕ) < m) :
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
theorem transport (m r k : ℕ) (hmn : m ≤ n) (G : Finset (Finset (Fin n)))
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
theorem link_nomatch (m k r : ℕ) (hm : (r + 1) * k ≤ m) (hmn : m < n) (G : Finset (Finset (Fin n)))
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

theorem trace_step (k r : ℕ) (hk : 1 ≤ k) (a m0 : ℕ) (ham : a ≤ m0) (hm0 : (r + 1) * k ≤ m0)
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

theorem f_le_forall (n r k B : ℕ)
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
theorem support_step (k r : ℕ) (hk : 1 ≤ k) (a m0 : ℕ) (ham : a ≤ m0) (hm0 : (r + 1) * k ≤ m0)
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
theorem support_two (k : ℕ) (hk : 1 ≤ k) :
    ∀ m, 2 * k + (k - 1) * (2 - 1) ≤ m → m ≤ n → ∀ L : Finset (Finset (Fin n)),
      (∀ e ∈ L, e.card = 2 ∧ ∀ x ∈ e, (x : ℕ) < m) →
      (∀ A ∈ L, ∀ i j : Fin n, i < j → i ∉ A → j ∈ A → (A ∪ {i}) \ {j} ∈ L) →
      ¬ L.HasHypergraphMatching k → L.card + (m - (k - 1)).choose 2 ≤ m.choose 2 := by
  intro m hm hmn L hL hLsh hLM
  exact eg_shifted m (k - 1) (by omega) hmn L hL hLsh (by rwa [show k - 1 + 1 = k by omega])

theorem f_of_support (r k : ℕ) (n : ℕ)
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
theorem from_base (k : ℕ) (hk : 1 ≤ k) (m0 : ℕ) (hm0 : 3 * k ≤ m0)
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

end OMA.R_Erdos1020_erdos_1020_R1_H2_R3.Shifting

namespace OMA.R_Erdos1020_erdos_1020_R1_H2_R3

open Finset Erdos1020

theorem le_f {n r k : ℕ} (H : Finset (Finset (Fin n)))
    (hH : H ⊆ (univ : Finset (Fin n)).powersetCard r)
    (hM : ¬ H.HasHypergraphMatching k) : H.card ≤ f n r k := by
  unfold f Hypergraph.extremalNumber
  apply Finset.le_sup (f := Finset.card)
  rw [@Finset.mem_filter _ (fun X : Finset (Finset (Fin n)) => ¬ X.HasHypergraphMatching k)
    (fun X => Classical.propDecidable (¬ X.HasHypergraphMatching k))]
  exact ⟨mem_powerset.mpr hH, hM⟩

lemma case_two (r n : ℕ) (hr : 3 ≤ r) (hn : r * 2 ≤ n) :
    Erdos1020.f n r 2 ≤ max ((r * 2 - 1).choose r) (n.choose r - (n - 2 + 1).choose r) := by
  classical
  have key : Erdos1020.f n r 2 ≤ (n - 1).choose (r - 1) := by
    unfold Erdos1020.f Hypergraph.extremalNumber
    apply Finset.sup_le
    intro H hH
    simp only [Finset.mem_filter, Finset.mem_powerset] at hH
    obtain ⟨hsub, hnot⟩ := hH
    have hsized : (H : Set (Finset (Fin n))).Sized r := by
      intro e he
      have h := hsub (Finset.mem_coe.mp he)
      rw [Finset.mem_powersetCard] at h
      exact h.2
    have hint : (H : Set (Finset (Fin n))).Intersecting := by
      intro a ha b hb hdisj
      by_cases hab : a = b
      · subst hab
        have hcard := hsized ha
        rw [Finset.disjoint_self_iff_empty] at hdisj
        rw [hdisj, Finset.card_empty] at hcard
        omega
      · apply hnot
        refine ⟨{a, b}, ?_, Finset.card_pair hab, ?_⟩
        · intro x hx
          rw [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_coe.mp ha
          · exact Finset.mem_coe.mp hb
        · intro x hx y hy hxy
          rw [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact absurd rfl hxy
          · exact hdisj
          · exact hdisj.symm
          · exact absurd rfl hxy
    exact Finset.erdos_ko_rado hint hsized (by omega)
  have hn1 : n - 2 + 1 = n - 1 := by omega
  rw [hn1]
  have hpascal : n.choose r = (n - 1).choose (r - 1) + (n - 1).choose r := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    simp [Nat.choose_succ_succ]
  exact le_trans key (le_trans (by omega) (le_max_right _ _))

/- The permutation-counting and disjoint-block lemmas below are adapted from @Mapika. -/
/-- Two sets of the same size are carried one onto the other by a permutation. -/
lemma D_exists_perm {α : Type*} [Fintype α] [DecidableEq α] (A A' : Finset α)
    (h : A.card = A'.card) : ∃ σ : Equiv.Perm α, A.map σ.toEmbedding = A' := by
  classical
  let e : {x // x ∈ A} ≃ {x // x ∈ A'} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, h])
  refine ⟨e.extendSubtype, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    have h1 : e.extendSubtype y = e ⟨y, hy⟩ := e.extendSubtype_apply_of_mem y hy
    rw [Equiv.coe_toEmbedding, h1]
    exact (e ⟨y, hy⟩).2
  · rw [Finset.card_map, h]

/-- The count `(univ.filter (fun π : Equiv.Perm α => B.map π.toEmbedding = A)).card` does not depend on `A` among sets of a given size. -/
lemma D_cnt_eq {α : Type*} [Fintype α] [DecidableEq α] (B A A' : Finset α)
    (h : A.card = A'.card) : (univ.filter (fun π : Equiv.Perm α => B.map π.toEmbedding = A)).card = (univ.filter (fun π : Equiv.Perm α => B.map π.toEmbedding = A')).card := by
  obtain ⟨σ, rfl⟩ := D_exists_perm A A' h
  apply Finset.card_bij (fun π _ => π.trans σ)
  · intro π hπ
    simp only [mem_filter, mem_univ, true_and] at hπ ⊢
    rw [← hπ, Finset.map_map]
    rfl
  · intro π _ π' _ hh
    ext x
    have h2 := congrArg (fun τ : Equiv.Perm α => τ x) hh
    simpa using h2
  · intro τ hτ
    simp only [mem_filter, mem_univ, true_and] at hτ
    refine ⟨τ.trans σ.symm, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      apply Finset.map_injective σ.toEmbedding
      rw [← hτ, Finset.map_map]
      congr 1
      ext x
      simp
    · ext x
      simp

/-- Summing `(univ.filter (fun π : Equiv.Perm α => B.map π.toEmbedding = A)).card` over all `l`-sets `A` counts every permutation once. -/
lemma D_cnt_sum {α : Type*} [Fintype α] [DecidableEq α] (B : Finset α) (l : ℕ)
    (hB : B.card = l) :
    ∑ A ∈ (univ : Finset α).powersetCard l, (univ.filter (fun π : Equiv.Perm α => B.map π.toEmbedding = A)).card = (Fintype.card α).factorial := by
  have h1 := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Equiv.Perm α)))
    (t := (univ : Finset α).powersetCard l) (f := fun π : Equiv.Perm α => B.map π.toEmbedding)
    (by
      intro π _
      exact Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_map, hB]⟩))
  rw [Finset.card_univ, Fintype.card_perm] at h1
  rw [h1]

/-- `(univ.filter (fun π : Equiv.Perm α => B.map π.toEmbedding = A)).card` times the number of `l`-sets is the number of permutations. -/
lemma D_cnt_mul {α : Type*} [Fintype α] [DecidableEq α] (B A : Finset α) (l : ℕ)
    (hB : B.card = l) (hA : A.card = l) :
    (univ.filter (fun π : Equiv.Perm α => B.map π.toEmbedding = A)).card * (Fintype.card α).choose l = (Fintype.card α).factorial := by
  rw [← D_cnt_sum B l hB]
  have h1 : ∀ A' ∈ (univ : Finset α).powersetCard l, (univ.filter (fun π : Equiv.Perm α => B.map π.toEmbedding = A')).card = (univ.filter (fun π : Equiv.Perm α => B.map π.toEmbedding = A)).card := by
    intro A' hA'
    exact D_cnt_eq B A' A (by rw [(Finset.mem_powersetCard.mp hA').2, hA])
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    smul_eq_mul, Nat.mul_comm]

/-- The number of permutations carrying `B` into the family `F`. -/
lemma D_cnt_family {α : Type*} [Fintype α] [DecidableEq α] (B : Finset α)
    (F : Finset (Finset α)) (c : ℕ) (hc : ∀ A ∈ F, (univ.filter (fun π : Equiv.Perm α => B.map π.toEmbedding = A)).card = c) :
    (univ.filter (fun π : Equiv.Perm α => B.map π.toEmbedding ∈ F)).card = F.card * c := by
  have h1 := Finset.card_eq_sum_card_fiberwise
    (s := univ.filter (fun π : Equiv.Perm α => B.map π.toEmbedding ∈ F))
    (t := F) (f := fun π : Equiv.Perm α => B.map π.toEmbedding)
    (by
      intro π hπ
      exact (Finset.mem_filter.mp hπ).2)
  rw [h1]
  have h2 : ∀ A ∈ F, ((univ.filter (fun π : Equiv.Perm α => B.map π.toEmbedding ∈ F)).filter
      (fun π : Equiv.Perm α => B.map π.toEmbedding = A)).card = c := by
    intro A hA
    rw [← hc A hA]
    congr 1
    ext π
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨h ▸ hA, h⟩
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]

/-- Pairwise disjoint blocks of a given size. -/
lemma D_exists_blocks {α : Type*} [Fintype α] [DecidableEq α] (t l : ℕ)
    (h : t * l ≤ Fintype.card α) :
    ∃ B : ℕ → Finset α, (∀ j < t, (B j).card = l) ∧
      ∀ j < t, ∀ j' < t, j ≠ j' → Disjoint (B j) (B j') := by
  obtain ⟨f⟩ : Nonempty (Fin t × Fin l ↪ α) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  refine ⟨fun j => if hj : j < t then
    (univ : Finset (Fin l)).image (fun x => f (⟨j, hj⟩, x)) else ∅, ?_, ?_⟩
  · intro j hj
    simp only [dif_pos hj]
    rw [Finset.card_image_of_injective]
    · simp
    · intro x y hxy
      have := f.injective hxy
      simpa using this
  · intro j hj j' hj' hne
    simp only [dif_pos hj, dif_pos hj']
    rw [Finset.disjoint_left]
    intro a ha ha'
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, -, hy⟩ := Finset.mem_image.mp ha'
    have := f.injective hy
    simp only [Prod.mk.injEq, Fin.mk.injEq] at this
    exact hne this.1.symm

/-- Each partition into k blocks misses at least one of its blocks. -/
lemma packing_density (n r k : ℕ) (hr : 0 < r) (hk : 0 < k) (hn : k*r ≤ n)
    (F : Finset (Finset (Fin n))) (hF : ∀ A ∈ F, A.card = r)
    (hM : ¬ F.HasHypergraphMatching k) :
    k * F.card ≤ (k-1) * n.choose r := by
  classical
  obtain ⟨B, hB, hdis⟩ := D_exists_blocks (α := Fin n) k r (by simpa using hn)
  let N := fun π : Equiv.Perm (Fin n) => (range k).filter (fun j => (B j).map π.toEmbedding ∈ F)
  have hN (π : Equiv.Perm (Fin n)) : (N π).card ≤ k-1 := by
    by_contra! hbad
    have heq : N π = range k := eq_of_subset_of_card_le (filter_subset _ _) (by rw [card_range]; omega)
    let b := fun j => (B j).map π.toEmbedding
    have hb (j) (hj : j ∈ range k) : b j ∈ F := by
      rw [← heq] at hj
      exact (mem_filter.mp hj).2
    have hbd (i) (hi : i ∈ range k) (j) (hj : j ∈ range k) (hne : i ≠ j) :
        Disjoint (b i) (b j) :=
      (disjoint_map π.toEmbedding).mpr (hdis i (mem_range.mp hi) j (mem_range.mp hj) hne)
    have hinj : Set.InjOn b (range k : Set ℕ) := by
      intro i hi j hj he
      by_contra hne
      have hd := hbd i hi j hj hne
      rw [he, disjoint_self_iff_empty] at hd
      have hc : (b j).card = r := by rw [show b j = _ from rfl, card_map, hB j (mem_range.mp hj)]
      rw [hd, card_empty] at hc
      omega
    apply hM
    refine ⟨(range k).image b, ?_, by rw [card_image_of_injOn hinj, card_range], ?_⟩
    · exact image_subset_iff.mpr hb
    · rw [coe_image]
      rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ hne
      exact hbd i hi j hj (fun he => hne (congrArg b he))
  let c := (univ.filter (fun π : Equiv.Perm (Fin n) =>
    (B 0).map π.toEmbedding = B 0)).card
  have hc : c * n.choose r = n.factorial := by
    simpa [c] using D_cnt_mul (B 0) (B 0) r (hB 0 hk) (hB 0 hk)
  have hcpos : 0 < c := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.zero_mul] at hc
    exact Nat.factorial_ne_zero _ hc.symm
  have hchpos : 0 < n.choose r := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.mul_zero] at hc
    exact Nat.factorial_ne_zero _ hc.symm
  have hsum : ∑ π : Equiv.Perm (Fin n), (N π).card = k * (F.card * c) := by
    have h1 (π : Equiv.Perm (Fin n)) : (N π).card =
        ∑ j ∈ range k, if (B j).map π.toEmbedding ∈ F then 1 else 0 := card_filter _ _
    rw [sum_congr rfl (fun π _ => h1 π), sum_comm]
    have h2 (j) (hj : j ∈ range k) : (∑ π : Equiv.Perm (Fin n),
        if (B j).map π.toEmbedding ∈ F then 1 else 0) = F.card * c := by
      rw [← card_filter]
      apply D_cnt_family
      intro A hA
      apply Nat.eq_of_mul_eq_mul_right hchpos
      rw [hc]
      simpa using D_cnt_mul (B j) A r (hB j (mem_range.mp hj)) (hF A hA)
    rw [sum_congr rfl h2, sum_const, card_range, smul_eq_mul]
  have total := sum_le_sum (s := (univ : Finset (Equiv.Perm (Fin n)))) (fun π _ => hN π)
  rw [hsum, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul, ← hc] at total
  apply Nat.le_of_mul_le_mul_right _ hcpos
  calc k * F.card * c = k * (F.card * c) := by ring
       _ ≤ c * n.choose r * (k-1) := total
       _ = (k-1) * n.choose r * c := by ring

lemma clique_identity (r k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    (r*k-1).choose r = (k-1) * (r*k-1).choose (r-1) := by
  let x := (r*k-1).choose (r-1)
  have hp := Nat.choose_succ_succ (r*k-1) (r-1)
  rw [show (r*k-1).succ = r*k from Nat.sub_add_cancel (Nat.mul_pos hr hk),
    show (r-1).succ = r from Nat.sub_add_cancel hr] at hp
  have hm := Nat.choose_mul_right (m := k) (n := r) hr.ne'
  rw [Nat.mul_comm k r] at hm
  have he : k * x = (k-1) * x + x :=
    (congrArg (fun z => z * x) (Nat.sub_add_cancel hk).symm).trans (Nat.succ_mul _ _)
  exact Nat.add_left_cancel (hp.symm.trans (hm.trans (he.trans (Nat.add_comm _ _))))

lemma perfect_upper (r k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    Erdos1020.f (r*k) r k ≤ (r*k-1).choose r := by
  classical
  unfold Erdos1020.f Hypergraph.extremalNumber
  apply Finset.sup_le
  intro F hF
  simp only [mem_filter, mem_powerset] at hF
  have h := packing_density (r*k) r k hr hk (Nat.mul_comm k r).le F
    (fun A hA => (mem_powersetCard.mp (hF.1 hA)).2) hF.2
  have hm := Nat.choose_mul_right (m := k) (n := r) hr.ne'
  rw [Nat.mul_comm k r] at hm
  rw [hm, mul_left_comm] at h
  rw [clique_identity r k hr hk]
  exact Nat.le_of_mul_le_mul_left h hk


lemma choose_increments (a b p d : ℕ) (hab : a ≤ b) :
    (a+d).choose p + b.choose p ≤ a.choose p + (b+d).choose p := by
  cases p with
  | zero => simp
  | succ p =>
    induction d with
    | zero => simp
    | succ d ih =>
      have hp : ∀ x, (x+(d+1)).choose (p+1) = (x+d).choose p + (x+d).choose (p+1) :=
        fun x => Nat.choose_succ_succ (x+d) p
      rw [hp a, hp b]
      have h := Nat.choose_le_choose p (show a+d ≤ b+d by omega)
      change (a+d).choose (p+1) + b.choose (p+1) ≤ a.choose (p+1) + (b+d).choose (p+1) at ih
      change (a+d).choose p + (a+d).choose (p+1) + b.choose (p+1) ≤
        a.choose (p+1) + ((b+d).choose p + (b+d).choose (p+1))
      omega

lemma choose_balanced (a p d : ℕ) :
    a.choose (p+1) + (d+1) * (a+d/2).choose p ≤ (a+(d+1)).choose (p+1) := by
  induction d using Nat.twoStepInduction generalizing a with
  | zero => simp [Nat.choose_succ_succ, Nat.add_comm]
  | one =>
    have hp : a.choose p ≤ (a+1).choose p := Nat.choose_le_choose p (Nat.le_succ a)
    simp only [show 1 / 2 = 0 from rfl, Nat.add_zero]
    change a.choose (p+1) + 2 * a.choose p ≤ ((a+1)+1).choose (p+1)
    rw [Nat.choose_succ_succ (a+1) p, Nat.choose_succ_succ a p]
    change a.choose (p+1) + 2 * a.choose p ≤ (a+1).choose p + (a.choose p + a.choose (p+1))
    omega
  | more d ih _ =>
    have hi := ih (a+1)
    let m := (d+2)/2
    have he : a+1+d/2 = a+m := by dsimp [m]; omega
    have ht : a+1+(d+1) = a+d+2 := by omega
    rw [he, ht] at hi
    have pair := choose_increments a (a+m) p m (by omega)
    have hle := Nat.choose_le_choose p (show a+m+m ≤ a+d+2 by dsimp [m]; omega)
    have hfirst : (a+1).choose (p+1) = a.choose p + a.choose (p+1) := Nat.choose_succ_succ a p
    have hlast : (a+(d+2+1)).choose (p+1) = (a+d+2).choose p + (a+d+2).choose (p+1) := by
      rw [show a+(d+2+1) = (a+d+2)+1 by omega]
      exact Nat.choose_succ_succ _ _
    rw [hfirst] at hi
    rw [hlast]
    change a.choose (p+1) + (d+2+1) * (a+m).choose p ≤ _
    rw [show d+2+1 = (d+1)+2 by omega, Nat.add_mul]
    omega

lemma star_large (r k n : ℕ) (hr : 0 < r) (hk : 2 ≤ k)
    (hn : r*k + (k-1)/2 ≤ n) :
    (r*k-1).choose r ≤ n.choose r - (n-k+1).choose r := by
  obtain ⟨p, rfl⟩ : ∃ p, r = p+1 := ⟨r-1, by omega⟩
  rw [clique_identity (p+1) k (by omega) (by omega), Nat.add_sub_cancel]
  have hkn : k ≤ (p+1)*k := Nat.le_mul_of_pos_left k (by omega)
  have hc := Nat.choose_le_choose p (show (p+1)*k-1 ≤ n-k+1+(k-2)/2 by omega)
  have hcomp := Nat.mul_le_mul_left (k-1) hc
  have hgap := choose_balanced (n-k+1) p (k-2)
  rw [show k-2+1 = k-1 by omega, show n-k+1+(k-1) = n by omega] at hgap
  omega

lemma crossover (r k : ℕ) (hr : 0 < r) (hk : 2 ≤ k) :
    ∃ t, r*k ≤ t ∧ t ≤ r*k + (k-1)/2 ∧
      (r*k-1).choose r ≤ t.choose r - (t-k+1).choose r ∧
      ∀ m, r*k ≤ m → m < t →
        m.choose r - (m-k+1).choose r < (r*k-1).choose r := by
  classical
  let P := fun m : ℕ => r*k ≤ m ∧ (r*k-1).choose r ≤ m.choose r - (m-k+1).choose r
  have htop : P (r*k+(k-1)/2) := ⟨by omega, star_large r k _ hr hk le_rfl⟩
  have he : ∃ t, P t := ⟨_, htop⟩
  obtain ⟨hge, hdom⟩ := Nat.find_spec he
  refine ⟨Nat.find he, hge, Nat.find_min' he htop, hdom, ?_⟩
  intro m hm hmt
  exact lt_of_not_ge fun h => Nat.find_min he hmt ⟨hm,h⟩

lemma monotone_ground (m n r k : ℕ) (hmn : m ≤ n) : f m r k ≤ f n r k := by
  classical
  apply OMA.R_Erdos1020_erdos_1020_R1_H2_R3.Shifting.f_le_forall
  intro F hF hM
  let emb := Fin.castLEEmb hmn
  let e := (Finset.mapEmbedding emb).toEmbedding
  have he : ∀ A, e A = A.map emb := fun _ => rfl
  rw [← card_map e]
  apply le_f
  · intro A hA
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hA
    exact mem_powersetCard.mpr ⟨subset_univ _, by rw [he, card_map, (mem_powersetCard.mp (hF ha)).2]⟩
  · rintro ⟨M, hsub, hc, hd⟩
    apply hM
    let T := F.filter (fun a => e a ∈ M)
    have hT : T.map e = M := by
      ext a
      constructor
      · rintro ha
        obtain ⟨x, hx, rfl⟩ := mem_map.mp ha
        exact (mem_filter.mp hx).2
      · intro ha
        obtain ⟨x, hx, rfl⟩ := mem_map.mp (hsub ha)
        exact mem_map.mpr ⟨x, mem_filter.mpr ⟨hx, ha⟩, rfl⟩
    refine ⟨T, filter_subset _ _, by rw [← card_map e, hT, hc], ?_⟩
    intro a ha b hb hab
    exact (disjoint_map emb).mp (hd (mem_filter.mp ha).2 (mem_filter.mp hb).2 (e.injective.ne hab))

open Shifting

theorem deletion (m p k : ℕ) (hm : (p+1)*k ≤ m) :
    f (m+1) (p+1) k ≤ f m (p+1) k + f m p k := by
  apply f_le_forall
  intro H hH hM
  obtain ⟨G,hc,hu,hfree,hs⟩ :=
    exists_shifted (p+1) k H (fun e he => (mem_powersetCard.mp (hH he)).2) hM
  let v : Fin (m+1) := ⟨m,Nat.lt_succ_self _⟩
  let T := G.filter (fun E => v ∈ E)
  let B := G.filter (fun E => v ∉ E)
  let L := T.image (fun E => E.erase v)
  have hsplit : T.card+B.card = G.card := card_filter_add_card_filter_not _
  have hlt : ∀ x : Fin (m+1), x ≠ v → x.val < m := by
    intro x hx
    have hn : x.val ≠ m := fun h => hx (Fin.ext h)
    omega
  have hb : B.card ≤ f m (p+1) k := by
    refine transport m (p+1) k (by omega) _ ?_ ?_
    · intro E hE
      obtain ⟨hG,hv⟩ := mem_filter.mp hE
      exact ⟨hu _ hG,fun x hx => hlt x (fun h => hv (h ▸ hx))⟩
    · rintro ⟨M,hB,hk,hdis⟩
      exact hfree ⟨M,hB.trans (filter_subset _ _),hk,hdis⟩
  have hl : L.card = T.card := by
    apply card_image_of_injOn
    intro E hE F hF he
    have h1 := (mem_filter.mp hE).2
    have h2 := (mem_filter.mp hF).2
    change E.erase v = F.erase v at he
    rw [← insert_erase h1,← insert_erase h2,he]
  have hlink : ∀ E ∈ L, E.card = p ∧ (∀ x ∈ E, (x : ℕ) < m) ∧ insert v E ∈ G := by
    intro E hE
    obtain ⟨D,hD,rfl⟩ := mem_image.mp hE
    obtain ⟨hG,hv⟩ := mem_filter.mp hD
    refine ⟨?_,fun x hx => hlt x (ne_of_mem_erase hx),?_⟩
    · rw [card_erase_of_mem hv,hu _ hG,Nat.add_sub_cancel]
    · rwa [insert_erase hv]
  have hnm := link_nomatch m k p hm (Nat.lt_succ_self _) G
    (shifted_mem G hs) hfree L hlink
  have hh := transport m p k (by omega) L (fun E hE =>
    ⟨(hlink E hE).1,(hlink E hE).2.1⟩) hnm
  omega

variable {j t s : ℕ}

lemma log_step (hj : 1 ≤ j) (ht : t ≤ j) (hs : 2*j ≤ s) :
    Real.log s-Real.log (s-t:ℕ) ≤ 2*(j:ℝ)/s := by
  have h1 : 0 < (s:ℝ) := by exact_mod_cast (by omega : 0 < s)
  have h2 : 0 < ((s-t:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← Real.log_div h1.ne' h2.ne']
  apply le_trans (Real.log_le_sub_one_of_pos (div_pos h1 h2))
  rw [div_sub_one h2.ne',div_le_div_iff₀ h2 h1]
  have h3 : (s:ℝ) - ((s-t:ℕ):ℝ) = t := by
    rw [Nat.cast_sub (by omega : t ≤ s)]
    ring
  rw [h3,mul_comm (2:ℝ),mul_assoc]
  exact mul_le_mul (Nat.cast_le.mpr ht) (by exact_mod_cast (by omega : s ≤ 2*(s-t))) h1.le
    (Nat.cast_nonneg j)

/-- The individual-rank input has an explicit polynomial-logarithmic threshold. -/
def H1 : Prop :=
  (∀ r : ℕ, 6 ≤ r → ∃ c : ℝ, 11/24+2/(25*(r:ℝ)) < c ∧ c < 11467/25000+41/(500*(r:ℝ)) ∧
      (1+c/r)^r - (1+(c-1)/r)^r = 1 ∧
      let b := 1/((r:ℝ)+c)
      let a := (r:ℝ)*b
      ∀ (m : ℕ) (p y : Fin m → ℝ), (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
      (∀ i, 0 ≤ y i) → (∀ i, y i ≤ 1) →
      ((∑ i, p i*y i) ≤ b →
        (∑ f ∈ univ.filter (fun f : Fin r → Fin m => 1 ≤ ∑ i, y (f i)), ∏ i, p (f i)) ≤ a^r)) →
  let P := fun r : ℕ =>
    10^30 + 370000000000*r^3*Nat.clog 2 (2*r) + (11000000000*Nat.clog 2 (2*r))^9*r^29
  let B := fun r s n : ℕ => max ((r*(s+1)-1).choose r) (n.choose r - (n-s).choose r)
  ∀ r s n : ℕ, 3 ≤ r → P r ≤ s → r*(s+1)-1 ≤ n → f n r (s+1) ≤ B r s n

/-- The smaller matching parameters are s-1 and s-j, at the same rank. -/
def H2 : Prop :=
  ((let T := fun (m : ℕ) (μ y : Fin m → ℝ) (k : ℕ) =>
      ∑ x ∈ Finset.univ.filter (fun x : Fin k → Fin m => (1 : ℝ) ≤ ∑ i, y (x i)), ∏ i, μ (x i)
    ∀ (m k : ℕ) (μ y : Fin m → ℝ), (∀ i, 0 ≤ μ i) → (∑ i, μ i) = 1 → (∀ i, 0 ≤ y i) →
      (∀ c₀ c : ℝ, 6 ≤ k → 0 ≤ c₀ → c₀ ≤ 1 / 2 →
        (1 + c₀ / k) ^ k - (1 + (c₀ - 1) / k) ^ k = 1 →
        c₀ - 1 / 10 ^ 6 ≤ c → c ≤ c₀ → (∀ i, y i ≤ 1) →
        (∑ i, μ i * y i) ≤ 1 / ((k : ℝ) + c) → 1 / 100 ≤ T m μ y (k - 1) →
        T m μ y k ≤ 1 - (1 - 1 / ((k : ℝ) + c)) ^ k)) ∧
    (∀ k : ℕ, 2 ≤ k → ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧
    (6 ≤ k → 11/24+2/(25*(k:ℝ)) < c ∧ c < 11467/25000+41/(500*(k:ℝ))) ∧
    (1+c/k)^k - (1+(c-1)/k)^k = 1 ∧
    ∀ (m : ℕ) (μ y : Fin m → ℝ), (∀ i, 0 ≤ μ i) → (∑ i, μ i) = 1 →
      (∀ i, 0 ≤ y i) → (∑ i, μ i*y i) ≤ 1/((k:ℝ)+c) →
      (∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin m => 1 ≤ ∑ i, y (f i)), ∏ i, μ (f i))
        ≤ ((k:ℝ)*(1/((k:ℝ)+c)))^k)) →
  let B := fun r s n : ℕ => max ((r*(s+1)-1).choose r) (n.choose r - (n-s).choose r)
  ∃ δ : ℝ, ∃ j N : ℕ, 0 < δ ∧ 1 ≤ j ∧ 10^8 ≤ N ∧ 6*j ≤ N ∧
    (∀ r s n : ℕ, N ≤ r → N ≤ s → r*(s+1) ≤ n → n ≤ r*(s+1)+s/2 →
      (n-1).choose r - (n-1-s).choose r ≤ (r*(s+1)-1).choose r →
      (r*(s+1)-1).choose r ≤ (n+1).choose r - (n+1-s).choose r →
      ∀ A : ℝ, 1 ≤ A →
      (∀ t : ℕ, t = 1 ∨ t = j → ∀ m : ℕ, r*(s-t+1)-1 ≤ m →
        (f m r (s-t+1):ℝ) ≤ (A+δ/s)*B r (s-t) m) →
      (f n r (s+1):ℝ) ≤ A*B r s n)

/-- Only matching parameters below the least logarithmic cutoff are needed.
There is no upper restriction on the rank. -/
def H3 : Prop :=
  let P := fun r : ℕ =>
    10^30 + 370000000000*r^3*Nat.clog 2 (2*r) + (11000000000*Nat.clog 2 (2*r))^9*r^29
  let B := fun r s n : ℕ => max ((r*(s+1)-1).choose r) (n.choose r - (n-s).choose r)
  ∀ K : ℕ, IsLeast {u : ℕ | ∃ δ : ℝ, ∃ j N : ℕ, 0 < δ ∧ 1 ≤ j ∧ 10^8 ≤ N ∧ 6*j ≤ N ∧
    (∀ r s n : ℕ, N ≤ r → N ≤ s → r*(s+1) ≤ n → n ≤ r*(s+1)+s/2 →
      (n-1).choose r - (n-1-s).choose r ≤ (r*(s+1)-1).choose r →
      (r*(s+1)-1).choose r ≤ (n+1).choose r - (n+1-s).choose r →
      ∀ A : ℝ, 1 ≤ A →
      (∀ t : ℕ, t = 1 ∨ t = j → ∀ m : ℕ, r*(s-t+1)-1 ≤ m →
        (f m r (s-t+1):ℝ) ≤ (A+δ/s)*B r (s-t) m) →
      (f n r (s+1):ℝ) ≤ A*B r s n) ∧
    (let b := max N ((range N).sup P) + j
     b ≤ u ∧ 2 + δ/(2*j)*(Real.log b - Real.log u) ≤ 1)} K →
    ∀ r s n : ℕ, 3 ≤ r → 2 ≤ s → s < K → s < P r → r*(s+1) < n →
      r*(s+1) ≤ n → n ≤ r*(s+1)+s/2 →
      (n-1).choose r - (n-1-s).choose r ≤ (r*(s+1)-1).choose r →
      (r*(s+1)-1).choose r ≤ (n+1).choose r - (n+1-s).choose r →
      f n r (s+1) ≤ B r s n

/-- Common independent-draw estimates for the two induction inputs. -/
def H4 : Prop :=
  (let T := fun (m : ℕ) (μ y : Fin m → ℝ) (k : ℕ) =>
      ∑ x ∈ Finset.univ.filter (fun x : Fin k → Fin m => (1 : ℝ) ≤ ∑ i, y (x i)), ∏ i, μ (x i)
    ∀ (m k : ℕ) (μ y : Fin m → ℝ), (∀ i, 0 ≤ μ i) → (∑ i, μ i) = 1 → (∀ i, 0 ≤ y i) →
      (∀ c₀ c : ℝ, 6 ≤ k → 0 ≤ c₀ → c₀ ≤ 1 / 2 →
        (1 + c₀ / k) ^ k - (1 + (c₀ - 1) / k) ^ k = 1 →
        c₀ - 1 / 10 ^ 6 ≤ c → c ≤ c₀ → (∀ i, y i ≤ 1) →
        (∑ i, μ i * y i) ≤ 1 / ((k : ℝ) + c) → 1 / 100 ≤ T m μ y (k - 1) →
        T m μ y k ≤ 1 - (1 - 1 / ((k : ℝ) + c)) ^ k)) ∧
    (∀ k : ℕ, 2 ≤ k → ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧
    (6 ≤ k → 11/24+2/(25*(k:ℝ)) < c ∧ c < 11467/25000+41/(500*(k:ℝ))) ∧
    (1+c/k)^k - (1+(c-1)/k)^k = 1 ∧
    ∀ (m : ℕ) (μ y : Fin m → ℝ), (∀ i, 0 ≤ μ i) → (∑ i, μ i) = 1 →
      (∀ i, 0 ≤ y i) → (∑ i, μ i*y i) ≤ 1/((k:ℝ)+c) →
      (∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin m => 1 ≤ ∑ i, y (f i)), ∏ i, μ (f i))
        ≤ ((k:ℝ)*(1/((k:ℝ)+c)))^k)

theorem rank_crossing (h : H4) :
    ∀ r : ℕ, 6 ≤ r → ∃ c : ℝ, 11/24+2/(25*(r:ℝ)) < c ∧ c < 11467/25000+41/(500*(r:ℝ)) ∧
        (1+c/r)^r - (1+(c-1)/r)^r = 1 ∧
        let b := 1/((r:ℝ)+c)
        let a := (r:ℝ)*b
        ∀ (m : ℕ) (p y : Fin m → ℝ), (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
        (∀ i, 0 ≤ y i) → (∀ i, y i ≤ 1) →
        ((∑ i, p i*y i) ≤ b →
          (∑ f ∈ univ.filter (fun f : Fin r → Fin m => 1 ≤ ∑ i, y (f i)), ∏ i, p (f i)) ≤ a^r) := by
  intro r hr
  obtain ⟨c,_,_,bounds,eq,tail⟩ := h.2 r (by omega)
  exact ⟨c,(bounds hr).1,(bounds hr).2,eq,fun m p y hp ht hy _ => tail m p y hp ht hy⟩

/-- A crude factor of two at every host in the crossover window. -/
lemma initial_two {r s n : ℕ} (hr : 3 ≤ r) (hs : 2 ≤ s)
    (hn : r*(s+1) ≤ n) (hu : n ≤ r*(s+1)+s/2) :
    f n r (s+1) ≤ 2*(n.choose r - (n-s).choose r) := by
  obtain ⟨p,rfl⟩ : ∃ p, r = p+1 := ⟨r-1,by omega⟩
  have ha : s ≤ n := (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ (by omega)).trans hn)
  let m := n-s
  have h1 (t : ℕ) : m.choose (p+1) + t*m.choose p ≤ (m+t).choose (p+1) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.succ_mul,← Nat.add_assoc,← Nat.add_assoc,Nat.choose_succ_succ]
      rw [Nat.add_comm ((m+t).choose p)]
      exact Nat.add_le_add ih (Nat.choose_le_choose p (by omega))
  have h2 : m.choose (p+1) * (p+1) = m.choose p * (m-p) := by
    have h : 0 < m := by
      have := Nat.mul_le_mul_right (s+1) hr
      unfold m
      omega
    have hx := Nat.add_one_mul_choose_eq (m-1) p
    have hy := Nat.choose_mul_succ_eq (m-1) p
    rw [Nat.sub_add_cancel h] at hx hy
    rw [← hx,← hy,Nat.mul_comm]
  have h3 : m-p ≤ (p+1)*s := by
    rw [Nat.mul_succ] at hu
    unfold m
    omega
  have h4 : m.choose (p+1) ≤ s*m.choose p := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < p+1 by omega)
    rw [h2,show s*m.choose p*(p+1)=m.choose p*((p+1)*s) by ring]
    exact Nat.mul_le_mul_left _ h3
  have h5 := h1 s
  rw [show m+s=n by unfold m; omega] at h5
  have h6 : f n (p+1) (s+1) ≤ n.choose (p+1) := by
    apply f_le_forall
    intro F hF _
    simpa only [card_powersetCard,card_univ,Fintype.card_fin] using card_le_card hF
  change _ ≤ 2*(n.choose (p+1)-m.choose (p+1))
  omega

lemma star_up {r s m : ℕ} (hr : 1 ≤ r) (hm : s ≤ m) :
    m.choose r - (m-s).choose r ≤ (m+1).choose r - (m+1-s).choose r := by
  obtain ⟨p,rfl⟩ : ∃ p, r = p+1 := ⟨r-1,by omega⟩
  rw [show m+1-s=m-s+1 by omega,Nat.choose_succ_succ',Nat.choose_succ_succ']
  have := Nat.choose_le_choose p (Nat.sub_le m s)
  omega

/- Propagate any common factor from the switch to the whole range. -/
set_option maxHeartbeats 2500000 in
lemma propagate {s : ℕ} (hs : 2 ≤ s) {A : ℝ} (hA : 1 ≤ A) :
    let B := fun r s n : ℕ => max ((r*(s+1)-1).choose r) (n.choose r - (n-s).choose r)
    (∀ r n : ℕ, 3 ≤ r → r*(s+1) < n → r*(s+1) ≤ n → n ≤ r*(s+1)+s/2 →
      (n-1).choose r - (n-1-s).choose r ≤ (r*(s+1)-1).choose r →
      (r*(s+1)-1).choose r ≤ (n+1).choose r - (n+1-s).choose r →
      (f n r (s+1):ℝ) ≤ A * B r s n) →
    ∀ r n : ℕ, 3 ≤ r → r*(s+1)-1 ≤ n → (f n r (s+1):ℝ) ≤ A * B r s n := by
  intro B H r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro n hr hn
    have hpos : 0 ≤ A := zero_le_one.trans hA
    obtain ⟨t,ht,ht',hd,hprev⟩ := crossover r (s+1) (by omega) (by omega)
    have hk : s+1 ≤ r*(s+1) := Nat.le_mul_of_pos_left _ (by omega)
    rw [show t-(s+1)+1=t-s by omega] at hd
    have bef (m : ℕ) (hm : r*(s+1) ≤ m) (hmt : m < t) :
        m.choose r - (m-s).choose r < (r*(s+1)-1).choose r := by
      specialize hprev m hm hmt
      rwa [show m-(s+1)+1=m-s by omega] at hprev
    by_cases hnt : n < t
    · have hbound : (f n r (s+1):ℝ) ≤ A * (↑((r*(s+1)-1).choose r):ℝ) := by
        by_cases he : t-1 ≤ r*(s+1)
        · have h := (monotone_ground n _ _ _ (by omega : n ≤ r*(s+1))).trans
            (perfect_upper r (s+1) (by omega) (by omega))
          exact (Nat.cast_le.mpr h).trans (le_mul_of_one_le_left (by positivity) hA)
        have hx := H r (t-1) hr (by omega) (by omega) (by omega)
          (bef _ (by omega) (by omega)).le (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ t)])
        dsimp only [B] at hx
        rw [max_eq_left (bef (t-1) (by omega) (by omega)).le] at hx
        exact (Nat.cast_le.mpr (monotone_ground n (t-1) r (s+1) (by omega))).trans hx
      exact hbound.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_max_left _ _)) hpos)
    have hb : (f t r (s+1):ℝ) ≤ A * (↑(t.choose r - (t-s).choose r):ℝ) := by
      by_cases he : t = r*(s+1)
      · subst t
        exact (Nat.cast_le.mpr ((perfect_upper r (s+1) (by omega) (by omega)).trans hd)).trans
          (le_mul_of_one_le_left (by positivity) hA)
      have hx := H r t hr (by omega) ht (by omega) (bef _ (by omega) (by omega)).le
        (hd.trans (star_up (by omega) (by omega)))
      dsimp only [B] at hx
      rwa [max_eq_right hd] at hx
    obtain ⟨p,rfl⟩ : ∃ p, r = p+1 := ⟨r-1,by omega⟩
    have hsmall (m : ℕ) (hm : t ≤ m) :
        (f m p (s+1):ℝ) ≤ A * (↑(m.choose p - (m-s).choose p):ℝ) := by
      have hh := ht.trans hm
      rw [Nat.succ_mul] at hh
      by_cases he : p = 2
      · subst p
        have hg := f_of_support 2 (s+1) m
          (support_two (n:=m) (s+1) (by omega) m (by omega) le_rfl) (by omega) (by omega)
        rw [show m-(s+1)+1=m-s by omega] at hg
        exact (Nat.cast_le.mpr hg).trans (le_mul_of_one_le_left (by positivity) hA)
      have hg := star_large p (s+1) m (by omega) (by omega) (by omega)
      rw [show m-(s+1)+1=m-s by omega] at hg
      have hx := ih p (by omega) m (by omega) (by omega)
      dsimp only [B] at hx
      rwa [max_eq_right hg] at hx
    have htail (m : ℕ) (hm : t ≤ m) :
        (f m (p+1) (s+1):ℝ) ≤ A * (↑(m.choose (p+1) - (m-s).choose (p+1)):ℝ) := by
      induction m,hm using Nat.le_induction with
      | base => exact hb
      | succ m hm hi =>
        have hx := add_le_add hi (hsmall m hm)
        rw [← mul_add,← Nat.cast_add,← Nat.cast_add] at hx
        have hstep : (m+1).choose (p+1) - (m+1-s).choose (p+1) =
            m.choose (p+1) - (m-s).choose (p+1) + (m.choose p - (m-s).choose p) := by
          rw [show m+1-s=m-s+1 by omega,Nat.choose_succ_succ',Nat.choose_succ_succ']
          have := Nat.choose_le_choose (p+1) (Nat.sub_le m s)
          have := Nat.choose_le_choose p (Nat.sub_le m s)
          omega
        rw [hstep]
        refine le_trans ?_ hx
        exact_mod_cast deletion m p (s+1) (ht.trans hm)
    exact (htail n (by omega)).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_max_right _ _)) hpos)

/- The logarithmic improvement reaches one at a finite, rank-independent
matching parameter. The residual H3 is not needed for this lemma. -/
set_option maxHeartbeats 4000000 in
theorem absolute (hprice0 : H1) (hgain0 : H2) (hsum : H4) :
    let P := fun r : ℕ =>
    10^30 + 370000000000*r^3*Nat.clog 2 (2*r) + (11000000000*Nat.clog 2 (2*r))^9*r^29
    let B := fun r s n : ℕ => max ((r*(s+1)-1).choose r) (n.choose r - (n-s).choose r)
    ∃ K : ℕ, IsLeast {u : ℕ | ∃ δ : ℝ, ∃ j N : ℕ, 0 < δ ∧ 1 ≤ j ∧ 10^8 ≤ N ∧ 6*j ≤ N ∧
    (∀ r s n : ℕ, N ≤ r → N ≤ s → r*(s+1) ≤ n → n ≤ r*(s+1)+s/2 →
      (n-1).choose r - (n-1-s).choose r ≤ (r*(s+1)-1).choose r →
      (r*(s+1)-1).choose r ≤ (n+1).choose r - (n+1-s).choose r →
      ∀ A : ℝ, 1 ≤ A →
      (∀ t : ℕ, t = 1 ∨ t = j → ∀ m : ℕ, r*(s-t+1)-1 ≤ m →
        (f m r (s-t+1):ℝ) ≤ (A+δ/s)*B r (s-t) m) →
      (f n r (s+1):ℝ) ≤ A*B r s n) ∧
    (let b := max N ((range N).sup P) + j
     b ≤ u ∧ 2 + δ/(2*j)*(Real.log b - Real.log u) ≤ 1)} K ∧
      ∀ s : ℕ, K ≤ s → ∀ r n : ℕ, 3 ≤ r → r*(s+1)-1 ≤ n → f n r (s+1) ≤ B r s n := by
  intro P B
  have hprice := hprice0 (rank_crossing hsum)
  have hgain := hgain0 hsum
  classical
  let C := {u : ℕ | ∃ δ : ℝ, ∃ j N : ℕ, 0 < δ ∧ 1 ≤ j ∧ 10^8 ≤ N ∧ 6*j ≤ N ∧
    (∀ r s n : ℕ, N ≤ r → N ≤ s → r*(s+1) ≤ n → n ≤ r*(s+1)+s/2 →
      (n-1).choose r - (n-1-s).choose r ≤ (r*(s+1)-1).choose r →
      (r*(s+1)-1).choose r ≤ (n+1).choose r - (n+1-s).choose r →
      ∀ A : ℝ, 1 ≤ A →
      (∀ t : ℕ, t = 1 ∨ t = j → ∀ m : ℕ, r*(s-t+1)-1 ≤ m →
        (f m r (s-t+1):ℝ) ≤ (A+δ/s)*B r (s-t) m) →
      (f n r (s+1):ℝ) ≤ A*B r s n) ∧
    (let b := max N ((range N).sup P) + j
     b ≤ u ∧ 2 + δ/(2*j)*(Real.log b - Real.log u) ≤ 1)}
  have hnon : C.Nonempty := by
    obtain ⟨δ,j,N,hδ,hj,hN,hJ,h⟩ := hgain
    let b := max N ((range N).sup P)+j
    let κ : ℝ := δ/(2*j)
    have hp : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
    have hk : 0 < κ := by unfold κ; positivity
    obtain ⟨v,hv⟩ := exists_nat_gt (Real.exp (Real.log b+1/κ))
    refine ⟨max b v,δ,j,N,hδ,hj,hN,hJ,h,le_max_left _ _,?_⟩
    have hl := Real.log_le_log (Real.exp_pos _)
      (hv.le.trans (Nat.cast_le.mpr (le_max_right b v)))
    rw [Real.log_exp] at hl
    have hh := mul_le_mul_of_nonneg_left hl hk.le
    rw [mul_add,mul_one_div,div_self hk.ne'] at hh
    change 2+κ*(Real.log b-Real.log ((max b v:ℕ):ℝ)) ≤ 1
    linarith only [hh]
  have hex : ∃ K, K ∈ C := hnon
  let K := Nat.find hex
  have hK : K ∈ C := Nat.find_spec hex
  refine ⟨K,⟨hK,fun _ hy => Nat.find_min' hex hy⟩,?_⟩
  obtain ⟨δ,j,N,hδ,hj,hN,hJ,hgain',hbk,hcut⟩ := hK
  let S := max N ((range N).sup P)
  let b := S+j
  let κ : ℝ := δ/(2*j)
  let A := fun s : ℕ => max 1 (2+κ*(Real.log b-Real.log s))
  have hp : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
  have hk : 0 < κ := by unfold κ; positivity
  have hκ : κ*(2*j) = δ := div_mul_cancel₀ _ (by positivity)
  have hNS : N ≤ S := le_max_left _ _
  have hbK : b ≤ K := hbk
  have hA (s : ℕ) : 1 ≤ A s := le_max_left _ _
  have hresult (s : ℕ) (hs : S ≤ s) :
      ∀ r n : ℕ, 3 ≤ r → r*(s+1)-1 ≤ n → (f n r (s+1):ℝ) ≤ A s * B r s n := by
    induction s using Nat.strong_induction_on with
    | h s ih =>
      have hNs := hNS.trans hs
      refine propagate (by omega) (hA s) ?_
      intro r n hr hlt hn hu hprev hnext
      by_cases hlow : r < N
      · have hps : P r ≤ s :=
          (le_sup (f := P) (mem_range.mpr hlow)).trans ((le_max_right _ _).trans hs)
        exact (Nat.cast_le.mpr (hprice r s n hr hps (by omega))).trans
          (le_mul_of_one_le_left (by positivity) (hA s))
      by_cases hbase : s ≤ b
      · have hl := Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < s)) (Nat.cast_le.mpr hbase)
        have ha : 2 ≤ A s := le_max_of_le_right
          (le_add_of_nonneg_right (mul_nonneg hk.le (sub_nonneg.mpr hl)))
        have hh : f n r (s+1) ≤ 2*B r s n :=
          (initial_two hr (by omega) hn hu).trans (Nat.mul_le_mul_left _ (le_max_right _ _))
        exact (show (f n r (s+1):ℝ) ≤ 2*B r s n by exact_mod_cast hh).trans
          (mul_le_mul_of_nonneg_right ha (by positivity))
      apply hgain' r s n (by omega) hNs hn hu hprev hnext _ (hA s)
      intro t ht m hm
      have ht1 : 1 ≤ t := by omega
      have htj : t ≤ j := by omega
      have hstep := mul_le_mul_of_nonneg_left (log_step hj htj (by omega : 2*j ≤ s)) hk.le
      rw [← mul_div_assoc,hκ] at hstep
      have hd : A (s-t) ≤ A s+δ/s := by
        refine max_le ((hA s).trans (le_add_of_nonneg_right (by positivity))) ?_
        have hh : 2+κ*(Real.log b-Real.log s) ≤ A s := le_max_right _ _
        linarith only [hh,hstep]
      exact (ih (s-t) (by omega) (by unfold b at hbase; omega) _ _ hr hm).trans
        (mul_le_mul_of_nonneg_right hd (by positivity))
  intro s hs r n hr hn
  have hbs : b ≤ s := hbK.trans hs
  have hx := hresult s (by unfold b at hbs; omega) r n hr hn
  have hlog := Real.log_le_log (Nat.cast_pos.mpr (by unfold b at hbK; omega : 0 < K))
    (Nat.cast_le.mpr hs)
  have hcut' : 2+κ*(Real.log b-Real.log K) ≤ 1 := hcut
  have ha : A s = 1 := max_eq_left (by linarith only [hcut',mul_le_mul_of_nonneg_left hlog hk.le])
  rwa [ha,one_mul,Nat.cast_le] at hx

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1020_erdos_1020_R1.H2 := by
  intro h1 h2 h3 h4 r hr n k hk hn
  obtain ⟨K,hK,hbig⟩ := absolute h1 h2 h4
  by_cases htwo : k = 2
  · subst k
    exact case_two r n hr hn
  obtain ⟨s,rfl⟩ : ∃ s, k=s+1 := ⟨k-1,by omega⟩
  have hk' := (Nat.le_mul_of_pos_left (s+1) (by omega : 0 < r)).trans hn
  rw [show n-(s+1)+1=n-s by omega]
  by_cases hs : K ≤ s
  · exact hbig _ hs r n hr (by omega)
  have h := propagate (by omega : 2 ≤ s) (le_refl (1:ℝ))
  rw [← Nat.cast_le (α := ℝ),← one_mul (↑(max ((r*(s+1)-1).choose r) (n.choose r - (n-s).choose r)):ℝ)]
  refine h ?_ _ _ hr (by omega)
  intro p m hp hlt hlo hhi hprev hnext
  rw [one_mul,Nat.cast_le]
  let P := fun r : ℕ =>
    10^30 + 370000000000*r^3*Nat.clog 2 (2*r) + (11000000000*Nat.clog 2 (2*r))^9*r^29
  by_cases hps : P p ≤ s
  · exact h1 (rank_crossing h4) p s m hp hps (by omega)
  exact h3 K hK p s m hp (by omega) (by omega) (lt_of_not_ge hps) hlt hlo hhi hprev hnext

end OMA.R_Erdos1020_erdos_1020_R1_H2_R3
