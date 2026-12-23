import FormalConjectures.ErdosProblems.«1020»
import Mathlib

-- Credit: @jaredsaintaubin

/-!
# Two residual counts and the matching-number-four clique bound

At the last clique point three disjoint punctures are necessary in a least
counterexample. Averaging over two punctures pays the full cost of the short
traces from the ordinary extremal bound at the strictly smaller forbidden
matching size. At the first star point we count exactly how many completions
are gained by adding one vertex. Only their excess over the star's lead
requires an additional estimate from the preceding clique deficit.

For matching number five, sampling five full blocks with nested faces
pays the entire clique deficit in every rank. Two instances at smaller
matching size supply the required local bounds in the parent induction.

For matching number four, H3 isolates the clique bound on 5r and 5r+1 vertices.
The parent induction supplies all of its smaller inputs. H1 now starts at matching number six.

Both counts exclude full rows with a vertex cover of size at most `s+1`.
When `n ≥ r(s+2)`, the cover board also excludes covers of size `s+2`.
At the first star point two disjoint punctures are necessary, and three
are necessary whenever twice the current tail length is at most `s`.

We use the crossover and shifted link induction of @aptimass, whose credits
appear above, and the trace lifting and counting of @andrewleber. The two-row
model, starred Pascal step, and puncture-pair averaging are from the present
work. Both hypotheses below are still open counting inequalities.
-/

/-
Reduction Erdos1020.erdos_1020.R2, credited to @aptimass.

For each uniformity and matching size it suffices to check the two consecutive
ground-set sizes at which the two construction sizes exchange order. Below the
transition, extend the ground set. Above it, use the shifted-family link induction.
The lower-rank star already dominates at the higher-rank starting point by Pascal's rule.

Averaging over partitions settles n = r * k. Convexity of the binomial
coefficients bounds the first star point by r * k + (k - 1) / 2, so for
matching sizes three and four only the star point can remain.

The shifting, transport, graph and link arguments are from the repository's
Erdos1020.erdos_1020.R1.H2.R1.H1.R1 reduction. The lower constructions are due to
@ivillar, the boundary cases to @dk8827, and the intersecting case to @rickmanelius.
-/

namespace OMA.R_Erdos1020_erdos_1020_R3.Boundary.Shifting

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

end OMA.R_Erdos1020_erdos_1020_R3.Boundary.Shifting

namespace OMA.R_Erdos1020_erdos_1020_R3.Boundary.Shifting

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

end OMA.R_Erdos1020_erdos_1020_R3.Boundary.Shifting

namespace OMA.R_Erdos1020_erdos_1020_R3.Boundary.Shifting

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

end OMA.R_Erdos1020_erdos_1020_R3.Boundary.Shifting

namespace OMA.R_Erdos1020_erdos_1020_R3.Boundary

open Finset Erdos1020

theorem le_f {n r k : ℕ} (H : Finset (Finset (Fin n)))
    (hH : H ⊆ (univ : Finset (Fin n)).powersetCard r)
    (hM : ¬ H.HasHypergraphMatching k) : H.card ≤ f n r k := by
  unfold f Hypergraph.extremalNumber
  apply Finset.le_sup (f := Finset.card)
  rw [@Finset.mem_filter _ (fun X : Finset (Finset (Fin n)) => ¬ X.HasHypergraphMatching k)
    (fun X => Classical.propDecidable (¬ X.HasHypergraphMatching k))]
  exact ⟨mem_powerset.mpr hH, hM⟩

theorem part1 (n r k : ℕ) (hr : 1 ≤ r) (hk : 0 < k) (hn : r * k - 1 ≤ n) :
    (r * k - 1).choose r ≤ f n r k := by
  classical
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin n)))
    (n := r * k - 1) (by simpa using hn)
  have h := le_f (k := k) (S.powersetCard r) (powersetCard_mono (subset_univ S)) ?_
  · rwa [card_powersetCard, hS] at h
  · rintro ⟨M, hMH, hMc, hMd⟩
    have hsub : M.biUnion id ⊆ S := by
      intro x hx
      obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hx
      exact (mem_powersetCard.mp (hMH he)).1 hxe
    have hcard : (M.biUnion id).card = ∑ e ∈ M, e.card :=
      card_biUnion (fun x hx y hy hxy => hMd hx hy hxy)
    have hsum : ∑ e ∈ M, e.card = k * r := by
      rw [sum_congr rfl (fun e he => (mem_powersetCard.mp (hMH he)).2), sum_const, hMc,
        smul_eq_mul]
    have h1 := card_le_card hsub
    rw [hcard, hsum, hS] at h1
    have h2 : 1 ≤ r * k := Nat.mul_pos hr hk
    rw [mul_comm] at h1
    omega

theorem part2 (n r k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    n.choose r - (n - k + 1).choose r ≤ f n r k := by
  classical
  obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin n)))
    (n := k - 1) (by simp; omega)
  have hsub : (Tᶜ).powersetCard r ⊆ (univ : Finset (Fin n)).powersetCard r :=
    powersetCard_mono (subset_univ _)
  have h := le_f (k := k) ((univ : Finset (Fin n)).powersetCard r \ (Tᶜ).powersetCard r)
    sdiff_subset ?_
  · rw [card_sdiff_of_subset hsub, card_powersetCard, card_powersetCard, card_univ,
      Fintype.card_fin, card_compl, Fintype.card_fin, hT] at h
    have e : n - (k - 1) = n - k + 1 := by omega
    rwa [e] at h
  · rintro ⟨M, hMH, hMc, hMd⟩
    have hsub2 : M.biUnion (fun e => e ∩ T) ⊆ T := by
      intro x hx
      obtain ⟨e, -, hxe⟩ := mem_biUnion.mp hx
      exact (mem_inter.mp hxe).2
    have hcard : (M.biUnion (fun e => e ∩ T)).card = ∑ e ∈ M, (e ∩ T).card :=
      card_biUnion (fun x hx y hy hxy =>
        (hMd hx hy hxy).mono inter_subset_left inter_subset_left)
    have hge : ∀ e ∈ M, 1 ≤ (e ∩ T).card := by
      intro e he
      have h1 := hMH he
      rw [mem_sdiff, mem_powersetCard, mem_powersetCard] at h1
      have hne : ¬ e ⊆ Tᶜ := fun hs => h1.2 ⟨hs, h1.1.2⟩
      obtain ⟨x, hxe, hxT⟩ := not_subset.mp hne
      have hx : x ∈ T := by simpa using hxT
      exact card_pos.mpr ⟨x, mem_inter.mpr ⟨hxe, hx⟩⟩
    have hsum : k ≤ ∑ e ∈ M, (e ∩ T).card := by
      calc k = ∑ e ∈ M, 1 := by simp [hMc]
        _ ≤ _ := sum_le_sum hge
    have h3 := card_le_card hsub2
    rw [hcard, hT] at h3
    omega

private theorem full_family_upper (n r k : ℕ) : f n r k ≤ n.choose r := by
  classical
  unfold f Hypergraph.extremalNumber
  apply Finset.sup_le
  intro H hH
  rw [@Finset.mem_filter _ (fun X : Finset (Finset (Fin n)) => ¬ X.HasHypergraphMatching k)
    (fun X => Classical.propDecidable (¬ X.HasHypergraphMatching k))] at hH
  exact (card_le_card (mem_powerset.mp hH.1)).trans_eq (by simp)

private theorem zero_for_one (n r : ℕ) : f n r 1 = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  unfold f Hypergraph.extremalNumber
  apply Finset.sup_le
  intro H hH
  by_contra! hPos
  obtain ⟨e, he⟩ := card_pos.mp hPos
  rw [@Finset.mem_filter _ (fun X : Finset (Finset (Fin n)) => ¬ X.HasHypergraphMatching 1)
    (fun X => Classical.propDecidable (¬ X.HasHypergraphMatching 1))] at hH
  exact hH.2 ⟨{e}, by simpa using he, by simp, by simp [Set.pairwise_singleton]⟩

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
  apply OMA.R_Erdos1020_erdos_1020_R3.Boundary.Shifting.f_le_forall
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

end OMA.R_Erdos1020_erdos_1020_R3.Boundary

namespace OMA.R_Erdos1020_erdos_1020_R3

namespace CrossoverTrace

open Finset OMA.R_Erdos1020_erdos_1020_R3.Boundary.Shifting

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

open Finset OMA.R_Erdos1020_erdos_1020_R3.Boundary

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
    OMA.R_Erdos1020_erdos_1020_R3.Boundary.clique_identity r 3 (by omega) (by decide)
  omega

end ProperTraceWeight

namespace StarDescent

open Finset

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


end StarDescent

namespace IntersectingStar

open Finset OMA.R_Erdos1020_erdos_1020_R3.Boundary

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

open Finset OMA.R_Erdos1020_erdos_1020_R3.Boundary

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


end PrimaryStar

namespace CliqueDeficit.Residual

private theorem choose_window (a d p : ℕ) :
    a.choose (p+1) + d*a.choose p ≤ (a+d).choose (p+1) ∧
      (a+d).choose (p+1) ≤ a.choose (p+1) + d*(a+d-1).choose p := by
  induction d with
  | zero => simp
  | succ d ih =>
    have step := Nat.choose_succ_succ' (a+d) p
    have mono := Nat.choose_le_choose p (show a ≤ a+d by omega)
    have last := Nat.mul_le_mul_left d (Nat.choose_le_choose p (show a+d-1 ≤ a+d by omega))
    rw [show a+(d+1)=a+d+1 by omega, Nat.add_one_sub_one, Nat.succ_mul, Nat.succ_mul]
    omega

private theorem one_over_rank (m u p : ℕ) (hm : 0 < m) (hu : (p+1)*u ≤ m) :
    m.choose p ≤ (p+1)*(m-u).choose p := by
  cases p with
  | zero => simp
  | succ j =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have room : u ≤ n+1 := by
      have := Nat.le_mul_of_pos_left u (by omega : 0 < j+1+1)
      omega
    have loss := (choose_window (n+1-u) u j).2
    rw [Nat.sub_add_cancel room, Nat.add_one_sub_one] at loss
    have cost := Nat.mul_le_mul_right (n.choose j) hu
    rw [Nat.add_one_mul_choose_eq, Nat.mul_assoc] at cost
    have scaled := Nat.mul_le_mul_left (j+1+1) loss
    rw [Nat.mul_add] at scaled
    nlinarith only [scaled, cost]

/-- At `N = r*t + b-1`, the residual clique dominates the residual star
if `r^2 b ≤ (r-1)t`. Here the full rank is written as `p+1`. -/
theorem residual_clique_dominates (p t b : ℕ) (hp : 0 < p) (ht : 0 < t) (hb : 0 < b)
    (narrow : (p+1)*(p+1)*b ≤ p*t) :
    let N := (p+1)*t+b-1
    N.choose (p+1) - (N-t+1).choose (p+1) ≤ ((p+1)*t-1).choose (p+1) := by
  let N := (p+1)*t+b-1
  let u := t-1
  let c := (p+1)*t-1
  have rt : 0 < (p+1)*t := Nat.mul_pos (Nat.succ_pos p) ht
  have base : c+b = N := by dsimp only [c, N]; omega
  have pos : 0 < N-1 := by
    have := Nat.mul_le_mul_left t (by omega : 2 ≤ p+1)
    rw [Nat.mul_comm t (p+1)] at this
    dsimp [N]; omega
  have hpred : u+1=t := by dsimp [u]; omega
  have ru : (p+1)*u ≤ N-1 := by
    have e : (p+1)*t = (p+1)*u + (p+1) := by rw [← hpred, Nat.mul_succ]
    dsimp [N]; omega
  have room : u ≤ N-1 := (Nat.le_mul_of_pos_left u (Nat.succ_pos p)).trans ru
  have rem : 0 < N-u := by omega
  have spare : (p+1)*(p+1)*b ≤ N-u := by
    have add : (p+1)*t = p*t+t := by ring
    dsimp only [N, u]; rw [add]; omega
  have surviving := one_over_rank (N-1) u p pos ru
  have e : N-1-u = N-u-1 := by omega
  rw [e] at surviving
  have iden := Nat.add_one_mul_choose_eq (N-u-1) p
  rw [Nat.sub_add_cancel (show 1 ≤ N-u by omega)] at iden
  have pays : b*(N-1).choose p ≤ (N-u).choose (p+1) := by
    apply Nat.le_of_mul_le_mul_left (c := p+1) _ (Nat.succ_pos p)
    calc
      (p+1)*(b*(N-1).choose p) ≤ (p+1)*(b*((p+1)*(N-u-1).choose p)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ surviving)
      _ = ((p+1)*(p+1)*b)*(N-u-1).choose p := by ring
      _ ≤ (N-u)*(N-u-1).choose p := Nat.mul_le_mul_right _ spare
      _ = _ := iden.trans (Nat.mul_comm _ _)
  have upper := (choose_window c b p).2
  rw [base] at upper
  change N.choose (p+1) - (N-t+1).choose (p+1) ≤ c.choose (p+1)
  have e : N-t+1 = N-u := by omega
  rw [e]
  omega

end CliqueDeficit.Residual

namespace TwoTail

private theorem choose_loss (a d p : ℕ) :
    (a+d).choose (p+1) ≤ a.choose (p+1) + d*(a+d-1).choose p := by
  induction d with
  | zero => simp
  | succ d ih =>
    have step := Nat.choose_succ_succ' (a+d) p
    have last := Nat.mul_le_mul_left d (Nat.choose_le_choose p (show a+d-1 ≤ a+d by omega))
    rw [show a+(d+1)=a+d+1 by omega, Nat.add_one_sub_one, Nat.succ_mul]
    omega

/-- The union bound for a random `p`-set to meet `v` prescribed vertices. -/
theorem deletion_loss (m v p : ℕ) (hv : v ≤ m) :
    m*m.choose p ≤ m*(m-v).choose p + v*p*m.choose p := by
  cases m with
  | zero => simp
  | succ n =>
    cases p with
    | zero => simp
    | succ p =>
      have h := choose_loss (n+1-v) v p
      rw [Nat.sub_add_cancel hv, Nat.add_one_sub_one] at h
      have scale := Nat.mul_le_mul_left (n+1) h
      have iden := Nat.add_one_mul_choose_eq n p
      have eq := congrArg (fun z : ℕ => v*z) iden
      nlinarith only [scale, eq]

end TwoTail

namespace PunctureMoments

private theorem survive (m v r a b : ℕ) (hm : 0 < m) (hv : v ≤ m)
    (scale : a*m+b*v*r ≤ b*m) :
    a*m.choose r ≤ b*(m-v).choose r := by
  have one := Nat.mul_le_mul_left b (TwoTail.deletion_loss m v r hv)
  have two := Nat.mul_le_mul_right (m.choose r) scale
  apply Nat.le_of_mul_le_mul_left (c := m) _ hm
  nlinarith only [one, two]

private theorem clique_density (p s : ℕ) (hp : 2 ≤ p) (hs : 4 ≤ s) :
    let r := p+1
    let N := r*(s-1)+1
    4*s*N.choose r ≤ (3*s+2)*(s-1)*(N.choose r-(N-2).choose r) := by
  let r := p+1
  let t := s-1
  let c := r*t-1
  have rt : 0 < r*t := Nat.mul_pos (by dsimp [r]; omega) (by dsimp [t]; omega)
  have e : c+1=r*t := Nat.sub_add_cancel rt
  have ep : p ≤ c+1 := by rw [e]; exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by dsimp [t]; omega))
  let z := c+1-p
  have zp : z+p=c+1 := Nat.sub_add_cancel ep
  let A := (c+2).choose r
  let a := c.choose p
  let b := (c+1).choose p
  have id1 : (c+2)*b = A*r := Nat.add_one_mul_choose_eq (c+1) p
  have id2 : a*(c+1) = b*z := Nat.choose_mul_succ_eq c p
  have id3 : r*((c+2)*t*(a+b)) = r*((c+1+z)*A) := by
    calc r*((c+2)*t*(a+b)) = (c+2)*(a*(c+1)+b*(c+1)) := by rw [e]; ring
         _ = (c+2)*(b*z+b*(c+1)) := by rw [id2]
         _ = ((c+2)*b)*(c+1+z) := by ring
         _ = _ := by rw [id1]; ring
  have id := Nat.eq_of_mul_eq_mul_left (show 0 < r by dsimp [r]; omega) id3
  have enough : 3*(c+2) ≤ 2*(c+1+z) := by
    have bound := Nat.mul_le_mul_left r (show 3 ≤ t by dsimp [t]; omega)
    rw [← e] at bound
    dsimp [r] at bound
    omega
  have help := Nat.mul_le_mul_right A enough
  have ratio : 3*A ≤ 2*t*(a+b) := by
    apply Nat.le_of_mul_le_mul_left (c := c+2) _ (by omega)
    nlinarith only [id, help]
  have pascal : A=c.choose r+(a+b) := by
    dsimp [A, a, b, r]
    rw [Nat.choose_succ_succ' (c+1) p, Nat.choose_succ_succ' c p]
    omega
  have N : r*(s-1)+1=c+2 := by change r*t+1=_; rw [← e]
  change 4*s*(r*(s-1)+1).choose r ≤ (3*s+2)*(s-1)*((r*(s-1)+1).choose r-((r*(s-1)+1)-2).choose r)
  rw [N, Nat.add_sub_cancel]
  change 4*s*A ≤ (3*s+2)*t*(A-c.choose r)
  have loss : A-c.choose r=a+b := by omega
  rw [loss]
  have source := Nat.mul_le_mul_left (4*s) ratio
  have compare := Nat.mul_le_mul_right (t*(a+b)) (show 8*s ≤ 3*(3*s+2) by omega)
  nlinarith only [source, compare]

private theorem star_density_small (r s : ℕ) (hr : 3 ≤ r) (hs : 4 ≤ s) (narrow : s ≤ 2*r+3) :
    let N := r*(s-1)+1
    4*s*N.choose r ≤ (3*s+2)*(s-1)*(N-(s-2)).choose r := by
  let N := r*(s-1)+1
  change 4*s*N.choose r ≤ (3*s+2)*(s-1)*(N-(s-2)).choose r
  by_cases four : s=4
  · subst s
    have n : N=3*r+1 := by dsimp [N]; ring
    have one := survive N 1 r 2 3 (by omega) (by omega) (by omega)
    have two := survive (N-1) 1 r 2 3 (by omega) (by omega) (by omega)
    change 16*N.choose r ≤ 42*(N-2).choose r
    rw [show N-1-1=N-2 by omega] at two
    omega
  by_cases five : s=5
  · subst s
    have n : N=4*r+1 := by dsimp [N]; ring
    have one := survive N 1 r 3 4 (by omega) (by omega) (by omega)
    have two := survive (N-1) 2 r 1 2 (by omega) (by omega) (by omega)
    change 20*N.choose r ≤ 68*(N-3).choose r
    rw [show N-1-2=N-3 by omega] at two
    omega
  have six : 6 ≤ s := by omega
  let u := (s-1)/2
  let v := s-2-u
  have ucap : u ≤ r+1 := by dsimp [u]; omega
  have u2 : 2*u ≤ s-1 := by dsimp [u]; omega
  have v2 : 2*v ≤ s-2 := by dsimp [v, u]; omega
  have eq : (s-2)*r+r=N-1 := by
    dsimp only [N]
    rw [Nat.add_one_sub_one, show s-1=s-2+1 by omega, Nat.mul_succ, Nat.mul_comm (s-2) r]
  have a := Nat.mul_le_mul_right r u2
  have b := Nat.mul_le_mul_right r v2
  have n : (s-1)*r+1=N := by dsimp [N]; rw [Nat.mul_comm]
  have one := survive N u r 1 2 (by omega) (by omega)
    (by nlinarith only [a, n, Nat.zero_le N])
  have step : 2*v*r ≤ N-u := by omega
  have positive := Nat.le_mul_of_pos_right (s-1) (by omega : 0 < r)
  have two := survive (N-u) v r 1 2 (by omega) (by
    have := Nat.le_mul_of_pos_right (2*v) (by omega : 0 < r); omega) (by omega)
  rw [show N-u-v=N-(s-2) by dsimp [v]; omega] at two
  have surv : N.choose r ≤ 4*(N-(s-2)).choose r := by omega
  have coeff : 16*s ≤ (3*s+2)*(s-1) := by
    obtain ⟨w, rfl⟩ : ∃ w, s=w+6 := ⟨s-6, by omega⟩
    rw [show w+6-1=w+5 by omega]
    nlinarith only [Nat.zero_le w, Nat.zero_le (w*w)]
  have lhs := Nat.mul_le_mul_left (4*s) surv
  have rhs := Nat.mul_le_mul_right ((N-(s-2)).choose r) coeff
  nlinarith only [lhs, rhs]

/-- Either possible EMC construction leaves the density needed by two-row
averaging. Thus the ordinary smaller instance is the sole extremal input. -/
theorem density_of_emc (p s : ℕ) (hp : 2 ≤ p) (hs : 4 ≤ s)
    (emc : let r := p+1
      let t := s-1
      let N := r*t+1
      Erdos1020.f N r t ≤ max ((r*t-1).choose r) (N.choose r-(N-t+1).choose r)) :
    let N := (p+1)*(s-1)+1
    4*s*N.choose (p+1) ≤ (3*s+2)*(s-1)*(N.choose (p+1)-Erdos1020.f N (p+1) (s-1)) := by
  let r := p+1
  let t := s-1
  let N := r*t+1
  have rt : 0 < r*t := Nat.mul_pos (by dsimp [r]; omega) (by dsimp [t]; omega)
  have nt : t ≤ N := (Nat.le_mul_of_pos_left t (show 0 < r by dsimp [r]; omega)).trans (Nat.le_succ _)
  have c : r*t-1=N-2 := by dsimp [N]; omega
  have v : N-t+1=N-(s-2) := by dsimp [t] at nt ⊢; omega
  change Erdos1020.f N r t ≤ max ((r*t-1).choose r) (N.choose r-(N-t+1).choose r) at emc
  change 4*s*N.choose r ≤ (3*s+2)*t*(N.choose r-Erdos1020.f N r t)
  have clique : 4*s*N.choose r ≤ (3*s+2)*t*(N.choose r-(N-2).choose r) := clique_density p s hp hs
  by_cases narrow : s ≤ 2*r+3
  · have star := star_density_small r s (by dsimp [r]; omega) hs narrow
    change 4*s*N.choose r ≤ (3*s+2)*t*(N-(s-2)).choose r at star
    rw [c, v] at emc
    rcases le_max_iff.mp emc with small | small
    · exact clique.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left small _))
    · exact star.trans (Nat.mul_le_mul_left _ (by
        have mono := Nat.choose_le_choose r (Nat.sub_le N (s-2))
        omega))
  · have big : r*r*2 ≤ p*t := by
      have h := Nat.mul_le_mul_left p (show 2*r+3 ≤ t by dsimp [t]; omega)
      dsimp [r] at h ⊢
      nlinarith only [h, hp]
    have dom := OMA.R_Erdos1020_erdos_1020_R3.CliqueDeficit.Residual.residual_clique_dominates p t 2 (by omega) (by dsimp [t]; omega)
      (by omega) (by simpa [r] using big)
    have u : (p+1)*t+2-1=N := by simp [N, r]
    rw [u] at dom
    rw [max_eq_left dom, c] at emc
    exact clique.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left emc _))

end PunctureMoments

namespace PunctureMoments

open Finset OMA.R_Erdos1020_erdos_1020_R3.Boundary

private theorem local_perm {α : Type*} [Fintype α] [DecidableEq α] (S A B : Finset α)
    (ha : A ⊆ S) (hb : B ⊆ S) (same : A.card=B.card) :
    ∃ σ : Equiv.Perm α, A.map σ.toEmbedding=B ∧ ∀ x ∉ S, σ x=x := by
  classical
  let A' := A.subtype (· ∈ S)
  let B' := B.subtype (· ∈ S)
  have hc : A'.card=B'.card := by
    simpa [A', B', card_subtype, filter_true_of_mem (fun _ hx => ha hx),
      filter_true_of_mem (fun _ hx => hb hx)] using same
  obtain ⟨τ, ht⟩ := D_exists_perm A' B' hc
  let σ := Equiv.Perm.ofSubtype τ
  refine ⟨σ, eq_of_subset_of_card_le ?_ (by rw [card_map, same]), ?_⟩
  · intro x h
    obtain ⟨a, ain, rfl⟩ := mem_map.mp h
    let a' : ↥S := ⟨a, ha ain⟩
    have h' : τ a' ∈ B' := ht ▸ (mem_map.mpr ⟨a', mem_subtype.mpr ain, rfl⟩ :
      τ a' ∈ A'.map τ.toEmbedding)
    simpa [σ, Equiv.Perm.ofSubtype_apply_of_mem τ (ha ain), a'] using (mem_subtype.mp h')
  · exact fun _ hx => Equiv.Perm.ofSubtype_apply_of_not_mem τ hx

/-- Under any restriction invariant under permutations of the available
vertices, a fixed full cell is uniform on those vertices. -/
theorem conditional_cell {α : Type*} [Fintype α] [DecidableEq α]
    (S E : Finset α) (r u d : ℕ) (he : E ∈ S.powersetCard r)
    (F : Finset (Equiv.Perm α)) (H : Finset (Finset α))
    (closed : ∀ π ∈ F, ∀ σ : Equiv.Perm α, (∀ x ∉ S, σ x=x) → σ.trans π ∈ F)
    (den : ∀ π ∈ F, u*S.card.choose r ≤ d*((S.powersetCard r).filter
      (fun B => B.map π.toEmbedding ∉ H)).card) :
    u*F.card ≤ d*(F.filter (fun π => E.map π.toEmbedding ∉ H)).card := by
  classical
  let n (B : Finset α) := (F.filter (fun π => B.map π.toEmbedding ∉ H)).card
  have eq (B) (hb : B ∈ S.powersetCard r) : n B = n E := by
    obtain ⟨σ, moves, fix⟩ := local_perm S E B (mem_powersetCard.mp he).1
      (mem_powersetCard.mp hb).1 ((mem_powersetCard.mp he).2.trans (mem_powersetCard.mp hb).2.symm)
    have back : ∀ x ∉ S, σ.symm x=x := by
      intro x hx
      apply σ.injective
      rw [σ.apply_symm_apply, fix x hx]
    have step (π : Equiv.Perm α) : E.map (σ.trans π).toEmbedding = B.map π.toEmbedding := by
      rw [← moves, map_map]; rfl
    apply card_bij (fun π _ => σ.trans π)
    · intro π h
      exact mem_filter.mpr ⟨closed π (mem_filter.mp h).1 σ fix, by
        rw [step]; exact (mem_filter.mp h).2⟩
    · intro π _ τ _ h
      ext x
      have z := congrArg (fun f : Equiv.Perm α => f (σ.symm x)) h
      simpa using z
    · intro π h
      have cancel : σ.trans (σ.symm.trans π)=π := by ext x; simp
      refine ⟨σ.symm.trans π, mem_filter.mpr ⟨closed π (mem_filter.mp h).1 _ back, ?_⟩, cancel⟩
      rw [← step, cancel]
      exact (mem_filter.mp h).2
  have total := sum_le_sum (s := F) (fun π h => den π h)
  rw [sum_const, smul_eq_mul, ← mul_sum] at total
  have count : (∑ π ∈ F, ((S.powersetCard r).filter (fun B => B.map π.toEmbedding ∉ H)).card) =
      S.card.choose r * n E := by
    simp_rw [card_filter]
    rw [sum_comm]
    calc
      _ = ∑ B ∈ S.powersetCard r, n B := sum_congr rfl (fun B _ => (card_filter _ _).symm)
      _ = ∑ _B ∈ S.powersetCard r, n E := sum_congr rfl eq
      _ = _ := by simp
  rw [count] at total
  have pos : 0 < S.card.choose r := Nat.choose_pos (by
    rw [← (mem_powersetCard.mp he).2]; exact card_le_card (mem_powersetCard.mp he).1)
  apply Nat.le_of_mul_le_mul_left (c := S.card.choose r) _ pos
  change _ ≤ _*(d*n E)
  nlinarith only [total]

open scoped Classical

private noncomputable def hits {α I : Type*} [DecidableEq α] [Fintype I] (R : I → Finset α)
    (H : Finset (Finset α)) (π : Equiv.Perm α) : Finset I :=
  univ.filter (fun i => (R i).map π.toEmbedding ∈ H)

private noncomputable def holes {α I : Type*} [DecidableEq α] [Fintype I] (C : I → Finset α)
    (H : Finset (Finset α)) (π : Equiv.Perm α) : Finset I :=
  univ.filter (fun i => (C i).map π.toEmbedding ∉ H)

private theorem moment_sum {α : Type*} [Fintype α] [DecidableEq α] (p s : ℕ) (hs : 2 ≤ s)
    (R : Fin (s+1) → Finset α) (X : Fin s → α) (H : Finset (Finset α))
    (rank : ∀ i, (R i).card=p) (apart : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (fresh : ∀ i j, X j ∉ R i)
    (C : Fin (s+1) × Fin s → Finset α) (hc : ∀ ij, C ij=insert (X ij.2) (R ij.1))
    (top : ∀ π, (hits R H π).card ≤ 2)
    (one : ∀ π, (hits R H π).Nonempty → s ≤ (holes C H π).card)
    (den : ∀ (π : Equiv.Perm α) (a b : Fin (s+1)), a ≠ b → a ∈ hits R H π → b ∈ hits R H π →
      let S := (univ : Finset α) \ (R a ∪ R b)
      4*s*S.card.choose (p+1) ≤ (3*s+2)*(s-1)*((S.powersetCard (p+1)).filter
        (fun E => E.map π.toEmbedding ∉ H)).card) :
    2*s*s*(∑ π : Equiv.Perm α, (hits R H π).card) ≤ (3*s+2)*∑ π : Equiv.Perm α, (holes C H π).card := by
  classical
  let family (J : Finset (Fin (s+1))) := univ.filter (fun π : Equiv.Perm α => hits R H π=J)
  have fiber (J : Finset (Fin (s+1))) :
      (∑ π ∈ family J, 2*s*s*(hits R H π).card) ≤ ∑ π ∈ family J, (3*s+2)*(holes C H π).card := by
    by_cases two : J.card=2
    · obtain ⟨a, b, ne, pair⟩ := card_eq_two.mp two
      let S := (univ : Finset α) \ (R a ∪ R b)
      let F := family J
      have closed (π) (hπ : π ∈ F) (σ : Equiv.Perm α) (fix : ∀ x ∉ S, σ x=x) : σ.trans π ∈ F := by
        apply mem_filter.mpr
        refine ⟨mem_univ _, (eq_of_subset_of_card_le ?_ ((top _).trans two.ge)).symm⟩
        intro i hi
        have ab : i=a ∨ i=b := by simpa [pair] using hi
        have stable : (R i).map σ.toEmbedding = R i := by
          apply eq_of_subset_of_card_le _ (by rw [card_map])
          intro x hx
          obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
          have out : y ∉ S := by
            intro h
            apply (mem_sdiff.mp h).2
            rcases ab with rfl | rfl
            · exact mem_union_left _ hy
            · exact mem_union_right _ hy
          simpa [fix y out] using hy
        have old : i ∈ hits R H π := (mem_filter.mp hπ).2 ▸ hi
        apply mem_filter.mpr
        refine ⟨mem_univ _, ?_⟩
        have e : (R i).map (σ.trans π).toEmbedding = ((R i).map σ.toEmbedding).map π.toEmbedding := by
          rw [map_map]; rfl
        rw [e, stable]
        exact (mem_filter.mp old).2
      let cells := ((univ : Finset (Fin (s+1))) \ J) ×ˢ (univ : Finset (Fin s))
      have cell_size : cells.card=(s-1)*s := by
        simp [cells, card_sdiff_of_subset (subset_univ J), two]
      have each (ij) (member : ij ∈ cells) :
          4*s*F.card ≤ (3*s+2)*(s-1)*(F.filter (fun π => (C ij).map π.toEmbedding ∉ H)).card := by
        have outside := (mem_sdiff.mp (mem_product.mp member).1).2
        have ia : ij.1 ≠ a := fun h => outside (by simp [h, pair])
        have ib : ij.1 ≠ b := fun h => outside (by simp [h, pair])
        have hsub : C ij ⊆ S := by
          intro y hy
          refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
          rw [hc] at hy
          rcases mem_insert.mp hy with rfl | hR
          · exact fun h => (mem_union.mp h).elim (fresh a _) (fresh b _)
          · exact fun h => (mem_union.mp h).elim (disjoint_left.mp (apart _ _ ia) hR)
              (disjoint_left.mp (apart _ _ ib) hR)
        have hcard : (C ij).card=p+1 := by rw [hc, card_insert_of_notMem (fresh _ _), rank]
        apply conditional_cell S (C ij) (p+1) (4*s) ((3*s+2)*(s-1))
          (mem_powersetCard.mpr ⟨hsub, hcard⟩) F H closed
        intro π hπ
        have eq := (mem_filter.mp hπ).2
        exact den π a b ne (by rw [eq, pair]; simp) (by rw [eq, pair]; simp)
      have work := sum_le_sum (s := cells) each
      rw [sum_const, smul_eq_mul, cell_size, ← mul_sum] at work
      have sumle : (∑ ij ∈ cells, (F.filter (fun π => (C ij).map π.toEmbedding ∉ H)).card) ≤
          ∑ π ∈ F, (holes C H π).card := by
        simp_rw [card_filter]
        rw [sum_comm]
        apply sum_le_sum
        intro π _
        simpa [holes, card_filter] using sum_le_sum_of_subset_of_nonneg (subset_univ cells)
          (f := fun ij => if (C ij).map π.toEmbedding ∉ H then 1 else 0) (fun _ _ _ => Nat.zero_le _)
      have w := work.trans (Nat.mul_le_mul_left _ sumle)
      have cpos : 0 < s-1 := by omega
      have rsum : (∑ π ∈ family J, 2*s*s*(hits R H π).card)= F.card*(4*s*s) := by
        calc _ = ∑ _π ∈ F, 4*s*s := sum_congr rfl (fun π h => by rw [(mem_filter.mp h).2, two]; ring)
             _ = _ := by simp
      rw [rsum, ← mul_sum]
      apply Nat.le_of_mul_le_mul_left (c := s-1) _ cpos
      change _ ≤ (s-1)*((3*s+2)*∑ π ∈ F, (holes C H π).card)
      nlinarith only [w]
    · apply sum_le_sum
      intro π hπ
      have eq : hits R H π=J := (mem_filter.mp hπ).2
      have cap := top π
      have h : (hits R H π).card=0 ∨ (hits R H π).card=1 := by rw [eq] at cap ⊢; omega
      rcases h with h | h
      · simp [h]
      · have w := one π (card_pos.mp (by omega))
        rw [h, Nat.mul_one]
        have lhs := Nat.mul_le_mul_left (2*s) w
        have rhs := Nat.mul_le_mul_right (holes C H π).card (show 2*s ≤ 3*s+2 by omega)
        exact lhs.trans rhs
  have h := sum_le_sum (s := (univ : Finset (Finset (Fin (s+1))))) (fun J _ => fiber J)
  have eqsum (f : Equiv.Perm α → ℕ) :
      (∑ J, ∑ π ∈ family J, f π) = ∑ π, f π :=
    sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _
  rw [eqsum, eqsum, ← mul_sum, ← mul_sum] at h
  exact h

private theorem f_on_subset {α : Type*} [DecidableEq α] (S : Finset α)
    (H : Finset (Finset α)) (r t : ℕ)
    (free : ¬ ((S.powersetCard r).filter (· ∈ H)).HasHypergraphMatching t) :
    ((S.powersetCard r).filter (· ∈ H)).card ≤ Erdos1020.f S.card r t := by
  classical
  let iso : Fin S.card ≃ ↥S := Fintype.equivOfCardEq (by simp)
  let e : Fin S.card ↪ α := iso.toEmbedding.trans (Function.Embedding.subtype _)
  let lift := (mapEmbedding e).toEmbedding
  have eqS : (univ : Finset (Fin S.card)).map e = S := by
    ext x
    constructor
    · intro h
      obtain ⟨i, _, rfl⟩ := mem_map.mp h
      exact (iso i).property
    · intro h
      obtain ⟨i, hi⟩ := iso.surjective (⟨x, h⟩ : ↥S)
      exact mem_map.mpr ⟨i, mem_univ _, congrArg Subtype.val hi⟩
  let G := (univ.powersetCard r).filter (fun A => lift A ∈ H)
  have eqG : G.map lift = (S.powersetCard r).filter (· ∈ H) := by
    calc G.map lift = (((univ : Finset (Fin S.card)).map e).powersetCard r).filter (· ∈ H) := by
           rw [powersetCard_map, filter_map]; rfl
         _ = _ := congrArg (fun U : Finset α => (U.powersetCard r).filter (· ∈ H)) eqS
  rw [← eqG, card_map]
  apply le_f G (filter_subset _ _)
  rintro ⟨M, sub, card, hd⟩
  apply free
  refine ⟨M.map lift, eqG ▸ map_subset_map.mpr sub, (card_map _).trans card, ?_⟩
  intro A ha B hb hne
  obtain ⟨i, hi, rfl⟩ := mem_map.mp ha
  obtain ⟨j, hj, rfl⟩ := mem_map.mp hb
  exact (disjoint_map e).mpr (hd hi hj (fun h => hne (congrArg lift h)))

private theorem after_pair {α : Type*} [Fintype α] [DecidableEq α] (p s : ℕ)
    (hs : 2 ≤ s) (size : Fintype.card α = (p+1)*(s+1)-1)
    (A B : Finset α) (ha : A.card=p) (hb : B.card=p) (hne : A ≠ B) (sep : Disjoint A B)
    (H : Finset (Finset α)) (free : ¬ H.HasHypergraphMatching (s+1)) (π : Equiv.Perm α)
    (hA : A.map π.toEmbedding ∈ H) (hB : B.map π.toEmbedding ∈ H)
    (assumed : let N := (p+1)*(s-1)+1
      4*s*N.choose (p+1) ≤ (3*s+2)*(s-1)*(N.choose (p+1)-Erdos1020.f N (p+1) (s-1))) :
    let S := (univ : Finset α) \ (A ∪ B)
    4*s*S.card.choose (p+1) ≤ (3*s+2)*(s-1)*((S.powersetCard (p+1)).filter
      (fun E => E.map π.toEmbedding ∉ H)).card := by
  classical
  let S := (univ : Finset α) \ (A ∪ B)
  let U := S.map π.toEmbedding
  let M := ({A, B} : Finset (Finset α)).map (mapEmbedding π.toEmbedding).toEmbedding
  have subM : M ⊆ H := by
    intro E he
    obtain ⟨c, hc, rfl⟩ := mem_map.mp he
    rcases mem_insert.mp hc with ae | be
    · simpa [ae] using hA
    · simpa [mem_singleton.mp be] using hB
  have mcard : M.card=2 := by simp [M, hne]
  have mPair : (M : Set (Finset α)).Pairwise Disjoint := by
    intro E he F hf ne
    obtain ⟨e, he', rfl⟩ := mem_map.mp he
    obtain ⟨f, hf', rfl⟩ := mem_map.mp hf
    simp only [mem_insert, mem_singleton] at he' hf'
    rcases he' with rfl | rfl <;> rcases hf' with rfl | rfl
    · exact (ne rfl).elim
    · exact (disjoint_map _).mpr sep
    · exact (disjoint_map _).mpr sep.symm
    · exact (ne rfl).elim
  let F := (U.powersetCard (p+1)).filter (· ∈ H)
  have sepM (E) (he : E ∈ M) (F') (hf : F' ∈ F) : Disjoint E F' := by
    obtain ⟨e, he', rfl⟩ := mem_map.mp he
    apply Disjoint.mono_right (mem_powersetCard.mp (mem_filter.mp hf).1).1
    apply (disjoint_map π.toEmbedding).mpr
    apply disjoint_left.mpr
    intro a he hS
    apply (mem_sdiff.mp hS).2
    rcases mem_insert.mp he' with eq | eq
    · exact mem_union_left _ (eq ▸ he)
    · exact mem_union_right _ ((mem_singleton.mp eq) ▸ he)
  have nf : ¬ F.HasHypergraphMatching (s-1) := by
    rintro ⟨J, subJ, jc, jd⟩
    have d : Disjoint M J := by
      apply disjoint_left.mpr
      intro E he hj
      have d := sepM E he E (subJ hj)
      have full := (mem_powersetCard.mp (mem_filter.mp (subJ hj)).1).2
      rw [disjoint_self_iff_empty] at d
      rw [d, card_empty] at full
      omega
    apply free
    refine ⟨M ∪ J, union_subset subM (fun _ h => (mem_filter.mp (subJ h)).2), ?_, ?_⟩
    · rw [card_union_of_disjoint d, mcard, jc]; omega
    · intro E he F' hf ne
      rcases mem_union.mp he with em | ej <;> rcases mem_union.mp hf with fm | fj
      · exact mPair em fm ne
      · exact sepM E em F' (subJ fj)
      · exact (sepM F' fm E (subJ ej)).symm
      · exact jd ej fj ne
  have ssize : S.card = (p+1)*(s-1)+1 := by
    change (univ \ (A ∪ B)).card = _
    rw [card_sdiff_of_subset (subset_univ _), card_univ, size, card_union_of_disjoint sep, ha, hb]
    have eq : s+1=s-1+2 := by omega
    rw [eq, Nat.mul_add]
    omega
  have us : U.card=S.card := card_map _
  have mx := f_on_subset U H (p+1) (s-1) nf
  have proj : ((S.powersetCard (p+1)).filter (fun E => E.map π.toEmbedding ∈ H)).card = F.card := by
    dsimp only [F, U]
    rw [powersetCard_map, filter_map, card_map]
    rfl
  have sum := card_filter_add_card_filter_not (s := S.powersetCard (p+1))
    (fun E => E.map π.toEmbedding ∈ H)
  rw [proj, card_powersetCard] at sum
  change F.card ≤ Erdos1020.f U.card (p+1) (s-1) at mx
  rw [us, ssize] at mx
  rw [ssize] at sum
  dsimp only at assumed
  change 4*s*S.card.choose (p+1) ≤ _
  rw [ssize]
  apply assumed.trans
  apply Nat.mul_le_mul_left
  change _ ≤ ((S.powersetCard (p+1)).filter (fun E => E.map π.toEmbedding ∉ H)).card
  omega

private theorem average_hits {α I : Type*} [Fintype α] [DecidableEq α] [Fintype I]
    (B : I → Finset α) (r : ℕ) (rank : ∀ i, (B i).card=r)
    (F : Finset (Finset α)) (uniform : ∀ A ∈ F, A.card=r) :
    (∑ π : Equiv.Perm α, (hits B F π).card)*(Fintype.card α).choose r =
      Fintype.card I*F.card*(Fintype.card α).factorial := by
  classical
  simp only [hits, card_filter]
  rw [sum_comm, sum_mul]
  have term (i) : (∑ π : Equiv.Perm α, if (B i).map π.toEmbedding ∈ F then 1 else 0)*
      (Fintype.card α).choose r = F.card*(Fintype.card α).factorial := by
    let c := (univ.filter (fun π : Equiv.Perm α => (B i).map π.toEmbedding = B i)).card
    have pos := Nat.choose_pos ((rank i) ▸ card_le_univ (B i))
    have eq := D_cnt_mul (B i) (B i) r (rank _) (rank _)
    change c*_=_ at eq
    rw [← card_filter, D_cnt_family (B i) F c]
    · rw [Nat.mul_assoc, eq]
    · intro A ha
      apply Nat.eq_of_mul_eq_mul_right pos
      exact (D_cnt_mul (B i) A r (rank _) (uniform A ha)).trans eq.symm
  simp_rw [term]
  simp [Nat.mul_assoc]

/-- The stronger charge from disjoint pairs, given a residual missing-density
bound on the ordinary uniform extremal number. -/
theorem pair_charge {α : Type*} [Fintype α] [DecidableEq α] (p s : ℕ)
    (hp : 0 < p) (hs : 2 ≤ s) (size : Fintype.card α=(p+1)*(s+1)-1)
    (H : Finset (Finset α)) (free : ¬ H.HasHypergraphMatching (s+1))
    (noThree : ¬ (H.filter (fun A => A.card=p)).HasHypergraphMatching 3)
    (assumed : let N := (p+1)*(s-1)+1
      4*s*N.choose (p+1) ≤ (3*s+2)*(s-1)*(N.choose (p+1)-Erdos1020.f N (p+1) (s-1))) :
    2*s*s*(H.filter (fun A => A.card=p)).card ≤
      (3*s+2)*((univ : Finset α).powersetCard (p+1) \ H).card := by
  classical
  let _ : NeZero s := ⟨by omega⟩
  let iso : (Fin (s+1) × Fin p ⊕ Fin s) ≃ α := Fintype.equivOfCardEq (by
    simp [size, Nat.mul_add, Nat.mul_comm]; omega)
  let R (i : Fin (s+1)) := (univ : Finset (Fin p)).image (fun j => iso (Sum.inl (i,j)))
  let X (j : Fin s) := iso (Sum.inr j)
  have rank (i : Fin (s+1)) : (R i).card=p := by
    have inj : Function.Injective (fun j : Fin p => iso (Sum.inl (i,j))) :=
      fun _ _ h => (Prod.mk.inj (Sum.inl.inj (iso.injective h))).2
    simp [R, card_image_of_injective _ inj]
  have xin : Function.Injective X := fun _ _ h => Sum.inr.inj (iso.injective h)
  have apart (i j : Fin (s+1)) (hne : i ≠ j) : Disjoint (R i) (R j) := by
    apply disjoint_left.mpr
    intro _ ha hb
    obtain ⟨a, _, rfl⟩ := mem_image.mp ha
    obtain ⟨b, _, eq⟩ := mem_image.mp hb
    exact hne (Prod.mk.inj (Sum.inl.inj (iso.injective eq))).1.symm
  have fresh (i : Fin (s+1)) (j : Fin s) : X j ∉ R i := by
    intro h
    obtain ⟨a, _, eq⟩ := mem_image.mp h
    cases iso.injective eq
  have ri : Function.Injective R := by
    intro i j eq
    by_contra ne
    have h := apart i j ne
    rw [eq, disjoint_self_iff_empty] at h
    have := rank j
    rw [h, card_empty] at this
    omega
  let C (ij : Fin (s+1) × Fin s) := insert (X ij.2) (R ij.1)
  have csize (ij) : (C ij).card=p+1 := by dsimp [C]; rw [card_insert_of_notMem (fresh _ _), rank]
  have point (π : Equiv.Perm α) : (hits R H π).card ≤ 2 := by
    by_contra! big
    obtain ⟨J, sub, card⟩ := exists_subset_card_eq (s := hits R H π) (n := 3) big
    let g i := (R i).map π.toEmbedding
    have gi : Function.Injective g := (map_injective _).comp ri
    apply noThree
    refine ⟨J.image g, image_subset_iff.mpr (fun i hi => mem_filter.mpr ⟨(mem_filter.mp (sub hi)).2,
      (card_map _).trans (rank _)⟩), by rw [card_image_of_injective _ gi, card], ?_⟩
    intro A ha B hb hne
    obtain ⟨a, _, rfl⟩ := mem_image.mp ha
    obtain ⟨b, _, rfl⟩ := mem_image.mp hb
    exact (disjoint_map _).mpr (apart a b (fun h => hne (congrArg g h)))
  have one (π : Equiv.Perm α) (nz : (hits R H π).Nonempty) : s ≤ (holes C H π).card := by
    obtain ⟨i, hi⟩ := nz
    have h := OMA.R_Erdos1020_erdos_1020_R3.CliqueDeficit.RowCharge.board_deficit H free
      (fun i => (R i).map π.toEmbedding) (fun j => π (X j)) (π.injective.comp xin)
      (fun i j ne => (disjoint_map _).mpr (apart i j ne)) (fun i j => by simpa using fresh i j)
      i (mem_filter.mp hi).2
    simpa [holes, C] using h
  have moment := moment_sum p s hs R X H rank apart fresh C (fun _ => rfl) point one
    (fun π i j ne hi hj => after_pair p s hs size (R i) (R j) (rank _) (rank _) (ri.ne ne)
      (apart i j ne) H free π (mem_filter.mp hi).2 (mem_filter.mp hj).2 assumed)
  let P := H.filter (fun A => A.card=p)
  let D := (univ : Finset α).powersetCard (p+1) \ H
  have hP (π : Equiv.Perm α) : hits R P π=hits R H π := by ext i; simp [hits, P, rank]
  have hD (π : Equiv.Perm α) : hits C D π=holes C H π := by ext i; simp [hits, holes, D, csize]
  have aP := average_hits R p rank P (fun A h => (mem_filter.mp h).2)
  have aD := average_hits C (p+1) csize D (fun A h => (mem_powersetCard.mp (mem_sdiff.mp h).1).2)
  simp_rw [hP] at aP
  simp_rw [hD] at aD
  simp only [Fintype.card_fin, Fintype.card_prod] at aP aD
  have ratio : (Fintype.card α).choose (p+1)=s*(Fintype.card α).choose p := by
    simpa [size] using clique_identity (p+1) (s+1) (by omega) (by omega)
  rw [ratio] at aD
  have h := Nat.mul_le_mul_right (s*(Fintype.card α).choose p) moment
  have l := congrArg (fun z : ℕ => 2*s*s*s*z) aP
  have r := congrArg (fun z : ℕ => (3*s+2)*z) aD
  let scale := (s+1)*s*(Fintype.card α).factorial
  have pos : 0 < scale := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.factorial_pos _)
  apply Nat.le_of_mul_le_mul_left (c := scale) _ pos
  change scale*(2*s*s*P.card) ≤ scale*((3*s+2)*D.card)
  dsimp only [scale]; nlinarith only [h, l, r]

/-- Weighted growth with the finite geometric constant at the last clique point. -/
theorem tail_weight (p s q : ℕ) (hs : 2 ≤ s) (tail : 2*q ≤ s) (a : ℕ → ℕ)
    (grow : ∀ j, j < p → s*a j ≤ a (j+1)) :
    (3*s+2)*(∑ j ∈ range (p+1), a j*q.choose (p+1-j)) ≤ 2*s*s*a p := by
  let w j := a j*q.choose (p+1-j)
  have step (j) (hj : j < p) : 4*s*w j ≤ (s-2)*w (j+1) := by
    let d := p-j
    have hd : 1 ≤ d := by dsimp [d]; omega
    have mul := Nat.mul_le_mul_left (q.choose (d+1)) (show 2 ≤ d+1 by omega)
    have iden := Nat.choose_succ_right_eq q d
    have num := Nat.mul_le_mul_right (q.choose d) (show 2*(q-d) ≤ s-2 by omega)
    have ratio : 4*q.choose (d+1) ≤ (s-2)*q.choose d := by nlinarith only [mul, iden, num]
    change 4*s*(a j*q.choose (p+1-j)) ≤ (s-2)*(a (j+1)*q.choose (p+1-(j+1)))
    rw [show p+1-j=d+1 by dsimp [d]; omega, show p+1-(j+1)=d by dsimp [d]; omega]
    calc 4*s*(a j*q.choose (d+1)) = s*a j*(4*q.choose (d+1)) := by ring
         _ ≤ a (j+1)*((s-2)*q.choose d) := Nat.mul_le_mul (grow j hj) ratio
         _ = _ := by ring
  have prev (z : ℕ) (hz : z ≤ p) : (3*s+2)*(∑ j ∈ range z, w j) ≤ (s-2)*w z := by
    induction z with
    | zero => simp
    | succ z ih =>
      have h := ih (by omega)
      have k := step z (by omega)
      have iden := congrArg (fun n : ℕ => n*w z) (Nat.sub_add_cancel hs)
      rw [sum_range_succ, Nat.mul_add]
      nlinarith only [h, k, iden]
  change (3*s+2)*(∑ j ∈ range (p+1), w j) ≤ _
  rw [sum_range_succ, Nat.mul_add]
  have h := prev p le_rfl
  have last : w p=a p*q := by simp [w]
  rw [last] at h ⊢
  have eq := congrArg (fun n : ℕ => n*(a p*q)) (Nat.sub_add_cancel hs)
  have max := Nat.mul_le_mul_right (2*s*a p) tail
  nlinarith only [h, eq, max]

/-- At most two disjoint punctures suffice to pay every proper layer at the
clique endpoint, assuming only the usual EMC maximum at the smaller two-tail
instance. In particular the smaller extremizer is allowed to be a star. -/
theorem no_three_pays {α : Type*} [Fintype α] [DecidableEq α] (p s q : ℕ)
    (hp : 2 ≤ p) (hs : 4 ≤ s) (tail : 2*q ≤ s) (size : Fintype.card α=(p+1)*(s+1)-1)
    (H : Finset (Finset α)) (free : ¬ H.HasHypergraphMatching (s+1))
    (up : ∀ A ∈ H, A.card < p+1 → ∀ x : α, x ∉ A → insert x A ∈ H)
    (noThree : ¬ (H.filter (fun A => A.card=p)).HasHypergraphMatching 3)
    (emc : let r := p+1
      let t := s-1
      let N := r*t+1
      Erdos1020.f N r t ≤ max ((r*t-1).choose r) (N.choose r-(N-t+1).choose r)) :
    (∑ j ∈ range (p+1), (H.filter (fun A => A.card=j)).card*q.choose (p+1-j)) ≤
      ((univ : Finset α).powersetCard (p+1) \ H).card := by
  let a j := (H.filter (fun A => A.card=j)).card
  have growth (j : ℕ) (hj : j < p) : s*a j ≤ a (j+1) :=
    ProperTraceWeight.layer_growth univ H (p+1) s (by simpa using size)
      (fun A _ => subset_univ A) (fun A h hc x _ => up A h hc x) j (by omega)
  have weight := tail_weight p s q (by omega) tail a growth
  have charge := pair_charge p s (by omega) (by omega) size H free noThree (density_of_emc p s hp hs emc)
  exact Nat.le_of_mul_le_mul_left (weight.trans charge) (by omega)

end PunctureMoments

namespace PunctureMoments

open Finset

theorem no_three_on {α : Type*} [DecidableEq α] (B : Finset α) (p s q : ℕ)
    (hp : 2 ≤ p) (hs : 4 ≤ s) (tail : 2*q ≤ s) (size : B.card=(p+1)*(s+1)-1)
    (H : Finset (Finset α)) (inside : ∀ A ∈ H, A ⊆ B)
    (free : ¬ H.HasHypergraphMatching (s+1))
    (up : ∀ A ∈ H, A.card < p+1 → ∀ x ∈ B, x ∉ A → insert x A ∈ H)
    (noThree : ¬ (H.filter (fun A => A.card=p)).HasHypergraphMatching 3)
    (smaller : let r := p+1
      let t := s-1
      let N := r*t+1
      Erdos1020.f N r t ≤ max ((r*t-1).choose r) (N.choose r-(N-t+1).choose r)) :
    (∑ j ∈ range (p+1), (H.filter (fun A => A.card=j)).card*q.choose (p+1-j)) ≤
      (B.powersetCard (p+1) \ H).card := by
  classical
  let e : ↥B ↪ α := Function.Embedding.subtype _
  let lift : Finset ↥B ↪ Finset α := (mapEmbedding e).toEmbedding
  let G := univ.filter (fun A : Finset ↥B => lift A ∈ H)
  have eqH : G.map lift = H := by
    ext A
    constructor
    · intro h
      obtain ⟨C,hC,rfl⟩ := mem_map.mp h
      exact (mem_filter.mp hC).2
    · intro h
      have hl : lift (A.subtype (· ∈ B)) = A := subtype_map_of_mem (inside A h)
      exact mem_map.mpr ⟨_,mem_filter.mpr ⟨mem_univ _, by rwa [hl]⟩,hl⟩
  have eqL (j : ℕ) : (G.filter (fun A => A.card=j)).map lift = H.filter (fun A => A.card=j) := by
    rw [← eqH, filter_map]
    simp [lift]
  have eqB : (univ : Finset ↥B).map e = B := by
    ext x
    constructor
    · intro h
      obtain ⟨y,_,rfl⟩ := mem_map.mp h
      exact y.property
    · exact fun h => mem_map.mpr ⟨⟨x,h⟩,mem_univ _,rfl⟩
  have misses : (((univ : Finset ↥B).powersetCard (p+1) \ G).map lift) =
      B.powersetCard (p+1) \ H := by
    rw [Finset.map_sdiff,eqH]
    exact congrArg (· \ H) ((powersetCard_map e (p+1) univ).symm.trans (by rw [eqB]))
  have push (J : Finset (Finset ↥B)) (k : ℕ) (mat : J.HasHypergraphMatching k) :
      (J.map lift).HasHypergraphMatching k := by
    obtain ⟨M,sub,card,sep⟩ := mat
    refine ⟨M.map lift,map_subset_map.mpr sub,(card_map _).trans card,?_⟩
    intro A ha C hc ne
    obtain ⟨a,ain,rfl⟩ := mem_map.mp ha
    obtain ⟨c,cin,rfl⟩ := mem_map.mp hc
    exact (disjoint_map e).mpr (sep ain cin (fun h => ne (congrArg lift h)))
  have grow (A) (hA : A ∈ G) (hc : A.card < p+1) (x : ↥B) (hx : x ∉ A) : insert x A ∈ G := by
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    change (insert x A).map e ∈ H
    rw [map_insert]
    exact up (A.map e) (mem_filter.mp hA).2 (by simpa using hc) (e x) x.property
      (fun h => hx (by simpa using h))
  have paid := no_three_pays p s q hp hs tail (by simpa using size) G
    (fun h => free (eqH ▸ push G _ h)) grow
    (fun h => noThree (eqL p ▸ push _ _ h)) smaller
  have rows (j : ℕ) : (H.filter (fun A => A.card=j)).card = (G.filter (fun A => A.card=j)).card := by
    rw [← eqL j,card_map]
  simpa only [rows,← misses,card_map] using paid

end PunctureMoments

namespace SmallCover

open Finset OMA.R_Erdos1020_erdos_1020_R3.Boundary

/-- If every placement of disjoint blocks hits at least one missing link,
the missing links together have at least one full layer's worth of members. -/
private theorem count_missing {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    (p : ℕ) (B : ι → Finset α) (D : ι → Finset (Finset α))
    (hB : ∀ i, (B i).card = p) (hD : ∀ i, ∀ A ∈ D i, A.card = p)
    (hit : ∀ π : Equiv.Perm α, ∃ i, (B i).map π.toEmbedding ∈ D i) :
    (Fintype.card α).choose p ≤ ∑ i, (D i).card := by
  classical
  let N := (Fintype.card α).choose p
  let P := (Fintype.card α).factorial
  have per_block (i : ι) :
      (∑ π : Equiv.Perm α, if (B i).map π.toEmbedding ∈ D i then 1 else 0) * N =
        (D i).card * P := by
    rw [← card_filter]
    let c := (univ.filter (fun π : Equiv.Perm α => (B i).map π.toEmbedding = B i)).card
    rw [D_cnt_family (B i) (D i) c (fun A hA => D_cnt_eq _ _ _ ((hD i A hA).trans (hB i).symm)),
      Nat.mul_assoc]
    exact congrArg ((D i).card * ·) (D_cnt_mul (B i) (B i) p (hB i) (hB i))
  have per_perm (π : Equiv.Perm α) :
      1 ≤ ∑ i, if (B i).map π.toEmbedding ∈ D i then 1 else 0 := by
    rw [← card_filter]
    obtain ⟨i, hi⟩ := hit π
    exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  have total := sum_le_sum (s := (univ : Finset (Equiv.Perm α))) (fun π _ => per_perm π)
  simp only [sum_const, card_univ, Fintype.card_perm, smul_eq_mul, Nat.mul_one] at total
  rw [sum_comm] at total
  have scaled := Nat.mul_le_mul_right N total
  rw [sum_mul, sum_congr rfl (fun i _ => per_block i), ← sum_mul] at scaled
  exact Nat.le_of_mul_le_mul_right (by simpa [P, Nat.mul_comm] using scaled)
    (Nat.factorial_pos (Fintype.card α))

/-- A matching-free uniform family covered by exactly `k` vertices satisfies
the star bound throughout the feasible matching range. -/
private theorem cover_exact {n p k : ℕ} (hn : (p + 1) * k ≤ n)
    (F : Finset (Finset (Fin n))) (hF : ∀ A ∈ F, A.card = p + 1)
    (hM : ¬ F.HasHypergraphMatching k) (C : Finset (Fin n)) (hC : C.card = k)
    (cover : ∀ A ∈ F, ∃ x ∈ C, x ∈ A) :
    F.card ≤ n.choose (p + 1) - (n - k + 1).choose (p + 1) := by
  classical
  let Y := ↥(Cᶜ : Finset (Fin n))
  let emb : Y ↪ Fin n := Function.Embedding.subtype _
  have hY : Fintype.card Y = n - k := by simp [Y, hC]
  have outside (A : Finset Y) {x : Fin n} (hx : x ∈ A.map emb) : x ∉ C := by
    obtain ⟨y, _, rfl⟩ := mem_map.mp hx
    exact mem_compl.mp y.property
  let edge (i : ↥C) (A : Finset Y) := insert i.val (A.map emb)
  have center (i j : ↥C) (A : Finset Y) : j.val ∈ edge i A ↔ j = i := by
    change j.val ∈ insert i.val (A.map emb) ↔ _
    rw [mem_insert]
    exact ⟨fun h => h.elim Subtype.ext (fun hm => (outside A hm j.property).elim),
      fun h => Or.inl (congrArg Subtype.val h)⟩
  have edge_inj (i : ↥C) : Function.Injective (edge i) := by
    intro A A' h
    apply Finset.map_injective emb
    have he (T : Finset Y) : (edge i T).erase i.val = T.map emb :=
      erase_insert (fun hx => outside T hx i.property)
    rw [← he A, ← he A', h]
  let D (i : ↥C) := ((univ : Finset Y).powersetCard p).filter (fun A => edge i A ∉ F)
  have hD (i : ↥C) {A : Finset Y} (hA : A ∈ D i) : A.card = p :=
    (mem_powersetCard.mp (mem_filter.mp hA).1).2
  obtain ⟨blocks, hsize, hdis⟩ := D_exists_blocks (α := Y) k p (by
    rw [hY, Nat.mul_comm]; rw [Nat.add_mul, Nat.one_mul] at hn; omega)
  let idx : ↥C ≃ Fin k := Fintype.equivFinOfCardEq (by simp [hC])
  let B (i : ↥C) := blocks (idx i).val
  have hB (i : ↥C) : (B i).card = p := hsize _ (idx i).isLt
  have hit (π : Equiv.Perm Y) : ∃ i, (B i).map π.toEmbedding ∈ D i := by
    by_contra! hnone
    let T (i : ↥C) := (B i).map π.toEmbedding
    let E (i : ↥C) := edge i (T i)
    have E_mem (i : ↥C) : E i ∈ F := by
      by_contra habs
      exact hnone i (mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨subset_univ _, (card_map _).trans (hB i)⟩, habs⟩)
    have E_inj : Function.Injective E := by
      intro i j heq
      apply (center j i (T j)).mp
      change i.val ∈ E j
      rw [← heq]
      exact mem_insert_self _ _
    apply hM
    refine ⟨univ.image E, image_subset_iff.mpr (fun i _ => E_mem i),
      by rw [card_image_of_injective _ E_inj, card_univ, Fintype.card_coe, hC], ?_⟩
    rw [coe_image]
    rintro _ ⟨i, _, rfl⟩ _ ⟨j, _, rfl⟩ hne
    have hij : i ≠ j := fun h => hne (congrArg E h)
    have hidx : (idx i).val ≠ (idx j).val := fun h => hij (idx.injective (Fin.ext h))
    have hd : Disjoint ((T i).map emb) ((T j).map emb) :=
      (disjoint_map emb).mpr ((disjoint_map π.toEmbedding).mpr
        (hdis _ (idx i).isLt _ (idx j).isLt hidx))
    rw [disjoint_left]
    intro x hxi hxj
    rcases mem_insert.mp hxi with rfl | hxi
    · exact hij ((center j i (T j)).mp hxj)
    rcases mem_insert.mp hxj with rfl | hxj
    · exact outside (T i) hxi j.property
    · exact disjoint_left.mp hd hxi hxj
  have missing := count_missing p B D hB (fun i _ h => hD i h) hit
  rw [hY] at missing
  let U := (univ : Finset (Fin n)).powersetCard (p + 1)
  let away := Cᶜ.powersetCard (p + 1)
  let meet := U \ away
  have away_sub : away ⊆ U := powersetCard_mono (subset_univ _)
  have F_sub : F ⊆ meet := by
    intro A hA
    obtain ⟨x, hxC, hxA⟩ := cover A hA
    exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hF A hA⟩,
      fun h => mem_compl.mp ((mem_powersetCard.mp h).1 hxA) hxC⟩
  let row (i : ↥C) := (D i).image (edge i)
  have disj_rows : (↑(univ : Finset ↥C) : Set ↥C).PairwiseDisjoint row := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    rintro A hi hj
    obtain ⟨S, _, rfl⟩ := mem_image.mp hi
    obtain ⟨T, _, heq⟩ := mem_image.mp hj
    apply hij
    apply (center j i T).mp
    rw [heq]
    exact mem_insert_self _ _
  have missing_sub : univ.biUnion row ⊆ meet \ F := by
    intro A hA
    obtain ⟨i, _, h⟩ := mem_biUnion.mp hA
    obtain ⟨T, hT, rfl⟩ := mem_image.mp h
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩,
      (mem_filter.mp hT).2⟩
    · simp only [edge, card_insert_of_notMem (fun h => outside T h i.property), card_map, hD i hT]
    · intro h
      exact mem_compl.mp ((mem_powersetCard.mp h).1 (mem_insert_self _ _)) i.property
  have hc := card_le_card missing_sub
  rw [card_biUnion disj_rows] at hc
  simp only [row, card_image_of_injective _ (edge_inj _)] at hc
  have hmeet := card_sdiff_add_card_eq_card F_sub
  have hall := card_sdiff_add_card_eq_card away_sub
  change meet.card + away.card = U.card at hall
  simp only [away, U, card_powersetCard, card_univ, card_compl, Fintype.card_fin, hC] at hall
  rw [Nat.choose_succ_succ (n - k) p]
  change F.card ≤ n.choose (p + 1) - ((n - k).choose p + (n - k).choose (p + 1))
  omega

/-- The star bound whenever some set of at most `k` vertices meets every edge. -/
theorem star_bound_of_small_cover {n r k : ℕ} (hr : 0 < r) (hn : r * k ≤ n)
    (F : Finset (Finset (Fin n))) (hF : ∀ A ∈ F, A.card = r)
    (hM : ¬ F.HasHypergraphMatching k) (C : Finset (Fin n)) (hC : C.card ≤ k)
    (cover : ∀ A ∈ F, ∃ x ∈ C, x ∈ A) :
    F.card ≤ n.choose r - (n - k + 1).choose r := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have hkn : k ≤ n := by rw [Nat.succ_mul] at hn; omega
  obtain ⟨C', hsub, _, hcard⟩ := exists_subsuperset_card_eq (subset_univ C) hC
    (by simpa using hkn)
  apply cover_exact hn F hF hM C' hcard
  intro A hA
  obtain ⟨x, hxC, hxA⟩ := cover A hA
  exact ⟨x, hsub hxC, hxA⟩

end SmallCover

namespace NearStarCover

open Finset

private theorem deficient_rectangle {c : ℕ} (U : Finset (Fin c × Fin c))
    (blocked : ¬ ∃ f : Fin c → Option (Fin c), Function.Injective f ∧
      ∀ i j, f i = some j → (i,j) ∉ U) :
    ∃ A B : Finset (Fin c), c+2 ≤ A.card+B.card ∧ A ×ˢ B ⊆ U := by
  classical
  let row (i : Fin c) := univ.filter (fun j => (i,j) ∉ U)
  let extRow (i : Fin c) := insert none ((row i).image some)
  obtain ⟨A, small⟩ : ∃ A : Finset (Fin c), (A.biUnion extRow).card < A.card := by
    by_contra! all
    obtain ⟨f, inj, hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' extRow).mp all
    apply blocked ⟨f,inj,?_⟩
    intro i j h
    have hij := hf i
    simpa [extRow, row, h] using hij
  let N := A.biUnion row
  have ha : A.Nonempty := card_pos.mp (by omega)
  obtain ⟨i,hi⟩ := ha
  have eq : A.biUnion extRow = insert none (N.image some) := by
    ext x
    cases x with
    | none => simp [extRow, show ∃ a, a ∈ A from ⟨i,hi⟩]
    | some x => simp [N, extRow]
  rw [eq, card_insert_of_notMem (by simp), card_image_of_injective _ (fun _ _ h => Option.some.inj h)] at small
  refine ⟨A, Nᶜ, by simp only [card_compl, Fintype.card_fin]; omega, ?_⟩
  intro z hz
  obtain ⟨hA,hN⟩ := mem_product.mp hz
  by_contra absent
  exact (mem_compl.mp hN) (mem_biUnion.mpr ⟨z.1, hA, mem_filter.mpr ⟨mem_univ _,absent⟩⟩)

private theorem assign_avoiding_one {c : ℕ} (X Y : Finset (Fin c)) (U : Finset (Fin c × Fin c))
    (room : X.card ≤ Y.card) (two : 2 ≤ Y.card) (one : (U ∩ (X ×ˢ Y)).card ≤ 1) :
    ∃ f : ↥X → Fin c, Function.Injective f ∧ ∀ i, f i ∈ Y ∧ (i.val, f i) ∉ U := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : ↥X → ↥Y, Function.Injective g :=
    by
      let e := ((Fintype.equivFin ↥X).toEmbedding.trans
        (Fin.castLEEmb (show Fintype.card ↥X ≤ Fintype.card ↥Y by simpa using room))).trans
        (Fintype.equivFin ↥Y).symm.toEmbedding
      exact ⟨e,e.injective⟩
  let bad := U ∩ (X ×ˢ Y)
  by_cases existsBad : bad.Nonempty
  · obtain ⟨⟨a,b⟩,hab⟩ := existsBad
    have hbY : b ∈ Y := (mem_product.mp (mem_inter.mp hab).2).2
    let b' : ↥Y := ⟨b,hbY⟩
    have nontriv : Nontrivial ↥Y := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using (show 1 < Y.card by omega))
    obtain ⟨d,hd⟩ := exists_ne b'
    by_cases collision : ∃ i : ↥X, i.val = a ∧ g i = b'
    · obtain ⟨i,ia,gi⟩ := collision
      let e := Equiv.swap b' d
      refine ⟨fun j => (e (g j)).val, Subtype.val_injective.comp (e.injective.comp hg), ?_⟩
      intro j
      refine ⟨(e (g j)).property, ?_⟩
      intro miss
      have eq : (j.val,(e (g j)).val) = (a,b) := card_le_one.mp one
        _ (mem_inter.mpr ⟨miss, mem_product.mpr ⟨j.property,(e (g j)).property⟩⟩) _ hab
      obtain ⟨ja,jb⟩ := Prod.mk.inj eq
      have ji : j = i := Subtype.ext (ja.trans ia.symm)
      subst j
      have same : e (g i) = b' := Subtype.ext jb
      exact hd (by simpa [e,gi] using same)
    · refine ⟨fun i => (g i).val, Subtype.val_injective.comp hg, fun i => ⟨(g i).property, ?_⟩⟩
      intro miss
      have eq : (i.val,(g i).val) = (a,b) := card_le_one.mp one
        _ (mem_inter.mpr ⟨miss, mem_product.mpr ⟨i.property,(g i).property⟩⟩) _ hab
      obtain ⟨h1,h2⟩ := Prod.mk.inj eq
      exact collision ⟨i,h1,Subtype.ext h2⟩
  · refine ⟨fun i => (g i).val, Subtype.val_injective.comp hg, fun i => ⟨(g i).property, ?_⟩⟩
    exact fun miss => existsBad ⟨_,mem_inter.mpr ⟨miss,mem_product.mpr ⟨i.property,(g i).property⟩⟩⟩

private theorem rect_floor (a b c t : ℕ) (ha : t ≤ a) (hb : t ≤ b) (h : c+2 ≤ a+b) :
    t*(c+2) ≤ a*b+t*t := by
  have scale := Nat.mul_le_mul_left t h
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hb
  nlinarith only [scale, Nat.zero_le (u*v)]

/-- A square board with at most `c-2` independent singleton cells has
two extra missing singleton cells, or at least `c` missing doubles.
A marked column is disjoint from every block outside its column. -/
theorem board_deficit {c : ℕ} (hc : 4 ≤ c) (U : Finset (Fin c × Fin c))
    (D : Finset (Finset (Fin c) × Fin c))
    (blocked : ¬ ∃ f : Fin c → Option (Fin c), Function.Injective f ∧
      ∀ i j, f i = some j → (i,j) ∉ U)
    (double : ∀ (I : Finset (Fin c)) (j : Fin c), I.card = 2 →
      (∃ f : ↥(Iᶜ) → Fin c, Function.Injective f ∧ ∀ i, f i ≠ j ∧ (i.val, f i) ∉ U) →
      (I,j) ∈ D) :
    2*c+2 ≤ U.card ∨ (2*c ≤ U.card ∧ c ≤ D.card) := by
  classical
  obtain ⟨A,B,deficit,rect⟩ := deficient_rectangle U blocked
  have capA : A.card ≤ c := by simpa using card_le_univ A
  have capB : B.card ≤ c := by simpa using card_le_univ B
  have rectSize := card_le_card rect
  rw [card_product] at rectSize
  have floor := rect_floor A.card B.card c 2 (by omega) (by omega) deficit
  by_cases large : 2*c+2 ≤ U.card
  · exact Or.inl large
  right
  refine ⟨by omega, ?_⟩
  have extra : (U \ (A ×ˢ B)).card ≤ 1 := by
    rw [card_sdiff_of_subset rect, card_product]
    omega
  by_cases allCols : B = univ
  · subst B
    rw [card_univ,Fintype.card_fin] at deficit rectSize
    have sizeA : A.card = 2 := by
      by_contra bad
      have := Nat.mul_le_mul_right c (show 3 ≤ A.card by omega)
      omega
    have sub : {A} ×ˢ (univ : Finset (Fin c)) ⊆ D := by
      rintro ⟨I,j⟩ hx
      have eq : I = A := mem_singleton.mp (mem_product.mp hx).1
      subst I
      apply double A j sizeA
      let Y := (univ : Finset (Fin c)).erase j
      have cardY : Y.card = c-1 := by simp [Y]
      have hsub : U ∩ (Aᶜ ×ˢ Y) ⊆ U \ (A ×ˢ univ) := by
        intro z hz
        obtain ⟨hU,hprod⟩ := mem_inter.mp hz
        exact mem_sdiff.mpr ⟨hU,fun h => (mem_compl.mp (mem_product.mp hprod).1) (mem_product.mp h).1⟩
      obtain ⟨f,inj,ok⟩ := assign_avoiding_one Aᶜ Y U (by rw [card_compl,sizeA,Fintype.card_fin,cardY]; omega)
        (by omega) ((card_le_card hsub).trans extra)
      exact ⟨f,inj,fun i => ⟨(mem_erase.mp (ok i).1).1,(ok i).2⟩⟩
    simpa using card_le_card sub
  by_cases allRows : A = univ
  · subst A
    rw [card_univ,Fintype.card_fin] at deficit rectSize
    have sizeB : B.card = 2 := by
      by_contra bad
      have := Nat.mul_le_mul_left c (show 3 ≤ B.card by omega)
      omega
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < B.card by omega)
    have sub : (univ : Finset (Fin c)).powersetCard 2 ×ˢ {j} ⊆ D := by
      rintro ⟨I,v⟩ hv
      obtain ⟨hi,hv⟩ := mem_product.mp hv
      have eq : v = j := mem_singleton.mp hv
      subst v
      have hi := (mem_powersetCard.mp hi).2
      apply double I j hi
      have hsub : U ∩ (Iᶜ ×ˢ Bᶜ) ⊆ U \ (univ ×ˢ B) := by
        intro z hz
        obtain ⟨hU,hprod⟩ := mem_inter.mp hz
        exact mem_sdiff.mpr ⟨hU,fun h => (mem_compl.mp (mem_product.mp hprod).2) (mem_product.mp h).2⟩
      obtain ⟨f,inj,ok⟩ := assign_avoiding_one Iᶜ Bᶜ U (by simp only [card_compl,hi,sizeB]; rfl)
        (by rw [card_compl,sizeB,Fintype.card_fin]; omega)
        ((card_le_card hsub).trans extra)
      exact ⟨f,inj,fun i => ⟨fun eq => (mem_compl.mp (ok i).1) (eq ▸ hj),(ok i).2⟩⟩
    have cnt := card_le_card sub
    simp only [card_product,card_powersetCard,card_univ,Fintype.card_fin,card_singleton,Nat.mul_one,
      Nat.choose_two_right] at cnt
    have mult := Nat.mul_le_mul_left c (show 2 ≤ c-1 by omega)
    omega
  have properA : A.card < c := by simpa using card_lt_card (ssubset_univ_iff.mpr allRows)
  have properB : B.card < c := by simpa using card_lt_card (ssubset_univ_iff.mpr allCols)
  have stronger := rect_floor A.card B.card c 3 (by omega) (by omega) deficit
  have four : c = 4 := by omega
  have threeA : A.card = 3 := by omega
  have threeB : B.card = 3 := by omega
  have exactRect : A ×ˢ B = U := eq_of_subset_of_card_le rect (by rw [card_product,threeA,threeB]; omega)
  have sub : A.powersetCard 2 ×ˢ B ⊆ D := by
    rintro ⟨I,j⟩ h
    obtain ⟨hI,hj⟩ := mem_product.mp h
    obtain ⟨subI,sizeI⟩ := mem_powersetCard.mp hI
    apply double I j sizeI
    have hcB : Bᶜ.card = 1 := by rw [card_compl,Fintype.card_fin,threeB,four]
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < Bᶜ.card by omega)
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (B.erase j).card by rw [card_erase_of_mem hj,threeB]; decide)
    have uB := mem_compl.mp hu
    have vB := (mem_erase.mp hv).2
    have uv : u ≠ v := fun eq => uB (eq ▸ vB)
    have inner : (A \ I).card ≤ 1 := by rw [card_sdiff_of_subset subI,threeA,sizeI]
    have outer : Aᶜ.card ≤ 1 := by rw [card_compl,Fintype.card_fin,threeA,four]
    let f (i : ↥(Iᶜ)) := if i.val ∈ A then u else v
    refine ⟨f, ?_, ?_⟩
    · intro x z eq
      apply Subtype.ext
      by_cases hx : x.val ∈ A <;> by_cases hz : z.val ∈ A
      · exact card_le_one.mp inner _ (mem_sdiff.mpr ⟨hx,mem_compl.mp x.property⟩)
          _ (mem_sdiff.mpr ⟨hz,mem_compl.mp z.property⟩)
      · exact (uv (by simpa [f,hx,hz] using eq)).elim
      · exact (uv.symm (by simpa [f,hx,hz] using eq)).elim
      · exact card_le_one.mp outer _ (mem_compl.mpr hx) _ (mem_compl.mpr hz)
    · intro x
      rw [← exactRect]
      by_cases hx : x.val ∈ A
      · exact ⟨by simpa [f,hx] using (show u ≠ j from fun eq => uB (eq ▸ hj)),
          fun hh => uB (by simpa [f,hx] using (mem_product.mp hh).2)⟩
      · exact ⟨by simpa [f,hx] using (mem_erase.mp hv).1,fun hh => hx (mem_product.mp hh).1⟩
  have total := card_le_card sub
  rw [card_product,card_powersetCard,threeA,threeB] at total
  norm_num at total
  omega

/-- Multiply the board alternative by binomial coefficients before averaging. -/
theorem weighted_board {c y p U D : ℕ} (hc : 2 ≤ c) (hp : 0 < p) (room : c*p ≤ y)
    (board : 2*c+2 ≤ U ∨ 2*c ≤ U ∧ c ≤ D) :
    2*c*y.choose p + c*y.choose (p-1) ≤ U*y.choose p + D*y.choose (p-1) := by
  have ratio := Nat.choose_succ_right_eq y (p-1)
  rw [show p-1+1 = p by omega] at ratio
  have small : c * y.choose (p-1) ≤ 2 * y.choose p := by
    apply Nat.le_of_mul_le_mul_right _ hp
    have prod := Nat.mul_le_mul_right p hc
    have bound : c*p ≤ 2*(y-(p-1)) := by omega
    calc c * y.choose (p-1) * p = (c*p) * y.choose (p-1) := by ring
         _ ≤ (2*(y-(p-1))) * y.choose (p-1) := Nat.mul_le_mul_right _ bound
         _ = 2*y.choose p*p := by rw [Nat.mul_assoc 2 _ p, ratio]; ring
  rcases board with plus | ⟨single,pair⟩
  · have m := Nat.mul_le_mul_right (y.choose p) plus
    rw [Nat.add_mul] at m
    omega
  · exact Nat.add_le_add (Nat.mul_le_mul_right _ single) (Nat.mul_le_mul_right _ pair)

end NearStarCover

namespace NearStarCover

open Finset OMA.R_Erdos1020_erdos_1020_R3.Boundary

private theorem one_count {Y : Type*} [Fintype Y] [DecidableEq Y] (P : Finset Y)
    (d : ℕ) (size : P.card = d) (L : Finset (Finset Y)) (rank : ∀ E ∈ L, E.card = d) :
    (∑ π : Equiv.Perm Y, if P.map π.toEmbedding ∈ L then 1 else 0) * (Fintype.card Y).choose d =
      L.card * (Fintype.card Y).factorial := by
  classical
  let a := (univ.filter (fun π : Equiv.Perm Y => P.map π.toEmbedding = P)).card
  have pos : 0 < (Fintype.card Y).choose d := Nat.choose_pos (size ▸ card_le_univ P)
  have mul := D_cnt_mul P P d size size
  change a * _ = _ at mul
  rw [← card_filter, D_cnt_family P L a]
  · rw [Nat.mul_assoc, mul]
  · intro E he
    apply Nat.eq_of_mul_eq_mul_right pos
    exact (D_cnt_mul P E d size (rank E he)).trans mul.symm

private theorem average_cells {Y I : Type*} [Fintype Y] [DecidableEq Y] [DecidableEq I]
    (R : Finset I) (c d : ℕ) (P : Fin c → Finset Y) (size : ∀ j, (P j).card = d)
    (L : I → Finset (Finset Y)) (rank : ∀ i ∈ R, ∀ E ∈ L i, E.card = d) :
    (∑ π : Equiv.Perm Y, ((R ×ˢ univ).filter
      (fun z : I × Fin c => (P z.2).map π.toEmbedding ∈ L z.1)).card) *
      (Fintype.card Y).choose d = c * (∑ i ∈ R, (L i).card) * (Fintype.card Y).factorial := by
  classical
  rw [sum_mul]
  simp only [card_filter, sum_product, sum_mul]
  rw [sum_comm]
  have rows (i) (hi : i ∈ R) :
      (∑ π : Equiv.Perm Y, ∑ j : Fin c,
        (if (P j).map π.toEmbedding ∈ L i then 1 else 0) * (Fintype.card Y).choose d) =
        c * (L i).card * (Fintype.card Y).factorial := by
    rw [sum_comm]
    calc _ = ∑ _j : Fin c, (L i).card * (Fintype.card Y).factorial :=
              sum_congr rfl (fun j _ => by rw [← sum_mul]; exact one_count _ d (size j) _ (rank i hi))
         _ = _ := by simp [Nat.mul_assoc]
  rw [sum_congr rfl rows, ← sum_mul, ← mul_sum]

/-- The total number of missing single and double links pays for the two extra cover vertices.
The two blocking assumptions express the singleton and double-cell matching augmentations. -/
theorem count_links {Y : Type*} [Fintype Y] [DecidableEq Y] (c p : ℕ) (hc : 4 ≤ c)
    (hp : 0 < p) (room : c*p ≤ Fintype.card Y)
    (S : Fin c → Finset (Finset Y)) (T : Finset (Fin c) → Finset (Finset Y))
    (srank : ∀ i, ∀ E ∈ S i, E.card=p) (trank : ∀ I, I.card=2 → ∀ E ∈ T I, E.card=p-1)
    (block : ∀ (P : Fin c → Finset Y), (∀ j, (P j).card = p) →
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
      ¬ ∃ g : Fin c → Option (Fin c), Function.Injective g ∧
        ∀ i j, g i = some j → P j ∉ S i)
    (mark : ∀ (P : Fin c → Finset Y), (∀ j, (P j).card = p) →
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
      ∀ I : Finset (Fin c), I.card=2 → ∀ j E, E ⊆ P j → E.card=p-1 →
      (∃ g : ↥(Iᶜ) → Fin c, Function.Injective g ∧ ∀ i, g i ≠ j ∧ P (g i) ∉ S i.val) → E ∈ T I) :
    2*(Fintype.card Y).choose p + (Fintype.card Y).choose (p-1) ≤
      (∑ i, (S i).card) + ∑ I ∈ (univ : Finset (Fin c)).powersetCard 2, (T I).card := by
  classical
  obtain ⟨raw, sizes, disj⟩ := D_exists_blocks (α := Y) c p room
  let B (i : Fin c) := raw i.val
  have bsize (i : Fin c) : (B i).card = p := sizes i.val i.isLt
  have apart (i j : Fin c) (ne : i ≠ j) := disj i.val i.isLt j.val j.isLt (fun h => ne (Fin.ext h))
  have shrink (i : Fin c) := exists_subset_card_eq (s := B i) (n := p-1) (by rw [bsize]; omega)
  choose Q subQ qsize using shrink
  let pairs := (univ : Finset (Fin c)).powersetCard 2
  let U (π : Equiv.Perm Y) := ((univ : Finset (Fin c)) ×ˢ univ).filter
    (fun z : Fin c × Fin c => (B z.2).map π.toEmbedding ∈ S z.1)
  let D (π : Equiv.Perm Y) := (pairs ×ˢ univ).filter
    (fun z : Finset (Fin c) × Fin c => (Q z.2).map π.toEmbedding ∈ T z.1)
  have per (π : Equiv.Perm Y) :
      2*c*(Fintype.card Y).choose p + c*(Fintype.card Y).choose (p-1) ≤
      (U π).card*(Fintype.card Y).choose p + (D π).card*(Fintype.card Y).choose (p-1) := by
    apply weighted_board (by omega) hp room
    let P (i) := (B i).map π.toEmbedding
    have arank (i) : (P i).card = p := (card_map _).trans (bsize i)
    have sep (i j) (ne : i ≠ j) : Disjoint (P i) (P j) := (disjoint_map _).mpr (apart i j ne)
    apply board_deficit hc
    · rintro ⟨g,inj,hit⟩
      apply block P arank sep ⟨g,inj,?_⟩
      intro i j eq miss
      exact hit i j eq (mem_filter.mpr ⟨by simp,miss⟩)
    · intro I j rank assign
      apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,rank⟩,mem_univ _⟩,?_⟩
      apply mark P arank sep I rank j ((Q j).map π.toEmbedding) (map_subset_map.mpr (subQ j))
        ((card_map _).trans (qsize j))
      obtain ⟨g,inj,ok⟩ := assign
      exact ⟨g,inj,fun i => ⟨(ok i).1,fun bad => (ok i).2 (mem_filter.mpr ⟨by simp,bad⟩)⟩⟩
  have total := sum_le_sum (s := (univ : Finset (Equiv.Perm Y))) (fun π _ => per π)
  simp only [sum_const,card_univ,Fintype.card_perm, smul_eq_mul] at total
  rw [sum_add_distrib, ← sum_mul, ← sum_mul] at total
  have one := average_cells (univ : Finset (Fin c)) c p B bsize S (fun i _ => srank i)
  have two := average_cells pairs c (p-1) Q qsize T (fun I hi => trank I (mem_powersetCard.mp hi).2)
  change (∑ π, (U π).card) * _ = _ at one
  change (∑ π, (D π).card) * _ = _ at two
  rw [one,two] at total
  apply Nat.le_of_mul_le_mul_left (c := c*(Fintype.card Y).factorial) _ (Nat.mul_pos (by omega) (Nat.factorial_pos _))
  calc c*(Fintype.card Y).factorial*(2*(Fintype.card Y).choose p + (Fintype.card Y).choose (p-1)) =
        (Fintype.card Y).factorial*(2*c*(Fintype.card Y).choose p + c*(Fintype.card Y).choose (p-1)) := by ring
       _ ≤ _ := total
       _ = _ := by dsimp [pairs]; ring

end NearStarCover

namespace NearStarCover

open Finset

private theorem from_index {α I : Type*} [DecidableEq α] [Fintype I]
    (F : Finset (Finset α)) (k : ℕ) (nI : k ≤ Fintype.card I)
    (f : I → Finset α) (inside : ∀ i, f i ∈ F) (nonempty : ∀ i, (f i).Nonempty)
    (apart : ∀ i j, i ≠ j → Disjoint (f i) (f j)) : F.HasHypergraphMatching k := by
  classical
  have inj : Function.Injective f := by
    intro i j h
    by_contra ne
    have d := apart i j ne
    rw [h, disjoint_self_iff_empty] at d
    exact (nonempty j).ne_empty d
  obtain ⟨L, _, card⟩ := exists_subset_card_eq (s := (univ : Finset I)) (n := k) (by simpa using nI)
  refine ⟨L.image f, image_subset_iff.mpr (fun i _ => inside i),
    (card_image_of_injective _ inj).trans card, ?_⟩
  intro E he D hd ne
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  obtain ⟨j,_,rfl⟩ := mem_image.mp hd
  exact apart i j (fun h => ne (congrArg f h))

/-- Count all completions of the missing singleton and double-hit links inside a fixed cover. -/
theorem cover_bound {n c p : ℕ} (hc : 4 ≤ c) (hp : 0 < p) (room : (p+1)*c ≤ n)
    (F : Finset (Finset (Fin n))) (rank : ∀ E ∈ F, E.card=p+1)
    (free : ¬ F.HasHypergraphMatching (c-1)) (C : Finset (Fin n)) (sizeC : C.card=c)
    (cover : ∀ E ∈ F, ∃ x ∈ C, x ∈ E) :
    F.card ≤ n.choose (p+1) - (n-(c-2)).choose (p+1) := by
  classical
  let Y := ↥(Cᶜ : Finset (Fin n))
  let e := (C.orderEmbOfFin sizeC).toEmbedding
  let y : Y ↪ Fin n := Function.Embedding.subtype _
  have cardY : Fintype.card Y = n-c := by simp [Y,sizeC]
  have roomY : c*p ≤ Fintype.card Y := by rw [cardY,Nat.mul_comm]; rw [Nat.add_mul,Nat.one_mul] at room; omega
  have ce (i : Fin c) : e i ∈ C := C.orderEmbOfFin_mem sizeC i
  have ye (z : Y) : y z ∉ C := mem_compl.mp z.property
  let edge (I : Finset (Fin c)) (O : Finset Y) := I.map e ∪ O.map y
  have center {I : Finset (Fin c)} {O : Finset Y} {i : Fin c} :
      e i ∈ edge I O ↔ i ∈ I := by
    constructor
    · intro h
      rcases mem_union.mp h with a | b
      · obtain ⟨t,ht,eq⟩ := mem_map.mp a
        exact e.injective eq ▸ ht
      · obtain ⟨v,_,eq⟩ := mem_map.mp b
        exact (ye v (eq ▸ ce i)).elim
    · intro h
      exact mem_union_left _ (mem_map.mpr ⟨i,h,rfl⟩)
  have outer {I : Finset (Fin c)} {O : Finset Y} {v : Y} :
      y v ∈ edge I O ↔ v ∈ O := by
    constructor
    · intro h
      rcases mem_union.mp h with a | b
      · obtain ⟨i,_,eq⟩ := mem_map.mp a
        exact (ye v (eq ▸ ce i)).elim
      · obtain ⟨t,ht,eq⟩ := mem_map.mp b
        exact y.injective eq ▸ ht
    · intro h
      exact mem_union_right _ (mem_map.mpr ⟨v,h,rfl⟩)
  have einj {I J O V} (eq : edge I O = edge J V) : I = J ∧ O = V := by
    constructor
    · ext i
      rw [← center (I:=I) (O:=O),eq,center]
    · ext v
      rw [← outer (I:=I) (O:=O),eq,outer]
  have mixed (I : Finset (Fin c)) (O : Finset Y) : Disjoint (I.map e) (O.map y) := by
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    obtain ⟨v,_,eq⟩ := mem_map.mp hx'
    exact ye v (eq ▸ ce i)
  have esize (I : Finset (Fin c)) (O : Finset Y) : (edge I O).card = I.card+O.card := by
    simp only [edge,card_union_of_disjoint (mixed I O),card_map]
  have dis {I J : Finset (Fin c)} {O V : Finset Y} (hI : Disjoint I J) (hO : Disjoint O V) :
      Disjoint (edge I O) (edge J V) := by
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨(disjoint_map _).mpr hI,mixed I V⟩,
      disjoint_union_right.mpr ⟨(mixed J O).symm,(disjoint_map _).mpr hO⟩⟩
  let L (I : Finset (Fin c)) := ((univ : Finset Y).powersetCard (p+1-I.card)).filter
    (fun O => edge I O ∉ F)
  let S (i : Fin c) := L {i}
  have belongs (I : Finset (Fin c)) (O : Finset Y) (size : O.card=p+1-I.card) :
      O ∉ L I → edge I O ∈ F := by
    contrapose!
    exact fun h => mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,size⟩,h⟩
  have single (i : Fin c) (O : Finset Y) (sz : O.card=p) (ok : O ∉ S i) : edge {i} O ∈ F :=
    belongs {i} O (by simp [sz]) ok
  have surplus := count_links c p hc hp roomY S L
    (fun i E he => by simpa [S,L] using (mem_powersetCard.mp (mem_filter.mp he).1).2)
    (fun I hI E he => by have h := (mem_powersetCard.mp (mem_filter.mp he).1).2; rw [hI] at h; omega)
  have oneBlocked (P : Fin c → Finset Y) (sz : ∀ j, (P j).card=p)
      (sep : ∀ i j, i≠j → Disjoint (P i) (P j)) :
      ¬ ∃ g : Fin c → Option (Fin c), Function.Injective g ∧ ∀ i j, g i = some j → P j ∉ S i := by
    rintro ⟨g,inj,hit⟩
    let J := univ.filter fun i => (g i).isSome
    have freeOne : (univ.filter (fun i => ¬ (g i).isSome)).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      apply inj
      have hn (i) (hi : i ∈ univ.filter (fun k => ¬ (g k).isSome)) : g i = none := by
        have h := (mem_filter.mp hi).2
        cases eq : g i with
        | none => rfl
        | some j => simp [eq] at h
      rw [hn a ha,hn b hb]
    have count := (univ : Finset (Fin c)).card_filter_add_card_filter_not (fun i => (g i).isSome)
    change J.card + _ = _ at count
    rw [card_univ,Fintype.card_fin] at count
    let f (i : ↥J) := (g i.val).get (mem_filter.mp i.property).2
    have spec (i : ↥J) : g i.val = some (f i) := (Option.some_get _).symm
    apply free (from_index F (c-1) (I := ↥J) (by rw [Fintype.card_coe]; omega)
      (fun i => edge {i.val} (P (f i))) (fun i => single _ _ (sz _) (hit _ _ (spec i)))
      (fun i => ⟨e i.val,center.mpr (mem_singleton_self _)⟩) ?_)
    intro i j ne
    apply dis (disjoint_singleton.mpr (fun h => ne (Subtype.ext h)))
    exact sep _ _ (fun h => ne (Subtype.ext (inj ((spec i).trans ((congrArg some h).trans (spec j).symm)))))
  have twoBlocked (P : Fin c → Finset Y) (sz : ∀ j, (P j).card=p)
      (sep : ∀ i j, i≠j → Disjoint (P i) (P j)) (I : Finset (Fin c)) (hI : I.card=2)
      (j : Fin c) (E : Finset Y) (sub : E ⊆ P j) (hE : E.card=p-1)
      (assign : ∃ g : ↥(Iᶜ) → Fin c, Function.Injective g ∧ ∀ i, g i ≠ j ∧ P (g i) ∉ S i.val) :
      E ∈ L I := by
    obtain ⟨g,inj,ok⟩ := assign
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _,by rw [hI]; omega⟩,?_⟩
    intro double
    let f : Option ↥(Iᶜ) → Finset (Fin n) := fun v =>
      match v with
      | none => edge I E
      | some i => edge {i.val} (P (g i))
    have hf (i) : f i ∈ F := by
      cases i with
      | none => exact double
      | some i => exact single _ _ (sz _) (ok i).2
    have apart (v : ↥(Iᶜ)) : Disjoint (edge I E) (edge {v.val} (P (g v))) :=
      dis (disjoint_singleton_right.mpr (mem_compl.mp v.property)) ((sep j (g v) (ok v).1.symm).mono_left sub)
    apply free (from_index F (c-1) (I := Option ↥(Iᶜ)) (by
      simp only [Fintype.card_option,Fintype.card_coe,card_compl,Fintype.card_fin,hI]; omega)
      f hf (fun i => card_pos.mp (by rw [rank _ (hf i)]; omega)) ?_)
    intro v w ne
    cases v with
    | none =>
      cases w with
      | none => exact (ne rfl).elim
      | some w => exact apart w
    | some v =>
      cases w with
      | none => exact (apart v).symm
      | some w =>
        have different : v ≠ w := fun h => ne (congrArg some h)
        exact dis (disjoint_singleton.mpr (fun h => different (Subtype.ext h))) (sep _ _ (inj.ne different))
  specialize surplus oneBlocked twoBlocked
  let all := (univ : Finset (Fin n)).powersetCard (p+1)
  let away := (Cᶜ).powersetCard (p+1)
  let meet := all \ away
  have subsetF : F ⊆ meet := by
    intro E he
    obtain ⟨i,hi,hie⟩ := cover E he
    exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,rank E he⟩,
      fun h => mem_compl.mp ((mem_powersetCard.mp h).1 hie) hi⟩
  let pairs := (univ : Finset (Fin c)).powersetCard 2
  let singletons := (univ : Finset (Fin c)).image (fun i => ({i} : Finset (Fin c)))
  let indices := singletons ∪ pairs
  have idxRank {I} (hI : I ∈ indices) : I.card = 1 ∨ I.card = 2 := by
    rcases mem_union.mp hI with s | d
    · obtain ⟨i,_,rfl⟩ := mem_image.mp s
      simp
    · exact Or.inr (mem_powersetCard.mp d).2
  let missing (I : Finset (Fin c)) := (L I).image (edge I)
  have disjointRows : (indices : Set (Finset (Fin c))).PairwiseDisjoint missing := by
    intro I _ J _ ne
    apply disjoint_left.mpr
    intro E hi hj
    obtain ⟨O,_,rfl⟩ := mem_image.mp hi
    obtain ⟨V,_,eq⟩ := mem_image.mp hj
    exact ne (einj eq.symm).1
  have totalSub : indices.biUnion missing ⊆ meet \ F := by
    intro E he
    obtain ⟨I,hi,hE⟩ := mem_biUnion.mp he
    obtain ⟨O,ok,rfl⟩ := mem_image.mp hE
    obtain ⟨sz,miss⟩ := mem_filter.mp ok
    have os := (mem_powersetCard.mp sz).2
    have irank := idxRank hi
    have full : (edge I O).card = p+1 := by rw [esize]; omega
    obtain ⟨i,iI⟩ := card_pos.mp (show 0 < I.card by omega)
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,full⟩,
      fun h => (mem_compl.mp ((mem_powersetCard.mp h).1 (center.mpr iI))) (ce i)⟩,miss⟩
  have count := card_le_card totalSub
  rw [card_biUnion disjointRows] at count
  have inject (I) : Function.Injective (edge I) := fun _ _ h => (einj h).2
  simp only [missing,card_image_of_injective _ (inject _)] at count
  have separate : Disjoint singletons pairs := disjoint_left.mpr fun I hi hj => by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    simpa using (mem_powersetCard.mp hj).2
  rw [show indices = singletons ∪ pairs from rfl,sum_union separate,
    show singletons = univ.image (fun i => ({i} : Finset (Fin c))) from rfl,
    sum_image (fun _ _ _ _ h => singleton_injective h)] at count
  change (∑ i, (S i).card) + ∑ I ∈ pairs, (L I).card ≤ (meet \ F).card at count
  have lost := surplus.trans count
  have h1 := card_sdiff_add_card_eq_card subsetF
  have h2 := card_sdiff_add_card_eq_card (show away ⊆ all from powersetCard_mono (subset_univ _))
  change meet.card + away.card = all.card at h2
  simp only [away,all,card_powersetCard,card_univ,card_compl,Fintype.card_fin,sizeC] at h2
  rw [cardY] at lost
  have ge : c ≤ n := by rw [Nat.add_mul,Nat.one_mul] at room; omega
  have eq : n-(c-2) = (n-c)+2 := by omega
  rw [eq, Nat.choose_succ_succ (n-c+1) p,Nat.choose_succ_succ (n-c) p,
    show (n-c+1).choose p = (n-c).choose (p-1) + (n-c).choose p by
      simpa [Nat.sub_add_cancel hp] using Nat.choose_succ_succ (n-c) (p-1)]
  change F.card ≤ n.choose (p+1) - (((n-c).choose (p-1) + (n-c).choose p) +
    ((n-c).choose p + (n-c).choose (p+1)))
  omega

/-- A family with matching number at most `s` and a cover of size at most `s+2`
has at most as many edges as an `s`-star on every ground set of size at least `r(s+2)`. -/
theorem star_bound_of_cover_succ_two {n r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s)
    (room : r*(s+2) ≤ n) (F : Finset (Finset (Fin n))) (rank : ∀ E ∈ F, E.card=r)
    (free : ¬ F.HasHypergraphMatching (s+1)) (C : Finset (Fin n)) (size : C.card ≤ s+2)
    (cover : ∀ E ∈ F, ∃ x ∈ C, x ∈ E) : F.card ≤ n.choose r - (n-s).choose r := by
  have enough := Nat.mul_le_mul_right (s+2) hr
  obtain ⟨B, sub, _, card⟩ := exists_subsuperset_card_eq (subset_univ C) size
    (by simp only [card_univ,Fintype.card_fin]; omega)
  have eq : r-1+1 = r := by omega
  have h := cover_bound (c:=s+2) (p:=r-1) (by omega) (by omega) (by rwa [eq]) F
    (fun E he => by rw [eq]; exact rank E he) (by simpa using free) B card
    (fun E he => by obtain ⟨x,hx,hE⟩ := cover E he; exact ⟨x,sub hx,hE⟩)
  simpa only [eq,Nat.add_sub_cancel] using h

end NearStarCover

namespace NearStarCover

open Finset

/-- A cover of the full row covers the entire upward-closed model whenever the
vertices outside the cover can accommodate one full edge. -/
theorem cover_propagates {α : Type*} [DecidableEq α] (B C : Finset α)
    (K : Finset (Finset α)) (r : ℕ) (room : r ≤ (B \ C).card)
    (rank : ∀ T ∈ K, T ⊆ B ∧ T.card ≤ r)
    (up : ∀ T ∈ K, ∀ E ⊆ B, T ⊆ E → E.card ≤ r → E ∈ K)
    (covered : ∀ E ∈ K, E.card = r → ∃ x ∈ C, x ∈ E) :
    ∀ T ∈ K, ∃ x ∈ C, x ∈ T := by
  intro T ht
  by_contra! misses
  have sub : T ⊆ B \ C := fun x hx => mem_sdiff.mpr ⟨(rank T ht).1 hx, fun h => misses x h hx⟩
  obtain ⟨E,ext,inside,full⟩ := exists_subsuperset_card_eq sub (rank T ht).2 room
  have hE := up T ht E (inside.trans sdiff_subset) ext full.le
  obtain ⟨x,hx,mem⟩ := covered E hE full
  exact (mem_sdiff.mp (inside mem)).2 hx

/-- The binomial completion weight satisfies the star bound if the full row
of the saturated model admits a cover of size at most `s+2`. -/
theorem weighted_star_of_full_cover {n r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (space : r*(s+1) ≤ n)
    (B C : Finset (Fin n)) (K : Finset (Finset (Fin n))) (hC : C.card ≤ s+1 ∨ (r*(s+2) ≤ n ∧ C.card ≤ s+2))
    (room : r ≤ (B \ C).card)
    (sized : ∀ T ∈ K, T ⊆ B ∧ T.Nonempty ∧ T.card ≤ r)
    (up : ∀ T ∈ K, ∀ E ⊆ B, T ⊆ E → E.card ≤ r → E ∈ K)
    (free : ¬ K.HasHypergraphMatching (s+1))
    (covered : ∀ E ∈ K, E.card = r → ∃ x ∈ C, x ∈ E) :
    (∑ T ∈ K, (n-B.card).choose (r-T.card)) ≤ n.choose r - (n-s).choose r := by
  classical
  have covers := cover_propagates B C K r room (fun T hT => ⟨(sized T hT).1,(sized T hT).2.2⟩)
    up covered
  let row (T : Finset (Fin n)) := (Bᶜ.powersetCard (r-T.card)).image (T ∪ ·)
  let F := K.biUnion row
  have parts (T) (hT : T ∈ K) (U) (hU : U ∈ Bᶜ.powersetCard (r-T.card)) :
      (T ∪ U) ∩ B = T ∧ (T ∪ U) \ B = U := by
    have inB := (sized T hT).1
    have outB (x) (hx : x ∈ U) := mem_compl.mp ((mem_powersetCard.mp hU).1 hx)
    constructor <;> ext x <;> simp only [mem_inter,mem_sdiff,mem_union] <;>
      have ht := fun (hx : x ∈ T) => inB hx <;> have hu := outB x <;> tauto
  have trace (T) (hT : T ∈ K) (E) (he : E ∈ row T) : E ∩ B = T := by
    obtain ⟨U, hU, rfl⟩ := mem_image.mp he
    exact (parts T hT U hU).1
  have projected (E) (he : E ∈ F) : E ∩ B ∈ K := by
    obtain ⟨T, ht, hrow⟩ := mem_biUnion.mp he
    rwa [trace T ht E hrow]
  have exactCard : F.card = ∑ T ∈ K, (n-B.card).choose (r-T.card) := by
    rw [show F = K.biUnion row from rfl, card_biUnion (fun T hT D hD ne =>
      disjoint_left.mpr fun E hE hE' => ne ((trace T hT E hE).symm.trans (trace D hD E hE')))]
    apply sum_congr rfl
    intro T ht
    change ((Bᶜ.powersetCard (r-T.card)).image (T ∪ ·)).card = _
    rw [card_image_of_injOn, card_powersetCard, card_compl,Fintype.card_fin]
    intro U hu V hv eq
    exact (parts T ht U hu).2.symm.trans ((congrArg (· \ B) eq).trans (parts T ht V hv).2)
  have rank (E) (he : E ∈ F) : E.card=r := by
    obtain ⟨T,ht,hrow⟩ := mem_biUnion.mp he
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hrow
    have dis : Disjoint T U := disjoint_left.mpr fun x hx hx' =>
      mem_compl.mp ((mem_powersetCard.mp hu).1 hx') ((sized T ht).1 hx)
    rw [card_union_of_disjoint dis,(mem_powersetCard.mp hu).2]
    have := (sized T ht).2.2
    omega
  have noMatch : ¬ F.HasHypergraphMatching (s+1) := by
    rintro ⟨M, hM, card, dis⟩
    have inj : Set.InjOn (· ∩ B) (↑M : Set (Finset (Fin n))) := by
      intro E he D hd eq
      by_contra ne
      obtain ⟨x,hx⟩ := (sized _ (projected E (hM he))).2.1
      change E ∩ B = D ∩ B at eq
      exact disjoint_left.mp (dis he hd ne) (mem_inter.mp hx).1 (mem_inter.mp (eq ▸ hx)).1
    apply free
    refine ⟨M.image (· ∩ B), image_subset_iff.mpr (fun E h => projected E (hM h)),
      (card_image_of_injOn inj).trans card, ?_⟩
    intro T ht U hu ne
    obtain ⟨E,he,rfl⟩ := mem_image.mp ht
    obtain ⟨V,hv,rfl⟩ := mem_image.mp hu
    exact (dis he hv (fun h => ne (h ▸ rfl))).mono inter_subset_left inter_subset_left
  rw [← exactCard]
  have uniform_bound (h : ∀ E ∈ F, ∃ x ∈ C, x ∈ E) :
      F.card ≤ n.choose r - (n-s).choose r := by
    rcases hC with small | ⟨enough,big⟩
    · have z := SmallCover.star_bound_of_small_cover (by omega : 0 < r) space F rank noMatch C small h
      have fit := (Nat.le_mul_of_pos_left (s+1) (by omega : 0 < r)).trans space
      rwa [show n-(s+1)+1=n-s by omega] at z
    · exact star_bound_of_cover_succ_two hr hs enough F rank noMatch C big h
  apply uniform_bound
  intro E hE
  obtain ⟨x,hx,inside⟩ := covers _ (projected E hE)
  exact ⟨x,hx,(mem_inter.mp inside).1⟩

/-- The room needed to propagate the cover is automatic on the matching core. -/
theorem room_on_core {α : Type*} [DecidableEq α] (B C : Finset α) (r s : ℕ)
    (hr : 3 ≤ r) (hs : 2 ≤ s) (core : B.card=r*(s+1)-1) (size : C.card ≤ s+2) :
    r ≤ (B \ C).card := by
  have inCover := card_le_card (inter_subset_right : B ∩ C ⊆ C)
  have diff := card_sdiff_add_card_inter B C
  have prod := Nat.mul_le_mul_right s hr
  rw [Nat.mul_succ] at core
  omega

end NearStarCover

open Finset Erdos1020 OMA.R_Erdos1020_erdos_1020_R3.Boundary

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


/-- Passage from arbitrary matching-free families to their two uniform rows. -/
private theorem from_rows {n r s bound : ℕ} (hr : 3 ≤ r) (hs : 2 ≤ s) (lo : r*(s+1) ≤ n)
    (star_le : n.choose r-(n-s).choose r ≤ bound)
    (estimate : ∀ (B : Finset (Fin n)) (A P D : Finset (Finset (Fin n))),
      B.card = r*(s+1)-1 → A ⊆ B.powersetCard r → P ⊆ B.powersetCard (r-1) →
      A.HasHypergraphMatching s →
      (∀ R, R ∈ P ↔ R ∈ B.powersetCard (r-1) ∧ ¬ (A.filter (Disjoint R)).HasHypergraphMatching s) →
      (∀ R ∈ P, ∀ E ∈ B.powersetCard r, R ⊆ E → E ∈ A) →
      (∀ T, T ∈ D ↔ T ⊆ B ∧ T.card < r ∧ ∀ R ∈ B.powersetCard (r-1), T ⊆ R → R ∈ P) →
      let K := A ∪ D
      (∀ T ∈ K, T ⊆ B ∧ T.Nonempty ∧ T.card ≤ r) →
      (∀ T ∈ K, ∀ U ⊆ B, T ⊆ U → U.card ≤ r → U ∈ K) →
      ¬ K.HasHypergraphMatching (s+1) → K.filter (fun T => T.card=r-1) = P →
      (∀ C ⊆ B, (C.card ≤ s+1 ∨ (r*(s+2) ≤ n ∧ C.card ≤ s+2)) → ∃ E ∈ A, Disjoint C E) →
      (∑ T ∈ K, (n-B.card).choose (r-T.card)) ≤ bound) :
    f n r (s+1) ≤ bound := by
  classical
  apply CrossoverTrace.f_le_of_weighted_trace hr (by omega) lo
  intro B G size sized _ free
  obtain ⟨A,P,model⟩ := UniformResiduals.exists_model B G r s (by omega) size sized free
  extract_lets K at model
  obtain ⟨hA,hP,full,crit,extP,sub,ranks,up,hfree,fullRow,pen⟩ := model
  let D := B.powerset.filter (fun T => T.card < r ∧ ∀ R ∈ B.powersetCard (r-1), T ⊆ R → R ∈ P)
  have spec (T) : T ∈ D ↔ T ⊆ B ∧ T.card < r ∧ ∀ R ∈ B.powersetCard (r-1), T ⊆ R → R ∈ P := by
    simp only [D,mem_filter,mem_powerset]
  have eqK : A ∪ D = K := by ext T; simp only [K,D,mem_union,mem_filter]
  apply (sum_le_sum_of_subset_of_nonneg (f := fun T : Finset (Fin n) => (n-B.card).choose (r-T.card))
    sub (fun _ _ _ => Nat.zero_le _)).trans
  have cap := estimate B A P D size hA hP full crit extP spec
  dsimp only at cap
  rw [eqK] at cap
  by_cases wide : ∀ C ⊆ B, (C.card ≤ s+1 ∨ (r*(s+2) ≤ n ∧ C.card ≤ s+2)) →
      ∃ E ∈ A, Disjoint C E
  · exact cap ranks up hfree pen wide
  push Not at wide
  obtain ⟨C,_,cardC,hits⟩ := wide
  have limit : C.card ≤ s+2 := by rcases cardC with h | h <;> omega
  have space := NearStarCover.room_on_core B C r s hr hs size limit
  apply (NearStarCover.weighted_star_of_full_cover (by omega : 2 ≤ r) hs lo B C K cardC
    space ranks up hfree ?_).trans star_le
  intro E hE cardE
  have inA : E ∈ A := by
    rw [← fullRow]
    exact mem_inter.mpr ⟨hE, mem_powersetCard.mpr ⟨(ranks E hE).1,cardE⟩⟩
  exact not_disjoint_iff.mp (hits E inA)

/-- With at most two disjoint punctures, the smaller matching problem pays
every trace, including those two or more ranks below the full row. -/
private theorem clique_from_pair {n r s q : ℕ} (B : Finset (Fin n)) (K : Finset (Finset (Fin n)))
    (hr : 3 ≤ r) (hs : 4 ≤ s) (size : B.card=r*(s+1)-1) (tail : 2*q ≤ s)
    (ranks : ∀ T ∈ K, T ⊆ B ∧ T.Nonempty ∧ T.card ≤ r)
    (up : ∀ T ∈ K, ∀ U ⊆ B, T ⊆ U → U.card ≤ r → U ∈ K)
    (free : ¬ K.HasHypergraphMatching (s+1))
    (noThree : ¬ (K.filter (fun T => T.card=r-1)).HasHypergraphMatching 3)
    (smaller : let t := s-1
      let N := r*t+1
      f N r t ≤ max ((r*t-1).choose r) (N.choose r-(N-t+1).choose r)) :
    (∑ T ∈ K, q.choose (r-T.card)) ≤ B.card.choose r := by
  classical
  obtain ⟨p,rfl⟩ : ∃ p, r=p+1 := ⟨r-1,by omega⟩
  rw [Nat.add_sub_cancel] at noThree
  have covered := PunctureMoments.no_three_on B p s q (by omega) hs tail size K
    (fun T h => (ranks T h).1) free
    (fun T h hc x hx fresh => up T h (insert x T) (insert_subset hx (ranks T h).1)
      (subset_insert _ _) (by rw [card_insert_of_notMem fresh]; omega)) noThree smaller
  let A := B.powersetCard (p+1) ∩ K
  let D := K.filter (fun T => T.card < p+1)
  have union : A ∪ D = K := by
    ext T
    constructor
    · intro h
      exact (mem_union.mp h).elim (fun ha => (mem_inter.mp ha).2) (fun hd => (mem_filter.mp hd).1)
    · intro h
      by_cases lt : T.card < p+1
      · exact mem_union_right _ (mem_filter.mpr ⟨h,lt⟩)
      · have bound := (ranks T h).2.2
        exact mem_union_left _ (mem_inter.mpr ⟨mem_powersetCard.mpr ⟨(ranks T h).1,by omega⟩,h⟩)
  have split := sum_full_proper B A D (fun _ h => (mem_inter.mp h).1)
    (fun _ h => (mem_filter.mp h).2) q
  rw [union] at split
  have costs := StarDescent.proper_layers K (p+1) (fun j => q.choose (p+1-j))
  have counts := card_sdiff_add_card_inter (B.powersetCard (p+1)) K
  rw [card_powersetCard] at counts
  change _ + A.card = _ at counts
  change (∑ T ∈ D, q.choose (p+1-T.card)) = _ at costs
  omega

/-- Count the newly available completions after adding one tail vertex. -/
private theorem pascal_cost {n r : ℕ} (D : Finset (Finset (Fin n))) (q : ℕ)
    (short : ∀ T ∈ D, T.card < r) :
    (∑ T ∈ D, (q+1).choose (r-T.card)) =
      (∑ T ∈ D, q.choose (r-T.card)) + ∑ T ∈ D, q.choose (r-1-T.card) := by
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro T ht
  have c := short T ht
  have step := Nat.choose_succ_succ q (r-1-T.card)
  rw [show (r-1-T.card).succ = r-T.card by omega] at step
  exact step.trans (Nat.add_comm _ _)


private theorem propagate_star {r k t n : ℕ} (hr : 3 ≤ r) (hk : 3 ≤ k)
    (ht : r*k ≤ t) (hn : t ≤ n) (base : f t r k ≤ t.choose r - (t-k+1).choose r)
    (lower : ∀ j, 3 ≤ j → j < r → ∀ m, j*k-1 ≤ m → f m j k = max ((j*k-1).choose j) (m.choose j-(m-k+1).choose j)) :
    f n r k ≤ n.choose r - (n-k+1).choose r := by
  by_cases three : r = 3
  · subst r
    exact Shifting.from_base k (by omega) t ht base n hn
  obtain ⟨p,rfl⟩ : ∃ p, r = p+1 := ⟨r-1, by omega⟩
  have hkn : k ≤ (p+1)*k := Nat.le_mul_of_pos_left k (by omega)
  have base' : f t (p+1) k + (t-(k-1)).choose (p+1) ≤ t.choose (p+1) := by
    have hle := Nat.choose_le_choose (p+1) (show t-k+1 ≤ t by omega)
    rw [show t-(k-1) = t-k+1 by omega]
    omega
  apply Shifting.f_of_support (p+1) k n _ (by omega) (by omega)
  intro L hL shifted free
  apply Shifting.support_step k p (by omega) ((p+1)*k) t ht ht _ base' n hn le_rfl L hL shifted free
  intro m hm hmn G hG _ hGM
  rw [Nat.succ_mul] at hm
  have dom := star_large p k m (by omega) (by omega) (by omega)
  have rankBound := lower p (by omega) (by omega) m (by omega)
  rw [max_eq_right dom] at rankBound
  have bound := (Shifting.transport m p k hmn G hG hGM).trans rankBound.le
  have hle := Nat.choose_le_choose p (show m-k+1 ≤ m by omega)
  rw [show m-(k-1) = m-k+1 by omega]
  omega



namespace CompletedResiduals

open Finset

theorem local_bound {N : ℕ} (U : Finset (Fin N)) (H M : Finset (Finset (Fin N)))
    (r k z : ℕ) (room : U.card + z ≤ N)
    (sized : ∀ T ∈ H, T.Nonempty ∧ T.card ≤ r)
    (sub : M ⊆ H) (matching : (↑M : Set (Finset (Fin N))).Pairwise Disjoint)
    (outside : ∀ T ∈ M, Disjoint T U) (free : ¬ H.HasHypergraphMatching (M.card+k)) :
    U.card.choose r +
        ∑ j ∈ range r, ((U.powersetCard j) ∩ H).card * z.choose (r-j) ≤
      ((U.powersetCard r) \ H).card + Erdos1020.f (U.card+z) r k := by
  classical
  let L := H.filter (· ⊆ U)
  have rank (T) (ht : T ∈ L) : T ⊆ U ∧ T.Nonempty ∧ T.card ≤ r :=
    ⟨(mem_filter.mp ht).2, sized T (mem_filter.mp ht).1⟩
  have freeL : ¬ L.HasHypergraphMatching k := by
    rintro ⟨J, hj, cj, pj⟩
    have cross {A D} (ha : A ∈ M) (hd : D ∈ J) : Disjoint A D :=
      (outside A ha).mono_right (rank D (hj hd)).1
    have apart : Disjoint M J := disjoint_left.mpr fun T ht hu =>
      (sized T (sub ht)).1.ne_empty (disjoint_self.mp (cross ht hu))
    apply free
    refine ⟨M ∪ J, union_subset sub (hj.trans (filter_subset _ _)), ?_, ?_⟩
    · rw [card_union_of_disjoint apart, cj]
    · intro A ha D hd ne
      rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hd with hd | hd
      · exact matching ha hd ne
      · exact cross ha hd
      · exact (cross hd ha).symm
      · exact pj ha hd ne
  have bound := PrimaryStar.weight_le_extremal U L r k z room rank freeL
  have split := StarDescent.proper_layers L (r+1) (fun j => z.choose (r-j))
  have allRows : L.filter (fun T => T.card < r+1) = L :=
    filter_eq_self.mpr fun T ht => Nat.lt_succ_of_le (rank T ht).2.2
  have row (j : ℕ) : L.filter (fun T => T.card = j) = U.powersetCard j ∩ H := by
    ext T
    simp only [L, mem_filter, mem_inter, mem_powersetCard]
    tauto
  simp only [allRows, sum_range_succ, row, Nat.sub_self, Nat.choose_zero_right,
    Nat.mul_one] at split
  rw [split] at bound
  have count := card_sdiff_add_card_inter (U.powersetCard r) H
  rw [card_powersetCard] at count
  omega

end CompletedResiduals

namespace CompletedIncidences

open Finset OMA.R_Erdos1020_erdos_1020_R3.Boundary

private theorem perm_within {α : Type*} [Fintype α] [DecidableEq α] (S A B : Finset α)
    (ha : A ⊆ S) (hb : B ⊆ S) (same : A.card=B.card) :
    ∃ σ : Equiv.Perm α, A.map σ.toEmbedding=B ∧ ∀ x ∉ S, σ x=x := by
  classical
  let A' := A.subtype (· ∈ S)
  let B' := B.subtype (· ∈ S)
  have hc : A'.card=B'.card := by
    simpa [A', B', card_subtype, filter_true_of_mem (fun _ hx => ha hx),
      filter_true_of_mem (fun _ hx => hb hx)] using same
  obtain ⟨τ, ht⟩ := D_exists_perm A' B' hc
  let σ := Equiv.Perm.ofSubtype τ
  refine ⟨σ, eq_of_subset_of_card_le ?_ (by rw [card_map, same]), ?_⟩
  · intro x h
    obtain ⟨a, ain, rfl⟩ := mem_map.mp h
    let a' : ↥S := ⟨a, ha ain⟩
    have h' : τ a' ∈ B' := ht ▸ (mem_map.mpr ⟨a', mem_subtype.mpr ain, rfl⟩ :
      τ a' ∈ A'.map τ.toEmbedding)
    simpa [σ, Equiv.Perm.ofSubtype_apply_of_mem τ (ha ain), a'] using (mem_subtype.mp h')
  · exact fun _ hx => Equiv.Perm.ofSubtype_apply_of_not_mem τ hx

/-- Exact conditional-cell identity: summing the number of marked sets in a
uniform layer over a permutation event equals the layer size times the number
of permutations marking any one fixed cell. The event need only be invariant
under permutations supported on the remaining vertices. -/
theorem marked_cell_identity {α : Type*} [Fintype α] [DecidableEq α]
    (S E : Finset α) (j : ℕ) (he : E ∈ S.powersetCard j)
    (F : Finset (Equiv.Perm α)) (marked : Finset α → Prop) [DecidablePred marked]
    (closed : ∀ π ∈ F, ∀ σ : Equiv.Perm α, (∀ x ∉ S, σ x=x) → σ.trans π ∈ F) :
    (∑ π ∈ F, ((S.powersetCard j).filter (fun B => marked (B.map π.toEmbedding))).card) =
      S.card.choose j*(F.filter (fun π => marked (E.map π.toEmbedding))).card := by
  classical
  let n (B : Finset α) := (F.filter (fun π => marked (B.map π.toEmbedding))).card
  have eq (B) (hb : B ∈ S.powersetCard j) : n B=n E := by
    obtain ⟨σ, moves, fix⟩ := perm_within S E B (mem_powersetCard.mp he).1
      (mem_powersetCard.mp hb).1 ((mem_powersetCard.mp he).2.trans (mem_powersetCard.mp hb).2.symm)
    have back : ∀ x ∉ S, σ.symm x=x := by
      intro x hx
      apply σ.injective
      rw [σ.apply_symm_apply,fix x hx]
    have step (π : Equiv.Perm α) : E.map (σ.trans π).toEmbedding = B.map π.toEmbedding := by
      rw [← moves,map_map]; rfl
    apply card_bij (fun π _ => σ.trans π)
    · intro π h
      exact mem_filter.mpr ⟨closed π (mem_filter.mp h).1 σ fix, by rw [step]; exact (mem_filter.mp h).2⟩
    · intro π _ τ _ h
      ext x
      have z := congrArg (fun f : Equiv.Perm α => f (σ.symm x)) h
      simpa using z
    · intro π h
      have cancel : σ.trans (σ.symm.trans π)=π := by ext x; simp
      refine ⟨σ.symm.trans π, mem_filter.mpr ⟨closed π (mem_filter.mp h).1 _ back, ?_⟩, cancel⟩
      rw [← step,cancel]
      exact (mem_filter.mp h).2
  simp_rw [card_filter]
  rw [sum_comm]
  calc
    _ = ∑ B ∈ S.powersetCard j, n B := sum_congr rfl (fun _ _ => (card_filter _ _).symm)
    _ = ∑ _B ∈ S.powersetCard j, n E := sum_congr rfl eq
    _ = _ := by simp only [sum_const,card_powersetCard,smul_eq_mul,n,card_filter]

end CompletedIncidences

namespace CompletedIncidences

open Finset

/-- Apply the local theorem after enlarging the label type by z. This removes
the ambient-room restriction for an auxiliary tail of any requested length. -/
theorem singleton_local {α : Type*} [Fintype α] [DecidableEq α]
    (U T : Finset α) (H : Finset (Finset α)) (r k z : ℕ) (hT : T ∈ H)
    (outside : Disjoint T U) (sized : ∀ E ∈ H, E.Nonempty ∧ E.card ≤ r)
    (free : ¬ H.HasHypergraphMatching (k+1)) :
    U.card.choose r+(∑ j ∈ range r, (U.powersetCard j ∩ H).card*z.choose (r-j)) ≤
      (U.powersetCard r \ H).card + Erdos1020.f (U.card+z) r k := by
  classical
  let n := Fintype.card α+z
  let e : α ↪ Fin n := (Fintype.equivFin α).toEmbedding.trans (Fin.castLEEmb (Nat.le_add_right _ z))
  let lift : Finset α ↪ Finset (Fin n) := (mapEmbedding e).toEmbedding
  let V := U.map e
  let G := H.map lift
  let M : Finset (Finset (Fin n)) := {lift T}
  have vh : V.card=U.card := card_map _
  have room : V.card+z ≤ n := by rw [vh]; exact Nat.add_le_add_right (card_le_univ U) _
  have rank (E) (he : E ∈ G) : E.Nonempty ∧ E.card ≤ r := by
    obtain ⟨D,hd,rfl⟩ := mem_map.mp he
    obtain ⟨non,sz⟩ := sized D hd
    exact ⟨non.map, (card_map _).trans_le sz⟩
  have sub : M ⊆ G := singleton_subset_iff.mpr (mem_map.mpr ⟨T,hT,rfl⟩)
  have pair : (M : Set (Finset (Fin n))).Pairwise Disjoint := by simp [M]
  have dis (E) (he : E ∈ M) : Disjoint E V := by
    rw [mem_singleton.mp he]
    exact (disjoint_map _).mpr outside
  have nf : ¬ G.HasHypergraphMatching (M.card+k) := by
    rintro ⟨J,subJ,hc,hd⟩
    obtain ⟨L,subL,eq⟩ := subset_map_iff.mp subJ
    rw [eq,card_map] at hc
    rw [eq] at hd
    have mk : M.card+k=k+1 := by simp [M,Nat.add_comm]
    apply free
    refine ⟨L,subL,hc.trans mk,?_⟩
    intro a ha b hb hne
    exact (disjoint_map e).mp (hd (mem_map.mpr ⟨a,ha,rfl⟩) (mem_map.mpr ⟨b,hb,rfl⟩)
      (lift.injective.ne hne))
  have row (j : ℕ) : (V.powersetCard j ∩ G).card=(U.powersetCard j ∩ H).card := by
    change ((U.map e).powersetCard j ∩ H.map lift).card=_
    rw [powersetCard_map, ← Finset.map_inter, card_map]
  have holes : (V.powersetCard r \ G).card=(U.powersetCard r \ H).card := by
    change ((U.map e).powersetCard r \ H.map lift).card=_
    rw [powersetCard_map, ← Finset.map_sdiff, card_map]
  simpa only [vh,row,holes] using
    CompletedResiduals.local_bound V G M r k z room rank sub pair dis nf

end CompletedIncidences

namespace CompletedResiduals.FiveBlocks

open Finset
open scoped Classical
universe u

set_option maxHeartbeats 4000000 in
theorem five_pays {α₀ : Type u} [Fintype α₀] [DecidableEq α₀] (a₀ q₀ : ℕ) (ha₀ : 1 ≤ a₀)
    (size₀ : Fintype.card α₀ = 6*(a₀+2)-1) (tail₀ : q₀ ≤ 2) (H₀ : Finset (Finset α₀))
    (sized₀ : ∀ E ∈ H₀, E.Nonempty ∧ E.card ≤ a₀+2)
    (free₀ : ¬ H₀.HasHypergraphMatching 6)
    (up₀ : ∀ T ∈ H₀, T.card < a₀+2 → ∀ x : α₀, x ∉ T → insert x T ∈ H₀)
    (smaller₀ : (∀ n, n = 5*(a₀+2)+1 ∨ n = 5*(a₀+2)+2 → Erdos1020.f n (a₀+2) 5 ≤ max ((5*(a₀+2)-1).choose (a₀+2)) (n.choose (a₀+2) - (n-4).choose (a₀+2)))) :
    (∑ j ∈ range (a₀+2), (H₀.filter (fun T => T.card=j)).card*q₀.choose (a₀+2-j)) ≤
      ((univ : Finset α₀).powersetCard (a₀+2) \ H₀).card := by
  classical
  let Block (α : Type u) (a : ℕ) :=
    {b : Finset α × Finset α × Finset α //
      b.1 ⊆ b.2.1 ∧ b.2.1 ⊆ b.2.2 ∧ b.1.card=a ∧ b.2.1.card=a+1 ∧ b.2.2.card=a+2}
  let blockDeep {α : Type u} {a : ℕ} (A : Block α a) := A.val.1
  let blockShort {α : Type u} {a : ℕ} (A : Block α a) := A.val.2.1
  let blockFull {α : Type u} {a : ℕ} (A : Block α a) := A.val.2.2
  have deepSub {α : Type u} {a : ℕ} (A : Block α a) : blockDeep A ⊆ blockShort A := A.property.1
  have shortSub {α : Type u} {a : ℕ} (A : Block α a) : blockShort A ⊆ blockFull A := A.property.2.1
  have deepCard {α : Type u} {a : ℕ} (A : Block α a) : (blockDeep A).card=a := A.property.2.2.1
  have shortCard {α : Type u} {a : ℕ} (A : Block α a) : (blockShort A).card=a+1 := A.property.2.2.2.1
  have fullCard {α : Type u} {a : ℕ} (A : Block α a) : (blockFull A).card=a+2 := A.property.2.2.2.2
  let event  {α : Type u} [Fintype α] [DecidableEq α]
      (H : Finset (Finset α)) (A : Finset α) (absent : Finset (Finset α)) :
      Finset (Equiv.Perm α) :=
    univ.filter fun π : Equiv.Perm α =>
      A.map π.toEmbedding ∈ H ∧ ∀ T ∈ absent, T.map π.toEmbedding ∉ H
  have mem_event  {α : Type u} [Fintype α] [DecidableEq α]
      (H : Finset (Finset α)) (A : Finset α) (absent : Finset (Finset α)) (π : Equiv.Perm α) :
      π ∈ event H A absent ↔ A.map π.toEmbedding ∈ H ∧ ∀ T ∈ absent, T.map π.toEmbedding ∉ H := by
    simp [event]
  let joint  {α : Type u} [DecidableEq α]
      (F : Finset (Equiv.Perm α)) (H : Finset (Finset α)) (B : Finset α) : ℕ :=
    (F.filter fun π => B.map π.toEmbedding ∈ H).card
  have three_rows  {α : Type u} [Fintype α] [DecidableEq α]
      (U T : Finset α) (H : Finset (Finset α)) (a k z : ℕ)
      (hit : T ∈ H) (dis : Disjoint T U) (sized : ∀ E ∈ H, E.Nonempty ∧ E.card ≤ a+2)
      (free : ¬ H.HasHypergraphMatching (k+1)) :
      (U.powersetCard (a+2) ∩ H).card +
        (U.powersetCard (a+1) ∩ H).card*z +
        (U.powersetCard a ∩ H).card*z.choose 2 ≤ Erdos1020.f (U.card+z) (a+2) k := by
    have localRow := CompletedIncidences.singleton_local U T H (a+2) k z hit dis sized free
    rw [sum_range_succ,sum_range_succ] at localRow
    simp only [show a+2-(a+1)=1 by omega,show a+2-a=2 by omega,Nat.choose_one_right] at localRow
    have parts := card_sdiff_add_card_inter (U.powersetCard (a+2)) H
    rw [card_powersetCard] at parts
    omega
  have pivot_transfer  {α : Type u} [Fintype α] [DecidableEq α]
      (H : Finset (Finset α)) (A : Finset α) (absent : Finset (Finset α))
      (L B C : Finset α) (a k z : ℕ)
      (inside : ∀ T ∈ absent, T ⊆ A)
      (hL : L ∈ ((univ : Finset α) \ A).powersetCard (a+2))
      (hB : B ∈ ((univ : Finset α) \ A).powersetCard (a+1))
      (hC : C ∈ ((univ : Finset α) \ A).powersetCard a)
      (sized : ∀ E ∈ H, E.Nonempty ∧ E.card ≤ a+2) (free : ¬ H.HasHypergraphMatching (k+1)) :
      let F := event H A absent
      let N := Fintype.card α-A.card
      N.choose (a+2)*joint F H L + N.choose (a+1)*joint F H B*z +
        N.choose a*joint F H C*z.choose 2 ≤ F.card*Erdos1020.f (N+z) (a+2) k := by
    classical
    let S := (univ : Finset α) \ A
    let F := event H A absent
    have closed (π) (hπ : π ∈ F) (σ : Equiv.Perm α) (fix : ∀ x ∉ S, σ x=x) : σ.trans π ∈ F := by
      have eq (T : Finset α) (sub : T ⊆ A) : T.map (σ.trans π).toEmbedding=T.map π.toEmbedding := by
        have stable : T.map σ.toEmbedding=T := by
          apply eq_of_subset_of_card_le _ (by rw [card_map])
          intro x hx
          obtain ⟨b,hb,rfl⟩ := mem_map.mp hx
          have out : b ∉ S := fun h => (mem_sdiff.mp h).2 (sub hb)
          simpa [fix b out] using hb
        calc
          _ = (T.map σ.toEmbedding).map π.toEmbedding := by rw [map_map]; rfl
          _ = _ := by rw [stable]
      obtain ⟨yes,no⟩ := (mem_event ..).mp hπ
      exact (mem_event ..).mpr ⟨(eq A Subset.rfl).symm ▸ yes,
        fun T ht => (eq T (inside T ht)).symm ▸ no T ht⟩
    let row (π : Equiv.Perm α) (j : ℕ) :=
      ((S.powersetCard j).filter fun X => X.map π.toEmbedding ∈ H).card
    have localRow (π) (hp : π ∈ F) :
        row π (a+2) + row π (a+1)*z + row π a*z.choose 2 ≤ Erdos1020.f (S.card+z) (a+2) k := by
      let U := S.map π.toEmbedding
      have image (j : ℕ) : (U.powersetCard j ∩ H).card=row π j := by
        rw [← filter_mem_eq_inter]
        simp only [U,powersetCard_map,filter_map,card_map]
        rfl
      have dis : Disjoint (A.map π.toEmbedding) U := (disjoint_map _).mpr
        (disjoint_left.mpr fun _ ha hs => (mem_sdiff.mp hs).2 ha)
      simpa only [image,show U.card=S.card from card_map _] using
        three_rows U (A.map π.toEmbedding) H a k z ((mem_event ..).mp hp).1 dis sized free
    have total := sum_le_sum (s := F) localRow
    simp only [sum_add_distrib,← sum_mul,sum_const,smul_eq_mul] at total
    have count (X : Finset α) (j : ℕ) (hx : X ∈ S.powersetCard j) :
        (∑ π ∈ F, row π j) = S.card.choose j*joint F H X :=
      CompletedIncidences.marked_cell_identity S X j hx F (· ∈ H) closed
    rw [count L _ hL,count B _ hB,count C _ hC] at total
    simpa only [S,F,card_sdiff_of_subset (subset_univ A),card_univ] using total
  let layer {α : Type u} [DecidableEq α] {a : ℕ} (A : Block α a) (i : Fin 3) : Finset α :=
    if i=0 then (blockDeep A) else if i=1 then (blockShort A) else (blockFull A)
  let previous {α : Type u} [DecidableEq α] {a : ℕ} (A : Block α a) (i : Fin 3) : Finset (Finset α) :=
    if i=0 then ∅ else if i=1 then {(blockDeep A)} else {(blockShort A)}
  have layer_sub {α : Type u} [DecidableEq α] {a : ℕ} (A : Block α a) (i : Fin 3) : (layer A) i ⊆ (blockFull A) := by
    fin_cases i <;> simp [layer,(shortSub A),(deepSub A).trans (shortSub A)]
  have card_layer {α : Type u} [DecidableEq α] {a : ℕ} (A : Block α a) (i : Fin 3) : ((layer A) i).card=a+i.val := by
    fin_cases i <;> simp [layer,(deepCard A),(shortCard A),(fullCard A)]
  have previous_sub {α : Type u} [DecidableEq α] {a : ℕ} (A : Block α a) (i : Fin 3) :
      ∀ X ∈ (previous A) i, X ⊆ (layer A) i := by
    fin_cases i <;> simp [previous,layer,(shortSub A),(deepSub A)]
  let firstPresent {α : Type u} [DecidableEq α] {a : ℕ} [Fintype α] (A : Block α a) (H : Finset (Finset α)) (i : Fin 3) :
      Finset (Equiv.Perm α) := event H ((layer A) i) ((previous A) i)
  have mem_firstPresent_zero {α : Type u} [DecidableEq α] {a : ℕ} [Fintype α] (A : Block α a) (H : Finset (Finset α))
      (π : Equiv.Perm α) : π ∈ (firstPresent A) H 0 ↔ (blockDeep A).map π.toEmbedding ∈ H := by
    simp [firstPresent,previous,layer,mem_event]
  have mem_firstPresent_one {α : Type u} [DecidableEq α] {a : ℕ} [Fintype α] (A : Block α a) (H : Finset (Finset α))
      (π : Equiv.Perm α) : π ∈ (firstPresent A) H 1 ↔
        (blockShort A).map π.toEmbedding ∈ H ∧ (blockDeep A).map π.toEmbedding ∉ H := by
    simp [firstPresent,previous,layer,mem_event]
  have mem_firstPresent_two {α : Type u} [DecidableEq α] {a : ℕ} [Fintype α] (A : Block α a) (H : Finset (Finset α))
      (π : Equiv.Perm α) : π ∈ (firstPresent A) H 2 ↔
        (blockFull A).map π.toEmbedding ∈ H ∧ (blockShort A).map π.toEmbedding ∉ H := by
    simp [firstPresent,previous,layer,mem_event]
  have block_transfer  {α : Type u} [Fintype α] [DecidableEq α] {a : ℕ}
      (H : Finset (Finset α)) (A B : Block α a) (dis : Disjoint (blockFull A) (blockFull B))
      (i : Fin 3) (k z : ℕ) (sized : ∀ E ∈ H, E.Nonempty ∧ E.card ≤ a+2)
      (free : ¬ H.HasHypergraphMatching (k+1)) :
      let F := (firstPresent A) H i
      let N := Fintype.card α-(a+i.val)
      N.choose (a+2)*joint F H (blockFull B) + N.choose (a+1)*joint F H (blockShort B)*z +
        N.choose a*joint F H (blockDeep B)*z.choose 2 ≤ F.card*Erdos1020.f (N+z) (a+2) k := by
    have out : (blockFull B) ⊆ (univ : Finset α) \ (layer A) i := by
      intro x hx
      exact mem_sdiff.mpr ⟨mem_univ _,fun ha => disjoint_left.mp dis ((layer_sub A) i ha) hx⟩
    simpa only [(card_layer A),firstPresent] using
      pivot_transfer H ((layer A) i) ((previous A) i) (blockFull B) (blockShort B) (blockDeep B) a k z ((previous_sub A) i)
        (mem_powersetCard.mpr ⟨out,(fullCard B)⟩)
        (mem_powersetCard.mpr ⟨(shortSub B).trans out,(shortCard B)⟩)
        (mem_powersetCard.mpr ⟨(deepSub B).trans ((shortSub B).trans out),(deepCard B)⟩) sized free
  let deepResidual (a b c : ℚ) : ℚ :=
    a * (4 * (523/700) - (a+b+c-1) - (3/14)*(a+b-1))
  let shortResidual (a b c : ℚ) : ℚ :=
    b * (4 * (523/560) - (a+b+c-1) - (6/13)*(a+b-1) - (3/91)*a)
  let fullResidual (a b c : ℚ) : ℚ :=
    c * (4 - (a+b+c-1) - (1/2)*(a+b) - (1/26)*a)
  have board : ∀ a b c d : Fin 6, a.val + b.val + c.val + d.val = 5 →
      (4/3 : ℚ) * deepResidual a.val b.val c.val +
        shortResidual a.val b.val c.val + fullResidual a.val b.val c.val ≤
        4 * (d.val - (2/5 : ℚ)*(a.val+b.val) - (1/25 : ℚ)*a.val) := by
    decide +kernel
  let testCost (short deep : ℚ) (t : Fin 4) : ℚ :=
    (if t < 3 then 1 else 0) + (if t < 2 then short else 0) + (if t = 0 then deep else 0)
  let pivotCost (h : Fin 4) (upper short deep : ℚ) (u v : Fin 4) : ℚ :=
    if u = h then upper - testCost short deep v else 0
  let cliqueCost (t : Fin 4) : ℚ :=
    (if t = 3 then 1 else 0) - (if t < 2 then 2/5 else 0) - (if t = 0 then 1/25 else 0)
  let pairCost (u v : Fin 4) : ℚ :=
    (4/3) * pivotCost 0 (523/700) (3/14) 0 u v +
      pivotCost 1 (523/560) (6/13) (3/91) u v + pivotCost 2 1 (1/2) (1/26) u v
  let freq (t : Fin 5 → Fin 4) (h : Fin 4) : ℕ := (univ.filter (t · = h)).card
  have sum_labels (t : Fin 5 → Fin 4) (f : Fin 4 → ℚ) :
      ∑ i, f (t i) = ∑ h, (freq t h : ℚ) * f h := by
    classical
    conv_rhs =>
      simp only [freq, card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, sum_mul, one_mul,
        sum_filter]
    rw [sum_comm]
    simp
  have row_cost (t : Fin 5 → Fin 4) (h : Fin 4) (upper short deep : ℚ) :
      (∑ u, ∑ v ∈ univ.erase u, pivotCost h upper short deep (t u) (t v)) =
      (freq t h : ℚ) * (4 * upper - (∑ v, testCost short deep (t v)) + testCost short deep h) := by
    classical
    have atOne (u : Fin 5) :
        (∑ v ∈ univ.erase u, pivotCost h upper short deep (t u) (t v)) =
          (if t u = h then 4*upper - (∑ v, testCost short deep (t v)) + testCost short deep h else 0) := by
      by_cases hu : t u = h
      · simp only [pivotCost,hu,if_pos,sum_sub_distrib,sum_const,card_erase_of_mem (mem_univ _),
          card_univ,Fintype.card_fin,show 5-1=4 from rfl,nsmul_eq_mul]
        have er := sum_erase_add (univ : Finset (Fin 5)) (fun v => testCost short deep (t v)) (mem_univ u)
        rw [hu] at er
        push_cast
        linarith
      · simp [pivotCost,hu]
    simp_rw [atOne]
    rw [← sum_filter]
    simp [freq,mul_add]
  have pairs_on_board (t : Fin 5 → Fin 4) :
      (∑ u, ∑ v ∈ univ.erase u, pairCost (t u) (t v)) ≤ 4 * ∑ u, cliqueCost (t u) := by
    have total : ∑ h, freq t h = 5 := by
      simp only [freq,card_filter]
      rw [sum_comm]
      simp
    have sz : freq t 0 + freq t 1 + freq t 2 + freq t 3 = 5 := by
      simpa [Fin.sum_univ_four,add_assoc] using total
    let x (h : Fin 4) : Fin 6 := ⟨freq t h, by
      have := card_le_card (filter_subset (fun i => t i = h) univ)
      simpa only [freq,card_univ,Fintype.card_fin] using Nat.lt_succ_of_le this⟩
    have proof := board (x 0) (x 1) (x 2) (x 3) sz
    simp only [x, deepResidual, shortResidual, fullResidual] at proof
    simp only [pairCost,sum_add_distrib,← mul_sum,row_cost]
    simp_rw [sum_labels t]
    simp [Fin.sum_univ_four, testCost, cliqueCost] at proof ⊢
    linarith
  have pairs_average {ι : Type u} (S : Finset ι) (t : ι → Fin 5 → Fin 4)
      (deep : ∀ u v, u ≠ v → 0 ≤ ∑ i ∈ S,
        pivotCost 0 (523/700) (3/14) 0 (t i u) (t i v))
      (short : ∀ u v, u ≠ v → 0 ≤ ∑ i ∈ S,
        pivotCost 1 (523/560) (6/13) (3/91) (t i u) (t i v))
      (full : ∀ u v, u ≠ v → 0 ≤ ∑ i ∈ S,
        pivotCost 2 1 (1/2) (1/26) (t i u) (t i v)) :
      0 ≤ ∑ i ∈ S, ∑ u, cliqueCost (t i u) := by
    have hpair (u v) (hne : u ≠ v) : 0 ≤ ∑ i ∈ S, pairCost (t i u) (t i v) := by
      simp only [pairCost,sum_add_distrib,← mul_sum]
      linarith [deep u v hne,short u v hne,full u v hne]
    have pos : 0 ≤ ∑ u, ∑ v ∈ univ.erase u, ∑ i ∈ S, pairCost (t i u) (t i v) :=
      sum_nonneg fun u _ => sum_nonneg fun v hv => hpair u v (ne_of_mem_erase hv).symm
    have rearr : (∑ i ∈ S, ∑ u, ∑ v ∈ univ.erase u, pairCost (t i u) (t i v)) =
        ∑ u, ∑ v ∈ univ.erase u, ∑ i ∈ S, pairCost (t i u) (t i v) := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    have upper := sum_le_sum (s := S) (fun i _ => pairs_on_board (t i))
    rw [rearr,← mul_sum] at upper
    linarith
  let label {α : Type u} [DecidableEq α] {a : ℕ} (A : Block α a) (H : Finset (Finset α)) (π : Equiv.Perm α) : Fin 4 :=
    if (blockDeep A).map π.toEmbedding ∈ H then 0 else if (blockShort A).map π.toEmbedding ∈ H then 1
    else if (blockFull A).map π.toEmbedding ∈ H then 2 else 3
  have present_next {α : Type u} [DecidableEq α] {a : ℕ} (H : Finset (Finset α)) (X Y : Finset α)
      (up : ∀ T ∈ H, T.card < a+2 → ∀ x : α, x ∉ T → insert x T ∈ H)
      (sub : X ⊆ Y) (one : X.card+1=Y.card) (cap : Y.card ≤ a+2) (hit : X ∈ H) : Y ∈ H := by
    have wrong : ¬ Y ⊆ X := by
      intro back
      have := card_le_card back
      omega
    obtain ⟨x,hy,hx⟩ := not_subset.mp wrong
    have eq : insert x X=Y := eq_of_subset_of_card_le (insert_subset hy sub)
      (by rw [card_insert_of_notMem hx,one])
    rw [← eq]
    exact up X hit (by omega) x hx
  have monotone {α : Type u} [DecidableEq α] {a : ℕ} (A : Block α a) (H : Finset (Finset α)) (π : Equiv.Perm α)
      (up : ∀ T ∈ H, T.card < a+2 → ∀ x : α, x ∉ T → insert x T ∈ H) :
      ((blockDeep A).map π.toEmbedding ∈ H → (blockShort A).map π.toEmbedding ∈ H) ∧
      ((blockShort A).map π.toEmbedding ∈ H → (blockFull A).map π.toEmbedding ∈ H) := by
    constructor
    · apply present_next H _ _ up (map_subset_map.mpr (deepSub A))
      · simp [(deepCard A),(shortCard A)]
      · simp [(shortCard A)]
    · apply present_next H _ _ up (map_subset_map.mpr (shortSub A))
      · simp [(shortCard A),(fullCard A)]
      · simp [(fullCard A)]
  have label_tests {α : Type u} [DecidableEq α] {a : ℕ} (A : Block α a) (H : Finset (Finset α)) (π : Equiv.Perm α)
      (up : ∀ T ∈ H, T.card < a+2 → ∀ x : α, x ∉ T → insert x T ∈ H) :
      ((label A) H π < 3 ↔ (blockFull A).map π.toEmbedding ∈ H) ∧
      ((label A) H π < 2 ↔ (blockShort A).map π.toEmbedding ∈ H) ∧
      ((label A) H π = 0 ↔ (blockDeep A).map π.toEmbedding ∈ H) := by
    obtain ⟨ds,sf⟩ := (monotone A) H π up
    by_cases d : (blockDeep A).map π.toEmbedding ∈ H
    · simp [label,d,ds d,sf (ds d)]
    by_cases s : (blockShort A).map π.toEmbedding ∈ H
    · simp [label,d,s,sf s]
    by_cases f : (blockFull A).map π.toEmbedding ∈ H <;> simp [label,d,s,f]
  have label_eq_firstPresent {α : Type u} [DecidableEq α] {a : ℕ} [Fintype α] (A : Block α a) (H : Finset (Finset α))
      (π : Equiv.Perm α) (i : Fin 3)
      (up : ∀ T ∈ H, T.card < a+2 → ∀ x : α, x ∉ T → insert x T ∈ H) :
      (label A) H π = i.castSucc ↔ π ∈ (firstPresent A) H i := by
    obtain ⟨ds,sf⟩ := (monotone A) H π up
    by_cases d : (blockDeep A).map π.toEmbedding ∈ H
    · fin_cases i <;> simp [mem_firstPresent_zero,mem_firstPresent_one,mem_firstPresent_two,label,d,ds d,sf (ds d)]
    by_cases s : (blockShort A).map π.toEmbedding ∈ H
    · fin_cases i <;> simp [mem_firstPresent_zero,mem_firstPresent_one,mem_firstPresent_two,label,d,s,sf s]
    by_cases f : (blockFull A).map π.toEmbedding ∈ H <;> fin_cases i <;> simp [mem_firstPresent_zero,mem_firstPresent_one,mem_firstPresent_two,label,d,s,f]
  have sum_pivotCost  {α : Type u} [Fintype α] [DecidableEq α] {a : ℕ}
      (A B : Block α a) (H : Finset (Finset α)) (i : Fin 3) (upper short deep : ℚ)
      (up : ∀ T ∈ H, T.card < a+2 → ∀ x : α, x ∉ T → insert x T ∈ H) :
      let F := (firstPresent A) H i
      (∑ π : Equiv.Perm α, pivotCost i.castSucc upper short deep ((label A) H π) ((label B) H π)) =
        upper*F.card - (joint F H (blockFull B) + short*joint F H (blockShort B) + deep*joint F H (blockDeep B)) := by
    classical
    let F := (firstPresent A) H i
    have cell (π : Equiv.Perm α) :
        pivotCost i.castSucc upper short deep ((label A) H π) ((label B) H π) =
        if π ∈ F then upper - ((if (blockFull B).map π.toEmbedding ∈ H then 1 else 0) +
          (if (blockShort B).map π.toEmbedding ∈ H then short else 0) +
          (if (blockDeep B).map π.toEmbedding ∈ H then deep else 0)) else 0 := by
      obtain ⟨lf,ls,ld⟩ := (label_tests B) H π up
      simp only [pivotCost,testCost,F,(label_eq_firstPresent A) H π i up,lf,ls,ld]
    simp_rw [cell]
    rw [← sum_filter]
    have reduce : (univ.filter fun π : Equiv.Perm α => π ∈ F)=F := by ext; simp
    rw [reduce,sum_sub_distrib,sum_add_distrib,sum_add_distrib]
    have count (X : Finset α) (c : ℚ) :
        (∑ π ∈ F, if X.map π.toEmbedding ∈ H then c else 0)=(joint F H X : ℚ)*c := by
      rw [← sum_filter]
      simp [joint]
    rw [count,count,count]
    simp only [sum_const,nsmul_eq_mul,mul_one]
    ring
  have pivotCost_of_bounds  {α : Type u} [Fintype α] [DecidableEq α] {a : ℕ}
      (A B : Block α a) (H : Finset (Finset α)) (dis : Disjoint (blockFull A) (blockFull B))
      (i : Fin 3) (k z : ℕ) (upper short deep : ℚ)
      (up : ∀ T ∈ H, T.card < a+2 → ∀ x : α, x ∉ T → insert x T ∈ H)
      (sized : ∀ E ∈ H, E.Nonempty ∧ E.card ≤ a+2) (free : ¬ H.HasHypergraphMatching (k+1))
      (bounds : let N := Fintype.card α-(a+i.val)
        (Erdos1020.f (N+z) (a+2) k : ℚ) ≤ upper*N.choose (a+2) ∧
        short*N.choose (a+2) ≤ (z : ℚ)*N.choose (a+1) ∧
        deep*N.choose (a+2) ≤ (z.choose 2 : ℚ)*N.choose a) :
      0 ≤ ∑ π : Equiv.Perm α, pivotCost i.castSucc upper short deep ((label A) H π) ((label B) H π) := by
    let F := (firstPresent A) H i
    let N := Fintype.card α-(a+i.val)
    let C : ℚ := N.choose (a+2)
    have out : (blockFull B) ⊆ (univ : Finset α) \ (layer A) i := fun _ hx =>
      mem_sdiff.mpr ⟨mem_univ _,fun ha => disjoint_left.mp dis ((layer_sub A) i ha) hx⟩
    have space : a+2 ≤ N := by
      simpa only [(fullCard B),card_sdiff_of_subset (subset_univ _),card_univ,(card_layer A),N]
        using card_le_card out
    have cp : 0 < C := by
      dsimp only [C]
      exact_mod_cast Nat.choose_pos space
    have raw : C*(joint F H (blockFull B)) + (N.choose (a+1) : ℚ)*(joint F H (blockShort B))*z +
        (N.choose a : ℚ)*(joint F H (blockDeep B))*(z.choose 2) ≤ (F.card : ℚ)*Erdos1020.f (N+z) (a+2) k := by
      dsimp only [C,N,F]
      have h := block_transfer H A B dis i k z sized free
      dsimp only at h
      exact_mod_cast h
    obtain ⟨hu,hs,hd⟩ := bounds
    change (Erdos1020.f (N+z) (a+2) k : ℚ) ≤ upper*C at hu
    change short*C ≤ (z : ℚ)*N.choose (a+1) at hs
    change deep*C ≤ (z.choose 2 : ℚ)*N.choose a at hd
    have paid : (joint F H (blockFull B) : ℚ) + short*joint F H (blockShort B) + deep*joint F H (blockDeep B) ≤
        upper*F.card := by
      apply (mul_le_mul_iff_of_pos_left cp).mp
      nlinarith only [raw,mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg F.card),
        mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (joint F H (blockShort B))),
        mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (joint F H (blockDeep B)))]
    rw [sum_pivotCost A B H i upper short deep up]
    exact sub_nonneg.mpr paid
  let Bounds (r loss z : ℕ) (upper short deep : ℚ) : Prop :=
    let u := 5*r+loss-1
    (↑(max ((5*r-1).choose r) ((u+z).choose r - (u+z-4).choose r)) : ℚ) ≤
        upper * u.choose r ∧
      short * u.choose r ≤ (z : ℚ) * u.choose (r-1) ∧
      deep * u.choose r ≤ (z.choose 2 : ℚ) * u.choose (r-2)
  have scale {x y a b c d : ℕ} (pos : 0 < c)
      (equal : x*c = y*d) (ratio : a*c ≤ b*d) : a*y ≤ b*x := by
    by_contra! h
    have h₁ := Nat.mul_lt_mul_of_pos_right h pos
    have h₂ := Nat.mul_le_mul_left y ratio
    have h₃ := congrArg (b * ·) equal
    nlinarith only [h₁, h₂, h₃]
  have removeLower (n r a b : ℕ) (h : a*(n+1) ≤ b*(n+1-r)) :
      a*(n+1).choose r ≤ b*n.choose r :=
    scale (by omega) (Nat.choose_mul_succ_eq n r) h
  have removeUpper (n r a b : ℕ) (hr : r < n+1)
      (h : a*(n+1-r) ≤ b*(n+1)) :
      a*n.choose r ≤ b*(n+1).choose r :=
    scale (by omega) (Nat.choose_mul_succ_eq n r).symm h
  have lowerLayer (n r a b : ℕ) (hr : 0 < r) (hn : r ≤ n)
      (h : a*(n-(r-1)) ≤ b*r) : a*n.choose r ≤ b*n.choose (r-1) := by
    have eqn := (Nat.choose_succ_right_eq n (r-1)).symm
    rw [show r-1+1 = r by omega] at eqn
    exact scale (by omega) eqn h
  have upperRows (n r : ℕ) (hr : 3 ≤ r) (hn : n+3 = 5*r) :
      700 * max ((n+2).choose r) ((n+5).choose r - (n+1).choose r) ≤
          523 * (n+4).choose r ∧
      560 * max ((n+2).choose r) ((n+5).choose r - (n+1).choose r) ≤
          523 * (n+3).choose r ∧
      max ((n+2).choose r) ((n+4).choose r - n.choose r) ≤ (n+2).choose r := by
    have d₁ := removeLower n r 10 13 (by omega)
    have d₂ := removeLower (n+1) r 11 14 (by omega)
    have d₃ := removeLower (n+2) r 4 5 (by omega)
    have d₄ := removeLower (n+3) r 4 5 (by omega)
    have d₅ := removeLower (n+4) r 4 5 (by omega)
    have c₃ := removeUpper (n+2) r 5 4 (by omega) (by omega)
    have c₄ := removeUpper (n+3) r 16 13 (by omega) (by omega)
    simp only [Nat.add_assoc, Nat.reduceAdd] at d₂ d₃ d₄ d₅ c₃ c₄
    exact ⟨by omega, by omega, by omega⟩
  have lowerRows (n r : ℕ) (hr : 3 ≤ r) (hn : n+3 = 5*r) :
      3*(n+4).choose r ≤ 14*(n+4).choose (r-1) ∧
      3*(n+3).choose r ≤ 13*(n+3).choose (r-1) ∧
      3*(n+3).choose r ≤ 91*(n+3).choose (r-2) ∧
      (n+2).choose r ≤ 4*(n+2).choose (r-1) ∧
      (n+2).choose r ≤ 26*(n+2).choose (r-2) := by
    have short₁ := lowerLayer (n+4) r 3 14 (by omega) (by omega) (by omega)
    have short₂ := lowerLayer (n+3) r 3 13 (by omega) (by omega) (by omega)
    have short₃ := lowerLayer (n+2) r 1 4 (by omega) (by omega) (by omega)
    have deep₂ := lowerLayer (n+3) (r-1) 1 7 (by omega) (by omega) (by omega)
    have deep₃ := lowerLayer (n+2) (r-1) 2 13 (by omega) (by omega) (by omega)
    rw [show r-1-1 = r-2 by omega] at deep₂ deep₃
    exact ⟨short₁, short₂, by omega, by omega, by omega⟩
  have allRows (r : ℕ) (hr : 3 ≤ r) :
      Bounds r 2 1 (523/700) (3/14) 0 ∧
      Bounds r 1 2 (523/560) (6/13) (3/91) ∧
      Bounds r 0 2 1 (1/2) (1/26) := by
    let n := 5*r-3
    have hn : n+3 = 5*r := by dsimp [n]; omega
    obtain ⟨upper₁, upper₂, upper₃⟩ := upperRows n r hr hn
    obtain ⟨short₁, short₂, deep₂, short₃, deep₃⟩ := lowerRows n r hr hn
    unfold Bounds
    simp only [show 5*r+2-1 = n+4 by omega, show 5*r+1-1 = n+3 by omega,
      Nat.add_zero, show 5*r-1 = n+2 by omega, show n+4+1 = n+5 by omega,
      show n+2+2 = n+4 by omega,
      show n+5-4 = n+1 by omega, show n+4-4 = n by omega]
    simp only [show Nat.choose 1 2 = 0 by decide, show Nat.choose 2 2 = 1 by decide,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, one_mul, zero_mul, le_refl, and_true]
    repeat' apply And.intro
    all_goals try field_simp
    all_goals norm_cast <;> omega
  have row20 (r : ℕ) (hr : 3 ≤ r) : Bounds r 2 1 (523/700) (3/14) 0 :=
    (allRows r hr).1
  have row12 (r : ℕ) (hr : 3 ≤ r) : Bounds r 1 2 (523/560) (6/13) (3/91) :=
    (allRows r hr).2.1
  have row02 (r : ℕ) (hr : 3 ≤ r) : Bounds r 0 2 1 (1/2) (1/26) :=
    (allRows r hr).2.2
  have exists_blocks {α : Type u} [Fintype α] [DecidableEq α] (a : ℕ) (room : 5*(a+2) ≤ Fintype.card α) :
      ∃ B : Fin 5 → Block α a, ∀ i j, i ≠ j → Disjoint (blockFull (B i)) (blockFull (B j)) := by
    classical
    obtain ⟨F,sz,apart⟩ := D_exists_blocks (α := α) 5 (a+2) room
    have make (i : Fin 5) : ∃ B : Block α a, (blockFull B) = F i := by
      obtain ⟨P,hp,cp⟩ := exists_subset_card_eq (s := F i) (n := a+1) (by rw [sz i i.isLt]; omega)
      obtain ⟨T,ht,ct⟩ := exists_subset_card_eq (s := P) (n := a) (by omega)
      exact ⟨⟨(T,P,F i),ht,hp,ct,cp,sz i i.isLt⟩,rfl⟩
    choose B hb using make
    exact ⟨B,fun i j h => by rw [hb i,hb j]; exact apart i i.isLt j j.isLt (Fin.val_ne_of_ne h)⟩
  let density {α : Type u} [Fintype α] [DecidableEq α] (H : Finset (Finset α)) (j : ℕ) : ℚ :=
    (((univ : Finset α).powersetCard j ∩ H).card : ℚ) / (Fintype.card α).choose j
  let observed {α : Type u} [Fintype α] [DecidableEq α] (H : Finset (Finset α)) (B : Finset α) (π : Equiv.Perm α) : ℚ :=
    if B.map π.toEmbedding ∈ H then 1 else 0
  have sum_observed {α : Type u} [Fintype α] [DecidableEq α] (H : Finset (Finset α)) (B : Finset α) (j : ℕ) (sz : B.card = j) :
      ∑ π : Equiv.Perm α, observed H B π = ((Fintype.card α).factorial : ℚ) * density H j := by
    classical
    let L := (univ : Finset α).powersetCard j ∩ H
    let c := (univ.filter (fun π : Equiv.Perm α => B.map π.toEmbedding = B)).card
    have hc := D_cnt_mul B B j sz sz
    have count := D_cnt_family B L c fun T hT => D_cnt_eq B T B ((mem_powersetCard.mp (mem_inter.mp hT).1).2.trans sz.symm)
    have membership (π : Equiv.Perm α) : B.map π.toEmbedding ∈ L ↔ B.map π.toEmbedding ∈ H := by
      simp [L,sz]
    simp_rw [membership] at count
    have pos : 0 < (Fintype.card α).choose j := Nat.choose_pos (sz ▸ card_le_univ B)
    have hcast : (c : ℚ) * (Fintype.card α).choose j = (Fintype.card α).factorial := by exact_mod_cast hc
    have num : (∑ π : Equiv.Perm α, observed H B π) = (L.card : ℚ) * c := by
      have cast := congrArg (fun n : ℕ => (n : ℚ)) count
      simpa only [observed,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Nat.cast_mul] using cast
    rw [num,← hcast]
    let C : ℚ := (Fintype.card α).choose j
    have posQ : C ≠ 0 := by dsimp only [C]; exact_mod_cast pos.ne'
    change (L.card : ℚ)*c = ((c : ℚ)*C)*(L.card/C)
    calc
      _ = ((L.card : ℚ)/C*C)*c := by rw [div_mul_cancel₀ _ posQ]
      _ = _ := by ac_rfl
  have density_of_score {α : Type u} [Fintype α] [DecidableEq α] {a : ℕ} (H : Finset (Finset α)) (B : Fin 5 → Block α a)
      (t : Equiv.Perm α → Fin 5 → Fin 4)
      (score : ∀ π i, cliqueCost (t π i) =
        1 - observed H (blockFull (B i)) π - (2/5)*observed H (blockShort (B i)) π - (1/25)*observed H (blockDeep (B i)) π)
      (nonneg : 0 ≤ ∑ π : Equiv.Perm α, ∑ i, cliqueCost (t π i)) :
      density H (a+2) + (2/5)*density H (a+1) + (1/25)*density H a ≤ 1 := by
    have per (i : Fin 5) : (∑ π : Equiv.Perm α, cliqueCost (t π i)) =
        ((Fintype.card α).factorial : ℚ)*(1 - density H (a+2) -
          (2/5)*density H (a+1) - (1/25)*density H a) := by
      simp_rw [score]
      simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul,
        mul_one, ← mul_sum, sum_observed H _ _ (fullCard (B i)), sum_observed H _ _ (shortCard (B i)),
        sum_observed H _ _ (deepCard (B i))]
      ring
    rw [sum_comm] at nonneg
    simp only [per,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at nonneg
    have hpos : 0 < ((Fintype.card α).factorial : ℚ) := by exact_mod_cast Nat.factorial_pos _
    have small : 0 ≤ (1 - density H (a+2) - (2/5)*density H (a+1) - (1/25)*density H a) := by
      by_contra! neg
      have := mul_neg_of_pos_of_neg hpos neg
      linarith
    linarith
  have pays_of_density {α : Type u} [Fintype α] [DecidableEq α] (a q : ℕ) (size : Fintype.card α = 6*(a+2)-1) (tail : q ≤ 2)
      (H : Finset (Finset α))
      (bound : density H (a+2) + (2/5)*density H (a+1) + (1/25)*density H a ≤ 1) :
      (∑ j ∈ range (a+2), (H.filter (fun T => T.card=j)).card*q.choose (a+2-j)) ≤
        ((univ : Finset α).powersetCard (a+2) \ H).card := by
    classical
    let m := Fintype.card α
    let b := m.choose
    let u (j : ℕ) := ((univ : Finset α).powersetCard j ∩ H).card
    have nz (j : ℕ) (hj : j ≤ a+2) : 0 < b j := Nat.choose_pos (by dsimp [m]; omega)
    have top : b (a+2) = 5*b (a+1) := by
      have h := Nat.choose_succ_right_eq m (a+1)
      rw [show m-(a+1)=5*(a+2) by dsimp [m]; omega] at h
      apply Nat.eq_of_mul_eq_mul_right (show 0 < a+2 by omega)
      simpa only [b,mul_left_comm,mul_comm,mul_assoc] using h
    have deep : 25*b a ≤ b (a+2) := by
      have h := Nat.choose_succ_right_eq m a
      rw [show m-a=5*(a+1)+6 by dsimp [m]; omega] at h
      change b (a+1)*(a+1)=b a*(5*(a+1)+6) at h
      have small : 5*b a ≤ b (a+1) := by
        exact Nat.le_of_mul_le_mul_right
          (show 5*b a*(a+1) ≤ b (a+1)*(a+1) by nlinarith) (by omega)
      omega
    have den (j : ℕ) (hj : j ≤ a+2) : density H j*(b j : ℚ) = u j := by
      have h : (b j : ℚ) ≠ 0 := by exact_mod_cast (nz j hj).ne'
      change (u j : ℚ)/(b j : ℚ)*b j = _
      exact div_mul_cancel₀ _ h
    have den0 : 0 ≤ density H a := by unfold density; positivity
    have scaled := mul_le_mul_of_nonneg_right bound (show (0 : ℚ) ≤ b (a+2) by positivity)
    have c₁ : (b (a+2) : ℚ) = 5*b (a+1) := by exact_mod_cast top
    have c₂ : 25*(b a : ℚ) ≤ b (a+2) := by exact_mod_cast deep
    have paid : u (a+2)+2*u (a+1)+u a ≤ b (a+2) := by
      have ds := congrArg (density H (a+1) * ·) c₁
      have dd := mul_le_mul_of_nonneg_left c₂ den0
      have rat : (u (a+2) : ℚ)+2*u (a+1)+u a ≤ b (a+2) := by
        linarith only [show _ from scaled,show _ from ds,show _ from dd,den a (by omega),
          den (a+1) (by omega),den (a+2) le_rfl]
      exact_mod_cast rat
    have row (j) : (H.filter (fun T => T.card=j)).card = u j := by
      congr 1
      ext T
      simp [and_comm]
    have zeros : (∑ j ∈ range a, u j*q.choose (a+2-j)) = 0 := by
      apply sum_eq_zero
      intro j hj
      have := mem_range.mp hj
      simp [Nat.choose_eq_zero_of_lt (show q < a+2-j by omega)]
    have hq₂ : q.choose 2 ≤ 1 := by simpa using Nat.choose_le_choose 2 tail
    have deepPaid := Nat.mul_le_mul_left (u a) hq₂
    have shortPaid := Nat.mul_le_mul_left (u (a+1)) tail
    have split := card_sdiff_add_card_inter ((univ : Finset α).powersetCard (a+2)) H
    rw [card_powersetCard,card_univ] at split
    change _ + u (a+2) = b (a+2) at split
    simp only [row,sum_range_succ,zeros,zero_add,show a+2-a=2 by omega,
      show a+2-(a+1)=1 by omega,Nat.choose_one_right]
    omega
  let Smaller (r : ℕ) : Prop :=
    ∀ n, n = 5*r+1 ∨ n = 5*r+2 →
      Erdos1020.f n r 5 ≤ max ((5*r-1).choose r) (n.choose r - (n-4).choose r)
  have five_pays {α : Type u} [Fintype α] [DecidableEq α] (a q : ℕ) (ha : 1 ≤ a)
      (size : Fintype.card α = 6*(a+2)-1) (tail : q ≤ 2) (H : Finset (Finset α))
      (sized : ∀ E ∈ H, E.Nonempty ∧ E.card ≤ a+2)
      (free : ¬ H.HasHypergraphMatching 6)
      (up : ∀ T ∈ H, T.card < a+2 → ∀ x : α, x ∉ T → insert x T ∈ H)
      (smaller : Smaller (a+2)) :
      (∑ j ∈ range (a+2), (H.filter (fun T => T.card=j)).card*q.choose (a+2-j)) ≤
        ((univ : Finset α).powersetCard (a+2) \ H).card := by
    classical
    obtain ⟨B,dis⟩ := exists_blocks a (α := α) (by omega)
    let t (π : Equiv.Perm α) (i : Fin 5) := (label (B i)) H π
    have score (π : Equiv.Perm α) (i : Fin 5) : cliqueCost (t π i) =
        1 - observed H (blockFull (B i)) π - (2/5)*observed H (blockShort (B i)) π - (1/25)*observed H (blockDeep (B i)) π := by
      obtain ⟨f,s,d⟩ := (label_tests (B i)) H π up
      dsimp only [t]
      simp only [cliqueCost,observed,← f,← s,← d]
      generalize (label (B i)) H π = l
      fin_cases l <;> decide +kernel
    have localPair (i : Fin 3) (z loss : ℕ) (upper short deep : ℚ)
        (arith : i.val+loss=2) (ground : loss+z=2 ∨ loss+z=3)
        (bounds : Bounds (a+2) loss z upper short deep)
        (u v : Fin 5) (ne : u ≠ v) :
        0 ≤ ∑ π : Equiv.Perm α, pivotCost i.castSucc upper short deep (t π u) (t π v) := by
      apply pivotCost_of_bounds (B u) (B v) H (dis u v ne) i 5 z upper short deep up sized free
      let n := 5*(a+2)+loss-1
      have core : Fintype.card α-(a+i.val)=n := by dsimp [n]; omega
      have ext := smaller (n+z) (by dsimp [n]; omega)
      have extQ : (Erdos1020.f (n+z) (a+2) 5 : ℚ) ≤
          max ((5*(a+2)-1).choose (a+2)) ((n+z).choose (a+2) - (n+z-4).choose (a+2) : ℕ) := by
        exact_mod_cast ext
      obtain ⟨hu,hs,hd⟩ := bounds
      dsimp only
      rw [core]
      constructor
      · exact extQ.trans (by simpa only [Nat.cast_max] using hu)
      · simpa only [show a+2-1=a+1 by omega,show a+2-2=a by omega] using And.intro hs hd
    apply pays_of_density a q size tail H
    apply density_of_score H B t score
    apply pairs_average (univ : Finset (Equiv.Perm α)) t
    · exact localPair 0 1 2 _ _ _ (by decide) (by decide) (row20 _ (by omega))
    · exact localPair 1 2 1 _ _ _ (by decide) (by decide) (row12 _ (by omega))
    · exact localPair 2 2 0 _ _ _ (by decide) (by decide) (row02 _ (by omega))
  exact five_pays a₀ q₀ ha₀ size₀ tail₀ H₀ sized₀ free₀ up₀ smaller₀

theorem five_on {α : Type*} [DecidableEq α] (B : Finset α) (a q : ℕ)
    (ha : 1 ≤ a) (tail : q ≤ 2) (size : B.card=6*(a+2)-1) (H : Finset (Finset α))
    (sized : ∀ T ∈ H, T ⊆ B ∧ T.Nonempty ∧ T.card ≤ a+2)
    (free : ¬ H.HasHypergraphMatching 6)
    (up : ∀ T ∈ H, T.card < a+2 → ∀ x ∈ B, x ∉ T → insert x T ∈ H)
    (smaller : (∀ n, n = 5*(a+2)+1 ∨ n = 5*(a+2)+2 → Erdos1020.f n (a+2) 5 ≤ max ((5*(a+2)-1).choose (a+2)) (n.choose (a+2) - (n-4).choose (a+2)))) :
    (∑ j ∈ range (a+2), (H.filter (fun T => T.card=j)).card*q.choose (a+2-j)) ≤
      (B.powersetCard (a+2) \ H).card := by
  classical
  let e : ↥B ↪ α := Function.Embedding.subtype _
  let lift : Finset ↥B ↪ Finset α := (mapEmbedding e).toEmbedding
  let G := univ.filter (fun A : Finset ↥B => lift A ∈ H)
  have eqH : G.map lift = H := by
    ext A
    constructor
    · rintro h
      obtain ⟨T,hT,rfl⟩ := mem_map.mp h
      exact (mem_filter.mp hT).2
    · intro h
      have eq : lift (A.subtype (· ∈ B)) = A := subtype_map_of_mem (sized A h).1
      exact mem_map.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,by rwa [eq]⟩,eq⟩
  have eqL (j : ℕ) : (G.filter (fun T => T.card=j)).map lift = H.filter (fun T => T.card=j) := by
    rw [← eqH,filter_map]
    simp [lift]
  have ground : (univ : Finset ↥B).map e = B := by
    ext x
    exact ⟨fun h => by obtain ⟨y,_,rfl⟩ := mem_map.mp h; exact y.property,
      fun h => mem_map.mpr ⟨⟨x,h⟩,mem_univ _,rfl⟩⟩
  have holes : (((univ : Finset ↥B).powersetCard (a+2) \ G).map lift) = B.powersetCard (a+2) \ H := by
    rw [Finset.map_sdiff,eqH]
    exact congrArg (· \ H) ((powersetCard_map e (a+2) univ).symm.trans (by rw [ground]))
  have szG (T) (h : T ∈ G) : T.Nonempty ∧ T.card ≤ a+2 := by
    have hs := (sized _ (mem_filter.mp h).2).2
    simpa [lift] using hs
  have freeG : ¬ G.HasHypergraphMatching 6 := by
    rintro ⟨M,sub,card,dis⟩
    apply free
    refine ⟨M.map lift,eqH ▸ map_subset_map.mpr sub,card_map _ |>.trans card,?_⟩
    intro X hx Y hy ne
    obtain ⟨T,ht,rfl⟩ := mem_map.mp hx
    obtain ⟨D,hd,rfl⟩ := mem_map.mp hy
    exact (disjoint_map e).mpr (dis ht hd (fun h => ne (congrArg lift h)))
  have grow (T) (ht : T ∈ G) (hc : T.card < a+2) (x : ↥B) (hx : x ∉ T) : insert x T ∈ G := by
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    change (insert x T).map e ∈ H
    rw [map_insert]
    exact up (T.map e) (mem_filter.mp ht).2 (by simpa using hc) (e x) x.property
      (fun h => hx (by simpa using h))
  have paid := five_pays a q ha (by simpa using size) tail G szG freeG grow smaller
  have rows (j : ℕ) : (H.filter (fun T => T.card=j)).card = (G.filter (fun T => T.card=j)).card := by
    rw [← eqL j,card_map]
  simpa only [rows,← holes,card_map] using paid

theorem ordinary {n r : ℕ} (hr : 3 ≤ r) (lo : 6*r ≤ n) (hi : n ≤ 6*r+1)
    (smaller : (∀ n, n = 5*r+1 ∨ n = 5*r+2 → Erdos1020.f n r 5 ≤ max ((5*r-1).choose r) (n.choose r - (n-4).choose r))) : Erdos1020.f n r 6 = (6*r-1).choose r := by
  classical
  obtain ⟨a,rfl⟩ : ∃ a, r=a+2 := ⟨r-2,by omega⟩
  apply le_antisymm
  · apply CrossoverTrace.f_le_of_weighted_trace hr (by decide) (by omega)
    intro B G size ranks up free
    let q := n-B.card
    have size' : B.card = 6*(a+2)-1 := by omega
    have paid := five_on B a q (by omega) (by dsimp [q]; omega) size' G ranks free up smaller
    have split := StarDescent.proper_layers G (a+2+1) (fun j => q.choose (a+2-j))
    have allRows : G.filter (fun T => T.card < a+2+1) = G :=
      filter_eq_self.mpr fun T ht => Nat.lt_succ_of_le (ranks T ht).2.2
    have last : G.filter (fun T => T.card=a+2) = B.powersetCard (a+2) ∩ G := by
      ext T
      simp only [mem_filter,mem_inter,mem_powersetCard]
      exact ⟨fun h => ⟨⟨(ranks T h.1).1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
    rw [allRows,sum_range_succ,last,Nat.sub_self,Nat.choose_zero_right,Nat.mul_one] at split
    have both := card_sdiff_add_card_inter (B.powersetCard (a+2)) G
    rw [card_powersetCard,size'] at both
    change (∑ T ∈ G, q.choose (a+2-T.card)) ≤ _
    omega
  · simpa only [Nat.mul_comm (a+2) 6] using
      OMA.R_Erdos1020_erdos_1020_R3.Boundary.part1 n (a+2) 6 (by omega) (by decide) (by omega)

end CompletedResiduals.FiveBlocks


/-- Only a wide family with three disjoint punctures needs to pay the proper
completion weight at the final strictly clique-dominated ground size. -/
def H1 : Prop := ∀ r s n : ℕ, 3 ≤ r → 6 ≤ s → r*(s+1) < n → n < r*(s+1)+s/2 →
  n.choose r-(n-s).choose r < (r*(s+1)-1).choose r →
  (r*(s+1)-1).choose r ≤ (n+1).choose r-(n+1-s).choose r →
  ∀ (B : Finset (Fin n)) (A P D : Finset (Finset (Fin n))), B.card=r*(s+1)-1 →
  A ⊆ B.powersetCard r → P ⊆ B.powersetCard (r-1) → A.HasHypergraphMatching s →
  (∀ R, R ∈ P ↔ R ∈ B.powersetCard (r-1) ∧ ¬ (A.filter (Disjoint R)).HasHypergraphMatching s) →
  (∀ R ∈ P, ∀ E ∈ B.powersetCard r, R ⊆ E → E ∈ A) →
  (∀ T, T ∈ D ↔ T ⊆ B ∧ T.card < r ∧ ∀ R ∈ B.powersetCard (r-1), T ⊆ R → R ∈ P) →
  ¬ (A ∪ D).HasHypergraphMatching (s+1) → P.HasHypergraphMatching 3 →
  (∀ C ⊆ B, (C.card ≤ s+1 ∨ (r*(s+2) ≤ n ∧ C.card ≤ s+2)) → ∃ E ∈ A, Disjoint C E) →
  (∑ T ∈ D, (n-B.card).choose (r-T.card)) ≤ (B.powersetCard r \ A).card

/-- At the first star point each new completion uses the newly added vertex.
If these new completions exceed the star's lead, charge the excess to the
missing full edges left after paying all previous completions. -/
def H2 : Prop := ∀ r s n : ℕ, 3 ≤ r → 2 ≤ s → r*(s+1) < n → n ≤ r*(s+1)+s/2 →
  (r*(s+1)-1).choose r ≤ n.choose r-(n-s).choose r →
  (n-1).choose r-(n-1-s).choose r < (r*(s+1)-1).choose r →
  ∀ (B : Finset (Fin n)) (A P D : Finset (Finset (Fin n))), B.card=r*(s+1)-1 →
  A ⊆ B.powersetCard r → P ⊆ B.powersetCard (r-1) → A.HasHypergraphMatching s →
  (∀ R, R ∈ P ↔ R ∈ B.powersetCard (r-1) ∧ ¬ (A.filter (Disjoint R)).HasHypergraphMatching s) →
  (∀ R ∈ P, ∀ E ∈ B.powersetCard r, R ⊆ E → E ∈ A) →
  (∀ T, T ∈ D ↔ T ⊆ B ∧ T.card < r ∧ ∀ R ∈ B.powersetCard (r-1), T ⊆ R → R ∈ P) →
  ¬ (A ∪ D).HasHypergraphMatching (s+1) → P.HasHypergraphMatching 2 →
  (P.HasHypergraphMatching 3 ∨ s < 2*(n-B.card)) →
  (∀ C ⊆ B, (C.card ≤ s+1 ∨ (r*(s+2) ≤ n ∧ C.card ≤ s+2)) → ∃ E ∈ A, Disjoint C E) →
  let q := n-1-B.card
  let missing := (B.powersetCard r \ A).card
  let old := ∑ T ∈ D, q.choose (r-T.card)
  let gain := ∑ T ∈ D, q.choose (r-1-T.card)
  let lead := n.choose r-(n-s).choose r-B.card.choose r
  old ≤ missing → lead < gain → gain-lead ≤ missing-old

/-- At matching number four the local completion argument uses four smaller
matching instances and the smaller rank on the core. -/
def H3 : Prop := ∀ r n : ℕ, 3≤r → 5*r≤n → n≤5*r+1 →
  ((∀ w, 4*r≤w → w≤4*r+3 →
      Erdos1020.f w r 4 ≤ max ((4*r-1).choose r) (w.choose r-(w-3).choose r)) ∧
    (3≤r-1 → Erdos1020.f (5*r-1) (r-1) 5 ≤ max ((5*(r-1)-1).choose (r-1))
      ((5*r-1).choose (r-1)-(5*r-1-4).choose (r-1)))) →
  Erdos1020.f n r 5 = (5*r-1).choose r

theorem main : H1 → H2 → H3 → type_of% @Erdos1020.erdos_1020 := by
  classical
  intro cliqueCount starCount fourCount
  suffices claim : ∀ k : ℕ, 0 < k → ∀ r : ℕ, 3 ≤ r → ∀ n : ℕ, r*k-1 ≤ n →
      f n r k = max ((r*k-1).choose r) (n.choose r-(n-k+1).choose r) by
    intro r hr n k hk hn
    exact claim k hk r hr n hn
  intro k
  induction k using Nat.strong_induction_on with
  | h k smaller =>
    intro hk r
    induction r using Nat.strong_induction_on with
    | h r lower =>
      intro hr n hn
      have hkr := Nat.mul_le_mul_right k hr
      apply le_antisymm ?_ (max_le (Boundary.part1 n r k (by omega) hk hn)
        (Boundary.part2 n r k hk (by omega)))
      by_cases one : k=1
      · subst k
        rw [Boundary.zero_for_one]
        exact Nat.zero_le _
      by_cases small : n<r*k
      · have equal : n=r*k-1 := by omega
        exact (Boundary.full_family_upper n r k).trans (by rw [equal]; exact le_max_left _ _)
      by_cases two : k=2
      · subst k
        exact Boundary.case_two r n hr (by omega)
      obtain ⟨s,rfl⟩ : ∃ s, k=s+1 := ⟨k-1,by omega⟩
      have hs : 2 ≤ s := by omega
      have base := Nat.le_mul_of_pos_left (s+1) (by omega : 0<r)
      have sm : let t:=s-1
                let N:=r*t+1
                f N r t ≤ max ((r*t-1).choose r) (N.choose r-(N-t+1).choose r) :=
        (smaller (s-1) (by omega) (by omega) r hr _ (by omega)).le
      obtain ⟨v,vl,vh,after,least⟩ := Boundary.crossover r (s+1) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at vh
      have prev (above : r*(s+1)<v) : f (v-1) r (s+1) ≤ (r*(s+1)-1).choose r := by
        by_cases edge : v-1=r*(s+1)
        · rw [edge]
          exact Boundary.perfect_upper r (s+1) (by omega) (by omega)
        let m := v-1
        have before := least m (by dsimp [m]; omega) (by dsimp [m]; omega)
        have next : m+1=v := by dsimp [m]; omega
        have link : m-(s+1)+1=m-s := by dsimp [m]; omega
        have link' : v-(s+1)+1=v-s := by omega
        rw [link] at before
        have after' := after
        rw [link',← next] at after'
        have rkm : r*(s+1) < m := by dsimp [m]; omega
        have lim : m<r*(s+1)+s/2 := by dsimp [m]; omega
        have many : 4 ≤ s := by omega
        by_cases five : s=5
        · subst s
          have smallFive : (∀ n, n = 5*r+1 ∨ n = 5*r+2 → Erdos1020.f n r 5 ≤ max ((5*r-1).choose r) (n.choose r - (n-4).choose r)) := by
            intro w hw
            have hw' : r*5-1 ≤ w := by rcases hw with h | h <;> omega
            have h := (smaller 5 (by decide) (by decide) r hr w hw').le
            have w5 : 5 ≤ w := by rcases hw with h | h <;> omega
            simpa only [Nat.mul_comm r 5,show w-5+1=w-4 by omega] using h
          simpa only [Nat.reduceAdd,Nat.mul_comm r 6] using
            (CompletedResiduals.FiveBlocks.ordinary (n := m) hr (by omega)
              (by omega) smallFive).le
        by_cases four : s=4
        · subst s
          have smallFour : ((∀ w, 4*r≤w → w≤4*r+3 →
      Erdos1020.f w r 4 ≤ max ((4*r-1).choose r) (w.choose r-(w-3).choose r)) ∧
    (3≤r-1 → Erdos1020.f (5*r-1) (r-1) 5 ≤ max ((5*(r-1)-1).choose (r-1))
      ((5*r-1).choose (r-1)-(5*r-1-4).choose (r-1)))) := by
            constructor
            · intro w lo hi
              have h := (smaller 4 (by decide) (by decide) r hr w (by omega)).le
              simpa only [Nat.mul_comm r 4,show w-4+1=w-3 by omega] using h
            · refine fun (hp : 3≤r-1) => ?_
              have h := (lower (r-1) (by omega) hp (5*r-1) (by omega)).le
              simpa only [Nat.reduceAdd,Nat.mul_comm (r-1) 5,
                show 5*r-1-5+1=5*r-1-4 by omega] using h
          simpa only [Nat.reduceAdd,Nat.mul_comm r 5] using
            (fourCount r m hr (by omega) (by omega) smallFour).le
        apply from_rows hr hs rkm.le before.le
        intro B A P D core hA hP matchA crit extP spec
        dsimp only
        intro ranks up free pen wide
        by_cases triple : P.HasHypergraphMatching 3
        · have charge := cliqueCount r s m hr (by omega) rkm lim before after' B A P D core hA hP
            matchA crit extP spec free triple wide
          have split := sum_full_proper B A D hA (fun T h => ((spec T).mp h).2.1) (m-B.card)
          have size := card_sdiff_add_card_eq_card hA
          rw [card_powersetCard,core] at size
          omega
        · have bound := clique_from_pair B (A ∪ D) hr many core
            (by omega : 2*(m-B.card) ≤ s) ranks up free (by rwa [pen]) sm
          simpa only [core] using bound
      by_cases later : v ≤ n
      · have star : f v r (s+1) ≤ v.choose r-(v-(s+1)+1).choose r := by
          by_cases edge : v=r*(s+1)
          · rw [edge] at after ⊢
            exact (Boundary.perfect_upper r (s+1) (by omega) (by omega)).trans after
          have lo : r*(s+1)<v := by omega
          have before := least (v-1) (by omega) (by omega)
          have previous := prev lo
          have link : v-(s+1)+1=v-s := by omega
          have link' : v-1-(s+1)+1=v-1-s := by omega
          rw [link] at after ⊢
          rw [link'] at before
          apply from_rows hr hs lo.le le_rfl
          intro B A P D core hA hP matchA crit extP spec
          dsimp only
          intro ranks up free pen wide
          let q := v-1-B.card
          have tail : v-B.card=q+1 := by dsimp [q]; omega
          have oldN : B.card+q=v-1 := by dsimp [q]; omega
          have mstar : B.card-s+(q+1)=v-s := by omega
          have fullN : B.card+(q+1)=v := by omega
          have short (T) (h : T∈D) := ((spec T).mp h).2.1
          have dom : B.card.choose r ≤ v.choose r-(v-s).choose r := by rwa [core]
          by_cases pair : P.HasHypergraphMatching 2
          · by_cases needed : P.HasHypergraphMatching 3 ∨ s<2*(v-B.card)
            · let old := ∑ T ∈ D, q.choose (r-T.card)
              let gain := ∑ T ∈ D, q.choose (r-1-T.card)
              let miss := (B.powersetCard r \ A).card
              let lead := v.choose r - (v-s).choose r - B.card.choose r
              have bound := PrimaryStar.weight_le_extremal B (A ∪ D) r (s+1) q (by omega) ranks free
              rw [oldN,sum_full_proper B A D hA short q] at bound
              rw [← core] at previous
              have size := card_sdiff_add_card_eq_card hA
              rw [card_powersetCard] at size
              change miss+A.card=B.card.choose r at size
              change A.card+old ≤ _ at bound
              have oldBound : old ≤ miss := by omega
              have split := pascal_cost D q short
              change _ = old+gain at split
              have paid : gain-lead ≤ miss-old := by
                by_cases heavy : lead<gain
                · exact starCount r s v hr hs lo vh after before B A P D core hA hP
                    matchA crit extP spec free pair needed wide oldBound heavy
                · omega
              rw [tail,sum_full_proper B A D hA short (q+1),split]
              dsimp [lead] at paid
              omega
            · push Not at needed
              have many : 4 ≤ s := by omega
              exact (clique_from_pair B (A ∪ D) hr many core needed.2 ranks up free
                (by rw [pen]; exact needed.1) sm).trans dom
          · have bounded := IntersectingStar.window_bound B (A ∪ D) r s (q+1)
              (by omega) (by omega) core (fun T h => ⟨(ranks T h).1,(ranks T h).2.2⟩)
              (fun T h hc x hx fresh => up T h (insert x T) (insert_subset hx (ranks T h).1)
                (subset_insert _ _) (by rw [card_insert_of_notMem fresh]; omega))
              free (by rwa [pen]) (by omega)
            rwa [fullN,mstar,max_eq_right dom,← tail] at bounded
        apply (propagate_star hr (by omega) vl later star ?_).trans (le_max_right _ _)
        intro j hj lt m hm
        exact lower j lt hj m hm
      · have before := prev (by omega)
        exact ((Boundary.monotone_ground n (v-1) r (s+1) (by omega)).trans before).trans (le_max_left _ _)


end OMA.R_Erdos1020_erdos_1020_R3
