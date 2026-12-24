import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1

/-!
# Reduction `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H2.R1`

Modular 3-way split of Missing Theorem 2 (Dominant 2-Connected Bipartite Block for all odd `n >= 11`):
* `H1`: `K_{3k+1}` Bipartite-Structure Theorem (`k3k1_clean_bip`, `k >= 5`): every `C_{2k+1}`-free
  2-colouring of `K_s` (`s >= 3k + 1`) is 1-cleanly bipartite-structured.
* `H2`: Theorem 3.1 (One-Sided `d`-Cleanly Bipartite-Structured Closure for all odd `n >= 11`):
  if one side `S` of `(S, T)` is `d`-cleanly bipartite-structured (`d <= 1`, or `d <= 2` for `k >= 13`),
  then a monochromatic `C_{2k+1}` is forced with zero structural assumptions on `T`.
* `H3`: Theorem 4.1 (Unified Structure Theorem for `k >= 13`): produces a 2-cleanly
  bipartite-structured decomposition of `K[S]` for all non-Route-1 configurations.
-/

namespace OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H2_R1

open SimpleGraph Finset

/- ### Private cycle and clique helpers for Route 1 / `W^+` dispatch -/

private lemma cycle_of_list {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL3 : 3 ≤ L)
    (l : List V) (hlen : l.length = L) (hnodup : l.Nodup)
    (hchain : l.IsChain G.Adj)
    (hclose : ∀ hne : l ≠ [], G.Adj (l.getLast hne) (l.head hne)) :
    cycleGraph L ⊑ G := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 2 := ⟨L - 2, by omega⟩
  have : NeZero (m + 2) := ⟨by omega⟩
  let f : Fin (m + 2) → V := fun i => l.get (i.cast hlen.symm)
  have hfinj : Function.Injective f := by
    intro a b hab
    have h1 := (List.nodup_iff_injective_get.mp hnodup) hab
    exact Fin.ext (by simpa using congrArg Fin.val h1)
  have hfadj : ∀ i : Fin (m + 2), G.Adj (f i) (f (i + 1)) := by
    intro i
    by_cases hlast : i.val + 1 < m + 2
    · have h1 : (i + 1).val = i.val + 1 := by
        show (i.val + 1 % (m + 2)) % (m + 2) = i.val + 1
        rw [Nat.mod_eq_of_lt (by omega : 1 < m + 2), Nat.mod_eq_of_lt hlast]
      have hch := List.isChain_iff_getElem.mp hchain i.val (by omega)
      have heq1 : f i = l[i.val]'(by omega) := by simp [f]
      have heq2 : f (i + 1) = l[i.val + 1]'(by omega) := by simp [f, h1]
      rw [heq1, heq2]; exact hch
    · have hi : i.val = m + 2 - 1 := by omega
      have h1 : (i + 1).val = 0 := by
        show (i.val + 1 % (m + 2)) % (m + 2) = 0
        rw [Nat.mod_eq_of_lt (by omega : 1 < m + 2), hi, Nat.sub_add_cancel (by omega), Nat.mod_self]
      have hne : l ≠ [] := by intro h; rw [h] at hlen; simp at hlen
      have heq1 : f i = l.getLast hne := by
        rw [List.getLast_eq_getElem]; simp [f, hi, hlen]
      have heq2 : f (i + 1) = l.head hne := by
        rw [List.head_eq_getElem]; simp [f, h1]
      rw [heq1, heq2]; exact hclose hne
  refine ⟨⟨⟨f, ?_⟩, hfinj⟩⟩
  intro a b hab
  rw [SimpleGraph.cycleGraph_adj] at hab
  rcases hab with h | h
  · have ha : a = b + 1 := by
      have := congrArg (· + b) h; simpa [sub_add_cancel, add_comm] using this
    subst ha; exact (hfadj b).symm
  · have hb : b = a + 1 := by
      have := congrArg (· + a) h; simpa [sub_add_cancel, add_comm] using this
    subst hb; exact hfadj a

private lemma isChain_append_of_ne_nil {α : Type*} {R : α → α → Prop} {l1 l2 : List α}
    (h1 : l1.IsChain R) (h2 : l2.IsChain R) (hne1 : l1 ≠ []) (hne2 : l2 ≠ [])
    (hlink : R (l1.getLast hne1) (l2.head hne2)) : (l1 ++ l2).IsChain R := by
  induction l1 with
  | nil => exact absurd rfl hne1
  | cons a t ih =>
    cases t with
    | nil =>
      cases l2 with
      | nil => exact absurd rfl hne2
      | cons b s =>
        simp only [List.cons_append, List.nil_append]
        exact List.IsChain.cons_cons hlink h2
    | cons b s =>
      simp only [List.cons_append]
      have h1' : (b :: s).IsChain R := by cases h1 with | cons_cons _ ht => exact ht
      have hab : R a b := by cases h1 with | cons_cons h _ => exact h
      have hlink' : R ((b :: s).getLast (List.cons_ne_nil _ _)) (l2.head hne2) := by
        simpa [List.getLast_cons (List.cons_ne_nil b s)] using hlink
      exact List.IsChain.cons_cons hab (ih h1' (List.cons_ne_nil _ _) hlink')

private lemma isChain_of_clique {V : Type*} {G : SimpleGraph V} {A : Finset V}
    (hcl : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → G.Adj u v)
    (l : List V) (hsub : ∀ x ∈ l, x ∈ A) (hnodup : l.Nodup) : l.IsChain G.Adj := by
  induction l with
  | nil => exact List.IsChain.nil
  | cons a t ih =>
    cases t with
    | nil => exact List.IsChain.singleton a
    | cons b s =>
      have hab : a ≠ b := fun h => (List.nodup_cons.mp hnodup).1 (h ▸ List.mem_cons_self)
      exact List.IsChain.cons_cons
        (hcl a (hsub a List.mem_cons_self) b (hsub b (List.mem_cons_of_mem _ List.mem_cons_self)) hab)
        (ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) (List.nodup_cons.mp hnodup).2)

private lemma finset_choose_list {α : Type*} (S : Finset α) {r : ℕ} (hr : r ≤ S.card) :
    ∃ l : List α, l.length = r ∧ l.Nodup ∧ ∀ x ∈ l, x ∈ S := by
  refine ⟨S.toList.take r, by rw [List.length_take, Finset.length_toList]; omega,
    S.nodup_toList.take, fun x hx => Finset.mem_toList.mp (List.mem_of_mem_take hx)⟩

private lemma clique_card_le {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn3 : 3 ≤ n)
    (hno : ¬ (cycleGraph n ⊑ G)) {A : Finset V}
    (hcl : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → G.Adj u v) : A.card ≤ n - 1 := by
  by_contra hgt; push Not at hgt
  obtain ⟨l, hlen, hnd, hsub⟩ := finset_choose_list A (by omega : n ≤ A.card)
  apply hno
  refine cycle_of_list hn3 l hlen hnd (isChain_of_clique hcl l hsub hnd) (fun hne => ?_)
  have hne_hl : l.getLast hne ≠ l.head hne := by
    rw [List.getLast_eq_getElem, List.head_eq_getElem]
    intro heq
    have hidx : l.length - 1 = 0 := (List.Nodup.getElem_inj_iff hnd).mp heq
    omega
  exact hcl _ (hsub _ (List.getLast_mem hne)) _ (hsub _ (List.head_mem hne)) hne_hl

private lemma clique_path_list {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A : Finset V}
    (hcl : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → G.Adj u v)
    {u v : V} (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v) {r : ℕ} (hr2 : 2 ≤ r) (hrA : r ≤ A.card) :
    ∃ l : List V, l.length = r ∧ l.Nodup ∧ (∀ x ∈ l, x ∈ A) ∧ l.IsChain G.Adj ∧
      (∀ hne : l ≠ [], l.head hne = u ∧ l.getLast hne = v) := by
  let A' := (A.erase u).erase v
  have hA' : r - 2 ≤ A'.card := by
    have hv' : v ∈ A.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
    rw [Finset.card_erase_of_mem hv', Finset.card_erase_of_mem hu]; omega
  obtain ⟨mid, hmlen, hmnd, hmsub⟩ := finset_choose_list A' hA'
  have hu_mid : u ∉ mid := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hmsub u h))).1 rfl
  have hv_mid : v ∉ mid := fun h => (Finset.mem_erase.mp (hmsub v h)).1 rfl
  let l := u :: (mid ++ [v])
  have hsub : ∀ x ∈ l, x ∈ A := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx1
    · exact hu
    · rcases List.mem_append.mp hx1 with hx2 | hx2
      · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hmsub x hx2))
      · rw [List.mem_singleton.mp hx2]; exact hv
  have hnd : l.Nodup := by
    rw [List.nodup_cons]; refine ⟨?_, List.nodup_append.mpr ⟨hmnd, List.nodup_singleton v, ?_⟩⟩
    · intro h; rcases List.mem_append.mp h with h1 | h1
      · exact hu_mid h1
      · exact huv (List.mem_singleton.mp h1)
    · intro x hx y hy hxy; rw [List.mem_singleton.mp hy] at hxy; exact hv_mid (hxy ▸ hx)
  refine ⟨l, by simp [l, hmlen]; omega, hnd, hsub, isChain_of_clique hcl l hsub hnd, fun _ => ⟨rfl, ?_⟩⟩
  simp [l, List.getLast_cons (List.append_ne_nil_of_right_ne_nil mid (List.cons_ne_nil v []))]

private lemma two_clique_join_edges {V : Type*} [DecidableEq V] {G : SimpleGraph V} {n : ℕ} (hn5 : 5 ≤ n)
    {A B : Finset V} (hdisj : Disjoint A B)
    (hA : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → G.Adj u v)
    (hB : ∀ u ∈ B, ∀ v ∈ B, u ≠ v → G.Adj u v)
    {a1 a2 b1 b2 : V} (ha1 : a1 ∈ A) (ha2 : a2 ∈ A) (ha12 : a1 ≠ a2)
    (hb1 : b1 ∈ B) (hb2 : b2 ∈ B) (hb12 : b1 ≠ b2)
    (he1 : G.Adj a1 b1) (he2 : G.Adj a2 b2)
    (hsum : n ≤ A.card + B.card) : cycleGraph n ⊑ G := by
  have hA2 : 2 ≤ A.card := by
    have : ({a1, a2} : Finset V) ⊆ A := Finset.insert_subset_iff.mpr ⟨ha1, Finset.singleton_subset_iff.mpr ha2⟩
    have h1 := Finset.card_le_card this; rw [Finset.card_pair ha12] at h1; exact h1
  have hB2 : 2 ≤ B.card := by
    have : ({b1, b2} : Finset V) ⊆ B := Finset.insert_subset_iff.mpr ⟨hb1, Finset.singleton_subset_iff.mpr hb2⟩
    have h1 := Finset.card_le_card this; rw [Finset.card_pair hb12] at h1; exact h1
  let rA := min A.card (n - 2)
  let rB := n - rA
  have hrA2 : 2 ≤ rA := le_min hA2 (by omega)
  have hrAA : rA ≤ A.card := min_le_left _ _
  have hrB2 : 2 ≤ rB := by omega
  have hrBB : rB ≤ B.card := by
    have : rA = A.card ∨ rA = n - 2 := min_choice A.card (n - 2)
    rcases this with h | h <;> omega
  obtain ⟨lA, hlAlen, hlAnd, hlAsub, hlAch, hlAend⟩ := clique_path_list hA ha1 ha2 ha12 hrA2 hrAA
  obtain ⟨lB, hlBlen, hlBnd, hlBsub, hlBch, hlBend⟩ := clique_path_list hB hb2 hb1 hb12.symm hrB2 hrBB
  have hneA : lA ≠ [] := by intro h; rw [h] at hlAlen; simp at hlAlen; omega
  have hneB : lB ≠ [] := by intro h; rw [h] at hlBlen; simp at hlBlen; omega
  have hnd : (lA ++ lB).Nodup := List.nodup_append.mpr ⟨hlAnd, hlBnd, fun x hx y hy hxy =>
    Finset.disjoint_left.mp hdisj (hlAsub x hx) (hxy ▸ hlBsub y hy)⟩
  have hch : (lA ++ lB).IsChain G.Adj := isChain_append_of_ne_nil hlAch hlBch hneA hneB (by
    rw [(hlAend hneA).2, (hlBend hneB).1]; exact he2)
  refine cycle_of_list (by omega) (lA ++ lB) (by rw [List.length_append, hlAlen, hlBlen]; omega) hnd hch (fun hne => ?_)
  rw [List.getLast_append_of_ne_nil _ hneB, List.head_append_of_ne_nil hneA, (hlBend hneB).2, (hlAend hneA).1]
  exact he1.symm

private lemma exists_other_two_colours (i0 : Fin 3) :
    ∃ i1 i2 : Fin 3, i0 ≠ i1 ∧ i0 ≠ i2 ∧ i1 ≠ i2 ∧ ∀ i : Fin 3, i = i0 ∨ i = i1 ∨ i = i2 := by
  fin_cases i0
  · exact ⟨1, 2, by decide, by decide, by decide, fun i => by fin_cases i <;> decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide, fun i => by fin_cases i <;> decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide, fun i => by fin_cases i <;> decide⟩

private lemma exists_good_vertex_of_no_matching {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    {A B : Finset V} (hA2 : 2 ≤ A.card)
    (hno : ∀ a1 ∈ A, ∀ a2 ∈ A, ∀ b1 ∈ B, ∀ b2 ∈ B,
      a1 ≠ a2 → b1 ≠ b2 → G.Adj a1 b1 → G.Adj a2 b2 → False) :
    ∃ x0 ∈ A, (B.filter (G.Adj x0)).card ≤ 1 := by
  by_cases hex : ∃ a0 ∈ A, ∃ b1 ∈ B, ∃ b2 ∈ B, b1 ≠ b2 ∧ G.Adj a0 b1 ∧ G.Adj a0 b2
  · obtain ⟨a0, ha0, b1, hb1, b2, hb2, hb12, hab1, hab2⟩ := hex
    have her : (A.erase a0).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem ha0]; omega
    obtain ⟨x0, hx0⟩ := her
    have hx0A : x0 ∈ A := Finset.mem_of_mem_erase hx0
    have hx0ne : x0 ≠ a0 := (Finset.mem_erase.mp hx0).1
    refine ⟨x0, hx0A, ?_⟩
    by_contra hgt; push Not at hgt
    obtain ⟨c1, hc1, c2, hc2, hc12⟩ := Finset.one_lt_card.mp hgt
    have hc1B := (Finset.mem_filter.mp hc1).1
    have hxc1 := (Finset.mem_filter.mp hc1).2
    by_cases h1 : c1 = b1
    · exact hno a0 ha0 x0 hx0A b2 hb2 c1 hc1B hx0ne.symm (h1 ▸ hb12.symm) hab2 hxc1
    · exact hno a0 ha0 x0 hx0A b1 hb1 c1 hc1B hx0ne.symm (Ne.symm h1) hab1 hxc1
  · push Not at hex
    obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    refine ⟨x0, hx0, ?_⟩
    by_contra hgt; push Not at hgt
    obtain ⟨b1, hb1, b2, hb2, hb12⟩ := Finset.one_lt_card.mp hgt
    exact hex x0 hx0 b1 (Finset.mem_filter.mp hb1).1 b2 (Finset.mem_filter.mp hb2).1
      hb12 (Finset.mem_filter.mp hb1).2 (Finset.mem_filter.mp hb2).2

private lemma non_route1_forces_k13 (k a b : ℕ) (hk : 5 ≤ k)
    (ha_gt : 2 * k + 1 < a) (hab : a ≤ b) (hb_le : b ≤ 3 * k + 1)
    (hdens : (8 * k + 1) * (8 * k) ≤ 6 * (a * b + k * (8 * k + 1 - (a + b))))
    (h1 : b ≠ 3 * k + 1) (h2 : ¬ (a = 3 * k ∧ b = 3 * k)) (h3 : ¬ (a = 3 * k - 1 ∧ b = 3 * k)) :
    13 ≤ k ∧ ((k ≤ 16 ∧ ((b = 3 * k ∧ a = 3 * k - 2) ∨ (a = 3 * k - 1 ∧ b = 3 * k - 1))) ∨ 17 ≤ k) := by
  have hsum_le : a + b ≤ 8 * k + 1 := by omega
  have hcase : (b = 3 * k ∧ a ≤ 3 * k - 2) ∨ (a ≤ 3 * k - 1 ∧ b ≤ 3 * k - 1) := by omega
  have hk13 : 13 ≤ k := by
    by_contra hlt; push Not at hlt
    rcases hcase with ⟨rfl, ha⟩ | ⟨ha, hb⟩
    · have : 6 * (a * (3 * k) + k * (8 * k + 1 - (a + 3 * k))) < (8 * k + 1) * (8 * k) := by
        zify [hk, hsum_le]
        have hka : (a : ℤ) ≤ 3 * (k : ℤ) - 2 := by omega
        have hkZ : (k : ℤ) ≤ 12 := by omega
        have hk5Z : (5 : ℤ) ≤ (k : ℤ) := by omega
        nlinarith
      omega
    · have : 6 * (a * b + k * (8 * k + 1 - (a + b))) < (8 * k + 1) * (8 * k) := by
        zify [hk, hsum_le]
        have hka : (a : ℤ) ≤ 3 * (k : ℤ) - 1 := by omega
        have hkb : (b : ℤ) ≤ 3 * (k : ℤ) - 1 := by omega
        have hba : (k : ℤ) ≤ (b : ℤ) := by omega
        have hkZ : (k : ℤ) ≤ 12 := by omega
        have hk5Z : (5 : ℤ) ≤ (k : ℤ) := by omega
        nlinarith
      omega
  refine ⟨hk13, ?_⟩
  by_cases hk17 : 17 ≤ k
  · exact Or.inr hk17
  · left; refine ⟨by omega, ?_⟩
    by_contra hnot
    have hcase2 : (b = 3 * k ∧ a ≤ 3 * k - 3) ∨ (b = 3 * k - 1 ∧ a ≤ 3 * k - 2) ∨ (a ≤ 3 * k - 2 ∧ b ≤ 3 * k - 2) := by
      omega
    rcases hcase2 with ⟨rfl, ha⟩ | ⟨hb, ha⟩ | ⟨ha, hb⟩
    · have : 6 * (a * (3 * k) + k * (8 * k + 1 - (a + 3 * k))) < (8 * k + 1) * (8 * k) := by
        zify [hk, hsum_le]
        have hka : (a : ℤ) ≤ 3 * (k : ℤ) - 3 := by omega
        have hkZ : (k : ℤ) ≤ 16 := by omega
        have hk5Z : (13 : ℤ) ≤ (k : ℤ) := by omega
        nlinarith
      omega
    · have : 6 * (a * b + k * (8 * k + 1 - (a + b))) < (8 * k + 1) * (8 * k) := by
        zify [hk, hsum_le]
        have hka : (a : ℤ) ≤ 3 * (k : ℤ) - 2 := by omega
        have hkb : (b : ℤ) = 3 * (k : ℤ) - 1 := by omega
        have hkZ : (k : ℤ) ≤ 16 := by omega
        have hk5Z : (13 : ℤ) ≤ (k : ℤ) := by omega
        nlinarith
      omega
    · have : 6 * (a * b + k * (8 * k + 1 - (a + b))) < (8 * k + 1) * (8 * k) := by
        zify [hk, hsum_le]
        have hka : (a : ℤ) ≤ 3 * (k : ℤ) - 2 := by omega
        have hkb : (b : ℤ) ≤ 3 * (k : ℤ) - 2 := by omega
        have hba : (k : ℤ) ≤ (b : ℤ) := by omega
        have hkZ : (k : ℤ) ≤ 16 := by omega
        have hk5Z : (13 : ℤ) ≤ (k : ℤ) := by omega
        nlinarith
      omega

/- ### Hypotheses and Main Reduction -/

/-- `K_{3k+1}` Bipartite-Structure Theorem (`k3k1_clean_bip`, `k >= 5`):
every `C_{2k+1}`-free 2-colouring of `K_s` (`s >= 3k + 1`) is 1-cleanly bipartite-structured. -/
def H1 : Prop :=
  ∀ (N k : ℕ), 5 ≤ k →
    ∀ (R B : SimpleGraph (Fin N)) (S : Finset (Fin N)),
      3 * k + 1 ≤ S.card →
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → R.Adj u v ∨ B.Adj u v) →
      (∀ u ∈ S, ∀ v ∈ S, ¬ (R.Adj u v ∧ B.Adj u v)) →
      ¬ (cycleGraph (2 * k + 1) ⊑ R) →
      ¬ (cycleGraph (2 * k + 1) ⊑ B) →
      ∃ c ∈ S, ∃ C1 C2 : Finset (Fin N),
        Disjoint C1 C2 ∧ C1 ∪ C2 = S.erase c ∧
        C1.card ≤ 2 * k ∧ C2.card ≤ 2 * k ∧
        (((∀ u ∈ C1, ∀ v ∈ C1, u ≠ v → B.Adj u v) ∧
          (∀ u ∈ C2, ∀ v ∈ C2, u ≠ v → B.Adj u v) ∧
          (∀ u ∈ C1, ∀ v ∈ C2, R.Adj u v)) ∨
         ((∀ u ∈ C1, ∀ v ∈ C1, u ≠ v → R.Adj u v) ∧
          (∀ u ∈ C2, ∀ v ∈ C2, u ≠ v → R.Adj u v) ∧
          (∀ u ∈ C1, ∀ v ∈ C2, B.Adj u v)))

/-- Theorem 3.1 (One-Sided `d`-Cleanly Bipartite-Structured Closure for all odd `n >= 11`):
if one side `S` of a dominant bipartite pair `(S, T)` in `K_{8k+1}` is `d`-cleanly
bipartite-structured (`d <= 1`, or `d <= 2` for `k >= 13`), a monochromatic `C_{2k+1}` is forced. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k →
    ∀ (R B G : SimpleGraph (Fin (8 * k + 1))) (S T : Finset (Fin (8 * k + 1))),
      (∀ u v, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v) →
      (∀ u v, ¬ (R.Adj u v ∧ B.Adj u v)) →
      (∀ u v, ¬ (R.Adj u v ∧ G.Adj u v)) →
      (∀ u v, ¬ (B.Adj u v ∧ G.Adj u v)) →
      Disjoint S T →
      2 * k + 1 < S.card → S.card ≤ 3 * k + 1 →
      2 * k + 1 < T.card → T.card ≤ 3 * k + 1 →
      (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) →
      (∀ u ∈ T, ∀ v ∈ T, ¬ G.Adj u v) →
      (∀ u, u ∉ S ∪ T → ∀ x ∈ S ∪ T, ∀ y ∈ S ∪ T, G.Adj u x → G.Adj u y → x = y) →
      (8 * k + 1) * (8 * k) ≤ 6 * (S.card * T.card + k * (8 * k + 1 - (S.card + T.card))) →
      ∀ (d : ℕ) (V1 V2 : Finset (Fin (8 * k + 1))),
        ((d ≤ 1 ∧ (T.card ≤ S.card ∨ T.card ≤ 3 * k) ∧
          (k = 5 → S.card = 15 → T.card = 15 →
            ∃ Z : Finset (Fin (8 * k + 1)), 6 ≤ Z.card ∧
              ∀ u ∈ Z, u ∉ S ∪ T ∧ ∀ x ∈ S, ¬ G.Adj u x)) ∨
         (d ≤ 2 ∧ 13 ≤ k ∧ (T.card ≤ S.card ∨ (k = 13 ∧ S.card = 37 ∧ T.card = 39)))) →
        V1 ⊆ S → V2 ⊆ S → Disjoint V1 V2 →
        S.card ≤ V1.card + V2.card + d →
        V1.card ≤ 2 * k → V2.card ≤ 2 * k →
        (∀ u ∈ V1, ∀ v ∈ V1, u ≠ v → B.Adj u v) →
        (∀ u ∈ V2, ∀ v ∈ V2, u ≠ v → B.Adj u v) →
        (∀ u ∈ V1, ∀ v ∈ V2, R.Adj u v) →
        cycleGraph (2 * k + 1) ⊑ R ∨ cycleGraph (2 * k + 1) ⊑ B

/-- Theorem 4.1 (Unified Structure Theorem for `k >= 13`):
every `C_{2k+1}`-free Red/Blue colouring of `K[S] ∪ (K[M, S] \ E_G)` in the remaining window
forces `K[S]` to be 2-cleanly bipartite-structured. -/
def H3 : Prop :=
  ∀ (N k : ℕ), 13 ≤ k →
    ∀ (R B G : SimpleGraph (Fin N)) (S M : Finset (Fin N)),
      (∀ u v, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v) →
      (∀ u v, ¬ (R.Adj u v ∧ B.Adj u v)) →
      (∀ u v, ¬ (R.Adj u v ∧ G.Adj u v)) →
      (∀ u v, ¬ (B.Adj u v ∧ G.Adj u v)) →
      Disjoint S M →
      (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) →
      (∀ x ∈ M, ∀ u ∈ S, ∀ v ∈ S, G.Adj x u → G.Adj x v → u = v) →
      ((17 ≤ k ∧ ∃ a : ℕ, 2 * k + 1 < a ∧ a ≤ S.card ∧ S.card ≤ 3 * k ∧
          M.card = 8 * k + 1 - (a + S.card) ∧
          (8 * k + 1) * (8 * k) ≤ 6 * (a * S.card + k * M.card)) ∨
       (k = 13 ∧ S.card = 37 ∧ M.card = 29 ∧ ∀ x ∈ M, ∀ v ∈ S, ¬ G.Adj x v) ∨
       (k ∈ ({14, 15, 16} : Finset ℕ) ∧ S.card = 3 * k ∧ 2 * k + 1 ≤ M.card) ∨
       (k = 13 ∧ S.card = 38 ∧ M.card = 29 ∧
          ∃ M0 : Finset (Fin N), M0 ⊆ M ∧ 15 ≤ M0.card ∧ ∀ x ∈ M0, ∀ v ∈ S, ¬ G.Adj x v)) →
      ¬ (cycleGraph (2 * k + 1) ⊑ R) →
      ¬ (cycleGraph (2 * k + 1) ⊑ B) →
      ∃ V1 V2 : Finset (Fin N),
        V1 ⊆ S ∧ V2 ⊆ S ∧ Disjoint V1 V2 ∧
        S.card ≤ V1.card + V2.card + 2 ∧
        V1.card ≤ 2 * k ∧ V2.card ≤ 2 * k ∧
        (((∀ u ∈ V1, ∀ v ∈ V1, u ≠ v → B.Adj u v) ∧
          (∀ u ∈ V2, ∀ v ∈ V2, u ≠ v → B.Adj u v) ∧
          (∀ u ∈ V1, ∀ v ∈ V2, R.Adj u v)) ∨
         ((∀ u ∈ V1, ∀ v ∈ V1, u ≠ v → R.Adj u v) ∧
          (∀ u ∈ V2, ∀ v ∈ V2, u ≠ v → R.Adj u v) ∧
          (∀ u ∈ V1, ∀ v ∈ V2, B.Adj u v)))

theorem main : H1 → H2 → H3 → OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro hK3k1 hThm31 hThm41 n hn hodd c hc _hInd i0 U0 W0 hdisj0 hU0_ind hW0_ind
    hU0_gt hU0W0 hW0_le hAtt0 hDens0
  classical
  by_contra hNo
  have hNo' : ∀ i : Fin 3, ¬ (cycleGraph n ⊑ c i) := fun i hi => hNo ⟨i, hi⟩
  rcases hodd with ⟨k, hnk⟩
  subst hnk
  have hk : 5 ≤ k := by omega
  have hN_eq : 4 * (2 * k + 1) - 3 = 8 * k + 1 := by omega
  have hN1_eq : 4 * (2 * k + 1) - 4 = 8 * k := by omega
  have hkd : (2 * k + 1 - 1) / 2 = k := by omega
  have h3kd : (3 * (2 * k + 1) - 1) / 2 = 3 * k + 1 := by omega
  -- Transport graphs and sets from `Fin (4 * (2*k + 1) - 3)` to `Fin (8 * k + 1)` via `e`
  let e : Fin (8 * k + 1) ≃ Fin (4 * (2 * k + 1) - 3) := finCongr hN_eq.symm
  obtain ⟨i1, i2, h01, h02, h12, hall3⟩ := exists_other_two_colours i0
  let R : SimpleGraph (Fin (8 * k + 1)) := (c i1).comap e
  let B : SimpleGraph (Fin (8 * k + 1)) := (c i2).comap e
  let G : SimpleGraph (Fin (8 * k + 1)) := (c i0).comap e
  let U : Finset (Fin (8 * k + 1)) := U0.map e.symm.toEmbedding
  let W : Finset (Fin (8 * k + 1)) := W0.map e.symm.toEmbedding
  have hU_card : U.card = U0.card := Finset.card_map _
  have hW_card : W.card = W0.card := Finset.card_map _
  have hdisjUW : Disjoint U W := by
    rw [Finset.disjoint_left]
    intro x hxU hxW
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hxU
    obtain ⟨w, hw, heq⟩ := Finset.mem_map.mp hxW
    have := e.symm.injective heq; subst this
    exact Finset.disjoint_left.mp hdisj0 hu hw
  have hU_ind : ∀ u ∈ U, ∀ v ∈ U, ¬ G.Adj u v := by
    intro u hu v hv hadj
    obtain ⟨u0, hu0, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨v0, hv0, rfl⟩ := Finset.mem_map.mp hv
    have : (c i0).Adj u0 v0 := by simpa [G] using hadj
    exact hU0_ind u0 hu0 v0 hv0 this
  have hW_ind : ∀ u ∈ W, ∀ v ∈ W, ¬ G.Adj u v := by
    intro u hu v hv hadj
    obtain ⟨u0, hu0, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨v0, hv0, rfl⟩ := Finset.mem_map.mp hv
    have : (c i0).Adj u0 v0 := by simpa [G] using hadj
    exact hW0_ind u0 hu0 v0 hv0 this
  have hnoR : ¬ (cycleGraph (2 * k + 1) ⊑ R) := fun ⟨emb⟩ =>
    hNo' i1 ⟨⟨⟨e ∘ emb.toHom, fun h => emb.toHom.map_rel h⟩, e.injective.comp emb.injective'⟩⟩
  have hnoB : ¬ (cycleGraph (2 * k + 1) ⊑ B) := fun ⟨emb⟩ =>
    hNo' i2 ⟨⟨⟨e ∘ emb.toHom, fun h => emb.toHom.map_rel h⟩, e.injective.comp emb.injective'⟩⟩
  have hnoG : ¬ (cycleGraph (2 * k + 1) ⊑ G) := fun ⟨emb⟩ =>
    hNo' i0 ⟨⟨⟨e ∘ emb.toHom, fun h => emb.toHom.map_rel h⟩, e.injective.comp emb.injective'⟩⟩
  have hcov : ∀ u v : Fin (8 * k + 1), u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v := by
    intro u v huv
    have htop : (⊤ : SimpleGraph _).Adj (e u) (e v) := fun h => huv (e.injective h)
    rw [hc.1, SimpleGraph.iSup_adj] at htop
    obtain ⟨j, hj⟩ := htop
    rcases hall3 j with rfl | rfl | rfl
    · exact Or.inr (Or.inr hj)
    · exact Or.inl hj
    · exact Or.inr (Or.inl hj)
  have hdisj_col : ∀ j1 j2 : Fin 3, j1 ≠ j2 → ∀ x y, ¬ ((c j1).Adj x y ∧ (c j2).Adj x y) := by
    intro j1 j2 hj12 x y ⟨h1, h2⟩
    have hle : (c j1 ⊓ c j2) ≤ ⊥ := (hc.2 j1 j2 hj12).le_bot
    exact hle ⟨h1, h2⟩
  have hdisjRB : ∀ u v, ¬ (R.Adj u v ∧ B.Adj u v) := fun u v => hdisj_col i1 i2 h12 (e u) (e v)
  have hdisjRG : ∀ u v, ¬ (R.Adj u v ∧ G.Adj u v) := fun u v => hdisj_col i1 i0 h01.symm (e u) (e v)
  have hdisjBG : ∀ u v, ¬ (B.Adj u v ∧ G.Adj u v) := fun u v => hdisj_col i2 i0 h02.symm (e u) (e v)
  obtain ⟨f0, hf0_id, hf0_in, hf0_adj⟩ := hAtt0
  let f : Fin (8 * k + 1) → Fin (8 * k + 1) := fun x => e.symm (f0 (e x))
  have hf_in : ∀ u, u ∉ U ∪ W → f u ∈ U ∪ W := by
    intro u hu
    have hu0 : e u ∉ U0 ∪ W0 := by
      intro h; apply hu
      rcases Finset.mem_union.mp h with h1 | h1
      · exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨e u, h1, by simp⟩)
      · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨e u, h1, by simp⟩)
    rcases Finset.mem_union.mp (hf0_in (e u) hu0) with h1 | h1
    · exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨f0 (e u), h1, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨f0 (e u), h1, rfl⟩)
  have hf_adj : ∀ u, u ∉ U ∪ W → ∀ x ∈ U ∪ W, G.Adj u x → f u = x := by
    intro u hu x hx hadj
    have hu0 : e u ∉ U0 ∪ W0 := by
      intro h; apply hu
      rcases Finset.mem_union.mp h with h1 | h1
      · exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨e u, h1, by simp⟩)
      · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨e u, h1, by simp⟩)
    have hx0 : e x ∈ U0 ∪ W0 := by
      rcases Finset.mem_union.mp hx with h1 | h1
      · obtain ⟨a, ha, hae⟩ := Finset.mem_map.mp h1
        have : e x = a := by rw [← hae]; simp
        exact Finset.mem_union_left _ (this ▸ ha)
      · obtain ⟨a, ha, hae⟩ := Finset.mem_map.mp h1
        have : e x = a := by rw [← hae]; simp
        exact Finset.mem_union_right _ (this ▸ ha)
    have hEq := hf0_adj (e u) hu0 (e x) hx0 hadj
    dsimp only [f]; rw [hEq]; simp
  have hatt_uniq : ∀ u, u ∉ U ∪ W → ∀ x ∈ U ∪ W, ∀ y ∈ U ∪ W, G.Adj u x → G.Adj u y → x = y :=
    fun u hu x hx y hy h1 h2 => (hf_adj u hu x hx h1).symm.trans (hf_adj u hu y hy h2)
  have hDens : (8 * k + 1) * (8 * k) ≤ 6 * (U.card * W.card + k * (8 * k + 1 - (U.card + W.card))) := by
    rw [hU_card, hW_card]; simp only [hN_eq, hN1_eq, hkd] at hDens0; exact hDens0
  have hU_gt : 2 * k + 1 < U.card := by omega
  have hUW : U.card ≤ W.card := by omega
  have hW_le : W.card ≤ 3 * k + 1 := by omega
  let M : Finset (Fin (8 * k + 1)) := Finset.univ \ (U ∪ W)
  let MU : Finset (Fin (8 * k + 1)) := M.filter (fun u => f u ∈ U)
  let MV : Finset (Fin (8 * k + 1)) := M \ MU
  have hM_card : M.card = 8 * k + 1 - (U.card + W.card) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint hdisjUW]
  have hMU_disj : Disjoint MU MV := Finset.disjoint_sdiff
  have hMU_un : MU ∪ MV = M := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
  have hMU_card_sum : MU.card + MV.card = M.card := by
    rw [← Finset.card_union_of_disjoint hMU_disj, hMU_un]
  have hMU_noW : ∀ u ∈ MU, ∀ w ∈ W, ¬ G.Adj u w := by
    intro u hu w hw hadj
    have huM := (Finset.mem_filter.mp hu).1
    have hfu := (Finset.mem_filter.mp hu).2
    have heq := hf_adj u (Finset.mem_sdiff.mp huM).2 w (Finset.mem_union_right _ hw) hadj
    exact Finset.disjoint_left.mp hdisjUW hfu (heq ▸ hw)
  have hMV_noU : ∀ u ∈ MV, ∀ x ∈ U, ¬ G.Adj u x := by
    intro u hu x hx hadj
    have huM := (Finset.mem_sdiff.mp hu).1
    have hnotMU := (Finset.mem_sdiff.mp hu).2
    have heq := hf_adj u (Finset.mem_sdiff.mp huM).2 x (Finset.mem_union_left _ hx) hadj
    exact hnotMU (Finset.mem_filter.mpr ⟨huM, heq ▸ hx⟩)
  -- Helper: close once `S ∈ {U, W}` is `d`-cleanly bipartite-structured in either colour order!
  have hclose_side : ∀ (S T : Finset (Fin (8 * k + 1))),
      (S = W ∧ T = U) ∨ (S = U ∧ T = W) →
      ∀ (d : ℕ) (V1 V2 : Finset (Fin (8 * k + 1))),
        ((d ≤ 1 ∧ (T.card ≤ S.card ∨ T.card ≤ 3 * k) ∧
          (k = 5 → S.card = 15 → T.card = 15 →
            ∃ Z : Finset (Fin (8 * k + 1)), 6 ≤ Z.card ∧
              ∀ u ∈ Z, u ∉ S ∪ T ∧ ∀ x ∈ S, ¬ G.Adj u x)) ∨
         (d ≤ 2 ∧ 13 ≤ k ∧ (T.card ≤ S.card ∨ (k = 13 ∧ S.card = 37 ∧ T.card = 39)))) →
        V1 ⊆ S → V2 ⊆ S → Disjoint V1 V2 →
        S.card ≤ V1.card + V2.card + d →
        V1.card ≤ 2 * k → V2.card ≤ 2 * k →
        (((∀ u ∈ V1, ∀ v ∈ V1, u ≠ v → B.Adj u v) ∧
          (∀ u ∈ V2, ∀ v ∈ V2, u ≠ v → B.Adj u v) ∧
          (∀ u ∈ V1, ∀ v ∈ V2, R.Adj u v)) ∨
         ((∀ u ∈ V1, ∀ v ∈ V1, u ≠ v → R.Adj u v) ∧
          (∀ u ∈ V2, ∀ v ∈ V2, u ≠ v → R.Adj u v) ∧
          (∀ u ∈ V1, ∀ v ∈ V2, B.Adj u v))) → False := by
    intro S T hST d V1 V2 hd_ok hV1S hV2S hV12 hSc hV1k hV2k hcol
    have hdisjST : Disjoint S T := by rcases hST with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hdisjUW.symm; exact hdisjUW
    have hS_gt : 2 * k + 1 < S.card := by rcases hST with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hS_le : S.card ≤ 3 * k + 1 := by rcases hST with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hT_gt : 2 * k + 1 < T.card := by rcases hST with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hT_le : T.card ≤ 3 * k + 1 := by rcases hST with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hS_ind : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v := by rcases hST with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hW_ind; exact hU_ind
    have hT_ind : ∀ u ∈ T, ∀ v ∈ T, ¬ G.Adj u v := by rcases hST with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hU_ind; exact hW_ind
    have hST_un : S ∪ T = U ∪ W := by rcases hST with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Finset.union_comm _ _; rfl
    have hattST : ∀ u, u ∉ S ∪ T → ∀ x ∈ S ∪ T, ∀ y ∈ S ∪ T, G.Adj u x → G.Adj u y → x = y := by
      rw [hST_un]; exact hatt_uniq
    have hDensST : (8 * k + 1) * (8 * k) ≤ 6 * (S.card * T.card + k * (8 * k + 1 - (S.card + T.card))) := by
      rcases hST with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [Nat.mul_comm W.card U.card, Nat.add_comm W.card U.card]; exact hDens
      · exact hDens
    rcases hcol with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact (hThm31 k hk R B G S T hcov hdisjRB hdisjRG hdisjBG hdisjST hS_gt hS_le hT_gt hT_le
        hS_ind hT_ind hattST hDensST d V1 V2 hd_ok hV1S hV2S hV12 hSc hV1k hV2k h1 h2 h3).elim hnoR hnoB
    · have hcov' : ∀ u v, u ≠ v → B.Adj u v ∨ R.Adj u v ∨ G.Adj u v := fun u v h => by
        rcases hcov u v h with h' | h' | h'
        · exact Or.inr (Or.inl h')
        · exact Or.inl h'
        · exact Or.inr (Or.inr h')
      exact (hThm31 k hk B R G S T hcov' (fun u v h => hdisjRB u v h.symm) hdisjBG hdisjRG hdisjST
        hS_gt hS_le hT_gt hT_le hS_ind hT_ind hattST hDensST d V1 V2 hd_ok hV1S hV2S hV12 hSc hV1k hV2k
        h1 h2 h3).elim hnoB hnoR
  -- Helper: from any `G`-independent `Sbig ⊇ S` with `3*k + 1 ≤ Sbig.card` and `Sbig.card ≤ S.card + 2`,
  -- extract a 1-cleanly bipartite-structured decomposition of `S` via `hK3k1`!
  have hclean_of_k3k1 : ∀ (S Sbig : Finset (Fin (8 * k + 1))),
      S ⊆ Sbig → 3 * k + 1 ≤ Sbig.card →
      (∀ u ∈ Sbig, ∀ v ∈ Sbig, ¬ G.Adj u v) →
      ∃ V1 V2 : Finset (Fin (8 * k + 1)),
        V1 ⊆ S ∧ V2 ⊆ S ∧ Disjoint V1 V2 ∧ S.card ≤ V1.card + V2.card + 1 ∧
        V1.card ≤ 2 * k ∧ V2.card ≤ 2 * k ∧
        (((∀ u ∈ V1, ∀ v ∈ V1, u ≠ v → B.Adj u v) ∧
          (∀ u ∈ V2, ∀ v ∈ V2, u ≠ v → B.Adj u v) ∧
          (∀ u ∈ V1, ∀ v ∈ V2, R.Adj u v)) ∨
         ((∀ u ∈ V1, ∀ v ∈ V1, u ≠ v → R.Adj u v) ∧
          (∀ u ∈ V2, ∀ v ∈ V2, u ≠ v → R.Adj u v) ∧
          (∀ u ∈ V1, ∀ v ∈ V2, B.Adj u v))) := by
    intro S Sbig hSSb hSb_card hSb_ind
    obtain ⟨c0, _, C1, C2, hdC, hunC, hC1k, hC2k, hcolC⟩ := hK3k1 (8 * k + 1) k hk R B Sbig hSb_card
      (fun u hu v hv hne => (hcov u v hne).imp_right (fun h => h.resolve_right (hSb_ind u hu v hv)))
      (fun u _ v _ => hdisjRB u v) hnoR hnoB
    let V1 := C1 ∩ S
    let V2 := C2 ∩ S
    have hV12_un : V1 ∪ V2 = S.erase c0 := by
      ext x; simp only [V1, V2, Finset.mem_union, Finset.mem_inter, Finset.mem_erase]
      constructor
      · rintro (⟨h1, hS⟩ | ⟨h2, hS⟩)
        · have := hunC ▸ Finset.mem_union_left C2 h1; exact ⟨(Finset.mem_erase.mp this).1, hS⟩
        · have := hunC ▸ Finset.mem_union_right C1 h2; exact ⟨(Finset.mem_erase.mp this).1, hS⟩
      · rintro ⟨hne, hS⟩
        have hx : x ∈ C1 ∪ C2 := by rw [hunC]; exact Finset.mem_erase.mpr ⟨hne, hSSb hS⟩
        rcases Finset.mem_union.mp hx with h1 | h2
        · exact Or.inl ⟨h1, hS⟩
        · exact Or.inr ⟨h2, hS⟩
    have hdisj12 : Disjoint V1 V2 := hdC.mono Finset.inter_subset_left Finset.inter_subset_left
    have hcard_sum : S.card ≤ V1.card + V2.card + 1 := by
      rw [← Finset.card_union_of_disjoint hdisj12, hV12_un]
      have := Finset.pred_card_le_card_erase (a := c0) (s := S); omega
    refine ⟨V1, V2, Finset.inter_subset_right, Finset.inter_subset_right, hdisj12, hcard_sum,
      (Finset.card_le_card Finset.inter_subset_left).trans hC1k,
      (Finset.card_le_card Finset.inter_subset_left).trans hC2k, ?_⟩
    rcases hcolC with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨fun u hu v hv hne => h1 u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1 hne,
        fun u hu v hv hne => h2 u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1 hne,
        fun u hu v hv => h3 u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1⟩
    · exact Or.inr ⟨fun u hu v hv hne => h1 u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1 hne,
        fun u hu v hv hne => h2 u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1 hne,
        fun u hu v hv => h3 u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1⟩
  -- Route 1a: `b = 3*k + 1`
  by_cases hb3k1 : W.card = 3 * k + 1
  · obtain ⟨V1, V2, h1, h2, h3, h4, h5, h6, h7⟩ := hclean_of_k3k1 W W (Finset.Subset.refl _) (by omega) hW_ind
    exact hclose_side W U (Or.inl ⟨rfl, rfl⟩) 1 V1 V2 (Or.inl ⟨le_rfl, Or.inl hUW, fun _ hW15 _ => by omega⟩) h1 h2 h3 h4 h5 h6 h7
  -- Route 1b: `(a, b) = (3*k, 3*k)`
  by_cases h3k3k : U.card = 3 * k ∧ W.card = 3 * k
  · have hM2k1 : M.card = 2 * k + 1 := by omega
    by_cases hMU_big : k + 1 ≤ MU.card
    · obtain ⟨x, hxMU⟩ := Finset.card_pos.mp (by omega : 0 < MU.card)
      have hx_notW : x ∉ W := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxMU).1).2 (Finset.mem_union_right _ h)
      have hWx_ind : ∀ u ∈ insert x W, ∀ v ∈ insert x W, ¬ G.Adj u v := by
        intro u hu v hv hadj
        rcases Finset.mem_insert.mp hu with rfl | huW <;> rcases Finset.mem_insert.mp hv with rfl | hvW
        · exact G.loopless.irrefl _ hadj
        · exact hMU_noW u hxMU v hvW hadj
        · exact hMU_noW v hxMU u huW hadj.symm
        · exact hW_ind u huW v hvW hadj
      obtain ⟨V1, V2, h1, h2, h3, h4, h5, h6, h7⟩ := hclean_of_k3k1 W (insert x W)
        (Finset.subset_insert _ _) (by rw [Finset.card_insert_of_notMem hx_notW]; omega) hWx_ind
      exact hclose_side W U (Or.inl ⟨rfl, rfl⟩) 1 V1 V2
        (Or.inl ⟨le_rfl, Or.inl hUW, fun hk5 _ _ => ⟨MU, by omega, fun u hu =>
          ⟨by rw [Finset.union_comm]; exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2,
           hMU_noW u hu⟩⟩⟩) h1 h2 h3 h4 h5 h6 h7
    · have hMV_big : k + 1 ≤ MV.card := by omega
      obtain ⟨x, hxMV⟩ := Finset.card_pos.mp (by omega : 0 < MV.card)
      have hx_notU : x ∉ U := fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxMV).1).2 (Finset.mem_union_left _ h)
      have hUx_ind : ∀ u ∈ insert x U, ∀ v ∈ insert x U, ¬ G.Adj u v := by
        intro u hu v hv hadj
        rcases Finset.mem_insert.mp hu with rfl | huU <;> rcases Finset.mem_insert.mp hv with rfl | hvU
        · exact G.loopless.irrefl _ hadj
        · exact hMV_noU u hxMV v hvU hadj
        · exact hMV_noU v hxMV u huU hadj.symm
        · exact hU_ind u huU v hvU hadj
      obtain ⟨V1, V2, h1, h2, h3, h4, h5, h6, h7⟩ := hclean_of_k3k1 U (insert x U)
        (Finset.subset_insert _ _) (by rw [Finset.card_insert_of_notMem hx_notU]; omega) hUx_ind
      exact hclose_side U W (Or.inr ⟨rfl, rfl⟩) 1 V1 V2
        (Or.inl ⟨le_rfl, Or.inl (by omega), fun hk5 _ _ => ⟨MV, by omega, fun u hu =>
          ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu).1).2, hMV_noU u hu⟩⟩⟩) h1 h2 h3 h4 h5 h6 h7
  -- Route 1c: `(a, b) = (3*k - 1, 3*k)`
  by_cases h3k1_3k : U.card = 3 * k - 1 ∧ W.card = 3 * k
  · by_cases hMU_ne : MU.Nonempty
    · obtain ⟨x, hxMU⟩ := hMU_ne
      have hx_notW : x ∉ W := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxMU).1).2 (Finset.mem_union_right _ h)
      have hWx_ind : ∀ u ∈ insert x W, ∀ v ∈ insert x W, ¬ G.Adj u v := by
        intro u hu v hv hadj
        rcases Finset.mem_insert.mp hu with rfl | huW <;> rcases Finset.mem_insert.mp hv with rfl | hvW
        · exact G.loopless.irrefl _ hadj
        · exact hMU_noW u hxMU v hvW hadj
        · exact hMU_noW v hxMU u huW hadj.symm
        · exact hW_ind u huW v hvW hadj
      obtain ⟨V1, V2, h1, h2, h3, h4, h5, h6, h7⟩ := hclean_of_k3k1 W (insert x W)
        (Finset.subset_insert _ _) (by rw [Finset.card_insert_of_notMem hx_notW]; omega) hWx_ind
      exact hclose_side W U (Or.inl ⟨rfl, rfl⟩) 1 V1 V2 (Or.inl ⟨le_rfl, Or.inl hUW, fun hk5 _ hU15 => by omega⟩) h1 h2 h3 h4 h5 h6 h7
    · have hMU_empty : MU = ∅ := Finset.not_nonempty_iff_eq_empty.mp hMU_ne
      have hMV_eq : MV = M := by rw [← hMU_un, hMU_empty, Finset.empty_union]
      -- `M` has size `2*k + 2 >= 2*k + 1`, so `M` cannot be a `G`-clique!
      have hnot_cl : ¬ (∀ u ∈ M, ∀ v ∈ M, u ≠ v → G.Adj u v) := fun hcl => by
        have := clique_card_le (by omega) hnoG hcl; omega
      push Not at hnot_cl
      obtain ⟨x, hxM, y, hyM, hxy, hnoGxy⟩ := hnot_cl
      have hx_notU : x ∉ U := fun h => (Finset.mem_sdiff.mp hxM).2 (Finset.mem_union_left _ h)
      have hy_notU : y ∉ U := fun h => (Finset.mem_sdiff.mp hyM).2 (Finset.mem_union_left _ h)
      have hUxy_ind : ∀ u ∈ insert x (insert y U), ∀ v ∈ insert x (insert y U), ¬ G.Adj u v := by
        intro u hu v hv hadj
        have hxMV : x ∈ MV := hMV_eq ▸ hxM
        have hyMV : y ∈ MV := hMV_eq ▸ hyM
        rcases Finset.mem_insert.mp hu with rfl | hu1 <;> rcases Finset.mem_insert.mp hv with rfl | hv1
        · exact G.loopless.irrefl _ hadj
        · rcases Finset.mem_insert.mp hv1 with rfl | hvU
          · exact hnoGxy hadj
          · exact hMV_noU u hxMV v hvU hadj
        · rcases Finset.mem_insert.mp hu1 with rfl | huU
          · exact hnoGxy hadj.symm
          · exact hMV_noU v hxMV u huU hadj.symm
        · rcases Finset.mem_insert.mp hu1 with rfl | huU <;> rcases Finset.mem_insert.mp hv1 with rfl | hvU
          · exact G.loopless.irrefl _ hadj
          · exact hMV_noU u hyMV v hvU hadj
          · exact hMV_noU v hyMV u huU hadj.symm
          · exact hU_ind u huU v hvU hadj
      have hcard_Uxy : (insert x (insert y U)).card = 3 * k + 1 := by
        rw [Finset.card_insert_of_notMem (by simp [hxy, hx_notU]),
            Finset.card_insert_of_notMem hy_notU]; omega
      obtain ⟨V1, V2, h1, h2, h3, h4, h5, h6, h7⟩ := hclean_of_k3k1 U (insert x (insert y U))
        ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)) (by omega) hUxy_ind
      exact hclose_side U W (Or.inr ⟨rfl, rfl⟩) 1 V1 V2 (Or.inl ⟨le_rfl, Or.inr (by omega), fun hk5 hU15 _ => by omega⟩) h1 h2 h3 h4 h5 h6 h7
  -- Now we are outside Route 1, so `13 <= k`!
  obtain ⟨hk13, hrem⟩ := non_route1_forces_k13 k U.card W.card hk hU_gt hUW hW_le hDens hb3k1 h3k3k h3k1_3k
  have hM_disjW : Disjoint W M := Finset.disjoint_left.mpr (fun w hw hM =>
    (Finset.mem_sdiff.mp hM).2 (Finset.mem_union_right _ hw))
  have hM_disjU : Disjoint U M := Finset.disjoint_left.mpr (fun u hu hM =>
    (Finset.mem_sdiff.mp hM).2 (Finset.mem_union_left _ hu))
  have hM_degW : ∀ x ∈ M, ∀ u ∈ W, ∀ v ∈ W, G.Adj x u → G.Adj x v → u = v := fun x hx u hu v hv h1 h2 =>
    hatt_uniq x (Finset.mem_sdiff.mp hx).2 u (Finset.mem_union_right _ hu) v (Finset.mem_union_right _ hv) h1 h2
  rcases hrem with ⟨hk16, ⟨hW3k, hU3k2⟩ | ⟨hU3k1, hW3k1⟩⟩ | hk17
  · -- Special Case A: `13 <= k <= 16`, `(a, b) = (3*k - 2, 3*k)`
    by_cases hk13_eq : k = 13
    · -- `k = 13`, `(37, 39, 29)`: if `MU` nonempty -> `K_{3k+1}` on `W`; else `h = 0` on `U`!
      by_cases hMU_ne : MU.Nonempty
      · obtain ⟨x, hxMU⟩ := hMU_ne
        have hx_notW : x ∉ W := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxMU).1).2 (Finset.mem_union_right _ h)
        have hWx_ind : ∀ u ∈ insert x W, ∀ v ∈ insert x W, ¬ G.Adj u v := by
          intro u hu v hv hadj
          rcases Finset.mem_insert.mp hu with rfl | huW <;> rcases Finset.mem_insert.mp hv with rfl | hvW
          · exact G.loopless.irrefl _ hadj
          · exact hMU_noW u hxMU v hvW hadj
          · exact hMU_noW v hxMU u huW hadj.symm
          · exact hW_ind u huW v hvW hadj
        obtain ⟨V1, V2, h1, h2, h3, h4, h5, h6, h7⟩ := hclean_of_k3k1 W (insert x W)
          (Finset.subset_insert _ _) (by rw [Finset.card_insert_of_notMem hx_notW]; omega) hWx_ind
        exact hclose_side W U (Or.inl ⟨rfl, rfl⟩) 1 V1 V2 (Or.inl ⟨le_rfl, Or.inl hUW, fun _ => by omega⟩) h1 h2 h3 h4 h5 h6 h7
      · have hMU_empty : MU = ∅ := Finset.not_nonempty_iff_eq_empty.mp hMU_ne
        have hMV_eq : MV = M := by rw [← hMU_un, hMU_empty, Finset.empty_union]
        have hM_noU : ∀ x ∈ M, ∀ u ∈ U, ¬ G.Adj x u := fun x hx => hMV_noU x (hMV_eq ▸ hx)
        have hM_degU : ∀ x ∈ M, ∀ u ∈ U, ∀ v ∈ U, G.Adj x u → G.Adj x v → u = v :=
          fun x hx u hu _ _ h1 _ => False.elim (hM_noU x hx u hu h1)
        obtain ⟨V1, V2, h1, h2, h3, h4, h5, h6, h7⟩ := hThm41 (8 * k + 1) k hk13 R B G U M
          hcov hdisjRB hdisjRG hdisjBG hM_disjU hU_ind hM_degU
          (Or.inr (Or.inl ⟨hk13_eq, by omega, by omega, hM_noU⟩)) hnoR hnoB
        exact hclose_side U W (Or.inr ⟨rfl, rfl⟩) 2 V1 V2
          (Or.inr ⟨le_rfl, hk13, Or.inr ⟨hk13_eq, by omega, by omega⟩⟩) h1 h2 h3 h4 h5 h6 h7
    · -- `k ∈ {14, 15, 16}`, `W.card = 3 * k`, `M.card = 2 * k + 3 >= 2 * k + 1`: call `hThm41` directly on `W`!
      have hk1416 : k ∈ ({14, 15, 16} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      obtain ⟨V1, V2, h1, h2, h3, h4, h5, h6, h7⟩ := hThm41 (8 * k + 1) k hk13 R B G W M
        hcov hdisjRB hdisjRG hdisjBG hM_disjW hW_ind hM_degW
        (Or.inr (Or.inr (Or.inl ⟨hk1416, hW3k, by omega⟩))) hnoR hnoB
      exact hclose_side W U (Or.inl ⟨rfl, rfl⟩) 2 V1 V2
        (Or.inr ⟨le_rfl, hk13, Or.inl hUW⟩) h1 h2 h3 h4 h5 h6 h7
  · -- Special Case B: `13 <= k <= 16`, `(a, b) = (3*k - 1, 3*k - 1)`, `M.card = 2 * k + 3`
    -- If `MU` is not a `G`-clique -> `W ∪ {x, y}` is `K_{3k+1}`; if `MV` is not -> `U ∪ {x, y}` is `K_{3k+1}`!
    by_cases hMU_cl : ∀ u ∈ MU, ∀ v ∈ MU, u ≠ v → G.Adj u v
    · by_cases hMV_cl : ∀ u ∈ MV, ∀ v ∈ MV, u ≠ v → G.Adj u v
      · -- Both `MU` and `MV` are `G`-cliques! By `clique_card_le`, `|MU| <= 2*k` and `|MV| <= 2*k`,
        -- so `|MU| >= 3` and `|MV| >= 3`. Pick the side with larger zero-Green class (`>= k + 2`).
        have hMU_le : MU.card ≤ 2 * k := clique_card_le (by omega) hnoG hMU_cl
        have hMV_le : MV.card ≤ 2 * k := clique_card_le (by omega) hnoG hMV_cl
        have hM2k3 : M.card = 2 * k + 3 := by omega
        -- Symmetric helper: given `(S, T)` with `S.card = T.card = 3*k - 1` and `M0 ⊆ M` zero-Green to `S`,
        -- `M1 = M \ M0`, both `G`-cliques, and `k + 2 <= M0.card`, derive `False`!
        have hsym_cl : ∀ (S T M0 M1 : Finset (Fin (8 * k + 1))),
            ((S = W ∧ T = U) ∨ (S = U ∧ T = W)) →
            Disjoint M0 M1 → M0 ∪ M1 = M →
            (∀ u ∈ M0, ∀ s ∈ S, ¬ G.Adj u s) →
            (∀ u ∈ M0, ∀ v ∈ M0, u ≠ v → G.Adj u v) →
            (∀ u ∈ M1, ∀ v ∈ M1, u ≠ v → G.Adj u v) →
            k + 2 ≤ M0.card → False := by
          intro S T M0 M1 hST hM01_disj hM01_un hM0_noS hM0_cl hM1_cl hM0_big
          have hS_ind : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v := by rcases hST with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hW_ind; exact hU_ind
          have hS_card : S.card = 3 * k - 1 := by rcases hST with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
          have hT_card : T.card = 3 * k - 1 := by rcases hST with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
          have hST_un : S ∪ T = U ∪ W := by rcases hST with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Finset.union_comm _ _; rfl
          have hS_disjM : Disjoint S M := by rcases hST with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hM_disjW; exact hM_disjU
          have hM_degS : ∀ x ∈ M, ∀ u ∈ S, ∀ v ∈ S, G.Adj x u → G.Adj x v → u = v :=
            fun x hx u hu v hv h1 h2 =>
              hatt_uniq x (Finset.mem_sdiff.mp hx).2 u (hST_un ▸ Finset.mem_union_left _ hu)
                v (hST_un ▸ Finset.mem_union_left _ hv) h1 h2
          by_cases hk13_eq : k = 13
          · -- `k = 13`: `S.card = 38, M.card = 29`, `15 <= M0.card`!
            have hM0_sub : M0 ⊆ M := hM01_un ▸ Finset.subset_union_left
            obtain ⟨V1, V2, h1, h2, h3, h4, h5, h6, h7⟩ := hThm41 (8 * k + 1) k hk13 R B G S M
              hcov hdisjRB hdisjRG hdisjBG hS_disjM hS_ind hM_degS
              (Or.inr (Or.inr (Or.inr ⟨hk13_eq, by omega, by omega, ⟨M0, hM0_sub, by omega, hM0_noS⟩⟩))) hnoR hnoB
            exact hclose_side S T hST 2 V1 V2 (Or.inr ⟨le_rfl, hk13, Or.inl (by omega)⟩) h1 h2 h3 h4 h5 h6 h7
          · -- `k ∈ {14, 15, 16}`: form `S^+ = insert x0 S` of size `3*k` where `x0 ∈ M0` has `<= 1` `G`-nbr in `M1`!
            have hno_match : ∀ a1 ∈ M0, ∀ a2 ∈ M0, ∀ b1 ∈ M1, ∀ b2 ∈ M1,
                a1 ≠ a2 → b1 ≠ b2 → G.Adj a1 b1 → G.Adj a2 b2 → False := fun a1 ha1 a2 ha2 b1 hb1 b2 hb2 ha12 hb12 he1 he2 =>
              hnoG (two_clique_join_edges (by omega) hM01_disj hM0_cl hM1_cl ha1 ha2 ha12 hb1 hb2 hb12 he1 he2 (by
                rw [← Finset.card_union_of_disjoint hM01_disj, hM01_un]; omega))
            obtain ⟨x0, hx0M0, hx0_deg⟩ := exists_good_vertex_of_no_matching (by omega : 2 ≤ M0.card) hno_match
            have hx0M : x0 ∈ M := hM01_un ▸ Finset.mem_union_left _ hx0M0
            have hx0_notS : x0 ∉ S := fun h => Finset.disjoint_left.mp hS_disjM h hx0M
            let Splus : Finset (Fin (8 * k + 1)) := insert x0 S
            let BadM1 : Finset (Fin (8 * k + 1)) := M1.filter (G.Adj x0)
            let Mprime : Finset (Fin (8 * k + 1)) := (M.erase x0) \ BadM1
            have hSp_card : Splus.card = 3 * k := by rw [Finset.card_insert_of_notMem hx0_notS]; omega
            have hMp_card : 2 * k + 1 ≤ Mprime.card := by
              have h1 : (M.erase x0).card = M.card - 1 := Finset.card_erase_of_mem hx0M
              have h2 : (M.erase x0).card ≤ Mprime.card + BadM1.card := by
                have hsub : M.erase x0 ⊆ Mprime ∪ BadM1 := by
                  intro z hz; by_cases h : z ∈ BadM1
                  · exact Finset.mem_union_right _ h
                  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, h⟩)
                exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
              have hBad1 : BadM1.card ≤ 1 := hx0_deg
              omega
            have hSp_ind : ∀ u ∈ Splus, ∀ v ∈ Splus, ¬ G.Adj u v := by
              intro u hu v hv hadj
              rcases Finset.mem_insert.mp hu with rfl | huS <;> rcases Finset.mem_insert.mp hv with rfl | hvS
              · exact G.loopless.irrefl _ hadj
              · exact hM0_noS u hx0M0 v hvS hadj
              · exact hM0_noS v hx0M0 u huS hadj.symm
              · exact hS_ind u huS v hvS hadj
            have hSp_disj : Disjoint Splus Mprime := by
              refine Finset.disjoint_left.mpr (fun z hzS hzM => ?_)
              have hzMe := (Finset.mem_sdiff.mp hzM).1
              rcases Finset.mem_insert.mp hzS with rfl | hzS'
              · exact (Finset.mem_erase.mp hzMe).1 rfl
              · exact Finset.disjoint_left.mp hS_disjM hzS' (Finset.mem_of_mem_erase hzMe)
            have hMp_deg : ∀ x ∈ Mprime, ∀ u ∈ Splus, ∀ v ∈ Splus, G.Adj x u → G.Adj x v → u = v := by
              intro x hxMp u hu v hv hxu hxv
              have hxMe := (Finset.mem_sdiff.mp hxMp).1
              have hxNotBad := (Finset.mem_sdiff.mp hxMp).2
              have hxM : x ∈ M := Finset.mem_of_mem_erase hxMe
              rw [← hM01_un] at hxM
              rcases Finset.mem_union.mp hxM with hxM0 | hxM1
              · rcases Finset.mem_insert.mp hu with rfl | huS <;> rcases Finset.mem_insert.mp hv with rfl | hvS
                · rfl
                · exact False.elim (hM0_noS x hxM0 v hvS hxv)
                · exact False.elim (hM0_noS x hxM0 u huS hxu)
                · exact False.elim (hM0_noS x hxM0 u huS hxu)
              · have hno_x0 : ¬ G.Adj x x0 := fun h => hxNotBad (Finset.mem_filter.mpr ⟨hxM1, h.symm⟩)
                rcases Finset.mem_insert.mp hu with rfl | huS <;> rcases Finset.mem_insert.mp hv with rfl | hvS
                · exact False.elim (hno_x0 hxu)
                · exact False.elim (hno_x0 hxu)
                · exact False.elim (hno_x0 hxv)
                · exact hM_degS x (Finset.mem_of_mem_erase hxMe) u huS v hvS hxu hxv
            have hk1416 : k ∈ ({14, 15, 16} : Finset ℕ) := by
              simp only [Finset.mem_insert, Finset.mem_singleton]; omega
            obtain ⟨C1, C2, hC1, hC2, hdC, hSp_le, hC1k, hC2k, hcolC⟩ := hThm41 (8 * k + 1) k hk13 R B G Splus Mprime
              hcov hdisjRB hdisjRG hdisjBG hSp_disj hSp_ind hMp_deg
              (Or.inr (Or.inr (Or.inl ⟨hk1416, hSp_card, hMp_card⟩))) hnoR hnoB
            let V1 := C1.erase x0
            let V2 := C2.erase x0
            have hV1S : V1 ⊆ S := fun z hz => by
              rcases Finset.mem_insert.mp (hC1 (Finset.mem_of_mem_erase hz)) with rfl | h
              · exact False.elim ((Finset.mem_erase.mp hz).1 rfl)
              · exact h
            have hV2S : V2 ⊆ S := fun z hz => by
              rcases Finset.mem_insert.mp (hC2 (Finset.mem_of_mem_erase hz)) with rfl | h
              · exact False.elim ((Finset.mem_erase.mp hz).1 rfl)
              · exact h
            have hV12_card : S.card ≤ V1.card + V2.card + 2 := by
              have hS1 : Splus.card = S.card + 1 := Finset.card_insert_of_notMem hx0_notS
              dsimp only [V1, V2]
              by_cases hx1 : x0 ∈ C1
              · have hx2 : x0 ∉ C2 := fun h => Finset.disjoint_left.mp hdC hx1 h
                rw [Finset.card_erase_of_mem hx1, Finset.erase_eq_of_notMem hx2]; omega
              · rw [Finset.erase_eq_of_notMem hx1]
                have := Finset.pred_card_le_card_erase (a := x0) (s := C2); omega
            refine hclose_side S T hST 2 V1 V2 (Or.inr ⟨le_rfl, hk13, Or.inl (by omega)⟩) hV1S hV2S
              (hdC.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hV12_card
              (Finset.card_erase_le.trans hC1k) (Finset.card_erase_le.trans hC2k) ?_
            rcases hcolC with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
            · exact Or.inl ⟨fun u hu v hv hne => h1 u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv) hne,
                fun u hu v hv hne => h2 u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv) hne,
                fun u hu v hv => h3 u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)⟩
            · exact Or.inr ⟨fun u hu v hv hne => h1 u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv) hne,
                fun u hu v hv hne => h2 u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv) hne,
                fun u hu v hv => h3 u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)⟩
        by_cases hMU_ge : k + 2 ≤ MU.card
        · exact hsym_cl W U MU MV (Or.inl ⟨rfl, rfl⟩) hMU_disj hMU_un hMU_noW hMU_cl hMV_cl hMU_ge
        · exact hsym_cl U W MV MU (Or.inr ⟨rfl, rfl⟩) hMU_disj.symm (by rw [Finset.union_comm]; exact hMU_un)
            hMV_noU hMV_cl hMU_cl (by omega)
      · push Not at hMV_cl
        obtain ⟨x, hxMV, y, hyMV, hxy, hnoGxy⟩ := hMV_cl
        have hx_notU : x ∉ U := fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxMV).1).2 (Finset.mem_union_left _ h)
        have hy_notU : y ∉ U := fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hyMV).1).2 (Finset.mem_union_left _ h)
        have hUxy_ind : ∀ u ∈ insert x (insert y U), ∀ v ∈ insert x (insert y U), ¬ G.Adj u v := by
          intro u hu v hv hadj
          rcases Finset.mem_insert.mp hu with rfl | hu1 <;> rcases Finset.mem_insert.mp hv with rfl | hv1
          · exact G.loopless.irrefl _ hadj
          · rcases Finset.mem_insert.mp hv1 with rfl | hvU
            · exact hnoGxy hadj
            · exact hMV_noU u hxMV v hvU hadj
          · rcases Finset.mem_insert.mp hu1 with rfl | huU
            · exact hnoGxy hadj.symm
            · exact hMV_noU v hxMV u huU hadj.symm
          · rcases Finset.mem_insert.mp hu1 with rfl | huU <;> rcases Finset.mem_insert.mp hv1 with rfl | hvU
            · exact G.loopless.irrefl _ hadj
            · exact hMV_noU u hyMV v hvU hadj
            · exact hMV_noU v hyMV u huU hadj.symm
            · exact hU_ind u huU v hvU hadj
        have hcard_Uxy : (insert x (insert y U)).card = 3 * k + 1 := by
          rw [Finset.card_insert_of_notMem (by simp [hxy, hx_notU]), Finset.card_insert_of_notMem hy_notU]; omega
        obtain ⟨V1, V2, h1, h2, h3, h4, h5, h6, h7⟩ := hclean_of_k3k1 U (insert x (insert y U))
          ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)) (by omega) hUxy_ind
        exact hclose_side U W (Or.inr ⟨rfl, rfl⟩) 1 V1 V2 (Or.inl ⟨le_rfl, Or.inr (by omega), fun _ => by omega⟩) h1 h2 h3 h4 h5 h6 h7
    · push Not at hMU_cl
      obtain ⟨x, hxMU, y, hyMU, hxy, hnoGxy⟩ := hMU_cl
      have hx_notW : x ∉ W := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxMU).1).2 (Finset.mem_union_right _ h)
      have hy_notW : y ∉ W := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hyMU).1).2 (Finset.mem_union_right _ h)
      have hWxy_ind : ∀ u ∈ insert x (insert y W), ∀ v ∈ insert x (insert y W), ¬ G.Adj u v := by
        intro u hu v hv hadj
        rcases Finset.mem_insert.mp hu with rfl | hu1 <;> rcases Finset.mem_insert.mp hv with rfl | hv1
        · exact G.loopless.irrefl _ hadj
        · rcases Finset.mem_insert.mp hv1 with rfl | hvW
          · exact hnoGxy hadj
          · exact hMU_noW u hxMU v hvW hadj
        · rcases Finset.mem_insert.mp hu1 with rfl | huW
          · exact hnoGxy hadj.symm
          · exact hMU_noW v hxMU u huW hadj.symm
        · rcases Finset.mem_insert.mp hu1 with rfl | huW <;> rcases Finset.mem_insert.mp hv1 with rfl | hvW
          · exact G.loopless.irrefl _ hadj
          · exact hMU_noW u hyMU v hvW hadj
          · exact hMU_noW v hyMU u huW hadj.symm
          · exact hW_ind u huW v hvW hadj
      have hcard_Wxy : (insert x (insert y W)).card = 3 * k + 1 := by
        rw [Finset.card_insert_of_notMem (by simp [hxy, hx_notW]), Finset.card_insert_of_notMem hy_notW]; omega
      obtain ⟨V1, V2, h1, h2, h3, h4, h5, h6, h7⟩ := hclean_of_k3k1 W (insert x (insert y W))
        ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)) (by omega) hWxy_ind
      exact hclose_side W U (Or.inl ⟨rfl, rfl⟩) 1 V1 V2 (Or.inl ⟨le_rfl, Or.inl hUW, fun _ => by omega⟩) h1 h2 h3 h4 h5 h6 h7
  · -- General Route 3: `17 <= k`, `W.card <= 3 * k`
    obtain ⟨V1, V2, h1, h2, h3, h4, h5, h6, h7⟩ := hThm41 (8 * k + 1) k hk13 R B G W M
      hcov hdisjRB hdisjRG hdisjBG hM_disjW hW_ind hM_degW
      (Or.inl ⟨hk17, U.card, hU_gt, hUW, by omega, hM_card, by rw [hM_card]; exact hDens⟩) hnoR hnoB
    exact hclose_side W U (Or.inl ⟨rfl, rfl⟩) 2 V1 V2 (Or.inr ⟨le_rfl, hk13, Or.inl hUW⟩) h1 h2 h3 h4 h5 h6 h7

end OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H2_R1
