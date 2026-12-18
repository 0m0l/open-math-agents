import OMAReductions.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1_H1_R1_H2_R1
import Mathlib

/-!
# Written on the Wall II, Conjecture 189: closing `R1.H1.R1.H2.R1.H1` (`n ≤ 2σ + 2`)

Proves `connected_minDegree_ge_two_order_le_two_sigma_add_two_hamiltonian` and closes
`OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1_H1_R1_H2_R1.H1`.
-/

namespace OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1_H1_R1_H2_R1_H1_R1

open SimpleGraph

section ListHelpers

variable {V : Type*}

private lemma ne_nil_of_length_pos {l : List V} (h : 0 < l.length) : l ≠ [] := by
  intro hnil; simp [hnil] at h

private lemma head_take_eq {l : List V} {k : ℕ}
    (hk : 0 < k) (hl : 0 < l.length) (hne : l.take k ≠ []) :
    (l.take k).head hne = l[0] := by
  simp only [List.head_eq_getElem_zero, List.getElem_take]

private lemma getLast_take_eq {l : List V} {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ l.length) (hne : l.take k ≠ []) :
    (l.take k).getLast hne = l[k - 1]'(by omega) := by
  simp only [List.getLast_eq_getElem, List.getElem_take]
  congr 1
  simp only [List.length_take]
  omega

private lemma head_drop_eq {l : List V} {k : ℕ}
    (hk : k < l.length) (hne : l.drop k ≠ []) :
    (l.drop k).head hne = l[k] := by
  simp only [List.head_eq_getElem_zero, List.getElem_drop]
  congr 1

private lemma getLast_drop_eq {l : List V} {k : ℕ}
    (hk : k < l.length) (hne : l.drop k ≠ []) :
    (l.drop k).getLast hne = l[l.length - 1]'(by omega) := by
  simp only [List.getLast_eq_getElem, List.getElem_drop]
  congr 1
  simp only [List.length_drop]
  omega

private lemma head_reverse_eq {l : List V} (hne : l.reverse ≠ []) (hne' : l ≠ []) :
    l.reverse.head hne = l.getLast hne' := by
  simp only [List.head_eq_getElem_zero, List.getLast_eq_getElem, List.getElem_reverse]
  congr 1

private lemma getLast_reverse_eq {l : List V} (hne : l.reverse ≠ []) (hne' : l ≠ []) :
    l.reverse.getLast hne = l.head hne' := by
  simp only [List.getLast_eq_getElem, List.head_eq_getElem_zero,
    List.getElem_reverse, List.length_reverse]
  congr 1
  omega

private lemma head_slice_eq {l : List V} {a m : ℕ}
    (hm : 1 ≤ m) (ha : a < l.length) (hne : (l.drop a).take m ≠ []) :
    ((l.drop a).take m).head hne = l[a] := by
  simp only [List.head_eq_getElem_zero, List.getElem_take, List.getElem_drop]
  congr 1

private lemma getLast_slice_eq {l : List V} {a m : ℕ}
    (hm : 1 ≤ m) (ham : a + m ≤ l.length) (hne : (l.drop a).take m ≠ []) :
    ((l.drop a).take m).getLast hne = l[a + m - 1]'(by omega) := by
  simp only [List.getLast_eq_getElem, List.getElem_take, List.getElem_drop]
  congr 1
  simp only [List.length_take, List.length_drop]
  omega

private lemma head_append_left_eq {l₁ l₂ : List V} (hne₁ : l₁ ≠ []) (hne : l₁ ++ l₂ ≠ []) :
    (l₁ ++ l₂).head hne = l₁.head hne₁ := by
  cases l₁ with
  | nil => exact absurd rfl hne₁
  | cons _ _ => rfl

private lemma getLast_append_right_eq {l₁ l₂ : List V} (hne₂ : l₂ ≠ []) (hne : l₁ ++ l₂ ≠ []) :
    (l₁ ++ l₂).getLast hne = l₂.getLast hne₂ := by
  simp only [List.getLast_eq_getElem, List.length_append]
  have hpos : 0 < l₂.length := by
    cases l₂ with
    | nil => exact absurd rfl hne₂
    | cons _ _ => simp
  rw [List.getElem_append_right (by omega)]
  congr 1
  omega

private lemma list_drop_eq_cons (l : List V) (i : ℕ) (hi : i < l.length) :
    l.drop i = l[i] :: l.drop (i + 1) := by
  apply List.ext_getElem
  · simp only [List.length_drop, List.length_cons]; omega
  · intro k hk1 hk2
    cases k with
    | zero => simp
    | succ m =>
      simp only [List.getElem_drop, List.getElem_cons_succ]
      congr 1
      omega

private lemma list_split_at (l : List V) (i : ℕ) (hi : i < l.length) :
    l = l.take i ++ [l[i]] ++ l.drop (i + 1) := by
  calc l = l.take i ++ l.drop i := (List.take_append_drop i l).symm
    _ = l.take i ++ (l[i] :: l.drop (i + 1)) := by rw [list_drop_eq_cons l i hi]
    _ = l.take i ++ [l[i]] ++ l.drop (i + 1) := by simp

private lemma list_split_three (l : List V) {a b : ℕ} (hab : a ≤ b) :
    l = l.take a ++ (l.drop a).take (b - a) ++ l.drop b := by
  have h1 : (l.drop a).take (b - a) ++ (l.drop a).drop (b - a) = l.drop a :=
    List.take_append_drop (b - a) (l.drop a)
  have hdd : (l.drop a).drop (b - a) = l.drop b := by
    rw [List.drop_drop]; congr 1; omega
  rw [hdd] at h1
  rw [List.append_assoc, h1, List.take_append_drop]

private lemma list_split_four (l : List V) {a b : ℕ} (ha : a < l.length) (hab : a + 1 ≤ b) :
    l = l.take a ++ [l[a]] ++ (l.drop (a + 1)).take (b - (a + 1)) ++ l.drop b := by
  have h1 := list_split_at l a ha
  have h2 : (l.drop (a + 1)).take (b - (a + 1)) ++ l.drop b = l.drop (a + 1) := by
    have htd := List.take_append_drop (b - (a + 1)) (l.drop (a + 1))
    have hdd : (l.drop (a + 1)).drop (b - (a + 1)) = l.drop b := by
      rw [List.drop_drop]; congr 1; omega
    rwa [hdd] at htd
  rw [List.append_assoc (l.take a ++ [l[a]]), h2, ← h1]

end ListHelpers

section GraphChainHelpers

variable {V : Type*} {G : SimpleGraph V}

/-- Helper predicate: `l` is a simple path in `G` (nonempty, nodup, `G.Adj`-chain). -/
private def IsSimplePath (G : SimpleGraph V) (l : List V) : Prop :=
  l ≠ [] ∧ l.Nodup ∧ l.IsChain G.Adj

private lemma adj_symm {x y : V} (h : G.Adj x y) : G.Adj y x := by
  symm; exact h

private lemma adj_irrefl (x : V) (h : G.Adj x x) : False :=
  G.ne_of_adj h rfl

private lemma isChain_adj_reverse {l : List V} (h : l.IsChain G.Adj) :
    l.reverse.IsChain G.Adj := by
  rw [List.isChain_iff_getElem] at h ⊢
  intro i hi
  simp only [List.length_reverse] at hi
  simp only [List.getElem_reverse]
  have h1 : l.length - 1 - (i + 1) + 1 < l.length := by omega
  have h2 : l.length - 1 - (i + 1) + 1 = l.length - 1 - i := by omega
  exact adj_symm (by simpa [h2] using h (l.length - 1 - (i + 1)) h1)

private lemma isChain_adj_take {l : List V} (h : l.IsChain G.Adj) (n : ℕ) :
    (l.take n).IsChain G.Adj := by
  rw [List.isChain_iff_getElem] at h ⊢
  intro i hi
  simp only [List.length_take] at hi
  simp only [List.getElem_take]
  exact h i (by omega)

private lemma isChain_adj_drop {l : List V} (h : l.IsChain G.Adj) (n : ℕ) :
    (l.drop n).IsChain G.Adj := by
  rw [List.isChain_iff_getElem] at h ⊢
  intro i hi
  simp only [List.length_drop] at hi
  simp only [List.getElem_drop]
  have h1 : n + i + 1 < l.length := by omega
  have h2 : n + (i + 1) = n + i + 1 := by omega
  simpa [h2] using h (n + i) h1

private lemma isChain_adj_singleton (x : V) : ([x] : List V).IsChain G.Adj := by
  rw [List.isChain_iff_getElem]
  intro i hi
  simp at hi

private lemma isChain_adj_append {l₁ l₂ : List V}
    (h₁ : l₁.IsChain G.Adj) (h₂ : l₂.IsChain G.Adj)
    (hbridge : ∀ (hne₁ : l₁ ≠ []) (hne₂ : l₂ ≠ []),
      G.Adj (l₁.getLast hne₁) (l₂.head hne₂)) :
    (l₁ ++ l₂).IsChain G.Adj := by
  rw [List.isChain_iff_getElem] at h₁ h₂ ⊢
  intro i hi
  simp only [List.length_append] at hi
  by_cases hlt : i + 1 < l₁.length
  · simp only [List.getElem_append_left (by omega : i < l₁.length),
      List.getElem_append_left hlt]
    exact h₁ i hlt
  · by_cases heq : i + 1 = l₁.length
    · have hne₁ : l₁ ≠ [] := ne_nil_of_length_pos (by omega)
      have hne₂ : l₂ ≠ [] := ne_nil_of_length_pos (by omega)
      have hb := hbridge hne₁ hne₂
      rw [List.getLast_eq_getElem, List.head_eq_getElem_zero] at hb
      simp only [List.getElem_append_left (by omega : i < l₁.length),
        List.getElem_append_right (by omega : l₁.length ≤ i + 1)]
      have hi1 : l₁[i]'(by omega) = l₁[l₁.length - 1]'(by omega) := by congr 1; omega
      have hi2 : l₂[i + 1 - l₁.length]'(by omega) = l₂[0]'(by omega) := by congr 1; omega
      rw [hi1, hi2]; exact hb
    · simp only [List.getElem_append_right (by omega : l₁.length ≤ i),
        List.getElem_append_right (by omega : l₁.length ≤ i + 1)]
      have hk : i - l₁.length + 1 = i + 1 - l₁.length := by omega
      simpa [hk] using h₂ (i - l₁.length) (by omega)

private lemma isChain_adj_cons {x : V} {l : List V} (h : l.IsChain G.Adj)
    (hx : ∀ (hne : l ≠ []), G.Adj x (l.head hne)) :
    (x :: l).IsChain G.Adj := by
  have := isChain_adj_append (isChain_adj_singleton (G := G) x) h (by
    intro _ hne₂; simpa using hx hne₂)
  simpa using this

private lemma walk_exit [DecidableEq V] {a b : V} (p : G.Walk a b) (s : List V)
    (ha : a ∈ s) (hb : b ∉ s) :
    ∃ x ∈ s, ∃ y ∉ s, G.Adj x y := by
  induction p with
  | nil => exact absurd ha hb
  | @cons u v w huv p ih =>
    by_cases hv : v ∈ s
    · exact ih hv hb
    · exact ⟨u, ha, v, hv, huv⟩

end GraphChainHelpers

section Proof

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma adj_of_mem_neighborFinset {v u : V} (h : u ∈ G.neighborFinset v) : G.Adj v u := by
  rwa [SimpleGraph.mem_neighborFinset] at h

private lemma mem_neighborFinset_of_adj {v u : V} (h : G.Adj v u) : u ∈ G.neighborFinset v := by
  rwa [SimpleGraph.mem_neighborFinset]

/-- Convert a spanning nodup `G.Adj`-chain `t` into a Hamiltonian walk. -/
private lemma hamiltonian_of_spanning_chain (t : List V) (hne : t ≠ [])
    (hnd : t.Nodup) (hch : t.IsChain G.Adj) (hcov : ∀ v : V, v ∈ t) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  refine ⟨_, _, Walk.ofSupport t hne hch, ?_⟩
  intro x
  rw [Walk.support_ofSupport]
  exact List.count_eq_one_of_mem hnd (hcov x)

/-- Any two distinct vertices cannot both have degree `< secondSmallestDegree G`. -/
private lemma degree_pair [Nontrivial V] (x y : V) (hne : x ≠ y) :
    secondSmallestDegree G ≤ G.degree x ∨ secondSmallestDegree G ≤ G.degree y :=
  OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair x y hne

/- ### Path length, outside vertices, and connectivity helpers -/

private lemma length_lt_card_of_nohp
    (hnohp : ¬ ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian)
    {l : List V} (hl : IsSimplePath G l) :
    l.length < Fintype.card V := by
  have hle : l.length ≤ Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hl.2.1]
    exact Finset.card_le_univ _
  by_contra hge
  have heq : l.length = Fintype.card V := by omega
  have hcov : ∀ v : V, v ∈ l := by
    have huniv : l.toFinset = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [List.toFinset_card_of_nodup hl.2.1, heq]
    intro v
    exact List.mem_toFinset.mp (huniv ▸ Finset.mem_univ v)
  exact hnohp (hamiltonian_of_spanning_chain l hl.1 hl.2.1 hl.2.2 hcov)

private lemma exists_not_mem_of_length_lt_card {l : List V}
    (hlt : l.length < Fintype.card V) : ∃ u : V, u ∉ l := by
  by_contra hall
  push Not at hall
  have huniv : Finset.univ ⊆ l.toFinset := fun v _ => List.mem_toFinset.mpr (hall v)
  have hcard : Fintype.card V ≤ l.length :=
    calc Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
      _ ≤ l.toFinset.card := Finset.card_le_card huniv
      _ ≤ l.length := List.toFinset_card_le l
  omega

private lemma mem_or_eq_of_length_add_one {l : List V} {w : V}
    (hnd : l.Nodup) (hw : w ∉ l) (hlen : l.length + 1 = Fintype.card V) :
    ∀ v : V, v ∈ l ∨ v = w := by
  have hnd' : (w :: l).Nodup := List.nodup_cons.mpr ⟨hw, hnd⟩
  have huniv : (w :: l).toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup hnd', List.length_cons, hlen]
  intro v
  have hv : v ∈ w :: l := List.mem_toFinset.mp (huniv ▸ Finset.mem_univ v)
  rcases List.mem_cons.mp hv with rfl | hmem
  · exact Or.inr rfl
  · exact Or.inl hmem

private lemma false_of_perm_cons
    (hnohp : ¬ ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian)
    {l t : List V} {w : V}
    (hnd : l.Nodup) (hw : w ∉ l) (hlen : l.length + 1 = Fintype.card V)
    (hperm : t.Perm (w :: l)) (hch : t.IsChain G.Adj) : False := by
  have hnd_wl : (w :: l).Nodup := List.nodup_cons.mpr ⟨hw, hnd⟩
  have hnd_t : t.Nodup := hperm.nodup_iff.mpr hnd_wl
  have hne_t : t ≠ [] := ne_nil_of_length_pos (by rw [hperm.length_eq]; simp)
  have hcov : ∀ v : V, v ∈ t := by
    intro v
    rw [hperm.mem_iff]
    rcases mem_or_eq_of_length_add_one hnd hw hlen v with hv | rfl
    · exact List.mem_cons.mpr (Or.inr hv)
    · exact List.mem_cons.mpr (Or.inl rfl)
  exact hnohp (hamiltonian_of_spanning_chain t hne_t hnd_t hch hcov)

private lemma exists_adj_mem_not_mem (hc : G.Connected) {l : List V}
    (hne : l ≠ []) (hlt : l.length < Fintype.card V) :
    ∃ x ∈ l, ∃ y ∉ l, G.Adj x y := by
  obtain ⟨u, hu⟩ := exists_not_mem_of_length_lt_card hlt
  have ha : l.head hne ∈ l := List.head_mem hne
  obtain ⟨p⟩ := hc.preconnected (l.head hne) u
  exact walk_exit p l ha hu

private lemma mem_of_adj_head {l : List V} (hl : IsSimplePath G l)
    (hmax : ∀ l' : List V, IsSimplePath G l' → l'.length ≤ l.length)
    {u : V} (hu : G.Adj (l.head hl.1) u) : u ∈ l := by
  by_contra hnot
  have hl' : IsSimplePath G (u :: l) := by
    refine ⟨List.cons_ne_nil u l, List.nodup_cons.mpr ⟨hnot, hl.2.1⟩, ?_⟩
    exact isChain_adj_cons hl.2.2 (fun _ => adj_symm hu)
  have hle := hmax (u :: l) hl'
  simp at hle

private lemma mem_of_adj_last {l : List V} (hl : IsSimplePath G l)
    (hmax : ∀ l' : List V, IsSimplePath G l' → l'.length ≤ l.length)
    {u : V} (hu : G.Adj (l.getLast hl.1) u) : u ∈ l := by
  by_contra hnot
  have hl' : IsSimplePath G (l ++ [u]) := by
    refine ⟨by simp, ?_, ?_⟩
    · have hperm : (l ++ [u]).Perm (u :: l) := List.perm_append_comm
      exact hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hnot, hl.2.1⟩)
    · apply isChain_adj_append hl.2.2 (isChain_adj_singleton (G := G) u)
      intro _ _
      simpa using hu
  have hle := hmax (l ++ [u]) hl'
  simp at hle

/- ### Claim 0: No cycle of maximum path length -/

private lemma no_cycle_of_max_length (hc : G.Connected)
    {c : List V} (hcne : c ≠ []) (hnd : c.Nodup) (hch : c.IsChain G.Adj)
    (hclose : G.Adj (c.getLast hcne) (c.head hcne))
    (hlt : c.length < Fintype.card V)
    (hmax : ∀ l' : List V, IsSimplePath G l' → l'.length ≤ c.length) : False := by
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_adj_mem_not_mem hc hcne hlt
  obtain ⟨r, hr, hcr⟩ := List.mem_iff_getElem.mp hx
  let rot := c.drop r ++ c.take r
  have hperm : rot.Perm c := by
    rw [List.perm_iff_count]
    intro v
    have htd : c = c.take r ++ c.drop r := (List.take_append_drop r c).symm
    calc rot.count v = (c.drop r).count v + (c.take r).count v := List.count_append
      _ = (c.take r).count v + (c.drop r).count v := Nat.add_comm _ _
      _ = (c.take r ++ c.drop r).count v := List.count_append.symm
      _ = c.count v := by rw [← htd]
  have hrot_nd : rot.Nodup := hperm.nodup_iff.mpr hnd
  have hrot_len : rot.length = c.length := hperm.length_eq
  have hdrop_ne : c.drop r ≠ [] :=
    ne_nil_of_length_pos (by simp only [List.length_drop]; omega)
  have hrot_ne : rot ≠ [] :=
    ne_nil_of_length_pos (by rw [hrot_len]; omega)
  have hrot_ch : rot.IsChain G.Adj := by
    apply isChain_adj_append (isChain_adj_drop hch r) (isChain_adj_take hch r)
    intro hdne htne
    have hrt : 0 < r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      subst hr0; simp at htne
    rw [getLast_drop_eq hr hdne, head_take_eq hrt (by omega) htne]
    rw [← List.getLast_eq_getElem hcne, ← List.head_eq_getElem_zero hcne]
    exact hclose
  have hrot_head : rot.head hrot_ne = x := by
    rw [head_append_left_eq hdrop_ne hrot_ne, head_drop_eq hr hdrop_ne, hcr]
  have hy_rot : y ∉ rot := fun h => hy (hperm.mem_iff.mp h)
  have hl' : IsSimplePath G (y :: rot) := by
    refine ⟨List.cons_ne_nil y rot, List.nodup_cons.mpr ⟨hy_rot, hrot_nd⟩, ?_⟩
    apply isChain_adj_cons hrot_ch
    intro _
    rw [hrot_head]
    exact adj_symm hxy
  have hle := hmax (y :: rot) hl'
  simp [hrot_len] at hle

/-- Claim 0a: A maximum-length simple path of length `< |V|` in a connected graph has no
    crossing chord `(l[0], l[i+1])` and `(l[L-1], l[i])`. -/
private lemma no_crossing_chord (hc : G.Connected)
    (l : List V) (hl : IsSimplePath G l)
    (hmax : ∀ l' : List V, IsSimplePath G l' → l'.length ≤ l.length)
    (hlt : l.length < Fintype.card V)
    (i : ℕ) (hi : i + 1 < l.length)
    (h1 : G.Adj l[0] l[i + 1]) (h2 : G.Adj l[l.length - 1] l[i]) : False := by
  let A := l.take (i + 1)
  let B := l.drop (i + 1)
  let c := A ++ B.reverse
  have hperm : c.Perm l := by
    rw [List.perm_iff_count]
    intro v
    have htd : l = A ++ B := (List.take_append_drop (i + 1) l).symm
    calc c.count v = A.count v + B.reverse.count v := List.count_append
      _ = A.count v + B.count v := by rw [List.count_reverse]
      _ = (A ++ B).count v := List.count_append.symm
      _ = l.count v := by rw [← htd]
  have hA_ne : A ≠ [] :=
    ne_nil_of_length_pos (by simp only [A, List.length_take]; omega)
  have hB_ne : B ≠ [] :=
    ne_nil_of_length_pos (by simp only [B, List.length_drop]; omega)
  have hBr_ne : B.reverse ≠ [] :=
    ne_nil_of_length_pos (by simp only [B, List.length_reverse, List.length_drop]; omega)
  have hc_nd : c.Nodup := hperm.nodup_iff.mpr hl.2.1
  have hc_len : c.length = l.length := hperm.length_eq
  have hc_ne : c ≠ [] :=
    ne_nil_of_length_pos (by rw [hc_len]; omega)
  have hc_ch : c.IsChain G.Adj := by
    apply isChain_adj_append (isChain_adj_take hl.2.2 (i + 1))
      (isChain_adj_reverse (isChain_adj_drop hl.2.2 (i + 1)))
    intro _ _
    rw [getLast_take_eq (by omega) (by omega) hA_ne, head_reverse_eq hBr_ne hB_ne,
      getLast_drop_eq hi hB_ne]
    exact adj_symm h2
  have hclose : G.Adj (c.getLast hc_ne) (c.head hc_ne) := by
    rw [getLast_append_right_eq hBr_ne hc_ne, getLast_reverse_eq hBr_ne hB_ne,
      head_drop_eq hi hB_ne, head_append_left_eq hA_ne hc_ne,
      head_take_eq (by omega) (by omega) hA_ne]
    exact adj_symm h1
  exact no_cycle_of_max_length hc hc_ne hc_nd hc_ch hclose (by omega)
    (fun l' hl' => by rw [hc_len]; exact hmax l' hl')

/-- Claim 0b: A maximum-length simple path of length `< |V|` has no endpoint chord. -/
private lemma no_endpoint_chord (hc : G.Connected)
    (l : List V) (hl : IsSimplePath G l)
    (hmax : ∀ l' : List V, IsSimplePath G l' → l'.length ≤ l.length)
    (hlt : l.length < Fintype.card V) (hlen : 2 ≤ l.length)
    (h0 : G.Adj l[0] l[l.length - 1]) : False := by
  have hclose : G.Adj (l.getLast hl.1) (l.head hl.1) := by
    rw [List.getLast_eq_getElem hl.1, List.head_eq_getElem_zero hl.1]
    exact adj_symm h0
  exact no_cycle_of_max_length hc hl.1 hl.2.1 hl.2.2 hclose hlt hmax

/- ### Lemma 1: High-degree endpoints on a longest path -/

private lemma exists_max_simple_path [Nontrivial V] (hδ : 2 ≤ G.minDegree) :
    ∃ (l : List V) (hl : IsSimplePath G l),
      3 ≤ l.length ∧ (∀ l' : List V, IsSimplePath G l' → l'.length ≤ l.length) := by
  let v : V := Classical.arbitrary V
  have hv_deg : 2 ≤ (G.neighborFinset v).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact le_trans hδ (G.minDegree_le_degree v)
  obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset v).card)
  have huv : G.Adj v u := adj_of_mem_neighborFinset hu
  have hvw : G.Adj v w := adj_of_mem_neighborFinset hw
  have h3path : IsSimplePath G [u, v, w] := by
    refine ⟨by simp, ?_, ?_⟩
    · simp [G.ne_of_adj (adj_symm huv), huw, G.ne_of_adj hvw]
    · rw [List.isChain_iff_getElem]
      intro i hi
      match i with
      | 0 => exact adj_symm huv
      | 1 => exact hvw
      | _ + 2 => simp only [List.length_cons, List.length_nil] at hi; omega
  have h3le : 3 ≤ Fintype.card V := by
    have hcard : ([u, v, w] : List V).length ≤ Fintype.card V := by
      rw [← List.toFinset_card_of_nodup h3path.2.1]
      exact Finset.card_le_univ _
    simpa using hcard
  classical
  let lengths : Finset ℕ :=
    (Finset.range (Fintype.card V + 1)).filter (fun k => ∃ l : List V, IsSimplePath G l ∧ l.length = k)
  have h3mem : 3 ∈ lengths := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, [u, v, w], h3path, rfl⟩
  have hne : lengths.Nonempty := ⟨3, h3mem⟩
  let M := lengths.max' hne
  have hM_mem : M ∈ lengths := Finset.max'_mem lengths hne
  obtain ⟨l, hl, hlen⟩ := (Finset.mem_filter.mp hM_mem).2
  refine ⟨l, hl, ?_, ?_⟩
  · have := Finset.le_max' lengths 3 h3mem
    omega
  · intro l' hl'
    have hl'_le : l'.length ≤ Fintype.card V := by
      rw [← List.toFinset_card_of_nodup hl'.2.1]
      exact Finset.card_le_univ _
    have hmem' : l'.length ∈ lengths := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, l', hl', rfl⟩
    have := Finset.le_max' lengths l'.length hmem'
    omega

private lemma improve_low_head [Nontrivial V] (hc : G.Connected) (hδ : 2 ≤ G.minDegree)
    {l : List V} (hl : IsSimplePath G l)
    (hmax : ∀ l' : List V, IsSimplePath G l' → l'.length ≤ l.length)
    (hlt : l.length < Fintype.card V) (hlen3 : 3 ≤ l.length)
    (hlow : G.degree (l.head hl.1) < secondSmallestDegree G)
    (hhigh : secondSmallestDegree G ≤ G.degree (l.getLast hl.1)) :
    ∃ (l' : List V) (hl' : IsSimplePath G l'),
      l'.length = l.length ∧
      secondSmallestDegree G ≤ G.degree (l'.head hl'.1) ∧
      secondSmallestDegree G ≤ G.degree (l'.getLast hl'.1) := by
  have h01 : G.Adj (l.head hl.1) l[1] := by
    rw [List.head_eq_getElem_zero hl.1]
    exact (List.isChain_iff_getElem.mp hl.2.2) 0 (by omega)
  have h1mem : l[1] ∈ G.neighborFinset (l.head hl.1) :=
    mem_neighborFinset_of_adj h01
  have hdeg : 2 ≤ (G.neighborFinset (l.head hl.1)).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact le_trans hδ (G.minDegree_le_degree _)
  have her_ne : ((G.neighborFinset (l.head hl.1)).erase l[1]).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem h1mem]
    omega
  obtain ⟨u, hu⟩ := her_ne
  have hu_ne : u ≠ l[1] := (Finset.mem_erase.mp hu).1
  have hadj : G.Adj (l.head hl.1) u :=
    adj_of_mem_neighborFinset (Finset.mem_erase.mp hu).2
  have hu_mem : u ∈ l := mem_of_adj_head hl hmax hadj
  obtain ⟨j, hj, hlj⟩ := List.mem_iff_getElem.mp hu_mem
  have hj0 : j ≠ 0 := by
    intro h; subst h
    rw [List.head_eq_getElem_zero hl.1] at hadj
    rw [← hlj] at hadj
    exact adj_irrefl _ hadj
  have hj1 : j ≠ 1 := by
    intro h; subst h; exact hu_ne hlj.symm
  have hjlast : j ≠ l.length - 1 := by
    intro h
    have h0last : G.Adj l[0] l[l.length - 1] := by
      rw [← List.head_eq_getElem_zero hl.1]
      have hlj' : l[l.length - 1]'(by omega) = u := by
        simpa [h] using hlj
      rwa [hlj']
    exact no_endpoint_chord hc l hl hmax hlt (by omega) h0last
  have hj_ge2 : 2 ≤ j := by omega
  have hj_lt : j + 1 < l.length := by omega
  let A := l.take j
  let B := l.drop j
  let l' := A.reverse ++ B
  have hperm : l'.Perm l := by
    rw [List.perm_iff_count]
    intro v
    have htd : l = A ++ B := (List.take_append_drop j l).symm
    calc l'.count v = A.reverse.count v + B.count v := List.count_append
      _ = A.count v + B.count v := by rw [List.count_reverse]
      _ = (A ++ B).count v := List.count_append.symm
      _ = l.count v := by rw [← htd]
  have hA_ne : A ≠ [] :=
    ne_nil_of_length_pos (by simp only [A, List.length_take]; omega)
  have hAr_ne : A.reverse ≠ [] :=
    ne_nil_of_length_pos (by simp only [A, List.length_reverse, List.length_take]; omega)
  have hB_ne : B ≠ [] :=
    ne_nil_of_length_pos (by simp only [B, List.length_drop]; omega)
  have hl'_ne : l' ≠ [] :=
    ne_nil_of_length_pos (by rw [hperm.length_eq]; omega)
  have hl'_ch : l'.IsChain G.Adj := by
    apply isChain_adj_append (isChain_adj_reverse (isChain_adj_take hl.2.2 j))
      (isChain_adj_drop hl.2.2 j)
    intro _ _
    rw [getLast_reverse_eq hAr_ne hA_ne, head_take_eq (by omega) (by omega) hA_ne,
      head_drop_eq hj hB_ne, hlj]
    rwa [← List.head_eq_getElem_zero hl.1]
  have hl' : IsSimplePath G l' := ⟨hl'_ne, hperm.nodup_iff.mpr hl.2.1, hl'_ch⟩
  refine ⟨l', hl', hperm.length_eq, ?_, ?_⟩
  · rw [head_append_left_eq hAr_ne hl'_ne, head_reverse_eq hAr_ne hA_ne,
      getLast_take_eq (by omega) (by omega) hA_ne]
    have hne_end : l.head hl.1 ≠ l[j - 1]'(by omega) := by
      rw [List.head_eq_getElem_zero hl.1]
      intro heq
      have := (hl.2.1.getElem_inj_iff).mp heq
      omega
    rcases degree_pair (G := G) (l.head hl.1) (l[j - 1]'(by omega)) hne_end with h | h
    · omega
    · exact h
  · rw [getLast_append_right_eq hB_ne hl'_ne, getLast_drop_eq hj hB_ne,
      ← List.getLast_eq_getElem hl.1]
    exact hhigh

/-- Lemma 1: Under `2 ≤ G.minDegree`, there is a longest simple path whose endpoints both have
    degree `≥ secondSmallestDegree G`. -/
private lemma exists_longest_path_high_ends [Nontrivial V] (hc : G.Connected)
    (hδ : 2 ≤ G.minDegree)
    (hnohp : ¬ ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian) :
    ∃ (l : List V) (hl : IsSimplePath G l),
      3 ≤ l.length ∧
      (∀ l' : List V, IsSimplePath G l' → l'.length ≤ l.length) ∧
      secondSmallestDegree G ≤ G.degree (l.head hl.1) ∧
      secondSmallestDegree G ≤ G.degree (l.getLast hl.1) := by
  obtain ⟨l, hl, hlen3, hmax⟩ := exists_max_simple_path (G := G) hδ
  have hlt : l.length < Fintype.card V := length_lt_card_of_nohp hnohp hl
  have hend_ne : l.head hl.1 ≠ l.getLast hl.1 := by
    rw [List.head_eq_getElem_zero hl.1, List.getLast_eq_getElem hl.1]
    intro heq
    have := (hl.2.1.getElem_inj_iff).mp heq
    omega
  rcases degree_pair (G := G) (l.head hl.1) (l.getLast hl.1) hend_ne with hd0 | hdL
  · by_cases hdL : secondSmallestDegree G ≤ G.degree (l.getLast hl.1)
    · exact ⟨l, hl, hlen3, hmax, hd0, hdL⟩
    · have hrev_ne : l.reverse ≠ [] :=
        ne_nil_of_length_pos (by simp only [List.length_reverse]; omega)
      have hrev : IsSimplePath G l.reverse :=
        ⟨hrev_ne, List.nodup_reverse.mpr hl.2.1, isChain_adj_reverse hl.2.2⟩
      have hrev_max : ∀ l' : List V, IsSimplePath G l' → l'.length ≤ l.reverse.length := by
        intro l' hl'; rw [List.length_reverse]; exact hmax l' hl'
      obtain ⟨l', hl', hlen', hd0', hdL'⟩ := improve_low_head hc hδ hrev hrev_max
        (by simpa using hlt) (by simpa using hlen3)
        (by rw [head_reverse_eq hrev_ne hl.1]; omega)
        (by rw [getLast_reverse_eq hrev_ne hl.1]; exact hd0)
      exact ⟨l', hl', by rw [hlen', List.length_reverse]; exact hlen3,
        fun l'' hl'' => by rw [hlen', List.length_reverse]; exact hmax l'' hl'', hd0', hdL'⟩
  · by_cases hd0 : secondSmallestDegree G ≤ G.degree (l.head hl.1)
    · exact ⟨l, hl, hlen3, hmax, hd0, hdL⟩
    · obtain ⟨l', hl', hlen', hd0', hdL'⟩ :=
        improve_low_head hc hδ hl hmax hlt hlen3 (by omega) hdL
      exact ⟨l', hl', by rw [hlen']; exact hlen3,
        fun l'' hl'' => by rw [hlen']; exact hmax l'' hl'', hd0', hdL'⟩

/- ### Shared helpers for `S`, `T`, `C` on an `(n - 1)`-path -/

private lemma not_adj_head_outside
    (hnohp : ¬ ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian)
    {l : List V} (hl : IsSimplePath G l) {w : V} (hw : w ∉ l)
    (hlen : l.length + 1 = Fintype.card V) :
    ¬ G.Adj w (l.head hl.1) := by
  intro hadj
  exact false_of_perm_cons hnohp hl.2.1 hw hlen (List.Perm.refl (w :: l))
    (isChain_adj_cons hl.2.2 (fun _ => hadj))

private lemma not_adj_last_outside
    (hnohp : ¬ ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian)
    {l : List V} (hl : IsSimplePath G l) {w : V} (hw : w ∉ l)
    (hlen : l.length + 1 = Fintype.card V) :
    ¬ G.Adj w (l.getLast hl.1) := by
  intro hadj
  have hperm : (l ++ [w]).Perm (w :: l) := List.perm_append_comm
  have hch : (l ++ [w]).IsChain G.Adj := by
    apply isChain_adj_append hl.2.2 (isChain_adj_singleton (G := G) w)
    intro _ _
    simpa using adj_symm hadj
  exact false_of_perm_cons hnohp hl.2.1 hw hlen hperm hch

private lemma not_adj_S_and_C
    (hnohp : ¬ ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian)
    {l : List V} (hl : IsSimplePath G l) {w : V} (hw : w ∉ l)
    (hlen : l.length + 1 = Fintype.card V)
    {i : ℕ} (hi : i + 1 < l.length)
    (hS : G.Adj (l.head hl.1) l[i + 1]) (hC : G.Adj w l[i]) : False := by
  let A := l.take (i + 1)
  let B := l.drop (i + 1)
  let t := [w] ++ A.reverse ++ B
  have hperm : t.Perm (w :: l) := by
    rw [List.perm_iff_count]
    intro v
    have htd : l = A ++ B := (List.take_append_drop (i + 1) l).symm
    change ([w] ++ A.reverse ++ B).count v = ([w] ++ l).count v
    rw [htd]
    simp only [List.count_append, List.count_reverse]
    omega
  have hA_ne : A ≠ [] :=
    ne_nil_of_length_pos (by simp only [A, List.length_take]; omega)
  have hAr_ne : A.reverse ≠ [] :=
    ne_nil_of_length_pos (by simp only [A, List.length_reverse, List.length_take]; omega)
  have hB_ne : B ≠ [] :=
    ne_nil_of_length_pos (by simp only [B, List.length_drop]; omega)
  have h1_ch : ([w] ++ A.reverse).IsChain G.Adj := by
    apply isChain_adj_append (isChain_adj_singleton (G := G) w)
      (isChain_adj_reverse (isChain_adj_take hl.2.2 (i + 1)))
    intro _ _
    simp only [List.getLast_singleton]
    rw [head_reverse_eq hAr_ne hA_ne, getLast_take_eq (by omega) (by omega) hA_ne]
    simpa using hC
  have ht_ch : t.IsChain G.Adj := by
    apply isChain_adj_append h1_ch (isChain_adj_drop hl.2.2 (i + 1))
    intro h1ne _
    rw [getLast_append_right_eq hAr_ne h1ne, getLast_reverse_eq hAr_ne hA_ne,
      head_take_eq (by omega) (by omega) hA_ne, head_drop_eq hi hB_ne]
    rwa [← List.head_eq_getElem_zero hl.1]
  exact false_of_perm_cons hnohp hl.2.1 hw hlen hperm ht_ch

private lemma not_adj_T_and_C_succ
    (hnohp : ¬ ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian)
    {l : List V} (hl : IsSimplePath G l) {w : V} (hw : w ∉ l)
    (hlen : l.length + 1 = Fintype.card V)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < l.length)
    (hT : G.Adj (l.getLast hl.1) l[i - 1]) (hC : G.Adj w l[i]) : False := by
  let A := l.take i
  let B := l.drop i
  let t := A ++ B.reverse ++ [w]
  have hperm : t.Perm (w :: l) := by
    rw [List.perm_iff_count]
    intro v
    have htd : l = A ++ B := (List.take_append_drop i l).symm
    change (A ++ B.reverse ++ [w]).count v = ([w] ++ l).count v
    rw [htd]
    simp only [List.count_append, List.count_reverse]
    omega
  have hA_ne : A ≠ [] :=
    ne_nil_of_length_pos (by simp only [A, List.length_take]; omega)
  have hB_ne : B ≠ [] :=
    ne_nil_of_length_pos (by simp only [B, List.length_drop]; omega)
  have hBr_ne : B.reverse ≠ [] :=
    ne_nil_of_length_pos (by simp only [B, List.length_reverse, List.length_drop]; omega)
  have h1_ch : (A ++ B.reverse).IsChain G.Adj := by
    apply isChain_adj_append (isChain_adj_take hl.2.2 i)
      (isChain_adj_reverse (isChain_adj_drop hl.2.2 i))
    intro _ _
    rw [getLast_take_eq hi1 (by omega) hA_ne, head_reverse_eq hBr_ne hB_ne,
      getLast_drop_eq hi2 hB_ne, ← List.getLast_eq_getElem hl.1]
    exact adj_symm hT
  have ht_ch : t.IsChain G.Adj := by
    apply isChain_adj_append h1_ch (isChain_adj_singleton (G := G) w)
    intro h1ne _
    simp only [List.head_cons]
    rw [getLast_append_right_eq hBr_ne h1ne, getLast_reverse_eq hBr_ne hB_ne,
      head_drop_eq hi2 hB_ne]
    exact adj_symm hC
  exact false_of_perm_cons hnohp hl.2.1 hw hlen hperm ht_ch

private lemma card_S_eq_degree {l : List V} (hl : IsSimplePath G l)
    (hmax : ∀ l' : List V, IsSimplePath G l' → l'.length ≤ l.length) :
    ((Finset.range (l.length - 1)).filter
      (fun i => if h : i + 1 < l.length then G.Adj (l.head hl.1) l[i + 1] else False)).card =
      G.degree (l.head hl.1) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij
    (fun k hk => l[k + 1]'(by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      omega))
    (fun k hk => ?_)
    (fun k₁ hk₁ k₂ hk₂ heq => ?_)
    (fun u hu => ?_)
  · have hfilt := (Finset.mem_filter.mp hk).2
    have hlt : k + 1 < l.length := by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hk).1; omega
    simp only [dif_pos hlt] at hfilt
    exact mem_neighborFinset_of_adj hfilt
  · have h := (hl.2.1.getElem_inj_iff).mp heq
    omega
  · have hadj : G.Adj (l.head hl.1) u := adj_of_mem_neighborFinset hu
    have hmem : u ∈ l := mem_of_adj_head hl hmax hadj
    obtain ⟨m, hm, hlm⟩ := List.mem_iff_getElem.mp hmem
    have hm0 : m ≠ 0 := by
      intro h; subst h
      rw [List.head_eq_getElem_zero hl.1, ← hlm] at hadj
      exact adj_irrefl _ hadj
    refine ⟨m - 1, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      have hlt : m - 1 + 1 < l.length := by omega
      simp only [dif_pos hlt]
      have hm_eq : m - 1 + 1 = m := by omega
      simpa [hm_eq, hlm] using hadj
    · have hm_eq : m - 1 + 1 = m := by omega
      simpa [hm_eq] using hlm

private lemma card_T_eq_degree {l : List V} (hl : IsSimplePath G l)
    (hmax : ∀ l' : List V, IsSimplePath G l' → l'.length ≤ l.length) :
    ((Finset.range (l.length - 1)).filter
      (fun i => if h : i < l.length then G.Adj (l.getLast hl.1) l[i] else False)).card =
      G.degree (l.getLast hl.1) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij
    (fun k hk => l[k]'(by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      omega))
    (fun k hk => ?_)
    (fun k₁ hk₁ k₂ hk₂ heq => ?_)
    (fun u hu => ?_)
  · have hfilt := (Finset.mem_filter.mp hk).2
    have hlt : k < l.length := by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hk).1; omega
    simp only [dif_pos hlt] at hfilt
    exact mem_neighborFinset_of_adj hfilt
  · exact (hl.2.1.getElem_inj_iff).mp heq
  · have hadj : G.Adj (l.getLast hl.1) u := adj_of_mem_neighborFinset hu
    have hmem : u ∈ l := mem_of_adj_last hl hmax hadj
    obtain ⟨m, hm, hlm⟩ := List.mem_iff_getElem.mp hmem
    have hmlast : m ≠ l.length - 1 := by
      intro h
      rw [List.getLast_eq_getElem hl.1] at hadj
      have hlm' : l[l.length - 1]'(by omega) = u := by simpa [h] using hlm
      rw [← hlm'] at hadj
      exact adj_irrefl _ hadj
    refine ⟨m, ?_, hlm⟩
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    simp only [dif_pos hm]
    simpa [hlm] using hadj

private lemma card_C_eq_degree
    (hnohp : ¬ ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian)
    {l : List V} (hl : IsSimplePath G l) {w : V} (hw : w ∉ l)
    (hlen : l.length + 1 = Fintype.card V) :
    ((Finset.range (l.length - 1)).filter
      (fun i => if h : i < l.length then G.Adj w l[i] else False)).card =
      G.degree w := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij
    (fun k hk => l[k]'(by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      omega))
    (fun k hk => ?_)
    (fun k₁ hk₁ k₂ hk₂ heq => ?_)
    (fun u hu => ?_)
  · have hfilt := (Finset.mem_filter.mp hk).2
    have hlt : k < l.length := by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hk).1; omega
    simp only [dif_pos hlt] at hfilt
    exact mem_neighborFinset_of_adj hfilt
  · exact (hl.2.1.getElem_inj_iff).mp heq
  · have hadj : G.Adj w u := adj_of_mem_neighborFinset hu
    have hu_ne_w : u ≠ w := G.ne_of_adj (adj_symm hadj)
    have hmem : u ∈ l := by
      rcases mem_or_eq_of_length_add_one hl.2.1 hw hlen u with h | h
      · exact h
      · exact absurd h hu_ne_w
    obtain ⟨m, hm, hlm⟩ := List.mem_iff_getElem.mp hmem
    have hmlast : m ≠ l.length - 1 := by
      intro h
      have hbad : G.Adj w (l.getLast hl.1) := by
        rw [List.getLast_eq_getElem hl.1]
        have hlm' : l[l.length - 1]'(by omega) = u := by simpa [h] using hlm
        rwa [hlm']
      exact not_adj_last_outside hnohp hl hw hlen hbad
    refine ⟨m, ?_, hlm⟩
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    simp only [dif_pos hm]
    simpa [hlm] using hadj

/- ### Lemma 3: High-degree outside vertex violates Hall's condition -/

/-- Lemma 3 (Core Hall Contradiction): No `(2σ + 1)`-vertex simple path `l` in a `(2σ + 2)`-vertex
    graph satisfying Hall's condition can have `deg(l[0]) ≥ σ`, `deg(l[2σ]) ≥ σ`, and unique
    outside vertex `w` with `deg(w) ≥ σ` unless `G` has a Hamiltonian path. -/
private lemma no_high_deg_outside [Nontrivial V] (hc : G.Connected)
    (hord : Fintype.card V = 2 * secondSmallestDegree G + 2)
    (hhall : ∀ I : Finset V, G.IsIndepSet (I : Set V) →
      I.card ≤ (Finset.univ.filter (fun x => ∃ a ∈ I, G.Adj a x)).card)
    (hnohp : ¬ ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian)
    (l : List V) (hl : IsSimplePath G l) (hlen : l.length = 2 * secondSmallestDegree G + 1)
    (w : V) (hw : w ∉ l)
    (hd0 : secondSmallestDegree G ≤ G.degree (l.head hl.1))
    (hdL : secondSmallestDegree G ≤ G.degree (l.getLast hl.1))
    (hdw : secondSmallestDegree G ≤ G.degree w) : False := by
  set σ := secondSmallestDegree G with hσ_def
  have hlen_add : l.length + 1 = Fintype.card V := by omega
  have hmax : ∀ l' : List V, IsSimplePath G l' → l'.length ≤ l.length := by
    intro l' hl'
    have := length_lt_card_of_nohp hnohp hl'
    omega
  by_cases hσ0 : σ = 0
  · obtain ⟨x, hx, y, hy, hxy⟩ := exists_adj_mem_not_mem hc hl.1 (by omega)
    obtain ⟨r, hr, hrx⟩ := List.mem_iff_getElem.mp hx
    have hr0 : r = 0 := by omega
    subst hr0
    have hyw : y = w := by
      rcases mem_or_eq_of_length_add_one hl.2.1 hw hlen_add y with h | h
      · exact absurd h hy
      · exact h
    have hbad : G.Adj w (l.head hl.1) := by
      rw [List.head_eq_getElem_zero hl.1, hrx, ← hyw]
      exact adj_symm hxy
    exact not_adj_head_outside hnohp hl hw hlen_add hbad
  have hσ_pos : 1 ≤ σ := by omega
  have hlen_sub : l.length - 1 = 2 * σ := by omega
  let S : Finset ℕ := (Finset.range (l.length - 1)).filter
    (fun i => if h : i + 1 < l.length then G.Adj (l.head hl.1) l[i + 1] else False)
  let T : Finset ℕ := (Finset.range (l.length - 1)).filter
    (fun i => if h : i < l.length then G.Adj (l.getLast hl.1) l[i] else False)
  let C : Finset ℕ := (Finset.range (l.length - 1)).filter
    (fun i => if h : i < l.length then G.Adj w l[i] else False)
  have hS_ge : σ ≤ S.card := by rw [card_S_eq_degree hl hmax]; exact hd0
  have hT_ge : σ ≤ T.card := by rw [card_T_eq_degree hl hmax]; exact hdL
  have hC_ge : σ ≤ C.card := by rw [card_C_eq_degree hnohp hl hw hlen_add]; exact hdw
  have hS_sub : S ⊆ Finset.range (2 * σ) := by
    rw [← hlen_sub]; exact Finset.filter_subset _ _
  have hT_sub : T ⊆ Finset.range (2 * σ) := by
    rw [← hlen_sub]; exact Finset.filter_subset _ _
  have hC_sub : C ⊆ Finset.range (2 * σ) := by
    rw [← hlen_sub]; exact Finset.filter_subset _ _
  have hS_lt : ∀ {i}, i ∈ S → i < 2 * σ := fun h => Finset.mem_range.mp (hS_sub h)
  have hT_lt : ∀ {i}, i ∈ T → i < 2 * σ := fun h => Finset.mem_range.mp (hT_sub h)
  have hC_lt : ∀ {i}, i ∈ C → i < 2 * σ := fun h => Finset.mem_range.mp (hC_sub h)
  have hmemS : ∀ {i : ℕ} (hi : i < 2 * σ), i ∈ S ↔ G.Adj (l.head hl.1) (l[i + 1]'(by omega)) := by
    intro i hi
    simp only [S, Finset.mem_filter, Finset.mem_range, hlen_sub, dif_pos (by omega : i + 1 < l.length)]
    exact and_iff_right hi
  have hmemT : ∀ {i : ℕ} (hi : i < 2 * σ), i ∈ T ↔ G.Adj (l.getLast hl.1) (l[i]'(by omega)) := by
    intro i hi
    simp only [T, Finset.mem_filter, Finset.mem_range, hlen_sub, dif_pos (by omega : i < l.length)]
    exact and_iff_right hi
  have hmemC : ∀ {i : ℕ} (hi : i < 2 * σ), i ∈ C ↔ G.Adj w (l[i]'(by omega)) := by
    intro i hi
    simp only [C, Finset.mem_filter, Finset.mem_range, hlen_sub, dif_pos (by omega : i < l.length)]
    exact and_iff_right hi
  have hST_disj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro i hiS hiT
    have hi : i < 2 * σ := hS_lt hiS
    have h1 := (hmemS hi).mp hiS
    have h2 := (hmemT hi).mp hiT
    rw [List.head_eq_getElem_zero hl.1] at h1
    rw [List.getLast_eq_getElem hl.1] at h2
    exact no_crossing_chord hc l hl hmax (by omega) i (by omega) h1 h2
  have hST_union_le : (S ∪ T).card ≤ 2 * σ := by
    calc (S ∪ T).card ≤ (Finset.range (2 * σ)).card :=
          Finset.card_le_card (Finset.union_subset hS_sub hT_sub)
      _ = 2 * σ := Finset.card_range (2 * σ)
  have hST_card_sum : (S ∪ T).card = S.card + T.card :=
    Finset.card_union_of_disjoint hST_disj
  have hS_card : S.card = σ := by omega
  have hT_card : T.card = σ := by omega
  have hST_union : S ∪ T = Finset.range (2 * σ) := by
    apply Finset.eq_of_subset_of_card_le (Finset.union_subset hS_sub hT_sub)
    rw [Finset.card_range, hST_card_sum]
    omega
  have hSC_disj : Disjoint S C := by
    rw [Finset.disjoint_left]
    intro i hiS hiC
    have hi : i < 2 * σ := hS_lt hiS
    have h1 := (hmemS hi).mp hiS
    have h2 := (hmemC hi).mp hiC
    exact not_adj_S_and_C hnohp hl hw hlen_add (by omega) h1 h2
  have hC_sub_T : C ⊆ T := by
    intro i hiC
    have hi_rng : i ∈ S ∪ T := by rw [hST_union]; exact hC_sub hiC
    rcases Finset.mem_union.mp hi_rng with hiS | hiT
    · exact absurd hiC (Finset.disjoint_left.mp hSC_disj hiS)
    · exact hiT
  have hC_eq_T : C = T := Finset.eq_of_subset_of_card_le hC_sub_T (by omega)
  have hC_card : C.card = σ := by rw [hC_eq_T, hT_card]
  have hC_pos : ∀ i ∈ C, 1 ≤ i := by
    intro i hiC
    by_contra h0
    have hi0 : i = 0 := by omega
    subst hi0
    have hadj := (hmemC (by omega : 0 < 2 * σ)).mp hiC
    rw [← List.head_eq_getElem_zero hl.1] at hadj
    exact not_adj_head_outside hnohp hl hw hlen_add hadj
  have hC_pred_S : ∀ i ∈ C, i - 1 ∈ S := by
    intro i hiC
    have hi1 : 1 ≤ i := hC_pos i hiC
    have hi_lt : i < 2 * σ := hC_lt hiC
    have hwi := (hmemC hi_lt).mp hiC
    have hmem_rng : i - 1 ∈ S ∪ T := by
      rw [hST_union, Finset.mem_range]; omega
    rcases Finset.mem_union.mp hmem_rng with hS | hT
    · exact hS
    · have hTi := (hmemT (by omega : i - 1 < 2 * σ)).mp hT
      exact False.elim (not_adj_T_and_C_succ hnohp hl hw hlen_add hi1 (by omega) hTi hwi)
  have hC_img_sub : C.image (· - 1) ⊆ S := by
    intro x hx
    obtain ⟨i, hiC, rfl⟩ := Finset.mem_image.mp hx
    exact hC_pred_S i hiC
  have hC_img_card : (C.image (· - 1)).card = C.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    have ha1 := hC_pos a ha
    have hb1 := hC_pos b hb
    dsimp only at hab
    omega
  have hS_eq_img : C.image (· - 1) = S :=
    Finset.eq_of_subset_of_card_le hC_img_sub (by omega)
  have hS_iff_T_succ : ∀ j : ℕ, j ∈ S ↔ j + 1 ∈ T := by
    intro j
    constructor
    · intro hjS
      rw [← hS_eq_img] at hjS
      obtain ⟨i, hiC, hij⟩ := Finset.mem_image.mp hjS
      have hi1 := hC_pos i hiC
      have hi_eq : i = j + 1 := by omega
      rw [← hC_eq_T, ← hi_eq]
      exact hiC
    · intro hjT
      rw [← hC_eq_T] at hjT
      have hmem : (j + 1) - 1 ∈ C.image (· - 1) := Finset.mem_image_of_mem _ hjT
      rw [hS_eq_img] at hmem
      simpa using hmem
  have hS_iff_not_T : ∀ j < 2 * σ, j ∈ S ↔ j ∉ T := by
    intro j hj
    constructor
    · exact fun hjS => Finset.disjoint_left.mp hST_disj hjS
    · intro hnt
      have hmem : j ∈ S ∪ T := by rw [hST_union, Finset.mem_range]; exact hj
      rcases Finset.mem_union.mp hmem with h | h
      · exact h
      · exact absurd h hnt
  have hT_parity_aux : ∀ m : ℕ, ∀ j < 2 * σ, 2 * σ - 1 - j = m → (j ∈ T ↔ j % 2 = 1) := by
    intro m
    induction m with
    | zero =>
      intro j hj hm
      have hj_eq : j = 2 * σ - 1 := by omega
      subst hj_eq
      have hnotS : 2 * σ - 1 ∉ S := by
        intro hmem
        have h2s : 2 * σ - 1 + 1 ∈ T := (hS_iff_T_succ (2 * σ - 1)).mp hmem
        have heq : 2 * σ - 1 + 1 = 2 * σ := by omega
        rw [heq] at h2s
        have hlt2s : 2 * σ < 2 * σ := Finset.mem_range.mp (hT_sub h2s)
        omega
      have hinT : 2 * σ - 1 ∈ T := by
        by_contra hnt
        exact hnotS ((hS_iff_not_T (2 * σ - 1) (by omega)).mpr hnt)
      constructor <;> intro _
      · omega
      · exact hinT
    | succ m ih =>
      intro j hj hm
      have hjp1 := ih (j + 1) (by omega) (by omega)
      have hstep : j ∈ T ↔ j + 1 ∉ T := by
        rw [← hS_iff_T_succ j, hS_iff_not_T j hj]
        exact not_not.symm
      rw [hstep, hjp1]
      omega
  have hT_parity : ∀ j < 2 * σ, j ∈ T ↔ j % 2 = 1 :=
    fun j hj => hT_parity_aux (2 * σ - 1 - j) j hj rfl
  have hS_parity : ∀ j < 2 * σ, j ∈ S ↔ j % 2 = 0 := by
    intro j hj
    rw [hS_iff_not_T j hj, hT_parity j hj]
    omega
  have hno_even_adj : ∀ (a b : ℕ) (hab : a < b) (hb : b ≤ σ),
      ¬ G.Adj (l[2 * a]'(by omega)) (l[2 * b]'(by omega)) := by
    intro a b hab hb hadj
    by_cases ha0 : a = 0
    · subst ha0
      have hmem : 2 * b - 1 ∈ S := by
        rw [hmemS (by omega)]
        rw [List.head_eq_getElem_zero hl.1]
        have hidx : 2 * b - 1 + 1 = 2 * b := by omega
        simpa [hidx] using hadj
      have hpar := (hS_parity (2 * b - 1) (by omega)).mp hmem
      omega
    · by_cases hbσ : b = σ
      · subst hbσ
        have hmem : 2 * a ∈ T := by
          rw [hmemT (by omega)]
          rw [List.getLast_eq_getElem hl.1]
          have hidx : l.length - 1 = 2 * σ := by omega
          exact adj_symm (by simpa [hidx] using hadj)
        have hpar := (hT_parity (2 * a) (by omega)).mp hmem
        omega
      · have ha1 : 1 ≤ a := by omega
        have hb_lt : b < σ := by omega
        let A := l.take (2 * a)
        let M := (l.drop (2 * a + 1)).take (2 * b + 1 - (2 * a + 1))
        let D := l.drop (2 * b + 1)
        let v2a : V := l[2 * a]'(by omega)
        let t := D.reverse ++ [w] ++ A.reverse ++ M ++ [v2a]
        have hsplit : l = A ++ [v2a] ++ M ++ D :=
          list_split_four l (a := 2 * a) (b := 2 * b + 1) (by omega) (by omega)
        have hperm : t.Perm (w :: l) := by
          rw [List.perm_iff_count]
          intro v
          change (D.reverse ++ [w] ++ A.reverse ++ M ++ [v2a]).count v = ([w] ++ l).count v
          rw [hsplit]
          simp only [List.count_append, List.count_reverse]
          omega
        have hA_ne : A ≠ [] :=
          ne_nil_of_length_pos (by simp only [A, List.length_take]; omega)
        have hAr_ne : A.reverse ≠ [] :=
          ne_nil_of_length_pos (by simp only [A, List.length_reverse, List.length_take]; omega)
        have hM_ne : M ≠ [] :=
          ne_nil_of_length_pos (by simp only [M, List.length_take, List.length_drop]; omega)
        have hD_ne : D ≠ [] :=
          ne_nil_of_length_pos (by simp only [D, List.length_drop]; omega)
        have hDr_ne : D.reverse ≠ [] :=
          ne_nil_of_length_pos (by simp only [D, List.length_reverse, List.length_drop]; omega)
        have hw_2b1 : G.Adj w (l[2 * b + 1]'(by omega)) := by
          have hmem : 2 * b + 1 ∈ C := by
            rw [hC_eq_T, hT_parity (2 * b + 1) (by omega)]; omega
          exact (hmemC (by omega)).mp hmem
        have hw_2a1 : G.Adj w (l[2 * a - 1]'(by omega)) := by
          have hmem : 2 * a - 1 ∈ C := by
            rw [hC_eq_T, hT_parity (2 * a - 1) (by omega)]; omega
          exact (hmemC (by omega)).mp hmem
        have h0_2a1 : G.Adj (l[0]'(by omega)) (l[2 * a + 1]'(by omega)) := by
          have hmem : 2 * a ∈ S := by
            rw [hS_parity (2 * a) (by omega)]; omega
          have h := (hmemS (by omega)).mp hmem
          rwa [List.head_eq_getElem_zero hl.1] at h
        have hch1 : (D.reverse ++ [w]).IsChain G.Adj := by
          apply isChain_adj_append (isChain_adj_reverse (isChain_adj_drop hl.2.2 (2 * b + 1)))
            (isChain_adj_singleton (G := G) w)
          intro _ _
          simp only [List.head_cons]
          rw [getLast_reverse_eq hDr_ne hD_ne, head_drop_eq (by omega) hD_ne]
          exact adj_symm hw_2b1
        have hch2 : (D.reverse ++ [w] ++ A.reverse).IsChain G.Adj := by
          apply isChain_adj_append hch1
            (isChain_adj_reverse (isChain_adj_take hl.2.2 (2 * a)))
          intro h1ne _
          rw [getLast_append_right_eq (by simp) h1ne, List.getLast_singleton,
            head_reverse_eq hAr_ne hA_ne, getLast_take_eq (by omega) (by omega) hA_ne]
          exact hw_2a1
        have hch3 : (D.reverse ++ [w] ++ A.reverse ++ M).IsChain G.Adj := by
          apply isChain_adj_append hch2
            (isChain_adj_take (isChain_adj_drop hl.2.2 (2 * a + 1)) (2 * b + 1 - (2 * a + 1)))
          intro h2ne _
          rw [getLast_append_right_eq hAr_ne h2ne, getLast_reverse_eq hAr_ne hA_ne,
            head_take_eq (by omega) (by omega) hA_ne, head_slice_eq (by omega) (by omega) hM_ne]
          exact h0_2a1
        have hch4 : t.IsChain G.Adj := by
          apply isChain_adj_append hch3 (isChain_adj_singleton (G := G) v2a)
          intro h3ne _
          simp only [List.head_cons]
          rw [getLast_append_right_eq hM_ne h3ne, getLast_slice_eq (by omega) (by omega) hM_ne]
          have hidx : l[2 * a + 1 + (2 * b + 1 - (2 * a + 1)) - 1]'(by omega) =
              l[2 * b]'(by omega) := by
            congr 1; omega
          rw [hidx]
          exact adj_symm hadj
        exact false_of_perm_cons hnohp hl.2.1 hw hlen_add hperm hch4
  let evenSet : Finset V := (Finset.range (σ + 1)).image (fun k => l.getD (2 * k) w)
  have heven_card : evenSet.card = σ + 1 := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range (σ + 1)
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1 : k₁ < σ + 1 := Finset.mem_range.mp hk₁
      have h2 : k₂ < σ + 1 := Finset.mem_range.mp hk₂
      dsimp only at heq
      rw [List.getD_eq_getElem l w (by omega), List.getD_eq_getElem l w (by omega)] at heq
      have := (hl.2.1.getElem_inj_iff).mp heq
      omega
  have hw_not_even : w ∉ evenSet := by
    intro hmem
    obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hmem
    have hk_lt : k < σ + 1 := Finset.mem_range.mp hk
    rw [List.getD_eq_getElem l w (by omega)] at heq
    exact hw (heq ▸ List.getElem_mem (by omega))
  let I : Finset V := insert w evenSet
  have hI_card : I.card = σ + 2 := by
    simp [I, hw_not_even, heven_card]
  have hI_no_adj : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := by
    have hno_w_even : ∀ (k : ℕ) (hk : k < σ + 1), ¬ G.Adj w (l[2 * k]'(by omega)) := by
      intro k hk hadj
      by_cases hk0 : k = 0
      · subst hk0
        rw [← List.head_eq_getElem_zero hl.1] at hadj
        exact not_adj_head_outside hnohp hl hw hlen_add hadj
      · by_cases hkσ : k = σ
        · subst hkσ
          have hbad : G.Adj w (l.getLast hl.1) := by
            rw [List.getLast_eq_getElem hl.1]
            have hidx : l.length - 1 = 2 * σ := by omega
            simpa [hidx] using hadj
          exact not_adj_last_outside hnohp hl hw hlen_add hbad
        · have hmem : 2 * k ∈ C := (hmemC (by omega)).mpr hadj
          rw [hC_eq_T] at hmem
          have hpar := (hT_parity (2 * k) (by omega)).mp hmem
          omega
    intro x hx y hy hadj
    rcases Finset.mem_insert.mp hx with hx_w | hxE
    · rw [hx_w] at hadj
      rcases Finset.mem_insert.mp hy with hy_w | hyE
      · rw [hy_w] at hadj
        exact adj_irrefl _ hadj
      · obtain ⟨k, hk, hy_eq⟩ := Finset.mem_image.mp hyE
        have hk_lt : k < σ + 1 := Finset.mem_range.mp hk
        rw [← hy_eq, List.getD_eq_getElem l w (by omega)] at hadj
        exact hno_w_even k hk_lt hadj
    · obtain ⟨a, ha, hx_eq⟩ := Finset.mem_image.mp hxE
      have ha_lt : a < σ + 1 := Finset.mem_range.mp ha
      rw [← hx_eq, List.getD_eq_getElem l w (by omega)] at hadj
      rcases Finset.mem_insert.mp hy with hy_w | hyE
      · rw [hy_w] at hadj
        exact hno_w_even a ha_lt (adj_symm hadj)
      · obtain ⟨b, hb, hy_eq⟩ := Finset.mem_image.mp hyE
        have hb_lt : b < σ + 1 := Finset.mem_range.mp hb
        rw [← hy_eq, List.getD_eq_getElem l w (by omega)] at hadj
        rcases lt_trichotomy a b with hab | rfl | hba
        · exact hno_even_adj a b hab (by omega) hadj
        · exact adj_irrefl _ hadj
        · exact hno_even_adj b a hba (by omega) (adj_symm hadj)
  have hI_indep : G.IsIndepSet (I : Set V) := by
    intro x hx y hy _
    exact hI_no_adj x hx y hy
  let N_I : Finset V := Finset.univ.filter (fun x => ∃ a ∈ I, G.Adj a x)
  have hNI_disj : Disjoint N_I I := by
    rw [Finset.disjoint_left]
    intro x hxN hxI
    obtain ⟨a, haI, hax⟩ := (Finset.mem_filter.mp hxN).2
    exact hI_no_adj a haI x hxI hax
  have hcard_sum : N_I.card + I.card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hNI_disj]
    exact Finset.card_le_univ _
  have hhall_I : I.card ≤ N_I.card := hhall I hI_indep
  omega

/- ### Main Theorem (`H1_Strong`) -/

/-- Main Theorem (`H1_Strong`): Connected + `2 ≤ δ` + `|V| ≤ 2σ + 2` + Hall => Hamiltonian path. -/
theorem connected_minDegree_ge_two_order_le_two_sigma_add_two_hamiltonian
    [Nontrivial V] (hc : G.Connected)
    (hδ : 2 ≤ G.minDegree)
    (hord : Fintype.card V ≤ 2 * secondSmallestDegree G + 2)
    (hhall : ∀ I : Finset V, G.IsIndepSet (I : Set V) →
      I.card ≤ (Finset.univ.filter (fun x => ∃ a ∈ I, G.Adj a x)).card) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  by_contra hnohp
  set σ := secondSmallestDegree G with hσ_def
  obtain ⟨l, hl, hlen3, hmax, hd0, hdL⟩ := exists_longest_path_high_ends hc hδ hnohp
  have hlen_lt : l.length < Fintype.card V := length_lt_card_of_nohp hnohp hl
  let S : Finset ℕ := (Finset.range (l.length - 1)).filter
    (fun i => if h : i + 1 < l.length then G.Adj (l.head hl.1) l[i + 1] else False)
  let T : Finset ℕ := (Finset.range (l.length - 1)).filter
    (fun i => if h : i < l.length then G.Adj (l.getLast hl.1) l[i] else False)
  have hS_eq : S.card = G.degree (l.head hl.1) := card_S_eq_degree hl hmax
  have hT_eq : T.card = G.degree (l.getLast hl.1) := card_T_eq_degree hl hmax
  have hST_disj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro i hiS hiT
    have hi_lt : i < l.length - 1 := Finset.mem_range.mp (Finset.mem_filter.mp hiS).1
    have h1 := (Finset.mem_filter.mp hiS).2
    have h2 := (Finset.mem_filter.mp hiT).2
    simp only [dif_pos (by omega : i + 1 < l.length)] at h1
    simp only [dif_pos (by omega : i < l.length)] at h2
    rw [List.head_eq_getElem_zero hl.1] at h1
    rw [List.getLast_eq_getElem hl.1] at h2
    exact no_crossing_chord hc l hl hmax hlen_lt i (by omega) h1 h2
  have hST_card : (S ∪ T).card ≤ l.length - 1 := by
    calc (S ∪ T).card ≤ (Finset.range (l.length - 1)).card :=
          Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      _ = l.length - 1 := Finset.card_range _
  have hST_sum : (S ∪ T).card = S.card + T.card := Finset.card_union_of_disjoint hST_disj
  have hcard_eq : Fintype.card V = 2 * σ + 2 := by omega
  have hlen_eq : l.length = 2 * σ + 1 := by omega
  have hlen_add : l.length + 1 = Fintype.card V := by omega
  have hlen_sub : l.length - 1 = 2 * σ := by omega
  have hS_card : S.card = σ := by omega
  have hT_card : T.card = σ := by omega
  have hST_union : S ∪ T = Finset.range (2 * σ) := by
    apply Finset.eq_of_subset_of_card_le
      (by rw [← hlen_sub]; exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    rw [Finset.card_range, hST_sum]
    omega
  obtain ⟨w, hw⟩ := exists_not_mem_of_length_lt_card hlen_lt
  by_cases hdw : σ ≤ G.degree w
  · exact no_high_deg_outside hc hcard_eq hhall hnohp l hl hlen_eq w hw hd0 hdL hdw
  have hall_in_l : ∀ v ∈ l, σ ≤ G.degree v := by
    intro v hv
    have hvw : v ≠ w := fun h => hw (h ▸ hv)
    rcases degree_pair (G := G) v w hvw with h | h
    · exact h
    · omega
  let C : Finset ℕ := (Finset.range (l.length - 1)).filter
    (fun i => if h : i < l.length then G.Adj w l[i] else False)
  have hC_card : 2 ≤ C.card := by
    rw [card_C_eq_degree hnohp hl hw hlen_add]
    exact le_trans hδ (G.minDegree_le_degree w)
  have hS_sub : S ⊆ Finset.range (2 * σ) := by
    rw [← hlen_sub]; exact Finset.filter_subset _ _
  have hT_sub : T ⊆ Finset.range (2 * σ) := by
    rw [← hlen_sub]; exact Finset.filter_subset _ _
  have hC_sub : C ⊆ Finset.range (2 * σ) := by
    rw [← hlen_sub]; exact Finset.filter_subset _ _
  have hS_lt : ∀ {i}, i ∈ S → i < 2 * σ := fun h => Finset.mem_range.mp (hS_sub h)
  have hT_lt : ∀ {i}, i ∈ T → i < 2 * σ := fun h => Finset.mem_range.mp (hT_sub h)
  have hC_lt : ∀ {i}, i ∈ C → i < 2 * σ := fun h => Finset.mem_range.mp (hC_sub h)
  have hmemS : ∀ {i : ℕ} (hi : i < 2 * σ), i ∈ S ↔ G.Adj (l.head hl.1) (l[i + 1]'(by omega)) := by
    intro i hi
    simp only [S, Finset.mem_filter, Finset.mem_range, hlen_sub, dif_pos (by omega : i + 1 < l.length)]
    exact and_iff_right hi
  have hmemT : ∀ {i : ℕ} (hi : i < 2 * σ), i ∈ T ↔ G.Adj (l.getLast hl.1) (l[i]'(by omega)) := by
    intro i hi
    simp only [T, Finset.mem_filter, Finset.mem_range, hlen_sub, dif_pos (by omega : i < l.length)]
    exact and_iff_right hi
  have hmemC : ∀ {i : ℕ} (hi : i < 2 * σ), i ∈ C ↔ G.Adj w (l[i]'(by omega)) := by
    intro i hi
    simp only [C, Finset.mem_filter, Finset.mem_range, hlen_sub, dif_pos (by omega : i < l.length)]
    exact and_iff_right hi
  have hSC_disj : Disjoint S C := by
    rw [Finset.disjoint_left]
    intro i hiS hiC
    have hi : i < 2 * σ := hS_lt hiS
    have h1 := (hmemS hi).mp hiS
    have h2 := (hmemC hi).mp hiC
    exact not_adj_S_and_C hnohp hl hw hlen_add (by omega) h1 h2
  have hC_sub_T : C ⊆ T := by
    intro i hiC
    have hi_rng : i ∈ S ∪ T := by
      rw [hST_union, Finset.mem_range]
      exact hC_lt hiC
    rcases Finset.mem_union.mp hi_rng with hiS | hiT
    · exact absurd hiC (Finset.disjoint_left.mp hSC_disj hiS)
    · exact hiT
  have hC_pos : ∀ k ∈ C, 1 ≤ k := by
    intro k hkC
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0
    have hadj := (hmemC (by omega : 0 < 2 * σ)).mp hkC
    rw [← List.head_eq_getElem_zero hl.1] at hadj
    exact not_adj_head_outside hnohp hl hw hlen_add hadj
  have hC_pred_S : ∀ k ∈ C, k - 1 ∈ S := by
    intro k hkC
    have hk1 := hC_pos k hkC
    have hk_lt : k < 2 * σ := hC_lt hkC
    have hwk := (hmemC hk_lt).mp hkC
    have hmem_rng : k - 1 ∈ S ∪ T := by rw [hST_union, Finset.mem_range]; omega
    rcases Finset.mem_union.mp hmem_rng with hS | hT
    · exact hS
    · exact False.elim (not_adj_T_and_C_succ hnohp hl hw hlen_add hk1 (by omega)
        ((hmemT (by omega : k - 1 < 2 * σ)).mp hT) hwk)
  obtain ⟨a, haC, b, hbC, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
  obtain ⟨i, j, hiC, hjC, hij⟩ : ∃ i j, i ∈ C ∧ j ∈ C ∧ i < j := by
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact ⟨a, b, haC, hbC, hlt⟩
    · exact absurd rfl hab
    · exact ⟨b, a, hbC, haC, hgt⟩
  have hi1 : 1 ≤ i := hC_pos i hiC
  have hi_lt : i < 2 * σ := hC_lt hiC
  have hwi : G.Adj w (l[i]'(by omega)) := (hmemC hi_lt).mp hiC
  have hj_lt : j < 2 * σ := hC_lt hjC
  have hwj : G.Adj w (l[j]'(by omega)) := (hmemC hj_lt).mp hjC
  have hij2 : i + 2 ≤ j := by
    by_contra hlt
    have hjeq : j = i + 1 := by omega
    have hiS : i ∈ S := by
      have := hC_pred_S j hjC
      have hsub : j - 1 = i := by omega
      rwa [hsub] at this
    exact Finset.disjoint_left.mp hST_disj hiS (hC_sub_T hiC)
  -- Case 1: `j = i + 2` — replace `l[i+1]` with `w`, contradicting Lemma 3
  by_cases hcase1 : j = i + 2
  · let A := l.take (i + 1)
    let D := l.drop (i + 2)
    let w' : V := l[i + 1]'(by omega)
    let l' := A ++ [w] ++ D
    have hsplit : l = A ++ [w'] ++ D :=
      list_split_at l (i + 1) (by omega)
    have hperm : (w' :: l').Perm (w :: l) := by
      rw [List.perm_iff_count]
      intro v
      change ([w'] ++ (A ++ [w] ++ D)).count v = ([w] ++ l).count v
      rw [hsplit]
      simp only [List.count_append]
      omega
    have hnd_wl : (w :: l).Nodup := List.nodup_cons.mpr ⟨hw, hl.2.1⟩
    have hnd_w'l' : (w' :: l').Nodup := hperm.nodup_iff.mpr hnd_wl
    have hw'_not : w' ∉ l' := (List.nodup_cons.mp hnd_w'l').1
    have hl'_nd : l'.Nodup := (List.nodup_cons.mp hnd_w'l').2
    have hl'_len : l'.length = 2 * σ + 1 := by
      have := hperm.length_eq
      simp [hlen_eq] at this
      exact this
    have hA_ne : A ≠ [] :=
      ne_nil_of_length_pos (by simp only [A, List.length_take]; omega)
    have hD_ne : D ≠ [] :=
      ne_nil_of_length_pos (by simp only [D, List.length_drop]; omega)
    have hl'_ne : l' ≠ [] :=
      ne_nil_of_length_pos (by rw [hl'_len]; omega)
    have h1_ch : (A ++ [w]).IsChain G.Adj := by
      apply isChain_adj_append (isChain_adj_take hl.2.2 (i + 1))
        (isChain_adj_singleton (G := G) w)
      intro _ _
      simp only [List.head_cons]
      rw [getLast_take_eq (by omega) (by omega) hA_ne]
      exact adj_symm hwi
    have hl'_ch : l'.IsChain G.Adj := by
      apply isChain_adj_append h1_ch (isChain_adj_drop hl.2.2 (i + 2))
      intro h1ne _
      rw [getLast_append_right_eq (by simp) h1ne, List.getLast_singleton,
        head_drop_eq (by omega) hD_ne]
      simpa [hcase1] using hwj
    have hl' : IsSimplePath G l' := ⟨hl'_ne, hl'_nd, hl'_ch⟩
    have hd0' : σ ≤ G.degree (l'.head hl'.1) := by
      have h1ne : A ++ [w] ≠ [] := by simp
      rw [head_append_left_eq h1ne hl'_ne, head_append_left_eq hA_ne h1ne,
        head_take_eq (by omega) (by omega) hA_ne, ← List.head_eq_getElem_zero hl.1]
      exact hd0
    have hdL' : σ ≤ G.degree (l'.getLast hl'.1) := by
      rw [getLast_append_right_eq hD_ne hl'_ne, getLast_drop_eq (by omega) hD_ne,
        ← List.getLast_eq_getElem hl.1]
      exact hdL
    have hdw' : σ ≤ G.degree w' := hall_in_l w' (List.getElem_mem (by omega))
    exact no_high_deg_outside hc hcard_eq hhall hnohp l' hl' hl'_len w' hw'_not hd0' hdL' hdw'
  -- Case 2: `i + 3 ≤ j`
  have hij3 : i + 3 ≤ j := by omega
  have hip1_mem : i + 1 ∈ S ∪ T := by
    rw [hST_union, Finset.mem_range]; omega
  rcases Finset.mem_union.mp hip1_mem with hip1S | hip1T
  · -- Subcase 2b: `i + 1 ∈ S` (`l[0] ~ l[i + 2]`) — skip `l[i + 1]` and contradict Lemma 3
    have h0_i2 : G.Adj (l[0]'(by omega)) (l[i + 2]'(by omega)) := by
      have h := (hmemS (by omega : i + 1 < 2 * σ)).mp hip1S
      rw [List.head_eq_getElem_zero hl.1] at h
      have hidx : i + 1 + 1 = i + 2 := by omega
      simpa [hidx] using h
    let A := l.take (i + 1)
    let w' : V := l[i + 1]'(by omega)
    let M := (l.drop (i + 2)).take (j - (i + 2))
    let D := l.drop j
    let l' := M.reverse ++ A ++ [w] ++ D
    have hsplit : l = A ++ [w'] ++ M ++ D :=
      list_split_four l (a := i + 1) (b := j) (by omega) (by omega)
    have hperm : (w' :: l').Perm (w :: l) := by
      rw [List.perm_iff_count]
      intro v
      change ([w'] ++ (M.reverse ++ A ++ [w] ++ D)).count v = ([w] ++ l).count v
      rw [hsplit]
      simp only [List.count_append, List.count_reverse]
      omega
    have hnd_wl : (w :: l).Nodup := List.nodup_cons.mpr ⟨hw, hl.2.1⟩
    have hnd_w'l' : (w' :: l').Nodup := hperm.nodup_iff.mpr hnd_wl
    have hw'_not : w' ∉ l' := (List.nodup_cons.mp hnd_w'l').1
    have hl'_nd : l'.Nodup := (List.nodup_cons.mp hnd_w'l').2
    have hl'_len : l'.length = 2 * σ + 1 := by
      have := hperm.length_eq
      simp [hlen_eq] at this
      exact this
    have hA_ne : A ≠ [] :=
      ne_nil_of_length_pos (by simp only [A, List.length_take]; omega)
    have hM_ne : M ≠ [] :=
      ne_nil_of_length_pos (by simp only [M, List.length_take, List.length_drop]; omega)
    have hMr_ne : M.reverse ≠ [] :=
      ne_nil_of_length_pos (by simp only [M, List.length_reverse, List.length_take, List.length_drop]; omega)
    have hD_ne : D ≠ [] :=
      ne_nil_of_length_pos (by simp only [D, List.length_drop]; omega)
    have hl'_ne : l' ≠ [] :=
      ne_nil_of_length_pos (by rw [hl'_len]; omega)
    have hch1 : (M.reverse ++ A).IsChain G.Adj := by
      apply isChain_adj_append
        (isChain_adj_reverse (isChain_adj_take (isChain_adj_drop hl.2.2 (i + 2)) (j - (i + 2))))
        (isChain_adj_take hl.2.2 (i + 1))
      intro _ _
      rw [getLast_reverse_eq hMr_ne hM_ne, head_slice_eq (by omega) (by omega) hM_ne,
        head_take_eq (by omega) (by omega) hA_ne]
      exact adj_symm h0_i2
    have hch2 : (M.reverse ++ A ++ [w]).IsChain G.Adj := by
      apply isChain_adj_append hch1 (isChain_adj_singleton (G := G) w)
      intro h1ne _
      simp only [List.head_cons]
      rw [getLast_append_right_eq hA_ne h1ne, getLast_take_eq (by omega) (by omega) hA_ne]
      exact adj_symm hwi
    have hl'_ch : l'.IsChain G.Adj := by
      apply isChain_adj_append hch2 (isChain_adj_drop hl.2.2 j)
      intro h2ne _
      rw [getLast_append_right_eq (by simp) h2ne, List.getLast_singleton,
        head_drop_eq (by omega) hD_ne]
      exact hwj
    have hl' : IsSimplePath G l' := ⟨hl'_ne, hl'_nd, hl'_ch⟩
    have hd0' : σ ≤ G.degree (l'.head hl'.1) := by
      have h1ne : M.reverse ++ A ≠ [] :=
        ne_nil_of_length_pos (by simp only [M, A, List.length_append, List.length_reverse, List.length_take, List.length_drop]; omega)
      have h2ne : M.reverse ++ A ++ [w] ≠ [] := by simp
      rw [head_append_left_eq h2ne hl'_ne, head_append_left_eq h1ne h2ne,
        head_append_left_eq hMr_ne h1ne, head_reverse_eq hMr_ne hM_ne,
        getLast_slice_eq (by omega) (by omega) hM_ne]
      exact hall_in_l _ (List.getElem_mem (by omega))
    have hdL' : σ ≤ G.degree (l'.getLast hl'.1) := by
      rw [getLast_append_right_eq hD_ne hl'_ne, getLast_drop_eq (by omega) hD_ne,
        ← List.getLast_eq_getElem hl.1]
      exact hdL
    have hdw' : σ ≤ G.degree w' := hall_in_l w' (List.getElem_mem (by omega))
    exact no_high_deg_outside hc hcard_eq hhall hnohp l' hl' hl'_len w' hw'_not hd0' hdL' hdw'
  · -- Subcase 2a: `i + 1 ∈ T` (`l[2σ] ~ l[i + 1]`) — explicit Hamiltonian path
    have hlast_ip1 : G.Adj (l.getLast hl.1) (l[i + 1]'(by omega)) :=
      (hmemT (by omega : i + 1 < 2 * σ)).mp hip1T
    have hjS : j - 1 ∈ S := hC_pred_S j hjC
    have h0_j : G.Adj (l[0]'(by omega)) (l[j]'(by omega)) := by
      have h := (hmemS (by omega : j - 1 < 2 * σ)).mp hjS
      rw [List.head_eq_getElem_zero hl.1] at h
      have hidx : j - 1 + 1 = j := by omega
      simpa [hidx] using h
    let A := l.take (i + 1)
    let B := (l.drop (i + 1)).take (j - (i + 1))
    let D := l.drop j
    let t := [w] ++ A.reverse ++ D ++ B
    have hsplit : l = A ++ B ++ D := list_split_three l (a := i + 1) (b := j) (by omega)
    have hperm : t.Perm (w :: l) := by
      rw [List.perm_iff_count]
      intro v
      change ([w] ++ A.reverse ++ D ++ B).count v = ([w] ++ l).count v
      rw [hsplit]
      simp only [List.count_append, List.count_reverse]
      omega
    have hA_ne : A ≠ [] :=
      ne_nil_of_length_pos (by simp only [A, List.length_take]; omega)
    have hAr_ne : A.reverse ≠ [] :=
      ne_nil_of_length_pos (by simp only [A, List.length_reverse, List.length_take]; omega)
    have hB_ne : B ≠ [] :=
      ne_nil_of_length_pos (by simp only [B, List.length_take, List.length_drop]; omega)
    have hD_ne : D ≠ [] :=
      ne_nil_of_length_pos (by simp only [D, List.length_drop]; omega)
    have hch1 : ([w] ++ A.reverse).IsChain G.Adj := by
      apply isChain_adj_append (isChain_adj_singleton (G := G) w)
        (isChain_adj_reverse (isChain_adj_take hl.2.2 (i + 1)))
      intro _ _
      simp only [List.getLast_singleton]
      rw [head_reverse_eq hAr_ne hA_ne, getLast_take_eq (by omega) (by omega) hA_ne]
      exact hwi
    have hch2 : ([w] ++ A.reverse ++ D).IsChain G.Adj := by
      apply isChain_adj_append hch1 (isChain_adj_drop hl.2.2 j)
      intro h1ne _
      rw [getLast_append_right_eq hAr_ne h1ne, getLast_reverse_eq hAr_ne hA_ne,
        head_take_eq (by omega) (by omega) hA_ne, head_drop_eq (by omega) hD_ne]
      exact h0_j
    have ht_ch : t.IsChain G.Adj := by
      apply isChain_adj_append hch2
        (isChain_adj_take (isChain_adj_drop hl.2.2 (i + 1)) (j - (i + 1)))
      intro h2ne _
      rw [getLast_append_right_eq hD_ne h2ne, getLast_drop_eq (by omega) hD_ne,
        ← List.getLast_eq_getElem hl.1, head_slice_eq (by omega) (by omega) hB_ne]
      exact hlast_ip1
    exact false_of_perm_cons hnohp hl.2.1 hw hlen_add hperm ht_ch

end Proof

end OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1_H1_R1_H2_R1_H1_R1

open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1_H1_R1_H2_R1_H1_R1 in
theorem OMA.solution : OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1_H1_R1_H2_R1.H1 := by
  intro V _ _ _ G _ hc _ _ _ _ hord _ hhall _ hδ
  exact connected_minDegree_ge_two_order_le_two_sigma_add_two_hamiltonian hc (by omega) hord hhall
