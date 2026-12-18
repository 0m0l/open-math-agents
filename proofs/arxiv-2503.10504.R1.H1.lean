import OMAReductions.R_arxiv_2503_10504_R1
import Mathlib

-- Step arxiv-2503.10504.R1.H1: A shortest odd closed walk has length L at least 11; each vertex meets at most 2 of its positions while each position has 4 neighbours, so 4L is at most 40, a contradiction.
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_arxiv_2503_10504_R1.H1 := by
  show ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V ≤ 20 → (∀ x, ∃ f : Fin 4 → V, Function.Injective f ∧ ∀ i, G.Adj x (f i)) → (∀ x (w : G.Walk x x), w.length ≤ 9 → Even w.length) → G.Colorable 2
  intro V _ G hcard hdeg hshort
  classical
  rw [SimpleGraph.two_colorable_iff_forall_loop_even]
  by_contra hcon
  obtain ⟨u0, hu0⟩ := not_forall.mp hcon
  obtain ⟨w0, hw0⟩ := not_forall.mp hu0
  have hex : ∃ L : ℕ, ∃ (u : V) (w : G.Walk u u), w.length = L ∧ ¬ Even L :=
    ⟨w0.length, u0, w0, rfl, hw0⟩
  have hL := Nat.find_spec hex
  have hmin : ∀ m : ℕ, m < Nat.find hex → ¬ ∃ (u : V) (w : G.Walk u u), w.length = m ∧ ¬ Even m :=
    fun m hm => Nat.find_min hex hm
  generalize Nat.find hex = L at hL hmin
  obtain ⟨x, w, hwL, hodd⟩ := hL
  have hLodd : L % 2 = 1 := by
    rw [Nat.even_iff] at hodd
    omega
  have hL11 : 11 ≤ L := by
    by_contra hlt
    have hE : Even w.length := hshort x w (by omega)
    rw [hwL] at hE
    exact hodd hE
  have hev : ∀ (v : V) (p : G.Walk v v), p.length < L → p.length % 2 = 0 := by
    intro v p hp
    by_contra hne
    exact hmin p.length hp ⟨v, p, rfl, by rw [Nat.even_iff]; exact hne⟩
  have hc0 : w.getVert 0 = x := w.getVert_zero
  have hcL : w.getVert L = x := by
    rw [← hwL]
    exact w.getVert_length
  have hadj : ∀ i, i < L → G.Adj (w.getVert i) (w.getVert (i + 1)) := by
    intro i hi
    exact w.adj_getVert_succ (by omega)
  have hseg : ∀ i j, i ≤ j → j ≤ L →
      ∃ p : G.Walk (w.getVert i) (w.getVert j), p.length = j - i := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base =>
      intro _
      exact ⟨SimpleGraph.Walk.nil, by simp⟩
    | succ j hij ih =>
      intro hj
      obtain ⟨p, hp⟩ := ih (by omega)
      exact ⟨p.concat (hadj j (by omega)), by rw [SimpleGraph.Walk.length_concat, hp]; omega⟩
  have hkey : ∀ (v : V) (i j : ℕ), i < j → j < L → G.Adj v (w.getVert i) →
      G.Adj v (w.getVert j) → (j - i = 2 ∨ j - i = L - 2) := by
    intro v i j hij hjL hvi hvj
    obtain ⟨p, hp⟩ := hseg i j (by omega) (by omega)
    obtain ⟨q1, hq1⟩ := hseg j L (by omega) (le_refl L)
    obtain ⟨q2, hq2⟩ := hseg 0 i (by omega) (by omega)
    have hA := hev v (SimpleGraph.Walk.cons hvi (p.concat hvj.symm))
    have hB := hev v (SimpleGraph.Walk.cons hvj
      ((q1.append (q2.copy (hc0.trans hcL.symm) rfl)).concat hvi.symm))
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_concat,
      SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_copy, hp, hq1, hq2] at hA hB
    omega
  have hcnt : ∀ v : V, (Finset.bipartiteBelow (fun (i : ℕ) (y : V) => G.Adj (w.getVert i) y)
      (Finset.range L) v).card ≤ 2 := by
    intro v
    by_contra hgt
    have h3 : 2 < (Finset.bipartiteBelow (fun (i : ℕ) (y : V) => G.Adj (w.getVert i) y)
        (Finset.range L) v).card := by omega
    rw [Finset.two_lt_card] at h3
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := h3
    simp only [Finset.mem_bipartiteBelow, Finset.mem_range] at ha hb hc
    have k1 : a < b → (b - a = 2 ∨ b - a = L - 2) :=
      fun h => hkey v a b h hb.1 ha.2.symm hb.2.symm
    have k2 : b < a → (a - b = 2 ∨ a - b = L - 2) :=
      fun h => hkey v b a h ha.1 hb.2.symm ha.2.symm
    have k3 : a < c → (c - a = 2 ∨ c - a = L - 2) :=
      fun h => hkey v a c h hc.1 ha.2.symm hc.2.symm
    have k4 : c < a → (a - c = 2 ∨ a - c = L - 2) :=
      fun h => hkey v c a h ha.1 hc.2.symm ha.2.symm
    have k5 : b < c → (c - b = 2 ∨ c - b = L - 2) :=
      fun h => hkey v b c h hc.1 hb.2.symm hc.2.symm
    have k6 : c < b → (b - c = 2 ∨ b - c = L - 2) :=
      fun h => hkey v c b h hb.1 hc.2.symm hb.2.symm
    omega
  have hlow : ∀ i ∈ Finset.range L, 4 ≤ (Finset.bipartiteAbove
      (fun (i : ℕ) (y : V) => G.Adj (w.getVert i) y) (Finset.univ : Finset V) i).card := by
    intro i _
    obtain ⟨f, hf, hfa⟩ := hdeg (w.getVert i)
    have himg : (Finset.image f Finset.univ).card = 4 := by
      rw [Finset.card_image_of_injective _ hf]
      simp
    have hsub : Finset.image f Finset.univ ⊆ Finset.bipartiteAbove
        (fun (i : ℕ) (y : V) => G.Adj (w.getVert i) y) (Finset.univ : Finset V) i := by
      intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨k, _, rfl⟩ := hy
      rw [Finset.mem_bipartiteAbove]
      exact ⟨Finset.mem_univ _, hfa k⟩
    have hle := Finset.card_le_card hsub
    omega
  have hdc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (fun (i : ℕ) (y : V) => G.Adj (w.getVert i) y)
    (s := Finset.range L) (t := (Finset.univ : Finset V))
  have hfin : L * 4 ≤ Fintype.card V * 2 := by
    calc L * 4 = ∑ _i ∈ Finset.range L, 4 := by simp
      _ ≤ ∑ i ∈ Finset.range L, (Finset.bipartiteAbove
          (fun (i : ℕ) (y : V) => G.Adj (w.getVert i) y) (Finset.univ : Finset V) i).card :=
        Finset.sum_le_sum hlow
      _ = ∑ v ∈ (Finset.univ : Finset V), (Finset.bipartiteBelow
          (fun (i : ℕ) (y : V) => G.Adj (w.getVert i) y) (Finset.range L) v).card := hdc
      _ ≤ ∑ _v ∈ (Finset.univ : Finset V), 2 := Finset.sum_le_sum (fun v _ => hcnt v)
      _ = Fintype.card V * 2 := by simp
  omega
