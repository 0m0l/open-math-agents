import OMAReductions.R_the_exact_value_of_the_ramsey_number_r_4_6_p_0058_R1
import Mathlib

-- Step the-exact-value-of-the-ramsey-number-r-4-6-p-0058.R1.H1: hypothesis H1 of reduction the-exact-value-of-the-ramsey-number-r-4-6-p-0058.R1
-- Credit: @Pampasgras

/-!
The known lower bound `R(4,6) ≥ 36`: a graph on 35 vertices with no 4-clique and no independent 6-set.

The graph is the one G. Exoo printed as Table 1 of On the Ramsey Number R(4,6), Electron. J. Combin. 19
(2012), P66, https://doi.org/10.37236/2102, with his vertex labels 0 to 34. It has 248 edges.

`free` is an exhaustive search on bit sets that tries the largest vertex of the clique first, and
`free_sound` shows that a successful search excludes every clique of the given size. The kernel runs
it twice: on the graph for 4-cliques, and on the complement for 6-cliques (independent 6-sets).
-/

namespace OMA.Exoo35

/-- Row `i` of Exoo's Table 1 as a number: bit `j` is 1 when the vertices `i` and `j` are adjacent. -/
def rows : List ℕ :=
  [0x115b6aac4, 0x22ae6aa38, 0x11a795531, 0x225d955c2, 0x4855a2d86, 0x445aa4b46, 0x48aa51e29,
   0x44a558719, 0x1a98292bc, 0x1a64161e3, 0x2562468dc, 0x259189473, 0x28256a94c, 0x281a95613,
   0x14156a62c, 0x142a95983, 0x52928a2cc, 0x526145133, 0x6194254c3, 0x61681a83c, 0xe882589d,
   0xe441a467, 0xd424529e, 0xd818a16b, 0x70c056939, 0x70c0a96c6, 0x336a0639, 0x339509c6,
   0x4accc0c05, 0x45c33030a, 0x420f0cca0, 0x410f03350, 0x20303c305, 0x1030c3c0a, 0xf30f00f0]

/-- The neighbours of vertex `v` as a bit set. -/
def row (v : ℕ) : ℕ := rows.getD v 0

/-- Exoo's graph on 35 vertices. -/
def graph : SimpleGraph (Fin 35) where
  Adj u v := (row v).testBit u = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

/-- `free N v k c` checks that no `k` vertices below `v` that lie in the bit set `c` are pairwise
adjacent, where `N w` is the bit set of neighbours of `w`. The largest of the `k` vertices is
`v - 1`, and then the others lie in `c &&& N (v - 1)`, or it is smaller. -/
def free (N : ℕ → ℕ) : ℕ → ℕ → ℕ → Bool
  | _, 0, _ => false
  | 0, _ + 1, _ => true
  | v + 1, k + 1, c => (!c.testBit v || free N v k (c &&& N v)) && free N v (k + 1) c

theorem free_sound {n : ℕ} (G : SimpleGraph (Fin n)) (N : ℕ → ℕ)
    (hN : ∀ u v : Fin n, u < v → G.Adj u v → (N v).testBit u = true) (v : ℕ) :
    ∀ k c, free N v k c = true → ∀ s : Finset (Fin n),
      (∀ x ∈ s, x.val < v ∧ c.testBit x = true) → ¬ G.IsNClique k s := by
  induction v with
  | zero =>
    rintro (_ | k) c h s hs hc
    · simp [free] at h
    · obtain ⟨x, hx⟩ : s.Nonempty := Finset.card_pos.mp (by rw [hc.card_eq]; omega)
      exact Nat.not_lt_zero _ (hs x hx).1
  | succ v ih =>
    rintro (_ | k) c h s hs hc
    · simp [free] at h
    · simp only [free, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
      by_cases hv : ∃ x ∈ s, x.val = v
      · obtain ⟨x, hx, rfl⟩ := hv
        refine ih k _ (h.1.resolve_left (by simp [(hs x hx).2])) (s.erase x) ?_ (hc.erase_of_mem hx)
        intro y hy
        obtain ⟨hne, hy⟩ := Finset.mem_erase.mp hy
        have hlt : y.val < x.val := by
          have h1 := (hs y hy).1
          have h2 : y.val ≠ x.val := fun e => hne (Fin.ext e)
          omega
        exact ⟨hlt, by rw [Nat.testBit_and, (hs y hy).2, hN y x hlt (hc.isClique hy hx hne)]; rfl⟩
      · refine ih (k + 1) c h.2 s (fun y hy => ⟨?_, (hs y hy).2⟩) hc
        have h1 := (hs y hy).1
        have h2 : y.val ≠ v := fun e => hv ⟨y, hy, e⟩
        omega

theorem all_bits (x : Fin 35) : x.val < 35 ∧ (2 ^ 35 - 1).testBit x.val = true :=
  ⟨x.2, (Nat.testBit_two_pow_sub_one 35 x.val).trans (decide_eq_true x.2)⟩

/-- No four vertices are pairwise adjacent. -/
theorem graph_cliqueFree : graph.CliqueFree 4 := fun s =>
  free_sound graph row (fun _ _ _ h => h) 35 4 (2 ^ 35 - 1) (by decide +kernel) s
    fun x _ => all_bits x

/-- No six vertices are pairwise non-adjacent. -/
theorem graph_compl_cliqueFree : graphᶜ.CliqueFree 6 := fun s =>
  free_sound graphᶜ (fun v => (2 ^ 35 - 1) ^^^ row v)
    (fun u v _ h => by
      have h' : (row v).testBit u = false := Bool.eq_false_iff.mpr h.2
      rw [Nat.testBit_xor, (all_bits u).2, h']; rfl)
    35 6 (2 ^ 35 - 1) (by decide +kernel) s fun x _ => all_bits x

end OMA.Exoo35

theorem OMA.solution : OMA.R_the_exact_value_of_the_ramsey_number_r_4_6_p_0058_R1.H1 :=
  ⟨OMA.Exoo35.graph, OMA.Exoo35.graph_cliqueFree, OMA.Exoo35.graph_compl_cliqueFree⟩
