import OMAStatements.S_oeis_a194659

/-!
# Long blocks of large differences between two prime crossing times

The first input follows on paper from Maynard's theorem on admissible linear
forms after a Chinese remainder construction. The second input is the
conjectured density in OEIS A194659.
-/

namespace OMA.R_oeis_a194659_R1

open OMA.S_oeis_a194659

/-- Every fixed level is eventually reached throughout the dyadic prime intervals. -/
private def Growth : Prop := ∀ n : ℕ, ∃ r : ℕ, ∀ x : ℕ, r ≤ x →
  n ≤ Nat.primeCounting x - Nat.primeCounting (x / 2)

/-- A long prime-free interval whose half-sized copy contains many primes. -/
def H1 : Prop := ∀ b k : ℕ, ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
  ∃ u v : ℕ, X ≤ u / 2 ∧ v / 2 ≤ 2 * X ∧ u + b < v ∧
    Nat.primeCounting v = Nat.primeCounting u ∧
    Nat.primeCounting (u / 2) + k ≤ Nat.primeCounting (v / 2)

theorem previous_crossing {n u : ℕ}
    (h : n < Nat.primeCounting u - Nat.primeCounting (u / 2)) : G n ≤ u := by
  classical
  let t := Nat.primesLE u \ Nat.primesLE (u / 2)
  have ht : t.card = Nat.primeCounting u - Nat.primeCounting (u / 2) := by
    change (Nat.primesLE u \ Nat.primesLE (u / 2)).card = _
    rw [Finset.card_sdiff_of_subset (Nat.primesLE_mono (Nat.div_le_self u 2)),
      Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
  have hn : n < t.card := ht ▸ h
  have hne : t.Nonempty := Finset.card_pos.mp (by omega)
  let p := t.max' hne
  have hp : p ∈ t := t.max'_mem hne
  have hp' := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1
  have hs : t.erase p ⊆ (Finset.Ioo (p / 2) p).filter Nat.Prime := by
    intro x hx
    obtain ⟨hne', hxt⟩ := Finset.mem_erase.mp hx
    obtain ⟨hxu, hhalf⟩ := Finset.mem_sdiff.mp hxt
    obtain ⟨_, hxprime⟩ := Nat.mem_primesLE.mp hxu
    have hxu' : u / 2 < x := by
      by_contra! hle
      exact hhalf (Nat.mem_primesLE.mpr ⟨hle, hxprime⟩)
    have hxp : x ≤ p := t.le_max' x hxt
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr
      ⟨lt_of_le_of_lt (Nat.div_le_div_right hp'.1) hxu', lt_of_le_of_ne hxp hne'⟩, hxprime⟩
  have hcard := Finset.card_le_card hs
  rw [Finset.card_erase_of_mem hp] at hcard
  unfold G
  apply csSup_le'
  intro q hq
  by_contra! hlt
  have hbad := hq.2 p (hp'.1.trans hlt.le) hp'.2
  omega

private theorem later_crossing (hg : Growth) {n v : ℕ}
    (h : Nat.primeCounting v - Nat.primeCounting (v / 2) < n) : v < R n := by
  let s := {r : ℕ | ∀ x : ℕ, r ≤ x → n ≤ Nat.primeCounting x - Nat.primeCounting (x / 2)}
  have hne : s.Nonempty := hg n
  have hm : sInf s ∈ s := csInf_mem hne
  change v < sInf s
  by_contra! hle
  exact (not_le_of_gt h) (hm v hle)

/-- The prime cluster inside each large dyadic window makes every level permanent. -/
private theorem growth_of_clusters (hc : H1) : Growth := by
  intro n
  obtain ⟨N, hN⟩ := hc 0 n
  refine ⟨2 * N, ?_⟩
  intro x hx
  obtain ⟨u,v,hl,hr,_,_,hp⟩ := hN (x / 2) (by omega)
  have hlo := Nat.monotone_primeCounting hl
  have hhi := Nat.monotone_primeCounting (show v / 2 ≤ x by omega)
  omega

/-- Every prescribed length and height occur together, starting beyond any prescribed index. -/
theorem large_blocks (hc : H1) (b len initial : ℕ) :
    ∃ n : ℕ, initial < n ∧ ∀ j : ℕ, j < len → (b : ℤ) < a (n + j) := by
  obtain ⟨N,hN⟩ := hc b (initial + len + 2)
  obtain ⟨u,v,_,_,huv,heq,hdrop⟩ := hN N le_rfl
  let f := Nat.primeCounting u - Nat.primeCounting (u / 2)
  let g := Nat.primeCounting v - Nat.primeCounting (v / 2)
  have hhalf := Nat.monotone_primeCounting (Nat.div_le_self v 2)
  have hdiff : g + initial + len + 2 ≤ f := by dsimp [f,g]; omega
  refine ⟨g + initial + 1, by omega, ?_⟩
  intro j hj
  have hprev : G (g + initial + 1 + j) ≤ u := previous_crossing (by change _ < f; omega)
  have hnext : v < R (g + initial + 1 + j) :=
    later_crossing (growth_of_clusters hc) (by change g < _; omega)
  unfold a
  omega

/-- Shevelev's second conjecture, the exact density of nonzero differences. -/
def H2 : Prop := Filter.Tendsto
  (fun N : ℕ => (((Finset.Icc 1 N).filter (fun n => a n ≠ 0)).card : ℝ) / (N : ℝ))
  Filter.atTop (nhds (2 / (Real.exp 2 + 1)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a194659.main := by
  intro hc hd
  refine ⟨?_, hd⟩
  intro M
  obtain ⟨n, hn, h⟩ := large_blocks hc M.toNat 1 0
  have hb := h 0 (by decide)
  simp only [Nat.add_zero] at hb
  exact ⟨n, by omega, by omega⟩

end OMA.R_oeis_a194659_R1
