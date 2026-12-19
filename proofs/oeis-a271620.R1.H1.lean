import OMAReductions.R_oeis_a271620_R1
import Mathlib.Tactic

/-!
The zero family from N. B. Ho, Three-Pile Sharing Nim, Theorem 2
(arXiv:1506.06961). We work directly with labelled piles and an arbitrary
function satisfying the mex rule. Every option admits a reply with smaller spread.
-/
-- Credit: @DTitovAI

open OMA.S_oeis_a271620

private def GoodGap (d : ℕ) : Prop :=
  d = 0 ∨ ∃ k j : ℕ, d = 2 ^ (2 * k) * (2 * j + 1)

private lemma four_good {n : ℕ} (h : GoodGap n) : GoodGap (4 * n) := by
  rcases h with rfl | ⟨k, j, rfl⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨k + 1, j, ?_⟩
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
    ring

private lemma gap_cases (n : ℕ) : GoodGap n ∨ ∃ e, n = 2 * e ∧ GoodGap e := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · exact Or.inl (Or.inl hn)
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · rcases ih m (by omega) with h | ⟨e, he, h⟩
      · exact Or.inr ⟨m, by omega, h⟩
      · rw [show n = 4 * e by omega]
        exact Or.inl (four_good h)
    · exact Or.inl (Or.inr ⟨0, m, by simpa using hm⟩)

private lemma good_half {d s : ℕ} (hd : GoodGap d) (hs : 0 < s) (he : d = 2 * s) :
    ∃ t, s = 2 * t ∧ GoodGap t := by
  rcases hd with h | ⟨k, j, hk⟩
  · omega
  cases k with
  | zero => simp at hk; omega
  | succ k =>
    refine ⟨2 ^ (2 * k) * (2 * j + 1), ?_, Or.inr ⟨k, j, rfl⟩⟩
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add] at hk
    nlinarith

/-- For three distinct piles match one extreme to the middle, or equalize
the two extremes. In the boundary case the previous move split a good gap. -/
private lemma reply_sizes (x y z d : ℕ) (hd : GoodGap d)
    (hxy : x ≤ y) (hyz : y ≤ z) (hxz : x < z) (hlt : z < x + d)
    (hint : (x < y ∧ y < z) ∨ d = 2 * (z - x)) :
    ∃ t a e : ℕ, 0 < t ∧ x + 2 * t ≤ z ∧ e < d ∧ GoodGap e ∧
      (x + t = a ∨ x + t = a + e) ∧ (y = a ∨ y = a + e) ∧
      (z - t = a ∨ z - t = a + e) := by
  by_cases h : x = y ∨ y = z
  · obtain ⟨t, ht, hg⟩ := good_half hd (show 0 < z - x by omega) (by omega)
    rcases h with h | h
    · refine ⟨t, x, t, ?_, ?_, ?_, hg, ?_, ?_, ?_⟩ <;> omega
    · refine ⟨t, x + t, t, ?_, ?_, ?_, hg, ?_, ?_, ?_⟩ <;> omega
  by_cases hle : y - x ≤ z - y
  · rcases gap_cases (z - y - (y - x)) with hg | ⟨e, he, hg⟩
    · refine ⟨y - x, y, _, ?_, ?_, ?_, hg, ?_, ?_, ?_⟩ <;> omega
    · refine ⟨y - x + e, y, e, ?_, ?_, ?_, hg, ?_, ?_, ?_⟩ <;> omega
  · rcases gap_cases (y - x - (z - y)) with hg | ⟨e, he, hg⟩
    · refine ⟨z - y, x + (z - y), _, ?_, ?_, ?_, hg, ?_, ?_, ?_⟩ <;> omega
    · refine ⟨z - y + e, y - e, e, ?_, ?_, ?_, hg, ?_, ?_, ?_⟩ <;> omega

private lemma reply (q : Position) (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (d : ℕ) (hd : GoodGap d)
    (hij' : q i ≤ q j) (hjk' : q j ≤ q k) (hik' : q i < q k)
    (hlt : q k < q i + d) (hint : (q i < q j ∧ q j < q k) ∨ d = 2 * (q k - q i)) :
    ∃ r : Position, IsMove q r ∧ ∃ a e, e < d ∧ GoodGap e ∧
      ∀ l, r l = a ∨ r l = a + e := by
  obtain ⟨t, a, e, ht, ht', he, hg, hi, hj, hk⟩ :=
    reply_sizes (q i) (q j) (q k) d hd hij' hjk' hik' hlt hint
  let r : Position := fun l => if l = i then q i + t else if l = k then q k - t else q l
  refine ⟨r, ⟨k, i, hik.symm, t, ht, ht', by simp [r, hik.symm], by simp [r],
    fun l hlk hli => by simp [r, hli, hlk]⟩, a, e, he, hg, ?_⟩
  have cover : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      ∀ l : Fin 3, l = i ∨ l = j ∨ l = k := by decide
  intro l
  rcases cover i j k hij hik hjk l with rfl | rfl | rfl
  · simpa [r] using hi
  · simpa [r, hij.symm, hjk] using hj
  · simpa [r, hik.symm] using hk

private lemma zero_on_pair (g : Position → ℕ) (hg : IsGrundy g) (d : ℕ)
    (hd : GoodGap d) (a : ℕ) (p : Position) (hp : ∀ l, p l = a ∨ p l = a + d) :
    g p = 0 := by
  induction d using Nat.strong_induction_on generalizing a p with
  | h d ih =>
    apply Nat.le_zero.mp
    apply (hg p).2
    intro q hm
    obtain ⟨i, j, hij, t, ht, ht', hi, hj, rest⟩ := hm
    have third : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by decide
    obtain ⟨k, hki, hkj⟩ := third i j hij
    have hk := rest k hki hkj
    have pi := hp i
    have pj := hp j
    have back : ∃ r : Position, IsMove q r ∧ ∃ b e, e < d ∧ GoodGap e ∧
        ∀ l, r l = b ∨ r l = b + e := by
      rcases hp k with h | h
      · exact reply q k j i hkj hki hij.symm d hd
          (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact reply q j i k hij.symm hkj.symm hki.symm d hd
          (by omega) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨r, hr, b, e, he, good, paired⟩ := back
    intro hzero
    exact (hg q).1 r hr ((ih e he good b r paired).trans hzero.symm)

theorem OMA.solution : OMA.R_oeis_a271620_R1.H1 := by
  intro g hg k j
  apply zero_on_pair g hg _ (Or.inr ⟨k, j, rfl⟩) 0
  intro i
  fin_cases i <;> simp
