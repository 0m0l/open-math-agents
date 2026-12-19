import FormalConjectures.ErdosProblems.«35»

/-!
# Erdős Problem 35

Shortened from the incumbent formalization, which is reused throughout: Petridis's translate
argument with an upper cutoff (`clip`, `fresh`, the insertion count, the blocking argument for
old or overflowing translates, the minimal-deficit base), the bounded part of the basis, the
interval parts, and the covering of a suffix by `min + k • B`.

* G. Petridis, New Proofs of Plünnecke-Type Estimates for Product Sets in Groups.
  https://arxiv.org/abs/1101.3507
* R. Jin, Density Versions of Plünnecke Inequality, Section 4.
  https://jinr.people.charleston.edu/research/plunnecke2-revised.pdf

The incumbent adapted the Apache 2.0 proof by Codex and GPT-5.6 Sol.
https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos35.lean
https://www.apache.org/licenses/LICENSE-2.0

Changes: instead of Jin's minimum-density prefix decomposition with a general density
parameter, a strong induction on `n` splits `(0, n]` at the point `d` maximizing the density
of the suffix `(d, n]`; that suffix has density at least `σ(A)` and no denser sub-suffix, so the
truncated Plünnecke estimate applies to it directly and the prefix is the induction hypothesis.
The Petridis translate bound is proved inside the truncated estimate, the power chain is
non-strict with strictness used once at the end, `k = 0` is excluded by case analysis, and
`C ^ k = p⁻¹` comes from `Real.rpow_inv_natCast_pow`. The translate identity is closed by
`simp` and `aesop`, and unused imports and helper lemmas are dropped.
-/

open scoped Pointwise Classical
open Finset

namespace OMA.SchnirelmannExpansion

private abbrev cardR (S : Finset ℕ) : ℝ := S.card

private lemma cardR_mono {S T : Finset ℕ} (h : S ⊆ T) : cardR S ≤ cardR T :=
  Nat.cast_le.mpr (card_le_card h)

private lemma cardR_sdiff {S T : Finset ℕ} (h : S ⊆ T) :
    cardR (T \ S) + cardR S = cardR T := by
  simpa only [cardR, Nat.cast_add] using
    congrArg (fun m : ℕ => (m : ℝ)) (card_sdiff_add_card_eq_card h)

private def clip (n : ℕ) (Y : Finset ℕ) : Finset ℕ := Y.filter (· ≤ n)

private lemma mem_clip_add {n z : ℕ} {Y S : Finset ℕ} :
    z ∈ clip n (Y + S) ↔ z ≤ n ∧ ∃ y ∈ Y, ∃ s ∈ S, y + s = z := by
  rw [clip, mem_filter, Finset.mem_add, and_comm]

/-- Points of the base whose translate gives a new point under the cutoff. -/
private def fresh (n c : ℕ) (Y V : Finset ℕ) : Finset ℕ :=
  Y.filter fun y => y + c ≤ n ∧ y + c ∉ V

private lemma card_clip_insert (n c : ℕ) (Y S : Finset ℕ) :
    cardR (clip n (Y + insert c S)) =
      cardR (clip n (Y + S)) + cardR (fresh n c Y (clip n (Y + S))) := by
  have union_eq : clip n (Y + insert c S) = clip n (Y + {c}) ∪ clip n (Y + S) := by
    simp only [insert_eq, Finset.add_union, clip, filter_union]
  have new_eq (V : Finset ℕ) : clip n (Y + {c}) \ V = fresh n c Y V + {c} := by
    ext; simp [fresh, clip, Finset.mem_add]; aesop
  unfold cardR
  rw [union_eq, ← card_sdiff_add_card, new_eq, card_add_singleton, Nat.cast_add, add_comm]

/-- Petridis's argument with a cutoff, for a base minimizing the one-step deficit. -/
private lemma truncated_plunnecke {n k : ℕ} {X B : Finset ℕ} {C : ℝ} (hC : 0 < C)
    (htop : ∀ U ⊆ X, C ^ (k + 1) * cardR U ≤ cardR (clip n (U + (k + 1) • B))) :
    C * cardR X ≤ cardR (clip n (X + B)) := by
  by_contra! h
  obtain ⟨Y, hY, hmin⟩ := exists_min_image X.powerset
    (fun U => cardR (clip n (U + B)) - C * cardR U) ⟨X, mem_powerset_self _⟩
  have hYX := mem_powerset.1 hY
  have htr (S : Finset ℕ) : cardR (clip n (Y + B + S)) ≤ C * cardR (clip n (Y + S)) := by
    induction S using Finset.induction_on with
    | empty => simp [clip, cardR]
    | insert c S _ ih =>
      rw [card_clip_insert, card_clip_insert]
      set D := fresh n c Y (clip n (Y + S))
      set E := fresh n c (Y + B) (clip n (Y + B + S))
      have hD : D ⊆ Y := filter_subset _ _
      have hE : E ⊆ clip n (Y + B) := fun z hz => by
        obtain ⟨hz, hn, _⟩ := mem_filter.1 hz
        exact mem_filter.2 ⟨hz, by omega⟩
      -- A sum from an old or overflowing base point cannot give a fresh sum.
      have blocked : clip n ((Y \ D) + B) ⊆ clip n (Y + B) \ E := fun z hz => by
        obtain ⟨hzn, x, hx, b, hb, rfl⟩ := mem_clip_add.1 hz
        obtain ⟨hxX, hxD⟩ := mem_sdiff.1 hx
        refine mem_sdiff.2 ⟨mem_clip_add.2 ⟨hzn, x, hxX, b, hb, rfl⟩, fun hzE => ?_⟩
        obtain ⟨_, hn, hnew⟩ := mem_filter.1 hzE
        have hxOld : x + c ∈ clip n (Y + S) := by
          by_contra h
          exact hxD (mem_filter.2 ⟨hxX, by omega, h⟩)
        obtain ⟨_, a, ha, s, hs, he⟩ := mem_clip_add.1 hxOld
        exact hnew (mem_clip_add.2 ⟨hn, a + b, add_mem_add ha hb, s, hs, by omega⟩)
      have := hmin (Y \ D) (mem_powerset.2 (sdiff_subset.trans hYX))
      rw [← cardR_sdiff hD] at this
      linarith [cardR_mono blocked, cardR_sdiff hE]
  have hpow (j : ℕ) : cardR (clip n (Y + (j + 1) • B)) ≤ C ^ j * cardR (clip n (Y + B)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [succ_nsmul', ← add_assoc, pow_succ', mul_assoc]
      exact (htr _).trans (mul_le_mul_of_nonneg_left ih hC.le)
  have := mul_lt_mul_of_pos_left (by linarith [hmin X (mem_powerset_self _)] :
    cardR (clip n (Y + B)) < C * cardR Y) (pow_pos hC k)
  have h2 := htop Y hYX
  rw [pow_succ'] at h2
  linarith [hpow k]

private noncomputable def basisPart (B : Set ℕ) (n : ℕ) : Finset ℕ :=
  (range (n + 1)).filter (· ∈ B)

private lemma mem_bounded_nsmul {B : Set ℕ} {n k x : ℕ}
    (hx : x ∈ k • B) (hxn : x ≤ n) : x ∈ k • basisPart B n := by
  induction k generalizing x with
  | zero => simpa using hx
  | succ k ih =>
    rw [succ_nsmul] at hx ⊢
    obtain ⟨d, hd, b, hb, rfl⟩ := Set.mem_add.1 hx
    exact add_mem_add (ih hd (by omega)) (mem_filter.2 ⟨mem_range.2 (by omega), hb⟩)

private noncomputable abbrev intervalPart (A : Set ℕ) (a b : ℕ) : Finset ℕ :=
  (Ioc a b).filter (· ∈ A)

private lemma mem_intervalPart {A : Set ℕ} {a b x : ℕ} :
    x ∈ intervalPart A a b ↔ a < x ∧ x ≤ b ∧ x ∈ A := by
  simp [intervalPart, and_assoc]

end OMA.SchnirelmannExpansion

open OMA.SchnirelmannExpansion in
theorem OMA.solution : type_of% @Erdos35.erdos_35.variants.plunnecke := by
  intro B k _ hB A hA
  obtain _ | k := k
  · simpa using hB 1
  have key (n : ℕ) : schnirelmannDensity A ^ (1 - ((k + 1 : ℕ) : ℝ)⁻¹) * n ≤
      cardR (intervalPart (A + B) 0 n) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    let r (d : ℕ) := cardR (intervalPart A d n) / ((n : ℝ) - d)
    obtain ⟨d, hd, hmax⟩ := exists_max_image (range n) r ⟨0, mem_range.2 hn⟩
    have hlen {d : ℕ} (h : d < n) : 0 < (n : ℝ) - d := sub_pos.2 (Nat.cast_lt.2 h)
    have hd := mem_range.1 hd
    have hq : schnirelmannDensity A ≤ r d := (hmax 0 (mem_range.2 hn)).trans'
      ((le_div_iff₀ (hlen hn)).2 (by
        simpa [intervalPart] using schnirelmannDensity_mul_le_card_filter (A := A) (n := n)))
    have hp := hA.trans_le hq
    have hstep := truncated_plunnecke (Real.rpow_pos_of_pos (inv_pos.2 hp) _)
      (X := intervalPart A d n) (n := n) (B := basisPart B n) fun Z hZ => by
      obtain rfl | hne := Z.eq_empty_or_nonempty
      · simp [cardR, clip]
      let m := Z.min' hne
      have hm := mem_intervalPart.1 (hZ (min'_mem Z hne))
      have hsub : Z ⊆ intervalPart A (m - 1) n := fun z hz => by
        have := min'_le Z z hz
        obtain ⟨_, hzb, hzA⟩ := mem_intervalPart.1 (hZ hz)
        exact mem_intervalPart.2 ⟨by omega, hzb, hzA⟩
      have hcover : Ioc (m - 1) n ⊆ clip n (Z + (k + 1) • basisPart B n) := fun y hy => by
        obtain ⟨hdy, hyb⟩ := Finset.mem_Ioc.1 hy
        exact mem_clip_add.2
          ⟨hyb, m, min'_mem Z hne, y - m, mem_bounded_nsmul (hB _) (by omega), by omega⟩
      rw [Real.rpow_inv_natCast_pow (inv_pos.2 hp).le k.add_one_ne_zero, inv_mul_le_iff₀ hp]
      refine ((cardR_mono hsub).trans ((div_le_iff₀ (hlen (by omega))).1
        (hmax _ (mem_range.2 (by omega))))).trans (mul_le_mul_of_nonneg_left ?_ hp.le)
      simpa only [cardR, Nat.card_Ioc, Nat.cast_sub (by omega : m - 1 ≤ n)] using
        cardR_mono hcover
    have hsub : clip n (intervalPart A d n + basisPart B n) ⊆ intervalPart (A + B) d n := by
      intro y hy
      obtain ⟨hyb, x, hx, z, hz, rfl⟩ := mem_clip_add.1 hy
      obtain ⟨hax, _, hxA⟩ := mem_intervalPart.1 hx
      exact mem_intervalPart.2 ⟨by omega, hyb, Set.add_mem_add hxA (mem_filter.1 hz).2⟩
    have := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hA.le hq (sub_nonneg.2 (Nat.cast_inv_le_one (k + 1)))) (hlen hd).le
    rw [Real.rpow_sub hp, Real.rpow_one, div_eq_inv_mul] at this
    rw [← div_mul_cancel₀ (cardR (intervalPart A d n)) (hlen hd).ne', Real.inv_rpow hp.le] at hstep
    rw [cardR, intervalPart, ← Ioc_union_Ioc_eq_Ioc d.zero_le hd.le, filter_union,
      card_union_of_disjoint (disjoint_filter_filter (Ioc_disjoint_Ioc_of_le le_rfl)), Nat.cast_add (#_)]
    linarith [ih d hd, cardR_mono hsub]
  exact le_schnirelmannDensity_iff.2 fun n hn => (le_div_iff₀ (by simpa)).2 (key n)
