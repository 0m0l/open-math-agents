import FormalConjectures.ErdosProblems.«70»

/-!
Credit: @MBimrose. Reuses `red_of_all_red` and `le_three` from
`proofs/Erdos70.erdos_70.R1.H1.lean` (lefttosolve main) and the `OMA.Erdos70Rows` Ramsey
machinery from `proofs/Erdos70.erdos_70.variants.omega_times_two_four.lean` (lefttosolve main).

Erdős Problem 70, third reduction.  The region `β ≤ ω` (all blue sizes) is proved OUTRIGHT in
this file, so the hypotheses are confined to the genuinely infinite red order types:

* `H1`: `ω < β < ω·2`, countable, every blue size `n ≥ 4`  (known in print: Jones, PAMS 146
  (2018) covers every finite `n` for all `β ≤ ω·2 + 1`; this hypothesis keeps the `ω+n`/`ω·2`
  neighbourhood explicit).
* `H2`: `β = ω·2`, every blue size `n ≥ 2`  (also covered by Jones, PAMS 146 (2018), for every
  finite `n`; kept as a hypothesis so the reduction below is self-contained).
* `H3`: countable `ω·2 < β`, every blue size `n ≥ 4`  (contains the open frontier `β > ω·2 + 1`;
  `β = ω·2 + 1` is covered by Jones 2018, and `β = ω·2 + 2` at `n = 4` is Jones's Problem 1).
-/

open Set Ordinal Cardinal Filter
open scoped Cardinal Topology

namespace OMA.R_Erdos70_erdos_70_R3

/-- `ω < β < ω·2`, countable `β`, every blue size `n ≥ 4`. -/
def H1 : Prop :=
  ∀ᵉ (β : Ordinal.{0}) (_ : β.card ≤ ℵ₀) (_ : ω < β) (_ : β < ω * 2) (n : ℕ) (_ : 4 ≤ n),
    Erdos70.RealCardinalRamsey3 β n

/-- `β = ω·2`, every blue size `n ≥ 2`. -/
def H2 : Prop :=
  ∀ᵉ (n : ℕ) (_ : 2 ≤ n), Erdos70.RealCardinalRamsey3 (ω * 2) n

/-- Countable `ω·2 < β`, every blue size `n ≥ 4` (includes the open frontier `β > ω·2 + 1`). -/
def H3 : Prop :=
  ∀ᵉ (β : Ordinal.{0}) (_ : β.card ≤ ℵ₀) (_ : ω * 2 < β) (n : ℕ) (_ : 4 ≤ n),
    Erdos70.RealCardinalRamsey3 β n

/-- An iterated ultrafilter limit of a ternary predicate can be realized on a single subsequence. -/
private theorem diagonalTriple {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    (p : ℕ → ℕ → ℕ → Prop) (h : ∀ᶠ i in U, ∀ᶠ j in U, ∀ᶠ k in U, p i j k) :
    ∃ f : ℕ ↪o ℕ, ∀ i j k, i < j → j < k → p (f i) (f j) (f k) := by
  let B i j := ∀ᶠ k in U, p i j k
  let A i := ∀ᶠ j in U, B i j
  let rel (x y : ℕ) := x < y ∧ B x y ∧ ∀ i : Fin (x + 1), B i x → p i x y
  have extend (s : Finset ℕ) (hs : ∀ x ∈ s, A x) :
      ∃ y, A y ∧ ∀ x ∈ s, rel x y := by
    have next (x : ℕ) (hx : x ∈ s) : ∀ᶠ y in U, rel x y := by
      have hlast : ∀ᶠ y in U, ∀ i : Fin (x + 1), B i x → p i x y := by
        apply eventually_all.mpr
        intro i
        by_cases hb : B i x
        · exact hb.mono fun _ hy _ => hy
        · exact Eventually.of_forall fun _ hy => (hb hy).elim
      have hlt : ∀ᶠ y in U, x < y := hU (eventually_gt_atTop x)
      have hB : ∀ᶠ y in U, B x y := hs x hx
      exact hlt.and (hB.and hlast)
    exact (h.and (s.finite_toSet.eventually_all.mpr next)).exists
  obtain ⟨f, _, hf⟩ := exists_seq_of_forall_finset_exists A rel extend
  have hmono : StrictMono f := fun i j hij => (hf i j hij).1
  exact ⟨OrderEmbedding.ofStrictMono f hmono, fun i j k hij hjk =>
    (hf j k hjk).2.2 ⟨f i, Nat.lt_succ_of_lt (hmono hij)⟩ (hf i j hij).2.1⟩

/-- Infinite Ramsey for increasing triples of natural numbers and two colours.
Credit: `OMA.Erdos70Rows` (merged `proofs/Erdos70.erdos_70.variants.omega_times_two_four.lean`). -/
theorem ramseyTriples (p : ℕ → ℕ → ℕ → Prop) :
    (∃ f : ℕ ↪o ℕ, ∀ i j k, i < j → j < k → p (f i) (f j) (f k)) ∨
    (∃ f : ℕ ↪o ℕ, ∀ i j k, i < j → j < k → ¬ p (f i) (f j) (f k)) := by
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  by_cases h : ∀ᶠ i in U, ∀ᶠ j in U, ∀ᶠ k in U, p i j k
  · exact Or.inl (diagonalTriple hU p h)
  · apply Or.inr
    apply diagonalTriple hU (fun i j k => ¬ p i j k)
    simpa only [Ultrafilter.eventually_not] using h

/-- Sorting the arguments of a symmetric triple colouring preserves its truth value.
Credit: `OMA.Erdos70Rows`. -/
theorem sortedTriplewise {α : Type*} [LinearOrder α] (p : α → α → α → Prop)
    (hs : ∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      (p x y z ↔ p y x z) ∧ (p x y z ↔ p x z y))
    (h : ∀ x y z, x < y → y < z → p x y z) : Triplewise p := by
  intro x y z hxy hyz hxz
  rcases lt_or_gt_of_ne hxy with h₁ | h₁ <;> rcases lt_or_gt_of_ne hyz with h₂ | h₂ <;>
    rcases lt_or_gt_of_ne hxz with h₃ | h₃ <;>
    grind

/-- The region `β ≤ ω` for every blue size (`R2.H1`, proved here outright). -/
theorem small_case :
    ∀ᵉ (β : Ordinal.{0}) (_ : β ≤ ω) (n : ℕ) (_ : 2 ≤ n),
      Erdos70.RealCardinalRamsey3 β n := by
  intro β hβ n hn isRed hsym
  -- an increasing ω-sequence of reals
  let a : ℕ ↪o ℝ := OrderEmbedding.ofStrictMono (fun k : ℕ => (k : ℝ))
    (fun i j h => Nat.cast_lt.mpr h)
  -- infinite Ramsey on the induced colouring of increasing triples of indices
  have hsym' : ∀ x y z : ℝ, x ≠ y → y ≠ z → x ≠ z →
      (isRed x y z ↔ isRed y x z) ∧ (isRed x y z ↔ isRed x z y) := hsym
  rcases ramseyTriples (fun i j k => isRed (a i) (a j) (a k)) with ⟨f, hf⟩ | ⟨f, hf⟩
  · -- red homogeneous set: all triples of `range (f.trans a)` are red
    have hall : Triplewise (fun i j k => isRed (a (f i)) (a (f j)) (a (f k))) :=
      sortedTriplewise _
        (fun i j k hi hj hk => hsym' _ _ _ (a.injective.ne (f.injective.ne hi))
          (a.injective.ne (f.injective.ne hj)) (a.injective.ne (f.injective.ne hk)))
        hf
    -- a red copy of `β` inside it
    have htype : Ordinal.type (· < · : β.ToType → β.ToType → Prop) ≤
        Ordinal.type (· < · : ℕ → ℕ → Prop) := by
      rwa [Ordinal.type_toType, Ordinal.type_nat_lt]
    obtain ⟨g⟩ := Ordinal.type_le_iff'.mp htype
    refine Or.inl ⟨OrderEmbedding.ofStrictMono (fun x : β.ToType => a (f (g x)))
      (fun x y hxy => by
        have hg : g x < g y := g.map_rel_iff.mpr hxy
        have hf' : f (g x) < f (g y) := f.lt_iff_lt.mpr hg
        exact a.lt_iff_lt.mpr hf'), ?_⟩
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ hij hjk hik
    have hi : i ≠ j := fun h => hij (by rw [h])
    have hj : j ≠ k := fun h => hjk (by rw [h])
    have hik' : i ≠ k := fun h => hik (by rw [h])
    exact hall (fun hg => hi (g.injective hg)) (fun hg => hj (g.injective hg))
      (fun hg => hik' (g.injective hg))
  · -- blue homogeneous set: take the first `n` points
    have hall : Triplewise (fun i j k => ¬ isRed (a (f i)) (a (f j)) (a (f k))) := by
      apply sortedTriplewise
      · intro i j k hi hj hk
        have h := hsym' _ _ _ (a.injective.ne (f.injective.ne hi))
          (a.injective.ne (f.injective.ne hj)) (a.injective.ne (f.injective.ne hk))
        exact ⟨not_congr h.1, not_congr h.2⟩
      · exact hf
    have hinj : Function.Injective (fun i : Fin n => a (f (i : ℕ))) :=
      (a.injective.comp f.injective).comp Fin.val_injective
    refine Or.inr ⟨Set.range (fun i : Fin n => a (f (i : ℕ))), ?_, ?_⟩
    · have hcard : #(Set.range (fun i : Fin n => a (f (i : ℕ)))) = (n : Cardinal) :=
        (Cardinal.mk_congr (Equiv.ofInjective _ hinj)).symm.trans (Cardinal.mk_fin n)
      exact hcard
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ hij hjk hik
      exact hall (fun h => hij (by rw [Fin.ext h])) (fun h => hjk (by rw [Fin.ext h]))
        (fun h => hik (by rw [Fin.ext h]))

/-- If every triple of distinct reals is red, any countable ordinal gives a red set. -/
theorem red_of_all_red (β : Ordinal.{0}) (hβ : β.card ≤ ℵ₀) (isRed : ℝ → ℝ → ℝ → Prop)
    (h : ∀ x y z : ℝ, x ≠ y → y ≠ z → x ≠ z → isRed x y z) :
    ∃ e : β.ToType ↪o ℝ, (Set.range e).Triplewise isRed := by
  have : Countable β.ToType := by
    rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_toType]; exact hβ
  obtain ⟨e⟩ := Order.embedding_from_countable_to_dense (α := β.ToType) (β := ℝ)
  exact ⟨e, fun x _ y _ z _ hxy hyz hxz => h x y z hxy hyz hxz⟩

/-- The trivial cases `n ≤ 3`, reused from `proofs/Erdos70.erdos_70.R1.H1.lean` (lefttosolve main). -/
theorem le_three (β : Ordinal.{0}) (n : ℕ) (hβ : β.card ≤ ℵ₀) (h2 : 2 ≤ n) (h3 : n ≤ 3) :
    Erdos70.RealCardinalRamsey3 β n := by
  intro isRed hsym
  interval_cases n
  · -- n = 2: any two reals form a blue set, vacuously
    right
    refine ⟨{0, 1}, ?_, ?_⟩
    · rw [Cardinal.mk_insert (by norm_num), Cardinal.mk_singleton]; norm_num
    · intro x hx y hy z hz hxy hyz hxz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hz
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
        simp_all
  · -- n = 3: a blue triple, or everything is red
    by_cases hall : ∀ x y z : ℝ, x ≠ y → y ≠ z → x ≠ z → isRed x y z
    · exact Or.inl (red_of_all_red β hβ isRed hall)
    · right
      push Not at hall
      obtain ⟨x, y, z, hxy, hyz, hxz, hb⟩ := hall
      have P : ∀ a b c : ℝ, a ≠ b → b ≠ c → a ≠ c → (isRed a b c ↔ isRed b a c) :=
        fun a b c hab hbc hac => (hsym a b c hab hbc hac).1
      have Q : ∀ a b c : ℝ, a ≠ b → b ≠ c → a ≠ c → (isRed a b c ↔ isRed a c b) :=
        fun a b c hab hbc hac => (hsym a b c hab hbc hac).2
      refine ⟨{x, y, z}, ?_, ?_⟩
      · rw [Cardinal.mk_insert (by simp [hxy, hxz]), Cardinal.mk_insert (by simp [hyz]),
          Cardinal.mk_singleton]
        norm_num
      · intro i hi j hj k hk hij hjk hik hr
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj hk
        apply hb
        rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
          rcases hk with rfl | rfl | rfl <;>
          first
          | exact absurd rfl hij
          | exact absurd rfl hjk
          | exact absurd rfl hik
          | exact hr
          | exact (P _ _ _ (by assumption) (by assumption) (by assumption)).1 hr
          | exact (Q _ _ _ (by assumption) (by assumption) (by assumption)).1 hr
          | exact (P _ _ _ (by assumption) (by assumption) (by assumption)).1
              ((Q _ _ _ (by assumption) (by assumption) (by assumption)).1 hr)
          | exact (Q _ _ _ (by assumption) (by assumption) (by assumption)).1
              ((P _ _ _ (by assumption) (by assumption) (by assumption)).1 hr)
          | exact (Q _ _ _ (by assumption) (by assumption) (by assumption)).1
              ((P _ _ _ (by assumption) (by assumption) (by assumption)).1
                ((Q _ _ _ (by assumption) (by assumption) (by assumption)).1 hr))

/-- Erdős 70 follows from the three infinite-`β` regions. -/
theorem main : H1 → H2 → H3 → type_of% @Erdos70.erdos_70 := by
  intro h1 h2 h3 β n hβ hn
  by_cases hle : β ≤ ω
  · exact small_case β hle n hn
  · have hω : ω < β := not_le.mp hle
    by_cases hn3 : n ≤ 3
    · exact le_three β n hβ hn hn3
    · have h4 : 4 ≤ n := by omega
      by_cases heq : β = ω * 2
      · subst heq
        exact h2 n hn
      · by_cases hlt : β < ω * 2
        · exact h1 β hβ hω hlt n h4
        · exact h3 β hβ (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)) n h4

end OMA.R_Erdos70_erdos_70_R3
