import OMAReductions.R_arxiv_2309_00190_R1

-- Credit: @dynamicwebpaige

/-!
# Proof of `OMA.R_arxiv_2309_00190_R1.H1` (Zero-TV Boundary Regime)

We prove that for every pair of admissible degree sequences `d₁, d₂ : ℕ → ℕ` eventually lying
in the boundary regime `d₁ n = 0 ∨ d₂ n = 0 ∨ d₁ n + d₂ n = n - 1 ∨ d₁ n + d₂ n = n - 2`,
the total variation distance `unionDistance n (d₁ n) (d₂ n)` is eventually identically `0`,
and therefore converges to `0`.

Proof outline:
1. **Existence of disjoint regular pairs** for all `n ≥ 1` and admissible `(d₁, d₂)` with
   `d₁ + d₂ ≤ n - 1`, `Even (n * d₁)`, and `Even (n * d₂)`:
   * For even `n = 2 * (m + 1)`, we construct the explicit circle-method `1`-factorization of
     `K_{2m+2}` on `Option (ZMod (2 * m + 1))` into `2 * m + 1` pairwise edge-disjoint perfect
     matchings and take disjoint unions of `d₁` and `d₂` matchings.
   * For odd `n = 2 * m + 1`, admissibility forces both `d₁ = 2 * a` and `d₂ = 2 * b` to be
     even with `a + b ≤ m`; we take disjoint unions of `a` and `b` circulant `2`-factors on
     `ZMod (2 * m + 1)`.
2. **`S_n`-invariance and transitivity**: whenever the set of disjoint regular pairs is nonempty
   and `Equiv.Perm (Fin n)` acts transitively on `regularGraphs n (d₁ + d₂)`, every target graph
   has the same fiber count, so `unionDistance n d₁ d₂ = 0`.
3. **Boundary cases**:
   * `d₁ = 0` and `d₂ = 0` are discharged directly by the unconditional lemmas in `R1`.
   * `d₁ + d₂ = n - 1` (`n ≥ 1`): `regularGraphs n (n - 1) = {⊤}`, trivially transitive.
   * `d₁ + d₂ = n - 2` (`n ≥ 2`): taking complements gives `1`-regular graphs, and any two
     `1`-regular graphs on equal-size finite vertex sets are isomorphic by strong induction.
-/

namespace OMA.P_arxiv_2309_00190_R1_H1

open Filter
open scoped Topology

private noncomputable def regularGraphs (n d : ℕ) : Finset (SimpleGraph (Fin n)) := by
  classical
  exact Finset.univ.filter fun G => ∀ v, (G.neighborSet v).ncard = d

private noncomputable def unionDistance (n d₁ d₂ : ℕ) : ℝ := by
  classical
  let pairs := ((regularGraphs n d₁).product (regularGraphs n d₂)).filter
    fun pair => Disjoint pair.1 pair.2
  let targets := regularGraphs n (d₁ + d₂)
  exact (1 / 2 : ℝ) * targets.sum fun G =>
    let count := (pairs.filter fun pair => pair.1 ⊔ pair.2 = G).card
    |(count : ℝ) / pairs.card - 1 / (targets.card : ℝ)|

/-! ### Basic simple-graph lemmas -/

private lemma disjoint_iff_not_adj {V : Type*} {G₁ G₂ : SimpleGraph V} :
    Disjoint G₁ G₂ ↔ ∀ u v, ¬ (G₁.Adj u v ∧ G₂.Adj u v) := by
  rw [disjoint_iff_inf_le]
  constructor
  · intro h u v huv
    have hbot : (⊥ : SimpleGraph V).Adj u v := h (show (G₁ ⊓ G₂).Adj u v from huv)
    exact (SimpleGraph.bot_adj u v).mp hbot
  · intro h u v huv
    exact absurd huv (h u v)

private lemma disjoint_neighborSet {V : Type*} {G₁ G₂ : SimpleGraph V}
    (h : Disjoint G₁ G₂) (v : V) :
    Disjoint (G₁.neighborSet v) (G₂.neighborSet v) := by
  rw [Set.disjoint_left]
  intro w hw1 hw2
  exact (disjoint_iff_not_adj.mp h) v w ⟨hw1, hw2⟩

private lemma neighborSet_sup {V : Type*} (G₁ G₂ : SimpleGraph V) (v : V) :
    (G₁ ⊔ G₂).neighborSet v = G₁.neighborSet v ∪ G₂.neighborSet v := by
  ext w
  simp

private lemma ncard_neighborSet_sup {V : Type*} [Finite V] {G₁ G₂ : SimpleGraph V}
    (h : Disjoint G₁ G₂) (v : V) :
    ((G₁ ⊔ G₂).neighborSet v).ncard =
      (G₁.neighborSet v).ncard + (G₂.neighborSet v).ncard := by
  rw [neighborSet_sup,
    Set.ncard_union_eq (disjoint_neighborSet h v) (Set.toFinite _) (Set.toFinite _)]

private lemma finset_sup_adj {ι V : Type*} [DecidableEq ι]
    (S : Finset ι) (F : ι → SimpleGraph V) (u v : V) :
    (S.sup F).Adj u v ↔ ∃ i ∈ S, (F i).Adj u v := by
  induction S using Finset.induction with
  | empty =>
    simp
  | insert a s ha ih =>
    rw [Finset.sup_insert, SimpleGraph.sup_adj, ih]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨a, Finset.mem_insert_self a s, h⟩
      · exact ⟨i, Finset.mem_insert_of_mem hi, h⟩
    · rintro ⟨i, hi, h⟩
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact Or.inl h
      · exact Or.inr ⟨i, hi', h⟩

private lemma disjoint_finset_sup {ι V : Type*} [DecidableEq ι] {F : ι → SimpleGraph V}
    (hpair : Pairwise fun i j => Disjoint (F i) (F j))
    {S₁ S₂ : Finset ι} (hS : Disjoint S₁ S₂) :
    Disjoint (S₁.sup F) (S₂.sup F) := by
  rw [disjoint_iff_not_adj]
  intro u v ⟨h1, h2⟩
  rcases (finset_sup_adj S₁ F u v).mp h1 with ⟨i, hi, hFi⟩
  rcases (finset_sup_adj S₂ F u v).mp h2 with ⟨j, hj, hFj⟩
  have hij : i ≠ j := by
    intro heq
    subst heq
    exact Finset.disjoint_left.mp hS hi hj
  exact (disjoint_iff_not_adj.mp (hpair hij)) u v ⟨hFi, hFj⟩

private lemma ncard_neighborSet_finset_sup {ι V : Type*} [DecidableEq ι] [Finite V]
    {F : ι → SimpleGraph V} {c : ℕ}
    (hreg : ∀ i v, ((F i).neighborSet v).ncard = c)
    (hpair : Pairwise fun i j => Disjoint (F i) (F j))
    (S : Finset ι) (v : V) :
    ((S.sup F).neighborSet v).ncard = S.card * c := by
  induction S using Finset.induction with
  | empty =>
    have hempty : ((⊥ : SimpleGraph V).neighborSet v) = ∅ := by
      ext w
      simp
    rw [Finset.sup_empty, hempty, Set.ncard_empty, Finset.card_empty, zero_mul]
  | insert a s ha ih =>
    have hdisj : Disjoint (F a) (s.sup F) := by
      have hsing : Disjoint ({a} : Finset ι) s := Finset.disjoint_singleton_left.mpr ha
      simpa [Finset.sup_singleton] using disjoint_finset_sup hpair hsing
    rw [Finset.sup_insert, ncard_neighborSet_sup hdisj v, hreg a v, ih,
      Finset.card_insert_of_notMem ha, Nat.succ_mul, add_comm]

private lemma ncard_neighborSet_comap {V W : Type*} (e : V ≃ W) (G : SimpleGraph W) (v : V) :
    ((G.comap e).neighborSet v).ncard = (G.neighborSet (e v)).ncard := by
  have hset : (G.comap e).neighborSet v = e.symm '' (G.neighborSet (e v)) := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, SimpleGraph.comap_adj, Set.mem_image]
    constructor
    · intro h
      exact ⟨e w, h, e.symm_apply_apply w⟩
    · rintro ⟨u, hu, rfl⟩
      simpa only [Equiv.apply_symm_apply] using hu
  rw [hset, Set.ncard_image_of_injective _ e.symm.injective]

private lemma disjoint_comap {V W : Type*} (e : V ≃ W) {G₁ G₂ : SimpleGraph W}
    (h : Disjoint G₁ G₂) :
    Disjoint (G₁.comap e) (G₂.comap e) := by
  rw [disjoint_iff_not_adj] at h ⊢
  intro u v huv
  exact h (e u) (e v) huv

private lemma sup_comap {V W : Type*} (e : V ≃ W) (G₁ G₂ : SimpleGraph W) :
    (G₁ ⊔ G₂).comap e = G₁.comap e ⊔ G₂.comap e := by
  ext u v
  simp

private lemma comap_symm_comap {V W : Type*} (e : V ≃ W) (G : SimpleGraph W) :
    (G.comap e).comap e.symm = G := by
  ext u v
  simp

private lemma comap_comap_symm {V W : Type*} (e : V ≃ W) (G : SimpleGraph V) :
    (G.comap e.symm).comap e = G := by
  ext u v
  simp

private lemma exists_disjoint_finsets_fin {k a b : ℕ} (hab : a + b ≤ k) :
    ∃ S₁ S₂ : Finset (Fin k), Disjoint S₁ S₂ ∧ S₁.card = a ∧ S₂.card = b := by
  let f₁ : Fin a → Fin k := fun j => ⟨j.val, by omega⟩
  let f₂ : Fin b → Fin k := fun j => ⟨a + j.val, by omega⟩
  have hf₁ : Function.Injective f₁ := fun x y h => by
    have hv : (f₁ x).val = (f₁ y).val := congrArg Fin.val h
    exact Fin.ext hv
  have hf₂ : Function.Injective f₂ := fun x y h => by
    have hv : a + x.val = a + y.val := congrArg Fin.val h
    exact Fin.ext (by omega)
  refine ⟨Finset.univ.image f₁, Finset.univ.image f₂, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨j, _, hj⟩
    have hv : a + j.val = i.val := congrArg Fin.val hj
    omega
  · rw [Finset.card_image_of_injective _ hf₁, Finset.card_fin]
  · rw [Finset.card_image_of_injective _ hf₂, Finset.card_fin]

/-! ### Step 1: Existence of edge-disjoint regular pairs -/

private lemma two_mul_cancel_zmod_odd (m : ℕ) {x y : ZMod (2 * m + 1)}
    (h : (2 : ZMod (2 * m + 1)) * x = 2 * y) : x = y := by
  have hinv : ((m + 1 : ℕ) : ZMod (2 * m + 1)) * 2 = 1 := by
    have hnat : (m + 1) * 2 = (2 * m + 1) + 1 := by omega
    calc
      ((m + 1 : ℕ) : ZMod (2 * m + 1)) * 2
          = (((m + 1) * 2 : ℕ) : ZMod (2 * m + 1)) := by push_cast; ring
      _ = (((2 * m + 1) + 1 : ℕ) : ZMod (2 * m + 1)) := by rw [hnat]
      _ = ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) + 1 := by push_cast; ring
      _ = 0 + 1 := by rw [ZMod.natCast_self]
      _ = 1 := zero_add 1
  calc
    x = 1 * x := (one_mul x).symm
    _ = (((m + 1 : ℕ) : ZMod (2 * m + 1)) * 2) * x := by rw [hinv]
    _ = ((m + 1 : ℕ) : ZMod (2 * m + 1)) * (2 * x) := mul_assoc _ _ _
    _ = ((m + 1 : ℕ) : ZMod (2 * m + 1)) * (2 * y) := by rw [h]
    _ = (((m + 1 : ℕ) : ZMod (2 * m + 1)) * 2) * y := (mul_assoc _ _ _).symm
    _ = 1 * y := by rw [hinv]
    _ = y := one_mul y

private def circleMatch (m : ℕ) (c : ZMod (2 * m + 1)) :
    Option (ZMod (2 * m + 1)) → Option (ZMod (2 * m + 1))
  | none => some c
  | some x => if x = c then none else some (2 * c - x)

private lemma circleMatch_involutive (m : ℕ) (c : ZMod (2 * m + 1))
    (v : Option (ZMod (2 * m + 1))) :
    circleMatch m c (circleMatch m c v) = v := by
  cases v with
  | none => simp [circleMatch]
  | some x =>
    by_cases hx : x = c
    · simp [circleMatch, hx]
    · have hne : 2 * c - x ≠ c := by
        intro h
        have hsub : c - x = 0 := by
          calc
            c - x = (2 * c - x) - c := by ring
            _ = c - c := by rw [h]
            _ = 0 := sub_self c
        exact hx (sub_eq_zero.mp hsub).symm
      simp only [circleMatch, if_neg hx, if_neg hne, Option.some.injEq]
      ring

private lemma circleMatch_ne (m : ℕ) (c : ZMod (2 * m + 1))
    (v : Option (ZMod (2 * m + 1))) :
    circleMatch m c v ≠ v := by
  cases v with
  | none => simp [circleMatch]
  | some x =>
    by_cases hx : x = c
    · simp [circleMatch, hx]
    · simp only [circleMatch, if_neg hx, ne_eq, Option.some.injEq]
      intro h
      apply hx
      refine (two_mul_cancel_zmod_odd m ?_).symm
      calc
        (2 : ZMod (2 * m + 1)) * c = (2 * c - x) + x := by ring
        _ = x + x := by rw [h]
        _ = 2 * x := by ring

private lemma circleMatch_inj_param (m : ℕ) {c₁ c₂ : ZMod (2 * m + 1)}
    (v : Option (ZMod (2 * m + 1)))
    (h : circleMatch m c₁ v = circleMatch m c₂ v) :
    c₁ = c₂ := by
  cases v with
  | none =>
    simpa [circleMatch] using h
  | some x =>
    by_cases h1 : x = c₁ <;> by_cases h2 : x = c₂
    · exact h1.symm.trans h2
    · simp only [circleMatch, if_pos h1, if_neg h2] at h
      cases h
    · simp only [circleMatch, if_neg h1, if_pos h2] at h
      cases h
    · simp only [circleMatch, if_neg h1, if_neg h2, Option.some.injEq] at h
      refine two_mul_cancel_zmod_odd m ?_
      calc
        (2 : ZMod (2 * m + 1)) * c₁ = (2 * c₁ - x) + x := by ring
        _ = (2 * c₂ - x) + x := by rw [h]
        _ = 2 * c₂ := by ring

private def circleFactor (m : ℕ) (c : ZMod (2 * m + 1)) :
    SimpleGraph (Option (ZMod (2 * m + 1))) where
  Adj u v := v = circleMatch m c u
  symm := ⟨fun u v huv => by
    rw [huv, circleMatch_involutive]⟩
  loopless := ⟨fun u hu => circleMatch_ne m c u hu.symm⟩

private lemma circleFactor_regular (m : ℕ) (c : ZMod (2 * m + 1))
    (v : Option (ZMod (2 * m + 1))) :
    ((circleFactor m c).neighborSet v).ncard = 1 := by
  have hset : (circleFactor m c).neighborSet v = {circleMatch m c v} := by
    ext w
    simp [circleFactor]
  rw [hset, Set.ncard_singleton]

private lemma circleFactor_disjoint (m : ℕ) {c₁ c₂ : ZMod (2 * m + 1)} (hc : c₁ ≠ c₂) :
    Disjoint (circleFactor m c₁) (circleFactor m c₂) := by
  rw [disjoint_iff_not_adj]
  intro u v ⟨h1, h2⟩
  exact hc (circleMatch_inj_param m u (Eq.trans (Eq.symm h1) h2))

private def circulantTwoFactor (m : ℕ) (r : Fin m) :
    SimpleGraph (ZMod (2 * m + 1)) where
  Adj x y :=
    y = x + ((r.val + 1 : ℕ) : ZMod (2 * m + 1)) ∨
    y = x - ((r.val + 1 : ℕ) : ZMod (2 * m + 1))
  symm := ⟨fun x y h => by
    rcases h with rfl | rfl
    · right; ring
    · left; ring⟩
  loopless := ⟨fun x h => by
    have hlt : r.val + 1 < 2 * m + 1 := by omega
    have hzero : ((r.val + 1 : ℕ) : ZMod (2 * m + 1)) = 0 := by
      rcases h with h | h
      · calc
          ((r.val + 1 : ℕ) : ZMod (2 * m + 1))
              = (x + ((r.val + 1 : ℕ) : ZMod (2 * m + 1))) - x := by ring
          _ = x - x := by rw [← h]
          _ = 0 := sub_self x
      · calc
          ((r.val + 1 : ℕ) : ZMod (2 * m + 1))
              = x - (x - ((r.val + 1 : ℕ) : ZMod (2 * m + 1))) := by ring
          _ = x - x := by rw [← h]
          _ = 0 := sub_self x
    have hval := congrArg ZMod.val hzero
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hval
    omega⟩

private lemma circulantTwoFactor_regular (m : ℕ) (r : Fin m) (x : ZMod (2 * m + 1)) :
    ((circulantTwoFactor m r).neighborSet x).ncard = 2 := by
  let s : ZMod (2 * m + 1) := ((r.val + 1 : ℕ) : ZMod (2 * m + 1))
  have hset : (circulantTwoFactor m r).neighborSet x = {x + s, x - s} := by
    ext y
    simp [circulantTwoFactor, s]
  have hne : x + s ≠ x - s := by
    intro h
    have hlt : 2 * (r.val + 1) < 2 * m + 1 := by omega
    have hzero : ((2 * (r.val + 1) : ℕ) : ZMod (2 * m + 1)) = 0 := by
      calc
        ((2 * (r.val + 1) : ℕ) : ZMod (2 * m + 1)) = (x + s) - (x - s) := by
          dsimp [s]; push_cast; ring
        _ = (x - s) - (x - s) := by rw [h]
        _ = 0 := sub_self _
    have hval := congrArg ZMod.val hzero
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hval
    omega
  rw [hset, Set.ncard_pair hne]

private lemma circulantTwoFactor_disjoint (m : ℕ) {r₁ r₂ : Fin m} (hr : r₁ ≠ r₂) :
    Disjoint (circulantTwoFactor m r₁) (circulantTwoFactor m r₂) := by
  rw [disjoint_iff_not_adj]
  intro x y ⟨h1, h2⟩
  let s₁ : ZMod (2 * m + 1) := ((r₁.val + 1 : ℕ) : ZMod (2 * m + 1))
  let s₂ : ZMod (2 * m + 1) := ((r₂.val + 1 : ℕ) : ZMod (2 * m + 1))
  have hlt1 : r₁.val + 1 < 2 * m + 1 := by omega
  have hlt2 : r₂.val + 1 < 2 * m + 1 := by omega
  have hltsum : (r₁.val + 1) + (r₂.val + 1) < 2 * m + 1 := by omega
  have hneq : s₁ ≠ s₂ := by
    intro heq
    have hval := congrArg ZMod.val heq
    dsimp [s₁, s₂] at hval
    rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
    exact hr (Fin.ext (by omega))
  have hnsum : s₁ + s₂ ≠ 0 := by
    intro heq
    have hzero : (((r₁.val + 1) + (r₂.val + 1) : ℕ) : ZMod (2 * m + 1)) = 0 := by
      simpa [s₁, s₂, Nat.cast_add] using heq
    have hval := congrArg ZMod.val hzero
    rw [ZMod.val_natCast_of_lt hltsum, ZMod.val_zero] at hval
    omega
  rcases h1 with rfl | rfl <;> rcases h2 with h | h
  · apply hneq
    calc
      s₁ = (x + s₁) - x := by ring
      _ = (x + s₂) - x := by rw [h]
      _ = s₂ := by ring
  · apply hnsum
    calc
      s₁ + s₂ = (x + s₁) - (x - s₂) := by ring
      _ = (x - s₂) - (x - s₂) := by rw [h]
      _ = 0 := sub_self _
  · apply hnsum
    calc
      s₁ + s₂ = (x + s₂) - (x - s₁) := by ring
      _ = (x - s₁) - (x - s₁) := by rw [← h]
      _ = 0 := sub_self _
  · apply hneq
    calc
      s₁ = x - (x - s₁) := by ring
      _ = x - (x - s₂) := by rw [h]
      _ = s₂ := by ring

/-- Every admissible triple `(n, d₁, d₂)` with `n ≥ 1`, `d₁ + d₂ ≤ n - 1`, `Even (n * d₁)`, and
`Even (n * d₂)` admits an edge-disjoint pair of `d₁`-regular and `d₂`-regular graphs on `Fin n`. -/
private lemma exists_disjoint_regular_pair (n d₁ d₂ : ℕ) (hn : 1 ≤ n)
    (hle : d₁ + d₂ ≤ n - 1) (he₁ : Even (n * d₁)) (he₂ : Even (n * d₂)) :
    ∃ G₁ ∈ regularGraphs n d₁, ∃ G₂ ∈ regularGraphs n d₂, Disjoint G₁ G₂ := by
  classical
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨m, rfl⟩
  · rcases k with _ | m
    · omega
    have hcard :
        Fintype.card (Fin (m + 1 + (m + 1))) = Fintype.card (Option (ZMod (2 * m + 1))) := by
      simp only [Fintype.card_fin, Fintype.card_option, ZMod.card]
      omega
    let e : Fin (m + 1 + (m + 1)) ≃ Option (ZMod (2 * m + 1)) := Fintype.equivOfCardEq hcard
    let F : Fin (2 * m + 1) → SimpleGraph (Fin (m + 1 + (m + 1))) :=
      fun i => (circleFactor m (i.val : ZMod (2 * m + 1))).comap e
    have hF_reg : ∀ i v, ((F i).neighborSet v).ncard = 1 := fun i v => by
      rw [ncard_neighborSet_comap, circleFactor_regular]
    have hF_disj : Pairwise fun i j => Disjoint (F i) (F j) := by
      intro i j hij
      apply disjoint_comap e
      apply circleFactor_disjoint m
      intro heq
      have hval := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] at hval
      exact hij (Fin.ext hval)
    obtain ⟨S₁, S₂, hSdisj, hS₁, hS₂⟩ :=
      exists_disjoint_finsets_fin (k := 2 * m + 1) (a := d₁) (b := d₂) (by omega)
    refine ⟨S₁.sup F, ?_, S₂.sup F, ?_, disjoint_finset_sup hF_disj hSdisj⟩
    · simp only [regularGraphs, Finset.mem_filter, Finset.mem_univ, true_and]
      intro v
      rw [ncard_neighborSet_finset_sup hF_reg hF_disj S₁ v, hS₁, mul_one]
    · simp only [regularGraphs, Finset.mem_filter, Finset.mem_univ, true_and]
      intro v
      rw [ncard_neighborSet_finset_sup hF_reg hF_disj S₂ v, hS₂, mul_one]
  · have hnot : ¬ Even (2 * m + 1) := by
      rw [Nat.even_iff]
      omega
    have hd₁_even : Even d₁ := (Nat.even_mul.mp he₁).resolve_left hnot
    have hd₂_even : Even d₂ := (Nat.even_mul.mp he₂).resolve_left hnot
    rcases hd₁_even with ⟨a, rfl⟩
    rcases hd₂_even with ⟨b, rfl⟩
    have hcard : Fintype.card (Fin (2 * m + 1)) = Fintype.card (ZMod (2 * m + 1)) := by
      simp only [Fintype.card_fin, ZMod.card]
    let e : Fin (2 * m + 1) ≃ ZMod (2 * m + 1) := Fintype.equivOfCardEq hcard
    let F : Fin m → SimpleGraph (Fin (2 * m + 1)) := fun r => (circulantTwoFactor m r).comap e
    have hF_reg : ∀ r v, ((F r).neighborSet v).ncard = 2 := fun r v => by
      rw [ncard_neighborSet_comap, circulantTwoFactor_regular]
    have hF_disj : Pairwise fun r₁ r₂ => Disjoint (F r₁) (F r₂) := fun _ _ hne =>
      disjoint_comap e (circulantTwoFactor_disjoint m hne)
    obtain ⟨S₁, S₂, hSdisj, hS₁, hS₂⟩ :=
      exists_disjoint_finsets_fin (k := m) (a := a) (b := b) (by omega)
    refine ⟨S₁.sup F, ?_, S₂.sup F, ?_, disjoint_finset_sup hF_disj hSdisj⟩
    · simp only [regularGraphs, Finset.mem_filter, Finset.mem_univ, true_and]
      intro v
      rw [ncard_neighborSet_finset_sup hF_reg hF_disj S₁ v, hS₁]
      omega
    · simp only [regularGraphs, Finset.mem_filter, Finset.mem_univ, true_and]
      intro v
      rw [ncard_neighborSet_finset_sup hF_reg hF_disj S₂ v, hS₂]
      omega

/-! ### Step 2: `S_n`-invariance and transitivity lemma -/

private lemma mem_regularGraphs_comap {n d : ℕ} (σ : Equiv.Perm (Fin n))
    {G : SimpleGraph (Fin n)} (hG : G ∈ regularGraphs n d) :
    G.comap σ.symm ∈ regularGraphs n d := by
  classical
  simp only [regularGraphs, Finset.mem_filter, Finset.mem_univ, true_and] at hG ⊢
  intro v
  rw [ncard_neighborSet_comap]
  exact hG (σ.symm v)

/-- If the set of edge-disjoint `(d₁, d₂)`-regular pairs is nonempty and the symmetric group
acts transitively on `regularGraphs n (d₁ + d₂)`, then `unionDistance n d₁ d₂ = 0`. -/
private lemma unionDistance_eq_zero_of_transitive (n d₁ d₂ : ℕ)
    (hne : ∃ G₁ ∈ regularGraphs n d₁, ∃ G₂ ∈ regularGraphs n d₂, Disjoint G₁ G₂)
    (htrans : ∀ G ∈ regularGraphs n (d₁ + d₂), ∀ H ∈ regularGraphs n (d₁ + d₂),
      ∃ σ : Equiv.Perm (Fin n), G.comap σ.symm = H) :
    unionDistance n d₁ d₂ = 0 := by
  classical
  unfold unionDistance
  dsimp only
  set pairs := ((regularGraphs n d₁).product (regularGraphs n d₂)).filter
    fun pair => Disjoint pair.1 pair.2
  set targets := regularGraphs n (d₁ + d₂)
  have hmaps : ∀ pair ∈ pairs, pair.1 ⊔ pair.2 ∈ targets := by
    intro pair hpair
    simp only [pairs, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at hpair
    rcases hpair with ⟨⟨h1, h2⟩, hdisj⟩
    simp only [regularGraphs, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    simp only [targets, regularGraphs, Finset.mem_filter, Finset.mem_univ, true_and]
    intro v
    rw [ncard_neighborSet_sup hdisj v, h1 v, h2 v]
  have hfiber_eq : ∀ G ∈ targets, ∀ H ∈ targets,
      (pairs.filter fun pair => pair.1 ⊔ pair.2 = G).card =
        (pairs.filter fun pair => pair.1 ⊔ pair.2 = H).card := by
    intro G hG H hH
    obtain ⟨σ, hσ⟩ := htrans G hG H hH
    refine Finset.card_bij
      (fun p _ => (p.1.comap σ.symm, p.2.comap σ.symm)) ?_ ?_ ?_
    · intro p hp
      simp only [pairs, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at hp ⊢
      rcases hp with ⟨⟨⟨h1, h2⟩, hdisj⟩, hsup⟩
      refine ⟨⟨⟨mem_regularGraphs_comap σ h1, mem_regularGraphs_comap σ h2⟩,
        disjoint_comap σ.symm hdisj⟩, ?_⟩
      rw [← sup_comap, hsup, hσ]
    · intro p _ q _ hpq
      have h1 : p.1.comap σ.symm = q.1.comap σ.symm := (Prod.mk.inj hpq).1
      have h2 : p.2.comap σ.symm = q.2.comap σ.symm := (Prod.mk.inj hpq).2
      refine Prod.ext ?_ ?_
      · rw [← comap_comap_symm σ p.1, h1, comap_comap_symm]
      · rw [← comap_comap_symm σ p.2, h2, comap_comap_symm]
    · intro q hq
      simp only [pairs, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at hq
      rcases hq with ⟨⟨⟨h1, h2⟩, hdisj⟩, hsup⟩
      refine ⟨(q.1.comap σ, q.2.comap σ), ?_, ?_⟩
      · simp only [pairs, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product]
        refine ⟨⟨⟨?_, ?_⟩, disjoint_comap σ hdisj⟩, ?_⟩
        · simpa only [Equiv.symm_symm] using mem_regularGraphs_comap σ.symm h1
        · simpa only [Equiv.symm_symm] using mem_regularGraphs_comap σ.symm h2
        · rw [← sup_comap, hsup, ← hσ, comap_comap_symm]
      · exact Prod.ext (comap_symm_comap σ q.1) (comap_symm_comap σ q.2)
  obtain ⟨G₁, hG₁, G₂, hG₂, hdisj⟩ := hne
  have hp₀ : (G₁, G₂) ∈ pairs := by
    simp only [pairs, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product]
    exact ⟨⟨hG₁, hG₂⟩, hdisj⟩
  have hpairs_pos : 0 < pairs.card := Finset.card_pos.mpr ⟨(G₁, G₂), hp₀⟩
  let G₀ : SimpleGraph (Fin n) := G₁ ⊔ G₂
  have hG₀ : G₀ ∈ targets := hmaps (G₁, G₂) hp₀
  set c := (pairs.filter fun pair => pair.1 ⊔ pair.2 = G₀).card
  have hpairs_card : pairs.card = targets.card * c := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun pair : SimpleGraph (Fin n) × SimpleGraph (Fin n) => pair.1 ⊔ pair.2)
      (s := pairs) (t := targets) (fun pair hpair => hmaps pair hpair)]
    calc
      ∑ G ∈ targets, (pairs.filter fun pair => pair.1 ⊔ pair.2 = G).card
          = ∑ _G ∈ targets, c := Finset.sum_congr rfl fun G hG => hfiber_eq G hG G₀ hG₀
      _ = targets.card * c := by rw [Finset.sum_const, smul_eq_mul]
  have hc_ne : (c : ℝ) ≠ 0 := by
    have hne0 : c ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hpairs_card
      omega
    exact_mod_cast hne0
  have hsum_zero :
      targets.sum (fun G =>
        let count := (pairs.filter fun pair => pair.1 ⊔ pair.2 = G).card
        |(count : ℝ) / (pairs.card : ℝ) - 1 / (targets.card : ℝ)|) = 0 := by
    refine Finset.sum_eq_zero fun G hG => ?_
    dsimp only
    rw [hfiber_eq G hG G₀ hG₀, hpairs_card, Nat.cast_mul]
    have hdiv : (c : ℝ) / ((targets.card : ℝ) * (c : ℝ)) = 1 / (targets.card : ℝ) := by
      rw [mul_comm, ← div_div, div_self hc_ne]
    rw [hdiv, sub_self, abs_zero]
  rw [hsum_zero, mul_zero]

/-! ### Step 3: Transitivity on the extreme cases `n - 1` and `n - 2` -/

private lemma ncard_compl_singleton_fin {n : ℕ} (v : Fin n) :
    (({v}ᶜ : Set (Fin n)).ncard) = n - 1 := by
  rw [Set.compl_eq_univ_sdiff, Set.ncard_sdiff_singleton_of_mem (Set.mem_univ v),
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma neighborSet_subset_compl_singleton {V : Type*} (G : SimpleGraph V) (v : V) :
    G.neighborSet v ⊆ ({v}ᶜ : Set V) := by
  intro w hw
  exact (G.ne_of_adj hw).symm

private lemma eq_top_of_mem_regularGraphs_sub_one {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G ∈ regularGraphs n (n - 1)) : G = ⊤ := by
  classical
  simp only [regularGraphs, Finset.mem_filter, Finset.mem_univ, true_and] at hG
  ext u v
  simp only [SimpleGraph.top_adj]
  constructor
  · exact G.ne_of_adj
  · intro huv
    have hsub : G.neighborSet u ⊆ ({u}ᶜ : Set (Fin n)) := neighborSet_subset_compl_singleton G u
    have hcard_le : ({u}ᶜ : Set (Fin n)).ncard ≤ (G.neighborSet u).ncard := by
      rw [ncard_compl_singleton_fin u, hG u]
    have heq : G.neighborSet u = ({u}ᶜ : Set (Fin n)) :=
      Set.eq_of_subset_of_ncard_le hsub hcard_le (Set.toFinite _)
    have hmem : v ∈ ({u}ᶜ : Set (Fin n)) := huv.symm
    rw [← heq] at hmem
    exact hmem

private lemma compl_one_regular_of_mem_sub_two {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    (hG : G ∈ regularGraphs n (n - 2)) :
    ∀ v : Fin n, (Gᶜ.neighborSet v).ncard = 1 := by
  classical
  simp only [regularGraphs, Finset.mem_filter, Finset.mem_univ, true_and] at hG
  intro v
  have hset : Gᶜ.neighborSet v = ({v}ᶜ : Set (Fin n)) \ G.neighborSet v := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, SimpleGraph.compl_adj, Set.mem_sdiff,
      Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨fun h => h1 h.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨fun h => h1 h.symm, h2⟩⟩
  rw [hset, Set.ncard_sdiff (neighborSet_subset_compl_singleton G v) (Set.toFinite _),
    ncard_compl_singleton_fin v, hG v]
  omega

/-- Any two `1`-regular simple graphs on finite vertex sets of equal cardinality are isomorphic. -/
private lemma exists_iso_of_one_regular :
    ∀ (k : ℕ) (V W : Type) [Fintype V] [Fintype W]
      (G : SimpleGraph V) (H : SimpleGraph W),
      Fintype.card V = k → Fintype.card W = k →
      (∀ v : V, (G.neighborSet v).ncard = 1) →
      (∀ w : W, (H.neighborSet w).ncard = 1) →
      ∃ e : V ≃ W, ∀ u v : V, G.Adj u v ↔ H.Adj (e u) (e v) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro V W _ _ G H hV hW hG hH
    classical
    by_cases hk : k = 0
    · subst hk
      have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
      have : IsEmpty W := Fintype.card_eq_zero_iff.mp hW
      exact ⟨Equiv.equivOfIsEmpty V W, fun u => isEmptyElim u⟩
    · obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨w₀⟩ : Nonempty W := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨v₁, hv₁_eq⟩ := Set.ncard_eq_one.mp (hG v₀)
      obtain ⟨w₁, hw₁_eq⟩ := Set.ncard_eq_one.mp (hH w₀)
      have hv₀_adj : ∀ u : V, G.Adj v₀ u ↔ u = v₁ := fun u => by
        rw [← SimpleGraph.mem_neighborSet, hv₁_eq, Set.mem_singleton_iff]
      have hw₀_adj : ∀ u : W, H.Adj w₀ u ↔ u = w₁ := fun u => by
        rw [← SimpleGraph.mem_neighborSet, hw₁_eq, Set.mem_singleton_iff]
      have hv₀v₁ : G.Adj v₀ v₁ := (hv₀_adj v₁).mpr rfl
      have hw₀w₁ : H.Adj w₀ w₁ := (hw₀_adj w₁).mpr rfl
      have hv_ne : v₀ ≠ v₁ := G.ne_of_adj hv₀v₁
      have hw_ne : w₀ ≠ w₁ := H.ne_of_adj hw₀w₁
      have hv₁_adj : ∀ u : V, G.Adj v₁ u ↔ u = v₀ := by
        obtain ⟨u₀, hu₀⟩ := Set.ncard_eq_one.mp (hG v₁)
        have hv₀_mem : v₀ ∈ ({u₀} : Set V) := by
          rw [← hu₀]
          exact hv₀v₁.symm
        have hu₀_eq : u₀ = v₀ := (Set.mem_singleton_iff.mp hv₀_mem).symm
        subst hu₀_eq
        intro u
        rw [← SimpleGraph.mem_neighborSet, hu₀, Set.mem_singleton_iff]
      have hw₁_adj : ∀ u : W, H.Adj w₁ u ↔ u = w₀ := by
        obtain ⟨u₀, hu₀⟩ := Set.ncard_eq_one.mp (hH w₁)
        have hw₀_mem : w₀ ∈ ({u₀} : Set W) := by
          rw [← hu₀]
          exact hw₀w₁.symm
        have hu₀_eq : u₀ = w₀ := (Set.mem_singleton_iff.mp hw₀_mem).symm
        subst hu₀_eq
        intro u
        rw [← SimpleGraph.mem_neighborSet, hu₀, Set.mem_singleton_iff]
      let V' := {v : V // v ≠ v₀ ∧ v ≠ v₁}
      let W' := {w : W // w ≠ w₀ ∧ w ≠ w₁}
      have hcard_V' : Fintype.card V' = k - 2 := by
        rw [Fintype.card_subtype]
        have hfilt : (Finset.univ.filter fun v : V => v ≠ v₀ ∧ v ≠ v₁) =
            Finset.univ \ ({v₀, v₁} : Finset V) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
            Finset.mem_insert, Finset.mem_singleton, not_or]
        rw [hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hV,
          Finset.card_pair hv_ne]
      have hcard_W' : Fintype.card W' = k - 2 := by
        rw [Fintype.card_subtype]
        have hfilt : (Finset.univ.filter fun w : W => w ≠ w₀ ∧ w ≠ w₁) =
            Finset.univ \ ({w₀, w₁} : Finset W) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
            Finset.mem_insert, Finset.mem_singleton, not_or]
        rw [hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hW,
          Finset.card_pair hw_ne]
      let G' : SimpleGraph V' := G.comap Subtype.val
      let H' : SimpleGraph W' := H.comap Subtype.val
      have hG' : ∀ x : V', (G'.neighborSet x).ncard = 1 := by
        intro x
        obtain ⟨u, hu⟩ := Set.ncard_eq_one.mp (hG x.1)
        have hxu : G.Adj x.1 u := by
          have : u ∈ G.neighborSet x.1 := by rw [hu]; exact Set.mem_singleton u
          exact this
        have hu0 : u ≠ v₀ := by
          rintro rfl
          exact x.2.2 ((hv₀_adj x.1).mp hxu.symm)
        have hu1 : u ≠ v₁ := by
          rintro rfl
          exact x.2.1 ((hv₁_adj x.1).mp hxu.symm)
        have hset : G'.neighborSet x = {⟨u, hu0, hu1⟩} := by
          ext y
          simp only [SimpleGraph.mem_neighborSet, G', SimpleGraph.comap_adj,
            Set.mem_singleton_iff]
          rw [← SimpleGraph.mem_neighborSet, hu, Set.mem_singleton_iff, Subtype.ext_iff]
        rw [hset, Set.ncard_singleton]
      have hH' : ∀ x : W', (H'.neighborSet x).ncard = 1 := by
        intro x
        obtain ⟨u, hu⟩ := Set.ncard_eq_one.mp (hH x.1)
        have hxu : H.Adj x.1 u := by
          have : u ∈ H.neighborSet x.1 := by rw [hu]; exact Set.mem_singleton u
          exact this
        have hu0 : u ≠ w₀ := by
          rintro rfl
          exact x.2.2 ((hw₀_adj x.1).mp hxu.symm)
        have hu1 : u ≠ w₁ := by
          rintro rfl
          exact x.2.1 ((hw₁_adj x.1).mp hxu.symm)
        have hset : H'.neighborSet x = {⟨u, hu0, hu1⟩} := by
          ext y
          simp only [SimpleGraph.mem_neighborSet, H', SimpleGraph.comap_adj,
            Set.mem_singleton_iff]
          rw [← SimpleGraph.mem_neighborSet, hu, Set.mem_singleton_iff, Subtype.ext_iff]
        rw [hset, Set.ncard_singleton]
      have hk_ge2 : 2 ≤ k := by
        have hle : ({v₀, v₁} : Finset V).card ≤ (Finset.univ : Finset V).card :=
          Finset.card_le_card (Finset.subset_univ _)
        rw [Finset.card_pair hv_ne, Finset.card_univ, hV] at hle
        exact hle
      obtain ⟨e', he'⟩ := ih (k - 2) (by omega) V' W' G' H' hcard_V' hcard_W' hG' hH'
      let toF : V → W := fun v =>
        if h0 : v = v₀ then w₀
        else if h1 : v = v₁ then w₁
        else (e' ⟨v, h0, h1⟩).1
      let invF : W → V := fun w =>
        if h0 : w = w₀ then v₀
        else if h1 : w = w₁ then v₁
        else (e'.symm ⟨w, h0, h1⟩).1
      have hto_v0 : toF v₀ = w₀ := by
        simp [toF]
      have hto_v1 : toF v₁ = w₁ := by
        simp [toF, hv_ne.symm]
      have hto_rest : ∀ (x : V) (hx0 : x ≠ v₀) (hx1 : x ≠ v₁),
          toF x = (e' ⟨x, hx0, hx1⟩).1 := fun x hx0 hx1 => by
        simp only [toF, dif_neg hx0, dif_neg hx1]
      have hinv_w0 : invF w₀ = v₀ := by
        simp [invF]
      have hinv_w1 : invF w₁ = v₁ := by
        simp [invF, hw_ne.symm]
      have hinv_rest : ∀ (x : W) (hx0 : x ≠ w₀) (hx1 : x ≠ w₁),
          invF x = (e'.symm ⟨x, hx0, hx1⟩).1 := fun x hx0 hx1 => by
        simp only [invF, dif_neg hx0, dif_neg hx1]
      have hleft : Function.LeftInverse invF toF := by
        intro v
        by_cases h0 : v = v₀
        · rw [h0, hto_v0, hinv_w0]
        · by_cases h1 : v = v₁
          · rw [h1, hto_v1, hinv_w1]
          · rw [hto_rest v h0 h1,
              hinv_rest _ (e' ⟨v, h0, h1⟩).2.1 (e' ⟨v, h0, h1⟩).2.2]
            exact congrArg Subtype.val (e'.symm_apply_apply ⟨v, h0, h1⟩)
      have hright : Function.RightInverse invF toF := by
        intro w
        by_cases h0 : w = w₀
        · rw [h0, hinv_w0, hto_v0]
        · by_cases h1 : w = w₁
          · rw [h1, hinv_w1, hto_v1]
          · rw [hinv_rest w h0 h1,
              hto_rest _ (e'.symm ⟨w, h0, h1⟩).2.1 (e'.symm ⟨w, h0, h1⟩).2.2]
            exact congrArg Subtype.val (e'.apply_symm_apply ⟨w, h0, h1⟩)
      let e : V ≃ W := ⟨toF, invF, hleft, hright⟩
      refine ⟨e, fun u v => ?_⟩
      change G.Adj u v ↔ H.Adj (toF u) (toF v)
      by_cases hu0 : u = v₀
      · rw [hu0, hto_v0, hv₀_adj, hw₀_adj]
        by_cases hv0 : v = v₀
        · rw [hv0, hto_v0]
          exact ⟨fun h => absurd h hv_ne, fun h => absurd h hw_ne⟩
        · by_cases hv1 : v = v₁
          · rw [hv1, hto_v1]
            exact ⟨fun _ => rfl, fun _ => rfl⟩
          · rw [hto_rest v hv0 hv1]
            exact ⟨fun h => absurd h hv1, fun h => absurd h (e' ⟨v, hv0, hv1⟩).2.2⟩
      · by_cases hu1 : u = v₁
        · rw [hu1, hto_v1, hv₁_adj, hw₁_adj]
          by_cases hv0 : v = v₀
          · rw [hv0, hto_v0]
            exact ⟨fun _ => rfl, fun _ => rfl⟩
          · by_cases hv1 : v = v₁
            · rw [hv1, hto_v1]
              exact ⟨fun h => absurd h hv_ne.symm, fun h => absurd h hw_ne.symm⟩
            · rw [hto_rest v hv0 hv1]
              exact ⟨fun h => absurd h hv0, fun h => absurd h (e' ⟨v, hv0, hv1⟩).2.1⟩
        · rw [hto_rest u hu0 hu1]
          by_cases hv0 : v = v₀
          · rw [hv0, hto_v0]
            constructor
            · intro huv
              exact absurd ((hv₀_adj u).mp huv.symm) hu1
            · intro h
              exact absurd ((hw₀_adj _).mp h.symm) (e' ⟨u, hu0, hu1⟩).2.2
          · by_cases hv1 : v = v₁
            · rw [hv1, hto_v1]
              constructor
              · intro huv
                exact absurd ((hv₁_adj u).mp huv.symm) hu0
              · intro h
                exact absurd ((hw₁_adj _).mp h.symm) (e' ⟨u, hu0, hu1⟩).2.1
            · rw [hto_rest v hv0 hv1]
              exact he' ⟨u, hu0, hu1⟩ ⟨v, hv0, hv1⟩

private lemma unionDistance_eq_zero_of_sum_eq_sub_one (n d₁ d₂ : ℕ) (hn : 1 ≤ n)
    (hsum : d₁ + d₂ = n - 1) (he₁ : Even (n * d₁)) (he₂ : Even (n * d₂)) :
    unionDistance n d₁ d₂ = 0 := by
  refine unionDistance_eq_zero_of_transitive n d₁ d₂
    (exists_disjoint_regular_pair n d₁ d₂ hn (by omega) he₁ he₂) ?_
  intro G hG H hH
  rw [hsum] at hG hH
  have hGtop : G = ⊤ := eq_top_of_mem_regularGraphs_sub_one hG
  have hHtop : H = ⊤ := eq_top_of_mem_regularGraphs_sub_one hH
  refine ⟨1, ?_⟩
  subst hGtop
  subst hHtop
  ext u v
  simp

private lemma unionDistance_eq_zero_of_sum_eq_sub_two (n d₁ d₂ : ℕ) (hn : 2 ≤ n)
    (hsum : d₁ + d₂ = n - 2) (he₁ : Even (n * d₁)) (he₂ : Even (n * d₂)) :
    unionDistance n d₁ d₂ = 0 := by
  refine unionDistance_eq_zero_of_transitive n d₁ d₂
    (exists_disjoint_regular_pair n d₁ d₂ (by omega) (by omega) he₁ he₂) ?_
  intro G hG H hH
  rw [hsum] at hG hH
  obtain ⟨e, he⟩ := exists_iso_of_one_regular n (Fin n) (Fin n) Gᶜ Hᶜ
    (Fintype.card_fin n) (Fintype.card_fin n)
    (compl_one_regular_of_mem_sub_two hn hG)
    (compl_one_regular_of_mem_sub_two hn hH)
  refine ⟨e, ?_⟩
  ext u v
  simp only [SimpleGraph.comap_adj]
  by_cases huv : u = v
  · subst huv
    simp only [SimpleGraph.irrefl]
  · have hsym : e.symm u ≠ e.symm v := e.symm.injective.ne huv
    have hcomp := he (e.symm u) (e.symm v)
    simp only [Equiv.apply_symm_apply, SimpleGraph.compl_adj, huv, hsym, ne_eq,
      not_false_eq_true, true_and] at hcomp
    exact not_iff_not.mp hcomp

/-! ### Step 4: Main theorem for `H1` -/

theorem h1_proof : OMA.R_arxiv_2309_00190_R1.H1 := by
  intro d₁ d₂ hext hadm _
  have hev : (fun n => unionDistance n (d₁ n) (d₂ n)) =ᶠ[atTop] fun _ => (0 : ℝ) := by
    filter_upwards [eventually_ge_atTop 2, hext, hadm] with n hn2 hex ⟨_, he₁, he₂⟩
    rcases hex with hd₁ | hd₂ | hsub1 | hsub2
    · rw [hd₁]
      exact OMA.R_arxiv_2309_00190_R1.unionDistance_zero_left n (d₂ n)
    · rw [hd₂]
      exact OMA.R_arxiv_2309_00190_R1.unionDistance_zero_right n (d₁ n)
    · exact unionDistance_eq_zero_of_sum_eq_sub_one n (d₁ n) (d₂ n) (by omega) hsub1 he₁ he₂
    · exact unionDistance_eq_zero_of_sum_eq_sub_two n (d₁ n) (d₂ n) hn2 hsub2 he₁ he₂
  exact tendsto_const_nhds.congr' hev.symm

end OMA.P_arxiv_2309_00190_R1_H1

theorem OMA.solution : OMA.R_arxiv_2309_00190_R1.H1 :=
  OMA.P_arxiv_2309_00190_R1_H1.h1_proof
