import OMAStatements.S_ramsey_number_odd_linked_double_stars

/-!
# Ramsey numbers of odd-linked double stars: exact lower bounds, symmetry, and regime split

This reduction unconditionally proves:
1. Symmetry `oddLinkedDoubleStar n m p ⊑ G ↔ oddLinkedDoubleStar m n p ⊑ G` via path reversal,
   reducing the conjecture to `m ≤ n`.
2. Connectivity and the exact bipartition sizes `p + 1` and `n + m + p` of
   `oddLinkedDoubleStar n m p` (total `n + m + 2 * p + 1` vertices).
3. Both exact Ramsey lower bounds:
   - `2 * n + 2 * m + 2 * p - 1 ≤ N` for every `N ∈ ramseyOrders (oddLinkedDoubleStar n m p)`,
     witnessed by `K_{a} ⊔ K_{a}` and its complement `K_{a,a}` for `a = n + m + p - 1`.
   - `n + m + 3 * p + 1 ≤ N` for every `N ∈ ramseyOrders (oddLinkedDoubleStar n m p)`,
     witnessed by `K_{n+m+2p} ⊔ K_p` and its complement `K_{n+m+2p, p}`.

The remaining upper-bound problem (with `m ≤ n`) splits cleanly into three disjoint regimes:
* `H1`: the `2 * n + 2 * m + 2 * p - 1` regime (`p + 2 ≤ n + m`),
* `H2`: the `n + m + 3 * p + 1` regime with `m = 2` (`n + 1 ≤ p`, isolating the minimal leaf-set base case),
* `H3`: the `n + m + 3 * p + 1` regime with `3 ≤ m ≤ n` (`n + m ≤ p + 1`, the general unbalanced regime).
-/

namespace OMA.R_ramsey_number_odd_linked_double_stars_R2

open SimpleGraph OMA.S_ramsey_number_odd_linked_double_stars

section Helpers

private def swapVerts (n m p : ℕ) :
    (Fin (2 * p + 1) ⊕ (Fin m ⊕ Fin n)) ↪ (Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m)) where
  toFun
    | .inl i => .inl i.rev
    | .inr (.inl j) => .inr (.inr j)
    | .inr (.inr j) => .inr (.inl j)
  inj' := by
    rintro (i | (j | j)) (i' | (j' | j')) h <;> simp at h ⊢ <;> exact h

private lemma pathGraph_adj_rev {k : ℕ} {i j : Fin k}
    (h : (pathGraph k).Adj i j) : (pathGraph k).Adj i.rev j.rev := by
  rw [pathGraph_adj] at h ⊢
  rcases h with h | h
  · right
    have hi : i.val < k := i.isLt
    have hj : j.val < k := j.isLt
    simp only [Fin.val_rev]
    omega
  · left
    have hi : i.val < k := i.isLt
    have hj : j.val < k := j.isLt
    simp only [Fin.val_rev]
    omega

private lemma swapVerts_map_rel (n m p : ℕ)
    {u v : Fin (2 * p + 1) ⊕ (Fin m ⊕ Fin n)}
    (h : (oddLinkedDoubleStar m n p).Adj u v) :
    (oddLinkedDoubleStar n m p).Adj (swapVerts n m p u) (swapVerts n m p v) := by
  unfold oddLinkedDoubleStar at h ⊢
  rw [fromRel_adj] at h ⊢
  refine ⟨fun heq => h.1 ((swapVerts n m p).injective heq), ?_⟩
  rcases h.2 with hrel | hrel
  · left
    cases u with
    | inl i =>
      cases v with
      | inl j => exact pathGraph_adj_rev hrel
      | inr w =>
        cases w with
        | inl j =>
          simp only [swapVerts]
          have hi : i = 0 := hrel
          subst hi
          ext
          simp
        | inr j =>
          simp only [swapVerts]
          have hi : i = Fin.last (2 * p) := hrel
          subst hi
          ext
          simp
    | inr w => exact False.elim hrel
  · right
    cases v with
    | inl i =>
      cases u with
      | inl j => exact pathGraph_adj_rev hrel
      | inr w =>
        cases w with
        | inl j =>
          simp only [swapVerts]
          have hi : i = 0 := hrel
          subst hi
          ext
          simp
        | inr j =>
          simp only [swapVerts]
          have hi : i = Fin.last (2 * p) := hrel
          subst hi
          ext
          simp
    | inr w => exact False.elim hrel

private lemma oddLinkedDoubleStar_copy_symm {V : Type*} {G : SimpleGraph V}
    {n m p : ℕ} (h : oddLinkedDoubleStar n m p ⊑ G) :
    oddLinkedDoubleStar m n p ⊑ G := by
  have hswap : oddLinkedDoubleStar m n p ⊑ oddLinkedDoubleStar n m p :=
    Nonempty.intro
      { toHom :=
          { toFun := swapVerts n m p
            map_rel' := fun {_ _} hadj => swapVerts_map_rel n m p hadj }
        injective' := (swapVerts n m p).injective }
  exact hswap.trans h

private def colorOf {n m p : ℕ} : (Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m)) → Bool
  | .inl i => decide (Even i.val)
  | .inr _ => false

private lemma colorOf_adj_ne {n m p : ℕ}
    {u v : Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m)}
    (h : (oddLinkedDoubleStar n m p).Adj u v) :
    colorOf u ≠ colorOf v := by
  unfold oddLinkedDoubleStar at h
  rw [fromRel_adj] at h
  have hstep : ∀ a b : Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m),
      (match a, b with
      | .inl i, .inl j => (pathGraph (2 * p + 1)).Adj i j
      | .inl i, .inr (.inl _) => i = 0
      | .inl i, .inr (.inr _) => i = Fin.last (2 * p)
      | _, _ => False) → colorOf a ≠ colorOf b := by
    intro a b hab
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        dsimp only at hab
        rw [pathGraph_adj] at hab
        simp only [colorOf, ne_eq, decide_eq_decide]
        rcases hab with h1 | h1
        · intro heq
          have hpar : Even j.val ↔ ¬ Even i.val := by
            rw [← h1, Nat.even_add_one]
          exact hpar.mp (heq.mp (by tauto)) (by tauto)
        · intro heq
          have hpar : Even i.val ↔ ¬ Even j.val := by
            rw [← h1, Nat.even_add_one]
          exact hpar.mp (heq.mpr (by tauto)) (by tauto)
      | inr w =>
        cases w with
        | inl _ =>
          have hi : i = 0 := hab
          subst hi
          simp [colorOf]
        | inr _ =>
          have hi : i = Fin.last (2 * p) := hab
          subst hi
          simp [colorOf]
    | inr _ => exact False.elim hab
  rcases h.2 with h1 | h1
  · exact hstep u v h1
  · exact (hstep v u h1).symm

private lemma path_adj_step (n m p : ℕ) (k : ℕ) (hk : k + 1 < 2 * p + 1) :
    (oddLinkedDoubleStar n m p).Adj
      (.inl ⟨k, by omega⟩) (.inl ⟨k + 1, hk⟩) := by
  unfold oddLinkedDoubleStar
  rw [fromRel_adj]
  refine ⟨by intro h; injection h with h'; injection h' with h''; omega, Or.inl ?_⟩
  dsimp only
  rw [pathGraph_adj]
  left
  rfl

private lemma leaf_left_adj (n m p : ℕ) (j : Fin n) :
    (oddLinkedDoubleStar n m p).Adj (.inl 0) (.inr (.inl j)) := by
  unfold oddLinkedDoubleStar
  rw [fromRel_adj]
  exact ⟨by simp, Or.inl rfl⟩

private lemma leaf_right_adj (n m p : ℕ) (j : Fin m) :
    (oddLinkedDoubleStar n m p).Adj (.inl (Fin.last (2 * p))) (.inr (.inr j)) := by
  unfold oddLinkedDoubleStar
  rw [fromRel_adj]
  exact ⟨by simp, Or.inl rfl⟩

private lemma oddLinkedDoubleStar_reachable_zero (n m p : ℕ)
    (v : Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m)) :
    (oddLinkedDoubleStar n m p).Reachable (.inl 0) v := by
  have hpath : ∀ (k : ℕ) (hk : k < 2 * p + 1),
      (oddLinkedDoubleStar n m p).Reachable (.inl 0) (.inl ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact Reachable.refl _
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := Adj.reachable (path_adj_step n m p k hk)
      exact h1.trans h2
  cases v with
  | inl i =>
    exact hpath i.val i.isLt
  | inr w =>
    cases w with
    | inl j =>
      exact Adj.reachable (leaf_left_adj n m p j)
    | inr j =>
      have h1 := hpath (2 * p) (by omega)
      have h2 := Adj.reachable (leaf_right_adj n m p j)
      exact h1.trans h2

private lemma oddLinkedDoubleStar_connected (n m p : ℕ) :
    (oddLinkedDoubleStar n m p).Connected := by
  refine ⟨fun u v => ?_⟩
  exact (oddLinkedDoubleStar_reachable_zero n m p u).symm.trans
    (oddLinkedDoubleStar_reachable_zero n m p v)

private lemma card_colorOf_true (n m p : ℕ) :
    (Finset.univ.filter (fun v : Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m) =>
      colorOf v = true)).card = p + 1 := by
  let f : Fin (p + 1) ↪ (Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m)) :=
    ⟨fun k => .inl ⟨2 * k.val, by omega⟩, by
      intro a b h
      injection h with h'
      injection h' with h''
      ext
      omega⟩
  have hset : Finset.univ.filter (fun v : Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m) =>
      colorOf v = true) = Finset.univ.map f := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hv
      cases v with
      | inl i =>
        simp only [colorOf, decide_eq_true_eq] at hv
        rcases hv with ⟨k, hk⟩
        refine ⟨⟨k, by omega⟩, ?_⟩
        show Sum.inl ⟨2 * k, _⟩ = Sum.inl i
        congr 1
        ext
        dsimp
        omega
      | inr _ => simp [colorOf] at hv
    · rintro ⟨k, rfl⟩
      show decide (Even (2 * k.val)) = true
      rw [decide_eq_true_eq]
      exact ⟨k.val, by omega⟩
  rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma card_colorOf_false (n m p : ℕ) :
    (Finset.univ.filter (fun v : Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m) =>
      colorOf v = false)).card = n + m + p := by
  have htot : Fintype.card (Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m)) = n + m + 2 * p + 1 := by
    simp [Fintype.card_sum, Fintype.card_fin]
    omega
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m))))
    (p := fun v => colorOf v = true)
  have hfalse : (Finset.univ.filter (fun v : Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m) =>
      ¬ (colorOf v = true))) =
      (Finset.univ.filter (fun v : Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m) =>
      colorOf v = false)) := by
    ext v
    simp
  rw [hfalse, card_colorOf_true, Finset.card_univ, htot] at hpart
  omega

private def splitGraph (a N : ℕ) : SimpleGraph (Fin N) where
  Adj x y := x ≠ y ∧ ((x.val < a ∧ y.val < a) ∨ (a ≤ x.val ∧ a ≤ y.val))
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr ⟨h2, h1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma card_fin_lt (a N : ℕ) :
    (Finset.univ.filter (fun x : Fin N => x.val < a)).card ≤ a := by
  let g : {x : Fin N // x.val < a} ↪ Fin a :=
    ⟨fun x => ⟨x.1.val, x.2⟩, by
      intro x y h
      ext
      simpa using congrArg Fin.val h⟩
  have hcard : (Finset.univ.filter (fun x : Fin N => x.val < a)).card =
      Fintype.card {x : Fin N // x.val < a} := by
    rw [Fintype.card_subtype]
  rw [hcard]
  calc
    Fintype.card {x : Fin N // x.val < a} ≤ Fintype.card (Fin a) := Fintype.card_le_of_injective g g.injective
    _ = a := Fintype.card_fin a

private lemma card_fin_ge (a b N : ℕ) (hN : N ≤ a + b) :
    (Finset.univ.filter (fun x : Fin N => a ≤ x.val)).card ≤ b := by
  let g : {x : Fin N // a ≤ x.val} ↪ Fin b :=
    ⟨fun x => ⟨x.1.val - a, by have := x.1.isLt; have := x.2; omega⟩, by
      intro x y h
      ext
      have hx := x.2
      have hy := y.2
      have hval : x.1.val - a = y.1.val - a := congrArg Fin.val h
      omega⟩
  have hcard : (Finset.univ.filter (fun x : Fin N => a ≤ x.val)).card =
      Fintype.card {x : Fin N // a ≤ x.val} := by
    rw [Fintype.card_subtype]
  rw [hcard]
  calc
    Fintype.card {x : Fin N // a ≤ x.val} ≤ Fintype.card (Fin b) := Fintype.card_le_of_injective g g.injective
    _ = b := Fintype.card_fin b

private lemma bool_flip_eq (a b c d : Bool) (h1 : a ≠ b) (h2 : c ≠ d) :
    (a = c ↔ b = d) := by
  revert a b c d
  decide

private lemma bool_flip_not_eq (a b c d : Bool) (h1 : a ≠ b) (h2 : c ≠ d) :
    (a = !c ↔ b = !d) := by
  revert a b c d
  decide

private lemma not_copy_splitGraph {n m p a b N : ℕ}
    (hN : N ≤ a + b) (ha : a < n + m + 2 * p + 1) (hb : b < n + m + 2 * p + 1) :
    ¬ (oddLinkedDoubleStar n m p ⊑ splitGraph a N) := by
  rintro ⟨f⟩
  have hinj : Function.Injective (fun v => f v) := fun _ _ h => f.injective h
  have hside : ∀ u v : Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m),
      (oddLinkedDoubleStar n m p).Adj u v → ((f u).val < a ↔ (f v).val < a) := by
    intro u v hadj
    have hfg : (splitGraph a N).Adj (f u) (f v) := f.toHom.map_rel hadj
    rcases hfg.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨fun _ => h2, fun _ => h1⟩
    · exact ⟨fun h => absurd h (not_lt.mpr h1), fun h => absurd h (not_lt.mpr h2)⟩
  have hwalk : ∀ {u v : Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m)},
      (oddLinkedDoubleStar n m p).Walk u v → ((f u).val < a ↔ (f v).val < a) := by
    intro u v w
    induction w with
    | nil => rfl
    | cons hadj _ ih => exact (hside _ _ hadj).trans ih
  have hall : ∀ v, (f v).val < a ↔ (f (.inl 0)).val < a := by
    intro v
    obtain ⟨w⟩ := (oddLinkedDoubleStar_connected n m p) v (.inl 0)
    exact hwalk w
  have htot : Fintype.card (Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m)) = n + m + 2 * p + 1 := by
    simp [Fintype.card_sum, Fintype.card_fin]
    omega
  by_cases h0 : (f (.inl 0)).val < a
  · have hsub : Finset.univ.image (fun v => f v) ⊆ Finset.univ.filter (fun x : Fin N => x.val < a) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨v, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hall v).mpr h0⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, htot] at hle
    have hca := card_fin_lt a N
    omega
  · have hsub : Finset.univ.image (fun v => f v) ⊆ Finset.univ.filter (fun x : Fin N => a ≤ x.val) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨v, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp (fun h => h0 ((hall v).mp h))⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, htot] at hle
    have hcb := card_fin_ge a b N hN
    omega

private lemma not_copy_splitGraph_compl {n m p a b N : ℕ}
    (hN : N ≤ a + b)
    (hobst : (a < p + 1 ∨ b < n + m + p) ∧ (b < p + 1 ∨ a < n + m + p)) :
    ¬ (oddLinkedDoubleStar n m p ⊑ (splitGraph a N)ᶜ) := by
  rintro ⟨f⟩
  have hinj : Function.Injective (fun v => f v) := fun _ _ h => f.injective h
  have hflip : ∀ u v : Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m),
      (oddLinkedDoubleStar n m p).Adj u v →
      (decide ((f u).val < a) ≠ decide ((f v).val < a)) := by
    intro u v hadj
    have hfg : (splitGraph a N)ᶜ.Adj (f u) (f v) := f.toHom.map_rel hadj
    rw [compl_adj] at hfg
    rcases hfg with ⟨hne, hnot⟩
    intro heq
    apply hnot
    refine ⟨hne, ?_⟩
    by_cases hu : (f u).val < a
    · have hv : (f v).val < a := by simpa [hu] using heq.symm
      exact Or.inl ⟨hu, hv⟩
    · have hv : ¬ (f v).val < a := by simpa [hu] using heq.symm
      exact Or.inr ⟨not_lt.mp hu, not_lt.mp hv⟩
  have hwalk_same : ∀ {u v : Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m)},
      (oddLinkedDoubleStar n m p).Walk u v →
      (decide ((f u).val < a) = colorOf u ↔ decide ((f v).val < a) = colorOf v) := by
    intro u v w
    induction w with
    | nil => rfl
    | @cons x y _ hadj _ ih =>
      exact (bool_flip_eq _ _ _ _ (hflip x y hadj) (colorOf_adj_ne hadj)).trans ih
  have hwalk_opp : ∀ {u v : Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m)},
      (oddLinkedDoubleStar n m p).Walk u v →
      (decide ((f u).val < a) = !colorOf u ↔ decide ((f v).val < a) = !colorOf v) := by
    intro u v w
    induction w with
    | nil => rfl
    | @cons x y _ hadj _ ih =>
      exact (bool_flip_not_eq _ _ _ _ (hflip x y hadj) (colorOf_adj_ne hadj)).trans ih
  by_cases h0 : (f (.inl 0)).val < a
  · have hall : ∀ v, decide ((f v).val < a) = colorOf v := by
      intro v
      obtain ⟨w⟩ := (oddLinkedDoubleStar_connected n m p) v (.inl 0)
      exact (hwalk_same w).mpr (by simp [h0, colorOf])
    have htrue : p + 1 ≤ a := by
      have hsub : (Finset.univ.filter (fun v => colorOf v = true)).image (fun v => f v) ⊆
          Finset.univ.filter (fun x : Fin N => x.val < a) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
        have hcv : colorOf v = true := (Finset.mem_filter.mp hv).2
        have hfv : decide ((f v).val < a) = true := (hall v).trans hcv
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, of_decide_eq_true hfv⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj, card_colorOf_true] at hle
      exact hle.trans (card_fin_lt a N)
    have hfalse : n + m + p ≤ b := by
      have hsub : (Finset.univ.filter (fun v => colorOf v = false)).image (fun v => f v) ⊆
          Finset.univ.filter (fun x : Fin N => a ≤ x.val) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
        have hcv : colorOf v = false := (Finset.mem_filter.mp hv).2
        have hfv : decide ((f v).val < a) = false := (hall v).trans hcv
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp (of_decide_eq_false hfv)⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj, card_colorOf_false] at hle
      exact hle.trans (card_fin_ge a b N hN)
    rcases hobst.1 with hlt | hlt <;> omega
  · have hall : ∀ v, decide ((f v).val < a) = !colorOf v := by
      intro v
      obtain ⟨w⟩ := (oddLinkedDoubleStar_connected n m p) v (.inl 0)
      exact (hwalk_opp w).mpr (by simp [h0, colorOf])
    have htrue : p + 1 ≤ b := by
      have hsub : (Finset.univ.filter (fun v => colorOf v = true)).image (fun v => f v) ⊆
          Finset.univ.filter (fun x : Fin N => a ≤ x.val) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
        have hcv : colorOf v = true := (Finset.mem_filter.mp hv).2
        have hfv : decide ((f v).val < a) = false := by rw [hall v, hcv]; rfl
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp (of_decide_eq_false hfv)⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj, card_colorOf_true] at hle
      exact hle.trans (card_fin_ge a b N hN)
    have hfalse : n + m + p ≤ a := by
      have hsub : (Finset.univ.filter (fun v => colorOf v = false)).image (fun v => f v) ⊆
          Finset.univ.filter (fun x : Fin N => x.val < a) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
        have hcv : colorOf v = false := (Finset.mem_filter.mp hv).2
        have hfv : decide ((f v).val < a) = true := by rw [hall v, hcv]; rfl
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, of_decide_eq_true hfv⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj, card_colorOf_false] at hle
      exact hle.trans (card_fin_lt a N)
    rcases hobst.2 with hlt | hlt <;> omega

private lemma ramsey_lower_bound_1 {n m p N : ℕ}
    (hn : 2 ≤ n) (hm : 2 ≤ m) (hp : 2 ≤ p)
    (hN : N ∈ ramseyOrders (oddLinkedDoubleStar n m p)) :
    2 * n + 2 * m + 2 * p - 1 ≤ N := by
  by_contra hlt
  have hle : N ≤ (n + m + p - 1) + (n + m + p - 1) := by omega
  rcases hN.2 (splitGraph (n + m + p - 1) N) with h1 | h2
  · exact not_copy_splitGraph hle (by omega) (by omega) h1
  · exact not_copy_splitGraph_compl hle ⟨Or.inr (by omega), Or.inr (by omega)⟩ h2

private lemma ramsey_lower_bound_2 {n m p N : ℕ}
    (hn : 2 ≤ n) (hm : 2 ≤ m) (hp : 2 ≤ p)
    (hN : N ∈ ramseyOrders (oddLinkedDoubleStar n m p)) :
    n + m + 3 * p + 1 ≤ N := by
  by_contra hlt
  have hle : N ≤ (n + m + 2 * p) + p := by omega
  rcases hN.2 (splitGraph (n + m + 2 * p) N) with h1 | h2
  · exact not_copy_splitGraph hle (by omega) (by omega) h1
  · exact not_copy_splitGraph_compl hle ⟨Or.inr (by omega), Or.inl (by omega)⟩ h2

end Helpers

/-- Upper bound in the `2 * n + 2 * m + 2 * p - 1` regime (`m ≤ n`, `p + 2 ≤ n + m`). -/
def H1 : Prop :=
  ∀ n m p : ℕ, 2 ≤ m → m ≤ n → 2 ≤ p → p + 2 ≤ n + m →
    ∀ G : SimpleGraph (Fin (2 * n + 2 * m + 2 * p - 1)),
      oddLinkedDoubleStar n m p ⊑ G ∨ oddLinkedDoubleStar n m p ⊑ Gᶜ

/-- Upper bound in the `n + m + 3 * p + 1` regime when `m = 2` (`n + 1 ≤ p`). -/
def H2 : Prop :=
  ∀ n p : ℕ, 2 ≤ n → 2 ≤ p → n + 1 ≤ p →
    ∀ G : SimpleGraph (Fin (n + 3 * p + 3)),
      oddLinkedDoubleStar n 2 p ⊑ G ∨ oddLinkedDoubleStar n 2 p ⊑ Gᶜ

/-- Upper bound in the `n + m + 3 * p + 1` regime when `3 ≤ m ≤ n` (`n + m ≤ p + 1`). -/
def H3 : Prop :=
  ∀ n m p : ℕ, 3 ≤ m → m ≤ n → 2 ≤ p → n + m ≤ p + 1 →
    ∀ G : SimpleGraph (Fin (n + m + 3 * p + 1)),
      oddLinkedDoubleStar n m p ⊑ G ∨ oddLinkedDoubleStar n m p ⊑ Gᶜ

theorem main : H1 → H2 → H3 → type_of% @OMA.S_ramsey_number_odd_linked_double_stars.main := by
  intro h1 h2 h3 n m p hn hm hp
  have hmem_of_le : ∀ a b : ℕ, 2 ≤ b → b ≤ a →
      max (2 * a + 2 * b + 2 * p - 1) (a + b + 3 * p + 1) ∈
        ramseyOrders (oddLinkedDoubleStar a b p) := by
    intro a b hb hba
    refine ⟨by omega, ?_⟩
    by_cases hreg : p + 2 ≤ a + b
    · have hmax : max (2 * a + 2 * b + 2 * p - 1) (a + b + 3 * p + 1) =
          2 * a + 2 * b + 2 * p - 1 := by omega
      rw [hmax]
      exact h1 a b p hb hba hp hreg
    · have hmax : max (2 * a + 2 * b + 2 * p - 1) (a + b + 3 * p + 1) =
          a + b + 3 * p + 1 := by omega
      rw [hmax]
      by_cases hb2 : b = 2
      · subst hb2
        have hlen : a + 2 + 3 * p + 1 = a + 3 * p + 3 := by omega
        rw [hlen]
        exact h2 a p (by omega) hp (by omega)
      · exact h3 a b p (by omega) hba hp (by omega)
  refine ⟨?_, ?_⟩
  · by_cases hmn : m ≤ n
    · exact hmem_of_le n m hm hmn
    · have hnm : n ≤ m := by omega
      have hsym := hmem_of_le m n hn hnm
      have hmaxeq : max (2 * n + 2 * m + 2 * p - 1) (n + m + 3 * p + 1) =
          max (2 * m + 2 * n + 2 * p - 1) (m + n + 3 * p + 1) := by omega
      rw [hmaxeq]
      refine ⟨hsym.1, fun G => ?_⟩
      rcases hsym.2 G with hc | hc
      · exact Or.inl (oddLinkedDoubleStar_copy_symm hc)
      · exact Or.inr (oddLinkedDoubleStar_copy_symm hc)
  · intro N hN
    exact max_le (ramsey_lower_bound_1 hn hm hp hN) (ramsey_lower_bound_2 hn hm hp hN)

end OMA.R_ramsey_number_odd_linked_double_stars_R2
