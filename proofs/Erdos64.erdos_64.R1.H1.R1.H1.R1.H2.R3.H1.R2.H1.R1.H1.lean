import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2_H1_R1
import Mathlib

-- Step Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R3.H1.R2.H1.R1.H1
-- Reduction author credit: animeinc (and parent reduction R2 by @lozeio).
-- Mathematical reference: M. O'Keefe and P. K. Wong, A smallest graph of girth 10
-- and valency 3, J. Combin. Theory Ser. B 29 (1980), 91-105.

/-!
# Non-existence of bipartite (3, 10)-incidence geometries on 32, 33 and 34 points

We prove `OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2_H1_R1.H1`: there is no
`3`-regular `C_4`-free incidence matrix `R : Fin n → Fin n → Bool` with `32 ≤ n ≤ 34`
whose collinearity graph `linked R` is `C_4`-free.

Proof overview:
1. Girth and duality: `ValidInc n R` excludes 4-, 6- and 8-cycles in the bipartite
   incidence graph and is preserved under permutations and transposition `R^T`.
2. Excess-graph `ZMod 5` trace identity (for `n ∈ {33, 34}`): the collinearity adjacency
   matrix `A` and the excess matrix `F` (pairs at collinearity distance `≥ 3`, regular of
   valency `n - 31`) satisfy `A ^ 2 = J - F` over `ZMod 5`. By Frobenius
   (`ZMod.trace_pow_card`), `0 = tr(A ^ 5) = n (n - 2(n - 31)) + tr(A F ^ 2) ≡ 2 + tr(A F ^ 2)`
   mod `5`, so `tr(A F ^ 2) ≠ 0`, yielding two collinear points `x₀, x₁` on a line `z₀`
   that share a common excess point `p*`.
3. Canonical edge-tree normalization: from `(x₀, z₀)` the depth-4 bipartite edge-tree
   covers `31` points and `31` lines (leaving `k = n - 31` extra points `P*` and `k` extra
   lines `L*`). When `n ∈ {33, 34}`, placing `p*` at index `31` forbids all edges between
   point `31` and the first half `B₀ = {0..7}` of leaf lines.
4. Classification of the `k × k` excess block `G[P*, L*]`:
   - `n = 32`: uniquely `K_2` (`1` case).
   - `n = 33`: uniquely `P_4` with `forbid(31, B₀)` (`1` case).
   - `n = 34`: up to relabeling `P*, L*` (and transposition `R^T` for `DualStar → Star2`),
     every valid `3 × 3` acyclic block with `deg(p₀) ≥ 2` falls into `5` cases:
     `P_4 + K_2` (with `forbid(31, B₀)`), `P_3 + P_3` (with `forbid(31, B₀)`),
     `P_6`, `DblStar`, and `Star2`.
5. Bit-packed refutation certificates: a compact, kernel-verified decision-tree checker
   with dynamic binary-tree XOR involution symmetry breaking refutes all `7` cases
   (`1,845` dead leaves total, `3,683` tokens) via `decide +kernel`.
-/

namespace Erdos64SmallOrderCages

open Finset Matrix

/- ### Section 1: Incidence structure, forbidden short cycles, and duality -/

private abbrev linked {n : ℕ} (R : Fin n → Fin n → Bool) (x y : Fin n) : Prop :=
  x ≠ y ∧ ∃ z : Fin n, R x z = true ∧ R y z = true

private abbrev exc {n : ℕ} (R : Fin n → Fin n → Bool) (x y : Fin n) : Prop :=
  x ≠ y ∧ ¬ linked R x y ∧ ∀ w : Fin n, ¬ (linked R x w ∧ linked R w y)

private structure ValidInc (n : ℕ) (R : Fin n → Fin n → Bool) : Prop where
  rows : ∀ x : Fin n, (univ.filter (fun z => R x z = true)).card = 3
  cols : ∀ z : Fin n, (univ.filter (fun x => R x z = true)).card = 3
  pair : ∀ x y a b : Fin n, x ≠ y → R x a = true → R y a = true →
    R x b = true → R y b = true → a = b
  sq : ∀ x y a b : Fin n, x ≠ y → linked R x a → linked R y a →
    linked R x b → linked R y b → a = b

private lemma linked_symm {n : ℕ} {R : Fin n → Fin n → Bool} {x y : Fin n}
    (h : linked R x y) : linked R y x :=
  ⟨h.1.symm, let ⟨z, hx, hy⟩ := h.2; ⟨z, hy, hx⟩⟩

private lemma exc_symm {n : ℕ} {R : Fin n → Fin n → Bool} {x y : Fin n}
    (h : exc R x y) : exc R y x :=
  ⟨h.1.symm, fun hxy => h.2.1 (linked_symm hxy),
    fun w hw => h.2.2 w ⟨linked_symm hw.2, linked_symm hw.1⟩⟩

private lemma card_filter_perm {n : ℕ} (ρ : Equiv.Perm (Fin n)) (b : Fin n → Bool) :
    (univ.filter (fun x => b (ρ x) = true)).card =
      (univ.filter (fun x => b x = true)).card := by
  have eq : (univ.filter (fun x => b (ρ x) = true)).map ρ.toEmbedding =
      univ.filter (fun x => b x = true) := by
    ext y
    simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      exact ⟨ρ.symm y, by simpa using hy, ρ.apply_symm_apply y⟩
  simpa using congrArg Finset.card eq

private lemma ValidInc.perm {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R)
    (σ τ : Equiv.Perm (Fin n)) : ValidInc n (fun x z => R (σ x) (τ z)) where
  rows x := (card_filter_perm τ (R (σ x))).trans (h.rows (σ x))
  cols z := (card_filter_perm σ (fun v => R v (τ z))).trans (h.cols (τ z))
  pair x y a b hxy h1 h2 h3 h4 :=
    τ.injective (h.pair (σ x) (σ y) (τ a) (τ b) (fun e => hxy (σ.injective e)) h1 h2 h3 h4)
  sq x y a b hxy h1 h2 h3 h4 := by
    have lift : ∀ u v, linked (fun p q => R (σ p) (τ q)) u v → linked R (σ u) (σ v) := by
      rintro u v ⟨hne, z, hu, hv⟩
      exact ⟨fun e => hne (σ.injective e), τ z, hu, hv⟩
    exact σ.injective (h.sq (σ x) (σ y) (σ a) (σ b)
      (fun e => hxy (σ.injective e)) (lift _ _ h1) (lift _ _ h2) (lift _ _ h3) (lift _ _ h4))

private lemma ValidInc.no_4cycle {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R)
    {x y a b : Fin n} (hxy : x ≠ y) (hab : a ≠ b)
    (hxa : R x a = true) (hya : R y a = true) (hxb : R x b = true) (hyb : R y b = true) :
    False :=
  hab (h.pair x y a b hxy hxa hya hxb hyb)

private lemma ValidInc.exists_third_point {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R)
    {x y a : Fin n} (hxy : x ≠ y) (hxa : R x a = true) (hya : R y a = true) :
    ∃ u : Fin n, u ≠ x ∧ u ≠ y ∧ R u a = true := by
  let s := ((univ.filter (fun p => R p a = true)).erase x).erase y
  have hx : x ∈ univ.filter (fun p => R p a = true) := mem_filter.mpr ⟨mem_univ _, hxa⟩
  have hy : y ∈ (univ.filter (fun p => R p a = true)).erase x :=
    mem_erase.mpr ⟨hxy.symm, mem_filter.mpr ⟨mem_univ _, hya⟩⟩
  have hcard : s.card = 1 := by
    dsimp [s]
    rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx, h.cols a]
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  have hu1 := mem_erase.mp hu
  have hu2 := mem_erase.mp hu1.2
  exact ⟨u, hu2.1, hu1.1, (mem_filter.mp hu2.2).2⟩

private lemma ValidInc.no_6cycle {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R)
    {x y w a b c : Fin n}
    (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w)
    (hab : a ≠ b)
    (hxa : R x a = true) (hya : R y a = true)
    (hyb : R y b = true) (hwb : R w b = true)
    (hwc : R w c = true) (hxc : R x c = true) : False := by
  obtain ⟨u, hux, huy, hua⟩ := h.exists_third_point hxy hxa hya
  have huw : u ≠ w := by
    intro e
    subst e
    exact hab (h.pair u y a b hyw.symm hua hya hwb hyb)
  exact huw (h.sq x y u w hxy
    ⟨hux.symm, a, hxa, hua⟩ ⟨huy.symm, a, hya, hua⟩
    ⟨hxw, c, hxc, hwc⟩ ⟨hyw, b, hyb, hwb⟩)

private lemma ValidInc.no_8cycle {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R)
    {x y u v a b c d : Fin n}
    (hxy : x ≠ y) (hxu : x ≠ u) (hyu : y ≠ u) (hxv : x ≠ v) (hyv : y ≠ v) (huv : u ≠ v)
    (hxa : R x a = true) (hua : R u a = true)
    (hub : R u b = true) (hyb : R y b = true)
    (hyc : R y c = true) (hvc : R v c = true)
    (hvd : R v d = true) (hxd : R x d = true) : False :=
  huv (h.sq x y u v hxy
    ⟨hxu, a, hxa, hua⟩ ⟨hyu, b, hyb, hub⟩
    ⟨hxv, d, hxd, hvd⟩ ⟨hyv, c, hyc, hvc⟩)

private lemma ValidInc.not_four_lines {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R)
    {p a b c d : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ha : R p a = true) (hb : R p b = true) (hc : R p c = true) (hd : R p d = true) :
    False := by
  let s : Finset (Fin n) := {a, b, c, d}
  have hsub : s ⊆ univ.filter (fun z => R p z = true) := by
    intro z hz
    simp only [s, mem_insert, mem_singleton] at hz
    simp only [mem_filter, mem_univ, true_and]
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hcard : s.card = 4 := by
    dsimp [s]
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]),
      Finset.card_insert_of_notMem (by simp [hcd]),
      Finset.card_singleton]
  have hle := Finset.card_le_card hsub
  rw [hcard, h.rows p] at hle
  omega

private lemma ValidInc.transpose {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R) :
    ValidInc n (fun z x => R x z) where
  rows := h.cols
  cols := h.rows
  pair a b x y hab h1 h2 h3 h4 := by
    by_contra hxy
    exact h.no_4cycle hxy hab h1 h3 h2 h4
  sq a b l1 l2 hab h1 h2 h3 h4 := by
    by_contra hl12
    rcases h1 with ⟨hal1, p1, hp1a, hp1l1⟩
    rcases h2 with ⟨hbl1, p2, hp2b, hp2l1⟩
    rcases h3 with ⟨hal2, p4, hp4a, hp4l2⟩
    rcases h4 with ⟨hbl2, p3, hp3b, hp3l2⟩
    have not4 : ∀ p, R p a = true → R p b = true → R p l1 = true → R p l2 = true → False :=
      fun p => h.not_four_lines hab hal1 hal2 hbl1 hbl2 hl12
    by_cases h12 : p1 = p2
    · subst h12
      by_cases h34 : p3 = p4
      · subst h34
        by_cases h13 : p1 = p3
        · subst h13
          exact not4 p1 hp1a hp2b hp1l1 hp3l2
        · exact h.no_4cycle h13 hab hp1a hp4a hp2b hp3b
      · have h13 : p1 ≠ p3 := fun e => by subst e; exact not4 p1 hp1a hp2b hp1l1 hp3l2
        have h14 : p1 ≠ p4 := fun e => by subst e; exact not4 p1 hp1a hp2b hp1l1 hp4l2
        exact h.no_6cycle h13 h14 h34 hbl2 hp2b hp3b hp3l2 hp4l2 hp4a hp1a
    · by_cases h34 : p3 = p4
      · subst h34
        have h31 : p3 ≠ p1 := fun e => by subst e; exact not4 p3 hp4a hp3b hp1l1 hp3l2
        have h32 : p3 ≠ p2 := fun e => by subst e; exact not4 p3 hp4a hp3b hp2l1 hp3l2
        exact h.no_6cycle h31 h32 h12 hal1 hp4a hp1a hp1l1 hp2l1 hp2b hp3b
      · by_cases h13 : p1 = p3
        · subst h13
          exact not4 p1 hp1a hp3b hp1l1 hp3l2
        · by_cases h24 : p2 = p4
          · subst h24
            exact not4 p2 hp4a hp2b hp2l1 hp4l2
          · by_cases h14 : p1 = p4
            · subst h14
              have h23 : p2 ≠ p3 := fun e => by
                subst e; exact h.no_4cycle h12 hl12 hp1l1 hp2l1 hp4l2 hp3l2
              exact h.no_6cycle h12 h13 h23 hbl1.symm hp1l1 hp2l1 hp2b hp3b hp3l2 hp4l2
            · by_cases h23 : p2 = p3
              · subst h23
                exact h.no_6cycle (Ne.symm h12) h24 h14 hal1.symm
                  hp2l1 hp1l1 hp1a hp4a hp4l2 hp3l2
              · exact h.no_8cycle h13 h12 (Ne.symm h23) h14 h34 h24
                  hp1l1 hp2l1 hp2b hp3b hp3l2 hp4l2 hp4a hp1a

/- ### Section 2: `ZMod 5` trace identity for `n ∈ {33, 34}` -/

private lemma zmod5_prime : Nat.Prime 5 := by decide
private lemma zmod5_six_sub : ((6 : ℕ) : ZMod 5) = 1 - 0 := by decide
private lemma zmod5_one_sub : ((1 : ℕ) : ZMod 5) = 1 - 0 := by decide
private lemma zmod5_zero_sub : ((0 : ℕ) : ZMod 5) = 1 - 1 := by decide
private lemma zmod5_six_eq_one : ((6 : ℕ) : ZMod 5) = 1 := by decide
private lemma zmod5_nz_33 :
    (((33 : ℕ) : ZMod 5) - 2 * ((33 - 31 : ℕ) : ZMod 5)) * ((33 : ℕ) : ZMod 5) ≠ 0 := by decide
private lemma zmod5_nz_34 :
    (((34 : ℕ) : ZMod 5) - 2 * ((34 - 31 : ℕ) : ZMod 5)) * ((34 : ℕ) : ZMod 5) ≠ 0 := by decide

private lemma linked_card {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R) (x : Fin n) :
    (univ.filter (fun y => linked R x y)).card = 6 := by
  let ls := univ.filter (fun z => R x z = true)
  let pts : Fin n → Finset (Fin n) := fun z => (univ.filter (fun a => R a z = true)).erase x
  have covers : univ.filter (fun y => linked R x y) = ls.biUnion pts := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, ls, pts, mem_erase]
    constructor
    · rintro ⟨hne, z, hxz, hyz⟩
      exact ⟨z, hxz, hne.symm, hyz⟩
    · rintro ⟨z, hxz, hne, hyz⟩
      exact ⟨hne.symm, z, hxz, hyz⟩
  have disj : (ls : Set (Fin n)).PairwiseDisjoint pts := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro y hya hyb
    have hya' := mem_erase.mp hya
    have hyb' := mem_erase.mp hyb
    exact hab (h.pair x y a b hya'.1.symm (mem_filter.mp ha).2
      (mem_filter.mp hya'.2).2 (mem_filter.mp hb).2 (mem_filter.mp hyb'.2).2)
  rw [covers, Finset.card_biUnion disj]
  calc
    ∑ z ∈ ls, (pts z).card = ∑ _z ∈ ls, 2 := by
      apply Finset.sum_congr rfl
      intro z hz
      dsimp only [pts]
      have hmem : x ∈ univ.filter (fun a => R a z = true) :=
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩
      rw [Finset.card_erase_of_mem hmem, h.cols z]
    _ = 6 := by
      rw [Finset.sum_const, smul_eq_mul]
      dsimp only [ls]
      rw [h.rows x]

private lemma common_linked_adj {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R)
    {x y : Fin n} (hxy : linked R x y) :
    ((univ.filter (fun w => linked R x w)).filter (fun w => linked R w y)).card = 1 := by
  rcases hxy with ⟨hne, z, hxz, hyz⟩
  obtain ⟨u, hux, huy, huz⟩ := h.exists_third_point hne hxz hyz
  have hxu : linked R x u := ⟨hux.symm, z, hxz, huz⟩
  have huy' : linked R u y := ⟨huy, z, huz, hyz⟩
  have heq : (univ.filter (fun w => linked R x w)).filter (fun w => linked R w y) = {u} := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨hxw, hwy⟩
      exact h.sq x y w u hne hxw (linked_symm hwy) hxu (linked_symm huy')
    · rintro rfl
      exact ⟨hxu, huy'⟩
  rw [heq, Finset.card_singleton]

private lemma common_linked_le_one {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R)
    {x y : Fin n} (hne : x ≠ y) :
    ((univ.filter (fun w => linked R x w)).filter (fun w => linked R w y)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  simp only [mem_filter, mem_univ, true_and] at ha hb
  exact h.sq x y a b hne ha.1 (linked_symm ha.2) hb.1 (linked_symm hb.2)

private lemma exc_card {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R) (x : Fin n) :
    (univ.filter (fun y => exc R x y)).card = n - 31 := by
  let N : Fin n → Finset (Fin n) := fun v => univ.filter (fun y => linked R v y)
  let B1 : Finset (Fin n) := insert x (N x)
  have hxN : x ∉ N x := fun hx => (mem_filter.mp hx).2.1 rfl
  have hB1 : B1.card = 7 := by
    dsimp [B1]
    rw [Finset.card_insert_of_notMem hxN, linked_card h x]
  let T : Fin n → Finset (Fin n) := fun a => N a \ B1
  have hT_card : ∀ a ∈ N x, (T a).card = 4 := by
    intro a ha
    have hxa : linked R x a := (mem_filter.mp ha).2
    rcases hxa with ⟨hne, z, hxz, haz⟩
    obtain ⟨u, hux, hua, huz⟩ := h.exists_third_point hne hxz haz
    have hxu : linked R x u := ⟨hux.symm, z, hxz, huz⟩
    have hau : linked R a u := ⟨hua.symm, z, haz, huz⟩
    have hinter : N a ∩ B1 = {x, u} := by
      ext w
      simp only [mem_inter, N, B1, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · rintro ⟨haw, rfl | hxw⟩
        · exact Or.inl rfl
        · exact Or.inr (h.sq x a w u hne hxw haw hxu hau)
      · rintro (rfl | rfl)
        · exact ⟨linked_symm ⟨hne, z, hxz, haz⟩, Or.inl rfl⟩
        · exact ⟨hau, Or.inr hxu⟩
    have hsdiff : T a = N a \ (N a ∩ B1) := by
      ext w
      simp only [T, mem_sdiff, mem_inter]
      tauto
    have hsub : N a ∩ B1 ⊆ N a := Finset.inter_subset_left
    have h2 : (N a ∩ B1).card = 2 := by
      rw [hinter, Finset.card_insert_of_notMem (by simp [hux.symm]), Finset.card_singleton]
    rw [hsdiff, Finset.card_sdiff_of_subset hsub, linked_card h a, h2]
  have hT_disj : (N x : Set (Fin n)).PairwiseDisjoint T := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro y hya hyb
    have hya' := mem_sdiff.mp hya
    have hyb' := mem_sdiff.mp hyb
    have hxy : x ≠ y := by
      intro e
      exact hya'.2 (by simp [B1, e])
    exact hab (h.sq x y a b hxy (mem_filter.mp ha).2
      (linked_symm (mem_filter.mp hya'.1).2)
      (mem_filter.mp hb).2
      (linked_symm (mem_filter.mp hyb'.1).2))
  let S2 : Finset (Fin n) := (N x).biUnion T
  have hS2 : S2.card = 24 := by
    dsimp [S2]
    rw [Finset.card_biUnion hT_disj]
    calc
      ∑ a ∈ N x, (T a).card = ∑ _a ∈ N x, 4 := Finset.sum_congr rfl hT_card
      _ = 24 := by
        rw [Finset.sum_const, smul_eq_mul]
        dsimp only [N]
        rw [linked_card h x]
  have hdisj12 : Disjoint B1 S2 := by
    apply Finset.disjoint_left.mpr
    intro y hy1 hy2
    obtain ⟨a, _, hya⟩ := mem_biUnion.mp hy2
    exact (mem_sdiff.mp hya).2 hy1
  have hU : (B1 ∪ S2).card = 31 := by
    rw [Finset.card_union_of_disjoint hdisj12, hB1, hS2]
  have hfilt : univ.filter (fun y => exc R x y) = univ \ (B1 ∪ S2) := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_union, B1, S2, T, N,
      mem_insert, mem_biUnion]
    constructor
    · rintro ⟨hxy, hnl, hnw⟩
      rintro ((rfl | hly) | ⟨a, hxa, hay, _⟩)
      · exact hxy rfl
      · exact hnl hly
      · exact hnw a ⟨hxa, hay⟩
    · intro hnot
      refine ⟨fun e => hnot (Or.inl (Or.inl e.symm)),
        fun hly => hnot (Or.inl (Or.inr hly)), fun w ⟨hxw, hwy⟩ => ?_⟩
      by_cases hy1 : y = x ∨ linked R x y
      · exact hnot (Or.inl hy1)
      · exact hnot (Or.inr ⟨w, hxw, hwy, hy1⟩)
  rw [hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, hU]

private lemma exists_common_excess {n : ℕ} (hn33 : n = 33 ∨ n = 34)
    {R : Fin n → Fin n → Bool} (h : ValidInc n R) :
    ∃ x₀ x₁ z₀ p : Fin n, x₀ ≠ x₁ ∧ R x₀ z₀ = true ∧ R x₁ z₀ = true ∧
      exc R x₀ p ∧ exc R x₁ p := by
  let A : Matrix (Fin n) (Fin n) (ZMod 5) :=
    Matrix.of (fun x y => if linked R x y then 1 else 0)
  let F : Matrix (Fin n) (Fin n) (ZMod 5) :=
    Matrix.of (fun x y => if exc R x y then 1 else 0)
  let J : Matrix (Fin n) (Fin n) (ZMod 5) := Matrix.of (fun _ _ => 1)
  have hAsq : A ^ 2 = J - F := by
    ext x y
    rw [pow_two, Matrix.mul_apply, Matrix.sub_apply]
    simp only [A, F, J, Matrix.of_apply]
    have hsum : (∑ w : Fin n, (if linked R x w then (1 : ZMod 5) else 0) *
        (if linked R w y then 1 else 0)) =
        (((univ.filter (fun w => linked R x w)).filter (fun w => linked R w y)).card : ZMod 5) := by
      rw [Finset.card_filter, Finset.sum_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro w _
      by_cases h1 : linked R x w
      · by_cases h2 : linked R w y
        · rw [if_pos h1, if_pos h2, if_pos h1, if_pos h2]; simp
        · rw [if_pos h1, if_neg h2, if_pos h1, if_neg h2]; simp
      · rw [if_neg h1, if_neg h1]; simp
    rw [hsum]
    by_cases hxy : x = y
    · subst hxy
      have hfilt : (univ.filter (fun w => linked R x w)).filter (fun w => linked R w x) =
          univ.filter (fun w => linked R x w) := by
        ext w
        simp only [mem_filter, mem_univ, true_and, and_iff_left_iff_imp]
        exact linked_symm
      have hnot : ¬ exc R x x := fun he => he.1 rfl
      rw [hfilt, linked_card h x, if_neg hnot]
      exact zmod5_six_sub
    · by_cases hl : linked R x y
      · have hnot : ¬ exc R x y := fun he => he.2.1 hl
        rw [common_linked_adj h hl, if_neg hnot]
        exact zmod5_one_sub
      · by_cases hw : ∃ w, linked R x w ∧ linked R w y
        · have hnot : ¬ exc R x y := fun he => let ⟨w, hw'⟩ := hw; he.2.2 w hw'
          have hpos : 1 ≤ ((univ.filter (fun w => linked R x w)).filter (fun w => linked R w y)).card := by
            obtain ⟨w, hxw, hwy⟩ := hw
            exact Finset.card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hxw⟩, hwy⟩⟩
          have hle := common_linked_le_one h hxy
          have h1 : ((univ.filter (fun w => linked R x w)).filter (fun w => linked R w y)).card = 1 := by
            omega
          rw [h1, if_neg hnot]
          exact zmod5_one_sub
        · have hw' : ∀ w, ¬ (linked R x w ∧ linked R w y) := fun w h' => hw ⟨w, h'⟩
          have he : exc R x y := ⟨hxy, hl, hw'⟩
          have hempty : (univ.filter (fun w => linked R x w)).filter (fun w => linked R w y) = ∅ := by
            ext w
            simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
            exact hw' w
          rw [hempty, Finset.card_empty, if_pos he]
          exact zmod5_zero_sub
  have hAJ : A * J = J := by
    ext x y
    simp only [Matrix.mul_apply, A, J, Matrix.of_apply, mul_one]
    have hsum : (∑ w : Fin n, if linked R x w then (1 : ZMod 5) else 0) =
        ((univ.filter (fun w => linked R x w)).card : ZMod 5) := by
      rw [Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro w _
      split_ifs <;> simp
    rw [hsum, linked_card h x]
    exact zmod5_six_eq_one
  let k : ZMod 5 := ((n - 31 : ℕ) : ZMod 5)
  have hFJ : F * J = k • J := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, F, J, Matrix.of_apply, mul_one]
    have hsum : (∑ w : Fin n, if exc R x w then (1 : ZMod 5) else 0) =
        ((univ.filter (fun w => exc R x w)).card : ZMod 5) := by
      rw [Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro w _
      split_ifs <;> simp
    rw [hsum, exc_card h x]
  have hJF : J * F = k • J := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, F, J, Matrix.of_apply,
      one_mul, mul_one]
    have hsum : (∑ w : Fin n, if exc R w y then (1 : ZMod 5) else 0) =
        ((univ.filter (fun w => exc R y w)).card : ZMod 5) := by
      rw [Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro w _
      by_cases he : exc R w y
      · rw [if_pos he, if_pos (exc_symm he)]; simp
      · have hne : ¬ exc R y w := fun h' => he (exc_symm h')
        rw [if_neg he, if_neg hne]; simp
    rw [hsum, exc_card h y]
  have hJJ : J * J = (n : ZMod 5) • J := by
    ext x y
    simp [Matrix.mul_apply, J, nsmul_eq_mul]
  let c : ZMod 5 := (n : ZMod 5) - 2 * k
  have hA4 : A ^ 4 = c • J + F * F := by
    have h4 : A ^ 4 = A ^ 2 * A ^ 2 := by
      rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]
    rw [h4, hAsq]
    have hexp : (J - F) * (J - F) = J * J - J * F - F * J + F * F := by
      rw [sub_mul, mul_sub, mul_sub]
      abel
    rw [hexp, hJJ, hJF, hFJ]
    ext x y
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, c, J,
      Matrix.of_apply]
    ring
  have hA5 : A ^ 5 = c • J + A * (F * F) := by
    have h5 : A ^ 5 = A * A ^ 4 := pow_succ' A 4
    rw [h5, hA4, Matrix.mul_add, Matrix.mul_smul, hAJ]
  let : Fact (Nat.Prime 5) := ⟨zmod5_prime⟩
  have htr := ZMod.trace_pow_card A
  have htrA : Matrix.trace A = 0 := by
    simp only [Matrix.trace, Matrix.diag, A, Matrix.of_apply]
    apply Finset.sum_eq_zero
    intro x _
    rw [if_neg (fun h => h.1 rfl)]
  rw [htrA, zero_pow (by omega : 5 ≠ 0), hA5] at htr
  have htr_exp : Matrix.trace (c • J + A * (F * F)) =
      c * (n : ZMod 5) + Matrix.trace (A * (F * F)) := by
    rw [Matrix.trace_add, Matrix.trace_smul]
    have htrJ : Matrix.trace J = (n : ZMod 5) := by
      simp [Matrix.trace, Matrix.diag, J]
    rw [htrJ, smul_eq_mul]
  rw [htr_exp] at htr
  have hc_ne : c * (n : ZMod 5) ≠ 0 := by
    dsimp [c, k]
    rcases hn33 with rfl | rfl
    · exact zmod5_nz_33
    · exact zmod5_nz_34
  have htr_ne : Matrix.trace (A * (F * F)) ≠ 0 := by
    intro hz
    rw [hz, add_zero] at htr
    exact hc_ne htr
  have hex_triple : ∃ x y p : Fin n, A x y * (F y p * F p x) ≠ 0 := by
    by_contra hall
    apply htr_ne
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro x _
    apply Finset.sum_eq_zero
    intro y _
    rw [Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro p _
    by_contra hne
    exact hall ⟨x, y, p, hne⟩
  obtain ⟨x, y, p, hne0⟩ := hex_triple
  have hAxy : linked R x y := by
    by_contra hnl
    apply hne0
    simp [A, Matrix.of_apply, hnl]
  have hFyp : exc R y p := by
    by_contra hne
    apply hne0
    simp [F, Matrix.of_apply, hne]
  have hFpx : exc R p x := by
    by_contra hne
    apply hne0
    simp [F, Matrix.of_apply, hne]
  rcases hAxy with ⟨hxy_ne, z, hxz, hyz⟩
  exact ⟨x, y, z, p, hxy_ne, hxz, hyz, exc_symm hFpx, hFyp⟩

/- ### Section 3: Canonical depth-4 bipartite edge-tree normalization -/

private def treeEdge (p l : ℕ) : Bool :=
  (p == 20 && (l == 26 || l == 24 || l == 25)) ||
  ((p == 16 || p == 17) && l == 24) ||
  ((p == 18 || p == 19) && l == 25) ||
  (decide (16 ≤ p ∧ p < 20) && (l == 16 + 2 * (p - 16) || l == 17 + 2 * (p - 16))) ||
  (decide (p < 16) && l == 16 + p / 2) ||
  ((p == 21 || p == 22) && l == 26) ||
  (p == 21 && (l == 27 || l == 28)) ||
  (p == 22 && (l == 29 || l == 30)) ||
  (decide (23 ≤ p ∧ p < 31) && l == 27 + (p - 23) / 2) ||
  (decide (l < 16) && p == 23 + l / 2)

private lemma treeEdge_cases {p l : ℕ} (h : treeEdge p l = true) :
    (p = 20 ∧ (l = 26 ∨ l = 24 ∨ l = 25)) ∨
    ((p = 16 ∨ p = 17) ∧ l = 24) ∨
    ((p = 18 ∨ p = 19) ∧ l = 25) ∨
    ((16 ≤ p ∧ p < 20) ∧ (l = 16 + 2 * (p - 16) ∨ l = 17 + 2 * (p - 16))) ∨
    (p < 16 ∧ l = 16 + p / 2) ∨
    ((p = 21 ∨ p = 22) ∧ l = 26) ∨
    (p = 21 ∧ (l = 27 ∨ l = 28)) ∨
    (p = 22 ∧ (l = 29 ∨ l = 30)) ∨
    ((23 ≤ p ∧ p < 31) ∧ l = 27 + (p - 23) / 2) ∨
    (l < 16 ∧ p = 23 + l / 2) := by
  unfold treeEdge at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, or_assoc] at h
  exact h

private lemma treeEdge_lt_31 {p l : ℕ} (h : treeEdge p l = true) : p < 31 ∧ l < 31 := by
  have hc := treeEdge_cases h
  rcases hc with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc <;> omega

private def HasTree (n : ℕ) (R : Fin n → Fin n → Bool) : Prop :=
  ∀ p l : Fin n, treeEdge p.val l.val = true → R p l = true

private def ptIdx (v : Fin 31) : Option (Fin 3 × Fin 2 ⊕ Fin 3 × Fin 2 × Fin 2 × Fin 2) :=
  if h1 : v.val < 16 then
    some (Sum.inr (⟨v.val / 8, by omega⟩, ⟨(v.val / 4) % 2, by omega⟩,
      ⟨(v.val / 2) % 2, by omega⟩, ⟨v.val % 2, by omega⟩))
  else if h2 : v.val < 20 then
    let d := v.val - 16
    some (Sum.inl (⟨d / 2, by omega⟩, ⟨d % 2, by omega⟩))
  else if h3 : v.val = 20 then none
  else if h4 : v.val < 23 then
    some (Sum.inl (⟨2, by omega⟩, ⟨v.val - 21, by omega⟩))
  else
    let d := v.val - 23
    some (Sum.inr (⟨2, by omega⟩, ⟨d / 4, by omega⟩, ⟨(d / 2) % 2, by omega⟩, ⟨d % 2, by omega⟩))

private lemma ptIdx_injective : Function.Injective ptIdx := by
  intro a b eq
  revert a b eq
  decide

private def lnIdx (v : Fin 31) : Option (Fin 3 × Fin 2 ⊕ Fin 3 × Fin 2 × Fin 2 × Fin 2) :=
  if h1 : v.val < 16 then
    some (Sum.inr (⟨1 + v.val / 8, by omega⟩, ⟨(v.val / 4) % 2, by omega⟩,
      ⟨(v.val / 2) % 2, by omega⟩, ⟨v.val % 2, by omega⟩))
  else if h2 : v.val < 24 then
    let d := v.val - 16
    some (Sum.inr (⟨0, by omega⟩, ⟨d / 4, by omega⟩, ⟨(d / 2) % 2, by omega⟩, ⟨d % 2, by omega⟩))
  else if h3 : v.val < 26 then
    some (Sum.inl (⟨0, by omega⟩, ⟨v.val - 24, by omega⟩))
  else if h4 : v.val = 26 then none
  else
    let d := v.val - 27
    some (Sum.inl (⟨1 + d / 2, by omega⟩, ⟨d % 2, by omega⟩))

private lemma lnIdx_injective : Function.Injective lnIdx := by
  intro a b eq
  revert a b eq
  decide

private lemma two_others {n : ℕ} {P : Fin n → Bool} {r : Fin n}
    (hcard : (univ.filter (fun x => P x = true)).card = 3) (hr : P r = true) :
    ∃ a b : Fin n, a ≠ b ∧ a ≠ r ∧ b ≠ r ∧ P a = true ∧ P b = true := by
  let s := (univ.filter (fun x => P x = true)).erase r
  have hs : s.card = 2 := by
    dsimp [s]
    have hmem : r ∈ univ.filter (fun x => P x = true) := mem_filter.mpr ⟨mem_univ _, hr⟩
    rw [Finset.card_erase_of_mem hmem, hcard]
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  have hs' : (s.erase a).card = 1 := by
    rw [Finset.card_erase_of_mem ha, hs]
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < (s.erase a).card by omega)
  have hb' := mem_erase.mp hb
  have ha' := mem_erase.mp ha
  have hb2 := mem_erase.mp hb'.2
  exact ⟨a, b, hb'.1.symm, ha'.1, hb2.1, (mem_filter.mp ha'.2).2, (mem_filter.mp hb2.2).2⟩

/-- Generic injectivity for a 3-layer BFS tree (`1 + 6 + 24 = 31` vertices) in a `ValidInc`. -/
private lemma three_layer_injective {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R)
    (r : Fin n) (L0 : Fin 3 → Fin n)
    (hL0_inj : Function.Injective L0)
    (hL0_inc : ∀ i, R r (L0 i) = true)
    (P1 : Fin 3 → Fin 2 → Fin n)
    (hP1_ne_r : ∀ i j, P1 i j ≠ r)
    (hP1_inj_j : ∀ i, P1 i 0 ≠ P1 i 1)
    (hP1_inc : ∀ i j, R (P1 i j) (L0 i) = true)
    (L1 : Fin 3 → Fin 2 → Fin 2 → Fin n)
    (hL1_ne : ∀ i j k, L1 i j k ≠ L0 i)
    (hL1_inj_k : ∀ i j, L1 i j 0 ≠ L1 i j 1)
    (hL1_inc : ∀ i j k, R (P1 i j) (L1 i j k) = true)
    (P2 : Fin 3 → Fin 2 → Fin 2 → Fin 2 → Fin n)
    (hP2_ne : ∀ i j k m, P2 i j k m ≠ P1 i j)
    (hP2_inj_m : ∀ i j k, P2 i j k 0 ≠ P2 i j k 1)
    (hP2_inc : ∀ i j k m, R (P2 i j k m) (L1 i j k) = true) :
    let f : Option (Fin 3 × Fin 2 ⊕ Fin 3 × Fin 2 × Fin 2 × Fin 2) → Fin n
      | none => r
      | some (Sum.inl (i, j)) => P1 i j
      | some (Sum.inr (i, j, k, m)) => P2 i j k m
    Function.Injective f := by
  intro f
  have hP1_inj : ∀ i1 j1 i2 j2, P1 i1 j1 = P1 i2 j2 → i1 = i2 ∧ j1 = j2 := by
    intro i1 j1 i2 j2 eq
    have hi : i1 = i2 := by
      apply hL0_inj
      exact h.pair r (P1 i1 j1) (L0 i1) (L0 i2) (hP1_ne_r i1 j1).symm
        (hL0_inc i1) (hP1_inc i1 j1) (hL0_inc i2) (eq.symm ▸ hP1_inc i2 j2)
    subst hi
    refine ⟨rfl, ?_⟩
    fin_cases j1 <;> fin_cases j2
    · rfl
    · exact (hP1_inj_j i1 eq).elim
    · exact (hP1_inj_j i1 eq.symm).elim
    · rfl
  have hP2_ne_r : ∀ i j k m, P2 i j k m ≠ r := by
    intro i j k m eq
    exact hL1_ne i j k (h.pair (P1 i j) r (L1 i j k) (L0 i) (hP1_ne_r i j)
      (hL1_inc i j k) (eq ▸ hP2_inc i j k m) (hP1_inc i j) (hL0_inc i))
  have hP2_ne_P1 : ∀ i j k m i' j', P2 i j k m ≠ P1 i' j' := by
    intro i j k m i' j' eq
    by_cases hsame : i = i' ∧ j = j'
    · rcases hsame with ⟨rfl, rfl⟩
      exact hP2_ne i j k m eq
    · have hne1 : P1 i j ≠ P1 i' j' := fun e => hsame (hP1_inj i j i' j' e)
      by_cases hi : i = i'
      · subst hi
        exact hL1_ne i j k (h.pair (P1 i j) (P1 i j') (L1 i j k) (L0 i) hne1
          (hL1_inc i j k) (eq ▸ hP2_inc i j k m) (hP1_inc i j) (hP1_inc i j'))
      · exact h.no_6cycle (hP1_ne_r i j).symm (hP1_ne_r i' j').symm hne1
          (hL1_ne i j k).symm (hL0_inc i) (hP1_inc i j) (hL1_inc i j k)
          (eq ▸ hP2_inc i j k m) (hP1_inc i' j') (hL0_inc i')
  have hP2_inj : ∀ i1 j1 k1 m1 i2 j2 k2 m2,
      P2 i1 j1 k1 m1 = P2 i2 j2 k2 m2 → i1 = i2 ∧ j1 = j2 ∧ k1 = k2 ∧ m1 = m2 := by
    intro i1 j1 k1 m1 i2 j2 k2 m2 eq
    have hp1 : P1 i1 j1 = P1 i2 j2 :=
      h.sq r (P2 i1 j1 k1 m1) (P1 i1 j1) (P1 i2 j2) (hP2_ne_r i1 j1 k1 m1).symm
        ⟨(hP1_ne_r i1 j1).symm, L0 i1, hL0_inc i1, hP1_inc i1 j1⟩
        ⟨hP2_ne i1 j1 k1 m1, L1 i1 j1 k1, hP2_inc i1 j1 k1 m1, hL1_inc i1 j1 k1⟩
        ⟨(hP1_ne_r i2 j2).symm, L0 i2, hL0_inc i2, hP1_inc i2 j2⟩
        ⟨eq.symm ▸ hP2_ne i2 j2 k2 m2, L1 i2 j2 k2, eq.symm ▸ hP2_inc i2 j2 k2 m2, hL1_inc i2 j2 k2⟩
    obtain ⟨rfl, rfl⟩ := hP1_inj i1 j1 i2 j2 hp1
    have hk : k1 = k2 := by
      have hl : L1 i1 j1 k1 = L1 i1 j1 k2 :=
        h.pair (P1 i1 j1) (P2 i1 j1 k1 m1) (L1 i1 j1 k1) (L1 i1 j1 k2)
          (hP2_ne i1 j1 k1 m1).symm (hL1_inc i1 j1 k1) (hP2_inc i1 j1 k1 m1)
          (hL1_inc i1 j1 k2) (eq.symm ▸ hP2_inc i1 j1 k2 m2)
      fin_cases k1 <;> fin_cases k2
      · rfl
      · exact (hL1_inj_k i1 j1 hl).elim
      · exact (hL1_inj_k i1 j1 hl.symm).elim
      · rfl
    subst hk
    refine ⟨rfl, rfl, rfl, ?_⟩
    fin_cases m1 <;> fin_cases m2
    · rfl
    · exact (hP2_inj_m i1 j1 k1 eq).elim
    · exact (hP2_inj_m i1 j1 k1 eq.symm).elim
    · rfl
  intro a b eq
  match a, b, eq with
  | none, none, _ => rfl
  | none, some (Sum.inl (i2, j2)), eq => exact (hP1_ne_r i2 j2 eq.symm).elim
  | none, some (Sum.inr (i2, j2, k2, m2)), eq => exact (hP2_ne_r i2 j2 k2 m2 eq.symm).elim
  | some (Sum.inl (i1, j1)), none, eq => exact (hP1_ne_r i1 j1 eq).elim
  | some (Sum.inl (i1, j1)), some (Sum.inl (i2, j2)), eq =>
    obtain ⟨rfl, rfl⟩ := hP1_inj i1 j1 i2 j2 eq; rfl
  | some (Sum.inl (i1, j1)), some (Sum.inr (i2, j2, k2, m2)), eq =>
    exact (hP2_ne_P1 i2 j2 k2 m2 i1 j1 eq.symm).elim
  | some (Sum.inr (i1, j1, k1, m1)), none, eq => exact (hP2_ne_r i1 j1 k1 m1 eq).elim
  | some (Sum.inr (i1, j1, k1, m1)), some (Sum.inl (i2, j2)), eq =>
    exact (hP2_ne_P1 i1 j1 k1 m1 i2 j2 eq).elim
  | some (Sum.inr (i1, j1, k1, m1)), some (Sum.inr (i2, j2, k2, m2)), eq =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hP2_inj i1 j1 k1 m1 i2 j2 k2 m2 eq; rfl

private lemma normalize_edge_tree {n : ℕ} (hn : 32 ≤ n)
    {R : Fin n → Fin n → Bool} (h : ValidInc n R)
    (x₀ x₁ z₀ : Fin n) (hx01 : x₀ ≠ x₁) (hx0z : R x₀ z₀ = true) (hx1z : R x₁ z₀ = true)
    (pstar : Option (Fin n))
    (hpstar : ∀ p, pstar = some p → exc R x₀ p ∧ exc R x₁ p) :
    ∃ σ τ : Equiv.Perm (Fin n),
      let R' := fun x z => R (σ x) (τ z)
      ValidInc n R' ∧ HasTree n R' ∧
      (∀ p, pstar = some p → ∀ l : Fin n, l.val < 8 → R' ⟨31, by omega⟩ l = false) := by
  classical
  -- Choose the 2 other lines on x₀ besides z₀: l24, l25
  obtain ⟨l24, l25, hl24_25, hl24_26, hl25_26, hx0_24, hx0_25⟩ :=
    two_others (h.rows x₀) hx0z
  let L0 (i : Fin 3) : Fin n := match i.val with | 0 => l24 | 1 => l25 | _ => z₀
  have hL0_inj : Function.Injective L0 := by
    intro a b e
    fin_cases a <;> fin_cases b <;> dsimp [L0] at e
    · rfl
    · exact (hl24_25 e).elim
    · exact (hl24_26 e).elim
    · exact (hl24_25 e.symm).elim
    · rfl
    · exact (hl25_26 e).elim
    · exact (hl24_26 e.symm).elim
    · exact (hl25_26 e.symm).elim
    · rfl
  have hL0_inc : ∀ i, R x₀ (L0 i) = true := by
    intro i; fin_cases i
    · exact hx0_24
    · exact hx0_25
    · exact hx0z
  -- Choose the 2 other points on l24, l25, and the 3rd point on z₀ besides x₀, x₁
  obtain ⟨p16, p17, hp16_17, hp16_20, hp17_20, h16_24, h17_24⟩ :=
    two_others (h.cols l24) hx0_24
  obtain ⟨p18, p19, hp18_19, hp18_20, hp19_20, h18_25, h19_25⟩ :=
    two_others (h.cols l25) hx0_25
  obtain ⟨p22, hp22_20, hp22_21, h22_26⟩ := h.exists_third_point hx01 hx0z hx1z
  let P1 (i : Fin 3) (j : Fin 2) : Fin n :=
    match i.val, j.val with
    | 0, 0 => p16 | 0, _ => p17
    | 1, 0 => p18 | 1, _ => p19
    | _, 0 => x₁  | _, _ => p22
  have hP1_ne : ∀ i j, P1 i j ≠ x₀ := by
    intro i j; fin_cases i <;> fin_cases j
    · exact hp16_20
    · exact hp17_20
    · exact hp18_20
    · exact hp19_20
    · exact hx01.symm
    · exact hp22_20
  have hP1_inj_j : ∀ i, P1 i 0 ≠ P1 i 1 := by
    intro i; fin_cases i
    · exact hp16_17
    · exact hp18_19
    · exact hp22_21.symm
  have hP1_inc : ∀ i j, R (P1 i j) (L0 i) = true := by
    intro i j; fin_cases i <;> fin_cases j
    · exact h16_24
    · exact h17_24
    · exact h18_25
    · exact h19_25
    · exact hx1z
    · exact h22_26
  -- For each P1 i j, pick 2 other lines L1 i j 0, L1 i j 1 besides L0 i
  have hL1_ex : ∀ i j, ∃ a b : Fin n, a ≠ b ∧ a ≠ L0 i ∧ b ≠ L0 i ∧
      R (P1 i j) a = true ∧ R (P1 i j) b = true :=
    fun i j => two_others (h.rows (P1 i j)) (hP1_inc i j)
  let L1a (i : Fin 3) (j : Fin 2) : Fin n := Classical.choose (hL1_ex i j)
  let L1b (i : Fin 3) (j : Fin 2) : Fin n := Classical.choose (Classical.choose_spec (hL1_ex i j))
  have hL1_spec (i : Fin 3) (j : Fin 2) :
      L1a i j ≠ L1b i j ∧ L1a i j ≠ L0 i ∧ L1b i j ≠ L0 i ∧
      R (P1 i j) (L1a i j) = true ∧ R (P1 i j) (L1b i j) = true :=
    Classical.choose_spec (Classical.choose_spec (hL1_ex i j))
  let L1 (i : Fin 3) (j : Fin 2) (k : Fin 2) : Fin n := match k.val with | 0 => L1a i j | _ => L1b i j
  have hL1_ne : ∀ i j k, L1 i j k ≠ L0 i := by
    intro i j k; fin_cases k
    · exact (hL1_spec i j).2.1
    · exact (hL1_spec i j).2.2.1
  have hL1_inj_k : ∀ i j, L1 i j 0 ≠ L1 i j 1 := fun i j => (hL1_spec i j).1
  have hL1_inc : ∀ i j k, R (P1 i j) (L1 i j k) = true := by
    intro i j k; fin_cases k
    · exact (hL1_spec i j).2.2.2.1
    · exact (hL1_spec i j).2.2.2.2
  -- For each L1 i j k, pick 2 other points P2 i j k 0, P2 i j k 1 besides P1 i j
  have hP2_ex : ∀ i j k, ∃ a b : Fin n, a ≠ b ∧ a ≠ P1 i j ∧ b ≠ P1 i j ∧
      R a (L1 i j k) = true ∧ R b (L1 i j k) = true :=
    fun i j k => two_others (h.cols (L1 i j k)) (hL1_inc i j k)
  let P2a (i : Fin 3) (j k : Fin 2) : Fin n := Classical.choose (hP2_ex i j k)
  let P2b (i : Fin 3) (j k : Fin 2) : Fin n :=
    Classical.choose (Classical.choose_spec (hP2_ex i j k))
  have hP2_spec (i : Fin 3) (j k : Fin 2) :
      P2a i j k ≠ P2b i j k ∧ P2a i j k ≠ P1 i j ∧ P2b i j k ≠ P1 i j ∧
      R (P2a i j k) (L1 i j k) = true ∧ R (P2b i j k) (L1 i j k) = true :=
    Classical.choose_spec (Classical.choose_spec (hP2_ex i j k))
  let P2 (i : Fin 3) (j k m : Fin 2) : Fin n := match m.val with | 0 => P2a i j k | _ => P2b i j k
  have hP2_ne : ∀ i j k m, P2 i j k m ≠ P1 i j := by
    intro i j k m; fin_cases m
    · exact (hP2_spec i j k).2.1
    · exact (hP2_spec i j k).2.2.1
  have hP2_inj_m : ∀ i j k, P2 i j k 0 ≠ P2 i j k 1 := fun i j k => (hP2_spec i j k).1
  have hP2_inc : ∀ i j k m, R (P2 i j k m) (L1 i j k) = true := by
    intro i j k m; fin_cases m
    · exact (hP2_spec i j k).2.2.2.1
    · exact (hP2_spec i j k).2.2.2.2
  -- For the 8 points P2 2 j k m (points 23..30), pick 2 other lines Bleaf j k m 0/1
  have hB_ex : ∀ j k m, ∃ a b : Fin n, a ≠ b ∧ a ≠ L1 2 j k ∧ b ≠ L1 2 j k ∧
      R (P2 2 j k m) a = true ∧ R (P2 2 j k m) b = true :=
    fun j k m => two_others (h.rows (P2 2 j k m)) (hP2_inc 2 j k m)
  let Ba (j k m : Fin 2) : Fin n := Classical.choose (hB_ex j k m)
  let Bb (j k m : Fin 2) : Fin n := Classical.choose (Classical.choose_spec (hB_ex j k m))
  have hB_spec (j k m : Fin 2) :
      Ba j k m ≠ Bb j k m ∧ Ba j k m ≠ L1 2 j k ∧ Bb j k m ≠ L1 2 j k ∧
      R (P2 2 j k m) (Ba j k m) = true ∧ R (P2 2 j k m) (Bb j k m) = true :=
    Classical.choose_spec (Classical.choose_spec (hB_ex j k m))
  let Bleaf (j k m t : Fin 2) : Fin n := match t.val with | 0 => Ba j k m | _ => Bb j k m
  have hB_ne : ∀ j k m t, Bleaf j k m t ≠ L1 2 j k := by
    intro j k m t; fin_cases t
    · exact (hB_spec j k m).2.1
    · exact (hB_spec j k m).2.2.1
  have hB_inj_t : ∀ j k m, Bleaf j k m 0 ≠ Bleaf j k m 1 := fun j k m => (hB_spec j k m).1
  have hB_inc : ∀ j k m t, R (P2 2 j k m) (Bleaf j k m t) = true := by
    intro j k m t; fin_cases t
    · exact (hB_spec j k m).2.2.2.1
    · exact (hB_spec j k m).2.2.2.2
  -- Point map on Fin 31
  let ptF : Option (Fin 3 × Fin 2 ⊕ Fin 3 × Fin 2 × Fin 2 × Fin 2) → Fin n
    | none => x₀
    | some (Sum.inl (i, j)) => P1 i j
    | some (Sum.inr (i, j, k, m)) => P2 i j k m
  have hptF_inj : Function.Injective ptF :=
    three_layer_injective h x₀ L0 hL0_inj hL0_inc P1 hP1_ne hP1_inj_j hP1_inc
      L1 hL1_ne hL1_inj_k hL1_inc P2 hP2_ne hP2_inj_m hP2_inc
  let pt31 : Fin 31 → Fin n := ptF ∘ ptIdx
  have hpt31_inj : Function.Injective pt31 := hptF_inj.comp ptIdx_injective
  -- Line map on Fin 31 via h.transpose rooted at z₀
  let Q0 (i : Fin 3) : Fin n := match i.val with | 0 => x₀ | 1 => x₁ | _ => p22
  have hQ0_inj : Function.Injective Q0 := by
    intro a b e
    fin_cases a <;> fin_cases b <;> dsimp [Q0] at e
    · rfl
    · exact (hx01 e).elim
    · exact (hp22_20 e.symm).elim
    · exact (hx01 e.symm).elim
    · rfl
    · exact (hp22_21 e.symm).elim
    · exact (hp22_20 e).elim
    · exact (hp22_21 e).elim
    · rfl
  have hQ0_inc : ∀ i, R (Q0 i) z₀ = true := by
    intro i; fin_cases i
    · exact hx0z
    · exact hx1z
    · exact h22_26
  let LL1 (i : Fin 3) (j : Fin 2) : Fin n :=
    match i.val with
    | 0 => match j.val with | 0 => l24 | _ => l25
    | 1 => L1 2 0 j
    | _ => L1 2 1 j
  have hLL1_ne : ∀ i j, LL1 i j ≠ z₀ := by
    intro i j; fin_cases i <;> fin_cases j
    · exact hl24_26
    · exact hl25_26
    · exact hL1_ne 2 0 0
    · exact hL1_ne 2 0 1
    · exact hL1_ne 2 1 0
    · exact hL1_ne 2 1 1
  have hLL1_inj_j : ∀ i, LL1 i 0 ≠ LL1 i 1 := by
    intro i; fin_cases i
    · exact hl24_25
    · exact hL1_inj_k 2 0
    · exact hL1_inj_k 2 1
  have hLL1_inc : ∀ i j, R (Q0 i) (LL1 i j) = true := by
    intro i j; fin_cases i <;> fin_cases j
    · exact hx0_24
    · exact hx0_25
    · exact hL1_inc 2 0 0
    · exact hL1_inc 2 0 1
    · exact hL1_inc 2 1 0
    · exact hL1_inc 2 1 1
  let QQ1 (i : Fin 3) (j k : Fin 2) : Fin n :=
    match i.val with
    | 0 => P1 ⟨j.val, by omega⟩ k
    | 1 => P2 2 0 j k
    | _ => P2 2 1 j k
  have hQQ1_ne : ∀ i j k, QQ1 i j k ≠ Q0 i := by
    intro i j k; fin_cases i
    · exact hP1_ne ⟨j.val, by omega⟩ k
    · exact hP2_ne 2 0 j k
    · exact hP2_ne 2 1 j k
  have hQQ1_inj_k : ∀ i j, QQ1 i j 0 ≠ QQ1 i j 1 := by
    intro i j; fin_cases i
    · exact hP1_inj_j ⟨j.val, by omega⟩
    · exact hP2_inj_m 2 0 j
    · exact hP2_inj_m 2 1 j
  have hQQ1_inc : ∀ i j k, R (QQ1 i j k) (LL1 i j) = true := by
    intro i j k; fin_cases i
    · fin_cases j
      · exact hP1_inc 0 k
      · exact hP1_inc 1 k
    · exact hP2_inc 2 0 j k
    · exact hP2_inc 2 1 j k
  let LL2 (i : Fin 3) (j k m : Fin 2) : Fin n :=
    match i.val with
    | 0 => L1 ⟨j.val, by omega⟩ k m
    | 1 => Bleaf 0 j k m
    | _ => Bleaf 1 j k m
  have hLL2_ne : ∀ i j k m, LL2 i j k m ≠ LL1 i j := by
    intro i j k m; fin_cases i
    · fin_cases j
      · exact hL1_ne 0 k m
      · exact hL1_ne 1 k m
    · exact hB_ne 0 j k m
    · exact hB_ne 1 j k m
  have hLL2_inj_m : ∀ i j k, LL2 i j k 0 ≠ LL2 i j k 1 := by
    intro i j k; fin_cases i
    · exact hL1_inj_k ⟨j.val, by omega⟩ k
    · exact hB_inj_t 0 j k
    · exact hB_inj_t 1 j k
  have hLL2_inc : ∀ i j k m, R (QQ1 i j k) (LL2 i j k m) = true := by
    intro i j k m; fin_cases i
    · exact hL1_inc ⟨j.val, by omega⟩ k m
    · exact hB_inc 0 j k m
    · exact hB_inc 1 j k m
  let lnF : Option (Fin 3 × Fin 2 ⊕ Fin 3 × Fin 2 × Fin 2 × Fin 2) → Fin n
    | none => z₀
    | some (Sum.inl (i, j)) => LL1 i j
    | some (Sum.inr (i, j, k, m)) => LL2 i j k m
  have hlnF_inj : Function.Injective lnF :=
    three_layer_injective h.transpose z₀ Q0 hQ0_inj hQ0_inc LL1 hLL1_ne hLL1_inj_j hLL1_inc
      QQ1 hQQ1_ne hQQ1_inj_k hQQ1_inc LL2 hLL2_ne hLL2_inj_m hLL2_inc
  let ln31 : Fin 31 → Fin n := lnF ∘ lnIdx
  have hln31_inj : Function.Injective ln31 := hlnF_inj.comp lnIdx_injective
  -- Evaluation helpers for pt31 and ln31
  have hpt_lt16 : ∀ v (hv : v < 16), pt31 ⟨v, by omega⟩ =
      P2 ⟨v / 8, by omega⟩ ⟨(v / 4) % 2, by omega⟩ ⟨(v / 2) % 2, by omega⟩ ⟨v % 2, by omega⟩ := by
    intro v hv; simp [pt31, ptF, ptIdx, hv]
  have hpt_16_19 : ∀ v (h1 : 16 ≤ v) (h2 : v < 20), pt31 ⟨v, by omega⟩ =
      P1 ⟨(v - 16) / 2, by omega⟩ ⟨(v - 16) % 2, by omega⟩ := by
    intro v h1 h2; simp [pt31, ptF, ptIdx, show ¬ (v < 16) by omega, h2]
  have hpt_23_30 : ∀ v (h1 : 23 ≤ v) (h2 : v < 31), pt31 ⟨v, by omega⟩ =
      P2 2 ⟨(v - 23) / 4, by omega⟩ ⟨((v - 23) / 2) % 2, by omega⟩ ⟨(v - 23) % 2, by omega⟩ := by
    intro v h1 h2
    simp [pt31, ptF, ptIdx, show ¬ (v < 16) by omega, show ¬ (v < 20) by omega,
      show v ≠ 20 by omega, show ¬ (v < 23) by omega]
  have hln_lt16 : ∀ v (hv : v < 16), ln31 ⟨v, by omega⟩ =
      Bleaf ⟨v / 8, by omega⟩ ⟨(v / 4) % 2, by omega⟩ ⟨(v / 2) % 2, by omega⟩ ⟨v % 2, by omega⟩ := by
    intro v hv
    simp only [ln31, Function.comp_apply, lnIdx, hv, ↓reduceDIte, lnF, LL2]
    by_cases h8 : v < 8
    · have hq0 : v / 8 = 0 := by omega
      have hq1 : 1 + v / 8 = 1 := by omega
      have hf0 : (⟨v / 8, by omega⟩ : Fin 2) = 0 := Fin.ext hq0
      rw [hq1, hf0]; rfl
    · have hq1 : v / 8 = 1 := by omega
      have hq2 : 1 + v / 8 = 2 := by omega
      have hf1 : (⟨v / 8, by omega⟩ : Fin 2) = 1 := Fin.ext hq1
      rw [hq2, hf1]; rfl
  have hln_16_23 : ∀ v (h1 : 16 ≤ v) (h2 : v < 24), ln31 ⟨v, by omega⟩ =
      L1 ⟨(v - 16) / 4, by omega⟩ ⟨((v - 16) / 2) % 2, by omega⟩ ⟨(v - 16) % 2, by omega⟩ := by
    intro v h1 h2
    simp [ln31, lnF, lnIdx, LL2, show ¬ (v < 16) by omega, h2]
  have hln_27_30 : ∀ v (h1 : 27 ≤ v) (h2 : v < 31), ln31 ⟨v, by omega⟩ =
      L1 2 ⟨(v - 27) / 2, by omega⟩ ⟨(v - 27) % 2, by omega⟩ := by
    intro v h1 h2
    simp only [ln31, Function.comp_apply, lnIdx, show ¬ (v < 16) by omega,
      show ¬ (v < 24) by omega, show ¬ (v < 26) by omega, show v ≠ 26 by omega,
      ↓reduceDIte, lnF, LL1]
    by_cases h29 : v < 29
    · have hq0 : (v - 27) / 2 = 0 := by omega
      have hq1 : 1 + (v - 27) / 2 = 1 := by omega
      have hf0 : (⟨(v - 27) / 2, by omega⟩ : Fin 2) = 0 := Fin.ext hq0
      rw [hq1, hf0]; rfl
    · have hq1 : (v - 27) / 2 = 1 := by omega
      have hq2 : 1 + (v - 27) / 2 = 2 := by omega
      have hf1 : (⟨(v - 27) / 2, by omega⟩ : Fin 2) = 1 := Fin.ext hq1
      rw [hq2, hf1]; rfl
  -- Build τ extending (i : Fin 31) ↦ ln31 i
  let embed31 (i : Fin 31) : Fin n := ⟨i.val, by omega⟩
  have hembed31_inj : Function.Injective embed31 := fun a b e =>
    Fin.ext (congrArg (Fin.val : Fin n → ℕ) e)
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair embed31 ln31 hembed31_inj hln31_inj
  -- Build σ extending pt31 (and mapping 31 ↦ p when pstar = some p)
  have hσ_ex : ∃ σ : Equiv.Perm (Fin n),
      (∀ i : Fin 31, σ (embed31 i) = pt31 i) ∧
      (∀ p, pstar = some p → σ ⟨31, by omega⟩ = p) := by
    cases hp : pstar with
    | none =>
      obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair embed31 pt31 hembed31_inj hpt31_inj
      exact ⟨σ, hσ, fun _ he => by cases he⟩
    | some p =>
      have hp_spec := hpstar p hp
      have hp_not_tree : ∀ i : Fin 31, pt31 i ≠ p := by
        intro i eq
        have hreach : pt31 i = x₀ ∨ linked R x₀ (pt31 i) ∨
            ∃ w, linked R x₀ w ∧ linked R w (pt31 i) := by
          dsimp only [pt31, Function.comp_apply]
          cases hidx : ptIdx i with
          | none => exact Or.inl rfl
          | some s =>
            cases s with
            | inl ab =>
              rcases ab with ⟨a, b⟩
              exact Or.inr (Or.inl ⟨(hP1_ne a b).symm, L0 a, hL0_inc a, hP1_inc a b⟩)
            | inr abcd =>
              rcases abcd with ⟨a, b, c, d⟩
              exact Or.inr (Or.inr ⟨P1 a b,
                ⟨(hP1_ne a b).symm, L0 a, hL0_inc a, hP1_inc a b⟩,
                ⟨(hP2_ne a b c d).symm, L1 a b c, hL1_inc a b c, hP2_inc a b c d⟩⟩)
        rw [eq] at hreach
        rcases hreach with h0 | h1 | ⟨w, hw1, hw2⟩
        · exact hp_spec.1.1 h0.symm
        · exact hp_spec.1.2.1 h1
        · exact hp_spec.1.2.2 w ⟨hw1, hw2⟩
      let embed32 (i : Fin 32) : Fin n := ⟨i.val, by omega⟩
      have hembed32_inj : Function.Injective embed32 := fun a b e =>
        Fin.ext (congrArg (Fin.val : Fin n → ℕ) e)
      let pt32 (i : Fin 32) : Fin n :=
        if hi : i.val < 31 then pt31 ⟨i.val, hi⟩ else p
      have hpt32_inj : Function.Injective pt32 := by
        intro a b e
        dsimp [pt32] at e
        split_ifs at e with ha hb hb
        · exact Fin.ext (congrArg (Fin.val : Fin 31 → ℕ) (hpt31_inj e))
        · exact (hp_not_tree ⟨a.val, ha⟩ e).elim
        · exact (hp_not_tree ⟨b.val, hb⟩ e.symm).elim
        · exact Fin.ext (by omega)
      obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair embed32 pt32 hembed32_inj hpt32_inj
      refine ⟨σ, fun i => ?_, fun q hq => ?_⟩
      · have h1 := hσ ⟨i.val, by omega⟩
        simpa [embed32, embed31, pt32, i.isLt] using h1
      · cases hq
        have h1 := hσ ⟨31, by omega⟩
        simpa [embed32, pt32] using h1
  obtain ⟨σ, hσ, hσ31⟩ := hσ_ex
  refine ⟨σ, τ, h.perm σ τ, ?_, ?_⟩
  · -- Verify HasTree n (fun x z => R (σ x) (τ z))
    intro x z hte
    obtain ⟨hx31, hz31⟩ := treeEdge_lt_31 hte
    have hσx : σ x = pt31 ⟨x.val, hx31⟩ := by
      have hxe : embed31 ⟨x.val, hx31⟩ = x := Fin.ext rfl
      exact (congrArg σ hxe.symm).trans (hσ ⟨x.val, hx31⟩)
    have hτz : τ z = ln31 ⟨z.val, hz31⟩ := by
      have hze : embed31 ⟨z.val, hz31⟩ = z := Fin.ext rfl
      exact (congrArg τ hze.symm).trans (hτ ⟨z.val, hz31⟩)
    change R (σ x) (τ z) = true
    rw [hσx, hτz]
    rcases treeEdge_cases hte with
      ⟨hx, hz | hz | hz⟩ | ⟨hx | hx, hz⟩ | ⟨hx | hx, hz⟩ |
      ⟨⟨hx1, hx2⟩, hz | hz⟩ | ⟨hx, hz⟩ | ⟨hx | hx, hz⟩ | ⟨hx, hz | hz⟩ | ⟨hx, hz | hz⟩ |
      ⟨⟨hx1, hx2⟩, hz⟩ | ⟨hz, hx⟩
    · rw [show (⟨x.val, hx31⟩ : Fin 31) = ⟨20, by omega⟩ from Fin.ext hx,
          show (⟨z.val, hz31⟩ : Fin 31) = ⟨26, by omega⟩ from Fin.ext hz]; exact hx0z
    · rw [show (⟨x.val, hx31⟩ : Fin 31) = ⟨20, by omega⟩ from Fin.ext hx,
          show (⟨z.val, hz31⟩ : Fin 31) = ⟨24, by omega⟩ from Fin.ext hz]; exact hx0_24
    · rw [show (⟨x.val, hx31⟩ : Fin 31) = ⟨20, by omega⟩ from Fin.ext hx,
          show (⟨z.val, hz31⟩ : Fin 31) = ⟨25, by omega⟩ from Fin.ext hz]; exact hx0_25
    · rw [show (⟨x.val, hx31⟩ : Fin 31) = ⟨16, by omega⟩ from Fin.ext hx,
          show (⟨z.val, hz31⟩ : Fin 31) = ⟨24, by omega⟩ from Fin.ext hz,
          show pt31 ⟨16, by omega⟩ = p16 by simp [pt31, ptF, ptIdx, P1]]; exact h16_24
    · rw [show (⟨x.val, hx31⟩ : Fin 31) = ⟨17, by omega⟩ from Fin.ext hx,
          show (⟨z.val, hz31⟩ : Fin 31) = ⟨24, by omega⟩ from Fin.ext hz,
          show pt31 ⟨17, by omega⟩ = p17 by simp [pt31, ptF, ptIdx, P1]]; exact h17_24
    · rw [show (⟨x.val, hx31⟩ : Fin 31) = ⟨18, by omega⟩ from Fin.ext hx,
          show (⟨z.val, hz31⟩ : Fin 31) = ⟨25, by omega⟩ from Fin.ext hz,
          show pt31 ⟨18, by omega⟩ = p18 by simp [pt31, ptF, ptIdx, P1]]; exact h18_25
    · rw [show (⟨x.val, hx31⟩ : Fin 31) = ⟨19, by omega⟩ from Fin.ext hx,
          show (⟨z.val, hz31⟩ : Fin 31) = ⟨25, by omega⟩ from Fin.ext hz,
          show pt31 ⟨19, by omega⟩ = p19 by simp [pt31, ptF, ptIdx, P1]]; exact h19_25
    · rw [hpt_16_19 x.val hx1 hx2, hln_16_23 z.val (by omega) (by omega),
          show (⟨(z.val - 16) / 4, by omega⟩ : Fin 3) = ⟨(x.val - 16) / 2, by omega⟩ from
            Fin.ext (show (z.val - 16) / 4 = (x.val - 16) / 2 by omega),
          show (⟨((z.val - 16) / 2) % 2, by omega⟩ : Fin 2) = ⟨(x.val - 16) % 2, by omega⟩ from
            Fin.ext (show ((z.val - 16) / 2) % 2 = (x.val - 16) % 2 by omega)]
      exact hL1_inc _ _ _
    · rw [hpt_16_19 x.val hx1 hx2, hln_16_23 z.val (by omega) (by omega),
          show (⟨(z.val - 16) / 4, by omega⟩ : Fin 3) = ⟨(x.val - 16) / 2, by omega⟩ from
            Fin.ext (show (z.val - 16) / 4 = (x.val - 16) / 2 by omega),
          show (⟨((z.val - 16) / 2) % 2, by omega⟩ : Fin 2) = ⟨(x.val - 16) % 2, by omega⟩ from
            Fin.ext (show ((z.val - 16) / 2) % 2 = (x.val - 16) % 2 by omega)]
      exact hL1_inc _ _ _
    · rw [hpt_lt16 x.val hx, hln_16_23 z.val (by omega) (by omega),
          show (⟨(z.val - 16) / 4, by omega⟩ : Fin 3) = ⟨x.val / 8, by omega⟩ from
            Fin.ext (show (z.val - 16) / 4 = x.val / 8 by omega),
          show (⟨((z.val - 16) / 2) % 2, by omega⟩ : Fin 2) = ⟨(x.val / 4) % 2, by omega⟩ from
            Fin.ext (show ((z.val - 16) / 2) % 2 = (x.val / 4) % 2 by omega),
          show (⟨(z.val - 16) % 2, by omega⟩ : Fin 2) = ⟨(x.val / 2) % 2, by omega⟩ from
            Fin.ext (show (z.val - 16) % 2 = (x.val / 2) % 2 by omega)]
      exact hP2_inc _ _ _ _
    · rw [show (⟨x.val, hx31⟩ : Fin 31) = ⟨21, by omega⟩ from Fin.ext hx,
          show (⟨z.val, hz31⟩ : Fin 31) = ⟨26, by omega⟩ from Fin.ext hz]; exact hx1z
    · rw [show (⟨x.val, hx31⟩ : Fin 31) = ⟨22, by omega⟩ from Fin.ext hx,
          show (⟨z.val, hz31⟩ : Fin 31) = ⟨26, by omega⟩ from Fin.ext hz]; exact h22_26
    · rw [show (⟨x.val, hx31⟩ : Fin 31) = ⟨21, by omega⟩ from Fin.ext hx,
          show (⟨z.val, hz31⟩ : Fin 31) = ⟨27, by omega⟩ from Fin.ext hz,
          show ln31 ⟨27, by omega⟩ = L1 2 0 0 by simp [ln31, lnF, lnIdx, LL1]]; exact hL1_inc 2 0 0
    · rw [show (⟨x.val, hx31⟩ : Fin 31) = ⟨21, by omega⟩ from Fin.ext hx,
          show (⟨z.val, hz31⟩ : Fin 31) = ⟨28, by omega⟩ from Fin.ext hz,
          show ln31 ⟨28, by omega⟩ = L1 2 0 1 by simp [ln31, lnF, lnIdx, LL1]]; exact hL1_inc 2 0 1
    · rw [show (⟨x.val, hx31⟩ : Fin 31) = ⟨22, by omega⟩ from Fin.ext hx,
          show (⟨z.val, hz31⟩ : Fin 31) = ⟨29, by omega⟩ from Fin.ext hz,
          show ln31 ⟨29, by omega⟩ = L1 2 1 0 by simp [ln31, lnF, lnIdx, LL1]]; exact hL1_inc 2 1 0
    · rw [show (⟨x.val, hx31⟩ : Fin 31) = ⟨22, by omega⟩ from Fin.ext hx,
          show (⟨z.val, hz31⟩ : Fin 31) = ⟨30, by omega⟩ from Fin.ext hz,
          show ln31 ⟨30, by omega⟩ = L1 2 1 1 by simp [ln31, lnF, lnIdx, LL1]]; exact hL1_inc 2 1 1
    · rw [hpt_23_30 x.val hx1 hx2, hln_27_30 z.val (by omega) (by omega),
          show (⟨(z.val - 27) / 2, by omega⟩ : Fin 2) = ⟨(x.val - 23) / 4, by omega⟩ from
            Fin.ext (show (z.val - 27) / 2 = (x.val - 23) / 4 by omega),
          show (⟨(z.val - 27) % 2, by omega⟩ : Fin 2) = ⟨((x.val - 23) / 2) % 2, by omega⟩ from
            Fin.ext (show (z.val - 27) % 2 = ((x.val - 23) / 2) % 2 by omega)]
      exact hP2_inc 2 _ _ _
    · rw [hpt_23_30 x.val (by omega) (by omega), hln_lt16 z.val hz,
          show (⟨(x.val - 23) / 4, by omega⟩ : Fin 2) = ⟨z.val / 8, by omega⟩ from
            Fin.ext (show (x.val - 23) / 4 = z.val / 8 by omega),
          show (⟨((x.val - 23) / 2) % 2, by omega⟩ : Fin 2) = ⟨(z.val / 4) % 2, by omega⟩ from
            Fin.ext (show ((x.val - 23) / 2) % 2 = (z.val / 4) % 2 by omega),
          show (⟨(x.val - 23) % 2, by omega⟩ : Fin 2) = ⟨(z.val / 2) % 2, by omega⟩ from
            Fin.ext (show (x.val - 23) % 2 = (z.val / 2) % 2 by omega)]
      exact hB_inc _ _ _ _
  · -- When pstar = some p, point 31 = p has no edge to B0 = {0..7}
    intro p hp l hl8
    have hsp : σ ⟨31, by omega⟩ = p := hσ31 p hp
    have hexc1 : exc R x₁ p := (hpstar p hp).2
    change R (σ ⟨31, by omega⟩) (τ l) = false
    cases hinc : R (σ ⟨31, by omega⟩) (τ l)
    · rfl
    · exfalso
      rw [hsp] at hinc
      have hl31 : l.val < 31 := by omega
      have hτl : τ l = ln31 ⟨l.val, hl31⟩ := by
        have hle : embed31 ⟨l.val, hl31⟩ = l := Fin.ext rfl
        exact (congrArg τ hle.symm).trans (hτ ⟨l.val, hl31⟩)
      rw [hτl] at hinc
      let w : Fin n := pt31 ⟨23 + l.val / 2, by omega⟩
      let par : Fin n := ln31 ⟨27 + l.val / 4, by omega⟩
      have hw_ne_x1 : x₁ ≠ w := by
        have h21 : pt31 ⟨21, by omega⟩ = x₁ := rfl
        rw [← h21]
        intro e
        have hfe := congrArg Fin.val (hpt31_inj e)
        dsimp at hfe
        omega
      have hw_eq : w = P2 2 0 ⟨l.val / 4, by omega⟩ ⟨(l.val / 2) % 2, by omega⟩ := by
        dsimp [w]
        rw [hpt_23_30 (23 + l.val / 2) (by omega) (by omega),
            show (⟨(23 + l.val / 2 - 23) / 4, by omega⟩ : Fin 2) = 0 from
              Fin.ext (show (23 + l.val / 2 - 23) / 4 = 0 by omega),
            show (⟨((23 + l.val / 2 - 23) / 2) % 2, by omega⟩ : Fin 2) = ⟨l.val / 4, by omega⟩ from
              Fin.ext (show ((23 + l.val / 2 - 23) / 2) % 2 = l.val / 4 by omega),
            show (⟨(23 + l.val / 2 - 23) % 2, by omega⟩ : Fin 2) = ⟨(l.val / 2) % 2, by omega⟩ from
              Fin.ext (show (23 + l.val / 2 - 23) % 2 = (l.val / 2) % 2 by omega)]
      have hpar_eq : par = L1 2 0 ⟨l.val / 4, by omega⟩ := by
        dsimp [par]
        rw [hln_27_30 (27 + l.val / 4) (by omega) (by omega),
            show (⟨(27 + l.val / 4 - 27) / 2, by omega⟩ : Fin 2) = 0 from
              Fin.ext (show (27 + l.val / 4 - 27) / 2 = 0 by omega),
            show (⟨(27 + l.val / 4 - 27) % 2, by omega⟩ : Fin 2) = ⟨l.val / 4, by omega⟩ from
              Fin.ext (show (27 + l.val / 4 - 27) % 2 = l.val / 4 by omega)]
      have hl_eq : ln31 ⟨l.val, hl31⟩ = Bleaf 0 ⟨l.val / 4, by omega⟩
          ⟨(l.val / 2) % 2, by omega⟩ ⟨l.val % 2, by omega⟩ := by
        rw [hln_lt16 l.val (by omega),
            show (⟨l.val / 8, by omega⟩ : Fin 2) = 0 from
              Fin.ext (show l.val / 8 = 0 by omega),
            show (⟨(l.val / 4) % 2, by omega⟩ : Fin 2) = ⟨l.val / 4, by omega⟩ from
              Fin.ext (show (l.val / 4) % 2 = l.val / 4 by omega)]
      have hw_on_par : R w par = true := by rw [hw_eq, hpar_eq]; exact hP2_inc 2 0 _ _
      have hx1_on_par : R x₁ par = true := by rw [hpar_eq]; exact hL1_inc 2 0 _
      have hw_on_l : R w (ln31 ⟨l.val, hl31⟩) = true := by rw [hw_eq, hl_eq]; exact hB_inc 0 _ _ _
      have hw_ne_p : w ≠ p := by
        intro e
        exact hexc1.2.1 ⟨hexc1.1, par, hx1_on_par, e ▸ hw_on_par⟩
      exact hexc1.2.2 w
        ⟨⟨hw_ne_x1, par, hx1_on_par, hw_on_par⟩,
         ⟨hw_ne_p, ln31 ⟨l.val, hl31⟩, hw_on_l, hinc⟩⟩

/- ### Section 4: Saturation, half-bounds, and tree duality -/

private def treeLinePts (l : ℕ) : ℕ × ℕ × ℕ :=
  if l < 24 then (16 + (l - 16) / 2, 2 * (l - 16), 2 * (l - 16) + 1)
  else if l = 24 then (20, 16, 17)
  else if l = 25 then (20, 18, 19)
  else if l = 26 then (20, 21, 22)
  else if l = 27 then (21, 23, 24)
  else if l = 28 then (21, 25, 26)
  else if l = 29 then (22, 27, 28)
  else (22, 29, 30)

private lemma treeLinePts_spec (l : Fin 31) (hl : 16 ≤ l.val) :
    let t := treeLinePts l.val
    t.1 < 31 ∧ t.2.1 < 31 ∧ t.2.2 < 31 ∧
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
    treeEdge t.1 l.val = true ∧ treeEdge t.2.1 l.val = true ∧ treeEdge t.2.2 l.val = true := by
  revert l hl
  decide

private def treePtLines (p : ℕ) : ℕ × ℕ × ℕ :=
  if p < 20 then (24 + (p - 16) / 2, 16 + 2 * (p - 16), 17 + 2 * (p - 16))
  else if p = 20 then (24, 25, 26)
  else if p = 21 then (26, 27, 28)
  else if p = 22 then (26, 29, 30)
  else (27 + (p - 23) / 2, 2 * (p - 23), 2 * (p - 23) + 1)

private lemma treePtLines_spec (p : Fin 31) (hp : 16 ≤ p.val) :
    let t := treePtLines p.val
    t.1 < 31 ∧ t.2.1 < 31 ∧ t.2.2 < 31 ∧
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
    treeEdge p.val t.1 = true ∧ treeEdge p.val t.2.1 = true ∧ treeEdge p.val t.2.2 = true := by
  revert p hp
  decide

private lemma internal_line_full {n : ℕ} (hn : 32 ≤ n)
    {R : Fin n → Fin n → Bool} (h : ValidInc n R) (ht : HasTree n R)
    {p l : Fin n} (hl1 : 16 ≤ l.val) (hl2 : l.val < 31) (hinc : R p l = true) :
    treeEdge p.val l.val = true := by
  have hsp := treeLinePts_spec ⟨l.val, hl2⟩ hl1
  dsimp only at hsp
  let a' : Fin n := ⟨(treeLinePts l.val).1, lt_of_lt_of_le hsp.1 (by omega)⟩
  let b' : Fin n := ⟨(treeLinePts l.val).2.1, lt_of_lt_of_le hsp.2.1 (by omega)⟩
  let c' : Fin n := ⟨(treeLinePts l.val).2.2, lt_of_lt_of_le hsp.2.2.1 (by omega)⟩
  have hab' : a' ≠ b' := fun e => hsp.2.2.2.1 (congrArg Fin.val e)
  have hac' : a' ≠ c' := fun e => hsp.2.2.2.2.1 (congrArg Fin.val e)
  have hbc' : b' ≠ c' := fun e => hsp.2.2.2.2.2.1 (congrArg Fin.val e)
  let s : Finset (Fin n) := {a', b', c'}
  have hsub : s ⊆ univ.filter (fun x => R x l = true) := by
    intro x hx
    simp only [s, mem_insert, mem_singleton] at hx
    simp only [mem_filter, mem_univ, true_and]
    rcases hx with rfl | rfl | rfl
    · exact ht a' l hsp.2.2.2.2.2.2.1
    · exact ht b' l hsp.2.2.2.2.2.2.2.1
    · exact ht c' l hsp.2.2.2.2.2.2.2.2
  have hcard : s.card = 3 := by
    dsimp [s]
    rw [Finset.card_insert_of_notMem (by simp [hab', hac']),
      Finset.card_insert_of_notMem (by simp [hbc']), Finset.card_singleton]
  have heq : s = univ.filter (fun x => R x l = true) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard, h.cols l])
  have hp : p ∈ s := by rw [heq]; exact mem_filter.mpr ⟨mem_univ _, hinc⟩
  simp only [s, mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact hsp.2.2.2.2.2.2.1
  · exact hsp.2.2.2.2.2.2.2.1
  · exact hsp.2.2.2.2.2.2.2.2

private lemma internal_point_full {n : ℕ} (hn : 32 ≤ n)
    {R : Fin n → Fin n → Bool} (h : ValidInc n R) (ht : HasTree n R)
    {p l : Fin n} (hp1 : 16 ≤ p.val) (hp2 : p.val < 31) (hinc : R p l = true) :
    treeEdge p.val l.val = true := by
  have hsp := treePtLines_spec ⟨p.val, hp2⟩ hp1
  dsimp only at hsp
  let a' : Fin n := ⟨(treePtLines p.val).1, lt_of_lt_of_le hsp.1 (by omega)⟩
  let b' : Fin n := ⟨(treePtLines p.val).2.1, lt_of_lt_of_le hsp.2.1 (by omega)⟩
  let c' : Fin n := ⟨(treePtLines p.val).2.2, lt_of_lt_of_le hsp.2.2.1 (by omega)⟩
  have hab' : a' ≠ b' := fun e => hsp.2.2.2.1 (congrArg Fin.val e)
  have hac' : a' ≠ c' := fun e => hsp.2.2.2.2.1 (congrArg Fin.val e)
  have hbc' : b' ≠ c' := fun e => hsp.2.2.2.2.2.1 (congrArg Fin.val e)
  let s : Finset (Fin n) := {a', b', c'}
  have hsub : s ⊆ univ.filter (fun z => R p z = true) := by
    intro z hz
    simp only [s, mem_insert, mem_singleton] at hz
    simp only [mem_filter, mem_univ, true_and]
    rcases hz with rfl | rfl | rfl
    · exact ht p a' hsp.2.2.2.2.2.2.1
    · exact ht p b' hsp.2.2.2.2.2.2.2.1
    · exact ht p c' hsp.2.2.2.2.2.2.2.2
  have hcard : s.card = 3 := by
    dsimp [s]
    rw [Finset.card_insert_of_notMem (by simp [hab', hac']),
      Finset.card_insert_of_notMem (by simp [hbc']), Finset.card_singleton]
  have heq : s = univ.filter (fun z => R p z = true) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard, h.rows p])
  have hl : l ∈ s := by rw [heq]; exact mem_filter.mpr ⟨mem_univ _, hinc⟩
  simp only [s, mem_insert, mem_singleton] at hl
  rcases hl with rfl | rfl | rfl
  · exact hsp.2.2.2.2.2.2.1
  · exact hsp.2.2.2.2.2.2.2.1
  · exact hsp.2.2.2.2.2.2.2.2

private lemma half_bound_L {n : ℕ} (hn : 32 ≤ n)
    {R : Fin n → Fin n → Bool} (h : ValidInc n R) (ht : HasTree n R)
    {p l1 l2 : Fin n} (hp : p.val < 16 ∨ 31 ≤ p.val)
    (hl1 : l1.val < 16) (hl2 : l2.val < 16) (hsame : l1.val / 8 = l2.val / 8)
    (h1 : R p l1 = true) (h2 : R p l2 = true) : l1 = l2 := by
  by_contra hne
  let q1 : Fin n := ⟨23 + l1.val / 2, by omega⟩
  let q2 : Fin n := ⟨23 + l2.val / 2, by omega⟩
  let m1 : Fin n := ⟨27 + l1.val / 4, by omega⟩
  let m2 : Fin n := ⟨27 + l2.val / 4, by omega⟩
  let r0 : Fin n := ⟨21 + l1.val / 8, by omega⟩
  have hq1l1 : R q1 l1 = true := ht q1 l1 (by unfold treeEdge; simp [q1, hl1])
  have hq2l2 : R q2 l2 = true := ht q2 l2 (by unfold treeEdge; simp [q2, hl2])
  have hq1m1 : R q1 m1 = true := ht q1 m1 (by
    unfold treeEdge
    have h1' : 23 ≤ q1.val ∧ q1.val < 31 := by dsimp [q1]; omega
    have h2' : m1.val = 27 + (q1.val - 23) / 2 := by dsimp [q1, m1]; omega
    simp [h1', h2'])
  have hq2m2 : R q2 m2 = true := ht q2 m2 (by
    unfold treeEdge
    have h1' : 23 ≤ q2.val ∧ q2.val < 31 := by dsimp [q2]; omega
    have h2' : m2.val = 27 + (q2.val - 23) / 2 := by dsimp [q2, m2]; omega
    simp [h1', h2'])
  have hr0m1 : R r0 m1 = true := ht r0 m1 (by
    unfold treeEdge
    have hr : (r0.val = 21 ∧ (m1.val = 27 ∨ m1.val = 28)) ∨
        (r0.val = 22 ∧ (m1.val = 29 ∨ m1.val = 30)) := by dsimp [r0, m1]; omega
    rcases hr with ⟨h1', h2' | h2'⟩ | ⟨h1', h2' | h2'⟩ <;> simp [h1', h2'])
  have hr0m2 : R r0 m2 = true := ht r0 m2 (by
    unfold treeEdge
    have hr : (r0.val = 21 ∧ (m2.val = 27 ∨ m2.val = 28)) ∨
        (r0.val = 22 ∧ (m2.val = 29 ∨ m2.val = 30)) := by dsimp [r0, m2]; omega
    rcases hr with ⟨h1', h2' | h2'⟩ | ⟨h1', h2' | h2'⟩ <;> simp [h1', h2'])
  have hpq1 : p ≠ q1 := fun e => by have := congrArg Fin.val e; dsimp [q1] at this; omega
  have hpq2 : p ≠ q2 := fun e => by have := congrArg Fin.val e; dsimp [q2] at this; omega
  have hpr0 : p ≠ r0 := fun e => by have := congrArg Fin.val e; dsimp [r0] at this; omega
  have hq1r0 : q1 ≠ r0 := fun e => by have := congrArg Fin.val e; dsimp [q1, r0] at this; omega
  have hq2r0 : q2 ≠ r0 := fun e => by have := congrArg Fin.val e; dsimp [q2, r0] at this; omega
  by_cases hq : q1 = q2
  · exact h.no_4cycle hpq1 hne h1 hq1l1 h2 (hq.symm ▸ hq2l2)
  · by_cases hm : m1 = m2
    · have hl1m1 : l1 ≠ m1 := fun e => by have := congrArg Fin.val e; dsimp [m1] at this; omega
      exact h.no_6cycle hpq1 hpq2 hq hl1m1 h1 hq1l1 hq1m1 (hm.symm ▸ hq2m2) hq2l2 h2
    · exact h.no_8cycle hpr0 hpq1 hq1r0.symm hpq2 hq2r0.symm hq
        h1 hq1l1 hq1m1 hr0m1 hr0m2 hq2m2 hq2l2 h2

private def dualPVal (x : ℕ) : ℕ :=
  if x < 16 ∨ 31 ≤ x then x
  else if x = 20 then 26
  else if x ≤ 19 then x + 11
  else if x ≤ 22 then x + 3
  else x - 7

private def dualLVal (z : ℕ) : ℕ :=
  if z < 16 ∨ 31 ≤ z then z
  else if z = 26 then 20
  else if z ≤ 23 then z + 7
  else if z ≤ 25 then z - 3
  else z - 11

private def dualPEquiv (n : ℕ) (hn : 32 ≤ n) : Equiv.Perm (Fin n) where
  toFun x := ⟨dualPVal x.val, by dsimp [dualPVal]; split_ifs <;> omega⟩
  invFun z := ⟨dualLVal z.val, by dsimp [dualLVal]; split_ifs <;> omega⟩
  left_inv x := by
    apply Fin.ext
    dsimp [dualPVal, dualLVal]
    split_ifs <;> omega
  right_inv z := by
    apply Fin.ext
    dsimp [dualPVal, dualLVal]
    split_ifs <;> omega

private lemma dualPEquiv_fix {n : ℕ} (hn : 32 ≤ n) (x : Fin n) (hx : x.val < 16 ∨ 31 ≤ x.val) :
    dualPEquiv n hn x = x := by
  apply Fin.ext
  change dualPVal x.val = x.val
  unfold dualPVal
  exact if_pos hx

private lemma dualPEquiv_symm_fix {n : ℕ} (hn : 32 ≤ n) (z : Fin n) (hz : z.val < 16 ∨ 31 ≤ z.val) :
    (dualPEquiv n hn).symm z = z := by
  apply Fin.ext
  change dualLVal z.val = z.val
  unfold dualLVal
  exact if_pos hz

private lemma dual_treeEdge (x z : Fin 31) :
    treeEdge (dualLVal z.val) (dualPVal x.val) = treeEdge x.val z.val := by
  revert x z
  decide

private lemma ValidInc.dual_tree {n : ℕ} (hn : 32 ≤ n)
    {R : Fin n → Fin n → Bool} (h : ValidInc n R) (ht : HasTree n R) :
    let d := dualPEquiv n hn
    let R' := fun x z => R (d.symm z) (d x)
    ValidInc n R' ∧ HasTree n R' := by
  let d := dualPEquiv n hn
  refine ⟨(h.transpose).perm d d.symm, ?_⟩
  intro x z hte
  obtain ⟨hx31, hz31⟩ := treeEdge_lt_31 hte
  apply ht (d.symm z) (d x)
  exact (dual_treeEdge ⟨x.val, hx31⟩ ⟨z.val, hz31⟩).trans hte

private lemma half_bound_P {n : ℕ} (hn : 32 ≤ n)
    {R : Fin n → Fin n → Bool} (h : ValidInc n R) (ht : HasTree n R)
    {l p1 p2 : Fin n} (hl : l.val < 16 ∨ 31 ≤ l.val)
    (hp1 : p1.val < 16) (hp2 : p2.val < 16) (hsame : p1.val / 8 = p2.val / 8)
    (h1 : R p1 l = true) (h2 : R p2 l = true) : p1 = p2 := by
  obtain ⟨hdv, hdt⟩ := h.dual_tree hn ht
  have hdl := dualPEquiv_fix hn l hl
  have hdp1 := dualPEquiv_symm_fix hn p1 (Or.inl hp1)
  have hdp2 := dualPEquiv_symm_fix hn p2 (Or.inl hp2)
  exact half_bound_L hn hdv hdt hl hp1 hp2 hsame
    (by rw [hdp1, hdl]; exact h1) (by rw [hdp2, hdl]; exact h2)

/- ### Section 5: Computable bit-packed certificate checker -/

private def actVert (i : ℕ) : ℕ := if i < 16 then i else i + 15
private def rowMask (n mat u : ℕ) : ℕ := (mat >>> (n * u)) % (2 ^ n)
private def setBit2 (n mat u v : ℕ) : ℕ := mat ||| (1 <<< (n * u + v))
private def bitDiff (a b : ℕ) : ℕ := a &&& (a ^^^ b)

/-- O(1) lowest-set-bit index for `0 < bits < 2^36` via mod-37 lookup table (`ord_37(2) = 36`). -/
private def ctzTable37 : ℕ :=
  0x124c850524e56218c29d3df5998d11c43612dc79840381b5c2681000

private def ctz34 (bits : ℕ) : ℕ :=
  let p := bits - (bits &&& (bits - 1))
  (ctzTable37 >>> (6 * (p % 37))) % 64

private def popLe3 (b : ℕ) : ℕ :=
  if b = 0 then 0 else
    let b1 := b &&& (b - 1)
    if b1 = 0 then 1 else
      let b2 := b1 &&& (b1 - 1)
      if b2 = 0 then 2 else 3

private def stepMask (n mat : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, bits =>
    if bits = 0 then 0
    else
      let u := ctz34 bits
      let rest := stepMask n mat fuel (bits &&& (bits - 1))
      if u < n then
        if bits.testBit u then rowMask n mat u ||| rest
        else rest
      else rest

private def distForb (n mat1 mat2 v : ℕ) : ℕ :=
  let s1 := rowMask n mat1 v
  let v0 := 1 <<< v
  let s2 := bitDiff (stepMask n mat2 n s1) v0
  let s3 := bitDiff (stepMask n mat1 n s2) s1
  let s4 := bitDiff (stepMask n mat2 n s3) (s2 ||| v0)
  let s5 := bitDiff (stepMask n mat1 n s4) (s1 ||| s3)
  let s6 := bitDiff (stepMask n mat2 n s5) (s2 ||| s4 ||| v0)
  let s7 := stepMask n mat1 n s6
  s1 ||| s3 ||| s5 ||| s7

private def buildCand (n mat2 bad : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 =>
    let rest := buildCand n mat2 bad i
    let u := actVert i
    if bad.testBit u then rest
    else if popLe3 (rowMask n mat2 u) < 3 then rest ||| (1 <<< u)
    else rest

private def checkDeadSide (n mat1 mat2 forb1 v : ℕ) : Bool :=
  if v < n then
    if v < 16 ∨ 31 ≤ v then
      let rv := rowMask n mat1 v
      let dv := popLe3 rv
      let bad := rv ||| rowMask n forb1 v ||| distForb n mat1 mat2 v
      let cand := buildCand n mat2 bad (n - 15)
      let m0 := if (cand &&& 255) = 0 then 0 else 1
      let m1 := if (cand &&& 65280) = 0 then 0 else 1
      let mE := popLe3 (cand >>> 31)
      decide (dv + m0 + m1 + mE < 3)
    else false
  else false

private def checkBlockL (n adjL forbL f0 base : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 =>
    let u := base + j
    (rowMask n adjL u == (1 <<< (23 + u / 2))) &&
    (rowMask n forbL u == f0) &&
    checkBlockL n adjL forbL f0 base j

private def checkBlockP (n adjP forbP f0 base : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 =>
    let u := base + j
    (rowMask n adjP u == (1 <<< (16 + u / 2))) &&
    (rowMask n forbP u == f0) &&
    checkBlockP n adjP forbP f0 base j

private def checkSym (n adjP adjL forbP forbL p l sym : ℕ) : Bool :=
  if sym = 0 then true
  else if sym ≤ 4 then
    if l < 16 then
      let sz := 1 <<< sym
      let base := (l >>> sym) <<< sym
      checkBlockL n adjL forbL (rowMask n forbL l) base sz
    else false
  else if sym ≤ 8 then
    let s := sym - 4
    if p < 16 then
      let sz := 1 <<< s
      let base := (p >>> s) <<< s
      checkBlockP n adjP forbP (rowMask n forbP p) base sz
    else false
  else false

private def forbBlockL (n p base : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, fP, fL => (fP, fL)
  | j + 1, fP, fL =>
    let u := base + j
    forbBlockL n p base j (setBit2 n fP p u) (setBit2 n fL u p)

private def forbBlockP (n l base : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, fP, fL => (fP, fL)
  | j + 1, fP, fL =>
    let u := base + j
    forbBlockP n l base j (setBit2 n fP u l) (setBit2 n fL l u)

private def applyForbOrbit (n forbP forbL p l sym : ℕ) : ℕ × ℕ :=
  if sym = 0 then (setBit2 n forbP p l, setBit2 n forbL l p)
  else if sym ≤ 4 then
    let sz := 1 <<< sym
    let base := (l >>> sym) <<< sym
    forbBlockL n p base sz forbP forbL
  else
    let s := sym - 4
    let sz := 1 <<< s
    let base := (p >>> s) <<< s
    forbBlockP n l base sz forbP forbL

private def readTok : List (ℕ × ℕ) → Option (ℕ × List (ℕ × ℕ))
  | [] => none
  | (0, _) :: rest => readTok rest
  | (1, val) :: rest => some (val % 3287, rest)
  | (k + 2, val) :: rest => some (val % 3287, (k + 1, val / 3287) :: rest)

private def runCert (n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → Option (List (ℕ × ℕ))
  | 0, _, _, _, _, _ => none
  | fuel + 1, adjP, adjL, forbP, forbL, tr =>
    match readTok tr with
    | none => none
    | some (tok, tr1) =>
      if tok < 19 then
        if checkDeadSide n adjP adjL forbP (actVert tok) then some tr1 else none
      else if tok < 38 then
        if checkDeadSide n adjL adjP forbL (actVert (tok - 19)) then some tr1 else none
      else
        let x := tok - 38
        let l := actVert (x % 19)
        let y := x / 19
        let p := actVert (y % 19)
        let sym := y / 19
        if p < n then
          if l < n then
            if sym ≤ 8 then
              if checkSym n adjP adjL forbP forbL p l sym then
                match runCert n fuel (setBit2 n adjP p l) (setBit2 n adjL l p) forbP forbL tr1 with
                | none => none
                | some tr2 =>
                  let fl := applyForbOrbit n forbP forbL p l sym
                  runCert n fuel adjP adjL fl.1 fl.2 tr2
              else none
            else none
          else none
        else none

private def checkCert (n adjP adjL forbP forbL : ℕ) (tr : List (ℕ × ℕ)) : Bool :=
  match runCert n 50 adjP adjL forbP forbL tr with
  | some [] => true
  | _ => false

private def treeEdgesList : List (ℕ × ℕ) :=
  [(20, 26), (20, 24), (20, 25), (16, 24), (17, 24), (18, 25), (19, 25),
   (16, 16), (16, 17), (17, 18), (17, 19), (18, 20), (18, 21), (19, 22), (19, 23),
   (0, 16), (1, 16), (2, 17), (3, 17), (4, 18), (5, 18), (6, 19), (7, 19),
   (8, 20), (9, 20), (10, 21), (11, 21), (12, 22), (13, 22), (14, 23), (15, 23),
   (21, 26), (22, 26), (21, 27), (21, 28), (22, 29), (22, 30),
   (23, 27), (24, 27), (25, 28), (26, 28), (27, 29), (28, 29), (29, 30), (30, 30),
   (23, 0), (23, 1), (24, 2), (24, 3), (25, 4), (25, 5), (26, 6), (26, 7),
   (27, 8), (27, 9), (28, 10), (28, 11), (29, 12), (29, 13), (30, 14), (30, 15)]

private lemma treeEdgesList_iff (x z : Fin 31) :
    (x.val, z.val) ∈ treeEdgesList ↔ treeEdge x.val z.val = true := by
  revert x z
  decide

private def addEdgeList (n : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ × ℕ
  | [], aP, aL => (aP, aL)
  | (p, l) :: rest, aP, aL => addEdgeList n rest (setBit2 n aP p l) (setBit2 n aL l p)

/- ### Section 6: Soundness of the bit-packed verifier -/

private lemma singleBit (i j : ℕ) : ((1 : ℕ) <<< i).testBit j = (i == j) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    Nat.testBit_one_eq_true_iff_self_eq_zero, beq_iff_eq]
  omega

private lemma rowMask_lt (n mat u : ℕ) : rowMask n mat u < 2 ^ n :=
  Nat.mod_lt _ (Nat.two_pow_pos n)

private lemma rowMask_testBit (n mat u v : ℕ) (hv : v < n) :
    (rowMask n mat u).testBit v = mat.testBit (n * u + v) := by
  rw [rowMask, Nat.testBit_mod_two_pow, decide_eq_true hv, Bool.true_and, Nat.testBit_shiftRight]

private lemma pos_inj {n u1 v1 u2 v2 : ℕ} (hv1 : v1 < n) (hv2 : v2 < n)
    (h : n * u1 + v1 = n * u2 + v2) : u1 = u2 ∧ v1 = v2 := by
  have hpos : 0 < n := by omega
  have hmod := congrArg (fun x => x % n) h
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hv1, Nat.mod_eq_of_lt hv2] at hmod
  have hdiv := congrArg (fun x => x / n) h
  simp only [Nat.mul_add_div hpos, Nat.div_eq_of_lt hv1, Nat.div_eq_of_lt hv2, Nat.add_zero] at hdiv
  exact ⟨hdiv, hmod⟩

private lemma setBit2_rowMask {n mat u v x y : ℕ} (hv : v < n) (hy : y < n) :
    (rowMask n (setBit2 n mat u v) x).testBit y =
      ((rowMask n mat x).testBit y || decide (x = u ∧ y = v)) := by
  rw [rowMask_testBit n _ x y hy, setBit2, Nat.testBit_or, singleBit, rowMask_testBit n _ x y hy]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := pos_inj hv hy h
    exact ⟨h1.symm, h2.symm⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private lemma bitDiff_testBit_imp {a b i : ℕ} (h : (bitDiff a b).testBit i = true) :
    a.testBit i = true := by
  rw [bitDiff, Nat.testBit_and, Bool.and_eq_true] at h
  exact h.1

private lemma testBit_and_sub_one {b n : ℕ} (hb : b ≠ 0) (hlt : b < 2 ^ n) :
    ∃ k < n, b.testBit k = true ∧
      ∀ j : ℕ, (b &&& (b - 1)).testBit j = if j = k then false else b.testBit j := by
  classical
  have hex : ∃ i, b.testBit i = true := by
    by_contra hall
    apply hb
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit]
    cases hi : b.testBit i
    · rfl
    · exact (hall ⟨i, hi⟩).elim
  let k := Nat.find hex
  have hk : b.testBit k = true := Nat.find_spec hex
  have hk_lt : k < n := by
    by_contra hge
    have h1 : b < 2 ^ k := lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : b.testBit k = false := Nat.testBit_lt_two_pow h1
    rw [hk] at h2
    cases h2
  have hmod0 : b % 2 ^ k = 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hj : j < k
    · have hfalse : b.testBit j = false := by
        cases hbj : b.testBit j
        · rfl
        · exact (Nat.find_min hex hj hbj).elim
      simp [hj, hfalse]
    · simp [hj]
  set q := b / 2 ^ k with hq_def
  have hbq : b = 2 ^ k * q := by
    have := Nat.div_add_mod b (2 ^ k)
    rw [← hq_def, hmod0] at this
    omega
  have hqodd : q % 2 = 1 := by
    have h1 := hk
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, ← hq_def] at h1
    exact h1
  have hpos2k : 0 < 2 ^ k := Nat.two_pow_pos k
  have hbsub : b - 1 = 2 ^ k * (q - 1) + (2 ^ k - 1) := by
    have hq1 : 1 ≤ q := by
      rw [← Nat.div_add_mod q 2, hqodd]
      exact Nat.le_add_left 1 _
    have h1 : 2 ^ k * q = 2 ^ k * (q - 1) + 2 ^ k := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel hq1]
    omega
  have hdiv_sub : (b - 1) / 2 ^ k = q - 1 := by
    rw [hbsub, Nat.mul_add_div hpos2k, Nat.div_eq_of_lt (by omega : 2 ^ k - 1 < 2 ^ k),
      Nat.add_zero]
  refine ⟨k, hk_lt, hk, fun j => ?_⟩
  rw [Nat.testBit_and]
  by_cases hjlt : j < k
  · have hbj : b.testBit j = false := by
      cases h1 : b.testBit j
      · rfl
      · exact (Nat.find_min hex hjlt h1).elim
    simp [hbj, show j ≠ k by omega]
  · by_cases hjeq : j = k
    · subst hjeq
      have hsubk : (b - 1).testBit k = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, hdiv_sub]
        simp [show (q - 1) % 2 ≠ 1 by omega]
      rw [hsubk, Bool.and_false, if_pos rfl]
    · have hgt : k < j := by omega
      let d := j - k - 1
      have hdiv1 : (b - 1) / 2 ^ j = (q - 1) / 2 ^ (d + 1) := by
        rw [show j = k + (d + 1) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdiv_sub]
      have hdiv2 : b / 2 ^ j = q / 2 ^ (d + 1) := by
        rw [show j = k + (d + 1) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, ← hq_def]
      have hqdiv2 : (q - 1) / 2 = q / 2 := by
        have hq_eq : q - 1 = 2 * (q / 2) := by
          conv_lhs => rw [← Nat.div_add_mod q 2, hqodd]
          exact Nat.add_sub_cancel (2 * (q / 2)) 1
        rw [hq_eq, Nat.mul_comm, Nat.mul_div_cancel _ (by decide : 0 < 2)]
      have hdiv_eq : (q - 1) / 2 ^ (d + 1) = q / 2 ^ (d + 1) := by
        rw [show d + 1 = 1 + d by omega, Nat.pow_add, Nat.pow_one,
          ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hqdiv2]
      have htest : (b - 1).testBit j = b.testBit j := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
          hdiv1, hdiv2, hdiv_eq]
      simp [htest, hjeq]

private lemma card_bits_and_sub_one {b n : ℕ} (hb : b ≠ 0) (hlt : b < 2 ^ n) :
    ((univ : Finset (Fin n)).filter (fun i => (b &&& (b - 1)).testBit i.val = true)).card + 1 =
      ((univ : Finset (Fin n)).filter (fun i => b.testBit i.val = true)).card := by
  obtain ⟨k, hk_lt, hk, hbits⟩ := testBit_and_sub_one hb hlt
  let kf : Fin n := ⟨k, hk_lt⟩
  have heq : (univ : Finset (Fin n)).filter (fun i => (b &&& (b - 1)).testBit i.val = true) =
      ((univ : Finset (Fin n)).filter (fun i => b.testBit i.val = true)).erase kf := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_erase, hbits i.val]
    by_cases hi : i = kf
    · subst hi; simp [kf]
    · have hne : i.val ≠ k := fun e => hi (Fin.ext e)
      simp [hi, hne]
  have hmem : kf ∈ (univ : Finset (Fin n)).filter (fun i => b.testBit i.val = true) :=
    mem_filter.mpr ⟨mem_univ _, hk⟩
  rw [heq, Finset.card_erase_of_mem hmem]
  have hpos : 0 < ((univ : Finset (Fin n)).filter (fun i => b.testBit i.val = true)).card :=
    Finset.card_pos.mpr ⟨kf, hmem⟩
  omega

private lemma card_bits_zero (n : ℕ) :
    ((univ : Finset (Fin n)).filter (fun i => (0 : ℕ).testBit i.val = true)).card = 0 := by
  simp

private lemma popLe3_eq_min {b n : ℕ} (hlt : b < 2 ^ n) :
    popLe3 b = min 3 ((univ : Finset (Fin n)).filter (fun i => b.testBit i.val = true)).card := by
  let c := ((univ : Finset (Fin n)).filter (fun i => b.testBit i.val = true)).card
  change popLe3 b = min 3 c
  unfold popLe3
  by_cases h0 : b = 0
  · subst h0; simp [c, card_bits_zero]
  · simp only [h0, ↓reduceIte]
    have hlt1 : b &&& (b - 1) < 2 ^ n := lt_of_le_of_lt Nat.and_le_left hlt
    have hc1 := card_bits_and_sub_one h0 hlt
    by_cases h1 : b &&& (b - 1) = 0
    · simp only [h1, ↓reduceIte]
      rw [h1, card_bits_zero] at hc1
      change 1 = min 3 c; omega
    · simp only [h1, ↓reduceIte]
      have hc2 := card_bits_and_sub_one h1 hlt1
      by_cases h2 : (b &&& (b - 1)) &&& ((b &&& (b - 1)) - 1) = 0
      · simp only [h2, ↓reduceIte]
        rw [h2, card_bits_zero] at hc2
        change 2 = min 3 c; omega
      · simp only [h2, ↓reduceIte]
        have hlt2 : (b &&& (b - 1)) &&& ((b &&& (b - 1)) - 1) < 2 ^ n :=
          lt_of_le_of_lt Nat.and_le_left hlt1
        have hc3 := card_bits_and_sub_one h2 hlt2
        change 3 = min 3 c; omega

private lemma stepMask_sound (n mat fuel bits v : ℕ)
    (hv : (stepMask n mat fuel bits).testBit v = true) :
    ∃ u < n, bits.testBit u = true ∧ (rowMask n mat u).testBit v = true := by
  induction fuel generalizing bits with
  | zero => simp [stepMask] at hv
  | succ fuel ih =>
    unfold stepMask at hv
    by_cases hb : bits = 0
    · simp [hb] at hv
    · simp only [hb, ↓reduceIte] at hv
      by_cases hu : ctz34 bits < n
      · simp only [hu, ↓reduceIte] at hv
        by_cases hbit : bits.testBit (ctz34 bits) = true
        · rw [if_pos hbit, Nat.testBit_or, Bool.or_eq_true] at hv
          rcases hv with hrow | hrest
          · exact ⟨ctz34 bits, hu, hbit, hrow⟩
          · obtain ⟨w, hw_lt, hw_bit, hw_row⟩ := ih _ hrest
            rw [Nat.testBit_and, Bool.and_eq_true] at hw_bit
            exact ⟨w, hw_lt, hw_bit.1, hw_row⟩
        · rw [if_neg hbit] at hv
          obtain ⟨w, hw_lt, hw_bit, hw_row⟩ := ih _ hv
          rw [Nat.testBit_and, Bool.and_eq_true] at hw_bit
          exact ⟨w, hw_lt, hw_bit.1, hw_row⟩
      · simp only [hu, ↓reduceIte] at hv
        obtain ⟨w, hw_lt, hw_bit, hw_row⟩ := ih _ hv
        rw [Nat.testBit_and, Bool.and_eq_true] at hw_bit
        exact ⟨w, hw_lt, hw_bit.1, hw_row⟩

private lemma no_walk3 {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R)
    {A : Fin n → Fin n → Bool} (hsub : ∀ x z, A x z = true → R x z = true)
    {p p1 l1 l : Fin n} (hR : R p l = true) (hno : A p l = false)
    (e1 : A p l1 = true) (e2 : A p1 l1 = true) (e3 : A p1 l = true) : False := by
  have hl : l1 ≠ l := fun e => by subst e; rw [hno] at e1; cases e1
  have hp : p ≠ p1 := fun e => by subst e; rw [hno] at e3; cases e3
  exact h.no_4cycle hp hl (hsub _ _ e1) (hsub _ _ e2) hR (hsub _ _ e3)

private lemma no_walk5 {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R)
    {A : Fin n → Fin n → Bool} (hsub : ∀ x z, A x z = true → R x z = true)
    {p p1 p2 l1 l2 l : Fin n} (hR : R p l = true) (hno : A p l = false)
    (e1 : A p l1 = true) (e2 : A p1 l1 = true) (e3 : A p1 l2 = true)
    (e4 : A p2 l2 = true) (e5 : A p2 l = true) : False := by
  have hp2 : p ≠ p2 := fun e => by subst e; rw [hno] at e5; cases e5
  by_cases hp1 : p = p1
  · subst hp1; exact no_walk3 h hsub hR hno e3 e4 e5
  · by_cases hl2 : l2 = l
    · subst hl2; exact no_walk3 h hsub hR hno e1 e2 e3
    · by_cases hp12 : p1 = p2
      · subst hp12; exact no_walk3 h hsub hR hno e1 e2 e5
      · by_cases hl12 : l1 = l2
        · subst hl12; exact no_walk3 h hsub hR hno e1 e4 e5
        · exact h.no_6cycle hp1 hp2 hp12 hl12
            (hsub _ _ e1) (hsub _ _ e2) (hsub _ _ e3) (hsub _ _ e4) (hsub _ _ e5) hR

private lemma no_walk7 {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R)
    {A : Fin n → Fin n → Bool} (hsub : ∀ x z, A x z = true → R x z = true)
    {p p1 p2 p3 l1 l2 l3 l : Fin n} (hR : R p l = true) (hno : A p l = false)
    (e1 : A p l1 = true) (e2 : A p1 l1 = true) (e3 : A p1 l2 = true) (e4 : A p2 l2 = true)
    (e5 : A p2 l3 = true) (e6 : A p3 l3 = true) (e7 : A p3 l = true) : False := by
  by_cases hp1 : p = p1
  · subst hp1; exact no_walk5 h hsub hR hno e3 e4 e5 e6 e7
  · by_cases hp2 : p = p2
    · subst hp2; exact no_walk3 h hsub hR hno e5 e6 e7
    · by_cases hp3 : p = p3
      · subst hp3; rw [hno] at e7; cases e7
      · by_cases hp12 : p1 = p2
        · subst hp12; exact no_walk5 h hsub hR hno e1 e2 e5 e6 e7
        · by_cases hp13 : p1 = p3
          · subst hp13; exact no_walk3 h hsub hR hno e1 e2 e7
          · by_cases hp23 : p2 = p3
            · subst hp23; exact no_walk5 h hsub hR hno e1 e2 e3 e4 e7
            · exact h.no_8cycle hp2 hp1 (Ne.symm hp12) hp3 hp23 hp13
                (hsub _ _ e1) (hsub _ _ e2) (hsub _ _ e3) (hsub _ _ e4)
                (hsub _ _ e5) (hsub _ _ e6) (hsub _ _ e7) hR

private lemma distForb_sound {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R)
    {mat1 mat2 : ℕ}
    (hsub : ∀ x z : Fin n, (rowMask n mat1 x.val).testBit z.val = true → R x z = true)
    (hsym : ∀ x z : Fin n, (rowMask n mat1 x.val).testBit z.val = (rowMask n mat2 z.val).testBit x.val)
    {p l : Fin n} (hR : R p l = true) (hno : (rowMask n mat1 p.val).testBit l.val = false)
    (hdf : (distForb n mat1 mat2 p.val).testBit l.val = true) : False := by
  let A : Fin n → Fin n → Bool := fun x z => (rowMask n mat1 x.val).testBit z.val
  have hA1 : ∀ x z : Fin n, (rowMask n mat1 x.val).testBit z.val = true → A x z = true :=
    fun _ _ hx => hx
  have hA2 : ∀ z x : Fin n, (rowMask n mat2 z.val).testBit x.val = true → A x z = true :=
    fun z x hx => (hsym x z).trans hx
  unfold distForb at hdf
  simp only [Nat.testBit_or, Bool.or_eq_true] at hdf
  rcases hdf with ((h1 | h3) | h5) | h7
  · rw [hno] at h1; cases h1
  · have h3' := bitDiff_testBit_imp h3
    obtain ⟨p1, hp1, h2, e3⟩ := stepMask_sound n mat1 n _ l.val h3'
    have h2' := bitDiff_testBit_imp h2
    obtain ⟨l1, hl1, e1, e2⟩ := stepMask_sound n mat2 n _ p1 h2'
    exact no_walk3 h hsub hR hno
      (hA1 p ⟨l1, hl1⟩ e1) (hA2 ⟨l1, hl1⟩ ⟨p1, hp1⟩ e2) (hA1 ⟨p1, hp1⟩ l e3)
  · have h5' := bitDiff_testBit_imp h5
    obtain ⟨p2, hp2, h4, e5⟩ := stepMask_sound n mat1 n _ l.val h5'
    have h4' := bitDiff_testBit_imp h4
    obtain ⟨l2, hl2, h3, e4⟩ := stepMask_sound n mat2 n _ p2 h4'
    have h3' := bitDiff_testBit_imp h3
    obtain ⟨p1, hp1, h2, e3⟩ := stepMask_sound n mat1 n _ l2 h3'
    have h2' := bitDiff_testBit_imp h2
    obtain ⟨l1, hl1, e1, e2⟩ := stepMask_sound n mat2 n _ p1 h2'
    exact no_walk5 h hsub hR hno
      (hA1 p ⟨l1, hl1⟩ e1) (hA2 ⟨l1, hl1⟩ ⟨p1, hp1⟩ e2) (hA1 ⟨p1, hp1⟩ ⟨l2, hl2⟩ e3)
      (hA2 ⟨l2, hl2⟩ ⟨p2, hp2⟩ e4) (hA1 ⟨p2, hp2⟩ l e5)
  · obtain ⟨p3, hp3, h6, e7⟩ := stepMask_sound n mat1 n _ l.val h7
    have h6' := bitDiff_testBit_imp h6
    obtain ⟨l3, hl3, h5, e6⟩ := stepMask_sound n mat2 n _ p3 h6'
    have h5' := bitDiff_testBit_imp h5
    obtain ⟨p2, hp2, h4, e5⟩ := stepMask_sound n mat1 n _ l3 h5'
    have h4' := bitDiff_testBit_imp h4
    obtain ⟨l2, hl2, h3, e4⟩ := stepMask_sound n mat2 n _ p2 h4'
    have h3' := bitDiff_testBit_imp h3
    obtain ⟨p1, hp1, h2, e3⟩ := stepMask_sound n mat1 n _ l2 h3'
    have h2' := bitDiff_testBit_imp h2
    obtain ⟨l1, hl1, e1, e2⟩ := stepMask_sound n mat2 n _ p1 h2'
    exact no_walk7 h hsub hR hno
      (hA1 p ⟨l1, hl1⟩ e1) (hA2 ⟨l1, hl1⟩ ⟨p1, hp1⟩ e2) (hA1 ⟨p1, hp1⟩ ⟨l2, hl2⟩ e3)
      (hA2 ⟨l2, hl2⟩ ⟨p2, hp2⟩ e4) (hA1 ⟨p2, hp2⟩ ⟨l3, hl3⟩ e5)
      (hA2 ⟨l3, hl3⟩ ⟨p3, hp3⟩ e6) (hA1 ⟨p3, hp3⟩ l e7)

private lemma buildCand_testBit (n mat2 bad k i : ℕ) (hik : i < k)
    (hbad : bad.testBit (actVert i) = false)
    (hdeg : popLe3 (rowMask n mat2 (actVert i)) < 3) :
    (buildCand n mat2 bad k).testBit (actVert i) = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    unfold buildCand
    dsimp only
    by_cases heq : i = k
    · subst heq
      simp only [hbad, Bool.false_eq_true, ↓reduceIte, hdeg, Nat.testBit_or, singleBit,
        beq_self_eq_true, Bool.or_true]
    · have hrec := ih (by omega)
      split_ifs
      · exact hrec
      · rw [Nat.testBit_or, hrec]; rfl
      · exact hrec

private lemma buildCand_lt (n mat2 bad k : ℕ) (hk : k ≤ n - 15) (hn : 32 ≤ n) :
    buildCand n mat2 bad k < 2 ^ n := by
  induction k with
  | zero => exact Nat.two_pow_pos n
  | succ k ih =>
    unfold buildCand
    dsimp only
    have hrec := ih (by omega)
    split_ifs
    · exact hrec
    · have hu : actVert k < n := by unfold actVert; split_ifs <;> omega
      have hbit : (1 : ℕ) <<< actVert k < 2 ^ n := by
        rw [Nat.shiftLeft_eq, one_mul]
        exact Nat.pow_lt_pow_right (by omega) hu
      exact Nat.or_lt_two_pow hrec hbit
    · exact hrec

private lemma checkDeadSide_sound {n : ℕ} (hn1 : 32 ≤ n) (hn2 : n ≤ 34)
    {R : Fin n → Fin n → Bool} (h : ValidInc n R)
    {mat1 mat2 forb1 : ℕ}
    (hfull : ∀ (p l : Fin n), 16 ≤ l.val → l.val < 31 → R p l = true →
      (rowMask n mat1 p.val).testBit l.val = true)
    (hhalf : ∀ (p l1 l2 : Fin n), (p.val < 16 ∨ 31 ≤ p.val) →
      l1.val < 16 → l2.val < 16 → l1.val / 8 = l2.val / 8 →
      R p l1 = true → R p l2 = true → l1 = l2)
    (hsub : ∀ x z : Fin n, (rowMask n mat1 x.val).testBit z.val = true → R x z = true)
    (hsym : ∀ x z : Fin n, (rowMask n mat1 x.val).testBit z.val = (rowMask n mat2 z.val).testBit x.val)
    (hforb : ∀ x z : Fin n, (rowMask n forb1 x.val).testBit z.val = true → R x z = false)
    {v : ℕ} (hdead : checkDeadSide n mat1 mat2 forb1 v = true) : False := by
  unfold checkDeadSide at hdead
  by_cases hvn : v < n
  · simp only [hvn, ↓reduceIte] at hdead
    by_cases hv_act : v < 16 ∨ 31 ≤ v
    · simp only [hv_act, ↓reduceIte, decide_eq_true_eq] at hdead
      let p : Fin n := ⟨v, hvn⟩
      let rv := rowMask n mat1 v
      let bad := rv ||| rowMask n forb1 v ||| distForb n mat1 mat2 v
      let cand := buildCand n mat2 bad (n - 15)
      let S := univ.filter (fun l : Fin n => R p l = true)
      let S_old := S.filter (fun l => rv.testBit l.val = true)
      let S_new := S.filter (fun l => rv.testBit l.val = false)
      have hS : S.card = 3 := h.rows p
      have hsplit : S_old.card + S_new.card = 3 := by
        have hpart := Finset.card_filter_add_card_filter_not (s := S) (fun l : Fin n => rv.testBit l.val = true)
        have hnot : S.filter (fun l => ¬ rv.testBit l.val = true) = S_new := by
          ext l; simp [S_new]
        rw [hnot, hS] at hpart
        exact hpart
      have hSold_eq : S_old = univ.filter (fun l : Fin n => rv.testBit l.val = true) := by
        ext l
        simp only [S_old, S, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
        exact hsub p l
      have hSold_le3 : S_old.card ≤ 3 := by omega
      have hdp : popLe3 rv = S_old.card := by
        rw [popLe3_eq_min (rowMask_lt n mat1 v), ← hSold_eq]
        omega
      have hSnew_act : ∀ l ∈ S_new, l.val < 16 ∨ 31 ≤ l.val := by
        intro l hl
        have hl' := mem_filter.mp hl
        have hRl : R p l = true := (mem_filter.mp hl'.1).2
        by_contra hmid
        have h16 : 16 ≤ l.val := by omega
        have h31 : l.val < 31 := by omega
        have hbit := hfull p l h16 h31 hRl
        rw [hl'.2] at hbit
        cases hbit
      have hSnew_cand : ∀ l ∈ S_new, cand.testBit l.val = true := by
        intro l hl
        have hl' := mem_filter.mp hl
        have hRl : R p l = true := (mem_filter.mp hl'.1).2
        have hno : rv.testBit l.val = false := hl'.2
        have hact := hSnew_act l hl
        have hforb_l : (rowMask n forb1 v).testBit l.val = false := by
          cases hf : (rowMask n forb1 v).testBit l.val
          · rfl
          · have := hforb p l hf; rw [hRl] at this; cases this
        have hdf_l : (distForb n mat1 mat2 v).testBit l.val = false := by
          cases hd : (distForb n mat1 mat2 v).testBit l.val
          · rfl
          · exact (distForb_sound h hsub hsym hRl hno hd).elim
        have hbad_l : bad.testBit l.val = false := by
          simp [bad, Nat.testBit_or, hno, hforb_l, hdf_l]
        have hdeg_l : popLe3 (rowMask n mat2 l.val) < 3 := by
          rw [popLe3_eq_min (rowMask_lt n mat2 l.val)]
          let T := univ.filter (fun x : Fin n => (rowMask n mat2 l.val).testBit x.val = true)
          have hTsub : T ⊆ (univ.filter (fun x : Fin n => R x l = true)).erase p := by
            intro x hx
            have hxb : (rowMask n mat1 x.val).testBit l.val = true :=
              (hsym x l).trans (mem_filter.mp hx).2
            have hxp : x ≠ p := by
              intro e; subst e; rw [hno] at hxb; cases hxb
            exact mem_erase.mpr ⟨hxp, mem_filter.mpr ⟨mem_univ _, hsub x l hxb⟩⟩
          have hTcard : T.card ≤ 2 := by
            have hle := Finset.card_le_card hTsub
            have hmem : p ∈ univ.filter (fun x : Fin n => R x l = true) :=
              mem_filter.mpr ⟨mem_univ _, hRl⟩
            rw [Finset.card_erase_of_mem hmem, h.cols l] at hle
            exact hle
          change min 3 T.card < 3
          omega
        rcases hact with hl16 | hl31
        · have hact_eq : actVert l.val = l.val := by simp [actVert, hl16]
          rw [← hact_eq]
          exact buildCand_testBit n mat2 bad (n - 15) l.val (by omega)
            (by simpa [hact_eq] using hbad_l) (by simpa [hact_eq] using hdeg_l)
        · have hact_eq : actVert (l.val - 15) = l.val := by
            unfold actVert; simp [show ¬ (l.val - 15 < 16) by omega]; omega
          rw [← hact_eq]
          exact buildCand_testBit n mat2 bad (n - 15) (l.val - 15) (by omega)
            (by simpa [hact_eq] using hbad_l) (by simpa [hact_eq] using hdeg_l)
      let S0 := S_new.filter (fun l => l.val < 8)
      let S1 := S_new.filter (fun l => 8 ≤ l.val ∧ l.val < 16)
      let SE := S_new.filter (fun l => 31 ≤ l.val)
      have hSnew_sub : S_new ⊆ S0 ∪ (S1 ∪ SE) := by
        intro l hl
        rcases hSnew_act l hl with hl16 | hl31
        · by_cases hl8 : l.val < 8
          · exact mem_union_left _ (mem_filter.mpr ⟨hl, hl8⟩)
          · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hl, by omega, hl16⟩))
        · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hl, hl31⟩))
      have hSnew_le : S_new.card ≤ S0.card + S1.card + SE.card := by
        calc S_new.card ≤ (S0 ∪ (S1 ∪ SE)).card := Finset.card_le_card hSnew_sub
          _ ≤ S0.card + (S1 ∪ SE).card := Finset.card_union_le _ _
          _ ≤ S0.card + (S1.card + SE.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
          _ = S0.card + S1.card + SE.card := by omega
      have hS0 : S0.card ≤ if (cand &&& 255) = 0 then 0 else 1 := by
        have hle1 : S0.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
          have ha' := mem_filter.mp ha; have hb' := mem_filter.mp hb
          exact hhalf p a b hv_act (by omega) (by omega) (by omega)
            (mem_filter.mp (mem_filter.mp ha'.1).1).2 (mem_filter.mp (mem_filter.mp hb'.1).1).2
        by_cases hne : S0.Nonempty
        · obtain ⟨l, hl⟩ := hne
          have hl' := mem_filter.mp hl
          have hc := hSnew_cand l hl'.1
          have h255 : (255 : ℕ).testBit l.val = true := by
            have : (255 : ℕ) = 2 ^ 8 - 1 := by decide
            rw [this, Nat.testBit_two_pow_sub_one, decide_eq_true hl'.2]
          have hnz : (cand &&& 255) ≠ 0 := by
            intro hz
            have hb := congrArg (fun x => x.testBit l.val) hz
            rw [Nat.testBit_and, hc, h255, Nat.zero_testBit] at hb
            cases hb
          simp [hnz, hle1]
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
          exact Nat.zero_le _
      have hS1 : S1.card ≤ if (cand &&& 65280) = 0 then 0 else 1 := by
        have hle1 : S1.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
          have ha' := mem_filter.mp ha; have hb' := mem_filter.mp hb
          exact hhalf p a b hv_act ha'.2.2 hb'.2.2 (by omega)
            (mem_filter.mp (mem_filter.mp ha'.1).1).2 (mem_filter.mp (mem_filter.mp hb'.1).1).2
        by_cases hne : S1.Nonempty
        · obtain ⟨l, hl⟩ := hne
          have hl' := mem_filter.mp hl
          have hc := hSnew_cand l hl'.1
          have h65280 : (65280 : ℕ).testBit l.val = true := by
            have h1 : (65280 : ℕ) = (2 ^ 8 - 1) <<< 8 := by decide
            rw [h1, Nat.testBit_shiftLeft, decide_eq_true (by omega : l.val ≥ 8), Bool.true_and,
              Nat.testBit_two_pow_sub_one, decide_eq_true (by omega : l.val - 8 < 8)]
          have hnz : (cand &&& 65280) ≠ 0 := by
            intro hz
            have hb := congrArg (fun x => x.testBit l.val) hz
            rw [Nat.testBit_and, hc, h65280, Nat.zero_testBit] at hb
            cases hb
          simp [hnz, hle1]
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
          exact Nat.zero_le _
      have hSE : SE.card ≤ popLe3 (cand >>> 31) := by
        have hcand_lt : cand < 2 ^ 34 :=
          lt_of_lt_of_le (buildCand_lt n mat2 bad (n - 15) le_rfl hn1)
            (Nat.pow_le_pow_right (by omega) hn2)
        have hshr_lt : cand >>> 31 < 2 ^ 3 := by
          rw [Nat.shiftRight_eq_div_pow]
          have : 2 ^ 34 = 2 ^ 3 * 2 ^ 31 := by decide
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 31)]
          omega
        rw [popLe3_eq_min hshr_lt]
        let f : Fin n → Fin 3 := fun l => ⟨min (l.val - 31) 2, by omega⟩
        have hinj : Set.InjOn f (SE : Set (Fin n)) := by
          intro a ha b hb eq
          have ha' := (mem_filter.mp ha).2
          have hb' := (mem_filter.mp hb).2
          have hv := congrArg Fin.val eq
          dsimp [f] at hv
          exact Fin.ext (by omega)
        let T3 := (univ : Finset (Fin 3)).filter (fun j => (cand >>> 31).testBit j.val = true)
        have hsub3 : SE.image f ⊆ T3 := by
          intro j hj
          obtain ⟨l, hl, rfl⟩ := mem_image.mp hj
          have hl' := mem_filter.mp hl
          have hbit := hSnew_cand l hl'.1
          have hfl : (f l).val = l.val - 31 := by dsimp [f]; omega
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          rw [Nat.testBit_shiftRight, hfl, show 31 + (l.val - 31) = l.val by omega]
          exact hbit
        have hcard3 : SE.card ≤ T3.card := by
          rw [← Finset.card_image_of_injOn hinj]
          exact Finset.card_le_card hsub3
        have hT3le3 : T3.card ≤ 3 :=
          (Finset.card_le_univ T3).trans (by simp)
        change SE.card ≤ min 3 T3.card
        omega
      change popLe3 rv + (if (cand &&& 255) = 0 then 0 else 1) +
        (if (cand &&& 65280) = 0 then 0 else 1) + popLe3 (cand >>> 31) < 3 at hdead
      omega
    · simp [hv_act] at hdead
  · simp [hvn] at hdead

/- ### Section 6B: Binary-tree XOR involutions and `runCert` soundness -/

private lemma xor16_self_cancel (a b : Fin 16) : a.val ^^^ (a.val ^^^ b.val) = b.val := by
  revert a b; decide

private lemma xor16_block_lt (s : Fin 4) (a b : Fin 16) :
    a.val / (2 ^ (s.val + 1)) = b.val / (2 ^ (s.val + 1)) →
    a.val ^^^ b.val < 2 ^ (s.val + 1) := by
  revert s a b; decide

private lemma block_mem_bounds {d x l : ℕ} (hd : 0 < d) (hdiv : x / d = l / d) :
    (l / d) * d ≤ x ∧ x - (l / d) * d < d := by
  have h1 := Nat.div_add_mod x d
  have h2 := Nat.mod_lt x hd
  rw [hdiv, Nat.mul_comm] at h1
  omega

private def bxLP (s base m x : ℕ) : ℕ :=
  if 23 ≤ x ∧ x < 31 ∧ 2 ≤ s ∧ (x - 23) / (2 ^ (s - 1)) = base / (2 ^ s) then
    23 + ((x - 23) ^^^ (m / 2))
  else if 21 ≤ x ∧ x < 23 ∧ s = 4 then
    21 + ((x - 21) ^^^ (m / 8))
  else x

private def bxLL (s base m z : ℕ) : ℕ :=
  if z < 16 ∧ z / (2 ^ s) = base / (2 ^ s) then
    z ^^^ m
  else if 27 ≤ z ∧ z < 31 ∧ 3 ≤ s ∧ (z - 27) / (2 ^ (s - 2)) = base / (2 ^ s) then
    27 + ((z - 27) ^^^ (m / 4))
  else z

private lemma bxL_props (s : Fin 4) (k : Fin 16) :
    let sv := s.val + 1
    let base := (k.val / 2 ^ sv) * 2 ^ sv
    let m := k.val % 2 ^ sv
    (∀ x : Fin 31, bxLP sv base m x.val < 31 ∧ bxLP sv base m (bxLP sv base m x.val) = x.val) ∧
    (∀ z : Fin 31, bxLL sv base m z.val < 31 ∧ bxLL sv base m (bxLL sv base m z.val) = z.val) ∧
    (∀ x : Fin 16, bxLP sv base m x.val = x.val) ∧
    (∀ z : Fin 16,
      (z.val / 2 ^ sv = base / 2 ^ sv → bxLL sv base m z.val = z.val ^^^ m ∧
        bxLL sv base m z.val < 16 ∧ bxLL sv base m z.val / 2 ^ sv = base / 2 ^ sv) ∧
      (z.val / 2 ^ sv ≠ base / 2 ^ sv → bxLL sv base m z.val = z.val)) := by
  revert s k
  decide +kernel

private lemma bxL_treeEdge (s : Fin 4) (k : Fin 16) :
    let sv := s.val + 1
    let base := (k.val / 2 ^ sv) * 2 ^ sv
    let m := k.val % 2 ^ sv
    ∀ e ∈ treeEdgesList, treeEdge (bxLP sv base m e.1) (bxLL sv base m e.2) = true := by
  revert s k
  decide +kernel

private def bxPP (s base m x : ℕ) : ℕ :=
  if x < 16 ∧ x / (2 ^ s) = base / (2 ^ s) then
    x ^^^ m
  else if 16 ≤ x ∧ x < 20 ∧ 3 ≤ s ∧ (x - 16) / (2 ^ (s - 2)) = base / (2 ^ s) then
    16 + ((x - 16) ^^^ (m / 4))
  else x

private def bxPL (s base m z : ℕ) : ℕ :=
  if 16 ≤ z ∧ z < 24 ∧ 2 ≤ s ∧ (z - 16) / (2 ^ (s - 1)) = base / (2 ^ s) then
    16 + ((z - 16) ^^^ (m / 2))
  else if 24 ≤ z ∧ z < 26 ∧ s = 4 then
    24 + ((z - 24) ^^^ (m / 8))
  else z

private lemma bxP_props (s : Fin 4) (k : Fin 16) :
    let sv := s.val + 1
    let base := (k.val / 2 ^ sv) * 2 ^ sv
    let m := k.val % 2 ^ sv
    (∀ x : Fin 31, bxPP sv base m x.val < 31 ∧ bxPP sv base m (bxPP sv base m x.val) = x.val) ∧
    (∀ z : Fin 31, bxPL sv base m z.val < 31 ∧ bxPL sv base m (bxPL sv base m z.val) = z.val) ∧
    (∀ z : Fin 16, bxPL sv base m z.val = z.val) ∧
    (∀ x : Fin 16,
      (x.val / 2 ^ sv = base / 2 ^ sv → bxPP sv base m x.val = x.val ^^^ m ∧
        bxPP sv base m x.val < 16 ∧ bxPP sv base m x.val / 2 ^ sv = base / 2 ^ sv) ∧
      (x.val / 2 ^ sv ≠ base / 2 ^ sv → bxPP sv base m x.val = x.val)) := by
  revert s k
  decide +kernel

private lemma bxP_treeEdge (s : Fin 4) (k : Fin 16) :
    let sv := s.val + 1
    let base := (k.val / 2 ^ sv) * 2 ^ sv
    let m := k.val % 2 ^ sv
    ∀ e ∈ treeEdgesList, treeEdge (bxPP sv base m e.1) (bxPL sv base m e.2) = true := by
  revert s k
  decide +kernel

private structure StateInv (n : ℕ) (R : Fin n → Fin n → Bool)
    (adjP adjL forbP forbL : ℕ) : Prop where
  adj_sub : ∀ x z : Fin n, (rowMask n adjP x.val).testBit z.val = true → R x z = true
  adj_sym : ∀ x z : Fin n,
    (rowMask n adjP x.val).testBit z.val = (rowMask n adjL z.val).testBit x.val
  tree_sub : ∀ x z : Fin n, treeEdge x.val z.val = true →
    (rowMask n adjP x.val).testBit z.val = true
  forb_disj : ∀ x z : Fin n, (rowMask n forbP x.val).testBit z.val = true → R x z = false
  forb_sym : ∀ x z : Fin n,
    (rowMask n forbP x.val).testBit z.val = (rowMask n forbL z.val).testBit x.val
  forb_act : ∀ x z : Fin n, (rowMask n forbP x.val).testBit z.val = true →
    (x.val < 16 ∨ 31 ≤ x.val) ∧ (z.val < 16 ∨ 31 ≤ z.val)

private lemma stateInv_addEdge {n : ℕ} {R : Fin n → Fin n → Bool}
    {adjP adjL forbP forbL p l : ℕ} (hp : p < n) (hl : l < n)
    (hinv : StateInv n R adjP adjL forbP forbL) (hR : R ⟨p, hp⟩ ⟨l, hl⟩ = true) :
    StateInv n R (setBit2 n adjP p l) (setBit2 n adjL l p) forbP forbL where
  adj_sub x z hb := by
    rw [setBit2_rowMask hl z.isLt, Bool.or_eq_true, decide_eq_true_eq] at hb
    rcases hb with h1 | ⟨hx, hz⟩
    · exact hinv.adj_sub x z h1
    · have hxx : x = ⟨p, hp⟩ := Fin.ext hx
      have hzz : z = ⟨l, hl⟩ := Fin.ext hz
      subst hxx; subst hzz; exact hR
  adj_sym x z := by
    rw [setBit2_rowMask hl z.isLt, setBit2_rowMask hp x.isLt, hinv.adj_sym x z]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    tauto
  tree_sub x z ht := by
    rw [setBit2_rowMask hl z.isLt, hinv.tree_sub x z ht]
    rfl
  forb_disj := hinv.forb_disj
  forb_sym := hinv.forb_sym
  forb_act := hinv.forb_act

private lemma stateInv_addForb {n : ℕ} {R : Fin n → Fin n → Bool}
    {adjP adjL forbP forbL p l : ℕ} (hp : p < n) (hl : l < n)
    (hp_act : p < 16 ∨ 31 ≤ p) (hl_act : l < 16 ∨ 31 ≤ l)
    (hinv : StateInv n R adjP adjL forbP forbL) (hR : R ⟨p, hp⟩ ⟨l, hl⟩ = false) :
    StateInv n R adjP adjL (setBit2 n forbP p l) (setBit2 n forbL l p) where
  adj_sub := hinv.adj_sub
  adj_sym := hinv.adj_sym
  tree_sub := hinv.tree_sub
  forb_disj x z hb := by
    rw [setBit2_rowMask hl z.isLt, Bool.or_eq_true, decide_eq_true_eq] at hb
    rcases hb with h1 | ⟨hx, hz⟩
    · exact hinv.forb_disj x z h1
    · have hxx : x = ⟨p, hp⟩ := Fin.ext hx
      have hzz : z = ⟨l, hl⟩ := Fin.ext hz
      subst hxx; subst hzz; exact hR
  forb_sym x z := by
    rw [setBit2_rowMask hl z.isLt, setBit2_rowMask hp x.isLt, hinv.forb_sym x z]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    tauto
  forb_act x z hb := by
    rw [setBit2_rowMask hl z.isLt, Bool.or_eq_true, decide_eq_true_eq] at hb
    rcases hb with h1 | ⟨hx, hz⟩
    · exact hinv.forb_act x z h1
    · rw [hx, hz]; exact ⟨hp_act, hl_act⟩

private lemma checkBlockL_spec {n adjL forbL f0 base sz : ℕ}
    (h : checkBlockL n adjL forbL f0 base sz = true) :
    ∀ j < sz, rowMask n adjL (base + j) = (1 <<< (23 + (base + j) / 2)) ∧
      rowMask n forbL (base + j) = f0 := by
  induction sz with
  | zero => intro j hj; omega
  | succ sz ih =>
    unfold checkBlockL at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    intro j hj
    by_cases heq : j = sz
    · subst heq; exact h.1
    · exact ih h.2 j (by omega)

private lemma checkBlockP_spec {n adjP forbP f0 base sz : ℕ}
    (h : checkBlockP n adjP forbP f0 base sz = true) :
    ∀ j < sz, rowMask n adjP (base + j) = (1 <<< (16 + (base + j) / 2)) ∧
      rowMask n forbP (base + j) = f0 := by
  induction sz with
  | zero => intro j hj; omega
  | succ sz ih =>
    unfold checkBlockP at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    intro j hj
    by_cases heq : j = sz
    · subst heq; exact h.1
    · exact ih h.2 j (by omega)

private lemma runCert_sound {n : ℕ} (hn1 : 32 ≤ n) (hn2 : n ≤ 34)
    (fuel : ℕ) {adjP adjL forbP forbL : ℕ} {tr rest : List (ℕ × ℕ)}
    (hok : runCert n fuel adjP adjL forbP forbL tr = some rest) :
    ∀ R : Fin n → Fin n → Bool, ValidInc n R → HasTree n R →
      StateInv n R adjP adjL forbP forbL → False := by
  induction fuel generalizing adjP adjL forbP forbL tr rest with
  | zero => simp [runCert] at hok
  | succ fuel ih =>
    intro R hR ht hinv
    unfold runCert at hok
    cases hrd : readTok tr with
    | none => simp [hrd] at hok
    | some pair =>
      rcases pair with ⟨tok, tr1⟩
      simp only [hrd] at hok
      by_cases ht19 : tok < 19
      · simp only [ht19, ↓reduceIte] at hok
        split at hok
        · rename_i hdead
          exact checkDeadSide_sound hn1 hn2 hR
            (fun p l hl1 hl2 hinc => hinv.tree_sub p l (internal_line_full hn1 hR ht hl1 hl2 hinc))
            (fun p l1 l2 hp hl1 hl2 hs h1 h2 => half_bound_L hn1 hR ht hp hl1 hl2 hs h1 h2)
            hinv.adj_sub hinv.adj_sym hinv.forb_disj hdead
        · cases hok
      · simp only [ht19, ↓reduceIte] at hok
        by_cases ht38 : tok < 38
        · simp only [ht38, ↓reduceIte] at hok
          split at hok
          · rename_i hdead
            exact checkDeadSide_sound hn1 hn2 hR.transpose
              (fun l p hp1 hp2 hinc =>
                (hinv.adj_sym p l).symm.trans (hinv.tree_sub p l (internal_point_full hn1 hR ht hp1 hp2 hinc)))
              (fun l p1 p2 hl hp1 hp2 hs h1 h2 => half_bound_P hn1 hR ht hl hp1 hp2 hs h1 h2)
              (fun z x hb => hinv.adj_sub x z ((hinv.adj_sym x z).trans hb))
              (fun z x => (hinv.adj_sym x z).symm)
              (fun z x hb => hinv.forb_disj x z ((hinv.forb_sym x z).trans hb))
              hdead
          · cases hok
        · simp only [ht38, ↓reduceIte] at hok
          set x := tok - 38
          set l := actVert (x % 19)
          set y := x / 19
          set p := actVert (y % 19)
          set sym := y / 19
          have hp_act : p < 16 ∨ 31 ≤ p := by dsimp [p, actVert]; split_ifs <;> omega
          have hl_act : l < 16 ∨ 31 ≤ l := by dsimp [l, actVert]; split_ifs <;> omega
          have hp_lt : p < n := by by_contra h; simp [h] at hok
          simp only [hp_lt, ↓reduceIte] at hok
          have hl_lt : l < n := by by_contra h; simp [h] at hok
          simp only [hl_lt, ↓reduceIte] at hok
          have hsym_le : sym ≤ 8 := by by_contra h; simp [h] at hok
          simp only [hsym_le, ↓reduceIte] at hok
          have hsym_ok : checkSym n adjP adjL forbP forbL p l sym = true := by
            by_contra h; simp [h] at hok
          simp only [hsym_ok, ↓reduceIte] at hok
          cases hyes : runCert n fuel (setBit2 n adjP p l) (setBit2 n adjL l p) forbP forbL tr1 with
          | none => simp [hyes] at hok
          | some tr2 =>
            simp only [hyes] at hok
            have hno_pl : ∀ R' : Fin n → Fin n → Bool, ValidInc n R' → HasTree n R' →
                StateInv n R' adjP adjL forbP forbL → R' ⟨p, hp_lt⟩ ⟨l, hl_lt⟩ = false := by
              intro R' hR' ht' hinv'
              cases hpl : R' ⟨p, hp_lt⟩ ⟨l, hl_lt⟩
              · rfl
              · exact (ih hyes R' hR' ht' (stateInv_addEdge hp_lt hl_lt hinv' hpl)).elim
            have hinv_no : StateInv n R adjP adjL
                (applyForbOrbit n forbP forbL p l sym).1
                (applyForbOrbit n forbP forbL p l sym).2 := by
              unfold applyForbOrbit
              by_cases hs0 : sym = 0
              · simp only [hs0, ↓reduceIte]
                exact stateInv_addForb hp_lt hl_lt hp_act hl_act hinv (hno_pl R hR ht hinv)
              · simp only [hs0, ↓reduceIte]
                by_cases hs4 : sym ≤ 4
                · simp only [hs4, ↓reduceIte]
                  unfold checkSym at hsym_ok
                  simp only [hs0, hs4, ↓reduceIte] at hsym_ok
                  have hl16 : l < 16 := by
                    by_contra hge; simp [hge] at hsym_ok
                  simp only [hl16, ↓reduceIte] at hsym_ok
                  have hblk := checkBlockL_spec hsym_ok
                  set sz := 1 <<< sym
                  set base := (l >>> sym) <<< sym
                  have hsz_eq : sz = 2 ^ sym := by dsimp [sz]; rw [Nat.shiftLeft_eq, one_mul]
                  have hbase_eq : base = (l / 2 ^ sym) * 2 ^ sym := by
                    dsimp [base]; rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
                  have hbase_div : base / 2 ^ sym = l / 2 ^ sym := by
                    rw [hbase_eq, Nat.mul_div_cancel _ (Nat.two_pow_pos sym)]
                  have hbase_le : base + sz ≤ 16 := by
                    rw [hsz_eq, hbase_eq]
                    rcases show sym = 1 ∨ sym = 2 ∨ sym = 3 ∨ sym = 4 by omega with
                      hs | hs | hs | hs <;> rw [hs] <;> omega
                  have hR_orbit : ∀ (j : ℕ) (hj : j < sz),
                      R ⟨p, hp_lt⟩ ⟨base + j, lt_of_lt_of_le (Nat.add_lt_add_left hj base) (hbase_le.trans (by omega))⟩ = false := by
                    intro j hj
                    have hu16 : base + j < 16 := lt_of_lt_of_le (Nat.add_lt_add_left hj base) hbase_le
                    have hsame_div : l / 2 ^ sym = (base + j) / 2 ^ sym := by
                      have hj0 : j / 2 ^ sym = 0 := Nat.div_eq_of_lt (hsz_eq ▸ hj)
                      rw [hbase_eq, Nat.mul_comm (l / 2 ^ sym),
                        Nat.mul_add_div (Nat.two_pow_pos sym), hj0, Nat.add_zero]
                    let sf : Fin 4 := ⟨sym - 1, by omega⟩
                    have hsv : sf.val + 1 = sym := by dsimp [sf]; omega
                    let m := l ^^^ (base + j)
                    have hm_lt : m < 2 ^ sym := by
                      have := xor16_block_lt sf ⟨l, hl16⟩ ⟨base + j, hu16⟩
                        (by simpa [hsv] using hsame_div)
                      simpa [hsv, m] using this
                    have hkm_lt : base + m < 16 := by rw [hsz_eq] at hbase_le; omega
                    let kf : Fin 16 := ⟨base + m, hkm_lt⟩
                    have hk_div : kf.val / 2 ^ sym = l / 2 ^ sym := by
                      dsimp [kf]
                      rw [hbase_eq, Nat.mul_comm (l / 2 ^ sym),
                        Nat.mul_add_div (Nat.two_pow_pos sym),
                        Nat.div_eq_of_lt hm_lt, Nat.add_zero]
                    have hk_base : (kf.val / 2 ^ (sf.val + 1)) * 2 ^ (sf.val + 1) = base := by
                      rw [hsv, hk_div, hbase_eq]
                    have hk_m : kf.val % 2 ^ (sf.val + 1) = m := by
                      rw [hsv]; dsimp [kf]
                      rw [hbase_eq, Nat.mul_comm (l / 2 ^ sym), Nat.mul_add_mod,
                        Nat.mod_eq_of_lt hm_lt]
                    have hprops := bxL_props sf kf
                    have hte_eq := bxL_treeEdge sf kf
                    dsimp only at hprops hte_eq
                    rw [hk_base, hk_m, hsv] at hprops hte_eq
                    let gPf : Fin n → Fin n := fun a =>
                      if ha : a.val < 31 then
                        ⟨bxLP sym base m a.val, by have h1 : bxLP sym base m a.val < 31 := (hprops.1 ⟨a.val, ha⟩).1; omega⟩
                      else a
                    let gLf : Fin n → Fin n := fun b =>
                      if hb : b.val < 31 then
                        ⟨bxLL sym base m b.val, by have h1 : bxLL sym base m b.val < 31 := (hprops.2.1 ⟨b.val, hb⟩).1; omega⟩
                      else b
                    have hgP_inv : ∀ a : Fin n, gPf (gPf a) = a := by
                      intro a; apply Fin.ext; dsimp [gPf]
                      by_cases ha : a.val < 31
                      · have hlt := (hprops.1 ⟨a.val, ha⟩).1
                        simp only [ha, ↓reduceDIte, hlt]
                        exact (hprops.1 ⟨a.val, ha⟩).2
                      · simp [ha]
                    have hgL_inv : ∀ b : Fin n, gLf (gLf b) = b := by
                      intro b; apply Fin.ext; dsimp [gLf]
                      by_cases hb : b.val < 31
                      · have hlt := (hprops.2.1 ⟨b.val, hb⟩).1
                        simp only [hb, ↓reduceDIte, hlt]
                        exact (hprops.2.1 ⟨b.val, hb⟩).2
                      · simp [hb]
                    let gP : Equiv.Perm (Fin n) := ⟨gPf, gPf, hgP_inv, hgP_inv⟩
                    let gL : Equiv.Perm (Fin n) := ⟨gLf, gLf, hgL_inv, hgL_inv⟩
                    let R' := fun a b => R (gP a) (gL b)
                    have hR' : ValidInc n R' := hR.perm gP gL
                    have hgP_act : ∀ a : Fin n, (a.val < 16 ∨ 31 ≤ a.val) → gP a = a := by
                      intro a ha; apply Fin.ext; dsimp [gP, gPf]
                      rcases ha with ha16 | ha31
                      · simp only [show a.val < 31 by omega, ↓reduceDIte]
                        exact hprops.2.2.1 ⟨a.val, ha16⟩
                      · simp [show ¬ (a.val < 31) by omega]
                    have ht' : HasTree n R' := by
                      intro a b htab
                      obtain ⟨ha31, hb31⟩ := treeEdge_lt_31 htab
                      have hmem := (treeEdgesList_iff ⟨a.val, ha31⟩ ⟨b.val, hb31⟩).mpr htab
                      apply ht (gP a) (gL b)
                      dsimp [gP, gL, gPf, gLf]
                      simp only [ha31, hb31, ↓reduceDIte]
                      exact hte_eq (a.val, b.val) hmem
                    have hinv' : StateInv n R' adjP adjL forbP forbL := by
                      refine ⟨?_, hinv.adj_sym, hinv.tree_sub, ?_, hinv.forb_sym, hinv.forb_act⟩
                      · intro a b hab
                        by_cases hb_int : 16 ≤ b.val ∧ b.val < 31
                        · exact ht' a b (internal_line_full hn1 hR ht hb_int.1 hb_int.2 (hinv.adj_sub a b hab))
                        · by_cases ha_int : 16 ≤ a.val ∧ a.val < 31
                          · exact ht' a b (internal_point_full hn1 hR ht ha_int.1 ha_int.2 (hinv.adj_sub a b hab))
                          · by_cases hb_blk : b.val < 16 ∧ b.val / 2 ^ sym = l / 2 ^ sym
                            · have ⟨hlo, hhi⟩ := block_mem_bounds (Nat.two_pow_pos sym) hb_blk.2
                              have hbj : b.val - base < sz := by rw [hsz_eq, hbase_eq]; exact hhi
                              have hbe : base + (b.val - base) = b.val := by rw [hbase_eq]; omega
                              have hrow := (hblk (b.val - base) hbj).1
                              rw [hbe] at hrow
                              have hbit : (rowMask n adjL b.val).testBit a.val = true :=
                                (hinv.adj_sym a b).symm.trans hab
                              rw [hrow, singleBit, beq_iff_eq] at hbit
                              exact ht' a b (by unfold treeEdge; simp [hb_blk.1, hbit.symm])
                            · have hga : gP a = a := hgP_act a (by omega)
                              have hgb : gL b = b := by
                                apply Fin.ext; dsimp [gL, gLf]
                                by_cases hb31 : b.val < 31
                                · simp only [hb31, ↓reduceDIte]
                                  have hb16 : b.val < 16 := by omega
                                  have hndiv : b.val / 2 ^ sym ≠ base / 2 ^ sym := by
                                    rw [hbase_div]; exact fun hd => hb_blk ⟨hb16, hd⟩
                                  exact (hprops.2.2.2 ⟨b.val, hb16⟩).2 hndiv
                                · simp [hb31]
                              dsimp [R']; rw [hga, hgb]; exact hinv.adj_sub a b hab
                      · intro a b hab
                        have hact_ab := hinv.forb_act a b hab
                        have hga : gP a = a := hgP_act a hact_ab.1
                        dsimp [R']; rw [hga]
                        by_cases hb_blk : b.val < 16 ∧ b.val / 2 ^ sym = l / 2 ^ sym
                        · have hb_bdiv : b.val / 2 ^ sym = base / 2 ^ sym := hb_blk.2.trans hbase_div.symm
                          have h1 := (hprops.2.2.2 ⟨b.val, hb_blk.1⟩).1 hb_bdiv
                          have hgb_val : (gL b).val = bxLL sym base m b.val := by
                            dsimp [gL, gLf]; simp [show b.val < 31 by omega]
                          have ⟨hlo1, hhi1⟩ := block_mem_bounds (Nat.two_pow_pos sym) hb_blk.2
                          have hgb_div : (gL b).val / 2 ^ sym = l / 2 ^ sym := by
                            rw [hgb_val, h1.2.2, hbase_div]
                          have ⟨hlo2, hhi2⟩ := block_mem_bounds (Nat.two_pow_pos sym) hgb_div
                          have hf1 := (hblk (b.val - base) (by rw [hsz_eq, hbase_eq]; exact hhi1)).2
                          have hf2 := (hblk ((gL b).val - base) (by rw [hsz_eq, hbase_eq]; exact hhi2)).2
                          rw [show base + (b.val - base) = b.val by rw [hbase_eq]; omega] at hf1
                          rw [show base + ((gL b).val - base) = (gL b).val by rw [hbase_eq]; omega] at hf2
                          have hflb : (rowMask n forbL b.val).testBit a.val = true :=
                            (hinv.forb_sym a b).symm.trans hab
                          rw [hf1, ← hf2] at hflb
                          exact hinv.forb_disj a (gL b) ((hinv.forb_sym a (gL b)).trans hflb)
                        · have hgb : gL b = b := by
                            apply Fin.ext; dsimp [gL, gLf]
                            by_cases hb31 : b.val < 31
                            · simp only [hb31, ↓reduceDIte]
                              have hb16 : b.val < 16 := by rcases hact_ab.2 with h' | h' <;> omega
                              have hndiv : b.val / 2 ^ sym ≠ base / 2 ^ sym := by
                                rw [hbase_div]; exact fun hd => hb_blk ⟨hb16, hd⟩
                              exact (hprops.2.2.2 ⟨b.val, hb16⟩).2 hndiv
                            · simp [hb31]
                          rw [hgb]; exact hinv.forb_disj a b hab
                    have hres := hno_pl R' hR' ht' hinv'
                    have hgp_fix : gP ⟨p, hp_lt⟩ = ⟨p, hp_lt⟩ := hgP_act _ hp_act
                    have hgl_map : gL ⟨l, hl_lt⟩ = ⟨base + j, by omega⟩ := by
                      apply Fin.ext; dsimp [gL, gLf]
                      simp only [show l < 31 by omega, ↓reduceDIte]
                      have h1 := ((hprops.2.2.2 ⟨l, hl16⟩).1 hbase_div.symm).1
                      rw [h1]
                      exact xor16_self_cancel ⟨l, hl16⟩ ⟨base + j, hu16⟩
                    dsimp [R'] at hres
                    rw [hgp_fix, hgl_map] at hres
                    exact hres
                  have hfold : ∀ k ≤ sz, ∀ fP fL,
                      StateInv n R adjP adjL fP fL →
                      StateInv n R adjP adjL (forbBlockL n p base k fP fL).1
                        (forbBlockL n p base k fP fL).2 := by
                    intro k hk
                    induction k with
                    | zero => intro fP fL hi; exact hi
                    | succ k ihk =>
                      intro fP fL hi
                      unfold forbBlockL
                      exact ihk (by omega) _ _
                        (stateInv_addForb hp_lt (by omega) hp_act (Or.inl (by omega))
                          hi (hR_orbit k (by omega)))
                  exact hfold sz le_rfl forbP forbL hinv
                · -- Symmetric case: 5 ≤ sym ≤ 8 (block on A-side)
                  simp only [hs4, ↓reduceIte]
                  unfold checkSym at hsym_ok
                  simp only [hs0, hs4, hsym_le, ↓reduceIte] at hsym_ok
                  set s := sym - 4
                  have hp16 : p < 16 := by
                    by_contra hge; simp [hge] at hsym_ok
                  simp only [hp16, ↓reduceIte] at hsym_ok
                  have hblk := checkBlockP_spec hsym_ok
                  set sz := 1 <<< s
                  set base := (p >>> s) <<< s
                  have hsz_eq : sz = 2 ^ s := by dsimp [sz]; rw [Nat.shiftLeft_eq, one_mul]
                  have hbase_eq : base = (p / 2 ^ s) * 2 ^ s := by
                    dsimp [base]; rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
                  have hbase_div : base / 2 ^ s = p / 2 ^ s := by
                    rw [hbase_eq, Nat.mul_div_cancel _ (Nat.two_pow_pos s)]
                  have hbase_le : base + sz ≤ 16 := by
                    rw [hsz_eq, hbase_eq]
                    rcases show s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 by omega with
                      hs | hs | hs | hs <;> rw [hs] <;> omega
                  have hR_orbit : ∀ (j : ℕ) (hj : j < sz),
                      R ⟨base + j, lt_of_lt_of_le (Nat.add_lt_add_left hj base) (hbase_le.trans (by omega))⟩ ⟨l, hl_lt⟩ = false := by
                    intro j hj
                    have hu16 : base + j < 16 := lt_of_lt_of_le (Nat.add_lt_add_left hj base) hbase_le
                    have hsame_div : p / 2 ^ s = (base + j) / 2 ^ s := by
                      have hj0 : j / 2 ^ s = 0 := Nat.div_eq_of_lt (hsz_eq ▸ hj)
                      rw [hbase_eq, Nat.mul_comm (p / 2 ^ s),
                        Nat.mul_add_div (Nat.two_pow_pos s), hj0, Nat.add_zero]
                    let sf : Fin 4 := ⟨s - 1, by omega⟩
                    have hsv : sf.val + 1 = s := by dsimp [sf]; omega
                    let m := p ^^^ (base + j)
                    have hm_lt : m < 2 ^ s := by
                      have := xor16_block_lt sf ⟨p, hp16⟩ ⟨base + j, hu16⟩
                        (by simpa [hsv] using hsame_div)
                      simpa [hsv, m] using this
                    have hkm_lt : base + m < 16 := by rw [hsz_eq] at hbase_le; omega
                    let kf : Fin 16 := ⟨base + m, hkm_lt⟩
                    have hk_div : kf.val / 2 ^ s = p / 2 ^ s := by
                      dsimp [kf]
                      rw [hbase_eq, Nat.mul_comm (p / 2 ^ s),
                        Nat.mul_add_div (Nat.two_pow_pos s),
                        Nat.div_eq_of_lt hm_lt, Nat.add_zero]
                    have hk_base : (kf.val / 2 ^ (sf.val + 1)) * 2 ^ (sf.val + 1) = base := by
                      rw [hsv, hk_div, hbase_eq]
                    have hk_m : kf.val % 2 ^ (sf.val + 1) = m := by
                      rw [hsv]; dsimp [kf]
                      rw [hbase_eq, Nat.mul_comm (p / 2 ^ s), Nat.mul_add_mod,
                        Nat.mod_eq_of_lt hm_lt]
                    have hprops := bxP_props sf kf
                    have hte_eq := bxP_treeEdge sf kf
                    dsimp only at hprops hte_eq
                    rw [hk_base, hk_m, hsv] at hprops hte_eq
                    let gPf : Fin n → Fin n := fun a =>
                      if ha : a.val < 31 then
                        ⟨bxPP s base m a.val, by have h1 : bxPP s base m a.val < 31 := (hprops.1 ⟨a.val, ha⟩).1; omega⟩
                      else a
                    let gLf : Fin n → Fin n := fun b =>
                      if hb : b.val < 31 then
                        ⟨bxPL s base m b.val, by have h1 : bxPL s base m b.val < 31 := (hprops.2.1 ⟨b.val, hb⟩).1; omega⟩
                      else b
                    have hgP_inv : ∀ a : Fin n, gPf (gPf a) = a := by
                      intro a; apply Fin.ext; dsimp [gPf]
                      by_cases ha : a.val < 31
                      · have hlt := (hprops.1 ⟨a.val, ha⟩).1
                        simp only [ha, ↓reduceDIte, hlt]
                        exact (hprops.1 ⟨a.val, ha⟩).2
                      · simp [ha]
                    have hgL_inv : ∀ b : Fin n, gLf (gLf b) = b := by
                      intro b; apply Fin.ext; dsimp [gLf]
                      by_cases hb : b.val < 31
                      · have hlt := (hprops.2.1 ⟨b.val, hb⟩).1
                        simp only [hb, ↓reduceDIte, hlt]
                        exact (hprops.2.1 ⟨b.val, hb⟩).2
                      · simp [hb]
                    let gP : Equiv.Perm (Fin n) := ⟨gPf, gPf, hgP_inv, hgP_inv⟩
                    let gL : Equiv.Perm (Fin n) := ⟨gLf, gLf, hgL_inv, hgL_inv⟩
                    let R' := fun a b => R (gP a) (gL b)
                    have hR' : ValidInc n R' := hR.perm gP gL
                    have hgL_act : ∀ b : Fin n, (b.val < 16 ∨ 31 ≤ b.val) → gL b = b := by
                      intro b hb; apply Fin.ext; dsimp [gL, gLf]
                      rcases hb with hb16 | hb31
                      · simp only [show b.val < 31 by omega, ↓reduceDIte]
                        exact hprops.2.2.1 ⟨b.val, hb16⟩
                      · simp [show ¬ (b.val < 31) by omega]
                    have ht' : HasTree n R' := by
                      intro a b htab
                      obtain ⟨ha31, hb31⟩ := treeEdge_lt_31 htab
                      have hmem := (treeEdgesList_iff ⟨a.val, ha31⟩ ⟨b.val, hb31⟩).mpr htab
                      apply ht (gP a) (gL b)
                      dsimp [gP, gL, gPf, gLf]
                      simp only [ha31, hb31, ↓reduceDIte]
                      exact hte_eq (a.val, b.val) hmem
                    have hinv' : StateInv n R' adjP adjL forbP forbL := by
                      refine ⟨?_, hinv.adj_sym, hinv.tree_sub, ?_, hinv.forb_sym, hinv.forb_act⟩
                      · intro a b hab
                        by_cases hb_int : 16 ≤ b.val ∧ b.val < 31
                        · exact ht' a b (internal_line_full hn1 hR ht hb_int.1 hb_int.2 (hinv.adj_sub a b hab))
                        · by_cases ha_int : 16 ≤ a.val ∧ a.val < 31
                          · exact ht' a b (internal_point_full hn1 hR ht ha_int.1 ha_int.2 (hinv.adj_sub a b hab))
                          · by_cases ha_blk : a.val < 16 ∧ a.val / 2 ^ s = p / 2 ^ s
                            · have ⟨hlo, hhi⟩ := block_mem_bounds (Nat.two_pow_pos s) ha_blk.2
                              have haj : a.val - base < sz := by rw [hsz_eq, hbase_eq]; exact hhi
                              have hae : base + (a.val - base) = a.val := by rw [hbase_eq]; omega
                              have hrow := (hblk (a.val - base) haj).1
                              rw [hae] at hrow
                              have hbit := hab
                              rw [hrow, singleBit, beq_iff_eq] at hbit
                              exact ht' a b (by unfold treeEdge; simp [ha_blk.1, hbit.symm])
                            · have hgb : gL b = b := hgL_act b (by omega)
                              have hga : gP a = a := by
                                apply Fin.ext; dsimp [gP, gPf]
                                by_cases ha31 : a.val < 31
                                · simp only [ha31, ↓reduceDIte]
                                  have ha16 : a.val < 16 := by omega
                                  have hndiv : a.val / 2 ^ s ≠ base / 2 ^ s := by
                                    rw [hbase_div]; exact fun hd => ha_blk ⟨ha16, hd⟩
                                  exact (hprops.2.2.2 ⟨a.val, ha16⟩).2 hndiv
                                · simp [ha31]
                              dsimp [R']; rw [hga, hgb]; exact hinv.adj_sub a b hab
                      · intro a b hab
                        have hact_ab := hinv.forb_act a b hab
                        have hgb : gL b = b := hgL_act b hact_ab.2
                        dsimp [R']; rw [hgb]
                        by_cases ha_blk : a.val < 16 ∧ a.val / 2 ^ s = p / 2 ^ s
                        · have ha_bdiv : a.val / 2 ^ s = base / 2 ^ s := ha_blk.2.trans hbase_div.symm
                          have h1 := (hprops.2.2.2 ⟨a.val, ha_blk.1⟩).1 ha_bdiv
                          have hga_val : (gP a).val = bxPP s base m a.val := by
                            dsimp [gP, gPf]; simp [show a.val < 31 by omega]
                          have ⟨hlo1, hhi1⟩ := block_mem_bounds (Nat.two_pow_pos s) ha_blk.2
                          have hga_div : (gP a).val / 2 ^ s = p / 2 ^ s := by
                            rw [hga_val, h1.2.2, hbase_div]
                          have ⟨hlo2, hhi2⟩ := block_mem_bounds (Nat.two_pow_pos s) hga_div
                          have hf1 := (hblk (a.val - base) (by rw [hsz_eq, hbase_eq]; exact hhi1)).2
                          have hf2 := (hblk ((gP a).val - base) (by rw [hsz_eq, hbase_eq]; exact hhi2)).2
                          rw [show base + (a.val - base) = a.val by rw [hbase_eq]; omega] at hf1
                          rw [show base + ((gP a).val - base) = (gP a).val by rw [hbase_eq]; omega] at hf2
                          have hfpb : (rowMask n forbP a.val).testBit b.val = true := hab
                          rw [hf1, ← hf2] at hfpb
                          exact hinv.forb_disj (gP a) b hfpb
                        · have hga : gP a = a := by
                            apply Fin.ext; dsimp [gP, gPf]
                            by_cases ha31 : a.val < 31
                            · simp only [ha31, ↓reduceDIte]
                              have ha16 : a.val < 16 := by rcases hact_ab.1 with h' | h' <;> omega
                              have hndiv : a.val / 2 ^ s ≠ base / 2 ^ s := by
                                rw [hbase_div]; exact fun hd => ha_blk ⟨ha16, hd⟩
                              exact (hprops.2.2.2 ⟨a.val, ha16⟩).2 hndiv
                            · simp [ha31]
                          rw [hga]; exact hinv.forb_disj a b hab
                    have hres := hno_pl R' hR' ht' hinv'
                    have hgl_fix : gL ⟨l, hl_lt⟩ = ⟨l, hl_lt⟩ := hgL_act _ hl_act
                    have hgp_map : gP ⟨p, hp_lt⟩ = ⟨base + j, by omega⟩ := by
                      apply Fin.ext; dsimp [gP, gPf]
                      simp only [show p < 31 by omega, ↓reduceDIte]
                      have h1 := ((hprops.2.2.2 ⟨p, hp16⟩).1 hbase_div.symm).1
                      rw [h1]
                      exact xor16_self_cancel ⟨p, hp16⟩ ⟨base + j, hu16⟩
                    dsimp [R'] at hres
                    rw [hgp_map, hgl_fix] at hres
                    exact hres
                  have hfold : ∀ k ≤ sz, ∀ fP fL,
                      StateInv n R adjP adjL fP fL →
                      StateInv n R adjP adjL (forbBlockP n l base k fP fL).1
                        (forbBlockP n l base k fP fL).2 := by
                    intro k hk
                    induction k with
                    | zero => intro fP fL hi; exact hi
                    | succ k ihk =>
                      intro fP fL hi
                      unfold forbBlockP
                      exact ihk (by omega) _ _
                        (stateInv_addForb (by omega) hl_lt (Or.inl (by omega)) hl_act
                          hi (hR_orbit k (by omega)))
                  exact hfold sz le_rfl forbP forbL hinv
            exact ih hok R hR ht hinv_no

private lemma checkCert_sound {n : ℕ} (hn1 : 32 ≤ n) (hn2 : n ≤ 34)
    {adjP adjL forbP forbL : ℕ} {tr : List (ℕ × ℕ)}
    (hchk : checkCert n adjP adjL forbP forbL tr = true)
    (R : Fin n → Fin n → Bool) (hR : ValidInc n R) (ht : HasTree n R)
    (hinv : StateInv n R adjP adjL forbP forbL) : False := by
  unfold checkCert at hchk
  cases hrun : runCert n 50 adjP adjL forbP forbL tr with
  | none => simp [hrun] at hchk
  | some rest =>
    cases rest with
    | nil => exact runCert_sound hn1 hn2 50 hrun R hR ht hinv
    | cons _ _ => simp [hrun] at hchk

/- ### Section 6C: Initial state construction helper -/

private lemma addEdgeList_adj {n : ℕ} (es : List (ℕ × ℕ)) {aP aL : ℕ}
    {R : Fin n → Fin n → Bool}
    (hes : ∀ e ∈ es, ∃ (hp : e.1 < n) (hl : e.2 < n), R ⟨e.1, hp⟩ ⟨e.2, hl⟩ = true)
    (hsub : ∀ x z : Fin n, (rowMask n aP x.val).testBit z.val = true → R x z = true)
    (hsym : ∀ x z : Fin n, (rowMask n aP x.val).testBit z.val = (rowMask n aL z.val).testBit x.val) :
    (∀ x z : Fin n, (rowMask n (addEdgeList n es aP aL).1 x.val).testBit z.val = true → R x z = true) ∧
    (∀ x z : Fin n, (rowMask n (addEdgeList n es aP aL).1 x.val).testBit z.val =
      (rowMask n (addEdgeList n es aP aL).2 z.val).testBit x.val) ∧
    (∀ x z : Fin n, (rowMask n aP x.val).testBit z.val = true →
      (rowMask n (addEdgeList n es aP aL).1 x.val).testBit z.val = true) ∧
    (∀ e ∈ es, e.1 < n → e.2 < n →
      (rowMask n (addEdgeList n es aP aL).1 e.1).testBit e.2 = true) := by
  induction es generalizing aP aL with
  | nil =>
    exact ⟨hsub, hsym, fun _ _ h => h, fun _ h => by cases h⟩
  | cons e rest ih =>
    rcases e with ⟨p, l⟩
    obtain ⟨hp, hl, hRpl⟩ := hes (p, l) (by simp)
    have hsub' : ∀ x z : Fin n, (rowMask n (setBit2 n aP p l) x.val).testBit z.val = true → R x z = true := by
      intro x z hb
      rw [setBit2_rowMask hl z.isLt, Bool.or_eq_true, decide_eq_true_eq] at hb
      rcases hb with h1 | ⟨hx, hz⟩
      · exact hsub x z h1
      · have hxx : x = ⟨p, hp⟩ := Fin.ext hx
        have hzz : z = ⟨l, hl⟩ := Fin.ext hz
        subst hxx; subst hzz; exact hRpl
    have hsym' : ∀ x z : Fin n, (rowMask n (setBit2 n aP p l) x.val).testBit z.val =
        (rowMask n (setBit2 n aL l p) z.val).testBit x.val := by
      intro x z
      rw [setBit2_rowMask hl z.isLt, setBit2_rowMask hp x.isLt, hsym x z]
      congr 1; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; tauto
    obtain ⟨h1, h2, h3, h4⟩ := ih (fun e' he' => hes e' (by simp [he'])) hsub' hsym'
    refine ⟨h1, h2, fun x z hb => h3 x z (by rw [setBit2_rowMask hl z.isLt, hb]; rfl), ?_⟩
    intro e' he' hp' hl'
    rcases List.mem_cons.mp he' with rfl | hmem
    · exact h3 ⟨p, hp'⟩ ⟨l, hl'⟩ (by rw [setBit2_rowMask hl' hl']; simp)
    · exact h4 e' hmem hp' hl'

private lemma addEdgeList_forb {n : ℕ} (es : List (ℕ × ℕ)) {fP fL : ℕ}
    {R : Fin n → Fin n → Bool}
    (hes : ∀ e ∈ es, ∃ (hp : e.1 < n) (hl : e.2 < n),
      (e.1 < 16 ∨ 31 ≤ e.1) ∧ (e.2 < 16 ∨ 31 ≤ e.2) ∧ R ⟨e.1, hp⟩ ⟨e.2, hl⟩ = false)
    (hdisj : ∀ x z : Fin n, (rowMask n fP x.val).testBit z.val = true → R x z = false)
    (hsym : ∀ x z : Fin n, (rowMask n fP x.val).testBit z.val = (rowMask n fL z.val).testBit x.val)
    (hact : ∀ x z : Fin n, (rowMask n fP x.val).testBit z.val = true →
      (x.val < 16 ∨ 31 ≤ x.val) ∧ (z.val < 16 ∨ 31 ≤ z.val)) :
    (∀ x z : Fin n, (rowMask n (addEdgeList n es fP fL).1 x.val).testBit z.val = true → R x z = false) ∧
    (∀ x z : Fin n, (rowMask n (addEdgeList n es fP fL).1 x.val).testBit z.val =
      (rowMask n (addEdgeList n es fP fL).2 z.val).testBit x.val) ∧
    (∀ x z : Fin n, (rowMask n (addEdgeList n es fP fL).1 x.val).testBit z.val = true →
      (x.val < 16 ∨ 31 ≤ x.val) ∧ (z.val < 16 ∨ 31 ≤ z.val)) := by
  induction es generalizing fP fL with
  | nil => exact ⟨hdisj, hsym, hact⟩
  | cons e rest ih =>
    rcases e with ⟨p, l⟩
    obtain ⟨hp, hl, hpa, hla, hRpl⟩ := hes (p, l) (by simp)
    refine ih (fun e' he' => hes e' (by simp [he'])) ?_ ?_ ?_
    · intro x z hb
      rw [setBit2_rowMask hl z.isLt, Bool.or_eq_true, decide_eq_true_eq] at hb
      rcases hb with h1 | ⟨hx, hz⟩
      · exact hdisj x z h1
      · have hxx : x = ⟨p, hp⟩ := Fin.ext hx
        have hzz : z = ⟨l, hl⟩ := Fin.ext hz
        subst hxx; subst hzz; exact hRpl
    · intro x z
      rw [setBit2_rowMask hl z.isLt, setBit2_rowMask hp x.isLt, hsym x z]
      congr 1; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; tauto
    · intro x z hb
      rw [setBit2_rowMask hl z.isLt, Bool.or_eq_true, decide_eq_true_eq] at hb
      rcases hb with h1 | ⟨hx, hz⟩
      · exact hact x z h1
      · rw [hx, hz]; exact ⟨hpa, hla⟩

private lemma mkStateInv {n : ℕ} (hn : 32 ≤ n)
    {R : Fin n → Fin n → Bool} (ht : HasTree n R)
    (extraEdges extraForbs : List (ℕ × ℕ))
    (he : ∀ e ∈ extraEdges, ∃ (hp : e.1 < n) (hl : e.2 < n), R ⟨e.1, hp⟩ ⟨e.2, hl⟩ = true)
    (hf : ∀ e ∈ extraForbs, ∃ (hp : e.1 < n) (hl : e.2 < n),
      (e.1 < 16 ∨ 31 ≤ e.1) ∧ (e.2 < 16 ∨ 31 ≤ e.2) ∧ R ⟨e.1, hp⟩ ⟨e.2, hl⟩ = false) :
    let a := addEdgeList n (treeEdgesList ++ extraEdges) 0 0
    let f := addEdgeList n extraForbs 0 0
    StateInv n R a.1 a.2 f.1 f.2 := by
  have hall_e : ∀ e ∈ treeEdgesList ++ extraEdges,
      ∃ (hp : e.1 < n) (hl : e.2 < n), R ⟨e.1, hp⟩ ⟨e.2, hl⟩ = true := by
    intro e hmem
    rcases List.mem_append.mp hmem with hm | hm
    · have hb : e.1 < 31 ∧ e.2 < 31 ∧ treeEdge e.1 e.2 = true := by
        have : ∀ x ∈ treeEdgesList, x.1 < 31 ∧ x.2 < 31 ∧ treeEdge x.1 x.2 = true := by decide
        exact this e hm
      exact ⟨by omega, by omega, ht ⟨e.1, by omega⟩ ⟨e.2, by omega⟩ hb.2.2⟩
    · exact he e hm
  have hzero_row : ∀ x z : Fin n, (rowMask n 0 x.val).testBit z.val = false := by
    intro x z; rw [rowMask_testBit n 0 x.val z.val z.isLt, Nat.zero_testBit]
  obtain ⟨ha1, ha2, _, ha4⟩ := addEdgeList_adj (treeEdgesList ++ extraEdges) hall_e
    (fun x z hb => by rw [hzero_row] at hb; cases hb)
    (fun x z => by rw [hzero_row, hzero_row])
  obtain ⟨hf1, hf2, hf3⟩ := addEdgeList_forb extraForbs hf
    (fun x z hb => by rw [hzero_row] at hb; cases hb)
    (fun x z => by rw [hzero_row, hzero_row])
    (fun x z hb => by rw [hzero_row] at hb; cases hb)
  refine ⟨ha1, ha2, ?_, hf1, hf2, hf3⟩
  intro x z hte
  obtain ⟨hx31, hz31⟩ := treeEdge_lt_31 hte
  have hmem : (x.val, z.val) ∈ treeEdgesList := (treeEdgesList_iff ⟨x.val, hx31⟩ ⟨z.val, hz31⟩).mpr hte
  exact ha4 (x.val, z.val) (List.mem_append_left _ hmem) x.isLt z.isLt

/- ### Section 7: The seven packed refutation certificates -/

private def initCheck (n : ℕ) (extraEdges extraForbs : List (ℕ × ℕ)) (tr : List (ℕ × ℕ)) : Bool :=
  let a := addEdgeList n (treeEdgesList ++ extraEdges) 0 0
  let f := addEdgeList n extraForbs 0 0
  checkCert n a.1 a.2 f.1 f.2 tr

private lemma initCheck_sound {n : ℕ} (hn1 : 32 ≤ n) (hn2 : n ≤ 34)
    {extraEdges extraForbs : List (ℕ × ℕ)} {tr : List (ℕ × ℕ)}
    (hchk : initCheck n extraEdges extraForbs tr = true)
    (R : Fin n → Fin n → Bool) (hR : ValidInc n R) (ht : HasTree n R)
    (he : ∀ e ∈ extraEdges, ∃ (hp : e.1 < n) (hl : e.2 < n), R ⟨e.1, hp⟩ ⟨e.2, hl⟩ = true)
    (hf : ∀ e ∈ extraForbs, ∃ (hp : e.1 < n) (hl : e.2 < n),
      (e.1 < 16 ∨ 31 ≤ e.1) ∧ (e.2 < 16 ∨ 31 ≤ e.2) ∧ R ⟨e.1, hp⟩ ⟨e.2, hl⟩ = false) : False := by
  unfold initCheck at hchk
  exact checkCert_sound hn1 hn2 hchk R hR ht (mkStateInv hn1 ht extraEdges extraForbs he hf)

private def forb31B0 : List (ℕ × ℕ) :=
  [(31, 0), (31, 1), (31, 2), (31, 3), (31, 4), (31, 5), (31, 6), (31, 7)]

private def trace32_K2 : List (ℕ × ℕ) :=
  [
    (5, 101290019551094895), (5, 28205188048877273), (5, 75644321487096535), (5, 15760385807969377),
    (5, 2576148477064795), (5, 497446135624695), (5, 89197645734173907), (5, 934053020645258),
    (5, 584666543717862), (4, 1242999439289)
  ]

private def trace33_P4 : List (ℕ × ℕ) :=
  [
    (5, 125703275151574869), (5, 29489550401731265), (5, 237905670930120805), (5, 70391230126804472),
    (5, 954189211429512), (5, 43201425645296083), (5, 1401807248464509), (5, 852540433441),
    (5, 85450145326378002), (5, 220900377432333685), (5, 29489550401731265), (5, 237905670930120805),
    (5, 284839652694331471), (5, 66772218817927686), (5, 3152148273374218), (5, 16691820991747),
    (5, 23813817670481073), (5, 238839759293135679), (5, 1168553969283377), (5, 25915995698733458),
    (5, 238372111400676392), (5, 34557217807881773), (5, 350665163403222), (5, 229616544220514473),
    (5, 3574516000204725), (5, 12607386248801858), (5, 1984591186335076), (5, 116770281654599),
    (1, 35)
  ]

private def trace34_P4K2 : List (ℕ × ℕ) :=
  [
    (5, 301518124972536021), (5, 65043419591737402), (5, 3977656750971125), (5, 2456256319429694),
    (5, 9702470085432922), (5, 583778522055596), (5, 20664938850758429), (5, 234356930531194),
    (5, 15881133934657990), (5, 3969146844825054), (5, 36082400620053691), (5, 228683130894128191),
    (5, 20667847802054624), (5, 233575385708286), (5, 237411877929135), (5, 11333823143669282),
    (5, 35144935475782754), (5, 1051355331304570), (5, 11326186692201174), (5, 20731807408217563),
    (5, 12141264701574042), (5, 233576218920405), (5, 45761017428699385), (5, 35604844468773003),
    (5, 770440235664916), (5, 584311350027842), (5, 7004972439388060), (5, 583991768257993),
    (5, 15881135025191201), (5, 4086165455013865), (5, 219811743330972084), (5, 584419216499231),
    (5, 3102073651881067), (5, 602246122817072), (5, 24761223055048967), (5, 2101538712082585),
    (5, 4086556032055717), (5, 2518545034929766), (5, 822752558977342), (5, 2108698940475612),
    (5, 44483334040879917), (5, 1051248821539084), (5, 220404897679685372), (5, 583707601943988),
    (5, 15943251331849487), (5, 116947549406853), (5, 45998605552380112), (5, 1051251069015451),
    (5, 18163828744165381), (5, 17399568003066516), (5, 7009501175810694), (5, 2993400801421586),
    (5, 2103813183448698), (5, 38480939306721800), (5, 116948100354333), (5, 3691108282647650),
    (5, 20781315501554450), (5, 2518547833100992), (5, 52184107621321782), (5, 2102213434111864),
    (5, 2685068592861726), (5, 3268920817892015), (5, 6304829263257434), (5, 3922268741040818),
    (5, 29892833179843730), (5, 2695190125829678), (5, 78807774967480120), (5, 300344788107191),
    (5, 2686134098163226), (5, 24047284288691510), (5, 4099305712215799), (5, 229500555559637328),
    (5, 33858620299335091), (5, 233576164865520), (5, 116947613739977), (5, 52180276768695445),
    (5, 49965479444935713), (5, 3269805915912141), (5, 6323303091931931), (5, 15889514385467656),
    (5, 2456252866669582), (5, 15342031340191), (5, 2456256185001658), (5, 1635456877913865),
    (5, 219577564424374529), (5, 15878150944666528), (5, 350309721168017), (5, 823534855669883),
    (5, 17276902804186328), (5, 238723021412587571), (5, 2759790275816329), (5, 220278894858638646),
    (5, 21485413832648881), (5, 700726103773628), (5, 44592714408386044), (5, 3853287695744966),
    (5, 46830555572666064), (5, 3736712190633133), (5, 3040742456900793), (5, 15882519993468511),
    (5, 817318361090740), (5, 18574728157503646), (5, 1518008939336203), (5, 33391473211370432),
    (5, 584311263606017), (5, 2572990131206623), (5, 39584855548373833), (5, 37005924365866535),
    (5, 3040744088726938), (5, 37356141223459950), (5, 1052813089850492), (5, 18561229750585858),
    (5, 8529212279067882), (5, 1050645159854166), (5, 17865653452793216), (5, 1527706487351348),
    (5, 700654945489252), (5, 584169199134153), (5, 15881310887844664), (5, 2410119584118258),
    (5, 45876800753679863), (5, 4158154024709529), (5, 3268654354051734), (5, 1518186584837035),
    (5, 2451635500827996), (5, 2526427892517316), (5, 44943201775880118), (5, 7251276061969459),
    (5, 1528240882045781), (5, 3852874244905381), (5, 3922268741040736), (5, 237788471499016899),
    (5, 701580086812062), (5, 25686684322119449), (5, 2101290071421321), (5, 10689845043968886),
    (5, 35784076736), (5, 237338628912272300), (5, 238441692682241839), (5, 12146663536951451),
    (5, 2919354236232120), (5, 246201850774939059), (5, 11156888598970855), (5, 1173454241005802),
    (5, 3269663957396603), (5, 238615107137227152), (5, 1239544086635110), (5, 238371801131968611),
    (5, 1762489224819831), (5, 77044732932915269), (5, 47286735113459948), (5, 594577207773302),
    (5, 2685281611830528), (5, 30254275485105037), (5, 47277818558400177), (5, 7237820841140437),
    (5, 30234902095433991), (5, 117835441151123), (5, 247367984710181251), (5, 3854618750743839),
    (5, 29312233186717354), (5, 26733631352952341), (5, 355377321890), (5, 34787487480909379),
    (5, 1751658746347289), (5, 49496837303143485), (5, 220978983892960617), (5, 1284369030790913),
    (5, 3385758976651726), (5, 45293369591476101), (5, 57900434983271705), (5, 220161967644734415),
    (5, 50429257015395202), (5, 220409727330834060), (5, 354040232764922), (5, 24638769350656419),
    (5, 3502266032098740), (5, 2801661142619953), (5, 941759303018255), (5, 59301358639187300),
    (5, 47295326865547232), (5, 1058387797719327), (5, 4786749231118520), (5, 2654597912604150),
    (5, 284250726757965671), (5, 934194752430110), (5, 15176429564443591), (5, 28920070330791775),
    (5, 54398297659242066), (5, 365545222590155), (5, 3736746268360494), (5, 1189682298273713),
    (5, 113596129169859900), (5, 3269273411814497), (5, 2293420578100210), (5, 2293314237566226),
    (5, 219695242413083848), (5, 1658950934590578), (5, 95906164917521487), (5, 3508427602515349),
    (5, 2467688697045377), (5, 2218415416712101), (5, 467932240690968), (5, 267123539468956253),
    (5, 24524471953237291), (5, 1517866840305002), (5, 46004008108845646), (5, 117374311345851),
    (5, 35912854068449413), (5, 35148593413759348), (5, 24758526500094726), (5, 2988002765825578),
    (5, 2109212948269666), (5, 20731914068925328), (5, 24524451412754260), (5, 583849657731714),
    (5, 44827126862559563), (5, 81025388343867572), (5, 46110553644487750), (5, 1071885177140487),
    (5, 1751548746250769), (5, 45994166419939027), (5, 220044537539582730), (5, 3853122957084787),
    (5, 4099307748975684), (5, 228916905642181787), (5, 3623951367147632), (5, 229850743504509291),
    (5, 1051248767595988), (5, 230097870939799544), (5, 237321085225005962), (5, 3619227983463527),
    (5, 29077093543569973), (5, 247944198552955959), (5, 1293173413771178), (5, 45877751623722062),
    (5, 1292924373279225), (5, 221095289197577252), (5, 701260368838797), (5, 27443294039989051),
    (5, 584667949239299), (5, 45059936132001746), (5, 2451812941729734), (5, 2451815523589486),
    (5, 29068995430287345), (5, 17043398445949428), (5, 2451815523881789), (5, 595608199903490),
    (5, 46123652946889212), (5, 2452061538627717), (5, 45186440988076231), (5, 35022449337249982),
    (5, 117942022401651), (5, 45994450531639396), (5, 24748705404345855), (5, 117196266447987),
    (5, 33630161992212793), (5, 4085881256392217), (5, 237555370619607516), (5, 1518295975168231),
    (5, 247717974769123685), (5, 1528698642494967), (5, 35732410723151110), (5, 3969060755800505),
    (5, 1635169528807745), (5, 33621422283138376), (5, 1239616382865708), (5, 24047284375034419),
    (5, 237391083107897023), (5, 2218772075115656), (5, 238722501517610859), (5, 220050823466956889),
    (5, 1518790386988757), (5, 247841782125615854), (5, 228683805822698677), (5, 584170591793515),
    (5, 3046142221719665), (5, 17281452685538009), (5, 2101716369327725), (5, 15656155454458234),
    (5, 116912121844749), (5, 17281450330228289), (5, 45882474926434562), (5, 583849668993096),
    (5, 17281450536027386), (5, 220044572836948100), (5, 3619227994267896), (5, 2569261640549399),
    (5, 45187043602940520), (5, 1634920758168922), (5, 24992882253886389), (5, 116912013755052),
    (5, 76587987676284160), (5, 36317961604382551), (5, 15654450536820524), (5, 15881133259172889),
    (5, 1239761107323326), (5, 24983432628323346), (5, 3035414054897557), (5, 4086911160837373),
    (5, 220875457639134183), (5, 233505228308955), (5, 2456252705291396), (5, 2456252175176802),
    (5, 588964154339741), (5, 117054707881404), (5, 588430872713796), (5, 33621422283082478),
    (5, 417148432621247), (5, 228800419817857371), (5, 2690466893968460), (5, 1176457434230732),
    (5, 461735576065), (5, 701580119245425), (5, 1518295969472233), (5, 26265699544166753),
    (5, 44379666243351032), (5, 28555391058153195), (5, 2461652534563729), (5, 1167734667329198),
    (5, 34553915585951207), (5, 17287343983829516), (5, 4035913421925803), (5, 28133825832011354),
    (5, 1239757196952917), (5, 17405360279296350), (5, 1751193422977385), (5, 220758296995676950),
    (5, 2452594459766586), (5, 17044394425205424), (5, 610063066512789), (5, 4036197533613379),
    (5, 2101858597099524), (5, 770335551646992), (5, 68173345370416569), (5, 15342031340186),
    (5, 3970858613409628), (5, 3387718517517344), (5, 17044342262264100), (5, 2868855587857216),
    (5, 4086023603503184), (5, 220745745355311201), (5, 33633745298704084), (5, 59324103326951094),
    (5, 21380967445908506), (5, 19782011281732), (5, 2568619925161768), (5, 2684997824267780),
    (5, 65024962550776613), (5, 44598717046245428), (5, 933946381592263), (5, 17043860181469578),
    (5, 65023471905579571), (5, 17750481494567907), (5, 49502981132506840), (5, 2218330505356912),
    (5, 818206231708753), (5, 22540391361316999), (5, 11562799552407644), (5, 12493101371815983),
    (5, 934905345497685), (5, 1057891835180561), (5, 20456279738516), (5, 237323073640557589),
    (5, 934194752420247), (5, 584311263566567), (5, 46824269644892450), (5, 47300440929896461),
    (5, 3107471856077400), (5, 954615356237520), (5, 267977878460066828), (5, 1293312551892445),
    (5, 76578987442382523), (5, 1050645030379170), (5, 1518754565857985), (5, 65955569571438397),
    (5, 2485979182818), (5, 3970858613409305), (5, 24527829658980028), (5, 1051071198659442),
    (5, 266414407826080335), (5, 25925546826660466), (5, 221095951040863708), (5, 233789280143292),
    (5, 37833740165419541), (5, 116735081671506), (5, 36538396781319500), (5, 81482879069454151),
    (5, 1751335478824216), (5, 2101680789563990), (5, 32920056853065875), (5, 11171043364269807),
    (5, 719656109456013), (5, 3691003048071084), (5, 24589476217318570), (5, 25565541793304812),
    (5, 77047432371971884), (5, 247244559975424935), (5, 1518683679135558), (5, 583885344631554),
    (5, 2290579662329942), (5, 238372320076231128), (5, 229925231676700978), (5, 2345523178336820),
    (5, 12491823009709844), (5, 37822016517429178), (5, 1544218212219423), (5, 4155566682146963),
    (5, 20148277549404972), (5, 2404687384206682), (5, 2471736387457293), (5, 3736672521646808),
    (5, 3736033367556099), (5, 3269522085237138), (5, 1985763512970160), (2, 52609)
  ]

private def trace34_P3P3 : List (ℕ × ℕ) :=
  [
    (5, 268177796343714290), (5, 3410619052959026), (5, 170783591528727454), (5, 230317041985102989),
    (5, 1709748734531888), (5, 230317041985115085), (5, 1709748734531888), (5, 4203077456596950),
    (5, 4320486622149925)
  ]

private def trace34_P6 : List (ℕ × ℕ) :=
  [
    (5, 90164469802910348), (5, 15413829548740383), (5, 61119476830304480), (5, 34437464983050886),
    (5, 53933703141618811), (5, 1518544631725251), (5, 2114859548334040), (5, 239313098834019847),
    (5, 2802904196081310), (5, 706940916582241), (5, 17047914402033433), (5, 53931465610633608),
    (5, 14131078491884139), (5, 1051817240667586), (5, 116912056607602), (5, 3279005901931781),
    (5, 8757498947364560), (5, 12154408476460917), (5, 2685033111708538), (5, 583991756822374),
    (5, 7946022270866560), (5, 4203703981142087), (5, 248177631688299228), (5, 3927702415720568),
    (5, 1520636918681147), (5, 4085916791596683), (5, 246193525155135585), (5, 7951583141400854),
    (5, 117196266424984), (5, 2814589231459697), (5, 1518189492395638), (5, 7354408691271176),
    (5, 116876726643169), (5, 229149748675559523), (5, 7475688813318830), (5, 230083625325254498),
    (5, 466973385463885), (5, 117907160737894), (5, 3455366659833528), (5, 42609082144272443),
    (5, 29427508552269914), (5, 4094051833779940), (5, 1167734830213424), (5, 116876585867467),
    (5, 1659070359685685), (5, 16114566464079613), (5, 15409117025534976), (5, 1050787270156732),
    (5, 3043158216393802), (5, 24994121989443117), (5, 13892244727455890), (5, 44830303001302846),
    (5, 3048767283822243), (5, 24982085166127307), (5, 770404381706606), (5, 1634423605946803),
    (5, 42621831785407200), (5, 42856585172736309), (5, 42958898544846082), (5, 1051535202603838),
    (5, 30359610855378452), (5, 1985514857261523), (5, 247360491145572809), (5, 2993649654363739),
    (5, 467933278788285), (5, 228449342587101455), (5, 818206286236973), (5, 246426993934111907),
    (5, 37780319979384802), (5, 2685956647226499), (5, 33153525502416058), (5, 2114382126720800),
    (5, 75644500075355331), (5, 2111663725013345), (5, 267698364075092394), (5, 17394099178145439),
    (5, 56187845224705362), (5, 35557323589801827), (5, 467116414236630), (5, 34101499855363962),
    (5, 4095046538593992), (5, 1518008939398660), (5, 1293031325126262), (5, 1518189513827164),
    (5, 116876683106794), (5, 3970105883930213), (5, 49976240303262608), (5, 2114208047881365),
    (5, 2127073370008259), (5, 221334070421187837), (5, 33853919155597649), (5, 3512545297381027),
    (5, 1709750230827168), (5, 2685352823410185), (5, 16347822061767859), (5, 246894160274601106),
    (5, 34511792717102835), (5, 3269060264238895), (5, 3045393457237344), (5, 228917167843507759),
    (5, 3978664808656656), (5, 2752190055023287), (5, 584595677883272), (5, 2754889645097587),
    (5, 15993840022026735), (5, 230317113692565070), (5, 2876879691143847), (5, 43431571194828304),
    (5, 700585732695370), (5, 117551578026255), (5, 117054112487399), (5, 2335398155416263),
    (1, 16)
  ]

private def trace34_DblSt : List (ℕ × ℕ) :=
  [
    (5, 130093709474549364), (5, 238108059058331942), (5, 52180541886353311), (5, 246659872600002781),
    (5, 33503305604220366), (5, 1641419910894338), (5, 38989786882399643), (5, 3972876861028044),
    (5, 934196957136046), (5, 23239450834622784), (5, 1167841307453989), (5, 1756932304018611),
    (5, 38056586445868611), (5, 3852732125228052), (5, 1751690672428810), (5, 34553772730066256),
    (5, 584737524497514), (5, 24397721632423660), (5, 1527668661863405), (5, 1654227614825096),
    (5, 37822446887895242), (5, 33410007480235777), (5, 37939852068880757), (5, 1751548908393866),
    (5, 47744401322624616), (5, 49976985979434224), (5, 247360636194230167), (5, 15992611370777763),
    (5, 65488175312798359), (5, 1634817475356445), (5, 3853087955705772), (5, 7237639771239708),
    (5, 934727753510980), (5, 3107507363089225), (5, 228916693290127233), (5, 11556740733824647),
    (5, 33620004875604000), (5, 1641384408023773), (5, 38873052482106982), (5, 11698227845885432),
    (5, 23937972295426707), (5, 28833858964338976), (5, 2345841756385328), (5, 228449590968368846),
    (5, 37945141928915765), (5, 828328802849388), (5, 700655096829307), (5, 30122587978563447),
    (5, 1709571191378374), (5, 228465217273215282), (5, 1292850330639122), (5, 246662925936330587),
    (5, 81014167087333463), (5, 1761244026193016), (5, 38080199859248334), (5, 3853463624259622),
    (5, 5488682808869136), (5, 136657733703497), (5, 34437038330707510), (5, 117764452580680),
    (5, 56616357800950306), (5, 35796048350318386), (5, 8292729059130436), (5, 11680506270361768),
    (5, 3268797231027177), (5, 2918431013652638), (5, 246265266755104729), (5, 16011185200039443),
    (5, 37896983269758016), (5, 1761208512113781), (5, 38756316677246481), (5, 1646143268131607),
    (5, 818350211279673), (5, 33269585213726474), (5, 27906589197446756), (5, 934230406841538),
    (5, 10623363131412264), (5, 21607404450219105), (5, 1752187954303556), (5, 7121330673480954),
    (5, 1528059315469554), (5, 2684926796367814), (5, 1058031951014288), (5, 2218418161048367),
    (5, 38756320573718699), (5, 1762522519197345), (5, 1527711349163019), (5, 221223245988932623),
    (5, 1634814324421839), (5, 131259610456407), (5, 1761941544390133), (5, 2806846474457331),
    (5, 823393333605519), (5, 2802619766442454), (5, 56616357800950314), (5, 58851498684780568),
    (5, 247360636194230167), (5, 2685033068188497), (5, 238139099949022490), (5, 417147153766894),
    (5, 823355724047839), (5, 1761244015390746), (5, 23464111643496395), (5, 1646107754167417),
    (5, 21718854443412788), (5, 1057892125514728), (5, 30593182135634823), (5, 1634995125409972),
    (5, 10572896933267398), (5, 3863813549925937), (5, 1634391398701618), (5, 2218024460659310),
    (5, 1293241621180359), (5, 3502551785402779), (5, 300276233412930), (5, 33269694326404753),
    (5, 65563035285029711), (5, 1658928294053400), (5, 78796248725630121), (5, 3863784431895367),
    (5, 1752188176609951), (5, 118404204763144), (5, 247593681679605089), (5, 6206988182093506),
    (5, 23230143864767251), (5, 300591656109099), (5, 14363195406201382), (5, 603595335123433),
    (5, 34437038330957398), (5, 584702010533324), (5, 3035982040616580), (5, 1985124099559074),
    (3, 183733463)
  ]

private def trace34_Star2 : List (ℕ × ℕ) :=
  [
    (5, 283995107298707792), (5, 28951089944297777), (5, 66772436446196953), (5, 47311318867780748),
    (5, 1051497642281833), (5, 68172888539139905), (5, 30585604956445268), (5, 247828303814274694),
    (5, 38055915623654084), (5, 228927111645628096), (5, 467826716134751), (5, 1997449615625126),
    (5, 1634601327042418), (5, 1207831264218), (5, 238255847941168495), (5, 2226370414982370),
    (5, 1202205055872339), (5, 115887175113995811), (5, 29651445642392470), (5, 246894144586655886),
    (5, 38989790825994332), (5, 229861270873246896), (5, 468110914283231), (5, 1997733640877390),
    (5, 1634601413477378), (5, 68173807094228058), (5, 4044369844515506), (5, 1401167910706316),
    (5, 117977583438961), (2, 115046)
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem ok_32_K2 :
    initCheck 32 [(31, 31)] [] trace32_K2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem ok_33_P4 :
    initCheck 33 [(31, 31), (31, 32), (32, 32)] ((32, 31) :: forb31B0) trace33_P4 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem ok_34_P4K2 :
    initCheck 34 [(31, 32), (31, 33), (32, 33), (33, 31)]
      ([(31, 31), (32, 31), (32, 32), (33, 32), (33, 33)] ++ forb31B0)
      trace34_P4K2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem ok_34_P3P3 :
    initCheck 34 [(31, 32), (31, 33), (32, 31), (33, 31)]
      ([(31, 31), (32, 32), (32, 33), (33, 32), (33, 33)] ++ forb31B0)
      trace34_P3P3 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem ok_34_P6 :
    initCheck 34 [(31, 31), (31, 32), (32, 32), (32, 33), (33, 33)]
      [(31, 33), (32, 31), (33, 31), (33, 32)]
      trace34_P6 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem ok_34_DblSt :
    initCheck 34 [(31, 31), (31, 32), (31, 33), (32, 33), (33, 33)]
      [(32, 31), (32, 32), (33, 31), (33, 32)]
      trace34_DblSt = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem ok_34_Star2 :
    initCheck 34 [(31, 31), (31, 32), (31, 33), (32, 32), (33, 33)]
      [(32, 31), (32, 33), (33, 31), (33, 32)]
      trace34_Star2 = true := by decide +kernel

/- ### Section 8: Excess-block classification and main refutations for `n = 32, 33, 34` -/

private lemma excess_deg_ge {n : ℕ} (hn : 32 ≤ n)
    {R : Fin n → Fin n → Bool} (h : ValidInc n R) (ht : HasTree n R)
    (p : Fin n) (hp : 31 ≤ p.val) :
    1 ≤ (univ.filter (fun l : Fin n => 31 ≤ l.val ∧ R p l = true)).card := by
  let S := univ.filter (fun l : Fin n => R p l = true)
  let S0 := S.filter (fun l => l.val < 8)
  let S1 := S.filter (fun l => 8 ≤ l.val ∧ l.val < 16)
  let SE := univ.filter (fun l : Fin n => 31 ≤ l.val ∧ R p l = true)
  have hsub : S ⊆ S0 ∪ (S1 ∪ SE) := by
    intro l hl
    have hRl : R p l = true := (mem_filter.mp hl).2
    by_cases hl16 : l.val < 16
    · by_cases hl8 : l.val < 8
      · exact mem_union_left _ (mem_filter.mpr ⟨hl, hl8⟩)
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hl, by omega, hl16⟩))
    · by_cases hl31 : l.val < 31
      · have ⟨hp31, _⟩ := treeEdge_lt_31 (internal_line_full hn h ht (by omega) hl31 hRl)
        omega
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by omega, hRl⟩))
  have hS0 : S0.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
    have ha' := mem_filter.mp ha; have hb' := mem_filter.mp hb
    exact half_bound_L hn h ht (Or.inr hp) (by omega) (by omega) (by omega)
      (mem_filter.mp ha'.1).2 (mem_filter.mp hb'.1).2
  have hS1 : S1.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
    have ha' := mem_filter.mp ha; have hb' := mem_filter.mp hb
    exact half_bound_L hn h ht (Or.inr hp) ha'.2.2 hb'.2.2 (by omega)
      (mem_filter.mp ha'.1).2 (mem_filter.mp hb'.1).2
  have hle : 3 ≤ S0.card + S1.card + SE.card := by
    calc 3 = S.card := (h.rows p).symm
      _ ≤ (S0 ∪ (S1 ∪ SE)).card := Finset.card_le_card hsub
      _ ≤ S0.card + (S1 ∪ SE).card := Finset.card_union_le _ _
      _ ≤ S0.card + (S1.card + SE.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = S0.card + S1.card + SE.card := by omega
  change 1 ≤ SE.card
  omega

private lemma excess_deg_ge2_of_noB0 {n : ℕ} (hn : 32 ≤ n)
    {R : Fin n → Fin n → Bool} (h : ValidInc n R) (ht : HasTree n R)
    (hnoB0 : ∀ l : Fin n, l.val < 8 → R ⟨31, by omega⟩ l = false) :
    2 ≤ (univ.filter (fun l : Fin n => 31 ≤ l.val ∧ R ⟨31, by omega⟩ l = true)).card := by
  let p : Fin n := ⟨31, by omega⟩
  let S := univ.filter (fun l : Fin n => R p l = true)
  let S1 := S.filter (fun l => 8 ≤ l.val ∧ l.val < 16)
  let SE := univ.filter (fun l : Fin n => 31 ≤ l.val ∧ R p l = true)
  have hsub : S ⊆ S1 ∪ SE := by
    intro l hl
    have hRl : R p l = true := (mem_filter.mp hl).2
    by_cases hl8 : l.val < 8
    · have hf := hnoB0 l hl8; rw [hRl] at hf; cases hf
    · by_cases hl16 : l.val < 16
      · exact mem_union_left _ (mem_filter.mpr ⟨hl, by omega, hl16⟩)
      · by_cases hl31 : l.val < 31
        · have ⟨hp31, _⟩ := treeEdge_lt_31 (internal_line_full hn h ht (by omega) hl31 hRl)
          dsimp [p] at hp31; omega
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by omega, hRl⟩)
  have hS1 : S1.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
    have ha' := mem_filter.mp ha; have hb' := mem_filter.mp hb
    exact half_bound_L hn h ht (Or.inr le_rfl) ha'.2.2 hb'.2.2 (by omega)
      (mem_filter.mp ha'.1).2 (mem_filter.mp hb'.1).2
  have hle : 3 ≤ S1.card + SE.card := by
    calc 3 = S.card := (h.rows p).symm
      _ ≤ (S1 ∪ SE).card := Finset.card_le_card hsub
      _ ≤ S1.card + SE.card := Finset.card_union_le _ _
  change 2 ≤ SE.card
  omega

private lemma refute_32 {R : Fin 32 → Fin 32 → Bool} (h : ValidInc 32 R) : False := by
  have hex : ∃ z₀ : Fin 32, R ⟨0, by omega⟩ z₀ = true := by
    obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (by rw [h.rows ⟨0, by omega⟩]; omega)
    exact ⟨z₀, (mem_filter.mp hz₀).2⟩
  obtain ⟨z₀, hz₀⟩ := hex
  obtain ⟨x₁, _, _, hx1_ne, _, hx1z, _⟩ := two_others (h.cols z₀) hz₀
  obtain ⟨σ, τ, hR', ht', _⟩ :=
    normalize_edge_tree (by omega : 32 ≤ 32) h ⟨0, by omega⟩ x₁ z₀ hx1_ne.symm hz₀ hx1z none
      (fun _ he => by cases he)
  let R' := fun x z => R (σ x) (τ z)
  have hdeg := excess_deg_ge (by omega : 32 ≤ 32) hR' ht' ⟨31, by omega⟩ le_rfl
  obtain ⟨l, hl⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hdeg)
  have hl' := mem_filter.mp hl
  have hl31 : l = ⟨31, by omega⟩ := Fin.ext (show l.val = 31 by omega)
  have h31 : R' ⟨31, by omega⟩ ⟨31, by omega⟩ = true := hl31 ▸ hl'.2.2
  exact initCheck_sound (by omega) (by omega) ok_32_K2 R' hR' ht'
    (fun e he => by
      simp only [List.mem_singleton] at he; subst he
      exact ⟨by omega, by omega, h31⟩)
    (fun _ hf => by cases hf)

private lemma refute_33 {R : Fin 33 → Fin 33 → Bool} (h : ValidInc 33 R) : False := by
  obtain ⟨x₀, x₁, z₀, pstar, hx01, hx0z, hx1z, hex0, hex1⟩ :=
    exists_common_excess (Or.inl rfl) h
  obtain ⟨σ, τ, hR', ht', hnoB0'⟩ :=
    normalize_edge_tree (by omega : 32 ≤ 33) h x₀ x₁ z₀ hx01 hx0z hx1z (some pstar)
      (fun p hp => by cases hp; exact ⟨hex0, hex1⟩)
  let R' := fun x z => R (σ x) (τ z)
  have hnoB0 : ∀ l : Fin 33, l.val < 8 → R' ⟨31, by omega⟩ l = false := hnoB0' pstar rfl
  have hdeg31 := excess_deg_ge2_of_noB0 (by omega : 32 ≤ 33) hR' ht' hnoB0
  have hne3132 : (⟨31, by omega⟩ : Fin 33) ≠ ⟨32, by omega⟩ :=
    fun e => by have := congrArg Fin.val e; dsimp at this; omega
  have h31_both : R' ⟨31, by omega⟩ ⟨31, by omega⟩ = true ∧
      R' ⟨31, by omega⟩ ⟨32, by omega⟩ = true := by
    let S := univ.filter (fun l : Fin 33 => 31 ≤ l.val ∧ R' ⟨31, by omega⟩ l = true)
    have hsub : S ⊆ ({⟨31, by omega⟩, ⟨32, by omega⟩} : Finset (Fin 33)) := by
      intro l hl
      have hl' := (mem_filter.mp hl).2.1
      simp only [mem_insert, mem_singleton]
      by_cases h1 : l.val = 31
      · exact Or.inl (Fin.ext h1)
      · exact Or.inr (Fin.ext (show l.val = 32 by omega))
    have h2 : ({⟨31, by omega⟩, ⟨32, by omega⟩} : Finset (Fin 33)).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
    have hS2 : 2 ≤ S.card := hdeg31
    have heq : S = {⟨31, by omega⟩, ⟨32, by omega⟩} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [h2]; exact hS2)
    have hm1 : (⟨31, by omega⟩ : Fin 33) ∈ S := by rw [heq]; simp
    have hm2 : (⟨32, by omega⟩ : Fin 33) ∈ S := by rw [heq]; simp
    exact ⟨(mem_filter.mp hm1).2.2, (mem_filter.mp hm2).2.2⟩
  have hdeg32 := excess_deg_ge (by omega : 32 ≤ 33) hR' ht' ⟨32, by omega⟩ (show 31 ≤ 32 by omega)
  obtain ⟨l32, hl32⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hdeg32)
  have hl32' := mem_filter.mp hl32
  have hl32_cases : l32 = ⟨31, by omega⟩ ∨ l32 = ⟨32, by omega⟩ := by
    by_cases h1 : l32.val = 31
    · exact Or.inl (Fin.ext h1)
    · exact Or.inr (Fin.ext (show l32.val = 32 by omega))
  let ρ : Equiv.Perm (Fin 33) :=
    if l32 = ⟨32, by omega⟩ then Equiv.refl _
    else Equiv.swap ⟨31, by omega⟩ ⟨32, by omega⟩
  let R'' := fun x z => R' x (ρ z)
  have hR'' : ValidInc 33 R'' := hR'.perm (Equiv.refl _) ρ
  have hρ_lt : ∀ z : Fin 33, z.val < 31 → ρ z = z := by
    intro z hz
    dsimp [ρ]
    split_ifs
    · rfl
    · exact Equiv.swap_apply_of_ne_of_ne (fun e => by have := congrArg Fin.val e; dsimp at this; omega)
        (fun e => by have := congrArg Fin.val e; dsimp at this; omega)
  have ht'' : HasTree 33 R'' := by
    intro x z hte
    obtain ⟨_, hz31⟩ := treeEdge_lt_31 hte
    dsimp [R'']
    rw [hρ_lt z hz31]
    exact ht' x z hte
  have hnoB0'' : ∀ l : Fin 33, l.val < 8 → R'' ⟨31, by omega⟩ l = false := by
    intro l hl8; dsimp [R'']; rw [hρ_lt l (by omega)]; exact hnoB0 l hl8
  have h31_31 : R'' ⟨31, by omega⟩ ⟨31, by omega⟩ = true := by
    dsimp [R'', ρ]; split_ifs
    · exact h31_both.1
    · rw [Equiv.swap_apply_left]; exact h31_both.2
  have h31_32 : R'' ⟨31, by omega⟩ ⟨32, by omega⟩ = true := by
    dsimp [R'', ρ]; split_ifs
    · exact h31_both.2
    · rw [Equiv.swap_apply_right]; exact h31_both.1
  have h32_32 : R'' ⟨32, by omega⟩ ⟨32, by omega⟩ = true := by
    dsimp [R'', ρ]
    split_ifs with hcase
    · have hr := hl32'.2.2; rw [hcase] at hr; exact hr
    · rw [Equiv.swap_apply_right]
      rcases hl32_cases with h1 | h2
      · have hr := hl32'.2.2; rw [h1] at hr; exact hr
      · exact (hcase h2).elim
  have h32_31 : R'' ⟨32, by omega⟩ ⟨31, by omega⟩ = false := by
    cases h1 : R'' ⟨32, by omega⟩ ⟨31, by omega⟩
    · rfl
    · exact (hR''.no_4cycle hne3132 hne3132 h31_31 h1 h31_32 h32_32).elim
  exact initCheck_sound (by omega) (by omega) ok_33_P4 R'' hR'' ht''
    (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact ⟨by omega, by omega, h31_31⟩
      · exact ⟨by omega, by omega, h31_32⟩
      · exact ⟨by omega, by omega, h32_32⟩)
    (fun e hf => by
      simp only [forb31B0, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by omega, by omega, Or.inr (by omega), Or.inr le_rfl, h32_31⟩
      · exact ⟨by omega, by omega, Or.inr le_rfl, Or.inl (by omega), hnoB0'' ⟨0, by omega⟩ (show 0 < 8 by omega)⟩
      · exact ⟨by omega, by omega, Or.inr le_rfl, Or.inl (by omega), hnoB0'' ⟨1, by omega⟩ (show 1 < 8 by omega)⟩
      · exact ⟨by omega, by omega, Or.inr le_rfl, Or.inl (by omega), hnoB0'' ⟨2, by omega⟩ (show 2 < 8 by omega)⟩
      · exact ⟨by omega, by omega, Or.inr le_rfl, Or.inl (by omega), hnoB0'' ⟨3, by omega⟩ (show 3 < 8 by omega)⟩
      · exact ⟨by omega, by omega, Or.inr le_rfl, Or.inl (by omega), hnoB0'' ⟨4, by omega⟩ (show 4 < 8 by omega)⟩
      · exact ⟨by omega, by omega, Or.inr le_rfl, Or.inl (by omega), hnoB0'' ⟨5, by omega⟩ (show 5 < 8 by omega)⟩
      · exact ⟨by omega, by omega, Or.inr le_rfl, Or.inl (by omega), hnoB0'' ⟨6, by omega⟩ (show 6 < 8 by omega)⟩
      · exact ⟨by omega, by omega, Or.inr le_rfl, Or.inl (by omega), hnoB0'' ⟨7, by omega⟩ (show 7 < 8 by omega)⟩)

-- Finite 3x3 excess-block classifier for n = 34 (verified over all 512 matrices by decide +kernel)
private def bit3 (m : Fin 512) (p l : Fin 3) : Bool :=
  m.val.testBit (3 * p.val + l.val)

private def perms3List : List (Fin 3 × Fin 3 × Fin 3) :=
  [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]

private def applyPerm3 (t : Fin 3 × Fin 3 × Fin 3) (i : Fin 3) : Fin 3 :=
  match i.val with
  | 0 => t.1
  | 1 => t.2.1
  | _ => t.2.2

private def ok3x3 (m : Fin 512) : Bool :=
  let r0 := (if bit3 m 0 0 then 1 else 0) + (if bit3 m 0 1 then 1 else 0) + (if bit3 m 0 2 then 1 else 0)
  let r1 := (if bit3 m 1 0 then 1 else 0) + (if bit3 m 1 1 then 1 else 0) + (if bit3 m 1 2 then 1 else 0)
  let r2 := (if bit3 m 2 0 then 1 else 0) + (if bit3 m 2 1 then 1 else 0) + (if bit3 m 2 2 then 1 else 0)
  let c0 := (if bit3 m 0 0 then 1 else 0) + (if bit3 m 1 0 then 1 else 0) + (if bit3 m 2 0 then 1 else 0)
  let c1 := (if bit3 m 0 1 then 1 else 0) + (if bit3 m 1 1 then 1 else 0) + (if bit3 m 2 1 then 1 else 0)
  let c2 := (if bit3 m 0 2 then 1 else 0) + (if bit3 m 1 2 then 1 else 0) + (if bit3 m 2 2 then 1 else 0)
  let no4 := (List.finRange 3).all fun p1 => (List.finRange 3).all fun p2 =>
    (List.finRange 3).all fun l1 => (List.finRange 3).all fun l2 =>
      !(p1 != p2 && l1 != l2 && bit3 m p1 l1 && bit3 m p2 l1 && bit3 m p1 l2 && bit3 m p2 l2)
  let no6 := perms3List.all fun ps => perms3List.all fun ls =>
    let p0 := applyPerm3 ps 0; let p1 := applyPerm3 ps 1; let p2 := applyPerm3 ps 2
    let l0 := applyPerm3 ls 0; let l1 := applyPerm3 ls 1; let l2 := applyPerm3 ls 2
    !(bit3 m p0 l0 && bit3 m p1 l0 && bit3 m p1 l1 && bit3 m p2 l1 && bit3 m p2 l2 && bit3 m p0 l2)
  decide (2 ≤ r0) && decide (1 ≤ r1) && decide (1 ≤ r2) &&
    decide (1 ≤ c0) && decide (1 ≤ c1) && decide (1 ≤ c2) && no4 && no6

private def matchMask (m : Fin 512) (tgt : Fin 512) (fix0 tr : Bool) : Bool :=
  let pList := if fix0 then [(0, 1, 2), (0, 2, 1)] else perms3List
  pList.any fun ps => perms3List.any fun ls =>
    (List.finRange 3).all fun p => (List.finRange 3).all fun l =>
      let val := if tr then bit3 m (applyPerm3 ls l) (applyPerm3 ps p)
        else bit3 m (applyPerm3 ps p) (applyPerm3 ls l)
      val == bit3 tgt p l

-- Canonical 9-bit codes (bit 3*p + l):
-- P4K2:  (0,1),(0,2),(1,2),(2,0)       -> 2 + 4 + 32 + 64 = 102
-- P3P3:  (0,1),(0,2),(1,0),(2,0)       -> 2 + 4 + 8 + 64 = 78
-- P6:    (0,0),(0,1),(1,1),(1,2),(2,2) -> 1 + 2 + 16 + 32 + 256 = 307
-- DblSt: (0,0),(0,1),(0,2),(1,2),(2,2) -> 1 + 2 + 4 + 32 + 256 = 295
-- Star2: (0,0),(0,1),(0,2),(1,1),(2,2) -> 1 + 2 + 4 + 16 + 256 = 279
private def classify3x3Bool (m : Fin 512) : Bool :=
  matchMask m ⟨102, by decide⟩ true false ||
  matchMask m ⟨78, by decide⟩ true false ||
  matchMask m ⟨307, by decide⟩ false false ||
  matchMask m ⟨295, by decide⟩ false false ||
  matchMask m ⟨279, by decide⟩ false false ||
  matchMask m ⟨279, by decide⟩ false true

set_option maxHeartbeats 1600000 in
private theorem classify3x3_dec :
    ∀ m : Fin 512, ok3x3 m = true → classify3x3Bool m = true := by
  decide +kernel

private def pack3 (a b c : Bool) : ℕ :=
  (if a then 1 else 0) + (if b then 2 else 0) + (if c then 4 else 0)

private lemma pack3_lt (a b c : Bool) : pack3 a b c < 8 := by
  cases a <;> cases b <;> cases c <;> decide

private lemma testBit_pack3 (a b c : Bool) (j : Fin 3) :
    (pack3 a b c).testBit j.val = match j.val with | 0 => a | 1 => b | _ => c := by
  revert a b c j
  decide

private lemma testBit_add_mul_eight {a b k : ℕ} (ha : a < 8) :
    (a + 8 * b).testBit k = if k < 3 then a.testBit k else b.testBit (k - 3) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  split_ifs with hk
  · rw [Nat.testBit_eq_decide_div_mod_eq]
    have hmod : (a + 8 * b) / 2 ^ k % 2 = a / 2 ^ k % 2 := by
      interval_cases k <;> omega
    rw [hmod]
  · rw [Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : (a + 8 * b) / 2 ^ k = b / 2 ^ (k - 3) := by
      have hk3 : k = 3 + (k - 3) := by omega
      have h8 : (a + 8 * b) / 2 ^ 3 = b := by omega
      conv_lhs => rw [hk3, Nat.pow_add, ← Nat.div_div_eq_div_mul, h8]
    rw [hdiv]

private noncomputable def perm3OfTuple (t : Fin 3 × Fin 3 × Fin 3) (ht : t ∈ perms3List) : Equiv.Perm (Fin 3) :=
  let f := applyPerm3 t
  have hbij : Function.Bijective f := by
    have hall : ∀ x ∈ perms3List, Function.Injective (applyPerm3 x) := by decide
    exact Finite.injective_iff_bijective.mp (hall t ht)
  Equiv.ofBijective f hbij

private def liftTail3 (ρ : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 34) where
  toFun x := if hx : 31 ≤ x.val then ⟨31 + (ρ ⟨x.val - 31, by omega⟩).val, by omega⟩ else x
  invFun x := if hx : 31 ≤ x.val then ⟨31 + (ρ.symm ⟨x.val - 31, by omega⟩).val, by omega⟩ else x
  left_inv x := by
    apply Fin.ext
    by_cases hx : 31 ≤ x.val
    · have h1 : 31 ≤ 31 + (ρ ⟨x.val - 31, by omega⟩).val := by omega
      simp only [hx, ↓reduceDIte, h1]
      have h2 : (⟨31 + (ρ ⟨x.val - 31, by omega⟩).val - 31, by omega⟩ : Fin 3) =
          ρ ⟨x.val - 31, by omega⟩ :=
        Fin.ext (show 31 + (ρ ⟨x.val - 31, by omega⟩).val - 31 = (ρ ⟨x.val - 31, by omega⟩).val by omega)
      rw [h2, ρ.symm_apply_apply]
      dsimp; omega
    · simp [hx]
  right_inv x := by
    apply Fin.ext
    by_cases hx : 31 ≤ x.val
    · have h1 : 31 ≤ 31 + (ρ.symm ⟨x.val - 31, by omega⟩).val := by omega
      simp only [hx, ↓reduceDIte, h1]
      have h2 : (⟨31 + (ρ.symm ⟨x.val - 31, by omega⟩).val - 31, by omega⟩ : Fin 3) =
          ρ.symm ⟨x.val - 31, by omega⟩ :=
        Fin.ext (show 31 + (ρ.symm ⟨x.val - 31, by omega⟩).val - 31 = (ρ.symm ⟨x.val - 31, by omega⟩).val by omega)
      rw [h2, ρ.apply_symm_apply]
      dsimp; omega
    · simp [hx]

private lemma liftTail3_lt (ρ : Equiv.Perm (Fin 3)) (x : Fin 34) (hx : x.val < 31) :
    liftTail3 ρ x = x := by
  apply Fin.ext
  dsimp [liftTail3]
  simp [show ¬ (31 ≤ x.val) by omega]

private lemma liftTail3_ge (ρ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    liftTail3 ρ ⟨31 + i.val, by omega⟩ = ⟨31 + (ρ i).val, by omega⟩ := by
  apply Fin.ext
  dsimp [liftTail3]
  have h31 : 31 ≤ 31 + i.val := by omega
  simp only [h31, ↓reduceDIte]
  have hi : (⟨31 + i.val - 31, by omega⟩ : Fin 3) = i :=
    Fin.ext (show 31 + i.val - 31 = i.val by omega)
  rw [hi]

private lemma hasTree_liftTail3 {R : Fin 34 → Fin 34 → Bool} (ht : HasTree 34 R)
    (σ τ : Equiv.Perm (Fin 3)) :
    HasTree 34 (fun x z => R (liftTail3 σ x) (liftTail3 τ z)) := by
  intro x z hte
  obtain ⟨hx31, hz31⟩ := treeEdge_lt_31 hte
  change R (liftTail3 σ x) (liftTail3 τ z) = true
  rw [liftTail3_lt σ x hx31, liftTail3_lt τ z hz31]
  exact ht x z hte

private lemma extract_matchMask {m tgt : Fin 512} {fix0 tr : Bool}
    (h : matchMask m tgt fix0 tr = true) :
    ∃ (σ τ : Equiv.Perm (Fin 3)),
      (fix0 = true → σ 0 = 0) ∧
      ∀ p l : Fin 3, (if tr then bit3 m (τ l) (σ p) else bit3 m (σ p) (τ l)) = bit3 tgt p l := by
  unfold matchMask at h
  rw [List.any_eq_true] at h
  obtain ⟨ps, hps_mem, hls⟩ := h
  rw [List.any_eq_true] at hls
  obtain ⟨ls, hls_mem, hall⟩ := hls
  have hps_in : ps ∈ perms3List := by
    cases fix0
    · rw [if_neg Bool.false_ne_true] at hps_mem; exact hps_mem
    · rw [if_pos rfl] at hps_mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hps_mem
      rcases hps_mem with rfl | rfl <;> decide
  refine ⟨perm3OfTuple ps hps_in, perm3OfTuple ls hls_mem, ?_, ?_⟩
  · intro hfix
    subst hfix
    rw [if_pos rfl] at hps_mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hps_mem
    rcases hps_mem with rfl | rfl <;> rfl
  · intro p l
    have hp := List.all_eq_true.mp hall p (List.mem_finRange p)
    have hl := List.all_eq_true.mp hp l (List.mem_finRange l)
    simpa [perm3OfTuple, beq_iff_eq] using hl

private lemma refute_34_case {R : Fin 34 → Fin 34 → Bool} (hR : ValidInc 34 R) (ht : HasTree 34 R)
    (tgt : Fin 512) (hm : ∀ p l : Fin 3, R ⟨31 + p.val, by omega⟩ ⟨31 + l.val, by omega⟩ = bit3 tgt p l)
    (extraEdges extraForbs : List (ℕ × ℕ)) (tr : List (ℕ × ℕ))
    (hchk : initCheck 34 extraEdges extraForbs tr = true)
    (he_spec : ∀ e ∈ extraEdges, 31 ≤ e.1 ∧ e.1 < 34 ∧ 31 ≤ e.2 ∧ e.2 < 34 ∧
      tgt.val.testBit (3 * (e.1 - 31) + (e.2 - 31)) = true)
    (hf_spec : ∀ e ∈ extraForbs,
      (31 ≤ e.1 ∧ e.1 < 34 ∧ 31 ≤ e.2 ∧ e.2 < 34 ∧
        tgt.val.testBit (3 * (e.1 - 31) + (e.2 - 31)) = false) ∨
      (e.1 = 31 ∧ e.2 < 8 ∧ ∀ h2 : e.2 < 34, R ⟨31, by decide⟩ ⟨e.2, h2⟩ = false)) : False := by
  exact initCheck_sound (by omega) (by omega) hchk R hR ht
    (fun e he => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := he_spec e he
      refine ⟨h2, h4, ?_⟩
      have hR' := hm ⟨e.1 - 31, by omega⟩ ⟨e.2 - 31, by omega⟩
      change R ⟨31 + (e.1 - 31), by omega⟩ ⟨31 + (e.2 - 31), by omega⟩ =
        tgt.val.testBit (3 * (e.1 - 31) + (e.2 - 31)) at hR'
      have he1 : (⟨31 + (e.1 - 31), by omega⟩ : Fin 34) = ⟨e.1, h2⟩ :=
        Fin.ext (show 31 + (e.1 - 31) = e.1 by omega)
      have he2 : (⟨31 + (e.2 - 31), by omega⟩ : Fin 34) = ⟨e.2, h4⟩ :=
        Fin.ext (show 31 + (e.2 - 31) = e.2 by omega)
      rw [he1, he2] at hR'
      exact hR'.trans h5)
    (fun e hf => by
      rcases hf_spec e hf with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3⟩
      · refine ⟨h2, h4, Or.inr h1, Or.inr h3, ?_⟩
        have hR' := hm ⟨e.1 - 31, by omega⟩ ⟨e.2 - 31, by omega⟩
        change R ⟨31 + (e.1 - 31), by omega⟩ ⟨31 + (e.2 - 31), by omega⟩ =
          tgt.val.testBit (3 * (e.1 - 31) + (e.2 - 31)) at hR'
        have he1 : (⟨31 + (e.1 - 31), by omega⟩ : Fin 34) = ⟨e.1, h2⟩ :=
          Fin.ext (show 31 + (e.1 - 31) = e.1 by omega)
        have he2 : (⟨31 + (e.2 - 31), by omega⟩ : Fin 34) = ⟨e.2, h4⟩ :=
          Fin.ext (show 31 + (e.2 - 31) = e.2 by omega)
        rw [he1, he2] at hR'
        exact hR'.trans h5
      · refine ⟨by omega, by omega, Or.inr (by omega), Or.inl (by omega), ?_⟩
        have he1 : (⟨e.1, by omega⟩ : Fin 34) = ⟨31, by decide⟩ := Fin.ext h1
        rw [he1]
        exact h3 (by omega))

private lemma refute_34 {R : Fin 34 → Fin 34 → Bool} (h : ValidInc 34 R) : False := by
  obtain ⟨x₀, x₁, z₀, pstar, hx01, hx0z, hx1z, hex0, hex1⟩ :=
    exists_common_excess (Or.inr rfl) h
  obtain ⟨σ, τ, hR', ht', hnoB0'⟩ :=
    normalize_edge_tree (by omega : 32 ≤ 34) h x₀ x₁ z₀ hx01 hx0z hx1z (some pstar)
      (fun p hp => by cases hp; exact ⟨hex0, hex1⟩)
  let R' := fun x z => R (σ x) (τ z)
  have hnoB0 : ∀ l : Fin 34, l.val < 8 → R' ⟨31, by omega⟩ l = false := hnoB0' pstar rfl
  let M (p l : Fin 3) : Bool := R' ⟨31 + p.val, by omega⟩ ⟨31 + l.val, by omega⟩
  let r0p := pack3 (M 0 0) (M 0 1) (M 0 2)
  let r1p := pack3 (M 1 0) (M 1 1) (M 1 2)
  let r2p := pack3 (M 2 0) (M 2 1) (M 2 2)
  let codeNat : ℕ := r0p + 8 * (r1p + 8 * r2p)
  have hcode_lt : codeNat < 512 := by
    have h0 := pack3_lt (M 0 0) (M 0 1) (M 0 2)
    have h1 := pack3_lt (M 1 0) (M 1 1) (M 1 2)
    have h2 := pack3_lt (M 2 0) (M 2 1) (M 2 2)
    dsimp [codeNat, r0p, r1p, r2p]
    omega
  let m : Fin 512 := ⟨codeNat, hcode_lt⟩
  have hbit3 : ∀ p l : Fin 3, bit3 m p l = M p l := by
    intro p l
    rcases p with ⟨pv, hpv⟩
    rcases l with ⟨lv, hlv⟩
    dsimp only [bit3, m, codeNat, r0p, r1p, r2p]
    rw [testBit_add_mul_eight (pack3_lt _ _ _)]
    interval_cases pv
    · simp only [Nat.mul_zero, Nat.zero_add, hlv, ↓reduceIte]
      have := testBit_pack3 (M 0 0) (M 0 1) (M 0 2) ⟨lv, hlv⟩
      dsimp only at this
      rw [this]
      interval_cases lv <;> rfl
    · simp only [show ¬ (3 * 1 + lv < 3) by omega, ↓reduceIte,
        show 3 * 1 + lv - 3 = lv by omega]
      rw [testBit_add_mul_eight (pack3_lt _ _ _)]
      simp only [hlv, ↓reduceIte]
      have := testBit_pack3 (M 1 0) (M 1 1) (M 1 2) ⟨lv, hlv⟩
      dsimp only at this
      rw [this]
      interval_cases lv <;> rfl
    · simp only [show ¬ (3 * 2 + lv < 3) by omega, ↓reduceIte,
        show 3 * 2 + lv - 3 = 3 + lv by omega]
      rw [testBit_add_mul_eight (pack3_lt _ _ _)]
      simp only [show ¬ (3 + lv < 3) by omega, ↓reduceIte,
        show 3 + lv - 3 = lv by omega]
      have := testBit_pack3 (M 2 0) (M 2 1) (M 2 2) ⟨lv, hlv⟩
      dsimp only at this
      rw [this]
      interval_cases lv <;> rfl
  have hrow_card : ∀ p : Fin 3,
      ((if M p 0 then 1 else 0) + (if M p 1 then 1 else 0) + (if M p 2 then 1 else 0)) =
      (univ.filter (fun l : Fin 34 => 31 ≤ l.val ∧ R' ⟨31 + p.val, by omega⟩ l = true)).card := by
    intro p
    let S := univ.filter (fun l : Fin 34 => 31 ≤ l.val ∧ R' ⟨31 + p.val, by omega⟩ l = true)
    let f : Fin 3 → Fin 34 := fun l => ⟨31 + l.val, by omega⟩
    have hf_inj : Function.Injective f :=
      fun a b e => Fin.ext (by have := congrArg (Fin.val : Fin 34 → ℕ) e; dsimp [f] at this; omega)
    have hS_eq : S = ((univ : Finset (Fin 3)).filter (fun l => M p l = true)).image f := by
      ext l
      simp only [S, mem_filter, mem_univ, true_and, mem_image, f, M]
      constructor
      · rintro ⟨hl31, hRl⟩
        refine ⟨⟨l.val - 31, by omega⟩, ?_, Fin.ext (show 31 + (l.val - 31) = l.val by omega)⟩
        have hle : (⟨31 + (l.val - 31), by omega⟩ : Fin 34) = l :=
          Fin.ext (show 31 + (l.val - 31) = l.val by omega)
        change R' ⟨31 + p.val, by omega⟩ ⟨31 + (l.val - 31), by omega⟩ = true
        rw [hle]
        exact hRl
      · rintro ⟨j, hj, rfl⟩
        exact ⟨show 31 ≤ 31 + j.val by omega, hj⟩
    change _ = S.card
    rw [hS_eq, Finset.card_image_of_injective _ hf_inj]
    have h3 : ((univ : Finset (Fin 3)).filter (fun l => M p l = true)).card =
        (if M p 0 then 1 else 0) + (if M p 1 then 1 else 0) + (if M p 2 then 1 else 0) := by
      rw [Finset.card_filter, Fin.sum_univ_three]
    rw [h3]
  have hcol_card : ∀ l : Fin 3,
      ((if M 0 l then 1 else 0) + (if M 1 l then 1 else 0) + (if M 2 l then 1 else 0)) =
      (univ.filter (fun p : Fin 34 => 31 ≤ p.val ∧ R' p ⟨31 + l.val, by omega⟩ = true)).card := by
    intro l
    let S := univ.filter (fun p : Fin 34 => 31 ≤ p.val ∧ R' p ⟨31 + l.val, by omega⟩ = true)
    let f : Fin 3 → Fin 34 := fun p => ⟨31 + p.val, by omega⟩
    have hf_inj : Function.Injective f :=
      fun a b e => Fin.ext (by have := congrArg (Fin.val : Fin 34 → ℕ) e; dsimp [f] at this; omega)
    have hS_eq : S = ((univ : Finset (Fin 3)).filter (fun p => M p l = true)).image f := by
      ext p
      simp only [S, mem_filter, mem_univ, true_and, mem_image, f, M]
      constructor
      · rintro ⟨hp31, hRp⟩
        refine ⟨⟨p.val - 31, by omega⟩, ?_, Fin.ext (show 31 + (p.val - 31) = p.val by omega)⟩
        have hpe : (⟨31 + (p.val - 31), by omega⟩ : Fin 34) = p :=
          Fin.ext (show 31 + (p.val - 31) = p.val by omega)
        change R' ⟨31 + (p.val - 31), by omega⟩ ⟨31 + l.val, by omega⟩ = true
        rw [hpe]
        exact hRp
      · rintro ⟨j, hj, rfl⟩
        exact ⟨show 31 ≤ 31 + j.val by omega, hj⟩
    change _ = S.card
    rw [hS_eq, Finset.card_image_of_injective _ hf_inj]
    have h3 : ((univ : Finset (Fin 3)).filter (fun p => M p l = true)).card =
        (if M 0 l then 1 else 0) + (if M 1 l then 1 else 0) + (if M 2 l then 1 else 0) := by
      rw [Finset.card_filter, Fin.sum_univ_three]
    rw [h3]
  have hr0 : 2 ≤ (if M 0 0 then 1 else 0) + (if M 0 1 then 1 else 0) + (if M 0 2 then 1 else 0) := by
    rw [hrow_card 0]
    exact excess_deg_ge2_of_noB0 (by omega : 32 ≤ 34) hR' ht' hnoB0
  have hr1 : 1 ≤ (if M 1 0 then 1 else 0) + (if M 1 1 then 1 else 0) + (if M 1 2 then 1 else 0) := by
    rw [hrow_card 1]
    exact excess_deg_ge (by omega : 32 ≤ 34) hR' ht' ⟨32, by omega⟩ (show 31 ≤ 32 by omega)
  have hr2 : 1 ≤ (if M 2 0 then 1 else 0) + (if M 2 1 then 1 else 0) + (if M 2 2 then 1 else 0) := by
    rw [hrow_card 2]
    exact excess_deg_ge (by omega : 32 ≤ 34) hR' ht' ⟨33, by omega⟩ (show 31 ≤ 33 by omega)
  have hcol_ge : ∀ l : Fin 3,
      1 ≤ (univ.filter (fun p : Fin 34 => 31 ≤ p.val ∧ R' p ⟨31 + l.val, by omega⟩ = true)).card := by
    intro l
    obtain ⟨hdv, hdt⟩ := hR'.dual_tree (by omega : 32 ≤ 34) ht'
    have hdeg := excess_deg_ge (by omega : 32 ≤ 34) hdv hdt ⟨31 + l.val, by omega⟩
      (show 31 ≤ 31 + l.val by omega)
    change 1 ≤ (univ.filter (fun p : Fin 34 => 31 ≤ p.val ∧
        R' ((dualPEquiv 34 (by omega)).symm p) (dualPEquiv 34 (by omega) ⟨31 + l.val, by omega⟩) = true)).card at hdeg
    have hdl := dualPEquiv_fix (by omega : 32 ≤ 34) ⟨31 + l.val, by omega⟩
      (Or.inr (show 31 ≤ 31 + l.val by omega))
    have heq : univ.filter (fun p : Fin 34 => 31 ≤ p.val ∧
        R' ((dualPEquiv 34 (by omega)).symm p) (dualPEquiv 34 (by omega) ⟨31 + l.val, by omega⟩) = true) =
        univ.filter (fun p : Fin 34 => 31 ≤ p.val ∧ R' p ⟨31 + l.val, by omega⟩ = true) := by
      ext p
      simp only [mem_filter, mem_univ, true_and]
      constructor <;> rintro ⟨hp, hinc⟩
      · have hdp := dualPEquiv_symm_fix (by omega : 32 ≤ 34) p (Or.inr hp)
        rw [hdp, hdl] at hinc; exact ⟨hp, hinc⟩
      · have hdp := dualPEquiv_symm_fix (by omega : 32 ≤ 34) p (Or.inr hp)
        rw [hdp, hdl]; exact ⟨hp, hinc⟩
    rw [heq] at hdeg
    exact hdeg
  have hc0 : 1 ≤ (if M 0 0 then 1 else 0) + (if M 1 0 then 1 else 0) + (if M 2 0 then 1 else 0) := by
    rw [hcol_card 0]; exact hcol_ge 0
  have hc1 : 1 ≤ (if M 0 1 then 1 else 0) + (if M 1 1 then 1 else 0) + (if M 2 1 then 1 else 0) := by
    rw [hcol_card 1]; exact hcol_ge 1
  have hc2 : 1 ≤ (if M 0 2 then 1 else 0) + (if M 1 2 then 1 else 0) + (if M 2 2 then 1 else 0) := by
    rw [hcol_card 2]; exact hcol_ge 2
  have hok : ok3x3 m = true := by
    unfold ok3x3
    simp only [hbit3, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨hr0, hr1⟩, hr2⟩, hc0⟩, hc1⟩, hc2⟩, ?_⟩, ?_⟩
    · rw [List.all_eq_true]; intro p1 _
      rw [List.all_eq_true]; intro p2 _
      rw [List.all_eq_true]; intro l1 _
      rw [List.all_eq_true]; intro l2 _
      cases h1 : (p1 != p2 && l1 != l2 && M p1 l1 && M p2 l1 && M p1 l2 && M p2 l2)
      · rfl
      · exfalso
        simp only [Bool.and_eq_true, bne_iff_ne] at h1
        rcases h1 with ⟨⟨⟨⟨⟨hp12, hl12⟩, h1'⟩, h2'⟩, h3'⟩, h4'⟩
        have hp' : (⟨31 + p1.val, by omega⟩ : Fin 34) ≠ ⟨31 + p2.val, by omega⟩ :=
          fun e => hp12 (Fin.ext (by have := congrArg (Fin.val : Fin 34 → ℕ) e; dsimp at this; omega))
        have hl' : (⟨31 + l1.val, by omega⟩ : Fin 34) ≠ ⟨31 + l2.val, by omega⟩ :=
          fun e => hl12 (Fin.ext (by have := congrArg (Fin.val : Fin 34 → ℕ) e; dsimp at this; omega))
        exact hR'.no_4cycle hp' hl' h1' h2' h3' h4'
    · rw [List.all_eq_true]; intro ps hps
      rw [List.all_eq_true]; intro ls hls
      cases h1 : (M (applyPerm3 ps 0) (applyPerm3 ls 0) && M (applyPerm3 ps 1) (applyPerm3 ls 0) &&
          M (applyPerm3 ps 1) (applyPerm3 ls 1) && M (applyPerm3 ps 2) (applyPerm3 ls 1) &&
          M (applyPerm3 ps 2) (applyPerm3 ls 2) && M (applyPerm3 ps 0) (applyPerm3 ls 2))
      · rfl
      · exfalso
        simp only [Bool.and_eq_true] at h1
        rcases h1 with ⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩
        let σp := perm3OfTuple ps hps
        let τl := perm3OfTuple ls hls
        have hne_p01 : (⟨31 + (σp 0).val, by omega⟩ : Fin 34) ≠ ⟨31 + (σp 1).val, by omega⟩ :=
          fun e => (by decide : (0 : Fin 3) ≠ 1) (σp.injective (Fin.ext (by have := congrArg (Fin.val : Fin 34 → ℕ) e; dsimp at this; omega)))
        have hne_p02 : (⟨31 + (σp 0).val, by omega⟩ : Fin 34) ≠ ⟨31 + (σp 2).val, by omega⟩ :=
          fun e => (by decide : (0 : Fin 3) ≠ 2) (σp.injective (Fin.ext (by have := congrArg (Fin.val : Fin 34 → ℕ) e; dsimp at this; omega)))
        have hne_p12 : (⟨31 + (σp 1).val, by omega⟩ : Fin 34) ≠ ⟨31 + (σp 2).val, by omega⟩ :=
          fun e => (by decide : (1 : Fin 3) ≠ 2) (σp.injective (Fin.ext (by have := congrArg (Fin.val : Fin 34 → ℕ) e; dsimp at this; omega)))
        have hne_l01 : (⟨31 + (τl 0).val, by omega⟩ : Fin 34) ≠ ⟨31 + (τl 1).val, by omega⟩ :=
          fun e => (by decide : (0 : Fin 3) ≠ 1) (τl.injective (Fin.ext (by have := congrArg (Fin.val : Fin 34 → ℕ) e; dsimp at this; omega)))
        exact hR'.no_6cycle hne_p01 hne_p02 hne_p12 hne_l01 e1 e2 e3 e4 e5 e6
  have hcls := classify3x3_dec m hok
  unfold classify3x3Bool at hcls
  simp only [Bool.or_eq_true] at hcls
  rcases hcls with ((((hC1 | hC2) | hC3) | hC4) | hC5) | hC6
  · -- Case 1: P4 + K2 (with σ 0 = 0, preserving forbid(31, B0))
    obtain ⟨σ3, τ3, hσ0, hmatch⟩ := extract_matchMask hC1
    let R'' := fun x z => R' (liftTail3 σ3 x) (liftTail3 τ3 z)
    have hR'' : ValidInc 34 R'' := hR'.perm (liftTail3 σ3) (liftTail3 τ3)
    have ht'' : HasTree 34 R'' := hasTree_liftTail3 ht' σ3 τ3
    have hnoB0'' : ∀ l : Fin 34, l.val < 8 → R'' ⟨31, by decide⟩ l = false := by
      intro l hl8
      change R' (liftTail3 σ3 ⟨31, by decide⟩) (liftTail3 τ3 l) = false
      have h31 : liftTail3 σ3 ⟨31, by decide⟩ = ⟨31, by decide⟩ := by
        apply Fin.ext
        have h0 := congrArg (Fin.val : Fin 34 → ℕ) (liftTail3_ge σ3 0)
        dsimp only at h0
        rw [hσ0 rfl] at h0
        exact h0
      rw [h31, liftTail3_lt τ3 l (by omega)]
      exact hnoB0 l hl8
    have hm'' : ∀ p l : Fin 3, R'' ⟨31 + p.val, by omega⟩ ⟨31 + l.val, by omega⟩ = bit3 ⟨102, by decide⟩ p l := by
      intro p l; dsimp [R'']; rw [liftTail3_ge σ3 p, liftTail3_ge τ3 l]
      have h1 := hmatch p l; rw [if_neg Bool.false_ne_true, hbit3] at h1; exact h1
    exact refute_34_case hR'' ht'' ⟨102, by decide⟩ hm''
      [(31, 32), (31, 33), (32, 33), (33, 31)]
      ([(31, 31), (32, 31), (32, 32), (33, 32), (33, 33)] ++ forb31B0)
      trace34_P4K2 ok_34_P4K2
      (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl <;> decide)
      (by intro e hf; simp only [forb31B0, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
          · exact Or.inl (by decide)
          · exact Or.inl (by decide)
          · exact Or.inl (by decide)
          · exact Or.inl (by decide)
          · exact Or.inl (by decide)
          · exact Or.inr ⟨rfl, by decide, fun _ => hnoB0'' ⟨0, by decide⟩ (show 0 < 8 by omega)⟩
          · exact Or.inr ⟨rfl, by decide, fun _ => hnoB0'' ⟨1, by decide⟩ (show 1 < 8 by omega)⟩
          · exact Or.inr ⟨rfl, by decide, fun _ => hnoB0'' ⟨2, by decide⟩ (show 2 < 8 by omega)⟩
          · exact Or.inr ⟨rfl, by decide, fun _ => hnoB0'' ⟨3, by decide⟩ (show 3 < 8 by omega)⟩
          · exact Or.inr ⟨rfl, by decide, fun _ => hnoB0'' ⟨4, by decide⟩ (show 4 < 8 by omega)⟩
          · exact Or.inr ⟨rfl, by decide, fun _ => hnoB0'' ⟨5, by decide⟩ (show 5 < 8 by omega)⟩
          · exact Or.inr ⟨rfl, by decide, fun _ => hnoB0'' ⟨6, by decide⟩ (show 6 < 8 by omega)⟩
          · exact Or.inr ⟨rfl, by decide, fun _ => hnoB0'' ⟨7, by decide⟩ (show 7 < 8 by omega)⟩)
  · -- Case 2: P3 + P3 (with σ 0 = 0, preserving forbid(31, B0))
    obtain ⟨σ3, τ3, hσ0, hmatch⟩ := extract_matchMask hC2
    let R'' := fun x z => R' (liftTail3 σ3 x) (liftTail3 τ3 z)
    have hR'' : ValidInc 34 R'' := hR'.perm (liftTail3 σ3) (liftTail3 τ3)
    have ht'' : HasTree 34 R'' := hasTree_liftTail3 ht' σ3 τ3
    have hnoB0'' : ∀ l : Fin 34, l.val < 8 → R'' ⟨31, by decide⟩ l = false := by
      intro l hl8
      change R' (liftTail3 σ3 ⟨31, by decide⟩) (liftTail3 τ3 l) = false
      have h31 : liftTail3 σ3 ⟨31, by decide⟩ = ⟨31, by decide⟩ := by
        apply Fin.ext
        have h0 := congrArg (Fin.val : Fin 34 → ℕ) (liftTail3_ge σ3 0)
        dsimp only at h0
        rw [hσ0 rfl] at h0
        exact h0
      rw [h31, liftTail3_lt τ3 l (by omega)]
      exact hnoB0 l hl8
    have hm'' : ∀ p l : Fin 3, R'' ⟨31 + p.val, by omega⟩ ⟨31 + l.val, by omega⟩ = bit3 ⟨78, by decide⟩ p l := by
      intro p l; dsimp [R'']; rw [liftTail3_ge σ3 p, liftTail3_ge τ3 l]
      have h1 := hmatch p l; rw [if_neg Bool.false_ne_true, hbit3] at h1; exact h1
    exact refute_34_case hR'' ht'' ⟨78, by decide⟩ hm''
      [(31, 32), (31, 33), (32, 31), (33, 31)]
      ([(31, 31), (32, 32), (32, 33), (33, 32), (33, 33)] ++ forb31B0)
      trace34_P3P3 ok_34_P3P3
      (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl <;> decide)
      (by intro e hf; simp only [forb31B0, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
          · exact Or.inl (by decide)
          · exact Or.inl (by decide)
          · exact Or.inl (by decide)
          · exact Or.inl (by decide)
          · exact Or.inl (by decide)
          · exact Or.inr ⟨rfl, by decide, fun _ => hnoB0'' ⟨0, by decide⟩ (show 0 < 8 by omega)⟩
          · exact Or.inr ⟨rfl, by decide, fun _ => hnoB0'' ⟨1, by decide⟩ (show 1 < 8 by omega)⟩
          · exact Or.inr ⟨rfl, by decide, fun _ => hnoB0'' ⟨2, by decide⟩ (show 2 < 8 by omega)⟩
          · exact Or.inr ⟨rfl, by decide, fun _ => hnoB0'' ⟨3, by decide⟩ (show 3 < 8 by omega)⟩
          · exact Or.inr ⟨rfl, by decide, fun _ => hnoB0'' ⟨4, by decide⟩ (show 4 < 8 by omega)⟩
          · exact Or.inr ⟨rfl, by decide, fun _ => hnoB0'' ⟨5, by decide⟩ (show 5 < 8 by omega)⟩
          · exact Or.inr ⟨rfl, by decide, fun _ => hnoB0'' ⟨6, by decide⟩ (show 6 < 8 by omega)⟩
          · exact Or.inr ⟨rfl, by decide, fun _ => hnoB0'' ⟨7, by decide⟩ (show 7 < 8 by omega)⟩)
  · -- Case 3: P6
    obtain ⟨σ3, τ3, _, hmatch⟩ := extract_matchMask hC3
    let R'' := fun x z => R' (liftTail3 σ3 x) (liftTail3 τ3 z)
    have hR'' : ValidInc 34 R'' := hR'.perm (liftTail3 σ3) (liftTail3 τ3)
    have ht'' : HasTree 34 R'' := hasTree_liftTail3 ht' σ3 τ3
    have hm'' : ∀ p l : Fin 3, R'' ⟨31 + p.val, by omega⟩ ⟨31 + l.val, by omega⟩ = bit3 ⟨307, by decide⟩ p l := by
      intro p l; dsimp [R'']; rw [liftTail3_ge σ3 p, liftTail3_ge τ3 l]
      have h1 := hmatch p l; rw [if_neg Bool.false_ne_true, hbit3] at h1; exact h1
    exact refute_34_case hR'' ht'' ⟨307, by decide⟩ hm''
      [(31, 31), (31, 32), (32, 32), (32, 33), (33, 33)]
      [(31, 33), (32, 31), (33, 31), (33, 32)]
      trace34_P6 ok_34_P6
      (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl <;> decide)
      (by intro e hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl | rfl <;> exact Or.inl (by decide))
  · -- Case 4: Double-star
    obtain ⟨σ3, τ3, _, hmatch⟩ := extract_matchMask hC4
    let R'' := fun x z => R' (liftTail3 σ3 x) (liftTail3 τ3 z)
    have hR'' : ValidInc 34 R'' := hR'.perm (liftTail3 σ3) (liftTail3 τ3)
    have ht'' : HasTree 34 R'' := hasTree_liftTail3 ht' σ3 τ3
    have hm'' : ∀ p l : Fin 3, R'' ⟨31 + p.val, by omega⟩ ⟨31 + l.val, by omega⟩ = bit3 ⟨295, by decide⟩ p l := by
      intro p l; dsimp [R'']; rw [liftTail3_ge σ3 p, liftTail3_ge τ3 l]
      have h1 := hmatch p l; rw [if_neg Bool.false_ne_true, hbit3] at h1; exact h1
    exact refute_34_case hR'' ht'' ⟨295, by decide⟩ hm''
      [(31, 31), (31, 32), (31, 33), (32, 33), (33, 33)]
      [(32, 31), (32, 32), (33, 31), (33, 32)]
      trace34_DblSt ok_34_DblSt
      (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl <;> decide)
      (by intro e hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl | rfl <;> exact Or.inl (by decide))
  · -- Case 5: Star + 2
    obtain ⟨σ3, τ3, _, hmatch⟩ := extract_matchMask hC5
    let R'' := fun x z => R' (liftTail3 σ3 x) (liftTail3 τ3 z)
    have hR'' : ValidInc 34 R'' := hR'.perm (liftTail3 σ3) (liftTail3 τ3)
    have ht'' : HasTree 34 R'' := hasTree_liftTail3 ht' σ3 τ3
    have hm'' : ∀ p l : Fin 3, R'' ⟨31 + p.val, by omega⟩ ⟨31 + l.val, by omega⟩ = bit3 ⟨279, by decide⟩ p l := by
      intro p l; dsimp [R'']; rw [liftTail3_ge σ3 p, liftTail3_ge τ3 l]
      have h1 := hmatch p l; rw [if_neg Bool.false_ne_true, hbit3] at h1; exact h1
    exact refute_34_case hR'' ht'' ⟨279, by decide⟩ hm''
      [(31, 31), (31, 32), (31, 33), (32, 32), (33, 33)]
      [(32, 31), (32, 33), (33, 31), (33, 32)]
      trace34_Star2 ok_34_Star2
      (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl <;> decide)
      (by intro e hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl | rfl <;> exact Or.inl (by decide))
  · -- Case 6: DualStar -> transpose to Star + 2 via dual_tree!
    obtain ⟨σ3, τ3, _, hmatch⟩ := extract_matchMask hC6
    obtain ⟨hdv, hdt⟩ := hR'.dual_tree (by omega : 32 ≤ 34) ht'
    let Rd : Fin 34 → Fin 34 → Bool := fun x z =>
      R' ((dualPEquiv 34 (by omega)).symm z) (dualPEquiv 34 (by omega) x)
    let R'' := fun x z => Rd (liftTail3 σ3 x) (liftTail3 τ3 z)
    have hR'' : ValidInc 34 R'' := hdv.perm (liftTail3 σ3) (liftTail3 τ3)
    have ht'' : HasTree 34 R'' := hasTree_liftTail3 hdt σ3 τ3
    have hm'' : ∀ p l : Fin 3, R'' ⟨31 + p.val, by omega⟩ ⟨31 + l.val, by omega⟩ = bit3 ⟨279, by decide⟩ p l := by
      intro p l
      dsimp [R'', Rd]
      rw [liftTail3_ge σ3 p, liftTail3_ge τ3 l]
      have hd1 := dualPEquiv_fix (by omega : 32 ≤ 34) ⟨31 + (σ3 p).val, by omega⟩
        (Or.inr (show 31 ≤ 31 + (σ3 p).val by omega))
      have hd2 := dualPEquiv_symm_fix (by omega : 32 ≤ 34) ⟨31 + (τ3 l).val, by omega⟩
        (Or.inr (show 31 ≤ 31 + (τ3 l).val by omega))
      rw [hd1, hd2]
      have h1 := hmatch p l
      rw [if_pos rfl, hbit3] at h1
      exact h1
    exact refute_34_case hR'' ht'' ⟨279, by decide⟩ hm''
      [(31, 31), (31, 32), (31, 33), (32, 32), (33, 33)]
      [(32, 31), (32, 33), (33, 31), (33, 32)]
      trace34_Star2 ok_34_Star2
      (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl <;> decide)
      (by intro e hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl | rfl <;> exact Or.inl (by decide))

end Erdos64SmallOrderCages

theorem OMA.solution :
    OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2_H1_R1.H1 := by
  intro n hlo hhi R hrows hcols hpair hsq _
  have hvalid : Erdos64SmallOrderCages.ValidInc n R := ⟨hrows, hcols, hpair, hsq⟩
  have hcases : n = 32 ∨ n = 33 ∨ n = 34 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact Erdos64SmallOrderCages.refute_32 hvalid
  · exact Erdos64SmallOrderCages.refute_33 hvalid
  · exact Erdos64SmallOrderCages.refute_34 hvalid
