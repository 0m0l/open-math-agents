import OMAReductions.R_arxiv_2211_14482_R1
import Mathlib

/-!
# Proof of `arxiv-2211.14482.R1.H1`

Proves the existence of the growth constant `growth > 1` for corner-to-corner self-avoiding rook
paths on the `(l + 1) × (l + 1)` grid (`Tendsto (fun l => C(l)^(1/l^2)) atTop (𝓝 growth)`):
1. Upper bound `C(l) ≤ 5^((l+1)^2)` via an injective local-direction encoding into `Grid (l+1) → Fin 5`.
2. Monotonicity `C(l) ≤ C(l+1)` by extending each walk two steps from `(l, l)` to `(l+1, l+1)`.
3. Supermultiplicativity `C(a)^(k^2) ≤ C(k*(a+1) - 1)` for every odd `k` via a vertex-disjoint
   snake tiling of `k × k` reflected copies of the `(a+1) × (a+1)` grid.
4. Convergence of `g(l) = C(l)^(1/(l+1)^2)` to `sSup (Set.range g) > 1`, transferred to
   `C(l)^(1/l^2) = g(l)^(((l+1)/l)^2)`.
-/

open Filter
open scoped Topology

private abbrev Grid (s : ℕ) := Fin s × Fin s

private def adj {s : ℕ} (a b : Grid s) : Prop :=
  ((a.1.val : ℤ) - (b.1.val : ℤ)).natAbs +
    ((a.2.val : ℤ) - (b.2.val : ℤ)).natAbs = 1

private def WalkSet (l : ℕ) : Set (List (Grid (l + 1))) :=
  {p | p.Nodup ∧ p.IsChain adj ∧
    p.head? = some (0, 0) ∧ p.getLast? = some (Fin.last l, Fin.last l)}

private noncomputable def walkCount (l : ℕ) : ℕ :=
  (WalkSet l).ncard

-- Section 1: Injective encoding into `Grid s → Fin 5` and upper bound

private def dirOf {s : ℕ} (a b : Grid s) : Fin 5 :=
  if b.1.val = a.1.val + 1 ∧ b.2 = a.2 then 0
  else if a.1.val = b.1.val + 1 ∧ b.2 = a.2 then 1
  else if b.2.val = a.2.val + 1 ∧ b.1 = a.1 then 2
  else if a.2.val = b.2.val + 1 ∧ b.1 = a.1 then 3
  else 4

private lemma dirOf_ne_four_of_adj {s : ℕ} {a b : Grid s} (h : adj a b) : dirOf a b ≠ 4 := by
  unfold adj at h
  unfold dirOf
  split_ifs with h0 h1 h2 h3
  · decide
  · decide
  · decide
  · decide
  · exfalso
    have h1eq : a.1 = b.1 ↔ a.1.val = b.1.val := Fin.ext_iff
    have h2eq : a.2 = b.2 ↔ a.2.val = b.2.val := Fin.ext_iff
    omega

private lemma eq_of_adj_of_dirOf_eq {s : ℕ} {a b₁ b₂ : Grid s}
    (h₁ : adj a b₁) (_h₂ : adj a b₂) (hd : dirOf a b₁ = dirOf a b₂) : b₁ = b₂ := by
  have hne := dirOf_ne_four_of_adj h₁
  have hcase : ∀ (d : Fin 5) (b : Grid s), dirOf a b = d → d ≠ 4 →
      (d = 0 ∧ b.1.val = a.1.val + 1 ∧ b.2 = a.2) ∨
      (d = 1 ∧ a.1.val = b.1.val + 1 ∧ b.2 = a.2) ∨
      (d = 2 ∧ b.2.val = a.2.val + 1 ∧ b.1 = a.1) ∨
      (d = 3 ∧ a.2.val = b.2.val + 1 ∧ b.1 = a.1) := by
    intro d b hdb hd4
    unfold dirOf at hdb
    split_ifs at hdb with c0 c1 c2 c3
    · exact Or.inl ⟨hdb.symm, c0⟩
    · exact Or.inr (Or.inl ⟨hdb.symm, c1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hdb.symm, c2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hdb.symm, c3⟩))
    · exact False.elim (hd4 hdb.symm)
  rcases hcase _ b₁ rfl hne with ⟨hd0, h1x, h1y⟩ | ⟨hd1, h1x, h1y⟩ | ⟨hd2, h1y, h1x⟩ | ⟨hd3, h1y, h1x⟩
  · rcases hcase _ b₂ hd.symm hne with ⟨_, h2x, h2y⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩
    · exact Prod.ext (Fin.ext (by omega)) (h1y.trans h2y.symm)
    · exact False.elim ((by decide : (0 : Fin 5) ≠ 1) (hd0.symm.trans he))
    · exact False.elim ((by decide : (0 : Fin 5) ≠ 2) (hd0.symm.trans he))
    · exact False.elim ((by decide : (0 : Fin 5) ≠ 3) (hd0.symm.trans he))
  · rcases hcase _ b₂ hd.symm hne with ⟨he, _, _⟩ | ⟨_, h2x, h2y⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩
    · exact False.elim ((by decide : (1 : Fin 5) ≠ 0) (hd1.symm.trans he))
    · exact Prod.ext (Fin.ext (by omega)) (h1y.trans h2y.symm)
    · exact False.elim ((by decide : (1 : Fin 5) ≠ 2) (hd1.symm.trans he))
    · exact False.elim ((by decide : (1 : Fin 5) ≠ 3) (hd1.symm.trans he))
  · rcases hcase _ b₂ hd.symm hne with ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨_, h2y, h2x⟩ | ⟨he, _, _⟩
    · exact False.elim ((by decide : (2 : Fin 5) ≠ 0) (hd2.symm.trans he))
    · exact False.elim ((by decide : (2 : Fin 5) ≠ 1) (hd2.symm.trans he))
    · exact Prod.ext (h1x.trans h2x.symm) (Fin.ext (by omega))
    · exact False.elim ((by decide : (2 : Fin 5) ≠ 3) (hd2.symm.trans he))
  · rcases hcase _ b₂ hd.symm hne with ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨_, h2y, h2x⟩
    · exact False.elim ((by decide : (3 : Fin 5) ≠ 0) (hd3.symm.trans he))
    · exact False.elim ((by decide : (3 : Fin 5) ≠ 1) (hd3.symm.trans he))
    · exact False.elim ((by decide : (3 : Fin 5) ≠ 2) (hd3.symm.trans he))
    · exact Prod.ext (h1x.trans h2x.symm) (Fin.ext (by omega))

private def encodeList {s : ℕ} : List (Grid s) → Grid s → Fin 5
  | [], _ => 4
  | [_], _ => 4
  | a :: b :: rest, v => if v = a then dirOf a b else encodeList (b :: rest) v

private lemma encodeList_eq_four_of_notMem {s : ℕ} :
    ∀ (p : List (Grid s)) (v : Grid s), v ∉ p → encodeList p v = 4
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | a :: b :: rest, v, hv => by
    have hne : v ≠ a := fun h => hv (h ▸ List.mem_cons_self)
    have hmem : v ∉ b :: rest := fun h => hv (List.mem_cons_of_mem a h)
    simp only [encodeList, if_neg hne]
    exact encodeList_eq_four_of_notMem (b :: rest) v hmem

private lemma encodeList_inj {s : ℕ} :
    ∀ (p₁ p₂ : List (Grid s)) (start : Grid s),
      p₁.Nodup → p₁.IsChain adj → p₁.head? = some start →
      p₂.Nodup → p₂.IsChain adj → p₂.head? = some start →
      encodeList p₁ = encodeList p₂ → p₁ = p₂
  | [], _, _, _, _, hh1, _, _, _, _ => by simp at hh1
  | [a], p₂, start, _, _, hh1, _, hc2, hh2, heq => by
    have ha : a = start := Option.some.inj (by simpa using hh1)
    subst a
    cases p₂ with
    | nil => simp at hh2
    | cons a₂ rest₂ =>
      have ha₂ : a₂ = start := Option.some.inj (by simpa using hh2)
      subst a₂
      cases rest₂ with
      | nil => rfl
      | cons b₂ r₂ =>
        have h1 : encodeList [start] start = 4 := rfl
        have h2 : encodeList (start :: b₂ :: r₂) start = dirOf start b₂ := by simp [encodeList]
        have hadj : adj start b₂ := (List.isChain_cons_cons.mp hc2).1
        have hcon := congrFun heq start
        rw [h1, h2] at hcon
        exact False.elim (dirOf_ne_four_of_adj hadj hcon.symm)
  | a₁ :: b₁ :: r₁, p₂, start, hnd1, hc1, hh1, hnd2, hc2, hh2, heq => by
    have ha₁ : a₁ = start := Option.some.inj (by simpa using hh1)
    subst a₁
    cases p₂ with
    | nil => simp at hh2
    | cons a₂ rest₂ =>
      have ha₂ : a₂ = start := Option.some.inj (by simpa using hh2)
      subst a₂
      cases rest₂ with
      | nil =>
        have h1 : encodeList (start :: b₁ :: r₁) start = dirOf start b₁ := by simp [encodeList]
        have h2 : encodeList [start] start = 4 := rfl
        have hadj : adj start b₁ := (List.isChain_cons_cons.mp hc1).1
        have hcon := congrFun heq start
        rw [h1, h2] at hcon
        exact False.elim (dirOf_ne_four_of_adj hadj hcon)
      | cons b₂ r₂ =>
        have hadj1 : adj start b₁ := (List.isChain_cons_cons.mp hc1).1
        have hadj2 : adj start b₂ := (List.isChain_cons_cons.mp hc2).1
        have hdir : dirOf start b₁ = dirOf start b₂ := by
          have h := congrFun heq start
          simpa [encodeList] using h
        have hb : b₁ = b₂ := eq_of_adj_of_dirOf_eq hadj1 hadj2 hdir
        subst b₂
        have hnd1' := List.nodup_cons.mp hnd1
        have hnd2' := List.nodup_cons.mp hnd2
        have htail_eq : encodeList (b₁ :: r₁) = encodeList (b₁ :: r₂) := by
          funext v
          by_cases hv : v = start
          · subst hv
            rw [encodeList_eq_four_of_notMem _ _ hnd1'.1,
              encodeList_eq_four_of_notMem _ _ hnd2'.1]
          · have h := congrFun heq v
            simpa [encodeList, hv] using h
        have hrec := encodeList_inj (b₁ :: r₁) (b₁ :: r₂) b₁
          hnd1'.2 (List.isChain_cons_cons.mp hc1).2 rfl
          hnd2'.2 (List.isChain_cons_cons.mp hc2).2 rfl htail_eq
        exact congrArg (List.cons start) hrec

private lemma walkSet_finite (l : ℕ) : (WalkSet l).Finite := by
  have hinj : Function.Injective (fun p : WalkSet l => encodeList p.val) := by
    intro p₁ p₂ h
    exact Subtype.ext (encodeList_inj p₁.val p₂.val (0, 0)
      p₁.property.1 p₁.property.2.1 p₁.property.2.2.1
      p₂.property.1 p₂.property.2.1 p₂.property.2.2.1 h)
  have : Finite (WalkSet l) := Finite.of_injective _ hinj
  exact Set.toFinite (WalkSet l)

private lemma walkCount_le (l : ℕ) : walkCount l ≤ 5 ^ ((l + 1) ^ 2) := by
  have hinj : Function.Injective (fun p : WalkSet l => encodeList p.val) := by
    intro p₁ p₂ h
    exact Subtype.ext (encodeList_inj p₁.val p₂.val (0, 0)
      p₁.property.1 p₁.property.2.1 p₁.property.2.2.1
      p₂.property.1 p₂.property.2.1 p₂.property.2.2.1 h)
  unfold walkCount
  rw [← Nat.card_coe_set_eq]
  have hle := Nat.card_le_card_of_injective _ hinj
  have hcard : Nat.card (Grid (l + 1) → Fin 5) = 5 ^ ((l + 1) ^ 2) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, sq]
  exact hle.trans_eq hcard

-- Section 2: Base cases and monotonicity `walkCount l ≤ walkCount (l + 1)`

private lemma walkCount_zero_pos : 1 ≤ walkCount 0 := by
  have hmem : ([(0, 0)] : List (Grid 1)) ∈ WalkSet 0 := by
    refine ⟨by simp, by simp, rfl, by simp [Fin.last]⟩
  have hfin := walkSet_finite 0
  unfold walkCount
  exact Set.ncard_pos hfin |>.mpr ⟨_, hmem⟩

private lemma walkCount_one_ge_two : 2 ≤ walkCount 1 := by
  let p₁ : List (Grid 2) := [(0, 0), (1, 0), (1, 1)]
  let p₂ : List (Grid 2) := [(0, 0), (0, 1), (1, 1)]
  have hp₁ : p₁ ∈ WalkSet 1 := by
    refine ⟨by decide, ?_, rfl, rfl⟩
    simp [p₁, adj]
  have hp₂ : p₂ ∈ WalkSet 1 := by
    refine ⟨by decide, ?_, rfl, rfl⟩
    simp [p₂, adj]
  have hne : p₁ ≠ p₂ := by decide
  have hsub : ({p₁, p₂} : Set (List (Grid 2))) ⊆ WalkSet 1 := by
    intro x hx
    rcases hx with rfl | rfl
    · exact hp₁
    · exact hp₂
  have hpair : ({p₁, p₂} : Set (List (Grid 2))).ncard = 2 := by
    rw [Set.ncard_pair hne]
  rw [← hpair]
  exact Set.ncard_le_ncard hsub (walkSet_finite 1)

private lemma isChain_append_of_adj {α : Type*} {R : α → α → Prop} :
    ∀ {l₁ l₂ : List α}, l₁.IsChain R → l₂.IsChain R →
      (∀ a b, l₁.getLast? = some a → l₂.head? = some b → R a b) →
      (l₁ ++ l₂).IsChain R
  | [], _, _, h2, _ => by simpa using h2
  | [a], [], _, _, _ => by simp
  | [a], b :: r₂, _, h2, hjoin => by
    simp only [List.singleton_append, List.isChain_cons_cons]
    exact ⟨hjoin a b rfl rfl, h2⟩
  | a :: b :: r₁, l₂, h1, h2, hjoin => by
    simp only [List.cons_append, List.isChain_cons_cons]
    have ⟨hab, hr₁⟩ := List.isChain_cons_cons.mp h1
    refine ⟨hab, isChain_append_of_adj hr₁ h2 ?_⟩
    intro x y hx hy
    apply hjoin x y _ hy
    simpa using hx

private def liftGrid {l : ℕ} (v : Grid (l + 1)) : Grid (l + 2) :=
  (v.1.castSucc, v.2.castSucc)

private lemma liftGrid_inj {l : ℕ} : Function.Injective (@liftGrid l) := by
  intro a b h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact Prod.ext (Fin.castSucc_injective _ h1) (Fin.castSucc_injective _ h2)

private lemma walkCount_le_succ (l : ℕ) : walkCount l ≤ walkCount (l + 1) := by
  let ext (p : List (Grid (l + 1))) : List (Grid (l + 2)) :=
    p.map liftGrid ++ [(Fin.last (l + 1), (Fin.last l).castSucc), (Fin.last (l + 1), Fin.last (l + 1))]
  have hmem : ∀ p ∈ WalkSet l, ext p ∈ WalkSet (l + 1) := by
    intro p ⟨hnd, hch, hhead, hlast⟩
    have hp_ne : p ≠ [] := by intro h; simp [h] at hhead
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hnd.map liftGrid_inj, ?_, ?_⟩
      · simp [Fin.ext_iff]
      · intro x hx y hy hxy
        rcases List.mem_map.mp hx with ⟨v, _, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · have hv := v.1.isLt
          have h1 := congrArg (fun z : Grid (l + 2) => z.1.val) hxy
          simp [liftGrid, Fin.last] at h1
          omega
        · have hv := v.1.isLt
          have h1 := congrArg (fun z : Grid (l + 2) => z.1.val) hxy
          simp [liftGrid, Fin.last] at h1
          omega
    · refine isChain_append_of_adj ?_ ?_ ?_
      · exact List.isChain_map_of_isChain (f := liftGrid)
          (fun a b hab => by simpa [adj, liftGrid] using hab) hch
      · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        unfold adj
        simp [Fin.last]
      · intro a b ha hb
        have ha' : a = liftGrid (Fin.last l, Fin.last l) := by
          rw [List.getLast?_map, hlast] at ha
          exact Option.some.inj ha.symm
        have hb' : b = (Fin.last (l + 1), (Fin.last l).castSucc) :=
          Option.some.inj (by simpa using hb.symm)
        subst ha'; subst hb'
        unfold adj
        simp [liftGrid, Fin.last]
    · have hne_map : p.map liftGrid ≠ [] := by simp [hp_ne]
      rw [List.head?_append_of_ne_nil _ hne_map, List.head?_map, hhead]
      rfl
    · rw [List.getLast?_append_of_ne_nil _ (by simp)]
      rfl
  have hinj : Set.InjOn ext (WalkSet l) := by
    intro p₁ _ p₂ _ h
    have hmap : p₁.map liftGrid = p₂.map liftGrid := List.append_cancel_right h
    exact List.map_injective_iff.mpr liftGrid_inj hmap
  unfold walkCount
  have hsub : ext '' WalkSet l ⊆ WalkSet (l + 1) := by
    rintro _ ⟨p, hp, rfl⟩; exact hmem p hp
  rw [← hinj.ncard_image]
  exact Set.ncard_le_ncard hsub (walkSet_finite (l + 1))

private lemma walkCount_mono {a b : ℕ} (h : a ≤ b) : walkCount a ≤ walkCount b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (walkCount_le_succ _)

private lemma walkCount_pos (l : ℕ) : 0 < walkCount l :=
  lt_of_lt_of_le (by decide : 0 < 1) (walkCount_zero_pos.trans (walkCount_mono (Nat.zero_le l)))

-- Section 3: Odd-k snake tiling `walkCount a ^ (k * k) ≤ walkCount (k * (a + 1) - 1)`

private def snakeRow (k : ℕ) (t : Fin (k * k)) : ℕ := t.val / k

private def snakeCol (k : ℕ) (t : Fin (k * k)) : ℕ :=
  if (t.val / k) % 2 = 0 then t.val % k else k - 1 - t.val % k

private lemma snakeRow_lt {k : ℕ} (_hk : 0 < k) (t : Fin (k * k)) : snakeRow k t < k := by
  unfold snakeRow
  exact Nat.div_lt_of_lt_mul t.isLt

private lemma snakeCol_lt {k : ℕ} (hk : 0 < k) (t : Fin (k * k)) : snakeCol k t < k := by
  unfold snakeCol
  have hmod : t.val % k < k := Nat.mod_lt _ hk
  split_ifs <;> omega

private lemma snake_inj {k : ℕ} (hk : 0 < k) {t₁ t₂ : Fin (k * k)}
    (hr : snakeRow k t₁ = snakeRow k t₂) (hc : snakeCol k t₁ = snakeCol k t₂) : t₁ = t₂ := by
  unfold snakeRow at hr
  unfold snakeCol at hc
  have hm1 : t₁.val % k < k := Nat.mod_lt _ hk
  have hm2 : t₂.val % k < k := Nat.mod_lt _ hk
  rw [hr] at hc
  have hmod : t₁.val % k = t₂.val % k := by
    split_ifs at hc <;> omega
  apply Fin.ext
  have h1 := Nat.div_add_mod t₁.val k
  have h2 := Nat.div_add_mod t₂.val k
  rw [hr, hmod] at h1
  omega

private def embedBlock (a k : ℕ) (hk : 1 ≤ k) (t : Fin (k * k)) (v : Grid (a + 1)) :
    Grid (k * (a + 1) - 1 + 1) :=
  let r := snakeCol k t
  let c := snakeRow k t
  let lx := if c % 2 = 0 then v.1.val else a - v.1.val
  let ly := if r % 2 = 0 then v.2.val else a - v.2.val
  have hpos : 0 < k := by omega
  have hr : r < k := snakeCol_lt hpos t
  have hc : c < k := snakeRow_lt hpos t
  have hlx : lx < a + 1 := by dsimp only [lx]; split_ifs <;> omega
  have hly : ly < a + 1 := by dsimp only [ly]; split_ifs <;> omega
  have hmul_pos : 0 < k * (a + 1) := Nat.mul_pos hpos (Nat.succ_pos a)
  have hcancel : k * (a + 1) - 1 + 1 = k * (a + 1) := by omega
  have hgx : r * (a + 1) + lx < k * (a + 1) - 1 + 1 := by
    rw [hcancel]
    have : (r + 1) * (a + 1) ≤ k * (a + 1) := Nat.mul_le_mul_right (a + 1) hr
    nlinarith
  have hgy : c * (a + 1) + ly < k * (a + 1) - 1 + 1 := by
    rw [hcancel]
    have : (c + 1) * (a + 1) ≤ k * (a + 1) := Nat.mul_le_mul_right (a + 1) hc
    nlinarith
  (⟨r * (a + 1) + lx, hgx⟩, ⟨c * (a + 1) + ly, hgy⟩)

private lemma embedBlock_div (a k : ℕ) (hk : 1 ≤ k) (t : Fin (k * k)) (v : Grid (a + 1)) :
    (embedBlock a k hk t v).1.val / (a + 1) = snakeCol k t ∧
    (embedBlock a k hk t v).2.val / (a + 1) = snakeRow k t := by
  dsimp only [embedBlock]
  have h1 : (if snakeRow k t % 2 = 0 then v.1.val else a - v.1.val) < a + 1 := by
    split_ifs <;> omega
  have h2 : (if snakeCol k t % 2 = 0 then v.2.val else a - v.2.val) < a + 1 := by
    split_ifs <;> omega
  constructor
  · rw [mul_comm (snakeCol k t) (a + 1), Nat.mul_add_div (Nat.succ_pos a), Nat.div_eq_of_lt h1, add_zero]
  · rw [mul_comm (snakeRow k t) (a + 1), Nat.mul_add_div (Nat.succ_pos a), Nat.div_eq_of_lt h2, add_zero]

private lemma embedBlock_inj (a k : ℕ) (hk : 1 ≤ k) {t₁ t₂ : Fin (k * k)} {v₁ v₂ : Grid (a + 1)}
    (h : embedBlock a k hk t₁ v₁ = embedBlock a k hk t₂ v₂) : t₁ = t₂ ∧ v₁ = v₂ := by
  have hd1 := embedBlock_div a k hk t₁ v₁
  have hd2 := embedBlock_div a k hk t₂ v₂
  rw [h] at hd1
  have ht : t₁ = t₂ := snake_inj (by omega) (hd1.2.symm.trans hd2.2) (hd1.1.symm.trans hd2.1)
  subst ht
  have hx := congrArg (fun z : Grid (k * (a + 1) - 1 + 1) => z.1.val) h
  have hy := congrArg (fun z : Grid (k * (a + 1) - 1 + 1) => z.2.val) h
  dsimp only [embedBlock] at hx hy
  have hv1 : v₁.1.val = v₂.1.val := by split_ifs at hx <;> omega
  have hv2 : v₁.2.val = v₂.2.val := by split_ifs at hy <;> omega
  exact ⟨rfl, Prod.ext (Fin.ext hv1) (Fin.ext hv2)⟩

private lemma embedBlock_adj (a k : ℕ) (hk : 1 ≤ k) (t : Fin (k * k)) {v₁ v₂ : Grid (a + 1)}
    (h : adj v₁ v₂) : adj (embedBlock a k hk t v₁) (embedBlock a k hk t v₂) := by
  unfold adj at h ⊢
  dsimp only [embedBlock]
  have hv11 := v₁.1.isLt; have hv12 := v₁.2.isLt
  have hv21 := v₂.1.isLt; have hv22 := v₂.2.isLt
  split_ifs <;> omega

private lemma embedBlock_join (a k : ℕ) (hodd : Odd k) (t : ℕ) (ht : t + 1 < k * k) :
    have hk : 1 ≤ k := by obtain ⟨m, rfl⟩ := hodd; omega
    adj (embedBlock a k hk ⟨t, by omega⟩ (Fin.last a, Fin.last a))
        (embedBlock a k hk ⟨t + 1, ht⟩ (0, 0)) := by
  obtain ⟨m, rfl⟩ := hodd
  have hk : 1 ≤ 2 * m + 1 := by omega
  have hpos : 0 < 2 * m + 1 := by omega
  unfold adj
  dsimp only [embedBlock, snakeRow, snakeCol, Fin.last]
  have hmod_lt : t % (2 * m + 1) < 2 * m + 1 := Nat.mod_lt t hpos
  by_cases hlast : t % (2 * m + 1) + 1 = 2 * m + 1
  · have hdiv_succ : (t + 1) / (2 * m + 1) = t / (2 * m + 1) + 1 := by
      have h1 := Nat.div_add_mod t (2 * m + 1)
      have heq : t + 1 = (2 * m + 1) * (t / (2 * m + 1) + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [heq, Nat.mul_div_right _ hpos]
    have hmod_succ : (t + 1) % (2 * m + 1) = 0 := by
      have h1 := Nat.div_add_mod t (2 * m + 1)
      have heq : t + 1 = (2 * m + 1) * (t / (2 * m + 1) + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [heq, Nat.mul_mod_right]
    simp only [hdiv_succ, hmod_succ, Fin.val_zero, Nat.sub_zero]
    by_cases heven : (t / (2 * m + 1)) % 2 = 0
    · have hodd_next : (t / (2 * m + 1) + 1) % 2 ≠ 0 := by omega
      have hcol_cur : t % (2 * m + 1) = 2 * m := by omega
      have hcol_even : (2 * m) % 2 = 0 := by omega
      simp only [heven, ↓reduceIte, hodd_next, hcol_cur, Nat.add_sub_cancel, hcol_even,
        Nat.add_zero]
      have hstep : (t / (2 * m + 1) + 1) * (a + 1) = t / (2 * m + 1) * (a + 1) + a + 1 := by ring
      rw [hstep]
      omega
    · have heven_next : (t / (2 * m + 1) + 1) % 2 = 0 := by omega
      have hcol_cur : 2 * m + 1 - 1 - t % (2 * m + 1) = 0 := by omega
      simp only [heven, ↓reduceIte, heven_next, hcol_cur, Nat.zero_mod, Nat.zero_mul,
        Nat.sub_self, Nat.add_zero]
      have hstep : (t / (2 * m + 1) + 1) * (a + 1) = t / (2 * m + 1) * (a + 1) + a + 1 := by ring
      rw [hstep]
      omega
  · have hmod_lt' : t % (2 * m + 1) + 1 < 2 * m + 1 := by omega
    have hdiv_same : (t + 1) / (2 * m + 1) = t / (2 * m + 1) := by
      have h1 := Nat.div_add_mod t (2 * m + 1)
      have heq : t + 1 = (2 * m + 1) * (t / (2 * m + 1)) + (t % (2 * m + 1) + 1) := by omega
      rw [heq, Nat.mul_add_div hpos, Nat.div_eq_of_lt hmod_lt', add_zero]
    have hmod_inc : (t + 1) % (2 * m + 1) = t % (2 * m + 1) + 1 := by
      have h1 := Nat.div_add_mod t (2 * m + 1)
      have heq : t + 1 = (2 * m + 1) * (t / (2 * m + 1)) + (t % (2 * m + 1) + 1) := by omega
      rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod_lt']
    simp only [hdiv_same, hmod_inc, Fin.val_zero, Nat.sub_zero]
    by_cases heven : (t / (2 * m + 1)) % 2 = 0
    · simp only [heven, ↓reduceIte, Nat.add_zero]
      have hstep : (t % (2 * m + 1) + 1) * (a + 1) = t % (2 * m + 1) * (a + 1) + a + 1 := by ring
      rw [hstep]
      by_cases hce : t % (2 * m + 1) % 2 = 0
      · have hco : (t % (2 * m + 1) + 1) % 2 ≠ 0 := by omega
        simp only [hce, ↓reduceIte, hco]
        omega
      · have hce' : (t % (2 * m + 1) + 1) % 2 = 0 := by omega
        simp only [hce, ↓reduceIte, hce', Nat.sub_self, Nat.add_zero]
        omega
    · simp only [heven, ↓reduceIte, Nat.sub_self, Nat.add_zero]
      set r' := 2 * m + 1 - 1 - (t % (2 * m + 1) + 1)
      have hr_eq : 2 * m + 1 - 1 - t % (2 * m + 1) = r' + 1 := by dsimp only [r']; omega
      rw [hr_eq]
      have hstep : (r' + 1) * (a + 1) = r' * (a + 1) + a + 1 := by ring
      rw [hstep]
      by_cases hce : (r' + 1) % 2 = 0
      · have hco : r' % 2 ≠ 0 := by omega
        simp only [hce, ↓reduceIte, hco]
        omega
      · have hce' : r' % 2 = 0 := by omega
        simp only [hce, ↓reduceIte, hce', Nat.add_zero]
        omega

private lemma isChain_flatten {α : Type*} {R : α → α → Prop} :
    ∀ (L : List (List α)),
      (∀ l ∈ L, l ≠ []) →
      (∀ l ∈ L, l.IsChain R) →
      L.IsChain (fun l₁ l₂ => ∀ a b, l₁.getLast? = some a → l₂.head? = some b → R a b) →
      L.flatten.IsChain R
  | [], _, _, _ => by simp
  | [l], _, hch, _ => by simpa using hch l (by simp)
  | l₁ :: l₂ :: rest, hne, hch, hlink => by
    simp only [List.flatten_cons]
    have h1 := hch l₁ (by simp)
    have hrec := isChain_flatten (l₂ :: rest)
      (fun l hl => hne l (List.mem_cons_of_mem _ hl))
      (fun l hl => hch l (List.mem_cons_of_mem _ hl))
      (List.isChain_cons_cons.mp hlink).2
    refine isChain_append_of_adj h1 hrec ?_
    intro a b ha hb
    have hne2 : l₂ ≠ [] := hne l₂ (by simp)
    have hb2 : l₂.head? = some b := by
      rw [List.head?_append_of_ne_nil _ hne2] at hb
      exact hb
    exact (List.isChain_cons_cons.mp hlink).1 a b ha hb2

private lemma getLast?_flatten_ne_nil {α : Type*} :
    ∀ (L : List (List α)) (l : List α),
      (∀ x ∈ L, x ≠ []) → L.getLast? = some l → L.flatten.getLast? = l.getLast?
  | [], _, _, h => by simp at h
  | [x], l, _, h => by
    have hx : x = l := Option.some.inj (by simpa using h)
    subst hx; simp
  | x :: y :: rest, l, hne, h => by
    have hne_tail : (y :: rest).flatten ≠ [] := by
      intro hempty
      have hy : y ≠ [] := hne y (by simp)
      simp only [List.flatten_cons, List.append_eq_nil_iff] at hempty
      exact hy hempty.1
    rw [List.flatten_cons, List.getLast?_append_of_ne_nil _ hne_tail]
    exact getLast?_flatten_ne_nil (y :: rest) l
      (fun z hz => hne z (List.mem_cons_of_mem _ hz)) (by simpa using h)

private lemma flatMap_eq_flatten_map {α β : Type*} (f : α → List β) :
    ∀ l : List α, l.flatMap f = (l.map f).flatten
  | [] => rfl
  | x :: xs => by simp [List.flatMap_cons, flatMap_eq_flatten_map f xs]

private lemma walkCount_pow_le (a k : ℕ) (hodd : Odd k) :
    walkCount a ^ (k * k) ≤ walkCount (k * (a + 1) - 1) := by
  have hk : 1 ≤ k := by obtain ⟨m, rfl⟩ := hodd; omega
  have hkk : 0 < k * k := Nat.mul_pos hk hk
  let L := k * (a + 1) - 1
  let block (f : Fin (k * k) → WalkSet a) (t : Fin (k * k)) : List (Grid (L + 1)) :=
    (f t).val.map (embedBlock a k hk t)
  let stitch (f : Fin (k * k) → WalkSet a) : List (Grid (L + 1)) :=
    (List.finRange (k * k)).flatMap (block f)
  have hstitch_mem : ∀ f : Fin (k * k) → WalkSet a, stitch f ∈ WalkSet L := by
    intro f
    have hblock_ne : ∀ t : Fin (k * k), block f t ≠ [] := by
      intro t
      have hp_ne : (f t).val ≠ [] := by intro h; have := (f t).property.2.2.1; simp [h] at this
      simp [block, hp_ne]
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- Nodup
      rw [List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro t _
        exact (f t).property.1.map (fun v₁ v₂ h => (embedBlock_inj a k hk h).2)
      · exact (List.nodup_finRange (k * k)).imp fun {t₁ t₂} hne v hv₁ hv₂ => by
          rcases List.mem_map.mp hv₁ with ⟨v₁, _, rfl⟩
          rcases List.mem_map.mp hv₂ with ⟨v₂, _, heq⟩
          exact hne (embedBlock_inj a k hk heq.symm).1
    · -- IsChain adj
      dsimp only [stitch]
      rw [flatMap_eq_flatten_map]
      refine isChain_flatten _ ?_ ?_ ?_
      · intro l hl
        rcases List.mem_map.mp hl with ⟨t, _, rfl⟩
        exact hblock_ne t
      · intro l hl
        rcases List.mem_map.mp hl with ⟨t, _, rfl⟩
        exact List.isChain_map_of_isChain (f := embedBlock a k hk t)
          (fun _ _ hab => embedBlock_adj a k hk t hab) (f t).property.2.1
      · have hfr : (List.finRange (k * k)).IsChain (fun t₁ t₂ => t₂.val = t₁.val + 1) := by
          rw [List.isChain_iff_getElem]
          intro i hi
          simp
        refine List.isChain_map_of_isChain (f := block f) ?_ hfr
        intro t₁ t₂ hsucc a' b' ha' hb'
        have ha1 : a' = embedBlock a k hk t₁ (Fin.last a, Fin.last a) := by
          dsimp only [block] at ha'
          rw [List.getLast?_map, (f t₁).property.2.2.2] at ha'
          exact Option.some.inj ha'.symm
        have hb2 : b' = embedBlock a k hk t₂ (0, 0) := by
          dsimp only [block] at hb'
          rw [List.head?_map, (f t₂).property.2.2.1] at hb'
          exact Option.some.inj hb'.symm
        subst ha1; subst hb2
        have ht2_lt : t₁.val + 1 < k * k := hsucc ▸ t₂.isLt
        have ht2_eq : t₂ = ⟨t₁.val + 1, ht2_lt⟩ := Fin.ext hsucc
        simpa only [ht2_eq] using embedBlock_join a k hodd t₁.val ht2_lt
    · -- head? = some (0, 0)
      have hfr_head : (List.finRange (k * k)).head? = some ⟨0, hkk⟩ := by
        cases h : List.finRange (k * k) with
        | nil =>
          have hlen := congrArg List.length h
          simp at hlen
          omega
        | cons x xs =>
          have hget : (List.finRange (k * k))[0]'(by simp [hkk]) = ⟨0, hkk⟩ := by simp
          simp only [h, List.getElem_cons_zero] at hget
          simp [hget]
      cases hfr : List.finRange (k * k) with
      | nil => simp [hfr] at hfr_head
      | cons t₀ rest =>
        have ht0 : t₀ = ⟨0, hkk⟩ := Option.some.inj (by simpa [hfr] using hfr_head)
        subst ht0
        dsimp only [stitch]
        rw [hfr, List.flatMap_cons, List.head?_append_of_ne_nil _ (hblock_ne _)]
        dsimp only [block]
        rw [List.head?_map, (f ⟨0, hkk⟩).property.2.2.1]
        simp only [Option.map_some]
        congr 1
        apply Prod.ext <;> apply Fin.ext <;> simp [embedBlock, snakeRow, snakeCol]
    · -- getLast? = some (Fin.last L, Fin.last L)
      dsimp only [stitch]
      rw [flatMap_eq_flatten_map]
      have hlast_idx : (List.finRange (k * k)).getLast? = some ⟨k * k - 1, by omega⟩ := by
        rw [List.getLast?_eq_getElem?]
        have hlen : (List.finRange (k * k)).length = k * k := List.length_finRange
        rw [hlen, List.getElem?_eq_getElem (by omega)]
        simp
      have hmap_last : ((List.finRange (k * k)).map (block f)).getLast? =
          some (block f ⟨k * k - 1, by omega⟩) := by
        rw [List.getLast?_map, hlast_idx]
        rfl
      rw [getLast?_flatten_ne_nil _ (block f ⟨k * k - 1, by omega⟩)
        (fun l hl => by rcases List.mem_map.mp hl with ⟨t, _, rfl⟩; exact hblock_ne t) hmap_last]
      dsimp only [block]
      rw [List.getLast?_map, (f ⟨k * k - 1, by omega⟩).property.2.2.2]
      simp only [Option.map_some]
      congr 1
      obtain ⟨m, rfl⟩ := hodd
      have hpos : 0 < 2 * m + 1 := by omega
      have h1le_sq : 1 ≤ (2 * m + 1) * (2 * m + 1) := Nat.mul_pos hpos hpos
      have hdiv : ((2 * m + 1) * (2 * m + 1) - 1) / (2 * m + 1) = 2 * m := by
        have h1 : (2 * m + 1) * (2 * m + 1) - 1 = (2 * m + 1) * (2 * m) + 2 * m := by
          zify [h1le_sq]; ring
        rw [h1, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega), add_zero]
      have hmod : ((2 * m + 1) * (2 * m + 1) - 1) % (2 * m + 1) = 2 * m := by
        have h1 : (2 * m + 1) * (2 * m + 1) - 1 = (2 * m + 1) * (2 * m) + 2 * m := by
          zify [h1le_sq]; ring
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have heven : (2 * m) % 2 = 0 := by omega
      have h1le_prod : 1 ≤ (2 * m + 1) * (a + 1) := Nat.mul_pos hpos (Nat.succ_pos a)
      apply Prod.ext <;> apply Fin.ext
      · dsimp only [embedBlock, snakeRow, snakeCol, Fin.last, L]
        simp only [hdiv, hmod, heven, ↓reduceIte]
        zify [h1le_prod]; ring
      · dsimp only [embedBlock, snakeRow, snakeCol, Fin.last, L]
        simp only [hdiv, hmod, heven, ↓reduceIte]
        zify [h1le_prod]; ring
  -- Injectivity of `stitch` via filtering to each block
  have hstitch_inj : Function.Injective (fun f : Fin (k * k) → WalkSet a =>
      (⟨stitch f, hstitch_mem f⟩ : WalkSet L)) := by
    intro f₁ f₂ hEq
    have hlist : stitch f₁ = stitch f₂ := congrArg Subtype.val hEq
    funext t
    let inB (v : Grid (L + 1)) : Bool :=
      decide (v.1.val / (a + 1) = snakeCol k t ∧ v.2.val / (a + 1) = snakeRow k t)
    have hfilt : ∀ f : Fin (k * k) → WalkSet a, (stitch f).filter inB = block f t := by
      intro f
      dsimp only [stitch]
      rw [List.filter_flatMap]
      have hspec : ∀ t' : Fin (k * k),
          (block f t').filter inB = if t' = t then block f t else [] := by
        intro t'
        by_cases htt : t' = t
        · subst htt
          rw [if_pos rfl, List.filter_eq_self]
          intro v hv
          rcases List.mem_map.mp hv with ⟨u, _, rfl⟩
          simp [inB, embedBlock_div]
        · rw [if_neg htt, List.filter_eq_nil_iff]
          intro v hv htrue
          rcases List.mem_map.mp hv with ⟨u, _, rfl⟩
          simp only [inB, decide_eq_true_eq] at htrue
          have hd := embedBlock_div a k hk t' u
          have := snake_inj (by omega) (hd.2.symm.trans htrue.2) (hd.1.symm.trans htrue.1)
          exact htt this
      have hcongr : (List.finRange (k * k)).flatMap (fun t' => (block f t').filter inB) =
          (List.finRange (k * k)).flatMap (fun t' => if t' = t then block f t else []) := by
        congr 1; funext t'; exact hspec t'
      rw [hcongr]
      have haux : ∀ (ts : List (Fin (k * k))), ts.Nodup → t ∈ ts →
          ts.flatMap (fun t' => if t' = t then block f t else []) = block f t := by
        intro ts hnd hmem
        induction ts with
        | nil => simp at hmem
        | cons x xs ih =>
          rw [List.flatMap_cons]
          have ⟨hx_not, hnd_xs⟩ := List.nodup_cons.mp hnd
          by_cases hxt : x = t
          · subst hxt
            rw [if_pos rfl]
            have hnil : xs.flatMap (fun t' => if t' = x then block f x else []) = [] := by
              rw [List.flatMap_eq_nil_iff]
              intro y hy
              rw [if_neg (fun h => by subst h; exact hx_not hy)]
            rw [hnil, List.append_nil]
          · rw [if_neg hxt, List.nil_append]
            exact ih hnd_xs (Or.resolve_left (List.mem_cons.mp hmem) (Ne.symm hxt))
      exact haux (List.finRange (k * k)) (List.nodup_finRange _) (List.mem_finRange t)
    have hblk : block f₁ t = block f₂ t := by
      rw [← hfilt f₁, ← hfilt f₂, hlist]
    have hval : (f₁ t).val = (f₂ t).val :=
      List.map_injective_iff.mpr (fun _ _ h => (embedBlock_inj a k hk h).2) hblk
    exact Subtype.ext hval
  have : Finite (WalkSet a) := (walkSet_finite a).to_subtype
  have : Finite (WalkSet L) := (walkSet_finite L).to_subtype
  have hle := Nat.card_le_card_of_injective _ hstitch_inj
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin (k * k)), Fintype.card_fin] at hle
  simpa only [walkCount, Nat.card_coe_set_eq] using hle

-- Section 4: Existence of the growth constant `> 1` and convergence

theorem OMA.solution : OMA.R_arxiv_2211_14482_R1.H1 := by
  let g : ℕ → ℝ := fun l => (walkCount l : ℝ) ^ (1 / ((l : ℝ) + 1) ^ 2)
  have hg_ge_one : ∀ l : ℕ, 1 ≤ g l := by
    intro l
    have h1 : (1 : ℝ) ≤ (walkCount l : ℝ) := by exact_mod_cast walkCount_pos l
    exact Real.one_le_rpow h1 (by positivity)
  have hg_le_five : ∀ l : ℕ, g l ≤ 5 := by
    intro l
    have hle : (walkCount l : ℝ) ≤ (5 : ℝ) ^ ((l + 1) ^ 2) := by
      exact_mod_cast walkCount_le l
    have hexp_pos : (0 : ℝ) < ((l : ℝ) + 1) ^ 2 := by positivity
    calc g l = (walkCount l : ℝ) ^ (1 / ((l : ℝ) + 1) ^ 2) := rfl
      _ ≤ ((5 : ℝ) ^ ((l + 1) ^ 2)) ^ (1 / ((l : ℝ) + 1) ^ 2) :=
          Real.rpow_le_rpow (by positivity) hle (by positivity)
      _ = ((5 : ℝ) ^ (((l : ℝ) + 1) ^ 2)) ^ (1 / ((l : ℝ) + 1) ^ 2) := by
          rw [← Real.rpow_natCast]; push_cast; rfl
      _ = (5 : ℝ) ^ ((((l : ℝ) + 1) ^ 2) * (1 / ((l : ℝ) + 1) ^ 2)) := by
          rw [← Real.rpow_mul (by positivity)]
      _ = 5 := by
          rw [mul_one_div_cancel hexp_pos.ne', Real.rpow_one]
  have hbdd : BddAbove (Set.range g) := ⟨5, by rintro _ ⟨l, rfl⟩; exact hg_le_five l⟩
  let growth : ℝ := sSup (Set.range g)
  have hg_le_growth : ∀ l : ℕ, g l ≤ growth := fun l => le_csSup hbdd ⟨l, rfl⟩
  have hgrowth_gt_one : 1 < growth := by
    have hg1 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ g 1 := by
      have h2 : (2 : ℝ) ≤ (walkCount 1 : ℝ) := by exact_mod_cast walkCount_one_ge_two
      have hpow : (1 : ℝ) / ((1 : ℝ) + 1) ^ 2 = 1 / 4 := by norm_num
      dsimp only [g]
      rw [Nat.cast_one, hpow]
      exact Real.rpow_le_rpow (by positivity) h2 (by positivity)
    have h2gt : (1 : ℝ) < (2 : ℝ) ^ (1 / 4 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
    exact lt_of_lt_of_le (lt_of_lt_of_le h2gt hg1) (hg_le_growth 1)
  have hgrowth_pos : 0 < growth := by linarith
  have htg : Tendsto g atTop (𝓝 growth) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlt : growth - ε / 2 < growth := by linarith
    obtain ⟨y, ⟨a, rfl⟩, hya⟩ := exists_lt_of_lt_csSup (Set.range_nonempty g) hlt
    have hga_pos : 0 < g a := lt_of_lt_of_le (by norm_num) (hg_ge_one a)
    -- Choose `N` large enough that `g a ^ ((1 - 2*(a+1)/(N+1))^2) > growth - ε`
    have hlim_ratio : Tendsto (fun N : ℕ => (1 - 2 * ((a : ℝ) + 1) / ((N : ℝ) + 1)) ^ 2)
        atTop (𝓝 1) := by
      have hdiv : Tendsto (fun N : ℕ => 2 * ((a : ℝ) + 1) / ((N : ℝ) + 1)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun N : ℕ => ((N : ℝ) + 1)) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        exact tendsto_const_nhds.div_atTop h1
      have hsub := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hdiv
      simpa using hsub.pow 2
    have hlim_pow : Tendsto (fun N : ℕ => g a ^ ((1 - 2 * ((a : ℝ) + 1) / ((N : ℝ) + 1)) ^ 2))
        atTop (𝓝 (g a)) := by
      simpa [Real.rpow_one] using
        (tendsto_const_nhds (x := g a)).rpow hlim_ratio (Or.inl hga_pos.ne')
    have hev : ∀ᶠ N : ℕ in atTop,
        growth - ε < g a ^ ((1 - 2 * ((a : ℝ) + 1) / ((N : ℝ) + 1)) ^ 2) :=
      (tendsto_order.mp hlim_pow).1 (growth - ε) (by linarith)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
    refine ⟨max N₀ (2 * (a + 1)), fun N hN => ?_⟩
    have hN_ge1 : N₀ ≤ N := le_trans (le_max_left _ _) hN
    have hN_ge2 : 2 * (a + 1) ≤ N := le_trans (le_max_right _ _) hN
    let q : ℕ := (N + 1) / (a + 1)
    have hq_ge : 2 ≤ q := by
      have : 2 * (a + 1) ≤ N + 1 := by omega
      exact (Nat.le_div_iff_mul_le (Nat.succ_pos a)).mpr this
    let k : ℕ := if q % 2 = 1 then q else q - 1
    have hodd : Odd k := by
      dsimp only [k]
      split_ifs with h
      · exact Nat.odd_iff.mpr h
      · exact Nat.odd_iff.mpr (by omega)
    have hk_le_q : k ≤ q := by dsimp only [k]; split_ifs <;> omega
    have hk_ge : q - 1 ≤ k := by dsimp only [k]; split_ifs <;> omega
    have hka_le : k * (a + 1) - 1 ≤ N := by
      have h1 : k * (a + 1) ≤ q * (a + 1) := Nat.mul_le_mul_right _ hk_le_q
      have h2 : q * (a + 1) ≤ N + 1 := Nat.div_mul_le_self (N + 1) (a + 1)
      omega
    have hchain : walkCount a ^ (k * k) ≤ walkCount N :=
      (walkCount_pow_le a k hodd).trans (walkCount_mono hka_le)
    have hchainR : (walkCount a : ℝ) ^ (k * k) ≤ (walkCount N : ℝ) := by exact_mod_cast hchain
    have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hstep1 : g a ^ (((k : ℝ) * ((a : ℝ) + 1) / ((N : ℝ) + 1)) ^ 2) ≤ g N := by
      have ha1_ne : ((a : ℝ) + 1) ^ 2 ≠ 0 := by positivity
      have hwalk_nn : (0 : ℝ) ≤ (walkCount a : ℝ) := by positivity
      have hexp_eq : (1 / ((a : ℝ) + 1) ^ 2) * (((k : ℝ) * ((a : ℝ) + 1) / ((N : ℝ) + 1)) ^ 2) =
          ((k * k : ℕ) : ℝ) * (1 / ((N : ℝ) + 1) ^ 2) := by
        push_cast
        field_simp
      calc g a ^ (((k : ℝ) * ((a : ℝ) + 1) / ((N : ℝ) + 1)) ^ 2)
          = (walkCount a : ℝ) ^ ((1 / ((a : ℝ) + 1) ^ 2) *
              (((k : ℝ) * ((a : ℝ) + 1) / ((N : ℝ) + 1)) ^ 2)) := by
              dsimp only [g]
              rw [← Real.rpow_mul hwalk_nn]
        _ = (walkCount a : ℝ) ^ (((k * k : ℕ) : ℝ) * (1 / ((N : ℝ) + 1) ^ 2)) := by
              rw [hexp_eq]
        _ = ((walkCount a : ℝ) ^ (k * k)) ^ (1 / ((N : ℝ) + 1) ^ 2) := by
              rw [Real.rpow_mul hwalk_nn, Real.rpow_natCast]
        _ ≤ (walkCount N : ℝ) ^ (1 / ((N : ℝ) + 1) ^ 2) :=
              Real.rpow_le_rpow (by positivity) hchainR (by positivity)
        _ = g N := rfl
    have hratio_lb : 1 - 2 * ((a : ℝ) + 1) / ((N : ℝ) + 1) ≤
        (k : ℝ) * ((a : ℝ) + 1) / ((N : ℝ) + 1) := by
      have hdiv_mod := Nat.div_add_mod (N + 1) (a + 1)
      have hmod_lt : (N + 1) % (a + 1) < a + 1 := Nat.mod_lt _ (Nat.succ_pos a)
      have hnat : N + 1 ≤ (k + 2) * (a + 1) := by
        have : (q + 1) * (a + 1) > N + 1 := by
          calc (q + 1) * (a + 1) = (a + 1) * q + (a + 1) := by ring
            _ > (a + 1) * q + (N + 1) % (a + 1) := by omega
            _ = N + 1 := hdiv_mod
        have : q + 1 ≤ k + 2 := by omega
        calc N + 1 ≤ (q + 1) * (a + 1) := le_of_lt ‹_›
          _ ≤ (k + 2) * (a + 1) := Nat.mul_le_mul_right _ this
      have hreal : (N : ℝ) + 1 - 2 * ((a : ℝ) + 1) ≤ (k : ℝ) * ((a : ℝ) + 1) := by
        have hnatR : ((N + 1 : ℕ) : ℝ) ≤ (((k + 2) * (a + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hnatR
        linarith
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hN1_pos]
      linarith
    have hlb_nn : 0 ≤ 1 - 2 * ((a : ℝ) + 1) / ((N : ℝ) + 1) := by
      rw [sub_nonneg, div_le_one hN1_pos]
      have : (2 * (a + 1) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge2
      linarith
    have hsq_le : (1 - 2 * ((a : ℝ) + 1) / ((N : ℝ) + 1)) ^ 2 ≤
        ((k : ℝ) * ((a : ℝ) + 1) / ((N : ℝ) + 1)) ^ 2 :=
      pow_le_pow_left₀ hlb_nn hratio_lb 2
    have hstep2 : g a ^ ((1 - 2 * ((a : ℝ) + 1) / ((N : ℝ) + 1)) ^ 2) ≤ g N :=
      (Real.rpow_le_rpow_of_exponent_le (hg_ge_one a) hsq_le).trans hstep1
    have hlow : growth - ε < g N := lt_of_lt_of_le (hN₀ N hN_ge1) hstep2
    have hhigh : g N ≤ growth := hg_le_growth N
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  -- Transfer from `g l = C(l)^(1/(l+1)^2)` to `C(l)^(1/l^2)`
  refine ⟨growth, hgrowth_gt_one, ?_⟩
  have hexp_lim : Tendsto (fun l : ℕ => (((l : ℝ) + 1) / (l : ℝ)) ^ 2) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun l : ℕ => (1 : ℝ) + 1 / (l : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    have h1 : Tendsto (fun l : ℕ => ((l : ℝ) + 1) / (l : ℝ)) atTop (𝓝 1) := by
      refine hdiv.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with l hl
      have hl' : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    simpa using h1.pow 2
  have htransfer : Tendsto (fun l : ℕ => g l ^ ((((l : ℝ) + 1) / (l : ℝ)) ^ 2))
      atTop (𝓝 growth) := by
    simpa [Real.rpow_one] using htg.rpow hexp_lim (Or.inl hgrowth_pos.ne')
  refine htransfer.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with l hl
  have hl' : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hl1' : (l : ℝ) + 1 ≠ 0 := by positivity
  dsimp only [g, walkCount, WalkSet, Grid, adj]
  rw [← Real.rpow_mul (by positivity)]
  congr 1
  field_simp
