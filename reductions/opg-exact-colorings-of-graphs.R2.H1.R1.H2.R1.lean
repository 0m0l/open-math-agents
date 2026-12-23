import OMAReductions.R_opg_exact_colorings_of_graphs_R2_H1_R1
import Mathlib

/-!
Reduction of `opg-exact-colorings-of-graphs.R2.H1.R1.H2` using generalized
graph-plus-bipartite finite colorings (`graphSides`):
1. `splitSides` (`H = K_a` on the left side) yields the full split-graph
   arithmetic exclusion and cuts the quadratic bound on `c` in half to
   `2 * (c - 1) < (c - m + 2) * (c - m + 1)`.
2. Combining `twoSides` (from the parent step) with `K_2`, `K_3`, and `P_3`
   constructions forces `3 ∣ (c - m)` and `4 ∣ (c - m)`, hence `12 ∣ (c - m)`.
3. Disjoint-degree circulant graphs (`{0,1,2}` vs `{6,7,8}` and `{8,9,10}`)
   prove the half-threshold divisibility criterion: for every `a ≥ 11`,
   `(a + 1) * ((c - m) / 2 + 4) + a ≤ c - 1 → (a + 1) ∣ (c - m)`.
The remaining interior pairs split into `¬ 5 ∣ (c - m)` (`H1`) and `60 ∣ (c - m)` (`H2`).

Credit: @lettucrisp
-/

open scoped Sym2
open Finset
open OMA.S_opg_exact_colorings_of_graphs
open OMA.R_opg_exact_colorings_of_graphs_R2
open OMA.R_opg_exact_colorings_of_graphs_R2_H1_R1

namespace OMA.R_opg_exact_colorings_of_graphs_R2_H1_R1_H2_R1

/-- Generalized finite coloring on `Option (Fin a ⊕ Fin b)`: an arbitrary simple
graph `adj` on `Fin a` with rainbow edges, rainbow complete bipartite edges
between `Fin a` and `Fin b`, and marked edges to `none` via `left` and `right`. -/
theorem graphSides {a b r s c m : ℕ} (hn : a + b ≤ 2 * c)
    (adj : Fin a → Fin a → Bool)
    (_hirr : ∀ i, adj i i = false)
    (_hsym : ∀ i j, adj i j = adj j i)
    (hc : c = ((univ ×ˢ univ : Finset (Fin a × Fin a)).filter
      fun p => p.1.val < p.2.val ∧ adj p.1 p.2 = true).card + a * b + (r + s) + 1)
    (left : Fin a → Option (Fin r)) (right : Fin b → Option (Fin s))
    (lf : (univ.image left).eraseNone = univ) (rf : (univ.image right).eraseNone = univ)
    (ok : ∀ (S : Finset (Fin a)) (T : Finset (Fin b)),
      (((univ ×ˢ univ : Finset (Fin a × Fin a)).filter
        fun p => p.1.val < p.2.val ∧ adj p.1 p.2 = true).filter
          fun p => p.1 ∈ S ∧ p.2 ∈ S).card +
      S.card * T.card + ((S.image left).eraseNone.card + (T.image right).eraseNone.card) + 1 ≠ m) :
    ¬ P c m := by
  classical
  let E : Finset (Fin a × Fin a) :=
    (univ ×ˢ univ).filter fun p => p.1.val < p.2.val ∧ adj p.1 p.2 = true
  have hcardC : Fintype.card (Option ((↥E ⊕ (Fin a × Fin b)) ⊕ (Fin r ⊕ Fin s))) = c := by
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_coe, Fintype.card_prod,
      Fintype.card_fin, E]
    omega
  let leftColor (i : Fin a) : Option ((↥E ⊕ (Fin a × Fin b)) ⊕ (Fin r ⊕ Fin s)) :=
    (left i).map fun z => .inr (.inl z)
  let rightColor (j : Fin b) : Option ((↥E ⊕ (Fin a × Fin b)) ⊕ (Fin r ⊕ Fin s)) :=
    (right j).map fun z => .inr (.inr z)
  let innerColor (i j : Fin a) : Option ((↥E ⊕ (Fin a × Fin b)) ⊕ (Fin r ⊕ Fin s)) :=
    if h1 : i.val < j.val ∧ adj i j = true then
      some (.inl (.inl ⟨(i, j), mem_filter.mpr ⟨mem_univ _, h1⟩⟩))
    else if h2 : j.val < i.val ∧ adj j i = true then
      some (.inl (.inl ⟨(j, i), mem_filter.mpr ⟨mem_univ _, h2⟩⟩))
    else none
  have hinner_sym (i j : Fin a) : innerColor i j = innerColor j i := by
    dsimp only [innerColor]
    by_cases h1 : i.val < j.val ∧ adj i j = true
    · have h2 : ¬ (j.val < i.val ∧ adj j i = true) := by omega
      rw [dif_pos h1, dif_neg h2, dif_pos h1]
    · by_cases h2 : j.val < i.val ∧ adj j i = true
      · rw [dif_neg h1, dif_pos h2, dif_pos h2]
      · rw [dif_neg h1, dif_neg h2, dif_neg h2, dif_neg h1]
  let edge : Option (Fin a ⊕ Fin b) → Option (Fin a ⊕ Fin b) → Option ((↥E ⊕ (Fin a × Fin b)) ⊕ (Fin r ⊕ Fin s))
    | some (.inl i), some (.inl j) => innerColor i j
    | some (.inl i), some (.inr j) => some (.inl (.inr (i, j)))
    | some (.inr j), some (.inl i) => some (.inl (.inr (i, j)))
    | none, some (.inl i) | some (.inl i), none => leftColor i
    | none, some (.inr j) | some (.inr j), none => rightColor j
    | _, _ => none
  have hsymE (u v) : edge u v = edge v u := by
    rcases u with _ | (i | j) <;> rcases v with _ | (i' | j') <;>
      first | rfl | exact hinner_sym _ _
  apply avoid_iff_finite.mpr
  apply transfer (V := Fin a ⊕ Fin b) (by simpa using hn) hcardC edge hsymE
  let pal := fun U : Finset (Option (Fin a ⊕ Fin b)) =>
    insert (edge none none)
      (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => edge p.1 p.2)
  let L := fun U : Finset (Option (Fin a ⊕ Fin b)) =>
    univ.filter fun i : Fin a => some (.inl i) ∈ U
  let R := fun U : Finset (Option (Fin a ⊕ Fin b)) =>
    univ.filter fun j : Fin b => some (.inr j) ∈ U
  let subE := fun U : Finset (Option (Fin a ⊕ Fin b)) =>
    (univ : Finset ↥E).filter fun e => e.val.1 ∈ L U ∧ e.val.2 ∈ L U
  let G := fun U : Finset (Option (Fin a ⊕ Fin b)) =>
    (((subE U).disjSum (L U ×ˢ R U)).disjSum
      (((L U).image left).eraseNone.disjSum ((R U).image right).eraseNone)).insertNone
  have colors (U : Finset (Option (Fin a ⊕ Fin b))) (hU : none ∈ U) : pal U = G U := by
    ext k
    change k ∈ insert _ _ ↔ k ∈ G U
    rw [pal_mem edge]
    constructor
    · rintro (rfl | ⟨u, hu, v, hv, _, rfl⟩)
      · exact none_mem_insertNone
      · have sl (i : Fin a) (hi : some (.inl i : Fin a ⊕ Fin b) ∈ U) : leftColor i ∈ G U := by
          cases h : left i with
          | none => simpa only [leftColor, h, Option.map_none] using (none_mem_insertNone (s := _))
          | some z =>
            simp only [leftColor, h, Option.map_some, G, some_mem_insertNone, inr_mem_disjSum,
              inl_mem_disjSum, mem_eraseNone, mem_image]
            exact ⟨i, by simpa [L] using hi, h⟩
        have sr (j : Fin b) (hj : some (.inr j : Fin a ⊕ Fin b) ∈ U) : rightColor j ∈ G U := by
          cases h : right j with
          | none => simpa only [rightColor, h, Option.map_none] using (none_mem_insertNone (s := _))
          | some z =>
            simp only [rightColor, h, Option.map_some, G, some_mem_insertNone, inr_mem_disjSum,
              mem_eraseNone, mem_image]
            exact ⟨j, by simpa [R] using hj, h⟩
        have cross (i : Fin a) (j : Fin b) (hi : some (.inl i : Fin a ⊕ Fin b) ∈ U)
            (hj : some (.inr j : Fin a ⊕ Fin b) ∈ U) :
            some (.inl (.inr (i, j))) ∈ G U := by
          simp [G, L, R, hi, hj]
        have inner (i i' : Fin a) (hi : some (.inl i : Fin a ⊕ Fin b) ∈ U)
            (hi' : some (.inl i' : Fin a ⊕ Fin b) ∈ U) : innerColor i i' ∈ G U := by
          dsimp only [innerColor]
          split_ifs with h1 h2
          · simp [G, subE, L, hi, hi']
          · simp [G, subE, L, hi, hi']
          · exact none_mem_insertNone
        rcases u with _ | (i | j) <;> rcases v with _ | (i' | j') <;>
          first | exact none_mem_insertNone | exact sl _ hu | exact sl _ hv
                | exact sr _ hu | exact sr _ hv | exact cross _ _ hu hv
                | exact cross _ _ hv hu | exact inner _ _ hu hv
    · intro hk
      rcases k with _ | ((e | ⟨i, j⟩) | (q | q))
      · exact Or.inl rfl
      · have he : e.val.1 ∈ L U ∧ e.val.2 ∈ L U := by
          simpa only [G, some_mem_insertNone, inl_mem_disjSum, subE, mem_filter, mem_univ,
            true_and] using hk
        have h1 : some (.inl e.val.1 : Fin a ⊕ Fin b) ∈ U := (mem_filter.mp he.1).2
        have h2 : some (.inl e.val.2 : Fin a ⊕ Fin b) ∈ U := (mem_filter.mp he.2).2
        have hmem : e.val.1.val < e.val.2.val ∧ adj e.val.1 e.val.2 = true :=
          (mem_filter.mp e.property).2
        have hne : (some (.inl e.val.1) : Option (Fin a ⊕ Fin b)) ≠ some (.inl e.val.2) := by
          intro h
          have : e.val.1 = e.val.2 := Sum.inl.inj (Option.some.inj h)
          omega
        refine Or.inr ⟨_, h1, _, h2, hne, ?_⟩
        simp only [edge, innerColor, dif_pos hmem]
      · obtain ⟨hi, hj⟩ : some (.inl i : Fin a ⊕ Fin b) ∈ U ∧ some (.inr j : Fin a ⊕ Fin b) ∈ U := by
          simpa only [G, some_mem_insertNone, inl_mem_disjSum, inr_mem_disjSum, mem_product,
            L, R, mem_filter, mem_univ, true_and] using hk
        exact Or.inr ⟨_, hi, _, hj, by simp, rfl⟩
      · simp only [G, some_mem_insertNone, inr_mem_disjSum, inl_mem_disjSum, mem_eraseNone,
          mem_image, L, mem_filter, mem_univ, true_and] at hk
        obtain ⟨i, hi, e⟩ := hk
        exact Or.inr ⟨none, hU, _, hi, by simp, by simp [edge, leftColor, e]⟩
      · simp only [G, some_mem_insertNone, inr_mem_disjSum, mem_eraseNone,
          mem_image, R, mem_filter, mem_univ, true_and] at hk
        obtain ⟨j, hj, e⟩ := hk
        exact Or.inr ⟨none, hU, _, hj, by simp, by simp [edge, rightColor, e]⟩
  have hsubE_card (U : Finset (Option (Fin a ⊕ Fin b))) :
      (subE U).card = (E.filter fun p => p.1 ∈ L U ∧ p.2 ∈ L U).card := by
    rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
    congr 1
    ext p
    simp only [mem_map, subE, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨q, hq⟩, hmem, rfl⟩
      exact ⟨hq, hmem⟩
    · rintro ⟨hp, hmem⟩
      exact ⟨⟨p, hp⟩, hmem, rfl⟩
  change pal univ = univ ∧ ∀ U, none ∈ U → (pal U).card ≠ m
  constructor
  · rw [colors _ (mem_univ _)]
    have l : L univ = univ := by simp [L]
    have rr : R univ = univ := by simp [R]
    have se : subE univ = univ := by simp [subE, l]
    change (((subE univ).disjSum (L univ ×ˢ R univ)).disjSum _).insertNone = univ
    simp only [se, l, rr, lf, rf]
    ext v
    rcases v with _ | ((e | ⟨i, j⟩) | (q | q)) <;> simp
  · intro U hU
    rw [colors U hU]
    simp only [G, card_insertNone, card_disjSum, card_product, hsubE_card, E]
    exact ok (L U) (R U)

/-- Number of strictly ordered pairs `(i, j)` in a finite subset `S ⊆ Fin a`. -/
theorem card_lt_pairs {a : ℕ} (S : Finset (Fin a)) :
    (((univ ×ˢ univ : Finset (Fin a × Fin a)).filter
      fun p => p.1.val < p.2.val ∧ decide (p.1 ≠ p.2) = true).filter
        fun p => p.1 ∈ S ∧ p.2 ∈ S).card = S.card * (S.card - 1) / 2 := by
  have hset : (((univ ×ˢ univ : Finset (Fin a × Fin a)).filter
      fun p => p.1.val < p.2.val ∧ decide (p.1 ≠ p.2) = true).filter
        fun p => p.1 ∈ S ∧ p.2 ∈ S) =
      (S ×ˢ S).filter (fun p => p.1.val < p.2.val) := by
    ext ⟨i, j⟩
    simp only [mem_filter, mem_product, mem_univ, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hlt, _⟩, hi, hj⟩; exact ⟨⟨hi, hj⟩, hlt⟩
    · rintro ⟨⟨hi, hj⟩, hlt⟩
      exact ⟨⟨hlt, fun h => by subst h; omega⟩, hi, hj⟩
  rw [hset]
  let A := (S ×ˢ S).filter (fun p => p.1.val < p.2.val)
  let B := (S ×ˢ S).filter (fun p => p.2.val < p.1.val)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [A, B, mem_filter] at hp1 hp2
    omega
  have hcardAB : A.card = B.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp; simp only [A, B, mem_filter, mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p1 _ p2 _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [A, B, mem_filter, mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
  have hunion : A ∪ B = S.offDiag := by
    ext ⟨i, j⟩
    simp only [A, B, mem_union, mem_filter, mem_product, mem_offDiag]
    constructor
    · rintro (⟨⟨hi, hj⟩, hlt⟩ | ⟨⟨hi, hj⟩, hlt⟩)
      · exact ⟨hi, hj, fun h => by subst h; omega⟩
      · exact ⟨hi, hj, fun h => by subst h; omega⟩
    · rintro ⟨hi, hj, hne⟩
      have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne' with h | h
      · exact Or.inl ⟨⟨hi, hj⟩, h⟩
      · exact Or.inr ⟨⟨hi, hj⟩, h⟩
  have hsum : 2 * A.card = S.card * (S.card - 1) := by
    have h1 := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.offDiag_card, ← hcardAB] at h1
    have hmul : S.card * S.card - S.card = S.card * (S.card - 1) := by
      cases hc : S.card with
      | zero => simp
      | succ n => simp [Nat.mul_succ]
    omega
  change A.card = S.card * (S.card - 1) / 2
  omega

/-- Arithmetic necessity of split-graph (`K_a` + `Fin b` + marked `none` edges) colorings. -/
theorem split_required {c m : ℕ} (hp : P c m) :
    let possible := fun (q : Bool) (n k i u : ℕ) =>
      if q then u = (if i = 0 then 0 else 1) else u ≤ i ∧ u ≤ k ∧ i + k ≤ n + u
    ∀ (a b r s : ℕ) (qa qb : Bool), 0 < a → r ≤ a → s ≤ b →
      c = a * (a - 1) / 2 + a * b + (r + s) + 1 →
      (qa = true → r = 1) → (qb = true → s = 1) →
      ∃ i ≤ a, ∃ j ≤ b, ∃ u v : ℕ, possible qa a r i u ∧ possible qb b s j v ∧
        i * (i - 1) / 2 + i * j + (u + v) + 1 = m := by
  classical
  intro possible a b r s qa qb ha hra hsb hc sa sb
  obtain ⟨f, hf, of⟩ := sideLabels hra qa sa
  obtain ⟨g, hg, og⟩ := sideLabels hsb qb sb
  have hall : (((univ ×ˢ univ : Finset (Fin a × Fin a)).filter
      fun p => p.1.val < p.2.val ∧ decide (p.1 ≠ p.2) = true)).card = a * (a - 1) / 2 := by
    have h := card_lt_pairs (univ : Finset (Fin a))
    simp only [mem_univ, and_self, filter_true, card_univ, Fintype.card_fin] at h
    exact h
  have hnb : a + b ≤ 2 * c := by
    have h1 : b ≤ a * b := Nat.le_mul_of_pos_left b ha
    have h2 : a ≤ a * (a - 1) / 2 + 2 := by
      rcases a with _ | _ | _ | k
      · omega
      · norm_num
      · norm_num
      · have h3 : (k + 3) * (k + 2) / 2 ≥ k + 3 := by
          have : 2 * (k + 3) ≤ (k + 3) * (k + 2) := by nlinarith
          omega
        simpa [Nat.add_sub_cancel] using h3.trans (Nat.le_add_right _ 2)
    omega
  by_contra miss
  apply graphSides (a := a) (b := b) (r := r) (s := s) (c := c) (m := m) hnb
    (fun i j => decide (i ≠ j)) (fun i => by simp)
    (fun i j => by simp [ne_comm]) (by rw [hall]; exact hc) f g hf hg ?_ hp
  intro S T eqm
  rw [card_lt_pairs S] at eqm
  apply miss
  exact ⟨S.card, by simpa using S.card_le_univ, T.card, by simpa using T.card_le_univ,
    _, _, of S, og T, eqm⟩

/-- Minimum-degree bound via `K_k` + `t` edges to `none`: cuts `c ≤ (d+1)^2` in half. -/
theorem triangle_bound {c m : ℕ} (hp : P c m) (hm : m < c) :
    2 * (c - 1) < (c - m + 2) * (c - m + 1) := by
  by_contra! hge
  let d := c - m
  have hd : 1 ≤ d := by omega
  have hex : ∃ k : ℕ, c - 1 < (k + 1) * k / 2 := by
    refine ⟨c + 2, ?_⟩
    have hcle : c - 1 ≤ c := Nat.sub_le c 1
    have : 2 * (c - 1) + 1 < (c + 2 + 1) * (c + 2) := by nlinarith
    omega
  classical
  let k := Nat.find hex
  have hk_lt : c - 1 < (k + 1) * k / 2 := Nat.find_spec hex
  have hk_ge : d + 2 ≤ k := by
    by_contra! hlt
    have h1 : (k + 1) * k ≤ (d + 2) * (d + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : (k + 1) * k / 2 ≤ (d + 2) * (d + 1) / 2 := Nat.div_le_div_right h1
    dsimp only [d] at h2
    omega
  have hk_pos : 0 < k := by omega
  have hk_le : k * (k - 1) / 2 ≤ c - 1 := by
    have hprev := Nat.find_min hex (m := k - 1) (by omega)
    have hkm : k - 1 + 1 = k := by omega
    rw [hkm] at hprev
    omega
  let t := (c - 1) - k * (k - 1) / 2
  have ht_lt : t < k := by
    have htri : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
      have : (k + 1) * k = k * (k - 1) + 2 * k := by
        cases k with
        | zero => omega
        | succ n => simp [Nat.succ_mul, Nat.mul_succ]; ring
      omega
    omega
  have hc_eq : c = k * (k - 1) / 2 + k * 0 + (t + 0) + 1 := by omega
  obtain ⟨i, hi, j, hj, u, v, hu, hv, hit⟩ :=
    split_required hp k 0 t 0 false false hk_pos ht_lt.le (le_refl 0) hc_eq (by simp) (by simp)
  simp only [Bool.false_eq_true, if_false] at hu hv
  have hj0 : j = 0 := by omega
  have hv0 : v = 0 := by omega
  subst hj0 hv0
  by_cases hik : i = k
  · subst hik
    have hut : u = t := by omega
    omega
  · have hi_le : i ≤ k - 1 := by omega
    have htri_mono : i * (i - 1) / 2 ≤ (k - 1) * (k - 2) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul hi_le (by omega))
    have htri_step : k * (k - 1) / 2 = (k - 1) * (k - 2) / 2 + (k - 1) := by
      rcases k with _ | _ | n
      · omega
      · omega
      · have : (n + 2) * (n + 1) = (n + 1) * n + 2 * (n + 1) := by ring
        have hdiv : ((n + 1) * n + 2 * (n + 1)) / 2 = (n + 1) * n / 2 + (n + 1) := by omega
        simpa [Nat.add_sub_cancel] using congrArg (· / 2) this |>.trans hdiv
    omega

/-- `3 ∣ (c - m)` for every surviving interior pair in `H2`. -/
theorem three_dvd_gap {c m : ℕ} (hp : P c m) (hc10 : 10 < c) (hm3 : 3 ≤ m) (hgap : c + 2 < 2 * m)
    (heven : 2 ∣ (c - m)) : 3 ∣ (c - m) := by
  by_contra hndvd
  let d := c - m
  let E := c - 1
  let b := E / 3
  let t := E % 3
  have hE_ge : 2 * d + 2 ≤ E := by omega
  have hE_eq : E = 3 * b + t := (Nat.div_add_mod E 3).symm
  have ht_lt : t < 3 := Nat.mod_lt E (by omega)
  have hb_ge : 3 ≤ b := by omega
  have h2b_gt : d < 2 * b := by omega
  have hd_even : d % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp heven
  have hd_n3 : d % 3 ≠ 0 := fun h => hndvd (Nat.dvd_iff_mod_eq_zero.mpr h)
  have ht_cases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  rcases ht_cases with ht0 | ht1 | ht2
  · -- E = 3 * b
    have hreq := required hp 2 b 0 b false false (by omega) (by omega) (by omega) (le_refl b)
      (by omega) (by simp) (by simp)
    obtain ⟨i, hi, j, hj, u, v, hu, hv, hit⟩ := hreq
    simp only [Bool.false_eq_true, if_false] at hu hv
    have hb_even : b % 2 = 0 := by
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> omega
    have hsp := split_required hp 2 (b - 1) 2 (b - 1) false false (by omega) (le_refl 2)
      (le_refl (b - 1)) (by omega) (by simp) (by simp)
    obtain ⟨i', hi', j', hj', u', v', hu', hv', hit'⟩ := hsp
    simp only [Bool.false_eq_true, if_false] at hu' hv'
    have : i' = 0 ∨ i' = 1 ∨ i' = 2 := by omega
    rcases this with rfl | rfl | rfl <;> norm_num at hit' <;> omega
  · -- E = 3 * b + 1
    have hreq := required hp 2 b 1 b true false (by omega) (by omega) (by omega) (le_refl b)
      (by omega) (by simp) (by simp)
    obtain ⟨i, hi, j, hj, u, v, hu, hv, hit⟩ := hreq
    simp only [↓reduceIte, Bool.false_eq_true] at hu hv
    have hb_even : b % 2 = 0 := by
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp at hu <;> omega
    have hsp := split_required hp 2 b 0 b false false (by omega) (by omega) (le_refl b)
      (by omega) (by simp) (by simp)
    obtain ⟨i', hi', j', hj', u', v', hu', hv', hit'⟩ := hsp
    simp only [Bool.false_eq_true, if_false] at hu' hv'
    have : i' = 0 ∨ i' = 1 ∨ i' = 2 := by omega
    rcases this with rfl | rfl | rfl <;> norm_num at hit' <;> omega
  · -- E = 3 * b + 2
    have hreq1 := required hp 2 b 2 b false false (by omega) (by omega) (le_refl 2) (le_refl b)
      (by omega) (by simp) (by simp)
    obtain ⟨i, hi, j, hj, u, v, hu, hv, hit⟩ := hreq1
    simp only [Bool.false_eq_true, if_false] at hu hv
    have hb_odd : b % 2 = 1 := by
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> omega
    have hreq2 := required hp 3 b 1 1 true true (by omega) (by omega) (by omega) (by omega)
      (by omega) (by simp) (by simp)
    obtain ⟨i', hi', j', hj', u', v', hu', hv', hit'⟩ := hreq2
    simp only [↓reduceIte] at hu' hv'
    have : i' = 0 ∨ i' = 1 ∨ i' = 2 ∨ i' = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · simp at hu'; split_ifs at hv' <;> omega
    · simp at hu'; split_ifs at hv' <;> omega
    · simp at hu'; split_ifs at hv' <;> omega
    · simp at hu'; split_ifs at hv' <;> omega

/-- Path `P_3` on `Fin 3` (`0-1` and `1-2`) + complete bipartite to `Fin b` + all edges to `none`. -/
theorem path3_split_avoids {b c m : ℕ} (_hb : 1 ≤ b) (hc : c = 4 * b + 6)
    (h1 : ∀ j ≤ b, 4 * j + 6 ≠ m)
    (h2 : ∀ j ≤ b, 3 * j + 3 ≠ m ∧ 3 * j + 4 ≠ m)
    (h3 : ∀ j ≤ b, 2 * j + 2 ≠ m)
    (h4 : ∀ j ≤ b, j + 1 ≠ m) : ¬ P c m := by
  classical
  let adj : Fin 3 → Fin 3 → Bool := fun i j =>
    decide ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) ∨
            (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1))
  have hirr : ∀ i, adj i i = false := by decide
  have hsym : ∀ i j, adj i j = adj j i := by decide
  have hEcard : ((univ ×ˢ univ : Finset (Fin 3 × Fin 3)).filter
      fun p => p.1.val < p.2.val ∧ adj p.1 p.2 = true).card = 2 := by decide
  have hS_bound : ∀ S : Finset (Fin 3),
      let eS := (((univ ×ˢ univ : Finset (Fin 3 × Fin 3)).filter
        fun p => p.1.val < p.2.val ∧ adj p.1 p.2 = true).filter
          fun p => p.1 ∈ S ∧ p.2 ∈ S).card
      (S.card = 3 → eS = 2) ∧ (S.card = 2 → eS = 0 ∨ eS = 1) ∧
      (S.card = 1 → eS = 0) ∧ (S.card = 0 → eS = 0) := by decide
  obtain ⟨f, hf, of⟩ := sideLabels (d := 3) (r := 3) (le_refl 3) false (by simp)
  obtain ⟨g, hg, og⟩ := sideLabels (d := b) (r := b) (le_refl b) false (by simp)
  apply graphSides (a := 3) (b := b) (r := 3) (s := b) (c := c) (m := m) (by omega)
    adj hirr hsym (by rw [hEcard]; omega) f g hf hg
  intro S T eqm
  have hS := hS_bound S
  have hof := of S
  have hog := og T
  simp only [Bool.false_eq_true, if_false] at hof hog
  have hSc : S.card ≤ 3 := by simpa using S.card_le_univ
  have hTc : T.card ≤ b := by simpa using T.card_le_univ
  have hu : (S.image f).eraseNone.card = S.card := by omega
  have hv : (T.image g).eraseNone.card = T.card := by omega
  dsimp only at hS
  rw [hu, hv] at eqm
  have : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
  rcases this with hs0 | hs1 | hs2 | hs3
  · have he := hS.2.2.2 hs0; rw [he, hs0] at eqm; exact h4 T.card hTc (by omega)
  · have he := hS.2.2.1 hs1; rw [he, hs1] at eqm; exact h3 T.card hTc (by omega)
  · rcases hS.2.1 hs2 with he0 | he1
    · rw [he0, hs2] at eqm; exact (h2 T.card hTc).1 (by omega)
    · rw [he1, hs2] at eqm; exact (h2 T.card hTc).2 (by omega)
  · have he := hS.1 hs3; rw [he, hs3] at eqm; exact h1 T.card hTc (by omega)

/-- `4 ∣ (c - m)` for every surviving interior pair in `H2` (using `6 ∣ (c - m)`). -/
theorem four_dvd_gap {c m : ℕ} (hp : P c m) (hc10 : 10 < c) (hm3 : 3 ≤ m) (hgap : c + 2 < 2 * m)
    (h2 : 2 ∣ (c - m)) (h3 : 3 ∣ (c - m)) : 4 ∣ (c - m) := by
  by_contra hndvd
  let d := c - m
  let E := c - 1
  let b := E / 4
  let t := E % 4
  have hd2 : d % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2
  have hd3 : d % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp h3
  have hd_n4 : d % 4 ≠ 0 := fun h => hndvd (Nat.dvd_iff_mod_eq_zero.mpr h)
  have hd_ge : 6 ≤ d := by omega
  have hE_ge : 2 * d + 2 ≤ E := by omega
  have hE_eq : E = 4 * b + t := (Nat.div_add_mod E 4).symm
  have ht_lt : t < 4 := Nat.mod_lt E (by omega)
  have hb_ge : 3 ≤ b := by omega
  have ht_cases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  rcases ht_cases with ht0 | ht1 | ht2 | ht3
  · -- E = 4 * b
    have h2b : d < 2 * b := by omega
    have hreq := required hp 4 b 0 0 false false (by omega) (by omega) (by omega) (by omega)
      (by omega) (by simp) (by simp)
    obtain ⟨i, hi, j, hj, u, v, hu, hv, hit⟩ := hreq
    simp only [Bool.false_eq_true, if_false] at hu hv
    have hb3 : b % 3 = 0 := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> omega
    have hsp := split_required hp 3 (b - 1) 1 (b - 1) true false (by omega) (by omega)
      (le_refl (b - 1)) (by omega) (by simp) (by simp)
    obtain ⟨i', hi', j', hj', u', v', hu', hv', hit'⟩ := hsp
    simp only [↓reduceIte, Bool.false_eq_true] at hu' hv'
    have : i' = 0 ∨ i' = 1 ∨ i' = 2 ∨ i' = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp at hu' <;> norm_num at hit' <;> omega
  · -- E = 4 * b + 1
    have h2b : d < 2 * b := by omega
    have hreq := required hp 4 b 1 0 true false (by omega) (by omega) (by omega) (by omega)
      (by omega) (by simp) (by simp)
    obtain ⟨i, hi, j, hj, u, v, hu, hv, hit⟩ := hreq
    simp only [↓reduceIte, Bool.false_eq_true] at hu hv
    have hb3 : b % 3 = 0 := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> simp at hu <;> omega
    apply path3_split_avoids (b := b - 1) (c := c) (m := m) (by omega) (by omega) ?_ ?_ ?_ ?_ hp
    · intro j hj; omega
    · intro j hj; constructor <;> omega
    · intro j hj; omega
    · intro j hj; omega
  · -- E = 4 * b + 2
    have h2b : d ≤ 2 * b := by omega
    have hb3 : b % 3 = 0 := by
      by_cases hlt : d < 2 * b
      · have hreq := required hp 4 b 1 1 true true (by omega) (by omega) (by omega) (by omega)
          (by omega) (by simp) (by simp)
        obtain ⟨i, hi, j, hj, u, v, hu, hv, hit⟩ := hreq
        simp only [↓reduceIte] at hu hv
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl
        · simp at hu; split_ifs at hv <;> omega
        · simp at hu; split_ifs at hv <;> omega
        · simp at hu; split_ifs at hv <;> omega
        · simp at hu; split_ifs at hv <;> omega
        · simp at hu; split_ifs at hv <;> omega
      · omega
    have hsp := split_required hp 3 (b - 1) 3 (b - 1) false false (by omega) (le_refl 3)
      (le_refl (b - 1)) (by omega) (by simp) (by simp)
    obtain ⟨i', hi', j', hj', u', v', hu', hv', hit'⟩ := hsp
    simp only [Bool.false_eq_true, if_false] at hu' hv'
    have : i' = 0 ∨ i' = 1 ∨ i' = 2 ∨ i' = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> norm_num at hit' <;> omega
  · -- E = 4 * b + 3
    have h2b : d ≤ 2 * b := by omega
    have hreq := required hp 3 b 3 b false false (by omega) (by omega) (le_refl 3) (le_refl b)
      (by omega) (by simp) (by simp)
    obtain ⟨i, hi, j, hj, u, v, hu, hv, hit⟩ := hreq
    simp only [Bool.false_eq_true, if_false] at hu hv
    have hb3 : b % 3 = 2 := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> omega
    have hsp := split_required hp 3 b 0 b false false (by omega) (by omega) (le_refl b)
      (by omega) (by simp) (by simp)
    obtain ⟨i', hi', j', hj', u', v', hu', hv', hit'⟩ := hsp
    simp only [Bool.false_eq_true, if_false] at hu' hv'
    have : i' = 0 ∨ i' = 1 ∨ i' = 2 ∨ i' = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> norm_num at hit' <;> omega

/-- Circulant-band graph on `Fin a` (`k` full step layers `1..k` plus `r` edges
of step `k+1`, assuming `2 * (k + 1) < a` and `r ≤ a`) has `k * a + r` edges and
every vertex has degree in `{2 * k, 2 * k + 1, 2 * k + 2}`. -/
theorem circulant_avoids_deg {a b k r c m : ℕ}
    (ha : 2 * (k + 1) < a) (hr : r ≤ a) (hm : m < c)
    (hc : c = (k * a + r) + (a + 1) * b + 1)
    (hndvd : ¬ (a + 1) ∣ (c - m))
    (h2b : c - m < 2 * b)
    (havoid : ∀ deg : ℕ, 2 * k ≤ deg → deg ≤ 2 * k + 2 →
      ∀ j ≤ b, deg + b + a * (b - j) ≠ c - m) :
    ¬ P c m := by
  classical
  let mkEdge (s : ℕ) (x : Fin a) : Fin a × Fin a :=
    let y : Fin a := ⟨(x.val + s) % a, Nat.mod_lt _ (by omega)⟩
    if x.val < y.val then (x, y) else (y, x)
  let layer (s : ℕ) (n : ℕ) : Finset (Fin a × Fin a) :=
    ((univ : Finset (Fin a)).filter fun x => x.val < n).image (mkEdge s)
  let E : Finset (Fin a × Fin a) :=
    ((Finset.Icc 1 k).biUnion fun s => layer s a) ∪ layer (k + 1) r
  have hmk_lt (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s ≤ k + 1) (x : Fin a) :
      (mkEdge s x).1.val < (mkEdge s x).2.val := by
    dsimp only [mkEdge]
    have hne : x.val ≠ (x.val + s) % a := by
      intro heq
      have h1 : (x.val + s) % a = x.val % a := by rw [← heq, Nat.mod_eq_of_lt x.isLt]
      have h2 : s % a = 0 := by
        have := Nat.ModEq.add_left_cancel' x.val (show x.val + s ≡ x.val + 0 [MOD a] by
          simpa [Nat.ModEq] using h1)
        simpa [Nat.ModEq] using this
      rw [Nat.mod_eq_of_lt (by omega)] at h2
      omega
    split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne)
  have hmk_eq (s₁ s₂ : ℕ) (hs1 : 1 ≤ s₁) (hs1' : s₁ ≤ k + 1)
      (hs2 : 1 ≤ s₂) (hs2' : s₂ ≤ k + 1) (x₁ x₂ : Fin a)
      (heq : mkEdge s₁ x₁ = mkEdge s₂ x₂) : s₁ = s₂ ∧ x₁ = x₂ := by
    have hdiff (s : ℕ) (hs : s < a) (x : Fin a) :
        (((x.val + s) % a + a - x.val) % a = s) := by
      by_cases hlt : x.val + s < a
      · rw [Nat.mod_eq_of_lt hlt]
        have : x.val + s + a - x.val = a + s := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hs]
      · have hmod : (x.val + s) % a = x.val + s - a := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        have : x.val + s - a + a - x.val = s := by omega
        rw [this, Nat.mod_eq_of_lt hs]
    let y₁ : Fin a := ⟨(x₁.val + s₁) % a, Nat.mod_lt _ (by omega)⟩
    let y₂ : Fin a := ⟨(x₂.val + s₂) % a, Nat.mod_lt _ (by omega)⟩
    have hpair : (x₁ = x₂ ∧ y₁ = y₂) ∨ (x₁ = y₂ ∧ y₁ = x₂) := by
      dsimp only [mkEdge] at heq
      split_ifs at heq with h1 h2 h2
      · exact Or.inl ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
      · exact Or.inr ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
      · exact Or.inr ⟨congrArg Prod.snd heq, congrArg Prod.fst heq⟩
      · exact Or.inl ⟨congrArg Prod.snd heq, congrArg Prod.fst heq⟩
    rcases hpair with ⟨rfl, hy⟩ | ⟨hx, hy⟩
    · have hval : (x₁.val + s₁) % a = (x₁.val + s₂) % a := congrArg Fin.val hy
      have hd1 := hdiff s₁ (by omega) x₁
      have hd2 := hdiff s₂ (by omega) x₁
      rw [hval] at hd1
      exact ⟨hd1.symm.trans hd2, rfl⟩
    · exfalso
      have hx' : x₁.val = (x₂.val + s₂) % a := congrArg Fin.val hx
      have hy' : (x₁.val + s₁) % a = x₂.val := congrArg Fin.val hy
      have hsum : (x₂.val + (s₂ + s₁)) % a = x₂.val % a := by
        calc (x₂.val + (s₂ + s₁)) % a = ((x₂.val + s₂) + s₁) % a := by rw [Nat.add_assoc]
          _ = ((x₂.val + s₂) % a + s₁) % a := by rw [Nat.add_mod (x₂.val + s₂) s₁, Nat.add_mod ((x₂.val + s₂) % a) s₁, Nat.mod_mod]
          _ = (x₁.val + s₁) % a := by rw [← hx']
          _ = x₂.val := hy'
          _ = x₂.val % a := (Nat.mod_eq_of_lt x₂.isLt).symm
      have hzero : (s₂ + s₁) % a = 0 := by
        have := Nat.ModEq.add_left_cancel' x₂.val (show x₂.val + (s₂ + s₁) ≡ x₂.val + 0 [MOD a] by
          simpa [Nat.ModEq] using hsum)
        simpa [Nat.ModEq] using this
      rw [Nat.mod_eq_of_lt (by omega)] at hzero
      omega
  have hlayer_card (s n : ℕ) (hs1 : 1 ≤ s) (hs2 : s ≤ k + 1) (hn : n ≤ a) :
      (layer s n).card = n := by
    rw [Finset.card_image_of_injective _ (fun x₁ x₂ h => (hmk_eq s s hs1 hs2 hs1 hs2 x₁ x₂ h).2)]
    have hfilt : ((univ : Finset (Fin a)).filter fun x => x.val < n).card = (Finset.range n).card := by
      refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
      · intro x hx; exact Finset.mem_range.mpr (mem_filter.mp hx).2
      · intro x₁ _ x₂ _ h; exact Fin.ext h
      · intro m hm
        have hm' : m < n := Finset.mem_range.mp hm
        exact ⟨⟨m, by omega⟩, by simp [hm'], rfl⟩
    simpa [Finset.card_range] using hfilt
  have hlayer_disj (s₁ s₂ n₁ n₂ : ℕ) (hs1 : 1 ≤ s₁) (hs1' : s₁ ≤ k + 1)
      (hs2 : 1 ≤ s₂) (hs2' : s₂ ≤ k + 1) (hne : s₁ ≠ s₂) :
      Disjoint (layer s₁ n₁) (layer s₂ n₂) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨x₁, _, rfl⟩ := mem_image.mp hp1
    obtain ⟨x₂, _, heq⟩ := mem_image.mp hp2
    exact hne (hmk_eq s₁ s₂ hs1 hs1' hs2 hs2' x₁ x₂ heq.symm).1
  have hE_card : E.card = k * a + r := by
    have hdisj_top : Disjoint ((Finset.Icc 1 k).biUnion fun s => layer s a) (layer (k + 1) r) := by
      rw [Finset.disjoint_biUnion_left]
      intro s hs
      rw [Finset.mem_Icc] at hs
      exact hlayer_disj s (k + 1) a r hs.1 (by omega) (by omega) (le_refl _) (by omega)
    rw [Finset.card_union_of_disjoint hdisj_top, Finset.card_biUnion]
    · have hsum : ∑ s ∈ Finset.Icc 1 k, (layer s a).card = k * a := by
        calc ∑ s ∈ Finset.Icc 1 k, (layer s a).card
            = ∑ _s ∈ Finset.Icc 1 k, a := Finset.sum_congr rfl fun s hs => by
                rw [Finset.mem_Icc] at hs; exact hlayer_card s a hs.1 (by omega) (le_refl a)
          _ = k * a := by simp
      rw [hsum, hlayer_card (k + 1) r (by omega) (le_refl _) hr]
    · intro s₁ hs₁ s₂ hs₂ hne
      simp only [mem_coe, Finset.mem_Icc] at hs₁ hs₂
      exact hlayer_disj s₁ s₂ a a hs₁.1 (by omega) hs₂.1 (by omega) hne
  have hinc_layer (s n : ℕ) (hs1 : 1 ≤ s) (hs2 : s ≤ k + 1) (hn : n ≤ a) (v : Fin a) :
      ((layer s n).filter fun p => p.1 = v ∨ p.2 = v).card ≤ 2 ∧
      (n = a → ((layer s n).filter fun p => p.1 = v ∨ p.2 = v).card = 2) := by
    let xA : Fin a := v
    let xB : Fin a := ⟨(v.val + a - s) % a, Nat.mod_lt _ (by omega)⟩
    have hB_img : (xB.val + s) % a = v.val := by
      by_cases hlt : v.val < s
      · have h1 : (v.val + a - s) % a = v.val + a - s := Nat.mod_eq_of_lt (by omega)
        simp only [xB, h1]
        have : v.val + a - s + s = v.val + a := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
      · have h1 : (v.val + a - s) % a = v.val - s := by
          have : v.val + a - s = (v.val - s) + a := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        simp only [xB, h1]
        have : v.val - s + s = v.val := by omega
        rw [this, Nat.mod_eq_of_lt v.isLt]
    have hAB_ne : xA ≠ xB := by
      intro h
      have hv1 : xB.val = v.val := (congrArg Fin.val h).symm
      rw [hv1] at hB_img
      have hzero : s % a = 0 := by
        have := Nat.ModEq.add_left_cancel' v.val (show v.val + s ≡ v.val + 0 [MOD a] by
          simpa [Nat.ModEq, Nat.mod_eq_of_lt v.isLt] using hB_img)
        simpa [Nat.ModEq] using this
      rw [Nat.mod_eq_of_lt (by omega)] at hzero
      omega
    have hmem_iff (x : Fin a) : ((mkEdge s x).1 = v ∨ (mkEdge s x).2 = v) ↔ x = xA ∨ x = xB := by
      have h1 : ((mkEdge s x).1 = v ∨ (mkEdge s x).2 = v) ↔
          x = v ∨ (x.val + s) % a = v.val := by
        dsimp only [mkEdge]
        split_ifs <;> simp [Fin.ext_iff, or_comm]
      rw [h1]
      constructor
      · rintro (rfl | hy)
        · exact Or.inl rfl
        · right
          apply Fin.ext
          have h2 : (x.val + s) % a = (xB.val + s) % a := hy.trans hB_img.symm
          have h3 : x.val ≡ xB.val [MOD a] := Nat.ModEq.add_right_cancel' s h2
          simpa [Nat.ModEq, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt xB.isLt] using h3
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr hB_img
    have hsub : ((layer s n).filter fun p => p.1 = v ∨ p.2 = v) ⊆ {mkEdge s xA, mkEdge s xB} := by
      intro p hp
      rw [mem_filter] at hp
      obtain ⟨x, _, rfl⟩ := mem_image.mp hp.1
      rcases (hmem_iff x).mp hp.2 with hxA | hxB
      · simp [hxA]
      · simp [hxB]
    constructor
    · exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
    · intro hna
      subst n
      have heq : ((layer s a).filter fun p => p.1 = v ∨ p.2 = v) = {mkEdge s xA, mkEdge s xB} := by
        apply Finset.Subset.antisymm hsub
        intro p hp
        simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl
        · rw [mem_filter]; exact ⟨mem_image.mpr ⟨xA, by simp, rfl⟩, (hmem_iff xA).mpr (Or.inl rfl)⟩
        · rw [mem_filter]; exact ⟨mem_image.mpr ⟨xB, by simp, rfl⟩, (hmem_iff xB).mpr (Or.inr rfl)⟩
      rw [heq, Finset.card_pair]
      intro h
      exact hAB_ne (hmk_eq s s hs1 hs2 hs1 hs2 xA xB h).2
  have hdeg_band (v : Fin a) :
      2 * k ≤ (E.filter fun p => p.1 = v ∨ p.2 = v).card ∧
      (E.filter fun p => p.1 = v ∨ p.2 = v).card ≤ 2 * k + 2 := by
    have hdisj_top : Disjoint
        (((Finset.Icc 1 k).biUnion fun s => layer s a).filter fun p => p.1 = v ∨ p.2 = v)
        ((layer (k + 1) r).filter fun p => p.1 = v ∨ p.2 = v) := by
      apply Finset.disjoint_filter_filter
      rw [Finset.disjoint_biUnion_left]
      intro s hs
      rw [Finset.mem_Icc] at hs
      exact hlayer_disj s (k + 1) a r hs.1 (by omega) (by omega) (le_refl _) (by omega)
    have hsplit : (E.filter fun p => p.1 = v ∨ p.2 = v) =
        (((Finset.Icc 1 k).biUnion fun s => layer s a).filter fun p => p.1 = v ∨ p.2 = v) ∪
        ((layer (k + 1) r).filter fun p => p.1 = v ∨ p.2 = v) := by
      simp [E, Finset.filter_union]
    rw [hsplit, Finset.card_union_of_disjoint hdisj_top]
    have hbi : (((Finset.Icc 1 k).biUnion fun s => layer s a).filter fun p => p.1 = v ∨ p.2 = v) =
        (Finset.Icc 1 k).biUnion fun s => (layer s a).filter fun p => p.1 = v ∨ p.2 = v := by
      ext p; simp only [mem_filter, mem_biUnion]
      exact ⟨fun ⟨⟨s, hs, hp⟩, hv⟩ => ⟨s, hs, hp, hv⟩, fun ⟨s, hs, hp, hv⟩ => ⟨⟨s, hs, hp⟩, hv⟩⟩
    rw [hbi, Finset.card_biUnion]
    · have hmain : ∑ s ∈ Finset.Icc 1 k, ((layer s a).filter fun p => p.1 = v ∨ p.2 = v).card = 2 * k := by
        calc ∑ s ∈ Finset.Icc 1 k, ((layer s a).filter fun p => p.1 = v ∨ p.2 = v).card
            = ∑ _s ∈ Finset.Icc 1 k, 2 := Finset.sum_congr rfl fun s hs => by
                rw [Finset.mem_Icc] at hs
                exact (hinc_layer s a hs.1 (by omega) (le_refl a) v).2 rfl
          _ = 2 * k := by simp [mul_comm]
      have htop := (hinc_layer (k + 1) r (by omega) (le_refl _) hr v).1
      omega
    · intro s₁ hs₁ s₂ hs₂ hne
      simp only [mem_coe, Finset.mem_Icc] at hs₁ hs₂
      exact Finset.disjoint_filter_filter (hlayer_disj s₁ s₂ a a hs₁.1 (by omega) hs₂.1 (by omega) hne)
  let adj : Fin a → Fin a → Bool := fun i j => decide ((i, j) ∈ E ∨ (j, i) ∈ E)
  have hE_lt (p : Fin a × Fin a) (hp : p ∈ E) : p.1.val < p.2.val := by
    simp only [E, mem_union, mem_biUnion, Finset.mem_Icc] at hp
    rcases hp with ⟨s, hs, hp'⟩ | hp'
    · obtain ⟨x, _, rfl⟩ := mem_image.mp hp'
      exact hmk_lt s hs.1 (by omega) x
    · obtain ⟨x, _, rfl⟩ := mem_image.mp hp'
      exact hmk_lt (k + 1) (by omega) (le_refl _) x
  have hirr : ∀ i, adj i i = false := by
    intro i
    simp only [adj, decide_eq_false_iff_not, not_or]
    exact ⟨fun h => by have := hE_lt (i, i) h; dsimp only at this; omega, fun h => by have := hE_lt (i, i) h; dsimp only at this; omega⟩
  have hsym : ∀ i j, adj i j = adj j i := by
    intro i j; simp [adj]; exact Bool.or_comm _ _
  have hE_eq : ((univ ×ˢ univ : Finset (Fin a × Fin a)).filter
      fun p => p.1.val < p.2.val ∧ adj p.1 p.2 = true) = E := by
    ext ⟨i, j⟩
    simp only [mem_filter, mem_product, mem_univ, true_and, adj, decide_eq_true_eq]
    constructor
    · rintro ⟨hlt, h1 | h2⟩
      · exact h1
      · have := hE_lt (j, i) h2; dsimp only at this; omega
    · intro h
      exact ⟨hE_lt (i, j) h, Or.inl h⟩
  obtain ⟨f, hf, of⟩ := sideLabels (d := a) (r := 0) (Nat.zero_le a) false (by simp)
  obtain ⟨g, hg, og⟩ := sideLabels (d := b) (r := b) (le_refl b) false (by simp)
  have hnb : a + b ≤ 2 * c := by
    have hb1 : b ≤ (a + 1) * b := Nat.le_mul_of_pos_left b (by omega)
    have ha1 : a ≤ c := by
      by_cases hb0 : b = 0
      · omega
      · have : a + 1 ≤ (a + 1) * b := Nat.le_mul_of_pos_right (a + 1) (by omega)
        omega
    omega
  have hab_exp : (a + 1) * b = a * b + b := by ring
  apply graphSides (a := a) (b := b) (r := 0) (s := b) (c := c) (m := m) hnb
    adj hirr hsym (by rw [hE_eq, hE_card]; omega) f g hf hg
  intro S T eqm
  rw [hE_eq] at eqm
  have hof := of S
  have hog := og T
  simp only [Bool.false_eq_true, if_false] at hof hog
  have hSc : S.card ≤ a := by simpa using S.card_le_univ
  have hTc : T.card ≤ b := by simpa using T.card_le_univ
  have hu0 : (S.image f).eraseNone.card = 0 := by omega
  have hvT : (T.image g).eraseNone.card = T.card := by omega
  by_cases hSa : S.card = a
  · have hSuniv : S = univ := Finset.eq_univ_of_card S (by simpa using hSa)
    have hEfull : (E.filter fun p => p.1 ∈ S ∧ p.2 ∈ S).card = k * a + r := by
      simp [hSuniv, hE_card]
    rw [hEfull, hSa, hu0, hvT] at eqm
    apply hndvd
    refine ⟨b - T.card, ?_⟩
    have hTmul : (a + 1) * T.card = a * T.card + T.card := by ring
    have hTle : (a + 1) * T.card ≤ (a + 1) * b := Nat.mul_le_mul_left (a + 1) hTc
    rw [Nat.mul_sub]
    omega
  · by_cases hSa1 : S.card = a - 1
    · have hcompl : Sᶜ.card = 1 := by
        have := Finset.card_add_card_compl S
        simp only [Fintype.card_fin] at this
        omega
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcompl
      have hSv : S = univ.erase v := by
        ext x
        simp only [mem_erase, mem_univ, and_true]
        have hx : x ∈ Sᶜ ↔ x = v := by rw [hv, mem_singleton]
        simpa [mem_compl] using hx.not
      have hpart : (E.filter fun p => p.1 ∈ S ∧ p.2 ∈ S).card +
          (E.filter fun p => p.1 = v ∨ p.2 = v).card = E.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext p
          simp only [mem_union, mem_filter, hSv, mem_erase, mem_univ, and_true]
          by_cases h1 : p.1 = v <;> by_cases h2 : p.2 = v <;> simp [h1, h2]
        · rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [mem_filter, hSv, mem_erase, mem_univ, and_true] at hp1 hp2
          rcases hp2.2 with h1 | h2
          · exact hp1.2.1 h1
          · exact hp1.2.2 h2
      have hdb := hdeg_band v
      rw [hSa1, hu0, hvT] at eqm
      have hmul : (a - 1) * T.card + T.card = a * T.card := by
        cases a with
        | zero => omega
        | succ n => simp [Nat.add_mul]
      have hsub : a * (b - T.card) = a * b - a * T.card := Nat.mul_sub a b T.card
      have hab_le : a * T.card ≤ a * b := Nat.mul_le_mul_left a hTc
      have hab1 : (a + 1) * b = a * b + b := by ring
      exact havoid _ hdb.1 hdb.2 T.card hTc (by omega)
    · have hS_le : S.card ≤ a - 2 := by omega
      have hE_le : (E.filter fun p => p.1 ∈ S ∧ p.2 ∈ S).card ≤ k * a + r :=
        (Finset.card_filter_le _ _).trans hE_card.le
      have hmul1 : S.card * T.card ≤ (a - 2) * b := Nat.mul_le_mul hS_le hTc
      have hmul2 : (a - 2) * b + b + 2 * b = (a + 1) * b := by
        have : a - 2 + 1 + 2 = a + 1 := by omega
        calc (a - 2) * b + b + 2 * b = (a - 2 + 1 + 2) * b := by ring
          _ = (a + 1) * b := by rw [this]
      omega

/-- Half-threshold divisibility: for `a ≥ 11`, if `(a + 1) * ((c - m) / 2 + 4) + a ≤ c - 1`,
then `(a + 1) ∣ (c - m)`. -/
theorem half_gap_divides {c m a : ℕ} (hp : P c m) (hm : m < c) (ha : 11 ≤ a)
    (hfit : (a + 1) * ((c - m) / 2 + 4) + a ≤ c - 1) : (a + 1) ∣ (c - m) := by
  by_contra hndvd
  let d := c - m
  let E := c - 1
  let q₀ := E / (a + 1)
  let e₀ := E % (a + 1)
  have hE_eq : E = e₀ + (a + 1) * q₀ := by
    have := Nat.div_add_mod E (a + 1)
    dsimp only [q₀, e₀]
    omega
  have hcE : c = E + 1 := by dsimp only [E]; omega
  have he₀_le : e₀ ≤ a := by
    have := Nat.mod_lt E (show 0 < a + 1 by omega)
    dsimp only [e₀]
    omega
  have hq₀_ge : d / 2 + 4 ≤ q₀ := by
    have hmul : (a + 1) * (d / 2 + 4) ≤ E := by
      dsimp only [d, E]; omega
    exact (Nat.le_div_iff_mul_le (show 0 < a + 1 by omega)).mpr (by simpa [mul_comm] using hmul)
  have h2q₀ : d < 2 * q₀ := by omega
  by_cases hcase1 : ∀ deg : ℕ, deg ≤ 2 → ∀ j ≤ q₀, deg + q₀ + a * (q₀ - j) ≠ d
  · exact circulant_avoids_deg (a := a) (b := q₀) (k := 0) (r := e₀) (c := c) (m := m)
      (by omega) he₀_le hm (by simp; omega) hndvd h2q₀
      (fun deg _ hle j hj => hcase1 deg hle j hj) hp
  · push Not at hcase1
    obtain ⟨deg₀, hdeg₀_le, j₀, _, hhit₀⟩ := hcase1
    let q₃ := q₀ - 3
    have h2q₃ : d < 2 * q₃ := by omega
    have hmod_d : (deg₀ + 3 + q₃) % a = d % a := by
      have h1 : deg₀ + 3 + q₃ = deg₀ + q₀ := by omega
      rw [h1, ← hhit₀, Nat.add_mul_mod_self_left]
    have hshift : (a + 1) * q₀ = 3 * (a + 1) + (a + 1) * q₃ := by
      have : q₀ = 3 + q₃ := by omega
      rw [this]; ring
    by_cases hsub : e₀ + 3 ≤ a
    · apply circulant_avoids_deg (a := a) (b := q₃) (k := 3) (r := e₀ + 3) (c := c) (m := m)
        (by omega) hsub hm (by linarith [hcE, hE_eq, hshift]) hndvd h2q₃ ?_ hp
      intro deg hdeg1 hdeg2 j _ hhit
      change deg + q₃ + a * (q₃ - j) = d at hhit
      have hmod2 : (deg + q₃) % a = (deg₀ + 3 + q₃) % a := by
        rw [hmod_d, ← hhit, Nat.add_mul_mod_self_left]
      have hmeq : deg ≡ deg₀ + 3 [MOD a] := Nat.ModEq.add_right_cancel' q₃ hmod2
      rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmeq
      omega
    · have hrc4 : c = (4 * a + (e₀ + 3 - a)) + (a + 1) * q₃ + 1 := by
        have : 4 * a + (e₀ + 3 - a) = 3 * a + e₀ + 3 := by omega
        linarith [hcE, hE_eq, hshift]
      apply circulant_avoids_deg (a := a) (b := q₃) (k := 4) (r := e₀ + 3 - a) (c := c) (m := m)
        (by omega) (by omega) hm hrc4 hndvd h2q₃ ?_ hp
      intro deg hdeg1 hdeg2 j _ hhit
      change deg + q₃ + a * (q₃ - j) = d at hhit
      have hmod2 : (deg + q₃) % a = (deg₀ + 3 + q₃) % a := by
        rw [hmod_d, ← hhit, Nat.add_mul_mod_self_left]
      have hmeq : deg ≡ deg₀ + 3 [MOD a] := Nat.ModEq.add_right_cancel' q₃ hmod2
      rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmeq
      omega

def H1 : Prop :=
  ∀ c m : ℕ, 10 < c → 3 ≤ m → m < c → c + 2 < 2 * m →
    12 ∣ (c - m) → ¬ 5 ∣ (c - m) →
    2 * (c - 1) < (c - m + 2) * (c - m + 1) →
    c - 1 < 5 * (c - m + 1) →
    (let possible := fun (q : Bool) (n k i u : ℕ) =>
      if q then u = (if i = 0 then 0 else 1) else u ≤ i ∧ u ≤ k ∧ i + k ≤ n + u
     ∀ (a b r s : ℕ) (qa qb : Bool), 0 < a → 0 < b → r ≤ a → s ≤ b →
      c = a * b + (r + s) + 1 → (qa = true → r = 1) → (qb = true → s = 1) →
      ∃ i ≤ a, ∃ j ≤ b, ∃ u v : ℕ, possible qa a r i u ∧ possible qb b s j v ∧
        i * j + (u + v) + 1 = m) →
    (let possible := fun (q : Bool) (n k i u : ℕ) =>
      if q then u = (if i = 0 then 0 else 1) else u ≤ i ∧ u ≤ k ∧ i + k ≤ n + u
     ∀ (a b r s : ℕ) (qa qb : Bool), 0 < a → r ≤ a → s ≤ b →
      c = a * (a - 1) / 2 + a * b + (r + s) + 1 → (qa = true → r = 1) → (qb = true → s = 1) →
      ∃ i ≤ a, ∃ j ≤ b, ∃ u v : ℕ, possible qa a r i u ∧ possible qb b s j v ∧
        i * (i - 1) / 2 + i * j + (u + v) + 1 = m) →
    ¬ P c m

def H2 : Prop :=
  ∀ c m : ℕ, 10 < c → 3 ≤ m → m < c → c + 2 < 2 * m →
    60 ∣ (c - m) →
    2 * (c - 1) < (c - m + 2) * (c - m + 1) →
    (∀ a : ℕ, 2 ≤ a → a * (c - m + 1) ≤ c - 1 → a ∣ (c - m)) →
    (∀ a : ℕ, 11 ≤ a → (a + 1) * ((c - m) / 2 + 4) + a ≤ c - 1 → (a + 1) ∣ (c - m)) →
    (let possible := fun (q : Bool) (n k i u : ℕ) =>
      if q then u = (if i = 0 then 0 else 1) else u ≤ i ∧ u ≤ k ∧ i + k ≤ n + u
     ∀ (a b r s : ℕ) (qa qb : Bool), 0 < a → 0 < b → r ≤ a → s ≤ b →
      c = a * b + (r + s) + 1 → (qa = true → r = 1) → (qb = true → s = 1) →
      ∃ i ≤ a, ∃ j ≤ b, ∃ u v : ℕ, possible qa a r i u ∧ possible qb b s j v ∧
        i * j + (u + v) + 1 = m) →
    (let possible := fun (q : Bool) (n k i u : ℕ) =>
      if q then u = (if i = 0 then 0 else 1) else u ≤ i ∧ u ≤ k ∧ i + k ≤ n + u
     ∀ (a b r s : ℕ) (qa qb : Bool), 0 < a → r ≤ a → s ≤ b →
      c = a * (a - 1) / 2 + a * b + (r + s) + 1 → (qa = true → r = 1) → (qb = true → s = 1) →
      ∃ i ≤ a, ∃ j ≤ b, ∃ u v : ℕ, possible qa a r i u ∧ possible qb b s j v ∧
        i * (i - 1) / 2 + i * j + (u + v) + 1 = m) →
    ¬ P c m

theorem main : H1 → H2 → OMA.R_opg_exact_colorings_of_graphs_R2_H1_R1.H2 := by
  intro h1 h2 c m hc10 hm3 hlt hgap heven _ hdiv htwo hp
  have h3 : 3 ∣ (c - m) := three_dvd_gap hp hc10 hm3 hgap heven
  have h4 : 4 ∣ (c - m) := four_dvd_gap hp hc10 hm3 hgap heven h3
  have h12 : 12 ∣ (c - m) := by
    have : Nat.Coprime 3 4 := by decide
    simpa using this.mul_dvd_of_dvd_of_dvd h3 h4
  have htri : 2 * (c - 1) < (c - m + 2) * (c - m + 1) := triangle_bound hp hlt
  have hsp := split_required hp
  by_cases h5 : 5 ∣ (c - m)
  · have h60 : 60 ∣ (c - m) := by
      have : Nat.Coprime 12 5 := by decide
      simpa using this.mul_dvd_of_dvd_of_dvd h12 h5
    exact h2 c m hc10 hm3 hlt hgap h60 htri hdiv
      (fun a ha hfit => half_gap_divides hp hlt ha hfit) htwo hsp hp
  · have hc5 : c - 1 < 5 * (c - m + 1) := by
      by_contra! hge
      exact h5 (hdiv 5 (by omega) hge)
    exact h1 c m hc10 hm3 hlt hgap h12 h5 htri hc5 htwo hsp hp

end OMA.R_opg_exact_colorings_of_graphs_R2_H1_R1_H2_R1
