import OMAReductions.R_wpc_frame_stewart_conjecture_R1
import Mathlib
open Finset renaming ne_of_mem_erase → 𝒜,mem_erase → 𝒞,mem_of_mem_erase → 𝒢,mem_filter → 𝒥,add_sum_erase → 𝒪,sum_congr → 𝒯,nonempty_iff_ne_empty → 𝒰,univ → 𝒱,mem_singleton → 𝒲,mem_insert → 𝒳,not_nonempty_iff_eq_empty → 𝒴,notMem_empty → 𝒵,card_le_card → 𝒶,sum_add_distrib → 𝒷,min_le → 𝒹,mem_insert_of_mem → 𝒻,le_max' → 𝒾,sum_le_sum → 𝒿,sum_boole → 𝓀,card_insert_of_notMem → 𝓁,erase_subset → 𝓂,erase_right_comm → 𝓅,min'_mem → 𝓇,min'_le → 𝓋,max'_le → 𝓌,filter_subset → 𝓍,notMem_erase → 𝓎,mem_powerset → 𝓏,one_le_card → 𝓓,card_empty → 𝓘,mem_image → 𝓚,card_union_of_disjoint → 𝓜,mem_univ → 𝓠,Ico → 𝓢,mem_Ico → 𝓣,le_min' → 𝓥,card_image_of_injOn → 𝓦,card_erase_add_one → 𝓨,card_erase_of_mem → 𝓩,mem_insert_self → 𝓫,empty_subset → 𝓮,sum_eq_zero → 𝓯,sum_nonneg → 𝓰,sum_equiv → 𝓱,mem_union → 𝓲,mem_sdiff → 𝓳,sup'_le_iff → 𝓻,sum_filter → 𝓼,sum_const → 𝓽,sdiff_empty → 𝓾,orderEmbOfFin_mem → 𝓿,not_nonempty_empty → 𝔀,mul_sum → 𝔁,min_eq_top → 𝔂,mem_powersetCard → 𝔃,max'_mem → 𝔄,le_sup' → 𝔅,le_min → 𝔇,insert_subset → 𝔈,insert_ne_empty → 𝔉,filter_true_of_mem → 𝔊,disjoint_left → 𝔍,disjoint_filter → 𝔎,card_univ → 𝔏,card_singleton → 𝔐,card_insert_le → 𝔑
open Function renaming update_of_ne → 𝒦,update_self → 𝒩,update → 𝒬,comp_def → 𝒽
open List renaming length_eq_zero_iff → 𝓆,getLastD → 𝓪,isChain_cons_cons → 𝓬,length_cons → 𝓴
open Nat renaming choose_succ_succ → 𝒸,sInf_le → 𝓃,strong_induction_on → 𝓈,add_comm → 𝓉,even_mul_pred_self → 𝓊,choose_two_right → 𝓐,choose_one_right → 𝓑,choose_le_choose → 𝓒,mul_div_cancel' → 𝓖,cast_zero → 𝓗,pos_of_ne_zero → 𝓙,sInf_mem → 𝓛,not_lt_zero → 𝓧,zero_sub → 𝓭,choose → 𝓶
open Option.some renaming inj → 𝓔
open Set renaming range → 𝓵,InjOn → 𝓷


/-!
# Frame–Stewart optimality in Regime 2 (slope 8): `p.choose 2 < n ≤ (p + 1).choose 3`

Credit: @longvvy

This file proves `OMA.R_wpc_frame_stewart_conjecture_R1.H1`:
for all `p ≥ 5` and `p.choose 2 < n ≤ (p + 1).choose 3`, `fs p n ≤ optMoves p n`.

Attribution:
- Problem statement from `statements/wpc-frame-stewart-conjecture.lean` (Credit: @mgv27, Apache-2.0).
- Auxiliary path/evacuation/recording lemmas (`Paths`, `Evacuates`, `Recorded`,
  `optMoves_eq_twice_evacuation`, `fs_first_linear`, `fs_second_linear`, `pairPossible`) are
  adapted from `reductions/wpc-frame-stewart-conjecture.R1.lean` (Apache-2.0), where they are
  declared `private`.

Proof overview:
1. **Upper bound (`fs_third_linear`)**: By strong induction on `p ≥ 3`, for
   `p.choose 2 ≤ n ≤ (p + 1).choose 3`, we have `fs p n + 2 * p ^ 2 ≤ 8 * n + 1`, splitting at
   `k = max (p - 1) (n - p.choose 3)` and applying `fs_second_linear` to `k`.
2. **Capacity bound for ≤ 3-move evacuations (`off_start_le3_card`)**: In any valid move sequence
   moving `n` discs from peg `a` to pegs `≠ a` where every disc moves at most `3` times, we have
   `n ≤ p.choose 2`. We prove this via an exact step-monotone potential `Φ₂` over admissible
   "dead-peg" subsets `D ⊆ Fin p \ {a}`, tracking empty working pegs, active peg pairs,
   non-dead stack excess, and returned discs on peg `a`.
3. **Evacuation lower bound (`evacuation_regime2_lower`)**: For any evacuation of `n` discs from
   peg `a` avoiding pegs `a` and `b` in `m` moves, let `U`, `V`, `W` be the discs making `1`, `2`,
   `3` moves respectively. Restricting the move sequence to `K = U ∪ V ∪ W` and appending one
   largest disc moving `a → b` gives `|K| + 1 ≤ p.choose 2`, so `|U| + |V| + |W| ≤ p.choose 2 - 1`.
   Combined with `|U| ≤ p - 2` and `|V| ≤ (p - 1).choose 2`, we obtain
   `3 |U| + 2 |V| + |W| ≤ p ^ 2 - 4`, hence `4 * n ≤ m + (p ^ 2 - 4)`.
4. Combining `optMoves_eq_twice_evacuation`, `evacuation_regime2_lower`, and `fs_third_linear`
   yields `fs p n ≤ optMoves p n`.
-/

namespace OMA.Proof_wpc_frame_stewart_conjecture_R1_H1

open OMA.S_wpc_frame_stewart_conjecture

/-! ### Section 1: Reused path, evacuation, recording, and linear-regime helpers (adapted from R1) -/

private theorem move_symmetric {n p : ℕ} {x y : Fin n → Fin p} (h : Move x y) :
    Move y x := by
  classical
  obtain ⟨d, b, hbc, rfl, he⟩ := h
  exact ⟨d, x d, by simpa [𝒩                   ] using hbc.symm,
    by ext e; by_cases hd : e = d <;> simp [hd], fun e hel => by
      have hne : e ≠ d := ne_of_lt hel
      simpa [𝒦                     hne, 𝒩                   , and_comm] using he e hel⟩

private theorem move_pegs {n p : ℕ} {x y : Fin n → Fin p} (σ : Equiv.Perm (Fin p))
    (h : Move x y) : Move (σ ∘ x) (σ ∘ y) := by
  classical
  obtain ⟨d, b, hbc, rfl, he⟩ := h
  refine ⟨d, σ b, fun h => hbc (σ.injective h), ?_, ?_⟩
  · ext e
    by_cases hd : e = d <;> simp [hd, 𝒽                ]
  · intro e hel
    exact ⟨fun h => (he e hel).1 (σ.injective h), fun h => (he e hel).2 (σ.injective h)⟩

private theorem move_augment {n p : ℕ} (a : Fin p) {x y : Fin n → Fin p}
    (h : Move x y) : Move (Fin.snoc x a) (Fin.snoc y a) := by
  classical
  obtain ⟨d, b, hbc, rfl, he⟩ := h
  refine ⟨d.castSucc, b, by simpa, ?_, ?_⟩
  · ext e
    induction e using Fin.lastCases with
    | last =>
      have hh : Fin.last n ≠ d.castSucc := (Fin.castSucc_ne_last d).symm
      simp [hh]
    | cast e =>
      by_cases hd : e = d
      · subst e
        simp
      · have hh : e.castSucc ≠ d.castSucc := fun h => hd (Fin.castSucc_injective n h)
        simp [hd, hh]
  · intro e hel
    induction e using Fin.lastCases with
    | last => exact (not_lt_of_ge (Fin.le_last _) hel).elim
    | cast e =>
      have hlt : e < d := by simpa using hel
      simpa using he e hlt

private theorem move_restrict {n p : ℕ} {x y : Fin (n + 1) → Fin p}
    (h : Move x y) (hh : x (Fin.last n) = y (Fin.last n)) :
    Move (x ∘ Fin.castSucc) (y ∘ Fin.castSucc) := by
  classical
  obtain ⟨d, b, hbc, rfl, he⟩ := h
  induction d using Fin.lastCases with
  | last => exact (hbc (by simpa using hh.symm)).elim
  | cast d =>
    refine ⟨d, b, hbc, ?_, ?_⟩
    · ext e
      by_cases hd : e = d
      · subst e
        simp [𝒽                ]
      · have ht : e.castSucc ≠ d.castSucc := fun h => hd (Fin.castSucc_injective n h)
        simp [𝒽                , hd, ht]
    · intro e hel
      exact he e.castSucc (by simpa using hel)

private theorem augment_largest {n p : ℕ} {x : Fin n → Fin p} {a b : Fin p} (hab : a ≠ b)
    (hx : ∀ i, x i ≠ a ∧ x i ≠ b) : Move (Fin.snoc x a) (Fin.snoc x b) := by
  classical
  refine ⟨Fin.last n, b, by simpa using hab.symm, ?_, ?_⟩
  · ext i
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simp [Fin.castSucc_ne_last]
  · intro e hel
    induction e using Fin.lastCases with
    | last => exact (lt_irrefl _ hel).elim
    | cast e => simpa using hx e

private theorem largest_changed {n p : ℕ} {x y : Fin (n + 1) → Fin p} (h : Move x y)
    (hc : x (Fin.last n) ≠ y (Fin.last n)) :
    (x ∘ Fin.castSucc) = (y ∘ Fin.castSucc) ∧
    ∀ i : Fin n, x i.castSucc ≠ x (Fin.last n) ∧ x i.castSucc ≠ y (Fin.last n) := by
  classical
  obtain ⟨d, b, hbx, rfl, he⟩ := h
  induction d using Fin.lastCases with
  | last =>
    constructor
    · ext i
      simp [Fin.castSucc_ne_last]
    · intro i
      simpa using he i.castSucc (Fin.castSucc_lt_last i)
  | cast d =>
    exact (hc (by simp [(Fin.castSucc_ne_last d).symm])).elim

private inductive Paths {α : Type*} (R : α → α → Prop) : ℕ → α → α → Prop
  | nil (x : α) : Paths R 0 x x
  | cons {m : ℕ} {x y z : α} : R x y → Paths R m y z → Paths R (m + 1) x z

namespace Paths

private theorem append {α : Type*} {R : α → α → Prop} {m k : ℕ} {x y z : α}
    (h : Paths R m x y) (h' : Paths R k y z) : Paths R (m + k) x z := by
  induction h with
  | nil => simpa using h'
  | cons h _ ih => rw [Nat.succ_add]; exact .cons h (ih h')

private theorem map {α β : Type*} {R : α → α → Prop} {Q : β → β → Prop}
    (f : α → β) (hf : ∀ {a b}, R a b → Q (f a) (f b)) {m : ℕ} {x y : α}
    (h : Paths R m x y) : Paths Q m (f x) (f y) := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (hf h) ih

private theorem reverse {α : Type*} {R : α → α → Prop}
    (hs : ∀ {a b}, R a b → R b a) {m : ℕ} {x y : α}
    (h : Paths R m x y) : Paths R m y x := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih => exact ih.append (.cons (hs h) (.nil _))

private theorem toReachIn {n p m : ℕ} {x y : Fin n → Fin p}
    (h : Paths Move m x y) : ReachIn x y m := by
  induction h with
  | nil x => exact ⟨[x], rfl, rfl, rfl, by simp⟩
  | @cons m x z y h _ ih =>
    obtain ⟨l, hl, hhead, hlast, hchain⟩ := ih
    cases l with
    | nil => simp at hl
    | cons v ls =>
      have hv : v = z := 𝓔               hhead
      subst v
      exact ⟨x :: z :: ls, by simp at hl ⊢; omega, rfl, by simpa using hlast,
        𝓬.mpr                      ⟨h, hchain⟩⟩

private theorem ofReachIn {n p m : ℕ} {x y : Fin n → Fin p}
    (h : ReachIn x y m) : Paths Move m x y := by
  obtain ⟨l, hl, hhead, hlast, hchain⟩ := h
  induction l generalizing m x with
  | nil => simp at hl
  | cons v ls ih =>
    have hv : v = x := 𝓔               hhead
    subst v
    cases ls with
    | nil =>
      have hm : m = 0 := by simpa using hl.symm
      obtain rfl : x = y := 𝓔               hlast
      subst m
      exact .nil _
    | cons z zs =>
      have hh := 𝓬.mp                      hchain
      have hm : (z :: zs).length = m - 1 + 1 := by simp at hl ⊢; omega
      have hs : m - 1 + 1 = m := by simp at hl; omega
      have ht := Paths.cons hh.1 (ih hm rfl (by simpa using hlast) hh.2)
      rwa [hs] at ht

end Paths

private def Evacuates {n p : ℕ} (a b : Fin p) (k : ℕ) : Prop :=
  ∃ x : Fin n → Fin p, Paths Move k (fun _ => a) x ∧ ∀ i, x i ≠ a ∧ x i ≠ b

private theorem evacuates_congr {n p k : ℕ} {a b : Fin p} (σ : Equiv.Perm (Fin p))
    (h : Evacuates (n := n) a b k) : Evacuates (n := n) (σ a) (σ b) k := by
  obtain ⟨x, hx, he⟩ := h
  exact ⟨σ ∘ x, hx.map (σ ∘ ·) (move_pegs σ),
    fun i => ⟨fun h => (he i).1 (σ.injective h), fun h => (he i).2 (σ.injective h)⟩⟩

private theorem evacuates_retarget {n p k : ℕ} {a b d : Fin p} (hab : a ≠ b) (had : a ≠ d)
    (h : Evacuates (n := n) a d k) : Evacuates (n := n) a b k := by
  classical
  simpa [Equiv.swap_apply_of_ne_of_ne had hab] using evacuates_congr (Equiv.swap d b) h

private theorem evacuation_transfer {n p k : ℕ} {a b : Fin p} (hab : a ≠ b)
    (h : Evacuates (n := n) a b k) :
    Paths Move (2 * k + 1) (fun _ : Fin (n + 1) => a) (fun _ => b) := by
  classical
  obtain ⟨x, hx, hxne⟩ := h
  let σ : Equiv.Perm (Fin p) := Equiv.swap a b
  have hfix : σ ∘ x = x := funext fun i => Equiv.swap_apply_of_ne_of_ne (hxne i).1 (hxne i).2
  have hleft := hx.map (Q := @Move (n + 1) p) (fun f : Fin n → Fin p => Fin.snoc f a)
    (fun h => move_augment a h)
  have hright := hx.map (σ ∘ ·) (move_pegs σ)
  have hb : Paths Move k (fun _ => b) x := by
    rw [← hfix]
    convert hright using 2
    simp [σ]
  have hb' := (hb.reverse move_symmetric).map (Q := @Move (n + 1) p)
    (fun f : Fin n → Fin p => Fin.snoc f b) (fun h => move_augment b h)
  have hs := hleft.append (.cons (augment_largest hab hxne) hb')
  have hsa : Fin.snoc (fun _ : Fin n => a) a = (fun _ => a) := by
    ext i; induction i using Fin.lastCases <;> simp
  have hsb : Fin.snoc (fun _ : Fin n => b) b = (fun _ => b) := by
    ext i; induction i using Fin.lastCases <;> simp
  rw [hsa, hsb] at hs
  convert hs using 1
  omega

private theorem first_change {n p m : ℕ} {x y : Fin (n + 1) → Fin p} (h : Paths Move m x y)
    (hd : x (Fin.last n) ≠ y (Fin.last n)) :
    ∃ (k l : ℕ) (u v : Fin (n + 1) → Fin p), m = k + 1 + l ∧
      Paths Move k (x ∘ Fin.castSucc) (u ∘ Fin.castSucc) ∧
      u (Fin.last n) = x (Fin.last n) ∧ u (Fin.last n) ≠ v (Fin.last n) ∧
      Move u v ∧ Paths Move l v y := by
  induction h with
  | nil => exact (hd rfl).elim
  | @cons m x z y hm hp ih =>
    by_cases hxz : x (Fin.last n) = z (Fin.last n)
    · obtain ⟨k, l, u, v, hm', hk, hu, hc, hmv, hl⟩ := ih (fun h => hd (hxz.trans h))
      exact ⟨k + 1, l, u, v, by omega, .cons (move_restrict hm hxz) hk, hu.trans hxz.symm,
        hc, hmv, hl⟩
    · exact ⟨0, m, x, z, by omega, .nil _, rfl, hxz, hm, hp⟩

private theorem restriction_atMost {n p m : ℕ} {x y : Fin (n + 1) → Fin p} (h : Paths Move m x y) :
    ∃ k ≤ m, Paths Move k (x ∘ Fin.castSucc) (y ∘ Fin.castSucc) := by
  induction h with
  | nil => exact ⟨0, le_rfl, .nil _⟩
  | @cons m x z y hm _ ih =>
    obtain ⟨k, hk, hh⟩ := ih
    by_cases heq : x (Fin.last n) = z (Fin.last n)
    · exact ⟨k + 1, by omega, .cons (move_restrict hm heq) hh⟩
    · obtain ⟨he, _⟩ := largest_changed hm heq
      rw [he]
      exact ⟨k, by omega, hh⟩

private theorem transfer_evacuations {n p m : ℕ} {a b : Fin p} (hab : a ≠ b)
    (h : Paths Move m (fun _ : Fin (n + 1) => a) (fun _ => b)) :
    ∃ j k, j + k + 1 ≤ m ∧ Evacuates (n := n) a b j ∧ Evacuates (n := n) a b k := by
  classical
  obtain ⟨j, l, u, v, hr, hj, hua, huv, hmv, hl⟩ := first_change h hab
  obtain ⟨he, hclear⟩ := largest_changed hmv huv
  have hj' : Evacuates (n := n) a b j := by
    apply evacuates_retarget hab (hua ▸ huv)
    exact ⟨u ∘ Fin.castSucc, hj, fun i => hua ▸ hclear i⟩
  let σ : Equiv.Perm (Fin p) := Equiv.swap b a
  have suffix (k : ℕ) (hk : k ≤ l) (h' : Evacuates (n := n) b a k) :
      ∃ j' k', j' + k' + 1 ≤ m ∧ Evacuates (n := n) a b j' ∧ Evacuates (n := n) a b k' :=
    ⟨j, k, by omega, hj', by simpa [σ] using evacuates_congr σ h'⟩
  by_cases hdest : v (Fin.last n) = b
  · obtain ⟨k, hk, hrev⟩ := restriction_atMost (hl.reverse move_symmetric)
    apply suffix k hk
    exact ⟨v ∘ Fin.castSucc, hrev, fun i => by
      have hpt := hclear i
      rw [hua, hdest] at hpt
      have hv := congrFun he i
      exact ⟨fun h => hpt.2 (hv.trans h), fun h => hpt.1 (hv.trans h)⟩⟩
  · obtain ⟨k, t, u', v', hr', hk, hub, huv', huvMove, _⟩ :=
      first_change (hl.reverse move_symmetric) (fun h => hdest h.symm)
    obtain ⟨_, hclear'⟩ := largest_changed huvMove huv'
    apply suffix k (by omega)
    apply evacuates_retarget hab.symm (hub ▸ huv')
    exact ⟨u' ∘ Fin.castSucc, hk, fun i => hub ▸ hclear' i⟩

private theorem three_peg_transfer {p : ℕ} (n : ℕ) (a b c : Fin p)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ k, Paths Move k (fun _ : Fin n => a) (fun _ => b) := by
  induction n generalizing a b c with
  | zero =>
    have he : (fun _ : Fin 0 => a) = (fun _ => b) := by funext i; exact i.elim0
    rw [← he]
    exact ⟨0, .nil _⟩
  | succ n ih =>
    obtain ⟨j, hj⟩ := ih a c b hac hab hbc.symm
    obtain ⟨k, hk⟩ := ih c b a hbc.symm hac.symm hab.symm
    have hj' := hj.map (Q := @Move (n + 1) p) (fun f => Fin.snoc f a)
      (fun h => move_augment a h)
    have hk' := hk.map (Q := @Move (n + 1) p) (fun f => Fin.snoc f b)
      (fun h => move_augment b h)
    have he : (Fin.snoc (fun _ : Fin n => a) a) = (fun _ => a) := by
      ext i; induction i using Fin.lastCases <;> simp
    have hf : (Fin.snoc (fun _ : Fin n => b) b) = (fun _ => b) := by
      ext i; induction i using Fin.lastCases <;> simp
    rw [he] at hj'
    rw [hf] at hk'
    exact ⟨j + (k + 1),
      hj'.append (.cons (augment_largest hab (fun _ => ⟨hac.symm, hbc.symm⟩)) hk')⟩

private theorem optMoves_eq_twice_evacuation (p n : ℕ) (hp : 3 ≤ p) :
    let a : Fin p := ⟨0, by omega⟩
    let b : Fin p := ⟨p - 1, by omega⟩
    optMoves p (n + 1) = 2 * sInf {k : ℕ | Evacuates (n := n) a b k} + 1 := by
  dsimp only
  let a : Fin p := ⟨0, by omega⟩
  let b : Fin p := ⟨p - 1, by omega⟩
  let c : Fin p := ⟨1, by omega⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; simp [a, b] at this; omega
  have hac : a ≠ c := by intro h; have := congrArg Fin.val h; simp [a, c] at this
  have hbc : b ≠ c := by intro h; have := congrArg Fin.val h; simp [b, c] at this; omega
  let E : Set ℕ := {k | Evacuates (n := n) a b k}
  let T : Set ℕ := {m | ReachIn (fun _ : Fin (n + 1) => a) (fun _ => b) m}
  have hE : E.Nonempty := by
    obtain ⟨k, hk⟩ := three_peg_transfer n a c b hac hab hbc.symm
    exact ⟨k, ⟨(fun _ => c), hk, fun _ => ⟨hac.symm, hbc.symm⟩⟩⟩
  have hT : T.Nonempty :=
    ⟨2 * sInf E + 1, (evacuation_transfer hab (𝓛            hE)).toReachIn⟩
  have hopt : optMoves p (n + 1) = sInf T := by
    unfold optMoves
    congr 1
    ext m
    change (∃ h : 0 < p, _) ↔ _
    constructor
    · rintro ⟨_, hm⟩; exact hm
    · intro hm; exact ⟨by omega, hm⟩
  change optMoves p (n + 1) = 2 * sInf E + 1
  rw [hopt]
  apply le_antisymm
  · exact 𝓃           (evacuation_transfer hab (𝓛            hE)).toReachIn
  · obtain ⟨j, k, hjk, hj, hk⟩ := transfer_evacuations hab (Paths.ofReachIn (𝓛            hT))
    have hj' : sInf E ≤ j := 𝓃           hj
    have hk' : sInf E ≤ k := 𝓃           hk
    omega

private inductive Recorded {n p : ℕ} :
    (Fin n → Fin p) → (Fin n → Fin p) → (Fin n → List (Fin p)) → Prop
  | nil (x : Fin n → Fin p) : Recorded x x (fun _ => [])
  | cons {x y : Fin n → Fin p} {d : Fin n} {b : Fin p} {h : Fin n → List (Fin p)}
      (different : b ≠ x d)
      (clear : ∀ e < d, x e ≠ x d ∧ x e ≠ b)
      (tail : Recorded (𝒬               x d b) y h) :
      Recorded x y (𝒬               h d (b :: h d))

private theorem exists_recorded {n p m : ℕ} {x y : Fin n → Fin p} (h : Paths Move m x y) :
    ∃ a, Recorded x y a ∧ (∑ d, (a d).length) = m := by
  classical
  induction h with
  | nil => exact ⟨_, .nil _, by simp⟩
  | @cons m x z y h _ ih =>
    obtain ⟨d, b, hdb, rfl, hc⟩ := h
    obtain ⟨a, ha, hlen⟩ := ih
    refine ⟨_, .cons hdb hc ha, ?_⟩
    rw [← 𝒪                    _ _ (𝓠               d)] at hlen ⊢
    simp only [𝒩                   , 𝓴               ]
    have hsum : (∑ v ∈ 𝒱.erase           d, (𝒬               a d (b :: a d) v).length)
        = ∑ v ∈ 𝒱.erase           d, (a v).length :=
      𝒯                rfl fun v hv => by simp [𝒜                      hv]
    rw [hsum]
    omega

private theorem Recorded.end_peg {n p : ℕ} {x y : Fin n → Fin p}
    {h : Fin n → List (Fin p)} (rec : Recorded x y h) (d : Fin n) :
    (h d).getLastD (x d) = y d := by
  induction rec with
  | nil => simp
  | @cons x y e b h hb hc tail ih =>
    by_cases he : d = e
    · subst e
      cases hd : h d <;> simpa [𝓪            , hd] using ih
    · simpa [𝒦                     he] using ih

private theorem Recorded.first_peg {n p : ℕ} {x y : Fin n → Fin p}
    {h : Fin n → List (Fin p)} (rec : Recorded x y h) (d : Fin n)
    (b : Fin p) (t : List (Fin p)) (ht : h d = b :: t) : b ≠ x d := by
  induction rec with
  | nil => simp at ht
  | @cons x y e c h hc hclear tail ih =>
    by_cases he : d = e
    · subst e
      have hcb : c = b := (List.cons.inj (by simpa using ht)).1
      simpa [hcb] using hc
    · exact (by simpa [he] using ih (by simpa [he] using ht))

private def pairPossible {P : Type*} (small large : P) : List P → List P → Prop
  | [], [] => True
  | x :: xs, [] => x ≠ small ∧ pairPossible x large xs []
  | [], y :: ys => y ≠ large ∧ small ≠ large ∧ small ≠ y ∧ pairPossible small y [] ys
  | x :: xs, y :: ys =>
    (x ≠ small ∧ pairPossible x large xs (y :: ys)) ∨
    (y ≠ large ∧ small ≠ large ∧ small ≠ y ∧ pairPossible small y (x :: xs) ys)
termination_by a b => a.length + b.length
decreasing_by all_goals simp_wf

private theorem Recorded.pair_possible {n p : ℕ} {x y : Fin n → Fin p}
    {h : Fin n → List (Fin p)} (rec : Recorded x y h) {i j : Fin n} (hij : i < j) :
    pairPossible (x i) (x j) (h i) (h j) := by
  classical
  induction rec with
  | nil => rw [pairPossible]; simp
  | @cons x y d b h hdb hc tail ih =>
    by_cases hdi : i = d
    · subst d
      have hji : j ≠ i := ne_of_gt hij
      simp only [𝒩                   , 𝒦                     hji]
      have ih' : pairPossible b (x j) (h i) (h j) := by simpa [hji] using ih
      cases hd : h j <;> simp only [pairPossible, hd] at ih' ⊢
      · exact ⟨hdb, ih'⟩
      · exact Or.inl ⟨hdb, ih'⟩
    · by_cases hdj : j = d
      · subst d
        simp only [𝒦                     hdi, 𝒩                   ]
        have ih' : pairPossible (x i) b (h i) (h j) := by simpa [hdi] using ih
        cases hd : h i <;> simp only [pairPossible, hd] at ih' ⊢
        · exact ⟨hdb, (hc i hij).1, (hc i hij).2, ih'⟩
        · exact Or.inr ⟨hdb, (hc i hij).1, (hc i hij).2, ih'⟩
      · simpa [hdi, hdj] using ih

private theorem pair_once_impossible {P : Type*} {s a : P} :
    ¬ pairPossible s s [a] [a] := by
  simp [pairPossible]

private theorem pair_twice_parallel_impossible {P : Type*} {s a b : P} :
    ¬ pairPossible s s [a, b] [a, b] := by
  simp [pairPossible]

private theorem pair_twice_opposite_impossible {P : Type*} {s a b : P} :
    ¬ pairPossible s s [a, b] [b, a] := by
  simp [pairPossible]

private theorem Recorded.second_ne_first {n p : ℕ} {x y : Fin n → Fin p}
    {h : Fin n → List (Fin p)} (rec : Recorded x y h) (d : Fin n)
    {a b : Fin p} (hab : h d = [a, b]) : a ≠ b := by
  induction rec with
  | nil => simp at hab
  | @cons x y e c h hc hclear tail ih =>
    by_cases he : d = e
    · subst e
      simp only [𝒩                   , List.cons.injEq] at hab
      obtain ⟨rfl, hb⟩ := hab
      have hne := tail.first_peg d b [] hb
      simpa using hne.symm
    · exact ih (by simpa [he] using hab)

private theorem fs_first_linear (p n : ℕ) (hp : 3 ≤ p) (hn : n ≤ p - 1) :
    fs p n ≤ 2 * n - 1 := by
  induction p using 𝓈                       generalizing n with
  | h p ih =>
    rcases p with _ | _ | _ | _ | q
    · omega
    · omega
    · omega
    · interval_cases n <;> norm_num [fs]
    · rw [fs]
      split_ifs with hsmall
      · omega
      · let k : 𝓢          1 n := ⟨1, 𝓣.mpr              ⟨le_rfl, by omega⟩⟩
        have hs : fs (q + 4) 1 = 1 := by simp [fs]
        have hle := ih (q + 3) (by omega) (n - 1) (by omega) (by omega)
        have hmem : 2 * fs (q + 4) 1 + fs (q + 3) (n - 1) ∈
            𝓵         (fun i : 𝓢          1 n => 2 * fs (q + 4) i.val + fs (q + 3) (n - i.val)) :=
          ⟨k, rfl⟩
        have hcost := 𝓃           hmem
        rw [hs] at hcost
        omega

private theorem fs_second_linear (p n : ℕ) (hp : 3 ≤ p)
    (hnlo : p - 1 ≤ n) (hnhi : n ≤ p.choose 2) :
    fs p n + 2 * p ≤ 4 * n + 1 := by
  induction p using 𝓈                       generalizing n with
  | h p ih =>
    rcases p with _ | _ | _ | _ | q
    · omega
    · omega
    · omega
    · norm_num at hnlo hnhi
      interval_cases n <;> norm_num [fs]
    · change q + 3 ≤ n at hnlo
      change n ≤ (q + 4).choose 2 at hnhi
      change fs (q + 4) n + 2 * (q + 4) ≤ 4 * n + 1
      have htop : (q + 4).choose 2 = (q + 3).choose 2 + (q + 3) := by
        rw [show q + 4 = (q + 3) + 1 by omega, 𝒸                   , 𝓑                   ,
          𝓉           ]
      have hbot : q + 2 ≤ (q + 3).choose 2 := by
        have he : (q + 3).choose 2 = (q + 2).choose 2 + (q + 2) := by
          rw [show q + 3 = (q + 2) + 1 by omega, 𝒸                   , 𝓑                   ,
            𝓉           ]
        omega
      let k := max 1 (n - (q + 3).choose 2)
      have hklo : 1 ≤ k := le_max_left _ _
      have hkhi : k ≤ q + 3 := by dsimp [k]; omega
      have hkn : k < n := by dsimp [k]; omega
      have hrestLo : q + 2 ≤ n - k := by dsimp [k]; omega
      have hrestHi : n - k ≤ (q + 3).choose 2 := by dsimp [k]; omega
      have h₁ := fs_first_linear (q + 4) k (by omega) (by omega)
      have h₂ := ih (q + 3) (by omega) (n - k) (by omega) (by omega) hrestHi
      rw [fs, if_neg (by omega)]
      have hmem : 2 * fs (q + 4) k + fs (q + 3) (n - k) ∈
          𝓵         (fun i : 𝓢          1 n => 2 * fs (q + 4) i.val + fs (q + 3) (n - i.val)) :=
        ⟨⟨k, 𝓣.mpr              ⟨hklo, hkn⟩⟩, rfl⟩
      have hcost := 𝓃           hmem
      omega

/-! ### Section 2: Upper bound on `fs` in Regime 2 (slope 8) -/

private theorem fs_third_linear (p n : ℕ) (hp : 3 ≤ p)
    (hnlo : p.choose 2 ≤ n) (hnhi : n ≤ (p + 1).choose 3) :
    fs p n + 2 * p ^ 2 ≤ 8 * n + 1 := by
  induction p using 𝓈                       generalizing n with
  | h p ih =>
    rcases p with _ | _ | _ | _ | q
    · omega
    · omega
    · omega
    · norm_num [𝓶         ] at hnlo hnhi
      interval_cases n <;> norm_num [fs]
    · change (q + 4).choose 2 ≤ n at hnlo
      change n ≤ (q + 5).choose 3 at hnhi
      change fs (q + 4) n + 2 * (q + 4) ^ 2 ≤ 8 * n + 1
      have htop : (q + 5).choose 3 = (q + 4).choose 3 + (q + 4).choose 2 := by
        rw [show q + 5 = (q + 4) + 1 by omega, 𝒸                   , 𝓉           ]
      have htri : (q + 4).choose 2 = (q + 3).choose 2 + (q + 3) := by
        rw [show q + 4 = (q + 3) + 1 by omega, 𝒸                   , 𝓑                   ,
          𝓉           ]
      have htet_ge : (q + 3).choose 2 ≤ (q + 4).choose 3 := by
        have h1 : (q + 4).choose 3 = (q + 3).choose 3 + (q + 3).choose 2 := by
          rw [show q + 4 = (q + 3) + 1 by omega, 𝒸                   , 𝓉           ]
        omega
      have htri_ge : q + 3 < (q + 4).choose 2 := by
        have h3 : 3 ≤ (q + 3).choose 2 :=
          le_trans (by decide) (𝓒                    2 (show 3 ≤ q + 3 by omega))
        omega
      have htet_pos : 0 < (q + 4).choose 3 := by
        have h4 : 4 ≤ (q + 4).choose 3 :=
          le_trans (by decide) (𝓒                    3 (show 4 ≤ q + 4 by omega))
        omega
      let k := max (q + 3) (n - (q + 4).choose 3)
      have hklo : q + 3 ≤ k := le_max_left _ _
      have hkhi : k ≤ (q + 4).choose 2 := by dsimp [k]; omega
      have hkn : k < n := by dsimp [k]; omega
      have hrestLo : (q + 3).choose 2 ≤ n - k := by dsimp [k]; omega
      have hrestHi : n - k ≤ (q + 4).choose 3 := by dsimp [k]; omega
      have h₁ := fs_second_linear (q + 4) k (by omega) (by omega) hkhi
      have h₂ := ih (q + 3) (by omega) (n - k) (by omega) hrestLo hrestHi
      rw [fs, if_neg (by omega)]
      have hmem : 2 * fs (q + 4) k + fs (q + 3) (n - k) ∈
          𝓵         (fun i : 𝓢          1 n => 2 * fs (q + 4) i.val + fs (q + 3) (n - i.val)) :=
        ⟨⟨k, 𝓣.mpr              ⟨by omega, hkn⟩⟩, rfl⟩
      have hcost := 𝓃           hmem
      have hsq : 2 * (q + 4) ^ 2 = 2 * (q + 3) ^ 2 + 4 * (q + 4) - 2 := by ring_nf; omega
      omega

/-! ### Section 3: Exact step-monotone potential for ≤ 3-move evacuations -/

private structure ExecState (n p : ℕ) where
  pos : Fin n → Fin p
  cnt : Fin n → ℕ

private def ExecStep {n p : ℕ} (s s' : ExecState n p) (d : Fin n) (b : Fin p) : Prop :=
  b ≠ s.pos d ∧
  s'.pos = 𝒬               s.pos d b ∧
  s'.cnt = 𝒬               s.cnt d (s.cnt d + 1) ∧
  ∀ e : Fin n, e < d → s.pos e ≠ s.pos d ∧ s.pos e ≠ b

private structure ExecInv {n p : ℕ} (a : Fin p) (s : ExecState n p) : Prop where
  hfresh : ∀ i, s.cnt i = 0 → s.pos i = a
  hord : ∀ i j, i < j → 0 < s.cnt j → 0 < s.cnt i
  hret : ∀ i, 0 < s.cnt i → s.pos i = a → 2 ≤ s.cnt i
  hone : ∀ i j, s.cnt i = 1 → i < j → s.pos j ≠ s.pos i
  hle3 : ∀ i, s.cnt i ≤ 3

private theorem execInv_init {n p : ℕ} (a : Fin p) :
    ExecInv a (⟨fun _ : Fin n => a, fun _ => 0⟩ : ExecState n p) :=
  ⟨fun _ _ => rfl, fun _ _ _ h => (𝓧               _ h).elim,
   fun _ h => (𝓧               _ h).elim, fun _ _ h => by simp at h, fun _ => by simp⟩

private theorem execInv_step {n p : ℕ} {a : Fin p} {s s' : ExecState n p} {d : Fin n} {b : Fin p}
    (hinv : ExecInv a s) (hstep : ExecStep s s' d b) (hle3' : ∀ i, s'.cnt i ≤ 3) :
    ExecInv a s' := by
  classical
  obtain ⟨hbne, hpos', hcnt', hclear⟩ := hstep
  refine ⟨?_, ?_, ?_, ?_, hle3'⟩
  · intro i hi
    rw [hcnt'] at hi
    by_cases hid : i = d
    · rcases hid with rfl; simp at hi
    · rw [𝒦                     hid] at hi
      rw [hpos', 𝒦                     hid]
      exact hinv.hfresh i hi
  · intro i j hij hj
    rw [hcnt'] at hj ⊢
    by_cases hid : i = d
    · rcases hid with rfl; simp
    · rw [𝒦                     hid]
      by_cases hjd : j = d
      · rcases hjd with rfl
        by_cases hcz : s.cnt j = 0
        · have hda := hinv.hfresh j hcz
          have hia : s.pos i ≠ a := hda ▸ (hclear i hij).1
          by_contra hci
          exact hia (hinv.hfresh i (by omega))
        · exact hinv.hord i j hij (by omega)
      · rw [𝒦                     hjd] at hj
        exact hinv.hord i j hij hj
  · intro i hi hia
    rw [hcnt'] at hi ⊢
    rw [hpos'] at hia
    by_cases hid : i = d
    · rcases hid with rfl
      simp only [𝒩                   ] at hi hia ⊢
      have hne : s.pos i ≠ a := by simpa [hia] using hbne.symm
      have hpos_cnt : 0 < s.cnt i := by
        by_contra hc
        exact hne (hinv.hfresh i (by omega))
      omega
    · rw [𝒦                     hid] at hi hia ⊢
      exact hinv.hret i hi hia
  · intro i j hi1 hij
    rw [hcnt'] at hi1
    rw [hpos']
    by_cases hid : i = d
    · rcases hid with rfl
      simp only [𝒩                   ] at hi1 ⊢
      have hcz : s.cnt i = 0 := by omega
      have hjd : j ≠ i := ne_of_gt hij
      rw [𝒦                     hjd]
      have hcj : s.cnt j = 0 := by
        by_contra hnz
        have := hinv.hord i j hij (by omega)
        omega
      rw [hinv.hfresh j hcj]
      have hda := hinv.hfresh i hcz
      simpa [hda] using hbne.symm
    · rw [𝒦                     hid] at hi1 ⊢
      by_cases hjd : j = d
      · rcases hjd with rfl
        rw [𝒩                   ]
        exact ((hclear i hij).2).symm
      · rw [𝒦                     hjd]
        exact hinv.hone i j hi1 hij

section Potential

variable {n p : ℕ}

private def workPegs (a : Fin p) : Finset (Fin p) := 𝒱.erase           a

private noncomputable def stack (s : ExecState n p) (u : Fin p) : Finset (Fin n) := by
  classical exact 𝒱.filter           fun i => s.pos i = u

private noncomputable def started (s : ExecState n p) : Finset (Fin n) := by
  classical exact 𝒱.filter           fun i => 0 < s.cnt i

private noncomputable def ret0 (a : Fin p) (s : ExecState n p) : Finset (Fin n) := by
  classical exact 𝒱.filter           fun i => 0 < s.cnt i ∧ s.pos i = a

private noncomputable def deadDisks (s : ExecState n p) (u : Fin p) : Finset (Fin n) := by
  classical exact (stack s u).filter fun i => 3 ≤ s.cnt i

private def mustDead (s : ExecState n p) (u : Fin p) : Prop :=
  (deadDisks s u).Nonempty

private noncomputable def top (s : ExecState n p) (u : Fin p) : WithTop (Fin n) :=
  (stack s u).min

private noncomputable def barrier (s : ExecState n p) (u : Fin p) : WithTop (Fin n) := by
  classical
  exact if h : (deadDisks s u).Nonempty then
      ((deadDisks s u).min' h : Fin n)
    else if h' : (stack s u).Nonempty then
      ((stack s u).max' h' : Fin n)
    else ⊤

private def Admissible (a : Fin p) (s : ExecState n p) (D : Finset (Fin p)) : Prop :=
  D ⊆ workPegs a ∧
  (∀ u ∈ workPegs a, mustDead s u → u ∈ D) ∧
  (∀ u ∈ D, (stack s u).Nonempty)

private def active (s : ExecState n p) (D : Finset (Fin p)) (u v : Fin p) : Prop :=
  ¬(u ∈ D ∧ v ∈ D) ∧
  (u ∈ D → top s v < barrier s u) ∧
  (v ∈ D → top s u < barrier s v)

private theorem active_symm {s : ExecState n p} {D : Finset (Fin p)} {u v : Fin p} :
    active s D u v ↔ active s D v u := by
  unfold active; tauto

private noncomputable def activeInd (s : ExecState n p) (D : Finset (Fin p)) (u v : Fin p) : ℤ := by
  classical exact if active s D u v then 1 else 0

private theorem activeInd_symm (s : ExecState n p) (D : Finset (Fin p)) (u v : Fin p) :
    activeInd s D u v = activeInd s D v u := by
  classical simp [activeInd, active_symm]

private noncomputable def emptyCount (a : Fin p) (s : ExecState n p) : ℤ := by
  classical exact (((workPegs a).filter fun u => stack s u = ∅).card : ℤ)

private noncomputable def act2 (a : Fin p) (s : ExecState n p) (D : Finset (Fin p)) : ℤ := by
  classical exact ∑ u ∈ workPegs a, ∑ v ∈ (workPegs a).erase u, activeInd s D u v

private noncomputable def exc (a : Fin p) (s : ExecState n p) (D : Finset (Fin p)) : ℤ := by
  classical exact ∑ u ∈ workPegs a \ D, (((stack s u).card - 1 : ℕ) : ℤ)

private noncomputable def pen (a : Fin p) (s : ExecState n p) (D : Finset (Fin p)) : ℤ := by
  classical
  exact (((ret0 a s).filter fun (i : Fin n) => ¬∃ w ∈ D, (i : WithTop (Fin n)) < barrier s w).card : ℤ)

private noncomputable def score2 (a : Fin p) (s : ExecState n p) (D : Finset (Fin p)) : ℤ :=
  2 * emptyCount a s + act2 a s D - 2 * exc a s D - 2 * pen a s D

private noncomputable def admSets (a : Fin p) (s : ExecState n p) : Finset (Finset (Fin p)) := by
  classical exact (workPegs a).powerset.filter fun D => Admissible a s D

private theorem admSets_nonempty (a : Fin p) (s : ExecState n p) :
    (admSets a s).Nonempty := by
  classical
  refine ⟨(workPegs a).filter fun u => (stack s u).Nonempty, ?_⟩
  simp only [admSets, 𝒥                , 𝓏                  ]
  refine ⟨𝓍                    _ _, 𝓍                    _ _, ?_, ?_⟩
  · intro u hu hmd
    rw [𝒥                ]
    obtain ⟨i, hi⟩ := hmd
    exact ⟨hu, i, (𝒥.mp                 hi).1⟩
  · intro u hu
    exact (𝒥.mp                 hu).2

private noncomputable def phi2 (a : Fin p) (s : ExecState n p) : ℤ := by
  classical
  exact if ∃ i ∈ ret0 a s, 3 ≤ s.cnt i then 0
    else max 0 ((admSets a s).sup' (admSets_nonempty a s) (score2 a s))

private theorem phi2_nonneg (a : Fin p) (s : ExecState n p) : 0 ≤ phi2 a s := by
  classical
  unfold phi2
  split_ifs
  · exact le_rfl
  · exact le_max_left _ _

private theorem score2_le_phi2 {a : Fin p} {s : ExecState n p} {D : Finset (Fin p)}
    (hret : ¬∃ i ∈ ret0 a s, 3 ≤ s.cnt i) (hD : Admissible a s D) :
    score2 a s D ≤ phi2 a s := by
  classical
  unfold phi2
  rw [if_neg hret]
  refine le_trans ?_ (le_max_right 0 _)
  have hmem : D ∈ admSets a s := by
    simp only [admSets, 𝒥                , 𝓏                  ]
    exact ⟨hD.1, hD⟩
  exact 𝔅              (f := score2 a s) hmem

private theorem top_eq_top_iff {s : ExecState n p} {u : Fin p} :
    top s u = ⊤ ↔ stack s u = ∅ := 𝔂                

private theorem top_of_nonempty {s : ExecState n p} {u : Fin p} (h : (stack s u).Nonempty) :
    top s u = ((stack s u).min' h : Fin n) :=
  le_antisymm (𝒹             (𝓇               _ h))
    (𝔇             fun b hb => WithTop.coe_le_coe.mpr (𝓋              _ b hb))

private theorem barrier_mem_stack {s : ExecState n p} {u : Fin p} (h : (stack s u).Nonempty) :
    ∃ i ∈ stack s u, barrier s u = (i : WithTop (Fin n)) := by
  classical
  unfold barrier
  split_ifs with hd
  · exact ⟨(deadDisks s u).min' hd, (𝒥.mp                 (𝓇               _ hd)).1, rfl⟩
  · exact ⟨(stack s u).max' h, 𝔄               _ h, rfl⟩

private theorem top_le_barrier {s : ExecState n p} {u : Fin p} :
    top s u ≤ barrier s u := by
  classical
  by_cases h : (stack s u).Nonempty
  · obtain ⟨i, hi, hbi⟩ := barrier_mem_stack h
    rw [hbi]
    exact 𝒹             hi
  · rw [𝒴                               ] at h
    have hd : ¬(deadDisks s u).Nonempty := by simp [deadDisks, h]
    have hne : ¬(stack s u).Nonempty := by simp [h]
    simp [top, barrier, h, hd]

private theorem barrier_eq_top_of_empty {s : ExecState n p} {u : Fin p} (h : stack s u = ∅) :
    barrier s u = ⊤ := by
  classical
  have hd : ¬(deadDisks s u).Nonempty := by simp [deadDisks, h]
  have hne : ¬(stack s u).Nonempty := by simp [h]
  simp [barrier, hd, hne]

private theorem barrier_lt_top {s : ExecState n p} {u : Fin p} (h : (stack s u).Nonempty) :
    barrier s u < ⊤ := by
  obtain ⟨i, _, hbi⟩ := barrier_mem_stack h
  rw [hbi]
  exact WithTop.coe_lt_top i

private theorem not_top_lt_barrier_of_empty {s : ExecState n p} {u v : Fin p}
    (hv : stack s v = ∅) : ¬ top s v < barrier s u := by
  rw [top_eq_top_iff.mpr hv]
  exact not_lt_of_ge le_top

private theorem mem_stack_iff {s : ExecState n p} {u : Fin p} {i : Fin n} :
    i ∈ stack s u ↔ s.pos i = u := by
  classical simp [stack]

private theorem mem_deadDisks_iff {s : ExecState n p} {u : Fin p} {i : Fin n} :
    i ∈ deadDisks s u ↔ s.pos i = u ∧ 3 ≤ s.cnt i := by
  classical simp [deadDisks, stack]

private theorem mem_ret0_iff {a : Fin p} {s : ExecState n p} {i : Fin n} :
    i ∈ ret0 a s ↔ 0 < s.cnt i ∧ s.pos i = a := by
  classical simp [ret0]

private theorem mem_started_iff {s : ExecState n p} {i : Fin n} :
    i ∈ started s ↔ 0 < s.cnt i := by
  classical simp [started]

private theorem mem_workPegs_iff {a u : Fin p} :
    u ∈ workPegs a ↔ u ≠ a := by
  simp [workPegs]

/-! #### Helper lemmas for splitting `act2` around 1 or 2 distinguished pegs -/

private theorem act2_diff_one {a u : Fin p} (hu : u ∈ workPegs a)
    {s s' : ExecState n p} {D D' : Finset (Fin p)}
    (hother : ∀ x ∈ (workPegs a).erase u, ∀ y ∈ (workPegs a).erase u,
      x ≠ y → activeInd s' D' x y = activeInd s D x y)
    (hu_le : ∀ w ∈ (workPegs a).erase u, activeInd s' D' u w ≤ activeInd s D u w) :
    act2 a s' D' ≤ act2 a s D := by
  classical
  have decomp (st : ExecState n p) (X : Finset (Fin p)) :
      act2 a st X =
        2 * (∑ w ∈ (workPegs a).erase u, activeInd st X u w) +
        ∑ x ∈ (workPegs a).erase u, ∑ y ∈ ((workPegs a).erase u).erase x, activeInd st X x y := by
    unfold act2
    rw [← 𝒪                    _ _ hu]
    have hinner : ∀ x ∈ (workPegs a).erase u,
        (∑ y ∈ (workPegs a).erase x, activeInd st X x y) =
          activeInd st X u x + ∑ y ∈ ((workPegs a).erase u).erase x, activeInd st X x y := by
      intro x hx
      have hux : u ∈ (workPegs a).erase x := 𝒞.mpr                ⟨(𝒜                      hx).symm, hu⟩
      rw [← 𝒪                    _ _ hux, activeInd_symm st X x u, 𝓅                      ]
    rw [𝒯                rfl hinner, 𝒷                     ]
    ring
  rw [decomp s' D', decomp s D]
  have h1 : ∑ w ∈ (workPegs a).erase u, activeInd s' D' u w ≤
      ∑ w ∈ (workPegs a).erase u, activeInd s D u w := 𝒿                 hu_le
  have h2 : ∑ x ∈ (workPegs a).erase u, ∑ y ∈ ((workPegs a).erase u).erase x, activeInd s' D' x y =
      ∑ x ∈ (workPegs a).erase u, ∑ y ∈ ((workPegs a).erase u).erase x, activeInd s D x y := by
    refine 𝒯                rfl fun x hx => 𝒯                rfl fun y hy => ?_
    exact hother x hx y (𝒢                       hy) (𝒜                      hy).symm
  linarith

private theorem act2_decomp_two {a u v : Fin p} (hu : u ∈ workPegs a) (hv : v ∈ workPegs a)
    (huv : u ≠ v) (st : ExecState n p) (X : Finset (Fin p)) :
    act2 a st X =
      2 * activeInd st X u v +
      2 * (∑ w ∈ ((workPegs a).erase u).erase v, (activeInd st X u w + activeInd st X v w)) +
      ∑ x ∈ ((workPegs a).erase u).erase v,
        ∑ y ∈ (((workPegs a).erase u).erase v).erase x, activeInd st X x y := by
  classical
  let R := ((workPegs a).erase u).erase v
  have hv_er : v ∈ (workPegs a).erase u := 𝒞.mpr                ⟨huv.symm, hv⟩
  have hu_er : u ∈ (workPegs a).erase v := 𝒞.mpr                ⟨huv, hu⟩
  unfold act2
  rw [← 𝒪                    _ _ hu]
  have hrowU : ∑ y ∈ (workPegs a).erase u, activeInd st X u y =
      activeInd st X u v + ∑ w ∈ R, activeInd st X u w := by
    rw [← 𝒪                    _ _ hv_er]
  have hrowV : ∑ y ∈ (workPegs a).erase v, activeInd st X v y =
      activeInd st X u v + ∑ w ∈ R, activeInd st X v w := by
    rw [← 𝒪                    _ _ hu_er, activeInd_symm st X v u, 𝓅                      ]
  have hrowR : ∀ x ∈ R, (∑ y ∈ (workPegs a).erase x, activeInd st X x y) =
      (activeInd st X u x + activeInd st X v x) + ∑ y ∈ R.erase x, activeInd st X x y := by
    intro x hx
    have hxv : x ≠ v := 𝒜                      hx
    have hxu : x ≠ u := 𝒜                      (𝒢                       hx)
    have hux : u ∈ (workPegs a).erase x := 𝒞.mpr                ⟨hxu.symm, hu⟩
    have hvx : v ∈ ((workPegs a).erase x).erase u :=
      𝒞.mpr                ⟨huv.symm, 𝒞.mpr                ⟨hxv.symm, hv⟩⟩
    rw [← 𝒪                    _ _ hux, ← 𝒪                    _ _ hvx,
      activeInd_symm st X x u, activeInd_symm st X x v]
    have hset : (((workPegs a).erase x).erase u).erase v = R.erase x := by
      ext z; simp [R]; tauto
    rw [hset]
    ring
  rw [hrowU]
  have htail : ∑ x ∈ (workPegs a).erase u, ∑ y ∈ (workPegs a).erase x, activeInd st X x y =
      (activeInd st X u v + ∑ w ∈ R, activeInd st X v w) +
      ∑ x ∈ R, ((activeInd st X u x + activeInd st X v x) + ∑ y ∈ R.erase x, activeInd st X x y) := by
    rw [← 𝒪                    _ _ hv_er, hrowV]
    congr 1
    exact 𝒯                rfl hrowR
  rw [htail, 𝒷                     , 𝒷                     ]
  ring

private theorem act2_diff_two {a u v : Fin p} (hu : u ∈ workPegs a) (hv : v ∈ workPegs a)
    (huv : u ≠ v) {s s' : ExecState n p} {D D' : Finset (Fin p)}
    (hother : ∀ x ∈ ((workPegs a).erase u).erase v, ∀ y ∈ ((workPegs a).erase u).erase v,
      x ≠ y → activeInd s' D' x y = activeInd s D x y)
    (hpair : ∀ w ∈ ((workPegs a).erase u).erase v,
      activeInd s' D' u w + activeInd s' D' v w ≤ activeInd s D u w + activeInd s D v w) :
    act2 a s' D' - act2 a s D ≤ 2 * (activeInd s' D' u v - activeInd s D u v) := by
  classical
  rw [act2_decomp_two hu hv huv s' D', act2_decomp_two hu hv huv s D]
  have h1 : ∑ w ∈ ((workPegs a).erase u).erase v, (activeInd s' D' u w + activeInd s' D' v w) ≤
      ∑ w ∈ ((workPegs a).erase u).erase v, (activeInd s D u w + activeInd s D v w) :=
    𝒿                 hpair
  have h2 : ∑ x ∈ ((workPegs a).erase u).erase v,
        ∑ y ∈ (((workPegs a).erase u).erase v).erase x, activeInd s' D' x y =
      ∑ x ∈ ((workPegs a).erase u).erase v,
        ∑ y ∈ (((workPegs a).erase u).erase v).erase x, activeInd s D x y := by
    refine 𝒯                rfl fun x hx => 𝒯                rfl fun y hy => ?_
    exact hother x hx y (𝒢                       hy) (𝒜                      hy).symm
  linarith

private theorem activeInd_le_of_imp {s s' : ExecState n p} {D D' : Finset (Fin p)} {x y : Fin p}
    (h : active s' D' x y → active s D x y) :
    activeInd s' D' x y ≤ activeInd s D x y := by
  classical
  unfold activeInd
  split_ifs with h1 h2
  · exact le_rfl
  · exact (h2 (h h1)).elim
  · exact by norm_num
  · exact le_rfl

private theorem activeInd_eq_of_iff {s s' : ExecState n p} {D D' : Finset (Fin p)}
    {x y x' y' : Fin p} (h : active s' D' x' y' ↔ active s D x y) :
    activeInd s' D' x' y' = activeInd s D x y := by
  classical simp [activeInd, h]

private theorem activeInd_le_one (s : ExecState n p) (D : Finset (Fin p)) (x y : Fin p) :
    activeInd s D x y ≤ 1 := by
  classical unfold activeInd; split_ifs <;> norm_num

private theorem activeInd_nonneg (s : ExecState n p) (D : Finset (Fin p)) (x y : Fin p) :
    0 ≤ activeInd s D x y := by
  classical unfold activeInd; split_ifs <;> norm_num

/-! #### Helper lemmas for how `stack`, `deadDisks`, `top`, `barrier` change under a single move -/

private theorem stack_unchanged {s s' : ExecState n p} {d : Fin n} {b w : Fin p}
    (hstep : ExecStep s s' d b) (hw1 : w ≠ s.pos d) (hw2 : w ≠ b) :
    stack s' w = stack s w := by
  classical
  obtain ⟨_, hpos', _, _⟩ := hstep
  ext i
  simp only [mem_stack_iff, hpos']
  by_cases hid : i = d
  · subst hid; simp [hw1.symm, hw2.symm]
  · simp [𝒦                     hid]

private theorem deadDisks_unchanged {s s' : ExecState n p} {d : Fin n} {b w : Fin p}
    (hstep : ExecStep s s' d b) (hw1 : w ≠ s.pos d) (hw2 : w ≠ b) :
    deadDisks s' w = deadDisks s w := by
  classical
  obtain ⟨_, hpos', hcnt', _⟩ := hstep
  ext i
  simp only [mem_deadDisks_iff, hpos', hcnt']
  by_cases hid : i = d
  · subst hid; simp [hw1.symm, hw2.symm]
  · simp [𝒦                     hid]

private theorem top_unchanged {s s' : ExecState n p} {d : Fin n} {b w : Fin p}
    (hstep : ExecStep s s' d b) (hw1 : w ≠ s.pos d) (hw2 : w ≠ b) :
    top s' w = top s w := by
  simp [top, stack_unchanged hstep hw1 hw2]

private theorem barrier_unchanged {s s' : ExecState n p} {d : Fin n} {b w : Fin p}
    (hstep : ExecStep s s' d b) (hw1 : w ≠ s.pos d) (hw2 : w ≠ b) :
    barrier s' w = barrier s w := by
  simp [barrier, deadDisks_unchanged hstep hw1 hw2, stack_unchanged hstep hw1 hw2]

private theorem stack_src {s s' : ExecState n p} {d : Fin n} {b : Fin p}
    (hstep : ExecStep s s' d b) :
    stack s' (s.pos d) = (stack s (s.pos d)).erase d := by
  classical
  obtain ⟨hbne, hpos', _, _⟩ := hstep
  ext i
  simp only [mem_stack_iff, 𝒞               , hpos']
  by_cases hid : i = d
  · subst hid; simp [hbne]
  · simp [hid]
private theorem stack_dst {s s' : ExecState n p} {d : Fin n} {b : Fin p}
    (hstep : ExecStep s s' d b) :
    stack s' b = insert d (stack s b) := by
  classical
  obtain ⟨hbne, hpos', _, _⟩ := hstep
  ext i
  simp only [mem_stack_iff, 𝒳                , hpos']
  by_cases hid : i = d
  · subst hid; simp
  · simp [hid]

private theorem d_mem_stack_src {s : ExecState n p} (d : Fin n) :
    d ∈ stack s (s.pos d) := by
  simp [mem_stack_iff]

private theorem d_not_mem_stack_dst {s s' : ExecState n p} {d : Fin n} {b : Fin p}
    (hstep : ExecStep s s' d b) :
    d ∉ stack s b := by
  simp [mem_stack_iff, hstep.1.symm]

private theorem d_eq_top_src {s s' : ExecState n p} {d : Fin n} {b : Fin p}
    (hstep : ExecStep s s' d b) :
    top s (s.pos d) = (d : WithTop (Fin n)) := by
  classical
  have hne : (stack s (s.pos d)).Nonempty := ⟨d, d_mem_stack_src d⟩
  rw [top_of_nonempty hne]
  congr 1
  apply le_antisymm
  · exact 𝓋              _ d (d_mem_stack_src d)
  · refine 𝓥              _ _ _ fun e he => ?_
    by_contra hlt
    push Not at hlt
    exact (hstep.2.2.2 e hlt).1 (mem_stack_iff.mp he)

private theorem d_lt_top_dst {s s' : ExecState n p} {d : Fin n} {b : Fin p}
    (hstep : ExecStep s s' d b) :
    (d : WithTop (Fin n)) < top s b := by
  classical
  by_cases hne : (stack s b).Nonempty
  · rw [top_of_nonempty hne]
    rw [WithTop.coe_lt_coe]
    have hmem := 𝓇               (stack s b) hne
    have hpos := mem_stack_iff.mp hmem
    by_contra hle
    push Not at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact (hstep.2.2.2 _ hlt).2 hpos
    · exact hstep.1 (heq ▸ hpos.symm)
  · rw [𝒴                               ] at hne
    rw [top_eq_top_iff.mpr hne]
    exact WithTop.coe_lt_top d

private theorem d_eq_top_dst' {s s' : ExecState n p} {d : Fin n} {b : Fin p}
    (hstep : ExecStep s s' d b) :
    top s' b = (d : WithTop (Fin n)) := by
  classical
  have hne : (stack s' b).Nonempty := ⟨d, by rw [stack_dst hstep]; simp⟩
  rw [top_of_nonempty hne]
  congr 1
  apply le_antisymm
  · exact 𝓋              _ d (by rw [stack_dst hstep]; simp)
  · refine 𝓥              _ _ _ fun e he => ?_
    rw [stack_dst hstep, 𝒳                ] at he
    rcases he with rfl | he
    · exact le_rfl
    · have hlt := d_lt_top_dst hstep
      have hle : top s b ≤ (e : WithTop (Fin n)) := 𝒹             he
      exact le_of_lt (WithTop.coe_lt_coe.mp (lt_of_lt_of_le hlt hle))

private theorem d_lt_top_src' {s s' : ExecState n p} {d : Fin n} {b : Fin p}
    (hstep : ExecStep s s' d b) :
    (d : WithTop (Fin n)) < top s' (s.pos d) := by
  classical
  by_cases hne : (stack s' (s.pos d)).Nonempty
  · rw [top_of_nonempty hne, WithTop.coe_lt_coe]
    have hmem : (stack s' (s.pos d)).min' hne ∈ (stack s (s.pos d)).erase d :=
      stack_src hstep ▸ 𝓇               (stack s' (s.pos d)) hne
    rw [𝒞               ] at hmem
    have hge : d ≤ (stack s' (s.pos d)).min' hne := by
      have h1 : top s (s.pos d) ≤ ((stack s' (s.pos d)).min' hne : WithTop (Fin n)) :=
        𝒹             hmem.2
      rw [d_eq_top_src hstep, WithTop.coe_le_coe] at h1
      exact h1
    exact lt_of_le_of_ne hge (Ne.symm hmem.1)
  · rw [𝒴                               ] at hne
    rw [top_eq_top_iff.mpr hne]
    exact WithTop.coe_lt_top d

private theorem deadDisks_src_eq {s s' : ExecState n p} {d : Fin n} {b : Fin p}
    (hstep : ExecStep s s' d b) (hcnt : s.cnt d < 3) :
    deadDisks s' (s.pos d) = deadDisks s (s.pos d) := by
  classical
  obtain ⟨hbne, hpos', hcnt', _⟩ := hstep
  ext i
  simp only [mem_deadDisks_iff, hpos', hcnt']
  by_cases hid : i = d
  · subst hid; simp [hbne, Nat.not_le.mpr hcnt]
  · simp [𝒦                     hid]

private theorem barrier_src_eq_of_nonempty {s s' : ExecState n p} {d : Fin n} {b : Fin p}
    (hstep : ExecStep s s' d b) (hcnt : s.cnt d < 3)
    (hne' : (stack s' (s.pos d)).Nonempty) :
    barrier s' (s.pos d) = barrier s (s.pos d) := by
  classical
  have hdd := deadDisks_src_eq hstep hcnt
  have hne : (stack s (s.pos d)).Nonempty := ⟨d, d_mem_stack_src d⟩
  unfold barrier
  rw [hdd]
  by_cases hd : (deadDisks s (s.pos d)).Nonempty
  · rw [dif_pos hd, dif_pos hd]
  · rw [dif_neg hd, dif_neg hd, dif_pos hne', dif_pos hne]
    congr 1
    apply le_antisymm
    · refine 𝓌              _ _ _ fun e he => 𝒾              _ e ?_
      rw [stack_src hstep] at he
      exact 𝒢                       he
    · refine 𝓌              _ _ _ fun e he => ?_
      by_cases hed : e = d
      · rcases hed with rfl
        obtain ⟨x, hx⟩ := hne'
        have hdx : e < x := by
          have hlt := d_lt_top_src' hstep
          have hle : top s' (s.pos e) ≤ (x : WithTop (Fin n)) := 𝒹             hx
          exact WithTop.coe_lt_coe.mp (lt_of_lt_of_le hlt hle)
        exact le_trans (le_of_lt hdx) (𝒾              _ x hx)
      · exact 𝒾              _ e (by rw [stack_src hstep]; exact 𝒞.mpr                ⟨hed, he⟩)

private theorem barrier_dst'_eq_d_of_cnt3 {s s' : ExecState n p} {d : Fin n} {b : Fin p}
    (hstep : ExecStep s s' d b) (hcnt3 : 3 ≤ s'.cnt d) :
    barrier s' b = (d : WithTop (Fin n)) := by
  classical
  have hd_mem : d ∈ deadDisks s' b := by
    rw [mem_deadDisks_iff, hstep.2.1, 𝒩                   ]
    exact ⟨rfl, hcnt3⟩
  have hne : (deadDisks s' b).Nonempty := ⟨d, hd_mem⟩
  unfold barrier
  rw [dif_pos hne]
  congr 1
  apply le_antisymm
  · exact 𝓋              _ d hd_mem
  · refine 𝓥              _ _ _ fun e he => ?_
    have he_stack : e ∈ stack s' b := (𝒥.mp                 he).1
    have hle : top s' b ≤ (e : WithTop (Fin n)) := 𝒹             he_stack
    rw [d_eq_top_dst' hstep, WithTop.coe_le_coe] at hle
    exact hle

private theorem barrier_dst'_eq_of_cnt_lt3 {s s' : ExecState n p} {d : Fin n} {b : Fin p}
    (hstep : ExecStep s s' d b) (hcnt : s'.cnt d < 3) (hne : (stack s b).Nonempty) :
    barrier s' b = barrier s b := by
  classical
  have hdd : deadDisks s' b = deadDisks s b := by
    obtain ⟨hbne, hpos', hcnt', _⟩ := hstep
    ext i
    simp only [mem_deadDisks_iff, hpos', hcnt']
    by_cases hid : i = d
    · rcases hid with rfl
      have hcnt1 : s.cnt i + 1 < 3 := by rw [hcnt', 𝒩                   ] at hcnt; exact hcnt
      simp [show ¬(3 ≤ s.cnt i) by omega, show ¬(3 ≤ s.cnt i + 1) by omega]
    · simp [𝒦                     hid]
  have hne' : (stack s' b).Nonempty := ⟨d, by rw [stack_dst hstep]; simp⟩
  unfold barrier
  rw [hdd]
  by_cases hd : (deadDisks s b).Nonempty
  · rw [dif_pos hd, dif_pos hd]
  · rw [dif_neg hd, dif_neg hd, dif_pos hne', dif_pos hne]
    congr 1
    apply le_antisymm
    · refine 𝓌              _ _ _ fun e he => ?_
      rw [stack_dst hstep, 𝒳                ] at he
      rcases he with rfl | he
      · obtain ⟨x, hx⟩ := hne
        have hdx : e < x := by
          have hlt := d_lt_top_dst hstep
          have hle : top s b ≤ (x : WithTop (Fin n)) := 𝒹             hx
          exact WithTop.coe_lt_coe.mp (lt_of_lt_of_le hlt hle)
        exact le_trans (le_of_lt hdx) (𝒾              _ x hx)
      · exact 𝒾              _ e he
    · refine 𝓌              _ _ _ fun e he => 𝒾              _ e ?_
      rw [stack_dst hstep]; exact 𝒻                        he

private theorem barrier_dst'_le {s s' : ExecState n p} {d : Fin n} {b : Fin p}
    (hstep : ExecStep s s' d b) (hne : (stack s b).Nonempty) :
    barrier s' b ≤ barrier s b := by
  by_cases h3 : 3 ≤ s'.cnt d
  · rw [barrier_dst'_eq_d_of_cnt3 hstep h3]
    exact le_of_lt (lt_of_lt_of_le (d_lt_top_dst hstep) top_le_barrier)
  · rw [barrier_dst'_eq_of_cnt_lt3 hstep (by omega) hne]

/-! #### Helper lemmas for `emptyCount`, `exc`, `pen`, and `phi2` reduction -/

private theorem phi2_le_of_forall_score2 {a : Fin p} {s s' : ExecState n p} {k : ℤ}
    (hk0 : k ≤ phi2 a s)
    (hret : (¬∃ i ∈ ret0 a s', 3 ≤ s'.cnt i) → ¬∃ i ∈ ret0 a s, 3 ≤ s.cnt i)
    (hmain : (¬∃ i ∈ ret0 a s', 3 ≤ s'.cnt i) →
      ∀ D', Admissible a s' D' → ∃ D, Admissible a s D ∧ score2 a s' D' + k ≤ score2 a s D) :
    phi2 a s' + k ≤ phi2 a s := by
  classical
  by_cases hdead' : ∃ i ∈ ret0 a s', 3 ≤ s'.cnt i
  · have h0 : phi2 a s' = 0 := by unfold phi2; rw [if_pos hdead']
    rw [h0]; linarith
  · have hdead : ¬∃ i ∈ ret0 a s, 3 ≤ s.cnt i := hret hdead'
    have hphi' : phi2 a s' = max 0 ((admSets a s').sup' (admSets_nonempty a s') (score2 a s')) := by
      unfold phi2; rw [if_neg hdead']
    rw [hphi']
    suffices h : max 0 ((admSets a s').sup' (admSets_nonempty a s') (score2 a s')) ≤ phi2 a s - k by
      linarith
    apply max_le
    · linarith
    · rw [𝓻                 ]
      intro D' hD'mem
      have hD' : Admissible a s' D' := (𝒥.mp                 hD'mem).2
      obtain ⟨D, hD, hsc⟩ := hmain hdead' D' hD'
      have hle := score2_le_phi2 hdead hD
      linarith

private theorem ret0_dead_preserved {a : Fin p} {s s' : ExecState n p} {d : Fin n} {b : Fin p}
    (hinv' : ExecInv a s') (hstep : ExecStep s s' d b)
    (hno' : ¬∃ i ∈ ret0 a s', 3 ≤ s'.cnt i) :
    ¬∃ i ∈ ret0 a s, 3 ≤ s.cnt i := by
  rintro ⟨i, hi, hi3⟩
  have hcnt_lt3 : s.cnt d < 3 := by
    have h1 := hinv'.hle3 d
    rw [hstep.2.2.1, 𝒩                   ] at h1
    omega
  have hid : i ≠ d := fun h => by subst h; omega
  apply hno'
  refine ⟨i, ?_, ?_⟩
  · rw [mem_ret0_iff] at hi ⊢
    rw [hstep.2.2.1, hstep.2.1, 𝒦                     hid, 𝒦                     hid]
    exact hi
  · rw [hstep.2.2.1, 𝒦                     hid]
    exact hi3

private theorem emptyCount_congr_one {a u : Fin p} (hu : u ∈ workPegs a)
    {s s' : ExecState n p}
    (hother : ∀ w ∈ (workPegs a).erase u, stack s' w = stack s w) :
    emptyCount a s' - emptyCount a s =
      (if stack s' u = ∅ then (1 : ℤ) else 0) - (if stack s u = ∅ then 1 else 0) := by
  classical
  have split (st : ExecState n p) :
      emptyCount a st = (if stack st u = ∅ then (1 : ℤ) else 0) +
        (((workPegs a).erase u).filter fun w => stack st w = ∅).card := by
    unfold emptyCount
    have hcard : ((workPegs a).filter fun w => stack st w = ∅).card =
        (if stack st u = ∅ then 1 else 0) +
        (((workPegs a).erase u).filter fun w => stack st w = ∅).card := by
      by_cases hemp : stack st u = ∅
      · have hmem : u ∈ (workPegs a).filter fun w => stack st w = ∅ :=
          𝒥.mpr                 ⟨hu, hemp⟩
        rw [if_pos hemp, ← 𝓨                         hmem, add_comm]
        congr 2
        ext w; simp [𝒞               , 𝒥                ]; tauto
      · rw [if_neg hemp, zero_add]
        congr 1
        ext w; simp only [𝒥                , 𝒞               ]
        constructor
        · rintro ⟨hw, hwemp⟩
          refine ⟨⟨?_, hw⟩, hwemp⟩
          intro hwu; subst hwu; exact hemp hwemp
        · rintro ⟨⟨_, hw⟩, hwemp⟩; exact ⟨hw, hwemp⟩
    exact_mod_cast hcard
  rw [split s', split s]
  have heq : (((workPegs a).erase u).filter fun w => stack s' w = ∅) =
      (((workPegs a).erase u).filter fun w => stack s w = ∅) := by
    ext w; simp only [𝒥                ]
    constructor <;> rintro ⟨hw, h⟩ <;> exact ⟨hw, by simpa [hother w hw] using h⟩
  rw [heq]; ring

private theorem emptyCount_congr_two {a u v : Fin p} (hu : u ∈ workPegs a) (hv : v ∈ workPegs a)
    (huv : u ≠ v) {s s' : ExecState n p}
    (hother : ∀ w ∈ ((workPegs a).erase u).erase v, stack s' w = stack s w) :
    emptyCount a s' - emptyCount a s =
      ((if stack s' u = ∅ then (1 : ℤ) else 0) + (if stack s' v = ∅ then 1 else 0)) -
      ((if stack s u = ∅ then 1 else 0) + (if stack s v = ∅ then 1 else 0)) := by
  classical
  let R := ((workPegs a).erase u).erase v
  have split (st : ExecState n p) :
      emptyCount a st =
        (if stack st u = ∅ then (1 : ℤ) else 0) +
        (if stack st v = ∅ then 1 else 0) +
        (R.filter fun w => stack st w = ∅).card := by
    unfold emptyCount
    have hsum : (((workPegs a).filter fun w => stack st w = ∅).card : ℤ) =
        ∑ w ∈ workPegs a, if stack st w = ∅ then (1 : ℤ) else 0 := by
      simp [𝓀               ]
    rw [hsum, ← 𝒪                    _ _ hu]
    have hv_er : v ∈ (workPegs a).erase u := 𝒞.mpr                ⟨huv.symm, hv⟩
    rw [← 𝒪                    _ _ hv_er]
    have hR : ∑ w ∈ R, (if stack st w = ∅ then (1 : ℤ) else 0) =
        ((R.filter fun w => stack st w = ∅).card : ℤ) := by
      simp [𝓀               ]
    rw [show ((workPegs a).erase u).erase v = R from rfl, hR]
    ring
  rw [split s', split s]
  have heq : (R.filter fun w => stack s' w = ∅) = (R.filter fun w => stack s w = ∅) := by
    ext w; simp only [𝒥                ]
    constructor <;> rintro ⟨hw, h⟩ <;> exact ⟨hw, by simpa [hother w hw] using h⟩
  rw [heq]; ring

private theorem exc_eq_sum_ite (a : Fin p) (s : ExecState n p) (D : Finset (Fin p)) :
    exc a s D = ∑ u ∈ workPegs a, if u ∈ D then (0 : ℤ) else ((stack s u).card - 1 : ℕ) := by
  classical
  unfold exc
  have hf : workPegs a \ D = (workPegs a).filter (fun u => u ∉ D) := by
    ext u; simp [𝓳               ]
  rw [hf, 𝓼                ]
  exact 𝒯                rfl fun u _ => by by_cases hu : u ∈ D <;> simp [hu]

private theorem exc_congr_one {a u : Fin p} (hu : u ∈ workPegs a)
    {s s' : ExecState n p} {D D' : Finset (Fin p)}
    (hother_st : ∀ w ∈ (workPegs a).erase u, stack s' w = stack s w)
    (hother_D : ∀ w ∈ (workPegs a).erase u, w ∈ D' ↔ w ∈ D) :
    exc a s' D' - exc a s D =
      (if u ∈ D' then (0 : ℤ) else ((stack s' u).card - 1 : ℕ)) -
      (if u ∈ D then (0 : ℤ) else ((stack s u).card - 1 : ℕ)) := by
  classical
  rw [exc_eq_sum_ite, exc_eq_sum_ite, ← 𝒪                    _ _ hu, ← 𝒪                    _ _ hu]
  have heq : ∑ w ∈ (workPegs a).erase u, (if w ∈ D' then (0 : ℤ) else ((stack s' w).card - 1 : ℕ)) =
      ∑ w ∈ (workPegs a).erase u, (if w ∈ D then (0 : ℤ) else ((stack s w).card - 1 : ℕ)) :=
    𝒯                rfl fun w hw => by
      by_cases hwd : w ∈ D'
      · simp [hwd, (hother_D w hw).mp hwd]
      · simp [hwd, mt (hother_D w hw).mpr hwd, hother_st w hw]
  rw [heq]; ring

private theorem exc_congr_two {a u v : Fin p} (hu : u ∈ workPegs a) (hv : v ∈ workPegs a)
    (huv : u ≠ v) {s s' : ExecState n p} {D D' : Finset (Fin p)}
    (hother_st : ∀ w ∈ ((workPegs a).erase u).erase v, stack s' w = stack s w)
    (hother_D : ∀ w ∈ ((workPegs a).erase u).erase v, w ∈ D' ↔ w ∈ D) :
    exc a s' D' - exc a s D =
      ((if u ∈ D' then (0 : ℤ) else ((stack s' u).card - 1 : ℕ)) +
       (if v ∈ D' then (0 : ℤ) else ((stack s' v).card - 1 : ℕ))) -
      ((if u ∈ D then (0 : ℤ) else ((stack s u).card - 1 : ℕ)) +
       (if v ∈ D then (0 : ℤ) else ((stack s v).card - 1 : ℕ))) := by
  classical
  have hv_er : v ∈ (workPegs a).erase u := 𝒞.mpr                ⟨huv.symm, hv⟩
  rw [exc_eq_sum_ite, exc_eq_sum_ite,
    ← 𝒪                    _ _ hu, ← 𝒪                    _ _ hv_er,
    ← 𝒪                    _ _ hu, ← 𝒪                    _ _ hv_er]
  have heq : ∑ w ∈ ((workPegs a).erase u).erase v,
        (if w ∈ D' then (0 : ℤ) else ((stack s' w).card - 1 : ℕ)) =
      ∑ w ∈ ((workPegs a).erase u).erase v,
        (if w ∈ D then (0 : ℤ) else ((stack s w).card - 1 : ℕ)) :=
    𝒯                rfl fun w hw => by
      by_cases hwd : w ∈ D'
      · simp [hwd, (hother_D w hw).mp hwd]
      · simp [hwd, mt (hother_D w hw).mpr hwd, hother_st w hw]
  rw [heq]; ring

private theorem pen_le_of_subset {a : Fin p} {s s' : ExecState n p} {D D' : Finset (Fin p)}
    (hret_eq : ret0 a s' = ret0 a s)
    (himp : ∀ i ∈ ret0 a s, (∃ w ∈ D', (i : WithTop (Fin n)) < barrier s' w) →
      ∃ w ∈ D, (i : WithTop (Fin n)) < barrier s w) :
    pen a s D ≤ pen a s' D' := by
  classical
  unfold pen
  rw [hret_eq]
  exact_mod_cast 𝒶                   fun i hi => by
    rw [𝒥                ] at hi ⊢
    exact ⟨hi.1, fun h => hi.2 (himp i hi.1 h)⟩

/-! #### The four move-type step lemmas -/

private theorem phi2_step_fresh {a : Fin p} {s s' : ExecState n p} {d : Fin n} {b : Fin p}
    (hinv : ExecInv a s) (hinv' : ExecInv a s') (hstep : ExecStep s s' d b)
    (hfresh_d : s.cnt d = 0) :
    phi2 a s' + 2 ≤ phi2 a s := by
  classical
  have hsd : s.pos d = a := hinv.hfresh d hfresh_d
  have hb_ne_a : b ≠ a := hsd ▸ hstep.1
  have hb_wp : b ∈ workPegs a := mem_workPegs_iff.mpr hb_ne_a
  have hlt_d : ∀ i, 0 < s.cnt i → i < d := by
    intro i hi
    by_contra hge
    push Not at hge
    rcases lt_or_eq_of_le hge with hlt | rfl
    · exact 𝓧               _ (hfresh_d ▸ hinv.hord d i hlt hi)
    · omega
  have hret_empty : ret0 a s = ∅ := by
    ext i; simp only [mem_ret0_iff, 𝒵                  , iff_false, not_and]
    intro hci hia
    exact (hstep.2.2.2 i (hlt_d i hci)).1 (hia.trans hsd.symm)
  have hret'_empty : ret0 a s' = ∅ := by
    ext i; simp only [mem_ret0_iff, 𝒵                  , iff_false, not_and]
    intro hci hia
    rw [hstep.2.1] at hia
    by_cases hid : i = d
    · subst hid; simp [hb_ne_a] at hia
    · rw [𝒦                     hid] at hia
      rw [hstep.2.2.1, 𝒦                     hid] at hci
      have : i ∈ ret0 a s := mem_ret0_iff.mpr ⟨hci, hia⟩
      simp [hret_empty] at this
  have hsb_empty : stack s b = ∅ := by
    ext i; simp only [mem_stack_iff, 𝒵                  , iff_false]
    intro hib
    have hci : 0 < s.cnt i := by
      by_contra h0
      exact hb_ne_a (hib.symm.trans (hinv.hfresh i (by omega)))
    exact (hstep.2.2.2 i (hlt_d i hci)).2 hib
  have hsb'_eq : stack s' b = {d} := by
    rw [stack_dst hstep, hsb_empty]; simp
  have hother_st : ∀ w ∈ (workPegs a).erase b, stack s' w = stack s w := fun w hw =>
    stack_unchanged hstep (hsd.symm ▸ (mem_workPegs_iff.mp (𝒢                       hw)))
      (𝒜                      hw)
  have hother_dd : ∀ w ∈ (workPegs a).erase b, deadDisks s' w = deadDisks s w := fun w hw =>
    deadDisks_unchanged hstep (hsd.symm ▸ (mem_workPegs_iff.mp (𝒢                       hw)))
      (𝒜                      hw)
  have hother_top : ∀ w ∈ (workPegs a).erase b, top s' w = top s w := fun w hw =>
    top_unchanged hstep (hsd.symm ▸ (mem_workPegs_iff.mp (𝒢                       hw)))
      (𝒜                      hw)
  have hother_bar : ∀ w ∈ (workPegs a).erase b, barrier s' w = barrier s w := fun w hw =>
    barrier_unchanged hstep (hsd.symm ▸ (mem_workPegs_iff.mp (𝒢                       hw)))
      (𝒜                      hw)
  apply phi2_le_of_forall_score2
  · -- `2 ≤ phi2 a s` using `Dall`
    have hno : ¬∃ i ∈ ret0 a s, 3 ≤ s.cnt i := by simp [hret_empty]
    let Dall : Finset (Fin p) := (workPegs a).filter fun u => (stack s u).Nonempty
    have hDall : Admissible a s Dall := by
      refine ⟨𝓍                    _ _, ?_, ?_⟩
      · intro u hu ⟨i, hi⟩
        exact 𝒥.mpr                 ⟨hu, i, (𝒥.mp                 hi).1⟩
      · intro u hu; exact (𝒥.mp                 hu).2
    refine le_trans ?_ (score2_le_phi2 hno hDall)
    have he_ge : 1 ≤ emptyCount a s := by
      unfold emptyCount
      have hb_mem : b ∈ (workPegs a).filter fun u => stack s u = ∅ :=
        𝒥.mpr                 ⟨hb_wp, hsb_empty⟩
      exact_mod_cast 𝓓.mpr                  ⟨b, hb_mem⟩
    have hact_nn : 0 ≤ act2 a s Dall :=
      𝓰                 fun u _ => 𝓰                 fun v _ => activeInd_nonneg s Dall u v
    have hexc_0 : exc a s Dall = 0 := by
      unfold exc; apply 𝓯                 ; intro u hu
      rw [𝓳               ] at hu
      have hemp : stack s u = ∅ := by
        by_contra hne
        exact hu.2 (𝒥.mpr                 ⟨hu.1, 𝒰.mpr                            hne⟩)
      simp [hemp]
    have hpen_0 : pen a s Dall = 0 := by simp [pen, hret_empty]
    unfold score2; linarith
  · exact ret0_dead_preserved hinv' hstep
  · intro _ D' hD'
    let D := D'.erase b
    have hD : Admissible a s D := by
      refine ⟨(𝓂                   b D').trans hD'.1, ?_, ?_⟩
      · intro u hu hmd
        have hub : u ≠ b := by
          intro h; rcases h with rfl
          obtain ⟨i, hi⟩ := hmd
          have : i ∈ stack s u := (𝒥.mp                 hi).1
          simp [hsb_empty] at this
        have hu_er : u ∈ (workPegs a).erase b := 𝒞.mpr                ⟨hub, hu⟩
        exact 𝒞.mpr                ⟨hub, hD'.2.1 u hu (by unfold mustDead; rw [hother_dd u hu_er]; exact hmd)⟩
      · intro u hu
        have hub : u ≠ b := 𝒜                      hu
        have hu' : u ∈ D' := 𝒢                       hu
        have hu_er : u ∈ (workPegs a).erase b := 𝒞.mpr                ⟨hub, hD'.1 hu'⟩
        rw [← hother_st u hu_er]
        exact hD'.2.2 u hu'
    refine ⟨D, hD, ?_⟩
    have hempty : emptyCount a s' - emptyCount a s = -1 := by
      rw [emptyCount_congr_one hb_wp hother_st]
      simp [hsb_empty, hsb'_eq]
    have hexc : exc a s' D' - exc a s D = 0 := by
      rw [exc_congr_one hb_wp hother_st (fun w hw => by simp [D, 𝒜                      hw])]
      simp [hsb_empty, hsb'_eq]
    have hpen : pen a s' D' = 0 ∧ pen a s D = 0 := by simp [pen, hret_empty, hret'_empty]
    have hact : act2 a s' D' ≤ act2 a s D := by
      apply act2_diff_one hb_wp
      · intro x hx y hy _
        apply activeInd_eq_of_iff
        simp [active, hother_top x hx, hother_top y hy, hother_bar x hx, hother_bar y hy,
          D, 𝒜                      hx, 𝒜                      hy]
      · intro w hw
        apply activeInd_le_of_imp
        intro hact'
        have hwb : w ≠ b := 𝒜                      hw
        have hbD : b ∉ D := 𝓎                   b D'
        by_cases hwD : w ∈ D
        · exfalso
          have hwD' : w ∈ D' := 𝒢                       hwD
          by_cases hbD' : b ∈ D'
          · exact hact'.1 ⟨hbD', hwD'⟩
          · have hlt := hact'.2.2 hwD'
            rw [d_eq_top_dst' hstep, hother_bar w hw] at hlt
            obtain ⟨i, hi, hbi⟩ := barrier_mem_stack (hD.2.2 w hwD)
            rw [hbi, WithTop.coe_lt_coe] at hlt
            have hci : 0 < s.cnt i := by
              by_contra h0
              have hia := hinv.hfresh i (by omega)
              have hwa : w ≠ a := mem_workPegs_iff.mp (𝒢                       hw)
              exact hwa ((mem_stack_iff.mp hi).symm.trans hia)
            have hid := hlt_d i hci
            exact not_lt_of_gt hid hlt
        · exact ⟨fun h => hbD h.1, fun h => (hbD h).elim, fun h => (hwD h).elim⟩
    unfold score2
    linarith

private theorem phi2_step_from_a {a : Fin p} {s s' : ExecState n p} {d : Fin n} {b : Fin p}
    (hinv : ExecInv a s) (hinv' : ExecInv a s') (hstep : ExecStep s s' d b)
    (hpos_cnt : 0 < s.cnt d) (hsd : s.pos d = a) :
    phi2 a s' ≤ phi2 a s := by
  classical
  have hb_ne_a : b ≠ a := hsd ▸ hstep.1
  have hb_wp : b ∈ workPegs a := mem_workPegs_iff.mpr hb_ne_a
  have hcnt2 : s.cnt d = 2 := by
    have hge := hinv.hret d hpos_cnt hsd
    have hle := hinv'.hle3 d
    rw [hstep.2.2.1, 𝒩                   ] at hle
    omega
  have hcnt'3 : s'.cnt d = 3 := by rw [hstep.2.2.1, 𝒩                   , hcnt2]
  have hmd' : mustDead s' b := by
    refine ⟨d, ?_⟩
    rw [mem_deadDisks_iff, hstep.2.1, 𝒩                   , hcnt'3]
    exact ⟨rfl, le_rfl⟩
  have hbar' : barrier s' b = (d : WithTop (Fin n)) :=
    barrier_dst'_eq_d_of_cnt3 hstep (by omega)
  have hret'_eq : ret0 a s' = (ret0 a s).erase d := by
    ext i
    simp only [mem_ret0_iff, 𝒞               , hstep.2.1, hstep.2.2.1]
    by_cases hid : i = d
    · subst hid; simp [hb_ne_a]
    · simp [hid]
  have hd_ret0 : d ∈ ret0 a s := mem_ret0_iff.mpr ⟨hpos_cnt, hsd⟩
  -- Every `i ∈ ret0 a s'` satisfies `d < i` (since `d` is top of `a`)
  have hd_lt_ret0' : ∀ i ∈ ret0 a s', d < i := by
    intro i hi
    rw [hret'_eq, 𝒞               ] at hi
    have hia := (mem_ret0_iff.mp hi.2).2
    by_contra hle
    push Not at hle
    have hlt : i < d := lt_of_le_of_ne hle hi.1
    exact (hstep.2.2.2 i hlt).1 (hia.trans hsd.symm)
  have hother_st : ∀ w ∈ (workPegs a).erase b, stack s' w = stack s w := fun w hw =>
    stack_unchanged hstep (hsd.symm ▸ (mem_workPegs_iff.mp (𝒢                       hw)))
      (𝒜                      hw)
  have hother_dd : ∀ w ∈ (workPegs a).erase b, deadDisks s' w = deadDisks s w := fun w hw =>
    deadDisks_unchanged hstep (hsd.symm ▸ (mem_workPegs_iff.mp (𝒢                       hw)))
      (𝒜                      hw)
  have hother_top : ∀ w ∈ (workPegs a).erase b, top s' w = top s w := fun w hw =>
    top_unchanged hstep (hsd.symm ▸ (mem_workPegs_iff.mp (𝒢                       hw)))
      (𝒜                      hw)
  have hother_bar : ∀ w ∈ (workPegs a).erase b, barrier s' w = barrier s w := fun w hw =>
    barrier_unchanged hstep (hsd.symm ▸ (mem_workPegs_iff.mp (𝒢                       hw)))
      (𝒜                      hw)
  simpa using (phi2_le_of_forall_score2 (k := 0) (phi2_nonneg a s)
    (ret0_dead_preserved hinv' hstep) fun _ D' hD' => by
    have hbD' : b ∈ D' := hD'.2.1 b hb_wp hmd'
    by_cases hsb_emp : stack s b = ∅
    · -- Subcase 2A: `stack s b = ∅`, take `D := D'.erase b`
      let D := D'.erase b
      have hD : Admissible a s D := by
        refine ⟨(𝓂                   b D').trans hD'.1, ?_, ?_⟩
        · intro u hu hmd
          have hub : u ≠ b := by
            intro h; rcases h with rfl; obtain ⟨i, hi⟩ := hmd
            have : i ∈ stack s u := (𝒥.mp                 hi).1
            simp [hsb_emp] at this
          have hu_er := 𝒞.mpr                ⟨hub, hu⟩
          exact 𝒞.mpr                ⟨hub, hD'.2.1 u hu (by unfold mustDead; rw [hother_dd u hu_er]; exact hmd)⟩
        · intro u hu
          have hu_er := 𝒞.mpr                ⟨𝒜                      hu, hD'.1 (𝒢                       hu)⟩
          rw [← hother_st u hu_er]
          exact hD'.2.2 u (𝒢                       hu)
      refine ⟨D, hD, ?_⟩
      have hsb'_eq : stack s' b = {d} := by rw [stack_dst hstep, hsb_emp]; simp
      have hempty : emptyCount a s' - emptyCount a s = -1 := by
        rw [emptyCount_congr_one hb_wp hother_st]; simp [hsb_emp, hsb'_eq]
      have hexc : exc a s' D' - exc a s D = 0 := by
        rw [exc_congr_one hb_wp hother_st (fun w hw => by simp [D, 𝒜                      hw])]
        simp [hbD', hsb_emp]
      have hact : act2 a s' D' ≤ act2 a s D := by
        apply act2_diff_one hb_wp
        · intro x hx y hy _
          apply activeInd_eq_of_iff
          simp [active, hother_top x hx, hother_top y hy, hother_bar x hx, hother_bar y hy,
            D, 𝒜                      hx, 𝒜                      hy]
        · intro w hw
          apply activeInd_le_of_imp
          intro hact'
          have hwD : w ∉ D := fun h => hact'.1 ⟨hbD', 𝒢                       h⟩
          have hbD : b ∉ D := 𝓎                   b D'
          exact ⟨fun h => hbD h.1, fun h => (hbD h).elim, fun h => (hwD h).elim⟩
      have hpen : pen a s D ≤ pen a s' D' + 1 := by
        unfold pen
        have hsub : ((ret0 a s).filter fun (i : Fin n) => ¬∃ w ∈ D, (i : WithTop (Fin n)) < barrier s w) ⊆
            insert d ((ret0 a s').filter fun (i : Fin n) => ¬∃ w ∈ D', (i : WithTop (Fin n)) < barrier s' w) := by
          intro i hi
          rw [𝒥                ] at hi
          rw [𝒳                , 𝒥                ]
          by_cases hid : i = d
          · exact Or.inl hid
          · right
            have hi' : i ∈ ret0 a s' := by rw [hret'_eq]; exact 𝒞.mpr                ⟨hid, hi.1⟩
            refine ⟨hi', ?_⟩
            rintro ⟨w, hwD', hwlt⟩
            by_cases hwb : w = b
            · subst hwb
              rw [hbar', WithTop.coe_lt_coe] at hwlt
              exact not_lt_of_gt (hd_lt_ret0' i hi') hwlt
            · apply hi.2
              have hw_er : w ∈ (workPegs a).erase b := 𝒞.mpr                ⟨hwb, hD'.1 hwD'⟩
              refine ⟨w, 𝒞.mpr                ⟨hwb, hwD'⟩, ?_⟩
              rwa [← hother_bar w hw_er]
        have hcard := 𝒶                   hsub
        have hins := 𝔑                     d
          ((ret0 a s').filter fun (i : Fin n) => ¬∃ w ∈ D', (i : WithTop (Fin n)) < barrier s' w)
        omega
      unfold score2; linarith
    · -- Subcase 2B: `(stack s b).Nonempty`, take `D := D'`
      have hsb_ne : (stack s b).Nonempty := 𝒰.mpr                            hsb_emp
      have hD : Admissible a s D' := by
        refine ⟨hD'.1, ?_, ?_⟩
        · intro u hu hmd
          by_cases hub : u = b
          · subst hub; exact hbD'
          · have hu_er := 𝒞.mpr                ⟨hub, hu⟩
            exact hD'.2.1 u hu (by unfold mustDead; rw [hother_dd u hu_er]; exact hmd)
        · intro u hu
          by_cases hub : u = b
          · subst hub; exact hsb_ne
          · have hu_er := 𝒞.mpr                ⟨hub, hD'.1 hu⟩
            rw [← hother_st u hu_er]; exact hD'.2.2 u hu
      refine ⟨D', hD, ?_⟩
      have hsb'_ne : stack s' b ≠ ∅ := by
        rw [stack_dst hstep]; exact 𝔉                      _ _
      have hempty : emptyCount a s' - emptyCount a s = 0 := by
        rw [emptyCount_congr_one hb_wp hother_st]; simp [hsb_emp, hsb'_ne]
      have hexc : exc a s' D' - exc a s D' = 0 := by
        rw [exc_congr_one hb_wp hother_st (fun _ _ => Iff.rfl)]; simp [hbD']
      have hbar_lt : barrier s' b < barrier s b := by
        rw [hbar']
        exact lt_of_lt_of_le (d_lt_top_dst hstep) top_le_barrier
      have hact : act2 a s' D' ≤ act2 a s D' := by
        apply act2_diff_one hb_wp
        · intro x hx y hy _
          apply activeInd_eq_of_iff
          simp only [active, hother_top x hx, hother_top y hy, hother_bar x hx, hother_bar y hy]
        · intro w hw
          apply activeInd_le_of_imp
          intro hact'
          refine ⟨hact'.1, fun hb => ?_, fun hwD => (hact'.1 ⟨hbD', hwD⟩).elim⟩
          have h1 := hact'.2.1 hb
          rw [hother_top w hw] at h1
          exact lt_trans h1 hbar_lt
      have hpen : pen a s D' ≤ pen a s' D' := by
        unfold pen
        exact_mod_cast 𝒶                   fun i hi => by
          rw [𝒥                ] at hi ⊢
          have hid : i ≠ d := by
            intro h; subst h
            exact hi.2 ⟨b, hbD', lt_of_lt_of_le (d_lt_top_dst hstep) top_le_barrier⟩
          refine ⟨by rw [hret'_eq]; exact 𝒞.mpr                ⟨hid, hi.1⟩, ?_⟩
          rintro ⟨w, hwD', hwlt⟩
          apply hi.2
          by_cases hwb : w = b
          · rcases hwb with rfl; exact ⟨w, hbD', lt_trans hwlt hbar_lt⟩
          · have hw_er := 𝒞.mpr                ⟨hwb, hD'.1 hwD'⟩
            exact ⟨w, hwD', by rwa [← hother_bar w hw_er]⟩
      unfold score2; linarith)

private theorem phi2_step_to_a {a : Fin p} {s s' : ExecState n p} {d : Fin n}
    (hinv : ExecInv a s) (hinv' : ExecInv a s') (hstep : ExecStep s s' d a)
    (hpos_cnt : 0 < s.cnt d) :
    phi2 a s' ≤ phi2 a s := by
  classical
  let u := s.pos d
  have hu_ne_a : u ≠ a := hstep.1.symm
  have hu_wp : u ∈ workPegs a := mem_workPegs_iff.mpr hu_ne_a
  have hother_st : ∀ w ∈ (workPegs a).erase u, stack s' w = stack s w := fun w hw =>
    stack_unchanged hstep (𝒜                      hw)
      (mem_workPegs_iff.mp (𝒢                       hw))
  have hother_dd : ∀ w ∈ (workPegs a).erase u, deadDisks s' w = deadDisks s w := fun w hw =>
    deadDisks_unchanged hstep (𝒜                      hw)
      (mem_workPegs_iff.mp (𝒢                       hw))
  have hother_top : ∀ w ∈ (workPegs a).erase u, top s' w = top s w := fun w hw =>
    top_unchanged hstep (𝒜                      hw)
      (mem_workPegs_iff.mp (𝒢                       hw))
  have hother_bar : ∀ w ∈ (workPegs a).erase u, barrier s' w = barrier s w := fun w hw =>
    barrier_unchanged hstep (𝒜                      hw)
      (mem_workPegs_iff.mp (𝒢                       hw))
  simpa using (phi2_le_of_forall_score2 (k := 0) (phi2_nonneg a s)
    (ret0_dead_preserved hinv' hstep) fun hno' D' hD' => by
    -- Since `d ∈ ret0 a s'` and `hno'`, we must have `s'.cnt d < 3`, so `s.cnt d = 1`!
    have hd_ret0' : d ∈ ret0 a s' := by
      rw [mem_ret0_iff, hstep.2.2.1, hstep.2.1, 𝒩                   , 𝒩                   ]
      exact ⟨by omega, rfl⟩
    have hcnt'lt3 : s'.cnt d < 3 := by
      by_contra hge
      exact hno' ⟨d, hd_ret0', by omega⟩
    have hcnt1 : s.cnt d = 1 := by
      rw [hstep.2.2.1, 𝒩                   ] at hcnt'lt3
      omega
    -- By `hinv.hone`, `stack s u = {d}`!
    have hsu_eq : stack s u = {d} := by
      ext i
      simp only [mem_stack_iff, 𝒲                   ]
      constructor
      · intro hiu
        by_contra hid
        rcases lt_or_gt_of_ne hid with hlt | hgt
        · exact (hstep.2.2.2 i hlt).1 hiu
        · exact hinv.hone d i hcnt1 hgt hiu
      · rintro rfl; rfl
    have hsu'_emp : stack s' u = ∅ := by rw [stack_src hstep, hsu_eq]; simp
    have huD' : u ∉ D' := fun h => by
      have := hD'.2.2 u h; simp [hsu'_emp] at this
    have hD : Admissible a s D' := by
      refine ⟨hD'.1, ?_, ?_⟩
      · intro w hw hmd
        have hwu : w ≠ u := by
          intro h; subst h; obtain ⟨i, hi⟩ := hmd
          rw [mem_deadDisks_iff] at hi
          have hid : i = d := 𝒲.mp                    (hsu_eq ▸ mem_stack_iff.mpr hi.1)
          subst hid; omega
        have hw_er := 𝒞.mpr                ⟨hwu, hw⟩
        exact hD'.2.1 w hw (by unfold mustDead; rw [hother_dd w hw_er]; exact hmd)
      · intro w hw
        have hwu : w ≠ u := fun h => huD' (h ▸ hw)
        have hw_er := 𝒞.mpr                ⟨hwu, hD'.1 hw⟩
        rw [← hother_st w hw_er]; exact hD'.2.2 w hw
    refine ⟨D', hD, ?_⟩
    have hempty : emptyCount a s' - emptyCount a s = 1 := by
      rw [emptyCount_congr_one hu_wp hother_st]; simp [hsu_eq, hsu'_emp]
    have hexc : exc a s' D' - exc a s D' = 0 := by
      rw [exc_congr_one hu_wp hother_st (fun _ _ => Iff.rfl)]; simp [hsu_eq, hsu'_emp]
    have hret'_eq : ret0 a s' = insert d (ret0 a s) := by
      ext i
      simp only [mem_ret0_iff, 𝒳                , hstep.2.2.1, hstep.2.1]
      by_cases hid : i = d
      · subst hid; simp
      · simp [hid]
    have hd_not_ret0 : d ∉ ret0 a s := by
      rw [mem_ret0_iff]; intro h; exact hu_ne_a h.2
    -- Compare `act2` and `pen` depending on whether `∃ w ∈ D', d < barrier s w`
    have hact_decomp (st : ExecState n p) :
        act2 a st D' = 2 * (∑ w ∈ (workPegs a).erase u, activeInd st D' u w) +
          ∑ x ∈ (workPegs a).erase u, ∑ y ∈ ((workPegs a).erase u).erase x, activeInd st D' x y := by
      unfold act2
      rw [← 𝒪                    _ _ hu_wp]
      have hinner : ∀ x ∈ (workPegs a).erase u,
          (∑ y ∈ (workPegs a).erase x, activeInd st D' x y) =
            activeInd st D' u x + ∑ y ∈ ((workPegs a).erase u).erase x, activeInd st D' x y := by
        intro x hx
        have hux : u ∈ (workPegs a).erase x := 𝒞.mpr                ⟨(𝒜                      hx).symm, hu_wp⟩
        rw [← 𝒪                    _ _ hux, activeInd_symm st D' x u, 𝓅                      ]
      rw [𝒯                rfl hinner, 𝒷                     ]; ring
    have hact_other :
        ∑ x ∈ (workPegs a).erase u, ∑ y ∈ ((workPegs a).erase u).erase x, activeInd s' D' x y =
        ∑ x ∈ (workPegs a).erase u, ∑ y ∈ ((workPegs a).erase u).erase x, activeInd s D' x y := by
      refine 𝒯                rfl fun x hx => 𝒯                rfl fun y hy => ?_
      have hy' := 𝒢                       hy
      apply activeInd_eq_of_iff
      simp only [active, hother_top x hx, hother_top y hy', hother_bar x hx, hother_bar y hy']
    have hact_row_le : ∀ w ∈ (workPegs a).erase u, activeInd s' D' u w ≤ activeInd s D' u w := by
      intro w hw
      apply activeInd_le_of_imp
      intro hact'
      refine ⟨hact'.1, fun h => (huD' h).elim, fun hwD => ?_⟩
      exfalso
      exact not_top_lt_barrier_of_empty hsu'_emp (hact'.2.2 hwD)
    by_cases hex : ∃ w ∈ D', (d : WithTop (Fin n)) < barrier s w
    · -- `act2` drops by at least 2, and `pen` does not decrease
      obtain ⟨w₀, hw₀D, hw₀lt⟩ := hex
      have hw₀u : w₀ ≠ u := fun h => huD' (h ▸ hw₀D)
      have hw₀_er : w₀ ∈ (workPegs a).erase u := 𝒞.mpr                ⟨hw₀u, hD'.1 hw₀D⟩
      have hstrict : activeInd s' D' u w₀ + 1 ≤ activeInd s D' u w₀ := by
        have h0 : ¬active s' D' u w₀ := fun h => not_top_lt_barrier_of_empty hsu'_emp (h.2.2 hw₀D)
        have h1 : active s D' u w₀ :=
          ⟨fun h => huD' h.1, fun h => (huD' h).elim, fun _ => by rwa [d_eq_top_src hstep]⟩
        simp [activeInd, h0, h1]
      have hsum_drop : ∑ w ∈ (workPegs a).erase u, activeInd s' D' u w + 1 ≤
          ∑ w ∈ (workPegs a).erase u, activeInd s D' u w := by
        rw [← 𝒪                    _ _ hw₀_er, ← 𝒪                    _ _ hw₀_er]
        have hrest : ∑ w ∈ ((workPegs a).erase u).erase w₀, activeInd s' D' u w ≤
            ∑ w ∈ ((workPegs a).erase u).erase w₀, activeInd s D' u w :=
          𝒿                 fun w hw => hact_row_le w (𝒢                       hw)
        linarith
      have hact_drop : act2 a s' D' + 2 ≤ act2 a s D' := by
        rw [hact_decomp s', hact_decomp s, hact_other]; linarith
      have hpen_le : pen a s D' ≤ pen a s' D' := by
        unfold pen
        exact_mod_cast 𝒶                   fun i hi => by
          rw [𝒥                ] at hi ⊢
          refine ⟨by rw [hret'_eq]; exact 𝒻                        hi.1, ?_⟩
          rintro ⟨w, hwD, hwlt⟩
          have hwu : w ≠ u := fun h => huD' (h ▸ hwD)
          have hw_er := 𝒞.mpr                ⟨hwu, hD'.1 hwD⟩
          exact hi.2 ⟨w, hwD, by rwa [← hother_bar w hw_er]⟩
      unfold score2; linarith
    · -- `act2` does not increase, and `pen` increases by 1!
      have hact_le : act2 a s' D' ≤ act2 a s D' := by
        rw [hact_decomp s', hact_decomp s, hact_other]
        have := 𝒿                 hact_row_le
        linarith
      have hpen_inc : pen a s' D' = pen a s D' + 1 := by
        unfold pen
        have hfilt : ((ret0 a s').filter fun (i : Fin n) => ¬∃ w ∈ D', (i : WithTop (Fin n)) < barrier s' w) =
            insert d ((ret0 a s).filter fun (i : Fin n) => ¬∃ w ∈ D', (i : WithTop (Fin n)) < barrier s w) := by
          ext i
          simp only [𝒥                , 𝒳                , hret'_eq]
          have hbar_iff : ∀ j : Fin n, (∃ w ∈ D', (j : WithTop (Fin n)) < barrier s' w) ↔
              (∃ w ∈ D', (j : WithTop (Fin n)) < barrier s w) := fun j =>
            exists_congr fun w => and_congr_right fun hwD => by
              have hwu : w ≠ u := fun h => huD' (h ▸ hwD)
              have hw_er := 𝒞.mpr                ⟨hwu, hD'.1 hwD⟩
              rw [hother_bar w hw_er]
          rw [hbar_iff i]
          by_cases hid : i = d
          · subst hid; simp [hex]
          · simp [hid]
        have hnot : d ∉ ((ret0 a s).filter fun (i : Fin n) => ¬∃ w ∈ D', (i : WithTop (Fin n)) < barrier s w) := by
          simp [hd_not_ret0]
        rw [hfilt, 𝓁                            hnot]
        push_cast; ring
      unfold score2; linarith)

private theorem phi2_step_internal {a : Fin p} {s s' : ExecState n p} {d : Fin n} {b : Fin p}
    (hinv : ExecInv a s) (hinv' : ExecInv a s') (hstep : ExecStep s s' d b)
    (hpos_cnt : 0 < s.cnt d) (hu_ne_a : s.pos d ≠ a) (hb_ne_a : b ≠ a) :
    phi2 a s' ≤ phi2 a s := by
  classical
  let u := s.pos d
  let v := b
  have hu_wp : u ∈ workPegs a := mem_workPegs_iff.mpr hu_ne_a
  have hv_wp : v ∈ workPegs a := mem_workPegs_iff.mpr hb_ne_a
  have huv : u ≠ v := hstep.1.symm
  have hcnt_lt3 : s.cnt d < 3 := by
    have h1 := hinv'.hle3 d
    rw [hstep.2.2.1, 𝒩                   ] at h1
    omega
  have hret_eq : ret0 a s' = ret0 a s := by
    ext i
    simp only [mem_ret0_iff, hstep.2.1, hstep.2.2.1]
    by_cases hid : i = d
    · subst hid; simp [hu_ne_a, hb_ne_a]
    · simp [𝒦                     hid]
  have hother_st : ∀ w ∈ ((workPegs a).erase u).erase v, stack s' w = stack s w := fun w hw =>
    stack_unchanged hstep (𝒜                      (𝒢                       hw))
      (𝒜                      hw)
  have hother_dd : ∀ w ∈ ((workPegs a).erase u).erase v, deadDisks s' w = deadDisks s w := fun w hw =>
    deadDisks_unchanged hstep (𝒜                      (𝒢                       hw))
      (𝒜                      hw)
  have hother_top : ∀ w ∈ ((workPegs a).erase u).erase v, top s' w = top s w := fun w hw =>
    top_unchanged hstep (𝒜                      (𝒢                       hw))
      (𝒜                      hw)
  have hother_bar : ∀ w ∈ ((workPegs a).erase u).erase v, barrier s' w = barrier s w := fun w hw =>
    barrier_unchanged hstep (𝒜                      (𝒢                       hw))
      (𝒜                      hw)
  have hsu_ne : (stack s u).Nonempty := ⟨d, d_mem_stack_src d⟩
  have hsu_ne_emp : stack s u ≠ ∅ := 𝒰.mp                            hsu_ne
  have hsv'_ne : (stack s' v).Nonempty := ⟨d, by rw [stack_dst hstep]; simp⟩
  have hsv'_ne_emp : stack s' v ≠ ∅ := 𝒰.mp                            hsv'_ne
  have hcard_u : (stack s u).card = (stack s' u).card + 1 := by
    rw [stack_src hstep, 𝓨                         (d_mem_stack_src d)]
  have hcard_v : (stack s' v).card = (stack s v).card + 1 := by
    rw [stack_dst hstep, 𝓁                            (d_not_mem_stack_dst hstep)]
  have hdd_u : deadDisks s' u = deadDisks s u := deadDisks_src_eq hstep hcnt_lt3
  simpa using (phi2_le_of_forall_score2 (k := 0) (phi2_nonneg a s)
    (ret0_dead_preserved hinv' hstep) fun _ D' hD' => by
    by_cases hsu'_ne : (stack s' u).Nonempty
    · -- CASE 4.1: `(stack s' u).Nonempty` (`|stack s u| ≥ 2`)
      -- By `hinv.hone`, `s.cnt d ≠ 1`, so `s.cnt d = 2` and `s'.cnt d = 3`!
      have hcnt2 : s.cnt d = 2 := by
        have hne1 : s.cnt d ≠ 1 := by
          intro h1
          obtain ⟨j, hj⟩ := hsu'_ne
          rw [stack_src hstep, 𝒞               ] at hj
          rcases lt_or_gt_of_ne hj.1 with hlt | hgt
          · exact (hstep.2.2.2 j hlt).1 (mem_stack_iff.mp hj.2)
          · exact hinv.hone d j h1 hgt (mem_stack_iff.mp hj.2)
        omega
      have hcnt'3 : s'.cnt d = 3 := by rw [hstep.2.2.1, 𝒩                   , hcnt2]
      have hmd'_v : mustDead s' v := by
        refine ⟨d, ?_⟩
        rw [mem_deadDisks_iff, hstep.2.1, 𝒩                   , hcnt'3]
        exact ⟨rfl, le_rfl⟩
      have hvD' : v ∈ D' := hD'.2.1 v hv_wp hmd'_v
      have hbar'_v : barrier s' v = (d : WithTop (Fin n)) :=
        barrier_dst'_eq_d_of_cnt3 hstep (by omega)
      have hbar'_u : barrier s' u = barrier s u :=
        barrier_src_eq_of_nonempty hstep hcnt_lt3 hsu'_ne
      have hsu'_ne_emp : stack s' u ≠ ∅ := 𝒰.mp                            hsu'_ne
      have hcard_u_ge2 : 2 ≤ (stack s u).card := by
        have h1 : 1 ≤ (stack s' u).card := 𝓓.mpr                  hsu'_ne
        omega
      by_cases hsv_emp : stack s v = ∅
      · -- Subcase 4.1a: `stack s v = ∅`
        have hempty : emptyCount a s' - emptyCount a s = -1 := by
          rw [emptyCount_congr_two hu_wp hv_wp huv hother_st]
          simp [hsu_ne_emp, hsu'_ne_emp, hsv_emp, hsv'_ne_emp]
        -- Case split: `∃ w ∈ D', top s' u < barrier s w` (and `w ≠ v`) -> use `D₁ = D'.erase v`,
        -- else -> use `D₂ = insert u (D'.erase v)`!
        by_cases hex_w : ∃ w ∈ D'.erase v, top s' u < barrier s w
        · -- Use `D₁ := D'.erase v`
          let D₁ := D'.erase v
          have hD₁ : Admissible a s D₁ := by
            refine ⟨(𝓂                   v D').trans hD'.1, ?_, ?_⟩
            · intro w hw hmd
              have hwv : w ≠ v := by
                intro h; subst h; obtain ⟨i, hi⟩ := hmd
                have : i ∈ stack s v := (𝒥.mp                 hi).1
                simp [hsv_emp] at this
              refine 𝒞.mpr                ⟨hwv, hD'.2.1 w hw ?_⟩
              by_cases hwu : w = u
              · subst hwu; unfold mustDead; rwa [hdd_u]
              · have hw_er := 𝒞.mpr                ⟨hwv, 𝒞.mpr                ⟨hwu, hw⟩⟩
                unfold mustDead; rwa [hother_dd w hw_er]
            · intro w hw
              have hwv := 𝒜                      hw
              have hw' := 𝒢                       hw
              by_cases hwu : w = u
              · subst hwu; exact hsu_ne
              · have hw_er := 𝒞.mpr                ⟨hwv, 𝒞.mpr                ⟨hwu, hD'.1 hw'⟩⟩
                rw [← hother_st w hw_er]; exact hD'.2.2 w hw'
          refine ⟨D₁, hD₁, ?_⟩
          have hexc_diff : exc a s' D' - exc a s D₁ ≥ -1 := by
            rw [exc_congr_two hu_wp hv_wp huv hother_st
              (fun w hw => by simp [D₁, 𝒜                      hw])]
            have hu_iff : u ∈ D₁ ↔ u ∈ D' := by simp [D₁, huv]
            simp only [hvD', ↓reduceIte, hsv_emp, 𝓘                , 𝓭           ,
              𝓗            , add_zero]
            by_cases huD' : u ∈ D'
            · simp [huD', hu_iff.mpr huD']
            · simp only [huD', mt hu_iff.mp huD', ↓reduceIte]
              omega
          have hact_le : act2 a s' D' ≤ act2 a s D₁ := by
            have h2 := act2_diff_two hu_wp hv_wp huv (s := s) (s' := s') (D := D₁) (D' := D')
              (fun x hx y hy _ => activeInd_eq_of_iff (by
                simp [active, hother_top x hx, hother_top y hy, hother_bar x hx, hother_bar y hy,
                  D₁, 𝒜                      hx, 𝒜                      hy]))
              (fun w hw => by
                have hwv := 𝒜                      hw
                have hwu := 𝒜                      (𝒢                       hw)
                have h1 : activeInd s' D' u w ≤ activeInd s D₁ u w := by
                  apply activeInd_le_of_imp; intro hact'
                  have hu_iff : u ∈ D₁ ↔ u ∈ D' := by simp [D₁, huv]
                  have hw_iff : w ∈ D₁ ↔ w ∈ D' := by simp [D₁, hwv]
                  refine ⟨by simpa [hu_iff, hw_iff] using hact'.1, fun huD => ?_, fun hwD => ?_⟩
                  · have hlt := hact'.2.1 (hu_iff.mp huD)
                    rwa [hother_top w hw, hbar'_u] at hlt
                  · have hlt := hact'.2.2 (hw_iff.mp hwD)
                    rw [hother_bar w hw] at hlt
                    rw [d_eq_top_src hstep]
                    exact lt_trans (d_lt_top_src' hstep) hlt
                have h2' : activeInd s' D' v w ≤ activeInd s D₁ v w := by
                  apply activeInd_le_of_imp; intro hact'
                  have hvD₁ : v ∉ D₁ := 𝓎                   v D'
                  have hwD₁ : w ∉ D₁ := fun h => hact'.1 ⟨hvD', 𝒢                       h⟩
                  exact ⟨fun h => hvD₁ h.1, fun h => (hvD₁ h).elim, fun h => (hwD₁ h).elim⟩
                linarith)
            have huv'0 : activeInd s' D' u v = 0 := by
              have hna : ¬active s' D' u v := by
                intro hact'
                by_cases huD' : u ∈ D'
                · exact hact'.1 ⟨huD', hvD'⟩
                · have hlt := hact'.2.2 hvD'
                  rw [hbar'_v] at hlt
                  exact not_lt_of_gt (d_lt_top_src' hstep) hlt
              simp [activeInd, hna]
            have huv_nn := activeInd_nonneg s D₁ u v
            linarith
          have hpen_le : pen a s D₁ ≤ pen a s' D' := by
            apply pen_le_of_subset hret_eq
            rintro i _ ⟨w, hwD', hwlt⟩
            by_cases hwv : w = v
            · subst hwv
              rw [hbar'_v] at hwlt
              obtain ⟨w₀, hw₀D₁, hw₀lt⟩ := hex_w
              exact ⟨w₀, hw₀D₁, lt_trans (lt_trans hwlt (d_lt_top_src' hstep)) hw₀lt⟩
            · have hw_er_v : w ∈ D₁ := 𝒞.mpr                ⟨hwv, hwD'⟩
              by_cases hwu : w = u
              · subst hwu; exact ⟨u, hw_er_v, by rwa [← hbar'_u]⟩
              · have hw_er := 𝒞.mpr                ⟨hwv, 𝒞.mpr                ⟨hwu, hD'.1 hwD'⟩⟩
                exact ⟨w, hw_er_v, by rwa [← hother_bar w hw_er]⟩
          unfold score2; linarith
        · -- `¬∃ w ∈ D'.erase v, top s' u < barrier s w`: use `D₂ := insert u (D'.erase v)`!
          let D₂ := insert u (D'.erase v)
          have hD₂ : Admissible a s D₂ := by
            refine ⟨𝔈                    hu_wp ((𝓂                   v D').trans hD'.1), ?_, ?_⟩
            · intro w hw hmd
              by_cases hwu : w = u
              · subst hwu; exact 𝓫                      _ _
              · have hwv : w ≠ v := by
                  intro h; subst h; obtain ⟨i, hi⟩ := hmd
                  have : i ∈ stack s v := (𝒥.mp                 hi).1
                  simp [hsv_emp] at this
                have hw_er := 𝒞.mpr                ⟨hwv, 𝒞.mpr                ⟨hwu, hw⟩⟩
                exact 𝒻                        (𝒞.mpr                ⟨hwv,
                  hD'.2.1 w hw (by unfold mustDead; rwa [hother_dd w hw_er])⟩)
            · intro w hw
              rw [𝒳                ] at hw
              rcases hw with rfl | hw
              · exact hsu_ne
              · have hwv := 𝒜                      hw
                have hw' := 𝒢                       hw
                by_cases hwu : w = u
                · subst hwu; exact hsu_ne
                · have hw_er := 𝒞.mpr                ⟨hwv, 𝒞.mpr                ⟨hwu, hD'.1 hw'⟩⟩
                  rw [← hother_st w hw_er]; exact hD'.2.2 w hw'
          refine ⟨D₂, hD₂, ?_⟩
          have huD₂ : u ∈ D₂ := 𝓫                      _ _
          have hvD₂ : v ∉ D₂ := by simp [D₂, huv.symm]
          have hexc_ge : exc a s D₂ ≤ exc a s' D' := by
            have := exc_congr_two hu_wp hv_wp huv hother_st
              (D := D₂) (D' := D') (fun w hw => by
                have hwv := 𝒜                      hw
                have hwu := 𝒜                      (𝒢                       hw)
                simp [D₂, hwu, hwv])
            simp only [hvD', huD₂, hvD₂, ↓reduceIte, hsv_emp, 𝓘                , 𝓭           ,
              𝓗            , add_zero] at this
            have hnn : (0 : ℤ) ≤ if u ∈ D' then 0 else (((stack s' u).card - 1 : ℕ) : ℤ) := by
              split_ifs <;> positivity
            linarith
          have hpen_le : pen a s D₂ ≤ pen a s' D' := by
            apply pen_le_of_subset hret_eq
            rintro i _ ⟨w, hwD', hwlt⟩
            by_cases hwv : w = v
            · subst hwv
              rw [hbar'_v] at hwlt
              have hd_lt_bu : (d : WithTop (Fin n)) < barrier s u := by
                rw [← hbar'_u]
                exact lt_of_lt_of_le (d_lt_top_src' hstep) top_le_barrier
              exact ⟨u, huD₂, lt_trans hwlt hd_lt_bu⟩
            · have hwD₂ : w ∈ D₂ := 𝒻                        (𝒞.mpr                ⟨hwv, hwD'⟩)
              by_cases hwu : w = u
              · subst hwu; exact ⟨u, hwD₂, by rwa [← hbar'_u]⟩
              · have hw_er := 𝒞.mpr                ⟨hwv, 𝒞.mpr                ⟨hwu, hD'.1 hwD'⟩⟩
                exact ⟨w, hwD₂, by rwa [← hother_bar w hw_er]⟩
          have hact_le : act2 a s' D' ≤ act2 a s D₂ := by
            have h2 := act2_diff_two hu_wp hv_wp huv (s := s) (s' := s') (D := D₂) (D' := D')
              (fun x hx y hy _ => activeInd_eq_of_iff (by
                have hxv := 𝒜                      hx
                have hxu := 𝒜                      (𝒢                       hx)
                have hyv := 𝒜                      hy
                have hyu := 𝒜                      (𝒢                       hy)
                simp [active, hother_top x hx, hother_top y hy, hother_bar x hx, hother_bar y hy,
                  D₂, hxu, hxv, hyu, hyv]))
              (fun w hw => by
                have hwv := 𝒜                      hw
                have hwu := 𝒜                      (𝒢                       hw)
                have hw_iff : w ∈ D₂ ↔ w ∈ D' := by simp [D₂, hwu, hwv]
                by_cases hwD' : w ∈ D'
                · -- Both `{u, w}` and `{v, w}` are `0` in `s'`!
                  have hvw' : activeInd s' D' v w = 0 := by
                    simp [activeInd, active, hvD', hwD']
                  have huw' : activeInd s' D' u w = 0 := by
                    have hna : ¬active s' D' u w := by
                      intro hact'
                      by_cases huD' : u ∈ D'
                      · exact hact'.1 ⟨huD', hwD'⟩
                      · have hlt := hact'.2.2 hwD'
                        rw [hother_bar w hw] at hlt
                        exact hex_w ⟨w, 𝒞.mpr                ⟨hwv, hwD'⟩, hlt⟩
                    simp [activeInd, hna]
                  have hnn1 := activeInd_nonneg s D₂ u w
                  have hnn2 := activeInd_nonneg s D₂ v w
                  linarith
                · -- `w ∉ D'` (so `w ∉ D₂`)
                  have hwD₂ : w ∉ D₂ := fun h => hwD' (hw_iff.mp h)
                  have hvw_before : activeInd s D₂ v w = 1 := by
                    have ha : active s D₂ v w :=
                      ⟨fun h => hvD₂ h.1, fun h => (hvD₂ h).elim, fun h => (hwD₂ h).elim⟩
                    simp [activeInd, ha]
                  by_cases htop_lt : top s w < barrier s u
                  · have huw_before : activeInd s D₂ u w = 1 := by
                      have ha : active s D₂ u w :=
                        ⟨fun h => hwD₂ h.2, fun _ => htop_lt, fun h => (hwD₂ h).elim⟩
                      simp [activeInd, ha]
                    have hle1 := activeInd_le_one s' D' u w
                    have hle2 := activeInd_le_one s' D' v w
                    linarith
                  · -- `barrier s u ≤ top s w`, and `d < barrier s u`, so `active s' D' v w` is FALSE!
                    have hvw'_0 : activeInd s' D' v w = 0 := by
                      have hna : ¬active s' D' v w := by
                        intro hact'
                        have hlt := hact'.2.1 hvD'
                        rw [hother_top w hw, hbar'_v] at hlt
                        have hd_lt_bu : (d : WithTop (Fin n)) < barrier s u := by
                          rw [← hbar'_u]
                          exact lt_of_lt_of_le (d_lt_top_src' hstep) top_le_barrier
                        exact not_lt_of_ge (le_trans (le_of_lt hd_lt_bu) (not_lt.mp htop_lt)) hlt
                      simp [activeInd, hna]
                    have hle1 := activeInd_le_one s' D' u w
                    have hnn1 := activeInd_nonneg s D₂ u w
                    linarith)
            have huv'0 : activeInd s' D' u v = 0 := by
              have hna : ¬active s' D' u v := by
                intro hact'
                by_cases huD' : u ∈ D'
                · exact hact'.1 ⟨huD', hvD'⟩
                · have hlt := hact'.2.2 hvD'
                  rw [hbar'_v] at hlt
                  exact not_lt_of_gt (d_lt_top_src' hstep) hlt
              simp [activeInd, hna]
            have huv_nn := activeInd_nonneg s D₂ u v
            linarith
          unfold score2; linarith
      · -- Subcase 4.1b: `(stack s v).Nonempty`, take `D := D'`!
        have hsv_ne : (stack s v).Nonempty := 𝒰.mpr                            hsv_emp
        have hD : Admissible a s D' := by
          refine ⟨hD'.1, ?_, ?_⟩
          · intro w hw hmd
            by_cases hwv : w = v
            · subst hwv; exact hvD'
            · by_cases hwu : w = u
              · subst hwu; exact hD'.2.1 u hu_wp (by unfold mustDead; rwa [hdd_u])
              · have hw_er := 𝒞.mpr                ⟨hwv, 𝒞.mpr                ⟨hwu, hw⟩⟩
                exact hD'.2.1 w hw (by unfold mustDead; rwa [hother_dd w hw_er])
          · intro w hw
            by_cases hwv : w = v
            · subst hwv; exact hsv_ne
            · by_cases hwu : w = u
              · subst hwu; exact hsu_ne
              · have hw_er := 𝒞.mpr                ⟨hwv, 𝒞.mpr                ⟨hwu, hD'.1 hw⟩⟩
                rw [← hother_st w hw_er]; exact hD'.2.2 w hw
        refine ⟨D', hD, ?_⟩
        have hempty : emptyCount a s' - emptyCount a s = 0 := by
          rw [emptyCount_congr_two hu_wp hv_wp huv hother_st]
          simp [hsu_ne_emp, hsu'_ne_emp, hsv_emp, hsv'_ne_emp]
        have hbar_lt_v : barrier s' v < barrier s v := by
          rw [hbar'_v]
          exact lt_of_lt_of_le (d_lt_top_dst hstep) top_le_barrier
        have hpen_le : pen a s D' ≤ pen a s' D' := by
          apply pen_le_of_subset hret_eq
          rintro i _ ⟨w, hwD', hwlt⟩
          by_cases hwv : w = v
          · subst hwv; exact ⟨v, hvD', lt_trans hwlt hbar_lt_v⟩
          · by_cases hwu : w = u
            · subst hwu; exact ⟨u, hwD', by rwa [← hbar'_u]⟩
            · have hw_er := 𝒞.mpr                ⟨hwv, 𝒞.mpr                ⟨hwu, hD'.1 hwD'⟩⟩
              exact ⟨w, hwD', by rwa [← hother_bar w hw_er]⟩
        have hact_diff : act2 a s' D' - act2 a s D' ≤
            2 * (activeInd s' D' u v - activeInd s D' u v) := by
          apply act2_diff_two hu_wp hv_wp huv
          · intro x hx y hy _
            apply activeInd_eq_of_iff
            simp only [active, hother_top x hx, hother_top y hy, hother_bar x hx, hother_bar y hy]
          · intro w hw
            have h1 : activeInd s' D' u w ≤ activeInd s D' u w := by
              apply activeInd_le_of_imp; intro hact'
              refine ⟨hact'.1, fun huD => ?_, fun hwD => ?_⟩
              · have hlt := hact'.2.1 huD; rwa [hother_top w hw, hbar'_u] at hlt
              · have hlt := hact'.2.2 hwD; rw [hother_bar w hw] at hlt
                rw [d_eq_top_src hstep]; exact lt_trans (d_lt_top_src' hstep) hlt
            have h2 : activeInd s' D' v w ≤ activeInd s D' v w := by
              apply activeInd_le_of_imp; intro hact'
              refine ⟨hact'.1, fun hvD => ?_, fun hwD => (hact'.1 ⟨hvD', hwD⟩).elim⟩
              have hlt := hact'.2.1 hvD; rw [hother_top w hw] at hlt
              exact lt_trans hlt hbar_lt_v
            linarith
        have hexc_eq := exc_congr_two hu_wp hv_wp huv hother_st (D := D') (D' := D')
          (fun _ _ => Iff.rfl)
        simp only [hvD', ↓reduceIte, add_zero] at hexc_eq
        by_cases huD' : u ∈ D'
        · simp only [huD', ↓reduceIte, sub_self] at hexc_eq
          have huv'0 : activeInd s' D' u v = 0 := by simp [activeInd, active, huD', hvD']
          have huv0 : activeInd s D' u v = 0 := by simp [activeInd, active, huD', hvD']
          unfold score2; linarith
        · simp only [huD', ↓reduceIte] at hexc_eq
          have hexc_m1 : exc a s' D' - exc a s D' = -1 := by omega
          have huv'0 : activeInd s' D' u v = 0 := by
            have hna : ¬active s' D' u v := fun hact' =>
              not_lt_of_gt (d_lt_top_src' hstep) (hbar'_v ▸ hact'.2.2 hvD')
            simp [activeInd, hna]
          have huv1 : activeInd s D' u v = 1 := by
            have ha : active s D' u v :=
              ⟨fun h => huD' h.1, fun h => (huD' h).elim, fun _ => by
                rw [d_eq_top_src hstep]
                exact lt_of_lt_of_le (d_lt_top_dst hstep) top_le_barrier⟩
            simp [activeInd, ha]
          unfold score2; linarith
    · -- CASE 4.2: `stack s' u = ∅` (so `stack s u = {d}`!)
      rw [𝒴                               ] at hsu'_ne
      have hsu_eq : stack s u = {d} := by
        ext i
        simp only [𝒲                   ]
        constructor
        · intro hi
          by_contra hid
          have : i ∈ stack s' u := by rw [stack_src hstep]; exact 𝒞.mpr                ⟨hid, hi⟩
          simp [hsu'_ne] at this
        · rintro rfl; exact d_mem_stack_src i
      have huD' : u ∉ D' := fun h => by
        have := hD'.2.2 u h; simp [hsu'_ne] at this
      have hmd_u_false : ¬mustDead s u := by
        rintro ⟨i, hi⟩
        rw [mem_deadDisks_iff] at hi
        have hid : i = d := 𝒲.mp                    (hsu_eq ▸ mem_stack_iff.mpr hi.1)
        subst hid; omega
      by_cases hsv_emp : stack s v = ∅
      · -- Subcase 4.2a: `stack s v = ∅` (PURE SWAP OF `u` AND `v`!)
        have hsv'_eq : stack s' v = {d} := by rw [stack_dst hstep, hsv_emp]; simp
        let σ : Equiv.Perm (Fin p) := Equiv.swap u v
        have hσ_wp : ∀ w, w ∈ workPegs a ↔ σ w ∈ workPegs a := fun w => by
          simp only [mem_workPegs_iff, σ]
          by_cases hwu : w = u
          · rw [hwu, Equiv.swap_apply_left]; exact ⟨fun _ => hb_ne_a, fun _ => hu_ne_a⟩
          · by_cases hwv : w = v
            · rw [hwv, Equiv.swap_apply_right]; exact ⟨fun _ => hu_ne_a, fun _ => hb_ne_a⟩
            · simp [Equiv.swap_apply_of_ne_of_ne hwu hwv]
        have hσ_stack : ∀ w ∈ workPegs a, stack s' (σ w) = stack s w := fun w hw => by
          by_cases hwu : w = u
          · rw [hwu, Equiv.swap_apply_left, hsv'_eq, hsu_eq]
          · by_cases hwv : w = v
            · rw [hwv, Equiv.swap_apply_right, hsu'_ne, hsv_emp]
            · simp only [σ, Equiv.swap_apply_of_ne_of_ne hwu hwv]
              exact hother_st w (𝒞.mpr                ⟨hwv, 𝒞.mpr                ⟨hwu, hw⟩⟩)
        have hσ_top : ∀ w ∈ workPegs a, top s' (σ w) = top s w := fun w hw => by
          simp [top, hσ_stack w hw]
        have hσ_bar : ∀ w ∈ workPegs a, barrier s' (σ w) = barrier s w := fun w hw => by
          by_cases hwu : w = u
          · rw [hwu, Equiv.swap_apply_left]
            have hbu : barrier s u = (d : WithTop (Fin n)) := by
              obtain ⟨i, hi, hbi⟩ := barrier_mem_stack hsu_ne
              have : i = d := 𝒲.mp                    (hsu_eq ▸ hi)
              subst this; exact hbi
            have hbv' : barrier s' v = (d : WithTop (Fin n)) := by
              obtain ⟨i, hi, hbi⟩ := barrier_mem_stack hsv'_ne
              have : i = d := 𝒲.mp                    (hsv'_eq ▸ hi)
              subst this; exact hbi
            rw [hbu, hbv']
          · by_cases hwv : w = v
            · rw [hwv, Equiv.swap_apply_right,
                barrier_eq_top_of_empty hsu'_ne, barrier_eq_top_of_empty hsv_emp]
            · simp only [σ, Equiv.swap_apply_of_ne_of_ne hwu hwv]
              exact hother_bar w (𝒞.mpr                ⟨hwv, 𝒞.mpr                ⟨hwu, hw⟩⟩)
        let D := D'.image σ
        have hmem_D : ∀ w, w ∈ D ↔ σ w ∈ D' := fun w => by
          simp only [D, 𝓚               ]
          constructor
          · rintro ⟨z, hz, rfl⟩; simpa [σ] using hz
          · intro h; exact ⟨σ w, h, by simp [σ]⟩
        have hD : Admissible a s D := by
          refine ⟨?_, ?_, ?_⟩
          · intro w hw
            rw [hmem_D] at hw
            exact (hσ_wp w).mpr (hD'.1 hw)
          · intro w hw hmd
            rw [hmem_D]
            by_cases hwu : w = u
            · subst hwu; exact (hmd_u_false hmd).elim
            · by_cases hwv : w = v
              · subst hwv; obtain ⟨i, hi⟩ := hmd
                have : i ∈ stack s v := (𝒥.mp                 hi).1
                simp [hsv_emp] at this
              · have hw_er := 𝒞.mpr                ⟨hwv, 𝒞.mpr                ⟨hwu, hw⟩⟩
                rw [show σ w = w from Equiv.swap_apply_of_ne_of_ne hwu hwv]
                exact hD'.2.1 w hw (by unfold mustDead; rwa [hother_dd w hw_er])
          · intro w hw
            have hw' := (hmem_D w).mp hw
            have hwwp := (hσ_wp w).mpr (hD'.1 hw')
            rw [← hσ_stack w hwwp]
            exact hD'.2.2 (σ w) hw'
        refine ⟨D, hD, ?_⟩
        have hempty : emptyCount a s' - emptyCount a s = 0 := by
          rw [emptyCount_congr_two hu_wp hv_wp huv hother_st]
          simp [hsu_eq, hsu'_ne, hsv_emp, hsv'_eq]
        have hexc : exc a s' D' - exc a s D = 0 := by
          rw [exc_congr_two hu_wp hv_wp huv hother_st
            (fun w hw => by
              have hwv := 𝒜                      hw
              have hwu := 𝒜                      (𝒢                       hw)
              rw [hmem_D, Equiv.swap_apply_of_ne_of_ne hwu hwv])]
          simp [hsu_eq, hsu'_ne, hsv_emp, hsv'_eq]
        have hpen : pen a s D ≤ pen a s' D' := by
          apply pen_le_of_subset hret_eq
          rintro i _ ⟨w, hwD', hwlt⟩
          refine ⟨σ w, (hmem_D (σ w)).mpr (by simpa [σ] using hwD'), ?_⟩
          have hσw_wp : σ w ∈ workPegs a := (hσ_wp (σ w)).mpr (by simpa [σ] using hD'.1 hwD')
          have hbar_eq := hσ_bar (σ w) hσw_wp
          simp only [σ, Equiv.swap_apply_self] at hbar_eq
          rwa [← hbar_eq]
        have hact : act2 a s' D' = act2 a s D := by
          unfold act2
          symm
          refine 𝓱                σ (fun w => hσ_wp w) fun x hx => ?_
          refine 𝓱                σ (fun y => ?_) fun y hy => ?_
          · simp only [𝒞               , ne_eq, ← hσ_wp]
            exact and_congr (not_congr σ.injective.eq_iff.symm) Iff.rfl
          · have hy' : y ∈ workPegs a := 𝒢                       hy
            symm
            apply activeInd_eq_of_iff
            simp only [active, hmem_D x, hmem_D y, hσ_top x hx, hσ_top y hy',
              hσ_bar x hx, hσ_bar y hy']
        unfold score2; linarith
      · -- `(stack s v).Nonempty`! Take `D := D'`!
        have hsv_ne : (stack s v).Nonempty := 𝒰.mpr                            hsv_emp
        have hempty : emptyCount a s' - emptyCount a s = 1 := by
          rw [emptyCount_congr_two hu_wp hv_wp huv hother_st]
          simp [hsu_eq, hsu'_ne, hsv_emp, hsv'_ne_emp]
        have hD : Admissible a s D' := by
          refine ⟨hD'.1, ?_, ?_⟩
          · intro w hw hmd
            by_cases hwu : w = u
            · subst hwu; exact (hmd_u_false hmd).elim
            · by_cases hwv : w = v
              · subst hwv
                apply hD'.2.1 v hv_wp
                obtain ⟨i, hi⟩ := hmd
                refine ⟨i, ?_⟩
                rw [mem_deadDisks_iff] at hi ⊢
                have hid : i ≠ d := fun h => hstep.1 (h ▸ hi.1.symm)
                rw [hstep.2.1, hstep.2.2.1, 𝒦                     hid, 𝒦                     hid]
                exact hi
              · have hw_er := 𝒞.mpr                ⟨hwv, 𝒞.mpr                ⟨hwu, hw⟩⟩
                exact hD'.2.1 w hw (by unfold mustDead; rwa [hother_dd w hw_er])
          · intro w hw
            have hwu : w ≠ u := fun h => huD' (h ▸ hw)
            by_cases hwv : w = v
            · subst hwv; exact hsv_ne
            · have hw_er := 𝒞.mpr                ⟨hwv, 𝒞.mpr                ⟨hwu, hD'.1 hw⟩⟩
              rw [← hother_st w hw_er]; exact hD'.2.2 w hw
        refine ⟨D', hD, ?_⟩
        by_cases hvD' : v ∈ D'
        · -- Subcase 4.2c: `v ∈ D'`
          have hexc : exc a s' D' - exc a s D' = 0 := by
            rw [exc_congr_two hu_wp hv_wp huv hother_st (fun _ _ => Iff.rfl)]
            simp [huD', hvD', hsu_eq, hsu'_ne]
          have hbar_le_v : barrier s' v ≤ barrier s v := barrier_dst'_le hstep hsv_ne
          have hpen : pen a s D' ≤ pen a s' D' := by
            apply pen_le_of_subset hret_eq
            rintro i _ ⟨w, hwD', hwlt⟩
            have hwu : w ≠ u := fun h => huD' (h ▸ hwD')
            by_cases hwv : w = v
            · subst hwv; exact ⟨v, hvD', lt_of_lt_of_le hwlt hbar_le_v⟩
            · have hw_er := 𝒞.mpr                ⟨hwv, 𝒞.mpr                ⟨hwu, hD'.1 hwD'⟩⟩
              exact ⟨w, hwD', by rwa [← hother_bar w hw_er]⟩
          have hact_diff : act2 a s' D' - act2 a s D' ≤
              2 * (activeInd s' D' u v - activeInd s D' u v) := by
            apply act2_diff_two hu_wp hv_wp huv
            · intro x hx y hy _
              apply activeInd_eq_of_iff
              simp only [active, hother_top x hx, hother_top y hy, hother_bar x hx, hother_bar y hy]
            · intro w hw
              have h1 : activeInd s' D' u w ≤ activeInd s D' u w := by
                apply activeInd_le_of_imp; intro hact'
                refine ⟨hact'.1, fun h => (huD' h).elim, fun hwD => ?_⟩
                exact (not_top_lt_barrier_of_empty hsu'_ne (hact'.2.2 hwD)).elim
              have h2 : activeInd s' D' v w ≤ activeInd s D' v w := by
                apply activeInd_le_of_imp; intro hact'
                refine ⟨hact'.1, fun hvD => ?_, fun hwD => (hact'.1 ⟨hvD', hwD⟩).elim⟩
                have hlt := hact'.2.1 hvD; rw [hother_top w hw] at hlt
                exact lt_of_lt_of_le hlt hbar_le_v
              linarith
          have huv'0 : activeInd s' D' u v = 0 := by
            have hna : ¬active s' D' u v := fun hact' =>
              not_top_lt_barrier_of_empty hsu'_ne (hact'.2.2 hvD')
            simp [activeInd, hna]
          have huv1 : activeInd s D' u v = 1 := by
            have ha : active s D' u v :=
              ⟨fun h => huD' h.1, fun h => (huD' h).elim, fun _ => by
                rw [d_eq_top_src hstep]
                exact lt_of_lt_of_le (d_lt_top_dst hstep) top_le_barrier⟩
            simp [activeInd, ha]
          unfold score2; linarith
        · -- Subcase 4.2b: `v ∉ D'`
          have hexc : exc a s' D' - exc a s D' = 1 := by
            rw [exc_congr_two hu_wp hv_wp huv hother_st (fun _ _ => Iff.rfl)]
            simp only [huD', hvD', ↓reduceIte, hsu_eq, hsu'_ne, 𝔐                    ,
              𝓘                , Nat.sub_self, 𝓭           , 𝓗            , zero_add]
            have h1 : 1 ≤ (stack s v).card := 𝓓.mpr                  hsv_ne
            omega
          have hpen : pen a s D' ≤ pen a s' D' := by
            apply pen_le_of_subset hret_eq
            rintro i _ ⟨w, hwD', hwlt⟩
            have hwu : w ≠ u := fun h => huD' (h ▸ hwD')
            have hwv : w ≠ v := fun h => hvD' (h ▸ hwD')
            have hw_er := 𝒞.mpr                ⟨hwv, 𝒞.mpr                ⟨hwu, hD'.1 hwD'⟩⟩
            exact ⟨w, hwD', by rwa [← hother_bar w hw_er]⟩
          have hact_diff : act2 a s' D' - act2 a s D' ≤
              2 * (activeInd s' D' u v - activeInd s D' u v) := by
            apply act2_diff_two hu_wp hv_wp huv
            · intro x hx y hy _
              apply activeInd_eq_of_iff
              simp only [active, hother_top x hx, hother_top y hy, hother_bar x hx, hother_bar y hy]
            · intro w hw
              by_cases hwD' : w ∈ D'
              · -- `activeInd s' u w = 0`, `activeInd s' v w = [d < bar w] = activeInd s u w`!
                have huw'0 : activeInd s' D' u w = 0 := by
                  have hna : ¬active s' D' u w := fun hact' =>
                    not_top_lt_barrier_of_empty hsu'_ne (hact'.2.2 hwD')
                  simp [activeInd, hna]
                have hvw'_eq_uw : activeInd s' D' v w = activeInd s D' u w := by
                  apply activeInd_eq_of_iff
                  simp only [active, huD', hvD', hwD', false_and, not_false_eq_true,
                    false_implies, true_and, forall_const, hother_bar w hw]
                  rw [d_eq_top_dst' hstep, d_eq_top_src hstep]
                have hnn := activeInd_nonneg s D' v w
                linarith
              · -- `w ∉ D'`: all 4 indicators are `1`!
                have h1 : active s D' u w :=
                  ⟨fun h => huD' h.1, fun h => (huD' h).elim, fun h => (hwD' h).elim⟩
                have h2 : active s D' v w :=
                  ⟨fun h => hvD' h.1, fun h => (hvD' h).elim, fun h => (hwD' h).elim⟩
                have hle1 := activeInd_le_one s' D' u w
                have hle2 := activeInd_le_one s' D' v w
                have h1' : activeInd s D' u w = 1 := by simp [activeInd, h1]
                have h2' : activeInd s D' v w = 1 := by simp [activeInd, h2]
                linarith
          have huv'1 : activeInd s' D' u v = 1 := by
            have ha : active s' D' u v :=
              ⟨fun h => huD' h.1, fun h => (huD' h).elim, fun h => (hvD' h).elim⟩
            simp [activeInd, ha]
          have huv1 : activeInd s D' u v = 1 := by
            have ha : active s D' u v :=
              ⟨fun h => huD' h.1, fun h => (huD' h).elim, fun h => (hvD' h).elim⟩
            simp [activeInd, ha]
          unfold score2; linarith)

private theorem phi2_step_mono {a : Fin p} {s s' : ExecState n p} {d : Fin n} {b : Fin p}
    (hinv : ExecInv a s) (hinv' : ExecInv a s') (hstep : ExecStep s s' d b) :
    phi2 a s' + 2 * (started s').card ≤ phi2 a s + 2 * (started s).card := by
  classical
  by_cases hfresh_d : s.cnt d = 0
  · have hst_card : (started s').card = (started s).card + 1 := by
      have heq : started s' = insert d (started s) := by
        ext i
        simp only [mem_started_iff, 𝒳                , hstep.2.2.1]
        by_cases hid : i = d
        · subst hid; simp
        · simp [hid]
      have hnot : d ∉ started s := by simp [mem_started_iff, hfresh_d]
      rw [heq, 𝓁                            hnot]
    have hphi := phi2_step_fresh hinv hinv' hstep hfresh_d
    have hcast : ((started s').card : ℤ) = (started s).card + 1 := by exact_mod_cast hst_card
    linarith
  · have hpos_cnt : 0 < s.cnt d := by omega
    have hst_eq : started s' = started s := by
      ext i
      simp only [mem_started_iff, hstep.2.2.1]
      by_cases hid : i = d
      · subst hid; simp [hpos_cnt]
      · simp [𝒦                     hid]
    rw [hst_eq]
    have hphi : phi2 a s' ≤ phi2 a s := by
      by_cases hsd : s.pos d = a
      · exact phi2_step_from_a hinv hinv' hstep hpos_cnt hsd
      · by_cases hba : b = a
        · subst hba; exact phi2_step_to_a hinv hinv' hstep hpos_cnt
        · exact phi2_step_internal hinv hinv' hstep hpos_cnt hsd hba
    linarith

private theorem phi2_init (a : Fin p) :
    phi2 a (⟨fun _ : Fin n => a, fun _ => 0⟩ : ExecState n p) = (p : ℤ) * ((p : ℤ) - 1) := by
  classical
  let s0 : ExecState n p := ⟨fun _ => a, fun _ => 0⟩
  have hret0 : ret0 a s0 = ∅ := by ext i; simp [mem_ret0_iff, s0]
  have hst_emp : ∀ u ∈ workPegs a, stack s0 u = ∅ := fun u hu => by
    ext i; simp only [mem_stack_iff, 𝒵                  , iff_false, s0]
    exact (mem_workPegs_iff.mp hu).symm
  have hadm_eq : admSets a s0 = {∅} := by
    ext D
    simp only [admSets, 𝒥                , 𝓏                  , 𝒲                   ]
    constructor
    · rintro ⟨hsub, _, _, hne⟩
      by_contra hDne
      obtain ⟨u, hu⟩ := 𝒰.mpr                            hDne
      have h1 := hne u hu
      rw [hst_emp u (hsub hu)] at h1
      exact 𝔀                         h1
    · rintro rfl
      refine ⟨𝓮                   _, 𝓮                   _, ?_, ?_⟩
      · intro u hu ⟨i, hi⟩
        have : i ∈ stack s0 u := (𝒥.mp                 hi).1
        rw [hst_emp u hu] at this; exact (𝒵                   i this).elim
      · intro u hu; exact (𝒵                   u hu).elim
  have hwp_card : (workPegs a).card = p - 1 := by
    simp [workPegs]
  have hsc0 : score2 a s0 ∅ = (p : ℤ) * ((p : ℤ) - 1) := by
    have he : emptyCount a s0 = ((p - 1 : ℕ) : ℤ) := by
      unfold emptyCount
      have hf : (workPegs a).filter (fun u => stack s0 u = ∅) = workPegs a :=
        𝔊                         fun u hu => hst_emp u hu
      rw [hf, hwp_card]
    have hact : act2 a s0 ∅ = ((p - 1 : ℕ) : ℤ) * ((p - 2 : ℕ) : ℤ) := by
      unfold act2
      have hterm : ∀ u ∈ workPegs a, ∀ v ∈ (workPegs a).erase u, activeInd s0 ∅ u v = 1 :=
        fun _ _ _ _ => by simp [activeInd, active]
      calc
        ∑ u ∈ workPegs a, ∑ v ∈ (workPegs a).erase u, activeInd s0 ∅ u v
            = ∑ u ∈ workPegs a, ∑ _v ∈ (workPegs a).erase u, (1 : ℤ) :=
              𝒯                rfl fun u hu => 𝒯                rfl fun v hv => hterm u hu v hv
        _ = ∑ u ∈ workPegs a, (((workPegs a).erase u).card : ℤ) := by simp
        _ = ∑ _u ∈ workPegs a, ((p - 2 : ℕ) : ℤ) := by
              refine 𝒯                rfl fun u hu => ?_
              rw [𝓩                        hu, hwp_card, Nat.sub_sub]
        _ = ((p - 1 : ℕ) : ℤ) * ((p - 2 : ℕ) : ℤ) := by simp [hwp_card]
    have hexc : exc a s0 ∅ = 0 := by
      unfold exc; apply 𝓯                 ; intro u hu
      rw [𝓾                 ] at hu
      simp [hst_emp u hu]
    have hpen : pen a s0 ∅ = 0 := by simp [pen, hret0]
    unfold score2
    rw [he, hact, hexc, hpen]
    have hp1 : 1 ≤ p := 𝓙                  (fun h => by subst h; exact Fin.elim0 a)
    rcases p with _ | _ | q
    · omega
    · simp
    · push_cast; ring
  have hno : ¬∃ i ∈ ret0 a s0, 3 ≤ s0.cnt i := by simp [hret0]
  have hphi_eq : phi2 a s0 = max 0 ((admSets a s0).sup' (admSets_nonempty a s0) (score2 a s0)) := by
    unfold phi2; rw [if_neg hno]
  rw [hphi_eq]
  have hsup : (admSets a s0).sup' (admSets_nonempty a s0) (score2 a s0) = score2 a s0 ∅ := by
    simp [hadm_eq]
  rw [hsup, hsc0]
  have hp1 : (1 : ℤ) ≤ p := by
    have : 1 ≤ p := 𝓙                  (fun h => by subst h; exact Fin.elim0 a)
    exact_mod_cast this
  exact max_eq_right (mul_nonneg (by linarith) (by linarith))

private theorem recorded_exec_potential {a : Fin p} {x y : Fin n → Fin p} {h : Fin n → List (Fin p)}
    (rec : Recorded x y h) (s : ExecState n p) (hspos : s.pos = x)
    (hinv : ExecInv a s) (hle3 : ∀ i, s.cnt i + (h i).length ≤ 3) :
    ∃ s_end : ExecState n p,
      s_end.pos = y ∧ ExecInv a s_end ∧
      phi2 a s_end + 2 * (started s_end).card ≤ phi2 a s + 2 * (started s).card := by
  classical
  induction rec generalizing s with
  | nil x =>
    exact ⟨s, hspos, hinv, le_rfl⟩
  | @cons x y d b h hdb hclear tail ih =>
    subst hspos
    let s1 : ExecState n p := ⟨𝒬               s.pos d b, 𝒬               s.cnt d (s.cnt d + 1)⟩
    have hstep : ExecStep s s1 d b := ⟨hdb, rfl, rfl, hclear⟩
    have hle3_1 : ∀ i, s1.cnt i + (h i).length ≤ 3 := by
      intro i
      have hi := hle3 i
      dsimp [s1]
      by_cases hid : i = d
      · subst hid; simp only [𝒩                   , 𝓴               ] at hi ⊢; omega
      · simp only [𝒦                     hid] at hi ⊢; exact hi
    have hinv1 : ExecInv a s1 := execInv_step hinv hstep (fun i => by have := hle3_1 i; omega)
    have hmono := phi2_step_mono hinv hinv1 hstep
    obtain ⟨s_end, hend_pos, hend_inv, hend_le⟩ := ih s1 rfl hinv1 hle3_1
    exact ⟨s_end, hend_pos, hend_inv, le_trans hend_le hmono⟩

private theorem off_start_le3_card {a : Fin p} {y : Fin n → Fin p} {h : Fin n → List (Fin p)}
    (rec : Recorded (fun _ : Fin n => a) y h)
    (hy : ∀ i, y i ≠ a) (hle3 : ∀ i, (h i).length ≤ 3) :
    n ≤ p.choose 2 := by
  classical
  let s0 : ExecState n p := ⟨fun _ => a, fun _ => 0⟩
  obtain ⟨s_end, hend_pos, hend_inv, hend_le⟩ :=
    recorded_exec_potential rec s0 rfl (execInv_init a) (fun i => by simpa [s0] using hle3 i)
  have hst0 : (started s0).card = 0 := by
    have : started s0 = ∅ := by ext i; simp [mem_started_iff, s0]
    simp [this]
  have hst_end : (started s_end).card = n := by
    have : started s_end = 𝒱           := by
      ext i
      simp only [mem_started_iff, 𝓠              , iff_true]
      by_contra h0
      have hia := hend_inv.hfresh i (by omega)
      rw [hend_pos] at hia
      exact hy i hia
    simp [this]
  have hnn := phi2_nonneg a s_end
  have hinit := phi2_init (n := n) a
  rw [hst_end, hst0, hinit] at hend_le
  have h2n : 2 * n ≤ p * (p - 1) := by
    have hp1 : 1 ≤ p := 𝓙                  (fun h => by subst h; exact Fin.elim0 a)
    have hmul : ((p * (p - 1) : ℕ) : ℤ) = (p : ℤ) * ((p : ℤ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_one]
    simp only [𝓗            , mul_zero, add_zero] at hend_le
    have h2 : (2 * (n : ℤ)) ≤ (p : ℤ) * ((p : ℤ) - 1) := by linarith
    rw [← hmul] at h2
    exact_mod_cast h2
  have hch : 2 * p.choose 2 = p * (p - 1) := by
    rw [𝓐                   ]
    have hdvd : 2 ∣ p * (p - 1) := 𝓊                      p |>.two_dvd
    exact 𝓖                   hdvd
  omega

end Potential

/-! ### Section 4: Restricting/augmenting recordings and Regime 2 evacuation lower bound -/

private theorem Recorded.restrict {n k p : ℕ} {x y : Fin n → Fin p} {h : Fin n → List (Fin p)}
    (rec : Recorded x y h) (f : Fin k ↪o Fin n) :
    Recorded (x ∘ f) (y ∘ f) (h ∘ f) := by
  classical
  induction rec with
  | nil x => exact .nil (x ∘ f)
  | @cons x y d b h hdb hclear tail ih =>
    by_cases hex : ∃ j : Fin k, f j = d
    · obtain ⟨j, rfl⟩ := hex
      have hupd_x : 𝒬               x (f j) b ∘ f = 𝒬               (x ∘ f) j b := by
        ext e
        by_cases he : e = j
        · subst he; simp
        · have hfe : f e ≠ f j := fun h => he (f.injective h)
          simp [𝒽                , he, hfe]
      have hupd_h : 𝒬               h (f j) (b :: h (f j)) ∘ f =
          𝒬               (h ∘ f) j (b :: (h ∘ f) j) := by
        ext e
        by_cases he : e = j
        · subst he; simp
        · have hfe : f e ≠ f j := fun h => he (f.injective h)
          simp [𝒽                , he, hfe]
      rw [hupd_h]
      refine .cons hdb (fun e he => hclear (f e) (f.lt_iff_lt.mpr he)) ?_
      rwa [← hupd_x]
    · push Not at hex
      have hupd_x : 𝒬               x d b ∘ f = x ∘ f := by
        ext e; simp [hex e]
      have hupd_h : 𝒬               h d (b :: h d) ∘ f = h ∘ f := by
        ext e; simp [hex e]
      rw [hupd_h]
      rwa [← hupd_x]

private theorem Recorded.snoc_final_move {n p : ℕ} {x y : Fin n → Fin p} {h : Fin n → List (Fin p)}
    {a b : Fin p} (rec : Recorded x y h) (hab : a ≠ b) (hy : ∀ i, y i ≠ a ∧ y i ≠ b) :
    Recorded (Fin.snoc x a) (Fin.snoc y b) (Fin.snoc h [b]) := by
  classical
  induction rec with
  | nil x =>
    have hupd_pos : 𝒬               (Fin.snoc (α := fun _ => Fin p) x a) (Fin.last n) b =
        Fin.snoc (α := fun _ => Fin p) x b := by
      ext i
      induction i using Fin.lastCases with
      | last => simp
      | cast i => simp [Fin.castSucc_ne_last]
    have hupd_h : 𝒬               (fun _ : Fin (n + 1) => ([] : List (Fin p))) (Fin.last n) [b] =
        Fin.snoc (α := fun _ => List (Fin p)) (fun _ : Fin n => []) [b] := by
      ext i
      induction i using Fin.lastCases with
      | last => simp
      | cast i => simp [Fin.castSucc_ne_last]
    rw [← hupd_h]
    refine .cons (by simpa using hab.symm) (fun e he => ?_) ?_
    · induction e using Fin.lastCases with
      | last => exact (lt_irrefl _ he).elim
      | cast e => simpa using hy e
    · rw [hupd_pos]; exact .nil _
  | @cons x y d c h hdc hclear tail ih =>
    have hupd_x : 𝒬               (Fin.snoc (α := fun _ => Fin p) x a) d.castSucc c =
        Fin.snoc (α := fun _ => Fin p) (𝒬               x d c) a := by
      ext i
      induction i using Fin.lastCases with
      | last => simp [(Fin.castSucc_ne_last d).symm]
      | cast i =>
        by_cases hi : i = d
        · subst hi; simp
        · have hci : i.castSucc ≠ d.castSucc := fun h => hi (Fin.castSucc_injective n h)
          simp [hi, hci]
    have hupd_h : 𝒬               (Fin.snoc (α := fun _ => List (Fin p)) h [b]) d.castSucc
          (c :: Fin.snoc (α := fun _ => List (Fin p)) h [b] d.castSucc) =
        Fin.snoc (α := fun _ => List (Fin p)) (𝒬               h d (c :: h d)) [b] := by
      ext i
      induction i using Fin.lastCases with
      | last => simp [(Fin.castSucc_ne_last d).symm]
      | cast i =>
        by_cases hi : i = d
        · subst hi; simp
        · have hci : i.castSucc ≠ d.castSucc := fun h => hi (Fin.castSucc_injective n h)
          simp [hi, hci]
    rw [← hupd_h]
    refine .cons (by simpa using hdc) (fun e he => ?_) ?_
    · induction e using Fin.lastCases with
      | last => exact (not_lt_of_ge (Fin.le_last _) he).elim
      | cast e => simpa using hclear e (by simpa using he)
    · rw [hupd_x]; exact ih hy

private theorem evacuation_regime2_lower {n p m : ℕ} {a b : Fin p} (hp : 3 ≤ p) (hab : a ≠ b)
    (hev : Evacuates (n := n) a b m) :
    4 * n ≤ m + (p ^ 2 - 4) := by
  classical
  obtain ⟨y, path, hy⟩ := hev
  obtain ⟨h, rec, hlen⟩ := exists_recorded path
  let U : Finset (Fin n) := 𝒱.filter           fun i => (h i).length = 1
  let V : Finset (Fin n) := 𝒱.filter           fun i => (h i).length = 2
  let W : Finset (Fin n) := 𝒱.filter           fun i => (h i).length = 3
  let K : Finset (Fin n) := 𝒱.filter           fun i => (h i).length ≤ 3
  have hone (i : Fin n) (hi : i ∈ U) : h i = [y i] := by
    have hl := (𝒥.mp                 hi).2
    have he := rec.end_peg i
    cases hx : h i with
    | nil => simp [hx] at hl
    | cons u t =>
      have ht : t = [] := 𝓆.mp                       (by simpa [hx] using hl)
      subst t
      simp [hx, 𝓪            ] at he
      simp [he]
  have htwo (i : Fin n) (hi : i ∈ V) : ∃ c, h i = [c, y i] ∧ c ≠ a ∧ c ≠ y i := by
    have hl := (𝒥.mp                 hi).2
    have he := rec.end_peg i
    cases hx : h i with
    | nil => simp [hx] at hl
    | cons u t =>
      cases t with
      | nil => simp [hx] at hl
      | cons v w =>
        have hw : w = [] := 𝓆.mp                       (by simpa [hx] using hl)
        subst w
        simp [hx, 𝓪            ] at he
        subst v
        exact ⟨u, rfl, rec.first_peg i u [y i] hx, rec.second_ne_first i hx⟩
  have hpos (i : Fin n) : 0 < (h i).length := by
    by_contra! hzero
    have hz : h i = [] := 𝓆.mp                       (by omega)
    exact (hy i).1 (by simpa [hz] using (rec.end_peg i).symm)
  -- Bound 1: `U.card ≤ p - 2`
  have hi_one : 𝓷         y (U : Set (Fin n)) := by
    intro i hi j hj he
    have hne : ∀ {i j}, i ∈ U → j ∈ U → i < j → y i ≠ y j := by
      intro i j hi hj hij hxy
      have hpair := rec.pair_possible hij
      rw [hone i hi, hone j hj, ← hxy] at hpair
      exact pair_once_impossible hpair
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (hne hi hj hij he).elim
    · rfl
    · exact (hne hj hi hji he.symm).elim
  let pegs : Finset (Fin p) := (𝒱.erase           a).erase b
  have hU : U.card ≤ p - 2 := by
    have hsub : U.image y ⊆ pegs := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := 𝓚.mp                hx
      simpa [pegs] using And.intro (hy i).2 (hy i).1
    have hb : b ∈ (𝒱           : Finset (Fin p)).erase a := by simp [hab.symm]
    have hc : pegs.card = p - 2 := by simp [pegs, 𝓩                        hb]; omega
    rw [← 𝓦                          hi_one, ← hc]
    exact 𝒶                   hsub
  -- Bound 2: `V.card ≤ (p - 1).choose 2`
  let first (i : Fin n) := (h i).headD a
  let key (i : Fin n) : Finset (Fin p) := {first i, y i}
  have hfirst (i : Fin n) {c : Fin p} (hc : h i = [c, y i]) : first i = c := by simp [first, hc]
  have hi_two : 𝓷         key (V : Set (Fin n)) := by
    have hne : ∀ {i j}, i ∈ V → j ∈ V → i < j → key i ≠ key j := by
      intro i j hi hj hij he
      obtain ⟨c, hc, _, _⟩ := htwo i hi
      obtain ⟨d, hd, _, hdy⟩ := htwo j hj
      have hk : ({c, y i} : Finset (Fin p)) = {d, y j} := by
        simpa [key, hfirst i hc, hfirst j hd] using he
      have hd' : d = c ∨ d = y i := by
        have hm : d ∈ ({c, y i} : Finset (Fin p)) := by rw [hk]; simp
        simpa using hm
      have hj' : y j = c ∨ y j = y i := by
        have hm : y j ∈ ({c, y i} : Finset (Fin p)) := by rw [hk]; simp
        simpa using hm
      have hpair := rec.pair_possible hij
      rw [hc, hd] at hpair
      rcases hd' with hdc | hdi <;> rcases hj' with hjc | hji
      · exact hdy (hdc.trans hjc.symm)
      · rw [hdc, hji] at hpair; exact pair_twice_parallel_impossible hpair
      · rw [hdi, hjc] at hpair; exact pair_twice_opposite_impossible hpair
      · exact hdy (hdi.trans hji.symm)
    intro i hi j hj he
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (hne hi hj hij he).elim
    · rfl
    · exact (hne hj hi hji he.symm).elim
  have hV : V.card ≤ (p - 1).choose 2 := by
    let nonstart : Finset (Fin p) := 𝒱.erase           a
    have hsub : V.image key ⊆ nonstart.powersetCard 2 := by
      intro s hs
      obtain ⟨i, hi, rfl⟩ := 𝓚.mp                hs
      obtain ⟨c, hc, hca, hcy⟩ := htwo i hi
      simp only [key, hfirst i hc, 𝔃                      ]
      constructor
      · intro v hv
        rcases (show v = c ∨ v = y i by simpa using hv) with rfl | rfl
        · simp [nonstart, hca]
        · simp [nonstart, (hy i).1]
      · simp [hcy]
    have hc : (nonstart.powersetCard 2).card = (p - 1).choose 2 := by simp [nonstart]
    rw [← 𝓦                          hi_two, ← hc]
    exact 𝒶                   hsub
  -- Bound 3: `K.card ≤ p.choose 2 - 1` via `off_start_le3_card`!
  have hK : K.card + 1 ≤ p.choose 2 := by
    let f : Fin K.card ↪o Fin n := K.orderEmbOfFin rfl
    have hrecK : Recorded (fun _ : Fin K.card => a) (y ∘ f) (h ∘ f) := rec.restrict f
    have hrec_aug : Recorded (fun _ : Fin (K.card + 1) => a)
        (Fin.snoc (y ∘ f) b) (Fin.snoc (h ∘ f) [b]) := by
      have ha_snoc : Fin.snoc (fun _ : Fin K.card => a) a = (fun _ => a) := by
        ext i; induction i using Fin.lastCases <;> simp
      rw [← ha_snoc]
      exact hrecK.snoc_final_move hab (fun i => hy (f i))
    apply off_start_le3_card hrec_aug
    · intro i
      induction i using Fin.lastCases with
      | last => simpa using hab.symm
      | cast i => simpa using (hy (f i)).1
    · intro i
      induction i using Fin.lastCases with
      | last => simp
      | cast i =>
        have hmem : f i ∈ K := 𝓿                        K rfl i
        simpa using (𝒥.mp                 hmem).2
  -- Combine `|U| + |V| + |W| = |K|`
  have hK_eq : U.card + V.card + W.card = K.card := by
    have hdisj1 : Disjoint U V := 𝔎.mpr                      fun _ _ h1 h2 => by omega
    have hdisj2 : Disjoint (U ∪ V) W := 𝔍.mpr                    fun i hi hw => by
      simp only [𝓲               , 𝒥                , U, V, W] at hi hw
      omega
    have hunion : (U ∪ V) ∪ W = K := by
      ext i
      simp only [𝓲               , 𝒥                , 𝓠              , true_and, U, V, W, K]
      have := hpos i
      omega
    rw [← hunion, 𝓜                             hdisj2, 𝓜                             hdisj1]
  have hu : (∑ i : Fin n, if (h i).length = 1 then 1 else 0) = U.card := by
    simp [U, 𝓀               ]
  have hv : (∑ i : Fin n, if (h i).length = 2 then 1 else 0) = V.card := by
    simp [V, 𝓀               ]
  have hw : (∑ i : Fin n, if (h i).length = 3 then 1 else 0) = W.card := by
    simp [W, 𝓀               ]
  have hsum := 𝒿                 (s := 𝒱          ) fun i _ =>
    (show 4 ≤ (h i).length + 3 * (if (h i).length = 1 then 1 else 0) +
      2 * (if (h i).length = 2 then 1 else 0) +
      (if (h i).length = 3 then 1 else 0) by
      have hp' := hpos i
      split <;> split <;> split <;> omega)
  simp only [𝒷                     , ← 𝔁             , hlen, hu, hv, hw, 𝓽               ,
    𝔏               , Fintype.card_fin, nsmul_eq_mul] at hsum
  change n * 4 ≤ m + 3 * U.card + 2 * V.card + W.card at hsum
  have hchoose_sum : (p - 1).choose 2 + p.choose 2 = (p - 1) ^ 2 := by
    have h1 : 2 * (p - 1).choose 2 = (p - 1) * (p - 2) := by
      rw [𝓐                   ]
      exact 𝓖                   (𝓊                      (p - 1)).two_dvd
    have h2 : 2 * p.choose 2 = p * (p - 1) := by
      rw [𝓐                   ]
      exact 𝓖                   (𝓊                      p).two_dvd
    have hsq : (p - 1) * (p - 2) + p * (p - 1) = 2 * (p - 1) ^ 2 := by
      zify [show 1 ≤ p by omega, show 2 ≤ p by omega]; ring
    omega
  have hp_sq : p ^ 2 - 4 = 2 * (p - 2) + (p - 1) ^ 2 - 1 := by
    zify [show 2 ≤ p by omega, show 1 ≤ p by omega, show 4 ≤ p ^ 2 by nlinarith,
      show 1 ≤ 2 * (p - 2) + (p - 1) ^ 2 by nlinarith]; ring
  omega

private theorem transfer_regime2_lower {p n : ℕ} (hp : 3 ≤ p) :
    8 * (n + 1) + 1 ≤ optMoves p (n + 1) + 2 * p ^ 2 := by
  let a : Fin p := ⟨0, by omega⟩
  let b : Fin p := ⟨p - 1, by omega⟩
  let c : Fin p := ⟨1, by omega⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; simp [a, b] at this; omega
  have hac : a ≠ c := by intro h; have := congrArg Fin.val h; simp [a, c] at this
  have hbc : b ≠ c := by intro h; have := congrArg Fin.val h; simp [b, c] at this; omega
  let E : Set ℕ := {k | Evacuates (n := n) a b k}
  have hE : E.Nonempty := by
    obtain ⟨k, hk⟩ := three_peg_transfer n a c b hac hab hbc.symm
    exact ⟨k, ⟨fun _ => c, hk, fun _ => ⟨hac.symm, hbc.symm⟩⟩⟩
  have heq : optMoves p (n + 1) = 2 * sInf E + 1 := optMoves_eq_twice_evacuation p n hp
  have h := evacuation_regime2_lower hp hab (𝓛            hE)
  have hp4 : 4 ≤ p ^ 2 := by nlinarith
  omega

end OMA.Proof_wpc_frame_stewart_conjecture_R1_H1

theorem OMA.solution : OMA.R_wpc_frame_stewart_conjecture_R1.H1 := by
  intro p n hp hlo hhi
  have hn_pos : 0 < n := by
    have : 0 < p.choose 2 := by
      have := 𝓒                    2 (show 2 ≤ p by omega)
      norm_num [𝓶         ] at this
      omega
    omega
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn_pos) with ⟨n', rfl⟩
  rw [Nat.succ_eq_add_one] at hlo hhi ⊢
  have hup := OMA.Proof_wpc_frame_stewart_conjecture_R1_H1.fs_third_linear p (n' + 1)
    (by omega) (by omega) hhi
  have hlo' := OMA.Proof_wpc_frame_stewart_conjecture_R1_H1.transfer_regime2_lower (p := p) (n := n')
    (by omega)
  omega

