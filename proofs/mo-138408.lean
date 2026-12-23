import OMAStatements.S_mo_138408
import Mathlib

namespace MO138408P12
open OMA.S_mo_138408 Finset

theorem short_adj {α : Type*} {G : SimpleGraph α} {u v : α} (p : G.Walk u v)
    (hp : p.length = G.dist u v) {i j : ℕ} (hij : i < j) (hj : j ≤ p.length)
    (h : G.Adj (p.getVert i) (p.getVert j)) : j = i + 1 := by
  have := SimpleGraph.dist_le ((p.take i).append (SimpleGraph.Walk.cons h (p.drop j)))
  simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_length,
    SimpleGraph.Walk.length_cons, SimpleGraph.Walk.drop_length] at this
  omega

theorem short_eq {α : Type*} {G : SimpleGraph α} {u v : α} (p : G.Walk u v)
    (hp : p.length = G.dist u v) {i j : ℕ} (hij : i < j) (hj : j ≤ p.length)
    (h : p.getVert i = p.getVert j) : False := by
  have := SimpleGraph.dist_le ((p.take i).append ((p.drop j).copy h.symm rfl))
  simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_length,
    SimpleGraph.Walk.length_copy, SimpleGraph.Walk.drop_length] at this
  omega

theorem part1 (n : ℕ) (w : Fin n → ℕ) (k c : ℕ) (s t : V n) :
    (graph w k c).dist s t ≤ n.choose (n / 2) := by
  by_cases hr : (graph w k c).Reachable s t
  swap
  · rw [SimpleGraph.dist_eq_zero_of_not_reachable hr]; exact Nat.zero_le _
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  have hadj : ∀ i : Fin ((graph w k c).dist s t),
      (graph w k c).Adj (p.getVert i) (p.getVert (i + 1)) :=
    fun i => p.adj_getVert_succ (by omega)
  have hex : ∀ i : Fin ((graph w k c).dist s t), ∃ M, M ⊆ p.getVert i ∩ p.getVert (i + 1) ∧
      k ≤ weight w M ∧ ∀ M', M' ⊆ p.getVert i ∩ p.getVert (i + 1) → k ≤ weight w M' →
        M.card ≤ M'.card := by
    intro i
    obtain ⟨M, hM, hmin⟩ := Finset.exists_min_image
      (((p.getVert i ∩ p.getVert (i + 1)).powerset).filter (fun M => k ≤ weight w M))
      Finset.card ⟨p.getVert i ∩ p.getVert (i + 1), by
        simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨subset_rfl, (hadj i).2.2.2⟩⟩
    simp only [Finset.mem_filter, Finset.mem_powerset] at hM hmin
    exact ⟨M, hM.1, hM.2, fun M' h1 h2 => hmin M' ⟨h1, h2⟩⟩
  choose M hMsub hMk hMmin using hex
  have key : ∀ i j : Fin ((graph w k c).dist s t), (i : ℕ) < j → M i ≠ M j := by
    intro i j hlt hij
    have h1 : M i ⊆ p.getVert i := (hMsub i).trans inter_subset_left
    have h2 : M i ⊆ p.getVert (j + 1) := hij ▸ (hMsub j).trans inter_subset_right
    have hw : k ≤ weight w (p.getVert i ∩ p.getVert (j + 1)) :=
      (hMk i).trans (Finset.sum_le_sum_of_subset (subset_inter h1 h2))
    have hne' : p.getVert i ≠ p.getVert (j + 1) := fun h =>
      short_eq p hp (i := i) (j := j + 1) (by omega) (by omega) h
    have hA : (graph w k c).Adj (p.getVert i) (p.getVert (j + 1)) :=
      ⟨hne', (hadj i).2.1, (hadj j).2.2.1, hw⟩
    have := short_adj p hp (by omega) (by omega) hA
    omega
  have hinj : Function.Injective M := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact key i j h hij
    · exact key j i h hij.symm
  have hanti : IsAntichain (· ⊆ ·) (SetLike.coe (univ.image M)) := by
    intro a ha b hb hab hsub
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at ha hb
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, rfl⟩ := hb
    apply hab
    exact Finset.eq_of_subset_of_card_le hsub (hMmin j (M i) (hsub.trans (hMsub j)) (hMk i))
  have := hanti.sperner
  rw [card_image_of_injective _ hinj] at this
  simpa using this

/-- profile of a vertex relative to the buckets of t -/
def prof {n q : ℕ} (label : Fin n → Fin q) (t u : V n) :
    (b : Fin q × Bool) → Fin ((bucket label t b).card + 1) :=
  fun b => ⟨(u ∩ bucket label t b).card, Nat.lt_succ_of_le (card_le_card inter_subset_right)⟩

theorem fiber_true {n q : ℕ} (label : Fin n → Fin q) (t u : V n) (a : Fin q) (b1 : Bool) :
    (univ.filter fun x => (label x, decide (x ∈ t), decide (x ∈ u)) = (a, b1, true)) =
      (bucket label t (a, b1)).filter (· ∈ u) := by
  ext x
  simp [bucket]
  tauto

theorem fiber_false {n q : ℕ} (label : Fin n → Fin q) (t u : V n) (a : Fin q) (b1 : Bool) :
    (univ.filter fun x => (label x, decide (x ∈ t), decide (x ∈ u)) = (a, b1, false)) =
      (bucket label t (a, b1)).filter (fun x => ¬ x ∈ u) := by
  ext x
  simp [bucket]
  tauto

theorem fiber_card {n q : ℕ} (label : Fin n → Fin q) (t u u' : V n)
    (h : prof label t u = prof label t u') (cc : Fin q × Bool × Bool) :
    (univ.filter fun x => (label x, decide (x ∈ t), decide (x ∈ u')) = cc).card =
      (univ.filter fun x => (label x, decide (x ∈ t), decide (x ∈ u)) = cc).card := by
  obtain ⟨a, b1, b2⟩ := cc
  have hp := congrArg (fun f => ((f (a, b1)) : ℕ)) h
  simp only [prof] at hp
  have e1 := card_filter_add_card_filter_not (s := bucket label t (a, b1)) (· ∈ u)
  have e2 := card_filter_add_card_filter_not (s := bucket label t (a, b1)) (· ∈ u')
  have f1 : ((bucket label t (a, b1)).filter (· ∈ u)).card = (u ∩ bucket label t (a, b1)).card := by
    rw [filter_mem_eq_inter, inter_comm]
  have f2 : ((bucket label t (a, b1)).filter (· ∈ u')).card =
      (u' ∩ bucket label t (a, b1)).card := by
    rw [filter_mem_eq_inter, inter_comm]
  cases b2
  · rw [fiber_false, fiber_false]; omega
  · rw [fiber_true, fiber_true]; omega

theorem perm_of_prof {n q : ℕ} (label : Fin n → Fin q) (t u u' : V n)
    (h : prof label t u = prof label t u') :
    ∃ σ : Fin n ≃ Fin n, ∀ x, label (σ x) = label x ∧ (σ x ∈ t ↔ x ∈ t) ∧ (σ x ∈ u ↔ x ∈ u') := by
  classical
  let f : Fin n → Fin q × Bool × Bool := fun x => (label x, decide (x ∈ t), decide (x ∈ u'))
  let g : Fin n → Fin q × Bool × Bool := fun x => (label x, decide (x ∈ t), decide (x ∈ u))
  have hc : ∀ cc, Fintype.card {x // f x = cc} = Fintype.card {x // g x = cc} := by
    intro cc
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact fiber_card label t u u' h cc
  let e : ∀ cc, {x // f x = cc} ≃ {x // g x = cc} := fun cc => Fintype.equivOfCardEq (hc cc)
  refine ⟨Equiv.ofFiberEquiv e, fun x => ?_⟩
  have hm := Equiv.ofFiberEquiv_map e x
  simp only [f, g, Prod.mk.injEq, decide_eq_decide] at hm
  exact hm

def mapHom {n q : ℕ} (label : Fin n → Fin q) (value : Fin q → ℕ) (k c : ℕ) (σ : Fin n ≃ Fin n)
    (hσ : ∀ x, label (σ x) = label x) :
    graph (value ∘ label) k c →g graph (value ∘ label) k c where
  toFun S := S.map σ.toEmbedding
  map_rel' := by
    intro S T hST
    obtain ⟨h1, h2, h3, h4⟩ := hST
    have hw : ∀ X : V n, weight (value ∘ label) (X.map σ.toEmbedding) =
        weight (value ∘ label) X := by
      intro X
      unfold weight
      rw [Finset.sum_map]
      simp [hσ]
    refine ⟨fun h => h1 (Finset.map_injective _ h), ?_, ?_, ?_⟩
    · rw [hw]; exact h2
    · rw [hw]; exact h3
    · rw [← Finset.map_inter, hw]; exact h4

theorem part2a (n q : ℕ) (label : Fin n → Fin q) (value : Fin q → ℕ) (k c : ℕ) (s t : V n) :
    (graph (value ∘ label) k c).dist s t < profileBound label t := by
  have hpos : 0 < profileBound label t := Finset.prod_pos (fun _ _ => Nat.succ_pos _)
  by_cases hr : (graph (value ∘ label) k c).Reachable s t
  swap
  · rw [SimpleGraph.dist_eq_zero_of_not_reachable hr]; exact hpos
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  let F : Fin ((graph (value ∘ label) k c).dist s t + 1) → _ :=
    fun i => prof label t (p.getVert i)
  have key : ∀ i j : Fin ((graph (value ∘ label) k c).dist s t + 1), (i : ℕ) < j →
      F i ≠ F j := by
    intro i j hlt hij
    obtain ⟨σ, hσ⟩ := perm_of_prof label t (p.getVert i) (p.getVert j) hij
    let φ := mapHom label value k c σ (fun x => (hσ x).1)
    have hφu : φ (p.getVert j) = p.getVert i := by
      ext y
      change y ∈ (p.getVert j).map σ.toEmbedding ↔ _
      rw [Finset.mem_map_equiv]
      have := (hσ (σ.symm y)).2.2
      simp only [Equiv.apply_symm_apply] at this
      exact this.symm
    have hφt : φ t = t := by
      ext y
      change y ∈ t.map σ.toEmbedding ↔ _
      rw [Finset.mem_map_equiv]
      have := (hσ (σ.symm y)).2.1
      simp only [Equiv.apply_symm_apply] at this
      exact this.symm
    have := SimpleGraph.dist_le ((p.take i).append (((p.drop j).map φ).copy hφu hφt))
    simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_length,
      SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map,
      SimpleGraph.Walk.drop_length] at this
    have := j.isLt
    omega
  have hinj : Function.Injective F := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact key i j h hij
    · exact key j i h hij.symm
  have := Fintype.card_le_of_injective F hinj
  simp only [Fintype.card_fin, Fintype.card_pi] at this
  unfold profileBound
  omega

theorem part2b (n q : ℕ) (label : Fin n → Fin q) (t : V n) :
    profileBound label t ≤ (n + 1) ^ (2 * q) := by
  unfold profileBound
  calc ∏ b : Fin q × Bool, ((bucket label t b).card + 1)
      ≤ ∏ _b : Fin q × Bool, (n + 1) := by
        apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        intro b _
        have := card_le_univ (bucket label t b)
        simp only [Fintype.card_fin] at this
        omega
    _ = (n + 1) ^ (2 * q) := by
        simp [Finset.prod_const, Fintype.card_prod, mul_comm]

end MO138408P12
namespace MO138408P3
open OMA.S_mo_138408 Finset

def w8 : Fin 8 → ℕ := ![14, 12, 14, 8, 29, 9, 12, 6]

def enc (x : Finset (Fin 8)) : ℕ := ∑ i ∈ x, 2 ^ (i : ℕ)

def wN (m : ℕ) : ℕ := ∑ i : Fin 8, if m.testBit i then w8 i else 0

def tbl : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 5, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 5, 6, 0, 0, 4, 0, 3, 5, 4, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 3, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 6, 0, 0, 0, 0, 3, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 6, 7, 0, 0, 0, 0, 2, 0, 5, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 5, 6, 0, 0, 4, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 7, 0, 7, 0, 0, 2, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def RL : List ℕ := [7, 11, 13, 14, 17, 18, 20, 24, 35, 37, 38, 41, 43, 44, 45, 46, 48, 67, 69, 70, 73, 74, 76, 80, 97, 98, 100, 105, 106, 108, 131, 133, 134, 139, 141, 142, 144, 152, 163, 165, 166, 169, 170, 172, 176, 193, 195, 196, 198, 201, 202, 204, 225, 226, 228, 232]

def phiN (m : ℕ) : ℕ := tbl.getD m 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem encBits : ∀ x : Finset (Fin 8),
    enc x < 256 ∧ ∀ i : Fin 8, (enc x).testBit i = decide (i ∈ x) := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem inRL : ∀ a < 256, 31 ≤ wN a → wN a ≤ 45 → a ∈ RL := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem phiCheck : ∀ a ∈ RL, ∀ b ∈ RL, 31 ≤ wN (a &&& b) → phiN b ≤ phiN a + 1 := by
  decide

theorem weight_eq (x : Finset (Fin 8)) : weight w8 x = wN (enc x) := by
  unfold weight wN
  rw [← Finset.sum_ite_mem_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(encBits x).2 i]
  by_cases h : i ∈ x <;> simp [h]

theorem weight_inter (x y : Finset (Fin 8)) : weight w8 (x ∩ y) = wN (enc x &&& enc y) := by
  unfold weight wN
  rw [← Finset.sum_ite_mem_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.testBit_land, (encBits x).2 i, (encBits y).2 i]
  by_cases h : i ∈ x <;> by_cases h' : i ∈ y <;> simp [h, h']

def phi (x : Finset (Fin 8)) : ℕ := phiN (enc x)

theorem phi_adj {x y : Finset (Fin 8)} (h : (graph w8 31 45).Adj x y) : phi y ≤ phi x + 1 := by
  obtain ⟨_, hx, hy, hk⟩ := h
  have hxy : weight w8 (x ∩ y) ≤ weight w8 x := Finset.sum_le_sum_of_subset inter_subset_left
  have hyx : weight w8 (x ∩ y) ≤ weight w8 y := Finset.sum_le_sum_of_subset inter_subset_right
  have ha := inRL (enc x) (encBits x).1 (by rw [← weight_eq]; omega) (by rw [← weight_eq]; exact hx)
  have hb := inRL (enc y) (encBits y).1 (by rw [← weight_eq]; omega) (by rw [← weight_eq]; exact hy)
  exact phiCheck _ ha _ hb (by rw [← weight_inter]; exact hk)

theorem phi_walk {u v : Finset (Fin 8)} (p : (graph w8 31 45).Walk u v) :
    phi v ≤ phi u + p.length := by
  induction p with
  | nil => simp
  | cons h q ih =>
    have := phi_adj h
    simp only [SimpleGraph.Walk.length_cons]
    omega

def s0 : Finset (Fin 8) := {0, 1, 6}
def t0 : Finset (Fin 8) := {1, 2, 6}

theorem adjOf {x y : Finset (Fin 8)} (h1 : x ≠ y) (h2 : weight w8 x ≤ 45) (h3 : weight w8 y ≤ 45)
    (h4 : 31 ≤ weight w8 (x ∩ y)) : (graph w8 31 45).Adj x y := ⟨h1, h2, h3, h4⟩

def W8 : (graph w8 31 45).Walk s0 t0 :=
  .cons (v := {0, 1, 6, 7}) (adjOf (by decide) (by decide) (by decide) (by decide)) <|
  .cons (v := {0, 1, 3, 7}) (adjOf (by decide) (by decide) (by decide) (by decide)) <|
  .cons (v := {0, 1, 3, 5}) (adjOf (by decide) (by decide) (by decide) (by decide)) <|
  .cons (v := {0, 2, 3, 5}) (adjOf (by decide) (by decide) (by decide) (by decide)) <|
  .cons (v := {1, 2, 3, 5}) (adjOf (by decide) (by decide) (by decide) (by decide)) <|
  .cons (v := {1, 2, 3, 7}) (adjOf (by decide) (by decide) (by decide) (by decide)) <|
  .cons (v := {1, 2, 6, 7}) (adjOf (by decide) (by decide) (by decide) (by decide)) <|
  .cons (v := t0) (adjOf (by decide) (by decide) (by decide) (by decide)) .nil

theorem part3 : ∃ (w : Fin 8 → ℕ) (s t : V 8), (∀ i, 0 < w i) ∧
      (graph w 31 45).dist s t = 8 := by
  refine ⟨w8, s0, t0, by decide, le_antisymm ?_ ?_⟩
  · exact (SimpleGraph.dist_le W8).trans (by rfl)
  · obtain ⟨p, hp⟩ := (W8.reachable).exists_walk_length_eq_dist
    have h := phi_walk p
    have h0 : phi s0 = 0 := by decide
    have h8 : phi t0 = 8 := by decide
    omega

end MO138408P3

theorem OMA.solution : type_of% @OMA.S_mo_138408.main :=
  ⟨fun n w k c s t => MO138408P12.part1 n w k c s t,
    fun n q label value k c s t =>
      ⟨MO138408P12.part2a n q label value k c s t, MO138408P12.part2b n q label t⟩,
    MO138408P3.part3⟩
