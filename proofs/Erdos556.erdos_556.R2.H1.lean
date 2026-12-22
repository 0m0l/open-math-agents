import OMAReductions.R_Erdos556_erdos_556_R2
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic

-- Credit: @longvvy

/-!
Two-colour Ramsey number for cycles: for `n ≥ 4`, any 2-edge-colouring of `K_{2n-1}`
contains a monochromatic `C_n`. Proved via the base case `n = 4`, cycle-shortening
induction (`m = n + 1` even/odd and `m ≥ n + 2` via 2- and 3-chords), and Dirac's
theorem on the longest cycle in 2-connected subgraphs.
-/

namespace Erdos556Proof

open SimpleGraph
open scoped SimpleGraph BigOperators

-- Helper 1: cycleGraph m ⊑ G from an injective cyclic map Fin m → V
private lemma cycleGraph_of_fin {V : Type*} {G : SimpleGraph V} {m : ℕ} (hm : 2 ≤ m)
    (c : Fin m → V) (hinj : Function.Injective c)
    (hadj : ∀ i : Fin m, G.Adj (c i) (c ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph m ⊑ G := by
  refine ⟨⟨⟨c, ?_⟩, hinj⟩⟩
  intro i j hij
  rcases m with _ | _ | k
  · omega
  · omega
  rw [cycleGraph_adj] at hij
  have hnext : ∀ a : Fin (k + 2),
      (⟨(a.1 + 1) % (k + 2), Nat.mod_lt _ (by omega)⟩ : Fin (k + 2)) = a + 1 := by
    intro a
    ext
    simp [Fin.val_add]
  rcases hij with h | h
  · have hi : i = j + 1 := by
      calc i = (i - j) + j := (sub_add_cancel i j).symm
        _ = 1 + j := by rw [h]
        _ = j + 1 := add_comm 1 j
    rw [hi, ← hnext j]
    exact (hadj j).symm
  · have hj : j = i + 1 := by
      calc j = (j - i) + i := (sub_add_cancel j i).symm
        _ = 1 + i := by rw [h]
        _ = i + 1 := add_comm 1 i
    rw [hj, ← hnext i]
    exact hadj i

-- Helper 2: n = 4 base case on Fin 7
private lemma four_cycle_of_two_common {V : Type*} {G : SimpleGraph V}
    {u v x y : V} (huv : u ≠ v) (hxy : x ≠ y)
    (hux : G.Adj u x) (hvx : G.Adj v x) (huy : G.Adj u y) (hvy : G.Adj v y) :
    cycleGraph 4 ⊑ G := by
  let f : Fin 4 → V := ![u, x, v, y]
  have hux_ne : u ≠ x := G.ne_of_adj hux
  have huy_ne : u ≠ y := G.ne_of_adj huy
  have hvx_ne : v ≠ x := G.ne_of_adj hvx
  have hvy_ne : v ≠ y := G.ne_of_adj hvy
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
    | exact False.elim ((show ¬ (cycleGraph 4).Adj _ _ from by decide) hij)
    | simpa [f, adj_comm] using hux
    | simpa [f, adj_comm] using hvx
    | simpa [f, adj_comm] using huy
    | simpa [f, adj_comm] using hvy
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]

private lemma common_card_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hfree : ¬ cycleGraph 4 ⊑ G) {u v : V} (huv : u ≠ v) :
    (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  by_contra hxy
  rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hx hy
  exact hfree (four_cycle_of_two_common huv hxy hx.1 hx.2 hy.1 hy.2)

private lemma sum_deg_mul_pred_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ w : V, G.degree w * (G.degree w - 1) =
      ∑ u : V, ∑ v ∈ Finset.univ.erase u, (G.neighborFinset u ∩ G.neighborFinset v).card := by
  have h1 : ∀ w : V, G.degree w * (G.degree w - 1) =
      ∑ u : V, ∑ v ∈ Finset.univ.erase u, if G.Adj w u ∧ G.Adj w v then 1 else 0 := by
    intro w
    have hcard : G.degree w * (G.degree w - 1) =
        ∑ u ∈ G.neighborFinset w, ((G.neighborFinset w).erase u).card := by
      rw [← card_neighborFinset_eq_degree]
      have : ∑ u ∈ G.neighborFinset w, ((G.neighborFinset w).erase u).card =
          ∑ _u ∈ G.neighborFinset w, ((G.neighborFinset w).card - 1) := by
        refine Finset.sum_congr rfl fun u hu => ?_
        exact Finset.card_erase_of_mem hu
      rw [this, Finset.sum_const, smul_eq_mul]
    rw [hcard]
    trans ∑ u : V, if G.Adj w u then ((G.neighborFinset w).erase u).card else 0
    · rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext u
      simp [mem_neighborFinset]
    · refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hwu : G.Adj w u
      · rw [if_pos hwu, Finset.card_eq_sum_ones]
        trans ∑ v ∈ Finset.univ.erase u, if G.Adj w v then 1 else 0
        · rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext v
          simp [mem_neighborFinset, and_comm]
        · refine Finset.sum_congr rfl fun v _ => by simp [hwu]
      · rw [if_neg hwu]
        symm
        exact Finset.sum_eq_zero fun v _ => by simp [hwu]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext w
  simp [mem_neighborFinset, G.adj_comm]

private lemma no_c4_free_fin7_deg_ge_22 (G : SimpleGraph (Fin 7)) [DecidableRel G.Adj]
    (hsum : 22 ≤ ∑ w : Fin 7, G.degree w) (hfree : ¬ cycleGraph 4 ⊑ G) : False := by
  have hS : ∑ w : Fin 7, G.degree w * (G.degree w - 1) ≤ 42 := by
    rw [sum_deg_mul_pred_eq]
    calc ∑ u : Fin 7, ∑ v ∈ Finset.univ.erase u, (G.neighborFinset u ∩ G.neighborFinset v).card
        ≤ ∑ u : Fin 7, ∑ _v ∈ Finset.univ.erase u, 1 := by
          refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v hv => ?_
          exact common_card_le_one G hfree (Finset.ne_of_mem_erase hv).symm
      _ = 42 := by decide
  have hquad : ∀ d : ℕ, 6 * (d : ℤ) - 12 ≤ (d : ℤ) * ((d : ℤ) - 1) := by
    intro d
    nlinarith [sq_nonneg ((d : ℤ) - 3)]
  have hmul : ∀ d : ℕ, ((d * (d - 1) : ℕ) : ℤ) = (d : ℤ) * ((d : ℤ) - 1) := by
    intro d
    cases d with
    | zero => simp
    | succ k => push_cast; ring
  have h1 : (48 : ℤ) ≤ ∑ w : Fin 7, (G.degree w : ℤ) * ((G.degree w : ℤ) - 1) := by
    have hsumZ : (22 : ℤ) ≤ ∑ w : Fin 7, (G.degree w : ℤ) := by exact_mod_cast hsum
    have h7 : (84 : ℤ) = ∑ _w : Fin 7, (12 : ℤ) := by decide
    calc (48 : ℤ) ≤ 6 * (∑ w : Fin 7, (G.degree w : ℤ)) - 84 := by linarith
      _ = ∑ w : Fin 7, (6 * (G.degree w : ℤ) - 12) := by
          rw [h7, Finset.mul_sum, ← Finset.sum_sub_distrib]
      _ ≤ ∑ w : Fin 7, (G.degree w : ℤ) * ((G.degree w : ℤ) - 1) :=
          Finset.sum_le_sum fun w _ => hquad (G.degree w)
  have h2 : ∑ w : Fin 7, (G.degree w : ℤ) * ((G.degree w : ℤ) - 1) ≤ 42 := by
    have : (∑ w : Fin 7, (G.degree w : ℤ) * ((G.degree w : ℤ) - 1)) =
        ((∑ w : Fin 7, G.degree w * (G.degree w - 1) : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun w _ => (hmul (G.degree w)).symm
    rw [this]
    exact_mod_cast hS
  omega

private lemma even_sum_degrees {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 ∣ ∑ w : V, G.degree w := by
  have hdeg : ∀ w : V, G.degree w = ∑ u : V, if G.Adj w u then 1 else 0 := by
    intro w
    rw [← card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext u
    simp [mem_neighborFinset]
  simp_rw [hdeg]
  have hsplit : (∑ w : V, ∑ u : V, if G.Adj w u then 1 else 0) =
      (∑ w : V, ∑ u : V, if w < u ∧ G.Adj w u then 1 else 0) +
      (∑ w : V, ∑ u : V, if u < w ∧ G.Adj w u then 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hadj : G.Adj w u
    · have hne : w ≠ u := G.ne_of_adj hadj
      rcases lt_trichotomy w u with hlt | heq | hgt
      · simp [hadj, hlt, lt_asymm hlt]
      · exact (hne heq).elim
      · simp [hadj, hgt, lt_asymm hgt]
    · simp [hadj]
  have heq : (∑ w : V, ∑ u : V, if u < w ∧ G.Adj w u then 1 else 0) =
      ∑ w : V, ∑ u : V, if w < u ∧ G.Adj w u then 1 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
    simp [G.adj_comm]
  rw [hsplit, heq, ← two_mul]
  exact dvd_mul_right 2 _

private lemma base_four (G : SimpleGraph (Fin 7)) :
    cycleGraph 4 ⊑ G ∨ cycleGraph 4 ⊑ Gᶜ := by
  classical
  by_contra hno
  rcases not_or.mp hno with ⟨hnoG, hnoGc⟩
  have hdeg_sum : ∀ w : Fin 7, G.degree w + Gᶜ.degree w = 6 := by
    intro w
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    have hdisj : Disjoint (G.neighborFinset w) (Gᶜ.neighborFinset w) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      rw [mem_neighborFinset] at hu1 hu2
      exact hu2.2 hu1
    have hunion : G.neighborFinset w ∪ Gᶜ.neighborFinset w = Finset.univ.erase w := by
      ext u
      simp only [Finset.mem_union, mem_neighborFinset, compl_adj, Finset.mem_erase, Finset.mem_univ,
        and_true]
      constructor
      · rintro (h | ⟨hne, _⟩)
        · exact (G.ne_of_adj h).symm
        · exact hne.symm
      · intro hne
        by_cases hadj : G.Adj w u
        · exact Or.inl hadj
        · exact Or.inr ⟨hne.symm, hadj⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ w)]
    decide
  have htot : ∑ w : Fin 7, G.degree w + ∑ w : Fin 7, Gᶜ.degree w = 42 := by
    rw [← Finset.sum_add_distrib]
    trans ∑ _w : Fin 7, 6
    · exact Finset.sum_congr rfl fun w _ => hdeg_sum w
    · decide
  have heven : 2 ∣ ∑ w : Fin 7, G.degree w := even_sum_degrees G
  rcases Nat.lt_or_ge (∑ w : Fin 7, G.degree w) 22 with hlt | hge
  · have : 22 ≤ ∑ w : Fin 7, Gᶜ.degree w := by omega
    exact no_c4_free_fin7_deg_ge_22 Gᶜ this hnoGc
  · exact no_c4_free_fin7_deg_ge_22 G hge hnoG

-- Helper 3: IsCycleMap and minimum-length cycle reductions
private def IsCycleMap {V : Type*} (G : SimpleGraph V) (m : ℕ) (c : Fin m → V) : Prop :=
  3 ≤ m ∧ Function.Injective c ∧
    ∀ i : Fin m, G.Adj (c i) (c ⟨(i.1 + 1) % m, Nat.mod_lt _ (by have := i.isLt; omega)⟩)

private lemma cycleGraph_of_isCycleMap {V : Type*} {G : SimpleGraph V} {m : ℕ}
    {c : Fin m → V} (hc : IsCycleMap G m c) : cycleGraph m ⊑ G :=
  cycleGraph_of_fin (by have := hc.1; omega) c hc.2.1 hc.2.2

private lemma mod_sub_eq_of_lt {x m : ℕ} (_hm : 0 < m) (hx : x < 2 * m) :
    x % m = if x < m then x else x - m := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma add_mod_inj {s a b m : ℕ} (ha : a < m) (hb : b < m)
    (h : (s + a) % m = (s + b) % m) : a = b := by
  have hm : 0 < m := by omega
  have hs : s % m < m := Nat.mod_lt s hm
  have h1 : (s + a) % m = if s % m + a < m then s % m + a else s % m + a - m := by
    rw [Nat.add_mod s a m, Nat.mod_eq_of_lt ha, mod_sub_eq_of_lt hm (by omega)]
  have h2 : (s + b) % m = if s % m + b < m then s % m + b else s % m + b - m := by
    rw [Nat.add_mod s b m, Nat.mod_eq_of_lt hb, mod_sub_eq_of_lt hm (by omega)]
  rw [h1, h2] at h
  split_ifs at h <;> omega

private lemma adj_congr_fin {V : Type*} {G : SimpleGraph V} {m : ℕ} (c : Fin m → V)
    {a a' b b' : Fin m} (ha : a.1 = a'.1) (hb : b.1 = b'.1)
    (h : G.Adj (c a') (c b')) : G.Adj (c a) (c b) := by
  rw [Fin.ext ha, Fin.ext hb]
  exact h

private lemma isCycleMap_rotate {V : Type*} {G : SimpleGraph V} {m : ℕ}
    {c : Fin m → V} (hc : IsCycleMap G m c) (s : Fin m) :
    IsCycleMap G m (fun j : Fin m => c ⟨(s.1 + j.1) % m, Nat.mod_lt _ (by have := hc.1; omega)⟩) := by
  have hm3 : 3 ≤ m := hc.1
  refine ⟨hm3, ?_, ?_⟩
  · intro a b hab
    have h := hc.2.1 hab
    ext
    exact add_mod_inj a.isLt b.isLt (congrArg Fin.val h)
  · intro j
    have hm : 0 < m := by omega
    have hadj := hc.2.2 ⟨(s.1 + j.1) % m, Nat.mod_lt _ hm⟩
    refine adj_congr_fin c rfl ?_ hadj
    dsimp
    rw [Nat.add_mod_mod, Nat.mod_add_mod, add_assoc]

private lemma cycle_shortcut_2 {V : Type*} {G : SimpleGraph V} {m : ℕ} (hm : 4 ≤ m)
    {c : Fin m → V} (hc : IsCycleMap G m c) (i : Fin m)
    (hchord : G.Adj (c i) (c ⟨(i.1 + 2) % m, Nat.mod_lt _ (by omega)⟩)) :
    ∃ c' : Fin (m - 1) → V, IsCycleMap G (m - 1) c' := by
  let c0 : Fin m → V := fun j => c ⟨(i.1 + j.1) % m, Nat.mod_lt _ (by omega)⟩
  have hc0 : IsCycleMap G m c0 := isCycleMap_rotate hc i
  have h02 : G.Adj (c0 ⟨0, by omega⟩) (c0 ⟨2, by omega⟩) := by
    refine adj_congr_fin c ?_ rfl hchord
    dsimp; simp [Nat.mod_eq_of_lt i.isLt]
  let idx_val : ℕ → ℕ := fun x => if x = 0 then 0 else x + 1
  let idx : Fin (m - 1) → Fin m := fun k => ⟨idx_val k.1, by dsimp [idx_val]; split_ifs <;> omega⟩
  have hidx : Function.Injective idx := by
    intro a b hab
    have hval : (idx a).1 = (idx b).1 := congrArg Fin.val hab
    dsimp [idx, idx_val] at hval
    split_ifs at hval <;> ext <;> omega
  refine ⟨fun k => c0 (idx k), by omega, hc0.2.1.comp hidx, ?_⟩
  intro k
  have hk_lt := k.isLt
  let next : Fin (m - 1) := ⟨(k.1 + 1) % (m - 1), Nat.mod_lt _ (by omega)⟩
  have hidx_k : (idx k).1 = idx_val k.1 := rfl
  have hidx_next : (idx next).1 = idx_val next.1 := rfl
  by_cases hk0 : k.1 = 0
  · have hn1 : next.1 = 1 := by dsimp [next]; rw [hk0]; exact Nat.mod_eq_of_lt (by omega)
    have h1 : (idx k).1 = 0 := by rw [hidx_k]; dsimp [idx_val]; simp [hk0]
    have h2 : (idx next).1 = 2 := by rw [hidx_next, hn1]; rfl
    exact adj_congr_fin c0 h1 h2 h02
  · by_cases hklast : k.1 = m - 2
    · have hn1 : next.1 = 0 := by
        dsimp [next]; rw [show k.1 + 1 = m - 1 by omega, Nat.mod_self]
      have hadj := hc0.2.2 ⟨m - 1, by omega⟩
      have h1 : (idx k).1 = m - 1 := by rw [hidx_k]; dsimp [idx_val]; split_ifs; all_goals omega
      have h2 : (idx next).1 = (m - 1 + 1) % m := by
        rw [hidx_next, hn1, show m - 1 + 1 = m by omega, Nat.mod_self]; rfl
      exact adj_congr_fin c0 h1 h2 hadj
    · have hn1 : next.1 = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have hadj := hc0.2.2 ⟨k.1 + 1, by omega⟩
      have h1 : (idx k).1 = k.1 + 1 := by rw [hidx_k]; dsimp [idx_val]; split_ifs; all_goals omega
      have h2 : (idx next).1 = (k.1 + 1 + 1) % m := by
        rw [hidx_next, hn1, Nat.mod_eq_of_lt (by omega)]; dsimp [idx_val]
      exact adj_congr_fin c0 h1 h2 hadj

private lemma cycle_shortcut_3 {V : Type*} {G : SimpleGraph V} {m : ℕ} (hm : 5 ≤ m)
    {c : Fin m → V} (hc : IsCycleMap G m c) (i : Fin m)
    (hchord : G.Adj (c i) (c ⟨(i.1 + 3) % m, Nat.mod_lt _ (by omega)⟩)) :
    ∃ c' : Fin (m - 2) → V, IsCycleMap G (m - 2) c' := by
  let c0 : Fin m → V := fun j => c ⟨(i.1 + j.1) % m, Nat.mod_lt _ (by omega)⟩
  have hc0 : IsCycleMap G m c0 := isCycleMap_rotate hc i
  have h03 : G.Adj (c0 ⟨0, by omega⟩) (c0 ⟨3, by omega⟩) := by
    refine adj_congr_fin c ?_ rfl hchord
    dsimp; simp [Nat.mod_eq_of_lt i.isLt]
  let idx_val : ℕ → ℕ := fun x => if x = 0 then 0 else x + 2
  let idx : Fin (m - 2) → Fin m := fun k => ⟨idx_val k.1, by dsimp [idx_val]; split_ifs <;> omega⟩
  have hidx : Function.Injective idx := by
    intro a b hab
    have hval : (idx a).1 = (idx b).1 := congrArg Fin.val hab
    dsimp [idx, idx_val] at hval
    split_ifs at hval <;> ext <;> omega
  refine ⟨fun k => c0 (idx k), by omega, hc0.2.1.comp hidx, ?_⟩
  intro k
  have hk_lt := k.isLt
  let next : Fin (m - 2) := ⟨(k.1 + 1) % (m - 2), Nat.mod_lt _ (by omega)⟩
  have hidx_k : (idx k).1 = idx_val k.1 := rfl
  have hidx_next : (idx next).1 = idx_val next.1 := rfl
  by_cases hk0 : k.1 = 0
  · have hn1 : next.1 = 1 := by dsimp [next]; rw [hk0]; exact Nat.mod_eq_of_lt (by omega)
    have h1 : (idx k).1 = 0 := by rw [hidx_k]; dsimp [idx_val]; simp [hk0]
    have h2 : (idx next).1 = 3 := by rw [hidx_next, hn1]; rfl
    exact adj_congr_fin c0 h1 h2 h03
  · by_cases hklast : k.1 = m - 3
    · have hn1 : next.1 = 0 := by
        dsimp [next]; rw [show k.1 + 1 = m - 2 by omega, Nat.mod_self]
      have hadj := hc0.2.2 ⟨m - 1, by omega⟩
      have h1 : (idx k).1 = m - 1 := by rw [hidx_k]; dsimp [idx_val]; split_ifs; all_goals omega
      have h2 : (idx next).1 = (m - 1 + 1) % m := by
        rw [hidx_next, hn1, show m - 1 + 1 = m by omega, Nat.mod_self]; rfl
      exact adj_congr_fin c0 h1 h2 hadj
    · have hn1 : next.1 = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have hadj := hc0.2.2 ⟨k.1 + 2, by omega⟩
      have h1 : (idx k).1 = k.1 + 2 := by rw [hidx_k]; dsimp [idx_val]; split_ifs; all_goals omega
      have h2 : (idx next).1 = (k.1 + 2 + 1) % m := by
        rw [hidx_next, hn1, Nat.mod_eq_of_lt (by omega)]; dsimp [idx_val]
      exact adj_congr_fin c0 h1 h2 hadj

private lemma compl_adj_of_step23 {V : Type*} {G : SimpleGraph V} {m : ℕ} (hm : 7 ≤ m)
    {c : Fin m → V} (hc : IsCycleMap G m c)
    (hno2 : ∀ i : Fin m, ¬ G.Adj (c i) (c ⟨(i.1 + 2) % m, Nat.mod_lt _ (by omega)⟩))
    (hno3 : ∀ i : Fin m, ¬ G.Adj (c i) (c ⟨(i.1 + 3) % m, Nat.mod_lt _ (by omega)⟩))
    {a b : Fin m}
    (hstep : b.1 = (a.1 + 2) % m ∨ a.1 = (b.1 + 2) % m ∨ b.1 = (a.1 + 3) % m ∨ a.1 = (b.1 + 3) % m) :
    Gᶜ.Adj (c a) (c b) := by
  have ha_lt := a.isLt
  have hb_lt := b.isLt
  have hab : a ≠ b := by
    intro heq
    subst heq
    rcases hstep with h | h | h | h
    · rw [mod_sub_eq_of_lt (by omega) (by omega)] at h; split_ifs at h <;> omega
    · rw [mod_sub_eq_of_lt (by omega) (by omega)] at h; split_ifs at h <;> omega
    · rw [mod_sub_eq_of_lt (by omega) (by omega)] at h; split_ifs at h <;> omega
    · rw [mod_sub_eq_of_lt (by omega) (by omega)] at h; split_ifs at h <;> omega
  refine ⟨hc.2.1.ne hab, ?_⟩
  rcases hstep with h | h | h | h
  · have hb : b = ⟨(a.1 + 2) % m, Nat.mod_lt _ (by omega)⟩ := Fin.ext h
    rw [hb]
    exact hno2 a
  · have ha : a = ⟨(b.1 + 2) % m, Nat.mod_lt _ (by omega)⟩ := Fin.ext h
    rw [ha, G.adj_comm]
    exact hno2 b
  · have hb : b = ⟨(a.1 + 3) % m, Nat.mod_lt _ (by omega)⟩ := Fin.ext h
    rw [hb]
    exact hno3 a
  · have ha : a = ⟨(b.1 + 3) % m, Nat.mod_lt _ (by omega)⟩ := Fin.ext h
    rw [ha, G.adj_comm]
    exact hno3 b

private lemma cycle_compl_of_no_chords_2_3 {V : Type*} (G : SimpleGraph V) (n m : ℕ)
    (hn : 5 ≤ n) (hm : n + 2 ≤ m) {c : Fin m → V} (hc : IsCycleMap G m c)
    (hno2 : ∀ i : Fin m, ¬ G.Adj (c i) (c ⟨(i.1 + 2) % m, Nat.mod_lt _ (by omega)⟩))
    (hno3 : ∀ i : Fin m, ¬ G.Adj (c i) (c ⟨(i.1 + 3) % m, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph n ⊑ Gᶜ := by
  have hm7 : 7 ≤ m := by omega
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hk : 3 ≤ k := by omega
    let f : Fin (2 * k) → Fin m := fun j =>
      ⟨if j.1 < k then 2 * j.1 else 4 * k + 1 - 2 * j.1, by have := j.isLt; split_ifs <;> omega⟩
    have hf : Function.Injective f := by
      intro a b hab
      have hval : (f a).1 = (f b).1 := congrArg Fin.val hab
      have ha := a.isLt; have hb := b.isLt
      dsimp [f] at hval
      split_ifs at hval <;> ext <;> omega
    refine cycleGraph_of_fin (by omega) (c ∘ f) (hc.2.1.comp hf) ?_
    intro j
    refine compl_adj_of_step23 hm7 hc hno2 hno3 ?_
    have hj_lt := j.isLt
    let next : Fin (2 * k) := ⟨(j.1 + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩
    change (f next).1 = ((f j).1 + 2) % m ∨ (f j).1 = ((f next).1 + 2) % m ∨
      (f next).1 = ((f j).1 + 3) % m ∨ (f j).1 = ((f next).1 + 3) % m
    have hfj : (f j).1 = if j.1 < k then 2 * j.1 else 4 * k + 1 - 2 * j.1 := rfl
    have hfnext : (f next).1 = if next.1 < k then 2 * next.1 else 4 * k + 1 - 2 * next.1 := rfl
    rw [hfj, hfnext]
    by_cases h1 : j.1 + 1 < k
    · left
      have hn1 : next.1 = j.1 + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hn1]; split_ifs <;> try omega
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    · by_cases h2 : j.1 + 1 = k
      · right; right; left
        have hn1 : next.1 = k := by dsimp [next]; rw [h2]; exact Nat.mod_eq_of_lt (by omega)
        rw [hn1]; split_ifs <;> try omega
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · by_cases h3 : j.1 + 1 < 2 * k
        · right; left
          have hn1 : next.1 = j.1 + 1 := Nat.mod_eq_of_lt h3
          rw [hn1]; split_ifs <;> try omega
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        · right; right; right
          have hn1 : next.1 = 0 := by dsimp [next]; rw [show j.1 + 1 = 2 * k by omega, Nat.mod_self]
          rw [hn1]; split_ifs <;> try omega
          rw [Nat.mod_eq_of_lt (by omega)]; omega
  · have hk : 2 ≤ k := by omega
    let f : Fin (2 * k + 1) → Fin m := fun j =>
      ⟨if j.1 ≤ k - 2 then 2 * j.1
       else if j.1 ≤ 2 * k - 2 then 4 * k - 3 - 2 * j.1
       else if j.1 = 2 * k - 1 then m - 1
       else m - 3, by have := j.isLt; split_ifs <;> omega⟩
    have hf : Function.Injective f := by
      intro a b hab
      have hval : (f a).1 = (f b).1 := congrArg Fin.val hab
      have ha := a.isLt; have hb := b.isLt
      dsimp [f] at hval
      split_ifs at hval <;> ext <;> omega
    refine cycleGraph_of_fin (by omega) (c ∘ f) (hc.2.1.comp hf) ?_
    intro j
    refine compl_adj_of_step23 hm7 hc hno2 hno3 ?_
    have hj_lt := j.isLt
    let next : Fin (2 * k + 1) := ⟨(j.1 + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
    change (f next).1 = ((f j).1 + 2) % m ∨ (f j).1 = ((f next).1 + 2) % m ∨
      (f next).1 = ((f j).1 + 3) % m ∨ (f j).1 = ((f next).1 + 3) % m
    have hfj : (f j).1 = if j.1 ≤ k - 2 then 2 * j.1
      else if j.1 ≤ 2 * k - 2 then 4 * k - 3 - 2 * j.1
      else if j.1 = 2 * k - 1 then m - 1 else m - 3 := rfl
    have hfnext : (f next).1 = if next.1 ≤ k - 2 then 2 * next.1
      else if next.1 ≤ 2 * k - 2 then 4 * k - 3 - 2 * next.1
      else if next.1 = 2 * k - 1 then m - 1 else m - 3 := rfl
    rw [hfj, hfnext]
    by_cases h1 : j.1 < k - 2
    · left
      have hn1 : next.1 = j.1 + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hn1]; split_ifs <;> try omega
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    · by_cases h2 : j.1 = k - 2
      · right; right; left
        have hn1 : next.1 = j.1 + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hn1]; split_ifs <;> try omega
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · by_cases h3 : j.1 < 2 * k - 2
        · right; left
          have hn1 : next.1 = j.1 + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hn1]; split_ifs <;> try omega
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        · by_cases h4 : j.1 = 2 * k - 2
          · right; left
            have hn1 : next.1 = 2 * k - 1 := by
              dsimp [next]; rw [show j.1 + 1 = 2 * k - 1 by omega, Nat.mod_eq_of_lt (by omega)]
            rw [hn1]; split_ifs <;> try omega
            rw [show m - 1 + 2 = m + 1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            omega
          · by_cases h5 : j.1 = 2 * k - 1
            · right; left
              have hn1 : next.1 = 2 * k := by
                dsimp [next]; rw [show j.1 + 1 = 2 * k by omega, Nat.mod_eq_of_lt (by omega)]
              rw [hn1]; split_ifs <;> try omega
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            · right; right; left
              have hn1 : next.1 = 0 := by
                dsimp [next]; rw [show j.1 + 1 = 2 * k + 1 by omega, Nat.mod_self]
              rw [hn1]; split_ifs <;> try omega
              rw [show m - 3 + 3 = m by omega, Nat.mod_self]

private lemma cycle_of_succ_even {V : Type*} (G : SimpleGraph V) (k : ℕ) (hk : 3 ≤ k)
    {c : Fin (2 * k + 1) → V} (hc : IsCycleMap G (2 * k + 1) c) :
    cycleGraph (2 * k) ⊑ G ∨ cycleGraph (2 * k) ⊑ Gᶜ := by
  by_cases h2G : ∃ i : Fin (2 * k + 1),
      G.Adj (c i) (c ⟨(i.1 + 2) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩)
  · rcases h2G with ⟨i, hi⟩
    obtain ⟨c', hc'⟩ := cycle_shortcut_2 (by omega) hc i hi
    exact Or.inl (cycleGraph_of_isCycleMap hc')
  · push Not at h2G
    let step2 : Fin (2 * k + 1) → Fin (2 * k + 1) :=
      fun j => ⟨(2 * j.1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
    have hstep2_inj : Function.Injective step2 := by
      intro a b hab
      have hval : (2 * a.1) % (2 * k + 1) = (2 * b.1) % (2 * k + 1) := congrArg Fin.val hab
      have ha := a.isLt; have hb := b.isLt
      rw [mod_sub_eq_of_lt (by omega) (by omega), mod_sub_eq_of_lt (by omega) (by omega)] at hval
      split_ifs at hval <;> ext <;> omega
    let c' : Fin (2 * k + 1) → V := c ∘ step2
    have hc' : IsCycleMap Gᶜ (2 * k + 1) c' := by
      refine ⟨by omega, hc.2.1.comp hstep2_inj, ?_⟩
      intro j
      have hj := j.isLt
      have hne : j ≠ ⟨(j.1 + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ := by
        intro heq
        have h := congrArg Fin.val heq
        dsimp at h
        rw [mod_sub_eq_of_lt (by omega) (by omega)] at h
        split_ifs at h <;> omega
      refine ⟨(hc.2.1.comp hstep2_inj).ne hne, ?_⟩
      have hmod : (2 * ((j.1 + 1) % (2 * k + 1))) % (2 * k + 1) =
          ((2 * j.1) % (2 * k + 1) + 2) % (2 * k + 1) := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, show 2 * (j.1 + 1) = 2 * j.1 + 2 by ring,
          Nat.add_mod (2 * j.1) 2 (2 * k + 1)]
        rw [Nat.add_mod ((2 * j.1) % (2 * k + 1)) 2 (2 * k + 1), Nat.mod_mod]
      have hno := h2G (step2 j)
      intro hadj
      apply hno
      refine adj_congr_fin c rfl ?_ hadj
      exact hmod.symm
    by_cases h2Gc : ∃ j : Fin (2 * k + 1),
        Gᶜ.Adj (c' j) (c' ⟨(j.1 + 2) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩)
    · rcases h2Gc with ⟨j, hj⟩
      obtain ⟨c'', hc''⟩ := cycle_shortcut_2 (by omega) hc' j hj
      exact Or.inr (cycleGraph_of_isCycleMap hc'')
    · push Not at h2Gc
      have h4G : ∀ i : Fin (2 * k + 1),
          G.Adj (c i) (c ⟨(i.1 + 4) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩) := by
        intro i
        have hi := i.isLt
        let j : Fin (2 * k + 1) :=
          ⟨if i.1 % 2 = 0 then i.1 / 2 else (i.1 + 2 * k + 1) / 2, by split_ifs <;> omega⟩
        have hj : step2 j = i := by
          ext
          dsimp [step2, j]
          split_ifs with heven
          · rw [show 2 * (i.1 / 2) = i.1 by omega, Nat.mod_eq_of_lt hi]
          · rw [show 2 * ((i.1 + 2 * k + 1) / 2) = i.1 + (2 * k + 1) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        have hj_lt := j.isLt
        have hne_c : c' j ≠ c' ⟨(j.1 + 2) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ := by
          apply (hc.2.1.comp hstep2_inj).ne
          intro heq
          have h := congrArg Fin.val heq
          dsimp at h
          rw [mod_sub_eq_of_lt (by omega) (by omega)] at h
          split_ifs at h <;> omega
        have hnotGc := h2Gc j
        rw [compl_adj, not_and_or, not_not] at hnotGc
        have hadj := not_not.mp (hnotGc.resolve_left hne_c)
        have hival : (2 * j.1) % (2 * k + 1) = i.1 := congrArg Fin.val hj
        have hmod : (step2 ⟨(j.1 + 2) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩).1 =
            (i.1 + 4) % (2 * k + 1) := by
          dsimp [step2]
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, show 2 * (j.1 + 2) = 2 * j.1 + 4 by ring,
            Nat.add_mod (2 * j.1) 4, hival, Nat.add_mod_mod]
        refine adj_congr_fin c (congrArg Fin.val hj.symm) hmod.symm hadj
      let f : Fin (2 * k) → Fin (2 * k + 1) := fun j =>
        ⟨if j.1 ≤ 2 * k - 5 then j.1
         else if j.1 = 2 * k - 4 then 2 * k - 1
         else if j.1 = 2 * k - 3 then 2 * k
         else if j.1 = 2 * k - 2 then 2 * k - 4
         else 2 * k - 3, by have := j.isLt; split_ifs <;> omega⟩
      have hf : Function.Injective f := by
        intro a b hab
        have hval : (f a).1 = (f b).1 := congrArg Fin.val hab
        have ha := a.isLt; have hb := b.isLt
        dsimp [f] at hval
        split_ifs at hval <;> ext <;> omega
      refine Or.inl (cycleGraph_of_fin (by omega) (c ∘ f) (hc.2.1.comp hf) ?_)
      intro j
      have hj_lt := j.isLt
      let next : Fin (2 * k) := ⟨(j.1 + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩
      have hfj : (f j).1 = if j.1 ≤ 2 * k - 5 then j.1
        else if j.1 = 2 * k - 4 then 2 * k - 1
        else if j.1 = 2 * k - 3 then 2 * k
        else if j.1 = 2 * k - 2 then 2 * k - 4 else 2 * k - 3 := rfl
      have hfnext : (f next).1 = if next.1 ≤ 2 * k - 5 then next.1
        else if next.1 = 2 * k - 4 then 2 * k - 1
        else if next.1 = 2 * k - 3 then 2 * k
        else if next.1 = 2 * k - 2 then 2 * k - 4 else 2 * k - 3 := rfl
      by_cases h1 : j.1 < 2 * k - 5
      · have hadj := hc.2.2 ⟨j.1, by omega⟩
        have hn1 : next.1 = j.1 + 1 := Nat.mod_eq_of_lt (by omega)
        have ha : (f j).1 = j.1 := by rw [hfj]; split_ifs <;> omega
        have hb : (f next).1 = (j.1 + 1) % (2 * k + 1) := by
          rw [hfnext, hn1]; split_ifs <;> try omega
          rw [Nat.mod_eq_of_lt (by omega)]
        exact adj_congr_fin c ha hb hadj
      · by_cases h2 : j.1 = 2 * k - 5
        · have hadj := h4G ⟨2 * k - 5, by omega⟩
          have hn1 : next.1 = 2 * k - 4 := by
            dsimp [next]; rw [show j.1 + 1 = 2 * k - 4 by omega, Nat.mod_eq_of_lt (by omega)]
          have ha : (f j).1 = 2 * k - 5 := by rw [hfj]; split_ifs <;> omega
          have hb : (f next).1 = (2 * k - 5 + 4) % (2 * k + 1) := by
            rw [hfnext, hn1]; split_ifs <;> try omega
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          exact adj_congr_fin c ha hb hadj
        · by_cases h3 : j.1 = 2 * k - 4
          · have hadj := hc.2.2 ⟨2 * k - 1, by omega⟩
            have hn1 : next.1 = 2 * k - 3 := by
              dsimp [next]; rw [show j.1 + 1 = 2 * k - 3 by omega, Nat.mod_eq_of_lt (by omega)]
            have ha : (f j).1 = 2 * k - 1 := by rw [hfj]; split_ifs <;> omega
            have hb : (f next).1 = (2 * k - 1 + 1) % (2 * k + 1) := by
              rw [hfnext, hn1]; split_ifs <;> try omega
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            exact adj_congr_fin c ha hb hadj
          · by_cases h4 : j.1 = 2 * k - 3
            · have hadj := (h4G ⟨2 * k - 4, by omega⟩).symm
              have hn1 : next.1 = 2 * k - 2 := by
                dsimp [next]; rw [show j.1 + 1 = 2 * k - 2 by omega, Nat.mod_eq_of_lt (by omega)]
              have ha : (f j).1 = (2 * k - 4 + 4) % (2 * k + 1) := by
                rw [hfj]; split_ifs <;> try omega
                rw [Nat.mod_eq_of_lt (by omega)]; omega
              have hb : (f next).1 = 2 * k - 4 := by rw [hfnext, hn1]; split_ifs <;> omega
              exact adj_congr_fin c ha hb hadj
            · by_cases h5 : j.1 = 2 * k - 2
              · have hadj := hc.2.2 ⟨2 * k - 4, by omega⟩
                have hn1 : next.1 = 2 * k - 1 := by
                  dsimp [next]; rw [show j.1 + 1 = 2 * k - 1 by omega, Nat.mod_eq_of_lt (by omega)]
                have ha : (f j).1 = 2 * k - 4 := by rw [hfj]; split_ifs <;> omega
                have hb : (f next).1 = (2 * k - 4 + 1) % (2 * k + 1) := by
                  rw [hfnext, hn1]; split_ifs <;> try omega
                  rw [Nat.mod_eq_of_lt (by omega)]; omega
                exact adj_congr_fin c ha hb hadj
              · have hadj := h4G ⟨2 * k - 3, by omega⟩
                have hn1 : next.1 = 0 := by
                  dsimp [next]; rw [show j.1 + 1 = 2 * k by omega, Nat.mod_self]
                have ha : (f j).1 = 2 * k - 3 := by rw [hfj]; split_ifs <;> omega
                have hb : (f next).1 = (2 * k - 3 + 4) % (2 * k + 1) := by
                  rw [hfnext, hn1]; split_ifs <;> try omega
                  rw [show 2 * k - 3 + 4 = 2 * k + 1 by omega, Nat.mod_self]
                exact adj_congr_fin c ha hb hadj

-- Helper 4: m = n + 1 odd case (n = 2 * r - 1, r ≥ 3, |V| = 4 * r - 3)
private lemma shift_pigeonhole {r : ℕ} (hr : 0 < r) (A B : Finset (Fin r))
    (hsum : r + 1 ≤ A.card + B.card) (d : Fin r) :
    ∃ u ∈ A, (⟨(u.1 + d.1) % r, Nat.mod_lt _ hr⟩ : Fin r) ∈ B := by
  let f : Fin r → Fin r := fun u => ⟨(u.1 + d.1) % r, Nat.mod_lt _ hr⟩
  have hf : Function.Injective f := by
    intro a b hab
    have hval := congrArg Fin.val hab
    dsimp [f] at hval
    rw [add_comm a.1 d.1, add_comm b.1 d.1] at hval
    ext
    exact add_mod_inj a.isLt b.isLt hval
  have hcard : (A.image f).card = A.card := Finset.card_image_of_injective A hf
  have hnotdisj : ¬ Disjoint (A.image f) B := by
    intro hdisj
    have hle := Finset.card_union_of_disjoint hdisj
    have hunion : (A.image f ∪ B).card ≤ r := by
      simpa using Finset.card_le_univ (A.image f ∪ B)
    omega
  rw [Finset.not_disjoint_iff] at hnotdisj
  rcases hnotdisj with ⟨v, hv1, hv2⟩
  rw [Finset.mem_image] at hv1
  rcases hv1 with ⟨u, hu, rfl⟩
  exact ⟨u, hu, hv2⟩

private lemma finset_shift1_fixed {r : ℕ} (hr : 0 < r) (T : Finset (Fin r))
    (hne : T.Nonempty)
    (hfix : T.image (fun u => (⟨(u.1 + 1) % r, Nat.mod_lt _ hr⟩ : Fin r)) = T) :
    T = Finset.univ := by
  ext x
  simp only [Finset.mem_univ, iff_true]
  rcases hne with ⟨t, ht⟩
  have hstep : ∀ n : ℕ, (⟨(t.1 + n) % r, Nat.mod_lt _ hr⟩ : Fin r) ∈ T := by
    intro n
    induction n with
    | zero =>
      have h0 : (⟨(t.1 + 0) % r, Nat.mod_lt _ hr⟩ : Fin r) = t := by
        ext; simp [Nat.mod_eq_of_lt t.isLt]
      rw [h0]; exact ht
    | succ k ih =>
      have hin := Finset.mem_image_of_mem
        (fun u : Fin r => (⟨(u.1 + 1) % r, Nat.mod_lt _ hr⟩ : Fin r)) ih
      rw [hfix] at hin
      have h_eq : (⟨(t.1 + (k + 1)) % r, Nat.mod_lt _ hr⟩ : Fin r) =
          ⟨(((t.1 + k) % r) + 1) % r, Nat.mod_lt _ hr⟩ := by
        ext; dsimp; rw [Nat.mod_add_mod, add_assoc]
      rw [h_eq]; exact hin
  have hx := hstep ((r - t.1) + x.1)
  have ht_lt := t.isLt
  have hx_lt := x.isLt
  have hx_eq : (⟨(t.1 + ((r - t.1) + x.1)) % r, Nat.mod_lt _ hr⟩ : Fin r) = x := by
    ext; dsimp
    rw [show t.1 + (r - t.1 + x.1) = r + x.1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hx_lt]
  rw [hx_eq] at hx
  exact hx

private lemma finset_gap4_hit {r : ℕ} (hr : 4 ≤ r) (A B : Finset (Fin r))
    (hA : A.Nonempty) (hB : B.Nonempty) (hsum : r ≤ A.card + B.card) :
    ∃ u ∈ A, ∃ d : ℕ, 1 ≤ d ∧ d ≤ 4 ∧ (⟨(u.1 + d) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) ∈ B := by
  let step : Fin r → Fin r := fun u => ⟨(u.1 + 1) % r, Nat.mod_lt _ (by omega)⟩
  have hstep_inj : Function.Injective step := by
    intro a b hab
    have hval := congrArg Fin.val hab
    dsimp [step] at hval
    rw [add_comm a.1 1, add_comm b.1 1] at hval
    ext; exact add_mod_inj a.isLt b.isLt hval
  by_cases hA_full : A = Finset.univ
  · rcases hB with ⟨b, hb⟩
    let u : Fin r := ⟨(b.1 + (r - 1)) % r, Nat.mod_lt _ (by omega)⟩
    refine ⟨u, by rw [hA_full]; exact Finset.mem_univ u, 1, by omega, by omega, ?_⟩
    have hu_eq : (⟨(u.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = b := by
      ext; dsimp [u]
      rw [Nat.mod_add_mod, show b.1 + (r - 1) + 1 = b.1 + r by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt b.isLt]
    rw [hu_eq]; exact hb
  · let S1 : Finset (Fin r) := A.image step
    let S2 : Finset (Fin r) := S1 ∪ S1.image step
    let S3 : Finset (Fin r) := S2 ∪ S2.image step
    let S4 : Finset (Fin r) := S3 ∪ S3.image step
    have hS1_card : S1.card = A.card := Finset.card_image_of_injective A hstep_inj
    have hS1_ne : S1.Nonempty := hA.image step
    by_cases hhit : ¬ Disjoint S4 B
    · rw [Finset.not_disjoint_iff] at hhit
      rcases hhit with ⟨v, hvS4, hvB⟩
      have expand : ∀ (S : Finset (Fin r)) {x : Fin r}, x ∈ S ∪ S.image step →
          x ∈ S ∨ ∃ w ∈ S, step w = x := by
        intro S x h
        rcases Finset.mem_union.mp h with h1 | h2
        · exact Or.inl h1
        · right; rwa [Finset.mem_image] at h2
      have step_0 : ∀ a : Fin r, step a = ⟨(a.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ := fun _ => rfl
      have step_eq : ∀ (a : Fin r) (k : ℕ), step (⟨(a.1 + k) % r, Nat.mod_lt _ (by omega)⟩) =
          ⟨(a.1 + (k + 1)) % r, Nat.mod_lt _ (by omega)⟩ := by
        intro a k; ext; dsimp [step]; rw [Nat.mod_add_mod, add_assoc]
      rcases expand S3 hvS4 with hvS3 | ⟨w3, hw3, hw3_eq⟩
      · rcases expand S2 hvS3 with hvS2 | ⟨w2, hw2, hw2_eq⟩
        · rcases expand S1 hvS2 with hvS1 | ⟨w1, hw1, hw1_eq⟩
          · rcases Finset.mem_image.mp hvS1 with ⟨u, hu, hu_eq⟩
            refine ⟨u, hu, 1, by omega, by omega, ?_⟩
            rw [← hu_eq, step_0 u] at hvB; exact hvB
          · rcases Finset.mem_image.mp hw1 with ⟨u, hu, hu_eq⟩
            refine ⟨u, hu, 2, by omega, by omega, ?_⟩
            rw [← hw1_eq, ← hu_eq, step_0 u, step_eq u 1] at hvB; exact hvB
        · rcases expand S1 hw2 with hw2_1 | ⟨w1, hw1, hw1_eq⟩
          · rcases Finset.mem_image.mp hw2_1 with ⟨u, hu, hu_eq⟩
            refine ⟨u, hu, 2, by omega, by omega, ?_⟩
            rw [← hw2_eq, ← hu_eq, step_0 u, step_eq u 1] at hvB; exact hvB
          · rcases Finset.mem_image.mp hw1 with ⟨u, hu, hu_eq⟩
            refine ⟨u, hu, 3, by omega, by omega, ?_⟩
            rw [← hw2_eq, ← hw1_eq, ← hu_eq, step_0 u, step_eq u 1, step_eq u 2] at hvB; exact hvB
      · rcases expand S2 hw3 with hw3_2 | ⟨w2, hw2, hw2_eq⟩
        · rcases expand S1 hw3_2 with hw3_1 | ⟨w1, hw1, hw1_eq⟩
          · rcases Finset.mem_image.mp hw3_1 with ⟨u, hu, hu_eq⟩
            refine ⟨u, hu, 2, by omega, by omega, ?_⟩
            rw [← hw3_eq, ← hu_eq, step_0 u, step_eq u 1] at hvB; exact hvB
          · rcases Finset.mem_image.mp hw1 with ⟨u, hu, hu_eq⟩
            refine ⟨u, hu, 3, by omega, by omega, ?_⟩
            rw [← hw3_eq, ← hw1_eq, ← hu_eq, step_0 u, step_eq u 1, step_eq u 2] at hvB; exact hvB
        · rcases expand S1 hw2 with hw2_1 | ⟨w1, hw1, hw1_eq⟩
          · rcases Finset.mem_image.mp hw2_1 with ⟨u, hu, hu_eq⟩
            refine ⟨u, hu, 3, by omega, by omega, ?_⟩
            rw [← hw3_eq, ← hw2_eq, ← hu_eq, step_0 u, step_eq u 1, step_eq u 2] at hvB; exact hvB
          · rcases Finset.mem_image.mp hw1 with ⟨u, hu, hu_eq⟩
            refine ⟨u, hu, 4, by omega, by omega, ?_⟩
            rw [← hw3_eq, ← hw2_eq, ← hw1_eq, ← hu_eq, step_0 u, step_eq u 1, step_eq u 2, step_eq u 3] at hvB
            exact hvB
    · exfalso
      rw [not_not] at hhit
      have hsub_compl : S4.card + B.card ≤ r := by
        have hle := Finset.card_union_of_disjoint hhit
        have huniv : (S4 ∪ B).card ≤ r := by simpa using Finset.card_le_univ (S4 ∪ B)
        omega
      have hS4_lt : S4.card < r := by have := hB.card_pos; omega
      have hS3_le : S3.card ≤ S4.card := Finset.card_le_card Finset.subset_union_left
      have hS2_le : S2.card ≤ S3.card := Finset.card_le_card Finset.subset_union_left
      have hS1_le : S1.card ≤ S2.card := Finset.card_le_card Finset.subset_union_left
      have step_grow : ∀ S : Finset (Fin r), S.Nonempty → S.card < r →
          S.card + 1 ≤ (S ∪ S.image step).card := by
        intro S hSne hSlt
        have hS_ne_univ : S ≠ Finset.univ := by
          intro heq; rw [heq, Finset.card_univ, Fintype.card_fin] at hSlt; omega
        have hnotfix : S.image step ≠ S := fun h => hS_ne_univ (finset_shift1_fixed (by omega) S hSne h)
        have hnot_sub : ¬ S.image step ⊆ S := by
          intro hsub
          exact hnotfix (Finset.eq_of_subset_of_card_le hsub
            (by rw [Finset.card_image_of_injective S hstep_inj]))
        rcases Finset.not_subset.mp hnot_sub with ⟨y, hy1, hy2⟩
        have hss : insert y S ⊆ S ∪ S.image step := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hzS
          · exact Finset.mem_union_right _ hy1
          · exact Finset.mem_union_left _ hzS
        have hlt := Finset.card_le_card hss
        rw [Finset.card_insert_of_notMem hy2] at hlt
        exact hlt
      have h12 : S1.card + 1 ≤ S2.card := step_grow S1 hS1_ne (by omega)
      have h23 : S2.card + 1 ≤ S3.card := step_grow S2 (hS1_ne.mono Finset.subset_union_left) (by omega)
      have h34 : S3.card + 1 ≤ S4.card :=
        step_grow S3 (hS1_ne.mono (Finset.subset_union_left.trans Finset.subset_union_left)) (by omega)
      omega

private lemma finset_shift3_not_half {r : ℕ} (hr : 4 ≤ r) (A : Finset (Fin r))
    (hfix : ∀ j : Fin r, j ∈ A ↔ (⟨(j.1 + 3) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) ∈ A) :
    2 * A.card ≠ r := by
  intro hhalf
  by_cases h3 : 3 ∣ r
  · rcases h3 with ⟨q, rfl⟩
    have hq : 2 ≤ q := by omega
    have hmod_inv : ∀ j : Fin (3 * q), ∀ t : ℕ,
        j ∈ A ↔ (⟨(j.1 + 3 * t) % (3 * q), Nat.mod_lt _ (by omega)⟩ : Fin (3 * q)) ∈ A := by
      intro j t
      induction t generalizing j with
      | zero =>
        have h0 : (⟨(j.1 + 3 * 0) % (3 * q), Nat.mod_lt _ (by omega)⟩ : Fin (3 * q)) = j := by
          ext; simp [Nat.mod_eq_of_lt j.isLt]
        rw [h0]
      | succ t ih =>
        have h1 := hfix j
        have h2 := ih ⟨(j.1 + 3) % (3 * q), Nat.mod_lt _ (by omega)⟩
        have heq : (⟨(((j.1 + 3) % (3 * q)) + 3 * t) % (3 * q), Nat.mod_lt _ (by omega)⟩ : Fin (3 * q)) =
            ⟨(j.1 + 3 * (t + 1)) % (3 * q), Nat.mod_lt _ (by omega)⟩ := by
          ext; dsimp; rw [Nat.mod_add_mod, show j.1 + 3 + 3 * t = j.1 + 3 * (t + 1) by ring]
        rw [heq] at h2
        exact h1.trans h2
    have hcoset : ∀ c : Fin 3, (∀ j : Fin (3 * q), j.1 % 3 = c.1 → j ∈ A) ∨
        (∀ j : Fin (3 * q), j.1 % 3 = c.1 → j ∉ A) := by
      intro c
      let j0 : Fin (3 * q) := ⟨c.1, by have := c.isLt; omega⟩
      by_cases hj0 : j0 ∈ A
      · left
        intro j hj
        have hqdiv : j.1 = c.1 + 3 * (j.1 / 3) := by omega
        have hmem := (hmod_inv j0 (j.1 / 3)).mp hj0
        have heq : (⟨(j0.1 + 3 * (j.1 / 3)) % (3 * q), Nat.mod_lt _ (by omega)⟩ : Fin (3 * q)) = j := by
          ext; dsimp [j0]; rw [← hqdiv, Nat.mod_eq_of_lt j.isLt]
        rw [heq] at hmem
        exact hmem
      · right
        intro j hj hmem
        have hqdiv : j.1 = c.1 + 3 * (j.1 / 3) := by omega
        have heq : (⟨(j0.1 + 3 * (j.1 / 3)) % (3 * q), Nat.mod_lt _ (by omega)⟩ : Fin (3 * q)) = j := by
          ext; dsimp [j0]; rw [← hqdiv, Nat.mod_eq_of_lt j.isLt]
        rw [← heq] at hmem
        exact hj0 ((hmod_inv j0 (j.1 / 3)).mpr hmem)
    let f : Fin 3 → ℕ := fun c => if (⟨c.1, by have := c.isLt; omega⟩ : Fin (3 * q)) ∈ A then q else 0
    have hsplit : A.card = ∑ c : Fin 3, (A.filter (fun j : Fin (3 * q) => j.1 % 3 = c.1)).card := by
      rw [← Finset.card_biUnion]
      · refine congrArg Finset.card ?_
        ext j
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
        exact ⟨fun hj => ⟨⟨j.1 % 3, Nat.mod_lt _ (by omega)⟩, hj, rfl⟩, fun ⟨_, hj, _⟩ => hj⟩
      · intro c1 _ c2 _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_filter] at hj1 hj2
        exact hne (Fin.ext (by omega))
    have hpart : ∀ c : Fin 3, (A.filter (fun j : Fin (3 * q) => j.1 % 3 = c.1)).card = f c := by
      intro c
      let j0 : Fin (3 * q) := ⟨c.1, by have := c.isLt; omega⟩
      dsimp [f]
      rcases hcoset c with hall | hnone
      · have hj0 : j0 ∈ A := hall j0 (Nat.mod_eq_of_lt c.isLt)
        rw [if_pos hj0]
        have hfilt : A.filter (fun j : Fin (3 * q) => j.1 % 3 = c.1) =
            (Finset.univ : Finset (Fin q)).image (fun t => ⟨c.1 + 3 * t.1, by have := c.isLt; have := t.isLt; omega⟩) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨_, hj⟩
            exact ⟨⟨j.1 / 3, by have := j.isLt; omega⟩, Fin.ext (by dsimp; omega)⟩
          · rintro ⟨t, rfl⟩
            refine ⟨hall _ ?_, ?_⟩ <;> dsimp <;> have := c.isLt <;> omega
        rw [hfilt, Finset.card_image_of_injective _ (fun a b hab => by ext; have := congrArg Fin.val hab; dsimp at this; omega),
          Finset.card_univ, Fintype.card_fin]
      · have hj0 : j0 ∉ A := hnone j0 (Nat.mod_eq_of_lt c.isLt)
        rw [if_neg hj0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j hjA hj
        exact hnone j hj hjA
    rw [hsplit] at hhalf
    simp_rw [hpart] at hhalf
    have hsum_val : (∑ c : Fin 3, f c) = f 0 + f 1 + f 2 := by
      rw [Fin.sum_univ_three]
    rw [hsum_val] at hhalf
    dsimp [f] at hhalf
    split_ifs at hhalf <;> omega
  · have hmod3 : r % 3 = 1 ∨ r % 3 = 2 := by omega
    let m : ℕ := if r % 3 = 1 then (2 * r + 1) / 3 else (r + 1) / 3
    have hm3 : (3 * m) % r = 1 := by
      dsimp [m]
      rcases hmod3 with h1 | h2
      · rw [if_pos h1, show 3 * ((2 * r + 1) / 3) = 2 * r + 1 by omega,
          show 2 * r + 1 = 1 + r * 2 by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      · rw [if_neg (by omega), show 3 * ((r + 1) / 3) = r + 1 by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hstep3 : ∀ t : ℕ, ∀ j : Fin r,
        j ∈ A ↔ (⟨(j.1 + 3 * t) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) ∈ A := by
      intro t
      induction t with
      | zero =>
        intro j
        have h0 : (⟨(j.1 + 3 * 0) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = j := by
          ext; simp [Nat.mod_eq_of_lt j.isLt]
        rw [h0]
      | succ t ih =>
        intro j
        have h1 := hfix j
        have h2 := ih ⟨(j.1 + 3) % r, Nat.mod_lt _ (by omega)⟩
        have heq : (⟨(((j.1 + 3) % r) + 3 * t) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) =
            ⟨(j.1 + 3 * (t + 1)) % r, Nat.mod_lt _ (by omega)⟩ := by
          ext; dsimp; rw [Nat.mod_add_mod, show j.1 + 3 + 3 * t = j.1 + 3 * (t + 1) by ring]
        rw [heq] at h2
        exact h1.trans h2
    have hstep1 : ∀ j : Fin r, j ∈ A ↔ (⟨(j.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) ∈ A := by
      intro j
      have h := hstep3 m j
      have heq : (⟨(j.1 + 3 * m) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) =
          ⟨(j.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ := by
        ext; dsimp; rw [Nat.add_mod j.1 (3 * m) r, hm3, Nat.mod_add_mod]
      rw [heq] at h
      exact h
    have hfix_set : A.image (fun u => (⟨(u.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r)) = A := by
      ext v
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact (hstep1 u).mp hu
      · intro hv
        let u : Fin r := ⟨(v.1 + (r - 1)) % r, Nat.mod_lt _ (by omega)⟩
        have hu_next : (⟨(u.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = v := by
          ext; dsimp [u]; rw [Nat.mod_add_mod, show v.1 + (r - 1) + 1 = v.1 + r by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
        refine ⟨u, ?_, hu_next⟩
        rw [hstep1 u, hu_next]
        exact hv
    by_cases hAne : A.Nonempty
    · have hfull := finset_shift1_fixed (by omega) A hAne hfix_set
      rw [hfull, Finset.card_univ, Fintype.card_fin] at hhalf
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hAne
      rw [hAne, Finset.card_empty] at hhalf
      omega

private lemma odd_succ_no_skip3 {V : Type*} {G : SimpleGraph V} {r : ℕ} (hr : 3 ≤ r)
    {c : Fin (2 * r) → V} (hc : IsCycleMap G (2 * r) c)
    (hnoG : ¬ cycleGraph (2 * r - 1) ⊑ G)
    {z : V} (hz : z ∉ Set.range c) (i : Fin (2 * r))
    (hadj1 : G.Adj z (c i))
    (hadj2 : G.Adj z (c ⟨(i.1 + 3) % (2 * r), Nat.mod_lt _ (by omega)⟩)) : False := by
  let s : Fin (2 * r) := ⟨(i.1 + 3) % (2 * r), Nat.mod_lt _ (by omega)⟩
  let c0 : Fin (2 * r) → V := fun j => c ⟨(s.1 + j.1) % (2 * r), Nat.mod_lt _ (by omega)⟩
  have hc0 : IsCycleMap G (2 * r) c0 := isCycleMap_rotate hc s
  have hc0_eq : ∀ j : Fin (2 * r), c0 j = c ⟨(i.1 + 3 + j.1) % (2 * r), Nat.mod_lt _ (by omega)⟩ := by
    intro j; dsimp [c0, s]; congr 1; ext; dsimp; rw [Nat.mod_add_mod]
  let f : Fin (2 * r - 1) → V := fun k =>
    if k.1 < 2 * r - 2 then c0 ⟨k.1 % (2 * r), Nat.mod_lt _ (by omega)⟩ else z
  have hf : Function.Injective f := by
    intro a b hab
    have ha_lt := a.isLt; have hb_lt := b.isLt
    dsimp [f] at hab
    by_cases ha : a.1 < 2 * r - 2 <;> by_cases hb : b.1 < 2 * r - 2
    · rw [if_pos ha, if_pos hb] at hab
      have h := congrArg Fin.val (hc0.2.1 hab); dsimp at h
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
      ext; exact h
    · rw [if_pos ha, if_neg hb] at hab
      exfalso; apply hz; rw [← hab, hc0_eq]; exact ⟨_, rfl⟩
    · rw [if_neg ha, if_pos hb] at hab
      exfalso; apply hz; rw [hab, hc0_eq]; exact ⟨_, rfl⟩
    · ext; omega
  apply hnoG (cycleGraph_of_fin (by omega) f hf ?_)
  intro k
  have hk := k.isLt
  let next : Fin (2 * r - 1) := ⟨(k.1 + 1) % (2 * r - 1), Nat.mod_lt _ (by omega)⟩
  change G.Adj (f k) (f next)
  by_cases hk1 : k.1 < 2 * r - 3
  · have hn1 : next.1 = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
    have hfk : f k = c0 ⟨k.1, by omega⟩ := by
      dsimp [f]; rw [if_pos (by omega)]; congr 1; ext; dsimp; exact Nat.mod_eq_of_lt (by omega)
    have hfnext : f next = c0 ⟨k.1 + 1, by omega⟩ := by
      dsimp [f]; rw [if_pos (by omega)]; congr 1; ext; dsimp; rw [hn1, Nat.mod_eq_of_lt (by omega)]
    rw [hfk, hfnext]
    refine adj_congr_fin c0 rfl ?_ (hc0.2.2 ⟨k.1, by omega⟩)
    dsimp; rw [Nat.mod_eq_of_lt (by omega)]
  · by_cases hk2 : k.1 = 2 * r - 3
    · have hn1 : next.1 = 2 * r - 2 := by
        dsimp [next]; rw [show k.1 + 1 = 2 * r - 2 by omega, Nat.mod_eq_of_lt (by omega)]
      have hmodk : k.1 % (2 * r) = k.1 := Nat.mod_eq_of_lt (by omega)
      have hfk : f k = c ⟨i.1, by omega⟩ := by
        dsimp [f]; rw [if_pos (by omega), hc0_eq]; congr 1; ext; dsimp
        rw [hmodk, show i.1 + 3 + k.1 = i.1 + 2 * r by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      have hfnext : f next = z := by dsimp [f]; rw [if_neg (by omega)]
      rw [hfk, hfnext]; exact hadj1.symm
    · have hn1 : next.1 = 0 := by
        dsimp [next]; rw [show k.1 + 1 = 2 * r - 1 by omega, Nat.mod_self]
      have hfk : f k = z := by dsimp [f]; rw [if_neg (by omega)]
      have hfnext : f next = c ⟨(i.1 + 3) % (2 * r), Nat.mod_lt _ (by omega)⟩ := by
        dsimp [f]; rw [if_pos (by omega), hc0_eq]; congr 1; ext; dsimp; rw [hn1, Nat.zero_mod, add_zero]
      rw [hfk, hfnext]; exact hadj2

private lemma odd_succ_no_skip4 {V : Type*} {G : SimpleGraph V} {r : ℕ} (hr : 3 ≤ r)
    {c : Fin (2 * r) → V} (hc : IsCycleMap G (2 * r) c)
    (hnoG : ¬ cycleGraph (2 * r - 1) ⊑ G)
    {u v : V} (hu : u ∉ Set.range c) (hv : v ∉ Set.range c) (huv : u ≠ v)
    (i : Fin (2 * r)) (huc : G.Adj u (c i))
    (hvc : G.Adj v (c ⟨(i.1 + 4) % (2 * r), Nat.mod_lt _ (by omega)⟩)) : ¬ G.Adj u v := by
  intro hadj_uv
  let s : Fin (2 * r) := ⟨(i.1 + 4) % (2 * r), Nat.mod_lt _ (by omega)⟩
  let c0 : Fin (2 * r) → V := fun j => c ⟨(s.1 + j.1) % (2 * r), Nat.mod_lt _ (by omega)⟩
  have hc0 : IsCycleMap G (2 * r) c0 := isCycleMap_rotate hc s
  have hc0_eq : ∀ j : Fin (2 * r), c0 j = c ⟨(i.1 + 4 + j.1) % (2 * r), Nat.mod_lt _ (by omega)⟩ := by
    intro j; dsimp [c0, s]; congr 1; ext; dsimp; rw [Nat.mod_add_mod]
  let f : Fin (2 * r - 1) → V := fun k =>
    if k.1 < 2 * r - 3 then c0 ⟨k.1 % (2 * r), Nat.mod_lt _ (by omega)⟩
    else if k.1 = 2 * r - 3 then u else v
  have hf : Function.Injective f := by
    intro a b hab
    have ha_lt := a.isLt; have hb_lt := b.isLt
    dsimp [f] at hab
    by_cases ha1 : a.1 < 2 * r - 3 <;> by_cases hb1 : b.1 < 2 * r - 3
    · rw [if_pos ha1, if_pos hb1] at hab
      have h := congrArg Fin.val (hc0.2.1 hab); dsimp at h
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
      ext; exact h
    · rw [if_pos ha1, if_neg hb1] at hab
      by_cases hb2 : b.1 = 2 * r - 3
      · rw [if_pos hb2] at hab; exfalso; apply hu; rw [← hab, hc0_eq]; exact ⟨_, rfl⟩
      · rw [if_neg hb2] at hab; exfalso; apply hv; rw [← hab, hc0_eq]; exact ⟨_, rfl⟩
    · rw [if_neg ha1, if_pos hb1] at hab
      by_cases ha2 : a.1 = 2 * r - 3
      · rw [if_pos ha2] at hab; exfalso; apply hu; rw [hab, hc0_eq]; exact ⟨_, rfl⟩
      · rw [if_neg ha2] at hab; exfalso; apply hv; rw [hab, hc0_eq]; exact ⟨_, rfl⟩
    · rw [if_neg ha1, if_neg hb1] at hab
      by_cases ha2 : a.1 = 2 * r - 3 <;> by_cases hb2 : b.1 = 2 * r - 3
      · ext; omega
      · rw [if_pos ha2, if_neg hb2] at hab; exact (huv hab).elim
      · rw [if_neg ha2, if_pos hb2] at hab; exact (huv hab.symm).elim
      · ext; omega
  apply hnoG (cycleGraph_of_fin (by omega) f hf ?_)
  intro k
  have hk := k.isLt
  let next : Fin (2 * r - 1) := ⟨(k.1 + 1) % (2 * r - 1), Nat.mod_lt _ (by omega)⟩
  change G.Adj (f k) (f next)
  by_cases hk1 : k.1 < 2 * r - 4
  · have hn1 : next.1 = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
    have hfk : f k = c0 ⟨k.1, by omega⟩ := by
      dsimp [f]; rw [if_pos (by omega)]; congr 1; ext; dsimp; exact Nat.mod_eq_of_lt (by omega)
    have hfnext : f next = c0 ⟨k.1 + 1, by omega⟩ := by
      dsimp [f]; rw [if_pos (by omega)]; congr 1; ext; dsimp; rw [hn1, Nat.mod_eq_of_lt (by omega)]
    rw [hfk, hfnext]
    refine adj_congr_fin c0 rfl ?_ (hc0.2.2 ⟨k.1, by omega⟩)
    dsimp; rw [Nat.mod_eq_of_lt (by omega)]
  · by_cases hk2 : k.1 = 2 * r - 4
    · have hn1 : next.1 = 2 * r - 3 := by
        dsimp [next]; rw [show k.1 + 1 = 2 * r - 3 by omega, Nat.mod_eq_of_lt (by omega)]
      have hmodk : k.1 % (2 * r) = k.1 := Nat.mod_eq_of_lt (by omega)
      have hfk : f k = c ⟨i.1, by omega⟩ := by
        dsimp [f]; rw [if_pos (by omega), hc0_eq]; congr 1; ext; dsimp
        rw [hmodk, show i.1 + 4 + k.1 = i.1 + 2 * r by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      have hfnext : f next = u := by dsimp [f]; rw [if_neg (by omega), if_pos hn1]
      rw [hfk, hfnext]; exact huc.symm
    · by_cases hk3 : k.1 = 2 * r - 3
      · have hn1 : next.1 = 2 * r - 2 := by
          dsimp [next]; rw [show k.1 + 1 = 2 * r - 2 by omega, Nat.mod_eq_of_lt (by omega)]
        have hfk : f k = u := by dsimp [f]; rw [if_neg (by omega), if_pos hk3]
        have hfnext : f next = v := by dsimp [f]; rw [if_neg (by omega), if_neg (by omega)]
        rw [hfk, hfnext]; exact hadj_uv
      · have hn1 : next.1 = 0 := by
          dsimp [next]; rw [show k.1 + 1 = 2 * r - 1 by omega, Nat.mod_self]
        have hfk : f k = v := by dsimp [f]; rw [if_neg (by omega), if_neg (by omega)]
        have hfnext : f next = c ⟨(i.1 + 4) % (2 * r), Nat.mod_lt _ (by omega)⟩ := by
          dsimp [f]; rw [if_pos (by omega), hc0_eq]; congr 1; ext; dsimp; rw [hn1, Nat.zero_mod, add_zero]
        rw [hfk, hfnext]; exact hvc

private lemma odd_succ_no_skip5 {V : Type*} {G : SimpleGraph V} {r : ℕ} (hr : 3 ≤ r)
    {c : Fin (2 * r) → V} (hc : IsCycleMap G (2 * r) c)
    (hnoG : ¬ cycleGraph (2 * r - 1) ⊑ G)
    {x z y : V} (hx : x ∉ Set.range c) (hz : z ∉ Set.range c) (hy : y ∉ Set.range c)
    (hxz : x ≠ z) (hzy : z ≠ y) (hxy : x ≠ y) (i : Fin (2 * r))
    (hxc : G.Adj x (c i))
    (hyc : G.Adj y (c ⟨(i.1 + 5) % (2 * r), Nat.mod_lt _ (by omega)⟩))
    (h_xz : G.Adj x z) (h_zy : G.Adj z y) : False := by
  let s : Fin (2 * r) := ⟨(i.1 + 5) % (2 * r), Nat.mod_lt _ (by omega)⟩
  let c0 : Fin (2 * r) → V := fun j => c ⟨(s.1 + j.1) % (2 * r), Nat.mod_lt _ (by omega)⟩
  have hc0 : IsCycleMap G (2 * r) c0 := isCycleMap_rotate hc s
  have hc0_eq : ∀ j : Fin (2 * r), c0 j = c ⟨(i.1 + 5 + j.1) % (2 * r), Nat.mod_lt _ (by omega)⟩ := by
    intro j; dsimp [c0, s]; congr 1; ext; dsimp; rw [Nat.mod_add_mod]
  let f : Fin (2 * r - 1) → V := fun k =>
    if k.1 < 2 * r - 4 then c0 ⟨k.1 % (2 * r), Nat.mod_lt _ (by omega)⟩
    else if k.1 = 2 * r - 4 then x
    else if k.1 = 2 * r - 3 then z else y
  have hf : Function.Injective f := by
    intro a b hab
    have ha_lt := a.isLt; have hb_lt := b.isLt
    dsimp [f] at hab
    by_cases ha1 : a.1 < 2 * r - 4 <;> by_cases hb1 : b.1 < 2 * r - 4
    · rw [if_pos ha1, if_pos hb1] at hab
      have h := congrArg Fin.val (hc0.2.1 hab); dsimp at h
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
      ext; exact h
    · rw [if_pos ha1, if_neg hb1] at hab
      by_cases hb2 : b.1 = 2 * r - 4
      · rw [if_pos hb2] at hab; exfalso; apply hx; rw [← hab, hc0_eq]; exact ⟨_, rfl⟩
      · by_cases hb3 : b.1 = 2 * r - 3
        · rw [if_neg hb2, if_pos hb3] at hab; exfalso; apply hz; rw [← hab, hc0_eq]; exact ⟨_, rfl⟩
        · rw [if_neg hb2, if_neg hb3] at hab; exfalso; apply hy; rw [← hab, hc0_eq]; exact ⟨_, rfl⟩
    · rw [if_neg ha1, if_pos hb1] at hab
      by_cases ha2 : a.1 = 2 * r - 4
      · rw [if_pos ha2] at hab; exfalso; apply hx; rw [hab, hc0_eq]; exact ⟨_, rfl⟩
      · by_cases ha3 : a.1 = 2 * r - 3
        · rw [if_neg ha2, if_pos ha3] at hab; exfalso; apply hz; rw [hab, hc0_eq]; exact ⟨_, rfl⟩
        · rw [if_neg ha2, if_neg ha3] at hab; exfalso; apply hy; rw [hab, hc0_eq]; exact ⟨_, rfl⟩
    · rw [if_neg ha1, if_neg hb1] at hab
      by_cases ha2 : a.1 = 2 * r - 4 <;> by_cases hb2 : b.1 = 2 * r - 4
      · ext; omega
      · by_cases hb3 : b.1 = 2 * r - 3
        · rw [if_pos ha2, if_neg hb2, if_pos hb3] at hab; exact (hxz hab).elim
        · rw [if_pos ha2, if_neg hb2, if_neg hb3] at hab; exact (hxy hab).elim
      · by_cases ha3 : a.1 = 2 * r - 3
        · rw [if_neg ha2, if_pos ha3, if_pos hb2] at hab; exact (hxz hab.symm).elim
        · rw [if_neg ha2, if_neg ha3, if_pos hb2] at hab; exact (hxy hab.symm).elim
      · rw [if_neg ha2, if_neg hb2] at hab
        by_cases ha3 : a.1 = 2 * r - 3 <;> by_cases hb3 : b.1 = 2 * r - 3
        · ext; omega
        · rw [if_pos ha3, if_neg hb3] at hab; exact (hzy hab).elim
        · rw [if_neg ha3, if_pos hb3] at hab; exact (hzy hab.symm).elim
        · ext; omega
  apply hnoG (cycleGraph_of_fin (by omega) f hf ?_)
  intro k
  have hk := k.isLt
  let next : Fin (2 * r - 1) := ⟨(k.1 + 1) % (2 * r - 1), Nat.mod_lt _ (by omega)⟩
  change G.Adj (f k) (f next)
  by_cases hk1 : k.1 < 2 * r - 5
  · have hn1 : next.1 = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
    have hfk : f k = c0 ⟨k.1, by omega⟩ := by
      dsimp [f]; rw [if_pos (by omega)]; congr 1; ext; dsimp; exact Nat.mod_eq_of_lt (by omega)
    have hfnext : f next = c0 ⟨k.1 + 1, by omega⟩ := by
      dsimp [f]; rw [if_pos (by omega)]; congr 1; ext; dsimp; rw [hn1, Nat.mod_eq_of_lt (by omega)]
    rw [hfk, hfnext]
    refine adj_congr_fin c0 rfl ?_ (hc0.2.2 ⟨k.1, by omega⟩)
    dsimp; rw [Nat.mod_eq_of_lt (by omega)]
  · by_cases hk2 : k.1 = 2 * r - 5
    · have hn1 : next.1 = 2 * r - 4 := by
        dsimp [next]; rw [show k.1 + 1 = 2 * r - 4 by omega, Nat.mod_eq_of_lt (by omega)]
      have hmodk : k.1 % (2 * r) = k.1 := Nat.mod_eq_of_lt (by omega)
      have hfk : f k = c ⟨i.1, by omega⟩ := by
        dsimp [f]; rw [if_pos (by omega), hc0_eq]; congr 1; ext; dsimp
        rw [hmodk, show i.1 + 5 + k.1 = i.1 + 2 * r by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      have hfnext : f next = x := by dsimp [f]; rw [if_neg (by omega), if_pos hn1]
      rw [hfk, hfnext]; exact hxc.symm
    · by_cases hk3 : k.1 = 2 * r - 4
      · have hn1 : next.1 = 2 * r - 3 := by
          dsimp [next]; rw [show k.1 + 1 = 2 * r - 3 by omega, Nat.mod_eq_of_lt (by omega)]
        have hfk : f k = x := by dsimp [f]; rw [if_neg (by omega), if_pos hk3]
        have hfnext : f next = z := by dsimp [f]; rw [if_neg (by omega), if_neg (by omega), if_pos hn1]
        rw [hfk, hfnext]; exact h_xz
      · by_cases hk4 : k.1 = 2 * r - 3
        · have hn1 : next.1 = 2 * r - 2 := by
            dsimp [next]; rw [show k.1 + 1 = 2 * r - 2 by omega, Nat.mod_eq_of_lt (by omega)]
          have hfk : f k = z := by dsimp [f]; rw [if_neg (by omega), if_neg (by omega), if_pos hk4]
          have hfnext : f next = y := by dsimp [f]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          rw [hfk, hfnext]; exact h_zy
        · have hn1 : next.1 = 0 := by
            dsimp [next]; rw [show k.1 + 1 = 2 * r - 1 by omega, Nat.mod_self]
          have hfk : f k = y := by dsimp [f]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          have hfnext : f next = c ⟨(i.1 + 5) % (2 * r), Nat.mod_lt _ (by omega)⟩ := by
            dsimp [f]; rw [if_pos (by omega), hc0_eq]; congr 1; ext; dsimp; rw [hn1, Nat.zero_mod, add_zero]
          rw [hfk, hfnext]; exact hyc

private lemma odd_succ_bridge_cycle {V : Type*} {G : SimpleGraph V} {r : ℕ} (hr : 3 ≤ r)
    {c : Fin (2 * r) → V}
    (e0 e1 : Fin r → V) (he0_inj : Function.Injective e0) (he1_inj : Function.Injective e1)
    (he01_disj : ∀ a b : Fin r, e0 a ≠ e1 b)
    (he0_adj : ∀ j : Fin r, Gᶜ.Adj (e0 j) (e0 ⟨(j.1 + 1) % r, Nat.mod_lt _ (by omega)⟩))
    (he1_adj : ∀ j : Fin r, Gᶜ.Adj (e1 j) (e1 ⟨(j.1 + 1) % r, Nat.mod_lt _ (by omega)⟩))
    (he0_in : ∀ j, e0 j ∈ Set.range c) (he1_in : ∀ j, e1 j ∈ Set.range c)
    (hnoGc : ¬ cycleGraph (2 * r - 1) ⊑ Gᶜ)
    {x y : V} (hxy : x ≠ y) (hx : x ∉ Set.range c) (hy : y ∉ Set.range c)
    (L0 L1 : ℕ) (hL0a : 1 ≤ L0) (hL0b : L0 ≤ r) (hL1a : 1 ≤ L1) (hL1b : L1 ≤ r)
    (hLsum : L0 + L1 = 2 * r - 3)
    (u0 : Fin r) (hu0 : Gᶜ.Adj x (e0 u0))
    (hv0 : Gᶜ.Adj y (e0 ⟨(u0.1 + (L0 - 1)) % r, Nat.mod_lt _ (by omega)⟩))
    (u1 : Fin r) (hu1 : Gᶜ.Adj y (e1 u1))
    (hv1 : Gᶜ.Adj x (e1 ⟨(u1.1 + (L1 - 1)) % r, Nat.mod_lt _ (by omega)⟩)) : False := by
  let f : Fin (2 * r - 1) → V := fun k =>
    if k.1 = 0 then x
    else if k.1 ≤ L0 then e0 ⟨(u0.1 + (k.1 - 1)) % r, Nat.mod_lt _ (by omega)⟩
    else if k.1 = L0 + 1 then y
    else e1 ⟨(u1.1 + (k.1 - (L0 + 2))) % r, Nat.mod_lt _ (by omega)⟩
  have hf : Function.Injective f := by
    intro a b hab
    have ha := a.isLt; have hb := b.isLt
    dsimp [f] at hab
    by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0
    · ext; omega
    · rw [if_pos ha0, if_neg hb0] at hab
      by_cases hb1 : b.1 ≤ L0
      · rw [if_pos hb1] at hab; exfalso; apply hx; rw [hab]; exact he0_in _
      · by_cases hb2 : b.1 = L0 + 1
        · rw [if_neg hb1, if_pos hb2] at hab; exact (hxy hab).elim
        · rw [if_neg hb1, if_neg hb2] at hab; exfalso; apply hx; rw [hab]; exact he1_in _
    · rw [if_neg ha0, if_pos hb0] at hab
      by_cases ha1 : a.1 ≤ L0
      · rw [if_pos ha1] at hab; exfalso; apply hx; rw [← hab]; exact he0_in _
      · by_cases ha2 : a.1 = L0 + 1
        · rw [if_neg ha1, if_pos ha2] at hab; exact (hxy hab.symm).elim
        · rw [if_neg ha1, if_neg ha2] at hab; exfalso; apply hx; rw [← hab]; exact he1_in _
    · rw [if_neg ha0, if_neg hb0] at hab
      by_cases ha1 : a.1 ≤ L0 <;> by_cases hb1 : b.1 ≤ L0
      · rw [if_pos ha1, if_pos hb1] at hab
        have h := congrArg Fin.val (he0_inj hab); dsimp at h
        have hd := add_mod_inj (by omega : a.1 - 1 < r) (by omega : b.1 - 1 < r) h
        ext; omega
      · rw [if_pos ha1, if_neg hb1] at hab
        by_cases hb2 : b.1 = L0 + 1
        · rw [if_pos hb2] at hab; exfalso; apply hy; rw [← hab]; exact he0_in _
        · rw [if_neg hb2] at hab; exact (he01_disj _ _ hab).elim
      · rw [if_neg ha1, if_pos hb1] at hab
        by_cases ha2 : a.1 = L0 + 1
        · rw [if_pos ha2] at hab; exfalso; apply hy; rw [hab]; exact he0_in _
        · rw [if_neg ha2] at hab; exact (he01_disj _ _ hab.symm).elim
      · rw [if_neg ha1, if_neg hb1] at hab
        by_cases ha2 : a.1 = L0 + 1 <;> by_cases hb2 : b.1 = L0 + 1
        · ext; omega
        · rw [if_pos ha2, if_neg hb2] at hab; exfalso; apply hy; rw [hab]; exact he1_in _
        · rw [if_neg ha2, if_pos hb2] at hab; exfalso; apply hy; rw [← hab]; exact he1_in _
        · rw [if_neg ha2, if_neg hb2] at hab
          have h := congrArg Fin.val (he1_inj hab); dsimp at h
          have hd := add_mod_inj (by omega : a.1 - (L0 + 2) < r) (by omega : b.1 - (L0 + 2) < r) h
          ext; omega
  apply hnoGc (cycleGraph_of_fin (by omega) f hf ?_)
  intro k
  have hk := k.isLt
  let next : Fin (2 * r - 1) := ⟨(k.1 + 1) % (2 * r - 1), Nat.mod_lt _ (by omega)⟩
  change Gᶜ.Adj (f k) (f next)
  by_cases hk0 : k.1 = 0
  · have hn1 : next.1 = 1 := by dsimp [next]; rw [hk0]; exact Nat.mod_eq_of_lt (by omega)
    have hfk : f k = x := by dsimp [f]; rw [if_pos hk0]
    have hfnext : f next = e0 u0 := by
      dsimp [f]; rw [if_neg (by omega), if_pos (by omega)]
      congr 1; ext; dsimp; rw [hn1, Nat.sub_self, add_zero, Nat.mod_eq_of_lt u0.isLt]
    rw [hfk, hfnext]; exact hu0
  · by_cases hk1 : k.1 < L0
    · have hn1 : next.1 = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have hfk : f k = e0 ⟨(u0.1 + (k.1 - 1)) % r, Nat.mod_lt _ (by omega)⟩ := by
        dsimp [f]; rw [if_neg hk0, if_pos (by omega)]
      have hfnext : f next = e0 ⟨(((u0.1 + (k.1 - 1)) % r) + 1) % r, Nat.mod_lt _ (by omega)⟩ := by
        dsimp [f]; rw [if_neg (by omega), if_pos (by omega)]
        congr 1; ext; dsimp; rw [hn1, Nat.mod_add_mod, show u0.1 + (k.1 - 1) + 1 = u0.1 + (k.1 + 1 - 1) by omega]
      rw [hfk, hfnext]; exact he0_adj _
    · by_cases hk2 : k.1 = L0
      · have hn1 : next.1 = L0 + 1 := by
          dsimp [next]; rw [hk2]; exact Nat.mod_eq_of_lt (by omega)
        have hfk : f k = e0 ⟨(u0.1 + (L0 - 1)) % r, Nat.mod_lt _ (by omega)⟩ := by
          dsimp [f]; rw [if_neg hk0, if_pos (by omega)]; congr 1; ext; dsimp; rw [hk2]
        have hfnext : f next = y := by
          dsimp [f]; rw [if_neg (by omega), if_neg (by omega), if_pos hn1]
        rw [hfk, hfnext]; exact hv0.symm
      · by_cases hk3 : k.1 = L0 + 1
        · have hn1 : next.1 = L0 + 2 := by
            dsimp [next]; rw [hk3]; exact Nat.mod_eq_of_lt (by omega)
          have hfk : f k = y := by
            dsimp [f]; rw [if_neg (by omega), if_neg (by omega), if_pos hk3]
          have hfnext : f next = e1 u1 := by
            dsimp [f]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
            congr 1; ext; dsimp; rw [hn1, Nat.sub_self, add_zero, Nat.mod_eq_of_lt u1.isLt]
          rw [hfk, hfnext]; exact hu1
        · by_cases hk4 : k.1 < 2 * r - 2
          · have hn1 : next.1 = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
            have hfk : f k = e1 ⟨(u1.1 + (k.1 - (L0 + 2))) % r, Nat.mod_lt _ (by omega)⟩ := by
              dsimp [f]; rw [if_neg hk0, if_neg (by omega), if_neg (by omega)]
            have hfnext : f next = e1 ⟨(((u1.1 + (k.1 - (L0 + 2))) % r) + 1) % r, Nat.mod_lt _ (by omega)⟩ := by
              dsimp [f]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
              congr 1; ext; dsimp
              rw [hn1, Nat.mod_add_mod, show u1.1 + (k.1 - (L0 + 2)) + 1 = u1.1 + (k.1 + 1 - (L0 + 2)) by omega]
            rw [hfk, hfnext]; exact he1_adj _
          · have hn1 : next.1 = 0 := by
              dsimp [next]; rw [show k.1 + 1 = 2 * r - 1 by omega, Nat.mod_self]
            have hfk : f k = e1 ⟨(u1.1 + (L1 - 1)) % r, Nat.mod_lt _ (by omega)⟩ := by
              dsimp [f]; rw [if_neg hk0, if_neg (by omega), if_neg (by omega)]
              congr 1; ext; dsimp; rw [show k.1 - (L0 + 2) = L1 - 1 by omega]
            have hfnext : f next = x := by dsimp [f]; rw [if_pos hn1]
            rw [hfk, hfnext]; exact hv1.symm

private lemma odd_succ_path_plus_cycle {V : Type*} {G : SimpleGraph V} {r : ℕ} (hr : 3 ≤ r)
    {c : Fin (2 * r) → V} (hnoGc : ¬ cycleGraph (2 * r - 1) ⊑ Gᶜ)
    (s : Fin (r - 1) → V) (hs_inj : Function.Injective s) (hs_out : ∀ a, s a ∉ Set.range c)
    (hs_adj : ∀ a : Fin (r - 1), (ha : a.1 + 1 < r - 1) → Gᶜ.Adj (s a) (s ⟨a.1 + 1, ha⟩))
    (e : Fin r → V) (he_inj : Function.Injective e)
    (he_adj : ∀ j : Fin r, Gᶜ.Adj (e j) (e ⟨(j.1 + 1) % r, Nat.mod_lt _ (by omega)⟩))
    (he_in_c : ∀ j, e j ∈ Set.range c)
    (u : Fin r) (hu_end : Gᶜ.Adj (s ⟨r - 2, by omega⟩) (e u))
    (hu_start : Gᶜ.Adj (e ⟨(u.1 + (r - 1)) % r, Nat.mod_lt _ (by omega)⟩) (s ⟨0, by omega⟩)) :
    False := by
  let f : Fin (2 * r - 1) → V := fun k =>
    if k.1 < r - 1 then s ⟨k.1 % (r - 1), Nat.mod_lt _ (by omega)⟩
    else e ⟨(u.1 + (k.1 - (r - 1))) % r, Nat.mod_lt _ (by omega)⟩
  have hf : Function.Injective f := by
    intro a b hab
    have ha := a.isLt; have hb := b.isLt
    dsimp [f] at hab
    by_cases ha1 : a.1 < r - 1 <;> by_cases hb1 : b.1 < r - 1
    · rw [if_pos ha1, if_pos hb1] at hab
      have h := congrArg Fin.val (hs_inj hab); dsimp at h
      rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at h; ext; exact h
    · rw [if_pos ha1, if_neg hb1] at hab
      exfalso; apply hs_out ⟨a.1 % (r - 1), Nat.mod_lt _ (by omega)⟩; rw [hab]; exact he_in_c _
    · rw [if_neg ha1, if_pos hb1] at hab
      exfalso; apply hs_out ⟨b.1 % (r - 1), Nat.mod_lt _ (by omega)⟩; rw [← hab]; exact he_in_c _
    · rw [if_neg ha1, if_neg hb1] at hab
      have h := congrArg Fin.val (he_inj hab); dsimp at h
      have hd := add_mod_inj (by omega : a.1 - (r - 1) < r) (by omega : b.1 - (r - 1) < r) h
      ext; omega
  apply hnoGc (cycleGraph_of_fin (by omega) f hf ?_)
  intro k
  have hk := k.isLt
  let next : Fin (2 * r - 1) := ⟨(k.1 + 1) % (2 * r - 1), Nat.mod_lt _ (by omega)⟩
  change Gᶜ.Adj (f k) (f next)
  by_cases hk1 : k.1 < r - 2
  · have hn1 : next.1 = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
    have hfk : f k = s ⟨k.1, by omega⟩ := by
      dsimp [f]; rw [if_pos (by omega)]; congr 1; ext; dsimp; exact Nat.mod_eq_of_lt (by omega)
    have hfnext : f next = s ⟨k.1 + 1, by omega⟩ := by
      have hmodn : next.1 % (r - 1) = k.1 + 1 := by rw [hn1, Nat.mod_eq_of_lt (by omega)]
      dsimp [f]; rw [if_pos (by rw [hn1]; omega)]; congr 1; ext; exact hmodn
    have hk_lt1 : k.1 < r - 1 := Nat.lt_trans hk1 (by omega)
    have hk_lt2 : k.1 + 1 < r - 1 := Nat.add_lt_of_lt_sub hk1
    rw [hfk, hfnext]; exact hs_adj ⟨k.1, hk_lt1⟩ hk_lt2
  · by_cases hk2 : k.1 = r - 2
    · have hn1 : next.1 = r - 1 := by
        dsimp [next]; rw [show k.1 + 1 = r - 1 by omega, Nat.mod_eq_of_lt (by omega)]
      have hfk : f k = s ⟨r - 2, by omega⟩ := by
        dsimp [f]; rw [if_pos (by omega)]; congr 1; ext; dsimp; rw [hk2, Nat.mod_eq_of_lt (by omega)]
      have hfnext : f next = e u := by
        dsimp [f]; rw [if_neg (by omega)]
        congr 1; ext; dsimp; rw [hn1, Nat.sub_self, add_zero, Nat.mod_eq_of_lt u.isLt]
      rw [hfk, hfnext]; exact hu_end
    · by_cases hk3 : k.1 < 2 * r - 2
      · have hn1 : next.1 = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
        have hfk : f k = e ⟨(u.1 + (k.1 - (r - 1))) % r, Nat.mod_lt _ (by omega)⟩ := by
          dsimp [f]; rw [if_neg (by omega)]
        have hfnext : f next = e ⟨(((u.1 + (k.1 - (r - 1))) % r) + 1) % r, Nat.mod_lt _ (by omega)⟩ := by
          dsimp [f]; rw [if_neg (by omega)]
          congr 1; ext; dsimp
          rw [hn1, Nat.mod_add_mod, show u.1 + (k.1 - (r - 1)) + 1 = u.1 + (k.1 + 1 - (r - 1)) by omega]
        rw [hfk, hfnext]; exact he_adj _
      · have hn1 : next.1 = 0 := by
          dsimp [next]; rw [show k.1 + 1 = 2 * r - 1 by omega, Nat.mod_self]
        have hfk : f k = e ⟨(u.1 + (r - 1)) % r, Nat.mod_lt _ (by omega)⟩ := by
          dsimp [f]; rw [if_neg (by omega)]
          congr 1; ext; dsimp; rw [show k.1 - (r - 1) = r - 1 by omega]
        have hfnext : f next = s ⟨0, by omega⟩ := by
          dsimp [f]; rw [if_pos (by omega)]; congr 1; ext; dsimp; rw [hn1, Nat.zero_mod]
        rw [hfk, hfnext]; exact hu_start

private lemma cycle_of_succ_odd (r : ℕ) (hr : 3 ≤ r) (G : SimpleGraph (Fin (4 * r - 3)))
    {c : Fin (2 * r) → Fin (4 * r - 3)} (hc : IsCycleMap G (2 * r) c) :
    cycleGraph (2 * r - 1) ⊑ G ∨ cycleGraph (2 * r - 1) ⊑ Gᶜ := by
  classical
  by_contra hno
  rcases not_or.mp hno with ⟨hnoG, hnoGc⟩
  have hno2 : ∀ i : Fin (2 * r), ¬ G.Adj (c i) (c ⟨(i.1 + 2) % (2 * r), Nat.mod_lt _ (by omega)⟩) := by
    intro i hi
    obtain ⟨c', hc'⟩ := cycle_shortcut_2 (by omega) hc i hi
    exact hnoG (cycleGraph_of_isCycleMap hc')
  let e0 : Fin r → Fin (4 * r - 3) := fun j => c ⟨2 * j.1, by have := j.isLt; omega⟩
  let e1 : Fin r → Fin (4 * r - 3) := fun j => c ⟨2 * j.1 + 1, by have := j.isLt; omega⟩
  have he0_inj : Function.Injective e0 := by
    intro a b hab; have h := congrArg Fin.val (hc.2.1 hab); dsimp at h; ext; omega
  have he1_inj : Function.Injective e1 := by
    intro a b hab; have h := congrArg Fin.val (hc.2.1 hab); dsimp at h; ext; omega
  have he01_disj : ∀ a b : Fin r, e0 a ≠ e1 b := by
    intro a b hab; have h := congrArg Fin.val (hc.2.1 hab); dsimp at h; omega
  have he0_adj : ∀ j : Fin r, Gᶜ.Adj (e0 j) (e0 ⟨(j.1 + 1) % r, Nat.mod_lt _ (by omega)⟩) := by
    intro j
    have hj := j.isLt
    have hne : j ≠ ⟨(j.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ := by
      intro heq; have h := congrArg Fin.val heq; dsimp at h
      rw [mod_sub_eq_of_lt (by omega) (by omega)] at h; split_ifs at h <;> omega
    refine ⟨he0_inj.ne hne, fun hadj => hno2 ⟨2 * j.1, by omega⟩ ?_⟩
    refine adj_congr_fin c rfl ?_ hadj
    dsimp; rw [mod_sub_eq_of_lt (by omega) (by omega), mod_sub_eq_of_lt (by omega) (by omega)]
    split_ifs <;> omega
  have he1_adj : ∀ j : Fin r, Gᶜ.Adj (e1 j) (e1 ⟨(j.1 + 1) % r, Nat.mod_lt _ (by omega)⟩) := by
    intro j
    have hj := j.isLt
    have hne : j ≠ ⟨(j.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ := by
      intro heq; have h := congrArg Fin.val heq; dsimp at h
      rw [mod_sub_eq_of_lt (by omega) (by omega)] at h; split_ifs at h <;> omega
    refine ⟨he1_inj.ne hne, fun hadj => hno2 ⟨2 * j.1 + 1, by omega⟩ ?_⟩
    refine adj_congr_fin c rfl ?_ hadj
    dsimp; rw [mod_sub_eq_of_lt (by omega) (by omega), mod_sub_eq_of_lt (by omega) (by omega)]
    split_ifs <;> omega
  let A0 : Fin (4 * r - 3) → Finset (Fin r) := fun z => Finset.univ.filter fun j => Gᶜ.Adj z (e0 j)
  let A1 : Fin (4 * r - 3) → Finset (Fin r) := fun z => Finset.univ.filter fun j => Gᶜ.Adj z (e1 j)
  let R : Finset (Fin (4 * r - 3)) := Finset.univ \ Finset.univ.image c
  have hR_mem : ∀ z, z ∈ R ↔ z ∉ Set.range c := fun z => by simp [R, Set.mem_range]
  have hR_card : R.card = 2 * r - 3 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ hc.2.1, Finset.card_univ, Fintype.card_fin]
    omega
  have hcover01 : ∀ z, z ∉ Set.range c → ∀ j : Fin r,
      j ∉ A0 z → (⟨(j.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) ∈ A1 z := by
    intro z hz j hj0
    rw [Finset.mem_filter] at hj0 ⊢
    have hnot : ¬ Gᶜ.Adj z (e0 j) := fun h => hj0 ⟨Finset.mem_univ _, h⟩
    have hne0 : z ≠ e0 j := fun h => hz ⟨_, h.symm⟩
    have hne1 : z ≠ e1 ⟨(j.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ := fun h => hz ⟨_, h.symm⟩
    rw [compl_adj, not_and_or, not_not] at hnot
    have hG0 : G.Adj z (e0 j) := not_not.mp (hnot.resolve_left hne0)
    refine ⟨Finset.mem_univ _, hne1, fun hG1 => ?_⟩
    refine odd_succ_no_skip3 hr hc hnoG hz ⟨2 * j.1, by have := j.isLt; omega⟩ hG0 ?_
    have he1_eq : e1 ⟨(j.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ =
        c ⟨((⟨2 * j.1, by have := j.isLt; omega⟩ : Fin (2 * r)).1 + 3) % (2 * r), Nat.mod_lt _ (by omega)⟩ := by
      dsimp [e1]; congr 1; ext; dsimp; have hj := j.isLt
      rw [mod_sub_eq_of_lt (by omega) (by omega), mod_sub_eq_of_lt (by omega) (by omega)]
      split_ifs <;> omega
    rw [← he1_eq]; exact hG1
  have hcover10 : ∀ z, z ∉ Set.range c → ∀ j : Fin r,
      j ∉ A1 z → (⟨(j.1 + 2) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) ∈ A0 z := by
    intro z hz j hj1
    rw [Finset.mem_filter] at hj1 ⊢
    have hnot : ¬ Gᶜ.Adj z (e1 j) := fun h => hj1 ⟨Finset.mem_univ _, h⟩
    have hne1 : z ≠ e1 j := fun h => hz ⟨_, h.symm⟩
    have hne0 : z ≠ e0 ⟨(j.1 + 2) % r, Nat.mod_lt _ (by omega)⟩ := fun h => hz ⟨_, h.symm⟩
    rw [compl_adj, not_and_or, not_not] at hnot
    have hG1 : G.Adj z (e1 j) := not_not.mp (hnot.resolve_left hne1)
    refine ⟨Finset.mem_univ _, hne0, fun hG0 => ?_⟩
    refine odd_succ_no_skip3 hr hc hnoG hz ⟨2 * j.1 + 1, by have := j.isLt; omega⟩ hG1 ?_
    have he0_eq : e0 ⟨(j.1 + 2) % r, Nat.mod_lt _ (by omega)⟩ =
        c ⟨((⟨2 * j.1 + 1, by have := j.isLt; omega⟩ : Fin (2 * r)).1 + 3) % (2 * r), Nat.mod_lt _ (by omega)⟩ := by
      dsimp [e0]; congr 1; ext; dsimp; have hj := j.isLt
      rw [mod_sub_eq_of_lt (by omega) (by omega), mod_sub_eq_of_lt (by omega) (by omega)]
      split_ifs <;> omega
    rw [← he0_eq]; exact hG0
  have hsum_A : ∀ z, z ∉ Set.range c → r ≤ (A0 z).card + (A1 z).card := by
    intro z hz
    let sh : Fin r → Fin r := fun j => ⟨(j.1 + 1) % r, Nat.mod_lt _ (by omega)⟩
    have hsh_inj : Function.Injective sh := by
      intro a b hab; have hval := congrArg Fin.val hab; dsimp [sh] at hval
      rw [add_comm a.1 1, add_comm b.1 1] at hval; ext; exact add_mod_inj a.isLt b.isLt hval
    have hsub : (Finset.univ \ A0 z).image sh ⊆ A1 z := by
      intro w hw; rcases Finset.mem_image.mp hw with ⟨j, hj, rfl⟩
      exact hcover01 z hz j (Finset.mem_sdiff.mp hj).2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hsh_inj, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, Fintype.card_fin] at hle
    have : (A0 z).card ≤ r := by simpa using Finset.card_le_univ (A0 z)
    omega
  let R0 : Finset (Fin (4 * r - 3)) := R.filter fun z => 2 * (A0 z).card < r
  let R1 : Finset (Fin (4 * r - 3)) := R.filter fun z => 2 * (A1 z).card < r
  let Rgood : Finset (Fin (4 * r - 3)) := R \ (R0 ∪ R1)
  have hR01_disj : Disjoint R0 R1 := by
    rw [Finset.disjoint_left]
    intro z hz0 hz1
    simp only [R0, R1, Finset.mem_filter] at hz0 hz1
    have hsum := hsum_A z ((hR_mem z).mp hz0.1)
    omega
  have hR0_clique : ∀ u ∈ R0, ∀ v ∈ R0, u ≠ v → Gᶜ.Adj u v := by
    intro u hu v hv huv
    simp only [R0, Finset.mem_filter] at hu hv
    have hu_out := (hR_mem u).mp hu.1
    have hv_out := (hR_mem v).mp hv.1
    let Bu := Finset.univ \ A0 u
    let Bv := Finset.univ \ A0 v
    have hBu : Bu.card = r - (A0 u).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hBv : Bv.card = r - (A0 v).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    obtain ⟨j, hj1, hj2⟩ := shift_pigeonhole (by omega : 0 < r) Bu Bv (by omega) ⟨2, by omega⟩
    have hj2_val : (⟨(j.1 + (⟨2, by omega⟩ : Fin r).1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) =
        ⟨(j.1 + 2) % r, Nat.mod_lt _ (by omega)⟩ := rfl
    rw [hj2_val] at hj2
    rw [Finset.mem_sdiff, Finset.mem_filter] at hj1 hj2
    have hGu : G.Adj u (e0 j) := by
      have hnot : ¬ Gᶜ.Adj u (e0 j) := fun h => hj1.2 ⟨Finset.mem_univ _, h⟩
      rw [compl_adj, not_and_or, not_not] at hnot
      exact not_not.mp (hnot.resolve_left (fun heq => hu_out ⟨_, heq.symm⟩))
    have hGv : G.Adj v (e0 ⟨(j.1 + 2) % r, Nat.mod_lt _ (by omega)⟩) := by
      have hnot : ¬ Gᶜ.Adj v (e0 ⟨(j.1 + 2) % r, Nat.mod_lt _ (by omega)⟩) := fun h =>
        hj2.2 ⟨Finset.mem_univ _, h⟩
      rw [compl_adj, not_and_or, not_not] at hnot
      exact not_not.mp (hnot.resolve_left (fun heq => hv_out ⟨_, heq.symm⟩))
    refine ⟨huv, fun hadj => odd_succ_no_skip4 hr hc hnoG hu_out hv_out huv ⟨2 * j.1, by have := j.isLt; omega⟩ hGu ?_ hadj⟩
    have he0_eq : e0 ⟨(j.1 + 2) % r, Nat.mod_lt _ (by omega)⟩ =
        c ⟨((⟨2 * j.1, by have := j.isLt; omega⟩ : Fin (2 * r)).1 + 4) % (2 * r), Nat.mod_lt _ (by omega)⟩ := by
      dsimp [e0]; congr 1; ext; dsimp; have hj_lt := j.isLt
      rw [mod_sub_eq_of_lt (by omega) (by omega), mod_sub_eq_of_lt (by omega) (by omega)]
      split_ifs <;> omega
    rw [← he0_eq]; exact hGv
  have hR1_clique : ∀ u ∈ R1, ∀ v ∈ R1, u ≠ v → Gᶜ.Adj u v := by
    intro u hu v hv huv
    simp only [R1, Finset.mem_filter] at hu hv
    have hu_out := (hR_mem u).mp hu.1
    have hv_out := (hR_mem v).mp hv.1
    let Bu := Finset.univ \ A1 u
    let Bv := Finset.univ \ A1 v
    have hBu : Bu.card = r - (A1 u).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hBv : Bv.card = r - (A1 v).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    obtain ⟨j, hj1, hj2⟩ := shift_pigeonhole (by omega : 0 < r) Bu Bv (by omega) ⟨2, by omega⟩
    have hj2_val : (⟨(j.1 + (⟨2, by omega⟩ : Fin r).1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) =
        ⟨(j.1 + 2) % r, Nat.mod_lt _ (by omega)⟩ := rfl
    rw [hj2_val] at hj2
    rw [Finset.mem_sdiff, Finset.mem_filter] at hj1 hj2
    have hGu : G.Adj u (e1 j) := by
      have hnot : ¬ Gᶜ.Adj u (e1 j) := fun h => hj1.2 ⟨Finset.mem_univ _, h⟩
      rw [compl_adj, not_and_or, not_not] at hnot
      exact not_not.mp (hnot.resolve_left (fun heq => hu_out ⟨_, heq.symm⟩))
    have hGv : G.Adj v (e1 ⟨(j.1 + 2) % r, Nat.mod_lt _ (by omega)⟩) := by
      have hnot : ¬ Gᶜ.Adj v (e1 ⟨(j.1 + 2) % r, Nat.mod_lt _ (by omega)⟩) := fun h =>
        hj2.2 ⟨Finset.mem_univ _, h⟩
      rw [compl_adj, not_and_or, not_not] at hnot
      exact not_not.mp (hnot.resolve_left (fun heq => hv_out ⟨_, heq.symm⟩))
    refine ⟨huv, fun hadj => odd_succ_no_skip4 hr hc hnoG hu_out hv_out huv ⟨2 * j.1 + 1, by have := j.isLt; omega⟩ hGu ?_ hadj⟩
    have he1_eq : e1 ⟨(j.1 + 2) % r, Nat.mod_lt _ (by omega)⟩ =
        c ⟨((⟨2 * j.1 + 1, by have := j.isLt; omega⟩ : Fin (2 * r)).1 + 4) % (2 * r), Nat.mod_lt _ (by omega)⟩ := by
      dsimp [e1]; congr 1; ext; dsimp; have hj_lt := j.isLt
      rw [mod_sub_eq_of_lt (by omega) (by omega), mod_sub_eq_of_lt (by omega) (by omega)]
      split_ifs <;> omega
    rw [← he1_eq]; exact hGv
  by_cases hR0_big : r - 1 ≤ R0.card
  · obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hR0_big
    let L := T.toList
    have hL_len : L.length = r - 1 := by rw [Finset.length_toList, hTcard]
    have hL_nodup : L.Nodup := Finset.nodup_toList T
    let s : Fin (r - 1) → Fin (4 * r - 3) := fun a => L[a.1]'(by omega)
    have hs_inj : Function.Injective s := fun a b hab =>
      Fin.ext (by simpa using (List.Nodup.get_inj_iff hL_nodup).mp hab)
    have hs_mem : ∀ a, s a ∈ R0 := fun a => hTsub (Finset.mem_toList.mp (List.getElem_mem _))
    have hA1_sum : r + 1 ≤ (A1 (s ⟨r - 2, by omega⟩)).card + (A1 (s ⟨0, by omega⟩)).card := by
      have h0 := (Finset.mem_filter.mp (hs_mem ⟨0, by omega⟩))
      have h1 := (Finset.mem_filter.mp (hs_mem ⟨r - 2, by omega⟩))
      have hs0 := hsum_A _ ((hR_mem _).mp h0.1)
      have hs1 := hsum_A _ ((hR_mem _).mp h1.1)
      omega
    obtain ⟨u, hu1, hu2⟩ := shift_pigeonhole (by omega) _ _ hA1_sum ⟨r - 1, by omega⟩
    rw [Finset.mem_filter] at hu1 hu2
    have hu2_eq : (⟨(u.1 + (r - 1)) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) =
        ⟨(u.1 + (⟨r - 1, by omega⟩ : Fin r).1) % r, Nat.mod_lt _ (by omega)⟩ := rfl
    refine odd_succ_path_plus_cycle hr hnoGc s hs_inj
      (fun a => (hR_mem _).mp (Finset.mem_filter.mp (hs_mem a)).1)
      (fun a ha => hR0_clique _ (hs_mem a) _ (hs_mem ⟨a.1 + 1, ha⟩)
        (hs_inj.ne (by intro heq; have := congrArg Fin.val heq; dsimp at this; omega)))
      e1 he1_inj he1_adj (fun j => ⟨_, rfl⟩) u hu1.2 ?_
    rw [hu2_eq]; exact hu2.2.symm
  · by_cases hR1_big : r - 1 ≤ R1.card
    · obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hR1_big
      let L := T.toList
      have hL_len : L.length = r - 1 := by rw [Finset.length_toList, hTcard]
      have hL_nodup : L.Nodup := Finset.nodup_toList T
      let s : Fin (r - 1) → Fin (4 * r - 3) := fun a => L[a.1]'(by omega)
      have hs_inj : Function.Injective s := fun a b hab =>
        Fin.ext (by simpa using (List.Nodup.get_inj_iff hL_nodup).mp hab)
      have hs_mem : ∀ a, s a ∈ R1 := fun a => hTsub (Finset.mem_toList.mp (List.getElem_mem _))
      have hA0_sum : r + 1 ≤ (A0 (s ⟨r - 2, by omega⟩)).card + (A0 (s ⟨0, by omega⟩)).card := by
        have h0 := (Finset.mem_filter.mp (hs_mem ⟨0, by omega⟩))
        have h1 := (Finset.mem_filter.mp (hs_mem ⟨r - 2, by omega⟩))
        have hs0 := hsum_A _ ((hR_mem _).mp h0.1)
        have hs1 := hsum_A _ ((hR_mem _).mp h1.1)
        omega
      obtain ⟨u, hu1, hu2⟩ := shift_pigeonhole (by omega) _ _ hA0_sum ⟨r - 1, by omega⟩
      rw [Finset.mem_filter] at hu1 hu2
      have hu2_eq : (⟨(u.1 + (r - 1)) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) =
          ⟨(u.1 + (⟨r - 1, by omega⟩ : Fin r).1) % r, Nat.mod_lt _ (by omega)⟩ := rfl
      refine odd_succ_path_plus_cycle hr hnoGc s hs_inj
        (fun a => (hR_mem _).mp (Finset.mem_filter.mp (hs_mem a)).1)
        (fun a ha => hR1_clique _ (hs_mem a) _ (hs_mem ⟨a.1 + 1, ha⟩)
          (hs_inj.ne (by intro heq; have := congrArg Fin.val heq; dsimp at this; omega)))
        e0 he0_inj he0_adj (fun j => ⟨_, rfl⟩) u hu1.2 ?_
      rw [hu2_eq]; exact hu2.2.symm
    · have hRgood_card : Rgood.card + R0.card + R1.card = 2 * r - 3 := by
        have hsub : R0 ∪ R1 ⊆ R := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_union_of_disjoint hR01_disj, hR_card]
        have : R0.card + R1.card ≤ 2 * r - 3 := by
          rw [← hR_card, ← Finset.card_union_of_disjoint hR01_disj]
          exact Finset.card_le_card hsub
        omega
      by_cases hRg2 : 2 ≤ Rgood.card
      · obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hRg2
        rw [Finset.card_eq_two] at hTcard
        rcases hTcard with ⟨x, y, hxy, hT_eq⟩
        rw [hT_eq] at hTsub
        have hx_mem := hTsub (Finset.mem_insert_self x {y})
        have hy_mem := hTsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
        simp only [Rgood, Finset.mem_sdiff, Finset.mem_union, R0, R1, Finset.mem_filter, not_or, not_and] at hx_mem hy_mem
        have hx_out := (hR_mem x).mp hx_mem.1
        have hy_out := (hR_mem y).mp hy_mem.1
        have hx0 : r ≤ 2 * (A0 x).card := by have := hx_mem.2.1 hx_mem.1; omega
        have hx1 : r ≤ 2 * (A1 x).card := by have := hx_mem.2.2 hx_mem.1; omega
        have hy0 : r ≤ 2 * (A0 y).card := by have := hy_mem.2.1 hy_mem.1; omega
        have hy1 : r ≤ 2 * (A1 y).card := by have := hy_mem.2.2 hy_mem.1; omega
        by_cases hr3 : r = 3
        · have hA0sum : r + 1 ≤ (A0 x).card + (A0 y).card := by omega
          have hA1sum : r + 1 ≤ (A1 y).card + (A1 x).card := by omega
          obtain ⟨u0, hu0, hv0⟩ := shift_pigeonhole (by omega) _ _ hA0sum ⟨1, by omega⟩
          obtain ⟨u1, hu1, hv1⟩ := shift_pigeonhole (by omega) _ _ hA1sum ⟨0, by omega⟩
          rw [Finset.mem_filter] at hu0 hv0 hu1 hv1
          have hv0_eq : (⟨(u0.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) =
              ⟨(u0.1 + (⟨1, by omega⟩ : Fin r).1) % r, Nat.mod_lt _ (by omega)⟩ := rfl
          have hv1_eq : (⟨(u1.1 + 0) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) =
              ⟨(u1.1 + (⟨0, by omega⟩ : Fin r).1) % r, Nat.mod_lt _ (by omega)⟩ := rfl
          exact odd_succ_bridge_cycle hr e0 e1 he0_inj he1_inj he01_disj he0_adj he1_adj
            (fun j => ⟨_, rfl⟩) (fun j => ⟨_, rfl⟩) hnoGc hxy hx_out hy_out 2 1
            (by omega) (by omega) (by omega) (by omega) (by omega)
            u0 hu0.2 (by rw [hv0_eq]; exact hv0.2)
            u1 hu1.2 (by rw [hv1_eq]; exact hv1.2)
        · have hr4 : 4 ≤ r := by omega
          have hnot_eq : ¬ (2 * (A0 x).card = r ∧ 2 * (A1 x).card = r) := by
            rintro ⟨he0, he1⟩
            apply finset_shift3_not_half hr4 (A0 x) _ he0
            have hsub01 : (Finset.univ \ A0 x).image (fun j : Fin r => (⟨(j.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r)) = A1 x := by
              refine Finset.eq_of_subset_of_card_le ?_ ?_
              · intro w hw; rcases Finset.mem_image.mp hw with ⟨j, hj, rfl⟩
                exact hcover01 x hx_out j (Finset.mem_sdiff.mp hj).2
              · rw [Finset.card_image_of_injective _ (fun a b hab => by
                  have hval := congrArg Fin.val hab; dsimp at hval
                  rw [add_comm a.1 1, add_comm b.1 1] at hval; ext; exact add_mod_inj a.isLt b.isLt hval)]
                rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
                omega
            have hsub10 : (Finset.univ \ A1 x).image (fun j : Fin r => (⟨(j.1 + 2) % r, Nat.mod_lt _ (by omega)⟩ : Fin r)) = A0 x := by
              refine Finset.eq_of_subset_of_card_le ?_ ?_
              · intro w hw; rcases Finset.mem_image.mp hw with ⟨j, hj, rfl⟩
                exact hcover10 x hx_out j (Finset.mem_sdiff.mp hj).2
              · rw [Finset.card_image_of_injective _ (fun a b hab => by
                  have hval := congrArg Fin.val hab; dsimp at hval
                  rw [add_comm a.1 2, add_comm b.1 2] at hval; ext; exact add_mod_inj a.isLt b.isLt hval)]
                rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
                omega
            intro j
            let j1 : Fin r := ⟨(j.1 + 1) % r, Nat.mod_lt _ (by omega)⟩
            let j3 : Fin r := ⟨(j.1 + 3) % r, Nat.mod_lt _ (by omega)⟩
            have hj1_mem : j1 ∈ A1 x ↔ j ∉ A0 x := by
              rw [← hsub01, Finset.mem_image]
              constructor
              · rintro ⟨a, ha, ha_eq⟩
                have ha_val := congrArg Fin.val ha_eq; dsimp [j1] at ha_val
                rw [add_comm a.1 1, add_comm j.1 1] at ha_val
                have : a = j := Fin.ext (add_mod_inj a.isLt j.isLt ha_val)
                rw [← this]; exact (Finset.mem_sdiff.mp ha).2
              · intro hjnot; exact ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjnot⟩, rfl⟩
            have hj3_mem : j3 ∈ A0 x ↔ j1 ∉ A1 x := by
              rw [← hsub10, Finset.mem_image]
              constructor
              · rintro ⟨a, ha, ha_eq⟩
                have ha_val := congrArg Fin.val ha_eq; dsimp [j3] at ha_val
                have hj3_eq : (j1.1 + 2) % r = (j.1 + 3) % r := by
                  dsimp [j1]; rw [Nat.mod_add_mod, add_assoc]
                rw [← hj3_eq, add_comm a.1 2, add_comm j1.1 2] at ha_val
                have : a = j1 := Fin.ext (add_mod_inj a.isLt j1.isLt ha_val)
                rw [← this]; exact (Finset.mem_sdiff.mp ha).2
              · intro hj1not
                refine ⟨j1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj1not⟩, ?_⟩
                ext; dsimp [j1, j3]; rw [Nat.mod_add_mod, add_assoc]
            rw [show (⟨(j.1 + 3) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = j3 from rfl, hj3_mem, hj1_mem, not_not]
          have hsum_or : r + 1 ≤ (A0 x).card + (A0 y).card ∨ r + 1 ≤ (A1 x).card + (A1 y).card := by
            by_contra hboth; push Not at hboth; apply hnot_eq; omega
          rcases hsum_or with hA0_big | hA1_big
          · have hA1_pos : (A1 x).Nonempty := Finset.card_pos.mp (by omega)
            have hB1_pos : (A1 y).Nonempty := Finset.card_pos.mp (by omega)
            obtain ⟨u1, hu1, d, hd1, hd4, hv1⟩ := finset_gap4_hit hr4 (A1 x) (A1 y) hA1_pos hB1_pos (by omega)
            let L1 : ℕ := r - d + 1
            let L0 : ℕ := r + d - 4
            have hL0_sum : L0 + L1 = 2 * r - 3 := by omega
            obtain ⟨u0, hu0, hv0⟩ := shift_pigeonhole (by omega) (A0 x) (A0 y) (by omega) ⟨L0 - 1, by omega⟩
            rw [Finset.mem_filter] at hu0 hv0 hu1 hv1
            have hv0_eq : (⟨(u0.1 + (L0 - 1)) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) =
                ⟨(u0.1 + (⟨L0 - 1, by omega⟩ : Fin r).1) % r, Nat.mod_lt _ (by omega)⟩ := rfl
            have hv1_eq : (⟨((⟨(u1.1 + d) % r, Nat.mod_lt _ (by omega)⟩ : Fin r).1 + (L1 - 1)) % r,
                Nat.mod_lt _ (by omega)⟩ : Fin r) = u1 := by
              ext; dsimp
              rw [Nat.mod_add_mod, show u1.1 + d + (L1 - 1) = u1.1 + r by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt u1.isLt]
            exact odd_succ_bridge_cycle hr e0 e1 he0_inj he1_inj he01_disj he0_adj he1_adj
              (fun j => ⟨_, rfl⟩) (fun j => ⟨_, rfl⟩) hnoGc hxy hx_out hy_out L0 L1
              (by omega) (by omega) (by omega) (by omega) hL0_sum
              u0 hu0.2 (by rw [hv0_eq]; exact hv0.2)
              ⟨(u1.1 + d) % r, Nat.mod_lt _ (by omega)⟩ hv1.2 (by rw [hv1_eq]; exact hu1.2)
          · have hA0_pos : (A0 x).Nonempty := Finset.card_pos.mp (by omega)
            have hB0_pos : (A0 y).Nonempty := Finset.card_pos.mp (by omega)
            obtain ⟨u0, hu0, d, hd1, hd4, hv0⟩ := finset_gap4_hit hr4 (A0 x) (A0 y) hA0_pos hB0_pos (by omega)
            let L0 : ℕ := r - d + 1
            let L1 : ℕ := r + d - 4
            have hL0_sum : L0 + L1 = 2 * r - 3 := by omega
            obtain ⟨u1, hu1, hv1⟩ := shift_pigeonhole (by omega) (A1 x) (A1 y) (by omega) ⟨L1 - 1, by omega⟩
            rw [Finset.mem_filter] at hu0 hv0 hu1 hv1
            have hv1_eq : (⟨(u1.1 + (L1 - 1)) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) =
                ⟨(u1.1 + (⟨L1 - 1, by omega⟩ : Fin r).1) % r, Nat.mod_lt _ (by omega)⟩ := rfl
            have hv0_eq : (⟨((⟨(u0.1 + d) % r, Nat.mod_lt _ (by omega)⟩ : Fin r).1 + (L0 - 1)) % r,
                Nat.mod_lt _ (by omega)⟩ : Fin r) = u0 := by
              ext; dsimp
              rw [Nat.mod_add_mod, show u0.1 + d + (L0 - 1) = u0.1 + r by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt u0.isLt]
            exact odd_succ_bridge_cycle hr e0 e1 he0_inj he1_inj he01_disj he0_adj he1_adj
              (fun j => ⟨_, rfl⟩) (fun j => ⟨_, rfl⟩) hnoGc hxy.symm hy_out hx_out L0 L1
              (by omega) (by omega) (by omega) (by omega) hL0_sum
              ⟨(u0.1 + d) % r, Nat.mod_lt _ (by omega)⟩ hv0.2 (by rw [hv0_eq]; exact hu0.2)
              u1 hu1.2 (by rw [hv1_eq]; exact hv1.2)
      · have hRg1 : Rgood.card = 1 := by omega
        have hR0_eq : R0.card = r - 2 := by omega
        have hR1_eq : R1.card = r - 2 := by omega
        rw [Finset.card_eq_one] at hRg1
        rcases hRg1 with ⟨z, hz_eq⟩
        have hz_mem : z ∈ Rgood := by rw [hz_eq]; exact Finset.mem_singleton_self z
        simp only [Rgood, Finset.mem_sdiff, Finset.mem_union, R0, R1, Finset.mem_filter, not_or, not_and] at hz_mem
        have hz_out := (hR_mem z).mp hz_mem.1
        have hz0 : r ≤ 2 * (A0 z).card := by have := hz_mem.2.1 hz_mem.1; omega
        have hz1 : r ≤ 2 * (A1 z).card := by have := hz_mem.2.2 hz_mem.1; omega
        by_cases hzc0 : ∃ x ∈ R0, Gᶜ.Adj z x
        · rcases hzc0 with ⟨x, hxR0, hzx⟩
          let T := R0.erase x
          have hT_card : T.card = r - 3 := by rw [Finset.card_erase_of_mem hxR0, hR0_eq]; omega
          let L := z :: x :: T.toList
          have hL_len : L.length = r - 1 := by simp [L, hT_card]; omega
          have hz_not_R0 : z ∉ R0 := fun h => hz_mem.2.1 hz_mem.1 (Finset.mem_filter.mp h).2
          have hx_not_T : x ∉ T := Finset.notMem_erase x R0
          have hz_not_T : z ∉ T := fun h => hz_not_R0 (Finset.erase_subset x R0 h)
          have hL_nodup : L.Nodup := by
            refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, Finset.nodup_toList T⟩⟩
            · intro hmem
              rcases List.mem_cons.mp hmem with rfl | hmemT
              · exact hzx.ne rfl
              · exact hz_not_T (Finset.mem_toList.mp hmemT)
            · intro hmemT; exact hx_not_T (Finset.mem_toList.mp hmemT)
          let s : Fin (r - 1) → Fin (4 * r - 3) := fun a => L[a.1]'(by omega)
          have hs_inj : Function.Injective s := fun a b hab =>
            Fin.ext (by simpa using (List.Nodup.get_inj_iff hL_nodup).mp hab)
          have hs_out : ∀ a, s a ∉ Set.range c := by
            intro a
            have hmem := List.getElem_mem (l := L) (n := a.1) (by omega)
            dsimp [s]
            rcases List.mem_cons.mp hmem with h1 | h2
            · rw [h1]; exact hz_out
            · rcases List.mem_cons.mp h2 with h21 | h22
              · rw [h21]; exact (hR_mem x).mp (Finset.mem_filter.mp hxR0).1
              · exact (hR_mem _).mp (Finset.mem_filter.mp (Finset.erase_subset x R0 (Finset.mem_toList.mp h22))).1
          have hs_adj : ∀ a : Fin (r - 1), (ha : a.1 + 1 < r - 1) → Gᶜ.Adj (s a) (s ⟨a.1 + 1, ha⟩) := by
            intro a ha
            by_cases ha0 : a.1 = 0
            · have ha_eq : s a = z := by dsimp [s, L]; simp [ha0]
              have ha1_eq : s ⟨a.1 + 1, ha⟩ = x := by dsimp [s, L]; simp [ha0]
              rw [ha_eq, ha1_eq]; exact hzx
            · have ha_mem : s a ∈ R0 := by
                dsimp [s, L]
                rcases Nat.exists_eq_succ_of_ne_zero ha0 with ⟨k, hk⟩
                simp only [hk, List.getElem_cons_succ]
                cases k with
                | zero => exact hxR0
                | succ k' => exact Finset.erase_subset x R0 (Finset.mem_toList.mp (List.getElem_mem _))
              have ha1_mem : s ⟨a.1 + 1, ha⟩ ∈ R0 := by
                have hmem := List.getElem_mem (l := L) (n := a.1 + 1) (by omega)
                change s ⟨a.1 + 1, ha⟩ ∈ z :: x :: (R0.erase x).toList at hmem
                rcases List.mem_cons.mp hmem with h1 | h2
                · exfalso
                  have h0 : s ⟨0, by omega⟩ = z := rfl
                  have hinj := hs_inj (h1.trans h0.symm)
                  have := congrArg Fin.val hinj; dsimp at this; omega
                · rcases List.mem_cons.mp h2 with h21 | h3
                  · rw [h21]; exact hxR0
                  · exact Finset.erase_subset x R0 (Finset.mem_toList.mp h3)
              exact hR0_clique _ ha_mem _ ha1_mem
                (hs_inj.ne (by intro heq; have := congrArg Fin.val heq; dsimp at this; omega))
          have hsend_mem : s ⟨r - 2, by omega⟩ ∈ R0 := by
            dsimp [s, L]
            rcases Nat.exists_eq_succ_of_ne_zero (by omega : r - 2 ≠ 0) with ⟨k, hk⟩
            simp only [hk, List.getElem_cons_succ]
            cases k with
            | zero => exact hxR0
            | succ k' => exact Finset.erase_subset x R0 (Finset.mem_toList.mp (List.getElem_mem _))
          have hA1_sum : r + 1 ≤ (A1 (s ⟨r - 2, by omega⟩)).card + (A1 (s ⟨0, by omega⟩)).card := by
            have hend := Finset.mem_filter.mp hsend_mem
            have hs_end := hsum_A _ ((hR_mem _).mp hend.1)
            have hs0 : s ⟨0, by omega⟩ = z := by dsimp [s, L]
            rw [hs0]; omega
          obtain ⟨u, hu1, hu2⟩ := shift_pigeonhole (by omega) _ _ hA1_sum ⟨r - 1, by omega⟩
          rw [Finset.mem_filter] at hu1 hu2
          have hu2_eq : (⟨(u.1 + (r - 1)) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) =
              ⟨(u.1 + (⟨r - 1, by omega⟩ : Fin r).1) % r, Nat.mod_lt _ (by omega)⟩ := rfl
          refine odd_succ_path_plus_cycle hr hnoGc s hs_inj hs_out hs_adj e1 he1_inj he1_adj
            (fun j => ⟨_, rfl⟩) u hu1.2 ?_
          rw [hu2_eq]; exact hu2.2.symm
        · by_cases hzc1 : ∃ y ∈ R1, Gᶜ.Adj z y
          · rcases hzc1 with ⟨y, hyR1, hzy⟩
            let T := R1.erase y
            have hT_card : T.card = r - 3 := by rw [Finset.card_erase_of_mem hyR1, hR1_eq]; omega
            let L := z :: y :: T.toList
            have hL_len : L.length = r - 1 := by simp [L, hT_card]; omega
            have hz_not_R1 : z ∉ R1 := fun h => hz_mem.2.2 hz_mem.1 (Finset.mem_filter.mp h).2
            have hy_not_T : y ∉ T := Finset.notMem_erase y R1
            have hz_not_T : z ∉ T := fun h => hz_not_R1 (Finset.erase_subset y R1 h)
            have hL_nodup : L.Nodup := by
              refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, Finset.nodup_toList T⟩⟩
              · intro hmem
                rcases List.mem_cons.mp hmem with rfl | hmemT
                · exact hzy.ne rfl
                · exact hz_not_T (Finset.mem_toList.mp hmemT)
              · intro hmemT; exact hy_not_T (Finset.mem_toList.mp hmemT)
            let s : Fin (r - 1) → Fin (4 * r - 3) := fun a => L[a.1]'(by omega)
            have hs_inj : Function.Injective s := fun a b hab =>
              Fin.ext (by simpa using (List.Nodup.get_inj_iff hL_nodup).mp hab)
            have hs_out : ∀ a, s a ∉ Set.range c := by
              intro a
              have hmem := List.getElem_mem (l := L) (n := a.1) (by omega)
              dsimp [s]
              rcases List.mem_cons.mp hmem with h1 | h2
              · rw [h1]; exact hz_out
              · rcases List.mem_cons.mp h2 with h21 | h22
                · rw [h21]; exact (hR_mem y).mp (Finset.mem_filter.mp hyR1).1
                · exact (hR_mem _).mp (Finset.mem_filter.mp (Finset.erase_subset y R1 (Finset.mem_toList.mp h22))).1
            have hs_adj : ∀ a : Fin (r - 1), (ha : a.1 + 1 < r - 1) → Gᶜ.Adj (s a) (s ⟨a.1 + 1, ha⟩) := by
              intro a ha
              by_cases ha0 : a.1 = 0
              · have ha_eq : s a = z := by dsimp [s, L]; simp [ha0]
                have ha1_eq : s ⟨a.1 + 1, ha⟩ = y := by dsimp [s, L]; simp [ha0]
                rw [ha_eq, ha1_eq]; exact hzy
              · have ha_mem : s a ∈ R1 := by
                  dsimp [s, L]
                  rcases Nat.exists_eq_succ_of_ne_zero ha0 with ⟨k, hk⟩
                  simp only [hk, List.getElem_cons_succ]
                  cases k with
                  | zero => exact hyR1
                  | succ k' => exact Finset.erase_subset y R1 (Finset.mem_toList.mp (List.getElem_mem _))
                have ha1_mem : s ⟨a.1 + 1, ha⟩ ∈ R1 := by
                  have hmem := List.getElem_mem (l := L) (n := a.1 + 1) (by omega)
                  change s ⟨a.1 + 1, ha⟩ ∈ z :: y :: (R1.erase y).toList at hmem
                  rcases List.mem_cons.mp hmem with h1 | h2
                  · exfalso
                    have h0 : s ⟨0, by omega⟩ = z := rfl
                    have hinj := hs_inj (h1.trans h0.symm)
                    have := congrArg Fin.val hinj; dsimp at this; omega
                  · rcases List.mem_cons.mp h2 with h21 | h3
                    · rw [h21]; exact hyR1
                    · exact Finset.erase_subset y R1 (Finset.mem_toList.mp h3)
                exact hR1_clique _ ha_mem _ ha1_mem
                  (hs_inj.ne (by intro heq; have := congrArg Fin.val heq; dsimp at this; omega))
            have hsend_mem : s ⟨r - 2, by omega⟩ ∈ R1 := by
              dsimp [s, L]
              rcases Nat.exists_eq_succ_of_ne_zero (by omega : r - 2 ≠ 0) with ⟨k, hk⟩
              simp only [hk, List.getElem_cons_succ]
              cases k with
              | zero => exact hyR1
              | succ k' => exact Finset.erase_subset y R1 (Finset.mem_toList.mp (List.getElem_mem _))
            have hA0_sum : r + 1 ≤ (A0 (s ⟨r - 2, by omega⟩)).card + (A0 (s ⟨0, by omega⟩)).card := by
              have hend := Finset.mem_filter.mp hsend_mem
              have hs_end := hsum_A _ ((hR_mem _).mp hend.1)
              have hs0 : s ⟨0, by omega⟩ = z := by dsimp [s, L]
              rw [hs0]; omega
            obtain ⟨u, hu1, hu2⟩ := shift_pigeonhole (by omega) _ _ hA0_sum ⟨r - 1, by omega⟩
            rw [Finset.mem_filter] at hu1 hu2
            have hu2_eq : (⟨(u.1 + (r - 1)) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) =
                ⟨(u.1 + (⟨r - 1, by omega⟩ : Fin r).1) % r, Nat.mod_lt _ (by omega)⟩ := rfl
            refine odd_succ_path_plus_cycle hr hnoGc s hs_inj hs_out hs_adj e0 he0_inj he0_adj
              (fun j => ⟨_, rfl⟩) u hu1.2 ?_
            rw [hu2_eq]; exact hu2.2.symm
          · push Not at hzc0 hzc1
            obtain ⟨x, hxR0⟩ := Finset.card_pos.mp (by omega : 0 < R0.card)
            obtain ⟨y, hyR1⟩ := Finset.card_pos.mp (by omega : 0 < R1.card)
            have hzx_ne : z ≠ x := by
              intro h; subst h; exact hz_mem.2.1 hz_mem.1 (Finset.mem_filter.mp hxR0).2
            have hzy_ne : z ≠ y := by
              intro h; subst h; exact hz_mem.2.2 hz_mem.1 (Finset.mem_filter.mp hyR1).2
            have hxy_ne : x ≠ y := by
              intro h; subst h; exact Finset.disjoint_left.mp hR01_disj hxR0 hyR1
            have hGxz : G.Adj x z := by
              have hnot := hzc0 x hxR0
              rw [compl_adj, not_and_or, not_not] at hnot
              exact (not_not.mp (hnot.resolve_left hzx_ne)).symm
            have hGzy : G.Adj z y := by
              have hnot := hzc1 y hyR1
              rw [compl_adj, not_and_or, not_not] at hnot
              exact not_not.mp (hnot.resolve_left hzy_ne)
            have hx0_mem := Finset.mem_filter.mp hxR0
            have hy1_mem := Finset.mem_filter.mp hyR1
            let Bx := Finset.univ \ A0 x
            let By := Finset.univ \ A1 y
            have hBx : Bx.card = r - (A0 x).card := by
              rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
            have hBy : By.card = r - (A1 y).card := by
              rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
            obtain ⟨a, ha1, ha2⟩ := shift_pigeonhole (by omega : 0 < r) Bx By (by omega) ⟨2, by omega⟩
            have ha2_val : (⟨(a.1 + (⟨2, by omega⟩ : Fin r).1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) =
                ⟨(a.1 + 2) % r, Nat.mod_lt _ (by omega)⟩ := rfl
            rw [ha2_val] at ha2
            rw [Finset.mem_sdiff, Finset.mem_filter] at ha1 ha2
            have hx_out := (hR_mem x).mp hx0_mem.1
            have hy_out := (hR_mem y).mp hy1_mem.1
            have hGx : G.Adj x (e0 a) := by
              have hnot : ¬ Gᶜ.Adj x (e0 a) := fun h => ha1.2 ⟨Finset.mem_univ _, h⟩
              rw [compl_adj, not_and_or, not_not] at hnot
              exact not_not.mp (hnot.resolve_left (fun heq => hx_out ⟨_, heq.symm⟩))
            have hGy : G.Adj y (e1 ⟨(a.1 + 2) % r, Nat.mod_lt _ (by omega)⟩) := by
              have hnot : ¬ Gᶜ.Adj y (e1 ⟨(a.1 + 2) % r, Nat.mod_lt _ (by omega)⟩) := fun h =>
                ha2.2 ⟨Finset.mem_univ _, h⟩
              rw [compl_adj, not_and_or, not_not] at hnot
              exact not_not.mp (hnot.resolve_left (fun heq => hy_out ⟨_, heq.symm⟩))
            refine odd_succ_no_skip5 hr hc hnoG hx_out hz_out hy_out hzx_ne.symm hzy_ne hxy_ne
              ⟨2 * a.1, by have := a.isLt; omega⟩ hGx ?_ hGxz hGzy
            have he1_eq : e1 ⟨(a.1 + 2) % r, Nat.mod_lt _ (by omega)⟩ =
                c ⟨((⟨2 * a.1, by have := a.isLt; omega⟩ : Fin (2 * r)).1 + 5) % (2 * r), Nat.mod_lt _ (by omega)⟩ := by
              dsimp [e1]; congr 1; ext; dsimp; have ha_lt := a.isLt
              rw [mod_sub_eq_of_lt (by omega) (by omega), mod_sub_eq_of_lt (by omega) (by omega)]
              split_ifs <;> omega
            rw [← he1_eq]; exact hGy

-- Local degree inside a vertex subset S
private def degIn {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V) (w : V) : ℕ :=
  (H.neighborFinset w ∩ S).card

private lemma degIn_le_card_sub_one {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {S : Finset V} {w : V} (hw : w ∈ S) :
    degIn H S w ≤ S.card - 1 := by
  have hsub : H.neighborFinset w ∩ S ⊆ S.erase w := by
    intro x hx
    rw [Finset.mem_inter, mem_neighborFinset] at hx
    exact Finset.mem_erase.mpr ⟨(H.ne_of_adj hx.1).symm, hx.2⟩
  calc degIn H S w ≤ (S.erase w).card := Finset.card_le_card hsub
    _ = S.card - 1 := Finset.card_erase_of_mem hw

private lemma degIn_mono {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {S1 S2 : Finset V} (h : S1 ⊆ S2) (w : V) :
    degIn H S1 w ≤ degIn H S2 w :=
  Finset.card_le_card (Finset.inter_subset_inter_left h)

private lemma sum_degIn_erase {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {S : Finset V} {v : V} (hv : v ∈ S) :
    ∑ w ∈ S.erase v, degIn H (S.erase v) w + 2 * degIn H S v = ∑ w ∈ S, degIn H S w := by
  have hsplit : ∑ w ∈ S, degIn H S w = degIn H S v + ∑ w ∈ S.erase v, degIn H S w := by
    rw [← Finset.add_sum_erase S (fun w => degIn H S w) hv]
  have hterm : ∀ w ∈ S.erase v,
      degIn H S w = degIn H (S.erase v) w + (if H.Adj v w then 1 else 0) := by
    intro w _
    by_cases hvw : H.Adj v w
    · have hmem : v ∈ H.neighborFinset w ∩ S := by
        rw [Finset.mem_inter, mem_neighborFinset]; exact ⟨hvw.symm, hv⟩
      have heq : (H.neighborFinset w ∩ S).erase v = H.neighborFinset w ∩ S.erase v := by
        ext x; simp only [Finset.mem_erase, Finset.mem_inter]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ => ⟨h1, h2, h3⟩⟩
      rw [if_pos hvw]; unfold degIn; rw [← heq, Finset.card_erase_add_one hmem]
    · have hnot : v ∉ H.neighborFinset w ∩ S := by
        intro hmem; rw [Finset.mem_inter, mem_neighborFinset] at hmem; exact hvw hmem.1.symm
      have heq : H.neighborFinset w ∩ S = H.neighborFinset w ∩ S.erase v := by
        ext x; simp only [Finset.mem_inter, Finset.mem_erase]
        refine ⟨fun ⟨h1, h2⟩ => ⟨h1, ?_, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
        rintro rfl; exact hnot (Finset.mem_inter.mpr ⟨h1, h2⟩)
      rw [if_neg hvw, add_zero]; unfold degIn; rw [heq]
  have hadj_sum : ∑ w ∈ S.erase v, (if H.Adj v w then 1 else 0) = degIn H S v := by
    rw [← Finset.sum_filter]
    have hfilt : (S.erase v).filter (fun w => H.Adj v w) = H.neighborFinset v ∩ S := by
      ext w; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_inter, mem_neighborFinset]
      exact ⟨fun ⟨⟨_, hwS⟩, hvw⟩ => ⟨hvw, hwS⟩, fun ⟨hvw, hwS⟩ => ⟨⟨(H.ne_of_adj hvw).symm, hwS⟩, hvw⟩⟩
    rw [hfilt, Finset.sum_const, smul_eq_mul, mul_one]; rfl
  rw [hsplit]
  have hsum_eq : ∑ w ∈ S.erase v, degIn H S w =
      ∑ w ∈ S.erase v, degIn H (S.erase v) w + ∑ w ∈ S.erase v, (if H.Adj v w then 1 else 0) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl hterm
  rw [hsum_eq, hadj_sum]; omega

-- Simple path lists inside S (indexed endpoint convention for clean Lean proofs)
private def IsPathList {V : Type*} (H : SimpleGraph V) (S : Finset V) (L : List V) : Prop :=
  L ≠ [] ∧ L.Nodup ∧ (∀ x ∈ L, x ∈ S) ∧
    ∀ i : ℕ, (hi : i + 1 < L.length) → H.Adj L[i] L[i + 1]

private def IsPathBetween {V : Type*} (H : SimpleGraph V) (S : Finset V) (u v : V) (L : List V) : Prop :=
  IsPathList H S L ∧
    ∃ (hne : 0 < L.length), L[0] = u ∧ L[L.length - 1] = v

private def ReachIn {V : Type*} (H : SimpleGraph V) (S : Finset V) (u v : V) : Prop :=
  ∃ L : List V, IsPathBetween H S u v L

private def ConnIn {V : Type*} (H : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ReachIn H S u v

private lemma isPathList_pos_len {V : Type*} {H : SimpleGraph V} {S : Finset V} {L : List V}
    (hL : IsPathList H S L) : 0 < L.length := List.length_pos_of_ne_nil hL.1

private lemma isPathList_mono {V : Type*} {H : SimpleGraph V} {S1 S2 : Finset V}
    (hsub : S1 ⊆ S2) {L : List V} (hL : IsPathList H S1 L) : IsPathList H S2 L :=
  ⟨hL.1, hL.2.1, fun x hx => hsub (hL.2.2.1 x hx), hL.2.2.2⟩

private lemma isPathBetween_mono {V : Type*} {H : SimpleGraph V} {S1 S2 : Finset V}
    (hsub : S1 ⊆ S2) {u v : V} {L : List V} (hL : IsPathBetween H S1 u v L) :
    IsPathBetween H S2 u v L :=
  ⟨isPathList_mono hsub hL.1, hL.2⟩

private lemma reachIn_mono {V : Type*} {H : SimpleGraph V} {S1 S2 : Finset V}
    (hsub : S1 ⊆ S2) {u v : V} (h : ReachIn H S1 u v) : ReachIn H S2 u v :=
  ⟨h.choose, isPathBetween_mono hsub h.choose_spec⟩

private lemma reachIn_refl {V : Type*} {H : SimpleGraph V} {S : Finset V} {u : V} (hu : u ∈ S) :
    ReachIn H S u u := by
  refine ⟨[u], ⟨by simp, List.nodup_singleton u, ?_, ?_⟩, by simp, rfl, rfl⟩
  · intro x hx; rw [List.mem_singleton.mp hx]; exact hu
  · intro i hi; simp at hi

private lemma isPathList_reverse {V : Type*} {H : SimpleGraph V} {S : Finset V} {L : List V}
    (hL : IsPathList H S L) : IsPathList H S L.reverse := by
  refine ⟨List.reverse_ne_nil_iff.mpr hL.1, List.nodup_reverse.mpr hL.2.1, ?_, ?_⟩
  · intro x hx; exact hL.2.2.1 x (List.mem_reverse.mp hx)
  · intro i hi
    have hlen : L.reverse.length = L.length := List.length_reverse
    rw [List.getElem_reverse (by omega), List.getElem_reverse (by omega)]
    have hadj := hL.2.2.2 (L.length - 1 - (i + 1)) (by omega)
    have hidx : L.length - 1 - (i + 1) + 1 = L.length - 1 - i := by omega
    simp only [hidx] at hadj
    exact hadj.symm

private lemma isPathBetween_reverse {V : Type*} {H : SimpleGraph V} {S : Finset V}
    {u v : V} {L : List V} (hL : IsPathBetween H S u v L) :
    IsPathBetween H S v u L.reverse := by
  rcases hL with ⟨hpath, hlen, h0, hlast⟩
  refine ⟨isPathList_reverse hpath, by simpa using hlen, ?_, ?_⟩
  · rw [List.getElem_reverse (by simp; omega)]; simpa using hlast
  · rw [List.getElem_reverse (by simp; omega)]; simpa using h0

private lemma reachIn_symm {V : Type*} {H : SimpleGraph V} {S : Finset V} {u v : V}
    (h : ReachIn H S u v) : ReachIn H S v u :=
  ⟨h.choose.reverse, isPathBetween_reverse h.choose_spec⟩

private lemma isPathList_drop {V : Type*} {H : SimpleGraph V} {S : Finset V} {L : List V}
    (hL : IsPathList H S L) {k : ℕ} (hk : k < L.length) : IsPathList H S (L.drop k) := by
  refine ⟨?_, hL.2.1.sublist (List.drop_sublist k L), ?_, ?_⟩
  · intro he; have := congrArg List.length he; simp at this; omega
  · intro x hx; exact hL.2.2.1 x (List.mem_of_mem_drop hx)
  · intro i hi
    rw [List.length_drop] at hi
    rw [List.getElem_drop, List.getElem_drop]
    have hidx : k + (i + 1) = k + i + 1 := by omega
    have hadj := hL.2.2.2 (k + i) (by omega)
    simpa [hidx] using hadj

private lemma isPathList_take {V : Type*} {H : SimpleGraph V} {S : Finset V} {L : List V}
    (hL : IsPathList H S L) {k : ℕ} (hk : 0 < k) (hklen : k ≤ L.length) :
    IsPathList H S (L.take k) := by
  refine ⟨?_, hL.2.1.sublist (List.take_sublist k L), ?_, ?_⟩
  · intro he; have := congrArg List.length he; simp [Nat.min_eq_left hklen] at this; omega
  · intro x hx; exact hL.2.2.1 x (List.mem_of_mem_take hx)
  · intro i hi
    rw [List.length_take, lt_min_iff] at hi
    rw [List.getElem_take, List.getElem_take]
    exact hL.2.2.2 i hi.2

private lemma reachIn_cons {V : Type*} {H : SimpleGraph V} {S : Finset V}
    {u x v : V} (hu : u ∈ S) (hux : H.Adj u x) (hxv : ReachIn H S x v) :
    ReachIn H S u v := by
  obtain ⟨L, hL, hlen, h0, hlast⟩ := hxv
  by_cases humem : u ∈ L
  · obtain ⟨i, hi, hLi⟩ := List.mem_iff_getElem.mp humem
    refine ⟨L.drop i, isPathList_drop hL hi, by rw [List.length_drop]; omega, ?_, ?_⟩
    · have h0' : (L.drop i)[0]'(by rw [List.length_drop]; omega) = L[i] := by
        rw [List.getElem_drop]; congr 1
      rw [h0', hLi]
    · have hl' : (L.drop i)[(L.drop i).length - 1]'(by rw [List.length_drop]; omega) = L[L.length - 1] := by
        rw [List.getElem_drop]; congr 1; rw [List.length_drop]; omega
      rw [hl', hlast]
  · refine ⟨u :: L, ⟨by simp, List.nodup_cons.mpr ⟨humem, hL.2.1⟩, ?_, ?_⟩, by simp, rfl, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hyL
      · exact hu
      · exact hL.2.2.1 y hyL
    · intro i hi
      cases i with
      | zero => simp only [List.getElem_cons_zero, List.getElem_cons_succ]; rw [h0]; exact hux
      | succ j => simp only [List.getElem_cons_succ]; exact hL.2.2.2 j (by simp only [List.length_cons] at hi; omega)
    · rcases List.exists_cons_of_ne_nil hL.1 with ⟨a, t, hL_eq⟩
      simp only [hL_eq, List.length_cons, Nat.add_sub_cancel] at hlast ⊢
      exact hlast

private lemma reachIn_trans {V : Type*} {H : SimpleGraph V} {S : Finset V}
    {u v w : V} (huv : ReachIn H S u v) (hvw : ReachIn H S v w) :
    ReachIn H S u w := by
  obtain ⟨L, hL, hlen, h0, hlast⟩ := huv
  induction L generalizing u with
  | nil => simp at hlen
  | cons a t ih =>
    have ha : a = u := by simpa using h0
    subst ha
    cases t with
    | nil =>
      have hv : a = v := by simpa using hlast
      subst hv; exact hvw
    | cons b t' =>
      have hab : H.Adj a b := hL.2.2.2 0 (by simp)
      have ht : IsPathList H S (b :: t') := by
        refine ⟨by simp, hL.2.1.of_cons, fun x hx => hL.2.2.1 x (List.mem_cons_of_mem a hx), ?_⟩
        intro i hi; exact hL.2.2.2 (i + 1) (by simpa using hi)
      have hbw : ReachIn H S b w := ih ht (by simp) rfl (by simpa using hlast)
      exact reachIn_cons (hL.2.2.1 a (by simp)) hab hbw

private lemma isPathBetween_append {V : Type*} {H : SimpleGraph V} {S : Finset V}
    {u x y v : V} {L1 L2 : List V}
    (h1 : IsPathBetween H S u x L1) (h2 : IsPathBetween H S y v L2)
    (hdisj : List.Disjoint L1 L2) (hxy : H.Adj x y) :
    IsPathBetween H S u v (L1 ++ L2) := by
  rcases h1 with ⟨hp1, hl1, hu1, hx1⟩
  rcases h2 with ⟨hp2, hl2, hy2, hv2⟩
  refine ⟨⟨by simp [hp1.1], hp1.2.1.append hp2.2.1 hdisj, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro z hz
    rcases List.mem_append.mp hz with h | h
    · exact hp1.2.2.1 z h
    · exact hp2.2.2.1 z h
  · intro i hi
    rw [List.length_append] at hi
    by_cases hi1 : i + 1 < L1.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hi1]
      exact hp1.2.2.2 i hi1
    · by_cases hi_eq : i + 1 = L1.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have hx_eq : L1[i]'(by omega) = x := by convert hx1 using 2; omega
        have hy_eq : L2[i + 1 - L1.length]'(by omega) = y := by convert hy2 using 2; omega
        rw [hx_eq, hy_eq]; exact hxy
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        have hidx : i - L1.length + 1 = i + 1 - L1.length := by omega
        have hadj := hp2.2.2.2 (i - L1.length) (by omega)
        simpa [hidx] using hadj
  · rw [List.length_append]; omega
  · rw [List.getElem_append_left hl1]; exact hu1
  · rw [List.getElem_append_right (by rw [List.length_append]; omega)]
    convert hv2 using 2
    rw [List.length_append]; omega

private lemma first_hit_path {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {S T : Finset V} (hTS : T ⊆ S) {u : V} (hu : u ∈ S) (hT : T.Nonempty)
    (hconn : ConnIn H S) :
    ∃ t ∈ T, ∃ L : List V, IsPathBetween H S u t L ∧
      ∀ (i : ℕ) (hi : i + 1 < L.length), L[i] ∉ T := by
  classical
  obtain ⟨t0, ht0⟩ := hT
  obtain ⟨L0, hL0, hlen0, h0, hlast⟩ := hconn u hu t0 (hTS ht0)
  have hex : ∃ i : ℕ, ∃ (hi : i < L0.length), L0[i] ∈ T :=
    ⟨L0.length - 1, Nat.sub_lt hlen0 zero_lt_one, hlast.symm ▸ ht0⟩
  let i0 := Nat.find hex
  have hi0_spec := Nat.find_spec hex
  have hi0_lt : i0 < L0.length := hi0_spec.1
  have hi0_min : ∀ (j : ℕ) (hj : j < i0), L0[j]'(lt_trans hj hi0_lt) ∉ T := by
    intro j hj hmem
    exact Nat.find_min hex hj ⟨lt_trans hj hi0_lt, hmem⟩
  refine ⟨L0[i0]'hi0_lt, hi0_spec.2, L0.take (i0 + 1),
    ⟨isPathList_take hL0 (by omega) (by omega), ?_, ?_, ?_⟩, ?_⟩
  · rw [List.length_take]; exact Nat.lt_min.mpr ⟨by omega, hlen0⟩
  · rw [List.getElem_take]; exact h0
  · rw [List.getElem_take]
    congr 1
    rw [List.length_take, Nat.min_eq_left (by omega)]; omega
  · intro j hj
    rw [List.length_take, lt_min_iff] at hj
    rw [List.getElem_take]
    exact hi0_min j (by omega)

-- Closed component split when ConnIn fails
private lemma cut_component_split {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {S : Finset V} (hnot : ¬ ConnIn H S) :
    ∃ C ⊂ S, C.Nonempty ∧ ∀ x ∈ C, ∀ y ∈ S, H.Adj x y → y ∈ C := by
  classical
  unfold ConnIn at hnot
  push Not at hnot
  obtain ⟨u, huS, v, hvS, huv⟩ := hnot
  let C := S.filter (fun w => ReachIn H S u w)
  refine ⟨C, ?_, ⟨u, Finset.mem_filter.mpr ⟨huS, reachIn_refl huS⟩⟩, ?_⟩
  · rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ S, ?_⟩
    intro heq
    have hvC : v ∈ C := heq.symm ▸ hvS
    exact huv (Finset.mem_filter.mp hvC).2
  · intro x hx y hyS hxy
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨hyS, reachIn_trans hx.2 (reachIn_cons hx.1 hxy (reachIn_refl hyS))⟩

-- Reduction lemma: high edge density on S gives a cycle of length >= n (modulo 2-connected case)
private lemma sum_degIn_split {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    {S : Finset V} {a : V} (ha : a ∈ S) {C : Finset V}
    (hCsub : C ⊆ S.erase a) (hclosed : ∀ x ∈ C, ∀ y ∈ S.erase a, H.Adj x y → y ∈ C) :
    ∑ w ∈ insert a C, degIn H (insert a C) w + ∑ w ∈ S \ C, degIn H (S \ C) w =
      ∑ w ∈ S, degIn H S w := by
  let S1 := insert a C
  let S2 := S \ C
  have haC : a ∉ C := fun h => (Finset.mem_erase.mp (hCsub h)).1 rfl
  have hS_union : S = insert a C ∪ (S \ C) := by
    ext w; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff]
    constructor
    · intro hw; by_cases hwC : w ∈ C
      · exact Or.inl (Or.inr hwC)
      · exact Or.inr ⟨hw, hwC⟩
    · rintro ((rfl | hwC) | ⟨hw, _⟩)
      · exact ha
      · exact Finset.erase_subset a S (hCsub hwC)
      · exact hw
  have hS1_inter_S2 : S1 ∩ S2 = {a} := by
    ext w; simp only [S1, S2, Finset.mem_inter, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | hwC, hwS, hwNC⟩
      · rfl
      · exact False.elim (hwNC hwC)
    · rintro rfl; exact ⟨Or.inl rfl, ha, haC⟩
  have hC_deg : ∀ w ∈ C, degIn H S1 w = degIn H S w := by
    intro w hw
    unfold degIn; congr 1
    ext y; simp only [Finset.mem_inter, mem_neighborFinset]
    constructor
    · rintro ⟨hy, hyS1⟩; exact ⟨hy, by rw [hS_union]; exact Finset.mem_union_left _ hyS1⟩
    · rintro ⟨hy, hyS⟩
      refine ⟨hy, ?_⟩
      by_cases hya : y = a
      · subst hya; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hclosed w hw y (Finset.mem_erase.mpr ⟨hya, hyS⟩) hy)
  have hS2_deg : ∀ w ∈ (S2.erase a), degIn H S2 w = degIn H S w := by
    intro w hw
    have hw_ne := (Finset.mem_erase.mp hw).1
    have hw_sdiff := Finset.mem_sdiff.mp (Finset.mem_erase.mp hw).2
    unfold degIn; congr 1
    ext y; simp only [Finset.mem_inter, mem_neighborFinset]
    constructor
    · rintro ⟨hy, hyS2⟩; exact ⟨hy, (Finset.mem_sdiff.mp hyS2).1⟩
    · rintro ⟨hy, hyS⟩
      refine ⟨hy, Finset.mem_sdiff.mpr ⟨hyS, ?_⟩⟩
      intro hyC
      have hwa := hclosed y hyC w (Finset.mem_erase.mpr ⟨hw_ne, hw_sdiff.1⟩) hy.symm
      exact hw_sdiff.2 hwa
  have ha_deg : degIn H S1 a + degIn H S2 a = degIn H S a := by
    unfold degIn
    have hdisj : Disjoint (H.neighborFinset a ∩ S1) (H.neighborFinset a ∩ S2) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      rw [Finset.mem_inter, mem_neighborFinset] at hy1 hy2
      have hmem : y ∈ S1 ∩ S2 := Finset.mem_inter.mpr ⟨hy1.2, hy2.2⟩
      rw [hS1_inter_S2, Finset.mem_singleton] at hmem
      subst hmem; exact H.ne_of_adj hy1.1 rfl
    have hunion : (H.neighborFinset a ∩ S1) ∪ (H.neighborFinset a ∩ S2) = H.neighborFinset a ∩ S := by
      rw [← Finset.inter_union_distrib_left, ← hS_union]
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hS1_sum : ∑ w ∈ S1, degIn H S1 w = degIn H S1 a + ∑ w ∈ C, degIn H S w := by
    rw [Finset.sum_insert haC]
    congr 1; exact Finset.sum_congr rfl hC_deg
  have haS2 : a ∈ S2 := Finset.mem_sdiff.mpr ⟨ha, haC⟩
  have hS2_sum : ∑ w ∈ S2, degIn H S2 w = degIn H S2 a + ∑ w ∈ S2.erase a, degIn H S w := by
    rw [← Finset.add_sum_erase S2 (fun w => degIn H S2 w) haS2]
    congr 1; exact Finset.sum_congr rfl hS2_deg
  have hS_split : ∑ w ∈ S, degIn H S w = degIn H S a + ∑ w ∈ C, degIn H S w + ∑ w ∈ S2.erase a, degIn H S w := by
    have h1 := Finset.add_sum_erase S (fun w => degIn H S w) ha
    have hdisj2 : Disjoint C (S2.erase a) := by
      rw [Finset.disjoint_left]
      intro w hwC hw2
      exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hw2).2).2 hwC
    have hunion2 : C ∪ S2.erase a = S.erase a := by
      ext w; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff, S2]
      constructor
      · rintro (hwC | ⟨hwa, hwS, _⟩)
        · exact Finset.mem_erase.mp (hCsub hwC)
        · exact ⟨hwa, hwS⟩
      · rintro ⟨hwa, hwS⟩
        by_cases hwC : w ∈ C
        · exact Or.inl hwC
        · exact Or.inr ⟨hwa, hwS, hwC⟩
    rw [← h1, ← hunion2, Finset.sum_union hdisj2]
    ring
  rw [show insert a C = S1 from rfl, show S \ C = S2 from rfl, hS1_sum, hS2_sum]
  omega

-- Two End-Blocks Lemma: if K is connected, |K| >= 2, and K has a cut-vertex,
-- there exist a1, C1, a2, C2 with C1, C2 disjoint, nonempty,
-- C_i closed in K.erase a_i, and (insert a_i C_i) 2-connected.
private lemma two_end_blocks {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {K : Finset V} (hK_card : 2 ≤ K.card) (hK_conn : ConnIn H K)
    (hK_cut : ∃ a ∈ K, ¬ ConnIn H (K.erase a)) :
    ∃ a1 ∈ K, ∃ C1 ⊂ K.erase a1, C1.Nonempty ∧
      (∀ x ∈ C1, ∀ y ∈ K.erase a1, H.Adj x y → y ∈ C1) ∧
      (∀ x ∈ insert a1 C1, ConnIn H ((insert a1 C1).erase x)) ∧
      ∃ a2 ∈ K, ∃ C2 ⊆ K.erase a2, C2.Nonempty ∧
      (∀ x ∈ C2, ∀ y ∈ K.erase a2, H.Adj x y → y ∈ C2) ∧
      (∀ x ∈ insert a2 C2, ConnIn H ((insert a2 C2).erase x)) ∧
      Disjoint C1 C2 ∧ a2 ∉ C1 ∧ a1 ∉ C2 := by
  classical
  -- Step 1: pick (a1, C1) minimizing C1.card
  let good1 : ℕ → Prop := fun k =>
    ∃ a ∈ K, ∃ C ⊂ K.erase a, C.Nonempty ∧ C.card = k ∧
      ∀ x ∈ C, ∀ y ∈ K.erase a, H.Adj x y → y ∈ C
  have hex1 : ∃ k ∈ Finset.range (K.card + 1), good1 k := by
    obtain ⟨a, haK, hna⟩ := hK_cut
    obtain ⟨C, hCss, hCne, hCcl⟩ := cut_component_split hna
    refine ⟨C.card, Finset.mem_range.mpr ?_, a, haK, C, hCss, hCne, rfl, hCcl⟩
    have hlt := Finset.card_lt_card hCss
    have her : (K.erase a).card = K.card - 1 := Finset.card_erase_of_mem haK
    omega
  let S_sizes1 := (Finset.range (K.card + 1)).filter good1
  have hne1 : S_sizes1.Nonempty := by
    obtain ⟨k, hk1, hk2⟩ := hex1
    exact ⟨k, Finset.mem_filter.mpr ⟨hk1, hk2⟩⟩
  let k1 := S_sizes1.min' hne1
  have hk1_mem := Finset.mem_filter.mp (S_sizes1.min'_mem hne1)
  obtain ⟨a1, ha1K, C1, hC1ss, hC1ne, hC1card, hC1cl⟩ := hk1_mem.2
  have hk1_min : ∀ a ∈ K, ∀ C ⊂ K.erase a, C.Nonempty →
      (∀ x ∈ C, ∀ y ∈ K.erase a, H.Adj x y → y ∈ C) → k1 ≤ C.card := by
    intro a haK C hCss hCne hCcl
    have hlt : C.card < K.card + 1 := by
      have := Finset.card_lt_card hCss
      have := Finset.card_erase_of_mem haK
      omega
    exact S_sizes1.min'_le C.card (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hlt, a, haK, C, hCss, hCne, rfl, hCcl⟩)
  have hB1_2conn : ∀ x ∈ insert a1 C1, ConnIn H ((insert a1 C1).erase x) := by
    intro x hx
    by_contra hnot
    obtain ⟨D, hDss, hDne, hDcl⟩ := cut_component_split hnot
    by_cases hxa1 : x = a1
    · rw [hxa1] at hDss hDcl
      have ha1C1 : a1 ∉ C1 := fun h => (Finset.mem_erase.mp (hC1ss.1 h)).1 rfl
      have her_eq : (insert a1 C1).erase a1 = C1 := Finset.erase_insert ha1C1
      rw [her_eq] at hDss hDcl
      have hDss_K : D ⊂ K.erase a1 := lt_trans hDss hC1ss
      have hDcl_K : ∀ u ∈ D, ∀ y ∈ K.erase a1, H.Adj u y → y ∈ D := by
        intro u hu y hy huy
        exact hDcl u hu y (hC1cl u (hDss.1 hu) y hy huy) huy
      have hle := hk1_min a1 ha1K D hDss_K hDne hDcl_K
      have hlt := Finset.card_lt_card hDss
      omega
    · have ha1_mem : a1 ∈ (insert a1 C1).erase x :=
        Finset.mem_erase.mpr ⟨Ne.symm hxa1, Finset.mem_insert_self _ _⟩
      -- Pick a closed component D' of (insert a1 C1).erase x NOT containing a1
      have hexD' : ∃ D' ⊂ (insert a1 C1).erase x, D'.Nonempty ∧ a1 ∉ D' ∧
          ∀ u ∈ D', ∀ y ∈ (insert a1 C1).erase x, H.Adj u y → y ∈ D' := by
        by_cases ha1D : a1 ∈ D
        · let D' := ((insert a1 C1).erase x) \ D
          refine ⟨D', ?_, ?_, ?_, ?_⟩
          · rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.sdiff_subset, ?_⟩
            intro heq
            obtain ⟨u, hu⟩ := hDne
            have hu' : u ∈ D' := heq.symm ▸ (hDss.1 hu)
            exact (Finset.mem_sdiff.mp hu').2 hu
          · obtain ⟨u, hu1, hu2⟩ := Finset.exists_of_ssubset hDss
            exact ⟨u, Finset.mem_sdiff.mpr ⟨hu1, hu2⟩⟩
          · intro h; exact (Finset.mem_sdiff.mp h).2 ha1D
          · intro u hu y hy huy
            rw [Finset.mem_sdiff] at hu ⊢
            refine ⟨hy, ?_⟩
            intro hyD
            exact hu.2 (hDcl y hyD u hu.1 huy.symm)
        · exact ⟨D, hDss, hDne, ha1D, hDcl⟩
      obtain ⟨D', hD'ss, hD'ne, ha1D', hD'cl⟩ := hexD'
      have hxC1 : x ∈ C1 := (Finset.mem_insert.mp hx).resolve_left hxa1
      have hxK : x ∈ K := Finset.erase_subset _ _ (hC1ss.1 hxC1)
      have hD'subC1 : D' ⊆ C1 := by
        intro u hu
        have hu1 := Finset.erase_subset _ _ (hD'ss.1 hu)
        rcases Finset.mem_insert.mp hu1 with rfl | huC1
        · exact False.elim (ha1D' hu)
        · exact huC1
      have hD'ss_K : D' ⊂ K.erase x := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro u hu
          have := Finset.mem_erase.mp (hD'ss.1 hu)
          exact Finset.mem_erase.mpr ⟨this.1, Finset.erase_subset _ _ (hC1ss.1 (hD'subC1 hu))⟩
        · intro heq
          have ha1_in : a1 ∈ K.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxa1, ha1K⟩
          rw [← heq] at ha1_in
          exact ha1D' ha1_in
      have hD'cl_K : ∀ u ∈ D', ∀ y ∈ K.erase x, H.Adj u y → y ∈ D' := by
        intro u hu y hy huy
        have hy_ne_x : y ≠ x := (Finset.mem_erase.mp hy).1
        have hyK : y ∈ K := (Finset.mem_erase.mp hy).2
        have hya1 : y ≠ a1 := by
          intro hy_eq
          exact ha1D' (hD'cl u hu a1 ha1_mem (hy_eq ▸ huy))
        have hyC1 : y ∈ C1 := hC1cl u (hD'subC1 hu) y (Finset.mem_erase.mpr ⟨hya1, hyK⟩) huy
        exact hD'cl u hu y (Finset.mem_erase.mpr ⟨hy_ne_x, Finset.mem_insert_of_mem hyC1⟩) huy
      have hle := hk1_min x hxK D' hD'ss_K hD'ne hD'cl_K
      have hlt : D'.card < C1.card := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨hD'subC1, fun heq => by
          have : x ∈ D' := heq.symm ▸ hxC1
          exact (Finset.mem_erase.mp (hD'ss.1 this)).1 rfl⟩)
      omega
  -- Step 2: analyze K' := K \ C1
  let K' := K \ C1
  have ha1C1 : a1 ∉ C1 := fun h => (Finset.mem_erase.mp (hC1ss.1 h)).1 rfl
  have ha1K' : a1 ∈ K' := Finset.mem_sdiff.mpr ⟨ha1K, ha1C1⟩
  have hK'subK : K' ⊆ K := Finset.sdiff_subset
  have hK'_card : 2 ≤ K'.card := by
    obtain ⟨v, hv1, hv2⟩ := Finset.exists_of_ssubset hC1ss
    have hva1 : v ≠ a1 := (Finset.mem_erase.mp hv1).1
    have hvK' : v ∈ K' := Finset.mem_sdiff.mpr ⟨Finset.erase_subset _ _ hv1, hv2⟩
    exact Finset.one_lt_card.mpr ⟨a1, ha1K', v, hvK', hva1.symm⟩
  -- K' is connected in H (any path in K between K'-vertices can avoid C1 by shortcutting at a1)
  have hK'_conn : ConnIn H K' := by
    intro u huK' v hvK'
    obtain ⟨L, hL, hlen, h0, hlast⟩ := hK_conn u (hK'subK huK') v (hK'subK hvK')
    -- If L enters C1, it must enter via a1 and exit via a1, wait: induction on L.length!
    -- Even simpler: prove by contradiction via cut_component_split on K'!
    by_contra hnot_uv
    have hnot : ¬ ConnIn H K' := fun h => hnot_uv (h u huK' v hvK')
    obtain ⟨D, hDss, hDne, hDcl⟩ := cut_component_split hnot
    -- Pick D' closed in K' with a1 ∉ D'
    have hexD' : ∃ D' ⊂ K', D'.Nonempty ∧ a1 ∉ D' ∧ ∀ x ∈ D', ∀ y ∈ K', H.Adj x y → y ∈ D' := by
      by_cases ha1D : a1 ∈ D
      · refine ⟨K' \ D, ?_, ?_, fun h => (Finset.mem_sdiff.mp h).2 ha1D, ?_⟩
        · rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.sdiff_subset, ?_⟩
          intro heq
          obtain ⟨w, hw⟩ := hDne
          have hw' : w ∈ K' \ D := heq.symm ▸ (hDss.1 hw)
          exact (Finset.mem_sdiff.mp hw').2 hw
        · obtain ⟨w, hw1, hw2⟩ := Finset.exists_of_ssubset hDss
          exact ⟨w, Finset.mem_sdiff.mpr ⟨hw1, hw2⟩⟩
        · intro x hx y hy hxy
          rw [Finset.mem_sdiff] at hx ⊢
          refine ⟨hy, fun hyD => hx.2 (hDcl y hyD x hx.1 hxy.symm)⟩
      · exact ⟨D, hDss, hDne, ha1D, hDcl⟩
    obtain ⟨D', hD'ss, hD'ne, ha1D', hD'cl⟩ := hexD'
    -- D' is actually closed in K too (since a1 ∉ D' and C1 only attaches to a1 in K')
    have hD'cl_K : ∀ x ∈ D', ∀ y ∈ K, H.Adj x y → y ∈ D' := by
      intro x hx y hy hxy
      by_cases hyC1 : y ∈ C1
      · have hxK' := hD'ss.1 hx
        have hxa1 : x ≠ a1 := fun h => ha1D' (h ▸ hx)
        have hx_in_C1 := hC1cl y hyC1 x (Finset.mem_erase.mpr ⟨hxa1, hK'subK hxK'⟩) hxy.symm
        exact False.elim ((Finset.mem_sdiff.mp hxK').2 hx_in_C1)
      · exact hD'cl x hx y (Finset.mem_sdiff.mpr ⟨hy, hyC1⟩) hxy
    -- Pick x0 ∈ D' and a1 ∈ K \ D': hK_conn x0 a1 contradicts hD'cl_K!
    obtain ⟨x0, hx0⟩ := hD'ne
    obtain ⟨Lx, hLx, hLxlen, hLx0, hLxlast⟩ := hK_conn x0 (hK'subK (hD'ss.1 hx0)) a1 ha1K
    have hLx_in_D' : ∀ i : ℕ, (hi : i < Lx.length) → Lx[i] ∈ D' := by
      intro i
      induction i with
      | zero => intro hi; rw [hLx0]; exact hx0
      | succ j ih =>
        intro hi
        have hj := ih (by omega)
        have hadj := hLx.2.2.2 j (by omega)
        exact hD'cl_K _ hj _ (hLx.2.2.1 _ (List.getElem_mem _)) hadj
    have ha1_in_D' : a1 ∈ D' := by
      have h := hLx_in_D' (Lx.length - 1) (Nat.sub_lt hLxlen zero_lt_one)
      rw [hLxlast] at h; exact h
    exact ha1D' ha1_in_D'
  by_cases hK'_2conn : ∀ x ∈ K', ConnIn H (K'.erase x)
  · -- Subcase (i): K' is already 2-connected! Set a2 = a1, C2 = K'.erase a1
    let C2 := K'.erase a1
    have hC2ne : C2.Nonempty := by
      have hcard : C2.card = K'.card - 1 := Finset.card_erase_of_mem ha1K'
      exact Finset.card_pos.mp (by omega)
    have hB2_eq : insert a1 C2 = K' := Finset.insert_erase ha1K'
    refine ⟨a1, ha1K, C1, hC1ss, hC1ne, hC1cl, hB1_2conn,
      a1, ha1K, C2, ?_, hC2ne, ?_, ?_, ?_, ha1C1, Finset.notMem_erase a1 K'⟩
    · intro x hx
      have hx' := Finset.mem_erase.mp hx
      exact Finset.mem_erase.mpr ⟨hx'.1, hK'subK hx'.2⟩
    · intro x hx y hy hxy
      have hx' := Finset.mem_erase.mp hx
      have hy' := Finset.mem_erase.mp hy
      have hyNC1 : y ∉ C1 := by
        intro hyC1
        have hxC1 := hC1cl y hyC1 x (Finset.mem_erase.mpr ⟨hx'.1, hK'subK hx'.2⟩) hxy.symm
        exact (Finset.mem_sdiff.mp hx'.2).2 hxC1
      exact Finset.mem_erase.mpr ⟨hy'.1, Finset.mem_sdiff.mpr ⟨hy'.2, hyNC1⟩⟩
    · intro x hx; rw [hB2_eq] at hx ⊢; exact hK'_2conn x hx
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp (Finset.erase_subset _ _ hx2)).2 hx1
  · -- Subcase (ii): K' has a cut-vertex; pick (a2, C2) minimizing C2.card with a1 ∉ C2
    push Not at hK'_2conn
    let good2 : ℕ → Prop := fun k =>
      ∃ a ∈ K', ∃ C ⊂ K'.erase a, C.Nonempty ∧ a1 ∉ C ∧ C.card = k ∧
        ∀ x ∈ C, ∀ y ∈ K'.erase a, H.Adj x y → y ∈ C
    have hex2 : ∃ k ∈ Finset.range (K'.card + 1), good2 k := by
      obtain ⟨a, haK', hna⟩ := hK'_2conn
      obtain ⟨D, hDss, hDne, hDcl⟩ := cut_component_split hna
      have hexD' : ∃ C ⊂ K'.erase a, C.Nonempty ∧ a1 ∉ C ∧
          ∀ x ∈ C, ∀ y ∈ K'.erase a, H.Adj x y → y ∈ C := by
        by_cases ha1D : a1 ∈ D
        · refine ⟨(K'.erase a) \ D, ?_, ?_, fun h => (Finset.mem_sdiff.mp h).2 ha1D, ?_⟩
          · rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.sdiff_subset, ?_⟩
            intro heq
            obtain ⟨w, hw⟩ := hDne
            have hw' : w ∈ (K'.erase a) \ D := heq.symm ▸ (hDss.1 hw)
            exact (Finset.mem_sdiff.mp hw').2 hw
          · obtain ⟨w, hw1, hw2⟩ := Finset.exists_of_ssubset hDss
            exact ⟨w, Finset.mem_sdiff.mpr ⟨hw1, hw2⟩⟩
          · intro x hx y hy hxy
            rw [Finset.mem_sdiff] at hx ⊢
            exact ⟨hy, fun hyD => hx.2 (hDcl y hyD x hx.1 hxy.symm)⟩
        · exact ⟨D, hDss, hDne, ha1D, hDcl⟩
      obtain ⟨C, hCss, hCne, ha1C, hCcl⟩ := hexD'
      refine ⟨C.card, Finset.mem_range.mpr ?_, a, haK', C, hCss, hCne, ha1C, rfl, hCcl⟩
      have hlt := Finset.card_lt_card hCss
      have := Finset.card_erase_of_mem haK'
      omega
    let S_sizes2 := (Finset.range (K'.card + 1)).filter good2
    have hne2 : S_sizes2.Nonempty := by
      obtain ⟨k, hk1, hk2⟩ := hex2
      exact ⟨k, Finset.mem_filter.mpr ⟨hk1, hk2⟩⟩
    let k2 := S_sizes2.min' hne2
    have hk2_mem := Finset.mem_filter.mp (S_sizes2.min'_mem hne2)
    obtain ⟨a2, ha2K', C2, hC2ss, hC2ne, ha1C2, hC2card, hC2cl⟩ := hk2_mem.2
    have hk2_min : ∀ a ∈ K', ∀ C ⊂ K'.erase a, C.Nonempty → a1 ∉ C →
        (∀ x ∈ C, ∀ y ∈ K'.erase a, H.Adj x y → y ∈ C) → k2 ≤ C.card := by
      intro a haK' C hCss hCne ha1C hCcl
      have hlt : C.card < K'.card + 1 := by
        have := Finset.card_lt_card hCss
        have := Finset.card_erase_of_mem haK'
        omega
      exact S_sizes2.min'_le C.card (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hlt, a, haK', C, hCss, hCne, ha1C, rfl, hCcl⟩)
    have hB2_2conn : ∀ x ∈ insert a2 C2, ConnIn H ((insert a2 C2).erase x) := by
      intro x hx
      by_contra hnot
      obtain ⟨D, hDss, hDne, hDcl⟩ := cut_component_split hnot
      by_cases hxa2 : x = a2
      · rw [hxa2] at hDss hDcl
        have ha2C2 : a2 ∉ C2 := fun h => (Finset.mem_erase.mp (hC2ss.1 h)).1 rfl
        have her_eq : (insert a2 C2).erase a2 = C2 := Finset.erase_insert ha2C2
        rw [her_eq] at hDss hDcl
        have hDss_K' : D ⊂ K'.erase a2 := lt_trans hDss hC2ss
        have ha1D : a1 ∉ D := fun h => ha1C2 (hDss.1 h)
        have hDcl_K' : ∀ u ∈ D, ∀ y ∈ K'.erase a2, H.Adj u y → y ∈ D := by
          intro u hu y hy huy
          exact hDcl u hu y (hC2cl u (hDss.1 hu) y hy huy) huy
        have hle := hk2_min a2 ha2K' D hDss_K' hDne ha1D hDcl_K'
        have hlt := Finset.card_lt_card hDss
        omega
      · have ha2_mem : a2 ∈ (insert a2 C2).erase x :=
          Finset.mem_erase.mpr ⟨Ne.symm hxa2, Finset.mem_insert_self _ _⟩
        have hexD' : ∃ D' ⊂ (insert a2 C2).erase x, D'.Nonempty ∧ a2 ∉ D' ∧
            ∀ u ∈ D', ∀ y ∈ (insert a2 C2).erase x, H.Adj u y → y ∈ D' := by
          by_cases ha2D : a2 ∈ D
          · refine ⟨((insert a2 C2).erase x) \ D, ?_, ?_, fun h => (Finset.mem_sdiff.mp h).2 ha2D, ?_⟩
            · rw [Finset.ssubset_iff_subset_ne]
              refine ⟨Finset.sdiff_subset, ?_⟩
              intro heq
              obtain ⟨u, hu⟩ := hDne
              exact (Finset.mem_sdiff.mp (heq.symm ▸ hDss.1 hu)).2 hu
            · obtain ⟨u, hu1, hu2⟩ := Finset.exists_of_ssubset hDss
              exact ⟨u, Finset.mem_sdiff.mpr ⟨hu1, hu2⟩⟩
            · intro u hu y hy huy
              rw [Finset.mem_sdiff] at hu ⊢
              exact ⟨hy, fun hyD => hu.2 (hDcl y hyD u hu.1 huy.symm)⟩
          · exact ⟨D, hDss, hDne, ha2D, hDcl⟩
        obtain ⟨D', hD'ss, hD'ne, ha2D', hD'cl⟩ := hexD'
        have hxC2 : x ∈ C2 := (Finset.mem_insert.mp hx).resolve_left hxa2
        have hxK' : x ∈ K' := Finset.erase_subset _ _ (hC2ss.1 hxC2)
        have hD'subC2 : D' ⊆ C2 := by
          intro u hu
          rcases Finset.mem_insert.mp (Finset.erase_subset _ _ (hD'ss.1 hu)) with rfl | huC2
          · exact False.elim (ha2D' hu)
          · exact huC2
        have ha1D' : a1 ∉ D' := fun h => ha1C2 (hD'subC2 h)
        have hD'ss_K' : D' ⊂ K'.erase x := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨?_, ?_⟩
          · intro u hu
            have := Finset.mem_erase.mp (hD'ss.1 hu)
            exact Finset.mem_erase.mpr ⟨this.1, Finset.erase_subset _ _ (hC2ss.1 (hD'subC2 hu))⟩
          · intro heq
            have ha2_in : a2 ∈ K'.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxa2, ha2K'⟩
            rw [← heq] at ha2_in; exact ha2D' ha2_in
        have hD'cl_K' : ∀ u ∈ D', ∀ y ∈ K'.erase x, H.Adj u y → y ∈ D' := by
          intro u hu y hy huy
          have hy_ne_x : y ≠ x := (Finset.mem_erase.mp hy).1
          have hyK' : y ∈ K' := (Finset.mem_erase.mp hy).2
          have hya2 : y ≠ a2 := fun hy_eq => ha2D' (hD'cl u hu a2 ha2_mem (hy_eq ▸ huy))
          have hyC2 : y ∈ C2 := hC2cl u (hD'subC2 hu) y (Finset.mem_erase.mpr ⟨hya2, hyK'⟩) huy
          exact hD'cl u hu y (Finset.mem_erase.mpr ⟨hy_ne_x, Finset.mem_insert_of_mem hyC2⟩) huy
        have hle := hk2_min x hxK' D' hD'ss_K' hD'ne ha1D' hD'cl_K'
        have hlt : D'.card < C2.card := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨hD'subC2, fun heq =>
            (Finset.mem_erase.mp (hD'ss.1 (heq.symm ▸ hxC2))).1 rfl⟩)
        omega
    refine ⟨a1, ha1K, C1, hC1ss, hC1ne, hC1cl, hB1_2conn,
      a2, hK'subK ha2K', C2, ?_, hC2ne, ?_, hB2_2conn, ?_, (Finset.mem_sdiff.mp ha2K').2, ha1C2⟩
    · intro x hx
      have hx' := Finset.mem_erase.mp (hC2ss.1 hx)
      exact Finset.mem_erase.mpr ⟨hx'.1, hK'subK hx'.2⟩
    · intro x hx y hy hxy
      have hxK' := Finset.erase_subset _ _ (hC2ss.1 hx)
      have hy' := Finset.mem_erase.mp hy
      have hxa1 : x ≠ a1 := fun h => ha1C2 (h ▸ hx)
      have hyNC1 : y ∉ C1 := by
        intro hyC1
        have hxC1 := hC1cl y hyC1 x (Finset.mem_erase.mpr ⟨hxa1, hK'subK hxK'⟩) hxy.symm
        exact (Finset.mem_sdiff.mp hxK').2 hxC1
      exact hC2cl x hx y (Finset.mem_erase.mpr ⟨hy'.1, Finset.mem_sdiff.mpr ⟨hy'.2, hyNC1⟩⟩) hxy
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp (Finset.erase_subset _ _ (hC2ss.1 hx2))).2 hx1

-- ============================================================
-- Longest path, longest cycle, replacement, and gap lemmas
-- ============================================================

private lemma isPathList_length_le_card {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {S : Finset V} {L : List V} (hL : IsPathList H S L) :
    L.length ≤ S.card := by
  have hsub : L.toFinset ⊆ S := fun x hx => hL.2.2.1 x (List.mem_toFinset.mp hx)
  calc L.length = L.toFinset.card := (List.toFinset_card_of_nodup hL.2.1).symm
    _ ≤ S.card := Finset.card_le_card hsub

private lemma longest_path_in {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {S : Finset V} (hSne : S.Nonempty) :
    ∃ L : List V, IsPathList H S L ∧ ∀ L' : List V, IsPathList H S L' → L'.length ≤ L.length := by
  classical
  let lengths := (Finset.range (S.card + 1)).filter (fun k => ∃ L, IsPathList H S L ∧ L.length = k)
  have hne : lengths.Nonempty := by
    obtain ⟨u, hu⟩ := hSne
    obtain ⟨L, hL, _, _⟩ := reachIn_refl (H := H) hu
    refine ⟨L.length, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, L, hL, rfl⟩⟩
    have := isPathList_length_le_card hL; omega
  let m := lengths.max' hne
  have hm := Finset.mem_filter.mp (lengths.max'_mem hne)
  obtain ⟨L, hL, hLlen⟩ := hm.2
  refine ⟨L, hL, fun L' hL' => ?_⟩
  have hmem : L'.length ∈ lengths := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (isPathList_length_le_card hL')), L', hL', rfl⟩
  have hle := lengths.le_max' L'.length hmem
  omega

private lemma longest_uv_path_in {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {S : Finset V} {u v : V} (hreach : ReachIn H S u v) :
    ∃ L : List V, IsPathBetween H S u v L ∧
      ∀ L' : List V, IsPathBetween H S u v L' → L'.length ≤ L.length := by
  classical
  let lengths := (Finset.range (S.card + 1)).filter (fun k => ∃ L, IsPathBetween H S u v L ∧ L.length = k)
  have hne : lengths.Nonempty := by
    obtain ⟨L0, hL0⟩ := hreach
    refine ⟨L0.length, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, L0, hL0, rfl⟩⟩
    have := isPathList_length_le_card hL0.1; omega
  let m := lengths.max' hne
  have hm := Finset.mem_filter.mp (lengths.max'_mem hne)
  obtain ⟨L, hL, hLlen⟩ := hm.2
  refine ⟨L, hL, fun L' hL' => ?_⟩
  have hmem : L'.length ∈ lengths := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (isPathList_length_le_card hL'.1)), L', hL', rfl⟩
  have hle := lengths.le_max' L'.length hmem
  omega

private lemma longest_path_head_neighbors {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {S : Finset V} {L : List V}
    (hL : IsPathList H S L) (hmax : ∀ L', IsPathList H S L' → L'.length ≤ L.length)
    {y : V} (hyS : y ∈ S) (hadj : H.Adj y (L[0]'(isPathList_pos_len hL))) : y ∈ L := by
  by_contra hny
  have hL' : IsPathList H S (y :: L) := by
    refine ⟨by simp, List.nodup_cons.mpr ⟨hny, hL.2.1⟩, ?_, ?_⟩
    · intro z hz; rcases List.mem_cons.mp hz with rfl | hzL; exact hyS; exact hL.2.2.1 z hzL
    · intro i hi
      cases i with
      | zero => simpa using hadj
      | succ j => simp only [List.getElem_cons_succ]; exact hL.2.2.2 j (by simp only [List.length_cons] at hi; omega)
  have hle := hmax (y :: L) hL'
  simp at hle

private lemma longest_path_last_neighbors {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {S : Finset V} {L : List V}
    (hL : IsPathList H S L) (hmax : ∀ L', IsPathList H S L' → L'.length ≤ L.length)
    {y : V} (hyS : y ∈ S)
    (hadj : H.Adj (L[L.length - 1]'(Nat.sub_lt (isPathList_pos_len hL) zero_lt_one)) y) :
    y ∈ L := by
  have hrev_max : ∀ L', IsPathList H S L' → L'.length ≤ L.reverse.length := by
    intro L' hL'; rw [List.length_reverse]; exact hmax L' hL'
  have hmem := longest_path_head_neighbors (isPathList_reverse hL) hrev_max hyS ?_
  · exact List.mem_reverse.mp hmem
  · have hrev0 : L.reverse[0]'(by rw [List.length_reverse]; exact isPathList_pos_len hL) =
        L[L.length - 1]'(Nat.sub_lt (isPathList_pos_len hL) zero_lt_one) := by
      rw [List.getElem_reverse]; simp
    rw [hrev0]; exact hadj.symm

private lemma cycle_from_crossing_chords {V : Type*} {H : SimpleGraph V} {S : Finset V}
    {L : List V} (hL : IsPathList H S L) (hlen : 3 ≤ L.length)
    {i : ℕ} (hi : i + 1 < L.length)
    (h0 : H.Adj (L[0]'(by omega)) (L[i + 1]'hi))
    (hlast : H.Adj (L[L.length - 1]'(by omega)) (L[i]'(by omega))) :
    ∃ c : Fin L.length → V, IsCycleMap H L.length c ∧ ∀ k, c k ∈ S := by
  let f : Fin L.length → ℕ := fun k => if k.1 ≤ i then k.1 else L.length - 1 - (k.1 - (i + 1))
  have hf_lt : ∀ k : Fin L.length, f k < L.length := by
    intro k; have hk := k.isLt; dsimp [f]; split_ifs <;> omega
  have hf_inj : Function.Injective f := by
    intro a b hab
    have ha := a.isLt; have hb := b.isLt
    dsimp [f] at hab
    split_ifs at hab with h1 h2 h2 <;> ext <;> omega
  let c : Fin L.length → V := fun k => L[f k]'(hf_lt k)
  refine ⟨c, ⟨hlen, ?_, ?_⟩, fun k => hL.2.2.1 _ (List.getElem_mem _)⟩
  · intro a b hab
    have hidx : f a = f b := (List.Nodup.getElem_inj_iff hL.2.1).mp hab
    exact hf_inj hidx
  · intro k
    have hk := k.isLt
    let next : Fin L.length := ⟨(k.1 + 1) % L.length, Nat.mod_lt _ (by omega)⟩
    change H.Adj (c k) (c next)
    by_cases hk1 : k.1 < i
    · have hn1 : next.1 = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have hfk : f k = k.1 := by dsimp [f]; exact if_pos (by omega)
      have hfnext : f next = k.1 + 1 := by dsimp [f]; rw [hn1]; exact if_pos (by omega)
      have hadj := hL.2.2.2 k.1 (by omega)
      dsimp [c]; convert hadj using 2
    · by_cases hk2 : k.1 = i
      · have hn1 : next.1 = i + 1 := by
          dsimp [next]; rw [hk2]; exact Nat.mod_eq_of_lt (by omega)
        have hfk : f k = i := by dsimp [f]; rw [if_pos (by omega), hk2]
        have hfnext : f next = L.length - 1 := by
          dsimp [f]; rw [hn1, if_neg (by omega)]; omega
        dsimp [c]; convert hlast.symm using 2
      · by_cases hk3 : k.1 + 1 < L.length
        · have hn1 : next.1 = k.1 + 1 := Nat.mod_eq_of_lt hk3
          have hfk : f k = L.length - 1 - (k.1 - (i + 1)) := by dsimp [f]; exact if_neg (by omega)
          have hfnext : f next = L.length - 1 - (k.1 + 1 - (i + 1)) := by
            dsimp [f]; rw [hn1, if_neg (by omega)]
          have hidx_eq : f next + 1 = f k := by omega
          have hadj := hL.2.2.2 (f next) (by omega)
          dsimp [c]; convert hadj.symm using 2
          exact hidx_eq.symm
        · have hklast : k.1 = L.length - 1 := by omega
          have hn1 : next.1 = 0 := by
            dsimp [next]; rw [show k.1 + 1 = L.length by omega, Nat.mod_self]
          have hfk : f k = i + 1 := by dsimp [f]; rw [if_neg (by omega)]; omega
          have hfnext : f next = 0 := by dsimp [f]; rw [if_pos (by rw [hn1]; omega), hn1]
          dsimp [c]; convert h0.symm using 2

private lemma cycle_extend_if_proper {V : Type*} [DecidableEq V] {H : SimpleGraph V} {S : Finset V}
    (hconn : ConnIn H S) {m : ℕ} {c : Fin m → V} (hc : IsCycleMap H m c)
    (hcS : ∀ i, c i ∈ S) (hproper : Finset.univ.image c ≠ S) :
    ∃ L : List V, IsPathList H S L ∧ L.length = m + 1 := by
  have hm := hc.1
  let T := Finset.univ.image c
  have hTS : T ⊆ S := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hcS i
  have hTne : T.Nonempty := ⟨c ⟨0, by omega⟩, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
  have hSdiff : (S \ T).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
    exact hproper (Finset.Subset.antisymm hTS h)
  obtain ⟨x, hx⟩ := hSdiff
  have hxS := (Finset.mem_sdiff.mp hx).1
  have hxNT := (Finset.mem_sdiff.mp hx).2
  obtain ⟨t, htT, Q, hQ, hQnot⟩ := first_hit_path hTS hxS hTne hconn
  rcases hQ with ⟨hQp, hQlen, hQ0, hQlast⟩
  have hQ2 : 2 ≤ Q.length := by
    by_contra hlt
    have hlen1 : Q.length = 1 := by omega
    have heq : Q[0] = Q[Q.length - 1] := by congr 1; omega
    rw [hQ0, hQlast] at heq
    exact hxNT (heq ▸ htT)
  let y := Q[Q.length - 2]'(by omega)
  have hyNT : y ∉ T := hQnot (Q.length - 2) (by omega)
  have hyS : y ∈ S := hQp.2.2.1 y (List.getElem_mem _)
  have hyt : H.Adj y t := by
    have hadj := hQp.2.2.2 (Q.length - 2) (by omega)
    convert hadj using 2
    rw [← hQlast]; congr 1; omega
  rcases Finset.mem_image.mp htT with ⟨j, _, hj⟩
  subst hj
  let L : List V := y :: List.ofFn (fun k : Fin m => c ⟨(j.1 + k.1) % m, Nat.mod_lt _ (by omega)⟩)
  refine ⟨L, ⟨by simp [L], List.nodup_cons.mpr ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro hy_in
    rw [List.mem_ofFn] at hy_in
    rcases hy_in with ⟨k, hk⟩
    exact hyNT (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hk⟩)
  · rw [List.nodup_ofFn]
    intro a b hab
    have h := hc.2.1 hab
    have hval := congrArg Fin.val h; dsimp at hval
    have ha := a.isLt; have hb := b.isLt
    have hdiff : (a.1 + j.1) % m = (b.1 + j.1) % m := by
      simpa [Nat.add_comm] using hval
    have hlt : ∀ u < m, (u + j.1) % m = if u + j.1 < m then u + j.1 else u + j.1 - m := by
      intro u hu; split_ifs with hlt <;> [exact Nat.mod_eq_of_lt hlt;
        exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))]
    rw [hlt a.1 ha, hlt b.1 hb] at hdiff
    split_ifs at hdiff <;> ext <;> omega
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact hyS
    · rw [List.mem_ofFn] at hz'
      rcases hz' with ⟨k, rfl⟩
      exact hcS _
  · intro i hi
    have hLlen : L.length = m + 1 := by simp [L]
    cases i with
    | zero =>
      simp only [L, List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_ofFn]
      have h0eq : (j.1 + 0) % m = j.1 := by rw [Nat.add_zero, Nat.mod_eq_of_lt j.isLt]
      convert hyt using 2; ext; exact h0eq
    | succ r =>
      simp only [L, List.getElem_cons_succ, List.getElem_ofFn]
      have hadj := hc.2.2 ⟨(j.1 + r) % m, Nat.mod_lt _ (by omega)⟩
      convert hadj using 2; ext; dsimp
      rw [Nat.mod_add_mod, Nat.add_assoc]
  · simp [L]

private lemma cycle_from_longest_path_ge_d1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {S : Finset V} {d : ℕ}
    (hd : 2 ≤ d) (hSne : S.Nonempty) (hdeg : ∀ w ∈ S, d ≤ degIn H S w) :
    ∃ m ≥ d + 1, ∃ c : Fin m → V, IsCycleMap H m c ∧ ∀ i, c i ∈ S := by
  obtain ⟨L, hL, hmax⟩ := longest_path_in (H := H) hSne
  have hL0S : L[0]'(isPathList_pos_len hL) ∈ S := hL.2.2.1 _ (List.getElem_mem _)
  let N0 := H.neighborFinset (L[0]'(isPathList_pos_len hL)) ∩ S
  have hN0_sub : N0 ⊆ L.tail.toFinset := by
    intro y hy
    rw [Finset.mem_inter, mem_neighborFinset] at hy
    have hymem := longest_path_head_neighbors hL hmax hy.2 hy.1.symm
    rcases List.exists_cons_of_ne_nil hL.1 with ⟨a, t, hL_eq⟩
    have ha0 : a = L[0]'(isPathList_pos_len hL) := by simp [hL_eq]
    rw [hL_eq] at hymem ⊢
    rcases List.mem_cons.mp hymem with rfl | hyt
    · exact False.elim (H.ne_of_adj hy.1 ha0.symm)
    · exact List.mem_toFinset.mpr hyt
  have hN0_card : d ≤ N0.card := hdeg _ hL0S
  let idxs := (Finset.range L.length).filter (fun i => 0 < i ∧ H.Adj (L[0]'(isPathList_pos_len hL)) (L[i]? |>.getD (L[0]'(isPathList_pos_len hL))))
  -- Even cleaner: take index j = Nat.find? No, Finset.max' on {i ∈ range L.length | ...}
  let I0 := (Finset.range L.length).filter (fun i =>
    ∃ (hi : i < L.length), 0 < i ∧ H.Adj (L[0]'(isPathList_pos_len hL)) (L[i]'hi))
  have hN0_inj : N0.card ≤ I0.card := by
    -- Every y ∈ N0 appears at some index i ∈ I0
    have himg : N0 ⊆ I0.image (fun i => L.getD i (L[0]'(isPathList_pos_len hL))) := by
      intro y hy
      rw [Finset.mem_inter, mem_neighborFinset] at hy
      have hymem := longest_path_head_neighbors hL hmax hy.2 hy.1.symm
      obtain ⟨i, hi, hLi⟩ := List.mem_iff_getElem.mp hymem
      have hi0 : 0 < i := by
        rcases Nat.eq_zero_or_pos i with rfl | hpos
        · exact False.elim (H.ne_of_adj hy.1 hLi)
        · exact hpos
      refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi, hi0, hLi ▸ hy.1⟩, ?_⟩
      simp [List.getD_eq_getElem?_getD, hi, hLi]
    exact le_trans (Finset.card_le_card himg) Finset.card_image_le
  have hI0_ne : I0.Nonempty := Finset.card_pos.mp (by omega)
  let j := I0.max' hI0_ne
  have hj_mem := Finset.mem_filter.mp (I0.max'_mem hI0_ne)
  obtain ⟨hj_lt, hj_pos, hj_adj⟩ := hj_mem.2
  have hj_ge_d : d ≤ j := by
    have hsub : I0 ⊆ Finset.Icc 1 j := by
      intro i hi
      have him := Finset.mem_filter.mp hi
      exact Finset.mem_Icc.mpr ⟨him.2.2.1, I0.le_max' i hi⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard
    omega
  -- Cycle of length j + 1 formed by L.take (j + 1)
  let c : Fin (j + 1) → V := fun k => L[k.1]'(by have := k.isLt; omega)
  refine ⟨j + 1, by omega, c, ⟨by omega, ?_, ?_⟩, fun k => hL.2.2.1 _ (List.getElem_mem _)⟩
  · intro a b hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hL.2.1).mp hab)
  · intro k
    have hk := k.isLt
    let next : Fin (j + 1) := ⟨(k.1 + 1) % (j + 1), Nat.mod_lt _ (by omega)⟩
    change H.Adj (c k) (c next)
    by_cases hklast : k.1 = j
    · have hn1 : next.1 = 0 := by dsimp [next]; rw [hklast, Nat.mod_self]
      have hck : c k = L[j]'(by omega) := by dsimp [c]; congr 1
      have hcn : c next = L[0]'(by omega) := by dsimp [c]; congr 1
      rw [hck, hcn]; exact hj_adj.symm
    · have hn1 : next.1 = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have hadj := hL.2.2.2 k.1 (by omega)
      dsimp [c]; convert hadj using 2

private lemma cycle_of_small_card {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {S : Finset V} {d : ℕ}
    (hd : 2 ≤ d) (hScard : 3 ≤ S.card) (hScard_le : S.card ≤ 2 * d)
    (hconn : ConnIn H S) (hdeg : ∀ w ∈ S, d ≤ degIn H S w) :
    ∃ c : Fin S.card → V, IsCycleMap H S.card c := by
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨L, hL, hmax⟩ := longest_path_in (H := H) hSne
  have hlen_le_S : L.length ≤ S.card := isPathList_length_le_card hL
  have hlen_ge3 : 3 ≤ L.length := by
    have hL0S := hL.2.2.1 _ (List.getElem_mem (isPathList_pos_len hL))
    have hN0 : d ≤ (H.neighborFinset (L[0]'(isPathList_pos_len hL)) ∩ S).card := hdeg _ hL0S
    have hsub : H.neighborFinset (L[0]'(isPathList_pos_len hL)) ∩ S ⊆ L.toFinset := fun y hy => by
      rw [Finset.mem_inter, mem_neighborFinset] at hy
      exact List.mem_toFinset.mpr (longest_path_head_neighbors hL hmax hy.2 hy.1.symm)
    have h0_in : L[0]'(isPathList_pos_len hL) ∈ L.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
    have h0_not : L[0]'(isPathList_pos_len hL) ∉ H.neighborFinset (L[0]'(isPathList_pos_len hL)) ∩ S := by
      intro hmem; rw [Finset.mem_inter, mem_neighborFinset] at hmem; exact H.ne_of_adj hmem.1 rfl
    have hsub2 : H.neighborFinset (L[0]'(isPathList_pos_len hL)) ∩ S ⊆ L.toFinset.erase (L[0]'(isPathList_pos_len hL)) :=
      Finset.subset_erase.mpr ⟨hsub, h0_not⟩
    have hc := Finset.card_le_card hsub2
    rw [Finset.card_erase_of_mem h0_in, List.toFinset_card_of_nodup hL.2.1] at hc
    omega
  -- Crossing chords via Pigeonhole on Fin (L.length - 1)
  let A := (Finset.range (L.length - 1)).filter (fun i =>
    ∃ (hi : i + 1 < L.length), H.Adj (L[0]'(by omega)) (L[i + 1]'hi))
  let B := (Finset.range (L.length - 1)).filter (fun i =>
    ∃ (hi : i < L.length), H.Adj (L[L.length - 1]'(by omega)) (L[i]'hi))
  have hA_card : d ≤ A.card := by
    let N0 := H.neighborFinset (L[0]'(by omega)) ∩ S
    have hle : N0.card ≤ A.card := by
      have himg : N0 ⊆ A.image (fun i => L.getD (i + 1) (L[0]'(by omega))) := by
        intro y hy
        rw [Finset.mem_inter, mem_neighborFinset] at hy
        have hymem := longest_path_head_neighbors hL hmax hy.2 hy.1.symm
        obtain ⟨k, hk, hLk⟩ := List.mem_iff_getElem.mp hymem
        have hk0 : 0 < k := by
          rcases Nat.eq_zero_or_pos k with rfl | hpos
          · exact False.elim (H.ne_of_adj hy.1 hLk)
          · exact hpos
        have hidx : k - 1 + 1 = k := by omega
        refine Finset.mem_image.mpr ⟨k - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩, ?_⟩
        · simp only [hidx]; exact hLk ▸ hy.1
        · simp [List.getD_eq_getElem?_getD, hidx, hk, hLk]
      exact le_trans (Finset.card_le_card himg) Finset.card_image_le
    exact le_trans (hdeg _ (hL.2.2.1 _ (List.getElem_mem _))) hle
  have hB_card : d ≤ B.card := by
    let N1 := H.neighborFinset (L[L.length - 1]'(by omega)) ∩ S
    have hle : N1.card ≤ B.card := by
      have himg : N1 ⊆ B.image (fun i => L.getD i (L[0]'(by omega))) := by
        intro y hy
        rw [Finset.mem_inter, mem_neighborFinset] at hy
        have hymem := longest_path_last_neighbors hL hmax hy.2 hy.1
        obtain ⟨k, hk, hLk⟩ := List.mem_iff_getElem.mp hymem
        have hklast : k < L.length - 1 := by
          by_contra hge
          have hkeq : k = L.length - 1 := by omega
          have heq : L[L.length - 1]'(by omega) = y := by rw [← hLk]; congr 1; omega
          exact H.ne_of_adj hy.1 heq
        refine Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hklast, hk, hLk ▸ hy.1⟩, ?_⟩
        simp [List.getD_eq_getElem?_getD, hk, hLk]
      exact le_trans (Finset.card_le_card himg) Finset.card_image_le
    exact le_trans (hdeg _ (hL.2.2.1 _ (List.getElem_mem _))) hle
  have hinter_ne : (A ∩ B).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hdisj : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr hemp
    have hunion : A ∪ B ⊆ Finset.range (L.length - 1) :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hsum := Finset.card_le_card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_range] at hsum
    omega
  obtain ⟨i, hiAB⟩ := hinter_ne
  rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hiAB
  obtain ⟨_, hi1, h0i⟩ := hiAB.1
  obtain ⟨_, hi2, hli⟩ := hiAB.2
  obtain ⟨c, hc, hcS⟩ := cycle_from_crossing_chords hL hlen_ge3 hi1 h0i hli
  have himg_eq : Finset.univ.image c = S := by
    by_contra hproper
    obtain ⟨L', hL', hL'len⟩ := cycle_extend_if_proper hconn hc hcS hproper
    have hle := hmax L' hL'
    omega
  have hlen_eq : L.length = S.card := by
    have := Finset.card_image_of_injective Finset.univ hc.2.1
    rw [himg_eq, Finset.card_univ, Fintype.card_fin] at this
    exact this.symm
  refine ⟨fun k => c ⟨k.1, by have := k.isLt; omega⟩, ⟨hScard, ?_, ?_⟩⟩
  · intro a b hab
    have h := congrArg Fin.val (hc.2.1 hab)
    dsimp at h; exact Fin.ext h
  · intro k
    have hadj := hc.2.2 ⟨k.1, by have := k.isLt; omega⟩
    convert hadj using 2; ext; dsimp; rw [hlen_eq]

-- ============================================================
-- Path & cycle replacement, connIn_sdiff_closed, and gap sums
-- ============================================================

private lemma replace_path_arc {V : Type*} {H : SimpleGraph V} {S : Finset V} {u v : V}
    {L Q : List V} (hL : IsPathBetween H S u v L)
    {i j : ℕ} (hi : i < j) (hj : j < L.length)
    (hQ : IsPathBetween H S (L[i]'(lt_trans hi hj)) (L[j]'hj) Q)
    (hQ3 : 3 ≤ Q.length)
    (hQint : ∀ (t : ℕ), 0 < t → (ht1 : t + 1 < Q.length) → Q[t]'(by omega) ∉ L) :
    ∃ L' : List V, IsPathBetween H S u v L' ∧ L'.length = L.length + Q.length - 1 - (j - i) := by
  rcases hL with ⟨hLp, hLlen, hLu, hLv⟩
  rcases hQ with ⟨hQp, hQlen, hQ0, hQlast⟩
  let L1 := L.take (i + 1)
  let Qm := (Q.drop 1).take (Q.length - 2)
  let L2 := L.drop j
  have hL1_len : L1.length = i + 1 := by simp [L1]; omega
  have hQm_len : Qm.length = Q.length - 2 := by
    simp [Qm, List.length_take]; omega
  have hL2_len : L2.length = L.length - j := by simp [L2]
  have hL1 : IsPathBetween H S u (L[i]'(lt_trans hi hj)) L1 := by
    refine ⟨isPathList_take hLp (by omega) (by omega), by omega, ?_, ?_⟩
    · rw [List.getElem_take]; exact hLu
    · rw [List.getElem_take]; congr 1; omega
  have hQm : IsPathBetween H S (Q[1]'(by omega)) (Q[Q.length - 2]'(by omega)) Qm := by
    have hQd := isPathList_drop hQp (by omega : 1 < Q.length)
    have hQt := isPathList_take hQd (k := Q.length - 2) (by omega) (by rw [List.length_drop]; omega)
    refine ⟨hQt, by omega, ?_, ?_⟩
    · rw [List.getElem_take, List.getElem_drop]
    · rw [List.getElem_take, List.getElem_drop]; congr 1; omega
  have hL2 : IsPathBetween H S (L[j]'hj) v L2 := by
    refine ⟨isPathList_drop hLp hj, by omega, ?_, ?_⟩
    · rw [List.getElem_drop]; congr 1
    · rw [List.getElem_drop]; convert hLv using 2; omega
  have hQm_not_L : ∀ x ∈ Qm, x ∉ L := by
    intro x hx hxL
    obtain ⟨t, ht, hxt⟩ := List.mem_iff_getElem.mp hx
    rw [List.getElem_take, List.getElem_drop] at hxt
    have hmem := hQint (1 + t) (by omega) (by omega)
    rw [hxt] at hmem; exact hmem hxL
  have hdisj1 : List.Disjoint L1 Qm := fun x hx1 hx2 =>
    hQm_not_L x hx2 (List.mem_of_mem_take hx1)
  have hadj1 : H.Adj (L[i]'(lt_trans hi hj)) (Q[1]'(by omega)) := by
    have ha := hQp.2.2.2 0 (by omega)
    rw [← hQ0]; exact ha
  have h12 := isPathBetween_append hL1 hQm hdisj1 hadj1
  have hdisj2 : List.Disjoint (L1 ++ Qm) L2 := by
    intro x hx12 hx2
    rcases List.mem_append.mp hx12 with hx1 | hxm
    · obtain ⟨a, ha, hxa⟩ := List.mem_iff_getElem.mp hx1
      obtain ⟨b, hb, hxb⟩ := List.mem_iff_getElem.mp hx2
      rw [List.getElem_take] at hxa
      rw [List.getElem_drop] at hxb
      have heq := hxa.trans hxb.symm
      have hinj := (List.Nodup.getElem_inj_iff hLp.2.1).mp heq
      omega
    · exact hQm_not_L x hxm (List.mem_of_mem_drop hx2)
  have hadj2 : H.Adj (Q[Q.length - 2]'(by omega)) (L[j]'hj) := by
    have ha := hQp.2.2.2 (Q.length - 2) (by omega)
    have heq : Q[Q.length - 2 + 1]'(by omega) = L[j]'hj := by
      rw [← hQlast]; congr 1; omega
    rw [← heq]; exact ha
  refine ⟨(L1 ++ Qm) ++ L2, isPathBetween_append h12 hL2 hdisj2 hadj2, ?_⟩
  rw [List.length_append, List.length_append, hL1_len, hQm_len, hL2_len]
  omega

private lemma replace_cycle_arc {V : Type*} [DecidableEq V] {H : SimpleGraph V} {S : Finset V}
    {m : ℕ} {c : Fin m → V} (hc : IsCycleMap H m c) (hcS : ∀ k, c k ∈ S)
    {i j : Fin m} (hij : i ≠ j) {Q : List V}
    (hQ : IsPathBetween H S (c i) (c j) Q) (hQ3 : 3 ≤ Q.length)
    (hQint : ∀ (t : ℕ) (ht0 : 0 < t) (ht1 : t + 1 < Q.length), Q[t] ∉ Finset.univ.image c) :
    ∃ m' ≥ 3, m' = m - ((j.1 + m - i.1) % m) + Q.length - 1 ∧
      ∃ c' : Fin m' → V, IsCycleMap H m' c' ∧ ∀ k, c' k ∈ S := by
  have hm := hc.1
  let d_fwd := (j.1 + m - i.1) % m
  have hd_pos : 0 < d_fwd := by
    dsimp [d_fwd]
    by_contra h0
    have hz : (j.1 + m - i.1) % m = 0 := by omega
    have hi_lt := i.isLt; have hj_lt := j.isLt
    have heq : i.1 = j.1 := by
      by_cases hji : i.1 ≤ j.1
      · have h1 : j.1 + m - i.1 = m + (j.1 - i.1) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hz; omega
      · have h1 : (j.1 + m - i.1) % m = j.1 + m - i.1 := Nat.mod_eq_of_lt (by omega)
        rw [h1] at hz; omega
    exact hij (Fin.ext heq)
  have hd_lt : d_fwd < m := Nat.mod_lt _ (by omega)
  have hj_mod : (i.1 + d_fwd) % m = j.1 := by
    have hi_lt := i.isLt; have hj_lt := j.isLt
    dsimp [d_fwd]
    by_cases hji : i.1 ≤ j.1
    · have h1 : j.1 + m - i.1 = m + (j.1 - i.1) := by omega
      have hsub : j.1 - i.1 < m := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hsub, Nat.add_sub_cancel' hji]
      exact Nat.mod_eq_of_lt hj_lt
    · have h1 : (j.1 + m - i.1) % m = j.1 + m - i.1 := Nat.mod_eq_of_lt (by omega)
      rw [h1, show i.1 + (j.1 + m - i.1) = m + j.1 by omega, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt hj_lt
  let rem := m - d_fwd - 1
  let m' := Q.length + rem
  have hm'_eq : m' = m - d_fwd + Q.length - 1 := by dsimp [m', rem]; omega
  rcases hQ with ⟨hQp, hQlen, hQ0, hQlast⟩
  let c' : Fin m' → V := fun k =>
    if k.1 < Q.length then Q.getD k.1 (c i)
    else c ⟨(j.1 + 1 + (k.1 - Q.length)) % m, Nat.mod_lt _ (by omega)⟩
  have hc'_S : ∀ k, c' k ∈ S := by
    intro k; dsimp [c']; split_ifs with hk
    · rw [List.getD_eq_getElem?_getD]; simp [hk]; exact hQp.2.2.1 _ (List.getElem_mem _)
    · exact hcS _
  have hc'_arc_range : ∀ t < rem, ((d_fwd + 1 + t) % m) ≠ 0 ∧ (d_fwd + 1 + t) % m < m := fun t ht =>
    ⟨by rw [Nat.mod_eq_of_lt (by omega)]; omega, Nat.mod_lt _ (by omega)⟩
  have hc'_inj : Function.Injective c' := by
    intro a b hab
    have ha := a.isLt; have hb := b.isLt
    dsimp [c'] at hab
    by_cases ha1 : a.1 < Q.length <;> by_cases hb1 : b.1 < Q.length
    · rw [if_pos ha1, if_pos hb1] at hab
      simp only [List.getD_eq_getElem?_getD, ha1, getElem?_pos, Option.getD_some, hb1] at hab
      exact Fin.ext ((List.Nodup.getElem_inj_iff hQp.2.1).mp hab)
    · rw [if_pos ha1, if_neg hb1] at hab
      exfalso
      by_cases ha0 : a.1 = 0
      · simp only [ha0, List.getD_eq_getElem?_getD, hQlen, getElem?_pos, Option.getD_some, hQ0] at hab
        have hidx := congrArg Fin.val (hc.2.1 hab); dsimp at hidx
        have hsub : 1 + (b.1 - Q.length) ≤ rem := by omega
        have hj_eq : j.1 = (i.1 + d_fwd) % m := hj_mod.symm
        have hcomb : (i.1 + (d_fwd + 1 + (b.1 - Q.length))) % m = i.1 := by
          calc (i.1 + (d_fwd + 1 + (b.1 - Q.length))) % m
              = ((i.1 + d_fwd) % m + (1 + (b.1 - Q.length)) % m) % m := by
                rw [Nat.add_assoc, ← Nat.add_assoc i.1 d_fwd, Nat.add_mod]
            _ = (j.1 + (1 + (b.1 - Q.length)) % m) % m := by rw [hj_mod]
            _ = (j.1 + 1 + (b.1 - Q.length)) % m := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
            _ = i.1 := hidx.symm
        have hstep : (d_fwd + 1 + (b.1 - Q.length)) % m = 0 := by
          have := Nat.mod_add_mod i.1 (d_fwd + 1 + (b.1 - Q.length)) m
          -- Wait: (i + x) % m = i -> x % m = 0
          have hi_lt := i.isLt
          have hx_lt : d_fwd + 1 + (b.1 - Q.length) < m := by omega
          have hmod_x : (i.1 + (d_fwd + 1 + (b.1 - Q.length))) % m =
              if i.1 + (d_fwd + 1 + (b.1 - Q.length)) < m then i.1 + (d_fwd + 1 + (b.1 - Q.length))
              else i.1 + (d_fwd + 1 + (b.1 - Q.length)) - m := by
            split_ifs with hlt <;> [exact Nat.mod_eq_of_lt hlt;
              exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))]
          rw [hmod_x] at hcomb
          split_ifs at hcomb <;> omega
        rw [Nat.mod_eq_of_lt (by omega)] at hstep; omega
      · by_cases ha_last : a.1 = Q.length - 1
        · simp only [ha_last, List.getD_eq_getElem?_getD, show Q.length - 1 < Q.length by omega,
            getElem?_pos, Option.getD_some, hQlast] at hab
          have hidx := congrArg Fin.val (hc.2.1 hab); dsimp at hidx
          have hj_lt := j.isLt
          have hx_lt : 1 + (b.1 - Q.length) < m := by omega
          have hmod : (j.1 + (1 + (b.1 - Q.length))) % m =
              if j.1 + (1 + (b.1 - Q.length)) < m then j.1 + (1 + (b.1 - Q.length))
              else j.1 + (1 + (b.1 - Q.length)) - m := by
            split_ifs with hlt <;> [exact Nat.mod_eq_of_lt hlt;
              exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))]
          rw [show j.1 + 1 + (b.1 - Q.length) = j.1 + (1 + (b.1 - Q.length)) by omega, hmod] at hidx
          split_ifs at hidx <;> omega
        · simp only [List.getD_eq_getElem?_getD, ha1, getElem?_pos, Option.getD_some] at hab
          exact hQint a.1 (by omega) (by omega) (by rw [hab]; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
    · rw [if_neg ha1, if_pos hb1] at hab
      exfalso
      -- symmetric to above
      by_cases hb0 : b.1 = 0
      · simp only [hb0, List.getD_eq_getElem?_getD, hQlen, getElem?_pos, Option.getD_some, hQ0] at hab
        have hidx := congrArg Fin.val (hc.2.1 hab.symm); dsimp at hidx
        have hcomb : (i.1 + (d_fwd + 1 + (a.1 - Q.length))) % m = i.1 := by
          calc (i.1 + (d_fwd + 1 + (a.1 - Q.length))) % m
              = ((i.1 + d_fwd) % m + (1 + (a.1 - Q.length)) % m) % m := by
                rw [Nat.add_assoc, ← Nat.add_assoc i.1 d_fwd, Nat.add_mod]
            _ = (j.1 + (1 + (a.1 - Q.length)) % m) % m := by rw [hj_mod]
            _ = (j.1 + 1 + (a.1 - Q.length)) % m := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
            _ = i.1 := hidx.symm
        have hi_lt := i.isLt
        have hmod_x : (i.1 + (d_fwd + 1 + (a.1 - Q.length))) % m =
            if i.1 + (d_fwd + 1 + (a.1 - Q.length)) < m then i.1 + (d_fwd + 1 + (a.1 - Q.length))
            else i.1 + (d_fwd + 1 + (a.1 - Q.length)) - m := by
          split_ifs with hlt <;> [exact Nat.mod_eq_of_lt hlt;
            exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))]
        rw [hmod_x] at hcomb; split_ifs at hcomb <;> omega
      · by_cases hb_last : b.1 = Q.length - 1
        · simp only [hb_last, List.getD_eq_getElem?_getD, show Q.length - 1 < Q.length by omega,
            getElem?_pos, Option.getD_some, hQlast] at hab
          have hidx := congrArg Fin.val (hc.2.1 hab.symm); dsimp at hidx
          have hj_lt := j.isLt
          have hmod : (j.1 + (1 + (a.1 - Q.length))) % m =
              if j.1 + (1 + (a.1 - Q.length)) < m then j.1 + (1 + (a.1 - Q.length))
              else j.1 + (1 + (a.1 - Q.length)) - m := by
            split_ifs with hlt <;> [exact Nat.mod_eq_of_lt hlt;
              exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))]
          rw [show j.1 + 1 + (a.1 - Q.length) = j.1 + (1 + (a.1 - Q.length)) by omega, hmod] at hidx
          split_ifs at hidx <;> omega
        · simp only [List.getD_eq_getElem?_getD, hb1, getElem?_pos, Option.getD_some] at hab
          exact hQint b.1 (by omega) (by omega) (by rw [← hab]; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
    · rw [if_neg ha1, if_neg hb1] at hab
      have hidx := congrArg Fin.val (hc.2.1 hab); dsimp at hidx
      have hj_lt := j.isLt
      have hmod : ∀ t < rem, (j.1 + 1 + t) % m =
          if j.1 + 1 + t < m then j.1 + 1 + t else j.1 + 1 + t - m := by
        intro t ht; split_ifs with hlt <;> [exact Nat.mod_eq_of_lt hlt;
          exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))]
      rw [hmod (a.1 - Q.length) (by omega), hmod (b.1 - Q.length) (by omega)] at hidx
      split_ifs at hidx <;> ext <;> omega
  refine ⟨m', by omega, hm'_eq, c', ⟨by omega, hc'_inj, ?_⟩, hc'_S⟩
  intro k
  have hk := k.isLt
  let next : Fin m' := ⟨(k.1 + 1) % m', Nat.mod_lt _ (by omega)⟩
  change H.Adj (c' k) (c' next)
  by_cases hk1 : k.1 + 1 < Q.length
  · have hn1 : next.1 = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
    have hck : c' k = Q[k.1]'(by omega) := by
      dsimp [c']; rw [if_pos (by omega), List.getD_eq_getElem?_getD]; simp [show k.1 < Q.length by omega]
    have hcn : c' next = Q[k.1 + 1]'hk1 := by
      dsimp [c']; rw [if_pos (by rw [hn1]; exact hk1), List.getD_eq_getElem?_getD]
      simp [hn1, hk1]
    rw [hck, hcn]; exact hQp.2.2.2 k.1 hk1
  · by_cases hk2 : k.1 = Q.length - 1
    · have hck : c' k = c j := by
        dsimp [c']; rw [if_pos (by omega), List.getD_eq_getElem?_getD]
        simp [hk2, show Q.length - 1 < Q.length by omega, hQlast]
      by_cases hrem0 : rem = 0
      · have hn1 : next.1 = 0 := by
          dsimp [next]; rw [show k.1 + 1 = m' by omega, Nat.mod_self]
        have hcn : c' next = c i := by
          dsimp [c']; rw [if_pos (by rw [hn1]; exact hQlen), List.getD_eq_getElem?_getD]
          simp [hn1, hQlen, hQ0]
        have hi_eq : i = ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
          ext; dsimp
          have hd_eq : d_fwd = m - 1 := by omega
          have h := hj_mod
          rw [hd_eq] at h
          have hi_lt := i.isLt
          have hmod : (i.1 + (m - 1)) % m = if i.1 = 0 then m - 1 else i.1 - 1 := by
            by_cases hi0 : i.1 = 0
            · rw [if_pos hi0, hi0, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
            · rw [if_neg hi0, show i.1 + (m - 1) = m + (i.1 - 1) by omega, Nat.add_mod_left]
              exact Nat.mod_eq_of_lt (by omega)
          rw [hmod] at h; split_ifs at h with hi0
          · rw [← h, hi0, show m - 1 + 1 = m by omega, Nat.mod_self]
          · rw [← h, show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt hi_lt]
        rw [hck, hcn, hi_eq]; exact hc.2.2 j
      · have hn1 : next.1 = Q.length := by
          dsimp [next]; rw [show k.1 + 1 = Q.length by omega, Nat.mod_eq_of_lt (by omega)]
        have hcn : c' next = c ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
          dsimp [c']; rw [if_neg (by rw [hn1]; omega)]
          congr 1; ext; dsimp; rw [hn1, Nat.sub_self, add_zero]
        rw [hck, hcn]; exact hc.2.2 j
    · by_cases hk3 : k.1 + 1 < m'
      · have hn1 : next.1 = k.1 + 1 := Nat.mod_eq_of_lt hk3
        have hck : c' k = c ⟨(j.1 + 1 + (k.1 - Q.length)) % m, Nat.mod_lt _ (by omega)⟩ := by
          dsimp [c']; rw [if_neg (by omega)]
        have hcn : c' next = c ⟨(((j.1 + 1 + (k.1 - Q.length)) % m) + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
          dsimp [c']; rw [if_neg (by rw [hn1]; omega)]
          congr 1; ext; dsimp
          rw [Nat.mod_add_mod, hn1, show j.1 + 1 + (k.1 - Q.length) + 1 = j.1 + 1 + (k.1 + 1 - Q.length) by omega]
        rw [hck, hcn]; exact hc.2.2 _
      · have hn1 : next.1 = 0 := by
          dsimp [next]; rw [show k.1 + 1 = m' by omega, Nat.mod_self]
        have hck : c' k = c ⟨(j.1 + 1 + (rem - 1)) % m, Nat.mod_lt _ (by omega)⟩ := by
          dsimp [c']; rw [if_neg (by omega)]
          congr 1; ext; dsimp; rw [show k.1 - Q.length = rem - 1 by omega]
        have hcn : c' next = c i := by
          dsimp [c']; rw [if_pos (by rw [hn1]; exact hQlen), List.getD_eq_getElem?_getD]
          simp [hn1, hQlen, hQ0]
        have hi_eq : i = ⟨(((j.1 + 1 + (rem - 1)) % m) + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
          ext; dsimp
          rw [Nat.mod_add_mod]
          have h1 : j.1 + 1 + (rem - 1) + 1 = j.1 + (m - d_fwd) := by dsimp [rem]; omega
          rw [h1, ← hj_mod, Nat.mod_add_mod]
          have h2 : i.1 + d_fwd + (m - d_fwd) = i.1 + m := by omega
          rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        rw [hck, hcn]
        have hadj := hc.2.2 ⟨(j.1 + 1 + (rem - 1)) % m, Nat.mod_lt _ (by omega)⟩
        convert hadj using 2

private lemma connIn_sdiff_closed {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {K : Finset V} (hK : ConnIn H K) {a : V} (ha : a ∈ K) {C : Finset V}
    (hCsub : C ⊆ K.erase a) (hCcl : ∀ x ∈ C, ∀ y ∈ K.erase a, H.Adj x y → y ∈ C) :
    ConnIn H (K \ C) := by
  let K' := K \ C
  have haC : a ∉ C := fun h => (Finset.mem_erase.mp (hCsub h)).1 rfl
  intro u huK' v hvK'
  by_contra hnot_uv
  have hnot : ¬ ConnIn H K' := fun h => hnot_uv (h u huK' v hvK')
  obtain ⟨D, hDss, hDne, hDcl⟩ := cut_component_split hnot
  have hexD' : ∃ D' ⊂ K', D'.Nonempty ∧ a ∉ D' ∧ ∀ x ∈ D', ∀ y ∈ K', H.Adj x y → y ∈ D' := by
    by_cases haD : a ∈ D
    · refine ⟨K' \ D, ?_, ?_, fun h => (Finset.mem_sdiff.mp h).2 haD, ?_⟩
      · rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.sdiff_subset, ?_⟩
        intro heq
        obtain ⟨w, hw⟩ := hDne
        exact (Finset.mem_sdiff.mp (heq.symm ▸ hDss.1 hw)).2 hw
      · obtain ⟨w, hw1, hw2⟩ := Finset.exists_of_ssubset hDss
        exact ⟨w, Finset.mem_sdiff.mpr ⟨hw1, hw2⟩⟩
      · intro x hx y hy hxy
        rw [Finset.mem_sdiff] at hx ⊢
        exact ⟨hy, fun hyD => hx.2 (hDcl y hyD x hx.1 hxy.symm)⟩
    · exact ⟨D, hDss, hDne, haD, hDcl⟩
  obtain ⟨D', hD'ss, hD'ne, haD', hD'cl⟩ := hexD'
  have hD'cl_K : ∀ x ∈ D', ∀ y ∈ K, H.Adj x y → y ∈ D' := by
    intro x hx y hy hxy
    by_cases hyC : y ∈ C
    · have hxK' := hD'ss.1 hx
      have hxa : x ≠ a := fun h => haD' (h ▸ hx)
      have hxC := hCcl y hyC x (Finset.mem_erase.mpr ⟨hxa, Finset.sdiff_subset hxK'⟩) hxy.symm
      exact False.elim ((Finset.mem_sdiff.mp hxK').2 hxC)
    · exact hD'cl x hx y (Finset.mem_sdiff.mpr ⟨hy, hyC⟩) hxy
  obtain ⟨x0, hx0⟩ := hD'ne
  obtain ⟨Lx, hLx, hLxlen, hLx0, hLxlast⟩ := hK x0 (Finset.sdiff_subset (hD'ss.1 hx0)) a ha
  have hLx_in_D' : ∀ i : ℕ, (hi : i < Lx.length) → Lx[i] ∈ D' := by
    intro i
    induction i with
    | zero => intro hi; rw [hLx0]; exact hx0
    | succ j ih =>
      intro hi
      exact hD'cl_K _ (ih (by omega)) _ (hLx.2.2.1 _ (List.getElem_mem _)) (hLx.2.2.2 j (by omega))
  have ha_in : a ∈ D' := by
    have h := hLx_in_D' (Lx.length - 1) (Nat.sub_lt hLxlen zero_lt_one)
    rw [hLxlast] at h; exact h
  exact haD' ha_in

private lemma telescope_sub_sum (r : ℕ) (hr : 1 ≤ r) (f : ℕ → ℕ)
    (hmono : ∀ t, t + 1 < r → f t ≤ f (t + 1)) :
    ∑ t ∈ Finset.range (r - 1), (f (t + 1) - f t) = f (r - 1) - f 0 := by
  induction r with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k' =>
      have hk_ge : 1 ≤ k' + 1 := by omega
      have hmono' : ∀ t, t + 1 < k' + 1 → f t ≤ f (t + 1) := fun t ht => hmono t (by omega)
      have ih_eq := ih hk_ge hmono'
      simp only [Nat.add_sub_cancel] at ih_eq ⊢
      rw [Finset.sum_range_succ, ih_eq]
      have hle1 : f 0 ≤ f k' := by
        clear ih ih_eq
        have hstep : ∀ m ≤ k', f 0 ≤ f m := by
          intro m hm
          induction m with
          | zero => exact le_rfl
          | succ m' ihm => exact le_trans (ihm (by omega)) (hmono' m' (by omega))
        exact hstep k' le_rfl
      have hle2 := hmono k' (by omega)
      omega

private lemma sorted_indices_of (M : ℕ) (I_set : Finset ℕ) (hsub : I_set ⊆ Finset.range M) :
    ∃ idx : ℕ → ℕ,
      (∀ t < I_set.card, idx t ∈ I_set ∧ idx t < M) ∧
      (∀ t, t + 1 < I_set.card → idx t < idx (t + 1)) ∧
      (∀ i ∈ I_set, ∃ t < I_set.card, idx t = i) := by
  classical
  let L := (List.range M).filter (fun i => decide (i ∈ I_set))
  have hL_nodup : L.Nodup := List.nodup_range.filter _
  have hL_pair : L.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hL_toFinset : L.toFinset = I_set := by
    ext i; simp only [L, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_range.mp (hsub h), h⟩⟩
  have hL_len : L.length = I_set.card := by
    rw [← List.toFinset_card_of_nodup hL_nodup, hL_toFinset]
  let idx : ℕ → ℕ := fun t => L.getD t 0
  have hidx_eq : ∀ (t : ℕ) (ht : t < L.length), idx t = L[t]'ht := fun t ht => by
    simp [idx, List.getD_eq_getElem?_getD, ht]
  refine ⟨idx, ?_, ?_, ?_⟩
  · intro t ht
    have htL : t < L.length := by omega
    rw [hidx_eq t htL]
    have hmem : L[t]'htL ∈ I_set := by
      rw [← hL_toFinset, List.mem_toFinset]; exact List.getElem_mem htL
    exact ⟨hmem, Finset.mem_range.mp (hsub hmem)⟩
  · intro t ht
    have ht1 : t < L.length := by omega
    have ht2 : t + 1 < L.length := by omega
    rw [hidx_eq t ht1, hidx_eq (t + 1) ht2]
    exact (List.pairwise_iff_getElem.mp hL_pair) t (t + 1) ht1 ht2 (by omega)
  · intro i hi
    have hiL : i ∈ L := by rw [← List.mem_toFinset, hL_toFinset]; exact hi
    obtain ⟨t, htL, hLt⟩ := List.mem_iff_getElem.mp hiL
    exact ⟨t, by omega, by rw [hidx_eq t htL, hLt]⟩

-- ============================================================
-- Connectivity helpers, path wrapping through K, and Dirac (u,v)-path
-- ============================================================

private lemma connIn_of_2conn {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {S : Finset V} (hS : 3 ≤ S.card) (h2 : ∀ a ∈ S, ConnIn H (S.erase a)) :
    ConnIn H S := by
  intro u hu v hv
  by_cases huv : u = v
  · subst huv; exact reachIn_refl hu
  · have hne : ((S.erase u).erase v).Nonempty := by
      have hc : 1 ≤ ((S.erase u).erase v).card := by
        have h1 : (S.erase u).card = S.card - 1 := Finset.card_erase_of_mem hu
        by_cases hv' : v ∈ S.erase u
        · rw [Finset.card_erase_of_mem hv', h1]; omega
        · rw [Finset.erase_eq_of_notMem hv', h1]; omega
      exact Finset.card_pos.mp hc
    obtain ⟨a, ha⟩ := hne
    have ha_ne_v : a ≠ v := (Finset.mem_erase.mp ha).1
    have ha1 := Finset.mem_erase.mp (Finset.mem_erase.mp ha).2
    have hu' : u ∈ S.erase a := Finset.mem_erase.mpr ⟨ha1.1.symm, hu⟩
    have hv' : v ∈ S.erase a := Finset.mem_erase.mpr ⟨ha_ne_v.symm, hv⟩
    exact reachIn_mono (Finset.erase_subset _ _) (h2 a ha1.2 u hu' v hv')

private lemma closed_component_of {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {R : Finset V} {x0 : V} (hx0 : x0 ∈ R) :
    ∃ K ⊆ R, x0 ∈ K ∧ ConnIn H K ∧ ∀ y ∈ K, ∀ z ∈ R, H.Adj y z → z ∈ K := by
  classical
  let K := R.filter (fun y => ReachIn H R x0 y)
  have hKR : K ⊆ R := Finset.filter_subset _ R
  have hx0K : x0 ∈ K := Finset.mem_filter.mpr ⟨hx0, reachIn_refl hx0⟩
  have hcl : ∀ y ∈ K, ∀ z ∈ R, H.Adj y z → z ∈ K := by
    intro y hy z hz hyz
    rw [Finset.mem_filter] at hy ⊢
    exact ⟨hz, reachIn_trans hy.2 (reachIn_cons hy.1 hyz (reachIn_refl hz))⟩
  have hconn : ConnIn H K := by
    have hreach0 : ∀ y ∈ K, ReachIn H K x0 y := by
      intro y hy
      obtain ⟨L, hL, hlen, h0, hlast⟩ := (Finset.mem_filter.mp hy).2
      refine ⟨L, ⟨hL.1, hL.2.1, ?_, hL.2.2.2⟩, hlen, h0, hlast⟩
      intro z hz
      obtain ⟨i, hi, hzi⟩ := List.mem_iff_getElem.mp hz
      rw [Finset.mem_filter]
      refine ⟨hL.2.2.1 z hz, L.take (i + 1), isPathList_take hL (by omega) (by omega), ?_, ?_, ?_⟩
      · rw [List.length_take]; exact Nat.lt_min.mpr ⟨by omega, hlen⟩
      · rw [List.getElem_take]; exact h0
      · rw [List.getElem_take]; convert hzi using 2; rw [List.length_take]; omega
    intro u hu v hv
    exact reachIn_trans (reachIn_symm (hreach0 u hu)) (hreach0 v hv)
  exact ⟨K, hKR, hx0K, hconn, hcl⟩

private lemma k_wrap_path {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {B K : Finset V} (hKB : K ⊆ B)
    {p q k1 k2 : V} (hp : p ∈ B) (hq : q ∈ B) (hpq : p ≠ q)
    (hpK : p ∉ K) (hqK : q ∉ K)
    (hpk1 : H.Adj p k1) (hk2q : H.Adj k2 q)
    {LK : List V} (hLK : IsPathBetween H K k1 k2 LK) :
    ∃ Q : List V, IsPathBetween H B p q Q ∧ 3 ≤ Q.length ∧
      Q.length = LK.length + 2 ∧
      ∀ (t : ℕ), 0 < t → (ht1 : t + 1 < Q.length) → Q[t]'(by omega) ∈ K := by
  have hLp : IsPathBetween H B p p [p] := by
    refine ⟨⟨by simp, List.nodup_singleton p, ?_, ?_⟩, by simp, rfl, rfl⟩
    · intro x hx; rw [List.mem_singleton.mp hx]; exact hp
    · intro i hi; simp at hi
  have hLq : IsPathBetween H B q q [q] := by
    refine ⟨⟨by simp, List.nodup_singleton q, ?_, ?_⟩, by simp, rfl, rfl⟩
    · intro x hx; rw [List.mem_singleton.mp hx]; exact hq
    · intro i hi; simp at hi
  have hLKB : IsPathBetween H B k1 k2 LK := isPathBetween_mono hKB hLK
  have hdisj1 : List.Disjoint [p] LK := by
    intro x hx1 hx2; rw [List.mem_singleton.mp hx1] at hx2
    exact hpK (hLK.1.2.2.1 p hx2)
  have h1 := isPathBetween_append hLp hLKB hdisj1 hpk1
  have hdisj2 : List.Disjoint ([p] ++ LK) [q] := by
    intro x hx1 hx2; rw [List.mem_singleton.mp hx2] at hx1
    rcases List.mem_append.mp hx1 with h1p | h2k
    · exact hpq (List.mem_singleton.mp h1p).symm
    · exact hqK (hLK.1.2.2.1 q h2k)
  have hQ := isPathBetween_append h1 hLq hdisj2 hk2q
  have hlen : ([p] ++ LK ++ [q]).length = LK.length + 2 := by simp
  have hLKpos : 0 < LK.length := hLK.2.1
  refine ⟨[p] ++ LK ++ [q], hQ, by omega, hlen, ?_⟩
  intro t ht0 ht1
  have heq : ([p] ++ LK ++ [q])[t]'(by simp; omega) = LK[t - 1]'(by simp at ht1; omega) := by
    have h1eq : ([p] ++ LK ++ [q]) = p :: (LK ++ [q]) := by simp
    have hidx1 : ([p] ++ LK ++ [q])[t]'(by simp; omega) = (p :: (LK ++ [q]))[t]'(by simp; omega) := by
      congr 1
    rw [hidx1]
    have hts : t = (t - 1) + 1 := by omega
    have hidx2 : (p :: (LK ++ [q]))[t]'(by simp; omega) = (p :: (LK ++ [q]))[(t - 1) + 1]'(by simp; omega) := by
      congr 1
    rw [hidx2, List.getElem_cons_succ, List.getElem_append_left (by simp at ht1; omega)]
  rw [heq]
  exact hLK.1.2.2.1 _ (List.getElem_mem _)

private lemma path_through_K_basic {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {B P_set K : Finset V} (hKB : K ⊆ B) (hKP : Disjoint K P_set) (hKconn : ConnIn H K)
    {p q : V} (hp : p ∈ B) (hq : q ∈ B) (hpP : p ∈ P_set) (hqP : q ∈ P_set) (hpq : p ≠ q)
    {k1 k2 : V} (hk1 : k1 ∈ K) (hk2 : k2 ∈ K) (hpk1 : H.Adj p k1) (hk2q : H.Adj k2 q) :
    ∃ Q : List V, IsPathBetween H B p q Q ∧ 3 ≤ Q.length ∧
      ∀ (t : ℕ), 0 < t → (ht1 : t + 1 < Q.length) → Q[t]'(by omega) ∈ K := by
  obtain ⟨LK, hLK⟩ := hKconn k1 hk1 k2 hk2
  obtain ⟨Q, hQ, hQ3, _, hQint⟩ := k_wrap_path hKB hp hq hpq
    (Finset.disjoint_right.mp hKP hpP) (Finset.disjoint_right.mp hKP hqP) hpk1 hk2q hLK
  exact ⟨Q, hQ, hQ3, hQint⟩

private lemma dirac_uv_path_aux {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    ∀ n : ℕ, ∀ B : Finset V, B.card = n → 3 ≤ B.card →
      (∀ a ∈ B, ConnIn H (B.erase a)) →
      ∀ u v : V, u ∈ B → v ∈ B → u ≠ v →
      ∀ d : ℕ, 1 ≤ d → (∀ w ∈ B, w ≠ u → w ≠ v → d ≤ degIn H B w) →
      ∃ L : List V, IsPathBetween H B u v L ∧ d + 1 ≤ L.length := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    classical
    intro B hBlen hBcard h2conn u v hu hv huv d hd hdeg
    by_cases hd1 : d = 1
    · subst hd1
      have hconn := connIn_of_2conn hBcard h2conn
      obtain ⟨L, hL⟩ := hconn u hu v hv
      have h2 : 2 ≤ L.length := by
        by_contra hlt
        have hlen1 : L.length = 1 := by have := hL.2.1; omega
        have heq : L[0]'(hL.2.1) = L[L.length - 1]'(Nat.sub_lt hL.2.1 zero_lt_one) := by
          congr 1; omega
        rw [hL.2.2.1, hL.2.2.2] at heq
        exact huv heq
      exact ⟨L, hL, h2⟩
    · have hd2 : 2 ≤ d := by omega
      have hconn := connIn_of_2conn hBcard h2conn
      obtain ⟨L, hL, hmax⟩ := longest_uv_path_in (hconn u hu v hv)
      by_cases hLge : d + 1 ≤ L.length
      · exact ⟨L, hL, hLge⟩
      · exfalso
        have hLle : L.length ≤ d := by omega
        let P_set := L.toFinset
        have hPB : P_set ⊆ B := fun x hx => hL.1.2.2.1 x (List.mem_toFinset.mp hx)
        have hPcard : P_set.card = L.length := List.toFinset_card_of_nodup hL.1.2.1
        have hdiff_ne : (B \ P_set).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
          have hBeq : P_set = B := Finset.Subset.antisymm hPB hemp
          have hB_le_d : B.card ≤ d := by rw [← hBeq, hPcard]; exact hLle
          have hex_w : ((B.erase u).erase v).Nonempty := by
            have hc : 1 ≤ ((B.erase u).erase v).card := by
              have h1 : (B.erase u).card = B.card - 1 := Finset.card_erase_of_mem hu
              by_cases hv' : v ∈ B.erase u
              · rw [Finset.card_erase_of_mem hv', h1]; omega
              · rw [Finset.erase_eq_of_notMem hv', h1]; omega
            exact Finset.card_pos.mp hc
          obtain ⟨w, hw⟩ := hex_w
          have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
          have hwu := Finset.mem_erase.mp (Finset.mem_erase.mp hw).2
          have hdw := hdeg w hwu.2 hwu.1 hwv
          have hdw_le := degIn_le_card_sub_one H hwu.2
          omega
        obtain ⟨x0, hx0⟩ := hdiff_ne
        obtain ⟨K, hKsub, hx0K, hKconn, hKcl⟩ := closed_component_of (H := H) hx0
        have hKB : K ⊆ B := fun y hy => (Finset.mem_sdiff.mp (hKsub hy)).1
        have hKP : Disjoint K P_set := by
          rw [Finset.disjoint_left]; intro y hy; exact (Finset.mem_sdiff.mp (hKsub hy)).2
        have hK_deg : ∀ w ∈ K, d ≤ degIn H B w := by
          intro w hw
          have hwB := hKB hw
          have hwNP : w ∉ P_set := Finset.disjoint_left.mp hKP hw
          have huP : u ∈ P_set := List.mem_toFinset.mpr (hL.2.2.1 ▸ List.getElem_mem hL.2.1)
          have hvP : v ∈ P_set := List.mem_toFinset.mpr
            (hL.2.2.2 ▸ List.getElem_mem (Nat.sub_lt hL.2.1 zero_lt_one))
          exact hdeg w hwB (fun h => hwNP (h ▸ huP)) (fun h => hwNP (h ▸ hvP))
        have hK_nbr_sub : ∀ w ∈ K, H.neighborFinset w ∩ B ⊆ K ∪ P_set := by
          intro w hw y hy
          rw [Finset.mem_inter, mem_neighborFinset] at hy
          by_cases hyP : y ∈ P_set
          · exact Finset.mem_union_right _ hyP
          · exact Finset.mem_union_left _ (hKcl w hw y (Finset.mem_sdiff.mpr ⟨hy.2, hyP⟩) hy.1)
        let N_P := P_set.filter (fun p => ∃ k ∈ K, H.Adj k p)
        let r := N_P.card
        have hr_ge2 : 2 ≤ r := by
          by_contra hlt
          have hle1 : N_P.card ≤ 1 := by omega
          have hex_a : ∃ a ∈ P_set, N_P ⊆ {a} := by
            by_cases h0 : N_P.card = 0
            · rw [Finset.card_eq_zero] at h0
              exact ⟨u, List.mem_toFinset.mpr (hL.2.2.1 ▸ List.getElem_mem hL.2.1), by simp [h0]⟩
            · have h1 : N_P.card = 1 := by omega
              obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
              have haNP : a ∈ N_P := by rw [ha]; exact Finset.mem_singleton_self a
              exact ⟨a, (Finset.mem_filter.mp haNP).1, by rw [ha]⟩
          obtain ⟨a, haP, hNPsub⟩ := hex_a
          have haB : a ∈ B := hPB haP
          have h2a := h2conn a haB
          -- Pick b ∈ P_set \ {a} (since 2 ≤ L.length)
          have hP2 : 2 ≤ P_set.card := by
            rw [hPcard]
            by_contra hlt2
            have hL1 : L.length = 1 := by have := hL.2.1; omega
            have heq : L[0]'(hL.2.1) = L[L.length - 1]'(Nat.sub_lt hL.2.1 zero_lt_one) := by
              congr 1; omega
            rw [hL.2.2.1, hL.2.2.2] at heq; exact huv heq
          obtain ⟨b, hbP, hba⟩ : ∃ b ∈ P_set, b ≠ a := by
            have := Finset.one_lt_card.mp (by omega : 1 < P_set.card)
            rcases this with ⟨x, hx, y, hy, hxy⟩
            by_cases hxa : x = a
            · exact ⟨y, hy, hxa ▸ hxy.symm⟩
            · exact ⟨x, hx, hxa⟩
          have hb_era : b ∈ B.erase a := Finset.mem_erase.mpr ⟨hba, hPB hbP⟩
          have hx0_ne_a : x0 ≠ a := fun h => (Finset.mem_sdiff.mp (hKsub hx0K)).2 (h ▸ haP)
          have hx0_era : x0 ∈ B.erase a := Finset.mem_erase.mpr ⟨hx0_ne_a, hKB hx0K⟩
          obtain ⟨Lx, hLx, hLxlen, hLx0, hLxlast⟩ := h2a x0 hx0_era b hb_era
          have hLx_K : ∀ i : ℕ, (hi : i < Lx.length) → Lx[i] ∈ K := by
            intro i
            induction i with
            | zero => intro hi; rw [hLx0]; exact hx0K
            | succ j ihj =>
              intro hi
              have hj := ihj (by omega)
              have hadj := hLx.2.2.2 j (by omega)
              have hmem := hLx.2.2.1 _ (List.getElem_mem hi)
              have hne_a := (Finset.mem_erase.mp hmem).1
              have hyB := (Finset.mem_erase.mp hmem).2
              by_cases hyP : Lx[j + 1]'hi ∈ P_set
              · exfalso
                have hNP : Lx[j + 1]'hi ∈ N_P := Finset.mem_filter.mpr ⟨hyP, _, hj, hadj⟩
                exact hne_a (Finset.mem_singleton.mp (hNPsub hNP))
              · exact hKcl _ hj _ (Finset.mem_sdiff.mpr ⟨hyB, hyP⟩) hadj
          have hbK : b ∈ K := by
            have := hLx_K (Lx.length - 1) (Nat.sub_lt hLxlen zero_lt_one)
            rw [hLxlast] at this; exact this
          exact Finset.disjoint_left.mp hKP hbK hbP
        -- Sorted indices of N_P along L
        let I_set := (Finset.range L.length).filter (fun i => ∃ (hi : i < L.length), L[i]'hi ∈ N_P)
        have hI_card : I_set.card = r := by
          have himg : I_set.image (fun i => L.getD i u) = N_P := by
            ext p; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, I_set]
            constructor
            · rintro ⟨i, ⟨hi, hi', hp'⟩, rfl⟩
              simpa [List.getD_eq_getElem?_getD, hi] using hp'
            · intro hp
              have hpL : p ∈ L := List.mem_toFinset.mp (Finset.filter_subset _ _ hp)
              obtain ⟨i, hi, hLi⟩ := List.mem_iff_getElem.mp hpL
              refine ⟨i, ⟨hi, hi, hLi ▸ hp⟩, ?_⟩
              simp [List.getD_eq_getElem?_getD, hi, hLi]
          change I_set.card = N_P.card
          rw [← himg, Finset.card_image_of_injOn]
          intro i1 hi1 i2 hi2 heq
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi1 hi2
          simp only [List.getD_eq_getElem?_getD, hi1.1, hi2.1, getElem?_pos, Option.getD_some] at heq
          exact (List.Nodup.getElem_inj_iff hL.1.2.1).mp heq
        obtain ⟨idx, hidx_in, hidx_mono, hidx_surj⟩ :=
          sorted_indices_of L.length I_set (Finset.filter_subset _ _)
        rw [hI_card] at hidx_in hidx_mono hidx_surj
        have hidx_lt_L : ∀ t < r, idx t < L.length := fun t ht => (hidx_in t ht).2
        have hidx_NP : ∀ t (ht : t < r), L[idx t]'(hidx_lt_L t ht) ∈ N_P := by
          intro t ht
          have hmem := Finset.mem_filter.mp (hidx_in t ht).1
          exact hmem.2.2
        -- Helper to convert any internal path Q of length >= m between idx t1 and idx t2 into idx t2 - idx t1 >= m - 1
        have hgap_ge : ∀ t1 t2 (ht1 : t1 < r) (ht2 : t2 < r) (hlt : t1 < t2) (Q : List V),
            IsPathBetween H B (L[idx t1]'(hidx_lt_L t1 ht1)) (L[idx t2]'(hidx_lt_L t2 ht2)) Q →
            3 ≤ Q.length →
            (∀ (s : ℕ), 0 < s → (hs1 : s + 1 < Q.length) → Q[s]'(by omega) ∈ K) →
            Q.length - 1 ≤ idx t2 - idx t1 := by
          intro t1 t2 ht1 ht2 hlt Q hQ hQ3 hQint
          have hidx_lt12 : idx t1 < idx t2 := by
            have hstep : ∀ d0, t1 + d0 + 1 < r → idx t1 < idx (t1 + d0 + 1) := by
              intro d0; induction d0 with
              | zero => intro hd0; exact hidx_mono t1 hd0
              | succ m ihm => intro hm; exact lt_trans (ihm (by omega)) (hidx_mono _ hm)
            have heq : t2 = t1 + (t2 - t1 - 1) + 1 := by omega
            rw [heq]; exact hstep (t2 - t1 - 1) (by omega)
          have hQnotL : ∀ (s : ℕ), 0 < s → (hs1 : s + 1 < Q.length) → Q[s]'(by omega) ∉ L := by
            intro s hs0 hs1 hsL
            exact Finset.disjoint_left.mp hKP (hQint s hs0 hs1) (List.mem_toFinset.mpr hsL)
          obtain ⟨L', hL', hL'len⟩ := replace_path_arc hL hidx_lt12 (hidx_lt_L t2 ht2) hQ hQ3 hQnotL
          have hle := hmax L' hL'
          omega
        -- Every consecutive gap is >= 2
        have hconsec_2 : ∀ t (ht : t + 1 < r), 2 ≤ idx (t + 1) - idx t := by
          intro t ht
          obtain ⟨_, k1, hk1, hpk1⟩ := Finset.mem_filter.mp (hidx_NP t (by omega))
          obtain ⟨_, k2, hk2, hpk2⟩ := Finset.mem_filter.mp (hidx_NP (t + 1) ht)
          have hne : L[idx t]'(hidx_lt_L t (by omega)) ≠ L[idx (t + 1)]'(hidx_lt_L (t + 1) ht) := by
            intro heq
            have hinj := (List.Nodup.getElem_inj_iff hL.1.2.1).mp heq
            have := hidx_mono t ht; omega
          obtain ⟨Q, hQ, hQ3, hQint⟩ := path_through_K_basic hKB hKP hKconn
            (hPB (Finset.filter_subset _ _ (hidx_NP t (by omega))))
            (hPB (Finset.filter_subset _ _ (hidx_NP (t + 1) ht)))
            (Finset.filter_subset _ _ (hidx_NP t (by omega)))
            (Finset.filter_subset _ _ (hidx_NP (t + 1) ht))
            hne hk1 hk2 hpk1.symm hpk2
          have hle := hgap_ge t (t + 1) (by omega) ht (by omega) Q hQ hQ3 hQint
          omega
        -- Thus 2 * (r - 1) <= L.length - 1 <= d - 1, giving 3 <= d and r < d
        have hsum_2 : 2 * (r - 1) ≤ L.length - 1 := by
          have htel := telescope_sub_sum r (by omega) idx (fun t ht => (hidx_mono t ht).le)
          have hsum_ge : ∑ _t ∈ Finset.range (r - 1), 2 ≤ ∑ t ∈ Finset.range (r - 1), (idx (t + 1) - idx t) :=
            Finset.sum_le_sum fun t ht => hconsec_2 t (by rw [Finset.mem_range] at ht; omega)
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul, htel] at hsum_ge
          have hlast_lt := hidx_lt_L (r - 1) (by omega)
          omega
        have hr_lt_d : r < d := by omega
        have hd3 : 3 ≤ d := by omega
        have hK2 : 2 ≤ K.card := by
          by_contra hK1
          have hKeq1 : K.card = 1 := by
            have := Finset.card_pos.mpr ⟨x0, hx0K⟩; omega
          obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hKeq1
          have hzK : z ∈ K := by rw [hz]; exact Finset.mem_singleton_self z
          have hdz := hK_deg z hzK
          have hsub : H.neighborFinset z ∩ B ⊆ N_P := by
            intro y hy
            have hy' := hK_nbr_sub z hzK hy
            rw [Finset.mem_inter, mem_neighborFinset] at hy
            rcases Finset.mem_union.mp hy' with hyK | hyP
            · rw [hz, Finset.mem_singleton] at hyK
              exact False.elim (H.ne_of_adj hy.1 hyK.symm)
            · exact Finset.mem_filter.mpr ⟨hyP, z, hzK, hy.1⟩
          have hle := Finset.card_le_card hsub
          change degIn H B z ≤ r at hle
          omega
        -- Helper: at least 2 vertices of K attach to P_set (from h2conn)
        have hattach2 : ∀ k0 ∈ K, ∃ p ∈ P_set, ∃ w ∈ K.erase k0, H.Adj w p := by
          intro k0 hk0
          by_contra hno
          push Not at hno
          have hk0B := hKB hk0
          have hw0_ex : ∃ w0 ∈ K, w0 ≠ k0 := by
            obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < K.card)
            by_cases h : a = k0
            · exact ⟨b, hb, h ▸ hab.symm⟩
            · exact ⟨a, ha, h⟩
          obtain ⟨w0, hw0K, hw0_ne⟩ := hw0_ex
          have hw0_era : w0 ∈ K.erase k0 := Finset.mem_erase.mpr ⟨hw0_ne, hw0K⟩
          have hw0_ne : w0 ≠ k0 := (Finset.mem_erase.mp hw0_era).1
          have hw0K : w0 ∈ K := Finset.erase_subset _ _ hw0_era
          have hu_ne : u ≠ k0 := fun h => Finset.disjoint_left.mp hKP (h ▸ hk0)
            (List.mem_toFinset.mpr (hL.2.2.1 ▸ List.getElem_mem hL.2.1))
          have hw0B : w0 ∈ B.erase k0 := Finset.mem_erase.mpr ⟨hw0_ne, hKB hw0K⟩
          have huB : u ∈ B.erase k0 := Finset.mem_erase.mpr ⟨hu_ne, hu⟩
          obtain ⟨Lw, hLw, hLwlen, hLw0, hLwlast⟩ := h2conn k0 hk0B w0 hw0B u huB
          have hLw_K : ∀ i : ℕ, (hi : i < Lw.length) → Lw[i] ∈ K.erase k0 := by
            intro i; induction i with
            | zero => intro hi; rw [hLw0]; exact hw0_era
            | succ j ihj =>
              intro hi
              have hj := ihj (by omega)
              have hadj := hLw.2.2.2 j (by omega)
              have hmem := hLw.2.2.1 _ (List.getElem_mem hi)
              have hne_k0 := (Finset.mem_erase.mp hmem).1
              have hyB := (Finset.mem_erase.mp hmem).2
              by_cases hyP : Lw[j + 1]'hi ∈ P_set
              · exact False.elim (hno _ hyP _ hj hadj)
              · exact Finset.mem_erase.mpr ⟨hne_k0, hKcl _ (Finset.erase_subset _ _ hj) _
                  (Finset.mem_sdiff.mpr ⟨hyB, hyP⟩) hadj⟩
          have hu_in_K : u ∈ K.erase k0 := by
            have := hLw_K (Lw.length - 1) (Nat.sub_lt hLwlen zero_lt_one)
            rw [hLwlast] at this; exact this
          exact Finset.disjoint_left.mp hKP (Finset.erase_subset _ _ hu_in_K)
            (List.mem_toFinset.mpr (hL.2.2.1 ▸ List.getElem_mem hL.2.1))
        -- Split on whether K is 2-connected
        by_cases hK2conn : ∀ a ∈ K, ConnIn H (K.erase a)
        · -- Case 1: K is 2-connected!
          let good := (Finset.range (r - 1)).filter (fun t =>
            ∃ (ht : t + 1 < r), ∃ k1 ∈ K, ∃ k2 ∈ K, k1 ≠ k2 ∧
              H.Adj (L[idx t]'(hidx_lt_L t (by omega))) k1 ∧
              H.Adj (L[idx (t + 1)]'(hidx_lt_L (t + 1) ht)) k2)
          -- For any t < r - 1 with t ∉ good, L[idx t] and L[idx (t+1)] share the exact same single neighbor in K
          have hbad_eq : ∀ t (ht : t + 1 < r), t ∉ good →
              ∃ k0 ∈ K, (∀ k ∈ K, H.Adj (L[idx t]'(hidx_lt_L t (by omega))) k → k = k0) ∧
                (∀ k ∈ K, H.Adj (L[idx (t + 1)]'(hidx_lt_L (t + 1) ht)) k → k = k0) := by
            intro t ht hnb
            rw [Finset.mem_filter, Finset.mem_range, not_and_or] at hnb
            have hnot : ¬ ∃ k1 ∈ K, ∃ k2 ∈ K, k1 ≠ k2 ∧
                H.Adj (L[idx t]'(hidx_lt_L t (by omega))) k1 ∧
                H.Adj (L[idx (t + 1)]'(hidx_lt_L (t + 1) ht)) k2 := by
              rcases hnb with h | h
              · exfalso; exact h (by omega)
              · intro hex
                rcases hex with ⟨k1, hk1, k2, hk2, hne, ha1, ha2⟩
                exact h ⟨ht, k1, hk1, k2, hk2, hne, ha1, ha2⟩
            obtain ⟨_, k0, hk0, hpk0⟩ := Finset.mem_filter.mp (hidx_NP t (by omega))
            obtain ⟨_, k1, hk1, hpk1⟩ := Finset.mem_filter.mp (hidx_NP (t + 1) ht)
            have hk01 : k0 = k1 := by
              by_contra hne
              exact hnot ⟨k0, hk0, k1, hk1, hne, hpk0.symm, hpk1.symm⟩
            subst hk01
            refine ⟨k0, hk0, ?_, ?_⟩
            · intro k hk hadj
              by_contra hne
              exact hnot ⟨k, hk, k0, hk0, hne, hadj, hpk1.symm⟩
            · intro k hk hadj
              by_contra hne
              exact hnot ⟨k0, hk0, k, hk, Ne.symm hne, hpk0.symm, hadj⟩
          by_cases hg0 : good.card = 0
          · rw [Finset.card_eq_zero] at hg0
            have h0_mem : 0 < r := by omega
            obtain ⟨_, k0, hk0, hpk0⟩ := Finset.mem_filter.mp (hidx_NP 0 h0_mem)
            have hall_k0 : ∀ t (ht : t < r), ∀ k ∈ K, H.Adj (L[idx t]'(hidx_lt_L t ht)) k → k = k0 := by
              intro t
              induction t with
              | zero =>
                intro ht k hk hadj
                have hnb : 0 ∉ good := by rw [hg0]; exact Finset.notMem_empty 0
                obtain ⟨k', hk', hk'0, _⟩ := hbad_eq 0 (by omega) hnb
                have heq0 := hk'0 k0 hk0 hpk0.symm
                rw [heq0]; exact hk'0 k hk hadj
              | succ m ihm =>
                intro ht k hk hadj
                have hnb : m ∉ good := by rw [hg0]; exact Finset.notMem_empty m
                obtain ⟨km, hkm, hkm0, hkm1⟩ := hbad_eq m ht hnb
                obtain ⟨_, ka, hka, hpka⟩ := Finset.mem_filter.mp (hidx_NP m (by omega))
                have hka_k0 := ihm (by omega) ka hka hpka.symm
                have hka_km := hkm0 ka hka hpka.symm
                rw [← hka_k0, hka_km]
                exact hkm1 k hk hadj
            obtain ⟨p, hpP, w, hw_era, hwp⟩ := hattach2 k0 hk0
            have hpNP : p ∈ N_P := Finset.mem_filter.mpr ⟨hpP, w, Finset.erase_subset _ _ hw_era, hwp⟩
            have hpL : p ∈ L := List.mem_toFinset.mp hpP
            obtain ⟨i, hiL, hLi⟩ := List.mem_iff_getElem.mp hpL
            have hiI : i ∈ I_set := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiL, hiL, hLi ▸ hpNP⟩
            obtain ⟨t, ht, hidx_eq⟩ := hidx_surj i hiI
            have hadj_p : H.Adj (L[idx t]'(hidx_lt_L t ht)) w := by
              have hidx_li : L[idx t]'(hidx_lt_L t ht) = p := by
                rw [← hLi]; congr 1
              rw [hidx_li]; exact hwp.symm
            exact (Finset.mem_erase.mp hw_era).1 (hall_k0 t ht w (Finset.erase_subset _ _ hw_era) hadj_p)
          · have hbad_chain : ∀ a d0 (had0 : a + d0 < r), 1 ≤ d0 →
                (∀ s < d0, (a + s) ∉ good) →
                ∀ k0 ∈ K, H.Adj (L[idx a]'(hidx_lt_L a (by omega))) k0 →
                ∀ t (ht : t ≤ d0), ∀ k ∈ K, H.Adj (L[idx (a + t)]'(hidx_lt_L (a + t) (by omega))) k → k = k0 := by
              intro a d0 had0 hd0 hnb k0 hk0 hpk0 t
              induction t with
              | zero =>
                intro _ k hk hadj
                obtain ⟨km, _, hkm0, _⟩ := hbad_eq a (by omega) (hnb 0 (by omega))
                have h1 := hkm0 k0 hk0 hpk0
                rw [h1]; exact hkm0 k hk hadj
              | succ m ihm =>
                intro hm_le k hk hadj
                have hnbm := hnb m (by omega)
                obtain ⟨km, hkm, hkm0, hkm1⟩ := hbad_eq (a + m) (by omega) hnbm
                obtain ⟨_, ka, hka, hpka⟩ := Finset.mem_filter.mp (hidx_NP (a + m) (by omega))
                have h1 := ihm (by omega) ka hka hpka.symm
                have h2 := hkm0 ka hka hpka.symm
                rw [← h1, h2]; exact hkm1 k hk hadj
            by_cases hg1 : good.card = 1
            · obtain ⟨t0, ht0_mem⟩ := Finset.card_eq_one.mp hg1
              have ht0_in : t0 ∈ good := by rw [ht0_mem]; exact Finset.mem_singleton_self t0
              have ht0_filt := Finset.mem_filter.mp ht0_in
              obtain ⟨ht0_lt, k1, hk1, k2, hk2, hk12, hpk1, hpk2⟩ := ht0_filt.2
              let dK := if r = 2 then d - 2 else d - 1
              have hdK_ge1 : 1 ≤ dK := by dsimp [dK]; split_ifs <;> omega
              have hdK_sum : d ≤ 2 + dK := by dsimp [dK]; split_ifs <;> omega
              have hleft_own : 1 ≤ t0 → ∀ t (ht : t ≤ t0), ∀ k ∈ K,
                  H.Adj (L[idx t]'(hidx_lt_L t (by omega))) k → k = k1 := by
                intro ht0_ge t ht_le k hk hadj
                have hnb : ∀ s < t0, (0 + s) ∉ good := by
                  intro s hs hs_in; rw [ht0_mem, Finset.mem_singleton] at hs_in; omega
                obtain ⟨_, k0, hk0, hpk0⟩ := Finset.mem_filter.mp (hidx_NP 0 (by omega))
                have hk1_eq := hbad_chain 0 t0 (by omega) ht0_ge hnb k0 hk0 hpk0.symm t0 le_rfl k1 hk1 (by simpa using hpk1)
                have hk_eq := hbad_chain 0 t0 (by omega) ht0_ge hnb k0 hk0 hpk0.symm t ht_le k hk (by simpa using hadj)
                rw [hk_eq, hk1_eq]
              have hright_own : t0 + 1 < r - 1 → ∀ t (ht : t < r), t0 + 1 ≤ t → ∀ k ∈ K,
                  H.Adj (L[idx t]'(hidx_lt_L t ht)) k → k = k2 := by
                intro ht0_r t ht ht_ge k hk hadj
                let d0 := r - 1 - (t0 + 1)
                have hnb : ∀ s < d0, (t0 + 1 + s) ∉ good := by
                  intro s hs hs_in; rw [ht0_mem, Finset.mem_singleton] at hs_in; omega
                have hidx_eq' : idx (t0 + 1 + (t - (t0 + 1))) = idx t := by congr 1; omega
                have hL_eq' : L[idx (t0 + 1 + (t - (t0 + 1)))]'(hidx_lt_L _ (by omega)) = L[idx t]'(hidx_lt_L t ht) := by
                  congr 1
                have hadj' : H.Adj (L[idx (t0 + 1 + (t - (t0 + 1)))]'(hidx_lt_L _ (by omega))) k := by
                  rw [hL_eq']; exact hadj
                exact hbad_chain (t0 + 1) d0 (by omega) (by omega) hnb k2 hk2 hpk2
                  (t - (t0 + 1)) (by omega) k hk hadj'
              by_cases hKeq2 : K.card = 2
              · have hK_set : K = {k1, k2} := by
                  have hsub : ({k1, k2} : Finset V) ⊆ K := by
                    intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx2
                    · exact hk1
                    · rw [Finset.mem_singleton.mp hx2]; exact hk2
                  have hcard2 : ({k1, k2} : Finset V).card = 2 := Finset.card_pair hk12
                  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
                have hdeg_le_K : ∀ w ∈ K, degIn H B w ≤ 1 + (H.neighborFinset w ∩ N_P).card := by
                  intro w hw
                  have hsub : H.neighborFinset w ∩ B ⊆ K.erase w ∪ (H.neighborFinset w ∩ N_P) := by
                    intro y hy
                    have hy' := hK_nbr_sub w hw hy
                    rw [Finset.mem_inter, mem_neighborFinset] at hy
                    rcases Finset.mem_union.mp hy' with hyK | hyP
                    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨(H.ne_of_adj hy.1).symm, hyK⟩)
                    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(mem_neighborFinset ..).mpr hy.1,
                        Finset.mem_filter.mpr ⟨hyP, w, hw, hy.1⟩⟩)
                  have hc := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
                  rw [Finset.card_erase_of_mem hw, hKeq2] at hc
                  exact hc
                by_cases hr2 : r = 2
                · by_cases hd3_eq : d = 3
                  · have hne : L[idx t0]'(hidx_lt_L t0 (by omega)) ≠ L[idx (t0 + 1)]'(hidx_lt_L (t0 + 1) (by omega)) := by
                      intro heq
                      have hinj := (List.Nodup.getElem_inj_iff hL.1.2.1).mp heq
                      have := hidx_mono t0 (by omega); omega
                    -- In K = {k1, k2}, ConnIn H K gives H.Adj k1 k2
                    obtain ⟨LK, hLK⟩ := hKconn k1 hk1 k2 hk2
                    have hLK2 : 2 ≤ LK.length := by
                      by_contra hlt
                      have h1 : LK.length = 1 := by have := hLK.2.1; omega
                      have heq : LK[0]'(hLK.2.1) = LK[LK.length - 1]'(Nat.sub_lt hLK.2.1 zero_lt_one) := by congr 1; omega
                      rw [hLK.2.2.1, hLK.2.2.2] at heq; exact hk12 heq
                    obtain ⟨Q, hQ, hQ3, hQlen, hQint⟩ := k_wrap_path hKB
                      (hPB (Finset.filter_subset _ _ (hidx_NP t0 (by omega))))
                      (hPB (Finset.filter_subset _ _ (hidx_NP (t0 + 1) (by omega))))
                      hne (Finset.disjoint_right.mp hKP (Finset.filter_subset _ _ (hidx_NP t0 (by omega))))
                      (Finset.disjoint_right.mp hKP (Finset.filter_subset _ _ (hidx_NP (t0 + 1) (by omega))))
                      hpk1 hpk2.symm hLK
                    have hle := hgap_ge t0 (t0 + 1) (by omega) (by omega) (by omega) Q hQ hQ3 hQint
                    have hlast_lt := hidx_lt_L (t0 + 1) (by omega)
                    omega
                  · have hk1_le : (H.neighborFinset k1 ∩ N_P).card ≤ 2 :=
                      le_trans (Finset.card_le_card Finset.inter_subset_right) (by omega)
                    have hd1 := hK_deg k1 hk1
                    have hle := hdeg_le_K k1 hk1
                    omega
                · by_cases ht0_0 : t0 = 0
                  · -- r >= 3, t0 = 0: k1 only touches L[idx 0] -> deg k1 <= 2
                    have hsub_k1 : H.neighborFinset k1 ∩ N_P ⊆ {L[idx 0]'(hidx_lt_L 0 (by omega))} := by
                      intro p hp
                      rw [Finset.mem_inter, mem_neighborFinset] at hp
                      have hpL : p ∈ L := List.mem_toFinset.mp (Finset.filter_subset _ _ hp.2)
                      obtain ⟨i, hiL, hLi⟩ := List.mem_iff_getElem.mp hpL
                      have hiI : i ∈ I_set := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiL, hiL, hLi ▸ hp.2⟩
                      obtain ⟨t, ht, hidx_eq⟩ := hidx_surj i hiI
                      by_cases ht0' : t = 0
                      · subst ht0'; rw [Finset.mem_singleton, ← hLi]; congr 1; exact hidx_eq.symm
                      · exfalso
                        have hadj_t : H.Adj (L[idx t]'(hidx_lt_L t ht)) k1 := by
                          have : L[idx t]'(hidx_lt_L t ht) = p := by rw [← hLi]; congr 1
                          rw [this]; exact hp.1.symm
                        exact hk12 (hright_own (by omega) t ht (by omega) k1 hk1 hadj_t)
                    have hc1 := le_trans (hK_deg k1 hk1) (hdeg_le_K k1 hk1)
                    have hc2 := le_trans (Finset.card_le_card hsub_k1) (by rw [Finset.card_singleton])
                    omega
                  · by_cases ht0_end : t0 + 1 = r - 1
                    · -- r >= 3, t0 = r - 2: k2 only touches L[idx (r - 1)]
                      have hsub_k2 : H.neighborFinset k2 ∩ N_P ⊆ {L[idx (r - 1)]'(hidx_lt_L (r - 1) (by omega))} := by
                        intro p hp
                        rw [Finset.mem_inter, mem_neighborFinset] at hp
                        have hpL : p ∈ L := List.mem_toFinset.mp (Finset.filter_subset _ _ hp.2)
                        obtain ⟨i, hiL, hLi⟩ := List.mem_iff_getElem.mp hpL
                        have hiI : i ∈ I_set := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiL, hiL, hLi ▸ hp.2⟩
                        obtain ⟨t, ht, hidx_eq⟩ := hidx_surj i hiI
                        by_cases htr : t = r - 1
                        · subst htr; rw [Finset.mem_singleton, ← hLi]; congr 1; exact hidx_eq.symm
                        · exfalso
                          have hadj_t : H.Adj (L[idx t]'(hidx_lt_L t ht)) k2 := by
                            have : L[idx t]'(hidx_lt_L t ht) = p := by rw [← hLi]; congr 1
                            rw [this]; exact hp.1.symm
                          exact hk12 (hleft_own (by omega) t (by omega) k2 hk2 hadj_t).symm
                      have hc1 := le_trans (hK_deg k2 hk2) (hdeg_le_K k2 hk2)
                      have hc2 := le_trans (Finset.card_le_card hsub_k2) (by rw [Finset.card_singleton])
                      omega
                    · -- 1 <= t0 < r - 2: N_P(k1) and N_P(k2) are disjoint!
                      have hdisj_k12 : Disjoint (H.neighborFinset k1 ∩ N_P) (H.neighborFinset k2 ∩ N_P) := by
                        rw [Finset.disjoint_left]
                        intro p hp1 hp2
                        rw [Finset.mem_inter, mem_neighborFinset] at hp1 hp2
                        have hpL : p ∈ L := List.mem_toFinset.mp (Finset.filter_subset _ _ hp1.2)
                        obtain ⟨i, hiL, hLi⟩ := List.mem_iff_getElem.mp hpL
                        have hiI : i ∈ I_set := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiL, hiL, hLi ▸ hp1.2⟩
                        obtain ⟨t, ht, hidx_eq⟩ := hidx_surj i hiI
                        have hL_eq : L[idx t]'(hidx_lt_L t ht) = p := by rw [← hLi]; congr 1
                        by_cases htle : t ≤ t0
                        · exact hk12.symm (hleft_own (by omega) t htle k2 hk2 (hL_eq ▸ hp2.1.symm))
                        · exact hk12 (hright_own (by omega) t ht (by omega) k1 hk1 (hL_eq ▸ hp1.1.symm))
                      have hunion_sub : (H.neighborFinset k1 ∩ N_P) ∪ (H.neighborFinset k2 ∩ N_P) ⊆ N_P :=
                        Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
                      have hc_un := Finset.card_le_card hunion_sub
                      rw [Finset.card_union_of_disjoint hdisj_k12] at hc_un
                      have hc1 := le_trans (hK_deg k1 hk1) (hdeg_le_K k1 hk1)
                      have hc2 := le_trans (hK_deg k2 hk2) (hdeg_le_K k2 hk2)
                      change _ ≤ r at hc_un; omega
              · -- 3 <= K.card!
                have hK3 : 3 ≤ K.card := by omega
                have hdegK_uv : ∀ w ∈ K, w ≠ k1 → w ≠ k2 → dK ≤ degIn H K w := by
                  intro w hw hwk1 hwk2
                  have hsubB : H.neighborFinset w ∩ B ⊆ (H.neighborFinset w ∩ K) ∪ (H.neighborFinset w ∩ N_P) := by
                    intro y hy
                    have hy' := hK_nbr_sub w hw hy
                    rw [Finset.mem_inter, mem_neighborFinset] at hy
                    rcases Finset.mem_union.mp hy' with hyK | hyP
                    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(mem_neighborFinset ..).mpr hy.1, hyK⟩)
                    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(mem_neighborFinset ..).mpr hy.1,
                        Finset.mem_filter.mpr ⟨hyP, w, hw, hy.1⟩⟩)
                  have hNP_w_le : (H.neighborFinset w ∩ N_P).card ≤ if r = 2 then 2 else 1 := by
                    split_ifs with hr2
                    · exact le_trans (Finset.card_le_card Finset.inter_subset_right) (by omega)
                    · have hsub_s : ∃ q0 : V, H.neighborFinset w ∩ N_P ⊆ {q0} := by
                        by_cases ht0_0 : t0 = 0
                        · refine ⟨L[idx 0]'(hidx_lt_L 0 (by omega)), fun p hp => ?_⟩
                          rw [Finset.mem_inter, mem_neighborFinset] at hp
                          have hpL : p ∈ L := List.mem_toFinset.mp (Finset.filter_subset _ _ hp.2)
                          obtain ⟨i, hiL, hLi⟩ := List.mem_iff_getElem.mp hpL
                          have hiI : i ∈ I_set := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiL, hiL, hLi ▸ hp.2⟩
                          obtain ⟨t, ht, hidx_eq⟩ := hidx_surj i hiI
                          have hL_eq : L[idx t]'(hidx_lt_L t ht) = p := by rw [← hLi]; congr 1
                          by_cases ht0' : t = 0
                          · subst ht0'; rw [Finset.mem_singleton, ← hL_eq]
                          · exfalso; exact hwk2 (hright_own (by omega) t ht (by omega) w hw (hL_eq ▸ hp.1.symm))
                        · refine ⟨L[idx (r - 1)]'(hidx_lt_L (r - 1) (by omega)), fun p hp => ?_⟩
                          rw [Finset.mem_inter, mem_neighborFinset] at hp
                          have hpL : p ∈ L := List.mem_toFinset.mp (Finset.filter_subset _ _ hp.2)
                          obtain ⟨i, hiL, hLi⟩ := List.mem_iff_getElem.mp hpL
                          have hiI : i ∈ I_set := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiL, hiL, hLi ▸ hp.2⟩
                          obtain ⟨t, ht, hidx_eq⟩ := hidx_surj i hiI
                          have hL_eq : L[idx t]'(hidx_lt_L t ht) = p := by rw [← hLi]; congr 1
                          by_cases htle : t ≤ t0
                          · exfalso; exact hwk1 (hleft_own (by omega) t htle w hw (hL_eq ▸ hp.1.symm))
                          · by_cases htr : t = r - 1
                            · subst htr; rw [Finset.mem_singleton, ← hL_eq]
                            · exfalso; exact hwk2 (hright_own (by omega) t ht (by omega) w hw (hL_eq ▸ hp.1.symm))
                      obtain ⟨q0, hsub_q0⟩ := hsub_s
                      exact le_trans (Finset.card_le_card hsub_q0) (by rw [Finset.card_singleton])
                  have huc := le_trans (Finset.card_le_card hsubB) (Finset.card_union_le _ _)
                  have hwdeg := hK_deg w hw
                  change d ≤ degIn H B w at hwdeg
                  unfold degIn at hwdeg huc ⊢
                  dsimp [dK] at *; by_cases hr2' : r = 2
                  · simp [hr2'] at hNP_w_le ⊢; omega
                  · simp [hr2'] at hNP_w_le ⊢; omega
                have hK_lt_B : K.card < n := by
                  have hdisj := hKP
                  have huP : u ∈ P_set := List.mem_toFinset.mpr (hL.2.2.1 ▸ List.getElem_mem hL.2.1)
                  have hsu : K ⊆ B.erase u := Finset.subset_erase.mpr ⟨hKB, fun h => Finset.disjoint_left.mp hKP h huP⟩
                  have hc := Finset.card_le_card hsu
                  rw [Finset.card_erase_of_mem hu] at hc; omega
                obtain ⟨LK, hLK, hLKlen⟩ := ih K.card hK_lt_B K rfl hK3 hK2conn k1 k2 hk1 hk2 hk12 dK hdK_ge1 hdegK_uv
                have hne : L[idx t0]'(hidx_lt_L t0 (by omega)) ≠ L[idx (t0 + 1)]'(hidx_lt_L (t0 + 1) (by omega)) := by
                  intro heq
                  have := (List.Nodup.getElem_inj_iff hL.1.2.1).mp heq
                  have := hidx_mono t0 (by omega); omega
                obtain ⟨Q, hQ, hQ3, hQlen, hQint⟩ := k_wrap_path hKB
                  (hPB (Finset.filter_subset _ _ (hidx_NP t0 (by omega))))
                  (hPB (Finset.filter_subset _ _ (hidx_NP (t0 + 1) (by omega))))
                  hne (Finset.disjoint_right.mp hKP (Finset.filter_subset _ _ (hidx_NP t0 (by omega))))
                  (Finset.disjoint_right.mp hKP (Finset.filter_subset _ _ (hidx_NP (t0 + 1) (by omega))))
                  hpk1 hpk2.symm hLK
                have hgap := hgap_ge t0 (t0 + 1) (by omega) (by omega) (by omega) Q hQ hQ3 hQint
                have hlast_lt := hidx_lt_L (t0 + 1) (by omega)
                omega
            · -- good.card >= 2!
              have hg2 : 2 ≤ good.card := by omega
              have hgood_gap : ∀ t ∈ good, 2 + (d - r) ≤ idx (t + 1) - idx t := by
                intro t ht_mem
                have htf := Finset.mem_filter.mp ht_mem
                obtain ⟨ht, k1, hk1, k2, hk2, hk12, hpk1, hpk2⟩ := htf.2
                have hne : L[idx t]'(hidx_lt_L t (by omega)) ≠ L[idx (t + 1)]'(hidx_lt_L (t + 1) ht) := by
                  intro heq
                  have := (List.Nodup.getElem_inj_iff hL.1.2.1).mp heq
                  have := hidx_mono t ht; omega
                have hLK_ge : ∃ LK, IsPathBetween H K k1 k2 LK ∧ (d - r) + 1 ≤ LK.length := by
                  by_cases hKeq2 : K.card = 2
                  · have hK_set : K = {k1, k2} := by
                      have hsub : ({k1, k2} : Finset V) ⊆ K := by
                        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx2
                        · exact hk1
                        · rw [Finset.mem_singleton.mp hx2]; exact hk2
                      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hk12]; omega)).symm
                    have hsub : H.neighborFinset k1 ∩ B ⊆ K.erase k1 ∪ N_P := by
                      intro y hy
                      have hy' := hK_nbr_sub k1 hk1 hy
                      rw [Finset.mem_inter, mem_neighborFinset] at hy
                      rcases Finset.mem_union.mp hy' with hyK | hyP
                      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨(H.ne_of_adj hy.1).symm, hyK⟩)
                      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyP, k1, hk1, hy.1⟩)
                    have hc := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
                    rw [Finset.card_erase_of_mem hk1, hKeq2] at hc
                    have hd1 := hK_deg k1 hk1
                    unfold degIn at hd1
                    have hdr : d - r ≤ 1 := by omega
                    obtain ⟨LK, hLK⟩ := hKconn k1 hk1 k2 hk2
                    have hLK2 : 2 ≤ LK.length := by
                      by_contra hlt
                      have h1 : LK.length = 1 := by have := hLK.2.1; omega
                      have heq : LK[0]'(hLK.2.1) = LK[LK.length - 1]'(Nat.sub_lt hLK.2.1 zero_lt_one) := by congr 1; omega
                      rw [hLK.2.2.1, hLK.2.2.2] at heq; exact hk12 heq
                    exact ⟨LK, hLK, by omega⟩
                  · have hK3 : 3 ≤ K.card := by omega
                    have hdegK_uv : ∀ w ∈ K, w ≠ k1 → w ≠ k2 → d - r ≤ degIn H K w := by
                      intro w hw _ _
                      have hsubB : H.neighborFinset w ∩ B ⊆ (H.neighborFinset w ∩ K) ∪ N_P := by
                        intro y hy
                        have hy' := hK_nbr_sub w hw hy
                        rw [Finset.mem_inter, mem_neighborFinset] at hy
                        rcases Finset.mem_union.mp hy' with hyK | hyP
                        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(mem_neighborFinset ..).mpr hy.1, hyK⟩)
                        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyP, w, hw, hy.1⟩)
                      have huc := le_trans (Finset.card_le_card hsubB) (Finset.card_union_le _ _)
                      have hwdeg := hK_deg w hw
                      unfold degIn at hwdeg ⊢
                      omega
                    have hK_lt_B : K.card < n := by
                      have huP : u ∈ P_set := List.mem_toFinset.mpr (hL.2.2.1 ▸ List.getElem_mem hL.2.1)
                      have hsu : K ⊆ B.erase u := Finset.subset_erase.mpr ⟨hKB, fun h => Finset.disjoint_left.mp hKP h huP⟩
                      have hc := Finset.card_le_card hsu
                      rw [Finset.card_erase_of_mem hu] at hc; omega
                    exact ih K.card hK_lt_B K rfl hK3 hK2conn k1 k2 hk1 hk2 hk12 (d - r) (by omega) hdegK_uv
                obtain ⟨LK, hLK, hLKlen⟩ := hLK_ge
                obtain ⟨Q, hQ, hQ3, hQlen, hQint⟩ := k_wrap_path hKB
                  (hPB (Finset.filter_subset _ _ (hidx_NP t (by omega))))
                  (hPB (Finset.filter_subset _ _ (hidx_NP (t + 1) ht)))
                  hne (Finset.disjoint_right.mp hKP (Finset.filter_subset _ _ (hidx_NP t (by omega))))
                  (Finset.disjoint_right.mp hKP (Finset.filter_subset _ _ (hidx_NP (t + 1) ht)))
                  hpk1 hpk2.symm hLK
                have hgap := hgap_ge t (t + 1) (by omega) ht (by omega) Q hQ hQ3 hQint
                omega
              -- Sum over range (r - 1)
              have htel := telescope_sub_sum r (by omega) idx (fun t ht => (hidx_mono t ht).le)
              have hgood_sub : good ⊆ Finset.range (r - 1) := Finset.filter_subset _ _
              have hsplit_sum : ∑ t ∈ Finset.range (r - 1), (idx (t + 1) - idx t) =
                  ∑ t ∈ good, (idx (t + 1) - idx t) +
                    ∑ t ∈ (Finset.range (r - 1) \ good), (idx (t + 1) - idx t) := by
                rw [← Finset.sum_union Finset.sdiff_disjoint.symm, Finset.union_sdiff_of_subset hgood_sub]
              have hsum_good : good.card * (2 + (d - r)) ≤ ∑ t ∈ good, (idx (t + 1) - idx t) := by
                have h1 : ∑ _t ∈ good, (2 + (d - r)) ≤ ∑ t ∈ good, (idx (t + 1) - idx t) :=
                  Finset.sum_le_sum hgood_gap
                rw [Finset.sum_const, smul_eq_mul] at h1; exact h1
              have hsum_bad : (r - 1 - good.card) * 2 ≤
                  ∑ t ∈ (Finset.range (r - 1) \ good), (idx (t + 1) - idx t) := by
                have h1 : ∑ _t ∈ (Finset.range (r - 1) \ good), 2 ≤
                    ∑ t ∈ (Finset.range (r - 1) \ good), (idx (t + 1) - idx t) :=
                  Finset.sum_le_sum fun t ht => hconsec_2 t (by
                    have := Finset.mem_range.mp (Finset.sdiff_subset ht); omega)
                rw [Finset.sum_const, smul_eq_mul, Finset.card_sdiff,
                  Finset.inter_eq_left.mpr hgood_sub, Finset.card_range] at h1
                exact h1
              have hlast_lt := hidx_lt_L (r - 1) (by omega)
              have hle_r : good.card ≤ r - 1 := by
                simpa [Finset.card_range] using Finset.card_le_card hgood_sub
              have hmul1 : good.card * 2 + (r - 1 - good.card) * 2 = (r - 1) * 2 := by omega
              have hmul2 : 2 * (d - r) ≤ good.card * (d - r) := Nat.mul_le_mul_right _ hg2
              have hmul3 : good.card * (2 + (d - r)) = good.card * 2 + good.card * (d - r) := by ring
              omega
        · -- Case 2: K has a cut-vertex!
          push Not at hK2conn
          obtain ⟨a1, ha1K, C1, hC1ss, hC1ne, hC1cl, hB1_2conn,
            a2, ha2K, C2, hC2sub, hC2ne, hC2cl, hB2_2conn, hC12_disj, ha2_NC1, ha1_NC2⟩ :=
            two_end_blocks hK2 hKconn hK2conn
          have ha1C1 : a1 ∉ C1 := fun h => (Finset.mem_erase.mp (hC1ss.1 h)).1 rfl
          have ha2C2 : a2 ∉ C2 := fun h => (Finset.mem_erase.mp (hC2sub h)).1 rfl
          have hC1K : C1 ⊆ K := fun x hx => Finset.erase_subset _ _ (hC1ss.1 hx)
          have hC2K : C2 ⊆ K := fun x hx => Finset.erase_subset _ _ (hC2sub hx)
          -- Show N1 := N_P(C1) and N2 := N_P(C2) are both nonempty
          let N1 := N_P.filter (fun p => ∃ z ∈ C1, H.Adj z p)
          let N2 := N_P.filter (fun p => ∃ z ∈ C2, H.Adj z p)
          have hN_nonempty : ∀ (a : V) (ha : a ∈ K) (C : Finset V) (hCsub : C ⊆ K.erase a) (hCne : C.Nonempty)
              (hCcl : ∀ x ∈ C, ∀ y ∈ K.erase a, H.Adj x y → y ∈ C),
              (N_P.filter (fun p => ∃ z ∈ C, H.Adj z p)).Nonempty := by
            intro a ha C hCsub hCne hCcl
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            obtain ⟨z0, hz0C⟩ := hCne
            have hz0_ne_a : z0 ≠ a := (Finset.mem_erase.mp (hCsub hz0C)).1
            have hz0K : z0 ∈ K := Finset.erase_subset _ _ (hCsub hz0C)
            have hz0B : z0 ∈ B.erase a := Finset.mem_erase.mpr ⟨hz0_ne_a, hKB hz0K⟩
            have huP : u ∈ P_set := List.mem_toFinset.mpr (hL.2.2.1 ▸ List.getElem_mem hL.2.1)
            have hu_ne_a : u ≠ a := fun h => Finset.disjoint_left.mp hKP (h ▸ ha) huP
            have huB : u ∈ B.erase a := Finset.mem_erase.mpr ⟨hu_ne_a, hu⟩
            obtain ⟨Lw, hLw, hLwlen, hLw0, hLwlast⟩ := h2conn a (hKB ha) z0 hz0B u huB
            have hLw_C : ∀ i : ℕ, (hi : i < Lw.length) → Lw[i] ∈ C := by
              intro i; induction i with
              | zero => intro hi; rw [hLw0]; exact hz0C
              | succ j ihj =>
                intro hi
                have hj := ihj (by omega)
                have hadj := hLw.2.2.2 j (by omega)
                have hmem := hLw.2.2.1 _ (List.getElem_mem hi)
                have hne_a := (Finset.mem_erase.mp hmem).1
                have hyB := (Finset.mem_erase.mp hmem).2
                by_cases hyP : Lw[j + 1]'hi ∈ P_set
                · exfalso
                  have hyNP : Lw[j + 1]'hi ∈ N_P := Finset.mem_filter.mpr
                    ⟨hyP, Lw[j]'(by omega), Finset.erase_subset _ _ (hCsub hj), hadj⟩
                  have hy_in : Lw[j + 1]'hi ∈ N_P.filter (fun p => ∃ z ∈ C, H.Adj z p) :=
                    Finset.mem_filter.mpr ⟨hyNP, Lw[j]'(by omega), hj, hadj⟩
                  rw [hemp] at hy_in; exact Finset.notMem_empty _ hy_in
                · have hyK : Lw[j + 1]'hi ∈ K := hKcl _ (Finset.erase_subset _ _ (hCsub hj)) _
                    (Finset.mem_sdiff.mpr ⟨hyB, hyP⟩) hadj
                  exact hCcl _ hj _ (Finset.mem_erase.mpr ⟨hne_a, hyK⟩) hadj
            have huC : u ∈ C := by
              have := hLw_C (Lw.length - 1) (Nat.sub_lt hLwlen zero_lt_one)
              rw [hLwlast] at this; exact this
            exact Finset.disjoint_left.mp hKP (Finset.erase_subset _ _ (hCsub huC)) huP
          have hN1_ne := hN_nonempty a1 ha1K C1 hC1ss.1 hC1ne hC1cl
          have hN2_ne := hN_nonempty a2 ha2K C2 hC2sub hC2ne hC2cl
          have hN1_le_r : N1.card ≤ r := Finset.card_le_card (Finset.filter_subset _ _)
          have hN2_le_r : N2.card ≤ r := Finset.card_le_card (Finset.filter_subset _ _)
          -- Helper for path inside an end-block insert a C from z ∈ C to a
          have hend_path : ∀ (a : V) (ha : a ∈ K) (C : Finset V) (hCsub : C ⊆ K.erase a)
              (hCne : C.Nonempty) (hCcl : ∀ x ∈ C, ∀ y ∈ K.erase a, H.Adj x y → y ∈ C)
              (hB2 : ∀ x ∈ insert a C, ConnIn H ((insert a C).erase x))
              (p : V) (hp_mem : p ∈ N_P.filter (fun p => ∃ z ∈ C, H.Adj z p)),
              ∃ z ∈ C, H.Adj z p ∧ ∃ Li : List V, IsPathBetween H (insert a C) z a Li ∧
                (d - (N_P.filter (fun p => ∃ w ∈ C, H.Adj w p)).card) + 1 ≤ Li.length := by
            intro a ha C hCsub hCne hCcl hB2 p hp_mem
            have hNi := N_P.filter (fun p => ∃ w ∈ C, H.Adj w p)
            obtain ⟨hpNP, z, hzC, hzp⟩ := Finset.mem_filter.mp hp_mem
            have hza : z ≠ a := (Finset.mem_erase.mp (hCsub hzC)).1
            have hzK : z ∈ K := Finset.erase_subset _ _ (hCsub hzC)
            have hNi_le_r : (N_P.filter (fun p => ∃ w ∈ C, H.Adj w p)).card ≤ r :=
              Finset.card_le_card (Finset.filter_subset _ _)
            by_cases hC1_eq : C.card = 1
            · have hC_eq : C = {z} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hzC)
                (by rw [Finset.card_singleton]; omega)).symm
              -- z only connects to a in K, and to N_i in P_set
              have hsubB : H.neighborFinset z ∩ B ⊆ {a} ∪ N_P.filter (fun p => ∃ w ∈ C, H.Adj w p) := by
                intro y hy
                have hy' := hK_nbr_sub z hzK hy
                rw [Finset.mem_inter, mem_neighborFinset] at hy
                rcases Finset.mem_union.mp hy' with hyK | hyP
                · by_cases hya : y = a
                  · exact Finset.mem_union_left _ (hya ▸ Finset.mem_singleton_self a)
                  · exfalso
                    have hyC := hCcl z hzC y (Finset.mem_erase.mpr ⟨hya, hyK⟩) hy.1
                    rw [hC_eq, Finset.mem_singleton] at hyC
                    exact H.ne_of_adj hy.1 hyC.symm
                · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
                    ⟨Finset.mem_filter.mpr ⟨hyP, z, hzK, hy.1⟩, z, hzC, hy.1⟩)
              have hc := le_trans (Finset.card_le_card hsubB) (Finset.card_union_le _ _)
              rw [Finset.card_singleton] at hc
              have hdz := hK_deg z hzK
              unfold degIn at hdz
              have hdr : d - (N_P.filter (fun p => ∃ w ∈ C, H.Adj w p)).card ≤ 1 := by omega
              have hza_adj : H.Adj z a := by
                obtain ⟨Lz, hLz, hLzlen, hLz0, hLzlast⟩ := hKconn z hzK a ha
                have hLz2 : 2 ≤ Lz.length := by
                  by_contra hlt
                  have h1 : Lz.length = 1 := by omega
                  have heq : Lz[0]'(hLzlen) = Lz[Lz.length - 1]'(Nat.sub_lt hLzlen zero_lt_one) := by congr 1; omega
                  rw [hLz0, hLzlast] at heq; exact hza heq
                have hLz1 : Lz[1]'(by omega) = a := by
                  by_contra hne
                  have h1K := hLz.2.2.1 _ (List.getElem_mem (by omega : 1 < Lz.length))
                  have h1C := hCcl z hzC _ (Finset.mem_erase.mpr ⟨hne, h1K⟩)
                    (by convert hLz.2.2.2 0 (by omega) using 2; exact hLz0.symm)
                  rw [hC_eq, Finset.mem_singleton] at h1C
                  have hinj := (List.Nodup.getElem_inj_iff hLz.2.1).mp (h1C.trans hLz0.symm)
                  omega
                have hadj0 := hLz.2.2.2 0 (by omega)
                rw [hLz0, hLz1] at hadj0; exact hadj0
              refine ⟨z, hzC, hzp, [z, a], ⟨⟨by simp, ?_, ?_, ?_⟩, by simp, rfl, rfl⟩, by simp; omega⟩
              · exact List.nodup_cons.mpr ⟨by simp [hza], List.nodup_singleton a⟩
              · intro x hx; rcases List.mem_pair.mp hx with rfl | rfl
                · exact Finset.mem_insert_of_mem hzC
                · exact Finset.mem_insert_self _ _
              · intro i hi; simp only [List.length_cons, List.length_nil] at hi
                have hi0 : i = 0 := by omega
                subst hi0; exact hza_adj
            · have haC : a ∉ C := fun h => (Finset.mem_erase.mp (hCsub h)).1 rfl
              have hC_ge2 : 2 ≤ C.card := by
                have h1 := Finset.card_pos.mpr hCne
                omega
              have hBcard_i : 3 ≤ (insert a C).card := by
                rw [Finset.card_insert_of_notMem haC]; omega
              have hBL_lt : (insert a C).card < n := by
                rw [Finset.card_insert_of_notMem haC]
                have hC_sub_K : C ⊆ K.erase a := hCsub
                have hc := Finset.card_le_card hC_sub_K
                rw [Finset.card_erase_of_mem ha] at hc
                have huP : u ∈ P_set := List.mem_toFinset.mpr (hL.2.2.1 ▸ List.getElem_mem hL.2.1)
                have hKB_u : K ⊆ B.erase u := Finset.subset_erase.mpr ⟨hKB, fun h => Finset.disjoint_left.mp hKP h huP⟩
                have hc2 := Finset.card_le_card hKB_u
                rw [Finset.card_erase_of_mem hu] at hc2
                omega
              have hdeg_i : ∀ w ∈ insert a C, w ≠ z → w ≠ a →
                  d - (N_P.filter (fun p => ∃ w ∈ C, H.Adj w p)).card ≤ degIn H (insert a C) w := by
                intro w hw hwz hwa
                have hwC : w ∈ C := (Finset.mem_insert.mp hw).resolve_left hwa
                have hwK : w ∈ K := Finset.erase_subset _ _ (hCsub hwC)
                have hsubB : H.neighborFinset w ∩ B ⊆
                    (H.neighborFinset w ∩ insert a C) ∪ N_P.filter (fun p => ∃ w ∈ C, H.Adj w p) := by
                  intro y hy
                  have hy' := hK_nbr_sub w hwK hy
                  rw [Finset.mem_inter, mem_neighborFinset] at hy
                  rcases Finset.mem_union.mp hy' with hyK | hyP
                  · by_cases hya : y = a
                    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
                        ⟨(mem_neighborFinset ..).mpr hy.1, hya ▸ Finset.mem_insert_self _ _⟩)
                    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
                        ⟨(mem_neighborFinset ..).mpr hy.1, Finset.mem_insert_of_mem
                          (hCcl w hwC y (Finset.mem_erase.mpr ⟨hya, hyK⟩) hy.1)⟩)
                  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
                      ⟨Finset.mem_filter.mpr ⟨hyP, w, hwK, hy.1⟩, w, hwC, hy.1⟩)
                have huc := le_trans (Finset.card_le_card hsubB) (Finset.card_union_le _ _)
                have hwdeg := hK_deg w hwK
                unfold degIn at hwdeg ⊢
                omega
              obtain ⟨Li, hLi, hLilen⟩ := ih (insert a C).card hBL_lt (insert a C) rfl hBcard_i hB2
                z a (Finset.mem_insert_of_mem hzC) (Finset.mem_insert_self _ _) hza
                (d - (N_P.filter (fun p => ∃ w ∈ C, H.Adj w p)).card) (by omega) hdeg_i
              exact ⟨z, hzC, hzp, Li, hLi, hLilen⟩
          -- Connectedness of K_mid := (K \ C1) \ C2
          have hK'_conn : ConnIn H (K \ C1) := connIn_sdiff_closed hKconn ha1K hC1ss.1 hC1cl
          have ha2_K' : a2 ∈ K \ C1 := Finset.mem_sdiff.mpr ⟨ha2K, ha2_NC1⟩
          have hC2_sub_K' : C2 ⊆ (K \ C1).erase a2 := by
            intro x hx
            have hx' := Finset.mem_erase.mp (hC2sub hx)
            exact Finset.mem_erase.mpr ⟨hx'.1, Finset.mem_sdiff.mpr ⟨hx'.2, Finset.disjoint_right.mp hC12_disj hx⟩⟩
          have hC2_cl_K' : ∀ x ∈ C2, ∀ y ∈ (K \ C1).erase a2, H.Adj x y → y ∈ C2 := by
            intro x hx y hy hxy
            have hy' := Finset.mem_erase.mp hy
            exact hC2cl x hx y (Finset.mem_erase.mpr ⟨hy'.1, (Finset.mem_sdiff.mp hy'.2).1⟩) hxy
          have hKmid_conn : ConnIn H ((K \ C1) \ C2) :=
            connIn_sdiff_closed hK'_conn ha2_K' hC2_sub_K' hC2_cl_K'
          let Kmid := (K \ C1) \ C2
          have ha1_mid : a1 ∈ Kmid := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨ha1K, ha1C1⟩, ha1_NC2⟩
          have ha2_mid : a2 ∈ Kmid := Finset.mem_sdiff.mpr ⟨ha2_K', ha2C2⟩
          have hKmid_sub : Kmid ⊆ K := fun x hx => Finset.sdiff_subset (Finset.sdiff_subset hx)
          by_cases hdiff_p : ∃ p1 ∈ N1, ∃ p2 ∈ N2, p1 ≠ p2
          · obtain ⟨p1, hp1, p2, hp2, hp12⟩ := hdiff_p
            obtain ⟨z1, hz1C1, hz1p1, L1, hL1, hL1len⟩ :=
              hend_path a1 ha1K C1 hC1ss.1 hC1ne hC1cl hB1_2conn p1 hp1
            obtain ⟨z2, hz2C2, hz2p2, L2, hL2, hL2len⟩ :=
              hend_path a2 ha2K C2 hC2sub hC2ne hC2cl hB2_2conn p2 hp2
            have hL2r := isPathBetween_reverse hL2
            have hL1_2 : 2 ≤ L1.length := by
              have : 1 ≤ d - N1.card := by omega
              change d - N1.card + 1 ≤ L1.length at hL1len; omega
            have hL2r_2 : 2 ≤ L2.reverse.length := by
              rw [List.length_reverse]
              have : 1 ≤ d - N2.card := by omega
              change d - N2.card + 1 ≤ L2.length at hL2len; omega
            have hL2_2 : 2 ≤ L2.length := by rw [← List.length_reverse]; exact hL2r_2
            obtain ⟨Lmid, hLmid⟩ := hKmid_conn a1 ha1_mid a2 ha2_mid
            let P1 := L1.take (L1.length - 1)
            let P2 := L2.reverse.drop 1
            have hP1 : IsPathBetween H K z1 (L1[L1.length - 2]'(by omega)) P1 := by
              refine ⟨isPathList_mono (fun x hx => ?_) (isPathList_take hL1.1 (by omega) (by omega)),
                by simp [P1]; omega, ?_, ?_⟩
              · rcases Finset.mem_insert.mp hx with rfl | hxC1; exact ha1K; exact hC1K hxC1
              · rw [List.getElem_take]; exact hL1.2.2.1
              · rw [List.getElem_take]; congr 1; simp [P1]; omega
            have hP2 : IsPathBetween H K (L2.reverse[1]'(by omega)) z2 P2 := by
              refine ⟨isPathList_mono (fun x hx => ?_) (isPathList_drop hL2r.1 (by omega)),
                by simp [P2]; omega, ?_, ?_⟩
              · rcases Finset.mem_insert.mp hx with rfl | hxC2; exact ha2K; exact hC2K hxC2
              · rw [List.getElem_drop]
              · rw [List.getElem_drop]; convert hL2r.2.2.2 using 2; simp [P2]; omega
            have hP1_C1 : ∀ x ∈ P1, x ∈ C1 := by
              intro x hx
              have hxB := hL1.1.2.2.1 x (List.mem_of_mem_take hx)
              rcases Finset.mem_insert.mp hxB with rfl | hxC1
              · exfalso
                obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hx
                rw [List.getElem_take] at hkx
                have hlen1 := hL1.2.2.2
                have hinj := (List.Nodup.getElem_inj_iff hL1.1.2.1).mp (hkx.trans hlen1.symm)
                simp [P1] at hk; omega
              · exact hxC1
            have hP2_C2 : ∀ x ∈ P2, x ∈ C2 := by
              intro x hx
              have hxB := hL2r.1.2.2.1 x (List.mem_of_mem_drop hx)
              rcases Finset.mem_insert.mp hxB with rfl | hxC2
              · exfalso
                obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hx
                rw [List.getElem_drop] at hkx
                have hinj := (List.Nodup.getElem_inj_iff hL2r.1.2.1).mp (hkx.trans hL2r.2.2.1.symm)
                omega
              · exact hxC2
            have hdisj_1m : List.Disjoint P1 Lmid := fun x hx1 hx2 =>
              (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hLmid.1.2.2.1 x hx2)).1).2 (hP1_C1 x hx1)
            have hadj_1m : H.Adj (L1[L1.length - 2]'(by omega)) a1 := by
              have ha := hL1.1.2.2.2 (L1.length - 2) (by omega)
              convert ha using 2; rw [← hL1.2.2.2]; congr 1; omega
            have h1m := isPathBetween_append hP1 (isPathBetween_mono hKmid_sub hLmid) hdisj_1m hadj_1m
            have hdisj_1m2 : List.Disjoint (P1 ++ Lmid) P2 := by
              intro x hx1m hx2
              have hxC2 := hP2_C2 x hx2
              rcases List.mem_append.mp hx1m with hx1 | hxm
              · exact Finset.disjoint_left.mp hC12_disj (hP1_C1 x hx1) hxC2
              · exact (Finset.mem_sdiff.mp (hLmid.1.2.2.1 x hxm)).2 hxC2
            have hadj_m2 : H.Adj a2 (L2.reverse[1]'(by omega)) := by
              have ha := hL2r.1.2.2.2 0 (by omega)
              rw [← hL2r.2.2.1]; exact ha
            have hLK := isPathBetween_append h1m hP2 hdisj_1m2 hadj_m2
            obtain ⟨Q, hQ, hQ3, hQlen, hQint⟩ := k_wrap_path hKB
              (hPB (Finset.filter_subset _ _ (Finset.filter_subset _ _ hp1)))
              (hPB (Finset.filter_subset _ _ (Finset.filter_subset _ _ hp2)))
              hp12
              (Finset.disjoint_right.mp hKP (Finset.filter_subset _ _ (Finset.filter_subset _ _ hp1)))
              (Finset.disjoint_right.mp hKP (Finset.filter_subset _ _ (Finset.filter_subset _ _ hp2)))
              hz1p1.symm hz2p2 hLK
            have hp1_NP := Finset.filter_subset _ _ hp1
            have hp2_NP := Finset.filter_subset _ _ hp2
            obtain ⟨i1, hi1L, hLi1⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (Finset.filter_subset _ _ hp1_NP))
            obtain ⟨i2, hi2L, hLi2⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (Finset.filter_subset _ _ hp2_NP))
            obtain ⟨t1, ht1, hidx1⟩ := hidx_surj i1 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi1L, hi1L, hLi1 ▸ hp1_NP⟩)
            obtain ⟨t2, ht2, hidx2⟩ := hidx_surj i2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi2L, hi2L, hLi2 ▸ hp2_NP⟩)
            have ht12_ne : t1 ≠ t2 := fun h => hp12 (by rw [← hLi1, ← hLi2]; congr 1; rw [← hidx1, ← hidx2, h])
            have hQlen_ge : d + 2 ≤ Q.length := by
              rw [hQlen, List.length_append, List.length_append]
              simp only [P1, P2, List.length_take, List.length_drop, List.length_reverse]
              have hlen1 : (L1.length - 1) ⊓ L1.length = L1.length - 1 := Nat.min_eq_left (by omega)
              have hmid := hLmid.2.1
              have hL1' : d - N1.card + 1 ≤ L1.length := hL1len
              have hL2' : d - N2.card + 1 ≤ L2.length := hL2len
              have hL2r' : L2.reverse.length = L2.length := List.length_reverse
              have hL_ge2 : 2 ≤ L.length := by
                by_contra hlt
                have h1 : L.length = 1 := by have := hL.2.1; omega
                have heq : L[0]'(hL.2.1) = L[L.length - 1]'(Nat.sub_lt hL.2.1 zero_lt_one) := by congr 1; omega
                rw [hL.2.2.1, hL.2.2.2] at heq; exact huv heq
              omega
            have heq1 : L[idx t1]'(hidx_lt_L t1 ht1) = p1 := by rw [← hLi1]; congr 1
            have heq2 : L[idx t2]'(hidx_lt_L t2 ht2) = p2 := by rw [← hLi2]; congr 1
            rcases lt_or_gt_of_ne ht12_ne with hlt | hlt
            · have hQ' : IsPathBetween H B (L[idx t1]'(hidx_lt_L t1 ht1)) (L[idx t2]'(hidx_lt_L t2 ht2)) Q := by
                rw [heq1, heq2]; exact hQ
              have hgap := hgap_ge t1 t2 ht1 ht2 hlt Q hQ' hQ3 hQint
              have := hidx_lt_L t2 ht2; omega
            · have hQ' : IsPathBetween H B (L[idx t2]'(hidx_lt_L t2 ht2)) (L[idx t1]'(hidx_lt_L t1 ht1)) Q.reverse := by
                rw [heq2, heq1]; exact isPathBetween_reverse hQ
              have hgap := hgap_ge t2 t1 ht2 ht1 hlt Q.reverse hQ' (by rw [List.length_reverse]; exact hQ3)
                (fun s hs0 hs1 => by
                  have hrevlen : Q.reverse.length = Q.length := List.length_reverse
                  rw [List.getElem_reverse]
                  exact hQint _ (by omega) (by omega))
              rw [List.length_reverse] at hgap
              have := hidx_lt_L t1 ht1; omega
          · push Not at hdiff_p
            obtain ⟨p0, hp01⟩ := hN1_ne
            have hN1_eq : N1 = {p0} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hp01, fun x hx => by
              obtain ⟨q0, hq02⟩ := hN2_ne
              have hx_eq := not_ne_iff.mp fun hne => hne (hdiff_p x hx q0 hq02)
              have hp0_eq := not_ne_iff.mp fun hne => hne (hdiff_p p0 hp01 q0 hq02)
              rw [hx_eq, hp0_eq]⟩
            have hN2_eq : N2 = {p0} := Finset.eq_singleton_iff_unique_mem.mpr ⟨by
              obtain ⟨q0, hq02⟩ := hN2_ne
              have heq := hdiff_p p0 hp01 q0 hq02
              exact heq ▸ hq02, fun x hx => (hdiff_p p0 hp01 x hx).symm⟩
            have hex_q : ∃ q ∈ N_P, q ≠ p0 := by
              obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < N_P.card)
              by_cases h : a = p0; exact ⟨b, hb, h ▸ hab.symm⟩; exact ⟨a, ha, h⟩
            obtain ⟨q, hqNP, hqp0⟩ := hex_q
            obtain ⟨hqP, y, hyK, hyq⟩ := Finset.mem_filter.mp hqNP
            have hyNC1 : y ∉ C1 := fun hyC1 => hqp0 (Finset.mem_singleton.mp (hN1_eq ▸
              Finset.mem_filter.mpr ⟨hqNP, y, hyC1, hyq⟩))
            have hyNC2 : y ∉ C2 := fun hyC2 => hqp0 (Finset.mem_singleton.mp (hN2_eq ▸
              Finset.mem_filter.mpr ⟨hqNP, y, hyC2, hyq⟩))
            have hy_mid : y ∈ Kmid := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hyK, hyNC1⟩, hyNC2⟩
            let T_a : Finset V := {a1, a2}
            have hTa_sub : T_a ⊆ Kmid := fun x hx => by
              rcases Finset.mem_insert.mp hx with rfl | hx2
              · exact ha1_mid
              · rw [Finset.mem_singleton.mp hx2]; exact ha2_mid
            obtain ⟨ai, haiT, Ly, hLy, hLynot⟩ := first_hit_path hTa_sub hy_mid ⟨a1, Finset.mem_insert_self _ _⟩ hKmid_conn
            have hQ_ex : ∃ Q : List V, IsPathBetween H B q p0 Q ∧ 3 ≤ Q.length ∧ d + 2 ≤ Q.length ∧
                ∀ (s : ℕ), 0 < s → (hs1 : s + 1 < Q.length) → Q[s]'(by omega) ∈ K := by
              have hbranch : ∀ (a : V) (ha : a ∈ K) (C : Finset V) (hCsub : C ⊆ K.erase a)
                  (hCne : C.Nonempty) (hCcl : ∀ x ∈ C, ∀ y ∈ K.erase a, H.Adj x y → y ∈ C)
                  (hB2 : ∀ x ∈ insert a C, ConnIn H ((insert a C).erase x))
                  (hN_eq : N_P.filter (fun p => ∃ z ∈ C, H.Adj z p) = {p0})
                  (hai_eq : ai = a) (hCdisj_mid : ∀ x ∈ Kmid, x ∈ C → False),
                  ∃ Q : List V, IsPathBetween H B q p0 Q ∧ 3 ≤ Q.length ∧ d + 2 ≤ Q.length ∧
                    ∀ (s : ℕ), 0 < s → (hs1 : s + 1 < Q.length) → Q[s]'(by omega) ∈ K := by
                intro a ha C hCsub hCne hCcl hB2 hN_eq hai_eq hCdisj_mid
                rw [hai_eq] at hLy
                have hp0_mem : p0 ∈ N_P.filter (fun p => ∃ z ∈ C, H.Adj z p) := by
                  rw [hN_eq]; exact Finset.mem_singleton_self p0
                obtain ⟨z, hzC, hzp0, Li, hLi, hLilen⟩ := hend_path a ha C hCsub hCne hCcl hB2 p0 hp0_mem
                have hNcard1 : (N_P.filter (fun p => ∃ w ∈ C, H.Adj w p)).card = 1 := by
                  rw [hN_eq, Finset.card_singleton]
                rw [hNcard1] at hLilen
                have hLir := isPathBetween_reverse hLi
                have hLir_ge2 : 2 ≤ Li.reverse.length := by rw [List.length_reverse]; omega
                have hLi_ge2 : 2 ≤ Li.length := by rw [← List.length_reverse]; exact hLir_ge2
                let P2 := Li.reverse.drop 1
                have hP2 : IsPathBetween H K (Li.reverse[1]'(by omega)) z P2 := by
                  refine ⟨isPathList_mono (fun x hx => ?_) (isPathList_drop hLir.1 (by omega)),
                    by simp [P2]; omega, ?_, ?_⟩
                  · rcases Finset.mem_insert.mp hx with rfl | hxC; exact ha; exact Finset.erase_subset _ _ (hCsub hxC)
                  · rw [List.getElem_drop]
                  · rw [List.getElem_drop]; convert hLir.2.2.2 using 2; simp [P2]; omega
                have hP2_C : ∀ x ∈ P2, x ∈ C := by
                  intro x hx
                  have hxB := hLir.1.2.2.1 x (List.mem_of_mem_drop hx)
                  rcases Finset.mem_insert.mp hxB with rfl | hxC
                  · exfalso
                    obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hx
                    rw [List.getElem_drop] at hkx
                    have hinj := (List.Nodup.getElem_inj_iff hLir.1.2.1).mp (hkx.trans hLir.2.2.1.symm)
                    omega
                  · exact hxC
                have hdisj : List.Disjoint Ly P2 := fun x hx1 hx2 =>
                  hCdisj_mid x (hLy.1.2.2.1 x hx1) (hP2_C x hx2)
                have hadj : H.Adj a (Li.reverse[1]'(by omega)) := by
                  have ha' := hLir.1.2.2.2 0 (by omega)
                  rw [← hLir.2.2.1]; exact ha'
                have hLK := isPathBetween_append (isPathBetween_mono hKmid_sub hLy) hP2 hdisj hadj
                obtain ⟨Q, hQ, hQ3, hQlen, hQint⟩ := k_wrap_path hKB
                  (hPB hqP) (hPB (Finset.filter_subset _ _ (Finset.filter_subset _ _ hp0_mem))) hqp0
                  (Finset.disjoint_right.mp hKP hqP)
                  (Finset.disjoint_right.mp hKP (Finset.filter_subset _ _ (Finset.filter_subset _ _ hp0_mem)))
                  hyq.symm hzp0 hLK
                refine ⟨Q, hQ, hQ3, ?_, hQint⟩
                rw [hQlen, List.length_append]
                simp only [P2, List.length_drop, List.length_reverse]
                have := hLy.2.1; omega
              rcases Finset.mem_insert.mp haiT with hai1 | hai2
              · exact hbranch a1 ha1K C1 hC1ss.1 hC1ne hC1cl hB1_2conn hN1_eq hai1
                  (fun x hx hxC1 => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2 hxC1)
              · exact hbranch a2 ha2K C2 hC2sub hC2ne hC2cl hB2_2conn hN2_eq
                  (Finset.mem_singleton.mp hai2) (fun x hx hxC2 => (Finset.mem_sdiff.mp hx).2 hxC2)
            obtain ⟨Q, hQ, hQ3, hQlen_ge, hQint⟩ := hQ_ex
            have hp0_NP := Finset.filter_subset _ _ hp01
            obtain ⟨i1, hi1L, hLi1⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hqP)
            obtain ⟨i2, hi2L, hLi2⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (Finset.filter_subset _ _ hp0_NP))
            obtain ⟨t1, ht1, hidx1⟩ := hidx_surj i1 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi1L, hi1L, hLi1 ▸ hqNP⟩)
            obtain ⟨t2, ht2, hidx2⟩ := hidx_surj i2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi2L, hi2L, hLi2 ▸ hp0_NP⟩)
            have ht12_ne : t1 ≠ t2 := fun h => hqp0 (by rw [← hLi1, ← hLi2]; congr 1; rw [← hidx1, ← hidx2, h])
            have heq1 : L[idx t1]'(hidx_lt_L t1 ht1) = q := by rw [← hLi1]; congr 1
            have heq2 : L[idx t2]'(hidx_lt_L t2 ht2) = p0 := by rw [← hLi2]; congr 1
            rcases lt_or_gt_of_ne ht12_ne with hlt | hlt
            · have hQ' : IsPathBetween H B (L[idx t1]'(hidx_lt_L t1 ht1)) (L[idx t2]'(hidx_lt_L t2 ht2)) Q := by
                rw [heq1, heq2]; exact hQ
              have hgap := hgap_ge t1 t2 ht1 ht2 hlt Q hQ' hQ3 hQint
              have := hidx_lt_L t2 ht2; omega
            · have hQ' : IsPathBetween H B (L[idx t2]'(hidx_lt_L t2 ht2)) (L[idx t1]'(hidx_lt_L t1 ht1)) Q.reverse := by
                rw [heq2, heq1]; exact isPathBetween_reverse hQ
              have hgap := hgap_ge t2 t1 ht2 ht1 hlt Q.reverse hQ' (by rw [List.length_reverse]; exact hQ3)
                (fun s hs0 hs1 => by
                  have hrevlen : Q.reverse.length = Q.length := List.length_reverse
                  rw [List.getElem_reverse]
                  exact hQint _ (by omega) (by omega))
              rw [List.length_reverse] at hgap
              have := hidx_lt_L t1 ht1; omega

-- ============================================================
-- Dirac cycle theorem and Erdos-Gallai cycle theorem
-- ============================================================

private lemma circle_gap_sum (r m : ℕ) (hr : 2 ≤ r) (idx : ℕ → ℕ)
    (hmono : ∀ t, t + 1 < r → idx t ≤ idx (t + 1)) (hbound : idx (r - 1) < m) (h0 : idx 0 ≤ idx (r - 1)) :
    ∑ t ∈ Finset.range r, (if t + 1 < r then idx (t + 1) - idx t else m + idx 0 - idx (r - 1)) = m := by
  have htel := telescope_sub_sum r (by omega) idx hmono
  have hr_eq : r = (r - 1) + 1 := by omega
  rw [hr_eq, Finset.sum_range_succ, Nat.add_sub_cancel]
  have h1 : ∑ t ∈ Finset.range (r - 1),
      (if t + 1 < r - 1 + 1 then idx (t + 1) - idx t else m + idx 0 - idx (r - 1)) =
      ∑ t ∈ Finset.range (r - 1), (idx (t + 1) - idx t) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mem_range] at ht
    rw [if_pos (by omega)]
  rw [h1, show r - 1 + 1 = r by omega, htel, if_neg (by omega)]
  omega

private lemma dirac_cycle_step {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    {S : Finset V} (_hScard : 3 ≤ S.card) (h2conn : ∀ a ∈ S, ConnIn H (S.erase a))
    {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ w ∈ S, d ≤ degIn H S w)
    (hbig : 2 * d < S.card)
    (m : ℕ) (c : Fin m → V) (hc : IsCycleMap H m c) (hcS : ∀ i, c i ∈ S)
    (hmax : ∀ m' (c' : Fin m' → V), IsCycleMap H m' c' → (∀ i, c' i ∈ S) → m' ≤ m)
    (hm_lt : m < 2 * d) : False := by
  classical
  have hm3 : 3 ≤ m := hc.1
  let P_set := Finset.univ.image c
  have hPB : P_set ⊆ S := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hcS i
  have hPcard : P_set.card = m := by
    rw [Finset.card_image_of_injective Finset.univ hc.2.1, Finset.card_univ, Fintype.card_fin]
  have hdiff_ne : (S \ P_set).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have := Finset.card_le_card hemp
    omega
  obtain ⟨x0, hx0⟩ := hdiff_ne
  obtain ⟨K, hKsub, hx0K, hKconn, hKcl⟩ := closed_component_of (H := H) hx0
  have hKS : K ⊆ S := fun y hy => (Finset.mem_sdiff.mp (hKsub hy)).1
  have hKP : Disjoint K P_set := by
    rw [Finset.disjoint_left]; intro y hy; exact (Finset.mem_sdiff.mp (hKsub hy)).2
  have hK_deg : ∀ w ∈ K, d ≤ degIn H S w := fun w hw => hdeg w (hKS hw)
  have hK_nbr_sub : ∀ w ∈ K, H.neighborFinset w ∩ S ⊆ K ∪ P_set := by
    intro w hw y hy
    rw [Finset.mem_inter, mem_neighborFinset] at hy
    by_cases hyP : y ∈ P_set
    · exact Finset.mem_union_right _ hyP
    · exact Finset.mem_union_left _ (hKcl w hw y (Finset.mem_sdiff.mpr ⟨hy.2, hyP⟩) hy.1)
  let N_P := P_set.filter (fun p => ∃ k ∈ K, H.Adj k p)
  let r := N_P.card
  have hr_ge2 : 2 ≤ r := by
    by_contra hlt
    have hex_a : ∃ a ∈ P_set, N_P ⊆ {a} := by
      by_cases h0 : N_P.card = 0
      · rw [Finset.card_eq_zero] at h0
        exact ⟨c ⟨0, by omega⟩, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩, by simp [h0]⟩
      · have h1 : N_P.card = 1 := by omega
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
        have haNP : a ∈ N_P := by rw [ha]; exact Finset.mem_singleton_self a
        exact ⟨a, (Finset.mem_filter.mp haNP).1, by rw [ha]⟩
    obtain ⟨a, haP, hNPsub⟩ := hex_a
    have haS : a ∈ S := hPB haP
    obtain ⟨b, hbP, hba⟩ : ∃ b ∈ P_set, b ≠ a := by
      have := Finset.one_lt_card.mp (by omega : 1 < P_set.card)
      rcases this with ⟨x, hx, y, hy, hxy⟩
      by_cases hxa : x = a; exact ⟨y, hy, hxa ▸ hxy.symm⟩; exact ⟨x, hx, hxa⟩
    have hb_era : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hba, hPB hbP⟩
    have hx0_ne_a : x0 ≠ a := fun h => (Finset.mem_sdiff.mp (hKsub hx0K)).2 (h ▸ haP)
    have hx0_era : x0 ∈ S.erase a := Finset.mem_erase.mpr ⟨hx0_ne_a, hKS hx0K⟩
    obtain ⟨Lx, hLx, hLxlen, hLx0, hLxlast⟩ := h2conn a haS x0 hx0_era b hb_era
    have hLx_K : ∀ i : ℕ, (hi : i < Lx.length) → Lx[i] ∈ K := by
      intro i; induction i with
      | zero => intro hi; rw [hLx0]; exact hx0K
      | succ j ihj =>
        intro hi
        have hj := ihj (by omega)
        have hadj := hLx.2.2.2 j (by omega)
        have hmem := hLx.2.2.1 _ (List.getElem_mem hi)
        have hne_a := (Finset.mem_erase.mp hmem).1
        have hyS := (Finset.mem_erase.mp hmem).2
        by_cases hyP : Lx[j + 1]'hi ∈ P_set
        · exfalso
          have hNP : Lx[j + 1]'hi ∈ N_P := Finset.mem_filter.mpr ⟨hyP, _, hj, hadj⟩
          exact hne_a (Finset.mem_singleton.mp (hNPsub hNP))
        · exact hKcl _ hj _ (Finset.mem_sdiff.mpr ⟨hyS, hyP⟩) hadj
    have hbK : b ∈ K := by
      have := hLx_K (Lx.length - 1) (Nat.sub_lt hLxlen zero_lt_one)
      rw [hLxlast] at this; exact this
    exact Finset.disjoint_left.mp hKP hbK hbP
  -- Helper: any chord path Q between c i and c j with internal vertices in K gives Q.length - 1 <= d_fwd and 2 * (Q.length - 1) <= m
  have hchord_bound : ∀ (i j : Fin m), i ≠ j → ∀ (Q : List V),
      IsPathBetween H S (c i) (c j) Q → 3 ≤ Q.length →
      (∀ (s : ℕ), 0 < s → (hs1 : s + 1 < Q.length) → Q[s]'(by omega) ∈ K) →
      Q.length - 1 ≤ (j.1 + m - i.1) % m ∧ 2 * (Q.length - 1) ≤ m := by
    intro i j hij Q hQ hQ3 hQint
    have hQnotP : ∀ (s : ℕ), 0 < s → (hs1 : s + 1 < Q.length) → Q[s]'(by omega) ∉ P_set := fun s hs0 hs1 =>
      Finset.disjoint_left.mp hKP (hQint s hs0 hs1)
    obtain ⟨m1, hm1_3, hm1_eq, c1, hc1, hc1S⟩ := replace_cycle_arc hc hcS hij hQ hQ3 hQnotP
    have hle1 := hmax m1 c1 hc1 hc1S
    have hQr := isPathBetween_reverse hQ
    have hQ3r : 3 ≤ Q.reverse.length := by rw [List.length_reverse]; exact hQ3
    have hQnotPr : ∀ (s : ℕ), 0 < s → (hs1 : s + 1 < Q.reverse.length) → Q.reverse[s]'(by omega) ∉ P_set := by
      intro s hs0 hs1
      have hrevlen : Q.reverse.length = Q.length := List.length_reverse
      rw [List.getElem_reverse]
      exact hQnotP _ (by omega) (by omega)
    obtain ⟨m2, hm2_3, hm2_eq, c2, hc2, hc2S⟩ := replace_cycle_arc hc hcS hij.symm hQr hQ3r hQnotPr
    have hle2 := hmax m2 c2 hc2 hc2S
    rw [List.length_reverse] at hm2_eq
    -- Compute (i.1 + m - j.1) % m = m - (j.1 + m - i.1) % m
    have hd_pos : 0 < (j.1 + m - i.1) % m := by
      by_contra h0
      have hz : (j.1 + m - i.1) % m = 0 := by omega
      have hi_lt := i.isLt; have hj_lt := j.isLt
      apply hij; ext
      by_cases hji : i.1 ≤ j.1
      · have h1 : j.1 + m - i.1 = m + (j.1 - i.1) := by omega
        have hsub : j.1 - i.1 < m := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hsub] at hz; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hz; omega
    have hd_lt : (j.1 + m - i.1) % m < m := Nat.mod_lt _ (by omega)
    have hsum_fwd : (j.1 + m - i.1) % m + (i.1 + m - j.1) % m = m := by
      have hi_lt := i.isLt; have hj_lt := j.isLt
      by_cases hlt : i.1 < j.1
      · have h1 : j.1 + m - i.1 = m + (j.1 - i.1) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      · have hij_gt : j.1 < i.1 := by
          rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with h | h; exact False.elim (hlt h); exact h
        have h2 : i.1 + m - j.1 = m + (i.1 - j.1) := by omega
        rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    omega
  -- Helper to sort any subset M ⊆ N_P (with 2 ≤ M.card) and show sum of circular gaps = m
  have hsort_circle : ∀ (M : Finset V) (hMsub : M ⊆ N_P) (hM2 : 2 ≤ M.card),
      ∃ idx : ℕ → ℕ, (∀ t (ht : t < M.card), ∃ (hi : idx t < m), c ⟨idx t, hi⟩ ∈ M) ∧
        (∀ t, t + 1 < M.card → idx t < idx (t + 1)) ∧
        (∀ i : Fin m, c i ∈ M → ∃ t < M.card, idx t = i.1) ∧
        ∑ t ∈ Finset.range M.card, (if t + 1 < M.card then idx (t + 1) - idx t else m + idx 0 - idx (M.card - 1)) = m := by
    intro M hMsub hM2
    let I_M := (Finset.range m).filter (fun i => ∃ (hi : i < m), c ⟨i, hi⟩ ∈ M)
    have hI_card : I_M.card = M.card := by
      have himg : I_M.image (fun i => if hi : i < m then c ⟨i, hi⟩ else c ⟨0, by omega⟩) = M := by
        ext p; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, I_M]
        constructor
        · rintro ⟨i, ⟨hi, _, hp⟩, rfl⟩; rw [dif_pos hi]; exact hp
        · intro hp
          have hpP : p ∈ P_set := Finset.filter_subset _ _ (hMsub hp)
          rcases Finset.mem_image.mp hpP with ⟨i, _, rfl⟩
          refine ⟨i.1, ⟨i.isLt, i.isLt, hp⟩, ?_⟩
          rw [dif_pos i.isLt]
      rw [← himg, Finset.card_image_of_injOn]
      intro i1 hi1 i2 hi2 heq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi1 hi2
      simp only [hi1.1, hi2.1, dif_pos] at heq
      exact congrArg Fin.val (hc.2.1 heq)
    obtain ⟨idx, hidx_in, hidx_mono, hidx_surj⟩ := sorted_indices_of m I_M (Finset.filter_subset _ _)
    rw [hI_card] at hidx_in hidx_mono hidx_surj
    refine ⟨idx, fun t ht => ?_, hidx_mono, fun i hi => ?_, ?_⟩
    · have hm := Finset.mem_filter.mp (hidx_in t ht).1
      exact ⟨(hidx_in t ht).2, hm.2.2⟩
    · obtain ⟨t, ht, hteq⟩ := hidx_surj i.1 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, i.isLt, hi⟩)
      exact ⟨t, ht, hteq⟩
    · have hmono_le : ∀ t, t + 1 < M.card → idx t ≤ idx (t + 1) := fun t ht => (hidx_mono t ht).le
      have h0_le : idx 0 ≤ idx (M.card - 1) := by
        have hstep : ∀ k < M.card, idx 0 ≤ idx k := by
          intro k; induction k with
          | zero => intro _; exact le_rfl
          | succ k' ihk => intro hk; exact le_trans (ihk (by omega)) (hmono_le k' hk)
        exact hstep (M.card - 1) (by omega)
      exact circle_gap_sum M.card m hM2 idx hmono_le (hidx_in (M.card - 1) (by omega)).2 h0_le
  -- Helper: for sorted M, consecutive circular gap (t -> (t+1)%s) equals (j + m - i) % m
  have hgap_mod_eq : ∀ (s : ℕ) (hs : 2 ≤ s) (idx : ℕ → ℕ)
      (hbound : ∀ t < s, idx t < m) (hmono : ∀ t, t + 1 < s → idx t < idx (t + 1)) (t : ℕ) (ht : t < s),
      (idx ((t + 1) % s) + m - idx t) % m = if t + 1 < s then idx (t + 1) - idx t else m + idx 0 - idx (s - 1) := by
    intro s hs idx hbound hmono t ht
    by_cases htl : t + 1 < s
    · rw [if_pos htl, Nat.mod_eq_of_lt htl]
      have hlt := hmono t htl
      have hb1 := hbound (t + 1) htl; have hb0 := hbound t ht
      have h1 : idx (t + 1) + m - idx t = m + (idx (t + 1) - idx t) := by omega
      rw [h1, Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)
    · rw [if_neg htl]
      have hteq : t = s - 1 := by omega
      have hmod0 : (t + 1) % s = 0 := by rw [hteq, show s - 1 + 1 = s by omega, Nat.mod_self]
      rw [hmod0, hteq]
      have h0_lt : idx 0 < idx (s - 1) := by
        have hstep : ∀ k, 1 ≤ k → k < s → idx 0 < idx k := by
          intro k hk; induction k with
          | zero => omega
          | succ k' ihk =>
            intro hks
            by_cases hk0 : k' = 0
            · subst hk0; exact hmono 0 hks
            · exact lt_trans (ihk (by omega) (by omega)) (hmono k' hks)
        exact hstep (s - 1) (by omega) (by omega)
      have hb0 := hbound 0 (by omega); have hb1 := hbound (s - 1) (by omega)
      rw [show idx 0 + m - idx (s - 1) = m + idx 0 - idx (s - 1) by omega]
      exact Nat.mod_eq_of_lt (by omega)
  -- Apply hsort_circle to N_P
  obtain ⟨idx, hidx_in, hidx_mono, hidx_surj, hidx_sum⟩ := hsort_circle N_P Finset.Subset.rfl hr_ge2
  -- Every circular gap of N_P is >= 2, so 2 * r <= m < 2 * d, giving r < d, 3 <= d, 2 <= K.card
  have hconsec_2 : ∀ t (ht : t < r),
      2 ≤ (if t + 1 < r then idx (t + 1) - idx t else m + idx 0 - idx (r - 1)) := by
    intro t ht
    let t2 := (t + 1) % r
    have ht2 : t2 < r := Nat.mod_lt _ (by omega)
    have ht12 : t ≠ t2 := by
      by_cases htl : t + 1 < r
      · dsimp [t2]; rw [Nat.mod_eq_of_lt htl]; omega
      · dsimp [t2]; rw [show t + 1 = r by omega, Nat.mod_self]; omega
    let i1 : Fin m := ⟨idx t, (hidx_in t ht).1⟩
    let i2 : Fin m := ⟨idx t2, (hidx_in t2 ht2).1⟩
    have hi12 : i1 ≠ i2 := by
      intro h; have hv := congrArg Fin.val h; dsimp [i1, i2] at hv
      rcases lt_or_gt_of_ne ht12 with hlt | hlt
      · have hstep : ∀ d0, t + d0 + 1 < r → idx t < idx (t + d0 + 1) := by
          intro d0; induction d0 with
          | zero => intro hd0; exact hidx_mono t hd0
          | succ k ihk => intro hk; exact lt_trans (ihk (by omega)) (hidx_mono _ hk)
        have := hstep (t2 - t - 1) (by omega); rw [show t + (t2 - t - 1) + 1 = t2 by omega] at this; omega
      · have hstep : ∀ d0, t2 + d0 + 1 < r → idx t2 < idx (t2 + d0 + 1) := by
          intro d0; induction d0 with
          | zero => intro hd0; exact hidx_mono t2 hd0
          | succ k ihk => intro hk; exact lt_trans (ihk (by omega)) (hidx_mono _ hk)
        have := hstep (t - t2 - 1) (by omega); rw [show t2 + (t - t2 - 1) + 1 = t by omega] at this; omega
    have hne_c : c i1 ≠ c i2 := fun h => hi12 (hc.2.1 h)
    obtain ⟨_, k1, hk1, hpk1⟩ := Finset.mem_filter.mp (hidx_in t ht).2
    obtain ⟨_, k2, hk2, hpk2⟩ := Finset.mem_filter.mp (hidx_in t2 ht2).2
    obtain ⟨Q, hQ, hQ3, hQint⟩ := path_through_K_basic hKS hKP hKconn
      (hcS i1) (hcS i2) (Finset.filter_subset _ _ (hidx_in t ht).2)
      (Finset.filter_subset _ _ (hidx_in t2 ht2).2) hne_c hk1 hk2 hpk1.symm hpk2
    have hb := (hchord_bound i1 i2 hi12 Q hQ hQ3 hQint).1
    have hgm := hgap_mod_eq r hr_ge2 idx (fun k hk => (hidx_in k hk).1) hidx_mono t ht
    change (i2.1 + m - i1.1) % m = _ at hgm
    omega
  have h2r_le_m : 2 * r ≤ m := by
    have hs : ∑ _t ∈ Finset.range r, 2 ≤
        ∑ t ∈ Finset.range r, (if t + 1 < r then idx (t + 1) - idx t else m + idx 0 - idx (r - 1)) :=
      Finset.sum_le_sum fun t ht => hconsec_2 t (Finset.mem_range.mp ht)
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, hidx_sum] at hs
    omega
  have hr_lt_d : r < d := by omega
  have hd3 : 3 ≤ d := by omega
  have hK2 : 2 ≤ K.card := by
    by_contra hK1
    have hKeq1 : K.card = 1 := by have := Finset.card_pos.mpr ⟨x0, hx0K⟩; omega
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hKeq1
    have hzK : z ∈ K := by rw [hz]; exact Finset.mem_singleton_self z
    have hsub : H.neighborFinset z ∩ S ⊆ N_P := by
      intro y hy
      have hy' := hK_nbr_sub z hzK hy
      rw [Finset.mem_inter, mem_neighborFinset] at hy
      rcases Finset.mem_union.mp hy' with hyK | hyP
      · rw [hz, Finset.mem_singleton] at hyK; exact False.elim (H.ne_of_adj hy.1 hyK.symm)
      · exact Finset.mem_filter.mpr ⟨hyP, z, hzK, hy.1⟩
    have hdz := hK_deg z hzK
    have hc := Finset.card_le_card hsub
    unfold degIn at hdz; change _ ≤ r at hc; omega
  have hattach2 : ∀ k0 ∈ K, ∃ p ∈ P_set, ∃ w ∈ K.erase k0, H.Adj w p := by
    intro k0 hk0
    by_contra hno
    push Not at hno
    have hw0_ex : ∃ w0 ∈ K, w0 ≠ k0 := by
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < K.card)
      by_cases h : a = k0; exact ⟨b, hb, h ▸ hab.symm⟩; exact ⟨a, ha, h⟩
    obtain ⟨w0, hw0K, hw0_ne⟩ := hw0_ex
    have hw0_era : w0 ∈ K.erase k0 := Finset.mem_erase.mpr ⟨hw0_ne, hw0K⟩
    let u0 := c ⟨0, by omega⟩
    have hu0P : u0 ∈ P_set := Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
    have hu0_ne : u0 ≠ k0 := fun h => Finset.disjoint_left.mp hKP (h ▸ hk0) hu0P
    obtain ⟨Lw, hLw, hLwlen, hLw0, hLwlast⟩ := h2conn k0 (hKS hk0) w0
      (Finset.mem_erase.mpr ⟨hw0_ne, hKS hw0K⟩) u0 (Finset.mem_erase.mpr ⟨hu0_ne, hPB hu0P⟩)
    have hLw_K : ∀ i : ℕ, (hi : i < Lw.length) → Lw[i] ∈ K.erase k0 := by
      intro i; induction i with
      | zero => intro hi; rw [hLw0]; exact hw0_era
      | succ j ihj =>
        intro hi
        have hj := ihj (by omega)
        have hadj := hLw.2.2.2 j (by omega)
        have hmem := hLw.2.2.1 _ (List.getElem_mem hi)
        have hne_k0 := (Finset.mem_erase.mp hmem).1
        have hyS := (Finset.mem_erase.mp hmem).2
        by_cases hyP : Lw[j + 1]'hi ∈ P_set
        · exact False.elim (hno _ hyP _ hj hadj)
        · exact Finset.mem_erase.mpr ⟨hne_k0, hKcl _ (Finset.erase_subset _ _ hj) _
            (Finset.mem_sdiff.mpr ⟨hyS, hyP⟩) hadj⟩
    have hu0_K : u0 ∈ K.erase k0 := by
      have := hLw_K (Lw.length - 1) (Nat.sub_lt hLwlen zero_lt_one)
      rw [hLwlast] at this; exact this
    exact Finset.disjoint_left.mp hKP (Finset.erase_subset _ _ hu0_K) hu0P
  -- Case split on K 2-connected vs cut-vertex
  by_cases hK2conn : ∀ a ∈ K, ConnIn H (K.erase a)
  · -- Case 1: K is 2-connected! On a circle, good.card >= 2!
    let good := (Finset.range r).filter (fun t =>
      ∃ (ht : t < r), ∃ k1 ∈ K, ∃ k2 ∈ K, k1 ≠ k2 ∧
        H.Adj (c ⟨idx t, (hidx_in t ht).1⟩) k1 ∧
        H.Adj (c ⟨idx ((t + 1) % r), (hidx_in ((t + 1) % r) (Nat.mod_lt _ (by omega))).1⟩) k2)
    have hbad_eq : ∀ t (ht : t < r), t ∉ good →
        ∃ k0 ∈ K, (∀ k ∈ K, H.Adj (c ⟨idx t, (hidx_in t ht).1⟩) k → k = k0) ∧
          (∀ k ∈ K, H.Adj (c ⟨idx ((t + 1) % r), (hidx_in ((t + 1) % r) (Nat.mod_lt _ (by omega))).1⟩) k → k = k0) := by
      intro t ht hnb
      rw [Finset.mem_filter, Finset.mem_range, not_and_or] at hnb
      have hnot : ¬ ∃ k1 ∈ K, ∃ k2 ∈ K, k1 ≠ k2 ∧
          H.Adj (c ⟨idx t, (hidx_in t ht).1⟩) k1 ∧
          H.Adj (c ⟨idx ((t + 1) % r), (hidx_in ((t + 1) % r) (Nat.mod_lt _ (by omega))).1⟩) k2 := by
        rcases hnb with h | h
        · exfalso; exact h ht
        · intro hex; rcases hex with ⟨k1, hk1, k2, hk2, hne, ha1, ha2⟩
          exact h ⟨ht, k1, hk1, k2, hk2, hne, ha1, ha2⟩
      obtain ⟨_, k0, hk0, hpk0⟩ := Finset.mem_filter.mp (hidx_in t ht).2
      obtain ⟨_, k1, hk1, hpk1⟩ := Finset.mem_filter.mp (hidx_in ((t + 1) % r) (Nat.mod_lt _ (by omega))).2
      have hk01 : k0 = k1 := by
        by_contra hne; exact hnot ⟨k0, hk0, k1, hk1, hne, hpk0.symm, hpk1.symm⟩
      subst hk01
      refine ⟨k0, hk0, ?_, ?_⟩
      · intro k hk hadj; by_contra hne; exact hnot ⟨k, hk, k0, hk0, hne, hadj, hpk1.symm⟩
      · intro k hk hadj; by_contra hne; exact hnot ⟨k0, hk0, k, hk, Ne.symm hne, hpk0.symm, hadj⟩
    have hg_ge2 : 2 ≤ good.card := by
      by_contra hlt2
      -- If good.card <= 1, pick t0 (if good = {t0}, start at (t0 + 1) % r; if good = ∅, start at 0)
      -- Walking r - 1 bad steps around the circle proves all N_P share the same k0, contradicting hattach2!
      have hstart : ∃ s0 < r, ∀ j < r - 1, ((s0 + j) % r) ∉ good := by
        by_cases h0 : good.card = 0
        · rw [Finset.card_eq_zero] at h0
          exact ⟨0, by omega, fun j _ => by rw [h0]; exact Finset.notMem_empty _⟩
        · have h1 : good.card = 1 := by omega
          obtain ⟨t0, ht0_mem⟩ := Finset.card_eq_one.mp h1
          have ht0_in : t0 ∈ good := by rw [ht0_mem]; exact Finset.mem_singleton_self t0
          have ht0_lt : t0 < r := Finset.mem_range.mp (Finset.filter_subset _ _ ht0_in)
          refine ⟨(t0 + 1) % r, Nat.mod_lt _ (by omega), fun j hj hin => ?_⟩
          rw [ht0_mem, Finset.mem_singleton] at hin
          rw [Nat.mod_add_mod] at hin
          have hmod : (t0 + 1 + j) % r = t0 → False := by
            intro h
            have h1 : (t0 + (1 + j)) % r = t0 := by rwa [Nat.add_assoc] at h
            have hlt : 1 + j < r := by omega
            have hsplit : (t0 + (1 + j)) % r = if t0 + (1 + j) < r then t0 + (1 + j) else t0 + (1 + j) - r := by
              split_ifs with hlt2 <;> [exact Nat.mod_eq_of_lt hlt2;
                exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))]
            rw [hsplit] at h1; split_ifs at h1 <;> omega
          exact hmod hin
      obtain ⟨s0, hs0, hs_bad⟩ := hstart
      obtain ⟨_, k0, hk0, hpk0⟩ := Finset.mem_filter.mp (hidx_in s0 hs0).2
      have hall : ∀ j < r, ∀ k ∈ K,
          H.Adj (c ⟨idx ((s0 + j) % r), (hidx_in ((s0 + j) % r) (Nat.mod_lt _ (by omega))).1⟩) k → k = k0 := by
        intro j; induction j with
        | zero =>
          intro _ k hk hadj
          have hnb := hs_bad 0 (by omega)
          rw [Nat.add_zero, Nat.mod_eq_of_lt hs0] at hnb
          obtain ⟨km, _, hkm0, _⟩ := hbad_eq s0 hs0 hnb
          have heq0 := hkm0 k0 hk0 (by simpa [Nat.mod_eq_of_lt hs0] using hpk0.symm)
          rw [heq0]; exact hkm0 k hk (by simpa [Nat.mod_eq_of_lt hs0] using hadj)
        | succ s_idx ihs =>
          intro hm k hk hadj
          have hnb := hs_bad s_idx (by omega)
          let cur := (s0 + s_idx) % r
          have hcur : cur < r := Nat.mod_lt _ (by omega)
          obtain ⟨km, _, hkm0, hkm1⟩ := hbad_eq cur hcur hnb
          obtain ⟨_, ka, hka, hpka⟩ := Finset.mem_filter.mp (hidx_in cur hcur).2
          have h1 := ihs (by omega) ka hka hpka.symm
          have h2 := hkm0 ka hka hpka.symm
          rw [← h1, h2]
          have heq_next : (cur + 1) % r = (s0 + (s_idx + 1)) % r := by
            dsimp [cur]; rw [Nat.mod_add_mod, Nat.add_assoc]
          have hi_eq : (⟨idx ((cur + 1) % r), (hidx_in ((cur + 1) % r) (Nat.mod_lt _ (by omega))).1⟩ : Fin m) =
              ⟨idx ((s0 + (s_idx + 1)) % r), (hidx_in ((s0 + (s_idx + 1)) % r) (Nat.mod_lt _ (by omega))).1⟩ := by
            ext; dsimp; rw [heq_next]
          exact hkm1 k hk (by rw [hi_eq]; exact hadj)
      obtain ⟨p, hpP, w, hw_era, hwp⟩ := hattach2 k0 hk0
      have hpNP : p ∈ N_P := Finset.mem_filter.mpr ⟨hpP, w, Finset.erase_subset _ _ hw_era, hwp⟩
      rcases Finset.mem_image.mp hpP with ⟨i, _, rfl⟩
      obtain ⟨t, ht, hidx_eq⟩ := hidx_surj i hpNP
      let j := (t + r - s0) % r
      have hj_lt : j < r := Nat.mod_lt _ (by omega)
      have hj_eq : (s0 + j) % r = t := by
        dsimp [j]
        by_cases hst : s0 ≤ t
        · have hsub : t - s0 < r := by omega
          rw [show t + r - s0 = r + (t - s0) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hsub,
            Nat.add_sub_cancel' hst, Nat.mod_eq_of_lt ht]
        · have hsub : t + r - s0 < r := by omega
          rw [Nat.mod_eq_of_lt hsub, show s0 + (t + r - s0) = r + t by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt ht]
      have hadj_t : H.Adj (c ⟨idx ((s0 + j) % r), (hidx_in ((s0 + j) % r) (Nat.mod_lt _ (by omega))).1⟩) w := by
        have hi_eq : (⟨idx ((s0 + j) % r), (hidx_in ((s0 + j) % r) (Nat.mod_lt _ (by omega))).1⟩ : Fin m) = i := by
          ext; dsimp; rw [hj_eq, hidx_eq]
        rw [hi_eq]; exact hwp.symm
      exact (Finset.mem_erase.mp hw_era).1 (hall j hj_lt w (Finset.erase_subset _ _ hw_era) hadj_t)
    -- Every t ∈ good gives gap >= 2 + (d - r)
    have hgood_gap : ∀ t ∈ good,
        2 + (d - r) ≤ (if t + 1 < r then idx (t + 1) - idx t else m + idx 0 - idx (r - 1)) := by
      intro t ht_mem
      have htf := Finset.mem_filter.mp ht_mem
      obtain ⟨ht, k1, hk1, k2, hk2, hk12, hpk1, hpk2⟩ := htf.2
      let t2 := (t + 1) % r
      have ht2 : t2 < r := Nat.mod_lt _ (by omega)
      let i1 : Fin m := ⟨idx t, (hidx_in t ht).1⟩
      let i2 : Fin m := ⟨idx t2, (hidx_in t2 ht2).1⟩
      have hi12 : i1 ≠ i2 := by
        intro h; have hv := congrArg Fin.val h; dsimp [i1, i2] at hv
        by_cases htl : t + 1 < r
        · have h1 := hidx_mono t htl; have : t2 = t + 1 := Nat.mod_eq_of_lt htl; rw [this] at hv; omega
        · have h0 : t2 = 0 := by dsimp [t2]; rw [show t + 1 = r by omega, Nat.mod_self]
          have hstep : ∀ k, 1 ≤ k → k < r → idx 0 < idx k := by
            intro k hk; induction k with
            | zero => omega
            | succ k' ihk =>
              intro hkr
              by_cases hk0 : k' = 0
              · subst hk0; exact hidx_mono 0 hkr
              · exact lt_trans (ihk (by omega) (by omega)) (hidx_mono k' hkr)
          have hlt := hstep t (by omega) ht; rw [h0] at hv; omega
      have hne_c : c i1 ≠ c i2 := fun h => hi12 (hc.2.1 h)
      have hLK_ge : ∃ LK, IsPathBetween H K k1 k2 LK ∧ (d - r) + 1 ≤ LK.length := by
        by_cases hKeq2 : K.card = 2
        · have hK_set : K = {k1, k2} := by
            have hsub : ({k1, k2} : Finset V) ⊆ K := by
              intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx2
              · exact hk1
              · rw [Finset.mem_singleton.mp hx2]; exact hk2
            exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hk12]; omega)).symm
          have hsub : H.neighborFinset k1 ∩ S ⊆ K.erase k1 ∪ N_P := by
            intro y hy
            have hy' := hK_nbr_sub k1 hk1 hy
            rw [Finset.mem_inter, mem_neighborFinset] at hy
            rcases Finset.mem_union.mp hy' with hyK | hyP
            · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨(H.ne_of_adj hy.1).symm, hyK⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyP, k1, hk1, hy.1⟩)
          have hc' := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
          rw [Finset.card_erase_of_mem hk1, hKeq2] at hc'
          have hd1 := hK_deg k1 hk1; unfold degIn at hd1
          have hdr : d - r ≤ 1 := by omega
          obtain ⟨LK, hLK⟩ := hKconn k1 hk1 k2 hk2
          have hLK2 : 2 ≤ LK.length := by
            by_contra hlt
            have h1 : LK.length = 1 := by have := hLK.2.1; omega
            have heq : LK[0]'(hLK.2.1) = LK[LK.length - 1]'(Nat.sub_lt hLK.2.1 zero_lt_one) := by congr 1; omega
            rw [hLK.2.2.1, hLK.2.2.2] at heq; exact hk12 heq
          exact ⟨LK, hLK, by omega⟩
        · have hK3 : 3 ≤ K.card := by omega
          have hdegK_uv : ∀ w ∈ K, w ≠ k1 → w ≠ k2 → d - r ≤ degIn H K w := by
            intro w hw _ _
            have hsubS : H.neighborFinset w ∩ S ⊆ (H.neighborFinset w ∩ K) ∪ N_P := by
              intro y hy
              have hy' := hK_nbr_sub w hw hy
              rw [Finset.mem_inter, mem_neighborFinset] at hy
              rcases Finset.mem_union.mp hy' with hyK | hyP
              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(mem_neighborFinset ..).mpr hy.1, hyK⟩)
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyP, w, hw, hy.1⟩)
            have huc := le_trans (Finset.card_le_card hsubS) (Finset.card_union_le _ _)
            have hwdeg := hK_deg w hw; unfold degIn at hwdeg ⊢; omega
          exact dirac_uv_path_aux H K.card K rfl hK3 hK2conn k1 k2 hk1 hk2 hk12 (d - r) (by omega) hdegK_uv
      obtain ⟨LK, hLK, hLKlen⟩ := hLK_ge
      obtain ⟨Q, hQ, hQ3, hQlen, hQint⟩ := k_wrap_path hKS
        (hcS i1) (hcS i2) hne_c
        (Finset.disjoint_right.mp hKP (Finset.filter_subset _ _ (hidx_in t ht).2))
        (Finset.disjoint_right.mp hKP (Finset.filter_subset _ _ (hidx_in t2 ht2).2))
        hpk1 hpk2.symm hLK
      have hb := (hchord_bound i1 i2 hi12 Q hQ hQ3 hQint).1
      have hgm := hgap_mod_eq r hr_ge2 idx (fun k hk => (hidx_in k hk).1) hidx_mono t ht
      change (i2.1 + m - i1.1) % m = _ at hgm
      omega
    -- Sum circular gaps over range r
    have hgood_sub : good ⊆ Finset.range r := Finset.filter_subset _ _
    have hsplit : ∑ t ∈ Finset.range r, (if t + 1 < r then idx (t + 1) - idx t else m + idx 0 - idx (r - 1)) =
        ∑ t ∈ good, (if t + 1 < r then idx (t + 1) - idx t else m + idx 0 - idx (r - 1)) +
          ∑ t ∈ (Finset.range r \ good), (if t + 1 < r then idx (t + 1) - idx t else m + idx 0 - idx (r - 1)) := by
      rw [← Finset.sum_union Finset.sdiff_disjoint.symm, Finset.union_sdiff_of_subset hgood_sub]
    have hsum_good : good.card * (2 + (d - r)) ≤
        ∑ t ∈ good, (if t + 1 < r then idx (t + 1) - idx t else m + idx 0 - idx (r - 1)) := by
      have h1 : ∑ _t ∈ good, (2 + (d - r)) ≤ _ := Finset.sum_le_sum hgood_gap
      rw [Finset.sum_const, smul_eq_mul] at h1; exact h1
    have hsum_bad : (r - good.card) * 2 ≤
        ∑ t ∈ (Finset.range r \ good), (if t + 1 < r then idx (t + 1) - idx t else m + idx 0 - idx (r - 1)) := by
      have h1 : ∑ _t ∈ (Finset.range r \ good), 2 ≤ _ :=
        Finset.sum_le_sum fun t ht => hconsec_2 t (Finset.mem_range.mp (Finset.sdiff_subset ht))
      rw [Finset.sum_const, smul_eq_mul, Finset.card_sdiff,
        Finset.inter_eq_left.mpr hgood_sub, Finset.card_range] at h1
      exact h1
    have hle_r : good.card ≤ r := by simpa [Finset.card_range] using Finset.card_le_card hgood_sub
    have hmul1 : good.card * 2 + (r - good.card) * 2 = r * 2 := by omega
    have hmul2 : 2 * (d - r) ≤ good.card * (d - r) := Nat.mul_le_mul_right _ hg_ge2
    have hmul3 : good.card * (2 + (d - r)) = good.card * 2 + good.card * (d - r) := by ring
    change ∑ t ∈ Finset.range r, (if t + 1 < r then idx (t + 1) - idx t else m + idx 0 - idx (r - 1)) = m at hidx_sum
    rw [hidx_sum] at hsplit
    rw [hmul3] at hsum_good
    omega
  · -- Case 2: K has a cut-vertex!
    push Not at hK2conn
    obtain ⟨a1, ha1K, C1, hC1ss, hC1ne, hC1cl, hB1_2conn,
      a2, ha2K, C2, hC2sub, hC2ne, hC2cl, hB2_2conn, hC12_disj, ha2_NC1, ha1_NC2⟩ :=
      two_end_blocks hK2 hKconn hK2conn
    have ha1C1 : a1 ∉ C1 := fun h => (Finset.mem_erase.mp (hC1ss.1 h)).1 rfl
    have ha2C2 : a2 ∉ C2 := fun h => (Finset.mem_erase.mp (hC2sub h)).1 rfl
    have hC1K : C1 ⊆ K := fun x hx => Finset.erase_subset _ _ (hC1ss.1 hx)
    have hC2K : C2 ⊆ K := fun x hx => Finset.erase_subset _ _ (hC2sub hx)
    let N1 := N_P.filter (fun p => ∃ z ∈ C1, H.Adj z p)
    let N2 := N_P.filter (fun p => ∃ z ∈ C2, H.Adj z p)
    have hN_nonempty : ∀ (a : V) (ha : a ∈ K) (C : Finset V) (hCsub : C ⊆ K.erase a) (hCne : C.Nonempty)
        (hCcl : ∀ x ∈ C, ∀ y ∈ K.erase a, H.Adj x y → y ∈ C),
        (N_P.filter (fun p => ∃ z ∈ C, H.Adj z p)).Nonempty := by
      intro a ha C hCsub hCne hCcl
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      obtain ⟨z0, hz0C⟩ := hCne
      have hz0_ne_a : z0 ≠ a := (Finset.mem_erase.mp (hCsub hz0C)).1
      have hz0K : z0 ∈ K := Finset.erase_subset _ _ (hCsub hz0C)
      let u0 := c ⟨0, by omega⟩
      have hu0P : u0 ∈ P_set := Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
      have hu0_ne_a : u0 ≠ a := fun h => Finset.disjoint_left.mp hKP (h ▸ ha) hu0P
      obtain ⟨Lw, hLw, hLwlen, hLw0, hLwlast⟩ := h2conn a (hKS ha) z0
        (Finset.mem_erase.mpr ⟨hz0_ne_a, hKS hz0K⟩) u0 (Finset.mem_erase.mpr ⟨hu0_ne_a, hPB hu0P⟩)
      have hLw_C : ∀ i : ℕ, (hi : i < Lw.length) → Lw[i] ∈ C := by
        intro i; induction i with
        | zero => intro hi; rw [hLw0]; exact hz0C
        | succ j ihj =>
          intro hi
          have hj := ihj (by omega)
          have hadj := hLw.2.2.2 j (by omega)
          have hmem := hLw.2.2.1 _ (List.getElem_mem hi)
          have hne_a := (Finset.mem_erase.mp hmem).1
          have hyS := (Finset.mem_erase.mp hmem).2
          by_cases hyP : Lw[j + 1]'hi ∈ P_set
          · exfalso
            have hyNP : Lw[j + 1]'hi ∈ N_P := Finset.mem_filter.mpr
              ⟨hyP, Lw[j]'(by omega), Finset.erase_subset _ _ (hCsub hj), hadj⟩
            have hy_in : Lw[j + 1]'hi ∈ N_P.filter (fun p => ∃ z ∈ C, H.Adj z p) :=
              Finset.mem_filter.mpr ⟨hyNP, Lw[j]'(by omega), hj, hadj⟩
            rw [hemp] at hy_in; exact Finset.notMem_empty _ hy_in
          · have hyK : Lw[j + 1]'hi ∈ K := hKcl _ (Finset.erase_subset _ _ (hCsub hj)) _
              (Finset.mem_sdiff.mpr ⟨hyS, hyP⟩) hadj
            exact hCcl _ hj _ (Finset.mem_erase.mpr ⟨hne_a, hyK⟩) hadj
      have hu0C : u0 ∈ C := by
        have := hLw_C (Lw.length - 1) (Nat.sub_lt hLwlen zero_lt_one)
        rw [hLwlast] at this; exact this
      exact Finset.disjoint_left.mp hKP (Finset.erase_subset _ _ (hCsub hu0C)) hu0P
    have hN1_ne := hN_nonempty a1 ha1K C1 hC1ss.1 hC1ne hC1cl
    have hN2_ne := hN_nonempty a2 ha2K C2 hC2sub hC2ne hC2cl
    have hN1_le_r : N1.card ≤ r := Finset.card_le_card (Finset.filter_subset _ _)
    have hN2_le_r : N2.card ≤ r := Finset.card_le_card (Finset.filter_subset _ _)
    have hend_path : ∀ (a : V) (ha : a ∈ K) (C : Finset V) (hCsub : C ⊆ K.erase a)
        (hCne : C.Nonempty) (hCcl : ∀ x ∈ C, ∀ y ∈ K.erase a, H.Adj x y → y ∈ C)
        (hB2 : ∀ x ∈ insert a C, ConnIn H ((insert a C).erase x))
        (p : V) (hp_mem : p ∈ N_P.filter (fun p => ∃ z ∈ C, H.Adj z p)),
        ∃ z ∈ C, H.Adj z p ∧ ∃ Li : List V, IsPathBetween H (insert a C) z a Li ∧
          (d - (N_P.filter (fun p => ∃ w ∈ C, H.Adj w p)).card) + 1 ≤ Li.length := by
      intro a ha C hCsub hCne hCcl hB2 p hp_mem
      obtain ⟨hpNP, z, hzC, hzp⟩ := Finset.mem_filter.mp hp_mem
      have hza : z ≠ a := (Finset.mem_erase.mp (hCsub hzC)).1
      have hzK : z ∈ K := Finset.erase_subset _ _ (hCsub hzC)
      have hNi_le_r : (N_P.filter (fun p => ∃ w ∈ C, H.Adj w p)).card ≤ r :=
        Finset.card_le_card (Finset.filter_subset _ _)
      by_cases hC1_eq : C.card = 1
      · have hC_eq : C = {z} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hzC)
          (by rw [Finset.card_singleton]; omega)).symm
        have hsubS : H.neighborFinset z ∩ S ⊆ {a} ∪ N_P.filter (fun p => ∃ w ∈ C, H.Adj w p) := by
          intro y hy
          have hy' := hK_nbr_sub z hzK hy
          rw [Finset.mem_inter, mem_neighborFinset] at hy
          rcases Finset.mem_union.mp hy' with hyK | hyP
          · by_cases hya : y = a
            · exact Finset.mem_union_left _ (hya ▸ Finset.mem_singleton_self a)
            · exfalso
              have hyC := hCcl z hzC y (Finset.mem_erase.mpr ⟨hya, hyK⟩) hy.1
              rw [hC_eq, Finset.mem_singleton] at hyC
              exact H.ne_of_adj hy.1 hyC.symm
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨hyP, z, hzK, hy.1⟩, z, hzC, hy.1⟩)
        have hc' := le_trans (Finset.card_le_card hsubS) (Finset.card_union_le _ _)
        rw [Finset.card_singleton] at hc'
        have hdz := hK_deg z hzK; unfold degIn at hdz
        have hdr : d - (N_P.filter (fun p => ∃ w ∈ C, H.Adj w p)).card ≤ 1 := by omega
        have hza_adj : H.Adj z a := by
          obtain ⟨Lz, hLz, hLzlen, hLz0, hLzlast⟩ := hKconn z hzK a ha
          have hLz2 : 2 ≤ Lz.length := by
            by_contra hlt
            have h1 : Lz.length = 1 := by omega
            have heq : Lz[0]'(hLzlen) = Lz[Lz.length - 1]'(Nat.sub_lt hLzlen zero_lt_one) := by congr 1; omega
            rw [hLz0, hLzlast] at heq; exact hza heq
          have hLz1 : Lz[1]'(by omega) = a := by
            by_contra hne
            have h1K := hLz.2.2.1 _ (List.getElem_mem (by omega : 1 < Lz.length))
            have h1C := hCcl z hzC _ (Finset.mem_erase.mpr ⟨hne, h1K⟩)
              (by convert hLz.2.2.2 0 (by omega) using 2; exact hLz0.symm)
            rw [hC_eq, Finset.mem_singleton] at h1C
            have hinj := (List.Nodup.getElem_inj_iff hLz.2.1).mp (h1C.trans hLz0.symm)
            omega
          have hadj0 := hLz.2.2.2 0 (by omega)
          rw [hLz0, hLz1] at hadj0; exact hadj0
        refine ⟨z, hzC, hzp, [z, a], ⟨⟨by simp, ?_, ?_, ?_⟩, by simp, rfl, rfl⟩, by simp; omega⟩
        · exact List.nodup_cons.mpr ⟨by simp [hza], List.nodup_singleton a⟩
        · intro x hx; rcases List.mem_pair.mp hx with rfl | rfl
          · exact Finset.mem_insert_of_mem hzC
          · exact Finset.mem_insert_self _ _
        · intro i hi; simp only [List.length_cons, List.length_nil] at hi
          have hi0 : i = 0 := by omega
          subst hi0; exact hza_adj
      · have haC : a ∉ C := fun h => (Finset.mem_erase.mp (hCsub h)).1 rfl
        have hC_ge2 : 2 ≤ C.card := by have h1 := Finset.card_pos.mpr hCne; omega
        have hBcard_i : 3 ≤ (insert a C).card := by rw [Finset.card_insert_of_notMem haC]; omega
        have hdeg_i : ∀ w ∈ insert a C, w ≠ z → w ≠ a →
            d - (N_P.filter (fun p => ∃ w ∈ C, H.Adj w p)).card ≤ degIn H (insert a C) w := by
          intro w hw _ hwa
          have hwC : w ∈ C := (Finset.mem_insert.mp hw).resolve_left hwa
          have hwK : w ∈ K := Finset.erase_subset _ _ (hCsub hwC)
          have hsubS : H.neighborFinset w ∩ S ⊆
              (H.neighborFinset w ∩ insert a C) ∪ N_P.filter (fun p => ∃ w ∈ C, H.Adj w p) := by
            intro y hy
            have hy' := hK_nbr_sub w hwK hy
            rw [Finset.mem_inter, mem_neighborFinset] at hy
            rcases Finset.mem_union.mp hy' with hyK | hyP
            · by_cases hya : y = a
              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
                  ⟨(mem_neighborFinset ..).mpr hy.1, hya ▸ Finset.mem_insert_self _ _⟩)
              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
                  ⟨(mem_neighborFinset ..).mpr hy.1, Finset.mem_insert_of_mem
                    (hCcl w hwC y (Finset.mem_erase.mpr ⟨hya, hyK⟩) hy.1)⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨hyP, w, hwK, hy.1⟩, w, hwC, hy.1⟩)
          have huc := le_trans (Finset.card_le_card hsubS) (Finset.card_union_le _ _)
          have hwdeg := hK_deg w hwK; unfold degIn at hwdeg ⊢; omega
        obtain ⟨Li, hLi, hLilen⟩ := dirac_uv_path_aux H (insert a C).card (insert a C) rfl hBcard_i hB2
          z a (Finset.mem_insert_of_mem hzC) (Finset.mem_insert_self _ _) hza
          (d - (N_P.filter (fun p => ∃ w ∈ C, H.Adj w p)).card) (by omega) hdeg_i
        exact ⟨z, hzC, hzp, Li, hLi, hLilen⟩
    have hK'_conn : ConnIn H (K \ C1) := connIn_sdiff_closed hKconn ha1K hC1ss.1 hC1cl
    have ha2_K' : a2 ∈ K \ C1 := Finset.mem_sdiff.mpr ⟨ha2K, ha2_NC1⟩
    have hC2_sub_K' : C2 ⊆ (K \ C1).erase a2 := by
      intro x hx; have hx' := Finset.mem_erase.mp (hC2sub hx)
      exact Finset.mem_erase.mpr ⟨hx'.1, Finset.mem_sdiff.mpr ⟨hx'.2, Finset.disjoint_right.mp hC12_disj hx⟩⟩
    have hC2_cl_K' : ∀ x ∈ C2, ∀ y ∈ (K \ C1).erase a2, H.Adj x y → y ∈ C2 := by
      intro x hx y hy hxy; have hy' := Finset.mem_erase.mp hy
      exact hC2cl x hx y (Finset.mem_erase.mpr ⟨hy'.1, (Finset.mem_sdiff.mp hy'.2).1⟩) hxy
    have hKmid_conn : ConnIn H ((K \ C1) \ C2) := connIn_sdiff_closed hK'_conn ha2_K' hC2_sub_K' hC2_cl_K'
    let Kmid := (K \ C1) \ C2
    have ha1_mid : a1 ∈ Kmid := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨ha1K, ha1C1⟩, ha1_NC2⟩
    have ha2_mid : a2 ∈ Kmid := Finset.mem_sdiff.mpr ⟨ha2_K', ha2C2⟩
    have hKmid_sub : Kmid ⊆ K := fun x hx => Finset.sdiff_subset (Finset.sdiff_subset hx)
    -- Reusable splicing helper for ANY p1 ∈ N1, p2 ∈ N2, p1 ≠ p2!
    have hsplice_12 : ∀ p1 ∈ N1, ∀ p2 ∈ N2, p1 ≠ p2 →
        ∃ Q : List V, IsPathBetween H S p1 p2 Q ∧ 3 ≤ Q.length ∧
          2 + (d - N1.card) + (d - N2.card) ≤ Q.length - 1 ∧
          ∀ (s : ℕ), 0 < s → (hs1 : s + 1 < Q.length) → Q[s]'(by omega) ∈ K := by
      intro p1 hp1 p2 hp2 hp12
      obtain ⟨z1, hz1C1, hz1p1, L1, hL1, hL1len⟩ :=
        hend_path a1 ha1K C1 hC1ss.1 hC1ne hC1cl hB1_2conn p1 hp1
      obtain ⟨z2, hz2C2, hz2p2, L2, hL2, hL2len⟩ :=
        hend_path a2 ha2K C2 hC2sub hC2ne hC2cl hB2_2conn p2 hp2
      have hL2r := isPathBetween_reverse hL2
      have hL1_2 : 2 ≤ L1.length := by
        have : 1 ≤ d - N1.card := by omega
        change d - N1.card + 1 ≤ L1.length at hL1len
        omega
      have hL2r_2 : 2 ≤ L2.reverse.length := by
        rw [List.length_reverse]
        have : 1 ≤ d - N2.card := by omega
        change d - N2.card + 1 ≤ L2.length at hL2len
        omega
      have hL2_2 : 2 ≤ L2.length := by rw [← List.length_reverse]; exact hL2r_2
      obtain ⟨Lmid, hLmid⟩ := hKmid_conn a1 ha1_mid a2 ha2_mid
      let P1 := L1.take (L1.length - 1)
      let P2 := L2.reverse.drop 1
      have hP1 : IsPathBetween H K z1 (L1[L1.length - 2]'(by omega)) P1 := by
        refine ⟨isPathList_mono (fun x hx => ?_) (isPathList_take hL1.1 (by omega) (by omega)),
          by simp [P1]; omega, ?_, ?_⟩
        · rcases Finset.mem_insert.mp hx with rfl | hxC1; exact ha1K; exact hC1K hxC1
        · rw [List.getElem_take]; exact hL1.2.2.1
        · rw [List.getElem_take]; congr 1; simp [P1]; omega
      have hP2 : IsPathBetween H K (L2.reverse[1]'(by omega)) z2 P2 := by
        refine ⟨isPathList_mono (fun x hx => ?_) (isPathList_drop hL2r.1 (by omega)),
          by simp [P2]; omega, ?_, ?_⟩
        · rcases Finset.mem_insert.mp hx with rfl | hxC2; exact ha2K; exact hC2K hxC2
        · rw [List.getElem_drop]
        · rw [List.getElem_drop]; convert hL2r.2.2.2 using 2; simp [P2]; omega
      have hP1_C1 : ∀ x ∈ P1, x ∈ C1 := by
        intro x hx; have hxB := hL1.1.2.2.1 x (List.mem_of_mem_take hx)
        rcases Finset.mem_insert.mp hxB with rfl | hxC1
        · exfalso; obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hx; rw [List.getElem_take] at hkx
          have hinj := (List.Nodup.getElem_inj_iff hL1.1.2.1).mp (hkx.trans hL1.2.2.2.symm)
          simp [P1] at hk; omega
        · exact hxC1
      have hP2_C2 : ∀ x ∈ P2, x ∈ C2 := by
        intro x hx; have hxB := hL2r.1.2.2.1 x (List.mem_of_mem_drop hx)
        rcases Finset.mem_insert.mp hxB with rfl | hxC2
        · exfalso; obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hx; rw [List.getElem_drop] at hkx
          have hinj := (List.Nodup.getElem_inj_iff hL2r.1.2.1).mp (hkx.trans hL2r.2.2.1.symm); omega
        · exact hxC2
      have hdisj_1m : List.Disjoint P1 Lmid := fun x hx1 hx2 =>
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hLmid.1.2.2.1 x hx2)).1).2 (hP1_C1 x hx1)
      have hadj_1m : H.Adj (L1[L1.length - 2]'(by omega)) a1 := by
        have ha := hL1.1.2.2.2 (L1.length - 2) (by omega)
        convert ha using 2; rw [← hL1.2.2.2]; congr 1; omega
      have h1m := isPathBetween_append hP1 (isPathBetween_mono hKmid_sub hLmid) hdisj_1m hadj_1m
      have hdisj_1m2 : List.Disjoint (P1 ++ Lmid) P2 := by
        intro x hx1m hx2; have hxC2 := hP2_C2 x hx2
        rcases List.mem_append.mp hx1m with hx1 | hxm
        · exact Finset.disjoint_left.mp hC12_disj (hP1_C1 x hx1) hxC2
        · exact (Finset.mem_sdiff.mp (hLmid.1.2.2.1 x hxm)).2 hxC2
      have hadj_m2 : H.Adj a2 (L2.reverse[1]'(by omega)) := by
        have ha := hL2r.1.2.2.2 0 (by omega); rw [← hL2r.2.2.1]; exact ha
      have hLK := isPathBetween_append h1m hP2 hdisj_1m2 hadj_m2
      obtain ⟨Q, hQ, hQ3, hQlen, hQint⟩ := k_wrap_path hKS
        (hPB (Finset.filter_subset _ _ (Finset.filter_subset _ _ hp1)))
        (hPB (Finset.filter_subset _ _ (Finset.filter_subset _ _ hp2)))
        hp12
        (Finset.disjoint_right.mp hKP (Finset.filter_subset _ _ (Finset.filter_subset _ _ hp1)))
        (Finset.disjoint_right.mp hKP (Finset.filter_subset _ _ (Finset.filter_subset _ _ hp2)))
        hz1p1.symm hz2p2 hLK
      refine ⟨Q, hQ, hQ3, ?_, hQint⟩
      rw [hQlen, List.length_append, List.length_append]
      simp only [P1, P2, List.length_take, List.length_drop, List.length_reverse]
      have hlen1 : (L1.length - 1) ⊓ L1.length = L1.length - 1 := Nat.min_eq_left (by omega)
      have hmid := hLmid.2.1
      have hL1' : d - N1.card + 1 ≤ L1.length := hL1len
      have hL2' : d - N2.card + 1 ≤ L2.length := hL2len
      omega
    by_cases hdiff_p : ∃ p1 ∈ N1, ∃ p2 ∈ N2, p1 ≠ p2
    · by_cases hbig_single : d ≤ 2 + (d - N1.card) + (d - N2.card)
      · obtain ⟨p1, hp1, p2, hp2, hp12⟩ := hdiff_p
        obtain ⟨Q, hQ, hQ3, hQlen, hQint⟩ := hsplice_12 p1 hp1 p2 hp2 hp12
        rcases Finset.mem_image.mp (Finset.filter_subset _ _ (Finset.filter_subset _ _ hp1)) with ⟨i1, _, hi1⟩
        rcases Finset.mem_image.mp (Finset.filter_subset _ _ (Finset.filter_subset _ _ hp2)) with ⟨i2, _, hi2⟩
        have hi12 : i1 ≠ i2 := fun h => hp12 (by rw [← hi1, ← hi2, h])
        have hQ' : IsPathBetween H S (c i1) (c i2) Q := by rw [hi1, hi2]; exact hQ
        have hb := (hchord_bound i1 i2 hi12 Q hQ' hQ3 hQint).2
        omega
      · -- d + 3 <= N1.card + N2.card! Look at N12 := N1 ∩ N2
        let N12 := N1 ∩ N2
        have hN12_sub : N12 ⊆ N_P := Finset.Subset.trans Finset.inter_subset_left (Finset.filter_subset _ _)
        have hN12_card : N1.card + N2.card ≤ N12.card + r := by
          have hu : N1 ∪ N2 ⊆ N_P := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          have hc1 := Finset.card_le_card hu
          have hc2 := Finset.card_union_add_card_inter N1 N2
          change _ ≤ r at hc1
          change (N1 ∪ N2).card + N12.card = _ at hc2
          omega
        have hN12_ge2 : 2 ≤ N12.card := by omega
        obtain ⟨idx12, h12_in, h12_mono, h12_surj, h12_sum⟩ := hsort_circle N12 hN12_sub hN12_ge2
        have hgap12 : ∀ t (ht : t < N12.card),
            2 + (d - N1.card) + (d - N2.card) ≤
              (if t + 1 < N12.card then idx12 (t + 1) - idx12 t else m + idx12 0 - idx12 (N12.card - 1)) := by
          intro t ht
          let t2 := (t + 1) % N12.card
          have ht2 : t2 < N12.card := Nat.mod_lt _ (by omega)
          have ht12 : t ≠ t2 := by
            by_cases htl : t + 1 < N12.card
            · dsimp [t2]; rw [Nat.mod_eq_of_lt htl]; omega
            · dsimp [t2]; rw [show t + 1 = N12.card by omega, Nat.mod_self]; omega
          let i1 : Fin m := ⟨idx12 t, (h12_in t ht).1⟩
          let i2 : Fin m := ⟨idx12 t2, (h12_in t2 ht2).1⟩
          have hi12 : i1 ≠ i2 := by
            intro h; have hv := congrArg Fin.val h; dsimp [i1, i2] at hv
            rcases lt_or_gt_of_ne ht12 with hlt | hlt
            · have hstep : ∀ d0, t + d0 + 1 < N12.card → idx12 t < idx12 (t + d0 + 1) := by
                intro d0; induction d0 with
                | zero => intro hd0; exact h12_mono t hd0
                | succ k ihk => intro hk; exact lt_trans (ihk (by omega)) (h12_mono _ hk)
              have := hstep (t2 - t - 1) (by omega); rw [show t + (t2 - t - 1) + 1 = t2 by omega] at this; omega
            · have hstep : ∀ d0, t2 + d0 + 1 < N12.card → idx12 t2 < idx12 (t2 + d0 + 1) := by
                intro d0; induction d0 with
                | zero => intro hd0; exact h12_mono t2 hd0
                | succ k ihk => intro hk; exact lt_trans (ihk (by omega)) (h12_mono _ hk)
              have := hstep (t - t2 - 1) (by omega); rw [show t2 + (t - t2 - 1) + 1 = t by omega] at this; omega
          have hne_c : c i1 ≠ c i2 := fun h => hi12 (hc.2.1 h)
          have hp1 : c i1 ∈ N1 := (Finset.mem_inter.mp (h12_in t ht).2).1
          have hp2 : c i2 ∈ N2 := (Finset.mem_inter.mp (h12_in t2 ht2).2).2
          obtain ⟨Q, hQ, hQ3, hQlen, hQint⟩ := hsplice_12 (c i1) hp1 (c i2) hp2 hne_c
          have hb := (hchord_bound i1 i2 hi12 Q hQ hQ3 hQint).1
          have hgm := hgap_mod_eq N12.card hN12_ge2 idx12 (fun k hk => (h12_in k hk).1) h12_mono t ht
          change (i2.1 + m - i1.1) % m = _ at hgm
          omega
        have hm_ge12 : N12.card * (2 + (d - N1.card) + (d - N2.card)) ≤ m := by
          have h1 : ∑ _t ∈ Finset.range N12.card, (2 + (d - N1.card) + (d - N2.card)) ≤ _ :=
            Finset.sum_le_sum fun t ht => hgap12 t (Finset.mem_range.mp ht)
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul, h12_sum] at h1
          exact h1
        -- Arithmetic contradiction: s * (2 + u) > 2 * d
        let u := (d - N1.card) + (d - N2.card)
        have hu_ge2 : 2 ≤ u := by omega
        have hu_lt : u ≤ d - 3 := by omega
        have hs_ge : d - u + 1 ≤ N12.card := by omega
        have h1 : (d - u + 1) * (2 + u) ≤ N12.card * (2 + u) := Nat.mul_le_mul_right _ hs_ge
        have h1' : N12.card * (2 + u) = N12.card * (2 + (d - N1.card) + (d - N2.card)) := by
          dsimp [u]; congr 1; omega
        have hmul_eq : (d - u + 1) * (2 + u) = 2 * d + u * (d - u - 1) + 2 := by
          zify [show u ≤ d by omega, show 1 ≤ d - u by omega]; ring
        have hge2d : 2 * d < (d - u + 1) * (2 + u) := by
          rw [hmul_eq]; have : 0 ≤ u * (d - u - 1) := Nat.zero_le _; omega
        omega
    · -- N1 = N2 = {p0}!
      push Not at hdiff_p
      obtain ⟨p0, hp01⟩ := hN1_ne
      have hN1_eq : N1 = {p0} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hp01, fun x hx => by
        obtain ⟨q0, hq02⟩ := hN2_ne
        have hx_eq := hdiff_p x hx q0 hq02
        have hp0_eq := hdiff_p p0 hp01 q0 hq02
        rw [hx_eq, hp0_eq]⟩
      have hN2_eq : N2 = {p0} := Finset.eq_singleton_iff_unique_mem.mpr ⟨by
        obtain ⟨q0, hq02⟩ := hN2_ne
        exact (hdiff_p p0 hp01 q0 hq02) ▸ hq02, fun x hx => (hdiff_p p0 hp01 x hx).symm⟩
      have hex_q : ∃ q ∈ N_P, q ≠ p0 := by
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < N_P.card)
        by_cases h : a = p0; exact ⟨b, hb, h ▸ hab.symm⟩; exact ⟨a, ha, h⟩
      obtain ⟨q, hqNP, hqp0⟩ := hex_q
      obtain ⟨hqP, y, hyK, hyq⟩ := Finset.mem_filter.mp hqNP
      have hyNC1 : y ∉ C1 := fun hyC1 => hqp0 (Finset.mem_singleton.mp (hN1_eq ▸
        Finset.mem_filter.mpr ⟨hqNP, y, hyC1, hyq⟩))
      have hyNC2 : y ∉ C2 := fun hyC2 => hqp0 (Finset.mem_singleton.mp (hN2_eq ▸
        Finset.mem_filter.mpr ⟨hqNP, y, hyC2, hyq⟩))
      have hy_mid : y ∈ Kmid := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hyK, hyNC1⟩, hyNC2⟩
      let T_a : Finset V := {a1, a2}
      have hTa_sub : T_a ⊆ Kmid := fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | hx2
        · exact ha1_mid
        · rw [Finset.mem_singleton.mp hx2]; exact ha2_mid
      obtain ⟨ai, haiT, Ly, hLy, hLynot⟩ := first_hit_path hTa_sub hy_mid ⟨a1, Finset.mem_insert_self _ _⟩ hKmid_conn
      have hQ_ex : ∃ Q : List V, IsPathBetween H S q p0 Q ∧ 3 ≤ Q.length ∧ d + 1 ≤ Q.length ∧
          ∀ (s : ℕ), 0 < s → (hs1 : s + 1 < Q.length) → Q[s]'(by omega) ∈ K := by
        have hbranch : ∀ (a : V) (ha : a ∈ K) (C : Finset V) (hCsub : C ⊆ K.erase a)
            (hCne : C.Nonempty) (hCcl : ∀ x ∈ C, ∀ y ∈ K.erase a, H.Adj x y → y ∈ C)
            (hB2 : ∀ x ∈ insert a C, ConnIn H ((insert a C).erase x))
            (hN_eq : N_P.filter (fun p => ∃ z ∈ C, H.Adj z p) = {p0})
            (hai_eq : ai = a) (hCdisj_mid : ∀ x ∈ Kmid, x ∈ C → False),
            ∃ Q : List V, IsPathBetween H S q p0 Q ∧ 3 ≤ Q.length ∧ d + 1 ≤ Q.length ∧
              ∀ (s : ℕ), 0 < s → (hs1 : s + 1 < Q.length) → Q[s]'(by omega) ∈ K := by
          intro a ha C hCsub hCne hCcl hB2 hN_eq hai_eq hCdisj_mid
          rw [hai_eq] at hLy
          have hp0_mem : p0 ∈ N_P.filter (fun p => ∃ z ∈ C, H.Adj z p) := by
            rw [hN_eq]; exact Finset.mem_singleton_self p0
          obtain ⟨z, hzC, hzp0, Li, hLi, hLilen⟩ := hend_path a ha C hCsub hCne hCcl hB2 p0 hp0_mem
          have hNcard1 : (N_P.filter (fun p => ∃ w ∈ C, H.Adj w p)).card = 1 := by
            rw [hN_eq, Finset.card_singleton]
          rw [hNcard1] at hLilen
          change d - 1 + 1 ≤ Li.length at hLilen
          have hLir := isPathBetween_reverse hLi
          have hLir_ge2 : 2 ≤ Li.reverse.length := by rw [List.length_reverse]; omega
          have hLi_ge2 : 2 ≤ Li.length := by rw [← List.length_reverse]; exact hLir_ge2
          let P2 := Li.reverse.drop 1
          have hP2 : IsPathBetween H K (Li.reverse[1]'(by omega)) z P2 := by
            refine ⟨isPathList_mono (fun x hx => ?_) (isPathList_drop hLir.1 (by omega)),
              by simp [P2]; omega, ?_, ?_⟩
            · rcases Finset.mem_insert.mp hx with rfl | hxC; exact ha; exact Finset.erase_subset _ _ (hCsub hxC)
            · rw [List.getElem_drop]
            · rw [List.getElem_drop]; convert hLir.2.2.2 using 2; simp [P2]; omega
          have hP2_C : ∀ x ∈ P2, x ∈ C := by
            intro x hx; have hxB := hLir.1.2.2.1 x (List.mem_of_mem_drop hx)
            rcases Finset.mem_insert.mp hxB with rfl | hxC
            · exfalso; obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hx; rw [List.getElem_drop] at hkx
              have hinj := (List.Nodup.getElem_inj_iff hLir.1.2.1).mp (hkx.trans hLir.2.2.1.symm); omega
            · exact hxC
          have hdisj : List.Disjoint Ly P2 := fun x hx1 hx2 =>
            hCdisj_mid x (hLy.1.2.2.1 x hx1) (hP2_C x hx2)
          have hadj : H.Adj a (Li.reverse[1]'(by omega)) := by
            have ha' := hLir.1.2.2.2 0 (by omega); rw [← hLir.2.2.1]; exact ha'
          have hLK := isPathBetween_append (isPathBetween_mono hKmid_sub hLy) hP2 hdisj hadj
          obtain ⟨Q, hQ, hQ3, hQlen, hQint⟩ := k_wrap_path hKS
            (hPB hqP) (hPB (Finset.filter_subset _ _ (Finset.filter_subset _ _ hp0_mem))) hqp0
            (Finset.disjoint_right.mp hKP hqP)
            (Finset.disjoint_right.mp hKP (Finset.filter_subset _ _ (Finset.filter_subset _ _ hp0_mem)))
            hyq.symm hzp0 hLK
          refine ⟨Q, hQ, hQ3, ?_, hQint⟩
          rw [hQlen, List.length_append]
          simp only [P2, List.length_drop, List.length_reverse]
          have := hLy.2.1; omega
        rcases Finset.mem_insert.mp haiT with hai1 | hai2
        · exact hbranch a1 ha1K C1 hC1ss.1 hC1ne hC1cl hB1_2conn hN1_eq hai1
            (fun x hx hxC1 => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2 hxC1)
        · exact hbranch a2 ha2K C2 hC2sub hC2ne hC2cl hB2_2conn hN2_eq
            (Finset.mem_singleton.mp hai2) (fun x hx hxC2 => (Finset.mem_sdiff.mp hx).2 hxC2)
      obtain ⟨Q, hQ, hQ3, hQlen_ge, hQint⟩ := hQ_ex
      rcases Finset.mem_image.mp hqP with ⟨i1, _, hi1⟩
      rcases Finset.mem_image.mp (Finset.filter_subset _ _ (Finset.filter_subset _ _ hp01)) with ⟨i2, _, hi2⟩
      have hi12 : i1 ≠ i2 := fun h => hqp0 (by rw [← hi1, ← hi2, h])
      have hQ' : IsPathBetween H S (c i1) (c i2) Q := by rw [hi1, hi2]; exact hQ
      have hb := (hchord_bound i1 i2 hi12 Q hQ' hQ3 hQint).2
      omega

private lemma dirac_cycle {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    {S : Finset V} (hScard : 3 ≤ S.card) (h2conn : ∀ a ∈ S, ConnIn H (S.erase a))
    {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ w ∈ S, d ≤ degIn H S w) :
    ∃ m ≥ min S.card (2 * d), ∃ c : Fin m → V, IsCycleMap H m c := by
  classical
  by_cases hsmall : S.card ≤ 2 * d
  · obtain ⟨c, hc⟩ := cycle_of_small_card H hd hScard hsmall (connIn_of_2conn hScard h2conn) hdeg
    exact ⟨S.card, Nat.min_le_left _ _, c, hc⟩
  · have hbig : 2 * d < S.card := by omega
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    let cyc_lens := (Finset.range (S.card + 1)).filter
      (fun k => ∃ c : Fin k → V, IsCycleMap H k c ∧ ∀ i, c i ∈ S)
    have hcyc_ne : cyc_lens.Nonempty := by
      obtain ⟨m0, hm0, c0, hc0, hc0S⟩ := cycle_from_longest_path_ge_d1 H hd hSne hdeg
      have hm0_le : m0 ≤ S.card := by
        have himg : Finset.univ.image c0 ⊆ S := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hc0S i
        have := Finset.card_le_card himg
        rw [Finset.card_image_of_injective Finset.univ hc0.2.1, Finset.card_univ, Fintype.card_fin] at this
        exact this
      exact ⟨m0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), c0, hc0, hc0S⟩⟩
    let m := cyc_lens.max' hcyc_ne
    have hm_mem := Finset.mem_filter.mp (cyc_lens.max'_mem hcyc_ne)
    obtain ⟨c, hc, hcS⟩ := hm_mem.2
    have hmax : ∀ m' (c' : Fin m' → V), IsCycleMap H m' c' → (∀ i, c' i ∈ S) → m' ≤ m := by
      intro m' c' hc' hc'S
      have hm'_le : m' ≤ S.card := by
        have himg : Finset.univ.image c' ⊆ S := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hc'S i
        have := Finset.card_le_card himg
        rw [Finset.card_image_of_injective Finset.univ hc'.2.1, Finset.card_univ, Fintype.card_fin] at this
        exact this
      exact cyc_lens.le_max' m' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), c', hc', hc'S⟩)
    by_cases hm_ge : 2 * d ≤ m
    · exact ⟨m, le_trans (Nat.min_le_right _ _) hm_ge, c, hc⟩
    · exact False.elim (dirac_cycle_step H hScard h2conn hd hdeg hbig m c hc hcS hmax (by omega))

private lemma exists_cycle_ge_of_sum_deg_finset {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (n : ℕ) (hn : 3 ≤ n) :
    ∀ k : ℕ, ∀ S : Finset V, S.card = k →
      (n - 1) * (S.card - 1) < ∑ w ∈ S, degIn H S w →
      ∃ m ≥ n, ∃ c : Fin m → V, IsCycleMap H m c := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro S hSlen hsum
    have hS_ge_n : n ≤ S.card := by
      by_contra hlt
      have hle : ∑ w ∈ S, degIn H S w ≤ S.card * (S.card - 1) := by
        calc ∑ w ∈ S, degIn H S w ≤ ∑ _w ∈ S, (S.card - 1) :=
              Finset.sum_le_sum fun w hw => degIn_le_card_sub_one H hw
          _ = S.card * (S.card - 1) := by rw [Finset.sum_const, smul_eq_mul]
      have hle2 : S.card * (S.card - 1) ≤ (n - 1) * (S.card - 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hS3 : 3 ≤ S.card := by omega
    by_cases hlow : ∃ v ∈ S, 2 * degIn H S v ≤ n - 1
    · obtain ⟨v, hvS, hvdeg⟩ := hlow
      have hcard_er : (S.erase v).card = S.card - 1 := Finset.card_erase_of_mem hvS
      have hsplit := sum_degIn_erase H hvS
      have hsum' : (n - 1) * ((S.erase v).card - 1) < ∑ w ∈ S.erase v, degIn H (S.erase v) w := by
        rw [hcard_er]
        have h1 : (n - 1) * (S.card - 1 - 1) + (n - 1) = (n - 1) * (S.card - 1) := by
          zify [show 1 ≤ n by omega, show 1 ≤ S.card - 1 by omega]; ring
        omega
      exact ih (S.erase v).card (by omega) (S.erase v) rfl hsum'
    · push Not at hlow
      by_cases hcut : ∃ a ∈ S, ¬ ConnIn H (S.erase a)
      · obtain ⟨a, haS, hna⟩ := hcut
        obtain ⟨C, hCss, hCne, hCcl⟩ := cut_component_split hna
        let S1 := insert a C
        let S2 := S \ C
        have haC : a ∉ C := fun h => (Finset.mem_erase.mp (hCss.1 h)).1 rfl
        have hCS : C ⊆ S := fun x hx => Finset.erase_subset _ _ (hCss.1 hx)
        have hS1_card : S1.card = C.card + 1 := Finset.card_insert_of_notMem haC
        have hS2_card : S2.card = S.card - C.card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hCS]
        have hC_lt : C.card < S.card - 1 := by
          have := Finset.card_lt_card hCss
          rw [Finset.card_erase_of_mem haS] at this; exact this
        have hC_pos : 1 ≤ C.card := Finset.card_pos.mpr hCne
        have hS1_lt : S1.card < k := by omega
        have hS2_lt : S2.card < k := by omega
        have hS_split_card : (S1.card - 1) + (S2.card - 1) = S.card - 1 := by omega
        have hsum_split := sum_degIn_split H haS hCss.1 hCcl
        have hmul_split : (n - 1) * (S1.card - 1) + (n - 1) * (S2.card - 1) = (n - 1) * (S.card - 1) := by
          rw [← Nat.mul_add, hS_split_card]
        by_cases h1 : (n - 1) * (S1.card - 1) < ∑ w ∈ S1, degIn H S1 w
        · exact ih S1.card hS1_lt S1 rfl h1
        · change ∑ w ∈ S1, degIn H S1 w + ∑ w ∈ S2, degIn H S2 w = ∑ w ∈ S, degIn H S w at hsum_split
          have h2 : (n - 1) * (S2.card - 1) < ∑ w ∈ S2, degIn H S2 w := by omega
          exact ih S2.card hS2_lt S2 rfl h2
      · push Not at hcut
        let d := (n + 1) / 2
        have hd2 : 2 ≤ d := by omega
        have hdeg : ∀ w ∈ S, d ≤ degIn H S w := by
          intro w hw
          have := hlow w hw
          omega
        obtain ⟨m, hm_ge, c, hc⟩ := dirac_cycle H hS3 hcut hd2 hdeg
        have hn_le_min : n ≤ min S.card (2 * d) := le_min hS_ge_n (by omega)
        exact ⟨m, le_trans hn_le_min hm_ge, c, hc⟩

private lemma exists_cycle_ge_of_sum_deg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (n : ℕ) (hn : 3 ≤ n)
    (hsum : (n - 1) * (Fintype.card V - 1) < ∑ w : V, H.degree w) :
    ∃ m ≥ n, ∃ c : Fin m → V, IsCycleMap H m c := by
  refine exists_cycle_ge_of_sum_deg_finset H n hn (Fintype.card V) Finset.univ (Finset.card_univ) ?_
  have hdeg_eq : ∑ w ∈ (Finset.univ : Finset V), degIn H Finset.univ w = ∑ w : V, H.degree w := by
    refine Finset.sum_congr rfl fun w _ => ?_
    unfold degIn
    rw [Finset.inter_univ, card_neighborFinset_eq_degree]
  rw [Finset.card_univ, hdeg_eq]
  exact hsum

private lemma sum_deg_add_compl {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    [DecidableRel Gᶜ.Adj] :
    ∑ w : Fin N, G.degree w + ∑ w : Fin N, Gᶜ.degree w = N * (N - 1) := by
  have h1 : ∀ w : Fin N, G.degree w + Gᶜ.degree w = N - 1 := by
    intro w
    have hdisj : Disjoint (G.neighborFinset w) (Gᶜ.neighborFinset w) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [mem_neighborFinset] at hx1 hx2
      exact hx2.2 hx1
    have hunion : G.neighborFinset w ∪ Gᶜ.neighborFinset w = Finset.univ.erase w := by
      ext x
      simp only [Finset.mem_union, mem_neighborFinset, Finset.mem_erase, Finset.mem_univ,
        and_true, compl_adj]
      constructor
      · rintro (h | ⟨hne, _⟩)
        · exact (G.ne_of_adj h).symm
        · exact hne.symm
      · intro hne
        by_cases hadj : G.Adj w x
        · exact Or.inl hadj
        · exact Or.inr ⟨hne.symm, hadj⟩
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
      ← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ w),
      Finset.card_univ, Fintype.card_fin]
  calc ∑ w : Fin N, G.degree w + ∑ w : Fin N, Gᶜ.degree w
      = ∑ w : Fin N, (G.degree w + Gᶜ.degree w) := (Finset.sum_add_distrib).symm
    _ = ∑ _w : Fin N, (N - 1) := Finset.sum_congr rfl fun w _ => h1 w
    _ = N * (N - 1) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private lemma cycle_of_succ_even' {k : ℕ} (hk : 3 ≤ k)
    {V : Type*} (H : SimpleGraph V)
    (n : ℕ) (hn : n = 2 * k) (m : ℕ) (hm : m = 2 * k + 1)
    {c : Fin m → V} (hc : IsCycleMap H m c) :
    cycleGraph n ⊑ H ∨ cycleGraph n ⊑ Hᶜ := by
  subst hn hm
  exact cycle_of_succ_even H k hk hc

private lemma cycle_of_succ_odd' {k : ℕ} (hk : 2 ≤ k)
    (N : ℕ) (hN : N = 4 * (k + 1) - 3)
    (n : ℕ) (hn : n = 2 * (k + 1) - 1)
    (m : ℕ) (hm : m = 2 * (k + 1))
    (H : SimpleGraph (Fin N)) {c : Fin m → Fin N} (hc : IsCycleMap H m c) :
    cycleGraph n ⊑ H ∨ cycleGraph n ⊑ Hᶜ := by
  subst hN hn hm
  exact cycle_of_succ_odd (k + 1) (by omega) H hc

private lemma cycleGraph_of_isCycleMap_eq {V : Type*} {G : SimpleGraph V} {m n : ℕ}
    (hmn : m = n) {c : Fin m → V} (hc : IsCycleMap G m c) : cycleGraph n ⊑ G := by
  subst hmn
  exact cycleGraph_of_isCycleMap hc

private lemma erdos556_h1_aux {n : ℕ} (hn : 5 ≤ n) (H : SimpleGraph (Fin (2 * n - 1)))
    [DecidableRel H.Adj]
    (hsum : (n - 1) * (2 * n - 2) < ∑ w : Fin (2 * n - 1), H.degree w) :
    cycleGraph n ⊑ H ∨ cycleGraph n ⊑ Hᶜ := by
  classical
  have hex : ∃ m ≥ n, ∃ c : Fin m → Fin (2 * n - 1), IsCycleMap H m c := by
    have hsum' : (n - 1) * (Fintype.card (Fin (2 * n - 1)) - 1) <
        ∑ w : Fin (2 * n - 1), H.degree w := by
      rw [Fintype.card_fin, show 2 * n - 1 - 1 = 2 * n - 2 by omega]
      exact hsum
    exact exists_cycle_ge_of_sum_deg H n (by omega) hsum'
  let P : ℕ → Prop := fun m => n ≤ m ∧ ∃ c : Fin m → Fin (2 * n - 1), IsCycleMap H m c
  have hPex : ∃ m, P m := hex
  let m0 := Nat.find hPex
  have hm0 : P m0 := Nat.find_spec hPex
  have hm0_min : ∀ m' < m0, ¬ P m' := fun m' hm' => Nat.find_min hPex hm'
  obtain ⟨hm0_ge, c, hc⟩ := hm0
  by_cases hm0_eq : m0 = n
  · exact Or.inl (cycleGraph_of_isCycleMap_eq hm0_eq hc)
  · by_cases hm0_succ : m0 = n + 1
    · rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
      · exact cycle_of_succ_even' (by omega) H n hk m0 (by omega) hc
      · exact cycle_of_succ_odd' (k := k) (by omega) (2 * n - 1) (by omega)
          n (by omega) m0 (by omega) H hc
    · have hm_ge2 : n + 2 ≤ m0 := by omega
      have hno2 : ∀ i : Fin m0,
          ¬ H.Adj (c i) (c ⟨(i.1 + 2) % m0, Nat.mod_lt _ (by omega)⟩) := by
        intro i hadj
        obtain ⟨c', hc'⟩ := cycle_shortcut_2 (by omega) hc i hadj
        exact hm0_min (m0 - 1) (by omega) ⟨by omega, c', hc'⟩
      have hno3 : ∀ i : Fin m0,
          ¬ H.Adj (c i) (c ⟨(i.1 + 3) % m0, Nat.mod_lt _ (by omega)⟩) := by
        intro i hadj
        obtain ⟨c', hc'⟩ := cycle_shortcut_3 (by omega) hc i hadj
        exact hm0_min (m0 - 2) (by omega) ⟨by omega, c', hc'⟩
      exact Or.inr (cycle_compl_of_no_chords_2_3 H n m0 hn hm_ge2 hc hno2 hno3)

theorem erdos556_h1 :
    ∀ n : ℕ, 4 ≤ n → ∀ G : SimpleGraph (Fin (2 * n - 1)),
      cycleGraph n ⊑ G ∨ cycleGraph n ⊑ Gᶜ := by
  classical
  intro n hn G
  by_cases hn4 : n = 4
  · subst hn4
    exact base_four G
  · have hn5 : 5 ≤ n := by omega
    have hsum := sum_deg_add_compl G
    have hgt : 2 * ((n - 1) * (2 * n - 2)) <
        ∑ w : Fin (2 * n - 1), G.degree w + ∑ w : Fin (2 * n - 1), Gᶜ.degree w := by
      rw [hsum]
      have hcard : 2 * n - 1 - 1 = 2 * n - 2 := by omega
      rw [hcard]
      have hmul : (2 * n - 1) * (2 * n - 2) = 2 * ((n - 1) * (2 * n - 2)) + (2 * n - 2) := by
        zify [show 1 ≤ n by omega, show 1 ≤ 2 * n by omega, show 2 ≤ 2 * n by omega]; ring
      omega
    by_cases hG : (n - 1) * (2 * n - 2) < ∑ w : Fin (2 * n - 1), G.degree w
    · exact erdos556_h1_aux hn5 G hG
    · have hGc : (n - 1) * (2 * n - 2) < ∑ w : Fin (2 * n - 1), Gᶜ.degree w := by omega
      rcases erdos556_h1_aux hn5 Gᶜ hGc with h1 | h2
      · exact Or.inr h1
      · rw [compl_compl] at h2
        exact Or.inl h2

end Erdos556Proof

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R2.H1 :=
  Erdos556Proof.erdos556_h1
