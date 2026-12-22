import OMAReductions.R_opg_bouchets_6_flow_conjecture_R2
import Mathlib

/-!
# Seymour's 6-flow theorem and Bouchet's conjecture for balanced bidirected graphs

Credit: @mht77

This proves step `H1` of `opg-bouchets-6-flow-conjecture.R2`: a finite bidirected multigraph in
which some switching makes every edge ordinary, and which has a nowhere-zero `k`-flow for some
`k`, has a nowhere-zero `6`-flow.

Literature. This is a formalization of a known theorem, not new mathematics. The result is the
6-flow theorem of P. D. Seymour, Nowhere-zero 6-flows, J. Combin. Theory Ser. B 30 (1981)
130-135: every bridgeless multigraph has a nowhere-zero 6-flow. The conjecture it is a case of is
due to A. Bouchet, Nowhere-zero integral flows on a bidirected graph, J. Combin. Theory Ser. B 34
(1983) 279-292. The proof formalized is the short one of M. DeVos and K. Nurse, A short proof of
Seymour's 6-flow theorem, arXiv:2307.04768, read in R. Diestel, Graph Theory, Theorem 6.6.1,
together with Tutte's theorem that a flow modulo `k` gives an integer `k`-flow (Diestel, Theorem
6.3.3). The file deviates from that text in the following ways, none of which changes the idea.

* Bridgeless is the cut condition `Bridgeless`: no set of vertices has exactly one edge leaving
  it. Contraction of a set `W` onto a vertex `u` keeps the edge type and composes the two end
  maps with `ctr W u`; contracted edges become loops, which carry no constraint.
* The claim proved by induction on the number of vertices is `Good t h u`: a flow with values in
  `ZMod 2 × ZMod 3`, nowhere zero, whose `ZMod 2` part vanishes on the non-loop edges at `u`.
* The cases `disconnected`, `cut vertex` and `G - u has a bridge` of the source are one case
  (`caseI`): the vertices other than `u` split into two parts with at most one edge between
  them. Both sides are contracted onto `u` and the two flows are glued, after changing the sign
  of one `ZMod 3` part so that they agree on the edge between the parts.
* Menger's theorem is replaced by `two_flow`: if there is no such split separating the far ends
  `a`, `b` of two edges at `u`, there is a flow of value 2 from `a` to `b` with values in
  `{-1, 0, 1}` on the graph minus `u`. It is found by minimising the total deviation from the
  demand and pushing one unit along one edge at a time. Its support component `W` of `a`
  (`component`) is the connected even subgraph of the source; if `a = b` it is the single vertex.
* The source contracts the even subgraph and then an edge from it to `u`, and extends the
  `ZMod 3` part twice by its Lemma 6.1.3. Here `W` is contracted onto `u` in one step
  (`caseII`): internal edges outside the even subgraph get the value 1, the two edges to `u` get
  nonzero values that restore conservation at `u`, and conservation on `W` is restored along
  chains of edges of the even subgraph (`chain`, `fix_all`).
* The passage from `ZMod 2 × ZMod 3` to the integers modulo 6 is the explicit map
  `3 * x - 2 * y` instead of the flow polynomial, and Tutte's theorem (`tutte`) pushes 6 units
  back along one edge at a time instead of along a walk.

For the statement of `H1`: with a switching `s` that makes every edge ordinary, the conservation
law of the statement file at `v` is, up to the sign of `s v`, directed conservation on
`(src, tgt)` for `sgn (xor (inTgt e) (s (tgt e))) * φ e` (`bridge_sum`). A directed multigraph
with a nowhere-zero integer flow is `Bridgeless` (`bridgeless_of_flow`), so Seymour's theorem
(`seymour_int`) applies, and its 6-flow is carried back by the same signs.
-/

namespace OMA.Flow6

open Finset

variable {V V' E R R' : Type}

/-- Net outflow of `f` at `v`; a loop contributes nothing. -/
def net [Fintype E] [DecidableEq V] [CommRing R] (t h : E → V) (f : E → R) (v : V) : R :=
  ∑ e, ((if t e = v then f e else 0) - (if h e = v then f e else 0))

/-- No set of vertices has exactly one edge leaving it. -/
def Bridgeless [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
  ∀ S : Finset V,
    (univ.filter (fun e => (t e ∈ S ∧ h e ∉ S) ∨ (t e ∉ S ∧ h e ∈ S))).card ≠ 1

/-- A flow with values in `ZMod 2 × ZMod 3`, nowhere zero, whose first part vanishes on the
non-loop edges at `u`. -/
def Good [Fintype E] [DecidableEq V] (t h : E → V) (u : V) : Prop :=
  ∃ (f2 : E → ZMod 2) (f3 : E → ZMod 3), (∀ v, net t h f2 v = 0) ∧ (∀ v, net t h f3 v = 0) ∧
    (∀ e, f2 e ≠ 0 ∨ f3 e ≠ 0) ∧ ∀ e, t e ≠ h e → (t e = u ∨ h e = u) → f2 e = 0

/-- Some edge on which `f` is nonzero joins `x` and `y`. -/
def Adj [Zero R] (t h : E → V) (f : E → R) (x y : V) : Prop :=
  ∃ e, f e ≠ 0 ∧ ((t e = x ∧ h e = y) ∨ (h e = x ∧ t e = y))

/-- Walks of length exactly `n`. -/
def Rn (r : V → V → Prop) : ℕ → V → V → Prop
  | 0, u, w => u = w
  | n + 1, u, w => ∃ y, r u y ∧ Rn r n y w

lemma rn_of_reach (r : V → V → Prop) (u w : V) (hr : Relation.ReflTransGen r u w) :
    ∃ n, Rn r n u w := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, rfl⟩
  | head hab _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, _, hab, hn⟩

lemma net_update [Fintype E] [DecidableEq V] [DecidableEq E] [CommRing R]
    (t h : E → V) (f : E → R) (e0 : E) (c : R) (v : V) :
    net t h (Function.update f e0 c) v = net t h f v +
      (c - f e0) * ((if t e0 = v then 1 else 0) - (if h e0 = v then 1 else 0)) := by
  unfold net
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e0),
    ← Finset.add_sum_erase (s := Finset.univ) (a := e0)
      (f := fun e => (if t e = v then f e else 0) - (if h e = v then f e else 0))
      (Finset.mem_univ e0)]
  have hrest : ∀ e ∈ Finset.univ.erase e0,
      ((if t e = v then Function.update f e0 c e else 0) -
        (if h e = v then Function.update f e0 c e else 0)) =
      ((if t e = v then f e else 0) - (if h e = v then f e else 0)) := by
    intro e he
    rw [Function.update_of_ne (Finset.ne_of_mem_erase he)]
  rw [Finset.sum_congr rfl hrest, Function.update_self]
  split_ifs <;> ring

lemma sum_net_set [Fintype E] [DecidableEq V] [CommRing R] (t h : E → V) (f : E → R)
    (S : Finset V) :
    ∑ v ∈ S, net t h f v =
      ∑ e, ((if t e ∈ S then f e else 0) - (if h e ∈ S then f e else 0)) := by
  unfold net
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]

lemma sum_net [Fintype V] [Fintype E] [DecidableEq V] [CommRing R] (t h : E → V) (f : E → R) :
    ∑ v, net t h f v = 0 := by
  rw [sum_net_set]
  simp

/-- Conservation at all vertices but one gives conservation at the last one. -/
lemma net_last [Fintype V] [Fintype E] [DecidableEq V] [CommRing R] (t h : E → V) (f : E → R)
    (u : V) (hv : ∀ v, v ≠ u → net t h f v = 0) : net t h f u = 0 := by
  have hs := sum_net t h f
  rwa [Finset.sum_eq_single u (fun v _ hvu => hv v hvu) (fun hu => absurd (Finset.mem_univ u) hu)]
    at hs

lemma net_congr [Fintype E] [DecidableEq V] [CommRing R] (t h : E → V) (f g : E → R) (v : V)
    (hfg : ∀ e, (t e = v ∨ h e = v) → f e = g e) : net t h f v = net t h g v := by
  unfold net
  apply Finset.sum_congr rfl
  intro e _
  by_cases h1 : t e = v
  · rw [hfg e (Or.inl h1)]
  · by_cases h2 : h e = v
    · rw [hfg e (Or.inr h2)]
    · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]

lemma net_zero [Fintype E] [DecidableEq V] [CommRing R] (t h : E → V) (v : V) :
    net t h (fun _ => (0 : R)) v = 0 := by
  unfold net
  simp

lemma net_loops [Fintype E] [DecidableEq V] [CommRing R] (t h : E → V) (f : E → R) (v : V)
    (hl : ∀ e, t e = h e) : net t h f v = 0 := by
  unfold net
  apply Finset.sum_eq_zero
  intro e _
  rw [hl e, sub_self]

lemma net_map [Fintype E] [DecidableEq V] [DecidableEq V'] [CommRing R] (t h : E → V)
    (q : V → V') (f : E → R) (v : V) (hq : ∀ x, q x = q v ↔ x = v) :
    net (fun e => q (t e)) (fun e => q (h e)) f (q v) = net t h f v := by
  unfold net
  apply Finset.sum_congr rfl
  intro e _
  simp only [hq]

lemma net_mul_left [Fintype E] [DecidableEq V] [CommRing R] (t h : E → V) (f : E → R) (c : R)
    (v : V) : net t h (fun e => c * f e) v = c * net t h f v := by
  unfold net
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> ring

lemma net_hom [Fintype E] [DecidableEq V] [CommRing R] [CommRing R'] (t h : E → V) (f : E → R)
    (φ : R →+* R') (v : V) : net t h (fun e => φ (f e)) v = φ (net t h f v) := by
  unfold net
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> simp

/-- Values nonzero in `(-6, 6)` and net outflow divisible by 6 everywhere. -/
def TAdm [Fintype E] [DecidableEq V] (t h : E → V) (f : E → ℤ) : Prop :=
  (∀ e, f e ≠ 0 ∧ -6 < f e ∧ f e < 6) ∧ ∀ v, (6 : ℤ) ∣ net t h f v

/-- Total deviation from conservation. -/
def TK [Fintype V] [Fintype E] [DecidableEq V] (t h : E → V) (f : E → ℤ) : ℤ :=
  ∑ v, |net t h f v|

/-- Some edge carries positive flow from `u` to `w`. -/
def TStp (t h : E → V) (f : E → ℤ) (u w : V) : Prop :=
  ∃ e, (0 < f e ∧ t e = u ∧ h e = w) ∨ (f e < 0 ∧ h e = u ∧ t e = w)

/-- The value after pushing 6 units back. -/
def flipv (a : ℤ) : ℤ := if 0 < a then a - 6 else a + 6

lemma net_flip [Fintype E] [DecidableEq V] [DecidableEq E]
    (t h : E → V) (f : E → ℤ) (e0 : E) (x y : V)
    (hs : (0 < f e0 ∧ t e0 = x ∧ h e0 = y) ∨ (f e0 < 0 ∧ h e0 = x ∧ t e0 = y)) (v : V) :
    net t h (Function.update f e0 (flipv (f e0))) v =
      net t h f v + ((if x = v then (-6 : ℤ) else 0) + (if y = v then 6 else 0)) := by
  rw [net_update]
  rcases hs with ⟨h0, rfl, rfl⟩ | ⟨h0, rfl, rfl⟩
  · rw [flipv, if_pos h0]
    split_ifs <;> ring
  · rw [flipv, if_neg (by omega)]
    split_ifs <;> ring

lemma tadm_flip [Fintype E] [DecidableEq V] [DecidableEq E]
    (t h : E → V) (f : E → ℤ) (e0 : E) (x y : V)
    (hs : (0 < f e0 ∧ t e0 = x ∧ h e0 = y) ∨ (f e0 < 0 ∧ h e0 = x ∧ t e0 = y))
    (hf : TAdm t h f) : TAdm t h (Function.update f e0 (flipv (f e0))) := by
  refine ⟨fun e => ?_, fun v => ?_⟩
  · by_cases he : e = e0
    · subst he
      rw [Function.update_self, flipv]
      obtain ⟨h1, h2, h3⟩ := hf.1 e
      split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;> omega
    · rw [Function.update_of_ne he]
      exact hf.1 e
  · rw [net_flip t h f e0 x y hs v]
    have hd := hf.2 v
    split_ifs <;> omega

/-- The net outflow of a set closed under `TStp` is at most 0. -/
lemma tsum_net_closed [Fintype E] [DecidableEq V] (t h : E → V) (f : E → ℤ) (X : Finset V)
    (hX : ∀ u w, u ∈ X → TStp t h f u w → w ∈ X) :
    ∑ v ∈ X, net t h f v ≤ 0 := by
  rw [sum_net_set]
  apply Finset.sum_nonpos
  intro e _
  by_cases ht : t e ∈ X <;> by_cases hh : h e ∈ X
  · simp [ht, hh]
  · simp only [ht, hh, if_true, if_false, sub_zero]
    by_contra hpos
    exact hh (hX _ _ ht ⟨e, Or.inl ⟨by omega, rfl, rfl⟩⟩)
  · simp only [ht, hh, if_true, if_false, zero_sub]
    by_contra hneg
    exact ht (hX _ _ hh ⟨e, Or.inr ⟨by omega, rfl, rfl⟩⟩)
  · simp [ht, hh]

/-- After pushing back along `e0 : x → y`, a walk either survives or contains a walk from `x`
that is no longer. -/
lemma tsurvive [DecidableEq V] [DecidableEq E] (t h : E → V) (f : E → ℤ) (e0 : E) (x y x' : V)
    (hs : (0 < f e0 ∧ t e0 = x ∧ h e0 = y) ∨ (f e0 < 0 ∧ h e0 = x ∧ t e0 = y)) :
    ∀ m u, Rn (TStp t h f) m u x' →
      Rn (TStp t h (Function.update f e0 (flipv (f e0)))) m u x' ∨
        ∃ j, j ≤ m ∧ Rn (TStp t h f) j x x' := by
  intro m
  induction m with
  | zero => intro u hu; exact Or.inl hu
  | succ m ih =>
    intro u hu
    by_cases hux : u = x
    · subst hux
      exact Or.inr ⟨m + 1, le_rfl, hu⟩
    · obtain ⟨w, ⟨e, he⟩, hw⟩ := hu
      have hne : e ≠ e0 := by
        rintro rfl
        rcases hs with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> rcases he with ⟨h3, h4, _⟩ | ⟨h3, h4, _⟩
        · exact hux (h4.symm.trans h2)
        · omega
        · omega
        · exact hux (h4.symm.trans h2)
      rcases ih w hw with h1 | ⟨j, hj, h1⟩
      · refine Or.inl ⟨w, ⟨e, ?_⟩, h1⟩
        rw [Function.update_of_ne hne]
        exact he
      · exact Or.inr ⟨j, by omega, h1⟩

lemma tK_flip [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (t h : E → V) (f : E → ℤ) (e0 : E) (x y : V) (hxy : x ≠ y)
    (hs : (0 < f e0 ∧ t e0 = x ∧ h e0 = y) ∨ (f e0 < 0 ∧ h e0 = x ∧ t e0 = y))
    (hf : TAdm t h f) (hx : 0 < net t h f x) (hy : net t h f y ≤ 0) :
    TK t h (Function.update f e0 (flipv (f e0))) =
      TK t h f + (if net t h f y = 0 then 0 else -12) := by
  unfold TK
  have hp : ∀ v, |net t h (Function.update f e0 (flipv (f e0))) v| =
      |net t h f v| + ((if x = v then (-6 : ℤ) else 0) +
        (if y = v then (if net t h f y = 0 then 6 else -6) else 0)) := by
    intro v
    rw [net_flip t h f e0 x y hs v]
    have hdx := hf.2 x
    have hdy := hf.2 y
    by_cases hxv : x = v
    · subst hxv
      rw [if_pos rfl, if_neg (fun h' => hxy h'.symm), if_neg (fun h' => hxy h'.symm)]
      rw [abs_of_pos hx, abs_of_nonneg (by omega)]
    · by_cases hyv : y = v
      · subst hyv
        rw [if_neg hxv, if_pos rfl, if_pos rfl]
        by_cases h0 : net t h f y = 0
        · rw [if_pos h0, h0]; simp
        · rw [if_neg h0, abs_of_nonpos hy, abs_of_nonpos (by omega)]
          ring
      · rw [if_neg hxv, if_neg hyv, if_neg hyv]
        simp
  rw [Finset.sum_congr rfl (fun v _ => hp v), Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  split_ifs <;> ring

/-- Pushing along a walk from a vertex of positive net outflow to one of negative net outflow
lowers `TK`. -/
lemma tpush [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V) :
    ∀ n, ∀ (f : E → ℤ) (x x' : V), TAdm t h f → 0 < net t h f x →
      net t h f x' < 0 → Rn (TStp t h f) n x x' →
      ∃ g, TAdm t h g ∧ TK t h g < TK t h f := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f x x' hf hx hx' hw
    cases n with
    | zero =>
      have : x = x' := hw
      subst this
      omega
    | succ m =>
      obtain ⟨y, ⟨e0, he0⟩, hrest⟩ := hw
      by_cases hy : 0 < net t h f y
      · exact ih m (Nat.lt_succ_self m) f y x' hf hy hx' hrest
      · have hxy : x ≠ y := by
          rintro rfl
          exact hy hx
        have hK := tK_flip t h f e0 x y hxy he0 hf hx (by omega)
        have hadm := tadm_flip t h f e0 x y he0 hf
        by_cases h0 : net t h f y = 0
        · rw [if_pos h0, add_zero] at hK
          have hx'x : x ≠ x' := by
            rintro rfl
            omega
          have hx'y : y ≠ x' := by
            rintro rfl
            omega
          have hy1 : 0 < net t h (Function.update f e0 (flipv (f e0))) y := by
            rw [net_flip t h f e0 x y he0 y, if_neg hxy, if_pos rfl, h0]
            norm_num
          have hx1 : net t h (Function.update f e0 (flipv (f e0))) x' < 0 := by
            rw [net_flip t h f e0 x y he0 x', if_neg hx'x, if_neg hx'y]
            simpa using hx'
          rcases tsurvive t h f e0 x y x' he0 m y hrest with h1 | ⟨j, hj, h1⟩
          · obtain ⟨g, hg, hlt⟩ := ih m (Nat.lt_succ_self m) _ y x' hadm hy1 hx1 h1
            exact ⟨g, hg, by omega⟩
          · exact ih j (by omega) f x x' hf hx hx' h1
        · rw [if_neg h0] at hK
          exact ⟨_, hadm, by omega⟩

/-- An admissible function that is not conservative can be improved. -/
lemma timprove [Fintype V] [Fintype E] [DecidableEq V]
    (t h : E → V) (f : E → ℤ) (hf : TAdm t h f)
    (hK : 0 < TK t h f) : ∃ g, TAdm t h g ∧ TK t h g < TK t h f := by
  classical
  have hx : ∃ x, 0 < net t h f x := by
    by_contra hno
    have hle : ∀ v ∈ (Finset.univ : Finset V), net t h f v ≤ 0 := by
      intro v _
      by_contra hv
      exact hno ⟨v, by omega⟩
    have hz := (Finset.sum_eq_zero_iff_of_nonpos hle).1 (sum_net t h f)
    have : TK t h f = 0 := by
      unfold TK
      apply Finset.sum_eq_zero
      intro v hv
      rw [hz v hv]
      simp
    omega
  obtain ⟨x, hx⟩ := hx
  have hsum := tsum_net_closed t h f
    (Finset.univ.filter (fun v => Relation.ReflTransGen (TStp t h f) x v))
    (by
      intro u w hu hs
      rw [Finset.mem_filter] at hu ⊢
      exact ⟨Finset.mem_univ _, hu.2.tail hs⟩)
  have hx' : ∃ x', Relation.ReflTransGen (TStp t h f) x x' ∧ net t h f x' < 0 := by
    by_contra hno
    have hge : ∀ v ∈ Finset.univ.filter (fun v => Relation.ReflTransGen (TStp t h f) x v),
        0 ≤ net t h f v := by
      intro v hv
      rw [Finset.mem_filter] at hv
      by_contra hneg
      exact hno ⟨v, hv.2, by omega⟩
    have hxm : x ∈ Finset.univ.filter (fun v => Relation.ReflTransGen (TStp t h f) x v) := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
    have := Finset.single_le_sum hge hxm
    omega
  obtain ⟨x', hreach, hx'⟩ := hx'
  obtain ⟨n, hn⟩ := rn_of_reach _ _ _ hreach
  exact tpush t h n f x x' hf hx hx' hn

/-- Tutte: a flow modulo 6 can be made conservative over the integers. -/
lemma tutte [Fintype V] [Fintype E] [DecidableEq V] (t h : E → V) :
    ∀ n : ℕ, ∀ f : E → ℤ, TAdm t h f → (TK t h f).toNat = n →
      ∃ g, TAdm t h g ∧ TK t h g = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f hf hn
    have hnn : 0 ≤ TK t h f := Finset.sum_nonneg (fun v _ => abs_nonneg _)
    by_cases h0 : TK t h f = 0
    · exact ⟨f, hf, h0⟩
    · obtain ⟨g, hg, hlt⟩ := timprove t h f hf (by omega)
      have hgn : 0 ≤ TK t h g := Finset.sum_nonneg (fun v _ => abs_nonneg _)
      exact ih (TK t h g).toNat (by omega) g hg rfl

/-- Demand: two units leave `a` and two units enter `b`. -/
def dem [DecidableEq V] (a b v : V) : ℤ := (if v = a then 2 else 0) - (if v = b then 2 else 0)

/-- Values in `{-1, 0, 1}`, zero on the edges at `u`. -/
def FAdm (t h : E → V) (u : V) (g : E → ℤ) : Prop :=
  (∀ e, -1 ≤ g e ∧ g e ≤ 1) ∧ ∀ e, g e ≠ 0 → t e ≠ u ∧ h e ≠ u

/-- Total deviation from the demand. -/
def FK [Fintype V] [Fintype E] [DecidableEq V] (t h : E → V) (a b : V) (g : E → ℤ) : ℤ :=
  ∑ v, |net t h g v - dem a b v|

/-- One more unit can be sent from `x` to `y` along an edge avoiding `u`. -/
def FStp (t h : E → V) (u : V) (g : E → ℤ) (x y : V) : Prop :=
  ∃ e, t e ≠ u ∧ h e ≠ u ∧ ((t e = x ∧ h e = y ∧ g e < 1) ∨ (h e = x ∧ t e = y ∧ -1 < g e))

lemma sum_dem [DecidableEq V] (a b : V) (S : Finset V) :
    ∑ v ∈ S, dem a b v = (if a ∈ S then 2 else 0) - (if b ∈ S then 2 else 0) := by
  unfold dem
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']

lemma fnet_push [Fintype E] [DecidableEq V] [DecidableEq E]
    (t h : E → V) (g : E → ℤ) (e0 : E) (x y : V) (hxy : x ≠ y)
    (hs : (t e0 = x ∧ h e0 = y ∧ g e0 < 1) ∨ (h e0 = x ∧ t e0 = y ∧ -1 < g e0)) (v : V) :
    net t h (Function.update g e0 (if t e0 = x then g e0 + 1 else g e0 - 1)) v =
      net t h g v + ((if x = v then (1 : ℤ) else 0) + (if y = v then -1 else 0)) := by
  rw [net_update]
  rcases hs with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
  · rw [if_pos rfl]
    split_ifs <;> ring
  · rw [if_neg (fun h' => hxy h'.symm)]
    split_ifs <;> ring

lemma fadm_push [DecidableEq V] [DecidableEq E]
    (t h : E → V) (u : V) (g : E → ℤ) (e0 : E) (x y : V) (hxy : x ≠ y) (hu1 : t e0 ≠ u)
    (hu2 : h e0 ≠ u)
    (hs : (t e0 = x ∧ h e0 = y ∧ g e0 < 1) ∨ (h e0 = x ∧ t e0 = y ∧ -1 < g e0))
    (hg : FAdm t h u g) :
    FAdm t h u (Function.update g e0 (if t e0 = x then g e0 + 1 else g e0 - 1)) := by
  refine ⟨fun e => ?_, fun e he => ?_⟩
  · by_cases he : e = e0
    · subst he
      rw [Function.update_self]
      obtain ⟨h1, h2⟩ := hg.1 e
      rcases hs with ⟨h3, _, h5⟩ | ⟨h3, h4, h5⟩
      · rw [if_pos h3]
        constructor <;> omega
      · rw [if_neg (fun h' => hxy (h'.symm.trans h4))]
        constructor <;> omega
    · rw [Function.update_of_ne he]
      exact hg.1 e
  · by_cases he0 : e = e0
    · subst he0
      exact ⟨hu1, hu2⟩
    · rw [Function.update_of_ne he0] at he
      exact hg.2 e he

/-- After pushing along `e0 : x → y`, a walk either survives or contains a walk from `x` that is
no longer. -/
lemma fsurvive [DecidableEq V] [DecidableEq E] (t h : E → V) (u : V) (g : E → ℤ) (e0 : E)
    (x y x' : V) (hxy : x ≠ y)
    (hs : (t e0 = x ∧ h e0 = y ∧ g e0 < 1) ∨ (h e0 = x ∧ t e0 = y ∧ -1 < g e0)) :
    ∀ m w, Rn (FStp t h u g) m w x' →
      Rn (FStp t h u (Function.update g e0 (if t e0 = x then g e0 + 1 else g e0 - 1))) m w x' ∨
        ∃ j, j ≤ m ∧ Rn (FStp t h u g) j x x' := by
  intro m
  induction m with
  | zero => intro w hw; exact Or.inl hw
  | succ m ih =>
    intro w hw
    by_cases hwx : w = x
    · subst hwx
      exact Or.inr ⟨m + 1, le_rfl, hw⟩
    · obtain ⟨z, ⟨e, hu1, hu2, he⟩, hz⟩ := hw
      rcases ih z hz with h1 | ⟨j, hj, h1⟩
      · refine Or.inl ⟨z, ⟨e, hu1, hu2, ?_⟩, h1⟩
        by_cases hne : e = e0
        · subst hne
          rw [Function.update_self]
          rcases hs with ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩ <;> rcases he with ⟨h5, h6, h7⟩ | ⟨h5, h6, h7⟩
          · exact absurd (h5.symm.trans h2) hwx
          · rw [if_pos h2]
            exact Or.inr ⟨h5, h6, by omega⟩
          · rw [if_neg (fun h' => hxy (h'.symm.trans h3))]
            exact Or.inl ⟨h5, h6, by omega⟩
          · exact absurd (h5.symm.trans h2) hwx
        · rw [Function.update_of_ne hne]
          exact he
      · exact Or.inr ⟨j, by omega, h1⟩

lemma fK_push [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (t h : E → V) (a b : V) (g : E → ℤ) (e0 : E) (x y : V) (hxy : x ≠ y)
    (hs : (t e0 = x ∧ h e0 = y ∧ g e0 < 1) ∨ (h e0 = x ∧ t e0 = y ∧ -1 < g e0))
    (hx : net t h g x - dem a b x < 0) (hy : 0 ≤ net t h g y - dem a b y) :
    FK t h a b (Function.update g e0 (if t e0 = x then g e0 + 1 else g e0 - 1)) =
      FK t h a b g + (if net t h g y - dem a b y = 0 then 0 else -2) := by
  unfold FK
  have hp : ∀ v, |net t h (Function.update g e0 (if t e0 = x then g e0 + 1 else g e0 - 1)) v -
        dem a b v| =
      |net t h g v - dem a b v| + ((if x = v then (-1 : ℤ) else 0) +
        (if y = v then (if net t h g y - dem a b y = 0 then 1 else -1) else 0)) := by
    intro v
    rw [fnet_push t h g e0 x y hxy hs v]
    by_cases hxv : x = v
    · subst hxv
      have hyx : ¬ y = x := fun h' => hxy h'.symm
      simp only [if_true, if_false, hyx]
      rw [abs_of_neg hx, abs_of_nonpos (by omega)]
      ring
    · by_cases hyv : y = v
      · subst hyv
        simp only [if_true, if_false, hxv]
        by_cases h0 : net t h g y - dem a b y = 0
        · rw [if_pos h0, abs_of_nonneg hy, abs_of_nonpos (by omega)]
          omega
        · rw [if_neg h0, abs_of_nonneg hy, abs_of_nonneg (by omega)]
          ring
      · simp only [if_false, hxv, hyv]
        simp
  rw [Finset.sum_congr rfl (fun v _ => hp v), Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  split_ifs <;> ring

/-- Pushing along a walk from a vertex with too little outflow to one with too much lowers
`FK`. -/
lemma fpush [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V) (u a b : V) :
    ∀ n, ∀ (g : E → ℤ) (x x' : V), FAdm t h u g → net t h g x - dem a b x < 0 →
      0 < net t h g x' - dem a b x' → Rn (FStp t h u g) n x x' →
      ∃ g', FAdm t h u g' ∧ FK t h a b g' < FK t h a b g := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g x x' hg hx hx' hw
    cases n with
    | zero =>
      have : x = x' := hw
      subst this
      omega
    | succ m =>
      obtain ⟨y, ⟨e0, hu1, hu2, he0⟩, hrest⟩ := hw
      by_cases hy : net t h g y - dem a b y < 0
      · exact ih m (Nat.lt_succ_self m) g y x' hg hy hx' hrest
      · have hxy : x ≠ y := by
          rintro rfl
          exact hy hx
        have hK := fK_push t h a b g e0 x y hxy he0 hx (by omega)
        have hadm := fadm_push t h u g e0 x y hxy hu1 hu2 he0 hg
        by_cases h0 : net t h g y - dem a b y = 0
        · rw [if_pos h0, add_zero] at hK
          have hx'x : x ≠ x' := by
            rintro rfl
            omega
          have hx'y : y ≠ x' := by
            rintro rfl
            omega
          have hy1 : net t h (Function.update g e0 (if t e0 = x then g e0 + 1 else g e0 - 1)) y -
              dem a b y < 0 := by
            rw [fnet_push t h g e0 x y hxy he0 y, if_neg hxy, if_pos rfl]
            omega
          have hx1 : 0 < net t h (Function.update g e0 (if t e0 = x then g e0 + 1 else g e0 - 1))
              x' - dem a b x' := by
            rw [fnet_push t h g e0 x y hxy he0 x', if_neg hx'x, if_neg hx'y]
            simpa using hx'
          rcases fsurvive t h u g e0 x y x' hxy he0 m y hrest with h1 | ⟨j, hj, h1⟩
          · obtain ⟨g', hg', hlt⟩ := ih m (Nat.lt_succ_self m) _ y x' hadm hy1 hx1 h1
            exact ⟨g', hg', by omega⟩
          · exact ih j (by omega) g x x' hg hx hx' h1
        · rw [if_neg h0] at hK
          exact ⟨_, hadm, by omega⟩

lemma fnet_at_u [Fintype E] [DecidableEq V] (t h : E → V) (u : V) (g : E → ℤ)
    (hg : FAdm t h u g) : net t h g u = 0 := by
  rw [net_congr t h g (fun _ => 0) u, net_zero]
  intro e he
  by_contra hne
  rcases he with he | he
  · exact (hg.2 e hne).1 he
  · exact (hg.2 e hne).2 he

/-- The net outflow of a set closed under `FStp` and avoiding `u` is the number of edges that
leave it and avoid `u`. -/
lemma fsum_closed [Fintype E] [DecidableEq V] (t h : E → V) (u : V) (g : E → ℤ)
    (hg : FAdm t h u g) (S : Finset V)
    (hS : ∀ x y, x ∈ S → FStp t h u g x y → y ∈ S) :
    ∑ v ∈ S, net t h g v = ((univ.filter (fun e => t e ≠ u ∧ h e ≠ u ∧
      ((t e ∈ S ∧ h e ∉ S) ∨ (t e ∉ S ∧ h e ∈ S)))).card : ℤ) := by
  rw [sum_net_set, Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro e _
  obtain ⟨h1, h2⟩ := hg.1 e
  by_cases hav : t e ≠ u ∧ h e ≠ u
  · by_cases ht : t e ∈ S <;> by_cases hh : h e ∈ S
    · simp [ht, hh]
    · have h3 : ¬ g e < 1 := fun h' => hh (hS _ _ ht ⟨e, hav.1, hav.2, Or.inl ⟨rfl, rfl, h'⟩⟩)
      have h4 : g e = 1 := by omega
      simp [ht, hh, hav, h4]
    · have h3 : ¬ -1 < g e := fun h' => ht (hS _ _ hh ⟨e, hav.1, hav.2, Or.inr ⟨rfl, rfl, h'⟩⟩)
      have h4 : g e = -1 := by omega
      simp [ht, hh, hav, h4]
    · simp [ht, hh]
  · have h0 : g e = 0 := by
      by_contra hne
      exact hav (hg.2 e hne)
    have hc : ¬ (t e ≠ u ∧ h e ≠ u ∧ ((t e ∈ S ∧ h e ∉ S) ∨ (t e ∉ S ∧ h e ∈ S))) :=
      fun h' => hav ⟨h'.1, h'.2.1⟩
    rw [if_neg hc, h0]
    simp

lemma fimprove [Fintype V] [Fintype E] [DecidableEq V] (t h : E → V) (u a b : V)
    (hau : a ≠ u) (hbu : b ≠ u)
    (hns : ∀ S : Finset V, u ∉ S → a ∈ S → b ∉ S → 1 < (univ.filter (fun e => t e ≠ u ∧ h e ≠ u ∧
      ((t e ∈ S ∧ h e ∉ S) ∨ (t e ∉ S ∧ h e ∈ S)))).card)
    (g : E → ℤ) (hg : FAdm t h u g) (hK : 0 < FK t h a b g) :
    ∃ g', FAdm t h u g' ∧ FK t h a b g' < FK t h a b g := by
  classical
  have hsum0 : ∑ v, (net t h g v - dem a b v) = 0 := by
    rw [Finset.sum_sub_distrib, sum_net, sum_dem]
    simp
  have hx : ∃ x, net t h g x - dem a b x < 0 := by
    by_contra hno
    have hge : ∀ v ∈ (Finset.univ : Finset V), 0 ≤ net t h g v - dem a b v := by
      intro v _
      by_contra hv
      exact hno ⟨v, by omega⟩
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hge).1 hsum0
    have : FK t h a b g = 0 := by
      unfold FK
      apply Finset.sum_eq_zero
      intro v hv
      rw [hz v hv]
      simp
    omega
  obtain ⟨x, hx⟩ := hx
  have hxu : x ≠ u := by
    rintro rfl
    rw [fnet_at_u t h x g hg] at hx
    unfold dem at hx
    rw [if_neg (Ne.symm hau), if_neg (Ne.symm hbu)] at hx
    omega
  let S : Finset V := Finset.univ.filter (fun v => Relation.ReflTransGen (FStp t h u g) x v)
  have hmem : ∀ v, v ∈ S ↔ Relation.ReflTransGen (FStp t h u g) x v := by
    intro v
    simp [S]
  have hxS : x ∈ S := (hmem x).2 Relation.ReflTransGen.refl
  have hcl : ∀ y z, y ∈ S → FStp t h u g y z → z ∈ S := by
    intro y z hy hs
    exact (hmem z).2 (((hmem y).1 hy).tail hs)
  have huS : u ∉ S := by
    intro hu
    have hr := (hmem u).1 hu
    rcases Relation.ReflTransGen.cases_tail hr with h0 | ⟨y, _, e, hu1, hu2, he⟩
    · exact hxu h0.symm
    · rcases he with ⟨_, h1, _⟩ | ⟨_, h1, _⟩
      · exact hu2 h1
      · exact hu1 h1
  have hcount := fsum_closed t h u g hg S hcl
  have hx' : ∃ x', Relation.ReflTransGen (FStp t h u g) x x' ∧
      0 < net t h g x' - dem a b x' := by
    by_contra hno
    have hle : ∀ v ∈ S, 0 ≤ -(net t h g v - dem a b v) := by
      intro v hv
      by_contra hpos
      exact hno ⟨v, (hmem v).1 hv, by omega⟩
    have h1 := Finset.single_le_sum hle hxS
    rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib, hcount, sum_dem] at h1
    by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S
    · rw [if_pos haS, if_pos hbS] at h1
      omega
    · have h2 := hns S huS haS hbS
      rw [if_pos haS, if_neg hbS] at h1
      omega
    · rw [if_neg haS, if_pos hbS] at h1
      omega
    · rw [if_neg haS, if_neg hbS] at h1
      omega
  obtain ⟨x', hreach, hx'⟩ := hx'
  obtain ⟨n, hn⟩ := rn_of_reach _ _ _ hreach
  exact fpush t h u a b n g x x' hg hx hx' hn

/-- Replacement for Menger: if no set containing `a` but not `b` and avoiding `u` has fewer
than two edges leaving it inside the graph minus `u`, there is a flow of value 2 from `a` to `b`
with values in `{-1, 0, 1}` that vanishes on the edges at `u`. -/
lemma two_flow [Fintype V] [Fintype E] [DecidableEq V] (t h : E → V) (u a b : V)
    (hau : a ≠ u) (hbu : b ≠ u)
    (hns : ∀ S : Finset V, u ∉ S → a ∈ S → b ∉ S → 1 < (univ.filter (fun e => t e ≠ u ∧ h e ≠ u ∧
      ((t e ∈ S ∧ h e ∉ S) ∨ (t e ∉ S ∧ h e ∈ S)))).card) :
    ∃ g : E → ℤ, FAdm t h u g ∧ ∀ v, net t h g v = dem a b v := by
  have key : ∀ n : ℕ, ∀ g : E → ℤ, FAdm t h u g → (FK t h a b g).toNat = n →
      ∃ g', FAdm t h u g' ∧ FK t h a b g' = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro g hg hn
      have hnn : 0 ≤ FK t h a b g := Finset.sum_nonneg (fun v _ => abs_nonneg _)
      by_cases h0 : FK t h a b g = 0
      · exact ⟨g, hg, h0⟩
      · obtain ⟨g', hg', hlt⟩ := fimprove t h u a b hau hbu hns g hg (by omega)
        have hgn : 0 ≤ FK t h a b g' := Finset.sum_nonneg (fun v _ => abs_nonneg _)
        exact ih (FK t h a b g').toNat (by omega) g' hg' rfl
  have h0 : FAdm t h u (fun _ => (0 : ℤ)) :=
    ⟨fun _ => ⟨by norm_num, by norm_num⟩, fun e he => absurd rfl he⟩
  obtain ⟨g, hg, hK⟩ := key _ _ h0 rfl
  refine ⟨g, hg, fun v => ?_⟩
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => abs_nonneg _)).1 hK v
    (Finset.mem_univ v)
  have := abs_eq_zero.1 hz
  omega

lemma cast_two_ne_zero (z : ℤ) (h1 : -1 ≤ z) (h2 : z ≤ 1) (hz : z ≠ 0) : ((z : ℤ) : ZMod 2) ≠ 0 := by
  have h3 : z = -1 ∨ z = 1 := by omega
  rcases h3 with rfl | rfl <;> decide

lemma cast_dem [DecidableEq V] (a b v : V) : ((dem a b v : ℤ) : ZMod 2) = 0 := by
  unfold dem
  split_ifs <;> decide

/-- The support component of `a` in a two-flow from `a` to `b` is a connected even subgraph
that contains `b` and avoids `u`. -/
lemma component [Fintype V] [Fintype E] [DecidableEq V] (t h : E → V) (u a b : V) (hau : a ≠ u)
    (g : E → ℤ) (hg : FAdm t h u g) (hnet : ∀ v, net t h g v = dem a b v) :
    ∃ (W : Finset V) (F : E → ZMod 2), u ∉ W ∧ a ∈ W ∧ b ∈ W ∧ (∀ v, net t h F v = 0) ∧
      (∀ e, F e ≠ 0 → t e ∈ W ∧ h e ∈ W) ∧
      ∀ w ∈ W, Relation.ReflTransGen (Adj t h F) a w := by
  classical
  let W : Finset V := Finset.univ.filter (fun v => Relation.ReflTransGen (Adj t h g) a v)
  have hmem : ∀ v, v ∈ W ↔ Relation.ReflTransGen (Adj t h g) a v := by
    intro v
    simp [W]
  have haW : a ∈ W := (hmem a).2 Relation.ReflTransGen.refl
  have hcl1 : ∀ e, g e ≠ 0 → t e ∈ W → h e ∈ W := fun e he ht =>
    (hmem _).2 (((hmem _).1 ht).tail ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩)
  have hcl2 : ∀ e, g e ≠ 0 → h e ∈ W → t e ∈ W := fun e he hh =>
    (hmem _).2 (((hmem _).1 hh).tail ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩)
  have huW : u ∉ W := by
    intro hu
    rcases Relation.ReflTransGen.cases_tail ((hmem u).1 hu) with h0 | ⟨y, _, e, he, hd⟩
    · exact hau h0.symm
    · rcases hd with ⟨_, h1⟩ | ⟨_, h1⟩
      · exact (hg.2 e he).2 h1
      · exact (hg.2 e he).1 h1
  have hbW : b ∈ W := by
    by_contra hb
    have h1 : ∑ v ∈ W, net t h g v = 0 := by
      rw [sum_net_set]
      apply Finset.sum_eq_zero
      intro e _
      by_cases he : g e = 0
      · rw [he]
        simp
      · by_cases ht : t e ∈ W
        · rw [if_pos ht, if_pos (hcl1 e he ht), sub_self]
        · rw [if_neg ht, if_neg (fun hh => ht (hcl2 e he hh)), sub_self]
    rw [Finset.sum_congr rfl (fun v _ => hnet v), sum_dem, if_pos haW, if_neg hb] at h1
    omega
  let F : E → ZMod 2 := fun e => if t e ∈ W then ((g e : ℤ) : ZMod 2) else 0
  have hF1 : ∀ e, t e ∈ W → g e ≠ 0 → F e ≠ 0 := by
    intro e ht he
    simp only [F]
    rw [if_pos ht]
    exact cast_two_ne_zero (g e) (hg.1 e).1 (hg.1 e).2 he
  have hF2 : ∀ e, F e ≠ 0 → t e ∈ W ∧ g e ≠ 0 := by
    intro e he
    simp only [F] at he
    by_cases ht : t e ∈ W
    · refine ⟨ht, fun h0 => he ?_⟩
      rw [if_pos ht, h0]
      simp
    · rw [if_neg ht] at he
      exact absurd rfl he
  refine ⟨W, F, huW, haW, hbW, fun v => ?_, fun e he => ?_, fun w hw => ?_⟩
  · by_cases hv : v ∈ W
    · have h1 : net t h F v = net t h (fun e => (Int.castRingHom (ZMod 2)) (g e)) v := by
        apply net_congr
        intro e he
        simp only [F, Int.coe_castRingHom]
        by_cases ht : t e ∈ W
        · rw [if_pos ht]
        · rw [if_neg ht]
          have h0 : g e = 0 := by
            by_contra hne
            rcases he with he | he
            · exact ht (he ▸ hv)
            · exact ht (hcl2 e hne (he ▸ hv))
          rw [h0]
          simp
      rw [h1, net_hom, hnet v]
      exact cast_dem a b v
    · rw [net_congr t h F (fun _ => 0) v, net_zero]
      intro e he
      by_contra hne
      obtain ⟨ht, hg0⟩ := hF2 e hne
      rcases he with he | he
      · exact hv (he ▸ ht)
      · exact hv (he ▸ hcl1 e hg0 ht)
  · obtain ⟨ht, hg0⟩ := hF2 e he
    exact ⟨ht, hcl1 e hg0 ht⟩
  · have hr := (hmem w).1 hw
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | tail hab hbc ih =>
      obtain ⟨e, he, hd⟩ := hbc
      have hyW := (hmem _).2 hab
      refine (ih hyW).tail ⟨e, ?_, hd⟩
      rcases hd with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hF1 e (h1 ▸ hyW) he
      · exact hF1 e (hcl2 e he (h1 ▸ hyW)) he

/-- Along a chain of `F`-edges from `a` to `w`, any amount `c` of net outflow can be moved from
`a` to `w` by changing values on `F`-edges only. -/
lemma chain [Fintype E] [DecidableEq V] [CommRing R] (t h : E → V) (F : E → ZMod 2) (a : V) :
    ∀ w, Relation.ReflTransGen (Adj t h F) a w → ∀ (c : R) (g : E → R),
      ∃ g' : E → R, (∀ e, F e = 0 → g' e = g e) ∧
        ∀ v, net t h g' v =
          net t h g v + c * ((if w = v then 1 else 0) - (if a = v then 1 else 0)) := by
  classical
  intro w hw
  induction hw with
  | refl =>
    intro c g
    exact ⟨g, fun _ _ => rfl, fun v => by simp⟩
  | tail hab hbc ih =>
    intro c g
    obtain ⟨g1, h1, h2⟩ := ih c g
    obtain ⟨e, he, hd⟩ := hbc
    rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨Function.update g1 e (g1 e - c), fun e' he' => ?_, fun v => ?_⟩
      · have hne : e' ≠ e := by
          rintro rfl
          exact he he'
        rw [Function.update_of_ne hne]
        exact h1 e' he'
      · rw [net_update, h2 v]
        split_ifs <;> ring
    · refine ⟨Function.update g1 e (g1 e + c), fun e' he' => ?_, fun v => ?_⟩
      · have hne : e' ≠ e := by
          rintro rfl
          exact he he'
        rw [Function.update_of_ne hne]
        exact h1 e' he'
      · rw [net_update, h2 v]
        split_ifs <;> ring

/-- Conservation can be restored on any set of vertices joined to `a` by `F`-chains, at the
expense of `a`, by changing values on `F`-edges only. -/
lemma fix_all [Fintype E] [DecidableEq V] [CommRing R] (t h : E → V) (F : E → ZMod 2) (a : V)
    (T : Finset V) (hT : ∀ w ∈ T, Relation.ReflTransGen (Adj t h F) a w) (g : E → R) :
    ∃ g' : E → R, (∀ e, F e = 0 → g' e = g e) ∧
      (∀ v, v ∉ T → v ≠ a → net t h g' v = net t h g v) ∧
      ∀ v ∈ T, v ≠ a → net t h g' v = 0 := by
  induction T using Finset.induction_on with
  | empty => exact ⟨g, fun _ _ => rfl, fun _ _ _ => rfl, fun v hv _ => absurd hv (by simp)⟩
  | insert w T hw ih =>
    obtain ⟨g1, h1, h2, h3⟩ := ih (fun x hx => hT x (Finset.mem_insert_of_mem hx))
    by_cases hwa : w = a
    · refine ⟨g1, h1, fun v hv hva => ?_, fun v hv hva => ?_⟩
      · exact h2 v (fun hm => hv (Finset.mem_insert_of_mem hm)) hva
      · rcases Finset.mem_insert.1 hv with hvw | hv'
        · exact absurd (hvw.trans hwa) hva
        · exact h3 v hv' hva
    · obtain ⟨g2, k1, k2⟩ := chain t h F a w (hT w (Finset.mem_insert_self w T))
        (-(net t h g1 w)) g1
      refine ⟨g2, fun e he => (k1 e he).trans (h1 e he), fun v hv hva => ?_, fun v hv hva => ?_⟩
      · have hvw : w ≠ v := by
          rintro rfl
          exact hv (Finset.mem_insert_self _ _)
        rw [k2 v, if_neg hvw, if_neg (Ne.symm hva)]
        simp only [sub_self, mul_zero, add_zero]
        exact h2 v (fun hm => hv (Finset.mem_insert_of_mem hm)) hva
      · rw [k2 v, if_neg (Ne.symm hva)]
        rcases Finset.mem_insert.1 hv with hvw | hv'
        · subst hvw
          rw [if_pos rfl]
          ring
        · have hvw : w ≠ v := by
            rintro rfl
            exact hw hv'
          rw [if_neg hvw, h3 v hv' hva]
          ring

lemma z3_one : (1 : ZMod 3) ≠ 0 := by
  decide

lemma z3_two (c s1 s2 : ZMod 3) (h1 : s1 ≠ 0) (h2 : s2 ≠ 0) :
    ∃ x1 x2 : ZMod 3, x1 ≠ 0 ∧ x2 ≠ 0 ∧ c + (x1 - 1) * s1 + (x2 - 1) * s2 = 0 := by
  revert c s1 s2
  decide

lemma z3_sign (x y : ZMod 3) (hx : x ≠ 0) (hy : y ≠ 0) : ∃ ε : ZMod 3, ε ≠ 0 ∧ x = ε * y := by
  revert x y
  decide

lemma z3_mul (x y : ZMod 3) (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  revert x y
  decide

/-- In the graph contracted onto `u`, the first part of a `Good` flow vanishes on every edge with
exactly one end in the contracted set. -/
lemma zero_of_boundary (t h : E → V) (u : V) (W : Finset V) (q : V → V')
    (hq1 : ∀ x, q x = q u ↔ x ∈ W ∨ x = u) (f : E → ZMod 2)
    (hz : ∀ e, q (t e) ≠ q (h e) → (q (t e) = q u ∨ q (h e) = q u) → f e = 0) (e : E)
    (hb : ((t e ∈ W ∨ t e = u) ∧ ¬ (h e ∈ W ∨ h e = u)) ∨
      (¬ (t e ∈ W ∨ t e = u) ∧ (h e ∈ W ∨ h e = u))) : f e = 0 := by
  rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h3 := (hq1 (t e)).2 h1
    exact hz e (fun heq => h2 ((hq1 (h e)).1 (heq.symm.trans h3))) (Or.inl h3)
  · have h3 := (hq1 (h e)).2 h2
    exact hz e (fun heq => h1 ((hq1 (t e)).1 (heq.trans h3))) (Or.inr h3)

/-- Extension over a connected even subgraph `F` on `W` joined to `u` by two edges: a `Good`
flow of the graph with `W` contracted onto `u` gives a `Good` flow of the graph. -/
lemma caseII [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq V'] (t h : E → V) (u : V)
    (W : Finset V) (hu : u ∉ W) (q : V → V')
    (hq1 : ∀ x, q x = q u ↔ x ∈ W ∨ x = u)
    (hq2 : ∀ x v, v ∉ W → v ≠ u → (q x = q v ↔ x = v))
    (F : E → ZMod 2) (hFn : ∀ v, net t h F v = 0) (hFs : ∀ e, F e ≠ 0 → t e ∈ W ∧ h e ∈ W)
    (a : V) (hconn : ∀ w ∈ W, Relation.ReflTransGen (Adj t h F) a w)
    (e1 e2 : E) (he12 : e1 ≠ e2)
    (he1 : (t e1 = u ∧ h e1 ∈ W) ∨ (h e1 = u ∧ t e1 ∈ W))
    (he2 : (t e2 = u ∧ h e2 ∈ W) ∨ (h e2 = u ∧ t e2 ∈ W))
    (hG : Good (fun e => q (t e)) (fun e => q (h e)) (q u)) : Good t h u := by
  classical
  obtain ⟨f2', f3', n2, n3, nz, hz⟩ := hG
  have hK := zero_of_boundary t h u W q hq1 f2' hz
  have hF0 : ∀ e, (t e ∉ W ∨ h e ∉ W) → F e = 0 := by
    intro e he
    by_contra hne
    rcases he with he | he
    · exact he (hFs e hne).1
    · exact he (hFs e hne).2
  let f2 : E → ZMod 2 := fun e =>
    if (t e ∈ W ∨ t e = u) ∨ (h e ∈ W ∨ h e = u) then F e else f2' e
  have hf2n : ∀ v, net t h f2 v = 0 := by
    intro v
    by_cases hvW : v ∈ W
    · rw [net_congr t h f2 F v, hFn v]
      intro e he
      have hc : (t e ∈ W ∨ t e = u) ∨ (h e ∈ W ∨ h e = u) := by
        rcases he with he | he
        · exact Or.inl (Or.inl (he ▸ hvW))
        · exact Or.inr (Or.inl (he ▸ hvW))
      simp only [f2]
      rw [if_pos hc]
    · by_cases hvu : v = u
      · rw [net_congr t h f2 (fun _ => 0) v, net_zero]
        intro e he
        have hc : (t e ∈ W ∨ t e = u) ∨ (h e ∈ W ∨ h e = u) := by
          rcases he with he | he
          · exact Or.inl (Or.inr (he.trans hvu))
          · exact Or.inr (Or.inr (he.trans hvu))
        simp only [f2]
        rw [if_pos hc]
        apply hF0
        rcases he with he | he
        · left
          rw [he]
          exact hvW
        · right
          rw [he]
          exact hvW
      · rw [net_congr t h f2 f2' v, ← net_map t h q f2' v (fun x => hq2 x v hvW hvu)]
        · exact n2 (q v)
        · intro e he
          simp only [f2]
          by_cases hc : (t e ∈ W ∨ t e = u) ∨ (h e ∈ W ∨ h e = u)
          · rw [if_pos hc]
            have hb : ((t e ∈ W ∨ t e = u) ∧ ¬ (h e ∈ W ∨ h e = u)) ∨
                (¬ (t e ∈ W ∨ t e = u) ∧ (h e ∈ W ∨ h e = u)) := by
              rcases he with he | he
              · have h1 : ¬ (t e ∈ W ∨ t e = u) := by
                  rw [he]
                  exact fun h' => h'.elim hvW hvu
                exact Or.inr ⟨h1, hc.resolve_left h1⟩
              · have h1 : ¬ (h e ∈ W ∨ h e = u) := by
                  rw [he]
                  exact fun h' => h'.elim hvW hvu
                exact Or.inl ⟨hc.resolve_right h1, h1⟩
            rw [hK e hb]
            apply hF0
            rcases he with he | he
            · left
              rw [he]
              exact hvW
            · right
              rw [he]
              exact hvW
          · rw [if_neg hc]
  have hf2u : ∀ e, t e ≠ h e → (t e = u ∨ h e = u) → f2 e = 0 := by
    intro e _ he
    have hc : (t e ∈ W ∨ t e = u) ∨ (h e ∈ W ∨ h e = u) := by
      rcases he with he | he
      · exact Or.inl (Or.inr he)
      · exact Or.inr (Or.inr he)
    simp only [f2]
    rw [if_pos hc]
    apply hF0
    rcases he with he | he
    · left
      rw [he]
      exact hu
    · right
      rw [he]
      exact hu
  let g0 : E → ZMod 3 := fun e =>
    if (t e ∈ W ∨ t e = u) ∧ (h e ∈ W ∨ h e = u) then 1 else f3' e
  have hg0n : ∀ v, v ∉ W → v ≠ u → net t h g0 v = 0 := by
    intro v hvW hvu
    rw [net_congr t h g0 f3' v, ← net_map t h q f3' v (fun x => hq2 x v hvW hvu)]
    · exact n3 (q v)
    · intro e he
      have hc : ¬ ((t e ∈ W ∨ t e = u) ∧ (h e ∈ W ∨ h e = u)) := by
        rintro ⟨h1, h2⟩
        rcases he with he | he
        · rw [he] at h1
          exact h1.elim hvW hvu
        · rw [he] at h2
          exact h2.elim hvW hvu
      simp only [g0]
      rw [if_neg hc]
  have hin : ∀ e, ((t e = u ∧ h e ∈ W) ∨ (h e = u ∧ t e ∈ W)) →
      (t e ∈ W ∨ t e = u) ∧ (h e ∈ W ∨ h e = u) := by
    intro e he
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨Or.inr h1, Or.inl h2⟩
    · exact ⟨Or.inl h2, Or.inr h1⟩
  have hsg : ∀ e, ((t e = u ∧ h e ∈ W) ∨ (h e = u ∧ t e ∈ W)) →
      ((if t e = u then (1 : ZMod 3) else 0) - (if h e = u then 1 else 0)) ≠ 0 := by
    intro e he
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h3 : h e ≠ u := fun h' => hu (h' ▸ h2)
      rw [if_pos h1, if_neg h3]
      decide
    · have h3 : t e ≠ u := fun h' => hu (h' ▸ h2)
      rw [if_neg h3, if_pos h1]
      decide
  obtain ⟨x1, x2, hx1, hx2, hx⟩ := z3_two (net t h g0 u) _ _ (hsg e1 he1) (hsg e2 he2)
  let g1 : E → ZMod 3 := Function.update (Function.update g0 e1 x1) e2 x2
  have hg01 : g0 e1 = 1 := by
    simp only [g0]
    rw [if_pos (hin e1 he1)]
  have hg02 : g0 e2 = 1 := by
    simp only [g0]
    rw [if_pos (hin e2 he2)]
  have hg1n : ∀ v, net t h g1 v = net t h g0 v +
      (x1 - 1) * ((if t e1 = v then 1 else 0) - (if h e1 = v then 1 else 0)) +
      (x2 - 1) * ((if t e2 = v then 1 else 0) - (if h e2 = v then 1 else 0)) := by
    intro v
    simp only [g1]
    rw [net_update, net_update, Function.update_of_ne he12.symm, hg01, hg02]
  have hg1u : net t h g1 u = 0 := by
    rw [hg1n u]
    exact hx
  have hg1o : ∀ v, v ∉ W → v ≠ u → net t h g1 v = 0 := by
    intro v hvW hvu
    have hno : ∀ e, ((t e ∈ W ∨ t e = u) ∧ (h e ∈ W ∨ h e = u)) → t e ≠ v ∧ h e ≠ v := by
      intro e he
      constructor
      · intro h'
        rw [h'] at he
        exact he.1.elim hvW hvu
      · intro h'
        rw [h'] at he
        exact he.2.elim hvW hvu
    rw [hg1n v, hg0n v hvW hvu, if_neg (hno e1 (hin e1 he1)).1, if_neg (hno e1 (hin e1 he1)).2,
      if_neg (hno e2 (hin e2 he2)).1, if_neg (hno e2 (hin e2 he2)).2]
    ring
  have hg1a : ∀ e, ((t e ∈ W ∨ t e = u) ∧ (h e ∈ W ∨ h e = u)) → g1 e ≠ 0 := by
    intro e hc
    simp only [g1]
    by_cases h2 : e = e2
    · rw [h2, Function.update_self]
      exact hx2
    · rw [Function.update_of_ne h2]
      by_cases h1 : e = e1
      · rw [h1, Function.update_self]
        exact hx1
      · rw [Function.update_of_ne h1]
        simp only [g0]
        rw [if_pos hc]
        decide
  have hg1b : ∀ e, ¬ ((t e ∈ W ∨ t e = u) ∧ (h e ∈ W ∨ h e = u)) → g1 e = f3' e := by
    intro e hc
    have h2 : e ≠ e2 := by
      rintro rfl
      exact hc (hin _ he2)
    have h1 : e ≠ e1 := by
      rintro rfl
      exact hc (hin _ he1)
    simp only [g1]
    rw [Function.update_of_ne h2, Function.update_of_ne h1]
    simp only [g0]
    rw [if_neg hc]
  obtain ⟨f3, k1, k2, k3⟩ := fix_all t h F a W hconn g1
  have hf3n : ∀ v, net t h f3 v = 0 := by
    have hne : ∀ v, v ≠ a → net t h f3 v = 0 := by
      intro v hva
      by_cases hvW : v ∈ W
      · exact k3 v hvW hva
      · rw [k2 v hvW hva]
        by_cases hvu : v = u
        · rw [hvu]
          exact hg1u
        · exact hg1o v hvW hvu
    intro v
    by_cases hva : v = a
    · rw [hva]
      exact net_last t h f3 a hne
    · exact hne v hva
  refine ⟨f2, f3, hf2n, hf3n, fun e => ?_, hf2u⟩
  by_cases hF : F e = 0
  · by_cases hc : (t e ∈ W ∨ t e = u) ∧ (h e ∈ W ∨ h e = u)
    · right
      rw [k1 e hF]
      exact hg1a e hc
    · by_cases hc2 : (t e ∈ W ∨ t e = u) ∨ (h e ∈ W ∨ h e = u)
      · right
        rw [k1 e hF, hg1b e hc]
        have hb : ((t e ∈ W ∨ t e = u) ∧ ¬ (h e ∈ W ∨ h e = u)) ∨
            (¬ (t e ∈ W ∨ t e = u) ∧ (h e ∈ W ∨ h e = u)) := by
          by_cases h1 : t e ∈ W ∨ t e = u
          · exact Or.inl ⟨h1, fun h2 => hc ⟨h1, h2⟩⟩
          · exact Or.inr ⟨h1, hc2.resolve_left h1⟩
        exact (nz e).resolve_left (fun h' => h' (hK e hb))
      · rcases nz e with h3 | h3
        · left
          simp only [f2]
          rw [if_neg hc2]
          exact h3
        · right
          rw [k1 e hF, hg1b e hc]
          exact h3
  · left
    simp only [f2]
    rw [if_pos (Or.inl (Or.inl (hFs e hF).1))]
    exact hF

/-- Gluing over a split of the vertices other than `u` into `S1` and `S2` with at most one edge
between them: `Good` flows of the two graphs obtained by contracting one side onto `u` give a
`Good` flow of the graph. -/
lemma caseI [Fintype V] [Fintype E] [DecidableEq V] {V1 V2 : Type} [DecidableEq V1]
    [DecidableEq V2] (t h : E → V) (u : V) (S1 S2 : Finset V) (hu1 : u ∉ S1) (hu2 : u ∉ S2)
    (hdisj : ∀ v, v ∈ S1 → v ∉ S2) (hcov : ∀ v, v = u ∨ v ∈ S1 ∨ v ∈ S2)
    (q1 : V → V1) (q2 : V → V2)
    (h11 : ∀ x, q1 x = q1 u ↔ x ∈ S1 ∨ x = u)
    (h12 : ∀ x v, v ∉ S1 → v ≠ u → (q1 x = q1 v ↔ x = v))
    (h21 : ∀ x, q2 x = q2 u ↔ x ∈ S2 ∨ x = u)
    (h22 : ∀ x v, v ∉ S2 → v ≠ u → (q2 x = q2 v ↔ x = v))
    (hcross : (univ.filter (fun e => (t e ∈ S1 ∧ h e ∈ S2) ∨ (t e ∈ S2 ∧ h e ∈ S1))).card ≤ 1)
    (G1 : Good (fun e => q1 (t e)) (fun e => q1 (h e)) (q1 u))
    (G2 : Good (fun e => q2 (t e)) (fun e => q2 (h e)) (q2 u)) : Good t h u := by
  classical
  obtain ⟨a2, a3, an2, an3, anz, az⟩ := G1
  obtain ⟨b2, b3, bn2, bn3, bnz, bz⟩ := G2
  have hKa := zero_of_boundary t h u S1 q1 h11 a2 az
  have hKb := zero_of_boundary t h u S2 q2 h21 b2 bz
  have hca : ∀ e, ((t e ∈ S1 ∧ h e ∈ S2) ∨ (t e ∈ S2 ∧ h e ∈ S1)) → a2 e = 0 ∧ b2 e = 0 := by
    intro e he
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h3 : ¬ (h e ∈ S1 ∨ h e = u) :=
        fun h' => h'.elim (fun h4 => hdisj _ h4 h2) (fun h4 => hu2 (h4 ▸ h2))
      have h4 : ¬ (t e ∈ S2 ∨ t e = u) :=
        fun h' => h'.elim (fun h5 => hdisj _ h1 h5) (fun h5 => hu1 (h5 ▸ h1))
      exact ⟨hKa e (Or.inl ⟨Or.inl h1, h3⟩), hKb e (Or.inr ⟨h4, Or.inl h2⟩)⟩
    · have h3 : ¬ (t e ∈ S1 ∨ t e = u) :=
        fun h' => h'.elim (fun h4 => hdisj _ h4 h1) (fun h4 => hu2 (h4 ▸ h1))
      have h4 : ¬ (h e ∈ S2 ∨ h e = u) :=
        fun h' => h'.elim (fun h5 => hdisj _ h2 h5) (fun h5 => hu1 (h5 ▸ h2))
      exact ⟨hKa e (Or.inr ⟨h3, Or.inl h2⟩), hKb e (Or.inl ⟨Or.inl h1, h4⟩)⟩
  have hε : ∃ ε : ZMod 3, ε ≠ 0 ∧
      ∀ e, ((t e ∈ S1 ∧ h e ∈ S2) ∨ (t e ∈ S2 ∧ h e ∈ S1)) → a3 e = ε * b3 e := by
    by_cases hex : ∃ e0, (t e0 ∈ S1 ∧ h e0 ∈ S2) ∨ (t e0 ∈ S2 ∧ h e0 ∈ S1)
    · obtain ⟨e0, he0⟩ := hex
      have ha : a3 e0 ≠ 0 := (anz e0).resolve_left (fun h' => h' (hca e0 he0).1)
      have hb : b3 e0 ≠ 0 := (bnz e0).resolve_left (fun h' => h' (hca e0 he0).2)
      obtain ⟨ε, hε0, hε1⟩ := z3_sign _ _ ha hb
      refine ⟨ε, hε0, fun e he => ?_⟩
      have hee : e = e0 := Finset.card_le_one.1 hcross e
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩) e0
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, he0⟩)
      rw [hee]
      exact hε1
    · exact ⟨1, by decide, fun e he => absurd ⟨e, he⟩ hex⟩
  obtain ⟨ε, hε0, hε1⟩ := hε
  let f2 : E → ZMod 2 := fun e => if t e ∈ S2 ∨ h e ∈ S2 then a2 e else b2 e
  let f3 : E → ZMod 3 := fun e => if t e ∈ S2 ∨ h e ∈ S2 then a3 e else ε * b3 e
  have hcr : ∀ v e, v ∈ S1 → (t e = v ∨ h e = v) → (t e ∈ S2 ∨ h e ∈ S2) →
      (t e ∈ S1 ∧ h e ∈ S2) ∨ (t e ∈ S2 ∧ h e ∈ S1) := by
    intro v e hv he hc
    rcases he with he | he
    · have ht : t e ∈ S1 := by
        rw [he]
        exact hv
      exact Or.inl ⟨ht, hc.resolve_left (hdisj _ ht)⟩
    · have hh : h e ∈ S1 := by
        rw [he]
        exact hv
      exact Or.inr ⟨hc.resolve_right (hdisj _ hh), hh⟩
  have hin2 : ∀ v e, v ∈ S2 → (t e = v ∨ h e = v) → (t e ∈ S2 ∨ h e ∈ S2) := by
    intro v e hv he
    rcases he with he | he
    · left
      rw [he]
      exact hv
    · right
      rw [he]
      exact hv
  have hf2 : ∀ v, v ≠ u → net t h f2 v = 0 := by
    intro v hvu
    rcases hcov v with h0 | hv | hv
    · exact absurd h0 hvu
    · rw [net_congr t h f2 b2 v, ← net_map t h q2 b2 v (fun x => h22 x v (hdisj v hv) hvu)]
      · exact bn2 (q2 v)
      · intro e he
        simp only [f2]
        by_cases hc : t e ∈ S2 ∨ h e ∈ S2
        · rw [if_pos hc, (hca e (hcr v e hv he hc)).1, (hca e (hcr v e hv he hc)).2]
        · rw [if_neg hc]
    · have hv1 : v ∉ S1 := fun h' => hdisj v h' hv
      rw [net_congr t h f2 a2 v, ← net_map t h q1 a2 v (fun x => h12 x v hv1 hvu)]
      · exact an2 (q1 v)
      · intro e he
        simp only [f2]
        rw [if_pos (hin2 v e hv he)]
  have hf3 : ∀ v, v ≠ u → net t h f3 v = 0 := by
    intro v hvu
    rcases hcov v with h0 | hv | hv
    · exact absurd h0 hvu
    · rw [net_congr t h f3 (fun e => ε * b3 e) v, net_mul_left,
        ← net_map t h q2 b3 v (fun x => h22 x v (hdisj v hv) hvu), bn3 (q2 v), mul_zero]
      intro e he
      simp only [f3]
      by_cases hc : t e ∈ S2 ∨ h e ∈ S2
      · rw [if_pos hc]
        exact hε1 e (hcr v e hv he hc)
      · rw [if_neg hc]
    · have hv1 : v ∉ S1 := fun h' => hdisj v h' hv
      rw [net_congr t h f3 a3 v, ← net_map t h q1 a3 v (fun x => h12 x v hv1 hvu)]
      · exact an3 (q1 v)
      · intro e he
        simp only [f3]
        rw [if_pos (hin2 v e hv he)]
  refine ⟨f2, f3, fun v => ?_, fun v => ?_, fun e => ?_, fun e hne he => ?_⟩
  · by_cases hvu : v = u
    · rw [hvu]
      exact net_last t h f2 u hf2
    · exact hf2 v hvu
  · by_cases hvu : v = u
    · rw [hvu]
      exact net_last t h f3 u hf3
    · exact hf3 v hvu
  · simp only [f2, f3]
    by_cases hc : t e ∈ S2 ∨ h e ∈ S2
    · rw [if_pos hc, if_pos hc]
      exact anz e
    · rw [if_neg hc, if_neg hc]
      rcases bnz e with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (z3_mul _ _ hε0 h1)
  · simp only [f2]
    rcases he with he | he
    · have hh : h e ≠ u := fun h' => hne (he.trans h'.symm)
      rcases hcov (h e) with h0 | hv | hv
      · exact absurd h0 hh
      · have hc : ¬ (t e ∈ S2 ∨ h e ∈ S2) :=
          fun h' => h'.elim (fun h4 => hu2 (he ▸ h4)) (hdisj _ hv)
        rw [if_neg hc]
        exact hKb e (Or.inl ⟨Or.inr he, fun h' => h'.elim (hdisj _ hv) hh⟩)
      · rw [if_pos (Or.inr hv)]
        exact hKa e (Or.inl ⟨Or.inr he, fun h' => h'.elim (fun h4 => hdisj _ h4 hv) hh⟩)
    · have ht : t e ≠ u := fun h' => hne (h'.trans he.symm)
      rcases hcov (t e) with h0 | hv | hv
      · exact absurd h0 ht
      · have hc : ¬ (t e ∈ S2 ∨ h e ∈ S2) :=
          fun h' => h'.elim (hdisj _ hv) (fun h4 => hu2 (he ▸ h4))
        rw [if_neg hc]
        exact hKb e (Or.inr ⟨fun h' => h'.elim (hdisj _ hv) ht, Or.inr he⟩)
      · rw [if_pos (Or.inl hv)]
        exact hKa e (Or.inr ⟨fun h' => h'.elim (fun h4 => hdisj _ h4 hv) ht, Or.inr he⟩)

/-- Contraction of the set `W` onto the vertex `u` outside it. -/
def ctr [DecidableEq V] (W : Finset V) (u : V) (hu : u ∉ W) (v : V) : {v // v ∉ W} :=
  if hv : v ∈ W then ⟨u, hu⟩ else ⟨v, hv⟩

lemma ctr_u [DecidableEq V] (W : Finset V) (u : V) (hu : u ∉ W) (x : V) :
    ctr W u hu x = ctr W u hu u ↔ x ∈ W ∨ x = u := by
  unfold ctr
  rw [dif_neg hu]
  by_cases hx : x ∈ W
  · rw [dif_pos hx]
    simp [hx]
  · rw [dif_neg hx]
    simp [hx, Subtype.ext_iff]

lemma ctr_v [DecidableEq V] (W : Finset V) (u : V) (hu : u ∉ W) (x v : V) (hv : v ∉ W)
    (hvu : v ≠ u) : ctr W u hu x = ctr W u hu v ↔ x = v := by
  unfold ctr
  rw [dif_neg hv]
  by_cases hx : x ∈ W
  · rw [dif_pos hx]
    have hxv : x ≠ v := fun h' => hv (h' ▸ hx)
    simp [Subtype.ext_iff, hxv, Ne.symm hvu]
  · rw [dif_neg hx]
    simp [Subtype.ext_iff]

/-- Identifying vertices creates no one-edge cut. -/
lemma bridgeless_map [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq V'] (t h : E → V)
    (q : V → V') (hb : Bridgeless t h) : Bridgeless (fun e => q (t e)) (fun e => q (h e)) := by
  intro S'
  have key : (univ.filter (fun e => (q (t e) ∈ S' ∧ q (h e) ∉ S') ∨
      (q (t e) ∉ S' ∧ q (h e) ∈ S'))) =
      (univ.filter (fun e => (t e ∈ univ.filter (fun v => q v ∈ S') ∧
        h e ∉ univ.filter (fun v => q v ∈ S')) ∨
        (t e ∉ univ.filter (fun v => q v ∈ S') ∧ h e ∈ univ.filter (fun v => q v ∈ S')))) := by
    ext e
    simp
  rw [key]
  exact hb _

/-- The induction step at a vertex `u` that has a non-loop edge. -/
lemma main_case [Fintype V] [Fintype E] [DecidableEq V] (t h : E → V) (u : V)
    (IH : ∀ (V' : Type) [Fintype V'] [DecidableEq V'], Fintype.card V' < Fintype.card V →
      ∀ (t' h' : E → V') (u' : V'), Bridgeless t' h' → Good t' h' u')
    (hb : Bridgeless t h) (e0 : E) (hne : t e0 ≠ h e0) (hat : t e0 = u ∨ h e0 = u) :
    Good t h u := by
  classical
  let C : Finset E := univ.filter (fun e => (t e ∈ ({u} : Finset V) ∧ h e ∉ ({u} : Finset V)) ∨
    (t e ∉ ({u} : Finset V) ∧ h e ∈ ({u} : Finset V)))
  have hC1 : C.card ≠ 1 := hb {u}
  have hcut : ∀ e, e ∈ C ↔ (t e = u ∧ h e ≠ u) ∨ (t e ≠ u ∧ h e = u) := by
    intro e
    simp [C]
  have he0 : e0 ∈ C := by
    rw [hcut]
    rcases hat with h1 | h1
    · exact Or.inl ⟨h1, fun h2 => hne (h1.trans h2.symm)⟩
    · exact Or.inr ⟨fun h2 => hne (h2.trans h1.symm), h1⟩
  have hcard : 1 < C.card := by
    have h2 : 0 < C.card := Finset.card_pos.2 ⟨e0, he0⟩
    omega
  obtain ⟨e1, he1, e2, he2, he12⟩ := Finset.one_lt_card.1 hcard
  rw [hcut] at he1 he2
  have hend : ∀ e, ((t e = u ∧ h e ≠ u) ∨ (t e ≠ u ∧ h e = u)) →
      ∃ a, a ≠ u ∧ ((t e = u ∧ h e = a) ∨ (h e = u ∧ t e = a)) := by
    intro e he
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h e, h2, Or.inl ⟨h1, rfl⟩⟩
    · exact ⟨t e, h1, Or.inr ⟨h2, rfl⟩⟩
  obtain ⟨a, hau, ha⟩ := hend e1 he1
  obtain ⟨b, hbu, hb'⟩ := hend e2 he2
  by_cases hsplit : ∃ S : Finset V, u ∉ S ∧ a ∈ S ∧ b ∉ S ∧
      (univ.filter (fun e => t e ≠ u ∧ h e ≠ u ∧
        ((t e ∈ S ∧ h e ∉ S) ∨ (t e ∉ S ∧ h e ∈ S)))).card ≤ 1
  · obtain ⟨S, huS, haS, hbS, hS⟩ := hsplit
    let S2 : Finset V := univ.filter (fun v => v ∉ S ∧ v ≠ u)
    have hm2 : ∀ v, v ∈ S2 ↔ v ∉ S ∧ v ≠ u := by
      intro v
      simp [S2]
    have hu2 : u ∉ S2 := fun h' => ((hm2 u).1 h').2 rfl
    have hbS2 : b ∈ S2 := (hm2 b).2 ⟨hbS, hbu⟩
    have c1 : Fintype.card {v // v ∉ S} < Fintype.card V :=
      Fintype.card_subtype_lt (x := a) (fun h' => h' haS)
    have c2 : Fintype.card {v // v ∉ S2} < Fintype.card V :=
      Fintype.card_subtype_lt (x := b) (fun h' => h' hbS2)
    refine caseI t h u S S2 huS hu2 (fun v hv hv2 => ((hm2 v).1 hv2).1 hv) (fun v => ?_)
      (ctr S u huS) (ctr S2 u hu2) (ctr_u S u huS) (fun x v hv hvu => ctr_v S u huS x v hv hvu)
      (ctr_u S2 u hu2) (fun x v hv hvu => ctr_v S2 u hu2 x v hv hvu) ?_
      (IH _ c1 _ _ _ (bridgeless_map t h _ hb)) (IH _ c2 _ _ _ (bridgeless_map t h _ hb))
    · by_cases hvu : v = u
      · exact Or.inl hvu
      · by_cases hvS : v ∈ S
        · exact Or.inr (Or.inl hvS)
        · exact Or.inr (Or.inr ((hm2 v).2 ⟨hvS, hvu⟩))
    · refine le_trans (Finset.card_le_card ?_) hS
      intro e he
      rw [Finset.mem_filter] at he ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases he.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h3 := (hm2 _).1 h2
        exact ⟨fun h' => huS (h' ▸ h1), h3.2, Or.inl ⟨h1, h3.1⟩⟩
      · have h3 := (hm2 _).1 h1
        exact ⟨h3.2, fun h' => huS (h' ▸ h2), Or.inr ⟨h3.1, h2⟩⟩
  · have hns : ∀ S : Finset V, u ∉ S → a ∈ S → b ∉ S →
        1 < (univ.filter (fun e => t e ≠ u ∧ h e ≠ u ∧
          ((t e ∈ S ∧ h e ∉ S) ∨ (t e ∉ S ∧ h e ∈ S)))).card := by
      intro S h1 h2 h3
      by_contra h4
      exact hsplit ⟨S, h1, h2, h3, by omega⟩
    obtain ⟨g, hg, hgn⟩ := two_flow t h u a b hau hbu hns
    obtain ⟨W, F, huW, haW, hbW, hFn, hFs, hconn⟩ := component t h u a b hau g hg hgn
    have c1 : Fintype.card {v // v ∉ W} < Fintype.card V :=
      Fintype.card_subtype_lt (x := a) (fun h' => h' haW)
    have hw1 : (t e1 = u ∧ h e1 ∈ W) ∨ (h e1 = u ∧ t e1 ∈ W) := by
      rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, by rw [h2]; exact haW⟩
      · exact Or.inr ⟨h1, by rw [h2]; exact haW⟩
    have hw2 : (t e2 = u ∧ h e2 ∈ W) ∨ (h e2 = u ∧ t e2 ∈ W) := by
      rcases hb' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, by rw [h2]; exact hbW⟩
      · exact Or.inr ⟨h1, by rw [h2]; exact hbW⟩
    exact caseII t h u W huW (ctr W u huW) (ctr_u W u huW)
      (fun x v hv hvu => ctr_v W u huW x v hv hvu) F hFn hFs a hconn e1 e2 he12 hw1 hw2
      (IH _ c1 _ _ _ (bridgeless_map t h _ hb))

/-- Seymour's theorem in the form of DeVos and Nurse: a bridgeless multigraph has a nowhere-zero
flow with values in `ZMod 2 × ZMod 3` whose first part vanishes at a prescribed vertex. -/
theorem seymour_mod [Fintype E] : ∀ n : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V],
    Fintype.card V = n → ∀ (t h : E → V) (u : V), Bridgeless t h → Good t h u := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ hn t h u hb
    have IH : ∀ (V' : Type) [Fintype V'] [DecidableEq V'], Fintype.card V' < Fintype.card V →
        ∀ (t' h' : E → V') (u' : V'), Bridgeless t' h' → Good t' h' u' := by
      intro V' _ _ hlt t' h' u' hb'
      exact ih (Fintype.card V') (by omega) V' rfl t' h' u' hb'
    by_cases hex : ∃ e, t e ≠ h e ∧ (t e = u ∨ h e = u)
    · obtain ⟨e0, h1, h2⟩ := hex
      exact main_case t h u IH hb e0 h1 h2
    · by_cases hex2 : ∃ e, t e ≠ h e
      · obtain ⟨e0, h1⟩ := hex2
        obtain ⟨f2, f3, n2, n3, nz, _⟩ := main_case t h (t e0) IH hb e0 h1 (Or.inl rfl)
        exact ⟨f2, f3, n2, n3, nz, fun e he1 he2 => absurd ⟨e, he1, he2⟩ hex⟩
      · have hl : ∀ e, t e = h e := by
          intro e
          by_contra h'
          exact hex2 ⟨e, h'⟩
        exact ⟨fun _ => 0, fun _ => 1, fun v => net_loops t h _ v hl,
          fun v => net_loops t h _ v hl, fun e => Or.inr z3_one,
          fun e he => absurd (hl e) he⟩

lemma z_vals (x : ZMod 2) (y : ZMod 3) (hxy : x ≠ 0 ∨ y ≠ 0) :
    3 * (x.val : ℤ) - 2 * (y.val : ℤ) ≠ 0 ∧ -6 < 3 * (x.val : ℤ) - 2 * (y.val : ℤ) ∧
      3 * (x.val : ℤ) - 2 * (y.val : ℤ) < 6 := by
  revert x y
  decide

lemma z_cast2 (x : ZMod 2) (y : ZMod 3) :
    ((3 * (x.val : ℤ) - 2 * (y.val : ℤ) : ℤ) : ZMod 2) = x := by
  revert x y
  decide

lemma z_cast3 (x : ZMod 2) (y : ZMod 3) :
    ((3 * (x.val : ℤ) - 2 * (y.val : ℤ) : ℤ) : ZMod 3) = y := by
  revert x y
  decide

/-- Seymour's 6-flow theorem for directed multigraphs given by `t h : E → V`. -/
theorem seymour_int [Fintype V] [Fintype E] [DecidableEq V] (t h : E → V)
    (hb : Bridgeless t h) :
    ∃ g : E → ℤ, (∀ e, g e ≠ 0 ∧ -6 < g e ∧ g e < 6) ∧ ∀ v, net t h g v = 0 := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨u⟩⟩
  · have hE : IsEmpty E := ⟨fun e => hV.elim (t e)⟩
    exact ⟨fun _ => 1, fun e => hE.elim e, fun v => hV.elim v⟩
  · obtain ⟨f2, f3, n2, n3, nz, _⟩ := seymour_mod (Fintype.card V) V rfl t h u hb
    have hadm : TAdm t h (fun e => 3 * ((f2 e).val : ℤ) - 2 * ((f3 e).val : ℤ)) := by
      refine ⟨fun e => z_vals _ _ (nz e), fun v => ?_⟩
      have h2 : ((2 : ℕ) : ℤ) ∣
          net t h (fun e => 3 * ((f2 e).val : ℤ) - 2 * ((f3 e).val : ℤ)) v := by
        have hc : (Int.castRingHom (ZMod 2))
            (net t h (fun e => 3 * ((f2 e).val : ℤ) - 2 * ((f3 e).val : ℤ)) v) = 0 := by
          have hfun : (fun e => (Int.castRingHom (ZMod 2))
              (3 * ((f2 e).val : ℤ) - 2 * ((f3 e).val : ℤ))) = f2 := by
            funext e
            exact z_cast2 _ _
          rw [← net_hom, hfun]
          exact n2 v
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 hc
      have h3 : ((3 : ℕ) : ℤ) ∣
          net t h (fun e => 3 * ((f2 e).val : ℤ) - 2 * ((f3 e).val : ℤ)) v := by
        have hc : (Int.castRingHom (ZMod 3))
            (net t h (fun e => 3 * ((f2 e).val : ℤ) - 2 * ((f3 e).val : ℤ)) v) = 0 := by
          have hfun : (fun e => (Int.castRingHom (ZMod 3))
              (3 * ((f2 e).val : ℤ) - 2 * ((f3 e).val : ℤ))) = f3 := by
            funext e
            exact z_cast3 _ _
          rw [← net_hom, hfun]
          exact n3 v
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 hc
      push_cast at h2 h3
      omega
    obtain ⟨g', hg', hK⟩ := tutte t h _ _ hadm rfl
    refine ⟨g', hg'.1, fun v => ?_⟩
    unfold TK at hK
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => abs_nonneg _)).1 hK v
      (Finset.mem_univ v)
    exact abs_eq_zero.1 hz

/-- A directed multigraph with a nowhere-zero integer flow has no one-edge cut. -/
lemma bridgeless_of_flow [Fintype E] [DecidableEq V] (t h : E → V) (ψ : E → ℤ)
    (hnz : ∀ e, ψ e ≠ 0) (hn : ∀ v, net t h ψ v = 0) : Bridgeless t h := by
  intro S hS
  obtain ⟨e0, he0⟩ := Finset.card_eq_one.1 hS
  have h1 : ∑ v ∈ S, net t h ψ v = 0 := Finset.sum_eq_zero (fun v _ => hn v)
  rw [sum_net_set, Finset.sum_eq_single e0] at h1
  · have hm : e0 ∈ univ.filter (fun e => (t e ∈ S ∧ h e ∉ S) ∨ (t e ∉ S ∧ h e ∈ S)) := by
      rw [he0]
      exact Finset.mem_singleton_self e0
    rw [Finset.mem_filter] at hm
    rcases hm.2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [if_pos h2, if_neg h3] at h1
      exact hnz e0 (by simpa using h1)
    · rw [if_neg h2, if_pos h3] at h1
      exact hnz e0 (by simpa using h1)
  · intro e _ hne
    have hm : e ∉ univ.filter (fun e => (t e ∈ S ∧ h e ∉ S) ∨ (t e ∉ S ∧ h e ∈ S)) := by
      rw [he0]
      simpa using hne
    rw [Finset.mem_filter] at hm
    by_cases h2 : t e ∈ S <;> by_cases h3 : h e ∈ S
    · simp [h2, h3]
    · exact absurd ⟨Finset.mem_univ e, Or.inl ⟨h2, h3⟩⟩ hm
    · exact absurd ⟨Finset.mem_univ e, Or.inr ⟨h2, h3⟩⟩ hm
    · simp [h2, h3]
  · intro h'
    exact absurd (Finset.mem_univ e0) h'

open OMA.S_opg_bouchets_6_flow_conjecture

lemma sgn_src (a b c d : Bool) (hx : xor a c ≠ xor b d) :
    sgn a = -((if c then (-1 : ℤ) else 1) * sgn (xor b d)) := by
  revert hx
  cases a <;> cases b <;> cases c <;> cases d <;> decide

lemma sgn_tgt (b d : Bool) : sgn b = (if d then (-1 : ℤ) else 1) * sgn (xor b d) := by
  cases b <;> cases d <;> decide

lemma sgn_sq (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> decide

lemma sgn_ne (b : Bool) : sgn b ≠ 0 := by
  cases b <;> decide

lemma sgn_abs (b : Bool) (x : ℤ) : |sgn b * x| = |x| := by
  cases b <;> simp [sgn]

/-- With a switching `s` that makes every edge ordinary, the conservation law of the statement
file at `v` is, up to sign, directed conservation for `sgn * φ` on `(src, tgt)`. -/
lemma bridge_sum [Fintype E] [DecidableEq V] (src tgt : E → V) (inSrc inTgt : E → Bool)
    (s : V → Bool) (hs : ∀ e, xor (inSrc e) (s (src e)) ≠ xor (inTgt e) (s (tgt e)))
    (φ : E → ℤ) (v : V) :
    (∑ e ∈ Finset.univ.filter (fun e => src e = v), sgn (inSrc e) * φ e) +
      (∑ e ∈ Finset.univ.filter (fun e => tgt e = v), sgn (inTgt e) * φ e) =
    -((if s v then (-1 : ℤ) else 1) *
      net src tgt (fun e => sgn (xor (inTgt e) (s (tgt e))) * φ e) v) := by
  unfold net
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [sgn_src (inSrc e) (inTgt e) (s (src e)) (s (tgt e)) (hs e),
    sgn_tgt (inTgt e) (s (tgt e))]
  by_cases h1 : src e = v <;> by_cases h2 : tgt e = v
  · simp only [h1, h2, if_true]
    ring
  · simp only [h1, h2, if_true, if_false]
    ring
  · simp only [h1, h2, if_true, if_false]
    ring
  · simp only [h1, h2, if_false]
    ring

end OMA.Flow6

open OMA.Flow6 OMA.S_opg_bouchets_6_flow_conjecture in
theorem OMA.solution : OMA.R_opg_bouchets_6_flow_conjecture_R2.H1 := by
  intro V E _ _ _ src tgt inSrc inTgt ⟨s, hs⟩ ⟨k, φ, hφ⟩
  unfold IsNowhereZeroFlow at hφ
  obtain ⟨hφ1, hφ2⟩ := hφ
  have hε : ∀ v, (if s v then (-1 : ℤ) else 1) ≠ 0 := by
    intro v
    split_ifs <;> norm_num
  have hb : Bridgeless src tgt := by
    apply bridgeless_of_flow src tgt (fun e => sgn (xor (inTgt e) (s (tgt e))) * φ e)
    · intro e
      exact mul_ne_zero (sgn_ne _) (hφ1 e).1
    · intro v
      have h1 := bridge_sum src tgt inSrc inTgt s hs φ v
      rw [hφ2 v] at h1
      exact (mul_eq_zero.1 (neg_eq_zero.1 h1.symm)).resolve_left (hε v)
  obtain ⟨g, hg1, hg2⟩ := seymour_int src tgt hb
  refine ⟨fun e => sgn (xor (inTgt e) (s (tgt e))) * g e, ?_⟩
  unfold IsNowhereZeroFlow
  refine ⟨fun e => ⟨mul_ne_zero (sgn_ne _) (hg1 e).1, ?_⟩, fun v => ?_⟩
  · rw [sgn_abs, abs_lt]
    have := hg1 e
    push_cast
    constructor <;> omega
  · rw [bridge_sum src tgt inSrc inTgt s hs _ v]
    have hfun : (fun e => sgn (xor (inTgt e) (s (tgt e))) *
        (sgn (xor (inTgt e) (s (tgt e))) * g e)) = g := by
      funext e
      rw [← mul_assoc, sgn_sq, one_mul]
    rw [hfun, hg2 v]
    simp
