import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R2_H2_R1
import Mathlib.Combinatorics.Additive.CauchyDavenport

/-!
For a prime-order Cayley digraph, Cauchy–Davenport gives a short cycle. A
translation of that cycle survives in a host whose Cayley template loses only
a bounded number of arcs for each step. Each cycle edge rules out at most
that many translations, independently of how the missing arcs are distributed.

Hamidoune proved the conjectured bound for all Cayley digraphs. See Nathanson,
*The Caccetta-Häggkvist conjecture and additive number theory*,
https://arxiv.org/abs/math/0603469, Theorem 7. The earlier LTS reduction
`opg-caccetta-haggkvist-conjecture.R1` treats vertex deletions in transitive
templates. Here the deletions are arcs, with the budget counted per step.
-/

namespace OMA.R_opg_caccetta_haggkvist_conjecture_R2_H2_R1_H2_R2

open OMA.S_opg_caccetta_haggkvist_conjecture
open scoped Pointwise

private theorem cycle_of_closed_walk {V : Type} (G : Digraph V) (hloop : ∀ v, ¬ G.Adj v v)
    (n : ℕ) (hn : 0 < n) (w : ℕ → V) (hw : w 0 = w n)
    (hstep : ∀ i < n, G.Adj (w i) (w (i + 1))) :
    ∃ k ≤ n, HasDirectedCycleOfLength G k := by
  classical
  let Good (j : ℕ) := 0 < j ∧ ∃ f : ℕ → V, f 0 = f j ∧ ∀ i < j, G.Adj (f i) (f (i + 1))
  have hex : ∃ j, Good j := ⟨n, hn, w, hw, hstep⟩
  let k := Nat.find hex
  obtain ⟨hk, f, hf, he⟩ : Good k := Nat.find_spec hex
  have hk2 : 2 ≤ k := by
    by_contra h
    have h1 : k = 1 := by omega
    have hend : f (0 + 1) = f 0 := by simpa only [h1, zero_add] using hf.symm
    have h := he 0 hk
    rw [hend] at h
    exact hloop _ h
  have noRepeat (i j : ℕ) (hij : i < j) (hj : j < k) (h : f i = f j) : False := by
    have shorter : Good (j - i) := by
      refine ⟨Nat.sub_pos_of_lt hij, fun s => f (i + s), ?_, ?_⟩
      · have hend : i + (j - i) = j := by omega
        change f (i + 0) = f (i + (j - i))
        rw [Nat.add_zero, hend]
        exact h
      · intro t ht
        have hlt : i + t < k := by omega
        simpa only [Nat.add_assoc] using he (i + t) hlt
    have hmin : k ≤ j - i := Nat.find_min' hex shorter
    omega
  refine ⟨k, Nat.find_min' hex (show Good n from ⟨hn, w, hw, hstep⟩), hk2,
    fun i => f i.val, ?_, ?_⟩
  · intro i j h
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hh | hh
    · exact noRepeat _ _ hh j.isLt h
    · exact noRepeat _ _ hh i.isLt h.symm
  · intro i
    letI := i.neZero
    have next : (finRotate k i).val = (i.val + 1) % k := by
      rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    change G.Adj (f i.val) (f (finRotate k i).val)
    rw [next]
    by_cases h : i.val + 1 < k
    · rw [Nat.mod_eq_of_lt h]
      exact he i.val i.isLt
    · have hlast : i.val + 1 = k := by have := i.isLt; omega
      rw [hlast, Nat.mod_self, hf]
      simpa only [hlast] using he i.val i.isLt

private theorem cycle_of_prime_steps (p : ℕ) (hp : p.Prime) (S : Finset (ZMod p))
    (hs0 : 0 ∉ S) (K : ℕ) (hpK : p ≤ K * S.card) :
    ∃ k ≤ K, 2 ≤ k ∧ ∃ c : Fin k → ZMod p,
      Function.Injective c ∧ ∀ i, c (finRotate k i) - c i ∈ S := by
  classical
  letI : NeZero p := ⟨hp.ne_zero⟩
  let r := S.card
  have hr : 0 < r := by
    by_contra h
    have h0 : S.card = 0 := by
      change ¬ (0 < S.card) at h
      omega
    rw [h0, mul_zero] at hpK
    exact hp.pos.not_ge hpK
  have hKmul : p ≤ K * r := hpK
  have hKpos : 0 < K := by
    by_contra h
    have h0 : K = 0 := by omega
    rw [h0, zero_mul] at hpK
    exact hp.pos.not_ge hpK
  let B := insert 0 S
  have hB0 : 0 ∈ B := Finset.mem_insert_self _ _
  have hBcard : B.card = r + 1 := by rw [Finset.card_insert_of_notMem hs0]
  let R : ℕ → Finset (ZMod p) := Nat.rec {0} (fun _ T => T + B)
  have hRstep (j : ℕ) : R (j + 1) = R j + B := rfl
  have hR0 (j : ℕ) : 0 ∈ R j := by
    induction j with
    | zero => exact Finset.mem_singleton_self 0
    | succ j ih =>
        rw [hRstep]
        exact Finset.mem_add.mpr ⟨0, ih, 0, hB0, by simp⟩
  have hRcard (j : ℕ) : min p (j * r + 1) ≤ (R j).card := by
    induction j with
    | zero => simpa [R] using min_le_right p 1
    | succ j ih =>
        have hg := ZMod.cauchy_davenport hp ⟨0, hR0 j⟩ ⟨0, hB0⟩
        rw [hRstep]
        refine le_trans ?_ hg
        rw [hBcard, Nat.succ_mul]
        by_cases h : j * r + 1 ≤ p
        · have hlo : j * r + 1 ≤ (R j).card := by simpa only [min_eq_right h] using ih
          exact min_le_min_left _ (by omega)
        · have hlo : p ≤ (R j).card := by
            simpa only [min_eq_left (le_of_lt (lt_of_not_ge h))] using ih
          exact (min_le_left _ _).trans (le_min le_rfl (by omega))
  have hwalk (j : ℕ) (y : ZMod p) (hy : y ∈ R j) :
      ∃ (l : ℕ), l ≤ j ∧ ∃ f : ℕ → ZMod p, f 0 = 0 ∧ f l = y ∧
        ∀ i < l, f (i + 1) - f i ∈ S := by
    induction j generalizing y with
    | zero =>
        have heq : y = 0 := Finset.mem_singleton.mp hy
        exact ⟨0, le_rfl, fun _ => 0, rfl, heq.symm, fun i h => (Nat.not_lt_zero i h).elim⟩
    | succ j ih =>
        rw [hRstep] at hy
        obtain ⟨x, hx, b, hb, rfl⟩ := Finset.mem_add.mp hy
        obtain ⟨l, hl, f, hf0, hfl, hfe⟩ := ih x hx
        by_cases hb0 : b = 0
        · exact ⟨l, hl.trans (Nat.le_succ j), f, hf0, by simpa only [hb0, add_zero] using hfl, hfe⟩
        have hbS := (Finset.mem_insert.mp hb).resolve_left hb0
        let g (i : ℕ) := if i ≤ l then f i else x + b
        have hlast : ¬ l + 1 ≤ l := by omega
        refine ⟨l + 1, Nat.succ_le_succ hl, g, by simp [g, hf0], by simp [g, hlast], ?_⟩
        intro i hi
        by_cases hil : i < l
        · have hnext : i + 1 ≤ l := by omega
          simpa only [g, if_pos hil.le, if_pos hnext] using hfe i hil
        · have heq : i = l := by omega
          subst i
          simpa [g, hlast, hfl, add_comm x b] using hbS
  let j := K - 1
  have hj : j + 1 = K := by dsimp [j]; omega
  have hRlarge : p < (R j).card + r := by
    have h := hRcard j
    rw [← hj, Nat.succ_mul] at hKmul
    by_cases hc : j * r + 1 ≤ p
    · rw [min_eq_right hc] at h
      omega
    · rw [min_eq_left (le_of_lt (lt_of_not_ge hc))] at h
      omega
  obtain ⟨y, hy, hn⟩ : ∃ y ∈ R j, -y ∈ S := by
    by_contra! h
    have hd' : Disjoint (R j) (-S) := Finset.disjoint_left.mpr fun z hz hz' =>
      h z hz (Finset.mem_neg'.mp hz')
    have hc := Finset.card_le_univ (R j ∪ -S)
    rw [Finset.card_union_of_disjoint hd', Finset.card_neg, ZMod.card] at hc
    exact (not_le_of_gt hRlarge) hc
  obtain ⟨l, hl, f, hf0, hfl, hfe⟩ := hwalk j y hy
  let w (i : ℕ) := if i ≤ l then f i else 0
  let D : Digraph (ZMod p) := ⟨fun x z => z - x ∈ S⟩
  have hloop (v : ZMod p) : ¬ D.Adj v v := by
    change ¬ v - v ∈ S
    simpa only [sub_self] using hs0
  have hlast : ¬ l + 1 ≤ l := by omega
  have hw : w 0 = w (l + 1) := by simp [w, hf0, hlast]
  have hstep (i : ℕ) (hi : i < l + 1) : D.Adj (w i) (w (i + 1)) := by
    change w (i + 1) - w i ∈ S
    by_cases hil : i < l
    · have hnext : i + 1 ≤ l := by omega
      simpa only [w, if_pos hil.le, if_pos hnext] using hfe i hil
    · have heq : i = l := by omega
      subst i
      simpa [w, hlast, hfl] using hn
  obtain ⟨k, hk, hcycle⟩ := cycle_of_closed_walk D hloop (l + 1) (by omega) w hw hstep
  have hlK : l + 1 ≤ K := by
    rw [← hj]
    exact Nat.succ_le_succ hl
  exact ⟨k, hk.trans hlK, hcycle⟩

private theorem cycle_of_sparse_arc_deletions {V : Type} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] (r : ℕ) (hr : 0 < r) (p : ℕ) (hp : p.Prime)
    (e : ZMod p ↪ V) (S : Finset (ZMod p)) (d : ℕ) (hS0 : 0 ∉ S) (hSr : r ≤ S.card)
    (hbudget : d * ⌈(p : ℚ) / r⌉₊ < p)
    (hmissing : letI : NeZero p := ⟨hp.ne_zero⟩
      ∀ s ∈ S, (Finset.univ.filter (fun x : ZMod p => ¬ G.Adj (e x) (e (x + s)))).card ≤ d) :
    ∃ k, k ≤ ⌈(Fintype.card V : ℚ) / r⌉₊ ∧ HasDirectedCycleOfLength G k := by
  classical
  letI : NeZero p := ⟨hp.ne_zero⟩
  let K := ⌈(p : ℚ) / r⌉₊
  have hrq : (0 : ℚ) < r := by exact_mod_cast hr
  have hpK : p ≤ K * r := by
    have hq : (p : ℚ) / r ≤ (K : ℚ) := Nat.le_ceil _
    exact_mod_cast (div_le_iff₀ hrq).mp hq
  obtain ⟨k, hk, htwo, c, hc, hsteps⟩ :=
    cycle_of_prime_steps p hp S hS0 K (hpK.trans (Nat.mul_le_mul_left K hSr))
  let missing (i : Fin k) := Finset.univ.filter (fun t : ZMod p =>
    ¬ G.Adj (e (t + c i)) (e (t + c (finRotate k i))))
  have hcard (i : Fin k) : (missing i).card ≤ d := by
    let s := c (finRotate k i) - c i
    have hs : s ∈ S := hsteps i
    have heq (t : ZMod p) : t + c i + s = t + c (finRotate k i) := by
      dsimp [s]
      abel
    have hcount : (missing i).card =
        (Finset.univ.filter (fun x : ZMod p => ¬ G.Adj (e x) (e (x + s)))).card := by
      apply Finset.card_equiv (Equiv.addRight (c i))
      intro t
      change t ∈ missing i ↔ t + c i ∈
        Finset.univ.filter (fun x : ZMod p => ¬ G.Adj (e x) (e (x + s)))
      simp only [missing, Finset.mem_filter, Finset.mem_univ, true_and, heq]
    exact hcount.le.trans (hmissing s hs)
  let bad := (Finset.univ : Finset (Fin k)).biUnion missing
  have hbad : bad.card ≤ k * d := by
    simpa [bad] using Finset.card_biUnion_le_card_mul (Finset.univ : Finset (Fin k))
      missing d (fun i _ => hcard i)
  have hlt : bad.card < p := by
    exact lt_of_le_of_lt (hbad.trans (Nat.mul_le_mul_right d hk))
      (by simpa only [K, Nat.mul_comm] using hbudget)
  obtain ⟨t, ht⟩ : ∃ t : ZMod p, t ∉ bad := by
    by_contra! h
    have hu : bad = Finset.univ := by
      ext x
      exact ⟨fun _ => Finset.mem_univ x, fun _ => h x⟩
    rw [hu, Finset.card_univ, ZMod.card] at hlt
    exact (lt_irrefl p) hlt
  have hSize : p ≤ Fintype.card V :=
    (ZMod.card p).symm.le.trans (Fintype.card_le_of_injective e e.injective)
  have hceil : K ≤ ⌈(Fintype.card V : ℚ) / r⌉₊ :=
    Nat.ceil_mono (div_le_div_of_nonneg_right (by exact_mod_cast hSize) hrq.le)
  refine ⟨k, hk.trans hceil, htwo, fun i => e (t + c i), ?_, ?_⟩
  · intro i j h
    exact hc (add_left_cancel (e.injective h))
  · intro i
    by_contra h
    exact ht (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)

-- Prime-order hosts without a prime Cayley template meeting the arc budget.
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (r : ℕ),
    3 ≤ r → (∀ u v, G.Adj u v → ¬ G.Adj v u) →
    (∀ u v, Relation.ReflTransGen G.Adj u v) →
    (∀ v, outdegree G v = r) → 2 * r < Fintype.card V →
    (Fintype.card V).Prime →
    (¬ ∃ (p : ℕ) (hp : p.Prime) (e : ZMod p ↪ V) (S : Finset (ZMod p)) (d : ℕ),
      letI : NeZero p := ⟨hp.ne_zero⟩
      0 ∉ S ∧ r ≤ S.card ∧ d * ⌈(p : ℚ) / r⌉₊ < p ∧
        ∀ s ∈ S, (Finset.univ.filter (fun x : ZMod p => ¬ G.Adj (e x) (e (x + s)))).card ≤ d) →
    ∃ k, k ≤ ⌈(Fintype.card V : ℚ) / r⌉₊ ∧ HasDirectedCycleOfLength G k

-- Nonprime-order hosts without such a template.
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (r : ℕ),
    3 ≤ r → (∀ u v, G.Adj u v → ¬ G.Adj v u) →
    (∀ u v, Relation.ReflTransGen G.Adj u v) →
    (∀ v, outdegree G v = r) → 2 * r < Fintype.card V →
    (¬ (Fintype.card V).Prime) →
    (¬ ∃ (p : ℕ) (hp : p.Prime) (e : ZMod p ↪ V) (S : Finset (ZMod p)) (d : ℕ),
      letI : NeZero p := ⟨hp.ne_zero⟩
      0 ∉ S ∧ r ≤ S.card ∧ d * ⌈(p : ℚ) / r⌉₊ < p ∧
        ∀ s ∈ S, (Finset.univ.filter (fun x : ZMod p => ¬ G.Adj (e x) (e (x + s)))).card ≤ d) →
    ∃ k, k ≤ ⌈(Fintype.card V : ℚ) / r⌉₊ ∧ HasDirectedCycleOfLength G k

theorem main : H1 → H2 → OMA.R_opg_caccetta_haggkvist_conjecture_R2_H2_R1.H2 := by
  classical
  intro h₁ h₂ V _ _ G _ r hr ho hc hd hsize
  by_cases hf : ∃ (p : ℕ) (hp : p.Prime) (e : ZMod p ↪ V) (S : Finset (ZMod p)) (d : ℕ),
      letI : NeZero p := ⟨hp.ne_zero⟩
      0 ∉ S ∧ r ≤ S.card ∧ d * ⌈(p : ℚ) / r⌉₊ < p ∧
        ∀ s ∈ S, (Finset.univ.filter (fun x : ZMod p => ¬ G.Adj (e x) (e (x + s)))).card ≤ d
  · obtain ⟨p, hp, e, S, d, hS0, hSr, hbudget, hmissing⟩ := hf
    exact cycle_of_sparse_arc_deletions G r (by omega) p hp e S d hS0 hSr hbudget hmissing
  · by_cases hp : (Fintype.card V).Prime
    · exact h₁ V G r hr ho hc hd hsize hp hf
    · exact h₂ V G r hr ho hc hd hsize hp hf

end OMA.R_opg_caccetta_haggkvist_conjecture_R2_H2_R1_H2_R2
