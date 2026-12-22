import OMAStatements.S_mo_18752
import Mathlib

namespace OMA.Mo18752Proof

noncomputable section

open Topology Set Filter Metric
open scoped unitInterval Topology Topology.Homotopy

/-! ### Section 1: Space X, characterization, path-connectedness, and cube boundary -/

def Zset : Set ℝ := Set.range (fun k : ℤ => (k : ℝ))
def M₁ : Set (Fin 4 → ℝ) := {p | p 2 ∈ Zset ∧ p 3 ∈ Zset}
def M₂ : Set (Fin 4 → ℝ) := {p | p 0 ∈ Zset ∧ p 3 ∈ Zset}
def M₃ : Set (Fin 4 → ℝ) := {p | p 1 ∈ Zset ∧ p 2 ∈ Zset}
def M₄ : Set (Fin 4 → ℝ) := {p | p 0 ∈ Zset ∧ p 1 ∈ Zset}
abbrev XSpace : Type := ↥((M₁ ∪ M₂ ∪ M₃ ∪ M₄)ᶜ)

lemma mem_X_iff (p : Fin 4 → ℝ) :
    p ∈ (M₁ ∪ M₂ ∪ M₃ ∪ M₄)ᶜ ↔
      (p 0 ∉ Zset ∧ p 2 ∉ Zset) ∨ (p 1 ∉ Zset ∧ p 3 ∉ Zset) := by
  simp only [mem_compl_iff, mem_union, M₁, M₂, M₃, M₄, mem_setOf_eq]
  tauto

lemma not_mem_Zset_of_Ioo {x : ℝ} {a : ℤ} (h1 : (a : ℝ) < x) (h2 : x < (a : ℝ) + 1) :
    x ∉ Zset := by
  rintro ⟨k, hk⟩
  dsimp only at hk
  subst hk
  have hk1 : a < k := by exact_mod_cast h1
  have hk2 : k < a + 1 := by exact_mod_cast h2
  omega

lemma convex_Ioo {a x y t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hx1 : a < x) (hx2 : x < a + 1) (hy1 : a < y) (hy2 : y < a + 1) :
    a < (1 - t) * x + t * y ∧ (1 - t) * x + t * y < a + 1 := by
  have hm : a < min x y := lt_min hx1 hy1
  have hM : max x y < a + 1 := max_lt hx2 hy2
  exact ⟨by nlinarith [min_le_left x y, min_le_right x y],
         by nlinarith [le_max_left x y, le_max_right x y]⟩

lemma half_not_mem_Zset (a : ℤ) : (a : ℝ) + 1 / 2 ∉ Zset :=
  not_mem_Zset_of_Ioo (a := a) (by linarith) (by linarith)

lemma floor_Ioo_of_not_mem_Zset {x : ℝ} (hx : x ∉ Zset) :
    (⌊x⌋ : ℝ) < x ∧ x < (⌊x⌋ : ℝ) + 1 := by
  refine ⟨lt_of_le_of_ne (Int.floor_le x) fun h => hx ⟨⌊x⌋, h⟩, Int.lt_floor_add_one x⟩

def u₀Vec : Fin 4 → ℝ := ![1 / 2, 0, 1 / 2, 0]

lemma u₀Vec_mem : u₀Vec ∈ (M₁ ∪ M₂ ∪ M₃ ∪ M₄)ᶜ := by
  rw [mem_X_iff]
  left
  have h : (1 / 2 : ℝ) ∉ Zset := by simpa using half_not_mem_Zset 0
  exact ⟨h, h⟩

def u₀ : XSpace := ⟨u₀Vec, u₀Vec_mem⟩

lemma joined_of_convex_U {p q : XSpace} {a c : ℤ}
    (hp0 : (a : ℝ) < p.1 0) (hp0' : p.1 0 < (a : ℝ) + 1)
    (hp2 : (c : ℝ) < p.1 2) (hp2' : p.1 2 < (c : ℝ) + 1)
    (hq0 : (a : ℝ) < q.1 0) (hq0' : q.1 0 < (a : ℝ) + 1)
    (hq2 : (c : ℝ) < q.1 2) (hq2' : q.1 2 < (c : ℝ) + 1) :
    Joined p q := by
  refine ⟨⟨⟨fun t => ⟨fun j => (1 - (t : ℝ)) * p.1 j + (t : ℝ) * q.1 j, ?_⟩, ?_⟩, ?_, ?_⟩⟩
  · rw [mem_X_iff]; left
    have c0 := convex_Ioo t.2.1 t.2.2 hp0 hp0' hq0 hq0'
    have c2 := convex_Ioo t.2.1 t.2.2 hp2 hp2' hq2 hq2'
    exact ⟨not_mem_Zset_of_Ioo c0.1 c0.2, not_mem_Zset_of_Ioo c2.1 c2.2⟩
  · exact Continuous.subtype_mk (continuous_pi fun j => by fun_prop) _
  · ext j; simp
  · ext j; simp

lemma joined_of_convex_V {p q : XSpace} {b d : ℤ}
    (hp1 : (b : ℝ) < p.1 1) (hp1' : p.1 1 < (b : ℝ) + 1)
    (hp3 : (d : ℝ) < p.1 3) (hp3' : p.1 3 < (d : ℝ) + 1)
    (hq1 : (b : ℝ) < q.1 1) (hq1' : q.1 1 < (b : ℝ) + 1)
    (hq3 : (d : ℝ) < q.1 3) (hq3' : q.1 3 < (d : ℝ) + 1) :
    Joined p q := by
  refine ⟨⟨⟨fun t => ⟨fun j => (1 - (t : ℝ)) * p.1 j + (t : ℝ) * q.1 j, ?_⟩, ?_⟩, ?_, ?_⟩⟩
  · rw [mem_X_iff]; right
    have c1 := convex_Ioo t.2.1 t.2.2 hp1 hp1' hq1 hq1'
    have c3 := convex_Ioo t.2.1 t.2.2 hp3 hp3' hq3 hq3'
    exact ⟨not_mem_Zset_of_Ioo c1.1 c1.2, not_mem_Zset_of_Ioo c3.1 c3.2⟩
  · exact Continuous.subtype_mk (continuous_pi fun j => by fun_prop) _
  · ext j; simp
  · ext j; simp

lemma pathConnectedSpace_XSpace : PathConnectedSpace XSpace := by
  rw [pathConnectedSpace_iff_univ]
  refine ⟨u₀, mem_univ _, fun p _ => ?_⟩
  have hmid_mem : (![1 / 2, 1 / 2, 1 / 2, 1 / 2] : Fin 4 → ℝ) ∈ (M₁ ∪ M₂ ∪ M₃ ∪ M₄)ᶜ := by
    rw [mem_X_iff]; left
    have h : (1 / 2 : ℝ) ∉ Zset := by simpa using half_not_mem_Zset 0
    exact ⟨h, h⟩
  let mid : XSpace := ⟨![1 / 2, 1 / 2, 1 / 2, 1 / 2], hmid_mem⟩
  have hu0_mid : Joined u₀ mid :=
    joined_of_convex_U (a := 0) (c := 0)
      (by simp [u₀, u₀Vec]) (by simp [u₀, u₀Vec]; norm_num)
      (by simp [u₀, u₀Vec]) (by simp [u₀, u₀Vec]; norm_num)
      (by simp [mid]) (by simp [mid]; norm_num)
      (by simp [mid]) (by simp [mid]; norm_num)
  rcases (mem_X_iff p.1).mp p.2 with ⟨hp0, hp2⟩ | ⟨hp1, hp3⟩
  · obtain ⟨ha1, ha2⟩ := floor_Ioo_of_not_mem_Zset hp0
    obtain ⟨hc1, hc2⟩ := floor_Ioo_of_not_mem_Zset hp2
    let a := ⌊p.1 0⌋
    let c := ⌊p.1 2⌋
    have hq_mem : (![(a : ℝ) + 1 / 2, 1 / 2, (c : ℝ) + 1 / 2, 1 / 2] : Fin 4 → ℝ) ∈
        (M₁ ∪ M₂ ∪ M₃ ∪ M₄)ᶜ := by
      rw [mem_X_iff]; left; exact ⟨half_not_mem_Zset a, half_not_mem_Zset c⟩
    let q : XSpace := ⟨![(a : ℝ) + 1 / 2, 1 / 2, (c : ℝ) + 1 / 2, 1 / 2], hq_mem⟩
    have hpq : Joined p q :=
      joined_of_convex_U (a := a) (c := c) ha1 ha2 hc1 hc2
        (by simp [q]) (by simp [q]; norm_num) (by simp [q]) (by simp [q]; norm_num)
    have hqmid : Joined q mid :=
      joined_of_convex_V (b := 0) (d := 0)
        (by simp [q]) (by simp [q]; norm_num) (by simp [q]) (by simp [q]; norm_num)
        (by simp [mid]) (by simp [mid]; norm_num) (by simp [mid]) (by simp [mid]; norm_num)
    exact joinedIn_univ.mpr ((hu0_mid.trans hqmid.symm).trans hpq.symm)
  · obtain ⟨hb1, hb2⟩ := floor_Ioo_of_not_mem_Zset hp1
    obtain ⟨hd1, hd2⟩ := floor_Ioo_of_not_mem_Zset hp3
    let b := ⌊p.1 1⌋
    let d := ⌊p.1 3⌋
    have hq_mem : (![1 / 2, (b : ℝ) + 1 / 2, 1 / 2, (d : ℝ) + 1 / 2] : Fin 4 → ℝ) ∈
        (M₁ ∪ M₂ ∪ M₃ ∪ M₄)ᶜ := by
      rw [mem_X_iff]; right; exact ⟨half_not_mem_Zset b, half_not_mem_Zset d⟩
    let q : XSpace := ⟨![1 / 2, (b : ℝ) + 1 / 2, 1 / 2, (d : ℝ) + 1 / 2], hq_mem⟩
    have hpq : Joined p q :=
      joined_of_convex_V (b := b) (d := d) hb1 hb2 hd1 hd2
        (by simp [q]) (by simp [q]; norm_num) (by simp [q]) (by simp [q]; norm_num)
    have hqmid : Joined q mid :=
      joined_of_convex_U (a := 0) (c := 0)
        (by simp [q]) (by simp [q]; norm_num) (by simp [q]) (by simp [q]; norm_num)
        (by simp [mid]) (by simp [mid]; norm_num) (by simp [mid]) (by simp [mid]; norm_num)
    exact joinedIn_univ.mpr ((hu0_mid.trans hqmid.symm).trans hpq.symm)

lemma isPathConnected_cube_boundary {n : ℕ} (hn : 2 ≤ n) :
    IsPathConnected (Cube.boundary (Fin n)) := by
  let c₀ : I^(Fin n) := fun _ => 0
  have hc₀ : c₀ ∈ Cube.boundary (Fin n) := ⟨⟨0, by omega⟩, Or.inl rfl⟩
  refine ⟨c₀, hc₀, fun y hy => ?_⟩
  have hjoin_zero : ∀ z : I^(Fin n), (∃ i, z i = 0) → JoinedIn (Cube.boundary (Fin n)) z c₀ := by
    intro z ⟨i, hi⟩
    refine ⟨⟨⟨fun t j => ⟨(1 - (t : ℝ)) * (z j : ℝ),
        mul_nonneg (sub_nonneg.mpr t.2.2) (z j).2.1,
        mul_le_one₀ (sub_le_self 1 t.2.1) (z j).2.1 (z j).2.2⟩,
      continuous_pi fun j => Continuous.subtype_mk (by fun_prop) _⟩, ?_, ?_⟩, ?_⟩
    · ext j; simp
    · ext j; simp [c₀]
    · intro t; refine ⟨i, Or.inl ?_⟩; ext; simp [hi]
  rcases hy with ⟨i, hi | hi⟩
  · exact (hjoin_zero y ⟨i, hi⟩).symm
  · let k : Fin n := if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hki : k ≠ i := by
      intro h; simp only [k] at h
      split_ifs at h with h0
      · have := congr_arg Fin.val h; simp at this; omega
      · have := congr_arg Fin.val h; simp at this; exact h0 this.symm
    let y' : I^(Fin n) := Function.update y k 0
    have hy' : y' ∈ Cube.boundary (Fin n) := ⟨k, Or.inl (by simp [y'])⟩
    have h1 : JoinedIn (Cube.boundary (Fin n)) y y' := by
      refine ⟨⟨⟨fun t j => if h : j = k then
          ⟨(1 - (t : ℝ)) * (y k : ℝ),
            mul_nonneg (sub_nonneg.mpr t.2.2) (y k).2.1,
            mul_le_one₀ (sub_le_self 1 t.2.1) (y k).2.1 (y k).2.2⟩
          else y j,
        continuous_pi fun j => by
          by_cases hj : j = k
          · simp only [hj, ↓reduceDIte]; exact Continuous.subtype_mk (by fun_prop) _
          · simp only [hj, ↓reduceDIte]; exact continuous_const⟩, ?_, ?_⟩, ?_⟩
      · ext j; by_cases hj : j = k <;> simp [hj]
      · ext j; by_cases hj : j = k <;> simp [hj, y']
      · intro t; refine ⟨i, Or.inr ?_⟩; simp [hki.symm, hi]
    exact (h1.trans (hjoin_zero y' ⟨k, by simp [y']⟩)).symm

/-! ### Section 2: Complete bipartite metric graph Γ and homotopy retraction -/

inductive BGraph (A B : Type) where
  | left (a : A)
  | right (b : B)
  | edge (a : A) (b : B) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)

namespace BGraph

variable {A B : Type} [DecidableEq A] [DecidableEq B]

def mkEdge (a : A) (b : B) (t : I) : BGraph A B :=
  if h0 : (t : ℝ) = 0 then .left a
  else if h1 : (t : ℝ) = 1 then .right b
  else .edge a b t (lt_of_le_of_ne t.2.1 (Ne.symm h0)) (lt_of_le_of_ne t.2.2 h1)

def vdist : (A ⊕ B) → (A ⊕ B) → ℝ
  | .inl a, .inl a' => if a = a' then 0 else 2
  | .inr b, .inr b' => if b = b' then 0 else 2
  | .inl _, .inr _ => 1
  | .inr _, .inl _ => 1

lemma vdist_self (u : A ⊕ B) : vdist u u = 0 := by cases u <;> simp [vdist]
lemma vdist_symm (u v : A ⊕ B) : vdist u v = vdist v u := by
  cases u <;> cases v <;> simp [vdist, eq_comm]
lemma vdist_nonneg (u v : A ⊕ B) : 0 ≤ vdist u v := by
  cases u <;> cases v <;> simp only [vdist] <;> (try split_ifs) <;> norm_num
lemma vdist_eq_zero {u v : A ⊕ B} : vdist u v = 0 ↔ u = v := by
  cases u <;> cases v <;> simp only [vdist, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] <;>
    (try split_ifs) <;> simp_all
lemma vdist_triangle (u v w : A ⊕ B) : vdist u w ≤ vdist u v + vdist v w := by
  cases u <;> cases v <;> cases w <;> simp only [vdist] <;> split_ifs <;> try norm_num
  all_goals rename_i h1 h2 h3; exfalso; exact h1 (h2.trans h3)

def end1 : BGraph A B → A ⊕ B
  | .left a => .inl a
  | .right b => .inr b
  | .edge a _ _ _ _ => .inl a

def end2 : BGraph A B → A ⊕ B
  | .left a => .inl a
  | .right b => .inr b
  | .edge _ b _ _ _ => .inr b

def wt1 : BGraph A B → ℝ
  | .left _ => 0
  | .right _ => 0
  | .edge _ _ t _ _ => t

def wt2 : BGraph A B → ℝ
  | .left _ => 0
  | .right _ => 0
  | .edge _ _ t _ _ => 1 - t

lemma wt1_nonneg (p : BGraph A B) : 0 ≤ wt1 p := by
  cases p with
  | left _ => rfl
  | right _ => rfl
  | edge _ _ _ ht0 _ => exact ht0.le

lemma wt2_nonneg (p : BGraph A B) : 0 ≤ wt2 p := by
  cases p with
  | left _ => rfl
  | right _ => rfl
  | edge _ _ _ _ ht1 => simp [wt2]; linarith

lemma vdist_end_le_wt (p : BGraph A B) : vdist (end1 p) (end2 p) ≤ wt1 p + wt2 p := by
  cases p with
  | left _ => simp [end1, end2, wt1, wt2, vdist]
  | right _ => simp [end1, end2, wt1, wt2, vdist]
  | edge _ _ t _ _ => simp [end1, end2, wt1, wt2, vdist]

def crossDist (p q : BGraph A B) : ℝ :=
  min (min (wt1 p + vdist (end1 p) (end1 q) + wt1 q)
           (wt1 p + vdist (end1 p) (end2 q) + wt2 q))
      (min (wt2 p + vdist (end2 p) (end1 q) + wt1 q)
           (wt2 p + vdist (end2 p) (end2 q) + wt2 q))

def bdist (p q : BGraph A B) : ℝ :=
  match p, q with
  | .edge a b t _ _, .edge a' b' s _ _ =>
      if a = a' ∧ b = b' then |t - s| else crossDist p q
  | _, _ => crossDist p q

lemma crossDist_symm (p q : BGraph A B) : crossDist p q = crossDist q p := by
  unfold crossDist
  have h1 : wt1 p + vdist (end1 p) (end1 q) + wt1 q = wt1 q + vdist (end1 q) (end1 p) + wt1 p := by
    rw [vdist_symm]; ring
  have h2 : wt1 p + vdist (end1 p) (end2 q) + wt2 q = wt2 q + vdist (end2 q) (end1 p) + wt1 p := by
    rw [vdist_symm]; ring
  have h3 : wt2 p + vdist (end2 p) (end1 q) + wt1 q = wt1 q + vdist (end1 q) (end2 p) + wt2 p := by
    rw [vdist_symm]; ring
  have h4 : wt2 p + vdist (end2 p) (end2 q) + wt2 q = wt2 q + vdist (end2 q) (end2 p) + wt2 p := by
    rw [vdist_symm]; ring
  rw [h1, h2, h3, h4]
  simp only [min_assoc, min_comm, min_left_comm]

lemma crossDist_nonneg (p q : BGraph A B) : 0 ≤ crossDist p q := by
  unfold crossDist
  have := wt1_nonneg p; have := wt2_nonneg p; have := wt1_nonneg q; have := wt2_nonneg q
  have := vdist_nonneg (end1 p) (end1 q); have := vdist_nonneg (end1 p) (end2 q)
  have := vdist_nonneg (end2 p) (end1 q); have := vdist_nonneg (end2 p) (end2 q)
  exact le_min (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith))

lemma crossDist_triangle (p q r : BGraph A B) :
    crossDist p r ≤ crossDist p q + crossDist q r := by
  have h12 := vdist_end_le_wt q
  have h21 : vdist (end2 q) (end1 q) ≤ wt2 q + wt1 q := by rw [vdist_symm]; linarith
  have h01 : vdist (end1 q) (end1 q) ≤ wt1 q + wt1 q := by rw [vdist_self]; linarith [wt1_nonneg q]
  have h02 : vdist (end2 q) (end2 q) ≤ wt2 q + wt2 q := by rw [vdist_self]; linarith [wt2_nonneg q]
  have step : ∀ (ep er eq1 eq2 : A ⊕ B) (wp wr wq1 wq2 : ℝ),
      vdist eq1 eq2 ≤ wq1 + wq2 →
      wp + vdist ep er + wr ≤ (wp + vdist ep eq1 + wq1) + (wq2 + vdist eq2 er + wr) := by
    intro ep er eq1 eq2 wp wr wq1 wq2 hq
    linarith [vdist_triangle ep eq1 er, vdist_triangle eq1 eq2 er]
  have h11 : crossDist p r ≤ wt1 p + vdist (end1 p) (end1 r) + wt1 r :=
    (min_le_left _ _).trans (min_le_left _ _)
  have h12r : crossDist p r ≤ wt1 p + vdist (end1 p) (end2 r) + wt2 r :=
    (min_le_left _ _).trans (min_le_right _ _)
  have h21r : crossDist p r ≤ wt2 p + vdist (end2 p) (end1 r) + wt1 r :=
    (min_le_right _ _).trans (min_le_left _ _)
  have h22r : crossDist p r ≤ wt2 p + vdist (end2 p) (end2 r) + wt2 r :=
    (min_le_right _ _).trans (min_le_right _ _)
  conv_rhs => unfold crossDist
  rw [min_add, min_add, min_add]
  refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
  all_goals rw [add_min, add_min, add_min]; refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
  · linarith [h11, step (end1 p) (end1 r) (end1 q) (end1 q) (wt1 p) (wt1 r) (wt1 q) (wt1 q) h01]
  · linarith [h12r, step (end1 p) (end2 r) (end1 q) (end1 q) (wt1 p) (wt2 r) (wt1 q) (wt1 q) h01]
  · linarith [h11, step (end1 p) (end1 r) (end1 q) (end2 q) (wt1 p) (wt1 r) (wt1 q) (wt2 q) h12]
  · linarith [h12r, step (end1 p) (end2 r) (end1 q) (end2 q) (wt1 p) (wt2 r) (wt1 q) (wt2 q) h12]
  · linarith [h11, step (end1 p) (end1 r) (end2 q) (end1 q) (wt1 p) (wt1 r) (wt2 q) (wt1 q) h21]
  · linarith [h12r, step (end1 p) (end2 r) (end2 q) (end1 q) (wt1 p) (wt2 r) (wt2 q) (wt1 q) h21]
  · linarith [h11, step (end1 p) (end1 r) (end2 q) (end2 q) (wt1 p) (wt1 r) (wt2 q) (wt2 q) h02]
  · linarith [h12r, step (end1 p) (end2 r) (end2 q) (end2 q) (wt1 p) (wt2 r) (wt2 q) (wt2 q) h02]
  · linarith [h21r, step (end2 p) (end1 r) (end1 q) (end1 q) (wt2 p) (wt1 r) (wt1 q) (wt1 q) h01]
  · linarith [h22r, step (end2 p) (end2 r) (end1 q) (end1 q) (wt2 p) (wt2 r) (wt1 q) (wt1 q) h01]
  · linarith [h21r, step (end2 p) (end1 r) (end1 q) (end2 q) (wt2 p) (wt1 r) (wt1 q) (wt2 q) h12]
  · linarith [h22r, step (end2 p) (end2 r) (end1 q) (end2 q) (wt2 p) (wt2 r) (wt1 q) (wt2 q) h12]
  · linarith [h21r, step (end2 p) (end1 r) (end2 q) (end1 q) (wt2 p) (wt1 r) (wt2 q) (wt1 q) h21]
  · linarith [h22r, step (end2 p) (end2 r) (end2 q) (end1 q) (wt2 p) (wt2 r) (wt2 q) (wt1 q) h21]
  · linarith [h21r, step (end2 p) (end1 r) (end2 q) (end2 q) (wt2 p) (wt1 r) (wt2 q) (wt2 q) h02]
  · linarith [h22r, step (end2 p) (end2 r) (end2 q) (end2 q) (wt2 p) (wt2 r) (wt2 q) (wt2 q) h02]

lemma bdist_le_crossDist (p q : BGraph A B) : bdist p q ≤ crossDist p q := by
  cases p with
  | left _ => exact le_rfl
  | right _ => exact le_rfl
  | edge a b t ht0 ht1 =>
    cases q with
    | left _ => exact le_rfl
    | right _ => exact le_rfl
    | edge a' b' s hs0 hs1 =>
      simp only [bdist]
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩
        unfold crossDist
        simp only [end1, end2, wt1, wt2, vdist, ↓reduceIte]
        refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
        all_goals rw [abs_le]; constructor <;> linarith
      · exact le_rfl

lemma crossDist_edge_lip {a b} {t s : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hs0 : 0 < s) (hs1 : s < 1) (r : BGraph A B) :
    crossDist (.edge a b t ht0 ht1) r ≤ |t - s| + crossDist (.edge a b s hs0 hs1) r := by
  have h1 : t ≤ |t - s| + s := by linarith [le_abs_self (t - s)]
  have h2 : 1 - t ≤ |t - s| + (1 - s) := by linarith [neg_le_abs (t - s)]
  unfold crossDist
  simp only [end1, end2, wt1, wt2]
  have aux : ∀ x y z w : ℝ, min x y ≤ min z w → min x y ≤ min z w := fun _ _ _ _ h => h
  rw [add_min, add_min, add_min]
  exact min_le_min (min_le_min (by linarith) (by linarith)) (min_le_min (by linarith) (by linarith))

lemma bdist_self (p : BGraph A B) : bdist p p = 0 := by
  cases p with
  | left a => simp [bdist, crossDist, end1, end2, wt1, wt2, vdist]
  | right b => simp [bdist, crossDist, end1, end2, wt1, wt2, vdist]
  | edge a b t ht0 ht1 => simp [bdist]

lemma bdist_symm (p q : BGraph A B) : bdist p q = bdist q p := by
  cases p with
  | left _ => cases q <;> exact crossDist_symm _ _
  | right _ => cases q <;> exact crossDist_symm _ _
  | edge a b t ht0 ht1 =>
    cases q with
    | left _ => exact crossDist_symm _ _
    | right _ => exact crossDist_symm _ _
    | edge a' b' s hs0 hs1 =>
      simp only [bdist]
      by_cases h : a = a' ∧ b = b'
      · have h' : a' = a ∧ b' = b := ⟨h.1.symm, h.2.symm⟩
        rw [if_pos h, if_pos h', abs_sub_comm]
      · have h' : ¬ (a' = a ∧ b' = b) := fun ⟨h1, h2⟩ => h ⟨h1.symm, h2.symm⟩
        rw [if_neg h, if_neg h']
        exact crossDist_symm _ _

lemma bdist_eq_zero {p q : BGraph A B} (h : bdist p q = 0) : p = q := by
  cases p with
  | left a =>
    cases q with
    | left a' =>
      simp only [bdist, crossDist, end1, end2, wt1, wt2, zero_add, add_zero, min_self] at h
      have := vdist_eq_zero.mp h
      cases this; rfl
    | right b' =>
      simp only [bdist, crossDist, end1, end2, wt1, wt2, vdist, zero_add, add_zero, min_self] at h
      norm_num at h
    | edge a' b' s hs0 hs1 =>
      simp only [bdist, crossDist, end1, end2, wt1, wt2, vdist, zero_add, min_self] at h
      have h1 : 0 < (if a = a' then (0 : ℝ) else 2) + s := by split_ifs <;> linarith
      have h2 : 0 < 1 + (1 - s) := by linarith
      linarith [lt_min h1 h2]
  | right b =>
    cases q with
    | left a' =>
      simp only [bdist, crossDist, end1, end2, wt1, wt2, vdist, zero_add, add_zero, min_self] at h
      norm_num at h
    | right b' =>
      simp only [bdist, crossDist, end1, end2, wt1, wt2, zero_add, add_zero, min_self] at h
      have := vdist_eq_zero.mp h
      cases this; rfl
    | edge a' b' s hs0 hs1 =>
      simp only [bdist, crossDist, end1, end2, wt1, wt2, vdist, zero_add, min_self] at h
      have h1 : 0 < 1 + s := by linarith
      have h2 : 0 < (if b = b' then (0 : ℝ) else 2) + (1 - s) := by split_ifs <;> linarith
      linarith [lt_min h1 h2]
  | edge a b t ht0 ht1 =>
    cases q with
    | left a' =>
      rw [bdist_symm] at h
      simp only [bdist, crossDist, end1, end2, wt1, wt2, vdist, zero_add, min_self] at h
      have h1 : 0 < (if a' = a then (0 : ℝ) else 2) + t := by split_ifs <;> linarith
      have h2 : 0 < 1 + (1 - t) := by linarith
      linarith [lt_min h1 h2]
    | right b' =>
      rw [bdist_symm] at h
      simp only [bdist, crossDist, end1, end2, wt1, wt2, vdist, zero_add, min_self] at h
      have h1 : 0 < 1 + t := by linarith
      have h2 : 0 < (if b' = b then (0 : ℝ) else 2) + (1 - t) := by split_ifs <;> linarith
      linarith [lt_min h1 h2]
    | edge a' b' s hs0 hs1 =>
      simp only [bdist] at h
      split_ifs at h with heq
      · rcases heq with ⟨rfl, rfl⟩
        have hts : t = s := sub_eq_zero.mp (abs_eq_zero.mp h)
        subst hts; rfl
      · exfalso
        have hpos : 0 < crossDist (.edge a b t ht0 ht1) (.edge a' b' s hs0 hs1) := by
          unfold crossDist
          simp only [end1, end2, wt1, wt2, vdist]
          refine lt_min (lt_min ?_ ?_) (lt_min ?_ ?_)
          all_goals (try split_ifs) <;> linarith
        linarith

lemma bdist_triangle (p q r : BGraph A B) : bdist p r ≤ bdist p q + bdist q r := by
  by_cases hpq : bdist p q = crossDist p q
  · by_cases hqr : bdist q r = crossDist q r
    · rw [hpq, hqr]
      exact (bdist_le_crossDist p r).trans (crossDist_triangle p q r)
    · cases q with
      | left _ => exact absurd rfl hqr
      | right _ => exact absurd rfl hqr
      | edge a b s hs0 hs1 =>
        cases r with
        | left _ => exact absurd rfl hqr
        | right _ => exact absurd rfl hqr
        | edge a' b' u hu0 hu1 =>
          have hab : a = a' ∧ b = b' := by
            by_contra hc; exact hqr (by simp [bdist, hc])
          rcases hab with ⟨rfl, rfl⟩
          have hqr' : bdist (.edge a b s hs0 hs1) (.edge a b u hu0 hu1) = |s - u| := by simp [bdist]
          rw [hpq, hqr']
          have := crossDist_edge_lip (a := a) (b := b) hu0 hu1 hs0 hs1 p
          rw [crossDist_symm] at this
          rw [crossDist_symm (.edge a b s hs0 hs1)] at this
          rw [abs_sub_comm] at this
          exact (bdist_le_crossDist p _).trans (by linarith)
  · cases p with
    | left _ => exact absurd rfl hpq
    | right _ => exact absurd rfl hpq
    | edge a b t ht0 ht1 =>
      cases q with
      | left _ => exact absurd rfl hpq
      | right _ => exact absurd rfl hpq
      | edge a' b' s hs0 hs1 =>
        have hab : a = a' ∧ b = b' := by
          by_contra hc; exact hpq (by simp [bdist, hc])
        rcases hab with ⟨rfl, rfl⟩
        have hpq' : bdist (.edge a b t ht0 ht1) (.edge a b s hs0 hs1) = |t - s| := by simp [bdist]
        rw [hpq']
        cases r with
        | edge a'' b'' u hu0 hu1 =>
          by_cases h2 : a = a'' ∧ b = b''
          · rcases h2 with ⟨rfl, rfl⟩
            simp only [bdist, and_self, ↓reduceIte]
            exact abs_sub_le t s u
          · have hpr : bdist (.edge a b t ht0 ht1) (.edge a'' b'' u hu0 hu1) =
                crossDist (.edge a b t ht0 ht1) (.edge a'' b'' u hu0 hu1) := by simp [bdist, h2]
            have hqr : bdist (.edge a b s hs0 hs1) (.edge a'' b'' u hu0 hu1) =
                crossDist (.edge a b s hs0 hs1) (.edge a'' b'' u hu0 hu1) := by simp [bdist, h2]
            rw [hpr, hqr]
            exact crossDist_edge_lip ht0 ht1 hs0 hs1 _
        | left _ =>
          exact (bdist_le_crossDist _ _).trans (crossDist_edge_lip ht0 ht1 hs0 hs1 _)
        | right _ =>
          exact (bdist_le_crossDist _ _).trans (crossDist_edge_lip ht0 ht1 hs0 hs1 _)

noncomputable instance instMetricSpace : MetricSpace (BGraph A B) where
  dist := bdist
  dist_self := bdist_self
  dist_comm := bdist_symm
  dist_triangle := bdist_triangle
  eq_of_dist_eq_zero := bdist_eq_zero

lemma dist_left_mkEdge (a : A) (b : B) (t : I) :
    dist (BGraph.left a) (BGraph.mkEdge a b t) = (t : ℝ) := by
  change bdist _ _ = _
  unfold mkEdge
  split_ifs with h0 h1
  · simp [bdist_self, h0]
  · simp [bdist, crossDist, end1, end2, wt1, wt2, vdist, h1]
  · simp only [bdist, crossDist, end1, end2, wt1, wt2, vdist, ↓reduceIte, zero_add, min_self]
    have ht1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 h1
    exact min_eq_left (by linarith)

lemma dist_right_mkEdge (a : A) (b : B) (t : I) :
    dist (BGraph.right b) (BGraph.mkEdge a b t) = 1 - (t : ℝ) := by
  change bdist _ _ = _
  unfold mkEdge
  split_ifs with h0 h1
  · simp [bdist, crossDist, end1, end2, wt1, wt2, vdist, h0]
  · simp [bdist_self, h1]
  · simp only [bdist, crossDist, end1, end2, wt1, wt2, vdist, ↓reduceIte, zero_add, min_self]
    have ht0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm h0)
    exact min_eq_right (by linarith)

lemma dist_edge_same (a : A) (b : B) (t s : I) :
    dist (BGraph.mkEdge a b t) (BGraph.mkEdge a b s) = |(t : ℝ) - (s : ℝ)| := by
  have ht0 := t.2.1; have ht1 := t.2.2; have hs0 := s.2.1; have hs1 := s.2.2
  by_cases h1 : (t : ℝ) = 0
  · have hmt : BGraph.mkEdge a b t = BGraph.left a := by simp [mkEdge, h1]
    rw [hmt, dist_left_mkEdge, h1, zero_sub, abs_neg, abs_of_nonneg hs0]
  · by_cases h2 : (t : ℝ) = 1
    · have hmt : BGraph.mkEdge a b t = BGraph.right b := by simp [mkEdge, h1, h2]
      rw [hmt, dist_right_mkEdge, h2, abs_of_nonneg (by linarith)]
    · by_cases h3 : (s : ℝ) = 0
      · have hms : BGraph.mkEdge a b s = BGraph.left a := by simp [mkEdge, h3]
        rw [hms, dist_comm, dist_left_mkEdge, h3, sub_zero, abs_of_nonneg ht0]
      · by_cases h4 : (s : ℝ) = 1
        · have hms : BGraph.mkEdge a b s = BGraph.right b := by simp [mkEdge, h3, h4]
          rw [hms, dist_comm, dist_right_mkEdge, h4, abs_sub_comm, abs_of_nonneg (by linarith)]
        · simp only [mkEdge, h1, h2, h3, h4, ↓reduceDIte]
          change bdist _ _ = _
          simp [bdist]

lemma dist_left_lt_half {a : A} {q : BGraph A B} (hq : dist (BGraph.left a) q < 1 / 2) :
    q = .left a ∨ ∃ b t ht0 ht1, q = .edge a b t ht0 ht1 ∧ t < 1 / 2 := by
  cases q with
  | left a' =>
    by_cases h : a = a'
    · exact Or.inl (by rw [h])
    · exfalso; change bdist _ _ < _ at hq
      simp [bdist, crossDist, end1, end2, wt1, wt2, vdist, h] at hq; linarith
  | right b' =>
    exfalso; change bdist _ _ < _ at hq
    simp [bdist, crossDist, end1, end2, wt1, wt2, vdist] at hq; linarith
  | edge a' b' t ht0 ht1 =>
    change bdist _ _ < _ at hq
    simp only [bdist, crossDist, end1, end2, wt1, wt2, vdist, zero_add, min_self] at hq
    by_cases h : a = a'
    · subst h
      rw [if_pos rfl, zero_add, min_eq_left (by linarith)] at hq
      exact Or.inr ⟨b', t, ht0, ht1, rfl, hq⟩
    · rw [if_neg h, min_eq_right (by linarith)] at hq
      linarith

lemma dist_right_lt_half {b : B} {q : BGraph A B} (hq : dist (BGraph.right b) q < 1 / 2) :
    q = .right b ∨ ∃ a t ht0 ht1, q = .edge a b t ht0 ht1 ∧ 1 - t < 1 / 2 := by
  cases q with
  | left a' =>
    exfalso; change bdist _ _ < _ at hq
    simp [bdist, crossDist, end1, end2, wt1, wt2, vdist] at hq; linarith
  | right b' =>
    by_cases h : b = b'
    · exact Or.inl (by rw [h])
    · exfalso; change bdist _ _ < _ at hq
      simp [bdist, crossDist, end1, end2, wt1, wt2, vdist, h] at hq; linarith
  | edge a' b' t ht0 ht1 =>
    change bdist _ _ < _ at hq
    simp only [bdist, crossDist, end1, end2, wt1, wt2, vdist, zero_add, min_self] at hq
    by_cases h : b = b'
    · subst h
      rw [if_pos rfl, zero_add, min_eq_right (by linarith)] at hq
      exact Or.inr ⟨a', t, ht0, ht1, rfl, hq⟩
    · rw [if_neg h, min_eq_left (by linarith)] at hq
      linarith

lemma dist_edge_lt_min {a : A} {b : B} {t : ℝ} {ht0 : 0 < t} {ht1 : t < 1} {q : BGraph A B}
    (hq : dist (BGraph.edge a b t ht0 ht1) q < min t (1 - t)) :
    ∃ s hs0 hs1, q = .edge a b s hs0 hs1 ∧ |t - s| < min t (1 - t) := by
  have hqt : dist (BGraph.edge a b t ht0 ht1) q < t := lt_of_lt_of_le hq (min_le_left _ _)
  have hq1 : dist (BGraph.edge a b t ht0 ht1) q < 1 - t := lt_of_lt_of_le hq (min_le_right _ _)
  cases q with
  | left a' =>
    change bdist _ _ < _ at hqt
    simp only [bdist, crossDist, end1, end2, wt1, wt2, vdist, add_zero, min_self] at hqt
    have : t ≤ min (t + if a = a' then (0 : ℝ) else 2) (1 - t + 1) := by
      refine le_min ?_ (by linarith); split_ifs <;> linarith
    linarith
  | right b' =>
    change bdist _ _ < _ at hq1
    simp only [bdist, crossDist, end1, end2, wt1, wt2, vdist, add_zero, min_self] at hq1
    have : 1 - t ≤ min (t + 1) (1 - t + if b = b' then (0 : ℝ) else 2) := by
      refine le_min (by linarith) ?_; split_ifs <;> linarith
    linarith
  | edge a' b' s hs0 hs1 =>
    by_cases h : a = a' ∧ b = b'
    · rcases h with ⟨rfl, rfl⟩
      change bdist _ _ < _ at hq
      simp only [bdist, and_self, ↓reduceIte] at hq
      exact ⟨s, hs0, hs1, rfl, hq⟩
    · exfalso
      change bdist _ _ < _ at hq
      simp only [bdist, h, ↓reduceIte, crossDist, end1, end2, wt1, wt2, vdist] at hq
      have hmin : min t (1 - t) ≤
          min (min (t + (if a = a' then (0 : ℝ) else 2) + s) (t + 1 + (1 - s)))
              (min (1 - t + 1 + s) (1 - t + (if b = b' then (0 : ℝ) else 2) + (1 - s))) := by
        refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
        · split_ifs <;> linarith [min_le_left t (1 - t)]
        · linarith [min_le_left t (1 - t)]
        · linarith [min_le_right t (1 - t)]
        · split_ifs <;> linarith [min_le_right t (1 - t)]
      linarith

end BGraph

/-! ### Maps f : XSpace → Γ and g : Γ → XSpace -/

abbrev Γ := BGraph (ℤ × ℤ) (ℤ × ℤ)

noncomputable def δZ (r : ℝ) : ℝ := |Real.sin (Real.pi * r)|

lemma δZ_nonneg (r : ℝ) : 0 ≤ δZ r := abs_nonneg _

lemma δZ_eq_zero_iff (r : ℝ) : δZ r = 0 ↔ r ∈ Zset := by
  simp only [δZ, abs_eq_zero, Real.sin_eq_zero_iff, Zset, mem_range]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, mul_left_cancel₀ Real.pi_ne_zero (by linarith)⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, mul_comm _ _⟩

lemma δZ_pos_iff (r : ℝ) : 0 < δZ r ↔ r ∉ Zset := by
  rw [lt_iff_le_and_ne, and_iff_right (δZ_nonneg r), ne_comm, ← δZ_eq_zero_iff]

noncomputable def αX (p : Fin 4 → ℝ) : ℝ := min (δZ (p 0)) (δZ (p 2))
noncomputable def βX (p : Fin 4 → ℝ) : ℝ := min (δZ (p 1)) (δZ (p 3))

lemma αX_nonneg (p : Fin 4 → ℝ) : 0 ≤ αX p := le_min (δZ_nonneg _) (δZ_nonneg _)
lemma βX_nonneg (p : Fin 4 → ℝ) : 0 ≤ βX p := le_min (δZ_nonneg _) (δZ_nonneg _)

lemma αX_pos_iff (p : Fin 4 → ℝ) : 0 < αX p ↔ p 0 ∉ Zset ∧ p 2 ∉ Zset := by
  simp [αX, lt_min_iff, δZ_pos_iff]

lemma βX_pos_iff (p : Fin 4 → ℝ) : 0 < βX p ↔ p 1 ∉ Zset ∧ p 3 ∉ Zset := by
  simp [βX, lt_min_iff, δZ_pos_iff]

lemma αX_add_βX_pos (p : XSpace) : 0 < αX p.1 + βX p.1 := by
  rcases (mem_X_iff p.1).mp p.2 with h | h
  · linarith [(αX_pos_iff p.1).mpr h, βX_nonneg p.1]
  · linarith [(βX_pos_iff p.1).mpr h, αX_nonneg p.1]

noncomputable def tX (p : XSpace) : I :=
  ⟨βX p.1 / (αX p.1 + βX p.1),
    div_nonneg (βX_nonneg p.1) (αX_add_βX_pos p).le,
    (div_le_one (αX_add_βX_pos p)).mpr (by linarith [αX_nonneg p.1])⟩

lemma continuous_tX : Continuous tX := by
  refine Continuous.subtype_mk ?_ _
  have hc : ∀ j : Fin 4, Continuous (fun p : XSpace => δZ (p.1 j)) := fun j =>
    continuous_abs.comp (Real.continuous_sin.comp
      (continuous_const.mul ((continuous_apply j).comp continuous_subtype_val)))
  have hα : Continuous (fun p : XSpace => αX p.1) := (hc 0).min (hc 2)
  have hβ : Continuous (fun p : XSpace => βX p.1) := (hc 1).min (hc 3)
  exact hβ.div (hα.add hβ) (fun p => (αX_add_βX_pos p).ne')

lemma abs_sub_le_dist_XSpace (q p : XSpace) (j : Fin 4) : |q.1 j - p.1 j| ≤ dist q p := by
  simpa [Real.dist_eq, Subtype.dist_eq] using dist_le_pi_dist q.1 p.1 j

lemma floor_eq_of_near {x y : ℝ} (h1 : (⌊x⌋ : ℝ) < x) (h2 : x < (⌊x⌋ : ℝ) + 1)
    (hxy : |y - x| < min (x - ⌊x⌋) ((⌊x⌋ : ℝ) + 1 - x)) : ⌊y⌋ = ⌊x⌋ := by
  rw [abs_lt] at hxy
  exact Int.floor_eq_iff.mpr
    ⟨by linarith [min_le_left (x - ⌊x⌋) ((⌊x⌋ : ℝ) + 1 - x)],
     by linarith [min_le_right (x - ⌊x⌋) ((⌊x⌋ : ℝ) + 1 - x)]⟩

noncomputable def fMap (p : XSpace) : Γ :=
  BGraph.mkEdge (⌊p.1 0⌋, ⌊p.1 2⌋) (⌊p.1 1⌋, ⌊p.1 3⌋) (tX p)

lemma continuous_fMap : Continuous fMap := by
  rw [Metric.continuous_iff]
  intro p ε hε
  have ht_cont := Metric.continuous_iff.mp continuous_tX p ε hε
  obtain ⟨δt, hδt_pos, hδt⟩ := ht_cont
  by_cases ht0 : (tX p : ℝ) = 0
  · have hβ0 : βX p.1 = 0 := by
      have := ht0; simp only [tX] at this
      exact (div_eq_zero_iff.mp this).resolve_right (αX_add_βX_pos p).ne'
    have hαpos : 0 < αX p.1 := by linarith [αX_add_βX_pos p]
    obtain ⟨hp0, hp2⟩ := (αX_pos_iff p.1).mp hαpos
    obtain ⟨ha1, ha2⟩ := floor_Ioo_of_not_mem_Zset hp0
    obtain ⟨hc1, hc2⟩ := floor_Ioo_of_not_mem_Zset hp2
    let δ1 := min (min (p.1 0 - ⌊p.1 0⌋) ((⌊p.1 0⌋ : ℝ) + 1 - p.1 0))
                  (min (p.1 2 - ⌊p.1 2⌋) ((⌊p.1 2⌋ : ℝ) + 1 - p.1 2))
    have hδ1 : 0 < δ1 := lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
    refine ⟨min δt δ1, lt_min hδt_pos hδ1, fun q hq => ?_⟩
    have hq_t : dist (tX q) (tX p) < ε := hδt q (lt_of_lt_of_le hq (min_le_left _ _))
    have hq_1 : dist q p < δ1 := lt_of_lt_of_le hq (min_le_right _ _)
    have hfl0 : ⌊q.1 0⌋ = ⌊p.1 0⌋ := floor_eq_of_near ha1 ha2
      (lt_of_le_of_lt (abs_sub_le_dist_XSpace q p 0) (lt_of_lt_of_le hq_1 (min_le_left _ _)))
    have hfl2 : ⌊q.1 2⌋ = ⌊p.1 2⌋ := floor_eq_of_near hc1 hc2
      (lt_of_le_of_lt (abs_sub_le_dist_XSpace q p 2) (lt_of_lt_of_le hq_1 (min_le_right _ _)))
    have hfp : fMap p = BGraph.left (⌊p.1 0⌋, ⌊p.1 2⌋) := by
      simp [fMap, BGraph.mkEdge, ht0]
    rw [hfp, fMap, hfl0, hfl2, dist_comm, BGraph.dist_left_mkEdge]
    have hqt' : |(tX q : ℝ) - 0| < ε := by simpa [Subtype.dist_eq, Real.dist_eq, ht0] using hq_t
    rwa [sub_zero, abs_of_nonneg (tX q).2.1] at hqt'
  · by_cases ht1 : (tX p : ℝ) = 1
    · have hα0 : αX p.1 = 0 := by
        have := ht1; simp only [tX] at this
        rw [div_eq_one_iff_eq (αX_add_βX_pos p).ne'] at this; linarith
      have hβpos : 0 < βX p.1 := by linarith [αX_add_βX_pos p]
      obtain ⟨hp1, hp3⟩ := (βX_pos_iff p.1).mp hβpos
      obtain ⟨hb1, hb2⟩ := floor_Ioo_of_not_mem_Zset hp1
      obtain ⟨hd1, hd2⟩ := floor_Ioo_of_not_mem_Zset hp3
      let δ1 := min (min (p.1 1 - ⌊p.1 1⌋) ((⌊p.1 1⌋ : ℝ) + 1 - p.1 1))
                    (min (p.1 3 - ⌊p.1 3⌋) ((⌊p.1 3⌋ : ℝ) + 1 - p.1 3))
      have hδ1 : 0 < δ1 := lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
      refine ⟨min δt δ1, lt_min hδt_pos hδ1, fun q hq => ?_⟩
      have hq_t : dist (tX q) (tX p) < ε := hδt q (lt_of_lt_of_le hq (min_le_left _ _))
      have hq_1 : dist q p < δ1 := lt_of_lt_of_le hq (min_le_right _ _)
      have hfl1 : ⌊q.1 1⌋ = ⌊p.1 1⌋ := floor_eq_of_near hb1 hb2
        (lt_of_le_of_lt (abs_sub_le_dist_XSpace q p 1) (lt_of_lt_of_le hq_1 (min_le_left _ _)))
      have hfl3 : ⌊q.1 3⌋ = ⌊p.1 3⌋ := floor_eq_of_near hd1 hd2
        (lt_of_le_of_lt (abs_sub_le_dist_XSpace q p 3) (lt_of_lt_of_le hq_1 (min_le_right _ _)))
      have hfp : fMap p = BGraph.right (⌊p.1 1⌋, ⌊p.1 3⌋) := by
        simp [fMap, BGraph.mkEdge, ht0, ht1]
      rw [hfp, fMap, hfl1, hfl3, dist_comm, BGraph.dist_right_mkEdge]
      have hqt' : |(tX q : ℝ) - 1| < ε := by simpa [Subtype.dist_eq, Real.dist_eq, ht1] using hq_t
      rw [abs_sub_comm, abs_of_nonneg (by linarith [(tX q).2.2])] at hqt'
      exact hqt'
    · have ht_pos : 0 < (tX p : ℝ) := lt_of_le_of_ne (tX p).2.1 (Ne.symm ht0)
      have ht_lt1 : (tX p : ℝ) < 1 := lt_of_le_of_ne (tX p).2.2 ht1
      have hβpos : 0 < βX p.1 := by
        by_contra hc; push_neg at hc
        have hβ0 : βX p.1 = 0 := le_antisymm hc (βX_nonneg p.1)
        exact ht0 (by simp [tX, hβ0])
      have hαpos : 0 < αX p.1 := by
        by_contra hc; push_neg at hc
        have hα0 : αX p.1 = 0 := le_antisymm hc (αX_nonneg p.1)
        exact ht1 (by simp [tX, hα0, div_self hβpos.ne'])
      obtain ⟨hp0, hp2⟩ := (αX_pos_iff p.1).mp hαpos
      obtain ⟨hp1, hp3⟩ := (βX_pos_iff p.1).mp hβpos
      have hbox : ∀ j : Fin 4, (⌊p.1 j⌋ : ℝ) < p.1 j ∧ p.1 j < (⌊p.1 j⌋ : ℝ) + 1 := by
        intro j; fin_cases j
        · exact floor_Ioo_of_not_mem_Zset hp0
        · exact floor_Ioo_of_not_mem_Zset hp1
        · exact floor_Ioo_of_not_mem_Zset hp2
        · exact floor_Ioo_of_not_mem_Zset hp3
      let δj : Fin 4 → ℝ := fun j => min (p.1 j - ⌊p.1 j⌋) ((⌊p.1 j⌋ : ℝ) + 1 - p.1 j)
      let δ1 := min (min (δj 0) (δj 1)) (min (δj 2) (δj 3))
      have hδj : ∀ j, 0 < δj j := fun j => lt_min (by linarith [(hbox j).1]) (by linarith [(hbox j).2])
      have hδ1 : 0 < δ1 := lt_min (lt_min (hδj 0) (hδj 1)) (lt_min (hδj 2) (hδj 3))
      refine ⟨min δt δ1, lt_min hδt_pos hδ1, fun q hq => ?_⟩
      have hq_t : dist (tX q) (tX p) < ε := hδt q (lt_of_lt_of_le hq (min_le_left _ _))
      have hq_1 : dist q p < δ1 := lt_of_lt_of_le hq (min_le_right _ _)
      have hfl : ∀ j : Fin 4, ⌊q.1 j⌋ = ⌊p.1 j⌋ := by
        intro j
        have hδle : δ1 ≤ δj j := by
          fin_cases j
          · exact (min_le_left _ _).trans (min_le_left _ _)
          · exact (min_le_left _ _).trans (min_le_right _ _)
          · exact (min_le_right _ _).trans (min_le_left _ _)
          · exact (min_le_right _ _).trans (min_le_right _ _)
        exact floor_eq_of_near (hbox j).1 (hbox j).2
          (lt_of_le_of_lt (abs_sub_le_dist_XSpace q p j) (lt_of_lt_of_le hq_1 hδle))
      simp only [fMap, hfl 0, hfl 1, hfl 2, hfl 3, BGraph.dist_edge_same]
      simpa [Subtype.dist_eq, Real.dist_eq] using hq_t

def uVec (ac : ℤ × ℤ) : Fin 4 → ℝ := ![(ac.1 : ℝ) + 1 / 2, 0, (ac.2 : ℝ) + 1 / 2, 0]
def vVec (bd : ℤ × ℤ) : Fin 4 → ℝ := ![0, (bd.1 : ℝ) + 1 / 2, 0, (bd.2 : ℝ) + 1 / 2]
def wVec (ac bd : ℤ × ℤ) : Fin 4 → ℝ :=
  ![(ac.1 : ℝ) + 1 / 2, (bd.1 : ℝ) + 1 / 2, (ac.2 : ℝ) + 1 / 2, (bd.2 : ℝ) + 1 / 2]

def gRaw : Γ → (Fin 4 → ℝ)
  | .left ac => uVec ac
  | .right bd => vVec bd
  | .edge ac bd t _ _ =>
      if t ≤ 1 / 4 then uVec ac
      else if t ≤ 1 / 2 then fun j => (2 - 4 * t) * uVec ac j + (4 * t - 1) * wVec ac bd j
      else if t ≤ 3 / 4 then fun j => (3 - 4 * t) * wVec ac bd j + (4 * t - 2) * vVec bd j
      else vVec bd

lemma gRaw_mem (z : Γ) : gRaw z ∈ (M₁ ∪ M₂ ∪ M₃ ∪ M₄)ᶜ := by
  cases z with
  | left ac =>
    rw [mem_X_iff]; left; exact ⟨half_not_mem_Zset ac.1, half_not_mem_Zset ac.2⟩
  | right bd =>
    rw [mem_X_iff]; right; exact ⟨half_not_mem_Zset bd.1, half_not_mem_Zset bd.2⟩
  | edge ac bd t ht0 ht1 =>
    simp only [gRaw]
    split_ifs with h1 h2 h3
    · rw [mem_X_iff]; left; exact ⟨half_not_mem_Zset ac.1, half_not_mem_Zset ac.2⟩
    · rw [mem_X_iff]; left
      have e0 : (2 - 4 * t) * uVec ac 0 + (4 * t - 1) * wVec ac bd 0 = (ac.1 : ℝ) + 1 / 2 := by
        simp [uVec, wVec]; ring
      have e2 : (2 - 4 * t) * uVec ac 2 + (4 * t - 1) * wVec ac bd 2 = (ac.2 : ℝ) + 1 / 2 := by
        simp [uVec, wVec]; ring
      rw [e0, e2]; exact ⟨half_not_mem_Zset ac.1, half_not_mem_Zset ac.2⟩
    · rw [mem_X_iff]; right
      have e1 : (3 - 4 * t) * wVec ac bd 1 + (4 * t - 2) * vVec bd 1 = (bd.1 : ℝ) + 1 / 2 := by
        simp [wVec, vVec]; ring
      have e3 : (3 - 4 * t) * wVec ac bd 3 + (4 * t - 2) * vVec bd 3 = (bd.2 : ℝ) + 1 / 2 := by
        simp [wVec, vVec]; ring
      rw [e1, e3]; exact ⟨half_not_mem_Zset bd.1, half_not_mem_Zset bd.2⟩
    · rw [mem_X_iff]; right; exact ⟨half_not_mem_Zset bd.1, half_not_mem_Zset bd.2⟩

def gMap (z : Γ) : XSpace := ⟨gRaw z, gRaw_mem z⟩

lemma continuous_gMap : Continuous gMap := by
  refine Continuous.subtype_mk ?_ _
  rw [Metric.continuous_iff]
  intro z ε hε
  cases z with
  | left ac =>
    refine ⟨1 / 4, by norm_num, fun q hq => ?_⟩
    have hlt : dist (BGraph.left ac) q < 1 / 2 := by rw [dist_comm]; linarith
    rcases BGraph.dist_left_lt_half hlt with rfl | ⟨bd, t, ht0, ht1, rfl, ht⟩
    · simp [hε]
    · have ht' : t < 1 / 4 := by
        have := BGraph.dist_left_mkEdge ac bd ⟨t, ht0.le, ht1.le⟩
        have heq : BGraph.mkEdge ac bd ⟨t, ht0.le, ht1.le⟩ = BGraph.edge ac bd t ht0 ht1 := by
          simp [BGraph.mkEdge, ht0.ne', ht1.ne]
        rw [heq] at this; rw [dist_comm] at hq; linarith
      rw [gRaw, gRaw, if_pos ht'.le, dist_self]; exact hε
  | right bd =>
    refine ⟨1 / 4, by norm_num, fun q hq => ?_⟩
    have hlt : dist (BGraph.right bd) q < 1 / 2 := by rw [dist_comm]; linarith
    rcases BGraph.dist_right_lt_half hlt with rfl | ⟨ac, t, ht0, ht1, rfl, ht⟩
    · simp [hε]
    · have ht' : 1 - t < 1 / 4 := by
        have := BGraph.dist_right_mkEdge ac bd ⟨t, ht0.le, ht1.le⟩
        have heq : BGraph.mkEdge ac bd ⟨t, ht0.le, ht1.le⟩ = BGraph.edge ac bd t ht0 ht1 := by
          simp [BGraph.mkEdge, ht0.ne', ht1.ne]
        rw [heq] at this; rw [dist_comm] at hq; linarith
      have ht34 : ¬ t ≤ 3 / 4 := by linarith
      have ht12 : ¬ t ≤ 1 / 2 := by linarith
      have ht14 : ¬ t ≤ 1 / 4 := by linarith
      rw [gRaw, gRaw, if_neg ht14, if_neg ht12, if_neg ht34, dist_self]; exact hε
  | edge ac bd t ht0 ht1 =>
    let line : ℝ → Fin 4 → ℝ := fun s =>
      if s ≤ 1 / 4 then uVec ac
      else if s ≤ 1 / 2 then fun j => (2 - 4 * s) * uVec ac j + (4 * s - 1) * wVec ac bd j
      else if s ≤ 3 / 4 then fun j => (3 - 4 * s) * wVec ac bd j + (4 * s - 2) * vVec bd j
      else vVec bd
    have hline_cont : Continuous line := by
      have hc1 : Continuous (fun _ : ℝ => uVec ac) := continuous_const
      have hc2 : Continuous (fun s : ℝ => fun j => (2 - 4 * s) * uVec ac j + (4 * s - 1) * wVec ac bd j) :=
        continuous_pi fun j => by fun_prop
      have hc3 : Continuous (fun s : ℝ => fun j => (3 - 4 * s) * wVec ac bd j + (4 * s - 2) * vVec bd j) :=
        continuous_pi fun j => by fun_prop
      have hc4 : Continuous (fun _ : ℝ => vVec bd) := continuous_const
      have h34 : Continuous (fun s : ℝ => if s ≤ 3 / 4 then
          (fun j => (3 - 4 * s) * wVec ac bd j + (4 * s - 2) * vVec bd j) else vVec bd) :=
        Continuous.if_le hc3 hc4 continuous_id continuous_const (fun s hs => by
          ext j; simp [hs]; ring)
      have h23 : Continuous (fun s : ℝ => if s ≤ 1 / 2 then
          (fun j => (2 - 4 * s) * uVec ac j + (4 * s - 1) * wVec ac bd j)
          else if s ≤ 3 / 4 then (fun j => (3 - 4 * s) * wVec ac bd j + (4 * s - 2) * vVec bd j)
          else vVec bd) :=
        Continuous.if_le hc2 h34 continuous_id continuous_const (fun s hs => by
          have : s ≤ 3 / 4 := by linarith
          ext j; rw [if_pos this]; simp only [hs]; ring)
      exact Continuous.if_le hc1 h23 continuous_id continuous_const (fun s hs => by
        have : s ≤ 1 / 2 := by linarith
        ext j; rw [if_pos this]; simp only [hs]; ring)
    obtain ⟨δ1, hδ1, hline⟩ := Metric.continuous_iff.mp hline_cont t ε hε
    refine ⟨min δ1 (min t (1 - t)), lt_min hδ1 (lt_min ht0 (by linarith)), fun q hq => ?_⟩
    have hq_min : dist (BGraph.edge ac bd t ht0 ht1) q < min t (1 - t) := by
      rw [dist_comm]; exact lt_of_lt_of_le hq (min_le_right _ _)
    obtain ⟨s, hs0, hs1, rfl, hts⟩ := BGraph.dist_edge_lt_min hq_min
    have hq_d1 : |s - t| < δ1 := by
      have h1 : dist (BGraph.edge ac bd s hs0 hs1) (BGraph.edge ac bd t ht0 ht1) < δ1 :=
        lt_of_lt_of_le hq (min_le_left _ _)
      change BGraph.bdist _ _ < δ1 at h1
      simpa [BGraph.bdist] using h1
    exact hline s (by simpa [Real.dist_eq] using hq_d1)

lemma fMap_u₀ : fMap u₀ = BGraph.left (0, 0) := by
  have hβ : βX u₀.1 = 0 := by simp [βX, δZ, u₀, u₀Vec]
  have ht : (tX u₀ : ℝ) = 0 := by simp [tX, hβ]
  have hf0 : ⌊u₀.1 0⌋ = 0 := by
    simp only [u₀, u₀Vec, Matrix.cons_val_zero]; exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hf2 : ⌊u₀.1 2⌋ = 0 := by
    simp only [u₀, u₀Vec, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  simp [fMap, BGraph.mkEdge, ht, hf0, hf2]

lemma gMap_left_zero : gMap (BGraph.left (0, 0)) = u₀ := by
  ext j; fin_cases j <;> simp [gMap, gRaw, uVec, u₀, u₀Vec]

lemma straight_homotopy_mem (s : I) (p : XSpace) :
    (fun j => (1 - (s : ℝ)) * p.1 j + (s : ℝ) * (gMap (fMap p)).1 j) ∈ (M₁ ∪ M₂ ∪ M₃ ∪ M₄)ᶜ := by
  have hs0 : 0 ≤ (s : ℝ) := s.2.1
  have hs1 : (s : ℝ) ≤ 1 := s.2.2
  by_cases hhalf : (tX p : ℝ) ≤ 1 / 2
  · have hαpos : 0 < αX p.1 := by
      have hsum := αX_add_βX_pos p
      have hle : βX p.1 ≤ (1 / 2 : ℝ) * (αX p.1 + βX p.1) := by
        have := (div_le_iff₀ hsum).mp hhalf; linarith
      linarith
    obtain ⟨hp0, hp2⟩ := (αX_pos_iff p.1).mp hαpos
    obtain ⟨ha1, ha2⟩ := floor_Ioo_of_not_mem_Zset hp0
    obtain ⟨hc1, hc2⟩ := floor_Ioo_of_not_mem_Zset hp2
    have hgf0 : (gMap (fMap p)).1 0 = (⌊p.1 0⌋ : ℝ) + 1 / 2 := by
      dsimp only [gMap, fMap, BGraph.mkEdge]
      split_ifs with h0 h1
      · simp [gRaw, uVec]
      · linarith
      · dsimp only [gRaw]
        by_cases h2 : (tX p : ℝ) ≤ 1 / 4
        · rw [if_pos h2]; simp [uVec]
        · rw [if_neg h2, if_pos hhalf]; simp [uVec, wVec]; ring
    have hgf2 : (gMap (fMap p)).1 2 = (⌊p.1 2⌋ : ℝ) + 1 / 2 := by
      dsimp only [gMap, fMap, BGraph.mkEdge]
      split_ifs with h0 h1
      · simp [gRaw, uVec]
      · linarith
      · dsimp only [gRaw]
        by_cases h2 : (tX p : ℝ) ≤ 1 / 4
        · rw [if_pos h2]; simp [uVec]
        · rw [if_neg h2, if_pos hhalf]; simp [uVec, wVec]; ring
    rw [mem_X_iff]; left
    have hgf0a : (⌊p.1 0⌋ : ℝ) < (gMap (fMap p)).1 0 := by rw [hgf0]; linarith
    have hgf0b : (gMap (fMap p)).1 0 < (⌊p.1 0⌋ : ℝ) + 1 := by rw [hgf0]; linarith
    have hgf2a : (⌊p.1 2⌋ : ℝ) < (gMap (fMap p)).1 2 := by rw [hgf2]; linarith
    have hgf2b : (gMap (fMap p)).1 2 < (⌊p.1 2⌋ : ℝ) + 1 := by rw [hgf2]; linarith
    have c0 := convex_Ioo hs0 hs1 ha1 ha2 hgf0a hgf0b
    have c2 := convex_Ioo hs0 hs1 hc1 hc2 hgf2a hgf2b
    exact ⟨not_mem_Zset_of_Ioo c0.1 c0.2, not_mem_Zset_of_Ioo c2.1 c2.2⟩
  · push_neg at hhalf
    have hβpos : 0 < βX p.1 := by
      have hsum := αX_add_βX_pos p
      have hgt : (1 / 2 : ℝ) * (αX p.1 + βX p.1) < βX p.1 := by
        have := (lt_div_iff₀ hsum).mp hhalf; linarith
      linarith
    obtain ⟨hp1, hp3⟩ := (βX_pos_iff p.1).mp hβpos
    obtain ⟨hb1, hb2⟩ := floor_Ioo_of_not_mem_Zset hp1
    obtain ⟨hd1, hd2⟩ := floor_Ioo_of_not_mem_Zset hp3
    have hgf1 : (gMap (fMap p)).1 1 = (⌊p.1 1⌋ : ℝ) + 1 / 2 := by
      dsimp only [gMap, fMap, BGraph.mkEdge]
      split_ifs with h0 h1
      · linarith
      · simp [gRaw, vVec]
      · dsimp only [gRaw]
        rw [if_neg (by linarith), if_neg (by linarith)]
        split_ifs with h4
        · simp [wVec, vVec]; ring
        · simp [vVec]
    have hgf3 : (gMap (fMap p)).1 3 = (⌊p.1 3⌋ : ℝ) + 1 / 2 := by
      dsimp only [gMap, fMap, BGraph.mkEdge]
      split_ifs with h0 h1
      · linarith
      · simp [gRaw, vVec]
      · dsimp only [gRaw]
        rw [if_neg (by linarith), if_neg (by linarith)]
        split_ifs with h4
        · simp [wVec, vVec]; ring
        · simp [vVec]
    rw [mem_X_iff]; right
    have hgf1a : (⌊p.1 1⌋ : ℝ) < (gMap (fMap p)).1 1 := by rw [hgf1]; linarith
    have hgf1b : (gMap (fMap p)).1 1 < (⌊p.1 1⌋ : ℝ) + 1 := by rw [hgf1]; linarith
    have hgf3a : (⌊p.1 3⌋ : ℝ) < (gMap (fMap p)).1 3 := by rw [hgf3]; linarith
    have hgf3b : (gMap (fMap p)).1 3 < (⌊p.1 3⌋ : ℝ) + 1 := by rw [hgf3]; linarith
    have c1 := convex_Ioo hs0 hs1 hb1 hb2 hgf1a hgf1b
    have c3 := convex_Ioo hs0 hs1 hd1 hd2 hgf3a hgf3b
    exact ⟨not_mem_Zset_of_Ioo c1.1 c1.2, not_mem_Zset_of_Ioo c3.1 c3.2⟩

/-! ### Section 3: Universal covering tree T of Γ, contraction, and local isometry -/

abbrev Vtx := (ℤ × ℤ) ⊕ (ℤ × ℤ)

def rootVtx : Vtx := Sum.inl (0, 0)

def adjVtx : Vtx → Vtx → Prop
  | .inl _, .inr _ => True
  | .inr _, .inl _ => True
  | _, _ => False

instance : DecidableRel adjVtx := fun u v => by
  cases u <;> cases v <;> simp only [adjVtx] <;> infer_instance

/-- A reduced walk in K_{ℤ², ℤ²} starting from `rootVtx`, stored as the list of visited vertices
after `rootVtx` in root-to-tip order. -/
def isReducedAux : Vtx → Option Vtx → List Vtx → Prop
  | _, _, [] => True
  | cur, prev, v :: rest =>
      adjVtx cur v ∧ (∀ p, prev = some p → v ≠ p) ∧ isReducedAux v (some cur) rest

def IsReduced (w : List Vtx) : Prop := isReducedAux rootVtx none w

abbrev TVtx := {w : List Vtx // IsReduced w}

def tipAux : Vtx → List Vtx → Vtx
  | cur, [] => cur
  | _, v :: rest => tipAux v rest

def tip (w : List Vtx) : Vtx := tipAux rootVtx w

def prevTipAux : Vtx → Option Vtx → List Vtx → Option Vtx
  | _, prev, [] => prev
  | cur, _, v :: rest => prevTipAux v (some cur) rest

def prevTip (w : List Vtx) : Option Vtx := prevTipAux rootVtx none w

lemma tipAux_append (cur : Vtx) (w : List Vtx) (v : Vtx) :
    tipAux cur (w ++ [v]) = v := by
  induction w generalizing cur with
  | nil => rfl
  | cons x xs ih => exact ih x

lemma prevTipAux_append (cur : Vtx) (prev : Option Vtx) (w : List Vtx) (v : Vtx) :
    prevTipAux cur prev (w ++ [v]) = some (tipAux cur w) := by
  induction w generalizing cur prev with
  | nil => rfl
  | cons x xs ih => exact ih x (some cur)

lemma isReducedAux_append_singleton {cur : Vtx} {prev : Option Vtx} {w : List Vtx} {v : Vtx} :
    isReducedAux cur prev (w ++ [v]) ↔
      isReducedAux cur prev w ∧ adjVtx (tipAux cur w) v ∧
      (∀ p, prevTipAux cur prev w = some p → v ≠ p) := by
  induction w generalizing cur prev with
  | nil =>
    simp [isReducedAux, tipAux, prevTipAux]
  | cons x xs ih =>
    simp only [List.cons_append, isReducedAux, tipAux, prevTipAux, ih]
    tauto

lemma isReduced_append_singleton {w : List Vtx} {v : Vtx} :
    IsReduced (w ++ [v]) ↔
      IsReduced w ∧ adjVtx (tip w) v ∧ (∀ p, prevTip w = some p → v ≠ p) :=
  isReducedAux_append_singleton

lemma isReducedAux_take (cur : Vtx) (prev : Option Vtx) (w : List Vtx) (k : ℕ)
    (hw : isReducedAux cur prev w) : isReducedAux cur prev (w.take k) := by
  induction w generalizing cur prev k with
  | nil => simp [isReducedAux]
  | cons x xs ih =>
    cases k with
    | zero => simp [isReducedAux]
    | succ k' =>
      rcases hw with ⟨h1, h2, h3⟩
      exact ⟨h1, h2, ih x (some cur) k' h3⟩

lemma isReduced_take {w : List Vtx} (hw : IsReduced w) (k : ℕ) : IsReduced (w.take k) :=
  isReducedAux_take rootVtx none w k hw

lemma adjVtx_dropLast_last {w : List Vtx} (hw : IsReduced w) (hne : w ≠ []) :
    adjVtx (tip w.dropLast) (tip w) := by
  have heq : w.dropLast ++ [w.getLast hne] = w := List.dropLast_append_getLast hne
  have hr : IsReduced (w.dropLast ++ [w.getLast hne]) := heq.symm ▸ hw
  obtain ⟨_, hadj, _⟩ := isReduced_append_singleton.mp hr
  have htip : tip w = w.getLast hne := by
    conv_lhs => rw [← heq]
    exact tipAux_append rootVtx w.dropLast (w.getLast hne)
  rwa [htip]

lemma tip_dropLast_eq_prevTip {w : List Vtx} (hne : w ≠ []) :
    prevTip w = some (tip w.dropLast) := by
  have heq : w.dropLast ++ [w.getLast hne] = w := List.dropLast_append_getLast hne
  conv_lhs => rw [← heq]
  exact prevTipAux_append rootVtx none w.dropLast (w.getLast hne)

lemma isReduced_dropLast {w : List Vtx} (hw : IsReduced w) : IsReduced w.dropLast := by
  rw [List.dropLast_eq_take]; exact isReduced_take hw _

/-- Longest common prefix length of two lists. -/
def lcp {α : Type} [DecidableEq α] : List α → List α → ℕ
  | x :: xs, y :: ys => if x = y then 1 + lcp xs ys else 0
  | _, _ => 0

lemma lcp_self {α : Type} [DecidableEq α] (u : List α) : lcp u u = u.length := by
  induction u with
  | nil => rfl
  | cons x xs ih => simp [lcp, ih]; omega

lemma lcp_comm {α : Type} [DecidableEq α] (u v : List α) : lcp u v = lcp v u := by
  induction u generalizing v with
  | nil => cases v <;> rfl
  | cons x xs ih =>
    cases v with
    | nil => rfl
    | cons y ys =>
      simp only [lcp]
      by_cases h : x = y
      · rw [if_pos h, if_pos h.symm, ih]
      · rw [if_neg h, if_neg (Ne.symm h)]

lemma lcp_le_left {α : Type} [DecidableEq α] (u v : List α) : lcp u v ≤ u.length := by
  induction u generalizing v with
  | nil => simp [lcp]
  | cons x xs ih =>
    cases v with
    | nil => simp [lcp]
    | cons y ys =>
      simp only [lcp, List.length_cons]
      split_ifs
      · have := ih ys; omega
      · omega

lemma lcp_le_right {α : Type} [DecidableEq α] (u v : List α) : lcp u v ≤ v.length := by
  rw [lcp_comm]; exact lcp_le_left v u

lemma min_lcp_le {α : Type} [DecidableEq α] (u v w : List α) :
    min (lcp u v) (lcp v w) ≤ lcp u w := by
  induction u generalizing v w with
  | nil => simp [lcp]
  | cons x xs ih =>
    cases v with
    | nil => simp [lcp]
    | cons y ys =>
      cases w with
      | nil => simp [lcp]
      | cons z zs =>
        simp only [lcp]
        by_cases h1 : x = y
        · by_cases h2 : y = z
          · rw [if_pos h1, if_pos h2, if_pos (h1.trans h2)]
            have := ih ys zs; omega
          · rw [if_neg h2]; omega
        · rw [if_neg h1]; omega

lemma lcp_append_singleton_self {α : Type} [DecidableEq α] (u : List α) (v : α) :
    lcp u (u ++ [v]) = u.length := by
  induction u with
  | nil => rfl
  | cons x xs ih => simp [lcp, ih]; omega

lemma lcp_eq_length_iff {α : Type} [DecidableEq α] {u v : List α}
    (hlen : u.length = v.length) (hlcp : lcp u v = u.length) : u = v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons x xs ih =>
    cases v with
    | nil => simp at hlen
    | cons y ys =>
      simp only [lcp, List.length_cons] at hlcp hlen
      split_ifs at hlcp with hxy
      · subst hxy; congr 1; exact ih (by omega) (by omega)

def tvdist (u v : TVtx) : ℝ :=
  ((u.1.length + v.1.length - 2 * lcp u.1 v.1 : ℕ) : ℝ)

lemma tvdist_eq_sub (u v : TVtx) :
    tvdist u v = (u.1.length : ℝ) + (v.1.length : ℝ) - 2 * (lcp u.1 v.1 : ℝ) := by
  have h1 := lcp_le_left u.1 v.1
  have h2 := lcp_le_right u.1 v.1
  unfold tvdist
  have hle : 2 * lcp u.1 v.1 ≤ u.1.length + v.1.length := by omega
  rw [Nat.cast_sub hle]; push_cast; ring

lemma tvdist_self (u : TVtx) : tvdist u u = 0 := by
  rw [tvdist_eq_sub, lcp_self]; ring

lemma tvdist_symm (u v : TVtx) : tvdist u v = tvdist v u := by
  rw [tvdist_eq_sub, tvdist_eq_sub, lcp_comm]; ring

lemma tvdist_nonneg (u v : TVtx) : 0 ≤ tvdist u v := Nat.cast_nonneg _

lemma tvdist_eq_zero {u v : TVtx} (h : tvdist u v = 0) : u = v := by
  have h1 := lcp_le_left u.1 v.1
  have h2 := lcp_le_right u.1 v.1
  rw [tvdist_eq_sub] at h
  have hl : (u.1.length : ℕ) + v.1.length = 2 * lcp u.1 v.1 := by
    exact_mod_cast (by push_cast; linarith : ((u.1.length + v.1.length : ℕ) : ℝ) = ((2 * lcp u.1 v.1 : ℕ) : ℝ))
  have hlen : u.1.length = v.1.length := by omega
  have hlcp : lcp u.1 v.1 = u.1.length := by omega
  exact Subtype.ext (lcp_eq_length_iff hlen hlcp)

lemma tvdist_triangle (u v w : TVtx) : tvdist u w ≤ tvdist u v + tvdist v w := by
  rw [tvdist_eq_sub, tvdist_eq_sub, tvdist_eq_sub]
  have h1 := lcp_le_right u.1 v.1
  have h2 := lcp_le_left v.1 w.1
  have h3 := min_lcp_le u.1 v.1 w.1
  have hminR : min (lcp u.1 v.1 : ℝ) (lcp v.1 w.1 : ℝ) ≤ (lcp u.1 w.1 : ℝ) := by
    rw [← Nat.cast_min]; exact_mod_cast h3
  have h1' : (lcp u.1 v.1 : ℝ) ≤ (v.1.length : ℝ) := by exact_mod_cast h1
  have h2' : (lcp v.1 w.1 : ℝ) ≤ (v.1.length : ℝ) := by exact_mod_cast h2
  rcases le_total (lcp u.1 v.1 : ℝ) (lcp v.1 w.1 : ℝ) with h | h
  · rw [min_eq_left h] at hminR; linarith
  · rw [min_eq_right h] at hminR; linarith

/-- Points of the universal covering tree T: either a vertex w, or an interior point on the edge
from parent w to child w ++ [v]. -/
inductive UTree where
  | vtx (w : TVtx)
  | edge (w : TVtx) (v : Vtx) (hv : IsReduced (w.1 ++ [v])) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)

namespace UTree

def root : UTree := .vtx ⟨[], trivial⟩

def childVtx (w : TVtx) (v : Vtx) (hv : IsReduced (w.1 ++ [v])) : TVtx := ⟨w.1 ++ [v], hv⟩

def end1 : UTree → TVtx
  | .vtx w => w
  | .edge w _ _ _ _ _ => w

def end2 : UTree → TVtx
  | .vtx w => w
  | .edge w v hv _ _ _ => childVtx w v hv

def wt1 : UTree → ℝ
  | .vtx _ => 0
  | .edge _ _ _ t _ _ => t

def wt2 : UTree → ℝ
  | .vtx _ => 0
  | .edge _ _ _ t _ _ => 1 - t

lemma wt1_nonneg (p : UTree) : 0 ≤ wt1 p := by
  cases p with
  | vtx _ => rfl
  | edge _ _ _ _ ht0 _ => exact ht0.le

lemma wt2_nonneg (p : UTree) : 0 ≤ wt2 p := by
  cases p with
  | vtx _ => rfl
  | edge _ _ _ _ _ ht1 => simp [wt2]; linarith

lemma tvdist_end_eq (p : UTree) : tvdist (end1 p) (end2 p) = wt1 p + wt2 p := by
  cases p with
  | vtx w => simp [end1, end2, wt1, wt2, tvdist_self]
  | edge w v hv t ht0 ht1 =>
    simp only [end1, end2, childVtx, wt1, wt2, tvdist_eq_sub, List.length_append,
      List.length_singleton, lcp_append_singleton_self]
    push_cast; ring

def crossDist (p q : UTree) : ℝ :=
  min (min (wt1 p + tvdist (end1 p) (end1 q) + wt1 q)
           (wt1 p + tvdist (end1 p) (end2 q) + wt2 q))
      (min (wt2 p + tvdist (end2 p) (end1 q) + wt1 q)
           (wt2 p + tvdist (end2 p) (end2 q) + wt2 q))

def tdist (p q : UTree) : ℝ :=
  match p, q with
  | .edge w v _ t _ _, .edge w' v' _ s _ _ =>
      if w = w' ∧ v = v' then |t - s| else crossDist p q
  | _, _ => crossDist p q

lemma crossDist_symm (p q : UTree) : crossDist p q = crossDist q p := by
  unfold crossDist
  have h1 : wt1 p + tvdist (end1 p) (end1 q) + wt1 q = wt1 q + tvdist (end1 q) (end1 p) + wt1 p := by
    rw [tvdist_symm]; ring
  have h2 : wt1 p + tvdist (end1 p) (end2 q) + wt2 q = wt2 q + tvdist (end2 q) (end1 p) + wt1 p := by
    rw [tvdist_symm]; ring
  have h3 : wt2 p + tvdist (end2 p) (end1 q) + wt1 q = wt1 q + tvdist (end1 q) (end2 p) + wt2 p := by
    rw [tvdist_symm]; ring
  have h4 : wt2 p + tvdist (end2 p) (end2 q) + wt2 q = wt2 q + tvdist (end2 q) (end2 p) + wt2 p := by
    rw [tvdist_symm]; ring
  rw [h1, h2, h3, h4]
  simp only [min_assoc, min_comm, min_left_comm]

lemma crossDist_triangle (p q r : UTree) : crossDist p r ≤ crossDist p q + crossDist q r := by
  have h12 : tvdist (end1 q) (end2 q) ≤ wt1 q + wt2 q := (tvdist_end_eq q).le
  have h21 : tvdist (end2 q) (end1 q) ≤ wt2 q + wt1 q := by rw [tvdist_symm]; linarith
  have h01 : tvdist (end1 q) (end1 q) ≤ wt1 q + wt1 q := by rw [tvdist_self]; linarith [wt1_nonneg q]
  have h02 : tvdist (end2 q) (end2 q) ≤ wt2 q + wt2 q := by rw [tvdist_self]; linarith [wt2_nonneg q]
  have step : ∀ (ep er eq1 eq2 : TVtx) (wp wr wq1 wq2 : ℝ),
      tvdist eq1 eq2 ≤ wq1 + wq2 →
      wp + tvdist ep er + wr ≤ (wp + tvdist ep eq1 + wq1) + (wq2 + tvdist eq2 er + wr) := by
    intro ep er eq1 eq2 wp wr wq1 wq2 hq
    linarith [tvdist_triangle ep eq1 er, tvdist_triangle eq1 eq2 er]
  have h11 : crossDist p r ≤ wt1 p + tvdist (end1 p) (end1 r) + wt1 r :=
    (min_le_left _ _).trans (min_le_left _ _)
  have h12r : crossDist p r ≤ wt1 p + tvdist (end1 p) (end2 r) + wt2 r :=
    (min_le_left _ _).trans (min_le_right _ _)
  have h21r : crossDist p r ≤ wt2 p + tvdist (end2 p) (end1 r) + wt1 r :=
    (min_le_right _ _).trans (min_le_left _ _)
  have h22r : crossDist p r ≤ wt2 p + tvdist (end2 p) (end2 r) + wt2 r :=
    (min_le_right _ _).trans (min_le_right _ _)
  conv_rhs => unfold crossDist
  rw [min_add, min_add, min_add]
  refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
  all_goals rw [add_min, add_min, add_min]; refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
  · linarith [h11, step (end1 p) (end1 r) (end1 q) (end1 q) (wt1 p) (wt1 r) (wt1 q) (wt1 q) h01]
  · linarith [h12r, step (end1 p) (end2 r) (end1 q) (end1 q) (wt1 p) (wt2 r) (wt1 q) (wt1 q) h01]
  · linarith [h11, step (end1 p) (end1 r) (end1 q) (end2 q) (wt1 p) (wt1 r) (wt1 q) (wt2 q) h12]
  · linarith [h12r, step (end1 p) (end2 r) (end1 q) (end2 q) (wt1 p) (wt2 r) (wt1 q) (wt2 q) h12]
  · linarith [h11, step (end1 p) (end1 r) (end2 q) (end1 q) (wt1 p) (wt1 r) (wt2 q) (wt1 q) h21]
  · linarith [h12r, step (end1 p) (end2 r) (end2 q) (end1 q) (wt1 p) (wt2 r) (wt2 q) (wt1 q) h21]
  · linarith [h11, step (end1 p) (end1 r) (end2 q) (end2 q) (wt1 p) (wt1 r) (wt2 q) (wt2 q) h02]
  · linarith [h12r, step (end1 p) (end2 r) (end2 q) (end2 q) (wt1 p) (wt2 r) (wt2 q) (wt2 q) h02]
  · linarith [h21r, step (end2 p) (end1 r) (end1 q) (end1 q) (wt2 p) (wt1 r) (wt1 q) (wt1 q) h01]
  · linarith [h22r, step (end2 p) (end2 r) (end1 q) (end1 q) (wt2 p) (wt2 r) (wt1 q) (wt1 q) h01]
  · linarith [h21r, step (end2 p) (end1 r) (end1 q) (end2 q) (wt2 p) (wt1 r) (wt1 q) (wt2 q) h12]
  · linarith [h22r, step (end2 p) (end2 r) (end1 q) (end2 q) (wt2 p) (wt2 r) (wt1 q) (wt2 q) h12]
  · linarith [h21r, step (end2 p) (end1 r) (end2 q) (end1 q) (wt2 p) (wt1 r) (wt2 q) (wt1 q) h21]
  · linarith [h22r, step (end2 p) (end2 r) (end2 q) (end1 q) (wt2 p) (wt2 r) (wt2 q) (wt1 q) h21]
  · linarith [h21r, step (end2 p) (end1 r) (end2 q) (end2 q) (wt2 p) (wt1 r) (wt2 q) (wt2 q) h02]
  · linarith [h22r, step (end2 p) (end2 r) (end2 q) (end2 q) (wt2 p) (wt2 r) (wt2 q) (wt2 q) h02]

lemma tdist_le_crossDist (p q : UTree) : tdist p q ≤ crossDist p q := by
  cases p with
  | vtx _ => exact le_rfl
  | edge w v hv t ht0 ht1 =>
    cases q with
    | vtx _ => exact le_rfl
    | edge w' v' hv' s hs0 hs1 =>
      simp only [tdist]
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩
        unfold crossDist
        have h12 : tvdist w (childVtx w v hv) = 1 := by
          have := tvdist_end_eq (.edge w v hv t ht0 ht1)
          simp only [end1, end2, wt1, wt2] at this; linarith
        have h21 : tvdist (childVtx w v hv) w = 1 := by rw [tvdist_symm, h12]
        simp only [end1, end2, wt1, wt2, tvdist_self, h12, h21]
        refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
        all_goals rw [abs_le] <;> constructor <;> linarith
      · exact le_rfl

lemma crossDist_edge_lip {w v hv} {t s : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hs0 : 0 < s) (hs1 : s < 1) (r : UTree) :
    crossDist (.edge w v hv t ht0 ht1) r ≤ |t - s| + crossDist (.edge w v hv s hs0 hs1) r := by
  have h1 : t ≤ |t - s| + s := by linarith [le_abs_self (t - s)]
  have h2 : 1 - t ≤ |t - s| + (1 - s) := by linarith [neg_le_abs (t - s)]
  unfold crossDist
  simp only [end1, end2, wt1, wt2]
  rw [add_min, add_min, add_min]
  exact min_le_min (min_le_min (by linarith) (by linarith)) (min_le_min (by linarith) (by linarith))

lemma tdist_self (p : UTree) : tdist p p = 0 := by
  cases p with
  | vtx w => simp [tdist, crossDist, end1, end2, wt1, wt2, tvdist_self]
  | edge w v hv t ht0 ht1 => simp [tdist]

lemma tdist_symm (p q : UTree) : tdist p q = tdist q p := by
  cases p with
  | vtx _ => cases q <;> exact crossDist_symm _ _
  | edge w v hv t ht0 ht1 =>
    cases q with
    | vtx _ => exact crossDist_symm _ _
    | edge w' v' hv' s hs0 hs1 =>
      simp only [tdist]
      by_cases h : w = w' ∧ v = v'
      · have h' : w' = w ∧ v' = v := ⟨h.1.symm, h.2.symm⟩
        rw [if_pos h, if_pos h', abs_sub_comm]
      · have h' : ¬ (w' = w ∧ v' = v) := fun ⟨h1, h2⟩ => h ⟨h1.symm, h2.symm⟩
        rw [if_neg h, if_neg h']
        exact crossDist_symm _ _

lemma tdist_eq_zero {p q : UTree} (h : tdist p q = 0) : p = q := by
  cases p with
  | vtx w =>
    cases q with
    | vtx w' =>
      simp only [tdist, crossDist, end1, end2, wt1, wt2, zero_add, add_zero, min_self] at h
      exact congrArg UTree.vtx (tvdist_eq_zero h)
    | edge w' v' hv' s hs0 hs1 =>
      simp only [tdist, crossDist, end1, end2, wt1, wt2, zero_add, min_self] at h
      have h1 : 0 < tvdist w w' + s := by linarith [tvdist_nonneg w w']
      have h2 : 0 < tvdist w (childVtx w' v' hv') + (1 - s) := by
        linarith [tvdist_nonneg w (childVtx w' v' hv')]
      linarith [lt_min h1 h2]
  | edge w v hv t ht0 ht1 =>
    cases q with
    | vtx w' =>
      rw [tdist_symm] at h
      simp only [tdist, crossDist, end1, end2, wt1, wt2, zero_add, min_self] at h
      have h1 : 0 < tvdist w' w + t := by linarith [tvdist_nonneg w' w]
      have h2 : 0 < tvdist w' (childVtx w v hv) + (1 - t) := by
        linarith [tvdist_nonneg w' (childVtx w v hv)]
      linarith [lt_min h1 h2]
    | edge w' v' hv' s hs0 hs1 =>
      simp only [tdist] at h
      split_ifs at h with heq
      · rcases heq with ⟨rfl, rfl⟩
        have hts : t = s := sub_eq_zero.mp (abs_eq_zero.mp h)
        subst hts; rfl
      · exfalso
        have hpos : 0 < crossDist (.edge w v hv t ht0 ht1) (.edge w' v' hv' s hs0 hs1) := by
          unfold crossDist
          simp only [end1, end2, wt1, wt2]
          refine lt_min (lt_min ?_ ?_) (lt_min ?_ ?_)
          all_goals linarith [tvdist_nonneg w w', tvdist_nonneg w (childVtx w' v' hv'),
            tvdist_nonneg (childVtx w v hv) w', tvdist_nonneg (childVtx w v hv) (childVtx w' v' hv')]
        linarith

lemma tdist_triangle (p q r : UTree) : tdist p r ≤ tdist p q + tdist q r := by
  by_cases hpq : tdist p q = crossDist p q
  · by_cases hqr : tdist q r = crossDist q r
    · rw [hpq, hqr]; exact (tdist_le_crossDist p r).trans (crossDist_triangle p q r)
    · cases q with
      | vtx _ => exact absurd rfl hqr
      | edge w v hv s hs0 hs1 =>
        cases r with
        | vtx _ => exact absurd rfl hqr
        | edge w' v' hv' u hu0 hu1 =>
          have hab : w = w' ∧ v = v' := by by_contra hc; exact hqr (by simp [tdist, hc])
          rcases hab with ⟨rfl, rfl⟩
          have hqr' : tdist (.edge w v hv s hs0 hs1) (.edge w v hv' u hu0 hu1) = |s - u| := by simp [tdist]
          rw [hpq, hqr']
          have := crossDist_edge_lip (w := w) (v := v) (hv := hv) hu0 hu1 hs0 hs1 p
          rw [crossDist_symm, crossDist_symm (.edge w v hv s hs0 hs1), abs_sub_comm] at this
          exact (tdist_le_crossDist p _).trans (by linarith)
  · cases p with
    | vtx _ => exact absurd rfl hpq
    | edge w v hv t ht0 ht1 =>
      cases q with
      | vtx _ => exact absurd rfl hpq
      | edge w' v' hv' s hs0 hs1 =>
        have hab : w = w' ∧ v = v' := by by_contra hc; exact hpq (by simp [tdist, hc])
        rcases hab with ⟨rfl, rfl⟩
        have hpq' : tdist (.edge w v hv t ht0 ht1) (.edge w v hv' s hs0 hs1) = |t - s| := by simp [tdist]
        rw [hpq']
        cases r with
        | edge w'' v'' hv'' u hu0 hu1 =>
          by_cases h2 : w = w'' ∧ v = v''
          · rcases h2 with ⟨rfl, rfl⟩
            simp only [tdist, and_self, ↓reduceIte]
            exact abs_sub_le t s u
          · have hpr : tdist (.edge w v hv t ht0 ht1) (.edge w'' v'' hv'' u hu0 hu1) =
                crossDist (.edge w v hv t ht0 ht1) (.edge w'' v'' hv'' u hu0 hu1) := by simp [tdist, h2]
            have hqr : tdist (.edge w v hv' s hs0 hs1) (.edge w'' v'' hv'' u hu0 hu1) =
                crossDist (.edge w v hv' s hs0 hs1) (.edge w'' v'' hv'' u hu0 hu1) := by simp [tdist, h2]
            rw [hpr, hqr]
            exact crossDist_edge_lip ht0 ht1 hs0 hs1 _
        | vtx _ => exact (tdist_le_crossDist _ _).trans (crossDist_edge_lip ht0 ht1 hs0 hs1 _)

noncomputable instance instMetricSpace : MetricSpace UTree where
  dist := tdist
  dist_self := tdist_self
  dist_comm := tdist_symm
  dist_triangle := tdist_triangle
  eq_of_dist_eq_zero := tdist_eq_zero

/-- Height (distance from root) of a point in UTree. -/
def height : UTree → ℝ
  | .vtx w => (w.1.length : ℝ)
  | .edge w _ _ t _ _ => (w.1.length : ℝ) + t

lemma height_nonneg (p : UTree) : 0 ≤ height p := by
  cases p with
  | vtx w => exact Nat.cast_nonneg _
  | edge w _ _ t ht0 _ => simp [height]; linarith [Nat.cast_nonneg (α := ℝ) w.1.length]

/-- The full path of a point in UTree (for an edge, the child's path). -/
def fullPath : UTree → TVtx
  | .vtx w => w
  | .edge w v hv _ _ _ => childVtx w v hv

/-- Move to height `h` along the geodesic from `root` to `w` (assuming `0 ≤ h ≤ w.1.length`). -/
noncomputable def atHeight (w : TVtx) (h : ℝ) : UTree :=
  if hle : h ≤ 0 then root
  else if hge : (w.1.length : ℝ) ≤ h then .vtx w
  else
    let m : ℕ := Nat.floor h
    have hm_lt : m < w.1.length := by
      have h1 : (m : ℝ) ≤ h := Nat.floor_le (by linarith)
      exact_mod_cast (lt_of_le_of_lt h1 (lt_of_not_ge hge))
    let pref : TVtx := ⟨w.1.take m, isReduced_take w.2 m⟩
    let v : Vtx := w.1[m]
    have hpref_v : pref.1 ++ [v] = w.1.take (m + 1) :=
      (List.take_succ_eq_append_getElem hm_lt).symm
    have hv : IsReduced (pref.1 ++ [v]) := by rw [hpref_v]; exact isReduced_take w.2 (m + 1)
    if hzero : h = (m : ℝ) then .vtx pref
    else .edge pref v hv (h - (m : ℝ))
      (sub_pos.mpr (lt_of_le_of_ne (Nat.floor_le (by linarith)) (Ne.symm hzero)))
      (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one h))

lemma atHeight_zero (w : TVtx) : atHeight w 0 = root := by simp [atHeight]

lemma atHeight_self (p : UTree) : atHeight (fullPath p) (height p) = p := by
  cases p with
  | vtx w =>
    simp only [fullPath, height, atHeight]
    by_cases h0 : (w.1.length : ℝ) ≤ 0
    · have hl : w.1.length = 0 := by exact_mod_cast le_antisymm h0 (Nat.cast_nonneg _)
      have hw : w = ⟨[], trivial⟩ := Subtype.ext (List.eq_nil_of_length_eq_zero hl)
      simp [h0, hw, root]
    · simp [h0]
  | edge w v hv t ht0 ht1 =>
    unfold fullPath childVtx height atHeight
    have h1 : ¬ ((w.1.length : ℝ) + t ≤ 0) := by linarith [Nat.cast_nonneg (α := ℝ) w.1.length]
    have h2 : ¬ (((w.1 ++ [v]).length : ℝ) ≤ (w.1.length : ℝ) + t) := by
      simp only [List.length_append, List.length_singleton]; push_cast; linarith
    rw [dif_neg h1, dif_neg h2]
    have hfl : Nat.floor ((w.1.length : ℝ) + t) = w.1.length :=
      (Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) w.1.length])).mpr
        ⟨by linarith, by push_cast; linarith⟩
    have hne : (w.1.length : ℝ) + t ≠ (Nat.floor ((w.1.length : ℝ) + t) : ℝ) := by
      rw [hfl]; linarith
    rw [dif_neg hne]
    have htake : (w.1 ++ [v]).take (Nat.floor ((w.1.length : ℝ) + t)) = w.1 := by
      rw [hfl, List.take_left]
    have hget : (w.1 ++ [v])[Nat.floor ((w.1.length : ℝ) + t)]'(by
        rw [hfl, List.length_append, List.length_singleton]; omega) = v := by
      simp [hfl]
    have hsub : (w.1.length : ℝ) + t - (Nat.floor ((w.1.length : ℝ) + t) : ℝ) = t := by
      rw [hfl]; ring
    congr 1
    · exact Subtype.ext htake

lemma dist_atHeight_le (w₁ w₂ : TVtx) (h₁ h₂ : ℝ)
    (h10 : 0 ≤ h₁) (h1l : h₁ ≤ w₁.1.length) (h20 : 0 ≤ h₂) (h2l : h₂ ≤ w₂.1.length) :
    dist (atHeight w₁ h₁) (atHeight w₂ h₂) =
      if min h₁ h₂ ≤ (lcp w₁.1 w₂.1 : ℝ) then |h₁ - h₂|
      else (h₁ - (lcp w₁.1 w₂.1 : ℝ)) + (h₂ - (lcp w₁.1 w₂.1 : ℝ)) := by
  -- Helper: distance from atHeight w h to vertex w.take k is |h - k|
  have hlcp_take : ∀ (u v : List Vtx) (a b : ℕ), a ≤ u.length → b ≤ v.length →
      lcp (u.take a) (v.take b) = min (min a b) (lcp u v) := by
    intro u v a b
    induction u generalizing v a b with
    | nil => intro ha _; simp at ha; subst ha; simp [lcp]
    | cons x xs ih =>
      cases v with
      | nil => intro _ hb; simp at hb; subst hb; simp [lcp]
      | cons y ys =>
        cases a with
        | zero => intros; simp [lcp]
        | succ a' =>
          cases b with
          | zero => intros; simp [lcp]
          | succ b' =>
            intro ha hb
            simp only [List.take_succ_cons, lcp]
            by_cases hxy : x = y
            · rw [if_pos hxy, if_pos hxy, ih ys a' b' (by simpa using ha) (by simpa using hb)]; omega
            · rw [if_neg hxy, if_neg hxy]; simp
  -- Represent atHeight w h via end1 = take m, end2 = take m' with m' ∈ {m, m+1}, wt1 = h - m, wt2 = m' - h
  have hspec : ∀ (w : TVtx) (h : ℝ), 0 ≤ h → h ≤ w.1.length →
      ∃ m₁ m₂ : ℕ, m₁ ≤ m₂ ∧ m₂ ≤ w.1.length ∧
        (end1 (atHeight w h)).1 = w.1.take m₁ ∧
        (end2 (atHeight w h)).1 = w.1.take m₂ ∧
        wt1 (atHeight w h) = h - (m₁ : ℝ) ∧
        wt2 (atHeight w h) = (m₂ : ℝ) - h ∧
        (m₁ : ℝ) ≤ h ∧ h ≤ (m₂ : ℝ) ∧
        (m₁ = m₂ ∨ (m₂ = m₁ + 1 ∧ h < (m₂ : ℝ))) := by
    intro w h hh0 hhl
    unfold atHeight
    by_cases hle : h ≤ 0
    · have hh : h = 0 := le_antisymm hle hh0
      subst hh
      exact ⟨0, 0, le_rfl, Nat.zero_le _, by simp [root, end1], by simp [root, end2],
        by simp [root, wt1], by simp [root, wt2], by norm_num, by norm_num, Or.inl rfl⟩
    · rw [dif_neg hle]
      by_cases hge : (w.1.length : ℝ) ≤ h
      · have hh : h = w.1.length := le_antisymm hhl hge
        rw [dif_pos hge]
        exact ⟨w.1.length, w.1.length, le_rfl, le_rfl, by simp [end1], by simp [end2],
          by simp [wt1, hh], by simp [wt2, hh], hge, hhl, Or.inl rfl⟩
      · rw [dif_neg hge]
        set m := Nat.floor h
        have hm_le : (m : ℝ) ≤ h := Nat.floor_le hh0
        have hm_lt : m < w.1.length := by exact_mod_cast (lt_of_le_of_lt hm_le (lt_of_not_ge hge))
        by_cases hzero : h = (m : ℝ)
        · rw [dif_pos hzero]
          exact ⟨m, m, le_rfl, hm_lt.le, rfl, rfl,
            by simp [wt1, hzero], by simp [wt2, hzero], hm_le, hzero.le, Or.inl rfl⟩
        · rw [dif_neg hzero]
          refine ⟨m, m + 1, Nat.le_succ m, hm_lt, rfl, ?_, rfl, ?_,
            hm_le, by push_cast; exact (Nat.lt_floor_add_one h).le,
            Or.inr ⟨rfl, by push_cast; exact Nat.lt_floor_add_one h⟩⟩
          · exact (List.take_succ_eq_append_getElem hm_lt).symm
          · simp only [wt2]; push_cast; ring
  obtain ⟨a₁, a₂, ha12, ha2l, he11, he12, hw11, hw12, ha1h, hha2, hacase⟩ := hspec w₁ h₁ h10 h1l
  obtain ⟨b₁, b₂, hb12, hb2l, he21, he22, hw21, hw22, hb1h, hhb2, hbcase⟩ := hspec w₂ h₂ h20 h2l
  set L := lcp w₁.1 w₂.1
  have htv : ∀ (i j : ℕ) (hi : i ≤ w₁.1.length) (hj : j ≤ w₂.1.length)
      (u : TVtx) (v : TVtx), u.1 = w₁.1.take i → v.1 = w₂.1.take j →
      tvdist u v = (i : ℝ) + (j : ℝ) - 2 * ((min (min i j) L : ℕ) : ℝ) := by
    intro i j hi hj u v hu hv
    rw [tvdist_eq_sub, hu, hv, List.length_take_of_le hi, List.length_take_of_le hj,
      hlcp_take w₁.1 w₂.1 i j hi hj]
  have hd11 : wt1 (atHeight w₁ h₁) + tvdist (end1 (atHeight w₁ h₁)) (end1 (atHeight w₂ h₂)) + wt1 (atHeight w₂ h₂) =
      h₁ + h₂ - 2 * ((min (min a₁ b₁) L : ℕ) : ℝ) := by
    rw [hw11, hw21, htv a₁ b₁ (ha12.trans ha2l) (hb12.trans hb2l) _ _ he11 he21]; ring
  have hd12 : wt1 (atHeight w₁ h₁) + tvdist (end1 (atHeight w₁ h₁)) (end2 (atHeight w₂ h₂)) + wt2 (atHeight w₂ h₂) =
      h₁ - h₂ + 2 * ((b₂ : ℝ) - ((min (min a₁ b₂) L : ℕ) : ℝ)) := by
    rw [hw11, hw22, htv a₁ b₂ (ha12.trans ha2l) hb2l _ _ he11 he22]; ring
  have hd21 : wt2 (atHeight w₁ h₁) + tvdist (end2 (atHeight w₁ h₁)) (end1 (atHeight w₂ h₂)) + wt1 (atHeight w₂ h₂) =
      h₂ - h₁ + 2 * ((a₂ : ℝ) - ((min (min a₂ b₁) L : ℕ) : ℝ)) := by
    rw [hw12, hw21, htv a₂ b₁ ha2l (hb12.trans hb2l) _ _ he12 he21]; ring
  have hd22 : wt2 (atHeight w₁ h₁) + tvdist (end2 (atHeight w₁ h₁)) (end2 (atHeight w₂ h₂)) + wt2 (atHeight w₂ h₂) =
      2 * ((a₂ : ℝ) + (b₂ : ℝ) - ((min (min a₂ b₂) L : ℕ) : ℝ)) - h₁ - h₂ := by
    rw [hw12, hw22, htv a₂ b₂ ha2l hb2l _ _ he12 he22]; ring
  -- Helper: check same-edge case vs crossDist
  have hcross_eq : crossDist (atHeight w₁ h₁) (atHeight w₂ h₂) =
      min (min (h₁ + h₂ - 2 * ((min (min a₁ b₁) L : ℕ) : ℝ))
               (h₁ - h₂ + 2 * ((b₂ : ℝ) - ((min (min a₁ b₂) L : ℕ) : ℝ))))
          (min (h₂ - h₁ + 2 * ((a₂ : ℝ) - ((min (min a₂ b₁) L : ℕ) : ℝ)))
               (2 * ((a₂ : ℝ) + (b₂ : ℝ) - ((min (min a₂ b₂) L : ℕ) : ℝ)) - h₁ - h₂)) := by
    unfold crossDist; rw [hd11, hd12, hd21, hd22]
  have hsame : ∀ (p₁ p₂ : UTree), p₁ = atHeight w₁ h₁ → p₂ = atHeight w₂ h₂ →
      tdist p₁ p₂ =
        if min h₁ h₂ ≤ (L : ℝ) then |h₁ - h₂|
        else (h₁ - (L : ℝ)) + (h₂ - (L : ℝ)) := by
    intro p₁ p₂ hp1 hp2
    cases p₁ with
    | edge u₁ v₁ hu₁ t₁ ht10 ht11 =>
      cases p₂ with
      | edge u₂ v₂ hu₂ t₂ ht20 ht21 =>
        simp only [tdist]
        have ha1_eq : a₁ = u₁.1.length := by
          have := congrArg List.length he11
          rw [← hp1, List.length_take_of_le (ha12.trans ha2l)] at this; exact this.symm
        have ha2_eq : a₂ = u₁.1.length + 1 := by
          have := congrArg List.length he12
          rw [← hp1, List.length_take_of_le ha2l] at this
          simpa [end2, childVtx] using this.symm
        have hb1_eq : b₁ = u₂.1.length := by
          have := congrArg List.length he21
          rw [← hp2, List.length_take_of_le (hb12.trans hb2l)] at this; exact this.symm
        have hb2_eq : b₂ = u₂.1.length + 1 := by
          have := congrArg List.length he22
          rw [← hp2, List.length_take_of_le hb2l] at this
          simpa [end2, childVtx] using this.symm
        have ht1_eq : t₁ = h₁ - (a₁ : ℝ) := by rw [← hw11, ← hp1]; rfl
        have ht2_eq : t₂ = h₂ - (b₁ : ℝ) := by rw [← hw21, ← hp2]; rfl
        by_cases hsame_e : u₁ = u₂ ∧ v₁ = v₂
        · rcases hsame_e with ⟨rfl, rfl⟩
          rw [if_pos ⟨rfl, rfl⟩]
          have hLge : a₂ ≤ L := by
            have he2_eq : w₁.1.take a₂ = w₂.1.take b₂ := by
              rw [← he12, ← he22, ← hp1, ← hp2]; rfl
            have hab2 : a₂ = b₂ := by omega
            rw [← hab2] at he2_eq
            have := hlcp_take w₁.1 w₂.1 a₂ a₂ ha2l (hab2 ▸ hb2l)
            rw [he2_eq, lcp_self, List.length_take_of_le (hab2 ▸ hb2l)] at this
            omega
          have hminle : min h₁ h₂ ≤ (L : ℝ) := by
            have : (a₂ : ℝ) ≤ (L : ℝ) := by exact_mod_cast hLge
            linarith [min_le_left h₁ h₂]
          rw [if_pos hminle, ht1_eq, ht2_eq, ha1_eq, hb1_eq]; ring_nf
        · rw [if_neg hsame_e, hp1, hp2, hcross_eq]
          -- Not on the same edge: either a₁ ≠ b₁, or a₁ = b₁ and L ≤ a₁
          have hnot : a₁ ≠ b₁ ∨ L ≤ a₁ := by
            by_contra hc; push_neg at hc
            rcases hc with ⟨hab1, hLgt⟩
            have hu_eq : u₁ = u₂ := by
              apply Subtype.ext
              have e1 : u₁.1 = w₁.1.take a₁ := by rw [← he11, ← hp1]; rfl
              have e2 : u₂.1 = w₂.1.take a₁ := by rw [hab1, ← he21, ← hp2]; rfl
              rw [e1, e2]
              have := hlcp_take w₁.1 w₂.1 a₁ a₁ (ha12.trans ha2l) (hab1 ▸ (hb12.trans hb2l))
              have hlen : (w₁.1.take a₁).length = (w₂.1.take a₁).length := by
                rw [List.length_take_of_le (ha12.trans ha2l), List.length_take_of_le (hab1 ▸ (hb12.trans hb2l))]
              apply lcp_eq_length_iff hlen
              rw [this, List.length_take_of_le (ha12.trans ha2l)]; omega
            have hv_eq : v₁ = v₂ := by
              have e1 : u₁.1 ++ [v₁] = w₁.1.take (a₁ + 1) := by
                rw [show a₁ + 1 = a₂ by omega, ← he12, ← hp1]; rfl
              have e2 : u₂.1 ++ [v₂] = w₂.1.take (a₁ + 1) := by
                rw [show a₁ + 1 = b₂ by omega, ← he22, ← hp2]; rfl
              have hlen : (w₁.1.take (a₁ + 1)).length = (w₂.1.take (a₁ + 1)).length := by
                rw [List.length_take_of_le (by omega), List.length_take_of_le (by omega)]
              have hlcp2 := hlcp_take w₁.1 w₂.1 (a₁ + 1) (a₁ + 1) (by omega) (by omega)
              have heq2 : w₁.1.take (a₁ + 1) = w₂.1.take (a₁ + 1) :=
                lcp_eq_length_iff hlen (by rw [hlcp2, List.length_take_of_le (by omega)]; omega)
              rw [← e1, ← e2, hu_eq] at heq2
              exact List.append_inj_right' heq2 rfl |> List.singleton_inj.mp
            exact hsame_e ⟨hu_eq, hv_eq⟩
          split_ifs with hmin
          · -- min h₁ h₂ ≤ L, so L ≥ min a₁ b₁ and in fact min(h₁, h₂) ≤ L
            rcases le_total h₁ h₂ with hle | hle
            · rw [min_eq_left hle] at hmin
              rw [abs_of_nonpos (by linarith)]
              have ha1L : a₁ ≤ L := by exact_mod_cast (by linarith : (a₁ : ℝ) ≤ L)
              have ha2L : a₂ ≤ L := by
                have : (a₁ : ℝ) < h₁ := by linarith
                have : a₁ < L := by exact_mod_cast (lt_of_lt_of_le this hmin)
                omega
              have hab_lt : a₂ ≤ b₁ := by
                rcases hnot with hne | hleL
                · have : a₁ < b₁ := by
                    by_contra hc; push_neg at hc
                    have : b₁ < a₁ := lt_of_le_of_ne hc (Ne.symm hne)
                    have : (b₁ : ℝ) + 1 ≤ (a₁ : ℝ) := by exact_mod_cast this
                    linarith
                  omega
                · exfalso; have : (a₁ : ℝ) < h₁ := by linarith
                  have : (a₁ : ℝ) < (L : ℝ) := lt_of_lt_of_le this hmin
                  have : a₁ < L := by exact_mod_cast this
                  omega
              have hmin1 : min (min a₂ b₁) L = a₂ := by omega
              have hmin2 : min (min a₁ b₁) L = a₁ := by omega
              have hmin3 : min (min a₁ b₂) L = a₁ := by omega
              have hmin4 : min (min a₂ b₂) L = a₂ := by omega
              rw [hmin1, hmin2, hmin3, hmin4]
              have : (a₂ : ℝ) ≤ (b₁ : ℝ) := by exact_mod_cast hab_lt
              have : (a₁ : ℝ) ≤ (a₂ : ℝ) := by exact_mod_cast ha12
              have : (b₁ : ℝ) ≤ (b₂ : ℝ) := by exact_mod_cast hb12
              apply le_antisymm
              · exact (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
              · exact le_min (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith))
            · rw [min_eq_right hle] at hmin
              rw [abs_of_nonneg (by linarith)]
              have hb1L : b₁ ≤ L := by exact_mod_cast (by linarith : (b₁ : ℝ) ≤ L)
              have hb2L : b₂ ≤ L := by
                have : (b₁ : ℝ) < h₂ := by linarith
                have : b₁ < L := by exact_mod_cast (lt_of_lt_of_le this hmin)
                omega
              have hba_lt : b₂ ≤ a₁ := by
                by_cases hne : a₁ ≠ b₁
                · have : b₁ < a₁ := by
                    by_contra hc; push_neg at hc
                    have : a₁ < b₁ := lt_of_le_of_ne hc hne
                    have : (a₁ : ℝ) + 1 ≤ (b₁ : ℝ) := by exact_mod_cast this
                    linarith
                  omega
                · push_neg at hne
                  have hleL : L ≤ a₁ := hnot.resolve_left (not_not.mpr hne)
                  exfalso; have : (b₁ : ℝ) < h₂ := by linarith
                  have : (b₁ : ℝ) < (L : ℝ) := lt_of_lt_of_le this hmin
                  have : b₁ < L := by exact_mod_cast this
                  omega
              have hmin1 : min (min a₁ b₂) L = b₂ := by omega
              have hmin2 : min (min a₁ b₁) L = b₁ := by omega
              have hmin3 : min (min a₂ b₁) L = b₁ := by omega
              have hmin4 : min (min a₂ b₂) L = b₂ := by omega
              rw [hmin1, hmin2, hmin3, hmin4]
              have : (b₂ : ℝ) ≤ (a₁ : ℝ) := by exact_mod_cast hba_lt
              have : (a₁ : ℝ) ≤ (a₂ : ℝ) := by exact_mod_cast ha12
              have : (b₁ : ℝ) ≤ (b₂ : ℝ) := by exact_mod_cast hb12
              apply le_antisymm
              · exact (min_le_left _ _).trans ((min_le_right _ _).trans (by linarith))
              · exact le_min (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith))
          · -- L < min h₁ h₂, so L ≤ a₁ and L ≤ b₁
            push_neg at hmin
            have hLa1 : L ≤ a₁ := by
              have hLh1 : (L : ℝ) < h₁ := lt_of_lt_of_le hmin (min_le_left _ _)
              have ha2R : (a₂ : ℝ) = ((a₁ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : a₂ = a₁ + 1)
              have : L < a₁ + 1 := by exact_mod_cast (lt_of_lt_of_le hLh1 (ha2R ▸ hha2))
              omega
            have hLb1 : L ≤ b₁ := by
              have hLh2 : (L : ℝ) < h₂ := lt_of_lt_of_le hmin (min_le_right _ _)
              have hb2R : (b₂ : ℝ) = ((b₁ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : b₂ = b₁ + 1)
              have : L < b₁ + 1 := by exact_mod_cast (lt_of_lt_of_le hLh2 (hb2R ▸ hhb2))
              omega
            have hm1 : min (min a₁ b₁) L = L := by omega
            have hm2 : min (min a₁ b₂) L = L := by omega
            have hm3 : min (min a₂ b₁) L = L := by omega
            have hm4 : min (min a₂ b₂) L = L := by omega
            rw [hm1, hm2, hm3, hm4]
            apply le_antisymm
            · exact (min_le_left _ _).trans ((min_le_left _ _).trans (by linarith))
            · exact le_min (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith))
      | vtx u₂ =>
        change crossDist _ _ = _
        rw [hp1, hp2, hcross_eq]
        have hb12' : b₁ = b₂ := by
          have e1 := congrArg List.length he21
          have e2 := congrArg List.length he22
          rw [← hp2, List.length_take_of_le (hb12.trans hb2l)] at e1
          rw [← hp2, List.length_take_of_le hb2l] at e2
          exact e1.symm.trans e2
        have hh2_eq : h₂ = (b₁ : ℝ) := by linarith [show (b₁ : ℝ) = (b₂ : ℝ) by exact_mod_cast hb12']
        have ha12' : a₂ = a₁ + 1 := by
          have e1 := congrArg List.length he11
          have e2 := congrArg List.length he12
          rw [← hp1, List.length_take_of_le (ha12.trans ha2l)] at e1
          rw [← hp1, List.length_take_of_le ha2l] at e2
          simp only [end1, end2, childVtx, List.length_append, List.length_singleton] at e1 e2
          omega
        have ha1_lt : (a₁ : ℝ) < h₁ := by
          have : wt1 (atHeight w₁ h₁) = t₁ := by rw [← hp1]; rfl
          linarith
        have hh1_lt : h₁ < (a₂ : ℝ) := by
          have : wt2 (atHeight w₁ h₁) = 1 - t₁ := by rw [← hp1]; rfl
          linarith
        split_ifs with hmin
        · rcases le_total h₁ h₂ with hle | hle
          · rw [min_eq_left hle] at hmin
            rw [abs_of_nonpos (by linarith)]
            have ha2L : a₂ ≤ L := by
              have : a₁ < L := by exact_mod_cast (lt_of_lt_of_le ha1_lt hmin)
              omega
            have ha2b1 : a₂ ≤ b₁ := by
              have : (a₁ : ℝ) < (b₁ : ℝ) := lt_of_lt_of_le ha1_lt (by linarith)
              have : a₁ < b₁ := by exact_mod_cast this
              omega
            have hm1 : min (min a₂ b₁) L = a₂ := by omega
            have hm2 : min (min a₁ b₁) L = a₁ := by omega
            have hm3 : min (min a₁ b₂) L = a₁ := by omega
            have hm4 : min (min a₂ b₂) L = a₂ := by omega
            rw [hm1, hm2, hm3, hm4]
            have : (a₂ : ℝ) ≤ (b₁ : ℝ) := by exact_mod_cast ha2b1
            have : (b₁ : ℝ) = (b₂ : ℝ) := by exact_mod_cast hb12'
            apply le_antisymm
            · exact (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
            · exact le_min (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith))
          · rw [min_eq_right hle] at hmin
            rw [abs_of_nonneg (by linarith)]
            have hb1L : b₁ ≤ L := by exact_mod_cast (by linarith : (b₁ : ℝ) ≤ L)
            have hb1a1 : b₁ ≤ a₁ := by
              have : b₁ < a₂ := by exact_mod_cast (lt_of_le_of_lt (by linarith : (b₁ : ℝ) ≤ h₁) hh1_lt)
              omega
            have hm1 : min (min a₁ b₂) L = b₁ := by omega
            have hm2 : min (min a₁ b₁) L = b₁ := by omega
            have hm3 : min (min a₂ b₁) L = b₁ := by omega
            have hm4 : min (min a₂ b₂) L = b₁ := by omega
            rw [hm1, hm2, hm3, hm4]
            have : (b₁ : ℝ) = (b₂ : ℝ) := by exact_mod_cast hb12'
            apply le_antisymm
            · exact (min_le_left _ _).trans ((min_le_left _ _).trans (by linarith))
            · exact le_min (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith))
        · push_neg at hmin
          have hLa1 : L ≤ a₁ := by
            have : L < a₂ := by exact_mod_cast (lt_trans (lt_of_lt_of_le hmin (min_le_left _ _)) hh1_lt)
            omega
          have hLb1 : L ≤ b₁ := by
            have : (L : ℝ) < (b₁ : ℝ) := by linarith [lt_of_lt_of_le hmin (min_le_right _ _)]
            have : L < b₁ := by exact_mod_cast this
            omega
          have hm1 : min (min a₁ b₁) L = L := by omega
          have hm2 : min (min a₁ b₂) L = L := by omega
          have hm3 : min (min a₂ b₁) L = L := by omega
          have hm4 : min (min a₂ b₂) L = L := by omega
          rw [hm1, hm2, hm3, hm4]
          apply le_antisymm
          · exact (min_le_left _ _).trans ((min_le_left _ _).trans (by linarith))
          · exact le_min (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith))
    | vtx u₁ =>
      change crossDist _ _ = _
      rw [hp1, hp2, hcross_eq]
      have ha12' : a₁ = a₂ := by
        have e1 := congrArg List.length he11
        have e2 := congrArg List.length he12
        rw [← hp1, List.length_take_of_le (ha12.trans ha2l)] at e1
        rw [← hp1, List.length_take_of_le ha2l] at e2
        exact e1.symm.trans e2
      have hh1_eq : h₁ = (a₁ : ℝ) := by linarith [show (a₁ : ℝ) = (a₂ : ℝ) by exact_mod_cast ha12']
      have ha_eqR : (a₁ : ℝ) = (a₂ : ℝ) := by exact_mod_cast ha12'
      split_ifs with hmin
      · rcases le_total h₁ h₂ with hle | hle
        · rw [min_eq_left hle] at hmin
          rw [abs_of_nonpos (by linarith)]
          have ha1L : a₁ ≤ L := by exact_mod_cast (by linarith : (a₁ : ℝ) ≤ L)
          have ha1b1 : a₁ ≤ b₁ := by
            rcases hbcase with hbb | ⟨hbb, hh2_lt⟩
            · have : (a₁ : ℝ) ≤ (b₁ : ℝ) := by
                have : (b₁ : ℝ) = (b₂ : ℝ) := by exact_mod_cast hbb
                linarith
              exact_mod_cast this
            · have : (a₁ : ℝ) < (b₂ : ℝ) := lt_of_le_of_lt (by linarith) hh2_lt
              have : a₁ < b₂ := by exact_mod_cast this
              omega
          have hm1 : min (min a₁ b₁) L = a₁ := by omega
          have hm2 : min (min a₁ b₂) L = a₁ := by omega
          have hm3 : min (min a₂ b₁) L = a₁ := by omega
          have hm4 : min (min a₂ b₂) L = a₁ := by omega
          rw [hm1, hm2, hm3, hm4]
          apply le_antisymm
          · exact (min_le_left _ _).trans ((min_le_left _ _).trans (by linarith))
          · exact le_min (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith))
        · rw [min_eq_right hle] at hmin
          rw [abs_of_nonneg (by linarith)]
          have hb2L : b₂ ≤ L := by
            rcases hbcase with hbb | ⟨hbb, _⟩
            · have hb12R : (b₁ : ℝ) = (b₂ : ℝ) := by exact_mod_cast hbb
              exact_mod_cast (by linarith : (b₂ : ℝ) ≤ L)
            · by_cases he : h₂ = (b₁ : ℝ)
              · exfalso
                cases hp2' : p₂ with
                | vtx _ =>
                  have e1 := congrArg List.length he21
                  have e2 := congrArg List.length he22
                  rw [← hp2, hp2', List.length_take_of_le (hb12.trans hb2l)] at e1
                  rw [← hp2, hp2', List.length_take_of_le hb2l] at e2
                  simp only [end1, end2] at e1 e2; omega
                | edge _ _ _ t₂ ht20 _ =>
                  have : wt1 (atHeight w₂ h₂) = t₂ := by rw [← hp2, hp2']; rfl
                  linarith
              · have : (b₁ : ℝ) < (L : ℝ) := lt_of_lt_of_le (lt_of_le_of_ne hb1h (Ne.symm he)) hmin
                have : b₁ < L := by exact_mod_cast this
                omega
          have hb2a1 : b₂ ≤ a₁ := by
            rcases hbcase with hbb | ⟨hbb, _⟩
            · have hb12R : (b₁ : ℝ) = (b₂ : ℝ) := by exact_mod_cast hbb
              exact_mod_cast (by linarith : (b₂ : ℝ) ≤ a₁)
            · by_cases he : h₂ = (b₁ : ℝ)
              · exfalso
                cases hp2' : p₂ with
                | vtx _ =>
                  have e1 := congrArg List.length he21
                  have e2 := congrArg List.length he22
                  rw [← hp2, hp2', List.length_take_of_le (hb12.trans hb2l)] at e1
                  rw [← hp2, hp2', List.length_take_of_le hb2l] at e2
                  simp only [end1, end2] at e1 e2; omega
                | edge _ _ _ t₂ ht20 _ =>
                  have : wt1 (atHeight w₂ h₂) = t₂ := by rw [← hp2, hp2']; rfl
                  linarith
              · have : (b₁ : ℝ) < (a₁ : ℝ) := lt_of_lt_of_le (lt_of_le_of_ne hb1h (Ne.symm he)) (by linarith)
                have : b₁ < a₁ := by exact_mod_cast this
                omega
          have hm1 : min (min a₁ b₂) L = b₂ := by omega
          have hm2 : min (min a₁ b₁) L = b₁ := by omega
          have hm3 : min (min a₂ b₁) L = b₁ := by omega
          have hm4 : min (min a₂ b₂) L = b₂ := by omega
          rw [hm1, hm2, hm3, hm4]
          have : (b₂ : ℝ) ≤ (a₁ : ℝ) := by exact_mod_cast hb2a1
          apply le_antisymm
          · exact (min_le_left _ _).trans ((min_le_right _ _).trans (by linarith))
          · exact le_min (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith))
      · push_neg at hmin
        have hLa1 : L ≤ a₁ := by
          have : (L : ℝ) < (a₁ : ℝ) := by linarith [lt_of_lt_of_le hmin (min_le_left _ _)]
          have : L < a₁ := by exact_mod_cast this
          omega
        have hLb1 : L ≤ b₁ := by
          rcases hbcase with hbb | ⟨hbb, _⟩
          · have hb12R : (b₁ : ℝ) = (b₂ : ℝ) := by exact_mod_cast hbb
            have : (L : ℝ) < (b₁ : ℝ) := by linarith [lt_of_lt_of_le hmin (min_le_right _ _)]
            have : L < b₁ := by exact_mod_cast this
            omega
          · have : L < b₁ + 1 := by
              have : (L : ℝ) < h₂ := lt_of_lt_of_le hmin (min_le_right _ _)
              have hlt : (L : ℝ) < (b₂ : ℝ) := lt_of_lt_of_le this hhb2
              have : L < b₂ := by exact_mod_cast hlt
              omega
            omega
        have hm1 : min (min a₁ b₁) L = L := by omega
        have hm2 : min (min a₁ b₂) L = L := by omega
        have hm3 : min (min a₂ b₁) L = L := by omega
        have hm4 : min (min a₂ b₂) L = L := by omega
        rw [hm1, hm2, hm3, hm4]
        apply le_antisymm
        · exact (min_le_left _ _).trans ((min_le_left _ _).trans (by linarith))
        · exact le_min (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith))
  exact hsame (atHeight w₁ h₁) (atHeight w₂ h₂) rfl rfl

/-- Strong deformation retraction of UTree onto `root`. -/
noncomputable def retract (s : I) (p : UTree) : UTree :=
  atHeight (fullPath p) ((1 - (s : ℝ)) * height p)

lemma retract_zero (p : UTree) : retract 0 p = p := by
  simp [retract, atHeight_self]

lemma retract_one (p : UTree) : retract 1 p = root := by
  simp [retract, atHeight_zero]

lemma retract_root (s : I) : retract s root = root := by
  simp [retract, root, height, atHeight_zero]

lemma height_le_fullPath (p : UTree) : height p ≤ ((fullPath p).1.length : ℝ) := by
  cases p with
  | vtx w => exact le_rfl
  | edge w v hv t ht0 ht1 =>
    simp only [height, fullPath, childVtx, List.length_append, List.length_singleton]
    push_cast; linarith

lemma continuous_retract : Continuous (fun q : I × UTree => retract q.1 q.2) := by
  rw [Metric.continuous_iff]
  intro ⟨s, p⟩ ε hε
  let H := height p
  have hH0 : 0 ≤ H := height_nonneg p
  refine ⟨min (ε / (2 * (H + 1))) (ε / 2), lt_min (by positivity) (by positivity), fun ⟨s', p'⟩ hq => ?_⟩
  have hs : |(s' : ℝ) - (s : ℝ)| < ε / (2 * (H + 1)) := by
    have h1 : dist s' s < ε / (2 * (H + 1)) :=
      lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hq (min_le_left _ _))
    simpa [Subtype.dist_eq, Real.dist_eq] using h1
  have hp : dist p' p < ε / 2 :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hq (min_le_right _ _))
  have hstep1 : dist (retract s' p) (retract s p) ≤ |(s' : ℝ) - (s : ℝ)| * H := by
    unfold retract
    have h1 := dist_atHeight_le (fullPath p) (fullPath p)
      ((1 - (s' : ℝ)) * height p) ((1 - (s : ℝ)) * height p)
      (mul_nonneg (sub_nonneg.mpr s'.2.2) (height_nonneg p))
      (mul_le_of_le_one_left (height_nonneg p) (sub_le_self 1 s'.2.1) |>.trans (height_le_fullPath p))
      (mul_nonneg (sub_nonneg.mpr s.2.2) (height_nonneg p))
      (mul_le_of_le_one_left (height_nonneg p) (sub_le_self 1 s.2.1) |>.trans (height_le_fullPath p))
    rw [lcp_self] at h1
    have hmin : min ((1 - (s' : ℝ)) * height p) ((1 - (s : ℝ)) * height p) ≤ ((fullPath p).1.length : ℝ) :=
      (min_le_left _ _).trans ((mul_le_of_le_one_left (height_nonneg p) (sub_le_self 1 s'.2.1)).trans (height_le_fullPath p))
    rw [if_pos hmin] at h1
    rw [h1]
    have : (1 - (s' : ℝ)) * height p - (1 - (s : ℝ)) * height p = -((s' : ℝ) - (s : ℝ)) * H := by ring
    rw [this, abs_mul, abs_neg, abs_of_nonneg hH0]
  have hstep2 : dist (retract s' p') (retract s' p) ≤ dist p' p := by
    unfold retract
    set c : ℝ := 1 - (s' : ℝ)
    have hc0 : 0 ≤ c := sub_nonneg.mpr s'.2.2
    have hc1 : c ≤ 1 := sub_le_self 1 s'.2.1
    have hA := dist_atHeight_le (fullPath p') (fullPath p) (c * height p') (c * height p)
      (mul_nonneg hc0 (height_nonneg p'))
      ((mul_le_of_le_one_left (height_nonneg p') hc1).trans (height_le_fullPath p'))
      (mul_nonneg hc0 (height_nonneg p))
      ((mul_le_of_le_one_left (height_nonneg p) hc1).trans (height_le_fullPath p))
    have hB := dist_atHeight_le (fullPath p') (fullPath p) (height p') (height p)
      (height_nonneg p') (height_le_fullPath p') (height_nonneg p) (height_le_fullPath p)
    rw [atHeight_self, atHeight_self] at hB
    rw [hA, hB]
    set L : ℝ := (lcp (fullPath p').1 (fullPath p).1 : ℝ)
    have hL0 : 0 ≤ L := Nat.cast_nonneg _
    have hdiff : |c * height p' - c * height p| ≤ |height p' - height p| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hc0]
      exact mul_le_of_le_one_left (abs_nonneg _) hc1
    split_ifs with h1 h2 h2
    · exact hdiff
    · have : |height p' - height p| ≤ (height p' - L) + (height p - L) := by
        rw [abs_le]; constructor <;> linarith [lt_of_lt_of_le (lt_of_not_ge h2) (min_le_left _ _),
          lt_of_lt_of_le (lt_of_not_ge h2) (min_le_right _ _)]
      exact hdiff.trans this
    · exfalso
      have hmin1 : min (c * height p') (c * height p) ≤ min (height p') (height p) :=
        min_le_min (mul_le_of_le_one_left (height_nonneg p') hc1) (mul_le_of_le_one_left (height_nonneg p) hc1)
      linarith
    · linarith [mul_le_of_le_one_left (height_nonneg p') hc1, mul_le_of_le_one_left (height_nonneg p) hc1]
  have h1lt : |(s' : ℝ) - (s : ℝ)| * H < ε / 2 := by
    have : |(s' : ℝ) - (s : ℝ)| * (H + 1) < ε / 2 := by
      rw [lt_div_iff₀ (by positivity)] at hs; linarith
    nlinarith [abs_nonneg ((s' : ℝ) - (s : ℝ))]
  calc dist (retract s' p') (retract s p)
      ≤ dist (retract s' p') (retract s' p) + dist (retract s' p) (retract s p) := dist_triangle _ _ _
    _ ≤ dist p' p + |(s' : ℝ) - (s : ℝ)| * H := add_le_add hstep2 hstep1
    _ < ε / 2 + ε / 2 := add_lt_add hp h1lt
    _ = ε := add_halves ε

/-- Projection from the universal covering tree T to Γ. -/
def projVtx : Vtx → Γ
  | .inl a => .left a
  | .inr b => .right b

def proj : UTree → Γ
  | .vtx w => projVtx (tip w.1)
  | .edge w v _ t ht0 ht1 =>
      match tip w.1, v with
      | .inl a, .inr b => .edge a b t ht0 ht1
      | .inr b, .inl a => .edge a b (1 - t) (sub_pos.mpr ht1) (by linarith)
      | _, _ => .left (0, 0)

lemma proj_root : proj root = BGraph.left (0, 0) := rfl

lemma tvdist_eq_zero_of_lt_one {u v : TVtx} (h : tvdist u v < 1) : u = v := by
  unfold tvdist at h
  have hnat : u.1.length + v.1.length - 2 * lcp u.1 v.1 < 1 := by exact_mod_cast h
  exact tvdist_eq_zero (by simp [tvdist, Nat.lt_one_iff.mp hnat])

lemma tvdist_zero_or_one_le (u v : TVtx) : tvdist u v = 0 ∨ 1 ≤ tvdist u v := by
  have : (u.1.length + v.1.length - 2 * lcp u.1 v.1) = 0 ∨
      1 ≤ (u.1.length + v.1.length - 2 * lcp u.1 v.1) := by omega
  rcases this with h0 | h1
  · exact Or.inl (by simp [tvdist, h0])
  · exact Or.inr (by unfold tvdist; exact_mod_cast h1)

lemma proj_isometry_of_dist_lt_one {p q : UTree} (h : dist p q < 1) :
    dist (proj p) (proj q) = dist p q := by
  have hvtx_edge : ∀ (w₁ w₂ : TVtx) (v₂ : Vtx) (hv₂ : IsReduced (w₂.1 ++ [v₂]))
      (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1),
      dist (UTree.vtx w₁) (UTree.edge w₂ v₂ hv₂ s hs0 hs1) < 1 →
      dist (proj (UTree.vtx w₁)) (proj (UTree.edge w₂ v₂ hv₂ s hs0 hs1)) =
        dist (UTree.vtx w₁) (UTree.edge w₂ v₂ hv₂ s hs0 hs1) := by
    intro w₁ w₂ v₂ hv₂ s hs0 hs1 hve
    have hcross : min (tvdist w₁ w₂ + s) (tvdist w₁ (childVtx w₂ v₂ hv₂) + (1 - s)) < 1 := by
      simpa [dist, tdist, crossDist, end1, end2, wt1, wt2] using hve
    have hdist_eq : dist (UTree.vtx w₁) (UTree.edge w₂ v₂ hv₂ s hs0 hs1) =
        min (tvdist w₁ w₂ + s) (tvdist w₁ (childVtx w₂ v₂ hv₂) + (1 - s)) := by
      simp [dist, tdist, crossDist, end1, end2, wt1, wt2]
    rw [hdist_eq]
    rcases lt_or_ge (tvdist w₁ w₂ + s) 1 with h1 | h1
    · have hw : w₁ = w₂ := tvdist_eq_zero_of_lt_one (by linarith)
      subst hw
      have hch : tvdist w₁ (childVtx w₁ v₂ hv₂) = 1 := by
        have := tvdist_end_eq (.edge w₁ v₂ hv₂ s hs0 hs1)
        simp only [end1, end2, wt1, wt2] at this; linarith
      rw [tvdist_self, hch, zero_add, min_eq_left (by linarith)]
      have hadj := (isReduced_append_singleton.mp hv₂).2.1
      rcases v₂ with a₂ | b₂
      · cases ht1 : tip w₁.1 with
        | inl a₁ => rw [ht1] at hadj; exact False.elim hadj
        | inr b₁ =>
          simp only [proj, projVtx, ht1]
          have := BGraph.dist_right_mkEdge a₂ b₁ ⟨1 - s, (sub_pos.mpr hs1).le, by linarith⟩
          simpa [BGraph.mkEdge, (sub_pos.mpr hs1).ne', (by linarith : 1 - s ≠ 1)] using this
      · cases ht1 : tip w₁.1 with
        | inl a₁ =>
          simp only [proj, projVtx, ht1]
          have := BGraph.dist_left_mkEdge a₁ b₂ ⟨s, hs0.le, hs1.le⟩
          simpa [BGraph.mkEdge, hs0.ne', hs1.ne] using this
        | inr b₁ => rw [ht1] at hadj; exact False.elim hadj
    · have h2 : tvdist w₁ (childVtx w₂ v₂ hv₂) + (1 - s) < 1 := by
        rcases min_lt_iff.mp hcross with hc | hc
        · linarith
        · exact hc
      have hw : w₁ = childVtx w₂ v₂ hv₂ := tvdist_eq_zero_of_lt_one (by linarith)
      subst hw
      have hch : tvdist (childVtx w₂ v₂ hv₂) w₂ = 1 := by
        rw [tvdist_symm]
        have := tvdist_end_eq (.edge w₂ v₂ hv₂ s hs0 hs1)
        simp only [end1, end2, wt1, wt2] at this; linarith
      rw [tvdist_self, hch, zero_add, min_eq_right (by linarith)]
      have htip_ch : tip (childVtx w₂ v₂ hv₂).1 = v₂ := tipAux_append rootVtx w₂.1 v₂
      have hadj := (isReduced_append_singleton.mp hv₂).2.1
      rcases v₂ with a₂ | b₂
      · cases ht1 : tip w₂.1 with
        | inl a₁ => rw [ht1] at hadj; exact False.elim hadj
        | inr b₁ =>
          simp only [proj, projVtx, htip_ch, ht1]
          have := BGraph.dist_left_mkEdge a₂ b₁ ⟨1 - s, (sub_pos.mpr hs1).le, by linarith⟩
          simpa [BGraph.mkEdge, (sub_pos.mpr hs1).ne', (by linarith : 1 - s ≠ 1)] using this
      · cases ht1 : tip w₂.1 with
        | inl a₁ =>
          simp only [proj, projVtx, htip_ch, ht1]
          have := BGraph.dist_right_mkEdge a₁ b₂ ⟨s, hs0.le, hs1.le⟩
          simpa [BGraph.mkEdge, hs0.ne', hs1.ne] using this
        | inr b₁ => rw [ht1] at hadj; exact False.elim hadj
  cases p with
  | vtx w₁ =>
    cases q with
    | vtx w₂ =>
      have h0 : tvdist w₁ w₂ < 1 := by
        simpa [dist, tdist, crossDist, end1, end2, wt1, wt2] using h
      have hw : w₁ = w₂ := tvdist_eq_zero_of_lt_one h0
      subst hw; simp
    | edge w₂ v₂ hv₂ s hs0 hs1 =>
      exact hvtx_edge w₁ w₂ v₂ hv₂ s hs0 hs1 h
  | edge w₁ v₁ hv₁ t ht0 ht1 =>
    cases q with
    | vtx w₂ =>
      rw [dist_comm, dist_comm (UTree.edge _ _ _ _ _ _)]
      exact hvtx_edge w₂ w₁ v₁ hv₁ t ht0 ht1 (by rwa [dist_comm])
    | edge w₂ v₂ hv₂ s hs0 hs1 =>
      by_cases hsame : w₁ = w₂ ∧ v₁ = v₂
      · rcases hsame with ⟨rfl, rfl⟩
        have hdist_t : dist (UTree.edge w₁ v₁ hv₁ t ht0 ht1) (UTree.edge w₁ v₁ hv₂ s hs0 hs1) = |t - s| := by
          change tdist _ _ = _; simp [tdist]
        rw [hdist_t]
        have hadj := (isReduced_append_singleton.mp hv₁).2.1
        rcases v₁ with a₁ | b₁
        · cases hu1 : tip w₁.1 with
          | inl _ => rw [hu1] at hadj; exact False.elim hadj
          | inr b =>
            simp only [proj, hu1]
            change BGraph.bdist _ _ = _
            simp only [BGraph.bdist, and_self, ↓reduceIte]
            rw [show (1 - t) - (1 - s) = -(t - s) by ring, abs_neg]
        · cases hu1 : tip w₁.1 with
          | inl a =>
            simp only [proj, hu1]
            change BGraph.bdist _ _ = _; simp [BGraph.bdist]
          | inr _ => rw [hu1] at hadj; exact False.elim hadj
      · have hcross : crossDist (UTree.edge w₁ v₁ hv₁ t ht0 ht1) (UTree.edge w₂ v₂ hv₂ s hs0 hs1) < 1 := by
          change tdist _ _ < 1 at h; simp only [tdist, hsame, ↓reduceIte] at h; exact h
        have hdist_eq : dist (UTree.edge w₁ v₁ hv₁ t ht0 ht1) (UTree.edge w₂ v₂ hv₂ s hs0 hs1) =
            crossDist (UTree.edge w₁ v₁ hv₁ t ht0 ht1) (UTree.edge w₂ v₂ hv₂ s hs0 hs1) := by
          change tdist _ _ = _; simp [tdist, hsame]
        rw [hdist_eq]
        have hsame_vtx_gamma : ∀ (a a' b b' : ℤ × ℤ) (t' s' : ℝ) (ht0' : 0 < t') (ht1' : t' < 1)
            (hs0' : 0 < s') (hs1' : s' < 1),
            ((a = a' ∧ b ≠ b' ∧ t' + s' < 1) →
              dist (BGraph.edge a b t' ht0' ht1') (BGraph.edge a' b' s' hs0' hs1') = t' + s') ∧
            ((b = b' ∧ a ≠ a' ∧ (1 - t') + (1 - s') < 1) →
              dist (BGraph.edge a b t' ht0' ht1') (BGraph.edge a' b' s' hs0' hs1') = (1 - t') + (1 - s')) := by
          intro a a' b b' t' s' ht0' ht1' hs0' hs1'
          constructor
          · rintro ⟨rfl, hne, hsum⟩
            change BGraph.bdist _ _ = _
            simp only [BGraph.bdist, hne, and_false, ↓reduceIte, BGraph.crossDist,
              BGraph.end1, BGraph.end2, BGraph.wt1, BGraph.wt2, BGraph.vdist, ↓reduceIte, hne]
            apply le_antisymm
            · exact (min_le_left _ _).trans ((min_le_left _ _).trans (by linarith))
            · exact le_min (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith))
          · rintro ⟨rfl, hne, hsum⟩
            change BGraph.bdist _ _ = _
            simp only [BGraph.bdist, hne, false_and, ↓reduceIte, BGraph.crossDist,
              BGraph.end1, BGraph.end2, BGraph.wt1, BGraph.wt2, BGraph.vdist, ↓reduceIte, hne]
            apply le_antisymm
            · exact (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))
            · exact le_min (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith))
        have h12_1 : tvdist w₁ (childVtx w₁ v₁ hv₁) = 1 := by
          have := tvdist_end_eq (.edge w₁ v₁ hv₁ t ht0 ht1)
          simp only [end1, end2, wt1, wt2] at this; linarith
        have h12_2 : tvdist w₂ (childVtx w₂ v₂ hv₂) = 1 := by
          have := tvdist_end_eq (.edge w₂ v₂ hv₂ s hs0 hs1)
          simp only [end1, end2, wt1, wt2] at this; linarith
        unfold crossDist at hcross ⊢
        simp only [end1, end2, wt1, wt2] at hcross ⊢
        rcases tvdist_zero_or_one_le w₁ w₂ with h11 | h11
        · have hw : w₁ = w₂ := tvdist_eq_zero h11
          subst hw
          have hvne : v₁ ≠ v₂ := fun heq => hsame ⟨rfl, heq⟩
          have hc12 : tvdist w₁ (childVtx w₁ v₂ hv₂) = 1 := h12_2
          have hc21 : tvdist (childVtx w₁ v₁ hv₁) w₁ = 1 := by rw [tvdist_symm]; exact h12_1
          have hc22 : 1 ≤ tvdist (childVtx w₁ v₁ hv₁) (childVtx w₁ v₂ hv₂) := by
            rcases tvdist_zero_or_one_le (childVtx w₁ v₁ hv₁) (childVtx w₁ v₂ hv₂) with h0 | h1
            · exfalso; have := congrArg Subtype.val (tvdist_eq_zero h0)
              exact hvne (List.singleton_inj.mp (List.append_inj_right' this rfl))
            · exact h1
          have hts : t + s < 1 := by
            rw [tvdist_self, hc12, hc21] at hcross
            rcases min_lt_iff.mp hcross with ha | ha <;> rcases min_lt_iff.mp ha with hb | hb <;> linarith
          have hmin : min (min (t + tvdist w₁ w₁ + s) (t + tvdist w₁ (childVtx w₁ v₂ hv₂) + (1 - s)))
              (min (1 - t + tvdist (childVtx w₁ v₁ hv₁) w₁ + s)
                   (1 - t + tvdist (childVtx w₁ v₁ hv₁) (childVtx w₁ v₂ hv₂) + (1 - s))) = t + s := by
            rw [tvdist_self, hc12, hc21]
            apply le_antisymm
            · exact (min_le_left _ _).trans ((min_le_left _ _).trans (by linarith))
            · exact le_min (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith))
          rw [hmin]
          have hadj1 := (isReduced_append_singleton.mp hv₁).2.1
          have hadj2 := (isReduced_append_singleton.mp hv₂).2.1
          rcases v₁ with a₁ | b₁
          · rcases v₂ with a₂ | b₂
            · cases hu : tip w₁.1 with
              | inl _ => rw [hu] at hadj1; exact False.elim hadj1
              | inr b =>
                simp only [proj, hu]
                have hne' : a₁ ≠ a₂ := fun heq => hvne (by rw [heq])
                have := (hsame_vtx_gamma a₁ a₂ b b (1 - t) (1 - s) (sub_pos.mpr ht1) (by linarith)
                  (sub_pos.mpr hs1) (by linarith)).2 ⟨rfl, hne', by linarith⟩
                linarith
            · cases hu : tip w₁.1 with
              | inl _ => rw [hu] at hadj1; exact False.elim hadj1
              | inr _ => rw [hu] at hadj2; exact False.elim hadj2
          · rcases v₂ with a₂ | b₂
            · cases hu : tip w₁.1 with
              | inl _ => rw [hu] at hadj2; exact False.elim hadj2
              | inr _ => rw [hu] at hadj1; exact False.elim hadj1
            · cases hu : tip w₁.1 with
              | inl a =>
                simp only [proj, hu]
                have hne' : b₁ ≠ b₂ := fun heq => hvne (by rw [heq])
                exact (hsame_vtx_gamma a a b₁ b₂ t s ht0 ht1 hs0 hs1).1 ⟨rfl, hne', hts⟩
              | inr _ => rw [hu] at hadj1; exact False.elim hadj1
        · rcases tvdist_zero_or_one_le w₁ (childVtx w₂ v₂ hv₂) with h12 | h12
          · have hw : w₁ = childVtx w₂ v₂ hv₂ := tvdist_eq_zero h12
            subst hw
            have htip_eq : tip (childVtx w₂ v₂ hv₂).1 = v₂ := tipAux_append rootVtx w₂.1 v₂
            have hprev_eq : prevTip (childVtx w₂ v₂ hv₂).1 = some (tip w₂.1) :=
              prevTipAux_append rootVtx none w₂.1 v₂
            have hvne : v₁ ≠ tip w₂.1 := (isReduced_append_singleton.mp hv₁).2.2 (tip w₂.1) hprev_eq
            have hc21 : 1 ≤ tvdist (childVtx (childVtx w₂ v₂ hv₂) v₁ hv₁) w₂ := by
              rcases tvdist_zero_or_one_le (childVtx (childVtx w₂ v₂ hv₂) v₁ hv₁) w₂ with h0 | h1
              · exfalso; have := congrArg (fun x : TVtx => x.1.length) (tvdist_eq_zero h0)
                simp [childVtx] at this
              · exact h1
            have hc22 : tvdist (childVtx (childVtx w₂ v₂ hv₂) v₁ hv₁) (childVtx w₂ v₂ hv₂) = 1 := by
              rw [tvdist_symm]; exact h12_1
            have hts : t + (1 - s) < 1 := by
              rw [tvdist_self, hc22] at hcross
              rcases min_lt_iff.mp hcross with ha | ha <;> rcases min_lt_iff.mp ha with hb | hb <;> linarith
            have hmin : min (min (t + tvdist (childVtx w₂ v₂ hv₂) w₂ + s)
                  (t + tvdist (childVtx w₂ v₂ hv₂) (childVtx w₂ v₂ hv₂) + (1 - s)))
                (min (1 - t + tvdist (childVtx (childVtx w₂ v₂ hv₂) v₁ hv₁) w₂ + s)
                     (1 - t + tvdist (childVtx (childVtx w₂ v₂ hv₂) v₁ hv₁) (childVtx w₂ v₂ hv₂) + (1 - s))) =
                t + (1 - s) := by
              rw [tvdist_self, hc22]
              apply le_antisymm
              · exact (min_le_left _ _).trans ((min_le_right _ _).trans (by linarith))
              · exact le_min (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith))
            rw [hmin]
            have hadj1 := (isReduced_append_singleton.mp hv₁).2.1
            have hadj2 := (isReduced_append_singleton.mp hv₂).2.1
            rw [htip_eq] at hadj1
            rcases v₂ with a₂ | b₂
            · rcases v₁ with a₁ | b₁
              · exact False.elim hadj1
              · cases hu : tip w₂.1 with
                | inl _ => rw [hu] at hadj2; exact False.elim hadj2
                | inr b =>
                  simp only [proj, htip_eq, hu]
                  have hne' : b₁ ≠ b := fun heq => hvne (by rw [hu, heq])
                  exact (hsame_vtx_gamma a₂ a₂ b₁ b t (1 - s) ht0 ht1 (sub_pos.mpr hs1) (by linarith)).1
                    ⟨rfl, hne', hts⟩
            · rcases v₁ with a₁ | b₁
              · cases hu : tip w₂.1 with
                | inl a =>
                  simp only [proj, htip_eq, hu]
                  have hne' : a₁ ≠ a := fun heq => hvne (by rw [hu, heq])
                  have := (hsame_vtx_gamma a₁ a b₂ b₂ (1 - t) s (sub_pos.mpr ht1) (by linarith) hs0 hs1).2
                    ⟨rfl, hne', by linarith⟩
                  linarith
                | inr _ => rw [hu] at hadj2; exact False.elim hadj2
              · exact False.elim hadj1
          · rcases tvdist_zero_or_one_le (childVtx w₁ v₁ hv₁) w₂ with h21 | h21
            · have hw : w₂ = childVtx w₁ v₁ hv₁ := (tvdist_eq_zero h21).symm
              subst hw
              have htip_eq : tip (childVtx w₁ v₁ hv₁).1 = v₁ := tipAux_append rootVtx w₁.1 v₁
              have hprev_eq : prevTip (childVtx w₁ v₁ hv₁).1 = some (tip w₁.1) :=
                prevTipAux_append rootVtx none w₁.1 v₁
              have hvne : v₂ ≠ tip w₁.1 := (isReduced_append_singleton.mp hv₂).2.2 (tip w₁.1) hprev_eq
              have hc12 : 1 ≤ tvdist w₁ (childVtx (childVtx w₁ v₁ hv₁) v₂ hv₂) := by
                rcases tvdist_zero_or_one_le w₁ (childVtx (childVtx w₁ v₁ hv₁) v₂ hv₂) with h0 | h1
                · exfalso; have := congrArg (fun x : TVtx => x.1.length) (tvdist_eq_zero h0)
                  simp [childVtx] at this
                · exact h1
              have hc22 : tvdist (childVtx w₁ v₁ hv₁) (childVtx (childVtx w₁ v₁ hv₁) v₂ hv₂) = 1 := h12_2
              have hts : (1 - t) + s < 1 := by
                rw [tvdist_self, hc22] at hcross
                rcases min_lt_iff.mp hcross with ha | ha <;> rcases min_lt_iff.mp ha with hb | hb <;> linarith
              have hmin : min (min (t + tvdist w₁ (childVtx w₁ v₁ hv₁) + s)
                    (t + tvdist w₁ (childVtx (childVtx w₁ v₁ hv₁) v₂ hv₂) + (1 - s)))
                  (min (1 - t + tvdist (childVtx w₁ v₁ hv₁) (childVtx w₁ v₁ hv₁) + s)
                       (1 - t + tvdist (childVtx w₁ v₁ hv₁) (childVtx (childVtx w₁ v₁ hv₁) v₂ hv₂) + (1 - s))) =
                  (1 - t) + s := by
                rw [tvdist_self, hc22]
                apply le_antisymm
                · exact (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
                · exact le_min (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith))
              rw [hmin]
              have hadj1 := (isReduced_append_singleton.mp hv₁).2.1
              have hadj2 := (isReduced_append_singleton.mp hv₂).2.1
              rw [htip_eq] at hadj2
              rcases v₁ with a₁ | b₁
              · rcases v₂ with a₂ | b₂
                · exact False.elim hadj2
                · cases hu : tip w₁.1 with
                  | inl _ => rw [hu] at hadj1; exact False.elim hadj1
                  | inr b =>
                    simp only [proj, htip_eq, hu]
                    have hne' : b ≠ b₂ := fun heq => hvne (by rw [hu, heq])
                    exact (hsame_vtx_gamma a₁ a₁ b b₂ (1 - t) s (sub_pos.mpr ht1) (by linarith) hs0 hs1).1
                      ⟨rfl, hne', hts⟩
              · rcases v₂ with a₂ | b₂
                · cases hu : tip w₁.1 with
                  | inl a =>
                    simp only [proj, htip_eq, hu]
                    have hne' : a ≠ a₂ := fun heq => hvne (by rw [hu, heq])
                    have := (hsame_vtx_gamma a a₂ b₁ b₁ t (1 - s) ht0 ht1 (sub_pos.mpr hs1) (by linarith)).2
                      ⟨rfl, hne', by linarith⟩
                    linarith
                  | inr _ => rw [hu] at hadj1; exact False.elim hadj1
                · exact False.elim hadj2
            · rcases tvdist_zero_or_one_le (childVtx w₁ v₁ hv₁) (childVtx w₂ v₂ hv₂) with h22 | h22
              · exfalso
                have heq := congrArg Subtype.val (tvdist_eq_zero h22)
                simp only [childVtx] at heq
                have hw' : w₁ = w₂ := Subtype.ext (List.append_inj_left' heq rfl)
                have hv' : v₁ = v₂ := List.singleton_inj.mp (List.append_inj_right' heq rfl)
                exact hsame ⟨hw', hv'⟩
              · exfalso
                rcases min_lt_iff.mp hcross with ha | ha <;> rcases min_lt_iff.mp ha with hb | hb <;> linarith

lemma continuous_proj_real : Continuous proj := by
  rw [Metric.continuous_iff]
  intro p ε hε
  refine ⟨min ε (1 / 2), lt_min hε (by norm_num), fun q hq => ?_⟩
  have hlt1 : dist q p < 1 := lt_of_lt_of_le hq ((min_le_right _ _).trans (by norm_num))
  rw [proj_isometry_of_dist_lt_one hlt1]
  exact lt_of_lt_of_le hq (min_le_left _ _)

/-- Helper: lift a point on an edge incident to `tip w` (at distance r < 1/2 from `tip w`) to `UTree`. -/
lemma exists_lift_near_vtx (w : TVtx) (z : Γ) (hz : dist (proj (.vtx w)) z < 1 / 2) :
    ∃ y : UTree, proj y = z ∧ dist (.vtx w) y = dist (proj (.vtx w)) z := by
  have hstep : ∀ (v : Vtx) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1 / 2), adjVtx (tip w.1) v →
      ∃ y : UTree, dist (.vtx w) y = r ∧
        (match tip w.1, v with
         | .inl a, .inr b => proj y = .edge a b r hr0 (by linarith)
         | .inr b, .inl a => proj y = .edge a b (1 - r) (by linarith) (by linarith)
         | _, _ => True) := by
    intro v r hr0 hr1 hadj
    by_cases hprev : prevTip w.1 = some v
    · -- Move along parent edge!
      have hne : w.1 ≠ [] := by intro h; simp [h, prevTip, prevTipAux] at hprev
      have hw_eq : w.1.dropLast ++ [w.1.getLast hne] = w.1 := List.dropLast_append_getLast hne
      let w0 : TVtx := ⟨w.1.dropLast, isReduced_dropLast w.2⟩
      let v0 : Vtx := w.1.getLast hne
      have hv0 : IsReduced (w0.1 ++ [v0]) := hw_eq.symm ▸ w.2
      have hv_eq : tip w0.1 = v := by
        have := tip_dropLast_eq_prevTip hne
        rw [hprev] at this; exact Option.some.inj this.symm
      have hv0_eq : v0 = tip w.1 := by
        have := tipAux_append rootVtx w0.1 v0
        rw [hw_eq] at this; exact this.symm
      refine ⟨.edge w0 v0 hv0 (1 - r) (by linarith) (by linarith), ?_, ?_⟩
      · have hch : childVtx w0 v0 hv0 = w := Subtype.ext hw_eq
        have hd1 : tvdist w w0 = 1 := by
          rw [← hch, tvdist_symm]
          have := tvdist_end_eq (.edge w0 v0 hv0 (1 - r) (by linarith) (by linarith))
          simp only [end1, end2, wt1, wt2] at this; linarith
        change tdist _ _ = r
        simp only [tdist, crossDist, end1, end2, wt1, wt2, hch, tvdist_self, hd1, zero_add, min_self]
        rw [min_eq_right (by linarith)]; ring
      · rcases v with a | b
        · cases ht1 : tip w.1 with
          | inl _ => rw [ht1] at hadj; exact False.elim hadj
          | inr b' =>
            have hv0' : v0 = Sum.inr b' := hv0_eq.trans ht1
            dsimp only [proj]; rw [hv_eq]
            revert hv0; rw [hv0']; intro _; rfl
        · cases ht1 : tip w.1 with
          | inl a' =>
            have hv0' : v0 = Sum.inl a' := hv0_eq.trans ht1
            dsimp only [proj]; rw [hv_eq]
            revert hv0; rw [hv0']; intro _; congr 1; ring
          | inr _ => rw [ht1] at hadj; exact False.elim hadj
    · -- Move along child edge!
      have hv_red : IsReduced (w.1 ++ [v]) :=
        isReduced_append_singleton.mpr ⟨w.2, hadj, fun p hp => by intro h; subst h; exact hprev hp⟩
      refine ⟨.edge w v hv_red r hr0 (by linarith), ?_, ?_⟩
      · have hd1 : tvdist w (childVtx w v hv_red) = 1 := by
          have := tvdist_end_eq (.edge w v hv_red r hr0 (by linarith))
          simp only [end1, end2, wt1, wt2] at this; linarith
        change tdist _ _ = r
        simp only [tdist, crossDist, end1, end2, wt1, wt2, tvdist_self, hd1, zero_add, min_self]
        exact min_eq_left (by linarith)
      · rcases v with a | b
        · cases ht1 : tip w.1 with
          | inl _ => rw [ht1] at hadj; exact False.elim hadj
          | inr b' => simp only [proj, ht1]
        · cases ht1 : tip w.1 with
          | inl a' => simp only [proj, ht1]
          | inr _ => rw [ht1] at hadj; exact False.elim hadj
  cases htip : tip w.1 with
  | inl a =>
    have hz' : dist (BGraph.left a) z < 1 / 2 := by simpa [proj, projVtx, htip] using hz
    rcases BGraph.dist_left_lt_half hz' with rfl | ⟨b, t, ht0, ht1, rfl, ht⟩
    · exact ⟨.vtx w, by simp [proj, projVtx, htip], by simp [proj, projVtx, htip]⟩
    · obtain ⟨y, hyd, hyp⟩ := hstep (.inr b) t ht0 ht (by simp [htip, adjVtx])
      simp only [htip] at hyp
      refine ⟨y, hyp, ?_⟩
      rw [hyd]
      simp only [proj, projVtx, htip]
      have := BGraph.dist_left_mkEdge a b ⟨t, ht0.le, ht1.le⟩
      simpa [BGraph.mkEdge, ht0.ne', ht1.ne] using this.symm
  | inr b =>
    have hz' : dist (BGraph.right b) z < 1 / 2 := by simpa [proj, projVtx, htip] using hz
    rcases BGraph.dist_right_lt_half hz' with rfl | ⟨a, t, ht0, ht1, rfl, ht⟩
    · exact ⟨.vtx w, by simp [proj, projVtx, htip], by simp [proj, projVtx, htip]⟩
    · obtain ⟨y, hyd, hyp⟩ := hstep (.inl a) (1 - t) (sub_pos.mpr ht1) ht (by simp [htip, adjVtx])
      simp only [htip] at hyp
      have h1mt : 1 - (1 - t) = t := by ring
      have hyp' : proj y = BGraph.edge a b t ht0 ht1 := by
        simpa [h1mt] using hyp
      refine ⟨y, hyp', ?_⟩
      rw [hyd]
      simp only [proj, projVtx, htip]
      have := BGraph.dist_right_mkEdge a b ⟨t, ht0.le, ht1.le⟩
      simpa [BGraph.mkEdge, ht0.ne', ht1.ne] using this.symm

lemma exists_lift_of_dist_lt (y : UTree) (z : Γ) (hz : dist (proj y) z < 1 / 4) :
    ∃ y' : UTree, proj y' = z ∧ dist y y' = dist (proj y) z := by
  have hret : ∀ y' : UTree, proj y' = z → dist y y' < 1 →
      ∃ y'' : UTree, proj y'' = z ∧ dist y y'' = dist (proj y) z := by
    intro y' hp hd
    exact ⟨y', hp, by rw [← proj_isometry_of_dist_lt_one hd, hp]⟩
  cases y with
  | vtx w =>
    exact exists_lift_near_vtx w z (by linarith)
  | edge w v hv t ht0 ht1 =>
    by_cases hmid : dist (proj (.edge w v hv t ht0 ht1)) z < min t (1 - t)
    · have hadj := (isReduced_append_singleton.mp hv).2.1
      rcases v with a | b
      · cases h1 : tip w.1 with
        | inl _ => rw [h1] at hadj; exact False.elim hadj
        | inr b' =>
          simp only [proj, h1] at hmid hz
          have hmin_eq : min (1 - t) (1 - (1 - t)) = min t (1 - t) := by
            rw [show 1 - (1 - t) = t by ring, min_comm]
          rw [← hmin_eq] at hmid
          obtain ⟨s, hs0, hs1, rfl, _⟩ := BGraph.dist_edge_lt_min hmid
          refine hret (.edge w (.inl a) hv (1 - s) (sub_pos.mpr hs1) (by linarith))
            (by simp only [proj, h1]; congr 1; ring) ?_
          change tdist _ _ < 1
          simp only [tdist, and_self, ↓reduceIte]
          have : |(1 - t) - s| < 1 / 4 := by
            change BGraph.bdist _ _ < 1 / 4 at hz; simpa [BGraph.bdist] using hz
          have heq : t - (1 - s) = -((1 - t) - s) := by ring
          rw [heq, abs_neg]; linarith
      · cases h1 : tip w.1 with
        | inl a' =>
          simp only [proj, h1] at hmid hz
          obtain ⟨s, hs0, hs1, rfl, _⟩ := BGraph.dist_edge_lt_min hmid
          refine hret (.edge w (.inr b) hv s hs0 hs1) (by simp [proj, h1]) ?_
          change tdist _ _ < 1
          simp only [tdist, and_self, ↓reduceIte]
          have : |t - s| < 1 / 4 := by
            change BGraph.bdist _ _ < 1 / 4 at hz; simpa [BGraph.bdist] using hz
          linarith
        | inr _ => rw [h1] at hadj; exact False.elim hadj
    · push_neg at hmid
      have hmin_lt : min t (1 - t) < 1 / 4 := lt_of_le_of_lt hmid hz
      have hch_d : tvdist w (childVtx w v hv) = 1 := by
        have := tvdist_end_eq (.edge w v hv t ht0 ht1)
        simp only [end1, end2, wt1, wt2] at this; linarith
      rcases le_total t (1 - t) with hle | hle
      · rw [min_eq_left hle] at hmin_lt
        have hdy : dist (UTree.edge w v hv t ht0 ht1) (UTree.vtx w) = t := by
          rw [dist_comm]; change tdist _ _ = t
          simp only [tdist, crossDist, end1, end2, wt1, wt2, tvdist_self, hch_d, zero_add, min_self]
          exact min_eq_left (by linarith)
        have hdp : dist (proj (UTree.vtx w)) (proj (UTree.edge w v hv t ht0 ht1)) = t := by
          rw [proj_isometry_of_dist_lt_one (by rw [dist_comm, hdy]; linarith), dist_comm, hdy]
        have hdz : dist (proj (UTree.vtx w)) z < 1 / 2 :=
          lt_of_le_of_lt (dist_triangle _ (proj (UTree.edge w v hv t ht0 ht1)) _) (by linarith)
        obtain ⟨y', hp', hd'⟩ := exists_lift_near_vtx w z hdz
        refine hret y' hp' (lt_of_le_of_lt (dist_triangle _ (UTree.vtx w) _) (by linarith))
      · rw [min_eq_right hle] at hmin_lt
        have hdy : dist (UTree.edge w v hv t ht0 ht1) (UTree.vtx (childVtx w v hv)) = 1 - t := by
          rw [dist_comm]; change tdist _ _ = 1 - t
          have hch_d' : tvdist (childVtx w v hv) w = 1 := by rw [tvdist_symm, hch_d]
          simp only [tdist, crossDist, end1, end2, wt1, wt2, tvdist_self, hch_d', zero_add, min_self]
          exact min_eq_right (by linarith)
        have hdp : dist (proj (UTree.vtx (childVtx w v hv))) (proj (UTree.edge w v hv t ht0 ht1)) = 1 - t := by
          rw [proj_isometry_of_dist_lt_one (by rw [dist_comm, hdy]; linarith), dist_comm, hdy]
        have hdz : dist (proj (UTree.vtx (childVtx w v hv))) z < 1 / 2 :=
          lt_of_le_of_lt (dist_triangle _ (proj (UTree.edge w v hv t ht0 ht1)) _) (by linarith)
        obtain ⟨y', hp', hd'⟩ := exists_lift_near_vtx (childVtx w v hv) z hdz
        refine hret y' hp' (lt_of_le_of_lt (dist_triangle _ (UTree.vtx (childVtx w v hv)) _) (by linarith))

end UTree

/-! ### Section 4: Radial-ray lifting on I^n and Subsingleton (Pi n X u₀) -/

/-- Scale a point of the unit cube I^n toward the origin by s ∈ I. -/
def scaleCube {n : ℕ} (s : I) (y : I^(Fin n)) : I^(Fin n) :=
  fun i => ⟨(s : ℝ) * (y i : ℝ), mul_nonneg s.2.1 (y i).2.1, mul_le_one₀ s.2.2 (y i).2.1 (y i).2.2⟩

lemma continuous_scaleCube {n : ℕ} : Continuous (fun p : I × I^(Fin n) => scaleCube p.1 p.2) :=
  continuous_pi fun i => Continuous.subtype_mk (by fun_prop) _

lemma lift_cube_to_UTree {n : ℕ} (ψ : C(I^(Fin n), Γ)) (h0 : ψ (fun _ => 0) = BGraph.left (0, 0)) :
    ∃ ψt : C(I^(Fin n), UTree), (∀ y, UTree.proj (ψt y) = ψ y) ∧ ψt (fun _ => 0) = UTree.root := by
  let F : (I × I^(Fin n)) → Γ := fun p => ψ (scaleCube p.1 p.2)
  have hF_cont : Continuous F := ψ.continuous.comp continuous_scaleCube
  have hF_unif : UniformContinuous F :=
    CompactSpace.uniformContinuous_of_continuous hF_cont
  rw [Metric.uniformContinuous_iff] at hF_unif
  obtain ⟨δ, hδ_pos, hδ⟩ := hF_unif (1 / 8) (by norm_num)
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
  have hM_pos : 0 < M := by
    by_contra hc; push_neg at hc
    have hM0 : M = 0 := Nat.le_zero.mp hc
    subst hM0; simp at hM; linarith [div_pos one_pos hδ_pos]
  have hinvM_lt : (1 : ℝ) / (M : ℝ) < δ := by
    have hM' : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    rw [div_lt_iff₀ hM']
    have := (div_lt_iff₀ hδ_pos).mp hM
    linarith
  let tStep (k : ℕ) (hk : k ≤ M) : I :=
    ⟨(k : ℝ) / (M : ℝ), div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg M),
      (div_le_one (Nat.cast_pos.mpr hM_pos)).mpr (by exact_mod_cast hk)⟩
  have hstep_dist : ∀ k (hk : k + 1 ≤ M) (y : I^(Fin n)),
      dist (F (tStep k (Nat.le_of_succ_le hk), y)) (F (tStep (k + 1) hk, y)) < 1 / 8 := by
    intro k hk y
    apply hδ
    have hd : dist (tStep k (Nat.le_of_succ_le hk)) (tStep (k + 1) hk) < δ := by
      rw [Subtype.dist_eq, Real.dist_eq]
      have : (k : ℝ) / (M : ℝ) - ((k + 1 : ℕ) : ℝ) / (M : ℝ) = -(1 / (M : ℝ)) := by push_cast; ring
      rw [this, abs_neg, abs_of_pos (div_pos one_pos (Nat.cast_pos.mpr hM_pos))]
      exact hinvM_lt
    simpa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hd
  have hind : ∀ k (hk : k ≤ M),
      ∃ g : C(I^(Fin n), UTree),
        (∀ y, UTree.proj (g y) = F (tStep k hk, y)) ∧ g (fun _ => 0) = UTree.root := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨ContinuousMap.const _ UTree.root, fun y => ?_, rfl⟩
      have hsc : scaleCube (tStep 0 hk) y = (fun _ => 0) := by ext i; simp [scaleCube, tStep]
      simp only [ContinuousMap.const_apply, UTree.proj_root, F, hsc, h0]
    | succ k ih =>
      intro hk
      obtain ⟨g, hgp, hg0⟩ := ih (Nat.le_of_succ_le hk)
      have hex : ∀ y : I^(Fin n),
          ∃ y' : UTree, UTree.proj y' = F (tStep (k + 1) hk, y) ∧
            dist (g y) y' = dist (UTree.proj (g y)) (F (tStep (k + 1) hk, y)) := by
        intro y
        apply UTree.exists_lift_of_dist_lt (g y) (F (tStep (k + 1) hk, y))
        rw [hgp y]
        exact (hstep_dist k hk y).trans (by norm_num)
      let g' : (I^(Fin n)) → UTree := fun y => Classical.choose (hex y)
      have hg'_proj : ∀ y, UTree.proj (g' y) = F (tStep (k + 1) hk, y) :=
        fun y => (Classical.choose_spec (hex y)).1
      have hg'_dist : ∀ y, dist (g y) (g' y) < 1 / 8 := fun y => by
        rw [(Classical.choose_spec (hex y)).2, hgp y]
        exact hstep_dist k hk y
      have hg'_cont : Continuous g' := by
        rw [Metric.continuous_iff]
        intro y ε hε
        have hF_y : Continuous (fun z : I^(Fin n) => F (tStep (k + 1) hk, z)) :=
          hF_cont.comp (continuous_const.prodMk continuous_id)
        obtain ⟨δ1, hδ1, h1⟩ := Metric.continuous_iff.mp g.continuous y (1 / 4) (by norm_num)
        obtain ⟨δ2, hδ2, h2⟩ := Metric.continuous_iff.mp hF_y y ε hε
        refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun z hz => ?_⟩
        have hgz : dist (g z) (g y) < 1 / 4 := h1 z (lt_of_lt_of_le hz (min_le_left _ _))
        have hFz : dist (F (tStep (k + 1) hk, z)) (F (tStep (k + 1) hk, y)) < ε :=
          h2 z (lt_of_lt_of_le hz (min_le_right _ _))
        have hlt1 : dist (g' z) (g' y) < 1 := by
          calc dist (g' z) (g' y)
              ≤ dist (g' z) (g z) + dist (g z) (g' y) := dist_triangle _ _ _
            _ ≤ dist (g' z) (g z) + (dist (g z) (g y) + dist (g y) (g' y)) := by
                linarith [dist_triangle (g z) (g y) (g' y)]
            _ < 1 / 8 + (1 / 4 + 1 / 8) := by
                rw [dist_comm (g' z) (g z)]
                linarith [hg'_dist z, hg'_dist y, hgz]
            _ = 1 / 2 := by norm_num
            _ < 1 := by norm_num
        rw [← UTree.proj_isometry_of_dist_lt_one hlt1, hg'_proj z, hg'_proj y]
        exact hFz
      have hg'0 : g' (fun _ => 0) = UTree.root := by
        have hsc0 : scaleCube (tStep (k + 1) hk) (fun _ : Fin n => (0 : I)) = (fun _ => 0) := by
          ext i; simp [scaleCube]
        have hproj0 : UTree.proj (g' (fun _ => 0)) = UTree.proj UTree.root := by
          rw [hg'_proj, UTree.proj_root]; dsimp only [F]; rw [hsc0, h0]
        have hd0 : dist (g' (fun _ => 0)) UTree.root < 1 := by
          rw [← hg0, dist_comm]; exact (hg'_dist _).trans (by norm_num)
        have hdist0 : dist (g' (fun _ => 0)) UTree.root = 0 := by
          rw [← UTree.proj_isometry_of_dist_lt_one hd0, hproj0, dist_self]
        exact dist_eq_zero.mp hdist0
      exact ⟨⟨g', hg'_cont⟩, hg'_proj, hg'0⟩
  obtain ⟨g, hgp, hg0⟩ := hind M le_rfl
  refine ⟨g, fun y => ?_, hg0⟩
  rw [hgp y]
  have htM : tStep M le_rfl = 1 := by
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM_pos)
    ext; simp [tStep, div_self hM0]
  have hsc1 : scaleCube (tStep M le_rfl) y = y := by
    ext i; simp [scaleCube, htM]
  simp [F, hsc1]

lemma pi_subsingleton_at_u₀ {n : ℕ} (hn : 2 ≤ n) :
    Subsingleton (HomotopyGroup.Pi n XSpace u₀) := by
  refine ⟨fun a b => ?_⟩
  refine Quotient.inductionOn₂ a b fun φ₁ φ₂ => ?_
  suffices htriv : ∀ φ : Ω^ (Fin n) XSpace u₀, GenLoop.Homotopic φ GenLoop.const by
    exact Quotient.sound ((htriv φ₁).trans (htriv φ₂).symm)
  intro φ
  -- Step 1: φ is homotopic rel boundary to gMap ∘ fMap ∘ φ via straight-line homotopy
  let gfφ : C(I^(Fin n), XSpace) :=
    (⟨gMap, continuous_gMap⟩ : C(Γ, XSpace)).comp ((⟨fMap, continuous_fMap⟩ : C(XSpace, Γ)).comp φ.1)
  have hgfφ_hom : ContinuousMap.HomotopicRel φ.1 gfφ (Cube.boundary (Fin n)) := by
    refine ⟨⟨⟨⟨fun p => ⟨fun j => (1 - (p.1 : ℝ)) * (φ.1 p.2).1 j +
        (p.1 : ℝ) * (gMap (fMap (φ.1 p.2))).1 j, straight_homotopy_mem p.1 (φ.1 p.2)⟩, ?_⟩,
      ?_, ?_⟩, ?_⟩⟩
    · refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
      have h1 : Continuous (fun p : I × I^(Fin n) => (φ.1 p.2).1 j) :=
        (continuous_apply j).comp (continuous_subtype_val.comp (φ.1.continuous.comp continuous_snd))
      have h2 : Continuous (fun p : I × I^(Fin n) => (gMap (fMap (φ.1 p.2))).1 j) :=
        (continuous_apply j).comp (continuous_subtype_val.comp
          (continuous_gMap.comp (continuous_fMap.comp (φ.1.continuous.comp continuous_snd))))
      fun_prop
    · intro y; ext j; simp
    · intro y; ext j; simp [gfφ]
    · intro s y hy
      have hφy : φ.1 y = u₀ := φ.2 y hy
      change (⟨fun j => (1 - (s : ℝ)) * (φ.1 y).1 j + (s : ℝ) * (gMap (fMap (φ.1 y))).1 j, _⟩ : XSpace) = φ.1 y
      ext j; simp [hφy, fMap_u₀, gMap_left_zero]; ring
  -- Step 2: lift ψ = fMap ∘ φ to UTree
  let ψ : C(I^(Fin n), Γ) := (⟨fMap, continuous_fMap⟩ : C(XSpace, Γ)).comp φ.1
  have hc0_mem : (fun _ : Fin n => (0 : I)) ∈ Cube.boundary (Fin n) :=
    ⟨⟨0, by omega⟩, Or.inl rfl⟩
  have hψ0 : ψ (fun _ => 0) = BGraph.left (0, 0) := by
    simp [ψ, φ.2 _ hc0_mem, fMap_u₀]
  obtain ⟨ψt, hψt_proj, hψt0⟩ := lift_cube_to_UTree ψ hψ0
  -- On Cube.boundary (Fin n), ψt is constant = UTree.root!
  have hψt_bdry : ∀ y ∈ Cube.boundary (Fin n), ψt y = UTree.root := by
    have hconn : IsConnected (Cube.boundary (Fin n)) :=
      (isPathConnected_cube_boundary hn).isConnected
    -- The set {y ∈ boundary | ψt y = root} is nonempty and clopen in boundary!
    let S : Set (Cube.boundary (Fin n)) := {y | ψt y.1 = UTree.root}
    have hS_closed : IsClosed S :=
      isClosed_eq (ψt.continuous.comp continuous_subtype_val) continuous_const
    have hS_open : IsOpen S := by
      rw [Metric.isOpen_iff]
      intro y hy
      obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp ψt.continuous y.1 (1 / 2) (by norm_num)
      refine ⟨δ, hδ, fun z hz => ?_⟩
      have hdz : dist (ψt z.1) UTree.root < 1 / 2 := by
        rw [← hy]; exact hball z.1 hz
      have hpz : UTree.proj (ψt z.1) = UTree.proj UTree.root := by
        rw [hψt_proj z.1, UTree.proj_root]
        simp [ψ, φ.2 z.1 z.2, fMap_u₀]
      have h0 : dist (ψt z.1) UTree.root = 0 := by
        rw [← UTree.proj_isometry_of_dist_lt_one (by linarith), hpz, dist_self]
      exact dist_eq_zero.mp h0
    have hS_ne : S.Nonempty := ⟨⟨fun _ => 0, hc0_mem⟩, hψt0⟩
    haveI : ConnectedSpace (Cube.boundary (Fin n)) := Subtype.connectedSpace hconn
    have hS_univ : S = univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ hS_ne
    intro y hy
    have : (⟨y, hy⟩ : Cube.boundary (Fin n)) ∈ S := by rw [hS_univ]; trivial
    exact this
  -- Step 3: contract ψt to UTree.root via UTree.retract and project back to XSpace!
  have hgfφ_const : ContinuousMap.HomotopicRel gfφ (ContinuousMap.const _ u₀) (Cube.boundary (Fin n)) := by
    refine ⟨⟨⟨⟨fun p => gMap (UTree.proj (UTree.retract p.1 (ψt p.2))),
      continuous_gMap.comp (UTree.continuous_proj_real.comp
        (UTree.continuous_retract.comp (continuous_fst.prodMk (ψt.continuous.comp continuous_snd))))⟩,
      ?_, ?_⟩, ?_⟩⟩
    · intro y; simp [gfφ, ψ, UTree.retract_zero, hψt_proj]
    · intro y; simp [UTree.retract_one, UTree.proj_root, gMap_left_zero]
    · intro s y hy
      change gMap (UTree.proj (UTree.retract s (ψt y))) = gfφ y
      simp [gfφ, hψt_bdry y hy, UTree.retract_root, UTree.proj_root, gMap_left_zero, φ.2 y hy, fMap_u₀]
  exact hgfφ_hom.trans hgfφ_const

/-! ### Section 5: Basepoint change via collar homotopy and final theorem -/

def clampI (r : ℝ) : I :=
  ⟨max 0 (min 1 r), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma continuous_clampI : Continuous clampI :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

def cubeRadius {n : ℕ} [NeZero n] (y : I^(Fin n)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n => |2 * (y i : ℝ) - 1|)

lemma continuous_cubeRadius {n : ℕ} [NeZero n] : Continuous (cubeRadius (n := n)) := by
  unfold cubeRadius
  have h : ∀ (s : Finset (Fin n)) (hs : s.Nonempty),
      Continuous (fun y : I^(Fin n) => s.sup' hs (fun i => |2 * (y i : ℝ) - 1|)) := by
    intro s hs
    refine Finset.Nonempty.cons_induction (fun a => ?_) (fun a t ha ht ih => ?_) hs
    · simp only [Finset.sup'_singleton]; fun_prop
    · simp only [Finset.sup'_cons ht]
      exact (by fun_prop : Continuous fun y : I^(Fin n) => |2 * (y a : ℝ) - 1|).max ih
  exact h Finset.univ Finset.univ_nonempty

lemma cubeRadius_nonneg {n : ℕ} [NeZero n] (y : I^(Fin n)) : 0 ≤ cubeRadius y := by
  have h := Finset.le_sup' (f := fun i : Fin n => |2 * (y i : ℝ) - 1|) (Finset.mem_univ (0 : Fin n))
  exact le_trans (abs_nonneg _) h

lemma cubeRadius_le_one {n : ℕ} [NeZero n] (y : I^(Fin n)) : cubeRadius y ≤ 1 := by
  refine Finset.sup'_le _ _ fun i _ => ?_
  rw [abs_le]; constructor <;> linarith [(y i).2.1, (y i).2.2]

lemma cubeRadius_eq_one_iff {n : ℕ} [NeZero n] (y : I^(Fin n)) :
    cubeRadius y = 1 ↔ y ∈ Cube.boundary (Fin n) := by
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i : Fin n => |2 * (y i : ℝ) - 1|)
    rw [cubeRadius] at h
    rw [h] at hi
    rcases eq_or_eq_neg_of_abs_eq hi.symm with h1 | h1
    · exact ⟨i, Or.inr (Subtype.ext (by simp only [Set.Icc.coe_one]; linarith))⟩
    · exact ⟨i, Or.inl (Subtype.ext (by simp only [Set.Icc.coe_zero]; linarith))⟩
  · rintro ⟨i, hi | hi⟩
    · apply le_antisymm (cubeRadius_le_one y)
      have h := Finset.le_sup' (f := fun j : Fin n => |2 * (y j : ℝ) - 1|) (Finset.mem_univ i)
      simp only [hi, Set.Icc.coe_zero, mul_zero, zero_sub, abs_neg, abs_one] at h; exact h
    · apply le_antisymm (cubeRadius_le_one y)
      have h := Finset.le_sup' (f := fun j : Fin n => |2 * (y j : ℝ) - 1|) (Finset.mem_univ i)
      simp only [hi, Set.Icc.coe_one, mul_one] at h
      norm_num at h; exact h

/-- Dilate a point of I^n from the center (1/2, ..., 1/2) by factor c ≥ 1, clamped to I^n. -/
def dilateCube {n : ℕ} (c : ℝ) (y : I^(Fin n)) : I^(Fin n) :=
  fun i => clampI (c * ((y i : ℝ) - 1 / 2) + 1 / 2)

lemma continuous_dilateCube {n : ℕ} :
    Continuous (fun p : ℝ × I^(Fin n) => dilateCube p.1 p.2) :=
  continuous_pi fun i => continuous_clampI.comp (by fun_prop)

lemma dilateCube_one {n : ℕ} (y : I^(Fin n)) : dilateCube 1 y = y := by
  ext i; simp only [dilateCube, clampI, one_mul, sub_add_cancel]
  rw [min_eq_right (y i).2.2, max_eq_right (y i).2.1]

lemma dilateCube_mem_boundary {n : ℕ} [NeZero n] {c : ℝ} (hc : 1 ≤ c) {y : I^(Fin n)}
    (hy : 1 / c ≤ cubeRadius y) : dilateCube c y ∈ Cube.boundary (Fin n) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : Fin n => |2 * (y i : ℝ) - 1|)
  have hi' : 1 / c ≤ |2 * (y i : ℝ) - 1| := hi ▸ hy
  have hc0 : 0 < c := by linarith
  have hmul : 1 ≤ c * |2 * (y i : ℝ) - 1| := by rwa [div_le_iff₀ hc0, mul_comm] at hi'
  rcases le_or_gt (2 * (y i : ℝ) - 1) 0 with hneg | hpos
  · rw [abs_of_nonpos hneg] at hmul
    refine ⟨i, Or.inl (Subtype.ext ?_)⟩
    simp only [dilateCube, clampI, Set.Icc.coe_zero]
    have hle : c * ((y i : ℝ) - 1 / 2) + 1 / 2 ≤ 0 := by linarith
    rw [min_eq_right (by linarith), max_eq_left hle]
  · rw [abs_of_pos hpos] at hmul
    refine ⟨i, Or.inr (Subtype.ext ?_)⟩
    simp only [dilateCube, clampI, Set.Icc.coe_one]
    have hge : 1 ≤ c * ((y i : ℝ) - 1 / 2) + 1 / 2 := by linarith
    rw [min_eq_left hge, max_eq_right zero_le_one]

lemma pi_subsingleton_of_joined {n : ℕ} (hn : 2 ≤ n) {x y₀ : XSpace} (hxy : Joined x y₀)
    (hsub : Subsingleton (HomotopyGroup.Pi n XSpace y₀)) :
    Subsingleton (HomotopyGroup.Pi n XSpace x) := by
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨γ⟩ := hxy
  refine ⟨fun a b => ?_⟩
  refine Quotient.inductionOn₂ a b fun φ₁ φ₂ => ?_
  suffices htriv : ∀ φ : Ω^ (Fin n) XSpace x, GenLoop.Homotopic φ GenLoop.const by
    exact Quotient.sound ((htriv φ₁).trans (htriv φ₂).symm)
  intro φ
  -- Step 1: φ is homotopic rel boundary to φ4 := φ ∘ dilateCube 4
  let φ4 : C(I^(Fin n), XSpace) := φ.1.comp ⟨dilateCube 4, continuous_dilateCube.comp (continuous_const.prodMk continuous_id)⟩
  have h1 : ContinuousMap.HomotopicRel φ.1 φ4 (Cube.boundary (Fin n)) := by
    refine ⟨⟨⟨⟨fun p => φ.1 (dilateCube (1 + 3 * (p.1 : ℝ)) p.2),
      φ.1.continuous.comp (continuous_dilateCube.comp ((by fun_prop : Continuous fun p : I × I^(Fin n) => 1 + 3 * (p.1 : ℝ)).prodMk continuous_snd))⟩,
      ?_, ?_⟩, ?_⟩⟩
    · intro y; simp [dilateCube_one]
    · intro y; simp [φ4]; norm_num
    · intro s y hy
      have hc : 1 ≤ 1 + 3 * (s : ℝ) := by linarith [s.2.1]
      have hrad : 1 / (1 + 3 * (s : ℝ)) ≤ cubeRadius y := by
        rw [(cubeRadius_eq_one_iff y).mpr hy]
        exact (div_le_one (by linarith)).mpr hc
      change φ.1 (dilateCube (1 + 3 * (s : ℝ)) y) = φ.1 y
      rw [φ.2 _ (dilateCube_mem_boundary hc hrad), φ.2 y hy]
  -- Step 2: construct ψ : Ω^ (Fin n) XSpace y₀ (equals φ(dilateCube 2 y) on ρ ≤ 1/2, γ(2ρ - 1) on ρ ≥ 1/2)
  let ψFun : (I^(Fin n)) → XSpace := fun y =>
    if cubeRadius y ≤ 1 / 2 then φ.1 (dilateCube 2 y)
    else γ (clampI (2 * cubeRadius y - 1))
  have hψ_cont : Continuous ψFun := by
    refine Continuous.if_le
      (φ.1.continuous.comp (continuous_dilateCube.comp (continuous_const.prodMk continuous_id)))
      (γ.continuous.comp (continuous_clampI.comp ((continuous_const.mul continuous_cubeRadius).sub continuous_const)))
      continuous_cubeRadius continuous_const (fun y hy => ?_)
    have hbd : dilateCube 2 y ∈ Cube.boundary (Fin n) :=
      dilateCube_mem_boundary (by norm_num) (by linarith)
    rw [φ.2 _ hbd]
    have hcl : clampI (2 * cubeRadius y - 1) = 0 := by ext; simp [clampI, hy]
    rw [hcl, γ.source]
  let ψ : Ω^ (Fin n) XSpace y₀ := ⟨⟨ψFun, hψ_cont⟩, fun y hy => by
    have hr := (cubeRadius_eq_one_iff y).mpr hy
    have hnot : ¬ cubeRadius y ≤ 1 / 2 := by linarith
    simp only [ContinuousMap.coe_mk, ψFun, hnot, ↓reduceIte]
    have hcl : clampI (2 * cubeRadius y - 1) = 1 := by
      ext; simp only [clampI, hr, Set.Icc.coe_one]; norm_num
    rw [hcl, γ.target]⟩
  -- By hsub, ψ is homotopic rel boundary to const y₀!
  have hψ_hom : ContinuousMap.HomotopicRel ψ.1 (ContinuousMap.const _ y₀) (Cube.boundary (Fin n)) := by
    have : (⟦ψ⟧ : HomotopyGroup.Pi n XSpace y₀) = ⟦GenLoop.const⟧ := hsub.elim _ _
    exact Quotient.exact this
  obtain ⟨K⟩ := hψ_hom
  -- Step 3: wrap ψ on ρ ≤ 1/2 with γ(2 - 2ρ) on ρ ≥ 1/2
  let wrapFun : (I^(Fin n)) → XSpace := fun y =>
    if cubeRadius y ≤ 1 / 2 then ψ.1 (dilateCube 2 y)
    else γ (clampI (2 - 2 * cubeRadius y))
  have hwrap_cont : Continuous wrapFun := by
    refine Continuous.if_le
      (ψ.1.continuous.comp (continuous_dilateCube.comp (continuous_const.prodMk continuous_id)))
      (γ.continuous.comp (continuous_clampI.comp (continuous_const.sub (continuous_const.mul continuous_cubeRadius))))
      continuous_cubeRadius continuous_const (fun y hy => ?_)
    have hbd : dilateCube 2 y ∈ Cube.boundary (Fin n) :=
      dilateCube_mem_boundary (by norm_num) (by linarith)
    rw [ψ.2 _ hbd]
    have hcl : clampI (2 - 2 * cubeRadius y) = 1 := by
      ext; simp only [clampI, hy, Set.Icc.coe_one]; norm_num
    rw [hcl, γ.target]
  let wrapMap : C(I^(Fin n), XSpace) := ⟨wrapFun, hwrap_cont⟩
  -- Key identity: cubeRadius (dilateCube 2 y) = 2 * cubeRadius y when cubeRadius y ≤ 1/2
  have hrad_dil2 : ∀ y : I^(Fin n), cubeRadius y ≤ 1 / 2 → cubeRadius (dilateCube 2 y) = 2 * cubeRadius y := by
    intro y hy
    unfold cubeRadius
    have hmul : 2 * Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n => |2 * (y i : ℝ) - 1|) =
        Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n => 2 * |2 * (y i : ℝ) - 1|) := by
      apply le_antisymm
      · obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin n => |2 * (y i : ℝ) - 1|)
        rw [hmax]
        exact Finset.le_sup' (f := fun i : Fin n => 2 * |2 * (y i : ℝ) - 1|) hi
      · refine Finset.sup'_le _ _ fun i hi => ?_
        exact mul_le_mul_of_nonneg_left (Finset.le_sup' (f := fun j : Fin n => |2 * (y j : ℝ) - 1|) hi) (by norm_num)
    rw [hmul]
    congr 1; ext i
    have hi : |2 * (y i : ℝ) - 1| ≤ 1 / 2 :=
      (Finset.le_sup' (f := fun j : Fin n => |2 * (y j : ℝ) - 1|) (Finset.mem_univ i)).trans hy
    rw [abs_le] at hi
    have hval : (dilateCube 2 y i : ℝ) = 2 * ((y i : ℝ) - 1 / 2) + 1 / 2 := by
      simp only [dilateCube, clampI]
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    rw [hval, show 2 * (2 * ((y i : ℝ) - 1 / 2) + 1 / 2) - 1 = 2 * (2 * (y i : ℝ) - 1) by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hdil22 : ∀ y : I^(Fin n), cubeRadius y ≤ 1 / 4 → dilateCube 2 (dilateCube 2 y) = dilateCube 4 y := by
    intro y hy
    ext i
    have hi : |2 * (y i : ℝ) - 1| ≤ 1 / 4 :=
      (Finset.le_sup' (f := fun j : Fin n => |2 * (y j : ℝ) - 1|) (Finset.mem_univ i)).trans hy
    rw [abs_le] at hi
    have hval : (dilateCube 2 y i : ℝ) = 2 * ((y i : ℝ) - 1 / 2) + 1 / 2 := by
      simp only [dilateCube, clampI]
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    change (clampI (2 * ((dilateCube 2 y i : ℝ) - 1 / 2) + 1 / 2) : ℝ) =
      (clampI (4 * ((y i : ℝ) - 1 / 2) + 1 / 2) : ℝ)
    rw [hval, show 2 * (2 * ((y i : ℝ) - 1 / 2) + 1 / 2 - 1 / 2) + 1 / 2 =
      4 * ((y i : ℝ) - 1 / 2) + 1 / 2 by ring]
  -- Step 3a: φ4 is homotopic rel boundary to wrapMap
  have h2 : ContinuousMap.HomotopicRel φ4 wrapMap (Cube.boundary (Fin n)) := by
    let tent (r : ℝ) : ℝ := min (4 * r - 1) (2 - 2 * r)
    let H2Fun : (I × I^(Fin n)) → XSpace := fun p =>
      if cubeRadius p.2 ≤ 1 / 4 then φ4 p.2
      else γ (clampI ((p.1 : ℝ) * tent (cubeRadius p.2)))
    have hH2_cont : Continuous H2Fun := by
      refine Continuous.if_le
        (φ4.continuous.comp continuous_snd)
        (γ.continuous.comp (continuous_clampI.comp (by
          have hcr : Continuous (fun p : I × I^(Fin n) => cubeRadius p.2) :=
            continuous_cubeRadius.comp continuous_snd
          have : Continuous (fun p : I × I^(Fin n) => tent (cubeRadius p.2)) :=
            ((continuous_const.mul hcr).sub continuous_const).min
              (continuous_const.sub (continuous_const.mul hcr))
          exact (continuous_subtype_val.comp continuous_fst).mul this)))
        (continuous_cubeRadius.comp continuous_snd) continuous_const (fun p hp => ?_)
      have hbd : dilateCube 4 p.2 ∈ Cube.boundary (Fin n) :=
        dilateCube_mem_boundary (by norm_num) (by linarith)
      have htent : tent (cubeRadius p.2) = 0 := by simp [tent, hp]; norm_num
      have hcl : clampI ((p.1 : ℝ) * tent (cubeRadius p.2)) = 0 := by ext; simp [clampI, htent]
      simp only [φ4, ContinuousMap.coe_comp, ContinuousMap.coe_mk, Function.comp_apply,
        φ.2 _ hbd, hcl, γ.source]
    refine ⟨⟨⟨⟨H2Fun, hH2_cont⟩, ?_, ?_⟩, ?_⟩⟩
    · intro y
      simp only [H2Fun]
      split_ifs with hr
      · rfl
      · have hbd : dilateCube 4 y ∈ Cube.boundary (Fin n) :=
          dilateCube_mem_boundary (by norm_num) (by linarith)
        have hcl : clampI ((0 : ℝ) * tent (cubeRadius y)) = 0 := by ext; simp [clampI]
        simp only [Set.Icc.coe_zero, hcl, γ.source, φ4, ContinuousMap.coe_comp, ContinuousMap.coe_mk,
          Function.comp_apply, φ.2 _ hbd]
    · intro y
      simp only [ContinuousMap.coe_mk, H2Fun, Set.Icc.coe_one, one_mul, wrapMap, wrapFun]
      by_cases hr14 : cubeRadius y ≤ 1 / 4
      · have hr12 : cubeRadius y ≤ 1 / 2 := by linarith
        have hr2 : cubeRadius (dilateCube 2 y) ≤ 1 / 2 := by rw [hrad_dil2 y hr12]; linarith
        rw [if_pos hr14, if_pos hr12]
        simp only [ψ, ContinuousMap.coe_mk, ψFun]
        rw [if_pos hr2, hdil22 y hr14]
        rfl
      · rw [if_neg hr14]
        by_cases hr12 : cubeRadius y ≤ 1 / 2
        · rw [if_pos hr12]
          have hr2 : ¬ cubeRadius (dilateCube 2 y) ≤ 1 / 2 := by rw [hrad_dil2 y hr12]; linarith
          simp only [ψ, ContinuousMap.coe_mk, ψFun]
          rw [if_neg hr2, hrad_dil2 y hr12]
          have htent : tent (cubeRadius y) = 4 * cubeRadius y - 1 :=
            min_eq_left (by linarith)
          rw [htent]; congr 2; ring
        · rw [if_neg hr12]
          have htent : tent (cubeRadius y) = 2 - 2 * cubeRadius y :=
            min_eq_right (by linarith)
          rw [htent]
    · intro s y hy
      have hr := (cubeRadius_eq_one_iff y).mpr hy
      have hnot : ¬ cubeRadius y ≤ 1 / 4 := by linarith
      have htent : tent (cubeRadius y) = 0 := by simp [tent, hr]
      have hcl : clampI ((s : ℝ) * tent (cubeRadius y)) = 0 := by ext; simp [clampI, htent]
      have hbd : dilateCube 4 y ∈ Cube.boundary (Fin n) :=
        dilateCube_mem_boundary (by norm_num) (by linarith)
      simp only [ContinuousMap.coe_mk, H2Fun, hnot, ↓reduceIte, hcl, γ.source, φ4,
        ContinuousMap.coe_comp, Function.comp_apply, φ.2 _ hbd]
  -- Step 3b: wrapMap is homotopic rel boundary to constWrap (y₀ on ρ ≤ 1/2, γ(2-2ρ) on ρ ≥ 1/2)
  let constWrapFun : (I^(Fin n)) → XSpace := fun y =>
    if cubeRadius y ≤ 1 / 2 then y₀ else γ (clampI (2 - 2 * cubeRadius y))
  have hcw_cont : Continuous constWrapFun :=
    Continuous.if_le continuous_const
      (γ.continuous.comp (continuous_clampI.comp (continuous_const.sub (continuous_const.mul continuous_cubeRadius))))
      continuous_cubeRadius continuous_const (fun y hy => by
        have hcl : clampI (2 - 2 * cubeRadius y) = 1 := by
          ext; simp only [clampI, hy, Set.Icc.coe_one]; norm_num
        rw [hcl, γ.target])
  let constWrap : C(I^(Fin n), XSpace) := ⟨constWrapFun, hcw_cont⟩
  have h3 : ContinuousMap.HomotopicRel wrapMap constWrap (Cube.boundary (Fin n)) := by
    let H3Fun : (I × I^(Fin n)) → XSpace := fun p =>
      if cubeRadius p.2 ≤ 1 / 2 then K (p.1, dilateCube 2 p.2)
      else γ (clampI (2 - 2 * cubeRadius p.2))
    have hH3_cont : Continuous H3Fun :=
      Continuous.if_le
        (K.continuous.comp (continuous_fst.prodMk (continuous_dilateCube.comp (continuous_const.prodMk continuous_snd))))
        (γ.continuous.comp (continuous_clampI.comp (continuous_const.sub (continuous_const.mul (continuous_cubeRadius.comp continuous_snd)))))
        (continuous_cubeRadius.comp continuous_snd) continuous_const (fun p hp => by
          have hbd : dilateCube 2 p.2 ∈ Cube.boundary (Fin n) :=
            dilateCube_mem_boundary (by norm_num) (by linarith)
          have hK : K (p.1, dilateCube 2 p.2) = ψ.1 (dilateCube 2 p.2) :=
            K.prop' p.1 (dilateCube 2 p.2) hbd
          have hcl : clampI (2 - 2 * cubeRadius p.2) = 1 := by
            ext; simp only [clampI, hp, Set.Icc.coe_one]; norm_num
          rw [hK, ψ.2 _ hbd, hcl, γ.target])
    refine ⟨⟨⟨⟨H3Fun, hH3_cont⟩, ?_, ?_⟩, ?_⟩⟩
    · intro y; simp only [ContinuousMap.coe_mk, H3Fun, wrapMap, wrapFun]
      split_ifs <;> simp
    · intro y; simp only [ContinuousMap.coe_mk, H3Fun, constWrap, constWrapFun]
      split_ifs <;> simp
    · intro s y hy
      have hr := (cubeRadius_eq_one_iff y).mpr hy
      have hnot : ¬ cubeRadius y ≤ 1 / 2 := by linarith
      change H3Fun (s, y) = wrapMap y
      simp only [H3Fun, wrapMap, ContinuousMap.coe_mk, wrapFun]
      rw [if_neg hnot, if_neg hnot]
  -- Step 3c: constWrap is homotopic rel boundary to const x
  have h4 : ContinuousMap.HomotopicRel constWrap (ContinuousMap.const _ x) (Cube.boundary (Fin n)) := by
    let H4Fun : (I × I^(Fin n)) → XSpace := fun p =>
      γ (clampI ((1 - (p.1 : ℝ)) * min 1 (2 - 2 * cubeRadius p.2)))
    have hH4_cont : Continuous H4Fun :=
      γ.continuous.comp (continuous_clampI.comp (by
        have hc1 : Continuous (fun p : I × I^(Fin n) => 1 - (p.1 : ℝ)) := by fun_prop
        have hc2 : Continuous (fun p : I × I^(Fin n) => min (1 : ℝ) (2 - 2 * cubeRadius p.2)) :=
          continuous_const.min (continuous_const.sub (continuous_const.mul (continuous_cubeRadius.comp continuous_snd)))
        exact hc1.mul hc2))
    refine ⟨⟨⟨⟨H4Fun, hH4_cont⟩, ?_, ?_⟩, ?_⟩⟩
    · intro y
      simp only [ContinuousMap.coe_mk, H4Fun, Set.Icc.coe_zero, sub_zero, one_mul, constWrap, constWrapFun]
      by_cases hr : cubeRadius y ≤ 1 / 2
      · rw [if_pos hr]
        have hm : min (1 : ℝ) (2 - 2 * cubeRadius y) = 1 := min_eq_left (by linarith)
        have hcl : clampI 1 = 1 := by ext; simp [clampI]
        rw [hm, hcl, γ.target]
      · rw [if_neg hr]
        have hm : min (1 : ℝ) (2 - 2 * cubeRadius y) = 2 - 2 * cubeRadius y := min_eq_right (by linarith)
        rw [hm]
    · intro y
      have hcl : clampI ((1 - (1 : ℝ)) * min 1 (2 - 2 * cubeRadius y)) = 0 := by ext; simp [clampI]
      simp only [ContinuousMap.coe_mk, H4Fun, Set.Icc.coe_one, hcl, γ.source, ContinuousMap.const_apply]
    · intro s y hy
      have hr := (cubeRadius_eq_one_iff y).mpr hy
      have hm : min (1 : ℝ) (2 - 2 * cubeRadius y) = 0 := by rw [hr]; norm_num
      have hcl : clampI ((1 - (s : ℝ)) * 0) = 0 := by ext; simp [clampI]
      have hnot : ¬ cubeRadius y ≤ 1 / 2 := by linarith
      have hcl2 : clampI (2 - 2 * cubeRadius y) = 0 := by ext; simp [clampI, hr]
      simp only [ContinuousMap.coe_mk, H4Fun, hm, hcl, constWrap, constWrapFun, hnot, ↓reduceIte, hcl2]
  exact ((h1.trans h2).trans h3).trans h4

theorem main_proof :
    let Z : Set ℝ := Set.range (fun k : ℤ => (k : ℝ))
    let M₁ : Set (Fin 4 → ℝ) := {p | p 2 ∈ Z ∧ p 3 ∈ Z}
    let M₂ : Set (Fin 4 → ℝ) := {p | p 0 ∈ Z ∧ p 3 ∈ Z}
    let M₃ : Set (Fin 4 → ℝ) := {p | p 1 ∈ Z ∧ p 2 ∈ Z}
    let M₄ : Set (Fin 4 → ℝ) := {p | p 0 ∈ Z ∧ p 1 ∈ Z}
    let X : Type := ↥((M₁ ∪ M₂ ∪ M₃ ∪ M₄)ᶜ)
    PathConnectedSpace X ∧
      (∀ (n : ℕ), 2 ≤ n → ∀ x : X, Subsingleton (HomotopyGroup.Pi n X x)) := by
  refine ⟨pathConnectedSpace_XSpace, fun n hn x => ?_⟩
  have hjoin : Joined x u₀ := pathConnectedSpace_XSpace.joined x u₀
  exact pi_subsingleton_of_joined hn hjoin (pi_subsingleton_at_u₀ hn)

end

end OMA.Mo18752Proof


theorem OMA.solution : type_of% @OMA.S_mo_18752.main :=
  OMA.Mo18752Proof.main_proof
