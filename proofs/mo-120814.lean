/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @shalunov (upstream commit 244f93d02d69821d15caa469f08ff1dd79ac2539).
Proof from @julianibarz (PR #134276, commit d5a09b51c8384c4334292099008227ee2718ce06).
Source: https://github.com/lefttosolve2/open-math-agents/blob/d5a09b51c8384c4334292099008227ee2718ce06/proofs/mo-120814.lean
Changes: added source attribution, normalized line endings, and addressed Lean warnings.
-/

import OMAStatements.S_mo_120814

namespace OMA.Geodesics120814

open OMA.S_mo_120814

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

-- Taking m = a represents a single edge. Otherwise a–m–c is a two-edge path.
def Short (G : SimpleGraph V) (v a c m : V) : Prop :=
  m ≠ v ∧ (m = a ∨ G.Adj a m) ∧ G.Adj m c

def bit (a c x y : V) : ZMod 2 :=
  (if x = a ∧ y = c then 1 else 0) + (if x = c ∧ y = a then 1 else 0)

lemma add2 (x : ZMod 2) : x + x = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  rw [← two_mul, h, zero_mul]

omit [Fintype V] in
lemma bit_symm (a c x y : V) : bit a c x y = bit a c y x := by
  unfold bit
  simp only [and_comm (a := y = _)]
  rw [add_comm]

omit [Fintype V] in
lemma bit_zero {a c x y : V} (h : a = c ∨ (¬ (x = a ∧ y = c) ∧ ¬ (x = c ∧ y = a))) :
    bit a c x y = 0 := by
  rcases h with h | ⟨h₁, h₂⟩
  · subst c
    exact add2 _
  · simp [bit, h₁, h₂]

lemma bit_row (a c x : V) :
    ∑ y : V, bit a c x y = (if x = a then 1 else 0) + (if x = c then 1 else 0) := by
  simp only [bit, Finset.sum_add_distrib, ite_and]
  congr 1
  · by_cases h : x = a
    · simp_rw [if_pos h]; simp
    · simp_rw [if_neg h]; simp
  · by_cases h : x = c
    · simp_rw [if_pos h]; simp
    · simp_rw [if_neg h]; simp

-- The mod-two boundary of v–a–m–c–v. The loop a–a contributes zero when m = a.
def boundary (v a c m x y : V) : ZMod 2 :=
  bit v a x y + bit a m x y + bit m c x y + bit c v x y

lemma boundary_even (v a c m x : V) : ∑ y : V, boundary v a c m x y = 0 := by
  simp only [boundary, Finset.sum_add_distrib, bit_row]
  abel_nf
  have h : (2 : ZMod 2) = 0 := by decide
  simp [h]

omit [Fintype V] in
lemma boundary_v {v a c m : V} (ha : a ≠ v) (hc : c ≠ v) (hm : m ≠ v)
    (y : V) : boundary v a c m v y =
    (if y = a then 1 else 0) + (if y = c then 1 else 0) := by
  simp [boundary, bit, Ne.symm ha, Ne.symm hc, Ne.symm hm]

def Outside (v a c m x : V) : Prop := x ≠ v ∧ x ≠ a ∧ x ≠ c ∧ x ≠ m

omit [Fintype V] in
lemma boundary_out {v a c m x : V} (hx : Outside v a c m x) (y : V) :
    boundary v a c m x y = 0 := by
  rcases hx with ⟨hv, ha, hc, hm⟩
  simp [boundary, bit, hv, ha, hc, hm]

abbrev Inside (r : V → V → ℕ) (v a c p : V) : Prop :=
  r v a < r v p ∧ r v p < r v c

def FaceColors (G : SimpleGraph V) (r : V → V → ℕ) : Prop :=
  ∀ B : V → V → ZMod 2, (∀ x y, B x y = B y x) →
    (∀ x y, ¬ G.Adj x y → B x y = 0) → (∀ x, ∑ y, B x y = 0) →
    ∃ s : V → ZMod 2, ∀ x y, G.Adj x y →
      corner r B s x y + corner r B s y x = B x y

def DistinctRanks (G : SimpleGraph V) (v : V) (ρ : V → ℕ) : Prop :=
  ∀ x y, G.Adj v x → G.Adj v y → ρ x = ρ y → x = y

-- The boundary gives opposite colors on the two arcs of spokes at v.
-- Colors are constant on edges away from the boundary vertices.
lemma crossing {r : V → V → ℕ} {v a c m p q k : V}
    (sphere : FaceColors G r) (hne : DistinctRanks G v (r v))
    (ha : G.Adj v a) (hc : G.Adj v c) (hp : G.Adj v p) (hq : G.Adj v q)
    (hpath : Short G v a c m) (hother : Short G v p q k)
    (hopp : Inside r v a c p ↔ ¬ Inside r v a c q)
    (horder : r v a < r v c)
    (hop : Outside v a c m p) (hoq : Outside v a c m q)
    (hok : Outside v a c m k) : False := by
  have hsupp (x y : V) (h : ¬ G.Adj x y) :
      boundary v a c m x y = 0 := by
    have off (u w : V) (he : u = w ∨ G.Adj u w) : bit u w x y = 0 := by
      refine bit_zero (he.imp_right ?_)
      intro h'
      constructor
      · rintro ⟨rfl, rfl⟩
        exact h h'
      · rintro ⟨rfl, rfl⟩
        exact h h'.symm
    simp only [boundary, off v a (Or.inr ha), off a m (hpath.2.1.imp_left Eq.symm),
      off m c (Or.inr hpath.2.2), off c v (Or.inr hc.symm), add_zero]
  obtain ⟨s, hs⟩ := sphere (boundary v a c m)
    (fun x y => by simp only [boundary]; rw [bit_symm v a x y, bit_symm a m x y,
       bit_symm m c x y, bit_symm c v x y])
    hsupp (boundary_even v a c m)
  have hcorner {x : V} (hx : Outside v a c m x) (y : V) :
      corner r (boundary v a c m) s x y = s x := by
    simp [corner, boundary_out hx]
  have hequal {x y : V} (hx : Outside v a c m x) (hy : Outside v a c m y)
      (hxy : G.Adj x y) : s x = s y := by
    have e := hs x y hxy
    rw [hcorner hx, hcorner hy, boundary_out hx] at e
    calc
      s x = (s x + s y) + s y := by rw [add_assoc, add2, add_zero]
      _ = s y := by rw [e, zero_add]
  have hspoke {x : V} (hx : Outside v a c m x) (hvx : G.Adj v x) :
      s v + (if Inside r v a c x then 1 else 0) + s x = 0 := by
    have e := hs x v hvx.symm
    rw [boundary_out hx, hcorner hx] at e
    rw [add_comm] at e
    simp only [corner, boundary_v ha.ne.symm hc.ne.symm hpath.1] at e
    have hsum : (∑ w : V, if r v w ≤ r v x then
        (if w = a then (1 : ZMod 2) else 0) + (if w = c then 1 else 0) else 0) =
        (if r v a ≤ r v x then 1 else 0) + (if r v c ≤ r v x then 1 else 0) := by
      have split (w : V) :
          (if r v w ≤ r v x then (if w = a then (1 : ZMod 2) else 0) +
            (if w = c then 1 else 0) else 0) =
          (if w = a ∧ r v w ≤ r v x then 1 else 0) +
            (if w = c ∧ r v w ≤ r v x then 1 else 0) := by
        by_cases h : r v w ≤ r v x <;> simp [h]
      simp_rw [split, Finset.sum_add_distrib, ite_and]
      simp
    rw [hsum] at e
    have hax : r v a ≠ r v x := fun h => hx.2.1 (hne a x ha hvx h).symm
    have hcx : r v c ≠ r v x := fun h => hx.2.2.1 (hne c x hc hvx h).symm
    unfold Inside
    by_cases h₁ : r v a ≤ r v x
    · by_cases h₂ : r v c ≤ r v x
      · rw [if_neg (by omega : ¬ (r v a < r v x ∧ r v x < r v c))]
        simpa [h₁, h₂, add2] using e
      · rw [if_pos (by omega : r v a < r v x ∧ r v x < r v c)]
        simpa [h₁, h₂] using e
    · rw [if_neg (by omega : ¬ (r v a < r v x ∧ r v x < r v c))]
      simpa [h₁, show ¬ r v c ≤ r v x by omega] using e
  have hpq : s p = s q := by
    rcases hother.2.1 with e | h
    · exact hequal hop hoq (e ▸ hother.2.2)
    · exact (hequal hop hok h).trans (hequal hok hoq hother.2.2)
  have ep := hspoke hop hp
  have eq := hspoke hoq hq
  have e01 {x : ZMod 2} (h₀ : s v + 0 + x = 0) (h₁ : s v + 1 + x = 0) : False := by
    have h : (0 : ZMod 2) = 1 := add_left_cancel (add_right_cancel (h₀.trans h₁.symm))
    exact zero_ne_one h
  rw [hpq] at ep
  by_cases hi : Inside r v a c p
  · rw [if_neg (hopp.mp hi)] at eq
    rw [if_pos hi] at ep
    exact e01 eq ep
  · have hj : Inside r v a c q := by by_contra h; exact hi (hopp.mpr h)
    rw [if_neg hi] at ep
    rw [if_pos hj] at eq
    exact e01 ep eq


def Near (G : SimpleGraph V) (a m : V) : Prop := m = a ∨ G.Adj a m

omit [Fintype V] [DecidableEq V] in
lemma short_near_left {v a c m : V} (h : Short G v a c m) : Near G a m := h.2.1

omit [Fintype V] [DecidableEq V] in
lemma short_near_right {v a c m : V} (h : Short G v a c m) : Near G c m :=
  Or.inr h.2.2.symm

omit [Fintype V] [DecidableEq V] in
lemma pre_no_near {a v b m : V} (h : PreGeodesic G a v b) (hm : m ≠ v)
    (ha : Near G a m) (hb : Near G b m) : False := by
  rcases ha with e | ha
  · subst m
    rcases hb with e | hb
    · exact h.1 e
    · exact h.2.2.2.1 hb.symm
  · rcases hb with e | hb
    · subst m
      exact h.2.2.2.1 ha
    · exact hm (h.2.2.2.2 m ha hb.symm)

omit [Fintype V] [DecidableEq V] in
lemma pre_symm {a v b : V} (h : PreGeodesic G a v b) : PreGeodesic G b v a :=
  ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, fun e => h.2.2.2.1 e.symm,
    fun w hw hw' => h.2.2.2.2 w hw'.symm hw.symm⟩

omit [Fintype V] [DecidableEq V] in
lemma geo_symm {a v b : V} (h : Geodesic G a v b) : Geodesic G b v a := by
  refine ⟨pre_symm h.1, fun w hw hwb hwa => ?_⟩
  exact ⟨fun e => (h.2 w hw hwa hwb).2 (pre_symm e),
    fun e => (h.2 w hw hwa hwb).1 (pre_symm e)⟩

lemma geo_short {a v b p : V} (h : Geodesic G a v b) (hp : G.Adj v p)
    (hpa : p ≠ a) (hpb : p ≠ b) : ∃ m, Short G v a p m := by
  classical
  by_cases e : G.Adj a p
  · exact ⟨a, h.1.2.1.ne, Or.inl rfl, e⟩
  by_contra hn
  apply (h.2 p hp hpa hpb).1
  refine ⟨hpa.symm, h.1.2.1, hp, e, fun w haw hwp => ?_⟩
  by_contra hw
  exact hn ⟨w, hw, Or.inr haw, hwp⟩

lemma incompatible {r : V → V → ℕ} {v a c p q : V}
    (sphere : FaceColors G r) (hne : DistinctRanks G v (r v))
    (h₁ : Geodesic G a v p) (h₂ : Geodesic G c v q)
    (hac : a ≠ c) (haq : a ≠ q) (hpc : p ≠ c) (hpq : p ≠ q)
    (horder : r v a < r v c) (hopp : Inside r v a c p ↔ ¬ Inside r v a c q) :
    False := by
  obtain ⟨m, hm⟩ := geo_short h₁ h₂.1.2.1.symm hac.symm hpc.symm
  obtain ⟨k, hk⟩ := geo_short (geo_symm h₁) h₂.1.2.2.1 hpq.symm haq.symm
  apply crossing sphere hne h₁.1.2.1.symm h₂.1.2.1.symm h₁.1.2.2.1
    h₂.1.2.2.1 hm hk hopp horder
  · refine ⟨h₁.1.2.2.1.ne.symm, h₁.1.1.symm, hpc, ?_⟩
    intro e
    exact pre_no_near h₁.1 hm.1 (short_near_left hm) (Or.inl e.symm)
  · refine ⟨h₂.1.2.2.1.ne.symm, haq.symm, h₂.1.1.symm, ?_⟩
    intro e
    exact pre_no_near h₂.1 hm.1 (short_near_right hm) (Or.inl e.symm)
  · refine ⟨hk.1, ?_, ?_, ?_⟩
    · intro e
      exact pre_no_near h₁.1 hk.1 (Or.inl e) (short_near_left hk)
    · intro e
      exact pre_no_near h₂.1 hk.1 (Or.inl e) (short_near_right hk)
    · intro e
      exact pre_no_near h₁.1 hk.1
        (show Near G a k from e.symm ▸ short_near_left hm) (short_near_left hk)

-- Either nonalternating pairing would force disjoint short paths to meet.
lemma pair_alternates {r : V → V → ℕ} {v a b p q : V}
    (sphere : FaceColors G r) (hne : DistinctRanks G v (r v))
    (h₁ : Geodesic G a v p) (h₂ : Geodesic G b v q)
    (hab : a ≠ b) (haq : a ≠ q) (hpb : p ≠ b) (hpq : p ≠ q)
    (hap : r v a < r v p) (hbq : r v b < r v q) (hlt : r v a < r v b) :
    r v b < r v p ∧ r v p < r v q := by
  have ne₁ : r v p ≠ r v b := fun h => hpb (hne p b h₁.1.2.2.1 h₂.1.2.1.symm h)
  have ne₂ : r v p ≠ r v q := fun h => hpq (hne p q h₁.1.2.2.1 h₂.1.2.2.1 h)
  constructor
  · by_contra h
    exact incompatible sphere hne h₁ h₂ hab haq hpb hpq hlt (by unfold Inside; omega)
  · by_contra h
    exact incompatible sphere hne h₁ (geo_symm h₂) haq hab hpq hpb
      (by omega) (by unfold Inside; omega)

-- The mates of a and c lie in the inner arc. To reach t, their short paths
-- must meet the boundary through the other endpoint, unless t = m.
lemma outside_adj {r : V → V → ℕ} {v a c m p q t : V}
    (sphere : FaceColors G r) (hne : DistinctRanks G v (r v))
    (ha : Geodesic G a v q) (hc : Geodesic G c v p)
    (hm : Short G v a c m) (ht : G.Adj v t)
    (hl : r v a < r v p) (hr : r v p < r v c)
    (hl' : r v a < r v q) (hr' : r v q < r v c)
    (hout : r v c < r v t) : G.Adj a t ∧ G.Adj c t := by
  have htne (x : V) (h : r v x < r v t) : t ≠ x := by
    intro e
    subst t
    exact (lt_irrefl _ h)
  have hpne (x : V) (h : r v x ≠ r v p) : p ≠ x := fun e => h (congrArg (r v) e.symm)
  have hqne (x : V) (h : r v x ≠ r v q) : q ≠ x := fun e => h (congrArg (r v) e.symm)
  have hp : Outside v a c m p := by
    refine ⟨hc.1.2.2.1.ne.symm, hpne a hl.ne, hc.1.1.symm, ?_⟩
    intro e
    exact pre_no_near hc.1 hm.1 (short_near_right hm) (Or.inl e.symm)
  have hq : Outside v a c m q := by
    refine ⟨ha.1.2.2.1.ne.symm, ha.1.1.symm, hqne c hr'.ne.symm, ?_⟩
    intro e
    exact pre_no_near ha.1 hm.1 (short_near_left hm) (Or.inl e.symm)
  by_cases e : t = m
  · subst m
    exact ⟨hm.2.1.resolve_left (htne a (hl.trans (hr.trans hout))), hm.2.2.symm⟩
  have hto : Outside v a c m t :=
    ⟨ht.ne.symm, htne a (hl.trans (hr.trans hout)), htne c hout, e⟩
  have hac : r v a < r v c := hl.trans hr
  have hcross {x k : V} (hx : G.Adj v x) (hxo : Outside v a c m x)
      (hi : Inside r v a c x) (hk : Short G v x t k)
      (hko : Outside v a c m k) : False :=
    crossing sphere hne ha.1.2.1.symm hc.1.2.1.symm hx ht hm hk
      (by unfold Inside at *; omega) hac hxo hto hko
  constructor
  · by_contra! h
    obtain ⟨k, hk⟩ := geo_short (geo_symm hc) ht (htne p (hr.trans hout)) hto.2.2.1
    refine hcross hc.1.2.2.1 hp ⟨hl, hr⟩ hk ⟨hk.1, ?_, ?_, ?_⟩
    · exact fun eq => h (eq ▸ hk.2.2)
    · exact fun eq => pre_no_near hc.1 hk.1 (Or.inl eq) (short_near_left hk)
    · intro eq
      exact pre_no_near hc.1 hk.1 (eq.symm ▸ short_near_right hm) (short_near_left hk)
  · by_contra! h
    obtain ⟨k, hk⟩ := geo_short (geo_symm ha) ht (htne q (hr'.trans hout)) hto.2.1
    refine hcross ha.1.2.2.1 hq ⟨hl', hr'⟩ hk ⟨hk.1, ?_, ?_, ?_⟩
    · exact fun eq => pre_no_near ha.1 hk.1 (Or.inl eq) (short_near_left hk)
    · exact fun eq => h (eq ▸ hk.2.2)
    · intro eq
      exact pre_no_near ha.1 hk.1 (eq.symm ▸ short_near_left hm) (short_near_left hk)

lemma no_four {v : V} (hs : Spherical G) : ¬ FourThrough G v := by
  classical
  obtain ⟨r, hne, sphere⟩ := hs
  intro hfour
  obtain ⟨f, hf, hg⟩ := hfour
  let left (i : Fin 4) := f (Fin.castAdd 4 i)
  let right (i : Fin 4) := f (Fin.natAdd 4 i)
  have apart {i j : Fin 4} (hij : i ≠ j) {x y : V}
      (hx : x = left i ∨ x = right i) (hy : y = left j ∨ y = right j) : x ≠ y := by
    rintro rfl
    rcases hx with h | h <;> rcases hy with h' | h' <;>
      have he := Fin.val_eq_of_eq (hf (h.symm.trans h')) <;>
      simp only [Fin.val_castAdd, Fin.val_natAdd] at he <;>
      first | exact hij (Fin.ext he) | exact hij (Fin.ext (by omega))
  let lo (i : Fin 4) := if r v (left i) < r v (right i) then left i else right i
  let hi (i : Fin 4) := if r v (left i) < r v (right i) then right i else left i
  have lo_mem (i : Fin 4) : lo i = left i ∨ lo i = right i := by
    dsimp [lo]; split <;> simp
  have hi_mem (i : Fin 4) : hi i = left i ∨ hi i = right i := by
    dsimp [hi]; split <;> simp
  have ge (i : Fin 4) : Geodesic G (lo i) v (hi i) := by
    have hgi : Geodesic G (left i) v (right i) := hg i
    by_cases h : r v (left i) < r v (right i)
    · simpa only [lo, hi, if_pos h] using hgi
    · simpa only [lo, hi, if_neg h] using geo_symm hgi
  have ascending (i : Fin 4) : r v (lo i) < r v (hi i) := by
    have hgi := hg i
    have ne : r v (left i) ≠ r v (right i) :=
      fun e => hgi.1.1 (hne v _ _ hgi.1.2.1.symm hgi.1.2.2.1 e)
    by_cases h : r v (left i) < r v (right i)
    · simp [lo, hi, h]
    · simpa [lo, hi, h] using (show r v (right i) < r v (left i) by omega)
  have inj : Function.Injective (fun i => r v (lo i)) := by
    intro i j e
    by_contra h
    exact apart h (lo_mem i) (lo_mem j)
      (hne v _ _ (ge i).1.2.1.symm (ge j).1.2.1.symm e)
  let s := Finset.univ.image (fun i => r v (lo i))
  have hcard : s.card = 4 := by simp [s, Finset.card_image_of_injective _ inj]
  let order := s.orderEmbOfFin hcard
  have hm (i : Fin 4) : ∃ j, r v (lo j) = order i := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.1 (s.orderEmbOfFin_mem hcard i)
    exact ⟨j, hj⟩
  choose idx hidx using hm
  let a (i : Fin 4) := lo (idx i)
  let b (i : Fin 4) := hi (idx i)
  have ordered : StrictMono (fun i => r v (a i)) := by
    intro i j h
    change r v (lo (idx i)) < r v (lo (idx j))
    rw [hidx, hidx]
    exact order.strictMono h
  have hgeo (i : Fin 4) : Geodesic G (a i) v (b i) := ge (idx i)
  have alt {i j : Fin 4} (hij : i < j) :
      r v (a j) < r v (b i) ∧ r v (b i) < r v (b j) := by
    have h : idx i ≠ idx j := by
      intro e
      exact (ordered hij).ne (congrArg (fun k => r v (lo k)) e)
    exact pair_alternates sphere (hne v) (hgeo i) (hgeo j)
      (apart h (lo_mem _) (lo_mem _)) (apart h (lo_mem _) (hi_mem _))
      (apart h (hi_mem _) (lo_mem _)) (apart h (hi_mem _) (hi_mem _))
      (ascending _) (ascending _) (ordered hij)
  have h01 : r v (a 0) < r v (a 1) := ordered (show (0 : Fin 4) < 1 by decide)
  have ha03 := (alt (show (0 : Fin 4) < 3 by decide)).1
  have ha10 : r v (a 1) < r v (b 0) :=
    (ordered (show (1 : Fin 4) < 3 by decide)).trans ha03
  have hb01 := (alt (show (0 : Fin 4) < 1 by decide)).2
  have hb12 := (alt (show (1 : Fin 4) < 2 by decide)).2
  have hb23 := (alt (show (2 : Fin 4) < 3 by decide)).2
  have hd {x y : V} (h : r v x < r v y) : x ≠ y := fun e => h.ne (congrArg (r v) e)
  obtain ⟨m, hm⟩ := geo_short (hgeo 0) (hgeo 1).1.2.2.1
    (hd (h01.trans (ha10.trans hb01))).symm (hd hb01).symm
  have edge₂ := outside_adj sphere (hne v) (hgeo 0) (geo_symm (hgeo 1)) hm
    (hgeo 2).1.2.2.1 h01 (ha10.trans hb01) (h01.trans ha10) hb01 hb12
  have edge₃ := outside_adj sphere (hne v) (hgeo 0) (geo_symm (hgeo 1)) hm
    (hgeo 3).1.2.2.1 h01 (ha10.trans hb01) (h01.trans ha10) hb01 (hb12.trans hb23)
  have h₀₂ := h01.trans (ha10.trans (hb01.trans hb12))
  have h₀₁ := h01.trans (ha10.trans hb01)
  exact crossing sphere (hne v) (hgeo 0).1.2.1.symm (hgeo 2).1.2.2.1
    (hgeo 1).1.2.2.1 (hgeo 3).1.2.2.1
    (show Short G v (a 0) (b 2) (a 0) from ⟨(hgeo 0).1.2.1.ne, Or.inl rfl, edge₂.1⟩)
    (show Short G v (b 1) (b 3) (b 1) from ⟨(hgeo 1).1.2.2.1.ne.symm, Or.inl rfl, edge₃.2⟩)
    (by unfold Inside; omega) h₀₂
    ⟨(hgeo 1).1.2.2.1.ne.symm, (hd h₀₁).symm, hd hb12, (hd h₀₁).symm⟩
    ⟨(hgeo 3).1.2.2.1.ne.symm, (hd (h₀₂.trans hb23)).symm, (hd hb23).symm,
      (hd (h₀₂.trans hb23)).symm⟩
    ⟨(hgeo 1).1.2.2.1.ne.symm, (hd h₀₁).symm, hd hb12, (hd h₀₁).symm⟩

-- The rim is 0 through 6 in cyclic order, with hub 7 and extra chord 4–6.
def wheelAdj (x y : Fin 8) : Prop :=
  x ≠ y ∧ (x = 7 ∨ y = 7 ∨ (x.val + 1) % 7 = y.val ∨
    (y.val + 1) % 7 = x.val ∨ (x = 4 ∧ y = 6) ∨ (x = 6 ∧ y = 4))

instance (x y : Fin 8) : Decidable (wheelAdj x y) := inferInstanceAs
  (Decidable (_ ∧ (_ ∨ _ ∨ _ ∨ _ ∨ (_ ∧ _) ∨ (_ ∧ _))))

def wheel : SimpleGraph (Fin 8) where
  Adj := wheelAdj
  symm := ⟨fun x y h => by unfold wheelAdj at *; tauto⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel wheel.Adj := fun x y => inferInstanceAs (Decidable (wheelAdj x y))

def wheelRank (x y : Fin 8) : ℕ :=
  if x = 7 then y.val else if y = 7 then 0 else
    if (y.val + 1) % 7 = x.val then 1 else if (x.val + 1) % 7 = y.val then 3 else 2

lemma wheel_rank_inj : ∀ x a b, wheelAdj x a → wheelAdj x b →
    wheelRank x a = wheelRank x b → a = b := by decide

lemma wheel_degree : (wheel.neighborSet 7).ncard = 7 := by
  have h : wheel.neighborSet 7 = ({7} : Set (Fin 8))ᶜ := by
    ext x
    change wheelAdj 7 x ↔ x ≠ 7
    simp [wheelAdj, ne_comm]
  rw [h, Set.ncard_compl]
  simp

lemma wheel_geo : Geodesic wheel 0 7 3 := by
  unfold Geodesic PreGeodesic
  decide

def route (p : Fin 8) (i : Fin 7) : Fin 8 :=
  if p = 7 then ⟨i.val, by omega⟩ else ⟨(p.val + 1 + min i.val 5) % 7, by omega⟩

lemma route_avoid : ∀ (p : Fin 8) (i : Fin 7), route p i ≠ 7 ∧ route p i ≠ p := by
  decide

lemma route_covers : ∀ (p x : Fin 8), x ≠ 7 → x ≠ p → ∃ i : Fin 7, route p i = x := by
  decide

lemma route_step : ∀ (p : Fin 8) (i : Fin 6),
    route p i.castSucc = route p i.succ ∨ wheelAdj (route p i.castSucc) (route p i.succ) := by
  decide

lemma wheel_delete (S : Finset (Fin 8)) (hs : S.card ≤ 2) :
    (wheel.induce (S : Set (Fin 8))ᶜ).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  by_cases h : (7 : Fin 8) ∈ S
  · have hcard : (S.erase 7).card ≤ 1 := by
      rw [Finset.card_erase_of_mem h]
      omega
    have hpick : ∃ p : Fin 8, (p = 7 ∨ p ∈ S) ∧ ∀ z ∈ S, z = 7 ∨ z = p := by
      by_cases e : (S.erase 7).Nonempty
      · obtain ⟨p, hp⟩ := e
        refine ⟨p, Or.inr (Finset.mem_erase.1 hp).2, fun z hz => ?_⟩
        by_cases hz₇ : z = 7
        · exact Or.inl hz₇
        · exact Or.inr (Finset.card_le_one_iff.mp hcard (Finset.mem_erase.mpr ⟨hz₇, hz⟩) hp)
      · refine ⟨7, Or.inl rfl, fun z hz => Or.inl ?_⟩
        by_contra hn
        exact e ⟨z, Finset.mem_erase.mpr ⟨hn, hz⟩⟩
    obtain ⟨p, hp, hbound⟩ := hpick
    have avoids (i : Fin 7) : route p i ∉ S := by
      intro hi
      exact (hbound _ hi).elim (route_avoid p i).1 (route_avoid p i).2
    let u (i : Fin 7) : ↥((S : Set (Fin 8))ᶜ) := ⟨route p i, avoids i⟩
    have step (i : Fin 6) : (wheel.induce (S : Set (Fin 8))ᶜ).Reachable
        (u i.castSucc) (u i.succ) := by
      rcases route_step p i with he | he
      · rw [show u i.castSucc = u i.succ from Subtype.ext he]
      · exact SimpleGraph.Adj.reachable (show (wheel.induce _).Adj (u i.castSucc) (u i.succ) from he)
    have reach (i : Fin 7) : (wheel.induce (S : Set (Fin 8))ᶜ).Reachable (u 0) (u i) := by
      induction i using Fin.induction with
      | zero => exact SimpleGraph.Reachable.refl _
      | succ i ih => exact ih.trans (step i)
    refine ⟨u 0, fun x => ?_⟩
    have hx₀ : x.val ≠ 7 := fun he => x.property (he.symm ▸ h)
    have hx₁ : x.val ≠ p := by
      intro he
      exact hp.elim (fun e => hx₀ (he.trans e)) (fun hm => x.property (he.symm ▸ hm))
    obtain ⟨i, hi⟩ := route_covers p x.val hx₀ hx₁
    exact (Subtype.ext hi : u i = x) ▸ reach i
  · refine ⟨⟨7, h⟩, fun x => ?_⟩
    by_cases hx : x.val = 7
    · exact (Subtype.ext hx.symm : (⟨7, h⟩ : ↥((S : Set (Fin 8))ᶜ)) = x) ▸
        SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable
        (show wheelAdj 7 x.val from ⟨fun e => hx e.symm, Or.inl rfl⟩)

lemma wheel_edges : ∀ x y : Fin 8, x < y → wheelAdj x y →
    (x = 0 ∧ y = 1) ∨
    (x = 0 ∧ y = 6) ∨
    (x = 0 ∧ y = 7) ∨
    (x = 1 ∧ y = 2) ∨
    (x = 1 ∧ y = 7) ∨
    (x = 2 ∧ y = 3) ∨
    (x = 2 ∧ y = 7) ∨
    (x = 3 ∧ y = 4) ∨
    (x = 3 ∧ y = 7) ∨
    (x = 4 ∧ y = 5) ∨
    (x = 4 ∧ y = 6) ∨
    (x = 4 ∧ y = 7) ∨
    (x = 5 ∧ y = 6) ∨
    (x = 5 ∧ y = 7) ∨
    (x = 6 ∧ y = 7) := by decide

-- The rim base colors are prefix sums of spoke coefficients.
def wheelColor (B : Fin 8 → Fin 8 → ZMod 2) (x : Fin 8) : ZMod 2 :=
  if x = 7 then 0 else ∑ w : Fin 8, if w.val ≤ x.val then B 7 w else 0

def wheelEquation (B : Fin 8 → Fin 8 → ZMod 2) (x y : Fin 8) : Prop :=
  corner wheelRank B (wheelColor B) x y + corner wheelRank B (wheelColor B) y x = B x y

lemma wheel_rim_equations (B : Fin 8 → Fin 8 → ZMod 2)
    (bsym : ∀ x y, B x y = B y x)
    (bzero : ∀ x y, ¬ wheel.Adj x y → B x y = 0)
    (beven : ∀ x, ∑ y, B x y = 0) :
    wheelEquation B 0 1 ∧
    wheelEquation B 0 6 ∧
    wheelEquation B 1 2 ∧
    wheelEquation B 2 3 ∧
    wheelEquation B 3 4 ∧
    wheelEquation B 4 5 ∧
    wheelEquation B 4 6 ∧
    wheelEquation B 5 6 := by
  have off (i j : Fin 8) (h : ¬ wheelAdj i j) : B i j = 0 := bzero i j h
  have back (i j : Fin 8) (h : j < i) : B i j = B j i := bsym i j
  have sum8 (f : Fin 8 → ZMod 2) :
      (∑ i : Fin 8, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
    simp [Fin.sum_univ_succ, add_assoc]
  have two_zero : (2 : ZMod 2) = 0 := by decide
  have row0 := beven (0 : Fin 8)
  have row1 := beven (1 : Fin 8)
  have row2 := beven (2 : Fin 8)
  have row3 := beven (3 : Fin 8)
  have row4 := beven (4 : Fin 8)
  have row5 := beven (5 : Fin 8)
  simp (disch := decide) [sum8, off, back] at row0 row1 row2 row3 row4 row5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp (disch := decide) [wheelEquation, wheelColor, corner, wheelRank, sum8, off, back]
  · linear_combination (norm := (ring_nf; simp [two_zero])) row0
  · linear_combination (norm := (ring_nf; simp [two_zero])) row0 + row1 + row2 + row3 + row4 + row5
  · linear_combination (norm := (ring_nf; simp [two_zero])) row1
  · linear_combination (norm := (ring_nf; simp [two_zero])) row2
  · linear_combination (norm := (ring_nf; simp [two_zero])) row3
  · linear_combination (norm := (ring_nf; simp [two_zero])) row4
  · linear_combination (norm := (ring_nf; simp [two_zero])) row4 + row5
  · linear_combination (norm := (ring_nf; simp [two_zero])) row5

lemma wheel_spoke_equations (B : Fin 8 → Fin 8 → ZMod 2)
    (bsym : ∀ x y, B x y = B y x)
    (bzero : ∀ x y, ¬ wheel.Adj x y → B x y = 0) :
    wheelEquation B 0 7 ∧
    wheelEquation B 1 7 ∧
    wheelEquation B 2 7 ∧
    wheelEquation B 3 7 ∧
    wheelEquation B 4 7 ∧
    wheelEquation B 5 7 ∧
    wheelEquation B 6 7 := by
  have off (i j : Fin 8) (h : ¬ wheelAdj i j) : B i j = 0 := bzero i j h
  have back (i j : Fin 8) (h : j < i) : B i j = B j i := bsym i j
  have sum8 (f : Fin 8 → ZMod 2) :
      (∑ i : Fin 8, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
    simp [Fin.sum_univ_succ, add_assoc]
  have two_zero : (2 : ZMod 2) = 0 := by decide
  have three_one : (3 : ZMod 2) = 1 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp (disch := decide) [wheelEquation, wheelColor, corner, wheelRank, sum8, back]
  all_goals ring_nf; simp [two_zero, three_one]

lemma wheel_colors (B : Fin 8 → Fin 8 → ZMod 2)
    (bsym : ∀ x y, B x y = B y x)
    (bzero : ∀ x y, ¬ wheel.Adj x y → B x y = 0)
    (beven : ∀ x, ∑ y, B x y = 0) :
    ∀ x y, wheel.Adj x y → wheelEquation B x y := by
  have sorted : ∀ a b, a < b → wheel.Adj a b → wheelEquation B a b := by
    obtain ⟨edge01, edge06, edge12, edge23, edge34, edge45, edge46, edge56⟩ := wheel_rim_equations B bsym bzero beven
    obtain ⟨edge07, edge17, edge27, edge37, edge47, edge57, edge67⟩ := wheel_spoke_equations B bsym bzero
    intro a b hab hadj
    rcases wheel_edges a b hab hadj with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact edge01
    · exact edge06
    · exact edge07
    · exact edge12
    · exact edge17
    · exact edge23
    · exact edge27
    · exact edge34
    · exact edge37
    · exact edge45
    · exact edge46
    · exact edge47
    · exact edge56
    · exact edge57
    · exact edge67
  intro x y h
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact sorted x y hxy h
  · exact (wheel.irrefl h).elim
  · unfold wheelEquation
    rw [add_comm, bsym x y]
    exact sorted y x hyx h.symm

lemma wheel_spherical : Spherical wheel := by
  refine ⟨wheelRank, wheel_rank_inj, fun B hs hz he => ⟨wheelColor B, ?_⟩⟩
  exact wheel_colors B hs hz he

end OMA.Geodesics120814

theorem OMA.solution : type_of% @OMA.S_mo_120814.main := by
  constructor
  · exact ⟨8, Geodesics120814.wheel, 7, 0, 3,
      ⟨by decide, Geodesics120814.wheel_spherical, Geodesics120814.wheel_delete⟩,
      Geodesics120814.wheel_degree, Geodesics120814.wheel_geo⟩
  · intro n G v h
    exact Geodesics120814.no_four h.2.1
