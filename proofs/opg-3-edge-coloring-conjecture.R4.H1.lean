import OMAReductions.R_opg_3_edge_coloring_conjecture_R4

-- Step opg-3-edge-coloring-conjecture.R4.H1: hypothesis H1 of reduction opg-3-edge-coloring-conjecture.R4
-- Credit: @drdedge

-- The square argument below adapts the accepted proof of R1.H2.R1.H1.
-- Original square proof in PR #207670, revised in PR #223572.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6542ddc8d1c44a9bcea36ae8ae2258db60517103/proofs/opg-3-edge-coloring-conjecture.R1.H2.R1.H1.lean (via LTS Wiki)
-- R4.H1 assumes looplessness directly. The argument works independently of
-- the Kempe-chain hypotheses. We derive the incidence identity locally.


/-!
A cubic graph with a nowhere-zero integer four-flow and a square admits a
four-flow with exactly one zero. The two coordinates of a binary color are
even edge sets. Orienting each such set realizes it as an integer circulation
with values in {-1, 0, 1}.

A color occurring once on the square can be removed by adding it around the
square. If the colors alternate, deleting the square from the union of the
first and third color leaves four odd vertices. Join two of them inside that
union and close the path with square edges. The resulting color change either
removes a single edge immediately or creates a uniquely colored square edge.
-/

open OMA.S_opg_3_edge_coloring_conjecture

private lemma isConservative_iff (V E : Type) [Fintype E] [DecidableEq V]
    (src tgt : E → V) (f : E → ℤ) :
    IsConservative src tgt f ↔
      ∀ v : V, (∑ e : E, ((if tgt e = v then (1 : ℤ) else 0) -
        (if src e = v then (1 : ℤ) else 0)) * f e) = 0 := by
  unfold IsConservative
  apply forall_congr'
  intro v
  simp only [Finset.sum_filter, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, sub_eq_zero]

namespace SqEven

open OMA.S_opg_3_edge_coloring_conjecture

variable {V E : Type} [DecidableEq V] [DecidableEq E]

def pt (w v : V) : ℤ := if w = v then 1 else 0

def inc (src tgt : E → V) (e : E) (v : V) : ℤ := pt (tgt e) v - pt (src e) v

private lemma trail (src tgt : E → V) (S : Finset E) (a b : V)
    (par : ∀ v, (∑ e ∈ S, inc src tgt e v) % 2 = (pt b v - pt a v) % 2) :
    ∃ g : E → ℤ, (∀ e, if e ∈ S then |g e| = 1 else g e = 0) ∧
      ∀ v, (∑ e ∈ S, inc src tgt e v * g e) = pt b v - pt a v := by
  classical
  induction S using Finset.strongInductionOn generalizing a b with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · have pick : ∃ e ∈ S, ∃ k : ℤ, ∃ c d : V, (k = 1 ∨ k = -1) ∧
          ∀ v, pt b v - pt a v = inc src tgt e v * k + (pt d v - pt c v) := by
        by_cases hab : a = b
        · subst b
          obtain ⟨e, he⟩ := hs
          exact ⟨e, he, 1, tgt e, src e, Or.inl rfl, fun v => by unfold inc; ring⟩
        · have hin : ∃ e ∈ S, src e = a ∨ tgt e = a := by
            by_contra! h
            have hzero : (∑ e ∈ S, inc src tgt e a) = 0 := by
              apply Finset.sum_eq_zero
              intro e he
              simp [inc, pt, (h e he).1, (h e he).2]
            have ha := par a
            simp [hzero, pt, Ne.symm hab] at ha
          obtain ⟨e, he, heq | heq⟩ := hin
          · exact ⟨e, he, 1, tgt e, b, Or.inl rfl, fun v => by unfold inc; rw [heq]; ring⟩
          · exact ⟨e, he, -1, src e, b, Or.inr rfl, fun v => by unfold inc; rw [heq]; ring⟩
      obtain ⟨e, he, k, c, d, hk, step⟩ := pick
      have par' : ∀ v, (∑ x ∈ S.erase e, inc src tgt x v) % 2 = (pt d v - pt c v) % 2 := by
        intro v
        have h := par v
        rw [← Finset.sum_erase_add _ _ he, step v] at h
        rcases hk with rfl | rfl <;> simp at h <;> omega
      obtain ⟨g, hg, hnet⟩ := ih _ (Finset.erase_ssubset he) c d par'
      let h (x : E) : ℤ := if x = e then k else g x
      refine ⟨h, ?_, ?_⟩
      · intro x
        by_cases hx : x = e
        · subst x
          rcases hk with rfl | rfl <;> simp [h, he]
        · simpa [h, hx] using hg x
      · intro v
        rw [← Finset.sum_erase_add _ _ he]
        have heq : (∑ x ∈ S.erase e, inc src tgt x v * h x) =
            ∑ x ∈ S.erase e, inc src tgt x v * g x := by
          apply Finset.sum_congr rfl
          intro x hx
          simp [h, (Finset.mem_erase.mp hx).1]
        rw [heq, hnet, step v]
        simp [h, add_comm]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs] at par ⊢
      have hab : a = b := by
        by_contra h
        have h' := par a
        simp [pt, Ne.symm h] at h'
      subst b
      exact ⟨fun _ => 0, by simp, by simp⟩

theorem orient [Fintype E] (src tgt : E → V) (S : Finset E)
    (heven : ∀ v, (∑ e ∈ S, ((if tgt e = v then (1:ℤ) else 0) -
      (if src e = v then 1 else 0))) % 2 = 0) :
    ∃ g : E → ℤ, IsConservative src tgt g ∧
      ∀ e, if e ∈ S then |g e| = 1 else g e = 0 := by
  classical
  by_cases hs : S.Nonempty
  · obtain ⟨e, he⟩ := hs
    obtain ⟨g, hg, hb⟩ := trail src tgt S (src e) (src e) (by simpa [inc, pt] using heven)
    refine ⟨g, (isConservative_iff V E src tgt _).mpr ?_, hg⟩
    intro v
    change (∑ x : E, inc src tgt x v * g x) = 0
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun x _ hx => ?_)]
    · simpa using hb v
    · have h₀ := hg x
      simp [hx] at h₀
      simp [h₀]
  · refine ⟨fun _ => 0, fun _ => by simp, ?_⟩
    simp [Finset.not_nonempty_iff_eq_empty.mp hs]

end SqEven

namespace OPGSquare

variable {V E : Type} [DecidableEq V] [Fintype E]

def dot (z v : V) : ZMod 2 := if z = v then 1 else 0

def boundary (src tgt : E → V) (w : E → ZMod 2) (v : V) : ZMod 2 :=
  ∑ e, w e * (dot (src e) v + dot (tgt e) v)

theorem boundary_add (src tgt : E → V) (p q : E → ZMod 2) (v : V) :
    boundary src tgt (fun e => p e + q e) v = boundary src tgt p v + boundary src tgt q v := by
  simp [boundary, add_mul, Finset.sum_add_distrib]

theorem boundary_edge [DecidableEq E] (src tgt : E → V) (j : E) (v : V) :
    boundary src tgt (fun e => if e = j then 1 else 0) v = dot (src j) v + dot (tgt j) v := by
  simp [boundary, ite_mul]

private theorem sum_dot (s : Finset V) (z : V) :
    ∑ v ∈ s, dot z v = if z ∈ s then 1 else 0 := by
  classical
  simp [dot]

/-- Any binary edge set with four odd vertices contains a path from the first to another. -/
theorem pairPath [Fintype V] (src tgt : E → V) {a b c d : V} (w : E → ZMod 2)
    (hw : ∀ v, boundary src tgt w v = dot a v + dot b v + dot c v + dot d v)
    (_hab : a ≠ b) (_hac : a ≠ c) (_had : a ≠ d) :
    ∃ x, (x = b ∨ x = c ∨ x = d) ∧ ∃ p : E → ZMod 2,
      (∀ e, w e = 0 → p e = 0) ∧ ∀ v, boundary src tgt p v = dot a v + dot x v := by
  classical
  let Can (x : V) : Prop := ∃ p : E → ZMod 2,
    (∀ e, w e = 0 → p e = 0) ∧ ∀ v, boundary src tgt p v = dot a v + dot x v
  have ha : Can a := by
    refine ⟨fun _ => 0, fun _ _ => rfl, fun v => ?_⟩
    simp [boundary, CharTwo.add_self_eq_zero]
  have step (e : E) (he : w e ≠ 0) : Can (src e) ↔ Can (tgt e) := by
    constructor <;> rintro ⟨p, hp, hd⟩ <;>
      refine ⟨fun j => p j + (if j = e then 1 else 0), ?_, ?_⟩
    · intro j hj
      have hne : j ≠ e := by rintro rfl; exact he hj
      simp [hp j hj, hne]
    · intro v
      rw [boundary_add, hd, boundary_edge]
      calc
        _ = dot a v + (dot (src e) v + dot (src e) v) + dot (tgt e) v := by ring
        _ = _ := by simp [CharTwo.add_self_eq_zero]
    · intro j hj
      have hne : j ≠ e := by rintro rfl; exact he hj
      simp [hp j hj, hne]
    · intro v
      rw [boundary_add, hd, boundary_edge]
      calc
        _ = dot a v + (dot (tgt e) v + dot (tgt e) v) + dot (src e) v := by ring
        _ = _ := by simp [CharTwo.add_self_eq_zero]
  by_cases hb : Can b
  · exact ⟨b, Or.inl rfl, hb⟩
  by_cases hc : Can c
  · exact ⟨c, Or.inr (Or.inl rfl), hc⟩
  by_cases hd : Can d
  · exact ⟨d, Or.inr (Or.inr rfl), hd⟩
  let s := Finset.univ.filter Can
  have hs (v : V) : v ∈ s ↔ Can v := by simp [s]
  have zero_cut : ∑ v ∈ s, boundary src tgt w v = 0 := by
    simp only [boundary]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro e _
    rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_dot, sum_dot]
    by_cases he : w e = 0
    · simp [he]
    · simp only [hs, step e he, CharTwo.add_self_eq_zero, mul_zero]
  simp only [hw, Finset.sum_add_distrib, sum_dot, hs, if_pos ha, if_neg hb, if_neg hc, if_neg hd,
    add_zero] at zero_cut
  exact (one_ne_zero zero_cut).elim

end OPGSquare

namespace OPGLift

open OMA.S_opg_3_edge_coloring_conjecture
open OPGSquare

variable {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]

private def coeff (src tgt : E → V) (v : V) (e : E) : ℤ :=
  (if tgt e = v then 1 else 0) - (if src e = v then 1 else 0)

private theorem cast_coeff (src tgt : E → V) (v : V) (e : E) :
    (coeff src tgt v e : ZMod 2) = dot (src e) v + dot (tgt e) v := by
  by_cases hs : src e = v <;> by_cases ht : tgt e = v <;>
    simp [coeff, dot, hs, ht, ZMod.neg_eq_self_mod_two] <;> decide

private theorem conserve_binary (src tgt : E → V) (f : E → ℤ)
    (hf : IsConservative src tgt f) (v : V) :
    boundary src tgt (fun e => (f e : ZMod 2)) v = 0 := by
  have h : (∑ e, coeff src tgt v e * f e) = 0 :=
    (isConservative_iff V E src tgt f).mp hf v
  have hc := congrArg (fun z : ℤ => (z : ZMod 2)) h
  simpa [boundary, Int.cast_sum, cast_coeff, mul_comm] using hc

private theorem one_of_ne_zero (a : ZMod 2) (ha : a ≠ 0) : a = 1 := by
  exact (by decide : ∀ b : ZMod 2, b ≠ 0 → b = 1) a ha

private theorem realize (src tgt : E → V) (x : E → ZMod 2)
    (hx : ∀ v, boundary src tgt x v = 0) :
    ∃ g : E → ℤ, IsConservative src tgt g ∧
      ∀ e, (x e = 0 → g e = 0) ∧ (x e ≠ 0 → |g e| = 1) := by
  classical
  let S := Finset.univ.filter (fun e => x e ≠ 0)
  have hm (e : E) : e ∈ S ↔ x e ≠ 0 := by simp [S]
  have hp (v : V) : ((∑ e ∈ S, coeff src tgt v e : ℤ) : ZMod 2) = 0 := by
    rw [← hx v, Int.cast_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : x e = 0
    · simp [h]
    · simp [cast_coeff, one_of_ne_zero _ h]
  obtain ⟨g, hg, hsup⟩ := SqEven.orient src tgt S (fun v =>
    Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (hp v)))
  refine ⟨g, hg, fun e => ⟨fun he => ?_, fun he => ?_⟩⟩ <;> simpa [hm, he] using hsup e

theorem encode (src tgt : E → V) (f : E → ℤ)
    (hf : ∀ e, 0 < |f e| ∧ |f e| < 4) (hc : IsConservative src tgt f) :
    ∃ x y : E → ZMod 2, (∀ v, boundary src tgt x v = 0) ∧
      (∀ v, boundary src tgt y v = 0) ∧ ∀ e, x e ≠ 0 ∨ y e ≠ 0 := by
  let x (e : E) : ZMod 2 := f e
  have hx : ∀ v, boundary src tgt x v = 0 := conserve_binary _ _ _ hc
  obtain ⟨g, hg, hs⟩ := realize _ _ x hx
  let d (e : E) : ℤ := (f e - g e) / 2
  have hd (e : E) : 2 * d e = f e - g e := by
    have h0 : x e = 0 ↔ 2 ∣ f e := ZMod.intCast_zmod_eq_zero_iff_dvd _ 2
    by_cases h : x e = 0
    · have hg0 := (hs e).1 h
      have hdiv := h0.mp h
      dsimp [d]
      omega
    · have habs := (hs e).2 h
      have hdiv := mt h0.mpr h
      dsimp [d]
      rw [abs_eq (by decide : (0:ℤ) ≤ 1)] at habs
      rcases habs with h | h <;> omega
  have hdc : IsConservative src tgt d := by
    apply (isConservative_iff V E src tgt _).mpr
    intro v
    change (∑ e, coeff src tgt v e * d e) = 0
    have hf0 : ∑ e, coeff src tgt v e * f e = 0 := (isConservative_iff V E src tgt _).mp hc v
    have hg0 : ∑ e, coeff src tgt v e * g e = 0 := (isConservative_iff V E src tgt _).mp hg v
    have H : 2 * (∑ e, coeff src tgt v e * d e) =
        (∑ e, coeff src tgt v e * f e) - ∑ e, coeff src tgt v e * g e := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro e _
      rw [mul_left_comm, hd, mul_sub]
    omega
  refine ⟨x, fun e => (d e : ZMod 2), hx, conserve_binary _ _ _ hdc, fun e => ?_⟩
  by_cases h : x e = 0
  · right
    change (d e : ZMod 2) ≠ 0
    intro hz
    have hdiv : (2 : ℤ) ∣ d e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hz
    have h0 := (hs e).1 h
    have hd' := hd e
    obtain ⟨hp, hb⟩ := hf e
    rw [abs_lt] at hb
    have hn := abs_pos.mp hp
    omega
  · exact Or.inl h

theorem decode (src tgt : E → V) (x y : E → ZMod 2)
    (hx : ∀ v, boundary src tgt x v = 0) (hy : ∀ v, boundary src tgt y v = 0)
    (e0 : E) (hx0 : x e0 = 0) (hy0 : y e0 = 0)
    (hcov : ∀ e, e ≠ e0 → x e ≠ 0 ∨ y e ≠ 0) :
    ∃ f : E → ℤ, f e0 = 0 ∧ (∀ e, e ≠ e0 → 0 < |f e| ∧ |f e| < 4) ∧
      IsConservative src tgt f := by
  obtain ⟨g, hg, hsg⟩ := realize _ _ x hx
  obtain ⟨h, hh, hsh⟩ := realize _ _ y hy
  refine ⟨fun e => 2 * g e + h e, by simp [(hsg _).1 hx0, (hsh _).1 hy0], ?_, ?_⟩
  · intro e he
    have cov := hcov e he
    have cases3 (q : ZMod 2) (i : ℤ) (hi : (q = 0 → i = 0) ∧ (q ≠ 0 → |i| = 1)) :
        (q = 0 ∧ i = 0) ∨ i = 1 ∨ i = -1 := by
      by_cases hq : q = 0
      · exact Or.inl ⟨hq, hi.1 hq⟩
      · exact Or.inr ((abs_eq (by decide : (0:ℤ) ≤ 1)).mp (hi.2 hq))
    rcases cases3 _ _ (hsg e) with ⟨hx, hxv⟩ | hxv | hxv <;>
      rcases cases3 _ _ (hsh e) with ⟨hy, hyv⟩ | hyv | hyv <;>
      simp_all
  · intro v
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, hg v, hh v]
end OPGLift

namespace OPGCubic

open OPGSquare

variable {V E : Type} [DecidableEq V] [Fintype E]

/-- Conservation in both bits and the nowhere-zero condition give three distinct
colors at every cubic vertex. -/
theorem proper (src tgt : E → V) (hn : ∀ e, src e ≠ tgt e)
    (hdeg : ∀ v, (Finset.univ.filter fun e => src e = v).card +
      (Finset.univ.filter fun e => tgt e = v).card = 3)
    (x y : E → ZMod 2) (hx : ∀ v, boundary src tgt x v = 0)
    (hy : ∀ v, boundary src tgt y v = 0) (hcov : ∀ e, x e ≠ 0 ∨ y e ≠ 0)
    (v : V) (i j : E) (hij : i ≠ j) (hi : src i = v ∨ tgt i = v)
    (hj : src j = v ∨ tgt j = v) : (x i, y i) ≠ (x j, y j) := by
  classical
  let S := Finset.univ.filter fun e => src e = v
  let T := Finset.univ.filter fun e => tgt e = v
  let I := S ∪ T
  have memI (e : E) : e ∈ I ↔ src e = v ∨ tgt e = v := by simp [I, S, T]
  have hst : Disjoint S T := by
    refine Finset.disjoint_left.mpr fun e hs ht => hn e ?_
    exact (Finset.mem_filter.mp hs).2.trans (Finset.mem_filter.mp ht).2.symm
  have hI : I.card = 3 := (Finset.card_union_of_disjoint hst).trans (hdeg v)
  have hi' := (memI i).mpr hi
  have hj' : j ∈ I.erase i := Finset.mem_erase.mpr ⟨hij.symm, (memI j).mpr hj⟩
  have hrem : ((I.erase i).erase j).card = 1 := by
    have := Finset.card_erase_add_one hi'
    have := Finset.card_erase_add_one hj'
    omega
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hrem
  have hk' : k ∈ (I.erase i).erase j := by simp [hk]
  have hkj := (Finset.mem_erase.mp hk').1
  have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp hk').2).1
  have hshape : I = insert i (insert j {k}) := by
    rw [← hk, Finset.insert_erase hj', Finset.insert_erase hi']
  have hsum (w : E → ZMod 2) : boundary src tgt w v = w i + w j + w k := by
    have hterm (e : E) : w e * (dot (src e) v + dot (tgt e) v) =
        if e ∈ I then w e else 0 := by
      by_cases hs : src e = v <;> by_cases ht : tgt e = v
      · exact (hn e (hs.trans ht.symm)).elim
      all_goals simp [dot, hs, ht, memI]
    simp only [boundary, hterm]
    rw [← Finset.sum_filter]
    have hfilter : Finset.univ.filter (fun e => e ∈ I) = I := by ext; simp
    rw [hfilter, hshape]
    simp [hij, hki.symm, hkj.symm, add_assoc]
  intro heq
  have hxe := congrArg Prod.fst heq
  have hye := congrArg Prod.snd heq
  change x i = x j at hxe
  change y i = y j at hye
  have hxk := hx v
  have hyk := hy v
  rw [hsum, hxe, CharTwo.add_self_eq_zero, zero_add] at hxk
  rw [hsum, hye, CharTwo.add_self_eq_zero, zero_add] at hyk
  exact (hcov k).elim (fun h => h hxk) (fun h => h hyk)

end OPGCubic

namespace OPGAlter

open OPGSquare
abbrev Color := ZMod 2 × ZMod 2
variable {V E : Type} [DecidableEq V] [Fintype E]

def Closed (s t : E → V) (w : E → ZMod 2) : Prop := ∀ v, boundary s t w v = 0

def Good (s t : E → V) (F : E → Color) : Prop :=
  Closed s t (fun e => (F e).1) ∧ Closed s t (fun e => (F e).2)

def Solved (s t : E → V) : Prop :=
  ∃ (F : E → Color), Good s t F ∧ ∃ z, F z = 0 ∧ ∀ e, e ≠ z → F e ≠ 0

def edge [DecidableEq E] (j : E) (e : E) : ZMod 2 := if e = j then 1 else 0

def change (F : E → Color) (p : E → ZMod 2) (k : Color) (e : E) : Color :=
  F e + (p e * k.1, p e * k.2)

theorem boundary_mul (s t : E → V) (w : E → ZMod 2) (z : ZMod 2) (v : V) :
    boundary s t (fun e => w e * z) v = boundary s t w v * z := by
  simp only [boundary, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem change_good {s t : E → V} {F : E → Color} {p : E → ZMod 2} (k : Color)
    (hF : Good s t F) (hp : Closed s t p) : Good s t (change F p k) := by
  constructor <;> intro v
  · change boundary s t (fun e => (F e).1 + p e * k.1) v = 0
    rw [boundary_add, boundary_mul, hF.1 v, hp v, zero_mul, zero_add]
  · change boundary s t (fun e => (F e).2 + p e * k.2) v = 0
    rw [boundary_add, boundary_mul, hF.2 v, hp v, zero_mul, zero_add]

private theorem zero_test : ∀ (a k : Color) (p : ZMod 2), a ≠ 0 →
    (a + (p*k.1, p*k.2) = 0 ↔ p = 1 ∧ a = k) := by decide

theorem kill {s t : E → V} {F : E → Color} {p : E → ZMod 2} (z : E)
    (hF : Good s t F) (hc : ∀ e, F e ≠ 0) (hp : Closed s t p) (hz : p z = 1)
    (hu : ∀ e, p e = 1 → F e = F z → e = z) : Solved s t := by
  refine ⟨change F p (F z), change_good _ hF hp, z, ?_, ?_⟩
  · exact (zero_test _ _ _ (hc z)).2 ⟨hz,rfl⟩
  · intro e he h
    obtain ⟨h₁,h₂⟩ := (zero_test _ _ _ (hc e)).1 h
    exact he (hu e h₁ h₂)

def Joins (s t : E → V) (j : E) (a b : V) : Prop :=
  (s j = a ∧ t j = b) ∨ (s j = b ∧ t j = a)

theorem edge_bd [DecidableEq E] {s t : E → V} {j : E} {a b : V} (h : Joins s t j a b) (v : V) :
    boundary s t (edge j) v = dot a v + dot b v := by
  change boundary s t (fun e => if e = j then 1 else 0) v = _
  rw [boundary_edge]
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> simp [h₁,h₂,add_comm]

structure Quad (s t : E → V) where
  pt : Fin 4 ↪ V
  ed : Fin 4 ↪ E
  joins : ∀ i, Joins s t (ed i) (pt i) (pt (i+1))

variable [DecidableEq E]

def rim {s t : E → V} (q : Quad s t) (e : E) : ZMod 2 :=
  edge (q.ed 0) e + edge (q.ed 1) e + edge (q.ed 2) e + edge (q.ed 3) e

theorem boundary_plus (s t : E → V) (p q : E → ZMod 2) (v : V) :
    boundary s t (p + q) v = boundary s t p v + boundary s t q v := boundary_add s t p q v

theorem rim_closed {s t : E → V} (q : Quad s t) : Closed s t (rim q) := by
  intro v
  change boundary s t (((edge (q.ed 0) + edge (q.ed 1)) + edge (q.ed 2)) + edge (q.ed 3)) v = 0
  simp only [boundary_plus, edge_bd (q.joins _)]
  change (dot (q.pt 0) v + dot (q.pt 1) v) + (dot (q.pt 1) v + dot (q.pt 2) v) +
         (dot (q.pt 2) v + dot (q.pt 3) v) + (dot (q.pt 3) v + dot (q.pt 0) v) = 0
  linear_combination (norm := ring) CharTwo.add_self_eq_zero (dot (q.pt 0) v) +
    CharTwo.add_self_eq_zero (dot (q.pt 1) v) + CharTwo.add_self_eq_zero (dot (q.pt 2) v) +
    CharTwo.add_self_eq_zero (dot (q.pt 3) v)

theorem rim_value {s t : E → V} (q : Quad s t) (i : Fin 4) : rim q (q.ed i) = 1 := by
  fin_cases i <;> norm_num [rim, edge] <;> decide

theorem rim_unique {s t : E → V} (q : Quad s t) {F : E → Color}
    (hF : Good s t F) (hc : ∀ e, F e ≠ 0) (i : Fin 4)
    (hu : ∀ j, F (q.ed j) = F (q.ed i) → j = i) : Solved s t := by
  apply kill (p := rim q) (q.ed i) hF hc (rim_closed q) (rim_value q i)
  intro e he h
  by_contra hne
  have hn (j : Fin 4) : e ≠ q.ed j := by
    rintro rfl
    exact hne (congrArg q.ed (hu j h))
  simp [rim, edge, hn] at he

end OPGAlter

namespace OPGAlter

open OPGSquare

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]

theorem firstCase {s t : E → V} (q : Quad s t) {F : E → Color} (hF : Good s t F)
    (hc : ∀ e, F e ≠ 0) (h01 : F (q.ed 0) ≠ F (q.ed 1))
    (h02 : F (q.ed 0) = F (q.ed 2)) (h13 : F (q.ed 1) = F (q.ed 3))
    (p : E → ZMod 2) (hpr : ∀ e, F e = F (q.ed 1) → p e = 0)
    (hpq : ∀ i, p (q.ed i) = 0)
    (hpb : ∀ v, boundary s t p v = dot (q.pt 0) v + dot (q.pt 1) v) : Solved s t := by
  let m (e : E) := p e + edge (q.ed 0) e
  have hm : Closed s t m := by
    intro v
    rw [show m = _ from rfl, boundary_add, hpb, edge_bd (q.joins 0)]
    exact CharTwo.add_self_eq_zero _
  let c := F (q.ed 1)
  let G := change F m c
  have hG : Good s t G := change_good _ hF hm
  have hG0 (e) : G e ≠ 0 := by
    intro h
    have touch : ∀ (a k : Color) (z : ZMod 2), a ≠ 0 →
        a + (z * k.1, z * k.2) = 0 → a = k ∧ z = 1 := by decide
    obtain ⟨he, hz⟩ := touch _ _ _ (hc e) h
    have hne : e ≠ q.ed 0 := by
      rintro rfl
      exact h01 he
    simp [m, hpr _ he, edge, hne] at hz
  have hother (i : Fin 4) (hi : i ≠ 0) : G (q.ed i) = F (q.ed i) := by
    simp [G, change, m, hpq, edge, hi]
  have hg : G (q.ed 0) = F (q.ed 0) + c := by
    simp [G, change, m, hpq, edge]
  apply rim_unique q hG hG0 2
  intro j hj
  rw [hother 2 (by decide), ← h02] at hj
  fin_cases j
  · change G (q.ed 0) = F (q.ed 0) at hj
    rw [hg] at hj
    exact ((hc (q.ed 1)) (add_eq_left.mp hj)).elim
  · change G (q.ed 1) = F (q.ed 0) at hj
    rw [hother 1 (by decide)] at hj
    exact (h01 hj.symm).elim
  · rfl
  · change G (q.ed 3) = F (q.ed 0) at hj
    rw [hother 3 (by decide), ← h13] at hj
    exact (h01 hj.symm).elim

end OPGAlter

namespace OPGAlter
open OPGSquare
variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E] {s t : E → V}

private theorem three_cancel : ∀ a b c : ZMod 2, (a+c) + ((a+b)+(b+c)) = 0 := by decide
private theorem two_cancel : ∀ a b : ZMod 2, (a+b) + (b+a) = 0 := by decide

/-- Closing the exterior path with two consecutive square edges kills its one edge of color R. -/
theorem diagonalCase (q : Quad s t) {F : E → Color} (hF : Good s t F) (hc : ∀ e, F e ≠ 0)
    (h01 : F (q.ed 0) ≠ F (q.ed 1)) (p : E → ZMod 2)
    (hpr : ∀ e, F e = F (q.ed 1) → p e = 0)
    (hpb : ∀ v, boundary s t p v = dot (q.pt 0) v + dot (q.pt 2) v) : Solved s t := by
  let w := p + (edge (q.ed 0) + edge (q.ed 1))
  have hw : Closed s t w := by
    intro v
    simp only [w, boundary_plus, hpb, edge_bd (q.joins _)]
    exact three_cancel _ _ _
  apply kill (p := w) (q.ed 1) hF hc hw
  · simp [w, edge, hpr _ rfl]
  · intro e he hF1
    by_contra hne
    have hn0 : e ≠ q.ed 0 := by rintro rfl; exact h01 hF1
    simp [w, edge, hpr e hF1, hne, hn0] at he

/-- Closing the exterior path with the last square edge kills just that edge. -/
theorem lastCase (q : Quad s t) {F : E → Color} (hF : Good s t F) (hc : ∀ e, F e ≠ 0)
    (h13 : F (q.ed 1) = F (q.ed 3)) (p : E → ZMod 2)
    (hpr : ∀ e, F e = F (q.ed 1) → p e = 0)
    (hpb : ∀ v, boundary s t p v = dot (q.pt 0) v + dot (q.pt 3) v) : Solved s t := by
  let w := p + edge (q.ed 3)
  have hw : Closed s t w := by
    intro v
    simp only [w, boundary_plus, hpb, edge_bd (q.joins _)]
    exact two_cancel _ _
  apply kill (p := w) (q.ed 3) hF hc hw
  · simp [w, edge, hpr _ h13.symm]
  · intro e he hF3
    by_contra hne
    simp [w, edge, hpr e (hF3.trans h13.symm), hne] at he

end OPGAlter

namespace OPGAlter

open OPGSquare

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]

private theorem det_test : ∀ x y : Color, x ≠ 0 → y ≠ 0 →
    x.1 * y.2 + x.2 * y.1 = if x = y then 0 else 1 := by decide

theorem route [Fintype V] {s t : E → V} (q : Quad s t) {F : E → Color}
    (hF : Good s t F) (hc : ∀ e, F e ≠ 0)
    (h01 : F (q.ed 0) ≠ F (q.ed 1)) (h02 : F (q.ed 0) = F (q.ed 2))
    (h13 : F (q.ed 1) = F (q.ed 3)) :
    ∃ (x : V) (p : E → ZMod 2), (x=q.pt 1 ∨ x=q.pt 2 ∨ x=q.pt 3) ∧
      (∀ e, F e = F (q.ed 1) → p e = 0) ∧ (∀ i, p (q.ed i) = 0) ∧
      ∀ v, boundary s t p v = dot (q.pt 0) v + dot x v := by
  classical
  let k := F (q.ed 1)
  let u (e : E) := (F e).1 * k.2 + (F e).2 * k.1
  have hu (v : V) : boundary s t u v = 0 := by
    simp only [u, boundary_add, boundary_mul, hF.1 v, hF.2 v, zero_mul, add_zero]
  have hval (e : E) : u e = if F e = F (q.ed 1) then 0 else 1 :=
    det_test _ _ (hc e) (hc _)
  let w (e : E) := u e + edge (q.ed 0) e + edge (q.ed 2) e
  have hw (v : V) : boundary s t w v =
      dot (q.pt 0) v + dot (q.pt 1) v + dot (q.pt 2) v + dot (q.pt 3) v := by
    simp only [w, boundary_add, hu, edge_bd (q.joins _), zero_add]
    change (dot (q.pt 0) v + dot (q.pt 1) v) + (dot (q.pt 2) v + dot (q.pt 3) v) = _
    ring
  obtain ⟨x, hx, p, hp, hnet⟩ := pairPath s t w hw
    (q.pt.injective.ne (by decide : (0 : Fin 4) ≠ 1))
    (q.pt.injective.ne (by decide : (0 : Fin 4) ≠ 2))
    (q.pt.injective.ne (by decide : (0 : Fin 4) ≠ 3))
  refine ⟨x, p, hx, ?_, ?_, hnet⟩
  · intro e he
    apply hp
    have h₀ : e ≠ q.ed 0 := by rintro rfl; exact h01 he
    have h₂ : e ≠ q.ed 2 := by rintro rfl; exact h01 (h02.trans he)
    simp [w, hval, he, edge, h₀, h₂]
  · intro i
    apply hp
    fin_cases i
    · change w (q.ed 0) = 0
      simp [w, hval, edge, h01, Fin.ext_iff, CharTwo.add_self_eq_zero]
    · change w (q.ed 1) = 0
      simp [w, hval, edge, Fin.ext_iff]
    · change w (q.ed 2) = 0
      simp [w, hval, edge, ← h02, h01, Fin.ext_iff, CharTwo.add_self_eq_zero]
    · change w (q.ed 3) = 0
      simp [w, hval, edge, ← h13, Fin.ext_iff]

end OPGAlter

namespace OPGAlter
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {s t : E → V}

/-- A proper coloring of a square either has a uniquely colored edge, or alternates.
In the alternating case use the exterior path and close it on the square. -/
theorem solveQuad (q : Quad s t) {F : E → Color} (hF : Good s t F)
    (hc : ∀ e, F e ≠ 0) (hadj : ∀ i, F (q.ed i) ≠ F (q.ed (i+1))) : Solved s t := by
  have h01 : F (q.ed 0) ≠ F (q.ed 1) := hadj 0
  have h12 : F (q.ed 1) ≠ F (q.ed 2) := hadj 1
  have h30 : F (q.ed 3) ≠ F (q.ed 0) := hadj 3
  by_cases h02 : F (q.ed 0) = F (q.ed 2)
  · by_cases h13 : F (q.ed 1) = F (q.ed 3)
    · obtain ⟨x,p,hx,hpr,hpq,hpb⟩ := route q hF hc h01 h02 h13
      rcases hx with rfl | rfl | rfl
      · exact firstCase q hF hc h01 h02 h13 p hpr hpq hpb
      · exact diagonalCase q hF hc h01 p hpr hpb
      · exact lastCase q hF hc h13 p hpr hpb
    · apply rim_unique q hF hc 1
      intro j h
      fin_cases j
      · exact (h01 h).elim
      · rfl
      · exact (h12 h.symm).elim
      · exact (h13 h.symm).elim
  · apply rim_unique q hF hc 0
    intro j h
    fin_cases j
    · rfl
    · exact (h01 h.symm).elim
    · exact (h02 h.symm).elim
    · exact (h30 h).elim

end OPGAlter

namespace OPGGeometry

open OMA.S_opg_3_edge_coloring_conjecture

theorem square {V E : Type} (src tgt : E → V)
    (hc : ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ (underlying src tgt).Adj a b ∧
      (underlying src tgt).Adj b c ∧ (underlying src tgt).Adj c d ∧ (underlying src tgt).Adj d a) :
    ∃ v : Fin 4 → V, ∃ e : Fin 4 → E, Function.Injective v ∧ Function.Injective e ∧ ∀ i,
      (src (e i) = v i ∧ tgt (e i) = v (i + 1)) ∨
      (src (e i) = v (i + 1) ∧ tgt (e i) = v i) := by
  obtain ⟨a, b, c, d, hac, hbd, hab, hbc, hcd, hda⟩ := hc
  let v : Fin 4 → V := ![a,b,c,d]
  have hv : Function.Injective v := by
    have h₁ := hab.ne
    have h₂ := hbc.ne
    have h₃ := hcd.ne
    have h₄ := hda.ne
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | (simp [v] at h; grind)
  have adj (i : Fin 4) : (underlying src tgt).Adj (v i) (v (i+1)) := by
    fin_cases i
    · exact hab
    · exact hbc
    · exact hcd
    · exact hda
  have ex (i : Fin 4) : ∃ e : E, (src e = v i ∧ tgt e = v (i+1)) ∨
      (src e = v (i+1) ∧ tgt e = v i) := by
    rcases (SimpleGraph.fromRel_adj _ _ _).mp (adj i) with ⟨_, ⟨e, h⟩ | ⟨e,h⟩⟩
    · exact ⟨e, Or.inl h⟩
    · exact ⟨e, Or.inr h⟩
  choose e he using ex
  refine ⟨v, e, hv, ?_, he⟩
  intro i j h
  have ss : src (e i) = src (e j) := congrArg src h
  have tt : tgt (e i) = tgt (e j) := congrArg tgt h
  have nop (i j : Fin 4) : i = j + 1 → i + 1 = j → i = j := by decide +revert
  rcases he i with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rcases he j with ⟨h₃,h₄⟩ | ⟨h₃,h₄⟩ <;>
    rw [h₁,h₃] at ss <;> rw [h₂,h₄] at tt
  · exact hv ss
  · exact nop i j (hv ss) (hv tt)
  · exact nop i j (hv tt) (hv ss)
  · exact hv tt

end OPGGeometry

open OMA.S_opg_3_edge_coloring_conjecture

theorem OMA.solution : OMA.R_opg_3_edge_coloring_conjecture_R4.H1 := by
  intro V E _ _ _ s t _ _ _ hn _ _ hquad hdeg hf _ _
  classical
  obtain ⟨f, hbound, hcons⟩ := hf
  obtain ⟨x, y, hx, hy, hcover⟩ := OPGLift.encode s t f hbound hcons
  obtain ⟨v, e, hv, he, hj⟩ := OPGGeometry.square s t hquad
  let q : OPGAlter.Quad s t := ⟨⟨v, hv⟩, ⟨e, he⟩, hj⟩
  let F (j : E) : OPGAlter.Color := (x j, y j)
  have hF : OPGAlter.Good s t F := ⟨hx,hy⟩
  have hpos (j : E) : F j ≠ 0 := by
    intro hz
    exact (hcover j).elim (fun h => h (congrArg Prod.fst hz)) (fun h => h (congrArg Prod.snd hz))
  have hadj (i : Fin 4) : F (q.ed i) ≠ F (q.ed (i + 1)) := by
    apply OPGCubic.proper s t hn hdeg x y hx hy hcover (q.pt (i+1))
    · exact q.ed.injective.ne ((by decide : ∀ j : Fin 4, j ≠ j + 1) i)
    · rcases q.joins i with ⟨_,ht⟩ | ⟨hs,_⟩
      · exact Or.inr ht
      · exact Or.inl hs
    · rcases q.joins (i+1) with ⟨hs,_⟩ | ⟨_,ht⟩
      · exact Or.inl hs
      · exact Or.inr ht
  obtain ⟨G, hG, z, hz, hother⟩ := OPGAlter.solveQuad q hF hpos hadj
  refine ⟨z, OPGLift.decode s t (fun j => (G j).1) (fun j => (G j).2) hG.1 hG.2 z
    (congrArg Prod.fst hz) (congrArg Prod.snd hz) ?_⟩
  intro j hne
  by_contra! heq
  exact hother j hne (Prod.ext heq.1 heq.2)
