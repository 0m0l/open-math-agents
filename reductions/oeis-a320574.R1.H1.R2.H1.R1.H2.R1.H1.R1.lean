import OMAReductions.R_oeis_a320574_R1_H1_R2_H1_R1_H2_R1
import Mathlib

-- Reduction oeis-a320574.R1.H1.R2.H1.R1.H2.R1.H1.R1 of step oeis-a320574.R1.H1.R2.H1.R1.H2.R1.H1
-- Credit: @para1lel
/-!
Let f be the number of fixed rows of an involution. In the entire range
131 ≤ n ≤ 1095 a maximizer must satisfy n/20 < f < 5n/8.

At a moved row x near a boundary we have a supply of long row gaps a.
For each such gap, keep one anchor and vary the column at x to realize
all column gaps b up to half the board. Discard the labels a²+b² which
also admit two short gaps. Every remaining label is charged either to
an old long edge, to a swap at x, or to an unavailable column. The last
two sources contribute at most 3n and (w-h)(f+1) labels respectively.
A bitmap difference counts the required labels in 101 size intervals.

Conversely each non-diagonal label consumes at least four ordered pairs
outside the f by f fixed square. Nineteen explicit permutations, extended
by fixed points, certify more than 39n²/256 + n labels throughout.

Both estimates are unconditional. H1 and H2 are open geometric questions
about missing labels at individual cells in the remaining window.

The three-label argument follows @1-13rm0d's sibling reduction cited below.
The short-gap price builds on @mathceo's argument for n ≤ 130. The compact
board and bit count certificates are adapted from my proof in #293974.
-/

namespace OMA.R_oeis_a320574_R1_H1_R2_H1_R1_H2_R1_H1_R1
open Finset
-- Adapted from @1-13rm0d, oeis-a320574.R1.H1.R2.H1.R1.H3.R1 (three lost labels).
open OMA.S_oeis_a320574

variable {n : ℕ}

private def distSq (p : Equiv.Perm (Fin n)) (x y : Fin n) : ℤ :=
  ((x : ℤ) - y) ^ 2 + ((p x : ℤ) - p y) ^ 2

private def board (p : Equiv.Perm (Fin n)) : Finset ℤ :=
  (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2)).image
    (fun e => distSq p e.1 e.2)

private lemma flip (p : Equiv.Perm (Fin n)) (x y : Fin n) :
    distSq p x y = distSq p y x := by unfold distSq; ring

private lemma realized (p : Equiv.Perm (Fin n)) {x y : Fin n} (h : x ≠ y) :
    distSq p x y ∈ board p := by
  rcases lt_or_gt_of_ne h with hl | hg
  · exact Finset.mem_image.mpr ⟨(x,y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩, rfl⟩
  · exact Finset.mem_image.mpr ⟨(y,x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩, flip p y x⟩

private lemma twice {p : Equiv.Perm (Fin n)} (hp : p⁻¹ = p) (i : Fin n) : p (p i) = i := by
  have h : (p⁻¹) (p i) = i := p.symm_apply_apply i
  rwa [hp] at h

private lemma transpose_eq {p : Equiv.Perm (Fin n)} (hp : p⁻¹ = p) (x y : Fin n) :
    distSq p (p x) (p y) = distSq p x y := by
  unfold distSq
  rw [twice hp x, twice hp y, add_comm]

private lemma hit {p : Equiv.Perm (Fin n)} {a b x y : Fin n} (hne : x ≠ y)
    (gone : distSq p x y ∉ board (p * Equiv.swap a b)) :
    (x = a ∨ x = b) ∨ (y = a ∨ y = b) := by
  by_contra h
  obtain ⟨hx, hy⟩ := not_or.mp h
  apply gone
  have t := realized (p * Equiv.swap a b) hne
  unfold distSq at t ⊢
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne (not_or.mp hx).1 (not_or.mp hx).2,
    Equiv.swap_apply_of_ne_of_ne (not_or.mp hy).1 (not_or.mp hy).2] at t
  exact t

private lemma crossing {p : Equiv.Perm (Fin n)} (hp : p⁻¹ = p) {a b x y : Fin n}
    (off : ∀ i, i = a ∨ i = b → p i ≠ a ∧ p i ≠ b)
    (hx : x = a ∨ x = b) (hne : x ≠ y)
    (gone : distSq p x y ∉ board (p * Equiv.swap a b)) :
    distSq p x y ∈ ({distSq p a (p a), distSq p b (p b), distSq p a (p b)} : Finset ℤ) := by
  have ht := hit (p := p) (a := a) (b := b) (p.injective.ne hne)
    (by rw [transpose_eq hp]; exact gone)
  have hy := ht.resolve_left (not_or.mpr (off x hx))
  have hy' : y = p a ∨ y = p b := by
    rcases hy with h | h
    · left; rw [← h, twice hp]
    · right; rw [← h, twice hp]
  have cross : distSq p b (p a) = distSq p a (p b) := by
    calc
      _ = distSq p (p b) (p (p a)) := (transpose_eq hp b (p a)).symm
      _ = _ := by rw [twice hp, flip p (p b) a]
  rcases hx with rfl | rfl <;> rcases hy' with rfl | rfl <;> simp [cross]

private def limited (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ a b : Fin n, (∀ i, i = a ∨ i = b → p i ≠ a ∧ p i ≠ b) →
    (board (p * Equiv.swap a b) \ board p).card ≤ 3

private lemma budget {p : Equiv.Perm (Fin n)} (hp : p⁻¹ = p)
    (best : ∀ q : Equiv.Perm (Fin n), numD n q ≤ numD n p) : limited p := by
  intro a b off
  let q := p * Equiv.swap a b
  have hq : (board q).card ≤ (board p).card := best q
  have hsub : board p \ board q ⊆
      ({distSq p a (p a), distSq p b (p b), distSq p a (p b)} : Finset ℤ) := by
    intro d hd
    obtain ⟨old, gone⟩ := Finset.mem_sdiff.mp hd
    obtain ⟨⟨x,y⟩, he, rfl⟩ := Finset.mem_image.mp old
    have hxy : x < y := (Finset.mem_filter.mp he).2
    change distSq p x y ∉ board (p * Equiv.swap a b) at gone
    change distSq p x y ∈ _
    rcases hit hxy.ne gone with hx | hy
    · exact crossing hp off hx hxy.ne gone
    · rw [flip p x y] at gone ⊢
      exact crossing hp off hy hxy.ne' gone
  exact (Finset.card_sdiff_le_card_sdiff_iff.mpr hq).trans
    ((Finset.card_le_card hsub).trans Finset.card_le_three)

private def Short (h : ℕ) (z : ℤ) : Prop := ∃ a b : ℕ, 0 < a ∧ a ≤ h ∧ 0 < b ∧ b ≤ h ∧
    (a : ℤ)^2 + (b : ℤ)^2 = z

private def distAt (p : Equiv.Perm (Fin n)) (i j : ℕ) : ℤ :=
  if hi : i < n then if hj : j < n then distSq p ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0

private def costly (p : Equiv.Perm (Fin n)) (h : ℕ) :=
  (range (n-h)).biUnion fun k => (range k).image fun i => distAt p i (k+h)

private lemma cost_bound (p : Equiv.Perm (Fin n)) (h : ℕ) :
    (costly p h).card ≤ (n-h)*(n-h-1)/2 := by
  unfold costly
  refine card_biUnion_le.trans ?_
  rw [← sum_range_id]
  exact sum_le_sum fun k _ => card_image_le.trans (card_range k).le

private def delta (x y : Fin n) := x.val-y.val+(y.val-x.val)

private lemma delta_sq (x y : Fin n) : (delta x y : ℤ)^2 = ((x : ℤ)-y)^2 := by
  unfold delta
  rcases le_total x.val y.val with e|e
  · rw [Nat.sub_eq_zero_of_le e,zero_add,Nat.cast_sub e]; ring
  rw [Nat.sub_eq_zero_of_le e,add_zero,Nat.cast_sub e]

private lemma expensive (p : Equiv.Perm (Fin n)) {h : ℕ} (x y : Fin n)
    (hl : h < delta x y) : distSq p x y ∈ costly p h := by
  have one (i j : Fin n) (e : i.val+h < j.val) : distSq p i j ∈ costly p h := by
    refine mem_biUnion.mpr ⟨j.val-h,mem_range.mpr (by omega),mem_image.mpr
      ⟨i.val,mem_range.mpr (by omega),?_⟩⟩
    rw [Nat.sub_add_cancel (by omega : h ≤ j.val)]
    simp [distAt]
  unfold delta at hl
  rcases le_total x.val y.val with e|e
  · exact one _ _ (by omega)
  rw [flip]
  exact one _ _ (by omega)

/-- Outside the short square, transpose the edge if the column gap is the large one. -/
private lemma charge_old {p : Equiv.Perm (Fin n)} (hp : p⁻¹ = p) {h : ℕ} {z : ℤ}
    (hz : z ∈ board p) (hs : ¬Short h z) : z ∈ costly p h := by
  obtain ⟨⟨x,y⟩,he,rfl⟩ := mem_image.mp hz
  have hxy : x < y := (mem_filter.mp he).2
  change distSq p x y ∈ _
  by_cases ha : h < delta x y
  · exact expensive p x y ha
  by_cases hb : h < delta (p x) (p y)
  · rw [← transpose_eq hp]; exact expensive p _ _ hb
  have hne := p.injective.ne hxy.ne
  exact False.elim (hs ⟨delta x y,delta (p x) (p y),by unfold delta; omega,by omega,
    by unfold delta; omega,by omega,by rw [delta_sq,delta_sq]; rfl⟩)

private def fixed (p : Equiv.Perm (Fin n)) := univ.filter fun x => p x = x

private lemma outside (p : Equiv.Perm (Fin n)) {w : ℕ} (hw : w < n)
    (h : (fixed p).card < 2*(n-w)) (hn : n ≤ 2*w) :
    ∃ x, p x ≠ x ∧ (x.val+w < n ∨ w ≤ x.val) := by
  by_contra! no
  have ds : Disjoint (range (n-w)) (Ico w n) := by
    refine disjoint_left.mpr fun i hi hj => ?_
    have := mem_range.mp hi
    obtain ⟨_,_⟩ := mem_Ico.mp hj
    omega
  have sub : range (n-w) ∪ Ico w n ⊆ (fixed p).image Fin.val := by
    intro i hi
    have hh : i < n ∧ (i+w < n ∨ w ≤ i) := by
      simp only [mem_union,mem_range,mem_Ico] at hi; omega
    let x : Fin n := ⟨i,hh.1⟩
    refine mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    by_contra bad
    have ht := no x bad
    change n ≤ i+w ∧ i < w at ht
    omega
  have b := (card_le_card sub).trans card_image_le
  rw [card_union_of_disjoint ds,card_range,Nat.card_Ico] at b
  omega

private def gains (p : Equiv.Perm (Fin n)) (x : Fin n) : Finset ℤ :=
  (univ.filter fun k => ∀ i, i = x ∨ i = k → p i ≠ x ∧ p i ≠ k).biUnion fun k =>
    board (p * Equiv.swap x k) \ board p

private lemma gain_cap {p : Equiv.Perm (Fin n)} (hl : limited p) (x : Fin n) :
    (gains p x).card ≤ n*3 := by
  unfold gains
  refine (card_biUnion_le_card_mul _ _ 3 (fun k hk => hl x k (mem_filter.mp hk).2)).trans ?_
  exact Nat.mul_le_mul_right _ ((card_le_univ _).trans (Fintype.card_fin n).le)

private def view (p : Equiv.Perm (Fin n)) (x j y : Fin n) : ℤ :=
  ((x : ℤ)-j)^2 + ((y : ℤ)-p j)^2

private lemma separate {p : Equiv.Perm (Fin n)} (hp : p⁻¹ = p) {x y : Fin n}
    (hx : p x ≠ x) (hy : p y ≠ y) (ne : x ≠ y) :
    ∀ i, i = x ∨ i = p y → p i ≠ x ∧ p i ≠ p y := by
  rintro i (rfl | rfl)
  · exact ⟨hx,p.injective.ne ne⟩
  rw [twice hp]; exact ⟨ne.symm,hy.symm⟩

private lemma cell {p : Equiv.Perm (Fin n)} (hp : p⁻¹ = p) {x j y : Fin n}
    (hj : x ≠ j) (hjy : j ≠ p y) : view p x j y ∈ board (p * Equiv.swap x (p y)) := by
  have h := realized (p * Equiv.swap x (p y)) hj
  unfold distSq at h
  rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne hj.symm hjy,twice hp] at h
  exact h

private lemma exposed {p : Equiv.Perm (Fin n)} (hp : p⁻¹ = p) {x j y : Fin n}
    (hx : p x ≠ x) (hj : x ≠ j) (hy : y ≠ p j) (good : y ∉ insert x (fixed p)) :
    view p x j y ∈ board p ∪ gains p x := by
  by_cases seen : view p x j y ∈ board p
  · exact mem_union_left _ seen
  have no := not_or.mp (mt mem_insert.mpr good)
  have move : p y ≠ y := fun he => no.2 (mem_filter.mpr ⟨mem_univ _,he⟩)
  have off := separate hp hx move (Ne.symm no.1)
  have hjy : j ≠ p y := by rintro rfl; exact hy (twice hp y).symm
  exact mem_union_right _ (mem_biUnion.mpr ⟨p y,mem_filter.mpr ⟨mem_univ _,off⟩,
    mem_sdiff.mpr ⟨cell hp hj hjy,seen⟩⟩)

private lemma pick_gap (x : Fin n) (a : ℕ) (h : x.val+a < n ∨ a ≤ x.val) :
    ∃ j : Fin n, delta x j = a := by
  rcases h with h|h
  · exact ⟨⟨x.val+a,h⟩,by unfold delta; dsimp; omega⟩
  exact ⟨⟨x.val-a,by omega⟩,by unfold delta; dsimp; omega⟩

/-- For each required row gap, a failed column choice is charged to one fixed point
    or to x. The three-label budget is paid only once per swap, across all gaps. -/
private theorem mandatory {p : Equiv.Perm (Fin n)} (hp : p⁻¹ = p) (hl : limited p)
    {x : Fin n} (hx : p x ≠ x) {h w t : ℕ} (hw : x.val+w < n ∨ w ≤ x.val)
    (ht : 2*t < n) {s : Finset ℤ}
    (repr : ∀ z ∈ s, ¬Short h z ∧ ∃ a b : ℕ, h < a ∧ a ≤ w ∧ 0 < b ∧ b ≤ t ∧
      (a : ℤ)^2 + (b : ℤ)^2 = z) :
    s.card ≤ (n-h)*(n-h-1)/2 + n*3 + (w-h)*((fixed p).card+1) := by
  have pick (a : ℕ) : ∃ j, a ≤ w → delta x j = a := by
    by_cases ha : a ≤ w
    · obtain ⟨j,hj⟩ := pick_gap x a (by omega); exact ⟨j,fun _ => hj⟩
    exact ⟨x,fun hh => (ha hh).elim⟩
  choose anchor hanchor using pick
  let B := (Icc (h+1) w).biUnion fun a => (insert x (fixed p)).image (view p x (anchor a))
  have bcap : B.card ≤ (w-h)*((fixed p).card+1) := by
    refine (card_biUnion_le_card_mul _ _ ((fixed p).card+1)
      (fun _ _ => card_image_le.trans (card_insert_le _ _))).trans ?_
    rw [Nat.card_Icc,Nat.add_sub_add_right]
  have sub : s ⊆ (costly p h ∪ gains p x) ∪ B := by
    intro z hz
    obtain ⟨hs,a,b,ha,hwa,hb,htb,rfl⟩ := repr z hz
    let j := anchor a
    have hja : delta x j = a := hanchor a hwa
    have hxj : x ≠ j := by intro eq; rw [eq] at hja; simp [delta] at hja; omega
    obtain ⟨y,hyb⟩ := pick_gap (p j) b (by omega)
    have hyj : y ≠ p j := by rintro rfl; simp [delta] at hyb; omega
    have eq : view p x j y = (a : ℤ)^2 + (b : ℤ)^2 := by
      unfold view
      rw [← hja,← hyb,delta_sq,delta_sq]; ring
    by_cases bad : y ∈ insert x (fixed p)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨a,mem_Icc.mpr ⟨ha,hwa⟩,mem_image.mpr ⟨y,bad,eq⟩⟩)
    have he := exposed hp hx hxj hyj bad
    rw [eq] at he
    refine mem_union_left _ ?_
    exact (mem_union.mp he).elim (fun old => mem_union_left _ (charge_old hp old hs))
      (fun new => mem_union_right _ new)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add (cost_bound p h) (gain_cap hl x))) bcap))

/-- Each of the t words has just its bottom bit set. -/
private def ones (t : ℕ) := ((1 <<< (32*t)) - 1) / 4294967295

private lemma ones_spec (t : ℕ) : 4294967295 * ones t + 1 = 2^(32*t) := by
  induction t with
  | zero => decide
  | succ t ih =>
    have step : 2^(32*(t+1)) = 4294967295 * (1 + 2^32 * ones t) + 1 := by
      rw [Nat.mul_succ,pow_add,← ih]; ring
    have e : ones (t+1) = 1 + 2^32 * ones t := by
      unfold ones at *
      rw [Nat.one_shiftLeft, step, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide)]
    rw [e,step]

private lemma split_lane (v t : ℕ) : (v &&& ones (t+1)) =
    (v.testBit 0).toNat + 2^32 * ((v >>> 32) &&& ones t) := by
  have e : ones (t+1) = 1 + 2^32 * ones t := by
    have h := ones_spec (t+1)
    rw [Nat.mul_succ,pow_add,← ones_spec t] at h
    omega
  have low : (v &&& ones (t+1)) % 2^32 = (v.testBit 0).toNat := by
    rw [Nat.and_mod_two_pow,e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by decide : 1 < 2^32),
      Nat.and_one_is_mod,Nat.mod_mod_of_dvd v (by decide : 2 ∣ 2^32)]
    rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [Nat.testBit_zero,h]
  have high : (v &&& ones (t+1)) / 2^32 = ((v >>> 32) &&& ones t) := by
    have hh : ones (t+1) >>> 32 = ones t := by
      rw [Nat.shiftRight_eq_div_pow,e,Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (by decide : 1 < 2^32),zero_add]
    rw [← Nat.shiftRight_eq_div_pow,← hh]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_shiftRight,Nat.testBit_and]
  exact (Nat.mod_add_div _ (2^32)).symm.trans (by rw [low,high])

private lemma lane_mod (v t : ℕ) : (v &&& ones t) ≡
    ∑ i ∈ range t, (v.testBit (32*i)).toNat [MOD 4294967295] := by
  induction t generalizing v with
  | zero => simp [show ones 0 = 0 by decide,Nat.ModEq]
  | succ t ih =>
    rw [split_lane,Nat.add_comm t 1,sum_range_add,sum_range_one]
    simp only [mul_zero,mul_add,mul_one]
    apply Nat.ModEq.add (Nat.ModEq.refl _)
    have h : 2^32 ≡ 1 [MOD 4294967295] := by decide
    refine (h.mul_right _).trans ?_
    rw [one_mul]
    simpa only [Nat.testBit_shiftRight] using ih (v >>> 32)

/-- Reducing one lane modulo 2^32-1 adds its bits. Even if the sum
    wrapped around, the residue would still be a certified lower bound. -/
private def lanes (v t : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => lanes v t j + ((v >>> j) &&& ones t) % 4294967295

private lemma lane_sum (v t j : ℕ) : lanes v t j ≤
    ∑ i ∈ range t, ∑ a ∈ range j, (v.testBit (a+32*i)).toNat := by
  induction j with
  | zero => simp [lanes]
  | succ j ih =>
    simp only [lanes,sum_range_succ,sum_add_distrib]
    refine Nat.add_le_add ih ?_
    have h := lane_mod (v >>> j) t
    simp only [Nat.ModEq,Nat.testBit_shiftRight] at h
    rw [h]; exact Nat.mod_le _ _

private def pop (v : ℕ) := lanes v 65536 32

private lemma blocks (f : ℕ → ℕ) (w t : ℕ) :
    (∑ i ∈ range t, ∑ a ∈ range w, f (a+w*i)) = ∑ d ∈ range (w*t), f d := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ,ih,Nat.mul_succ,sum_range_add f]
    exact congrArg (_ + ·) (sum_congr rfl fun a _ => congrArg f (add_comm a _))

private theorem pop_card (v : ℕ) : pop v ≤ ((range (2^21)).filter fun d => v.testBit d).card := by
  have h (t : ℕ) : lanes v t 32 ≤ ((range (32*t)).filter fun d => v.testBit d).card := by
    refine (lane_sum v t 32).trans ?_
    rw [blocks (fun d => (v.testBit d).toNat),card_filter]
    apply le_of_eq
    exact sum_congr rfl fun d _ => by cases e : v.testBit d <;> simp
  exact h 65536

private def squares : ℕ → ℕ
  | 0 => 0
  | b+1 => squares b ||| (1 <<< ((b+1)^2))

private lemma square_iff (u d : ℕ) : (squares u).testBit d ↔
    ∃ b : ℕ, 0 < b ∧ b ≤ u ∧ b^2 = d := by
  induction u with
  | zero => simp [squares]
  | succ u ih =>
    rw [squares,Nat.testBit_or,Bool.or_eq_true,ih,Nat.one_shiftLeft,Nat.testBit_two_pow,
      decide_eq_true_eq]
    constructor
    · rintro (⟨b,hb,hle,he⟩|he)
      · exact ⟨b,hb,by omega,he⟩
      exact ⟨u+1,by omega,le_rfl,he⟩
    rintro ⟨b,hb,hle,he⟩
    rcases Nat.eq_or_lt_of_le hle with rfl|lt
    · exact Or.inr he
    exact Or.inl ⟨b,hb,by omega,he⟩

private def stripe (h v : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => stripe h v k ||| (v <<< ((h+(k+1))^2))

private lemma stripe_iff (h t k d : ℕ) : (stripe h (squares t) k).testBit d ↔
    ∃ a b : ℕ, h < a ∧ a ≤ h+k ∧ 0 < b ∧ b ≤ t ∧ a^2+b^2 = d := by
  induction k with
  | zero => simp [stripe]; omega
  | succ k ih =>
    rw [stripe,Nat.testBit_or,Bool.or_eq_true,ih,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq,square_iff]
    constructor
    · rintro (⟨a,b,ha,ha',hb,hb',e⟩ | ⟨le,b,hb,hb',e⟩)
      · exact ⟨a,b,ha,by omega,hb,hb',e⟩
      exact ⟨h+(k+1),b,by omega,le_rfl,hb,hb',by omega⟩
    rintro ⟨a,b,ha,ha',hb,hb',e⟩
    rcases Nat.eq_or_lt_of_le ha' with rfl|lt
    · exact Or.inr ⟨by omega,b,hb,hb',by omega⟩
    exact Or.inl ⟨a,b,ha,by omega,hb,hb',e⟩

private def unpaid (h w t : ℕ) : ℕ :=
  let large := stripe h (squares t) (w-h)
  large ^^^ (large &&& stripe 0 (squares h) h)

private lemma unpaid_spec {h w t d : ℕ} (hd : (unpaid h w t).testBit d) :
    ¬Short h (d : ℤ) ∧ ∃ a b : ℕ, h < a ∧ a ≤ w ∧ 0 < b ∧ b ≤ t ∧
      (a : ℤ)^2 + (b : ℤ)^2 = (d : ℤ) := by
  simp only [unpaid,Nat.testBit_xor,Nat.testBit_and] at hd
  have pos : (stripe h (squares t) (w-h)).testBit d := by
    cases e : (stripe h (squares t) (w-h)).testBit d
    · simp [e] at hd
    rfl
  have neg : ¬(stripe 0 (squares h) h).testBit d := by intro eq; simp [pos,eq] at hd
  obtain ⟨a,b,ha,ha',hb,hb',e⟩ := (stripe_iff _ _ _ _).mp pos
  refine ⟨?_,a,b,ha,by omega,hb,hb',by exact_mod_cast e⟩
  rintro ⟨i,j,hi,hi',hj,hj',eq⟩
  exact neg ((stripe_iff _ _ _ _).mpr ⟨i,j,hi,by omega,hj,hj',by exact_mod_cast eq⟩)

private theorem box_bound {p : Equiv.Perm (Fin n)} (hp : p⁻¹ = p) (hl : limited p)
    {h w t : ℕ} (hw : w < n) (hn : n ≤ 2*w) (ht : 2*t < n)
    (few : (fixed p).card < 2*(n-w)) :
    pop (unpaid h w t) ≤ (n-h)*(n-h-1)/2 + n*3 + (w-h)*((fixed p).card+1) := by
  obtain ⟨x,hx,hfar⟩ := outside p hw few hn
  let S := (range (2^21)).filter fun d => (unpaid h w t).testBit d
  have b := mandatory hp hl hx hfar ht (h := h) (s := S.image (fun d : ℕ => (d : ℤ))) (by
    intro z hz
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hz
    exact unpaid_spec (mem_filter.mp hd).2)
  rw [card_image_of_injective _ (fun _ _ eq => Int.ofNat_inj.mp eq)] at b
  exact (pop_card _).trans b

private def Required (a b : ℕ) := ∀ n : ℕ, a ≤ n → n ≤ b →
  ∀ p : Equiv.Perm (Fin n), p⁻¹ = p → limited p → n < 20 * (fixed p).card

private lemma span {a b : ℕ} (h w t : ℕ)
    (margin : w < a ∧ b ≤ 2*w ∧ 2*t < a ∧ b/20 < 2*(a-w))
    (cost : (b-h)*(b-h-1)/2 + b*3 + (w-h)*(b/20+1) < pop (unpaid h w t)) : Required a b := by
  intro n lo hi p hp hl
  by_contra! few
  have e := box_bound (h := h) (w := w) (t := t) hp hl (by omega) (by omega) (by omega) (by omega)
  apply cost.not_ge
  exact e.trans (Nat.add_le_add (Nat.add_le_add
    (Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))) (Nat.mul_le_mul_right _ hi))
    (Nat.mul_le_mul_left _ (by omega)))

private lemma together {a b c : ℕ} (h : Required a b) (g : Required (b+1) c) : Required a c := by
  intro n hn hm
  by_cases e : n ≤ b
  · exact h n hn e
  exact g n (by omega) hm


private def label (p : Equiv.Perm (Fin n)) (e : Fin n × Fin n) : ℤ :=
  ((e.1 : ℤ) - e.2)^2 + ((p e.1 : ℤ) - p e.2)^2

private def labels (p : Equiv.Perm (Fin n)) :=
  (univ.filter fun e : Fin n × Fin n => e.1 < e.2).image (label p)


private def diag (n : ℕ) := (range n).image fun i : ℕ => 2*(i : ℤ)^2
private def outer (p : Equiv.Perm (Fin n)) := univ \ (fixed p ×ˢ fixed p)

private lemma out_of_square (p : Equiv.Perm (Fin n)) {x y : Fin n}
    (h : distSq p x y ∉ diag n) : (x,y) ∈ outer p := by
  refine mem_sdiff.mpr ⟨mem_univ _,fun hxy => h ?_⟩
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  have lt : delta x y < n := by unfold delta; omega
  refine mem_image.mpr ⟨delta x y,mem_range.mpr lt,?_⟩
  unfold distSq
  rw [(mem_filter.mp hx).2,(mem_filter.mp hy).2,delta_sq,two_mul]

private lemma at_least_four {p : Equiv.Perm (Fin n)} (hp : p⁻¹ = p) {x y : Fin n}
    (hxy : x ≠ y) (h : distSq p x y ∉ diag n) :
    4 ≤ ((outer p).filter fun e => label p e = distSq p x y).card := by
  have distinct : ¬ (p x = x ∧ p y = y) := by
    intro bad
    exact (mem_sdiff.mp (out_of_square p h)).2 (mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,bad.1⟩,mem_filter.mpr ⟨mem_univ _,bad.2⟩⟩)
  have cross : p x ≠ y := by
    intro e
    have e' : p y = x := by rw [← e,twice hp]
    have lt : delta x y < n := by unfold delta; omega
    refine h (mem_image.mpr ⟨delta x y,mem_range.mpr lt,?_⟩)
    unfold distSq
    rw [e,e',delta_sq]; ring
  let s : Finset (Fin n × Fin n) := {(x,y),(y,x),(p x,p y),(p y,p x)}
  have size : s.card = 4 := by
    have diff := p.injective.ne hxy
    unfold s
    rw [card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem,card_singleton]
    all_goals
      simp only [mem_insert,mem_singleton,Prod.mk.injEq]
      grind
  rw [← size]
  apply card_le_card
  intro e he
  have same : distSq p e.1 e.2 = distSq p x y := by
    simp only [s,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl|rfl
    · rfl
    · exact flip _ _ _
    · exact transpose_eq hp x y
    · exact (transpose_eq hp _ _).trans (flip _ _ _)
  exact mem_filter.mpr ⟨out_of_square p (by rw [same]; exact h),same⟩

/-- Each non-diagonal label accounts for four ordered pairs outside F × F. -/
private theorem orbit_count {p : Equiv.Perm (Fin n)} (hp : p⁻¹ = p) :
    4 * (board p \ diag n).card + (fixed p).card^2 ≤ n^2 := by
  let T := board p \ diag n
  have count : 4 * T.card ≤ (outer p).card := by
    calc
      _ = ∑ _ ∈ T, (4:ℕ) := by simp [mul_comm]
      _ ≤ ∑ d ∈ T, ∑ _ ∈ (outer p).filter (fun e => label p e = d), (1:ℕ) := by
        refine sum_le_sum ?_
        intro d hd
        obtain ⟨hd,hE⟩ := mem_sdiff.mp hd
        obtain ⟨⟨x,y⟩,he,rfl⟩ := mem_image.mp hd
        have hxy : x < y := (mem_filter.mp he).2
        simp only [sum_const,smul_eq_mul,mul_one]
        exact at_least_four hp hxy.ne hE
      _ ≤ ∑ _ ∈ outer p, (1:ℕ) :=
        sum_fiberwise_le_sum_of_sum_fiber_nonneg (fun _ _ => Nat.zero_le _)
      _ = _ := by simp
  refine (Nat.add_le_add_right count _).trans (le_of_eq ?_)
  unfold outer
  have ss : (fixed p ×ˢ fixed p) ⊆ univ := subset_univ _
  rw [card_sdiff_of_subset ss,sq (fixed p).card,← card_product,Nat.sub_add_cancel (card_le_card ss)]
  simp [sq]

private lemma benchmark {p : Equiv.Perm (Fin n)}
    (hi : 39*(n*n)+256*n < 256*numD n p) :
    39*(n*n) < 256*(board p \ diag n).card := by
  have b : (diag n).card ≤ n := card_image_le.trans (card_range n).le
  have c := card_le_card_sdiff_add_card (s := board p) (t := diag n)
  change 39*(n*n)+256*n < 256*(board p).card at hi
  omega

private lemma few_fixed {p : Equiv.Perm (Fin n)} (hp : p⁻¹ = p)
    (many : 39*(n*n) < 256*(board p \ diag n).card) :
    8*(fixed p).card < 5*n := by
  by_contra! bad
  have sqr := Nat.mul_le_mul bad bad
  nlinarith only [many,sqr,orbit_count hp]

private def atRow (v i : ℕ) := (v >>> (11*i)) % 2048

private def gaps (v a : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 =>
    let u := atRow v i
    let w := atRow v (i+a)
    gaps v a i ||| (1 <<< (u-w+(w-u)))

/-- Place bit i at (x+i)^2-x^2, without constructing a long string of leading zeroes. -/
private def spread : ℕ → ℕ → ℕ → ℕ
  | 0, _, v => v%2
  | k+1, x, v =>
    bif v == 0 then 0 else
    let w := 1 <<< k
    spread k x (v % (1 <<< w)) |||
       (spread k (x+w) (v >>> w) <<< (w*(2*x+w)))

private def maskRows (n v : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, a => maskRows n v k (a+1) ||| (spread 10 0 (gaps v a (n-a)) <<< (a*a))


private theorem spread_hit {k x v d : ℕ} (hd : (spread k x v).testBit d) :
    ∃ i, v.testBit i ∧ x^2+d = (x+i)^2 := by
  induction k generalizing x v d with
  | zero =>
    rw [spread, show 2 = 2^1 by decide, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq] at hd
    have e : d = 0 := by omega
    subst d
    exact ⟨0,hd.2,by simp⟩
  | succ k ih =>
    by_cases h : v = 0
    · subst v; simp [spread] at hd
    simp only [spread,show (v == 0) = false by simp [h],cond_false,
      Nat.testBit_or,Bool.or_eq_true] at hd
    rcases hd with hl | hr
    · obtain ⟨i,hi,eq⟩ := ih hl
      rw [Nat.one_shiftLeft,Nat.testBit_mod_two_pow,Bool.and_eq_true] at hi
      exact ⟨i,hi.2,eq⟩
    · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hr
      obtain ⟨i,hi,eq⟩ := ih hr.2
      rw [Nat.testBit_shiftRight] at hi
      refine ⟨_,hi,?_⟩
      have hh := Nat.add_sub_of_le hr.1
      nlinarith only [hh,eq]

private theorem gap_hit {v a s b : ℕ} (h : (gaps v a s).testBit b) :
    ∃ i < s, b = atRow v i - atRow v (i+a) + (atRow v (i+a) - atRow v i) := by
  induction s with
  | zero => simp [gaps] at h
  | succ s ih =>
    simp only [gaps,Nat.testBit_or,Bool.or_eq_true,Nat.one_shiftLeft,
      Nat.testBit_two_pow,decide_eq_true_eq] at h
    rcases h with h|h
    · obtain ⟨i,hi,hb⟩ := ih h
      exact ⟨i,by omega,hb⟩
    exact ⟨s,by omega,h.symm⟩


private def Supported (m v mask : ℕ) := ∀ d, mask.testBit d →
  ∃ i j : ℕ, i < j ∧ j < m ∧ ((i : ℤ)-j)^2 + ((atRow v i : ℤ)-atRow v j)^2 = (d : ℤ)

private lemma join {m v x y : ℕ} (hx : Supported m v x) (hy : Supported m v y) :
    Supported m v (x ||| y) := by
  intro d hd
  rw [Nat.testBit_or,Bool.or_eq_true] at hd
  exact hd.elim (hx d) (hy d)

private lemma square_gap (x y : ℕ) :
    ((x : ℤ)-y)^2 = (↑((x-y+(y-x))^2 : ℕ) : ℤ) := by
  rcases le_total x y with h | h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_pow,Nat.cast_sub h]; ring
  · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_pow,Nat.cast_sub h]

private theorem segment {m v k a z : ℕ} (ha : 0 < a) (check : maskRows m v k a = z) :
    Supported m v z := by
  subst z
  induction k generalizing a with
  | zero => intro d h; simp [maskRows] at h
  | succ k ih =>
    rw [maskRows]
    refine join (ih (a := a+1) (by omega)) ?_
    intro d hd
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hd
    obtain ⟨b,hb,he⟩ := spread_hit hd.2
    obtain ⟨i,hi,hb⟩ := gap_hit hb
    have hh : a^2 + b^2 = d := by
      simp only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_add] at he
      rw [sq,← he,Nat.add_sub_of_le hd.1]
    refine ⟨i,i+a,by omega,by omega,?_⟩
    rw [square_gap,square_gap,← hb,show i-(i+a)+(i+a-i) = a by omega,← Nat.cast_add,hh]

/-- An inverse table witnesses injectivity in linear time. -/
private def validRows (m v w : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => (atRow v i < m) && (atRow w (atRow v i) == i) && validRows m v w i

private lemma validRow {m v w t : ℕ} (h : validRows m v w t) (i : ℕ) (hi : i < t) :
    atRow v i < m ∧ atRow w (atRow v i) = i := by
  induction t with
  | zero => omega
  | succ t ih =>
    simp only [validRows,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e | hi
    · subst i; exact h.1
    exact ih h.2 hi

private lemma extend {m v w : ℕ} (hm : m ≤ n) (h : validRows m v w m) :
    ∃ p : Equiv.Perm (Fin n), ∀ i : Fin n, i.val < m → (p i).val = atRow v i := by
  let f := fun i : Fin n => if h' : i.val < m then
    (⟨atRow v i, lt_of_lt_of_le (validRow h i h').1 hm⟩ : Fin n) else i
  have inj : Function.Injective f := by
    intro i j he
    have eq := congrArg Fin.val he
    dsimp only [f] at eq
    by_cases hi : i.val < m <;> by_cases hj : j.val < m
    · simp only [dif_pos hi,dif_pos hj] at eq
      have e := congrArg (atRow w) eq
      rw [(validRow h i hi).2,(validRow h j hj).2] at e
      exact Fin.ext e
    · simp only [dif_pos hi,dif_neg hj] at eq
      have := (validRow h i hi).1
      omega
    · simp only [dif_neg hi,dif_pos hj] at eq
      have := (validRow h j hj).1
      omega
    · simpa only [f,dif_neg hi,dif_neg hj] using he
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),?_⟩
  intro i hi
  change (f i).val = _
  simp only [f,dif_pos hi]

private lemma lower {m v w z : ℕ} (hm : m ≤ n) (ok : validRows m v w m)
    (hz : Supported m v z) : ∃ p : Equiv.Perm (Fin n), pop z ≤ numD n p := by
  obtain ⟨p,hp⟩ := extend hm ok
  refine ⟨p,(pop_card z).trans ?_⟩
  change _ ≤ (labels p).card
  apply card_le_card_of_injOn (fun d : ℕ => (d:ℤ))
  · intro d hd
    obtain ⟨i,j,hij,hj,eq⟩ := hz d (mem_filter.mp hd).2
    let x : Fin n := ⟨i,lt_of_lt_of_le (hij.trans hj) hm⟩
    let y : Fin n := ⟨j,lt_of_lt_of_le hj hm⟩
    refine mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_univ _,hij⟩,?_⟩
    change ((i : ℤ)-j)^2 + ((p x : ℤ) - p y)^2 = _
    rw [hp x (hij.trans hj), hp y hj]
    exact eq
  · intro i _ j _ he
    exact Int.ofNat_inj.mp he

private def Band (m h : ℕ) := ∀ n : ℕ, m ≤ n → n ≤ h →
  ∃ q : Equiv.Perm (Fin n), 39*(n*n)+256*n < 256*numD n q

private theorem band_of_mask {m v h z : ℕ} (w : ℕ) (ok : validRows m v w m)
    (hz : Supported m v z) (cost : 39*(h*h)+256*h < 256 * pop z) : Band m h := by
  intro n hm hn
  obtain ⟨q,hq⟩ := lower hm ok hz
  exact ⟨q,lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_left 39 (Nat.mul_le_mul hn hn)) (Nat.mul_le_mul_left 256 hn))
    (lt_of_lt_of_le cost (Nat.mul_le_mul_left 256 hq))⟩

private theorem combine {m h t : ℕ} (left : Band m h) (right : Band (h+1) t) : Band m t := by
  intro n hm hn
  by_cases hh : n ≤ h
  · exact left n hm hh
  exact right n (by omega) hn
set_option maxRecDepth 4500 in
set_option maxHeartbeats 100000000 in
private theorem forced : Required 131 1095 := by
  have h131 : Required 131 131 := span 85 127 65 (by decide) (by decide +kernel)
  have h132 : Required 132 132 := span 85 128 65 (by decide) (by decide +kernel)
  have h133 : Required 133 133 := span 86 129 66 (by decide) (by decide +kernel)
  have h134 : Required 134 134 := span 87 130 66 (by decide) (by decide +kernel)
  have h135 : Required 135 135 := span 87 131 67 (by decide) (by decide +kernel)
  have h136 : Required 136 136 := span 88 132 67 (by decide) (by decide +kernel)
  have h137 : Required 137 138 := span 89 133 68 (by decide) (by decide +kernel)
  have h139 : Required 139 139 := span 90 135 69 (by decide) (by decide +kernel)
  have h140 : Required 140 140 := span 91 136 69 (by decide) (by decide +kernel)
  have h141 : Required 141 142 := span 91 137 70 (by decide) (by decide +kernel)
  have h143 : Required 143 144 := span 92 139 71 (by decide) (by decide +kernel)
  have h145 : Required 145 146 := span 94 141 72 (by decide) (by decide +kernel)
  have h147 : Required 147 148 := span 95 143 73 (by decide) (by decide +kernel)
  have h149 : Required 149 150 := span 96 145 74 (by decide) (by decide +kernel)
  have h151 : Required 151 152 := span 98 147 75 (by decide) (by decide +kernel)
  have h153 : Required 153 155 := span 99 149 76 (by decide) (by decide +kernel)
  have h156 : Required 156 158 := span 101 152 77 (by decide) (by decide +kernel)
  have h159 : Required 159 160 := span 103 154 79 (by decide) (by decide +kernel)
  have h161 : Required 161 162 := span 104 156 80 (by decide) (by decide +kernel)
  have h163 : Required 163 164 := span 105 158 81 (by decide) (by decide +kernel)
  have h165 : Required 165 166 := span 107 160 82 (by decide) (by decide +kernel)
  have h167 : Required 167 168 := span 108 162 83 (by decide) (by decide +kernel)
  have h169 : Required 169 171 := span 113 164 84 (by decide) (by decide +kernel)
  have h172 : Required 172 174 := span 118 167 85 (by decide) (by decide +kernel)
  have h175 : Required 175 177 := span 113 170 87 (by decide) (by decide +kernel)
  have h178 : Required 178 180 := span 119 173 88 (by decide) (by decide +kernel)
  have h181 : Required 181 183 := span 117 176 90 (by decide) (by decide +kernel)
  have h184 : Required 184 186 := span 119 179 91 (by decide) (by decide +kernel)
  have h187 : Required 187 190 := span 129 182 93 (by decide) (by decide +kernel)
  have h191 : Required 191 194 := span 124 186 95 (by decide) (by decide +kernel)
  have h195 : Required 195 199 := span 134 190 97 (by decide) (by decide +kernel)
  have h200 : Required 200 202 := span 130 194 99 (by decide) (by decide +kernel)
  have h203 : Required 203 206 := span 136 197 101 (by decide) (by decide +kernel)
  have h207 : Required 207 210 := span 134 201 103 (by decide) (by decide +kernel)
  have h211 : Required 211 215 := span 145 205 105 (by decide) (by decide +kernel)
  have h216 : Required 216 219 := span 140 210 107 (by decide) (by decide +kernel)
  have h220 : Required 220 223 := span 143 214 109 (by decide) (by decide +kernel)
  have h224 : Required 224 228 := span 154 218 111 (by decide) (by decide +kernel)
  have h229 : Required 229 233 := span 148 223 114 (by decide) (by decide +kernel)
  have h234 : Required 234 239 := span 161 228 116 (by decide) (by decide +kernel)
  have h240 : Required 240 244 := span 165 233 119 (by decide) (by decide +kernel)
  have h245 : Required 245 250 := span 169 238 122 (by decide) (by decide +kernel)
  have h251 : Required 251 256 := span 173 244 125 (by decide) (by decide +kernel)
  have h257 : Required 257 262 := span 177 250 128 (by decide) (by decide +kernel)
  have h263 : Required 263 268 := span 170 256 131 (by decide) (by decide +kernel)
  have h269 : Required 269 275 := span 185 262 134 (by decide) (by decide +kernel)
  have h276 : Required 276 281 := span 190 268 137 (by decide) (by decide +kernel)
  have h282 : Required 282 287 := span 183 274 140 (by decide) (by decide +kernel)
  have h288 : Required 288 294 := span 198 280 143 (by decide) (by decide +kernel)
  have h295 : Required 295 301 := span 203 287 147 (by decide) (by decide +kernel)
  have h302 : Required 302 309 := span 208 294 150 (by decide) (by decide +kernel)
  have h310 : Required 310 317 := span 213 302 154 (by decide) (by decide +kernel)
  have h318 : Required 318 324 := span 219 309 158 (by decide) (by decide +kernel)
  have h325 : Required 325 332 := span 224 316 162 (by decide) (by decide +kernel)
  have h333 : Required 333 340 := span 229 324 166 (by decide) (by decide +kernel)
  have h341 : Required 341 349 := span 235 332 170 (by decide) (by decide +kernel)
  have h350 : Required 350 359 := span 241 341 174 (by decide) (by decide +kernel)
  have h360 : Required 360 368 := span 248 350 179 (by decide) (by decide +kernel)
  have h369 : Required 369 378 := span 254 359 184 (by decide) (by decide +kernel)
  have h379 : Required 379 388 := span 261 369 189 (by decide) (by decide +kernel)
  have h389 : Required 389 399 := span 268 379 194 (by decide) (by decide +kernel)
  have h400 : Required 400 409 := span 276 389 199 (by decide) (by decide +kernel)
  have h410 : Required 410 419 := span 282 399 204 (by decide) (by decide +kernel)
  have h420 : Required 420 430 := span 289 409 209 (by decide) (by decide +kernel)
  have h431 : Required 431 441 := span 297 419 215 (by decide) (by decide +kernel)
  have h442 : Required 442 452 := span 304 430 220 (by decide) (by decide +kernel)
  have h453 : Required 453 464 := span 312 441 226 (by decide) (by decide +kernel)
  have h465 : Required 465 477 := span 320 453 232 (by decide) (by decide +kernel)
  have h478 : Required 478 489 := span 329 465 238 (by decide) (by decide +kernel)
  have h490 : Required 490 502 := span 347 477 244 (by decide) (by decide +kernel)
  have h503 : Required 503 516 := span 347 490 251 (by decide) (by decide +kernel)
  have h517 : Required 517 529 := span 356 503 258 (by decide) (by decide +kernel)
  have h530 : Required 530 543 := span 386 516 264 (by decide) (by decide +kernel)
  have h544 : Required 544 558 := span 375 530 271 (by decide) (by decide +kernel)
  have h559 : Required 559 573 := span 385 544 279 (by decide) (by decide +kernel)
  have h574 : Required 574 588 := span 396 559 286 (by decide) (by decide +kernel)
  have h589 : Required 589 603 := span 406 573 294 (by decide) (by decide +kernel)
  have h604 : Required 604 619 := span 416 588 301 (by decide) (by decide +kernel)
  have h620 : Required 620 636 := span 452 604 309 (by decide) (by decide +kernel)
  have h637 : Required 637 653 := span 465 620 318 (by decide) (by decide +kernel)
  have h654 : Required 654 670 := span 451 637 326 (by decide) (by decide +kernel)
  have h671 : Required 671 687 := span 462 653 335 (by decide) (by decide +kernel)
  have h688 : Required 688 705 := span 502 670 343 (by decide) (by decide +kernel)
  have h706 : Required 706 722 := span 487 687 352 (by decide) (by decide +kernel)
  have h723 : Required 723 741 := span 527 704 361 (by decide) (by decide +kernel)
  have h742 : Required 742 759 := span 511 723 370 (by decide) (by decide +kernel)
  have h760 : Required 760 779 := span 554 740 379 (by decide) (by decide +kernel)
  have h780 : Required 780 799 := span 538 760 389 (by decide) (by decide +kernel)
  have h800 : Required 800 819 := span 552 779 399 (by decide) (by decide +kernel)
  have h820 : Required 820 839 := span 565 799 409 (by decide) (by decide +kernel)
  have h840 : Required 840 860 := span 613 818 419 (by decide) (by decide +kernel)
  have h861 : Required 861 881 := span 628 838 430 (by decide) (by decide +kernel)
  have h882 : Required 882 903 := span 643 859 440 (by decide) (by decide +kernel)
  have h904 : Required 904 925 := span 659 880 451 (by decide) (by decide +kernel)
  have h926 : Required 926 948 := span 675 902 462 (by decide) (by decide +kernel)
  have h949 : Required 949 972 := span 692 924 474 (by decide) (by decide +kernel)
  have h973 : Required 973 997 := span 710 948 486 (by decide) (by decide +kernel)
  have h998 : Required 998 1021 := span 728 972 498 (by decide) (by decide +kernel)
  have h1022 : Required 1022 1045 := span 746 995 510 (by decide) (by decide +kernel)
  have h1046 : Required 1046 1070 := span 763 1019 522 (by decide) (by decide +kernel)
  have h1071 : Required 1071 1095 := span 781 1043 535 (by decide) (by decide +kernel)
  exact (together (together (together (together (together (together h131 (together h132 h133)) (together h134 (together h135 h136))) (together (together h137 (together h139 h140)) (together h141 (together h143 h145)))) (together (together (together h147 (together h149 h151)) (together h153 (together h156 h159))) (together (together h161 (together h163 h165)) (together (together h167 h169) (together h172 h175))))) (together (together (together (together h178 (together h181 h184)) (together h187 (together h191 h195))) (together (together h200 (together h203 h207)) (together h211 (together h216 h220)))) (together (together (together h224 (together h229 h234)) (together h240 (together h245 h251))) (together (together h257 (together h263 h269)) (together (together h276 h282) (together h288 h295)))))) (together (together (together (together (together h302 (together h310 h318)) (together h325 (together h333 h341))) (together (together h350 (together h360 h369)) (together h379 (together h389 h400)))) (together (together (together h410 (together h420 h431)) (together h442 (together h453 h465))) (together (together h478 (together h490 h503)) (together (together h517 h530) (together h544 h559))))) (together (together (together (together h574 (together h589 h604)) (together h620 (together h637 h654))) (together (together h671 (together h688 h706)) (together (together h723 h742) (together h760 h780)))) (together (together (together h800 (together h820 h840)) (together h861 (together h882 h904))) (together (together h926 (together h949 h973)) (together (together h998 h1022) (together h1046 h1071)))))))

-- The 131-row witness supplies 3713 labels, enough through 152.
private def perm131 : ℕ := 3299600262934804292090983031341962219112713162245850373845036694108966896472830908545887498408618095767495742462207090306679968791604723783918476378157885022841981196444915001141135751706026281711724363067586999067661667599864236756950500546126111827965839244961569955501870684405209433879126314109444341044670936200446614756907897319497341946218670854785274013613749544443618159155059185961659653760840800076091826482022319933970469
private def inv131 : ℕ := 3595577472530527622703414177960155942249955052277488881078721424866255035802885980617181020694464541559221949054716238439242950766145570265873257299922875128398811649479006209052880123181713117914366129481293427179083705910233396701438463037362947186150768395385663979654125869176056387060633803249386019295306576912756946136258743194671594451699262058412057475954465559073398847474882220713542272365567297672060898346080283528411160
private def m131_1 : ℕ := eval% (maskRows 131 perm131 56 1)
private def m131_57 : ℕ := eval% (maskRows 131 perm131 56 57)
private def m131_113 : ℕ := eval% (maskRows 131 perm131 18 113)

-- The 153-row witness supplies 4961 labels, enough through 177.
private def perm153 : ℕ := 26246288788705982754169484360924974770170598162141276160380991314934897498463312339286979982533200423508370651660555377265670958749871582192935274827918523023805158542994231344379219624794916288790775500757650671349689955140780761014459330745679866069729673694493230675734143573383000845574984707546406875486132515260926326363652694690798171660010525441549347566654442510596835983006825362727390384634377811150074392923992664374031174614040593689578886115417694048742622393486150776224612231122479352993904
private def inv153 : ℕ := 14917460324760537749535751227813206475124294462897976094302013988432264271062946432715615372682831589607674133107170843872353857870731227476085600478407435481842817052256320754312274398065976427578588795489650771976800108956917799773869495022292962639470527395922096969278106839201915789403490965072274882439872119267236640492315965323783004771669685313471251571771822390968249063780505268065570901015373114811218814246491395314874597218484865480170985164801749566898681396468642250760185991445968886763537
private def m153_1 : ℕ := eval% (maskRows 153 perm153 56 1)
private def m153_57 : ℕ := eval% (maskRows 153 perm153 56 57)
private def m153_113 : ℕ := eval% (maskRows 153 perm153 40 113)

-- The 178-row witness supplies 6589 labels, enough through 204.
private def perm178 : ℕ := 293369705888549119602043580982484770629071447089574144478892743068766606962498845793763201274573627216339233860010108727765065268067367207488567639318939808181649682364984870402673778374287289722834385402446993138046446304812981277853120907142796295623160170031479684660886225881718275195452363179524386272145071288825998249754229297692315700782253189086654627485359635735293526275150915493870001196729624268567511845453775740324639916701968510690284519841040984919738719853872608466464972584100932064014463286435383822152136632698430565257146272398547597519496124468858280267424603670547
private def inv178 : ℕ := 13699245817105781229140224803397492192805658849883454264395161778154338694771862963609587743409206090950569019893544593689796668797616715512048234103104364039551577220921667312295037100263944028605090267187969637697381961980491338636088748083968475539885708266101323994975868306075891197427713910589638708254865459063767875506315277740368162950934956330178547406316165167161675624968327808119451351354930568109859690064484505080782103068461613842249649486093677989467234763252278821881988623138619839796998910044335947943960493924883877396482288890784188524487149044394928928553764591784
private def m178_1 : ℕ := eval% (maskRows 178 perm178 56 1)
private def m178_57 : ℕ := eval% (maskRows 178 perm178 56 57)
private def m178_113 : ℕ := eval% (maskRows 178 perm178 56 113)
private def m178_169 : ℕ := eval% (maskRows 178 perm178 9 169)

-- The 205-row witness supplies 8624 labels, enough through 234.
private def perm205 : ℕ := 32612605758550662122284522470108554854053917627862214940818789165850999603239611046570691620248376491207252630431952790849125917325208430280348626571419880510903429939995023638754249008176161971931493079600356399316689901531714498533453087098121172676762581730070668818670147076492303697236959036291683292091075353212328672950556368571652891749161260450056732979382208388460504903920632960163783278030262266170841242954423402465354691274974057425574779401470748845064171463792842711327037708124863405766913104010796242754902648161497873300253053733237177379503103158262180189317130477887076254946052230360813588606713245752370903728037459094554899966857629185250583398804951139
private def inv205 : ℕ := 45558936447360976553796844386493414605319250125558727871198963130496805421419460107881008397195289149481883296684994955362271532399929998400462820919215670437345893492651709393562851265642386276480117883758962604348669914653883213613066310210930889937728244747688381393212763291617788949157406463595324948085008394700425089793934409702125660264332320896116304251261873075050426396651678984915515811020165897058694032423393642693314576401013547165578311541194778411961146873490870188468008193252373235326234481275103032223198489421599360546963446184965276105548968981641856179446705457639970428699135951684178923282622772143305018637864098498202380962362078973595144919478974498
private def m205_1 : ℕ := eval% (maskRows 205 perm205 56 1)
private def m205_57 : ℕ := eval% (maskRows 205 perm205 56 57)
private def m205_113 : ℕ := eval% (maskRows 205 perm205 56 113)
private def m205_169 : ℕ := eval% (maskRows 205 perm205 36 169)

-- The 235-row witness supplies 11188 labels, enough through 267.
private def perm235 : ℕ := 1121894303522398480623234136757582040892615121336824237770810410033293645610558351830337565317492815280871628339210935974896412494862140343573111843109323924155593504968696166421643810599851555593850170018962752647953272403252167236097306261164601454481365850182379521558333386420360091421932063064139884557515991799487944442765923050340451648046425965356341653376600531837782823875742134097812921831808900128548104028886193095328123687280790159245248654670248477773192000610113249362330358927459473858063455094505007511071204293190450998812700430220991280054676791605321918379745360549558510795515410491087021364179784787520441214624989539989397057412471155269903619666624774229222248085670641410697541124570911607389977326251447670099542532306821484314043918780137069615378613
private def inv235 : ℕ := 930035896352252747158364098437755531059209295402814316061659190048784190290580312773436979250369224022029208883590045253051588470295681132440762910032136583794546619946880588126597335589930594549167764674744230943567987704348560899305744332798995252532848066455279983282310956418640069060815612480922553640682019880830572301031110631361948162811478716953016561143408560162693780846974837128362534545844454702148948319638737600686615883669474439307212028009911800047799150065187222850112951082687406733481016859529557404380591855180585896016790949695512967825492455282366110013537594687720309602007278015776515530493786624832976610454048417461859936198099817232649228915217382741429839549884350588012439257026453652468560789583898039161485050667474474079763282797163008416116901
private def m235_1 : ℕ := eval% (maskRows 235 perm235 56 1)
private def m235_57 : ℕ := eval% (maskRows 235 perm235 56 57)
private def m235_113 : ℕ := eval% (maskRows 235 perm235 56 113)
private def m235_169 : ℕ := eval% (maskRows 235 perm235 56 169)
private def m235_225 : ℕ := eval% (maskRows 235 perm235 10 225)

-- The 268-row witness supplies 14340 labels, enough through 303.
private def perm268 : ℕ := 5473032657524968200468576815304410499879180146783502796438201396051550782401016466320953692450861407800643346732128926675760847042880923209017535456056562809360224724126636991320193492060578512664403580833987845339549058577371724968205651086964310972553803150151987189938522743980862417724831844005074660279364769682049244502135335983949452175825442105920289735062977403398279323870892475431308737551171690046974915448788242099706671378853160392414961541677239309836783412984432694975939639389323178131691870419039011093794217866806199145773764231377116854357370715861913556264079288848165127117501571409751646544303100034963569363807813965638091331523581002239114890791039325623415906596545784630340905004735005433230759853201793088040084802360945545948233295639009001393374035373854876249642511327242320132628191953034609713339788260488688817967775171194400367207258093818439606352118
private def inv268 : ℕ := 10806810849472018689558194227119256469453644864701317987536469983618701209932573796209527165560514652749331926523351077067219139217232359276787748851306314992255081465859495245614967827967191524757150649400147342011830620185392840307120174013010519672664732702529622320672865131207380363533113398301304306517846354662763589894417185222532915514087439709267132582498758579226803898052538545424405116181118921844516761249067001264823137197301739962095168639991729715922440164931325485551909004307060988581684935345421591614551996938526989972329622321964784056077746772264228250319369191693231118100704715977744939743020711061881012964016925073916739912219424569656820536996202878769777097293878947402257115374379954228512440395695484255401397415362701422551973274926342446928811904660355519248176912899852929952342301963562240034982370482398916926686249163640021114421976216538370328072354
private def m268_1 : ℕ := eval% (maskRows 268 perm268 56 1)
private def m268_57 : ℕ := eval% (maskRows 268 perm268 56 57)
private def m268_113 : ℕ := eval% (maskRows 268 perm268 56 113)
private def m268_169 : ℕ := eval% (maskRows 268 perm268 56 169)
private def m268_225 : ℕ := eval% (maskRows 268 perm268 43 225)

-- The 304-row witness supplies 18275 labels, enough through 343.
private def perm304 : ℕ := 3358802240607427224693859258441404939098899723179207986347822540743160013779255306375556937632727498822998640901171570036135268127790463013125834385437338391180733083917972131261662627151468112679190704428995092568949639855746451861684564133605687368022959455570564025780923280314433888741870412352466182735922910717078868516605439229666669095491110972834365934431502861481900349719561384859809278174120575073701614860674980918517697011341196234050689491862830760778770992058493296204988513109329962792904459105104316197738870990960196377589767998667804353425611407312381704102772342454759341281049148349330815708218105164183058373765680033590127123474258476589016630411663365554541076440704828627625093410506504321018191896818634666319303705700523836384206108756116032999730030819393847824390700584590332278877011237711252934318495935921324922493520801193316618168875689800855154065656781733409009432205055424688267329003089983365636042569885808592373133579529767536570384408309203275260965599809733198065
private def inv304 : ℕ := 2992503296655895698416890722702547072729217006254560638936736726093317552225504048789603884296550071961693609555945682283618875306695557928088519651279479726518765751394585715026101713898356947821178721450438220344805393275612783219751049307083255859275708471673528428329557124485537752477235355073131434900097609502496548666620646004616949961258250048604558260788391088790952446607281673562306643288872486225737268081589451251564410251954131412088171205708525151793159706945692881146261178653844026863842903454558530646412593326661296975470662945796700859744951308430287748666889667216531509586080394457934843782551673719298639022270157008655193534987361364639098858095416084386747932747686586121542655224443175910195478105341084215965524318097728464504672727986761189045507959179745751105152406627396040810081558978331831092529290819748437079936334327204432369952129327277759623655467858593014811178579471962677725824170580084825778809821053124646045578523471121244451867607695605639564458163693551108230
private def m304_1 : ℕ := eval% (maskRows 304 perm304 56 1)
private def m304_57 : ℕ := eval% (maskRows 304 perm304 56 57)
private def m304_113 : ℕ := eval% (maskRows 304 perm304 56 113)
private def m304_169 : ℕ := eval% (maskRows 304 perm304 56 169)
private def m304_225 : ℕ := eval% (maskRows 304 perm304 56 225)
private def m304_281 : ℕ := eval% (maskRows 304 perm304 23 281)

-- The 344-row witness supplies 23083 labels, enough through 385.
private def perm344 : ℕ := 6301788832918346640058065387288459413357085097123153954178589839912681379825265962646830654053540915243369229422065924006857666557172457877908954078538691840896221828792209961007306739660193796070490914946392306608463177850208946147023401354269628017657991343432854539124866683826851429459801399940020002099234684148285830320002796630900283166478795603643152107616449958110247395105912094314970160749402289578699790789453273903046015861133504042771457830229178296915592147822395653048546034381982080490914229592084076813620500778401883824396337570680852436245791352762317027356720101919934234767167116636731151588009850062588690313444635728343143734967062362124773873742644062251937859202628775411733098883575678753227027784449138480468908909843115819473051042493212505353110702536253887522650465293258701096073338426420530004170359463758458581486893753655023104194688660391125332548951516677495357432324222449062230077890189817163491229401570169698745887927102362441745546687517822360787334025270110455541848734616837400475031456951770118579455517000707693611319352813288662199072637716495067630049297516959910244285064040922686928761092
private def inv344 : ℕ := 18589616869378877604871202282339632770327907979769006175406858238436134140674805753245222827880006857017955378696113791957188324800929179973829639596886428588834021069880635751180247369589677950539005137996734561403350553865718548973111151728713435646420902113188805032388902618922623543765184860713532645695861991413493174727735391232250175187513546925622799513209619415660193448309110619834592897683400944160852148367960192362375154080914691990545614554621571857190129219031144730809507416333537869018473095446620646823778582376994732517868371075717995155648708011544767609584791895944698116609349052262176018967584672371153099616768697045219951189706522766288800862607013388749704728514838951305028746420284570479515877190733768279185405484409008481780232173499760953721380164588310413687897018307150985573629739692860283966555755202664602908275745603249225354619181208301317001830824086187735728492921296601116161661950325271766875588163608355159518259258286168078597192917487162566371339270963461366307188955646409766537723003656840224480371615351969627135063119520710355125036942077791573076714786245053323491274686137784670443993181
private def m344_1 : ℕ := eval% (maskRows 344 perm344 56 1)
private def m344_57 : ℕ := eval% (maskRows 344 perm344 56 57)
private def m344_113 : ℕ := eval% (maskRows 344 perm344 56 113)
private def m344_169 : ℕ := eval% (maskRows 344 perm344 56 169)
private def m344_225 : ℕ := eval% (maskRows 344 perm344 56 225)
private def m344_281 : ℕ := eval% (maskRows 344 perm344 56 281)
private def m344_337 : ℕ := eval% (maskRows 344 perm344 7 337)

-- The 386-row witness supplies 28803 labels, enough through 431.
private def perm386 : ℕ := 48805731471836265360436221787101433741629226194365220832235015639507786234065705345864272280356523833817226791372148640139167910844560578723898518979179718404137221367798468524373650370502262927116212244775611987882605603534688240611189705549821852688091522795512802987432467618227591592903610683513001739168491933678116585042640245117265935551082744031269684306367466775492888414376251331347545193126718571700516285758013003203710307720243761516158984768465482653494055545114626790044571940397597270693062790352417594808382344663170511260568840404087800361511654696562406962619003712826096313084024157428013697545526185651166719463847207019040880299826437003895292287869512782887887496310234391458179817482750755037706078718037942977333022519196938824743744707490884359417505649350059125828284717711663533065502357720580054280319398054606229789826811249735430705331597228609290793970121728497312136107951206184687521544094799999438306543877788196332886083734605828976916823336555821248617560842905176177404813789122959854466994498309555424924928151316059246201464990768832997656426288084253580321882173569037243140229548762346238755670433961102240182821663740044397158312286471570251225334482136012585916532607268425546137272415026632924555265351732768050409710343490764173577
private def inv386 : ℕ := 159525476238502291579216710451775554253018976219057497087721608692120397433469748378269055712443332575010116833938275691497627394995910810270356614570935626370306767422950726465591546769917770743870660694394813943784227052191537818454618168161361594474475629330866705526999184352033447140216424552951365040851300150067052692463275075492400237073199520053570011439193778794867480498573391239781742258612531840268619900446847589581891313426157716417180954614258624874426850815767118899301607559509245531601944159806283771563578708857587837363602094841035263445618040331879449250557268376232107640694694031883417246639424196709444919275911006702875705037601561367291285428809131645142100745890503367104089164231733326170313670204125219166472792612491348703734814490481424925795270789036276212983401884506640309114165456014479168667674530798291852670538879937416335865450815280455102499007940986571414377874960455704192274025630329127828326186759664786154002478271655717997924876551430532673511900040881399277196048644152582965920678739911530255843249179915135467734768050465490535717997406786674199670001058565615157832029685722058677253677274256483787802744444674898536220671470918495330766632603685565194838731331804382929047178997429722193211245722538785580940567178719804459351
private def m386_1 : ℕ := eval% (maskRows 386 perm386 56 1)
private def m386_57 : ℕ := eval% (maskRows 386 perm386 56 57)
private def m386_113 : ℕ := eval% (maskRows 386 perm386 56 113)
private def m386_169 : ℕ := eval% (maskRows 386 perm386 56 169)
private def m386_225 : ℕ := eval% (maskRows 386 perm386 56 225)
private def m386_281 : ℕ := eval% (maskRows 386 perm386 56 281)
private def m386_337 : ℕ := eval% (maskRows 386 perm386 49 337)

-- The 432-row witness supplies 35781 labels, enough through 481.
private def perm432 : ℕ := 17543849763500599444305813868571501345981497257211905454500341048160401163716076972564654174979617647423158943183963583864898332260804972213074280469939032759717657997342861165733046654145052913418444196306317702833571161561082159747138088092424078044487732439227110480024764694947857012798173195817139502237261646475031692538566989339021500968184580533624159782979585728737539272882767304418820667736923955377190351987492237254428846883340403302727445061637454251143378039397231381826179955386505511894939773143551392197401550055575902550042903355260460796556901369986657902408820120367567006743886754659195417654441012077841052896018964602733066966226389545382088411675107972529425045590074578381485179977678488738213173262069297392193888299856781591084875757940074501511933359627021423058206275688465232356849752989104203671149123166842708369234096477803335531017997189142501566514557965823977341591794478269531972532886042247900343741952627513770172740114685997472440936754737509510210134912631451905473784922439526900689188866230417188081115745323424071108511894081169552868135028553022818112471958021157555725204494449032346887137469557462843920854493741619556170102826317274558569235301782653398839583002378539925791383771447298183406737642501705969768318606980626216870140879244486425114202576333944577672706904234769408198112334800992925986815913292762545279117145153339117577565585532513904705404891886767551621928321181
private def inv432 : ℕ := 10998505348693882002383750807347847358843155218701068376184941870333813779491040818946390468424906361528486385729645247366412796875208218297664844835275917910118966834728367651600311682794829555776005192217047718294130430420958480124576446231072504247573204240656134125025584866352855783563511564336666766508669963383324675699162071011795977577964750979885558121983842251383892762624712304911206032726734319110558806727780589381548603209691949327746179036771255585445186967965373726016076988505882554218406006232875404581246019241386759642001075694581463157938852086632846212512733066387470492069987400600213561898838208692087420404537467109888376188148990574486687722088438355270397846915099918746416120454010288656115278881634724562616439343289680223205396475005886774010151497362267945378828011998102088278565972471637622672667271369581978917891995064610658670170771673517619710956319815741780010435010277376134726109831989821842394129742476087723927889355417934630512797053172670826785585611853221683178073548771001759432263396201088466711899960168440108851970989938262118567374195630763251234745093748615382356307456516451784475010400863470435817943051936573668292830665822494222799188232163777785012436401193280423080329456727232540427580806436544913449930289731873853627331018461208469795970617339933451452496377626463431648936890992894812297053334086211161230800418036591359649074564937495932711256764083997662500941234598
private def m432_1 : ℕ := eval% (maskRows 432 perm432 56 1)
private def m432_57 : ℕ := eval% (maskRows 432 perm432 56 57)
private def m432_113 : ℕ := eval% (maskRows 432 perm432 56 113)
private def m432_169 : ℕ := eval% (maskRows 432 perm432 56 169)
private def m432_225 : ℕ := eval% (maskRows 432 perm432 56 225)
private def m432_281 : ℕ := eval% (maskRows 432 perm432 56 281)
private def m432_337 : ℕ := eval% (maskRows 432 perm432 56 337)
private def m432_393 : ℕ := eval% (maskRows 432 perm432 39 393)

-- The 482-row witness supplies 44080 labels, enough through 534.
private def perm482 : ℕ := 210223279376939086685431560776562783706586909280683464939417110921474415100873919902464429318092303343226230613140177643426584403539853864595945200881450303709379486146291005055457931348534303082143382617982600411897108773717991306432052003002283040989193270573396018849310542590601912994089709908941653709173631937857245561367028726007400066832274034530773760861454805495314605217993838908506172726809880146063879966218107222654779648964162935642643495232652237184553308249669530635276021047628330090744936996164685428756032569982725023588376099789635680850894780688734554567184735536373060919591032205254970046056023802814748291545782699839030707652920231848720313860948708569259682170908492416079359049291769814350742780629816338132836477723101075969620900900711638033755188058982281247825794019990220045673719310970687623386890492815589207857408888345399973170770570023547160076916554680823027651527300940589540527819621287495952737909906395386035384020208126957594533653103922227153336119748087211650772685590633875764790129571850410937113798381473939485727118990747460953461751528788527574823670712073658644450055283208551979722009879483183106536973221630709480784083478069174681555992068129706337341449842257068372019935966263086919617762963838844831494171875987266273022552381081667047663000059226833807007666849138898484094175619687758157804823616781635408341906341786096462965520280491079580353291663725273556618846038826170745782092419694667716129633265568626929423553538708737565595197199035420058808414408928034704861393981404136049166895184613951997605547013105253219583687163379744
private def inv482 : ℕ := 67518362681163403083325721015888993901559893895803627741336037481281564938060670491028376965154572571921380706222583049417339303947704281849906088020048663415103484180220602689708354806570828759757055906762034088838605806611278427006726804730913421101859555794490563391320997213962251491652277698673730226689947279604898313852718288009731193699413098096147382293670873873532907078232442531526054911936128238276388497572870277058786765053596390792282408531041842454097035638572957833073574627558411919878158082019004321571170141992241809604365575795725665249017150098651416317280595001374665741817163623481359685436995777322243820410763771383971259945610823410890496262926796589586092240735222675794485190652040502430870054876387112871935270568274984060231069843284143744997301681538046475848572729824087806050673934187759825984148037661032597761851953347603954764408377930925881115398058268509866213301524394776088715769217349924856172574625087222905989966810693619394511934232152152759246387743315658980659105412570912595644375338108473173024588714482481874956213467193049132734447025405797021759472687250502604688026645601030144006605425323300580593065220889606526186144359123730200816178050704734925197511763203918272580712416815303501535604105789785407491774376250790563057412644947609550385696671784037552800309668548108572977224272612769400854031169643225191754531478643645466865496808858429541570133915537647328658798416809278419297424738177137635488856659015994463306220865698418651079740503200832930168745177104062049838364216299554349160884005975818694501618020094432139101149587454290
private def m482_1 : ℕ := eval% (maskRows 482 perm482 56 1)
private def m482_57 : ℕ := eval% (maskRows 482 perm482 56 57)
private def m482_113 : ℕ := eval% (maskRows 482 perm482 56 113)
private def m482_169 : ℕ := eval% (maskRows 482 perm482 56 169)
private def m482_225 : ℕ := eval% (maskRows 482 perm482 56 225)
private def m482_281 : ℕ := eval% (maskRows 482 perm482 56 281)
private def m482_337 : ℕ := eval% (maskRows 482 perm482 56 337)
private def m482_393 : ℕ := eval% (maskRows 482 perm482 56 393)
private def m482_449 : ℕ := eval% (maskRows 482 perm482 33 449)

-- The 535-row witness supplies 53940 labels, enough through 591.
private def perm535 : ℕ := 321771672346417104062810483006099644043533268931885245435472385005943898802224424002431745524954135993866480163963314234064534638908099821962948645463353893406284526649852332354791590795721029687190525216648958258162158572351829701522498045122228659165553643002172751624508726648089920134193029489214507093325663440255035531527385303741430830149975230507211818358734403649450356627044862623854098348224211590866241249756723293807040548760329163406286428142551957292450166348886331352668841794249104425951510911728965364869084992478734555210983156190352646209411951012763387897076668585623542436102561313384306825567020658620591913260143646888262717917697982443028832811400749407126865293868193241187155914923067384018560522766809660082612011136454616500375599623995252842406622666431758486790520525130145509239025176774285390863390586443241584561159927477251758864071242904533078113830480861087800093732455420021802098329720049983152034147235731570708367589592058967571912117893766240476339858433081204626812135524195094627349062535405698674112012941888011288905907532605536886616933773849369070895228983727648960259764461880235451498484874724165805568160653900543577015706385198338666082000728555332701404001747196467127757081773833999554097012117953999166368141256691503818329775858279527257474209461437003971932588690949694105398541731864249967589955859729696956099763639148241352353102803522021238950062902679991370055940686600315883563132010265488490500604016948116868106781349539321755722053503069954000660177965306346041302627433620595393188335060452054020801234065175217043652417923856827582836066620208828834308034578560086845510216225672462932360618050100275334045117188577182013693538199433500708142971993324660676063915413568233909272267886092729660505182712
private def inv535 : ℕ := 6816163794512205504803261688236438502382910065302285988877918571353520433719237138730999162595837826008078723456418313770122947332643835265840800459906029836678367346311248188097450657766139675570862828075081903965228709129501751557907137395954248546910925619659026615788909130928442507298307377929444795589941839813951005265008317752193939472103832098985892381957109072618130240598685157749078434387900034000192632789541735712901620574139975061524610156540429007986158252132772868895147044794295587554806010722752878420496425801028892377963410867782008291497111451014528825731233788556227720425485505441861296382161904710473621127065543369445870822052282164479527695310727090586950724046207618112600777579417352508306173361724761544789573990551383083220012201620813257774103383263204546254327046313629916583821385880988804890031325605861472271839581764233252751913539725633385632321455548264518271839239853789575499103467424367768710673130576286920120051068532376843924688007057426986084061668847000504715843680434373714910068317916897126550592671639074249976010413826762173385062094782883808168862881473093063531981338482971636172689020124763432712612818393451557358848187921375915803122510727028866112670244424441444804842582477366730576869606931032613520115779768802718521572621176815213194349445362516835484293998240593174628511435092060923305165298953036031382126284500853385742623070294977948224755504441737794803938887908805676757297656028209882862514710967613418976770215339351074321614301571898705613299273536446867258013892235401980495606249974902936099177949691884575729231366732254835346429435971292139378521016895666798655864499013254789169961702539617495770796281045285842986429150902979249272706477718070059792203618709433121201614303385759433577535957355
private def m535_1 : ℕ := eval% (maskRows 535 perm535 56 1)
private def m535_57 : ℕ := eval% (maskRows 535 perm535 56 57)
private def m535_113 : ℕ := eval% (maskRows 535 perm535 56 113)
private def m535_169 : ℕ := eval% (maskRows 535 perm535 56 169)
private def m535_225 : ℕ := eval% (maskRows 535 perm535 56 225)
private def m535_281 : ℕ := eval% (maskRows 535 perm535 56 281)
private def m535_337 : ℕ := eval% (maskRows 535 perm535 56 337)
private def m535_393 : ℕ := eval% (maskRows 535 perm535 56 393)
private def m535_449 : ℕ := eval% (maskRows 535 perm535 56 449)
private def m535_505 : ℕ := eval% (maskRows 535 perm535 30 505)

-- The 592-row witness supplies 65349 labels, enough through 651.
private def perm592 : ℕ := 714403923691108727032439750525988815472610477649383998855603302983417802714807245788180805418590317732407926548058608300546133378857900131820535010825076801112061006746276630610767555480860994857780045192716950895235292034967619528123658842693469665568498501149116088846053343122497875933285562756796725132583095891648136025918386278951720464773924606141939386379067814358074012461642253888467644954692926471249995896208903628167781693606083003785835079665683203977883857183458187677847078725144143729598579524357321920847360628364128968202470080869005115299142299989542056633336318324842403959820588949984780752034060090678701493725607880613028457398151976033332164690947360972487571305399685877659952187242020803397016419446002765225486252416190621136558119254147087235507588600507528736045408445704046171378035437620776890431030068676544775607232260353767339332702392512805193284824619317119415002669851145304224400333592995774503767180260953160478962989194369755567411750650357951840787311930433454588201481315339540651916456943954631347902643270274459694265593010161884776721659807375637731757828617262246430859874891976959938952820243818968344911057015879041521523355442476392594764544995254568419860050227508341053938477164762428773180508522041813084343731483271201898025653690221726640100905192241506107217086788294216604933571132902591897163705221661640905411381993624477407372118410002391369096596392017983796551587626707053001400668252665637077388540446341549172247943090205013234885762103112903277688293704751894508541765395488339129410455018971423120173221948279693972433566419745828869886023730598670818284429701156402157697954567579214213036661749494367409544357761827973547590078202823726398026750373943044329404547401589993311522747562949338224820898867588002918617752081680167637157976852125435577764827798473453859010341791877929544002664093936100760206340930264533169265956972103062924190587032314307003424319161504992942234346701255055840
private def inv592 : ℕ := 716058117504108663828861745850661932725019867591916650473309441729085751206165628745469264656319980770229357137558109226783384209406452313246222919393712831351735815320435157052130972427470169349979076058670162679565191517000075880454851581956284586713348291597026873533369274298535686387412787637162812211064853324092282306577338291116889595447478870213277269632436009168486795699598645837705939201068320045009957899324017038947360932858240433350639216309303947469968413140782903498348543489348349405900521509201840343798599204418891591528849006604588189894163698699667666548875745530303007187894732597228326945297057638149403778369484487985451877391575389451737023280712761959457353853591205635311250075472851182741767391678499190851916628644216150450374450554678091963079204095426301074689506902856741978538727706559243065135874048783514658530927099465902909018091485446696601184433768293422143087524813322325847785099014638172639753126338839703858972733127434125877313116582591420008277968451085229017758848919715437217575560002838067818709410986372017082261123400143519636644048416605453980219738665086521025052727515546869502304393820815429183733382548634608819541235323607427732360503335334418288607151600160483484197235177359800910572017164513231948795242427064127437203852135088644474416050265333758944285742636030547356595262303547988364291180727058805655164874984122652009094210015941128319758949912650541366306832638318726054773112138731555250363620938506865511526135951210212165340153217015801180440650943165024029471090608050569264589265159504912876234877191895080915409714096133968124872465377138147456750079479780416298722780034064714111773313586721400174552875475095264286371549184524764302717108937361412100129829604149087990159259020688815843197300606765723663387742289111005743359585991434115827655659377855232508207903026055593638145650235851514515209533614920150188739551633879669724154683554744260929870846145404414386083798853031067878
private def m592_1 : ℕ := eval% (maskRows 592 perm592 56 1)
private def m592_57 : ℕ := eval% (maskRows 592 perm592 56 57)
private def m592_113 : ℕ := eval% (maskRows 592 perm592 56 113)
private def m592_169 : ℕ := eval% (maskRows 592 perm592 56 169)
private def m592_225 : ℕ := eval% (maskRows 592 perm592 56 225)
private def m592_281 : ℕ := eval% (maskRows 592 perm592 56 281)
private def m592_337 : ℕ := eval% (maskRows 592 perm592 56 337)
private def m592_393 : ℕ := eval% (maskRows 592 perm592 56 393)
private def m592_449 : ℕ := eval% (maskRows 592 perm592 56 449)
private def m592_505 : ℕ := eval% (maskRows 592 perm592 56 505)
private def m592_561 : ℕ := eval% (maskRows 592 perm592 31 561)

-- The 652-row witness supplies 78730 labels, enough through 715.
private def perm652 : ℕ := 18593955140042737436188519367707067737411832083216444707259576105841938832033072530255693162009340221517389120595435782100450472367643223657216759469730623949064116548838486660702774832560321634693402290827667319114530841114217007651503786669968615491697545443610177178546480542948909687210768837400446458906043236145617413485481382218123628134040513503105124618110388616386921652286094637971839849991796507289987285301832961230498147833055988622152023535538273800171534720683521116766668115382303688275001577686882940924991511720728550370365191540973210324343154864611530166268691535356280332588997738236157779969058568002579175987485529558536495554951275369641476870211550024370021967278761499480492377153141523480318823289508511737027186877536439105376609593881430464087346153358246733960864321184235276166627065178571410979169748758954515077932057739651944957618234711945257811465495267199541389933445160058396696679169316468806065233390739347672864721685080059054539918400341242098644922866374928482798438670744347185553426157442528441190476271382692538440738206953394685792085553890994769362691747811812024149556744843187695334774714191108104801912105436225128696095628763499097678939105846705702502624066822714795447397819012300111938657246275188611669064855691766925733969285001821653073385299751605600159266959603064405429619025961481002440293927223642731544678107223412952445339343997165127582631034559323611606840016902276100926814803048247996352867030343057035905233771284486458745622623752701742979383952098918922589278178709228056458635576434686129378024294841383147306818291775052534701226553373824110013442508540681013868022580216130143534732007569941861404605508499536901686253246948003791501292106758850724910013165824890420198129501759941112207925167927640054230080924791113230093746971884906722368366993155075014222087594897428287762871013869085191359270333014992667002171577495395317767919130091885110227998930618516008124768275603924890975881309127382539725403448266930887707985622764616717461354703233939838209621157984637430698467461739629416190344588016659288569467849722162666648692600050021590555056459562625258739540147557022034520
private def inv652 : ℕ := 22482027063560979696943414469961325756828038958895710130284314781010010477819314030794846553940774027147397782130127391177456393996708611258206843572169729447163295824827538880305995290898406236880106825620055604418589044886922972879435506910065882061520545177124887884033914475272644720092574083799356299594855524664464957605277694181339171352471008621610263469102688944425906996360959120811158498803908723757330763472740737562919761014530898940005949506796169032718496388951201456892936562863295492273647924412922482083916432381764214554576846617881152957791136272038692713162529537128511482329344598793555069146652975268174884239033858460778516654914167776312645270161141679243233547802256030266461234294535850579089942811337678711936759686952454517079771168591627113259090680832947321079500641482199556810783610020427050132713501106001634706367575070818565509178121685361646793355646397075414733439286001125370925333731858848354541183605348961327845793278914431473230132730499298601253168604779323123896688180106946234848102150650167244975417860360746561608244613457193882923721253984267845357991986916360361103844055860443245187224777799196447891172655049896671574496466744404919048260674356726946048629388164148560054099653229565333961997113442424311069563411579695823462926992141342803308389182378497879940281088476186682681241676774901664177040159083734594303924008420868728825591333357010144711271086361342373809074028191723142524945052626862351249372241975693970637433370079333583427585598746957204752998829208801137822900665140805651619517737836633519132346688348412111406809426857402411669545341247814773835975152662379935200488101008250861883084439296647472461130037090276665292278354527104351296220577782154202490309427315933806675042057532006531889082585615973833096157778486613008629906889311236026234476949153223895501449100336428153519468812512889450545735515193721277418245154464308227927734805803359582118928409653266310448131891153248904188123087245482059787050008846023833977089198112596764433109228234067148892806900816282340676694749521050819971434967447458926329897688782574364320230629569693500044214492552480492883379398379510663516
private def m652_1 : ℕ := eval% (maskRows 652 perm652 56 1)
private def m652_57 : ℕ := eval% (maskRows 652 perm652 56 57)
private def m652_113 : ℕ := eval% (maskRows 652 perm652 56 113)
private def m652_169 : ℕ := eval% (maskRows 652 perm652 56 169)
private def m652_225 : ℕ := eval% (maskRows 652 perm652 56 225)
private def m652_281 : ℕ := eval% (maskRows 652 perm652 56 281)
private def m652_337 : ℕ := eval% (maskRows 652 perm652 56 337)
private def m652_393 : ℕ := eval% (maskRows 652 perm652 56 393)
private def m652_449 : ℕ := eval% (maskRows 652 perm652 56 449)
private def m652_505 : ℕ := eval% (maskRows 652 perm652 56 505)
private def m652_561 : ℕ := eval% (maskRows 652 perm652 56 561)
private def m652_617 : ℕ := eval% (maskRows 652 perm652 35 617)

-- The 716-row witness supplies 94326 labels, enough through 783.
private def perm716 : ℕ := 1384410699422759606381027406951276482128480788377506541575847375254145439856691346589919324879491421428757163386862574282327660206447616719732612864009286757414205032334160753272314964483964577605250220873821077756628896581485730706629476984507930336164481263050326057521098868638412481770359590218185654845125586435064268488226835214364154625700282427537260951052633267954194112445517923261911760638415712316067098766240981637763947338053123077729486865451673102471673190766473568304483781890271905645984303568886838707899632874213425832545917787115562962802134892049619916149555110161469838914931155859573949629506213433190925307959747159381601232376967605953974375460085718014205429985208083087083618957405589414928673445322739071456328320528334110188039480516712434208293636883093337867531024216253836135176224311204560709324109329691632148162798098087722549843121696350213742318058171743420367204474721379238305957953822170284336352215922595557155873481433849882812839473303354035009220089682135609163216111069147473280333694218967740288893922038847717236411431590632622794367147947689665600604750265499436666571442817623819601702849622397018112303989157471111113174283204910768297128907322843099061205494044409873712975296283206826111100285096363232381207402587537415529426276626104456320267821176004932669816748528944739778163219979100835241110748424922914864707169986649946859803228094654762174056301549639829146366900385937884547867293404211643776617029211205218356541425794856483915444835407992282515643763168490380983978718063506538944424202079939646133800294012396033579496674447098411592085574310772957233338600063562243807521911673173299502671636430374253441371540974807482692691510667215944792112023603364729142763652827462717722091967524837612336809343578586512419222428268568590989270443596255619682098175190125707089969469801102836595400151388670919201230198665326187530828103047919534305679500847044291456328466172465618665108919075717426192191638306590660881645045788741248835151810953277282219421035955985948689236324113181294339409970105407368002518250297980167192261934029578589662396869746071027670756445148615669311142156933164848849651552509381621650434586271451075338054734576051417244637502912297963466814037309960065209045087097973572517858265125718964893736108228388299876975722333471227970713994562771740594943889397493048073085505086632152
private def inv716 : ℕ := 1409024052011726025150715002392334625949623194934524007952247501179874501448784445145191560955120062382887454739234550925740576210708956464766939194962502240157489984381759109275526129989961402577628116782353906570869740861219577337727064589509112145121733447453150409574589982419532854190779894135080389684420870516151472367640659678665148865874308724159955864356272301422468108239141857934201292844289571330712638401616642536906402059900774546231448475538330837347813040607131400608905955709568073074595542044835651952319437501110373149959428949148884979841156915530246966645245368055319314114687843331212162876491303133171817089331436695349358497503016908450466587088161002643632584411444211333405680786578733018342427837558725485001077772182394941857257981983855114568261456224822697510887562278829114764063074482984547365533613661505956673167400042128395727875926786194744707749667761014329485759452342029626811611108645437320788613350754491731614240173099149373160753026535229390566336642837300164345159324669031322471265037420073322962929586677082478800866502691228195264768287286586832409855536189060906292419399874869411843349278007301563179492741603267673289977729671291367884775990017576879375053411271980671213840412062055568394960949687677832934794319308275513790243041361329417032472609310949476210201769109720462326504683015054043557682373620577204707924755786219573325100552636529178681062629183849985976234746016542654180202168423330505013916640096041223190618221651923633236055960409328448449939630971692539262784618893300249110351532027899743080142956992367407240153073444835688025794956069036884165996300313826784449003587560192182689050098155537059701565418503801759146237104507911088397407380789800952201214911834469639370182084551372145505647978010255990076623834793786071310863937162975340835149075922319151137713245047432755060720415156621968576934850779289560638934879025940265680094587946058741490813622549659848631919753387839236836709700166180367540983285379193524774961348268702630323642201570468431304889550470546766886529757887275543446371933286906076078684210726900250700632488303891115826027048724368143460051509151967176809447332836617554951318889377893766305240006970031294432165039625515951658495466970310375641057194619092840530269114286121516302791102272226561643956113833021675840052373723983321986437910553951631605687387371718738
private def m716_1 : ℕ := eval% (maskRows 716 perm716 56 1)
private def m716_57 : ℕ := eval% (maskRows 716 perm716 56 57)
private def m716_113 : ℕ := eval% (maskRows 716 perm716 56 113)
private def m716_169 : ℕ := eval% (maskRows 716 perm716 56 169)
private def m716_225 : ℕ := eval% (maskRows 716 perm716 56 225)
private def m716_281 : ℕ := eval% (maskRows 716 perm716 56 281)
private def m716_337 : ℕ := eval% (maskRows 716 perm716 56 337)
private def m716_393 : ℕ := eval% (maskRows 716 perm716 56 393)
private def m716_449 : ℕ := eval% (maskRows 716 perm716 56 449)
private def m716_505 : ℕ := eval% (maskRows 716 perm716 56 505)
private def m716_561 : ℕ := eval% (maskRows 716 perm716 56 561)
private def m716_617 : ℕ := eval% (maskRows 716 perm716 56 617)
private def m716_673 : ℕ := eval% (maskRows 716 perm716 43 673)

-- The 784-row witness supplies 112315 labels, enough through 855.
private def perm784 : ℕ := 1122667989211141075113811710036225515348447057174352166588796318657847922850890566695446037497068991268583771706700431943060990422340426644808988127874895021030520690244339663773512617398889807564247109721571344326704971044771946689744418078143104997867283606914845990003871253930847403995837085621163162755401859746607443353102857954084188571645702874948585774726348203230725501522549501689551345496159641232997626568156573414671817679241890998593999605164357963748644227904723273478214907192690467560497693783831555411765038737999356860311153942027437363680515668456124458695397578435852891578046945981020922019977354759661690150970555967709830677892027800353148767124790029945728705738230499263504344321778174573551436310768818845599582258479864248798210061949324519582355211085990928897716965267401949096146377449420277435612948940582865685053047761386663606050727995309410486018879186506381033484424512280369280536820055664354366915191559231416710501528016154901991594038717512788963096011048418927678953607280350902088544698064067620571069763906521658677287324032702548547495232287740467607207135980677061983532471224498579475313511123098242131209449113005103104268116074267508886988589905647776686579764307492815319566737860720432787983972642728636735384055841680488741338330118280932387707783124359267623009724126527643119546723533486410050204895613726328565482796953871140487577340538036487445752726323298454972374476033474420807308638662653627255037730275981996184652898838203165171200128924037361471374007552439190201901192741143318719137107671121748819147549902960768643278790961870670068322755207663514313401279764739174689129337151384249465068266737480780061122841269198863693531257561919233557488409304545213106008535842526562286502679849167559674903067500014119525455531098393273063142057867148269695254317947079637202898184290089584909258921696404512085347308844445833068937050335275124129196757973788431217534738044005593996394872815218838777956560435876580180109804335590300585143814814834024340159586104739811672943041380588270340038691144931542460267787443466310944409414232657853153378223808356117388633789660604943048701582168530938894225424862566475411349867928787919613131498225777337290892802643164146468279043784338657740054284670960824160580751701192031986742115526168207946256086654661911878444840583905793992520086692090133205037246957274652135908178606073795468994487586203982657573563903269948632603029350866268864443193823343298203240486965584283486434150191387549536508661072277112468788111537708797002917096524011509051021756118697278683482762312148939264795178
private def inv784 : ℕ := 455484496465145801582441675784134842014649299909940371801915154398630017716575178692625980649761708341855669836184499195534180988713219312884758415815487407226967181020071354204528418162213969117836054930442007390885335750387146113889515458519380144407254239591907512963948809819528019321757690813020278087413311344810095662108613623693760139347495539179136860738007963348138704132091374625938656755374322918537099126079894721176012213763726224978794056062982769969301909868514479754160078658941650536838386661978022426899412972723253857792786954686110660934391632095299752348033228518729292257091204635342489616453253647195871479009345888142113413656360299497335410071496571739983402149967166533781173639274233600708919077647803200171720325115828019518209051008899930108223160505567645330480837594808318323592116642530935583992700894198149396730825307100601284396970927735209150818477668253647945013814116397149677104245794528773916920748246443283451841839807446561473160351151694506290281828078489963138511295691612989519583891409635122998726043723736328651268596838667171697302804191401154303065278760551480873970003014246237025452435217076612434465859693543409645158208379716265816591624341411073729724127476812501481735229252375657295010358853182723663303998217614808060115869714266635643659756178064369286779353081996723478728501066819603796566667240558439818134824372290247395497461712708917701052613283044308291881621515370896849873528242292234828790333808114986473689907324598421893121838408722182381685435342106810013805863773636465545075919850965829394136175659559853652194335939518175856430837750483844186589414073220361491375654851258121716392322603318273214592715470916240028592570482219059263556506755405770914756526610685206873239644570502520522548798471843242380663481404252236469181756880083962337278881096531429782902279413257762838347509654423349233440648166116501553311779452381556713904196325443922851601687721068135018045522539044125376585765567891788554436803002889299861375857743144342354468714450504458493374568090355853681777425452816509021793844672973888173143858330469720654429987656921016671102552668567003982248091683948160098208239130617315602948283143659524826044393380895144278149541913758075252248109171812649070086637723918369942343869630318627950924737712490056539018736176596012291502328683893328180381776374837330269310870975037397335709737305129059406502326235828300769780806966994558987465643778377451670758464934238318826686246247847035568429762034596624378903771108624171980312300348318107242751301317966644368471949719585044197391256451362730309163760
private def m784_1 : ℕ := eval% (maskRows 784 perm784 56 1)
private def m784_57 : ℕ := eval% (maskRows 784 perm784 56 57)
private def m784_113 : ℕ := eval% (maskRows 784 perm784 56 113)
private def m784_169 : ℕ := eval% (maskRows 784 perm784 56 169)
private def m784_225 : ℕ := eval% (maskRows 784 perm784 56 225)
private def m784_281 : ℕ := eval% (maskRows 784 perm784 56 281)
private def m784_337 : ℕ := eval% (maskRows 784 perm784 56 337)
private def m784_393 : ℕ := eval% (maskRows 784 perm784 56 393)
private def m784_449 : ℕ := eval% (maskRows 784 perm784 56 449)
private def m784_505 : ℕ := eval% (maskRows 784 perm784 56 505)
private def m784_561 : ℕ := eval% (maskRows 784 perm784 56 561)
private def m784_617 : ℕ := eval% (maskRows 784 perm784 56 617)
private def m784_673 : ℕ := eval% (maskRows 784 perm784 56 673)
private def m784_729 : ℕ := eval% (maskRows 784 perm784 55 729)

-- The 856-row witness supplies 132999 labels, enough through 931.
private def perm856 : ℕ := 122667690466319867003921371157625789408280922608498059195327018527378535987570426467875286521933775957687411097757398784663218516130268805098169401468644349347802384000544539822799582855337976354385105771233918759441277802020614551588877666451944573600234843020644091685442681827514780282225665930906784797751924784440921978641832605104028926439337859652052610027836925340101878234230687141329281935241297747917359429023994322863586723525348443791492280220473253273607033688303191061673939072605543574883709777183178907515624311572105061078770516018115095185012086720852064694423333712377021351261463394802790038893610271570059105603192285893155524254236109946572554619607151122584597032701933465413412541837995489392157417103374822814888309265103040755531561023653546343129383935413511988002411415074483099962224223625309174461690941569232554827805268051604491471006281352701197065194294963222766273905651025659818542072555624929084942498440952238593880039817160784773254828446926162285823666113630654636232757270824927156827432128637988661079410711304276417070340867884070449234031058667372495156891261171763532163205032502207102296056850055533457760741860066313456978640673630517906276175106044962717261899421589827799239469110266941963261286583357517074231646564025439557012453768573334917589727677352841195842996888463867395707260174673357299453711172809607914560909010388617510209224836704007173247338569982053907953860781402481664861850157458109775736289919162147139644798773793215207380583323296988694873090474800627129310869561514122267474343212555462851465911181004435309910054048716926372611374254097817618228440841971511134271546683148471360021127355846393735836792412139517812388463292309601940009785591315150829821984316535419992189750807014536142854350080913244895861837099237688314445630085748092019088922810581490677434717505692093541769757280941152314271181768545617175582555324363276673494105534517959556807733138358938219243959641480716631884927077199372329564370387985759607901880824663349625672476288675814825354706420649299742880118331277009520004402685632612256651050896439423602343133194320866012310934524647267017349075015099654198925096417204491966254177755709718061746241098381190891754200242894967205999034069250391512483760471534488604422912235619623319309741488751113501165386008238247115415657818204244997122504763377840857975354700294037603199508256089719254236827485236816061590564902365173166134317131727409484125403540709291250097938845772985211466974871752678756814816028644435150115069005401461787983130368492189668383993465210314796991818612081795334402715330750593422343266469723380034325331571963268874943183675963675310190525734912892369833176119365382140293930691887577962803004966266225386521844081987622851215984684768088978614943571235422893032062677862967866000119866178712177691452809480
private def inv856 : ℕ := 70927911303353210190711513778886697657772560965162771897181689879664359823825734041521265288163399704762369204127858752451627949030952525720547274228769519364984264688680928298097346859318719563544063162410579390669297033073001714918554711528089099382353104706623168019678603063216669216295715359243208026553042356464285068487996174121279362717283652264644030850758848668110419598807179521673421621655446961811448944846862091210904883684712321634924582094004857045929042383640470774518531694723510978000207791774133770757401495657973414713243389798083618059618462584788368900283258732545698691200044276396220362141719984036371363658447064235002562867070221487014426316341368675781713466482382475858796371791917248876056752406089760053055658155493640063406463802094450313739938601104151077199799135308899103681979533815142591158690055759217392279023167310916825812834028090091056779366425310073197523500025843316400913707139204194615003465280698287284249578467641373428297743523343834632356884008455581014098091949618092858938585224981135505684015577679742802786684409218351122312832458405197821868089406422363741724893542720111336977868944718647075709742774609558226077343726346435524342539832888616484778308844426389256373757377377992078145281530481944391906135905458959024201307997049538406341121396624376210500366919233739592292968545334311861877633045221925946839064579374030628419598512095345957078311138739642625134682349399288832751657574010720713072822741583558249689556865822084314505705980301579830140790534142617688938972399540681066199618490383254984301510197421973147882384449505023517430962649471198296854587514050571573015498940186411264347769547019722568260444464121253896965533368354935102189054202710000117637923063603729781227522185097250789264500355946946432831502500872447581838913666414652593633983894529179185492347527567473776305842764004271279735186278216959001015444586308919286754413273411377489680390410770098506698859374849007169719279252087731353398894082836039300069366058319887560932555874412602197526704766078569858511850226724173682869771598326326380108847462240155578437480855482860602951685053947419908730981495643545235234940352486626024848817728824394189643185062395719265936641947565850929343766422279150284418566386551853045513144079354117244326531610209861403668202197596756237465185497153268959634977564354122440661459478539020661272752066456947441329571150360246129982999015504777986213678289102651463687073099091813330408336782934502373308280410962312226411167334313287969547422937840573567705927829696178134458520156514991919912237255993539972960780904865467692177067936474759008854234183285900566411541525126511239518042705131817660300708064017694566716931729283135425446323627519245593968813756924567042657253891895444384548214938735087243092675327875744750303649160929308908485836554419
private def m856_1 : ℕ := eval% (maskRows 856 perm856 56 1)
private def m856_57 : ℕ := eval% (maskRows 856 perm856 56 57)
private def m856_113 : ℕ := eval% (maskRows 856 perm856 56 113)
private def m856_169 : ℕ := eval% (maskRows 856 perm856 56 169)
private def m856_225 : ℕ := eval% (maskRows 856 perm856 56 225)
private def m856_281 : ℕ := eval% (maskRows 856 perm856 56 281)
private def m856_337 : ℕ := eval% (maskRows 856 perm856 56 337)
private def m856_393 : ℕ := eval% (maskRows 856 perm856 56 393)
private def m856_449 : ℕ := eval% (maskRows 856 perm856 56 449)
private def m856_505 : ℕ := eval% (maskRows 856 perm856 56 505)
private def m856_561 : ℕ := eval% (maskRows 856 perm856 56 561)
private def m856_617 : ℕ := eval% (maskRows 856 perm856 56 617)
private def m856_673 : ℕ := eval% (maskRows 856 perm856 56 673)
private def m856_729 : ℕ := eval% (maskRows 856 perm856 56 729)
private def m856_785 : ℕ := eval% (maskRows 856 perm856 56 785)
private def m856_841 : ℕ := eval% (maskRows 856 perm856 15 841)

-- The 932-row witness supplies 156860 labels, enough through 1011.
private def perm932 : ℕ := 17501874633438709931597870560201372550393023772946450955566771309625517872188701870861981251602149500942164598275334237803041746413797094304737832811611499470498610158481445892562486668608603679839176065929587930436071647148914455486505126078078691054456878919870325991998474871055443370602871138809461191959122424394053663576398001931017028059236902572415584645473465421262075400916851716084969704941440280587175535259602673888393488305965549999295218073286473252071237192664394271527871295443884422608401696232363478203870462196859771289512713873268582365185685313206417887791131953141461916899873788436777838334856417550724498518087355681030879393368064315524323556752030122932613591208733984033091863269495730553874837044451160624541207724082939354664342405086173719853689803414084835097918935951596141160523963304877977996760934082544404278512487293299929242471101711504551471549574155019622870518554645036895431557345293565722740409954405358182899095909367756273413682970815946965478867685906309732607008801252317610898796015389363684232469370171805339319803178809355809177064215388903721712803365623903694710367307804585605403101403401505284820378213109507260941384895709566182873090310384626209563523457886128409963459617548515304932789804267185775146933315407365447967236407486871064528345870224292358606240789753022517683440731646134616555384484431961083205446356022886606945178750971997936191346579627156014785157205015819055799359204615165262269992870820080734675561738901010336767717163207501728610090369649085571055360247501696560574559932597166854453305034664920964383290676570063425179152085365971683516598171115399175879382627810046887230381732759490904349837382370306488094717904245379202674795283064057084042790362856137165044589407247041894399576132225763812743028568771621760421924542289233676517726529579943086911800543602419421429316212311214581312145229187677265580501425388601316628301459025246418771566080225453508690442915902172859192055719482330184076480418854764748366363128538257473431310137116523214901320306809844561795369732034033817339079266056439585060819683618366998169270750895272695497041267156224279748090601135996325075662445204218349400286511600749452504608262666390370115366098713050204803337101484560786295312322788299153716112979910431845676024760126902137442571902886870372137809511086617012214418160737646132900537907623110806030185021551046140128206393769798890157710672763921668029515881680779204476440690816396508264053913928669964674491778196658723252159733115670805935791944755471887145796080514627610925941948479095952629763533880468959994784028108395821417921151101564058392480869570529219561660692407015741097938954003094133547130748910062720623722323148122244455265411413522584822418941512431661106344728136538195645196477048654575014562895555571506698722217849731666230949171994819177349177932706670785401260733449767712459583724333535828577356151824265152951482084103707353734855310995457731346454367208509223172078074142544584305897196969521861885761746810860083481317804820286351478325962702645683788164710157198598073028866154
private def inv932 : ℕ := 33227100031015470660914656988655315276935274885677321809950683230036297814047967751292953924103397465601269784752387230008753034448411480229321376677596409562721282454053054260697370713778854796954321740845558165245503325668445575057963397460433998401480520031396361483392184083102425472092191436822990821532489952353182648696397231542800568731108771688717118483899932448208700485021196066267179657114730330419238514881088910521866064741585539552374863634428982813113351042714520494057877936791634835449848785947198782308358482146099296054107496682804676877391880955976798038963229857282960846738076309991796770267203220071539290919877906215071416119117437798877540572986991349977412768268740441305105576972549666428005483853106930465073424634547187362389320808326788870981827365597152286893725164646160209045720727864980555650283465410746282895314760883134870565042368504290528626003278221399445395044434684258956635620790302561380906506590228693888387268949678950759337506423787535732926415804728685704515294778246597773774891581543484658201615521103479946945396569014830350722659449068550267219209088562673223610617741633450549424043780548520322912363783618098098376018660786312680348271393792358271409672516745365885631317923039403096642167094079923326286808251120631495680301726771028714194621235032625739789621702865107306315951317875954369342637713224117193213827952599282160026736378543559799208210998668041695726640942549582767633445336171404997914157267230385091680008646417766634105496009623334448498653562069612536015711639052537315874344216632576489482301864755683742363926888544562391900181769523338260879938191748743414407928152526000153297658188643278921959435125392588158794640257360964467049513225816765889937211153571947246153195239749339667703818242834359855514467845722454312984615890338771373514950119640718262807971627896574279886991567876295587765828145008146409369814110335024865545163173390064234428613980177647983106502613452229477049127018788520091480929481975570025257027322727241982945732158097146903319329481789528696266135636641298483239134352057209643759204018798001800920203292234903228128409138691537576519953663644600531162876189774900427683014196510890179999688021916210165828377973668245269899753441503605766772631317160150889230785386287383013737323847851929575749016254994726003872981858399294973283004389359588908115350794340105949950881861564634947780103966936391240581751097762191513630220792626534452106232815302979543797265838634358122777450651879967286040239531929713643296844523774310049557452474373318666602836602514270206756966698591333602316306711759764515737369156724896546240353116665000895900124028816097649563932678926002412344993856765443439252374712357820470793482822399424977187577785660871416655592436377671028959593733406388017775055700330062766836921389403964685904325849817467370640573859166638664049245294086470276792130522834302200778441241674855018929309627146352621649100345205543367961136778058982031044639364341904094317309801827769974616509592477162555251327270084829499043585019464144617145295855443027167887367526697
private def m932_1 : ℕ := eval% (maskRows 932 perm932 56 1)
private def m932_57 : ℕ := eval% (maskRows 932 perm932 56 57)
private def m932_113 : ℕ := eval% (maskRows 932 perm932 56 113)
private def m932_169 : ℕ := eval% (maskRows 932 perm932 56 169)
private def m932_225 : ℕ := eval% (maskRows 932 perm932 56 225)
private def m932_281 : ℕ := eval% (maskRows 932 perm932 56 281)
private def m932_337 : ℕ := eval% (maskRows 932 perm932 56 337)
private def m932_393 : ℕ := eval% (maskRows 932 perm932 56 393)
private def m932_449 : ℕ := eval% (maskRows 932 perm932 56 449)
private def m932_505 : ℕ := eval% (maskRows 932 perm932 56 505)
private def m932_561 : ℕ := eval% (maskRows 932 perm932 56 561)
private def m932_617 : ℕ := eval% (maskRows 932 perm932 56 617)
private def m932_673 : ℕ := eval% (maskRows 932 perm932 56 673)
private def m932_729 : ℕ := eval% (maskRows 932 perm932 56 729)
private def m932_785 : ℕ := eval% (maskRows 932 perm932 56 785)
private def m932_841 : ℕ := eval% (maskRows 932 perm932 56 841)
private def m932_897 : ℕ := eval% (maskRows 932 perm932 35 897)

-- The 1012-row witness supplies 183871 labels, enough through 1095.
private def perm1012 : ℕ := 486085465341015267216950409095658674741975922594046432549020246525468796354986206081163490788696440326724139479725494827879180538846144433090990995395624657176683954711712150174732528206157046381336719492048252127815134950922529215494649226228282088466769182632237318075787729610934872751282094201060378313747752415363730276088927970500991152850651570697901571852297103301722801963163106407802436937057594405510810151760058169506547995253656113522794479716024946602853260104064401839650948950872159023117748687982156698655489949239176754352046591384557787862268687268292173562007838390922442262528448304225291272816323713414477030485253605533946532110658923526980457671292032877636027477463425214854571875269355225982146682425483336575970843262792646214861233696730023131797638139034013051106461508231469800870270621952090467431702456163364717251369113674781365012629544894239362260267190788237137302034613079021502787156142517635651965421817384101839980832942473669830861089439481298873878276346236972327297367059627283994880542645777370723484250189375240401731071136334324824171919955018853027619392011327769079204555648961869071648653487825649233956815473961388747741611945123681637103235676712379535308189265380984802323117763018314824427717366266142766492839411094145431413871093404000897090049951959057128473588089688778131289973005926504245994856478294769733988893911200206457399043853101298995749027217188539550591091522813149199360991013131693382665880067802454146086501953253509180270375023013211951542877439856844908051260792395693472568322602183817362549982348884360361316303415788754643799151922012721983052374227355116192293391915422455525051005466464876729301903643850749900397176865663330875940999152737041576188352327073187590747793424646707867255885969079527393984880024269065609182996868050137107399066082326543087226798562932109398105764057626660484369140188326054265931434228022148365954936060785455433873388674405911484243736626033422753275870692733382990181731533573489103066261054834617491290441056819876302335583294566709061040435048711472580135628476800972247895375657989229341195435252702175913481162930896209948544151077353339871190416919209371463529890248767573450724214596899238521824550033203964363864753921481806459737442707769528237434476246149866656987304744185112421299756861224997714162089300141661759207780535838933217494789726775461674090959604671926871605992559118534499129378667305847824315329834746625191247697658933587390348506925707654124080739948533732276746198606969258637997723232299815471065707468404160588434448757927042530933238548143039751138393514074620649540215800660360492209024981630130649363487569324873252227901546813289586321644689534728908084472414954624739975725278898497649546795441864690777038165351702677036369952867275756459940320676389995836273176870927230040809111514372409370791735463604328748315433551522517822408740556529338008633719228473192894796986759280084485435673929758655399572967168991271180269756940525441293298530390559861147879223536929602445171811308598486531098742997372266167414046939331964280152194074971923480209663354039363719832554086843015143497322585166228727666082949470057448668784458738300133782197971368350836960483138644343139439779874688658972434648281451947691237649366152100099053725332498583836125606007329028061376762054234929646873723358560944647022799
private def inv1012 : ℕ := 505481357658969010731090337638363253880361461025211738865392436404387798472366737178182194223462434001256066182113939677500928374199686311407365123022236527323409200814705828970634469225286311423933665969749044335906732673564838172439630480525142811153618136163896351800442463211689245572073792841940164357915915665964553575623419940908028926997768892476026405433108347047164955378860265007695600524122281593386612325689629328752517234275181990301877495755000990864156041268524409383741573212125719149939228873092019541933255538734881376668642946014079872131739838281417780948043736940078236940521320713925548924466314831680086922475466543162461173977361179311984920751845505834892298111767586487024075517936826955299064241117114035728708323165665886336458141360011713342530317840683796784598541917949241649638960327727953928035092056778500216015467436888556786376937851242161463435080515847574388163781088323371467763340963147128122439834108373308869625105812461811360392027046699144583727077697655645876882978023603379680641602853577240820860289604316951952840207691922200393040248141846856188263757747372984929789752302249080822846200272774571134276649103343829210201295097155529614971901477858039509149089663763625648849776339741424650444903084004229252263757323318384031149628980786226272405443789411805090745136594100234811445795826085109219188944194920899822565378786684860429237548947526600654890817134586917952101288362773222517497493713390122976459582013327918005891501570116245579902517608150824440978625001185743920041171351866404505466786956096925472307608735275827865232647902751640557980880293979109822635556789813407270401883277379213238905437595266395869003697609081638971757216441567631830854761407799788380495112510490284887721727919072272645613620652080567633137462399691187568805939838872795207873141044602332996263076914236145651573717576092910528041030082532658057861038510458683863231054433139221070692484671452854390027438326931839781067919044347010026872011026029847603975227241911341833479880428439134003029345288722738601799151215456775085097167454662110872830841542085949693652729468387257409341890875547883506427363685725169601861896682044765584987422485721637943838463516788613927494872331329515956550913531741128888454400562000905549932050798835669359664836783651879623899109703405146216516371286963570446816364147014272830023179942046503511176710301706334929703890249386111281065042919127738254160763679717458068640077161211139187054492382721758866291631555457103013175380142840241592761883012872101819555465891665038162586850256478183573872522314922627426551206258254489293624165347800037533313144038083224038222884816035025897009068084407838508399965550903111800284727851548708666070969055139273268215643437252789552825358310118844525617306064989540675035732600879072817326359656685026809658077515757555234234488813473868454696961852778613188491697586448595038211440900415720164630635711188794094641027883220156846524217513107298923494352910905458152400119930936157969007335285620002080064929988119791145109159034212044685443325248963884399684707782950809630204862751457759306486674188962323136567885403798573488119876999206176640413849394707330649451377659326592606598684366264517461897454764794374632089104670536724729652115738905406736767318023000063717643511251588661284729673405745879792066923251527739423277380
private def m1012_1 : ℕ := eval% (maskRows 1012 perm1012 56 1)
private def m1012_57 : ℕ := eval% (maskRows 1012 perm1012 56 57)
private def m1012_113 : ℕ := eval% (maskRows 1012 perm1012 56 113)
private def m1012_169 : ℕ := eval% (maskRows 1012 perm1012 56 169)
private def m1012_225 : ℕ := eval% (maskRows 1012 perm1012 56 225)
private def m1012_281 : ℕ := eval% (maskRows 1012 perm1012 56 281)
private def m1012_337 : ℕ := eval% (maskRows 1012 perm1012 56 337)
private def m1012_393 : ℕ := eval% (maskRows 1012 perm1012 56 393)
private def m1012_449 : ℕ := eval% (maskRows 1012 perm1012 56 449)
private def m1012_505 : ℕ := eval% (maskRows 1012 perm1012 56 505)
private def m1012_561 : ℕ := eval% (maskRows 1012 perm1012 56 561)
private def m1012_617 : ℕ := eval% (maskRows 1012 perm1012 56 617)
private def m1012_673 : ℕ := eval% (maskRows 1012 perm1012 56 673)
private def m1012_729 : ℕ := eval% (maskRows 1012 perm1012 56 729)
private def m1012_785 : ℕ := eval% (maskRows 1012 perm1012 56 785)
private def m1012_841 : ℕ := eval% (maskRows 1012 perm1012 56 841)
private def m1012_897 : ℕ := eval% (maskRows 1012 perm1012 56 897)
private def m1012_953 : ℕ := eval% (maskRows 1012 perm1012 56 953)
private def m1012_1009 : ℕ := eval% (maskRows 1012 perm1012 3 1009)

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 5000 in
private theorem certified : Band 131 1095 := by
  have b131 : Band 131 152 := by
    have h1 : Supported 131 perm131 m131_1 :=
      segment (k := 56) (a := 1) (by decide) (by decide +kernel)
    have h57 : Supported 131 perm131 m131_57 :=
      segment (k := 56) (a := 57) (by decide) (by decide +kernel)
    have h113 : Supported 131 perm131 m131_113 :=
      segment (k := 18) (a := 113) (by decide) (by decide +kernel)
    exact band_of_mask inv131 (by decide +kernel) (join h1 (join h57 h113)) (by decide +kernel)
  have b153 : Band 153 177 := by
    have h1 : Supported 153 perm153 m153_1 :=
      segment (k := 56) (a := 1) (by decide) (by decide +kernel)
    have h57 : Supported 153 perm153 m153_57 :=
      segment (k := 56) (a := 57) (by decide) (by decide +kernel)
    have h113 : Supported 153 perm153 m153_113 :=
      segment (k := 40) (a := 113) (by decide) (by decide +kernel)
    exact band_of_mask inv153 (by decide +kernel) (join h1 (join h57 h113)) (by decide +kernel)
  have b178 : Band 178 204 := by
    have h1 : Supported 178 perm178 m178_1 :=
      segment (k := 56) (a := 1) (by decide) (by decide +kernel)
    have h57 : Supported 178 perm178 m178_57 :=
      segment (k := 56) (a := 57) (by decide) (by decide +kernel)
    have h113 : Supported 178 perm178 m178_113 :=
      segment (k := 56) (a := 113) (by decide) (by decide +kernel)
    have h169 : Supported 178 perm178 m178_169 :=
      segment (k := 9) (a := 169) (by decide) (by decide +kernel)
    exact band_of_mask inv178 (by decide +kernel) (join (join h1 h57) (join h113 h169)) (by decide +kernel)
  have b205 : Band 205 234 := by
    have h1 : Supported 205 perm205 m205_1 :=
      segment (k := 56) (a := 1) (by decide) (by decide +kernel)
    have h57 : Supported 205 perm205 m205_57 :=
      segment (k := 56) (a := 57) (by decide) (by decide +kernel)
    have h113 : Supported 205 perm205 m205_113 :=
      segment (k := 56) (a := 113) (by decide) (by decide +kernel)
    have h169 : Supported 205 perm205 m205_169 :=
      segment (k := 36) (a := 169) (by decide) (by decide +kernel)
    exact band_of_mask inv205 (by decide +kernel) (join (join h1 h57) (join h113 h169)) (by decide +kernel)
  have b235 : Band 235 267 := by
    have h1 : Supported 235 perm235 m235_1 :=
      segment (k := 56) (a := 1) (by decide) (by decide +kernel)
    have h57 : Supported 235 perm235 m235_57 :=
      segment (k := 56) (a := 57) (by decide) (by decide +kernel)
    have h113 : Supported 235 perm235 m235_113 :=
      segment (k := 56) (a := 113) (by decide) (by decide +kernel)
    have h169 : Supported 235 perm235 m235_169 :=
      segment (k := 56) (a := 169) (by decide) (by decide +kernel)
    have h225 : Supported 235 perm235 m235_225 :=
      segment (k := 10) (a := 225) (by decide) (by decide +kernel)
    exact band_of_mask inv235 (by decide +kernel) (join (join h1 h57) (join h113 (join h169 h225))) (by decide +kernel)
  have b268 : Band 268 303 := by
    have h1 : Supported 268 perm268 m268_1 :=
      segment (k := 56) (a := 1) (by decide) (by decide +kernel)
    have h57 : Supported 268 perm268 m268_57 :=
      segment (k := 56) (a := 57) (by decide) (by decide +kernel)
    have h113 : Supported 268 perm268 m268_113 :=
      segment (k := 56) (a := 113) (by decide) (by decide +kernel)
    have h169 : Supported 268 perm268 m268_169 :=
      segment (k := 56) (a := 169) (by decide) (by decide +kernel)
    have h225 : Supported 268 perm268 m268_225 :=
      segment (k := 43) (a := 225) (by decide) (by decide +kernel)
    exact band_of_mask inv268 (by decide +kernel) (join (join h1 h57) (join h113 (join h169 h225))) (by decide +kernel)
  have b304 : Band 304 343 := by
    have h1 : Supported 304 perm304 m304_1 :=
      segment (k := 56) (a := 1) (by decide) (by decide +kernel)
    have h57 : Supported 304 perm304 m304_57 :=
      segment (k := 56) (a := 57) (by decide) (by decide +kernel)
    have h113 : Supported 304 perm304 m304_113 :=
      segment (k := 56) (a := 113) (by decide) (by decide +kernel)
    have h169 : Supported 304 perm304 m304_169 :=
      segment (k := 56) (a := 169) (by decide) (by decide +kernel)
    have h225 : Supported 304 perm304 m304_225 :=
      segment (k := 56) (a := 225) (by decide) (by decide +kernel)
    have h281 : Supported 304 perm304 m304_281 :=
      segment (k := 23) (a := 281) (by decide) (by decide +kernel)
    exact band_of_mask inv304 (by decide +kernel) (join (join h1 (join h57 h113)) (join h169 (join h225 h281))) (by decide +kernel)
  have b344 : Band 344 385 := by
    have h1 : Supported 344 perm344 m344_1 :=
      segment (k := 56) (a := 1) (by decide) (by decide +kernel)
    have h57 : Supported 344 perm344 m344_57 :=
      segment (k := 56) (a := 57) (by decide) (by decide +kernel)
    have h113 : Supported 344 perm344 m344_113 :=
      segment (k := 56) (a := 113) (by decide) (by decide +kernel)
    have h169 : Supported 344 perm344 m344_169 :=
      segment (k := 56) (a := 169) (by decide) (by decide +kernel)
    have h225 : Supported 344 perm344 m344_225 :=
      segment (k := 56) (a := 225) (by decide) (by decide +kernel)
    have h281 : Supported 344 perm344 m344_281 :=
      segment (k := 56) (a := 281) (by decide) (by decide +kernel)
    have h337 : Supported 344 perm344 m344_337 :=
      segment (k := 7) (a := 337) (by decide) (by decide +kernel)
    exact band_of_mask inv344 (by decide +kernel) (join (join h1 (join h57 h113)) (join (join h169 h225) (join h281 h337))) (by decide +kernel)
  have b386 : Band 386 431 := by
    have h1 : Supported 386 perm386 m386_1 :=
      segment (k := 56) (a := 1) (by decide) (by decide +kernel)
    have h57 : Supported 386 perm386 m386_57 :=
      segment (k := 56) (a := 57) (by decide) (by decide +kernel)
    have h113 : Supported 386 perm386 m386_113 :=
      segment (k := 56) (a := 113) (by decide) (by decide +kernel)
    have h169 : Supported 386 perm386 m386_169 :=
      segment (k := 56) (a := 169) (by decide) (by decide +kernel)
    have h225 : Supported 386 perm386 m386_225 :=
      segment (k := 56) (a := 225) (by decide) (by decide +kernel)
    have h281 : Supported 386 perm386 m386_281 :=
      segment (k := 56) (a := 281) (by decide) (by decide +kernel)
    have h337 : Supported 386 perm386 m386_337 :=
      segment (k := 49) (a := 337) (by decide) (by decide +kernel)
    exact band_of_mask inv386 (by decide +kernel) (join (join h1 (join h57 h113)) (join (join h169 h225) (join h281 h337))) (by decide +kernel)
  have b432 : Band 432 481 := by
    have h1 : Supported 432 perm432 m432_1 :=
      segment (k := 56) (a := 1) (by decide) (by decide +kernel)
    have h57 : Supported 432 perm432 m432_57 :=
      segment (k := 56) (a := 57) (by decide) (by decide +kernel)
    have h113 : Supported 432 perm432 m432_113 :=
      segment (k := 56) (a := 113) (by decide) (by decide +kernel)
    have h169 : Supported 432 perm432 m432_169 :=
      segment (k := 56) (a := 169) (by decide) (by decide +kernel)
    have h225 : Supported 432 perm432 m432_225 :=
      segment (k := 56) (a := 225) (by decide) (by decide +kernel)
    have h281 : Supported 432 perm432 m432_281 :=
      segment (k := 56) (a := 281) (by decide) (by decide +kernel)
    have h337 : Supported 432 perm432 m432_337 :=
      segment (k := 56) (a := 337) (by decide) (by decide +kernel)
    have h393 : Supported 432 perm432 m432_393 :=
      segment (k := 39) (a := 393) (by decide) (by decide +kernel)
    exact band_of_mask inv432 (by decide +kernel) (join (join (join h1 h57) (join h113 h169)) (join (join h225 h281) (join h337 h393))) (by decide +kernel)
  have b482 : Band 482 534 := by
    have h1 : Supported 482 perm482 m482_1 :=
      segment (k := 56) (a := 1) (by decide) (by decide +kernel)
    have h57 : Supported 482 perm482 m482_57 :=
      segment (k := 56) (a := 57) (by decide) (by decide +kernel)
    have h113 : Supported 482 perm482 m482_113 :=
      segment (k := 56) (a := 113) (by decide) (by decide +kernel)
    have h169 : Supported 482 perm482 m482_169 :=
      segment (k := 56) (a := 169) (by decide) (by decide +kernel)
    have h225 : Supported 482 perm482 m482_225 :=
      segment (k := 56) (a := 225) (by decide) (by decide +kernel)
    have h281 : Supported 482 perm482 m482_281 :=
      segment (k := 56) (a := 281) (by decide) (by decide +kernel)
    have h337 : Supported 482 perm482 m482_337 :=
      segment (k := 56) (a := 337) (by decide) (by decide +kernel)
    have h393 : Supported 482 perm482 m482_393 :=
      segment (k := 56) (a := 393) (by decide) (by decide +kernel)
    have h449 : Supported 482 perm482 m482_449 :=
      segment (k := 33) (a := 449) (by decide) (by decide +kernel)
    exact band_of_mask inv482 (by decide +kernel) (join (join (join h1 h57) (join h113 h169)) (join (join h225 h281) (join h337 (join h393 h449)))) (by decide +kernel)
  have b535 : Band 535 591 := by
    have h1 : Supported 535 perm535 m535_1 :=
      segment (k := 56) (a := 1) (by decide) (by decide +kernel)
    have h57 : Supported 535 perm535 m535_57 :=
      segment (k := 56) (a := 57) (by decide) (by decide +kernel)
    have h113 : Supported 535 perm535 m535_113 :=
      segment (k := 56) (a := 113) (by decide) (by decide +kernel)
    have h169 : Supported 535 perm535 m535_169 :=
      segment (k := 56) (a := 169) (by decide) (by decide +kernel)
    have h225 : Supported 535 perm535 m535_225 :=
      segment (k := 56) (a := 225) (by decide) (by decide +kernel)
    have h281 : Supported 535 perm535 m535_281 :=
      segment (k := 56) (a := 281) (by decide) (by decide +kernel)
    have h337 : Supported 535 perm535 m535_337 :=
      segment (k := 56) (a := 337) (by decide) (by decide +kernel)
    have h393 : Supported 535 perm535 m535_393 :=
      segment (k := 56) (a := 393) (by decide) (by decide +kernel)
    have h449 : Supported 535 perm535 m535_449 :=
      segment (k := 56) (a := 449) (by decide) (by decide +kernel)
    have h505 : Supported 535 perm535 m535_505 :=
      segment (k := 30) (a := 505) (by decide) (by decide +kernel)
    exact band_of_mask inv535 (by decide +kernel) (join (join (join h1 h57) (join h113 (join h169 h225))) (join (join h281 h337) (join h393 (join h449 h505)))) (by decide +kernel)
  have b592 : Band 592 651 := by
    have h1 : Supported 592 perm592 m592_1 :=
      segment (k := 56) (a := 1) (by decide) (by decide +kernel)
    have h57 : Supported 592 perm592 m592_57 :=
      segment (k := 56) (a := 57) (by decide) (by decide +kernel)
    have h113 : Supported 592 perm592 m592_113 :=
      segment (k := 56) (a := 113) (by decide) (by decide +kernel)
    have h169 : Supported 592 perm592 m592_169 :=
      segment (k := 56) (a := 169) (by decide) (by decide +kernel)
    have h225 : Supported 592 perm592 m592_225 :=
      segment (k := 56) (a := 225) (by decide) (by decide +kernel)
    have h281 : Supported 592 perm592 m592_281 :=
      segment (k := 56) (a := 281) (by decide) (by decide +kernel)
    have h337 : Supported 592 perm592 m592_337 :=
      segment (k := 56) (a := 337) (by decide) (by decide +kernel)
    have h393 : Supported 592 perm592 m592_393 :=
      segment (k := 56) (a := 393) (by decide) (by decide +kernel)
    have h449 : Supported 592 perm592 m592_449 :=
      segment (k := 56) (a := 449) (by decide) (by decide +kernel)
    have h505 : Supported 592 perm592 m592_505 :=
      segment (k := 56) (a := 505) (by decide) (by decide +kernel)
    have h561 : Supported 592 perm592 m592_561 :=
      segment (k := 31) (a := 561) (by decide) (by decide +kernel)
    exact band_of_mask inv592 (by decide +kernel) (join (join (join h1 h57) (join h113 (join h169 h225))) (join (join h281 (join h337 h393)) (join h449 (join h505 h561)))) (by decide +kernel)
  have b652 : Band 652 715 := by
    have h1 : Supported 652 perm652 m652_1 :=
      segment (k := 56) (a := 1) (by decide) (by decide +kernel)
    have h57 : Supported 652 perm652 m652_57 :=
      segment (k := 56) (a := 57) (by decide) (by decide +kernel)
    have h113 : Supported 652 perm652 m652_113 :=
      segment (k := 56) (a := 113) (by decide) (by decide +kernel)
    have h169 : Supported 652 perm652 m652_169 :=
      segment (k := 56) (a := 169) (by decide) (by decide +kernel)
    have h225 : Supported 652 perm652 m652_225 :=
      segment (k := 56) (a := 225) (by decide) (by decide +kernel)
    have h281 : Supported 652 perm652 m652_281 :=
      segment (k := 56) (a := 281) (by decide) (by decide +kernel)
    have h337 : Supported 652 perm652 m652_337 :=
      segment (k := 56) (a := 337) (by decide) (by decide +kernel)
    have h393 : Supported 652 perm652 m652_393 :=
      segment (k := 56) (a := 393) (by decide) (by decide +kernel)
    have h449 : Supported 652 perm652 m652_449 :=
      segment (k := 56) (a := 449) (by decide) (by decide +kernel)
    have h505 : Supported 652 perm652 m652_505 :=
      segment (k := 56) (a := 505) (by decide) (by decide +kernel)
    have h561 : Supported 652 perm652 m652_561 :=
      segment (k := 56) (a := 561) (by decide) (by decide +kernel)
    have h617 : Supported 652 perm652 m652_617 :=
      segment (k := 35) (a := 617) (by decide) (by decide +kernel)
    exact band_of_mask inv652 (by decide +kernel) (join (join (join h1 (join h57 h113)) (join h169 (join h225 h281))) (join (join h337 (join h393 h449)) (join h505 (join h561 h617)))) (by decide +kernel)
  have b716 : Band 716 783 := by
    have h1 : Supported 716 perm716 m716_1 :=
      segment (k := 56) (a := 1) (by decide) (by decide +kernel)
    have h57 : Supported 716 perm716 m716_57 :=
      segment (k := 56) (a := 57) (by decide) (by decide +kernel)
    have h113 : Supported 716 perm716 m716_113 :=
      segment (k := 56) (a := 113) (by decide) (by decide +kernel)
    have h169 : Supported 716 perm716 m716_169 :=
      segment (k := 56) (a := 169) (by decide) (by decide +kernel)
    have h225 : Supported 716 perm716 m716_225 :=
      segment (k := 56) (a := 225) (by decide) (by decide +kernel)
    have h281 : Supported 716 perm716 m716_281 :=
      segment (k := 56) (a := 281) (by decide) (by decide +kernel)
    have h337 : Supported 716 perm716 m716_337 :=
      segment (k := 56) (a := 337) (by decide) (by decide +kernel)
    have h393 : Supported 716 perm716 m716_393 :=
      segment (k := 56) (a := 393) (by decide) (by decide +kernel)
    have h449 : Supported 716 perm716 m716_449 :=
      segment (k := 56) (a := 449) (by decide) (by decide +kernel)
    have h505 : Supported 716 perm716 m716_505 :=
      segment (k := 56) (a := 505) (by decide) (by decide +kernel)
    have h561 : Supported 716 perm716 m716_561 :=
      segment (k := 56) (a := 561) (by decide) (by decide +kernel)
    have h617 : Supported 716 perm716 m716_617 :=
      segment (k := 56) (a := 617) (by decide) (by decide +kernel)
    have h673 : Supported 716 perm716 m716_673 :=
      segment (k := 43) (a := 673) (by decide) (by decide +kernel)
    exact band_of_mask inv716 (by decide +kernel) (join (join (join h1 (join h57 h113)) (join h169 (join h225 h281))) (join (join h337 (join h393 h449)) (join (join h505 h561) (join h617 h673)))) (by decide +kernel)
  have b784 : Band 784 855 := by
    have h1 : Supported 784 perm784 m784_1 :=
      segment (k := 56) (a := 1) (by decide) (by decide +kernel)
    have h57 : Supported 784 perm784 m784_57 :=
      segment (k := 56) (a := 57) (by decide) (by decide +kernel)
    have h113 : Supported 784 perm784 m784_113 :=
      segment (k := 56) (a := 113) (by decide) (by decide +kernel)
    have h169 : Supported 784 perm784 m784_169 :=
      segment (k := 56) (a := 169) (by decide) (by decide +kernel)
    have h225 : Supported 784 perm784 m784_225 :=
      segment (k := 56) (a := 225) (by decide) (by decide +kernel)
    have h281 : Supported 784 perm784 m784_281 :=
      segment (k := 56) (a := 281) (by decide) (by decide +kernel)
    have h337 : Supported 784 perm784 m784_337 :=
      segment (k := 56) (a := 337) (by decide) (by decide +kernel)
    have h393 : Supported 784 perm784 m784_393 :=
      segment (k := 56) (a := 393) (by decide) (by decide +kernel)
    have h449 : Supported 784 perm784 m784_449 :=
      segment (k := 56) (a := 449) (by decide) (by decide +kernel)
    have h505 : Supported 784 perm784 m784_505 :=
      segment (k := 56) (a := 505) (by decide) (by decide +kernel)
    have h561 : Supported 784 perm784 m784_561 :=
      segment (k := 56) (a := 561) (by decide) (by decide +kernel)
    have h617 : Supported 784 perm784 m784_617 :=
      segment (k := 56) (a := 617) (by decide) (by decide +kernel)
    have h673 : Supported 784 perm784 m784_673 :=
      segment (k := 56) (a := 673) (by decide) (by decide +kernel)
    have h729 : Supported 784 perm784 m784_729 :=
      segment (k := 55) (a := 729) (by decide) (by decide +kernel)
    exact band_of_mask inv784 (by decide +kernel) (join (join (join h1 (join h57 h113)) (join (join h169 h225) (join h281 h337))) (join (join h393 (join h449 h505)) (join (join h561 h617) (join h673 h729)))) (by decide +kernel)
  have b856 : Band 856 931 := by
    have h1 : Supported 856 perm856 m856_1 :=
      segment (k := 56) (a := 1) (by decide) (by decide +kernel)
    have h57 : Supported 856 perm856 m856_57 :=
      segment (k := 56) (a := 57) (by decide) (by decide +kernel)
    have h113 : Supported 856 perm856 m856_113 :=
      segment (k := 56) (a := 113) (by decide) (by decide +kernel)
    have h169 : Supported 856 perm856 m856_169 :=
      segment (k := 56) (a := 169) (by decide) (by decide +kernel)
    have h225 : Supported 856 perm856 m856_225 :=
      segment (k := 56) (a := 225) (by decide) (by decide +kernel)
    have h281 : Supported 856 perm856 m856_281 :=
      segment (k := 56) (a := 281) (by decide) (by decide +kernel)
    have h337 : Supported 856 perm856 m856_337 :=
      segment (k := 56) (a := 337) (by decide) (by decide +kernel)
    have h393 : Supported 856 perm856 m856_393 :=
      segment (k := 56) (a := 393) (by decide) (by decide +kernel)
    have h449 : Supported 856 perm856 m856_449 :=
      segment (k := 56) (a := 449) (by decide) (by decide +kernel)
    have h505 : Supported 856 perm856 m856_505 :=
      segment (k := 56) (a := 505) (by decide) (by decide +kernel)
    have h561 : Supported 856 perm856 m856_561 :=
      segment (k := 56) (a := 561) (by decide) (by decide +kernel)
    have h617 : Supported 856 perm856 m856_617 :=
      segment (k := 56) (a := 617) (by decide) (by decide +kernel)
    have h673 : Supported 856 perm856 m856_673 :=
      segment (k := 56) (a := 673) (by decide) (by decide +kernel)
    have h729 : Supported 856 perm856 m856_729 :=
      segment (k := 56) (a := 729) (by decide) (by decide +kernel)
    have h785 : Supported 856 perm856 m856_785 :=
      segment (k := 56) (a := 785) (by decide) (by decide +kernel)
    have h841 : Supported 856 perm856 m856_841 :=
      segment (k := 15) (a := 841) (by decide) (by decide +kernel)
    exact band_of_mask inv856 (by decide +kernel) (join (join (join (join h1 h57) (join h113 h169)) (join (join h225 h281) (join h337 h393))) (join (join (join h449 h505) (join h561 h617)) (join (join h673 h729) (join h785 h841)))) (by decide +kernel)
  have b932 : Band 932 1011 := by
    have h1 : Supported 932 perm932 m932_1 :=
      segment (k := 56) (a := 1) (by decide) (by decide +kernel)
    have h57 : Supported 932 perm932 m932_57 :=
      segment (k := 56) (a := 57) (by decide) (by decide +kernel)
    have h113 : Supported 932 perm932 m932_113 :=
      segment (k := 56) (a := 113) (by decide) (by decide +kernel)
    have h169 : Supported 932 perm932 m932_169 :=
      segment (k := 56) (a := 169) (by decide) (by decide +kernel)
    have h225 : Supported 932 perm932 m932_225 :=
      segment (k := 56) (a := 225) (by decide) (by decide +kernel)
    have h281 : Supported 932 perm932 m932_281 :=
      segment (k := 56) (a := 281) (by decide) (by decide +kernel)
    have h337 : Supported 932 perm932 m932_337 :=
      segment (k := 56) (a := 337) (by decide) (by decide +kernel)
    have h393 : Supported 932 perm932 m932_393 :=
      segment (k := 56) (a := 393) (by decide) (by decide +kernel)
    have h449 : Supported 932 perm932 m932_449 :=
      segment (k := 56) (a := 449) (by decide) (by decide +kernel)
    have h505 : Supported 932 perm932 m932_505 :=
      segment (k := 56) (a := 505) (by decide) (by decide +kernel)
    have h561 : Supported 932 perm932 m932_561 :=
      segment (k := 56) (a := 561) (by decide) (by decide +kernel)
    have h617 : Supported 932 perm932 m932_617 :=
      segment (k := 56) (a := 617) (by decide) (by decide +kernel)
    have h673 : Supported 932 perm932 m932_673 :=
      segment (k := 56) (a := 673) (by decide) (by decide +kernel)
    have h729 : Supported 932 perm932 m932_729 :=
      segment (k := 56) (a := 729) (by decide) (by decide +kernel)
    have h785 : Supported 932 perm932 m932_785 :=
      segment (k := 56) (a := 785) (by decide) (by decide +kernel)
    have h841 : Supported 932 perm932 m932_841 :=
      segment (k := 56) (a := 841) (by decide) (by decide +kernel)
    have h897 : Supported 932 perm932 m932_897 :=
      segment (k := 35) (a := 897) (by decide) (by decide +kernel)
    exact band_of_mask inv932 (by decide +kernel) (join (join (join (join h1 h57) (join h113 h169)) (join (join h225 h281) (join h337 h393))) (join (join (join h449 h505) (join h561 h617)) (join (join h673 h729) (join h785 (join h841 h897))))) (by decide +kernel)
  have b1012 : Band 1012 1095 := by
    have h1 : Supported 1012 perm1012 m1012_1 :=
      segment (k := 56) (a := 1) (by decide) (by decide +kernel)
    have h57 : Supported 1012 perm1012 m1012_57 :=
      segment (k := 56) (a := 57) (by decide) (by decide +kernel)
    have h113 : Supported 1012 perm1012 m1012_113 :=
      segment (k := 56) (a := 113) (by decide) (by decide +kernel)
    have h169 : Supported 1012 perm1012 m1012_169 :=
      segment (k := 56) (a := 169) (by decide) (by decide +kernel)
    have h225 : Supported 1012 perm1012 m1012_225 :=
      segment (k := 56) (a := 225) (by decide) (by decide +kernel)
    have h281 : Supported 1012 perm1012 m1012_281 :=
      segment (k := 56) (a := 281) (by decide) (by decide +kernel)
    have h337 : Supported 1012 perm1012 m1012_337 :=
      segment (k := 56) (a := 337) (by decide) (by decide +kernel)
    have h393 : Supported 1012 perm1012 m1012_393 :=
      segment (k := 56) (a := 393) (by decide) (by decide +kernel)
    have h449 : Supported 1012 perm1012 m1012_449 :=
      segment (k := 56) (a := 449) (by decide) (by decide +kernel)
    have h505 : Supported 1012 perm1012 m1012_505 :=
      segment (k := 56) (a := 505) (by decide) (by decide +kernel)
    have h561 : Supported 1012 perm1012 m1012_561 :=
      segment (k := 56) (a := 561) (by decide) (by decide +kernel)
    have h617 : Supported 1012 perm1012 m1012_617 :=
      segment (k := 56) (a := 617) (by decide) (by decide +kernel)
    have h673 : Supported 1012 perm1012 m1012_673 :=
      segment (k := 56) (a := 673) (by decide) (by decide +kernel)
    have h729 : Supported 1012 perm1012 m1012_729 :=
      segment (k := 56) (a := 729) (by decide) (by decide +kernel)
    have h785 : Supported 1012 perm1012 m1012_785 :=
      segment (k := 56) (a := 785) (by decide) (by decide +kernel)
    have h841 : Supported 1012 perm1012 m1012_841 :=
      segment (k := 56) (a := 841) (by decide) (by decide +kernel)
    have h897 : Supported 1012 perm1012 m1012_897 :=
      segment (k := 56) (a := 897) (by decide) (by decide +kernel)
    have h953 : Supported 1012 perm1012 m1012_953 :=
      segment (k := 56) (a := 953) (by decide) (by decide +kernel)
    have h1009 : Supported 1012 perm1012 m1012_1009 :=
      segment (k := 3) (a := 1009) (by decide) (by decide +kernel)
    exact band_of_mask inv1012 (by decide +kernel) (join (join (join (join h1 h57) (join h113 h169)) (join (join h225 h281) (join h337 (join h393 h449)))) (join (join (join h505 h561) (join h617 (join h673 h729))) (join (join h785 h841) (join h897 (join h953 h1009))))) (by decide +kernel)
  exact (combine (combine (combine (combine b131 b153) (combine b178 b205)) (combine (combine b235 b268) (combine b304 (combine b344 b386)))) (combine (combine (combine b432 b482) (combine b535 (combine b592 b652))) (combine (combine b716 b784) (combine b856 (combine b932 b1012)))))

/-- Squared distances from a proposed rook (x,y) to the old rooks outside its row
    and column, retaining only distances absent from the original board. -/
private def unseen (p : Equiv.Perm (Fin n)) (x y : Fin n) :=
  (((univ.erase x).erase (p y)).image fun j => view p x j y) \ board p

/-- With relatively few fixed rows and many non-diagonal labels, find one cell
    seeing four new labels. No comparison with other permutations is involved. -/
def H1 : Prop := ∀ n : ℕ, 130 < n → n ≤ 1095 → ∀ p : Equiv.Perm (Fin n), p⁻¹ = p →
  (∃ i, p (Fin.rev i) ≠ Fin.rev (p i)) →
  n < 20*(fixed p).card → 3*(fixed p).card ≤ n →
  39*(n*n) < 256*(board p \ diag n).card →
  ∃ x y, p x ≠ x ∧ p y ≠ y ∧ x ≠ y ∧ 3 < (unseen p x y).card

/-- In the remaining denser fixed sets, bound the number of non-diagonal labels
    on a board with at most three fresh labels visible per off-diagonal moved cell. -/
def H2 : Prop := ∀ n : ℕ, 130 < n → n ≤ 1095 → ∀ p : Equiv.Perm (Fin n), p⁻¹ = p →
  (∃ i, p (Fin.rev i) ≠ Fin.rev (p i)) →
  n < 3*(fixed p).card → 8*(fixed p).card < 5*n →
  (∀ x y, p x ≠ x → p y ≠ y → x ≠ y → (unseen p x y).card ≤ 3) →
  256*(board p \ diag n).card ≤ 39*(n*n)

theorem fixed_window {p : Equiv.Perm (Fin n)} (lo : 130 < n) (hi : n ≤ 1095) (hp : p⁻¹ = p)
    (best : ∀ q : Equiv.Perm (Fin n), numD n q ≤ numD n p) :
    n < 20*(fixed p).card ∧ 8*(fixed p).card < 5*n ∧
    39*(n*n) < 256*(board p \ diag n).card := by
  obtain ⟨q,hq⟩ := certified n lo hi
  have many := benchmark (p := p) (hq.trans_le (Nat.mul_le_mul_left _ (best q)))
  exact ⟨forced n lo hi p hp (budget hp best),few_fixed hp many,many⟩

private lemma per_cell {p : Equiv.Perm (Fin n)} (hp : p⁻¹ = p) (hl : limited p)
    (x y : Fin n) (hx : p x ≠ x) (hy : p y ≠ y) (ne : x ≠ y) :
    (unseen p x y).card ≤ 3 := by
  refine le_trans (card_le_card ?_) (hl x (p y) (separate hp hx hy ne))
  intro d hd
  obtain ⟨hd,gone⟩ := mem_sdiff.mp hd
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
  obtain ⟨hjy,hj⟩ := mem_erase.mp hj
  have hjx := (mem_erase.mp hj).1
  exact mem_sdiff.mpr ⟨cell hp hjx.symm hjy,gone⟩

theorem main : H1 → H2 → OMA.R_oeis_a320574_R1_H1_R2_H1_R1_H2_R1.H1 := by
  intro small dense n lo hi p hp _ hr
  by_contra no
  have best : ∀ q : Equiv.Perm (Fin n), numD n q ≤ numD n p :=
    fun q => le_of_not_gt fun h => no ⟨q,h⟩
  obtain ⟨low,high,many⟩ := fixed_window lo hi hp best
  have cap := per_cell hp (budget hp best)
  rcases le_or_gt (3*(fixed p).card) n with few|more
  · obtain ⟨x,y,hx,hy,ne,h⟩ := small n lo hi p hp hr low few many
    exact h.not_ge (cap x y hx hy ne)
  exact many.not_ge (dense n lo hi p hp hr more high cap)

end OMA.R_oeis_a320574_R1_H1_R2_H1_R1_H2_R1_H1_R1
