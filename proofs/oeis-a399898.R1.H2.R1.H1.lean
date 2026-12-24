import OMAReductions.R_oeis_a399898_R1_H2_R1

-- Credit: @a458312
-- Parent construction and the permutation result by @jh005479-sudo (PR 163662).
-- The earlier unverified wiki draft on bounded discrepancy motivated a
-- quantitative version. Here we charge rejected candidates to disjoint
-- intervals, with no row-by-row recursion for the threshold.

/-!
# Eventual common period of any finite set of rows of the greedy barrycade

First, c(c+1) ≤ 2P(r,c) ≤ c(c+1)+4744(r+1)^2 uniformly in c. Then an
even-aligned finite word of these errors determines its own continuation.
The pigeonhole bound is large, but the same continuation lemma works for
short periods found directly by computation.
-/

namespace Grass
open OMA.S_oeis_a399898 ParallelA399898 Finset Filter
noncomputable section
open scoped Classical

section
variable {g : ℕ → ℕ → ℕ}

lemma step (g : ℕ → ℕ → ℕ) (i c : ℕ) :
    sumPrefix g i (c+1) = sumPrefix g i c + g i c :=
  Finset.sum_range_succ _ _

lemma grows (hg : IsConstruction g) (i : ℕ) : StrictMono (sumPrefix g i) := by
  apply strictMono_nat_of_lt_succ
  intro c
  rw [step]
  exact Nat.lt_add_of_pos_right ((row_permutation g hg i).1 c)

lemma sep (hg : IsConstruction g) {i j c d : ℕ} (h : i < j) (hc : 0 < c)
    (hd : 0 < d) : sumPrefix g i c ≠ sumPrefix g j d := by
  obtain ⟨k, _, sel, eq⟩ := hg j ((d-1)/2)
  have a := sel.1.2.2.1 i h c hc
  have b := sel.1.2.2.2 i h c hc
  rcases (show d = 2*((d-1)/2)+1 ∨ d = 2*((d-1)/2)+1+1 by omega) with e|e
  · exact (congrArg (fun t => sumPrefix g i c ≠ sumPrefix g j t) e).mpr
      (by rw [step]; exact a)
  · exact (congrArg (fun t => sumPrefix g i c ≠ sumPrefix g j t) e).mpr
      (by rw [step, step, eq]; exact b)
end

section
variable {g : ℕ → ℕ → ℕ}
section
lemma fresh_upper (hg : IsConstruction g) (i b : ℕ) : g i (2*b+1) ≤ 2*b+1 := by
  obtain ⟨k,least,_,e⟩ := hg i b
  rw [e]
  have sub : Ico 1 k ⊆ (range (2*b)).image (g i) := by
    intro x hx
    by_contra hn
    obtain ⟨h0,h1⟩ := mem_Ico.mp hx
    have ok : Fresh (g i) (2*b) x :=
      ⟨h0, fun j hj e' => hn (mem_image.mpr ⟨j,mem_range.mpr hj,e'⟩)⟩
    exact h1.not_ge (least.2 ok)
  have hi := (card_le_card sub).trans card_image_le
  rw [Nat.card_Ico, card_range] at hi
  omega
end
end

/-! ## Charging skipped candidates to earlier sums -/

section
variable {g : ℕ → ℕ → ℕ}

def hits (g : ℕ → ℕ → ℕ) (r s t : ℕ) :=
  (Ioc s t).filter (fun v => ¬ Available g r v)

lemma hits_add (g : ℕ → ℕ → ℕ) (r s t : ℕ) (hs : s ≤ t) :
    (hits g r 0 t).card = (hits g r 0 s).card + (hits g r s t).card := by
  have he : hits g r 0 t = hits g r 0 s ∪ hits g r s t := by
    ext x
    simp only [hits,mem_filter,mem_union,mem_Ioc]
    by_cases h : x ≤ s
    · constructor
      · rintro ⟨⟨a,_⟩,b⟩; exact Or.inl ⟨⟨a,h⟩,b⟩
      · rintro (⟨⟨a,c⟩,b⟩|⟨⟨a,c⟩,b⟩) <;> exact ⟨⟨by omega,by omega⟩,b⟩
    · constructor
      · rintro ⟨⟨_,c⟩,b⟩; exact Or.inr ⟨⟨by omega,c⟩,b⟩
      · rintro (⟨⟨a,c⟩,b⟩|⟨⟨a,c⟩,b⟩) <;> exact ⟨⟨by omega,by omega⟩,b⟩
  have hd : Disjoint (hits g r 0 s) (hits g r s t) := by
    intro w h1 h2 x hx
    have := (mem_Ioc.mp (mem_filter.mp (h1 hx)).1).2
    exact (Nat.not_lt.mpr this (mem_Ioc.mp (mem_filter.mp (h2 hx)).1).1).elim
  rw [he,card_union_of_disjoint hd]

lemma charge (hg : IsConstruction g) (r b : ℕ) :
    g r (2*b) ≤ 2*b + 2 + 2*(hits g r (sumPrefix g r (2*b)) (sumPrefix g r (2*b+2))).card := by
  obtain ⟨k,least,sel,eq⟩ := hg r b
  let c := 2*b
  let s := sumPrefix g r c
  let x := g r c
  let W := (range c).image (g r)
  let A (p : ℕ) := (Ico 1 x).filter (fun y => ¬ Available g r (p+y))
  have sub : Ico 1 x ⊆ insert k W ∪ A s ∪ A (s+k) := by
    intro y hy
    by_contra hn
    simp only [mem_union,mem_insert,not_or] at hn
    have h1 : Available g r (s+y) := by
      by_contra h
      exact hn.1.2 (mem_filter.mpr ⟨hy,h⟩)
    have h2 : Available g r (s+y+k) := by
      rw [add_right_comm]
      by_contra h
      exact hn.2 (mem_filter.mpr ⟨hy,h⟩)
    have h : Helper g r c k y :=
      ⟨⟨(mem_Ico.mp hy).1,fun j hj e => hn.1.1.2 (mem_image.mpr ⟨j,mem_range.mpr hj,e⟩)⟩,
        hn.1.1.1,h1,h2⟩
    exact (mem_Ico.mp hy).2.not_ge (sel.2 h)
  let t := sumPrefix g r (2*b+2)
  have he : t = s+x+k := by
    unfold t
    rw [show 2*b+2 = 2*b+1+1 by omega, step,step,eq]
  have bd (p : ℕ) (hp : s ≤ p) (hpk : p ≤ s+k) : (A p).card ≤ (hits g r s t).card := by
    have h : (A p).image (fun y => p+y) ⊆ hits g r s t := by
      intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      obtain ⟨hw,ha⟩ := mem_filter.mp hy
      obtain ⟨hy1,hyx⟩ := mem_Ico.mp hw
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,ha⟩
    have hle := card_le_card h
    rwa [card_image_of_injective _ (fun _ _ a => Nat.add_left_cancel a)] at hle
  have b1 := bd s le_rfl (Nat.le_add_right ..)
  have b2 := bd (s+k) (Nat.le_add_right ..) le_rfl
  have hu := (card_insert_le k W).trans
    (Nat.add_le_add_right (show W.card ≤ c from card_image_le.trans_eq (card_range _)) 1)
  have h0 := (card_le_card sub).trans (card_union_le _ _)
  have h1 := card_union_le (insert k W) (A s)
  rw [Nat.card_Ico] at h0
  change x ≤ c+2+2*(hits g r s t).card
  omega

lemma accumulated (hg : IsConstruction g) (r b : ℕ) :
    2*sumPrefix g r (2*b) ≤ (2*b)*(2*b+1) + 4*(hits g r 0 (sumPrefix g r (2*b))).card := by
  induction b with
  | zero => simp [sumPrefix]
  | succ b ih =>
    have hx := charge hg r b
    have hk := fresh_upper hg r b
    have h := hits_add g r _ _ ((grows hg r).monotone (show 2*b ≤ 2*b+2 by omega))
    have he : sumPrefix g r (2*b+2) =
        sumPrefix g r (2*b) + g r (2*b) + g r (2*b+1) := by
      rw [show 2*b+2 = 2*b+1+1 by omega, step, step]
    rw [Nat.mul_succ,h]
    nlinarith only [ih,hx,hk,he]
end

section
variable {g : ℕ → ℕ → ℕ}

lemma hit_bound (hg : IsConstruction g) (r t : ℕ) :
    (hits g r 0 t).card ≤ r*(2*t).sqrt := by
  let m := (2*t).sqrt
  let f (i : ℕ) := (Icc 1 m).image (sumPrefix g i)
  have sub : hits g r 0 t ⊆ (range r).biUnion f := by
    intro x hx
    obtain ⟨hb,ha⟩ := mem_filter.mp hx
    have hu := (mem_Ioc.mp hb).2
    unfold Available at ha
    push Not at ha
    obtain ⟨i,hi,c,hc,rfl⟩ := ha
    have h := (quadratic_prefix_bounds g hg i c).1
    have hm : c ≤ m := Nat.le_sqrt.mpr (by nlinarith only [h,hu])
    exact mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_image.mpr ⟨c,mem_Icc.mpr ⟨hc,hm⟩,rfl⟩⟩
  have bound (i : ℕ) : (f i).card ≤ m := by
    apply card_image_le.trans
    simp
  calc
    _ ≤ ((range r).biUnion f).card := card_le_card sub
    _ ≤ ∑ i ∈ range r, (f i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ range r, m := sum_le_sum (fun i _ => bound i)
    _ = _ := by simp [m]

lemma even_cap (hg : IsConstruction g) (r b : ℕ) :
    (2*sumPrefix g r (2*b)).sqrt ≤ 2*b + 4*r := by
  let t := sumPrefix g r (2*b)
  let m := (2*t).sqrt
  have h : m*m ≤ 2*t := Nat.sqrt_le _
  have hx : 2*t ≤ (2*b)*(2*b+1) + 4*(r*m) :=
    (accumulated hg r b).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (hit_bound hg r t)) _)
  change m ≤ 2*b + 4*r
  by_contra! hgt
  have hu : (2*b+1+4*r)*m ≤ m*m :=
    Nat.mul_le_mul_right m (by omega)
  have hv : (2*b+1)*(2*b+1) ≤ (2*b+1)*m :=
    Nat.mul_le_mul_left _ (by omega)
  nlinarith only [hu,hv,h,hx]

theorem root_cap (hg : IsConstruction g) (r c : ℕ) :
    c ≤ (2*sumPrefix g r c).sqrt ∧ (2*sumPrefix g r c).sqrt ≤ c+4*r+1 := by
  have h := (quadratic_prefix_bounds g hg r c).1
  refine ⟨Nat.le_sqrt.mpr (by nlinarith only [h]),?_⟩
  let b := (c+1)/2
  have hc : c ≤ 2*b := by unfold b; omega
  have hu : 2*b ≤ c+1 := by unfold b; omega
  have ht := Nat.sqrt_le_sqrt (Nat.mul_le_mul_left 2 ((grows hg r).monotone hc))
  have := even_cap hg r b
  omega

theorem cap (hg : IsConstruction g) (r c : ℕ) :
    2*sumPrefix g r c < (c+4*r+2)^2 := by
  have h := (root_cap hg r c).2
  rw [pow_two]
  exact Nat.sqrt_lt.mp (by omega)
end

/-! ## Entry bounds and uniform discrepancy -/

section
variable {g : ℕ → ℕ → ℕ}

lemma rank (hg : IsConstruction g) (i c : ℕ) : c < 2*g i c := by
  obtain ⟨j,hj,he⟩ := (row_permutation g hg i).2.2 _ ((row_permutation g hg i).1 c)
  rwa [(row_permutation g hg i).2.1 he] at hj

lemma few (hg : IsConstruction g) {r c i p : ℕ} (hi : i < r)
    (hc : 24*r+4 ≤ c) (hp : sumPrefix g r c ≤ p) :
    ((Ioc p (p+(c+6*r+2))).filter
      (fun v => ∃ j : ℕ, 0 < j ∧ sumPrefix g i j = v)).card ≤ 3 := by
  let L := c+6*r+2
  let A := (Ioc p (p+L)).filter (fun v => ∃ j : ℕ, 0 < j ∧ sumPrefix g i j = v)
  change A.card ≤ 3
  by_cases hn : A.Nonempty
  · have hm := mem_filter.mp (min'_mem A hn)
    obtain ⟨j,hj,eq⟩ := hm.2
    have low : p < sumPrefix g i j := eq.symm ▸ (mem_Ioc.mp hm.1).1
    have step0 := (root_cap hg r c).1
    have step1 := (root_cap hg i j).2
    have comp := Nat.sqrt_le_sqrt (Nat.mul_le_mul_left 2 (hp.trans low.le))
    have hjc : c ≤ j+4*r := by omega
    have big : p + L < sumPrefix g i (j+3) := by
      have h0 := rank hg i j
      have h1 := rank hg i (j+1)
      have h2 := rank hg i (j+2)
      rw [show j+3 = j+1+1+1 by omega, step,step,step]
      unfold L
      omega
    have sub : A ⊆ (Ico j (j+3)).image (sumPrefix g i) := by
      intro y hy
      obtain ⟨h, k, _, rfl⟩ := mem_filter.mp hy
      have hm' : sumPrefix g i j ≤ sumPrefix g i k := eq.trans_le (min'_le _ _ hy)
      exact mem_image.mpr ⟨k,mem_Ico.mpr ⟨(grows hg i).le_iff_le.mp hm',
        (grows hg i).lt_iff_lt.mp ((mem_Ioc.mp h).2.trans_lt big)⟩,rfl⟩
    have hu := (card_le_card sub).trans card_image_le
    rw [Nat.card_Ico] at hu
    omega
  · simp [not_nonempty_iff_eq_empty.mp hn]

lemma window_bound (hg : IsConstruction g) {r c p : ℕ}
    (hc : 24*r+4 ≤ c) (hp : sumPrefix g r c ≤ p) :
    (hits g r p (p+(c+6*r+2))).card ≤ r*3 := by
  let L := c+6*r+2
  let f (i : ℕ) := (Ioc p (p+L)).filter (fun v => ∃ j : ℕ, 0 < j ∧ sumPrefix g i j = v)
  have sub : hits g r p (p+L) ⊆ (range r).biUnion f := by
    intro x hx
    obtain ⟨ht,ha⟩ := mem_filter.mp hx
    unfold Available at ha
    push Not at ha
    obtain ⟨i,hi,j,hj,e⟩ := ha
    exact mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_filter.mpr ⟨ht,j,hj,e⟩⟩
  have b : ∑ i ∈ range r, (f i).card ≤ ∑ _i ∈ range r, (3 : ℕ) :=
    sum_le_sum (fun i hi => few hg (mem_range.mp hi) hc hp)
  exact (card_le_card sub).trans (card_biUnion_le.trans (b.trans_eq (by simp)))
end

section
variable {g : ℕ → ℕ → ℕ}

lemma late_even (hg : IsConstruction g) (r b : ℕ) (hc : 24*r+4 ≤ 2*b) :
    g r (2*b) ≤ 2*b+6*r+2 := by
  obtain ⟨k,least,sel,_⟩ := hg r b
  let c := 2*b
  let s := sumPrefix g r c
  let L := c+6*r+2
  let W := (range c).image (g r)
  let A (p : ℕ) := (Icc 1 L).filter (fun y => ¬ Available g r (p+y))
  by_contra! h
  have sub : Icc 1 L ⊆ insert k W ∪ A s ∪ A (s+k) := by
    intro y hy
    by_contra hn
    simp only [mem_union,mem_insert,not_or] at hn
    have h1 : Available g r (s+y) := by
      by_contra he
      exact hn.1.2 (mem_filter.mpr ⟨hy,he⟩)
    have h2 : Available g r (s+y+k) := by
      rw [add_right_comm]
      by_contra he
      exact hn.2 (mem_filter.mpr ⟨hy,he⟩)
    have ok : Helper g r c k y :=
      ⟨⟨(mem_Icc.mp hy).1,fun j hj e => hn.1.1.2 (mem_image.mpr ⟨j,mem_range.mpr hj,e⟩)⟩,
        hn.1.1.1,h1,h2⟩
    exact h.not_ge ((sel.2 ok).trans (mem_Icc.mp hy).2)
  have bd (p : ℕ) (hp : s ≤ p) : (A p).card ≤ r*3 := by
    have inc : (A p).image (fun y => p+y) ⊆ hits g r p (p+L) := by
      intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      obtain ⟨hw,ha⟩ := mem_filter.mp hy
      obtain ⟨hy1,hyx⟩ := mem_Icc.mp hw
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,ha⟩
    have hle := card_le_card inc
    rw [card_image_of_injective _ (fun _ _ a => Nat.add_left_cancel a)] at hle
    exact hle.trans (window_bound hg hc hp)
  have b1 := bd s le_rfl
  have b2 := bd (s+k) (Nat.le_add_right ..)
  have hu := (card_insert_le k W).trans
    (Nat.add_le_add_right (show W.card ≤ c from card_image_le.trans_eq (card_range _)) 1)
  have h0 := (card_le_card sub).trans (card_union_le _ _)
  have h1 := card_union_le (insert k W) (A s)
  rw [Nat.card_Icc] at h0
  unfold L at h0
  omega

theorem late_upper (hg : IsConstruction g) (r c : ℕ) (hc : 24*r+4 ≤ c) :
    g r c ≤ c+6*r+2 := by
  rcases (show ∃ b, c = 2*b ∨ c = 2*b+1 from ⟨c/2, by omega⟩) with ⟨b,rfl|rfl⟩
  · exact late_even hg r b hc
  · exact (fresh_upper hg r b).trans (by omega)
end

section
variable {g : ℕ → ℕ → ℕ}

lemma fresh_low (hg : IsConstruction g) (r c x : ℕ) (hx : Fresh (g r) c x) :
    c ≤ x + 60*r + 13 := by
  let m := 30*r+6
  let n := c/2 - m
  have hn : c/2 ≤ n+m := by unfold n; omega
  by_contra! h
  have h0 : m ≤ c/2 := by unfold m; omega
  have hv : n + m = c/2 := Nat.sub_add_cancel h0
  have hx0 : x < 2*n := by unfold m at hv; omega
  let U := Ico (24*r+4) (2*n)
  let V := (Ico n (c/2)).image (fun b => 2*b+1)
  have dis : Disjoint U V := by
    apply disjoint_left.mpr
    intro j hj hj'
    have h1 := (mem_Ico.mp hj).2
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hj'
    have := (mem_Ico.mp hb).1
    omega
  have sub : (U ∪ V).image (g r) ⊆ Icc 1 (2*n+6*r+1) := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    refine mem_Icc.mpr ⟨(row_permutation g hg r).1 j,?_⟩
    rcases mem_union.mp hj with hU|hV
    · obtain ⟨ha,hb⟩ := mem_Ico.mp hU
      have := late_upper hg r j ha
      omega
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp hV
      have hbc := (mem_Ico.mp hb).2
      obtain ⟨k,least,_,e⟩ := hg r b
      have hs : Fresh (g r) (2*b) x := ⟨hx.1,fun j hj => hx.2 j (by omega)⟩
      have hk := least.2 hs
      omega
  have hcard := card_le_card sub
  rw [card_image_of_injective _ (row_permutation g hg r).2.1,card_union_of_disjoint dis,
    Nat.card_Icc] at hcard
  unfold U V at hcard
  rw [card_image_of_injective _ (show Function.Injective (fun b : ℕ => 2*b+1) from
    fun a b he => by dsimp at he; omega),Nat.card_Ico,Nat.card_Ico] at hcard
  unfold m at hv
  omega

theorem entry_floor (hg : IsConstruction g) (r c : ℕ) :
    c ≤ g r c + 60*r + 13 := by
  obtain ⟨pos,inj,_⟩ := row_permutation g hg r
  exact fresh_low hg r c _ ⟨pos c,fun j hj e => hj.ne (inj e)⟩
end

section
variable {g : ℕ → ℕ → ℕ}

lemma tri (c : ℕ) : 2*(Icc 1 c).sum id = c*(c+1) := by
  have he : range (c+1) = insert 0 (Icc 1 c) := by
    ext x; simp only [mem_range,mem_insert,mem_Icc]; omega
  have h := sum_range_id_mul_two (c+1)
  rw [he,sum_insert (by simp)] at h
  simp only [zero_add,Nat.add_sub_cancel] at h
  exact (mul_comm ..).trans (h.trans (mul_comm ..))

lemma split_sum (s t : Finset ℕ) : (s \ t).sum id + (s ∩ t).sum id = s.sum id := by
  have sub : s ∩ t ⊆ s := fun _ h => (mem_inter.mp h).1
  have e : s \ t = s \ (s ∩ t) := by ext; simp
  rw [e]
  exact sum_sdiff sub

lemma image_rank (hg : IsConstruction g) (r c : ℕ) :
    ((range c).image (g r)).card = c ∧
    ((range c).image (g r)).sum id = sumPrefix g r c :=
  ⟨(card_image_of_injective _ (row_permutation g hg r).2.1).trans (card_range _),
    sum_image (fun _ _ _ _ e => (row_permutation g hg r).2.1 e)⟩

lemma high_cost (hg : IsConstruction g) (r c : ℕ) :
    let A := (range c).image (g r) \ Icc 1 c
    A.card ≤ 30*r+6 ∧ A.sum id ≤ A.card*(c+6*r+1) + sumPrefix g r (24*r+4) := by
  intro A
  let X := (range (24*r+4)).image (g r)
  have tail : A \ X ⊆ Ioc c (c+6*r+1) := by
    intro x h
    obtain ⟨hA,hX⟩ := mem_sdiff.mp h
    obtain ⟨hy,hc⟩ := mem_sdiff.mp hA
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    have hj : 24*r+4 ≤ i := le_of_not_gt (fun hl => hX (mem_image.mpr ⟨i,mem_range.mpr hl,rfl⟩))
    have ht := late_upper hg r i hj
    have hp := (row_permutation g hg r).1 i
    have h1 := mem_range.mp hi
    rw [mem_Icc] at hc
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  have sub : A ∩ X ⊆ X := fun _ h => (mem_inter.mp h).2
  obtain ⟨hx,he⟩ := image_rank hg r (24*r+4)
  change X.card = _ at hx
  change X.sum id = _ at he
  have hc := card_sdiff_add_card_inter A X
  constructor
  · have h1 := card_le_card tail
    rw [Nat.card_Ioc] at h1
    have h2 := card_le_card sub
    omega
  · have lo : (A ∩ X).sum id ≤ sumPrefix g r (24*r+4) :=
      (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans_eq he
    have hu := sum_le_card_nsmul (A \ X) id (c+6*r+1) (fun _ h => (mem_Ioc.mp (tail h)).2)
    rw [Nat.nsmul_eq_mul] at hu
    rw [← split_sum A X]
    exact Nat.add_le_add (hu.trans (Nat.mul_le_mul_right _ (by omega))) lo

lemma low_cost (hg : IsConstruction g) (r c : ℕ) :
    let B := Icc 1 c \ (range c).image (g r)
    B.card*c ≤ B.sum id + B.card*(60*r+13) := by
  intro B
  have h : ∑ _x ∈ B, c ≤ ∑ x ∈ B, (id x + (60*r+13)) := by
    apply sum_le_sum
    intro x hx
    obtain ⟨hi,ha⟩ := mem_sdiff.mp hx
    have hf : Fresh (g r) c x :=
      ⟨(mem_Icc.mp hi).1,fun j hj e => ha (mem_image.mpr ⟨j,mem_range.mpr hj,e⟩)⟩
    exact (fresh_low hg r c x hf).trans_eq (by simp [Nat.add_assoc])
  rw [sum_add_distrib,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul] at h
  exact h
end

section
variable {g : ℕ → ℕ → ℕ}

/-- A bound on the error that is independent of the number of columns. -/
theorem error_bound (hg : IsConstruction g) (r c : ℕ) :
    c*(c+1) ≤ 2*sumPrefix g r c ∧
    2*sumPrefix g r c ≤ c*(c+1) + 4744*(r+1)^2 := by
  refine ⟨(quadratic_prefix_bounds g hg r c).1,?_⟩
  let U := (range c).image (g r)
  let V := Icc 1 c
  let q := (U \ V).card
  obtain ⟨hc,he⟩ := image_rank hg r c
  change U.card = c at hc
  change U.sum id = _ at he
  have vc : V.card = c := by simp [V]
  have hq : (V \ U).card = q := by
    have hu := card_sdiff_add_card_inter U V
    have hv := card_sdiff_add_card_inter V U
    rw [inter_comm V U] at hv
    unfold q
    omega
  obtain ⟨hq0,h1⟩ := high_cost hg r c
  change q ≤ 30*r+6 at hq0
  change (U \ V).sum id ≤ q*(c+6*r+1) + _ at h1
  have h2 := low_cost hg r c
  change (V \ U).card*c ≤ (V \ U).sum id + (V \ U).card*(60*r+13) at h2
  rw [hq] at h2
  have hu := split_sum U V
  have hv := split_sum V U
  rw [inter_comm V U] at hv
  have ht : 2*V.sum id = c*(c+1) := tri c
  have h0 := cap hg r (24*r+4)
  have hc0 := Nat.mul_le_mul_right (66*r+14) hq0
  nlinarith only [h1,h2,hu,hv,ht,h0,he,hc0]
end

/-! ## Equal finite words force equal continuations -/

section
variable {g : ℕ → ℕ → ℕ} {R i j c d : ℕ}

def err (g : ℕ → ℕ → ℕ) (i c : ℕ) :=
  2*sumPrefix g i c - c*(c+1)

def bound (R : ℕ) := 4744*R^2

lemma err_eq (hg : IsConstruction g) (i c : ℕ) :
    2*sumPrefix g i c = c*(c+1) + err g i c := by
  unfold err
  have := (error_bound hg i c).1
  omega

lemma err_low (hg : IsConstruction g) (hi : i < R) (c : ℕ) : err g i c ≤ bound R := by
  have hc := (error_bound hg i c).2
  have hm := Nat.mul_le_mul_left 4744 (Nat.pow_le_pow_left (show i+1 ≤ R from hi) 2)
  unfold bound err
  omega

lemma err_step (hg : IsConstruction g) (i c : ℕ) :
    2*g i c + err g i c = 2*(c+1) + err g i (c+1) := by
  have ht := err_eq hg i (c+1)
  rw [step] at ht
  nlinarith only [err_eq hg i c,ht]

lemma entry_range (hg : IsConstruction g) (hi : i < R) (c : ℕ) :
    c+1 ≤ g i c + bound R ∧ g i c ≤ c+1+bound R := by
  have := err_step hg i c
  have := err_low hg hi c
  have := err_low hg hi (c+1)
  omega

lemma isolate (hg : IsConstruction g) (hi : i < R) (hc : bound R < c)
    (ha : ℕ) (hh : ha ≤ bound R) (d : ℕ)
    (he : 2*sumPrefix g i d = c*(c+1)+ha) : d = c := by
  have e := err_eq hg i d
  have h2 := err_low hg hi d
  rcases lt_trichotomy d c with lt|eq|lt
  · have hm := Nat.mul_le_mul_right c (show d+1 ≤ c from lt)
    have hl := Nat.mul_le_mul_left d (show d+1 ≤ c from lt)
    nlinarith only [he,e,h2,hc,hm,hl,Nat.zero_le ha]
  · exact eq
  · have h := Nat.mul_le_mul (show c+1 ≤ d from lt) (show c+2 ≤ d+1 by omega)
    nlinarith only [he,e,h,hh,hc,Nat.zero_le (err g i d)]

lemma err_ne (hg : IsConstruction g) (hji : j < i) (hc : 0 < c) : err g j c ≠ err g i c := by
  intro he
  have a := err_eq hg j c
  have b := err_eq hg i c
  exact sep hg hji hc hc (by omega)
end

section
variable {g : ℕ → ℕ → ℕ} {R i n m t x y : ℕ}

def aligned (g : ℕ → ℕ → ℕ) (i n m t : ℕ) : Prop :=
  ∀ u ≤ t, err g i (n+u) = err g i (m+u)

lemma aligned.symm (h : aligned g i n m t) : aligned g i m n t :=
  fun u hu => (h u hu).symm

lemma aligned.entry (h : aligned g i n m t) (hg : IsConstruction g)
    {u : ℕ} (hu : u < t) :
    g i (n+u) + m = g i (m+u) + n := by
  have a := err_step hg i (n+u)
  have b := err_step hg i (m+u)
  have e := h u hu.le
  have e' := h (u+1) hu
  rw [←Nat.add_assoc,←Nat.add_assoc] at e'
  omega

lemma shift_fresh (hg : IsConstruction g) (hi : i < R)
    (ht : 2*bound R + 2 ≤ t) (h : aligned g i n m t)
    (hx : Fresh (g i) (n+t) x) (hb : n+t ≤ x + bound R)
    (he : x+m = y+n) : Fresh (g i) (m+t) y := by
  refine ⟨by omega,?_⟩
  intro j hj hje
  have hu := (entry_range hg hi j).2
  have hjm : m ≤ j := by omega
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hjm
  have e := h.entry hg (show u < t by omega)
  exact hx.2 (n+u) (by omega) (by omega)

lemma available_copy (hg : IsConstruction g) (hi : i < R) (hn : 0 < n)
    (hm : bound R < m)
    (hp : ∀ j < i, err g j n = err g j m) (he : 2*x = m*(m+1)+err g i n) :
    Available g i x := by
  intro j hj d _ hd
  rw [←hd] at he
  have e := isolate hg (hj.trans hi) hm _ (err_low hg hi n) d he
  subst d
  have a := err_eq hg j m
  have b := hp j hj
  exact err_ne hg hj hn (by omega)
end

section
variable {g : ℕ → ℕ → ℕ} {R i n m t x y : ℕ}

lemma least_target (hg : IsConstruction g) (i : ℕ) {c : ℕ} (hc : Even c) :
    IsLeast {x | Fresh (g i) c x} (g i (c+1)) ∧
    IsLeast {x | Helper g i c (g i (c+1)) x} (g i c) := by
  obtain ⟨b,hb⟩ := hc
  obtain ⟨k,least,sel,e⟩ := hg i b
  rw [hb,←two_mul,e]
  exact ⟨least,sel⟩

lemma copy_k (hg : IsConstruction g) (hi : i < R)
    (ht : 2*bound R + 2 ≤ t) (h : aligned g i n m t)
    (hn : Even (n+t)) (hm : Even (m+t)) :
    g i (m+t+1)+n ≤ g i (n+t+1)+m := by
  let x := g i (n+t+1)
  have he : n+t+1+1 ≤ x+bound R := (entry_range hg hi (n+t+1)).1
  let y := x+m-n
  have hf := shift_fresh hg hi ht h (show Fresh (g i) (n+t) x from
    (least_target hg i hn).1.1) (by omega) (show x+m = y+n by unfold y; omega)
  have := (least_target hg i hm).1.2 hf
  change g i (m+t+1)+n ≤ x+m
  unfold y at this
  omega

lemma eq_k (hg : IsConstruction g) (hi : i < R)
    (ht : 2*bound R + 2 ≤ t) (h : aligned g i n m t)
    (hn : Even (n+t)) (hm : Even (m+t)) :
    g i (n+t+1)+m = g i (m+t+1)+n :=
  le_antisymm (copy_k hg hi ht h.symm hm hn) (copy_k hg hi ht h hn hm)

lemma copy_x (hg : IsConstruction g) (hi : i < R)
    (ht : 2*bound R + 2 ≤ t) (h : aligned g i n m t)
    (hn : Even (n+t)) (hm : Even (m+t))
    (prior : ∀ j < i, aligned g j n m (t+2)) :
    g i (m+t)+n ≤ g i (n+t)+m := by
  let x := g i (n+t)
  have he : n+t+1 ≤ x+bound R := (entry_range hg hi (n+t)).1
  let y := x+m-n
  have ey : g i (n+t)+m = y+n := show x+m=y+n by unfold y; omega
  have hf := shift_fresh hg hi ht h (least_target hg i hn).2.1.1 (by unfold x at he; omega) ey
  have hk := eq_k hg hi ht h hn hm
  have hne := (least_target hg i hn).2.1.2.1
  have e0 := h t le_rfl
  have e1 := err_step hg i (n+t)
  have e2 := err_step hg i (n+t+1)
  have em := err_eq hg i (m+t)
  have p1 (j : ℕ) (hj : j < i) : err g j (n+t+1) = err g j (m+t+1) := by
    simpa only [Nat.add_assoc] using prior j hj (t+1) (by omega)
  have p2 (j : ℕ) (hj : j < i) : err g j (n+t+1+1) = err g j (m+t+1+1) := by
    simpa only [Nat.add_assoc] using prior j hj (t+2) le_rfl
  have good : Helper g i (m+t) (g i (m+t+1)) y := by
    refine ⟨hf,by omega,?_,?_⟩
    · apply available_copy hg hi (by omega) (by omega) p1
      nlinarith only [em,e0,e1,ey]
    · apply available_copy hg hi (by omega) (by omega) p2
      nlinarith only [em,e0,e1,e2,ey,hk]
  have := (least_target hg i hm).2.2 good
  omega
end

section
variable {g : ℕ → ℕ → ℕ} {R i n m t : ℕ}

lemma prolong (hg : IsConstruction g) (ht : 2*bound R + 2 ≤ t)
    (hn : Even (n+t)) (hm : Even (m+t))
    (h : ∀ i < R, aligned g i n m t) :
    ∀ i < R, aligned g i n m (t+2) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have prior : ∀ j < i, aligned g j n m (t+2) :=
      fun j hj => ih j hj (hj.trans hi)
    have h1 := copy_x hg hi ht (h i hi) hn hm prior
    have h2 := copy_x hg hi ht (h i hi).symm hm hn (fun j hj => (prior j hj).symm)
    have hk := eq_k hg hi ht (h i hi) hn hm
    have e0 := h i hi t le_rfl
    have a1 := err_step hg i (n+t)
    have a2 := err_step hg i (m+t)
    have b1 := err_step hg i (n+t+1)
    have b2 := err_step hg i (m+t+1)
    intro u hu
    rcases (show u ≤ t ∨ u = t+1 ∨ u = t+1+1 by omega) with l|rfl|rfl
    · exact h i hi u l
    · rw [←Nat.add_assoc,←Nat.add_assoc]
      omega
    · rw [←Nat.add_assoc,←Nat.add_assoc,←Nat.add_assoc m,←Nat.add_assoc m]
      omega

lemma forever (hg : IsConstruction g) (hn : Even n) (hm : Even m)
    (h : ∀ i < R, aligned g i n m (2*bound R+2)) :
    ∀ i < R, ∀ u, err g i (n+u) = err g i (m+u) := by
  have hp (s : ℕ) : ∀ i < R, aligned g i n m (2*bound R+2+2*s) := by
    induction s with
    | zero => simpa
    | succ s ih =>
      rw [Nat.mul_succ,←Nat.add_assoc]
      have ht : Even (2*bound R+2+2*s) := ⟨bound R+1+s,by ring⟩
      exact prolong hg (by omega) (hn.add ht) (hm.add ht) ih
  intro i hi u
  exact hp u i hi u (by omega)
end

section
variable {g : ℕ → ℕ → ℕ}

def states (R : ℕ) := ((bound R+1)^(2*bound R+3))^R

lemma repeat_word (hg : IsConstruction g) (R : ℕ) :
    ∃ a b : ℕ, a < b ∧ b ≤ states R ∧
      ∀ i < R, aligned g i (2*a) (2*b) (2*bound R+2) := by
  let f : Fin (states R+1) → Fin R → Fin (2*bound R+3) → Fin (bound R+1) :=
    fun a i u => ⟨err g i (2*a.val+u.val),Nat.lt_succ_iff.mpr (err_low hg i.isLt _)⟩
  have hc : Fintype.card (Fin R → Fin (2*bound R+3) → Fin (bound R+1)) <
      Fintype.card (Fin (states R+1)) := by
    rw [Fintype.card_fin (states R+1), Fintype.card_fun, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    unfold states
    exact Nat.lt_succ_self _
  obtain ⟨x,y,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  obtain ⟨a,b,hab,eq⟩ : ∃ a b : Fin (states R+1), a < b ∧ f a = f b := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨x,y,h,he⟩
    · exact ⟨y,x,h,he.symm⟩
  refine ⟨a.val,b.val,hab,Nat.le_of_lt_succ b.isLt,?_⟩
  intro i hi u hu
  exact congrArg Fin.val (congrFun (congrFun eq ⟨i,hi⟩) ⟨u,Nat.lt_succ_iff.mpr hu⟩)

/-- The periodic displacement and the entry translated by the period
hold from the same starting column, simultaneously in every earlier row. -/
theorem periodic (hg : IsConstruction g) (R : ℕ) :
    ∃ N p : ℕ, Even N ∧ Even p ∧ 0 < p ∧ N+p ≤ 2*states R ∧
      ∀ i < R, ∀ c ≥ N,
        err g i (c+p) = err g i c ∧ g i (c+p) = g i c+p := by
  obtain ⟨a,b,hab,hb,hs⟩ := repeat_word hg R
  let p := 2*(b-a)
  have he := forever hg (even_two_mul a) (even_two_mul b) hs
  have eq (i : ℕ) (hi : i < R) (c : ℕ) (hc : 2*a ≤ c) :
      err g i (c+p) = err g i c := by
    have := he i hi (c-2*a)
    rw [show 2*a+(c-2*a) = c by omega,show 2*b+(c-2*a) = c+p by unfold p; omega] at this
    exact this.symm
  refine ⟨2*a,p,even_two_mul a,even_two_mul (b-a),by unfold p; omega,by unfold p; omega,?_⟩
  intro i hi c hc
  have e1 := eq i hi c hc
  have e2 := eq i hi (c+1) (by omega)
  rw [show c+1+p = c+p+1 by omega] at e2
  have h1 := err_step hg i (c+p)
  have h2 := err_step hg i c
  exact ⟨e1,by omega⟩
end

end
end Grass

theorem OMA.solution : OMA.R_oeis_a399898_R1_H2_R1.H1 := by
  intro g hg B
  obtain ⟨N,p,hn,he,hp,hb,h⟩ := Grass.periodic hg B
  exact ⟨N,p,hn,he,hp,hb,fun i hi c hc => (h i hi c hc).1⟩
