import OMAStatements.S_arxiv_2008_00573

-- Reduction arxiv-2008.00573.R3 of On the degree sequences of dual graphs on surfaces
-- Credit: @Cameron-Lyons

/-!
# A criterion for degree pairs using incidence rectangles

Based on the local Euler condition of Edmonds, in the form of Theorem 3.1
of Boros, Gurvich, Milanič and Vičič, arXiv 2008.00573. We also handle
the nonorientability requirement of their Conjecture 2. The parity and
link repair arguments below are included in full.

Each edge gives a square of four flags. The two involutions p,q change
the incident face and vertex respectively. The labels v,f allow loops
and repeated incidences. The number of flags with each label pair must
be even. The three Boolean tests express the connectivity of each local
graph and of the entire incidence graph. No rotation systems are given.

For odd Euler characteristic these conditions suffice. For even Euler
characteristic require one further witness. Partially pair some flags
of identical labels so that the squares with these extra pairs cannot
be two-colored. This only requires a single odd circuit. For example,
a square with both labels constant needs just a pair on its diagonal.

Complete the matching arbitrarily on the remaining flags in each class.
At duplicate links, re-pair two corners to coalesce them. Either way of
reconnecting respects the other links or one of them does. No new coloring
can appear because the links being merged were distinct. Count invariant
Boolean tests to terminate. Finally, on any oriented flag map, two-step
moves permute the positive flags. Their signs give the Euler parity test.

The two open steps ask for incidence data in the two parity classes.
-/

namespace OMA.R_arxiv_2008_00573_R3

open OMA.S_arxiv_2008_00573 Finset

section

/-!
## Repairing two alternating cycles at once

We use Boolean tests constant along the two matchings to detect distinct
cycles. The cancellation argument works in characteristic two for these
tests and over the integers for a putative two-coloring.
-/

variable {X : Type} [Fintype X] {p b : X → X} {a : X}

/-- A sum that cancels along one matching and all but one pair of the other
must also cancel on the last pair. -/
theorem cancel_pair {G : Type} [AddCommGroup G] (w : X → G)
    (hp : Function.Involutive p) (hpf : ∀ x, p x ≠ x)
    (hb : Function.Involutive b) (hbf : ∀ x, b x ≠ x)
    (hw : ∀ x, w x + w (p x) = 0)
    (h : ∀ x, x ≠ a → x ≠ b a → w x + w (b x) = 0) :
    w a + w (b a) = 0 := by
  classical
  have hz : ∑ x, w x = 0 :=
    sum_involution (fun x _ => p x) (fun x _ => hw x) (fun x _ _ => hpf x)
      (fun _ _ => mem_univ _) (fun x _ => hp x)
  have hh : ∑ x ∈ univ.filter (fun x => ¬ (x = a ∨ x = b a)), w x = 0 := by
    refine sum_involution (fun x _ => b x) ?_ (fun x _ _ => hbf x) ?_ (fun x _ => hb x)
    · intro x hx
      simp only [mem_filter, not_or] at hx
      exact h x hx.2.1 hx.2.2
    · intro x hx
      simp only [mem_filter, mem_univ, true_and, not_or] at hx ⊢
      exact ⟨fun e => hx.2 (by rw [← e, hb x]), fun e => hx.1 (hb.injective e)⟩
  have hu : univ.filter (fun x => x = a ∨ x = b a) = {a,b a} := by
    ext; simp
  have hsum := sum_filter_add_sum_filter_not univ (fun x => x = a ∨ x = b a) w
  rw [hu, sum_pair (hbf a).symm, hh, hz, add_zero] at hsum
  exact hsum

/-- A test propagated along every edge except a single pair also agrees there. -/
theorem local_equal (hp : Function.Involutive p) (hpf : ∀ x, p x ≠ x)
    (hb : Function.Involutive b) (hbf : ∀ x, b x ≠ x)
    (f : X → Bool) (hfp : ∀ x, f (p x) = f x) (hfb : ∀ x, f (b x) = f x)
    (u : X → Bool) (hup : ∀ x, u (p x) = u x)
    (hub : ∀ x, f x = f a → x ≠ a → x ≠ b a → u (b x) = u x) :
    u (b a) = u a := by
  by_contra hne
  let w := fun x => if f x = f a ∧ u x = u a then (1 : ZMod 2) else 0
  have htwo : (1 : ZMod 2) + 1 = 0 := by decide
  have hw : w a + w (b a) = 0 := by
    apply cancel_pair w hp hpf hb hbf
    · intro x
      simp only [w, hfp, hup]
      split <;> simp [htwo]
    · intro x hx hy
      by_cases h : f x = f a
      · simp only [w, hfb, hub x h hx hy]
        split <;> simp [htwo]
      · simp [w, hfb, h]
  simp [w, hne] at hw

/-- The analogous conclusion for alternating signs on the edges. -/
theorem local_opposite (hp : Function.Involutive p) (hpf : ∀ x, p x ≠ x)
    (hb : Function.Involutive b) (hbf : ∀ x, b x ≠ x)
    (f : X → Bool) (hfp : ∀ x, f (p x) = f x) (hfb : ∀ x, f (b x) = f x)
    (u : X → Bool) (hup : ∀ x, u (p x) ≠ u x)
    (hub : ∀ x, f x = f a → x ≠ a → x ≠ b a → u (b x) ≠ u x) :
    u (b a) ≠ u a := by
  intro he
  let s := fun v : Bool => if v then (1 : ℤ) else -1
  have hs : ∀ i j, j ≠ i → s i + s j = 0 := by decide
  let w := fun x => if f x = f a then s (u x) else 0
  have hw : w a + w (b a) = 0 := by
    apply cancel_pair w hp hpf hb hbf
    · intro x
      simp only [w, hfp]
      split
      · exact hs _ _ (hup x)
      · simp
    · intro x hx hy
      simp only [w, hfb]
      split
      · next h => exact hs _ _ (hub x h hx hy)
      · simp
  simp only [w, hfb, he, if_true] at hw
  cases h : u a <;> simp [h, s] at hw

end

section

variable {X : Type} {b c : X → X} {a z : X}

/-- Reconnect two pairs by conjugating with the transposition of two flags. -/
theorem re_pair (hb : Function.Involutive b) (hbf : ∀ x, b x ≠ x)
    (haz : a ≠ z) (_hbz : b a ≠ z) :
    ∃ c : X → X, Function.Involutive c ∧ (∀ x, c x ≠ x) ∧
      c a = z ∧ c (b a) = b z ∧
      ∀ x, x ≠ a → x ≠ b a → x ≠ z → x ≠ b z → c x = b x := by
  classical
  let s := Equiv.swap (b a) z
  have hi : Function.Involutive s := Equiv.swap_apply_self _ _
  have hsa : s a = a := Equiv.swap_apply_of_ne_of_ne (hbf a).symm haz
  have hsb : s (b z) = b z :=
    Equiv.swap_apply_of_ne_of_ne (fun e => haz (hb.injective e.symm)) (hbf z)
  refine ⟨fun x => s (b (s x)), ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [hi _, hb _]
  · intro x he
    apply hbf (s x)
    simpa only [hi _] using congrArg s he
  · simp only [hsa]; exact Equiv.swap_apply_left _ _
  · simp only [show s (b a) = z from Equiv.swap_apply_left _ _]
    exact hsb
  · intro x h1 h2 h3 h4
    simp only [show s x = x from Equiv.swap_apply_of_ne_of_ne h2 h3]
    exact Equiv.swap_apply_of_ne_of_ne (fun e => h1 (hb.injective e))
      (fun h => h4 (by rw [← h, hb x]))

theorem close_pair (hb : Function.Involutive b)
    (hca : c a = z) (hcb : c (b a) = b z)
    (hoff : ∀ x, x ≠ a → x ≠ b a → x ≠ z → x ≠ b z → c x = b x)
    (u : X → Bool) (hc : ∀ x, u (c x) = u x)
    (ha : u (b a) = u a) : ∀ x, u (b x) = u x := by
  have hz : u z = u a := by rw [← hca, hc]
  have hw : u (b z) = u a := by rw [← hcb, hc, ha]
  intro x
  by_cases h1 : x = a
  · exact h1.symm ▸ ha
  by_cases h2 : x = b a
  · rw [h2, hb a, ha]
  by_cases h3 : x = z
  · rw [h3, hw, hz]
  by_cases h4 : x = b z
  · rw [h4, hb z, hz, hw]
  rw [← hoff x h1 h2 h3 h4, hc]

/-- If the labels of a and z coincide, the change respects those labels. -/
theorem re_pair_label {Y : Type} (hc : Function.Involutive c)
    (hca : c a = z) (hcb : c (b a) = b z)
    (hoff : ∀ x, x ≠ a → x ≠ b a → x ≠ z → x ≠ b z → c x = b x)
    (v : X → Y) (hv : ∀ x, v (b x) = v x)
    (haz : v a = v z) : ∀ x, v (c x) = v x := by
  intro x
  by_cases h1 : x = a
  · rw [h1, hca, haz]
  by_cases h2 : x = b a
  · rw [h2, hcb, hv, hv, haz]
  by_cases h3 : x = z
  · rw [h3, ← hca, hc a, hca, haz]
  by_cases h4 : x = b z
  · rw [h4, ← hcb, hc (b a), hcb, hv, hv, haz]
  rw [hoff x h1 h2 h3 h4, hv]

variable [Fintype X] {p q : X → X}

/-- The two old pairs are in separate p-cycles, so either reconnection
preserves every p-cycle and cannot restore a lost two-coloring. -/
theorem keep_first (hp : Function.Involutive p) (hpf : ∀ x, p x ≠ x)
    (hb : Function.Involutive b) (hbf : ∀ x, b x ≠ x)
    (hca : c a = z) (hcb : c (b a) = b z)
    (hoff : ∀ x, x ≠ a → x ≠ b a → x ≠ z → x ≠ b z → c x = b x)
    (f : X → Bool) (hfp : ∀ x, f (p x) = f x) (hfb : ∀ x, f (b x) = f x)
    (hsep : f a ≠ f z) :
    (∀ u : X → Bool, (∀ x, u (p x) = u x) → (∀ x, u (c x) = u x) →
      ∀ x, u (b x) = u x) ∧
    (∀ u : X → Bool, (∀ x, u (p x) ≠ u x) → (∀ x, u (c x) ≠ u x) →
      ∀ x, u (b x) ≠ u x) := by
  have away : ∀ x, f x = f a → x ≠ a → x ≠ b a → c x = b x := by
    intro x h h1 h2
    apply hoff x h1 h2
    · intro E; exact hsep (h.symm.trans (congrArg f E))
    · intro E; exact hsep (by rw [← h, E, hfb])
  constructor
  · intro u hup huc
    apply close_pair hb hca hcb hoff u huc
    apply local_equal hp hpf hb hbf f hfp hfb u hup
    intro x h h1 h2
    rw [← away x h h1 h2, huc]
  · intro u hup huc
    have ha : u (b a) ≠ u a := by
      apply local_opposite hp hpf hb hbf f hfp hfb u hup
      intro x h h1 h2
      rw [← away x h h1 h2]
      exact huc x
    have hz : u (b z) ≠ u z := by
      apply local_opposite hp hpf hb hbf f hfp hfb u hup
      intro x h h1 h2
      have e : c x = b x := by
        apply hoff x _ _ h1 h2
        · intro E; exact hsep (by rw [← E,h])
        · intro E; exact hsep (by rw [← h, E, hfb])
      rw [← e]; exact huc x
    intro x
    by_cases h1 : x = a
    · rw [h1]; exact ha
    by_cases h2 : x = b a
    · rw [h2, hb a]; exact ha.symm
    by_cases h3 : x = z
    · rw [h3]; exact hz
    by_cases h4 : x = b z
    · rw [h4, hb z]; exact hz.symm
    rw [← hoff x h1 h2 h3 h4]
    exact huc x

end

section

variable {X : Type} [Fintype X] {p q b : X → X} {a z : X}

/-- If one reconnection cuts a q-cycle, the other leaves it whole. -/
theorem choose_join (hq : Function.Involutive q) (hqf : ∀ x, q x ≠ x)
    (hb : Function.Involutive b) (hbf : ∀ x, b x ≠ x)
    (haz : a ≠ z) (hbz : b a ≠ z) :
    ∃ (y : X) (c : X → X), (y = z ∨ y = b z) ∧
      Function.Involutive c ∧ (∀ x, c x ≠ x) ∧
      c a = y ∧ c (b a) = b y ∧
      (∀ x, x ≠ a → x ≠ b a → x ≠ y → x ≠ b y → c x = b x) ∧
      (∀ u : X → Bool, (∀ x, u (q x) = u x) → (∀ x, u (c x) = u x) →
        ∀ x, u (b x) = u x) := by
  classical
  obtain ⟨c, hc, hcf, hca, hcb, hoff⟩ := re_pair hb hbf haz hbz
  by_cases h : ∀ u : X → Bool, (∀ x, u (q x) = u x) → (∀ x, u (c x) = u x) →
      u (b a) = u a
  · refine ⟨z,c,Or.inl rfl,hc,hcf,hca,hcb,hoff,?_⟩
    intro u hu hv
    exact close_pair hb hca hcb hoff u hv (h u hu hv)
  push Not at h
  obtain ⟨f,hfq,hfc,hne⟩ := h
  obtain ⟨d,hd,hdf,hda,hdb,hdout⟩ := re_pair hb hbf
    (show a ≠ b z from fun e => hbz (by rw [e, hb z]))
    (show b a ≠ b z from fun e => haz (hb.injective e))
  refine ⟨b z,d,Or.inr rfl,hd,hdf,hda,hdb,hdout,?_⟩
  intro u hu hv
  apply close_pair hb hda hdb hdout u hv
  have eq : u (c a) = u a := by
    apply local_equal hq hqf hc hcf f hfq hfc u hu
    intro x hfx hxa hxc
    have h1 : x ≠ b a := fun e => hne (e ▸ hfx)
    have h2 : x ≠ z := hca ▸ hxc
    have h3 : x ≠ b z := by
      intro e
      apply hne
      rw [← hfx, e, ← hcb, hfc]
    rw [hoff x hxa h1 h2 h3, ← hdout x hxa h1 h3 (by rw [hb z]; exact h2), hv]
  rw [hca] at eq
  rw [← hv (b a), hdb, hb z, eq]

/-- In the successful change the space of Boolean tests invariant on p-links
strictly decreases, that on q-links does not grow, and every new alternating
sign assignment is an old one. -/
theorem improve_join {Y : Type} (L : X → Y)
    (hp : Function.Involutive p) (hpf : ∀ x, p x ≠ x)
    (hq : Function.Involutive q) (hqf : ∀ x, q x ≠ x)
    (hb : Function.Involutive b) (hbf : ∀ x, b x ≠ x) (hL : ∀ x, L (b x) = L x)
    (f : X → Bool) (hfp : ∀ x, f (p x) = f x) (hfb : ∀ x, f (b x) = f x)
    (haz : L a = L z) (hsep : f a ≠ f z) :
    ∃ c : X → X, Function.Involutive c ∧ (∀ x, c x ≠ x) ∧ (∀ x, L (c x) = L x) ∧
      (¬ ∀ x, f (c x) = f x) ∧
      (∀ u : X → Bool, (∀ x, u (p x) = u x) → (∀ x, u (c x) = u x) →
        ∀ x, u (b x) = u x) ∧
      (∀ u : X → Bool, (∀ x, u (q x) = u x) → (∀ x, u (c x) = u x) →
        ∀ x, u (b x) = u x) ∧
      (∀ u : X → Bool, (∀ x, u (p x) ≠ u x) → (∀ x, u (c x) ≠ u x) →
        ∀ x, u (b x) ≠ u x) := by
  obtain ⟨y,c,hy,hc,hcf,hca,hcb,hoff,hqkeep⟩ := choose_join hq hqf hb hbf
    (show a ≠ z from fun e => hsep (congrArg f e))
    (show b a ≠ z from fun e => hsep (by rw [← e,hfb]))
  have hLy : L a = L y := by rcases hy with rfl|rfl <;> simp [hL,haz]
  have hfy : f a ≠ f y := by rcases hy with rfl|rfl <;> simpa only [hfb] using hsep
  obtain ⟨hkeep,hsign⟩ := keep_first hp hpf hb hbf hca hcb hoff f hfp hfb hfy
  refine ⟨c,hc,hcf,re_pair_label hc hca hcb hoff L hL hLy,?_,hkeep,hqkeep,hsign⟩
  intro h
  exact hfy (by rw [← hca,h])

end

section

variable {X Y : Type} [Fintype X] {p q b : X → X}

/-- At a minimum, every Boolean test constant on a link is constant on
each incidence class. -/
theorem at_minimum (L : X → Y)
    (hp : Function.Involutive p) (hpf : ∀ x, p x ≠ x)
    (hq : Function.Involutive q) (hqf : ∀ x, q x ≠ x)
    (hb : Function.Involutive b) (hbf : ∀ x, b x ≠ x) (hL : ∀ x, L (b x) = L x)
    (B : Finset (X → X))
    (hgood : ∀ c : X → X, Function.Involutive c → (∀ x, c x ≠ x) → (∀ x, L (c x) = L x) →
      (∀ u : X → Bool, (∀ x, u (p x) ≠ u x) → (∀ x, u (q x) ≠ u x) →
        (∀ x, u (c x) ≠ u x) → ∀ x, u (b x) ≠ u x) → c ∈ B)
    (T : (X → X) → (X → X) → Finset (X → Bool))
    (hT : ∀ r c u, u ∈ T r c ↔ (∀ x, u (r x) = u x) ∧ (∀ x, u (c x) = u x))
    (hmin : ∀ c ∈ B, (T p b).card + (T q b).card ≤ (T p c).card + (T q c).card)
    (f : X → Bool) (hfp : ∀ x, f (p x) = f x) (hfb : ∀ x, f (b x) = f x)
    (a z : X) (haz : L a = L z) : f a = f z := by
  by_contra hsep
  obtain ⟨c,hc,hcf,hLc,hnot,hp',hq',hsg⟩ :=
    improve_join L hp hpf hq hqf hb hbf hL f hfp hfb haz hsep
  have hB := hgood c hc hcf hLc (fun u hup _ => hsg u hup)
  have ltp : (T p c).card < (T p b).card := by
    apply card_lt_card
    constructor
    · intro u hu
      rw [hT] at hu ⊢
      exact ⟨hu.1,hp' u hu.1 hu.2⟩
    · intro h
      exact hnot (((hT _ _ _).1 (h ((hT _ _ _).2 ⟨hfp,hfb⟩))).2)
  have leq : (T q c).card ≤ (T q b).card := by
    apply card_le_card
    intro u hu
    rw [hT] at hu ⊢
    exact ⟨hu.1,hq' u hu.1 hu.2⟩
  exact (Nat.not_le_of_lt (Nat.add_lt_add_of_lt_of_le ltp leq)) (hmin c hB)

/-- Optimize over matchings that introduce no new two-colorings. -/
theorem join_links (L : X → Y)
    (hp : Function.Involutive p) (hpf : ∀ x, p x ≠ x)
    (hq : Function.Involutive q) (hqf : ∀ x, q x ≠ x)
    (hb : Function.Involutive b) (hbf : ∀ x, b x ≠ x) (hL : ∀ x, L (b x) = L x) :
    ∃ c : X → X, Function.Involutive c ∧ (∀ x, c x ≠ x) ∧ (∀ x, L (c x) = L x) ∧
      (∀ u : X → Bool, (∀ x, u (p x) ≠ u x) → (∀ x, u (q x) ≠ u x) →
        (∀ x, u (c x) ≠ u x) → ∀ x, u (b x) ≠ u x) ∧
      (∀ f : X → Bool, (∀ x, f (p x) = f x) → (∀ x, f (c x) = f x) →
        ∀ a z, L a = L z → f a = f z) ∧
      (∀ f : X → Bool, (∀ x, f (q x) = f x) → (∀ x, f (c x) = f x) →
        ∀ a z, L a = L z → f a = f z) := by
  classical
  let B := univ.filter fun c : X → X =>
    Function.Involutive c ∧ (∀ x, c x ≠ x) ∧ (∀ x, L (c x) = L x) ∧
      (∀ u : X → Bool, (∀ x, u (p x) ≠ u x) → (∀ x, u (q x) ≠ u x) →
        (∀ x, u (c x) ≠ u x) → ∀ x, u (b x) ≠ u x)
  let T := fun r c : X → X => univ.filter fun u : X → Bool =>
    (∀ x, u (r x) = u x) ∧ (∀ x, u (c x) = u x)
  have hT : ∀ r c u, u ∈ T r c ↔ (∀ x, u (r x) = u x) ∧ (∀ x, u (c x) = u x) := by
    intros; simp [T]
  have hne : B.Nonempty :=
    ⟨b, mem_filter.mpr ⟨mem_univ _,hb,hbf,hL,fun _ _ _ h => h⟩⟩
  obtain ⟨c,hc,hmin⟩ := exists_min_image B (fun c => (T p c).card + (T q c).card) hne
  obtain ⟨hi,hf,hl,hs⟩ := (mem_filter.mp hc).2
  refine ⟨c,hi,hf,hl,hs,?_,?_⟩
  · refine at_minimum L hp hpf hq hqf hi hf hl B ?_ T hT hmin
    intro d hd hdf hld hsd
    exact mem_filter.mpr ⟨mem_univ _,hd,hdf,hld,fun u h1 h2 h3 => hs u h1 h2 (hsd u h1 h2 h3)⟩
  · refine at_minimum L hq hqf hp hpf hi hf hl B ?_ T hT ?_
    · intro d hd hdf hld hsd
      exact mem_filter.mpr ⟨mem_univ _,hd,hdf,hld,fun u h1 h2 h3 => hs u h1 h2 (hsd u h2 h1 h3)⟩
    · intro d hd
      rw [Nat.add_comm, Nat.add_comm (T q d).card]
      exact hmin d hd

end

section

variable {X Y : Type} [Fintype X] [DecidableEq Y]

/-- A matching on all but one point cannot exist on an even fiber. -/
theorem other_fixed {b : X → X} (L : X → Y) (hb : Function.Involutive b)
    (hL : ∀ x, L (b x) = L x) (a : X) (ha : b a = a)
    (he : Even (univ.filter fun x => L x = L a).card) :
    ∃ z, z ≠ a ∧ L z = L a ∧ b z = z := by
  classical
  by_contra! h
  let U := univ.filter fun x => L x = L a
  have hua : a ∈ U := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have hz : ∑ _x ∈ U.erase a, (1 : ZMod 2) = 0 := by
    refine sum_involution (fun x _ => b x) (fun _ _ => by decide) ?_ ?_ (fun x _ => hb x)
    · intro x hx _
      obtain ⟨h1,h2⟩ := mem_erase.mp hx
      exact h x h1 (mem_filter.mp h2).2
    · intro x hx
      obtain ⟨h1,h2⟩ := mem_erase.mp hx
      exact mem_erase.mpr ⟨fun e => h1 (hb.injective (e.trans ha.symm)),
        mem_filter.mpr ⟨mem_univ _,(hL x).trans (mem_filter.mp h2).2⟩⟩
  have hm : ∑ _x ∈ U, (1 : ZMod 2) = 0 := by
    obtain ⟨k,hk⟩ := he
    change U.card = k + k at hk
    rw [sum_const, hk, add_smul, ← smul_add]
    rw [show (1 : ZMod 2) + 1 = 0 from by decide,smul_zero]
  have ht := add_sum_erase U (fun _ => (1 : ZMod 2)) hua
  rw [hm,hz, add_zero] at ht
  exact one_ne_zero ht

/-- Complete a partial pairing while keeping every prescribed pair. -/
theorem complete_pairs (L : X → Y) (he : ∀ a, Even (univ.filter fun x => L x = L a).card)
    (b : X → X) (hb : Function.Involutive b) (hL : ∀ x, L (b x) = L x) :
    ∃ c : X → X, Function.Involutive c ∧ (∀ x, c x ≠ x) ∧ (∀ x, L (c x) = L x) ∧
      ∀ x, b x ≠ x → c x = b x := by
  classical
  let B := univ.filter fun c : X → X =>
    Function.Involutive c ∧ (∀ x, L (c x) = L x) ∧ ∀ x, b x ≠ x → c x = b x
  let F := fun c : X → X => univ.filter fun x => c x = x
  have hne : B.Nonempty := ⟨b,mem_filter.mpr ⟨mem_univ _,hb,hL,fun _ _ => rfl⟩⟩
  obtain ⟨c,hc,hmin⟩ := exists_min_image B (fun c => (F c).card) hne
  obtain ⟨hi,hl,hext⟩ := (mem_filter.mp hc).2
  refine ⟨c,hi,?_,hl,hext⟩
  intro a ha
  obtain ⟨z,hza,hzl,hz⟩ := other_fixed L hi hl a ha (he a)
  let d := fun x => if x = a then z else if x = z then a else c x
  have hda : d a = z := by simp [d]
  have hdz : d z = a := by simp [d,hza]
  have hdo : ∀ x, c x ≠ x → d x = c x := by
    intro x hx
    have h1 : x ≠ a := fun e => hx (e.symm ▸ ha)
    have h2 : x ≠ z := fun e => hx (e.symm ▸ hz)
    simp [d,h1,h2]
  have hsub : d ∈ B := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_,?_,?_⟩
    · intro x
      by_cases h1 : x = a
      · rw [h1,hda,hdz]
      by_cases h2 : x = z
      · rw [h2,hdz,hda]
      have h3 : c x ≠ a := fun e => h1 (hi.injective (e.trans ha.symm))
      have h4 : c x ≠ z := fun e => h2 (hi.injective (e.trans hz.symm))
      simp [d,h1,h2,h3,h4,hi x]
    · intro x
      by_cases h1 : x = a
      · rw [h1,hda,hzl]
      by_cases h2 : x = z
      · rw [h2,hdz,hzl]
      simp [d,h1,h2,hl]
    · intro x hx
      rw [hdo x (by rw [hext x hx]; exact hx), hext x hx]
  apply (Nat.not_lt_of_le (hmin d hsub))
  apply card_lt_card
  constructor
  · intro x hx
    obtain ⟨h1,h2⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨h1,?_⟩
    by_contra h
    exact h ((hdo x h).symm.trans h2)
  · intro h
    exact hza (hda.symm.trans (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ a,ha⟩))).2)

end

section

open Equiv Equiv.Perm

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The fixed points count as cycles of length one. -/
theorem sign_labeled (σ : Perm X) (L : X → Y) (hl : Function.Surjective L)
    (h : ∀ x y, L x = L y ↔ σ.SameCycle x y) :
    Perm.sign σ = (-1 : ℤˣ) ^ (Fintype.card X + Fintype.card Y) := by
  classical
  have hs : ∀ s : Finset Y, ∃ τ : Perm X,
      (∀ x, τ x = if L x ∈ s then σ x else x) ∧
      Perm.sign τ = (-1 : ℤˣ) ^ ((univ.filter fun x => L x ∈ s).card + s.card) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1,by simp,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨τ,hτ,ht⟩ := ih
      obtain ⟨a,ha⟩ := hl i
      let D := univ.filter fun x => L x = i
      have hD : ∀ x, x ∈ D ↔ σ.SameCycle a x := by
        intro x
        simp only [D,mem_filter,mem_univ,true_and,← h,ha]
        exact eq_comm
      have sc : Perm.sign (σ.cycleOf a) = (-1 : ℤˣ) ^ (D.card + 1) := by
        by_cases hx : σ a = a
        · have hd : D = {a} := by
            ext x
            rw [hD,mem_singleton]
            exact ⟨fun t => (t.eq_of_left hx).symm,fun e => e ▸ SameCycle.refl _ _⟩
          rw [(cycleOf_eq_one_iff σ).mpr hx,hd]
          simp
        · have hd : (σ.cycleOf a).support = D := by
            ext x
            rw [mem_support,hD]
            constructor
            · intro h1
              by_contra h2
              exact h1 (cycleOf_apply_of_not_sameCycle h2)
            · intro h1
              rw [h1.cycleOf_apply]
              exact fun e => hx (h1.apply_eq_self_iff.mpr e)
          rw [(isCycle_cycleOf σ hx).sign,hd,pow_succ, mul_neg_one]
      refine ⟨τ * σ.cycleOf a,?_,?_⟩
      · intro x
        rw [mul_apply,hτ]
        by_cases e : L x = i
        · have hc := (h a x).1 (ha.trans e.symm)
          have hle : L (σ x) = L x := ((h x (σ x)).2 (SameCycle.refl σ x).apply_right).symm
          rw [hc.cycleOf_apply,hle,e,if_neg hi, if_pos (mem_insert_self ..)]
        · have hn : ¬ σ.SameCycle a x := fun he => e (((h a x).2 he).symm.trans ha)
          rw [cycleOf_apply_of_not_sameCycle hn]
          simp [e]
      · have huv : (univ.filter fun x => L x ∈ insert i s) =
            D ∪ (univ.filter fun x => L x ∈ s) := by
          ext; simp [D]
        have hd : Disjoint D (univ.filter fun x => L x ∈ s) := by
          rw [disjoint_left]
          intro x hx hy
          exact hi (((mem_filter.mp hx).2) ▸ (mem_filter.mp hy).2)
        rw [map_mul,ht,sc,← pow_add,huv,card_union_of_disjoint hd,card_insert_of_notMem hi]
        congr 1
        omega
  obtain ⟨τ,hτ,ht⟩ := hs univ
  have h' : τ = σ := by ext x; simp [hτ]
  simpa [h'] using ht

end

section

open Equiv Equiv.Perm

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {p q : X → X} {s : X → Bool}

/-- Walking two steps in a bicolored component gives a permutation of
the positive flags, with one cycle for each label. -/
theorem sign_links (hp : Function.Involutive p) (hq : Function.Involutive q)
    (hsp : ∀ x, s (p x) ≠ s x) (hsq : ∀ x, s (q x) ≠ s x)
    (L : X → Y) (hl : Function.Surjective L)
    (hlp : ∀ x, L (p x) = L x) (hlq : ∀ x, L (q x) = L x)
    (ht : ∀ f : X → Bool, (∀ x, f (p x) = f x) → (∀ x, f (q x) = f x) →
      ∀ x y, L x = L y → f x = f y) :
    ∃ σ : Perm {x // s x = true}, (∀ x, (σ x).val = p (q x.val)) ∧
      Perm.sign σ = (-1 : ℤˣ) ^ (Fintype.card {x // s x = true} + Fintype.card Y) := by
  classical
  let Z := {x // s x = true}
  have hneg : ∀ a b : Bool, a ≠ b → a = !b := by decide
  have sp : ∀ x, s (p x) = !(s x) := fun x => hneg _ _ (hsp x)
  have sq : ∀ x, s (q x) = !(s x) := fun x => hneg _ _ (hsq x)
  let σ : Perm Z :=
    { toFun := fun x => ⟨p (q x.val),by simp [sp,sq,x.property]⟩
      invFun := fun x => ⟨q (p x.val),by simp [sp,sq,x.property]⟩
      left_inv := fun x => Subtype.ext (by simp [hp _,hq _])
      right_inv := fun x => Subtype.ext (by simp [hq _,hp _]) }
  refine ⟨σ,fun _ => rfl,?_⟩
  let lift : X → Z := fun x =>
    if h : s x = true then ⟨x,h⟩ else ⟨q x,by simp [sq,h]⟩
  have back (x : Z) : lift x.val = x := by simp [lift,x.property]
  have eqq (x : X) : lift (q x) = lift x := by
    apply Subtype.ext
    cases h : s x <;> simp [lift,sq,h,hq x]
  have ep (x : X) : σ.SameCycle (lift x) (lift (p x)) := by
    cases h : s x with
    | false =>
      have he : σ (lift x) = lift (p x) := by
        apply Subtype.ext
        change p (q (lift x).val) = _
        simp [lift,h,sp,hq x]
      exact ⟨1, by simpa using he⟩
    | true =>
      have he : σ (lift (p x)) = lift x := by
        apply Subtype.ext
        change p (q (lift (p x)).val) = _
        simp [lift,h,sp,hq _,hp _]
      exact SameCycle.symm ⟨1, by simpa using he⟩
  let V := fun x : Z => L x.val
  have hV (x : Z) : V (σ x) = V x := (hlp (q x.val)).trans (hlq _)
  apply sign_labeled σ V
  · intro y
    obtain ⟨x,rfl⟩ := hl y
    refine ⟨lift x,?_⟩
    by_cases h : s x = true <;> simp [V,lift,h,hlq]
  · intro x y
    constructor
    · intro he
      let f := fun r => decide (σ.SameCycle x (lift r))
      have hfp : ∀ r, f (p r) = f r := by
        intro r
        have hiff : σ.SameCycle x (lift (p r)) ↔ σ.SameCycle x (lift r) :=
          ⟨fun v => v.trans (ep r).symm,fun v => v.trans (ep r)⟩
        simp only [f,hiff]
      have hfq : ∀ r, f (q r) = f r := fun r => by simp [f,eqq]
      have hxy := ht f hfp hfq x.val y.val he
      simpa [f,back,SameCycle.refl] using hxy
    · intro h
      obtain ⟨j,hj⟩ := h.exists_nat_pow_eq
      rw [← hj]
      clear hj
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ',mul_apply,hV]
        exact ih

omit [DecidableEq X] in
theorem half_positive (hp : Function.Involutive p) (hsp : ∀ x, s (p x) ≠ s x) :
    Fintype.card X = 2 * Fintype.card {x // s x = true} := by
  let e : {x // s x = true} ≃ {x // ¬ s x = true} :=
    { toFun := fun x => ⟨p x.val,fun h => hsp x.val (h.trans x.property.symm)⟩
      invFun := fun x => ⟨p x.val,by
        have h := hsp x.val
        have h' := x.property
        cases h1 : s x.val <;> cases h2 : s (p x.val) <;> simp_all⟩
      left_inv := fun x => Subtype.ext (hp x.val)
      right_inv := fun x => Subtype.ext (hp x.val) }
  have h := Fintype.card_subtype_compl (fun x => s x = true)
  have h' := Fintype.card_congr e
  have hle := Fintype.card_subtype_le (fun x => s x = true)
  omega

end

section

open Equiv Equiv.Perm

variable {e n m : ℕ}

/-- A two-coloring forces the Euler characteristic to be even. -/
theorem orientable_even (p q c : Flag e → Flag e)
    (hp : Function.Involutive p) (hq : Function.Involutive q) (hc : Function.Involutive c)
    (hcomm : ∀ x, p (q x) = q (p x)) (hfree : ∀ x, p (q x) ≠ x)
    (v : Flag e → Fin n) (f : Flag e → Fin m)
    (hv : Function.Surjective v) (hf : Function.Surjective f)
    (hvp : ∀ x, v (p x) = v x) (hvc : ∀ x, v (c x) = v x)
    (hfq : ∀ x, f (q x) = f x) (hfc : ∀ x, f (c x) = f x)
    (hV : ∀ u : Flag e → Bool, (∀ x, u (p x) = u x) → (∀ x, u (c x) = u x) →
      ∀ x y, v x = v y → u x = u y)
    (hF : ∀ u : Flag e → Bool, (∀ x, u (q x) = u x) → (∀ x, u (c x) = u x) →
      ∀ x y, f x = f y → u x = u y)
    (s : Flag e → Bool) (sp : ∀ x, s (p x) ≠ s x) (hsq : ∀ x, s (q x) ≠ s x)
    (sc : ∀ x, s (c x) ≠ s x) :
    Even (n + m + e) := by
  classical
  have hsz : Fintype.card {x // s x = true} = 2*e := by
    have h := half_positive hp sp
    rw [show Fintype.card (Flag e) = 4*e from Fintype.card_fin _] at h
    omega
  obtain ⟨σ,hσ,hs⟩ := sign_links hp hc sp sc v hv hvp hvc hV
  obtain ⟨τ,hτ,ht⟩ := sign_links hc hq sc hsq f hf hfc hfq (fun u hu hv => hF u hv hu)
  have hvv (x) : ((σ * τ) x).val = p (q x.val) := by
    rw [mul_apply,hσ,hτ,hc]
  have hsquare : (σ * τ) ^ 2 = 1 := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    rw [sq, mul_apply]
    change ((σ * τ) ((σ * τ) x)).val = x.val
    rw [hvv,hvv,hcomm (p (q x)),hp,hq]
  have he : IsEmpty (Function.fixedPoints (σ * τ)) := by
    constructor
    rintro ⟨x,hx⟩
    apply hfree x.val
    rw [← hvv]
    exact congrArg Subtype.val hx
  have hsg := sign_of_pow_two_eq_one hsquare
  rw [Fintype.card_eq_zero_iff.mpr he,hsz,Nat.sub_zero,Nat.mul_div_cancel_left _ (by decide),
    map_mul,hs,ht,hsz,Fintype.card_fin,Fintype.card_fin,← pow_add] at hsg
  have hunit : (-1 : ℤˣ) ^ (2 * e + n + (2 * e + m) + e) = 1 := by
    rw [pow_add,hsg,← pow_add]
    exact (show Even (e + e) from ⟨e,rfl⟩).neg_one_pow
  rcases Nat.even_or_odd (n + m + e) with h|h
  · exact h
  obtain ⟨r,hr⟩ := h
  have ho : Odd (2 * e + n + (2 * e + m) + e) := ⟨2*e+r,by omega⟩
  rw [ho.neg_one_pow] at hunit
  exact absurd hunit (by decide)

end

section

variable {e n m : ℕ}

/-- Reachability from a fixed flag is a Boolean test for the generators. -/
theorem reachable_by_tests (mv : Fin 3 → Flag e → Flag e)
    (hi : ∀ i, Function.Involutive (mv i))
    (I : Finset (Fin 3)) (x y : Flag e)
    (ht : ∀ u : Flag e → Bool, (∀ i ∈ I, ∀ z, u (mv i z) = u z) → u x = u y) :
    SameOrbit mv I x y := by
  classical
  let u := fun z => decide (SameOrbit mv I x z)
  have hu : ∀ i ∈ I, ∀ z, u (mv i z) = u z := by
    intro i hI z
    have hiff : SameOrbit mv I x (mv i z) ↔ SameOrbit mv I x z := by
      constructor
      · intro H
        exact Relation.ReflTransGen.tail H ⟨i,hI,hi i z⟩
      · intro H
        exact Relation.ReflTransGen.tail H ⟨i,hI,rfl⟩
    simp only [u,hiff]
  have he : u y = true := (ht u hu).symm.trans (decide_eq_true (show SameOrbit mv I x x from
    Relation.ReflTransGen.refl))
  exact of_decide_eq_true he

theorem orbit_label {Y : Type} {mv : Fin 3 → Flag e → Flag e}
    (L : Flag e → Y) (I : Finset (Fin 3))
    (hL : ∀ i ∈ I, ∀ z, L (mv i z) = L z) {x y} (h : SameOrbit mv I x y) :
    L x = L y := by
  induction h with
  | refl => rfl
  | tail _ t ih =>
    obtain ⟨i,hi,rfl⟩ := t
    exact ih.trans (hL i hi _).symm

theorem positive_labels {Y : Type} (L : Flag e → Y) (d : Y → ℕ)
    (hd : ∀ i, 0 < d i) (hv : ∀ i, {x | L x = i}.ncard = 2 * d i) :
    Function.Surjective L := by
  intro i
  have h : 0 < {x | L x = i}.ncard := by rw [hv i]; exact Nat.mul_pos (by decide) (hd i)
  exact (Set.ncard_pos (Set.toFinite _)).mp h

/-- Assemble a flag map from the two connected link systems. -/
theorem realize_connected (d : Fin n → ℕ) (t : Fin m → ℕ)
    (p q c : Flag e → Flag e)
    (hp : Function.Involutive p) (hq : Function.Involutive q) (hc : Function.Involutive c)
    (hpf : ∀ x, p x ≠ x) (hqf : ∀ x, q x ≠ x) (hcf : ∀ x, c x ≠ x)
    (hcomm : ∀ x, p (q x) = q (p x)) (hfree : ∀ x, p (q x) ≠ x)
    (v : Flag e → Fin n) (f : Flag e → Fin m)
    (hd : ∀ i, {x | v x = i}.ncard = 2 * d i)
    (ht : ∀ j, {x | f x = j}.ncard = 2 * t j)
    (hvp : ∀ x, v (p x) = v x) (hvc : ∀ x, v (c x) = v x)
    (hfq : ∀ x, f (q x) = f x) (hfc : ∀ x, f (c x) = f x)
    (hV : ∀ u : Flag e → Bool, (∀ x, u (p x) = u x) → (∀ x, u (c x) = u x) →
      ∀ x y, v x = v y → u x = u y)
    (hF : ∀ u : Flag e → Bool, (∀ x, u (q x) = u x) → (∀ x, u (c x) = u x) →
      ∀ x y, f x = f y → u x = u y)
    (hG : ∀ u : Flag e → Bool, (∀ x y, v x = v y → u x = u y) →
      (∀ x y, f x = f y → u x = u y) → ∀ x y, u x = u y)
    (hodd : ∀ s : Flag e → Bool, (∀ x, s (p x) ≠ s x) → (∀ x, s (q x) ≠ s x) →
      (∀ x, s (c x) ≠ s x) → False) :
    ∃ M : FlagMap e, HasDegrees M d t ∧ ¬ IsOrientable M := by
  let mv : Fin 3 → Flag e → Flag e := ![q,c,p]
  have hminv : ∀ i, Function.Involutive (mv i) := by
    intro i
    fin_cases i
    · exact hq
    · exact hc
    · exact hp
  have hnf : ∀ i x, mv i x ≠ x := by
    intro i
    fin_cases i
    · exact hqf
    · exact hcf
    · exact hpf
  have hcon : ∀ x y, SameOrbit mv univ x y := by
    intro x y
    apply reachable_by_tests mv hminv
    intro u hu
    exact hG u (hV u (hu 2 (mem_univ _)) (hu 1 (mem_univ _)))
      (hF u (hu 0 (mem_univ _)) (hu 1 (mem_univ _))) x y
  let M : FlagMap e := ⟨mv,hminv,hnf,fun x => (hcomm x).symm,
    fun x => fun h => hfree x ((hcomm x).trans h),hcon⟩
  refine ⟨M,⟨v,f,?_,?_,hd,ht⟩,?_⟩
  · intro x y
    constructor
    · intro he
      apply reachable_by_tests mv hminv
      intro u hu
      exact hV u (hu 2 (by decide)) (hu 1 (by decide)) x y he
    · exact orbit_label v {1,2} (by
        intro i h
        simp only [mem_insert,mem_singleton] at h
        rcases h with rfl|rfl
        · exact hvc
        · exact hvp)
  · intro x y
    constructor
    · intro he
      apply reachable_by_tests mv hminv
      intro u hu
      exact hF u (hu 0 (by decide)) (hu 1 (by decide)) x y he
    · exact orbit_label f {0,1} (by
        intro i h
        simp only [mem_insert,mem_singleton] at h
        rcases h with rfl|rfl
        · exact hfq
        · exact hfc)
  · rintro ⟨s,hs⟩
    exact hodd s (hs 2) (hs 0) (hs 1)

end

section

/-- A form of Edmonds' local criterion that also forces nonorientability.
For even Euler characteristic it is enough to have an odd circuit using
just a partial matching within the incidence classes. -/
theorem assemble {e n m : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    (hpos : ∀ i, 0 < d i) (hpos' : ∀ j, 0 < t j)
    (data : ∃ (p q : Flag e → Flag e) (v : Flag e → Fin n) (f : Flag e → Fin m),
        Function.Involutive p ∧ Function.Involutive q ∧
        (∀ x, p x ≠ x) ∧ (∀ x, q x ≠ x) ∧
        (∀ x, p (q x) = q (p x)) ∧ (∀ x, p (q x) ≠ x) ∧
        (∀ x, v (p x) = v x) ∧ (∀ x, f (q x) = f x) ∧
        (∀ i, {x | v x = i}.ncard = 2 * d i) ∧
        (∀ j, {x | f x = j}.ncard = 2 * t j) ∧
        (∀ a, Even (univ.filter fun x => (v x,f x) = (v a,f a)).card) ∧
        (∀ u : Flag e → Bool, (∀ x, u (p x) = u x) →
          (∀ x y, (v x,f x) = (v y,f y) → u x = u y) →
          ∀ x y, v x = v y → u x = u y) ∧
        (∀ u : Flag e → Bool, (∀ x, u (q x) = u x) →
          (∀ x y, (v x,f x) = (v y,f y) → u x = u y) →
          ∀ x y, f x = f y → u x = u y) ∧
        (∀ u : Flag e → Bool, (∀ x y, v x = v y → u x = u y) →
          (∀ x y, f x = f y → u x = u y) → ∀ x y, u x = u y) ∧
        (Even (n + m + e) → ∃ b : Flag e → Flag e, Function.Involutive b ∧
          (∀ x, (v (b x),f (b x)) = (v x,f x)) ∧
          ¬ ∃ s : Flag e → Bool, (∀ x, s (p x) ≠ s x) ∧ (∀ x, s (q x) ≠ s x) ∧
            ∀ x, b x ≠ x → s (b x) ≠ s x)) :
    ∃ M : FlagMap e, HasDegrees M d t ∧ ¬ IsOrientable M := by
  obtain ⟨p,q,v,f,hp,hq,hpf,hqf,hcomm,hfree,hvp,hfq,hd,ht,he,hV,hF,hG,hodd⟩ := data
  let L := fun x => (v x, f x)
  have hbase : ∃ r : Flag e → Flag e, Function.Involutive r ∧
      (∀ x, L (r x) = L x) ∧
      (Even (n + m + e) →
        ¬ ∃ s : Flag e → Bool, (∀ x, s (p x) ≠ s x) ∧ (∀ x, s (q x) ≠ s x) ∧
          ∀ x, r x ≠ x → s (r x) ≠ s x) := by
    by_cases hev : Even (n + m + e)
    · obtain ⟨r,hi,hl,hs⟩ := hodd hev
      exact ⟨r,hi,hl,fun _ => hs⟩
    · exact ⟨id,fun _ => rfl,fun _ => rfl,fun h => (hev h).elim⟩
  obtain ⟨r,hr,hL,hs⟩ := hbase
  obtain ⟨b,hb,hbf,hLb,hext⟩ := complete_pairs L he r hr hL
  obtain ⟨c,hc,hcf,hLc,hcol,hvp',hfq'⟩ := join_links L hp hpf hq hqf hb hbf hLb
  have hvc (x) : v (c x) = v x := congrArg Prod.fst (hLc x)
  have hfc (x) : f (c x) = f x := congrArg Prod.snd (hLc x)
  have hV' : ∀ u : Flag e → Bool, (∀ x, u (p x) = u x) → (∀ x, u (c x) = u x) →
      ∀ x y, v x = v y → u x = u y :=
    fun u hu hv => hV u hu (hvp' u hu hv)
  have hF' : ∀ u : Flag e → Bool, (∀ x, u (q x) = u x) → (∀ x, u (c x) = u x) →
      ∀ x y, f x = f y → u x = u y :=
    fun u hu hv => hF u hu (hfq' u hu hv)
  apply realize_connected d t p q c hp hq hc hpf hqf hcf hcomm hfree v f hd ht
    hvp hvc hfq hfc hV' hF' hG
  intro s sp sq sc
  have hov := orientable_even p q c hp hq hc hcomm hfree v f (positive_labels v d hpos hd)
    (positive_labels f t hpos' ht) hvp hvc hfq hfc hV' hF' s sp sq sc
  apply hs hov
  refine ⟨s,sp,sq,?_⟩
  intro x hx
  rw [← hext x hx]
  exact hcol s sp sq sc x

end

/-- Odd Euler characteristic. Here the incidence conditions alone suffice. -/
def H1 : Prop :=
  ∀ (e n m : ℕ), 0 < n → 0 < m →
    ∀ (d : Fin n → ℕ) (t : Fin m → ℕ),
      (∀ i, 0 < d i) → (∀ j, 0 < t j) →
      (∑ i, d i) = 2 * e → (∑ j, t j) = 2 * e → n + m ≤ e → Odd (n + m + e) →
      ∃ (p q : Flag e → Flag e) (v : Flag e → Fin n) (f : Flag e → Fin m),
        Function.Involutive p ∧ Function.Involutive q ∧
        (∀ x, p x ≠ x) ∧ (∀ x, q x ≠ x) ∧
        (∀ x, p (q x) = q (p x)) ∧ (∀ x, p (q x) ≠ x) ∧
        (∀ x, v (p x) = v x) ∧ (∀ x, f (q x) = f x) ∧
        (∀ i, {x | v x = i}.ncard = 2 * d i) ∧
        (∀ j, {x | f x = j}.ncard = 2 * t j) ∧
        (∀ a, Even (univ.filter fun x => (v x,f x) = (v a,f a)).card) ∧
        (∀ u : Flag e → Bool, (∀ x, u (p x) = u x) →
          (∀ x y, (v x,f x) = (v y,f y) → u x = u y) →
          ∀ x y, v x = v y → u x = u y) ∧
        (∀ u : Flag e → Bool, (∀ x, u (q x) = u x) →
          (∀ x y, (v x,f x) = (v y,f y) → u x = u y) →
          ∀ x y, f x = f y → u x = u y) ∧
        (∀ u : Flag e → Bool, (∀ x y, v x = v y → u x = u y) →
          (∀ x y, f x = f y → u x = u y) → ∀ x y, u x = u y)

/-- Even Euler characteristic. In addition find an odd circuit on a
partial pairing of incidences, with fixed points standing for unused flags. -/
def H2 : Prop :=
  ∀ (e n m : ℕ), 0 < n → 0 < m →
    ∀ (d : Fin n → ℕ) (t : Fin m → ℕ),
      (∀ i, 0 < d i) → (∀ j, 0 < t j) →
      (∑ i, d i) = 2 * e → (∑ j, t j) = 2 * e → n + m ≤ e → Even (n + m + e) →
      ∃ (p q : Flag e → Flag e) (v : Flag e → Fin n) (f : Flag e → Fin m),
        Function.Involutive p ∧ Function.Involutive q ∧
        (∀ x, p x ≠ x) ∧ (∀ x, q x ≠ x) ∧
        (∀ x, p (q x) = q (p x)) ∧ (∀ x, p (q x) ≠ x) ∧
        (∀ x, v (p x) = v x) ∧ (∀ x, f (q x) = f x) ∧
        (∀ i, {x | v x = i}.ncard = 2 * d i) ∧
        (∀ j, {x | f x = j}.ncard = 2 * t j) ∧
        (∀ a, Even (univ.filter fun x => (v x,f x) = (v a,f a)).card) ∧
        (∀ u : Flag e → Bool, (∀ x, u (p x) = u x) →
          (∀ x y, (v x,f x) = (v y,f y) → u x = u y) →
          ∀ x y, v x = v y → u x = u y) ∧
        (∀ u : Flag e → Bool, (∀ x, u (q x) = u x) →
          (∀ x y, (v x,f x) = (v y,f y) → u x = u y) →
          ∀ x y, f x = f y → u x = u y) ∧
        (∀ u : Flag e → Bool, (∀ x y, v x = v y → u x = u y) →
          (∀ x y, f x = f y → u x = u y) → ∀ x y, u x = u y) ∧
        ∃ b : Flag e → Flag e, Function.Involutive b ∧
          (∀ x, (v (b x),f (b x)) = (v x,f x)) ∧
          ¬ ∃ s : Flag e → Bool, (∀ x, s (p x) ≠ s x) ∧ (∀ x, s (q x) ≠ s x) ∧
            ∀ x, b x ≠ x → s (b x) ≠ s x

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2008_00573.main := by
  intro h1 h2 e n m hn hm d t hd ht sd st bound
  apply assemble hd ht
  rcases Nat.even_or_odd (n + m + e) with hev|ho
  · obtain ⟨p,q,v,f,hp,hq,hpf,hqf,hc,hr,hvp,hfq,u,w,he,hV,hF,hG,hodd⟩ :=
      h2 e n m hn hm d t hd ht sd st bound hev
    exact ⟨p,q,v,f,hp,hq,hpf,hqf,hc,hr,hvp,hfq,u,w,he,hV,hF,hG,fun _ => hodd⟩
  · obtain ⟨p,q,v,f,hp,hq,hpf,hqf,hc,hr,hvp,hfq,u,w,he,hV,hF,hG⟩ :=
      h1 e n m hn hm d t hd ht sd st bound ho
    exact ⟨p,q,v,f,hp,hq,hpf,hqf,hc,hr,hvp,hfq,u,w,he,hV,hF,hG,
      fun h => (Nat.not_even_iff_odd.mpr ho h).elim⟩

end OMA.R_arxiv_2008_00573_R3
