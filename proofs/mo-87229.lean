import OMAStatements.S_mo_87229
-- Earlier partial proof by: claude-opus-5-6

/-!
# A homogeneous dyadic compactum from a tree of height ω₁

At a node the first parameter z chooses a direction. The second parameter y
labels countably many copies of each node and one copy of each branch in L.
The image remembers z and the differences of labels along pairs where a
sequence deviates from the choice of z at one of its initial segments.

For homogeneity, first move each of two points to a fixed path outside L.
The tree symmetry used for this is compatible with countable changes to
branches. When a path belongs to L, remove its branch coordinate first by
redistributing differences among the copies of its initial segments.

A hypothetical cube representation gives finite coordinate dependencies in
both directions. Closing under them gives countable sets of forbidden
branches at each node. A branch in L avoiding those sets yields incompatible
requirements on three Boolean differences. The final set-theoretic argument
constructs L separately for continuum equal to ℵ₂ and for continuum at least ℵ₃.
-/

namespace OMA.Dyad

open Set Cardinal

universe u

/-- The sequence g cut off at ξ. -/
def cut {W : Type u} [LinearOrder W] (g : W → Bool) (ξ : W) : W → Bool :=
  fun η => if η < ξ then g η else false

/-- Nodes of the binary tree of height W: a length and a sequence vanishing from there on. -/
def Node (W : Type u) [LinearOrder W] : Type u :=
  {p : W × (W → Bool) // ∀ η, p.1 ≤ η → p.2 η = false}

/-- The node of length ξ on the branch g. -/
def nd {W : Type u} [LinearOrder W] (g : W → Bool) (ξ : W) : Node W :=
  ⟨(ξ, cut g ξ), fun _ h => if_neg (not_lt.2 h)⟩

/-- Index set of the fibre coordinates: countably many copies of each node, one of each top. -/
abbrev J {W : Type u} [LinearOrder W] (L : Set (W → Bool)) : Type u := (Node W × ℕ) ⊕ L

/-- The sequence carried by an index. -/
def sq {W : Type u} [LinearOrder W] {L : Set (W → Bool)} : J L → (W → Bool)
  | Sum.inl p => p.1.1.2
  | Sum.inr g => g.1

/-- ζ is below the length of the index. -/
def below {W : Type u} [LinearOrder W] {L : Set (W → Bool)} : J L → W → Prop
  | Sum.inl p, ζ => ζ < p.1.1.1
  | Sum.inr _, _ => True

/-- The basic partner of an index at level ζ. -/
def bs {W : Type u} [LinearOrder W] {L : Set (W → Bool)} (i : J L) (ζ : W) : J L :=
  Sum.inl (nd (sq i) ζ, 0)

abbrev K {W : Type u} [LinearOrder W] (L : Set (W → Bool)) : Type u :=
  (Node W → Bool) × (J L → Bool)

abbrev C {W : Type u} [LinearOrder W] (L : Set (W → Bool)) : Type u :=
  (Node W ⊕ (J L × W)) → Bool

open scoped Classical in
/-- The defining map: z is kept, y i + y (bs i ζ) is kept where z leaves the index at ζ. -/
noncomputable def F {W : Type u} [LinearOrder W] (L : Set (W → Bool)) (k : K L) : C L
  | Sum.inl p => k.1 p
  | Sum.inr (i, ζ) => decide (below i ζ ∧ k.1 (nd (sq i) ζ) ≠ sq i ζ) && xor (k.2 i) (k.2 (bs i ζ))

/-- The space. -/
abbrev X {W : Type u} [LinearOrder W] (L : Set (W → Bool)) : Type u := ↥(range (F L))

/-- The point of the space with the given coordinates. -/
noncomputable def pt {W : Type u} [LinearOrder W] (L : Set (W → Bool)) (k : K L) : X L :=
  ⟨F L k, mem_range_self k⟩

/-- g is the path of z. -/
def IsPath {W : Type u} [LinearOrder W] (z : Node W → Bool) (g : W → Bool) : Prop :=
  ∀ ξ, z (nd g ξ) = g ξ

section basic
variable {W : Type u} [LinearOrder W] {L L' : Set (W → Bool)}

theorem cut_of_lt {g : W → Bool} {ξ η : W} (h : η < ξ) : cut g ξ η = g η := if_pos h

theorem nd_congr {g g' : W → Bool} {ξ : W} (h : ∀ η, η < ξ → g η = g' η) : nd g ξ = nd g' ξ := by
  refine Subtype.ext (Prod.ext rfl (funext fun η => ?_))
  change cut g ξ η = cut g' ξ η
  unfold cut
  split_ifs with hh
  · exact h η hh
  · rfl

theorem nd_eq_iff {g g' : W → Bool} {ξ ξ' : W} :
    nd g ξ = nd g' ξ' ↔ ξ = ξ' ∧ ∀ η, η < ξ → g η = g' η := by
  constructor
  · intro h
    have h1 : ξ = ξ' := congrArg (fun p : Node W => p.1.1) h
    subst h1
    refine ⟨rfl, fun η hη => ?_⟩
    have h2 : cut g ξ η = cut g' ξ η := congrArg (fun p : Node W => p.1.2 η) h
    rwa [cut_of_lt hη, cut_of_lt hη] at h2
  · rintro ⟨rfl, h⟩
    exact nd_congr h

theorem nd_cut {g : W → Bool} {ξ ζ : W} (h : ζ ≤ ξ) : nd (cut g ξ) ζ = nd g ζ :=
  nd_congr fun _ hη => cut_of_lt (hη.trans_le h)

theorem node_eq (p : Node W) : p = nd p.1.2 p.1.1 := by
  refine Subtype.ext (Prod.ext rfl (funext fun η => ?_))
  change p.1.2 η = cut p.1.2 p.1.1 η
  unfold cut
  split_ifs with h
  · rfl
  · exact p.2 η (not_lt.1 h)

@[simp] theorem sq_inl (p : Node W × ℕ) : sq (Sum.inl p : J L) = p.1.1.2 := rfl
@[simp] theorem sq_inr (g : L) : sq (Sum.inr g : J L) = g.1 := rfl
@[simp] theorem below_inl (p : Node W × ℕ) (ζ : W) : below (Sum.inl p : J L) ζ ↔ ζ < p.1.1.1 := Iff.rfl
@[simp] theorem below_inr (g : L) (ζ : W) : below (Sum.inr g : J L) ζ ↔ True := Iff.rfl

theorem F_inl (k : K L) (p : Node W) : F L k (Sum.inl p) = k.1 p := rfl

theorem F_of_act {k : K L} {i : J L} {ζ : W} (h : below i ζ) (h' : k.1 (nd (sq i) ζ) ≠ sq i ζ) :
    F L k (Sum.inr (i, ζ)) = xor (k.2 i) (k.2 (bs i ζ)) := by
  classical
  change (decide (below i ζ ∧ k.1 (nd (sq i) ζ) ≠ sq i ζ) && xor (k.2 i) (k.2 (bs i ζ))) = _
  rw [decide_eq_true (And.intro h h'), Bool.true_and]

theorem F_of_not_act {k : K L} {i : J L} {ζ : W}
    (h : ¬ (below i ζ ∧ k.1 (nd (sq i) ζ) ≠ sq i ζ)) :
    F L k (Sum.inr (i, ζ)) = false := by
  classical
  change (decide (below i ζ ∧ k.1 (nd (sq i) ζ) ≠ sq i ζ) && xor (k.2 i) (k.2 (bs i ζ))) = _
  rw [decide_eq_false h, Bool.false_and]

/-- When two parameters give the same point. -/
theorem F_eq_iff {k k' : K L} : F L k = F L k' ↔ k.1 = k'.1 ∧
    ∀ i ζ, below i ζ → k.1 (nd (sq i) ζ) ≠ sq i ζ →
      xor (k.2 i) (k.2 (bs i ζ)) = xor (k'.2 i) (k'.2 (bs i ζ)) := by
  constructor
  · intro h
    have h1 : k.1 = k'.1 := funext fun p => congrFun h (Sum.inl p)
    refine ⟨h1, fun i ζ hb ha => ?_⟩
    have h2 := congrFun h (Sum.inr (i, ζ))
    rwa [F_of_act hb ha, F_of_act hb (h1 ▸ ha)] at h2
  · rintro ⟨h1, h2⟩
    funext d
    rcases d with p | ⟨i, ζ⟩
    · exact congrFun h1 p
    · by_cases h : below i ζ ∧ k.1 (nd (sq i) ζ) ≠ sq i ζ
      · rw [F_of_act h.1 h.2, F_of_act h.1 (h1 ▸ h.2), h2 i ζ h.1 h.2]
      · rw [F_of_not_act h, F_of_not_act (h1 ▸ h)]

end basic

end OMA.Dyad

namespace OMA.Dyad

open Set Cardinal

universe u

section part1
variable {W : Type u} [LinearOrder W] {L L' : Set (W → Bool)}

theorem continuous_F : Continuous (F L) := by
  classical
  refine continuous_pi fun d => ?_
  rcases d with p | ⟨i, ζ⟩
  · exact (continuous_apply p).comp continuous_fst
  · have h1 : Continuous fun k : K L => k.1 (nd (sq i) ζ) :=
      (continuous_apply _).comp continuous_fst
    have h2 : Continuous fun k : K L => k.2 i := (continuous_apply _).comp continuous_snd
    have h3 : Continuous fun k : K L => k.2 (bs i ζ) := (continuous_apply _).comp continuous_snd
    have h4 : Continuous fun q : Bool × Bool × Bool =>
        (decide (below i ζ ∧ q.1 ≠ sq i ζ) && xor q.2.1 q.2.2) := continuous_of_discreteTopology
    have h5 := h4.comp (h1.prodMk (h2.prodMk h3))
    refine h5.congr fun k => ?_
    by_cases h : below i ζ ∧ k.1 (nd (sq i) ζ) ≠ sq i ζ
    · rw [F_of_act h.1 h.2]
      change (decide (below i ζ ∧ k.1 (nd (sq i) ζ) ≠ sq i ζ) && xor (k.2 i) (k.2 (bs i ζ))) = _
      rw [decide_eq_true h, Bool.true_and]
    · rw [F_of_not_act h]
      change (decide (below i ζ ∧ k.1 (nd (sq i) ζ) ≠ sq i ζ) && xor (k.2 i) (k.2 (bs i ζ))) = _
      rw [decide_eq_false h, Bool.false_and]

theorem compactSpace_X : CompactSpace (X L) :=
  isCompact_iff_compactSpace.1 (isCompact_range continuous_F)

theorem t2Space_X : T2Space (X L) := inferInstance

theorem totallyDisconnectedSpace_X : TotallyDisconnectedSpace (X L) := inferInstance

theorem clopen_basis : ∃ B : Set (Set (X L)),
    TopologicalSpace.IsTopologicalBasis B ∧ ∀ U ∈ B, IsClopen U := by
  have : CompactSpace (X L) := compactSpace_X
  exact ⟨{s | IsClopen s}, isTopologicalBasis_isClopen, fun _ h => h⟩

theorem p1_continuous_pt : Continuous (pt L) := continuous_F.subtype_mk _

theorem p1_surjective_pt : Function.Surjective (pt L) := by
  rintro ⟨_, k, rfl⟩
  exact ⟨k, rfl⟩

theorem p1_pt_eq_iff {k k' : K L} : pt L k = pt L k' ↔ F L k = F L k' := Subtype.ext_iff

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5a3f0ba655d8c6f67c153102fb6bf3c0c545cf0c/statements/mo-87229.lean#L27-L28 (via LTS Wiki)
theorem isDyadic : OMA.S_mo_87229.IsDyadic (X L) := by
  refine ⟨Node W ⊕ J L, fun f => pt L (fun p => f (Sum.inl p), fun i => f (Sum.inr i)), ?_, ?_⟩
  · refine p1_continuous_pt.comp (Continuous.prodMk ?_ ?_)
    · exact continuous_pi fun p => continuous_apply _
    · exact continuous_pi fun p => continuous_apply _
  · intro x
    obtain ⟨k, rfl⟩ := p1_surjective_pt x
    exact ⟨Sum.elim k.1 k.2, rfl⟩

theorem exists_homeo (Φ : K L → K L') (hc : Continuous fun k => F L' (Φ k))
    (hi : ∀ k k', F L k = F L k' ↔ F L' (Φ k) = F L' (Φ k'))
    (hs : ∀ k', ∃ k, F L' (Φ k) = F L' k') :
    ∃ e : X L ≃ₜ X L', ∀ k, e (pt L k) = pt L' (Φ k) := by
  have : CompactSpace (X L) := compactSpace_X
  have hq : Topology.IsQuotientMap (pt L) :=
    p1_continuous_pt.isClosedMap.isQuotientMap p1_continuous_pt p1_surjective_pt
  choose r hr using (p1_surjective_pt (L := L))
  have he : ∀ k, pt L' (Φ (r (pt L k))) = pt L' (Φ k) := fun k =>
    p1_pt_eq_iff.2 ((hi _ _).1 (p1_pt_eq_iff.1 (hr (pt L k))))
  have hcont : Continuous fun x => pt L' (Φ (r x)) := by
    rw [hq.continuous_iff]
    have h1 : Continuous fun k => pt L' (Φ k) := hc.subtype_mk _
    exact h1.congr fun k => (he k).symm
  have hbij : Function.Bijective fun x => pt L' (Φ (r x)) := by
    constructor
    · intro x x' h
      have h1 := p1_pt_eq_iff.2 ((hi _ _).2 (p1_pt_eq_iff.1 h))
      rwa [hr, hr] at h1
    · intro x'
      obtain ⟨k', rfl⟩ := p1_surjective_pt x'
      obtain ⟨k, hk⟩ := hs k'
      exact ⟨pt L k, (he k).trans (p1_pt_eq_iff.2 hk)⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij) hcont, he⟩

theorem p1_continuum_le_node (hW : ∀ ξ : W, (Iio ξ).Countable) (hc : #W = ℵ₁) :
    continuum ≤ #(Node W) := by
  classical
  have hunc : ¬ (univ : Set W).Countable := by
    intro h
    have h1 : #W ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.2 (Set.countable_univ_iff.1 h)
    rw [hc] at h1
    exact absurd h1 (not_le.2 aleph0_lt_aleph_one)
  have : Infinite W := by
    rw [Cardinal.infinite_iff, hc]
    exact aleph0_lt_aleph_one.le
  let a : ℕ ↪ W := Infinite.natEmbedding W
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ∀ n, a n < ξ := by
    by_contra hcon
    simp only [not_exists, not_forall, not_lt] at hcon
    refine hunc ((countable_iUnion fun n => (hW (a n)).union (countable_singleton (a n))).mono ?_)
    intro ξ _
    obtain ⟨n, hn⟩ := hcon ξ
    exact mem_iUnion.2 ⟨n, hn.lt_or_eq.imp id id⟩
  let f : ULift.{u} (ℕ → Bool) → Node W := fun s => nd (fun η => decide (∃ n, a n = η ∧ s.down n = true)) ξ
  have hf : Function.Injective f := by
    intro s s' h
    refine ULift.ext _ _ (funext fun n => ?_)
    have h1 := (nd_eq_iff.1 h).2 (a n) (hξ n)
    have h2 : ∀ t : ℕ → Bool, decide (∃ m, a m = a n ∧ t m = true) = t n := by
      intro t
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      constructor
      · rintro ⟨m, hm, ht⟩
        rwa [a.injective hm] at ht
      · exact fun ht => ⟨n, rfl, ht⟩
    exact ((h2 s.down).symm.trans h1).trans (h2 s'.down)
  have h3 : #(ULift.{u} (ℕ → Bool)) = continuum := by simp
  rw [← h3]
  exact Cardinal.mk_le_of_injective hf

theorem p1_node_le_continuum (hW : ∀ ξ : W, (Iio ξ).Countable) (hc : #W = ℵ₁) :
    #(Node W) ≤ continuum := by
  let f : Node W → Σ ξ : W, (Iio ξ → Bool) := fun p => ⟨p.1.1, fun η => p.1.2 η⟩
  have hf : Function.Injective f := by
    rintro ⟨⟨ξ, s⟩, hs⟩ ⟨⟨ξ', s'⟩, hs'⟩ h
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
    change ξ = ξ' at h1
    subst h1
    refine Subtype.ext (Prod.ext rfl (funext fun η => ?_))
    rcases lt_or_ge η ξ with h3 | h3
    · exact congrFun (eq_of_heq h2) ⟨η, h3⟩
    · exact (hs η h3).trans (hs' η h3).symm
  refine (Cardinal.mk_le_of_injective hf).trans ?_
  rw [Cardinal.mk_sigma]
  refine (Cardinal.sum_le_sum _ (fun _ => continuum) fun ξ => ?_).trans ?_
  · have h1 : #(Iio ξ → Bool) = 2 ^ #(Iio ξ) := by simp
    rw [h1, ← Cardinal.two_power_aleph0]
    exact Cardinal.power_le_power_left two_ne_zero (Cardinal.mk_le_aleph0_iff.2 (hW ξ).to_subtype)
  · rw [Cardinal.sum_const', hc]
    exact Cardinal.mul_le_of_le aleph0_le_continuum aleph_one_le_continuum le_rfl

theorem p1_basis_ge (hW : ∀ ξ : W, (Iio ξ).Countable) (hc : #W = ℵ₁) (B : Set (Set (X L)))
    (hB : TopologicalSpace.IsTopologicalBasis B) : continuum ≤ #B := by
  classical
  have : CompactSpace (X L) := compactSpace_X
  let U : Node W → Set (X L) := fun p => {x | x.1 (Sum.inl p) = true}
  have hU : ∀ p, IsClopen (U p) := fun p =>
    (isClopen_discrete ({true} : Set Bool)).preimage
      ((continuous_apply (Sum.inl p)).comp continuous_subtype_val)
  have hinj : Function.Injective U := by
    intro p p' h
    have h1 : pt L (fun q => decide (q = p), fun _ => false) ∈ U p := decide_eq_true rfl
    rw [h] at h1
    exact (of_decide_eq_true h1).symm
  have hfin : ∀ p, ∃ s : Finset B, U p = ⋃₀ (Subtype.val '' (s : Set B)) := by
    intro p
    obtain ⟨s, hs⟩ := eq_sUnion_finset_of_isTopologicalBasis_of_isCompact_open B hB (U p)
      (hU p).1.isCompact (hU p).2
    exact ⟨s, hs⟩
  choose s hs using hfin
  have hsinj : Function.Injective s := fun p p' h => hinj (by rw [hs p, hs p', h])
  have h1 : continuum ≤ #(Finset B) :=
    (p1_continuum_le_node hW hc).trans (Cardinal.mk_le_of_injective hsinj)
  rcases finite_or_infinite B with h | h
  · exact absurd (h1.trans_lt (Cardinal.lt_aleph0_of_finite _)) (not_lt.2 aleph0_le_continuum)
  · rwa [Cardinal.mk_finset_of_infinite] at h1

theorem p1_basis_le (hW : ∀ ξ : W, (Iio ξ).Countable) (hc : #W = ℵ₁) (hL : #L ≤ continuum) :
    ∃ B : Set (Set (X L)), TopologicalSpace.IsTopologicalBasis B ∧ #B ≤ continuum := by
  classical
  let G : Finset ((Node W ⊕ (J L × W)) × Bool) → Set (X L) := fun S => {x | ∀ q ∈ S, x.1 q.1 = q.2}
  have hN := p1_node_le_continuum hW hc
  have hWc : #W ≤ continuum := hc.trans_le aleph_one_le_continuum
  have hD : #((Node W ⊕ (J L × W)) × Bool) ≤ continuum := by
    have h1 : #(J L) ≤ continuum := by
      have h2 : #(J L) = #(Node W) * ℵ₀ + #L := by simp
      rw [h2]
      exact Cardinal.add_le_of_le aleph0_le_continuum
        (Cardinal.mul_le_of_le aleph0_le_continuum hN aleph0_le_continuum) hL
    have h3 : #((Node W ⊕ (J L × W)) × Bool) = (#(Node W) + #(J L) * #W) * 2 := by
      simp only [Cardinal.mk_prod, Cardinal.mk_sum, Cardinal.lift_id, Cardinal.mk_bool,
        Cardinal.lift_ofNat, Cardinal.lift_uzero]
    rw [h3]
    exact Cardinal.mul_le_of_le aleph0_le_continuum
      (Cardinal.add_le_of_le aleph0_le_continuum hN
        (Cardinal.mul_le_of_le aleph0_le_continuum h1 hWc))
      (Cardinal.natCast_lt_aleph0.le.trans aleph0_le_continuum)
  refine ⟨range G, ?_, ?_⟩
  · refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨S, rfl⟩
      have h1 : G S = ⋂ q ∈ S, {x : X L | x.1 q.1 = q.2} := by
        ext x
        simp [G]
      rw [h1]
      refine isOpen_biInter_finset fun q _ => ?_
      have h2 : Continuous fun x : X L => x.1 q.1 :=
        (continuous_apply q.1).comp continuous_subtype_val
      exact (isOpen_discrete ({q.2} : Set Bool)).preimage h2
    · intro x V hx hV
      obtain ⟨V', hV', rfl⟩ := isOpen_induced_iff.1 hV
      obtain ⟨I, w, hw, hsub⟩ := isOpen_pi_iff.1 hV' x.1 hx
      refine ⟨G (I.image fun d => (d, x.1 d)), mem_range_self _, ?_, ?_⟩
      · intro q hq
        obtain ⟨d, _, rfl⟩ := Finset.mem_image.1 hq
        rfl
      · intro x' hx'
        refine hsub fun d hd => ?_
        have h2 : x'.1 d = x.1 d := hx' (d, x.1 d) (Finset.mem_image_of_mem _ hd)
        rw [h2]
        exact (hw d hd).2
  · refine Cardinal.mk_range_le.trans ?_
    rcases finite_or_infinite ((Node W ⊕ (J L × W)) × Bool) with h | h
    · exact (Cardinal.lt_aleph0_of_finite _).le.trans aleph0_le_continuum
    · rwa [Cardinal.mk_finset_of_infinite]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5a3f0ba655d8c6f67c153102fb6bf3c0c545cf0c/statements/mo-87229.lean#L22-L24 (via LTS Wiki)
theorem hasWeight (hW : ∀ ξ : W, (Iio ξ).Countable) (hc : #W = ℵ₁) (hL : #L ≤ continuum) :
    OMA.S_mo_87229.HasWeight (X L) continuum := by
  obtain ⟨B, hB, hB'⟩ := p1_basis_le (L := L) hW hc hL
  exact ⟨⟨B, hB, le_antisymm hB' (p1_basis_ge hW hc B hB)⟩, fun B' h => p1_basis_ge hW hc B' h⟩

end part1

end OMA.Dyad

namespace OMA.Dyad

open Set Cardinal

universe u

section part2
variable {W : Type u} [LinearOrder W] {L L' : Set (W → Bool)}

theorem exists_path [WellFoundedLT W] (z : Node W → Bool) : ∃ g, IsPath z g := by
  classical
  let G : ∀ ξ : W, (∀ η, η < ξ → Bool) → Bool := fun ξ ih =>
    z ⟨(ξ, fun η => if h : η < ξ then ih η h else false), fun _ h => dif_neg (not_lt.2 h)⟩
  refine ⟨(wellFounded_lt : WellFounded ((· < ·) : W → W → Prop)).fix G, fun ξ => ?_⟩
  rw [WellFounded.fix_eq]
  refine congrArg z (Subtype.ext (Prod.ext rfl (funext fun η => ?_)))
  change cut _ ξ η = if h : η < ξ then _ else false
  unfold cut
  split_ifs <;> rfl

/-- The node p leaves g first at ζ. -/
def p2_lv (g : W → Bool) (p : Node W) (ζ : W) : Prop :=
  ζ < p.1.1 ∧ p.1.2 ζ ≠ g ζ ∧ ∀ η, η < ζ → p.1.2 η = g η

theorem p2_lv_unique {g : W → Bool} {p : Node W} {ζ ζ' : W} (h : p2_lv g p ζ)
    (h' : p2_lv g p ζ') : ζ = ζ' := by
  rcases lt_trichotomy ζ ζ' with hl | he | hl
  · exact absurd (h'.2.2 ζ hl) h.2.1
  · exact he
  · exact absurd (h.2.2 ζ' hl) h'.2.1

/-- The nodes flipped at z. -/
def p2_fl (g : W → Bool) (d z : Node W → Bool) (p : Node W) : Prop :=
  d p = true ∧ ∃ ζ, p2_lv g p ζ ∧ z (nd g ζ) = g ζ

open scoped Classical in
/-- The flip of the base. -/
noncomputable def p2_E (g : W → Bool) (d z : Node W → Bool) (p : Node W) : Bool :=
  xor (z p) (decide (p2_fl g d z p))

theorem p2_E_of_not {g : W → Bool} {d z : Node W → Bool} {p : Node W} (h : ¬ p2_fl g d z p) :
    p2_E g d z p = z p := by
  classical
  unfold p2_E
  rw [decide_eq_false h, Bool.xor_false]

theorem p2_E_nd (g : W → Bool) (d z : Node W → Bool) (ξ : W) :
    p2_E g d z (nd g ξ) = z (nd g ξ) :=
  p2_E_of_not fun ⟨_, _, h, _⟩ => h.2.1 (cut_of_lt h.1)

theorem p2_E_E (g : W → Bool) (d z : Node W → Bool) : p2_E g d (p2_E g d z) = z := by
  classical
  funext p
  have h : p2_fl g d (p2_E g d z) p ↔ p2_fl g d z p := by
    unfold p2_fl
    simp only [p2_E_nd]
  change xor (xor (z p) (decide (p2_fl g d z p))) (decide (p2_fl g d (p2_E g d z) p)) = z p
  rw [decide_eq_decide.2 h, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

theorem p2_E_continuous (g : W → Bool) (d : Node W → Bool) : Continuous (p2_E g d) := by
  classical
  refine continuous_pi fun p => ?_
  by_cases h : ∃ ζ, p2_lv g p ζ
  · obtain ⟨ζ, hζ⟩ := h
    have he : (fun z : Node W → Bool => p2_E g d z p) =
        (fun b : Bool × Bool => xor b.1 (d p && decide (b.2 = g ζ))) ∘
          fun z : Node W → Bool => (z p, z (nd g ζ)) := by
      funext z
      have h2 : p2_fl g d z p ↔ d p = true ∧ z (nd g ζ) = g ζ :=
        and_congr_right fun _ =>
          ⟨fun ⟨_, h3, h4⟩ => p2_lv_unique h3 hζ ▸ h4, fun h3 => ⟨ζ, hζ, h3⟩⟩
      change xor (z p) (decide (p2_fl g d z p)) = xor (z p) (d p && decide (z (nd g ζ) = g ζ))
      rw [decide_eq_decide.2 h2, Bool.decide_and, Bool.decide_eq_true]
    rw [he]
    exact continuous_of_discreteTopology.comp
      ((continuous_apply p).prodMk (continuous_apply (nd g ζ)))
  · have he : (fun z : Node W → Bool => p2_E g d z p) = fun z => z p :=
      funext fun z => p2_E_of_not fun ⟨_, ζ, hζ, _⟩ => h ⟨ζ, hζ⟩
    rw [he]
    exact continuous_apply p

theorem p2_E_path [WellFoundedLT W] {g : W → Bool} {z0 z1 : Node W → Bool} (h0 : IsPath z0 g)
    (h1 : IsPath z1 g) : p2_E g (fun p => xor (z0 p) (z1 p)) z0 = z1 := by
  classical
  funext p
  by_cases h : z0 p = z1 p
  · rw [p2_E_of_not, h]
    rintro ⟨h2, _⟩
    simp [h] at h2
  · have hne : {η | η < p.1.1 ∧ p.1.2 η ≠ g η}.Nonempty := by
      by_contra hn
      have hp : p = nd g p.1.1 := (node_eq p).trans (nd_congr fun η hη => by
        by_contra hx
        exact hn ⟨η, hη, hx⟩)
      rw [hp, h0, h1] at h
      exact h rfl
    obtain ⟨ζ, hζ, hm⟩ :=
      (wellFounded_lt : WellFounded ((· < ·) : W → W → Prop)).has_min _ hne
    have hf : p2_fl g (fun p => xor (z0 p) (z1 p)) z0 p := by
      refine ⟨?_, ζ, ⟨hζ.1, hζ.2, fun η hη => ?_⟩, h0 ζ⟩
      · change xor (z0 p) (z1 p) = true
        revert h
        cases z0 p <;> cases z1 p <;> simp
      · by_contra hx
        exact hm η ⟨hη.trans hζ.1, hx⟩ hη
    unfold p2_E
    rw [decide_eq_true hf]
    revert h
    cases z0 p <;> cases z1 p <;> simp

theorem p2_below_mono {i : J L} {ζ ζ' : W} (h : ζ' < ζ) (hb : below i ζ) : below i ζ' := by
  rcases i with p | g
  · exact h.trans hb
  · trivial

theorem p2_bs_bs (i : J L) {ζ ζ' : W} (h : ζ' < ζ) : bs (bs i ζ) ζ' = bs i ζ' := by
  change (Sum.inl (nd (cut (sq i) ζ) ζ', 0) : J L) = Sum.inl (nd (sq i) ζ', 0)
  rw [nd_cut h.le]

/-- The map on parameters: flip the base, translate the fibre. -/
noncomputable def p2_Φ (g : W → Bool) (d : Node W → Bool) (t : J L → Bool) (k : K L) : K L :=
  (p2_E g d k.1, fun i => xor (k.2 i) (t i))

theorem p2_Φ_Φ (g : W → Bool) (d : Node W → Bool) (t : J L → Bool) (k : K L) :
    p2_Φ g d t (p2_Φ g d t k) = k := by
  refine Prod.ext (p2_E_E g d k.1) (funext fun i => ?_)
  change xor (xor (k.2 i) (t i)) (t i) = k.2 i
  rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

theorem p2_Φ_F (g : W → Bool) (d : Node W → Bool) (t : J L → Bool) {k k' : K L}
    (h : F L k = F L k') : F L (p2_Φ g d t k) = F L (p2_Φ g d t k') := by
  obtain ⟨h1, h2⟩ := F_eq_iff.1 h
  refine F_eq_iff.2 ⟨congrArg (p2_E g d) h1, fun i ζ hb ha => ?_⟩
  have key : xor (k.2 i) (k.2 (bs i ζ)) = xor (k'.2 i) (k'.2 (bs i ζ)) := by
    by_cases hf : p2_fl g d k.1 (nd (sq i) ζ)
    · obtain ⟨-, ζ', ⟨hl, hn, hm⟩, hz⟩ := hf
      have hl' : ζ' < ζ := hl
      have hn' : sq i ζ' ≠ g ζ' := by
        rw [← cut_of_lt (g := sq i) hl']
        exact hn
      have hnd : nd (sq i) ζ' = nd g ζ' := nd_congr fun η hη => by
        rw [← cut_of_lt (g := sq i) (hη.trans hl')]
        exact hm η hη
      have e1 := h2 i ζ' (p2_below_mono hl' hb) (by
        rw [hnd, hz]
        exact hn'.symm)
      have e2 := h2 (bs i ζ) ζ' hl' (by
        change k.1 (nd (cut (sq i) ζ) ζ') ≠ cut (sq i) ζ ζ'
        rw [nd_cut hl'.le, cut_of_lt hl', hnd, hz]
        exact hn'.symm)
      rw [p2_bs_bs i hl'] at e2
      revert e1 e2
      generalize k.2 i = a, k.2 (bs i ζ) = b, k.2 (bs i ζ') = c, k'.2 i = a',
        k'.2 (bs i ζ) = b', k'.2 (bs i ζ') = c'
      revert a b c a' b' c'
      decide
    · refine h2 i ζ hb fun hx => ha ?_
      exact (p2_E_of_not hf).trans hx
  change xor (xor (k.2 i) (t i)) (xor (k.2 (bs i ζ)) (t (bs i ζ))) =
    xor (xor (k'.2 i) (t i)) (xor (k'.2 (bs i ζ)) (t (bs i ζ)))
  revert key
  generalize k.2 i = a, k.2 (bs i ζ) = b, k'.2 i = a', k'.2 (bs i ζ) = b', t i = c,
    t (bs i ζ) = c'
  revert a b a' b' c c'
  decide

theorem same_path [WellFoundedLT W] (g : W → Bool) (z0 z1 : Node W → Bool) (h0 : IsPath z0 g)
    (h1 : IsPath z1 g) (y0 y1 : J L → Bool) :
    ∃ e : X L ≃ₜ X L, e (pt L (z0, y0)) = pt L (z1, y1) := by
  let d : Node W → Bool := fun p => xor (z0 p) (z1 p)
  let t : J L → Bool := fun i => xor (y0 i) (y1 i)
  have hΦ : Continuous (p2_Φ g d t : K L → K L) :=
    ((p2_E_continuous g d).comp continuous_fst).prodMk (continuous_pi fun i =>
      (continuous_of_discreteTopology (f := fun b : Bool => xor b (t i))).comp
        ((continuous_apply i).comp continuous_snd))
  obtain ⟨e, he⟩ := exists_homeo (p2_Φ g d t : K L → K L) (continuous_F.comp hΦ)
    (fun k k' => ⟨p2_Φ_F g d t, fun h => by
      have h2 := p2_Φ_F g d t h
      rwa [p2_Φ_Φ, p2_Φ_Φ] at h2⟩)
    fun k' => ⟨p2_Φ g d t k', by rw [p2_Φ_Φ]⟩
  refine ⟨e, (he _).trans (congrArg (pt L) (Prod.ext (p2_E_path h0 h1) (funext fun i => ?_)))⟩
  change xor (y0 i) (xor (y0 i) (y1 i)) = y1 i
  rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

end part2

end OMA.Dyad

namespace OMA.Dyad

open Set Cardinal

universe u

section p3
variable {W : Type u} [LinearOrder W]

open scoped Classical in
/-- The tree automorphism on sequences: flip along a until the first difference with a. -/
noncomputable def p3_tw (a b ρ : W → Bool) : W → Bool :=
  fun η => if ∀ ζ, ζ < η → ρ ζ = a ζ then xor (ρ η) (xor (a η) (b η)) else ρ η

/-- The tree automorphism on nodes. -/
noncomputable def p3_tn (a b : W → Bool) (p : Node W) : Node W := nd (p3_tw a b p.1.2) p.1.1

open scoped Classical in
/-- The flip of the base coordinate on the nodes of a. -/
noncomputable def p3_fl (a b : W → Bool) (p : Node W) : Bool :=
  if p = nd a p.1.1 then xor (a p.1.1) (b p.1.1) else false

/-- The automorphism on indices. -/
noncomputable def p3_tj {L L' : Set (W → Bool)} (a b : W → Bool) (h : ∀ ρ ∈ L, p3_tw a b ρ ∈ L') :
    J L → J L'
  | Sum.inl q => Sum.inl (p3_tn a b q.1, q.2)
  | Sum.inr ρ => Sum.inr ⟨p3_tw a b ρ.1, h ρ.1 ρ.2⟩

/-- The automorphism on coordinates of C. -/
noncomputable def p3_tc {L L' : Set (W → Bool)} (a b : W → Bool) (h : ∀ ρ ∈ L, p3_tw a b ρ ∈ L') :
    (Node W ⊕ (J L × W)) → (Node W ⊕ (J L' × W))
  | Sum.inl p => Sum.inl (p3_tn a b p)
  | Sum.inr q => Sum.inr (p3_tj a b h q.1, q.2)

/-- The constant by which coordinates change. -/
noncomputable def p3_cst {L' : Set (W → Bool)} (a b : W → Bool) : (Node W ⊕ (J L' × W)) → Bool
  | Sum.inl p => p3_fl a b (p3_tn b a p)
  | Sum.inr _ => false

/-- The map on parameters. -/
noncomputable def p3_phi {L L' : Set (W → Bool)} (a b : W → Bool) (h : ∀ ρ ∈ L', p3_tw b a ρ ∈ L)
    (k : K L) : K L' :=
  (fun p => xor (k.1 (p3_tn b a p)) (p3_fl a b (p3_tn b a p)), fun i => k.2 (p3_tj b a h i))

/-- Its inverse. -/
noncomputable def p3_psi {L L' : Set (W → Bool)} (a b : W → Bool) (h : ∀ ρ ∈ L, p3_tw a b ρ ∈ L')
    (k : K L') : K L :=
  (fun p => xor (k.1 (p3_tn a b p)) (p3_fl a b p), fun i => k.2 (p3_tj a b h i))

theorem p3_tw_pos {a b ρ : W → Bool} {η : W} (hd : ∀ ζ, ζ < η → ρ ζ = a ζ) :
    p3_tw a b ρ η = xor (ρ η) (xor (a η) (b η)) := if_pos hd

theorem p3_tw_neg {a b ρ : W → Bool} {η : W} (hd : ¬ ∀ ζ, ζ < η → ρ ζ = a ζ) :
    p3_tw a b ρ η = ρ η := if_neg hd

theorem p3_xor_cancel {x y c : Bool} (h : xor x c = xor y c) : x = y := by
  revert h; cases x <;> cases y <;> cases c <;> decide

theorem p3_tw_pre [WellFoundedLT W] (a b ρ : W → Bool) (η : W) :
    (∀ ζ, ζ < η → p3_tw a b ρ ζ = b ζ) ↔ (∀ ζ, ζ < η → ρ ζ = a ζ) := by
  constructor
  · intro h ζ
    induction ζ using WellFoundedLT.induction with
    | ind ζ ih =>
      intro hζ
      have h1 : ∀ ζ', ζ' < ζ → ρ ζ' = a ζ' := fun ζ' h' => ih ζ' h' (h'.trans hζ)
      have h2 := h ζ hζ
      rw [p3_tw_pos h1] at h2
      revert h2
      cases ρ ζ <;> cases a ζ <;> cases b ζ <;> decide
  · intro h ζ hζ
    rw [p3_tw_pos (fun ζ' h' => h ζ' (h'.trans hζ)), h ζ hζ]
    cases a ζ <;> cases b ζ <;> decide

theorem p3_tw_tw [WellFoundedLT W] (a b ρ : W → Bool) : p3_tw b a (p3_tw a b ρ) = ρ := by
  funext η
  have h := p3_tw_pre a b ρ η
  by_cases hd : ∀ ζ, ζ < η → ρ ζ = a ζ
  · rw [p3_tw_pos (h.2 hd), p3_tw_pos hd]
    cases ρ η <;> cases a η <;> cases b η <;> decide
  · rw [p3_tw_neg (mt h.1 hd), p3_tw_neg hd]

theorem p3_tw_self (a b : W → Bool) : p3_tw a b a = b := by
  funext η
  rw [p3_tw_pos (fun _ _ => rfl)]
  cases a η <;> cases b η <;> decide

theorem p3_tw_congr {a b ρ ρ' : W → Bool} {η : W} (h : ∀ ζ, ζ ≤ η → ρ ζ = ρ' ζ) :
    p3_tw a b ρ η = p3_tw a b ρ' η := by
  by_cases hd : ∀ ζ, ζ < η → ρ ζ = a ζ
  · rw [p3_tw_pos hd, p3_tw_pos (fun ζ hζ => (h ζ hζ.le).symm.trans (hd ζ hζ)), h η le_rfl]
  · rw [p3_tw_neg hd, p3_tw_neg (fun h' => hd fun ζ hζ => (h ζ hζ.le).trans (h' ζ hζ)),
      h η le_rfl]

theorem p3_tn_nd (a b ρ : W → Bool) (ξ : W) : p3_tn a b (nd ρ ξ) = nd (p3_tw a b ρ) ξ :=
  nd_congr fun _ hη => p3_tw_congr fun _ h => cut_of_lt (h.trans_lt hη)

theorem p3_tn_tn [WellFoundedLT W] (a b : W → Bool) (p : Node W) : p3_tn b a (p3_tn a b p) = p := by
  show p3_tn b a (nd (p3_tw a b p.1.2) p.1.1) = p
  rw [p3_tn_nd, p3_tw_tw]
  exact (node_eq p).symm

theorem p3_tw_countable (hW : ∀ ξ : W, (Iio ξ).Countable) (a b ρ : W → Bool) (hρ : ρ ≠ a) :
    {ξ | ρ ξ ≠ p3_tw a b ρ ξ}.Countable := by
  obtain ⟨ζ0, h0⟩ := Function.ne_iff.1 hρ
  refine ((hW ζ0).insert ζ0).mono ?_
  intro ξ hξ
  by_cases hd : ∀ ζ, ζ < ξ → ρ ζ = a ζ
  · rw [mem_insert_iff, mem_Iio]
    by_cases hlt : ζ0 < ξ
    · exact absurd (hd ζ0 hlt) h0
    · rcases (not_lt.1 hlt).lt_or_eq with hlt' | heq
      · exact Or.inr hlt'
      · exact Or.inl heq
  · exact absurd (p3_tw_neg hd).symm hξ

section maps
variable {L L' : Set (W → Bool)}

theorem p3_tj_tj [WellFoundedLT W] (a b : W → Bool) (h1 : ∀ ρ ∈ L, p3_tw a b ρ ∈ L')
    (h2 : ∀ ρ ∈ L', p3_tw b a ρ ∈ L) (i : J L) : p3_tj b a h2 (p3_tj a b h1 i) = i := by
  rcases i with ⟨p, n⟩ | ρ
  · show Sum.inl (p3_tn b a (p3_tn a b p), n) = Sum.inl (p, n)
    rw [p3_tn_tn]
  · exact congrArg Sum.inr (Subtype.ext (p3_tw_tw a b ρ.1))

theorem p3_tc_tc [WellFoundedLT W] (a b : W → Bool) (h1 : ∀ ρ ∈ L, p3_tw a b ρ ∈ L')
    (h2 : ∀ ρ ∈ L', p3_tw b a ρ ∈ L) (d : Node W ⊕ (J L × W)) :
    p3_tc b a h2 (p3_tc a b h1 d) = d := by
  rcases d with p | ⟨i, ζ⟩
  · exact congrArg Sum.inl (p3_tn_tn a b p)
  · show Sum.inr (p3_tj b a h2 (p3_tj a b h1 i), ζ) = Sum.inr (i, ζ)
    rw [p3_tj_tj]

theorem p3_sq_tj (a b : W → Bool) (h : ∀ ρ ∈ L', p3_tw b a ρ ∈ L) (i : J L') (ζ : W)
    (hb : below i ζ) : ∀ η, η ≤ ζ → sq (p3_tj b a h i) η = p3_tw b a (sq i) η := by
  rcases i with q | ρ
  · intro η hη
    exact cut_of_lt (hη.trans_lt hb)
  · intro η _
    rfl

theorem p3_nd_tj (a b : W → Bool) (h : ∀ ρ ∈ L', p3_tw b a ρ ∈ L) (i : J L') (ζ : W)
    (hb : below i ζ) : nd (sq (p3_tj b a h i)) ζ = nd (p3_tw b a (sq i)) ζ :=
  nd_congr fun η hη => p3_sq_tj a b h i ζ hb η hη.le

theorem p3_below_tj (a b : W → Bool) (h : ∀ ρ ∈ L', p3_tw b a ρ ∈ L) (i : J L') (ζ : W) :
    below (p3_tj b a h i) ζ ↔ below i ζ := by
  rcases i with q | ρ <;> exact Iff.rfl

theorem p3_bs_tj (a b : W → Bool) (h : ∀ ρ ∈ L', p3_tw b a ρ ∈ L) (i : J L') (ζ : W)
    (hb : below i ζ) : bs (p3_tj b a h i) ζ = p3_tj b a h (bs i ζ) := by
  show Sum.inl (nd (sq (p3_tj b a h i)) ζ, 0) = Sum.inl (p3_tn b a (nd (sq i) ζ), 0)
  rw [p3_tn_nd, p3_nd_tj a b h i ζ hb]

theorem p3_F_inr [WellFoundedLT W] (a b : W → Bool) (h : ∀ ρ ∈ L', p3_tw b a ρ ∈ L) (k : K L)
    (i : J L') (ζ : W) :
    F L' (p3_phi a b h k) (Sum.inr (i, ζ)) = F L k (Sum.inr (p3_tj b a h i, ζ)) := by
  by_cases hb : below i ζ
  swap
  · rw [F_of_not_act (fun hh => hb hh.1),
      F_of_not_act (fun hh => hb ((p3_below_tj a b h i ζ).1 hh.1))]
  have hact : (p3_phi a b h k).1 (nd (sq i) ζ) ≠ sq i ζ ↔
      k.1 (nd (sq (p3_tj b a h i)) ζ) ≠ sq (p3_tj b a h i) ζ := by
    rw [p3_nd_tj a b h i ζ hb, p3_sq_tj a b h i ζ hb ζ le_rfl]
    show xor (k.1 (p3_tn b a (nd (sq i) ζ))) (p3_fl a b (p3_tn b a (nd (sq i) ζ))) ≠ sq i ζ ↔ _
    rw [p3_tn_nd]
    generalize k.1 (nd (p3_tw b a (sq i)) ζ) = x
    by_cases hd : ∀ η, η < ζ → sq i η = b η
    · rw [p3_tw_pos hd]
      have hf : p3_fl a b (nd (p3_tw b a (sq i)) ζ) = xor (a ζ) (b ζ) :=
        if_pos (nd_congr fun η hη => (p3_tw_pre b a (sq i) ζ).2 hd η hη)
      rw [hf]
      generalize sq i ζ = s
      cases x <;> cases s <;> cases a ζ <;> cases b ζ <;> decide
    · rw [p3_tw_neg hd]
      have hf : p3_fl a b (nd (p3_tw b a (sq i)) ζ) = false :=
        if_neg fun he => hd ((p3_tw_pre b a (sq i) ζ).1 fun η hη => (nd_eq_iff.1 he).2 η hη)
      rw [hf, Bool.xor_false]
  by_cases ha : (p3_phi a b h k).1 (nd (sq i) ζ) ≠ sq i ζ
  · rw [F_of_act hb ha, F_of_act ((p3_below_tj a b h i ζ).2 hb) (hact.1 ha), p3_bs_tj a b h i ζ hb]
    rfl
  · rw [F_of_not_act (fun hh => ha hh.2), F_of_not_act (fun hh => ha (hact.2 hh.2))]

theorem p3_F_phi [WellFoundedLT W] (a b : W → Bool) (h : ∀ ρ ∈ L', p3_tw b a ρ ∈ L) (k : K L)
    (d : Node W ⊕ (J L' × W)) :
    F L' (p3_phi a b h k) d = xor (F L k (p3_tc b a h d)) (p3_cst a b d) := by
  rcases d with p | ⟨i, ζ⟩
  · rfl
  · rw [p3_F_inr]
    exact (Bool.xor_false _).symm

theorem p3_phi_psi [WellFoundedLT W] (a b : W → Bool) (h1 : ∀ ρ ∈ L, p3_tw a b ρ ∈ L')
    (h2 : ∀ ρ ∈ L', p3_tw b a ρ ∈ L) (k : K L') : p3_phi a b h2 (p3_psi a b h1 k) = k := by
  refine Prod.ext (funext fun p => ?_) (funext fun i => ?_)
  · show xor (xor (k.1 (p3_tn a b (p3_tn b a p))) (p3_fl a b (p3_tn b a p)))
      (p3_fl a b (p3_tn b a p)) = k.1 p
    rw [p3_tn_tn]
    cases k.1 p <;> cases p3_fl a b (p3_tn b a p) <;> decide
  · show k.2 (p3_tj a b h1 (p3_tj b a h2 i)) = k.2 i
    rw [p3_tj_tj]

end maps

theorem twist [WellFoundedLT W] {L : Set (W → Bool)} (hW : ∀ ξ : W, (Iio ξ).Countable)
    (hmod : ∀ ρ ∈ L, ∀ ρ', {ξ | ρ ξ ≠ ρ' ξ}.Countable → ρ' ∈ L) (g g1 : W → Bool) (hg1 : g1 ∉ L)
    (k : K (L \ {g})) (hg : IsPath k.1 g) :
    ∃ (e : X (L \ {g}) ≃ₜ X L) (k1 : K L), IsPath k1.1 g1 ∧ e (pt _ k) = pt L k1 := by
  have hθ : ∀ ρ ∈ L \ {g}, p3_tw g g1 ρ ∈ L := fun ρ hρ =>
    hmod ρ hρ.1 _ (p3_tw_countable hW g g1 ρ hρ.2)
  have hθ' : ∀ ρ ∈ L, p3_tw g1 g ρ ∈ L \ {g} := by
    intro ρ hρ
    have hne : ρ ≠ g1 := fun he => hg1 (he ▸ hρ)
    refine ⟨hmod ρ hρ _ (p3_tw_countable hW g1 g ρ hne), fun he => hne ?_⟩
    have he' : p3_tw g1 g ρ = g := he
    calc ρ = p3_tw g g1 (p3_tw g1 g ρ) := (p3_tw_tw g1 g ρ).symm
      _ = g1 := by rw [he', p3_tw_self]
  have hc : Continuous fun k : K (L \ {g}) => F L (p3_phi g g1 hθ' k) := by
    refine continuous_pi fun d => ?_
    exact ((continuous_of_discreteTopology (f := fun x : Bool => xor x (p3_cst g g1 d))).comp
      ((continuous_apply (p3_tc g1 g hθ' d)).comp (continuous_F (L := L \ {g})))).congr
      fun k => (p3_F_phi g g1 hθ' k d).symm
  have hi : ∀ k k' : K (L \ {g}), F (L \ {g}) k = F (L \ {g}) k' ↔
      F L (p3_phi g g1 hθ' k) = F L (p3_phi g g1 hθ' k') := by
    intro k k'
    constructor
    · intro hk
      funext d
      rw [p3_F_phi, p3_F_phi, hk]
    · intro hk
      funext d
      have h := congrFun hk (p3_tc g g1 hθ d)
      rw [p3_F_phi, p3_F_phi, p3_tc_tc] at h
      exact p3_xor_cancel h
  have hs : ∀ k' : K L, ∃ k : K (L \ {g}), F L (p3_phi g g1 hθ' k) = F L k' := fun k' =>
    ⟨p3_psi g g1 hθ k', by rw [p3_phi_psi]⟩
  obtain ⟨e, he⟩ := exists_homeo (p3_phi g g1 hθ') hc hi hs
  refine ⟨e, p3_phi g g1 hθ' k, fun ξ => ?_, he k⟩
  show xor (k.1 (p3_tn g1 g (nd g1 ξ))) (p3_fl g g1 (p3_tn g1 g (nd g1 ξ))) = g1 ξ
  rw [p3_tn_nd, p3_tw_self, hg ξ]
  have hf : p3_fl g g1 (nd g ξ) = xor (g ξ) (g1 ξ) := if_pos rfl
  rw [hf]
  cases g ξ <;> cases g1 ξ <;> decide

end p3

end OMA.Dyad

namespace OMA.Dyad
open Set Cardinal Filter Topology
universe u
section p4
variable {W : Type u} [LinearOrder W] {L : Set (W → Bool)}

/-- z leaves g at level ζ. -/
def p4u (g : W → Bool) (z : Node W → Bool) (ζ : W) : Prop := z (nd g ζ) ≠ g ζ

/-- m is the active level below ξ that comes first in the enumeration j ξ. -/
def p4M (g : W → Bool) (j : W → W → ℕ) (z : Node W → Bool) (ξ m : W) : Prop :=
  m < ξ ∧ p4u g z m ∧ ∀ ζ, ζ < ξ → p4u g z ζ → j ξ m ≤ j ξ ζ

theorem p4_M_exists {g : W → Bool} {j : W → W → ℕ} {z : Node W → Bool} {ξ ζ : W} (h : ζ < ξ)
    (hu : p4u g z ζ) : ∃ m, p4M g j z ξ m := by
  classical
  have hex : ∃ n, ∃ ζ, ζ < ξ ∧ p4u g z ζ ∧ j ξ ζ = n := ⟨_, ζ, h, hu, rfl⟩
  obtain ⟨m, hm, hum, hjm⟩ := Nat.find_spec hex
  exact ⟨m, hm, hum, fun ζ' h' hu' => hjm ▸ Nat.find_min' hex ⟨ζ', h', hu', rfl⟩⟩

theorem p4_M_unique {g : W → Bool} {j : W → W → ℕ} (hj : ∀ ξ, InjOn (j ξ) (Iio ξ))
    {z : Node W → Bool} {ξ m m' : W} (h : p4M g j z ξ m) (h' : p4M g j z ξ m') : m = m' :=
  hj ξ h.1 h'.1 (le_antisymm (h.2.2 _ h'.1 h'.2.1) (h'.2.2 _ h.1 h.2.1))

/-- The node index of level ξ on g, copy n. -/
abbrev p4n (L : Set (W → Bool)) (g : W → Bool) (ξ : W) (n : ℕ) : J L := Sum.inl (nd g ξ, n)

theorem p4_exists_A [WellFoundedLT W] (g : W → Bool) (hg : g ∈ L) (j : W → W → ℕ)
    (hj : ∀ ξ, InjOn (j ξ) (Iio ξ)) :
    ∃ A : K L → W → Bool,
      (∀ k ξ η, η ⋖ ξ → A k ξ = xor (xor (A k η) (k.2 (p4n L g η 0))) (k.2 (Sum.inr ⟨g, hg⟩))) ∧
      (∀ k ξ m, (∀ η, ¬ η ⋖ ξ) → p4M g j k.1 ξ m →
        A k ξ = xor (xor (A k m) (k.2 (p4n L g ξ 1))) (k.2 (p4n L g ξ 0))) := by
  classical
  have key : ∀ k : K L, ∃ A : W → Bool,
      (∀ ξ η, η ⋖ ξ → A ξ = xor (xor (A η) (k.2 (p4n L g η 0))) (k.2 (Sum.inr ⟨g, hg⟩))) ∧
      (∀ ξ m, (∀ η, ¬ η ⋖ ξ) → p4M g j k.1 ξ m →
        A ξ = xor (xor (A m) (k.2 (p4n L g ξ 1))) (k.2 (p4n L g ξ 0))) := by
    intro k
    let G : (ξ : W) → ((η : W) → η < ξ → Bool) → Bool := fun ξ A =>
      if h : ∃ η, η ⋖ ξ then
        xor (xor (A h.choose h.choose_spec.lt) (k.2 (p4n L g h.choose 0))) (k.2 (Sum.inr ⟨g, hg⟩))
      else if h' : ∃ m, p4M g j k.1 ξ m then
        xor (xor (A h'.choose h'.choose_spec.1) (k.2 (p4n L g ξ 1))) (k.2 (p4n L g ξ 0))
      else false
    let wf : WellFounded (fun a b : W => a < b) := wellFounded_lt
    refine ⟨wf.fix G, fun ξ η hη => ?_, fun ξ m hξ hm => ?_⟩
    · have h : ∃ η, η ⋖ ξ := ⟨η, hη⟩
      have h1 : h.choose = η := h.choose_spec.unique_left hη
      rw [wf.fix_eq G ξ]
      change dite _ _ _ = _
      rw [dif_pos h]
      change xor (xor (wf.fix G h.choose) (k.2 (p4n L g h.choose 0))) (k.2 (Sum.inr ⟨g, hg⟩)) = _
      rw [h1]
    · have h : ¬ ∃ η, η ⋖ ξ := fun ⟨η, hη⟩ => hξ η hη
      have h' : ∃ m, p4M g j k.1 ξ m := ⟨m, hm⟩
      have h1 : h'.choose = m := p4_M_unique hj h'.choose_spec hm
      rw [wf.fix_eq G ξ]
      change dite _ _ _ = _
      rw [dif_neg h, dif_pos h']
      change xor (xor (wf.fix G h'.choose) (k.2 (p4n L g ξ 1))) (k.2 (p4n L g ξ 0)) = _
      rw [h1]
  choose A h1 h2 using key
  exact ⟨A, h1, h2⟩

/-- The index i leaves g first at level ξ. -/
def p4L (g : W → Bool) (i : J L) (ξ : W) : Prop :=
  below i ξ ∧ sq i ξ ≠ g ξ ∧ ∀ ζ, ζ < ξ → sq i ζ = g ζ

theorem p4L_unique {g : W → Bool} {i : J L} {ξ ξ' : W} (h : p4L g i ξ) (h' : p4L g i ξ') : ξ = ξ' := by
  rcases lt_trichotomy ξ ξ' with hh | hh | hh
  · exact absurd (h'.2.2 ξ hh) h.2.1
  · exact hh
  · exact absurd (h.2.2 ξ' hh) h'.2.1

theorem p4_below_mono {i : J L} {ξ ζ : W} (h : below i ξ) (hz : ζ < ξ) : below i ζ := by
  rcases i with p | g
  · exact lt_trans hz h
  · trivial

theorem p4_nd_not_L {g : W → Bool} {ξ ξ' : W} {n : ℕ} : ¬ p4L g (p4n L g ξ n) ξ' := by
  rintro ⟨h1, h2, -⟩
  exact h2 (cut_of_lt h1)

theorem p4_cases [WellFoundedLT W] (g : W → Bool) (i : J (L \ {g})) :
    (∃ ξ n, i = p4n (L \ {g}) g ξ n) ∨ ∃ ξ, p4L g i ξ := by
  classical
  by_cases h : ∃ ξ, below i ξ ∧ sq i ξ ≠ g ξ
  · right
    let wf : WellFounded (fun a b : W => a < b) := wellFounded_lt
    refine ⟨wf.min {ξ | below i ξ ∧ sq i ξ ≠ g ξ} h, (wf.min_mem _ h).1, (wf.min_mem _ h).2, ?_⟩
    intro ζ hζ
    by_contra hne
    exact wf.not_lt_min _ (show ζ ∈ {ξ | below i ξ ∧ sq i ξ ≠ g ξ} from
      ⟨p4_below_mono (wf.min_mem _ h).1 hζ, hne⟩) hζ
  · left
    push Not at h
    rcases i with ⟨p, n⟩ | ρ
    · refine ⟨p.1.1, n, ?_⟩
      have h1 : p = nd g p.1.1 := (node_eq p).trans (nd_congr fun η hη => h η hη)
      change Sum.inl (p, n) = Sum.inl (nd g p.1.1, n)
      rw [← h1]
    · exact absurd (funext fun η => h η trivial) ρ.2.2

/-- Inclusion of the indices. -/
def p4i (g : W → Bool) : J (L \ {g}) → J L
  | Sum.inl p => Sum.inl p
  | Sum.inr ρ => Sum.inr ⟨ρ.1, ρ.2.1⟩

theorem p4i_sq (g : W → Bool) (i : J (L \ {g})) : sq (p4i g i) = sq i := by
  rcases i with p | ρ <;> rfl

theorem p4i_below (g : W → Bool) (i : J (L \ {g})) (ζ : W) : below (p4i g i) ζ ↔ below i ζ := by
  rcases i with p | ρ <;> rfl

theorem p4i_bs (g : W → Bool) (i : J (L \ {g})) (ζ : W) : p4i g (bs i ζ) = bs (p4i g i) ζ := by
  rcases i with p | ρ <;> rfl

theorem p4_exists_Y [WellFoundedLT W] (g : W → Bool) (A : K L → W → Bool) :
    ∃ Y : K L → J (L \ {g}) → Bool,
      (∀ k ξ, Y k (p4n _ g ξ 0) = A k ξ) ∧
      (∀ k ξ n, (∃ η, η ⋖ ξ) → Y k (p4n _ g ξ (n+1)) =
        xor (xor (A k ξ) (k.2 (p4n L g ξ 0))) (k.2 (p4n L g ξ (n+1)))) ∧
      (∀ k ξ n, (∀ η, ¬ η ⋖ ξ) → Y k (p4n _ g ξ (n+1)) =
        xor (xor (A k ξ) (k.2 (p4n L g ξ 0))) (k.2 (p4n L g ξ (n+2)))) ∧
      (∀ k i ξ, p4L g i ξ → Y k i =
        xor (xor (A k ξ) (k.2 (p4n L g ξ 0))) (k.2 (p4i g i))) := by
  classical
  have key : ∀ (k : K L) (i : J (L \ {g})), ∃ b : Bool,
      (∀ ξ, i = p4n _ g ξ 0 → b = A k ξ) ∧
      (∀ ξ n, (∃ η, η ⋖ ξ) → i = p4n _ g ξ (n+1) → b =
        xor (xor (A k ξ) (k.2 (p4n L g ξ 0))) (k.2 (p4n L g ξ (n+1)))) ∧
      (∀ ξ n, (∀ η, ¬ η ⋖ ξ) → i = p4n _ g ξ (n+1) → b =
        xor (xor (A k ξ) (k.2 (p4n L g ξ 0))) (k.2 (p4n L g ξ (n+2)))) ∧
      (∀ ξ, p4L g i ξ → b =
        xor (xor (A k ξ) (k.2 (p4n L g ξ 0))) (k.2 (p4i g i))) := by
    intro k i
    have inj : ∀ {ξ ξ' : W} {n n' : ℕ}, p4n (L \ {g}) g ξ n = p4n _ g ξ' n' → ξ = ξ' ∧ n = n' := by
      intro ξ ξ' n n' h
      have h1 := Sum.inl.inj h
      exact ⟨(nd_eq_iff.1 (congrArg Prod.fst h1)).1, congrArg Prod.snd h1⟩
    rcases p4_cases g i with ⟨ξ, n, rfl⟩ | ⟨ξ, hξ⟩
    · rcases n with _ | n
      · refine ⟨A k ξ, ?_, ?_, ?_, fun ξ' h => absurd h p4_nd_not_L⟩
        · intro ξ' h
          rw [(inj h).1]
        · intro ξ' n' _ h
          exact absurd (inj h).2 (by omega)
        · intro ξ' n' _ h
          exact absurd (inj h).2 (by omega)
      · by_cases hp : ∃ η, η ⋖ ξ
        · refine ⟨xor (xor (A k ξ) (k.2 (p4n L g ξ 0))) (k.2 (p4n L g ξ (n+1))), ?_, ?_, ?_,
            fun ξ' h => absurd h p4_nd_not_L⟩
          · intro ξ' h
            exact absurd (inj h).2 (by omega)
          · intro ξ' n' _ h
            obtain ⟨rfl, h2⟩ := inj h
            obtain rfl : n = n' := by omega
            rfl
          · intro ξ' n' h' h
            obtain ⟨rfl, h2⟩ := inj h
            obtain ⟨η, hη⟩ := hp
            exact absurd hη (h' η)
        · refine ⟨xor (xor (A k ξ) (k.2 (p4n L g ξ 0))) (k.2 (p4n L g ξ (n+2))), ?_, ?_, ?_,
            fun ξ' h => absurd h p4_nd_not_L⟩
          · intro ξ' h
            exact absurd (inj h).2 (by omega)
          · intro ξ' n' h' h
            obtain ⟨rfl, h2⟩ := inj h
            exact absurd h' hp
          · intro ξ' n' _ h
            obtain ⟨rfl, h2⟩ := inj h
            obtain rfl : n = n' := by omega
            rfl
    · refine ⟨xor (xor (A k ξ) (k.2 (p4n L g ξ 0))) (k.2 (p4i g i)), ?_, ?_, ?_, ?_⟩
      · rintro ξ' rfl
        exact absurd hξ p4_nd_not_L
      · rintro ξ' n' _ rfl
        exact absurd hξ p4_nd_not_L
      · rintro ξ' n' _ rfl
        exact absurd hξ p4_nd_not_L
      · intro ξ' h'
        rw [p4L_unique hξ h']
  choose Y h1 h2 h3 h4 using key
  exact ⟨Y, fun k ξ => h1 k _ ξ rfl, fun k ξ n h => h2 k _ ξ n h rfl, fun k ξ n h => h3 k _ ξ n h rfl,
    fun k i ξ h => h4 k i ξ h⟩

/-- Along l the points of the space converge to the point of k0. -/
def p4C (l : Filter (K L)) (k0 : K L) : Prop := ∀ d, ∀ᶠ k in l, F L k d = F L k0 d

theorem p4C_z {l : Filter (K L)} {k0 : K L} (h : p4C l k0) (p : Node W) :
    ∀ᶠ k in l, k.1 p = k0.1 p := h (Sum.inl p)

theorem p4C_y {l : Filter (K L)} {k0 : K L} (h : p4C l k0) (i : J L) (ζ : W) (hb : below i ζ)
    (ha : k0.1 (nd (sq i) ζ) ≠ sq i ζ) :
    ∀ᶠ k in l, xor (k.2 i) (k.2 (bs i ζ)) = xor (k0.2 i) (k0.2 (bs i ζ)) := by
  filter_upwards [h (Sum.inr (i, ζ)), p4C_z h (nd (sq i) ζ)] with k h1 h2
  rwa [F_of_act hb ha, F_of_act hb (by rw [h2]; exact ha)] at h1

theorem p4_bs_nd {g : W → Bool} {ξ ζ : W} {n : ℕ} (h : ζ < ξ) :
    bs (p4n L g ξ n) ζ = p4n L g ζ 0 := by
  change Sum.inl (nd (cut g ξ) ζ, 0) = Sum.inl (nd g ζ, 0)
  rw [nd_cut h.le]

theorem p4C_nd {l : Filter (K L)} {k0 : K L} (h : p4C l k0) {g : W → Bool} {ξ ζ : W} (n : ℕ)
    (hz : ζ < ξ) (hu : p4u g k0.1 ζ) :
    ∀ᶠ k in l, xor (k.2 (p4n L g ξ n)) (k.2 (p4n L g ζ 0)) =
      xor (k0.2 (p4n L g ξ n)) (k0.2 (p4n L g ζ 0)) := by
  have h1 := p4C_y h (p4n L g ξ n) ζ hz (by
    change k0.1 (nd (cut g ξ) ζ) ≠ cut g ξ ζ
    rw [nd_cut hz.le, cut_of_lt hz]
    exact hu)
  rwa [p4_bs_nd hz] at h1

theorem p4C_top {l : Filter (K L)} {k0 : K L} (h : p4C l k0) {g : W → Bool} (hg : g ∈ L) {ζ : W}
    (hu : p4u g k0.1 ζ) :
    ∀ᶠ k in l, xor (k.2 (Sum.inr ⟨g, hg⟩)) (k.2 (p4n L g ζ 0)) =
      xor (k0.2 (Sum.inr ⟨g, hg⟩)) (k0.2 (p4n L g ζ 0)) :=
  p4C_y h (Sum.inr ⟨g, hg⟩) ζ trivial hu

theorem p4C_M {l : Filter (K L)} {k0 : K L} (h : p4C l k0) {g : W → Bool} {j : W → W → ℕ}
    (hj : ∀ ξ, InjOn (j ξ) (Iio ξ)) {ξ m : W} (hm : p4M g j k0.1 ξ m) :
    ∀ᶠ k in l, p4M g j k.1 ξ m := by
  have hfin : {ζ | ζ < ξ ∧ j ξ ζ < j ξ m}.Finite := by
    refine Set.Finite.of_finite_image (f := j ξ) ((finite_Iio (j ξ m)).subset ?_) ?_
    · rintro _ ⟨ζ, hζ, rfl⟩
      exact hζ.2
    · intro a ha b hb hab
      exact hj ξ ha.1 hb.1 hab
  have h1 : ∀ᶠ k in l, ∀ ζ ∈ {ζ | ζ < ξ ∧ j ξ ζ < j ξ m}, k.1 (nd g ζ) = k0.1 (nd g ζ) :=
    (eventually_all_finite hfin).2 fun ζ _ => p4C_z h (nd g ζ)
  filter_upwards [h1, p4C_z h (nd g m)] with k h2 h3
  refine ⟨hm.1, ?_, fun ζ hζ hu => ?_⟩
  · have := hm.2.1
    unfold p4u at this ⊢
    rwa [h3]
  · by_contra hlt
    push Not at hlt
    have h4 := h2 ζ ⟨hζ, hlt⟩
    unfold p4u at hu
    rw [h4] at hu
    exact absurd (hm.2.2 ζ hζ hu) (not_le.2 hlt)

theorem p4b0 : ∀ x a x' a' : Bool, xor x a = xor x' a' → x = xor (xor x' a') a := by decide

theorem p4b1 (x aη aζ t x' aη' aζ' t' aζ0 aζ0' : Bool) (h1 : xor x aζ = xor x' aζ')
    (h2 : xor aη aζ0 = xor aη' aζ0') (h3 : xor t aζ0 = xor t' aζ0') :
    xor (xor (xor x aη) t) aζ = xor (xor (xor x' aη') t') aζ' := by
  rw [p4b0 _ _ _ _ h1, p4b0 _ _ _ _ h2, p4b0 _ _ _ _ h3]
  cases aζ <;> cases aζ0 <;> cases aζ0' <;> cases x' <;> cases aη' <;> cases t' <;> cases aζ' <;> rfl

theorem p4b2 : ∀ x aη t x' aη' t' : Bool, xor t aη = xor t' aη' →
    xor (xor (xor x aη) t) x = xor (xor (xor x' aη') t') x' := by decide

theorem p4_A_conv [WellFoundedLT W] {g : W → Bool} (hg : g ∈ L) {j : W → W → ℕ}
    (hj : ∀ ξ, InjOn (j ξ) (Iio ξ)) {A : K L → W → Bool}
    (hA1 : ∀ k ξ η, η ⋖ ξ → A k ξ = xor (xor (A k η) (k.2 (p4n L g η 0))) (k.2 (Sum.inr ⟨g, hg⟩)))
    (hA2 : ∀ k ξ m, (∀ η, ¬ η ⋖ ξ) → p4M g j k.1 ξ m →
        A k ξ = xor (xor (A k m) (k.2 (p4n L g ξ 1))) (k.2 (p4n L g ξ 0)))
    {l : Filter (K L)} {k0 : K L} (h : p4C l k0) (ξ : W) :
    ∀ ζ, ζ < ξ → p4u g k0.1 ζ → ∀ᶠ k in l, xor (A k ξ) (A k ζ) = xor (A k0 ξ) (A k0 ζ) := by
  induction ξ using WellFoundedLT.induction with
  | _ ξ ih =>
  intro ζ hζ hu
  by_cases hp : ∃ η, η ⋖ ξ
  · obtain ⟨η, hη⟩ := hp
    rcases (hη.le_of_lt hζ).lt_or_eq with hlt | rfl
    · filter_upwards [ih η hη.lt ζ hlt hu, p4C_nd h 0 hlt hu, p4C_top h hg hu] with k h1 h2 h3
      rw [hA1 k ξ η hη, hA1 k0 ξ η hη]
      exact p4b1 _ _ _ _ _ _ _ _ _ _ h1 h2 h3
    · filter_upwards [p4C_top h hg hu] with k h3
      rw [hA1 k ξ ζ hη, hA1 k0 ξ ζ hη]
      exact p4b2 _ _ _ _ _ _ h3
  · have hp' : ∀ η, ¬ η ⋖ ξ := fun η hη => hp ⟨η, hη⟩
    obtain ⟨m, hm⟩ := p4_M_exists (j := j) hζ hu
    have h0 : ∀ᶠ k in l, xor (A k m) (A k ζ) = xor (A k0 m) (A k0 ζ) := by
      rcases lt_trichotomy m ζ with hlt | rfl | hlt
      · filter_upwards [ih ζ hζ m hlt hm.2.1] with k h1
        rw [Bool.xor_comm (A k m), Bool.xor_comm (A k0 m)]
        exact h1
      · exact Eventually.of_forall fun k => by rw [Bool.xor_self, Bool.xor_self]
      · exact ih m hm.1 ζ hlt hu
    filter_upwards [h0, p4C_M h hj hm, p4C_nd h 1 hζ hu, p4C_nd h 0 hζ hu] with k h1 h2 h3 h4
    rw [hA2 k ξ m hp' h2, hA2 k0 ξ m hp' hm]
    exact p4b1 _ _ _ _ _ _ _ _ _ _ h1 h3 h4

theorem p4L_bs {g : W → Bool} {i : J (L \ {g})} {ξ ζ : W} (h : p4L g i ξ) (hz : ξ < ζ) :
    p4L g (bs i ζ) ξ := by
  refine ⟨hz, ?_, fun η hη => ?_⟩
  · change cut (sq i) ζ ξ ≠ g ξ
    rw [cut_of_lt hz]
    exact h.2.1
  · change cut (sq i) ζ η = g η
    rw [cut_of_lt (hη.trans hz)]
    exact h.2.2 η hη

theorem p4L_bs_le {g : W → Bool} {L' : Set (W → Bool)} {i : J L'} {ξ ζ : W} (h : p4L g i ξ) (hz : ζ ≤ ξ) :
    bs i ζ = p4n L' g ζ 0 := by
  change Sum.inl (nd (sq i) ζ, 0) = Sum.inl (nd g ζ, 0)
  rw [nd_congr fun η hη => h.2.2 η (hη.trans_le hz)]

theorem p4L_nd {g : W → Bool} {L' : Set (W → Bool)} {i : J L'} {ξ ζ : W} (h : p4L g i ξ) (hz : ζ ≤ ξ) :
    nd (sq i) ζ = nd g ζ :=
  nd_congr fun η hη => h.2.2 η (hη.trans_le hz)

/-- Every active pair of L minus g, in terms of the levels on g. -/
theorem p4_pairs [WellFoundedLT W] {g : W → Bool} {z : Node W → Bool} (i : J (L \ {g})) (ζ : W)
    (hb : below i ζ) (ha : z (nd (sq i) ζ) ≠ sq i ζ) :
    (∃ ξ n, i = p4n (L \ {g}) g ξ n ∧ ζ < ξ ∧ p4u g z ζ ∧ bs i ζ = p4n (L \ {g}) g ζ 0) ∨
    (∃ ξ, p4L g i ξ ∧ ζ < ξ ∧ p4u g z ζ ∧ bs i ζ = p4n (L \ {g}) g ζ 0) ∨
    (p4L g i ζ ∧ bs i ζ = p4n (L \ {g}) g ζ 0) ∨
    (∃ ξ, p4L g i ξ ∧ p4L g (bs i ζ) ξ) := by
  rcases p4_cases g i with ⟨ξ, n, rfl⟩ | ⟨ξ, hξ⟩
  · left
    have hz : ζ < ξ := hb
    refine ⟨ξ, n, rfl, hz, ?_, p4_bs_nd hz⟩
    change z (nd (cut g ξ) ζ) ≠ cut g ξ ζ at ha
    rwa [nd_cut hz.le, cut_of_lt hz] at ha
  · right
    rcases lt_trichotomy ζ ξ with hlt | rfl | hlt
    · left
      refine ⟨ξ, hξ, hlt, ?_, p4L_bs_le hξ hlt.le⟩
      rwa [p4L_nd hξ hlt.le, hξ.2.2 ζ hlt] at ha
    · exact Or.inr (Or.inl ⟨hξ, p4L_bs_le hξ le_rfl⟩)
    · exact Or.inr (Or.inr ⟨ξ, hξ, p4L_bs hξ hlt⟩)

theorem p4b3 (x a c x' a' c' aζ aζ' xζ xζ' : Bool) (h1 : xor x xζ = xor x' xζ')
    (h2 : xor a aζ = xor a' aζ') (h3 : xor c aζ = xor c' aζ') :
    xor (xor (xor x a) c) xζ = xor (xor (xor x' a') c') xζ' :=
  p4b1 _ _ _ _ _ _ _ _ _ _ h1 h2 h3

theorem p4b4 : ∀ x a y x' a' y' : Bool, xor y a = xor y' a' →
    xor (xor (xor x a) y) x = xor (xor (xor x' a') y') x' := by decide

theorem p4b5 (x a y w x' a' y' w' : Bool) (h : xor y w = xor y' w') :
    xor (xor (xor x a) y) (xor (xor x a) w) = xor (xor (xor x' a') y') (xor (xor x' a') w') := by
  rw [p4b0 _ _ _ _ h]
  cases x <;> cases a <;> cases x' <;> cases a' <;> cases w <;> simp

theorem p4c1 : ∀ x a t : Bool, xor (xor (xor x a) t) x = xor a t := by decide

theorem p4c2 : ∀ x a t w : Bool, xor (xor (xor x a) t) w = xor (xor a t) (xor x w) := by decide

theorem p4c3 : ∀ p q p' : Bool, xor p q = xor p' q → p = p' := by decide

theorem p4c4 : ∀ x a y w : Bool, xor (xor (xor x a) y) (xor (xor x a) w) = xor y w := by decide

theorem p4c5 : ∀ a b t : Bool, xor a b = xor (xor a t) (xor b t) := by decide

theorem p4c6 : ∀ a b c : Bool, xor c b = xor (xor a c) (xor a b) := by decide

theorem p4c7 (x a t w x' a' t' w' : Bool) (h : xor (xor (xor x a) t) w = xor (xor (xor x' a') t') w')
    (h2 : xor x w = xor x' w') : xor a t = xor a' t' := by
  rw [p4c2, p4c2 x', h2] at h
  exact p4c3 _ _ _ h

theorem p4d1 : ∀ x p q : Bool, xor (xor (xor x (xor p q)) false) q = xor x p := by decide

theorem p4d2 : ∀ x a p q : Bool, xor (xor (xor x (xor (xor a p) q)) a) p = xor x q := by decide

theorem p4d3 : ∀ x a p y w q : Bool, xor x p = xor w q →
    xor (xor (xor x a) (xor (xor a p) y)) w = xor y q := by decide

theorem p4d4 : ∀ x p w q : Bool, xor x p = xor w q → xor x w = xor p q := by decide

theorem p4d5 : ∀ x a p y : Bool, xor (xor (xor x a) (xor (xor a p) y)) x = xor y p := by decide

theorem p4d6 : ∀ x a p y w : Bool,
    xor (xor (xor x a) (xor (xor a p) y)) (xor (xor x a) (xor (xor a p) w)) = xor y w := by decide

theorem p4_Y_conv [WellFoundedLT W] {g : W → Bool} (hg : g ∈ L) {j : W → W → ℕ}
    (hj : ∀ ξ, InjOn (j ξ) (Iio ξ)) {A : K L → W → Bool}
    (hA1 : ∀ k ξ η, η ⋖ ξ → A k ξ = xor (xor (A k η) (k.2 (p4n L g η 0))) (k.2 (Sum.inr ⟨g, hg⟩)))
    (hA2 : ∀ k ξ m, (∀ η, ¬ η ⋖ ξ) → p4M g j k.1 ξ m →
        A k ξ = xor (xor (A k m) (k.2 (p4n L g ξ 1))) (k.2 (p4n L g ξ 0)))
    {Y : K L → J (L \ {g}) → Bool}
    (hY0 : ∀ k ξ, Y k (p4n _ g ξ 0) = A k ξ)
    (hY1 : ∀ k ξ n, (∃ η, η ⋖ ξ) → Y k (p4n _ g ξ (n+1)) =
        xor (xor (A k ξ) (k.2 (p4n L g ξ 0))) (k.2 (p4n L g ξ (n+1))))
    (hY2 : ∀ k ξ n, (∀ η, ¬ η ⋖ ξ) → Y k (p4n _ g ξ (n+1)) =
        xor (xor (A k ξ) (k.2 (p4n L g ξ 0))) (k.2 (p4n L g ξ (n+2))))
    (hY3 : ∀ k i ξ, p4L g i ξ → Y k i =
        xor (xor (A k ξ) (k.2 (p4n L g ξ 0))) (k.2 (p4i g i)))
    {l : Filter (K L)} {k0 : K L} (h : p4C l k0) (d : Node W ⊕ (J (L \ {g}) × W)) :
    ∀ᶠ k in l, F (L \ {g}) (k.1, Y k) d = F (L \ {g}) (k0.1, Y k0) d := by
  rcases d with p | ⟨i, ζ⟩
  · exact p4C_z h p
  by_cases hact : below i ζ ∧ k0.1 (nd (sq i) ζ) ≠ sq i ζ
  · have hAc := p4_A_conv hg hj hA1 hA2 h
    have hyi : ∀ᶠ k in l, xor (k.2 (p4i g i)) (k.2 (p4i g (bs i ζ))) =
        xor (k0.2 (p4i g i)) (k0.2 (p4i g (bs i ζ))) := by
      rw [p4i_bs]
      exact p4C_y h (p4i g i) ζ ((p4i_below g i ζ).2 hact.1) (by rw [p4i_sq]; exact hact.2)
    have main : ∀ᶠ k in l, xor (Y k i) (Y k (bs i ζ)) = xor (Y k0 i) (Y k0 (bs i ζ)) := by
      rcases p4_pairs i ζ hact.1 hact.2 with ⟨ξ, n, rfl, hz, hu, hbs⟩ | ⟨ξ, hξ, hz, hu, hbs⟩ |
        ⟨hξ, hbs⟩ | ⟨ξ, hξ, hξ'⟩
      · rw [hbs]
        rcases n with _ | n
        · filter_upwards [hAc ξ ζ hz hu] with k h1
          rw [hY0, hY0, hY0, hY0]
          exact h1
        · by_cases hp : ∃ η, η ⋖ ξ
          · filter_upwards [hAc ξ ζ hz hu, p4C_nd h 0 hz hu, p4C_nd h (n+1) hz hu] with k h1 h2 h3
            rw [hY0, hY0, hY1 k ξ n hp, hY1 k0 ξ n hp]
            exact p4b3 _ _ _ _ _ _ _ _ _ _ h1 h2 h3
          · have hp' : ∀ η, ¬ η ⋖ ξ := fun η hη => hp ⟨η, hη⟩
            filter_upwards [hAc ξ ζ hz hu, p4C_nd h 0 hz hu, p4C_nd h (n+2) hz hu] with k h1 h2 h3
            rw [hY0, hY0, hY2 k ξ n hp', hY2 k0 ξ n hp']
            exact p4b3 _ _ _ _ _ _ _ _ _ _ h1 h2 h3
      · rw [hbs] at hyi ⊢
        filter_upwards [hAc ξ ζ hz hu, p4C_nd h 0 hz hu, hyi] with k h1 h2 h3
        rw [hY0, hY0, hY3 k i ξ hξ, hY3 k0 i ξ hξ]
        exact p4b3 _ _ _ _ _ _ _ _ _ _ h1 h2 h3
      · rw [hbs] at hyi ⊢
        filter_upwards [hyi] with k h3
        rw [hY0, hY0, hY3 k i ζ hξ, hY3 k0 i ζ hξ]
        exact p4b4 _ _ _ _ _ _ h3
      · filter_upwards [hyi] with k h3
        rw [hY3 k i ξ hξ, hY3 k0 i ξ hξ, hY3 k _ ξ hξ', hY3 k0 _ ξ hξ']
        exact p4b5 _ _ _ _ _ _ _ _ h3
    filter_upwards [main, p4C_z h (nd (sq i) ζ)] with k h1 h2
    have ha : (k.1, Y k).1 (nd (sq i) ζ) ≠ sq i ζ := by
      change k.1 (nd (sq i) ζ) ≠ sq i ζ
      rw [h2]
      exact hact.2
    rw [F_of_act (k := (k.1, Y k)) hact.1 ha, F_of_act (k := (k0.1, Y k0)) hact.1 hact.2]
    exact h1
  · filter_upwards [p4C_z h (nd (sq i) ζ)] with k h2
    rw [F_of_not_act (k := (k0.1, Y k0)) hact, F_of_not_act]
    change ¬ (below i ζ ∧ k.1 (nd (sq i) ζ) ≠ sq i ζ)
    rw [h2]
    exact hact

theorem p4_J_cases (g : W → Bool) (hg : g ∈ L) (i : J L) :
    i = Sum.inr ⟨g, hg⟩ ∨ ∃ i' : J (L \ {g}), i = p4i g i' := by
  rcases i with p | ⟨ρ, hρ⟩
  · exact Or.inr ⟨Sum.inl p, rfl⟩
  · by_cases h : ρ = g
    · subst h
      exact Or.inl rfl
    · exact Or.inr ⟨Sum.inr ⟨ρ, hρ, h⟩, rfl⟩

theorem p4_inj [WellFoundedLT W] {g : W → Bool} (hg : g ∈ L) {j : W → W → ℕ}
    (hs : ∀ η : W, ∃ ξ, η ⋖ ξ) {A : K L → W → Bool}
    (hA1 : ∀ k ξ η, η ⋖ ξ → A k ξ = xor (xor (A k η) (k.2 (p4n L g η 0))) (k.2 (Sum.inr ⟨g, hg⟩)))
    (hA2 : ∀ k ξ m, (∀ η, ¬ η ⋖ ξ) → p4M g j k.1 ξ m →
        A k ξ = xor (xor (A k m) (k.2 (p4n L g ξ 1))) (k.2 (p4n L g ξ 0)))
    {Y : K L → J (L \ {g}) → Bool}
    (hY0 : ∀ k ξ, Y k (p4n _ g ξ 0) = A k ξ)
    (hY1 : ∀ k ξ n, (∃ η, η ⋖ ξ) → Y k (p4n _ g ξ (n+1)) =
        xor (xor (A k ξ) (k.2 (p4n L g ξ 0))) (k.2 (p4n L g ξ (n+1))))
    (hY2 : ∀ k ξ n, (∀ η, ¬ η ⋖ ξ) → Y k (p4n _ g ξ (n+1)) =
        xor (xor (A k ξ) (k.2 (p4n L g ξ 0))) (k.2 (p4n L g ξ (n+2))))
    (hY3 : ∀ k i ξ, p4L g i ξ → Y k i =
        xor (xor (A k ξ) (k.2 (p4n L g ξ 0))) (k.2 (p4i g i)))
    (k k' : K L) (h : F (L \ {g}) (k.1, Y k) = F (L \ {g}) (k'.1, Y k')) : F L k = F L k' := by
  obtain ⟨hz0, hp⟩ := F_eq_iff.1 h
  have hz1 : k.1 = k'.1 := hz0
  replace hp : ∀ i ζ, below i ζ → k.1 (nd (sq i) ζ) ≠ sq i ζ →
      xor (Y k i) (Y k (bs i ζ)) = xor (Y k' i) (Y k' (bs i ζ)) := hp
  have H1 : ∀ ξ ζ, ζ < ξ → p4u g k.1 ζ → xor (A k ξ) (A k ζ) = xor (A k' ξ) (A k' ζ) := by
    intro ξ ζ hz hu
    have h1 := hp (p4n _ g ξ 0) ζ hz (by
      change k.1 (nd (cut g ξ) ζ) ≠ cut g ξ ζ
      rw [nd_cut hz.le, cut_of_lt hz]
      exact hu)
    rwa [p4_bs_nd hz, hY0, hY0, hY0, hY0] at h1
  have H2 : ∀ η ζ, ζ ≤ η → p4u g k.1 ζ → xor (k.2 (p4n L g η 0)) (k.2 (Sum.inr ⟨g, hg⟩)) =
      xor (k'.2 (p4n L g η 0)) (k'.2 (Sum.inr ⟨g, hg⟩)) := by
    intro η ζ hz hu
    obtain ⟨ξ, hξ⟩ := hs η
    have h1 := H1 ξ ζ (hz.trans_lt hξ.lt) hu
    rw [hA1 k ξ η hξ, hA1 k' ξ η hξ] at h1
    rcases hz.lt_or_eq with hlt | rfl
    · exact p4c7 _ _ _ _ _ _ _ _ h1 (H1 η ζ hlt hu)
    · rwa [p4c1, p4c1] at h1
  have H3 : ∀ ξ ζ, ζ ≤ ξ → p4u g k.1 ζ → xor (k.2 (p4n L g ξ 0)) (k.2 (p4n L g ζ 0)) =
      xor (k'.2 (p4n L g ξ 0)) (k'.2 (p4n L g ζ 0)) := by
    intro ξ ζ hz hu
    rw [p4c5 _ _ (k.2 (Sum.inr ⟨g, hg⟩)), H2 ξ ζ hz hu, H2 ζ ζ le_rfl hu, ← p4c5]
  have H4 : ∀ ξ ζ (b b' : Bool), ζ ≤ ξ → p4u g k.1 ζ →
      xor (k.2 (p4n L g ξ 0)) b = xor (k'.2 (p4n L g ξ 0)) b' →
      xor b (k.2 (p4n L g ζ 0)) = xor b' (k'.2 (p4n L g ζ 0)) := by
    intro ξ ζ b b' hz hu hb
    rw [p4c6 (k.2 (p4n L g ξ 0)), hb, H3 ξ ζ hz hu, ← p4c6]
  refine F_eq_iff.2 ⟨hz1, fun i ζ hb ha => ?_⟩
  rcases p4_J_cases g hg i with rfl | ⟨i, rfl⟩
  · have h1 := H2 ζ ζ le_rfl ha
    rw [Bool.xor_comm (k.2 _), Bool.xor_comm (k'.2 _)]
    exact h1
  · rw [p4i_below] at hb
    rw [p4i_sq] at ha
    have hpi := hp i ζ hb ha
    rw [← p4i_bs]
    rcases p4_pairs i ζ hb ha with ⟨ξ, n, rfl, hz, hu, hbs⟩ | ⟨ξ, hξ, hz, hu, hbs⟩ |
        ⟨hξ, hbs⟩ | ⟨ξ, hξ, hξ'⟩
    · rw [hbs] at hpi ⊢
      change xor (k.2 (p4n L g ξ n)) (k.2 (p4n L g ζ 0)) = xor (k'.2 (p4n L g ξ n)) (k'.2 (p4n L g ζ 0))
      rcases n with _ | n
      · exact H3 ξ ζ hz.le hu
      · refine H4 ξ ζ _ _ hz.le hu ?_
        by_cases hq : ∃ η, η ⋖ ξ
        · rw [hY0, hY0, hY1 k ξ n hq, hY1 k' ξ n hq] at hpi
          exact p4c7 _ _ _ _ _ _ _ _ hpi (H1 ξ ζ hz hu)
        · have hq' : ∀ η, ¬ η ⋖ ξ := fun η hη => hq ⟨η, hη⟩
          rcases n with _ | n
          · obtain ⟨m, hm⟩ := p4_M_exists (j := j) hz hu
            have h1 := H1 ξ m hm.1 hm.2.1
            rw [hA2 k ξ m hq' hm, hA2 k' ξ m hq' (hz1 ▸ hm), p4c1, p4c1] at h1
            rw [Bool.xor_comm (k.2 _), Bool.xor_comm (k'.2 _)]
            exact h1
          · have h2 := hp (p4n _ g ξ (n+1)) ζ hz (by
              change k.1 (nd (cut g ξ) ζ) ≠ cut g ξ ζ
              rw [nd_cut hz.le, cut_of_lt hz]
              exact hu)
            rw [p4_bs_nd hz, hY0, hY0, hY2 k ξ n hq', hY2 k' ξ n hq'] at h2
            exact p4c7 _ _ _ _ _ _ _ _ h2 (H1 ξ ζ hz hu)
    · rw [hbs] at hpi ⊢
      refine H4 ξ ζ _ _ hz.le hu ?_
      rw [hY0, hY0, hY3 k i ξ hξ, hY3 k' i ξ hξ] at hpi
      exact p4c7 _ _ _ _ _ _ _ _ hpi (H1 ξ ζ hz hu)
    · rw [hbs] at hpi ⊢
      rw [hY0, hY0, hY3 k i ζ hξ, hY3 k' i ζ hξ, p4c1, p4c1] at hpi
      rw [Bool.xor_comm (k.2 _), Bool.xor_comm (k'.2 _)]
      exact hpi
    · rwa [hY3 k i ξ hξ, hY3 k' i ξ hξ, hY3 k _ ξ hξ', hY3 k' _ ξ hξ', p4c4, p4c4] at hpi

theorem p4_exists_P [WellFoundedLT W] (g : W → Bool) (hg : g ∈ L) {j : W → W → ℕ}
    (hj : ∀ ξ, InjOn (j ξ) (Iio ξ)) (z : Node W → Bool) (y' : J (L \ {g}) → Bool)
    (a α : W → Bool) :
    ∃ y : J L → Bool, y (Sum.inr ⟨g, hg⟩) = false ∧
      (∀ ξ, y (p4n L g ξ 0) = a ξ) ∧
      (∀ ξ n, (∃ η, η ⋖ ξ) → y (p4n L g ξ (n+1)) =
        xor (xor (a ξ) (α ξ)) (y' (p4n _ g ξ (n+1)))) ∧
      (∀ ξ n, (∀ η, ¬ η ⋖ ξ) → y (p4n L g ξ (n+2)) =
        xor (xor (a ξ) (α ξ)) (y' (p4n _ g ξ (n+1)))) ∧
      (∀ ξ m, (∀ η, ¬ η ⋖ ξ) → p4M g j z ξ m → y (p4n L g ξ 1) = xor (xor (a ξ) (α ξ)) (α m)) ∧
      (∀ i ξ, p4L g i ξ → y (p4i g i) = xor (xor (a ξ) (α ξ)) (y' i)) := by
  classical
  have inj : ∀ {ξ ξ' : W} {n n' : ℕ}, p4n L g ξ n = p4n _ g ξ' n' → ξ = ξ' ∧ n = n' := by
    intro ξ ξ' n n' h
    have h1 := Sum.inl.inj h
    exact ⟨(nd_eq_iff.1 (congrArg Prod.fst h1)).1, congrArg Prod.snd h1⟩
  have key : ∀ i : J L, ∃ b : Bool, (i = Sum.inr ⟨g, hg⟩ → b = false) ∧
      (∀ ξ, i = p4n L g ξ 0 → b = a ξ) ∧
      (∀ ξ n, (∃ η, η ⋖ ξ) → i = p4n L g ξ (n+1) → b =
        xor (xor (a ξ) (α ξ)) (y' (p4n _ g ξ (n+1)))) ∧
      (∀ ξ n, (∀ η, ¬ η ⋖ ξ) → i = p4n L g ξ (n+2) → b =
        xor (xor (a ξ) (α ξ)) (y' (p4n _ g ξ (n+1)))) ∧
      (∀ ξ m, (∀ η, ¬ η ⋖ ξ) → p4M g j z ξ m → i = p4n L g ξ 1 →
        b = xor (xor (a ξ) (α ξ)) (α m)) ∧
      (∀ i' ξ, p4L g i' ξ → i = p4i g i' → b = xor (xor (a ξ) (α ξ)) (y' i')) := by
    intro i
    have injI : ∀ {i i' : J (L \ {g})}, p4i g i = p4i g i' → i = i' := by
      rintro (p | ⟨ρ, hρ⟩) (p' | ⟨ρ', hρ'⟩) h
      · exact congrArg Sum.inl (Sum.inl.inj h)
      · exact absurd h (by simp [p4i])
      · exact absurd h (by simp [p4i])
      · have h1 : ρ = ρ' := congrArg Subtype.val (Sum.inr.inj h)
        subst h1
        rfl
    have nL : ∀ {ξ n i' ξ'}, p4L g i' ξ' → p4n L g ξ n = p4i g i' → False := by
      intro ξ n i' ξ' h h'
      have h1 : i' = p4n _ g ξ n := injI h'.symm
      rw [h1] at h
      exact p4_nd_not_L h
    rcases p4_J_cases g hg i with rfl | ⟨i, rfl⟩
    · refine ⟨false, fun _ => rfl, fun ξ h => (by simp at h), fun ξ n _ h => (by simp at h),
        fun ξ n _ h => (by simp at h), fun ξ m _ _ h => (by simp at h), ?_⟩
      rintro (p | ⟨ρ, hρ⟩) ξ hL h
      · simp [p4i] at h
      · have h1 : g = ρ := congrArg Subtype.val (Sum.inr.inj h)
        exact absurd h1.symm hρ.2
    rcases p4_cases g i with ⟨ξ, n, rfl⟩ | ⟨ξ, hξ⟩
    · have hne : p4i g (p4n (L \ {g}) g ξ n) ≠ Sum.inr ⟨g, hg⟩ := by simp [p4i]
      by_cases hq : ∃ η, η ⋖ ξ
      · rcases n with _ | n
        · refine ⟨a ξ, fun h => absurd h hne, ?_, ?_, ?_, ?_, fun i' ξ' h h' => (nL h h').elim⟩
          · intro ξ' h
            rw [(inj h).1]
          · intro ξ' n' _ h
            exact absurd (inj h).2 (by omega)
          · intro ξ' n' _ h
            exact absurd (inj h).2 (by omega)
          · intro ξ' m _ _ h
            exact absurd (inj h).2 (by omega)
        · refine ⟨xor (xor (a ξ) (α ξ)) (y' (p4n _ g ξ (n+1))), fun h => absurd h hne, ?_, ?_, ?_, ?_,
            fun i' ξ' h h' => (nL h h').elim⟩
          · intro ξ' h
            exact absurd (inj h).2 (by omega)
          · intro ξ' n' _ h
            obtain ⟨rfl, h2⟩ := inj h
            obtain rfl : n = n' := by omega
            rfl
          · intro ξ' n' h' h
            obtain ⟨rfl, h2⟩ := inj h
            exact absurd hq (fun ⟨η, hη⟩ => h' η hη)
          · intro ξ' m h' _ h
            obtain ⟨rfl, h2⟩ := inj h
            exact absurd hq (fun ⟨η, hη⟩ => h' η hη)
      · rcases n with _ | _ | n
        · refine ⟨a ξ, fun h => absurd h hne, ?_, ?_, ?_, ?_, fun i' ξ' h h' => (nL h h').elim⟩
          · intro ξ' h
            rw [(inj h).1]
          · intro ξ' n' _ h
            exact absurd (inj h).2 (by omega)
          · intro ξ' n' _ h
            exact absurd (inj h).2 (by omega)
          · intro ξ' m _ _ h
            exact absurd (inj h).2 (by omega)
        · refine ⟨if h : ∃ m, p4M g j z ξ m then xor (xor (a ξ) (α ξ)) (α h.choose) else false,
            fun h => absurd h hne, ?_, ?_, ?_, ?_, fun i' ξ' h h' => (nL h h').elim⟩
          · intro ξ' h
            exact absurd (inj h).2 (by omega)
          · intro ξ' n' h' h
            obtain ⟨rfl, h2⟩ := inj h
            exact absurd h' hq
          · intro ξ' n' _ h
            exact absurd (inj h).2 (by omega)
          · intro ξ' m _ hm h
            obtain ⟨rfl, h2⟩ := inj h
            have hex : ∃ m, p4M g j z ξ m := ⟨m, hm⟩
            rw [dif_pos hex, p4_M_unique hj hex.choose_spec hm]
        · refine ⟨xor (xor (a ξ) (α ξ)) (y' (p4n _ g ξ (n+1))), fun h => absurd h hne, ?_, ?_, ?_, ?_,
            fun i' ξ' h h' => (nL h h').elim⟩
          · intro ξ' h
            exact absurd (inj h).2 (by omega)
          · intro ξ' n' h' h
            obtain ⟨rfl, h2⟩ := inj h
            exact absurd h' hq
          · intro ξ' n' _ h
            obtain ⟨rfl, h2⟩ := inj h
            obtain rfl : n = n' := by omega
            rfl
          · intro ξ' m _ _ h
            exact absurd (inj h).2 (by omega)
    · refine ⟨xor (xor (a ξ) (α ξ)) (y' i), ?_, fun ξ' h => (nL hξ h.symm).elim,
        fun ξ' n' _ h => (nL hξ h.symm).elim, fun ξ' n' _ h => (nL hξ h.symm).elim,
        fun ξ' m _ _ h => (nL hξ h.symm).elim, ?_⟩
      · intro h
        rcases i with p | ⟨ρ, hρ⟩
        · simp [p4i] at h
        · exact absurd (congrArg Subtype.val (Sum.inr.inj h)) hρ.2
      · intro i' ξ' h' h
        obtain rfl := injI h
        rw [p4L_unique hξ h']
  choose y h1 h2 h3 h4 h5 h6 using key
  exact ⟨y, h1 _ rfl, fun ξ => h2 _ ξ rfl, fun ξ n h => h3 _ ξ n h rfl, fun ξ n h => h4 _ ξ n h rfl,
    fun ξ m h h' => h5 _ ξ m h h' rfl, fun i ξ h => h6 _ i ξ h rfl⟩

theorem p4_surj [WellFoundedLT W] {g : W → Bool} (hg : g ∈ L) {j : W → W → ℕ}
    (hj : ∀ ξ, InjOn (j ξ) (Iio ξ)) (hs : ∀ η : W, ∃ ξ, η ⋖ ξ) {A : K L → W → Bool}
    (hA1 : ∀ k ξ η, η ⋖ ξ → A k ξ = xor (xor (A k η) (k.2 (p4n L g η 0))) (k.2 (Sum.inr ⟨g, hg⟩)))
    (hA2 : ∀ k ξ m, (∀ η, ¬ η ⋖ ξ) → p4M g j k.1 ξ m →
        A k ξ = xor (xor (A k m) (k.2 (p4n L g ξ 1))) (k.2 (p4n L g ξ 0)))
    {Y : K L → J (L \ {g}) → Bool}
    (hY0 : ∀ k ξ, Y k (p4n _ g ξ 0) = A k ξ)
    (hY1 : ∀ k ξ n, (∃ η, η ⋖ ξ) → Y k (p4n _ g ξ (n+1)) =
        xor (xor (A k ξ) (k.2 (p4n L g ξ 0))) (k.2 (p4n L g ξ (n+1))))
    (hY2 : ∀ k ξ n, (∀ η, ¬ η ⋖ ξ) → Y k (p4n _ g ξ (n+1)) =
        xor (xor (A k ξ) (k.2 (p4n L g ξ 0))) (k.2 (p4n L g ξ (n+2))))
    (hY3 : ∀ k i ξ, p4L g i ξ → Y k i =
        xor (xor (A k ξ) (k.2 (p4n L g ξ 0))) (k.2 (p4i g i)))
    (k' : K (L \ {g})) : ∃ k : K L, F (L \ {g}) (k.1, Y k) = F (L \ {g}) k' := by
  choose s hs using hs
  obtain ⟨z, y'⟩ := k'
  let α : W → Bool := fun ξ => y' (p4n _ g ξ 0)
  let a : W → Bool := fun ξ => xor (α ξ) (α (s ξ))
  obtain ⟨y, e0, e1, e2, e3, e4, e5⟩ := p4_exists_P g hg hj z y' a α
  let k : K L := (z, y)
  have D : ∀ ξ ζ, ζ < ξ → p4u g z ζ → xor (A k ξ) (α ξ) = xor (A k ζ) (α ζ) := by
    intro ξ
    induction ξ using WellFoundedLT.induction with
    | _ ξ ih =>
    intro ζ hζ hu
    by_cases hp : ∃ η, η ⋖ ξ
    · obtain ⟨η, hη⟩ := hp
      have h1 : s η = ξ := (hs η).unique_right hη
      have h2 : xor (A k ξ) (α ξ) = xor (A k η) (α η) := by
        rw [hA1 k ξ η hη]
        change xor (xor (xor (A k η) (y (p4n L g η 0))) (y (Sum.inr ⟨g, hg⟩))) (α ξ) = _
        rw [e0, e1]
        change xor (xor (xor (A k η) (xor (α η) (α (s η)))) false) (α ξ) = _
        rw [h1]
        exact p4d1 _ _ _
      rw [h2]
      rcases (hη.le_of_lt hζ).lt_or_eq with hlt | rfl
      · exact ih η hη.lt ζ hlt hu
      · rfl
    · have hp' : ∀ η, ¬ η ⋖ ξ := fun η hη => hp ⟨η, hη⟩
      obtain ⟨m, hm⟩ := p4_M_exists (j := j) hζ hu
      have h2 : xor (A k ξ) (α ξ) = xor (A k m) (α m) := by
        rw [hA2 k ξ m hp' hm]
        change xor (xor (xor (A k m) (y (p4n L g ξ 1))) (y (p4n L g ξ 0))) (α ξ) = _
        rw [e4 ξ m hp' hm, e1]
        exact p4d2 _ _ _ _
      rw [h2]
      rcases lt_trichotomy m ζ with hlt | rfl | hlt
      · exact (ih ζ hζ m hlt hm.2.1).symm
      · rfl
      · exact ih m hm.1 ζ hlt hu
  refine ⟨k, F_eq_iff.2 ⟨rfl, fun i ζ hb ha => ?_⟩⟩
  change xor (Y k i) (Y k (bs i ζ)) = xor (y' i) (y' (bs i ζ))
  rcases p4_pairs i ζ hb ha with ⟨ξ, n, rfl, hz, hu, hbs⟩ | ⟨ξ, hξ, hz, hu, hbs⟩ |
      ⟨hξ, hbs⟩ | ⟨ξ, hξ, hξ'⟩
  · rw [hbs, hY0]
    rcases n with _ | n
    · rw [hY0]
      exact p4d4 _ _ _ _ (D ξ ζ hz hu)
    · by_cases hq : ∃ η, η ⋖ ξ
      · rw [hY1 k ξ n hq]
        change xor (xor (xor (A k ξ) (y (p4n L g ξ 0))) (y (p4n L g ξ (n+1)))) (A k ζ) = _
        rw [e1, e2 ξ n hq]
        exact p4d3 _ _ _ _ _ _ (D ξ ζ hz hu)
      · have hq' : ∀ η, ¬ η ⋖ ξ := fun η hη => hq ⟨η, hη⟩
        rw [hY2 k ξ n hq']
        change xor (xor (xor (A k ξ) (y (p4n L g ξ 0))) (y (p4n L g ξ (n+2)))) (A k ζ) = _
        rw [e1, e3 ξ n hq']
        exact p4d3 _ _ _ _ _ _ (D ξ ζ hz hu)
  · rw [hbs, hY0, hY3 k i ξ hξ]
    change xor (xor (xor (A k ξ) (y (p4n L g ξ 0))) (y (p4i g i))) (A k ζ) = _
    rw [e1, e5 i ξ hξ]
    exact p4d3 _ _ _ _ _ _ (D ξ ζ hz hu)
  · rw [hbs, hY0, hY3 k i ζ hξ]
    change xor (xor (xor (A k ζ) (y (p4n L g ζ 0))) (y (p4i g i))) (A k ζ) = _
    rw [e1, e5 i ζ hξ]
    exact p4d5 _ _ _ _
  · rw [hY3 k i ξ hξ, hY3 k _ ξ hξ']
    change xor (xor (xor (A k ξ) (y (p4n L g ξ 0))) (y (p4i g i)))
      (xor (xor (A k ξ) (y (p4n L g ξ 0))) (y (p4i g (bs i ζ)))) = _
    rw [e1, e5 i ξ hξ, e5 _ ξ hξ']
    exact p4d6 _ _ _ _ _

theorem remove_top [WellFoundedLT W] (hW : ∀ ξ : W, (Iio ξ).Countable)
    (hW' : ¬ (Set.univ : Set W).Countable) (g : W → Bool) (hg : g ∈ L) (k : K L) :
    ∃ (e : X L ≃ₜ X (L \ {g})) (y1 : J (L \ {g}) → Bool), e (pt L k) = pt _ (k.1, y1) := by
  have hj : ∀ ξ : W, ∃ f : W → ℕ, InjOn f (Iio ξ) := fun ξ =>
    Set.countable_iff_exists_injOn.1 (hW ξ)
  choose j hj using hj
  have hs : ∀ η : W, ∃ ξ, η ⋖ ξ := by
    intro η
    have hne : (Ioi η).Nonempty := by
      by_contra hh
      rw [Set.not_nonempty_iff_eq_empty] at hh
      refine hW' (((hW η).insert η).mono fun x _ => ?_)
      rcases lt_trichotomy x η with h1 | h1 | h1
      · exact Or.inr h1
      · exact Or.inl h1
      · exact absurd (show x ∈ Ioi η from h1) (by rw [hh]; exact notMem_empty x)
    let wf : WellFounded (fun a b : W => a < b) := wellFounded_lt
    exact ⟨wf.min _ hne, wf.min_mem _ hne, fun c hc hc' => wf.not_lt_min _ (show c ∈ Ioi η from hc) hc'⟩
  obtain ⟨A, hA1, hA2⟩ := p4_exists_A g hg j hj
  obtain ⟨Y, hY0, hY1, hY2, hY3⟩ := p4_exists_Y g A
  have hconv := fun {l : Filter (K L)} {k0 : K L} (h : p4C l k0) (d : Node W ⊕ (J (L \ {g}) × W)) =>
    p4_Y_conv hg hj hA1 hA2 hY0 hY1 hY2 hY3 h d
  have hc : Continuous fun k : K L => F (L \ {g}) (k.1, Y k) := by
    refine continuous_pi fun d => continuous_iff_continuousAt.2 fun k0 => ?_
    have hC : p4C (𝓝 k0) k0 := fun d =>
      ((continuous_apply d).comp continuous_F).continuousAt.eventually
        ((isOpen_discrete ({F L k0 d} : Set Bool)).mem_nhds rfl)
    exact (tendsto_pure.2 (hconv hC d)).mono_right (pure_le_nhds _)
  have hi : ∀ k k' : K L, F L k = F L k' ↔
      F (L \ {g}) (k.1, Y k) = F (L \ {g}) (k'.1, Y k') := by
    refine fun k k' => ⟨fun h => funext fun d => ?_, p4_inj hg hs hA1 hA2 hY0 hY1 hY2 hY3 k k'⟩
    have hC : p4C (pure k) k' := fun d => eventually_pure.2 (congrFun h d)
    exact eventually_pure.1 (hconv hC d)
  obtain ⟨e, he⟩ := exists_homeo (L := L) (L' := L \ {g}) (fun k => (k.1, Y k)) hc hi
    (p4_surj hg hj hs hA1 hA2 hY0 hY1 hY2 hY3)
  exact ⟨e, Y k, he k⟩

end p4
end OMA.Dyad

namespace OMA.Dyad

open Set Cardinal

universe u

section part5

/-- A continuous Bool-valued function on a compact space depends on finitely many of a separating
family of coordinates. -/
theorem p5_support {A X : Type*} [TopologicalSpace X] [CompactSpace X] (c : A → X → Bool)
    (hc : ∀ a, Continuous (c a)) (hs : ∀ x x', (∀ a, c a x = c a x') → x = x')
    (f : X → Bool) (hf : Continuous f) :
    ∃ s : Finset A, ∀ x x', (∀ a ∈ s, c a x = c a x') → f x = f x' := by
  have hK : IsCompact {p : X × X | f p.1 ≠ f p.2} :=
    ((isClosed_discrete {b : Bool × Bool | b.1 ≠ b.2}).preimage
      ((hf.comp continuous_fst).prodMk (hf.comp continuous_snd))).isCompact
  obtain ⟨s, hs'⟩ := hK.elim_finite_subcover (fun a => {p : X × X | c a p.1 ≠ c a p.2})
    (fun a => (isOpen_discrete {b : Bool × Bool | b.1 ≠ b.2}).preimage
      (((hc a).comp continuous_fst).prodMk ((hc a).comp continuous_snd)))
    (by
      rintro ⟨x, x'⟩ hx
      by_contra hn
      refine hx (congrArg f (hs x x' fun a => ?_))
      by_contra ha
      exact hn (mem_iUnion.2 ⟨a, ha⟩))
  refine ⟨s, fun x x' h => by_contra fun hne => ?_⟩
  obtain ⟨a, ha, h2⟩ := mem_iUnion₂.1 (hs' (show (x, x') ∈ {p : X × X | f p.1 ≠ f p.2} from hne))
  exact h2 (h a ha)

/-- In a cube, agreement on a closed set of coordinates can be kept while another one is changed. -/
theorem p5_cube {D I : Type*} (S : Set (D → Bool)) [CompactSpace S] (h : S ≃ₜ (I → Bool)) :
    ∃ R : D → Finset D, ∀ T : Set D, (∀ d ∈ T, ∀ e ∈ R d, e ∈ T) →
      ∀ x x' : S, (∀ d ∈ T, x.1 d = x'.1 d) → ∀ d0, x.1 d0 ≠ x'.1 d0 →
      ∀ x1 : S, (∀ d ∈ R d0, x1.1 d = x.1 d) →
      ∃ x2 : S, (∀ d ∈ T, x2.1 d = x1.1 d) ∧ x2.1 d0 ≠ x1.1 d0 := by
  classical
  choose Sd hSd using fun d : D => p5_support (fun (i : I) (q : I → Bool) => q i)
    (fun i => continuous_apply i) (fun q q' h => funext h) (fun q => (h.symm q).1 d)
    ((continuous_apply d).comp (continuous_subtype_val.comp h.symm.continuous))
  choose Si hSi using fun i : I => p5_support (fun (d : D) (x : S) => x.1 d)
    (fun d => (continuous_apply d).comp continuous_subtype_val)
    (fun x x' h => Subtype.ext (funext h)) (fun x => h x i)
    ((continuous_apply i).comp h.continuous)
  refine ⟨fun d => (Sd d).biUnion Si, ?_⟩
  intro T hT x x' hx d0 hd x1 hx1
  have key : ∀ a b : S, ∀ d, (∀ i ∈ Sd d, h a i = h b i) → a.1 d = b.1 d := fun a b d hh => by
    simpa using hSd d (h a) (h b) hh
  have hqT : ∀ i, (∃ d ∈ T, i ∈ Sd d) → h x i = h x' i := by
    rintro i ⟨d, hd, hi⟩
    exact hSi i x x' fun e he => hx e (hT d hd e (Finset.mem_biUnion.2 ⟨i, hi, he⟩))
  have h1 : ∀ i ∈ Sd d0, h x1 i = h x i := fun i hi =>
    hSi i x1 x fun e he => hx1 e (Finset.mem_biUnion.2 ⟨i, hi, he⟩)
  let q2 : I → Bool := fun i => if ∃ d ∈ T, i ∈ Sd d then h x1 i else h x' i
  refine ⟨h.symm q2, fun d hd => key _ _ d fun i hi => ?_, ?_⟩
  · rw [h.apply_symm_apply]
    exact if_pos ⟨d, hd, hi⟩
  · have e1 : (h.symm q2).1 d0 = x'.1 d0 := key _ _ d0 fun i hi => by
      rw [h.apply_symm_apply]
      by_cases hh : ∃ d ∈ T, i ∈ Sd d
      · exact (if_pos hh).trans ((h1 i hi).trans (hqT i hh))
      · exact if_neg hh
    have e2 : x1.1 d0 = x.1 d0 := key _ _ d0 h1
    rw [e1, e2]
    exact hd.symm

/-- Countable closures under a finitely branching map. -/
theorem p5_reach {D : Type*} (R : D → Finset D) : ∃ r : D → Set D, (∀ d, d ∈ r d) ∧
    (∀ d, (r d).Countable) ∧ ∀ d, ∀ e ∈ r d, ∀ e' ∈ R e, e' ∈ r d := by
  let A : D → ℕ → Set D := fun d n => Nat.rec {d} (fun _ B => ⋃ e ∈ B, (R e : Set D)) n
  refine ⟨fun d => ⋃ n, A d n, fun d => mem_iUnion.2 ⟨0, rfl⟩, fun d => countable_iUnion fun n => ?_,
    fun d e he e' he' => ?_⟩
  · induction n with
    | zero => exact countable_singleton d
    | succ n ih => exact ih.biUnion fun e _ => (R e).countable_toSet
  · obtain ⟨n, hn⟩ := mem_iUnion.1 he
    exact mem_iUnion.2 ⟨n + 1, mem_iUnion₂.2 ⟨e, hn, he'⟩⟩

variable {W : Type u} [LinearOrder W] {L : Set (W → Bool)}

/-- With y = 0 all fibre coordinates vanish. -/
theorem p5_F_zero (z : Node W → Bool) (i : J L) (ζ : W) :
    F L (z, fun _ => false) (Sum.inr (i, ζ)) = false := by
  by_cases h : below i ζ ∧ z (nd (sq i) ζ) ≠ sq i ζ
  · exact F_of_act (k := (z, fun _ => false)) h.1 h.2
  · exact F_of_not_act (k := (z, fun _ => false)) h

theorem p5_bound (hW : ∀ ξ : W, (Iio ξ).Countable) (hW' : ¬ (univ : Set W).Countable)
    {M : Set W} (hM : M.Countable) : ∃ ξ, ∀ m ∈ M, m < ξ := by
  by_contra hn
  push Not at hn
  refine hW' ((hM.biUnion fun m _ => ((hW m).insert m)).mono fun ξ _ => ?_)
  obtain ⟨m, hm, hle⟩ := hn ξ
  exact mem_iUnion₂.2 ⟨m, hm, hle.eq_or_lt⟩

/-- The coordinates attached to a node. -/
def p5_B (L : Set (W → Bool)) (p : Node W) : Set (Node W ⊕ (J L × W)) :=
  insert (Sum.inl p) ((fun ζ => Sum.inr (Sum.inl (p, 0), ζ)) '' Iio p.1.1)

theorem not_cube (hW : ∀ ξ : W, (Iio ξ).Countable) (hW' : ¬ (univ : Set W).Countable)
    [WellFoundedLT W]
    (hL : ∀ cl : Node W → Set (W → Bool), (∀ p, (cl p).Countable) →
      ∃ g ∈ L, ∀ ξ, g ∉ cl (nd g ξ)) (I : Type u) : IsEmpty (X L ≃ₜ (I → Bool)) := by
  classical
  refine ⟨fun h => ?_⟩
  have : CompactSpace (range (F L)) :=
    compactSpace_X
  obtain ⟨R, hR⟩ := p5_cube (range (F L)) h
  obtain ⟨r, hr0, hrc, hrR⟩ := p5_reach R
  -- the branch g
  let RB : Node W → Set (Node W ⊕ (J L × W)) := fun p => ⋃ d ∈ p5_B L p, r d
  have hRB : ∀ p, (RB p).Countable := fun p =>
    (((hW p.1.1).image _).insert _).biUnion fun d _ => hrc d
  obtain ⟨g, hg, hgcl⟩ := hL
    (fun p => {g | ∃ hg : g ∈ L, ∃ ζ, Sum.inr (Sum.inr ⟨g, hg⟩, ζ) ∈ RB p}) (fun p => by
      refine ((hRB p).image fun d => match d with
        | Sum.inl _ => fun _ => false
        | Sum.inr d => sq d.1).mono ?_
      rintro g ⟨hg, ζ, h⟩
      exact ⟨_, h, rfl⟩)
  let G : J L := Sum.inr ⟨g, hg⟩
  have hgA : ∀ ξ ζ, (Sum.inr (G, ζ) : Node W ⊕ (J L × W)) ∉ RB (nd g ξ) := fun ξ ζ hh =>
    hgcl ξ ⟨hg, ζ, hh⟩
  -- the infinite set Q
  have : Infinite W := by
    by_contra hn
    rw [not_infinite_iff_finite] at hn
    exact hW' (toFinite _).countable
  let q := Infinite.natEmbedding W
  let A' : Set (Node W ⊕ (J L × W)) := ⋃ n, r (Sum.inr (G, q n))
  have hA' : A'.Countable := countable_iUnion fun n => hrc _
  let T : Set (Node W ⊕ (J L × W)) := (⋃ ξ, RB (nd g ξ)) ∪ A'
  have hT : ∀ d ∈ T, ∀ e ∈ R d, e ∈ T := by
    rintro d (hd | hd) e he
    · obtain ⟨ξ, hd⟩ := mem_iUnion.1 hd
      obtain ⟨b, hb, hd⟩ := mem_iUnion₂.1 hd
      exact Or.inl (mem_iUnion.2 ⟨ξ, mem_iUnion₂.2 ⟨b, hb, hrR b d hd e he⟩⟩)
    · obtain ⟨n, hd⟩ := mem_iUnion.1 hd
      exact Or.inr (mem_iUnion.2 ⟨n, hrR _ d hd e he⟩)
  have hTB : ∀ ξ, ∀ d ∈ p5_B L (nd g ξ), d ∈ T := fun ξ d hd =>
    Or.inl (mem_iUnion.2 ⟨ξ, mem_iUnion₂.2 ⟨d, hd, hr0 d⟩⟩)
  -- the level ξ
  obtain ⟨ξ, hξ⟩ := p5_bound hW hW' (M := {ζ | (Sum.inr (G, ζ) : Node W ⊕ (J L × W)) ∈ A'})
    (hA'.preimage fun a b hab => by simpa using hab)
  have hqA : ∀ n, (Sum.inr (G, q n) : Node W ⊕ (J L × W)) ∈ A' := fun n =>
    mem_iUnion.2 ⟨n, hr0 _⟩
  have hqξ : ∀ n, q n < ξ := fun n => hξ _ (hqA n)
  have hndne : ∀ ζ, ζ ≠ ξ → nd g ζ ≠ nd g ξ := fun ζ hne he => hne (nd_eq_iff.1 he).1
  -- the points x and x'
  let z : Node W → Bool := fun p => if p = nd g ξ then !g ξ else g p.1.1
  have hz1 : z (nd g ξ) = !g ξ := if_pos rfl
  have hz2 : ∀ ζ, ζ ≠ ξ → z (nd g ζ) = g ζ := fun ζ hne => if_neg (hndne ζ hne)
  let y : J L → Bool := fun i => decide (i = G)
  have hbs : ∀ (i : J L) ζ, y (bs i ζ) = false := fun i ζ => decide_eq_false (by simp [bs, G])
  have hdiff : ∀ d ∈ T, F L (z, fun _ => false) d = F L (z, y) d := by
    rintro (p | ⟨i, ζ⟩) hd
    · rfl
    · rw [p5_F_zero]
      by_cases ha : below i ζ ∧ z (nd (sq i) ζ) ≠ sq i ζ
      · rw [F_of_act (k := (z, y)) ha.1 ha.2]
        change false = xor (y i) (y (bs i ζ))
        rw [hbs]
        by_cases hi : i = G
        · subst hi
          rcases hd with hd | hd
          · obtain ⟨ξ', hd⟩ := mem_iUnion.1 hd
            exact absurd hd (hgA ξ' ζ)
          · exact absurd (hz2 ζ (hξ ζ hd).ne) ha.2
        · simp [y, hi]
      · rw [F_of_not_act (k := (z, y)) ha]
  have hactG : z (nd (sq G) ξ) ≠ sq G ξ := by
    change z (nd g ξ) ≠ g ξ
    rw [hz1]
    simp
  have hd0 : F L (z, fun _ => false) (Sum.inr (G, ξ)) ≠ F L (z, y) (Sum.inr (G, ξ)) := by
    rw [p5_F_zero, F_of_act (k := (z, y)) (i := G) trivial hactG]
    change false ≠ xor (y G) (y (bs G ξ))
    rw [hbs]
    simp [y]
  have hcube := hR T hT (pt L (z, fun _ => false)) (pt L (z, y)) hdiff (Sum.inr (G, ξ)) hd0
  -- the level ζ in Q
  obtain ⟨n, hn⟩ : ∃ n, (Sum.inl (nd g (q n)) : Node W ⊕ (J L × W)) ∉ R (Sum.inr (G, ξ)) := by
    by_contra hall
    push Not at hall
    refine (Set.infinite_range_of_injective (f := fun n : ℕ =>
      (Sum.inl (nd g (q n)) : Node W ⊕ (J L × W))) fun a b hab => ?_)
      ((R (Sum.inr (G, ξ))).finite_toSet.subset (range_subset_iff.2 hall))
    exact q.injective (nd_eq_iff.1 (Sum.inl_injective hab)).1
  set ζ := q n with hζ
  have hζξ : ζ < ξ := hqξ n
  let z1 : Node W → Bool := Function.update z (nd g ζ) (!g ζ)
  obtain ⟨⟨_, ⟨z2, y2⟩, rfl⟩, h2T, h2d⟩ := hcube (pt L (z1, fun _ => false)) (by
    rintro (p | ⟨i, ζ'⟩) hd
    · change z1 p = z p
      exact Function.update_of_ne (fun hp : p = nd g ζ => hn (by rw [← hp]; exact hd)) _ _
    · exact (p5_F_zero z1 i ζ').trans (p5_F_zero z i ζ').symm)
  have e1 : z2 (nd g ζ) = !g ζ :=
    (h2T (Sum.inl (nd g ζ)) (hTB ζ _ (mem_insert _ _))).trans (show z1 (nd g ζ) = _ from Function.update_self _ _ _)
  have e2 : z2 (nd g ξ) = !g ξ :=
    ((h2T (Sum.inl (nd g ξ)) (hTB ξ _ (mem_insert _ _))).trans
      (show z1 (nd g ξ) = z (nd g ξ) from
        Function.update_of_ne (hndne ζ hζξ.ne).symm _ _)).trans hz1
  have a1 : F L (z2, y2) (Sum.inr (G, ζ)) = false :=
    (h2T (Sum.inr (G, ζ)) (Or.inr (hqA n))).trans (p5_F_zero z1 G ζ)
  have a2 : F L (z2, y2) (Sum.inr (Sum.inl (nd g ξ, 0), ζ)) = false :=
    (h2T (Sum.inr (Sum.inl (nd g ξ, 0), ζ))
      (hTB ξ _ (mem_insert_of_mem _ ⟨ζ, hζξ, rfl⟩))).trans (p5_F_zero z1 _ ζ)
  have hnc : nd (cut g ξ) ζ = nd g ζ := nd_cut hζξ.le
  rw [F_of_act (k := (z2, y2)) (i := G) trivial (by
    change z2 (nd g ζ) ≠ g ζ
    rw [e1]
    simp)] at a1
  rw [F_of_act (k := (z2, y2)) (i := Sum.inl (nd g ξ, 0)) hζξ (by
    change z2 (nd (cut g ξ) ζ) ≠ cut g ξ ζ
    rw [hnc, cut_of_lt hζξ, e1]
    simp)] at a2
  change xor (y2 G) (y2 (Sum.inl (nd g ζ, 0))) = false at a1
  change xor (y2 (Sum.inl (nd g ξ, 0))) (y2 (Sum.inl (nd (cut g ξ) ζ, 0))) = false at a2
  rw [hnc] at a2
  refine h2d ?_
  change F L (z2, y2) (Sum.inr (G, ξ)) = F L (z1, fun _ => false) (Sum.inr (G, ξ))
  rw [p5_F_zero, F_of_act (k := (z2, y2)) (i := G) trivial (by
    change z2 (nd g ξ) ≠ g ξ
    rw [e2]
    simp)]
  change xor (y2 G) (y2 (Sum.inl (nd g ξ, 0))) = false
  revert a1 a2
  cases y2 G <;> cases y2 (Sum.inl (nd g ζ, 0)) <;> cases y2 (Sum.inl (nd g ξ, 0)) <;> simp

end part5

end OMA.Dyad

namespace OMA.Dyad

section partsixa
open Set Cardinal
universe u
variable {W : Type u} [LinearOrder W]

theorem p6a_two : (ℵ_ 2 : Cardinal.{u}) = Order.succ ℵ₁ := by
  rw [Cardinal.succ_aleph, one_add_one_eq_two]

omit [LinearOrder W] in
theorem p6a_bound {O : Type u} [LinearOrder O] (hO : Order.cof O = ℵ_ 2) (hc : #W = ℵ₁)
    (f : W → O) : ∃ j, ∀ ξ, f ξ < j := by
  by_contra hcon
  push Not at hcon
  have h1 : IsCofinal (range f) := fun j => by
    obtain ⟨ξ, hξ⟩ := hcon j
    exact ⟨f ξ, mem_range_self ξ, hξ⟩
  have h2 : (ℵ_ 2 : Cardinal.{u}) ≤ ℵ₁ := by
    rw [← hO, ← hc]
    exact (Order.cof_le h1).trans Cardinal.mk_range_le
  rw [p6a_two] at h2
  exact absurd h2 (not_le.2 (Order.lt_succ _))

theorem family_two (hW : ∀ ξ : W, (Iio ξ).Countable) (hc : #W = ℵ₁)
    (h2 : (continuum : Cardinal.{u}) = ℵ_ 2) (h : (continuum : Cardinal.{u}) < 2 ^ ℵ_ 1) :
    ∃ L : Set (W → Bool), #L ≤ continuum ∧ ∀ cl : Node W → Set (W → Bool),
      (∀ p, (cl p).Countable) → ∃ g ∈ L, ∀ ξ, g ∉ cl (nd g ξ) := by
  have hreg : (ℵ_ 2 : Cardinal.{u}).IsRegular := by
    rw [p6a_two]
    exact Cardinal.isRegular_succ (Cardinal.aleph0_le_aleph 1)
  let O : Type u := (ℵ_ 2 : Cardinal.{u}).ord.ToType
  have hO : #O = ℵ_ 2 := Cardinal.mk_ord_toType _
  have hcof : Order.cof O = ℵ_ 2 := (Ordinal.cof_toType _).trans hreg.cof_ord
  have hIio : ∀ j : O, #(Iio j) ≤ ℵ₁ := by
    intro j
    rw [← Order.lt_succ_iff, ← p6a_two]
    exact Cardinal.mk_Iio_toType_ord_lt j
  have hN : #(Node W) ≤ #O := by
    rw [hO, ← h2]
    exact p1_node_le_continuum hW hc
  obtain ⟨b⟩ : Nonempty (Node W ↪ O) := hN
  choose j hj using fun g : W → Bool => p6a_bound hcof hc fun ξ => b (nd g ξ)
  have hbig : ∃ i : O, (ℵ_ 2 : Cardinal.{u}) ≤ #(j ⁻¹' {i}) := by
    by_contra hcon
    push Not at hcon
    have h3 : #(W → Bool) ≤ ℵ_ 2 := by
      calc #(W → Bool) = #(⋃ i, j ⁻¹' {i}) := by
            rw [← Cardinal.mk_univ]
            congr 2
            ext g
            simp
        _ ≤ Cardinal.sum fun i => #(j ⁻¹' {i}) := Cardinal.mk_iUnion_le_sum_mk
        _ ≤ Cardinal.sum fun _ : O => (ℵ_ 2 : Cardinal.{u}) :=
            Cardinal.sum_le_sum _ _ fun i => (hcon i).le
        _ = #O * ℵ_ 2 := by simp
        _ = ℵ_ 2 := by rw [hO, Cardinal.mul_eq_self (Cardinal.aleph0_le_aleph 2)]
    have h4 : #(W → Bool) = 2 ^ ℵ_ 1 := by
      rw [← hc]
      simp
    rw [h4, ← h2] at h3
    exact absurd h3 (not_le.2 h)
  obtain ⟨i, hi⟩ := hbig
  obtain ⟨L, hLs, hL⟩ := Cardinal.le_mk_iff_exists_subset.1 hi
  refine ⟨L, (hL.trans h2.symm).le, fun cl hcl => ?_⟩
  by_contra hcon
  push Not at hcon
  have hsub : L ⊆ ⋃ p ∈ b ⁻¹' Iio i, cl p := by
    intro g hg
    obtain ⟨ξ, hξ⟩ := hcon g hg
    have h5 : j g = i := hLs hg
    exact mem_biUnion (show b (nd g ξ) < i from h5 ▸ hj g ξ) hξ
  have h6 : #L ≤ ℵ₁ := by
    calc #L ≤ #(⋃ p ∈ b ⁻¹' Iio i, cl p) := Cardinal.mk_le_mk_of_subset hsub
      _ ≤ #(b ⁻¹' Iio i) * ⨆ p : (b ⁻¹' Iio i), #(cl p.1) := Cardinal.mk_biUnion_le _ _
      _ ≤ ℵ₁ * ℵ₀ := by
          refine mul_le_mul' ?_ (ciSup_le' fun p => Cardinal.mk_le_aleph0_iff.2 (hcl p.1))
          exact (Cardinal.mk_preimage_of_injective _ _ b.injective).trans (hIio i)
      _ = ℵ₁ := Cardinal.mul_aleph0_eq (Cardinal.aleph0_le_aleph 1)
  rw [hL, p6a_two] at h6
  exact absurd h6 (not_le.2 (Order.lt_succ _))

omit [LinearOrder W] in
theorem p6a_near (hc : #W = ℵ₁) (ρ : W → Bool) :
    #{ρ' : W → Bool | {ξ | ρ ξ ≠ ρ' ξ}.Countable} ≤ (continuum : Cardinal.{u}) := by
  have hinj : Function.Injective
      (fun ρ' : {ρ' : W → Bool | {ξ | ρ ξ ≠ ρ' ξ}.Countable} =>
        (⟨{ξ | ρ ξ ≠ ρ'.1 ξ}, Cardinal.mk_le_aleph0_iff.2 ρ'.2⟩ : {t : Set W // #t ≤ ℵ₀})) := by
    intro ρ1 ρ2 h
    refine Subtype.ext (funext fun ξ => ?_)
    have h1 : ρ ξ ≠ ρ1.1 ξ ↔ ρ ξ ≠ ρ2.1 ξ :=
      Set.ext_iff.1 (congrArg Subtype.val h) ξ
    revert h1
    cases ρ ξ <;> cases ρ1.1 ξ <;> cases ρ2.1 ξ <;> simp
  calc _ ≤ #{t : Set W // #t ≤ ℵ₀} := Cardinal.mk_le_of_injective hinj
    _ ≤ max #W ℵ₀ ^ (ℵ₀ : Cardinal.{u}) := Cardinal.mk_bounded_set_le W ℵ₀
    _ ≤ continuum ^ (ℵ₀ : Cardinal.{u}) := by
        refine Cardinal.power_le_power_right (max_le ?_ Cardinal.aleph0_le_continuum)
        rw [hc]
        exact Cardinal.aleph_one_le_continuum
    _ = continuum := Cardinal.continuum_power_aleph0

theorem close_family (hW : ∀ ξ : W, (Iio ξ).Countable) (hc : #W = ℵ₁) (L0 : Set (W → Bool))
    (h0 : #L0 ≤ continuum) : ∃ L ⊇ L0, #L ≤ continuum ∧
      (∀ ρ ∈ L, ∀ ρ', {ξ | ρ ξ ≠ ρ' ξ}.Countable → ρ' ∈ L) := by
  refine ⟨⋃ ρ ∈ L0, {ρ' : W → Bool | {ξ | ρ ξ ≠ ρ' ξ}.Countable}, ?_, ?_, ?_⟩
  · intro ρ hρ
    refine mem_biUnion hρ ?_
    simp
  · have h1 : (⨆ ρ : L0, #{ρ' : W → Bool | {ξ | ρ.1 ξ ≠ ρ' ξ}.Countable}) ≤
        (continuum : Cardinal.{u}) := ciSup_le' fun p => p6a_near hc p.1
    calc _ ≤ #L0 * ⨆ ρ : L0, #{ρ' : W → Bool | {ξ | ρ.1 ξ ≠ ρ' ξ}.Countable} :=
          Cardinal.mk_biUnion_le (fun ρ : W → Bool => {ρ' : W → Bool | {ξ | ρ ξ ≠ ρ' ξ}.Countable}) L0
      _ ≤ continuum * continuum := mul_le_mul' h0 h1
      _ = continuum := Cardinal.continuum_mul_self
  · intro ρ hρ ρ' h
    obtain ⟨σ, hσ, h1⟩ := mem_iUnion₂.1 hρ
    refine mem_biUnion hσ ?_
    refine Set.Countable.mono ?_ (Set.Countable.union h1 h)
    intro ξ hξ
    by_cases h2 : σ ξ = ρ ξ
    · exact Or.inr fun h3 => hξ (h2.trans h3)
    · exact Or.inl h2

end partsixa

end OMA.Dyad

namespace OMA.Dyad

open Set Cardinal

universe u

theorem p6b_bdd {κ : Cardinal.{u}} (hκ : κ.IsRegular) (S : Set Ordinal.{u})
    (hS : #S < Cardinal.lift.{u + 1} κ) (h : ∀ x ∈ S, x < κ.ord) :
    ∃ b < κ.ord, ∀ x ∈ S, x ≤ b := by
  refine ⟨sSup S, Ordinal.sSup_lt_of_lt_cof ?_ h, fun x hx => le_csSup ⟨κ.ord, fun y hy => (h y hy).le⟩ hx⟩
  rwa [← Ordinal.lift_cof, hκ.cof_ord]

theorem p6b_Iic_lt {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {k : Ordinal.{u}} (hk : k < κ.ord) :
    #(Iic k) < Cardinal.lift.{u + 1} κ := by
  have h1 : Order.succ k < κ.ord := (Cardinal.isSuccLimit_ord hκ).succ_lt hk
  have h2 : Iic k = Iio (Order.succ k) := (Order.Iio_succ k).symm
  rw [h2, Cardinal.mk_Iio_ordinal, Cardinal.lift_lt]
  exact Cardinal.lt_ord.1 h1

/-- One closing step below a regular cardinal. -/
theorem p6b_closing {κ : Cardinal.{u}} (hκ : κ.IsRegular) (R : Ordinal.{u} → Set Ordinal.{u})
    (hR : ∀ k < κ.ord, #(R k) < Cardinal.lift.{u + 1} κ) (hR' : ∀ k < κ.ord, ∀ x ∈ R k, x < κ.ord) :
    ∃ f : Ordinal.{u} → Ordinal.{u}, (∀ k < κ.ord, f k < κ.ord) ∧
      ∀ k < κ.ord, ∀ k' ≤ k, ∀ x ∈ R k', x < f k := by
  choose! b hb hb' using fun k hk => p6b_bdd hκ (R k) (hR k hk) (hR' k hk)
  have h1 : ∀ k < κ.ord, ∃ c < κ.ord, ∀ x ∈ b '' Iic k, x ≤ c := fun k hk =>
    p6b_bdd hκ _ (Cardinal.mk_image_le.trans_lt (p6b_Iic_lt hκ.aleph0_le hk)) (by
      rintro _ ⟨k', hk', rfl⟩
      exact hb k' (lt_of_le_of_lt hk' hk))
  choose! c hc hc' using h1
  refine ⟨fun k => Order.succ (c k), fun k hk => (Cardinal.isSuccLimit_ord hκ.aleph0_le).succ_lt (hc k hk),
    fun k hk k' hk' x hx => Order.lt_succ_iff.2 ?_⟩
  exact (hb' k' (hk'.trans_lt hk) x hx).trans (hc' k hk _ ⟨k', hk', rfl⟩)

theorem p6b_omega {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hω : ℵ₀ < κ) (f : Ordinal.{u} → Ordinal.{u})
    (hf : ∀ k < κ.ord, f k < κ.ord) (j0 : Ordinal.{u}) (hj0 : j0 < κ.ord) :
    ∃ j < κ.ord, j0 ≤ j ∧ ∀ k < j, ∃ k', k ≤ k' ∧ k' < κ.ord ∧ f k' ≤ j := by
  have h1 : ∀ n : ℕ, f^[n] j0 < κ.ord := by
    intro n
    induction n with
    | zero => exact hj0
    | succ n ih => rw [Function.iterate_succ_apply']; exact hf _ ih
  refine ⟨⨆ n : ℕ, f^[n] j0, ?_, Ordinal.le_iSup (fun n : ℕ => f^[n] j0) 0, fun k hk => ?_⟩
  · refine Ordinal.lift_iSup_lt_of_lt_cof ?_ h1
    rw [← Ordinal.lift_cof, hκ.cof_ord]
    simpa using hω
  · obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hk
    refine ⟨_, hn.le, h1 n, ?_⟩
    have := Ordinal.le_iSup (fun n : ℕ => f^[n] j0) (n + 1)
    simpa only [Function.iterate_succ_apply'] using this

/-- The index type of length omega_1. -/
abbrev p6bO : Type u := (ℵ_ 1 : Cardinal.{u}).ord.ToType

theorem p6b_mkO : #p6bO.{u} = ℵ_ 1 := Cardinal.mk_ord_toType _

theorem p6b_Iio_countable (ν : p6bO.{u}) : (Iio ν).Countable := by
  rw [Cardinal.countable_iff_lt_aleph_one]
  exact Cardinal.mk_Iio_toType_ord_lt ν

theorem p6b_Iic_countable (ν : p6bO.{u}) : (Iic ν).Countable := by
  rw [← Iio_insert]
  exact (p6b_Iio_countable ν).insert ν

theorem p6b_O_bdd (S : Set p6bO.{u}) (hS : S.Countable) : ∃ μ, ∀ ν ∈ S, ν < μ := by
  by_contra hcon
  push Not at hcon
  have h1 : (⋃ ν ∈ S, Iic ν).Countable := hS.biUnion fun ν _ => p6b_Iic_countable ν
  have h2 : (⋃ ν ∈ S, Iic ν) = (univ : Set p6bO.{u}) := by
    refine eq_univ_of_forall fun μ => ?_
    obtain ⟨ν, hν, h⟩ := hcon μ
    exact mem_biUnion hν h
  rw [h2, Cardinal.countable_iff_lt_aleph_one, Cardinal.mk_univ, p6b_mkO] at h1
  exact lt_irrefl _ h1

/-- s is increasing with limit α. -/
def p6bLim (s : p6bO.{u} → Ordinal.{u}) (α : Ordinal.{u}) : Prop :=
  StrictMono s ∧ (∀ ν, s ν < α) ∧ ∀ β < α, ∃ ν, β < s ν

theorem p6b_rec (f : Ordinal.{u} → Ordinal.{u}) : ∃ s : p6bO.{u} → Ordinal.{u},
    ∀ ν, s ν = ⨆ μ : Iio ν, max (Order.succ (s μ)) (f (s μ)) :=
  ⟨(wellFounded_lt (α := p6bO.{u})).fix fun ν ih =>
      ⨆ μ : Iio ν, max (Order.succ (ih μ.1 μ.2)) (f (ih μ.1 μ.2)),
    fun ν => WellFounded.fix_eq _ _ ν⟩

theorem p6b_chain {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hω : ℵ_ 1 < κ) (f : Ordinal.{u} → Ordinal.{u})
    (hf : ∀ k < κ.ord, f k < κ.ord) :
    ∃ s : p6bO.{u} → Ordinal.{u}, ∃ α < κ.ord, p6bLim s α ∧
      ∀ k < α, ∃ k', k ≤ k' ∧ k' < κ.ord ∧ f k' ≤ α := by
  obtain ⟨s, hs⟩ := p6b_rec f
  have h1 : ∀ μ ν, μ < ν → max (Order.succ (s μ)) (f (s μ)) ≤ s ν := by
    intro μ ν h
    rw [hs ν]
    exact Ordinal.le_iSup (fun μ : Iio ν => max (Order.succ (s μ)) (f (s μ))) ⟨μ, h⟩
  have h2 : ∀ ν, s ν < κ.ord := by
    intro ν
    induction ν using WellFoundedLT.induction with
    | ind ν ih =>
      rw [hs ν]
      refine Ordinal.iSup_lt_of_lt_cof ?_ fun μ => max_lt ?_ (hf _ (ih μ.1 μ.2))
      · rw [hκ.cof_ord]
        exact (Cardinal.mk_Iio_toType_ord_lt ν).trans hω
      · exact (Cardinal.isSuccLimit_ord hκ.aleph0_le).succ_lt (ih μ.1 μ.2)
  have hmono : StrictMono s := fun μ ν h =>
    (Order.lt_succ (s μ)).trans_le ((le_max_left _ _).trans (h1 μ ν h))
  have hnext : ∀ ν : p6bO.{u}, ∃ ν', ν < ν' := fun ν => by
    obtain ⟨μ, hμ⟩ := p6b_O_bdd {ν} (countable_singleton ν)
    exact ⟨μ, hμ ν rfl⟩
  refine ⟨s, ⨆ ν, s ν, ?_, ⟨hmono, fun ν => ?_, fun β hβ => Ordinal.lt_iSup_iff.1 hβ⟩, fun k hk => ?_⟩
  · refine Ordinal.iSup_lt_of_lt_cof ?_ h2
    rw [hκ.cof_ord, p6b_mkO]
    exact hω
  · obtain ⟨ν', h⟩ := hnext ν
    exact (hmono h).trans_le (Ordinal.le_iSup s ν')
  · obtain ⟨ν, h⟩ := Ordinal.lt_iSup_iff.1 hk
    obtain ⟨ν', h'⟩ := hnext ν
    exact ⟨s ν, h.le, h2 ν, ((le_max_right _ _).trans (h1 ν ν' h')).trans (Ordinal.le_iSup s ν')⟩

theorem p6b_iUnion {ι : Type u} {A : Type (u + 1)} (t : ι → Set A) (κ : Cardinal.{u}) (h0 : ℵ₀ ≤ κ)
    (hι : #ι ≤ κ) (ht : ∀ i, #(t i) ≤ Cardinal.lift.{u + 1} κ) :
    #(⋃ i, t i) ≤ Cardinal.lift.{u + 1} κ := by
  have h1 := Cardinal.mk_iUnion_le_lift t
  have h2 : Cardinal.lift.{u} #(⋃ i, t i) = #(⋃ i, t i) := Cardinal.lift_id'.{u, u + 1} _
  rw [h2] at h1
  refine h1.trans ?_
  have h3 : ℵ₀ ≤ Cardinal.lift.{u + 1} κ := by simpa using h0
  refine (mul_le_mul' (Cardinal.lift_le.2 hι) (ciSup_le' (a := Cardinal.lift.{u + 1} κ) fun i => ?_)).trans ?_
  · rw [Cardinal.lift_id'.{u, u + 1}]
    exact ht i
  · exact (Cardinal.mul_eq_self h3).le

theorem p6b_e : ∃ e : Ordinal.{u} → Ordinal.{u} → Ordinal.{u}, ∀ β < (ℵ_ 3 : Cardinal.{u}).ord,
    InjOn (e β) (Iio β) ∧ ∀ γ < β, e β γ < (ℵ_ 2 : Cardinal.{u}).ord := by
  have h : ∀ β : Ordinal.{u}, β < (ℵ_ 3 : Cardinal.{u}).ord → ∃ e : Ordinal.{u} → Ordinal.{u},
      InjOn e (Iio β) ∧ ∀ γ < β, e γ < (ℵ_ 2 : Cardinal.{u}).ord := by
    intro β hβ
    have h1 : β.card < ℵ_ 3 := Cardinal.lt_ord.1 hβ
    have h3 : (ℵ_ 3 : Cardinal.{u}) = Order.succ (ℵ_ 2) := by
      rw [Cardinal.succ_aleph]; norm_num
    rw [h3, Order.lt_succ_iff] at h1
    have h2 : #(Iio β) ≤ #(Iio (ℵ_ 2 : Cardinal.{u}).ord) := by
      rw [Cardinal.mk_Iio_ordinal, Cardinal.mk_Iio_ordinal, Cardinal.lift_le, Cardinal.card_ord]
      exact h1
    obtain ⟨i⟩ := h2
    classical
    refine ⟨fun γ => if h : γ < β then (i ⟨γ, h⟩).1 else 0, ?_, ?_⟩
    · intro γ hγ γ' hγ' h
      simp only [mem_Iio] at hγ hγ'
      simp only [hγ, hγ', dif_pos] at h
      have := i.injective (Subtype.ext h)
      exact congrArg Subtype.val this
    · intro γ hγ
      simp only [hγ, dif_pos]
      exact (i ⟨γ, hγ⟩).2
  choose! e he he' using h
  exact ⟨e, fun β hβ => ⟨he β hβ, he' β hβ⟩⟩

theorem p6b_enum_congr {S S' : Set Ordinal.{u}} (hS : ¬ BddAbove S) (hS' : ¬ BddAbove S') {β : Ordinal.{u}}
    (h : ∀ γ < β, γ ∈ S ↔ γ ∈ S') (o : Ordinal.{u}) (ho : Ordinal.enumOrd S o < β) :
    Ordinal.enumOrd S' o = Ordinal.enumOrd S o := by
  induction o using WellFoundedLT.induction with
  | ind o ih =>
    have h1 : ∀ c < o, Ordinal.enumOrd S' c = Ordinal.enumOrd S c := fun c hc =>
      ih c hc ((Ordinal.enumOrd_strictMono hS hc).trans ho)
    have h2 : Ordinal.enumOrd S' o ≤ Ordinal.enumOrd S o :=
      Ordinal.enumOrd_le_of_forall_lt ((h _ ho).1 (Ordinal.enumOrd_mem hS o)) fun c hc => by
        rw [h1 c hc]; exact Ordinal.enumOrd_strictMono hS hc
    refine le_antisymm h2 (Ordinal.enumOrd_le_of_forall_lt
      ((h _ (h2.trans_lt ho)).2 (Ordinal.enumOrd_mem hS' o)) fun c hc => ?_)
    rw [← h1 c hc]; exact Ordinal.enumOrd_strictMono hS' hc

theorem p6b_k : ∃ kk : Ordinal.{u} → p6bO.{u} → Ordinal.{u}, ∀ ε,
    (∃ k : p6bO.{u} → Ordinal.{u}, (∀ ν, k ν < ε) ∧ ∀ o < ε, ∃ ν, o ≤ k ν) →
    (∀ ν, kk ε ν < ε) ∧ ∀ o < ε, ∃ ν, o ≤ kk ε ν := by
  classical
  refine ⟨fun ε => if h : ∃ k : p6bO.{u} → Ordinal.{u}, (∀ ν, k ν < ε) ∧ ∀ o < ε, ∃ ν, o ≤ k ν
    then h.choose else fun _ => 0, fun ε h => ?_⟩
  simp only [dif_pos h]
  exact h.choose_spec

/-- The part of β with index below j, continued by everything from β on. -/
def p6bA (e : Ordinal.{u} → Ordinal.{u} → Ordinal.{u}) (β j : Ordinal.{u}) : Set Ordinal.{u} :=
  {γ | γ < β → e β γ < j}

theorem p6b_A_unb (e : Ordinal.{u} → Ordinal.{u} → Ordinal.{u}) (β j : Ordinal.{u}) :
    ¬ BddAbove (p6bA e β j) := by
  rintro ⟨b, hb⟩
  have h : Order.succ (max b β) ∈ p6bA e β j := fun h =>
    absurd (h.trans_le (le_max_right b β)) (Order.lt_succ _).not_gt
  exact absurd ((Order.lt_succ (max b β)).trans_le (hb h)) (le_max_left b β).not_gt

theorem p6b_reg2 : (ℵ_ 2 : Cardinal.{u}).IsRegular := by
  have := Cardinal.isRegular_aleph_add_one.{u} 1
  rwa [one_add_one_eq_two] at this

theorem p6b_reg3 : (ℵ_ 3 : Cardinal.{u}).IsRegular := by
  have := Cardinal.isRegular_aleph_add_one.{u} 2
  rwa [two_add_one_eq_three] at this

theorem p6b_card_small {e : Ordinal.{u} → Ordinal.{u}} {β : Ordinal.{u}} (he : InjOn e (Iio β))
    {k : Ordinal.{u}} (hk : k < (ℵ_ 2 : Cardinal.{u}).ord) :
    #{γ | γ < β ∧ e γ ≤ k} ≤ Cardinal.lift.{u + 1} (ℵ_ 1 : Cardinal.{u}) := by
  have h1 : #{γ | γ < β ∧ e γ ≤ k} ≤ #(Iic k) := by
    rw [← Cardinal.mk_image_eq_of_injOn e _ (he.mono fun γ hγ => hγ.1)]
    refine Cardinal.mk_le_mk_of_subset ?_
    rintro _ ⟨γ, hγ, rfl⟩
    exact hγ.2
  have h2 := h1.trans_lt (p6b_Iic_lt p6b_reg2.aleph0_le hk)
  have h3 : (ℵ_ 2 : Cardinal.{u}) = Order.succ (ℵ_ 1) := by
    rw [Cardinal.succ_aleph]; norm_num
  rw [h3, Cardinal.lift_succ, Order.lt_succ_iff] at h2
  exact h2

theorem p6b_j {e : Ordinal.{u} → Ordinal.{u} → Ordinal.{u}}
    (he : ∀ β < (ℵ_ 3 : Cardinal.{u}).ord,
      InjOn (e β) (Iio β) ∧ ∀ γ < β, e β γ < (ℵ_ 2 : Cardinal.{u}).ord)
    {α : Ordinal.{u}} (hα : α < (ℵ_ 3 : Cardinal.{u}).ord) {s : p6bO.{u} → Ordinal.{u}}
    (hs : p6bLim s α) :
    ∃ j < (ℵ_ 2 : Cardinal.{u}).ord, (∀ ν, e α (s ν) < j) ∧
      ∀ ν, ∀ γ < s ν, e α γ < j ↔ e (s ν) γ < j := by
  have h12 : (ℵ_ 1 : Cardinal.{u}) < ℵ_ 2 := Cardinal.aleph_lt_aleph.2 (by norm_num)
  have hsν : ∀ ν, s ν < (ℵ_ 3 : Cardinal.{u}).ord := fun ν => (hs.2.1 ν).trans hα
  let R : Ordinal.{u} → Set Ordinal.{u} := fun k =>
    ⋃ ν, (e (s ν) '' {γ | γ < s ν ∧ e α γ ≤ k} ∪ e α '' {γ | γ < s ν ∧ e (s ν) γ ≤ k})
  have hR : ∀ k < (ℵ_ 2 : Cardinal.{u}).ord, #(R k) < Cardinal.lift.{u + 1} (ℵ_ 2 : Cardinal.{u}) := by
    intro k hk
    refine lt_of_le_of_lt (p6b_iUnion _ (ℵ_ 1) (Cardinal.aleph0_le_aleph 1) p6b_mkO.le fun ν => ?_)
      (Cardinal.lift_lt.2 h12)
    refine (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le ?_ ?_ ?_)
    · simp
    · exact Cardinal.mk_image_le.trans
        (p6b_card_small ((he α hα).1.mono (Iio_subset_Iio (hs.2.1 ν).le)) hk)
    · exact Cardinal.mk_image_le.trans (p6b_card_small (he (s ν) (hsν ν)).1 hk)
  have hR' : ∀ k < (ℵ_ 2 : Cardinal.{u}).ord, ∀ x ∈ R k, x < (ℵ_ 2 : Cardinal.{u}).ord := by
    intro k _ x hx
    obtain ⟨ν, hν⟩ := mem_iUnion.1 hx
    rcases hν with ⟨γ, hγ, rfl⟩ | ⟨γ, hγ, rfl⟩
    · exact (he _ (hsν ν)).2 γ hγ.1
    · exact (he α hα).2 γ (hγ.1.trans (hs.2.1 ν))
  obtain ⟨f, hf, hf'⟩ := p6b_closing p6b_reg2 R hR hR'
  have hlim := Cardinal.isSuccLimit_ord p6b_reg2.{u}.aleph0_le
  have hj0 : (⨆ ν, Order.succ (e α (s ν))) < (ℵ_ 2 : Cardinal.{u}).ord := by
    refine Ordinal.iSup_lt_of_lt_cof ?_ fun ν => hlim.succ_lt ((he α hα).2 _ (hs.2.1 ν))
    rw [p6b_reg2.cof_ord, p6b_mkO]
    exact h12
  obtain ⟨j, hj, hj0j, hjc⟩ := p6b_omega p6b_reg2
    ((Cardinal.aleph0_le_aleph 1).trans_lt h12) f hf _ hj0
  refine ⟨j, hj, fun ν => ?_, fun ν γ hγ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact ((Order.lt_succ _).trans_le
      (Ordinal.le_iSup (fun ν => Order.succ (e α (s ν))) ν)).trans_le hj0j
  · obtain ⟨k', hk, hk', hk2⟩ := hjc _ h
    exact (hf' k' hk' _ hk _ (mem_iUnion.2 ⟨ν, Or.inl ⟨γ, ⟨hγ, le_rfl⟩, rfl⟩⟩)).trans_le hk2
  · obtain ⟨k', hk, hk', hk2⟩ := hjc _ h
    exact (hf' k' hk' _ hk _ (mem_iUnion.2 ⟨ν, Or.inr ⟨γ, ⟨hγ, le_rfl⟩, rfl⟩⟩)).trans_le hk2

theorem p6b_D : ∃ (I : Type u) (D : Ordinal.{u} → I → p6bO.{u} → Ordinal.{u}), Nonempty I ∧ #I ≤ ℵ_ 2 ∧
    ∀ α < (ℵ_ 3 : Cardinal.{u}).ord, (∃ s, p6bLim s α) → ∃ i, (∀ ν, D α i ν < α) ∧
      (∀ β < α, ∃ ν, β < D α i ν) ∧ ∀ ν, ∃ β < α, ∀ ν' ≤ ν, D α i ν' = D β i ν' := by
  obtain ⟨e, he⟩ := p6b_e.{u}
  obtain ⟨kk, hkk⟩ := p6b_k.{u}
  let T : Type u := (ℵ_ 2 : Cardinal.{u}).ord.ToType
  let τ : T → Ordinal.{u} := fun t => Ordinal.typein (α := T) (· < ·) t
  have hτ : ∀ o < (ℵ_ 2 : Cardinal.{u}).ord, ∃ t, τ t = o := fun o ho =>
    Ordinal.typein_surj (α := T) (· < ·) (by rw [Ordinal.type_toType]; exact ho)
  obtain ⟨t0, -⟩ := hτ 0 p6b_reg2.ord_pos
  refine ⟨T × T, fun β i ν => Ordinal.enumOrd (p6bA e β (τ i.1)) (kk (τ i.2) ν), ⟨(t0, t0)⟩, ?_, ?_⟩
  · have h1 : #T = ℵ_ 2 := Cardinal.mk_ord_toType _
    rw [Cardinal.mk_prod, Cardinal.lift_id, h1]
    exact (Cardinal.mul_eq_self (Cardinal.aleph0_le_aleph 2)).le
  rintro α hα ⟨s, hs⟩
  obtain ⟨j, hj, hjs, hjc⟩ := p6b_j he hα hs
  have hS := p6b_A_unb e α j
  have hlt := fun a b => Ordinal.enumOrd_lt_enumOrd hS (a := a) (b := b)
  have h1 : ∀ ν, ∃ o, Ordinal.enumOrd (p6bA e α j) o = s ν := fun ν =>
    Ordinal.enumOrd_surjective hS fun _ => hjs ν
  choose k hk using h1
  obtain ⟨ε, hε⟩ := Ordinal.enumOrd_surjective hS (b := α) fun h => absurd h (lt_irrefl _)
  have hkε : ∀ ν, k ν < ε := fun ν => (hlt _ _).1 (by rw [hk, hε]; exact hs.2.1 ν)
  have hε2 : ε < (ℵ_ 2 : Cardinal.{u}).ord := by
    rw [Cardinal.lt_ord]
    have h2 : #(Iio ε) ≤ Cardinal.lift.{u + 1} (ℵ_ 1 : Cardinal.{u}) := by
      rw [← Cardinal.mk_image_eq (Ordinal.enumOrd_injective hS)]
      refine le_trans (Cardinal.mk_le_mk_of_subset ?_) (p6b_card_small (he α hα).1 hj)
      rintro _ ⟨o, ho, rfl⟩
      have h3 : Ordinal.enumOrd (p6bA e α j) o < α := by
        have := (hlt o ε).2 ho
        rwa [hε] at this
      exact ⟨h3, (Ordinal.enumOrd_mem hS o h3).le⟩
    rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_le] at h2
    exact h2.trans_lt (Cardinal.aleph_lt_aleph.2 (by norm_num))
  obtain ⟨hkk1, hkk2⟩ := hkk ε ⟨k, hkε, fun o ho => by
    have h3 : Ordinal.enumOrd (p6bA e α j) o < α := by
      have := (hlt o ε).2 ho
      rwa [hε] at this
    obtain ⟨ν, hν⟩ := hs.2.2 _ h3
    rw [← hk ν] at hν
    exact ⟨ν, ((hlt _ _).1 hν).le⟩⟩
  obtain ⟨t, rfl⟩ := hτ j hj
  obtain ⟨t', rfl⟩ := hτ ε hε2
  have hD : ∀ ν, Ordinal.enumOrd (p6bA e α (τ t)) (kk (τ t') ν) < α := fun ν => by
    have := (hlt _ _).2 (hkk1 ν)
    rwa [hε] at this
  refine ⟨(t, t'), hD, fun β hβ => ?_, fun ν => ?_⟩
  · obtain ⟨ν, hν⟩ := hs.2.2 β hβ
    obtain ⟨ν', hν'⟩ := hkk2 _ (hkε ν)
    refine ⟨ν', hν.trans_le ?_⟩
    rw [← hk ν]
    exact (Ordinal.enumOrd_le_enumOrd hS).2 hν'
  · choose μ hμ using fun ν' => hs.2.2 _ (hD ν')
    obtain ⟨μ', hμ'⟩ := p6b_O_bdd (μ '' Iic ν) ((p6b_Iic_countable ν).image μ)
    refine ⟨s μ', hs.2.1 μ', fun ν' hν' => ?_⟩
    refine (p6b_enum_congr hS (p6b_A_unb e (s μ') (τ t)) (β := s μ') (fun γ hγ => ?_) _
      ((hμ ν').trans (hs.1 (hμ' _ ⟨ν', hν', rfl⟩)))).symm
    have h4 := hjc μ' γ hγ
    exact ⟨fun h _ => h4.1 (h (hγ.trans (hs.2.1 μ'))), fun h _ => h4.2 (h hγ)⟩

theorem p6b_r (h3 : ℵ_ 3 ≤ (continuum : Cardinal.{u})) :
    ∃ r : Ordinal.{u} → ℕ → Bool, InjOn r (Iio (ℵ_ 3 : Cardinal.{u}).ord) := by
  classical
  have h1 : Cardinal.lift.{0} #(Iio (ℵ_ 3 : Cardinal.{u}).ord) ≤ Cardinal.lift.{u + 1} #(ℕ → Bool) := by
    have h2 : #(ℕ → Bool) = continuum := by simp
    rw [h2, Cardinal.mk_Iio_ordinal, Cardinal.card_ord, Cardinal.lift_id'.{0, u + 1},
      Cardinal.lift_continuum]
    have h4 := Cardinal.lift_le.{u + 1}.2 h3
    rwa [Cardinal.lift_continuum] at h4
  obtain ⟨i⟩ := Cardinal.lift_mk_le'.1 h1
  refine ⟨fun γ => if h : γ < (ℵ_ 3 : Cardinal.{u}).ord then i ⟨γ, h⟩ else fun _ => false, ?_⟩
  intro γ hγ γ' hγ' h
  simp only [mem_Iio] at hγ hγ'
  simp only [hγ, hγ', dif_pos] at h
  exact congrArg Subtype.val (i.injective h)

theorem family_three (h3 : ℵ_ 3 ≤ (continuum : Cardinal.{u})) :
    ∃ (W : Type u) (_ : LinearOrder W) (_ : WellFoundedLT W), (∀ ξ : W, (Iio ξ).Countable) ∧ #W = ℵ₁ ∧
      ∃ L : Set (W → Bool), #L ≤ continuum ∧ ∀ cl : Node W → Set (W → Bool), (∀ p, (cl p).Countable) →
        ∃ g ∈ L, ∀ ξ, g ∉ cl (nd g ξ) := by
  obtain ⟨I, D, hI0, hI, hD⟩ := p6b_D.{u}
  obtain ⟨r, hr⟩ := p6b_r h3
  choose! idx hD1 hD2 hD3 using hD
  let W : Type u := p6bO.{u} ×ₗ ℕ
  let code : (p6bO.{u} → Ordinal.{u}) → W → Bool := fun f w => r (f (ofLex w).1) (ofLex w).2
  have hWc : ∀ ξ : W, (Iio ξ).Countable := by
    intro ξ
    have h1 : (toLex '' (Iic (ofLex ξ).1 ×ˢ (univ : Set ℕ)) : Set W).Countable :=
      ((p6b_Iic_countable _).prod countable_univ).image _
    refine h1.mono fun η hη => ?_
    have h2 : (ofLex η).1 ≤ (ofLex ξ).1 := Prod.Lex.monotone_fst _ _ (le_of_lt hη)
    exact mem_image_of_mem _ (mk_mem_prod h2 (mem_univ (ofLex η).2))
  have hWm : #W = ℵ₁ := by
    have h1 : #W = #(p6bO.{u} × ℕ) := Cardinal.mk_congr ofLex
    rw [h1, Cardinal.mk_prod, p6b_mkO, Cardinal.lift_id'.{0, u}, Cardinal.mk_nat, Cardinal.lift_aleph0]
    exact Cardinal.mul_eq_left (Cardinal.aleph0_le_aleph 1) (Cardinal.aleph0_le_aleph 1)
      Cardinal.aleph0_ne_zero
  refine ⟨W, inferInstance, ⟨(wellFounded_lt (α := p6bO.{u})).prod_lex (wellFounded_lt (α := ℕ))⟩,
    hWc, hWm, ?_⟩
  let S : Set Ordinal.{u} := {α | α < (ℵ_ 3 : Cardinal.{u}).ord ∧ ∃ s, p6bLim s α}
  let G : Ordinal.{u} → W → Bool := fun α => code (D α (idx α))
  have hSs : S ⊆ Iio (ℵ_ 3 : Cardinal.{u}).ord := fun α h => h.1
  have hval : ∀ α ∈ S, ∀ α' ∈ S, G α = G α' → ∀ ν, D α (idx α) ν = D α' (idx α') ν := by
    intro α hα α' hα' h ν
    refine hr ((hD1 α hα.1 hα.2 ν).trans hα.1) ((hD1 α' hα'.1 hα'.2 ν).trans hα'.1) (funext fun n => ?_)
    exact congrFun h (toLex (ν, n))
  have hle : ∀ α ∈ S, ∀ α' ∈ S, G α = G α' → ¬ α < α' := by
    intro α hα α' hα' h hlt
    obtain ⟨ν, hν⟩ := hD2 α' hα'.1 hα'.2 α hlt
    rw [← hval α hα α' hα' h ν] at hν
    exact lt_asymm hν (hD1 α hα.1 hα.2 ν)
  have hG : InjOn G S := fun α hα α' hα' h =>
    le_antisymm (not_lt.1 (hle α' hα' α hα h.symm)) (not_lt.1 (hle α hα α' hα' h))
  refine ⟨G '' S, ?_, fun cl hcl => ?_⟩
  · refine Cardinal.lift_le.{u + 1}.1 ?_
    refine Cardinal.mk_image_le_lift.trans ?_
    rw [Cardinal.lift_id'.{u, u + 1}]
    refine (Cardinal.mk_le_mk_of_subset hSs).trans ?_
    rw [Cardinal.mk_Iio_ordinal, Cardinal.card_ord]
    exact Cardinal.lift_le.2 h3
  let R : Ordinal.{u} → Set Ordinal.{u} := fun β =>
    ⋃ q : I × W, {γ | γ ∈ S ∧ G γ ∈ cl (nd (code (D β q.1)) q.2)}
  have hR : ∀ k < (ℵ_ 3 : Cardinal.{u}).ord, #(R k) < Cardinal.lift.{u + 1} (ℵ_ 3 : Cardinal.{u}) := by
    intro k _
    refine lt_of_le_of_lt (p6b_iUnion _ (ℵ_ 2) (Cardinal.aleph0_le_aleph 2) ?_ fun q => ?_)
      (Cardinal.lift_lt.2 (Cardinal.aleph_lt_aleph.2 (by norm_num)))
    · rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, hWm]
      exact Cardinal.mul_le_of_le (Cardinal.aleph0_le_aleph 2) hI
        (Cardinal.aleph_le_aleph.2 (by norm_num))
    · have h1 : {γ | γ ∈ S ∧ G γ ∈ cl (nd (code (D k q.1)) q.2)}.Countable := by
        refine Set.countable_of_injective_of_countable_image (f := G) (hG.mono fun γ h => h.1)
          ((hcl (nd (code (D k q.1)) q.2)).mono ?_)
        rintro _ ⟨γ, h, rfl⟩
        exact h.2
      refine h1.le_aleph0.trans ?_
      simp
  have hR' : ∀ k < (ℵ_ 3 : Cardinal.{u}).ord, ∀ x ∈ R k, x < (ℵ_ 3 : Cardinal.{u}).ord := by
    intro k _ x hx
    obtain ⟨q, hq⟩ := mem_iUnion.1 hx
    exact hq.1.1
  obtain ⟨f, hf, hf'⟩ := p6b_closing p6b_reg3 R hR hR'
  obtain ⟨s, α, hα, hs, hc⟩ := p6b_chain p6b_reg3 (Cardinal.aleph_lt_aleph.2 (by norm_num)) f hf
  have hαS : α ∈ S := ⟨hα, s, hs⟩
  refine ⟨G α, ⟨α, hαS, rfl⟩, fun ξ hξ => ?_⟩
  obtain ⟨β, hβ, hβ'⟩ := hD3 α hα ⟨s, hs⟩ (ofLex ξ).1
  have h1 : nd (G α) ξ = nd (code (D β (idx α))) ξ := by
    refine nd_congr fun η hη => ?_
    have h2 : (ofLex η).1 ≤ (ofLex ξ).1 := Prod.Lex.monotone_fst _ _ (le_of_lt hη)
    change r (D α (idx α) (ofLex η).1) _ = r (D β (idx α) (ofLex η).1) _
    rw [hβ' _ h2]
  rw [h1] at hξ
  obtain ⟨k', hk, hk', hk2⟩ := hc β hβ
  exact absurd ((hf' k' hk' β hk α (mem_iUnion.2 ⟨(idx α, ξ), hαS, hξ⟩)).trans_le hk2) (lt_irrefl _)

end OMA.Dyad

namespace OMA.Dyad
open Set Cardinal
universe u

theorem p7_homog {W : Type u} [LinearOrder W] [WellFoundedLT W] {L : Set (W → Bool)}
    (hW : ∀ ξ : W, (Iio ξ).Countable) (hW' : ¬ (univ : Set W).Countable)
    (hmod : ∀ ρ ∈ L, ∀ ρ', {ξ | ρ ξ ≠ ρ' ξ}.Countable → ρ' ∈ L) (g1 : W → Bool) (hg1 : g1 ∉ L)
    (a b : X L) : ∃ e : X L ≃ₜ X L, e a = b := by
  -- every point can be moved to a point whose path is g1
  have key : ∀ k : K L, ∃ (e : X L ≃ₜ X L) (k1 : K L), IsPath k1.1 g1 ∧ e (pt L k) = pt L k1 := by
    intro k
    obtain ⟨g, hg⟩ := exists_path k.1
    by_cases hgL : g ∈ L
    · obtain ⟨e, y1, he⟩ := remove_top hW hW' g hgL k
      obtain ⟨e', k1, hk1, he'⟩ := twist hW hmod g g1 hg1 ((k.1, y1) : K (L \ {g})) hg
      exact ⟨e.trans e', k1, hk1, by rw [Homeomorph.trans_apply, he, he']⟩
    · have hL : L \ {g} = L := sdiff_singleton_eq_self hgL
      have h := twist hW hmod g g1 hg1
      rw [hL] at h
      obtain ⟨e', k1, hk1, he'⟩ := h k hg
      exact ⟨e', k1, hk1, he'⟩
  obtain ⟨_, k, rfl⟩ := a
  obtain ⟨_, k', rfl⟩ := b
  obtain ⟨e, k1, h1, he⟩ := key k
  obtain ⟨e', k1', h1', he'⟩ := key k'
  obtain ⟨e'', he''⟩ := same_path (L := L) g1 k1.1 k1'.1 h1 h1' k1.2 k1'.2
  refine ⟨(e.trans e'').trans e'.symm, ?_⟩
  change e'.symm (e'' (e (pt L k))) = pt L k'
  rw [he, Homeomorph.symm_apply_eq, he']
  exact he''

theorem p7_core {W : Type u} [LinearOrder W] [WellFoundedLT W] (L0 : Set (W → Bool))
    (hW : ∀ ξ : W, (Iio ξ).Countable) (hc : #W = ℵ₁)
    (h : (continuum : Cardinal.{u}) < 2 ^ ℵ_ 1) (h0 : #L0 ≤ (continuum : Cardinal.{u}))
    (hcl : ∀ cl : Node W → Set (W → Bool), (∀ p, (cl p).Countable) → ∃ g ∈ L0, ∀ ξ, g ∉ cl (nd g ξ)) :
    ∃ (X : Type u) (_ : TopologicalSpace X),
      CompactSpace X ∧ T2Space X ∧
      (∃ B : Set (Set X), TopologicalSpace.IsTopologicalBasis B ∧ ∀ U ∈ B, IsClopen U) ∧
      (∀ x y : X, ∃ e : X ≃ₜ X, e x = y) ∧ OMA.S_mo_87229.IsDyadic X ∧
      OMA.S_mo_87229.HasWeight X continuum ∧
      (∀ I : Type u, Cardinal.mk I = continuum → IsEmpty (X ≃ₜ (I → Bool))) := by
  have hW' : ¬ (univ : Set W).Countable := by
    intro hh
    have := Set.countable_univ_iff.1 hh
    have h2 : #W ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.2 this
    rw [hc] at h2
    exact absurd h2 (not_le.2 aleph0_lt_aleph_one)
  obtain ⟨L, hL0, hL, hmod⟩ := close_family hW hc L0 h0
  have hg1 : ∃ g1 : W → Bool, g1 ∉ L := by
    by_contra hh
    push Not at hh
    have h1 : L = Set.univ := eq_univ_of_forall hh
    rw [h1, Cardinal.mk_univ, Cardinal.mk_arrow, hc] at hL
    simp only [Cardinal.mk_bool, Cardinal.lift_uzero, Cardinal.lift_ofNat] at hL
    exact absurd hL (not_le.2 h)
  obtain ⟨g1, hg1⟩ := hg1
  have hhom := p7_homog hW hW' hmod g1 hg1
  have hwt := hasWeight hW hc hL
  have hnon : ∀ I : Type u, IsEmpty (X L ≃ₜ (I → Bool)) := by
    intro I
    refine not_cube hW hW' (fun cl hcount => ?_) I
    obtain ⟨g, hg, hg'⟩ := hcl cl hcount
    exact ⟨g, hL0 hg, hg'⟩
  exact ⟨X L, inferInstance, compactSpace_X, t2Space_X, clopen_basis,
    hhom, isDyadic, hwt, fun I _ => hnon I⟩

universe v

theorem p7_main (h1 : (ℵ_ 1 : Cardinal.{v}) < continuum) (h2 : (continuum : Cardinal.{u}) < 2 ^ ℵ_ 1) :
    ∃ (X : Type u) (_ : TopologicalSpace X),
      CompactSpace X ∧ T2Space X ∧
      (∃ B : Set (Set X), TopologicalSpace.IsTopologicalBasis B ∧ ∀ U ∈ B, IsClopen U) ∧
      (∀ x y : X, ∃ e : X ≃ₜ X, e x = y) ∧ OMA.S_mo_87229.IsDyadic X ∧
      OMA.S_mo_87229.HasWeight X continuum ∧
      (∀ I : Type u, Cardinal.mk I = continuum → IsEmpty (X ≃ₜ (I → Bool))) := by
  have h1' : (ℵ_ 1 : Cardinal.{u}) < continuum := by
    have h3 := Cardinal.lift_lt.{v, u}.2 h1
    have h4 : Cardinal.lift.{v, u} (ℵ_ 1 : Cardinal.{u}) < Cardinal.lift.{v, u} continuum := by
      simpa using h3
    exact Cardinal.lift_lt.1 h4
  by_cases h3 : (ℵ_ 3 : Cardinal.{u}) ≤ continuum
  · obtain ⟨W, _, _, hW, hc, L0, h0, hcl⟩ := family_three h3
    exact p7_core L0 hW hc h2 h0 hcl
  · have h2' : (continuum : Cardinal.{u}) = ℵ_ 2 := by
      refine le_antisymm ?_ ?_
      · have h4 : (ℵ_ 3 : Cardinal.{u}) = Order.succ (ℵ_ 2) := by
          rw [Cardinal.succ_aleph]
          norm_num
        rw [not_le, h4, Order.lt_succ_iff] at h3
        exact h3
      · have h4 : (ℵ_ 2 : Cardinal.{u}) = Order.succ (ℵ_ 1) := by
          rw [Cardinal.succ_aleph]
          norm_num
        rw [h4]
        exact Order.succ_le_of_lt h1'
    obtain ⟨W, i1, i2, hW, hc⟩ : ∃ (W : Type u) (_ : LinearOrder W) (_ : WellFoundedLT W),
        (∀ ξ : W, (Iio ξ).Countable) ∧ #W = ℵ_ 1 := by
      refine ⟨(ℵ_ 1).ord.ToType, inferInstance, inferInstance, fun ξ => ?_, by simp⟩
      have h5 : #(Iio ξ) < ℵ_ 1 := Cardinal.mk_Iio_toType_ord_lt ξ
      have h6 : (ℵ_ 1 : Cardinal.{u}) = Order.succ ℵ₀ := Cardinal.succ_aleph0.symm
      exact Cardinal.le_aleph0_iff_set_countable.1 (Order.lt_succ_iff.1 (h5.trans_eq h6))
    obtain ⟨L0, h0, hcl⟩ := family_two hW hc h2' h2
    exact p7_core L0 hW hc h2 h0 hcl

end OMA.Dyad

open OMA.S_mo_87229

theorem OMA.solution : type_of% @OMA.S_mo_87229.main := by
  intro h1 h2
  exact OMA.Dyad.p7_main h1 h2
