import OMAStatements.S_mo_312560

namespace OMA

open Filter

structure TP (G : Type) where
  r : G → G → ℝ
  self : ∀ x, r x x = 0
  symm : ∀ x y, r x y = r y x
  nonneg : ∀ x y, 0 ≤ r x y
  four : ∀ x y z w, r x y + r z w ≤ max (r x z + r y w) (r x w + r y z)
  path : ∀ x y t, 0 ≤ t → t ≤ r x y → ∃ z, r x z + r z y = r x y ∧ |r x z - t| ≤ 1

def Tr {G : Type} (ρ : TP G) : Type :=
  {f : G → ℝ // (∀ x y, ρ.r x y ≤ f x + f y) ∧ ∀ x, ∃ y, f x + f y = ρ.r x y}

namespace Tr

variable {G : Type} {ρ : TP G}

theorem tri (ρ : TP G) (x y z : G) : ρ.r x z ≤ ρ.r x y + ρ.r y z := by
  have h := ρ.four x z y y
  rw [ρ.self, ρ.symm z y] at h
  simpa using h

theorem lb (f : Tr ρ) (x y : G) : ρ.r x y ≤ f.1 x + f.1 y := f.2.1 x y

theorem nn (f : Tr ρ) (x : G) : 0 ≤ f.1 x := by
  have := f.lb x x
  rw [ρ.self] at this
  linarith

theorem max_ge (f g : Tr ρ) {u v : G} (h : f.1 u + f.1 v = ρ.r u v) (x : G) :
    |f.1 x - g.1 x| ≤ max (g.1 u - f.1 u) (g.1 v - f.1 v) := by
  have key : ∀ x, g.1 x - f.1 x ≤ max (g.1 u - f.1 u) (g.1 v - f.1 v) := by
    intro x
    obtain ⟨y, hy⟩ := g.2.2 x
    have h4 := ρ.four x y u v
    have h1 := f.lb x u
    have h2 := f.lb x v
    have h3 := g.lb y u
    have h5 := g.lb y v
    rcases le_max_iff.1 h4 with h4 | h4
    · apply le_max_of_le_right; linarith
    · apply le_max_of_le_left; linarith
  rw [abs_le]
  constructor
  · have := key x; linarith
  · obtain ⟨y, hy⟩ := f.2.2 x
    have := key y
    have := g.lb x y
    linarith

theorem max_nonneg (f g : Tr ρ) {u v : G} (h : f.1 u + f.1 v = ρ.r u v) :
    0 ≤ max (g.1 u - f.1 u) (g.1 v - f.1 v) := (abs_nonneg _).trans (max_ge f g h u)

theorem isGreatest (f g : Tr ρ) {u v : G} (h : f.1 u + f.1 v = ρ.r u v) :
    IsGreatest (Set.range fun x => |f.1 x - g.1 x|) (max (g.1 u - f.1 u) (g.1 v - f.1 v)) := by
  constructor
  · have h0 := max_nonneg f g h
    rcases max_cases (g.1 u - f.1 u) (g.1 v - f.1 v) with ⟨h1, _⟩ | ⟨h1, _⟩
    · refine ⟨u, ?_⟩
      rw [h1] at h0 ⊢
      show |f.1 u - g.1 u| = _
      rw [abs_sub_comm, abs_of_nonneg h0]
    · refine ⟨v, ?_⟩
      rw [h1] at h0 ⊢
      show |f.1 v - g.1 v| = _
      rw [abs_sub_comm, abs_of_nonneg h0]
  · rintro _ ⟨x, rfl⟩
    exact max_ge f g h x

noncomputable def ds (f g : Tr ρ) : ℝ := sSup (Set.range fun x => |f.1 x - g.1 x|)

theorem ds_eq (f g : Tr ρ) {u v : G} (h : f.1 u + f.1 v = ρ.r u v) :
    ds f g = max (g.1 u - f.1 u) (g.1 v - f.1 v) := (isGreatest f g h).csSup_eq

theorem le_ds [Nonempty G] (f g : Tr ρ) (x : G) : |f.1 x - g.1 x| ≤ ds f g := by
  obtain ⟨y, hy⟩ := f.2.2 (Classical.arbitrary G)
  rw [ds_eq f g hy]
  exact max_ge f g hy x

theorem ds_at [Nonempty G] (f g : Tr ρ) : ∃ x, ds f g = |f.1 x - g.1 x| := by
  obtain ⟨y, hy⟩ := f.2.2 (Classical.arbitrary G)
  obtain ⟨x, hx⟩ := (isGreatest f g hy).1
  exact ⟨x, by rw [ds_eq f g hy, ← hx]⟩

theorem ds_le [Nonempty G] (f g : Tr ρ) (c : ℝ) (h : ∀ x, |f.1 x - g.1 x| ≤ c) : ds f g ≤ c := by
  obtain ⟨x, hx⟩ := ds_at f g
  rw [hx]; exact h x

noncomputable instance [Nonempty G] : MetricSpace (Tr ρ) where
  dist := ds
  dist_self f := le_antisymm (ds_le f f 0 (by simp))
    ((abs_nonneg _).trans (le_ds f f (Classical.arbitrary G)))
  dist_comm f g := by
    show ds f g = ds g f
    unfold ds
    simp only [abs_sub_comm]
  dist_triangle f g h := by
    apply ds_le
    intro x
    exact (abs_sub_le _ (g.1 x) _).trans (add_le_add (le_ds f g x) (le_ds g h x))
  eq_of_dist_eq_zero := by
    intro f g h
    apply Subtype.ext
    funext x
    have h1 := le_ds f g x
    have h2 : ds f g = 0 := h
    rw [h2] at h1
    have := abs_nonpos_iff.1 h1
    linarith

variable [Nonempty G]

theorem dist_def (f g : Tr ρ) : dist f g = ds f g := rfl

theorem dist_ge (f g : Tr ρ) (x y : G) : ρ.r x y - f.1 x - g.1 y ≤ dist f g := by
  have h1 := le_ds f g x
  have h2 := g.lb x y
  have h3 := (abs_le.1 h1).1
  rw [dist_def]
  linarith

theorem dist_wit (f g : Tr ρ) : ∃ x y, ρ.r x y = f.1 x + dist f g + g.1 y := by
  obtain ⟨v, hv⟩ := f.2.2 (Classical.arbitrary G)
  have h := ds_eq f g hv
  rcases max_cases (g.1 (Classical.arbitrary G) - f.1 (Classical.arbitrary G)) (g.1 v - f.1 v) with
    ⟨h1, _⟩ | ⟨h1, _⟩
  · obtain ⟨y, hy⟩ := g.2.2 (Classical.arbitrary G)
    refine ⟨Classical.arbitrary G, y, ?_⟩
    rw [← hy, dist_def, h, h1]; ring
  · obtain ⟨y, hy⟩ := g.2.2 v
    refine ⟨v, y, ?_⟩
    rw [← hy, dist_def, h, h1]; ring

theorem four (f g h k : Tr ρ) :
    dist f g + dist h k ≤ max (dist f h + dist g k) (dist f k + dist g h) := by
  obtain ⟨x, y, hxy⟩ := dist_wit f g
  obtain ⟨z, w, hzw⟩ := dist_wit h k
  have h1 := dist_ge f h x z
  have h2 := dist_ge g k y w
  have h3 := dist_ge f k x w
  have h4 := dist_ge g h y z
  rcases le_max_iff.1 (ρ.four x y z w) with h5 | h5
  · apply le_max_of_le_left; linarith
  · apply le_max_of_le_right; linarith

theorem gam_mem (f g : Tr ρ) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ dist f g) :
    (∀ x y, ρ.r x y ≤ max (f.1 x - t) (g.1 x - (dist f g - t)) +
      max (f.1 y - t) (g.1 y - (dist f g - t))) ∧
    ∀ x, ∃ y, max (f.1 x - t) (g.1 x - (dist f g - t)) +
      max (f.1 y - t) (g.1 y - (dist f g - t)) = ρ.r x y := by
  obtain ⟨u, v, huv⟩ := dist_wit f g
  have lbd : ∀ x y, ρ.r x y ≤ max (f.1 x - t) (g.1 x - (dist f g - t)) +
      max (f.1 y - t) (g.1 y - (dist f g - t)) := by
    intro x y
    have a1 := f.lb x u
    have a2 := g.lb y v
    have a3 := g.lb x v
    have a4 := f.lb y u
    have b1 := le_max_left (f.1 x - t) (g.1 x - (dist f g - t))
    have b2 := le_max_right (f.1 x - t) (g.1 x - (dist f g - t))
    have b3 := le_max_left (f.1 y - t) (g.1 y - (dist f g - t))
    have b4 := le_max_right (f.1 y - t) (g.1 y - (dist f g - t))
    rcases le_max_iff.1 (ρ.four x y u v) with h5 | h5 <;> linarith
  refine ⟨lbd, ?_⟩
  have hfv := f.lb u v
  have hgu := g.lb u v
  have hfv' := (abs_le.1 (le_ds f g v)).2
  have hgu' := (abs_le.1 (le_ds f g u)).1
  rw [← dist_def] at hfv' hgu'
  have eu : max (f.1 u - t) (g.1 u - (dist f g - t)) = f.1 u + t := by
    rw [max_eq_right (by linarith)]; linarith
  have ev : max (f.1 v - t) (g.1 v - (dist f g - t)) = g.1 v + (dist f g - t) := by
    rw [max_eq_left (by linarith)]; linarith
  intro x
  rcases le_total (g.1 x - (dist f g - t)) (f.1 x - t) with hx | hx
  · rcases h0.eq_or_lt with rfl | h0
    · obtain ⟨y, hy⟩ := f.2.2 x
      refine ⟨y, ?_⟩
      have c1 := (abs_le.1 (le_ds f g x)).1
      have c2 := (abs_le.1 (le_ds f g y)).1
      rw [← dist_def] at c1 c2
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      linarith
    · refine ⟨u, le_antisymm ?_ (lbd x u)⟩
      rw [eu, max_eq_left hx]
      obtain ⟨y, hy⟩ := f.2.2 x
      have a1 := f.lb y v
      have a2 := g.lb x v
      have a3 := f.lb y u
      rcases le_max_iff.1 (ρ.four x y u v) with h5 | h5 <;> linarith
  · rcases h1.eq_or_lt with h1 | h1
    · obtain ⟨y, hy⟩ := g.2.2 x
      refine ⟨y, ?_⟩
      have c1 := (abs_le.1 (le_ds f g x)).2
      have c2 := (abs_le.1 (le_ds f g y)).2
      rw [← dist_def] at c1 c2
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      linarith
    · refine ⟨v, le_antisymm ?_ (lbd x v)⟩
      rw [ev, max_eq_right hx]
      obtain ⟨y, hy⟩ := g.2.2 x
      have a1 := f.lb x u
      have a2 := g.lb y u
      have a3 := g.lb y v
      rcases le_max_iff.1 (ρ.four x y u v) with h5 | h5 <;> linarith

open Classical in
noncomputable def gam (f g : Tr ρ) (t : ℝ) : Tr ρ :=
  if h : 0 ≤ t ∧ t ≤ dist f g then
    ⟨fun x => max (f.1 x - t) (g.1 x - (dist f g - t)), gam_mem f g t h.1 h.2⟩
  else f

theorem gam_eq (f g : Tr ρ) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ dist f g) (x : G) :
    (gam f g t).1 x = max (f.1 x - t) (g.1 x - (dist f g - t)) := by
  have h : gam f g t = ⟨fun x => max (f.1 x - t) (g.1 x - (dist f g - t)),
    gam_mem f g t h0 h1⟩ := dif_pos ⟨h0, h1⟩
  exact congrFun (congrArg Subtype.val h) x

theorem geod (f g : Tr ρ) : gam f g 0 = f ∧ gam f g (dist f g) = g ∧
    S_mo_312560.Segment (gam f g) (dist f g) := by
  have hc : ∀ x, |f.1 x - g.1 x| ≤ dist f g := le_ds f g
  refine ⟨?_, ?_, ?_⟩
  · apply Subtype.ext
    funext x
    rw [gam_eq f g 0 le_rfl dist_nonneg]
    have := (abs_le.1 (hc x)).1
    rw [max_eq_left (by linarith)]; ring
  · apply Subtype.ext
    funext x
    rw [gam_eq f g _ dist_nonneg le_rfl]
    have := (abs_le.1 (hc x)).2
    rw [max_eq_right (by linarith)]; ring
  · intro s hs t ht
    apply le_antisymm
    · apply ds_le
      intro x
      rw [gam_eq f g s hs.1 hs.2, gam_eq f g t ht.1 ht.2]
      refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
      · rw [show f.1 x - s - (f.1 x - t) = -(s - t) by ring, abs_neg]
      · rw [show g.1 x - (dist f g - s) - (g.1 x - (dist f g - t)) = s - t by ring]
    · obtain ⟨u, v, huv⟩ := dist_wit f g
      have h2 := le_ds (gam f g s) (gam f g t) u
      rw [gam_eq f g s hs.1 hs.2, gam_eq f g t ht.1 ht.2] at h2
      have hgu := g.lb u v
      have hgu' := (abs_le.1 (hc u)).1
      rw [max_eq_right (by linarith [hs.1]), max_eq_right (by linarith [ht.1]),
        show g.1 u - (dist f g - s) - (g.1 u - (dist f g - t)) = s - t by ring] at h2
      exact h2

def pt (ρ : TP G) (x : G) : Tr ρ :=
  ⟨ρ.r x, fun y z => by rw [ρ.symm x y]; exact tri ρ y x z,
    fun y => ⟨x, by rw [ρ.self, ρ.symm x y, add_zero]⟩⟩

theorem dist_pt (f : Tr ρ) (x : G) : dist f (pt ρ x) = f.1 x := by
  apply le_antisymm
  · apply ds_le
    intro y
    show |f.1 y - ρ.r x y| ≤ _
    obtain ⟨z, hz⟩ := f.2.2 y
    have h1 := f.lb x z
    have h2 := tri ρ y x z
    have h3 := f.lb x y
    rw [ρ.symm y x] at h2
    rw [abs_le]
    constructor <;> linarith
  · have := le_ds f (pt ρ x) x
    have h2 : (pt ρ x).1 x = 0 := ρ.self x
    rw [h2, sub_zero] at this
    exact (le_abs_self _).trans this

theorem dist_pt_pt (x y : G) : dist (pt ρ x) (pt ρ y) = ρ.r x y := dist_pt _ _

theorem near (f : Tr ρ) : ∃ x, f.1 x ≤ 1 := by
  obtain ⟨v, hv⟩ := f.2.2 (Classical.arbitrary G)
  obtain ⟨z, hz, h1⟩ := ρ.path _ _ _ (f.nn (Classical.arbitrary G)) (by
    rw [← hv]; linarith [f.nn v])
  refine ⟨z, ?_⟩
  rw [← dist_pt, dist_def, ds_eq f _ hv]
  show max (ρ.r z _ - _) (ρ.r z v - _) ≤ 1
  rw [abs_le] at h1
  rw [ρ.symm z _]
  apply max_le <;> linarith

open S_mo_312560 in
theorem hyp : Hyperbolic ⟨Tr ρ, inferInstance⟩ 1 := by
  constructor
  · intro x y
    exact ⟨gam x y, geod x y⟩
  · intro o x y z
    have h := four (ρ := ρ) x z o y
    show min ((dist (α := Tr ρ) o x + dist (α := Tr ρ) o y - dist (α := Tr ρ) x y) / 2)
      ((dist (α := Tr ρ) o y + dist (α := Tr ρ) o z - dist (α := Tr ρ) y z) / 2) ≤
      (dist (α := Tr ρ) o x + dist (α := Tr ρ) o z - dist (α := Tr ρ) x z) / 2 + 1
    rw [dist_comm x o, dist_comm z o, dist_comm z y] at h
    rcases le_max_iff.1 h with h | h
    · apply min_le_of_right_le; linarith
    · apply min_le_of_left_le; linarith

end Tr

end OMA
namespace OMA

open Filter S_mo_312560

structure Dat (G I : Type) [Group G] [MulAction G I] where
  ρ : I → TP G
  inv : ∀ (g : G) (U : I) (x y : G), (ρ (g • U)).r (g * x) (g * y) = (ρ U).r x y
  orth : Set (I × I)
  c : I → G

section wd

variable {G : Type} [Group G]

noncomputable def wd (S : Finset G) (x y : G) : ℝ :=
  ((sInf {n : ℕ | ∃ l : List G, (∀ a ∈ l, a ∈ S) ∧ l.prod = x⁻¹ * y ∧ n = l.length} : ℕ) : ℝ)

theorem wd_spec (S : Finset G) (gen : ∀ g : G, ∃ l : List G, (∀ a ∈ l, a ∈ S) ∧ l.prod = g)
    (x y : G) : ∃ l : List G, (∀ a ∈ l, a ∈ S) ∧ l.prod = x⁻¹ * y ∧ wd S x y = l.length := by
  have hne : {n : ℕ | ∃ l : List G, (∀ a ∈ l, a ∈ S) ∧ l.prod = x⁻¹ * y ∧ n = l.length}.Nonempty := by
    obtain ⟨l, h1, h2⟩ := gen (x⁻¹ * y)
    exact ⟨_, l, h1, h2, rfl⟩
  obtain ⟨l, h1, h2, h3⟩ := Nat.sInf_mem hne
  exact ⟨l, h1, h2, by unfold wd; exact congrArg Nat.cast h3⟩

theorem wd_le (S : Finset G) (x y : G) (l : List G) (h1 : ∀ a ∈ l, a ∈ S)
    (h2 : l.prod = x⁻¹ * y) : wd S x y ≤ l.length := by
  unfold wd
  exact Nat.cast_le.2 (Nat.sInf_le ⟨l, h1, h2, rfl⟩)

theorem wd_word (S : Finset G) (sy : ∀ x ∈ S, x⁻¹ ∈ S)
    (gen : ∀ g : G, ∃ l : List G, (∀ a ∈ l, a ∈ S) ∧ l.prod = g) : WordMetric (wd S) := by
  refine ⟨S, sy, fun x y => ⟨?_, ?_⟩⟩
  · exact wd_spec S gen x y
  · rintro r ⟨l, h1, h2, rfl⟩
    exact wd_le S x y l h1 h2

end wd

namespace Dat

variable {G I : Type} [Group G] [MulAction G I]

def fwd (D : Dat G I) (g : G) (U : I) (f : Tr (D.ρ U)) : Tr (D.ρ (g • U)) :=
  ⟨fun x => f.1 (g⁻¹ * x), fun x y => by
    have := D.inv g U (g⁻¹ * x) (g⁻¹ * y)
    rw [mul_inv_cancel_left, mul_inv_cancel_left] at this
    rw [this]; exact f.lb _ _, fun x => by
    obtain ⟨y, hy⟩ := f.2.2 (g⁻¹ * x)
    refine ⟨g * y, ?_⟩
    have := D.inv g U (g⁻¹ * x) y
    rw [mul_inv_cancel_left] at this
    rw [this]
    show f.1 (g⁻¹ * x) + f.1 (g⁻¹ * (g * y)) = _
    rw [inv_mul_cancel_left]
    exact hy⟩

def bwd (D : Dat G I) (g : G) (U : I) (f : Tr (D.ρ (g • U))) : Tr (D.ρ U) :=
  ⟨fun x => f.1 (g * x), fun x y => by
    rw [← D.inv g U x y]; exact f.lb _ _, fun x => by
    obtain ⟨y, hy⟩ := f.2.2 (g * x)
    refine ⟨g⁻¹ * y, ?_⟩
    rw [← D.inv g U x, mul_inv_cancel_left]
    show f.1 (g * x) + f.1 (g * (g⁻¹ * y)) = _
    rw [mul_inv_cancel_left]
    exact hy⟩

noncomputable def mv (D : Dat G I) (g : G) (U : I) : Tr (D.ρ U) ≃ᵢ Tr (D.ρ (g • U)) where
  toFun := D.fwd g U
  invFun := D.bwd g U
  left_inv f := by
    apply Subtype.ext
    funext x
    show f.1 (g⁻¹ * (g * x)) = _
    rw [inv_mul_cancel_left]
  right_inv f := by
    apply Subtype.ext
    funext x
    show f.1 (g * (g⁻¹ * x)) = _
    rw [mul_inv_cancel_left]
  isometry_toFun := by
    apply Isometry.of_dist_eq
    intro f f'
    apply le_antisymm
    · apply Tr.ds_le
      intro x
      exact Tr.le_ds f f' _
    · apply Tr.ds_le
      intro x
      have := Tr.le_ds (D.fwd g U f) (D.fwd g U f') (g * x)
      have e : ∀ k : Tr (D.ρ U), (D.fwd g U k).1 (g * x) = k.1 x := by
        intro k
        show k.1 (g⁻¹ * (g * x)) = _
        rw [inv_mul_cancel_left]
      rw [e, e] at this
      exact this

noncomputable def H (D : Dat G I) (d : G → G → ℝ) : Hierarchy G I where
  d := d
  C U := ⟨Tr (D.ρ U), inferInstance⟩
  proj U x := Tr.pt (D.ρ U) x
  orth := D.orth
  center U V := Tr.pt (D.ρ V) (D.c U)
  down W V f := Tr.pt (D.ρ V) (Classical.choose (Tr.near (ρ := D.ρ W) f))
  move g U := D.mv g U

variable [PartialOrder I]

omit [PartialOrder I] in
theorem pd_eq (D : Dat G I) (d) (U : I) (x y : G) : (D.H d).pd U x y = (D.ρ U).r x y :=
  Tr.dist_pt_pt x y

def HC (D : Dat G I) (U V : I) : Prop :=
  U < V ∨ (¬ U ≤ V ∧ ¬ V ≤ U ∧ (U, V) ∉ D.orth)

omit [PartialOrder I] in
theorem sig (D : Dat G I) {U V : I} (h : U = V) (f : Tr (D.ρ U)) (f' : Tr (D.ρ V))
    (hf : ∀ x, f.1 x = f'.1 x) : (⟨U, f⟩ : Σ V, Tr (D.ρ V)) = ⟨V, f'⟩ := by
  subst h
  congr 1
  exact Subtype.ext (funext hf)

structure Good (D : Dat G I) (S : Finset G) : Prop where
  sy : ∀ x ∈ S, x⁻¹ ∈ S
  gen : ∀ g : G, ∃ l : List G, (∀ a ∈ l, a ∈ S) ∧ l.prod = g
  lip : ∀ U, ∀ x, ∀ s ∈ S, (D.ρ U).r x (x * s) ≤ 1
  uniq : ∀ r : ℝ, 0 ≤ r → ∃ t : ℝ, ∀ x y, t ≤ wd S x y → ∃ U, r ≤ (D.ρ U).r x y
  top : ∃ T : I, ∀ U, U ≤ T
  chain : ∀ s : Finset I, IsChain (· ≤ ·) (s : Set I) → s.card ≤ 10
  osy : ∀ U V, (U, V) ∈ D.orth → (V, U) ∈ D.orth ∧ ¬ U ≤ V
  one : ∀ U V W, U ≤ V → (V, W) ∈ D.orth → (U, W) ∈ D.orth
  cont : ∀ T U, U ≤ T → (∃ V, V ≤ T ∧ (V, U) ∈ D.orth) →
    ∃ W, W < T ∧ ∀ V, V ≤ T → (V, U) ∈ D.orth → V ≤ W
  beh : ∀ U V, ¬ U ≤ V → ¬ V ≤ U → (U, V) ∉ D.orth → ∀ x,
    (D.ρ V).r x (D.c U) ≤ 1 ∨ (D.ρ U).r x (D.c V) ≤ 1
  bgi : ∀ V W, V < W → ∀ x y, (D.ρ V).r x y ≤ 1 ∨
    (D.ρ W).r x (D.c V) + (D.ρ W).r (D.c V) y ≤ (D.ρ W).r x y
  cen : ∀ U V W, U ≤ V → D.HC V W → D.HC U W → (D.ρ W).r (D.c U) (D.c V) ≤ 1
  ll : ∀ W x y, ∃ s : Finset I, (s.card : ℝ) ≤ (D.ρ W).r x y + 2 ∧
    (∀ T ∈ s, T < W ∧ (D.ρ W).r x (D.c T) ≤ (D.ρ W).r x y) ∧
    ∀ U, U < W → 1 ≤ (D.ρ U).r x y → ∃ T ∈ s, U ≤ T
  real : ∀ s : Finset I, (s : Set I).Pairwise (fun U V => (U, V) ∈ D.orth) → ∀ p : I → G,
    ∃ x : G, ∀ U ∈ s, (D.ρ U).r x (p U) ≤ 1 ∧ ∀ W, D.HC U W → (D.ρ W).r x (D.c U) ≤ 1
  orb : ∃ s : Finset I, ∀ U : I, ∃ V ∈ s, ∃ g : G, g • V = U
  eqv : ∀ (g : G) U V, (g • U ≤ g • V ↔ U ≤ V) ∧
    ((g • U, g • V) ∈ D.orth ↔ (U, V) ∈ D.orth)
  ceq : ∀ (g : G) U V, D.HC U V → (D.ρ (g • V)).r (g * D.c U) (D.c (g • U)) ≤ 1

theorem lipl {D : Dat G I} {S : Finset G} (h : D.Good S) (U : I) (l : List G) :
    ∀ x, (∀ a ∈ l, a ∈ S) → (D.ρ U).r x (x * l.prod) ≤ l.length := by
  induction l with
  | nil => intro x _; simp [(D.ρ U).self]
  | cons s l ih =>
    intro x hl
    have h1 := h.lip U x s (hl s (by simp))
    have h2 := ih (x * s) (fun a ha => hl a (by simp [ha]))
    have h3 := Tr.tri (D.ρ U) x (x * s) (x * (s :: l).prod)
    rw [List.prod_cons, ← mul_assoc] at h3 ⊢
    rw [List.length_cons]
    push_cast
    linarith

theorem isHHG {D : Dat G I} {S : Finset G} (h : D.Good S) : (D.H (wd S)).IsHHG := by
  have pdd : ∀ U x y, dist (α := Tr (D.ρ U)) (Tr.pt _ x) (Tr.pt _ y) = (D.ρ U).r x y :=
    fun U x y => Tr.dist_pt_pt x y
  refine ⟨wd_word S h.sy h.gen, ?_, 10, by norm_num, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    ?_, ?_, ?_, ⟨h.orb, h.eqv, ?_, ?_, ?_⟩⟩
  · intro r hr
    obtain ⟨t, ht⟩ := h.uniq r hr
    refine ⟨t, fun x y hxy => ?_⟩
    obtain ⟨U, hU⟩ := ht x y hxy
    exact ⟨U, by rw [pd_eq]; exact hU⟩
  · intro U
    obtain ⟨h1, h2⟩ := Tr.hyp (ρ := D.ρ U)
    exact ⟨h1, fun o x y z => (h2 o x y z).trans (add_le_add le_rfl (by norm_num))⟩
  · intro U x y
    rw [pd_eq]
    obtain ⟨l, h1, h2, h3⟩ := wd_spec S h.gen x y
    have h4 := lipl h U l x h1
    rw [h2, mul_inv_cancel_left] at h4
    show _ ≤ 10 * wd S x y + 10
    rw [h3]
    have : (0:ℝ) ≤ l.length := Nat.cast_nonneg _
    linarith
  · intro U z
    obtain ⟨x, hx⟩ := Tr.near (ρ := D.ρ U) z
    refine ⟨x, ?_⟩
    let z' : Tr (D.ρ U) := z
    show dist (Tr.pt _ x) z' ≤ 10
    rw [dist_comm, Tr.dist_pt]
    have hx' : z'.1 x ≤ 1 := hx
    linarith
  · intro _; exact h.top
  · intro s hs
    exact_mod_cast h.chain s hs
  · exact h.osy
  · exact h.one
  · exact h.cont
  · intro U V hUV x
    show min (dist (α := Tr (D.ρ V)) (Tr.pt _ x) (Tr.pt _ _))
      (dist (α := Tr (D.ρ U)) (Tr.pt _ x) (Tr.pt _ _)) ≤ 10
    rw [pdd, pdd]
    rcases h.beh U V hUV.1 hUV.2.1 hUV.2.2 x with h1 | h1
    · apply min_le_of_left_le; linarith
    · apply min_le_of_right_le; linarith
  · intro V W hVW x
    show min (dist (α := Tr (D.ρ W)) (Tr.pt _ x) (Tr.pt _ _))
      (dist (α := Tr (D.ρ V)) (Tr.pt _ x) (Tr.pt _ _)) ≤ 10
    rw [pdd, pdd]
    have hy := Classical.choose_spec (Tr.near (ρ := D.ρ W) (Tr.pt _ x))
    set y := Classical.choose (Tr.near (ρ := D.ρ W) (Tr.pt _ x)) with hyd
    have hy' : (D.ρ W).r x y ≤ 1 := hy
    rcases h.bgi V W hVW x y with h1 | h1
    · apply min_le_of_right_le
      exact h1.trans (by norm_num)
    · apply min_le_of_left_le
      have := (D.ρ W).nonneg (D.c V) y
      linarith
  · intro U V W hUV h1 h2
    show dist (α := Tr (D.ρ W)) (Tr.pt _ _) (Tr.pt _ _) ≤ 10
    rw [pdd]
    exact (h.cen U V W hUV h1 h2).trans (by norm_num)
  · intro W x y
    obtain ⟨s, h1, h2, h3⟩ := h.ll W x y
    have h0 := (D.ρ W).nonneg x y
    show ∃ s : Finset I, _
    simp only [pd_eq]
    refine ⟨s, by linarith, fun T hT => ⟨(h2 T hT).1, ?_⟩, fun U hU hE => h3 U hU (by linarith)⟩
    show dist (α := Tr (D.ρ W)) (Tr.pt _ _) (Tr.pt _ _) ≤ _
    rw [pdd]
    linarith [(h2 T hT).2]
  · intro V W hVW L hL γ hγ hE
    show dist (α := Tr (D.ρ V)) (Tr.pt _ _) (Tr.pt _ _) ≤ 10
    rw [pdd]
    have hx := Classical.choose_spec (Tr.near (ρ := D.ρ W) (γ 0))
    have hy := Classical.choose_spec (Tr.near (ρ := D.ρ W) (γ L))
    set x := Classical.choose (Tr.near (ρ := D.ρ W) (γ 0)) with hxd
    set y := Classical.choose (Tr.near (ρ := D.ρ W) (γ L)) with hyd
    rcases h.bgi V W hVW x y with h1 | h1
    · exact h1.trans (by norm_num)
    · exfalso
      let v : Tr (D.ρ W) := Tr.pt _ (D.c V)
      let f : Tr (D.ρ W) := γ 0
      let g : Tr (D.ρ W) := γ L
      have m0 : (0:ℝ) ∈ Set.Icc 0 L := ⟨le_rfl, hL⟩
      have mL : L ∈ Set.Icc 0 L := ⟨hL, le_rfl⟩
      have hfg : dist f g = L := by
        have := hγ 0 m0 L mL
        rw [zero_sub, abs_neg, abs_of_nonneg hL] at this
        exact this
      have a1 := Tr.dist_ge f g x y
      have a1' := f.lb x y
      have a2 : dist f v ≤ dist f (Tr.pt _ x) + dist (Tr.pt _ x) v := dist_triangle _ _ _
      have a3 : dist g v ≤ dist g (Tr.pt _ y) + dist (Tr.pt _ y) v := dist_triangle _ _ _
      rw [Tr.dist_pt f x, Tr.dist_pt_pt] at a2
      rw [Tr.dist_pt g y, Tr.dist_pt_pt] at a3
      have a4 : ∀ t ∈ Set.Icc 0 L, dist (α := Tr (D.ρ W)) (γ t) v + dist f g ≤
          max (t + dist g v) ((L - t) + dist f v) := by
        intro t ht
        have b1 : dist (α := Tr (D.ρ W)) (γ t) f = t := by
          have := hγ t ht 0 m0
          rw [sub_zero, abs_of_nonneg ht.1] at this
          exact this
        have b2 : dist (α := Tr (D.ρ W)) (γ t) g = L - t := by
          have := hγ t ht L mL
          rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.2])] at this
          exact this
        have := Tr.four (ρ := D.ρ W) (γ t) v f g
        rw [b1, b2, dist_comm v g, dist_comm v f] at this
        exact this
      have a5 : ∀ t ∈ Set.Icc 0 L, 10 < dist (α := Tr (D.ρ W)) (γ t) v := hE
      rw [hfg] at a1 a4
      have hx' : f.1 x ≤ 1 := hx
      have hy' : g.1 y ≤ 1 := hy
      have e1 : (D.ρ W).r y (D.c V) = (D.ρ W).r (D.c V) y := (D.ρ W).symm _ _
      have a6 : dist f v + dist g v ≤ L + 4 := by linarith
      have n1 : 0 ≤ dist f v := dist_nonneg
      have n2 : 0 ≤ dist g v := dist_nonneg
      rcases le_total (dist f v) L with h2 | h2
      · have b := a5 _ ⟨n1, h2⟩
        rcases le_max_iff.1 (a4 _ ⟨n1, h2⟩) with h3 | h3 <;> linarith
      · have b := a5 _ mL
        rcases le_max_iff.1 (a4 _ mL) with h3 | h3 <;> linarith
  · intro s hs p
    have hp : ∀ U, ∃ x, (p U : Tr (D.ρ U)).1 x ≤ 1 := fun U => Tr.near (ρ := D.ρ U) (p U)
    choose q hq using hp
    obtain ⟨x, hx⟩ := h.real s hs q
    refine ⟨x, fun U hU => ⟨?_, fun W hW => ?_⟩⟩
    · let z : Tr (D.ρ U) := p U
      show dist (Tr.pt _ x) z ≤ 10
      have a1 : dist (Tr.pt _ x) z ≤
        dist (Tr.pt _ x) (Tr.pt _ (q U)) + dist (Tr.pt _ (q U)) z := dist_triangle _ _ _
      rw [pdd, dist_comm (Tr.pt _ (q U)) z, Tr.dist_pt] at a1
      have hz : z.1 (q U) ≤ 1 := hq U
      linarith [(hx U hU).1]
    · show dist (α := Tr (D.ρ W)) (Tr.pt _ _) (Tr.pt _ _) ≤ _
      rw [pdd]
      exact ((hx U hU).2 W hW).trans (by norm_num)
  · intro g g' U x
    apply sig D (mul_smul g g' U)
    intro y
    show (x : Tr (D.ρ U)).1 ((g * g')⁻¹ * y) = (x : Tr (D.ρ U)).1 (g'⁻¹ * (g⁻¹ * y))
    rw [mul_inv_rev, mul_assoc]
  · intro g U x
    show dist (α := Tr (D.ρ (g • U))) (D.fwd g U (Tr.pt _ x)) (Tr.pt _ (g * x)) ≤ 10
    rw [Tr.dist_pt]
    show (D.ρ U).r x (g⁻¹ * (g * x)) ≤ 10
    rw [inv_mul_cancel_left, (D.ρ U).self]
    norm_num
  · intro g U V hUV
    show dist (α := Tr (D.ρ (g • V))) (D.fwd g V (Tr.pt _ (D.c U))) (Tr.pt _ (D.c (g • U))) ≤ 10
    rw [Tr.dist_pt]
    show (D.ρ V).r (D.c U) (g⁻¹ * (D.c (g • U))) ≤ 10
    rw [← D.inv g, mul_inv_cancel_left]
    exact (h.ceq g U V hUV).trans (by norm_num)

end Dat

end OMA
namespace OMA

open FreeGroup

abbrev L := Bool × Bool
abbrev F := FreeGroup Bool

def ell (w : Bool → ℕ) (l : List L) : ℕ := (l.map fun x => w x.1).sum

theorem ell_nil (w) : ell w [] = 0 := rfl

theorem ell_cons (w) (x : L) (l : List L) : ell w (x :: l) = w x.1 + ell w l := by simp [ell]

theorem ell_append (w) (l l' : List L) : ell w (l ++ l') = ell w l + ell w l' := by simp [ell]

theorem ell_inv (w) (l : List L) : ell w (invRev l) = ell w l := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [invRev_cons, ell_append, ih, ell_cons]; simp [ell, invRev, add_comm]

theorem ell_sub (w) {l l' : List L} (h : l.Sublist l') : ell w l ≤ ell w l' := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih => rw [ell_cons]; omega
  | cons_cons a _ ih => rw [ell_cons, ell_cons]; omega

theorem lcp (u v : List L) : ∃ p u' v', u = p ++ u' ∧ v = p ++ v' ∧
    ∀ x ∈ u'.head?, ∀ y ∈ v'.head?, x ≠ y := by
  induction u generalizing v with
  | nil => exact ⟨[], [], v, rfl, rfl, by simp⟩
  | cons x u ih =>
    cases v with
    | nil => exact ⟨[], x :: u, [], rfl, rfl, by simp⟩
    | cons y v =>
      by_cases h : x = y
      · subst h
        obtain ⟨p, u', v', h1, h2, h3⟩ := ih v
        exact ⟨x :: p, u', v', by rw [h1]; rfl, by rw [h2]; rfl, h3⟩
      · refine ⟨[], x :: u, y :: v, rfl, rfl, ?_⟩
        simpa using h

theorem red_inv {l : List L} (h : IsReduced l) : IsReduced (invRev l) := by
  rw [isReduced_iff_reduce_eq, reduce_invRev, h.reduce_eq]

theorem W_mk {l : List L} (h : IsReduced l) : (FreeGroup.mk l).toWord = l := by
  rw [toWord_mk, h.reduce_eq]

theorem red_sub {l l' : List L} (h : FreeGroup.IsReduced l') (hs : l <:+: l') :
    FreeGroup.IsReduced l := by
  obtain ⟨s, t, rfl⟩ := hs
  unfold FreeGroup.IsReduced at h ⊢
  rw [List.isChain_append, List.isChain_append] at h
  exact h.1.2.1

theorem red_app {u v : List L} (hu : IsReduced u) (hv : IsReduced v)
    (h : ∀ x ∈ u.head?, ∀ y ∈ v.head?, x ≠ y) : IsReduced (invRev u ++ v) := by
  have hu' := red_inv hu
  unfold FreeGroup.IsReduced at hu' hv ⊢
  rw [List.isChain_append]
  refine ⟨hu', hv, ?_⟩
  cases u with
  | nil => simp [invRev]
  | cons a u =>
    intro x hx y hy hxy
    have : x = (a.1, !a.2) := by
      rw [invRev_cons] at hx
      simpa [invRev, eq_comm] using hx
    have h2 := h a (by simp) y hy
    subst this
    by_contra h3
    apply h2
    apply Prod.ext
    · exact hxy
    · revert h3
      show ¬ (!a.2) = y.2 → _
      cases a.2 <;> cases y.2 <;> simp

theorem D (g h : F) : ∃ p u v, g.toWord = p ++ u ∧ h.toWord = p ++ v ∧
    (g⁻¹ * h).toWord = invRev u ++ v := by
  obtain ⟨p, u, v, h1, h2, h3⟩ := lcp g.toWord h.toWord
  refine ⟨p, u, v, h1, h2, ?_⟩
  have hu : IsReduced u := red_sub (isReduced_toWord (x := g)) (h1 ▸ (List.suffix_append p u).isInfix)
  have hv : IsReduced v := red_sub (isReduced_toWord (x := h)) (h2 ▸ (List.suffix_append p v).isInfix)
  have : g⁻¹ * h = FreeGroup.mk (invRev u ++ v) := by
    conv_lhs => rw [← mk_toWord (x := g), ← mk_toWord (x := h), h1, h2]
    rw [← mul_mk, ← mul_mk, ← mul_mk, ← inv_mk]
    group
  rw [this, W_mk (red_app hu hv h3)]

def N (w : Bool → ℕ) (g : F) : ℕ := ell w g.toWord

theorem N_one (w) : N w 1 = 0 := by simp [N, ell]

theorem N_inv (w) (g : F) : N w g⁻¹ = N w g := by rw [N, toWord_inv, ell_inv]; rfl

theorem N_mul (w) (g h : F) : N w (g * h) ≤ N w g + N w h := by
  unfold N
  rw [← ell_append]
  exact ell_sub w (toWord_mul_sublist g h)

theorem N_mk (w) (l : List L) : N w (FreeGroup.mk l) ≤ ell w l := by
  unfold N
  rw [toWord_mk]
  have : (reduce l).Sublist l := by
    have := (reduce.red (L := l)).sublist
    exact this
  exact ell_sub w this

theorem N_four (w) (x y z : F) :
    N w (x⁻¹ * y) + N w z ≤ max (N w (x⁻¹ * z) + N w y) (N w x + N w (y⁻¹ * z)) := by
  obtain ⟨p, u, v, h1, h2, h3⟩ := D x z
  obtain ⟨q, u', v', h4, h5, h6⟩ := D y z
  have a1 : N w (x⁻¹ * z) = ell w u + ell w v := by unfold N; rw [h3, ell_append, ell_inv]
  have a2 : N w (y⁻¹ * z) = ell w u' + ell w v' := by unfold N; rw [h6, ell_append, ell_inv]
  have a3 : N w x = ell w p + ell w u := by unfold N; rw [h1, ell_append]
  have a4 : N w y = ell w q + ell w u' := by unfold N; rw [h4, ell_append]
  have a5 : N w z = ell w p + ell w v := by unfold N; rw [h2, ell_append]
  have a6 : N w z = ell w q + ell w v' := by unfold N; rw [h5, ell_append]
  have key : ∀ (c s t : List L), x.toWord = c ++ s → y.toWord = c ++ t →
      N w (x⁻¹ * y) ≤ ell w s + ell w t := by
    intro c s t e1 e2
    have : x⁻¹ * y = (FreeGroup.mk s)⁻¹ * FreeGroup.mk t := by
      conv_lhs => rw [← mk_toWord (x := x), ← mk_toWord (x := y), e1, e2]
      rw [← mul_mk, ← mul_mk]
      group
    rw [this]
    refine (N_mul w _ _).trans ?_
    rw [N_inv]
    exact add_le_add (N_mk w s) (N_mk w t)
  rcases List.prefix_or_prefix_of_prefix (h2 ▸ List.prefix_append p v : p <+: z.toWord)
    (h5 ▸ List.prefix_append q v' : q <+: z.toWord) with ⟨r, hr⟩ | ⟨r, hr⟩
  · have := key p u (r ++ u') h1 (by rw [h4, ← hr, List.append_assoc])
    have e : ell w q = ell w p + ell w r := by rw [← hr, ell_append]
    rw [ell_append] at this
    apply le_max_of_le_left
    omega
  · have := key q (r ++ u) u' (by rw [h1, ← hr, List.append_assoc]) h4
    have e : ell w p = ell w q + ell w r := by rw [← hr, ell_append]
    rw [ell_append] at this
    apply le_max_of_le_right
    omega

theorem cut (w) (hw : ∀ b, w b ≤ 1) (l : List L) : ∀ t : ℝ, 0 ≤ t → t ≤ ell w l →
    ∃ p q, l = p ++ q ∧ |(ell w p : ℝ) - t| ≤ 1 := by
  induction l with
  | nil =>
    intro t h0 h1
    simp only [ell_nil, Nat.cast_zero] at h1
    exact ⟨[], [], rfl, by simp [ell_nil, le_antisymm h1 h0]⟩
  | cons x l ih =>
    intro t h0 h1
    rcases le_total t 1 with h | h
    · refine ⟨[], x :: l, rfl, ?_⟩
      rw [ell_nil, abs_le]
      constructor <;> push_cast <;> linarith
    · have h2 : (w x.1 : ℝ) ≤ 1 := by exact_mod_cast hw x.1
      rw [ell_cons] at h1
      push_cast at h1
      obtain ⟨p, q, h3, h4⟩ := ih (t - w x.1) (by linarith) (by linarith)
      refine ⟨x :: p, q, by rw [h3]; rfl, ?_⟩
      rw [ell_cons]
      push_cast
      rwa [show (w x.1 : ℝ) + ell w p - t = ell w p - (t - w x.1) by ring]

abbrev GG := F × Multiplicative ℤ

noncomputable def tpW (w : Bool → ℕ) (hw : ∀ b, w b ≤ 1) : TP GG where
  r x y := (N w (x.1⁻¹ * y.1) : ℝ)
  self x := by rw [inv_mul_cancel, N_one]; simp
  symm x y := by rw [← N_inv w (x.1⁻¹ * y.1)]; simp
  nonneg x y := Nat.cast_nonneg _
  four x y z t := by
    have h := N_four w (t.1⁻¹ * x.1) (t.1⁻¹ * y.1) (t.1⁻¹ * z.1)
    have e : ∀ a b : F, (t.1⁻¹ * a)⁻¹ * (t.1⁻¹ * b) = a⁻¹ * b := by intro a b; group
    rw [e, e, e] at h
    have s : ∀ a : F, N w (a⁻¹ * t.1) = N w (t.1⁻¹ * a) := by
      intro a; rw [← N_inv]; congr 1; group
    rw [s z.1, s x.1, s y.1]
    exact_mod_cast h
  path x y t h0 h1 := by
    obtain ⟨p, q, h2, h3⟩ := cut w hw _ t h0 h1
    have hr := isReduced_toWord (x := x.1⁻¹ * y.1)
    have hp : IsReduced p := red_sub hr (h2 ▸ (List.prefix_append p q).isInfix)
    have hq : IsReduced q := red_sub hr (h2 ▸ (List.suffix_append p q).isInfix)
    have e1 : N w (x.1⁻¹ * (x.1 * FreeGroup.mk p)) = ell w p := by
      rw [inv_mul_cancel_left, N, W_mk hp]
    have e2 : N w ((x.1 * FreeGroup.mk p)⁻¹ * y.1) = ell w q := by
      have : (x.1 * FreeGroup.mk p)⁻¹ * y.1 = FreeGroup.mk q := by
        rw [mul_inv_rev, mul_assoc, ← mk_toWord (x := x.1⁻¹ * y.1), h2, ← mul_mk]
        group
      rw [this, N, W_mk hq]
    refine ⟨(x.1 * FreeGroup.mk p, 1), ?_, ?_⟩
    · show ((N w (x.1⁻¹ * (x.1 * FreeGroup.mk p)) : ℕ) : ℝ) +
        ((N w ((x.1 * FreeGroup.mk p)⁻¹ * y.1) : ℕ) : ℝ) = ((N w _ : ℕ) : ℝ)
      rw [e1, e2]
      conv_rhs => rw [N, h2, ell_append]
      push_cast; rfl
    · show |((N w (x.1⁻¹ * (x.1 * FreeGroup.mk p)) : ℕ) : ℝ) - t| ≤ 1
      rw [e1]; exact h3

noncomputable def tpZ {G : Type} (φ : G → ℤ)
    (hφ : ∀ x y m, min (φ x) (φ y) ≤ m → m ≤ max (φ x) (φ y) → ∃ z, φ z = m) : TP G where
  r x y := ((φ x - φ y).natAbs : ℝ)
  self x := by simp
  symm x y := by congr 1; omega
  nonneg x y := Nat.cast_nonneg _
  four x y z t := by
    have : (φ x - φ y).natAbs + (φ z - φ t).natAbs ≤
      max ((φ x - φ z).natAbs + (φ y - φ t).natAbs) ((φ x - φ t).natAbs + (φ y - φ z).natAbs) := by
      omega
    exact_mod_cast this
  path x y t h0 h1 := by
    have h2 : ⌊t⌋₊ ≤ (φ x - φ y).natAbs := by
      have := Nat.floor_le h0
      exact_mod_cast this.trans h1
    have : ∃ m : ℤ, (min (φ x) (φ y) ≤ m ∧ m ≤ max (φ x) (φ y)) ∧ (φ x - m).natAbs = ⌊t⌋₊ ∧
        (φ x - m).natAbs + (m - φ y).natAbs = (φ x - φ y).natAbs := by
      rcases le_total (φ x) (φ y) with h | h
      · exact ⟨φ x + ⌊t⌋₊, by omega, by omega, by omega⟩
      · exact ⟨φ x - ⌊t⌋₊, by omega, by omega, by omega⟩
    obtain ⟨m, ⟨a1, a2⟩, a3, a4⟩ := this
    obtain ⟨z, hz⟩ := hφ x y m a1 a2
    refine ⟨z, ?_, ?_⟩
    · rw [hz]; exact_mod_cast a4
    · rw [hz, a3, abs_le]
      have b1 := Nat.floor_le h0
      have b2 := Nat.lt_floor_add_one t
      constructor <;> linarith

end OMA
namespace OMA

open FreeGroup

def A : List L → ℤ
  | [] => 0
  | x :: l => if x.1 then (if x.2 then 1 else -1) + A l else 0

def wB : Bool → ℕ := fun b => if b then 0 else 1

def wT : Bool → ℕ := fun _ => 1

theorem A_app (l l' : List L) : A (l ++ l') = if ell wB l = 0 then A l + A l' else A l := by
  induction l with
  | nil => simp [ell_nil, A]
  | cons x l ih =>
    obtain ⟨b, e⟩ := x
    cases b
    · simp [A, ell_cons, wB]
    · rw [ell_cons, List.cons_append]
      simp only [A, wB, ih]
      split_ifs <;> simp_all <;> ring

noncomputable def AA (g : F) : ℤ := A g.toWord

abbrev NB (g : F) : ℕ := N wB g

theorem BG (g h : F) : AA g = AA h ∨ NB g + NB h ≤ NB (g⁻¹ * h) := by
  obtain ⟨p, u, v, h1, h2, h3⟩ := D g h
  by_cases hp : ell wB p = 0
  · right
    unfold NB N
    rw [h1, h2, h3, ell_append, ell_append, ell_append, ell_inv]
    omega
  · left
    unfold AA
    rw [h1, h2, A_app, A_app, if_neg hp, if_neg hp]

theorem AA_a (z : F) : AA (of true * z) = 1 + AA z := by
  have : (of true * z).toWord = reduce ((true, true) :: z.toWord) := by
    rw [toWord_mul, toWord_of]; rfl
  unfold AA
  rw [this, reduce.cons, reduce_toWord]
  cases h : z.toWord with
  | nil => simp [A]
  | cons y t =>
    obtain ⟨b, e⟩ := y
    cases b <;> cases e <;> simp [A]

theorem AA_z (k : ℤ) : ∀ z : F, AA (of true ^ k * z) = k + AA z := by
  induction k using Int.induction_on with
  | zero => intro z; simp
  | succ i ih =>
    intro z
    rw [add_comm (i : ℤ) 1, zpow_one_add, mul_assoc, AA_a, ih]; ring
  | pred i ih =>
    intro z
    have h := AA_a (of true ^ (-(i:ℤ) - 1) * z)
    rw [← mul_assoc, ← zpow_one_add, show (1 + (-(i:ℤ) - 1)) = -i by ring, ih] at h
    linarith

theorem AA_zpow (k : ℤ) : AA (of true ^ k) = k := by
  have := AA_z k 1
  rw [mul_one] at this
  rw [this]; simp [AA, A]

theorem NB_a : NB (of true) = 0 := by simp [NB, N, ell, wB]

theorem NB_zpow (k : ℤ) : NB (of true ^ k) = 0 := by
  induction k using Int.induction_on with
  | zero => simp [NB, N_one]
  | succ i ih =>
    have := N_mul wB (of true ^ (i:ℤ)) (of true)
    rw [← zpow_add_one] at this
    have h := NB_a
    unfold NB at *
    omega
  | pred i ih =>
    have := N_mul wB (of true ^ (-(i:ℤ))) (of true)⁻¹
    rw [N_inv, ← zpow_sub_one] at this
    have h := NB_a
    unfold NB at *
    omega

theorem mk_zp (l : List L) (h : ell wB l = 0) : ∃ k : ℤ, FreeGroup.mk l = of true ^ k := by
  induction l with
  | nil => exact ⟨0, rfl⟩
  | cons x l ih =>
    rw [ell_cons] at h
    obtain ⟨k, hk⟩ := ih (by omega)
    obtain ⟨b, e⟩ := x
    cases b
    · simp [wB] at h
    · have : FreeGroup.mk ((true, e) :: l) = FreeGroup.mk [(true, e)] * FreeGroup.mk l := by
        rw [mul_mk]; rfl
      rw [this, hk]
      cases e
      · refine ⟨-1 + k, ?_⟩
        rw [zpow_add, zpow_neg_one]; rfl
      · refine ⟨1 + k, ?_⟩
        rw [zpow_add, zpow_one]; rfl

theorem NB_zero (g : F) (h : NB g = 0) : ∃ k : ℤ, g = of true ^ k := by
  obtain ⟨k, hk⟩ := mk_zp g.toWord h
  exact ⟨k, by rw [← hk, mk_toWord]⟩

theorem NB_r (g : F) (k : ℤ) : NB (g * of true ^ k) = NB g := by
  have h1 := N_mul wB g (of true ^ k)
  have h2 := N_mul wB (g * of true ^ k) (of true ^ (-k))
  have h3 := NB_zpow k
  have h4 := NB_zpow (-k)
  rw [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one] at h2
  unfold NB at *
  omega

theorem NB_l (g : F) (k : ℤ) : NB (of true ^ k * g) = NB g := by
  have := NB_r g⁻¹ (-k)
  unfold NB at *
  rw [← N_inv, N_inv wB g, mul_inv_rev, inv_inv, zpow_neg, inv_inv] at this
  exact this

abbrev ZA : Subgroup F := Subgroup.zpowers (of true)

abbrev Q := F ⧸ ZA

theorem Q_eq {u v : F} : (QuotientGroup.mk u : Q) = QuotientGroup.mk v ↔ ∃ k : ℤ, v = u * of true ^ k := by
  rw [QuotientGroup.eq, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, by rw [hk]; group⟩
  · rintro ⟨k, rfl⟩; exact ⟨k, by group⟩

noncomputable def rp (c : Q) : F := Quotient.out c

theorem rp_mk (c : Q) : (QuotientGroup.mk (rp c) : Q) = c := Quotient.out_eq c

theorem rp_ne {c c' : Q} (h : c ≠ c') : 0 < NB ((rp c)⁻¹ * rp c') := by
  by_contra h0
  obtain ⟨k, hk⟩ := NB_zero _ (by omega : NB ((rp c)⁻¹ * rp c') = 0)
  apply h
  rw [← rp_mk c, ← rp_mk c', Q_eq]
  exact ⟨k, by rw [← hk]; group⟩

theorem NB_sym (g h : F) : NB (g⁻¹ * h) = NB (h⁻¹ * g) := by
  unfold NB; rw [← N_inv]; congr 1; group

theorem beh {c c' : Q} (h : c ≠ c') (x : F) :
    AA ((rp c')⁻¹ * x) = AA ((rp c')⁻¹ * rp c) ∨ AA ((rp c)⁻¹ * x) = AA ((rp c)⁻¹ * rp c') := by
  have e : ∀ u a b : F, (u⁻¹ * a)⁻¹ * (u⁻¹ * b) = a⁻¹ * b := by intro u a b; group
  rcases BG ((rp c')⁻¹ * x) ((rp c')⁻¹ * rp c) with h1 | h1
  · exact Or.inl h1
  rcases BG ((rp c)⁻¹ * x) ((rp c)⁻¹ * rp c') with h2 | h2
  · exact Or.inr h2
  exfalso
  rw [e] at h1 h2
  have := rp_ne h
  have s1 := NB_sym (rp c') (rp c)
  have s2 := NB_sym (rp c') x
  have s3 := NB_sym (rp c) x
  omega

theorem line_const {c c' : Q} (h : c ≠ c') (x : F) (hx : (QuotientGroup.mk x : Q) = c) :
    AA ((rp c')⁻¹ * x) = AA ((rp c')⁻¹ * rp c) := by
  have e : ∀ u a b : F, (u⁻¹ * a)⁻¹ * (u⁻¹ * b) = a⁻¹ * b := by intro u a b; group
  rcases BG ((rp c')⁻¹ * x) ((rp c')⁻¹ * rp c) with h1 | h1
  · exact h1
  exfalso
  rw [e] at h1
  rw [← rp_mk c, Q_eq] at hx
  obtain ⟨k, hk⟩ := hx
  have h2 : NB (x⁻¹ * rp c) = 0 := by rw [hk, inv_mul_cancel_left]; exact NB_zpow k
  have := rp_ne h
  have s1 := NB_sym (rp c') (rp c)
  omega

theorem rep (c : Q) (u : F) (hu : (QuotientGroup.mk u : Q) = c) (x y : F) :
    AA ((rp c)⁻¹ * x) - AA ((rp c)⁻¹ * y) = AA (u⁻¹ * x) - AA (u⁻¹ * y) := by
  rw [← rp_mk c, Q_eq] at hu
  obtain ⟨k, hk⟩ := hu
  have : ∀ x, (rp c)⁻¹ * x = of true ^ (-k) * (u⁻¹ * x) := by
    intro x; rw [← mul_assoc]; congr 1; rw [hk]; group
  rw [this, this, AA_z, AA_z]; ring

open Classical in
noncomputable def cos : List L → F → Finset Q
  | [], g => {QuotientGroup.mk g}
  | x :: l, g => insert (QuotientGroup.mk g) (cos l (g * FreeGroup.mk [x]))

theorem cos_self (l : List L) (g : F) : (QuotientGroup.mk g : Q) ∈ cos l g := by
  cases l <;> simp [cos]

theorem cos_card (l : List L) : ∀ g, (cos l g).card ≤ ell wB l + 1 := by
  classical
  induction l with
  | nil => intro g; simp [cos, ell_nil]
  | cons x l ih =>
    intro g
    have h := ih (g * FreeGroup.mk [x])
    rw [ell_cons]
    obtain ⟨b, e⟩ := x
    cases b
    · have := Finset.card_insert_le (QuotientGroup.mk g : Q) (cos l (g * FreeGroup.mk [(false, e)]))
      simp only [cos]
      have e1 : wB false = 1 := rfl
      convert this.trans (by omega : _ ≤ wB false + ell wB l + 1)
    · have hm : (QuotientGroup.mk g : Q) ∈ cos l (g * FreeGroup.mk [(true, e)]) := by
        have : (QuotientGroup.mk g : Q) = QuotientGroup.mk (g * FreeGroup.mk [(true, e)]) := by
          rw [Q_eq]
          obtain ⟨k, hk⟩ := mk_zp [(true, e)] rfl
          exact ⟨k, by rw [hk]⟩
        rw [this]
        exact cos_self _ _
      simp only [cos]
      rw [Finset.insert_eq_of_mem hm]
      omega

theorem cos_mem (l : List L) : ∀ g T, T ∈ cos l g →
    ∃ p q, l = p ++ q ∧ T = QuotientGroup.mk (g * FreeGroup.mk p) := by
  induction l with
  | nil =>
    intro g T h
    simp only [cos, Finset.mem_singleton] at h
    exact ⟨[], [], rfl, by rw [h, ← one_eq_mk, mul_one]⟩
  | cons x l ih =>
    intro g T h
    simp only [cos, Finset.mem_insert] at h
    rcases h with h | h
    · exact ⟨[], x :: l, rfl, by rw [h, ← one_eq_mk, mul_one]⟩
    · obtain ⟨p, q, h1, h2⟩ := ih _ _ h
      refine ⟨x :: p, q, by rw [h1]; rfl, ?_⟩
      rw [h2, mul_assoc, mul_mk]; rfl

theorem mem_cos (p : List L) : ∀ q g, (QuotientGroup.mk (g * FreeGroup.mk p) : Q) ∈ cos (p ++ q) g := by
  induction p with
  | nil => intro q g; rw [← one_eq_mk, mul_one]; exact cos_self _ _
  | cons x p ih =>
    intro q g
    simp only [List.cons_append, cos, Finset.mem_insert]
    right
    have := ih q (g * FreeGroup.mk [x])
    rw [mul_assoc, mul_mk] at this
    exact this

theorem on_path (g h : F) (c : Q) (hc : AA ((rp c)⁻¹ * g) ≠ AA ((rp c)⁻¹ * h)) :
    c ∈ cos (g⁻¹ * h).toWord g := by
  obtain ⟨p, u, v, h1, h2, h3⟩ := D ((rp c)⁻¹ * g) ((rp c)⁻¹ * h)
  rw [show ((rp c)⁻¹ * g)⁻¹ * ((rp c)⁻¹ * h) = g⁻¹ * h by group] at h3
  have hp : ell wB p = 0 := by
    by_contra hp
    apply hc
    unfold AA
    rw [h1, h2, A_app, A_app, if_neg hp, if_neg hp]
  obtain ⟨k, hk⟩ := mk_zp p hp
  have : c = QuotientGroup.mk (g * FreeGroup.mk (invRev u)) := by
    conv_lhs => rw [← rp_mk c]
    rw [Q_eq]
    refine ⟨k, ?_⟩
    rw [← inv_mk, ← hk]
    have : (rp c)⁻¹ * g = FreeGroup.mk p * FreeGroup.mk u := by
      rw [mul_mk, ← h1, mk_toWord]
    have h5 : g = rp c * (FreeGroup.mk p * FreeGroup.mk u) := by rw [← this]; group
    conv_lhs => rw [h5]
    group
  rw [h3]
  have h6 := mem_cos (invRev u) v g
  rw [← this] at h6
  exact h6

theorem run_sign (l : List L) : ∀ e, FreeGroup.IsReduced ((true, e) :: l) →
    0 < (if e then 1 else -1) * A ((true, e) :: l) := by
  induction l with
  | nil => intro e _; cases e <;> simp [A]
  | cons y l ih =>
    intro e h
    rw [isReduced_cons_cons] at h
    obtain ⟨b, e'⟩ := y
    cases b
    · cases e <;> simp [A]
    · have := ih e' h.2
      have h1 : e = e' := h.1 rfl
      subst h1
      cases e <;> simp [A] at this ⊢ <;> omega

theorem run (M : ℕ) (l : List L) : FreeGroup.IsReduced l →
    (∀ p e q, l = p ++ (false, e) :: q → (A q).natAbs ≤ M) →
    l.length ≤ ell wB l * (M + 1) + (A l).natAbs := by
  induction l with
  | nil => intro _ _; simp
  | cons x l ih =>
    intro hr h
    have hr' : FreeGroup.IsReduced l := red_sub hr (List.suffix_cons x l).isInfix
    have h1 := ih hr' (fun p e q hp => h (x :: p) e q (by rw [hp]; rfl))
    obtain ⟨b, e⟩ := x
    rw [ell_cons, List.length_cons, add_mul]
    cases b
    · have h2 := h [] e l rfl
      have h3 : A ((false, e) :: l) = 0 := rfl
      have h4 : wB false = 1 := rfl
      rw [h3, h4]
      omega
    · have h2 := run_sign l e hr
      have h4 : wB true = 0 := rfl
      have h3 : A ((true, e) :: l) = (if e then 1 else -1) + A l := rfl
      rw [h3] at h2 ⊢
      rw [h4]
      cases e <;> simp only [Bool.false_eq_true, if_true, if_false] at h2 ⊢ <;> omega

end OMA
namespace OMA

open FreeGroup

noncomputable abbrev zz (x : GG) : ℤ := Multiplicative.toAdd x.2

noncomputable def tp0 : TP GG := tpZ (fun _ => 0) (fun _ _ m h1 h2 => ⟨1, by simp at h1 h2; omega⟩)

noncomputable def tpC : TP GG := tpZ zz (fun _ _ m _ _ => ⟨(1, Multiplicative.ofAdd m), rfl⟩)

noncomputable def tpL (c : Q) : TP GG := tpZ (fun x => AA ((rp c)⁻¹ * x.1)) (fun _ _ m _ _ =>
  ⟨(rp c * of true ^ m, 1), by simp only [inv_mul_cancel_left]; exact AA_zpow m⟩)

noncomputable def tpT : TP GG := tpW wT (fun b => by simp [wT])

noncomputable def tpB : TP GG := tpW wB (fun b => by cases b <;> simp [wB])

theorem tp0_r (x y : GG) : tp0.r x y = 0 := by
  show (((0:ℤ) - 0).natAbs : ℝ) = 0
  simp

theorem tpC_r (x y : GG) : tpC.r x y = ((zz x - zz y).natAbs : ℝ) := rfl

theorem tpL_r (c : Q) (x y : GG) :
    (tpL c).r x y = ((AA ((rp c)⁻¹ * x.1) - AA ((rp c)⁻¹ * y.1)).natAbs : ℝ) := rfl

theorem tpT_r (x y : GG) : tpT.r x y = ((N wT (x.1⁻¹ * y.1) : ℕ) : ℝ) := rfl

theorem tpB_r (x y : GG) : tpB.r x y = ((NB (x.1⁻¹ * y.1) : ℕ) : ℝ) := rfl

theorem ell_wT (l : List L) : ell wT l = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [ell_cons, ih, List.length_cons, wT]; omega

open Classical in
noncomputable def SS : Finset GG :=
  {(of true, 1), ((of true)⁻¹, 1), (of false, 1), ((of false)⁻¹, 1),
    (1, Multiplicative.ofAdd 1), (1, Multiplicative.ofAdd (-1))}

theorem mem_SS (s : GG) : s ∈ SS ↔ s = (of true, 1) ∨ s = ((of true)⁻¹, 1) ∨ s = (of false, 1) ∨
    s = ((of false)⁻¹, 1) ∨ s = (1, Multiplicative.ofAdd 1) ∨ s = (1, Multiplicative.ofAdd (-1)) := by
  simp [SS]

theorem SS_inv : ∀ x ∈ SS, x⁻¹ ∈ SS := by
  intro x hx
  rw [mem_SS] at hx ⊢
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Prod.ext_iff]

theorem SS_gen (g : GG) : ∃ l : List GG, (∀ a ∈ l, a ∈ SS) ∧ l.prod = g ∧
    l.length = N wT g.1 + (zz g).natAbs := by
  have h1 : ∀ l : List L, ((l.map fun x => ((FreeGroup.mk [x], 1) : GG)).prod) = (FreeGroup.mk l, 1) := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.map_cons, List.prod_cons, ih, Prod.mk_mul_mk, mul_mk]; rfl
  have h2 : ∃ l : List GG, (∀ a ∈ l, a ∈ SS) ∧ l.prod = (1, g.2) ∧ l.length = (zz g).natAbs := by
    rcases le_total 0 (zz g) with h | h
    · refine ⟨List.replicate (zz g).natAbs (1, Multiplicative.ofAdd 1), ?_, ?_, by simp⟩
      · intro a ha; rw [mem_SS, List.eq_of_mem_replicate ha]; tauto
      · rw [List.prod_replicate, Prod.pow_mk, one_pow, ← ofAdd_nsmul]
        congr 1
        have : ((zz g).natAbs : ℤ) = zz g := by omega
        apply Multiplicative.toAdd.injective
        rw [toAdd_ofAdd, nsmul_one, this]
    · refine ⟨List.replicate (zz g).natAbs (1, Multiplicative.ofAdd (-1)), ?_, ?_, by simp⟩
      · intro a ha; rw [mem_SS, List.eq_of_mem_replicate ha]; tauto
      · rw [List.prod_replicate, Prod.pow_mk, one_pow, ← ofAdd_nsmul]
        congr 1
        have : ((zz g).natAbs : ℤ) = - zz g := by omega
        apply Multiplicative.toAdd.injective
        rw [toAdd_ofAdd, smul_neg, nsmul_one, this, neg_neg]
  obtain ⟨l, h3, h4, h5⟩ := h2
  refine ⟨(g.1.toWord.map fun x => ((FreeGroup.mk [x], 1) : GG)) ++ l, ?_, ?_, ?_⟩
  · intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨⟨b, e⟩, _, rfl⟩ := List.mem_map.1 ha
      rw [mem_SS]
      cases b <;> cases e
      · right; right; right; left; rfl
      · right; right; left; rfl
      · right; left; rfl
      · left; rfl
    · exact h3 a ha
  · rw [List.prod_append, h1, h4, mk_toWord, Prod.mk_mul_mk, one_mul, mul_one]
  · rw [List.length_append, List.length_map, h5, N, ell_wT]

theorem wd_SS (x y : GG) : wd SS x y ≤ tpT.r x y + tpC.r x y := by
  obtain ⟨l, h1, h2, h3⟩ := SS_gen (x⁻¹ * y)
  refine (wd_le SS x y l h1 h2).trans ?_
  rw [h3, tpT_r, tpC_r]
  have : (zz (x⁻¹ * y)).natAbs = (zz x - zz y).natAbs := by
    have : zz (x⁻¹ * y) = - zz x + zz y := rfl
    rw [this]; omega
  rw [this]
  push_cast
  exact le_rfl

theorem AA_b (k : ℤ) (e : Bool) : AA (of true ^ k * FreeGroup.mk [(false, e)]) = k := by
  rw [AA_z, AA, W_mk IsReduced.singleton]
  simp [A]

theorem AA_lipb (g : F) (e : Bool) : AA (g * FreeGroup.mk [(false, e)]) = AA g := by
  rcases BG g (g * FreeGroup.mk [(false, e)]) with h | h
  · exact h.symm
  rw [inv_mul_cancel_left] at h
  have h1 : NB (FreeGroup.mk [(false, e)]) = 1 := by
    unfold NB N; rw [W_mk IsReduced.singleton]; rfl
  rw [h1] at h
  rcases (by omega : NB g = 0 ∨ NB (g * FreeGroup.mk [(false, e)]) = 0) with h2 | h2
  · obtain ⟨k, rfl⟩ := NB_zero _ h2
    rw [AA_b, AA_zpow]
  · obtain ⟨k, hk⟩ := NB_zero _ h2
    have : g = of true ^ k * FreeGroup.mk [(false, !e)] := by
      rw [← hk, mul_assoc]
      have : FreeGroup.mk [(false, !e)] = (FreeGroup.mk [(false, e)])⁻¹ := by
        rw [inv_mk]; rfl
      rw [this, mul_inv_cancel, mul_one]
    rw [hk]
    conv_rhs => rw [this]
    rw [AA_b, AA_zpow]

theorem AA_lipa (g : F) (j : ℤ) (hj : j.natAbs ≤ 1) : (AA g - AA (g * of true ^ j)).natAbs ≤ 1 := by
  rcases BG g (g * of true ^ j) with h | h
  · rw [h]; simp
  rw [inv_mul_cancel_left] at h
  have := NB_zpow j
  obtain ⟨k, rfl⟩ := NB_zero g (by omega)
  rw [← zpow_add, AA_zpow, AA_zpow]
  omega

theorem AA_lip (g : F) (s : GG) (hs : s ∈ SS) : (AA g - AA (g * s.1)).natAbs ≤ 1 := by
  rw [mem_SS] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · have := AA_lipa g 1 (by simp); rwa [zpow_one] at this
  · have := AA_lipa g (-1) (by simp); rwa [zpow_neg_one] at this
  · have : AA (g * of false) = AA g := AA_lipb g true
    simp [this]
  · have : AA (g * (of false)⁻¹) = AA g := AA_lipb g false
    simp [this]
  · simp
  · simp

theorem N_lip (w : Bool → ℕ) (hw : ∀ b, w b ≤ 1) (s : GG) (hs : s ∈ SS) : N w s.1 ≤ 1 := by
  have h1 : ∀ x : L, N w (FreeGroup.mk [x]) ≤ 1 := by
    intro x
    refine (N_mk w _).trans ?_
    simpa [ell] using hw x.1
  rw [mem_SS] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _
  · rw [N_inv]; exact h1 _
  · exact h1 _
  · rw [N_inv]; exact h1 _
  · simp [N_one]
  · simp [N_one]

theorem lipT (x s : GG) (hs : s ∈ SS) : tpT.r x (x * s) ≤ 1 := by
  rw [tpT_r, Prod.fst_mul, inv_mul_cancel_left]
  exact_mod_cast N_lip wT (fun b => by simp [wT]) s hs

theorem lipB (x s : GG) (hs : s ∈ SS) : tpB.r x (x * s) ≤ 1 := by
  rw [tpB_r, Prod.fst_mul, inv_mul_cancel_left]
  exact_mod_cast N_lip wB (fun b => by cases b <;> simp [wB]) s hs

theorem lipC (x s : GG) (hs : s ∈ SS) : tpC.r x (x * s) ≤ 1 := by
  rw [tpC_r]
  have h : zz (x * s) = zz x + zz s := rfl
  rw [h]
  rw [mem_SS] at hs
  have : (zz x - (zz x + zz s)).natAbs ≤ 1 := by
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [zz]
  exact_mod_cast this

theorem lipL (c : Q) (x s : GG) (hs : s ∈ SS) : (tpL c).r x (x * s) ≤ 1 := by
  rw [tpL_r, Prod.fst_mul, ← mul_assoc]
  exact_mod_cast AA_lip _ s hs

theorem lip0 (x y : GG) : tp0.r x y ≤ 1 := by rw [tp0_r]; norm_num

inductive IH where
  | S | T | Z

namespace IH

instance : PartialOrder IH where
  le x y := x = y ∨ y = S
  le_refl x := Or.inl rfl
  le_trans := by rintro x y z (rfl | rfl) (rfl | rfl) <;> simp
  le_antisymm := by rintro x y (rfl | rfl) (h | h) <;> simp_all

theorem le_def (x y : IH) : x ≤ y ↔ x = y ∨ y = S := Iff.rfl

theorem lt_def (x y : IH) : x < y ↔ x ≠ S ∧ y = S := by
  rw [lt_iff_le_not_ge, le_def, le_def]
  cases x <;> cases y <;> simp

instance : MulAction GG IH where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem smul_def (g : GG) (x : IH) : g • x = x := rfl

noncomputable def rho : IH → TP GG
  | S => tp0
  | T => tpT
  | Z => tpC

theorem tpT_inv (g x y : GG) : tpT.r (g * x) (g * y) = tpT.r x y := by
  rw [tpT_r, tpT_r]
  congr 2
  simp only [Prod.fst_mul]; group

theorem tpC_inv (g x y : GG) : tpC.r (g * x) (g * y) = tpC.r x y := by
  rw [tpC_r, tpC_r]
  congr 2
  have h : ∀ x, zz (g * x) = zz g + zz x := fun _ => rfl
  rw [h, h]; ring

noncomputable def D : Dat GG IH where
  ρ := rho
  inv := by
    intro g U x y
    cases U
    · show tp0.r _ _ = tp0.r _ _
      rw [tp0_r, tp0_r]
    · exact tpT_inv g x y
    · exact tpC_inv g x y
  orth := {p | p = (T, Z) ∨ p = (Z, T)}
  c _ := 1

theorem orth_def (x y : IH) : (x, y) ∈ D.orth ↔ (x = T ∧ y = Z) ∨ (x = Z ∧ y = T) := by
  show ((x, y) = (T, Z) ∨ (x, y) = (Z, T)) ↔ _
  simp

theorem hc (x y : IH) (h : D.HC x y) : y = S := by
  rcases h with h | ⟨h1, h2, h3⟩
  · exact ((lt_def _ _).1 h).2
  · rw [le_def] at h1 h2
    rw [orth_def] at h3
    cases x <;> cases y <;> simp_all

open Classical in
theorem good : D.Good SS where
  sy := SS_inv
  gen g := by
    obtain ⟨l, h1, h2, _⟩ := SS_gen g
    exact ⟨l, h1, h2⟩
  lip U x s hs := by
    cases U
    · exact lip0 _ _
    · exact lipT x s hs
    · exact lipC x s hs
  uniq r hr := by
    refine ⟨2 * r, fun x y h => ?_⟩
    have h1 := wd_SS x y
    rcases le_total r (tpT.r x y) with h2 | h2
    · exact ⟨T, h2⟩
    · exact ⟨Z, by show r ≤ tpC.r x y; linarith⟩
  top := ⟨S, fun U => Or.inr rfl⟩
  chain s _ := by
    have h : s ⊆ {S, T, Z} := by
      intro x _
      cases x <;> simp
    exact (Finset.card_le_card h).trans (Finset.card_le_three.trans (by norm_num))
  osy U V h := by
    rw [orth_def] at h ⊢
    rw [le_def]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  one U V W h1 h2 := by
    rw [orth_def] at h2
    rw [le_def] at h1
    rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at h1 <;> subst h1 <;> simp [orth_def]
  cont X U h1 := by
    rintro ⟨V, h2, h3⟩
    rw [orth_def] at h3
    rw [le_def] at h1 h2
    have hX : X = S := by
      rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases X <;> simp_all
    subst hX
    refine ⟨V, ?_, ?_⟩
    · rw [lt_def]; rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · intro V' _ h5
      rw [orth_def] at h5
      left
      rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
  beh U V h1 h2 h3 x := by
    have := hc U V (Or.inr ⟨h1, h2, h3⟩)
    subst this
    left; exact lip0 _ _
  bgi V W h x y := by
    rw [lt_def] at h
    obtain ⟨_, rfl⟩ := h
    right
    show tp0.r _ _ + tp0.r _ _ ≤ tp0.r _ _
    simp [tp0_r]
  cen U V W _ h1 _ := by
    have := hc V W h1
    subst this
    exact lip0 _ _
  ll W x y := by
    by_cases hW : W = S
    · subst hW
      refine ⟨{T, Z}, ?_, ?_, ?_⟩
      · have : ({T, Z} : Finset IH).card ≤ 2 := Finset.card_le_two
        have h2 : (({T, Z} : Finset IH).card : ℝ) ≤ 2 := by exact_mod_cast this
        have h3 := (D.ρ S).nonneg x y
        linarith
      · intro X hX
        refine ⟨?_, ?_⟩
        · rw [lt_def]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hX
          rcases hX with rfl | rfl <;> simp
        · show tp0.r _ _ ≤ tp0.r _ _
          rw [tp0_r, tp0_r]
      · intro U hU _
        rw [lt_def] at hU
        refine ⟨U, ?_, le_rfl⟩
        cases U <;> simp_all
    · refine ⟨∅, ?_, by simp, ?_⟩
      · have h3 := (D.ρ W).nonneg x y
        simp; linarith
      · intro U hU
        exact absurd ((lt_def _ _).1 hU).2 hW
  real s _ p := by
    refine ⟨((p T).1, (p Z).2), fun U _ => ⟨?_, fun W hW => ?_⟩⟩
    · cases U
      · exact lip0 _ _
      · show tpT.r _ _ ≤ 1
        rw [tpT_r]; simp [N_one]
      · show tpC.r _ _ ≤ 1
        rw [tpC_r]; simp
    · have := hc U W hW
      subst this
      exact lip0 _ _
  orb := ⟨{S, T, Z}, fun U => ⟨U, by cases U <;> simp, 1, rfl⟩⟩
  eqv g U V := ⟨Iff.rfl, Iff.rfl⟩
  ceq g U V h := by
    have := hc U V h
    subst this
    exact lip0 _ _

end IH

end OMA
namespace OMA

open FreeGroup

inductive IK where
  | S | B | Z | Ln (c : Q)

namespace IK

instance : PartialOrder IK where
  le x y := x = y ∨ y = S ∨ ∃ c, x = Ln c ∧ y = B
  le_refl x := Or.inl rfl
  le_trans := by
    rintro x y z (rfl | rfl | ⟨c, rfl, rfl⟩) (rfl | rfl | ⟨c', h, rfl⟩) <;> simp_all
  le_antisymm := by
    rintro x y (rfl | rfl | ⟨c, rfl, rfl⟩) (h | h | ⟨c', h, h'⟩) <;> simp_all

theorem le_def (x y : IK) : x ≤ y ↔ x = y ∨ y = S ∨ ∃ c, x = Ln c ∧ y = B := Iff.rfl

theorem lt_def (x y : IK) : x < y ↔ (x ≠ S ∧ y = S) ∨ ∃ c, x = Ln c ∧ y = B := by
  rw [lt_iff_le_not_ge, le_def, le_def]
  cases x <;> cases y <;> simp
  tauto

instance : MulAction GG IK where
  smul g x := match x with
    | S => S
    | B => B
    | Z => Z
    | Ln c => Ln (g.1 • c)
  one_smul x := by
    cases x with
    | Ln c => show Ln ((1 : F) • c) = _; rw [one_smul]
    | _ => rfl
  mul_smul g h x := by
    cases x with
    | Ln c => show Ln ((g.1 * h.1) • c) = Ln (g.1 • h.1 • c); rw [mul_smul]
    | _ => rfl

theorem sS (g : GG) : g • S = S := rfl
theorem sB (g : GG) : g • B = B := rfl
theorem sZ (g : GG) : g • Z = Z := rfl
theorem sL (g : GG) (c : Q) : g • Ln c = Ln (g.1 • c) := rfl

noncomputable def rho : IK → TP GG
  | S => tp0
  | B => tpB
  | Z => tpC
  | Ln c => tpL c

noncomputable def cc : IK → GG
  | Ln c => (rp c, 1)
  | _ => 1

theorem tpB_inv (g x y : GG) : tpB.r (g * x) (g * y) = tpB.r x y := by
  rw [tpB_r, tpB_r]
  congr 2
  simp only [Prod.fst_mul]; group

theorem mk_rp (g : F) (c : Q) : (QuotientGroup.mk (g * rp c) : Q) = g • c := by
  conv_rhs => rw [← rp_mk c]
  rfl

theorem tpL_inv (g x y : GG) (c : Q) : (tpL (g.1 • c)).r (g * x) (g * y) = (tpL c).r x y := by
  rw [tpL_r, tpL_r, rep (g.1 • c) (g.1 * rp c) (mk_rp g.1 c)]
  have : ∀ x : F, (g.1 * rp c)⁻¹ * (g.1 * x) = (rp c)⁻¹ * x := by intro x; group
  rw [Prod.fst_mul, Prod.fst_mul, this, this]

noncomputable def D : Dat GG IK where
  ρ := rho
  inv := by
    intro g U x y
    cases U with
    | S =>
      show tp0.r _ _ = tp0.r _ _
      rw [tp0_r, tp0_r]
    | B => exact tpB_inv g x y
    | Z => exact IH.tpC_inv g x y
    | Ln c => exact tpL_inv g x y c
  orth := {p | (p.1 = Z ∧ (p.2 = B ∨ ∃ c, p.2 = Ln c)) ∨ (p.2 = Z ∧ (p.1 = B ∨ ∃ c, p.1 = Ln c))}
  c := cc

theorem orth_def (x y : IK) : (x, y) ∈ D.orth ↔
    (x = Z ∧ (y = B ∨ ∃ c, y = Ln c)) ∨ (y = Z ∧ (x = B ∨ ∃ c, x = Ln c)) := Iff.rfl

theorem hc (x y : IK) (h : D.HC x y) :
    y = S ∨ (∃ c, x = Ln c ∧ y = B) ∨ ∃ c c', c ≠ c' ∧ x = Ln c ∧ y = Ln c' := by
  rcases h with h | ⟨h1, h2, h3⟩
  · rcases (lt_def _ _).1 h with h | h
    · exact Or.inl h.2
    · exact Or.inr (Or.inl h)
  · rw [le_def] at h1 h2
    rw [orth_def] at h3
    cases x <;> cases y <;> simp_all

theorem hcL {c c' : Q} (h : D.HC (Ln c) (Ln c')) : c ≠ c' := by
  rcases hc _ _ h with h | ⟨_, _, h⟩ | ⟨a, b, h1, h2, h3⟩
  · cases h
  · cases h
  · cases h2; cases h3; exact h1

theorem uq (r : ℝ) (hr : 0 ≤ r) : ∃ t : ℝ, ∀ x y : GG, t ≤ wd SS x y → ∃ U, r ≤ (D.ρ U).r x y := by
  refine ⟨((⌈r⌉₊ * (⌈r⌉₊ + 1) + ⌈r⌉₊ : ℕ) : ℝ) + r + 1, fun x y h => ?_⟩
  by_contra hcon
  push Not at hcon
  have hB : tpB.r x y < r := hcon B
  have hC : tpC.r x y < r := hcon Z
  have hL : ∀ u : F, (AA (u⁻¹ * x.1) - AA (u⁻¹ * y.1)).natAbs ≤ ⌈r⌉₊ := by
    intro u
    have h1 : (tpL (QuotientGroup.mk u)).r x y < r := hcon (Ln (QuotientGroup.mk u))
    rw [tpL_r, rep _ u rfl] at h1
    have := h1.le.trans (Nat.le_ceil r)
    exact_mod_cast this
  have h1 := wd_SS x y
  have hB' : NB (x.1⁻¹ * y.1) ≤ ⌈r⌉₊ := by
    rw [tpB_r] at hB
    have := hB.le.trans (Nat.le_ceil r)
    exact_mod_cast this
  have hred := isReduced_toWord (x := x.1⁻¹ * y.1)
  have h2 := run ⌈r⌉₊ (x.1⁻¹ * y.1).toWord hred (by
    intro p e q hp
    have h3 := hL (x.1 * FreeGroup.mk (p ++ [(false, e)]))
    have hp' : (x.1⁻¹ * y.1).toWord = (p ++ [(false, e)]) ++ q := by rw [hp]; simp
    have r1 : FreeGroup.IsReduced (p ++ [(false, e)]) :=
      red_sub hred (hp' ▸ (List.prefix_append _ q).isInfix)
    have r2 : FreeGroup.IsReduced q := red_sub hred (hp' ▸ (List.suffix_append _ q).isInfix)
    have e1 : (x.1 * FreeGroup.mk (p ++ [(false, e)]))⁻¹ * x.1 =
        FreeGroup.mk (invRev (p ++ [(false, e)])) := by rw [← inv_mk]; group
    have e2 : (x.1 * FreeGroup.mk (p ++ [(false, e)]))⁻¹ * y.1 = FreeGroup.mk q := by
      have e0 : FreeGroup.mk (p ++ [(false, e)] ++ q) =
        FreeGroup.mk (p ++ [(false, e)]) * FreeGroup.mk q := mul_mk.symm
      rw [mul_inv_rev, mul_assoc, ← mk_toWord (x := x.1⁻¹ * y.1), hp', e0, inv_mul_cancel_left]
    rw [e1, e2, AA, AA, W_mk (red_inv r1), W_mk r2, invRev_append] at h3
    have e3 : A (invRev [(false, e)] ++ invRev p) = 0 := by simp [invRev, A]
    rw [e3] at h3
    omega)
  have h3 := hL x.1
  rw [inv_mul_cancel] at h3
  have e4 : AA 1 = 0 := by simp [AA, A]
  rw [e4] at h3
  have h4 : N wT (x.1⁻¹ * y.1) ≤ ⌈r⌉₊ * (⌈r⌉₊ + 1) + ⌈r⌉₊ := by
    have e5 : N wT (x.1⁻¹ * y.1) = (x.1⁻¹ * y.1).toWord.length := ell_wT _
    rw [e5]
    refine h2.trans (add_le_add (Nat.mul_le_mul_right _ hB') ?_)
    have : A (x.1⁻¹ * y.1).toWord = AA (x.1⁻¹ * y.1) := rfl
    rw [this]; omega
  have h5 : tpT.r x y ≤ ((⌈r⌉₊ * (⌈r⌉₊ + 1) + ⌈r⌉₊ : ℕ) : ℝ) := by
    rw [tpT_r]; exact_mod_cast h4
  linarith

def rk : IK → ℕ
  | S => 2
  | B => 1
  | Z => 1
  | Ln _ => 0

theorem rk_lt {x y : IK} (h : x < y) : rk x < rk y := by
  rcases (lt_def _ _).1 h with ⟨h1, rfl⟩ | ⟨c, rfl, rfl⟩
  · cases x <;> simp_all [rk]
  · simp [rk]

theorem chn (s : Finset IK) (h : IsChain (· ≤ ·) (s : Set IK)) : s.card ≤ 10 := by
  have : s.card ≤ (Finset.range 3).card := by
    apply Finset.card_le_card_of_injOn rk
    · intro x _
      cases x <;> simp [rk]
    · intro x hx y hy hxy
      by_contra hne
      rcases h hx hy hne with h1 | h1
      · have := rk_lt (lt_of_le_of_ne h1 hne); omega
      · have := rk_lt (lt_of_le_of_ne h1 (Ne.symm hne)); omega
  simp at this
  omega

theorem NBu (u a b : F) : NB ((u⁻¹ * a)⁻¹ * (u⁻¹ * b)) = NB (a⁻¹ * b) := by congr 1; group

theorem Lzero (c : Q) (x y : GG) (h : AA ((rp c)⁻¹ * x.1) = AA ((rp c)⁻¹ * y.1)) :
    (tpL c).r x y ≤ 1 := by
  rw [tpL_r, h]; simp

theorem bg (c : Q) (x y : GG) : (tpL c).r x y ≤ 1 ∨
    tpB.r x (cc (Ln c)) + tpB.r (cc (Ln c)) y ≤ tpB.r x y := by
  rcases BG ((rp c)⁻¹ * x.1) ((rp c)⁻¹ * y.1) with h | h
  · exact Or.inl (Lzero c x y h)
  · right
    rw [NBu] at h
    rw [tpB_r, tpB_r, tpB_r]
    show ((NB (x.1⁻¹ * rp c) : ℕ) : ℝ) + ((NB ((rp c)⁻¹ * y.1) : ℕ) : ℝ) ≤ _
    rw [NB_sym x.1]
    exact_mod_cast h

open Classical in
theorem llB (x y : GG) : ∃ s : Finset IK, (s.card : ℝ) ≤ tpB.r x y + 2 ∧
    (∀ T ∈ s, T < B ∧ tpB.r x (cc T) ≤ tpB.r x y) ∧
    ∀ U, U < B → 1 ≤ (rho U).r x y → ∃ T ∈ s, U ≤ T := by
  refine ⟨(cos (x.1⁻¹ * y.1).toWord x.1).image Ln, ?_, ?_, ?_⟩
  · have h1 := Finset.card_image_le (s := cos (x.1⁻¹ * y.1).toWord x.1) (f := Ln)
    have h2 := h1.trans (cos_card _ _)
    have h3 : ((((cos (x.1⁻¹ * y.1).toWord x.1).image Ln).card : ℕ) : ℝ) ≤
      ((NB (x.1⁻¹ * y.1) + 1 : ℕ) : ℝ) := by exact_mod_cast h2
    rw [tpB_r]
    push_cast at h3
    linarith
  · intro T hT
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hT
    refine ⟨(lt_def _ _).2 (Or.inr ⟨c, rfl, rfl⟩), ?_⟩
    obtain ⟨p, q, h1, h2⟩ := cos_mem _ _ _ hc
    rw [← rp_mk c, eq_comm, Q_eq] at h2
    obtain ⟨k, hk⟩ := h2
    rw [tpB_r, tpB_r]
    show ((NB (x.1⁻¹ * rp c) : ℕ) : ℝ) ≤ _
    rw [hk, show x.1⁻¹ * (x.1 * FreeGroup.mk p * of true ^ k) = FreeGroup.mk p * of true ^ k by group,
      NB_r]
    have h3 := N_mk wB p
    have h4 : NB (x.1⁻¹ * y.1) = ell wB p + ell wB q := by
      unfold NB N; rw [h1, ell_append]
    exact_mod_cast (by unfold NB at *; omega : NB (FreeGroup.mk p) ≤ NB (x.1⁻¹ * y.1))
  · intro U hU h1
    rcases (lt_def _ _).1 hU with ⟨_, h⟩ | ⟨c, rfl, _⟩
    · cases h
    · refine ⟨Ln c, Finset.mem_image.2 ⟨c, on_path _ _ c ?_, rfl⟩, le_rfl⟩
      intro h2
      have h3 : 1 ≤ (tpL c).r x y := h1
      rw [tpL_r, h2] at h3
      simp at h3
      linarith

theorem rl (s : Finset IK) (hs : (s : Set IK).Pairwise (fun U V => (U, V) ∈ D.orth)) (p : IK → GG) :
    ∃ x : GG, ∀ U ∈ s, (rho U).r x (p U) ≤ 1 ∧ ∀ W, D.HC U W → (rho W).r x (cc U) ≤ 1 := by
  have hZ : ∀ (g : F), (rho Z).r (g, (p Z).2) (p Z) ≤ 1 := by
    intro g
    show tpC.r _ _ ≤ 1
    rw [tpC_r]; simp
  by_cases h : ∃ c, Ln c ∈ s
  · obtain ⟨c, hcs⟩ := h
    refine ⟨(rp c * of true ^ (AA ((rp c)⁻¹ * (p (Ln c)).1)), (p Z).2), fun U hU => ?_⟩
    have hmk : (QuotientGroup.mk (rp c * of true ^ (AA ((rp c)⁻¹ * (p (Ln c)).1))) : Q) = c := by
      conv_rhs => rw [← rp_mk c]
      rw [eq_comm, Q_eq]
      exact ⟨_, rfl⟩
    cases U with
    | S =>
      refine ⟨lip0 _ _, fun W hW => ?_⟩
      rcases hc _ _ hW with rfl | ⟨_, h, _⟩ | ⟨_, _, _, h, _⟩
      · exact lip0 _ _
      · cases h
      · cases h
    | B =>
      exfalso
      have : (B, Ln c) ∈ D.orth := hs hU hcs (by simp)
      rw [orth_def] at this
      simp at this
    | Z =>
      refine ⟨hZ _, fun W hW => ?_⟩
      rcases hc _ _ hW with rfl | ⟨_, h, _⟩ | ⟨_, _, _, h, _⟩
      · exact lip0 _ _
      · cases h
      · cases h
    | Ln c' =>
      have hcc : c' = c := by
        by_contra hne
        have : (Ln c', Ln c) ∈ D.orth := hs hU hcs (by simpa using hne)
        rw [orth_def] at this
        simp at this
      subst hcc
      refine ⟨?_, fun W hW => ?_⟩
      · apply Lzero
        show AA ((rp c')⁻¹ * (rp c' * _)) = _
        rw [inv_mul_cancel_left, AA_zpow]
      · rcases hc _ _ hW with rfl | ⟨a, h, rfl⟩ | ⟨a, b, hab, h, rfl⟩
        · exact lip0 _ _
        · show tpB.r _ _ ≤ 1
          rw [tpB_r]
          show ((NB ((rp c' * of true ^ _)⁻¹ * rp c') : ℕ) : ℝ) ≤ 1
          rw [NB_sym, inv_mul_cancel_left, NB_zpow]; simp
        · cases h
          apply Lzero
          exact line_const hab _ hmk
  · refine ⟨((p B).1, (p Z).2), fun U hU => ?_⟩
    cases U with
    | S =>
      refine ⟨lip0 _ _, fun W hW => ?_⟩
      rcases hc _ _ hW with rfl | ⟨_, h, _⟩ | ⟨_, _, _, h, _⟩
      · exact lip0 _ _
      · cases h
      · cases h
    | B =>
      refine ⟨?_, fun W hW => ?_⟩
      · show tpB.r _ _ ≤ 1
        rw [tpB_r]; simp [N_one]
      rcases hc _ _ hW with rfl | ⟨_, h, _⟩ | ⟨_, _, _, h, _⟩
      · exact lip0 _ _
      · cases h
      · cases h
    | Z =>
      refine ⟨hZ _, fun W hW => ?_⟩
      rcases hc _ _ hW with rfl | ⟨_, h, _⟩ | ⟨_, _, _, h, _⟩
      · exact lip0 _ _
      · cases h
      · cases h
    | Ln c => exact absurd ⟨c, hU⟩ h

theorem smul_ne {c c' : Q} (g : F) (h : c ≠ c') : g • c ≠ g • c' := fun h' => h (smul_left_cancel g h')

open Classical in
theorem good : D.Good SS where
  sy := SS_inv
  gen g := by
    obtain ⟨l, h1, h2, _⟩ := SS_gen g
    exact ⟨l, h1, h2⟩
  lip U x s hs := by
    cases U with
    | S => exact lip0 _ _
    | B => exact lipB x s hs
    | Z => exact lipC x s hs
    | Ln c => exact lipL c x s hs
  uniq := uq
  top := ⟨S, fun U => Or.inr (Or.inl rfl)⟩
  chain := chn
  osy U V h := by
    rw [orth_def] at h ⊢
    rw [le_def]
    rcases h with ⟨rfl, rfl | ⟨c, rfl⟩⟩ | ⟨rfl, rfl | ⟨c, rfl⟩⟩ <;> simp
  one U V W h1 h2 := by
    rw [orth_def] at h2 ⊢
    rw [le_def] at h1
    rcases h2 with ⟨rfl, rfl | ⟨c, rfl⟩⟩ | ⟨rfl, rfl | ⟨c, rfl⟩⟩ <;> simp at h1 ⊢ <;> tauto
  cont X U h1 := by
    rintro ⟨V, h2, h3⟩
    have hX : X = S := by
      rw [orth_def] at h3
      rw [le_def] at h1 h2
      rcases h3 with ⟨rfl, rfl | ⟨c, rfl⟩⟩ | ⟨rfl, rfl | ⟨c, rfl⟩⟩ <;> cases X <;> simp_all
    subst hX
    by_cases hU : U = Z
    · subst hU
      refine ⟨B, (lt_def _ _).2 (by simp), fun V' _ h5 => ?_⟩
      rw [orth_def] at h5
      rw [le_def]
      rcases h5 with ⟨rfl, h⟩ | ⟨_, h⟩
      · simp at h
      · rcases h with h | h
        · exact Or.inl h
        · obtain ⟨c, hc⟩ := h
          exact Or.inr (Or.inr ⟨c, hc, rfl⟩)
    · refine ⟨Z, (lt_def _ _).2 (by simp), fun V' _ h5 => ?_⟩
      rw [orth_def] at h5
      rcases h5 with ⟨rfl, h⟩ | ⟨h, _⟩
      · exact le_rfl
      · exact absurd h hU
  beh U V h1 h2 h3 x := by
    rcases hc U V (Or.inr ⟨h1, h2, h3⟩) with rfl | ⟨c, rfl, rfl⟩ | ⟨c, c', h, rfl, rfl⟩
    · left; exact lip0 _ _
    · exact absurd (Or.inr (Or.inr ⟨c, rfl, rfl⟩)) h1
    · rcases beh h x.1 with h | h
      · left; exact Lzero _ _ _ h
      · right; exact Lzero _ _ _ h
  bgi V W h x y := by
    rcases (lt_def _ _).1 h with ⟨_, rfl⟩ | ⟨c, rfl, rfl⟩
    · right
      show tp0.r _ _ + tp0.r _ _ ≤ tp0.r _ _
      simp [tp0_r]
    · exact bg c x y
  cen U V W h h1 _ := by
    rcases hc V W h1 with rfl | ⟨c, rfl, rfl⟩ | ⟨c, c', _, rfl, rfl⟩
    · exact lip0 _ _
    · rcases (le_def _ _).1 h with rfl | h | ⟨_, _, h⟩
      · rw [(D.ρ B).self]; norm_num
      · cases h
      · cases h
    · rcases (le_def _ _).1 h with rfl | h | ⟨_, _, h⟩
      · rw [(D.ρ (Ln c')).self]; norm_num
      · cases h
      · cases h
  ll W x y := by
    have hn := (D.ρ W).nonneg x y
    cases W with
    | S =>
      refine ⟨{B, Z}, ?_, ?_, ?_⟩
      · have : ({B, Z} : Finset IK).card ≤ 2 := Finset.card_le_two
        have h2 : (({B, Z} : Finset IK).card : ℝ) ≤ 2 := by exact_mod_cast this
        linarith
      · intro X hX
        refine ⟨?_, ?_⟩
        · rw [lt_def]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hX
          rcases hX with rfl | rfl <;> simp
        · show tp0.r _ _ ≤ tp0.r _ _
          rw [tp0_r, tp0_r]
      · intro U hU _
        cases U with
        | S => exact absurd hU (lt_irrefl _)
        | B => exact ⟨B, by simp, le_rfl⟩
        | Z => exact ⟨Z, by simp, le_rfl⟩
        | Ln c => exact ⟨B, by simp, Or.inr (Or.inr ⟨c, rfl, rfl⟩)⟩
    | B => exact llB x y
    | Z =>
      refine ⟨∅, by simp; linarith, by simp, fun U hU => ?_⟩
      rcases (lt_def _ _).1 hU with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
    | Ln c =>
      refine ⟨∅, by simp; linarith, by simp, fun U hU => ?_⟩
      rcases (lt_def _ _).1 hU with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
  real := rl
  orb := ⟨{S, B, Z, Ln (QuotientGroup.mk 1)}, fun U => by
    cases U with
    | S => exact ⟨S, by simp, 1, rfl⟩
    | B => exact ⟨B, by simp, 1, rfl⟩
    | Z => exact ⟨Z, by simp, 1, rfl⟩
    | Ln c =>
      refine ⟨Ln (QuotientGroup.mk 1), by simp, (rp c, 1), ?_⟩
      rw [sL]
      congr 1
      conv_rhs => rw [← rp_mk c]
      show (QuotientGroup.mk (rp c * 1) : Q) = _
      rw [mul_one]⟩
  eqv g U V := by
    rw [le_def, le_def, orth_def, orth_def]
    cases U <;> cases V <;> simp [sS, sB, sZ, sL]
  ceq g U V h := by
    rcases hc U V h with rfl | ⟨c, rfl, rfl⟩ | ⟨c, c', hne, rfl, rfl⟩
    · exact lip0 _ _
    · show tpB.r (g * (rp c, 1)) (rp (g.1 • c), 1) ≤ 1
      rw [tpB_r]
      show ((NB ((g.1 * rp c)⁻¹ * rp (g.1 • c)) : ℕ) : ℝ) ≤ 1
      have h1 : (QuotientGroup.mk (g.1 * rp c) : Q) = QuotientGroup.mk (rp (g.1 • c)) := by
        rw [mk_rp, rp_mk]
      obtain ⟨k, hk⟩ := Q_eq.1 h1
      rw [hk, inv_mul_cancel_left, NB_zpow]; simp
    · show (tpL (g.1 • c')).r (g * (rp c, 1)) (rp (g.1 • c), 1) ≤ 1
      apply Lzero
      exact line_const (smul_ne g.1 hne) _ (mk_rp _ _)

end IK

end OMA
namespace OMA

open Filter S_mo_312560

theorem Tr.gpm {G : Type} [Nonempty G] {ρ : TP G} (o x y z : Tr ρ) :
    min (gp o x y) (gp o y z) ≤ gp o x z := by
  have h := Tr.four (ρ := ρ) x z o y
  unfold gp
  rw [dist_comm x o, dist_comm z o, dist_comm z y] at h
  rcases le_max_iff.1 h with h | h
  · apply min_le_of_right_le; linarith
  · apply min_le_of_left_le; linarith

theorem Tr.gp_comm {X : Type} [MetricSpace X] (o x y : X) : gp o x y = gp o y x := by
  unfold gp; rw [dist_comm x y]; ring

theorem Tr.gp_le {X : Type} [MetricSpace X] (o x y : X) : gp o x y ≤ dist o x := by
  unfold gp; have := dist_triangle o x y; linarith

section gen

variable {G : Type} [Group G]

def Dirn (ρ : TP G) (z : ℕ → Tr ρ) : Prop :=
  ∀ R : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, R < gp (Tr.pt ρ 1) (z n) (z m)

variable {I : Type} [MulAction G I]

theorem mem_int (D : Dat G I) (d) (s : Finset I) (a : I → ℝ) (z : (U : I) → ℕ → Tr (D.ρ U))
    (R ε : ℝ) (x : G) : x ∈ (D.H d).Interior s a z R ε ↔
    ∀ U ∈ s, (∀ᶠ n in atTop, R < gp (Tr.pt (D.ρ U) 1) (Tr.pt (D.ρ U) x) (z U n)) ∧
      (∀ V ∈ s, |a V / a U - (D.ρ V).r 1 x / (D.ρ U).r 1 x| < ε) ∧
      ∀ T, (∀ V ∈ s, (T, V) ∈ D.orth) → (D.ρ T).r 1 x / (D.ρ U).r 1 x < ε := by
  show (∀ U ∈ s, _ ∧ _ ∧ _) ↔ _
  simp only [Dat.pd_eq]
  rfl

def Rep (D : Dat G I) (s : Finset I) (a : I → ℝ) (z : (U : I) → ℕ → Tr (D.ρ U)) : Prop :=
  (s : Set I).Pairwise (fun U V => (U, V) ∈ D.orth) ∧
    (∀ U ∈ s, 0 < a U ∧ Dirn (D.ρ U) (z U)) ∧ ∑ U ∈ s, a U = 1

theorem bd_rep (D : Dat G I) (d) (q : (D.H d).Boundary) : ∃ s a z, Rep D s a z ∧
    q.1 = (D.H d).Trace s a z := by
  obtain ⟨s, a, z, h1, h2, h3, h4⟩ := q.2
  exact ⟨s, a, z, ⟨h1, h2, h3⟩, h4⟩

def bd (D : Dat G I) (d) (s a z) (h : Rep D s a z) : (D.H d).Boundary :=
  ⟨(D.H d).Trace s a z, s, a, z, h.1, h.2.1, h.2.2, rfl⟩

theorem self_mem (D : Dat G I) (d) (s a z) (R ε : ℝ) (hR : 0 < R) (hε : 0 < ε) :
    (D.H d).Interior s a z R ε ∈ (D.H d).Trace s a z := ⟨R, hR, ε, hε, subset_rfl⟩

theorem op (D : Dat G I) (d) (A : Set G) : IsOpen {p : (D.H d).Boundary | A ∈ p.1} :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨A, rfl⟩

theorem catch_dir (ρ : TP G)
    (hf : ∀ m : ℕ, ∃ B : Set G, B.Finite ∧ ∀ x, (m : ℝ) ≤ ρ.r 1 x →
      ∃ g ∈ B, (m : ℝ) ≤ (ρ.r 1 g + ρ.r 1 x - ρ.r g x) / 2) (m : ℕ) :
    ∃ B : Set G, B.Finite ∧ ∀ z, Dirn ρ z →
      ∃ g ∈ B, ∀ᶠ k in atTop, (m : ℝ) < gp (Tr.pt ρ 1) (Tr.pt ρ g) (z k) := by
  obtain ⟨B, hB, h⟩ := hf (m + 1)
  push_cast at h
  refine ⟨B, hB, fun z hz => ?_⟩
  obtain ⟨M, hM⟩ := hz (m + 3)
  obtain ⟨x, hx⟩ := Tr.near (z M)
  have h1 := hM M le_rfl M le_rfl
  have h2 : gp (Tr.pt ρ 1) (z M) (z M) = (z M).1 1 := by
    unfold gp; rw [dist_self, dist_comm, Tr.dist_pt]; ring
  rw [h2] at h1
  have h3 := (z M).lb 1 x
  have h3' : (z M).1 1 ≤ ρ.r 1 x + (z M).1 x := by
    have := dist_triangle (z M) (Tr.pt ρ x) (Tr.pt ρ 1)
    rw [Tr.dist_pt, Tr.dist_pt, Tr.dist_pt_pt, ρ.symm x 1] at this
    linarith
  obtain ⟨g, hg, h4⟩ := h x (by linarith)
  refine ⟨g, hg, ?_⟩
  filter_upwards [eventually_ge_atTop M] with k hk
  have a1 : (m + 1 : ℝ) ≤ gp (Tr.pt ρ 1) (Tr.pt ρ g) (Tr.pt ρ x) := by
    unfold gp; rw [Tr.dist_pt_pt, Tr.dist_pt_pt, Tr.dist_pt_pt]; exact h4
  have a2 : (m + 1 : ℝ) ≤ gp (Tr.pt ρ 1) (Tr.pt ρ x) (z M) := by
    unfold gp
    rw [Tr.dist_pt_pt, dist_comm _ (z M), dist_comm _ (z M), Tr.dist_pt, Tr.dist_pt]
    linarith
  have a3 : (m + 1 : ℝ) ≤ gp (Tr.pt ρ 1) (z M) (z k) := by
    have := hM M le_rfl k hk; linarith
  have b1 := (le_min a1 a2).trans (Tr.gpm _ _ _ _)
  have b2 := (le_min b1 a3).trans (Tr.gpm _ _ _ _)
  linarith

end gen

theorem fin_T (m : ℕ) : ∃ B : Set GG, B.Finite ∧ ∀ x, (m : ℝ) ≤ tpT.r 1 x →
    ∃ g ∈ B, (m : ℝ) ≤ (tpT.r 1 g + tpT.r 1 x - tpT.r g x) / 2 := by
  refine ⟨(fun l : List L => ((FreeGroup.mk l, 1) : GG)) '' {l | l.length ≤ m},
    (List.finite_length_le L m).image _, fun x hx => ?_⟩
  have e0 : ∀ g : GG, tpT.r 1 g = (N wT g.1 : ℝ) := by
    intro g; rw [tpT_r]; simp
  rw [e0] at hx
  have hx' : m ≤ x.1.toWord.length := by
    have : N wT x.1 = x.1.toWord.length := ell_wT _
    rw [this] at hx; exact_mod_cast hx
  refine ⟨_, ⟨x.1.toWord.take m, by simp, rfl⟩, ?_⟩
  have hr := FreeGroup.isReduced_toWord (x := x.1)
  have r1 : FreeGroup.IsReduced (x.1.toWord.take m) := red_sub hr (List.take_prefix _ _).isInfix
  have r2 : FreeGroup.IsReduced (x.1.toWord.drop m) := red_sub hr (List.drop_suffix _ _).isInfix
  have e1 : (FreeGroup.mk (x.1.toWord.take m))⁻¹ * x.1 = FreeGroup.mk (x.1.toWord.drop m) := by
    have : x.1 = FreeGroup.mk (x.1.toWord.take m) * FreeGroup.mk (x.1.toWord.drop m) := by
      rw [FreeGroup.mul_mk, List.take_append_drop, FreeGroup.mk_toWord]
    conv_lhs => rw [this]
    rw [FreeGroup.mul_mk, List.take_append_drop, FreeGroup.mk_toWord]
    rw [inv_mul_eq_iff_eq_mul]
    exact this
  rw [e0, e0, tpT_r, e1]
  have n1 : N wT (FreeGroup.mk (x.1.toWord.take m)) = m := by
    unfold N; rw [W_mk r1, ell_wT, List.length_take]; omega
  have n2 : N wT (FreeGroup.mk (x.1.toWord.drop m)) = x.1.toWord.length - m := by
    unfold N; rw [W_mk r2, ell_wT, List.length_drop]
  have n3 : N wT x.1 = x.1.toWord.length := ell_wT _
  show (m : ℝ) ≤ (((N wT (FreeGroup.mk (x.1.toWord.take m)) : ℕ) : ℝ) + _ - _) / 2
  rw [n1, n2, n3, Nat.cast_sub hx']
  linarith

theorem fin_C (m : ℕ) : ∃ B : Set GG, B.Finite ∧ ∀ x, (m : ℝ) ≤ tpC.r 1 x →
    ∃ g ∈ B, (m : ℝ) ≤ (tpC.r 1 g + tpC.r 1 x - tpC.r g x) / 2 := by
  refine ⟨{(1, Multiplicative.ofAdd (m : ℤ)), (1, Multiplicative.ofAdd (-(m : ℤ)))}, by simp,
    fun x hx => ?_⟩
  have e0 : ∀ g : GG, tpC.r 1 g = ((zz g).natAbs : ℝ) := by
    intro g; rw [tpC_r]
    have : zz (1 : GG) = 0 := rfl
    rw [this, zero_sub, Int.natAbs_neg]
  rw [e0] at hx
  have hx' : m ≤ (zz x).natAbs := by exact_mod_cast hx
  have key : ∀ j : ℤ, 2 * m + (j - zz x).natAbs ≤ j.natAbs + (zz x).natAbs →
      (m : ℝ) ≤ (tpC.r 1 (1, Multiplicative.ofAdd j) + tpC.r 1 x -
        tpC.r (1, Multiplicative.ofAdd j) x) / 2 := by
    intro j hj
    rw [e0, e0, tpC_r]
    have : zz ((1, Multiplicative.ofAdd j) : GG) = j := rfl
    rw [this]
    have hj' : (2 * m + (j - zz x).natAbs : ℝ) ≤ j.natAbs + (zz x).natAbs := by exact_mod_cast hj
    linarith
  rcases le_total 0 (zz x) with h | h
  · exact ⟨_, Or.inl rfl, key m (by omega)⟩
  · exact ⟨_, Or.inr rfl, key (-m) (by omega)⟩

theorem no_S (z : ℕ → Tr tp0) : ¬ Dirn tp0 z := by
  intro h
  obtain ⟨M, hM⟩ := h 0
  have h1 := hM M le_rfl M le_rfl
  have h2 := h1.trans_le (Tr.gp_le _ _ _)
  rw [dist_comm, Tr.dist_pt] at h2
  obtain ⟨y, hy⟩ := (z M).2.2 1
  rw [tp0_r] at hy
  have := (z M).nn y
  linarith

namespace IH

theorem orT {x : IH} (h : x ≠ S) : x = T ∨ x = Z := by cases x <;> simp_all

theorem ort {U V : IH} (hU : U ≠ S) (hV : V ≠ S) (h : U ≠ V) : (U, V) ∈ D.orth := by
  rw [orth_def]; cases U <;> cases V <;> simp_all

theorem ort_ne {U V : IH} (h : (U, V) ∈ D.orth) : U ≠ S ∧ U ≠ V := by
  rw [orth_def] at h; cases U <;> cases V <;> simp_all

theorem catchU (U : IH) (hU : U ≠ S) (m : ℕ) : ∃ B : Set GG, B.Finite ∧ ∀ z, Dirn (D.ρ U) z →
    ∃ g ∈ B, ∀ᶠ k in atTop, (m : ℝ) < gp (Tr.pt (D.ρ U) 1) (Tr.pt (D.ρ U) g) (z k) := by
  rcases orT hU with rfl | rfl
  · exact catch_dir tpT fin_T m
  · exact catch_dir tpC fin_C m

theorem not_S {s a z} (h : Rep D s a z) {U : IH} (hU : U ∈ s) : U ≠ S := by
  rintro rfl
  exact no_S _ (h.2.1 S hU).2

open Classical in
theorem compact (d : GG → GG → ℝ) : CompactSpace (D.H d).Boundary := by
  constructor
  rw [isCompact_iff_ultrafilter_le_nhds]
  intro f _
  choose s a z hr ht using bd_rep D d
  let α : (D.H d).Boundary → IH → ℝ := fun q U => if U ∈ s q then a q U else 0
  have α0 : ∀ q U, 0 ≤ α q U := by
    intro q U
    show 0 ≤ if U ∈ s q then a q U else 0
    split_ifs with h
    · exact ((hr q).2.1 U h).1.le
    · exact le_rfl
  have αs : ∀ q, α q T + α q Z = 1 := by
    intro q
    rw [← (hr q).2.2]
    have hsub : s q ⊆ {T, Z} := by
      intro U hU
      rcases orT (not_S (hr q) hU) with rfl | rfl <;> simp
    have hsum := Finset.sum_subset_zero_on_sdiff (f := a q) (g := α q) hsub
      (fun U hU => if_neg (Finset.mem_sdiff.1 hU).2) (fun U hU => (if_pos hU).symm)
    rw [hsum, Finset.sum_pair (by simp)]
  have αI : ∀ q U, U ≠ S → α q U ∈ Set.Icc (0:ℝ) 1 := by
    intro q U hU
    refine ⟨α0 q U, ?_⟩
    have := αs q
    have h1 := α0 q T
    have h2 := α0 q Z
    rcases orT hU with rfl | rfl <;> linarith
  have lim : ∀ U, ∃ t : ℝ, U ≠ S → Tendsto (fun q => α q U) f (nhds t) := by
    intro U
    by_cases hU : U = S
    · exact ⟨0, fun h => absurd hU h⟩
    · obtain ⟨t, _, h⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).ultrafilter_le_nhds
        (f.map fun q => α q U) (by
          rw [le_principal_iff]
          show ∀ᶠ q in (f : Filter _), α q U ∈ Set.Icc (0:ℝ) 1
          exact Eventually.of_forall fun q => αI q U hU)
      exact ⟨t, fun _ => h⟩
  choose τ hτ using lim
  have τ0 : ∀ U, U ≠ S → 0 ≤ τ U := fun U hU =>
    ge_of_tendsto (hτ U hU) (Eventually.of_forall fun q => α0 q U)
  have τs : τ T + τ Z = 1 := by
    have h1 := (hτ T (by simp)).add (hτ Z (by simp))
    have h2 : (fun q => α q T + α q Z) = fun _ => (1:ℝ) := funext αs
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have ins : ∀ U, U ≠ S → 0 < τ U → ∀ᶠ q in (f : Filter _), U ∈ s q := by
    intro U hU h
    filter_upwards [(hτ U hU).eventually (lt_mem_nhds h)] with q hq
    by_contra h1
    have : α q U = 0 := if_neg h1
    rw [this] at hq
    exact lt_irrefl _ hq
  have getg : ∀ U, ∀ m : ℕ, ∃ g : GG, U ≠ S → 0 < τ U → ∀ᶠ q in (f : Filter _),
      ∀ᶠ k in atTop, (m : ℝ) < gp (Tr.pt (D.ρ U) 1) (Tr.pt (D.ρ U) g) (z q U k) := by
    intro U m
    by_cases hU : U ≠ S ∧ 0 < τ U
    · obtain ⟨B, hB, h⟩ := catchU U hU.1 m
      have h1 : (⋃ g ∈ B, {q | ∀ᶠ k in atTop,
          (m : ℝ) < gp (Tr.pt (D.ρ U) 1) (Tr.pt (D.ρ U) g) (z q U k)}) ∈ f := by
        filter_upwards [ins U hU.1 hU.2] with q hq
        obtain ⟨g, hg, h2⟩ := h (z q U) ((hr q).2.1 U hq).2
        exact Set.mem_biUnion hg h2
      rw [Ultrafilter.finite_biUnion_mem_iff hB] at h1
      obtain ⟨g, _, h2⟩ := h1
      exact ⟨g, fun _ _ => h2⟩
    · exact ⟨1, fun h1 h2 => absurd ⟨h1, h2⟩ hU⟩
  choose g hg using getg
  have gg : ∀ U, U ≠ S → 0 < τ U → ∀ m n : ℕ, min (m : ℝ) n <
      gp (Tr.pt (D.ρ U) 1) (Tr.pt (D.ρ U) (g U m)) (Tr.pt (D.ρ U) (g U n)) := by
    intro U h1 h2 m n
    obtain ⟨q, h3, h4⟩ := ((hg U m h1 h2).and (hg U n h1 h2)).exists
    obtain ⟨k, h5, h6⟩ := (h3.and h4).exists
    rw [Tr.gp_comm _ (Tr.pt (D.ρ U) (g U n))] at h6
    exact (lt_min (lt_of_le_of_lt (min_le_left _ _) h5)
      (lt_of_le_of_lt (min_le_right _ _) h6)).trans_le (Tr.gpm _ _ _ _)
  let sp : Finset IH := ({T, Z} : Finset IH).filter fun U => 0 < τ U
  have msp : ∀ U, U ∈ sp ↔ U ≠ S ∧ 0 < τ U := by
    intro U
    rw [Finset.mem_filter]
    cases U <;> simp
  let zp : (U : IH) → ℕ → Tr (D.ρ U) := fun U m => Tr.pt (D.ρ U) (g U m)
  have hp : Rep D sp τ zp := by
    refine ⟨?_, ?_, ?_⟩
    · intro U hU V hV hne
      exact ort ((msp U).1 hU).1 ((msp V).1 hV).1 hne
    · intro U hU
      obtain ⟨h1, h2⟩ := (msp U).1 hU
      refine ⟨h2, fun R => ⟨⌈R⌉₊, fun n hn m hm => ?_⟩⟩
      refine lt_of_le_of_lt ?_ (gg U h1 h2 n m)
      have hR := Nat.le_ceil R
      have hn' : ((⌈R⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
      have hm' : ((⌈R⌉₊ : ℕ) : ℝ) ≤ m := by exact_mod_cast hm
      exact le_min (hR.trans hn') (hR.trans hm')
    · rw [Finset.sum_filter_of_ne, Finset.sum_pair (by simp), τs]
      intro U hU hne
      have : U ≠ S := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hU
        rcases hU with rfl | rfl <;> simp
      exact lt_of_le_of_ne (τ0 U this) (Ne.symm hne)
  refine ⟨bd D d sp τ zp hp, Set.mem_univ _, ?_⟩
  rw [TopologicalSpace.nhds_generateFrom]
  refine le_iInf₂ fun W hW => ?_
  obtain ⟨hpW, A, rfl⟩ := hW
  rw [le_principal_iff]
  obtain ⟨R, hR, ε, hε, hA⟩ := hpW
  let m : ℕ := ⌈R⌉₊
  have hmR : R ≤ m := Nat.le_ceil R
  have E1 : ∀ᶠ q in (f : Filter _), ∀ U ∈ sp, U ∈ s q ∧
      (∀ᶠ k in atTop, (m : ℝ) < gp (Tr.pt (D.ρ U) 1) (Tr.pt (D.ρ U) (g U m)) (z q U k)) ∧
      ∀ V ∈ ({T, Z} : Finset IH), |α q V / α q U - τ V / τ U| < ε / 2 := by
    rw [Filter.eventually_all_finset]
    intro U hU
    obtain ⟨h1, h2⟩ := (msp U).1 hU
    refine (ins U h1 h2).and ((hg U m h1 h2).and ?_)
    rw [Filter.eventually_all_finset]
    intro V hV
    have hVS : V ≠ S := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hV
      rcases hV with rfl | rfl <;> simp
    have h3 := (hτ V hVS).div (hτ U h1) h2.ne'
    have h4 := (Metric.tendsto_nhds.1 h3) (ε / 2) (by linarith)
    filter_upwards [h4] with q hq
    rwa [Real.dist_eq] at hq
  filter_upwards [E1] with q hq
  show A ∈ q.1
  rw [ht q]
  refine ⟨m, by linarith, ε / 2, by linarith, fun x hx => hA ?_⟩
  have hx' := (mem_int D d (s q) (a q) (z q) m (ε / 2) x).1 hx
  refine (mem_int D d sp τ zp R ε x).2 fun U hU => ?_
  obtain ⟨hUs, hUg, hUV⟩ := hq U hU
  obtain ⟨hUS, hUτ⟩ := (msp U).1 hU
  obtain ⟨x1, x2, x3⟩ := hx' U hUs
  have αU : α q U = a q U := if_pos hUs
  have key : ∀ V, V ≠ S → |τ V / τ U - (D.ρ V).r 1 x / (D.ρ U).r 1 x| < ε := by
    intro V hV
    have h1 : |α q V / α q U - (D.ρ V).r 1 x / (D.ρ U).r 1 x| < ε / 2 := by
      by_cases hVs : V ∈ s q
      · have : α q V = a q V := if_pos hVs
        rw [this, αU]
        exact x2 V hVs
      · have : α q V = 0 := if_neg hVs
        rw [this, zero_div, zero_sub, abs_neg, abs_of_nonneg
          (div_nonneg ((D.ρ V).nonneg _ _) ((D.ρ U).nonneg _ _))]
        apply x3
        intro W hW
        exact ort hV (not_S (hr q) hW) (fun h => hVs (h ▸ hW))
    have h2 := hUV V (by rcases orT hV with rfl | rfl <;> simp)
    rw [abs_sub_comm] at h2
    calc _ = |(τ V / τ U - α q V / α q U) + (α q V / α q U - (D.ρ V).r 1 x / (D.ρ U).r 1 x)| := by
          congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ < ε := by linarith
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop m] with j hj
    obtain ⟨k, h5, h6⟩ := (x1.and hUg).exists
    rw [Tr.gp_comm _ (Tr.pt (D.ρ U) (g U m))] at h6
    have h7 := (lt_min h5 h6).trans_le (Tr.gpm _ _ _ _)
    have h8 := gg U hUS hUτ m j
    rw [min_eq_left (by exact_mod_cast hj)] at h8
    exact lt_of_le_of_lt hmR ((lt_min h7 h8).trans_le (Tr.gpm _ _ _ _))
  · intro V hV
    exact key V ((msp V).1 hV).1
  · intro V hV
    obtain ⟨h1, h2⟩ := ort_ne (hV U hU)
    have h3 : τ V = 0 := by
      by_contra h4
      have : V ∈ sp := (msp V).2 ⟨h1, lt_of_le_of_ne (τ0 V h1) (Ne.symm h4)⟩
      exact (ort_ne (hV V this)).2 rfl
    have h4 := key V h1
    rw [h3, zero_div, zero_sub, abs_neg] at h4
    exact (le_abs_self _).trans_lt h4

end IH

end OMA
namespace OMA

open Filter S_mo_312560 FreeGroup

namespace IK

noncomputable def bb (n : ℕ) : F := of false ^ (n + 1)

noncomputable def cn (n : ℕ) : Q := QuotientGroup.mk (bb n)

noncomputable def ww (n k : ℕ) : GG := (bb n * of true ^ (k : ℤ), Multiplicative.ofAdd (k : ℤ))

theorem AA_one : AA 1 = 0 := by simp [AA, A]

theorem AA_bb (n : ℕ) : AA (bb n)⁻¹ = 0 := by
  have h : ∀ m : ℕ, AA ((of false ^ m)⁻¹) = 0 := by
    intro m
    induction m with
    | zero => rw [pow_zero, inv_one, AA_one]
    | succ m ih =>
      have := AA_lipb ((of false ^ m)⁻¹) false
      have e : (of false ^ (m + 1))⁻¹ = (of false ^ m)⁻¹ * FreeGroup.mk [(false, false)] := by
        rw [pow_succ', mul_inv_rev]; rfl
      rw [e, this, ih]
  exact h (n + 1)

theorem cn_inj {n m : ℕ} (h : cn n = cn m) : n = m := by
  obtain ⟨k, hk⟩ := Q_eq.1 h
  have := congrArg (FreeGroup.lift (fun b : Bool => if b then 1 else Multiplicative.ofAdd (1:ℤ))) hk
  unfold bb at this
  simp only [map_mul, map_pow, map_zpow, FreeGroup.lift_apply_of, Bool.false_eq_true, if_false,
    if_true, one_zpow, mul_one] at this
  have := congrArg Multiplicative.toAdd this
  simp at this
  omega

theorem L1 (n k : ℕ) : (tpL (cn n)).r 1 (ww n k) = k := by
  rw [tpL_r, rep (cn n) (bb n) rfl]
  show (((AA ((bb n)⁻¹ * 1) - AA ((bb n)⁻¹ * (bb n * of true ^ (k:ℤ)))).natAbs : ℕ) : ℝ) = k
  rw [mul_one, AA_bb, inv_mul_cancel_left, AA_zpow]
  simp

theorem L2 (n k l : ℕ) : (tpL (cn n)).r (ww n k) (ww n l) = (((k:ℤ) - l).natAbs : ℝ) := by
  rw [tpL_r, rep (cn n) (bb n) rfl]
  show (((AA ((bb n)⁻¹ * (bb n * of true ^ (k:ℤ))) -
    AA ((bb n)⁻¹ * (bb n * of true ^ (l:ℤ)))).natAbs : ℕ) : ℝ) = _
  rw [inv_mul_cancel_left, inv_mul_cancel_left, AA_zpow, AA_zpow]

theorem C1 (n k : ℕ) : tpC.r 1 (ww n k) = k := by
  rw [tpC_r]
  show ((((0:ℤ) - k).natAbs : ℕ) : ℝ) = k
  simp

theorem C2 (n k l : ℕ) : tpC.r (ww n k) (ww n l) = (((k:ℤ) - l).natAbs : ℝ) := rfl

theorem const (n : ℕ) (U : IK) (h1 : U ≠ Z) (h2 : U ≠ Ln (cn n)) :
    ∃ M : ℝ, ∀ k, (D.ρ U).r 1 (ww n k) = M := by
  cases U with
  | S => exact ⟨0, fun k => tp0_r _ _⟩
  | B =>
    refine ⟨((NB (bb n) : ℕ) : ℝ), fun k => ?_⟩
    show tpB.r _ _ = _
    rw [tpB_r]
    show ((NB ((1:F)⁻¹ * (bb n * of true ^ (k:ℤ))) : ℕ) : ℝ) = _
    rw [inv_one, one_mul, NB_r]
  | Z => exact absurd rfl h1
  | Ln c =>
    have hne : cn n ≠ c := fun h => h2 (by rw [h])
    refine ⟨((AA ((rp c)⁻¹ * 1) - AA ((rp c)⁻¹ * rp (cn n))).natAbs : ℝ), fun k => ?_⟩
    show (tpL c).r _ _ = _
    rw [tpL_r, line_const hne (ww n k).1 (Q_eq.2 ⟨-(k:ℤ), by
      show bb n = bb n * of true ^ (k:ℤ) * _
      rw [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]⟩)]
    rfl

theorem gpw (U : IK) (n k l : ℕ) (h : U = Ln (cn n) ∨ U = Z) :
    gp (Tr.pt (D.ρ U) 1) (Tr.pt (D.ρ U) (ww n k)) (Tr.pt (D.ρ U) (ww n l)) = min (k:ℝ) l := by
  have e : ((k:ℝ) + l - (((k:ℤ) - l).natAbs : ℝ)) / 2 = min (k:ℝ) l := by
    rcases le_total k l with h | h
    · have h' : (k:ℝ) ≤ l := by exact_mod_cast h
      have : (((k:ℤ) - l).natAbs : ℝ) = (l:ℝ) - k := by
        have : ((k:ℤ) - l).natAbs = l - k := by omega
        rw [this, Nat.cast_sub h]
      rw [this, min_eq_left h']; ring
    · have h' : (l:ℝ) ≤ k := by exact_mod_cast h
      have : (((k:ℤ) - l).natAbs : ℝ) = (k:ℝ) - l := by
        have : ((k:ℤ) - l).natAbs = k - l := by omega
        rw [this, Nat.cast_sub h]
      rw [this, min_eq_right h']; ring
  unfold gp
  rw [Tr.dist_pt_pt, Tr.dist_pt_pt, Tr.dist_pt_pt, ← e]
  rcases h with rfl | rfl
  · show ((tpL (cn n)).r _ _ + (tpL (cn n)).r _ _ - (tpL (cn n)).r _ _) / 2 = _
    rw [L1, L1, L2]
  · show (tpC.r _ _ + tpC.r _ _ - tpC.r _ _) / 2 = _
    rw [C1, C1, C2]

theorem one_w (U : IK) (n k : ℕ) (h : U = Ln (cn n) ∨ U = Z) : (D.ρ U).r 1 (ww n k) = k := by
  rcases h with rfl | rfl
  · exact L1 n k
  · exact C1 n k

open Classical in
noncomputable def sn (n : ℕ) : Finset IK := {Ln (cn n), Z}

theorem mem_sn (n : ℕ) (U : IK) : U ∈ sn n ↔ U = Ln (cn n) ∨ U = Z := by simp [sn]

noncomputable def zn (n : ℕ) (U : IK) (k : ℕ) : Tr (D.ρ U) := Tr.pt (D.ρ U) (ww n k)

theorem rep_n (n : ℕ) : Rep D (sn n) (fun _ => 1 / 2) (zn n) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro U hU V hV hne
    show (U, V) ∈ D.orth
    rw [orth_def]
    rcases (mem_sn n U).1 hU with rfl | rfl <;> rcases (mem_sn n V).1 hV with rfl | rfl <;> simp_all
  · intro U hU
    refine ⟨by norm_num, fun R => ⟨⌈R⌉₊ + 1, fun k hk l hl => ?_⟩⟩
    show R < gp _ (Tr.pt _ _) (Tr.pt _ _)
    rw [gpw U n k l ((mem_sn n U).1 hU)]
    have h1 := Nat.le_ceil R
    have h2 : ((⌈R⌉₊ : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast hk
    have h3 : ((⌈R⌉₊ : ℕ) : ℝ) + 1 ≤ l := by exact_mod_cast hl
    apply lt_min <;> linarith
  · rw [sn, Finset.sum_pair (by simp)]; norm_num

noncomputable def pn (d : GG → GG → ℝ) (n : ℕ) : (D.H d).Boundary :=
  bd D d (sn n) (fun _ => 1 / 2) (zn n) (rep_n n)

theorem tail (d) (n : ℕ) (A : Set GG) (hA : A ∈ (pn d n).1) : ∀ᶠ k : ℕ in atTop, ww n k ∈ A := by
  obtain ⟨R, hR, ε, hε, h⟩ := hA
  filter_upwards [eventually_gt_atTop ⌈R⌉₊] with k hk
  apply h
  have hk' : R < k := (Nat.le_ceil R).trans_lt (by exact_mod_cast hk)
  have hk0 : (k:ℝ) ≠ 0 := by linarith
  refine (mem_int D d (sn n) (fun _ => 1 / 2) (zn n) R ε (ww n k)).2 fun U hU => ⟨?_, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop k] with l hl
    show R < gp _ (Tr.pt _ _) (Tr.pt _ _)
    rw [gpw U n k l ((mem_sn n U).1 hU), min_eq_left (by exact_mod_cast hl)]
    exact hk'
  · intro V hV
    rw [one_w U n k ((mem_sn n U).1 hU), one_w V n k ((mem_sn n V).1 hV), div_self hk0]
    norm_num
    exact hε
  · intro X hX
    exfalso
    have h1 := hX _ ((mem_sn n _).2 (Or.inl rfl))
    have h2 := hX _ ((mem_sn n _).2 (Or.inr rfl))
    rw [orth_def] at h1 h2
    cases X <;> simp_all

theorem sep (s : Finset IK) (a z) (h : Rep D s a z) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
    ∀ U ∈ s, ∀ V ∈ s, 2 * ε ≤ a V / a U := by
  have hne : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    have := h.2.2
    simp at this
  have le1 : ∀ U ∈ s, a U ≤ 1 := by
    intro U hU
    rw [← h.2.2]
    exact Finset.single_le_sum (fun V hV => (h.2.1 V hV).1.le) hU
  obtain ⟨V0, h0, hmin⟩ := Finset.exists_min_image s a hne
  refine ⟨a V0 / 2, by linarith [(h.2.1 V0 h0).1], by linarith [le1 V0 h0], fun U hU V hV => ?_⟩
  have h1 := (h.2.1 U hU).1
  rw [le_div_iff₀ h1]
  have h2 := hmin V hV
  have h3 := le1 U hU
  have h4 := (h.2.1 V0 h0).1
  nlinarith

theorem isolate (d) (q : (D.H d).Boundary) : ∃ A ∈ q.1, ∃ s : Finset IK,
    (s : Set IK).Pairwise (fun U V => (U, V) ∈ D.orth) ∧ ∀ n, A ∈ (pn d n).1 → Ln (cn n) ∈ s := by
  obtain ⟨s, a, z, hr, hq⟩ := bd_rep D d q
  obtain ⟨ε, hε, hε1, hsep⟩ := sep s a z hr
  refine ⟨(D.H d).Interior s a z 1 ε, by rw [hq]; exact self_mem D d s a z 1 ε one_pos hε, s, hr.1,
    fun n hn => ?_⟩
  by_contra hns
  have ht := tail d n _ hn
  have ht' : ∀ᶠ k : ℕ in atTop, _ := ht.mono fun k hk => (mem_int D d s a z 1 ε (ww n k)).1 hk
  have big : ∀ M : ℝ, ∃ k : ℕ, M < k ∧ 0 < (k:ℝ) ∧ ww n k ∈ (D.H d).Interior s a z 1 ε := by
    intro M
    obtain ⟨k, h1, h2⟩ := (ht.and (eventually_gt_atTop ⌈M⌉₊)).exists
    refine ⟨k, (Nat.le_ceil M).trans_lt (by exact_mod_cast h2), ?_, h1⟩
    exact_mod_cast (Nat.zero_le _).trans_lt h2
  by_cases hZ : Z ∈ s
  · by_cases hV : ∃ V ∈ s, V ≠ Z
    · obtain ⟨V, hVs, hVZ⟩ := hV
      obtain ⟨M, hM⟩ := const n V hVZ (fun h => hns (h ▸ hVs))
      obtain ⟨k, h1, h2, h3⟩ := big (M / ε)
      have h4 := ((mem_int D d s a z 1 ε (ww n k)).1 h3 Z hZ).2.1 V hVs
      rw [hM, one_w Z n k (Or.inr rfl)] at h4
      have h5 := hsep Z hZ V hVs
      have h6 : M / k < ε := by
        rw [div_lt_iff₀ hε] at h1
        rw [div_lt_iff₀ h2]; linarith
      have h7 := (abs_lt.1 h4).2
      linarith
    · push Not at hV
      obtain ⟨k, _, h2, h3⟩ := big 0
      have h4 := ((mem_int D d s a z 1 ε (ww n k)).1 h3 Z hZ).2.2 (Ln (cn n)) (by
        intro V hVs
        rw [hV V hVs, orth_def]
        simp)
      rw [one_w Z n k (Or.inr rfl), one_w (Ln (cn n)) n k (Or.inl rfl), div_self h2.ne'] at h4
      linarith
  · have hne : s.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      have := hr.2.2
      simp at this
    obtain ⟨U, hU⟩ := hne
    have hUZ : U ≠ Z := fun h => hZ (h ▸ hU)
    have hUS : U ≠ S := by
      rintro rfl
      exact no_S _ (hr.2.1 S hU).2
    obtain ⟨M, hM⟩ := const n U hUZ (fun h => hns (h ▸ hU))
    obtain ⟨k, h1, h2, h3⟩ := big (M * ε)
    obtain ⟨h4, _, h5⟩ := (mem_int D d s a z 1 ε (ww n k)).1 h3 U hU
    obtain ⟨j, hj⟩ := h4.exists
    have h6 := hj.trans_le (Tr.gp_le _ _ _)
    rw [Tr.dist_pt_pt, hM] at h6
    have h7 := h5 Z (by
      intro V hVs
      have hVZ : V ≠ Z := fun h => hZ (h ▸ hVs)
      have hVS : V ≠ S := by
        rintro rfl
        exact no_S _ (hr.2.1 S hVs).2
      rw [orth_def]
      left
      cases V <;> simp_all)
    rw [hM, one_w Z n k (Or.inr rfl), div_lt_iff₀ (by linarith)] at h7
    linarith

theorem noncompact (d : GG → GG → ℝ) : ¬ CompactSpace (D.H d).Boundary := by
  intro hc
  choose A hA s hs hn using isolate d
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun q : (D.H d).Boundary => {p : (D.H d).Boundary | A q ∈ p.1}) (fun q => op D d (A q))
    (fun q _ => Set.mem_iUnion.2 ⟨q, hA q⟩)
  have h1 : ∀ n, ∃ q : t, A q ∈ (pn d n).1 := by
    intro n
    have := ht (Set.mem_univ (pn d n))
    simp only [Set.mem_iUnion] at this
    obtain ⟨q, hq, h⟩ := this
    exact ⟨⟨q, hq⟩, h⟩
  choose f hf using h1
  obtain ⟨n, m, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have h2 := hn _ n (hf n)
  have h3 := hn _ m (hf m)
  rw [← he] at h3
  have h4 : Ln (cn n) ≠ Ln (cn m) := by
    intro h
    injection h with h
    exact hne (cn_inj h)
  have h5 : (Ln (cn n), Ln (cn m)) ∈ D.orth := hs _ h2 h3 h4
  rw [orth_def] at h5
  simp at h5

end IK

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_312560.main) := by
  intro h
  obtain ⟨e⟩ := h OMA.GG OMA.IH OMA.IK (OMA.IH.D.H (OMA.wd OMA.SS)) (OMA.IK.D.H (OMA.wd OMA.SS))
    (OMA.Dat.isHHG OMA.IH.good) (OMA.Dat.isHHG OMA.IK.good)
  have := OMA.IH.compact (OMA.wd OMA.SS)
  exact OMA.IK.noncompact (OMA.wd OMA.SS) e.compactSpace