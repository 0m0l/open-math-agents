import OMAStatements.S_mo_412460
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith

/-!
Proof of MO-412460 (Gromov 1987 Section 7.5):
Every geodesic Gromov hyperbolic metric space X embeds isometrically and coboundedly into an
ultracomplete Gromov hyperbolic metric space Y with bijective boundary map and unique isometry
extension.

Construction: for nonempty X, Y is the Isbell-Dress-Lang injective hull E(X)
(Isbell 1964, Dress 1984 Section 1.9, Lang 2013 Propositions 1.3 and 3.1).
For empty X, Y = X with e = id works trivially.
-/

open OMA.S_mo_412460

section InjectiveHull

variable {X : Type} [MetricSpace X]

/-- Functions f : X -> R satisfying d(x, y) <= f(x) + f(y) for all x, y in X. -/
private structure Delta (X : Type) [MetricSpace X] where
  val : X → ℝ
  triangle : ∀ x y : X, dist x y ≤ val x + val y

private lemma Delta.nonneg (f : Delta X) (x : X) : 0 ≤ f.val x := by
  have h := f.triangle x x
  rw [dist_self] at h
  linarith

private lemma star_bddAbove (f : Delta X) (x : X) :
    BddAbove (Set.range fun y : X => dist x y - f.val y) := by
  refine ⟨f.val x, ?_⟩
  rintro _ ⟨y, rfl⟩
  have h := f.triangle x y
  linarith

/-- The Legendre-like dual f*(x) = sup_y (d(x, y) - f(y)). -/
private noncomputable def star (f : Delta X) (x : X) : ℝ :=
  sSup (Set.range fun y : X => dist x y - f.val y)

private lemma star_le [Nonempty X] (f : Delta X) (x : X) : star f x ≤ f.val x := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨y, rfl⟩
  have h := f.triangle x y
  linarith

private lemma le_star (f : Delta X) (x y : X) : dist x y - f.val y ≤ star f x :=
  le_csSup (star_bddAbove f x) ⟨y, rfl⟩

private lemma star_lip [Nonempty X] (f g : Delta X) {M : ℝ}
    (hfg : ∀ z : X, |f.val z - g.val z| ≤ M) (x : X) :
    |star f x - star g x| ≤ M := by
  have h1 : star f x ≤ star g x + M := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨y, rfl⟩
    have hmy : g.val y - f.val y ≤ M := by
      have := (abs_le.mp (hfg y)).1
      linarith
    have hgy := le_star g x y
    linarith
  have h2 : star g x ≤ star f x + M := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨y, rfl⟩
    have hmy : f.val y - g.val y ≤ M := (abs_le.mp (hfg y)).2
    have hfy := le_star f x y
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Dress's averaging map q(f) = (f + f*) / 2 on Delta(X). -/
private noncomputable def step (f : Delta X) : Delta X where
  val x := (f.val x + star f x) / 2
  triangle x y := by
    have h1 := le_star f x y
    have h2 := le_star f y x
    rw [dist_comm] at h2
    linarith

private lemma step_le [Nonempty X] (f : Delta X) (x : X) : (step f).val x ≤ f.val x := by
  have h := star_le f x
  show (f.val x + star f x) / 2 ≤ f.val x
  linarith

private lemma step_lip [Nonempty X] (f g : Delta X) {M : ℝ}
    (hfg : ∀ z : X, |f.val z - g.val z| ≤ M) (x : X) :
    |(step f).val x - (step g).val x| ≤ M := by
  have h1 := abs_le.mp (hfg x)
  have h2 := abs_le.mp (star_lip f g hfg x)
  show |(f.val x + star f x) / 2 - (g.val x + star g x) / 2| ≤ M
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Iterates of Dress's map q^n(h). -/
private noncomputable def iter (n : ℕ) (h : Delta X) : Delta X :=
  step^[n] h

private lemma iter_succ (n : ℕ) (h : Delta X) : iter (n + 1) h = step (iter n h) :=
  Function.iterate_succ_apply' step n h

private lemma iter_antitone [Nonempty X] (h : Delta X) {m n : ℕ} (hmn : m ≤ n) (x : X) :
    (iter n h).val x ≤ (iter m h).val x := by
  induction hmn with
  | refl => exact le_rfl
  | step _ ih =>
    rw [iter_succ]
    exact le_trans (step_le _ x) ih

private lemma iter_lip [Nonempty X] (f g : Delta X) {M : ℝ}
    (hfg : ∀ z : X, |f.val z - g.val z| ≤ M) (n : ℕ) (x : X) :
    |(iter n f).val x - (iter n g).val x| ≤ M := by
  induction n generalizing x with
  | zero => exact hfg x
  | succ k ih =>
    rw [iter_succ, iter_succ]
    exact step_lip (iter k f) (iter k g) ih x

private lemma iter_bddBelow (h : Delta X) (x : X) :
    BddBelow (Set.range fun n : ℕ => (iter n h).val x) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (iter n h).nonneg x

/-- Pointwise limit p(h)(x) = inf_n q^n(h)(x) of Dress's iteration. -/
private noncomputable def retractVal (h : Delta X) (x : X) : ℝ :=
  sInf (Set.range fun n : ℕ => (iter n h).val x)

private lemma retractVal_le_iter (h : Delta X) (n : ℕ) (x : X) :
    retractVal h x ≤ (iter n h).val x :=
  csInf_le (iter_bddBelow h x) ⟨n, rfl⟩

private lemma retractVal_le (h : Delta X) (x : X) : retractVal h x ≤ h.val x :=
  retractVal_le_iter h 0 x

private lemma retractVal_nonneg (h : Delta X) (x : X) : 0 ≤ retractVal h x := by
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨n, rfl⟩
  exact (iter n h).nonneg x

private lemma retractVal_approx [Nonempty X] (h : Delta X) (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (iter n h).val x < retractVal h x + ε := by
  have hlt : retractVal h x < retractVal h x + ε := by linarith
  obtain ⟨_, ⟨N, rfl⟩, hN⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hlt
  exact ⟨N, fun n hn => lt_of_le_of_lt (iter_antitone h hn x) hN⟩

private lemma retractVal_triangle [Nonempty X] (h : Delta X) (x y : X) :
    dist x y ≤ retractVal h x + retractVal h y := by
  by_contra hlt
  have hlt := lt_of_not_ge hlt
  set ε : ℝ := (dist x y - (retractVal h x + retractVal h y)) / 2 with hεdef
  have hε : 0 < ε := by linarith
  obtain ⟨Nx, hNx⟩ := retractVal_approx h x hε
  obtain ⟨Ny, hNy⟩ := retractVal_approx h y hε
  set N := max Nx Ny
  have hx := hNx N (le_max_left _ _)
  have hy := hNy N (le_max_right _ _)
  have htri := (iter N h).triangle x y
  linarith

private lemma retractVal_extremal [Nonempty X] (h : Delta X) (x : X) :
    retractVal h x = sSup (Set.range fun y : X => dist x y - retractVal h y) := by
  have hbdd : BddAbove (Set.range fun y : X => dist x y - retractVal h y) := by
    refine ⟨retractVal h x, ?_⟩
    rintro _ ⟨y, rfl⟩
    have := retractVal_triangle h x y
    linarith
  apply le_antisymm
  · by_contra hlt
    have hlt := lt_of_not_ge hlt
    set S := sSup (Set.range fun y : X => dist x y - retractVal h y)
    set ε : ℝ := (retractVal h x - S) / 2 with hεdef
    have hε : 0 < ε := by linarith
    obtain ⟨N, hN⟩ := retractVal_approx h x hε
    have hNx : (iter N h).val x < retractVal h x + ε := hN N le_rfl
    have hN1 : retractVal h x ≤ (iter (N + 1) h).val x := retractVal_le_iter h (N + 1) x
    rw [iter_succ] at hN1
    have hstar_gt : retractVal h x - ε < star (iter N h) x := by
      change retractVal h x ≤ ((iter N h).val x + star (iter N h) x) / 2 at hN1
      linarith
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) hstar_gt
    have hpy : retractVal h y ≤ (iter N h).val y := retractVal_le_iter h N y
    have hleS : dist x y - retractVal h y ≤ S := le_csSup hbdd ⟨y, rfl⟩
    linarith
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨y, rfl⟩
    have := retractVal_triangle h x y
    linarith

private lemma retractVal_lip [Nonempty X] (f g : Delta X) {M : ℝ}
    (hfg : ∀ z : X, |f.val z - g.val z| ≤ M) (x : X) :
    |retractVal f x - retractVal g x| ≤ M := by
  have h1 : retractVal f x ≤ retractVal g x + M := by
    by_contra hlt
    have hlt := lt_of_not_ge hlt
    set ε : ℝ := (retractVal f x - (retractVal g x + M)) / 2 with hεdef
    have hε : 0 < ε := by linarith
    obtain ⟨N, hN⟩ := retractVal_approx g x hε
    have hgn : (iter N g).val x < retractVal g x + ε := hN N le_rfl
    have hfn : retractVal f x ≤ (iter N f).val x := retractVal_le_iter f N x
    have hlip := (abs_le.mp (iter_lip f g hfg N x)).2
    linarith
  have h2 : retractVal g x ≤ retractVal f x + M := by
    by_contra hlt
    have hlt := lt_of_not_ge hlt
    set ε : ℝ := (retractVal g x - (retractVal f x + M)) / 2 with hεdef
    have hε : 0 < ε := by linarith
    obtain ⟨N, hN⟩ := retractVal_approx f x hε
    have hfn : (iter N f).val x < retractVal f x + ε := hN N le_rfl
    have hgn : retractVal g x ≤ (iter N g).val x := retractVal_le_iter g N x
    have hlip := (abs_le.mp (iter_lip f g hfg N x)).1
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The Isbell-Dress-Lang injective hull E(X) of a metric space X. -/
private structure InjectiveHull (X : Type) [MetricSpace X] where
  val : X → ℝ
  triangle : ∀ x y : X, dist x y ≤ val x + val y
  extremal : ∀ x : X, val x = sSup (Set.range fun y : X => dist x y - val y)

private lemma InjectiveHull.ext {f g : InjectiveHull X} (h : ∀ x : X, f.val x = g.val x) :
    f = g := by
  cases f
  cases g
  simp only [InjectiveHull.mk.injEq]
  exact funext h

private def InjectiveHull.toDelta (f : InjectiveHull X) : Delta X :=
  ⟨f.val, f.triangle⟩

private lemma InjectiveHull.nonneg (f : InjectiveHull X) (x : X) : 0 ≤ f.val x :=
  f.toDelta.nonneg x

private lemma InjectiveHull.lip [Nonempty X] (f : InjectiveHull X) (x y : X) :
    f.val x - f.val y ≤ dist x y := by
  rw [f.extremal x]
  have hle : sSup (Set.range fun z : X => dist x z - f.val z) ≤ dist x y + f.val y := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨z, rfl⟩
    have h1 := dist_triangle x y z
    have h2 := f.triangle y z
    linarith
  linarith

private lemma hullDist_bddAbove [Nonempty X] (f g : InjectiveHull X) :
    BddAbove (Set.range fun x : X => |f.val x - g.val x|) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine ⟨f.val x₀ + g.val x₀, ?_⟩
  rintro _ ⟨x, rfl⟩
  have h1 := f.lip x x₀
  have h2 := g.triangle x x₀
  have h3 := g.lip x x₀
  have h4 := f.triangle x x₀
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private noncomputable def hullDist (f g : InjectiveHull X) : ℝ :=
  sSup (Set.range fun x : X => |f.val x - g.val x|)

private lemma abs_sub_le_hullDist [Nonempty X] (f g : InjectiveHull X) (x : X) :
    |f.val x - g.val x| ≤ hullDist f g :=
  le_csSup (hullDist_bddAbove f g) ⟨x, rfl⟩

private lemma hullDist_le [Nonempty X] (f g : InjectiveHull X) {M : ℝ}
    (h : ∀ x : X, |f.val x - g.val x| ≤ M) : hullDist f g ≤ M := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  exact h x

private lemma hullDist_self [Nonempty X] (f : InjectiveHull X) : hullDist f f = 0 := by
  apply le_antisymm
  · exact hullDist_le f f (fun x => by simp)
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    have h := abs_sub_le_hullDist f f x₀
    simpa using h

private lemma hullDist_comm (f g : InjectiveHull X) : hullDist f g = hullDist g f := by
  unfold hullDist
  congr 1
  ext r
  simp only [Set.mem_range]
  constructor <;> rintro ⟨x, rfl⟩ <;> exact ⟨x, abs_sub_comm _ _⟩

private lemma hullDist_triangle [Nonempty X] (f g h : InjectiveHull X) :
    hullDist f h ≤ hullDist f g + hullDist g h := by
  refine hullDist_le f h (fun x => ?_)
  have h1 := abs_sub_le_hullDist f g x
  have h2 := abs_sub_le_hullDist g h x
  have h3 := abs_sub_le (f.val x) (g.val x) (h.val x)
  linarith

private lemma hullDist_eq_zero [Nonempty X] {f g : InjectiveHull X} (h : hullDist f g = 0) :
    f = g := by
  apply InjectiveHull.ext
  intro x
  have hx := abs_sub_le_hullDist f g x
  rw [h] at hx
  have h0 : |f.val x - g.val x| = 0 := le_antisymm hx (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp h0)

private noncomputable instance instMetricSpaceInjectiveHull [Nonempty X] :
    MetricSpace (InjectiveHull X) where
  dist := hullDist
  dist_self := hullDist_self
  dist_comm := hullDist_comm
  dist_triangle := hullDist_triangle
  eq_of_dist_eq_zero := hullDist_eq_zero

/-- Dress's canonical 1-Lipschitz retraction p : Delta(X) -> E(X). -/
private noncomputable def retract [Nonempty X] (h : Delta X) : InjectiveHull X where
  val := retractVal h
  triangle := retractVal_triangle h
  extremal := retractVal_extremal h

private lemma retract_le [Nonempty X] (h : Delta X) (x : X) : (retract h).val x ≤ h.val x :=
  retractVal_le h x

private lemma retract_lip [Nonempty X] (f g : Delta X) {M : ℝ}
    (hfg : ∀ z : X, |f.val z - g.val z| ≤ M) :
    dist (retract f) (retract g) ≤ M :=
  hullDist_le (retract f) (retract g) (retractVal_lip f g hfg)

private lemma retract_fixed [Nonempty X] (f : InjectiveHull X) : retract f.toDelta = f := by
  have hstep : step f.toDelta = f.toDelta := by
    cases f with | mk val tri ext =>
      simp only [InjectiveHull.toDelta, step, Delta.mk.injEq]
      funext x
      have hx : star ⟨val, tri⟩ x = val x := (ext x).symm
      rw [hx]
      linarith
  have hiter : ∀ n : ℕ, iter n f.toDelta = f.toDelta := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih => rw [iter_succ, ih, hstep]
  apply InjectiveHull.ext
  intro x
  show retractVal f.toDelta x = f.val x
  unfold retractVal
  apply le_antisymm
  · exact csInf_le (iter_bddBelow f.toDelta x) ⟨0, rfl⟩
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [hiter n]
    exact le_rfl

/-- Canonical Kuratowski-Isbell isometric embedding e : X -> E(X). -/
private noncomputable def embed (x : X) : InjectiveHull X where
  val y := dist x y
  triangle y z := dist_triangle_left y z x
  extremal y := by
    have hbdd : BddAbove (Set.range fun z : X => dist y z - dist x z) := by
      refine ⟨dist x y, ?_⟩
      rintro _ ⟨z, rfl⟩
      have h := dist_triangle_left y z x
      linarith
    apply le_antisymm
    · have hx : dist x y = dist y x - dist x x := by rw [dist_self, sub_zero, dist_comm]
      rw [hx]
      exact le_csSup hbdd ⟨x, rfl⟩
    · refine csSup_le ⟨dist y x - dist x x, ⟨x, rfl⟩⟩ ?_
      rintro _ ⟨z, rfl⟩
      have h := dist_triangle_left y z x
      linarith

private lemma dist_embed [Nonempty X] (f : InjectiveHull X) (x : X) :
    dist f (embed x) = f.val x := by
  apply le_antisymm
  · refine hullDist_le f (embed x) (fun y => ?_)
    have h1 := f.lip y x
    have h2 := f.triangle y x
    rw [dist_comm] at h1 h2
    change |f.val y - dist x y| ≤ f.val x
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hx := abs_sub_le_hullDist f (embed x) x
    have hnn := f.nonneg x
    change |f.val x - dist x x| ≤ dist f (embed x) at hx
    rw [dist_self, sub_zero, abs_of_nonneg hnn] at hx
    exact hx

private lemma embed_isometry [Nonempty X] : Isometry (embed (X := X)) := by
  rw [isometry_iff_dist_eq]
  intro x y
  rw [dist_embed]
  rfl

/-- Extension of an isometry phi : X ≃ᵢ X to E(X) via f |-> f ∘ phi⁻¹. -/
private noncomputable def extendIsomFun (φ : X ≃ᵢ X) (f : InjectiveHull X) : InjectiveHull X where
  val y := f.val (φ.symm y)
  triangle y z := by
    have h := f.triangle (φ.symm y) (φ.symm z)
    rw [φ.symm.dist_eq] at h
    exact h
  extremal y := by
    rw [f.extremal (φ.symm y)]
    congr 1
    ext r
    simp only [Set.mem_range]
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨φ w, ?_⟩
      rw [φ.symm_apply_apply]
      have hd : dist y (φ w) = dist (φ.symm y) w := by
        simpa [φ.symm_apply_apply] using (φ.symm.dist_eq y (φ w)).symm
      rw [hd]
    · rintro ⟨z, rfl⟩
      refine ⟨φ.symm z, ?_⟩
      have hd : dist (φ.symm y) (φ.symm z) = dist y z := φ.symm.dist_eq y z
      rw [hd]

private noncomputable def extendIsom [Nonempty X] (φ : X ≃ᵢ X) :
    InjectiveHull X ≃ᵢ InjectiveHull X where
  toEquiv :=
    { toFun := extendIsomFun φ
      invFun := extendIsomFun φ.symm
      left_inv := fun f => InjectiveHull.ext (fun y => by simp [extendIsomFun])
      right_inv := fun f => InjectiveHull.ext (fun y => by simp [extendIsomFun]) }
  isometry_toFun := by
    rw [isometry_iff_dist_eq]
    intro f g
    change hullDist (extendIsomFun φ f) (extendIsomFun φ g) = hullDist f g
    unfold hullDist
    congr 1
    ext r
    simp only [Set.mem_range, extendIsomFun]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨φ.symm y, rfl⟩
    · rintro ⟨w, rfl⟩
      exact ⟨φ w, by simp⟩

private lemma extendIsom_embed [Nonempty X] (φ : X ≃ᵢ X) (x : X) :
    extendIsom φ (embed x) = embed (φ x) := by
  apply InjectiveHull.ext
  intro y
  change dist x (φ.symm y) = dist (φ x) y
  simpa [φ.apply_symm_apply] using (φ.dist_eq x (φ.symm y)).symm

private lemma extendIsom_unique [Nonempty X] (φ : X ≃ᵢ X) (ψ : InjectiveHull X ≃ᵢ InjectiveHull X)
    (hψ : ∀ x : X, ψ (embed x) = embed (φ x)) :
    ψ = extendIsom φ := by
  apply IsometryEquiv.ext
  intro f
  apply InjectiveHull.ext
  intro y
  have h1 : (ψ f).val y = dist (ψ f) (embed y) := (dist_embed (ψ f) y).symm
  have h2 : embed y = ψ (embed (φ.symm y)) := by
    rw [hψ (φ.symm y), φ.apply_symm_apply]
  rw [h1, h2, ψ.dist_eq, dist_embed]
  rfl

/-- Four-point inequality implied by Gromov delta-hyperbolicity. -/
private lemma four_point_of_hyperbolic {Y : Type*} [MetricSpace Y] {δ : ℝ}
    (hδ : IsGromovHyperbolic Y δ) (x y z w : Y) :
    dist x y + dist z w ≤ max (dist x z + dist y w) (dist x w + dist y z) + 2 * δ := by
  have h := hδ w x z y
  unfold gromovProduct at h
  rcases min_le_iff.mp (sub_le_iff_le_add.mp h) with h1 | h2
  · have : dist x y + dist z w ≤ dist x z + dist y w + 2 * δ := by
      have hc1 : dist w z = dist z w := dist_comm _ _
      have hc2 : dist w y = dist y w := dist_comm _ _
      linarith
    exact le_trans this (by linarith [le_max_left (dist x z + dist y w) (dist x w + dist y z)])
  · have : dist x y + dist z w ≤ dist x w + dist y z + 2 * δ := by
      have hc1 : dist w z = dist z w := dist_comm _ _
      have hc2 : dist w x = dist x w := dist_comm _ _
      have hc3 : dist z y = dist y z := dist_comm _ _
      linarith
    exact le_trans this (by linarith [le_max_right (dist x z + dist y w) (dist x w + dist y z)])

/-- Lang (2013) Proposition 1.3: for geodesic delta-hyperbolic X, E(X) lies within 2*delta + 1
of e(X). -/
private lemma cobounded_hull [Nonempty X] {δ : ℝ}
    (hδ : IsGromovHyperbolic X δ) (hGeo : IsGeodesic X) (f : InjectiveHull X) :
    ∃ m : X, dist f (embed m) ≤ 2 * δ + 1 := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hlt : f.val x₀ - 1 / 2 < sSup (Set.range fun y : X => dist x₀ y - f.val y) := by
    rw [← f.extremal x₀]
    linarith
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) hlt
  obtain ⟨γ, hγ0, hγL, hγd⟩ := hGeo x₀ y
  set t : ℝ := min (f.val x₀) (dist x₀ y)
  have ht0 : 0 ≤ t := le_min (f.nonneg x₀) dist_nonneg
  have htL : t ≤ dist x₀ y := min_le_right _ _
  set m : X := γ t
  have hdm0 : dist x₀ m = t := by
    rw [← hγ0]
    have h := hγd 0 t le_rfl dist_nonneg ht0 htL
    rw [h, zero_sub, abs_neg, abs_of_nonneg ht0]
  have hdmy : dist m y = dist x₀ y - t := by
    nth_rw 1 [← hγL]
    have h := hγd t (dist x₀ y) ht0 htL dist_nonneg le_rfl
    rw [h, abs_of_nonpos (by linarith)]
    linarith
  have hfx : f.val x₀ - dist m x₀ ≤ 1 / 2 := by
    rw [dist_comm, hdm0]
    unfold t
    rcases le_total (f.val x₀) (dist x₀ y) with hle | hle
    · rw [min_eq_left hle]; linarith
    · rw [min_eq_right hle]
      have hfy := f.nonneg y
      linarith
  have hfy : f.val y - dist m y ≤ 1 / 2 := by
    rw [hdmy]
    unfold t
    rcases le_total (f.val x₀) (dist x₀ y) with hle | hle
    · rw [min_eq_left hle]; linarith
    · rw [min_eq_right hle]; linarith
  refine ⟨m, ?_⟩
  rw [dist_embed, f.extremal m]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨z, rfl⟩
  have h4 := four_point_of_hyperbolic hδ m z x₀ y
  have hsum : dist x₀ y = dist m x₀ + dist m y := by rw [dist_comm m x₀, hdm0, hdmy]; linarith
  have htri_zy := f.triangle z y
  have htri_zx := f.triangle z x₀
  rcases le_max_iff.mp (by linarith : dist m z + dist x₀ y - 2 * δ ≤
      max (dist m x₀ + dist z y) (dist m y + dist z x₀)) with h1 | h2
  · linarith
  · linarith

private lemma gromovProduct_comm {Y : Type*} [MetricSpace Y] (o x y : Y) :
    gromovProduct o x y = gromovProduct o y x := by
  unfold gromovProduct
  rw [dist_comm x y]
  linarith

private lemma gromovProduct_basepoint {Y : Type*} [MetricSpace Y] (o o' x y : Y) :
    gromovProduct o x y - dist o o' ≤ gromovProduct o' x y := by
  unfold gromovProduct
  have h1 := dist_triangle o o' x
  have h2 := dist_triangle o o' y
  linarith

private lemma gromovProduct_approx {Y : Type*} [MetricSpace Y]
    {o o' x x' y y' : Y} {C : ℝ}
    (ho : dist o o' ≤ C) (hx : dist x x' ≤ C) (hy : dist y y' ≤ C) :
    |gromovProduct o x y - gromovProduct o' x' y'| ≤ 3 * C := by
  unfold gromovProduct
  have h1 := dist_triangle o o' x
  have h2 := dist_triangle o' x' x
  have h3 := dist_triangle o' o x'
  have h4 := dist_triangle o x x'
  have h5 := dist_triangle o o' y
  have h6 := dist_triangle o' y' y
  have h7 := dist_triangle o' o y'
  have h8 := dist_triangle o y y'
  have h9 := dist_triangle x x' y
  have h10 := dist_triangle x' y' y
  have h11 := dist_triangle x' x y'
  have h12 := dist_triangle x y y'
  have hco : dist o' o = dist o o' := dist_comm _ _
  have hcx : dist x' x = dist x x' := dist_comm _ _
  have hcy : dist y' y = dist y y' := dist_comm _ _
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Coboundedness transfers Gromov hyperbolicity from X to E(X) with delta' = delta + 6*C. -/
private lemma hyperbolic_hull [Nonempty X] {δ C : ℝ}
    (hδ : IsGromovHyperbolic X δ)
    (hcob : ∀ y : InjectiveHull X, ∃ x : X, dist y (embed x) ≤ C) :
    IsGromovHyperbolic (InjectiveHull X) (δ + 6 * C) := by
  intro o x y z
  obtain ⟨o', ho'⟩ := hcob o
  obtain ⟨x', hx'⟩ := hcob x
  obtain ⟨y', hy'⟩ := hcob y
  obtain ⟨z', hz'⟩ := hcob z
  have hxy := abs_le.mp (gromovProduct_approx ho' hx' hy')
  have hyz := abs_le.mp (gromovProduct_approx ho' hy' hz')
  have hxz := abs_le.mp (gromovProduct_approx ho' hx' hz')
  have hX := hδ o' x' y' z'
  have hexy : gromovProduct (embed o') (embed x') (embed y') = gromovProduct o' x' y' := by
    unfold gromovProduct
    simp only [embed_isometry.dist_eq]
  have heyz : gromovProduct (embed o') (embed y') (embed z') = gromovProduct o' y' z' := by
    unfold gromovProduct
    simp only [embed_isometry.dist_eq]
  have hexz : gromovProduct (embed o') (embed x') (embed z') = gromovProduct o' x' z' := by
    unfold gromovProduct
    simp only [embed_isometry.dist_eq]
  rw [hexy] at hxy
  rw [heyz] at hyz
  rw [hexz] at hxz
  rcases min_le_iff.mp (sub_le_iff_le_add.mp hX) with h1 | h2
  · have : min (gromovProduct o x y) (gromovProduct o y z) ≤ gromovProduct o x y := min_le_left _ _
    linarith
  · have : min (gromovProduct o x y) (gromovProduct o y z) ≤ gromovProduct o y z := min_le_right _ _
    linarith

/-- On a Gromov hyperbolic space, EqvGen gromovRel coincides with gromovRel. -/
private lemma eqvGen_gromovRel_iff {Y : Type*} [MetricSpace Y] {δ : ℝ}
    (hδ : IsGromovHyperbolic Y δ) (x y : GromovSeq Y) :
    Relation.EqvGen (gromovRel (X := Y)) x y ↔ gromovRel x y := by
  constructor
  · intro h
    induction h with
    | rel _ _ hab => exact hab
    | refl a => exact a.2
    | symm a b _ ih =>
      intro o M
      obtain ⟨N, hN⟩ := ih o M
      refine ⟨N, fun m n hm hn => ?_⟩
      rw [gromovProduct_comm]
      exact hN n m hn hm
    | trans a b c _ _ ih1 ih2 =>
      intro o M
      obtain ⟨N1, hN1⟩ := ih1 o (M + δ)
      obtain ⟨N2, hN2⟩ := ih2 o (M + δ)
      refine ⟨max N1 N2, fun m n hm hn => ?_⟩
      have h1 := hN1 m (max N1 N2) (le_trans (le_max_left _ _) hm) (le_max_left _ _)
      have h2 := hN2 (max N1 N2) n (le_max_right _ _) (le_trans (le_max_right _ _) hn)
      have h3 := hδ o (a.1 m) (b.1 (max N1 N2)) (c.1 n)
      have hmin : M + δ ≤ min (gromovProduct o (a.1 m) (b.1 (max N1 N2)))
          (gromovProduct o (b.1 (max N1 N2)) (c.1 n)) := le_min h1 h2
      linarith
  · exact Relation.EqvGen.rel x y

/-- The boundary map induced by embed : X -> E(X) is bijective. -/
private lemma boundaryMap_bijective_hull [Nonempty X] {δ' C : ℝ}
    (hδ' : IsGromovHyperbolic (InjectiveHull X) δ')
    (hcob : ∀ y : InjectiveHull X, ∃ x : X, dist y (embed x) ≤ C) :
    Function.Bijective (boundaryMap (embed (X := X)) embed_isometry) := by
  constructor
  · intro ξ η hEq
    refine Quotient.inductionOn₂ ξ η (fun x y hxy => ?_) hEq
    have hrel := Quotient.exact hxy
    have hgr := (eqvGen_gromovRel_iff hδ' _ _).mp hrel
    apply Quotient.sound
    apply Relation.EqvGen.rel
    intro o M
    obtain ⟨N, hN⟩ := hgr (embed o) M
    refine ⟨N, fun m n hm hn => ?_⟩
    have h := hN m n hm hn
    unfold gromovProduct at h ⊢
    simpa only [embed_isometry.dist_eq] using h
  · intro ζ
    refine Quotient.inductionOn ζ (fun y => ?_)
    let x : ℕ → X := fun n => Classical.choose (hcob (y.1 n))
    have hx : ∀ n : ℕ, dist (y.1 n) (embed (x n)) ≤ C := fun n => Classical.choose_spec (hcob (y.1 n))
    have hxSeq : IsGromovSeq x := by
      intro o M
      obtain ⟨N, hN⟩ := y.2 (embed o) (M + 2 * C)
      refine ⟨N, fun m n hm hn => ?_⟩
      have h1 := hN m n hm hn
      have hdm : dist (y.1 m) (embed (x m)) ≤ C := hx m
      have hdn : dist (y.1 n) (embed (x n)) ≤ C := hx n
      have htm := dist_triangle (embed o) (embed (x m)) (y.1 m)
      have htn := dist_triangle (embed o) (embed (x n)) (y.1 n)
      have htmn1 := dist_triangle (embed (x m)) (y.1 m) (embed (x n))
      have htmn2 := dist_triangle (y.1 m) (y.1 n) (embed (x n))
      have hcm : dist (embed (x m)) (y.1 m) = dist (y.1 m) (embed (x m)) := dist_comm _ _
      unfold gromovProduct at h1 ⊢
      simp only [← embed_isometry.dist_eq]
      linarith [dist_comm (embed (x n)) (y.1 n)]
    refine ⟨Quotient.mk (gromovSetoid X) ⟨x, hxSeq⟩, ?_⟩
    apply Quotient.sound
    apply Relation.EqvGen.rel
    intro o M
    obtain ⟨N, hN⟩ := y.2 o (M + C)
    refine ⟨N, fun m n hm hn => ?_⟩
    have h1 := hN m n hm hn
    have hdm : dist (y.1 m) (embed (x m)) ≤ C := hx m
    have htm := dist_triangle o (embed (x m)) (y.1 m)
    have htmn := dist_triangle (embed (x m)) (y.1 m) (y.1 n)
    have hcm : dist (embed (x m)) (y.1 m) = dist (y.1 m) (embed (x m)) := dist_comm _ _
    unfold gromovProduct at h1 ⊢
    linarith

/-- Hyperconvexity of E(X): any nonempty family of pairwise intersecting closed balls in E(X)
has a common point. -/
private lemma hyperconvex_hull [Nonempty X] {ι : Type*} [Nonempty ι]
    (y : ι → InjectiveHull X) (r : ι → ℝ)
    (hpair : ∀ i j : ι, dist (y i) (y j) ≤ r i + r j) :
    ∃ f : InjectiveHull X, ∀ i : ι, dist f (y i) ≤ r i := by
  have hr : ∀ i : ι, 0 ≤ r i := by
    intro i
    have h := hpair i i
    rw [dist_self] at h
    linarith
  have hbdd : ∀ x : X, BddBelow (Set.range fun i : ι => (y i).val x + r i) := by
    intro x
    refine ⟨0, ?_⟩
    rintro _ ⟨i, rfl⟩
    have h1 := (y i).nonneg x
    have h2 := hr i
    linarith
  let hVal : X → ℝ := fun x => sInf (Set.range fun i : ι => (y i).val x + r i)
  have hDelta : ∀ x z : X, dist x z ≤ hVal x + hVal z := by
    intro x z
    by_contra hlt
    have hlt := lt_of_not_ge hlt
    set ε : ℝ := (dist x z - (hVal x + hVal z)) / 2 with hεdef
    have hε : 0 < ε := by linarith
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) (by linarith : hVal x < hVal x + ε)
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) (by linarith : hVal z < hVal z + ε)
    have htri := (y i).triangle x z
    have hdiff := (abs_le.mp (abs_sub_le_hullDist (y i) (y j) z)).2
    have hp := hpair i j
    change hullDist (y i) (y j) ≤ r i + r j at hp
    linarith
  let f : InjectiveHull X := retract ⟨hVal, hDelta⟩
  refine ⟨f, fun i => ?_⟩
  have hupper : ∀ x : X, f.val x - (y i).val x ≤ r i := by
    intro x
    have h1 : f.val x ≤ hVal x := retract_le ⟨hVal, hDelta⟩ x
    have h2 : hVal x ≤ (y i).val x + r i := csInf_le (hbdd x) ⟨i, rfl⟩
    linarith
  refine hullDist_le f (y i) (fun x => ?_)
  have hlower : (y i).val x - f.val x ≤ r i := by
    rw [(y i).extremal x]
    have hs : sSup (Set.range fun z : X => dist x z - (y i).val z) ≤ f.val x + r i := by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨z, rfl⟩
      have hft := f.triangle x z
      have huz := hupper z
      linarith
    linarith
  exact abs_le.mpr ⟨by linarith, hupper x⟩

/-- Ultracompleteness Part 1: every pair of points in E(X) is joined by a geodesic segment. -/
private lemma geodesicSegment_hull [Nonempty X] (a b : InjectiveHull X) :
    ∃ γ : ℝ → InjectiveHull X, IsGeodesicSegment a b γ := by
  set L : ℝ := dist a b
  have hL0 : 0 ≤ L := dist_nonneg
  let clamp : ℝ → ℝ := fun t => max 0 (min L t)
  have hclamp0 : ∀ t : ℝ, 0 ≤ clamp t := fun t => le_max_left _ _
  have hclampL : ∀ t : ℝ, clamp t ≤ L := fun t => max_le hL0 (min_le_left _ _)
  let mkH : ℝ → Delta X := fun t =>
    { val := fun x => min (a.val x + clamp t) (b.val x + (L - clamp t))
      triangle := fun x z => by
        have haxz := a.triangle x z
        have hbxz := b.triangle x z
        have habz := (abs_le.mp (abs_sub_le_hullDist a b z)).2
        have hbax := (abs_le.mp (abs_sub_le_hullDist a b x)).1
        have hct0 := hclamp0 t
        have hctL := hclampL t
        change a.val z - b.val z ≤ L at habz
        change -L ≤ a.val x - b.val x at hbax
        rcases le_total (a.val x + clamp t) (b.val x + (L - clamp t)) with hx | hx <;>
        rcases le_total (a.val z + clamp t) (b.val z + (L - clamp t)) with hz | hz
        · rw [min_eq_left hx, min_eq_left hz]; linarith
        · rw [min_eq_left hx, min_eq_right hz]; linarith
        · rw [min_eq_right hx, min_eq_left hz]
          have hx2 : a.val x - b.val x ≤ L := (abs_le.mp (abs_sub_le_hullDist a b x)).2
          linarith
        · rw [min_eq_right hx, min_eq_right hz]; linarith }
  let γ : ℝ → InjectiveHull X := fun t => retract (mkH t)
  have hγ0 : γ 0 = a := by
    have hEq : mkH 0 = a.toDelta := by
      cases a with | mk aval atri aext =>
        simp only [mkH, InjectiveHull.toDelta, Delta.mk.injEq]
        funext x
        have hc0 : clamp 0 = 0 := by
          simp only [clamp, min_eq_right hL0, max_self]
        rw [hc0, add_zero, sub_zero]
        have hab := (abs_le.mp (abs_sub_le_hullDist ⟨aval, atri, aext⟩ b x)).2
        change aval x - b.val x ≤ L at hab
        exact min_eq_left (by linarith)
    show retract (mkH 0) = a
    rw [hEq]
    exact retract_fixed a
  have hγL : γ L = b := by
    have hEq : mkH L = b.toDelta := by
      cases b with | mk bval btri bext =>
        simp only [mkH, InjectiveHull.toDelta, Delta.mk.injEq]
        funext x
        have hcL : clamp L = L := by
          simp only [clamp, min_self, max_eq_right hL0]
        rw [hcL, sub_self, add_zero]
        have hab := (abs_le.mp (abs_sub_le_hullDist a ⟨bval, btri, bext⟩ x)).1
        change -L ≤ a.val x - bval x at hab
        exact min_eq_right (by linarith)
    show retract (mkH L) = b
    rw [hEq]
    exact retract_fixed b
  have hlip : ∀ s t : ℝ, 0 ≤ s → s ≤ L → 0 ≤ t → t ≤ L → dist (γ s) (γ t) ≤ |s - t| := by
    intro s t hs0 hsL ht0 htL
    have hcs : clamp s = s := by simp only [clamp, min_eq_right hsL, max_eq_right hs0]
    have hct : clamp t = t := by simp only [clamp, min_eq_right htL, max_eq_right ht0]
    refine retract_lip (mkH s) (mkH t) (fun x => ?_)
    show |min (a.val x + clamp s) (b.val x + (L - clamp s)) -
          min (a.val x + clamp t) (b.val x + (L - clamp t))| ≤ |s - t|
    rw [hcs, hct]
    have h1 : min (a.val x + s) (b.val x + (L - s)) ≤
        min (a.val x + t) (b.val x + (L - t)) + |s - t| := by
      have ha : a.val x + s ≤ a.val x + t + |s - t| := by
        have := le_abs_self (s - t)
        linarith
      have hb : b.val x + (L - s) ≤ b.val x + (L - t) + |s - t| := by
        have := neg_le_abs (s - t)
        linarith
      rw [← min_add_add_right]
      exact le_min (le_trans (min_le_left _ _) ha) (le_trans (min_le_right _ _) hb)
    have h2 : min (a.val x + t) (b.val x + (L - t)) ≤
        min (a.val x + s) (b.val x + (L - s)) + |s - t| := by
      have ha : a.val x + t ≤ a.val x + s + |s - t| := by
        have := neg_le_abs (s - t)
        linarith
      have hb : b.val x + (L - t) ≤ b.val x + (L - s) + |s - t| := by
        have := le_abs_self (s - t)
        linarith
      rw [← min_add_add_right]
      exact le_min (le_trans (min_le_left _ _) ha) (le_trans (min_le_right _ _) hb)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨γ, hγ0, hγL, fun s t hs0 hsL ht0 htL => ?_⟩
  have hle : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ L → dist (γ u) (γ v) = v - u := by
    intro u v hu0 huv hvL
    have h1 := hlip 0 u le_rfl hL0 hu0 (le_trans huv hvL)
    have h2 := hlip u v hu0 (le_trans huv hvL) (le_trans hu0 huv) hvL
    have h3 := hlip v L (le_trans hu0 huv) hvL hL0 le_rfl
    rw [zero_sub, abs_neg, abs_of_nonneg hu0] at h1
    rw [abs_of_nonpos (by linarith)] at h2
    rw [abs_of_nonpos (by linarith)] at h3
    have htri1 := dist_triangle (γ 0) (γ u) (γ L)
    have htri2 := dist_triangle (γ u) (γ v) (γ L)
    rw [hγ0] at h1
    rw [hγL] at h3 htri2
    rw [hγ0, hγL] at htri1
    have hdist : dist a b = L := rfl
    linarith
  rcases le_total s t with hst | hts
  · rw [hle s t hs0 hst htL, abs_of_nonpos (by linarith)]
    linarith
  · rw [dist_comm, hle t s ht0 hts hsL, abs_of_nonneg (by linarith)]

/-- Inductive unit step toward a Gromov sequence z in E(X) via hyperconvexity. -/
private lemma rayStep_hull [Nonempty X] (u : InjectiveHull X)
    (z : GromovSeq (InjectiveHull X)) :
    ∃ (u' : InjectiveHull X) (K : ℕ),
      dist u u' = 1 ∧
      ∀ k : ℕ, K ≤ k → dist u' (z.1 k) = dist u (z.1 k) - 1 := by
  obtain ⟨K, hK⟩ := z.2 u 1
  let ι := Option { k : ℕ // K ≤ k }
  let cent : ι → InjectiveHull X
    | none => u
    | some k => z.1 k.1
  let rad : ι → ℝ
    | none => 1
    | some k => dist u (z.1 k.1) - 1
  have hpair : ∀ i j : ι, dist (cent i) (cent j) ≤ rad i + rad j := by
    rintro (_ | ⟨j, hj⟩) (_ | ⟨k, hk⟩)
    · simp only [cent, rad, dist_self]; linarith
    · simp only [cent, rad]; linarith
    · simp only [cent, rad, dist_comm]; linarith
    · simp only [cent, rad]
      have h := hK j k hj hk
      unfold gromovProduct at h
      linarith
  obtain ⟨u', hu'⟩ := hyperconvex_hull cent rad hpair
  have hdu : dist u' u ≤ 1 := hu' none
  have hdz : ∀ k : ℕ, K ≤ k → dist u' (z.1 k) ≤ dist u (z.1 k) - 1 :=
    fun k hk => hu' (some ⟨k, hk⟩)
  have hK0 := hdz K le_rfl
  have htri0 := dist_triangle u u' (z.1 K)
  have hcomm : dist u u' = dist u' u := dist_comm _ _
  have hdu_eq : dist u u' = 1 := by linarith
  refine ⟨u', K, hdu_eq, fun k hk => ?_⟩
  have hdk := hdz k hk
  have htri := dist_triangle u u' (z.1 k)
  linarith

set_option maxHeartbeats 3000000 in
/-- Ultracompleteness Part 2 (explicit sequence version): builds a geodesic ray gamma from p
converging to z, together with the exact tail distance identity d(gamma(n), z(k)) = d(p, z(k)) - n
needed for gluing bi-infinite geodesic lines. -/
private lemma geodesicRay_of_seq_hull [Nonempty X] {δ' : ℝ}
    (hδ' : IsGromovHyperbolic (InjectiveHull X) δ')
    (p : InjectiveHull X) (z : GromovSeq (InjectiveHull X)) :
    ∃ (γ : ℝ → InjectiveHull X) (cut : ℕ → ℕ),
      IsGeodesicRay p γ ∧
      RayConvergesTo γ (Quotient.mk (gromovSetoid (InjectiveHull X)) z) ∧
      ∀ n k : ℕ, cut n ≤ k → dist (γ (n : ℝ)) (z.1 k) = dist p (z.1 k) - (n : ℝ) := by
  let stepChoice : InjectiveHull X → InjectiveHull X × ℕ := fun u =>
    let h := rayStep_hull u z
    (Classical.choose h, Classical.choose (Classical.choose_spec h))
  have hstep_dist : ∀ u : InjectiveHull X, dist u (stepChoice u).1 = 1 := fun u =>
    (Classical.choose_spec (Classical.choose_spec (rayStep_hull u z))).1
  have hstep_z : ∀ u : InjectiveHull X, ∀ k : ℕ, (stepChoice u).2 ≤ k →
      dist (stepChoice u).1 (z.1 k) = dist u (z.1 k) - 1 := fun u =>
    (Classical.choose_spec (Classical.choose_spec (rayStep_hull u z))).2
  let recData : ℕ → InjectiveHull X × ℕ :=
    Nat.rec (motive := fun _ => InjectiveHull X × ℕ) (p, 0) (fun _ prev =>
      let nxt := stepChoice prev.1
      (nxt.1, max prev.2 nxt.2))
  let nodes : ℕ → InjectiveHull X := fun n => (recData n).1
  let cut : ℕ → ℕ := fun n => (recData n).2
  have hnodes0 : nodes 0 = p := rfl
  have hstep1 : ∀ n : ℕ, dist (nodes n) (nodes (n + 1)) = 1 := fun n => hstep_dist (nodes n)
  have hdist_z : ∀ n k : ℕ, cut n ≤ k → dist (nodes n) (z.1 k) = dist p (z.1 k) - (n : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro k _
      simp [hnodes0]
    | succ m ih =>
      intro k hk
      have hkm : cut m ≤ k := le_trans (le_max_left _ _) hk
      have hkn : (stepChoice (nodes m)).2 ≤ k := le_trans (le_max_right _ _) hk
      have h1 := hstep_z (nodes m) k hkn
      have h2 := ih k hkm
      push_cast
      linarith
  have hnodes_le : ∀ m n : ℕ, m ≤ n → dist (nodes m) (nodes n) ≤ (n : ℝ) - (m : ℝ) := by
    intro m n hmn
    induction hmn with
    | refl => simp
    | @step k hmk ih =>
      have htri := dist_triangle (nodes m) (nodes k) (nodes (k + 1))
      have hs := hstep1 k
      push_cast
      linarith
  have hnodes_dist : ∀ m n : ℕ, m ≤ n → dist (nodes m) (nodes n) = (n : ℝ) - (m : ℝ) := by
    intro m n hmn
    apply le_antisymm (hnodes_le m n hmn)
    set k := max (cut m) (cut n)
    have hm := hdist_z m k (le_max_left _ _)
    have hn := hdist_z n k (le_max_right _ _)
    have htri := dist_triangle (nodes m) (nodes n) (z.1 k)
    linarith
  let seg : ℕ → ℝ → InjectiveHull X := fun n => Classical.choose (geodesicSegment_hull (nodes n) (nodes (n + 1)))
  have hseg : ∀ n : ℕ, IsGeodesicSegment (nodes n) (nodes (n + 1)) (seg n) := fun n => Classical.choose_spec (geodesicSegment_hull (nodes n) (nodes (n + 1)))
  let γ : ℝ → InjectiveHull X := fun t =>
    if t ≤ 0 then p else seg (Nat.floor t) (t - (Nat.floor t : ℝ))
  have hγ0 : γ 0 = p := by simp [γ]
  have hγ_nat : ∀ n : ℕ, γ (n : ℝ) = nodes n := by
    intro n
    cases n with
    | zero => simp [γ, hnodes0]
    | succ m =>
      have hpos : ¬ ((m + 1 : ℕ) : ℝ) ≤ 0 := by
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) m]
      simp only [γ, hpos, ↓reduceIte, Nat.floor_natCast, sub_self]
      exact (hseg (m + 1)).1
  have hγ_seg_left : ∀ m : ℕ, ∀ t : ℝ, (m : ℝ) ≤ t → t < (m : ℝ) + 1 →
      dist (nodes m) (γ t) = t - (m : ℝ) := by
    intro m t hmt htm1
    by_cases ht0 : t ≤ 0
    · have hm0 : m = 0 := by
        by_contra hne
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
        linarith
      subst hm0
      have ht : t = 0 := le_antisymm ht0 (by simpa using hmt)
      subst ht
      simp [hγ0, hnodes0]
    · have hfl : Nat.floor t = m :=
        (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg m) hmt)).mpr ⟨hmt, htm1⟩
      simp only [γ, ht0, ↓reduceIte, hfl]
      have hlen : dist (nodes m) (nodes (m + 1)) = 1 := hstep1 m
      have hd := (hseg m).2.2 0 (t - (m : ℝ)) le_rfl (by linarith) (by linarith) (by linarith)
      rw [(hseg m).1, zero_sub, abs_neg, abs_of_nonneg (by linarith)] at hd
      exact hd
  have hγ_seg_right : ∀ m : ℕ, ∀ t : ℝ, (m : ℝ) ≤ t → t < (m : ℝ) + 1 →
      dist (γ t) (nodes (m + 1)) = (m : ℝ) + 1 - t := by
    intro m t hmt htm1
    by_cases ht0 : t ≤ 0
    · have hm0 : m = 0 := by
        by_contra hne
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
        linarith
      subst hm0
      have ht : t = 0 := le_antisymm ht0 (by simpa using hmt)
      subst ht
      simp only [hγ0, Nat.cast_zero, zero_add, sub_zero]
      exact hstep1 0
    · have hfl : Nat.floor t = m :=
        (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg m) hmt)).mpr ⟨hmt, htm1⟩
      simp only [γ, ht0, ↓reduceIte, hfl]
      have hlen : dist (nodes m) (nodes (m + 1)) = 1 := hstep1 m
      have hd := (hseg m).2.2 (t - (m : ℝ)) 1 (by linarith) (by linarith) (by linarith) (by linarith)
      rw [← hlen, (hseg m).2.1, hlen] at hd
      rw [hd, abs_of_nonpos (by linarith)]
      linarith
  have hγ_upper : ∀ s t : ℝ, 0 ≤ s → s ≤ t → dist (γ s) (γ t) ≤ t - s := by
    intro s t hs0 hst
    set m := Nat.floor s
    set n := Nat.floor t
    have hms : (m : ℝ) ≤ s := Nat.floor_le hs0
    have hsm1 : s < (m : ℝ) + 1 := Nat.lt_floor_add_one s
    have hnt : (n : ℝ) ≤ t := Nat.floor_le (le_trans hs0 hst)
    have htn1 : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
    have hmn : m ≤ n := Nat.floor_mono hst
    by_cases hEq : m = n
    · rw [← hEq] at hnt htn1
      by_cases hs : s ≤ 0
      · have hs' : s = 0 := le_antisymm hs hs0
        subst hs'
        have hm0 : m = 0 := Nat.floor_zero
        rw [hm0] at hnt htn1
        rw [hγ0, ← hnodes0, hγ_seg_left 0 t hnt htn1]
        simp
      · have ht : ¬ t ≤ 0 := by linarith
        have hflt : Nat.floor t = m :=
          (Nat.floor_eq_iff (le_trans hs0 hst)).mpr ⟨hnt, htn1⟩
        simp only [γ, hs, ht, ↓reduceIte, hflt]
        have hlen : dist (nodes m) (nodes (m + 1)) = 1 := hstep1 m
        have hd := (hseg m).2.2 (s - (m : ℝ)) (t - (m : ℝ))
          (by linarith) (by linarith) (by linarith) (by linarith)
        change dist (seg m (s - (m : ℝ))) (seg m (t - (m : ℝ))) ≤ t - s
        rw [hd, abs_of_nonpos (by linarith)]
        linarith
    · have hm1n : m + 1 ≤ n := Nat.lt_of_le_of_ne hmn hEq
      have h1 := hγ_seg_right m s hms hsm1
      have h2 := hnodes_dist (m + 1) n hm1n
      have h3 := hγ_seg_left n t hnt htn1
      have htri1 := dist_triangle (γ s) (nodes (m + 1)) (γ t)
      have htri2 := dist_triangle (nodes (m + 1)) (nodes n) (γ t)
      push_cast at h2
      linarith
  have hγ_ray : IsGeodesicRay p γ := by
    refine ⟨hγ0, fun s t hs0 ht0 => ?_⟩
    have hle : ∀ u v : ℝ, 0 ≤ u → u ≤ v → dist (γ u) (γ v) = v - u := by
      intro u v hu0 huv
      apply le_antisymm (hγ_upper u v hu0 huv)
      set N : ℕ := Nat.floor v + 1
      have hvN : v ≤ (N : ℝ) := by
        push_cast [N]
        exact le_of_lt (Nat.lt_floor_add_one v)
      have h0N : dist (γ 0) (γ (N : ℝ)) = (N : ℝ) := by
        rw [hγ0, hγ_nat N, ← hnodes0, hnodes_dist 0 N (Nat.zero_le N)]
        simp
      have h1 := hγ_upper 0 u le_rfl hu0
      have h3 := hγ_upper v (N : ℝ) (le_trans hu0 huv) hvN
      have htri1 := dist_triangle (γ 0) (γ u) (γ (N : ℝ))
      have htri2 := dist_triangle (γ u) (γ v) (γ (N : ℝ))
      linarith
    rcases le_total s t with hst | hts
    · rw [hle s t hs0 hst, abs_of_nonpos (by linarith)]
      linarith
    · rw [dist_comm, hle t s ht0 hts, abs_of_nonneg (by linarith)]
  have hγ_seq : IsGromovSeq (fun n : ℕ => γ (n : ℝ)) := by
    intro o M
    refine ⟨Nat.ceil (max 0 (M + dist o p)), fun m n hm hn => ?_⟩
    have hbase := gromovProduct_basepoint p o (γ (m : ℝ)) (γ (n : ℝ))
    have hdm : dist p (γ (m : ℝ)) = (m : ℝ) := by
      rw [← hγ0, hγ_ray.2 0 (m : ℝ) le_rfl (Nat.cast_nonneg m), zero_sub, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg m)]
    have hdn : dist p (γ (n : ℝ)) = (n : ℝ) := by
      rw [← hγ0, hγ_ray.2 0 (n : ℝ) le_rfl (Nat.cast_nonneg n), zero_sub, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg n)]
    have hdmn : dist (γ (m : ℝ)) (γ (n : ℝ)) = |(m : ℝ) - (n : ℝ)| :=
      hγ_ray.2 (m : ℝ) (n : ℝ) (Nat.cast_nonneg m) (Nat.cast_nonneg n)
    have hmc : M + dist o p ≤ (m : ℝ) :=
      le_trans (le_max_right 0 _) (le_trans (Nat.le_ceil _) (by exact_mod_cast hm))
    have hnc : M + dist o p ≤ (n : ℝ) :=
      le_trans (le_max_right 0 _) (le_trans (Nat.le_ceil _) (by exact_mod_cast hn))
    have hgp : min (m : ℝ) (n : ℝ) ≤ gromovProduct p (γ (m : ℝ)) (γ (n : ℝ)) := by
      unfold gromovProduct
      rw [hdm, hdn, hdmn]
      rcases le_total (m : ℝ) (n : ℝ) with hle | hle
      · rw [min_eq_left hle, abs_of_nonpos (by linarith)]; linarith
      · rw [min_eq_right hle, abs_of_nonneg (by linarith)]; linarith
    have hmin : M + dist o p ≤ min (m : ℝ) (n : ℝ) := le_min hmc hnc
    rw [dist_comm p o] at hbase
    linarith
  have hγ_conv : RayConvergesTo γ (Quotient.mk (gromovSetoid (InjectiveHull X)) z) := by
    refine ⟨hγ_seq, ?_⟩
    apply Quotient.sound
    apply Relation.EqvGen.rel
    intro o M
    set M' : ℝ := M + dist o p + δ'
    obtain ⟨N1, hN1⟩ := z.2 p M'
    set N := max N1 (Nat.ceil (max 0 M'))
    refine ⟨N, fun m n hm hn => ?_⟩
    set k := max (cut m) N1
    have h1 : gromovProduct p (γ (m : ℝ)) (z.1 k) = (m : ℝ) := by
      rw [hγ_nat m]
      unfold gromovProduct
      have hdm : dist p (nodes m) = (m : ℝ) := by
        rw [← hnodes0, hnodes_dist 0 m (Nat.zero_le m)]
        simp
      have hdz : dist (nodes m) (z.1 k) = dist p (z.1 k) - (m : ℝ) :=
        hdist_z m k (le_max_left _ _)
      linarith
    have hm' : M' ≤ (m : ℝ) :=
      le_trans (le_max_right 0 _)
        (le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hm))
    have h2 : M' ≤ gromovProduct p (z.1 k) (z.1 n) :=
      hN1 k n (le_max_right _ _) (le_trans (le_max_left _ _) hn)
    have hhyp := hδ' p (γ (m : ℝ)) (z.1 k) (z.1 n)
    have hbase := gromovProduct_basepoint p o (γ (m : ℝ)) (z.1 n)
    rw [dist_comm p o] at hbase
    have hmin : M' ≤ min (gromovProduct p (γ (m : ℝ)) (z.1 k)) (gromovProduct p (z.1 k) (z.1 n)) :=
      le_min (by linarith) h2
    linarith
  refine ⟨γ, cut, hγ_ray, hγ_conv, fun n k hk => ?_⟩
  rw [hγ_nat n]
  exact hdist_z n k hk

/-- Ultracompleteness Part 2: every interior point and boundary point of E(X) are joined by a
geodesic ray. -/
private lemma geodesicRay_hull [Nonempty X] {δ' : ℝ}
    (hδ' : IsGromovHyperbolic (InjectiveHull X) δ')
    (p : InjectiveHull X) (ξ : GromovBoundary (InjectiveHull X)) :
    ∃ γ : ℝ → InjectiveHull X, IsGeodesicRay p γ ∧ RayConvergesTo γ ξ := by
  refine Quotient.inductionOn ξ (fun z => ?_)
  obtain ⟨γ, _, hray, hconv, _⟩ := geodesicRay_of_seq_hull hδ' p z
  exact ⟨γ, hray, hconv⟩

set_option maxHeartbeats 3000000 in
/-- Ultracompleteness Part 3: every pair of distinct boundary points of E(X) is joined by a
bi-infinite geodesic line. -/
private lemma geodesicLine_hull [Nonempty X] {δ' : ℝ}
    (hδ' : IsGromovHyperbolic (InjectiveHull X) δ')
    (ξ η : GromovBoundary (InjectiveHull X)) (hne : ξ ≠ η) :
    ∃ γ : ℝ → InjectiveHull X,
      IsGeodesicLine γ ∧ RayConvergesTo γ ξ ∧ RayConvergesTo (fun t => γ (-t)) η := by
  obtain ⟨x₀_raw⟩ := ‹Nonempty X›
  let x₀ : InjectiveHull X := embed x₀_raw
  obtain ⟨α, hα_ray, hα_seq, hα_eq⟩ := geodesicRay_hull hδ' x₀ ξ
  obtain ⟨β, hβ_ray, hβ_seq, hβ_eq⟩ := geodesicRay_hull hδ' x₀ η
  have hα_dist : ∀ n : ℕ, dist x₀ (α (n : ℝ)) = (n : ℝ) := by
    intro n
    rw [← hα_ray.1, hα_ray.2 0 (n : ℝ) le_rfl (Nat.cast_nonneg n), zero_sub, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg n)]
  have hβ_dist : ∀ n : ℕ, dist x₀ (β (n : ℝ)) = (n : ℝ) := by
    intro n
    rw [← hβ_ray.1, hβ_ray.2 0 (n : ℝ) le_rfl (Nat.cast_nonneg n), zero_sub, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg n)]
  let c : ℕ → ℕ → ℝ := fun j k => gromovProduct x₀ (α (j : ℝ)) (β (k : ℝ))
  have hc_eq : ∀ j k : ℕ, c j k = ((j : ℝ) + (k : ℝ) - dist (α (j : ℝ)) (β (k : ℝ))) / 2 := by
    intro j k
    unfold c gromovProduct
    rw [hα_dist j, hβ_dist k]
  have hc_mono_left : ∀ {j j' k : ℕ}, j ≤ j' → c j k ≤ c j' k := by
    intro j j' k hjj'
    rw [hc_eq, hc_eq]
    have htri := dist_triangle (α (j' : ℝ)) (α (j : ℝ)) (β (k : ℝ))
    have hd : dist (α (j' : ℝ)) (α (j : ℝ)) = (j' : ℝ) - (j : ℝ) := by
      rw [hα_ray.2 (j' : ℝ) (j : ℝ) (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        abs_of_nonneg (by
          have : (j : ℝ) ≤ (j' : ℝ) := by exact_mod_cast hjj'
          linarith)]
    linarith
  have hc_mono_right : ∀ {j k k' : ℕ}, k ≤ k' → c j k ≤ c j k' := by
    intro j k k' hkk'
    rw [hc_eq, hc_eq]
    have htri := dist_triangle (α (j : ℝ)) (β (k : ℝ)) (β (k' : ℝ))
    have hd : dist (β (k : ℝ)) (β (k' : ℝ)) = (k' : ℝ) - (k : ℝ) := by
      rw [hβ_ray.2 (k : ℝ) (k' : ℝ) (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        abs_of_nonpos (by
          have : (k : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hkk'
          linarith)]
      linarith
    linarith
  have hc_mono : ∀ {j j' k k' : ℕ}, j ≤ j' → k ≤ k' → c j k ≤ c j' k' :=
    fun hjj' hkk' => le_trans (hc_mono_left hjj') (hc_mono_right hkk')
  have hc_bdd : BddAbove (Set.range fun n : ℕ => c n n) := by
    by_contra hunb
    rw [not_bddAbove_iff] at hunb
    apply hne
    rw [← hα_eq, ← hβ_eq]
    apply Quotient.sound
    apply Relation.EqvGen.rel
    intro o M
    obtain ⟨_, ⟨N, rfl⟩, hN⟩ := hunb (M + dist o x₀)
    refine ⟨N, fun m n hm hn => ?_⟩
    have hcmn : c N N ≤ c m n := hc_mono hm hn
    have hbase := gromovProduct_basepoint x₀ o (α (m : ℝ)) (β (n : ℝ))
    rw [dist_comm x₀ o] at hbase
    change c m n - dist o x₀ ≤ gromovProduct o (α (m : ℝ)) (β (n : ℝ)) at hbase
    linarith
  set L : ℝ := sSup (Set.range fun n : ℕ => c n n)
  have hc_le_L : ∀ j k : ℕ, c j k ≤ L := by
    intro j k
    exact le_trans (hc_mono (le_max_left j k) (le_max_right j k))
      (le_csSup hc_bdd ⟨max j k, rfl⟩)
  let e : ℕ → ℝ := fun n => L - c n n
  have he_nonneg : ∀ n : ℕ, 0 ≤ e n := fun n => by
    have := hc_le_L n n
    linarith
  have he_anti : ∀ {m n : ℕ}, m ≤ n → e n ≤ e m := fun hmn => by
    have := hc_mono hmn hmn
    linarith
  have he_small : ∀ {ε : ℝ}, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → e n < ε := by
    intro ε hε
    obtain ⟨_, ⟨N, rfl⟩, hN⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) (by linarith : L - ε < L)
    refine ⟨N, fun n hn => ?_⟩
    have := he_anti hn
    linarith
  have hc_gap : ∀ j k : ℕ, L - c j k ≤ e j + e k := by
    intro j k
    rcases le_total j k with hjk | hkj
    · have h1 : c j j ≤ c j k := hc_mono le_rfl hjk
      have h2 := he_nonneg k
      linarith
    · have h1 : c k k ≤ c j k := hc_mono hkj le_rfl
      have h2 := he_nonneg j
      linarith
  set N₀ : ℕ := Nat.ceil (max 0 L)
  have hN₀L : L ≤ (N₀ : ℝ) := le_trans (le_max_right 0 L) (Nat.le_ceil _)
  let ι := { j : ℕ // N₀ ≤ j } ⊕ { k : ℕ // N₀ ≤ k }
  have : Nonempty ι := ⟨Sum.inl ⟨N₀, le_rfl⟩⟩
  let cent : ι → InjectiveHull X
    | Sum.inl j => α (j.1 : ℝ)
    | Sum.inr k => β (k.1 : ℝ)
  let rad : ι → ℝ
    | Sum.inl j => (j.1 : ℝ) - L + 2 * e j.1
    | Sum.inr k => (k.1 : ℝ) - L + 2 * e k.1
  have hpair : ∀ i1 i2 : ι, dist (cent i1) (cent i2) ≤ rad i1 + rad i2 := by
    rintro (⟨j1, hj1⟩ | ⟨k1, hk1⟩) (⟨j2, hj2⟩ | ⟨k2, hk2⟩)
    · simp only [cent, rad]
      have hd := hα_ray.2 (j1 : ℝ) (j2 : ℝ) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have h1 : L ≤ (j1 : ℝ) := le_trans hN₀L (by exact_mod_cast hj1)
      have h2 : L ≤ (j2 : ℝ) := le_trans hN₀L (by exact_mod_cast hj2)
      have he1 := he_nonneg j1
      have he2 := he_nonneg j2
      rw [hd]
      rcases le_total (j1 : ℝ) (j2 : ℝ) with hle | hle
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    · simp only [cent, rad]
      have hd := hc_eq j1 k2
      have hg := hc_gap j1 k2
      linarith
    · simp only [cent, rad]
      have hd := hc_eq j2 k1
      have hg := hc_gap j2 k1
      linarith [dist_comm (β (k1 : ℝ)) (α (j2 : ℝ))]
    · simp only [cent, rad]
      have hd := hβ_ray.2 (k1 : ℝ) (k2 : ℝ) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have h1 : L ≤ (k1 : ℝ) := le_trans hN₀L (by exact_mod_cast hk1)
      have h2 : L ≤ (k2 : ℝ) := le_trans hN₀L (by exact_mod_cast hk2)
      have he1 := he_nonneg k1
      have he2 := he_nonneg k2
      rw [hd]
      rcases le_total (k1 : ℝ) (k2 : ℝ) with hle | hle
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
  obtain ⟨q₀, hq₀⟩ := hyperconvex_hull cent rad hpair
  have hqα : ∀ j : ℕ, N₀ ≤ j → dist q₀ (α (j : ℝ)) ≤ (j : ℝ) - L + 2 * e j :=
    fun j hj => hq₀ (Sum.inl ⟨j, hj⟩)
  have hqβ : ∀ k : ℕ, N₀ ≤ k → dist q₀ (β (k : ℝ)) ≤ (k : ℝ) - L + 2 * e k :=
    fun k hk => hq₀ (Sum.inr ⟨k, hk⟩)
  obtain ⟨γp, cutp, hγp_ray, hγp_conv, hγp_tail⟩ :=
    geodesicRay_of_seq_hull hδ' q₀ ⟨fun n => α (n : ℝ), hα_seq⟩
  obtain ⟨γm, cutm, hγm_ray, hγm_conv, hγm_tail⟩ :=
    geodesicRay_of_seq_hull hδ' q₀ ⟨fun n => β (n : ℝ), hβ_seq⟩
  have hcross_nat : ∀ m n : ℕ, dist (γm (m : ℝ)) (γp (n : ℝ)) = (m : ℝ) + (n : ℝ) := by
    intro m n
    apply le_antisymm
    · have htri := dist_triangle (γm (m : ℝ)) q₀ (γp (n : ℝ))
      have hm : dist (γm (m : ℝ)) q₀ = (m : ℝ) := by
        rw [dist_comm, ← hγm_ray.1, hγm_ray.2 0 (m : ℝ) le_rfl (Nat.cast_nonneg m),
          zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg m)]
      have hn : dist q₀ (γp (n : ℝ)) = (n : ℝ) := by
        rw [← hγp_ray.1, hγp_ray.2 0 (n : ℝ) le_rfl (Nat.cast_nonneg n),
          zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
      linarith
    · by_contra hlt
      have hlt := lt_of_not_ge hlt
      set ε : ℝ := ((m : ℝ) + (n : ℝ) - dist (γm (m : ℝ)) (γp (n : ℝ))) / 3 with hεdef
      have hε : 0 < ε := by linarith
      obtain ⟨Ne, hNe⟩ := he_small hε
      set N := max (max N₀ Ne) (max (cutp n) (cutm m))
      have hN₀ : N₀ ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
      have hNeN : Ne ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
      have hNp : cutp n ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
      have hNm : cutm m ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
      have heN : e N < ε := hNe N hNeN
      have hda : dist (γp (n : ℝ)) (α (N : ℝ)) = dist q₀ (α (N : ℝ)) - (n : ℝ) :=
        hγp_tail n N hNp
      have hdb : dist (γm (m : ℝ)) (β (N : ℝ)) = dist q₀ (β (N : ℝ)) - (m : ℝ) :=
        hγm_tail m N hNm
      have hqa := hqα N hN₀
      have hqb := hqβ N hN₀
      have hαβ : dist (α (N : ℝ)) (β (N : ℝ)) = 2 * (N : ℝ) - 2 * L + 2 * e N := by
        have := hc_eq N N
        unfold e
        linarith
      have htri1 := dist_triangle (α (N : ℝ)) (γp (n : ℝ)) (β (N : ℝ))
      have htri2 := dist_triangle (γp (n : ℝ)) (γm (m : ℝ)) (β (N : ℝ))
      have hc1 : dist (α (N : ℝ)) (γp (n : ℝ)) = dist (γp (n : ℝ)) (α (N : ℝ)) := dist_comm _ _
      have hc2 : dist (γp (n : ℝ)) (γm (m : ℝ)) = dist (γm (m : ℝ)) (γp (n : ℝ)) := dist_comm _ _
      linarith
  have hcross : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → dist (γm a) (γp b) = a + b := by
    intro a b ha hb
    apply le_antisymm
    · have htri := dist_triangle (γm a) q₀ (γp b)
      have h1 : dist (γm a) q₀ = a := by
        rw [dist_comm, ← hγm_ray.1, hγm_ray.2 0 a le_rfl ha, zero_sub, abs_neg, abs_of_nonneg ha]
      have h2 : dist q₀ (γp b) = b := by
        rw [← hγp_ray.1, hγp_ray.2 0 b le_rfl hb, zero_sub, abs_neg, abs_of_nonneg hb]
      linarith
    · set m := Nat.ceil a
      set n := Nat.ceil b
      have ham : a ≤ (m : ℝ) := Nat.le_ceil a
      have hbn : b ≤ (n : ℝ) := Nat.le_ceil b
      have h1 : dist (γm (m : ℝ)) (γm a) = (m : ℝ) - a := by
        rw [hγm_ray.2 (m : ℝ) a (Nat.cast_nonneg m) ha, abs_of_nonneg (by linarith)]
      have h2 : dist (γp b) (γp (n : ℝ)) = (n : ℝ) - b := by
        rw [hγp_ray.2 b (n : ℝ) hb (Nat.cast_nonneg n), abs_of_nonpos (by linarith)]
        linarith
      have hmn := hcross_nat m n
      have htri1 := dist_triangle (γm (m : ℝ)) (γm a) (γp (n : ℝ))
      have htri2 := dist_triangle (γm a) (γp b) (γp (n : ℝ))
      linarith
  let γ : ℝ → InjectiveHull X := fun t => if 0 ≤ t then γp t else γm (-t)
  have hγ_line : IsGeodesicLine γ := by
    intro s t
    by_cases hs : 0 ≤ s <;> by_cases ht : 0 ≤ t
    · simp only [γ, hs, ht, ↓reduceIte]
      exact hγp_ray.2 s t hs ht
    · simp only [γ, hs, ht, ↓reduceIte]
      rw [dist_comm, hcross (-t) s (by linarith) hs, abs_of_nonneg (by linarith)]
      linarith
    · simp only [γ, hs, ht, ↓reduceIte]
      rw [hcross (-s) t (by linarith) ht, abs_of_nonpos (by linarith)]
      linarith
    · simp only [γ, hs, ht, ↓reduceIte]
      rw [hγm_ray.2 (-s) (-t) (by linarith) (by linarith)]
      have hsub : (-s) - (-t) = -(s - t) := by linarith
      rw [hsub, abs_neg]
  have hγ_pos : (fun n : ℕ => γ (n : ℝ)) = (fun n : ℕ => γp (n : ℝ)) := by
    funext n
    simp only [γ, Nat.cast_nonneg, ↓reduceIte]
  have hγ_neg : (fun n : ℕ => γ (-(n : ℝ))) = (fun n : ℕ => γm (n : ℝ)) := by
    funext n
    cases n with
    | zero =>
      simp only [γ, Nat.cast_zero, neg_zero, le_rfl, ↓reduceIte]
      rw [hγp_ray.1, hγm_ray.1]
    | succ k =>
      have hlt : ¬ (0 : ℝ) ≤ -((k + 1 : ℕ) : ℝ) := by
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) k]
      simp only [γ, hlt, ↓reduceIte, neg_neg]
  refine ⟨γ, hγ_line, ?_, ?_⟩
  · rcases hγp_conv with ⟨hseq, hq⟩
    refine ⟨by simpa [hγ_pos] using hseq, ?_⟩
    rw [hα_eq] at hq
    simpa [hγ_pos] using hq
  · rcases hγm_conv with ⟨hseq, hq⟩
    refine ⟨by simpa [hγ_neg] using hseq, ?_⟩
    rw [hβ_eq] at hq
    simpa [hγ_neg] using hq

end InjectiveHull

theorem OMA.solution : type_of% @OMA.S_mo_412460.main := by
  intro X _ δ hδ0 hδ hGeo
  by_cases hX : Nonempty X
  · have : Nonempty X := hX
    set C : ℝ := 2 * δ + 1
    set δ' : ℝ := δ + 6 * C
    have hC0 : 0 ≤ C := by linarith
    have hδ'0 : 0 ≤ δ' := by linarith
    have hcob : ∀ y : InjectiveHull X, ∃ x : X, dist y (embed x) ≤ C :=
      fun y => cobounded_hull hδ hGeo y
    have hhyp : IsGromovHyperbolic (InjectiveHull X) δ' :=
      hyperbolic_hull hδ hcob
    refine ⟨InjectiveHull X, instMetricSpaceInjectiveHull, embed, embed_isometry, δ', C,
      hδ'0, hC0, hhyp, ?_, hcob, boundaryMap_bijective_hull hhyp hcob, ?_⟩
    · refine ⟨geodesicSegment_hull, geodesicRay_hull hhyp, geodesicLine_hull hhyp⟩
    · intro φ
      exact ⟨extendIsom φ, extendIsom_embed φ, fun ψ hψ => extendIsom_unique φ ψ hψ⟩
  · have hEmpty : IsEmpty X := not_nonempty_iff.mp hX
    refine ⟨X, inferInstance, id, isometry_id, δ, 0, hδ0, le_rfl, hδ, ?_,
      fun y => (hEmpty.false y).elim, ?_, ?_⟩
    · refine ⟨fun a => (hEmpty.false a).elim, fun a => (hEmpty.false a).elim, fun ξ => ?_⟩
      refine Quotient.inductionOn ξ (fun x => (hEmpty.false (x.1 0)).elim)
    · constructor
      · intro ξ
        refine Quotient.inductionOn ξ (fun x => (hEmpty.false (x.1 0)).elim)
      · intro ξ
        refine Quotient.inductionOn ξ (fun x => (hEmpty.false (x.1 0)).elim)
    · intro φ
      refine ⟨φ, fun x => rfl, fun ψ hψ => IsometryEquiv.ext hψ⟩
