import OMAStatements.S_mo_100612
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
The counterexample is an increasing union of open solid tori in three-space.
The five coordinate changes in Square describe one inclusion. It is null
homotopic inside the larger torus. The compact exhaustion argument upgrades
these contractions to a contraction of the union.

Infinity proves a lifting property at infinity in Euclidean three-space.
Periodic.Cuts constructs a covering violating that property on the union.
Each half of one shell uses two disjoint cuts. Local transport across
the twisting region is calculated by four square quarter turns. On both
boundary collars a change of labels reduces transport to the same two
commuting permutations. Right translation on the permutation group then
detects a nontrivial loop outside every compact subset.

Capped distance supplies the required continuous function. The statement
only asks for path-connected nonempty fibres and a unique minimum.
-/

open Set Metric
open scoped unitInterval

namespace MO100612

noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Stop a path to the centre the first time its distance reaches the prescribed value. -/
theorem reachSphere {X : Type*} [MetricSpace X] [PathConnectedSpace X]
    (a x : X) {r : ℝ} (hr : 0 ≤ r) (hx : r ≤ dist x a) :
    ∃ y ∈ sphere a r, JoinedIn {z | r ≤ dist z a} x y := by
  let p := PathConnectedSpace.somePath x a
  let d : I → ℝ := fun t => dist (p t) a
  have hd : Continuous d := p.continuous.dist continuous_const
  have h0 : r ≤ d 0 := by simpa [d] using hx
  have h1 : d 1 ≤ r := by simpa [d] using hr
  have hne : {t | d t = r}.Nonempty := by
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc' (show (0 : I) ≤ 1 from zero_le_one)
      hd.continuousOn (show r ∈ Icc (d 1) (d 0) from ⟨h1, h0⟩)
    exact ⟨t, ht⟩
  obtain ⟨b, hb, hmin⟩ :=
    (isClosed_eq hd (continuous_const (y := r))).isCompact.exists_isLeast hne
  change d b = r at hb
  refine ⟨p b, hb, ⟨⟨⟨fun t => p (min t b), by fun_prop⟩, ?_, ?_⟩, ?_⟩⟩
  · change p (min 0 b) = x
    rw [min_eq_left unitInterval.nonneg', p.source]
  · change p (min 1 b) = p b
    rw [min_eq_right unitInterval.le_one']
  · intro t
    change r ≤ d (min t b)
    by_contra! h
    obtain ⟨u, hu, he⟩ := intermediate_value_Icc' (show (0 : I) ≤ min t b from
      unitInterval.nonneg') hd.continuousOn (show r ∈ Icc (d (min t b)) (d 0) from ⟨h.le, h0⟩)
    have hbu : b ≤ u := hmin he
    exact h.ne ((congrArg d (le_antisymm (min_le_right t b) (hbu.trans hu.2))).trans hb)

/-- Capping the distance to an interior point gives connected fibres even at the cap. -/
theorem capped {U : Set E} [PathConnectedSpace U] (a : U) {r : ℝ} (hr : 0 < r)
    (hball : closedBall (a : E) r ⊆ U) :
    ∃ f : U → ℝ, Continuous f ∧ (∃! x : U, ∀ y : U, f x ≤ f y) ∧
      ∀ t ∈ range f, IsPathConnected (f ⁻¹' ({t} : Set ℝ)) := by
  let f : U → ℝ := fun y => min (dist y a) r
  have hnonneg : ∀ y, 0 ≤ f y := fun _ => le_min dist_nonneg hr.le
  have hzero : f a = 0 := by simp [f, hr.le]
  refine ⟨f, by unfold f; fun_prop, ⟨a, fun y => hzero.le.trans (hnonneg y), ?_⟩, ?_⟩
  · intro x hx
    by_contra h
    exact (lt_min (dist_pos.mpr h) hr).not_ge ((hx a).trans hzero.le)
  have hs : ∀ s : ℝ, 0 ≤ s → s ≤ r → IsPathConnected (sphere a s) := by
    intro s hs hsr
    have hd : 1 < Module.rank ℝ E := by
      apply Module.one_lt_rank_of_one_lt_finrank
      simp [E]
    exact (isPathConnected_sphere hd (a : E) hs).preimage_coe
      (fun _ hy => hball (mem_closedBall.mpr ((mem_sphere.mp hy).le.trans hsr)))
  rintro t ⟨x, rfl⟩
  rcases (min_le_right (dist x a) r).eq_or_lt with he | hl
  · change f x = r at he
    rw [he]
    have hset : f ⁻¹' ({r} : Set ℝ) = {z | r ≤ dist z a} := by
      ext y
      exact min_eq_right_iff
    rw [hset]
    obtain ⟨p, hp, hjoin⟩ := hs r hr.le le_rfl
    refine ⟨p, (mem_sphere.mp hp).ge, ?_⟩
    intro y hy
    obtain ⟨z, hz, hzy⟩ := reachSphere a y hr.le hy
    exact ((hjoin hz).mono (fun _ hw => (mem_sphere.mp hw).ge)).trans hzy.symm
  · change f x < r at hl
    have hset : f ⁻¹' ({f x} : Set ℝ) = sphere a (f x) := by
      ext y
      change min (dist y a) r = f x ↔ dist y a = f x
      constructor
      · intro hy
        exact (min_eq_left ((min_lt_iff.mp (hy.trans_lt hl)).resolve_right (lt_irrefl r)).le).symm.trans hy
      · intro hy
        rw [hy, min_eq_left hl.le]
    rw [hset]
    exact hs _ (hnonneg x) hl.le

open Filter Topology

/-- Each compact set has an open neighbourhood whose inclusion contracts in U. -/
def LocalContractions (U : Set E) : Prop :=
  ∀ K : Set E, IsCompact K → K ⊆ U →
    ∃ V : Set E, IsOpen V ∧ K ⊆ V ∧
      ∃ a : U, ∃ H : C(I × V, U), (∀ x : V, (H (0, x) : E) = x) ∧
        ∀ x : V, H (1, x) = a

/-- Extend the identity on a compactum to the ambient space, using a cutoff
inside a neighbourhood carrying a null homotopy. -/
theorem compactFix {U : Set E} (h : LocalContractions U)
    (K : Set U) (hk : IsCompact K) :
    ∃ P : C(E, U), ∀ x ∈ K, P (x : E) = x := by
  classical
  have hk' := hk.image (continuous_subtype_val (p := fun x => x ∈ U))
  obtain ⟨V, hv, hkv, a, H, h0, h1⟩ := h _ hk' (by rintro _ ⟨x, _, rfl⟩; exact x.property)
  obtain ⟨L, _, hl, hkl, hlv⟩ := exists_compact_closed_between hk' hv hkv
  obtain ⟨f, hf0, hf1, hf⟩ := exists_continuous_zero_one_of_isClosed hk'.isClosed
    isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.mpr hkl)
  let t : E → I := fun x => ⟨f x, hf x⟩
  have ht : Continuous t := f.continuous.subtype_mk _
  let P : E → U := fun x => if hx : x ∈ V then H (t x, ⟨x, hx⟩) else a
  have hP : ContinuousOn P V := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply (H.continuous.comp ((ht.comp (continuous_subtype_val (p := fun x => x ∈ V))).prodMk
      (continuous_id (X := V)))).congr
    intro x
    simp [P, domRestrict, x.property]
  have hout : ContinuousOn P Lᶜ := by
    refine (continuousOn_const (c := a)).congr ?_
    intro x hx
    have tx : t x = 1 := Subtype.ext (hf1 (fun hm => hx (interior_subset hm)))
    dsimp [P]
    split
    · rw [tx, h1]
    · rfl
  have hp : Continuous P := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : x ∈ V
    · exact hP.continuousAt (hv.mem_nhds hx)
    · exact hout.continuousAt (hl.isOpen_compl.mem_nhds (fun hm => hx (hlv hm)))
  refine ⟨⟨P, hp⟩, fun x hx => ?_⟩
  have hx' : (x : E) ∈ Subtype.val '' K := ⟨x, hx, rfl⟩
  have tx : t (x : E) = 0 := Subtype.ext (hf0 hx')
  change P x = x
  unfold P
  rw [dif_pos (hkv hx'), tx]
  exact Subtype.ext (h0 _)

/-- Correct the two ends by affine interpolation in E and then map back to U.
The map back fixes the old image and both new ends. -/
theorem improve {U : Set E} (h : LocalContractions U)
    (a : U) (K : Set U) (hk : IsCompact K) (F : C(I × U, U)) :
    ∃ G : C(I × U, U), (∀ x ∈ K, G (0, x) = x ∧ G (1, x) = a) ∧
      ∀ x ∈ K, F (0, x) = x → F (1, x) = a → ∀ t, G (t, x) = F (t, x) := by
  obtain ⟨P, hp⟩ := compactFix h _ ((hk.insert a).union
    ((isCompact_univ.prod hk).image F.continuous))
  let A : I × U → E := fun z => (F z : E) +
    (1 - (z.1 : ℝ)) • ((z.2 : E) - (F (0, z.2) : E)) +
    (z.1 : ℝ) • ((a : E) - (F (1, z.2) : E))
  have ha : Continuous A := by unfold A; fun_prop
  refine ⟨⟨fun z => P (A z), P.continuous.comp ha⟩, ?_, ?_⟩
  · intro x hx
    have hx' := hp x (Or.inl (Or.inr hx))
    have ha' := hp a (Or.inl (Or.inl rfl))
    change P (A (0, x)) = x ∧ P (A (1, x)) = a
    have cancel (v w : E) : v + (w - v) = w := by rw [add_comm, sub_add_cancel]
    simp only [A, show ((0 : I) : ℝ) = 0 from rfl,
      show ((1 : I) : ℝ) = 1 from rfl, sub_zero, sub_self, one_smul,
      zero_smul, add_zero, cancel, hx', ha', and_self]
  · intro x hx h0 h1 t
    change P (A (t, x)) = F (t, x)
    simpa [A, h0, h1] using hp (F (t, x)) (Or.inr ⟨(t, x), ⟨mem_univ _, hx⟩, rfl⟩)

/-- Successive endpoint corrections stabilize locally, producing one contraction. -/
theorem contract {U : Set E} (ho : IsOpen U) (h : LocalContractions U) :
    ContractibleSpace U := by
  classical
  have : LocallyCompactSpace U := ho.locallyCompactSpace
  let K := CompactExhaustion.choice U
  obtain ⟨_, _, _, a, _⟩ := h ∅ isCompact_empty (empty_subset _)
  choose step good stable using fun n (F : C(I × U, U)) => improve h a (K n) (K.isCompact n) F
  let F : ℕ → C(I × U, U) := Nat.rec (ContinuousMap.const _ a) step
  have ends (n : ℕ) (x : U) (hx : x ∈ K n) :
      F (n+1) (0, x) = x ∧ F (n+1) (1, x) = a := good n (F n) x hx
  have agree (n m : ℕ) (hnm : n ≤ m) (x : U) (hx : x ∈ K n) (t : I) :
      F (m+1) (t, x) = F (n+1) (t, x) := by
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hnm ih =>
      have hx' := K.subset hnm hx
      obtain ⟨h0,h1⟩ := ends m x hx'
      exact (stable (m+1) (F (m+1)) x (K.subset_succ m hx') h0 h1 t).trans ih
  let G : I × U → U := fun z => F (K.find z.2 + 1) z
  have hg : Continuous G := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    obtain ⟨n, hn⟩ := K.exists_mem_nhds z.2
    apply (F (n+1)).continuous.continuousAt.congr
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds hn] with w hw
    exact agree _ n (K.mem_iff_find_le.mp hw) w.2 (K.mem_find w.2) w.1
  exact (contractible_iff_id_nullhomotopic U).mpr
    ⟨a, ⟨⟨⟨G, hg⟩, fun x => (ends _ x (K.mem_find x)).1,
      fun x => (ends _ x (K.mem_find x)).2⟩⟩⟩

def power (g : E ≃ₜ E) : ℕ → E ≃ₜ E
  | 0 => Homeomorph.refl E
  | n + 1 => (power g n).trans g

def stage (g : E ≃ₜ E) (V : Set E) (n : ℕ) := power g n ⁻¹' V

def basin (g : E ≃ₜ E) (V : Set E) := ⋃ n, stage g V n

theorem stageOpen (g : E ≃ₜ E) {V : Set E} (ho : IsOpen V) (n : ℕ) :
    IsOpen (stage g V n) := ho.preimage (power g n).continuous

theorem stageMono {g : E ≃ₜ E} {V : Set E} (hin : MapsTo g V V) :
    Monotone (stage g V) := by
  apply monotone_nat_of_le_succ
  intro n x hx
  change g (power g n x) ∈ V
  exact hin hx

/-- A single null homotopy of the embedding gives all the compact contractions
needed for the increasing union, without a fixed point assumption on g. -/
theorem basinContract {g : E ≃ₜ E} {V : Set E}
    (ho : IsOpen V) (hin : MapsTo g V V) (p : V) (H : C(I × V, V))
    (h0 : ∀ x : V, (H (0, x) : E) = g x) (h1 : ∀ x : V, H (1, x) = p) :
    ContractibleSpace (basin g V) := by
  apply contract (isOpen_iUnion (stageOpen g ho))
  intro K hk hsub
  obtain ⟨n, hn⟩ := hk.elim_directed_cover _ (stageOpen g ho) hsub (stageMono hin).directed_le
  let A : stage g V n → V := fun x => ⟨power g n x, x.property⟩
  let B : V → basin g V := fun y => ⟨(power g (n+1)).symm y, mem_iUnion.mpr
    ⟨n+1, show power g (n+1) ((power g (n+1)).symm y) ∈ V by
      rw [Homeomorph.apply_symm_apply]
      exact y.property⟩⟩
  have ha : Continuous A := ((power g n).continuous.comp continuous_subtype_val).subtype_mk _
  have hb : Continuous B :=
    ((power g (n+1)).symm.continuous.comp continuous_subtype_val).subtype_mk _
  refine ⟨_, stageOpen g ho n, hn, B p,
    ⟨fun z => B (H (z.1, A z.2)), hb.comp (H.continuous.comp
      (continuous_fst.prodMk (ha.comp continuous_snd)))⟩, ?_, ?_⟩
  · intro x
    change (power g (n+1)).symm (H (0, A x)) = x
    rw [h0]
    exact (power g (n+1)).symm_apply_apply x
  · intro x
    change B (H (1, A x)) = B p
    rw [h1]

namespace Diagram

/- Reduce the Gaussian entries modulo 5 with i ↦ 2 and act on the projective
line, numbering infinity by 5. The two cusp actions can then be identified
by the same change of coordinates for both generators. -/
abbrev Perm := Equiv.Perm (Fin 6)

def arc0 : Perm where
  toFun := ![1, 2, 3, 4, 0, 5]
  invFun := ![4, 0, 1, 2, 3, 5]
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

def arc1 : Perm where
  toFun := ![5, 2, 0, 1, 4, 3]
  invFun := ![2, 3, 1, 5, 4, 0]
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

def arc2 : Perm where
  toFun := ![1, 4, 0, 3, 5, 2]
  invFun := ![2, 0, 5, 3, 1, 4]
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

def arc5 : Perm where
  toFun := ![3, 4, 2, 5, 0, 1]
  invFun := ![4, 5, 2, 0, 1, 3]
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

def arc8 : Perm where
  toFun := ![0, 5, 3, 1, 2, 4]
  invFun := ![0, 3, 4, 2, 5, 1]
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

def arc9 : Perm where
  toFun := ![3, 1, 5, 4, 2, 0]
  invFun := ![5, 1, 4, 0, 3, 2]
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

def swapChart : Perm where
  toFun := ![0, 5, 2, 4, 3, 1]
  invFun := ![0, 5, 2, 4, 3, 1]
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

abbrev arc3 := arc1
abbrev arc4 := arc2
abbrev arc6 := arc0
abbrev arc7 := arc0

theorem crossing0 : arc7 * arc2 = arc3 * arc7 := by
  apply Equiv.ext
  decide

theorem crossing1 : arc6 * arc7 = arc7 * arc7 := by
  apply Equiv.ext
  decide

theorem crossing2 : arc7 * arc8 = arc9 * arc7 := by
  apply Equiv.ext
  decide

theorem crossing3 : arc1 * arc7 = arc7 * arc2 := by
  apply Equiv.ext
  decide

theorem crossing4 : arc4 * arc7 = arc7 * arc5 := by
  apply Equiv.ext
  decide

theorem crossing5 : arc7 * arc7 = arc0 * arc7 := by
  apply Equiv.ext
  decide

theorem crossing6 : arc0 * arc4 = arc4 * arc1 := by
  apply Equiv.ext
  decide

theorem crossing7 : arc9 * arc2 = arc2 * arc8 := by
  apply Equiv.ext
  decide

theorem crossing8 : arc3 * arc9 = arc9 * arc4 := by
  apply Equiv.ext
  decide

theorem crossing9 : arc9 * arc5 = arc6 * arc9 := by
  apply Equiv.ext
  decide

def outerA : Perm := arc9
def outerB : Perm := arc1⁻¹ * arc7
def innerA : Perm := arc7⁻¹ * arc7⁻¹ * arc4 * arc7 * arc7⁻¹ * arc9 *
  arc7 * arc5⁻¹ * arc5 * arc9⁻¹ * arc7 * arc7⁻¹
def innerB : Perm := arc7⁻¹

theorem outer : outerA = outerB := by
  apply Equiv.ext
  decide

theorem inner : innerA = innerB := by
  apply Equiv.ext
  decide

theorem glueA : swapChart * outerA = innerA * swapChart := by
  apply Equiv.ext
  decide

theorem glueB : swapChart * outerB = innerB * swapChart := by
  rw [← outer, ← inner, glueA]

theorem detects : outerA ≠ 1 := by
  intro h
  have he := DFunLike.congr_fun h 0
  exact (by decide : outerA 0 ≠ (1 : Perm) 0) he

end Diagram

namespace Square

abbrev Plane := ℝ × ℝ

def rad (p : Plane) := max |p.1| |p.2|
def turn (p : Plane) : Plane := (-p.2, p.1)

def move (r s x y : ℝ) := x + min (r - x) (max 0 (s - y)) - min (r + x) (max 0 (s + y))

def shift (r s : ℝ) (p : Plane) : Plane :=
  (move r s p.1 p.2, move r s p.2 (-p.1))

theorem move_neg (r s x y : ℝ) :
    move r s (-x) (-y) = -move r s x y := by
  unfold move
  simp only [sub_neg_eq_add, ← sub_eq_add_neg]
  ring

theorem turn_shift (r : ℝ) (s : ℝ) (p : Plane) :
    shift r s (turn p) = turn (shift r s p) := by
  unfold shift turn
  simp only [neg_neg]
  exact Prod.ext (by simpa only [neg_neg] using move_neg r s p.2 (-p.1)) rfl

theorem rad_turn (p : Plane) : rad (turn p) = rad p := by
  simp [rad, turn, max_comm]

theorem rad_right {r y : ℝ} (hy : |y| ≤ r) : rad (r,y) = r := by
  have hr := (abs_nonneg y).trans hy
  exact (congrArg (fun v => max v |y|) (abs_of_nonneg hr)).trans (max_eq_left hy)

theorem right {r s y : ℝ} (hs : |s| ≤ r) (hy : |y| ≤ r) :
    shift r s (r,y) = (min r (r - (s+y)), min r (r + (s+y))) := by
  rw [abs_le] at hs hy
  apply Prod.ext
  · change move r s r y = _
    unfold move
    rw [sub_self, min_eq_left (le_max_left _ _), add_zero,
      min_eq_right (max_le (by linarith) (by linarith))]
    simp only [min_def, max_def]
    split_ifs <;> linarith
  · change move r s y (-r) = _
    unfold move
    rw [sub_neg_eq_add, max_eq_right (show 0 ≤ s + r by linarith),
      max_eq_left (show s + -r ≤ 0 by linarith),
      min_eq_right (show 0 ≤ r + y by linarith), sub_zero]
    simp only [min_def]
    split_ifs <;> linarith

theorem top {r s x : ℝ} (hs : |s| ≤ r) (hx : |x| ≤ r) :
    shift r s (x,r) = (-min r (r + (s + -x)), min r (r - (s + -x))) := by
  have hh := turn_shift r s (r,-x)
  rw [right hs (by rwa [abs_neg])] at hh
  simpa only [turn, neg_neg] using hh

theorem right_inv {r s y : ℝ} (hs : |s| ≤ r) (hy : |y| ≤ r) :
    rad (shift r s (r,y)) = r ∧
      shift r (-s) (shift r s (r,y)) = turn (r,y) := by
  have hs' : |-s| ≤ r := by rwa [abs_neg]
  rw [right hs hy]
  rw [abs_le] at hy
  have hs₀ := abs_le.mp hs
  rcases le_total (s+y) 0 with h | h
  · rw [min_eq_left (show r ≤ r - (s+y) by linarith),
        min_eq_right (show r + (s+y) ≤ r by linarith)]
    have hb : |r + (s+y)| ≤ r := abs_le.mpr (by constructor <;> linarith)
    refine ⟨rad_right hb, ?_⟩
    rw [right hs' hb]
    simp only [turn, Prod.mk.injEq, min_def]
    split_ifs <;> constructor <;> linarith
  · rw [min_eq_right (show r - (s+y) ≤ r by linarith),
        min_eq_left (show r ≤ r + (s+y) by linarith)]
    have hb : |r - (s+y)| ≤ r := abs_le.mpr (by constructor <;> linarith)
    constructor
    · have hh := rad_right (show |-(r - (s+y))| ≤ r by rwa [abs_neg])
      simpa [turn] using (rad_turn (r, -(r - (s+y)))).trans hh
    · rw [top hs' hb]
      simp only [turn, Prod.mk.injEq, min_def]
      split_ifs <;> constructor <;> linarith

theorem all_sides {r : ℝ} (P : Plane → Prop)
    (h : ∀ y, |y| ≤ r → P (r,y)) (ht : ∀ p, P p → P (turn p))
    (p : Plane) (hp : rad p = r) : P p := by
  obtain ⟨x,y⟩ := p
  change max |x| |y| = r at hp
  have ⟨hx,hy⟩ := max_le_iff.mp hp.le
  rcases (le_max_iff.mp hp.ge) with he | he
  · rcases le_total 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0] at hx he
      rw [le_antisymm hx he]
      exact h _ hy
    · rw [abs_of_nonpos hx0] at hx he
      have hh := ht _ (ht _ (h (-y) (by rwa [abs_neg])))
      simpa [turn, show -r = x by linarith] using hh
  · rcases le_total 0 y with hy0 | hy0
    · rw [abs_of_nonneg hy0] at hy he
      rw [le_antisymm hy he]
      simpa [turn] using ht _ (h (-x) (by rwa [abs_neg]))
    · rw [abs_of_nonpos hy0] at hy he
      simpa [turn, show -r = y by linarith] using ht _ (ht _ (ht _ (h x hx)))

theorem shift_inv {r s : ℝ} (hs : |s| ≤ r) (p : Plane) (hp : rad p = r) :
    rad (shift r s p) = r ∧ shift r (-s) (shift r s p) = turn p := by
  refine all_sides (fun q => rad (shift r s q) = r ∧
    shift r (-s) (shift r s q) = turn q) (fun _ => right_inv hs) ?_ p hp
  rintro q ⟨h₁,h₂⟩
  rw [turn_shift r, rad_turn, turn_shift r, h₁, h₂]
  exact ⟨rfl,rfl⟩

theorem nonneg (p : Plane) : 0 ≤ rad p :=
  (abs_nonneg _).trans (le_max_left _ _)

def partialTurn (u : ℝ) (p : Plane) :=
  shift (rad p) (u * rad p) p

theorem partial_inv {u : ℝ} (hu : |u| ≤ 1) (p : Plane) :
    rad (partialTurn u p) = rad p ∧ partialTurn (-u) (partialTurn u p) = turn p := by
  have hs : |u * rad p| ≤ rad p := by
    rw [abs_mul, abs_of_nonneg (nonneg p)]
    exact mul_le_of_le_one_left (nonneg p) hu
  obtain ⟨h₁, h₂⟩ := shift_inv hs p rfl
  refine ⟨h₁, ?_⟩
  unfold partialTurn
  rw [h₁, neg_mul]
  exact h₂

theorem turn_partial (u : ℝ) (p : Plane) :
    partialTurn u (turn p) = turn (partialTurn u p) := by
  unfold partialTurn
  rw [rad_turn, turn_shift (rad p)]

theorem partial_start (p : Plane) : partialTurn (-1) p = p := by
  unfold partialTurn
  rw [neg_one_mul]
  let r := rad p
  have hr : 0 ≤ r := nonneg p
  refine all_sides (fun q => shift r (-r) q = q) ?_ ?_ p rfl
  · intro y hy
    rw [right (show |-r| ≤ r by rw [abs_neg, abs_of_nonneg hr]) hy]
    rw [abs_le] at hy
    simp only [Prod.mk.injEq, min_def]
    split_ifs <;> constructor <;> linarith
  · intro q h
    rw [turn_shift r, h]

theorem partial_end (p : Plane) : partialTurn 1 p = turn p := by
  simpa only [partial_start, neg_neg] using
    (partial_inv (u := -1) (by simp) p).2

def undo (u : ℝ) (p : Plane) := turn (turn (turn (partialTurn (-u) p)))

theorem four (p : Plane) : turn (turn (turn (turn p))) = p := by simp [turn]

theorem undo_left {u : ℝ} (hu : |u| ≤ 1) (p : Plane) :
    undo u (partialTurn u p) = p := by
  unfold undo
  rw [(partial_inv hu p).2, four]

theorem undo_right {u : ℝ} (hu : |u| ≤ 1) (p : Plane) :
    partialTurn u (undo u p) = p := by
  have h := (partial_inv (show |-u| ≤ 1 by rwa [abs_neg]) p).2
  rw [neg_neg] at h
  unfold undo
  rw [turn_partial, turn_partial, turn_partial, h, four]

abbrev Space := Plane × ℝ

def progress (u : ℝ → ℝ → ℝ) (q : Space) := u (rad q.1) q.2

def quarter (u : ℝ → ℝ → ℝ) (hc : Continuous (Function.uncurry u))
    (hb : ∀ r z, |u r z| ≤ 1) : Space ≃ₜ Space where
  toFun q := (partialTurn (progress u q) q.1, q.2)
  invFun q := (undo (progress u q) q.1, q.2)
  left_inv := by
    rintro ⟨p,z⟩
    simp only [progress, (partial_inv (hb _ _) _).1, undo_left (hb _ _)]
  right_inv := by
    rintro ⟨p,z⟩
    have he : rad (undo (u (rad p) z) p) = rad p := by
      unfold undo
      rw [rad_turn, rad_turn, rad_turn]
      exact (partial_inv (by rw [abs_neg]; exact hb _ _) _).1
    simp only [progress, he, undo_right (hb _ _)]
  continuous_toFun := by
    have ht : Continuous (progress u) :=
      hc.comp (show Continuous (fun q : Space => (rad q.1, q.2)) by unfold rad; fun_prop)
    unfold partialTurn shift move rad
    fun_prop
  continuous_invFun := by
    have ht : Continuous (progress u) :=
      hc.comp (show Continuous (fun q : Space => (rad q.1, q.2)) by unfold rad; fun_prop)
    unfold undo turn partialTurn shift move rad
    fun_prop

def clamp (x : ℝ) := max 0 (min 1 x)

def twistRate (r z : ℝ) := 2 * (clamp (4 * (11/20 - r)) *
  (clamp (5 * (z + 1/10)) * clamp (10/3 * (4/5 - z)))) - 1

theorem clamp_mem (x : ℝ) : clamp x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem rate_bound (r z : ℝ) : |twistRate r z| ≤ 1 := by
  have mul {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
      a*b ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩
  obtain ⟨h₀,h₁⟩ := mul (clamp_mem (4 * (11/20 - r)))
    (mul (clamp_mem (5 * (z + 1/10))) (clamp_mem (10/3 * (4/5 - z))))
  unfold twistRate
  rw [abs_le]
  constructor <;> linarith

def twistStep := (quarter twistRate (by unfold Function.uncurry twistRate clamp; fun_prop)
  rate_bound).symm

def twist : Space ≃ₜ Space :=
  (twistStep.trans twistStep).trans (twistStep.trans twistStep)

def phi (x : ℝ) :=
  if x ≤ 7/10 then x
  else if x ≤ 4/5 then 7/10 + 129/10 * (x - 7/10)
  else if x ≤ 16/5 then 2 + (x - 2)/120
  else if x ≤ 33/10 then 33/10 + 129/10 * (x - 33/10)
  else x

def unphi (x : ℝ) :=
  if x ≤ 7/10 then x
  else if x ≤ 199/100 then 7/10 + 10/129 * (x - 7/10)
  else if x ≤ 201/100 then 2 + 120 * (x - 2)
  else if x ≤ 33/10 then 33/10 + 10/129 * (x - 33/10)
  else x

def psi (z : ℝ) :=
  if z ≤ -1 then z
  else if z ≤ -3/5 then -1 + 99/40 * (z+1)
  else if z ≤ 3/5 then z / 60
  else if z ≤ 1 then 1 + 99/40 * (z-1)
  else z

def unpsi (z : ℝ) :=
  if z ≤ -1 then z
  else if z ≤ -1/100 then -1 + 40/99 * (z+1)
  else if z ≤ 1/100 then 60*z
  else if z ≤ 1 then 1 + 40/99 * (z-1)
  else z

set_option maxHeartbeats 1500000 in
def radial : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfRightInverse phi
    (by intro x y h; unfold phi; split_ifs <;> linarith)
    unphi (by intro x; unfold phi unphi; split_ifs <;> linarith)

set_option maxHeartbeats 1500000 in
def vertical : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfRightInverse psi
    (by intro x y h; unfold psi; split_ifs <;> linarith)
    unpsi (by intro x; unfold psi unpsi; split_ifs <;> linarith)

def scale (f : ℝ ≃o ℝ) (r : ℝ) := f (max (7/10) r) / max (7/10) r

def stretch (f : ℝ ≃o ℝ) (p : Plane) : Plane :=
  (scale f (rad p) * p.1, scale f (rad p) * p.2)

theorem stretch_cont (f : ℝ ≃o ℝ) : Continuous (stretch f) := by
  have hs : Continuous (scale f) := by
    unfold scale
    exact (f.continuous.comp (continuous_const.max continuous_id)).div
      (continuous_const.max continuous_id) fun x => ne_of_gt
        (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 7/10) (le_max_left _ x))
  unfold stretch rad
  fun_prop

theorem stretch_inv (f : ℝ ≃o ℝ) (hf : ∀ x ≤ 7/10, f x = x) (p : Plane) :
    stretch f.symm (stretch f p) = p := by
  have hr := hf _ le_rfl
  have hr' : f.symm (7/10) = 7/10 := f.symm_apply_eq.mpr hr.symm
  rcases le_total (rad p) (7/10) with hp | hp
  · have he : scale f (rad p) = 1 := by
      rw [scale, max_eq_left hp, hr, div_self (by norm_num)]
    have he' : scale f.symm (rad p) = 1 := by
      rw [scale, max_eq_left hp, hr', div_self (by norm_num)]
    have hfix : stretch f p = p := by simp [stretch, he]
    rw [hfix]
    simp [stretch, he']
  have hq : 7/10 ≤ f (rad p) := hr.ge.trans (f.monotone hp)
  have hp' : 0 < rad p := by linarith
  have hq' : 0 < f (rad p) := by linarith
  have he : scale f (rad p) = f (rad p) / rad p := by rw [scale, max_eq_right hp]
  have hs : 0 ≤ scale f (rad p) := (div_pos hq' hp').le.trans he.ge
  have hx : rad (stretch f p) = f (rad p) := by
    change max |scale f (rad p) * p.1| |scale f (rad p) * p.2| = _
    rw [abs_mul, abs_mul, abs_of_nonneg hs, ← mul_max_of_nonneg _ _ hs, he]
    exact div_mul_cancel₀ _ hp'.ne'
  have hinv : scale f.symm (rad (stretch f p)) * scale f (rad p) = 1 := by
    rw [hx, scale, max_eq_right hq, f.symm_apply_apply, he]
    field_simp
  apply Prod.ext
  · change scale f.symm (rad (stretch f p)) * (scale f (rad p) * p.1) = _
    rw [← mul_assoc, hinv, one_mul]
  · change scale f.symm (rad (stretch f p)) * (scale f (rad p) * p.2) = _
    rw [← mul_assoc, hinv, one_mul]

def shrink : Plane ≃ₜ Plane where
  toFun := stretch radial
  invFun := stretch radial.symm
  left_inv := stretch_inv radial (by intro x hx; change phi x = x; rw [phi, if_pos hx])
  right_inv := stretch_inv radial.symm (by intro x hx; change unphi x = x; rw [unphi, if_pos hx])
  continuous_toFun := stretch_cont _
  continuous_invFun := stretch_cont _

def g0 : Space ≃ₜ Space := shrink.prodCongr vertical.toHomeomorph

def g1 : Space ≃ₜ Space where
  toFun p := ((2 - p.2, 2/25*p.1.2), 3/25*p.1.1)
  invFun p := ((p.2*25/3, p.1.2*25/2), 2 - p.1.1)
  left_inv := by
    rintro ⟨⟨x,y⟩,z⟩
    simp only [Prod.mk.injEq]
    exact ⟨⟨by ring, by ring⟩, by ring⟩
  right_inv := by
    rintro ⟨⟨x,y⟩,z⟩
    simp only [Prod.mk.injEq]
    exact ⟨⟨by ring, by ring⟩, by ring⟩
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def translate : Space ≃ₜ Space where
  toFun p := ((p.1.1 - 2, p.1.2), p.2)
  invFun p := ((p.1.1 + 2, p.1.2), p.2)
  left_inv := by intro p; simp
  right_inv := by intro p; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def g2 := (translate.trans twist).trans translate.symm

def factor (x z : ℝ) := 1 + 8 * clamp (20 * (|z|-1/10)) * clamp (5 * (3/5-|z|)) *
    clamp (10/3 * (x-7/5)) * clamp (10/3 * (13/5-x))

theorem factor_pos (x z : ℝ) : 0 < factor x z := by
  unfold factor clamp
  positivity

def g3 : Space ≃ₜ Space where
  toFun p := ((p.1.1, p.1.2 * factor p.1.1 p.2), p.2)
  invFun p := ((p.1.1, p.1.2 / factor p.1.1 p.2), p.2)
  left_inv := by intro p; simp [mul_div_cancel_right₀ _ (factor_pos _ _).ne']
  right_inv := by intro p; simp [div_mul_cancel₀ _ (factor_pos _ _).ne']
  continuous_toFun := by unfold factor clamp; fun_prop
  continuous_invFun := by
    refine Continuous.prodMk (Continuous.prodMk (by fun_prop) ?_) (by fun_prop)
    exact Continuous.div (by fun_prop) (by unfold factor clamp; fun_prop)
      (fun _ => (factor_pos _ _).ne')

def shear (y z : ℝ) := -7/2 * clamp (50/3 * (|z|-3/25)) *
    clamp (5 * (3/5-|z|)) * clamp (5/2-|y|)

def g4 : Space ≃ₜ Space where
  toFun p := ((p.1.1 + shear p.1.2 p.2, p.1.2), p.2)
  invFun p := ((p.1.1 - shear p.1.2 p.2, p.1.2), p.2)
  left_inv := by intro p; simp
  right_inv := by intro p; simp
  continuous_toFun := by unfold shear clamp; fun_prop
  continuous_invFun := by unfold shear clamp; fun_prop

def ambient : Space ≃ₜ Space := (((g0.trans g1).trans g2).trans g3).trans g4

def coords : E ≃ₜ Space :=
  (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).trans
    { toFun := fun p => ((p 0, p 1), p 2)
      invFun := fun p => ![p.1.1,p.1.2,p.2]
      left_inv := by intro p; funext i; fin_cases i <;> rfl
      right_inv := by intro p; rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by
        apply continuous_pi
        intro i
        fin_cases i <;> simp <;> fun_prop }

def g : E ≃ₜ E := (coords.trans ambient).trans coords.symm

def torus : Set E := {p | 4/5 < rad (coords p).1 ∧ rad (coords p).1 < 16/5 ∧
    |(coords p).2| < 3/5}

theorem torusOpen : IsOpen torus := by
  have hr : Continuous (fun p => rad (coords p).1) := by unfold rad; fun_prop
  exact (isOpen_lt continuous_const hr).inter
    ((isOpen_lt hr continuous_const).inter (isOpen_lt (show Continuous (fun x => |(coords x).2|) by fun_prop) continuous_const))

def Good (w : Space) (v : ℝ) : Prop :=
  |w.1.1| < 16/5 ∧ |w.1.2| < 16/5 ∧ |w.2| < 3/5 ∧ |v| < 16/5 ∧
    (w.1.1 < -4/5 ∨ (4/5 < v ∧ (4/5 < w.1.1 ∨ 4/5 < w.1.2)) ∨
      (v < -4/5 ∧ (4/5 < w.1.1 ∨ w.1.2 < -4/5)))

theorem clamp_one {x : ℝ} (h : 1 ≤ x) : clamp x = 1 := by
  rw [clamp, min_eq_left h, max_eq_right zero_le_one]

theorem clamp_zero {x : ℝ} (h : x ≤ 0) : clamp x = 0 := by
  rw [clamp, max_eq_left ((min_le_right _ _).trans h)]

theorem step_rad (p : Plane) (z : ℝ) : rad (twistStep (p,z)).1 = rad p := by
  change rad (undo (twistRate (rad p) z) p) = _
  unfold undo
  rw [rad_turn, rad_turn, rad_turn]
  exact (partial_inv (by rw [abs_neg]; exact rate_bound _ _) _).1

theorem twist_rad (p : Plane) (z : ℝ) : rad (twist (p,z)).1 = rad p := by
  have h (q : Space) : rad (twistStep q).1 = rad q.1 := step_rad _ _
  change rad (twistStep (twistStep (twistStep (twistStep (p,z))))).1 = _
  rw [h,h,h,h]

theorem twist_fixed (p : Plane) (z : ℝ) (hr : rad p ≤ 3/10)
    (hz : 1/10 ≤ |z|) (hz' : |z| ≤ 1/2) : twist (p,z) = (p,z) := by
  have moveStep (q : Plane) : twistStep (q,z) = (undo (twistRate (rad q) z) q,z) := rfl
  change twistStep (twistStep (twistStep (twistStep (p,z)))) = _
  rcases le_total z 0 with h | h
  · rw [abs_of_nonpos h] at hz
    have fix (q : Plane) : twistStep (q,z) = (q,z) := by
      rw [moveStep, twistRate, clamp_zero (show 5 * (z+1/10) ≤ 0 by linarith)]
      simp only [mul_zero, zero_mul, zero_sub, undo, neg_neg, partial_end, four]
    rw [fix, fix, fix, fix]
  · rw [abs_of_nonneg h] at hz hz'
    have fix (q : Plane) (hq : rad q = rad p) : twistStep (q,z) =
        (turn (turn (turn q)),z) := by
      rw [moveStep, twistRate, hq,
        clamp_one (show 1 ≤ 4 * (11/20 - rad p) by linarith),
        clamp_one (show 1 ≤ 5 * (z+1/10) by linarith),
        clamp_one (show 1 ≤ 10/3 * (4/5-z) by linarith)]
      norm_num [undo, partial_start]
    rw [fix p rfl, fix _ (by simp only [rad_turn]),
      fix _ (by simp only [rad_turn]), fix _ (by simp only [rad_turn])]
    simp only [four]

theorem shrink_rad {p : Plane} (h : 4/5 ≤ rad p) (h' : rad p ≤ 16/5) :
    199/100 ≤ rad (shrink p) ∧ rad (shrink p) ≤ 201/100 := by
  have hq : 199/100 ≤ radial (rad p) ∧ radial (rad p) ≤ 201/100 := by
    constructor
    · exact le_trans (show 199/100 ≤ radial (4/5) by change _ ≤ phi _; norm_num [phi])
        (radial.monotone h)
    · exact le_trans (radial.monotone h')
        (show radial (16/5) ≤ 201/100 by change phi _ ≤ _; norm_num [phi])
  have hr : 0 < rad p := by linarith
  have hs : 0 ≤ scale radial (rad p) := by
    rw [scale, max_eq_right (show 7/10 ≤ rad p by linarith)]
    exact div_nonneg (by linarith) hr.le
  have he : rad (shrink p) = radial (rad p) := by
    change max |scale radial (rad p) * p.1| |scale radial (rad p) * p.2| = _
    rw [abs_mul, abs_mul, abs_of_nonneg hs, ← mul_max_of_nonneg _ _ hs]
    change scale radial (rad p) * rad p = _
    rw [scale, max_eq_right (show 7/10 ≤ rad p by linarith), div_mul_cancel₀ _ hr.ne']
  rwa [he]

theorem small_z {z : ℝ} (h : |z| ≤ 3/5) : |vertical z| ≤ 1/100 := by
  rw [abs_le] at h ⊢
  constructor
  · exact le_trans (show -(1/100) ≤ vertical (-(3/5)) by change _ ≤ psi _; norm_num [psi])
      (vertical.monotone h.1)
  · exact le_trans (vertical.monotone h.2)
      (show vertical (3/5) ≤ 1/100 by change psi _ ≤ _; norm_num [psi])

theorem factor_eq {x z : ℝ} (hx : |x-2| ≤ 17/100) (hz : |z| ≤ 1/4) :
    factor x z = 1 + 8 * clamp (20 * (|z| - 1/10)) := by
  rw [abs_le] at hx
  unfold factor
  rw [clamp_one (show 1 ≤ 5 * (3/5 - |z|) by linarith),
    clamp_one (show 1 ≤ 10/3 * (x-7/5) by linarith),
    clamp_one (show 1 ≤ 10/3 * (13/5-x) by linarith)]
  simp

theorem factor_bounds {x z : ℝ} (hx : |x-2| ≤ 17/100) (hz : |z| ≤ 1/4) :
    factor x z ≤ 9 ∧ (2/15 ≤ |z| → 6 ≤ factor x z) := by
  rw [factor_eq hx hz]
  constructor
  · linarith [(clamp_mem (20 * (|z| - 1/10))).2]
  · intro h
    have hh : 5/8 ≤ clamp (20 * (|z| - 1/10)) :=
      le_trans (le_min (by norm_num) (by linarith)) (le_max_right _ _)
    linarith

theorem shear_eq {y z : ℝ} (hy : |y| ≤ 3/2) (hz : |z| ≤ 1/4) :
    shear y z = -7/2 * clamp (50/3 * (|z| - 3/25)) := by
  unfold shear
  rw [clamp_one (show 1 ≤ 5 * (3/5 - |z|) by linarith),
    clamp_one (show 1 ≤ 5/2 - |y| by linarith)]
  simp

theorem shear_bounds {x y z : ℝ} (hx : |x-2| ≤ 17/100)
    (hy : |y| ≤ 3/2) (hz : |z| ≤ 1/4) :
    |x + shear y z| < 16/5 ∧ (|z| ≤ 2/15 → 4/5 < x + shear y z) ∧
      (9/50 ≤ |z| → x + shear y z < -4/5) := by
  rw [abs_le] at hx
  rw [shear_eq hy hz, abs_lt]
  obtain ⟨hc,hd⟩ := clamp_mem (50/3 * (|z| - 3/25))
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
  · intro h
    have hh : clamp (50/3 * (|z| - 3/25)) ≤ 2/9 :=
      max_le (by norm_num) ((min_le_right _ _).trans (by linarith))
    linarith
  · intro h
    rw [clamp_one (by linarith)]
    linarith

def safe (w : Space) := 9/10 < rad w.1 ∧ rad w.1 < 14/5 ∧ |w.2| < 3/10

theorem good_finish {x y z v : ℝ} (hx : |x-2| ≤ 17/100)
    (hy : |y| ≤ 161/1000) (hz : |z| ≤ 1/4) (hv : |v| ≤ 201/100)
    (hn : 9/50 ≤ |z| ∨ 199/100 ≤ |v|)
    (he : 2/15 ≤ |z| → y = 2/25 * v) :
    Good (g4 (g3 ((x,y),z))) v ∧ safe (g4 (g3 ((x,y),z))) := by
  have ⟨hf,hf'⟩ := factor_bounds hx hz
  have hf0 := factor_pos x z
  have hy' : |y * factor x z| ≤ 3/2 := by
    rw [abs_mul, abs_of_pos hf0]
    exact (mul_le_mul hy hf hf0.le (by norm_num)).trans (by norm_num)
  have ⟨ha,hb,hc⟩ := shear_bounds hx hy' hz
  constructor
  swap
  ·
    change 9/10 < max |x + shear (y * factor x z) z| |y * factor x z| ∧
      max |x + shear (y * factor x z) z| |y * factor x z| < 14/5 ∧ |z| < 3/10
    rw [shear_eq hy' hz]
    have hp := clamp_mem (50/3 * (|z|-3/25))
    rw [abs_le] at hx
    refine ⟨?_,max_lt (abs_lt.mpr ⟨by linarith [hp.2],by linarith [hp.1]⟩)
      (by linarith),by linarith⟩
    rw [lt_max_iff]
    by_cases he' : 9/50 ≤ |z|
    · left
      rw [clamp_one (by linarith)]
      linarith [neg_le_abs (x + -7/2 * 1)]
    rcases lt_or_ge |z| (2/15) with he''|he''
    · left
      have hu : clamp (50/3 * (|z| - 3/25)) ≤ 2/9 :=
        max_le (by norm_num) ((min_le_right _ _).trans (by linarith))
      exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    right
    rw [he he'',abs_mul,abs_mul,abs_of_pos hf0,abs_of_pos (show (0:ℝ)<2/25 by norm_num)]
    have h₀ := hn.resolve_left he'
    nlinarith [hf' he'']
  change Good ((x + shear (y * factor x z) z, y * factor x z), z) v
  unfold Good
  dsimp only
  refine ⟨ha, by linarith, by linarith, by linarith, ?_⟩
  rcases hn with hn | hn
  · exact Or.inl (hc hn)
  right
  rcases le_total 0 v with h | h
  · rw [abs_of_nonneg h] at hn
    refine Or.inl ⟨by linarith, ?_⟩
    rcases le_total |z| (2/15) with hz' | hz'
    · exact Or.inl (hb hz')
    right
    rw [he hz']
    nlinarith [hf' hz']
  · rw [abs_of_nonpos h] at hn
    refine Or.inr ⟨by linarith, ?_⟩
    rcases le_total |z| (2/15) with hz' | hz'
    · exact Or.inl (hb hz')
    right
    rw [he hz']
    nlinarith [hf' hz']

theorem good_mid {x y z : ℝ} (hlo : 199/100 ≤ max |x| |y|)
    (hhi : max |x| |y| ≤ 201/100) (hz : |z| ≤ 1/100) :
    Good (g4 (g3 (g2 (g1 ((x,y),z))))) y ∧ safe (g4 (g3 (g2 (g1 ((x,y),z))))) := by
  let p : Plane := (2 - z - 2, 2/25*y)
  let w := 3/25*x
  have hp : rad p ≤ 161/1000 := by
    have hy := (max_le_iff.mp hhi).2
    have hz' := abs_le.mp hz
    rw [abs_le] at hy
    simp only [rad, p, max_le_iff, abs_le]
    constructor <;> constructor <;> linarith
  have hw : |w| ≤ 1/4 := by
    have hx := abs_le.mp (max_le_iff.mp hhi).1
    rw [abs_le]
    unfold w
    constructor <;> linarith
  have ht := (twist_rad p w).le.trans hp
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp ht
  let a : Space := g4 (g3 (((twist (p,w)).1.1 + 2, (twist (p,w)).1.2),w))
  change Good a y ∧ safe a
  have h₃ : |(twist (p,w)).1.1 + 2 - 2| ≤ 17/100 := by
    rw [add_sub_cancel_right]
    linarith
  refine good_finish h₃ h₂ hw (max_le_iff.mp hhi).2 ?_ ?_
  · rcases le_max_iff.mp hlo with hh | hh
    · left
      by_contra! h
      unfold w at h
      rw [abs_lt] at h
      exact (not_lt_of_ge hh) (abs_lt.mpr ⟨by linarith, by linarith⟩)
    · exact Or.inr hh
  · intro hw'
    rw [twist_fixed p w (by linarith) (by linarith) (by linarith)]

def transverse (x : E) := (shrink (coords x).1).2

def block : Set E := {p | 4/5 ≤ rad (coords p).1 ∧ rad (coords p).1 ≤ 16/5 ∧
    |(coords p).2| ≤ 3/5}

theorem block_compact : IsCompact block := by
  let A := {p : Space | 4/5 ≤ rad p.1 ∧ rad p.1 ≤ 16/5 ∧ |p.2| ≤ 3/5}
  have h : Continuous (fun p : Space => rad p.1) := by unfold rad; fun_prop
  have hc : IsClosed A := (isClosed_le continuous_const h).inter
    ((isClosed_le h continuous_const).inter (isClosed_le continuous_snd.abs continuous_const))
  have hk : IsCompact A := by
    apply (isCompact_closedBall (0 : Space) (16/5)).of_isClosed_subset hc
    rintro p ⟨_,hr,hz⟩
    rw [mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def, Real.norm_eq_abs,
      Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le hr (hz.trans (by norm_num))
  exact coords.isCompact_preimage.mpr hk

set_option maxHeartbeats 800000 in
theorem good_safe {x : E} (hx : x ∈ block) :
    Good (coords (g x)) (transverse x) ∧ safe (coords (g x)) := by
  obtain ⟨h₀,h₁,h₂⟩ := hx
  have ⟨hl,hh⟩ := shrink_rad h₀ h₁
  change Good (coords (coords.symm (ambient (coords x)))) _ ∧ safe (coords (coords.symm (ambient (coords x))))
  rw [Homeomorph.apply_symm_apply]
  exact good_mid (x := (shrink (coords x).1).1) (y := (shrink (coords x).1).2)
    (z := vertical (coords x).2) hl hh (small_z h₂)

theorem good_closed {x : E} (hx : x ∈ block) : Good (coords (g x)) (transverse x) :=
  (good_safe hx).1

theorem good {x : E} (hx : x ∈ torus) : Good (coords (g x)) (transverse x) :=
  good_closed ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩

def mix (t x y : ℝ) := (1 - clamp t) * x + clamp t * y

theorem mix_zero {t : ℝ} (ht : t ≤ 0) (x y : ℝ) : mix t x y = x := by
  simp [mix, clamp_zero ht]

theorem mix_one {t : ℝ} (ht : 1 ≤ t) (x y : ℝ) : mix t x y = y := by
  simp [mix, clamp_one ht]

theorem mix_lt {x y r : ℝ} (hx : x < r) (hy : y < r) (t : ℝ) : mix t x y < r := by
  have ⟨h₀,h₁⟩ := clamp_mem t
  unfold mix
  have hu := mul_le_mul_of_nonneg_right (show x ≤ max x y from le_max_left _ _)
    (show 0 ≤ 1 - clamp t by linarith)
  have hv := mul_le_mul_of_nonneg_right (le_max_right x y) h₀
  nlinarith [max_lt hx hy]

theorem lt_mix {x y r : ℝ} (hx : r < x) (hy : r < y) (t : ℝ) : r < mix t x y := by
  have h := mix_lt (neg_lt_neg hx) (neg_lt_neg hy) t
  unfold mix at *
  linarith

theorem mix_abs {x y r : ℝ} (hx : |x| < r) (hy : |y| < r) (t : ℝ) : |mix t x y| < r :=
  abs_lt.mpr ⟨lt_mix (abs_lt.mp hx).1 (abs_lt.mp hy).1 t, mix_lt (abs_lt.mp hx).2 (abs_lt.mp hy).2 t⟩

def slide (w : Space) (v t : ℝ) : Space :=
  ((mix (3*t-1) w.1.1 (-2), mix (3*t-2) (mix (3*t) w.1.2 v) 0), mix (3*t) w.2 0)

theorem slide_zero (w : Space) (v : ℝ) : slide w v 0 = w := by
  norm_num [slide, mix, clamp]

theorem slide_one (w : Space) (v : ℝ) : slide w v 1 = ((-2,0),0) := by
  norm_num [slide, mix, clamp]

theorem slide_inside {w : Space} {v : ℝ} (h : Good w v) (t : ℝ) :
    coords.symm (slide w v t) ∈ torus := by
  obtain ⟨hx,hy,hz,hv,hd⟩ := h
  unfold torus
  rw [mem_ofPred_eq, Homeomorph.apply_symm_apply]
  simp only [slide, rad]
  refine ⟨?_, max_lt (mix_abs hx (by norm_num) _)
    (mix_abs (mix_abs hy hv _) (by norm_num) _), mix_abs hz (by norm_num) _⟩
  rcases le_total 2 (3*t) with ht | ht
  · rw [mix_one (show 1 ≤ 3*t-1 by linarith)]
    exact lt_of_lt_of_le (by norm_num : (4:ℝ)/5 < |-2|) (le_max_left _ _)
  rw [mix_zero (show 3*t-2 ≤ 0 by linarith)]
  have pos {a : ℝ} (ha : 4/5 < a) : 4/5 < |a| := ha.trans_le (le_abs_self a)
  have neg {a : ℝ} (ha : a < -4/5) : 4/5 < |a| := by linarith [neg_le_abs a]
  rw [lt_max_iff]
  rcases hd with hx' | ⟨hv',hh⟩ | ⟨hv',hh⟩
  · exact Or.inl (neg (mix_lt hx' (by norm_num) _))
  · rcases le_total 1 (3*t) with ht' | ht'
    · rw [mix_one ht']
      exact Or.inr (pos hv')
    rw [mix_zero (show 3*t-1 ≤ 0 by linarith)]
    exact hh.imp (fun h => pos h) (fun h => pos (lt_mix h hv' _))
  · rcases le_total 1 (3*t) with ht' | ht'
    · rw [mix_one ht']
      exact Or.inr (neg hv')
    rw [mix_zero (show 3*t-1 ≤ 0 by linarith)]
    exact hh.imp (fun h => pos h) (fun h => neg (mix_lt h hv' _))

theorem nested : MapsTo g torus torus := by
  intro x hx
  simpa only [slide_zero, Homeomorph.symm_apply_apply] using slide_inside (good hx) 0

def pt : torus := ⟨coords.symm ((-2,0),0), by
  unfold torus
  rw [mem_ofPred_eq, Homeomorph.apply_symm_apply]
  norm_num [rad]⟩

def shrinkHom : C(I × torus, torus) where
  toFun z := ⟨coords.symm (slide (coords (g z.2)) (transverse z.2) z.1),
    slide_inside (good z.2.property) z.1⟩
  continuous_toFun := by
    have hc : Continuous (fun q : Space × ℝ × ℝ => slide q.1 q.2.1 q.2.2) := by
      unfold slide mix clamp
      fun_prop
    have ht : Continuous transverse := (shrink.continuous.comp coords.continuous.fst).snd
    have hx : Continuous (fun z : I × torus => (z.2 : E)) :=
      continuous_subtype_val.comp continuous_snd
    exact (coords.symm.continuous.comp (hc.comp
      ((coords.continuous.comp (g.continuous.comp hx)).prodMk
        ((ht.comp hx).prodMk (continuous_subtype_val.comp continuous_fst))))).subtype_mk _

theorem shrink_zero (x : torus) : (shrinkHom (0,x) : E) = g x := by
  change coords.symm (slide (coords (g x)) (transverse x) 0) = g x
  rw [slide_zero, Homeomorph.symm_apply_apply]

theorem shrink_one (x : torus) : shrinkHom (1,x) = pt := by
  apply Subtype.ext
  change coords.symm (slide (coords (g x)) (transverse x) 1) = _
  rw [slide_one]
  rfl

def W := basin g torus

theorem open_W : IsOpen W := isOpen_iUnion (stageOpen g torusOpen)

theorem contract_W : ContractibleSpace W :=
  basinContract torusOpen nested pt shrinkHom shrink_zero shrink_one

theorem block_inside : block ⊆ W := by
  intro p hp
  refine mem_iUnion.mpr ⟨1, ?_⟩
  change g p ∈ torus
  simpa only [slide_zero, Homeomorph.symm_apply_apply] using slide_inside (good_closed hp) 0

def coreBlock : Set W := Subtype.val ⁻¹' block

theorem coreBlock_compact : IsCompact coreBlock := by
  rw [Topology.IsInducing.subtypeVal.isCompact_iff, coreBlock, Subtype.image_preimage_val,
    inter_eq_right.mpr block_inside]
  exact block_compact

end Square

namespace Infinity

open Square

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

/-- Lift along a contraction which fixes a prescribed basepoint. -/
theorem liftOn {S : Set Space} {a : Space} (ha : a ∈ S)
    (H : I × Space → Space) (hc : Continuous H)
    (hs : ∀ t : I, ∀ x ∈ S, H (t,x) ∈ S)
    (h0 : ∀ x, H (0,x) = a) (h1 : ∀ x, H (1,x) = x)
    (hfix : ∀ t, H (t,a) = a)
    {p : Z → Y} (hp : IsCoveringMap p) {f : Space → Y} (hf : ContinuousOn f S)
    {b : Z} (hb : f a = p b) :
    ∃ g : Space → Z, ContinuousOn g S ∧ EqOn (p ∘ g) f S ∧ g a = b := by
  classical
  let B : C(I × S, Y) := ⟨fun w => f (H (w.1, w.2)), by
    refine hf.comp_continuous (hc.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))) ?_
    exact fun w => hs w.1 w.2 w.2.property⟩
  have hz : ∀ x : S, B (0,x) = p (ContinuousMap.const S b x) := by
    intro x
    change f (H (0,x)) = p b
    rw [h0, hb]
  let L := hp.liftHomotopy B (ContinuousMap.const S b) hz
  have hL (t : I) (x : S) : p (L (t,x)) = f (H (t,x)) :=
    congrFun (hp.liftHomotopy_lifts B (ContinuousMap.const S b) hz) (t,x)
  let g : Space → Z := fun x => if hx : x ∈ S then L (1,⟨x,hx⟩) else b
  refine ⟨g, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    apply (L.continuous.comp (continuous_const (y := (1:I)) |>.prodMk
      (continuous_id (X := S)))).congr
    intro x
    simp [g, domRestrict, x.property]
  · intro x hx
    change p (g x) = f x
    rw [show g x = L (1,⟨x,hx⟩) by simp [g,hx], hL, h1]
  · let a' : S := ⟨a,ha⟩
    have ht : Continuous (fun t : I => L (t,a')) := by fun_prop
    have hconst := hp.const_of_comp ht (by
      intro t t'
      rw [hL, hL]
      change f (H (t,a)) = f (H (t',a))
      rw [hfix,hfix]) 1 0
    rw [show g a = L (1,a') by simp [g,ha,a'], hconst]
    exact hp.liftHomotopy_zero B (ContinuousMap.const S b) hz a'

def half (R d : ℝ) : Set Space := {x | R ≤ ‖x.1‖ ∨ R ≤ d * x.2}

def base (R : ℝ) : Space := ((R+1,0),0)

def height (R d : ℝ) (x : Plane) : ℝ := d * R * (1 - clamp (‖x‖ - R))

def line (R t : ℝ) (x : Plane) : Plane :=
  (mix (2*t) (R+1) x.1, mix (2*t) 0 x.2)

def roof (R d : ℝ) (w : I × Space) : Space :=
  let q := line R w.1 w.2.1
  (q, mix (2*(w.1 : ℝ)-1) (height R d q) w.2.2)

theorem base_norm {R : ℝ} (hr : 0 < R) : ‖(base R).1‖ = R+1 := by
  simp [base, Prod.norm_def, Real.norm_eq_abs, abs_of_pos (show 0 < R+1 by linarith),
    max_eq_left (show 0 ≤ R+1 by linarith)]

theorem roof_mem {R d : ℝ} (hd : d = 1 ∨ d = -1) (t : I) (x : Space)
    (hx : x ∈ half R d) : roof R d (t,x) ∈ half R d := by
  let q := line R t x.1
  change R ≤ ‖q‖ ∨ R ≤ d * mix (2*(t:ℝ)-1) (height R d q) x.2
  by_cases h : R ≤ ‖q‖
  · exact Or.inl h
  right
  have he : height R d q = d*R := by
    rw [height, clamp_zero (sub_nonpos.mpr (le_of_not_ge h)), sub_zero, mul_one]
  rw [he]
  rcases le_total (2*(t:ℝ)) 1 with ht | ht
  · rw [mix_zero (by linarith)]
    rcases hd with rfl | rfl <;> simp
  have hq : q = x.1 := by simp [q,line,mix_one ht]
  rw [hq] at h
  have hy : R ≤ d*x.2 := Or.resolve_left hx h
  have ⟨h₀,h₁⟩ := clamp_mem (2*(t:ℝ)-1)
  unfold mix
  rcases hd with rfl | rfl <;> nlinarith

theorem halfLift {R d : ℝ} (hr : 0 < R) (hd : d = 1 ∨ d = -1)
    {p : Z → Y} (hp : IsCoveringMap p) {f : Space → Y} (hf : ContinuousOn f (half R d))
    {b : Z} (hb : f (base R) = p b) :
    ∃ g : Space → Z, ContinuousOn g (half R d) ∧ EqOn (p ∘ g) f (half R d) ∧
      g (base R) = b := by
  have ha : base R ∈ half R d := Or.inl (by rw [base_norm hr]; linarith)
  have he : height R d (base R).1 = 0 := by
    rw [height, base_norm hr, clamp_one (by linarith)]
    ring
  have hline (t : ℝ) : line R t (base R).1 = (base R).1 := by
    simp only [line, base, mix, Prod.mk.injEq]
    constructor <;> ring
  refine liftOn ha (roof R d) ?_ (roof_mem hd) ?_ ?_ ?_ hp hf hb
  · unfold roof height line mix clamp
    fun_prop
  · intro x
    change (line R 0 x.1, mix (2*0-1) (height R d (line R 0 x.1)) x.2) = _
    have h : line R 0 x.1 = (base R).1 := by norm_num [line, mix, clamp, base]
    rw [h, mix_zero (by norm_num), he]
    rfl
  · intro x
    change (line R 1 x.1, mix (2*1-1) (height R d (line R 1 x.1)) x.2) = _
    rw [mix_one (by norm_num)]
    norm_num [line, mix, clamp]
  · intro t
    dsimp only [roof]
    rw [hline, he]
    simp [base, mix]

theorem overlap {R : ℝ} (hr : 0 < R) :
    IsPreconnected (half R 1 ∩ half R (-1)) := by
  have he : half R 1 ∩ half R (-1) =
      {u : Plane | R ≤ dist u 0} ×ˢ (univ : Set ℝ) := by
    ext ⟨x,z⟩
    simp only [half, mem_inter_iff, mem_ofPred_eq, one_mul, neg_one_mul, mem_prod,
      dist_zero_right, mem_univ, and_true]
    constructor
    · rintro ⟨h | h, k | k⟩ <;> first | assumption | linarith
    exact fun h => ⟨Or.inl h,Or.inl h⟩
  rw [he]
  have hd : 1 < Module.rank ℝ Plane := by
    apply Module.one_lt_rank_of_one_lt_finrank
    simp [Plane, Module.finrank_prod]
  obtain ⟨a,ha,h⟩ := isPathConnected_sphere hd (0 : Plane) hr.le
  have hh : IsPathConnected {u : Plane | R ≤ dist u 0} := by
    refine ⟨a, (mem_sphere.mp ha).ge, fun x hx => ?_⟩
    obtain ⟨y,hy,hxy⟩ := reachSphere (0 : Plane) x hr.le hx
    exact ((h hy).mono (fun _ hw => (mem_sphere.mp hw).ge)).trans hxy.symm
  exact (hh.prod isPathConnected_univ).isConnected.isPreconnected

theorem exteriorLift {R : ℝ} (hr : 0 < R) {p : Z → Y} (hp : IsCoveringMap p)
    (hs : Function.Surjective p) (f : Space → Y)
    (hf : ContinuousOn f {x | R ≤ ‖x‖}) :
    ∃ g : Space → Z, ContinuousOn g {x | R ≤ ‖x‖} ∧ EqOn (p ∘ g) f {x | R ≤ ‖x‖} := by
  classical
  have he : {x : Space | R ≤ ‖x‖} = half R 1 ∪ half R (-1) := by
    ext ⟨x,z⟩
    simp only [half, mem_union, mem_ofPred_eq, Prod.norm_def, Real.norm_eq_abs, one_mul,
      neg_one_mul, le_max_iff, abs_eq_max_neg]
    tauto
  rw [he] at hf ⊢
  obtain ⟨b,hb⟩ := hs (f (base R))
  obtain ⟨g,hg,eg,hg₀⟩ := halfLift hr (Or.inl rfl) hp (hf.mono subset_union_left) hb.symm
  obtain ⟨k,hk,ek,hk₀⟩ := halfLift hr (Or.inr rfl) hp (hf.mono subset_union_right) hb.symm
  have hbase : R ≤ ‖(base R).1‖ := by rw [base_norm hr]; linarith
  have eq : EqOn g k (half R 1 ∩ half R (-1)) :=
    hp.eqOn_of_comp_eqOn (overlap hr) (hg.mono inter_subset_left) (hk.mono inter_subset_right)
      (fun _ hx => (eg hx.1).trans (ek hx.2).symm)
      (a := base R) ⟨Or.inl hbase,Or.inl hbase⟩ (hg₀.trans hk₀.symm)
  have closed (d : ℝ) : IsClosed (half R d) :=
    (isClosed_le continuous_const continuous_fst.norm).union
      (isClosed_le continuous_const (continuous_const.mul continuous_snd))
  let G := (half R 1).piecewise g k
  have hg' : EqOn G g (half R 1) := fun _ hx => piecewise_eq_of_mem _ _ _ hx
  have hk' : EqOn G k (half R (-1)) := by
    intro x hx
    by_cases hx' : x ∈ half R 1
    · exact (hg' hx').trans (eq ⟨hx',hx⟩)
    · simp [G,hx']
  refine ⟨G, (hg.congr hg').union_of_isClosed (hk.congr hk') (closed _) (closed _), ?_⟩
  rintro x (hx | hx)
  · exact (congrArg p (hg' hx)).trans (eg hx)
  · exact (congrArg p (hk' hx)).trans (ek hx)

/-- Far enough out in Euclidean three-space every continuous map outside
a compact set lifts through a surjective covering. -/
def LiftsAtInfinity (X : Type) [TopologicalSpace X] : Prop :=
  ∀ {B A : Type} [TopologicalSpace B] [TopologicalSpace A] {p : A → B},
    IsCoveringMap p → Function.Surjective p → ∀ (K : Set X), IsCompact K →
    ∀ f : X → B, ContinuousOn f Kᶜ →
      ∃ L : Set X, IsCompact L ∧ ∃ g : X → A, ContinuousOn g Lᶜ ∧ EqOn (p ∘ g) f Lᶜ

theorem euclidean {X : Type} [TopologicalSpace X] (e : X ≃ₜ E) : LiftsAtInfinity X := by
  intro B A _ _ p hp hs K hk f hf
  let u := e.trans coords
  obtain ⟨R,hR,hb⟩ := (hk.image u.continuous).isBounded.subset_ball_lt 0 (0 : Space)
  have hsub : MapsTo u.symm {x : Space | R ≤ ‖x‖} Kᶜ := by
    intro x hx h
    have hh := hb (mem_image_of_mem u h)
    rw [mem_ball, Homeomorph.apply_symm_apply, dist_zero_right] at hh
    exact (not_lt_of_ge hx) hh
  obtain ⟨g,hg,he⟩ := exteriorLift hR hp hs (f ∘ u.symm)
    (hf.comp u.symm.continuous.continuousOn hsub)
  have hu : MapsTo u (u.symm '' closedBall 0 R)ᶜ {x : Space | R ≤ ‖x‖} := by
    intro x hx
    change R ≤ ‖u x‖
    apply le_of_not_gt
    intro h
    exact hx ⟨u x, mem_closedBall.mpr (by rw [dist_zero_right]; exact h.le),
      u.symm_apply_apply x⟩
  refine ⟨_, (isCompact_closedBall (0 : Space) R).image u.symm.continuous,
    g ∘ u, hg.comp u.continuous.continuousOn hu, ?_⟩
  intro x hx
  exact (he (hu hx)).trans (congrArg f (u.symm_apply_apply x))

section Transport

variable {X B F J : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace F]
  [DiscreteTopology F]

/-- Transport of a sheet along a chain of connected chart pieces. A change
of chart at a single point contributes exactly the prescribed permutation. -/
inductive Travel (D : FiberBundleCore J B F) (f : X → B) (S : Set X) :
    J → X → J → X → (F → F) → Prop where
  | stay {i : J} {x y : X} {V : Set X} (hv : IsPreconnected V) (hx : x ∈ V) (hy : y ∈ V)
      (hs : V ⊆ S) (hi : MapsTo f V (D.baseSet i)) : Travel D f S i x i y id
  | change {i j : J} {x : X} (hx : x ∈ S) (hi : f x ∈ D.baseSet i) (hj : f x ∈ D.baseSet j) :
      Travel D f S i x j x (D.coordChange i j (f x))
  | trans {i j k : J} {x y z : X} {u v : F → F} (h : Travel D f S i x j y u)
      (h' : Travel D f S j y k z v) : Travel D f S i x k z (v ∘ u)

theorem Travel.eval {D : FiberBundleCore J B F} {f : X → B} {S : Set X}
    {i j : J} {x y : X} {u : F → F} (h : Travel D f S i x j y u)
    {g : X → D.TotalSpace} (hg : ContinuousOn g S) (he : EqOn (D.proj ∘ g) f S) :
    (D.localTriv j (g y)).2 = u (D.localTriv i (g x)).2 := by
  induction h with
  | @stay i x y V hv hx hy hs hi =>
    have hm : MapsTo g V (D.localTriv i).source := by
      intro a ha
      change D.proj (g a) ∈ D.baseSet i
      rw [show D.proj (g a) = f a from he (hs ha)]
      exact hi ha
    exact hv.constant (((D.localTriv i).continuousOn_toFun.comp (hg.mono hs) hm).snd) hy hx
  | @change i j x hx hi hj =>
    have hfx : f x = (g x).1 := (he hx).symm
    rw [hfx] at hi hj ⊢
    exact (D.coordChange_comp _ i j _ ⟨⟨D.mem_baseSet_at _, hi⟩, hj⟩ (g x).2).symm
  | trans _ _ h₁ h₂ => rw [h₂, h₁]; rfl

/-- A fixed-point-free transport around a closed chain arbitrarily far out
precludes a homeomorphism to three-space. Use the regular action on the
permutation group to make every nonidentity label fixed-point-free. -/
theorem obstruction [Nonempty F] (D : FiberBundleCore J B F) (K : Set X) (hk : IsCompact K)
    (f : X → B) (hf : ContinuousOn f Kᶜ)
    (h : ∀ L : Set X, IsCompact L →
      ∃ i x u, Travel D f Lᶜ i x i x u ∧ ∀ v, v ≠ u v) :
    ¬ LiftsAtInfinity X := by
  intro ht
  have hp : IsCoveringMap D.proj :=
    IsFiberBundle.isCoveringMap (F := F) fun b =>
      ⟨D.localTriv (D.indexAt b), D.mem_baseSet_at b⟩
  have hs : Function.Surjective D.proj := fun b => ⟨⟨b, Classical.arbitrary F⟩, rfl⟩
  obtain ⟨L,hL,g,hg,he⟩ := ht hp hs K hk f hf
  obtain ⟨i,x,u,hu,hne⟩ := h L hL
  exact hne _ (hu.eval hg he)

/-- Two connected sets in two charts can detect nontrivial transport without
a subdivision theorem. Their two common points would force different values
of the same constant coordinate in the second chart. -/
def Detects (D : FiberBundleCore J B F) (f : X → B) (S : Set X) : Prop :=
  ∃ (i j : J) (P Q : Set X) (x y : X),
    IsPreconnected P ∧ IsPreconnected Q ∧ x ∈ P ∩ Q ∧ y ∈ P ∩ Q ∧
    P ⊆ S ∧ Q ⊆ S ∧ MapsTo f P (D.baseSet i) ∧ MapsTo f Q (D.baseSet j) ∧
    ∀ v, D.coordChange i j (f x) v ≠ D.coordChange i j (f y) v

omit [DiscreteTopology F] in
theorem Detects.loop {D : FiberBundleCore J B F} {f : X → B} {S : Set X}
    (h : Detects D f S) : ∃ i x u, Travel D f S i x i x u ∧ ∀ v, v ≠ u v := by
  obtain ⟨i,j,P,Q,x,y,hp,hq,hx,hy,ps,qs,pi,qj,hd⟩ := h
  have h₁ : Travel D f S i x i y id := .stay hp hx.1 hy.1 ps pi
  have h₂ : Travel D f S i y j y (D.coordChange i j (f y)) :=
    .change (ps hy.1) (pi hy.1) (qj hy.2)
  have h₃ : Travel D f S j y j x id := .stay hq hy.2 hx.2 qs qj
  have h₄ : Travel D f S j x i x (D.coordChange j i (f x)) :=
    .change (ps hx.1) (qj hx.2) (pi hx.1)
  refine ⟨_, _, _, ((h₁.trans h₂).trans h₃).trans h₄, ?_⟩
  intro v hv
  apply hd v
  change v = D.coordChange j i (f x) (D.coordChange i j (f y) v) at hv
  exact (congrArg (D.coordChange i j (f x)) hv).trans
    ((D.coordChange_comp j i j _ ⟨⟨qj hx.2, pi hx.1⟩, qj hx.2⟩ _).trans
      (D.coordChange_self j _ (qj hx.2) _))

theorem detectRegular {G : Type} [Group G] {a b : G} (h : a ≠ b) (v : G) : v*a ≠ v*b :=
  fun he => h (mul_left_cancel he)

end Transport

/-- Geometric obstruction. The base may be the complement of the
innermost torus, with f the identity outside that compactum. -/
def Certificate (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (B J F : Type) (_ : TopologicalSpace B) (_ : TopologicalSpace F)
    (_ : DiscreteTopology F) (_ : Nonempty F) (D : FiberBundleCore J B F)
    (K : Set X) (f : X → B), IsCompact K ∧ ContinuousOn f Kᶜ ∧
      ∀ L : Set X, IsCompact L → Detects D f Lᶜ

theorem notEuclidean {X : Type} [TopologicalSpace X] (c : Certificate X) :
    ¬ Nonempty (X ≃ₜ E) := by
  rintro ⟨e⟩
  obtain ⟨B,J,F,tB,tF,dF,hF,D,K,f,hk,hf,hd⟩ := c
  apply obstruction D K hk f hf (fun L hl => (hd L hl).loop)
  exact euclidean e

section Walls

variable {B J G : Type} [TopologicalSpace B] [Group G]

/-- Sector labels need only be specified off the walls. The change of
labelling on any two overlapping charts must be locally a right translation
on that dense set, even in a neighbourhood of each wall point. -/
structure Labels (J B G : Type) [TopologicalSpace B] [Group G] where
  off : Set B
  dense : Dense off
  chart : J → Set B
  opened : ∀ i, IsOpen (chart i)
  cover : ∀ x, ∃ i, x ∈ chart i
  label : J → B → G
  matchAt : ∀ i j, ∀ x ∈ chart i ∩ chart j, ∃ a : G,
    ∀ᶠ y in 𝓝 x, y ∈ off → label i y * a = label j y

namespace Labels

variable (D : Labels J B G)

open scoped Classical in
def jump (i j : J) (x : B) : G :=
  if hx : x ∈ D.chart i ∩ D.chart j then (D.matchAt i j x hx).choose else 1

theorem nearby {i j : J} {x : B} (h : x ∈ D.chart i ∩ D.chart j) :
    ∀ᶠ y in 𝓝 x, y ∈ D.off → D.label i y * D.jump i j x = D.label j y := by
  rw [jump, dif_pos h]
  exact (D.matchAt i j x h).choose_spec

theorem unique {i j : J} {x : B} (h : x ∈ D.chart i ∩ D.chart j) {a : G}
    (ha : ∀ᶠ y in 𝓝 x, y ∈ D.off → D.label i y * a = D.label j y) :
    D.jump i j x = a := by
  obtain ⟨y, hy, hu, hv⟩ :=
    ((mem_closure_iff_frequently.mp (D.dense x)).and_eventually
      ((D.nearby h).and ha)).exists
  exact mul_left_cancel ((hu hy).trans (hv hy).symm)

theorem on_off {i j : J} {x : B} (h : x ∈ D.chart i ∩ D.chart j) (hx : x ∈ D.off) :
    D.jump i j x = (D.label i x)⁻¹ * D.label j x := by
  rw [← (D.nearby h).self_of_nhds hx, inv_mul_cancel_left]

theorem jump_comp {i j k : J} {x : B} (h : x ∈ D.chart i ∩ D.chart j ∩ D.chart k) :
    D.jump i j x * D.jump j k x = D.jump i k x := by
  symm
  apply D.unique ⟨h.1.1,h.2⟩
  filter_upwards [D.nearby h.1, D.nearby (i := j) (j := k) (x := x) ⟨h.1.2,h.2⟩]
    with y hy hz
  intro ho
  rw [← mul_assoc, hy ho, hz ho]

theorem jump_local {i j : J} {x : B} (h : x ∈ D.chart i ∩ D.chart j) :
    ∀ᶠ y in 𝓝 x, D.jump i j y = D.jump i j x := by
  filter_upwards [((D.opened i).inter (D.opened j)).mem_nhds h,
    eventually_eventually_nhds.mpr (D.nearby h)] with y hy he
  exact D.unique hy he

variable [TopologicalSpace G] [DiscreteTopology G]

def core : FiberBundleCore J B G where
  baseSet := D.chart
  isOpen_baseSet := D.opened
  indexAt x := (D.cover x).choose
  mem_baseSet_at x := (D.cover x).choose_spec
  coordChange i j x v := v * D.jump i j x
  coordChange_self := by
    intro i x hx v
    have hh : D.jump i i x = 1 :=
      D.unique ⟨hx,hx⟩ (Eventually.of_forall fun _ _ => mul_one _)
    rw [hh, mul_one]
  coordChange_comp := by
    intro i j k x hx v
    rw [mul_assoc, D.jump_comp hx]
  continuousOn_coordChange := by
    intro i j x hx
    have h : Continuous (fun y : B × G => y.2 * D.jump i j x.1) :=
      (continuous_of_discreteTopology (f := fun v : G => v * D.jump i j x.1)).comp continuous_snd
    apply ContinuousAt.continuousWithinAt
    apply h.continuousAt.congr
    filter_upwards [continuous_fst.continuousAt.eventually (D.jump_local hx.1)] with y hy
    exact congrArg (y.2 * ·) hy.symm

theorem different {i j : J} {x y : B} (hx : x ∈ D.chart i ∩ D.chart j)
    (hy : y ∈ D.chart i ∩ D.chart j) (ox : x ∈ D.off) (oy : y ∈ D.off)
    (hd : (D.label i x)⁻¹ * D.label j x ≠ (D.label i y)⁻¹ * D.label j y) (v : G) :
    D.core.coordChange i j x v ≠ D.core.coordChange i j y v := by
  change v * D.jump i j x ≠ v * D.jump i j y
  rw [D.on_off hx ox, D.on_off hy oy]
  exact detectRegular hd v

end Labels

end Walls

theorem Detects.mono {X B J F : Type} [TopologicalSpace X] [TopologicalSpace B]
    [TopologicalSpace F] {D : FiberBundleCore J B F} {f : X → B}
    {S T : Set X} (h : Detects D f S) (hst : S ⊆ T) : Detects D f T := by
  obtain ⟨i,j,P,Q,x,y,hp,hq,hx,hy,ps,qs,pi,qj,hd⟩ := h
  exact ⟨i,j,P,Q,x,y,hp,hq,hx,hy,ps.trans hst,qs.trans hst,pi,qj,hd⟩

open Square in
theorem escapes {L : Set W} (hL : IsCompact L) :
    ∃ n, L ⊆ (Subtype.val ⁻¹' stage g torus n : Set W) := by
  have hk := hL.image (continuous_subtype_val (p := fun x => x ∈ W))
  have hsub : Subtype.val '' L ⊆ W := by rintro _ ⟨x,_,rfl⟩; exact x.property
  obtain ⟨n,h⟩ := hk.elim_directed_cover _ (stageOpen g torusOpen) hsub
    (stageMono nested).directed_le
  exact ⟨n, fun x hx => h ⟨x,hx,rfl⟩⟩

open Square in
theorem ofLabels {B J G : Type} [TopologicalSpace B] [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (D : Labels J B G) (K : Set W) (hk : IsCompact K)
    (f : W → B) (hf : ContinuousOn f Kᶜ)
    (hh : ∀ n : ℕ, ∃ (i j : J) (P Q : Set W) (x y : W),
      IsPreconnected P ∧ IsPreconnected Q ∧ x ∈ P ∩ Q ∧ y ∈ P ∩ Q ∧
      (∀ w ∈ P ∪ Q, (w : E) ∉ stage g torus n) ∧
      MapsTo f P (D.chart i) ∧ MapsTo f Q (D.chart j) ∧
      f x ∈ D.off ∧ f y ∈ D.off ∧
      (D.label i (f x))⁻¹ * D.label j (f x) ≠ (D.label i (f y))⁻¹ * D.label j (f y)) :
    Certificate W := by
  refine ⟨B, J, G, inferInstance, inferInstance, inferInstance, inferInstance,
    D.core, K, f, hk, hf, ?_⟩
  intro L hL
  obtain ⟨n,hn⟩ := escapes hL
  obtain ⟨i,j,P,Q,x,y,hp,hq,hx,hy,hs,pi,qj,ox,oy,hd⟩ := hh n
  exact ⟨i,j,P,Q,x,y,hp,hq,hx,hy,fun w hw hl => hs w (Or.inl hw) (hn hl),
    fun w hw hl => hs w (Or.inr hw) (hn hl),pi,qj,
    D.different ⟨pi hx.1,qj hx.2⟩ ⟨pi hy.1,qj hy.2⟩ ox oy hd⟩

end Infinity

namespace Infinity

open Square

namespace Periodic

open Square

def Outside := W \ torus

structure Pattern (J G : Type) [Group G] where
  chart : J → Set E
  opened : ∀ i, IsOpen (chart i)
  cover : ∀ x, x ∉ torus → g x ∈ torus → ∃ i, x ∈ chart i
  into : ∀ i, MapsTo g (chart i) torus
  avoids : ∀ i, ∀ x ∈ torus, g x ∉ chart i
  label : J → E → G
  transfer : E → G
  localMatch : ∀ i j, ∀ x ∈ chart i ∩ chart j, ∃ a : G,
    ∀ᶠ y in 𝓝 x, label i y * a = label j y
  seamMatch : ∀ i j, ∀ x ∈ chart i, g x ∈ chart j → ∃ a : G,
    ∀ᶠ y in 𝓝 x, label i y * a = transfer y * label j (g y)
  crossing : ∃ (i j : J) (P Q : Set E) (x y : E),
    IsPreconnected P ∧ IsPreconnected Q ∧ x ∈ P ∩ Q ∧ y ∈ P ∩ Q ∧
    P ⊆ chart i ∧ Q ⊆ chart j ∧ (∀ z ∈ P ∪ Q, z ∉ torus) ∧
    (label i x)⁻¹ * label j x ≠ (label i y)⁻¹ * label j y

namespace Pattern

variable {J G : Type} [Group G] (D : Pattern J G)

def frame : ℕ → E → G
  | 0, _ => 1
  | n+1, x => frame n x * D.transfer (power g n x)

def reg (a : ℕ × J) (x : E) := D.frame a.1 x * D.label a.2 (power g a.1 x)

theorem reg_ratio (n : ℕ) (i j : J) (x : E) :
    (D.reg (n,i) x)⁻¹ * D.reg (n,j) x =
      (D.label i (power g n x))⁻¹ * D.label j (power g n x) := by
  simp only [reg, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

theorem nextPower (n : ℕ) (x : E) : power g (n+1) x = g (power g n x) := rfl

set_option maxHeartbeats 1000000 in
theorem forward {n m : ℕ} {i j : J} {x : E} (hle : n ≤ m)
    (hi : power g n x ∈ D.chart i) (hj : power g m x ∈ D.chart j) :
    ∃ a : G, ∀ᶠ y in 𝓝 x, D.reg (n,i) y * a = D.reg (m,j) y := by
  rcases hle.eq_or_lt with rfl | hlt
  · obtain ⟨a,ha⟩ := D.localMatch i j _ ⟨hi,hj⟩
    refine ⟨a, ?_⟩
    filter_upwards [((power g n).continuous.continuousAt (x := x)).eventually ha] with y hy
    change D.label i (power g n y) * a = D.label j (power g n y) at hy
    simp only [reg, mul_assoc, hy]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have hnm : n = m := by
    by_contra h
    have hx : x ∈ stage g torus (n+1) := by
      rw [stage, mem_preimage, nextPower]
      exact D.into i hi
    have hx' : x ∈ stage g torus m := stageMono nested (show n+1 ≤ m by omega) hx
    rw [nextPower] at hj
    exact D.avoids j (power g m x) hx' hj
  subst m
  rw [nextPower] at hj
  obtain ⟨a,ha⟩ := D.seamMatch i j _ hi hj
  refine ⟨a, ?_⟩
  filter_upwards [((power g n).continuous.continuousAt (x := x)).eventually ha] with y hy
  change D.label i (power g n y) * a = D.transfer (power g n y) * D.label j (g (power g n y)) at hy
  change D.frame n y * D.label i (power g n y) * a =
    D.frame n y * D.transfer (power g n y) * D.label j (g (power g n y))
  rw [mul_assoc,hy,mul_assoc]

def proj (n : ℕ) (x : Outside) := power g n x

set_option maxHeartbeats 2500000 in
def charts : Labels (ℕ × J) Outside G where
  off := univ
  dense := dense_univ
  chart a := proj a.1 ⁻¹' D.chart a.2
  opened a := (D.opened _).preimage ((power g a.1).continuous.comp continuous_subtype_val)
  cover x := by
    classical
    have hx : ∃ n, (x : E) ∈ stage g torus n := mem_iUnion.mp x.property.1
    have h0 : Nat.find hx ≠ 0 := by
      intro h
      have ha := Nat.find_spec hx
      rw [h] at ha
      exact x.property.2 ha
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have h := Nat.find_spec hx
    rw [hn] at h
    obtain ⟨i,hi⟩ := D.cover (power g n x) (Nat.find_min hx (by omega : n < Nat.find hx)) h
    exact ⟨(n,i),hi⟩
  label a x := D.reg a x
  matchAt := by
    rintro ⟨n,i⟩ ⟨m,j⟩ x ⟨hi,hj⟩
    have hc : ContinuousAt (fun y : Outside => (y : E)) x := continuous_subtype_val.continuousAt
    rcases le_total n m with h | h
    · obtain ⟨a,ha⟩ := D.forward (i := i) (j := j) (x := x) h hi hj
      exact ⟨a, (hc.eventually ha).mono fun _ hy _ => hy⟩
    · obtain ⟨a,ha⟩ := D.forward (i := j) (j := i) (x := x) h hj hi
      refine ⟨a⁻¹, (hc.eventually ha).mono fun y hy _ => ?_⟩
      exact (eq_mul_inv_iff_mul_eq.mpr hy).symm

def copy (n : ℕ) (P : Set E) : Set W := (Subtype.val : W → E) ⁻¹' ((power g n).symm '' P)

theorem copied {n : ℕ} {P : Set E} {x : W} :
    x ∈ copy n P ↔ power g n x ∈ P := by
  change (x : E) ∈ (power g n).symm '' P ↔ _
  rw [Homeomorph.image_symm]
  exact Iff.rfl

theorem copy_connected (n : ℕ) {P : Set E} (hc : IsPreconnected P)
    (hh : ∀ x ∈ P, g x ∈ torus) : IsPreconnected (copy n P) := by
  have sub : (power g n).symm '' P ⊆ W := by
    rintro _ ⟨x,hx,rfl⟩
    refine mem_iUnion.mpr ⟨n+1, ?_⟩
    change g (power g n ((power g n).symm x)) ∈ torus
    rw [Homeomorph.apply_symm_apply]
    exact hh x hx
  change IsPreconnected ((Subtype.val : W → E) ⁻¹' ((power g n).symm '' P))
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image,
    Subtype.image_preimage_val, inter_eq_right.mpr sub]
  exact hc.image _ (power g n).symm.continuous.continuousOn

theorem copy_out {n : ℕ} {x : W} (hx : power g n x ∉ torus) : (x : E) ∈ Outside :=
  ⟨x.property, fun h => hx (stageMono nested (Nat.zero_le n)
    (show (x : E) ∈ stage g torus 0 from h))⟩

set_option maxHeartbeats 1200000 in
theorem certificate [TopologicalSpace G] [DiscreteTopology G]
    (D : Pattern J G) : Certificate W := by
  classical
  obtain ⟨i,j,P,Q,x,y,hp,hq,hx,hy,pi,qj,ho,hd⟩ := D.crossing
  have hs : x ∈ Outside :=
    ⟨mem_iUnion.mpr ⟨1, D.into i (pi hx.1)⟩, ho x (Or.inl hx.1)⟩
  let f : W → Outside := fun z => if h : (z : E) ∈ Outside then ⟨z,h⟩ else ⟨x,hs⟩
  have fe {n : ℕ} {z : W} (hz : power g n z ∉ torus) : (f z : E) = z := by
    simp [f,copy_out hz]
  have hf : ContinuousOn f coreBlockᶜ := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    apply continuous_subtype_val.continuousOn.congr
    intro z hz
    apply fe (n := 0) (z := z)
    change (z : E) ∉ torus
    exact fun ht => hz ⟨ht.1.le,ht.2.1.le,ht.2.2.le⟩
  refine ofLabels D.charts coreBlock coreBlock_compact f hf ?_
  intro n
  have hP : ∀ a ∈ P, g a ∈ torus := fun _ ha => D.into i (pi ha)
  have hQ : ∀ a ∈ Q, g a ∈ torus := fun _ ha => D.into j (qj ha)
  have lift (a : E) (ha : a ∈ P ∩ Q) :
      ∃ b : W, b ∈ copy n P ∩ copy n Q ∧ power g n (f b) = a := by
    have hb : (power g n).symm a ∈ W := by
      refine mem_iUnion.mpr ⟨n+1, ?_⟩
      rw [stage, mem_preimage, nextPower, Homeomorph.apply_symm_apply]
      exact hP a ha.1
    let b : W := ⟨_,hb⟩
    have h : power g n b = a := (power g n).apply_symm_apply a
    refine ⟨b, ⟨copied.mpr (by rw [h]; exact ha.1), copied.mpr (by rw [h]; exact ha.2)⟩, ?_⟩
    rw [fe (n := n) (z := b) (by rw [h]; exact ho a (Or.inl ha.1)), h]
  obtain ⟨u,hu,eu⟩ := lift x hx
  obtain ⟨v,hv,ev⟩ := lift y hy
  have far : ∀ z ∈ copy n P ∪ copy n Q, (z : E) ∉ stage g torus n := by
    intro z hz
    exact ho (power g n z) (hz.imp (fun h => copied.mp h) (fun h => copied.mp h))
  refine ⟨(n,i),(n,j),copy n P,copy n Q,u,v,copy_connected n hp hP,
    copy_connected n hq hQ,hu,hv,far,?_,?_,mem_univ _,mem_univ _,?_⟩
  · intro z hz
    change power g n (f z) ∈ D.chart i
    rw [fe (n := n) (far z (Or.inl hz))]
    exact pi (copied.mp hz)
  · intro z hz
    change power g n (f z) ∈ D.chart j
    rw [fe (n := n) (far z (Or.inr hz))]
    exact qj (copied.mp hz)
  · change (D.reg (n,i) (f u))⁻¹ * D.reg (n,j) (f u) ≠
      (D.reg (n,i) (f v))⁻¹ * D.reg (n,j) (f v)
    rw [reg_ratio,reg_ratio,eu,ev]
    exact hd

end Pattern

namespace Cuts

open Diagram Square

abbrev A := arc0
abbrev B := arc8
abbrev T := arc5⁻¹
abbrev P := arc1
abbrev Q := arc2

def C : Perm where
  toFun := ![0, 2, 5, 4, 1, 3]
  invFun := ![0, 4, 1, 5, 3, 2]
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

theorem circuit : A * B⁻¹ * A⁻¹ * B = P := by apply Equiv.ext; decide
theorem lower : A * Q = P * A := by apply Equiv.ext; decide
theorem positive : B * P = P * T := by apply Equiv.ext; decide
theorem negative : B * Q = Q * T := by apply Equiv.ext; decide
theorem rim : A * T = B := by apply Equiv.ext; decide
theorem side : Q * T = P := by apply Equiv.ext; decide
theorem reindex : C * T = A * C := by apply Equiv.ext; decide
theorem nontrivial : A ≠ 1 := by
  intro h
  have he : (1 : Fin 6) = 0 := congrArg (fun u : Perm => u 0) h
  exact one_ne_zero he

end Cuts

namespace Cuts

open Diagram Square

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The local transport from x to y is F x y. -/
def Flat (F : X → X → Perm) (x : X) : Prop :=
  ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, F x z = F y z * F x y

def TrivialAt (F : X → X → Perm) (x : X) : Prop :=
  ∀ᶠ y in 𝓝 x, F x y = 1

def step (a : Perm) (p : X → Prop) [DecidablePred p] (x : X) : Perm :=
  if p x then a else 1

def diff (f : X → Perm) (x y : X) := f y * (f x)⁻¹

theorem flat_diff (f : X → Perm) (x : X) : Flat (diff f) x := by
  unfold Flat diff
  exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => by group

theorem Flat.congr {F H : X → X → Perm} {x : X} (h : Flat F x)
    (he : ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, H y z = F y z) : Flat H x := by
  filter_upwards [h,he,he.self_of_nhds,eventually_eventually_nhds.mpr he.self_of_nhds]
    with y hy ey e ey'
  filter_upwards [hy,ey,ey'] with z hz ez ez'
  rw [ez,ez',e,hz]

theorem Flat.pull {F : Y → Y → Perm} {u : X → Y} {x : X} (h : Flat F (u x))
    (hu : Continuous u) : Flat (fun a b => F (u a) (u b)) x := by
  filter_upwards [(hu.continuousAt (x := x)).eventually h] with y hy
  exact (hu.continuousAt (x := y)).eventually hy

/-- A cut is active on the positive side of b. Its only possible singularities
are the common zeroes of b and the wall equation d. -/
def cut (a : Perm) (b d : X → ℝ) (x y : X) : Perm :=
  if 0 < b x then diff (step a (fun w => 0 < d w)) x y else 1

theorem cut_off {a : Perm} {b d : X → ℝ} (hd : Continuous d)
    {x : X} (hx : b x ≤ 0 ∨ d x ≠ 0) : TrivialAt (cut a b d) x := by
  rcases hx with hx|hx
  · exact Eventually.of_forall fun y => if_neg (not_lt.mpr hx)
  rcases hx.lt_or_gt with h|h
  · filter_upwards [hd.continuousAt.eventually (gt_mem_nhds h)] with y hy
    simp [cut,diff,step,not_lt.mpr h.le,not_lt.mpr (show d y < 0 from hy).le]
  · filter_upwards [hd.continuousAt.eventually (lt_mem_nhds h)] with y hy
    simp [cut,diff,step,h,show 0 < d y from hy]

theorem cut_quiet {a : Perm} {b d : X → ℝ} (hb : Continuous b) (hd : Continuous d)
    {x : X} (hx : b x < 0 ∨ d x ≠ 0) :
    ∀ᶠ y in 𝓝 x, TrivialAt (cut a b d) y := by
  rcases hx with h|h
  · filter_upwards [hb.continuousAt.eventually (gt_mem_nhds h)] with y hy
    exact cut_off hd (.inl (show b y < 0 from hy).le)
  · filter_upwards [hd.continuousAt.eventually (isClosed_singleton.isOpen_compl.mem_nhds (show d x ∈ ({0} : Set ℝ)ᶜ from h))] with y hy
    exact cut_off hd (.inr hy)

theorem cut_flat {a : Perm} {b d : X → ℝ} (hb : Continuous b) (hd : Continuous d)
    {x : X} (hx : b x ≠ 0 ∨ d x ≠ 0) : Flat (cut a b d) x := by
  by_cases h : 0 < b x
  · apply (flat_diff (step a (fun w => 0 < d w)) x).congr
    filter_upwards [hb.continuousAt.eventually (lt_mem_nhds h)] with y hy
    exact Eventually.of_forall fun _ => if_pos hy
  have hh : b x < 0 ∨ d x ≠ 0 := hx.imp_left fun e => lt_of_le_of_ne (not_lt.mp h) e
  apply (flat_diff (fun _ => 1) x).congr
  filter_upwards [cut_quiet (a := a) hb hd hh] with y hy
  filter_upwards [hy] with z hz
  simp [diff,hz]

theorem pair_flat {F H : X → X → Perm} {x : X} (hf : Flat F x) (hh : Flat H x)
    (he : (∀ᶠ y in 𝓝 x, TrivialAt F y) ∨ (∀ᶠ y in 𝓝 x, TrivialAt H y)) :
    Flat (fun a b => F a b * H a b) x := by
  rcases he with h|h
  · apply hh.congr
    filter_upwards [h] with y hy
    filter_upwards [hy] with z hz
    rw [hz,one_mul]
  · apply hf.congr
    filter_upwards [h] with y hy
    filter_upwards [hy] with z hz
    rw [hz,mul_one]


/-- Coordinates before the vertical stretch and horizontal shear. The axis
and the two sides of the clasp are separated by the two cuts below. -/
def axis (w : Space) := (g4 (g3 w)).1.1
def across (w : Space) := w.1.2
def left (w : Space) := 2 - w.1.1
def disk (w : Space) := 2 - max |w.2 * 25/3| |w.1.2 * 25/2|

theorem axis_cont : Continuous axis := (g4.continuous.comp g3.continuous).fst.fst
theorem across_cont : Continuous across := by unfold across; fun_prop
theorem left_cont : Continuous left := by unfold left; fun_prop
theorem disk_cont : Continuous disk := by unfold disk; fun_prop

def halfFrame (b : Perm) (u v : Space) :=
  cut A axis across u v * cut b left disk u v

theorem separate (w : Space) :
    (axis w < 0 ∨ across w ≠ 0) ∨ (left w < 0 ∨ disk w ≠ 0) := by
  by_cases hy : across w = 0
  · by_cases hd : disk w = 0
    · by_cases hx : left w < 0
      · exact .inr (.inl hx)
      left
      left
      change w.1.2 = 0 at hy
      unfold disk at hd
      rw [hy,zero_mul,zero_div,abs_zero,max_eq_left (abs_nonneg _),abs_div,abs_mul,
        abs_of_pos (by norm_num : (0:ℝ)<25),abs_of_pos (by norm_num : (0:ℝ)<3)] at hd
      change w.1.1 + shear (w.1.2 * factor w.1.1 w.2) w.2 < 0
      rw [hy,zero_mul,shear_eq (by norm_num) (by linarith),clamp_one (by linarith)]
      unfold left at hx
      linarith
    exact .inr (.inr hd)
  exact .inl (.inr hy)

theorem half_flat {w : Space} (b : Perm)
    (ha : axis w ≠ 0 ∨ across w ≠ 0) (hk : left w ≠ 0 ∨ disk w ≠ 0) :
    Flat (halfFrame b) w := by
  refine pair_flat (cut_flat axis_cont across_cont ha) (cut_flat left_cont disk_cont hk) ?_
  exact (separate w).imp (cut_quiet axis_cont across_cont) (cut_quiet left_cont disk_cont)

def Models (F : X → X → Perm) (l : X → Perm) (x : X) : Prop :=
  ∀ᶠ y in 𝓝 x, F x y = diff l x y

def region (F : X → X → Perm) (l : X → Perm) := interior {x | Models F l x}

theorem Flat.model {F : X → X → Perm} {x : X} (h : Flat F x) :
    x ∈ region F (F x) := by
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [h] with y hy
  filter_upwards [hy] with z hz
  rw [diff,hz,mul_inv_cancel_right]

theorem region_model {F : X → X → Perm} {l : X → Perm} {x : X}
    (h : x ∈ region F l) : Models F l x :=
  interior_subset (s := {z | Models F l z}) h

theorem Models.matching {F : X → X → Perm} {l k : X → Perm} {x : X}
    (hl : Models F l x) (hk : Models F k x) :
    ∃ a : Perm, ∀ᶠ y in 𝓝 x, l y * a = k y := by
  refine ⟨(l x)⁻¹ * k x, ?_⟩
  filter_upwards [hl,hk] with y hy he
  rw [← mul_assoc,← show F x y = l y * (l x)⁻¹ from hy,he,diff,mul_assoc,inv_mul_cancel,mul_one]

def Align (F : X → X → Perm) (H : Y → Y → Perm) (f : X → Y) (t : X → Perm) (x : X) :=
  ∀ᶠ y in 𝓝 x, F x y * t x = t y * H (f x) (f y)

theorem Align.models {F : X → X → Perm} {H : Y → Y → Perm}
    {f : X → Y} {t : X → Perm} {x : X} {k : Y → Perm}
    (h : Align F H f t x) (hf : Continuous f) (hk : Models H k (f x)) :
    Models F (fun y => t y * k (f y)) x := by
  filter_upwards [h,(hf.continuousAt (x := x)).eventually hk] with y hy he
  rw [eq_mul_inv_iff_mul_eq.mpr hy,he,diff,diff]
  group


structure Shell where
  domain : Set E
  opened : IsOpen domain
  cover : ∀ x, x ∉ torus → g x ∈ torus → x ∈ domain
  into : MapsTo g domain torus
  avoids : ∀ x ∈ torus, g x ∉ domain
  F : E → E → Perm
  flat : ∀ x ∈ domain, Flat F x
  t : E → Perm
  seam : ∀ x ∈ domain, g x ∈ domain → Align F F g t x
  test : ∃ (i j : E → Perm) (U V : Set E) (x y : E),
    IsPreconnected U ∧ IsPreconnected V ∧ x ∈ U ∩ V ∧ y ∈ U ∩ V ∧
    U ⊆ domain ∩ region F i ∧ V ⊆ domain ∩ region F j ∧
    (∀ z ∈ U ∪ V, z ∉ torus) ∧ (i x)⁻¹ * j x ≠ (i y)⁻¹ * j y

def Shell.pattern (D : Shell) : Pattern (E → Perm) Perm where
  chart l := D.domain ∩ region D.F l
  opened _ := D.opened.inter isOpen_interior
  cover x hx hg := by
    have h := D.cover x hx hg
    exact ⟨D.F x,h,(D.flat x h).model⟩
  into _ _ h := D.into h.1
  avoids _ x hx h := D.avoids x hx h.1
  label := id
  transfer := D.t
  localMatch _ _ _ h := (region_model h.1.2).matching (region_model h.2.2)
  seamMatch _ _ x h k := (region_model h.2).matching
    ((D.seam x h.1 k.1).models g.continuous (region_model k.2))
  crossing := D.test


def join (F H : X → X → Perm) (t : X → Perm) (s : X → ℝ) (x y : X) :=
  if s x ≤ 0 then
    if s y ≤ 0 then F x y else (t y)⁻¹ * F x y
  else if s y ≤ 0 then t y * H x y else H x y

theorem join_flat {F H : X → X → Perm} {t : X → Perm} {s : X → ℝ} {x : X}
    (hs : Continuous s) (hf : s x ≤ 0 → Flat F x) (hh : 0 ≤ s x → Flat H x)
    (ha : s x = 0 → ∀ᶠ y in 𝓝 x, Align F H id t y) :
    Flat (join F H t s) x := by
  rcases lt_trichotomy (s x) 0 with h|h|h
  · apply (hf h.le).congr
    have e : ∀ᶠ y in 𝓝 x, s y < 0 := hs.continuousAt.eventually (gt_mem_nhds h)
    filter_upwards [e,eventually_eventually_nhds.mpr e] with y hy ey
    filter_upwards [ey] with z hz
    rw [join,if_pos hy.le,if_pos hz.le]
  · filter_upwards [hf h.le,ha h] with y hy ey
    filter_upwards [hy,ey] with z hz ez
    simp only [id_eq] at ez
    by_cases sy : s y ≤ 0
    · simp only [join,if_pos h.le,if_pos sy,hz]
      by_cases sz : s z ≤ 0 <;> simp [sz,mul_assoc]
    · have hzy : t z * H y z = F y z * t y := ez.symm
      have hzz : H y z = (t z)⁻¹ * (F y z * t y) := by rw [← hzy,inv_mul_cancel_left]
      simp only [join,if_pos h.le,if_neg sy,hz]
      by_cases sz : s z ≤ 0 <;> simp only [sz,ite_true,ite_false,hzz] <;> group
  · apply (hh h.le).congr
    have e : ∀ᶠ y in 𝓝 x, 0 < s y := hs.continuousAt.eventually (lt_mem_nhds h)
    filter_upwards [e,eventually_eventually_nhds.mpr e] with y hy ey
    filter_upwards [ey] with z hz
    rw [join,if_neg hy.not_ge,if_neg hz.not_ge]

def ray (p q : Plane) := cut P Prod.fst Prod.snd p q

def sector (p : Plane) := if 0 < p.2 then P else (1 : Perm)
def carry (p q : Plane) := if 0 < p.1 + q.1 then diff sector p q else 1


def Same (x y : ℝ) := 0 < x ∧ 0 < y ∨ x < 0 ∧ y < 0

def Nearby (p q : Plane) :=
  (p.1 + q.1 = 0 → Same p.2 q.2) ∧ (p.2 + q.2 = 0 → Same p.1 q.1)

theorem nearby_partial {u : ℝ} (hu : |u| ≤ 1) {p : Plane} (hp : 0 < rad p) :
    Nearby p (partialTurn u p) := by
  let r := rad p
  have hs : |u*r| ≤ r := by
    rw [abs_mul,abs_of_pos hp]
    exact mul_le_of_le_one_left hp.le hu
  change Nearby p (shift r (u*r) p)
  refine all_sides (fun q => Nearby q (shift r (u*r) q)) ?_ ?_ p rfl
  · intro y hy
    rw [right hs hy]
    change 0 < r at hp
    rw [abs_le] at hy hs
    simp only [Nearby,Same,min_def]
    split_ifs <;> constructor <;> intro h <;> left <;> constructor <;> linarith
  · intro q h
    rw [turn_shift]
    simp only [Nearby,turn] at *
    refine ⟨fun e => h.2 (by linarith), fun e => ?_⟩
    rcases h.1 e with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact .inr ⟨neg_neg_of_pos h₁,neg_neg_of_pos h₂⟩
    · exact .inl ⟨neg_pos.mpr h₁,neg_pos.mpr h₂⟩

theorem ray_adjust {p : Plane} {s : ℝ} (h : p.2 = 0 → (0 < p.1 ↔ 0 < s)) :
    ∀ᶠ q in 𝓝 p, ray p q = if 0 < s then diff sector p q else 1 := by
  by_cases e : p.2 = 0
  · exact Eventually.of_forall fun q => by
      change (if 0 < p.1 then diff sector p q else 1) = _
      simp only [h e]
  have he : ∀ᶠ q in 𝓝 p, sector q = sector p := by
    rcases lt_or_gt_of_ne e with hp|hp
    · filter_upwards [continuous_snd.continuousAt.eventually (gt_mem_nhds hp)] with q hq
      rw [sector,sector,if_neg hp.not_gt,if_neg (show q.2 < 0 from hq).not_gt]
    · filter_upwards [continuous_snd.continuousAt.eventually (lt_mem_nhds hp)] with q hq
      rw [sector,sector,if_pos hp,if_pos hq]
  filter_upwards [he] with q hq
  change (if 0 < p.1 then diff sector p q else 1) = _
  simp [diff,hq]

theorem ray_sign {p q : Plane} (hr : rad p = rad q) (hn : p.1 + q.1 = 0 → Same p.2 q.2)
    (h : p.2 = 0) : 0 < p.1 ↔ 0 < p.1 + q.1 := by
  have hx : |q.1| ≤ rad q := le_max_left _ _
  rw [← hr,rad,h,abs_zero,max_eq_left (abs_nonneg _),abs_le] at hx
  have hh : p.1 + q.1 ≠ 0 := by
    intro he
    rcases hn he with v|v <;> linarith [v.1]
  rcases le_total 0 p.1 with hp|hp
  · rw [abs_of_nonneg hp] at hx
    constructor
    · intro _; exact lt_of_le_of_ne (by linarith) (Ne.symm hh)
    · intro; linarith
  · rw [abs_of_nonpos hp] at hx
    constructor <;> intro <;> linarith

theorem carry_local {p q : Plane} (hr : rad p = rad q) (hn : Nearby p q) :
    ∀ᶠ z in 𝓝 (p,q), ray q z.2 * carry p q = carry z.1 z.2 * ray p z.1 := by
  have hq : q.2 = 0 → (0 < q.1 ↔ 0 < p.1 + q.1) := by
    rw [add_comm]
    refine ray_sign hr.symm ?_
    intro h
    rcases hn.1 (by linarith) with v | v
    · exact .inl v.symm
    · exact .inr v.symm
  have hc : Continuous (fun z : Plane × Plane => z.1.1 + z.2.1) := by fun_prop
  have hp := ray_adjust (ray_sign hr hn.1)
  have e : ∀ᶠ z in 𝓝 (p,q), carry z.1 z.2 =
      if 0 < p.1+q.1 then diff sector z.1 z.2 else 1 := by
    rcases lt_trichotomy (p.1+q.1) 0 with h|h|h
    · filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with z hz
      rw [carry,if_neg h.not_gt,if_neg (show z.1.1+z.2.1 < 0 from hz).not_gt]
    · simp only [if_neg (show ¬ 0 < p.1 + q.1 by linarith)]
      have hf : Continuous (fun z : Plane × Plane => z.1.2) := by fun_prop
      have hg : Continuous (fun z : Plane × Plane => z.2.2) := by fun_prop
      rcases hn.1 h with ⟨a,b⟩|⟨a,b⟩
      · filter_upwards [hf.continuousAt.eventually (lt_mem_nhds a),
          hg.continuousAt.eventually (lt_mem_nhds b)] with z hz hw
        simp [carry,diff,sector,show 0 < z.1.2 from hz,show 0 < z.2.2 from hw]
      · filter_upwards [hf.continuousAt.eventually (gt_mem_nhds a),
          hg.continuousAt.eventually (gt_mem_nhds b)] with z hz hw
        simp [carry,diff,sector,(show z.1.2 < 0 from hz).not_gt,(show z.2.2 < 0 from hw).not_gt]
    · filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h)] with z hz
      rw [carry,if_pos h,if_pos hz]
  filter_upwards [e,continuous_fst.continuousAt.eventually hp,
    continuous_snd.continuousAt.eventually (ray_adjust hq)] with z hz h₁ h₂
  rw [hz,h₁,h₂,carry]
  by_cases h : 0 < p.1+q.1 <;> simp [h,diff,mul_assoc]


theorem carry_turn (p : Plane) :
    carry p (turn p) = if 0 < p.1 ∧ p.2 ≤ 0 then P else 1 := by
  by_cases hx : 0 < p.1
  · by_cases hy : 0 < p.2
    · simp [carry,diff,sector,turn,hx,hy,hy.not_ge]
    · have hs : 0 < p.1 + -p.2 := by linarith
      simp [carry,diff,sector,turn,hx,hy,le_of_not_gt hy,hs]
  by_cases hy : 0 < p.2
  · have hs : ¬ 0 < p.1 + -p.2 := by linarith
    simp [carry,turn,hx,hs]
  simp [carry,diff,sector,turn,hx,hy]

theorem carry_cycle (p : Plane) (hp : 0 < rad p) :
    carry (turn (turn (turn p))) p * carry (turn (turn p)) (turn (turn (turn p))) *
      carry (turn p) (turn (turn p)) * carry p (turn p) = P := by
  have h := carry_turn (turn (turn (turn p)))
  rw [four] at h
  rw [h,carry_turn,carry_turn,carry_turn]
  simp only [turn,neg_neg]
  have hn : p.1 ≠ 0 ∨ p.2 ≠ 0 := by simpa [rad] using hp
  rcases lt_trichotomy p.1 0 with hx|hx|hx <;>
    rcases lt_trichotomy p.2 0 with hy|hy|hy <;>
    simp_all only [neg_pos,neg_nonpos,lt_self_iff_false,le_refl,ite_true,ite_false,true_and,false_and,and_true,one_mul,mul_one] <;>
    first | (simp at hn; done) | (split_ifs <;> first | (simp; done) | linarith)

def spin (a : Space) := twistStep.symm a
def wind1 (a : Space) := carry a.1 (spin a).1
def wind (a : Space) := wind1 (spin (spin (spin a))) * wind1 (spin (spin a)) *
  wind1 (spin a) * wind1 a

theorem spin_cont : Continuous spin := twistStep.symm.continuous

theorem spin_rad (a : Space) : rad (spin a).1 = rad a.1 :=
  (partial_inv (rate_bound (rad a.1) a.2) a.1).1

theorem wind1_local {a : Space} (ha : 0 < rad a.1) :
    ∀ᶠ b in 𝓝 a, ray (spin a).1 (spin b).1 * wind1 a = wind1 b * ray a.1 b.1 := by
  have h : Continuous (fun b : Space => (b.1,(spin b).1)) :=
    continuous_fst.prodMk spin_cont.fst
  exact (h.continuousAt (x := a)).eventually
    (carry_local (spin_rad a).symm (nearby_partial (rate_bound (rad a.1) a.2) ha))

theorem wind_local {a : Space} (ha : 0 < rad a.1) :
    ∀ᶠ b in 𝓝 a, ray (twist.symm a).1 (twist.symm b).1 * wind a = wind b * ray a.1 b.1 := by
  have h1 (b : Space) (hb : 0 < rad b.1) : 0 < rad (spin b).1 := by rwa [spin_rad]
  have e1 := h1 a ha
  have e2 := h1 _ e1
  have e3 := h1 _ e2
  have hc := spin_cont.continuousAt (x := a)
  have hc2 := (spin_cont.comp spin_cont).continuousAt (x := a)
  have hc3 := (spin_cont.comp (spin_cont.comp spin_cont)).continuousAt (x := a)
  filter_upwards [wind1_local ha,hc.eventually (wind1_local e1),
    hc2.eventually (wind1_local e2),hc3.eventually (wind1_local e3)] with b h₀ h₁ h₂ h₃
  change ray (spin (spin (spin (spin a)))).1 (spin (spin (spin (spin b)))).1 * _ = _
  simp only [Function.comp_apply] at h₂ h₃
  unfold wind
  rw [← mul_assoc,← mul_assoc,← mul_assoc,h₃,mul_assoc _ (ray _ _) _,h₂,
    ← mul_assoc,mul_assoc _ (ray _ _) _,h₁,← mul_assoc,mul_assoc _ (ray _ _) _,h₀]
  simp only [mul_assoc]

theorem spin_start (a : Space) (h : 11/20 ≤ rad a.1) : spin a = a := by
  change (partialTurn (twistRate (rad a.1) a.2) a.1,a.2) = a
  rw [twistRate,clamp_zero (show 4 * (11/20-rad a.1) ≤ 0 by linarith)]
  simp [partial_start]

theorem spin_end (a : Space) (h : rad a.1 ≤ 3/10)
    (hl : 1/10 ≤ a.2) (hh : a.2 ≤ 1/2) : spin a = (turn a.1,a.2) := by
  change (partialTurn (twistRate (rad a.1) a.2) a.1,a.2) = _
  rw [twistRate,clamp_one (show 1 ≤ 4 * (11/20-rad a.1) by linarith),
    clamp_one (show 1 ≤ 5 * (a.2 + 1/10) by linarith),
    clamp_one (show 1 ≤ 10/3 * (4/5 - a.2) by linarith)]
  norm_num [partial_end]

theorem wind_inner (a : Space) (hp : 0 < rad a.1) (h : rad a.1 ≤ 3/10)
    (hl : 1/10 ≤ a.2) (hh : a.2 ≤ 1/2) : wind a = P := by
  have e : ∀ p : Plane, rad p = rad a.1 → spin (p,a.2) = (turn p,a.2) :=
    fun _ he => spin_end _ (he.le.trans h) hl hh
  unfold wind wind1
  rw [spin_end a h hl hh, e _ (rad_turn _), e _ (by simp only [rad_turn]),
    e _ (by simp only [rad_turn]),four]
  exact carry_cycle _ hp


/-- In the transition slab both cuts can be expressed in terms of a single
ray from the centre of the twist, after changing trivialization. -/
def centre (w : Space) : Plane := (w.1.1 - 2,w.1.2)

def patch (c : Perm) (w : Space) : Perm :=
  (if 0 < left w ∧ 0 < disk w then c else 1) * (if 0 < across w then 1 else A⁻¹ * P)

theorem patch_left (c : Perm) (hc : c = B ∨ c = T) : c * (A⁻¹ * P) = A⁻¹ * c := by
  rcases hc with rfl | rfl <;> apply Equiv.ext <;> decide

theorem patch_eq (c : Perm) (hc : c = B ∨ c = T) {w : Space}
    (hd : 0 < disk w) (hl : 0 < left w) :
    patch c w = step A (fun v : Space => 0 < across v) w * (A⁻¹ * c) := by
  rw [patch,if_pos ⟨hl,hd⟩,step]
  split
  · rw [mul_one,mul_inv_cancel_left]
  · rw [one_mul,patch_left c hc]

theorem patch_right (c : Perm) {w : Space} (hl : left w < 0) :
    patch c w = step A (fun v : Space => 0 < across v) w * (A⁻¹ * P) *
      (sector (centre w))⁻¹ := by
  simp only [patch,hl.not_gt,false_and,ite_false,one_mul,step,sector,centre,across]
  by_cases e : 0 < w.1.2 <;> simp only [e,ite_true,ite_false] <;> group

theorem stable_sign {d : X → ℝ} (hd : Continuous d) {x : X} (h : d x ≠ 0) :
    ∀ᶠ y in 𝓝 x, (0 < d y ↔ 0 < d x) := by
  rcases h.lt_or_gt with h|h
  · filter_upwards [hd.continuousAt.eventually (gt_mem_nhds h)] with y hy
    exact iff_of_false (show d y < 0 from hy).not_gt h.not_gt
  · filter_upwards [hd.continuousAt.eventually (lt_mem_nhds h)] with y hy
    exact iff_of_true hy h

theorem patch_local {c : Perm} (hc : c = B ∨ c = T) {w : Space}
    (hr : 1/5 < rad (centre w)) (ha : 0 < axis w) (hz : |w.2| < 3/25) :
    ∀ᶠ v in 𝓝 w, halfFrame c w v * patch c w = patch c v * ray (centre w) (centre v) := by
  have hy : |across w| < 4/25 → 0 < disk w := by
    unfold across disk
    simp only [abs_div,abs_mul,abs_of_pos (show (0:ℝ)<25 by norm_num),
      abs_of_pos (show (0:ℝ)<3 by norm_num),abs_of_pos (show (0:ℝ)<2 by norm_num)]
    intro h
    rw [sub_pos,max_lt_iff]
    constructor <;> linarith
  have hl : |across w| ≤ 4/25 → left w ≠ 0 := by
    intro h e
    unfold left at e
    change 1/5 < max |w.1.1-2| |w.1.2| at hr
    rw [show w.1.1-2=0 by linarith,abs_zero,max_eq_right (abs_nonneg _)] at hr
    unfold across at h
    linarith
  by_cases h : across w = 0
  · have hd := hy (by rw [h]; norm_num)
    have hk := cut_off (a := c) (b := left) disk_cont (x := w) (Or.inr hd.ne')
    rcases (hl (by rw [h]; norm_num)).lt_or_gt with e|e
    · have he : 0 < (centre w).1 := by change 0 < w.1.1 - 2; unfold left at e; linarith
      filter_upwards [hk,left_cont.continuousAt.eventually (gt_mem_nhds e)] with v hv ev
      rw [halfFrame,hv,mul_one,cut,if_pos ha,patch_right c e,patch_right c ev]
      rw [ray,cut,if_pos he]
      change diff (step A (fun v : Space => 0 < across v)) w v * _ = _ * diff sector (centre w) (centre v)
      unfold diff
      group
    · have he : ¬ 0 < (centre w).1 := by
        change ¬ 0 < w.1.1 - 2
        unfold left at e
        linarith
      filter_upwards [hk,left_cont.continuousAt.eventually (lt_mem_nhds e),
        disk_cont.continuousAt.eventually (lt_mem_nhds hd)] with v hv ev dv
      rw [halfFrame,hv,mul_one,cut,if_pos ha,patch_eq c hc hd e,patch_eq c hc dv ev]
      change _ = _ * (if 0 < (centre w).1 then diff sector (centre w) (centre v) else 1)
      rw [if_neg he,mul_one,diff]
      group
  have ho : ∀ᶠ v in 𝓝 w, ray (centre w) (centre v) = 1 :=
    ((show Continuous centre by unfold centre; fun_prop).continuousAt (x := w)).eventually
      (cut_off (a := P) (b := Prod.fst) (x := centre w) continuous_snd (Or.inr h))
  have hu := cut_off (a := A) (b := axis) across_cont (Or.inr h)
  by_cases e : left w = 0
  · have hh : 4/25 < |across w| := lt_of_not_ge (fun h0 => hl h0 e)
    have hd : disk w < 0 := by
      unfold disk
      apply sub_neg.mpr
      refine lt_of_lt_of_le ?_ (le_max_right _ _)
      rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<25),abs_of_pos (by norm_num : (0:ℝ)<2)]
      unfold across at hh
      linarith
    filter_upwards [ho,hu,stable_sign across_cont h,
      disk_cont.continuousAt.eventually (gt_mem_nhds hd)] with v hv ev sv dv
    rw [halfFrame,hv,ev]
    simp [cut,e,patch,hd.not_gt,(show disk v < 0 from dv).not_gt,sv]
  filter_upwards [ho,hu,stable_sign across_cont h,stable_sign left_cont e] with v hv ev sv lv
  rw [halfFrame,hv,ev,one_mul,mul_one,cut,patch,patch]
  simp only [sv,lv,diff,step]
  by_cases el : 0 < left w
  · simp only [el,true_and,ite_true]
    group
  · simp [el]


def undoTwist := g2.symm
def radius (w : Space) := rad (centre w)
theorem radius_cont : Continuous radius := by unfold radius rad centre; fun_prop
theorem radius_eq (w : Space) : radius (undoTwist w) = radius w := by
  change rad (((twist.symm (translate w)).1.1 + 2 - 2),(twist.symm (translate w)).1.2) = _
  rw [add_sub_cancel_right]
  change rad (spin (spin (spin (spin (translate w))))).1 = _
  rw [spin_rad,spin_rad,spin_rad,spin_rad]
  rfl

theorem centre_eq (w : Space) : centre (undoTwist w) = (twist.symm (translate w)).1 := by
  change (((twist.symm (translate w)).1.1 + 2 - 2),(twist.symm (translate w)).1.2) = _
  rw [add_sub_cancel_right]

theorem undo_small {w : Space} (hr : radius w ≤ 3/10) (hz : 1/10 ≤ w.2)
    (hz' : w.2 ≤ 1/2) : undoTwist w = w := by
  apply g2.injective
  rw [show g2 (undoTwist w) = w from g2.apply_symm_apply w]
  change w = translate.symm (twist (centre w,w.2))
  rw [twist_fixed _ _ hr (hz.trans (le_abs_self _)) (by rw [abs_of_pos (by linarith)]; exact hz')]
  exact (translate.symm_apply_apply w).symm

theorem undo_large {w : Space} (hr : 11/20 ≤ radius w) : undoTwist w = w := by
  change translate.symm (spin (spin (spin (spin (translate w))))) = w
  rw [spin_start (translate w) hr,spin_start (translate w) hr,spin_start (translate w) hr,
    spin_start (translate w) hr,Homeomorph.symm_apply_apply]

def link (w : Space) := patch B (undoTwist w) *
  (if radius w = 0 then P else wind (translate w)) * (patch T w)⁻¹

def insideLink (w : Space) := if 0 < across w then P else Q
def outsideLink (w : Space) := if 0 < left w ∧ 0 < disk w then A else 1

theorem link_small {w : Space} (hr : radius w ≤ 3/10) (hz : 1/10 ≤ w.2)
    (hz' : w.2 ≤ 1/2) : link w = insideLink w := by
  have hw : (if radius w = 0 then P else wind (translate w)) = P := by
    split
    · rfl
    · rename_i h
      exact wind_inner _ (lt_of_le_of_ne (nonneg (centre w)) (Ne.symm h)) hr hz hz'
  rw [link,hw,undo_small hr hz hz',patch,patch,insideLink]
  split_ifs <;> apply Equiv.ext <;> decide

theorem link_large {w : Space} (hr : 11/20 ≤ radius w) : link w = outsideLink w := by
  have hw : wind (translate w) = 1 := by
    simp only [wind,wind1,spin_start (translate w) hr]
    simp [carry,diff]
  rw [link,if_neg (show radius w ≠ 0 by linarith),hw,undo_large hr,patch,patch,outsideLink]
  rw [← rim]
  split_ifs <;> group

theorem axis_near {w : Space} (hr : radius w < 1) (hz : |w.2| < 3/25) :
    0 < axis w := by
  have hx : |w.1.1-2| < 1 := (max_lt_iff.mp hr).1
  rw [abs_lt] at hx
  change 0 < w.1.1 + shear _ w.2
  rw [shear,clamp_zero (show 50/3 * (|w.2|-3/25) ≤ 0 by linarith)]
  simp only [mul_zero,zero_mul,add_zero]
  linarith

def lowerFrame (u v : Space) := halfFrame B (undoTwist u) (undoTwist v)

theorem middle {w : Space} (hl : 1/5 < radius w) (hr : radius w < 1)
    (hz : |w.2| < 3/25) : Align lowerFrame (halfFrame T) id link w := by
  have hlo : 1/5 < radius (undoTwist w) := by rwa [radius_eq]
  have hro : radius (undoTwist w) < 1 := by rwa [radius_eq]
  have hu := patch_local (c := B) (.inl rfl) hlo (axis_near hro hz) hz
  have hv := patch_local (c := T) (.inr rfl) hl (axis_near hr hz) hz
  have hp : 0 < radius w := by linarith
  have hc : Continuous undoTwist := g2.symm.continuous
  filter_upwards [hv,(hc.continuousAt (x := w)).eventually hu,
    (translate.continuous.continuousAt (x := w)).eventually (wind_local (a := translate w) hp),
    radius_cont.continuousAt.eventually (lt_mem_nhds hp)] with v h₁ h₂ h₃ h₄
  change ray (twist.symm (translate w)).1 (twist.symm (translate v)).1 * wind (translate w) =
    wind (translate v) * ray (centre w) (centre v) at h₃
  rw [← centre_eq,← centre_eq] at h₃
  simp only [id_eq,link,if_neg hp.ne',if_neg (show 0 < radius v from h₄).ne',lowerFrame]
  rw [← mul_assoc,← mul_assoc,h₂,mul_assoc _ (ray _ _) _,h₃]
  have e : ray (centre w) (centre v) * (patch T w)⁻¹ = (patch T v)⁻¹ * halfFrame T w v := by
    have hray : (patch T v)⁻¹ * (halfFrame T w v * patch T w) = ray (centre w) (centre v) := by
      rw [h₁,inv_mul_cancel_left]
    rw [← hray]
    group
  simp only [mul_assoc,e]

theorem small_disk {w : Space} (hy : across w = 0) (hz : |w.2| < 3/25) :
    0 < disk w := by
  change w.1.2 = 0 at hy
  rw [disk,hy,zero_mul,zero_div,abs_zero,max_eq_left (abs_nonneg _),sub_pos,abs_div,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<25),abs_of_pos (by norm_num : (0:ℝ)<3)]
  linarith

theorem inside_align {w : Space} (hr : radius w < 3/10)
    (hz : 1/10 < w.2) (hz' : w.2 < 3/25) :
    Align lowerFrame (halfFrame T) id link w := by
  have hw : |w.2| < 3/25 := abs_lt.mpr ⟨by linarith,hz'⟩
  have he : ∀ᶠ v in 𝓝 w, undoTwist v = v ∧ link v = insideLink v := by
    filter_upwards [radius_cont.continuousAt.eventually (gt_mem_nhds hr),
      continuous_snd.continuousAt.eventually (lt_mem_nhds hz),
      continuous_snd.continuousAt.eventually (gt_mem_nhds hz')] with v a b d
    have hv : radius v ≤ 3/10 := (show radius v < 3/10 from a).le
    have hv' : 1/10 ≤ v.2 := (show 1/10 < v.2 from b).le
    have hv'' : v.2 ≤ 1/2 := (show v.2 < 3/25 from d).le.trans (by norm_num)
    exact ⟨undo_small hv hv' hv'',link_small hv hv' hv''⟩
  by_cases h : across w = 0
  · have ea := axis_near (show radius w < 1 by linarith) hw
    have hd := small_disk h hw
    filter_upwards [he,cut_off (a := B) (b := left) disk_cont (Or.inr hd.ne'),
      cut_off (a := T) (b := left) disk_cont (Or.inr hd.ne')] with v ev hv hv'
    simp only [id_eq,lowerFrame,he.self_of_nhds.1,he.self_of_nhds.2,ev.1,ev.2,
      insideLink,halfFrame,hv,hv',mul_one]
    simp only [cut,if_pos ea,diff,step]
    split_ifs <;> apply Equiv.ext <;> decide
  filter_upwards [he,stable_sign across_cont h,cut_off (a := A) (b := axis) across_cont
    (Or.inr h)] with v ev hv e
  simp only [id_eq,lowerFrame,he.self_of_nhds.1,he.self_of_nhds.2,ev.1,ev.2,
    insideLink,halfFrame,e,one_mul,hv]
  simp only [cut,diff,step]
  split_ifs <;> simp only [one_mul,mul_one,inv_one,mul_inv_cancel] <;>
    first | rfl | exact positive | exact negative | (apply Equiv.ext; decide)

theorem outside_align {w : Space} (hr : 11/20 < radius w) (hz : |w.2| < 3/25) :
    Align lowerFrame (halfFrame T) id link w := by
  have he : ∀ᶠ v in 𝓝 w, undoTwist v = v ∧ link v = outsideLink v := by
    filter_upwards [radius_cont.continuousAt.eventually (lt_mem_nhds hr)] with v hv
    exact ⟨undo_large (show 11/20 < radius v from hv).le,link_large (show 11/20 < radius v from hv).le⟩
  by_cases e : left w = 0
  · have hy : 11/20 < |across w| := by
      change 11/20 < max |w.1.1-2| |w.1.2| at hr
      unfold left at e
      rw [show w.1.1-2=0 by linarith,abs_zero,max_eq_right (abs_nonneg _)] at hr
      exact hr
    have hd : disk w < 0 := by
      unfold disk
      apply sub_neg.mpr
      refine lt_of_lt_of_le ?_ (le_max_right _ _)
      rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<25),abs_of_pos (by norm_num : (0:ℝ)<2)]
      unfold across at hy
      linarith
    filter_upwards [he,disk_cont.continuousAt.eventually (gt_mem_nhds hd)] with v ev dv
    simp [lowerFrame,he.self_of_nhds.1,he.self_of_nhds.2,ev.1,ev.2,outsideLink,
      halfFrame,cut,e,(show disk v < 0 from dv).not_gt]
  by_cases h : across w = 0
  · have hd := small_disk h hz
    filter_upwards [he,stable_sign left_cont e,
      disk_cont.continuousAt.eventually (lt_mem_nhds hd)] with v ev lv dv
    simp only [id_eq,lowerFrame,he.self_of_nhds.1,he.self_of_nhds.2,ev.1,ev.2,outsideLink,
      halfFrame,cut,diff,step,lv,hd,show 0 < disk v from dv]
    simp only [and_true,ite_true]
    split_ifs <;> group
  filter_upwards [he,stable_sign left_cont e,cut_off (a := A) (b := axis) across_cont
    (Or.inr h)] with v ev lv hv
  simp only [id_eq,lowerFrame,he.self_of_nhds.1,he.self_of_nhds.2,ev.1,ev.2,outsideLink,
    halfFrame,hv,one_mul,lv]
  simp only [cut,diff,step,← rim]
  by_cases hl : 0 < left w
  · simp only [hl,true_and,ite_true]
    split_ifs <;> group
  · simp [hl]

def slab (w : Space) := w.2 - 11/100
def diagram := join lowerFrame (halfFrame T) link slab

theorem overlap_align {w : Space} (hz : 1/10 < w.2) (hz' : w.2 < 3/25) :
    Align lowerFrame (halfFrame T) id link w := by
  have hw : |w.2| < 3/25 := abs_lt.mpr ⟨by linarith,hz'⟩
  rcases lt_or_ge (radius w) (3/10) with ha|ha
  · exact inside_align ha hz hz'
  rcases lt_or_ge (radius w) 1 with hb|hb
  · exact middle (by linarith) hb hw
  exact outside_align (by linarith) hw

theorem diagram_flat {w : Space} (h : slab w ≤ 0 → Flat lowerFrame w)
    (k : 0 ≤ slab w → Flat (halfFrame T) w) : Flat diagram w := by
  apply join_flat (by unfold slab; fun_prop) h k
  intro he
  unfold slab at he
  have hl : 1/10 < w.2 := by linarith
  have hh : w.2 < 3/25 := by linarith
  filter_upwards [continuous_snd.continuousAt.eventually (lt_mem_nhds hl),
    continuous_snd.continuousAt.eventually (gt_mem_nhds hh)] with v hv hv'
  exact overlap_align hv hv'


def custom := g3.trans g4
def start := g0.trans g1
def scene := start.trans g2

def fringe (p : Space) := rad p.1 < 9/10 ∨ 14/5 < rad p.1 ∨ 3/10 < |p.2|

theorem fringe_open : IsOpen {p | fringe p} := by
  have hr : Continuous (fun p : Space => rad p.1) := by unfold rad; fun_prop
  exact (isOpen_lt hr continuous_const).union ((isOpen_lt continuous_const hr).union
    (isOpen_lt continuous_const continuous_snd.abs))

theorem undo_neg {w : Space} (hz : w.2 ≤ -(1/10)) : undoTwist w = w := by
  have h : spin (translate w) = translate w := by
    change (partialTurn (twistRate (radius w) w.2) (centre w),w.2) = _
    rw [twistRate,clamp_zero (show 5 * (w.2 + 1/10) ≤ 0 by linarith)]
    simp only [zero_mul,mul_zero,zero_sub,partial_start]
    rfl
  change translate.symm (spin (spin (spin (spin (translate w))))) = w
  rw [h,h,h,h,Homeomorph.symm_apply_apply]

theorem disk_start (p : Space) : disk (start p) = 2 - rad (shrink p.1) := by
  change 2 - max |3/25*(shrink p.1).1 * 25/3| |2/25*(shrink p.1).2 * 25/2| = _
  rw [show ∀ a : ℝ, 3/25*a*25/3 = a by intro; ring,
    show ∀ a : ℝ, 2/25*a*25/2 = a by intro; ring]
  rfl

theorem left_start (p : Space) : left (start p) = vertical p.2 := by
  change 2 - (2 - vertical p.2) = _
  ring

theorem rad_shrink_lt (p : Plane) : rad (shrink p) < 2 ↔ rad p < 2 := by
  have hh : radial 2 = 2 := by change phi 2 = _; norm_num [phi]
  rcases le_total (rad p) (7/10) with h | h
  · have hq : scale radial (rad p) = 1 := by
      rw [scale,max_eq_left h,show radial (7/10) = 7/10 by change phi _ = _; norm_num [phi],
        div_self (by norm_num)]
    change rad (stretch radial p) < 2 ↔ _
    simp [stretch,hq]
  have hp : 0 < rad p := by linarith
  have hs : 0 < scale radial (rad p) := by
    rw [scale,max_eq_right h]
    exact div_pos ((show 0 < radial (7/10) by change 0 < phi _; norm_num [phi]).trans_le
      (radial.monotone h)) hp
  have he : rad (shrink p) = radial (rad p) := by
    change max |scale radial (rad p)*p.1| |scale radial (rad p)*p.2| = _
    rw [abs_mul,abs_mul,abs_of_pos hs,← mul_max_of_nonneg _ _ hs.le]
    change scale radial (rad p) * rad p = _
    rw [scale,max_eq_right h,div_mul_cancel₀ _ hp.ne']
  rw [he]
  exact (show radial (rad p) < 2 ↔ rad p < 2 by
    nth_rw 1 [← hh]
    exact radial.lt_iff_lt)

theorem fringe_core {p : Space} (h : fringe p) :
    left (start p) ≠ 0 ∨ disk (start p) ≠ 0 := by
  rw [left_start,disk_start]
  by_contra! e
  have hz : p.2 = 0 := vertical.injective (e.1.trans
    (show vertical 0 = 0 by change psi _ = _; norm_num [psi]).symm)
  have he : rad (shrink p.1) = 2 := by linarith [e.2]
  have hfix : shrink (shrink p.1) = shrink p.1 := by
    change stretch radial (shrink p.1) = shrink p.1
    simp [stretch,scale,he,show radial 2 = 2 by change phi 2 = _; norm_num [phi],
      max_eq_right (by norm_num : (7:ℝ)/10 ≤ 2)]
  have hx := shrink.injective hfix
  rw [hx] at he
  unfold fringe at h
  rw [he,hz] at h
  norm_num at h

theorem axis_regular {w : Space} (hw : 4/5 < rad (custom w).1) :
    axis w ≠ 0 ∨ across w ≠ 0 := by
  by_contra! e
  change 4/5 < max |axis w| |across w * factor w.1.1 w.2| at hw
  rw [e.1,e.2] at hw
  norm_num at hw

set_option maxHeartbeats 1200000 in
theorem flat_scene {p : Space} (hp : fringe p) (hw : 4/5 < rad (ambient p).1) :
    Flat diagram (scene p) := by
  have hk : left (undoTwist (scene p)) ≠ 0 ∨ disk (undoTwist (scene p)) ≠ 0 := by
    have he : undoTwist (scene p) = start p := by
      rw [scene, Homeomorph.trans_apply,undoTwist, Homeomorph.symm_apply_apply]
    rw [he]
    exact fringe_core hp
  have ha := axis_regular (w := scene p) (by change 4/5 < rad (ambient p).1; exact hw)
  apply diagram_flat
  · intro hs
    refine Flat.pull (u := undoTwist) (F := halfFrame B) (half_flat _ ?_ hk) g2.symm.continuous
    rcases le_or_gt (11/20) (radius (scene p)) with h|h
    · rwa [undo_large h]
    rcases le_or_gt (scene p).2 (-(1/10)) with e|e
    · rwa [undo_neg e]
    have hl : radius (undoTwist (scene p)) < 1 := by rw [radius_eq]; linarith
    have hz : |(scene p).2| < 3/25 := by unfold slab at hs; rw [abs_lt]; constructor <;> linarith
    exact .inl (axis_near hl hz).ne'
  · intro hs
    apply half_flat _ ha
    by_contra! e
    have h : max |(scene p).2 * 25/3| |(scene p).1.2 * 25/2| = 2 :=
      (sub_eq_zero.mp e.2).symm
    have ⟨h₁,h₂⟩ := max_le_iff.mp h.le
    rw [abs_le] at h₁ h₂
    have hr : radius (scene p) ≤ 3/10 := by
      have hx : 2 - (scene p).1.1 = 0 := e.1
      simp only [radius,rad,centre,max_le_iff,abs_le]
      constructor <;> constructor <;> linarith
    unfold slab at hs
    rw [undo_small hr (by linarith) (by linarith)] at hk
    exact hk.elim (fun f => f e.1) (fun f => f e.2)


def model (p q : Space) := cut A (fun w => w.1.1) across p q *
  cut A Prod.snd (fun w => 2 - rad w.1) p q

def atInner (p : Space) :=
  if slab (scene p) ≤ 0 then C * P⁻¹ else if 0 < across p then C else A⁻¹ * C

theorem across_start (p : Space) : 0 < across (start p) ↔ 0 < across p := by
  have he : 0 < scale radial (rad p.1) := by
    have hm : 7/10 ≤ max (7/10) (rad p.1) := le_max_left _ _
    exact div_pos ((show 0 < radial (7/10) by change 0 < phi _; norm_num [phi]).trans_le
      (radial.monotone hm)) (by linarith)
  change 0 < 2/25 * (scale radial (rad p.1) * p.1.2) ↔ 0 < p.1.2
  rw [mul_pos_iff_of_pos_left (by norm_num : (0:ℝ)<2/25),mul_pos_iff_of_pos_left he]

theorem left_pos (p : Space) : 0 < left (start p) ↔ 0 < p.2 := by
  rw [left_start]
  nth_rw 1 [← show vertical 0 = 0 by change psi _ = _; norm_num [psi]]
  exact vertical.lt_iff_lt

theorem disk_pos (p : Space) : 0 < disk (start p) ↔ 0 < 2 - rad p.1 := by
  rw [disk_start,sub_pos,sub_pos,rad_shrink_lt]

theorem meridian (c : Perm) (p q : Space) :
    cut c left disk (start p) (start q) =
      cut c Prod.snd (fun w => 2 - rad w.1) p q := by
  simp only [cut,diff,step,left_pos,disk_pos]

def band (p : Space) := 4/5 < rad p.1 ∧ rad p.1 < 16/5 ∧ |p.2| < 3/5

theorem band_open : IsOpen {p | band p} := by
  have h : Continuous (fun p : Space => rad p.1) := by unfold rad; fun_prop
  exact (isOpen_lt continuous_const h).inter
    ((isOpen_lt h continuous_const).inter (isOpen_lt continuous_snd.abs continuous_const))

theorem core_bounds {p : Space} (hp : band p) :
    radius (start p) ≤ 17/100 ∧ |(start p).2| ≤ 1/4 := by
  have ⟨hx,hy⟩ := max_le_iff.mp (shrink_rad hp.1.le hp.2.1.le).2
  have hz := small_z hp.2.2.le
  rw [abs_le] at hx hy hz
  change max |2 - vertical p.2 - 2| |2/25*(shrink p.1).2| ≤ 17/100 ∧
    |3/25*(shrink p.1).1| ≤ 1/4
  simp only [max_le_iff,abs_le]
  constructor
  · constructor <;> constructor <;> linarith
  · constructor <;> linarith

theorem unscene (p : Space) : undoTwist (scene p) = start p := by
  rw [scene,Homeomorph.trans_apply,undoTwist,Homeomorph.symm_apply_apply]

theorem scene_high {p : Space} (hp : band p) (hz : 1/10 ≤ (scene p).2) :
    scene p = start p := by
  have ⟨hr,hw⟩ := core_bounds hp
  change 1/10 ≤ (start p).2 at hz
  change g2 (start p) = start p
  exact g2.toEquiv.eq_symm_apply.mp
    (undo_small (w := start p) (hr.trans (by norm_num)) hz
      ((le_abs_self _).trans (hw.trans (by norm_num)))).symm

theorem quiet_axis {p : Space} (hp : band p) :
    TrivialAt (cut A axis across) (start p) := by
  apply cut_off across_cont
  by_cases h : across (start p) = 0
  · left
    have hy : (shrink p.1).2 = 0 := by
      change 2/25 * (shrink p.1).2 = 0 at h
      linarith
    have hx := (shrink_rad hp.1.le hp.2.1.le).1
    rw [rad,hy,abs_zero,max_eq_left (abs_nonneg _)] at hx
    have h₁ : 9/50 ≤ |(start p).2| := by
      change 9/50 ≤ |3/25*(shrink p.1).1|
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3/25)]
      linarith
    have ⟨hr,hw⟩ := core_bounds hp
    change (start p).1.1 + shear (across (start p) * factor _ _) (start p).2 ≤ 0
    rw [h,zero_mul,shear_eq (by norm_num) hw,clamp_one (by linarith)]
    have h₂ : |(start p).1.1 - 2| ≤ 17/100 := (max_le_iff.mp hr).1
    linarith [abs_le.mp h₂]
  exact .inr h

theorem model_lower {p : Space} (hp : band p) (hs : slab (scene p) ≤ 0) :
    TrivialAt (cut A (fun w : Space => w.1.1) across) p := by
  apply cut_off across_cont
  by_cases e : across p = 0
  · left
    by_contra! h
    have hx := (shrink_rad hp.1.le hp.2.1.le).1
    have he : (shrink p.1).2 = 0 := by
      change scale radial (rad p.1) * across p = 0
      rw [e,mul_zero]
    have hpos : 0 < (shrink p.1).1 := by
      change 0 < scale radial (rad p.1) * p.1.1
      have hm : 7/10 ≤ max (7/10) (rad p.1) := le_max_left _ _
      exact mul_pos (div_pos ((show 0 < radial (7/10) by change 0 < phi _; norm_num [phi]).trans_le
        (radial.monotone hm)) (by linarith)) h
    rw [rad,he,abs_zero,max_eq_left (abs_nonneg _),abs_of_pos hpos] at hx
    change 3/25 * (shrink p.1).1 - 11/100 ≤ 0 at hs
    linarith
  exact .inr e

theorem model_upper {p : Space} (hs : 0 < slab (scene p)) : 0 < p.1.1 := by
  change 0 < 3/25 * (scale radial (rad p.1) * p.1.1) - 11/100 at hs
  have hm : 7/10 ≤ max (7/10) (rad p.1) := le_max_left _ _
  have h : 0 < scale radial (rad p.1) :=
    div_pos ((show 0 < radial (7/10) by change 0 < phi _; norm_num [phi]).trans_le
      (radial.monotone hm)) (by linarith)
  exact (mul_pos_iff_of_pos_left h).mp (by linarith)

theorem inner_link {p : Space} (hp : band p) (hs : 0 < slab (scene p)) :
    C * P⁻¹ * link (scene p) = atInner p := by
  unfold slab at hs
  have he := scene_high hp (by linarith)
  have ⟨hr,hw⟩ := core_bounds hp
  rw [atInner,if_neg (show ¬ slab (scene p) ≤ 0 from not_le.mpr hs)]
  rw [he] at hs ⊢
  rw [link_small (hr.trans (by norm_num)) (by linarith)
    ((le_abs_self _).trans (hw.trans (by norm_num))),insideLink]
  by_cases h : 0 < across p
  · rw [if_pos ((across_start p).mpr h),if_pos h,mul_assoc,inv_mul_cancel,mul_one]
  rw [if_neg (mt (across_start p).mp h),if_neg h]
  apply Equiv.ext
  decide

theorem conjugate_cut (R c : Perm) (he : A * R = R * c) (p q : Space) :
    cut A Prod.snd (fun w => 2 - rad w.1) p q * R = R * cut c left disk (start p) (start q) := by
  rw [meridian,cut,cut]
  by_cases h : 0 < p.2
  · rw [if_pos h,if_pos h,diff,diff,step,step,step,step]
    have hi : A⁻¹ * R = R * c⁻¹ := by
      symm
      apply mul_inv_eq_iff_eq_mul.mpr
      rw [mul_assoc,← he,inv_mul_cancel_left]
    by_cases hp : 0 < 2 - rad p.1 <;> by_cases hq : 0 < 2 - rad q.1 <;>
      simp [hp,hq,he,hi]
  rw [if_neg h,if_neg h,mul_one,one_mul]

theorem inner_align {p : Space} (hp : band p) :
    Align model diagram scene atInner p := by
  have ha := (start.continuous.continuousAt (x := p)).eventually (quiet_axis hp)
  have hb := band_open.mem_nhds (show p ∈ {w | band w} from hp)
  by_cases hs : slab (scene p) ≤ 0
  · have e : A * (C * P⁻¹) = C * P⁻¹ * B := by apply Equiv.ext; decide
    filter_upwards [ha,hb,model_lower hp hs] with q hq hq' hm
    rw [model,hm,one_mul,atInner,if_pos hs,conjugate_cut _ _ e,diagram,join,if_pos hs,
      lowerFrame,unscene,unscene,halfFrame,hq,one_mul]
    by_cases ht : slab (scene q) ≤ 0
    · rw [if_pos ht,atInner,if_pos ht]
    rw [if_neg ht,← inner_link hq' (lt_of_not_ge ht)]
    group
  have hc : Continuous (fun p : Space => slab (scene p)) :=
    (show Continuous slab by unfold slab; fun_prop).comp scene.continuous
  have ht := lt_of_not_ge hs
  have high {a : Space} (h : 0 < slab (scene a)) (k : band a) : scene a = start a := by
    unfold slab at h
    exact scene_high k (by linarith)
  filter_upwards [ha,hb,hc.continuousAt.eventually (lt_mem_nhds ht)] with q hq hq' hq''
  have hq0 : 0 < slab (scene q) := hq''
  simp only [atInner,diagram,join,if_neg hs,if_neg hq0.not_ge]
  rw [model,high ht hp,high hq0 hq',
    halfFrame,hq,one_mul,cut,if_pos (model_upper ht),diff,step,step]
  have ec := conjugate_cut C T reindex.symm p q
  have ed := conjugate_cut (A⁻¹ * C) T (by rw [mul_inv_cancel_left, mul_assoc, reindex,
    inv_mul_cancel_left]) p q
  by_cases h₁ : 0 < across p <;> by_cases h₂ : 0 < across q <;>
    simp only [h₁,h₂,ite_true,ite_false,inv_one,mul_one,mul_inv_cancel,one_mul] <;>
    first | exact ec | exact ed | (rw [mul_assoc,ec]; group) | (rw [mul_assoc,ed]; group)


def outerRad (w : Space) := rad (custom w).1
def zone (w : Space) := min (3/10 - |w.2|) (left w)
def posD (c : Perm) := step c (fun w : Space => 0 < disk w)
def posR (c : Perm) := step c (fun w : Space => 0 < 2 - outerRad w)
def rect (c : Perm) (w : Space) :=
  if 0 < zone w then posD c w * (posR c w)⁻¹ else 1

theorem zone_cont : Continuous zone :=
  (continuous_const.sub continuous_snd.abs).min left_cont
theorem outer_cont : Continuous outerRad := by
  exact (custom.continuous.fst.fst.abs.max custom.continuous.fst.snd.abs)
theorem dout_cont : Continuous (fun w => 2 - outerRad w) := continuous_const.sub outer_cont

theorem factor_all (x z : ℝ) : factor x z ≤ 9 := by
  have h (r : ℝ) {a : ℝ} (ha : a ≤ 8) (ha' : 0 ≤ a) : a * clamp r ≤ 8 :=
    (mul_le_of_le_one_right ha' (clamp_mem r).2).trans ha
  unfold factor
  rw [show (9:ℝ) = 1+8 by norm_num,add_le_add_iff_left]
  apply h
  · apply h
    · apply h
      · apply h <;> norm_num
      · unfold clamp; positivity
    · unfold clamp; positivity
  · unfold clamp; positivity

theorem axis_le (w : Space) : axis w ≤ w.1.1 := by
  change w.1.1 + shear _ _ ≤ _
  rw [add_le_iff_nonpos_right,shear]
  apply mul_nonpos_of_nonpos_of_nonneg _ (clamp_mem _).1
  apply mul_nonpos_of_nonpos_of_nonneg _ (clamp_mem _).1
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (clamp_mem _).1

theorem disk_height {w : Space} (h : 0 ≤ disk w) : |w.2| ≤ 6/25 ∧ |across w| ≤ 4/25 := by
  obtain ⟨a,b⟩ := max_le_iff.mp (sub_nonneg.mp h)
  rw [abs_le] at a b
  unfold across
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem far_left {w : Space} (hl : 0 ≤ left w) (hz : 9/50 ≤ |w.2|) (hz' : |w.2| ≤ 3/10)
    (hr : outerRad w < 9/10) : False := by
  have ⟨hx,hy⟩ := max_lt_iff.mp hr
  change |axis w| < 9/10 at hx
  change |w.1.1 + shear (custom w).1.2 w.2| < 9/10 at hx
  change |(custom w).1.2| < 9/10 at hy
  rw [shear,clamp_one (show 1 ≤ 50/3*(|w.2|-3/25) by linarith),
    clamp_one (show 1 ≤ 5*(3/5-|w.2|) by linarith),clamp_one (by linarith),abs_lt] at hx
  unfold left at hl
  linarith

theorem boundary_mask {w : Space} (hf : fringe (custom w)) (he : zone w = 0) :
    (0 < disk w ∧ 0 < 2 - outerRad w) ∨ (disk w < 0 ∧ 2 - outerRad w < 0) := by
  have ⟨hz,hl⟩ := le_min_iff.mp he.ge
  have hz' := sub_nonneg.mp hz
  change outerRad w < 9/10 ∨ 14/5 < outerRad w ∨ 3/10 < |w.2| at hf
  rcases hf with h|h|h
  · left
    have hu : |w.2| < 9/50 := lt_of_not_ge fun e => far_left hl e hz' h
    have hw : w.1.1 = 2 := by
      rcases min_le_iff.mp he.le with e|e
      · linarith
      unfold left at hl e
      linarith
    have ⟨hx,hy⟩ := max_lt_iff.mp h
    change |w.1.1 + shear (w.1.2 * factor w.1.1 w.2) w.2| < 9/10 at hx
    change |w.1.2 * factor w.1.1 w.2| < 9/10 at hy
    have hh : 2/15 ≤ |w.2| := by
      by_contra! e
      rw [shear_eq (by linarith) (by linarith),abs_lt] at hx
      have hm : clamp (50/3 * (|w.2|-3/25)) ≤ 2/9 :=
        max_le (by norm_num) ((min_le_right _ _).trans (by linarith))
      linarith
    have hb := (factor_bounds (x := w.1.1) (by rw [hw]; norm_num)
      (z := w.2) (by linarith)).2 hh
    rw [abs_mul,abs_of_pos (factor_pos _ _)] at hy
    have hh' : |w.1.2| < 4/25 := by nlinarith [abs_nonneg w.1.2]
    refine ⟨?_,by linarith⟩
    unfold disk
    rw [sub_pos,max_lt_iff]
    rw [abs_lt] at hu hh'
    constructor <;> rw [abs_lt] <;> constructor <;> linarith
  · right
    refine ⟨lt_of_not_ge fun hd => ?_,by linarith⟩
    have ⟨ht,hy⟩ := disk_height hd
    have hw : w.1.1 = 2 := by
      rcases min_le_iff.mp he.le with e|e
      · linarith
      unfold left at hl e
      linarith
    have hm : |across w * factor w.1.1 w.2| ≤ 3/2 := by
      rw [abs_mul,abs_of_pos (factor_pos _ _)]
      exact (mul_le_mul hy (factor_all _ _) (factor_pos _ _).le (by norm_num)).trans (by norm_num)
    change 14/5 < max |w.1.1 + shear (across w * factor w.1.1 w.2) w.2|
      |across w * factor w.1.1 w.2| at h
    rw [shear_eq hm (by linarith)] at h
    obtain ⟨a,b⟩ := clamp_mem (50/3*(|w.2|-3/25))
    rcases lt_max_iff.mp h with e|e
    · apply (not_lt_of_ge _ e)
      rw [abs_le]
      constructor <;> linarith
    linarith
  exact (h.not_ge hz').elim


theorem rect_local (c : Perm) {w : Space} (hf : fringe (custom w)) :
    ∀ᶠ v in 𝓝 w, cut c left disk w v * rect c w = rect c v := by
  rcases lt_trichotomy (zone w) 0 with h|h|h
  · have hk : left w ≤ 0 ∨ disk w ≠ 0 := by
      rcases min_lt_iff.mp h with he|he
      · exact .inr fun hd => by linarith [(disk_height hd.ge).1]
      exact .inl he.le
    filter_upwards [cut_off (a := c) disk_cont hk,zone_cont.continuousAt.eventually
      (gt_mem_nhds h)] with v hv ev
    rw [hv,rect,rect,if_neg h.not_gt,if_neg (show zone v < 0 from ev).not_gt,one_mul]
  · have e : ∀ᶠ v in 𝓝 w, rect c v = 1 ∧ disk v ≠ 0 := by
      rcases boundary_mask hf h with ⟨hd,hr⟩|⟨hd,hr⟩
      · filter_upwards [disk_cont.continuousAt.eventually (lt_mem_nhds hd),
          dout_cont.continuousAt.eventually (lt_mem_nhds hr)] with v hv ev
        have he : 0 < disk v := hv
        simp [rect,posD,posR,step,he,he.ne',show 0 < 2 - outerRad v from ev]
      · filter_upwards [disk_cont.continuousAt.eventually (gt_mem_nhds hd),
          dout_cont.continuousAt.eventually (gt_mem_nhds hr)] with v hv ev
        have he : disk v < 0 := hv
        simp [rect,posD,posR,step,he.not_gt,he.ne,(show 2 - outerRad v < 0 from ev).not_gt]
    filter_upwards [e,cut_off (a := c) (b := left) disk_cont
      (Or.inr e.self_of_nhds.2)] with v hv ev
    rw [ev,one_mul,e.self_of_nhds.1,hv.1]
  have ⟨hz,hl⟩ := lt_min_iff.mp h
  have hr : 2 - outerRad w ≠ 0 := by
    change outerRad w < 9/10 ∨ 14/5 < outerRad w ∨ 3/10 < |w.2| at hf
    rcases hf with e|e|e <;> linarith
  filter_upwards [stable_sign dout_cont hr,zone_cont.continuousAt.eventually
    (lt_mem_nhds h)] with v hv ev
  rw [rect,rect,if_pos h,if_pos ev,cut,if_pos hl]
  change (posD c v * (posD c w)⁻¹) * _ = _
  have er : posR c v = posR c w := by simp only [posR,step,hv]
  rw [er,mul_assoc,inv_mul_cancel_left]

theorem rect_axis (c : Perm) {w : Space} (hf : fringe (custom w))
    (hx : 0 < axis w) (hy : across w = 0) : rect c w = 1 := by
  by_cases e : 0 < zone w
  · have ⟨hz,hl⟩ := lt_min_iff.mp e
    change outerRad w < 9/10 ∨ 14/5 < outerRad w ∨ 3/10 < |w.2| at hf
    have hr : outerRad w < 9/10 := by
      change max |axis w| |across w * factor w.1.1 w.2| < 9/10
      rcases hf with h|h|h
      · exact h
      · change 14/5 < max |axis w| |across w * factor w.1.1 w.2| at h
        rw [hy,zero_mul,abs_zero,max_eq_left (abs_nonneg _),abs_of_pos hx] at h
        unfold left at hl
        linarith [axis_le w]
      linarith
    have hh : |w.2| < 9/50 := lt_of_not_ge fun he =>
      far_left hl.le he (by linarith) hr
    have hd : 0 < disk w := by
      change w.1.2 = 0 at hy
      rw [disk,hy,zero_mul,zero_div,abs_zero,max_eq_left (abs_nonneg _),sub_pos,abs_div,
        abs_mul,abs_of_pos (by norm_num : (0:ℝ)<25),abs_of_pos (by norm_num : (0:ℝ)<3)]
      linarith
    simp [rect,e,posD,posR,step,hd,show 0 < 2 - outerRad w by linarith]
  exact if_neg e

def longitude := cut A (fun w : Space => w.1.1) across
def lat := cut A Prod.snd (fun w : Space => 2 - rad w.1)

theorem long_custom (w v : Space) : longitude (custom w) (custom v) = cut A axis across w v := by
  have h (p : Space) : 0 < across (custom p) ↔ 0 < across p :=
    mul_pos_iff_of_pos_right (factor_pos p.1.1 p.2)
  unfold longitude
  simp only [cut,diff,step,h]
  rfl

theorem rect_align (c : Perm) {w : Space} (hf : fringe (custom w)) :
    ∀ᶠ v in 𝓝 w, halfFrame c w v * rect c w = rect c v * longitude (custom w) (custom v) := by
  by_cases h : 0 < axis w ∧ across w = 0
  · have hd : left w ≤ 0 ∨ disk w ≠ 0 := by
      rcases separate w with (e|e)|e
      · exact (h.1.not_gt e).elim
      · exact (e h.2).elim
      · exact e.imp_left LT.lt.le
    filter_upwards [rect_local c hf,cut_off (a := c) (b := left) disk_cont hd] with v hv ev
    rw [halfFrame,ev,mul_one,long_custom,← hv,ev,rect_axis c hf h.1 h.2,mul_one,mul_one,one_mul]
  have he : axis w ≤ 0 ∨ across w ≠ 0 :=
    or_iff_not_imp_left.mpr fun e k => h ⟨lt_of_not_ge e,k⟩
  filter_upwards [rect_local c hf,cut_off (a := A) across_cont he] with v hv ev
  rw [halfFrame,long_custom,ev,one_mul,mul_one,hv]

def atOuter (w : Space) :=
  if slab w ≤ 0 then rect B w else rect T w * (posR A w)⁻¹

theorem wide {w : Space} (hf : fringe (custom w)) (hz : |w.2| < 3/25) :
    11/20 ≤ radius w := by
  by_contra! h
  have ⟨hx,hy⟩ := max_lt_iff.mp h
  change |w.1.1-2| < 11/20 at hx
  change |w.1.2| < 11/20 at hy
  have ha : axis w = w.1.1 := by
    change w.1.1 + shear _ w.2 = _
    rw [shear,clamp_zero (show 50/3 * (|w.2|-3/25) ≤ 0 by linarith)]
    ring
  have hb : factor w.1.1 w.2 ≤ 21/5 := by
    have hm : clamp (20 * (|w.2|-1/10)) ≤ 2/5 :=
      max_le (by norm_num) ((min_le_right _ _).trans (by linarith))
    have h₁ : ∀ a b : ℝ, 0 ≤ a → a ≤ 16/5 → a * clamp b ≤ 16/5 :=
      fun _ _ ha ht => (mul_le_of_le_one_right ha (clamp_mem _).2).trans ht
    unfold factor
    suffices 8 * clamp (20 * (|w.2|-1/10)) * clamp (5 * (3/5-|w.2|)) *
        clamp (10/3 * (w.1.1-7/5)) * clamp (10/3 * (13/5-w.1.1)) ≤ 16/5 by linarith
    apply h₁ _ _ (by unfold clamp; positivity)
    apply h₁ _ _ (by unfold clamp; positivity)
    apply h₁ _ _ (by unfold clamp; positivity)
    linarith
  have hc : |w.1.2 * factor w.1.1 w.2| < 14/5 := by
    rw [abs_mul,abs_of_pos (factor_pos _ _)]
    exact lt_of_le_of_lt (mul_le_mul hy.le hb (factor_pos _ _).le (by norm_num)) (by norm_num)
  change max |axis w| |w.1.2 * factor w.1.1 w.2| < 9/10 ∨
    14/5 < max |axis w| |w.1.2 * factor w.1.1 w.2| ∨ 3/10 < |w.2| at hf
  rw [abs_lt] at hx
  rw [ha,abs_of_pos (by linarith : 0 < w.1.1),max_lt_iff,lt_max_iff] at hf
  rcases hf with e|(e|e)|e <;> linarith

theorem outside_link {w : Space} (hf : fringe (custom w))
    (hs : 0 < slab w) (hz : w.2 < 3/25) :
    link w * atOuter w = rect B w := by
  have hh : |w.2| < 3/25 := by unfold slab at hs; rw [abs_lt]; constructor <;> linarith
  have he : 0 < zone w ↔ 0 < left w :=
    lt_min_iff.trans (and_iff_right (by linarith))
  have hx : ¬ 0 < left w → ¬ 0 < 2 - outerRad w := by
    intro h e
    have ha : axis w = w.1.1 := by
      change w.1.1 + shear _ w.2 = _
      rw [shear,clamp_zero (show 50/3 * (|w.2|-3/25) ≤ 0 by linarith)]
      ring
    have hu : axis w ≤ outerRad w := (le_abs_self _).trans (le_max_left _ _)
    unfold left at h
    linarith
  rw [link_large (wide hf hh),atOuter,if_neg hs.not_ge]
  unfold outsideLink rect posD posR step
  by_cases l : 0 < left w
  · simp only [he,l,true_and,ite_true,← rim]
    by_cases d : 0 < disk w <;> by_cases r : 0 < 2 - outerRad w <;>
      simp only [d,r,ite_true,ite_false] <;> group
  simp [he,l,hx l]

theorem quiet_lower {w : Space} (hf : fringe (custom w)) (hs : slab w ≤ 0) :
    TrivialAt lat (custom w) := by
  apply cut_off (by unfold rad; fun_prop)
  change w.2 ≤ 0 ∨ 2 - outerRad w ≠ 0
  change outerRad w < 9/10 ∨ 14/5 < outerRad w ∨ 3/10 < |w.2| at hf
  unfold slab at hs
  by_cases h : w.2 ≤ 0
  · exact .inl h
  right
  rw [abs_of_pos (lt_of_not_ge h)] at hf
  rcases hf with e|e|e <;> linarith

theorem upper_correction {w : Space} (hs : 0 < slab w) (v : Space) :
    longitude (custom w) (custom v) * (posR A w)⁻¹ =
      (posR A v)⁻¹ * model (custom w) (custom v) := by
  have hz : 0 < (custom w).2 := by change 0 < w.2; unfold slab at hs; linarith
  change longitude (custom w) (custom v) * _ = _ *
    (longitude (custom w) (custom v) * lat (custom w) (custom v))
  rw [lat,cut,if_pos hz]
  change _ = _ * (_ * (posR A v * (posR A w)⁻¹))
  have hm : longitude (custom w) (custom v) * posR A v =
      posR A v * longitude (custom w) (custom v) := by
    unfold longitude cut posR diff step
    split_ifs <;> group
  rw [← mul_assoc (longitude _ _),hm, mul_assoc (posR _ _),inv_mul_cancel_left]

theorem outer_align {w : Space} (hf : fringe (custom w)) :
    Align diagram model custom atOuter w := by
  have hc : Continuous slab := by unfold slab; fun_prop
  by_cases hs : slab w ≤ 0
  · have hz : w.2 < 3/25 := by unfold slab at hs; linarith
    have e : ∀ᶠ v in 𝓝 w, fringe (custom v) ∧ v.2 < 3/25 ∧ undoTwist v = v := by
      filter_upwards [(fringe_open.preimage custom.continuous).mem_nhds hf,
        continuous_snd.continuousAt.eventually (gt_mem_nhds hz)] with v hv ev
      refine ⟨hv,ev,?_⟩
      rcases le_or_gt v.2 (-(1/10)) with h|h
      · exact undo_neg h
      exact undo_large (wide hv (abs_lt.mpr ⟨by linarith,ev⟩))
    filter_upwards [e,rect_align B hf,(custom.continuous.continuousAt (x := w)).eventually
      (quiet_lower hf hs)] with v hv ev lv
    change diagram w v * atOuter w = atOuter v * (longitude _ _ * lat (custom w) (custom v))
    rw [diagram,join,if_pos hs,atOuter,if_pos hs,lowerFrame,hv.2.2,e.self_of_nhds.2.2,lv,mul_one]
    by_cases h : slab v ≤ 0
    · rw [if_pos h,atOuter,if_pos h,ev]
    rw [if_neg h,mul_assoc,ev,← outside_link hv.1 (lt_of_not_ge h) hv.2.1,
      mul_assoc,inv_mul_cancel_left]
  have ht := lt_of_not_ge hs
  filter_upwards [rect_align T hf,hc.continuousAt.eventually (lt_mem_nhds ht)] with v ev hv
  have h : ¬ slab v ≤ 0 := (show 0 < slab v from hv).not_ge
  simp only [diagram,join,atOuter,if_neg hs,if_neg h]
  rw [← mul_assoc,ev,mul_assoc,upper_correction ht,mul_assoc]

def domain := {x : E | fringe (coords x) ∧ g x ∈ torus}
def transport (x y : E) := diagram (scene (coords x)) (scene (coords y))
def switch (x : E) := atOuter (scene (coords x)) * atInner (coords (g x))

theorem open_domain : IsOpen domain :=
  (fringe_open.preimage coords.continuous).inter (torusOpen.preimage g.continuous)

theorem fringe_out {x : E} (h : x ∉ torus) : fringe (coords x) := by
  by_contra! e
  unfold fringe at e
  push Not at e
  apply h
  exact ⟨by linarith [e.1],by linarith [e.2.1],by linarith [e.2.2]⟩

theorem no_image {x : E} (h : fringe (coords (g x))) : x ∉ torus := by
  intro hx
  obtain ⟨h₁,h₂,h₃⟩ := (good_safe (x := x) ⟨hx.1.le,hx.2.1.le,hx.2.2.le⟩).2
  exact h.elim h₁.not_gt (fun e => e.elim h₂.not_gt h₃.not_gt)

theorem g_coord (x : E) : coords (g x) = custom (scene (coords x)) := by
  change coords (coords.symm (ambient (coords x))) = _
  rw [Homeomorph.apply_symm_apply]
  rfl

theorem seam {x : E} (hx : x ∈ domain) (hg : g x ∈ domain) :
    Align transport transport g switch x := by
  have h : fringe (custom (scene (coords x))) := by rw [← g_coord]; exact hg.1
  have k : band (coords (g x)) := hx.2
  filter_upwards [((scene.continuous.comp coords.continuous).continuousAt (x := x)).eventually
    (outer_align h),((coords.continuous.comp g.continuous).continuousAt (x := x)).eventually
      (inner_align k)] with y hy ky
  simp only [Function.comp_apply,← g_coord] at hy ky
  unfold transport switch
  rw [← mul_assoc,hy,mul_assoc,ky,mul_assoc]

theorem flat_shell {x : E} (hx : x ∈ domain) : Flat transport x := by
  have h : 4/5 < rad (coords (g x)).1 := hx.2.1
  rw [g_coord] at h
  exact Flat.pull (u := fun a : E => scene (coords a)) (F := diagram) (x := x)
    (flat_scene (p := coords x) hx.1 h) (scene.continuous.comp coords.continuous)

def point := g.trans coords
def short (p : Space) := step A (fun w : Space => 0 < across w) p
def line (l : Space → Perm) (x : E) := atOuter (scene (coords x)) * l (point x)

theorem point_eq (x : E) : point x = custom (scene (coords x)) := g_coord x

theorem transport_region {l : Space → Perm} {x : E} (hf : fringe (point x))
    (hm : point x ∈ region model l) : x ∈ region transport (line l) := by
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [(fringe_open.preimage point.continuous).mem_nhds hf,
    (isOpen_interior.preimage point.continuous).mem_nhds hm] with y hy ky
  have he : Align transport model point (fun z => atOuter (scene (coords z))) y := by
    have hh : fringe (custom (scene (coords y))) := by rw [← point_eq]; exact hy
    filter_upwards [((scene.continuous.comp coords.continuous).continuousAt (x := y)).eventually
      (outer_align hh)] with z hz
    rw [point_eq,point_eq]
    exact hz
  exact he.models point.continuous (region_model ky)

theorem long_region {p : Space} (h : 2 < rad p.1) (e : p.1.1 < 0 ∨ across p ≠ 0) :
    p ∈ region model (fun _ => 1) := by
  have hr : Continuous (fun p : Space => rad p.1) := by unfold rad; fun_prop
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [cut_quiet (a := A) continuous_fst.fst across_cont e,
    hr.continuousAt.eventually (lt_mem_nhds h)] with q hq eq
  have hh : 2 < rad q.1 := eq
  have hk : TrivialAt lat q :=
    cut_off dout (Or.inr (sub_ne_zero.mpr hh.ne))
  filter_upwards [hq,hk] with v hv kv
  change cut A (fun w : Space => w.1.1) across q v * lat q v = diff (fun _ => 1) q v
  rw [hv,kv,diff,inv_one]
  where
    dout : Continuous (fun v : Space => 2 - rad v.1) := by unfold rad; fun_prop

theorem short_region {p : Space} (h : 2 < p.1.1) : p ∈ region model short := by
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [continuous_fst.fst.continuousAt.eventually (lt_mem_nhds h)] with q hq
  have he : 2 < q.1.1 := hq
  have hr : 2 < rad q.1 := he.trans_le ((le_abs_self _).trans (le_max_left _ _))
  have hk : TrivialAt lat q :=
    cut_off (by unfold rad; fun_prop) (Or.inr (sub_ne_zero.mpr hr.ne))
  filter_upwards [hk] with v kv
  change cut A (fun w : Space => w.1.1) across q v * lat q v = diff short q v
  rw [kv,mul_one,cut,if_pos (show 0 < q.1.1 by linarith)]
  rfl

def hEdge (b : ℝ) := (fun a : ℝ => ((a,b),(0:ℝ))) '' Icc (-3) 3
def vEdge (a : ℝ) := (fun b : ℝ => ((a,b),(0:ℝ))) '' Icc (-3) 3
def back := (hEdge (-3) ∪ vEdge (-3)) ∪ hEdge 3

theorem edge_h (b : ℝ) : IsPreconnected (hEdge b) :=
  isPreconnected_Icc.image _ (by fun_prop)
theorem edge_v (a : ℝ) : IsPreconnected (vEdge a) :=
  isPreconnected_Icc.image _ (by fun_prop)

theorem back_conn : IsPreconnected back := by
  have h₁ : ((-3,-3),0) ∈ hEdge (-3) := ⟨-3,by norm_num,rfl⟩
  have h₂ : ((-3,-3),0) ∈ vEdge (-3) := ⟨-3,by norm_num,rfl⟩
  have h₃ : ((-3,3),0) ∈ vEdge (-3) := ⟨3,by norm_num,rfl⟩
  have h₄ : ((-3,3),0) ∈ hEdge 3 := ⟨-3,by norm_num,rfl⟩
  have h : IsPreconnected (hEdge (-3) ∪ vEdge (-3)) :=
    IsPreconnected.union _ h₁ h₂ (edge_h _) (edge_v _)
  exact IsPreconnected.union (s := hEdge (-3) ∪ vEdge (-3)) (t := hEdge 3)
    ((-3,3),0) (Or.inr h₃) h₄ h (edge_h 3)

theorem edge_info {p : Space} (hp : p ∈ back ∪ vEdge 3) :
    fringe p ∧ band p := by
  have e : rad p.1 = 3 ∧ p.2 = 0 := by
    rcases hp with ((⟨a,ha,rfl⟩|⟨a,ha,rfl⟩)|⟨a,ha,rfl⟩)|⟨a,ha,rfl⟩ <;>
      have h : |a| ≤ 3 := abs_le.mpr ha <;>
      norm_num [rad,max_eq_left h,max_eq_right h]
  norm_num [fringe,band,e.1,e.2]

set_option maxHeartbeats 1400000 in
def shell : Shell where
  domain := Cuts.domain
  opened := open_domain
  cover x h k := ⟨fringe_out h,k⟩
  into _ h := h.2
  avoids _ h k := no_image k.1 h
  F := transport
  flat _ := flat_shell
  t := switch
  seam _ := seam
  test := by
    let a : Space := ((3,-3),0)
    let b : Space := ((3,3),0)
    have ha : a ∈ back ∩ vEdge 3 :=
      ⟨.inl (.inl ⟨3,by norm_num,rfl⟩),⟨-3,by norm_num,rfl⟩⟩
    have hb : b ∈ back ∩ vEdge 3 :=
      ⟨.inr ⟨3,by norm_num,rfl⟩,⟨3,by norm_num,rfl⟩⟩
    have onEdge {x : E} (h : point x ∈ back ∪ vEdge 3) : x ∈ domain := by
      have ⟨hf,ht⟩ := edge_info h
      exact ⟨fringe_out (no_image hf),ht⟩
    have inv (p : Space) (hp : p ∈ back ∩ vEdge 3) :
        point.symm p ∈ (point ⁻¹' back) ∩ (point ⁻¹' vEdge 3) := by
      simpa only [mem_inter_iff,mem_preimage,Homeomorph.apply_symm_apply] using hp
    have connected (U : Set Space) (hu : IsPreconnected U) : IsPreconnected (point ⁻¹' U) := by
      rw [← Homeomorph.image_symm]
      exact hu.image _ point.symm.continuous.continuousOn
    refine ⟨line (fun _ => 1),line short,point ⁻¹' back,point ⁻¹' vEdge 3,point.symm a,point.symm b,
      connected _ back_conn,connected _ (edge_v 3),inv a ha,inv b hb,?_,?_,?_,?_⟩
    · intro x hx
      have h : point x ∈ back ∪ vEdge 3 := Or.inl hx
      refine ⟨onEdge h,transport_region (edge_info h).1 (long_region ?_ ?_)⟩
      · change point x ∈ back at hx
        generalize point x = u at hx ⊢
        rcases hx with ((⟨_,_,rfl⟩|⟨_,_,rfl⟩)|⟨_,_,rfl⟩) <;> norm_num [rad,lt_max_iff]
      · change point x ∈ back at hx
        generalize point x = u at hx ⊢
        rcases hx with ((⟨_,_,rfl⟩|⟨_,_,rfl⟩)|⟨_,_,rfl⟩) <;> norm_num [across]
    · intro x hx
      have h : point x ∈ back ∪ vEdge 3 := Or.inr hx
      refine ⟨onEdge h,transport_region (edge_info h).1 (short_region ?_)⟩
      change point x ∈ vEdge 3 at hx
      generalize point x = u at hx ⊢
      rcases hx with ⟨_,_,rfl⟩
      norm_num
    · intro x hx
      exact no_image (edge_info (p := point x) hx).1
    · simp only [line,mul_inv_rev,inv_mul_cancel_left,inv_one,one_mul,
        Homeomorph.apply_symm_apply]
      norm_num [short,step,a,b,across]
      exact Ne.symm nontrivial

end Cuts

end Periodic

end Infinity

theorem reduction (counter : ∃ U : Set E, IsOpen U ∧ ContractibleSpace U ∧
    ¬ Nonempty (U ≃ₜ E)) : ¬ (type_of% @OMA.S_mo_100612.main) := by
  rintro h
  obtain ⟨U, ho, hc, hn⟩ := counter
  let a : U := Classical.arbitrary U
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds a.property)
  obtain ⟨f, hf, hm, hl⟩ := capped a hr hball
  exact hn (h 3 U ho hc f hf hm hl)

theorem disproveOfBasin (g : E ≃ₜ E) (V : Set E) (ho : IsOpen V) (hin : MapsTo g V V)
    (p : V) (H : C(I × V, V))
    (h0 : ∀ x : V, (H (0, x) : E) = g x) (h1 : ∀ x : V, H (1, x) = p)
    (hn : ¬ Nonempty (basin g V ≃ₜ E)) : ¬ (type_of% @OMA.S_mo_100612.main) :=
  reduction ⟨basin g V, isOpen_iUnion (stageOpen g ho), basinContract ho hin p H h0 h1, hn⟩

theorem ofCertificate (h : Infinity.Certificate Square.W) :
    ¬ (type_of% @OMA.S_mo_100612.main) :=
  reduction ⟨Square.W, Square.open_W, Square.contract_W, Infinity.notEuclidean h⟩

theorem ofPattern {J G : Type} [Group G] (D : Infinity.Periodic.Pattern J G) :
    ¬ (type_of% @OMA.S_mo_100612.main) := by
  let _ : TopologicalSpace G := ⊥
  let _ : DiscreteTopology G := ⟨rfl⟩
  exact ofCertificate (Infinity.Periodic.Pattern.certificate D)

end

end MO100612

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_100612.main) := by
  exact MO100612.ofPattern MO100612.Infinity.Periodic.Cuts.shell.pattern
