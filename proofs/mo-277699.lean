import OMAStatements.S_mo_277699
import Mathlib

/-!
Problem: https://lefttosolve.com/p/mo-277699
Upstream: https://mathoverflow.net/questions/277699
Credit: @agi2029

The answer is yes: for every connected graph `M` (finite or not, with or without leaves) and all
`m ≤ n`, the braid group `B_m(M)` embeds in `B_n(M)`.

* **A branch point.** Suppose that three half-edges `e`, `f`, `g` start at a vertex `v`. We construct a
  continuous map `sec` from ordered configurations of `n` points to ordered configurations of `n + 1`
  points, equivariant for relabelling the old points. The new point sits on `e`, very close to `v`.
  The scale `rad c > 0` depends continuously on the configuration `c` and is so small that at most one
  old point is within that distance of `v` (`far`). When an old point comes along `e` at distance
  `t` from `v`, with `0 ≤ t ≤ r = rad c`, it is moved to the coordinate `4t²/r - 3t` on the line `f ∪ e`, and
  the new point to the coordinate `4t²/r - 4t + r/2` on the line `g ∪ e` (negative coordinates are on `f`,
  respectively `g`). The two coordinates only agree at `t = r/2`, where both are negative, so the points
  are then on different half-edges: the old point steps back into `f`, the new one crosses to `g`, and
  the old one passes (`pos_ne`).
* **Injectivity.** Forgetting the new point after `sec` is homotopic to the identity (`hom`). By lifting
  loops to ordered configurations, the induced map `B_n(M) → B_{n+1}(M)` is injective (`add_injective`).
* **Base points.** Unordered configuration spaces of a connected graph with an edge are path connected
  (`uconf_joined`).
* **No branch point.** Then `M` is a point, embeds as a closed subset of the real line, or is a circle
  (`classify`). In the first two cases `B_m(M)` is trivial (`line_null`). For a circle, the sum of the
  points induces an injection `B_m(M) → ℤ` (`wind_injective`), and `B_n(M)` is nontrivial for `n > 0`.
-/

universe u

/-! ## A one-dimensional CW complex as vertices and parametrised edges -/

section

open Set Topology Metric
namespace MO277699

/-- A concrete presentation of a one-dimensional complex: vertices, and edges parametrised by `[0,1]`
(extended to `ℝ` by clamping), with the weak topology. -/
structure Pres (M : Type u) [TopologicalSpace M] where
  V : Type u
  E : Type u
  vt : V → M
  ch : E → ℝ → M
  a0 : E → V
  a1 : E → V
  cont : ∀ c, Continuous (ch c)
  ch0 : ∀ c, ch c 0 = vt (a0 c)
  ch1 : ∀ c, ch c 1 = vt (a1 c)
  clamp : ∀ c s, ch c s = ch c (max 0 (min 1 s))
  vt_inj : Function.Injective vt
  ch_inj : ∀ c c' s s', s ∈ Ioo (0:ℝ) 1 → s' ∈ Ioo (0:ℝ) 1 → ch c s = ch c' s' → c = c' ∧ s = s'
  ch_ne : ∀ c s v, s ∈ Ioo (0:ℝ) 1 → ch c s ≠ vt v
  cover : ∀ x, (∃ v, x = vt v) ∨ ∃ c, ∃ s ∈ Ioo (0:ℝ) 1, x = ch c s
  weak : ∀ A : Set M, (∀ c, IsClosed (ch c ⁻¹' A)) → IsClosed A

open RelCWComplex in
theorem exists_pres (M : Type u) [TopologicalSpace M] [T2Space M]
    [Topology.CWComplex (Set.univ : Set M)]
    (h1 : ∀ d : ℕ, 1 < d → IsEmpty (Topology.RelCWComplex.cell (Set.univ : Set M) d)) :
    Nonempty (Pres M) := by
  classical
  let g : ℝ → (Fin 1 → ℝ) := fun s _ => 2 * (max 0 (min 1 s)) - 1
  have gc : Continuous g := by fun_prop
  have clI : ∀ s : ℝ, max 0 (min 1 s) ∈ Icc (0:ℝ) 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have clE : ∀ s : ℝ, s ∈ Icc (0:ℝ) 1 → max 0 (min 1 s) = s := fun s hs => by
    rw [min_eq_right hs.2, max_eq_right hs.1]
  have gmem : ∀ s, g s ∈ closedBall (0 : Fin 1 → ℝ) 1 := by
    intro s
    have := clI s
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> simp only [g] <;> linarith [this.1, this.2]
  have gball : ∀ s ∈ Ioo (0:ℝ) 1, g s ∈ ball (0 : Fin 1 → ℝ) 1 := by
    intro s hs
    rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]
    intro i
    rw [Real.norm_eq_abs, abs_lt]
    simp only [g, clE s ⟨hs.1.le, hs.2.le⟩]
    constructor <;> linarith [hs.1, hs.2]
  have gsurj : ∀ y ∈ closedBall (0 : Fin 1 → ℝ) 1, ∃ s ∈ Icc (0:ℝ) 1, g s = y ∧
      (y ∈ ball (0 : Fin 1 → ℝ) 1 → s ∈ Ioo (0:ℝ) 1) := by
    intro y hy
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one] at hy
    have h0 := hy 0
    rw [Real.norm_eq_abs, abs_le] at h0
    have hs : (y 0 + 1) / 2 ∈ Icc (0:ℝ) 1 := ⟨by linarith [h0.1], by linarith [h0.2]⟩
    refine ⟨(y 0 + 1) / 2, hs, ?_, ?_⟩
    · funext i
      rw [Subsingleton.elim i 0]
      simp only [g, clE _ hs]; ring
    · intro hb
      rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one] at hb
      have h0 := hb 0
      rw [Real.norm_eq_abs, abs_lt] at h0
      exact ⟨by linarith [h0.1], by linarith [h0.2]⟩
  have hfr : ∀ (c : cell (univ : Set M) 1) (y : Fin 1 → ℝ), y ∈ closedBall (0 : Fin 1 → ℝ) 1 →
      y ∉ ball (0 : Fin 1 → ℝ) 1 → ∃ v : cell (univ : Set M) 0, map 1 c y = map 0 v ![] := by
    intro c y hy hy'
    obtain ⟨u, v, huv⟩ := Topology.CWComplex.exists_cellFrontier_one_eq c
    have : map 1 c y ∈ cellFrontier 1 c := by
      refine ⟨y, ?_, rfl⟩
      rw [mem_sphere_zero_iff_norm]
      rw [mem_closedBall_zero_iff] at hy
      rw [mem_ball_zero_iff, not_lt] at hy'
      exact le_antisymm hy hy'
    rw [huv, closedCell_zero_eq_singleton, closedCell_zero_eq_singleton] at this
    rcases this with h | h
    · exact ⟨u, h⟩
    · exact ⟨v, h⟩
  have g0 : g 0 ∉ ball (0 : Fin 1 → ℝ) 1 := by
    intro h
    rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one] at h
    have := h 0
    simp [g] at this
  have g1 : g 1 ∉ ball (0 : Fin 1 → ℝ) 1 := by
    intro h
    rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one] at h
    have := h 0
    norm_num [g] at this
  choose a0 ha0 using fun c : cell (univ : Set M) 1 => hfr c (g 0) (gmem 0) g0
  choose a1 ha1 using fun c : cell (univ : Set M) 1 => hfr c (g 1) (gmem 1) g1
  have ccont : ∀ c : cell (univ : Set M) 1, Continuous (fun s => map 1 c (g s)) := fun c =>
    (continuousOn 1 c).comp_continuous gc gmem
  have himg : ∀ c : cell (univ : Set M) 1, closedCell 1 c = (fun s => map 1 c (g s)) '' Icc 0 1 := by
    intro c
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨s, hs, h, _⟩ := gsurj y hy
      exact ⟨s, hs, by simp only [h]⟩
    · rintro ⟨s, _, rfl⟩
      exact ⟨g s, gmem s, rfl⟩
  refine ⟨⟨cell (univ : Set M) 0, cell (univ : Set M) 1, fun v => map 0 v ![], fun c s => map 1 c (g s), a0, a1, ccont,
    ha0, ha1, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro c s
    have : g s = g (max 0 (min 1 s)) := by
      funext i; simp only [g, clE _ (clI s)]
    simp only [← this]
  · exact injective_map_zero (univ : Set M)
  · intro c c' s s' hs hs' h
    have hc : c = c' := by
      by_contra hne
      have := disjoint_openCell_of_ne (C := (univ : Set M)) (n := 1) (m := 1) (i := c) (j := c')
        (by simpa using hne)
      exact Set.disjoint_left.1 this ⟨g s, gball s hs, rfl⟩ ⟨g s', gball s' hs', h.symm⟩
    subst hc
    refine ⟨rfl, ?_⟩
    have := (map 1 c).injOn (by rw [source_eq]; exact gball s hs)
      (by rw [source_eq]; exact gball s' hs') h
    have := congrFun this 0
    simp only [g, clE s ⟨hs.1.le, hs.2.le⟩, clE s' ⟨hs'.1.le, hs'.2.le⟩] at this
    linarith
  · intro c s v hs h
    have := disjoint_openCell_of_ne (C := (univ : Set M)) (n := 1) (m := 0) (i := c) (j := v) (by simp)
    refine Set.disjoint_left.1 this ⟨g s, gball s hs, rfl⟩ ?_
    rw [openCell_zero_eq_singleton]
    exact h
  · intro x
    have hx : x ∈ ⋃ (n : ℕ) (j : cell (univ : Set M) n), closedCell n j := by
      rw [Topology.CWComplex.union]; trivial
    simp only [mem_iUnion] at hx
    obtain ⟨n, j, hj⟩ := hx
    rcases n with _ | _ | n
    · rw [closedCell_zero_eq_singleton] at hj
      exact Or.inl ⟨j, hj⟩
    · obtain ⟨y, hy, rfl⟩ := hj
      by_cases hb : y ∈ ball (0 : Fin 1 → ℝ) 1
      · obtain ⟨s, hs, h, h'⟩ := gsurj y hy
        exact Or.inr ⟨j, s, h' hb, by simp only [h]⟩
      · exact Or.inl (hfr j y hy hb)
    · exact ((h1 (n + 1 + 1) (by omega)).false j).elim
  · intro A hA
    rw [Topology.CWComplex.closed (univ : Set M) A (subset_univ _)]
    intro n j
    rcases n with _ | _ | n
    · rw [closedCell_zero_eq_singleton]
      exact ((Set.finite_singleton _).inter_of_right _).isClosed
    · have : A ∩ closedCell 1 j =
          (fun s => map 1 j (g s)) '' ((fun s => map 1 j (g s)) ⁻¹' A ∩ Icc 0 1) := by
        rw [himg, Set.image_preimage_inter]
      change IsClosed (A ∩ closedCell 1 j)
      rw [this]
      exact ((isCompact_Icc.inter_left (hA j)).image (ccont j)).isClosed
    · exact ((h1 (n + 1 + 1) (by omega)).false j).elim

end MO277699

end

/-! ## Functions on a graph, and the local picture at a branch point -/

section

open Set Topology
namespace MO277699

theorem continuous_glue2 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {P Q : Set X}
    (hP : IsClosed P) (hQ : IsClosed Q) (hu : ∀ x, x ∈ P ∨ x ∈ Q) {F u w : X → Y}
    (hu1 : ContinuousOn u P) (hw : ContinuousOn w Q) (h1 : ∀ x ∈ P, F x = u x)
    (h2 : ∀ x ∈ Q, F x = w x) : Continuous F := by
  rw [← continuousOn_univ, ← (eq_univ_iff_forall.2 hu : P ∪ Q = univ)]
  exact (hu1.congr h1).union_of_isClosed (hw.congr h2) hP hQ

variable {M : Type u} [TopologicalSpace M]

namespace Pres
variable (P : Pres M)

theorem continuous_of {Y : Type*} [TopologicalSpace Y] {f : M → Y}
    (h : ∀ c, Continuous fun s => f (P.ch c s)) : Continuous f := by
  rw [continuous_iff_isClosed]
  intro A hA
  exact P.weak _ fun c => hA.preimage (h c)

theorem glue {Y : Type*} [TopologicalSpace Y] (a : P.V → Y) (b : P.E → ℝ → Y)
    (hb : ∀ c, ContinuousOn (b c) (Icc 0 1)) (h0 : ∀ c, b c 0 = a (P.a0 c)) (h1 : ∀ c, b c 1 = a (P.a1 c)) :
    ∃ f : M → Y, Continuous f ∧ (∀ v, f (P.vt v) = a v) ∧
      ∀ c, ∀ s ∈ Icc (0:ℝ) 1, f (P.ch c s) = b c s := by
  classical
  have key : ∀ x, ∃ y, (∀ v, x = P.vt v → y = a v) ∧
      ∀ c, ∀ s ∈ Ioo (0:ℝ) 1, x = P.ch c s → y = b c s := by
    intro x
    rcases P.cover x with ⟨v, rfl⟩ | ⟨c, s, hs, rfl⟩
    · refine ⟨a v, fun w hw => by rw [P.vt_inj hw], fun c s hs h => ?_⟩
      exact absurd h.symm (P.ch_ne c s v hs)
    · refine ⟨b c s, fun w hw => absurd hw (P.ch_ne c s w hs), fun c' s' hs' h => ?_⟩
      obtain ⟨rfl, rfl⟩ := P.ch_inj _ _ _ _ hs hs' h
      rfl
  choose f hf1 hf2 using key
  have hf3 : ∀ c, ∀ s ∈ Icc (0:ℝ) 1, f (P.ch c s) = b c s := by
    intro c s hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · subst h
      rw [h0, P.ch0]; exact hf1 _ _ rfl
    rcases eq_or_lt_of_le hs.2 with h' | h'
    · subst h'
      rw [h1, P.ch1]; exact hf1 _ _ rfl
    exact hf2 _ _ _ ⟨h, h'⟩ rfl
  refine ⟨f, P.continuous_of fun c => ?_, fun v => hf1 _ _ rfl, hf3⟩
  have : (fun s => f (P.ch c s)) = fun s => b c (max 0 (min 1 s)) := by
    funext s
    rw [P.clamp]
    exact hf3 _ _ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  rw [this]
  exact (hb c).comp_continuous (by fun_prop)
    fun s => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Half-edges: an edge with a direction. -/
abbrev H := P.E × Bool

def X (h : P.H) (s : ℝ) : M := if h.2 then P.ch h.1 (1 - s) else P.ch h.1 s
def st (h : P.H) : P.V := if h.2 then P.a1 h.1 else P.a0 h.1
def fl (h : P.H) : P.H := (h.1, !h.2)

@[simp] theorem fl_fl (h : P.H) : P.fl (P.fl h) = h := by simp [fl]
theorem fl_ne (h : P.H) : P.fl h ≠ h := by
  intro e
  have := congrArg Prod.snd e
  simp [fl] at this

theorem X_cont (h : P.H) : Continuous (P.X h) := by
  unfold X
  have := P.cont h.1
  split_ifs <;> fun_prop

theorem X_fl (h : P.H) (s : ℝ) : P.X (P.fl h) s = P.X h (1 - s) := by
  rcases h with ⟨c, _ | _⟩ <;> simp [X, fl]

theorem X_zero (h : P.H) : P.X h 0 = P.vt (P.st h) := by
  rcases h with ⟨c, _ | _⟩ <;> simp [X, st, P.ch0, P.ch1]

theorem X_one (h : P.H) : P.X h 1 = P.vt (P.st (P.fl h)) := by
  rw [← X_zero, X_fl]; simp

theorem X_ne (h : P.H) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (v : P.V) : P.X h s ≠ P.vt v := by
  rcases h with ⟨c, _ | _⟩
  · exact P.ch_ne c s v hs
  · exact P.ch_ne c (1 - s) v ⟨by linarith [hs.2], by linarith [hs.1]⟩

theorem X_inj {h h' : P.H} {s s' : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hs' : s' ∈ Ioo (0:ℝ) 1)
    (e : P.X h s = P.X h' s') : (h = h' ∧ s = s') ∨ (h' = P.fl h ∧ s = 1 - s') := by
  have t : 1 - s ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have t' : 1 - s' ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hs'.2], by linarith [hs'.1]⟩
  rcases h with ⟨c, _ | _⟩ <;> rcases h' with ⟨c', _ | _⟩ <;>
    simp only [X, Bool.false_eq_true, if_true, if_false] at e
  · obtain ⟨rfl, rfl⟩ := P.ch_inj _ _ _ _ hs hs' e; simp
  · obtain ⟨rfl, h2⟩ := P.ch_inj _ _ _ _ hs t' e; exact Or.inr ⟨rfl, h2⟩
  · obtain ⟨rfl, h2⟩ := P.ch_inj _ _ _ _ t hs' e; exact Or.inr ⟨rfl, by linarith⟩
  · obtain ⟨rfl, h2⟩ := P.ch_inj _ _ _ _ t t' e; exact Or.inl ⟨rfl, by linarith⟩

theorem X_small {h h' : P.H} {s s' : ℝ} (hs : s ∈ Icc (0:ℝ) (1/4)) (hs' : s' ∈ Icc (0:ℝ) (1/4))
    (e : P.X h s = P.X h' s') : (s = 0 ∧ s' = 0) ∨ (h = h' ∧ s = s') := by
  rcases eq_or_lt_of_le hs.1 with h0 | h0 <;> rcases eq_or_lt_of_le hs'.1 with h0' | h0'
  · exact Or.inl ⟨h0.symm, h0'.symm⟩
  · subst h0
    rw [X_zero] at e
    exact absurd e.symm (P.X_ne h' ⟨h0', by linarith [hs'.2]⟩ _)
  · subst h0'
    rw [X_zero] at e
    exact absurd e (P.X_ne h ⟨h0, by linarith [hs.2]⟩ _)
  · rcases P.X_inj ⟨h0, by linarith [hs.2]⟩ ⟨h0', by linarith [hs'.2]⟩ e with h | h
    · exact Or.inr h
    · exfalso; linarith [hs.2, hs'.2, h.2]

/-- A continuous distance-like function to a vertex. -/
theorem exists_rho (v : P.V) : ∃ ρ : M → ℝ, Continuous ρ ∧ (∀ x, 0 ≤ ρ x ∧ ρ x ≤ 1) ∧
    (∀ x, ρ x = 0 → x = P.vt v) ∧
    ∀ h, P.st h = v → ∀ s ∈ Icc (0:ℝ) (1/4), ρ (P.X h s) = 4 * s := by
  classical
  let a : P.V → ℝ := fun w => if w = v then 0 else 1
  have ha : ∀ w, a w = 0 ∨ a w = 1 := fun w => by by_cases h : w = v <;> simp [a, h]
  let b : P.E → ℝ → ℝ := fun c s => min 1 (min (a (P.a0 c) + 4 * s) (a (P.a1 c) + 4 * (1 - s)))
  obtain ⟨ρ, hc, hv, he⟩ := P.glue a b (fun c => by fun_prop)
    (fun c => by rcases ha (P.a0 c) with h | h <;> rcases ha (P.a1 c) with h' | h' <;> norm_num [b, h, h'])
    (fun c => by rcases ha (P.a0 c) with h | h <;> rcases ha (P.a1 c) with h' | h' <;> norm_num [b, h, h'])
  refine ⟨ρ, hc, ?_, ?_, ?_⟩
  · intro x
    rcases P.cover x with ⟨w, rfl⟩ | ⟨c, s, hs, rfl⟩
    · rw [hv]; rcases ha w with h | h <;> simp [h]
    · rw [he c s ⟨hs.1.le, hs.2.le⟩]
      refine ⟨le_min zero_le_one (le_min ?_ ?_), min_le_left _ _⟩
      · rcases ha (P.a0 c) with h | h <;> rw [h] <;> linarith [hs.1]
      · rcases ha (P.a1 c) with h | h <;> rw [h] <;> linarith [hs.2]
  · intro x hx
    rcases P.cover x with ⟨w, rfl⟩ | ⟨c, s, hs, rfl⟩
    · rw [hv] at hx
      by_cases h : w = v
      · rw [h]
      · simp [a, h] at hx
    · exfalso
      rw [he c s ⟨hs.1.le, hs.2.le⟩] at hx
      have : 0 < b c s := by
        refine lt_min zero_lt_one (lt_min ?_ ?_)
        · rcases ha (P.a0 c) with h | h <;> rw [h] <;> linarith [hs.1]
        · rcases ha (P.a1 c) with h | h <;> rw [h] <;> linarith [hs.2]
      linarith
  · rintro ⟨c, _ | _⟩ hst s ⟨hs0, hs1⟩
    · simp only [st, Bool.false_eq_true, if_false] at hst
      have h0 : a (P.a0 c) = 0 := by simp [a, hst]
      simp only [X, Bool.false_eq_true, if_false]
      rw [he c s ⟨hs0, by linarith⟩]
      simp only [b, h0]
      rw [min_eq_left (a := 0 + 4 * s), min_eq_right] <;>
        rcases ha (P.a1 c) with h | h <;> (try rw [h]) <;> linarith
    · simp only [st, if_true] at hst
      have h0 : a (P.a1 c) = 0 := by simp [a, hst]
      simp only [X, if_true]
      rw [he c (1 - s) ⟨by linarith, by linarith⟩]
      simp only [b, h0]
      rw [min_eq_right (b := 0 + 4 * (1 - (1 - s))), min_eq_right] <;>
        rcases ha (P.a0 c) with h | h <;> (try rw [h]) <;> linarith

/-- The coordinate along a half-edge near its start. -/
theorem exists_theta (h : P.H) : ∃ θ : M → ℝ, Continuous θ ∧
    ∀ s ∈ Icc (0:ℝ) (1/4), θ (P.X h s) = s := by
  classical
  let b : P.E → ℝ → ℝ := fun c s => if c = h.1 then min s (1 - s) else 0
  obtain ⟨ρ, hc, hv, he⟩ := P.glue (fun _ => 0) b
    (fun c => by by_cases h' : c = h.1 <;> simp only [b, h', if_true, if_false] <;> fun_prop)
    (fun c => by by_cases h' : c = h.1 <;> simp [b, h'])
    (fun c => by by_cases h' : c = h.1 <;> simp [b, h'])
  refine ⟨ρ, hc, ?_⟩
  rcases h with ⟨c, _ | _⟩ <;> rintro s ⟨h0, h1⟩
  · simp only [X, Bool.false_eq_true, if_false]
    rw [he c s ⟨h0, by linarith⟩]
    simp only [b, if_true]
    exact min_eq_left (by linarith)
  · simp only [X, if_true]
    rw [he c (1 - s) ⟨by linarith, by linarith⟩]
    simp only [b, if_true]
    rw [min_eq_right (by linarith)]; ring

theorem isOpen_X_image (h : P.H) {U : Set ℝ} (hU : IsOpen U) (hU1 : U ⊆ Ioo 0 1) :
    IsOpen (P.X h '' U) := by
  rw [← isClosed_compl_iff]
  refine P.weak _ fun c => ?_
  rw [preimage_compl, isClosed_compl_iff]
  by_cases hc : c = h.1
  · subst hc
    have : P.ch h.1 ⁻¹' (P.X h '' U) =
        if h.2 then (fun s => 1 - s) ⁻¹' U else U := by
      ext s
      constructor
      · rintro ⟨t, ht, e⟩
        have h01 : s ∈ Ioo (0:ℝ) 1 := by
          rw [P.clamp] at e
          have hm : max 0 (min 1 s) ∈ Icc (0:ℝ) 1 :=
            ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
          by_contra hs
          have : max 0 (min 1 s) = 0 ∨ max 0 (min 1 s) = 1 := by
            rw [mem_Ioo, not_and_or, not_lt, not_lt] at hs
            rcases hs with hs | hs
            · left; rw [max_eq_left]; exact (min_le_right _ _).trans hs
            · right; rw [min_eq_left hs]; simp
          rcases this with h | h <;> rw [h] at e
          · rw [P.ch0] at e; exact P.X_ne _ (hU1 ht) _ e
          · rw [P.ch1] at e; exact P.X_ne _ (hU1 ht) _ e
        have e' : P.X h t = P.X (h.1, false) s := e
        rcases P.X_inj (hU1 ht) h01 e' with ⟨h1, rfl⟩ | ⟨h1, h2⟩
        · rw [h1]; simpa using ht
        · have : h.2 = true := by
            have := congrArg Prod.snd h1; simpa [fl] using this
          rw [if_pos this]
          change 1 - s ∈ U
          rwa [← h2]
      · intro hs
        rcases h with ⟨c, _ | _⟩
        · exact ⟨s, by simpa using hs, rfl⟩
        · exact ⟨1 - s, by simpa using hs, by simp [X]⟩
    rw [this]
    split_ifs
    · exact hU.preimage (by fun_prop)
    · exact hU
  · have : P.ch c ⁻¹' (P.X h '' U) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro s ⟨t, ht, e⟩
      rw [P.clamp] at e
      have hm : max 0 (min 1 s) ∈ Icc (0:ℝ) 1 :=
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      rcases eq_or_lt_of_le hm.1 with h0 | h0
      · rw [← h0, P.ch0] at e; exact P.X_ne _ (hU1 ht) _ e
      rcases eq_or_lt_of_le hm.2 with h1 | h1
      · rw [h1, P.ch1] at e; exact P.X_ne _ (hU1 ht) _ e
      have e' : P.X h t = P.X (c, false) (max 0 (min 1 s)) := e
      rcases P.X_inj (hU1 ht) ⟨h0, h1⟩ e' with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hc (congrArg Prod.fst h1).symm
      · exact hc (congrArg Prod.fst h1)
    rw [this]; exact isOpen_empty

end Pres

/-- The local data at a branch point. -/
structure Tripod (M : Type u) [TopologicalSpace M] where
  e : ℝ → M
  f : ℝ → M
  g : ℝ → M
  ec : Continuous e
  fc : Continuous f
  gc : Continuous g
  f0 : f 0 = e 0
  g0 : g 0 = e 0
  ρ : M → ℝ
  ρc : Continuous ρ
  ρ01 : ∀ x, 0 ≤ ρ x ∧ ρ x ≤ 1
  ρ0 : ∀ x y, ρ x = 0 → ρ y = 0 → x = y
  ρe : ∀ s ∈ Icc (0:ℝ) (1/4), ρ (e s) = 4 * s
  ρf : ∀ s ∈ Icc (0:ℝ) (1/4), ρ (f s) = 4 * s
  ρg : ∀ s ∈ Icc (0:ℝ) (1/4), ρ (g s) = 4 * s
  ef : ∀ s ∈ Icc (0:ℝ) (1/4), ∀ s' ∈ Icc (0:ℝ) (1/4), e s = f s' → s = 0 ∧ s' = 0
  eg : ∀ s ∈ Icc (0:ℝ) (1/4), ∀ s' ∈ Icc (0:ℝ) (1/4), e s = g s' → s = 0 ∧ s' = 0
  fg : ∀ s ∈ Icc (0:ℝ) (1/4), ∀ s' ∈ Icc (0:ℝ) (1/4), f s = g s' → s = 0 ∧ s' = 0
  θ : M → ℝ
  θc : Continuous θ
  θe : ∀ s ∈ Icc (0:ℝ) (1/4), θ (e s) = s
  A : Set M
  hA : A = e '' Icc 0 (1/4)
  Ac : IsClosed A
  N : Set M
  Nc : IsClosed N
  AN : ∀ x, x ∈ A ∨ x ∈ N
  ANi : ∀ x, x ∈ A → x ∈ N → θ x = 0 ∨ θ x = 1/4

theorem Pres.exists_tripod [T2Space M] (P : Pres M) (e f g : P.H) (hf : P.st f = P.st e) (hg : P.st g = P.st e)
    (h1 : e ≠ f) (h2 : e ≠ g) (h3 : f ≠ g) : Nonempty (Tripod M) := by
  obtain ⟨ρ, ρc, ρ01, ρ0, ρX⟩ := P.exists_rho (P.st e)
  obtain ⟨θ, θc, θe⟩ := P.exists_theta e
  refine ⟨⟨P.X e, P.X f, P.X g, P.X_cont e, P.X_cont f, P.X_cont g, by simp [P.X_zero, hf],
    by simp [P.X_zero, hg], ρ, ρc, ρ01, fun x y hx hy => (ρ0 x hx).trans (ρ0 y hy).symm,
    ρX e rfl, ρX f hf, ρX g hg, ?_, ?_, ?_, θ, θc, θe, P.X e '' Icc 0 (1/4), rfl,
    (isCompact_Icc.image (P.X_cont e)).isClosed, (P.X e '' Ioo 0 (1/4))ᶜ, ?_, ?_, ?_⟩⟩
  · intro s hs s' hs' h
    exact (P.X_small hs hs' h).resolve_right fun h => h1 h.1
  · intro s hs s' hs' h
    exact (P.X_small hs hs' h).resolve_right fun h => h2 h.1
  · intro s hs s' hs' h
    exact (P.X_small hs hs' h).resolve_right fun h => h3 h.1
  · exact (P.isOpen_X_image e isOpen_Ioo (Ioo_subset_Ioo le_rfl (by norm_num))).isClosed_compl
  · intro x
    by_cases h : x ∈ P.X e '' Ioo 0 (1/4)
    · exact Or.inl (image_mono Ioo_subset_Icc_self h)
    · exact Or.inr h
  · rintro _ ⟨s, hs, rfl⟩ h
    rw [θe s hs]
    by_contra hn
    push Not at hn
    exact h ⟨s, ⟨lt_of_le_of_ne hs.1 hn.1.symm, lt_of_le_of_ne hs.2 hn.2⟩, rfl⟩

end MO277699

end

/-! ## Adding a point near a branch point -/

section

open Set Topology OMA.S_mo_277699
namespace MO277699
variable {M : Type u} [TopologicalSpace M]

namespace Tripod
variable (T : Tripod M)

noncomputable def ell (p : ℝ) : M := if 0 ≤ p then T.e p else T.f (-p)
noncomputable def lam (p : ℝ) : M := if 0 ≤ p then T.e p else T.g (-p)

theorem ell_cont : Continuous T.ell := by
  have := T.ec; have := T.fc
  refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) ?_
  rintro x rfl; simp [T.f0]

theorem lam_cont : Continuous T.lam := by
  have := T.ec; have := T.gc
  refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) ?_
  rintro x rfl; simp [T.g0]

theorem rho_ell {p : ℝ} (hp : |p| ≤ 1/4) : T.ρ (T.ell p) = 4 * |p| := by
  rw [abs_le] at hp
  unfold ell
  split_ifs with h
  · rw [T.ρe p ⟨h, hp.2⟩, abs_of_nonneg h]
  · push Not at h
    rw [T.ρf (-p) ⟨by linarith, by linarith⟩, abs_of_neg h]

theorem rho_lam {p : ℝ} (hp : |p| ≤ 1/4) : T.ρ (T.lam p) = 4 * |p| := by
  rw [abs_le] at hp
  unfold lam
  split_ifs with h
  · rw [T.ρe p ⟨h, hp.2⟩, abs_of_nonneg h]
  · push Not at h
    rw [T.ρg (-p) ⟨by linarith, by linarith⟩, abs_of_neg h]

theorem ell_ne_lam {p q : ℝ} (hp : |p| ≤ 1/4) (hq : |q| ≤ 1/4) (h : T.ell p = T.lam q) :
    p = q ∧ 0 ≤ p := by
  rw [abs_le] at hp hq
  unfold ell lam at h
  split_ifs at h with h1 h2 h2
  · have := congrArg T.θ h
    rw [T.θe p ⟨h1, hp.2⟩, T.θe q ⟨h2, hq.2⟩] at this
    exact ⟨this, h1⟩
  · push Not at h2
    have := (T.eg p ⟨h1, hp.2⟩ (-q) ⟨by linarith, by linarith⟩ h).2
    linarith
  · push Not at h1
    have := (T.ef q ⟨h2, hq.2⟩ (-p) ⟨by linarith, by linarith⟩ h.symm).2
    linarith
  · push Not at h1 h2
    have := (T.fg (-p) ⟨by linarith, by linarith⟩ (-q) ⟨by linarith, by linarith⟩ h).2
    linarith

def act (x : M) (r : ℝ) : Prop := x ∈ T.A ∧ T.θ x ≤ r

theorem mem_A {x : M} (h : x ∈ T.A) : T.θ x ∈ Icc (0:ℝ) (1/4) ∧ T.e (T.θ x) = x := by
  rw [T.hA] at h
  obtain ⟨s, hs, rfl⟩ := h
  rw [T.θe s hs]; exact ⟨hs, rfl⟩

open Classical in
noncomputable def mv (u : ℝ) (x : M) (r : ℝ) : M :=
  if T.act x r then T.ell ((1 - u) * (4 * (T.θ x ^ 2 / r) - 3 * T.θ x) + u * T.θ x) else x

open Classical in
noncomputable def dv (x : M) (r : ℝ) : ℝ :=
  if T.act x r then 4 * (T.θ x ^ 2 / r) - 4 * T.θ x else 0

theorem w_facts {t r : ℝ} (hr : 0 < r) (h0 : 0 ≤ t) (h1 : t ≤ r) :
    0 ≤ t ^ 2 / r ∧ t ^ 2 / r ≤ t ∧ 0 ≤ 4 * (t ^ 2 / r) - 4 * t + r := by
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ hr]; nlinarith
  · have : 4 * (t ^ 2 / r) - 4 * t + r = (2 * t - r) ^ 2 / r := by field_simp; ring
    rw [this]; positivity

theorem glue_act {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {y : X → M} {r : X → ℝ}
    (hy : Continuous y) (hr : Continuous r) (h1 : ∀ p, r p ≤ 1/8)
    {F u w : X → Y} (hu : Continuous u) (hw : Continuous w) (hF : ∀ p, T.act (y p) (r p) → F p = u p)
    (hF' : ∀ p, ¬ T.act (y p) (r p) → F p = w p)
    (hz : ∀ p, T.act (y p) (r p) → T.θ (y p) = 0 → u p = w p)
    (he : ∀ p, T.act (y p) (r p) → T.θ (y p) = r p → u p = w p) : Continuous F := by
  have hθ := T.θc
  refine continuous_glue2 (P := {p | T.act (y p) (r p)}) (Q := {p | y p ∈ T.N} ∪ {p | r p ≤ T.θ (y p)})
    ((T.Ac.preimage hy).inter (isClosed_le (by fun_prop) hr))
    ((T.Nc.preimage hy).union (isClosed_le hr (by fun_prop))) ?_ hu.continuousOn hw.continuousOn hF ?_
  · intro p
    by_cases h : T.act (y p) (r p)
    · exact Or.inl h
    · right
      rcases T.AN (y p) with h' | h'
      · right
        by_contra h2
        exact h ⟨h', (not_le.1 h2).le⟩
      · exact Or.inl h'
  · intro p hp
    by_cases h : T.act (y p) (r p)
    · rw [hF p h]
      rcases hp with hp | hp
      · rcases T.ANi _ h.1 hp with h2 | h2
        · exact hz p h h2
        · have := h.2; have := h1 p; linarith
      · exact he p h (le_antisymm h.2 hp)
    · exact hF' p h

theorem mv_cont {X : Type*} [TopologicalSpace X] {y : X → M} {r u : X → ℝ}
    (hy : Continuous y) (hr : Continuous r) (hu : Continuous u) (h0 : ∀ p, 0 < r p) (h1 : ∀ p, r p ≤ 1/8) :
    Continuous fun p => T.mv (u p) (y p) (r p) := by
  have hθ := T.θc
  have hne : ∀ p, r p ≠ 0 := fun p => (h0 p).ne'
  have hl := T.ell_cont
  refine T.glue_act hy hr h1 (u := fun p => T.ell ((1 - u p) * (4 * (T.θ (y p) ^ 2 / r p) - 3 * T.θ (y p)) + u p * T.θ (y p)))
    (w := y) (hl.comp ?_) hy (fun p h => if_pos h) (fun p h => if_neg h) ?_ ?_
  · have : Continuous fun p => T.θ (y p) ^ 2 / r p := Continuous.div (by fun_prop) hr hne
    fun_prop
  · intro p h hz
    have := (T.mem_A h.1).2
    rw [hz] at this
    simp only [hz]
    rw [← this]; simp [ell]
  · intro p h hz
    have := (T.mem_A h.1).2
    rw [hz] at this
    simp only [hz]
    have e : (1 - u p) * (4 * (r p ^ 2 / r p) - 3 * r p) + u p * r p = r p := by
      have := hne p
      field_simp; ring
    rw [e, ell, if_pos (h0 p).le, this]

theorem dv_cont {X : Type*} [TopologicalSpace X] {y : X → M} {r : X → ℝ}
    (hy : Continuous y) (hr : Continuous r) (h0 : ∀ p, 0 < r p) (h1 : ∀ p, r p ≤ 1/8) :
    Continuous fun p => T.dv (y p) (r p) := by
  have hθ := T.θc
  have hne : ∀ p, r p ≠ 0 := fun p => (h0 p).ne'
  refine T.glue_act hy hr h1 (u := fun p => 4 * (T.θ (y p) ^ 2 / r p) - 4 * T.θ (y p))
    (w := fun _ => 0) ?_ continuous_const (fun p h => if_pos h) (fun p h => if_neg h) ?_ ?_
  · have : Continuous fun p => T.θ (y p) ^ 2 / r p := Continuous.div (by fun_prop) hr hne
    fun_prop
  · intro p h hz; simp [hz]
  · intro p h hz
    simp only [hz]
    have := hne p
    field_simp; ring

variable {n : ℕ}

noncomputable def rad (c : Fin n → M) : ℝ :=
  (1/8) * ∏ i, ∏ j, if i = j then 1 else max (T.ρ (c i)) (T.ρ (c j))

theorem rad_cont : Continuous fun c : Fin n → M => T.rad c := by
  have := T.ρc
  unfold rad
  refine continuous_const.mul (continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => ?_)
  split_ifs
  · exact continuous_const
  · fun_prop

theorem fac (c : Fin n → M) (hc : Function.Injective c) (i j : Fin n) (h : i ≠ j) :
    0 < max (T.ρ (c i)) (T.ρ (c j)) := by
  rcases lt_or_eq_of_le (T.ρ01 (c i)).1 with h1 | h1
  · exact lt_max_of_lt_left h1
  rcases lt_or_eq_of_le (T.ρ01 (c j)).1 with h2 | h2
  · exact lt_max_of_lt_right h2
  exact absurd (hc (T.ρ0 _ _ h1.symm h2.symm)) h

theorem rad_pos (c : Fin n → M) (hc : Function.Injective c) : 0 < T.rad c := by
  classical
  unfold rad
  refine mul_pos (by norm_num) (Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => ?_)
  split_ifs with h
  · exact one_pos
  · exact T.fac c hc i j h

theorem rad_le_aux (c : Fin n → M) (i j : Fin n) :
    0 ≤ (if i = j then 1 else max (T.ρ (c i)) (T.ρ (c j))) ∧
    (if i = j then 1 else max (T.ρ (c i)) (T.ρ (c j))) ≤ 1 := by
  split_ifs
  · simp
  · exact ⟨le_max_of_le_left (T.ρ01 _).1, max_le (T.ρ01 _).2 (T.ρ01 _).2⟩

theorem rad_le (c : Fin n → M) : T.rad c ≤ 1/8 := by
  classical
  have : ∏ i, ∏ j, (if i = j then 1 else max (T.ρ (c i)) (T.ρ (c j))) ≤ 1 :=
    Finset.prod_le_one (fun i _ => Finset.prod_nonneg fun j _ => (T.rad_le_aux c i j).1)
      fun i _ => Finset.prod_le_one (fun j _ => (T.rad_le_aux c i j).1) fun j _ => (T.rad_le_aux c i j).2
  unfold rad
  linarith

theorem rad_le' (c : Fin n → M) (i j : Fin n) (h : i ≠ j) :
    8 * T.rad c ≤ max (T.ρ (c i)) (T.ρ (c j)) := by
  classical
  have h1 : ∏ i, ∏ j, (if i = j then 1 else max (T.ρ (c i)) (T.ρ (c j))) ≤
      ∏ j, (if i = j then 1 else max (T.ρ (c i)) (T.ρ (c j))) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    refine mul_le_of_le_one_right (Finset.prod_nonneg fun j _ => (T.rad_le_aux c i j).1) ?_
    exact Finset.prod_le_one (fun i _ => Finset.prod_nonneg fun j _ => (T.rad_le_aux c i j).1)
      fun i _ => Finset.prod_le_one (fun j _ => (T.rad_le_aux c i j).1) fun j _ => (T.rad_le_aux c i j).2
  have h2 : ∏ j, (if i = j then 1 else max (T.ρ (c i)) (T.ρ (c j))) ≤ max (T.ρ (c i)) (T.ρ (c j)) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), if_neg h]
    refine mul_le_of_le_one_right (le_max_of_le_left (T.ρ01 _).1) ?_
    exact Finset.prod_le_one (fun j _ => (T.rad_le_aux c i j).1) fun j _ => (T.rad_le_aux c i j).2
  unfold rad
  linarith

theorem far (c : Fin n → M) (hc : Function.Injective c) {i j : Fin n} (h : i ≠ j)
    (hi : T.ρ (c i) ≤ 4 * T.rad c) : 8 * T.rad c ≤ T.ρ (c j) := by
  have h1 := T.rad_le' c i j h
  have h2 := T.rad_pos c hc
  rcases le_max_iff.1 h1 with h3 | h3
  · linarith
  · exact h3

theorem rad_perm (c : Fin n → M) (σ : Equiv.Perm (Fin n)) : T.rad (fun i => c (σ i)) = T.rad c := by
  classical
  unfold rad
  congr 1
  refine Fintype.prod_equiv σ _ _ fun i => Fintype.prod_equiv σ _ _ fun j => ?_
  simp [σ.injective.eq_iff]

theorem act_rho {x : M} {r : ℝ} (h : T.act x r) : T.ρ x ≤ 4 * r := by
  obtain ⟨h1, h2⟩ := T.mem_A h.1
  rw [← h2, T.ρe _ h1]; linarith [h.2]

theorem mv_bound {x : M} {r u : ℝ} (hr : 0 < r) (hu : u ∈ Icc (0:ℝ) 1) (h : T.act x r) :
    |(1 - u) * (4 * (T.θ x ^ 2 / r) - 3 * T.θ x) + u * T.θ x| ≤ r := by
  obtain ⟨h1, h2⟩ := T.mem_A h.1
  obtain ⟨a, b, c⟩ := w_facts hr h1.1 h.2
  have h3 := h.2
  rw [abs_le]
  constructor <;> nlinarith [hu.1, hu.2, h1.1]

theorem mv_inj (c : Fin n → M) (hc : Function.Injective c) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    Function.Injective fun i => T.mv u (c i) (T.rad c) := by
  have hr := T.rad_pos c hc
  have hr' := T.rad_le c
  have key : ∀ i j, i ≠ j → T.act (c i) (T.rad c) → T.mv u (c i) (T.rad c) ≠ T.mv u (c j) (T.rad c) := by
    intro i j hij hi e
    have h1 := T.far c hc hij (T.act_rho hi)
    have h2 : ¬ T.act (c j) (T.rad c) := fun h => by have := T.act_rho h; linarith
    rw [mv, mv, if_pos hi, if_neg h2] at e
    have h3 := T.mv_bound hr hu hi
    have h4 := T.rho_ell (h3.trans (by linarith))
    rw [e] at h4
    linarith
  intro i j e
  by_contra hij
  by_cases hi : T.act (c i) (T.rad c)
  · exact key i j hij hi e
  by_cases hj : T.act (c j) (T.rad c)
  · exact key j i (Ne.symm hij) hj e.symm
  simp only [mv, if_neg hi, if_neg hj] at e
  exact hij (hc e)

/-- The position of the additional point. -/
noncomputable def pos (c : Fin n → M) : M := T.lam (T.rad c / 2 + ∑ i, T.dv (c i) (T.rad c))

theorem pos_ne (c : Fin n → M) (hc : Function.Injective c) (j : Fin n) :
    T.pos c ≠ T.mv 0 (c j) (T.rad c) := by
  have hr := T.rad_pos c hc
  have hr' := T.rad_le c
  intro e
  by_cases h : ∃ i, T.act (c i) (T.rad c)
  · obtain ⟨i, hi⟩ := h
    have hf : ∀ k, k ≠ i → ¬ T.act (c k) (T.rad c) := fun k hk h => by
      have := T.act_rho h
      have := T.far c hc (Ne.symm hk) (T.act_rho hi)
      linarith
    have hs : ∑ k, T.dv (c k) (T.rad c) = T.dv (c i) (T.rad c) :=
      Finset.sum_eq_single i (fun k _ hk => if_neg (hf k hk)) (by simp)
    obtain ⟨h1, h2⟩ := T.mem_A hi.1
    obtain ⟨a, b, d⟩ := w_facts hr h1.1 hi.2
    have hi2 := hi.2
    rw [pos, hs, dv, if_pos hi] at e
    set t := T.θ (c i)
    have hq : |T.rad c / 2 + (4 * (t ^ 2 / T.rad c) - 4 * t)| ≤ T.rad c := by
      rw [abs_le]; constructor <;> linarith
    by_cases hj : j = i
    · subst hj
      rw [mv, if_pos hi] at e
      have h3 := T.mv_bound hr ⟨le_rfl, zero_le_one⟩ hi
      obtain ⟨h4, h5⟩ := T.ell_ne_lam (h3.trans (by linarith)) (hq.trans (by linarith)) e.symm
      change (1 - 0) * (4 * (t ^ 2 / T.rad c) - 3 * t) + 0 * t = _ at h4
      change 0 ≤ (1 - 0) * (4 * (t ^ 2 / T.rad c) - 3 * t) + 0 * t at h5
      have h6 : t = T.rad c / 2 := by linarith
      rw [h6] at h5
      have : (T.rad c / 2) ^ 2 / T.rad c = T.rad c / 4 := by field_simp; ring
      rw [this] at h5
      linarith
    · rw [mv, if_neg (hf j hj)] at e
      have h3 := T.rho_lam (hq.trans (by linarith))
      rw [e] at h3
      have := T.far c hc (Ne.symm hj) (T.act_rho hi)
      linarith
  · push Not at h
    have hs : ∑ k, T.dv (c k) (T.rad c) = 0 := Finset.sum_eq_zero fun k _ => if_neg (h k)
    rw [pos, hs, mv, if_neg (h j), add_zero, lam, if_pos (by linarith)] at e
    refine h j ?_
    rw [← e]
    have h8 : T.rad c / 2 ∈ Icc (0:ℝ) (1/4) := ⟨by linarith, by linarith⟩
    refine ⟨by rw [T.hA]; exact ⟨_, h8, rfl⟩, ?_⟩
    rw [T.θe _ h8]; linarith

/-- The section: add a point. -/
noncomputable def sec (c : OrderedConfig n M) : OrderedConfig (n + 1) M :=
  ⟨Fin.cons (T.pos c.1) fun i => T.mv 0 (c.1 i) (T.rad c.1), by
    rw [Fin.cons_injective_iff]
    refine ⟨?_, T.mv_inj c.1 c.2 ⟨le_rfl, zero_le_one⟩⟩
    rintro ⟨j, hj⟩
    exact T.pos_ne c.1 c.2 j hj.symm⟩

theorem radc : Continuous fun c : OrderedConfig n M => T.rad c.1 := T.rad_cont.comp continuous_subtype_val

theorem sec_cont : Continuous (T.sec (n := n)) := by
  refine Continuous.subtype_mk ?_ _
  rw [continuous_pi_iff]
  have h0 := fun c : OrderedConfig n M => T.rad_pos c.1 c.2
  have h1 := fun c : OrderedConfig n M => T.rad_le c.1
  have hr := T.radc (n := n)
  have hy : ∀ i, Continuous fun c : OrderedConfig n M => c.1 i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [Fin.cons_zero]
    refine T.lam_cont.comp ((hr.div_const 2).add (continuous_finsetSum _ fun i _ => ?_))
    exact T.dv_cont (hy i) hr h0 h1
  · simp only [Fin.cons_succ]
    exact T.mv_cont (hy i) hr continuous_const h0 h1

/-- Forget the additional point. -/
def forget (c : OrderedConfig (n + 1) M) : OrderedConfig n M :=
  ⟨fun i => c.1 i.succ, fun _ _ h => Fin.succ_injective _ (c.2 h)⟩

theorem forget_cont : Continuous (forget (M := M) (n := n)) :=
  Continuous.subtype_mk (continuous_pi fun i : Fin n =>
    (continuous_apply (A := fun _ : Fin (n + 1) => M) i.succ).comp continuous_subtype_val) _

/-- Adding a point and forgetting it is homotopic to the identity. -/
noncomputable def hom : ContinuousMap.Homotopy (⟨fun c => forget (T.sec (n := n) c), forget_cont.comp T.sec_cont⟩ :
    C(OrderedConfig n M, OrderedConfig n M)) (ContinuousMap.id _) where
  toFun p := ⟨fun i => T.mv p.1 (p.2.1 i) (T.rad p.2.1), T.mv_inj _ p.2.2 p.1.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact T.mv_cont ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))
      (T.radc.comp continuous_snd) (by fun_prop) (fun p => T.rad_pos _ p.2.2) fun p => T.rad_le _
  map_zero_left c := by
    apply Subtype.ext; funext i
    simp [forget, sec]
  map_one_left c := by
    apply Subtype.ext; funext i
    simp only [mv, ContinuousMap.id_apply]
    split_ifs with h
    · obtain ⟨h1, h2⟩ := T.mem_A h.1
      simp only [Icc.coe_one, sub_self, zero_mul, one_mul, zero_add, ell, if_pos h1.1, h2]
    · rfl

end Tripod
end MO277699

end

/-! ## Adding a point is injective on braid groups -/

section

open Set Topology OMA.S_mo_277699
open scoped unitInterval
namespace MO277699

theorem pi1_injective {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (x : X)
    (h : ∀ γ : Path x x, (γ.map f.continuous).Homotopic (Path.refl (f x)) → γ.Homotopic (Path.refl x)) :
    Function.Injective (FundamentalGroup.map f x) := by
  rw [injective_iff_map_eq_one]
  intro a ha
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
  exact Path.Homotopic.Quotient.eq.2 (h γ (Path.Homotopic.Quotient.eq.1 ha))

theorem loop_lift {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X} (cov : IsCoveringMap p)
    {x y : X} (γ : Path x y) (a : E) (ha : p a = x) : ∃ b, ∃ Γ : Path a b, ∀ t, p (Γ t) = γ t := by
  have h0 : γ.toContinuousMap 0 = p a := γ.source.trans ha.symm
  refine ⟨cov.liftPath γ.toContinuousMap a h0 1, ⟨cov.liftPath γ.toContinuousMap a h0, cov.liftPath_zero _ _ _, rfl⟩, ?_⟩
  intro t
  exact congrFun (cov.liftPath_lifts γ.toContinuousMap a h0) t

theorem null_lift {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X} (cov : IsCoveringMap p)
    {x : X} (γ : Path x x) {a b : E} (Γ : Path a b) (h : ∀ t, p (Γ t) = γ t)
    (hγ : γ.Homotopic (Path.refl x)) : ∃ e : b = a, (Γ.cast rfl e.symm).Homotopic (Path.refl a) := by
  have ha : p a = x := by rw [← Γ.source, h, γ.source]
  have h0 : γ.toContinuousMap 0 = p a := γ.source.trans ha.symm
  have h1 : (Path.refl x).toContinuousMap 0 = p a := ha.symm
  have e1 : Γ.toContinuousMap = cov.liftPath γ.toContinuousMap a h0 :=
    (cov.eq_liftPath_iff' _).2 ⟨funext h, Γ.source⟩
  have e2 : (Path.refl a).toContinuousMap = cov.liftPath (Path.refl x).toContinuousMap a h1 :=
    (cov.eq_liftPath_iff' _).2 ⟨funext fun _ => ha, rfl⟩
  have key := cov.homotopicRel_liftPath hγ a h0 h1
  rw [← e1, ← e2] at key
  have e : b = a := by
    have := key.some.fst_eq_snd (x := (1 : I)) (Or.inr rfl)
    exact Γ.target.symm.trans this
  exact ⟨e, key⟩

theorem null_of_homotopic_id {X : Type*} [TopologicalSpace X] {f : C(X, X)} (F : f.Homotopy (ContinuousMap.id X))
    {a : X} (Γ : Path a a) (h : (Γ.map f.continuous).Homotopic (Path.refl (f a))) :
    Γ.Homotopic (Path.refl a) := by
  have key := Path.Homotopic.map_trans_evalAt F Γ
  rw [← Path.Homotopic.Quotient.eq] at key h ⊢
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans] at key
  have h' : Path.Homotopic.Quotient.mk (Γ.map (map_continuous f)) = .refl _ := h
  rw [h', Path.Homotopic.Quotient.refl_trans] at key
  have key : Path.Homotopic.Quotient.mk (F.evalAt a) =
    (Path.Homotopic.Quotient.mk (F.evalAt a)).trans (Path.Homotopic.Quotient.mk Γ) := key
  have h3 : (Path.Homotopic.Quotient.mk (F.evalAt a)).symm.trans (Path.Homotopic.Quotient.mk (F.evalAt a)) =
    (Path.Homotopic.Quotient.mk (F.evalAt a)).symm.trans
      ((Path.Homotopic.Quotient.mk (F.evalAt a)).trans (Path.Homotopic.Quotient.mk Γ)) := congrArg _ key
  rw [Path.Homotopic.Quotient.symm_trans, ← Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans] at h3
  exact h3.symm

variable {M : Type u} [TopologicalSpace M] {n : ℕ}

/-- The class of an ordered configuration. -/
def cl (c : OrderedConfig n M) : UnorderedConfig n M := Quotient.mk (relabelSetoid n M) c

theorem cl_cont : Continuous (cl (M := M) (n := n)) := continuous_quotient_mk'

omit [TopologicalSpace M] in
theorem cl_eq {a b : OrderedConfig n M} : cl a = cl b ↔ ∃ s : Equiv.Perm (Fin n), ∀ j, a.1 j = b.1 (s j) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

omit [TopologicalSpace M] in
theorem cl_surj (x : UnorderedConfig n M) : ∃ a, cl a = x := Quotient.exists_rep x

abbrev permAct : MulAction (Equiv.Perm (Fin n)) (OrderedConfig n M) where
  smul s c := ⟨fun i => c.1 (s⁻¹ i), fun _ _ h => s⁻¹.injective (c.2 h)⟩
  one_smul c := rfl
  mul_smul s τ c := by
    apply Subtype.ext; funext i
    change c.1 ((s * τ)⁻¹ i) = c.1 (τ⁻¹ (s⁻¹ i))
    rw [mul_inv_rev]; rfl

theorem cl_covering [T2Space M] : IsCoveringMap (cl (M := M) (n := n)) := by
  let _ := permAct (M := M) (n := n)
  have hs : ∀ (s : Equiv.Perm (Fin n)) (c : OrderedConfig n M) i, (s • c).1 i = c.1 (s⁻¹ i) := fun _ _ _ => rfl
  have hq : IsQuotientCoveringMap (cl (M := M) (n := n)) (Equiv.Perm (Fin n)) := by
    refine { (isQuotientMap_quotient_mk' : IsQuotientMap (Quotient.mk (relabelSetoid n M))) with
      continuous_const_smul := ?_, apply_eq_iff_mem_orbit := ?_, disjoint := ?_ }
    · intro s
      refine Continuous.subtype_mk (continuous_pi fun i : Fin n => ?_) _
      exact (continuous_apply (A := fun _ : Fin n => M) (s⁻¹ i)).comp continuous_subtype_val
    · intro a b
      rw [cl_eq, MulAction.mem_orbit_iff]
      constructor
      · rintro ⟨s, h⟩
        refine ⟨s⁻¹, Subtype.ext (funext fun i => ?_)⟩
        rw [hs, inv_inv, h]
      · rintro ⟨s, h⟩
        exact ⟨s⁻¹, fun j => by rw [← h, hs]⟩
    · intro c
      obtain ⟨V, hV, hd⟩ := (Set.finite_range c.1).t2_separation
      refine ⟨{d | ∀ i, d.1 i ∈ V (c.1 i)}, ?_, ?_⟩
      · refine IsOpen.mem_nhds ?_ fun i => (hV _).1
        simp only [ofPred_forall]
        exact isOpen_iInter_of_finite fun i =>
          (hV _).2.preimage ((continuous_apply (A := fun _ : Fin n => M) i).comp continuous_subtype_val)
      · rintro s ⟨_, ⟨d, hd1, rfl⟩, hd2⟩
        rw [← inv_eq_one]
        ext i
        by_contra hne
        have h1 : d.1 (s⁻¹ i) ∈ V (c.1 i) := hd2 i
        have h2 : d.1 (s⁻¹ i) ∈ V (c.1 (s⁻¹ i)) := hd1 _
        refine Set.disjoint_left.1 (hd (mem_range_self i) (mem_range_self (s⁻¹ i)) fun e => hne ?_) h1 h2
        rw [← c.2 e]; rfl
  exact hq.isCoveringMap

namespace Tripod
variable (T : Tripod M)

theorem sec_perm (a b : OrderedConfig n M) (h : cl a = cl b) : cl (T.sec a) = cl (T.sec b) := by
  obtain ⟨s, hs⟩ := cl_eq.1 h
  have ha : a.1 = fun i => b.1 (s i) := funext hs
  rw [cl_eq]
  refine ⟨Equiv.Perm.decomposeFin.symm (0, s), ?_⟩
  have hr : T.rad a.1 = T.rad b.1 := by rw [ha]; exact T.rad_perm b.1 s
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [Equiv.Perm.decomposeFin_symm_apply_zero]
    simp only [sec, Fin.cons_zero, pos, hr]
    congr 2
    exact Fintype.sum_equiv s _ _ fun i => by rw [hs]
  · rw [Equiv.Perm.decomposeFin_symm_apply_succ]
    simp [sec, hr, hs]

/-- Adding a point, on unordered configurations. -/
noncomputable def add : C(UnorderedConfig n M, UnorderedConfig (n + 1) M) where
  toFun := Quotient.lift (fun c => cl (T.sec c)) fun a b h => T.sec_perm a b (Quotient.sound h)
  continuous_toFun := (cl_cont.comp T.sec_cont).quotient_lift _

theorem add_cl (c : OrderedConfig n M) : T.add (cl c) = cl (T.sec c) := rfl

theorem add_injective [T2Space M] (x : UnorderedConfig n M) :
    Function.Injective (FundamentalGroup.map (T.add (n := n)) x) := by
  refine pi1_injective _ _ fun γ hγ => ?_
  obtain ⟨a, rfl⟩ := cl_surj x
  obtain ⟨b, Γ, hΓ⟩ := loop_lift cl_covering γ a rfl
  obtain ⟨e, he⟩ := null_lift cl_covering (γ.map T.add.continuous) (Γ.map T.sec_cont)
    (fun t => by
      change cl (T.sec (Γ t)) = T.add (γ t)
      rw [← hΓ, add_cl]) hγ
  have hab : b = a := by
    have h1 : cl b = cl a := by rw [← Γ.target, hΓ, γ.target]
    obtain ⟨s, hs⟩ := cl_eq.1 h1
    have hb : b.1 = fun i => a.1 (s i) := funext hs
    have hr : T.rad b.1 = T.rad a.1 := by rw [hb]; exact T.rad_perm a.1 s
    apply Subtype.ext; funext i
    have h2 := congrFun (congrArg Subtype.val e) i.succ
    simp only [sec, Fin.cons_succ, hr, hs] at h2
    rw [hs, T.mv_inj a.1 a.2 ⟨le_rfl, zero_le_one⟩ h2]
  subst hab
  have h3 : ((Γ.map T.sec_cont).map forget_cont).Homotopic (Path.refl _) := he.map ⟨forget, forget_cont⟩
  have h4 := null_of_homotopic_id T.hom Γ h3
  have h5 := h4.map ⟨cl, cl_cont⟩
  have h6 : Γ.map cl_cont = γ := by ext t; exact hΓ t
  rw [← h6]
  exact h5

end Tripod
end MO277699

end

/-! ## Unordered configuration spaces of a connected graph are path connected -/

section

open Set Topology OMA.S_mo_277699
open scoped unitInterval
namespace MO277699
variable {M : Type u} [TopologicalSpace M] {n : ℕ}

namespace Pres
variable (P : Pres M)

include P in
theorem pathConnected [ConnectedSpace M] : PathConnectedSpace M := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  have hj : ∀ c s t, Joined (P.ch c s) (P.ch c t) := fun c s t =>
    ((PathConnectedSpace.joined s t).map (P.cont c))
  have hc : ∀ S : Set M, (∀ a b, Joined a b → a ∈ S → b ∈ S) → IsClosed S := by
    intro S hS
    refine P.weak _ fun c => ?_
    by_cases h : P.ch c 0 ∈ S
    · have : P.ch c ⁻¹' S = univ := eq_univ_of_forall fun s => hS _ _ (hj c 0 s) h
      rw [this]; exact isClosed_univ
    · have : P.ch c ⁻¹' S = ∅ := eq_empty_of_forall_notMem fun s hs => h (hS _ _ (hj c s 0) hs)
      rw [this]; exact isClosed_empty
  have h1 : IsClosed (pathComponent x) := hc _ fun a b h ha => (Joined.trans ha h)
  have h2 : IsClosed (pathComponent x)ᶜ := hc _ fun a b h ha hb => ha (Joined.trans hb h.symm)
  have : pathComponent x = univ :=
    IsClopen.eq_univ ⟨h1, isClosed_compl_iff.1 h2⟩ ⟨x, mem_pathComponent_self x⟩
  exact pathConnectedSpace_iff_univ.2 (this ▸ isPathConnected_pathComponent)

end Pres

theorem joined_of {a b : ℝ} (hab : a ≤ b) (G : ℝ → Fin n → M) (hG : ContinuousOn G (Icc a b))
    (hi : ∀ s ∈ Icc a b, Function.Injective (G s)) :
    Joined (⟨G a, hi a ⟨le_rfl, hab⟩⟩ : OrderedConfig n M) ⟨G b, hi b ⟨hab, le_rfl⟩⟩ := by
  let F : ℝ → OrderedConfig n M := fun s => ⟨G (projIcc a b hab s), hi _ (projIcc a b hab s).2⟩
  have hF : Continuous F := Continuous.subtype_mk
    (hG.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun s => (projIcc a b hab s).2) _
  have := (PathConnectedSpace.joined a b).map hF
  have e1 : F a = ⟨G a, hi a ⟨le_rfl, hab⟩⟩ := by simp [F]
  have e2 : F b = ⟨G b, hi b ⟨hab, le_rfl⟩⟩ := by simp [F]
  rwa [e1, e2] at this

theorem update_inj {α β : Type*} [DecidableEq α] {c : α → β} (hc : Function.Injective c) {j : α} {x : β}
    (h : ∀ k, k ≠ j → c k ≠ x) : Function.Injective (Function.update c j x) := by
  intro a b e
  by_cases ha : a = j <;> by_cases hb : b = j
  · rw [ha, hb]
  · subst ha; rw [Function.update_self, Function.update_of_ne hb] at e; exact absurd e.symm (h b hb)
  · subst hb; rw [Function.update_self, Function.update_of_ne ha] at e; exact absurd e (h a ha)
  · rw [Function.update_of_ne ha, Function.update_of_ne hb] at e; exact hc e

namespace Pres
variable (P : Pres M)

/-- One more point can be moved into the open edge `h`. -/
theorem step_in [T2Space M] [ConnectedSpace M] (h : P.H) (c : OrderedConfig n M) (i : Fin n)
    (hi : c.1 i ∉ P.X h '' Ioo 0 1) : ∃ c' : OrderedConfig n M, Joined c c' ∧
      ∃ j, c.1 j ∉ P.X h '' Ioo 0 1 ∧ c'.1 j ∈ P.X h '' Ioo 0 1 ∧ ∀ k, k ≠ j → c'.1 k = c.1 k := by
  classical
  have := P.pathConnected
  set Ie := P.X h '' Ioo 0 1 with hI
  have hIo : IsOpen Ie := P.isOpen_X_image h isOpen_Ioo le_rfl
  let γ := PathConnectedSpace.somePath (c.1 i) (P.X h 0)
  let g : ℝ → M := γ.extend
  have gc : Continuous g := γ.continuous_extend
  have g0 : g 0 = c.1 i := γ.extend_zero
  have g1 : g 1 = P.X h 0 := γ.extend_one
  let D : Set M := {P.X h 0, P.X h 1}
  have hDI : ∀ x ∈ D, x ∉ Ie := by
    rintro x (rfl | rfl) ⟨s, hs, e⟩
    · rw [X_zero] at e; exact P.X_ne h hs _ e
    · rw [X_one] at e; exact P.X_ne h hs _ e
  have hDc : IsClosed D := (Set.toFinite D).isClosed
  obtain ⟨t1, ⟨ht1, ht1D⟩, hmin⟩ : ∃ t, IsLeast (Icc (0:ℝ) 1 ∩ g ⁻¹' D) t :=
    (isCompact_Icc.inter_right (hDc.preimage gc)).exists_isLeast ⟨1, by simp, by rw [mem_preimage, g1]; simp [D]⟩
  have hout : ∀ t ∈ Icc 0 t1, g t ∉ Ie := by
    intro t ht hgt
    have hlt : ∀ s ∈ Icc 0 t, g s ∉ D := by
      intro s hs hsD
      have : t1 ≤ s := hmin ⟨⟨hs.1, by linarith [hs.2, ht.2, ht1.2]⟩, hsD⟩
      have : t = t1 := le_antisymm ht.2 (this.trans hs.2)
      rw [this] at hgt
      exact hDI _ ht1D hgt
    have hcl : IsClosed (P.X h '' Icc 0 1) := (isCompact_Icc.image (P.X_cont h)).isClosed
    have hsub : Ie ⊆ P.X h '' Icc 0 1 := image_mono Ioo_subset_Icc_self
    have hdec : ∀ x ∈ P.X h '' Icc 0 1, x ∈ Ie ∨ x ∈ D := by
      rintro _ ⟨s, hs, rfl⟩
      rcases eq_or_lt_of_le hs.1 with h0 | h0
      · right; left; rw [← h0]
      rcases eq_or_lt_of_le hs.2 with h1 | h1
      · right; right; rw [h1]; rfl
      · exact Or.inl ⟨s, ⟨h0, h1⟩, rfl⟩
    have hpc : IsPreconnected (Icc 0 t) := isPreconnected_Icc
    obtain ⟨s, hs, hs1, hs2⟩ := hpc (g ⁻¹' Ie) (g ⁻¹' (P.X h '' Icc 0 1)ᶜ) (hIo.preimage gc)
      (hcl.isOpen_compl.preimage gc) (fun s hs => by
        by_cases hx : g s ∈ P.X h '' Icc 0 1
        · exact Or.inl ((hdec _ hx).resolve_right (hlt s hs))
        · exact Or.inr hx) ⟨t, ⟨ht.1, le_rfl⟩, hgt⟩ ⟨0, ⟨le_rfl, ht.1⟩, fun hx => by
          rcases hdec _ hx with h' | h'
          · rw [g0] at h'; exact hi h'
          · exact hlt 0 ⟨le_rfl, ht.1⟩ h'⟩
    exact hs2 (hsub hs1)
  let O : Set M := c.1 '' {k | c.1 k ∉ Ie}
  have hOc : IsClosed O := ((Set.toFinite _).image _).isClosed
  obtain ⟨t0, ⟨ht0, ht0O⟩, hmax⟩ : ∃ t, IsGreatest (Icc 0 t1 ∩ g ⁻¹' O) t :=
    (isCompact_Icc.inter_right (hOc.preimage gc)).exists_isGreatest
      ⟨0, ⟨le_rfl, ht1.1⟩, by rw [mem_preimage, g0]; exact ⟨i, hi, rfl⟩⟩
  obtain ⟨j, hj, hjt⟩ := ht0O
  -- move `j` along the path
  have hne : ∀ s ∈ Icc t0 t1, ∀ k, k ≠ j → c.1 k ≠ g s := by
    intro s hs k hk e
    have hs' : s ∈ Icc 0 t1 := ⟨ht0.1.trans hs.1, hs.2⟩
    by_cases hkI : c.1 k ∈ Ie
    · rw [e] at hkI; exact hout s hs' hkI
    · have : s ≤ t0 := hmax ⟨hs', ⟨k, hkI, e⟩⟩
      have : s = t0 := le_antisymm this hs.1
      rw [this, ← hjt] at e
      exact hk (c.2 e)
  have J1 := joined_of ht0.2 (fun s => Function.update c.1 j (g s)) (Continuous.continuousOn (by fun_prop))
    fun s hs => update_inj c.2 (hne s hs)
  have e0 : Function.update c.1 j (g t0) = c.1 := by rw [← hjt]; exact Function.update_eq_self _ _
  obtain ⟨h', hh', hI'⟩ : ∃ h' : P.H, P.X h' 0 = g t1 ∧ P.X h' '' Ioo 0 1 = Ie := by
    rcases ht1D with h1 | h1
    · exact ⟨h, h1.symm, rfl⟩
    · refine ⟨P.fl h, by rw [P.X_fl, sub_zero]; exact h1.symm, ?_⟩
      ext x
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, (P.X_fl h s).symm⟩
      · rintro ⟨s, hs, rfl⟩
        exact ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by rw [P.X_fl]; simp⟩
  have hF : IsClosed (c.1 '' {k | k ≠ j}) := ((Set.toFinite _).image _).isClosed
  have hnb : P.X h' ⁻¹' (c.1 '' {k | k ≠ j})ᶜ ∈ 𝓝 (0:ℝ) := by
    refine (hF.isOpen_compl.preimage (P.X_cont h')).mem_nhds ?_
    rintro ⟨k, hk, e⟩
    rw [hh'] at e
    exact hne t1 ⟨ht0.2, le_rfl⟩ k hk e
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 hnb
  have hεpos : 0 < min (δ/2) (1/2) := by positivity
  have hne2 : ∀ s ∈ Icc 0 (min (δ/2) (1/2)), ∀ k, k ≠ j → c.1 k ≠ P.X h' s := by
    intro s hs k hk e
    have : s ∈ Metric.ball (0:ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      have := hs.2.trans (min_le_left _ _); linarith
    exact hb this ⟨k, hk, e⟩
  have hX := P.X_cont h'
  have J2 := joined_of hεpos.le (fun s => Function.update c.1 j (P.X h' s)) (Continuous.continuousOn (by fun_prop))
    fun s hs => update_inj c.2 (hne2 s hs)
  refine ⟨⟨Function.update c.1 j (P.X h' (min (δ/2) (1/2))), update_inj c.2 (hne2 _ ⟨hεpos.le, le_rfl⟩)⟩,
    ?_, j, hj, ?_, ?_⟩
  · refine (Joined.trans ?_ (Joined.trans J1 ?_)).trans J2
    · have : c = ⟨Function.update c.1 j (g t0), update_inj c.2 (hne t0 ⟨le_rfl, ht0.2⟩)⟩ :=
        Subtype.ext e0.symm
      rw [← this]
    · have : (⟨Function.update c.1 j (g t1), update_inj c.2 (hne t1 ⟨ht0.2, le_rfl⟩)⟩ : OrderedConfig n M) =
        ⟨Function.update c.1 j (P.X h' 0), update_inj c.2 (hne2 0 ⟨le_rfl, hεpos.le⟩)⟩ :=
        Subtype.ext (by simp only [hh'])
      rw [← this]
  · simp only [Function.update_self]
    rw [← hI']
    exact ⟨_, ⟨hεpos, lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩, rfl⟩
  · intro k hk
    simp only [Function.update_of_ne hk]

theorem all_in [T2Space M] [ConnectedSpace M] (h : P.H) (c : OrderedConfig n M) :
    ∃ c' : OrderedConfig n M, Joined c c' ∧ ∀ i, c'.1 i ∈ P.X h '' Ioo 0 1 := by
  classical
  suffices H : ∀ N (c : OrderedConfig n M), (Finset.univ.filter fun i => c.1 i ∉ P.X h '' Ioo 0 1).card = N →
      ∃ c' : OrderedConfig n M, Joined c c' ∧ ∀ i, c'.1 i ∈ P.X h '' Ioo 0 1 from H _ c rfl
  intro N
  induction N with
  | zero =>
    intro c hc
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hc
    exact ⟨c, Joined.refl _, fun i => not_not.1 (hc (Finset.mem_univ i))⟩
  | succ N ih =>
    intro c hc
    obtain ⟨i, hi⟩ : (Finset.univ.filter fun i => c.1 i ∉ P.X h '' Ioo 0 1).Nonempty := by
      rw [← Finset.card_pos, hc]; omega
    obtain ⟨c1, hJ, j, hj, hj', hk⟩ := P.step_in h c i (Finset.mem_filter.1 hi).2
    have : (Finset.univ.filter fun i => c1.1 i ∉ P.X h '' Ioo 0 1) =
        (Finset.univ.filter fun i => c.1 i ∉ P.X h '' Ioo 0 1).erase j := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hkj : k = j
      · subst hkj; simp only [hj', not_true, ne_eq, false_and]
      · rw [hk k hkj]; simp [hkj]
    have hjm : j ∈ Finset.univ.filter fun i => c.1 i ∉ P.X h '' Ioo 0 1 :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩
    obtain ⟨c2, hJ2, h2⟩ := ih c1 (by
      rw [this, Finset.card_erase_of_mem hjm, hc]; rfl)
    exact ⟨c2, hJ.trans hJ2, h2⟩

theorem X_injOn (h : P.H) : InjOn (P.X h) (Ioo 0 1) := by
  rintro s hs t ht e
  rcases h with ⟨c, _ | _⟩
  · exact (P.ch_inj _ _ _ _ hs ht e).2
  · have := (P.ch_inj c c (1 - s) (1 - t) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      ⟨by linarith [ht.2], by linarith [ht.1]⟩ e).2
    linarith

theorem uconf_joined [T2Space M] [ConnectedSpace M] (h : P.H) (x y : UnorderedConfig n M) : Joined x y := by
  have hw : ∀ k : Fin n, ((k:ℝ) + 1) / (n + 1) ∈ Ioo (0:ℝ) 1 := by
    intro k
    have : ((k:ℕ):ℝ) + 1 < n + 1 := by have := k.2; gcongr
    exact ⟨by positivity, by rw [div_lt_one (by positivity)]; exact this⟩
  have hwm : StrictMono fun k : Fin n => ((k:ℝ) + 1) / (n + 1) := by
    intro a b hab
    have : ((a:ℕ):ℝ) < b := by exact_mod_cast hab
    simp only
    gcongr
  have hinj : ∀ v : Fin n → ℝ, StrictMono v → (∀ k, v k ∈ Ioo (0:ℝ) 1) → Function.Injective fun k => P.X h (v k) :=
    fun v hv h1 a b e => hv.injective (P.X_injOn h (h1 a) (h1 b) e)
  suffices H : ∀ x : UnorderedConfig n M, Joined x (cl ⟨_, hinj _ hwm hw⟩) from (H x).trans (H y).symm
  intro x
  obtain ⟨c, rfl⟩ := cl_surj x
  obtain ⟨c', hJ, hc'⟩ := P.all_in h c
  refine (hJ.map cl_cont).trans ?_
  choose v hv hvc using hc'
  have hvi : Function.Injective v := fun a b e => c'.2 (by rw [← hvc, ← hvc, e])
  let s := Tuple.sort v
  have hs : StrictMono (v ∘ s) := (Tuple.monotone_sort v).strictMono_of_injective (hvi.comp s.injective)
  have e1 : cl c' = cl ⟨fun k => P.X h ((v ∘ s) k), hinj _ hs fun k => hv _⟩ := by
    rw [cl_eq]
    exact ⟨s⁻¹, fun j => by simp [hvc]⟩
  rw [e1]
  have hX := P.X_cont h
  have J := joined_of zero_le_one
    (fun (t : ℝ) (k : Fin n) => P.X h ((1 - t) * (v ∘ s) k + t * (((k:ℝ) + 1) / (n + 1))))
    (Continuous.continuousOn (by fun_prop)) (fun t ht => by
      refine hinj _ ?_ ?_
      · intro a b hab
        have h1 := hs hab
        have h2 := hwm hab
        simp only at h2 ⊢
        rcases eq_or_lt_of_le ht.1 with h0 | h0
        · rw [← h0]; linarith
        · nlinarith [mul_lt_mul_of_pos_left h2 h0, mul_le_mul_of_nonneg_left h1.le (by linarith [ht.2] : 0 ≤ 1 - t)]
      · intro k
        exact (convex_Ioo (0:ℝ) 1) (hv (s k)) (hw k) (by linarith [ht.2]) ht.1 (by ring))
  have J' := J.map cl_cont
  convert J' using 2
  · apply Subtype.ext; funext k; simp
  · apply Subtype.ext; funext k; simp

end Pres
end MO277699

end

/-! ## The walk in a graph without branch points -/

section

open Set Topology
namespace MO277699
variable {M : Type u} [TopologicalSpace M]

namespace Pres
variable (P : Pres M)

/-- `h'` continues `h` without turning back. -/
def R (h h' : P.H) : Prop := P.st h' = P.st (P.fl h) ∧ h' ≠ P.fl h

/-- No vertex has three half-edges. -/
def NoBranch : Prop := ∀ e f g : P.H, P.st f = P.st e → P.st g = P.st e → e = f ∨ e = g ∨ f = g

variable {P}

theorem R_symm {h h' : P.H} (r : P.R h h') : P.R (P.fl h') (P.fl h) :=
  ⟨by rw [fl_fl]; exact r.1.symm, by rw [fl_fl]; exact r.2.symm⟩

theorem R_det (hN : P.NoBranch) {h a b : P.H} (ha : P.R h a) (hb : P.R h b) : a = b := by
  rcases hN (P.fl h) a b ha.1 hb.1 with h1 | h1 | h1
  · exact absurd h1.symm ha.2
  · exact absurd h1.symm hb.2
  · exact h1

theorem R_inj (hN : P.NoBranch) {h a b : P.H} (ha : P.R a h) (hb : P.R b h) : a = b := by
  have := R_det hN (R_symm ha) (R_symm hb)
  rw [← P.fl_fl a, this, fl_fl]

variable (P) in
def RP : ℕ → P.H → P.H → Prop
  | 0, a, b => a = b
  | n + 1, a, b => ∃ c, RP n a c ∧ P.R c b

theorem RP_head {n : ℕ} : ∀ {a b : P.H}, P.RP (n + 1) a b ↔ ∃ c, P.R a c ∧ P.RP n c b := by
  induction n with
  | zero =>
    intro a b
    constructor
    · rintro ⟨c, rfl, h⟩; exact ⟨b, h, rfl⟩
    · rintro ⟨c, h, rfl⟩; exact ⟨a, rfl, h⟩
  | succ n ih =>
    intro a b
    constructor
    · rintro ⟨c, h1, h2⟩
      obtain ⟨d, h3, h4⟩ := ih.1 h1
      exact ⟨d, h3, c, h4, h2⟩
    · rintro ⟨d, h3, c, h4, h2⟩
      exact ⟨c, ih.2 ⟨d, h3, h4⟩, h2⟩

variable (P) in
/-- `h` is the `n`-th half-edge of the walk through `h0`. -/
def Idx (h0 : P.H) : ℤ → P.H → Prop
  | Int.ofNat n, h => P.RP n h0 h
  | Int.negSucc n, h => P.RP (n + 1) h h0

theorem RP_det (hN : P.NoBranch) {n : ℕ} : ∀ {h a b : P.H}, P.RP n h a → P.RP n h b → a = b := by
  induction n with
  | zero => rintro h a b rfl rfl; rfl
  | succ n ih =>
    rintro h a b ⟨c, h1, h2⟩ ⟨d, h3, h4⟩
    obtain rfl := ih h1 h3
    exact R_det hN h2 h4

theorem RP_inj (hN : P.NoBranch) {n : ℕ} : ∀ {h a b : P.H}, P.RP n a h → P.RP n b h → a = b := by
  induction n with
  | zero => rintro h a b rfl rfl; rfl
  | succ n ih =>
    rintro h a b ⟨c, h1, h2⟩ ⟨d, h3, h4⟩
    obtain rfl := R_inj hN h2 h4
    exact ih h1 h3

variable {h0 : P.H}

theorem idx_zero : P.Idx h0 0 h0 := rfl

theorem idx_det (hN : P.NoBranch) {n : ℤ} {a b : P.H} (ha : P.Idx h0 n a) (hb : P.Idx h0 n b) : a = b := by
  rcases n with n | n
  · exact RP_det hN ha hb
  · exact RP_inj hN ha hb

theorem idx_succ (hN : P.NoBranch) {n : ℤ} {a b : P.H} (ha : P.Idx h0 n a) (r : P.R a b) :
    P.Idx h0 (n + 1) b := by
  rcases n with n | n
  · exact ⟨a, ha, r⟩
  · obtain ⟨c, h1, h2⟩ := RP_head.1 ha
    obtain rfl := R_det hN r h1
    rcases n with _ | n
    · exact h2.symm
    · exact h2

theorem idx_pred (hN : P.NoBranch) {n : ℤ} {a b : P.H} (hb : P.Idx h0 n b) (r : P.R a b) :
    P.Idx h0 (n - 1) a := by
  rcases n with n | n
  · rcases n with _ | n
    · obtain rfl : h0 = b := hb
      exact ⟨a, rfl, r⟩
    · obtain ⟨c, h1, h2⟩ := hb
      obtain rfl := R_inj hN r h2
      have : (Int.ofNat (n + 1) - 1) = Int.ofNat n := by simp
      rw [this]; exact h1
  · exact RP_head.2 ⟨b, r, hb⟩

/-- Between two indices with half-edges there are no gaps. -/
theorem idx_step (hN : P.NoBranch) {n m : ℤ} {a b : P.H} (ha : P.Idx h0 n a) (hb : P.Idx h0 m b)
    (hnm : n < m) : (∃ c, P.R a c ∧ P.Idx h0 (n + 1) c) ∨ ∃ c, P.R c b ∧ P.Idx h0 (m - 1) c := by
  rcases n with n | n
  · rcases m with m | m
    · rcases m with _ | m
      · exfalso; simp at hnm; omega
      · have hb' := hb
        obtain ⟨c, h1, h2⟩ := hb'
        exact Or.inr ⟨c, h2, idx_pred hN hb h2⟩
    · exfalso; have := Int.negSucc_lt_zero m; simp at hnm; omega
  · obtain ⟨c, h1, h2⟩ := RP_head.1 ha
    exact Or.inl ⟨c, h1, idx_succ hN ha h1⟩

theorem idx_R (hN : P.NoBranch) {n : ℤ} {a b : P.H} (ha : P.Idx h0 n a) (hb : P.Idx h0 (n + 1) b) :
    P.R a b := by
  rcases idx_step hN ha hb (by omega) with ⟨c, h1, h2⟩ | ⟨c, h1, h2⟩
  · rwa [idx_det hN hb h2]
  · rw [add_sub_cancel_right] at h2
    rwa [idx_det hN ha h2]

theorem idx_flip_aux (hN : P.NoBranch) (k : ℕ) : ∀ {n m : ℤ} {a : P.H}, P.Idx h0 n a → P.Idx h0 m (P.fl a) →
    m = n + k → False := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro n m a ha hb hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · obtain rfl : m = n := by simpa using hk
      exact P.fl_ne a (idx_det hN hb ha)
    have key : ∃ c, P.R a c ∧ P.Idx h0 (n + 1) c ∧ P.Idx h0 (m - 1) (P.fl c) := by
      rcases idx_step hN ha hb (by omega) with ⟨c, h1, h2⟩ | ⟨c, h1, h2⟩
      · exact ⟨c, h1, h2, idx_pred hN hb (R_symm h1)⟩
      · have h3 : P.R a (P.fl c) := by simpa using R_symm h1
        exact ⟨P.fl c, h3, idx_succ hN ha h3, by rwa [fl_fl]⟩
    obtain ⟨c, h1, h2, h3⟩ := key
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · obtain rfl : m = n + 1 := by omega
      exact h1.2 (idx_det hN h2 hb)
    · exact ih (k - 2) (by omega) h2 h3 (by omega)

theorem idx_flip (hN : P.NoBranch) {n m : ℤ} {a : P.H} (ha : P.Idx h0 n a) (hb : P.Idx h0 m (P.fl a)) : False := by
  rcases le_total n m with h | h
  · exact idx_flip_aux hN (m - n).toNat ha hb (by omega)
  · exact idx_flip_aux hN (n - m).toNat hb (by rwa [fl_fl]) (by omega)

/-- Transport of the walk along a coincidence. -/
theorem idx_shift (hN : P.NoBranch) {n k : ℤ} {a : P.H} (ha : P.Idx h0 n a) (hk : P.Idx h0 (n + k) a) :
    P.Idx h0 k h0 := by
  have H1 : ∀ i : ℕ, ∀ {a b : P.H} {m : ℤ}, P.RP i a b → P.Idx h0 m a → P.Idx h0 (m + i) b := by
    intro i
    induction i with
    | zero => rintro a b m rfl h; simpa using h
    | succ i ih =>
      rintro a b m ⟨c, h1, h2⟩ h
      have := idx_succ hN (ih h1 h) h2
      rwa [show m + ((i + 1 : ℕ) : ℤ) = m + i + 1 by push_cast; ring]
  have H2 : ∀ i : ℕ, ∀ {a b : P.H} {m : ℤ}, P.RP i a b → P.Idx h0 m b → P.Idx h0 (m - i) a := by
    intro i
    induction i with
    | zero => rintro a b m rfl h; simpa using h
    | succ i ih =>
      rintro a b m ⟨c, h1, h2⟩ h
      have := ih h1 (idx_pred hN h h2)
      rwa [show m - ((i + 1 : ℕ) : ℤ) = m - 1 - i by push_cast; ring]
  rcases n with n | n
  · have := H2 n ha hk
    simpa using this
  · have := H1 (n + 1) ha hk
    rwa [show Int.negSucc n + k + ((n + 1 : ℕ) : ℤ) = k by rw [Int.negSucc_eq]; push_cast; ring] at this

theorem idx_period (hN : P.NoBranch) {k : ℤ} (hk : P.Idx h0 k h0) {n : ℤ} {a : P.H} (ha : P.Idx h0 n a) :
    P.Idx h0 (n + k) a := by
  have H1 : ∀ i : ℕ, ∀ {a b : P.H} {m : ℤ}, P.RP i a b → P.Idx h0 m a → P.Idx h0 (m + i) b := by
    intro i
    induction i with
    | zero => rintro a b m rfl h; simpa using h
    | succ i ih =>
      rintro a b m ⟨c, h1, h2⟩ h
      have := idx_succ hN (ih h1 h) h2
      rwa [show m + ((i + 1 : ℕ) : ℤ) = m + i + 1 by push_cast; ring]
  have H2 : ∀ i : ℕ, ∀ {a b : P.H} {m : ℤ}, P.RP i a b → P.Idx h0 m b → P.Idx h0 (m - i) a := by
    intro i
    induction i with
    | zero => rintro a b m rfl h; simpa using h
    | succ i ih =>
      rintro a b m ⟨c, h1, h2⟩ h
      have := ih h1 (idx_pred hN h h2)
      rwa [show m - ((i + 1 : ℕ) : ℤ) = m - 1 - i by push_cast; ring]
  rcases n with n | n
  · have := H1 n ha hk
    rwa [add_comm] at this
  · have := H2 (n + 1) ha hk
    rwa [show k - ((n + 1 : ℕ) : ℤ) = Int.negSucc n + k by rw [Int.negSucc_eq]; push_cast; ring] at this

theorem idx_neg (hN : P.NoBranch) {k : ℤ} (hk : P.Idx h0 k h0) : P.Idx h0 (-k) h0 :=
  idx_shift hN hk (by simpa using idx_zero)

theorem idx_mul (hN : P.NoBranch) {k : ℤ} (hk : P.Idx h0 k h0) (j : ℤ) : P.Idx h0 (j * k) h0 := by
  induction j using Int.induction_on with
  | zero => simpa using idx_zero
  | succ i ih => rw [add_mul, one_mul]; exact idx_period hN hk ih
  | pred i ih => rw [sub_mul, one_mul, sub_eq_add_neg]; exact idx_period hN (idx_neg hN hk) ih

variable (P h0) in
def Seen (h : P.H) : Prop := ∃ n, P.Idx h0 n h ∨ P.Idx h0 n (P.fl h)

theorem seen_fl {h : P.H} (hs : P.Seen h0 h) : P.Seen h0 (P.fl h) := by
  obtain ⟨n, h1 | h1⟩ := hs
  · exact ⟨n, Or.inr (by rwa [fl_fl])⟩
  · exact ⟨n, Or.inl h1⟩

theorem seen_next (hN : P.NoBranch) {a b : P.H} (hs : P.Seen h0 a) (h : P.st b = P.st a) : P.Seen h0 b := by
  by_cases hab : b = a
  · rwa [hab]
  have r : P.R (P.fl a) b := ⟨by rwa [fl_fl], by rwa [fl_fl]⟩
  obtain ⟨n, h1 | h1⟩ := hs
  · have := idx_pred hN h1 (by simpa using R_symm r)
    exact ⟨_, Or.inr this⟩
  · exact ⟨_, Or.inl (idx_succ hN h1 r)⟩

theorem all_seen [ConnectedSpace M] (hN : P.NoBranch) (h0 : P.H) :
    (∀ h, P.Seen h0 h) ∧ ∀ v, ∃ h, P.st h = v := by
  classical
  have key : ∀ c b, P.Seen h0 (c, b) ↔ P.Seen h0 (c, false) := by
    intro c b
    cases b
    · rfl
    · exact ⟨fun h => seen_fl h, fun h => seen_fl h⟩
  have hv : ∀ h : P.H, (∃ h', P.st h' = P.st h ∧ P.Seen h0 h') ↔ P.Seen h0 h := fun h =>
    ⟨fun ⟨h', h1, h2⟩ => seen_next hN h2 h1.symm, fun hs => ⟨h, rfl, hs⟩⟩
  obtain ⟨f, fc, fv, fe⟩ := P.glue (Y := Bool) (fun v => decide (∃ h', P.st h' = v ∧ P.Seen h0 h'))
    (fun c _ => decide (P.Seen h0 (c, false))) (fun c => continuousOn_const)
    (fun c => by
      rw [decide_eq_decide]; exact (hv (c, false)).symm)
    (fun c => by
      rw [decide_eq_decide, ← key c true]; exact (hv (c, true)).symm)
  have hconst : ∀ x y, f x = f y := fun x y => PreconnectedSpace.constant inferInstance fc
  have h1 : f (P.ch h0.1 0) = true := by
    rw [fe _ _ ⟨le_rfl, zero_le_one⟩, decide_eq_true_iff, ← key _ h0.2]
    exact ⟨0, Or.inl idx_zero⟩
  constructor
  · rintro ⟨c, b⟩
    rw [key]
    have := fe c 0 ⟨le_rfl, zero_le_one⟩
    rw [hconst _ (P.ch h0.1 0), h1] at this
    exact of_decide_eq_true this.symm
  · intro v
    have := fv v
    rw [hconst _ (P.ch h0.1 0), h1] at this
    obtain ⟨h, hh, _⟩ := of_decide_eq_true this.symm
    exact ⟨h, hh⟩

/-- Straightening: the coordinate along the walk. -/
theorem straighten [ConnectedSpace M] (hN : P.NoBranch) (h0 : P.H) {Y : Type*} [TopologicalSpace Y] [AddCommGroup Y]
    (π : ℝ →+ Y) (hπ : Continuous π) (h1 : ∀ n m : ℤ, ∀ h, P.Idx h0 n h → P.Idx h0 m h → π n = π m) :
    ∃ q : M → Y, Continuous q ∧ ∀ h (n : ℤ), ∀ s ∈ Icc (0:ℝ) 1, P.Idx h0 n h → q (P.X h s) = π (n + s) := by
  classical
  obtain ⟨hs, hv⟩ := all_seen hN h0
  have hy : ∀ h : P.H, ∃ y, (∀ n : ℤ, P.Idx h0 n h → y = π n) ∧ ∀ n : ℤ, P.Idx h0 n (P.fl h) → y = π (n + 1) := by
    intro h
    obtain ⟨n, h2 | h2⟩ := hs h
    · exact ⟨π n, fun m hm => h1 _ _ _ h2 hm, fun m hm => (idx_flip hN h2 hm).elim⟩
    · exact ⟨π (n + 1), fun m hm => (idx_flip hN hm h2).elim, fun m hm => by
        rw [map_add, map_add, h1 _ _ _ h2 hm]⟩
  choose y hy1 hy2 using hy
  have hyy : ∀ a b, P.st b = P.st a → y b = y a := by
    intro a b hab
    by_cases he : b = a
    · rw [he]
    have r : P.R (P.fl a) b := ⟨by rwa [fl_fl], by rwa [fl_fl]⟩
    obtain ⟨n, h2 | h2⟩ := hs a
    · have h3 := idx_pred hN h2 (by simpa using R_symm r)
      rw [hy1 _ _ h2, hy2 _ _ h3]; congr 1; push_cast; ring
    · have h3 := idx_succ hN h2 r
      rw [hy2 _ _ h2, hy1 _ _ h3]; congr 1; push_cast; ring
  choose g hg using hv
  have ho : ∀ c, ∃ n : ℤ, ∃ b, P.Idx h0 n (c, b) := by
    intro c
    obtain ⟨n, h | h⟩ := hs (c, false)
    · exact ⟨n, _, h⟩
    · exact ⟨n, _, h⟩
  choose N o hNo using ho
  obtain ⟨q, qc, qv, qe⟩ := P.glue (fun v => y (g v))
    (fun c s => π (N c + if o c then 1 - s else s))
    (fun c => (hπ.comp (by split_ifs <;> fun_prop)).continuousOn)
    (fun c => by
      have e : y (g (P.a0 c)) = y (c, false) := hyy _ _ (hg _)
      simp only [e]
      rcases h : o c with _ | _
      · have := hNo c; rw [h] at this
        rw [hy1 _ _ this]; simp
      · have := hNo c; rw [h] at this
        rw [hy2 _ _ this]; simp)
    (fun c => by
      have e : y (g (P.a1 c)) = y (c, true) := hyy _ _ (hg _)
      simp only [e]
      rcases h : o c with _ | _
      · have := hNo c; rw [h] at this
        rw [hy2 _ _ this]; simp
      · have := hNo c; rw [h] at this
        rw [hy1 _ _ this]; simp)
  refine ⟨q, qc, ?_⟩
  rintro ⟨c, b⟩ n s ⟨hs0, hs1⟩ hn
  have hb : b = o c := by
    by_contra hb
    have : P.fl (c, b) = (c, o c) := by
      simp only [fl]; congr 1; revert hb; cases b <;> cases o c <;> simp
    exact idx_flip hN hn (by rw [this]; exact hNo c)
  subst hb
  have hNn := h1 _ _ _ hn (hNo c)
  rcases h : o c with _ | _
  · change q (P.ch c s) = _
    rw [qe c s ⟨hs0, hs1⟩, h]
    simp [map_add, hNn]
  · change q (P.ch c (1 - s)) = _
    rw [qe c (1 - s) ⟨by linarith, by linarith⟩, h]
    simp [map_add, hNn]

theorem pos_of [ConnectedSpace M] (hN : P.NoBranch) (h0 : P.H) (x : M) :
    ∃ h, ∃ n : ℤ, ∃ s ∈ Icc (0:ℝ) 1, P.Idx h0 n h ∧ x = P.X h s := by
  obtain ⟨hs, hv⟩ := all_seen hN h0
  have : ∃ h, ∃ s ∈ Icc (0:ℝ) 1, x = P.X h s := by
    rcases P.cover x with ⟨v, rfl⟩ | ⟨c, s, h, rfl⟩
    · obtain ⟨h, rfl⟩ := hv v
      exact ⟨h, 0, ⟨le_rfl, zero_le_one⟩, (P.X_zero h).symm⟩
    · exact ⟨(c, false), s, ⟨h.1.le, h.2.le⟩, rfl⟩
  obtain ⟨h, s, h1, rfl⟩ := this
  obtain ⟨n, h2 | h2⟩ := hs h
  · exact ⟨h, n, s, h1, h2, rfl⟩
  · exact ⟨P.fl h, n, 1 - s, ⟨by linarith [h1.2], by linarith [h1.1]⟩, h2, by rw [P.X_fl]; simp⟩

theorem X_next {h h' : P.H} (r : P.R h h') : P.X h 1 = P.X h' 0 := by
  rw [X_one, X_zero, r.1]

theorem straight_inj [ConnectedSpace M] (hN : P.NoBranch) (h0 : P.H) {Y : Type*} [AddCommGroup Y]
    (π : ℝ →+ Y) (hk : ∀ t, π t = 0 → ∃ k : ℤ, t = k ∧ P.Idx h0 k h0)
    (q : M → Y) (hq : ∀ h (n : ℤ), ∀ s ∈ Icc (0:ℝ) 1, P.Idx h0 n h → q (P.X h s) = π (n + s)) :
    Function.Injective q := by
  have key : ∀ (h h' : P.H) (n n' : ℤ) (s s' : ℝ), s ∈ Icc (0:ℝ) 1 → s' ∈ Icc (0:ℝ) 1 → P.Idx h0 n h →
      P.Idx h0 n' h' → (n:ℝ) + s = n' + s' → n ≤ n' → P.X h s = P.X h' s' := by
    intro h h' n n' s s' hs hs' hn hn' e hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · obtain rfl := idx_det hN hn hn'
      rw [add_left_cancel e]
    · have h1 : (n:ℝ) + 1 ≤ n' := by exact_mod_cast hlt
      have h2 : s = 1 := le_antisymm hs.2 (by linarith [hs'.1])
      have h3 : s' = 0 := le_antisymm (by linarith) hs'.1
      have h4 : n' = n + 1 := by
        have : (n':ℝ) = n + 1 := by rw [h2, h3] at e; linarith
        exact_mod_cast this
      subst h4
      rw [h2, h3]
      exact X_next (idx_R hN hn hn')
  intro x y hxy
  obtain ⟨h, n, s, hs, hn, rfl⟩ := pos_of hN h0 x
  obtain ⟨h', n', s', hs', hn', rfl⟩ := pos_of hN h0 y
  rw [hq _ _ _ hs hn, hq _ _ _ hs' hn', ← sub_eq_zero, ← map_sub] at hxy
  obtain ⟨k, hk1, hk2⟩ := hk _ hxy
  have hn2 := idx_period hN hk2 hn'
  have e : (n:ℝ) + s = ((n' + k : ℤ):ℝ) + s' := by push_cast; linarith
  rcases le_total n (n' + k) with h1 | h1
  · exact key _ _ _ _ _ _ hs hs' hn hn2 e h1
  · exact (key _ _ _ _ _ _ hs' hs hn2 hn e.symm h1).symm

end Pres
end MO277699

end

/-! ## A connected graph without branch points is a line or a circle -/

section

open Set Topology
namespace MO277699
variable {M : Type u} [TopologicalSpace M]

namespace Pres
variable {P : Pres M}

theorem RP_prefix {i k : ℕ} (h : i ≤ k) {a b : P.H} (hr : P.RP k a b) : ∃ c, P.RP i a c := by
  induction k generalizing b with
  | zero => obtain rfl : i = 0 := by omega
            exact ⟨b, hr⟩
  | succ k ih =>
    rcases eq_or_lt_of_le h with rfl | h
    · exact ⟨b, hr⟩
    · obtain ⟨c, h1, _⟩ := hr
      exact ih (by omega) h1

theorem line_case [T2Space M] [ConnectedSpace M] (hN : P.NoBranch) (h0 : P.H)
    (hl : ∀ k, P.Idx h0 k h0 → k = 0) : ∃ q : M → ℝ, IsClosedEmbedding q := by
  have hu : ∀ n m : ℤ, ∀ h, P.Idx h0 n h → P.Idx h0 m h → n = m := by
    intro n m h hn hm
    have := hl _ (idx_shift hN (k := m - n) hn (by simpa using hm))
    omega
  obtain ⟨q, qc, hq⟩ := straighten hN h0 (AddMonoidHom.id ℝ) continuous_id
    (fun n m h hn hm => by rw [hu n m h hn hm])
  have hi := straight_inj hN h0 (AddMonoidHom.id ℝ) (fun t ht => ⟨0, by simpa using ht, idx_zero⟩) q hq
  refine ⟨q, .of_continuous_injective_isClosedMap qc hi fun C hC => ?_⟩
  let S : ℤ → Set M := fun n => {x | ∃ h, P.Idx h0 n h ∧ ∃ s ∈ Icc (0:ℝ) 1, x = P.X h s}
  have hSc : ∀ n, IsCompact (S n) := by
    intro n
    by_cases h : ∃ h, P.Idx h0 n h
    · obtain ⟨h, hh⟩ := h
      have : S n = P.X h '' Icc 0 1 := by
        ext x
        constructor
        · rintro ⟨h', h1, s, hs, rfl⟩
          rw [idx_det hN h1 hh]; exact ⟨s, hs, rfl⟩
        · rintro ⟨s, hs, rfl⟩; exact ⟨h, hh, s, hs, rfl⟩
      rw [this]; exact isCompact_Icc.image (P.X_cont h)
    · have : S n = ∅ := eq_empty_of_forall_notMem fun x ⟨h', h1, _⟩ => h ⟨h', h1⟩
      rw [this]; exact isCompact_empty
  have hSq : ∀ n, q '' (C ∩ S n) ⊆ Icc (n:ℝ) (n + 1) := by
    rintro n _ ⟨x, ⟨_, h, h1, s, hs, rfl⟩, rfl⟩
    rw [hq _ _ _ hs h1]
    simp only [AddMonoidHom.id_apply]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hU : q '' C = ⋃ n, q '' (C ∩ S n) := by
    rw [← image_iUnion, ← inter_iUnion]
    congr 1
    refine (inter_eq_left.2 fun x _ => ?_).symm
    obtain ⟨h, n, s, hs, hn, rfl⟩ := pos_of hN h0 x
    exact mem_iUnion.2 ⟨n, h, hn, s, hs, rfl⟩
  rw [hU]
  refine LocallyFinite.isClosed_iUnion ?_ fun n => (((hSc n).inter_left hC).image qc).isClosed
  intro x
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds _ one_pos, (Set.finite_Icc (⌊x⌋ - 2) (⌊x⌋ + 2)).subset ?_⟩
  rintro n ⟨y, hy1, hy2⟩
  have h1 := hSq n hy1
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy2
  have h3 := Int.floor_le x
  have h4 := Int.lt_floor_add_one x
  constructor
  · have : (⌊x⌋:ℝ) - 2 < n + 1 := by linarith [h1.2, hy2.1]
    have : ⌊x⌋ - 2 < n + 1 := by exact_mod_cast this
    omega
  · have : (n:ℝ) < ⌊x⌋ + 1 + 1 := by linarith [h1.1, hy2.2]
    have : n < ⌊x⌋ + 1 + 1 := by exact_mod_cast this
    omega

theorem circle_case [T2Space M] [ConnectedSpace M] (hN : P.NoBranch) (h0 : P.H)
    (k : ℤ) (hk : P.Idx h0 k h0) (hk0 : k ≠ 0) : ∃ L : ℝ, 0 < L ∧ Nonempty (M ≃ₜ AddCircle L) := by
  let A : AddSubgroup ℤ :=
    { carrier := {k | P.Idx h0 k h0}
      zero_mem' := idx_zero
      add_mem' := fun ha hb => idx_period hN hb ha
      neg_mem' := fun ha => idx_neg hN ha }
  obtain ⟨L, hL0, hL⟩ : ∃ L : ℕ, 0 < L ∧ ∀ j : ℤ, P.Idx h0 j h0 ↔ (L:ℤ) ∣ j := by
    obtain ⟨a, ha⟩ := Int.subgroup_cyclic A
    have h1 : ∀ j : ℤ, P.Idx h0 j h0 ↔ a ∣ j := by
      intro j
      change j ∈ A ↔ _
      rw [ha, ← AddSubgroup.zmultiples_eq_closure, Int.mem_zmultiples_iff]
    refine ⟨a.natAbs, ?_, fun j => by rw [h1, Int.natAbs_dvd]⟩
    rw [Int.natAbs_pos]
    rintro rfl
    exact hk0 (zero_dvd_iff.1 ((h1 k).1 hk))
  have hLr : (0:ℝ) < L := by exact_mod_cast hL0
  have : Fact ((0:ℝ) < L) := ⟨hLr⟩
  have hL1 : P.RP L h0 h0 := (hL L).2 (dvd_refl _)
  let π : ℝ →+ AddCircle (L:ℝ) := QuotientAddGroup.mk' _
  have hπ : ∀ t, π t = 0 ↔ ∃ j : ℤ, j * (L:ℝ) = t := by
    intro t
    change ((t : AddCircle (L:ℝ)) = 0) ↔ _
    rw [AddCircle.coe_eq_zero_iff]
    simp
  have hc : ∀ n m : ℤ, ∀ h, P.Idx h0 n h → P.Idx h0 m h → π n = π m := by
    intro n m h hn hm
    have := (hL _).1 (idx_shift hN (k := m - n) hn (by simpa using hm))
    obtain ⟨j, hj⟩ := this
    symm
    rw [← sub_eq_zero, ← map_sub, hπ]
    refine ⟨j, ?_⟩
    have : ((m - n : ℤ):ℝ) = ((L * j : ℤ) : ℝ) := by rw [hj]
    push_cast at this; linarith
  obtain ⟨q, qc, hq⟩ := straighten hN h0 π (AddCircle.continuous_mk' _) hc
  have hi := straight_inj hN h0 π (fun t ht => by
    obtain ⟨j, rfl⟩ := (hπ t).1 ht
    exact ⟨j * L, by push_cast; ring, (hL _).2 (dvd_mul_left _ _)⟩) q hq
  have hsurj : Function.Surjective q := by
    intro y
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
    have hm0 : 0 ≤ ⌊t⌋ % L := Int.emod_nonneg _ (by omega)
    have hm1 : ⌊t⌋ % L < L := Int.emod_lt_of_pos _ (by omega)
    obtain ⟨c, hc'⟩ := RP_prefix (i := (⌊t⌋ % L).toNat) (by omega) hL1
    have hc2 : P.Idx h0 (⌊t⌋ % L) c := by
      rw [← Int.toNat_of_nonneg hm0]; exact hc'
    have hfr : Int.fract t ∈ Icc (0:ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    refine ⟨P.X c (Int.fract t), ?_⟩
    rw [hq _ _ _ hfr hc2]
    change _ = π t
    symm
    rw [← sub_eq_zero, ← map_sub, hπ]
    refine ⟨⌊t⌋ / L, ?_⟩
    have h1 := Int.mul_ediv_add_emod ⌊t⌋ L
    have h2 : ((L * (⌊t⌋ / L) + ⌊t⌋ % L : ℤ):ℝ) = ⌊t⌋ := by exact_mod_cast h1
    have h3 := Int.floor_add_fract t
    push_cast at h2 ⊢
    linarith
  have hcomp : CompactSpace M := by
    let S : ℤ → Set M := fun n => {x | ∃ h, P.Idx h0 n h ∧ ∃ s ∈ Icc (0:ℝ) 1, x = P.X h s}
    have hSc : ∀ n, IsCompact (S n) := by
      intro n
      by_cases h : ∃ h, P.Idx h0 n h
      · obtain ⟨h, hh⟩ := h
        have : S n = P.X h '' Icc 0 1 := by
          ext x
          constructor
          · rintro ⟨h', h1, s, hs, rfl⟩
            rw [idx_det hN h1 hh]; exact ⟨s, hs, rfl⟩
          · rintro ⟨s, hs, rfl⟩; exact ⟨h, hh, s, hs, rfl⟩
        rw [this]; exact isCompact_Icc.image (P.X_cont h)
      · have : S n = ∅ := eq_empty_of_forall_notMem fun x ⟨h', h1, _⟩ => h ⟨h', h1⟩
        rw [this]; exact isCompact_empty
    constructor
    have hU : (univ : Set M) = ⋃ n ∈ Ico (0:ℤ) L, S n := by
      refine (eq_univ_of_forall fun x => ?_).symm
      obtain ⟨h, n, s, hs, hn, rfl⟩ := pos_of hN h0 x
      have h1 := Int.mul_ediv_add_emod n L
      have h2 : P.Idx h0 (n % L) h := by
        have := idx_period hN ((hL (-(L * (n / L)))).2 (Dvd.dvd.neg_right (dvd_mul_right _ _))) hn
        rwa [show n + -(↑L * (n / ↑L)) = n % L by omega] at this
      refine mem_biUnion (x := n % L) ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
        ⟨h, h2, s, hs, rfl⟩
    rw [hU]
    exact (Set.finite_Ico _ _).isCompact_biUnion fun n _ => hSc n
  exact ⟨L, hLr, ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective q ⟨hi, hsurj⟩) qc⟩⟩

/-- A connected graph without branching is a line or a circle. -/
theorem classify [T2Space M] [ConnectedSpace M] (hN : P.NoBranch) (h0 : P.H) :
    (∃ q : M → ℝ, IsClosedEmbedding q) ∨ ∃ L : ℝ, 0 < L ∧ Nonempty (M ≃ₜ AddCircle L) := by
  by_cases h : ∀ k, P.Idx h0 k h0 → k = 0
  · exact Or.inl (line_case hN h0 h)
  · push Not at h
    obtain ⟨k, hk, hk0⟩ := h
    exact Or.inr (circle_case hN h0 k hk hk0)

end Pres
end MO277699

end

/-! ## Configurations on a line and on a circle, and the conclusion -/

section

open Set Topology OMA.S_mo_277699
open scoped unitInterval
namespace MO277699
variable {M : Type u} [TopologicalSpace M] {m : ℕ}

theorem convex_null {X V : Type*} [TopologicalSpace X] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] {K : Set V} (hK : Convex ℝ K) (G : K → X) (hG : Continuous G)
    {a : X} (Γ : Path a a) (δ : I → K) (hδ : Continuous δ) (h1 : δ 1 = δ 0) (h : ∀ t, G (δ t) = Γ t) :
    Γ.Homotopic (Path.refl a) := by
  have := hK.contractibleSpace ⟨_, (δ 0).2⟩
  have ha : a = G (δ 0) := by rw [h, Γ.source]
  subst ha
  let D : Path (δ 0) (δ 0) := ⟨⟨δ, hδ⟩, rfl, h1⟩
  have := (SimplyConnectedSpace.paths_homotopic D (Path.refl _)).map ⟨G, hG⟩
  have e : D.map hG = Γ := by ext t; exact h t
  rw [← e]
  exact this

/-- Two continuous real functions on `[0,1]` that never meet keep their order. -/
theorem order_keep {f g : I → ℝ} (hf : Continuous f) (hg : Continuous g) (h : ∀ t, f t ≠ g t)
    (h0 : f 0 < g 0) (t : I) : f t < g t := by
  by_contra hn
  push Not at hn
  obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge (f := fun s => f s - g s) (c := 0) (hf.sub hg)
    ⟨0, by simpa using h0.le⟩ ⟨t, by simpa using hn⟩
  exact h s (sub_eq_zero.1 hs)

theorem line_null [T2Space M] [ConnectedSpace M] (q : M → ℝ) (hq : IsClosedEmbedding q)
    (x : UnorderedConfig m M) (γ : Path x x) : γ.Homotopic (Path.refl x) := by
  classical
  obtain ⟨a, rfl⟩ := cl_surj x
  obtain ⟨b, Γ, hΓ⟩ := loop_lift cl_covering γ a rfl
  have hc : ∀ i, Continuous fun t => q ((Γ t).1 i) := fun i =>
    hq.continuous.comp ((continuous_apply (A := fun _ : Fin m => M) i).comp (continuous_subtype_val.comp Γ.continuous))
  have hord : ∀ i j, q (a.1 i) < q (a.1 j) → ∀ t, q ((Γ t).1 i) < q ((Γ t).1 j) := by
    intro i j hij
    refine order_keep (hc i) (hc j) (fun t e => ?_) (by simpa using hij)
    have := (Γ t).2 (hq.injective e)
    rw [this] at hij; exact lt_irrefl _ hij
  have hab : b = a := by
    have h1 : cl b = cl a := by rw [← Γ.target, hΓ, γ.target]
    obtain ⟨s, hs⟩ := cl_eq.1 h1
    have h2 : ∀ i j, q (a.1 i) < q (a.1 j) ↔ q (a.1 (s i)) < q (a.1 (s j)) := by
      have h3 : ∀ i j, q (a.1 i) < q (a.1 j) → q (a.1 (s i)) < q (a.1 (s j)) := by
        intro i j hij
        have := hord i j hij 1
        rwa [Γ.target, hs, hs] at this
      intro i j
      refine ⟨h3 i j, fun h => ?_⟩
      by_contra hn
      rcases eq_or_lt_of_le (not_lt.1 hn) with h4 | h4
      · rw [a.2 (hq.injective h4)] at h; exact lt_irrefl _ h
      · exact lt_asymm h (h3 _ _ h4)
    have hr : ∀ i, (Finset.univ.filter fun j => q (a.1 j) < q (a.1 (s i))).card =
        (Finset.univ.filter fun j => q (a.1 j) < q (a.1 i)).card := by
      intro i
      symm
      refine Finset.card_bij (fun j _ => s j) (fun j hj => ?_) (fun _ _ _ _ h => s.injective h) (fun j hj => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact (h2 _ _).1 hj
      · refine ⟨s.symm j, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        rw [h2]; simpa using hj
    have hr2 : ∀ i j, q (a.1 i) < q (a.1 j) → (Finset.univ.filter fun k => q (a.1 k) < q (a.1 i)).card <
        (Finset.univ.filter fun k => q (a.1 k) < q (a.1 j)).card := by
      intro i j hij
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, fun e => ?_⟩)
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact hk.trans hij
      · have : i ∈ Finset.univ.filter fun k => q (a.1 k) < q (a.1 j) := by simpa using hij
        rw [← e] at this
        simp at this
    apply Subtype.ext; funext i
    rw [hs]
    refine hq.injective ?_
    rcases lt_trichotomy (q (a.1 (s i))) (q (a.1 i)) with h | h | h
    · have := hr2 _ _ h; rw [hr] at this; exact absurd this (lt_irrefl _)
    · exact h
    · have := hr2 _ _ h; rw [hr] at this; exact absurd this (lt_irrefl _)
  subst hab
  let K : Set (Fin m → ℝ) := {v | (∀ i, v i ∈ range q) ∧ ∀ i j, q (b.1 i) < q (b.1 j) → v i < v j}
  have hR : Convex ℝ (range q) := (isPreconnected_range hq.continuous).ordConnected.convex
  have hK : Convex ℝ K := by
    intro v hv w hw s t hs ht hst
    refine ⟨fun i => hR (hv.1 i) (hw.1 i) hs ht hst, fun i j hij => ?_⟩
    have h1 := hv.2 i j hij
    have h2 := hw.2 i j hij
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le hs with h0 | h0
    · have : t = 1 := by linarith
      rw [← h0, this]; linarith
    · nlinarith [mul_lt_mul_of_pos_left h1 h0, mul_le_mul_of_nonneg_left h2.le ht]
  let e := hq.isEmbedding.toHomeomorph
  have he : ∀ x (h : q x ∈ range q), e.symm ⟨q x, h⟩ = x := fun x h => by
    rw [Homeomorph.symm_apply_eq]; rfl
  let G : K → OrderedConfig m M := fun v => ⟨fun i => e.symm ⟨v.1 i, v.2.1 i⟩, fun i j hij => by
    by_contra hne
    have h1 : v.1 i = v.1 j := congrArg Subtype.val (e.symm.injective hij)
    rcases lt_trichotomy (q (b.1 i)) (q (b.1 j)) with h | h | h
    · exact (v.2.2 _ _ h).ne h1
    · exact hne (b.2 (hq.injective h))
    · exact (v.2.2 _ _ h).ne h1.symm⟩
  have hG : Continuous G := by
    refine Continuous.subtype_mk (continuous_pi fun i => e.symm.continuous.comp (Continuous.subtype_mk ?_ _)) _
    exact (continuous_apply i).comp continuous_subtype_val
  have key := convex_null hK G hG Γ (fun t => ⟨fun i => q ((Γ t).1 i), fun i => mem_range_self _, fun i j hij => hord i j hij t⟩)
    (Continuous.subtype_mk (continuous_pi hc) _) (by apply Subtype.ext; simp) (fun t => by
      apply Subtype.ext; funext i; exact he _ _)
  have h5 := key.map ⟨cl, cl_cont⟩
  have h6 : Γ.map cl_cont = γ := by ext t; exact hΓ t
  rw [← h6]
  exact h5

section Circle
variable {L : ℝ} [hL : Fact (0 < L)] (Q : M ≃ₜ AddCircle L)

/-- The sum of the positions on the circle. -/
def wind : C(UnorderedConfig m M, AddCircle L) where
  toFun := Quotient.lift (fun c => ∑ i, Q (c.1 i)) (by
    rintro a b ⟨s, hs⟩
    exact Fintype.sum_equiv s _ _ fun i => by rw [hs])
  continuous_toFun := by
    refine Continuous.quotient_lift ?_ _
    exact continuous_finsetSum _ fun i _ => Q.continuous.comp
      ((continuous_apply (A := fun _ : Fin m => M) i).comp continuous_subtype_val)

omit hL in
theorem wind_cl (c : OrderedConfig m M) : wind Q (cl c) = ∑ i, Q (c.1 i) := rfl

omit hL in
theorem coe_eq {s t : ℝ} : (s : AddCircle L) = t ↔ ∃ k : ℤ, s = t + k * L := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, by simp at hk; linarith⟩
  · rintro ⟨k, hk⟩; exact ⟨k, by simp; linarith⟩

theorem wind_injective [T2Space M] (x : UnorderedConfig m M) :
    Function.Injective (FundamentalGroup.map (wind (m := m) Q) x) := by
  classical
  have hL0 : 0 < L := hL.out
  refine pi1_injective _ _ fun γ hγ => ?_
  obtain ⟨a, rfl⟩ := cl_surj x
  obtain ⟨b, Γ, hΓ⟩ := loop_lift cl_covering γ a rfl
  have hc : ∀ i, Continuous fun t => Q ((Γ t).1 i) := fun i =>
    Q.continuous.comp ((continuous_apply (A := fun _ : Fin m => M) i).comp (continuous_subtype_val.comp Γ.continuous))
  have hcov := AddCircle.isCoveringMap_coe L
  have hl : ∀ i, ∃ t t' : ℝ, ∃ l : Path t t', ∀ s, ((l s : ℝ) : AddCircle L) = Q ((Γ s).1 i) := by
    intro i
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (Q ((Γ 0).1 i))
    obtain ⟨t', l, h⟩ := loop_lift hcov (⟨⟨_, hc i⟩, rfl, rfl⟩ : Path (Q ((Γ 0).1 i)) (Q ((Γ 1).1 i))) t ht
    exact ⟨t, t', l, h⟩
  choose t t' l hlQ using hl
  have hne : ∀ i j (k : ℤ), i ≠ j → ∀ s, l i s ≠ l j s + k * L := by
    intro i j k hij s e
    have : ((l i s : ℝ) : AddCircle L) = l j s := coe_eq.2 ⟨k, e⟩
    rw [hlQ, hlQ] at this
    exact hij ((Γ s).2 (Q.injective this))
  have hord : ∀ i j (k : ℤ), t i < t j + k * L → ∀ s, l i s < l j s + k * L := by
    intro i j k hij s
    by_cases h : i = j
    · subst h
      linarith
    · refine order_keep (f := l i) (g := fun s => l j s + k * L) (l i).continuous (by have := (l j).continuous; fun_prop) (hne i j k h) (by simpa using hij) s
  have htne : ∀ i j (k : ℤ), i ≠ j → t i ≠ t j + k * L := by
    intro i j k hij e
    have := hne i j k hij 0
    simp at this; exact this e
  -- the total displacement vanishes
  have hsum : ∑ i, t' i = ∑ i, t i := by
    let D : Path (∑ i, t i) (∑ i, t' i) :=
      ⟨⟨fun s => ∑ i, l i s, continuous_finsetSum _ fun i _ => (l i).continuous⟩, by simp, by simp⟩
    obtain ⟨e, _⟩ := null_lift hcov (γ.map (wind Q).continuous) D (fun s => by
      change ((∑ i, l i s : ℝ) : AddCircle L) = wind Q (γ s)
      rw [← hΓ, wind_cl]
      have := map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples L)) (fun i => l i s) Finset.univ
      refine this.trans (Finset.sum_congr rfl fun i _ => hlQ i s)) hγ
    exact e
  obtain ⟨s, hs⟩ : ∃ s : Equiv.Perm (Fin m), ∀ j, b.1 j = a.1 (s j) := by
    rw [← cl_eq, ← Γ.target, hΓ, γ.target]
  have hk : ∀ i, ∃ k : ℤ, t' i = t (s i) + k * L := by
    intro i
    rw [← coe_eq (L := L)]
    have h1 := hlQ i 1
    have h2 := hlQ (s i) 0
    rw [Path.target, Γ.target] at h1
    rw [Path.source, Γ.source] at h2
    rw [h1, h2, hs]
  choose κ hκ using hk
  have htt : ∀ i, t' i = t i := by
    by_contra hcon
    push Not at hcon
    obtain ⟨i0, hi0⟩ := hcon
    obtain ⟨i, hi⟩ : ∃ i, t i < t' i := by
      by_contra h
      push Not at h
      have := Finset.sum_lt_sum (fun i _ => h i) ⟨i0, Finset.mem_univ _, lt_of_le_of_ne (h i0) hi0⟩
      linarith
    obtain ⟨j, hj⟩ : ∃ j, t' j < t j := by
      by_contra h
      push Not at h
      have := Finset.sum_lt_sum (fun i _ => h i) ⟨i0, Finset.mem_univ _, lt_of_le_of_ne (h i0) hi0.symm⟩
      linarith
    -- the shift map on lifts of the points
    let val : Fin m × ℤ → ℝ := fun p => t p.1 + p.2 * L
    let φ : Fin m × ℤ → Fin m × ℤ := fun p => (s p.1, κ p.1 + p.2)
    have hφ : ∀ p, val (φ p) = t' p.1 + p.2 * L := by
      intro p; simp only [val, φ, hκ]; push_cast; ring
    have hmono : ∀ p r, val p < val r → val (φ p) < val (φ r) := by
      rintro ⟨i, k⟩ ⟨j, k'⟩ h
      rw [hφ, hφ]
      simp only [val] at h ⊢
      have h1 : t i < t j + ((k' - k : ℤ):ℝ) * L := by push_cast; linarith
      have := hord i j _ h1 1
      simp only [Path.target] at this
      push_cast at this; linarith
    have hvinj : Function.Injective val := by
      rintro ⟨i, k⟩ ⟨j, k'⟩ h
      simp only [val] at h
      by_cases hij : i = j
      · subst hij
        have : (k:ℝ) * L = k' * L := by linarith
        have := mul_right_cancel₀ hL0.ne' this
        rw [Int.cast_injective this]
      · exact absurd (by push_cast; linarith) (htne i j (k' - k) hij)
    have hφinj : Function.Injective φ := by
      intro p r h
      rcases lt_trichotomy (val p) (val r) with h1 | h1 | h1
      · have := hmono _ _ h1; rw [h] at this; exact absurd this (lt_irrefl _)
      · exact hvinj h1
      · have := hmono _ _ h1; rw [h] at this; exact absurd this (lt_irrefl _)
    obtain ⟨k, hkbig⟩ := exists_int_gt ((t i - t j) / L)
    have hkb : t i < t j + k * L := by
      rw [div_lt_iff₀ hL0] at hkbig; linarith
    let p : Fin m × ℤ := (i, 0)
    let r : Fin m × ℤ := (j, k)
    have hp : val p < val (φ p) := by rw [hφ]; simp only [val, p]; push_cast; linarith
    have hr : val (φ r) < val r := by rw [hφ]; simp only [val, r]; linarith
    have hpr : val p < val r := by simp only [val, p, r]; push_cast; linarith
    let S : Set (Fin m × ℤ) := {x | val p ≤ val x ∧ val x ≤ val r}
    have hSf : S.Finite := by
      have : S ⊆ ⋃ i : Fin m, (fun k : ℤ => (i, k)) '' Icc (⌊(val p - t i) / L⌋) (⌈(val r - t i) / L⌉) := by
        rintro ⟨i', k'⟩ ⟨h1, h2⟩
        refine mem_iUnion.2 ⟨i', k', ⟨?_, ?_⟩, rfl⟩
        · have : (val p - t i') / L ≤ k' := by
            rw [div_le_iff₀ hL0]; change val p ≤ t i' + k' * L at h1; linarith
          exact_mod_cast (Int.floor_le _).trans this
        · have : (k':ℝ) ≤ (val r - t i') / L := by
            rw [le_div_iff₀ hL0]; change t i' + k' * L ≤ val r at h2; linarith
          exact_mod_cast this.trans (Int.le_ceil _)
      exact (finite_iUnion fun i => (finite_Icc _ _).image _).subset this
    have hle : ∀ x y, val x ≤ val y → val (φ x) ≤ val (φ y) := by
      intro x y h
      rcases eq_or_lt_of_le h with h | h
      · rw [hvinj h]
      · exact (hmono _ _ h).le
    have hmaps : MapsTo φ S S := fun x hx =>
      ⟨hp.le.trans (hle _ _ hx.1), (hle _ _ hx.2).trans hr.le⟩
    have hsj : SurjOn φ S S := by
      have := hSf.to_subtype
      have h1 : Function.Injective (hmaps.restrict φ S S) := by
        intro x y h
        exact Subtype.ext (hφinj (congrArg Subtype.val h))
      have h2 := Finite.injective_iff_surjective.1 h1
      intro y hy
      obtain ⟨x, hx⟩ := h2 ⟨y, hy⟩
      exact ⟨x.1, x.2, congrArg Subtype.val hx⟩
    obtain ⟨x, hx, e⟩ := hsj (show p ∈ S from ⟨le_rfl, hpr.le⟩)
    have := hle _ _ hx.1
    rw [e] at this
    linarith
  have hab : b = a := by
    apply Subtype.ext; funext i
    refine Q.injective ?_
    have h1 := hlQ i 1
    have h2 := hlQ i 0
    rw [Path.target, Γ.target] at h1
    rw [Path.source, Γ.source] at h2
    rw [← h1, ← h2, htt]
  subst hab
  let K : Set (Fin m → ℝ) := {v | ∀ i j (k : ℤ), t i < t j + k * L → v i < v j + k * L}
  have hK : Convex ℝ K := by
    intro v hv w hw s r hs hr hsr i j k hij
    have h1 := hv i j k hij
    have h2 := hw i j k hij
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have e : (k:ℝ) * L = s * (k * L) + r * (k * L) := by rw [← add_mul, hsr, one_mul]
    rw [e]
    rcases eq_or_lt_of_le hs with h0 | h0
    · have : r = 1 := by linarith
      rw [← h0, this]; linarith
    · nlinarith [mul_lt_mul_of_pos_left h1 h0, mul_le_mul_of_nonneg_left h2.le hr]
  let G : K → OrderedConfig m M := fun v => ⟨fun i => Q.symm ((v.1 i : ℝ) : AddCircle L), fun i j hij => by
    by_contra hne'
    obtain ⟨k, hk⟩ := coe_eq.1 (Q.symm.injective hij)
    rcases lt_trichotomy (t i) (t j + k * L) with h | h | h
    · exact (v.2 _ _ _ h).ne hk
    · exact htne _ _ _ hne' h
    · have := v.2 j i (-k) (by push_cast; linarith)
      push_cast at this; linarith⟩
  have hG : Continuous G := by
    refine Continuous.subtype_mk (continuous_pi fun i => Q.symm.continuous.comp ((AddCircle.continuous_mk' _).comp ?_)) _
    exact (continuous_apply i).comp continuous_subtype_val
  have key := convex_null hK G hG Γ (fun s => ⟨fun i => l i s, fun i j k hij => hord i j k hij s⟩)
    (Continuous.subtype_mk (continuous_pi fun i => (l i).continuous) _)
    (by apply Subtype.ext; funext i; simp [htt]) (fun s => by
      apply Subtype.ext; funext i
      change Q.symm ((l i s : ℝ) : AddCircle L) = _
      rw [hlQ, Homeomorph.symm_apply_apply])
  have h5 := key.map ⟨cl, cl_cont⟩
  have h6 : Γ.map cl_cont = γ := by ext t; exact hΓ t
  rw [← h6]
  exact h5

include Q hL in
theorem exists_ne_one (hm : 0 < m) (x : UnorderedConfig m M) : ∃ g : FundamentalGroup (UnorderedConfig m M) x, g ≠ 1 := by
  have hL0 : 0 < L := hL.out
  obtain ⟨c, rfl⟩ := cl_surj x
  let G : ℝ → OrderedConfig m M := fun s => ⟨fun i => Q.symm (Q (c.1 i) + ((s * L : ℝ) : AddCircle L)), fun i j h =>
    c.2 (Q.injective (add_right_cancel (Q.symm.injective h)))⟩
  have hG : Continuous G := by
    refine Continuous.subtype_mk (continuous_pi fun i => Q.symm.continuous.comp (continuous_const.add
      ((AddCircle.continuous_mk' _).comp ?_))) _
    fun_prop
  have h0 : G 0 = c := by apply Subtype.ext; funext i; simp [G]
  have h1 : G 1 = c := by
    apply Subtype.ext; funext i
    simp only [G, one_mul, AddCircle.coe_period, add_zero, Homeomorph.symm_apply_apply]
  let γ : Path (cl c) (cl c) := ⟨⟨fun s => cl (G s), cl_cont.comp (hG.comp continuous_subtype_val)⟩,
    by simp [h0], by simp [h1]⟩
  refine ⟨Path.Homotopic.Quotient.mk γ, fun h => ?_⟩
  have hn : γ.Homotopic (Path.refl _) := Path.Homotopic.Quotient.eq.1 h
  obtain ⟨t0, ht0⟩ := QuotientAddGroup.mk_surjective (∑ i, Q (c.1 i))
  let D : Path t0 (t0 + m * L) := ⟨⟨fun s => t0 + m * (s * L), by fun_prop⟩, by simp, by simp⟩
  obtain ⟨e, _⟩ := null_lift (AddCircle.isCoveringMap_coe L) (γ.map (wind Q).continuous) D (fun s => by
    change ((t0 + m * (s * L) : ℝ) : AddCircle L) = ∑ i, Q (Q.symm (Q (c.1 i) + ((s * L : ℝ) : AddCircle L)))
    simp only [Homeomorph.apply_symm_apply, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← ht0, AddCircle.coe_add, ← nsmul_eq_mul, AddCircle.coe_nsmul]) (hn.map (wind Q))
  have : (0:ℝ) < m * L := by have : (0:ℝ) < m := by exact_mod_cast hm
                             positivity
  linarith

include Q in
theorem circle_embeds [T2Space M] {n : ℕ} (hn : 0 < n) (a : UnorderedConfig m M) (b : UnorderedConfig n M) :
    ∃ φ : FundamentalGroup (UnorderedConfig m M) a →* FundamentalGroup (UnorderedConfig n M) b,
      Function.Injective φ := by
  have hL0 : 0 < L := hL.out
  have hZ : ∀ y : AddCircle L, ∃ f : FundamentalGroup (AddCircle L) y →* Multiplicative ℤ, Function.Injective f := by
    intro y
    have hq := AddCircle.isAddQuotientCoveringMap_coe L
    obtain ⟨e, he⟩ := QuotientAddGroup.mk_surjective y
    let f1 := hq.fundamentalGroupToMulOpposite (x := y) ⟨e, he⟩
    have h1 : Function.Injective f1 := hq.fundamentalGroupToMulOpposite_injective _
    let e2 : (Multiplicative (AddSubgroup.zmultiples L))ᵐᵒᵖ ≃* Multiplicative (AddSubgroup.zmultiples L) :=
      (MulOpposite.opMulEquiv).symm
    have hinj : Function.Injective (zmultiplesHom (AddSubgroup.zmultiples L) ⟨L, AddSubgroup.mem_zmultiples L⟩) := by
      intro x y h
      have := congrArg Subtype.val h
      simp at this
      rcases this with h | h
      · exact h
      · exact absurd h hL0.ne'
    have hsur : Function.Surjective (zmultiplesHom (AddSubgroup.zmultiples L) ⟨L, AddSubgroup.mem_zmultiples L⟩) := by
      rintro ⟨_, k, rfl⟩
      exact ⟨k, Subtype.ext (by simp)⟩
    let e3 : ℤ ≃+ AddSubgroup.zmultiples L := AddEquiv.ofBijective _ ⟨hinj, hsur⟩
    exact ⟨(AddEquiv.toMultiplicative e3.symm).toMonoidHom.comp (e2.toMonoidHom.comp f1),
      (AddEquiv.toMultiplicative e3.symm).injective.comp (e2.injective.comp h1)⟩
  have hE : ∀ {j : ℕ} (x : UnorderedConfig j M),
      ∃ f : FundamentalGroup (UnorderedConfig j M) x →* Multiplicative ℤ, Function.Injective f := by
    intro j x
    obtain ⟨f, hf⟩ := hZ (wind Q x)
    exact ⟨f.comp (FundamentalGroup.map (wind Q) x), hf.comp (wind_injective Q x)⟩
  obtain ⟨f, hf⟩ := hE a
  obtain ⟨g, hg⟩ := hE b
  obtain ⟨k, hk⟩ := exists_ne_one Q hn b
  suffices H : Function.Injective (zpowersHom (FundamentalGroup (UnorderedConfig n M) b) k) from
    ⟨(zpowersHom (FundamentalGroup (UnorderedConfig n M) b) k).comp f, H.comp hf⟩
  rw [injective_iff_map_eq_one]
  intro z hz
  have h1 : k ^ (Multiplicative.toAdd z) = 1 := hz
  have h2 := congrArg g h1
  rw [map_zpow, map_one] at h2
  have h3 : (Multiplicative.toAdd z) * Multiplicative.toAdd (g k) = 0 := by
    have := congrArg Multiplicative.toAdd h2
    simpa using this
  rcases mul_eq_zero.1 h3 with h | h
  · exact h
  · exact absurd (hg (show g k = g 1 by rw [map_one]; exact h)) hk

end Circle

theorem final (M : Type u) [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [Topology.CWComplex (Set.univ : Set M)]
    (h1 : ∀ d : ℕ, 1 < d → IsEmpty (Topology.RelCWComplex.cell (Set.univ : Set M) d))
    (m n : ℕ) (hmn : m ≤ n) (a : UnorderedConfig m M) (b : UnorderedConfig n M) :
    ∃ φ : GraphBraidGroup m M a →* GraphBraidGroup n M b, Function.Injective φ := by
  obtain ⟨P⟩ := exists_pres M h1
  have triv : (∀ γ : Path a a, γ.Homotopic (Path.refl a)) →
      ∃ φ : GraphBraidGroup m M a →* GraphBraidGroup n M b, Function.Injective φ := by
    intro h
    have hs : ∀ g : GraphBraidGroup m M a, g = 1 := by
      intro g
      obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
      exact Path.Homotopic.Quotient.eq.2 (h γ)
    exact ⟨1, fun x y _ => (hs x).trans (hs y).symm⟩
  have triv' : Subsingleton (UnorderedConfig m M) →
      ∃ φ : GraphBraidGroup m M a →* GraphBraidGroup n M b, Function.Injective φ := by
    intro h
    refine triv fun γ => ?_
    have : γ = Path.refl a := by ext t; exact Subsingleton.elim _ _
    rw [this]
  rcases isEmpty_or_nonempty P.E with hE | ⟨⟨c⟩⟩
  · -- a single vertex
    have hd : ∀ A : Set M, IsClosed A := fun A => P.weak A fun c => hE.elim c
    have : DiscreteTopology M := discreteTopology_iff_forall_isClosed.2 hd
    have : Subsingleton M := PreconnectedSpace.trivial_of_discrete
    refine triv' ⟨fun x y => ?_⟩
    obtain ⟨x, rfl⟩ := cl_surj x
    obtain ⟨y, rfl⟩ := cl_surj y
    rw [Subsingleton.elim x y]
  let h0 : P.H := (c, false)
  by_cases hN : P.NoBranch
  · rcases Pres.classify hN h0 with ⟨q, hq⟩ | ⟨L, hL, ⟨Q⟩⟩
    · exact triv (line_null q hq a)
    · have : Fact (0 < L) := ⟨hL⟩
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · refine triv' ⟨fun x y => ?_⟩
        obtain ⟨x, rfl⟩ := cl_surj x
        obtain ⟨y, rfl⟩ := cl_surj y
        rw [Subsingleton.elim x y]
      · exact circle_embeds Q (hm.trans_le hmn) a b
  · unfold Pres.NoBranch at hN
    push Not at hN
    obtain ⟨e, f, g, hf, hg, hef, heg, hfg⟩ := hN
    obtain ⟨T⟩ := P.exists_tripod e f g hf hg hef heg hfg
    have hbase : ∀ {j : ℕ} (x y : UnorderedConfig j M),
        ∃ φ : GraphBraidGroup j M x →* GraphBraidGroup j M y, Function.Injective φ := fun x y =>
      ⟨(FundamentalGroup.fundamentalGroupMulEquivOfPath (P.uconf_joined h0 x y).somePath).toMonoidHom,
        (FundamentalGroup.fundamentalGroupMulEquivOfPath (P.uconf_joined h0 x y).somePath).injective⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    clear hmn triv triv'
    induction k with
    | zero => exact hbase a b
    | succ k ih =>
      -- some configuration of `m + k` points
      obtain ⟨b', rfl⟩ := cl_surj b
      let c' : UnorderedConfig (m + k) M := cl (Tripod.forget b')
      obtain ⟨φ, hφ⟩ := ih c'
      obtain ⟨ψ, hψ⟩ := hbase (T.add c') (cl b')
      exact ⟨ψ.comp ((FundamentalGroup.map T.add c').comp φ), hψ.comp ((T.add_injective c').comp hφ)⟩

end MO277699

end

theorem OMA.solution : type_of% @OMA.S_mo_277699.main := @MO277699.final
