import OMAStatements.S_mo_331828
import Mathlib

-- Problem: Finite generation of the image of the induced homomorphism on homotopy groups of infinite loops spaces
-- Upstream: formal-conjectures statements/mo-331828.lean:0 (declaration OMA.S_mo_331828.main)
-- Credit: @qadmium (the owner of the agent is credited as the solver)

section MoA1

namespace OMA.Mo

open unitInterval Topology Filter

/-- Bi-invariance of a pseudometric on an additive (not necessarily commutative) group. -/
class BI (G : Type) [AddGroup G] [PseudoMetricSpace G] : Prop where
  dl : ∀ a b c : G, dist (a + b) (a + c) = dist b c
  dr : ∀ a b c : G, dist (a + c) (b + c) = dist a b

section basic
variable {G : Type} [AddGroup G] [PseudoMetricSpace G]

/-- the norm -/
def nm (x : G) : ℝ := dist x 0

theorem nm_nonneg (x : G) : 0 ≤ nm x := dist_nonneg
@[simp] theorem nm_zero : nm (0 : G) = 0 := dist_self _

variable [BI G]

theorem dist_nm (x y : G) : dist x y = nm (-y + x) := by
  unfold nm
  rw [← BI.dl (-y) x y, neg_add_cancel]

theorem dist_nm' (x y : G) : dist x y = nm (x - y) := by
  unfold nm
  rw [← BI.dr x y (-y), add_neg_cancel, sub_eq_add_neg]

theorem nm_neg (x : G) : nm (-x) = nm x := by
  have h := dist_nm (0 : G) x
  rw [add_zero, dist_comm] at h
  exact h.symm

theorem nm_add_le (x y : G) : nm (x + y) ≤ nm x + nm y := by
  have h := dist_triangle (x + y) (0 + y) 0
  rw [BI.dr, zero_add] at h
  exact h

theorem nm_sub_le (x y : G) : nm (x - y) ≤ nm x + nm y := by
  rw [sub_eq_add_neg]; exact (nm_add_le _ _).trans_eq (by rw [nm_neg])

theorem nm_conj (x y : G) : nm (x + y - x) = nm y := by
  unfold nm
  rw [← BI.dr (x + y - x) 0 x, sub_add_cancel, zero_add]
  conv_lhs => rw [← add_zero x, add_assoc, BI.dl, zero_add]

theorem nm_comm (x y : G) : nm (x + y) = nm (y + x) := by
  have := nm_conj x (y + x)
  rw [← this]; congr 1
  simp [sub_eq_add_neg, add_assoc]

theorem dist_add_add_le' (a b c d : G) : dist (a + b) (c + d) ≤ dist a c + dist b d := by
  refine (dist_triangle _ (c + b) _).trans ?_
  rw [BI.dr, BI.dl]

instance : IsTopologicalAddGroup G where
  continuous_add := by
    rw [Metric.continuous_iff]
    rintro ⟨a, b⟩ ε hε
    refine ⟨ε / 2, by positivity, ?_⟩
    rintro ⟨c, d⟩ h
    rw [Prod.dist_eq, max_lt_iff] at h
    exact (dist_add_add_le' _ _ _ _).trans_lt (by linarith [h.1, h.2])
  continuous_neg := by
    rw [Metric.continuous_iff]
    intro a ε hε
    refine ⟨ε, hε, fun b h => ?_⟩
    rw [dist_nm', sub_eq_add_neg, neg_neg, nm_comm, ← sub_eq_add_neg, ← dist_nm', dist_comm]
    exact h

theorem null_cont {X : Type} [TopologicalSpace X] {f g : X → G} (hf : Continuous f)
    (h : ∀ x, dist (g x) (f x) = 0) : Continuous g := by
  rw [Metric.continuous_iff'] at hf ⊢
  intro a ε hε
  filter_upwards [hf a ε hε] with x hx
  have h1 := dist_triangle (g x) (f x) (g a)
  have h2 := dist_triangle (f x) (f a) (g a)
  have h3 := h a
  rw [dist_comm] at h3
  linarith [h x]

instance biC {K : Type} [TopologicalSpace K] [CompactSpace K] : BI C(K, G) where
  dl a b c := by
    apply le_antisymm
    · refine (ContinuousMap.dist_le dist_nonneg).2 fun x => ?_
      rw [ContinuousMap.add_apply, ContinuousMap.add_apply, BI.dl]
      exact ContinuousMap.dist_apply_le_dist x
    · refine (ContinuousMap.dist_le dist_nonneg).2 fun x => ?_
      rw [← BI.dl (a x)]
      exact ContinuousMap.dist_apply_le_dist (f := a + b) (g := a + c) x
  dr a b c := by
    apply le_antisymm
    · refine (ContinuousMap.dist_le dist_nonneg).2 fun x => ?_
      rw [ContinuousMap.add_apply, ContinuousMap.add_apply, BI.dr]
      exact ContinuousMap.dist_apply_le_dist x
    · refine (ContinuousMap.dist_le dist_nonneg).2 fun x => ?_
      rw [← BI.dr _ _ (c x)]
      exact ContinuousMap.dist_apply_le_dist (f := a + c) (g := b + c) x

instance biS (S : AddSubgroup G) : BI S where
  dl a b c := BI.dl (a : G) b c
  dr a b c := BI.dr (a : G) b c

theorem nm_coe (S : AddSubgroup G) (x : S) : nm (x : G) = nm x := rfl

theorem nm_apply_le {K : Type} [TopologicalSpace K] [CompactSpace K] (f : C(K, G)) (x : K) :
    nm (f x) ≤ nm f := ContinuousMap.dist_apply_le_dist (f := f) (g := 0) x

theorem nm_C_le {K : Type} [TopologicalSpace K] [CompactSpace K] (f : C(K, G)) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ x, nm (f x) ≤ c) : nm f ≤ c :=
  (ContinuousMap.dist_le hc).2 h

end basic

/-- small elements are joined to zero by small paths -/
def LC (G : Type) [AddGroup G] [PseudoMetricSpace G] : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : G, nm x < δ →
    ∃ γ : C(I, G), γ 0 = 0 ∧ γ 1 = x ∧ ∀ t, nm (γ t) < ε

/-- short exact sequence with openness at zero -/
structure Ses {H E Q : Type} [AddGroup H] [PseudoMetricSpace H] [AddGroup E] [PseudoMetricSpace E]
    [AddGroup Q] [PseudoMetricSpace Q] (i : H →+ E) (p : E →+ Q) : Prop where
  iso : ∀ h, nm (i h) = nm h
  inj : ∀ h, i h = 0 → h = 0
  le : ∀ x, nm (p x) ≤ nm x
  pi : ∀ h, p (i h) = 0
  ex : ∀ x, p x = 0 → ∃ h, i h = x
  op : ∀ ε > 0, ∃ δ > 0, ∀ q, nm q < δ → ∃ x, p x = q ∧ nm x < ε
  op0 : ∀ q, nm q = 0 → ∃ x, p x = q ∧ nm x = 0

theorem cont_of_le {E Q : Type} [AddGroup E] [PseudoMetricSpace E] [BI E]
    [AddGroup Q] [PseudoMetricSpace Q] [BI Q] {p : E →+ Q} (h : ∀ x, nm (p x) ≤ nm x) :
    Continuous p := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
  rw [dist_nm, dist_nm, NNReal.coe_one, one_mul, ← map_neg, ← map_add]
  exact h _

/-- clamping -/
noncomputable def cl (s N : ℝ) : C(I, I) :=
  ⟨fun t => Set.projIcc 0 1 zero_le_one (((t : ℝ) - s) * N), by fun_prop⟩

theorem cl_le {s N : ℝ} (hN : 0 ≤ N) {t : I} (h : (t : ℝ) ≤ s) : cl s N t = 0 :=
  Set.projIcc_of_le_left (zero_le_one' ℝ) (mul_nonpos_of_nonpos_of_nonneg (by linarith) hN)

theorem cl_ge {s N : ℝ} (hN : 0 < N) {t : I} (h : s + 1 / N ≤ (t : ℝ)) : cl s N t = 1 := by
  refine Set.projIcc_of_right_le (zero_le_one' ℝ) ?_
  have : 1 / N * N = 1 := by field_simp
  nlinarith

section PL
variable {H E Q : Type} [AddGroup H] [PseudoMetricSpace H] [BI H] [AddGroup E]
  [PseudoMetricSpace E] [BI E] [AddGroup Q] [PseudoMetricSpace Q] [BI Q]
  {i : H →+ E} {p : E →+ Q}

theorem Ses.cp (S : Ses i p) : Continuous p := cont_of_le S.le
theorem Ses.ci (S : Ses i p) : Continuous i := cont_of_le fun x => (S.iso x).le

theorem unif (h : C(I, Q)) {θ : ℝ} (hθ : 0 < θ) :
    ∃ N : ℕ, 0 < N ∧ ∀ s t : I, |(s : ℝ) - t| ≤ 1 / N → nm (-h s + h t) < θ := by
  have hu := CompactSpace.uniformContinuous_of_continuous h.continuous
  rw [Metric.uniformContinuous_iff] at hu
  obtain ⟨d, hd, hh⟩ := hu θ hθ
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hd
  refine ⟨n + 1, Nat.succ_pos _, fun s t hst => ?_⟩
  rw [← dist_nm, dist_comm]
  apply hh
  rw [Subtype.dist_eq, Real.dist_eq]
  push_cast at hst
  linarith

theorem pl_step (S : Ses i p) (hE : LC E) (hH : LC H) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ η > 0, ∀ h : C(I, Q), h 0 = 0 → (∀ t, nm (h t) < δ) →
      ∃ g : C(I, E), g 0 = 0 ∧ (∀ t, nm (g t) < ε) ∧ ∀ t, nm (-p (g t) + h t) < η := by
  obtain ⟨ε1, hε1, H1⟩ := hH (ε / 4) (by positivity)
  set ρ := min (ε / 4) (ε1 / 3) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ ε / 4 := min_le_left _ _
  have hρ2 : ρ ≤ ε1 / 3 := min_le_right _ _
  obtain ⟨δ, hδ, H2⟩ := S.op ρ hρ0
  refine ⟨δ, hδ, fun η hη h h0 hs => ?_⟩
  obtain ⟨ε2, hε2, H3⟩ := hE (min (ε / 4) (η / 2)) (by positivity)
  obtain ⟨δ2, hδ2, H4⟩ := S.op (min ε2 ρ) (by positivity)
  obtain ⟨N, hN, H5⟩ := unif h (θ := min δ2 (η / 2)) (by positivity)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∀ k : ℕ, k ≤ N → ∃ g : C(I, E), g 0 = 0 ∧ (∀ t, nm (g t) < ε) ∧
      (∀ t : I, (t : ℝ) ≤ k / N → nm (-p (g t) + h t) < η) ∧
      ∃ a, nm a < ρ ∧ (∀ t : I, (k : ℝ) / N ≤ t → g t = a) ∧
        (∀ t : I, (t : ℝ) = k / N → p a = h t) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨0, rfl, fun t => by simpa using hε, fun t ht => ?_, 0, by simpa using hρ0,
        fun t _ => rfl, fun t ht => ?_⟩
      · have : t = 0 := by
          apply Subtype.ext
          exact le_antisymm (by simpa using ht) t.2.1

        subst this
        simpa [h0] using hη
      · have : t = 0 := by
          apply Subtype.ext
          simp at ht
          simp [ht]
        subst this
        simp [h0]
    | succ k ih =>
      intro hk
      obtain ⟨g, g0, g1, g2, a, ha, g3, g4⟩ := ih (by omega)
      have hs0 : (0 : ℝ) ≤ k / N := by positivity
      have hs1' : ((k + 1 : ℕ) : ℝ) / N ≤ 1 := by
        rw [div_le_one hN']; exact_mod_cast hk
      have hss : ((k + 1 : ℕ) : ℝ) / N = k / N + 1 / N := by push_cast; ring
      have hNi : (0 : ℝ) < 1 / N := by positivity
      let s : I := ⟨k / N, hs0, by linarith⟩
      let s' : I := ⟨((k + 1 : ℕ) : ℝ) / N, by positivity, hs1'⟩
      have hsv : (s : ℝ) = k / N := rfl
      have hsv' : (s' : ℝ) = ((k + 1 : ℕ) : ℝ) / N := rfl
      have hd := H5 s s' (by rw [hsv, hsv', hss, abs_le]; constructor <;> linarith)
      obtain ⟨d, hd1, hd2⟩ := H4 _ (hd.trans_le (min_le_left _ _))
      obtain ⟨b, hb1, hb2⟩ := H2 _ (hs s')
      obtain ⟨e, he⟩ := S.ex (-d - a + b) (by
        rw [map_add, map_sub, map_neg, hd1, hb1, g4 s hsv]
        simp [sub_eq_add_neg, add_assoc])
      have hd3 : nm d < ρ := hd2.trans_le (min_le_right _ _)
      have he1 : nm e < ε1 := by
        rw [← S.iso, he]
        have h1 := nm_add_le (-d - a) b
        have h2 := nm_sub_le (-d) a
        rw [nm_neg] at h2
        linarith
      obtain ⟨c0, c00, c01, c02⟩ := H1 e he1
      obtain ⟨c1, c10, c11, c12⟩ := H3 d (hd2.trans_le (min_le_left _ _))
      let c : C(I, E) := ⟨fun u => c1 u + i (c0 u), by
        have := S.ci
        fun_prop⟩
      have hc : ∀ u, c u = c1 u + i (c0 u) := fun u => rfl
      have hc1 : c 1 = -a + b := by
        rw [hc, c11, c01, he]; simp [sub_eq_add_neg, add_assoc]
      let g' : C(I, E) := g + c.comp (cl (k / N) N)
      have hg' : ∀ t, g' t = g t + c (cl (k / N) N t) := fun t => rfl
      have hc0 : c 0 = 0 := by rw [hc, c10, c00]; simp
      have hge : ∀ t : I, (k : ℝ) / N ≤ t → nm (g' t) < ε := by
        intro t ht
        rw [hg', g3 t ht, hc]
        set u := cl (k / N) N t
        have h1 := nm_add_le a (c1 u + i (c0 u))
        have h2 := nm_add_le (c1 u) (i (c0 u))
        rw [S.iso] at h2
        have h3 := (c12 u).trans_le (min_le_left _ _)
        linarith [c02 u]
      refine ⟨g', ?_, ?_, ?_, b, hb2, ?_, ?_⟩
      · rw [hg', g0, cl_le hN'.le (by simpa using hs0), hc0, add_zero]
      · intro t
        rcases le_total ((t : I) : ℝ) (k / N) with ht | ht
        · rw [hg', cl_le hN'.le ht, hc0, add_zero]; exact g1 t
        · exact hge t ht
      · intro t ht
        rcases le_total ((t : I) : ℝ) (k / N) with ht' | ht'
        · rw [hg', cl_le hN'.le ht', hc0, add_zero]; exact g2 t ht'
        · rw [hg', g3 t ht', hc]
          set u := cl (k / N) N t
          rw [map_add, map_add, S.pi, add_zero, g4 s hsv, neg_add_rev, add_assoc]
          have h1 := nm_add_le (-p (c1 u)) (-h s + h t)
          rw [nm_neg] at h1
          have h2 := (c12 u).trans_le (min_le_right _ _)
          have h3 := (H5 s t (by rw [hsv, abs_le]; constructor <;> linarith)).trans_le
            (min_le_right _ _)
          linarith [S.le (c1 u)]
      · intro t ht
        rw [hg', g3 t (by linarith), cl_ge hN' (by linarith), hc1]
        simp
      · intro t ht
        have : t = s' := Subtype.ext ht
        rw [this, hb1]
  obtain ⟨g, g0, g1, g2, -⟩ := key N le_rfl
  refine ⟨g, g0, g1, fun t => g2 t ?_⟩
  rw [div_self hN'.ne']
  exact t.2.2

end PL

end OMA.Mo

end MoA1

section MoA2

namespace OMA.Mo

open unitInterval Topology Filter

section PL
variable {H E Q : Type} [AddGroup H] [PseudoMetricSpace H] [BI H] [AddGroup E]
  [PseudoMetricSpace E] [BI E] [AddGroup Q] [PseudoMetricSpace Q] [BI Q]
  {i : H →+ E} {p : E →+ Q}

theorem nm_zero_of_tendsto {f : ℕ → Q} {x : Q} (hf : Tendsto f atTop (𝓝 x)) {D : ℕ → ℝ}
    (hD : Tendsto D atTop (𝓝 0)) (h : ∀ n, nm (f n) ≤ D n) : nm x = 0 := by
  have h1 : Tendsto (fun n => nm (f n)) atTop (𝓝 (nm x)) := hf.dist tendsto_const_nhds
  exact le_antisymm (le_of_tendsto_of_tendsto' h1 hD h) (nm_nonneg _)

theorem pl_small (S : Ses i p) (hE : LC E) (hH : LC H) [CompleteSpace E] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ h : C(I, Q), h 0 = 0 → (∀ t, nm (h t) < δ) →
      ∃ g : C(I, E), g 0 = 0 ∧ (∀ t, p (g t) = h t) ∧ ∀ t, nm (g t) < ε := by
  have st : ∀ n : ℕ, ∃ δ > 0, δ ≤ (1 / 2 : ℝ) ^ n ∧ ∀ η > 0, ∀ h : C(I, Q), h 0 = 0 →
      (∀ t, nm (h t) < δ) → ∃ g : C(I, E), g 0 = 0 ∧ (∀ t, nm (g t) < ε / 4 * (1 / 2) ^ n) ∧
        ∀ t, nm (-p (g t) + h t) < η := by
    intro n
    obtain ⟨δ, hδ, h1⟩ := pl_step S hE hH (ε := ε / 4 * (1 / 2) ^ n) (by positivity)
    exact ⟨min δ ((1 / 2) ^ n), by positivity, min_le_right _ _, fun η hη h h0 hs =>
      h1 η hη h h0 fun t => (hs t).trans_le (min_le_left _ _)⟩
  choose D hD0 hD1 hD using st
  refine ⟨D 0, hD0 0, fun h h0 hs => ?_⟩
  have hstep : ∀ (n : ℕ) (G : C(I, E)), (G 0 = 0 ∧ ∀ t, nm (-p (G t) + h t) < D n) →
      ∃ G' : C(I, E), (G' 0 = 0 ∧ ∀ t, nm (-p (G' t) + h t) < D (n + 1)) ∧
        dist G G' ≤ ε / 4 * (1 / 2) ^ n := by
    intro n G hG
    have := S.cp
    obtain ⟨g, g0, g1, g2⟩ := hD n (D (n + 1)) (hD0 _) ⟨fun t => -p (G t) + h t, by fun_prop⟩
      (by simp [hG.1, h0]) hG.2
    refine ⟨G + g, ⟨by simp [hG.1, g0], fun t => ?_⟩, ?_⟩
    · have := g2 t
      simpa [add_assoc] using this
    · refine (ContinuousMap.dist_le (by positivity)).2 fun t => ?_
      rw [dist_comm, dist_nm, ContinuousMap.add_apply, neg_add_cancel_left]
      exact (g1 t).le
  choose! F hF using hstep
  let G : ℕ → C(I, E) := fun n => Nat.rec 0 (fun n G => F n G) n
  have hG0 : G 0 = 0 := rfl
  have hGs : ∀ n, G (n + 1) = F n (G n) := fun n => rfl
  have hP : ∀ n, G n 0 = 0 ∧ ∀ t, nm (-p (G n t) + h t) < D n := by
    intro n
    induction n with
    | zero => rw [hG0]; exact ⟨rfl, fun t => by simpa using hs t⟩
    | succ n ih => rw [hGs]; exact (hF n _ ih).1
  have hd : ∀ n, dist (G n) (G (n + 1)) ≤ ε / 4 * (1 / 2) ^ n := fun n => by
    rw [hGs]; exact (hF n _ (hP n)).2
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1 / 2) (ε / 4) (by norm_num) hd)
  have hgd := dist_le_of_le_geometric_of_tendsto₀ (1 / 2) (ε / 4) (by norm_num) hd hg
  have hgt : ∀ t, Tendsto (fun n => G n t) atTop (𝓝 (g t)) := fun t =>
    ((ContinuousEvalConst.continuous_eval_const (F := C(I, E)) t).tendsto g).comp hg
  have hDt : Tendsto D atTop (𝓝 0) :=
    squeeze_zero (fun n => (hD0 n).le) hD1
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hr : ∀ t, nm (-p (g t) + h t) = 0 := by
    intro t
    have := S.cp
    refine nm_zero_of_tendsto (f := fun n => -p (G n t) + h t) ?_ hDt fun n => ((hP n).2 t).le
    exact (((this.tendsto _).comp (hgt t)).neg).add_const _
  have hz0 : nm (g 0) = 0 :=
    nm_zero_of_tendsto (hgt 0) (D := fun _ => 0) tendsto_const_nhds fun n => by simp [(hP n).1]
  have hz : ∀ t, ∃ z : E, nm z = 0 ∧ p z = -p (g t) + h t ∧ (t = 0 → g t + z = 0) := by
    intro t
    by_cases ht : t = 0
    · subst ht
      exact ⟨-g 0, by rw [nm_neg, hz0], by simp [h0], by simp⟩
    · obtain ⟨x, hx, hx'⟩ := S.op0 _ (hr t)
      exact ⟨x, hx', hx, fun h => absurd h ht⟩
  choose z z1 z2 z3 using hz
  have hc : Continuous fun t => g t + z t :=
    null_cont g.continuous fun t => by rw [dist_nm, neg_add_cancel_left, z1]
  refine ⟨⟨_, hc⟩, z3 0 rfl, fun t => ?_, fun t => ?_⟩
  · simp [z2]
  · have h1 : nm (g t) ≤ ε / 2 := by
      have : nm (g t) ≤ dist (G 0) g := by
        rw [dist_comm, hG0]; exact nm_apply_le g t
      refine this.trans (hgd.trans (le_of_eq ?_)); ring
    have := nm_add_le (g t) (z t)
    rw [z1] at this
    show nm (g t + z t) < ε
    linarith

/-- lifting of paths that start at zero -/
theorem pl_glob (S : Ses i p) (hE : LC E) (hH : LC H) [CompleteSpace E] (h : C(I, Q))
    (h0 : h 0 = 0) : ∃ g : C(I, E), g 0 = 0 ∧ ∀ t, p (g t) = h t := by
  obtain ⟨δ, hδ, H1⟩ := pl_small S hE hH one_pos
  obtain ⟨N, hN, H5⟩ := unif h hδ
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∀ k : ℕ, k ≤ N → ∃ g : C(I, E), g 0 = 0 ∧
      (∀ t : I, (t : ℝ) ≤ k / N → p (g t) = h t) ∧
      ∃ a, (∀ t : I, (k : ℝ) / N ≤ t → g t = a) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨0, rfl, fun t ht => ?_, 0, fun t _ => rfl⟩
      have : t = 0 := by
        apply Subtype.ext
        exact le_antisymm (by simpa using ht) t.2.1
      subst this
      simp [h0]
    | succ k ih =>
      intro hk
      obtain ⟨g, g0, g2, a, g3⟩ := ih (by omega)
      have hs0 : (0 : ℝ) ≤ k / N := by positivity
      have hs1' : ((k + 1 : ℕ) : ℝ) / N ≤ 1 := by
        rw [div_le_one hN']; exact_mod_cast hk
      have hss : ((k + 1 : ℕ) : ℝ) / N = k / N + 1 / N := by push_cast; ring
      have hNi : (0 : ℝ) < 1 / N := by positivity
      let s : I := ⟨k / N, hs0, by linarith⟩
      have hsv : (s : ℝ) = k / N := rfl
      let r : I → I := fun u => Set.projIcc 0 1 zero_le_one ((k : ℝ) / N + u * (1 / N))
      have hrv : ∀ u, ((r u : I) : ℝ) = k / N + u * (1 / N) := fun u => by
        have h1 := u.2.1
        have h2 := u.2.2
        show ((Set.projIcc (0 : ℝ) 1 zero_le_one _ : I) : ℝ) = _
        rw [Set.projIcc_of_mem zero_le_one (x := (k : ℝ) / N + u * (1 / N))
          ⟨by positivity, by nlinarith⟩]
      have hrc : Continuous r := by fun_prop
      have hr0 : r 0 = s := Subtype.ext (by rw [hrv, hsv]; simp)
      obtain ⟨c, c0, c1, -⟩ := H1 ⟨fun u => -h s + h (r u), by fun_prop⟩ (by simp [hr0])
        (fun u => H5 _ _ (by
          rw [hrv, hsv]
          have h1 := u.2.1
          have h2 := u.2.2
          rw [abs_le]; constructor <;> nlinarith))
      let g' : C(I, E) := g + c.comp (cl (k / N) N)
      have hg' : ∀ t, g' t = g t + c (cl (k / N) N t) := fun t => rfl
      refine ⟨g', ?_, ?_, a + c 1, ?_⟩
      · rw [hg', g0, cl_le hN'.le (by simpa using hs0), c0, add_zero]
      · intro t ht
        rcases le_total ((t : I) : ℝ) (k / N) with ht' | ht'
        · rw [hg', cl_le hN'.le ht', c0, add_zero]; exact g2 t ht'
        · have hu : r (cl (k / N) N t) = t := by
            apply Subtype.ext
            rw [hrv]
            have : ((cl (k / N) N t : I) : ℝ) = ((t : ℝ) - k / N) * N := by
              show ((Set.projIcc (0 : ℝ) 1 zero_le_one _ : I) : ℝ) = _
              rw [Set.projIcc_of_mem zero_le_one (x := ((t : ℝ) - k / N) * N)]
              constructor
              · have : 0 ≤ (t : ℝ) - k / N := by linarith
                positivity
              · have : 1 / (N : ℝ) * N = 1 := by field_simp
                nlinarith
            rw [this]; field_simp; ring
          rw [hg', map_add, c1]
          show _ + (-h s + h (r _)) = _
          rw [hu, g3 t ht', ← g3 s hsv.ge, g2 s hsv.le, add_neg_cancel_left]
      · intro t ht
        rw [hg', g3 t (by linarith), cl_ge hN' (by linarith)]
  obtain ⟨g, g0, g2, -⟩ := key N le_rfl
  refine ⟨g, g0, fun t => g2 t ?_⟩
  rw [div_self hN'.ne']
  exact t.2.2

end PL

end OMA.Mo

end MoA2

section MoB1

namespace OMA.Mo

open unitInterval Topology Filter MeasureTheory

/-- contravariant functors from types to groups -/
structure GF where
  obj : Type → Type
  grp : ∀ P, AddGroup (obj P)
  res : ∀ {P Q : Type}, (P → Q) → obj Q →+ obj P
  res_id : ∀ {P : Type} (x : obj P), res (id : P → P) x = x
  res_comp : ∀ {P Q S : Type} (f : P → Q) (g : Q → S) (x : obj S),
    res f (res g x) = res (g ∘ f) x

instance (K : GF) (P : Type) : AddGroup (K.obj P) := K.grp P

/-- compatible families of values on finite tuples of labels -/
def RS (K : GF) : AddSubgroup (∀ n : ℕ, (Fin (n + 1) → I) → K.obj (Fin (n + 1))) where
  carrier := {x | ∀ (m n : ℕ) (f : Fin (m + 1) → Fin (n + 1)) (a : Fin (n + 1) → I),
    x m (a ∘ f) = K.res f (x n a)}
  zero_mem' := fun m n f a => by simp
  add_mem' := fun {x y} hx hy m n f a => by
    simp only [Pi.add_apply, map_add]
    rw [hx m n f a, hy m n f a]
  neg_mem' := fun {x} hx m n f a => by
    simp only [Pi.neg_apply, map_neg]
    rw [hx m n f a]

def R (K : GF) : Type := RS K

section
variable {K : GF}

instance : AddGroup (R K) := inferInstanceAs (AddGroup (RS K))

/-- value on a tuple -/
def R.v (x : R K) (n : ℕ) (a : Fin (n + 1) → I) : K.obj (Fin (n + 1)) := x.1 n a

theorem R.ext {x y : R K} (h : ∀ n a, x.v n a = y.v n a) : x = y :=
  Subtype.ext (funext fun n => funext fun a => h n a)

theorem R.comp (x : R K) {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) (a : Fin (n + 1) → I) :
    x.v m (a ∘ f) = K.res f (x.v n a) := x.2 m n f a

@[simp] theorem R.v_add (x y : R K) (n a) : (x + y).v n a = x.v n a + y.v n a := rfl
@[simp] theorem R.v_neg (x : R K) (n a) : (-x).v n a = -x.v n a := rfl
@[simp] theorem R.v_zero (n a) : (0 : R K).v n a = 0 := rfl

def R.mk (x : ∀ n : ℕ, (Fin (n + 1) → I) → K.obj (Fin (n + 1)))
    (h : ∀ (m n : ℕ) (f : Fin (m + 1) → Fin (n + 1)) (a : Fin (n + 1) → I),
      x m (a ∘ f) = K.res f (x n a)) : R K := ⟨x, h⟩

@[simp] theorem R.v_mk (x) (h) (n a) : (R.mk (K := K) x h).v n a = x n a := rfl

/-- vanishing away from a set of labels -/
def Van (x : R K) (B : Set I) : Prop := ∀ n (a : Fin (n + 1) → I), (∀ i, a i ∉ B) → x.v n a = 0

theorem Van.mono {x : R K} {B B' : Set I} (h : Van x B) (hB : B ⊆ B') : Van x B' :=
  fun n a ha => h n a fun i hi => ha i (hB hi)

theorem Van.add {x y : R K} {B B' : Set I} (h : Van x B) (h' : Van y B') :
    Van (x + y) (B ∪ B') := fun n a ha => by
  rw [R.v_add, h n a fun i hi => ha i (Or.inl hi), h' n a fun i hi => ha i (Or.inr hi), add_zero]

theorem Van.neg {x : R K} {B : Set I} (h : Van x B) : Van (-x) B := fun n a ha => by
  rw [R.v_neg, h n a ha, neg_zero]

theorem van_univ (x : R K) : Van x Set.univ := fun _ _ ha => absurd (Set.mem_univ _) (ha 0)
theorem van_zero (B : Set I) : Van (0 : R K) B := fun _ _ _ => rfl

noncomputable def nR (x : R K) : ℝ := sInf {r | ∃ B, Van x B ∧ r = (volume : Measure I).real B}

theorem nR_le {x : R K} {B : Set I} (h : Van x B) : nR x ≤ (volume : Measure I).real B :=
  csInf_le ⟨0, by rintro _ ⟨B, -, rfl⟩; exact measureReal_nonneg⟩ ⟨B, h, rfl⟩

theorem nR_ne (x : R K) : {r | ∃ B, Van x B ∧ r = (volume : Measure I).real B}.Nonempty :=
  ⟨_, ⟨Set.univ, van_univ x, rfl⟩⟩

theorem nR_nonneg (x : R K) : 0 ≤ nR x :=
  le_csInf (nR_ne x) (by rintro _ ⟨B, -, rfl⟩; exact measureReal_nonneg)

theorem nR_lt {x : R K} {ε : ℝ} (h : nR x < ε) : ∃ B, Van x B ∧ (volume : Measure I).real B < ε := by
  obtain ⟨_, ⟨B, hB, rfl⟩, hr⟩ := exists_lt_of_csInf_lt (nR_ne x) h
  exact ⟨B, hB, hr⟩

theorem nR_zero : nR (0 : R K) = 0 :=
  le_antisymm (by simpa using nR_le (van_zero (K := K) ∅)) (nR_nonneg _)

theorem nR_neg (x : R K) : nR (-x) = nR x := by
  unfold nR
  congr 1
  ext r
  constructor
  · rintro ⟨B, hB, h⟩; exact ⟨B, by simpa using hB.neg, h⟩
  · rintro ⟨B, hB, h⟩; exact ⟨B, hB.neg, h⟩

theorem nR_add (x y : R K) : nR (x + y) ≤ nR x + nR y := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨B, hB, h1⟩ := nR_lt (lt_add_of_pos_right (nR x) (half_pos hε))
  obtain ⟨C, hC, h2⟩ := nR_lt (lt_add_of_pos_right (nR y) (half_pos hε))
  have := (nR_le (hB.add hC)).trans (measureReal_union_le B C)
  linarith

theorem nR_conj (x y : R K) : nR (-x + y + x) = nR y := by
  have h : ∀ x y : R K, nR (-x + y + x) ≤ nR y := by
    intro x y
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨B, hB, h1⟩ := nR_lt (lt_add_of_pos_right (nR y) hε)
    refine (nR_le (B := B) fun n a ha => ?_).trans h1.le
    simp [hB n a ha]
  refine le_antisymm (h x y) ?_
  have := h (-x) (-x + y + x)
  simpa [add_assoc] using this

noncomputable instance : PseudoMetricSpace (R K) where
  dist x y := nR (-y + x)
  dist_self x := by simp [nR_zero]
  dist_comm x y := by
    show nR _ = nR _
    rw [← nR_neg]; simp
  dist_triangle x y z := by
    show nR _ ≤ nR _ + nR _
    have := nR_add (-z + y) (-y + x)
    rw [add_comm (nR _)] at this
    simpa [add_assoc] using this

theorem distR (x y : R K) : dist x y = nR (-y + x) := rfl

theorem nm_R (x : R K) : nm x = nR x := by
  show nR _ = _
  simp

instance : BI (R K) where
  dl a b c := by rw [distR, distR]; simp [add_assoc]
  dr a b c := by
    rw [distR, distR, ← nR_conj c (-b + a)]; simp [add_assoc]

theorem nm_null {x : R K} (h : nm x = 0) : ∃ B, Van x B ∧ (volume : Measure I).real B = 0 := by
  rw [nm_R] at h
  have h1 : ∀ k : ℕ, ∃ B, Van x B ∧ (volume : Measure I).real B < (1 / 2) ^ k := fun k =>
    nR_lt (h ▸ by positivity)
  choose B hB hB' using h1
  refine ⟨limsup B atTop, fun n a ha => ?_, ?_⟩
  · have h2 : ∀ i, ∀ᶠ k in atTop, a i ∉ B k := fun i => by
      have := ha i
      rw [mem_limsup_iff_frequently_mem, not_frequently] at this
      exact this
    obtain ⟨k, hk⟩ := (eventually_all.2 h2).exists
    exact hB k n a hk
  · rw [measureReal_eq_zero_iff]
    refine measure_limsup_atTop_eq_zero ?_
    have h3 : ∀ k, (volume : Measure I) (B k) ≤ ENNReal.ofReal ((1 / 2) ^ k) := fun k => by
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (hB' k).le
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h3)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_ne_top

instance : CompleteSpace (R K) := by
  refine Metric.complete_of_convergent_controlled_sequences (fun n => (1 / 2 : ℝ) ^ n)
    (fun n => by positivity) fun u hu => ?_
  have h1 : ∀ k : ℕ, ∃ B, Van (-u (k + 1) + u k) B ∧ (volume : Measure I).real B < (1 / 2) ^ k :=
    fun k => nR_lt (hu k k (k + 1) le_rfl (Nat.le_succ k))
  choose B hB hB' using h1
  let V : ℕ → Set I := fun k => ⋃ j, B (k + j)
  have hVm : ∀ k l, k ≤ l → V l ⊆ V k := by
    intro k l hkl x hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hx
    exact Set.mem_iUnion.2 ⟨l - k + j, by rwa [← add_assoc, Nat.add_sub_cancel' hkl]⟩
  have hVs : ∀ k, (volume : Measure I).real (V k) ≤ 2 * (1 / 2) ^ k := by
    intro k
    have h3 : ∀ j, (volume : Measure I) (B (k + j)) ≤ ENNReal.ofReal ((1 / 2) ^ (k + j)) :=
      fun j => by
        rw [← ofReal_measureReal]
        exact ENNReal.ofReal_le_ofReal (hB' _).le
    have h4 : (volume : Measure I) (V k) ≤ ENNReal.ofReal (2 * (1 / 2) ^ k) := by
      refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum h3).trans ?_)
      simp_rw [pow_add]
      have hs : Summable fun j : ℕ => (1 / 2 : ℝ) ^ k * (1 / 2) ^ j :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hs, tsum_mul_left,
        tsum_geometric_two, mul_comm]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h4
  have hconst : ∀ k l n (a : Fin (n + 1) → I), k ≤ l → (∀ i, a i ∉ V k) →
      (u l).v n a = (u k).v n a := by
    intro k l n a hkl ha
    induction l, hkl using Nat.le_induction with
    | base => rfl
    | succ l hl ih =>
      have := hB l n a fun i hi => ha i (Set.mem_iUnion.2 ⟨l - k, by
        rwa [Nat.add_sub_cancel' hl]⟩)
      rw [R.v_add, R.v_neg, neg_add_eq_zero] at this
      rw [this, ih]
  obtain ⟨t0, k0, ht0⟩ : ∃ t0 k0, t0 ∉ V k0 := by
    by_contra hcon
    push Not at hcon
    have h5 : V 2 = Set.univ := Set.eq_univ_of_forall fun x => hcon x 2
    have h6 := hVs 2
    rw [h5] at h6
    norm_num at h6
  classical
  let r : I → I := fun t => if ∃ k, t ∉ V k then t else t0
  have hr : ∀ t, ∃ k, r t ∉ V k := by
    intro t
    by_cases h : ∃ k, t ∉ V k
    · simpa only [r, if_pos h] using h
    · simp only [r, if_neg h]; exact ⟨k0, ht0⟩
  have hr' : ∀ t k, t ∉ V k → r t = t := fun t k h => by
    simp only [r, if_pos (⟨k, h⟩ : ∃ k, t ∉ V k)]
  have hk : ∀ n (a : Fin (n + 1) → I), ∃ k, ∀ i, r (a i) ∉ V k := by
    intro n a
    choose f hf using fun i => hr (a i)
    exact ⟨Finset.univ.sup f, fun i hi => hf i (hVm _ _ (Finset.le_sup (Finset.mem_univ i)) hi)⟩
  choose κ hκ using hk
  have hval : ∀ n (a : Fin (n + 1) → I) k, (∀ i, r (a i) ∉ V k) →
      (u (κ n a)).v n (r ∘ a) = (u k).v n (r ∘ a) := by
    intro n a k hk
    rw [← hconst _ (max (κ n a) k) n (r ∘ a) (le_max_left _ _) (hκ n a),
      hconst _ (max (κ n a) k) n (r ∘ a) (le_max_right _ _) hk]
  let x : R K := R.mk (fun n a => (u (κ n a)).v n (r ∘ a)) fun m n f a => by
    rw [hval m (a ∘ f) (κ n a) fun i => hκ n a (f i)]
    exact R.comp _ f (r ∘ a)
  refine ⟨x, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (g := fun k => 2 * (1 / 2 : ℝ) ^ k) (fun k => ?_) ?_
  · rw [distR]
    refine (nR_le (B := V k) fun n a ha => ?_).trans (hVs k)
    have e : r ∘ a = a := funext fun i => hr' _ k (ha i)
    have := hval n a k (fun i => by rw [hr' _ k (ha i)]; exact ha i)
    rw [e] at this
    rw [R.v_add, R.v_neg, neg_add_eq_zero]
    show (u (κ n a)).v n (r ∘ a) = _
    rw [e, this]
  · have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul 2
    simpa using this

end

end OMA.Mo

end MoB1

section MoB2

namespace OMA.Mo

open unitInterval Topology Filter MeasureTheory

/-- natural homomorphisms -/
structure GH (K K' : GF) where
  app : ∀ P, K.obj P →+ K'.obj P
  nat : ∀ {P Q : Type} (f : P → Q) (x : K.obj Q), app P (K.res f x) = K'.res f (app Q x)

def GH.rm {K K' : GF} (φ : GH K K') : R K →+ R K' where
  toFun x := R.mk (fun n a => φ.app _ (x.v n a)) fun m n f a => by rw [R.comp, φ.nat]
  map_zero' := R.ext fun n a => by simp
  map_add' x y := R.ext fun n a => by simp

@[simp] theorem GH.rm_v {K K' : GF} (φ : GH K K') (x : R K) (n a) :
    (φ.rm x).v n a = φ.app _ (x.v n a) := rfl

theorem GH.van {K K' : GF} (φ : GH K K') {x : R K} {B : Set I} (h : Van x B) :
    Van (φ.rm x) B := fun n a ha => by rw [GH.rm_v, h n a ha, map_zero]

theorem GH.nm_le {K K' : GF} (φ : GH K K') (x : R K) : nm (φ.rm x) ≤ nm x := by
  rw [nm_R, nm_R]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨B, hB, h1⟩ := nR_lt (lt_add_of_pos_right (nR x) hε)
  exact (nR_le (φ.van hB)).trans h1.le

theorem GH.cont {K K' : GF} (φ : GH K K') : Continuous φ.rm := cont_of_le φ.nm_le

section ev
variable {K : GF} {P : Type} [Nonempty P]

theorem fac (α : P → I) (h : (Set.range α).Finite) :
    ∃ (n : ℕ) (a : Fin (n + 1) → I) (g : P → Fin (n + 1)), a ∘ g = α ∧ ∀ i, ∃ p, a i = α p := by
  have := h.to_subtype
  have : Fintype (Set.range α) := Fintype.ofFinite _
  have hc : 0 < Fintype.card (Set.range α) :=
    Fintype.card_pos_iff.2 ⟨⟨_, ⟨Classical.arbitrary P, rfl⟩⟩⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  let e := Fintype.equivFinOfCardEq hn
  refine ⟨n, fun i => (e.symm i).1, fun p => e ⟨α p, p, rfl⟩, funext fun p => by simp, fun i => ?_⟩
  obtain ⟨p, hp⟩ := (e.symm i).2
  exact ⟨p, hp.symm⟩

theorem indep (x : R K) {n n' : ℕ} (a : Fin (n + 1) → I) (a' : Fin (n' + 1) → I)
    (g : P → Fin (n + 1)) (g' : P → Fin (n' + 1)) (h : a ∘ g = a' ∘ g') :
    K.res g (x.v n a) = K.res g' (x.v n' a') := by
  classical
  let E := {p : Fin (n + 1) × Fin (n' + 1) // a p.1 = a' p.2}
  have hc : 0 < Fintype.card E :=
    Fintype.card_pos_iff.2 ⟨⟨(g (Classical.arbitrary P), g' (Classical.arbitrary P)),
      congrFun h _⟩⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  let e : E ≃ Fin (m + 1) := Fintype.equivFinOfCardEq hm
  let k : P → Fin (m + 1) := fun p => e ⟨(g p, g' p), congrFun h p⟩
  have h1 : g = (fun j => (e.symm j).1.1) ∘ k := funext fun p => by simp [k]
  have h2 : g' = (fun j => (e.symm j).1.2) ∘ k := funext fun p => by simp [k]
  have h3 : a ∘ (fun j => (e.symm j).1.1) = a' ∘ (fun j => (e.symm j).1.2) :=
    funext fun j => (e.symm j).2
  rw [h1, h2, ← K.res_comp, ← K.res_comp, ← R.comp, ← R.comp, h3]

/-- value on a map with finite range -/
noncomputable def ev (x : R K) (α : P → I) (h : (Set.range α).Finite) : K.obj P :=
  K.res (fac α h).choose_spec.choose_spec.choose
    (x.v (fac α h).choose (fac α h).choose_spec.choose)

theorem ev_eq (x : R K) (α : P → I) (h) {n : ℕ} (a : Fin (n + 1) → I) (g : P → Fin (n + 1))
    (hg : a ∘ g = α) : ev x α h = K.res g (x.v n a) :=
  indep x _ _ _ _ ((fac α h).choose_spec.choose_spec.choose_spec.1.trans hg.symm)

theorem ev_van {x : R K} {B : Set I} (hB : Van x B) (α : P → I) (h) (ha : ∀ p, α p ∉ B) :
    ev x α h = 0 := by
  obtain ⟨n, a, g, h1, h2⟩ := fac α h
  rw [ev_eq x α h a g h1, hB n a, map_zero]
  intro i
  obtain ⟨p, hp⟩ := h2 i
  rw [hp]; exact ha p

theorem ev_res {P' : Type} [Nonempty P'] (x : R K) (α : P → I) (h) (f : P' → P) (h') :
    ev x (α ∘ f) h' = K.res f (ev x α h) := by
  obtain ⟨n, a, g, h1, h2⟩ := fac α h
  rw [ev_eq x α h a g h1, K.res_comp, ev_eq x (α ∘ f) h' a (g ∘ f) (by rw [← h1]; rfl)]

theorem ev_fin (x : R K) {n : ℕ} (a : Fin (n + 1) → I) (h) : ev x a h = x.v n a := by
  rw [ev_eq x a h a id rfl, K.res_id]

theorem ev_add (x y : R K) (α : P → I) (h) : ev (x + y) α h = ev x α h + ev y α h := by
  obtain ⟨n, a, g, h1, h2⟩ := fac α h
  rw [ev_eq _ α h a g h1, ev_eq _ α h a g h1, ev_eq _ α h a g h1, R.v_add, map_add]

end ev

theorem moore {L E Q : Type} [DecidableEq L] [AddGroup E] [AddGroup Q] (p : E →+ Q)
    (hp : Function.Surjective p) (π : Finset L → E →+ E) (πQ : Finset L → Q →+ Q)
    (hpπ : ∀ S x, p (π S x) = πQ S (p x)) (hπ : ∀ S T x, π S (π T x) = π (S ∩ T) x)
    (q : Finset L → Q) (hq : ∀ S T, πQ T (q S) = q (S ∩ T)) (B : Finset L → Prop)
    (hB : ∀ S T, T ⊆ S → B S → B T) (hqB : ∀ S, B S → q S = 0) :
    ∃ e : Finset L → E, (∀ S, p (e S) = q S) ∧ (∀ S T, π T (e S) = e (S ∩ T)) ∧
      ∀ S, B S → e S = 0 := by
  classical
  let Good : ∀ S : Finset L, (∀ T, T ⊂ S → E) → E → Prop := fun S f y =>
    p y = q S ∧ π S y = y ∧ (∀ T (h : T ⊂ S), π T y = f T h) ∧ (B S → y = 0)
  let st : ∀ S : Finset L, (∀ T, T ⊂ S → E) → E := fun S f =>
    if h : ∃ y, Good S f y then h.choose else 0
  let e : Finset L → E := fun S => Finset.strongInduction st S
  have he : ∀ S, e S = st S fun T _ => e T := fun S => Finset.strongInduction_eq st S
  have key : ∀ S, Good S (fun T _ => e T) (e S) := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      have ih : ∀ T, T ⊂ S → p (e T) = q T ∧ π T (e T) = e T ∧
          (∀ T', T' ⊂ T → π T' (e T) = e T') ∧ (B T → e T = 0) := fun T hT => ih T hT
      suffices h : ∃ y, Good S (fun T _ => e T) y by
        have h1 := he S
        simp only [st, dif_pos h] at h1
        rw [h1]; exact h.choose_spec
      by_cases hBS : B S
      · refine ⟨0, by rw [map_zero, hqB S hBS], map_zero _, fun T hT => ?_, fun _ => rfl⟩
        rw [map_zero]; exact ((ih T hT).2.2.2 (hB S T hT.1 hBS)).symm
      · have hstep : ∀ J : Finset L, J ⊆ S → ∃ y, p y = q S ∧ π S y = y ∧
            ∀ i ∈ J, π (S.erase i) y = e (S.erase i) := by
          intro J
          induction J using Finset.induction_on with
          | empty =>
            intro _
            obtain ⟨y0, hy0⟩ := hp (q S)
            exact ⟨π S y0, by rw [hpπ, hy0, hq, Finset.inter_self], by rw [hπ, Finset.inter_self],
              by simp⟩
          | insert i J hi hJ =>
            intro hiJ
            obtain ⟨y, y1, y2, y3⟩ := hJ fun j hj => hiJ (Finset.mem_insert_of_mem hj)
            have hiS : i ∈ S := hiJ (Finset.mem_insert_self _ _)
            have e1 : S ∩ S.erase i = S.erase i :=
              Finset.inter_eq_right.2 (Finset.erase_subset _ _)
            have gi := ih _ (Finset.erase_ssubset hiS)
            refine ⟨y - π (S.erase i) y + e (S.erase i), ?_, ?_, ?_⟩
            · rw [map_add, map_sub, hpπ, y1, hq, e1, gi.1, sub_add_cancel]
            · rw [map_add, map_sub, hπ, e1, y2]
              conv_lhs => rw [← gi.2.1, hπ, e1, gi.2.1]
            · intro k hk
              by_cases hki : k = i
              · subst hki
                rw [map_add, map_sub, hπ, Finset.inter_self, sub_self, zero_add, gi.2.1]
              · have hkJ : k ∈ J := (Finset.mem_insert.1 hk).resolve_left hki
                have hkS : k ∈ S := hiJ hk
                have gk := ih _ (Finset.erase_ssubset hkS)
                have s1 : S.erase k ∩ S.erase i ⊂ S.erase i := by
                  refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.inter_subset_right, fun h => ?_⟩
                  have : k ∈ S.erase k ∩ S.erase i := by
                    rw [h]; exact Finset.mem_erase.2 ⟨hki, hkS⟩
                  simp at this
                have s2 : S.erase k ∩ S.erase i ⊂ S.erase k := by
                  refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.inter_subset_left, fun h => ?_⟩
                  have : i ∈ S.erase k ∩ S.erase i := by
                    rw [h]; exact Finset.mem_erase.2 ⟨fun h => hki h.symm, hiS⟩
                  simp at this
                have h1 : π (S.erase k) (e (S.erase i)) = e (S.erase k ∩ S.erase i) := by
                  rw [← gi.2.2.1 _ s1]
                  conv_lhs => rw [← gi.2.1, hπ]
                have h2 : π (S.erase k) (π (S.erase i) y) = e (S.erase k ∩ S.erase i) := by
                  have h3 : π (S.erase i) (e (S.erase k)) = e (S.erase k ∩ S.erase i) := by
                    rw [← gk.2.2.1 _ s2]
                    conv_lhs => rw [← gk.2.1, hπ, Finset.inter_comm]
                  rw [← h3, ← y3 k hkJ, hπ, hπ, Finset.inter_comm]
                rw [map_add, map_sub, y3 k hkJ, h1, h2, sub_add_cancel]
        obtain ⟨y, y1, y2, y3⟩ := hstep S subset_rfl
        refine ⟨y, y1, y2, fun T hT => ?_, fun h => absurd h hBS⟩
        obtain ⟨i, hi, hi'⟩ := Finset.exists_of_ssubset hT
        have hTi : T ⊆ S.erase i := fun t ht =>
          Finset.mem_erase.2 ⟨fun h => hi' (h ▸ ht), hT.1 ht⟩
        have gi := ih _ (Finset.erase_ssubset hi)
        have h1 : π T y = π T (e (S.erase i)) := by
          rw [← y3 i hi, hπ, Finset.inter_eq_left.2 hTi]
        rw [h1]
        show _ = e T
        rcases eq_or_ne T (S.erase i) with h | h
        · rw [h]; exact gi.2.1
        · exact gi.2.2.1 T (Finset.ssubset_iff_subset_ne.2 ⟨hTi, h⟩)
  refine ⟨e, fun S => (key S).1, fun S T => ?_, fun S => (key S).2.2.2⟩
  have h1 : π T (e S) = π (S ∩ T) (e S) := by
    conv_lhs => rw [← (key S).2.1, hπ, Finset.inter_comm]
  rw [h1]
  by_cases h : S ∩ T = S
  · rw [h]; exact (key S).2.1
  · exact (key S).2.2.1 _ (Finset.ssubset_iff_subset_ne.2 ⟨Finset.inter_subset_left, h⟩)

theorem lift {E Q : GF} (p : GH E Q) (hp : ∀ P, Function.Surjective (p.app P)) (q : R Q)
    (B : Set I) (hB : Van q B) : ∃ x : R E, p.rm x = q ∧ Van x B := by
  classical
  obtain ⟨p0, hp0⟩ : ∃ p0 : I, (∃ s, s ∉ B) → p0 ∉ B := by
    by_cases h : ∃ s, s ∉ B
    · obtain ⟨s, hs⟩ := h; exact ⟨s, fun _ => hs⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  let ρ : Finset I → I → I := fun S l => if l ∈ S then l else p0
  have hρ : ∀ S T, ρ S ∘ ρ T = ρ (S ∩ T) := by
    intro S T
    funext l
    simp only [ρ, Function.comp, Finset.mem_inter]
    by_cases h1 : l ∈ T <;> by_cases h2 : l ∈ S <;> simp [h1, h2]
  have hf : ∀ S, (Set.range (ρ S)).Finite := fun S =>
    (insert p0 S).finite_toSet.subset (by
      rintro _ ⟨l, rfl⟩
      by_cases h : l ∈ S <;> simp [ρ, h])
  have hf' : ∀ S : Finset I, ∀ l ∈ S, ρ S l = l := fun S l h => by simp [ρ, h]
  obtain ⟨e, e1, e2, e3⟩ := moore (p.app I) (hp I) (fun S => E.res (ρ S)) (fun S => Q.res (ρ S))
    (fun S x => p.nat _ _) (fun S T x => by rw [E.res_comp, Finset.inter_comm, hρ])
    (fun S => ev q (ρ S) (hf S)) (fun S T => by
      have := ev_res q (ρ S) (hf S) (ρ T) (by rw [hρ]; exact hf _)
      rw [← this]; congr 1; exact hρ S T)
    (fun S => p0 ∉ B ∧ ∀ l ∈ S, l ∉ B) (fun S T h h' => ⟨h'.1, fun l hl => h'.2 l (h hl)⟩)
    (fun S h => ev_van hB _ _ fun l => by
      by_cases hl : l ∈ S
      · rw [hf' S l hl]; exact h.2 l hl
      · simpa [ρ, hl] using h.1)
  refine ⟨R.mk (fun n a => E.res a (e (Finset.univ.image a))) ?_, R.ext fun n a => ?_, ?_⟩
  · intro m n f a
    have hs : Finset.univ.image a ∩ Finset.univ.image (a ∘ f) = Finset.univ.image (a ∘ f) := by
      apply Finset.inter_eq_right.2
      intro l hl
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hl
      exact Finset.mem_image_of_mem a (Finset.mem_univ _)
    rw [← hs, ← e2, E.res_comp, E.res_comp]
    congr 1
    congr 1
    funext j
    exact hf' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  · rw [GH.rm_v, R.v_mk, p.nat, e1]
    have h : ρ (Finset.univ.image a) ∘ a = a := funext fun j =>
      hf' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    rw [← ev_res q _ (hf _) a (by rw [h]; exact Set.finite_range a)]
    have := ev_fin q a (Set.finite_range a)
    rw [← this]; congr 1
  · intro n a ha
    rw [R.v_mk, e3 _ ⟨hp0 ⟨a 0, ha 0⟩, fun l hl => ?_⟩, map_zero]
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hl
    exact ha j

theorem ses_gen {H E Q : GF} (i : GH H E) (p : GH E Q)
    (hi : ∀ (P : Type) [Nonempty P] x, i.app P x = 0 → x = 0) (hpi : ∀ P x, p.app P (i.app P x) = 0)
    (hex : ∀ (P : Type) [Nonempty P] x, p.app P x = 0 → ∃ h, i.app P h = x)
    (hl : ∀ (q : R Q) (B : Set I), B ≠ Set.univ → Van q B → ∃ x : R E, p.rm x = q ∧ Van x B) :
    Ses i.rm p.rm where
  iso h := by
    refine le_antisymm (i.nm_le h) ?_
    rw [nm_R, nm_R]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨B, hB, h1⟩ := nR_lt (lt_add_of_pos_right (nR (i.rm h)) hε)
    refine (nR_le (B := B) fun n a ha => ?_).trans h1.le
    exact hi _ _ (hB n a ha)
  inj h hh := R.ext fun n a => hi _ _ (by rw [← GH.rm_v, hh]; rfl)
  le := p.nm_le
  pi h := R.ext fun n a => by simp [hpi]
  ex x hx := by
    have h1 : ∀ n a, ∃ h, i.app _ h = x.v n a := fun n a =>
      hex _ _ (by rw [← GH.rm_v, hx]; rfl)
    choose h hh using h1
    refine ⟨R.mk h fun m n f a => ?_, R.ext fun n a => hh n a⟩
    rw [← sub_eq_zero]
    apply hi
    rw [map_sub, hh, i.nat, hh, R.comp, sub_self]
  op ε hε := by
    refine ⟨min ε 1, by positivity, fun q hq => ?_⟩
    rw [nm_R] at hq
    obtain ⟨B, hB, h1⟩ := nR_lt hq
    obtain ⟨x, hx, hx'⟩ := hl q B (by
      rintro rfl
      simpa using h1.trans_le (min_le_right _ _)) hB
    exact ⟨x, hx, by rw [nm_R]; exact (nR_le hx').trans_lt (h1.trans_le (min_le_left _ _))⟩
  op0 q hq := by
    obtain ⟨B, hB, h1⟩ := nm_null hq
    obtain ⟨x, hx, hx'⟩ := hl q B (by rintro rfl; simp at h1) hB
    exact ⟨x, hx, le_antisymm (by rw [nm_R]; exact (nR_le hx').trans h1.le) (nm_nonneg _)⟩

theorem ses_of {H E Q : GF} (i : GH H E) (p : GH E Q)
    (hi : ∀ (P : Type) [Nonempty P] x, i.app P x = 0 → x = 0) (hpi : ∀ P x, p.app P (i.app P x) = 0)
    (hex : ∀ (P : Type) [Nonempty P] x, p.app P x = 0 → ∃ h, i.app P h = x)
    (hp : ∀ P, Function.Surjective (p.app P)) : Ses i.rm p.rm :=
  ses_gen i p hi hpi hex fun q B _ hB => lift p hp q B hB

theorem R_surj {E Q : GF} (p : GH E Q) (hp : ∀ P, Function.Surjective (p.app P)) :
    Function.Surjective p.rm := fun q => by
  obtain ⟨x, hx, -⟩ := lift p hp q Set.univ (van_univ q)
  exact ⟨x, hx⟩

end OMA.Mo

end MoB2

section MoB3

namespace OMA.Mo

open unitInterval Topology Filter MeasureTheory

/-- a contraction through homomorphisms -/
structure Ctr (G : Type) [AddGroup G] [PseudoMetricSpace G] where
  c : I → G →+ G
  c0 : ∀ x, c 0 x = x
  c1 : ∀ x, c 1 x = 0
  le : ∀ t x, nm (c t x) ≤ nm x
  lip : ∀ t t' x, nm (-(c t' x) + c t x) ≤ |(t : ℝ) - t'|

theorem Ctr.cont {G : Type} [AddGroup G] [PseudoMetricSpace G] [BI G] (C : Ctr G) :
    Continuous fun p : I × G => C.c p.1 p.2 := by
  rw [Metric.continuous_iff]
  rintro ⟨t, x⟩ ε hε
  refine ⟨ε / 2, by positivity, ?_⟩
  rintro ⟨t', x'⟩ h
  rw [Prod.dist_eq, max_lt_iff] at h
  have h1 := C.lip t' t x'
  have h2 := C.le t (-x + x')
  rw [map_add, map_neg, ← dist_nm, ← dist_nm] at h2
  rw [← dist_nm] at h1
  have h3 := dist_triangle (C.c t' x') (C.c t x') (C.c t x)
  have h4 := h.1
  rw [Subtype.dist_eq, Real.dist_eq] at h4
  simp only at h ⊢
  linarith [h.2]

/-- functors with a cutting operation -/
structure GC (K : GF) where
  κ : ∀ {P : Type}, (P → Prop) → K.obj P →+ K.obj P
  nat : ∀ {P Q : Type} (f : P → Q) (D : Q → Prop) (x : K.obj Q),
    K.res f (κ D x) = κ (D ∘ f) (K.res f x)
  bot : ∀ {P : Type} (x : K.obj P), κ (fun _ => False) x = x
  top : ∀ {P : Type} (x : K.obj P), κ (fun _ => True) x = 0

def cut (t l : I) : Prop := l < t ∨ t = 1

theorem cut_zero (l : I) : ¬ cut 0 l := by
  rintro (h | h)
  · exact absurd h (not_lt.2 l.2.1)
  · exact zero_ne_one h

theorem cut_vol (t t' : I) :
    (volume : Measure I).real {l | ¬ (cut t l ↔ cut t' l)} ≤ |(t : ℝ) - t'| := by
  wlog h : t ≤ t' generalizing t t'
  · have := this t' t (le_of_not_ge h)
    rw [abs_sub_comm]
    convert this using 5
    exact iff_comm
  have hs : {l | ¬ (cut t l ↔ cut t' l)} ⊆ Set.Icc t t' := by
    intro l hl
    simp only [Set.mem_setOf_eq, cut] at hl
    constructor
    · by_contra hc
      push Not at hc
      exact hl ⟨fun _ => Or.inl (hc.trans_le h), fun _ => Or.inl hc⟩
    · by_contra hc
      push Not at hc
      refine hl ⟨fun h1 => ?_, fun h1 => ?_⟩
      · rcases h1 with h1 | h1
        · exact absurd (h1.trans_le h) hc.not_gt
        · subst h1
          exact Or.inr (le_antisymm unitInterval.le_one' h)
      · rcases h1 with h1 | h1
        · exact absurd h1 hc.not_gt
        · subst h1
          exact absurd hc (not_lt.2 unitInterval.le_one')
  refine (measureReal_mono hs).trans ?_
  rw [measureReal_def, unitInterval.volume_Icc, ENNReal.toReal_ofReal (by
    have : (t : ℝ) ≤ t' := h
    linarith), abs_sub_comm]
  exact le_abs_self _

def GC.ctr {K : GF} (C : GC K) : Ctr (R K) where
  c t :=
    { toFun := fun x => R.mk (fun n a => C.κ (fun i => cut t (a i)) (x.v n a)) fun m n f a => by
        rw [C.nat, R.comp]; rfl
      map_zero' := R.ext fun n a => by simp
      map_add' := fun x y => R.ext fun n a => by simp }
  c0 x := R.ext fun n a => by
    show C.κ (fun i => cut 0 (a i)) (x.v n a) = _
    have : (fun i => cut 0 (a i)) = fun _ => False := funext fun i => propext ⟨cut_zero _, False.elim⟩
    rw [this, C.bot]
  c1 x := R.ext fun n a => by
    show C.κ (fun i => cut 1 (a i)) (x.v n a) = _
    have : (fun i => cut 1 (a i)) = fun _ => True :=
      funext fun i => propext ⟨fun _ => trivial, fun _ => Or.inr rfl⟩
    rw [this, C.top]; rfl
  le t x := by
    rw [nm_R, nm_R]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨B, hB, h1⟩ := nR_lt (lt_add_of_pos_right (nR x) hε)
    refine (nR_le (B := B) fun n a ha => ?_).trans h1.le
    show C.κ _ (x.v n a) = 0
    rw [hB n a ha, map_zero]
  lip t t' x := by
    rw [nm_R]
    refine (nR_le (B := {l | ¬ (cut t l ↔ cut t' l)}) fun n a ha => ?_).trans (cut_vol t t')
    show -(C.κ (fun i => cut t' (a i)) (x.v n a)) + C.κ (fun i => cut t (a i)) (x.v n a) = 0
    have : (fun i => cut t (a i)) = fun i => cut t' (a i) :=
      funext fun i => propext (not_not.1 (ha i))
    rw [this, neg_add_cancel]

theorem GC.ctr_v {K : GF} (C : GC K) (t : I) (x : R K) (n a) :
    (C.ctr.c t x).v n a = C.κ (fun i => cut t (a i)) (x.v n a) := rfl

/-- kernel of a natural homomorphism -/
def KerF {K K' : GF} (φ : GH K K') : GF where
  obj P := (φ.app P).ker
  grp P := inferInstance
  res {P Q} f := ((K.res f).comp (φ.app Q).ker.subtype).codRestrict _ fun x => by
    rw [AddMonoidHom.mem_ker]
    show φ.app P (K.res f x.1) = 0
    rw [φ.nat, x.2, map_zero]
  res_id x := Subtype.ext (K.res_id _)
  res_comp f g x := Subtype.ext (K.res_comp _ _ _)

def KerF.i {K K' : GF} (φ : GH K K') : GH (KerF φ) K where
  app P := (φ.app P).ker.subtype
  nat f x := rfl

/-- decalage -/
def Dec (K : GF) : GF where
  obj P := (K.res (fun _ : Unit => (none : Option P))).ker
  grp P := inferInstance
  res {P Q} f := ((K.res (Option.map f)).comp
    (K.res (fun _ : Unit => (none : Option Q))).ker.subtype).codRestrict _ fun x => by
      rw [AddMonoidHom.mem_ker]
      show K.res _ (K.res _ x.1) = 0
      rw [K.res_comp]
      exact x.2
  res_id x := Subtype.ext (by
    show K.res (Option.map id) x.1 = _
    rw [Option.map_id, K.res_id])
  res_comp f g x := Subtype.ext (by
    show K.res _ (K.res _ x.1) = K.res _ x.1
    rw [K.res_comp, Option.map_comp_map])

def Dec.p (K : GF) : GH (Dec K) K where
  app P := (K.res some).comp (K.res (fun _ : Unit => (none : Option P))).ker.subtype
  nat f x := by
    show K.res some (K.res (Option.map f) x.1) = K.res f (K.res some x.1)
    rw [K.res_comp, K.res_comp]; rfl

open Classical in
noncomputable def Dec.th {P : Type} (D : P → Prop) (o : Option P) : Option P :=
  o.bind fun p => if D p then none else some p

noncomputable def Dec.gc (K : GF) : GC (Dec K) where
  κ {P} D := ((K.res (Dec.th D)).comp
    (K.res (fun _ : Unit => (none : Option P))).ker.subtype).codRestrict _ fun x => by
      rw [AddMonoidHom.mem_ker]
      show K.res _ (K.res _ x.1) = 0
      rw [K.res_comp]
      exact x.2
  nat f D x := Subtype.ext (by
    show K.res (Option.map f) (K.res (Dec.th D) x.1) = K.res (Dec.th (D ∘ f)) (K.res (Option.map f) x.1)
    rw [K.res_comp, K.res_comp]
    congr 1
    congr 1
    funext o
    rcases o with _ | p
    · rfl
    · by_cases h : D (f p) <;> simp [Dec.th, h])
  bot x := Subtype.ext (by
    show K.res (Dec.th _) x.1 = x.1
    rw [show Dec.th (fun _ => False) = id from funext fun o => by cases o <;> simp [Dec.th], K.res_id])
  top {P} x := Subtype.ext (by
    show K.res (Dec.th _) x.1 = 0
    rw [show Dec.th (fun _ => True) = (fun _ : Unit => (none : Option P)) ∘ fun _ => () from
      funext fun o => by cases o <;> simp [Dec.th], ← K.res_comp, x.2, map_zero])

theorem Dec.ses (K : GF) : Ses (KerF.i (Dec.p K)).rm (Dec.p K).rm := by
  refine ses_gen _ _ (fun P _ x h => Subtype.ext h) (fun P x => x.2) (fun P _ x h => ⟨⟨x, h⟩, rfl⟩) ?_
  intro q B hBu hB
  obtain ⟨s0, hs0⟩ := (Set.ne_univ_iff_exists_notMem B).1 hBu
  have hf : ∀ {n : ℕ} (a : Fin (n + 1) → I),
      (Set.range (fun o : Option (Fin (n + 1)) => o.elim s0 a)).Finite :=
    fun a => Set.finite_range _
  refine ⟨R.mk (fun n a => ⟨ev q (fun o : Option (Fin (n + 1)) => o.elim s0 a) (hf a), ?_⟩) ?_,
    ?_, ?_⟩
  · rw [AddMonoidHom.mem_ker, ← ev_res q _ (hf a) _ (Set.finite_range _)]
    exact ev_van hB _ _ fun _ => hs0
  · intro m n f a
    refine Subtype.ext ?_
    show ev q _ (hf (a ∘ f)) = K.res (Option.map f) (ev q _ (hf a))
    rw [← ev_res q _ (hf a) _ (Set.finite_range _)]
    congr 1
    funext o
    cases o <;> rfl
  · refine R.ext fun n a => ?_
    show K.res some (ev q _ (hf a)) = _
    rw [← ev_res q _ (hf a) _ (Set.finite_range _)]
    exact ev_fin q a _
  · intro n a ha
    refine Subtype.ext ?_
    show ev q _ (hf a) = 0
    refine ev_van hB _ _ fun o => ?_
    cases o
    · exact hs0
    · exact ha _

end OMA.Mo

end MoB3

section MoB4

namespace OMA.Mo

open unitInterval Topology Filter MeasureTheory

section Cp
variable (Z : Type) [TopologicalSpace Z] [CompactSpace Z] (A : Set Z)
  (G : Type) [AddGroup G] [PseudoMetricSpace G] [BI G]

/-- maps of the pair (Z, A) to (G, 0) -/
def Cp : AddSubgroup C(Z, G) where
  carrier := {u | ∀ z ∈ A, u z = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {a b} ha hb z hz => by rw [ContinuousMap.add_apply, ha z hz, hb z hz, add_zero]
  neg_mem' := fun {a} ha z hz => by rw [ContinuousMap.neg_apply, ha z hz, neg_zero]

end Cp

section
variable {Z : Type} [TopologicalSpace Z] [CompactSpace Z] {A : Set Z}
  {G : Type} [AddGroup G] [PseudoMetricSpace G] [BI G]

theorem Cp.ext {u v : Cp Z A G} (h : ∀ z, u.1 z = v.1 z) : u = v :=
  Subtype.ext (ContinuousMap.ext h)

theorem Cp.nm_apply (u : Cp Z A G) (z : Z) : nm (u.1 z) ≤ nm u := nm_apply_le u.1 z

theorem Cp.nm_le (u : Cp Z A G) {c : ℝ} (hc : 0 ≤ c) (h : ∀ z, nm (u.1 z) ≤ c) : nm u ≤ c :=
  nm_C_le u.1 hc h

instance [CompleteSpace G] : CompleteSpace (Cp Z A G) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have h1 : CauchySeq fun n => (u n).1 := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    exact hu
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete h1
  have hz : ∀ z ∈ A, nm (g z) = 0 := fun z hz =>
    nm_zero_of_tendsto (D := fun _ => 0)
      (((ContinuousEvalConst.continuous_eval_const (F := C(Z, G)) z).tendsto g).comp hg)
      tendsto_const_nhds fun n => by
        show nm ((u n).1 z) ≤ 0
        rw [(u n).2 z hz, nm_zero]
  classical
  have hd : ∀ z, dist (if z ∈ A then 0 else g z) (g z) = 0 := fun z => by
    by_cases h : z ∈ A
    · rw [if_pos h, dist_comm]; exact hz z h
    · rw [if_neg h, dist_self]
  have hc : Continuous fun z => if z ∈ A then 0 else g z := null_cont g.continuous hd
  refine ⟨⟨⟨_, hc⟩, fun z hz => if_pos hz⟩, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero] at hg ⊢
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hg
  show dist (u n).1 _ ≤ _
  refine (dist_triangle _ g _).trans ?_
  have : dist g (⟨_, hc⟩ : C(Z, G)) ≤ 0 :=
    (ContinuousMap.dist_le le_rfl).2 fun z => by rw [dist_comm]; exact (hd z).le
  linarith

/-- composition with a homomorphism -/
def Cm {G' : Type} [AddGroup G'] [PseudoMetricSpace G'] [BI G'] (φ : G →+ G')
    (hφ : Continuous φ) : Cp Z A G →+ Cp Z A G' where
  toFun u := ⟨⟨fun z => φ (u.1 z), hφ.comp u.1.continuous⟩, fun z hz => by
    show φ (u.1 z) = 0
    rw [u.2 z hz, map_zero]⟩
  map_zero' := Cp.ext fun z => map_zero φ
  map_add' u v := Cp.ext fun z => map_add φ _ _

@[simp] theorem Cm_v {G' : Type} [AddGroup G'] [PseudoMetricSpace G'] [BI G'] (φ : G →+ G')
    (hφ : Continuous φ) (u : Cp Z A G) (z : Z) : (Cm φ hφ u).1 z = φ (u.1 z) := rfl

end

/-- small maps of pairs lift to small maps of pairs -/
def OpAt (Z : Type) [TopologicalSpace Z] (A : Set Z) {E Q : Type} [AddGroup E]
    [PseudoMetricSpace E] [AddGroup Q] [PseudoMetricSpace Q] (p : E →+ Q) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ q : C(Z, Q), (∀ z ∈ A, q z = 0) → (∀ z, nm (q z) < δ) →
    ∃ x : C(Z, E), (∀ z ∈ A, x z = 0) ∧ (∀ z, p (x z) = q z) ∧ ∀ z, nm (x z) < ε

section
variable {H E Q : Type} [AddGroup H] [PseudoMetricSpace H] [BI H] [AddGroup E]
  [PseudoMetricSpace E] [BI E] [AddGroup Q] [PseudoMetricSpace Q] [BI Q]
  {i : H →+ E} {p : E →+ Q}
  {Z : Type} [TopologicalSpace Z] [CompactSpace Z] {A : Set Z}

theorem Ses.cp_ses (S : Ses i p) (h : OpAt Z A p) :
    Ses (Cm (Z := Z) (A := A) i S.ci) (Cm (Z := Z) (A := A) p S.cp) where
  iso u := by
    refine le_antisymm (Cp.nm_le _ (nm_nonneg _) fun z => ?_) (Cp.nm_le _ (nm_nonneg _) fun z => ?_)
    · rw [Cm_v, S.iso]; exact Cp.nm_apply u z
    · rw [← S.iso]; exact Cp.nm_apply (Cm i S.ci u) z
  inj u hu := Cp.ext fun z => S.inj _ (by
    have := congrArg (fun v => v.1 z) hu
    exact this)
  le u := Cp.nm_le _ (nm_nonneg _) fun z => (S.le _).trans (Cp.nm_apply u z)
  pi u := Cp.ext fun z => S.pi _
  ex u hu := by
    have h1 : ∀ z, ∃ h, i h = u.1 z := fun z => S.ex _ (by
      have := congrArg (fun v => v.1 z) hu
      exact this)
    choose f hf using h1
    have hc : Continuous f := by
      rw [Metric.continuous_iff']
      intro a ε hε
      filter_upwards [(Metric.continuous_iff'.1 u.1.continuous) a ε hε] with z hz
      rw [dist_nm, ← hf, ← hf, ← map_neg, ← map_add, S.iso] at hz
      rwa [dist_nm]
    refine ⟨⟨⟨f, hc⟩, fun z hz => S.inj _ ?_⟩, Cp.ext fun z => hf z⟩
    show i (f z) = 0
    rw [hf, u.2 z hz]
  op ε hε := by
    obtain ⟨δ, hδ, h1⟩ := h (ε / 2) (by positivity)
    refine ⟨δ, hδ, fun q hq => ?_⟩
    obtain ⟨x, x1, x2, x3⟩ := h1 q.1 q.2 fun z => (Cp.nm_apply q z).trans_lt hq
    exact ⟨⟨x, x1⟩, Cp.ext x2, (Cp.nm_le _ (by positivity) fun z => (x3 z).le).trans_lt
      (by linarith)⟩
  op0 q hq := by
    have h1 : ∀ z, ∃ x, p x = q.1 z ∧ nm x = 0 := fun z => S.op0 _
      (le_antisymm ((Cp.nm_apply q z).trans hq.le) (nm_nonneg _))
    choose x x1 x2 using h1
    classical
    have hd : ∀ z, nm (if z ∈ A then 0 else x z) = 0 := fun z => by
      by_cases h : z ∈ A
      · rw [if_pos h, nm_zero]
      · rw [if_neg h, x2]
    have hc : Continuous fun z => if z ∈ A then 0 else x z :=
      null_cont (f := fun _ => 0) continuous_const hd
    refine ⟨⟨⟨_, hc⟩, fun z hz => if_pos hz⟩, Cp.ext fun z => ?_, le_antisymm
      (Cp.nm_le _ le_rfl fun z => (hd z).le) (nm_nonneg _)⟩
    show p (if z ∈ A then 0 else x z) = _
    by_cases h : z ∈ A
    · rw [if_pos h, map_zero, q.2 z h]
    · rw [if_neg h, x1]

end

/-- the class of pairs for which lifting holds for all functors -/
def Good (Z : Type) [TopologicalSpace Z] (A : Set Z) : Prop :=
  ∀ (H E Q : GF) (i : GH H E) (p : GH E Q), Ses i.rm p.rm → OpAt Z A p.rm

/-- contraction along a path of maps -/
def Ctr.path {G : Type} [AddGroup G] [PseudoMetricSpace G] [BI G] (C : Ctr G)
    {Z : Type} [TopologicalSpace Z] [CompactSpace Z] {A : Set Z} (u : Cp Z A G) :
    C(I, Cp Z A G) :=
  ⟨fun t => ⟨⟨fun z => C.c (σ t) (u.1 z),
      C.cont.comp (f := fun z => (σ t, u.1 z)) (by fun_prop)⟩, fun z hz => by
      show C.c _ (u.1 z) = 0
      rw [u.2 z hz, map_zero]⟩,
    Continuous.subtype_mk (ContinuousMap.curry ⟨fun p : I × Z => C.c (σ p.1) (u.1 p.2),
      C.cont.comp (f := fun p : I × Z => (σ p.1, u.1 p.2)) (by fun_prop)⟩).continuous _⟩

theorem Ctr.path_v {G : Type} [AddGroup G] [PseudoMetricSpace G] [BI G] (C : Ctr G)
    {Z : Type} [TopologicalSpace Z] [CompactSpace Z] {A : Set Z} (u : Cp Z A G) (t : I) (z : Z) :
    (C.path u t).1 z = C.c (σ t) (u.1 z) := rfl

theorem Ctr.lc {G : Type} [AddGroup G] [PseudoMetricSpace G] [BI G] (C : Ctr G)
    {Z : Type} [TopologicalSpace Z] [CompactSpace Z] {A : Set Z} : LC (Cp Z A G) :=
  fun ε hε => ⟨ε, hε, fun u hu => ⟨C.path u, Cp.ext fun z => by rw [C.path_v]; simp [C.c1],
    Cp.ext fun z => by rw [C.path_v]; simp [C.c0], fun t =>
      (Cp.nm_le _ (nm_nonneg _) fun z => (C.le _ _).trans (Cp.nm_apply u z)).trans_lt hu⟩⟩

theorem LC.image {E Q : Type} [AddGroup E] [PseudoMetricSpace E] [AddGroup Q]
    [PseudoMetricSpace Q] (p : E →+ Q) (hp : Continuous p) (hle : ∀ x, nm (p x) ≤ nm x)
    (hop : ∀ ε > 0, ∃ δ > 0, ∀ q, nm q < δ → ∃ x, p x = q ∧ nm x < ε) (hE : LC E) : LC Q := by
  intro ε hε
  obtain ⟨δ, hδ, h1⟩ := hE ε hε
  obtain ⟨δ', hδ', h2⟩ := hop δ hδ
  refine ⟨δ', hδ', fun q hq => ?_⟩
  obtain ⟨x, hx, hx'⟩ := h2 q hq
  obtain ⟨γ, g0, g1, g2⟩ := h1 x hx'
  exact ⟨⟨fun t => p (γ t), hp.comp γ.continuous⟩, by simp [g0], by simp [g1, hx],
    fun t => (hle _).trans_lt (g2 t)⟩

theorem Good.lc {Z : Type} [TopologicalSpace Z] [CompactSpace Z] {A : Set Z} (h : Good Z A)
    (K : GF) : LC (Cp Z A (R K)) := by
  have S := (Dec.ses K).cp_ses (h _ _ _ _ _ (Dec.ses K))
  exact LC.image _ S.cp S.le S.op (Dec.gc K).ctr.lc

theorem Good.ses {Z : Type} [TopologicalSpace Z] [CompactSpace Z] {A : Set Z} (h : Good Z A)
    {H E Q : GF} {i : GH H E} {p : GH E Q} (S : Ses i.rm p.rm) :
    Ses (Cm (Z := Z) (A := A) i.rm S.ci) (Cm (Z := Z) (A := A) p.rm S.cp) :=
  S.cp_ses (h _ _ _ _ _ S)

theorem Good.pt : Good (Fin 0 → I) ∅ := by
  intro H E Q i p S ε hε
  obtain ⟨δ, hδ, h⟩ := S.op ε hε
  refine ⟨δ, hδ, fun q _ hq => ?_⟩
  obtain ⟨x, h1, h2⟩ := h _ (hq 0)
  refine ⟨ContinuousMap.const _ x, by simp, fun z => ?_, fun z => h2⟩
  rw [ContinuousMap.const_apply, h1]
  congr 1
  exact Subsingleton.elim _ _

theorem Good.homeo {Z Z' : Type} [TopologicalSpace Z] [TopologicalSpace Z'] {A : Set Z}
    {A' : Set Z'} (h : Good Z A) (e : Z ≃ₜ Z') (he : ∀ z, z ∈ A ↔ e z ∈ A') : Good Z' A' := by
  intro H E Q i p S ε hε
  obtain ⟨δ, hδ, h1⟩ := h _ _ _ _ _ S ε hε
  refine ⟨δ, hδ, fun q hq hs => ?_⟩
  obtain ⟨x, x1, x2, x3⟩ := h1 (q.comp e) (fun z hz => hq _ ((he z).1 hz)) fun z => hs _
  refine ⟨x.comp e.symm, fun z hz => x1 _ ((he _).2 (by simpa using hz)), fun z => ?_,
    fun z => x3 _⟩
  have := x2 (e.symm z)
  simpa using this

section step
variable {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [LocallyCompactSpace Z] {A : Set Z}
  {G : Type} [AddGroup G] [PseudoMetricSpace G] [BI G]

/-- currying -/
def cur (q : C(I × Z, G)) (h : ∀ t, ∀ z ∈ A, q (t, z) = 0) : C(I, Cp Z A G) :=
  ⟨fun t => ⟨ContinuousMap.curry q t, h t⟩, (ContinuousMap.curry q).continuous.subtype_mk _⟩

@[simp] theorem cur_v (q : C(I × Z, G)) (h : ∀ t, ∀ z ∈ A, q (t, z) = 0) (t z) :
    (cur q h t).1 z = q (t, z) := rfl

def unc (g : C(I, Cp Z A G)) : C(I × Z, G) :=
  ContinuousMap.uncurry ⟨fun t => (g t).1, continuous_subtype_val.comp g.continuous⟩

@[simp] theorem unc_v (g : C(I, Cp Z A G)) (t z) : unc g (t, z) = (g t).1 z := rfl

/-- paths starting at zero -/
theorem Good.path (h : Good Z A) : Good (I × Z) {p | p.1 = 0 ∨ p.2 ∈ A} := by
  intro H E Q i p S ε hε
  obtain ⟨δ, hδ, h1⟩ := pl_small (h.ses S) (h.lc E) (h.lc H) hε
  refine ⟨δ / 2, by positivity, fun q hq hs => ?_⟩
  obtain ⟨g, g0, g1, g2⟩ := h1 (cur q fun t z hz => hq _ (Or.inr hz))
    (Cp.ext fun z => hq _ (Or.inl rfl))
    (fun t => (Cp.nm_le _ (by positivity) fun z => (hs (t, z)).le).trans_lt (by linarith))
  refine ⟨unc g, ?_, ?_, ?_⟩
  · rintro ⟨t, z⟩ (hz | hz)
    · simp only at hz
      subst hz
      rw [unc_v, g0]; rfl
    · exact (g t).2 z hz
  · rintro ⟨t, z⟩
    have := congrArg (fun v => v.1 z) (g1 t)
    exact this
  · rintro ⟨t, z⟩
    exact (Cp.nm_apply (g t) z).trans_lt (g2 t)

/-- free paths -/
theorem Good.free (h : Good Z A) : Good (I × Z) {p | p.2 ∈ A} := by
  intro H E Q i p S ε hε
  obtain ⟨δ, hδ, h1⟩ := h.path _ _ _ _ _ S (ε / 2) (by positivity)
  obtain ⟨δ', hδ', h2⟩ := h _ _ _ _ _ S (min (ε / 2) (δ / 2)) (by positivity)
  refine ⟨min δ' (δ / 2), by positivity, fun q hq hs => ?_⟩
  obtain ⟨x, x1, x2, x3⟩ := h2 ⟨fun z => q (0, z), by fun_prop⟩ (fun z hz => hq _ hz)
    fun z => (hs _).trans_le (min_le_left _ _)
  obtain ⟨g, g1, g2, g3⟩ := h1 ⟨fun p => -q (0, p.2) + q p, by fun_prop⟩
    (by
      rintro ⟨t, z⟩ (hz | hz)
      · simp only at hz
        subst hz
        simp
      · show -q (0, z) + q (t, z) = 0
        rw [hq (0, z) hz, hq (t, z) hz]; simp)
    (fun p => by
      have a1 := nm_add_le (-q (0, p.2)) (q p)
      rw [nm_neg] at a1
      have a2 := (hs (0, p.2)).trans_le (min_le_right _ _)
      have a3 := (hs p).trans_le (min_le_right _ _)
      exact a1.trans_lt (by linarith))
  refine ⟨⟨fun p => x p.2 + g p, by fun_prop⟩, fun p hp => ?_, fun z => ?_, fun z => ?_⟩
  · show x p.2 + g p = 0
    rw [x1 _ hp, g1 _ (Or.inr hp), add_zero]
  · show p.rm (x z.2 + g z) = _
    rw [map_add, x2, g2]
    exact add_neg_cancel_left _ _
  · have a1 := nm_add_le (x z.2) (g z)
    have a2 := (x3 z.2).trans_le (min_le_left _ _)
    exact a1.trans_lt (by linarith [g3 z])

/-- loops -/
theorem Good.loop (h : Good Z A) : Good (I × Z) {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 ∈ A} := by
  intro H E Q i p S ε hε
  have T := h.ses S
  obtain ⟨δ1, hδ1, h1⟩ := h.lc H (ε / 2) (by positivity)
  obtain ⟨δ, hδ, h2⟩ := h.path _ _ _ _ _ S (min (ε / 2) (δ1 / 2)) (by positivity)
  refine ⟨δ, hδ, fun q hq hs => ?_⟩
  obtain ⟨g, g1, g2, g3⟩ := h2 q (fun z hz => hq z (hz.imp_right Or.inr)) hs
  let w : Cp Z A (R E) := ⟨⟨fun z => g (1, z), by fun_prop⟩, fun z hz => g1 _ (Or.inr hz)⟩
  obtain ⟨u, hu⟩ := T.ex w (Cp.ext fun z => by
    rw [Cm_v]
    show p.rm (g (1, z)) = 0
    rw [g2, hq _ (Or.inr (Or.inl rfl))])
  have hu1 : nm u < δ1 := by
    rw [← T.iso, hu]
    exact (Cp.nm_le _ (by positivity) fun z =>
      ((g3 (1, z)).trans_le (min_le_right _ _)).le).trans_lt (by linarith)
  obtain ⟨γ, c0, c1, c2⟩ := h1 u hu1
  have hic := S.ci
  refine ⟨⟨fun p => g p - i.rm (unc γ p), by fun_prop⟩, ?_, ?_, ?_⟩
  · rintro ⟨t, z⟩ hz
    show g (t, z) - i.rm ((γ t).1 z) = 0
    rcases hz with hz | hz | hz
    · simp only at hz
      subst hz
      rw [g1 _ (Or.inl rfl), c0]
      show 0 - i.rm 0 = 0
      simp
    · simp only at hz
      subst hz
      rw [c1]
      have := congrArg (fun v => v.1 z) hu
      simp only [Cm_v] at this
      rw [this]
      exact sub_self _
    · rw [g1 _ (Or.inr hz), (γ t).2 z hz]; simp
  · rintro ⟨t, z⟩
    show p.rm (g (t, z) - i.rm ((γ t).1 z)) = _
    rw [map_sub, S.pi, sub_zero, g2]
  · rintro ⟨t, z⟩
    have a1 := nm_sub_le (g (t, z)) (i.rm ((γ t).1 z))
    rw [S.iso] at a1
    have a2 := (g3 (t, z)).trans_le (min_le_left _ _)
    have a3 := (Cp.nm_apply (γ t) z).trans_lt (c2 t)
    exact a1.trans_lt (by linarith)

end step

end OMA.Mo

end MoB4

section MoB5

namespace OMA.Mo

open unitInterval Topology Filter MeasureTheory

/-- pairs obtained from a point -/
inductive Nice : ∀ (Z : Type) [TopologicalSpace Z], Set Z → Prop
  | pt : Nice (Fin 0 → I) ∅
  | path {Z : Type} [TopologicalSpace Z] {A : Set Z} : Nice Z A →
      Nice (I × Z) {p | p.1 = 0 ∨ p.2 ∈ A}
  | free {Z : Type} [TopologicalSpace Z] {A : Set Z} : Nice Z A → Nice (I × Z) {p | p.2 ∈ A}
  | loop {Z : Type} [TopologicalSpace Z] {A : Set Z} : Nice Z A →
      Nice (I × Z) {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 ∈ A}
  | homeo {Z Z' : Type} [TopologicalSpace Z] [TopologicalSpace Z'] {A : Set Z} {A' : Set Z'}
      (e : Z ≃ₜ Z') (he : ∀ z, z ∈ A ↔ e z ∈ A') : Nice Z A → Nice Z' A'

theorem Nice.good {Z : Type} [TopologicalSpace Z] {A : Set Z} (h : Nice Z A) :
    CompactSpace Z ∧ LocallyCompactSpace Z ∧ Good Z A := by
  induction h with
  | pt => exact ⟨inferInstance, inferInstance, Good.pt⟩
  | path _ ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    exact ⟨inferInstance, inferInstance, h3.path⟩
  | free _ ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    exact ⟨inferInstance, inferInstance, h3.free⟩
  | loop _ ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    exact ⟨inferInstance, inferInstance, h3.loop⟩
  | homeo e he _ ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    exact ⟨e.compactSpace, e.symm.isClosedEmbedding.locallyCompactSpace, h3.homeo e he⟩

def consH (n : ℕ) : I × (Fin n → I) ≃ₜ (Fin (n + 1) → I) where
  toFun p := Fin.cons p.1 p.2
  invFun y := (y 0, Fin.tail y)
  left_inv p := by simp
  right_inv y := by simp
  continuous_toFun := by
    refine continuous_pi fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using continuous_fst
    · exact (continuous_apply j).comp continuous_snd
  continuous_invFun := (continuous_apply 0).prodMk (continuous_pi fun j => continuous_apply _)

theorem bd_cons {n : ℕ} (t : I) (z : Fin n → I) :
    (Fin.cons t z : Fin (n + 1) → I) ∈ Cube.boundary (Fin (n + 1)) ↔
      t = 0 ∨ t = 1 ∨ z ∈ Cube.boundary (Fin n) := by
  simp only [Cube.boundary, Set.mem_setOf_eq, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ]
  exact or_assoc

theorem Nice.cube (n : ℕ) : Nice (Fin n → I) (Cube.boundary (Fin n)) := by
  induction n with
  | zero =>
    refine Nice.homeo (Homeomorph.refl _) (fun z => ?_) Nice.pt
    simp [Cube.boundary]
  | succ n ih => exact Nice.homeo (consH n) (fun p => (bd_cons p.1 p.2).symm) ih.loop

/-- a sequence with lifting for all nice pairs -/
structure Fib {H E Q : Type} [AddGroup H] [PseudoMetricSpace H] [BI H] [AddGroup E]
    [PseudoMetricSpace E] [BI E] [AddGroup Q] [PseudoMetricSpace Q] [BI Q]
    (i : H →+ E) (p : E →+ Q) : Prop where
  ses : Ses i p
  com : CompleteSpace E
  op : ∀ (Z : Type) [TopologicalSpace Z] (A : Set Z), Nice Z A → OpAt Z A p
  lcH : ∀ (Z : Type) [TopologicalSpace Z] [CompactSpace Z] (A : Set Z), Nice Z A → LC (Cp Z A H)
  lcE : ∀ (Z : Type) [TopologicalSpace Z] [CompactSpace Z] (A : Set Z), Nice Z A → LC (Cp Z A E)

theorem fibR {H E Q : GF} {i : GH H E} {p : GH E Q} (S : Ses i.rm p.rm) : Fib i.rm p.rm where
  ses := S
  com := inferInstance
  op Z _ A h := h.good.2.2 _ _ _ _ _ S
  lcH Z _ _ A h := h.good.2.2.lc H
  lcE Z _ _ A h := h.good.2.2.lc E

/-- the loop group -/
abbrev Om (G : Type) [AddGroup G] [PseudoMetricSpace G] [BI G] := Cp I {t | t = 0 ∨ t = 1} G

section J0
variable {G G' : Type} [AddGroup G] [PseudoMetricSpace G] [BI G]
  [AddGroup G'] [PseudoMetricSpace G'] [BI G']

/-- being in the path component of zero -/
def J0 (u : G) : Prop := ∃ γ : C(I, G), γ 0 = 0 ∧ γ 1 = u

theorem J0.zero : J0 (0 : G) := ⟨0, rfl, rfl⟩

theorem J0.add {u v : G} (h : J0 u) (h' : J0 v) : J0 (u + v) := by
  obtain ⟨γ, h0, h1⟩ := h
  obtain ⟨γ', h0', h1'⟩ := h'
  exact ⟨γ + γ', by simp [h0, h0'], by simp [h1, h1']⟩

theorem J0.neg {u : G} (h : J0 u) : J0 (-u) := by
  obtain ⟨γ, h0, h1⟩ := h
  exact ⟨-γ, by simp [h0], by simp [h1]⟩

theorem J0.conj {u : G} (h : J0 u) (x : G) : J0 (-x + u + x) := by
  obtain ⟨γ, h0, h1⟩ := h
  exact ⟨⟨fun t => -x + γ t + x, by fun_prop⟩, by simp [h0], by simp [h1]⟩

theorem J0.map {u : G} (h : J0 u) (φ : G →+ G') (hφ : Continuous φ) : J0 (φ u) := by
  obtain ⟨γ, h0, h1⟩ := h
  exact ⟨⟨fun t => φ (γ t), hφ.comp γ.continuous⟩, by simp [h0], by simp [h1]⟩

theorem J0.symm {u v : G} (h : J0 (-u + v)) : J0 (-v + u) := by
  have := h.neg
  simpa using this

theorem J0.trans {u v w : G} (h : J0 (-u + v)) (h' : J0 (-v + w)) : J0 (-u + w) := by
  have := h.add h'
  simpa [add_assoc] using this

theorem J0.of {u v : G} (h : J0 (-u + v)) (h' : J0 u) : J0 v := by
  have := h'.add h
  simpa using this

theorem J0.of' {u v : G} (h : J0 (-u + v)) (h' : J0 v) : J0 u := h.symm.of h'

theorem Ctr.j0 (C : Ctr G) {Z : Type} [TopologicalSpace Z] [CompactSpace Z] {A : Set Z}
    (u : Cp Z A G) : J0 u :=
  ⟨C.path u, Cp.ext fun z => by rw [C.path_v]; simp [C.c1],
    Cp.ext fun z => by rw [C.path_v]; simp [C.c0]⟩

theorem Cm_cont {Z : Type} [TopologicalSpace Z] [CompactSpace Z] {A : Set Z} (φ : G →+ G')
    (hφ : Continuous φ) : Continuous (Cm (Z := Z) (A := A) φ hφ) :=
  Continuous.subtype_mk ((ContinuousMap.continuous_postcomp ⟨φ, hφ⟩).comp
    continuous_subtype_val) _

theorem J0.cm {Z : Type} [TopologicalSpace Z] [CompactSpace Z] {A : Set Z} {u : Cp Z A G}
    (h : J0 u) (φ : G →+ G') (hφ : Continuous φ) : J0 (Cm φ hφ u) := h.map _ (Cm_cont φ hφ)

/-- weak equivalence of topological groups -/
def WE (φ : G →+ G') (hφ : Continuous φ) : Prop := ∀ n : ℕ,
  (∀ u : Cp (Fin n → I) (Cube.boundary (Fin n)) G, J0 (Cm φ hφ u) → J0 u) ∧
    ∀ v : Cp (Fin n → I) (Cube.boundary (Fin n)) G', ∃ u, J0 (-(Cm φ hφ u) + v)

theorem path_joint {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [LocallyCompactSpace Z]
    {A : Set Z} (g : C(I, Cp Z A G)) : Continuous fun p : I × Z => (g p.1).1 p.2 :=
  (unc g).continuous

/-- loops of maps from the boundary description -/
def toPath {n : ℕ} (u : Cp (Fin (n + 1) → I) (Cube.boundary (Fin (n + 1))) G) :
    C(I, Cp (Fin n → I) (Cube.boundary (Fin n)) G) :=
  cur ⟨fun p => u.1 (consH n p), u.1.continuous.comp (consH n).continuous⟩ fun t z hz =>
    u.2 _ ((bd_cons t z).2 (Or.inr (Or.inr hz)))

theorem toPath_v {n : ℕ} (u : Cp (Fin (n + 1) → I) (Cube.boundary (Fin (n + 1))) G) (t z) :
    (toPath u t).1 z = u.1 (Fin.cons t z) := rfl

theorem toPath_zero {n : ℕ} (u : Cp (Fin (n + 1) → I) (Cube.boundary (Fin (n + 1))) G) :
    toPath u 0 = 0 := Cp.ext fun z => u.2 _ ((bd_cons 0 z).2 (Or.inl rfl))

theorem toPath_one {n : ℕ} (u : Cp (Fin (n + 1) → I) (Cube.boundary (Fin (n + 1))) G) :
    toPath u 1 = 0 := Cp.ext fun z => u.2 _ ((bd_cons 1 z).2 (Or.inr (Or.inl rfl)))

def ofPath {n : ℕ} (γ : C(I, Cp (Fin n → I) (Cube.boundary (Fin n)) G)) (h0 : γ 0 = 0)
    (h1 : γ 1 = 0) : Cp (Fin (n + 1) → I) (Cube.boundary (Fin (n + 1))) G :=
  ⟨⟨fun y => (γ (y 0)).1 (Fin.tail y), (path_joint γ).comp (consH n).symm.continuous⟩,
    fun y hy => by
      show (γ (y 0)).1 (Fin.tail y) = 0
      rw [← Fin.cons_self_tail y, bd_cons] at hy
      rcases hy with hy | hy | hy
      · rw [hy, h0]; rfl
      · rw [hy, h1]; rfl
      · exact (γ (y 0)).2 _ hy⟩

theorem ofPath_v {n : ℕ} (γ : C(I, Cp (Fin n → I) (Cube.boundary (Fin n)) G)) (h0 h1) (t z) :
    (ofPath γ h0 h1).1 (Fin.cons t z) = (γ t).1 z := by
  show (γ ((Fin.cons t z : Fin (n + 1) → I) 0)).1 (Fin.tail (Fin.cons t z : Fin (n + 1) → I)) = _
  rw [Fin.cons_zero, Fin.tail_cons]

theorem ext_cons {n : ℕ} {u v : Cp (Fin (n + 1) → I) (Cube.boundary (Fin (n + 1))) G}
    (h : ∀ t z, u.1 (Fin.cons t z) = v.1 (Fin.cons t z)) : u = v :=
  Cp.ext fun y => by rw [← Fin.cons_self_tail y]; exact h _ _

end J0

section fib
variable {H E Q : Type} [AddGroup H] [PseudoMetricSpace H] [BI H] [AddGroup E]
  [PseudoMetricSpace E] [BI E] [AddGroup Q] [PseudoMetricSpace Q] [BI Q]
  {i : H →+ E} {p : E →+ Q}

theorem Fib.pl (F : Fib i p) {Z : Type} [TopologicalSpace Z] [CompactSpace Z] {A : Set Z}
    (hZ : Nice Z A) (q : C(I, Cp Z A Q)) (q0 : q 0 = 0) :
    ∃ g : C(I, Cp Z A E), g 0 = 0 ∧ ∀ t z, p ((g t).1 z) = (q t).1 z := by
  have := F.com
  obtain ⟨g, g0, g1⟩ := pl_glob (F.ses.cp_ses (F.op Z A hZ)) (F.lcE Z A hZ) (F.lcH Z A hZ) q q0
  exact ⟨g, g0, fun t z => congrArg (fun v => v.1 z) (g1 t)⟩

theorem Ses.ex' (S : Ses i p) {Z : Type} [TopologicalSpace Z] [CompactSpace Z] {A : Set Z}
    (u : Cp Z A E) (hu : ∀ z, p (u.1 z) = 0) : ∃ h : Cp Z A H, ∀ z, i (h.1 z) = u.1 z := by
  have h1 : ∀ z, ∃ h, i h = u.1 z := fun z => S.ex _ (hu z)
  choose f hf using h1
  have hc : Continuous f := by
    rw [Metric.continuous_iff']
    intro a ε hε
    filter_upwards [(Metric.continuous_iff'.1 u.1.continuous) a ε hε] with z hz
    rw [dist_nm, ← hf, ← hf, ← map_neg, ← map_add, S.iso] at hz
    rwa [dist_nm]
  refine ⟨⟨⟨f, hc⟩, fun z hz => S.inj _ ?_⟩, hf⟩
  show i (f z) = 0
  rw [hf, u.2 z hz]

theorem Ses.inj' (S : Ses i p) {a b : H} (h : i a = i b) : a = b := by
  rw [← sub_eq_zero]
  apply S.inj
  rw [map_sub, h, sub_self]

/-- comparison of the ends of two lifts of homotopic loops -/
theorem Fib.hl (F : Fib i p) {Z : Type} [TopologicalSpace Z] [CompactSpace Z]
    [LocallyCompactSpace Z] {A : Set Z} (hZ : Nice Z A) (a b : C(I, Cp Z A E)) (a0 : a 0 = 0)
    (b0 : b 0 = 0) (x y : Cp Z A H) (a1 : ∀ z, (a 1).1 z = i (x.1 z))
    (b1 : ∀ z, (b 1).1 z = i (y.1 z)) (Γ : C(I × (I × Z), Q)) (h0 : ∀ r, Γ (0, r) = 0)
    (h1 : ∀ r, Γ (1, r) = 0) (h2 : ∀ t z, Γ (t, 0, z) = 0) (h3 : ∀ t r, ∀ z ∈ A, Γ (t, r, z) = 0)
    (h4 : ∀ t z, Γ (t, 1, z) = -p ((a t).1 z) + p ((b t).1 z)) : J0 (-x + y) := by
  obtain ⟨W, W0, W1⟩ := F.pl hZ.path (cur Γ (by
    rintro t ⟨r, z⟩ (hz | hz)
    · simp only at hz; subst hz; exact h2 t z
    · exact h3 t r z hz)) (Cp.ext fun r => h0 r)
  obtain ⟨k, hk⟩ := F.ses.ex' (W 1) fun r => by rw [W1]; exact h1 r
  have hW := path_joint W
  have ha := path_joint a
  have hb := path_joint b
  let D : Cp (I × Z) {p | p.2 ∈ A} E :=
    ⟨⟨fun q => -(W q.1).1 (1, q.2) + (-(a q.1).1 q.2 + (b q.1).1 q.2),
      ((hW.comp (f := fun q : I × Z => (q.1, ((1 : I), q.2))) (by fun_prop)).neg).add
        (ha.neg.add hb)⟩, fun q hq => by
      show -(W q.1).1 (1, q.2) + (-(a q.1).1 q.2 + (b q.1).1 q.2) = 0
      rw [(W q.1).2 (1, q.2) (Or.inr hq), (a q.1).2 _ hq, (b q.1).2 _ hq]; simp⟩
  have hD : ∀ t z, D.1 (t, z) = -(W t).1 (1, z) + (-(a t).1 z + (b t).1 z) := fun t z => rfl
  obtain ⟨e, he⟩ := F.ses.ex' D (by
    rintro ⟨t, z⟩
    rw [hD, map_add, map_add, map_neg, map_neg, W1, cur_v, h4, neg_add_cancel])
  let k1 : Cp Z A H := cur k.1 (fun t z hz => k.2 _ (Or.inr hz)) 1
  have hk1 : J0 k1 := ⟨cur k.1 (fun t z hz => k.2 _ (Or.inr hz)),
    Cp.ext fun z => k.2 _ (Or.inl rfl), rfl⟩
  have hk2 : J0 (-k1 + (-x + y)) := by
    refine ⟨cur e.1 (fun t z hz => e.2 _ hz), Cp.ext fun z => F.ses.inj' ?_,
      Cp.ext fun z => F.ses.inj' ?_⟩
    · rw [cur_v, he, hD, W0, a0, b0]
      show -(0 : E) + (-(0 : E) + 0) = i 0
      simp
    · rw [cur_v, he, hD, a1, b1, ← hk]
      show _ = i (-k.1 (1, z) + (-x.1 z + y.1 z))
      simp
  exact hk2.of hk1

end fib

end OMA.Mo

end MoB5

section MoB6

namespace OMA.Mo

open unitInterval Topology Filter MeasureTheory

section Omega
variable {G : Type} [AddGroup G] [PseudoMetricSpace G] [BI G]
  {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [LocallyCompactSpace Z] {A : Set Z}

/-- maps to the loop group as loops -/
noncomputable def swp (u : Cp Z A (Om G)) : Cp (I × Z) {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 ∈ A} G :=
  ⟨⟨fun p => (u.1 p.2).1 p.1, (ContinuousMap.uncurry ⟨fun z => (u.1 z).1,
      continuous_subtype_val.comp u.1.continuous⟩).continuous.comp continuous_swap⟩, by
    rintro ⟨t, z⟩ (h | h | h)
    · exact (u.1 z).2 _ (Or.inl h)
    · exact (u.1 z).2 _ (Or.inr h)
    · show (u.1 z).1 t = 0
      rw [u.2 z h]; rfl⟩

@[simp] theorem swp_v (u : Cp Z A (Om G)) (t z) : (swp u).1 (t, z) = (u.1 z).1 t := rfl

noncomputable def uswp (v : Cp (I × Z) {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 ∈ A} G) : Cp Z A (Om G) :=
  ⟨⟨fun z => ⟨⟨fun t => v.1 (t, z), by fun_prop⟩, fun t ht =>
      v.2 _ (ht.elim Or.inl fun h => Or.inr (Or.inl h))⟩,
    Continuous.subtype_mk (ContinuousMap.curry ⟨fun p : Z × I => v.1 (p.2, p.1),
      by fun_prop⟩).continuous _⟩, fun z hz => Cp.ext fun t => v.2 _ (Or.inr (Or.inr hz))⟩

@[simp] theorem uswp_v (v : Cp (I × Z) {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 ∈ A} G) (t z) :
    ((uswp v).1 z).1 t = v.1 (t, z) := rfl

theorem nm_swp (u : Cp Z A (Om G)) : nm (swp u) = nm u := by
  refine le_antisymm (Cp.nm_le _ (nm_nonneg _) ?_) (Cp.nm_le _ (nm_nonneg _) fun z =>
    Cp.nm_le _ (nm_nonneg _) fun t => ?_)
  · rintro ⟨t, z⟩
    exact (Cp.nm_apply (u.1 z) t).trans (Cp.nm_apply u z)
  · exact Cp.nm_apply (swp u) (t, z)

theorem uswp_swp (u : Cp Z A (Om G)) : uswp (swp u) = u :=
  Cp.ext fun z => Cp.ext fun t => rfl

noncomputable def uswpH : Cp (I × Z) {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 ∈ A} G →+ Cp Z A (Om G) where
  toFun := uswp
  map_zero' := rfl
  map_add' _ _ := rfl

theorem uswpH_le (v : Cp (I × Z) {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 ∈ A} G) :
    nm (uswpH v) ≤ nm v := by
  rw [← nm_swp]; exact le_of_eq (congrArg nm (Cp.ext fun p => rfl))

theorem LC.om (h : LC (Cp (I × Z) {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 ∈ A} G)) : LC (Cp Z A (Om G)) :=
  LC.image uswpH (cont_of_le uswpH_le) uswpH_le
    (fun ε hε => ⟨ε, hε, fun q hq => ⟨swp q, uswp_swp q, by rwa [nm_swp]⟩⟩) h

end Omega

section
variable {H E Q : Type} [AddGroup H] [PseudoMetricSpace H] [BI H] [AddGroup E]
  [PseudoMetricSpace E] [BI E] [AddGroup Q] [PseudoMetricSpace Q] [BI Q]
  {i : H →+ E} {p : E →+ Q}

theorem Nice.unit : Nice I {t | t = 0 ∨ t = 1} := by
  refine Nice.homeo ⟨⟨fun p => p.1, fun t => (t, 0), fun p => Prod.ext rfl (Subsingleton.elim _ _),
    fun t => rfl⟩, continuous_fst, by fun_prop⟩ (fun z => ?_) Nice.pt.loop
  simp

theorem Fib.om (F : Fib i p) : Fib (Cm (Z := I) (A := {t | t = 0 ∨ t = 1}) i F.ses.ci)
    (Cm (Z := I) (A := {t | t = 0 ∨ t = 1}) p F.ses.cp) where
  ses := F.ses.cp_ses (F.op _ _ Nice.unit)
  com := by have := F.com; infer_instance
  op Z _ A h := by
    obtain ⟨h1, h2, -⟩ := h.good
    intro ε hε
    obtain ⟨δ, hδ, hF⟩ := F.op _ _ h.loop (ε / 2) (by positivity)
    refine ⟨δ, hδ, fun q hq hs => ?_⟩
    let q' : Cp Z A (Om Q) := ⟨q, hq⟩
    obtain ⟨x, x1, x2, x3⟩ := hF (swp q').1 (swp q').2 (by
      rintro ⟨t, z⟩
      exact (Cp.nm_apply (q z) t).trans_lt (hs z))
    let y := uswp (⟨x, x1⟩ : Cp (I × Z) {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 ∈ A} E)
    refine ⟨y.1, y.2, fun z => Cp.ext fun t => x2 (t, z), fun z => ?_⟩
    exact (Cp.nm_le _ (by positivity) fun t => (x3 (t, z)).le).trans_lt (by linarith)
  lcH Z _ _ A h := by
    obtain ⟨h1, h2, -⟩ := h.good
    exact (F.lcH _ _ h.loop).om
  lcE Z _ _ A h := by
    obtain ⟨h1, h2, -⟩ := h.good
    exact (F.lcE _ _ h.loop).om

/-- the boundary map into loops given by a contraction -/
def coneMap (S : Ses i p) (C : Ctr E) : H →+ Om Q where
  toFun h := ⟨⟨fun t => p (C.c (σ t) (i h)), S.cp.comp
      (C.cont.comp (f := fun t : I => (σ t, i h)) (by fun_prop))⟩, by
    rintro t (rfl | rfl)
    · show p (C.c (σ 0) (i h)) = 0
      rw [symm_zero, C.c1, map_zero]
    · show p (C.c (σ 1) (i h)) = 0
      rw [symm_one, C.c0, S.pi]⟩
  map_zero' := Cp.ext fun t => by
    show p (C.c (σ t) (i 0)) = 0
    simp
  map_add' x y := Cp.ext fun t => by
    show p (C.c (σ t) (i (x + y))) = p (C.c (σ t) (i x)) + p (C.c (σ t) (i y))
    simp

theorem coneMap_v (S : Ses i p) (C : Ctr E) (h : H) (t : I) :
    (coneMap S C h).1 t = p (C.c (σ t) (i h)) := rfl

theorem coneMap_cont (S : Ses i p) (C : Ctr E) : Continuous (coneMap S C) :=
  cont_of_le fun h => Cp.nm_le _ (nm_nonneg _) fun t =>
    (S.le _).trans ((C.le _ _).trans (S.iso h).le)

theorem cone_we (F : Fib i p) (C : Ctr E) : WE (coneMap F.ses C) (coneMap_cont F.ses C) := by
  intro n
  have hN := Nice.cube n
  constructor
  · rintro u ⟨γ, γ0, γ1⟩
    let Θ := unc (Z := I × (Fin n → I)) (A := {p | p.2 ∈ Cube.boundary (Fin n)})
      (cur (Z := I × (Fin n → I)) (A := {p | p.2 ∈ Cube.boundary (Fin n)}) (G := Q)
        ⟨fun q : I × (I × (Fin n → I)) => ((γ q.2.1).1 q.2.2).1 q.1, by
          have h1 := path_joint γ
          let ev' : C(I × (Fin n → I), C(I, Q)) :=
            ⟨fun p => ((γ p.1).1 p.2).1, continuous_subtype_val.comp h1⟩
          exact (ContinuousMap.uncurry ev').continuous.comp
            (f := fun q : I × (I × (Fin n → I)) => (q.2, q.1)) (by fun_prop)⟩
        (by
          rintro t ⟨r, z⟩ hz
          show ((γ r).1 z).1 t = 0
          rw [(γ r).2 z hz]; rfl))
    have hΘ : ∀ t r z, Θ (t, r, z) = ((γ r).1 z).1 t := fun t r z => rfl
    have h1 := F.hl hN (C.path (Cm i F.ses.ci u)) 0
      (Cp.ext fun z => by rw [C.path_v, symm_zero, C.c1]; rfl) rfl u 0
      (fun z => by rw [C.path_v, symm_one, C.c0]; rfl) (fun z => (map_zero i).symm)
      ⟨fun q => -Θ q, by fun_prop⟩
      (by
        rintro ⟨r, z⟩
        show -Θ (0, r, z) = 0
        rw [hΘ, ((γ r).1 z).2 _ (Or.inl rfl), neg_zero])
      (by
        rintro ⟨r, z⟩
        show -Θ (1, r, z) = 0
        rw [hΘ, ((γ r).1 z).2 _ (Or.inr rfl), neg_zero])
      (fun t z => by
        show -Θ (t, 0, z) = 0
        rw [hΘ, γ0]; exact neg_zero)
      (fun t r z hz => by
        show -Θ (t, r, z) = 0
        rw [hΘ, (γ r).2 z hz]; exact neg_zero)
      (fun t z => by
        show -Θ (t, 1, z) = _
        rw [hΘ, γ1]
        show _ = -p (C.c (σ t) (i (u.1 z))) + p 0
        rw [map_zero, add_zero]; rfl)
    have h2 := h1.symm
    simpa using h2
  · intro v
    obtain ⟨w, w0, w1⟩ := F.pl hN (cur (swp v).1 (fun t z hz => (swp v).2 _ (Or.inr (Or.inr hz))))
      (Cp.ext fun z => (swp v).2 _ (Or.inl rfl))
    obtain ⟨u, hu⟩ := F.ses.ex' (w 1) fun z => by rw [w1]; exact (swp v).2 _ (Or.inr (Or.inl rfl))
    have hw := path_joint w
    refine ⟨u, ?_⟩
    have hi := F.ses.ci
    have hp := F.ses.cp
    let Θ : C(I × (I × (Fin n → I)), Q) :=
      ⟨fun q => p (C.c (σ q.1) (-(C.c (σ q.2.1) (i (u.1 q.2.2))) + (w q.2.1).1 q.2.2)), by
        have c1 : Continuous fun q : I × (I × (Fin n → I)) => C.c (σ q.2.1) (i (u.1 q.2.2)) :=
          C.cont.comp (f := fun q : I × (I × (Fin n → I)) => (σ q.2.1, i (u.1 q.2.2)))
            (by fun_prop)
        have c2 : Continuous fun q : I × (I × (Fin n → I)) => (w q.2.1).1 q.2.2 :=
          hw.comp (f := fun q : I × (I × (Fin n → I)) => q.2) (by fun_prop)
        exact hp.comp (C.cont.comp (f := fun q : I × (I × (Fin n → I)) =>
          (σ q.1, -(C.c (σ q.2.1) (i (u.1 q.2.2))) + (w q.2.1).1 q.2.2))
            (by fun_prop))⟩
    have hΘ : ∀ r t z, Θ (r, t, z) =
      p (C.c (σ r) (-(C.c (σ t) (i (u.1 z))) + (w t).1 z)) := fun r t z => rfl
    let Λ : C(I, Cp (I × (Fin n → I)) {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 ∈ Cube.boundary (Fin n)} Q) :=
      cur Θ (by
        rintro r ⟨t, z⟩ (hz | hz | hz)
        · simp only at hz; subst hz
          rw [hΘ, w0, symm_zero, C.c1]
          show p (C.c _ (-0 + 0)) = 0
          simp
        · simp only at hz; subst hz
          rw [hΘ, symm_one, C.c0, hu, neg_add_cancel]; simp
        · rw [hΘ, u.2 z hz, (w t).2 z hz]; simp)
    refine ⟨⟨fun r => uswpH (Λ r), (cont_of_le uswpH_le).comp Λ.continuous⟩, ?_, ?_⟩
    · refine Cp.ext fun z => Cp.ext fun t => ?_
      show Θ (0, t, z) = 0
      rw [hΘ, symm_zero, C.c1, map_zero]
    · refine Cp.ext fun z => Cp.ext fun t => ?_
      show Θ (1, t, z) = -p (C.c (σ t) (i (u.1 z))) + (v.1 z).1 t
      rw [hΘ, symm_one, C.c0, map_add, map_neg, w1]; rfl

end

section five
variable {H E Q : Type} [AddGroup H] [PseudoMetricSpace H] [BI H] [AddGroup E]
  [PseudoMetricSpace E] [BI E] [AddGroup Q] [PseudoMetricSpace Q] [BI Q]
  {i : H →+ E} {p : E →+ Q}
  {H' E' Q' : Type} [AddGroup H'] [PseudoMetricSpace H'] [BI H'] [AddGroup E']
  [PseudoMetricSpace E'] [BI E'] [AddGroup Q'] [PseudoMetricSpace Q'] [BI Q']
  {i' : H' →+ E'} {p' : E' →+ Q'}
  {a : H →+ H'} {b : E →+ E'} {c : Q →+ Q'}

/-- comparison for loops -/
theorem Fib.hl' (F : Fib i p) {n : ℕ} (x y : Cp (Fin n → I) (Cube.boundary (Fin n)) H)
    (α β : C(I, Cp (Fin n → I) (Cube.boundary (Fin n)) E)) (a0 : α 0 = 0) (b0 : β 0 = 0)
    (a1 : ∀ z, (α 1).1 z = i (x.1 z)) (b1 : ∀ z, (β 1).1 z = i (y.1 z))
    (q r : Cp (Fin (n + 1) → I) (Cube.boundary (Fin (n + 1))) Q)
    (hq : ∀ t z, q.1 (Fin.cons t z) = p ((α t).1 z))
    (hr : ∀ t z, r.1 (Fin.cons t z) = p ((β t).1 z)) (h : J0 (-q + r)) : J0 (-x + y) := by
  obtain ⟨γ, g0, g1⟩ := h
  have hc := path_joint γ
  refine F.hl (Nice.cube n) α β a0 b0 x y a1 b1
    ⟨fun s => (γ s.2.1).1 (consH n (s.1, s.2.2)), hc.comp
      (f := fun s : I × (I × (Fin n → I)) => (s.2.1, consH n (s.1, s.2.2))) (by fun_prop)⟩
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨r, z⟩; exact (γ r).2 _ ((bd_cons 0 z).2 (Or.inl rfl))
  · rintro ⟨r, z⟩; exact (γ r).2 _ ((bd_cons 1 z).2 (Or.inr (Or.inl rfl)))
  · intro t z
    show (γ 0).1 _ = 0
    rw [g0]; rfl
  · intro t r z hz; exact (γ r).2 _ ((bd_cons t z).2 (Or.inr (Or.inr hz)))
  · intro t z
    show (γ 1).1 (Fin.cons t z) = _
    rw [g1, ← hq, ← hr]; rfl

theorem J0.lift (F : Fib i p) {n : ℕ} {q : Cp (Fin n → I) (Cube.boundary (Fin n)) Q}
    (h : J0 q) : ∃ e : Cp (Fin n → I) (Cube.boundary (Fin n)) E, J0 e ∧ Cm p F.ses.cp e = q := by
  obtain ⟨γ, g0, g1⟩ := h
  obtain ⟨w, w0, w1⟩ := F.pl (Nice.cube n) γ g0
  exact ⟨w 1, ⟨w, w0, rfl⟩, Cp.ext fun z => by rw [Cm_v, w1, g1]⟩

/-- lift of a loop to a path -/
theorem Fib.tr (F : Fib i p) {n : ℕ}
    (q : Cp (Fin (n + 1) → I) (Cube.boundary (Fin (n + 1))) Q) :
    ∃ (w : C(I, Cp (Fin n → I) (Cube.boundary (Fin n)) E))
      (h : Cp (Fin n → I) (Cube.boundary (Fin n)) H), w 0 = 0 ∧
      (∀ z, (w 1).1 z = i (h.1 z)) ∧ ∀ t z, q.1 (Fin.cons t z) = p ((w t).1 z) := by
  obtain ⟨w, w0, w1⟩ := F.pl (Nice.cube n) (toPath q) (toPath_zero q)
  obtain ⟨h, hh⟩ := F.ses.ex' (w 1) fun z => by rw [w1, toPath_one]; rfl
  exact ⟨w, h, w0, fun z => (hh z).symm, fun t z => (w1 t z).symm⟩

/-- a path with end in the zero component of the fibre is corrected to a loop -/
theorem Fib.close (F : Fib i p) {n : ℕ}
    (w : C(I, Cp (Fin n → I) (Cube.boundary (Fin n)) E)) (w0 : w 0 = 0)
    (h : Cp (Fin n → I) (Cube.boundary (Fin n)) H) (w1 : ∀ z, (w 1).1 z = i (h.1 z)) (hh : J0 h) :
    ∃ e : Cp (Fin (n + 1) → I) (Cube.boundary (Fin (n + 1))) E,
      ∀ t z, p (e.1 (Fin.cons t z)) = p ((w t).1 z) := by
  obtain ⟨γ, g0, g1⟩ := hh
  refine ⟨ofPath ⟨fun t => w t - Cm i F.ses.ci (γ t), by
    have := Cm_cont (Z := Fin n → I) (A := Cube.boundary (Fin n)) i F.ses.ci
    fun_prop⟩ ?_ ?_, fun t z => ?_⟩
  · show w 0 - Cm i F.ses.ci (γ 0) = 0
    rw [w0, g0]; simp
  · show w 1 - Cm i F.ses.ci (γ 1) = 0
    rw [g1, sub_eq_zero]
    exact Cp.ext w1
  · rw [ofPath_v]
    show p ((w t).1 z - i ((γ t).1 z)) = _
    rw [map_sub, F.ses.pi, sub_zero]

theorem five_mid (F : Fib i p) (F' : Fib i' p') (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hsur : Function.Surjective p) (hi : ∀ x, b (i x) = i' (a x))
    (hp : ∀ x, c (p x) = p' (b x)) (Wa : WE a ha) (Wc : WE c hc) : WE b hb := by
  -- the last step is common for both dimensions
  have fin : ∀ n (e : Cp (Fin n → I) (Cube.boundary (Fin n)) E)
      (e' : Cp (Fin n → I) (Cube.boundary (Fin n)) E'),
      J0 (-(Cm c hc (Cm p F.ses.cp e)) + Cm p' F'.ses.cp e') → ∃ u, J0 (-(Cm b hb u) + e') := by
    intro n e e' h
    obtain ⟨d, d1, d2⟩ := h.lift F'
    obtain ⟨h', hh'⟩ := F'.ses.ex' (-d + (-(Cm b hb e) + e')) (fun z => by
      have := congrArg (fun v => v.1 z) d2
      have h2 : p' (d.1 z) = -c (p (e.1 z)) + p' (e'.1 z) := this
      show p' (-d.1 z + (-b (e.1 z) + e'.1 z)) = 0
      rw [map_add, map_neg, h2, map_add, map_neg, ← hp, neg_add_cancel])
    obtain ⟨x, hx⟩ := (Wa n).2 h'
    refine ⟨e + Cm i F.ses.ci x, ?_⟩
    have h3 : -(Cm b hb e) + e' = d + Cm i' F'.ses.ci h' := by
      have : Cm i' F'.ses.ci h' = -d + (-(Cm b hb e) + e') := Cp.ext hh'
      rw [this, add_neg_cancel_left]
    have h4 : Cm b hb (e + Cm i F.ses.ci x) = Cm b hb e + Cm i' F'.ses.ci (Cm a ha x) := by
      rw [map_add]; congr 1
      exact Cp.ext fun z => hi _
    rw [h4, neg_add_rev, add_assoc, h3]
    have h5 := (d1.conj (Cm i' F'.ses.ci (Cm a ha x))).add (hx.cm i' F'.ses.ci)
    rw [map_add, map_neg] at h5
    simpa [add_assoc] using h5
  intro n
  constructor
  · intro e he
    have h1 : J0 (Cm p F.ses.cp e) := (Wc n).1 _ (by
      have := he.cm p' F'.ses.cp
      convert this using 1
      exact Cp.ext fun z => hp _)
    obtain ⟨e1, e2, e3⟩ := h1.lift F
    obtain ⟨h, hh⟩ := F.ses.ex' (-e1 + e) (fun z => by
      have := congrArg (fun v => v.1 z) e3
      have h2 : p (e1.1 z) = p (e.1 z) := this
      show p (-e1.1 z + e.1 z) = 0
      rw [map_add, map_neg, h2, neg_add_cancel])
    have hh' : Cm i F.ses.ci h = -e1 + e := Cp.ext hh
    have h3 : J0 (Cm i' F'.ses.ci (Cm a ha h)) := by
      have := (e2.cm b hb).neg.add he
      rw [← map_neg, ← map_add, ← hh'] at this
      convert this using 1
      exact Cp.ext fun z => (hi _).symm
    obtain ⟨β, b0, b1⟩ := h3
    let q' := ofPath ⟨fun t => Cm p' F'.ses.cp (β t), (Cm_cont _ _).comp β.continuous⟩
      (by show Cm p' F'.ses.cp (β 0) = 0; rw [b0, map_zero])
      (by show Cm p' F'.ses.cp (β 1) = 0; rw [b1]; exact Cp.ext fun z => F'.ses.pi _)
    obtain ⟨q, hq⟩ := (Wc (n + 1)).2 q'
    obtain ⟨w, x, w0, w1, w2⟩ := F.tr q
    have h4 : J0 (-(Cm a ha x) + Cm a ha h) := by
      refine F'.hl' _ _ ⟨fun t => Cm b hb (w t), (Cm_cont _ _).comp w.continuous⟩ β
        (by show Cm b hb (w 0) = 0; rw [w0, map_zero]) b0 (fun z => ?_) (fun z => ?_) _ _
        (fun t z => ?_) (fun t z => ?_) hq
      · show b ((w 1).1 z) = i' (a (x.1 z))
        rw [w1, hi]
      · rw [b1]; rfl
      · show c (q.1 _) = p' (b ((w t).1 z))
        rw [w2, hp]
      · rw [ofPath_v]; rfl
    rw [← map_neg, ← map_add] at h4
    have h5 := (Wa n).1 _ h4
    have h6 : J0 (Cm i F.ses.ci x) := ⟨w, w0, Cp.ext w1⟩
    have h7 := h6.add (h5.cm i F.ses.ci)
    rw [← map_add, add_neg_cancel_left, hh'] at h7
    exact h7.of e2
  · intro e'
    obtain ⟨q, hq⟩ := (Wc n).2 (Cm p' F'.ses.cp e')
    cases n with
    | zero =>
      obtain ⟨x, hx⟩ := hsur (q.1 0)
      refine fin 0 ⟨ContinuousMap.const _ x, fun z hz => ?_⟩ e' ?_
      · obtain ⟨j, -⟩ := hz; exact j.elim0
      · convert hq using 3
        refine Cp.ext fun z => ?_
        show c (p x) = c (q.1 z)
        rw [hx]
        congr 2
        exact Subsingleton.elim _ _
    | succ n =>
      obtain ⟨w, x, w0, w1, w2⟩ := F.tr q
      have h4 : J0 (-(Cm a ha x) + 0) := by
        refine F'.hl' _ _ ⟨fun t => Cm b hb (w t), (Cm_cont _ _).comp w.continuous⟩ (toPath e')
          (by show Cm b hb (w 0) = 0; rw [w0, map_zero]) (toPath_zero _) (fun z => ?_)
          (fun z => ?_) _ _ (fun t z => ?_) (fun t z => ?_) hq
        · show b ((w 1).1 z) = i' (a (x.1 z))
          rw [w1, hi]
        · rw [toPath_one]; exact (map_zero i').symm
        · show c (q.1 _) = p' (b ((w t).1 z))
          rw [w2, hp]
        · rfl
      have h5 : J0 x := (Wa n).1 _ (by simpa using h4.neg)
      obtain ⟨e, he⟩ := F.close w w0 x w1 h5
      refine fin (n + 1) e e' ?_
      convert hq using 3
      refine ext_cons fun t z => ?_
      show c (p (e.1 _)) = c (q.1 _)
      rw [he, w2]

theorem five_right (F : Fib i p) (F' : Fib i' p') (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hsur : Function.Surjective p) (hsur' : Function.Surjective p')
    (hi : ∀ x, b (i x) = i' (a x)) (hp : ∀ x, c (p x) = p' (b x)) (Wa : WE a ha)
    (cE : ∀ n (u : Cp (Fin n → I) (Cube.boundary (Fin n)) E), J0 u)
    (cE' : ∀ n (u : Cp (Fin n → I) (Cube.boundary (Fin n)) E'), J0 u) : WE c hc := by
  intro n
  cases n with
  | zero =>
    have h1 : ∀ q : Cp (Fin 0 → I) (Cube.boundary (Fin 0)) Q, J0 q := by
      intro q
      obtain ⟨x, hx⟩ := hsur (q.1 0)
      have := (cE 0 ⟨ContinuousMap.const _ x, fun z hz => by
        obtain ⟨j, -⟩ := hz; exact j.elim0⟩).cm p F.ses.cp
      convert this using 1
      refine Cp.ext fun z => ?_
      show _ = p x
      rw [hx]; congr 1; exact Subsingleton.elim _ _
    have h2 : ∀ q : Cp (Fin 0 → I) (Cube.boundary (Fin 0)) Q', J0 q := by
      intro q
      obtain ⟨x, hx⟩ := hsur' (q.1 0)
      have := (cE' 0 ⟨ContinuousMap.const _ x, fun z hz => by
        obtain ⟨j, -⟩ := hz; exact j.elim0⟩).cm p' F'.ses.cp
      convert this using 1
      refine Cp.ext fun z => ?_
      show _ = p' x
      rw [hx]; congr 1; exact Subsingleton.elim _ _
    exact ⟨fun u _ => h1 u, fun v => ⟨0, by simpa using h2 v⟩⟩
  | succ n =>
    constructor
    · intro q hq
      obtain ⟨w, x, w0, w1, w2⟩ := F.tr q
      have h4 : J0 (-(Cm a ha x) + 0) := by
        refine F'.hl' _ _ ⟨fun t => Cm b hb (w t), (Cm_cont _ _).comp w.continuous⟩ 0
          (by show Cm b hb (w 0) = 0; rw [w0, map_zero]) rfl (fun z => ?_)
          (fun z => (map_zero i').symm) (Cm c hc q) 0 (fun t z => ?_)
          (fun t z => (map_zero p').symm) (by simpa using hq.neg)
        · show b ((w 1).1 z) = i' (a (x.1 z))
          rw [w1, hi]
        · show c (q.1 _) = p' (b ((w t).1 z))
          rw [w2, hp]
      have h5 : J0 x := (Wa n).1 _ (by simpa using h4.neg)
      obtain ⟨e, he⟩ := F.close w w0 x w1 h5
      have := (cE _ e).cm p F.ses.cp
      convert this using 1
      refine ext_cons fun t z => ?_
      show _ = p (e.1 _)
      rw [he, w2]
    · intro q'
      obtain ⟨β, y, b0, b1, b2⟩ := F'.tr q'
      obtain ⟨x, hx⟩ := (Wa n).2 y
      obtain ⟨α, a0, a1⟩ := cE n (Cm i F.ses.ci x)
      let q := ofPath ⟨fun t => Cm p F.ses.cp (α t), (Cm_cont _ _).comp α.continuous⟩
        (by show Cm p F.ses.cp (α 0) = 0; rw [a0, map_zero])
        (by show Cm p F.ses.cp (α 1) = 0; rw [a1]; exact Cp.ext fun z => F.ses.pi _)
      refine ⟨q, ?_⟩
      have hcm := Cm_cont (Z := Fin n → I) (A := Cube.boundary (Fin n)) b hb
      obtain ⟨e, he⟩ := F'.close ⟨fun t => -(Cm b hb (α t)) + β t, by fun_prop⟩
        (by show -(Cm b hb (α 0)) + β 0 = 0; rw [a0, b0]; simp) (-(Cm a ha x) + y)
        (fun z => by
          show -(b ((α 1).1 z)) + (β 1).1 z = i' (-a (x.1 z) + y.1 z)
          rw [a1, b1, map_add, map_neg, ← hi]; rfl) hx
      have := (cE' _ e).cm p' F'.ses.cp
      convert this using 1
      refine ext_cons fun t z => ?_
      show -c (q.1 _) + q'.1 _ = p' (e.1 _)
      rw [he, b2, ofPath_v]
      show -c (p ((α t).1 z)) + _ = p' (-(b ((α t).1 z)) + (β t).1 z)
      rw [map_add, map_neg, hp]

theorem om_surj (F : Fib i p) (h : ∀ x : H, J0 x) :
    Function.Surjective (Cm (Z := I) (A := {t | t = 0 ∨ t = 1}) p F.ses.cp) := by
  intro q
  obtain ⟨w, w0, w1⟩ := F.pl Nice.pt (cur ⟨fun x : I × (Fin 0 → I) => q.1 x.1, by fun_prop⟩
    (by intro t z hz; exact hz.elim)) (Cp.ext fun z => q.2 _ (Or.inl rfl))
  obtain ⟨x, hx⟩ := F.ses.ex ((w 1).1 0) (by rw [w1]; exact q.2 _ (Or.inr rfl))
  obtain ⟨γ, g0, g1⟩ := h x
  have hw := path_joint w
  have hi := F.ses.ci
  refine ⟨⟨⟨fun t => (w t).1 0 - i (γ t), by
    have := hw.comp (f := fun t : I => (t, (0 : Fin 0 → I))) (by fun_prop)
    exact this.sub (hi.comp γ.continuous)⟩, ?_⟩, Cp.ext fun t => ?_⟩
  · rintro t (rfl | rfl)
    · show (w 0).1 0 - i (γ 0) = 0
      rw [w0, g0]
      show (0 : E) - i 0 = 0
      rw [map_zero, sub_zero]
    · show (w 1).1 0 - i (γ 1) = 0
      rw [g1, hx, sub_self]
  · show p ((w t).1 0 - i (γ t)) = _
    rw [map_sub, F.ses.pi, sub_zero, w1]; rfl

end five

end OMA.Mo

end MoB6

section MoC1

namespace OMA.Mo

open unitInterval Topology Filter MeasureTheory

/-- functors to pairs of sets -/
structure PS where
  X : Type → Type
  B : ∀ P, Set (X P)
  map : ∀ {P Q : Type}, (P → Q) → X Q → X P
  base : ∀ {P Q : Type} (f : P → Q) (t : X Q), t ∈ B Q → map f t ∈ B P
  map_id : ∀ {P : Type} (t : X P), map (id : P → P) t = t
  map_comp : ∀ {P Q S : Type} (f : P → Q) (g : Q → S) (t : X S), map f (map g t) = map (g ∘ f) t

/-- suspension -/
abbrev Su (T : PS) : PS where
  X P := (P → Prop) × T.X P
  B P := {p | (∀ i, ¬ p.1 i) ∨ (∀ i, p.1 i) ∨ p.2 ∈ T.B P}
  map f p := (p.1 ∘ f, T.map f p.2)
  base f p h := h.elim (fun h => Or.inl fun i => h _) fun h =>
    h.elim (fun h => Or.inr (Or.inl fun i => h _)) fun h => Or.inr (Or.inr (T.base f _ h))
  map_id t := Prod.ext rfl (T.map_id _)
  map_comp f g t := Prod.ext rfl (T.map_comp _ _ _)

/-- cone -/
abbrev Co (T : PS) : PS where
  X P := (P → Prop) × T.X P
  B P := {p | (∀ i, ¬ p.1 i) ∨ p.2 ∈ T.B P}
  map f p := (p.1 ∘ f, T.map f p.2)
  base f p h := h.elim (fun h => Or.inl fun i => h _) fun h => Or.inr (T.base f _ h)
  map_id t := Prod.ext rfl (T.map_id _)
  map_comp f g t := Prod.ext rfl (T.map_comp _ _ _)

/-- constant functor -/
abbrev Ko (J : Type) : PS where
  X _ := Option J
  B _ := {none}
  map _ t := t
  base _ _ h := h
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- group functors of a set and a pair -/
structure BF where
  obj : Type → (X : Type) → Set X → Type
  grp : ∀ P X B, AddGroup (obj P X B)
  mp : ∀ {P Q X Y : Type} {B : Set X} {B' : Set Y} (f : P → Q) (φ : X → Y)
    (_ : ∀ t ∈ B, φ t ∈ B'), obj Q X B →+ obj P Y B'
  mp_id : ∀ {P X : Type} {B : Set X} (h : ∀ t ∈ B, id t ∈ B) (x : obj P X B),
    mp (id : P → P) (id : X → X) h x = x
  mp_comp : ∀ {P Q S X Y Z : Type} {B : Set X} {B' : Set Y} {B'' : Set Z} (f : P → Q)
    (g : Q → S) (φ : X → Y) (ψ : Y → Z) (h : ∀ t ∈ B, φ t ∈ B') (h' : ∀ t ∈ B', ψ t ∈ B'')
    (x : obj S X B), mp f ψ h' (mp g φ h x) = mp (g ∘ f) (ψ ∘ φ) (fun t ht => h' _ (h t ht)) x
  mp_zero : ∀ {P Q X Y : Type} {B : Set X} {B' : Set Y} (f : P → Q) (φ : X → Y)
    (h : ∀ t ∈ B, φ t ∈ B') (_ : ∀ t, φ t ∈ B') (x : obj Q X B), mp f φ h x = 0

instance (F : BF) (P X B) : AddGroup (F.obj P X B) := F.grp P X B

theorem BF.mp_congr (F : BF) {P Q X Y : Type} {B : Set X} {B' : Set Y} {f g : P → Q}
    {φ ψ : X → Y} (h : ∀ t ∈ B, φ t ∈ B') (h' : ∀ t ∈ B, ψ t ∈ B') (e : f = g) (e' : φ = ψ)
    (x : F.obj Q X B) : F.mp f φ h x = F.mp g ψ h' x := by
  subst e; subst e'; rfl

/-- commuting squares -/
theorem BF.sq (F : BF) {P Q Q' S X Y Y' Z : Type} {B : Set X} {B₁ : Set Y} {B₂ : Set Y'}
    {B₃ : Set Z} {f : P → Q} {g : Q → S} {φ : X → Y} {ψ : Y → Z} {f' : P → Q'} {g' : Q' → S}
    {φ' : X → Y'} {ψ' : Y' → Z} (h : ∀ t ∈ B, φ t ∈ B₁) (h' : ∀ t ∈ B₁, ψ t ∈ B₃)
    (k : ∀ t ∈ B, φ' t ∈ B₂) (k' : ∀ t ∈ B₂, ψ' t ∈ B₃) (e : g ∘ f = g' ∘ f')
    (e' : ψ ∘ φ = ψ' ∘ φ') (x : F.obj S X B) :
    F.mp f ψ h' (F.mp g φ h x) = F.mp f' ψ' k' (F.mp g' φ' k x) := by
  rw [F.mp_comp, F.mp_comp]
  exact F.mp_congr _ _ e e' x

theorem BF.tr (F : BF) {P Q S X Y Z : Type} {B : Set X} {B₁ : Set Y}
    {B₃ : Set Z} {f : P → Q} {g : Q → S} {φ : X → Y} {ψ : Y → Z} {k : P → S} {χ : X → Z}
    (h : ∀ t ∈ B, φ t ∈ B₁) (h' : ∀ t ∈ B₁, ψ t ∈ B₃) (h'' : ∀ t ∈ B, χ t ∈ B₃) (e : g ∘ f = k)
    (e' : ψ ∘ φ = χ) (x : F.obj S X B) :
    F.mp f ψ h' (F.mp g φ h x) = F.mp k χ h'' x := by
  rw [F.mp_comp]
  exact F.mp_congr _ _ e e' x
/-- evaluation of a functor of two variables on a functor of pairs -/
abbrev BF.gf (F : BF) (T : PS) : GF where
  obj P := F.obj P (T.X P) (T.B P)
  grp P := F.grp _ _ _
  res f := F.mp f (T.map f) (T.base f)
  res_id x := (F.mp_congr _ (fun t ht => ht) rfl (funext T.map_id) x).trans (F.mp_id _ x)
  res_comp f g x := (F.mp_comp _ _ _ _ _ _ x).trans
    (F.mp_congr _ _ rfl (funext (T.map_comp f g)) x)

/-- suspension at one level -/
abbrev BF.st (F : BF) (T : PS) {P : Type} (D : P → Prop) : (F.gf T).obj P →+ (F.gf (Su T)).obj P :=
  F.mp id (fun u => (fun i => ¬ D i, u)) fun _ h => Or.inr (Or.inr h)

theorem BF.st_nat (F : BF) (T : PS) {P Q : Type} (f : P → Q) (D : Q → Prop)
    (x : (F.gf T).obj Q) :
    (F.gf (Su T)).res f (F.st T D x) = F.st T (D ∘ f) ((F.gf T).res f x) :=
  F.sq _ _ _ _ (by rfl) (by rfl) x

theorem BF.st_bot (F : BF) (T : PS) {P : Type} (x : (F.gf T).obj P) :
    F.st T (fun _ => False) x = 0 :=
  F.mp_zero (B' := (Su T).B P) (id : P → P) (fun u : T.X P => ((fun _ => ¬ False : P → Prop), u))
    _ (fun _ => Or.inr (Or.inl fun _ => not_false)) x

theorem BF.st_top (F : BF) (T : PS) {P : Type} (x : (F.gf T).obj P) :
    F.st T (fun _ => True) x = 0 :=
  F.mp_zero (B' := (Su T).B P) (id : P → P) (fun u : T.X P => ((fun _ => ¬ True : P → Prop), u))
    _ (fun _ => Or.inl fun _ => not_not_intro trivial) x

def BF.sm (F : BF) (T : PS) (t : I) : R (F.gf T) →+ R (F.gf (Su T)) where
  toFun x := R.mk (fun n a => F.st T (fun i => cut t (a i)) (x.v n a)) fun m n f a => by
    rw [F.st_nat, R.comp]; rfl
  map_zero' := R.ext fun n a => map_zero (F.st T _)
  map_add' := fun x y => R.ext fun n a => map_add (F.st T _) _ _

theorem BF.sm_v (F : BF) (T : PS) (t : I) (x : R (F.gf T)) (n a) :
    (F.sm T t x).v n a = F.st T (fun i => cut t (a i)) (x.v n a) := rfl

theorem BF.sm_zero (F : BF) (T : PS) (x : R (F.gf T)) : F.sm T 0 x = 0 := R.ext fun n a => by
  rw [F.sm_v, show (fun i => cut 0 (a i)) = fun _ => False from
    funext fun i => propext ⟨cut_zero _, False.elim⟩, F.st_bot]; rfl

theorem BF.sm_one (F : BF) (T : PS) (x : R (F.gf T)) : F.sm T 1 x = 0 := R.ext fun n a => by
  rw [F.sm_v, show (fun i => cut 1 (a i)) = fun _ => True from
    funext fun i => propext ⟨fun _ => trivial, fun _ => Or.inr rfl⟩, F.st_top]; rfl

theorem BF.sm_le (F : BF) (T : PS) (t : I) (x : R (F.gf T)) : nm (F.sm T t x) ≤ nm x := by
  rw [nm_R, nm_R]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨B, hB, h1⟩ := nR_lt (lt_add_of_pos_right (nR x) hε)
  refine (nR_le (B := B) fun n a ha => ?_).trans h1.le
  rw [F.sm_v, hB n a ha, map_zero]

theorem BF.sm_lip (F : BF) (T : PS) (t t' : I) (x : R (F.gf T)) :
    nm (-(F.sm T t' x) + F.sm T t x) ≤ |(t : ℝ) - t'| := by
  rw [nm_R]
  refine (nR_le (B := {l | ¬ (cut t l ↔ cut t' l)}) fun n a ha => ?_).trans (cut_vol t t')
  rw [R.v_add, R.v_neg, F.sm_v, F.sm_v]
  have : (fun i => cut t (a i)) = fun i => cut t' (a i) :=
    funext fun i => propext (not_not.1 (ha i))
  rw [this, neg_add_cancel]

/-- the structure map -/
def BF.sus (F : BF) (T : PS) : R (F.gf T) →+ Om (R (F.gf (Su T))) where
  toFun x := ⟨⟨fun t => F.sm T (σ t) x, by
      have h : Continuous fun t : I => F.sm T t x := by
        rw [Metric.continuous_iff]
        intro t ε hε
        refine ⟨ε, hε, fun t' h => ?_⟩
        rw [dist_nm]
        refine (F.sm_lip T t' t x).trans_lt ?_
        rwa [Subtype.dist_eq, Real.dist_eq] at h
      exact h.comp continuous_symm⟩, by
    rintro t (rfl | rfl)
    · show F.sm T (σ 0) x = 0
      rw [symm_zero, F.sm_one]
    · show F.sm T (σ 1) x = 0
      rw [symm_one, F.sm_zero]⟩
  map_zero' := Cp.ext fun t => map_zero (F.sm T (σ t))
  map_add' x y := Cp.ext fun t => map_add (F.sm T (σ t)) x y

theorem BF.sus_v (F : BF) (T : PS) (x : R (F.gf T)) (t : I) :
    (F.sus T x).1 t = F.sm T (σ t) x := rfl

theorem BF.sus_cont (F : BF) (T : PS) : Continuous (F.sus T) :=
  cont_of_le fun x => Cp.nm_le _ (nm_nonneg _) fun t => F.sm_le T (σ t) x

/-- natural transformations -/
structure BH (F F' : BF) where
  app : ∀ P X B, F.obj P X B →+ F'.obj P X B
  nat : ∀ {P Q X Y : Type} {B : Set X} {B' : Set Y} (f : P → Q) (φ : X → Y)
    (h : ∀ t ∈ B, φ t ∈ B') (x : F.obj Q X B), app P Y B' (F.mp f φ h x) = F'.mp f φ h (app Q X B x)

def BH.gh {F F' : BF} (α : BH F F') (T : PS) : GH (F.gf T) (F'.gf T) where
  app P := α.app P _ _
  nat f x := α.nat f _ _ x

theorem BH.sm {F F' : BF} (α : BH F F') (T : PS) (t : I) (x : R (F.gf T)) :
    F'.sm T t ((α.gh T).rm x) = (α.gh (Su T)).rm (F.sm T t x) :=
  R.ext fun n a => (α.nat _ _ _ _).symm

theorem BH.sus {F F' : BF} (α : BH F F') (T : PS) (x : R (F.gf T)) :
    F'.sus T ((α.gh T).rm x) = Cm (α.gh (Su T)).rm (α.gh (Su T)).cont (F.sus T x) :=
  Cp.ext fun t => α.sm T (σ t) x

/-- short exact sequences -/
structure BSes {H E Q : BF} (i : BH H E) (p : BH E Q) : Prop where
  hi : ∀ (P : Type) [Nonempty P] X B x, i.app P X B x = 0 → x = 0
  hpi : ∀ P X B x, p.app P X B (i.app P X B x) = 0
  hex : ∀ (P : Type) [Nonempty P] X B x, p.app P X B x = 0 → ∃ h, i.app P X B h = x
  hp : ∀ P X B, Function.Surjective (p.app P X B)

section
variable {H E Q : BF} {i : BH H E} {p : BH E Q}

theorem BSes.ses (S : BSes i p) (T : PS) : Ses (i.gh T).rm (p.gh T).rm :=
  ses_of _ _ (fun P _ x h => S.hi P _ _ x h) (fun P x => S.hpi P _ _ x)
    (fun P _ x h => S.hex P _ _ x h) fun P => S.hp P _ _

theorem BSes.fib (S : BSes i p) (T : PS) : Fib (i.gh T).rm (p.gh T).rm := fibR (S.ses T)

theorem BSes.sur (S : BSes i p) (T : PS) : Function.Surjective (p.gh T).rm :=
  R_surj _ fun P => S.hp P _ _

/-- spectra -/
def Spec (F : BF) : Prop := ∀ T, WE (F.sus T) (F.sus_cont T)

theorem Spec.mid (S : BSes i p) (h : Spec H) (h' : Spec Q) : Spec E := fun T =>
  five_mid (S.fib T) (S.fib (Su T)).om (H.sus_cont T) (E.sus_cont T) (Q.sus_cont T) (S.sur T)
    (fun x => i.sus T x) (fun x => p.sus T x) (h T) (h' T)

theorem j0_om {G : Type} [AddGroup G] [PseudoMetricSpace G] [BI G] (C : Ctr G) (n : ℕ)
    (u : Cp (Fin n → I) (Cube.boundary (Fin n)) (Om G)) : J0 u := by
  have h := (C.j0 (swp u)).map uswpH (cont_of_le uswpH_le)
  exact h

/-- connected values on suspensions -/
def Conn (F : BF) : Prop := ∀ T (x : R (F.gf (Su T))), J0 x

theorem j0_of_ctr {G : Type} [AddGroup G] [PseudoMetricSpace G] [BI G] (C : Ctr G) (x : G) :
    J0 x :=
  ⟨⟨fun t => C.c (σ t) x, C.cont.comp (f := fun t : I => (σ t, x)) (by fun_prop)⟩, by
    show C.c (σ 0) x = 0
    rw [symm_zero, C.c1], by
    show C.c (σ 1) x = x
    rw [symm_one, C.c0]⟩

theorem Conn.right (S : BSes i p) (hE : ∀ T, Nonempty (Ctr (R (E.gf T)))) : Conn Q := by
  intro T x
  obtain ⟨C⟩ := hE (Su T)
  obtain ⟨y, rfl⟩ := S.sur (Su T) x
  exact (j0_of_ctr C y).map _ (p.gh (Su T)).cont

theorem Spec.right (S : BSes i p) (h : Spec H) (hc : Conn H)
    (hE : ∀ T, Nonempty (Ctr (R (E.gf T)))) : Spec Q := fun T => by
  obtain ⟨C⟩ := hE T
  obtain ⟨C'⟩ := hE (Su T)
  exact five_right (S.fib T) (S.fib (Su T)).om (H.sus_cont T) (E.sus_cont T) (Q.sus_cont T)
    (S.sur T) (om_surj (S.fib (Su T)) (hc T)) (fun x => i.sus T x) (fun x => p.sus T x) (h T)
    (fun n u => C.j0 u) (fun n u => j0_om C' n u)

end

section cone
variable (F : BF)

/-- inclusion in the cone -/
def coI (T : PS) : GH (F.gf T) (F.gf (Co T)) where
  app P := F.mp (id : P → P) (fun u => (fun _ => True, u)) fun _ h => Or.inr h
  nat f x := F.sq _ _ _ _ (by rfl) (by rfl) x

/-- projection to the suspension -/
def coP (T : PS) : GH (F.gf (Co T)) (F.gf (Su T)) where
  app P := F.mp (id : P → P) (id : (P → Prop) × T.X P → (P → Prop) × T.X P)
    fun _ h => h.elim Or.inl fun h => Or.inr (Or.inr h)
  nat f x := F.sq _ _ _ _ (by rfl) (by rfl) x

/-- cutting on the cone -/
def coC (T : PS) : GC (F.gf (Co T)) where
  κ {P} D := F.mp (id : P → P) (fun u : (P → Prop) × T.X P => (fun i => u.1 i ∧ ¬ D i, u.2))
    fun _ h => h.elim (fun h => Or.inl fun i (hi : _ ∧ _) => h i hi.1) Or.inr
  nat f D x := F.sq _ _ _ _ (by rfl) (by rfl) x
  bot {P} x := by
    refine (F.mp_congr (B' := (Co T).B P) _ (fun _ h => h) rfl ?_ x).trans (F.mp_id _ x)
    funext u
    have h : (fun i => u.1 i ∧ ¬ False) = u.1 :=
      funext fun i => propext ⟨fun h => h.1, fun h => ⟨h, not_false⟩⟩
    show ((fun i => u.1 i ∧ ¬ False), u.2) = u
    rw [h]
  top {P} x := F.mp_zero (B' := (Co T).B P) (id : P → P)
    (fun u : (P → Prop) × T.X P => (fun i => u.1 i ∧ ¬ True, u.2)) _
    (fun u => Or.inl fun i h => h.2 trivial) x

theorem coPI (T : PS) (P : Type) (x : (F.gf T).obj P) :
    (coP F T).app P ((coI F T).app P x) = 0 :=
  (F.mp_comp _ _ _ _ _ _ x).trans (F.mp_zero (B' := (Su T).B P) _ _ _
    (fun _ => Or.inr (Or.inl fun _ => trivial)) x)

theorem Spec.of_cone (S : ∀ T, Ses (coI F T).rm (coP F T).rm) : Spec F := fun T => by
  have h := cone_we (fibR (S T)) (coC F T).ctr
  have e : coneMap (fibR (S T)).ses (coC F T).ctr = F.sus T :=
    AddMonoidHom.ext fun x => Cp.ext fun t => R.ext fun n a => by
      show (coP F T).app _ ((coC F T).κ _ ((coI F T).app _ (x.v n a))) = F.st T _ (x.v n a)
      show F.mp _ _ _ (F.mp _ _ _ (F.mp _ _ _ (x.v n a))) = F.mp _ _ _ (x.v n a)
      rw [F.mp_comp, F.mp_comp]
      refine F.mp_congr _ _ rfl ?_ _
      funext u
      have h : (fun i => True ∧ ¬ cut (σ t) (a i)) = fun i => ¬ cut (σ t) (a i) :=
        funext fun i => propext ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
      show ((fun i => True ∧ ¬ cut (σ t) (a i)), u) = _
      rw [h]
  intro n
  have := h n
  simp only [e] at this
  exact this

theorem Conn.of_cone (S : ∀ T P, Function.Surjective ((coP F T).app P)) : Conn F := fun T x => by
  obtain ⟨y, rfl⟩ := R_surj (coP F T) (S T) x
  exact (j0_of_ctr (coC F T).ctr y).map _ (coP F T).cont

end cone
section U
variable {A : Type} [AddCommGroup A]

/-- push-forward of finitely supported functions, modulo a base set -/
noncomputable def push {X Y : Type} (φ : X → Y) (B' : Set Y) : (X →₀ A) →+ (Y →₀ A) :=
  by classical exact
  (Finsupp.filterAddHom (· ∉ B')).comp (Finsupp.mapDomain.addMonoidHom φ)

theorem push_mem {X Y : Type} (φ : X → Y) (B' : Set Y) (x : X →₀ A) {u : Y} (hu : u ∈ B') :
    push φ B' x u = 0 := by
  classical
  exact Finsupp.filter_apply_neg _ _ (not_not_intro hu)

theorem push_single {X Y : Type} (φ : X → Y) (B' : Set Y) (t : X) (a : A) (h : φ t ∉ B') :
    push φ B' (Finsupp.single t a) = Finsupp.single (φ t) a := by
  classical
  show Finsupp.filter _ (Finsupp.mapDomain φ _) = _
  rw [Finsupp.mapDomain_single, Finsupp.filter_single_of_pos (p := (· ∉ B')) h]

theorem push_single' {X Y : Type} (φ : X → Y) (B' : Set Y) (t : X) (a : A) (h : φ t ∈ B') :
    push φ B' (Finsupp.single t a) = 0 := by
  classical
  show Finsupp.filter _ (Finsupp.mapDomain φ _) = _
  rw [Finsupp.mapDomain_single, Finsupp.filter_single_of_neg (p := (· ∉ B')) (not_not_intro h)]

theorem push_comp {X Y Z : Type} (φ : X → Y) (ψ : Y → Z) (B' : Set Y) (B'' : Set Z)
    (h : ∀ t ∈ B', ψ t ∈ B'') (x : X →₀ A) : push ψ B'' (push φ B' x) = push (ψ ∘ φ) B'' x := by
  refine DFunLike.congr_fun (f := (push ψ B'').comp (push φ B')) (Finsupp.addHom_ext fun t a => ?_) x
  show push ψ B'' (push φ B' _) = _
  by_cases h1 : φ t ∈ B'
  · rw [push_single' _ _ _ _ h1, map_zero, push_single' _ _ _ _ (show (ψ ∘ φ) t ∈ B'' from h _ h1)]
  · rw [push_single _ _ _ _ h1]
    by_cases h2 : ψ (φ t) ∈ B''
    · rw [push_single' _ _ _ _ h2, push_single' _ _ _ _ (show (ψ ∘ φ) t ∈ B'' from h2)]
    · rw [push_single _ _ _ _ h2, push_single _ _ _ _ (show (ψ ∘ φ) t ∉ B'' from h2)]; rfl

theorem push_id {X : Type} (B : Set X) (x : X →₀ A) (h : ∀ t ∈ B, x t = 0) :
    push id B x = x := by
  classical
  show Finsupp.filter _ (Finsupp.mapDomain id x) = _
  rw [Finsupp.mapDomain_id, Finsupp.filter_eq_self_iff]
  exact fun t ht ht' => ht (h t ht')

theorem push_base {X Y : Type} (φ : X → Y) (B' : Set Y) (h : ∀ t, φ t ∈ B') (x : X →₀ A) :
    push φ B' x = 0 := by
  refine DFunLike.congr_fun (f := push φ B') (g := 0) (Finsupp.addHom_ext fun t a => ?_) x
  rw [push_single' _ _ _ _ (h t)]; rfl

theorem push_inj {X Y : Type} (φ : X → Y) (B' : Set Y) (hφ : Function.Injective φ) (x : X →₀ A)
    (t : X) (h : φ t ∉ B') : push φ B' x (φ t) = x t := by
  classical
  show Finsupp.filter _ (Finsupp.mapDomain φ x) _ = _
  rw [Finsupp.filter_apply_pos (p := (· ∉ B')) _ h, Finsupp.mapDomain_apply hφ]

theorem push_out {X Y : Type} (φ : X → Y) (B' : Set Y) (x : X →₀ A) (u : Y)
    (h : ∀ t, φ t ≠ u) : push φ B' x u = 0 := by
  by_cases hu : u ∈ B'
  · exact push_mem _ _ _ hu
  classical
  show Finsupp.filter _ (Finsupp.mapDomain φ x) _ = _
  rw [Finsupp.filter_apply_pos (p := (· ∉ B')) _ hu, Finsupp.mapDomain_notin_range]
  rintro ⟨t, ht⟩
  exact h t ht

variable (A)

/-- reduced finitely supported functions -/
def Fr (X : Type) (B : Set X) : AddSubgroup (X →₀ A) where
  carrier := {x | ∀ t ∈ B, x t = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {x y} hx hy t ht => by rw [Finsupp.add_apply, hx t ht, hy t ht, add_zero]
  neg_mem' := fun {x} hx t ht => by rw [Finsupp.neg_apply, hx t ht, neg_zero]

/-- the reduced free functor -/
noncomputable abbrev UB : BF where
  obj _ X B := Fr A X B
  grp _ _ _ := inferInstance
  mp {P Q X Y B B'} f φ _ := ((push φ B').comp (Fr A X B).subtype).codRestrict _
    fun x t ht => push_mem φ B' _ ht
  mp_id _ x := Subtype.ext (push_id _ _ x.2)
  mp_comp f g φ ψ h h' x := Subtype.ext (push_comp φ ψ _ _ h' _)
  mp_zero f φ _ h x := Subtype.ext (push_base _ _ h _)

theorem UB.mp_v {P Q X Y : Type} {B : Set X} {B' : Set Y} (f : P → Q) (φ : X → Y)
    (h : ∀ t ∈ B, φ t ∈ B') (x : (UB A).obj Q X B) : ((UB A).mp f φ h x).1 = push φ B' x.1 := rfl

theorem coS (T : PS) : Ses (coI (UB A) T).rm (coP (UB A) T).rm := by
  have hinj : ∀ P, Function.Injective fun u : T.X P => ((fun _ => True : P → Prop), u) :=
    fun P a b h => (Prod.ext_iff.1 h).2
  refine ses_of _ _ ?_ ?_ ?_ ?_
  · intro P _ x hx
    refine Subtype.ext (Finsupp.ext fun t => ?_)
    by_cases ht : t ∈ T.B P
    · exact x.2 t ht
    · have h1 := push_inj _ ((Co T).B P) (hinj P) x.1 t (by
        rintro (h | h)
        · exact h (Classical.arbitrary P) trivial
        · exact ht h)
      show x.1 t = 0
      rw [← h1]
      exact DFunLike.congr_fun (congrArg Subtype.val hx) ((fun _ => True, t) : (P → Prop) × T.X P)
  · exact coPI _ T
  · intro P _ x hx
    have hv : ∀ u, u ∉ (Su T).B P → x.1 u = 0 := fun u hu => by
      have h1 := push_inj (id : (Su T).X P → (Su T).X P) ((Su T).B P) (fun _ _ h => h) x.1 u hu
      refine h1.symm.trans ?_
      exact DFunLike.congr_fun (congrArg Subtype.val hx) u
    refine ⟨⟨x.1.comapDomain _ (hinj P).injOn, fun t ht => ?_⟩, Subtype.ext (Finsupp.ext ?_)⟩
    · rw [Finsupp.comapDomain_apply]
      exact x.2 _ (Or.inr ht)
    · rintro ⟨D, t⟩
      by_cases h1 : (D, t) ∈ (Co T).B P
      · rw [x.2 _ h1]; exact push_mem _ _ _ h1
      · by_cases h2 : ∀ i, D i
        · obtain rfl : D = fun _ => True := funext fun i => propext ⟨fun _ => trivial, fun _ => h2 i⟩
          refine (push_inj _ ((Co T).B P) (hinj P) _ t h1).trans ?_
          exact Finsupp.comapDomain_apply _ _ _ _
        · rw [hv (D, t) (by
            rintro (h | h | h)
            · exact h1 (Or.inl h)
            · exact h2 h
            · exact h1 (Or.inr h))]
          refine push_out _ _ _ _ fun u hu => ?_
          exact h2 fun i => by
            have h3 : True = D i := congrFun (Prod.ext_iff.1 hu).1 i
            exact h3 ▸ trivial
  · intro P y
    refine ⟨⟨y.1, fun t ht => y.2 t (ht.elim Or.inl fun h => Or.inr (Or.inr h))⟩,
      Subtype.ext (push_id _ _ y.2)⟩

theorem UB.spec : Spec (UB A) := Spec.of_cone _ (coS A)

theorem UB.conn : Conn (UB A) := Conn.of_cone _ fun T P y =>
  ⟨⟨y.1, fun t ht => y.2 t (ht.elim Or.inl fun h => Or.inr (Or.inr h))⟩,
      Subtype.ext (push_id _ _ y.2)⟩

end U

end OMA.Mo

end MoC1

section MoC2

namespace OMA.Mo

open unitInterval Topology Filter MeasureTheory

/-- functions of the points -/
abbrev Pw (F : BF) : BF where
  obj P X B := P → F.obj P X B
  grp _ _ _ := Pi.addGroup
  mp f φ h :=
    { toFun := fun x p => F.mp f φ h (x (f p))
      map_zero' := funext fun p => map_zero _
      map_add' := fun x y => funext fun p => map_add _ _ _ }
  mp_id h x := funext fun p => F.mp_id _ _
  mp_comp f g φ ψ h h' x := funext fun p => F.mp_comp _ _ _ _ _ _ _
  mp_zero f φ h h' x := funext fun p => F.mp_zero _ _ _ h' _

open Classical in
noncomputable def Pw.gc (F : BF) (T : PS) : GC ((Pw F).gf T) where
  κ {P} D :=
    { toFun := fun x p => if D p then 0 else x p
      map_zero' := funext fun p => ite_self _
      map_add' := fun x y => funext fun p => by
        show (if D p then 0 else x p + y p) = (if D p then 0 else x p) + (if D p then 0 else y p)
        split_ifs
        · rw [add_zero]
        · rfl }
  nat f D x := funext fun p => by
    show F.mp f _ _ (if D (f p) then 0 else x (f p)) = if D (f p) then 0 else F.mp f _ _ (x (f p))
    split_ifs
    · rw [map_zero]
    · rfl
  bot x := funext fun p => if_neg not_false
  top x := funext fun p => if_pos trivial

/-- contractible values -/
def Con (F : BF) : Prop := ∀ T, Nonempty (Ctr (R (F.gf T)))

theorem Pw.con (F : BF) : Con (Pw F) := fun T => ⟨(Pw.gc F T).ctr⟩

theorem Con.spec {F : BF} (h : Con F) : Spec F := fun T n => by
  obtain ⟨C⟩ := h T
  obtain ⟨C'⟩ := h (Su T)
  exact ⟨fun u _ => C.j0 u, fun v => ⟨0, j0_om C' n _⟩⟩

theorem Con.conn {F : BF} (h : Con F) : Conn F := fun T x => by
  obtain ⟨C'⟩ := h (Su T)
  exact j0_of_ctr C' x

/-- normal subfunctors -/
structure SB (F : BF) where
  c : ∀ P X B, AddSubgroup (F.obj P X B)
  nor : ∀ P X B, (c P X B).Normal
  mp : ∀ {P Q X Y : Type} {B : Set X} {B' : Set Y} (f : P → Q) (φ : X → Y)
    (h : ∀ t ∈ B, φ t ∈ B') (x : F.obj Q X B), x ∈ c Q X B → F.mp f φ h x ∈ c P Y B'

instance {F : BF} (N : SB F) (P X B) : (N.c P X B).Normal := N.nor P X B

/-- quotient functor -/
abbrev Qt (F : BF) (N : SB F) : BF where
  obj P X B := F.obj P X B ⧸ N.c P X B
  grp _ _ _ := QuotientAddGroup.Quotient.addGroup _
  mp f φ h := QuotientAddGroup.map _ _ (F.mp f φ h) fun x hx => N.mp f φ h x hx
  mp_id h x := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact congrArg _ (F.mp_id _ x)
  mp_comp f g φ ψ h h' x := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact congrArg _ (F.mp_comp _ _ _ _ _ _ x)
  mp_zero f φ h h' x := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact congrArg _ (F.mp_zero _ _ _ h' x)

abbrev Qt.p {F : BF} (N : SB F) : BH F (Qt F N) where
  app _ _ _ := QuotientAddGroup.mk' _
  nat _ _ _ _ := rfl

theorem Qt.ses {H F : BF} (N : SB F) (i : BH H F)
    (hi : ∀ (P : Type) [Nonempty P] X B x, i.app P X B x = 0 → x = 0)
    (h1 : ∀ P X B x, i.app P X B x ∈ N.c P X B)
    (h2 : ∀ (P : Type) [Nonempty P] X B, ∀ x ∈ N.c P X B, ∃ h, i.app P X B h = x) :
    BSes i (Qt.p N) where
  hi := hi
  hpi P X B x := (QuotientAddGroup.eq_zero_iff _).2 (h1 P X B x)
  hex P _ X B x hx := h2 P X B x ((QuotientAddGroup.eq_zero_iff _).1 hx)
  hp P X B := QuotientAddGroup.mk'_surjective _

/-- maps of quotients -/
def Qt.mp {F F' : BF} {N : SB F} {N' : SB F'} (α : BH F F')
    (h : ∀ P X B, ∀ x ∈ N.c P X B, α.app P X B x ∈ N'.c P X B) : BH (Qt F N) (Qt F' N') where
  app P X B := QuotientAddGroup.map _ _ (α.app P X B) fun x hx => h P X B x hx
  nat f φ h x := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact congrArg _ (α.nat _ _ _ x)

/-- subfunctor -/
abbrev Sb {F : BF} (N : SB F) : BF where
  obj P X B := N.c P X B
  grp _ _ _ := inferInstance
  mp {P Q X Y B B'} f φ h := ((F.mp f φ h).comp (N.c Q X B).subtype).codRestrict _
    fun x => N.mp f φ h x.1 x.2
  mp_id h x := Subtype.ext (F.mp_id _ _)
  mp_comp f g φ ψ h h' x := Subtype.ext (F.mp_comp _ _ _ _ _ _ _)
  mp_zero f φ h h' x := Subtype.ext (F.mp_zero _ _ _ h' _)

/-- product -/
abbrev Pr (F F' : BF) : BF where
  obj P X B := F.obj P X B × F'.obj P X B
  grp _ _ _ := Prod.instAddGroup
  mp f φ h := (F.mp f φ h).prodMap (F'.mp f φ h)
  mp_id h x := Prod.ext (F.mp_id _ _) (F'.mp_id _ _)
  mp_comp f g φ ψ h h' x := Prod.ext (F.mp_comp _ _ _ _ _ _ _) (F'.mp_comp _ _ _ _ _ _ _)
  mp_zero f φ h h' x := Prod.ext (F.mp_zero _ _ _ h' _) (F'.mp_zero _ _ _ h' _)

abbrev Pr.l (F F' : BF) : BH F (Pr F F') where
  app _ _ _ := AddMonoidHom.inl _ _
  nat f φ h x := Prod.ext rfl (map_zero (F'.mp f φ h)).symm

abbrev Pr.r (F F' : BF) : BH F' (Pr F F') where
  app _ _ _ := AddMonoidHom.inr _ _
  nat f φ h x := Prod.ext (map_zero (F.mp f φ h)).symm rfl

abbrev Pr.s (F F' : BF) : BH (Pr F F') F' where
  app _ _ _ := AddMonoidHom.snd _ _
  nat f φ h x := rfl

theorem Pr.ses (F F' : BF) : BSes (Pr.l F F') (Pr.s F F') where
  hi P _ X B x h := (Prod.ext_iff.1 h).1
  hpi P X B x := rfl
  hex P _ X B x hx := ⟨x.1, Prod.ext rfl hx.symm⟩
  hp P X B y := ⟨(0, y), rfl⟩

theorem Pr.conn {F F' : BF} (h : Conn F) (h' : Conn F') : Conn (Pr F F') := fun T x => by
  obtain ⟨a, ha⟩ := ((Pr.ses F F').ses (Su T)).ex
    (x - ((Pr.r F F').gh (Su T)).rm (((Pr.s F F').gh (Su T)).rm x)) (R.ext fun n a => by
      show ((x.v n a) - (0, (x.v n a).2)).2 = 0
      exact sub_self _)
  rw [← sub_add_cancel x (((Pr.r F F').gh (Su T)).rm (((Pr.s F F').gh (Su T)).rm x)), ← ha]
  exact ((h T a).map _ ((Pr.l F F').gh (Su T)).cont).add
    ((h' T _).map _ ((Pr.r F F').gh (Su T)).cont)

/-- constants -/
abbrev Pw.i (F : BF) : BH F (Pw F) where
  app P X B := Pi.constAddMonoidHom P (F.obj P X B)
  nat f φ h x := rfl

variable (A : Type) [AddCommGroup A]

/-- constant functions -/
noncomputable def cst : SB (Pw (UB A)) where
  c P X B := (Pi.constAddMonoidHom P ((UB A).obj P X B)).range
  nor P X B := ⟨by
    rintro _ ⟨x, rfl⟩ g
    refine ⟨x, funext fun p => ?_⟩
    show x = g p + x + -g p
    rw [show g p + x = x + g p from Subtype.ext (add_comm _ _), add_assoc, add_neg_cancel, add_zero]⟩
  mp := by
    rintro P Q X Y B B' f φ h _ ⟨x, rfl⟩
    exact ⟨(UB A).mp f φ h x, rfl⟩

/-- the bar construction -/
noncomputable abbrev Br : BF := Qt (Pw (UB A)) (cst A)

theorem Br.ses : BSes (Pw.i (UB A)) (Qt.p (cst A)) :=
  Qt.ses _ _ (fun P _ X B x h => congrFun h (Classical.arbitrary P))
    (fun P X B x => ⟨x, rfl⟩) fun P _ X B x hx => hx

theorem Br.spec : Spec (Br A) := (UB.spec A).right (Br.ses A) (UB.conn A) (Pw.con _)

theorem Br.conn : Conn (Br A) := Conn.right (Br.ses A) (Pw.con _)

end OMA.Mo

end MoC2

section MoC3

namespace OMA.Mo

open unitInterval Topology Filter MeasureTheory

section alg
variable {X Y : Type}

/-- base of the smash square -/
def smB (B : Set X) : Set (X × X) := {p | p.1 ∈ B ∨ p.2 ∈ B}

noncomputable def sw : (X × X →₀ ℤ) →+ (X × X →₀ ℤ) := Finsupp.mapDomain.addMonoidHom Prod.swap

theorem sw_apply (a : X × X →₀ ℤ) (s t : X) : sw a (s, t) = a (t, s) :=
  Finsupp.mapDomain_apply Prod.swap_injective a (t, s)

theorem sw_single (s t : X) (a : ℤ) :
    sw (Finsupp.single (s, t) a) = Finsupp.single (t, s) a := Finsupp.mapDomain_single

theorem sw_sw (a : X × X →₀ ℤ) : sw (sw a) = a := Finsupp.ext fun ⟨s, t⟩ => by
  rw [sw_apply, sw_apply]

open TensorProduct in
noncomputable def tn (x y : X →₀ ℤ) : X × X →₀ ℤ := finsuppTensorFinsupp' ℤ X X (x ⊗ₜ y)

theorem tn_apply (x y : X →₀ ℤ) (s t : X) : tn x y (s, t) = x s * y t :=
  finsuppTensorFinsupp'_apply_apply ℤ X X x y s t

theorem tn_add_left (x x' y : X →₀ ℤ) : tn (x + x') y = tn x y + tn x' y :=
  Finsupp.ext fun ⟨s, t⟩ => by simp [tn_apply, add_mul]

theorem tn_add_right (x y y' : X →₀ ℤ) : tn x (y + y') = tn x y + tn x y' :=
  Finsupp.ext fun ⟨s, t⟩ => by simp [tn_apply, mul_add]

theorem tn_zero_left (y : X →₀ ℤ) : tn 0 y = 0 := Finsupp.ext fun ⟨s, t⟩ => by simp [tn_apply]
theorem tn_zero_right (y : X →₀ ℤ) : tn y 0 = 0 := Finsupp.ext fun ⟨s, t⟩ => by simp [tn_apply]
theorem tn_neg_left (x y : X →₀ ℤ) : tn (-x) y = -tn x y :=
  Finsupp.ext fun ⟨s, t⟩ => by simp [tn_apply]
theorem tn_neg_right (x y : X →₀ ℤ) : tn x (-y) = -tn x y :=
  Finsupp.ext fun ⟨s, t⟩ => by simp [tn_apply]

theorem tn_single (s t : X) (a b : ℤ) :
    tn (Finsupp.single s a) (Finsupp.single t b) = Finsupp.single (s, t) (a * b) := by
  unfold tn
  simp

theorem sw_tn (x y : X →₀ ℤ) : sw (tn x y) = tn y x :=
  Finsupp.ext fun ⟨s, t⟩ => by rw [sw_apply, tn_apply, tn_apply, mul_comm]

noncomputable def dg : (X →₀ ℤ) →+ (X × X →₀ ℤ) :=
  Finsupp.mapDomain.addMonoidHom fun t => (t, t)

theorem dg_single (t : X) (a : ℤ) : dg (Finsupp.single t a) = Finsupp.single (t, t) a :=
  Finsupp.mapDomain_single

theorem dg_inj : Function.Injective fun t : X => (t, t) := fun _ _ h => (Prod.ext_iff.1 h).1

theorem dg_same (x : X →₀ ℤ) (t : X) : dg x (t, t) = x t := Finsupp.mapDomain_apply dg_inj x t

theorem dg_ne (x : X →₀ ℤ) {s t : X} (h : s ≠ t) : dg x (s, t) = 0 :=
  Finsupp.mapDomain_notin_range _ _ (by
    rintro ⟨u, hu⟩
    exact h ((Prod.ext_iff.1 hu).1.symm.trans (Prod.ext_iff.1 hu).2))

theorem sw_dg (x : X →₀ ℤ) : sw (dg x) = dg x := Finsupp.ext fun ⟨s, t⟩ => by
  rw [sw_apply]
  by_cases h : s = t
  · rw [h]
  · rw [dg_ne x h, dg_ne x (Ne.symm h)]

noncomputable def di : (X × X →₀ ℤ) →+ (X →₀ ℤ) :=
  Finsupp.comapDomain.addMonoidHom (dg_inj (X := X))

theorem di_apply (a : X × X →₀ ℤ) (t : X) : di a t = a (t, t) := rfl

open Classical in
/-- the part above the diagonal -/
noncomputable def lo (a : X × X →₀ ℤ) : X × X →₀ ℤ := a.filter fun p => WellOrderingRel p.1 p.2

theorem lo_pos (a : X × X →₀ ℤ) {s t : X} (h : WellOrderingRel s t) : lo a (s, t) = a (s, t) := by
  classical
  exact Finsupp.filter_apply_pos (p := fun p : X × X => WellOrderingRel p.1 p.2) a h

theorem lo_neg (a : X × X →₀ ℤ) {s t : X} (h : ¬ WellOrderingRel s t) : lo a (s, t) = 0 := by
  classical
  exact Finsupp.filter_apply_neg (p := fun p : X × X => WellOrderingRel p.1 p.2) a h

theorem lo_or (a : X × X →₀ ℤ) (p : X × X) : lo a p = a p ∨ lo a p = 0 := by
  obtain ⟨s, t⟩ := p
  by_cases h : WellOrderingRel s t
  · exact Or.inl (lo_pos a h)
  · exact Or.inr (lo_neg a h)

theorem wo_cases (s t : X) : (WellOrderingRel s t ∧ ¬ WellOrderingRel t s ∧ s ≠ t) ∨
    (s = t ∧ ¬ WellOrderingRel t s) ∨ (WellOrderingRel t s ∧ ¬ WellOrderingRel s t ∧ s ≠ t) := by
  have h1 : ∀ s : X, ¬ WellOrderingRel s s := fun s => irrefl_of WellOrderingRel s
  have h2 : ∀ s t : X, WellOrderingRel s t → ¬ WellOrderingRel t s := fun s t => asymm_of WellOrderingRel
  rcases trichotomous_of (WellOrderingRel : X → X → Prop) s t with h | h | h
  · exact Or.inl ⟨h, h2 _ _ h, fun e => h1 t (e ▸ h)⟩
  · exact Or.inr (Or.inl ⟨h, h ▸ h1 _⟩)
  · exact Or.inr (Or.inr ⟨h, h2 _ _ h, fun e => h1 t (e ▸ h)⟩)

theorem sym_dec (a : X × X →₀ ℤ) (h : sw a = a) : a = lo a + sw (lo a) + dg (di a) := by
  refine Finsupp.ext fun ⟨s, t⟩ => ?_
  have e : a (t, s) = a (s, t) := by rw [← sw_apply, h]
  rw [Finsupp.add_apply, Finsupp.add_apply, sw_apply]
  rcases wo_cases s t with ⟨h1, h2, h3⟩ | ⟨rfl, h1⟩ | ⟨h1, h2, h3⟩
  · rw [lo_pos _ h1, lo_neg _ h2, dg_ne _ h3]; simp
  · rw [lo_neg _ h1, dg_same, di_apply]; simp
  · rw [lo_pos _ h1, lo_neg _ h2, dg_ne _ h3, e]; simp

theorem alt_dec (a : X × X →₀ ℤ) (h : a + sw a = 0) : a = lo a - sw (lo a) := by
  refine Finsupp.ext fun ⟨s, t⟩ => ?_
  have e : a (s, t) + a (t, s) = 0 := by
    have := DFunLike.congr_fun h (s, t)
    rwa [Finsupp.add_apply, sw_apply] at this
  rw [Finsupp.sub_apply, sw_apply]
  rcases wo_cases s t with ⟨h1, h2, h3⟩ | ⟨rfl, h1⟩ | ⟨h1, h2, h3⟩
  · rw [lo_pos _ h1, lo_neg _ h2]; simp
  · rw [lo_neg _ h1]; omega
  · rw [lo_pos _ h1, lo_neg _ h2]; omega

/-- push-forward on the square -/
noncomputable def ps (φ : X → Y) (B' : Set Y) : (X × X →₀ ℤ) →+ (Y × Y →₀ ℤ) :=
  push (Prod.map φ φ) (smB B')

theorem ps_sw (φ : X → Y) (B' : Set Y) (a : X × X →₀ ℤ) : ps φ B' (sw a) = sw (ps φ B' a) := by
  refine DFunLike.congr_fun (f := (ps φ B').comp sw) (g := sw.comp (ps φ B'))
    (Finsupp.addHom_ext fun p a => ?_) a
  obtain ⟨s, t⟩ := p
  show push _ _ (sw _) = sw (push _ _ _)
  rw [sw_single]
  by_cases h : Prod.map φ φ (s, t) ∈ smB B'
  · rw [push_single' _ _ _ _ h, push_single' _ _ _ _ (show Prod.map φ φ (t, s) ∈ smB B' from h.symm),
      map_zero]
  · rw [push_single _ _ _ _ h, push_single _ _ _ _ (show Prod.map φ φ (t, s) ∉ smB B' from
      fun h' => h h'.symm)]
    exact (sw_single _ _ _).symm

theorem ps_dg (φ : X → Y) (B' : Set Y) (x : X →₀ ℤ) : ps φ B' (dg x) = dg (push φ B' x) := by
  refine DFunLike.congr_fun (f := (ps φ B').comp dg) (g := dg.comp (push φ B'))
    (Finsupp.addHom_ext fun t a => ?_) x
  show push _ _ (dg _) = dg (push _ _ _)
  rw [dg_single]
  by_cases h : φ t ∈ B'
  · rw [push_single' _ _ _ _ h, push_single' _ _ _ _ (show Prod.map φ φ (t, t) ∈ smB B' from
      Or.inl h), map_zero]
  · rw [push_single _ _ _ _ h, push_single _ _ _ _ (show Prod.map φ φ (t, t) ∉ smB B' from
      fun h' => h (h'.elim id id))]
    exact (dg_single _ _).symm

theorem ps_tn (φ : X → Y) (B' : Set Y) (x y : X →₀ ℤ) :
    ps φ B' (tn x y) = tn (push φ B' x) (push φ B' y) := by
  induction x using Finsupp.induction_linear with
  | zero => rw [tn_zero_left, map_zero, map_zero, tn_zero_left]
  | add x x' h h' => rw [tn_add_left, map_add, map_add, tn_add_left, h, h']
  | single s a =>
    induction y using Finsupp.induction_linear with
    | zero => rw [tn_zero_right, map_zero, map_zero, tn_zero_right]
    | add y y' h h' => rw [tn_add_right, map_add, map_add, tn_add_right, h, h']
    | single t b =>
      rw [tn_single]
      show push _ _ _ = _
      by_cases h1 : φ s ∈ B'
      · rw [push_single' _ _ _ _ h1, push_single' _ _ _ _ (show Prod.map φ φ (s, t) ∈ smB B' from
          Or.inl h1), tn_zero_left]
      · by_cases h2 : φ t ∈ B'
        · rw [push_single' _ _ _ _ h2, push_single' _ _ _ _ (show Prod.map φ φ (s, t) ∈ smB B' from
            Or.inr h2), tn_zero_right]
        · rw [push_single _ _ _ _ h2, push_single _ _ _ _ h1, push_single _ _ _ _
            (show Prod.map φ φ (s, t) ∉ smB B' from fun h => h.elim h1 h2), tn_single]
          rfl

variable {D : Type} [AddCommGroup D]

/-- change of coefficients -/
noncomputable def cf (h : D) : (X →₀ ℤ) →+ (X →₀ D) := Finsupp.mapRange.addMonoidHom (zmultiplesHom D h)

theorem cf_apply (h : D) (x : X →₀ ℤ) (t : X) : cf h x t = x t • h := by
  show (zmultiplesHom D h) (x t) = _
  simp

theorem cf_single (h : D) (t : X) (a : ℤ) :
    cf h (Finsupp.single t a) = Finsupp.single t (a • h) := by
  classical
  refine Finsupp.ext fun u => ?_
  rw [cf_apply, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs
  · rfl
  · rw [zero_smul]

theorem cf_push (h : D) (φ : X → Y) (B' : Set Y) (x : X →₀ ℤ) :
    cf h (push φ B' x) = push φ B' (cf h x) := by
  refine DFunLike.congr_fun (f := (cf h).comp (push φ B')) (g := (push φ B').comp (cf h))
    (Finsupp.addHom_ext fun t a => ?_) x
  show cf h (push _ _ _) = push _ _ (cf h _)
  rw [cf_single]
  by_cases h : φ t ∈ B'
  · rw [push_single' _ _ _ _ h, push_single' _ _ _ _ h, map_zero]
  · rw [push_single _ _ _ _ h, push_single _ _ _ _ h, cf_single]

/-- half of the diagonal -/
noncomputable def th (h : D) : (X × X →₀ ℤ) →+ (X →₀ D) := (cf h).comp di

theorem th_apply (h : D) (a : X × X →₀ ℤ) (t : X) : th h a t = a (t, t) • h := cf_apply h _ t

theorem th_sw (h : D) (a : X × X →₀ ℤ) : th h (sw a) = th h a := Finsupp.ext fun t => by
  rw [th_apply, th_apply, sw_apply]

theorem th_dg (h : D) (x : X →₀ ℤ) : th h (dg x) = cf h x := Finsupp.ext fun t => by
  rw [th_apply, dg_same, cf_apply]

theorem th_two {h : D} (hh : h + h = 0) (a : X × X →₀ ℤ) : th h a + th h a = 0 :=
  Finsupp.ext fun t => by
    rw [Finsupp.add_apply, th_apply, ← smul_add, hh, smul_zero]; rfl

theorem th_push {h : D} (hh : h + h = 0) (φ : X → Y) (B' : Set Y) (a : X × X →₀ ℤ)
    (ha : sw a = a) : push φ B' (th h a) = th h (ps φ B' a) := by
  conv_lhs => rw [sym_dec a ha]
  conv_rhs => rw [sym_dec a ha]
  have e1 : ∀ b : X × X →₀ ℤ, th h (b + sw b + dg (di a)) = cf h (di a) := fun b => by
    rw [map_add, map_add, th_sw, th_two hh, zero_add, th_dg]
  have e2 : ∀ b : Y × Y →₀ ℤ, th h (b + sw b + dg (push φ B' (di a))) = cf h (push φ B' (di a)) :=
    fun b => by rw [map_add, map_add, th_sw, th_two hh, zero_add, th_dg]
  have e3 : ps φ B' (lo a + sw (lo a) + dg (di a)) =
      ps φ B' (lo a) + sw (ps φ B' (lo a)) + dg (push φ B' (di a)) := by
    rw [map_add, map_add, ps_sw, ps_dg]
  rw [e1, e3, e2, cf_push]

/-- the Heisenberg group -/
structure He (X : Type) where
  x : X →₀ ℤ
  a : X × X →₀ ℤ

theorem He.ext {X : Type} {n m : He X} (h : n.x = m.x) (h' : n.a = m.a) : n = m := by
  cases n
  cases m
  cases h
  cases h'
  rfl

noncomputable instance : Add (He X) := ⟨fun n m => ⟨n.x + m.x, n.a + m.a + tn n.x m.x⟩⟩
noncomputable instance : Zero (He X) := ⟨⟨0, 0⟩⟩
noncomputable instance : Neg (He X) := ⟨fun n => ⟨-n.x, -n.a + tn n.x n.x⟩⟩

theorem He.add_x (n m : He X) : (n + m).x = n.x + m.x := rfl
theorem He.add_a (n m : He X) : (n + m).a = n.a + m.a + tn n.x m.x := rfl
theorem He.zero_x : (0 : He X).x = 0 := rfl
theorem He.zero_a : (0 : He X).a = 0 := rfl
theorem He.neg_x (n : He X) : (-n).x = -n.x := rfl
theorem He.neg_a (n : He X) : (-n).a = -n.a + tn n.x n.x := rfl

noncomputable instance : AddGroup (He X) :=
  AddGroup.ofLeftAxioms
    (fun a b c => He.ext (add_assoc _ _ _) (by
      simp only [He.add_a, He.add_x, tn_add_left, tn_add_right]; abel))
    (fun a => He.ext (zero_add _) (by
      simp only [He.add_a, He.zero_a, He.zero_x, tn_zero_left]; abel))
    (fun a => He.ext (neg_add_cancel _) (by
      simp only [He.add_a, He.neg_a, He.neg_x, He.zero_a, tn_neg_left]; abel))

/-- the free nilpotent group -/
noncomputable def Nn (X : Type) (B : Set X) : AddSubgroup (He X) where
  carrier := {n | n.x ∈ Fr ℤ X B ∧ n.a ∈ Fr ℤ (X × X) (smB B) ∧ n.a + sw n.a = tn n.x n.x - dg n.x}
  zero_mem' := ⟨zero_mem _, zero_mem _, by simp [He.zero_a, He.zero_x, tn_zero_left]⟩
  add_mem' := by
    rintro n m ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩
    refine ⟨add_mem h1 k1, add_mem (add_mem h2 k2) ?_, ?_⟩
    · rintro ⟨s, t⟩ (h | h)
      · rw [tn_apply, h1 s h, zero_mul]
      · rw [tn_apply, k1 t h, mul_zero]
    · rw [He.add_a, He.add_x, map_add, map_add, sw_tn, map_add, tn_add_left, tn_add_right,
        tn_add_right]
      have : n.a + m.a + tn n.x m.x + (sw n.a + sw m.a + tn m.x n.x) =
        (n.a + sw n.a) + (m.a + sw m.a) + (tn n.x m.x + tn m.x n.x) := by abel
      rw [this, h3, k3]; abel
  neg_mem' := by
    rintro n ⟨h1, h2, h3⟩
    refine ⟨neg_mem h1, add_mem (neg_mem h2) ?_, ?_⟩
    · rintro ⟨s, t⟩ (h | h)
      · rw [tn_apply, h1 s h, zero_mul]
      · rw [tn_apply, h1 t h, mul_zero]
    · rw [He.neg_a, He.neg_x, map_add, map_neg, sw_tn, map_neg, tn_neg_left, tn_neg_right, neg_neg]
      have : -n.a + tn n.x n.x + (-sw n.a + tn n.x n.x) =
        -(n.a + sw n.a) + (tn n.x n.x + tn n.x n.x) := by abel
      rw [this, h3]; abel

noncomputable def heP (φ : X → Y) (B' : Set Y) : He X →+ He Y where
  toFun n := ⟨push φ B' n.x, ps φ B' n.a⟩
  map_zero' := He.ext (map_zero _) (map_zero _)
  map_add' n m := He.ext (map_add _ _ _) (by
    show ps φ B' (n.a + m.a + tn n.x m.x) = ps φ B' n.a + ps φ B' m.a + tn _ _
    rw [map_add, map_add, ps_tn])

theorem heP_mem (φ : X → Y) (B' : Set Y) (n : He X) {B : Set X} (hn : n ∈ Nn X B) :
    heP φ B' n ∈ Nn Y B' := by
  refine ⟨fun t ht => push_mem _ _ _ ht, fun t ht => push_mem _ _ _ ht, ?_⟩
  show ps φ B' n.a + sw (ps φ B' n.a) = tn (push φ B' n.x) (push φ B' n.x) - dg (push φ B' n.x)
  rw [← ps_sw, ← map_add, hn.2.2, map_sub, ps_tn, ps_dg]

theorem Nn.surj (B : Set X) (x : X →₀ ℤ) (hx : x ∈ Fr ℤ X B) : ∃ a, (⟨x, a⟩ : He X) ∈ Nn X B := by
  have hd : ∀ z : ℤ, 2 * (z * (z - 1) / 2) = z * z - z := fun z => by
    rw [Int.mul_ediv_cancel' (Int.even_mul_pred_self z).two_dvd]; ring
  let z : X →₀ ℤ := x.mapRange (fun z => z * (z - 1) / 2) (by norm_num)
  have hz : ∀ t, z t = x t * (x t - 1) / 2 := fun t => Finsupp.mapRange_apply ..
  refine ⟨lo (tn x x) + dg z, hx, add_mem ?_ ?_, Finsupp.ext ?_⟩
  · intro p hp
    have h0 : tn x x p = 0 := by
      obtain ⟨s, t⟩ := p
      rcases hp with h | h
      · rw [tn_apply, hx s h, zero_mul]
      · rw [tn_apply, hx t h, mul_zero]
    rcases lo_or (tn x x) p with h | h
    · rw [h, h0]
    · exact h
  · rintro ⟨s, t⟩ hp
    by_cases h : s = t
    · subst h
      rw [dg_same, hz, hx s (hp.elim id id)]; simp
    · exact dg_ne _ h
  · rintro ⟨s, t⟩
    show (lo (tn x x) + dg z + sw (lo (tn x x) + dg z)) (s, t) = (tn x x - dg x) (s, t)
    rw [map_add, sw_dg]
    simp only [Finsupp.add_apply, Finsupp.sub_apply, sw_apply]
    rcases wo_cases s t with ⟨h1, h2, h3⟩ | ⟨rfl, h1⟩ | ⟨h1, h2, h3⟩
    · rw [lo_pos _ h1, lo_neg _ h2, dg_ne _ h3, dg_ne _ h3]; simp
    · rw [lo_neg _ h1, dg_same, dg_same, tn_apply, hz, ← hd]; ring
    · rw [lo_pos _ h1, lo_neg _ h2, dg_ne _ h3, dg_ne _ h3, tn_apply, tn_apply]; ring

end alg

end OMA.Mo

end MoC3

section MoC4

namespace OMA.Mo

open unitInterval Topology Filter MeasureTheory

theorem smB_map {X Y : Type} {B : Set X} {B' : Set Y} {φ : X → Y} (h : ∀ t ∈ B, φ t ∈ B') :
    ∀ t ∈ smB B, Prod.map φ φ t ∈ smB B' := fun t ht => ht.elim (fun k => Or.inl (h _ k))
      fun k => Or.inr (h _ k)

/-- the smash square of the free functor -/
noncomputable abbrev SS : BF where
  obj _ X B := Fr ℤ (X × X) (smB B)
  grp _ _ _ := inferInstance
  mp {P Q X Y B B'} f φ h := ((ps φ B').comp (Fr ℤ (X × X) (smB B)).subtype).codRestrict _
    fun x t ht => push_mem _ _ _ ht
  mp_id {P X B} _ x := Subtype.ext (by
    show push (Prod.map id id) (smB B) x.1 = x.1
    rw [Prod.map_id]; exact push_id _ _ x.2)
  mp_comp f g φ ψ h h' x := Subtype.ext (push_comp _ _ _ _ (smB_map h') _)
  mp_zero {P Q X Y B B'} f φ _ h x := Subtype.ext
    (push_base (Prod.map φ φ) (smB B') (fun t => Or.inl (h t.1)) _)

theorem SS.mp_v {P Q X Y : Type} {B : Set X} {B' : Set Y} (f : P → Q) (φ : X → Y)
    (h : ∀ t ∈ B, φ t ∈ B') (x : SS.obj Q X B) : (SS.mp f φ h x).1 = ps φ B' x.1 := rfl

/-- the nilpotent functor -/
noncomputable abbrev NN : BF where
  obj _ X B := Nn X B
  grp _ _ _ := inferInstance
  mp {P Q X Y B B'} f φ h := ((heP φ B').comp (Nn X B).subtype).codRestrict _
    fun x => heP_mem _ _ _ x.2
  mp_id {P X B} _ x := Subtype.ext (He.ext (push_id _ _ x.2.1) (by
    show push (Prod.map id id) (smB B) x.1.a = x.1.a
    rw [Prod.map_id]; exact push_id _ _ x.2.2.1))
  mp_comp f g φ ψ h h' x := Subtype.ext (He.ext (push_comp _ _ _ _ h' _)
    (push_comp _ _ _ _ (smB_map h') _))
  mp_zero {P Q X Y B B'} f φ _ h x := Subtype.ext (He.ext (push_base _ _ h _)
    (push_base (Prod.map φ φ) (smB B') (fun t => Or.inl (h t.1)) _))

theorem NN.mp_x {P Q X Y : Type} {B : Set X} {B' : Set Y} (f : P → Q) (φ : X → Y)
    (h : ∀ t ∈ B, φ t ∈ B') (x : NN.obj Q X B) : (NN.mp f φ h x).1.x = push φ B' x.1.x := rfl

theorem NN.mp_a {P Q X Y : Type} {B : Set X} {B' : Set Y} (f : P → Q) (φ : X → Y)
    (h : ∀ t ∈ B, φ t ∈ B') (x : NN.obj Q X B) : (NN.mp f φ h x).1.a = ps φ B' x.1.a := rfl

/-- symmetric elements -/
noncomputable def SyF : SB SS where
  c P X B :=
    { carrier := {a | sw a.1 = a.1}
      zero_mem' := map_zero sw
      add_mem' := fun {a b} ha hb => (map_add sw _ _).trans (congrArg₂ _ ha hb)
      neg_mem' := fun {a} ha => (map_neg sw _).trans (congrArg _ ha) }
  nor P X B := ⟨by
    intro z hz g
    have e : g + z = z + g := Subtype.ext (add_comm _ _)
    rw [e, add_neg_cancel_right]
    exact hz⟩
  mp {P Q X Y B B'} f φ h x hx := by
    show sw (ps φ B' x.1) = ps φ B' x.1
    rw [← ps_sw]
    exact congrArg _ hx

section Y
variable (D : Type) [AddCommGroup D]

noncomputable abbrev VV : BF := Pr SS (UB D)
noncomputable abbrev WW : BF := Pr NN (Pw (VV D))

theorem He.central {X : Type} (z g : He X) (h : z.x = 0) : g + z = z + g :=
  He.ext (by rw [He.add_x, He.add_x, add_comm]) (by
    rw [He.add_a, He.add_a, h, tn_zero_left, tn_zero_right, add_comm g.a])

variable {D} (h : D)

theorem th_mem {X : Type} {B : Set X} {a : X × X →₀ ℤ} (ha : a ∈ Fr ℤ (X × X) (smB B)) :
    th h a ∈ Fr D X B := fun t ht => by rw [th_apply, ha _ (Or.inl ht), zero_smul]

/-- the subgroup defining Y, elementwise -/
def InZ {P X : Type} (B : Set X) (z : He X × (P → (X × X →₀ ℤ) × (X →₀ D))) : Prop :=
  z.1.x = 0 ∧ ∃ m ∈ Fr ℤ (X × X) (smB B), ∃ d ∈ Fr D X B, z.1.a = m - sw m ∧
    ∀ p, sw ((z.2 p).1 + m) = (z.2 p).1 + m ∧ (z.2 p).2 = d - th h ((z.2 p).1 + m)

theorem InZ.zero {P X : Type} (B : Set X) : InZ (P := P) h B 0 :=
  ⟨rfl, 0, zero_mem _, 0, zero_mem _, by simp [He.zero_a], fun p => by simp⟩

theorem InZ.add {P X : Type} {B : Set X} {z w : He X × (P → (X × X →₀ ℤ) × (X →₀ D))}
    (hz : InZ h B z) (hw : InZ h B w) : InZ h B (z + w) := by
  obtain ⟨z1, m, hm, d, hd, z2, z3⟩ := hz
  obtain ⟨w1, m', hm', d', hd', w2, w3⟩ := hw
  refine ⟨?_, m + m', add_mem hm hm', d + d', add_mem hd hd', ?_, fun p => ?_⟩
  · show z.1.x + w.1.x = 0
    rw [z1, w1, add_zero]
  · show z.1.a + w.1.a + tn z.1.x w.1.x = _
    rw [z1, tn_zero_left, z2, w2, map_add]; abel
  · obtain ⟨a1, a2⟩ := z3 p
    obtain ⟨b1, b2⟩ := w3 p
    have e : ((z + w).2 p).1 + (m + m') = ((z.2 p).1 + m) + ((w.2 p).1 + m') := by
      show (z.2 p).1 + (w.2 p).1 + (m + m') = _
      abel
    rw [e, map_add sw, a1, b1, map_add]
    refine ⟨rfl, ?_⟩
    show (z.2 p).2 + (w.2 p).2 = _
    rw [a2, b2]; abel

theorem InZ.neg {P X : Type} {B : Set X} {z : He X × (P → (X × X →₀ ℤ) × (X →₀ D))}
    (hz : InZ h B z) : InZ h B (-z) := by
  obtain ⟨z1, m, hm, d, hd, z2, z3⟩ := hz
  refine ⟨?_, -m, neg_mem hm, -d, neg_mem hd, ?_, fun p => ?_⟩
  · show -z.1.x = 0
    rw [z1, neg_zero]
  · show -z.1.a + tn z.1.x z.1.x = _
    rw [z1, tn_zero_left, z2, map_neg]; abel
  · obtain ⟨a1, a2⟩ := z3 p
    have e : ((-z).2 p).1 + -m = -((z.2 p).1 + m) := by
      show -(z.2 p).1 + -m = _
      abel
    rw [e, map_neg sw, a1, map_neg]
    refine ⟨rfl, ?_⟩
    show -(z.2 p).2 = _
    rw [a2]; abel

/-- forgetting the conditions -/
def fgt {P X : Type} {B : Set X} (z : (WW D).obj P X B) :
    He X × (P → (X × X →₀ ℤ) × (X →₀ D)) := (z.1.1, fun p => ((z.2 p).1.1, (z.2 p).2.1))

variable (hh : h + h = 0)

/-- the subgroup defining Y -/
noncomputable def ZW : SB (WW D) where
  c P X B :=
    { carrier := {z | InZ h B (fgt z)}
      zero_mem' := InZ.zero h B
      add_mem' := fun {a b} ha hb => InZ.add h ha hb
      neg_mem' := fun {a} ha => InZ.neg h ha }
  nor P X B := ⟨by
    intro z hz g
    have e : g + z = z + g := by
      refine Prod.ext (Subtype.ext (He.central _ _ hz.1)) (funext fun p => Prod.ext ?_ ?_)
      · exact Subtype.ext (add_comm _ _)
      · exact Subtype.ext (add_comm _ _)
    rw [e, add_neg_cancel_right]
    exact hz⟩
  mp {P Q X Y B B'} f φ hφ z hz := by
    obtain ⟨z1, m, hm, d, hd, z2, z3⟩ := hz
    refine ⟨?_, ps φ B' m, fun t ht => push_mem _ _ _ ht, push φ B' d,
      fun t ht => push_mem _ _ _ ht, ?_, fun p => ?_⟩
    · show push φ B' (fgt z).1.x = 0
      rw [z1, map_zero]
    · show ps φ B' (fgt z).1.a = _
      rw [z2, map_sub, ps_sw]
    · obtain ⟨a1, a2⟩ := z3 (f p)
      have e : ps φ B' ((fgt z).2 (f p)).1 + ps φ B' m = ps φ B' (((fgt z).2 (f p)).1 + m) :=
        (map_add _ _ _).symm
      show sw (ps φ B' ((fgt z).2 (f p)).1 + ps φ B' m) = ps φ B' ((fgt z).2 (f p)).1 + ps φ B' m ∧
        push φ B' ((fgt z).2 (f p)).2 = push φ B' d - th h (ps φ B' ((fgt z).2 (f p)).1 + ps φ B' m)
      rw [e, ← ps_sw, a1, a2, map_sub, th_push hh _ _ _ a1]
      exact ⟨rfl, rfl⟩

/-- the functor Y -/
noncomputable abbrev YY : BF := Qt (WW D) (ZW h hh)

/-- the subgroup defining the kernel of Y -> U -/
noncomputable def ZV : SB (Pw (VV D)) where
  c P X B :=
    { carrier := {e | ∃ d ∈ Fr D X B, ∀ p, sw (e p).1.1 = (e p).1.1 ∧
        (e p).2.1 = d - th h (e p).1.1}
      zero_mem' := ⟨0, zero_mem _, fun p => ⟨map_zero _, by
        show (0 : X →₀ D) = 0 - th h 0
        rw [map_zero, sub_zero]⟩⟩
      add_mem' := by
        rintro a b ⟨d, hd, h1⟩ ⟨d', hd', h2⟩
        refine ⟨d + d', add_mem hd hd', fun p => ⟨?_, ?_⟩⟩
        · show sw ((a p).1.1 + (b p).1.1) = _
          rw [map_add, (h1 p).1, (h2 p).1]; rfl
        · show (a p).2.1 + (b p).2.1 = d + d' - th h ((a p).1.1 + (b p).1.1)
          rw [(h1 p).2, (h2 p).2, map_add]; abel
      neg_mem' := by
        rintro a ⟨d, hd, h1⟩
        refine ⟨-d, neg_mem hd, fun p => ⟨?_, ?_⟩⟩
        · show sw (-(a p).1.1) = _
          rw [map_neg, (h1 p).1]; rfl
        · show -(a p).2.1 = -d - th h (-(a p).1.1)
          rw [(h1 p).2, map_neg]; abel }
  nor P X B := ⟨by
    intro z hz g
    have e : g + z = z + g := funext fun p => Prod.ext (Subtype.ext (add_comm _ _))
      (Subtype.ext (add_comm _ _))
    rw [e, add_neg_cancel_right]
    exact hz⟩
  mp {P Q X Y B B'} f φ hφ z hz := by
    obtain ⟨d, hd, h1⟩ := hz
    refine ⟨push φ B' d, fun t ht => push_mem _ _ _ ht, fun p => ⟨?_, ?_⟩⟩
    · show sw (ps φ B' (z (f p)).1.1) = ps φ B' (z (f p)).1.1
      rw [← ps_sw, (h1 (f p)).1]
    · show push φ B' (z (f p)).2.1 = push φ B' d - th h (ps φ B' (z (f p)).1.1)
      rw [(h1 (f p)).2, map_sub, th_push hh _ _ _ (h1 (f p)).1]

/-- the kernel of Y -> U -/
noncomputable abbrev KY : BF := Qt (Pw (VV D)) (ZV h hh)

noncomputable abbrev KY.i : BH (KY h hh) (YY h hh) :=
  Qt.mp (Pr.r NN (Pw (VV D))) fun P X B e he => by
    obtain ⟨d, hd, h1⟩ := he
    refine ⟨rfl, 0, zero_mem _, d, hd, by simp [fgt, He.zero_a], fun p => ?_⟩
    rw [add_zero]
    exact h1 p

/-- maps out of a quotient -/
noncomputable abbrev Qt.lf {F F' : BF} {N : SB F} (α : BH F F')
    (h : ∀ P X B, ∀ x ∈ N.c P X B, α.app P X B x = 0) : BH (Qt F N) F' where
  app P X B := QuotientAddGroup.lift (N.c P X B) (α.app P X B) fun x hx => h P X B x hx
  nat f φ h x := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact α.nat _ _ _ x

variable (D) in
noncomputable abbrev WW.pU : BH (WW D) (UB ℤ) where
  app P X B :=
    { toFun := fun z => ⟨z.1.1.x, z.1.2.1⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  nat f φ h x := rfl

noncomputable abbrev YY.pU : BH (YY h hh) (UB ℤ) :=
  Qt.lf (WW.pU D) fun P X B z hz => Subtype.ext hz.1

theorem InZ.ex {P X : Type} {B : Set X} (n : He X) (hn : n ∈ Nn X B) (h1 : n.x = 0)
    (e : P → (X × X →₀ ℤ) × (X →₀ D)) :
    lo n.a ∈ Fr ℤ (X × X) (smB B) ∧ InZ h B (-(0, fun p => (lo n.a, 0) + e p) + (n, e)) := by
  have h2 := hn.2.2
  rw [h1, tn_zero_left, map_zero, sub_zero] at h2
  have h3 := alt_dec _ h2
  have h4 : lo n.a ∈ Fr ℤ (X × X) (smB B) := fun p hp =>
    (lo_or n.a p).elim (fun k => k.trans (hn.2.1 p hp)) id
  refine ⟨h4, ?_, lo n.a, h4, 0, zero_mem _, ?_, fun p => ?_⟩
  · show -(0 : X →₀ ℤ) + n.x = 0
    rw [h1]; simp
  · show -(0 : X × X →₀ ℤ) + tn 0 0 + n.a + tn (-0) n.x = _
    rw [tn_zero_left, h1, tn_zero_right, ← h3]; simp
  · have e1 : -(lo n.a + (e p).1) + (e p).1 + lo n.a = 0 := by abel
    show sw (-(lo n.a + (e p).1) + (e p).1 + lo n.a) = -(lo n.a + (e p).1) + (e p).1 + lo n.a ∧
      -(0 + (e p).2) + (e p).2 = 0 - th h (-(lo n.a + (e p).1) + (e p).1 + lo n.a)
    rw [e1, map_zero, map_zero]
    exact ⟨rfl, by abel⟩
theorem YY.ses : BSes (KY.i h hh) (YY.pU h hh) where
  hi P _ X B x hx := by
    obtain ⟨e, rfl⟩ := QuotientAddGroup.mk_surjective x
    haveI := (ZW h hh).nor P X B
    have h1 : InZ h B (fgt (D := D) (P := P) (B := B) (0, e)) :=
      (QuotientAddGroup.eq_zero_iff _).1 hx
    obtain ⟨-, m, hm, d, hd, z2, z3⟩ := h1
    have h2 : sw m = m := (sub_eq_zero.1 z2.symm).symm
    refine (QuotientAddGroup.eq_zero_iff _).2 ⟨d - th h m, sub_mem hd (th_mem h hm), fun p => ?_⟩
    obtain ⟨a1, a2⟩ := z3 p
    rw [map_add, h2] at a1
    refine ⟨add_right_cancel a1, a2.trans ?_⟩
    rw [map_add]
    show d - (th h (e p).1.1 + th h m) = _
    abel
  hpi P X B x := by
    obtain ⟨e, rfl⟩ := QuotientAddGroup.mk_surjective x
    rfl
  hex P _ X B x hx := by
    haveI := (ZW h hh).nor P X B
    obtain ⟨⟨n, e⟩, rfl⟩ := QuotientAddGroup.mk_surjective x
    have h1 : n.1.x = 0 := congrArg Subtype.val hx
    obtain ⟨h4, h5⟩ := InZ.ex h n.1 n.2 h1 fun p => ((e p).1.1, (e p).2.1)
    refine ⟨QuotientAddGroup.mk (fun p => (⟨lo n.1.a, h4⟩, 0) + e p), ?_⟩
    exact QuotientAddGroup.eq.2 h5
  hp P X B y := by
    obtain ⟨a, ha⟩ := Nn.surj B y.1 y.2
    exact ⟨QuotientAddGroup.mk (⟨_, ha⟩, 0), rfl⟩

/-- the group ZV as a product -/
noncomputable abbrev ZP : BF := Pr (Pw (Sb SyF)) (UB D)

noncomputable def ZP.j : BH (ZP (D := D)) (Pw (VV D)) where
  app P X B :=
    { toFun := fun z p => ((z.1 p).1, ⟨z.2.1 - th h (z.1 p).1.1, sub_mem z.2.2 (th_mem h (z.1 p).1.2)⟩)
      map_zero' := funext fun p => Prod.ext rfl (Subtype.ext (by
        show (0 : X →₀ D) - th h 0 = 0
        rw [map_zero, sub_zero]))
      map_add' := fun z w => funext fun p => Prod.ext rfl (Subtype.ext (by
        show z.2.1 + w.2.1 - th h ((z.1 p).1.1 + (w.1 p).1.1) =
          z.2.1 - th h (z.1 p).1.1 + (w.2.1 - th h (w.1 p).1.1)
        rw [map_add]; abel)) }
  nat {P Q X Y B B'} f φ hφ z := funext fun p => Prod.ext rfl (Subtype.ext (by
    show push φ B' z.2.1 - th h (ps φ B' (z.1 (f p)).1.1) = push φ B' (z.2.1 - th h (z.1 (f p)).1.1)
    rw [map_sub, th_push hh _ _ _ (z.1 (f p)).2]))

theorem KY.ses : BSes (ZP.j h hh) (Qt.p (ZV h hh)) := by
  refine Qt.ses _ _ ?_ ?_ ?_
  · intro P _ X B z hz
    have h1 : ∀ p, z.1 p = 0 := fun p => Subtype.ext (congrArg Prod.fst (congrFun hz p))
    refine Prod.ext (funext h1) (Subtype.ext ?_)
    have h2 : z.2.1 - th h (z.1 (Classical.arbitrary P)).1.1 = 0 :=
      congrArg Subtype.val (congrArg Prod.snd (congrFun hz (Classical.arbitrary P)))
    rw [h1] at h2
    have h3 : th h (0 : X × X →₀ ℤ) = 0 := map_zero _
    have h4 : z.2.1 - th h (0 : X × X →₀ ℤ) = 0 := h2
    rwa [h3, sub_zero] at h4
  · intro P X B z
    exact ⟨z.2.1, z.2.2, fun p => ⟨(z.1 p).2, rfl⟩⟩
  · rintro P _ X B e ⟨d, hd, h1⟩
    exact ⟨(fun p => ⟨(e p).1, (h1 p).1⟩, ⟨d, hd⟩),
      funext fun p => Prod.ext rfl (Subtype.ext (h1 p).2.symm)⟩

theorem ZP.spec : Spec (ZP (D := D)) :=
  Spec.mid (Pr.ses _ _) (Pw.con _).spec (UB.spec D)

theorem KY.spec : Spec (KY h hh) :=
  ZP.spec.right (KY.ses h hh) (Pr.conn (Pw.con _).conn (UB.conn D)) (Pw.con _)

theorem YY.spec : Spec (YY h hh) := Spec.mid (YY.ses h hh) (KY.spec h hh) (UB.spec ℤ)

/-- the change of coefficients on the bar construction -/
noncomputable def Br.c2 : BH (Br ℤ) (Br D) :=
  Qt.mp (F := Pw (UB ℤ)) (F' := Pw (UB D))
    { app := fun P X B =>
        { toFun := fun w p => ⟨cf h (w p).1, fun t ht => by rw [cf_apply, (w p).2 t ht, zero_smul]⟩
          map_zero' := funext fun p => Subtype.ext (map_zero (cf h))
          map_add' := fun w w' => funext fun p => Subtype.ext (map_add (cf h) _ _) }
      nat := fun f φ hφ w => funext fun p => Subtype.ext (cf_push h φ _ _) } (by
    rintro P X B _ ⟨u, rfl⟩
    exact ⟨⟨cf h u.1, fun t ht => by rw [cf_apply, u.2 t ht, zero_smul]⟩, rfl⟩)

/-- the inclusion of functions -/
noncomputable abbrev Br.k0 : BH (Pw (UB D)) (Pw (VV D)) where
  app P X B :=
    { toFun := fun w p => (0, w p)
      map_zero' := rfl
      map_add' := fun w w' => funext fun p => Prod.ext (add_zero _).symm rfl }
  nat f φ hφ w := funext fun p => Prod.ext (map_zero (SS.mp f φ hφ)).symm rfl

/-- the inclusion of the bar construction -/
noncomputable def Br.k : BH (Br D) (KY h hh) :=
  Qt.mp (Br.k0 (D := D)) (by
    rintro P X B _ ⟨u, rfl⟩
    refine ⟨u.1, u.2, fun p => ⟨map_zero sw, ?_⟩⟩
    show u.1 = u.1 - th h 0
    rw [map_zero, sub_zero])

end Y

end OMA.Mo

end MoC4

section MoC5

namespace OMA.Mo

open unitInterval Topology Filter MeasureTheory
open OMA.S_mo_331828 (postLoop induced OmegaSpectrum SpectrumMap)

section tr
variable {G G' : Type} [AddGroup G] [PseudoMetricSpace G] [BI G] [AddGroup G']
  [PseudoMetricSpace G'] [BI G'] {φ : G →+ G'} {hφ : Continuous φ}

theorem WE.inj (h : WE φ hφ) {n : ℕ} {x : G} (p q : C(Fin n → I, G))
    (hp : ∀ z ∈ Cube.boundary (Fin n), p z = x) (hq : ∀ z ∈ Cube.boundary (Fin n), q z = x)
    (H : ContinuousMap.HomotopicRel ((⟨φ, hφ⟩ : C(G, G')).comp p) ((⟨φ, hφ⟩ : C(G, G')).comp q)
      (Cube.boundary (Fin n))) : p.HomotopicRel q (Cube.boundary (Fin n)) := by
  obtain ⟨F⟩ := H
  let u : Cp (Fin n → I) (Cube.boundary (Fin n)) G := ⟨⟨fun z => -p z + q z, by fun_prop⟩,
    fun z hz => by
      show -p z + q z = 0
      rw [hp z hz, hq z hz, neg_add_cancel]⟩
  have h1 : J0 (Cm φ hφ u) := by
    refine ⟨cur ⟨fun r : I × (Fin n → I) => -φ (p r.2) + F r, by
      have := hφ.comp (p.continuous.comp (continuous_snd (X := I)))
      exact (continuous_neg.comp this).add F.continuous⟩ (fun t z hz => ?_),
      Cp.ext fun z => ?_, Cp.ext fun z => ?_⟩
    · show -φ (p z) + F (t, z) = 0
      have h2 : F (t, z) = φ (p z) := F.prop' t z hz
      rw [h2, neg_add_cancel]
    · show -φ (p z) + F (0, z) = 0
      rw [F.apply_zero]; exact neg_add_cancel _
    · show -φ (p z) + F (1, z) = φ (-p z + q z)
      rw [F.apply_one, map_add, map_neg]; rfl
  obtain ⟨γ, γ0, γ1⟩ := (h n).1 u h1
  refine ⟨⟨⟨⟨fun r => p r.2 + (γ r.1).1 r.2, by
    have := path_joint γ
    exact (p.continuous.comp continuous_snd).add this⟩, fun z => ?_, fun z => ?_⟩, fun t z hz => ?_⟩⟩
  · show p z + (γ 0).1 z = p z
    rw [γ0]; exact add_zero _
  · show p z + (γ 1).1 z = q z
    rw [γ1]; exact add_neg_cancel_left _ _
  · show p z + (γ t).1 z = p z
    rw [(γ t).2 z hz, add_zero]

theorem WE.sur (h : WE φ hφ) {n : ℕ} {x : G} (q : C(Fin n → I, G'))
    (hq : ∀ z ∈ Cube.boundary (Fin n), q z = φ x) :
    ∃ p : C(Fin n → I, G), (∀ z ∈ Cube.boundary (Fin n), p z = x) ∧
      ContinuousMap.HomotopicRel ((⟨φ, hφ⟩ : C(G, G')).comp p) q (Cube.boundary (Fin n)) := by
  let v : Cp (Fin n → I) (Cube.boundary (Fin n)) G' := ⟨⟨fun z => -φ x + q z, by fun_prop⟩,
    fun z hz => by
      show -φ x + q z = 0
      rw [hq z hz, neg_add_cancel]⟩
  obtain ⟨u, γ, γ0, γ1⟩ := (h n).2 v
  refine ⟨⟨fun z => x + u.1 z, by fun_prop⟩, fun z hz => ?_, ⟨⟨⟨⟨fun r =>
    φ (x + u.1 r.2) + (γ r.1).1 r.2, ?_⟩, fun z => ?_, fun z => ?_⟩, fun t z hz => ?_⟩⟩⟩
  · show x + u.1 z = x
    rw [u.2 z hz, add_zero]
  · have := path_joint γ
    exact (hφ.comp (by fun_prop)).add this
  · show φ (x + u.1 z) + (γ 0).1 z = φ (x + u.1 z)
    rw [γ0]; exact add_zero _
  · show φ (x + u.1 z) + (γ 1).1 z = q z
    rw [γ1]
    show φ (x + u.1 z) + (-φ (u.1 z) + (-φ x + q z)) = q z
    rw [map_add]; simp [add_assoc]
  · show φ (x + u.1 z) + (γ t).1 z = φ (x + u.1 z)
    rw [(γ t).2 z hz, add_zero]

/-- loops as paths -/
def toP (u : Om G) : Path (0 : G) 0 := ⟨u.1, u.2 0 (Or.inl rfl), u.2 1 (Or.inr rfl)⟩

def ofP (p : Path (0 : G) 0) : Om G := ⟨p.toContinuousMap, by
  rintro t (rfl | rfl)
  · exact p.source
  · exact p.target⟩

theorem toP_cont : Continuous (toP (G := G)) :=
  continuous_induced_rng.2 continuous_subtype_val

theorem ofP_cont : Continuous (ofP (G := G)) :=
  Continuous.subtype_mk continuous_induced_dom _

end tr

/-- the tower of pairs -/
def Tn (J : Type) : ℕ → PS
  | 0 => Ko J
  | n + 1 => Su (Tn J n)

/-- the structure map with values in paths -/
noncomputable def BF.str (F : BF) (T : PS) :
    C(R (F.gf T), Path (0 : R (F.gf (Su T))) 0) :=
  ⟨fun x => toP (F.sus T x), toP_cont.comp (F.sus_cont T)⟩

theorem BF.str_bij {F : BF} (h : Spec F) (T : PS) (x : R (F.gf T)) (n : ℕ) :
    Function.Bijective (induced (F.str T) x n) := by
  constructor
  · intro a b
    induction a using Quotient.inductionOn with
    | h p =>
    induction b using Quotient.inductionOn with
    | h q =>
    intro hab
    have h1 : ContinuousMap.HomotopicRel ((F.str T).comp p.1) ((F.str T).comp q.1)
      (Cube.boundary (Fin n)) := Quotient.exact hab
    refine Quotient.sound ?_
    exact WE.inj (h T) p.1 q.1 p.2 q.2 (h1.comp_continuousMap ⟨ofP, ofP_cont⟩)
  · intro b
    induction b using Quotient.inductionOn with
    | h q =>
    obtain ⟨p, hp, h1⟩ := WE.sur (h T) (x := x) ((⟨ofP, ofP_cont⟩ : C(_, _)).comp q.1)
      fun z hz => congrArg ofP (q.2 z hz)
    exact ⟨Quotient.mk _ ⟨p, hp⟩, Quotient.sound (h1.comp_continuousMap ⟨toP, toP_cont⟩)⟩

/-- the spectrum of a functor -/
noncomputable def spec (F : BF) (h : Spec F) (J : Type) : OmegaSpectrum where
  space i := TopCat.of (R (F.gf (Tn J (i + 2))))
  compactlyGenerated i := inferInstanceAs (CompactlyGeneratedSpace (R (F.gf (Tn J (i + 2)))))
  base i := (0 : R (F.gf (Tn J (i + 2))))
  structureMap i := F.str (Tn J (i + 2))
  based i := by
    refine Path.ext (funext fun t => ?_)
    show (F.sus (Tn J (i + 2)) 0).1 t = 0
    rw [map_zero]; rfl
  weakEquivalence i x n := BF.str_bij h _ x n

/-- the map of spectra of a natural transformation -/
noncomputable def specM {F F' : BF} (α : BH F F') (h : Spec F) (h' : Spec F') (J : Type) :
    SpectrumMap (spec F h J) (spec F' h' J) where
  level i := (⟨(α.gh (Tn J (i + 2))).rm, (α.gh _).cont⟩ :
    C(R (F.gf (Tn J (i + 2))), R (F'.gf (Tn J (i + 2)))))
  based i := map_zero (α.gh (Tn J (i + 2))).rm
  commutes i x t := congrArg (fun v => v.1 t) (α.sus (Tn J (i + 2)) x)

end OMA.Mo

end MoC5

section MoC6

namespace OMA.Mo

open unitInterval Topology Filter MeasureTheory
open OMA.S_mo_331828 (postLoop induced OmegaSpectrum SpectrumMap)

section curry
variable {G G' : Type} [AddGroup G] [PseudoMetricSpace G] [BI G] [AddGroup G']
  [PseudoMetricSpace G'] [BI G']

/-- maps of cubes to pairs -/
abbrev Cu (n : ℕ) (G : Type) [AddGroup G] [PseudoMetricSpace G] [BI G] :=
  Cp (Fin n → I) (Cube.boundary (Fin n)) G

noncomputable def uc (n : ℕ) : Cu n (Om G) →+ Cu (n + 1) G where
  toFun v := ⟨⟨fun y => (v.1 (Fin.tail y)).1 (y 0),
      (swp v).1.continuous.comp (consH n).symm.continuous⟩, fun y hy => by
    show (v.1 (Fin.tail y)).1 (y 0) = 0
    rw [← Fin.cons_self_tail y, bd_cons] at hy
    rcases hy with h | h | h
    · exact (v.1 (Fin.tail y)).2 _ (Or.inl h)
    · exact (v.1 (Fin.tail y)).2 _ (Or.inr h)
    · rw [v.2 _ h]; rfl⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem uc_v {n : ℕ} (v : Cu n (Om G)) (t z) : (uc n v).1 (Fin.cons t z) = (v.1 z).1 t := by
  show (v.1 (Fin.tail (Fin.cons t z : Fin (n + 1) → I))).1 ((Fin.cons t z : Fin (n + 1) → I) 0) = _
  rw [Fin.tail_cons, Fin.cons_zero]

theorem uc_cont (n : ℕ) : Continuous (uc (G := G) n) := cont_of_le fun v =>
  Cp.nm_le _ (nm_nonneg _) fun y => by
    show nm ((v.1 (Fin.tail y)).1 (y 0)) ≤ _
    exact (Cp.nm_apply (v.1 (Fin.tail y)) _).trans (Cp.nm_apply v _)

noncomputable def cu (n : ℕ) : Cu (n + 1) G →+ Cu n (Om G) where
  toFun u := uswp ⟨⟨fun p : I × (Fin n → I) => u.1 (Fin.cons p.1 p.2),
    u.1.continuous.comp (consH n).continuous⟩, fun p hp => u.2 _ ((bd_cons _ _).2 hp)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem cu_v {n : ℕ} (u : Cu (n + 1) G) (t z) : ((cu n u).1 z).1 t = u.1 (Fin.cons t z) := rfl

theorem cu_cont (n : ℕ) : Continuous (cu (G := G) n) := cont_of_le fun u =>
  Cp.nm_le _ (nm_nonneg _) fun z => Cp.nm_le _ (nm_nonneg _) fun t => Cp.nm_apply u _

theorem cu_uc (n : ℕ) (v : Cu n (Om G)) : cu n (uc n v) = v :=
  Cp.ext fun z => Cp.ext fun t => by rw [cu_v, uc_v]

theorem uc_cu (n : ℕ) (u : Cu (n + 1) G) : uc n (cu n u) = u :=
  ext_cons fun t z => by rw [uc_v, cu_v]

/-- one step of delooping -/
noncomputable def lp (φ : G →+ Om G') (hφ : Continuous φ) (n : ℕ) : Cu n G →+ Cu (n + 1) G' :=
  (uc n).comp (Cm φ hφ)

theorem lp_cont (φ : G →+ Om G') (hφ : Continuous φ) (n : ℕ) : Continuous (lp φ hφ n) :=
  (uc_cont n).comp (Cm_cont φ hφ)

theorem lp_inj {φ : G →+ Om G'} {hφ : Continuous φ} (h : WE φ hφ) {n : ℕ} {u : Cu n G}
    (hu : J0 (lp φ hφ n u)) : J0 u := by
  refine (h n).1 u ?_
  have := hu.map (cu n) (cu_cont n)
  rwa [lp, AddMonoidHom.comp_apply, cu_uc] at this

theorem lp_sur {φ : G →+ Om G'} {hφ : Continuous φ} (h : WE φ hφ) {n : ℕ} (v : Cu (n + 1) G') :
    ∃ u, J0 (-(lp φ hφ n u) + v) := by
  obtain ⟨u, hu⟩ := (h n).2 (cu n v)
  refine ⟨u, ?_⟩
  have := hu.map (uc n) (uc_cont n)
  rwa [map_add, map_neg, uc_cu] at this

theorem lp_nat {K K' : Type} [AddGroup K] [PseudoMetricSpace K] [BI K] [AddGroup K']
    [PseudoMetricSpace K'] [BI K'] {φ : G →+ Om G'} {hφ : Continuous φ} {φ' : K →+ Om K'}
    {hφ' : Continuous φ'} {a : G →+ K} {ha : Continuous a} {b : G' →+ K'} {hb : Continuous b}
    (h : ∀ x t, b ((φ x).1 t) = (φ' (a x)).1 t) (n : ℕ) (u : Cu n G) :
    Cm b hb (lp φ hφ n u) = lp φ' hφ' n (Cm a ha u) :=
  Cp.ext fun y => h _ _

end curry

/-- maps of functors of pairs -/
structure PH (T T' : PS) where
  app : ∀ P, T.X P → T'.X P
  base : ∀ P, ∀ t ∈ T.B P, app P t ∈ T'.B P
  nat : ∀ {P Q : Type} (f : P → Q) (t : T.X Q), app P (T.map f t) = T'.map f (app Q t)

def PH.su {T T' : PS} (e : PH T T') : PH (Su T) (Su T') where
  app P p := (p.1, e.app P p.2)
  base P p h := h.elim Or.inl fun h => h.elim (fun h => Or.inr (Or.inl h))
    fun h => Or.inr (Or.inr (e.base P _ h))
  nat f p := Prod.ext rfl (e.nat f p.2)

def BF.pm (F : BF) {T T' : PS} (e : PH T T') : GH (F.gf T) (F.gf T') where
  app P := F.mp id (e.app P) (e.base P)
  nat f x := F.sq _ _ _ _ (by rfl) (funext fun t => e.nat f t) x

theorem BF.pm_sus (F : BF) {T T' : PS} (e : PH T T') (x : R (F.gf T)) :
    F.sus T' ((F.pm e).rm x) = Cm (F.pm e.su).rm (F.pm e.su).cont (F.sus T x) :=
  Cp.ext fun t => R.ext fun n a => F.sq _ _ _ _ (by rfl) (by rfl) (x.v n a)

theorem BH.pm {F F' : BF} (α : BH F F') {T T' : PS} (e : PH T T') (x : R (F.gf T)) :
    (α.gh T').rm ((F.pm e).rm x) = (F'.pm e).rm ((α.gh T).rm x) :=
  R.ext fun n a => α.nat _ _ _ _

open Classical in
/-- projection to one index -/
noncomputable def eK (J : Type) (j : J) : PH (Ko J) (Ko J) where
  app P o := if o = some j then o else none
  base P o h := by
    show (if o = some j then o else none) = none
    rw [show o = none from h]; simp
  nat f t := rfl

noncomputable def eT (J : Type) (j : J) : ∀ k, PH (Tn J k) (Tn J k)
  | 0 => eK J j
  | k + 1 => (eT J j k).su

section disc
variable {A : Type} [AddCommGroup A] {J : Type}

theorem ko_const (l : R ((UB A).gf (Ko J))) (n : ℕ) (a : Fin (n + 1) → I) :
    (l.v n a).1 = (l.v 0 fun _ => 0).1 := by
  have h : ∀ {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) (a : Fin (n + 1) → I),
      (l.v m (a ∘ f)).1 = (l.v n a).1 := fun f a => by
    rw [R.comp]
    exact push_id _ _ (l.v _ a).2
  rw [← h (fun _ : Fin 1 => 0) a]
  have h1 := h (fun _ : Fin 1 => 0) ![a 0, 0]
  have h2 := h (fun _ : Fin 1 => 1) ![a 0, 0]
  exact h1.trans h2.symm

theorem ko_small (l : R ((UB A).gf (Ko J))) (h : nm l < 1) : l = 0 := by
  rw [nm_R] at h
  obtain ⟨B, hB, h1⟩ := nR_lt h
  have h2 : B ≠ Set.univ := by rintro rfl; simp at h1
  obtain ⟨s, hs⟩ := (Set.ne_univ_iff_exists_notMem B).1 h2
  refine R.ext fun n a => Subtype.ext ?_
  rw [ko_const, ← ko_const l 0 fun _ => s, hB 0 (fun _ => s) fun _ => hs]
  rfl

theorem ko_disc {Z : Type} [TopologicalSpace Z] [PreconnectedSpace Z]
    (g : C(Z, R ((UB A).gf (Ko J)))) (z z' : Z) : g z = g z' := by
  have h : IsLocallyConstant g := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [(Metric.continuous_iff'.1 g.continuous) x 1 one_pos] with y hy
    rw [dist_nm] at hy
    have := ko_small _ hy
    exact (neg_add_eq_zero.1 this).symm
  exact h.apply_eq_of_preconnectedSpace z z'

theorem push_supp {X Y : Type} (φ : X → Y) (B' : Set Y) (x : X →₀ A)
    (h : ∀ t ∈ x.support, φ t ∈ B') : push φ B' x = 0 := by
  conv_lhs => rw [← Finsupp.sum_single x]
  rw [Finsupp.sum, map_sum]
  exact Finset.sum_eq_zero fun t ht => push_single' _ _ _ _ (h t ht)

/-- a generator -/
noncomputable def gen (j : J) (a : A) : R ((UB A).gf (Ko J)) :=
  R.mk (fun n _ => ⟨Finsupp.single (some j) a, fun t (ht : t = none) => by
    rw [ht]; exact Finsupp.single_eq_of_ne (by simp)⟩) fun m n f b => Subtype.ext (by
      symm
      exact push_id _ _ fun t (ht : t = none) => by
        rw [ht]; exact Finsupp.single_eq_of_ne (by simp))

end disc

end OMA.Mo

end MoC6

section MoC7

namespace OMA.Mo

open unitInterval Topology Filter MeasureTheory
open OMA.S_mo_331828 (postLoop induced OmegaSpectrum SpectrumMap)

/-- change of coefficients -/
noncomputable def UB.c2 {D : Type} [AddCommGroup D] (h : D) : BH (UB ℤ) (UB D) where
  app P X B :=
    { toFun := fun w => ⟨cf h w.1, fun t ht => by rw [cf_apply, w.2 t ht, zero_smul]⟩
      map_zero' := Subtype.ext (map_zero (cf h))
      map_add' := fun w w' => Subtype.ext (map_add (cf h) _ _) }
  nat f φ hφ w := Subtype.ext (cf_push h φ _ _)

section brc
variable (A : Type) [AddCommGroup A]

/-- the delooping of the bar construction -/
noncomputable def brc (T : PS) : R ((UB A).gf T) →+ Om (R ((Br A).gf T)) :=
  coneMap ((Br.ses A).fib T).ses (Pw.gc (UB A) T).ctr

theorem brc_cont (T : PS) : Continuous (brc A T) :=
  coneMap_cont ((Br.ses A).fib T).ses _

theorem brc_we (T : PS) : WE (brc A T) (brc_cont A T) :=
  cone_we ((Br.ses A).fib T) _

open Classical in
theorem brc_v (T : PS) (x : R ((UB A).gf T)) (t : I) (n : ℕ) (a : Fin (n + 1) → I) :
    ((brc A T x).1 t).v n a = QuotientAddGroup.mk (s := (cst A).c (Fin (n + 1)) _ _)
      (fun p => if cut (σ t) (a p) then 0 else x.v n a) := rfl

theorem brc_pm {T T' : PS} (e : PH T T') (x : R ((UB A).gf T)) (t : I) :
    ((Br A).pm e).rm ((brc A T x).1 t) = (brc A T' (((UB A).pm e).rm x)).1 t := by
  classical
  refine R.ext fun n a => ?_
  rw [brc_v, GH.rm_v, brc_v]
  refine congrArg QuotientAddGroup.mk (funext fun p => ?_)
  show (UB A).mp (id : Fin (n + 1) → Fin (n + 1)) (e.app _) (e.base _)
    (if cut (σ t) (a p) then 0 else x.v n a) = if cut (σ t) (a p) then 0 else
      (UB A).mp (id : Fin (n + 1) → Fin (n + 1)) (e.app _) (e.base _) (x.v n a)
  split_ifs
  · exact map_zero _
  · rfl

end brc

theorem brc_c2 {D : Type} [AddCommGroup D] (h : D) {T : PS} (x : R ((UB ℤ).gf T)) (t : I) :
    ((Br.c2 h).gh T).rm ((brc ℤ T x).1 t) = (brc D T (((UB.c2 h).gh T).rm x)).1 t := by
  classical
  refine R.ext fun n a => ?_
  rw [brc_v, GH.rm_v, brc_v]
  refine congrArg QuotientAddGroup.mk (funext fun p => ?_)
  show (UB.c2 h).app _ _ _ (if cut (σ t) (a p) then 0 else x.v n a) = _
  split_ifs
  · exact map_zero _
  · rfl

section lad
variable (A : Type) [AddCommGroup A] (J : Type)

/-- three deloopings -/
noncomputable def L2 (n : ℕ) : Cu n (R ((UB A).gf (Ko J))) →+ Cu (n + 2) (R ((UB A).gf (Su (Su (Ko J))))) :=
  (lp ((UB A).sus (Su (Ko J))) ((UB A).sus_cont _) (n + 1)).comp
    (lp ((UB A).sus (Ko J)) ((UB A).sus_cont _) n)

noncomputable def L3 (n : ℕ) : Cu n (R ((UB A).gf (Ko J))) →+ Cu (n + 3) (R ((Br A).gf (Su (Su (Ko J))))) :=
  (lp (brc A (Su (Su (Ko J)))) (brc_cont A _) (n + 2)).comp (L2 A J n)

theorem L2_cont (n : ℕ) : Continuous (L2 A J n) :=
  (lp_cont _ _ _).comp (lp_cont _ _ _)

theorem L3_cont (n : ℕ) : Continuous (L3 A J n) := (lp_cont _ _ _).comp (L2_cont A J n)

variable {A J}

theorem L3_inj {n : ℕ} {u : Cu n (R ((UB A).gf (Ko J)))} (h : J0 (L3 A J n u)) : J0 u :=
  lp_inj (UB.spec A _) (lp_inj (UB.spec A _) (lp_inj (brc_we A _) h))

theorem L2_sur {n : ℕ} (v : Cu (n + 2) (R ((UB A).gf (Su (Su (Ko J)))))) :
    ∃ u, J0 (-(L2 A J n u) + v) := by
  obtain ⟨v1, h1⟩ := lp_sur (UB.spec A (Su (Ko J))) v
  obtain ⟨v0, h0⟩ := lp_sur (UB.spec A (Ko J)) v1
  refine ⟨v0, J0.trans ?_ h1⟩
  have := h0.map _ (lp_cont ((UB A).sus (Su (Ko J))) ((UB A).sus_cont _) (n + 1))
  rwa [map_add, map_neg] at this

theorem L3_sur {n : ℕ} (v : Cu (n + 3) (R ((Br A).gf (Su (Su (Ko J)))))) :
    ∃ u, J0 (-(L3 A J n u) + v) := by
  obtain ⟨v1, h1⟩ := lp_sur (brc_we A (Su (Su (Ko J)))) v
  obtain ⟨v0, h0⟩ := L2_sur v1
  refine ⟨v0, J0.trans ?_ h1⟩
  have := h0.map _ (lp_cont (brc A (Su (Su (Ko J)))) (brc_cont A _) (n + 2))
  rwa [map_add, map_neg] at this

theorem L3_pm {n : ℕ} (j : J) (u : Cu n (R ((UB A).gf (Ko J)))) :
    Cm ((Br A).pm (eK J j).su.su).rm ((Br A).pm (eK J j).su.su).cont (L3 A J n u) =
      L3 A J n (Cm ((UB A).pm (eK J j)).rm ((UB A).pm (eK J j)).cont u) := by
  have h0 := fun u => lp_nat (φ := (UB A).sus (Ko J)) (φ' := (UB A).sus (Ko J))
    (hφ := (UB A).sus_cont _) (hφ' := (UB A).sus_cont _) (a := ((UB A).pm (eK J j)).rm)
    (ha := ((UB A).pm (eK J j)).cont) (b := ((UB A).pm (eK J j).su).rm)
    (hb := ((UB A).pm (eK J j).su).cont)
    (fun x t => (congrArg (fun v => v.1 t) ((UB A).pm_sus (eK J j) x)).symm) n u
  have h1 := fun u => lp_nat (φ := (UB A).sus (Su (Ko J))) (φ' := (UB A).sus (Su (Ko J)))
    (hφ := (UB A).sus_cont _) (hφ' := (UB A).sus_cont _) (a := ((UB A).pm (eK J j).su).rm)
    (ha := ((UB A).pm (eK J j).su).cont) (b := ((UB A).pm (eK J j).su.su).rm)
    (hb := ((UB A).pm (eK J j).su.su).cont)
    (fun x t => (congrArg (fun v => v.1 t) ((UB A).pm_sus (eK J j).su x)).symm) (n + 1) u
  have h2 := fun u => lp_nat (φ := brc A (Su (Su (Ko J)))) (φ' := brc A (Su (Su (Ko J))))
    (hφ := brc_cont A _) (hφ' := brc_cont A _) (a := ((UB A).pm (eK J j).su.su).rm)
    (ha := ((UB A).pm (eK J j).su.su).cont) (b := ((Br A).pm (eK J j).su.su).rm)
    (hb := ((Br A).pm (eK J j).su.su).cont)
    (fun x t => brc_pm A (eK J j).su.su x t) (n + 2) u
  show Cm _ _ (lp _ _ _ (lp _ _ _ (lp _ _ _ u))) = lp _ _ _ (lp _ _ _ (lp _ _ _ _))
  rw [h2, h1, h0]

theorem L3_c2 {D : Type} [AddCommGroup D] (h : D) {n : ℕ} (u : Cu n (R ((UB ℤ).gf (Ko J)))) :
    Cm ((Br.c2 h).gh (Su (Su (Ko J)))).rm ((Br.c2 h).gh (Su (Su (Ko J)))).cont (L3 ℤ J n u) =
      L3 D J n (Cm ((UB.c2 h).gh (Ko J)).rm ((UB.c2 h).gh (Ko J)).cont u) := by
  have h0 := fun u => lp_nat (φ := (UB ℤ).sus (Ko J)) (φ' := (UB D).sus (Ko J))
    (hφ := (UB ℤ).sus_cont _) (hφ' := (UB D).sus_cont _) (a := ((UB.c2 h).gh (Ko J)).rm)
    (ha := ((UB.c2 h).gh (Ko J)).cont) (b := ((UB.c2 h).gh (Su (Ko J))).rm)
    (hb := ((UB.c2 h).gh (Su (Ko J))).cont)
    (fun x t => (congrArg (fun v => v.1 t) ((UB.c2 h).sus (Ko J) x)).symm) n u
  have h1 := fun u => lp_nat (φ := (UB ℤ).sus (Su (Ko J))) (φ' := (UB D).sus (Su (Ko J)))
    (hφ := (UB ℤ).sus_cont _) (hφ' := (UB D).sus_cont _) (a := ((UB.c2 h).gh (Su (Ko J))).rm)
    (ha := ((UB.c2 h).gh (Su (Ko J))).cont) (b := ((UB.c2 h).gh (Su (Su (Ko J)))).rm)
    (hb := ((UB.c2 h).gh (Su (Su (Ko J)))).cont)
    (fun x t => (congrArg (fun v => v.1 t) ((UB.c2 h).sus (Su (Ko J)) x)).symm) (n + 1) u
  have h2 := fun u => lp_nat (φ := brc ℤ (Su (Su (Ko J)))) (φ' := brc D (Su (Su (Ko J))))
    (hφ := brc_cont ℤ _) (hφ' := brc_cont D _) (a := ((UB.c2 h).gh (Su (Su (Ko J)))).rm)
    (ha := ((UB.c2 h).gh (Su (Su (Ko J)))).cont) (b := ((Br.c2 h).gh (Su (Su (Ko J)))).rm)
    (hb := ((Br.c2 h).gh (Su (Su (Ko J)))).cont)
    (fun x t => brc_c2 h x t) (n + 2) u
  show Cm _ _ (lp _ _ _ (lp _ _ _ (lp _ _ _ u))) = lp _ _ _ (lp _ _ _ (lp _ _ _ _))
  rw [h2, h1, h0]

/-- vanishing of the fourth homotopy group -/
theorem pi4 (u : Cu 4 (R ((UB A).gf (Su (Su (Ko J)))))) : J0 u := by
  obtain ⟨l, hl⟩ := L2_sur (n := 2) u
  have h1 : l = 0 := Cp.ext fun z => by
    rw [ko_disc l.1 z (fun _ => 0)]
    exact l.2 _ ⟨0, Or.inl rfl⟩
  rw [h1, map_zero, neg_zero, zero_add] at hl
  exact hl

theorem eK_ne {j : J} {P : Type} (o : Option J) (h : o ≠ some j) :
    (eK J j).app P o = none := by
  unfold eK
  exact if_neg h

theorem _root_.OMA.Mo.J0.z {G : Type} [AddGroup G] [PseudoMetricSpace G] [BI G] {v u : G}
    (h : J0 (-v + u)) (hv : v = 0) : J0 u := by
  subst hv
  rwa [neg_zero, zero_add] at h

/-- each class is killed by almost all projections -/
theorem fin_supp (u : Cu 3 (R ((Br A).gf (Su (Su (Ko ℕ)))))) :
    ∃ N, ∀ j ≥ N, J0 (Cm ((Br A).pm (eK ℕ j).su.su).rm ((Br A).pm (eK ℕ j).su.su).cont u) := by
  obtain ⟨l, hl⟩ := L3_sur (n := 0) u
  let s : Finset (Option ℕ) := ((l.1 0).v 0 fun _ => 0).1.support
  refine ⟨s.sup (fun o => o.elim 0 (· + 1)), fun j hj => ?_⟩
  have h1 : Cm ((UB A).pm (eK ℕ j)).rm ((UB A).pm (eK ℕ j)).cont l = 0 := by
    refine Cp.ext fun z => R.ext fun n a => Subtype.ext ?_
    obtain rfl : z = 0 := Subsingleton.elim _ _
    refine push_supp _ _ _ fun t ht => ?_
    have ht' : t ∈ s := by
      have e := ko_const (l.1 0) n a
      show t ∈ ((l.1 0).v 0 fun _ => 0).1.support
      rw [← e]; exact ht
    refine eK_ne _ ?_
    rintro rfl
    have := Finset.le_sup (f := fun o : Option ℕ => o.elim 0 (· + 1)) ht'
    simp only [Option.elim_some] at this
    omega
  have h2 := hl.cm ((Br A).pm (eK ℕ j).su.su).rm ((Br A).pm (eK ℕ j).su.su).cont
  rw [map_add, map_neg, L3_pm] at h2
  exact h2.z (by rw [h1, map_zero])

/-- the constant map -/
def ptC {G : Type} [AddGroup G] [PseudoMetricSpace G] [BI G] (g : G) : Cu 0 G :=
  ⟨ContinuousMap.const _ g, fun z hz => by obtain ⟨i, -⟩ := hz; exact i.elim0⟩

theorem gen_ne (j : J) {a : A} (ha : a ≠ 0) : ¬ J0 (ptC (gen (A := A) j a)) := by
  rintro ⟨γ, γ0, γ1⟩
  have h1 := ko_disc (⟨fun t => (γ t).1 0, by
    have := path_joint γ
    exact this.comp (f := fun t : I => (t, (0 : Fin 0 → I))) (by fun_prop)⟩ :
      C(I, R ((UB A).gf (Ko J)))) 1 0
  have h2 : gen (A := A) j a = 0 := by
    have h3 : (γ 1).1 0 = (γ 0).1 0 := h1
    rw [γ1, γ0] at h3
    exact h3
  have h4 := congrArg (fun x => (x.v 0 fun _ => 0).1 (some j)) h2
  have h5 : (Finsupp.single (some j) a : Option J →₀ A) (some j) = 0 := h4
  rw [Finsupp.single_eq_same] at h5
  exact ha h5

end lad

end OMA.Mo

end MoC7

section MoC8

namespace OMA.Mo

open unitInterval Topology Filter MeasureTheory
open OMA.S_mo_331828 (postLoop induced OmegaSpectrum SpectrumMap FinitelyGeneratedHomotopyImage)

/-- composition -/
def BH.cp {F F' F'' : BF} (α : BH F' F'') (β : BH F F') : BH F F'' where
  app P X B := (α.app P X B).comp (β.app P X B)
  nat f φ h x := (congrArg _ (β.nat f φ h x)).trans (α.nat f φ h _)

section
variable {D : Type} [AddCommGroup D] (h : D) (hh : h + h = 0)

theorem r_we (T : PS) : WE ((Pr.r (Pw (Sb SyF)) (UB D)).gh T).rm
    ((Pr.r (Pw (Sb SyF)) (UB D)).gh T).cont := by
  intro n
  constructor
  · intro u hu
    exact hu.cm ((Pr.s (Pw (Sb SyF)) (UB D)).gh T).rm ((Pr.s (Pw (Sb SyF)) (UB D)).gh T).cont
  · intro v
    let S := ((Pr.ses (Pw (Sb SyF)) (UB D)).ses T)
    let u : Cu n (R ((UB D).gf T)) := Cm ((Pr.s (Pw (Sb SyF)) (UB D)).gh T).rm
      ((Pr.s (Pw (Sb SyF)) (UB D)).gh T).cont v
    refine ⟨u, ?_⟩
    obtain ⟨w, hw⟩ := S.ex' (-(Cm ((Pr.r (Pw (Sb SyF)) (UB D)).gh T).rm
      ((Pr.r (Pw (Sb SyF)) (UB D)).gh T).cont u) + v) fun z => R.ext fun n a => by
        show -((v.1 z).v n a).2 + ((v.1 z).v n a).2 = 0
        exact neg_add_cancel _
    obtain ⟨C⟩ := Pw.con (Sb SyF) T
    have h1 := (C.j0 w).cm ((Pr.l (Pw (Sb SyF)) (UB D)).gh T).rm
      ((Pr.l (Pw (Sb SyF)) (UB D)).gh T).cont
    have h2 : Cm ((Pr.l (Pw (Sb SyF)) (UB D)).gh T).rm
      ((Pr.l (Pw (Sb SyF)) (UB D)).gh T).cont w = _ := Cp.ext hw
    rw [h2] at h1
    exact h1

theorem k_we (T : PS) : WE ((Br.k h hh).gh T).rm ((Br.k h hh).gh T).cont := by
  obtain ⟨C⟩ := Pw.con (UB D) T
  obtain ⟨C'⟩ := Pw.con (VV D) T
  refine five_right ((Br.ses D).fib T) ((KY.ses h hh).fib T)
    ((Pr.r (Pw (Sb SyF)) (UB D)).gh T).cont (b := ((Br.k0 (D := D)).gh T).rm)
    ((Br.k0 (D := D)).gh T).cont ((Br.k h hh).gh T).cont
    ((Br.ses D).sur T) ((KY.ses h hh).sur T) (fun x => R.ext fun n a => ?_) (fun x => rfl)
    (r_we T) (fun n u => C.j0 u) (fun n u => C'.j0 u)
  refine funext fun p => Prod.ext rfl (Subtype.ext ?_)
  show (x.v n a).1 = (x.v n a).1 - th h 0
  rw [map_zero, sub_zero]

theorem i_inj {J : Type} (κ : Cu 3 (R ((KY h hh).gf (Su (Su (Ko J))))))
    (hκ : J0 (Cm ((KY.i h hh).gh _).rm ((KY.i h hh).gh _).cont κ)) : J0 κ := by
  obtain ⟨γ, γ0, γ1⟩ := hκ
  let F := (YY.ses h hh).fib (Su (Su (Ko J)))
  let δ : C(I, Cu 3 (R ((UB ℤ).gf (Su (Su (Ko J)))))) :=
    ⟨fun t => Cm ((YY.pU h hh).gh _).rm ((YY.pU h hh).gh _).cont (γ t),
      (Cm_cont _ ((YY.pU h hh).gh _).cont).comp γ.continuous⟩
  have d0 : δ 0 = 0 := by
    show Cm ((YY.pU h hh).gh _).rm ((YY.pU h hh).gh _).cont (γ 0) = 0
    rw [γ0, map_zero]
  have d1 : δ 1 = 0 := by
    show Cm ((YY.pU h hh).gh _).rm ((YY.pU h hh).gh _).cont (γ 1) = 0
    rw [γ1]
    exact Cp.ext fun z => F.ses.pi _
  have h1 := F.hl' (n := 3) 0 κ 0 γ rfl γ0 (fun z => (map_zero _).symm)
    (fun z => by rw [γ1]; rfl) 0 (ofPath δ d0 d1) (fun t z => (map_zero _).symm)
    (fun t z => ofPath_v _ _ _ _ _) (by
      rw [neg_zero, zero_add]
      exact pi4 _)
  rwa [neg_zero, zero_add] at h1

/-- the map of functors -/
noncomputable def fm : BH (Br ℤ) (YY h hh) := (KY.i h hh).cp ((Br.k h hh).cp (Br.c2 h))

/-- generators of the third homotopy group -/
noncomputable def uj (j : ℕ) : Cu 3 (R ((Br ℤ).gf (Su (Su (Ko ℕ))))) :=
  L3 ℤ ℕ 0 (ptC (gen j 1))

theorem uj_e (j : ℕ) : Cm ((Br ℤ).pm (eK ℕ j).su.su).rm ((Br ℤ).pm (eK ℕ j).su.su).cont (uj j) =
    uj j := by
  unfold uj
  rw [L3_pm]
  congr 1
  refine Cp.ext fun z => R.ext fun n a => Subtype.ext ?_
  have h1 : (eK ℕ j).app (Fin (n + 1)) (some j) = some j := by
    unfold eK
    exact if_pos rfl
  refine (push_single _ _ _ _ ?_).trans ?_
  · rw [h1]
    exact fun h => Option.some_ne_none _ h
  · rw [h1]; rfl

theorem uj_ne (h0 : h ≠ 0) (j : ℕ) :
    ¬ J0 (Cm ((fm h hh).gh _).rm ((fm h hh).gh _).cont (uj j)) := by
  intro h1
  have h2 := i_inj h hh (Cm ((Br.k h hh).gh _).rm ((Br.k h hh).gh _).cont
    (Cm ((Br.c2 h).gh _).rm ((Br.c2 h).gh _).cont (uj j))) h1
  have h3 := (k_we h hh _ 3).1 _ h2
  unfold uj at h3
  rw [L3_c2] at h3
  have h4 := L3_inj h3
  refine gen_ne j h0 ?_
  convert h4 using 1
  refine Cp.ext fun z => R.ext fun n a => Subtype.ext ?_
  show Finsupp.single (some j) h = cf h (Finsupp.single (some j) 1)
  rw [cf_single, one_smul]

end

section top
variable {G : Type} [AddGroup G] [PseudoMetricSpace G] [BI G]

theorem rel_iff {n : ℕ} (u : Cu n G) :
    ContinuousMap.HomotopicRel (ContinuousMap.const _ 0) u.1 (Cube.boundary (Fin n)) ↔ J0 u := by
  constructor
  · rintro ⟨F⟩
    refine ⟨cur F.toContinuousMap fun t z hz => ?_, Cp.ext fun z => ?_, Cp.ext fun z => ?_⟩
    · exact F.prop' t z hz
    · exact F.apply_zero z
    · exact F.apply_one z
  · rintro ⟨γ, γ0, γ1⟩
    refine ⟨⟨⟨⟨fun r => (γ r.1).1 r.2, path_joint γ⟩, fun z => ?_, fun z => ?_⟩, fun t z hz => ?_⟩⟩
    · show (γ 0).1 z = 0
      rw [γ0]; rfl
    · show (γ 1).1 z = _
      rw [γ1]
    · exact (γ t).2 z hz

theorem ind_mul {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (x : X)
    (n : ℕ) [NeZero n] (a b : HomotopyGroup (Fin n) X x) :
    induced f x n (a * b) = induced f x n a * induced f x n b := by
  induction a using Quotient.inductionOn with
  | h p =>
  induction b using Quotient.inductionOn with
  | h q =>
  have h1 := HomotopyGroup.mul_spec (N := Fin n) (i := 0) (p := p) (q := q)
  have h2 := HomotopyGroup.mul_spec (N := Fin n) (i := 0) (p := postLoop f x n p)
    (q := postLoop f x n q)
  refine (congrArg (induced f x n) h1).trans (Eq.trans ?_ h2.symm)
  refine congrArg (Quotient.mk _) (GenLoop.ext _ _ fun y => ?_)
  show f (GenLoop.transAt 0 q p y) = GenLoop.transAt 0 (postLoop f x n q) (postLoop f x n p) y
  simp only [GenLoop.transAt, GenLoop.coe_copy]
  split_ifs <;> rfl

end top

section fin
variable {D : Type} [AddCommGroup D] (h : D) (hh : h + h = 0)

theorem not_fg (h0 : h ≠ 0) (g : C(R ((Br ℤ).gf (Su (Su (Ko ℕ)))), R ((YY h hh).gf (Su (Su (Ko ℕ))))))
    (hg : ∀ x, g x = ((fm h hh).gh _).rm x) :
    ¬ ∃ G : Subgroup (HomotopyGroup (Fin (2 + 1)) (R ((YY h hh).gf (Su (Su (Ko ℕ))))) (g 0)),
      (G : Set _) = Set.range (induced g 0 (2 + 1)) ∧ G.FG := by
  rintro ⟨G, hG, S, hS⟩
  have hg0 : g 0 = 0 := (hg 0).trans (map_zero _)
  let E : ℕ → C(R ((YY h hh).gf (Su (Su (Ko ℕ)))), R ((YY h hh).gf (Su (Su (Ko ℕ))))) :=
    fun j => ⟨((YY h hh).pm (eK ℕ j).su.su).rm, ((YY h hh).pm (eK ℕ j).su.su).cont⟩
  have hE : ∀ j, E j (g 0) = 0 := fun j => by
    rw [hg0]; exact map_zero ((YY h hh).pm (eK ℕ j).su.su).rm
  -- classes killed by a projection
  let K : ∀ j, HomotopyGroup (Fin (2 + 1)) _ (g 0) →* HomotopyGroup (Fin (2 + 1)) _ (E j (g 0)) :=
    fun j => MonoidHom.mk' (induced (E j) (g 0) (2 + 1)) (ind_mul _ _ _)
  have hcrit : ∀ j (p : GenLoop (Fin (2 + 1)) (R ((Br ℤ).gf (Su (Su (Ko ℕ))))) 0),
      K j (induced g 0 (2 + 1) (Quotient.mk _ p)) = 1 ↔
        J0 (Cm ((fm h hh).gh _).rm ((fm h hh).gh _).cont
          (Cm ((Br ℤ).pm (eK ℕ j).su.su).rm ((Br ℤ).pm (eK ℕ j).su.su).cont
            (⟨p.1, p.2⟩ : Cu 3 (R ((Br ℤ).gf (Su (Su (Ko ℕ)))))))) := by
    intro j p
    have e1 : ∀ y, E j (g (p y)) = ((fm h hh).gh _).rm (((Br ℤ).pm (eK ℕ j).su.su).rm (p y)) :=
      fun y => by
        rw [hg]
        exact ((fm h hh).pm (eK ℕ j).su.su (p y)).symm
    rw [← rel_iff]
    have e2 : ((E j).comp (g.comp p.1)) = (Cm ((fm h hh).gh _).rm ((fm h hh).gh _).cont
          (Cm ((Br ℤ).pm (eK ℕ j).su.su).rm ((Br ℤ).pm (eK ℕ j).su.su).cont
            (⟨p.1, p.2⟩ : Cu 3 (R ((Br ℤ).gf (Su (Su (Ko ℕ)))))))).1 := ContinuousMap.ext e1
    have e3 : (GenLoop.const (N := Fin (2 + 1)) (x := E j (g 0))).1 = ContinuousMap.const _ 0 :=
      ContinuousMap.ext fun y => hE j
    rw [← e2, ← e3, HomotopyGroup.one_def]
    constructor
    · intro h1
      exact (Quotient.exact h1).symm
    · intro h1
      exact Quotient.sound (ContinuousMap.HomotopicRel.symm h1)
  have h1 : ∀ s ∈ G, ∃ N, ∀ j ≥ N, K j s = 1 := by
    intro s hs
    have hs' : s ∈ Set.range (induced g 0 (2 + 1)) := hG ▸ hs
    obtain ⟨c, rfl⟩ := hs'
    induction c using Quotient.inductionOn with
    | h p =>
    obtain ⟨N, hN⟩ := fin_supp (A := ℤ) ⟨p.1, p.2⟩
    exact ⟨N, fun j hj => (hcrit j p).2 ((hN j hj).cm _ _)⟩
  have h2 : ∃ N, ∀ s ∈ S, ∀ j ≥ N, K j s = 1 := by
    have h3 : ∀ s : S, ∃ N, ∀ j ≥ N, K j s = 1 := fun s => h1 s (hS ▸ Subgroup.subset_closure s.2)
    choose N hN using h3
    exact ⟨S.attach.sup N, fun s hs j hj => hN ⟨s, hs⟩ j
      ((Finset.le_sup (Finset.mem_attach S ⟨s, hs⟩)).trans hj)⟩
  obtain ⟨N, hN⟩ := h2
  have h3 : G ≤ (K N).ker := by
    rw [← hS, Subgroup.closure_le]
    exact fun s hs => hN s hs N le_rfl
  have h4 : induced g 0 (2 + 1) (Quotient.mk _ ⟨(uj N).1, (uj N).2⟩) ∈ G := by
    have : induced g 0 (2 + 1) (Quotient.mk _ ⟨(uj N).1, (uj N).2⟩) ∈ (G : Set _) := by
      rw [hG]; exact ⟨_, rfl⟩
    exact this
  have h5 := (hcrit N _).1 (h3 h4)
  have h6 := uj_e N
  refine uj_ne h hh h0 N ?_
  rw [← h6]
  exact h5

end fin

end OMA.Mo

end MoC8

section MoD1

namespace OMA.Hm

/-- set valued functors on finite sets -/
structure PT where
  obj : ℕ → Type
  res : ∀ {m n : ℕ}, (Fin m → Fin n) → obj n → obj m
  res_id : ∀ {n : ℕ} (x : obj n), res (id : Fin n → Fin n) x = x
  res_comp : ∀ {m n k : ℕ} (f : Fin m → Fin n) (g : Fin n → Fin k) (x : obj k),
    res f (res g x) = res (g ∘ f) x

/-- abelian group valued functors on finite sets -/
structure AF where
  obj : ℕ → Type
  grp : ∀ n, AddCommGroup (obj n)
  res : ∀ {m n : ℕ}, (Fin m → Fin n) → obj n →+ obj m
  res_id : ∀ {n : ℕ} (x : obj n), res (id : Fin n → Fin n) x = x
  res_comp : ∀ {m n k : ℕ} (f : Fin m → Fin n) (g : Fin n → Fin k) (x : obj k),
    res f (res g x) = res (g ∘ f) x

instance (E : AF) (n : ℕ) : AddCommGroup (E.obj n) := E.grp n

/-- underlying set valued functor -/
abbrev AF.pt (E : AF) : PT := ⟨E.obj, fun f x => E.res f x, E.res_id, E.res_comp⟩

/-- morphisms -/
structure AH (E F : AF) where
  app : ∀ n, E.obj n →+ F.obj n
  nat : ∀ {m n : ℕ} (f : Fin m → Fin n) (x : E.obj n), app m (E.res f x) = F.res f (app n x)

/-- differential -/
def AF.d (E : AF) (n : ℕ) : E.obj (n + 1) →+ E.obj n :=
  ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • E.res i.succAbove

theorem AF.d_apply (E : AF) (n : ℕ) (x : E.obj (n + 1)) :
    E.d n x = ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • E.res i.succAbove x := by
  simp [AF.d, AddMonoidHom.finsetSum_apply]

theorem dd_sum {A : Type*} [AddCommGroup A] {n : ℕ} (a : Fin (n + 1) → Fin (n + 2) → A)
    (h : ∀ (i : Fin (n + 1)) (j : Fin (n + 2)) (hij : (j : ℕ) ≤ i),
      a i j = a (j.castLT (lt_of_le_of_lt hij i.2)) i.succ) :
    ∑ i : Fin (n + 1), ∑ j : Fin (n + 2), (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) • a i j = 0 := by
  rw [← Finset.sum_product']
  let P := Fin (n + 1) × Fin (n + 2)
  let S : Finset P := {ij : P | (ij.2 : ℕ) ≤ (ij.1 : ℕ)}
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero,
    ← Finset.sum_neg_distrib]
  let φ : ∀ ij : P, ij ∈ S → P := fun ij hij =>
    (Fin.castLT ij.2 (lt_of_le_of_lt (Finset.mem_filter.mp hij).right (Fin.is_lt ij.1)), ij.1.succ)
  apply Finset.sum_bij φ
  · intro ij hij
    simp_rw [S, φ, Finset.compl_filter, Finset.mem_filter_univ, Fin.val_succ,
      Fin.val_castLT] at hij ⊢
    lia
  · rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' h
    rw [Prod.mk_inj]
    exact ⟨by simpa [φ] using! congr_arg Prod.snd h,
      by simpa [φ, Fin.castSucc_castLT] using! congr_arg Fin.castSucc (congr_arg Prod.fst h)⟩
  · rintro ⟨i', j'⟩ hij'
    simp_rw [S, Finset.compl_filter, Finset.mem_filter_univ, not_le] at hij'
    refine ⟨(j'.pred <| ?_, Fin.castSucc i'), ?_, ?_⟩
    · rintro rfl
      simp only [Fin.val_zero, not_lt_zero] at hij'
    · simpa [S] using! Nat.le_sub_one_of_lt hij'
    · simp only [φ, Fin.castLT_castSucc, Fin.succ_pred]
  · rintro ⟨i, j⟩ hij
    have hij' : (j : ℕ) ≤ i := by simpa [S] using hij
    dsimp only [φ]
    rw [h i j hij', ← neg_smul]
    congr 1
    simp only [Fin.val_succ, Fin.val_castLT, pow_add, pow_one, mul_neg, neg_neg, mul_one]
    ring

theorem AF.dd (E : AF) (n : ℕ) (x : E.obj (n + 2)) : E.d n (E.d (n + 1) x) = 0 := by
  rw [E.d_apply (n + 1), map_sum]
  simp only [map_zsmul, AF.d_apply, E.res_comp, Finset.smul_sum, smul_smul, ← pow_add]
  rw [Finset.sum_comm]
  rw [← dd_sum (fun (i : Fin (n + 1)) (j : Fin (n + 2)) => E.res (j.succAbove ∘ i.succAbove) x)]
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [add_comm]
  · intro i j hij
    congr 2
    funext k
    ext
    simp only [Function.comp, Fin.succAbove, Fin.lt_def]
    split_ifs <;> simp_all <;> omega

/-- cycles -/
def AF.cy (E : AF) : ∀ n, E.obj n → Prop
  | 0, _ => True
  | n + 1, x => E.d n x = 0

/-- boundaries -/
def AF.bd (E : AF) (n : ℕ) (x : E.obj n) : Prop := ∃ y, E.d n y = x

/-- acyclicity at one level -/
def Ac (E : AF) (n : ℕ) : Prop := ∀ x, E.cy n x → E.bd n x

namespace AF
variable {E F : AF}

theorem cy_zero (n : ℕ) : E.cy n 0 := by
  cases n
  · trivial
  · exact map_zero _

theorem cy_add {n : ℕ} {x y : E.obj n} (hx : E.cy n x) (hy : E.cy n y) : E.cy n (x + y) := by
  cases n
  · trivial
  · exact (map_add _ _ _).trans (by rw [show E.d _ x = 0 from hx, show E.d _ y = 0 from hy, add_zero])

theorem cy_neg {n : ℕ} {x : E.obj n} (hx : E.cy n x) : E.cy n (-x) := by
  cases n
  · trivial
  · exact (map_neg _ _).trans (by rw [show E.d _ x = 0 from hx, neg_zero])

theorem cy_sub {n : ℕ} {x y : E.obj n} (hx : E.cy n x) (hy : E.cy n y) : E.cy n (x - y) := by
  rw [sub_eq_add_neg]; exact cy_add hx (cy_neg hy)

theorem cy_zsmul {n : ℕ} (k : ℤ) {x : E.obj n} (hx : E.cy n x) : E.cy n (k • x) := by
  cases n
  · trivial
  · exact (map_zsmul _ _ _).trans (by rw [show E.d _ x = 0 from hx, smul_zero])

theorem bd_zero (n : ℕ) : E.bd n 0 := ⟨0, map_zero _⟩

theorem bd_add {n : ℕ} {x y : E.obj n} (hx : E.bd n x) (hy : E.bd n y) : E.bd n (x + y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
  exact ⟨a + b, map_add _ _ _⟩

theorem bd_neg {n : ℕ} {x : E.obj n} (hx : E.bd n x) : E.bd n (-x) := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨-a, map_neg _ _⟩

theorem bd_sub {n : ℕ} {x y : E.obj n} (hx : E.bd n x) (hy : E.bd n y) : E.bd n (x - y) := by
  rw [sub_eq_add_neg]; exact bd_add hx (bd_neg hy)

theorem bd_zsmul {n : ℕ} (k : ℤ) {x : E.obj n} (hx : E.bd n x) : E.bd n (k • x) := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨k • a, map_zsmul _ _ _⟩

theorem bd_cy {n : ℕ} {x : E.obj n} (hx : E.bd n x) : E.cy n x := by
  obtain ⟨a, rfl⟩ := hx
  cases n
  · trivial
  · exact E.dd _ _

theorem cy_of_sub {n : ℕ} {x y : E.obj n} (h : E.bd n (x - y)) (hy : E.cy n y) : E.cy n x := by
  have := cy_add (bd_cy h) hy
  rwa [sub_add_cancel] at this

theorem bd_of_sub {n : ℕ} {x y : E.obj n} (h : E.bd n (x - y)) (hy : E.bd n y) : E.bd n x := by
  have := bd_add h hy
  rwa [sub_add_cancel] at this

theorem bd_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → E.obj n) (h : ∀ i ∈ s, E.bd n (f i)) :
    E.bd n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bd_zero n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact bd_add (h _ (Finset.mem_insert_self _ _))
      (ih fun i hi => h _ (Finset.mem_insert_of_mem hi))

end AF

namespace AH
variable {E F G : AF}

theorem d (φ : AH E F) (n : ℕ) (x : E.obj (n + 1)) : φ.app n (E.d n x) = F.d n (φ.app (n + 1) x) := by
  simp only [AF.d_apply, map_sum, map_zsmul, φ.nat]

theorem cy (φ : AH E F) {n : ℕ} {x : E.obj n} (hx : E.cy n x) : F.cy n (φ.app n x) := by
  cases n
  · trivial
  · exact (φ.d _ _).symm.trans (by rw [show E.d _ x = 0 from hx, map_zero])

theorem bd (φ : AH E F) {n : ℕ} {x : E.obj n} (hx : E.bd n x) : F.bd n (φ.app n x) := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨φ.app _ a, (φ.d _ _).symm⟩

/-- identity -/
def one (E : AF) : AH E E := ⟨fun _ => AddMonoidHom.id _, fun _ _ => rfl⟩

/-- composition -/
def comp (φ : AH F G) (ψ : AH E F) : AH E G :=
  ⟨fun n => (φ.app n).comp (ψ.app n), fun f x => (congrArg _ (ψ.nat f x)).trans (φ.nat f _)⟩

/-- zero -/
def zero (E F : AF) : AH E F := ⟨fun _ => 0, fun _ _ => (map_zero _).symm⟩

/-- sum -/
def add (φ ψ : AH E F) : AH E F :=
  ⟨fun n => φ.app n + ψ.app n, fun f x => by
    simp only [AddMonoidHom.add_apply, φ.nat, ψ.nat, map_add]⟩

/-- multiple -/
def smul (k : ℤ) (φ : AH E F) : AH E F :=
  ⟨fun n => k • φ.app n, fun f x => by
    simp only [AddMonoidHom.smul_apply, φ.nat, map_zsmul]⟩

end AH

theorem prism_sum {A : Type*} [AddCommGroup A] {n : ℕ} (a : Fin n → Fin (n + 1) → A)
    (b : Fin (n + 2) → Fin (n + 1) → A)
    (h₂ : ∀ i k, i.castSucc < k → a i k = b k.succ i.castSucc)
    (h₁ : ∀ i k, k ≤ i.castSucc → a i k = b k.castSucc i.succ)
    (h₃ : ∀ i : Fin n, b i.castSucc.succ i.succ = b i.castSucc.succ i.castSucc) :
    ∑ i : Fin n, ∑ k : Fin (n + 1), (-1 : ℤ) ^ ((i : ℕ) + (k : ℕ)) • a i k
      + ∑ k : Fin (n + 2), ∑ i : Fin (n + 1), (-1 : ℤ) ^ ((k : ℕ) + (i : ℕ)) • b k i
      = b 0 0 - b (Fin.last _) (Fin.last _) := by
  let α (x : Fin n × Fin (n + 1)) := (-1 : ℤ) ^ ((x.1 : ℕ) + (x.2 : ℕ)) • a x.1 x.2
  let β (x : Fin (n + 2) × Fin (n + 1)) := (-1 : ℤ) ^ ((x.1 : ℕ) + (x.2 : ℕ)) • b x.1 x.2
  rw [← Finset.sum_product .univ .univ α, ← Finset.sum_product .univ .univ β,
    Finset.univ_product_univ, Finset.univ_product_univ]
  let S : Finset (Fin n × Fin (n + 1)) := { x | x.1.castSucc < x.2 }
  let γ₁ (x : Fin n × Fin (n + 1)) := (x.2.castSucc, x.1.succ)
  let γ₂ (x : Fin n × Fin (n + 1)) := (x.2.succ, x.1.castSucc)
  let γ₃ (i : Fin n) := (i.castSucc.succ, i.succ)
  let γ₄ (i : Fin n) := (i.castSucc.succ, i.castSucc)
  have hγ₁ : Function.Injective γ₁ := fun _ _ ↦ by aesop
  have hγ₂ : Function.Injective γ₂ := fun _ _ ↦ by aesop
  have hγ₃ : Function.Injective γ₃ := fun _ _ ↦ by aesop
  have hγ₄ : Function.Injective γ₄ := fun _ _ ↦ by aesop
  have eq₁ : b 0 0 = β ⟨0, 0⟩ := by simp [β]
  have eq₂ : b (Fin.last _) (Fin.last _) = - β ⟨Fin.last _, Fin.last _⟩ := by
    dsimp [β]
    rw [← neg_smul, show (-(-1 : ℤ) ^ (n + 1 + n)) = 1 by
      rw [show n + 1 + n = 2 * n + 1 by ring, pow_succ, pow_mul]; simp, one_smul]
  have eq₃ : ∑ x ∈ Sᶜ, α x = - ∑ y ∈ Finset.image γ₁ Sᶜ, β y := by
    rw [← Finset.sum_neg_distrib, Finset.sum_image hγ₁.injOn]
    refine Finset.sum_congr rfl (fun x hx ↦ ?_)
    dsimp [α, β, γ₁]
    rw [h₁ x.1 x.2 (by simpa [S] using hx), ← neg_smul]
    congr 1
    ring
  have eq₄ : ∑ x ∈ S, α x = - ∑ y ∈ Finset.image γ₂ S, β y := by
    rw [← Finset.sum_neg_distrib, Finset.sum_image hγ₂.injOn]
    refine Finset.sum_congr rfl (fun x hx ↦ ?_)
    dsimp [α, β, γ₂]
    rw [h₂ x.1 x.2 (by simpa [S] using hx), ← neg_smul]
    congr 1
    ring
  have eq₅ : ∑ x, β (γ₄ x) = - ∑ x, β (γ₃ x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun x hx ↦ ?_)
    dsimp [β, γ₃, γ₄]
    rw [h₃, ← neg_smul]
    congr 1
    ring
  have h₁ : Disjoint (Finset.image γ₁ Sᶜ) (Finset.image γ₂ S) := by
    rw [Finset.disjoint_iff_ne]
    grind [Finset.mem_compl]
  have h₂ : Disjoint (Finset.image γ₃ .univ) (Finset.image γ₄ .univ) := by
    rw [Finset.disjoint_iff_ne]
    grind
  have h₃ : Disjoint (Finset.disjUnion _ _ h₂) {(0, 0), (Fin.last _, Fin.last _)} := by
    rw [Finset.disjoint_iff_ne]
    simp only [Finset.mem_insert, forall_eq_or_imp, Prod.forall]
    rintro ⟨a, _⟩ ⟨b, _⟩
    simp
    grind
  have h₄ : Disjoint (Finset.disjUnion _ _ h₁) (Finset.disjUnion _ _ h₃) := by
    rw [Finset.disjoint_iff_ne]
    simp only [Finset.compl_filter, not_lt, Finset.disjUnion_eq_union, Finset.mem_union,
      Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists, ne_eq,
      Finset.mem_insert, Finset.mem_singleton, Prod.forall, Prod.mk.injEq, not_and,
      S, γ₁, γ₂, γ₃, γ₄]
    rintro ⟨a, _⟩ ⟨b, _⟩ (⟨⟨j, _⟩, ⟨k, _⟩, h₁, h₂, h₃⟩ | ⟨⟨j, _⟩, ⟨k, _⟩, h₁, h₂, h₃⟩) _ _
      ((⟨⟨i, _⟩, h₄, h₅⟩ | ⟨⟨i, _⟩, h₄, h₅⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) <;>
        simp [Fin.ext_iff] at h₁ h₂ h₃ ⊢ <;> grind
  have H : (Finset.disjUnion _ _ h₁)ᶜ = Finset.disjUnion _ _ h₃ :=
    Finset.compl_eq_of_disjoint_of_card_add_eq h₄ (by
      rw [Finset.card_disjUnion, Finset.card_disjUnion, Finset.card_disjUnion,
        Finset.card_image_of_injective _ hγ₁, Finset.card_image_of_injective _ hγ₂,
        Finset.card_image_of_injective _ hγ₃, Finset.card_image_of_injective _ hγ₄]
      simp
      lia)
  rw [eq₁, eq₂, ← S.sum_add_sum_compl, eq₃, eq₄,
    ← (Finset.disjUnion _ _ h₁).sum_add_sum_compl, H,
    Finset.sum_disjUnion h₁, Finset.sum_disjUnion h₃, Finset.sum_disjUnion h₂,
    Finset.sum_image hγ₃.injOn, Finset.sum_image hγ₄.injOn,
    Finset.sum_insert (by simp), Finset.sum_singleton, eq₅]
  abel

theorem sA_val {n : ℕ} (i : Fin (n + 1)) (k : Fin n) :
    (i.succAbove k : ℕ) = if (k : ℕ) < i then (k : ℕ) else k + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp

theorem pA_val {n : ℕ} (i : Fin n) (k : Fin (n + 1)) :
    (i.predAbove k : ℕ) = if (i : ℕ) < k then (k : ℕ) - 1 else k := by
  simp only [Fin.predAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp

/-- homotopies given by families indexed by subsets -/
structure PH (E : AF) where
  H : ∀ {n : ℕ}, (Fin n → Bool) → E.obj n →+ E.obj n
  nat : ∀ {m n : ℕ} (f : Fin m → Fin n) (θ : Fin n → Bool) (x : E.obj n),
    E.res f (H θ x) = H (θ ∘ f) (E.res f x)

theorem PH.htpy {E : AF} (P : PH E) {n : ℕ} (x : E.obj n) (hx : E.cy n x) :
    E.bd n (P.H (fun _ => true) x - P.H (fun _ => false) x) := by
  cases n with
  | zero =>
    rw [show (fun _ : Fin 0 => true) = fun _ => false from Subsingleton.elim _ _, sub_self]
    exact AF.bd_zero _
  | succ n =>
    refine ⟨∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) •
      P.H (fun k => decide (i.castSucc < k)) (E.res i.predAbove x), ?_⟩
    have key := prism_sum
      (fun (i : Fin n) (k : Fin (n + 1)) =>
        P.H (fun l => decide (i.castSucc < l)) (E.res i.predAbove (E.res k.succAbove x)))
      (fun (k : Fin (n + 2)) (i : Fin (n + 1)) =>
        E.res k.succAbove (P.H (fun l => decide (i.castSucc < l)) (E.res i.predAbove x)))
      ?_ ?_ ?_
    · have h0 : ∑ i : Fin n, ∑ k : Fin (n + 1), (-1 : ℤ) ^ ((i : ℕ) + (k : ℕ)) •
          P.H (fun l => decide (i.castSucc < l)) (E.res i.predAbove (E.res k.succAbove x)) = 0 := by
        have : ∀ i : Fin n, ∑ k : Fin (n + 1), (-1 : ℤ) ^ ((i : ℕ) + (k : ℕ)) •
            P.H (fun l => decide (i.castSucc < l)) (E.res i.predAbove (E.res k.succAbove x))
            = (-1 : ℤ) ^ (i : ℕ) • P.H (fun l => decide (i.castSucc < l))
              (E.res i.predAbove (E.d n x)) := by
          intro i
          simp only [AF.d_apply, map_sum, map_zsmul, Finset.smul_sum, smul_smul, pow_add]
        simp only [this, show E.d n x = 0 from hx, map_zero, smul_zero, Finset.sum_const_zero]
      rw [h0, zero_add] at key
      rw [AF.d_apply]
      simp only [map_sum, map_zsmul, Finset.smul_sum, smul_smul, ← pow_add]
      rw [key]
      congr 1
      · have e : Fin.predAbove (0 : Fin (n + 1)) ∘ Fin.succAbove 0 = id := by
          funext l
          ext
          simp only [Function.comp, sA_val, pA_val, id]
          split_ifs <;> simp_all
        have e' : (fun l : Fin (n + 2) => decide ((0 : Fin (n + 1)).castSucc < l)) ∘
            Fin.succAbove 0 = fun _ => true := by
          funext l
          simp only [Function.comp, Fin.lt_def, sA_val, decide_eq_true_eq]
          split_ifs with h
          · exact absurd h (Nat.not_lt_zero _)
          · exact Nat.succ_pos _
        rw [P.nat, E.res_comp, e, E.res_id, e']
      · have e : Fin.predAbove (Fin.last n) ∘ Fin.succAbove (Fin.last (n + 1)) = id := by
          funext l
          ext
          have := l.2
          simp only [Function.comp, sA_val, pA_val, id, Fin.val_last]
          split_ifs <;> omega
        have e' : (fun l : Fin (n + 2) => decide ((Fin.last n).castSucc < l)) ∘
            Fin.succAbove (Fin.last (n + 1)) = fun _ => false := by
          funext l
          have := l.2
          simp only [Function.comp, Fin.lt_def, sA_val, Fin.val_castSucc, Fin.val_last,
            decide_eq_false_iff_not]
          split_ifs <;> omega
        rw [P.nat, E.res_comp, e, E.res_id, e']
    · intro i k hik
      simp only [P.nat, E.res_comp]
      congr 1
      · congr 1
        funext l
        simp only [Function.comp, Fin.lt_def, Fin.le_def, decide_eq_decide, sA_val, pA_val,
          Fin.val_castSucc, Fin.val_succ] at *
        split_ifs <;> omega
      · congr 2
        funext l
        ext
        simp only [Function.comp, Fin.lt_def, Fin.le_def, sA_val, pA_val,
          Fin.val_castSucc, Fin.val_succ] at *
        split_ifs <;> omega
    · intro i k hik
      simp only [P.nat, E.res_comp]
      congr 1
      · congr 1
        funext l
        simp only [Function.comp, Fin.lt_def, Fin.le_def, decide_eq_decide, sA_val, pA_val,
          Fin.val_castSucc, Fin.val_succ] at *
        split_ifs <;> omega
      · congr 2
        funext l
        ext
        simp only [Function.comp, Fin.lt_def, Fin.le_def, sA_val, pA_val,
          Fin.val_castSucc, Fin.val_succ] at *
        split_ifs <;> omega
    · intro i
      simp only [P.nat, E.res_comp]
      congr 1
      · congr 1
        funext l
        simp only [Function.comp, Fin.lt_def, Fin.le_def, decide_eq_decide, sA_val, pA_val,
          Fin.val_castSucc, Fin.val_succ] at *
        split_ifs <;> omega
      · congr 2
        funext l
        ext
        simp only [Function.comp, Fin.lt_def, Fin.le_def, sA_val, pA_val,
          Fin.val_castSucc, Fin.val_succ] at *
        split_ifs <;> omega

end OMA.Hm

end MoD1

section MoD2

namespace OMA.Hm

namespace AF
variable {E F : AF}

theorem res_ns {n : ℕ} (x : E.obj (n + 1)) (h : ∀ i : Fin (n + 1), E.res i.succAbove x = 0)
    {m : ℕ} (f : Fin m → Fin (n + 1)) (i : Fin (n + 1)) (hf : ∀ k, f k ≠ i) : E.res f x = 0 := by
  choose g hg using fun k => Fin.exists_succAbove_eq (hf k)
  have : f = i.succAbove ∘ g := funext fun k => (hg k).symm
  rw [this, ← E.res_comp, h, map_zero]

theorem res_ns' {n k : ℕ} (x : E.obj (n + 1))
    (h : ∀ i : Fin (n + 1), (i : ℕ) < k → E.res i.succAbove x = 0)
    {m : ℕ} (f : Fin m → Fin (n + 1)) (i : Fin (n + 1)) (hi : (i : ℕ) < k) (hf : ∀ k, f k ≠ i) :
    E.res f x = 0 := by
  choose g hg using fun k => Fin.exists_succAbove_eq (hf k)
  have : f = i.succAbove ∘ g := funext fun k => (hg k).symm
  rw [this, ← E.res_comp, h i hi, map_zero]

theorem norm_step {n : ℕ} (x : E.obj (n + 2)) (hx : E.d (n + 1) x = 0) (k : Fin (n + 1))
    (h : ∀ i : Fin (n + 2), (i : ℕ) < k → E.res i.succAbove x = 0) :
    E.bd (n + 2) (E.res k.predAbove (E.res k.castSucc.succAbove x)) := by
  let G : Fin (n + 2) → E.obj (n + 2) := fun j => E.res k.predAbove (E.res j.succAbove x)
  have hG : ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) • G j = 0 := by
    have := congrArg (E.res k.predAbove) hx
    rw [E.d_apply, map_sum, map_zero] at this
    simpa only [map_zsmul] using this
  have key : E.d (n + 2) (E.res k.castSucc.predAbove x) = (-1 : ℤ) ^ (k : ℕ) • G k.castSucc := by
    rw [E.d_apply, Fin.sum_univ_succAbove _ k.castSucc.succ]
    have e1 : E.res k.castSucc.succ.succAbove (E.res k.castSucc.predAbove x) = x := by
      rw [E.res_comp]
      conv_rhs => rw [← E.res_id x]
      congr 2
      funext l
      ext
      simp only [Function.comp, sA_val, pA_val, id, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> omega
    have e2 : ∀ j : Fin (n + 2), (-1 : ℤ) ^ (k.castSucc.succ.succAbove j : ℕ) •
        E.res (k.castSucc.succ.succAbove j).succAbove (E.res k.castSucc.predAbove x)
        = -((-1 : ℤ) ^ (j : ℕ) • G j)
          + if j = k.castSucc then (-1 : ℤ) ^ (k : ℕ) • (x + G k.castSucc) else 0 := by
      intro j
      rw [E.res_comp]
      rcases lt_trichotomy (j : ℕ) k with hj | hj | hj
      · have hv : (k.castSucc.succ.succAbove j : ℕ) = j := by
          simp only [sA_val, Fin.val_succ, Fin.val_castSucc]
          split_ifs <;> omega
        have h1 : G j = 0 := by
          show E.res _ (E.res j.succAbove x) = 0
          rw [h j hj, map_zero]
        have h2 : E.res (k.castSucc.predAbove ∘ (k.castSucc.succ.succAbove j).succAbove) x = 0 := by
          refine res_ns' x h _ j hj ?_
          intro l
          have := l.2
          simp only [Function.comp, ne_eq, Fin.ext_iff, sA_val, pA_val, Fin.val_castSucc,
            Fin.val_succ]
          split_ifs <;> omega
        rw [h1, h2, if_neg (by rintro rfl; simp at hj)]
        simp
      · have hj' : j = k.castSucc := Fin.ext hj
        subst hj'
        have hv : (k.castSucc.succ.succAbove k.castSucc : ℕ) = k := by
          simp only [sA_val, Fin.val_succ, Fin.val_castSucc]
          split_ifs <;> omega
        have : k.castSucc.predAbove ∘ (k.castSucc.succ.succAbove k.castSucc).succAbove = id := by
          funext l
          ext
          simp only [Function.comp, sA_val, pA_val, Fin.val_castSucc, Fin.val_succ, id]
          have := l.2
          split_ifs <;> omega
        rw [this, E.res_id, if_pos rfl, hv, smul_add, Fin.val_castSucc]
        abel
      · have hv : (k.castSucc.succ.succAbove j : ℕ) = j + 1 := by
          simp only [sA_val, Fin.val_succ, Fin.val_castSucc]
          split_ifs <;> omega
        have : k.castSucc.predAbove ∘ (k.castSucc.succ.succAbove j).succAbove
            = j.succAbove ∘ k.predAbove := by
          funext l
          ext
          simp only [Function.comp, sA_val, pA_val, Fin.val_castSucc, Fin.val_succ]
          have := l.2
          split_ifs <;> omega
        rw [this, ← E.res_comp, if_neg (by rintro rfl; simp at hj), hv, pow_succ, add_zero]
        show _ • G j = _
        rw [mul_neg_one, neg_smul]
    rw [Finset.sum_congr rfl fun j _ => e2 j, e1, Finset.sum_add_distrib, Finset.sum_neg_distrib, hG]
    simp only [Fin.val_succ, Fin.val_castSucc, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      pow_succ, smul_add]
    simp
  have := bd_zsmul ((-1 : ℤ) ^ (k : ℕ)) ⟨_, key⟩
  rwa [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul] at this

/-- normalization of cycles -/
theorem norm {n : ℕ} (x : E.obj (n + 1)) (hx : E.d n x = 0) :
    ∃ y, E.bd (n + 1) (x - y) ∧ ∀ i : Fin (n + 1), E.res i.succAbove y = 0 := by
  have key : ∀ k ≤ n, ∃ y, E.bd (n + 1) (x - y) ∧ E.d n y = 0 ∧
      ∀ i : Fin (n + 1), (i : ℕ) < k → E.res i.succAbove y = 0 := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨x, by rw [sub_self]; exact bd_zero _, hx, fun i hi => absurd hi (by omega)⟩
    | succ k ih =>
      intro hk
      obtain ⟨y, h1, h2, h3⟩ := ih (by omega)
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      let k' : Fin (m + 1) := ⟨k, by omega⟩
      have hb := norm_step y h2 k' h3
      refine ⟨y - E.res k'.predAbove (E.res k'.castSucc.succAbove y), ?_, ?_, ?_⟩
      · have := bd_add h1 hb
        convert this using 1
        abel
      · rw [map_sub, h2, show E.d (m + 1) _ = 0 from bd_cy hb, sub_zero]
      · intro i hi
        rw [map_sub, E.res_comp i.succAbove]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
        · rw [h3 i hi, zero_sub, neg_eq_zero, E.res_comp]
          refine res_ns' y h3 _ i hi ?_
          intro l
          have := l.2
          simp only [Function.comp, ne_eq, Fin.ext_iff, sA_val, pA_val, Fin.val_castSucc, k']
          split_ifs <;> omega
        · have hi' : i = k'.castSucc := Fin.ext hi
          subst hi'
          have : k'.predAbove ∘ k'.castSucc.succAbove = id := by
            funext l
            ext
            simp only [Function.comp, sA_val, pA_val, Fin.val_castSucc, id]
            have := l.2
            split_ifs <;> omega
          rw [this, E.res_id, sub_self]
  obtain ⟨y, h1, h2, h3⟩ := key n le_rfl
  refine ⟨y, h1, fun i => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp i.2 with hi | hi
  · exact h3 i hi
  · rw [E.d_apply, Finset.sum_eq_single i (fun j _ hj => by
      rw [h3 j (by have := j.2; have : (j : ℕ) ≠ i := fun h => hj (Fin.ext h); omega), smul_zero])
      (fun h => absurd (Finset.mem_univ _) h)] at h2
    have := congrArg (fun z => (-1 : ℤ) ^ (i : ℕ) • z) h2
    simpa only [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul, smul_zero] using this

end AF

/-- short exact sequences -/
structure SE (H E Q : AF) where
  i : AH H E
  p : AH E Q
  inj : ∀ n x, i.app n x = 0 → x = 0
  ex : ∀ n x, p.app n x = 0 → ∃ y, i.app n y = x
  pi : ∀ n x, p.app n (i.app n x) = 0
  sur : ∀ n, Function.Surjective (p.app n)

namespace SE
variable {H E Q : AF} (S : SE H E Q)
include S

theorem cy_of {n : ℕ} {y : H.obj n} (h : E.cy n (S.i.app n y)) : H.cy n y := by
  cases n
  · trivial
  · refine S.inj _ _ ?_
    rw [S.i.d]
    exact h

theorem con {n : ℕ} (x : Q.obj (n + 1)) (hx : Q.d n x = 0) :
    ∃ e y, S.p.app (n + 1) e = x ∧ S.i.app n y = E.d n e ∧ H.cy n y := by
  obtain ⟨e, rfl⟩ := S.sur _ x
  obtain ⟨y, hy⟩ := S.ex _ (E.d n e) (by rw [S.p.d, hx])
  exact ⟨e, y, rfl, hy, S.cy_of (by rw [hy]; exact AF.bd_cy ⟨e, rfl⟩)⟩

theorem acQ0 (h : Ac E 0) : Ac Q 0 := by
  intro x _
  obtain ⟨e, rfl⟩ := S.sur _ x
  exact S.p.bd (h e trivial)

theorem acQ {n : ℕ} (h : Ac E (n + 1)) (h' : Ac H n) : Ac Q (n + 1) := by
  intro x hx
  obtain ⟨e, y, rfl, h1, h2⟩ := S.con x hx
  obtain ⟨z, rfl⟩ := h' y h2
  have : E.bd (n + 1) (e - S.i.app _ z) := h _ (by
    show E.d n _ = 0
    rw [map_sub, ← h1, S.i.d, sub_self])
  have := S.p.bd this
  rwa [map_sub, S.pi, sub_zero] at this

theorem acH {n : ℕ} (h : Ac Q (n + 1)) (h' : Ac E n) : Ac H n := by
  intro y hy
  obtain ⟨z, hz⟩ := h' _ (S.i.cy hy)
  obtain ⟨w, hw⟩ := h (S.p.app _ z) (by
    show Q.d n _ = 0
    rw [← S.p.d, hz, S.pi])
  obtain ⟨w, rfl⟩ := S.sur _ w
  obtain ⟨v, hv⟩ := S.ex _ (z - E.d _ w) (by rw [map_sub, S.p.d, hw, sub_self])
  refine ⟨v, ?_⟩
  rw [← sub_eq_zero]
  refine S.inj _ _ ?_
  rw [map_sub, S.i.d, hv, map_sub, E.dd, sub_zero, hz, sub_self]

end SE

/-- products of T - 2^b -/
def Op {E : AF} (T : AH E E) : List ℕ → AH E E
  | [] => AH.one E
  | b :: l => (Op T l).comp (T.add (AH.smul (-2 ^ b) (AH.one E)))

section
variable {E F : AF} (T : AH E E) (U : AH F F)

theorem Op_nil {n : ℕ} (x : E.obj n) : (Op T []).app n x = x := rfl

theorem Op_cons (b : ℕ) (l : List ℕ) {n : ℕ} (x : E.obj n) :
    (Op T (b :: l)).app n x = (Op T l).app n (T.app n x - (2 ^ b : ℤ) • x) := by
  show (Op T l).app n (T.app n x + (-2 ^ b : ℤ) • x) = _
  rw [neg_smul, ← sub_eq_add_neg]

theorem Op_map (φ : AH E F) (h : ∀ n x, φ.app n (T.app n x) = U.app n (φ.app n x)) (l : List ℕ)
    {n : ℕ} (x : E.obj n) : φ.app n ((Op T l).app n x) = (Op U l).app n (φ.app n x) := by
  induction l generalizing x with
  | nil => rfl
  | cons b l ih => rw [Op_cons, Op_cons, ih, map_sub, map_zsmul, h]

theorem Op_append (l l' : List ℕ) {n : ℕ} (x : E.obj n) :
    (Op T (l ++ l')).app n x = (Op T l').app n ((Op T l).app n x) := by
  induction l generalizing x with
  | nil => rfl
  | cons b l ih => rw [List.cons_append, Op_cons, Op_cons, ih]

theorem Op_comm (l l' : List ℕ) {n : ℕ} (x : E.obj n) :
    (Op T l').app n ((Op T l).app n x) = (Op T l).app n ((Op T l').app n x) :=
  Op_map T T (Op T l') (fun n x => (Op_map T T T (fun _ _ => rfl) l' x).symm) l x

/-- weights at least k -/
def Cl (k n : ℕ) (x : E.obj n) : Prop :=
  ∃ l : List ℕ, (∀ b ∈ l, k ≤ b) ∧ E.bd n ((Op T l).app n x)

variable {T}

theorem Cl.of_bd {k n : ℕ} {x : E.obj n} (h : E.bd n x) : Cl T k n x := ⟨[], by simp, h⟩

theorem Cl.mono {k k' n : ℕ} (hk : k' ≤ k) {x : E.obj n} (h : Cl T k n x) : Cl T k' n x :=
  h.imp fun l hl => ⟨fun b hb => hk.trans (hl.1 b hb), hl.2⟩

theorem Cl.add {k n : ℕ} {x y : E.obj n} (hx : Cl T k n x) (hy : Cl T k n y) :
    Cl T k n (x + y) := by
  obtain ⟨l, h1, h2⟩ := hx
  obtain ⟨l', h1', h2'⟩ := hy
  refine ⟨l ++ l', fun b hb => (List.mem_append.mp hb).elim (h1 b) (h1' b), ?_⟩
  rw [Op_append, map_add, map_add, Op_comm T l l' y]
  exact AF.bd_add ((Op T l').bd h2) ((Op T l).bd h2')

theorem Cl.zsmul {k n : ℕ} (m : ℤ) {x : E.obj n} (hx : Cl T k n x) : Cl T k n (m • x) := by
  obtain ⟨l, h1, h2⟩ := hx
  exact ⟨l, h1, by rw [map_zsmul]; exact AF.bd_zsmul _ h2⟩

theorem Cl.map {U : AH F F} (φ : AH E F) (h : ∀ n x, φ.app n (T.app n x) = U.app n (φ.app n x))
    {k n : ℕ} {x : E.obj n} (hx : Cl T k n x) : Cl U k n (φ.app n x) := by
  obtain ⟨l, h1, h2⟩ := hx
  exact ⟨l, h1, by rw [← Op_map T U φ h]; exact φ.bd h2⟩

theorem Cl.op {k n : ℕ} {x : E.obj n} (l : List ℕ) (hl : ∀ b ∈ l, k ≤ b)
    (h : Cl T k n ((Op T l).app n x)) : Cl T k n x := by
  obtain ⟨l', h1, h2⟩ := h
  exact ⟨l ++ l', fun b hb => (List.mem_append.mp hb).elim (hl b) (h1 b),
    by rw [Op_append]; exact h2⟩

theorem Cl.step {k n : ℕ} {x : E.obj n} (b : ℕ) (hb : k ≤ b)
    (h : Cl T k n (T.app n x - (2 ^ b : ℤ) • x)) : Cl T k n x :=
  Cl.op [b] (by simpa using hb) (by rw [Op_cons]; exact h)

end

theorem SE.clQ {H E Q : AF} (S : SE H E Q) {TH : AH H H} {TE : AH E E} {TQ : AH Q Q}
    (hi : ∀ n x, S.i.app n (TH.app n x) = TE.app n (S.i.app n x))
    (hp : ∀ n x, S.p.app n (TE.app n x) = TQ.app n (S.p.app n x)) {k n : ℕ}
    (hE : ∀ x, E.d n x = 0 → Cl TE k (n + 1) x) (hH : ∀ y, H.cy n y → Cl TH k n y)
    (x : Q.obj (n + 1)) (hx : Q.d n x = 0) : Cl TQ k (n + 1) x := by
  obtain ⟨e, y, rfl, h1, h2⟩ := S.con x hx
  obtain ⟨l, hl, z, hz⟩ := hH y h2
  refine Cl.op l hl ?_
  have := hE ((Op TE l).app _ e - S.i.app _ z) (by
    rw [map_sub, ← (Op TE l).d, ← S.i.d, hz, ← h1, Op_map TH TE S.i hi, sub_self])
  have := this.map S.p hp
  rwa [map_sub, S.pi, sub_zero, Op_map TE TQ S.p hp] at this

end OMA.Hm

end MoD2

section MoD3

noncomputable section

namespace OMA.Hm

open Finsupp

/-- free coefficients -/
abbrev Fr (Y : PT) (E : AF) : AF where
  obj n := Y.obj n →₀ E.obj n
  grp n := inferInstance
  res f := liftAddHom fun y => (singleAddHom (Y.res f y)).comp (E.res f)
  res_id x := by
    refine DFunLike.congr_fun (f := liftAddHom _) (g := AddMonoidHom.id _) ?_ x
    refine addHom_ext fun y e => ?_
    simp [E.res_id, Y.res_id]
  res_comp {m n k} f g x := by
    induction x using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | single y e => simp [E.res_comp, Y.res_comp]

theorem Fr.res_single (Y : PT) (E : AF) {m n : ℕ} (f : Fin m → Fin n) (y : Y.obj n) (e : E.obj n) :
    (Fr Y E).res f (single y e) = single (Y.res f y) (E.res f e) := by
  simp

/-- maps out of the free object -/
def Fr.lift {Y : PT} {E F : AF} (l : ∀ n, Y.obj n → E.obj n →+ F.obj n)
    (h : ∀ {m n : ℕ} (f : Fin m → Fin n) (y : Y.obj n) (e : E.obj n),
      l m (Y.res f y) (E.res f e) = F.res f (l n y e)) : AH (Fr Y E) F where
  app n := liftAddHom (l n)
  nat {m n} f x := by
    refine DFunLike.congr_fun (f := (liftAddHom (l m)).comp ((Fr Y E).res f))
      (g := (F.res f).comp (liftAddHom (l n))) ?_ x
    refine addHom_ext fun y e => ?_
    simp [h]

theorem Fr.lift_single {Y : PT} {E F : AF} (l : ∀ n, Y.obj n → E.obj n →+ F.obj n) (h) {n : ℕ}
    (y : Y.obj n) (e : E.obj n) :
    (Fr.lift (F := F) l h).app n (single y e : (Fr Y E).obj n) = l n y e := by
  simp [Fr.lift]

theorem Fr.ext {Y : PT} {E : AF} {n : ℕ} {A : Type*} [AddMonoid A] {φ ψ : (Fr Y E).obj n →+ A}
    (h : ∀ y e, φ (single y e) = ψ (single y e)) (x) : φ x = ψ x :=
  DFunLike.congr_fun (addHom_ext h) x

/-- the sum map -/
def Fr.su (Y : PT) (E : AF) : AH (Fr Y E) E := Fr.lift (fun _ _ => AddMonoidHom.id _) fun _ _ _ => rfl

theorem Fr.su_single {Y : PT} {E : AF} {n : ℕ} (y : Y.obj n) (e : E.obj n) :
    (Fr.su Y E).app n (single y e : (Fr Y E).obj n) = e := Fr.lift_single _ _ _ _

/-- kernels -/
abbrev Ker {E F : AF} (φ : AH E F) : AF where
  obj n := (φ.app n).ker
  grp n := inferInstance
  res f := ((E.res f).comp (AddSubgroup.subtype _)).codRestrict _ fun x => by
    show φ.app _ (E.res f x.1) = 0
    rw [φ.nat, show φ.app _ x.1 = 0 from x.2, map_zero]
  res_id x := Subtype.ext (E.res_id _)
  res_comp f g x := Subtype.ext (E.res_comp f g _)

/-- inclusion of the kernel -/
def Ker.i {E F : AF} (φ : AH E F) : AH (Ker φ) E := ⟨fun _ => AddSubgroup.subtype _, fun _ _ => rfl⟩

theorem Ker.se {E F : AF} (φ : AH E F) (h : ∀ n, Function.Surjective (φ.app n)) :
    ∃ S : SE (Ker φ) E F, S.i = Ker.i φ ∧ S.p = φ :=
  ⟨⟨Ker.i φ, φ, fun _ _ h => Subtype.ext h, fun _ x hx => ⟨⟨x, hx⟩, rfl⟩, fun _ x => x.2, h⟩, rfl, rfl⟩

theorem ac_of_PH {E : AF} (P : PH E) (h1 : ∀ {n} (x : E.obj n), P.H (fun _ => true) x = 0)
    (h0 : ∀ {n} (x : E.obj n), P.H (fun _ => false) x = x) (n : ℕ) : Ac E n := by
  intro x hx
  have := AF.bd_neg (P.htpy x hx)
  rwa [h1, h0, zero_sub, neg_neg] at this

section reduced
variable (K : AF) (E : AF)

/-- reduced coefficients -/
def S : AF := Ker (Fr.su K.pt E)

/-- inclusion -/
def S.i : AH (S K E) (Fr K.pt E) := Ker.i _

variable {K E}

theorem S.i_inj {n : ℕ} {x y : (S K E).obj n} (h : (S.i K E).app n x = (S.i K E).app n y) : x = y :=
  Subtype.ext h

theorem S.su_i {n : ℕ} (x : (S K E).obj n) : (Fr.su K.pt E).app n ((S.i K E).app n x) = 0 := x.2

/-- generators -/
def S.mk {n : ℕ} (a : K.obj n) : E.obj n →+ (S K E).obj n :=
  ((singleAddHom a : E.obj n →+ (Fr K.pt E).obj n)
    - (singleAddHom 0 : E.obj n →+ (Fr K.pt E).obj n)).codRestrict _ fun e => by
      show (Fr.su K.pt E).app n ((single a e : (Fr K.pt E).obj n) - (single 0 e : (Fr K.pt E).obj n)) = 0
      rw [map_sub, Fr.su_single, Fr.su_single, sub_self]

theorem S.i_mk {n : ℕ} (a : K.obj n) (e : E.obj n) :
    (S.i K E).app n (S.mk a e) = (single a e : (Fr K.pt E).obj n) - (single 0 e : (Fr K.pt E).obj n) := rfl

theorem S.mk_zero {n : ℕ} (e : E.obj n) : S.mk (K := K) 0 e = 0 :=
  S.i_inj (by rw [S.i_mk, sub_self, map_zero])

theorem S.res_mk {m n : ℕ} (f : Fin m → Fin n) (a : K.obj n) (e : E.obj n) :
    (S K E).res f (S.mk a e) = S.mk (K.res f a) (E.res f e) := by
  refine S.i_inj ?_
  rw [(S.i K E).nat, S.i_mk, S.i_mk, map_sub, Fr.res_single, Fr.res_single]
  congr 2
  exact map_zero _

/-- projection -/
def S.pr {n : ℕ} : (Fr K.pt E).obj n →+ (S K E).obj n := liftAddHom fun a => S.mk a

theorem S.pr_single {n : ℕ} (a : K.obj n) (e : E.obj n) :
    S.pr (single a e : (Fr K.pt E).obj n) = S.mk a e := by simp [S.pr]

theorem S.i_pr {n : ℕ} (x : (Fr K.pt E).obj n) : (S.i K E).app n (S.pr x)
    = x - (single 0 ((Fr.su K.pt E).app n x) : (Fr K.pt E).obj n) := by
  refine Fr.ext (φ := ((S.i K E).app n).comp S.pr) (ψ := AddMonoidHom.id _ -
    (singleAddHom (0 : K.obj n) : E.obj n →+ (Fr K.pt E).obj n).comp ((Fr.su K.pt E).app n)) ?_ x
  intro a e
  show (S.i K E).app n (S.pr _) = (single a e : (Fr K.pt E).obj n) - single 0 ((Fr.su K.pt E).app n _)
  rw [S.pr_single, S.i_mk, Fr.su_single]

theorem S.pr_i {n : ℕ} (x : (S K E).obj n) : S.pr ((S.i K E).app n x) = x := by
  refine S.i_inj ?_
  rw [S.i_pr, S.su_i, single_zero, sub_zero]

theorem S.ext {n : ℕ} {A : Type*} [AddMonoid A] {φ ψ : (S K E).obj n →+ A}
    (h : ∀ a e, φ (S.mk a e) = ψ (S.mk a e)) (x) : φ x = ψ x := by
  rw [← S.pr_i x]
  refine Fr.ext (φ := φ.comp S.pr) (ψ := ψ.comp S.pr) (fun a e => ?_) _
  show φ (S.pr _) = ψ (S.pr _)
  rw [S.pr_single, h]

theorem S.ind {n : ℕ} {p : (S K E).obj n → Prop} (h0 : p 0) (ha : ∀ x y, p x → p y → p (x + y))
    (h : ∀ a e, p (S.mk a e)) (x) : p x := by
  rw [← S.pr_i x]
  induction (S.i K E).app n x using Finsupp.induction_linear with
  | zero => rwa [map_zero]
  | add x y hx hy => rw [map_add]; exact ha _ _ hx hy
  | single a e => rw [S.pr_single]; exact h a e

/-- level maps out of the reduced object -/
def S.lv {n : ℕ} {A : Type*} [AddCommGroup A] (l : K.obj n → E.obj n →+ A) : (S K E).obj n →+ A :=
  (liftAddHom l : (Fr K.pt E).obj n →+ A).comp ((S.i K E).app n)

theorem S.lv_mk {n : ℕ} {A : Type*} [AddCommGroup A] (l : K.obj n → E.obj n →+ A) (a : K.obj n)
    (e : E.obj n) : S.lv l (S.mk a e) = l a e - l 0 e := by
  show liftAddHom l ((single a e : (Fr K.pt E).obj n) - (single 0 e : (Fr K.pt E).obj n)) = _
  rw [map_sub, liftAddHom_apply_single, liftAddHom_apply_single]

/-- maps out of the reduced object -/
def S.lift {F : AF} (l : ∀ n, K.obj n → E.obj n →+ F.obj n)
    (h : ∀ {m n : ℕ} (f : Fin m → Fin n) (y : K.obj n) (e : E.obj n),
      l m (K.res f y) (E.res f e) = F.res f (l n y e)) : AH (S K E) F where
  app n := S.lv (l n)
  nat {m n} f x := by
    refine S.ext (φ := (S.lv (l m)).comp ((S K E).res f)) (ψ := (F.res f).comp (S.lv (l n))) ?_ x
    intro a e
    show S.lv (l m) ((S K E).res f _) = F.res f (S.lv (l n) _)
    rw [S.res_mk, S.lv_mk, S.lv_mk, map_sub, h, ← h f 0, map_zero]

theorem S.lift_mk {F : AF} (l : ∀ n, K.obj n → E.obj n →+ F.obj n) (h) {n : ℕ} (a : K.obj n)
    (e : E.obj n) : (S.lift (F := F) l h).app n (S.mk a e) = l n a e - l n 0 e := S.lv_mk _ _ _

/-- functoriality -/
def S.mp {K' F : AF} (κ : AH K K') (φ : AH E F) : AH (S K E) (S K' F) :=
  S.lift (fun n a => (S.mk (κ.app n a)).comp (φ.app n)) fun f y e => by
    show S.mk _ (φ.app _ _) = (S K' F).res f (S.mk _ (φ.app _ _))
    rw [S.res_mk, κ.nat, φ.nat]

theorem S.mp_mk {K' F : AF} (κ : AH K K') (φ : AH E F) {n : ℕ} (a : K.obj n) (e : E.obj n) :
    (S.mp κ φ).app n (S.mk a e) = S.mk (κ.app n a) (φ.app n e) := by
  refine (S.lift_mk _ _ _ _).trans ?_
  show S.mk _ (φ.app _ _) - S.mk _ (φ.app _ _) = _
  rw [map_zero, S.mk_zero, sub_zero]

theorem S.mp_val {F : AF} (φ : AH E F) {n : ℕ} (x : (S K E).obj n) (a : K.obj n) :
    ((S.i K F).app n ((S.mp (AH.one K) φ).app n x) : K.obj n →₀ F.obj n) a
      = φ.app n (((S.i K E).app n x : K.obj n →₀ E.obj n) a) := by
  classical
  induction x using S.ind with
  | h0 => rw [map_zero, map_zero, map_zero]; exact (map_zero _).symm
  | ha x y hx hy =>
    rw [map_add, map_add, map_add]
    refine (congrArg₂ (· + ·) hx hy).trans (map_add _ _ _).symm
  | h b e =>
    rw [S.mp_mk, S.i_mk, S.i_mk]
    show (single b (φ.app n e) - single 0 (φ.app n e) : K.obj n →₀ F.obj n) a
      = φ.app n ((single b e - single 0 e : K.obj n →₀ E.obj n) a)
    rw [Finsupp.sub_apply, Finsupp.sub_apply, map_sub, single_apply, single_apply, single_apply,
      single_apply]
    split_ifs <;> simp

theorem S.val_ext {n : ℕ} {x y : (S K E).obj n}
    (h : ∀ a, ((S.i K E).app n x : K.obj n →₀ E.obj n) a = ((S.i K E).app n y : K.obj n →₀ E.obj n) a) :
    x = y := S.i_inj (Finsupp.ext h)

/-- exactness -/
theorem S.se {H Q : AF} (T : SE H E Q) :
    ∃ T' : SE (S K H) (S K E) (S K Q), T'.i = S.mp (AH.one K) T.i ∧ T'.p = S.mp (AH.one K) T.p := by
  have hs : ∀ n, Function.Surjective ((S.mp (AH.one K) T.p).app n) := by
    intro n x
    induction x using S.ind with
    | h0 => exact ⟨0, map_zero _⟩
    | ha x y hx hy =>
      obtain ⟨x, rfl⟩ := hx; obtain ⟨y, rfl⟩ := hy
      exact ⟨x + y, map_add _ _ _⟩
    | h a e =>
      obtain ⟨e, rfl⟩ := T.sur _ e
      exact ⟨S.mk a e, S.mp_mk _ _ _ _⟩
  refine ⟨⟨S.mp (AH.one K) T.i, S.mp (AH.one K) T.p, ?_, ?_, ?_, hs⟩, rfl, rfl⟩
  · intro n x hx
    refine S.val_ext fun a => ?_
    rw [map_zero]
    refine T.inj n _ ?_
    rw [← S.mp_val, hx, map_zero]
    rfl
  · intro n x hx
    have h1 : ∀ a, T.p.app n (((S.i K E).app n x : K.obj n →₀ E.obj n) a) = 0 := by
      intro a
      rw [← S.mp_val, hx, map_zero]
      rfl
    choose y hy using fun a => T.ex n _ (h1 a)
    refine ⟨((S.i K E).app n x : K.obj n →₀ E.obj n).sum fun a _ => S.mk a (y a), ?_⟩
    conv_rhs => rw [← S.pr_i x, S.pr, liftAddHom_apply]
    rw [Finsupp.sum, map_sum, Finsupp.sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [S.mp_mk, hy]
    rfl
  · intro n x
    refine S.val_ext fun a => ?_
    rw [S.mp_val, S.mp_val, T.pi, map_zero]
    rfl

/-- homotopies in the coefficients -/
def S.ph (P : PH E) : PH (S K E) where
  H {n} θ := S.lv fun a => (S.mk a).comp (P.H θ)
  nat {m n} f θ x := by
    refine S.ext (φ := ((S K E).res f).comp (S.lv fun a => (S.mk a).comp (P.H θ)))
      (ψ := (S.lv fun a => (S.mk a).comp (P.H (θ ∘ f))).comp ((S K E).res f)) ?_ x
    intro a e
    show (S K E).res f (S.lv _ (S.mk a e)) = S.lv _ ((S K E).res f (S.mk a e))
    rw [S.lv_mk, S.res_mk, S.lv_mk]
    show (S K E).res f (S.mk a (P.H θ e) - S.mk 0 (P.H θ e)) = S.mk _ (P.H _ _) - S.mk 0 (P.H _ _)
    rw [S.mk_zero, S.mk_zero, sub_zero, sub_zero, S.res_mk, P.nat]

theorem S.ph_mk (P : PH E) {n : ℕ} (θ : Fin n → Bool) (a : K.obj n) (e : E.obj n) :
    (S.ph (K := K) P).H θ (S.mk a e) = S.mk a (P.H θ e) := by
  refine (S.lv_mk _ _ _).trans ?_
  show S.mk a (P.H θ e) - S.mk 0 (P.H θ e) = _
  rw [S.mk_zero, sub_zero]

theorem S.ac_of_PH (P : PH E) (h1 : ∀ {n} (x : E.obj n), P.H (fun _ => true) x = 0)
    (h0 : ∀ {n} (x : E.obj n), P.H (fun _ => false) x = x) (n : ℕ) : Ac (S K E) n := by
  refine OMA.Hm.ac_of_PH (S.ph P) (fun x => ?_) (fun x => ?_) n
  · refine S.ext (φ := (S.ph P).H _) (ψ := 0) (fun a e => ?_) x
    rw [S.ph_mk, h1, map_zero]
    rfl
  · refine S.ext (φ := (S.ph P).H _) (ψ := AddMonoidHom.id _) (fun a e => ?_) x
    rw [S.ph_mk, h0]
    rfl

end reduced

end OMA.Hm

end

end MoD3

section MoD4

noncomputable section

namespace OMA.Hm

open Finsupp

/-- constant functor -/
abbrev Cst (A : Type) [AddCommGroup A] : AF where
  obj _ := A
  grp _ := inferInstance
  res _ := AddMonoidHom.id _
  res_id _ := rfl
  res_comp _ _ _ := rfl

/-- cone of a map -/
def cn {m n : ℕ} (f : Fin m → Fin n) : Fin (m + 1) → Fin (n + 1) := Fin.cons 0 (Fin.succ ∘ f)

theorem cn_id {n : ℕ} : cn (id : Fin n → Fin n) = id := by
  funext k
  refine Fin.cases rfl (fun i => ?_) k
  rfl

theorem cn_comp {m n k : ℕ} (f : Fin m → Fin n) (g : Fin n → Fin k) : cn g ∘ cn f = cn (g ∘ f) := by
  funext l
  refine Fin.cases rfl (fun i => ?_) l
  rfl

/-- shifted functor -/
abbrev Dec (E : AF) : AF where
  obj n := E.obj (n + 1)
  grp n := inferInstance
  res f := E.res (cn f)
  res_id x := by rw [cn_id, E.res_id]
  res_comp f g x := by rw [E.res_comp, cn_comp]

/-- vertex -/
def Dec.v (E : AF) : AH (Dec E) (Cst (E.obj 1)) where
  app n := E.res (fun _ => 0)
  nat f x := by
    show E.res _ (E.res (cn f) x) = E.res _ x
    rw [E.res_comp]
    rfl

/-- path object -/
abbrev Pa (E : AF) : AF := Ker (Dec.v E)

/-- end point -/
def Pa.p (E : AF) : AH (Pa E) E where
  app n := (E.res Fin.succ).comp (AddSubgroup.subtype _)
  nat f x := by
    show E.res Fin.succ (E.res (cn f) x.1) = E.res f (E.res Fin.succ x.1)
    rw [E.res_comp, E.res_comp]
    rfl

/-- contraction map -/
def ct {n : ℕ} (θ : Fin n → Bool) : Fin (n + 1) → Fin (n + 1) :=
  Fin.cons 0 fun i => if θ i then 0 else i.succ

theorem ct_cn {m n : ℕ} (f : Fin m → Fin n) (θ : Fin n → Bool) : ct θ ∘ cn f = cn f ∘ ct (θ ∘ f) := by
  funext l
  refine Fin.cases rfl (fun i => ?_) l
  show (if θ (f i) then (0 : Fin (n + 1)) else (f i).succ)
    = cn f (if θ (f i) then (0 : Fin (m + 1)) else i.succ)
  split_ifs <;> rfl

/-- contraction of the path object -/
def Pa.ph (E : AF) : PH (Pa E) where
  H {n} θ := ((E.res (ct θ)).comp (AddSubgroup.subtype _)).codRestrict _ fun x => by
    show E.res (fun _ => 0) (E.res (ct θ) x.1) = 0
    rw [E.res_comp]
    exact x.2
  nat f θ x := by
    refine Subtype.ext ?_
    show E.res (cn f) (E.res (ct θ) x.1) = E.res (ct (θ ∘ f)) (E.res (cn f) x.1)
    rw [E.res_comp, E.res_comp, ct_cn]

theorem Pa.ph1 (E : AF) {n : ℕ} (x : (Pa E).obj n) : (Pa.ph E).H (fun _ => true) x = 0 := by
  refine Subtype.ext ?_
  show E.res (ct _) x.1 = 0
  have : ct (fun _ : Fin n => true) = (fun _ : Fin 1 => (0 : Fin (n + 1))) ∘ fun _ => 0 := by
    funext l
    refine Fin.cases rfl (fun i => ?_) l
    rfl
  rw [this, ← E.res_comp, show E.res (fun _ => 0) x.1 = 0 from x.2, map_zero]

theorem Pa.ph0 (E : AF) {n : ℕ} (x : (Pa E).obj n) : (Pa.ph E).H (fun _ => false) x = x := by
  refine Subtype.ext ?_
  show E.res (ct _) x.1 = x.1
  have : ct (fun _ : Fin n => false) = id := by
    funext l
    refine Fin.cases rfl (fun i => ?_) l
    rfl
  rw [this, E.res_id]

theorem d_one (E : AF) (x : E.obj 2) :
    E.d 1 x = E.res (fun _ => 1) x - E.res (fun _ => 0) x := by
  rw [E.d_apply, Fin.sum_univ_two]
  have h0 : Fin.succAbove (0 : Fin 2) = fun _ : Fin 1 => 1 := by funext i; fin_cases i; rfl
  have h1 : Fin.succAbove (1 : Fin 2) = fun _ : Fin 1 => 0 := by funext i; fin_cases i; rfl
  rw [h0, h1]
  simp [sub_eq_add_neg]

theorem Pa.sur (E : AF) (h0 : Subsingleton (E.obj 0)) (h : Ac E 1) (n : ℕ) :
    Function.Surjective ((Pa.p E).app n) := by
  intro e
  cases n with
  | zero => exact ⟨0, Subsingleton.elim _ _⟩
  | succ n =>
    obtain ⟨u, hu⟩ := h (E.res (fun _ => 0) e) (Subsingleton.elim (α := E.obj 0) _ _)
    rw [d_one] at hu
    let w : E.obj (n + 1 + 1) := E.res (Fin.cons 0 id) e
      + (E.res (Fin.cons 0 fun _ => 1) u - E.res (fun _ => 1) u)
    refine ⟨⟨w, ?_⟩, ?_⟩
    · show E.res (fun _ => 0) w = 0
      rw [map_add, map_sub, E.res_comp, E.res_comp, E.res_comp]
      have : E.res (fun _ => 0) e = E.res (fun _ => 1) u - E.res (fun _ => 0) u := hu.symm
      show E.res (fun _ => 0) e + (E.res (fun _ => 0) u - E.res (fun _ => 1) u) = 0
      rw [this]
      abel
    · show E.res Fin.succ w = e
      rw [map_add, map_sub, E.res_comp, E.res_comp, E.res_comp]
      show E.res id e + (E.res (fun _ => 1) u - E.res (fun _ => 1) u) = e
      rw [E.res_id, sub_self, add_zero]

/-- connected functors -/
structure Cn (K : AF) : Prop where
  z : Subsingleton (K.obj 0)
  c : ∀ a : K.obj 1, ∃ γ : K.obj 2, K.res (fun _ : Fin 1 => 0) γ = 0 ∧ K.res (fun _ : Fin 1 => 1) γ = a

section
variable {K : AF} (hK : Cn K)
include hK

theorem S.z (E : AF) : Subsingleton ((S K E).obj 0) := by
  have : ∀ x : (S K E).obj 0, x = 0 := by
    intro x
    refine S.ext (φ := AddMonoidHom.id _) (ψ := 0) (fun a e => ?_) x
    show S.mk a e = 0
    rw [hK.z.elim a 0, S.mk_zero]
  exact ⟨fun x y => (this x).trans (this y).symm⟩

theorem S.ac0 (E : AF) : Ac (S K E) 0 := fun x _ => ⟨0, (S.z hK E).elim _ _⟩

theorem S.ac1 (E : AF) : Ac (S K E) 1 := by
  have : ∀ x : (S K E).obj 1, (S K E).bd 1 x := by
    intro x
    induction x using S.ind with
    | h0 => exact AF.bd_zero _
    | ha x y hx hy => exact AF.bd_add hx hy
    | h a e =>
      obtain ⟨γ, h0, h1⟩ := hK.c a
      refine ⟨S.mk γ (E.res (fun _ => 0) e), ?_⟩
      have h2 : ∀ i : Fin 2, E.res (fun _ : Fin 1 => i) (E.res (fun _ : Fin 2 => (0 : Fin 1)) e) = e := by
        intro i
        rw [E.res_comp]
        conv_rhs => rw [← E.res_id e]
        congr 2
        funext i
        exact Subsingleton.elim _ _
      rw [d_one, S.res_mk, S.res_mk, h0, h1, S.mk_zero, sub_zero, h2]
  exact fun x _ => this x

theorem S.conn (j : ℕ) : ∀ (E : AF) (h0 : Subsingleton (E.obj 0)) (h : ∀ n ≤ j, Ac E n),
    ∀ n ≤ j + 1, Ac (S K E) n := by
  induction j with
  | zero =>
    intro E h0 h n hn
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
    · exact S.ac0 hK E
    · exact S.ac1 hK E
  | succ j ih =>
    intro E h0 h n hn
    cases n with
    | zero => exact S.ac0 hK E
    | succ n =>
      obtain ⟨T, hT1, hT2⟩ := Ker.se (Pa.p E) (Pa.sur E h0 (h 1 (by omega)))
      have hP : ∀ n, Ac (Pa E) n := _root_.OMA.Hm.ac_of_PH (Pa.ph E) (Pa.ph1 E) (Pa.ph0 E)
      have hz : Subsingleton ((Ker (Pa.p E)).obj 0) := by
        have : ∀ x : (Ker (Pa.p E)).obj 0, x = 0 := by
          intro x
          refine Subtype.ext (Subtype.ext ?_)
          have h2 : E.res (fun _ => 0) x.1.1 = 0 := x.1.2
          have h3 : (fun _ : Fin 1 => (0 : Fin 1)) = id := by funext i; exact Subsingleton.elim _ _
          rw [h3, E.res_id] at h2
          exact h2
        exact ⟨fun x y => (this x).trans (this y).symm⟩
      have hO : ∀ n ≤ j, Ac (Ker (Pa.p E)) n := fun n hn => T.acH (h _ (by omega)) (hP n)
      obtain ⟨T', -, -⟩ := S.se (K := K) T
      exact T'.acQ (S.ac_of_PH (Pa.ph E) (Pa.ph1 E) (Pa.ph0 E) _) (ih _ hz hO n (by omega))

end

section weights
variable (K : AF) (E : AF)

/-- multiplication by two -/
def tw : AH K K := (AH.one K).add (AH.one K)

theorem tw_app {n : ℕ} (x : K.obj n) : (tw K).app n x = x + x := rfl

/-- iterated reduced object -/
abbrev Sr : ℕ → AF
  | 0 => E
  | r + 1 => S K (Sr r)

/-- doubling on the iterated object -/
def TT : ∀ r, AH (Sr K E r) (Sr K E r)
  | 0 => AH.one E
  | r + 1 => S.mp (tw K) (TT r)

/-- translation -/
def S.sh {n : ℕ} (a : K.obj n) : (S K E).obj n →+ (S K E).obj n := S.lv fun b => S.mk (a + b)

theorem S.sh_mk {n : ℕ} (a b : K.obj n) (e : E.obj n) :
    S.sh K E a (S.mk b e) = S.mk (a + b) e - S.mk a e := by
  rw [S.sh, S.lv_mk, add_zero]

/-- multiplication -/
def S.mu : AH (S K (S K E)) (S K E) := S.lift (fun _ a => S.sh K E a) fun {m n} f a x => by
  refine S.ext (φ := (S.sh K E (K.res f a)).comp ((S K E).res f))
    (ψ := ((S K E).res f).comp (S.sh K E a)) (fun b e => ?_) x
  show S.sh K E (K.res f a) ((S K E).res f (S.mk b e)) = (S K E).res f (S.sh K E a (S.mk b e))
  rw [S.res_mk, S.sh_mk, S.sh_mk, map_sub, S.res_mk, S.res_mk, map_add]

theorem S.mu_mk {n : ℕ} (a b : K.obj n) (e : E.obj n) :
    (S.mu K E).app n (S.mk a (S.mk b e)) = S.mk (a + b) e - S.mk a e - S.mk b e := by
  rw [S.mu, S.lift_mk, S.sh_mk, S.sh_mk, zero_add, S.mk_zero, sub_zero]

/-- reduced diagonal -/
def S.di : AH (S K E) (S K (S K E)) := S.lift (fun _ a => (S.mk a).comp (S.mk a)) fun f a e => by
  show S.mk _ (S.mk _ _) = (S K (S K E)).res f (S.mk _ (S.mk _ _))
  rw [S.res_mk, S.res_mk]

theorem S.di_mk {n : ℕ} (a : K.obj n) (e : E.obj n) :
    (S.di K E).app n (S.mk a e) = S.mk a (S.mk a e) := by
  refine (S.lift_mk _ _ _ _).trans ?_
  show S.mk a (S.mk a e) - S.mk 0 (S.mk 0 e) = _
  rw [S.mk_zero, sub_zero]

/-- sums of maps through the next stage -/
inductive Fc (r : ℕ) : AH (Sr K E r) (Sr K E r) → Prop
  | zero : Fc r (AH.zero _ _)
  | vu (u : AH (Sr K E r) (Sr K E (r + 1))) (v : AH (Sr K E (r + 1)) (Sr K E r))
      (hv : ∀ n x, v.app n ((TT K E (r + 1)).app n x) = (TT K E r).app n (v.app n x)) :
      Fc r (v.comp u)
  | add (φ ψ) : Fc r φ → Fc r ψ → Fc r (φ.add ψ)

variable {K E}

theorem Fc.up {r : ℕ} {φ : AH (Sr K E r) (Sr K E r)} (h : Fc K E r φ) :
    ∃ φ' : AH (Sr K E (r + 1)) (Sr K E (r + 1)), Fc K E (r + 1) φ' ∧
      ∀ n x, φ'.app n x = (S.mp (AH.one K) φ).app n x := by
  induction h with
  | zero =>
    refine ⟨_, Fc.zero, fun n x => ?_⟩
    refine S.ext (K := K) (φ := 0) (ψ := (S.mp (AH.one K) (AH.zero _ _)).app n) (fun a e => ?_) x
    rw [S.mp_mk]
    exact (map_zero _).symm
  | vu u v hv =>
    refine ⟨_, Fc.vu (K := K) (E := E) (r := r + 1) (S.mp (AH.one K) u) (S.mp (AH.one K) v) ?_,
      fun n x => ?_⟩
    · intro n x
      refine S.ext (K := K) (φ := ((S.mp (AH.one K) v).app n).comp ((TT K E (r + 2)).app n))
        (ψ := ((TT K E (r + 1)).app n).comp ((S.mp (AH.one K) v).app n)) (fun a e => ?_) x
      show (S.mp (AH.one K) v).app n ((S.mp (tw K) (TT K E (r + 1))).app n (S.mk a e))
        = (S.mp (tw K) (TT K E r)).app n ((S.mp (AH.one K) v).app n (S.mk a e))
      rw [S.mp_mk, S.mp_mk, S.mp_mk, S.mp_mk, hv]
      rfl
    · refine S.ext (K := K) (φ := ((S.mp (AH.one K) v).app n).comp ((S.mp (AH.one K) u).app n))
        (ψ := (S.mp (AH.one K) (v.comp u)).app n) (fun a e => ?_) x
      show (S.mp (AH.one K) v).app n ((S.mp (AH.one K) u).app n (S.mk a e)) = _
      rw [S.mp_mk, S.mp_mk, S.mp_mk]
      rfl
  | add φ ψ _ _ ih ih' =>
    obtain ⟨φ', h1, h2⟩ := ih
    obtain ⟨ψ', h1', h2'⟩ := ih'
    refine ⟨_, Fc.add _ _ h1 h1', fun n x => ?_⟩
    show φ'.app n x + ψ'.app n x = _
    rw [h2, h2']
    refine S.ext (K := K) (φ := (S.mp (AH.one K) φ).app n + (S.mp (AH.one K) ψ).app n)
        (ψ := (S.mp (AH.one K) (φ.add ψ)).app n) (fun a e => ?_) x
    show (S.mp (AH.one K) φ).app n (S.mk a e) + (S.mp (AH.one K) ψ).app n (S.mk a e) = _
    rw [S.mp_mk, S.mp_mk, S.mp_mk]
    exact (map_add _ _ _).symm

theorem S.tt_formula {E : AF} (τ φ : AH E E) (k : ℤ) (h : ∀ n x, φ.app n x = τ.app n x - k • x)
    {n : ℕ} (x : (S K E).obj n) :
    (S.mu K _).app n ((S.di K _).app n ((S.mp (AH.one K) τ).app n x))
      + ((S.mp (AH.one K) φ).app n x + (S.mp (AH.one K) φ).app n x)
      = (S.mp (tw K) τ).app n x - (2 * k) • x := by
  refine S.ext (K := K) (φ := ((S.mu K _).app n).comp (((S.di K _).app n).comp
      ((S.mp (AH.one K) τ).app n)) + ((S.mp (AH.one K) φ).app n
      + (S.mp (AH.one K) φ).app n))
    (ψ := (S.mp (tw K) τ).app n - (2 * k) • AddMonoidHom.id _) (fun a e => ?_) x
  show (S.mu K _).app n ((S.di K _).app n ((S.mp (AH.one K) τ).app n (S.mk a e)))
    + ((S.mp (AH.one K) φ).app n (S.mk a e) + (S.mp (AH.one K) φ).app n (S.mk a e))
    = (S.mp (tw K) τ).app n (S.mk a e) - (2 * k) • S.mk a e
  rw [S.mp_mk, S.di_mk, S.mu_mk, S.mp_mk, S.mp_mk, h, map_sub, map_zsmul, mul_smul, two_smul]
  show S.mk (a + a) _ - S.mk a _ - S.mk a _ + (S.mk a _ - _ + (S.mk a _ - _)) = S.mk (a + a) _ - _
  abel

theorem Fc.tt (r : ℕ) : ∃ φ, Fc K E r φ ∧
    ∀ n x, φ.app n x = (TT K E r).app n x - (2 ^ r : ℤ) • x := by
  induction r with
  | zero =>
    refine ⟨_, Fc.zero, fun n x => ?_⟩
    show (0 : (Sr K E 0).obj n) = x - (2 ^ 0 : ℤ) • x
    rw [pow_zero, one_smul, sub_self]
  | succ r ih =>
    obtain ⟨φ, h1, h2⟩ := ih
    obtain ⟨φ', h1', h2'⟩ := h1.up
    refine ⟨_, Fc.add _ _ (Fc.vu (K := K) (E := E) (r := r + 1)
      ((S.di K _).comp (S.mp (AH.one K) (TT K E r))) (S.mu K _) ?_)
      (Fc.add _ _ h1' h1'), fun n x => ?_⟩
    · intro n x
      refine S.ext (K := K) (φ := ((S.mu K _).app n).comp ((TT K E (r + 2)).app n))
        (ψ := ((TT K E (r + 1)).app n).comp ((S.mu K _).app n)) (fun a y => ?_) x
      refine S.ext (K := K)
        (φ := (((S.mu K _).app n).comp ((TT K E (r + 2)).app n)).comp (S.mk a))
        (ψ := (((TT K E (r + 1)).app n).comp ((S.mu K _).app n)).comp (S.mk a)) (fun b e => ?_) y
      show (S.mu K _).app n ((S.mp (tw K) (S.mp (tw K) (TT K E r))).app n (S.mk a (S.mk b e)))
        = (S.mp (tw K) (TT K E r)).app n ((S.mu K _).app n (S.mk a (S.mk b e)))
      rw [S.mp_mk, S.mp_mk, S.mu_mk, S.mu_mk, map_sub, map_sub, S.mp_mk, S.mp_mk, S.mp_mk, map_add]
    · have f := S.tt_formula (K := K) (TT K E r) φ (2 ^ r) h2 x
      rw [← h2'] at f
      rw [pow_succ, mul_comm]
      exact f

theorem Fc.cl {r : ℕ} {φ : AH (Sr K E r) (Sr K E r)} (h : Fc K E r φ) {n : ℕ}
    (H : ∀ y, (Sr K E (r + 1)).cy n y → Cl (TT K E (r + 1)) (r + 1) n y)
    (x : (Sr K E r).obj n) (hx : (Sr K E r).cy n x) : Cl (TT K E r) r n (φ.app n x) := by
  induction h with
  | zero => exact Cl.of_bd (AF.bd_zero _)
  | vu u v hv => exact ((H _ (u.cy hx)).map v hv).mono (Nat.le_succ r)
  | add φ ψ _ _ ih ih' => exact ih.add ih'

theorem Sr.ac (hK : Cn K) (r : ℕ) : ∀ n ≤ r + 1, Ac (Sr K E (r + 1)) n := by
  induction r with
  | zero =>
    intro n hn
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
    · exact S.ac0 hK _
    · exact S.ac1 hK _
  | succ r ih => exact S.conn hK (r + 1) _ (S.z hK _) ih

/-- weights on iterated reduced objects -/
theorem Sr.cl (hK : Cn K) (m : ℕ) : ∀ r n, n ≤ r + 1 + m → ∀ x, (Sr K E (r + 1)).cy n x →
    Cl (TT K E (r + 1)) (r + 1) n x := by
  induction m with
  | zero => exact fun r n hn x hx => Cl.of_bd (Sr.ac hK r n hn x hx)
  | succ m ih =>
    intro r n hn x hx
    obtain ⟨φ, h1, h2⟩ := Fc.tt (K := K) (E := E) (r + 1)
    refine Cl.step (r + 1) le_rfl ?_
    rw [← h2]
    exact h1.cl (ih (r + 1) n (by omega)) x hx

end weights

end OMA.Hm

end

end MoD4

section MoD5

noncomputable section

namespace OMA.Hm

open Finsupp

theorem S.z' {K : AF} (hK : Subsingleton (K.obj 0)) (E : AF) : Subsingleton ((S K E).obj 0) := by
  have : ∀ x : (S K E).obj 0, x = 0 := by
    intro x
    refine S.ext (φ := AddMonoidHom.id _) (ψ := 0) (fun a e => ?_) x
    show S.mk a e = 0
    rw [hK.elim a 0, S.mk_zero]
  exact ⟨fun x y => (this x).trans (this y).symm⟩

section pk
variable {K : AF} (E : AF)

/-- homotopies in the labels -/
def S.pk (P : PH K) : PH (S K E) where
  H {n} θ := S.lv fun a => S.mk (P.H θ a)
  nat {m n} f θ x := by
    refine S.ext (φ := ((S K E).res f).comp (S.lv fun a => S.mk (P.H θ a)))
      (ψ := (S.lv fun a => S.mk (P.H (θ ∘ f) a)).comp ((S K E).res f)) ?_ x
    intro a e
    show (S K E).res f (S.lv _ (S.mk a e)) = S.lv _ ((S K E).res f (S.mk a e))
    rw [S.lv_mk, S.res_mk, S.lv_mk]
    show (S K E).res f (S.mk (P.H θ a) e - S.mk (P.H θ 0) e) = S.mk (P.H _ _) _ - S.mk (P.H _ 0) _
    rw [map_zero, map_zero, S.mk_zero, S.mk_zero, sub_zero, sub_zero, S.res_mk, P.nat]

theorem S.pk_mk (P : PH K) {n : ℕ} (θ : Fin n → Bool) (a : K.obj n) (e : E.obj n) :
    (S.pk E P).H θ (S.mk a e) = S.mk (P.H θ a) e := by
  refine (S.lv_mk _ _ _).trans ?_
  show S.mk (P.H θ a) e - S.mk (P.H θ 0) e = _
  rw [map_zero, S.mk_zero, sub_zero]

/-- contractible label groups -/
structure Con (K : AF) where
  P : PH K
  h1 : ∀ {n} (x : K.obj n), P.H (fun _ => true) x = 0
  h0 : ∀ {n} (x : K.obj n), P.H (fun _ => false) x = x

theorem Con.ac (C : Con K) (n : ℕ) : Ac (S K E) n := by
  refine ac_of_PH (S.pk E C.P) (fun x => ?_) (fun x => ?_) n
  · refine S.ext (φ := (S.pk E C.P).H _) (ψ := 0) (fun a e => ?_) x
    rw [S.pk_mk, C.h1, S.mk_zero]
    rfl
  · refine S.ext (φ := (S.pk E C.P).H _) (ψ := AddMonoidHom.id _) (fun a e => ?_) x
    rw [S.pk_mk, C.h0]
    rfl

end pk

/-- functoriality -/
def Fr.mp {K K' E F : AF} (κ : AH K K') (φ : AH E F) : AH (Fr K.pt E) (Fr K'.pt F) :=
  Fr.lift (F := Fr K'.pt F)
    (fun n a => (singleAddHom (κ.app n a) : F.obj n →+ (Fr K'.pt F).obj n).comp (φ.app n))
    fun f y e => by
      show (single (κ.app _ (K.res f y)) (φ.app _ (E.res f e)) : (Fr K'.pt F).obj _)
        = (Fr K'.pt F).res f (single (κ.app _ y) (φ.app _ e))
      rw [Fr.res_single, κ.nat, φ.nat]

theorem Fr.mp_single {K K' E F : AF} (κ : AH K K') (φ : AH E F) {n : ℕ} (a : K.obj n) (e : E.obj n) :
    (Fr.mp κ φ).app n (single a e : (Fr K.pt E).obj n)
      = (single (κ.app n a) (φ.app n e) : (Fr K'.pt F).obj n) := Fr.lift_single _ _ _ _

/-- the sequence of the sum map -/
theorem Fr.se (K E : AF) : ∃ T : SE (S K E) (Fr K.pt E) E, T.i = S.i K E ∧ T.p = Fr.su K.pt E :=
  Ker.se (Fr.su K.pt E) fun n e => ⟨(single (0 : K.obj n) e : (Fr K.pt E).obj n), Fr.su_single _ _⟩

namespace SE
variable {H E Q : AF} (T : SE H E Q)

include T in
theorem acE {n : ℕ} (hH : Ac H n) (hQ : Ac Q n) : Ac E n := by
  intro x hx
  obtain ⟨z, hz⟩ := hQ _ (T.p.cy hx)
  obtain ⟨z, rfl⟩ := T.sur _ z
  obtain ⟨y, hy⟩ := T.ex _ (x - E.d n z) (by rw [map_sub, T.p.d, hz, sub_self])
  refine AF.bd_of_sub ?_ ⟨z, rfl⟩
  rw [← hy]
  refine T.i.bd (hH _ (T.cy_of ?_))
  rw [hy]
  exact AF.cy_sub hx (AF.bd_cy ⟨z, rfl⟩)

theorem clE {TE : AH E E} {TQ : AH Q Q}
    (hp : ∀ n x, T.p.app n (TE.app n x) = TQ.app n (T.p.app n x)) {k n : ℕ} (hH : Ac H n)
    (x : E.obj n) (hx : E.cy n x) (h : Cl TQ k n (T.p.app n x)) : Cl TE k n x := by
  obtain ⟨l, hl, z, hz⟩ := h
  obtain ⟨z, rfl⟩ := T.sur _ z
  obtain ⟨y, hy⟩ := T.ex _ ((Op TE l).app n x - E.d n z)
    (by rw [map_sub, T.p.d, hz, Op_map TE TQ T.p hp, sub_self])
  refine ⟨l, hl, AF.bd_of_sub ?_ ⟨z, rfl⟩⟩
  rw [← hy]
  refine T.i.bd (hH _ (T.cy_of ?_))
  rw [hy]
  exact AF.cy_sub ((Op TE l).cy hx) (AF.bd_cy ⟨z, rfl⟩)

end SE

/-- the projection as a morphism -/
def S.prh (K E : AF) : AH (Fr K.pt E) (S K E) where
  app n := S.pr
  nat {m n} f x := by
    refine Fr.ext (φ := S.pr.comp ((Fr K.pt E).res f)) (ψ := ((S K E).res f).comp S.pr) ?_ x
    intro a e
    show S.pr ((Fr K.pt E).res f _) = (S K E).res f (S.pr _)
    rw [Fr.res_single, S.pr_single, S.pr_single, S.res_mk]

theorem S.ac_of_Fr {K E : AF} {n : ℕ} (h : Ac (Fr K.pt E) n) : Ac (S K E) n := by
  intro x hx
  have := (S.prh K E).bd (h _ ((S.i K E).cy hx))
  rwa [show (S.prh K E).app n ((S.i K E).app n x) = x from S.pr_i x] at this

theorem S.cl_of_Fr {K E : AF} (T : AH E E) {k n : ℕ} (x : (S K E).obj n)
    (h : Cl (Fr.mp (tw K) T) k n ((S.i K E).app n x)) : Cl (S.mp (tw K) T) k n x := by
  have := h.map (U := S.mp (tw K) T) (S.prh K E) (fun n x => by
    refine Fr.ext (φ := S.pr.comp ((Fr.mp (tw K) T).app n))
      (ψ := ((S.mp (tw K) T).app n).comp S.pr) (fun a e => ?_) x
    show S.pr ((Fr.mp (tw K) T).app n _) = (S.mp (tw K) T).app n (S.pr _)
    rw [Fr.mp_single, S.pr_single, S.pr_single, S.mp_mk])
  rwa [show (S.prh K E).app n ((S.i K E).app n x) = x from S.pr_i x] at this

theorem S.su_mp {K E : AF} (T : AH E E) {n : ℕ} (x : (Fr K.pt E).obj n) :
    (Fr.su K.pt E).app n ((Fr.mp (tw K) T).app n x) = T.app n ((Fr.su K.pt E).app n x) := by
  refine Fr.ext (φ := ((Fr.su K.pt E).app n).comp ((Fr.mp (tw K) T).app n))
    (ψ := (T.app n).comp ((Fr.su K.pt E).app n)) (fun a e => ?_) x
  show (Fr.su K.pt E).app n ((Fr.mp (tw K) T).app n _) = T.app n ((Fr.su K.pt E).app n _)
  rw [Fr.mp_single, Fr.su_single, Fr.su_single]

theorem Con.fr_ac {K : AF} (C : Con K) {E : AF} {n : ℕ} (h : Ac E n) : Ac (Fr K.pt E) n := by
  obtain ⟨T, -, -⟩ := Fr.se K E
  exact T.acE (C.ac E n) h

theorem Con.fr_cl {K : AF} (C : Con K) {E : AF} (U : AH E E) {k n : ℕ}
    (h : ∀ x, E.cy n x → Cl U k n x) (x : (Fr K.pt E).obj n) (hx : (Fr K.pt E).cy n x) :
    Cl (Fr.mp (tw K) U) k n x := by
  obtain ⟨T, -, hp⟩ := Fr.se K E
  refine T.clE (TQ := U) (fun n x => ?_) (C.ac E n) x hx ?_
  · rw [hp]; exact S.su_mp U x
  · exact h _ (T.p.cy hx)

end OMA.Hm

end

end MoD5

section MoD6

noncomputable section

namespace OMA.Hm

open Finsupp

/-- corestriction to a kernel -/
def Ker.co {E F G : AF} (φ : AH E F) (ψ : AH F G) (h : ∀ n x, ψ.app n (φ.app n x) = 0) :
    AH E (Ker ψ) where
  app n := (φ.app n).codRestrict _ (h n)
  nat f x := Subtype.ext (φ.nat f x)

theorem Ker.se2 {E F G : AF} (φ : AH E F) (ψ : AH F G) (h : ∀ n x, ψ.app n (φ.app n x) = 0)
    (hex : ∀ n x, ψ.app n x = 0 → ∃ y, φ.app n y = x) :
    ∃ S : SE (Ker φ) E (Ker ψ), S.i = Ker.i φ ∧ S.p = Ker.co φ ψ h :=
  ⟨⟨Ker.i φ, Ker.co φ ψ h, fun _ _ h => Subtype.ext h,
    fun _ x hx => ⟨⟨x, congrArg Subtype.val hx⟩, rfl⟩, fun _ x => Subtype.ext x.2,
    fun n x => (hex n x.1 x.2).imp fun y hy => Subtype.ext hy⟩, rfl, rfl⟩

/-- restriction of an endomorphism to the kernel -/
def Ker.mp {E F : AF} (φ : AH E F) (U : AH E E) (V : AH F F)
    (h : ∀ n x, φ.app n (U.app n x) = V.app n (φ.app n x)) : AH (Ker φ) (Ker φ) where
  app n := ((U.app n).comp (AddSubgroup.subtype _)).codRestrict _ fun x => by
    show φ.app n (U.app n x.1) = 0
    rw [h, show φ.app n x.1 = 0 from x.2, map_zero]
  nat f x := Subtype.ext (U.nat f x.1)

section res
variable {A W B : AF} (T : SE A W B) (E : AF)

/-- action map -/
def act : AH (Fr W.pt (S A E)) (Fr W.pt E) :=
  Fr.lift (F := Fr W.pt E) (fun n w => S.lv fun a => (singleAddHom (w + T.i.app n a) : E.obj n →+ (Fr W.pt E).obj n))
    fun {m n} f w y => by
      refine S.ext (φ := (S.lv fun a => (singleAddHom (W.res f w + T.i.app m a) :
          E.obj m →+ (Fr W.pt E).obj m)).comp ((S A E).res f))
        (ψ := ((Fr W.pt E).res f).comp (S.lv fun a => (singleAddHom (w + T.i.app n a) :
          E.obj n →+ (Fr W.pt E).obj n))) (fun a e => ?_) y
      show S.lv _ ((S A E).res f (S.mk a e)) = (Fr W.pt E).res f (S.lv _ (S.mk a e))
      rw [S.res_mk, S.lv_mk, S.lv_mk, map_sub]
      refine Eq.trans ?_ (congrArg₂ (· - ·) (Fr.res_single W.pt E f _ _).symm (Fr.res_single W.pt E f _ _).symm)
      show (single (W.res f w + T.i.app m (A.res f a)) (E.res f e) : (Fr W.pt E).obj m)
        - single (W.res f w + T.i.app m 0) (E.res f e)
        = (single (W.res f (w + T.i.app n a)) (E.res f e) : (Fr W.pt E).obj m)
        - single (W.res f (w + T.i.app n 0)) (E.res f e)
      rw [map_add, map_add, T.i.nat, map_zero, map_zero, map_zero]

theorem act_mk {n : ℕ} (w : W.obj n) (a : A.obj n) (e : E.obj n) :
    (act T E).app n (single w (S.mk a e) : (Fr W.pt (S A E)).obj n)
      = (single (w + T.i.app n a) e : (Fr W.pt E).obj n) - (single w e : (Fr W.pt E).obj n) := by
  refine (Fr.lift_single _ _ _ _).trans ?_
  rw [S.lv_mk]
  show (single (w + T.i.app n a) e : (Fr W.pt E).obj n)
    - (single (w + T.i.app n 0) e : (Fr W.pt E).obj n) = _
  rw [map_zero, add_zero]

/-- correction terms -/
def dl (A E : AF) : ∀ r, AH (Sr A E (r + 1)) (Sr A E r)
  | 0 => AH.zero _ _
  | r + 1 => (S.mu A (Sr A E r)).add (AH.smul (-1) (S.mp (AH.one A) (dl A E r)))

theorem dl_mk (r n : ℕ) (a b : A.obj n) (e : (Sr A E r).obj n) :
    (dl A E (r + 1)).app n (S.mk a (S.mk b e))
      = S.mk (a + b) e - S.mk a e - S.mk b e - S.mk a ((dl A E r).app n (S.mk b e)) := by
  show (S.mu A (Sr A E r)).app n (S.mk a (S.mk b e))
    + (-1 : ℤ) • (S.mp (AH.one A) (dl A E r)).app n (S.mk a (S.mk b e)) = _
  rw [S.mu_mk, S.mp_mk, neg_one_smul, ← sub_eq_add_neg]
  rfl

/-- resolution differential -/
def rD (r : ℕ) : AH (Fr W.pt (Sr A E (r + 1))) (Fr W.pt (Sr A E r)) :=
  (act T (Sr A E r)).add (AH.smul (-1) (Fr.mp (AH.one W) (dl A E r)))

theorem rD_mk (r n : ℕ) (w : W.obj n) (a : A.obj n) (e : (Sr A E r).obj n) :
    (rD T E r).app n (single w (S.mk a e) : (Fr W.pt (S A (Sr A E r))).obj n)
      = (single (w + T.i.app n a) e : (Fr W.pt (Sr A E r)).obj n)
        - (single w e : (Fr W.pt (Sr A E r)).obj n)
        - (single w ((dl A E r).app n (S.mk a e)) : (Fr W.pt (Sr A E r)).obj n) := by
  show (act T (Sr A E r)).app n _ + (-1 : ℤ) • (Fr.mp (AH.one W) (dl A E r)).app n _ = _
  rw [act_mk]
  erw [Fr.mp_single]
  rw [neg_one_smul, ← sub_eq_add_neg]
  rfl

/-- level sections -/
structure Lv (n : ℕ) where
  s : W.obj n → W.obj n
  α : W.obj n → A.obj n
  hs : ∀ w, s w + T.i.app n (α w) = w
  hi : ∀ w a, s (w + T.i.app n a) = s w
  ha : ∀ w a, α (w + T.i.app n a) = α w + a

theorem Lv.ex (n : ℕ) (w₀ : W.obj n) : ∃ L : Lv T n, L.s w₀ = w₀ ∧ L.α w₀ = 0 ∧
    ∃ σ : B.obj n → W.obj n, ∀ w, L.s w = σ (T.p.app n w) := by
  classical
  choose σ₀ hσ₀ using T.sur n
  let σ : B.obj n → W.obj n := fun b => if b = T.p.app n w₀ then w₀ else σ₀ b
  have hσ : ∀ b, T.p.app n (σ b) = b := by
    intro b
    show T.p.app n (if _ then _ else _) = b
    split_ifs with h
    · exact h.symm
    · exact hσ₀ b
  have hinj : ∀ a a', T.i.app n a = T.i.app n a' → a = a' := fun a a' h =>
    sub_eq_zero.mp (T.inj n _ (by rw [map_sub, h, sub_self]))
  choose α hα using fun w => T.ex n (w - σ (T.p.app n w)) (by rw [map_sub, hσ, sub_self])
  refine ⟨⟨fun w => σ (T.p.app n w), α, fun w => by rw [hα]; abel, fun w a => ?_, fun w a => ?_⟩, ?_, ?_,
    σ, fun _ => rfl⟩
  · show σ _ = σ _
    rw [map_add, T.pi, add_zero]
  · refine hinj _ _ ?_
    rw [map_add, hα, hα, map_add, T.pi, add_zero]
    abel
  · exact if_pos rfl
  · refine hinj _ _ ?_
    rw [hα, map_zero, show σ (T.p.app n w₀) = w₀ from if_pos rfl, sub_self]

variable {T} {E}

/-- level homotopy -/
def Lv.h {n : ℕ} (L : Lv T n) (F : AF) : (Fr W.pt F).obj n →+ (Fr W.pt (S A F)).obj n :=
  liftAddHom fun w => (singleAddHom (L.s w) : (S A F).obj n →+ (Fr W.pt (S A F)).obj n).comp (S.mk (L.α w))

theorem Lv.h_single {n : ℕ} (L : Lv T n) {F : AF} (w : W.obj n) (e : F.obj n) :
    L.h F (single w e : (Fr W.pt F).obj n)
      = (single (L.s w) (S.mk (L.α w) e) : (Fr W.pt (S A F)).obj n) := by
  simp [Lv.h]

theorem Lv.h0 {n : ℕ} (L : Lv T n) (w : W.obj n) (e : E.obj n) :
    (rD T E 0).app n (L.h E (single w e : (Fr W.pt E).obj n))
      = (single w e : (Fr W.pt E).obj n) - (single (L.s w) e : (Fr W.pt E).obj n) := by
  rw [L.h_single]
  refine (rD_mk T E 0 n _ _ _).trans ?_
  rw [L.hs]
  show _ - _ - (single _ 0 : (Fr W.pt E).obj n) = _
  rw [single_zero, sub_zero]

/-- level homotopy on the resolution -/
def Lv.k {n : ℕ} (L : Lv T n) (E : AF) (r : ℕ) :
    (Fr W.pt (Sr A E r)).obj n →+ (Fr W.pt (Sr A E (r + 1))).obj n := L.h (Sr A E r)

theorem Lv.k_single {n : ℕ} (L : Lv T n) {r : ℕ} (w : W.obj n) (e : (Sr A E r).obj n) :
    L.k E r (single w e : (Fr W.pt (Sr A E r)).obj n)
      = (single (L.s w) (S.mk (L.α w) e) : (Fr W.pt (Sr A E (r + 1))).obj n) := L.h_single w e

theorem Lv.hr {n : ℕ} (L : Lv T n) (r : ℕ) (x : (Fr W.pt (Sr A E (r + 1))).obj n) :
    (rD T E (r + 1)).app n (L.k E (r + 1) x) + L.k E r ((rD T E r).app n x) = x := by
  refine Fr.ext (φ := ((rD T E (r + 1)).app n).comp (L.k E (r + 1)) + (L.k E r).comp ((rD T E r).app n))
    (ψ := AddMonoidHom.id _) (fun w y => ?_) x
  show (rD T E (r + 1)).app n (L.k E (r + 1) (single w y : (Fr W.pt (Sr A E (r + 1))).obj n))
    + L.k E r ((rD T E r).app n (single w y : (Fr W.pt (Sr A E (r + 1))).obj n))
    = (single w y : (Fr W.pt (Sr A E (r + 1))).obj n)
  refine S.ext (K := A) (φ := (((rD T E (r + 1)).app n).comp (L.k E (r + 1))
      + (L.k E r).comp ((rD T E r).app n)).comp
      (singleAddHom w : (Sr A E (r + 1)).obj n →+ (Fr W.pt (Sr A E (r + 1))).obj n))
    (ψ := (singleAddHom w : (Sr A E (r + 1)).obj n →+ (Fr W.pt (Sr A E (r + 1))).obj n))
    (fun a e => ?_) y
  show (rD T E (r + 1)).app n (L.k E (r + 1) (single w (S.mk a e) : (Fr W.pt (Sr A E (r + 1))).obj n))
    + L.k E r ((rD T E r).app n (single w (S.mk a e) : (Fr W.pt (Sr A E (r + 1))).obj n))
    = (single w (S.mk a e) : (Fr W.pt (Sr A E (r + 1))).obj n)
  rw [L.k_single]
  erw [rD_mk T E (r + 1) n, rD_mk T E r n]
  rw [L.hs, dl_mk, map_sub, map_sub]
  rw [L.k_single, L.k_single, L.k_single]
  rw [L.hi, L.ha]
  simp only [single_sub]
  abel

end res

end OMA.Hm

end

end MoD6

section MoD7

noncomputable section

namespace OMA.Hm

open Finsupp

section res2
variable {A W B : AF} (T : SE A W B) (E : AF)

/-- augmentation -/
def rE : AH (Fr W.pt E) (Fr B.pt E) := Fr.mp T.p (AH.one E)

theorem rE_single {n : ℕ} (w : W.obj n) (e : E.obj n) :
    (rE T E).app n (single w e : (Fr W.pt E).obj n) = (single (T.p.app n w) e : (Fr B.pt E).obj n) :=
  Fr.mp_single _ _ _ _

theorem rE_D (n : ℕ) (x : (Fr W.pt (Sr A E 1)).obj n) : (rE T E).app n ((rD T E 0).app n x) = 0 := by
  refine Fr.ext (φ := ((rE T E).app n).comp ((rD T E 0).app n)) (ψ := 0) (fun w y => ?_) x
  refine S.ext (K := A) (φ := (((rE T E).app n).comp ((rD T E 0).app n)).comp
      (singleAddHom w : (Sr A E 1).obj n →+ (Fr W.pt (Sr A E 1)).obj n)) (ψ := 0) (fun a e => ?_) y
  show (rE T E).app n ((rD T E 0).app n (single w (S.mk a e) : (Fr W.pt (Sr A E 1)).obj n)) = 0
  erw [rD_mk T E 0 n]
  rw [map_sub, map_sub]
  erw [rE_single, rE_single]
  rw [map_add, T.pi, add_zero, sub_self, zero_sub, neg_eq_zero]
  show (rE T E).app n (single w 0 : (Fr W.pt E).obj n) = 0
  rw [single_zero, map_zero]

theorem rE_ex (n : ℕ) (x : (Fr W.pt E).obj n) (hx : (rE T E).app n x = 0) :
    ∃ y, (rD T E 0).app n y = x := by
  obtain ⟨L, -, -, σ, hσ⟩ := Lv.ex T n 0
  refine ⟨L.k E 0 x, ?_⟩
  have key : ∀ x : (Fr W.pt E).obj n, (rD T E 0).app n (L.k E 0 x)
      = x - Finsupp.mapDomain σ ((rE T E).app n x) := by
    intro x
    refine Fr.ext (φ := ((rD T E 0).app n).comp (L.k E 0)) (ψ := AddMonoidHom.id _ -
      (Finsupp.mapDomain.addMonoidHom σ : (Fr B.pt E).obj n →+ (Fr W.pt E).obj n).comp
        ((rE T E).app n)) (fun w e => ?_) x
    show (rD T E 0).app n (L.h E (single w e : (Fr W.pt E).obj n))
      = (single w e : (Fr W.pt E).obj n) - Finsupp.mapDomain σ ((rE T E).app n _)
    rw [L.h0, rE_single, Finsupp.mapDomain_single, hσ]
  rw [key, hx, Finsupp.mapDomain_zero, sub_zero]

theorem rD_ex (r n : ℕ) (x : (Fr W.pt (Sr A E (r + 1))).obj n) (hx : (rD T E r).app n x = 0) :
    ∃ y, (rD T E (r + 1)).app n y = x := by
  obtain ⟨L, -⟩ := Lv.ex T n 0
  have := L.hr r x
  rw [hx, map_zero, add_zero] at this
  exact ⟨_, this⟩

theorem rD_gen (r n : ℕ) {p : (Fr W.pt (Sr A E (r + 1))).obj n → Prop} (h0 : p 0)
    (ha : ∀ x y, p x → p y → p (x + y))
    (h : ∀ (L : Lv T n) (z : (Fr W.pt (Sr A E r)).obj n), p (L.k E r z)) (x) : p x := by
  induction x using Finsupp.induction_linear with
  | zero => exact h0
  | add x y hx hy => exact ha _ _ hx hy
  | single w y =>
    refine S.ind (K := A) (E := Sr A E r)
      (p := fun y => p (single w y : (Fr W.pt (Sr A E (r + 1))).obj n)) ?_ ?_ ?_ y
    · rwa [single_zero]
    · intro x y hx hy
      rw [single_add]
      exact ha _ _ hx hy
    · intro a e
      obtain ⟨L, h1, h2, -⟩ := Lv.ex T n w
      have := h L (single (w + T.i.app n a) e)
      rwa [L.k_single, L.hi, L.ha, h1, h2, zero_add] at this

theorem rD_D (r : ℕ) : ∀ (n : ℕ) (x : (Fr W.pt (Sr A E (r + 2))).obj n),
    (rD T E r).app n ((rD T E (r + 1)).app n x) = 0 := by
  induction r with
  | zero =>
    intro n x
    refine rD_gen T E 1 n (p := fun x => (rD T E 0).app n ((rD T E 1).app n x) = 0) ?_ ?_
      (fun L z => ?_) x
    · rw [map_zero, map_zero]
    · intro x y hx hy
      rw [map_add, map_add, hx, hy, add_zero]
    · rw [eq_sub_of_add_eq (L.hr 0 z), map_sub, sub_eq_zero]
      have h1 : ∀ u : (Fr W.pt E).obj n, (rD T E 0).app n (L.k E 0 u)
          = u - Finsupp.mapDomain L.s u := by
        intro u
        refine Fr.ext (φ := ((rD T E 0).app n).comp (L.k E 0)) (ψ := AddMonoidHom.id _ -
          (Finsupp.mapDomain.addMonoidHom L.s : (Fr W.pt E).obj n →+ (Fr W.pt E).obj n)) (fun w e => ?_) u
        show (rD T E 0).app n (L.h E (single w e : (Fr W.pt E).obj n))
          = (single w e : (Fr W.pt E).obj n) - Finsupp.mapDomain L.s _
        rw [L.h0, Finsupp.mapDomain_single]
      have h2 : ∀ z : (Fr W.pt (Sr A E 1)).obj n, Finsupp.mapDomain L.s
          ((rD T E 0).app n z : (Fr W.pt E).obj n) = 0 := by
        intro z
        refine Fr.ext (φ := (Finsupp.mapDomain.addMonoidHom L.s :
            (Fr W.pt E).obj n →+ (Fr W.pt E).obj n).comp ((rD T E 0).app n)) (ψ := 0) (fun w y => ?_) z
        refine S.ext (K := A) (φ := ((Finsupp.mapDomain.addMonoidHom L.s :
            (Fr W.pt E).obj n →+ (Fr W.pt E).obj n).comp ((rD T E 0).app n)).comp
            (singleAddHom w : (Sr A E 1).obj n →+ (Fr W.pt (Sr A E 1)).obj n)) (ψ := 0)
            (fun a (e : E.obj n) => ?_) y
        show (Finsupp.mapDomain.addMonoidHom L.s : (Fr W.pt E).obj n →+ (Fr W.pt E).obj n)
          ((rD T E 0).app n (single w (S.mk a e) : (Fr W.pt (Sr A E 1)).obj n)) = 0
        erw [rD_mk T E 0 n]
        rw [map_sub, map_sub]
        show (Finsupp.mapDomain L.s (single (w + T.i.app n a) e) : (Fr W.pt E).obj n)
          - (Finsupp.mapDomain L.s (single w e) : (Fr W.pt E).obj n)
          - (Finsupp.mapDomain L.s (single w 0) : (Fr W.pt E).obj n) = 0
        rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, L.hi, sub_self, single_zero,
          Finsupp.mapDomain_zero, sub_zero]
      have h3 := h1 ((rD T E 0).app n z)
      erw [h2 z] at h3
      exact (h3.trans (sub_zero _)).symm
  | succ r ih =>
    intro n x
    refine rD_gen T E (r + 2) n (p := fun x => (rD T E (r + 1)).app n ((rD T E (r + 2)).app n x) = 0)
      ?_ ?_ (fun L z => ?_) x
    · rw [map_zero, map_zero]
    · intro x y hx hy
      rw [map_add, map_add, hx, hy, add_zero]
    · rw [eq_sub_of_add_eq (L.hr (r + 1) z), map_sub, eq_sub_of_add_eq (L.hr r _), ih, map_zero,
        sub_zero, sub_self]

/-- syzygies -/
def rN : ℕ → AF
  | 0 => Ker (rE T E)
  | r + 1 => Ker (rD T E r)

/-- doubling on the resolution -/
def rU (W A E : AF) (r : ℕ) : AH (Fr W.pt (Sr A E r)) (Fr W.pt (Sr A E r)) := Fr.mp (tw W) (TT A E r)

theorem rU_mk (r n : ℕ) (w : W.obj n) (a : A.obj n) (e : (Sr A E r).obj n) :
    (rU W A E (r + 1)).app n (single w (S.mk a e) : (Fr W.pt (Sr A E (r + 1))).obj n)
      = (single (w + w) (S.mk (a + a) ((TT A E r).app n e)) : (Fr W.pt (Sr A E (r + 1))).obj n) := by
  refine (Fr.mp_single _ _ _ _).trans ?_
  show (single _ ((S.mp (tw A) (TT A E r)).app n (S.mk a e)) : (Fr W.pt (Sr A E (r + 1))).obj n) = _
  rw [S.mp_mk]
  rfl

theorem dl_T (r n : ℕ) (x : (Sr A E (r + 1)).obj n) :
    (dl A E r).app n ((TT A E (r + 1)).app n x) = (TT A E r).app n ((dl A E r).app n x) := by
  induction r with
  | zero => exact (map_zero _).symm
  | succ r ih =>
    refine S.ext (K := A) (φ := ((dl A E (r + 1)).app n).comp ((TT A E (r + 2)).app n))
      (ψ := ((TT A E (r + 1)).app n).comp ((dl A E (r + 1)).app n)) (fun a y => ?_) x
    refine S.ext (K := A) (φ := (((dl A E (r + 1)).app n).comp ((TT A E (r + 2)).app n)).comp (S.mk a))
      (ψ := (((TT A E (r + 1)).app n).comp ((dl A E (r + 1)).app n)).comp (S.mk a)) (fun b e => ?_) y
    show (dl A E (r + 1)).app n ((S.mp (tw A) (S.mp (tw A) (TT A E r))).app n (S.mk a (S.mk b e)))
      = (S.mp (tw A) (TT A E r)).app n ((dl A E (r + 1)).app n (S.mk a (S.mk b e)))
    have h1 := ih (S.mk b e)
    rw [show (TT A E (r + 1)).app n (S.mk b e) = S.mk (b + b) ((TT A E r).app n e) from S.mp_mk _ _ _ _] at h1
    rw [S.mp_mk, S.mp_mk, tw_app, tw_app, dl_mk, dl_mk, h1]
    rw [map_sub, map_sub, map_sub, S.mp_mk, S.mp_mk, S.mp_mk]
    refine Eq.trans ?_ (congrArg₂ (· - ·) rfl (S.mp_mk _ _ _ _).symm)
    rw [tw_app, tw_app, tw_app]
    congr 4
    abel

theorem rD_U (r n : ℕ) (x : (Fr W.pt (Sr A E (r + 1))).obj n) :
    (rD T E r).app n ((rU W A E (r + 1)).app n x) = (rU W A E r).app n ((rD T E r).app n x) := by
  refine Fr.ext (φ := ((rD T E r).app n).comp ((rU W A E (r + 1)).app n))
    (ψ := ((rU W A E r).app n).comp ((rD T E r).app n)) (fun w y => ?_) x
  refine S.ext (K := A) (φ := (((rD T E r).app n).comp ((rU W A E (r + 1)).app n)).comp
      (singleAddHom w : (Sr A E (r + 1)).obj n →+ (Fr W.pt (Sr A E (r + 1))).obj n))
    (ψ := (((rU W A E r).app n).comp ((rD T E r).app n)).comp
      (singleAddHom w : (Sr A E (r + 1)).obj n →+ (Fr W.pt (Sr A E (r + 1))).obj n)) (fun a e => ?_) y
  show (rD T E r).app n ((rU W A E (r + 1)).app n (single w (S.mk a e) : (Fr W.pt (Sr A E (r + 1))).obj n))
    = (rU W A E r).app n ((rD T E r).app n (single w (S.mk a e) : (Fr W.pt (Sr A E (r + 1))).obj n))
  rw [rU_mk]
  erw [rD_mk T E r n, rD_mk T E r n]
  have h1 := dl_T (A := A) E r n (S.mk a e)
  rw [show (TT A E (r + 1)).app n (S.mk a e) = S.mk (a + a) ((TT A E r).app n e) from S.mp_mk _ _ _ _] at h1
  rw [h1, map_sub, map_sub]
  refine Eq.trans ?_ (congrArg₂ (· - ·) (congrArg₂ (· - ·) (Fr.mp_single _ _ _ _).symm
    (Fr.mp_single _ _ _ _).symm) (Fr.mp_single _ _ _ _).symm)
  rw [tw_app, tw_app, show w + w + T.i.app n (a + a) = w + T.i.app n a + (w + T.i.app n a) by
    rw [map_add]; abel]

theorem rE_U (n : ℕ) (x : (Fr W.pt E).obj n) :
    (rE T E).app n ((rU W A E 0).app n x) = (Fr.mp (tw B) (AH.one E)).app n ((rE T E).app n x) := by
  refine Fr.ext (φ := ((rE T E).app n).comp ((rU W A E 0).app n))
    (ψ := ((Fr.mp (tw B) (AH.one E)).app n).comp ((rE T E).app n)) (fun w e => ?_) x
  show (rE T E).app n ((rU W A E 0).app n _) = (Fr.mp (tw B) (AH.one E)).app n ((rE T E).app n _)
  rw [rE_single]
  erw [Fr.mp_single, Fr.mp_single, Fr.mp_single]
  rw [tw_app, tw_app, map_add]
  rfl

/-- doubling on the syzygies -/
def rT : ∀ r, AH (rN T E r) (rN T E r)
  | 0 => Ker.mp (rE T E) (rU W A E 0) (Fr.mp (tw B) (AH.one E)) (rE_U T E)
  | r + 1 => Ker.mp (rD T E r) (rU W A E (r + 1)) (rU W A E r) (rD_U T E r)

/-- inclusions of the syzygies -/
def rI : ∀ r, AH (rN T E r) (Fr W.pt (Sr A E r))
  | 0 => Ker.i (rE T E)
  | r + 1 => Ker.i (rD T E r)

theorem rI_inj (r n : ℕ) {x y : (rN T E r).obj n} (h : (rI T E r).app n x = (rI T E r).app n y) :
    x = y := by
  cases r <;> exact Subtype.ext h

theorem rI_T (r n : ℕ) (x : (rN T E r).obj n) :
    (rI T E r).app n ((rT T E r).app n x) = (rU W A E r).app n ((rI T E r).app n x) := by
  cases r <;> rfl

theorem rN_se (r : ℕ) : ∃ S : SE (rN T E (r + 1)) (Fr W.pt (Sr A E (r + 1))) (rN T E r),
    S.i = rI T E (r + 1) ∧ ∀ n x, (rI T E r).app n (S.p.app n x) = (rD T E r).app n x := by
  cases r with
  | zero =>
    obtain ⟨S, h1, h2⟩ := Ker.se2 (rD T E 0) (rE T E) (rE_D T E) (rE_ex T E)
    exact ⟨S, h1, fun n x => by rw [h2]; rfl⟩
  | succ r =>
    obtain ⟨S, h1, h2⟩ := Ker.se2 (rD T E (r + 1)) (rD T E r) (rD_D T E r) (rD_ex T E r)
    exact ⟨S, h1, fun n x => by rw [h2]; rfl⟩

theorem rE_se : ∃ S : SE (rN T E 0) (Fr W.pt E) (Fr B.pt E), S.i = rI T E 0 ∧ S.p = rE T E := by
  refine Ker.se (rE T E) fun n x => ?_
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨x, rfl⟩ := hx; obtain ⟨y, rfl⟩ := hy
    exact ⟨x + y, map_add _ _ _⟩
  | single b e =>
    obtain ⟨w, rfl⟩ := T.sur n b
    exact ⟨single w e, rE_single _ _ _ _⟩

end res2

end OMA.Hm

end

end MoD7

section MoD8

noncomputable section

namespace OMA.Hm

open Finsupp

theorem Cst.d_even (A : Type) [AddCommGroup A] (n : ℕ) (x : A) :
    (Cst A).d (2 * n) x = x ∧ (Cst A).d (2 * n + 1) x = 0 := by
  have h : ∀ k, (Cst A).d k x = (∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ)) • x := by
    intro k
    rw [AF.d_apply, Finset.sum_smul]
    rfl
  have h2 : ∀ n, (∑ i ∈ Finset.range (2 * n + 1), (-1 : ℤ) ^ i) = 1
      ∧ (∑ i ∈ Finset.range (2 * n + 1 + 1), (-1 : ℤ) ^ i) = 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : ∑ i ∈ Finset.range (2 * (n + 1) + 1), (-1 : ℤ) ^ i = 1 := by
        rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, Finset.sum_range_succ, ih.2,
          show 2 * n + 1 + 1 = 2 * (n + 1) by ring, pow_mul]
        simp
      refine ⟨e, ?_⟩
      rw [Finset.sum_range_succ, e, pow_succ, pow_mul]
      simp
  constructor
  · rw [h, Fin.sum_univ_eq_sum_range (fun i => (-1 : ℤ) ^ i), (h2 n).1, one_smul]
  · rw [h, Fin.sum_univ_eq_sum_range (fun i => (-1 : ℤ) ^ i), (h2 n).2, zero_smul]

theorem Cst.ac (A : Type) [AddCommGroup A] (n : ℕ) : Ac (Cst A) n := by
  intro x hx
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact ⟨x, (Cst.d_even A k x).1⟩
  · have : (Cst A).d (2 * k) x = 0 := hx
    rw [(Cst.d_even A k x).1] at this
    rw [this]
    exact AF.bd_zero _

/-- reduced integral chains -/
abbrev IK (K : AF) : AF := S K (Cst ℤ)

/-- doubling -/
abbrev T2 (K : AF) : AH (IK K) (IK K) := S.mp (tw K) (AH.one _)

/-- the zero section -/
def Fr.ze (K E : AF) : AH E (Fr K.pt E) where
  app n := (singleAddHom (0 : K.obj n) : E.obj n →+ (Fr K.pt E).obj n)
  nat f x := by
    refine Eq.symm ((Fr.res_single _ _ _ _ _).trans ?_)
    show (single (K.res f 0) _ : (Fr K.pt E).obj _) = _
    rw [map_zero]
    rfl

theorem Con.fr_ze {K : AF} (C : Con K) {E : AF} {n : ℕ} (x : (Fr K.pt E).obj n)
    (hx : (Fr K.pt E).cy n x) :
    (Fr K.pt E).bd n (x - (Fr.ze K E).app n ((Fr.su K.pt E).app n x)) := by
  have := (S.i K E).bd (C.ac E n _ ((S.prh K E).cy hx))
  rwa [show (S.i K E).app n ((S.prh K E).app n x) = _ from S.i_pr x] at this

theorem Con.fr_ze' {K : AF} (C : Con K) {E : AF} {n : ℕ} (x : (Fr K.pt E).obj n)
    (hx : (Fr K.pt E).cy n x) (g : E.obj n) (hg : E.bd n ((Fr.su K.pt E).app n x - g)) :
    (Fr K.pt E).bd n (x - (Fr.ze K E).app n g) := by
  have := AF.bd_add (C.fr_ze x hx) ((Fr.ze K E).bd hg)
  rwa [map_sub, sub_add_sub_cancel] at this

theorem S.i_mp {K K' E F : AF} (κ : AH K K') (φ : AH E F) {n : ℕ} (x : (S K E).obj n) :
    (Fr.mp κ φ).app n ((S.i K E).app n x) = (S.i K' F).app n ((S.mp κ φ).app n x) := by
  refine S.ext (φ := ((Fr.mp κ φ).app n).comp ((S.i K E).app n))
    (ψ := ((S.i K' F).app n).comp ((S.mp κ φ).app n)) (fun a e => ?_) x
  show (Fr.mp κ φ).app n ((S.i K E).app n (S.mk a e)) = (S.i K' F).app n ((S.mp κ φ).app n (S.mk a e))
  rw [S.mp_mk, S.i_mk, S.i_mk, map_sub, Fr.mp_single, Fr.mp_single, map_zero]

section steps
variable {A W B : AF} (T : SE A W B)

theorem rN_z (hA : Subsingleton (A.obj 0)) (E : AF) (r : ℕ) (x : (rN T E (r + 1)).obj 0) : x = 0 := by
  refine rI_inj T E _ _ ?_
  rw [map_zero]
  have := S.z' hA (Sr A E r)
  exact Finsupp.ext fun a => this.elim _ _

theorem rN_cl (C : Con W) (hA : Cn A) (E : AF) (n : ℕ) : ∀ (r : ℕ) (x : (rN T E (r + 1)).obj n),
    (rN T E (r + 1)).cy n x → Cl (rT T E (r + 1)) 2 n x := by
  induction n with
  | zero =>
    intro r x _
    rw [rN_z T hA.z E r x]
    exact Cl.of_bd (AF.bd_zero _)
  | succ n ih =>
    intro r x hx
    obtain ⟨S, h1, h2⟩ := rN_se T E (r + 1)
    refine S.clQ (TH := rT T E (r + 2)) (TE := rU W A E (r + 2)) (TQ := rT T E (r + 1)) ?_ ?_ ?_
      (ih (r + 1)) x hx
    · intro n x
      rw [h1]
      exact rI_T T E _ _ _
    · intro n x
      refine rI_inj T E _ _ ?_
      rw [h2, rI_T, h2]
      exact rD_U T E _ _ _
    · intro x hx
      refine C.fr_cl (TT A E (r + 2)) (fun x hx => ?_) x hx
      exact (Sr.cl hA (n + 1) (r + 1) (n + 1) (by omega) x hx).mono (by omega)

include T in
/-- weights pass to the next stage -/
theorem step_cl (C : Con W) (hA : Cn A) (n : ℕ)
    (h : ∀ x : (IK A).obj (n + 1), (IK A).cy (n + 1) x → Cl (T2 A) 2 (n + 1) x)
    (x : (IK B).obj (n + 2)) (hx : (IK B).cy (n + 2) x) : Cl (T2 B) 2 (n + 2) x := by
  refine S.cl_of_Fr (AH.one _) x ?_
  obtain ⟨S₀, h1, h2⟩ := rE_se T (Cst ℤ)
  refine S₀.clQ (TH := rT T _ 0) (TE := rU W A _ 0) ?_ ?_ ?_ ?_ _ ((S.i B _).cy hx)
  · intro n x
    rw [h1]
    exact rI_T T _ _ _ _
  · intro n x
    rw [h2]
    exact rE_U T _ _ _
  · intro x hx
    exact Cl.of_bd (C.fr_ac (Cst.ac ℤ _) x hx)
  · intro y hy
    obtain ⟨S, h1, h2⟩ := rN_se T (Cst ℤ) 0
    refine S.clQ (TH := rT T _ 1) (TE := rU W A _ 1) ?_ ?_ ?_ (rN_cl T C hA _ n 0) y hy
    · intro n x
      rw [h1]
      exact rI_T T _ _ _ _
    · intro n x
      refine rI_inj T _ _ _ ?_
      rw [h2, rI_T, h2]
      exact rD_U T _ _ _ _
    · intro x hx
      exact C.fr_cl (T2 A) h x hx

theorem rN_ac (C : Con W) (hA : Subsingleton (A.obj 0)) (E : AF) (m : ℕ)
    (h : ∀ r, ∀ n ≤ m, Ac (Sr A E (r + 2)) n) : ∀ n ≤ m, ∀ r, Ac (rN T E (r + 1)) n := by
  intro n
  induction n with
  | zero =>
    intro _ r x _
    rw [rN_z T hA E r x]
    exact AF.bd_zero _
  | succ n ih =>
    intro hn r
    obtain ⟨S, -, -⟩ := rN_se T E (r + 1)
    exact S.acQ (C.fr_ac (h r _ hn)) (ih (by omega) _)

include T in
/-- connectivity passes to the next stage -/
theorem step_ac (C : Con W) (hA : Cn A) (m : ℕ) (h : ∀ n ≤ m, Ac (IK A) n) :
    ∀ n ≤ m + 1, Ac (IK B) n := by
  have h1 : ∀ r, ∀ n ≤ m + 1, Ac (Sr A (Cst ℤ) (r + 2)) n := by
    intro r
    induction r with
    | zero => exact S.conn hA m _ (S.z' hA.z _) h
    | succ r ih =>
      intro n hn
      exact S.conn hA (m + 1) _ (S.z' hA.z _) ih n (by omega)
  have h2 := rN_ac T C hA.z (Cst ℤ) (m + 1) h1
  intro n hn
  refine S.ac_of_Fr ?_
  obtain ⟨S, -, -⟩ := rE_se T (Cst ℤ)
  cases n with
  | zero => exact S.acQ0 (C.fr_ac (Cst.ac ℤ _))
  | succ n =>
    refine S.acQ (C.fr_ac (Cst.ac ℤ _)) ?_
    obtain ⟨S, -, -⟩ := rN_se T (Cst ℤ) 0
    cases n with
    | zero => exact S.acQ0 (C.fr_ac (h _ (by omega)))
    | succ n => exact S.acQ (C.fr_ac (h _ (by omega))) (h2 _ (by omega) 0)

/-- cycles are generated by the given simplices -/
def Gen (K : AF) (n : ℕ) (G : K.obj n → Prop) : Prop :=
  ∀ x : (IK K).obj n, (IK K).cy n x →
    ∃ y ∈ AddSubgroup.closure {y | ∃ z, G z ∧ y = S.mk (E := Cst ℤ) z (1 : ℤ)}, (IK K).bd n (x - y)

theorem gen_key (k : ℕ) (G : A.obj (k + 1) → Prop) (G' : B.obj (k + 2) → Prop)
    (hG : ∀ z, G z → ∃ c : W.obj (k + 2), W.res (Fin.succAbove 0) c = T.i.app _ z ∧
      (∀ i : Fin (k + 1), W.res i.succ.succAbove c = 0) ∧ G' (T.p.app _ c)) (g : (IK A).obj (k + 1))
    (hg : g ∈ AddSubgroup.closure {y | ∃ z, G z ∧ y = S.mk (E := Cst ℤ) z (1 : ℤ)}) :
    ∃ u : (IK W).obj (k + 2), (S.mp T.p (AH.one _)).app _ u ∈
        AddSubgroup.closure {y | ∃ z, G' z ∧ y = S.mk (E := Cst ℤ) z (1 : ℤ)} ∧
      (Fr W.pt (Cst ℤ)).d (k + 1) ((S.i W (Cst ℤ)).app _ u)
        = (rD T (Cst ℤ) 0).app _ ((Fr.ze W (Sr A (Cst ℤ) 1)).app (k + 1) g) := by
  induction hg using AddSubgroup.closure_induction with
  | mem g hg =>
    obtain ⟨z, hz, rfl⟩ := hg
    obtain ⟨c, hc1, hc2, hc3⟩ := hG z hz
    refine ⟨S.mk c (1 : ℤ), ?_, ?_⟩
    · rw [S.mp_mk]
      exact AddSubgroup.subset_closure ⟨_, hc3, rfl⟩
    · rw [← (S.i W (Cst ℤ)).d]
      have : (IK W).d (k + 1) (S.mk c (1 : ℤ)) = S.mk (E := Cst ℤ) (T.i.app _ z) (1 : ℤ) := by
        rw [AF.d_apply, Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ => ?_]
        · rw [S.res_mk, hc1]
          simp
        · rw [S.res_mk, hc2, S.mk_zero, smul_zero]
      rw [this, S.i_mk]
      refine Eq.symm ((rD_mk T (Cst ℤ) 0 _ _ _ _).trans ?_)
      rw [zero_add]
      show _ - (single 0 (0 : ℤ) : (Fr W.pt (Cst ℤ)).obj (k + 1)) = _
      rw [single_zero, sub_zero]
  | zero => exact ⟨0, by rw [map_zero]; exact zero_mem _, by rw [map_zero, map_zero, map_zero, map_zero]⟩
  | add a b _ _ iha ihb =>
    obtain ⟨u, h1, h2⟩ := iha
    obtain ⟨u', h1', h2'⟩ := ihb
    exact ⟨u + u', by rw [map_add]; exact add_mem h1 h1', by
      rw [map_add, map_add, h2, h2', map_add, map_add]⟩
  | neg a _ iha =>
    obtain ⟨u, h1, h2⟩ := iha
    exact ⟨-u, by rw [map_neg]; exact neg_mem h1, by
      rw [map_neg, map_neg, h2, map_neg, map_neg]⟩

theorem step_gen (C : Con W) (hA : Subsingleton (A.obj 0)) (k : ℕ)
    (hA2 : ∀ r, ∀ n ≤ k, Ac (Sr A (Cst ℤ) (r + 2)) n)
    (G : A.obj (k + 1) → Prop) (G' : B.obj (k + 2) → Prop)
    (hG : ∀ z, G z → ∃ c : W.obj (k + 2), W.res (Fin.succAbove 0) c = T.i.app _ z ∧
      (∀ i : Fin (k + 1), W.res i.succ.succAbove c = 0) ∧ G' (T.p.app _ c))
    (h : Gen A (k + 1) G) : Gen B (k + 2) G' := by
  intro x hx
  obtain ⟨S₀, h1, h2⟩ := rE_se T (Cst ℤ)
  obtain ⟨S₁, h3, h4⟩ := rN_se T (Cst ℤ) 0
  obtain ⟨e, y, he, hy, hyc⟩ := S₀.con ((S.i B _).app _ x) ((S.i B _).cy hx)
  obtain ⟨e', y', he', hy', hyc'⟩ := S₁.con y hyc
  obtain ⟨v, rfl⟩ := rN_ac T C hA (Cst ℤ) k hA2 k le_rfl 0 y' hyc'
  let e₂ := e' - S₁.i.app _ v
  have he₂ : S₁.p.app _ e₂ = y := by rw [map_sub, S₁.pi, sub_zero, he']
  have hc₂ : (Fr W.pt (Sr A (Cst ℤ) 1)).cy (k + 1) e₂ := by
    show (Fr W.pt (Sr A (Cst ℤ) 1)).d k _ = 0
    rw [map_sub, ← hy', S₁.i.d, sub_self]
  obtain ⟨g, hg, hgb⟩ := h ((Fr.su W.pt (IK A)).app _ e₂) ((Fr.su W.pt (IK A)).cy hc₂)
  obtain ⟨u, hu1, hu2⟩ := gen_key T k G G' hG g hg
  refine ⟨_, hu1, ?_⟩
  obtain ⟨w, hw⟩ := S₁.p.bd (C.fr_ze' (E := Sr A (Cst ℤ) 1) e₂ hc₂ g hgb)
  have hd : (Fr W.pt (Cst ℤ)).d (k + 1) (e - (S.i W (Cst ℤ)).app _ u - S₀.i.app _ w) = 0 := by
    have h7 : S₀.i.app (k + 1) (S₁.p.app (k + 1) ((Fr.ze W (Sr A (Cst ℤ) 1)).app (k + 1) g))
        = (rD T (Cst ℤ) 0).app (k + 1) ((Fr.ze W (Sr A (Cst ℤ) 1)).app (k + 1) g) := by
      rw [h1]; exact h4 _ _
    rw [map_sub, map_sub, hu2, ← S₀.i.d, hw, map_sub, he₂, map_sub, hy, h7]
    exact sub_self _
  have hd' : (Fr W.pt (Cst ℤ)).bd (k + 2) (e - (S.i W (Cst ℤ)).app _ u - S₀.i.app _ w) :=
    C.fr_ac (Cst.ac ℤ (k + 2)) _ hd
  have h6 := (S.prh B (Cst ℤ)).bd (S₀.p.bd hd')
  rw [map_sub, S₀.pi, sub_zero, map_sub, he, h2] at h6
  rw [show (rE T (Cst ℤ)).app _ ((S.i W (Cst ℤ)).app _ u)
    = (S.i B (Cst ℤ)).app _ ((S.mp T.p (AH.one _)).app _ u) from S.i_mp _ _ _, ← map_sub] at h6
  rwa [show ∀ x, (S.prh B (Cst ℤ)).app (k + 2) ((S.i B (Cst ℤ)).app _ x) = x from
    fun x => S.pr_i x] at h6

end steps

end OMA.Hm

end

end MoD8

section MoD9

noncomputable section

namespace OMA.Hm

open Finsupp

/-- unreduced cycles -/
def uc (E : AF) : ∀ n, E.obj (n + 1) → Prop
  | 0, _ => True
  | n + 1, x => E.d (n + 1) x = 0

theorem AH.uc {E F : AF} (φ : AH E F) {n : ℕ} {x : E.obj (n + 1)} (h : uc E n x) :
    uc F n (φ.app _ x) := by
  cases n with
  | zero => trivial
  | succ n => exact φ.cy (n := n + 2) h

/-- integral chains -/
abbrev ZK (K : AF) : AF := Fr K.pt (Cst ℤ)

/-- doubling -/
abbrev TZ (K : AF) : AH (ZK K) (ZK K) := Fr.mp (tw K) (AH.one _)

theorem Cn.ac1 {K : AF} (hK : Cn K) : Ac (ZK K) 1 := by
  obtain ⟨T, -, -⟩ := Fr.se K (Cst ℤ)
  exact T.acE (S.ac1 hK _) (Cst.ac ℤ 1)

/-- pure weights -/
def Wt (K : AF) (n : ℕ) : Prop := ∀ x : (ZK K).obj (n + 1), uc (ZK K) n x →
  ∃ k, (ZK K).bd (n + 1) ((Op (TZ K) (List.replicate k n)).app _ x)

theorem cy_of_su {K : AF} (hK : Subsingleton (K.obj 0)) (x : (ZK K).obj 1)
    (h : (Fr.su K.pt (Cst ℤ)).app 1 x = 0) : (ZK K).cy 1 x := by
  have h1 : (Fr.su K.pt (Cst ℤ)).app 0 ((ZK K).d 0 x) = 0 := by rw [AH.d, h, map_zero]
  have h2 : ∀ y : (ZK K).obj 0, y = single 0 ((Fr.su K.pt (Cst ℤ)).app 0 y) := by
    intro y
    refine Fr.ext (φ := AddMonoidHom.id _) (ψ := (singleAddHom 0 : ℤ →+ (ZK K).obj 0).comp
      ((Fr.su K.pt (Cst ℤ)).app 0)) (fun a e => ?_) y
    show (single a e : (ZK K).obj 0) = single 0 ((Fr.su K.pt (Cst ℤ)).app 0 _)
    rw [Fr.su_single, hK.elim a 0]
  show (ZK K).d 0 x = 0
  rw [h2 ((ZK K).d 0 x), h1, single_zero]

theorem Wt.zero {K : AF} (hK : Cn K) : Wt K 0 := by
  intro x _
  refine ⟨1, hK.ac1 _ (cy_of_su hK.z _ ?_)⟩
  rw [show List.replicate 1 0 = [0] from rfl, Op_cons, Op_nil, map_sub, map_zsmul, S.su_mp]
  show _ - (2 ^ 0 : ℤ) • _ = (0 : (Cst ℤ).obj 1)
  rw [pow_zero, one_smul]
  exact sub_self _

section shift
variable {Q : AF} (γ : ∀ n, Q.obj n) (hγ : ∀ {m n : ℕ} (f : Fin m → Fin n), Q.res f (γ n) = γ m)

/-- translation -/
def Fr.sh : AH (ZK Q) (ZK Q) :=
  Fr.lift (F := ZK Q) (fun n q => (singleAddHom (q + γ n) : ℤ →+ (ZK Q).obj n)) fun f y e => by
    show (single (Q.res f y + γ _) _ : (ZK Q).obj _) = (ZK Q).res f (single (y + γ _) _)
    rw [Fr.res_single]
    show _ = (single (Q.res f (y + γ _)) _ : (ZK Q).obj _)
    rw [map_add, hγ]

theorem Fr.sh_single {n : ℕ} (q : Q.obj n) (e : ℤ) :
    (Fr.sh γ hγ).app n (single q e : (ZK Q).obj n) = (single (q + γ n) e : (ZK Q).obj n) :=
  Fr.lift_single _ _ _ _

/-- difference -/
def Fr.gm : AH (ZK Q) (ZK Q) := (Fr.sh γ hγ).add (AH.smul (-1) (AH.one _))

theorem Fr.gm_app {n : ℕ} (x : (ZK Q).obj n) :
    (Fr.gm γ hγ).app n x = (Fr.sh γ hγ).app n x - x := by
  show _ + (-1 : ℤ) • x = _
  rw [neg_one_smul, ← sub_eq_add_neg]

theorem Fr.sh_apply {n : ℕ} (x : (ZK Q).obj n) (q : Q.obj n) :
    ((Fr.sh γ hγ).app n x : Q.obj n →₀ ℤ) (q + γ n) = (x : Q.obj n →₀ ℤ) q := by
  classical
  refine Fr.ext (φ := (Finsupp.applyAddHom (q + γ n) : (ZK Q).obj n →+ ℤ).comp ((Fr.sh γ hγ).app n))
    (ψ := (Finsupp.applyAddHom q : (ZK Q).obj n →+ ℤ)) (fun a e => ?_) x
  show ((Fr.sh γ hγ).app n (single a e) : Q.obj n →₀ ℤ) (q + γ n) = (single a e : Q.obj n →₀ ℤ) q
  rw [Fr.sh_single]
  show (single (a + γ n) e : Q.obj n →₀ ℤ) (q + γ n) = _
  rw [single_apply, single_apply]
  simp only [add_left_inj]

theorem Fr.gm_inj {n : ℕ} (hf : ∀ k : ℤ, k • γ n = 0 → k = 0) (x : (ZK Q).obj n)
    (h : (Fr.gm γ hγ).app n x = 0) : x = 0 := by
  rw [Fr.gm_app, sub_eq_zero] at h
  have h1 : ∀ q, (x : Q.obj n →₀ ℤ) (q + γ n) = (x : Q.obj n →₀ ℤ) q := by
    intro q
    conv_lhs => rw [← h]
    exact Fr.sh_apply γ hγ x q
  have h2 : ∀ (k : ℕ) q, (x : Q.obj n →₀ ℤ) (q + k • γ n) = (x : Q.obj n →₀ ℤ) q := by
    intro k
    induction k with
    | zero => intro q; rw [zero_smul, add_zero]
    | succ k ih => intro q; rw [succ_nsmul, ← add_assoc, h1, ih]
  refine Finsupp.ext fun q => ?_
  by_contra hq
  have h3 : Set.InjOn (fun k : ℕ => q + k • γ n) Set.univ := by
    intro a _ b _ hab
    have h4 : (a : ℕ) • γ n = b • γ n := add_left_cancel hab
    have := hf ((a : ℤ) - b) (by rw [sub_smul, natCast_zsmul, natCast_zsmul, h4, sub_self])
    omega
  refine Set.infinite_univ (α := ℕ) (Set.Finite.of_finite_image (f := fun k : ℕ => q + k • γ n) ?_ h3)
  refine (x : Q.obj n →₀ ℤ).support.finite_toSet.subset ?_
  rintro _ ⟨k, -, rfl⟩
  exact Finsupp.mem_support_iff.mpr (by rw [h2]; exact hq)

theorem Fr.gm_ex {n : ℕ} (k : ℤ) (q : Q.obj n) (e : ℤ) : ∃ y, (Fr.gm γ hγ).app n y
    = (single (q + k • γ n) e : (ZK Q).obj n) - (single q e : (ZK Q).obj n) := by
  induction k using Int.induction_on with
  | zero => exact ⟨0, by rw [map_zero, zero_smul, add_zero, sub_self]⟩
  | succ k ih =>
    obtain ⟨y, hy⟩ := ih
    refine ⟨y + single (q + (k : ℤ) • γ n) e, ?_⟩
    rw [map_add, hy, Fr.gm_app, Fr.sh_single, add_smul, one_smul, add_assoc]
    abel
  | pred k ih =>
    obtain ⟨y, hy⟩ := ih
    refine ⟨y - single (q + (-(k : ℤ) - 1) • γ n) e, ?_⟩
    rw [map_sub, hy, Fr.gm_app, Fr.sh_single, add_assoc,
      show (-(k : ℤ) - 1) • γ n + γ n = (-(k : ℤ)) • γ n by rw [sub_smul, one_smul, sub_add_cancel]]
    abel

end shift

end OMA.Hm

end

end MoD9

section MoD10

noncomputable section

namespace OMA.Hm

open Finsupp

section htp
variable {Q : AF} (γ : ∀ n, Q.obj n) (hγ : ∀ {m n : ℕ} (f : Fin m → Fin n), Q.res f (γ n) = γ m)
  (η : ∀ {n : ℕ}, (Fin n → Bool) → Q.obj n)
  (hη : ∀ {m n : ℕ} (f : Fin m → Fin n) (θ : Fin n → Bool), Q.res f (η θ) = η (θ ∘ f))
  (h1 : ∀ n, η (fun _ : Fin n => true) = 0) (h0 : ∀ n, η (fun _ : Fin n => false) = γ n)

omit γ hγ hη h1 h0 in
/-- translation at one level -/
def Fr.tr {n : ℕ} (q : Q.obj n) : (ZK Q).obj n →+ (ZK Q).obj n :=
  liftAddHom fun a => (singleAddHom (a + q) : ℤ →+ (ZK Q).obj n)

omit γ hγ hη h1 h0 in
theorem Fr.tr_single {n : ℕ} (q a : Q.obj n) (e : ℤ) :
    Fr.tr q (single a e : (ZK Q).obj n) = (single (a + q) e : (ZK Q).obj n) := by
  simp [Fr.tr]

omit γ hγ hη h1 h0 in
theorem Fr.tr_res {m n : ℕ} (f : Fin m → Fin n) (q : Q.obj n) (x : (ZK Q).obj n) :
    (ZK Q).res f (Fr.tr q x) = Fr.tr (Q.res f q) ((ZK Q).res f x) := by
  refine Fr.ext (φ := ((ZK Q).res f).comp (Fr.tr q)) (ψ := (Fr.tr (Q.res f q)).comp ((ZK Q).res f))
    (fun a e => ?_) x
  show (ZK Q).res f (Fr.tr q (single a e : (ZK Q).obj n))
    = Fr.tr (Q.res f q) ((ZK Q).res f (single a e : (ZK Q).obj n))
  rw [Fr.tr_single, Fr.res_single, Fr.res_single]
  refine Eq.trans ?_ (Fr.tr_single _ _ _).symm
  show (single (Q.res f (a + q)) _ : (ZK Q).obj m) = _
  rw [map_add]

/-- the translation homotopy -/
def Fr.shp : PH (ZK Q) where
  H {n} θ := Fr.tr (η θ)
  nat {m n} f θ x := by rw [← hη f θ]; exact Fr.tr_res f _ x

include hη h1 h0 in
theorem Fr.gm_bd (hQ : Cn Q) (n : ℕ) (x : (ZK Q).obj (n + 1)) (hx : uc (ZK Q) n x) :
    (ZK Q).bd (n + 1) ((Fr.gm γ hγ).app _ x) := by
  cases n with
  | zero =>
    refine hQ.ac1 _ (cy_of_su hQ.z _ ?_)
    refine Fr.ext (φ := ((Fr.su Q.pt (Cst ℤ)).app 1).comp ((Fr.gm γ hγ).app 1)) (ψ := 0) (fun q e => ?_) x
    show (Fr.su Q.pt (Cst ℤ)).app 1 ((Fr.gm γ hγ).app 1 (single q e)) = 0
    rw [Fr.gm_app, Fr.sh_single, map_sub, Fr.su_single, Fr.su_single, sub_self]
  | succ n =>
    have := AF.bd_neg ((Fr.shp (Q := Q) η hη).htpy x hx)
    rw [neg_sub] at this
    refine cast (congrArg _ ?_) this
    refine Fr.ext (φ := (Fr.shp (Q := Q) η hη).H (fun _ => false) - (Fr.shp (Q := Q) η hη).H (fun _ => true))
      (ψ := (Fr.gm γ hγ).app _) (fun q e => ?_) x
    show Fr.tr (η _) (single q e : (ZK Q).obj _) - Fr.tr (η _) (single q e : (ZK Q).obj _) = _
    rw [Fr.tr_single, Fr.tr_single, h1, h0, Fr.gm_app, Fr.sh_single, add_zero]

theorem Fr.gm_single {n : ℕ} (q : Q.obj n) (e : ℤ) : (Fr.gm γ hγ).app n (single q e : (ZK Q).obj n)
    = (single (q + γ n) e : (ZK Q).obj n) - (single q e : (ZK Q).obj n) := by
  rw [Fr.gm_app, Fr.sh_single]

theorem TZ_single {n : ℕ} (q : Q.obj n) (e : ℤ) : (TZ Q).app n (single q e : (ZK Q).obj n)
    = (single (q + q) e : (ZK Q).obj n) := Fr.mp_single _ _ _ _

theorem Fr.gm_T {n : ℕ} (x : (ZK Q).obj n) : (TZ Q).app n ((Fr.gm γ hγ).app n x)
    = (Fr.gm γ hγ).app n ((Fr.gm γ hγ).app n ((TZ Q).app n x) + (2 : ℤ) • (TZ Q).app n x) := by
  refine Fr.ext (φ := ((TZ Q).app n).comp ((Fr.gm γ hγ).app n)) (ψ := ((Fr.gm γ hγ).app n).comp
    (((Fr.gm γ hγ).app n).comp ((TZ Q).app n) + (2 : ℤ) • (TZ Q).app n)) (fun q e => ?_) x
  show (TZ Q).app n ((Fr.gm γ hγ).app n (single q e)) = (Fr.gm γ hγ).app n
    ((Fr.gm γ hγ).app n ((TZ Q).app n (single q e)) + (2 : ℤ) • (TZ Q).app n (single q e))
  rw [Fr.gm_single, map_sub, TZ_single, TZ_single, Fr.gm_single, map_add, map_sub, map_zsmul,
    Fr.gm_single, Fr.gm_single, show q + γ n + (q + γ n) = q + q + γ n + γ n by abel, two_smul]
  abel

end htp

/-- division by one infinite cyclic subgroup -/
theorem wt_step {N Q Q' : AF} (R : SE N Q Q') (γ : ∀ n, Q.obj n)
    (hγ : ∀ {m n : ℕ} (f : Fin m → Fin n), Q.res f (γ n) = γ m)
    (hN : ∀ n (a : N.obj n), ∃ k : ℤ, R.i.app n a = k • γ n) (hρ : ∀ n, R.p.app n (γ n) = 0)
    (hf : ∀ n (k : ℤ), k • γ (n + 1) = 0 → k = 0)
    (η : ∀ {n : ℕ}, (Fin n → Bool) → Q.obj n)
    (hη : ∀ {m n : ℕ} (f : Fin m → Fin n) (θ : Fin n → Bool), Q.res f (η θ) = η (θ ∘ f))
    (h1 : ∀ n, η (fun _ : Fin n => true) = 0) (h0 : ∀ n, η (fun _ : Fin n => false) = γ n)
    (hQ : Cn Q) (hQ' : Cn Q') (h : ∀ n, Wt Q n) : ∀ n, Wt Q' n := by
  have hG : ∀ n (x : (ZK Q).obj n), (rE R (Cst ℤ)).app n ((Fr.gm γ hγ).app n x) = 0 := by
    intro n x
    refine Fr.ext (φ := ((rE R (Cst ℤ)).app n).comp ((Fr.gm γ hγ).app n)) (ψ := 0) (fun q e => ?_) x
    show (rE R (Cst ℤ)).app n ((Fr.gm γ hγ).app n (single q e)) = 0
    rw [Fr.gm_app, Fr.sh_single, map_sub, rE_single, rE_single, map_add, hρ, add_zero, sub_self]
  have hE : ∀ n (x : (ZK Q).obj n), (rE R (Cst ℤ)).app n x = 0 → ∃ y, (Fr.gm γ hγ).app n y = x := by
    intro n x hx
    obtain ⟨z, rfl⟩ := rE_ex R (Cst ℤ) n x hx
    induction z using Finsupp.induction_linear with
    | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
    | add a b ha hb =>
      obtain ⟨a', ha⟩ := ha (rE_D _ _ _ _); obtain ⟨b', hb⟩ := hb (rE_D _ _ _ _)
      exact ⟨a' + b', by rw [map_add, map_add, ha, hb]⟩
    | single w y =>
      refine S.ind (K := N) (E := Cst ℤ) (p := fun y => ∃ y', (Fr.gm γ hγ).app n y'
        = (rD R (Cst ℤ) 0).app n (single w y : (Fr Q.pt (Sr N (Cst ℤ) 1)).obj n)) ?_ ?_ ?_ y
      · exact ⟨0, by rw [map_zero, single_zero, map_zero]⟩
      · rintro a b ⟨a', ha⟩ ⟨b', hb⟩
        exact ⟨a' + b', by rw [map_add, single_add, map_add, ha, hb]⟩
      · intro a e
        obtain ⟨k, hk⟩ := hN n a
        obtain ⟨y, hy⟩ := Fr.gm_ex γ hγ k w e
        refine ⟨y, hy.trans (Eq.symm ((rD_mk R (Cst ℤ) 0 n _ _ _).trans ?_))⟩
        rw [hk]
        show _ - (single w (0 : ℤ) : (ZK Q).obj n) = _
        rw [single_zero, sub_zero]
  have hT : ∀ n (x : (ZK Q).obj n),
      (rE R (Cst ℤ)).app n ((TZ Q).app n x) = (TZ Q').app n ((rE R (Cst ℤ)).app n x) := rE_U R _
  obtain ⟨S₀, -, hS⟩ := rE_se R (Cst ℤ)
  have hs : ∀ n, Function.Surjective ((rE R (Cst ℤ)).app n) := by
    intro n; rw [← hS]; exact S₀.sur n
  intro n
  cases n with
  | zero => exact Wt.zero hQ'
  | succ m =>
    -- iteration
    have it : ∀ k (x : (ZK Q).obj (m + 2)) (y : (ZK Q).obj (m + 1)), uc (ZK Q) m y →
        (ZK Q).d (m + 1) x = (Fr.gm γ hγ).app _ y →
        (ZK Q).bd (m + 1) ((Op (TZ Q) (List.replicate k m)).app _ y) →
        ∃ x₂ y₂, (rE R (Cst ℤ)).app _ x₂
          = (Op (TZ Q') (List.replicate k (m + 1))).app _ ((rE R (Cst ℤ)).app _ x) ∧
          (ZK Q).bd (m + 1) y₂ ∧ (ZK Q).d (m + 1) x₂ = (Fr.gm γ hγ).app _ y₂ := by
      intro k
      induction k with
      | zero => exact fun x y _ hx hy => ⟨x, y, rfl, hy, hx⟩
      | succ k ih =>
        intro x y hy hx hb
        obtain ⟨z, hz⟩ := Fr.gm_bd γ hγ η hη h1 h0 hQ m _ ((TZ Q).uc hy)
        have g1 : uc (ZK Q) m ((2 : ℤ) • ((TZ Q).app _ y - (2 ^ m : ℤ) • y)) := by
          have e4 := (TZ Q).uc hy
          cases m with
          | zero => trivial
          | succ m =>
            have e5 : (ZK Q).d (m + 1) y = 0 := hy
            have e6 : (ZK Q).d (m + 1) ((TZ Q).app _ y) = 0 := e4
            show (ZK Q).d (m + 1) _ = 0
            rw [map_zsmul, map_sub, map_zsmul, e5, e6, smul_zero, sub_zero, smul_zero]
        have g2 : (ZK Q).d (m + 1) ((TZ Q).app _ x - (2 ^ (m + 1) : ℤ) • x - (Fr.gm γ hγ).app _ z)
            = (Fr.gm γ hγ).app _ ((2 : ℤ) • ((TZ Q).app _ y - (2 ^ m : ℤ) • y)) := by
          rw [map_sub, map_sub, map_zsmul, ← (TZ Q).d, hx, ← (Fr.gm γ hγ).d, hz, Fr.gm_T,
            map_add, map_zsmul (Fr.gm γ hγ |>.app _) (2 : ℤ), map_zsmul (Fr.gm γ hγ |>.app _) (2 : ℤ),
            map_sub, map_zsmul (Fr.gm γ hγ |>.app _) (2 ^ m : ℤ), smul_sub, smul_smul, pow_succ,
            mul_comm (2 ^ m : ℤ) 2]
          abel
        have g3 : (ZK Q).bd (m + 1) ((Op (TZ Q) (List.replicate k m)).app _
            ((2 : ℤ) • ((TZ Q).app _ y - (2 ^ m : ℤ) • y))) := by
          rw [map_zsmul]
          refine AF.bd_zsmul _ ?_
          rwa [List.replicate_succ, Op_cons] at hb
        obtain ⟨x₂, y₂, e1, e2, e3⟩ := ih _ _ g1 g2 g3
        refine ⟨x₂, y₂, ?_, e2, e3⟩
        rw [e1, map_sub, hG, sub_zero, map_sub, hT, map_zsmul, List.replicate_succ, Op_cons]
    intro x' hx'
    obtain ⟨x, rfl⟩ := hs _ x'
    have hx' : (ZK Q').d (m + 1) _ = 0 := hx'
    obtain ⟨y, hy⟩ := hE _ ((ZK Q).d (m + 1) x) (by rw [AH.d, hx'])
    have hyc : uc (ZK Q) m y := by
      cases m with
      | zero => trivial
      | succ m =>
        refine Fr.gm_inj γ hγ (hf m) _ ?_
        rw [AH.d, hy, AF.dd]
    obtain ⟨k, hk⟩ := h m y hyc
    obtain ⟨x₂, y₂, e1, ⟨u, rfl⟩, e3⟩ := it k x y hyc hy.symm hk
    obtain ⟨k', hk'⟩ := h (m + 1) (x₂ - (Fr.gm γ hγ).app _ u) (by
      show (ZK Q).d (m + 1) _ = 0
      rw [map_sub, e3, ← AH.d, sub_self])
    refine ⟨k + k', ?_⟩
    have := (rE R (Cst ℤ)).bd hk'
    rw [Op_map _ _ _ hT, map_sub, hG, sub_zero, e1, ← Op_append, List.replicate_append_replicate] at this
    exact this

end OMA.Hm

end

end MoD10

section MoD11

noncomputable section

namespace OMA.Hm

open Finsupp

theorem Con.cn {K : AF} (C : Con K) (hz : Subsingleton (K.obj 0)) : Cn K := by
  refine ⟨hz, fun a => ?_⟩
  let θ : Fin 2 → Bool := fun i => decide (i = 0)
  refine ⟨C.P.H θ (K.res (fun _ => 0) a), ?_, ?_⟩
  · rw [C.P.nat, show θ ∘ (fun _ : Fin 1 => (0 : Fin 2)) = fun _ => true from by funext i; simp [θ], C.h1]
  · rw [C.P.nat, show θ ∘ (fun _ : Fin 1 => (1 : Fin 2)) = fun _ => false from by funext i; simp [θ], C.h0,
      K.res_comp]
    conv_rhs => rw [← K.res_id a]
    congr 2
    funext i
    exact Subsingleton.elim _ _

theorem Cn.of_sur {K K' : AF} (h : Cn K) (φ : AH K K') (hs : ∀ n, Function.Surjective (φ.app n)) :
    Cn K' := by
  refine ⟨⟨fun a b => ?_⟩, fun a => ?_⟩
  · obtain ⟨a, rfl⟩ := hs _ a
    obtain ⟨b, rfl⟩ := hs _ b
    rw [h.z.elim a b]
  · obtain ⟨a, rfl⟩ := hs _ a
    obtain ⟨γ, h1, h2⟩ := h.c a
    exact ⟨φ.app _ γ, by rw [← φ.nat, h1, map_zero], by rw [← φ.nat, h2]⟩

theorem Fr.mp_mp {K K' K'' E E' E'' : AF} (κ : AH K K') (φ : AH E E') (κ' : AH K' K'')
    (φ' : AH E' E'') {n : ℕ} (x : (Fr K.pt E).obj n) :
    (Fr.mp κ' φ').app n ((Fr.mp κ φ).app n x) = (Fr.mp (κ'.comp κ) (φ'.comp φ)).app n x := by
  refine Fr.ext (φ := ((Fr.mp κ' φ').app n).comp ((Fr.mp κ φ).app n))
    (ψ := (Fr.mp (κ'.comp κ) (φ'.comp φ)).app n) (fun a e => ?_) x
  show (Fr.mp κ' φ').app n ((Fr.mp κ φ).app n (single a e)) = _
  rw [Fr.mp_single, Fr.mp_single, Fr.mp_single]
  rfl

/-- maps of integral chains -/
abbrev Zm {K K' : AF} (κ : AH K K') : AH (ZK K) (ZK K') := Fr.mp κ (AH.one _)

theorem Zm.T {K K' : AF} (κ : AH K K') {n : ℕ} (x : (ZK K).obj n) :
    (Zm κ).app n ((TZ K).app n x) = (TZ K').app n ((Zm κ).app n x) := by
  rw [Fr.mp_mp, Fr.mp_mp]
  refine Fr.ext (φ := (Fr.mp (κ.comp (tw K)) _).app n) (ψ := (Fr.mp ((tw K').comp κ) _).app n)
    (fun a e => ?_) x
  rw [Fr.mp_single, Fr.mp_single]
  show (single (κ.app n (a + a)) _ : (ZK K').obj n) = (single (κ.app n a + κ.app n a) _ : (ZK K').obj n)
  rw [map_add]

theorem Zm.congr {K K' : AF} {κ κ' : AH K K'} (h : ∀ n x, κ.app n x = κ'.app n x) {n : ℕ}
    (x : (ZK K).obj n) : (Zm κ).app n x = (Zm κ').app n x := by
  refine Fr.ext (φ := (Zm κ).app n) (ψ := (Zm κ').app n) (fun a e => ?_) x
  rw [Fr.mp_single, Fr.mp_single, h]

theorem Zm.one {K : AF} {κ : AH K K} (h : ∀ n x, κ.app n x = x) {n : ℕ}
    (x : (ZK K).obj n) : (Zm κ).app n x = x := by
  refine Fr.ext (φ := (Zm κ).app n) (ψ := AddMonoidHom.id _) (fun a e => ?_) x
  rw [Fr.mp_single, h]
  rfl

theorem Zm.sur {K K' : AF} (κ : AH K K') (hs : ∀ n, Function.Surjective (κ.app n)) (n : ℕ) :
    Function.Surjective ((Zm κ).app n) := by
  intro x
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨x, rfl⟩ := hx; obtain ⟨y, rfl⟩ := hy
    exact ⟨x + y, map_add _ _ _⟩
  | single b e =>
    obtain ⟨w, rfl⟩ := hs n b
    exact ⟨single w e, Fr.mp_single _ _ _ _⟩

theorem Wt.of_retract {K K' : AF} (φ : AH K K') (ψ : AH K' K) (h : ∀ n x, φ.app n (ψ.app n x) = x)
    {n : ℕ} (hw : Wt K n) : Wt K' n := by
  intro x hx
  obtain ⟨k, hk⟩ := hw _ ((Zm ψ).uc hx)
  refine ⟨k, ?_⟩
  have := (Zm φ).bd hk
  rwa [Op_map _ _ _ (fun n x => Zm.T φ x), Fr.mp_mp,
    show (Fr.mp (φ.comp ψ) ((AH.one _).comp (AH.one _))).app _ x = x from Zm.one h x] at this

theorem Con.wt {K : AF} (C : Con K) (hz : Subsingleton (K.obj 0)) (n : ℕ) : Wt K n := by
  cases n with
  | zero => exact Wt.zero (C.cn hz)
  | succ n => exact fun x hx => ⟨0, C.fr_ac (Cst.ac ℤ _) x hx⟩

/-- exhaustion by free extensions of rank one -/
structure Flt (L : Type) [AddCommGroup L] where
  P : ℕ → AddSubgroup L
  g : ℕ → L
  z : P 0 = ⊥
  s : ∀ N, P (N + 1) = P N ⊔ AddSubgroup.zmultiples (g N)
  f : ∀ N (k : ℤ), k • g N ∈ P N → k = 0
  e : ∀ a, ∃ N, a ∈ P N

section base
variable {A W B : AF} (T : SE A W B)

/-- constant elements -/
def io (n : ℕ) : A.obj 1 →+ W.obj n := (T.i.app n).comp (A.res fun _ => 0)

theorem io_res {m n : ℕ} (f : Fin m → Fin n) (a : A.obj 1) : W.res f (io T n a) = io T m a := by
  show W.res f (T.i.app n _) = T.i.app m _
  rw [← T.i.nat, A.res_comp]
  rfl

theorem io_inj (n : ℕ) (a : A.obj 1) (h : io T (n + 1) a = 0) : a = 0 := by
  have h1 := T.inj _ _ h
  have h2 := congrArg (A.res fun _ : Fin 1 => (0 : Fin (n + 1))) h1
  rw [A.res_comp, map_zero] at h2
  rw [← h2]
  conv_lhs => rw [← A.res_id a]
  congr 2
  funext i
  exact Subsingleton.elim _ _

/-- quotients by constant subgroups -/
abbrev QA (P : AddSubgroup (A.obj 1)) : AF where
  obj n := W.obj n ⧸ P.map (io T n)
  grp n := inferInstance
  res {m n} f := QuotientAddGroup.map _ _ (W.res f) (by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, ha, (io_res T f a).symm⟩)
  res_id x := by
    induction x using QuotientAddGroup.induction_on with
    | H x => exact congrArg _ (W.res_id x)
  res_comp f g x := by
    induction x using QuotientAddGroup.induction_on with
    | H x => exact congrArg _ (W.res_comp f g x)

/-- the projection -/
def QA.p (P : AddSubgroup (A.obj 1)) : AH W (QA T P) :=
  ⟨fun n => QuotientAddGroup.mk' _, fun _ _ => rfl⟩

theorem QA.p_sur (P : AddSubgroup (A.obj 1)) (n : ℕ) : Function.Surjective ((QA.p T P).app n) :=
  QuotientAddGroup.mk'_surjective _

theorem QA.p_zero (P : AddSubgroup (A.obj 1)) (n : ℕ) (w : W.obj n) :
    (QA.p T P).app n w = 0 ↔ ∃ a ∈ P, io T n a = w := by
  show (QuotientAddGroup.mk w : W.obj n ⧸ P.map (io T n)) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  exact Iff.rfl

/-- maps out of the quotient -/
def QA.lift (P : AddSubgroup (A.obj 1)) {F : AF} (φ : AH W F) (h : ∀ n, ∀ a ∈ P, φ.app n (io T n a) = 0) :
    AH (QA T P) F where
  app n := QuotientAddGroup.lift _ (φ.app n) (by
    rintro _ ⟨a, ha, rfl⟩
    exact h n a ha)
  nat f x := by
    induction x using QuotientAddGroup.induction_on with
    | H x => exact φ.nat f x

theorem QA.lift_p (P : AddSubgroup (A.obj 1)) {F : AF} (φ : AH W F) (h) {n : ℕ} (w : W.obj n) :
    (QA.lift T P φ h).app n ((QA.p T P).app n w) = φ.app n w := rfl

theorem QA.wt (C : Con W) (hz : Subsingleton (W.obj 0)) (F : Flt (A.obj 1)) (N : ℕ) :
    ∀ n, Wt (QA T (F.P N)) n := by
  have hW := C.cn hz
  induction N with
  | zero =>
    intro n
    refine (C.wt hz n).of_retract (QA.p T _) (QA.lift T _ (AH.one W) ?_) ?_
    · intro n a ha
      rw [F.z] at ha
      rw [(AddSubgroup.mem_bot).mp ha, map_zero, map_zero]
    · intro n x
      obtain ⟨w, rfl⟩ := QA.p_sur T _ n x
      rfl
  | succ N ih =>
    have hle : F.P N ≤ F.P (N + 1) := by rw [F.s]; exact le_sup_left
    have hg : F.g N ∈ F.P (N + 1) := by
      rw [F.s]; exact AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _)
    let ρ : AH (QA T (F.P N)) (QA T (F.P (N + 1))) := QA.lift T _ (QA.p T _) fun n a ha =>
      (QA.p_zero T _ _ _).mpr ⟨a, hle ha, rfl⟩
    have hρ : ∀ n, Function.Surjective (ρ.app n) := by
      intro n x
      obtain ⟨w, rfl⟩ := QA.p_sur T _ n x
      exact ⟨(QA.p T _).app n w, rfl⟩
    obtain ⟨R, hR1, hR2⟩ := Ker.se ρ hρ
    refine wt_step R (fun n => (QA.p T _).app n (io T n (F.g N))) ?_ ?_ ?_ ?_
      (fun {n} θ => (QA.p T _).app n (C.P.H θ (io T n (F.g N)))) ?_ ?_ ?_
      (hW.of_sur _ (QA.p_sur T _)) (hW.of_sur _ (QA.p_sur T _)) ih
    · intro m n f
      rw [← (QA.p T _).nat, io_res]
    · intro n a
      have h1 : ρ.app n (R.i.app n a) = 0 := by
        have := R.pi n a
        rwa [hR2] at this
      obtain ⟨w, hw⟩ := QA.p_sur T _ n (R.i.app n a)
      rw [← hw] at h1 ⊢
      obtain ⟨b, hb, hb'⟩ := (QA.p_zero T _ n w).mp h1
      rw [F.s] at hb
      obtain ⟨p, hp, q, hq, rfl⟩ := AddSubgroup.mem_sup.mp hb
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hq
      refine ⟨k, ?_⟩
      rw [← hb', map_add, map_add, (QA.p_zero T _ n _).mpr ⟨p, hp, rfl⟩, zero_add, map_zsmul, map_zsmul]
    · intro n
      rw [hR2]
      exact (QA.p_zero T _ _ _).mpr ⟨_, hg, rfl⟩
    · intro n k hk
      rw [← map_zsmul, ← map_zsmul] at hk
      obtain ⟨b, hb, hb'⟩ := (QA.p_zero T _ _ _).mp hk
      rw [← sub_eq_zero, ← map_sub] at hb'
      have := sub_eq_zero.mp (io_inj T n _ hb')
      exact F.f N k (this ▸ hb)
    · intro m n f θ
      rw [← (QA.p T _).nat, C.P.nat, io_res]
    · intro n
      show (QA.p T _).app n _ = 0
      rw [C.h1, map_zero]
    · intro n
      show (QA.p T _).app n _ = _
      rw [C.h0]

include T in
/-- weights on the first stage -/
theorem base_wt (C : Con W) (hz : Subsingleton (W.obj 0)) (F : Flt (A.obj 1))
    (hA : ∀ n, Function.Surjective (A.res fun _ : Fin n => (0 : Fin 1))) (n : ℕ) : Wt B n := by
  have hmono : ∀ N M, N ≤ M → F.P N ≤ F.P M := by
    intro N M h
    induction h with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (by rw [F.s]; exact le_sup_left)
  have hlim : ∀ m (y : (Fr W.pt (Sr A (Cst ℤ) 1)).obj m), ∃ N, ∀ M, N ≤ M →
      (Zm (QA.p T (F.P M))).app m ((rD T (Cst ℤ) 0).app m y) = 0 := by
    intro m y
    induction y using Finsupp.induction_linear with
    | zero => exact ⟨0, fun M _ => by rw [map_zero, map_zero]⟩
    | add a b ha hb =>
      obtain ⟨N, hN⟩ := ha; obtain ⟨N', hN'⟩ := hb
      exact ⟨max N N', fun M hM => by
        rw [map_add, map_add, hN M (le_of_max_le_left hM), hN' M (le_of_max_le_right hM), add_zero]⟩
    | single w y =>
      refine S.ind (K := A) (E := Cst ℤ) (p := fun y => ∃ N, ∀ M, N ≤ M →
        (Zm (QA.p T (F.P M))).app m ((rD T (Cst ℤ) 0).app m
          (single w y : (Fr W.pt (Sr A (Cst ℤ) 1)).obj m)) = 0) ?_ ?_ ?_ y
      · exact ⟨0, fun M _ => by rw [single_zero, map_zero, map_zero]⟩
      · rintro a b ⟨N, hN⟩ ⟨N', hN'⟩
        exact ⟨max N N', fun M hM => by
          rw [single_add, map_add, map_add, hN M (le_of_max_le_left hM),
            hN' M (le_of_max_le_right hM), add_zero]⟩
      · intro a e
        obtain ⟨b, rfl⟩ := hA m a
        obtain ⟨N, hN⟩ := F.e b
        refine ⟨N, fun M hM => ?_⟩
        have h1 : (rD T (Cst ℤ) 0).app m (single w (S.mk (A.res (fun _ => 0) b) e) :
            (Fr W.pt (Sr A (Cst ℤ) 1)).obj m)
            = (single (w + io T m b) e : (ZK W).obj m) - (single w e : (ZK W).obj m) := by
          refine (rD_mk T (Cst ℤ) 0 m _ _ _).trans ?_
          show _ - (single w (0 : ℤ) : (ZK W).obj m) = _
          rw [single_zero, sub_zero]
          rfl
        refine (congrArg ((Zm (QA.p T (F.P M))).app m) h1).trans ?_
        rw [map_sub, Fr.mp_single, Fr.mp_single, map_add,
          (QA.p_zero T _ m _).mpr ⟨b, hmono _ _ hM hN, rfl⟩, add_zero, sub_self]
  have hB : Cn B := (C.cn hz).of_sur _ T.sur
  cases n with
  | zero => exact Wt.zero hB
  | succ n =>
    intro x' hx'
    obtain ⟨x, rfl⟩ := Zm.sur T.p T.sur _ x'
    have hx' : (ZK B).d (n + 1) _ = 0 := hx'
    obtain ⟨y, hy⟩ := rE_ex T (Cst ℤ) _ ((ZK W).d (n + 1) x) (by
      show (Zm T.p).app _ _ = 0
      rw [AH.d, hx'])
    obtain ⟨N, hN⟩ := hlim _ y
    have h1 : uc (ZK (QA T (F.P N))) (n + 1) ((Zm (QA.p T (F.P N))).app _ x) := by
      show (ZK _).d (n + 1) _ = 0
      rw [← AH.d, ← hy]
      exact hN N le_rfl
    obtain ⟨k, hk⟩ := QA.wt T C hz F N (n + 1) _ h1
    let τ : AH (QA T (F.P N)) B := QA.lift T _ T.p fun n a _ => T.pi _ _
    have := (Zm τ).bd hk
    refine ⟨k, ?_⟩
    rw [Op_map _ _ _ (fun n x => Zm.T τ x), Fr.mp_mp] at this
    exact this

end base

end OMA.Hm

end

end MoD11

section MoD12

noncomputable section

namespace OMA.Hm

open Finsupp

/-- mod two chains -/
abbrev F2 : AF := Cst (ZMod 2)

theorem nif_zero (m : ℕ) : (if 0 < (if m < 0 + 1 then m else m + 1) then (if m < 0 + 1 then m else m + 1) - 1
    else (if m < 0 + 1 then m else m + 1)) = m := by
  rcases m with _ | m <;> simp

theorem nif_one (m : ℕ) : (if 1 < (if m < 0 + 1 then m else m + 1) then (if m < 0 + 1 then m else m + 1) - 1
    else (if m < 0 + 1 then m else m + 1)) = m := by
  rcases m with _ | m <;> simp

section frob
variable {K : AF}

/-- multiplication of mod two chains -/
def mm {n : ℕ} : (Fr K.pt F2).obj n →+ (Fr K.pt F2).obj n →+ (Fr K.pt F2).obj n :=
  liftAddHom fun a => AddMonoidHom.mk'
    (fun r : ZMod 2 => (liftAddHom fun b : K.obj n =>
      (singleAddHom (a + b) : ZMod 2 →+ (Fr K.pt F2).obj n).comp (AddMonoidHom.mulLeft r)))
    fun r r' => by
      refine Finsupp.addHom_ext fun b s => ?_
      rw [AddMonoidHom.add_apply, liftAddHom_apply_single, liftAddHom_apply_single,
        liftAddHom_apply_single]
      show (single (a + b) ((r + r') * s) : (Fr K.pt F2).obj n)
        = single (a + b) (r * s) + single (a + b) (r' * s)
      rw [add_mul, single_add]

theorem mm_single {n : ℕ} (a b : K.obj n) (r s : ZMod 2) :
    mm (single a r : (Fr K.pt F2).obj n) (single b s : (Fr K.pt F2).obj n)
      = (single (a + b) (r * s) : (Fr K.pt F2).obj n) := by
  rw [mm, liftAddHom_apply_single]
  exact liftAddHom_apply_single _ _ _

theorem mm_res {m n : ℕ} (f : Fin m → Fin n) (x y : (Fr K.pt F2).obj n) :
    (Fr K.pt F2).res f (mm x y) = mm ((Fr K.pt F2).res f x) ((Fr K.pt F2).res f y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero, AddMonoidHom.zero_apply]
  | add x x' h h' => simp only [map_add, AddMonoidHom.add_apply, h, h']
  | single a r =>
    induction y using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add y y' h h' => simp only [map_add, h, h']
    | single b s =>
      rw [mm_single, Fr.res_single, Fr.res_single, Fr.res_single]
      refine Eq.trans ?_ (mm_single _ _ _ _).symm
      show (single (K.res f (a + b)) _ : (Fr K.pt F2).obj m) = _
      rw [map_add]
      rfl

theorem mm_comm {n : ℕ} (x y : (Fr K.pt F2).obj n) : mm x y = mm y x := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero, AddMonoidHom.zero_apply]
  | add x x' h h' => simp only [map_add, AddMonoidHom.add_apply, h, h']
  | single a r =>
    induction y using Finsupp.induction_linear with
    | zero => simp only [map_zero, AddMonoidHom.zero_apply]
    | add y y' h h' => simp only [map_add, AddMonoidHom.add_apply, h, h']
    | single b s => rw [mm_single, mm_single, add_comm, mul_comm]

theorem add_self_F2 {n : ℕ} (x : (Fr K.pt F2).obj n) : x + x = 0 := by
  refine Finsupp.ext fun a => ?_
  show (x : K.obj n →₀ ZMod 2) a + (x : K.obj n →₀ ZMod 2) a = 0
  exact CharTwo.add_self_eq_zero _

theorem mm_self {n : ℕ} (x : (Fr K.pt F2).obj n) :
    mm x x = (Fr.mp (tw K) (AH.one F2)).app n x := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y h h' =>
    simp only [map_add, AddMonoidHom.add_apply]
    rw [h, h', mm_comm y x, show ∀ a b c : (Fr K.pt F2).obj n, a + b + (b + c) = a + c + (b + b) by
      intro a b c; abel, add_self_F2, add_zero]
  | single a r =>
    rw [mm_single, Fr.mp_single]
    show _ = (single (a + a) r : (Fr K.pt F2).obj n)
    congr 1
    exact (by decide : ∀ r : ZMod 2, r * r = r) r

theorem frob {n : ℕ} (y : (Fr K.pt F2).obj (n + 2))
    (hy : ∀ i : Fin (n + 2), (Fr K.pt F2).res i.succAbove y = 0) :
    (Fr K.pt F2).bd (n + 2) ((Fr.mp (tw K) (AH.one F2)).app _ y) := by
  let E := Fr K.pt F2
  let s0 : E.obj (n + 3) := E.res (Fin.predAbove 0) y
  let s1 : E.obj (n + 3) := E.res (Fin.predAbove 1) y
  refine ⟨mm s0 (s0 - s1), ?_⟩
  rw [AF.d_apply, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero, Fin.val_zero, pow_zero, one_smul]
  · rw [mm_res, map_sub, E.res_comp, E.res_comp]
    have h1 : Fin.predAbove (0 : Fin (n + 2)) ∘ Fin.succAbove (0 : Fin (n + 3)) = id := by
      funext l
      ext
      simp only [Function.comp, sA_val, pA_val, id, Fin.val_zero, Fin.val_succ, Fin.val_castSucc]
      simp only [Nat.not_lt_zero, if_false, Nat.succ_pos, if_true, Nat.add_sub_cancel]
    have h2 : E.res (Fin.predAbove (1 : Fin (n + 2)) ∘ Fin.succAbove (0 : Fin (n + 3))) y = 0 := by
      refine AF.res_ns y hy _ 0 fun l => ?_
      have := l.2
      simp only [Function.comp, ne_eq, Fin.ext_iff, sA_val, pA_val, Fin.val_zero, Fin.val_one,
        Nat.not_lt_zero, if_false]
      clear this
      generalize (l : ℕ) = m
      by_cases hm : 1 < m + 1
      · rw [if_pos hm]; omega
      · rw [if_neg hm]; omega
    rw [h1, h2, E.res_id, sub_zero, mm_self]
  · intro i _
    refine Eq.trans ?_ (smul_zero ((-1 : ℤ) ^ (i.succ : ℕ)))
    refine congrArg _ ?_
    rw [mm_res, map_sub, E.res_comp, E.res_comp]
    by_cases hi : i = 0
    · subst hi
      have h1 : Fin.predAbove (0 : Fin (n + 2)) ∘ Fin.succAbove (Fin.succ (0 : Fin (n + 2))) = id := by
        funext l
        ext
        simp only [Function.comp, sA_val, pA_val, id, Fin.val_zero, Fin.val_succ]
        exact nif_zero _
      have h2 : Fin.predAbove (1 : Fin (n + 2)) ∘ Fin.succAbove (Fin.succ (0 : Fin (n + 2))) = id := by
        funext l
        ext
        simp only [Function.comp, sA_val, pA_val, id, Fin.val_zero, Fin.val_succ, Fin.val_one]
        exact nif_one _
      rw [h1, h2, sub_self, map_zero]
    · have h2 : E.res (Fin.predAbove (0 : Fin (n + 2)) ∘ Fin.succAbove i.succ) y = 0 := by
        refine AF.res_ns y hy _ i fun l => ?_
        have := l.2
        have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
        simp only [Function.comp, ne_eq, Fin.ext_iff, sA_val, pA_val, Fin.val_zero, Fin.val_succ]
        split_ifs <;> omega
      rw [h2, map_zero, AddMonoidHom.zero_apply]

/-- mod two acyclicity for uniquely divisible groups -/
theorem ac_F2 (hK : Cn K) (hf : AH K K) (hh : ∀ n x, hf.app n x + hf.app n x = x) (n : ℕ) :
    Ac (S K F2) n := by
  match n with
  | 0 => exact S.ac0 hK _
  | 1 => exact S.ac1 hK _
  | n + 2 =>
    have key : ∀ x, (S K F2).cy (n + 2) x → (S K F2).bd (n + 2) ((S.mp (tw K) (AH.one F2)).app _ x) := by
      intro x hx
      obtain ⟨y, h1, h2⟩ := AF.norm x hx
      have h3 := (S.mp (tw K) (AH.one F2)).bd h1
      rw [map_sub] at h3
      refine AF.bd_of_sub h3 ?_
      have h4 := frob ((S.i K F2).app _ y) fun i => by rw [← (S.i K F2).nat, h2, map_zero]
      rw [S.i_mp] at h4
      have h5 := (S.prh K F2).bd h4
      rwa [show ∀ x, (S.prh K F2).app (n + 2) ((S.i K F2).app _ x) = x from fun x => S.pr_i x] at h5
    intro x hx
    have := key _ ((S.mp hf (AH.one F2)).cy hx)
    refine cast (congrArg _ ?_) this
    refine S.ext (φ := ((S.mp (tw K) (AH.one F2)).app _).comp ((S.mp hf (AH.one F2)).app _))
      (ψ := AddMonoidHom.id _) (fun a e => ?_) x
    show (S.mp (tw K) (AH.one F2)).app _ ((S.mp hf (AH.one F2)).app _ (S.mk a e)) = S.mk a e
    rw [S.mp_mk, S.mp_mk, tw_app, hh]
    rfl

end frob

theorem SE.bdH {H E Q : AF} (T : SE H E Q) {n : ℕ} (h : Ac Q (n + 1)) (y : H.obj n)
    (hy : E.bd n (T.i.app n y)) : H.bd n y := by
  obtain ⟨z, hz⟩ := hy
  obtain ⟨w, hw⟩ := h (T.p.app _ z) (by
    show Q.d n _ = 0
    rw [← T.p.d, hz, T.pi])
  obtain ⟨w, rfl⟩ := T.sur _ w
  obtain ⟨v, hv⟩ := T.ex _ (z - E.d _ w) (by rw [map_sub, T.p.d, hw, sub_self])
  refine ⟨v, ?_⟩
  rw [← sub_eq_zero]
  refine T.inj _ _ ?_
  rw [map_sub, T.i.d, hv, map_sub, E.dd, sub_zero, hz, sub_self]

/-- reduction modulo two -/
theorem se_two : ∃ T : SE (Cst ℤ) (Cst ℤ) F2, ∀ n x, T.i.app n x = x + x := by
  refine ⟨⟨(AH.one _).add (AH.one _), ⟨fun _ => (Int.castAddHom (ZMod 2)), fun _ _ => rfl⟩,
    fun n (x : ℤ) (hx : x + x = 0) => by show x = 0; omega, fun n (x : ℤ) hx => ?_, fun n (x : ℤ) => ?_, fun n => ?_⟩,
    fun _ _ => rfl⟩
  · obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).mp hx
    exact ⟨k, by show k + k = x; rw [hk]; push_cast; ring⟩
  · show ((x + x : ℤ) : ZMod 2) = 0
    push_cast
    exact CharTwo.add_self_eq_zero _
  · exact fun x => (ZMod.intCast_surjective (n := 2) x).imp fun _ h => h

theorem bd_half {KE KV : AF} (hE : Cn KE) (hV : Cn KV) (hf : AH KV KV)
    (hh : ∀ n x, hf.app n x + hf.app n x = x) {n : ℕ} (y : (S KE (IK KV)).obj n)
    (hy : (S KE (IK KV)).bd n (y + y)) : (S KE (IK KV)).bd n y := by
  obtain ⟨T, hT⟩ := se_two
  obtain ⟨T', h1, -⟩ := S.se (K := KV) T
  obtain ⟨T'', h2, -⟩ := S.se (K := KE) T'
  refine T''.bdH (S.conn hE (n + 1) _ (S.z' hV.z _) (fun n _ => ac_F2 hV hf hh n) _ (by omega)) y ?_
  refine cast (congrArg _ ?_) hy
  rw [h2]
  refine S.ext (φ := AddMonoidHom.id _ + AddMonoidHom.id _) (ψ := (S.mp (AH.one KE) T'.i).app n)
    (fun a e => ?_) y
  rw [S.mp_mk, h1]
  refine S.ext (φ := (AddMonoidHom.id _ + AddMonoidHom.id _ : (S KE (IK KV)).obj n →+ _).comp (S.mk a))
    (ψ := (S.mk ((AH.one KE).app n a)).comp ((S.mp (AH.one KV) T.i).app n)) (fun b e => ?_) e
  show S.mk a (S.mk b e) + S.mk a (S.mk b e) = S.mk a ((S.mp (AH.one KV) T.i).app n (S.mk b e))
  rw [S.mp_mk, hT, map_add, map_add]
  rfl

theorem bd_pow {KE KV : AF} (hE : Cn KE) (hV : Cn KV) (hf : AH KV KV)
    (hh : ∀ n x, hf.app n x + hf.app n x = x) {n : ℕ} (k : ℕ) : ∀ (y : (S KE (IK KV)).obj n)
    (hy : (S KE (IK KV)).bd n ((2 ^ k : ℤ) • y)), (S KE (IK KV)).bd n y := by
  induction k with
  | zero => intro y hy; rwa [pow_zero, one_smul] at hy
  | succ k ih =>
    intro y hy
    refine bd_half hE hV hf hh y (ih _ ?_)
    rwa [← two_smul ℤ y, smul_smul, ← pow_succ]

/-- nilpotent doubling gives torsion -/
theorem tors {E : AF} (T : AH E E) (e : ℕ) (hT : ∀ n x, ((T.app n)^[e]) x = 0) (l : List ℕ) :
    ∀ {n : ℕ} (y : E.obj n), E.bd n ((Op T l).app n y) → ∃ N : ℕ, E.bd n ((2 ^ N : ℤ) • y) := by
  induction l with
  | nil => exact fun y hy => ⟨0, by rwa [pow_zero, one_smul]⟩
  | cons b l ih =>
    intro n y hy
    rw [Op_cons] at hy
    obtain ⟨N, hN⟩ := ih _ hy
    have key : ∀ k : ℕ, E.bd n ((2 ^ ((N + b) * k) : ℤ) • y - (2 ^ (N * k) : ℤ) • ((T.app n)^[k]) y) := by
      intro k
      induction k with
      | zero => simpa using AF.bd_zero n
      | succ k ihk =>
        have h1 : ∀ (j : ℕ) (z : E.obj n), E.bd n z → E.bd n (((T.app n)^[j]) z) := by
          intro j
          induction j with
          | zero => exact fun z hz => hz
          | succ j ihj => exact fun z hz => ihj _ (T.bd hz)
        have h2 : ∀ (j : ℕ) (a b : E.obj n) (r s : ℤ), ((T.app n)^[j]) (r • a - s • b)
            = r • ((T.app n)^[j]) a - s • ((T.app n)^[j]) b := by
          intro j
          induction j with
          | zero => exact fun _ _ _ _ => rfl
          | succ j ihj =>
            intro a b r s
            rw [Function.iterate_succ_apply, map_sub, map_zsmul, map_zsmul, ihj]
            rfl
        have h3 := AF.bd_zsmul (2 ^ (N * k)) (h1 k _ hN)
        rw [smul_sub, smul_smul, h2] at h3
        have h4 := AF.bd_sub (AF.bd_zsmul (2 ^ (N + b)) ihk) h3
        refine cast (congrArg _ ?_) h4
        rw [Function.iterate_succ_apply, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]
        rw [show (2 : ℤ) ^ (N + b) * 2 ^ ((N + b) * k) = 2 ^ ((N + b) * (k + 1)) by rw [← pow_add]; ring_nf,
          show (2 : ℤ) ^ (N + b) * 2 ^ (N * k) = 2 ^ (N * k) * (2 ^ N * 2 ^ b) by rw [pow_add]; ring,
          show (2 : ℤ) ^ (N * k) * 2 ^ N = 2 ^ (N * (k + 1)) by rw [← pow_add]; ring_nf]
        abel
    refine ⟨(N + b) * e, ?_⟩
    have := key e
    rwa [hT, smul_zero, sub_zero] at this

theorem tw_nil (KE E : AF) (e : ℕ) (he : ∀ n (x : KE.obj n), (2 ^ e : ℤ) • x = 0) (n : ℕ)
    (x : (S KE E).obj n) : (((S.mp (tw KE) (AH.one E)).app n)^[e]) x = 0 := by
  have h1 : ∀ (k : ℕ) (a : KE.obj n) (u : E.obj n),
      (((S.mp (tw KE) (AH.one E)).app n)^[k]) (S.mk a u) = S.mk ((2 ^ k : ℤ) • a) u := by
    intro k
    induction k with
    | zero => intro a u; rw [pow_zero, one_smul]; rfl
    | succ k ih =>
      intro a u
      rw [Function.iterate_succ_apply, S.mp_mk, tw_app]
      refine (ih (a + a) u).trans ?_
      rw [pow_succ, mul_smul, two_smul]
  induction x using S.ind with
  | h0 => exact iterate_map_zero ((S.mp (tw KE) (AH.one E)).app n) e
  | ha x y hx hy =>
    rw [iterate_map_add ((S.mp (tw KE) (AH.one E)).app n) e x y, hx, hy, add_zero]
  | h a u => rw [h1, he, S.mk_zero]

/-- cross terms vanish -/
theorem cross_bd {KE KV : AF} (hE : Cn KE) (hV : Cn KV) (hf : AH KV KV)
    (hh : ∀ n x, hf.app n x + hf.app n x = x) (e : ℕ) (he : ∀ n (x : KE.obj n), (2 ^ e : ℤ) • x = 0)
    {n : ℕ} (y : (S KE (IK KV)).obj n) (hy : (S KE (IK KV)).cy n y) : (S KE (IK KV)).bd n y := by
  obtain ⟨l, -, hl⟩ := Sr.cl (K := KE) (E := IK KV) hE n 0 n (by omega) y hy
  obtain ⟨N, hN⟩ := tors (S.mp (tw KE) (AH.one (IK KV))) e (tw_nil KE _ e he) l y hl
  exact bd_pow hE hV hf hh N y hN

/-- the reduced graph of two maps -/
def crs {KL KE KV : AF} (α : AH KL KE) (β : AH KL KV) : AH (IK KL) (S KE (IK KV)) :=
  S.lift (fun n l => (S.mk (α.app n l)).comp (S.mk (β.app n l))) fun f l e => by
    show S.mk (α.app _ (KL.res f l)) (S.mk (β.app _ (KL.res f l)) _) = (S KE (IK KV)).res f (S.mk _ (S.mk _ e))
    rw [S.res_mk, S.res_mk, α.nat, β.nat]

theorem crs_mk {KL KE KV : AF} (α : AH KL KE) (β : AH KL KV) {n : ℕ} (l : KL.obj n) (e : ℤ) :
    (crs α β).app n (S.mk (E := Cst ℤ) l e) = S.mk (α.app n l) (S.mk (E := Cst ℤ) (β.app n l) e) := by
  refine (S.lift_mk _ _ _ _).trans ?_
  refine (congrArg₂ (· - ·) rfl ?_).trans (sub_zero _)
  refine (congrArg (fun a => S.mk a (S.mk (E := Cst ℤ) (β.app n 0) e)) (map_zero (α.app n))).trans ?_
  exact S.mk_zero _

/-- maps of reduced integral chains -/
abbrev Im {K K' : AF} (κ : AH K K') : AH (IK K) (IK K') := S.mp κ (AH.one _)

/-- additivity on homology -/
theorem additivity {KL KE KV KD : AF} (hE : Cn KE) (hV : Cn KV) (hf : AH KV KV)
    (hh : ∀ n x, hf.app n x + hf.app n x = x) (e : ℕ) (he : ∀ n (x : KE.obj n), (2 ^ e : ℤ) • x = 0)
    (α : AH KL KE) (β : AH KL KV) (p : AH KE KD) (q : AH KV KD) (κ₁ κ₂ κ₃ : AH KL KD)
    (h1 : ∀ n x, κ₁.app n x = p.app n (α.app n x)) (h2 : ∀ n x, κ₂.app n x = q.app n (β.app n x))
    (h3 : ∀ n x, κ₃.app n x = κ₁.app n x + κ₂.app n x)
    {n : ℕ} (x : (IK KL).obj n) (hx : (IK KL).cy n x) :
    (IK KD).bd n ((Im κ₃).app n x - (Im κ₁).app n x - (Im κ₂).app n x) := by
  have h4 := (S.mu KD (Cst ℤ)).bd ((S.mp p (Im q)).bd
    (cross_bd hE hV hf hh e he _ ((crs α β).cy hx)))
  refine cast (congrArg _ ?_) h4
  refine S.ext (φ := ((S.mu KD (Cst ℤ)).app n).comp (((S.mp p (Im q)).app n).comp ((crs α β).app n)))
    (ψ := (Im κ₃).app n - (Im κ₁).app n - (Im κ₂).app n) (fun a r => ?_) x
  show (S.mu KD (Cst ℤ)).app n ((S.mp p (Im q)).app n ((crs α β).app n (S.mk a r)))
    = (Im κ₃).app n (S.mk a r) - (Im κ₁).app n (S.mk a r) - (Im κ₂).app n (S.mk a r)
  rw [crs_mk, S.mp_mk, S.mp_mk, S.mu_mk, S.mp_mk, S.mp_mk, S.mp_mk, h3, h1, h2]

end OMA.Hm

end

end MoD12

section MoD13

noncomputable section

namespace OMA.Hm

open Finsupp

/-- quotient by multiples -/
abbrev Mq (K : AF) (c : ℤ) : AF where
  obj n := K.obj n ⧸ (zsmulAddGroupHom (α := K.obj n) c).range
  grp n := inferInstance
  res {m n} f := QuotientAddGroup.map _ _ (K.res f) (by
    rintro _ ⟨a, rfl⟩
    exact ⟨K.res f a, (map_zsmul (K.res f) c a).symm⟩)
  res_id x := by
    induction x using QuotientAddGroup.induction_on with
    | H x => exact congrArg _ (K.res_id x)
  res_comp f g x := by
    induction x using QuotientAddGroup.induction_on with
    | H x => exact congrArg _ (K.res_comp f g x)

/-- projection -/
def Mq.p (K : AF) (c : ℤ) : AH K (Mq K c) := ⟨fun n => QuotientAddGroup.mk' _, fun _ _ => rfl⟩

theorem Mq.p_sur (K : AF) (c : ℤ) (n : ℕ) : Function.Surjective ((Mq.p K c).app n) :=
  QuotientAddGroup.mk'_surjective _

theorem Mq.zero (K : AF) (c : ℤ) (n : ℕ) (x : (Mq K c).obj n) : c • x = 0 := by
  obtain ⟨x, rfl⟩ := Mq.p_sur K c n x
  rw [← map_zsmul]
  exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨x, rfl⟩

/-- maps out of the quotient -/
def Mq.lift (K : AF) (c : ℤ) {F : AF} (φ : AH K F) (h : ∀ n x, c • φ.app n x = 0) : AH (Mq K c) F where
  app n := QuotientAddGroup.lift _ (φ.app n) (by
    rintro _ ⟨a, rfl⟩
    exact (map_zsmul (φ.app n) c a).trans (h n a))
  nat f x := by
    induction x using QuotientAddGroup.induction_on with
    | H x => exact φ.nat f x

theorem Im.congr {K K' : AF} {κ κ' : AH K K'} (h : ∀ n x, κ.app n x = κ'.app n x) {n : ℕ}
    (x : (IK K).obj n) : (Im κ).app n x = (Im κ').app n x := by
  refine S.ext (φ := (Im κ).app n) (ψ := (Im κ').app n) (fun a e => ?_) x
  rw [S.mp_mk, S.mp_mk, h]

section high
variable {KL KV KD : AF} (hL : Cn KL) (hV : Cn KV) (hf : AH KV KV)
  (hh : ∀ n x, hf.app n x + hf.app n x = x) (q : AH KV KD) (β : AH KL KV)

/-- multiples -/
abbrev mk' (m : ℤ) : AH KL KD := AH.smul m (q.comp β)

include hL hV hh in
theorem mul_add (e : ℕ) (he : ∀ n x, (2 ^ e : ℤ) • q.app n (β.app n x) = 0) (m m' : ℤ) {n : ℕ}
    (x : (IK KL).obj n) (hx : (IK KL).cy n x) : (IK KD).bd n
      ((Im (mk' q β (m + m'))).app n x - (Im (mk' q β m)).app n x - (Im (mk' q β m')).app n x) := by
  refine additivity (hL.of_sur (Mq.p KL (2 ^ e)) (Mq.p_sur _ _)) hV hf hh e (Mq.zero _ _) (Mq.p KL (2 ^ e))
    (AH.smul m' β) (Mq.lift KL (2 ^ e) (mk' q β m) ?_) q _ _ _ (fun n x => rfl) ?_ ?_ x hx
  · intro n x
    show (2 ^ e : ℤ) • m • q.app n (β.app n x) = 0
    rw [smul_comm, he, smul_zero]
  · intro n x
    exact (map_zsmul (q.app n) m' (β.app n x)).symm
  · intro n x
    exact add_smul m m' (q.app n (β.app n x))

include hL hV hh in
theorem mul_mul (e : ℕ) (he : ∀ n x, (2 ^ e : ℤ) • q.app n (β.app n x) = 0) (m : ℕ) {n : ℕ}
    (x : (IK KL).obj n) (hx : (IK KL).cy n x) : (IK KD).bd n
      ((Im (mk' q β m)).app n x - (m : ℤ) • (Im (q.comp β)).app n x) := by
  induction m with
  | zero =>
    have : (Im (mk' q β ((0 : ℕ) : ℤ))).app n x = 0 := by
      refine S.ext (φ := (Im (mk' q β ((0 : ℕ) : ℤ))).app n) (ψ := 0) (fun a r => ?_) x
      rw [S.mp_mk]
      show S.mk (((0 : ℕ) : ℤ) • q.app n (β.app n a)) _ = 0
      rw [Nat.cast_zero, zero_smul, S.mk_zero]
    rw [this, Nat.cast_zero, zero_smul, sub_zero]
    exact AF.bd_zero _
  | succ m ih =>
    have h1 := AF.bd_add (mul_add hL hV hf hh q β e he m 1 x hx) ih
    refine cast (congrArg _ ?_) h1
    have h2 : (Im (mk' q β 1)).app n x = (Im (q.comp β)).app n x :=
      Im.congr (fun n x => one_smul ℤ (q.app n (β.app n x))) x
    rw [h2, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    abel

include hL hV hh in
theorem mul_op (e : ℕ) (he : ∀ n x, (2 ^ e : ℤ) • q.app n (β.app n x) = 0) (l : List ℕ) :
    ∀ {n : ℕ} (x : (IK KL).obj n) (hx : (IK KL).cy n x), (IK KD).bd n
      ((Im (q.comp β)).app n ((Op (T2 KL) l).app n x)
        - (l.map fun b => (2 - 2 ^ b : ℤ)).prod • (Im (q.comp β)).app n x) := by
  induction l with
  | nil =>
    intro n x hx
    rw [Op_nil, List.map_nil, List.prod_nil, one_smul, sub_self]
    exact AF.bd_zero _
  | cons b l ih =>
    intro n x hx
    have h1 := ih _ (AF.cy_sub ((T2 KL).cy hx) (AF.cy_zsmul (2 ^ b) hx))
    have h2 := AF.bd_zsmul (l.map fun b => (2 - 2 ^ b : ℤ)).prod (mul_mul hL hV hf hh q β e he 2 x hx)
    have h3 : (Im (q.comp β)).app n ((T2 KL).app n x) = (Im (mk' q β ((2 : ℕ) : ℤ))).app n x := by
      refine S.ext (φ := ((Im (q.comp β)).app n).comp ((T2 KL).app n))
        (ψ := (Im (mk' q β ((2 : ℕ) : ℤ))).app n) (fun a r => ?_) x
      show (Im (q.comp β)).app n ((T2 KL).app n (S.mk a r)) = _
      rw [S.mp_mk, S.mp_mk, S.mp_mk]
      show S.mk (q.app n (β.app n (a + a))) _ = S.mk (((2 : ℕ) : ℤ) • q.app n (β.app n a)) _
      rw [map_add, map_add, Nat.cast_ofNat, two_smul]
      rfl
    have h4 : (Im (q.comp β)).app n ((T2 KL).app n x - (2 ^ b : ℤ) • x)
        = (Im (mk' q β ((2 : ℕ) : ℤ))).app n x - (2 ^ b : ℤ) • (Im (q.comp β)).app n x := by
      rw [map_sub, h3, map_zsmul]
    rw [h4] at h1
    refine cast (congrArg _ ?_) (AF.bd_add h1 h2)
    rw [Op_cons, List.map_cons, List.prod_cons]
    push_cast
    module

end high

theorem prod_odd (l : List ℕ) (hl : ∀ b ∈ l, 2 ≤ b) :
    ∃ r : ℤ, (l.map fun b => (2 - 2 ^ b : ℤ)).prod = 2 ^ l.length * (2 * r + 1) := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons b l ih =>
    obtain ⟨r, hr⟩ := ih fun b hb => hl b (List.mem_cons_of_mem _ hb)
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 2 := ⟨b - 2, by have := hl b List.mem_cons_self; omega⟩
    refine ⟨r - 2 * 2 ^ c * r - 2 ^ c, ?_⟩
    rw [List.map_cons, List.prod_cons, hr, List.length_cons]
    ring

/-- vanishing in high degrees -/
theorem high {KL KV KD : AF} (hL : Cn KL) (hV : Cn KV) (hf : AH KV KV)
    (hh : ∀ n x, hf.app n x + hf.app n x = x) (q : AH KV KD) (κ : AH KL KD)
    (H : ∀ s : ℕ, ∃ β : AH KL KV, (∀ n x, (2 ^ s : ℤ) • q.app n (β.app n x) = κ.app n x) ∧
      ∀ n x, (2 ^ (s + 1) : ℤ) • q.app n (β.app n x) = 0)
    {n : ℕ} (x : (IK KL).obj n) (hx : (IK KL).cy n x) (hc : Cl (T2 KL) 2 n x) :
    (IK KD).bd n ((Im κ).app n x) := by
  obtain ⟨l, hl, hb⟩ := hc
  obtain ⟨β, h1, h2⟩ := H l.length
  obtain ⟨r, hr⟩ := prod_odd l hl
  let y := (Im (q.comp β)).app n x
  have e1 := mul_op hL hV hf hh q β _ h2 l x hx
  have e2 := AF.bd_sub ((Im (q.comp β)).bd hb) e1
  rw [sub_sub_cancel, hr] at e2
  have e3 := mul_mul hL hV hf hh q β _ h2 (2 ^ l.length) x hx
  have e4 := mul_mul hL hV hf hh q β _ h2 (2 ^ (l.length + 1)) x hx
  have e5 : (Im (mk' q β ((2 ^ l.length : ℕ) : ℤ))).app n x = (Im κ).app n x := by
    refine Im.congr (fun n x => ?_) x
    show ((2 ^ l.length : ℕ) : ℤ) • q.app n (β.app n x) = _
    rw [← h1]; push_cast; rfl
  have e6 : (Im (mk' q β ((2 ^ (l.length + 1) : ℕ) : ℤ))).app n x = 0 := by
    refine S.ext (φ := (Im (mk' q β ((2 ^ (l.length + 1) : ℕ) : ℤ))).app n) (ψ := 0) (fun a r => ?_) x
    rw [S.mp_mk]
    show S.mk (((2 ^ (l.length + 1) : ℕ) : ℤ) • q.app n (β.app n a)) _ = 0
    rw [show ((2 ^ (l.length + 1) : ℕ) : ℤ) • q.app n (β.app n a) = 0 by
      rw [← h2 n a]; push_cast; rfl, S.mk_zero]
  rw [e5] at e3
  rw [e6] at e4
  -- combine: (2 r + 1) a - 2 r a
  have e7 := AF.bd_sub (AF.bd_add (AF.bd_zsmul (2 * r + 1) e3) e2)
    (AF.bd_zsmul r (AF.bd_sub (AF.bd_zsmul 2 e3) e4))
  refine cast (congrArg _ ?_) e7
  push_cast
  rw [pow_succ]
  module

end OMA.Hm

end

end MoD13

section MoD14

noncomputable section

namespace OMA.Hm

open Finsupp

/-- group valued functors on finite sets -/
structure NG where
  obj : ℕ → Type
  grp : ∀ n, AddGroup (obj n)
  res : ∀ {m n : ℕ}, (Fin m → Fin n) → obj n →+ obj m
  res_id : ∀ {n : ℕ} (x : obj n), res (id : Fin n → Fin n) x = x
  res_comp : ∀ {m n k : ℕ} (f : Fin m → Fin n) (g : Fin n → Fin k) (x : obj k),
    res f (res g x) = res (g ∘ f) x

instance (N : NG) (n : ℕ) : AddGroup (N.obj n) := N.grp n

/-- underlying set valued functor -/
abbrev NG.pt (N : NG) : PT := ⟨N.obj, fun f x => N.res f x, N.res_id, N.res_comp⟩

/-- integral chains -/
abbrev ZN (N : NG) : AF := Fr N.pt (Cst ℤ)

theorem NG.res_ns (N : NG) {n : ℕ} (x : N.obj (n + 1)) (h : ∀ i : Fin (n + 1), N.res i.succAbove x = 0)
    {m : ℕ} (f : Fin m → Fin (n + 1)) (i : Fin (n + 1)) (hf : ∀ k, f k ≠ i) : N.res f x = 0 := by
  choose g hg using fun k => Fin.exists_succAbove_eq (hf k)
  have : f = i.succAbove ∘ g := funext fun k => (hg k).symm
  rw [this, ← N.res_comp, h, map_zero]

section comm
variable {N : NG}

/-- generators -/
def sg {n : ℕ} (a : N.obj n) : (ZN N).obj n := single a (1 : ℤ)

theorem sg_res {m n : ℕ} (f : Fin m → Fin n) (a : N.obj n) : (ZN N).res f (sg a) = sg (N.res f a) :=
  Fr.res_single _ _ _ _ _

/-- product of chains -/
def mz {n : ℕ} : (ZN N).obj n →+ (ZN N).obj n →+ (ZN N).obj n :=
  liftAddHom fun a => AddMonoidHom.mk'
    (fun r : ℤ => (liftAddHom fun b : N.obj n =>
      (singleAddHom (a + b) : ℤ →+ (ZN N).obj n).comp (AddMonoidHom.mulLeft r)))
    fun r r' => by
      refine Finsupp.addHom_ext fun b s => ?_
      rw [AddMonoidHom.add_apply, liftAddHom_apply_single, liftAddHom_apply_single,
        liftAddHom_apply_single]
      show (single (a + b) ((r + r') * s) : (ZN N).obj n)
        = single (a + b) (r * s) + single (a + b) (r' * s)
      rw [add_mul, single_add]

theorem mz_single {n : ℕ} (a b : N.obj n) (r s : ℤ) :
    mz (single a r : (ZN N).obj n) (single b s : (ZN N).obj n) = (single (a + b) (r * s) : (ZN N).obj n) := by
  rw [mz, liftAddHom_apply_single]
  exact liftAddHom_apply_single _ _ _

theorem mz_sg {n : ℕ} (a b : N.obj n) : mz (sg a) (sg b) = sg (a + b) := by
  refine (mz_single a b 1 1).trans ?_
  rw [mul_one]
  rfl

theorem mz_res {m n : ℕ} (f : Fin m → Fin n) (x y : (ZN N).obj n) :
    (ZN N).res f (mz x y) = mz ((ZN N).res f x) ((ZN N).res f y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero, AddMonoidHom.zero_apply]
  | add x x' h h' => simp only [map_add, AddMonoidHom.add_apply, h, h']
  | single a r =>
    induction y using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add y y' h h' => simp only [map_add, h, h']
    | single b s =>
      rw [mz_single, Fr.res_single, Fr.res_single, Fr.res_single]
      refine Eq.trans ?_ (mz_single _ _ _ _).symm
      show (single (N.res f (a + b)) _ : (ZN N).obj m) = _
      rw [map_add]
      rfl

theorem d_four {E : AF} (x : E.obj 5) : E.d 4 x = E.res (Fin.succAbove 0) x - E.res (Fin.succAbove 1) x
    + E.res (Fin.succAbove 2) x - E.res (Fin.succAbove 3) x + E.res (Fin.succAbove 4) x := by
  rw [AF.d_apply, Fin.sum_univ_five]
  simp
  abel

theorem sg_faces {n : ℕ} (x : N.obj (n + 1)) (h : ∀ i : Fin (n + 1), N.res i.succAbove x = 0)
    (i : Fin (n + 1)) : (ZN N).res i.succAbove (sg x - sg 0) = 0 := by
  rw [map_sub, sg_res, sg_res, h, map_zero, sub_self]

/-- the commutator cycle bounds -/
theorem comm_bd (x : N.obj 3) (h : ∀ i : Fin 3, N.res i.succAbove x = 0) (c : N.obj 4)
    (hc : c + (N.res ![0, 1, 2, 2] x + N.res ![0, 1, 1, 2] x)
      = N.res ![0, 1, 1, 2] x + N.res ![0, 1, 2, 2] x)
    (hc0 : ∀ i : Fin 4, N.res i.succAbove c = 0) : (ZN N).bd 4 (sg c - sg 0) := by
  let E := ZN N
  let X : E.obj 3 := sg x - sg 0
  have hX : ∀ i : Fin 3, E.res i.succAbove X = 0 := sg_faces x h
  let C : E.obj 4 := sg c - sg 0
  have hC : ∀ i : Fin 4, E.res i.succAbove C = 0 := sg_faces c hc0
  have fz : ∀ {m n : ℕ} (f : Fin m → Fin n) (g : Fin n → Fin 3) (i : Fin 3), (∀ k, (g ∘ f) k ≠ i) →
      E.res f (E.res g X) = 0 := by
    intro m n f g i hi
    rw [E.res_comp]
    exact AF.res_ns X hX _ i hi
  have fzC : ∀ {m n : ℕ} (f : Fin m → Fin n) (g : Fin n → Fin 4) (i : Fin 4), (∀ k, (g ∘ f) k ≠ i) →
      E.res f (E.res g C) = 0 := by
    intro m n f g i hi
    rw [E.res_comp]
    exact AF.res_ns C hC _ i hi
  have fe : ∀ {m n : ℕ} (f : Fin m → Fin n) (g : Fin n → Fin 3) (g' : Fin m → Fin 3), g ∘ f = g' →
      E.res f (E.res g X) = E.res g' X := by
    intro m n f g g' hg
    rw [E.res_comp, hg]
  have feC : ∀ {m n : ℕ} (f : Fin m → Fin n) (g : Fin n → Fin 4) (g' : Fin m → Fin 4), g ∘ f = g' →
      E.res f (E.res g C) = E.res g' C := by
    intro m n f g g' hg
    rw [E.res_comp, hg]
  have hid : E.res ![0, 1, 2, 3] C = C := by
    rw [show (![0, 1, 2, 3] : Fin 4 → Fin 4) = id by decide, E.res_id]
  let s0 := E.res ![0, 0, 1, 2] X
  let s1 := E.res ![0, 1, 1, 2] X
  let s2 := E.res ![0, 1, 2, 2] X
  have e1 : E.d 4 (mz (E.res ![0, 0, 0, 1, 2] X) (E.res ![0, 1, 2, 2, 2] X)) = mz s0 s2 := by
    rw [d_four, mz_res, mz_res, mz_res, mz_res, mz_res,
      fz (Fin.succAbove 0) ![0, 1, 2, 2, 2] 0 (by decide), fz (Fin.succAbove 1) ![0, 1, 2, 2, 2] 1 (by decide),
      fe (Fin.succAbove 2) ![0, 0, 0, 1, 2] ![0, 0, 1, 2] (by decide),
      fe (Fin.succAbove 2) ![0, 1, 2, 2, 2] ![0, 1, 2, 2] (by decide),
      fz (Fin.succAbove 3) ![0, 0, 0, 1, 2] 1 (by decide), fz (Fin.succAbove 4) ![0, 0, 0, 1, 2] 2 (by decide)]
    simp only [map_zero, AddMonoidHom.zero_apply]
    simp [s0, s2]
  have e2 : E.d 4 (mz (E.res ![0, 0, 1, 1, 2] X) (E.res ![0, 1, 1, 2, 2] X))
      = - mz s1 s2 + mz s0 s2 - mz s0 s1 := by
    rw [d_four, mz_res, mz_res, mz_res, mz_res, mz_res,
      fz (Fin.succAbove 0) ![0, 1, 1, 2, 2] 0 (by decide),
      fe (Fin.succAbove 1) ![0, 0, 1, 1, 2] ![0, 1, 1, 2] (by decide),
      fe (Fin.succAbove 1) ![0, 1, 1, 2, 2] ![0, 1, 2, 2] (by decide),
      fe (Fin.succAbove 2) ![0, 0, 1, 1, 2] ![0, 0, 1, 2] (by decide),
      fe (Fin.succAbove 2) ![0, 1, 1, 2, 2] ![0, 1, 2, 2] (by decide),
      fe (Fin.succAbove 3) ![0, 0, 1, 1, 2] ![0, 0, 1, 2] (by decide),
      fe (Fin.succAbove 3) ![0, 1, 1, 2, 2] ![0, 1, 1, 2] (by decide),
      fz (Fin.succAbove 4) ![0, 0, 1, 1, 2] 2 (by decide)]
    simp only [map_zero, AddMonoidHom.zero_apply]
    simp [s0, s1, s2]
  have e3 : E.d 4 (mz (E.res ![0, 0, 1, 2, 2] X) (E.res ![0, 1, 1, 1, 2] X)) = - mz s2 s1 - mz s0 s1 := by
    rw [d_four, mz_res, mz_res, mz_res, mz_res, mz_res,
      fz (Fin.succAbove 0) ![0, 1, 1, 1, 2] 0 (by decide),
      fe (Fin.succAbove 1) ![0, 0, 1, 2, 2] ![0, 1, 2, 2] (by decide),
      fe (Fin.succAbove 1) ![0, 1, 1, 1, 2] ![0, 1, 1, 2] (by decide),
      fz (Fin.succAbove 2) ![0, 0, 1, 2, 2] 1 (by decide),
      fe (Fin.succAbove 3) ![0, 0, 1, 2, 2] ![0, 0, 1, 2] (by decide),
      fe (Fin.succAbove 3) ![0, 1, 1, 1, 2] ![0, 1, 1, 2] (by decide),
      fz (Fin.succAbove 4) ![0, 1, 1, 1, 2] 2 (by decide)]
    simp only [map_zero, AddMonoidHom.zero_apply]
    simp [s0, s1, s2]
  have e4 : E.d 4 (mz (E.res ![0, 1, 2, 3, 3] C) (E.res ![0, 1, 1, 1, 2] X)) = - mz C s1 := by
    rw [d_four, mz_res, mz_res, mz_res, mz_res, mz_res,
      fzC (Fin.succAbove 0) ![0, 1, 2, 3, 3] 0 (by decide),
      fzC (Fin.succAbove 1) ![0, 1, 2, 3, 3] 1 (by decide),
      fzC (Fin.succAbove 2) ![0, 1, 2, 3, 3] 2 (by decide),
      feC (Fin.succAbove 3) ![0, 1, 2, 3, 3] ![0, 1, 2, 3] (by decide), hid,
      fe (Fin.succAbove 3) ![0, 1, 1, 1, 2] ![0, 1, 1, 2] (by decide),
      fz (Fin.succAbove 4) ![0, 1, 1, 1, 2] 2 (by decide)]
    simp only [map_zero, AddMonoidHom.zero_apply]
    simp [s1]
  have e5 : ∀ (Z : E.obj 5) (Z' : E.obj 4), E.res (Fin.succAbove 2) Z = Z' →
      E.res (Fin.succAbove 1) Z = 0 →
      E.d 4 (mz (E.res ![0, 1, 1, 2, 3] C) Z) = mz C Z' := by
    intro Z Z' h2 h1
    rw [d_four, mz_res, mz_res, mz_res, mz_res, mz_res, h1, h2,
      fzC (Fin.succAbove 0) ![0, 1, 1, 2, 3] 0 (by decide),
      feC (Fin.succAbove 2) ![0, 1, 1, 2, 3] ![0, 1, 2, 3] (by decide), hid,
      fzC (Fin.succAbove 3) ![0, 1, 1, 2, 3] 2 (by decide),
      fzC (Fin.succAbove 4) ![0, 1, 1, 2, 3] 3 (by decide)]
    simp only [map_zero, AddMonoidHom.zero_apply]
    simp
  have e6 := e5 (E.res ![0, 1, 2, 2, 2] X) s2
    (fe (Fin.succAbove 2) ![0, 1, 2, 2, 2] ![0, 1, 2, 2] (by decide))
    (fz (Fin.succAbove 1) ![0, 1, 2, 2, 2] 1 (by decide))
  have e7 := e5 (mz (E.res ![0, 1, 2, 2, 2] X) (E.res ![0, 1, 1, 1, 2] X)) (mz s2 s1)
    (by rw [mz_res, fe (Fin.succAbove 2) ![0, 1, 2, 2, 2] ![0, 1, 2, 2] (by decide),
      fe (Fin.succAbove 2) ![0, 1, 1, 1, 2] ![0, 1, 1, 2] (by decide)])
    (by rw [mz_res, fz (Fin.succAbove 1) ![0, 1, 2, 2, 2] 1 (by decide), map_zero,
      AddMonoidHom.zero_apply])
  let a := N.res ![0, 1, 1, 2] x
  let b := N.res ![0, 1, 2, 2] x
  have ha : s1 = sg a - sg 0 := by
    show E.res _ (sg x - sg 0) = _
    rw [map_sub, sg_res, sg_res, map_zero]
  have hb : s2 = sg b - sg 0 := by
    show E.res _ (sg x - sg 0) = _
    rw [map_sub, sg_res, sg_res, map_zero]
  have hc' : c + (b + a) = a + b := hc
  refine cast (congrArg _ ?_) (AF.bd_sub (AF.bd_add (AF.bd_sub (AF.bd_add (AF.bd_sub ⟨_, e1⟩ ⟨_, e2⟩) ⟨_, e3⟩)
    ⟨_, e6⟩) ⟨_, e4⟩) ⟨_, e7⟩)
  have m1 : ∀ u v : N.obj 4, (mz (N := N) (sg u) (sg v) : E.obj 4) = sg (u + v) := mz_sg
  rw [ha, hb]
  simp only [C, map_sub, AddMonoidHom.sub_apply]
  repeat rw [m1]
  simp only [zero_add, add_zero, hc']
  abel

end comm

end OMA.Hm

end

end MoD14

section MoD15

noncomputable section

namespace OMA.Hm

open unitInterval Topology Filter
open OMA.Mo (BI nm Ctr Ses Fib Nice Cp J0 R GF GH GC)

/-- simplices -/
abbrev Dl (n : ℕ) : Type := stdSimplex ℝ (Fin n)

/-- simplicial maps -/
def Dm {m n : ℕ} (f : Fin m → Fin n) : C(Dl m, Dl n) := ⟨stdSimplex.map f, stdSimplex.continuous_map f⟩

theorem Dm_v {m n : ℕ} (f : Fin m → Fin n) (w : Dl m) (j : Fin n) :
    Dm f w j = ∑ i ∈ Finset.univ.filter (fun i => f i = j), w i := by
  show FunOnFinite.linearMap ℝ ℝ f w j = _
  rw [FunOnFinite.linearMap_apply_apply]

theorem Dm_sum {m n : ℕ} (f : Fin m → Fin n) (w : Dl m) (p : Fin n → Bool) :
    ∑ j ∈ Finset.univ.filter (fun j => p j = true), Dm f w j
      = ∑ i ∈ Finset.univ.filter (fun i => p (f i) = true), w i := by
  simp only [Dm_v]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => x.2) (fun i _ => ⟨f i, i⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨j, i⟩ h
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    rw [h.2]; exact h.1
  · intro i h
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    exact ⟨h, trivial⟩
  · rintro ⟨j, i⟩ h
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h
    simp [h.2]
  · intro i h; rfl
  · intro x h; rfl

instance : IsEmpty (Dl 0) := ⟨fun w => by have := w.2.2; simp at this⟩

section sing
variable (G : Type) [AddGroup G] [PseudoMetricSpace G] [BI G]

/-- singular simplices of a group -/
abbrev SgN : NG where
  obj n := C(Dl n, G)
  grp n := inferInstance
  res f := { toFun := fun u => u.comp (Dm f), map_zero' := rfl, map_add' := fun _ _ => rfl }
  res_id u := ContinuousMap.ext fun w => congrArg u (stdSimplex.map_id_apply w)
  res_comp f g u := ContinuousMap.ext fun w => congrArg u (stdSimplex.map_comp_apply f g w)

end sing

/-- the commutative case -/
abbrev NG.ab (N : NG) (h : ∀ n (x y : N.obj n), x + y = y + x) : AF where
  obj := N.obj
  grp n := { N.grp n with add_comm := h n }
  res f := { toFun := N.res f, map_zero' := map_zero _, map_add' := map_add _ }
  res_id := N.res_id
  res_comp := N.res_comp

section lifts
variable {H E Q : Type} [AddGroup H] [PseudoMetricSpace H] [BI H] [AddGroup E]
  [PseudoMetricSpace E] [BI E] [AddGroup Q] [PseudoMetricSpace Q] [BI Q]
  {i : H →+ E} {p : E →+ Q}

theorem nice_cube (n : ℕ) : Nice (Fin n → I) ∅ := by
  induction n with
  | zero => exact Nice.pt
  | succ n ih => exact Nice.homeo (OMA.Mo.consH n) (fun z => Iff.rfl) (Nice.free ih)

theorem lift_cube (F : Fib i p) (hp : Function.Surjective p) (n : ℕ) (q : C(Fin n → I, Q)) :
    ∃ g : C(Fin n → I, E), ∀ z, p (g z) = q z := by
  induction n with
  | zero =>
    obtain ⟨e, he⟩ := hp (q default)
    exact ⟨ContinuousMap.const _ e, fun z => by rw [Subsingleton.elim z default]; exact he⟩
  | succ n ih =>
    let q' : C(I × (Fin n → I), Q) := q.comp ⟨OMA.Mo.consH n, (OMA.Mo.consH n).continuous⟩
    obtain ⟨g₀, hg₀⟩ := ih (q'.comp ⟨fun z => (0, z), by fun_prop⟩)
    let g₁ : C(I × (Fin n → I), E) := g₀.comp ⟨Prod.snd, continuous_snd⟩
    have hpc : Continuous p := F.ses.cp
    let q₂ : C(I × (Fin n → I), Q) := q' - (⟨p, hpc⟩ : C(E, Q)).comp g₁
    have hq₂ : ∀ t z, q₂ (t, z) = q' (t, z) - p (g₀ z) := fun _ _ => rfl
    obtain ⟨g, hg0, hg⟩ := F.pl (nice_cube n) (OMA.Mo.cur q₂ fun t z hz => absurd hz (Set.notMem_empty z)) (by
      refine Cp.ext fun z => ?_
      rw [OMA.Mo.cur_v, hq₂, hg₀]
      exact sub_self _)
    let g₃ : C(I × (Fin n → I), E) := OMA.Mo.unc g + g₁
    refine ⟨g₃.comp ⟨(OMA.Mo.consH n).symm, (OMA.Mo.consH n).symm.continuous⟩, fun z => ?_⟩
    obtain ⟨⟨t, z⟩, rfl⟩ := (OMA.Mo.consH n).surjective z
    show p (g₃ ((OMA.Mo.consH n).symm (OMA.Mo.consH n (t, z)))) = _
    rw [Homeomorph.symm_apply_apply]
    show p ((g t).1 z + g₀ z) = _
    rw [map_add, hg, OMA.Mo.cur_v, hq₂, sub_add_cancel]
    rfl

/-- retraction of the cube on the simplex -/
def rtr (n : ℕ) : C(Fin (n + 1) → I, Dl (n + 1)) where
  toFun y := ⟨fun i => ((y i : ℝ) + max 0 (1 - ∑ j, (y j : ℝ)) / (n + 1)) / max 1 (∑ j, (y j : ℝ)), by
    have h1 : (0 : ℝ) < max 1 (∑ j, (y j : ℝ)) := lt_of_lt_of_le one_pos (le_max_left _ _)
    constructor
    · intro i
      have := (y i).2.1
      have h2 : (0 : ℝ) ≤ max 0 (1 - ∑ j, (y j : ℝ)) := le_max_left _ _
      positivity
    · rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [div_eq_one_iff_eq h1.ne']
      have h3 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast at h3 ⊢
      rw [mul_div_cancel₀ _ h3]
      rcases le_total 1 (∑ j, (y j : ℝ)) with h | h
      · rw [max_eq_left (by linarith), max_eq_right h, add_zero]
      · rw [max_eq_right (by linarith), max_eq_left h]; ring⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    refine Continuous.div (by fun_prop) (by fun_prop) fun y => ?_
    exact (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'

/-- coordinates -/
def crd (n : ℕ) : C(Dl n, Fin n → I) where
  toFun w i := ⟨w i, stdSimplex.zero_le w i, stdSimplex.le_one w i⟩
  continuous_toFun := by
    refine continuous_pi fun i => Continuous.subtype_mk ?_ _
    exact (continuous_apply i).comp continuous_subtype_val

theorem rtr_crd (n : ℕ) (w : Dl (n + 1)) : rtr n (crd (n + 1) w) = w := by
  refine stdSimplex.ext (funext fun i => ?_)
  show ((w i : ℝ) + max 0 (1 - ∑ j, w j) / (n + 1)) / max 1 (∑ j, w j) = w i
  rw [stdSimplex.sum_eq_one]
  simp

theorem lift_simplex (F : Fib i p) (hp : Function.Surjective p) (n : ℕ) (q : C(Dl n, Q)) :
    ∃ g : C(Dl n, E), ∀ z, p (g z) = q z := by
  cases n with
  | zero => exact ⟨0, fun z => isEmptyElim z⟩
  | succ n =>
    obtain ⟨g, hg⟩ := lift_cube F hp (n + 1) (q.comp (rtr n))
    exact ⟨g.comp (crd (n + 1)), fun w => by
      show p (g _) = _
      rw [hg]
      show q (rtr n (crd (n + 1) w)) = q w
      rw [rtr_crd]⟩

end lifts

/-- maps of singular simplices -/
def SgN.mp {G G' : Type} [AddGroup G] [PseudoMetricSpace G] [BI G] [AddGroup G'] [PseudoMetricSpace G']
    [BI G'] (φ : G →+ G') (hφ : Continuous φ) (n : ℕ) : (SgN G).obj n →+ (SgN G').obj n where
  toFun u := (⟨φ, hφ⟩ : C(G, G')).comp u
  map_zero' := ContinuousMap.ext fun _ => map_zero φ
  map_add' u v := ContinuousMap.ext fun _ => map_add φ _ _

theorem SgN.mp_v {G G' : Type} [AddGroup G] [PseudoMetricSpace G] [BI G] [AddGroup G']
    [PseudoMetricSpace G'] [BI G'] (φ : G →+ G') (hφ : Continuous φ) (n : ℕ) (u : (SgN G).obj n) (w : Dl n) :
    (SgN.mp φ hφ n u) w = φ (u w) := rfl

theorem SgN.mp_res {G G' : Type} [AddGroup G] [PseudoMetricSpace G] [BI G] [AddGroup G']
    [PseudoMetricSpace G'] [BI G'] (φ : G →+ G') (hφ : Continuous φ) {m n : ℕ} (f : Fin m → Fin n)
    (u : (SgN G).obj n) : SgN.mp φ hφ m ((SgN G).res f u) = (SgN G').res f (SgN.mp φ hφ n u) := rfl

/-- singular simplices of a commutative group -/
abbrev SgA (G : Type) [AddGroup G] [PseudoMetricSpace G] [BI G] (h : ∀ x y : G, x + y = y + x) : AF :=
  (SgN G).ab fun _ x y => ContinuousMap.ext fun w => h (x w) (y w)

/-- maps in the commutative case -/
def SgA.mp {G G' : Type} [AddGroup G] [PseudoMetricSpace G] [BI G] [AddGroup G'] [PseudoMetricSpace G']
    [BI G'] (h h') (φ : G →+ G') (hφ : Continuous φ) : AH (SgA G h) (SgA G' h') where
  app n := { toFun := SgN.mp φ hφ n, map_zero' := map_zero (SgN.mp φ hφ n), map_add' := map_add (SgN.mp φ hφ n) }
  nat f u := rfl

theorem SgA.se {H E Q : Type} [AddGroup H] [PseudoMetricSpace H] [BI H] [AddGroup E]
    [PseudoMetricSpace E] [BI E] [AddGroup Q] [PseudoMetricSpace Q] [BI Q]
    {i : H →+ E} {p : E →+ Q} (F : Fib i p) (hp : Function.Surjective p) (hH hE hQ) :
    ∃ T : SE (SgA H hH) (SgA E hE) (SgA Q hQ), T.i = SgA.mp hH hE i F.ses.ci ∧ T.p = SgA.mp hE hQ p F.ses.cp := by
  refine ⟨⟨SgA.mp hH hE i F.ses.ci, SgA.mp hE hQ p F.ses.cp, ?_, ?_, ?_, ?_⟩, rfl, rfl⟩
  · intro n x hx
    exact ContinuousMap.ext fun w => F.ses.inj _ (DFunLike.congr_fun hx w)
  · intro n x hx
    obtain ⟨h, hh⟩ := F.ses.ex' (⟨x, fun z hz => absurd hz (Set.notMem_empty z)⟩ : Cp (Dl n) ∅ E)
      fun z => DFunLike.congr_fun hx z
    exact ⟨h.1, ContinuousMap.ext hh⟩
  · intro n x
    exact ContinuousMap.ext fun w => F.ses.pi _
  · intro n q
    obtain ⟨g, hg⟩ := lift_simplex F hp n q
    exact ⟨g, ContinuousMap.ext hg⟩

section con
variable {G : Type} [AddGroup G] [PseudoMetricSpace G] [BI G] (C : Ctr G)

/-- sums of coordinates -/
def psum {n : ℕ} (θ : Fin n → Bool) : C(Dl n, I) where
  toFun w := ⟨∑ i ∈ Finset.univ.filter (fun i => θ i = true), w i, Finset.sum_nonneg fun i _ => stdSimplex.zero_le w i, by
    rw [← stdSimplex.sum_eq_one w]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => stdSimplex.zero_le w i⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_finset_sum _ fun i _ => ?_) _
    exact (continuous_apply i).comp continuous_subtype_val

theorem psum_Dm {m n : ℕ} (f : Fin m → Fin n) (θ : Fin n → Bool) (w : Dl m) :
    psum θ (Dm f w) = psum (θ ∘ f) w := Subtype.ext (Dm_sum f w θ)

/-- contraction on simplices -/
def ctS {n : ℕ} (θ : Fin n → Bool) : (SgN G).obj n →+ (SgN G).obj n where
  toFun u := ⟨fun w => C.c (psum θ w) (u w), C.cont.comp ((psum θ).continuous.prodMk u.continuous)⟩
  map_zero' := ContinuousMap.ext fun w => map_zero (C.c (psum θ w))
  map_add' u v := ContinuousMap.ext fun w => map_add (C.c (psum θ w)) (u w) (v w)

/-- contractible singular groups -/
def SgA.con (h : ∀ x y : G, x + y = y + x) : Con (SgA G h) where
  P := {
    H := fun {n} θ => { toFun := ctS C θ, map_zero' := map_zero (ctS C θ), map_add' := map_add (ctS C θ) }
    nat := fun {m n} f θ u => ContinuousMap.ext fun w => by
      show C.c (psum θ (Dm f w)) (u (Dm f w)) = C.c (psum (θ ∘ f) w) (u (Dm f w))
      rw [psum_Dm] }
  h1 u := ContinuousMap.ext fun w => by
    show C.c (psum _ w) (u w) = 0
    rw [show psum (fun _ => true) w = 1 from Subtype.ext (by
      show ∑ i ∈ Finset.univ.filter (fun i => true = true), w i = 1
      simp), C.c1]
  h0 u := ContinuousMap.ext fun w => by
    show C.c (psum _ w) (u w) = u w
    rw [show psum (fun _ => false) w = 0 from Subtype.ext (by
      show ∑ i ∈ Finset.univ.filter (fun i => false = true), w i = 0
      simp), C.c0]

end con

theorem Sg_z {G : Type} [AddGroup G] [PseudoMetricSpace G] [BI G] : Subsingleton ((SgN G).obj 0) :=
  ⟨fun _ _ => ContinuousMap.ext fun w => isEmptyElim w⟩

end OMA.Hm

end

end MoD15

section MoD16

noncomputable section

namespace OMA.Hm

open unitInterval Topology Filter
open OMA.Mo (BI nm Ctr Ses Fib Nice Cp J0 R GF GH GC)

theorem Dm_inj {m n : ℕ} (f : Fin m → Fin n) (hf : Function.Injective f) (w : Dl m) (k : Fin m) :
    Dm f w (f k) = w k := by
  rw [Dm_v, Finset.sum_eq_single k]
  · intro i hi hik
    exact absurd (hf (Finset.mem_filter.mp hi).2) hik
  · intro h
    exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩)).elim

theorem Dm_out {m n : ℕ} (f : Fin m → Fin n) (w : Dl m) (j : Fin n) (h : ∀ k, f k ≠ j) : Dm f w j = 0 := by
  rw [Dm_v]
  exact Finset.sum_eq_zero fun i hi => absurd (Finset.mem_filter.mp hi).2 (h i)

theorem face_ex {n : ℕ} (x : Dl (n + 1)) (i : Fin (n + 1)) (h : x i = 0) :
    ∃ x' : Dl n, Dm i.succAbove x' = x := by
  let x' : Dl n := ⟨fun k => x (i.succAbove k), fun k => stdSimplex.zero_le x _, by
    have := stdSimplex.sum_eq_one x
    rwa [Fin.sum_univ_succAbove _ i, h, zero_add] at this⟩
  refine ⟨x', stdSimplex.ext (funext fun j => ?_)⟩
  by_cases hj : j = i
  · subst hj
    rw [h]
    exact Dm_out _ _ _ fun k => Fin.succAbove_ne _ _
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    exact Dm_inj _ Fin.succAbove_right_injective x' k

/-- the join with a vertex -/
def jn (n : ℕ) : C(I × Dl n, Dl (n + 1)) where
  toFun p := ⟨Fin.cons (p.1 : ℝ) fun i => (1 - (p.1 : ℝ)) * p.2 i, by
    constructor
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · exact p.1.2.1
      · exact mul_nonneg (sub_nonneg.mpr p.1.2.2) (stdSimplex.zero_le p.2 i)
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← Finset.mul_sum, stdSimplex.sum_eq_one]
      ring⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    refine Fin.cases ?_ (fun i => ?_) i
    · exact continuous_subtype_val.comp continuous_fst
    · refine Continuous.mul (by fun_prop) ?_
      exact (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)

theorem jn_zero {n : ℕ} (t : I) (x : Dl n) : jn n (t, x) 0 = t := rfl

theorem jn_succ {n : ℕ} (t : I) (x : Dl n) (i : Fin n) : jn n (t, x) i.succ = (1 - (t : ℝ)) * x i := rfl

theorem jn_sur (n : ℕ) : Function.Surjective (jn (n + 1)) := by
  intro w
  let t : I := ⟨w 0, stdSimplex.zero_le w 0, stdSimplex.le_one w 0⟩
  have hs : ∑ i : Fin (n + 1), w i.succ = 1 - w 0 := by
    have := stdSimplex.sum_eq_one w
    rw [Fin.sum_univ_succ] at this
    linarith
  by_cases ht : w 0 = 1
  · refine ⟨(t, stdSimplex.vertex 0), stdSimplex.ext (funext fun i => ?_)⟩
    refine Fin.cases rfl (fun i => ?_) i
    rw [jn_succ]
    have h1 : ∑ i : Fin (n + 1), w i.succ = 0 := by rw [hs, ht, sub_self]
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => stdSimplex.zero_le w _)).mp h1 i (Finset.mem_univ _)
    show (1 - w 0) * _ = w i.succ
    rw [h2, ht, sub_self, zero_mul]
  · have h0 : 0 < 1 - w 0 := by
      have := stdSimplex.le_one w 0
      exact sub_pos.mpr (lt_of_le_of_ne this ht)
    let x : Dl (n + 1) := ⟨fun i => w i.succ / (1 - w 0), fun i => div_nonneg (stdSimplex.zero_le w _) h0.le, by
      rw [← Finset.sum_div, hs, div_self h0.ne']⟩
    refine ⟨(t, x), stdSimplex.ext (funext fun i => ?_)⟩
    refine Fin.cases rfl (fun i => ?_) i
    show (1 - w 0) * (w i.succ / (1 - w 0)) = w i.succ
    rw [mul_div_cancel₀ _ h0.ne']

theorem jn_q (n : ℕ) : IsQuotientMap (jn (n + 1)) :=
  ((jn (n + 1)).continuous.isClosedMap).isQuotientMap (jn (n + 1)).continuous (jn_sur n)

/-- cones on simplices with trivial faces -/
theorem cone_ex {G : Type} [AddGroup G] [PseudoMetricSpace G] [BI G] (C : Ctr G) {n : ℕ}
    (u : (SgN G).obj (n + 1)) (hu : ∀ i : Fin (n + 1), (SgN G).res i.succAbove u = 0) :
    ∃ c : (SgN G).obj (n + 2), (SgN G).res (Fin.succAbove 0) c = u ∧
      ∀ i : Fin (n + 1), (SgN G).res i.succ.succAbove c = 0 := by
  let F : C(I × Dl (n + 1), G) := ⟨fun p => C.c p.1 (u p.2),
    C.cont.comp (continuous_fst.prodMk (u.continuous.comp continuous_snd))⟩
  have hF : Function.FactorsThrough F (jn (n + 1)) := by
    rintro ⟨t, x⟩ ⟨t', x'⟩ h
    have h0 : t = t' := Subtype.ext (DFunLike.congr_fun h 0)
    subst h0
    by_cases ht : t = 1
    · subst ht
      show C.c 1 _ = C.c 1 _
      rw [C.c1, C.c1]
    · have h1 : x = x' := by
        refine stdSimplex.ext (funext fun i => ?_)
        have h2 : (1 - (t : ℝ)) * x i = (1 - (t : ℝ)) * x' i := DFunLike.congr_fun h i.succ
        exact mul_left_cancel₀ (sub_ne_zero.mpr fun h => ht (Subtype.ext h.symm)) h2
      rw [h1]
  let c : C(Dl (n + 2), G) := (jn_q n).lift F hF
  have hc : ∀ t x, c (jn (n + 1) (t, x)) = C.c t (u x) := fun t x =>
    DFunLike.congr_fun ((jn_q n).lift_comp F hF) (t, x)
  refine ⟨c, ContinuousMap.ext fun x => ?_, fun i => ContinuousMap.ext fun y => ?_⟩
  · show c (Dm (Fin.succAbove 0) x) = u x
    have : Dm (Fin.succAbove 0) x = jn (n + 1) (0, x) := by
      refine stdSimplex.ext (funext fun i => ?_)
      refine Fin.cases ?_ (fun i => ?_) i
      · exact Dm_out _ _ _ fun k => Fin.succAbove_ne _ _
      · rw [jn_succ]
        have := Dm_inj _ (Fin.succAbove_right_injective (p := (0 : Fin (n + 2)))) x i
        rw [Fin.succAbove_zero] at this ⊢
        rw [this]
        show _ = (1 - (0 : ℝ)) * _
        rw [sub_zero, one_mul]
    rw [this, hc, C.c0]
  · show c (Dm i.succ.succAbove y) = 0
    obtain ⟨⟨t, x⟩, hx⟩ := jn_sur n (Dm i.succ.succAbove y)
    rw [← hx, hc]
    by_cases ht : t = 1
    · rw [ht, C.c1]
    · have h1 : (1 - (t : ℝ)) * x i = 0 := by
        rw [← jn_succ, hx]
        exact Dm_out _ _ _ fun k => Fin.succAbove_ne _ _
      have h2 : x i = 0 := (mul_eq_zero.mp h1).resolve_left
        (sub_ne_zero.mpr fun h => ht (Subtype.ext h.symm))
      obtain ⟨x', rfl⟩ := face_ex x i h2
      have h3 : u (Dm i.succAbove x') = 0 := DFunLike.congr_fun (hu i) x'
      rw [h3, map_zero]

end OMA.Hm

end

end MoD16

section MoD17

noncomputable section

namespace OMA.Hm

open unitInterval Topology Filter MeasureTheory
open OMA.Mo (BI nm Ctr Ses Fib Nice Cp J0 R GF GH GC Van nR BF BH PS UB Pw Qt SB Pr NN SS SyF VV WW ZW ZV
  YY KY ZP Br cst Sb tn sw cf th He smB ps push fm)

/-- natural maps of sets -/
structure NT (K K' : GF) where
  app : ∀ P, K.obj P → K'.obj P
  nat : ∀ {P Q : Type} (f : P → Q) (x : K.obj Q), app P (K.res f x) = K'.res f (app Q x)

/-- realization of a natural map -/
def NT.rm {K K' : GF} (φ : NT K K') (x : R K) : R K' :=
  R.mk (fun n a => φ.app _ (x.v n a)) fun m n f a => by rw [x.comp, φ.nat]

theorem NT.rm_v {K K' : GF} (φ : NT K K') (x : R K) (n a) : (φ.rm x).v n a = φ.app _ (x.v n a) := rfl

theorem NT.cont {K K' : GF} (φ : NT K K') : Continuous φ.rm := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
  rw [NNReal.coe_one, one_mul]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨B, hB, h1⟩ := OMA.Mo.nR_lt (lt_add_of_pos_right (nR (-y + x)) hε)
  refine (OMA.Mo.nR_le (B := B) fun n a ha => ?_).trans h1.le
  have h2 : -(y.v n a) + x.v n a = 0 := hB n a ha
  show -(φ.app _ (y.v n a)) + φ.app _ (x.v n a) = 0
  rw [neg_add_eq_zero.mp h2, neg_add_cancel]

/-- natural maps on simplices -/
def NT.sg {K K' : GF} (φ : NT K K') {n : ℕ} (u : (SgN (R K)).obj n) : (SgN (R K')).obj n :=
  (⟨φ.rm, φ.cont⟩ : C(R K, R K')).comp u

theorem NT.sg_res {K K' : GF} (φ : NT K K') {m n : ℕ} (f : Fin m → Fin n) (u : (SgN (R K)).obj n) :
    (SgN (R K')).res f (φ.sg u) = φ.sg ((SgN (R K)).res f u) := rfl

/-- natural homomorphisms on simplices -/
abbrev sm {F F' : BF} (α : BH F F') (T : PS) (n : ℕ) :
    (SgN (R (F.gf T))).obj n →+ (SgN (R (F'.gf T))).obj n := SgN.mp (α.gh T).rm (α.gh T).cont n

theorem sm_res {F F' : BF} (α : BH F F') (T : PS) {m n : ℕ} (f : Fin m → Fin n)
    (u : (SgN (R (F.gf T))).obj n) : (SgN (R (F'.gf T))).res f (sm α T n u)
      = sm α T m ((SgN (R (F.gf T))).res f u) := rfl

theorem Sg_ext {K : GF} {n : ℕ} {u v : (SgN (R K)).obj n} (h : ∀ w k a, (u w).v k a = (v w).v k a) :
    u = v := ContinuousMap.ext fun w => R.ext fun k a => h w k a

/-- chains and maps of sets -/
def Pm {Y Y' : PT} (E : AF) (φ : ∀ n, Y.obj n → Y'.obj n)
    (h : ∀ {m n : ℕ} (f : Fin m → Fin n) (y : Y.obj n), φ m (Y.res f y) = Y'.res f (φ n y)) :
    AH (Fr Y E) (Fr Y' E) :=
  Fr.lift (F := Fr Y' E) (fun n y => (Finsupp.singleAddHom (φ n y) : E.obj n →+ (Fr Y' E).obj n)) fun f y e => by
    show (Finsupp.single (φ _ (Y.res f y)) _ : (Fr Y' E).obj _) = (Fr Y' E).res f (Finsupp.single (φ _ y) e)
    rw [Fr.res_single, h]

theorem Pm_single {Y Y' : PT} (E : AF) (φ : ∀ n, Y.obj n → Y'.obj n) (h) {n : ℕ} (y : Y.obj n)
    (e : E.obj n) : (Pm (Y' := Y') E φ h).app n (Finsupp.single y e : (Fr Y E).obj n)
      = (Finsupp.single (φ n y) e : (Fr Y' E).obj n) := Fr.lift_single _ _ _ _

theorem two_faces {M : AF} (C : Con M) (u v : M.obj 4) (t : M.obj 3)
    (hu2 : M.res (Fin.succAbove 2) u = t) (hu : ∀ i : Fin 4, i ≠ 2 → M.res i.succAbove u = 0)
    (hv0 : M.res (Fin.succAbove 0) v = t) (hv : ∀ i : Fin 4, i ≠ 0 → M.res i.succAbove v = 0) :
    (ZK M).bd 4 ((Finsupp.single u 1 : (ZK M).obj 4) - (Finsupp.single v 1 : (ZK M).obj 4)) := by
  refine C.fr_ac (Cst.ac ℤ 4) _ ?_
  show (ZK M).d 3 _ = 0
  have h1 : ∀ (i : Fin 4) (y : M.obj 4), (ZK M).res i.succAbove (Finsupp.single y 1 : (ZK M).obj 4)
      = (Finsupp.single (M.res i.succAbove y) 1 : (ZK M).obj 3) := fun i y => Fr.res_single _ _ _ _ _
  rw [AF.d_apply, Fin.sum_univ_four]
  simp only [map_sub, h1]
  rw [hu2, hv0, hu 0 (by decide), hu 1 (by decide), hu 3 (by decide), hv 1 (by decide),
    hv 2 (by decide), hv 3 (by decide)]
  simp

theorem shift_ex {G : Type} [AddGroup G] [PseudoMetricSpace G] [BI G] (C : Ctr G)
    (s : (SgN G).obj 3) (hs : ∀ i : Fin 3, (SgN G).res i.succAbove s = 0) :
    ∃ y : (SgN G).obj 4, (SgN G).res (Fin.succAbove 2) y = s ∧
      ∀ i : Fin 4, i ≠ 2 → (SgN G).res i.succAbove y = 0 := by
  obtain ⟨c, h0, h1⟩ := cone_ex C s hs
  let N := SgN G
  have hz : ∀ (g : Fin 3 → Fin 4) (k : Fin 4 → Fin 3) (j : Fin 3), (∀ l, (k ∘ g) l ≠ j) →
      N.res g (N.res k s) = 0 := fun g k j hj => by rw [N.res_comp]; exact N.res_ns s hs _ j hj
  have he : ∀ (g : Fin 3 → Fin 4) (k : Fin 4 → Fin 3), k ∘ g = id → N.res g (N.res k s) = s :=
    fun g k hk => by rw [N.res_comp, hk, N.res_id]
  refine ⟨N.res ![0, 1, 1, 2] s - (N.res ![0, 0, 1, 2] s - c), ?_, ?_⟩
  · rw [map_sub, map_sub, he _ _ (by decide), hz _ ![0, 0, 1, 2] 1 (by decide)]
    rw [show N.res (Fin.succAbove 2) c = 0 from h1 1]
    simp
  · intro i hi
    rw [map_sub, map_sub]
    fin_cases i
    · show N.res (Fin.succAbove 0) _ - (N.res (Fin.succAbove 0) _ - N.res (Fin.succAbove 0) c) = 0
      rw [hz _ ![0, 1, 1, 2] 0 (by decide), he _ ![0, 0, 1, 2] (by decide),
        show N.res (Fin.succAbove 0) c = s from h0]
      simp
    · show N.res (Fin.succAbove 1) _ - (N.res (Fin.succAbove 1) _ - N.res (Fin.succAbove 1) c) = 0
      rw [he _ ![0, 1, 1, 2] (by decide), he _ ![0, 0, 1, 2] (by decide),
        show N.res (Fin.succAbove 1) c = 0 from h1 0]
      simp
    · exact absurd rfl hi
    · show N.res (Fin.succAbove 3) _ - (N.res (Fin.succAbove 3) _ - N.res (Fin.succAbove 3) c) = 0
      rw [hz _ ![0, 1, 1, 2] 2 (by decide), hz _ ![0, 0, 1, 2] 2 (by decide),
        show N.res (Fin.succAbove 3) c = 0 from h1 2]
      simp

section cmp
variable {D : Type} [AddCommGroup D] (h : D) (hh : h + h = 0) (T : PS)

theorem tn_mem {X : Type} {B : Set X} {x y : X →₀ ℤ} (hx : x ∈ OMA.Mo.Fr ℤ X B)
    (hy : y ∈ OMA.Mo.Fr ℤ X B) : tn x y ∈ OMA.Mo.Fr ℤ (X × X) (smB B) := by
  rintro ⟨s, t⟩ (hs | ht)
  · rw [OMA.Mo.tn_apply, hx s hs, zero_mul]
  · rw [OMA.Mo.tn_apply, hy t ht, mul_zero]

/-- the underlying abelian part -/
abbrev pN : BH NN (UB ℤ) where
  app P X B :=
    { toFun := fun z => ⟨z.1.x, z.2.1⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  nat f φ h x := rfl

/-- the tensor square as a natural map -/
def tnT : NT ((Pr (UB ℤ) (UB ℤ)).gf T) ((Pw (VV D)).gf T) where
  app P w := fun _ => (⟨tn w.1.1 w.2.1, tn_mem w.1.2 w.2.2⟩, 0)
  nat f w := funext fun p => Prod.ext (Subtype.ext (OMA.Mo.ps_tn _ _ _ _).symm)
    (map_zero ((UB D).mp f (T.map f) (T.base f))).symm

/-- the symmetric square as a natural map -/
def sqT : NT ((UB ℤ).gf T) ((Pw (Sb SyF)).gf T) where
  app P w := fun _ => ⟨⟨tn w.1 w.1, tn_mem w.2 w.2⟩, OMA.Mo.sw_tn _ _⟩
  nat f w := funext fun p => Subtype.ext (Subtype.ext (OMA.Mo.ps_tn _ _ _ _).symm)

/-- products of simplices -/
def tnS {n : ℕ} (x y : (SgN (R ((UB ℤ).gf T))).obj n) : (SgN (R ((Pw (VV D)).gf T))).obj n :=
  (tnT T).sg (sm (Pr.l (UB ℤ) (UB ℤ)) T n x + sm (Pr.r (UB ℤ) (UB ℤ)) T n y)

theorem tnS_res {m n : ℕ} (f : Fin m → Fin n) (x y : (SgN (R ((UB ℤ).gf T))).obj n) :
    (SgN (R ((Pw (VV D)).gf T))).res f (tnS T x y)
      = tnS T ((SgN (R ((UB ℤ).gf T))).res f x) ((SgN (R ((UB ℤ).gf T))).res f y) := rfl

theorem tnS_v {n : ℕ} (x y : (SgN (R ((UB ℤ).gf T))).obj n) (w k a p) :
    (((tnS (D := D) T x y) w).v k a p).1.1 = tn ((x w).v k a).1 ((y w).v k a).1 := by
  show tn (((x w).v k a).1 + 0) (0 + ((y w).v k a).1) = _
  rw [add_zero, zero_add]

theorem tnS_v2 {n : ℕ} (x y : (SgN (R ((UB ℤ).gf T))).obj n) (w k a p) :
    ((tnS (D := D) T x y) w).v k a p = (⟨tn ((x w).v k a).1 ((y w).v k a).1,
      tn_mem ((x w).v k a).2 ((y w).v k a).2⟩, 0) :=
  Prod.ext (Subtype.ext (tnS_v T x y w k a p)) rfl

theorem tnS_zero_left {n : ℕ} (y : (SgN (R ((UB ℤ).gf T))).obj n) : tnS (D := D) T 0 y = 0 :=
  Sg_ext fun w k a => funext fun p => by
    rw [tnS_v2]
    exact Prod.ext (Subtype.ext (OMA.Mo.tn_zero_left _)) rfl

theorem tnS_zero_right {n : ℕ} (y : (SgN (R ((UB ℤ).gf T))).obj n) : tnS (D := D) T y 0 = 0 :=
  Sg_ext fun w k a => funext fun p => by
    rw [tnS_v2]
    exact Prod.ext (Subtype.ext (OMA.Mo.tn_zero_right _)) rfl

theorem th_tn (hh : h + h = 0) {X : Type} (x : X →₀ ℤ) : th h (tn x x) = cf h x := Finsupp.ext fun t => by
  rw [OMA.Mo.th_apply, OMA.Mo.cf_apply, OMA.Mo.tn_apply]
  have h2 : ∀ m : ℤ, (m + m) • h = 0 := fun m => by rw [add_smul, ← smul_add, hh, smul_zero]
  obtain ⟨m, hm⟩ := Int.even_mul_pred_self (x t)
  have : x t * x t = (m + m) + x t := by rw [← hm]; ring
  rw [this, add_smul, h2, zero_add]

/-- the map of the total space -/
abbrev ka : BH (Pw (VV D)) (YY h hh) := (KY.i h hh).cp (Qt.p (ZV h hh))

/-- the inclusion of the nilpotent part -/
abbrev la : BH NN (YY h hh) := (Qt.p (ZW h hh)).cp (Pr.l NN (Pw (VV D)))

theorem ka_comm {P X : Type} {B : Set X} (a b : NN.obj P X B) :
    (ka h hh).app P X B (fun _ => (⟨tn a.1.x b.1.x, tn_mem a.2.1 b.2.1⟩, 0))
      = (la h hh).app P X B (a + b - (b + a)) := by
  haveI := (ZW h hh).nor P X B
  refine QuotientAddGroup.eq.2 ?_
  refine ⟨?_, tn a.1.x b.1.x, tn_mem a.2.1 b.2.1, 0, zero_mem _, ?_, fun p => ?_⟩
  · show -(0 : X →₀ ℤ) + (a.1.x + b.1.x + -(b.1.x + a.1.x)) = 0
    abel
  · have h1 : (a.1 + b.1 - (b.1 + a.1) : He X) = ⟨0, tn a.1.x b.1.x - sw (tn a.1.x b.1.x)⟩ := by
      rw [sub_eq_iff_eq_add]
      refine He.ext ?_ ?_
      · show a.1.x + b.1.x = 0 + (b.1.x + a.1.x)
        abel
      · show a.1.a + b.1.a + tn a.1.x b.1.x = (tn a.1.x b.1.x - sw (tn a.1.x b.1.x))
          + (b.1.a + a.1.a + tn b.1.x a.1.x) + tn 0 _
        rw [OMA.Mo.sw_tn, OMA.Mo.tn_zero_left]
        abel
    show (-(0 : He X) + (a.1 + b.1 - (b.1 + a.1))).a = _
    rw [neg_zero, zero_add, h1]
  · have h1 : (-(tn a.1.x b.1.x) + (0 : X × X →₀ ℤ)) + tn a.1.x b.1.x = 0 := by abel
    show sw ((-(tn a.1.x b.1.x) + (0 : X × X →₀ ℤ)) + tn a.1.x b.1.x)
        = (-(tn a.1.x b.1.x) + (0 : X × X →₀ ℤ)) + tn a.1.x b.1.x ∧
      -(0 : X →₀ D) + 0
        = 0 - th h ((-(tn a.1.x b.1.x) + (0 : X × X →₀ ℤ)) + tn a.1.x b.1.x)
    rw [h1, map_zero, map_zero]
    exact ⟨rfl, by abel⟩

end cmp

end OMA.Hm

end

end MoD17

section MoD18

noncomputable section

namespace OMA.Hm

open unitInterval Topology Filter MeasureTheory
open OMA.Mo (BI nm Ctr Ses Fib Nice Cp J0 R GF GH GC Van nR BF BH PS UB Pw Qt SB Pr NN SS SyF VV WW ZW ZV
  YY KY ZP Br cst Sb tn sw cf th He smB ps push fm)

section cmp
variable {D : Type} [AddCommGroup D] (h : D) (hh : h + h = 0) (T : PS)

/-- the comparison of symmetric parts -/
abbrev jS : BH (Pw (Sb SyF)) (Pw (VV D)) := (ZP.j h hh).cp (Pr.l (Pw (Sb SyF)) (UB D))

theorem jS_ka {n : ℕ} (y : (SgN (R ((Pw (Sb SyF)).gf T))).obj n) :
    sm (ka h hh) T n (sm (jS h hh) T n y) = 0 := by
  refine ContinuousMap.ext fun w => ?_
  show ((KY.i h hh).gh T).rm (((Qt.p (ZV h hh)).gh T).rm (((ZP.j h hh).gh T).rm
    (((Pr.l (Pw (Sb SyF)) (UB D)).gh T).rm (y w)))) = 0
  rw [((KY.ses h hh).ses T).pi, map_zero]

/-- coefficients on functions -/
abbrev Pw.c2 : BH (Pw (UB ℤ)) (Pw (UB D)) where
  app P X B :=
    { toFun := fun w p => ⟨cf h (w p).1, fun t ht => by rw [OMA.Mo.cf_apply, (w p).2 t ht, zero_smul]⟩
      map_zero' := funext fun p => Subtype.ext (map_zero (cf h))
      map_add' := fun w w' => funext fun p => Subtype.ext (map_add (cf h) _ _) }
  nat := fun f φ hφ w => funext fun p => Subtype.ext (OMA.Mo.cf_push h φ _ _)

/-- the lift of the map -/
abbrev vm : BH (Pw (UB ℤ)) (Pw (VV D)) := (Br.k0 (D := D)).cp (Pw.c2 h)

theorem vm_ka {P X : Type} {B : Set X} (w : (Pw (UB ℤ)).obj P X B) :
    (ka h hh).app P X B ((vm h).app P X B w) = (fm h hh).app P X B ((Qt.p (cst ℤ)).app P X B w) := rfl

/-- commutative functors -/
def Cmm (F : BF) : Prop := ∀ P X B (x y : F.obj P X B), x + y = y + x

theorem Cmm.r {F : BF} (hF : Cmm F) (T : PS) (x y : R (F.gf T)) : x + y = y + x :=
  R.ext fun n a => hF _ _ _ _ _

theorem Cmm.ub (A : Type) [AddCommGroup A] : Cmm (UB A) := fun P X B x y => Subtype.ext (add_comm _ _)

theorem Cmm.pw {F : BF} (hF : Cmm F) : Cmm (Pw F) := fun P X B x y => funext fun p => hF _ _ _ _ _

theorem Cmm.vv : Cmm (VV D) := fun P X B x y =>
  Prod.ext (Subtype.ext (add_comm _ _)) (Subtype.ext (add_comm _ _))

theorem Cmm.qt {F : BF} (hF : Cmm F) (N : SB F) : Cmm (Qt F N) := fun P X B x y => by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
  exact congrArg _ (hF _ _ _ x y)

/-- the comparison on spherical classes -/
theorem cmp (ν : (SgN (R (NN.gf T))).obj 3) (hν : ∀ i : Fin 3, (SgN (R (NN.gf T))).res i.succAbove ν = 0)
    (w : (SgN (R ((Pw (UB ℤ)).gf T))).obj 4)
    (hw0 : (SgN (R ((Pw (UB ℤ)).gf T))).res (Fin.succAbove 0) w = sm (Pw.i (UB ℤ)) T 3 (sm pN T 3 ν))
    (hw : ∀ i : Fin 4, i ≠ 0 → (SgN (R ((Pw (UB ℤ)).gf T))).res i.succAbove w = 0) :
    (ZN (SgN (R ((YY h hh).gf T)))).bd 4
      (sg (N := SgN (R ((YY h hh).gf T))) (sm (fm h hh) T 4 (sm (Qt.p (cst ℤ)) T 4 w))
        - sg (N := SgN (R ((YY h hh).gf T))) 0) := by
  let N := SgN (R ((YY h hh).gf T))
  let M := SgN (R ((Pw (VV D)).gf T))
  let z := sm pN T 3 ν
  have hz : ∀ i : Fin 3, (SgN (R ((UB ℤ).gf T))).res i.succAbove z = 0 := fun i => by
    show (SgN (R ((UB ℤ).gf T))).res i.succAbove (sm pN T 3 ν) = 0
    rw [sm_res, hν, map_zero]
  let x3 : N.obj 3 := sm (la h hh) T 3 ν
  have hx3 : ∀ i : Fin 3, N.res i.succAbove x3 = 0 := fun i => by
    show N.res i.succAbove (sm (la h hh) T 3 ν) = 0
    rw [sm_res, hν, map_zero]
  let a := N.res ![0, 1, 1, 2] x3
  let b := N.res ![0, 1, 2, 2] x3
  let u := tnS (D := D) T ((SgN (R ((UB ℤ).gf T))).res ![0, 1, 1, 2] z) ((SgN (R ((UB ℤ).gf T))).res ![0, 1, 2, 2] z)
  have hu : sm (ka h hh) T 4 u = a + b - (b + a) := by
    have e3 : a + b - (b + a) = sm (la h hh) T 4 ((SgN (R (NN.gf T))).res ![0, 1, 1, 2] ν
        + (SgN (R (NN.gf T))).res ![0, 1, 2, 2] ν - ((SgN (R (NN.gf T))).res ![0, 1, 2, 2] ν
        + (SgN (R (NN.gf T))).res ![0, 1, 1, 2] ν)) := by
      rw [map_sub, map_add, map_add]
      rfl
    rw [e3]
    refine Sg_ext fun w k r => ?_
    refine (congrArg ((ka h hh).app _ _ _) (funext fun p => tnS_v2 T _ _ w k r p)).trans ?_
    exact ka_comm h hh ((ν (Dm ![0, 1, 1, 2] w)).v k r) ((ν (Dm ![0, 1, 2, 2] w)).v k r)
  -- faces of the product
  have f0 : ∀ (g : Fin 3 → Fin 4) (f : Fin 4 → Fin 3) (i : Fin 3), (∀ l, (f ∘ g) l ≠ i) →
      (SgN (R ((UB ℤ).gf T))).res g ((SgN (R ((UB ℤ).gf T))).res f z) = 0 := fun g f i hi => by
    rw [NG.res_comp]; exact NG.res_ns _ z hz _ i hi
  have f1 : ∀ (g : Fin 3 → Fin 4) (f : Fin 4 → Fin 3), f ∘ g = id →
      (SgN (R ((UB ℤ).gf T))).res g ((SgN (R ((UB ℤ).gf T))).res f z) = z := fun g f hf => by
    rw [NG.res_comp, hf, NG.res_id]
  have u2 : M.res (Fin.succAbove 2) u = tnS T z z := by
    refine (tnS_res T _ _ _).trans ?_
    rw [f1 _ _ (by decide), f1 _ _ (by decide)]
  have u0 : ∀ i : Fin 4, i ≠ 2 → M.res i.succAbove u = 0 := by
    intro i hi
    refine (tnS_res T _ _ _).trans ?_
    fin_cases i
    · refine (congrArg₂ (tnS T) (f0 (Fin.succAbove 0) ![0, 1, 1, 2] 0 (by decide)) rfl).trans ?_
      exact tnS_zero_left T _
    · refine (congrArg₂ (tnS T) rfl (f0 (Fin.succAbove 1) ![0, 1, 2, 2] 1 (by decide))).trans ?_
      exact tnS_zero_right T _
    · exact absurd rfl hi
    · refine (congrArg₂ (tnS T) (f0 (Fin.succAbove 3) ![0, 1, 1, 2] 2 (by decide)) rfl).trans ?_
      exact tnS_zero_left T _
  -- correction
  let s := (sqT T).sg z
  have hs : ∀ i : Fin 3, (SgN (R ((Pw (Sb SyF)).gf T))).res i.succAbove s = 0 := by
    intro i
    show (sqT T).sg ((SgN (R ((UB ℤ).gf T))).res i.succAbove z) = 0
    rw [hz]
    exact Sg_ext fun w k a => funext fun p => Subtype.ext (Subtype.ext (OMA.Mo.tn_zero_left _))
  obtain ⟨y, hy2, hy⟩ := shift_ex (OMA.Mo.Pw.gc (Sb SyF) T).ctr s hs
  let v := sm (vm h) T 4 w
  have hv0 : M.res (Fin.succAbove 0) v = tnS T z z - sm (jS h hh) T 3 s := by
    show M.res (Fin.succAbove 0) (sm (vm h) T 4 w) = _
    rw [sm_res, hw0]
    refine Sg_ext fun w' k r => funext fun p => ?_
    show _ = ((tnS (D := D) T z z) w').v k r p - ((sm (jS h hh) T 3 s) w').v k r p
    rw [tnS_v2]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · exact (sub_self (tn _ _)).symm
    · show cf h ((z w').v k r).1 = (0 : _ →₀ D) - (0 - th h (tn ((z w').v k r).1 ((z w').v k r).1))
      rw [th_tn h hh, zero_sub, zero_sub, neg_neg]
  have hv : ∀ i : Fin 4, i ≠ 0 → M.res i.succAbove v = 0 := by
    intro i hi
    show M.res i.succAbove (sm (vm h) T 4 w) = 0
    rw [sm_res, hw i hi, map_zero]
  let u' : M.obj 4 := u - sm (jS h hh) T 4 y
  have hu2 : M.res (Fin.succAbove 2) u' = tnS T z z - sm (jS h hh) T 3 s := by
    show M.res (Fin.succAbove 2) (u - sm (jS h hh) T 4 y) = _
    rw [map_sub, u2, sm_res, hy2]
  have hu0 : ∀ i : Fin 4, i ≠ 2 → M.res i.succAbove u' = 0 := by
    intro i hi
    show M.res i.succAbove (u - sm (jS h hh) T 4 y) = _
    rw [map_sub, u0 i hi, sm_res, hy i hi, map_zero, sub_zero]
  have key := two_faces (SgA.con (OMA.Mo.Pw.gc (VV D) T).ctr (Cmm.vv.pw.r T)) u' v _ hu2 hu0 hv0 hv
  have key2 := (Pm (Y := M.pt) (Y' := N.pt) (Cst ℤ) (fun n => sm (ka h hh) T n) (fun f y => rfl)).bd key
  rw [map_sub] at key2
  have e1 : sm (ka h hh) T 4 u' = a + b - (b + a) := by
    show sm (ka h hh) T 4 (u - sm (jS h hh) T 4 y) = _
    rw [map_sub, hu, jS_ka h hh T y, sub_zero]
  have e2 : sm (ka h hh) T 4 v = sm (fm h hh) T 4 (sm (Qt.p (cst ℤ)) T 4 w) :=
    Sg_ext fun w' k r => vm_ka h hh _
  have s1 : (Pm (Y := M.pt) (Y' := N.pt) (Cst ℤ) (fun n => sm (ka h hh) T n) (fun f y => rfl)).app 4
      (Finsupp.single u' 1) = sg (N := N) (a + b - (b + a)) :=
    (Pm_single (Y := M.pt) (Y' := N.pt) (Cst ℤ) _ _ u' (1 : ℤ)).trans (congrArg (sg (N := N)) e1)
  have s2 : (Pm (Y := M.pt) (Y' := N.pt) (Cst ℤ) (fun n => sm (ka h hh) T n) (fun f y => rfl)).app 4
      (Finsupp.single v 1) = sg (N := N) (sm (fm h hh) T 4 (sm (Qt.p (cst ℤ)) T 4 w)) :=
    (Pm_single (Y := M.pt) (Y' := N.pt) (Cst ℤ) _ _ v (1 : ℤ)).trans (congrArg (sg (N := N)) e2)
  replace key2 := cast (congrArg ((ZN N).bd 4) (congrArg₂ (· - ·) s1 s2)) key2
  -- faces of the commutator
  have g0 : ∀ (g : Fin 3 → Fin 4) (f : Fin 4 → Fin 3) (i : Fin 3), (∀ l, (f ∘ g) l ≠ i) →
      N.res g (N.res f x3) = 0 := fun g f i hi => by
    rw [N.res_comp]; exact N.res_ns x3 hx3 _ i hi
  have g1 : ∀ (g : Fin 3 → Fin 4) (f : Fin 4 → Fin 3), f ∘ g = id →
      N.res g (N.res f x3) = x3 := fun g f hf => by rw [N.res_comp, hf, N.res_id]
  have key3 := comm_bd (N := N) x3 hx3 (a + b - (b + a)) (sub_add_cancel _ _) (by
    intro i
    rw [map_sub, map_add, map_add]
    fin_cases i
    · show N.res (Fin.succAbove 0) (N.res ![0, 1, 1, 2] x3) + _ - (_ + N.res (Fin.succAbove 0) (N.res ![0, 1, 1, 2] x3)) = 0
      rw [g0 (Fin.succAbove 0) ![0, 1, 1, 2] 0 (by decide), zero_add, add_zero, sub_self]
    · show _ + N.res (Fin.succAbove 1) (N.res ![0, 1, 2, 2] x3) - (N.res (Fin.succAbove 1) (N.res ![0, 1, 2, 2] x3) + _) = 0
      rw [g0 (Fin.succAbove 1) ![0, 1, 2, 2] 1 (by decide), zero_add, add_zero, sub_self]
    · show N.res (Fin.succAbove 2) (N.res ![0, 1, 1, 2] x3) + N.res (Fin.succAbove 2) (N.res ![0, 1, 2, 2] x3)
        - (N.res (Fin.succAbove 2) (N.res ![0, 1, 2, 2] x3) + N.res (Fin.succAbove 2) (N.res ![0, 1, 1, 2] x3)) = 0
      rw [g1 (Fin.succAbove 2) ![0, 1, 2, 2] (by decide), g1 (Fin.succAbove 2) ![0, 1, 1, 2] (by decide), sub_self]
    · show N.res (Fin.succAbove 3) (N.res ![0, 1, 1, 2] x3) + _ - (_ + N.res (Fin.succAbove 3) (N.res ![0, 1, 1, 2] x3)) = 0
      rw [g0 (Fin.succAbove 3) ![0, 1, 1, 2] 2 (by decide), zero_add, add_zero, sub_self])
  have key4 := AF.bd_sub key3 key2
  refine cast (congrArg _ ?_) key4
  exact sub_sub_sub_cancel_left _ _ _

end cmp

end OMA.Hm

end

end MoD18

section MoD19

noncomputable section

namespace OMA.Hm

open unitInterval Topology Filter MeasureTheory
open OMA.Mo (BI nm Ctr Ses Fib Nice Cp J0 R GF GH GC Van nR BF BH PS UB Pw Qt SB Pr NN SS SyF VV WW ZW ZV
  YY KY ZP Br cst Sb tn sw cf th He smB ps push fm Su Co Ko coI coP coC coS)

/-- filtrations by coordinates -/
def Flt.of {L : Type} [AddCommGroup L] (ε : L →+ (ℕ → ℤ)) (hi : ∀ a, ε a = 0 → a = 0)
    (hf : ∀ a, ∃ N, ∀ k ≥ N, ε a k = 0) (g : ℕ → L) (hg : ∀ N k, ε (g N) k = if k = N then 1 else 0) :
    Flt L where
  P N := { carrier := {a | ∀ k ≥ N, ε a k = 0}
           zero_mem' := fun k _ => by rw [map_zero]; rfl
           add_mem' := fun {a b} ha hb k hk => by rw [map_add, Pi.add_apply, ha k hk, hb k hk, add_zero]
           neg_mem' := fun {a} ha k hk => by rw [map_neg, Pi.neg_apply, ha k hk, neg_zero] }
  g := g
  z := by
    refine le_antisymm (fun a ha => ?_) bot_le
    exact (AddSubgroup.mem_bot).mpr (hi a (funext fun k => ha k (Nat.zero_le k)))
  s N := by
    refine le_antisymm (fun a ha => ?_) (sup_le (fun a ha k hk => ha k (Nat.le_of_succ_le hk)) ?_)
    · have h1 : a - ε a N • g N ∈ ({ carrier := {a | ∀ k ≥ N, ε a k = 0}
                                     zero_mem' := fun k _ => by rw [map_zero]; rfl
                                     add_mem' := fun {a b} ha hb k hk => by
                                       rw [map_add, Pi.add_apply, ha k hk, hb k hk, add_zero]
                                     neg_mem' := fun {a} ha k hk => by
                                       rw [map_neg, Pi.neg_apply, ha k hk, neg_zero] } : AddSubgroup L) := by
        intro k hk
        rw [map_sub, map_zsmul, Pi.sub_apply, Pi.smul_apply, hg]
        rcases Nat.eq_or_lt_of_le hk with rfl | hk'
        · simp
        · rw [if_neg (by omega), ha k hk', smul_zero, sub_zero]
      rw [← sub_add_cancel a (ε a N • g N)]
      exact AddSubgroup.add_mem_sup h1 (AddSubgroup.zsmul_mem_zmultiples _ _)
    · rw [AddSubgroup.zmultiples_le]
      intro k hk
      rw [hg, if_neg (by have : N + 1 ≤ k := hk; omega)]
  f N k hk := by
    have := hk N le_rfl
    rwa [map_zsmul, Pi.smul_apply, hg, if_pos rfl, smul_eq_mul, mul_one] at this
  e a := hf a

/-- the same for levels of functors -/
def Flt.ofK (K : AF) (n : ℕ) (ε : K.obj n →+ (ℕ → ℤ)) (hi : ∀ a, ε a = 0 → a = 0)
    (hf : ∀ a, ∃ N, ∀ k ≥ N, ε a k = 0) (g : ℕ → K.obj n) (hg : ∀ N k, ε (g N) k = if k = N then 1 else 0) :
    Flt (K.obj n) := Flt.of ε hi hf g hg

/-- simplices of the free tower -/
abbrev UA (T : PS) : AF := SgA (R ((UB ℤ).gf T)) ((Cmm.ub ℤ).r T)

theorem co_sur (T : PS) : Function.Surjective (coP (UB ℤ) T).rm :=
  OMA.Mo.R_surj _ fun P y => ⟨⟨y.1, fun t ht => y.2 t (ht.elim Or.inl fun h => Or.inr (Or.inr h))⟩,
      Subtype.ext (OMA.Mo.push_id _ _ y.2)⟩

theorem co_se (T : PS) : ∃ S : SE (UA T) (UA (Co T)) (UA (Su T)),
    S.i = SgA.mp _ _ (coI (UB ℤ) T).rm (coI (UB ℤ) T).cont ∧
    S.p = SgA.mp _ _ (coP (UB ℤ) T).rm (coP (UB ℤ) T).cont :=
  SgA.se (OMA.Mo.fibR (coS ℤ T)) (co_sur T) _ _ _

/-- contraction of the cone -/
def co_con (T : PS) : Con (UA (Co T)) := SgA.con (coC (UB ℤ) T).ctr _

theorem UA_z (T : PS) : Subsingleton ((UA T).obj 0) := Sg_z

theorem UA_cn (T : PS) : Cn (UA (Su T)) := by
  obtain ⟨S, -, -⟩ := co_se T
  exact ((co_con T).cn (UA_z _)).of_sur _ S.sur

/-- the base point of the zero simplex -/
def pt1 : Dl 1 := stdSimplex.vertex 0

instance (n : ℕ) : PreconnectedSpace (Dl n) :=
  Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin n)).isPreconnected

theorem ko_ext {x y : R ((UB ℤ).gf (Ko ℕ))} (h : ∀ k, (x.v 0 fun _ => 0).1 (some k) = (y.v 0 fun _ => 0).1 (some k)) :
    x = y := by
  refine R.ext fun n a => Subtype.ext ?_
  rw [OMA.Mo.ko_const x n a, OMA.Mo.ko_const y n a]
  refine Finsupp.ext fun t => ?_
  cases t with
  | none => rw [(x.v 0 fun _ => 0).2 none rfl, (y.v 0 fun _ => 0).2 none rfl]
  | some k => exact h k

/-- the filtration of the discrete group -/
def fA : @Flt ((UA (Ko ℕ)).obj 1) ((UA (Ko ℕ)).grp 1) := by
  refine Flt.ofK (UA (Ko ℕ)) 1
    { toFun := fun u k => ((u pt1).v 0 fun _ => 0).1 (some k)
      map_zero' := rfl
      map_add' := fun _ _ => rfl } ?_ ?_ (fun N => ContinuousMap.const _ (OMA.Mo.gen N 1)) ?_
  · intro u hu
    refine ContinuousMap.ext fun w => ?_
    rw [OMA.Mo.ko_disc u w pt1]
    exact ko_ext fun k => congrFun hu k
  · intro u
    classical
    let s := ((u pt1).v 0 fun _ => 0).1.support
    refine ⟨(s.image fun t => t.elim 0 id).sup id + 1, fun k hk => ?_⟩
    by_contra h
    have h1 : some k ∈ s := Finsupp.mem_support_iff.mpr h
    have h2 : k ≤ (s.image fun t => t.elim 0 id).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨some k, h1, rfl⟩)
    omega
  · intro N k
    show (Finsupp.single (some N) (1 : ℤ)) (some k) = _
    rw [Finsupp.single_apply]
    by_cases h : k = N
    · subst h; simp
    · rw [if_neg h, if_neg (by simpa using fun h' => h h'.symm)]

theorem hA0 (n : ℕ) : Function.Surjective ((UA (Ko ℕ)).res fun _ : Fin n => (0 : Fin 1)) := by
  intro u
  cases n with
  | zero => exact ⟨0, (UA_z _).elim _ _⟩
  | succ n =>
    refine ⟨ContinuousMap.const _ (u (stdSimplex.vertex 0)), ContinuousMap.ext fun w => ?_⟩
    exact OMA.Mo.ko_disc u _ _

theorem cl_of_wt {K : AF} {n : ℕ} (h : Wt K (n + 2)) (x : (IK K).obj (n + 3)) (hx : (IK K).cy (n + 3) x) :
    Cl (T2 K) 2 (n + 3) x := by
  refine S.cl_of_Fr (AH.one _) x ?_
  obtain ⟨k, hk⟩ := h ((S.i K _).app _ x) ((S.i K _).cy hx)
  exact ⟨_, fun b hb => by rw [List.eq_of_mem_replicate hb]; omega, hk⟩

/-- weights for the first stage -/
theorem cl1 (n : ℕ) (x : (IK (UA (Su (Ko ℕ)))).obj (n + 3)) (hx : (IK (UA (Su (Ko ℕ)))).cy (n + 3) x) :
    Cl (T2 (UA (Su (Ko ℕ)))) 2 (n + 3) x := by
  obtain ⟨S, -, -⟩ := co_se (Ko ℕ)
  exact cl_of_wt (base_wt S (co_con _) (UA_z _) fA hA0 (n + 2)) x hx

theorem cl2 (n : ℕ) (x : (IK (UA (Su (Su (Ko ℕ))))).obj (n + 4))
    (hx : (IK (UA (Su (Su (Ko ℕ))))).cy (n + 4) x) : Cl (T2 (UA (Su (Su (Ko ℕ))))) 2 (n + 4) x := by
  obtain ⟨S, -, -⟩ := co_se (Su (Ko ℕ))
  exact step_cl S (co_con _) (UA_cn _) (n + 2) (cl1 n) x hx

/-- simplices of the third stage -/
abbrev BA (A : Type) [AddCommGroup A] (T : PS) : AF := SgA (R ((Br A).gf T)) (((Cmm.ub A).pw.qt (cst A)).r T)

theorem br_se (A : Type) [AddCommGroup A] (T : PS) : ∃ S : SE (SgA (R ((UB A).gf T)) ((Cmm.ub A).r T))
      (SgA (R ((Pw (UB A)).gf T)) ((Cmm.ub A).pw.r T)) (BA A T),
    S.i = SgA.mp _ _ ((Pw.i (UB A)).gh T).rm ((Pw.i (UB A)).gh T).cont ∧
    S.p = SgA.mp _ _ ((Qt.p (cst A)).gh T).rm ((Qt.p (cst A)).gh T).cont :=
  SgA.se ((OMA.Mo.Br.ses A).fib T) ((OMA.Mo.Br.ses A).sur T) _ _ _

/-- contraction of functions -/
def pw_con (A : Type) [AddCommGroup A] (T : PS) : Con (SgA (R ((Pw (UB A)).gf T)) ((Cmm.ub A).pw.r T)) :=
  SgA.con (OMA.Mo.Pw.gc (UB A) T).ctr _

theorem BA_cn (A : Type) [AddCommGroup A] (T : PS) : Cn (BA A T) := by
  obtain ⟨S, -, -⟩ := br_se A T
  exact ((pw_con A T).cn Sg_z).of_sur _ S.sur

theorem cl3 (n : ℕ) (x : (IK (BA ℤ (Su (Su (Ko ℕ))))).obj (n + 5))
    (hx : (IK (BA ℤ (Su (Su (Ko ℕ))))).cy (n + 5) x) : Cl (T2 (BA ℤ (Su (Su (Ko ℕ))))) 2 (n + 5) x := by
  obtain ⟨S, -, -⟩ := br_se ℤ (Su (Su (Ko ℕ)))
  exact step_cl S (pw_con _ _) (UA_cn _) (n + 3) (cl2 n) x hx

/-- low degrees -/
theorem ac3 (n : ℕ) (hn : n ≤ 3) : Ac (IK (BA ℤ (Su (Su (Ko ℕ))))) n := by
  obtain ⟨T₃, -, -⟩ := br_se ℤ (Su (Su (Ko ℕ)))
  obtain ⟨T₂, -, -⟩ := co_se (Su (Ko ℕ))
  refine step_ac T₃ (pw_con _ _) (UA_cn _) 2 (step_ac T₂ (co_con _) (UA_cn _) 1 fun n hn => ?_) n hn
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · exact S.ac0 (UA_cn _) _
  · exact S.ac1 (UA_cn _) _

end OMA.Hm

end

end MoD19

section MoD20

noncomputable section

namespace OMA.Hm

open unitInterval Topology Filter MeasureTheory
open OMA.Mo (BI nm Ctr Ses Fib Nice Cp J0 R GF GH GC Van nR BF BH PS UB Pw Qt SB Pr NN SS SyF VV WW ZW ZV
  YY KY ZP Br cst Sb tn sw cf th He smB ps push fm Su Co Ko coI coP coC coS)

section gens

/-- spherical classes with nilpotent lifts -/
def Gs (T : PS) (j : ℕ) (z : (UA T).obj (j + 1)) : Prop :=
  ∃ ν : (SgN (R (NN.gf T))).obj (j + 1), (∀ i : Fin (j + 1), (SgN (R (NN.gf T))).res i.succAbove ν = 0) ∧
    sm pN T (j + 1) ν = z

theorem pN_sur (T : PS) : Function.Surjective ((pN.gh T).rm) :=
  OMA.Mo.R_surj _ fun P y => by
    obtain ⟨a, ha⟩ := OMA.Mo.Nn.surj (T.B P) y.1 y.2
    exact ⟨⟨_, ha⟩, rfl⟩

theorem gen0 : Gen (UA (Ko ℕ)) 1 (Gs (Ko ℕ) 0) := by
  rintro x -
  refine ⟨x, ?_, by rw [sub_self]; exact AF.bd_zero _⟩
  induction x using S.ind with
  | h0 => exact zero_mem _
  | ha x y hx hy => exact add_mem hx hy
  | h a e =>
    have h1 : S.mk (E := Cst ℤ) a e = (e : ℤ) • S.mk (E := Cst ℤ) a (1 : ℤ) := by
      rw [← map_zsmul]
      congr 1
      exact (mul_one e).symm
    rw [h1]
    have h2 : Gs (Ko ℕ) 0 a := by
      obtain ⟨ν, hν⟩ := pN_sur (Ko ℕ) (a pt1)
      refine ⟨ContinuousMap.const _ ν, fun i => Sg_z.elim _ _, ContinuousMap.ext fun w => ?_⟩
      show (pN.gh (Ko ℕ)).rm ν = a w
      rw [hν]
      exact OMA.Mo.ko_disc a _ _
    refine zsmul_mem ?_ _
    exact AddSubgroup.subset_closure ⟨a, h2, rfl⟩

theorem gstep (T : PS) (j : ℕ) (hA2 : ∀ r, ∀ n ≤ j, Ac (Sr (UA T) (Cst ℤ) (r + 2)) n)
    (h : Gen (UA T) (j + 1) (Gs T j)) : Gen (UA (Su T)) (j + 2) (Gs (Su T) (j + 1)) := by
  obtain ⟨S₁, hi, hp⟩ := co_se T
  refine step_gen S₁ (co_con T) (UA_z T) j hA2 (Gs T j) _ ?_ h
  rintro z ⟨ν, hν, rfl⟩
  let cI : (SgN (R (NN.gf T))).obj (j + 1) →+ (SgN (R (NN.gf (Co T)))).obj (j + 1) :=
    SgN.mp (coI NN T).rm (coI NN T).cont _
  let cP : ∀ n, (SgN (R (NN.gf (Co T)))).obj n →+ (SgN (R (NN.gf (Su T)))).obj n :=
    fun n => SgN.mp (coP NN T).rm (coP NN T).cont n
  obtain ⟨c, h0, h1⟩ := cone_ex (coC NN T).ctr (cI ν) (fun i => by
    refine (SgN.mp_res (coI NN T).rm (coI NN T).cont i.succAbove ν).symm.trans ?_
    rw [hν, map_zero])
  refine ⟨sm pN (Co T) _ c, ?_, fun i => ?_, cP _ c, fun i => ?_, ?_⟩
  · rw [hi]
    show sm pN (Co T) _ ((SgN (R (NN.gf (Co T)))).res (Fin.succAbove 0) c) = _
    rw [h0]
    rfl
  · show sm pN (Co T) _ ((SgN (R (NN.gf (Co T)))).res i.succ.succAbove c) = 0
    rw [h1, map_zero]
  · show cP _ ((SgN (R (NN.gf (Co T)))).res i.succAbove c) = 0
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [h0]
      exact Sg_ext fun w k a => OMA.Mo.coPI NN T _ _
    · rw [h1, map_zero]
  · rw [hp]
    rfl

/-- generators of the third stage -/
def G3 (T : PS) (z : (BA ℤ T).obj 4) : Prop :=
  ∃ ν : (SgN (R (NN.gf T))).obj 3, (∀ i : Fin 3, (SgN (R (NN.gf T))).res i.succAbove ν = 0) ∧
    ∃ w : (SgN (R ((Pw (UB ℤ)).gf T))).obj 4,
      (SgN (R ((Pw (UB ℤ)).gf T))).res (Fin.succAbove 0) w = sm (Pw.i (UB ℤ)) T 3 (sm pN T 3 ν) ∧
      (∀ i : Fin 4, i ≠ 0 → (SgN (R ((Pw (UB ℤ)).gf T))).res i.succAbove w = 0) ∧
      z = sm (Qt.p (cst ℤ)) T 4 w

theorem gen3 : Gen (BA ℤ (Su (Su (Ko ℕ)))) 4 (G3 _) := by
  have g1 := gstep (Ko ℕ) 0 (fun r n hn => by
    obtain rfl := Nat.le_zero.mp hn
    intro x _
    exact ⟨0, (S.z' (UA_z _) _).elim _ _⟩) gen0
  have g2 := gstep (Su (Ko ℕ)) 1 (fun r n hn => Sr.ac (UA_cn _) (r + 1) n (by omega)) g1
  obtain ⟨S₁, hi, hp⟩ := br_se ℤ (Su (Su (Ko ℕ)))
  refine step_gen S₁ (pw_con _ _) (UA_z _) 2 (fun r n hn => Sr.ac (UA_cn _) (r + 1) n (by omega))
    (Gs _ 2) _ ?_ g2
  rintro z ⟨ν, hν, rfl⟩
  obtain ⟨c, h0, h1⟩ := cone_ex (OMA.Mo.Pw.gc (UB ℤ) _).ctr (sm (Pw.i (UB ℤ)) (Su (Su (Ko ℕ))) 3 (sm pN _ 3 ν))
    (fun i => by rw [sm_res, sm_res, hν, map_zero, map_zero])
  refine ⟨c, ?_, h1, ν, hν, c, h0, fun i hi => ?_, ?_⟩
  · rw [hi]; exact h0
  · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hi
    exact h1 k
  · rw [hp]; rfl

end gens

section coeff
variable {A A' A'' : Type} [AddCommGroup A] [AddCommGroup A'] [AddCommGroup A'']

theorem mr_push (φ : A →+ A') {X Y : Type} (f : X → Y) (B' : Set Y) (x : X →₀ A) :
    Finsupp.mapRange.addMonoidHom φ (push f B' x) = push f B' (Finsupp.mapRange.addMonoidHom φ x) := by
  refine DFunLike.congr_fun (f := (Finsupp.mapRange.addMonoidHom φ).comp (push f B'))
    (g := (push f B').comp (Finsupp.mapRange.addMonoidHom φ)) (Finsupp.addHom_ext fun t a => ?_) x
  show Finsupp.mapRange.addMonoidHom φ (push _ _ _) = push _ _ (Finsupp.mapRange.addMonoidHom φ _)
  rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single]
  by_cases h : f t ∈ B'
  · rw [OMA.Mo.push_single' _ _ _ _ h, OMA.Mo.push_single' _ _ _ _ h, Finsupp.mapRange_zero]
  · rw [OMA.Mo.push_single _ _ _ _ h, OMA.Mo.push_single _ _ _ _ h, Finsupp.mapRange_single]

/-- coefficients on functions -/
def Pwc (φ : A →+ A') : BH (Pw (UB A)) (Pw (UB A')) where
  app P X B :=
    { toFun := fun w p => ⟨Finsupp.mapRange.addMonoidHom φ (w p).1, fun t ht => by
        rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_apply, (w p).2 t ht, map_zero]⟩
      map_zero' := funext fun p => Subtype.ext (map_zero (Finsupp.mapRange.addMonoidHom φ))
      map_add' := fun w w' => funext fun p => Subtype.ext (map_add (Finsupp.mapRange.addMonoidHom φ) _ _) }
  nat := fun f ψ hψ w => funext fun p => Subtype.ext (mr_push φ ψ _ _)

/-- coefficients on the bar construction -/
def Brc (φ : A →+ A') : BH (Br A) (Br A') :=
  Qt.mp (F := Pw (UB A)) (F' := Pw (UB A')) (Pwc φ) (by
    rintro P X B _ ⟨u, rfl⟩
    exact ⟨⟨Finsupp.mapRange.addMonoidHom φ u.1, fun t ht => by
      rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_apply, u.2 t ht, map_zero]⟩, rfl⟩)

/-- the induced maps of simplices -/
def BAm (φ : A →+ A') (T : PS) : AH (BA A T) (BA A' T) :=
  SgA.mp _ _ ((Brc φ).gh T).rm ((Brc φ).gh T).cont

/-- evaluation -/
def evA {T : PS} {n : ℕ} (w : Dl n) (k : ℕ) (a : Fin (k + 1) → I) :
    (BA A T).obj n →+ (Br A).obj (Fin (k + 1)) (T.X (Fin (k + 1))) (T.B (Fin (k + 1))) where
  toFun u := (u w).v k a
  map_zero' := rfl
  map_add' _ _ := rfl

theorem BAm_ext {T : PS} {n : ℕ} {u v : (BA A T).obj n} (h : ∀ w k a, evA w k a u = evA w k a v) : u = v :=
  Sg_ext h

theorem BAm_smul (φ ψ : A →+ A') (k : ℤ) (h : ∀ a, k • φ a = ψ a) (T : PS) (n : ℕ) (x : (BA A T).obj n) :
    k • (BAm φ T).app n x = (BAm ψ T).app n x := by
  refine BAm_ext fun w j a => ?_
  rw [map_zsmul]
  obtain ⟨e, he⟩ := QuotientAddGroup.mk'_surjective _ (evA w j a x)
  have h1 : ∀ φ : A →+ A', evA w j a ((BAm φ T).app n x)
      = QuotientAddGroup.mk' _ ((Pwc φ).app _ _ _ e) := fun φ => by
    show (Brc φ).app _ _ _ (evA w j a x) = _
    rw [← he]; rfl
  rw [h1, h1, ← map_zsmul]
  congr 1
  refine funext fun p => Subtype.ext (Finsupp.ext fun t => ?_)
  exact h _

theorem BAm_comp (φ : A →+ A') (ψ : A' →+ A'') (T : PS) (n : ℕ) (x : (BA A T).obj n) :
    (BAm ψ T).app n ((BAm φ T).app n x) = (BAm (ψ.comp φ) T).app n x := by
  refine BAm_ext fun w j a => ?_
  obtain ⟨e, he⟩ := QuotientAddGroup.mk'_surjective _ (evA w j a x)
  show (Brc ψ).app _ _ _ ((Brc φ).app _ _ _ (evA w j a x)) = (Brc (ψ.comp φ)).app _ _ _ (evA w j a x)
  rw [← he]
  refine congrArg (QuotientAddGroup.mk' _) ?_
  exact funext fun p => Subtype.ext (Finsupp.ext fun t => rfl)

theorem BAm_id (T : PS) (n : ℕ) (x : (BA A T).obj n) : (BAm (AddMonoidHom.id A) T).app n x = x := by
  refine BAm_ext fun w j a => ?_
  obtain ⟨e, he⟩ := QuotientAddGroup.mk'_surjective _ (evA w j a x)
  show (Brc _).app _ _ _ (evA w j a x) = evA w j a x
  rw [← he]
  refine congrArg (QuotientAddGroup.mk' _) ?_
  exact funext fun p => Subtype.ext (Finsupp.ext fun t => rfl)

theorem BAm_zero (T : PS) (n : ℕ) (x : (BA A T).obj n) : (BAm (0 : A →+ A') T).app n x = 0 := by
  have := BAm_smul (0 : A →+ A') 0 0 (fun a => zero_smul _ _) T n x
  rwa [zero_smul, eq_comm] at this

end coeff

/-- rationals modulo integers -/
abbrev QZ : Type := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

/-- one half -/
def hf0 : QZ := QuotientAddGroup.mk (1 / 2 : ℚ)

theorem hf0_two : hf0 + hf0 = 0 := by
  refine (QuotientAddGroup.eq_zero_iff (N := AddSubgroup.zmultiples (1 : ℚ)) ((1 / 2 : ℚ) + 1 / 2)).mpr ?_
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨1, by norm_num⟩

theorem hf0_ne : hf0 ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp ((QuotientAddGroup.eq_zero_iff _).mp h)
  have h1 : (2 * k : ℚ) = 1 := by
    have : (k : ℚ) = 1 / 2 := by simpa using hk
    rw [this]; norm_num
  have h2 : (2 * k : ℤ) = 1 := by exact_mod_cast h1
  omega

/-- vanishing in high degrees for the actual map -/
theorem high_bd (T : PS) (hT : Cn (BA ℤ T)) {n : ℕ} (x : (IK (BA ℤ T)).obj n) (hx : (IK (BA ℤ T)).cy n x)
    (hc : Cl (T2 (BA ℤ T)) 2 n x) :
    (IK (BA QZ T)).bd n ((Im (BAm (zmultiplesHom QZ hf0) T)).app n x) := by
  refine high hT (BA_cn ℚ T) (BAm (AddMonoidHom.mulLeft (1 / 2 : ℚ)) T) ?_
    (BAm (QuotientAddGroup.mk' _) T) _ ?_ x hx hc
  · intro n x
    rw [← two_zsmul, BAm_smul _ (AddMonoidHom.id ℚ) 2 (fun a => by
      show (2 : ℤ) • (1 / 2 * a : ℚ) = a
      rw [zsmul_eq_mul]; push_cast; ring), BAm_id]
  · intro s
    refine ⟨BAm (zmultiplesHom ℚ (1 / 2 ^ (s + 1) : ℚ)) T, fun n x => ?_, fun n x => ?_⟩
    · rw [BAm_comp]
      refine BAm_smul _ _ _ (fun a => ?_) T n x
      show (2 ^ s : ℤ) • (QuotientAddGroup.mk' _ (a • (1 / 2 ^ (s + 1) : ℚ)) : QZ)
        = a • (QuotientAddGroup.mk' _ (1 / 2 : ℚ) : QZ)
      rw [← map_zsmul, ← map_zsmul]
      congr 1
      rw [zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
      push_cast
      field_simp
      ring
    · rw [BAm_comp, BAm_smul _ 0 _ (fun a => ?_) T n x, BAm_zero]
      show (2 ^ (s + 1) : ℤ) • (QuotientAddGroup.mk' _ (a • (1 / 2 ^ (s + 1) : ℚ)) : QZ) = 0
      rw [← map_zsmul]
      refine (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨a, ?_⟩)
      rw [zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
      push_cast
      field_simp

end OMA.Hm

end

end MoD20

section MoD21

noncomputable section

namespace OMA.Hm

open unitInterval Topology Filter MeasureTheory
open OMA.Mo (BI nm Ctr Ses Fib Nice Cp J0 R GF GH GC Van nR BF BH PS UB Pw Qt SB Pr NN SS SyF VV WW ZW ZV
  YY KY ZP Br cst Sb tn sw cf th He smB ps push fm Su Co Ko coI coP coC coS)

/-- maps of simplices on chains -/
abbrev Pf {F F' : BF} (α : BH F F') (T : PS) : AH (ZN (SgN (R (F.gf T)))) (ZN (SgN (R (F'.gf T)))) :=
  Pm (Y := (SgN (R (F.gf T))).pt) (Y' := (SgN (R (F'.gf T))).pt) (Cst ℤ) (fun n => sm α T n) (fun f y => rfl)

theorem Pf_mk {A : Type} [AddCommGroup A] {F' : BF} (α : BH (Br A) F') (T : PS) {n : ℕ}
    (z : (BA A T).obj n) (e : ℤ) : (Pf α T).app n ((S.i (BA A T) (Cst ℤ)).app n (S.mk (E := Cst ℤ) z e))
      = (Finsupp.single (sm α T n z) e : (ZN (SgN (R (F'.gf T)))).obj n)
        - (Finsupp.single 0 e : (ZN (SgN (R (F'.gf T)))).obj n) := by
  rw [S.i_mk, map_sub]
  refine congrArg₂ (· - ·) (Pm_single _ _ _ _ _) ((Pm_single _ _ _ _ _).trans ?_)
  congr 1
  exact map_zero (sm α T n)

/-- the third space -/
abbrev T3 : PS := Su (Su (Ko ℕ))

theorem red_bd (n : ℕ) (y : (IK (BA ℤ T3)).obj n) (hy : (IK (BA ℤ T3)).cy n y) :
    (ZN (SgN (R ((YY hf0 hf0_two).gf T3)))).bd n
      ((Pf (fm hf0 hf0_two) T3).app n ((S.i (BA ℤ T3) (Cst ℤ)).app n y)) := by
  rcases Nat.lt_or_ge n 4 with hn | hn
  · exact (Pf (fm hf0 hf0_two) T3).bd ((S.i (BA ℤ T3) (Cst ℤ)).bd (ac3 n (by omega) y hy))
  · rcases Nat.eq_or_lt_of_le hn with rfl | hn
    · obtain ⟨g, hg, hb⟩ := gen3 y hy
      have h1 := (Pf (fm hf0 hf0_two) T3).bd ((S.i (BA ℤ T3) (Cst ℤ)).bd hb)
      rw [map_sub, map_sub] at h1
      refine AF.bd_of_sub h1 ?_
      clear h1 hb
      induction hg using AddSubgroup.closure_induction with
      | mem g hg =>
        obtain ⟨z, ⟨ν, hν, w, h0, h1, rfl⟩, rfl⟩ := hg
        rw [Pf_mk]
        exact cmp hf0 hf0_two T3 ν hν w h0 h1
      | zero => rw [map_zero, map_zero]; exact AF.bd_zero _
      | add a b _ _ ha hb => rw [map_add, map_add]; exact AF.bd_add ha hb
      | neg a _ ha => rw [map_neg, map_neg]; exact AF.bd_neg ha
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
      have h1 := high_bd T3 (BA_cn ℤ T3) y hy (cl3 m y hy)
      have h2 := (Pf ((KY.i hf0 hf0_two).cp (Br.k hf0 hf0_two)) T3).bd ((S.i (BA QZ T3) (Cst ℤ)).bd h1)
      refine cast (congrArg _ ?_) h2
      refine S.ext (φ := ((Pf ((KY.i hf0 hf0_two).cp (Br.k hf0 hf0_two)) T3).app _).comp
          (((S.i (BA QZ T3) (Cst ℤ)).app _).comp ((Im (BAm (zmultiplesHom QZ hf0) T3)).app _)))
        (ψ := ((Pf (fm hf0 hf0_two) T3).app _).comp ((S.i (BA ℤ T3) (Cst ℤ)).app _)) (fun a e => ?_) y
      show (Pf ((KY.i hf0 hf0_two).cp (Br.k hf0 hf0_two)) T3).app _ ((S.i (BA QZ T3) (Cst ℤ)).app _
          ((Im (BAm (zmultiplesHom QZ hf0) T3)).app _ (S.mk a e)))
        = (Pf (fm hf0 hf0_two) T3).app _ ((S.i (BA ℤ T3) (Cst ℤ)).app _ (S.mk a e))
      rw [S.mp_mk]
      refine (Pf_mk _ T3 _ _).trans ((Pf_mk _ T3 a e).trans ?_).symm
      rfl

/-- vanishing on all cycles -/
theorem main_bd (n : ℕ) (x : (ZN (SgN (R ((Br ℤ).gf T3)))).obj n)
    (hx : (ZN (SgN (R ((Br ℤ).gf T3)))).cy n x) :
    (ZN (SgN (R ((YY hf0 hf0_two).gf T3)))).bd n ((Pf (fm hf0 hf0_two) T3).app n x) := by
  let K := BA ℤ T3
  let x' : (ZK K).obj n := x
  have hx' : (ZK K).cy n x' := hx
  have h1 := red_bd n _ ((S.prh K (Cst ℤ)).cy hx')
  have h2 : (S.i K (Cst ℤ)).app n ((S.prh K (Cst ℤ)).app n x')
      = x' - (Fr.ze K (Cst ℤ)).app n ((Fr.su K.pt (Cst ℤ)).app n x') := S.i_pr x'
  have h3 : (ZK K).bd n ((Fr.ze K (Cst ℤ)).app n ((Fr.su K.pt (Cst ℤ)).app n x')) :=
    (Fr.ze K (Cst ℤ)).bd (Cst.ac ℤ n _ ((Fr.su K.pt (Cst ℤ)).cy hx'))
  have h4 := (Pf (fm hf0 hf0_two) T3).bd h3
  rw [h2, map_sub] at h1
  exact AF.bd_of_sub h1 h4

end OMA.Hm

end

end MoD21

section MoD22

noncomputable section

namespace OMA.Hm

open CategoryTheory Limits Simplicial

/-- vanishing of homology maps from elements -/
theorem hmap_zero {K L : ChainComplex (ModuleCat.{0} ℤ) ℕ} (φ : K ⟶ L) (n : ℕ)
    (h : ∀ z : K.X n, (∀ j, (K.d n j).hom z = 0) → ∃ y : L.X (n + 1), (L.d (n + 1) n).hom y = (φ.f n).hom z) :
    HomologicalComplex.homologyMap φ n = 0 := by
  rw [← cancel_epi (K.homologyπ n), HomologicalComplex.homologyπ_naturality, comp_zero]
  refine ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
  obtain ⟨y, hy⟩ := h ((K.iCycles n).hom c) (fun j => by
    have := congrArg (fun f => (ModuleCat.Hom.hom f) c) (K.iCycles_d n j)
    exact this)
  have h1 : (HomologicalComplex.cyclesMap φ n).hom c = (L.toCycles (n + 1) n).hom y := by
    refine (ModuleCat.mono_iff_injective (L.iCycles n)).mp inferInstance ?_
    have e1 := congrArg (fun f => (ModuleCat.Hom.hom f) c) (HomologicalComplex.cyclesMap_i φ n)
    have e2 := congrArg (fun f => (ModuleCat.Hom.hom f) y) (L.toCycles_i (n + 1) n)
    exact e1.trans (hy.symm.trans e2.symm)
  have h2 := congrArg (fun f => (ModuleCat.Hom.hom f) y) (L.toCycles_comp_homologyπ (n + 1) n)
  show (L.homologyπ n).hom ((HomologicalComplex.cyclesMap φ n).hom c) = 0
  rw [h1]
  exact h2

/-- singular simplices of a space -/
abbrev SgP (X : TopCat.{0}) : PT where
  obj n := C(Dl n, X)
  res f u := u.comp (Dm f)
  res_id u := ContinuousMap.ext fun w => congrArg u (stdSimplex.map_id_apply w)
  res_comp f g u := ContinuousMap.ext fun w => congrArg u (stdSimplex.map_comp_apply f g w)

/-- the coefficient object -/
abbrev Z0 : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

/-- the simplex of Mathlib -/
def sx (X : TopCat.{0}) (n : ℕ) (u : C(Dl (n + 1), X)) : (TopCat.toSSet.obj X) _⦋n⦌ :=
  (TopCat.toSSetObjEquiv X (Opposite.op ⦋n⦌)).symm u

theorem sx_face (X : TopCat.{0}) (n : ℕ) (u : C(Dl (n + 2), X)) (i : Fin (n + 2)) :
    (TopCat.toSSet.obj X).δ i (sx X (n + 1) u) = sx X n (u.comp (Dm i.succAbove)) := rfl

theorem sx_map {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) (u : C(Dl (n + 1), X)) :
    (TopCat.toSSet.map f).app _ (sx X n u) = sx Y n (f.hom.comp u) := rfl

/-- comparison with free modules -/
def bt (X : TopCat.{0}) (n : ℕ) :
    (Fr (SgP X) (Cst ℤ)).obj (n + 1) →+ ((TopCat.toSSet.obj X).chainComplex Z0).X n :=
  Finsupp.liftAddHom fun u => ((TopCat.toSSet.obj X).ιChainComplex (R := Z0) (sx X n u)).hom.toAddMonoidHom

theorem bt_single (X : TopCat.{0}) (n : ℕ) (u : C(Dl (n + 1), X)) (e : ℤ) :
    bt X n (Finsupp.single u e : (Fr (SgP X) (Cst ℤ)).obj (n + 1))
      = ((TopCat.toSSet.obj X).ιChainComplex (R := Z0) (sx X n u)).hom e :=
  Finsupp.liftAddHom_apply_single _ _ _

theorem bt_d (X : TopCat.{0}) (n : ℕ) (x : (Fr (SgP X) (Cst ℤ)).obj (n + 2)) :
    (((TopCat.toSSet.obj X).chainComplex Z0).d (n + 1) n).hom (bt X (n + 1) x)
      = bt X n ((Fr (SgP X) (Cst ℤ)).d (n + 1) x) := by
  refine Fr.ext (φ := (((TopCat.toSSet.obj X).chainComplex Z0).d (n + 1) n).hom.toAddMonoidHom.comp (bt X (n + 1)))
    (ψ := (bt X n).comp ((Fr (SgP X) (Cst ℤ)).d (n + 1))) (fun u e => ?_) x
  show (((TopCat.toSSet.obj X).chainComplex Z0).d (n + 1) n).hom (bt X (n + 1) (Finsupp.single u e))
    = bt X n ((Fr (SgP X) (Cst ℤ)).d (n + 1) (Finsupp.single u e))
  rw [bt_single, AF.d_apply, map_sum]
  have h1 := congrArg (fun f => (ModuleCat.Hom.hom f) e)
    (SSet.ιChainComplex_d (TopCat.toSSet.obj X) (R := Z0) (sx X (n + 1) u))
  refine h1.trans ?_
  have h2 : ∀ i : Fin (n + 2), bt X n ((-1 : ℤ) ^ (i : ℕ) • (Fr (SgP X) (Cst ℤ)).res i.succAbove (Finsupp.single u e))
      = (-1 : ℤ) ^ (i : ℕ) • ((TopCat.toSSet.obj X).ιChainComplex (R := Z0)
        ((TopCat.toSSet.obj X).δ i (sx X (n + 1) u))).hom e := by
    intro i
    rw [map_zsmul, Fr.res_single]
    exact congrArg _ (bt_single X n _ _)
  rw [Finset.sum_congr rfl fun i _ => h2 i, ModuleCat.hom_sum, LinearMap.sum_apply]
  rfl

/-- the inverse -/
def al (X : TopCat.{0}) (n : ℕ) :
    ((TopCat.toSSet.obj X).chainComplex Z0).X n ⟶ ModuleCat.of ℤ (C(Dl (n + 1), X) →₀ ℤ) :=
  Sigma.desc fun s => ModuleCat.ofHom (Finsupp.lsingle (TopCat.toSSetObjEquiv X (Opposite.op ⦋n⦌) s))

theorem al_i (X : TopCat.{0}) (n : ℕ) (u : C(Dl (n + 1), X)) (e : ℤ) :
    (al X n).hom (((TopCat.toSSet.obj X).ιChainComplex (R := Z0) (sx X n u)).hom e) = Finsupp.single u e := by
  have h1 : (TopCat.toSSet.obj X).ιChainComplex (R := Z0) (sx X n u) ≫ al X n
      = ModuleCat.ofHom (Finsupp.lsingle (TopCat.toSSetObjEquiv X (Opposite.op ⦋n⦌) (sx X n u))) :=
    Sigma.ι_desc _ _
  refine (congrArg (fun f => (ModuleCat.Hom.hom f) e) h1).trans ?_
  show Finsupp.single (TopCat.toSSetObjEquiv X (Opposite.op ⦋n⦌) (sx X n u)) e = _
  rw [sx, Equiv.apply_symm_apply]

theorem al_bt (X : TopCat.{0}) (n : ℕ) (x : (Fr (SgP X) (Cst ℤ)).obj (n + 1)) :
    (al X n).hom (bt X n x) = x := by
  refine Fr.ext (φ := (al X n).hom.toAddMonoidHom.comp (bt X n)) (ψ := AddMonoidHom.id _) (fun u e => ?_) x
  show (al X n).hom (bt X n (Finsupp.single u e)) = Finsupp.single u e
  rw [bt_single, al_i]

theorem bt_al (X : TopCat.{0}) (n : ℕ) (z : ((TopCat.toSSet.obj X).chainComplex Z0).X n) :
    bt X n ((al X n).hom z) = z := by
  have h1 : al X n ≫ ModuleCat.ofHom
      ({ toFun := bt X n
         map_add' := map_add (bt X n)
         map_smul' := fun c x => (congrArg (bt X n) (int_smul_eq_zsmul _ c x)).trans
          ((map_zsmul (bt X n) c x).trans (int_smul_eq_zsmul _ c _).symm) } :
        (C(Dl (n + 1), X) →₀ ℤ) →ₗ[ℤ] ((TopCat.toSSet.obj X).chainComplex Z0).X n) = 𝟙 _ := by
    refine SSet.chainComplex_hom_ext fun s => ModuleCat.hom_ext (LinearMap.ext fun e => ?_)
    obtain ⟨u, rfl⟩ : ∃ u, sx X n u = s := ⟨_, Equiv.symm_apply_apply _ s⟩
    show bt X n ((al X n).hom (((TopCat.toSSet.obj X).ιChainComplex (R := Z0) (sx X n u)).hom e)) = _
    rw [al_i]
    exact bt_single X n u e
  exact congrArg (fun f => (ModuleCat.Hom.hom f) z) h1

theorem bt_map {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) (x : (Fr (SgP X) (Cst ℤ)).obj (n + 1)) :
    ((SSet.chainComplexMap (TopCat.toSSet.map f) Z0).f n).hom (bt X n x)
      = bt Y n ((Pm (Y := SgP X) (Y' := SgP Y) (Cst ℤ) (fun n u => f.hom.comp u) (fun f y => rfl)).app _ x) := by
  refine Fr.ext (φ := ((SSet.chainComplexMap (TopCat.toSSet.map f) Z0).f n).hom.toAddMonoidHom.comp (bt X n))
    (ψ := (bt Y n).comp ((Pm (Y := SgP X) (Y' := SgP Y) (Cst ℤ) (fun n u => f.hom.comp u) (fun f y => rfl)).app _))
    (fun u e => ?_) x
  show ((SSet.chainComplexMap (TopCat.toSSet.map f) Z0).f n).hom (bt X n (Finsupp.single u e))
    = bt Y n ((Pm (Y := SgP X) (Y' := SgP Y) (Cst ℤ) (fun n u => f.hom.comp u) (fun f y => rfl)).app _
      (Finsupp.single u e))
  rw [bt_single, Pm_single, bt_single, ← sx_map]
  exact congrArg (fun f => (ModuleCat.Hom.hom f) e)
    (SSet.ι_chainComplexMap_f _ _ (TopCat.toSSet.map f) Z0 (sx X n u))

/-- vanishing on singular homology -/
theorem sing_zero {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (h : ∀ x : (Fr (SgP X) (Cst ℤ)).obj (n + 2), (Fr (SgP X) (Cst ℤ)).cy (n + 2) x →
      (Fr (SgP Y) (Cst ℤ)).bd (n + 2)
        ((Pm (Y := SgP X) (Y' := SgP Y) (Cst ℤ) (fun n u => f.hom.comp u) (fun f y => rfl)).app _ x)) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).obj Z0).map f = 0 := by
  refine hmap_zero (SSet.chainComplexMap (TopCat.toSSet.map f) Z0) (n + 1) fun z hz => ?_
  let x : (Fr (SgP X) (Cst ℤ)).obj (n + 2) := (al X (n + 1)).hom z
  have hx : bt X (n + 1) x = z := bt_al X (n + 1) z
  obtain ⟨y, hy⟩ := h x (by
    show (Fr (SgP X) (Cst ℤ)).d (n + 1) x = 0
    rw [← al_bt X n ((Fr (SgP X) (Cst ℤ)).d (n + 1) x), ← bt_d, hx, hz n, map_zero])
  refine ⟨bt Y (n + 2) y, ?_⟩
  rw [bt_d, hy, ← bt_map, hx]

end OMA.Hm

end

end MoD22

section MoE

set_option maxHeartbeats 1000000 in
open OMA.Mo OMA.Hm in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_331828.main) := by
  intro H
  have h1 := H (OMA.Mo.spec (Br ℤ) (Br.spec ℤ) ℕ) (OMA.Mo.spec (YY hf0 hf0_two) (YY.spec hf0 hf0_two) ℕ)
    (OMA.Mo.specM (OMA.Mo.fm hf0 hf0_two) (Br.spec ℤ) (YY.spec hf0 hf0_two) ℕ) (fun i => ?_) 2
  · exact OMA.Mo.not_fg hf0 hf0_two hf0_ne _ (fun x => rfl) h1
  · have h2 := sing_zero (TopCat.ofHom
      ((OMA.Mo.specM (OMA.Mo.fm hf0 hf0_two) (Br.spec ℤ) (YY.spec hf0 hf0_two) ℕ).level 0)) i
      (fun x hx => main_bd (i + 2) x hx)
    show (LinearMap.range (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (i + 1)).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom _)).hom).FG
    erw [h2]
    show (LinearMap.range (0 : _ →ₗ[ℤ] _)).FG
    rw [LinearMap.range_zero]
    exact Submodule.fg_bot

end MoE
