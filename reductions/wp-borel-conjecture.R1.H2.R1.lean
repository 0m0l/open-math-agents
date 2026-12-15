import OMAReductions.R_wp_borel_conjecture_R1
import Mathlib

/-!
Separate the construction of a map with contractible point inverses from
controlled shrinking. Neither input requires an onto map. In the uniform
closure of the class of such maps, separation at each positive scale is open
and dense. An injective limit has open image by the parity argument below,
so compactness and connectedness give surjectivity.
-/
namespace OMA.R_wp_borel_conjecture_R1_H2_R1

open OMA.S_wp_borel_conjecture Set Metric

/-- The rigidity input asks only for a map with contractible nonempty fibres. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ (M N : Type) [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N],
    ClosedManifold n M → ClosedManifold n N → Aspherical M → Aspherical N →
    Nonempty (ContinuousMap.HomotopyEquiv M N) →
    ∃ f : C(M,N), ∀ y ∈ range f, ContractibleSpace {x // f x = y}

/-- A one-scale shrinking problem independent of the homotopy types.
The new map must stay in the same class so that shrinking can be iterated. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ (M N : Type) [MetricSpace M] [MetricSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N],
    ClosedManifold n M → ClosedManifold n N →
    ∀ f : C(M,N), (∀ y ∈ range f, ContractibleSpace {x // f x = y}) →
    ∀ ε δ : ℝ, 0 < ε → 0 < δ →
      ∃ g : C(M,N), (∀ y ∈ range g, ContractibleSpace {x // g x = y}) ∧
        (∀ x, dist (g x) (f x) < δ) ∧ ∀ x y, g x = g y → dist x y < ε

/-!
We use mod-two cochains on lists of nearby points. A discrete prism gives
local primitives on an equator by contraction in the next sphere. Choosing
the sign of the least coordinate label on each simplex produces successive
cochains whose coboundaries require more and more distinct labels.
-/
namespace LocalParity

open Set Metric
private abbrev F := ZMod 2

private lemma twice (x : F) : x + x = 0 := by
  rw [← two_mul, show (2 : F) = 0 by decide, zero_mul]

variable {X : Type}

private def d (f : List X → F) : List X → F
  | [] => 0
  | x :: l => f l + d (fun t => f (x :: t)) l

private lemma dadd (f g : List X → F) (l : List X) :
    d (fun t => f t + g t) l = d f l + d g l := by
  induction l generalizing f g with
  | nil => simp [d]
  | cons x l ih =>
    rw [d, d, d, ih (fun t => f (x :: t)) (fun t => g (x :: t))]
    abel

private lemma dmap (f : List X → F) (a : X → X) (l : List X) :
    d (fun t => f (t.map a)) l = d f (l.map a) := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, d]
    rw [ih (fun t => f (a x :: t))]

private lemma dd (f : List X → F) (l : List X) : d (d f) l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    simp only [d, dadd, ih, add_zero, twice]

private lemma dcongr (f g : List X → F) (l : List X)
    (h : ∀ t : List X, t ⊆ l → f t = g t) : d f l = d g l := by
  induction l generalizing f g with
  | nil => rfl
  | cons x l ih =>
    rw [d, d, h l (List.subset_cons_of_subset x (List.Subset.refl l))]
    exact congrArg (_ + ·) (ih _ _ fun t ht => h _ (List.cons_subset_cons x ht))

private lemma dzero (f : List X → F) (l : List X)
    (h : ∀ t : List X, t ⊆ l → f t = 0) : d f l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [d, h l (List.subset_cons_of_subset x (List.Subset.refl l)), zero_add]
    exact ih _ fun t ht => h _ (List.cons_subset_cons x ht)

/-- The prism inserts a second copy of each vertex at the change of map. -/
private def prism (a b : X → X) (f : List X → F) : List X → F
  | [] => 0
  | x :: l => f (a x :: b x :: l.map b) + prism a b (fun t => f (a x :: t)) l

private lemma prism_eq (a b : X → X) (f : List X → F) (l : List X) :
    d (prism a b f) l + prism a b (d f) l = f (l.map a) + f (l.map b) := by
  induction l generalizing f with
  | nil => simp [prism, d, twice]
  | cons x l ih =>
    have hp : ∀ g h : List X → F,
        prism a b (fun t => g t + h t) l = prism a b g l + prism a b h l := by
      clear ih
      induction l with
      | nil => simp [prism]
      | cons y l j =>
        intro g h
        rw [prism, prism, prism,
          j (fun t => g (a y :: t)) (fun t => h (a y :: t))]
        abel
    let g := fun t => f (a x :: t)
    let h := fun t => g (b x :: t)
    change prism a b f l + d (fun t => h (t.map b) + prism a b g t) l +
        (f (b x :: l.map b) + (g (l.map b) + d h (l.map b)) +
        prism a b (fun t => f t + d g t) l) = g (l.map a) + f (b x :: l.map b)
    rw [dadd, dmap, hp]
    calc
      _ = (d (prism a b g) l + prism a b (d g) l) + f (b x :: l.map b) +
          g (l.map b) + (prism a b f l + prism a b f l) +
          (d h (l.map b) + d h (l.map b)) := by abel
      _ = _ := by
        rw [ih g, twice, twice, add_zero, add_zero, add_right_comm,
          add_assoc (g (l.map a)), twice, add_zero]

private lemma prism_zero (a b : X → X) (f : List X → F) (l : List X)
    (hf : ∀ t : List X, (∀ x ∈ t, ∃ y ∈ l, x = a y ∨ x = b y) → f t = 0) :
    prism a b f l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [prism, hf, zero_add]
    · apply ih
      intro t ht
      apply hf
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨x, by simp, Or.inl rfl⟩
      obtain ⟨y, hy, he⟩ := ht z hz
      exact ⟨y, List.mem_cons_of_mem _ hy, he⟩
    · intro z hz
      simp only [List.mem_cons, List.mem_map] at hz
      rcases hz with rfl | rfl | ⟨y,hy,rfl⟩
      · exact ⟨x, by simp, Or.inl rfl⟩
      · exact ⟨x, by simp, Or.inr rfl⟩
      · exact ⟨y, List.mem_cons_of_mem _ hy, Or.inr rfl⟩

variable [MetricSpace X]

private def Fine (S : Set X) (r : ℝ) (l : List X) : Prop :=
  (∀ x ∈ l, x ∈ S) ∧ ∀ x ∈ l, ∀ y ∈ l, dist x y < r

private lemma Fine.sub {S : Set X} {r : ℝ} {l t : List X} (hl : Fine S r l) (ht : t ⊆ l) :
    Fine S r t := ⟨fun x hx => hl.1 x (ht hx), fun x hx y hy => hl.2 x (ht hx) y (ht hy)⟩

private lemma transport {S T : Set X} (hs : IsCompact S) {r : ℝ} (hr : 0 < r)
    (f : List X → F) (hf : ∀ l, Fine T r l → d f l = 0)
    (H : ℝ → X → X) (hc : ContinuousOn (fun z : ℝ × X => H z.1 z.2) (Icc 0 1 ×ˢ S))
    (hm : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ S, H t x ∈ T) :
    ∃ ε > (0 : ℝ), ∃ g : List X → F, ∀ l, Fine S ε l →
      d g l = f (l.map (H 0)) + f (l.map (H 1)) := by
  obtain ⟨ε, he, hu⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod hs).uniformContinuousOn_of_continuous hc) r hr
  refine ⟨ε, he, ?_⟩
  obtain ⟨m, hm'⟩ := exists_nat_gt (1 / ε)
  have mp : (0:ℝ) < m := lt_trans (by positivity) hm'
  have md := (div_lt_iff₀ he).mp hm'
  let u (j : ℕ) := (j : ℝ) / m
  have ui (j : ℕ) (hj : j ≤ m) : u j ∈ Icc (0:ℝ) 1 :=
    ⟨by unfold u; positivity, (div_le_one mp).mpr (by exact_mod_cast hj)⟩
  have aux (j : ℕ) (hj : j ≤ m) : ∃ g : List X → F, ∀ l, Fine S ε l →
      d g l = f (l.map (H 0)) + f (l.map (H (u j))) := by
    induction j with
    | zero =>
      refine ⟨fun _ => 0, fun l _ => ?_⟩
      rw [dzero _ _ (fun _ _ => rfl), show u 0 = 0 by simp [u], twice]
    | succ j ih =>
      have hj' := Nat.le_of_succ_le hj
      obtain ⟨g, hg⟩ := ih hj'
      let a := H (u j)
      let b := H (u (j+1))
      refine ⟨fun l => g l + prism a b f l, fun l hl => ?_⟩
      have hstep : dist (u j) (u (j+1)) < ε := by
        rw [Real.dist_eq, abs_lt]
        unfold u
        rw [Nat.cast_add, Nat.cast_one, ← sub_div, div_lt_iff₀ mp, lt_div_iff₀ mp]
        constructor <;> nlinarith
      have pv : prism a b (d f) l = 0 := by
        apply prism_zero
        intro t ht
        have rep (x : X) (hx : x ∈ t) : ∃ s ∈ ({u j, u (j+1)} : Set ℝ), ∃ y ∈ l, x = H s y := by
          obtain ⟨y,hy,h | h⟩ := ht x hx
          · exact ⟨_, Or.inl rfl, y, hy, h⟩
          · exact ⟨_, Or.inr rfl, y, hy, h⟩
        have mem (s : ℝ) (h : s ∈ ({u j, u (j+1)} : Set ℝ)) : s ∈ Icc (0:ℝ) 1 := by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
          rcases h with h|h
          · exact h.symm ▸ ui j hj'
          · exact h.symm ▸ ui _ hj
        apply hf
        constructor
        · intro x hx
          obtain ⟨s,hs',y,hy,rfl⟩ := rep x hx
          exact hm s (mem s hs') y (hl.1 y hy)
        · intro x hx y hy
          obtain ⟨s,hs',v,hv,rfl⟩ := rep x hx
          obtain ⟨w,hw,z,hz,rfl⟩ := rep y hy
          apply hu (s,v) ⟨mem s hs', hl.1 v hv⟩ (w,z) ⟨mem w hw, hl.1 z hz⟩
          rw [Prod.dist_eq, max_lt_iff]
          refine ⟨?_, hl.2 v hv z hz⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs' hw
          rcases hs' with rfl|rfl <;> rcases hw with rfl|rfl <;>
            simp [he, hstep, dist_comm (u (j+1)) (u j)]
      have h := prism_eq a b f l
      rw [pv, add_zero] at h
      rw [dadd, hg l hl, h, ← add_assoc, add_assoc (f (l.map (H 0))) _ (f (l.map a)), twice,
        add_zero]
  simpa only [show u m = 1 by exact div_self mp.ne'] using aux m le_rfl

variable {n : ℕ}

private abbrev V (n : ℕ) := Fin n → ℝ

private def rim (n k : ℕ) : Set (V n) :=
  sphere (0 : V n) 1 ∩ ⋂ i : Fin n, {x : V n | k ≤ i.val → x i = 0}

private lemma compact_rim (k : ℕ) : IsCompact (rim n k) := by
  apply (isCompact_sphere _ _).inter_right
  refine isClosed_iInter fun i => ?_
  by_cases h : k ≤ i.val
  · simpa only [h, true_implies] using
      (show IsClosed {x : V n | x i = 0} from isClosed_eq (continuous_apply i) continuous_const)
  · simp [h]

private lemma rim_spec {x : V n} {k : ℕ} :
    x ∈ rim n k ↔ ‖x‖ = 1 ∧ ∀ i : Fin n, k ≤ i.val → x i = 0 := by
  simp [rim]

private lemma rim_neg {x : V n} {k : ℕ} (hx : x ∈ rim n k) : -x ∈ rim n k := by
  obtain ⟨hn,h⟩ := rim_spec.mp hx
  exact rim_spec.mpr ⟨by simpa, fun i hi => by simp [h i hi]⟩

private lemma rim_inc {x : V n} {k : ℕ} (hx : x ∈ rim n k) : x ∈ rim n (k+1) := by
  obtain ⟨hn,h⟩ := rim_spec.mp hx
  exact rim_spec.mpr ⟨hn, fun i hi => h i (by omega)⟩

private lemma primitive {S T : Set (V n)} (hs : IsCompact S) {r : ℝ} (hr : 0 < r)
    (f : List (V n) → F) (hf : ∀ l, Fine T r l → d f l = 0)
    (p : V n) (hp : p ∈ T)
    (ha : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ S, x + t • p ∈ T)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ S, t • x + p ∈ T) :
    ∃ ε > (0 : ℝ), ∃ g : List (V n) → F, ∀ l, Fine S ε l → d g l = f l := by
  obtain ⟨u, hu, g, hg⟩ := transport hs hr f hf (fun t x => x + t • p) (by fun_prop) ha
  obtain ⟨v, hv, h, hh⟩ := transport hs hr f hf (fun t x => t • x + p) (by fun_prop) hb
  let c : V n → V n := fun _ => p
  refine ⟨min u v, lt_min hu hv, fun l => g l + h l + f (p :: l.map c), ?_⟩
  intro l hl
  have ht := hg l ⟨hl.1, fun x hx y hy => (lt_min_iff.mp (hl.2 x hx y hy)).1⟩
  have hw := hh l ⟨hl.1, fun x hx y hy => (lt_min_iff.mp (hl.2 x hx y hy)).2⟩
  have hf' := hf (p :: l.map c) (by
    have he : ∀ x ∈ p :: l.map c, x = p := by simp [c]
    exact ⟨fun x hx => (he x hx).symm ▸ hp, fun x hx y hy => by
      rw [he x hx, he y hy, dist_self]; exact hr⟩)
  rw [d] at hf'
  simp only [zero_smul, add_zero, zero_add, one_smul] at ht hw
  change d g l = f (l.map id) + _ at ht
  rw [List.map_id] at ht
  rw [dadd, dadd, ht, hw, dmap (fun t => f (p :: t)) c]
  change (f l + _) + (f (l.map c) + _) + _ = _
  rw [add_add_add_comm (f l), twice, add_zero, add_assoc, hf', add_zero]

private lemma pole {k : ℕ} (hk : k < n) :
    ∃ p ∈ rim n (k+1), (∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ rim n k, x + t • p ∈ rim n (k+1)) ∧
      (∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ rim n k, t • x + p ∈ rim n (k+1)) := by
  let j : Fin n := ⟨k,hk⟩
  let p : V n := fun i => if i = j then 1 else 0
  have hunit : p j = 1 := by simp [p]
  have off (i : Fin n) (hi : k + 1 ≤ i.val) : p i = 0 := by
    simp [p, show i ≠ j by intro e; rw [e] at hi; exact Nat.not_succ_le_self _ hi]
  have hx {x : V n} (h : x ∈ rim n k) : x j = 0 := (rim_spec.mp h).2 j le_rfl
  have hs {x : V n} (h : x ∈ rim n k) (a b : ℝ) (ha : a ∈ Icc (0:ℝ) 1)
      (hb : b ∈ Icc (0:ℝ) 1) (hab : a = 1 ∨ b = 1) :
      a • x + b • p ∈ rim n (k+1) := by
    refine rim_spec.mpr ⟨le_antisymm ?_ ?_, ?_⟩
    · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro i
      by_cases hi : i = j
      · simp [hi, hx h, hunit, Real.norm_of_nonneg hb.1, hb.2]
      · have hn := norm_le_pi_norm x i
        rw [(rim_spec.mp h).1] at hn
        simp only [Pi.add_apply, Pi.smul_apply, p, if_neg hi, smul_zero, add_zero,
          norm_smul, Real.norm_of_nonneg ha.1]
        exact mul_le_one₀ ha.2 (norm_nonneg _) hn
    · rcases hab with rfl|rfl
      · rw [one_smul, ← (rim_spec.mp h).1]
        apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
        intro i
        by_cases e : i = j
        · simpa only [e, hx h, norm_zero] using (norm_nonneg (x + b • p))
        · simpa [p, e] using norm_le_pi_norm (x + b • p) i
      · simpa [hx h, hunit] using norm_le_pi_norm (a • x + (1:ℝ) • p) j
    · intro i hi
      simp [(rim_spec.mp h).2 i (by omega), off i hi]
  refine ⟨p, rim_spec.mpr ⟨?_,off⟩, ?_, ?_⟩
  · refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_) ?_
    · intro i
      unfold p
      split <;> simp
    · simpa [hunit] using norm_le_pi_norm p j
  · intro t ht x h
    simpa using hs h 1 t (by simp) ht (Or.inl rfl)
  · intro t ht x h
    simpa using hs h t 1 ht (by simp) (Or.inr rfl)

private def negL (l : List (V n)) := l.map Neg.neg

private lemma fine_neg {l : List (V n)} {r : ℝ} {k : ℕ} (h : Fine (rim n k) r l) :
    Fine (rim n k) r (negL l) := by
  constructor
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact rim_neg (h.1 y hy)
  · intro x hx y hy
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    simpa using h.2 v hv z hz

private def base : List (V n) → F
  | [] => 1
  | _ :: _ => 0

private def b (w : List (V n) → F) : ℕ → List (V n) → F
  | 0 => d base
  | k+1 => d (fun l => w l * b w k l)

private lemma closed_b (w : List (V n) → F) (k : ℕ) (l : List (V n)) :
    d (b w k) l = 0 := by cases k <;> exact dd _ _

private lemma empty_b (w : List (V n) → F) (k : ℕ) : b w k [] = 0 := by
  cases k <;> rfl

private lemma neg_b (w : List (V n) → F) {r : ℝ}
    (hw : ∀ l, Fine (rim n n) r l → l ≠ [] → w l + w (negL l) = 1)
    (k : ℕ) (l : List (V n)) (hl : Fine (rim n n) r l) :
    b w k (negL l) = b w k l := by
  induction k generalizing l with
  | zero =>
    unfold b negL
    rw [← dmap]
    apply dcongr
    intro t _
    cases t <;> rfl
  | succ k ih =>
    have ht : b w (k+1) (negL l) + b w (k+1) l = d (b w k) l := by
      rw [b, negL, ← dmap, ← dadd]
      apply dcongr
      intro t h
      change w (negL t) * b w k (negL t) + w t * b w k t = _
      by_cases he : t = []
      · simp [he, negL, empty_b]
      rw [ih t (hl.sub h), ← add_mul, add_comm, hw t (hl.sub h) he, one_mul]
    exact add_right_cancel (ht.trans ((closed_b _ _ _).trans (twice _).symm))

private lemma rim_top {x : V n} {k : ℕ} (hx : x ∈ rim n k) : x ∈ rim n n :=
  rim_spec.mpr ⟨(rim_spec.mp hx).1, fun i hi => False.elim (Nat.not_le.mpr i.isLt hi)⟩

private lemma obstruction (w : List (V n) → F) {r : ℝ} (hr : 0 < r)
    (hw : ∀ l, Fine (rim n n) r l → l ≠ [] → w l + w (negL l) = 1)
    (k : ℕ) (hk : k < n) (g : List (V n) → F)
    (hc : ∀ l, Fine (rim n (k+1)) r l → d g l + d g (negL l) = b w k l) : False := by
  induction k generalizing g r with
  | zero =>
    obtain ⟨p,hp,_⟩ := pole hk
    have a := hc [p] (by simp [Fine, hp, hr])
    simp [negL, b, d, base, twice] at a
  | succ k ih =>
    obtain ⟨p,hp,ha,hb⟩ := pole hk
    let f := fun t => w t * b w k t + (g t + g (t.map Neg.neg))
    have hf : ∀ l, Fine (rim n (k+1+1)) r l → d f l = 0 := by
      intro l hl
      unfold f
      rw [dadd, dadd, dmap]
      change b w (k+1) l + (d g l + d g (negL l)) = 0
      rw [hc l hl, twice]
    obtain ⟨ε,he,j,hj⟩ := primitive (compact_rim _) hr f hf p hp ha hb
    refine ih (lt_min hr he) (fun l hl => hw l ⟨hl.1, fun x hx y hy =>
      (lt_min_iff.mp (hl.2 x hx y hy)).1⟩) (by omega) j ?_
    intro l hl
    have ht : Fine (rim n n) r l := ⟨fun x hx => rim_top (hl.1 x hx),
      fun x hx y hy => (lt_min_iff.mp (hl.2 x hx y hy)).1⟩
    have hu : Fine (rim n (k+1)) ε l := ⟨hl.1, fun x hx y hy =>
      (lt_min_iff.mp (hl.2 x hx y hy)).2⟩
    rw [hj l hu, hj _ (fine_neg hu)]
    change w l * b w k l + (g l + g (negL l)) + (w (negL l) * b w k (negL l) +
      (g (negL l) + g (negL (negL l)))) = _
    rw [neg_b w hw _ l ht, show negL (negL l) = l by simp [negL],
      add_comm (g (negL l)), add_add_add_comm, twice, add_zero, ← add_mul]
    by_cases h : l = []
    · simp [h, empty_b]
    rw [hw l ht h, one_mul]

private lemma dmul (a : F) (f : List (V n) → F) (l : List (V n)) :
    d (fun t => a * f t) l = a * d f l := by
  induction l generalizing f with
  | nil => simp [d]
  | cons x l ih =>
    rw [d, d, mul_add, ih (fun t => f (x :: t))]

/-- A nonzero coboundary needs a new label since the multiplier is
constant on every face retaining all labels. -/
private lemma support_bound (w : List (V n) → F) (L : List (V n) → Finset (Fin n))
    (h1 : ∀ x ∈ closedBall (0 : V n) 1, (L [x]).Nonempty)
    (hm : ∀ l t, t ⊆ l → L t ⊆ L l)
    {r : ℝ} (hw : ∀ l, Fine (closedBall 0 1) r l → ∀ t, t ⊆ l → L t = L l → w t = w l)
    (k : ℕ) (l : List (V n)) (hl : Fine (closedBall 0 1) r l)
    (hc : (L l).card ≤ k) : b w k l = 0 := by
  induction k generalizing l with
  | zero =>
    cases l with
    | nil => rfl
    | cons x l =>
      have h := Finset.card_pos.mpr (h1 x (hl.1 x (by simp)))
      have h' := Finset.card_le_card (hm (x :: l) [x] (by simp))
      omega
  | succ k ih =>
    rw [b]
    calc
      _ = d (fun t => w l * b w k t) l := by
        apply dcongr
        intro t ht
        by_cases e : L t = L l
        · rw [hw l hl t ht e]
        have ct := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hm _ _ ht, e⟩)
        rw [ih t (hl.sub ht) (by omega), mul_zero, mul_zero]
      _ = 0 := by rw [dmul, closed_b, mul_zero]

private lemma impossible {r : ℝ} (hr : 0 < r) (w : List (V (n+1)) → F)
    (hw : ∀ l, Fine (rim (n+1) (n+1)) r l → l ≠ [] → w l + w (negL l) = 1)
    (h : ∀ l, Fine (closedBall 0 1) r l → b w (n+1) l = 0) : False := by
  let f := fun l => w l * b w n l
  obtain ⟨ε,he,j,hj⟩ := primitive (compact_rim (n+1)) hr f
    (T := closedBall 0 1) h 0 (by simp)
    (by intro t _ x hx; simp [(rim_spec.mp hx).1])
    (by
      intro t ht x hx
      simp [norm_smul, (rim_spec.mp hx).1, Real.norm_of_nonneg ht.1, ht.2])
  refine obstruction w (lt_min hr he) (fun l hl => hw l ⟨hl.1, fun x hx y hy =>
    (lt_min_iff.mp (hl.2 x hx y hy)).1⟩) n (by omega) j ?_
  intro l hl
  have ht : Fine (rim (n+1) (n+1)) r l := ⟨hl.1, fun x hx y hy =>
    (lt_min_iff.mp (hl.2 x hx y hy)).1⟩
  have hu : Fine (rim (n+1) (n+1)) ε l := ⟨hl.1, fun x hx y hy =>
    (lt_min_iff.mp (hl.2 x hx y hy)).2⟩
  rw [hj l hu, hj _ (fine_neg hu)]
  unfold f
  rw [neg_b w hw _ l ht, ← add_mul]
  by_cases e : l = []
  · simp [e, empty_b]
  rw [hw l ht e, one_mul]

/-- A continuous vector field odd on the boundary of the cube has a zero. -/
private lemma cube_zero (u : V n → V n) (hu : ContinuousOn u (closedBall 0 1))
    (ho : ∀ x : V n, ‖x‖ = 1 → u (-x) = -u x) :
    ∃ x ∈ closedBall (0 : V n) 1, u x = 0 := by
  classical
  cases n with
  | zero => exact ⟨0, by simp, Subsingleton.elim _ _⟩
  | succ n =>
    by_contra! hn
    obtain ⟨a,ha,hmin⟩ := (isCompact_closedBall _ _).exists_forall_le'
      hu.norm (fun x hx => norm_pos_iff.mpr (hn x hx))
    let c := a / 2
    have hc : 0 < c := half_pos ha
    obtain ⟨r,hr,hd⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_closedBall _ _).uniformContinuousOn_of_continuous hu) c hc
    let L (l : List (V (n+1))) := Finset.univ.filter fun i => ∃ x ∈ l, c ≤ |u x i|
    have mem (l : List (V (n+1))) (i : Fin (n+1)) :
        i ∈ L l ↔ ∃ x ∈ l, c ≤ |u x i| := by simp [L]
    have hm (l t : List (V (n+1))) (ht : t ⊆ l) : L t ⊆ L l := by
      intro i hi
      obtain ⟨x,hx,h⟩ := (mem t i).mp hi
      exact (mem l i).mpr ⟨x,ht hx,h⟩
    have h1 (x : V (n+1)) (hx : x ∈ closedBall (0 : V (n+1)) 1) : (L [x]).Nonempty := by
      by_contra h
      have hle : ‖u x‖ ≤ c := by
        apply (pi_norm_le_iff_of_nonneg hc.le).mpr
        intro i
        rw [Real.norm_eq_abs]
        exact le_of_not_ge fun h' => h ⟨i, (mem _ i).mpr ⟨x, by simp, h'⟩⟩
      exact (half_lt_self ha).not_ge ((hmin x hx).trans hle)
    let pick (s : Finset (Fin (n+1))) := if h : s.Nonempty then s.min' h else 0
    let pos (l : List (V (n+1))) := ∃ x ∈ l, c ≤ u x (pick (L l))
    let w (l : List (V (n+1))) : F := if pos l then 1 else 0
    have sep (l : List (V (n+1))) (hl : Fine (closedBall 0 1) r l)
        (x) (hx : x ∈ l) (y) (hy : y ∈ l) (i : Fin (n+1))
        (hp : c ≤ u x i) (hn' : u y i ≤ -c) : False := by
      have e := hd x (hl.1 x hx) y (hl.1 y hy) (hl.2 x hx y hy)
      rw [dist_eq_norm] at e
      have h := lt_of_le_of_lt (norm_le_pi_norm (u x - u y) i) e
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt] at h
      linarith
    have both (l : List (V (n+1))) (hl : Fine (closedBall 0 1) r l)
        (hne : l ≠ []) : pos l ∨ (∃ x ∈ l, u x (pick (L l)) ≤ -c) := by
      obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil l hne
      have hs := (h1 y (hl.1 y hy)).mono (hm l [y] (by simpa))
      have hi : pick (L l) ∈ L l := by simp [pick, hs, Finset.min'_mem]
      obtain ⟨x,hx,h⟩ := (mem l _).mp hi
      rcases le_abs.mp h with h|h
      · exact Or.inl ⟨x,hx,h⟩
      · exact Or.inr ⟨x,hx,by linarith⟩
    apply impossible hr w
    · intro l hl hne
      have hball : Fine (closedBall 0 1) r l :=
        ⟨fun x hx => sphere_subset_closedBall (hl.1 x hx).1, hl.2⟩
      have hodd (x) (hx : x ∈ l) := ho x (rim_spec.mp (hl.1 x hx)).1
      have eq : L (negL l) = L l := by
        ext i
        rw [mem, mem]
        constructor
        · rintro ⟨x,hx,h⟩
          obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
          exact ⟨y,hy, by simpa [hodd y hy] using h⟩
        · rintro ⟨x,hx,h⟩
          exact ⟨-x,List.mem_map_of_mem hx, by simpa [hodd x hx]⟩
      have e : pos (negL l) ↔ ¬ pos l := by
        constructor
        · rintro ⟨x,hx,h⟩ ⟨y,hy,h'⟩
          obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
          rw [eq, hodd z hz, Pi.neg_apply] at h
          exact sep _ hball y hy z hz _ h' (by linarith)
        · intro he
          obtain ⟨x,hx,h⟩ := (both l hball hne).resolve_left he
          exact ⟨-x,List.mem_map_of_mem hx, by rw [eq, hodd x hx, Pi.neg_apply]; linarith⟩
      by_cases h : pos l <;> simp [w, e, h]
    · intro l hl
      refine support_bound w L h1 hm ?_ _ _ hl (by simpa using Finset.card_le_univ (L l))
      intro s hs t ht h
      by_cases e : t = []
      · subst t
        have he : s = [] := by
          by_contra hne
          obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil s hne
          have hh := (h1 x (hs.1 x hx)).mono (hm s [x] (by simpa))
          rw [← h] at hh
          simp [L] at hh
        rw [he]
      have iff : pos t ↔ pos s := by
        constructor
        · rintro ⟨x,hx,hp⟩
          exact ⟨x,ht hx,by rwa [← h]⟩
        · rintro ⟨x,hx,hp⟩
          apply (both t (hs.sub ht) e).resolve_right
          rintro ⟨y,hy,hn'⟩
          rw [h] at hn'
          exact sep s hs x hx y (ht hy) _ hp hn'
      simp only [w, iff]

/-- On the outer half of the cube the two evaluation points are separated.
On the inner half the second point stays fixed at the centre. -/
private lemma open_image (U : Set (V n)) (f : V n → V n)
    (hu : IsOpen U) (hc : ContinuousOn f U) (hi : InjOn f U) : IsOpen (f '' U) := by
  rw [Metric.isOpen_iff]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨R,hR,hU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds hx)
  let K := closedBall (0 : V n) 1
  let t (v : V n) := max 0 (2 * ‖v‖ - 1)
  have tc : Continuous t := by unfold t; fun_prop
  have t0 (v : V n) : 0 ≤ t v := le_max_left _ _
  have t1 (v : V n) (hv : v ∈ K) : t v ≤ 1 := by
    have he : ‖v‖ ≤ 1 := by simpa [K] using hv
    exact max_le zero_le_one (by linarith)
  let a (v : V n) := x + R • v
  let b' (v : V n) := x - (R * t v) • v
  have ha : MapsTo a K U := by
    intro v hv
    apply hU
    rw [mem_closedBall, dist_eq_norm]
    unfold a
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le]
    exact mul_le_of_le_one_right hR.le (by simpa [K] using hv)
  have hb : MapsTo b' K U := by
    intro v hv
    apply hU
    rw [mem_closedBall, dist_eq_norm]
    unfold b'
    rw [sub_right_comm, sub_self, zero_sub, norm_neg, norm_smul,
      Real.norm_of_nonneg (mul_nonneg hR.le (t0 v))]
    exact (mul_le_of_le_one_right (mul_nonneg hR.le (t0 v))
      (show ‖v‖ ≤ 1 by simpa [K] using hv)).trans (mul_le_of_le_one_right hR.le (t1 v hv))
  let D (v : V n) := f (a v) - f (b' v)
  have dc : ContinuousOn D K :=
    (hc.comp (show ContinuousOn a K by unfold a; fun_prop) ha).sub
      (hc.comp (show ContinuousOn b' K by unfold b'; fun_prop) hb)
  have hK : IsCompact (K ∩ {v | (1:ℝ)/2 ≤ ‖v‖}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hpos : ∀ v ∈ K ∩ {v | (1:ℝ)/2 ≤ ‖v‖}, 0 < ‖D v‖ := by
    rintro v ⟨hv,hv'⟩
    change (1:ℝ)/2 ≤ ‖v‖ at hv'
    apply norm_pos_iff.mpr
    intro h
    have e := hi (ha hv) (hb hv) (sub_eq_zero.mp h)
    have ev : (R + R * t v) • v = 0 := by
      rw [add_smul]
      unfold a b' at e
      exact add_left_cancel (a := x) (by rw [← add_assoc, e, sub_add_cancel, add_zero])
    have hp : 0 < R + R * t v := add_pos_of_pos_of_nonneg hR (mul_nonneg hR.le (t0 v))
    have nz : v ≠ 0 := norm_pos_iff.mp (by linarith)
    exact (smul_ne_zero hp.ne' nz) ev
  obtain ⟨δ,hδ,hgap⟩ := hK.exists_forall_le' (dc.norm.mono inter_subset_left) hpos
  refine ⟨δ,hδ,?_⟩
  intro y hy
  let u (v : V n) := D v - (1 - t v) • (y - f x)
  have uc : ContinuousOn u K :=
    dc.sub ((continuous_const.sub tc).continuousOn.smul continuousOn_const)
  have uo : ∀ v : V n, ‖v‖ = 1 → u (-v) = -u v := by
    intro v hv
    have htv : t v = 1 := by norm_num [t, hv]
    have htn : t (-v) = 1 := by norm_num [t, hv]
    simp [u, D, a, b', htv, htn, sub_eq_add_neg, add_comm]
  obtain ⟨v,hv,he⟩ := cube_zero u uc uo
  have e : D v = (1 - t v) • (y - f x) := sub_eq_zero.mp he
  have hsmall : ‖v‖ < 1 / 2 := by
    by_contra! h
    have hlow := hgap v ⟨hv,h⟩
    rw [e, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (t1 v hv))] at hlow
    rw [mem_ball, dist_eq_norm] at hy
    exact hy.not_ge (hlow.trans (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (t0 v))))
  have ht : t v = 0 := max_eq_left (by linarith)
  refine ⟨a v, ha hv, ?_⟩
  simpa [D, b', ht] using e

end LocalParity
open LocalParity

lemma charts {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hu : IsOpen U) (hc : ContinuousOn f U) (hi : Set.InjOn f U) : IsOpen (f '' U) := by
  let e : EuclideanSpace ℝ (Fin n) ≃ₜ LocalParity.V n :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).toHomeomorph
  let g := fun x => e (f (e.symm x))
  have hg : ContinuousOn g (e.symm ⁻¹' U) :=
    e.continuous.comp_continuousOn (hc.comp e.symm.continuous.continuousOn
      (fun _ h => h))
  have hin : Set.InjOn g (e.symm ⁻¹' U) :=
    fun _ ha _ hb he => e.symm.injective (hi ha hb (e.injective he))
  have h := LocalParity.open_image _ g (hu.preimage e.symm.continuous) hg hin
  have eq : f '' U = e ⁻¹' (g '' (e.symm ⁻¹' U)) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨e x, by simpa, by simp [g]⟩
    · rintro ⟨x,hx,he⟩
      exact ⟨e.symm x, hx, e.injective he⟩
  rw [eq]
  exact h.preimage e.continuous

lemma open_range (n : ℕ) {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    (f : C(M,N)) (hi : Function.Injective f) : IsOpen (range f) := by
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨x,rfl⟩
  let a := chartAt (EuclideanSpace ℝ (Fin n)) x
  let b' := chartAt (EuclideanSpace ℝ (Fin n)) (f x)
  let U := a.target ∩ (f ∘ a.symm) ⁻¹' b'.source
  have hc := f.continuous.comp_continuousOn a.symm.continuousOn
  have hu : IsOpen U := hc.isOpen_inter_preimage a.open_target b'.open_source
  let k := b' ∘ f ∘ a.symm
  have hk : ContinuousOn k U :=
    b'.continuousOn.comp (hc.mono inter_subset_left) (fun _ h => h.2)
  have hi' : InjOn k U :=
    fun _ hz _ hw e => a.symm.injOn hz.1 hw.1 (hi (b'.injOn hz.2 hw.2 e))
  have hs : k '' U ⊆ b'.target := by
    rintro _ ⟨z,hz,rfl⟩
    exact b'.map_source hz.2
  refine ⟨b'.symm '' (k '' U), ?_, b'.symm.isOpen_image_of_subset_source
    (charts U k hu hk hi') hs, ?_⟩
  · rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨a.symm z, (b'.left_inv hz.2).symm⟩
  · have hax : x ∈ a.source := mem_chart_source _ _
    have hbx : f x ∈ b'.source := mem_chart_source _ _
    refine ⟨b' (f x), ⟨a x, ⟨a.map_source hax, ?_⟩, ?_⟩, b'.left_inv hbx⟩
    · change f (a.symm (a x)) ∈ b'.source
      rwa [a.left_inv hax]
    · simp [k, a.left_inv hax]

lemma injective_limit {M N : Type} [MetricSpace M] [MetricSpace N] [CompactSpace M]
    [CompactSpace N] (A : Set C(M,N)) (ha : A.Nonempty)
    (h : ∀ f ∈ A, ∀ ε δ : ℝ, 0 < ε → 0 < δ →
      ∃ g ∈ A, (∀ x, dist (g x) (f x) < δ) ∧ ∀ x y, g x = g y → dist x y < ε) :
    ∃ f : C(M,N), Function.Injective f := by
  let S := closure A
  have : Nonempty S := ha.closure.to_subtype
  have : IsClosed S := isClosed_closure
  have : CompleteSpace S := IsClosed.completeSpace_coe
  let U (i : ℕ) : Set S := {f | ∀ x y, f.val x = f.val y → dist x y < 1 / ((i:ℝ)+1)}
  have ho (i : ℕ) : IsOpen (U i) := by
    apply Metric.isOpen_iff.mpr
    intro f hf
    let K := {z : M × M | 1 / ((i:ℝ)+1) ≤ dist z.1 z.2}
    have hK : IsCompact K :=
      (isClosed_le continuous_const (continuous_fst.dist continuous_snd)).isCompact
    obtain ⟨a,ha',hl⟩ := hK.exists_forall_le'
      (f := fun z => dist (f.val z.1) (f.val z.2)) (by fun_prop)
      (a := 0) (fun z hz => dist_pos.mpr fun e => (not_lt.mpr hz) (hf z.1 z.2 e))
    refine ⟨a/2, by positivity, ?_⟩
    intro g hg x y he
    by_contra! hx
    have hxy := hl (x,y) hx
    change dist g.val f.val < a/2 at hg
    have h1 := (ContinuousMap.dist_apply_le_dist x).trans_lt hg
    have h2 := (ContinuousMap.dist_apply_le_dist y).trans_lt hg
    rw [he, dist_comm] at h1
    exact (not_lt.mpr hxy) ((dist_triangle _ (g.val y) _).trans_lt (by linarith))
  have hd (i : ℕ) : Dense (U i) := by
    apply Metric.dense_iff.mpr
    intro f r hr
    obtain ⟨a,ha',had⟩ := Metric.mem_closure_iff.mp f.property (r/2) (by positivity)
    obtain ⟨g,hg,hga,hg'⟩ := h a ha' (1 / ((i:ℝ)+1)) (r/2) (by positivity) (by positivity)
    refine ⟨⟨g,subset_closure hg⟩, ?_, hg'⟩
    change dist g f.val < r
    have hdist := (ContinuousMap.dist_lt_iff (by positivity : 0 < r/2)).mpr hga
    rw [dist_comm] at had
    exact (dist_triangle _ a _).trans_lt (by linarith)
  obtain ⟨f,hf⟩ := (dense_iInter_of_isOpen_nat ho hd).nonempty
  refine ⟨f.val, ?_⟩
  intro x y he
  by_contra hne
  obtain ⟨i,hi⟩ := exists_nat_one_div_lt (dist_pos.mpr hne)
  exact hi.not_ge ((mem_iInter.mp hf i x y he).le)

theorem main : H1 → H2 → OMA.R_wp_borel_conjecture_R1.H2 := by
  intro h1 h2 n hn M N _ _ _ _ hM hN _ _ hm hn' he
  have := hM.compact
  have := hM.t2
  have := hM.secondCountable
  have := hM.connected
  have := hN.compact
  have := hN.t2
  have := hN.secondCountable
  have := hN.connected
  let := TopologicalSpace.metrizableSpaceMetric M
  let := TopologicalSpace.metrizableSpaceMetric N
  let A : Set C(M,N) := {f | ∀ y ∈ range f, ContractibleSpace {x // f x = y}}
  obtain ⟨f,hf⟩ := injective_limit A (h1 n hn M N hM hN hm hn' he) (h2 n hn M N hM hN)
  have hcl : IsClopen (range f) := ⟨(isCompact_range f.continuous).isClosed, open_range n f hf⟩
  have hs : Function.Surjective f := Set.range_eq_univ.mp (hcl.eq_univ (range_nonempty _))
  let e := Equiv.ofBijective f ⟨hf, hs⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e) f.continuous⟩

end OMA.R_wp_borel_conjecture_R1_H2_R1
