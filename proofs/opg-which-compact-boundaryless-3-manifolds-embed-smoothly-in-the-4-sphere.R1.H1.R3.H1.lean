import OMAReductions.R_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere_R1_H1_R3

/-!
# Openness by local parity

Cochains act on ordered lists. All statements of local equality use lists in
one neighbourhood, with no bound on their length. The prism identity allows a
contraction to be used one short time interval at a time.

For a map g without zeros, the k-th cochain uses the first k coordinate
signs of g. Its coboundary vanishes locally wherever one of those coordinates
is nonzero. Thus the final cochain is locally closed throughout the disk.

On the boundary, opposite lists give a sum equal to the coboundary of
the preceding cochain. Contract the sphere inside the disk and add the
two prism formulas for opposite lists. The constant endpoint cancels.
This makes the preceding cochain locally closed on the sphere after adding
a symmetric correction. Repeat on each equator using the upper hemisphere.
The correction cancels at the next step, so on the last pair of points
we would have a locally closed cochain taking value one on the empty list.
Evaluating its coboundary at a singleton yields the contradiction.
-/

namespace LocalParity
open Set Filter Topology Metric
open OMA.S_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere

noncomputable section
abbrev Bit := ZMod 2
abbrev Co (X : Type) := List X → Bit

private lemma twice (a : Bit) : a + a = 0 := by
  rw [← two_mul, show (2 : Bit) = 0 by decide, zero_mul]

variable {X : Type}

/-- Sum over all single deletions, counting positions with multiplicity. -/
def D (F : Co X) : Co X
  | [] => 0
  | x :: l => F l + D (fun r => F (x :: r)) l

def pull (f : X → X) (F : Co X) : Co X := fun l => F (l.map f)

lemma Dadd (F G : Co X) (l : List X) : D (F + G) l = D F l + D G l := by
  induction l generalizing F G with
  | nil => simp [D]
  | cons x l ih =>
    rw [D, D, D]
    rw [show (fun r => (F + G) (x :: r)) =
      (fun r => F (x :: r)) + (fun r => G (x :: r)) from rfl, ih]
    simp only [Pi.add_apply]
    ac_rfl

lemma DD (F : Co X) (l : List X) : D (D F) l = 0 := by
  induction l generalizing F with
  | nil => rfl
  | cons x l ih =>
    rw [D, show (fun r => D F (x :: r)) = F + D (fun r => F (x :: r)) by
      funext r; rw [D]; rfl, Dadd, ih, add_zero, twice]

lemma Dpull (f : X → X) (F : Co X) (l : List X) :
    D (pull f F) l = D F (l.map f) := by
  induction l generalizing F with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, D, D]
    exact congrArg (F (l.map f) + ·) (ih (fun r => F (f x :: r)))

/-- Each summand repeats one vertex, mapped first by f and then by g. -/
def prism (f g : X → X) (F : Co X) : Co X
  | [] => 0
  | x :: l => F (f x :: g x :: l.map g) + prism f g (fun r => F (f x :: r)) l

lemma prism_add (f g : X → X) (F G : Co X) (l : List X) :
    prism f g (F + G) l = prism f g F l + prism f g G l := by
  induction l generalizing F G with
  | nil => simp [prism]
  | cons x l ih =>
    rw [prism, prism, prism, show (fun r => (F + G) (f x :: r)) =
      (fun r => F (f x :: r)) + (fun r => G (f x :: r)) from rfl, ih]
    simp only [Pi.add_apply]
    ac_rfl

lemma prism_identity (f g : X → X) (F : Co X) (l : List X) :
    D (prism f g F) l + prism f g (D F) l = F (l.map f) + F (l.map g) := by
  induction l generalizing F with
  | nil => simp [D, prism, twice]
  | cons x l ih =>
    let A : Co X := fun r => F (f x :: r)
    have he : (fun r => prism f g F (x :: r)) =
        pull g (fun r => A (g x :: r)) + prism f g A := by
      funext r
      rw [prism]
      rfl
    have hd : (fun r => D F (f x :: r)) = F + D A := by
      funext r
      rw [D]
      rfl
    rw [D, he, Dadd, Dpull, prism, hd, prism_add, D, D, List.map_cons, List.map_cons]
    change prism f g F l + (D (fun r => A (g x :: r)) (l.map g) + D (prism f g A) l) +
      (F (g x :: l.map g) + (A (l.map g) + D (fun r => A (g x :: r)) (l.map g)) +
        (prism f g F l + prism f g (D A) l)) = A (l.map f) + F (g x :: l.map g)
    rw [show A (l.map f) = D (prism f g A) l + prism f g (D A) l + A (l.map g) by
      rw [ih, add_assoc, twice, add_zero]]
    ring_nf
    simp [show (2 : Bit) = 0 by decide]


def inside (s : Set X) (l : List X) := ∀ y ∈ l, y ∈ s

lemma icons {s : Set X} {x : X} {l : List X} :
    inside s (x :: l) ↔ x ∈ s ∧ inside s l := by simp [inside]

lemma imap {s : Set X} {l : List X} {f : X → X} (h : ∀ y ∈ l, f y ∈ s) :
    inside s (l.map f) := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  exact h y hy

lemma prism_zero (f g : X → X) (F : Co X) {s : Set X}
    (hz : ∀ l, inside s l → F l = 0) (l : List X)
    (hf : ∀ y ∈ l, f y ∈ s) (hg : ∀ y ∈ l, g y ∈ s) : prism f g F l = 0 := by
  induction l generalizing F with
  | nil => rfl
  | cons x l ih =>
    have hx := hf x (by simp)
    have hg' : ∀ y ∈ l, g y ∈ s := fun y hy => hg y (List.mem_cons_of_mem _ hy)
    rw [prism, hz _ (icons.mpr ⟨hx, icons.mpr ⟨hg x (by simp), imap hg'⟩⟩),
      ih _ (fun r hr => hz _ (icons.mpr ⟨hx, hr⟩))
        (fun y hy => hf y (List.mem_cons_of_mem _ hy)) hg', add_zero]

lemma Dlocal {s : Set X} (F G : Co X) (h : ∀ l, inside s l → F l = G l)
    (l : List X) (hl : inside s l) : D F l = D G l := by
  induction l generalizing F G with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨hx, ht⟩ := icons.mp hl
    rw [D, D, h _ ht, ih _ (fun r => G (x :: r)) (fun r hr =>
      h _ (icons.mpr ⟨hx, hr⟩)) ht]

lemma Dzero (l : List X) : D (0 : Co X) l = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [D]; exact (zero_add _).trans ih

variable [MetricSpace X]

def nearList (S : Set X) (x : X) (p : List X → Prop) : Prop :=
  ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ l, inside (U ∩ S) l → p l

lemma nearList.combine {S : Set X} {x : X} {p q r : List X → Prop}
    (hp : nearList S x p) (hq : nearList S x q)
    (h : ∀ l, p l → q l → r l) : nearList S x r := by
  obtain ⟨U, hu, hx, a⟩ := hp
  obtain ⟨V, hv, hy, b⟩ := hq
  exact ⟨U ∩ V, hu.inter hv, ⟨hx, hy⟩, fun l hl => h l
    (a l fun y m => ⟨(hl y m).1.1, (hl y m).2⟩)
    (b l fun y m => ⟨(hl y m).1.2, (hl y m).2⟩)⟩

def closedAt (S : Set X) (x : X) (F : Co X) :=
  nearList S x (fun l => D F l = 0)

lemma deformation (S T : Set X) (hs : IsCompact S) (F : Co X)
    (H : ℝ → X → X) (hc : Continuous (Function.uncurry H))
    (hm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ S, H t x ∈ T ∧ closedAt T (H t x) F) :
    ∃ P : Co X, ∀ x ∈ S, nearList S x (fun l =>
      D P l = F (l.map (H 0)) + F (l.map (H 1))) := by
  let I := Icc (0 : ℝ) 1
  let W := {U : Set X // IsOpen U ∧ ∀ l, inside (U ∩ T) l → D F l = 0}
  let C (u : W) := Function.uncurry H ⁻¹' u.val
  have cov : I ×ˢ S ⊆ ⋃ u, C u := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    obtain ⟨U,ho,hu,hz⟩ := (hm t ht x hx).2
    exact mem_iUnion.mpr ⟨⟨U,ho,hz⟩, hu⟩
  obtain ⟨δ, hd, hδ⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc.prod hs)
    (fun u : W => (u.property.1.preimage hc : IsOpen (C u))) cov
  let R (a b : ℝ) := ∃ P : Co X, ∀ x ∈ S, nearList S x (fun l =>
    D P l = F (l.map (H a)) + F (l.map (H b)))
  change R 0 1
  apply isPreconnected_Icc.induction₂ R _ _ _ (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one)
  · intro a ha
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hd)]
      with b hb hb'
    refine ⟨prism (H a) (H b) F, fun x hx => ?_⟩
    obtain ⟨u, hu⟩ := hδ (a,x) ⟨ha,hx⟩
    refine ⟨ball x δ, isOpen_ball, mem_ball_self hd, fun l hl => ?_⟩
    have hp := prism_identity (H a) (H b) F l
    rw [prism_zero _ _ _ u.property.2 l, add_zero] at hp
    · exact hp
    · exact fun y hy => ⟨hu (show (a,y) ∈ ball (a,x) δ by
        rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_self]
        exact ⟨hd,(hl y hy).1⟩), (hm a ha y (hl y hy).2).1⟩
    · exact fun y hy => ⟨hu (show (b,y) ∈ ball (a,x) δ by
        rw [mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨hb',(hl y hy).1⟩), (hm b hb y (hl y hy).2).1⟩
  · rintro a b c _ _ _ ⟨P,hp⟩ ⟨Q,hq⟩
    refine ⟨P + Q, fun x hx => (hp x hx).combine (hq x hx) ?_⟩
    intro l h₁ h₂
    rw [Dadd, h₁, h₂, add_assoc, ← add_assoc (F (l.map (H b))), twice, zero_add]
  · rintro a b _ _ ⟨P,hp⟩
    exact ⟨P, fun x hx => by simpa only [add_comm] using hp x hx⟩

open scoped Classical

def cut (p : X → Prop) (F : Co X) : Co X
  | [] => 0
  | x :: l => if p x then D F (x :: l) else 0

def tower (p : ℕ → X → Prop) : ℕ → Co X
  | 0 => fun _ => 1
  | k + 1 => cut (p k) (tower p k)

omit [MetricSpace X] in
lemma tower_pair (p : ℕ → X → Prop) (S : Set X) (a : X → X)
    (hp : ∀ i, ∀ x ∈ S, p i (a x) ↔ ¬ p i x) (k : ℕ) (l : List X) (hl : inside S l) :
    tower p (k+1) l + tower p (k+1) (l.map a) = D (tower p k) l := by
  induction k generalizing l with
  | zero =>
    cases l with
    | nil => simp [tower, cut, D]
    | cons x l =>
      have he := Dpull a (tower p 0) (x :: l)
      have h : pull a (tower p 0) = tower p 0 := rfl
      rw [h, List.map_cons] at he
      rw [List.map_cons, tower.eq_2, cut, cut, ← he, hp 0 x (icons.mp hl).1]
      by_cases h0 : p 0 x <;> simp [h0]
  | succ k ih =>
    have he : D (tower p (k+1)) (l.map a) = D (tower p (k+1)) l := by
      have e := Dlocal (tower p (k+1) + pull a (tower p (k+1))) (D (tower p k))
        (fun r hr => ih r hr) l hl
      rw [Dadd, Dpull, DD] at e
      exact add_left_cancel (e.trans (twice _).symm)
    cases l with
    | nil => simp only [List.map_nil, tower, cut, D, add_zero]
    | cons x l =>
      rw [List.map_cons] at he
      rw [List.map_cons, tower, cut, cut, he, hp _ x (icons.mp hl).1]
      by_cases h : p (k+1) x <;> simp only [h, not_true_eq_false, not_false_eq_true, if_true,
        if_false, add_zero, zero_add]

lemma cut_closed {T : Set X} {x : X} {p : X → Prop} {F : Co X}
    (h : closedAt T x F ∨ nearList T x (fun l => ∀ y ∈ l, p y) ∨
      nearList T x (fun l => ∀ y ∈ l, ¬ p y)) : closedAt T x (cut p F) := by
  rcases h with ⟨U,hu,hx,h⟩ | ⟨U,hu,hx,h⟩ | ⟨U,hu,hx,h⟩
  · refine ⟨U,hu,hx,fun l hl => (Dlocal _ 0 ?_ l hl).trans (Dzero _)⟩
    rintro (_ | ⟨y,r⟩) hr
    · rfl
    · simp [cut, h _ hr]
  · refine ⟨U,hu,hx,fun l hl => (Dlocal _ (D F) ?_ l hl).trans (DD _ _)⟩
    rintro (_ | ⟨y,r⟩) hr
    · rfl
    · simp [cut, h _ hr y (by simp)]
  · refine ⟨U,hu,hx,fun l hl => (Dlocal _ 0 ?_ l hl).trans (Dzero _)⟩
    rintro (_ | ⟨y,r⟩) hr
    · rfl
    · simp [cut, h _ hr y (by simp)]

variable {n : ℕ}

def sphereAt (n k : ℕ) : Set (Euclidean n) :=
  {x | ‖x‖ = 1 ∧ ∀ i : Fin n, k ≤ i.val → x i = 0}

def disk (n : ℕ) := closedBall (0 : Euclidean n) 1

lemma onDisk {x : Euclidean n} : x ∈ disk n ↔ ‖x‖ ≤ 1 := by
  simp [disk]

lemma sphere_disk (k : ℕ) : sphereAt n k ⊆ disk n :=
  fun _ h => onDisk.mpr h.1.le

lemma sphere_neg (k : ℕ) : MapsTo Neg.neg (sphereAt n k) (sphereAt n k) := by
  intro x hx
  exact ⟨by rw [norm_neg, hx.1], fun i hi => by simp [hx.2 i hi]⟩

lemma compactSphere (k : ℕ) : IsCompact (sphereAt n k) := by
  have he : sphereAt n k = sphere (0 : Euclidean n) 1 ∩
      ⋂ i : Fin n, ⋂ (_ : k ≤ i.val), {x : Euclidean n | x i = 0} := by
    ext x
    simp [sphereAt]
  rw [he]
  exact (isCompact_sphere _ _).inter_right (isClosed_iInter fun i =>
    isClosed_iInter fun _ => isClosed_eq (PiLp.continuous_apply _ _ _) continuous_const)

/-- The tie breaker depends only on the support, so opposite points use the same index. -/
def pick (s : Set (Fin n)) (h : s.Nonempty) : Fin n := h.choose

def positive (i : ℕ) (v : Euclidean n) : Prop :=
  let z := if h : i < n then v ⟨i,h⟩ else 0
  0 < z ∨ (z = 0 ∧ ∃ h : {j | v j ≠ 0}.Nonempty, 0 < v (pick _ h))

lemma sign_flip (i : ℕ) (v : Euclidean n) (hv : v ≠ 0) :
    positive i (-v) ↔ ¬ positive i v := by
  have hs : {j | v j ≠ 0}.Nonempty := by
    by_contra h
    apply hv
    ext j
    exact by_contra fun hj => h ⟨j,hj⟩
  have hn : v (pick _ hs) ≠ 0 := hs.choose_spec
  unfold positive
  simp only [PiLp.neg_apply, neg_ne_zero]
  have hp (q : Fin n → Prop) :
      (∃ h : {j | v j ≠ 0}.Nonempty, q (pick _ h)) ↔ q (pick _ hs) :=
    ⟨fun ⟨_,h⟩ => h, fun h => ⟨hs,h⟩⟩
  rw [hp (fun j => 0 < -v j), hp (fun j => 0 < v j)]
  have aux (a b : ℝ) (hb : b ≠ 0) :
      (0 < -a ∨ -a = 0 ∧ 0 < -b) ↔ ¬ (0 < a ∨ a = 0 ∧ 0 < b) := by
    grind
  by_cases hi : i < n
  · simp only [dif_pos hi]
    exact aux _ _ hn
  · simp only [dif_neg hi]
    simpa only [neg_zero] using aux 0 _ hn

lemma near_forall {S : Set X} {x : X} {p : X → Prop} (h : ∀ᶠ y in 𝓝[S] x, p y) :
    nearList S x (fun l => ∀ y ∈ l, p y) := by
  obtain ⟨U,hu,hU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp h
  obtain ⟨V,hv,ho,hx⟩ := _root_.mem_nhds_iff.mp hu
  exact ⟨V,ho,hx,fun _ hl y hy => hU ⟨hv (hl y hy).1,(hl y hy).2⟩⟩

lemma tower_closed (g : Euclidean n → Euclidean n) (hg : ContinuousOn g (disk n))
    (x : Euclidean n) (hx : x ∈ disk n) (k : ℕ) (i : Fin n) (hi : i.val < k)
    (hn : g x i ≠ 0) : closedAt (disk n) x (tower (fun j y => positive j (g y)) k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [tower]
    apply cut_closed
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · exact Or.inl (ih h)
    have hc : ContinuousWithinAt (fun y => g y i) (disk n) x :=
      (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).continuousAt.comp_continuousWithinAt (hg x hx)
    right
    rcases hn.lt_or_gt with h | h
    · right
      apply near_forall
      filter_upwards [hc.eventually (gt_mem_nhds h)] with y hy
      change g y i < 0 at hy
      simp [positive, i.isLt, hy.ne, hy.not_gt]
    · left
      apply near_forall
      filter_upwards [hc.eventually (lt_mem_nhds h)] with y hy
      change 0 < g y i at hy
      simp [positive, i.isLt, hy]

def paired (P : Co (Euclidean n)) := P + pull Neg.neg P

lemma pair_sum (P : Co (Euclidean n)) (l : List (Euclidean n)) :
    paired P l + paired P (l.map Neg.neg) = 0 := by
  have e : Neg.neg ∘ Neg.neg = (id : Euclidean n → Euclidean n) := by
    funext x; simp
  simp only [paired, Pi.add_apply, pull, List.map_map, e, List.map_id]
  rw [add_comm (P (l.map Neg.neg)) (P l), twice]

/-- Pass local closedness down one dimension, allowing a symmetric correction. -/
lemma descend (k : ℕ) (p : ℕ → Euclidean n → Prop)
    (hp : ∀ i, ∀ x ∈ sphereAt n (k+1), p i (-x) ↔ ¬ p i x)
    (T : Set (Euclidean n)) (P : Co (Euclidean n))
    (hc : ∀ x ∈ T, closedAt T x (tower p (k+1) + paired P))
    (H : ℝ → Euclidean n → Euclidean n) (hH : Continuous (Function.uncurry H))
    (hm : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (H t) (sphereAt n (k+1)) T)
    (h₀ : ∀ x, H 0 (-x) = H 0 x) (h₁ : H 1 = id) :
    ∃ Q : Co (Euclidean n), ∀ x ∈ sphereAt n (k+1),
      closedAt (sphereAt n (k+1)) x (tower p k + paired Q) := by
  let S := sphereAt n (k+1)
  let F := tower p (k+1) + paired P
  obtain ⟨Q,hq⟩ := deformation S T (compactSphere _) F H hH
    (fun t ht _ hx => ⟨hm t ht hx,hc _ (hm t ht hx)⟩)
  refine ⟨Q, fun x hx => ?_⟩
  obtain ⟨U,hu,hxU,hu'⟩ := hq x hx
  obtain ⟨V,hv,hxV,hv'⟩ := hq (-x) (sphere_neg _ hx)
  refine ⟨U ∩ Neg.neg ⁻¹' V, hu.inter (hv.preimage continuous_neg), ⟨hxU,hxV⟩,
    fun l hl => ?_⟩
  have hlS : inside S l := fun y hy => (hl y hy).2
  have ha := hu' l (fun y hy => ⟨(hl y hy).1.1, hlS y hy⟩)
  have hb := hv' (l.map Neg.neg) (imap fun y hy => ⟨(hl y hy).1.2, sphere_neg _ (hlS y hy)⟩)
  rw [h₁, List.map_id] at ha hb
  have e : (l.map Neg.neg).map (H 0) = l.map (H 0) := by
    rw [List.map_map, show H 0 ∘ Neg.neg = H 0 from funext h₀]
  rw [e] at hb
  have hsum : F l + F (l.map Neg.neg) = D (tower p k) l := by
    simp only [F, Pi.add_apply]
    rw [add_add_add_comm, pair_sum, add_zero]
    exact tower_pair p S Neg.neg hp k l hlS
  change D (tower p k + (Q + pull Neg.neg Q)) l = 0
  rw [Dadd, Dadd, Dpull, ha, hb, add_add_add_comm (F (l.map (H 0))), twice, zero_add,
    hsum, twice]

lemma sphere_step (k : ℕ) (hk : k < n) :
    ∃ H : ℝ → Euclidean n → Euclidean n, Continuous (Function.uncurry H) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, MapsTo (H t) (sphereAt n k) (sphereAt n (k+1))) ∧
      (∀ x, H 0 (-x) = H 0 x) ∧ H 1 = id := by
  let i : Fin n := ⟨k,hk⟩
  let e : Euclidean n := EuclideanSpace.single i 1
  let H (t : ℝ) (x : Euclidean n) := t • x + Real.sqrt (1 - t^2) • e
  refine ⟨H, by unfold H Function.uncurry; fun_prop, ?_, by simp [H], by ext; simp [H]⟩
  intro t ht x hx
  have he : ‖e‖ = 1 := by simp [e]
  have hxe : inner ℝ x e = 0 := by
    simp [e, EuclideanSpace.inner_single_right, hx.2 i le_rfl]
  constructor
  · have ht2 : 0 ≤ 1 - t^2 := by nlinarith [ht.1,ht.2]
    have h : ‖H t x‖ ^ 2 = 1 := by
      unfold H
      rw [norm_add_sq_real, real_inner_smul_left,
        real_inner_smul_right, hxe, norm_smul, norm_smul, hx.1, he,
        Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs,
        Real.sq_sqrt ht2]
      ring
    nlinarith [norm_nonneg (H t x)]
  · intro j hj
    have hji : j ≠ i := by intro h; subst j; exact (Nat.not_succ_le_self k) hj
    simp [H, e, hji, hx.2 j (by omega)]

lemma obstruction (p : ℕ → Euclidean n → Prop)
    (hp : ∀ i x, ‖x‖ = 1 → (p i (-x) ↔ ¬ p i x))
    (k : ℕ) (hk : k < n) (P : Co (Euclidean n))
    (hc : ∀ x ∈ sphereAt n (k+1),
      closedAt (sphereAt n (k+1)) x (tower p k + paired P)) : False := by
  induction k generalizing P with
  | zero =>
    let i : Fin n := ⟨0,hk⟩
    let e : Euclidean n := EuclideanSpace.single i 1
    have he : e ∈ sphereAt n 1 := by
      refine ⟨by simp [e], fun j hj => ?_⟩
      have hji : j ≠ i := by intro h; subst j; exact (Nat.not_succ_le_self 0) hj
      simp [e, hji]
    obtain ⟨U,_,hu,hz⟩ := hc e he
    have h := hz [e] (by simp [inside,hu,he])
    simp [D, tower, paired, pull, twice] at h
  | succ k ih =>
    obtain ⟨H,hh,hm,h₀,h₁⟩ := sphere_step (k+1) hk
    obtain ⟨Q,hq⟩ := descend k p (fun i x hx => hp i x hx.1) _ P hc H hh hm h₀ h₁
    exact ih (by omega) Q hq

theorem boundary_zero (g : Euclidean n → Euclidean n) (hg : ContinuousOn g (disk n))
    (ho : ∀ x, ‖x‖ = 1 → g (-x) = -g x) : ∃ x ∈ disk n, g x = 0 := by
  by_contra! hn
  let p (j : ℕ) (y : Euclidean n) := positive j (g y)
  have hp (i : ℕ) (x : Euclidean n) (hx : ‖x‖ = 1) : p i (-x) ↔ ¬ p i x := by
    unfold p
    rw [ho _ hx]
    exact sign_flip _ _ (hn x (onDisk.mpr hx.le))
  have hc (x : Euclidean n) (hx : x ∈ disk n) : closedAt (disk n) x (tower p n) := by
    have : ∃ i : Fin n, g x i ≠ 0 := by
      by_contra! h
      exact hn x hx (PiLp.ext h)
    obtain ⟨i,hi⟩ := this
    exact tower_closed g hg x hx n i i.isLt hi
  cases n with
  | zero =>
    exact hn 0 (by simp [onDisk]) (PiLp.ext fun i => Fin.elim0 i)
  | succ k =>
    let H (t : ℝ) (x : Euclidean (k+1)) := t • x
    have hm : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (H t) (sphereAt (k+1) (k+1)) (disk (k+1)) := by
      intro t ht x hx
      rw [onDisk]
      simpa [H, norm_smul, hx.1, abs_of_nonneg ht.1] using ht.2
    have hP : paired (0 : Co (Euclidean (k+1))) = 0 := by ext; simp [paired,pull]
    obtain ⟨Q,hq⟩ := descend k p (fun i x hx => hp i x hx.1) (disk (k+1)) 0
      (by rw [hP, add_zero]; exact hc) H (by unfold H Function.uncurry; fun_prop)
      hm (by simp [H]) (by ext; simp [H])
    exact obstruction p hp k (by omega) Q hq

/-- For an injection on the unit ball, move the second point of a chord
from the centre to the opposite endpoint. Above radius one half, compactness
keeps the image chord uniformly away from zero. -/
lemma open_centre (f : Euclidean n → Euclidean n) (hf : ContinuousOn f (disk n))
    (hi : InjOn f (disk n)) : f '' disk n ∈ 𝓝 (f 0) := by
  let a (x : Euclidean n) := max 0 (2 * ‖x‖ - 1)
  let b (x : Euclidean n) := -(a x • x)
  have ha (x) (hx : x ∈ disk n) : a x ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (by linarith [onDisk.mp hx])⟩
  have hb : MapsTo b (disk n) (disk n) := by
    intro x hx
    unfold b
    rw [onDisk, norm_neg, norm_smul, Real.norm_of_nonneg (ha x hx).1]
    exact mul_le_one₀ (ha x hx).2 (norm_nonneg _) (onDisk.mp hx)
  have hbc : Continuous b := by unfold b a; fun_prop
  let d (x : Euclidean n) := f x - f (b x)
  have hd : ContinuousOn d (disk n) := hf.sub (hf.comp hbc.continuousOn hb)
  let w (x : Euclidean n) := ‖d x‖ + max 0 (1 / 2 - ‖x‖)
  have hw : ContinuousOn w (disk n) :=
    hd.norm.add (show ContinuousOn (fun x : Euclidean n => max 0 (1/2 - ‖x‖)) (disk n) by fun_prop)
  obtain ⟨z,hz,hmin⟩ := (isCompact_closedBall (0 : Euclidean n) 1).exists_isMinOn
    ⟨0, by simp⟩ hw
  have hpos : 0 < w z := by
    by_cases h : d z = 0
    · have he : z = b z := hi hz (hb hz) (sub_eq_zero.mp h)
      have hzero : (1 + a z) • z = 0 := by
        rw [add_smul, one_smul]
        exact add_eq_zero_iff_eq_neg.mpr he
      have hzz : z = 0 := (smul_eq_zero.mp hzero).resolve_left (by linarith [(ha z hz).1])
      unfold w
      rw [hzz]
      simp
      positivity
    · exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr h) (le_max_left _ _)
  refine Metric.mem_nhds_iff.mpr ⟨w z,hpos,?_⟩
  intro y hy
  let g (x : Euclidean n) := d x - (1 - a x) • (y - f 0)
  have hg : ContinuousOn g (disk n) :=
    hd.sub (Continuous.continuousOn (by unfold a; fun_prop :
      Continuous (fun x => (1 - a x) • (y - f 0))))
  have ho (x : Euclidean n) (hx : ‖x‖ = 1) : g (-x) = -g x := by
    have h : a x = 1 := by norm_num [a, hx]
    have h' : a (-x) = 1 := by simpa only [a,norm_neg] using h
    simp [g, d, b, h, h', neg_sub]
  obtain ⟨x,hx,he⟩ := boundary_zero g hg ho
  have he' : d x = (1 - a x) • (y - f 0) := sub_eq_zero.mp he
  have hsmall : ‖x‖ < 1 / 2 := by
    by_contra! h
    have hm : w z ≤ w x := hmin hx
    unfold w at hm
    rw [max_eq_left (by linarith : 1 / 2 - ‖x‖ ≤ 0), add_zero, he', norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr (ha x hx).2)] at hm
    rw [mem_ball, dist_eq_norm] at hy
    change ‖d z‖ + max 0 (1 / 2 - ‖z‖) > ‖y - f 0‖ at hy
    nlinarith [mul_nonneg (ha x hx).1 (norm_nonneg (y - f 0))]
  have hax : a x = 0 := max_eq_left (by linarith)
  refine ⟨x,hx,?_⟩
  simpa [d, b, hax] using he'

end
end LocalParity

open LocalParity Set Metric
open OMA.S_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere

theorem OMA.solution : OMA.R_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere_R1_H1_R3.H1 := by
  intro n U f hU hf hi
  apply Metric.isOpen_iff.mpr
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨r,hr,hu⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds ha)
  let e (x : Euclidean n) := a + r • x
  have he : MapsTo e (disk n) U := by
    intro x hx
    apply hu
    unfold e
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le (onDisk.mp hx)
  have hinj : InjOn (f ∘ e) (disk n) := by
    intro x hx y hy h
    have eq : a + r • x = a + r • y := hi (he hx) (he hy) h
    have hzero : r • (x - y) = 0 := by
      rw [smul_sub, sub_eq_zero]
      exact add_left_cancel eq
    exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_left hr.ne')
  have h := open_centre (f ∘ e) (hf.comp (by unfold e; fun_prop) he) hinj
  rw [Function.comp_apply, show e 0 = a by simp [e]] at h
  exact Metric.mem_nhds_iff.mp (Filter.mem_of_superset h (by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨e x,he hx,rfl⟩))


