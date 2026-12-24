import OMAReductions.R_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere_R1_H1_R1
import Mathlib

-- Step opg-which-compact-boundaryless-3-manifolds-embed-smoothly-in-the-4-sphere.R1.H1.R1.H2: hypothesis H2 of reduction opg-which-compact-boundaryless-3-manifolds-embed-smoothly-in-the-4-sphere.R1.H1.R1
-- Credit: @para1lel
-- H2 := ∀ code : TriangulationCode, IsClosedThreeManifoldCode code → SmoothlyOrientable (Realization code) → EvenCycleFree code


namespace DegHelper

open Set Filter Topology Metric

abbrev E := EuclideanSpace ℝ (Fin 3)
def S2 : Set E := {x | ‖x‖ = 1}

section Cochains

abbrev Co (X : Type) := List X → ℤ

variable {X Y Z : Type}

def D (F : Co X) : Co X
  | [] => 0
  | x :: l => F l - D (fun r => F (x :: r)) l

def pull (f : X → Y) (F : Co Y) : Co X := fun l => F (l.map f)

lemma Dzero (l : List X) : D (0 : Co X) l = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [D]
    change 0 - D (0 : Co X) l = 0
    rw [ih, sub_zero]

lemma Dadd (F G : Co X) (l : List X) : D (F + G) l = D F l + D G l := by
  induction l generalizing F G with
  | nil => simp [D]
  | cons x l ih =>
    rw [D, D, D]
    have h := ih (fun r => F (x :: r)) (fun r => G (x :: r))
    change F l + G l - D ((fun r => F (x :: r)) + (fun r => G (x :: r))) l =
      (F l - D (fun r => F (x :: r)) l) + (G l - D (fun r => G (x :: r)) l)
    rw [h]
    ring

lemma Dneg (F : Co X) (l : List X) : D (-F) l = -D F l := by
  induction l generalizing F with
  | nil => simp [D]
  | cons x l ih =>
    rw [D, D]
    have h := ih (fun r => F (x :: r))
    change -F l - D (-(fun r => F (x :: r))) l = -(F l - D (fun r => F (x :: r)) l)
    rw [h]
    ring

lemma Dsub (F G : Co X) (l : List X) : D (F - G) l = D F l - D G l := by
  rw [sub_eq_add_neg, Dadd, Dneg, sub_eq_add_neg]

lemma Dsmul (c : ℤ) (F : Co X) (l : List X) : D (c • F) l = c * D F l := by
  induction l generalizing F with
  | nil => simp [D]
  | cons x l ih =>
    rw [D, D]
    have h := ih (fun r => F (x :: r))
    change c * F l - D (c • (fun r => F (x :: r))) l = c * (F l - D (fun r => F (x :: r)) l)
    rw [h]
    ring

lemma DD (F : Co X) (l : List X) : D (D F) l = 0 := by
  induction l generalizing F with
  | nil => rfl
  | cons x l ih =>
    rw [D, show (fun r => D F (x :: r)) = F - D (fun r => F (x :: r)) by
      funext r; rw [D]; rfl, Dsub, ih, sub_zero, sub_self]

lemma Dpull (f : X → Y) (F : Co Y) (l : List X) :
    D (pull f F) l = D F (l.map f) := by
  induction l generalizing F with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, D, D]
    exact congrArg (F (l.map f) - ·) (ih (fun r => F (f x :: r)))

lemma pull_add (f : X → Y) (F G : Co Y) : pull f (F + G) = pull f F + pull f G := rfl

lemma pull_sub (f : X → Y) (F G : Co Y) : pull f (F - G) = pull f F - pull f G := rfl

lemma pull_neg (f : X → Y) (F : Co Y) : pull f (-F) = -pull f F := rfl

lemma pull_zero (f : X → Y) : pull f (0 : Co Y) = 0 := rfl

lemma pull_comp (f : X → Y) (g : Y → Z) (F : Co Z) :
    pull f (pull g F) = pull (g ∘ f) F := by
  funext l
  simp [pull, List.map_map]

def prism (f g : X → Y) (F : Co Y) : Co X
  | [] => 0
  | x :: l => F (f x :: g x :: l.map g) - prism f g (fun r => F (f x :: r)) l

lemma prism_add (f g : X → Y) (F G : Co Y) (l : List X) :
    prism f g (F + G) l = prism f g F l + prism f g G l := by
  induction l generalizing F G with
  | nil => simp [prism]
  | cons x l ih =>
    rw [prism, prism, prism]
    have h := ih (fun r => F (f x :: r)) (fun r => G (f x :: r))
    change F (f x :: g x :: l.map g) + G (f x :: g x :: l.map g) -
      prism f g ((fun r => F (f x :: r)) + (fun r => G (f x :: r))) l =
      (F (f x :: g x :: l.map g) - prism f g (fun r => F (f x :: r)) l) +
      (G (f x :: g x :: l.map g) - prism f g (fun r => G (f x :: r)) l)
    rw [h]
    ring

lemma prism_neg (f g : X → Y) (F : Co Y) (l : List X) :
    prism f g (-F) l = -prism f g F l := by
  induction l generalizing F with
  | nil => simp [prism]
  | cons x l ih =>
    rw [prism, prism]
    have h := ih (fun r => F (f x :: r))
    change -F (f x :: g x :: l.map g) - prism f g (-(fun r => F (f x :: r))) l =
      -(F (f x :: g x :: l.map g) - prism f g (fun r => F (f x :: r)) l)
    rw [h]
    ring

lemma prism_sub (f g : X → Y) (F G : Co Y) (l : List X) :
    prism f g (F - G) l = prism f g F l - prism f g G l := by
  rw [sub_eq_add_neg, prism_add, prism_neg, sub_eq_add_neg]

lemma prism_identity (f g : X → Y) (F : Co Y) (l : List X) :
    D (prism f g F) l + prism f g (D F) l = F (l.map g) - F (l.map f) := by
  induction l generalizing F with
  | nil => simp [D, prism]
  | cons x l ih =>
    let A : Co Y := fun r => F (f x :: r)
    have he : (fun r => prism f g F (x :: r)) =
        pull g (fun r => A (g x :: r)) - prism f g A := by
      funext r
      rw [prism]
      rfl
    have hd : (fun r => D F (f x :: r)) = F - D A := by
      funext r
      rw [D]
      rfl
    rw [D, he, Dsub, Dpull, prism, hd, prism_sub, D, D, List.map_cons, List.map_cons]
    have hih := ih A
    change prism f g F l - (D (fun r => A (g x :: r)) (l.map g) - D (prism f g A) l) +
      (F (g x :: l.map g) - (A (l.map g) - D (fun r => A (g x :: r)) (l.map g)) -
        (prism f g F l - prism f g (D A) l)) = F (g x :: l.map g) - A (l.map f)
    linarith

def inside (s : Set X) (l : List X) : Prop := ∀ y ∈ l, y ∈ s

lemma icons {s : Set X} {x : X} {l : List X} :
    inside s (x :: l) ↔ x ∈ s ∧ inside s l := by simp [inside]

lemma imap {s : Set Y} {l : List X} {f : X → Y} (h : ∀ y ∈ l, f y ∈ s) :
    inside s (l.map f) := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  exact h y hy

lemma prism_zero (f g : X → Y) (F : Co Y) {s : Set Y}
    (hz : ∀ l, inside s l → F l = 0) (l : List X)
    (hf : ∀ y ∈ l, f y ∈ s) (hg : ∀ y ∈ l, g y ∈ s) : prism f g F l = 0 := by
  induction l generalizing F with
  | nil => rfl
  | cons x l ih =>
    have hx := hf x (by simp)
    have hg' : ∀ y ∈ l, g y ∈ s := fun y hy => hg y (List.mem_cons_of_mem _ hy)
    rw [prism, hz _ (icons.mpr ⟨hx, icons.mpr ⟨hg x (by simp), imap hg'⟩⟩),
      ih _ (fun r hr => hz _ (icons.mpr ⟨hx, hr⟩))
        (fun y hy => hf y (List.mem_cons_of_mem _ hy)) hg', sub_zero]

lemma Dlocal {s : Set X} (F G : Co X) (h : ∀ l, inside s l → F l = G l)
    (l : List X) (hl : inside s l) : D F l = D G l := by
  induction l generalizing F G with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨hx, ht⟩ := icons.mp hl
    rw [D, D, h _ ht, ih _ (fun r => G (x :: r)) (fun r hr =>
      h _ (icons.mpr ⟨hx, hr⟩)) ht]

def IsDeg (d : ℕ) (F : Co X) : Prop := ∀ l, l.length ≠ d → F l = 0

lemma IsDeg.zero (d : ℕ) : IsDeg d (0 : Co X) := fun _ _ => rfl

lemma IsDeg.add {d : ℕ} {F G : Co X} (hF : IsDeg d F) (hG : IsDeg d G) :
    IsDeg d (F + G) := fun l hl => by simp [hF l hl, hG l hl]

lemma IsDeg.neg {d : ℕ} {F : Co X} (hF : IsDeg d F) :
    IsDeg d (-F) := fun l hl => by simp [hF l hl]

lemma IsDeg.sub {d : ℕ} {F G : Co X} (hF : IsDeg d F) (hG : IsDeg d G) :
    IsDeg d (F - G) := fun l hl => by simp [hF l hl, hG l hl]

lemma IsDeg.pull {d : ℕ} {F : Co Y} (f : X → Y) (hF : IsDeg d F) :
    IsDeg d (pull f F) := fun l hl => hF (l.map f) (by simpa using hl)

lemma D_eq_zero_of_length (F : Co X) (l : List X)
    (hF : ∀ r, r.length + 1 = l.length → F r = 0) : D F l = 0 := by
  induction l generalizing F with
  | nil => rfl
  | cons x l ih =>
    rw [D, hF l rfl, ih (fun r => F (x :: r)) (fun r hr => hF (x :: r) (by simpa using hr)),
      sub_zero]

lemma IsDeg.D {d : ℕ} {F : Co X} (hF : IsDeg d F) : IsDeg (d + 1) (D F) := by
  intro l hl
  exact D_eq_zero_of_length F l fun r hr => hF r (by omega)

lemma prism_eq_zero_of_length (f g : X → Y) (F : Co Y) (l : List X)
    (hF : ∀ r, r.length = l.length + 1 → F r = 0) : prism f g F l = 0 := by
  induction l generalizing F with
  | nil => rfl
  | cons x l ih =>
    rw [prism, hF (f x :: g x :: l.map g) (by simp),
      ih (fun r => F (f x :: r)) (fun r hr => hF (f x :: r) (by simp; omega)), sub_zero]

lemma IsDeg.prism {d : ℕ} {F : Co Y} (f g : X → Y) (hF : IsDeg (d + 1) F) :
    IsDeg d (prism f g F) := by
  intro l hl
  exact prism_eq_zero_of_length f g F l fun r hr => hF r (by omega)

def const2 (c : ℤ) : Co X := fun l => if l.length = 2 then c else 0

lemma IsDeg.const2 (c : ℤ) : IsDeg 2 (const2 c : Co X) := by
  intro l hl
  simp [DegHelper.const2, hl]

lemma D_const2 (c : ℤ) (l : List X) :
    D (const2 c) l = if l.length = 3 then c else 0 := by
  rcases l with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, r⟩⟩⟩⟩
  · simp [D]
  · simp [D, const2]
  · simp [D, const2]
  · simp [D, const2]
  · have hdeg := (IsDeg.const2 (X := X) c).D
    have hlen : (x0 :: x1 :: x2 :: x3 :: r).length ≠ 3 := by simp
    rw [hdeg _ hlen, if_neg hlen]

lemma list_map_congr_inside {S : Set X} {f g : X → Y} {l : List X}
    (hl : inside S l) (hfg : ∀ x ∈ S, f x = g x) : l.map f = l.map g :=
  List.map_congr_left fun x hx => hfg x (hl x hx)

end Cochains

section LocalCochains

variable {X Y : Type} [MetricSpace X] [MetricSpace Y]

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

lemma nearList.mono {S S' : Set X} {x : X} {p : List X → Prop}
    (hsub : S' ⊆ S) (hp : nearList S x p) : nearList S' x p := by
  obtain ⟨U, hu, hx, a⟩ := hp
  exact ⟨U, hu, hx, fun l hl => a l fun y m => ⟨(hl y m).1, hsub (hl y m).2⟩⟩

lemma nearList.of_forall {S : Set X} {x : X} {p : List X → Prop}
    (h : ∀ l, inside S l → p l) : nearList S x p :=
  ⟨univ, isOpen_univ, trivial, fun l hl => h l fun y m => (hl y m).2⟩

lemma nearList.pull {S : Set X} {T : Set Y} {f : X → Y} {x : X} {p : List Y → Prop}
    (hf : ContinuousWithinAt f S x) (hm : MapsTo f S T) (hp : nearList T (f x) p) :
    nearList S x (fun l => p (l.map f)) := by
  obtain ⟨V, hv, hfx, hV⟩ := hp
  have hmem : f ⁻¹' V ∈ 𝓝[S] x := hf (hv.mem_nhds hfx)
  obtain ⟨W, hW, hWS⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hmem
  obtain ⟨U, hUW, hUo, hxU⟩ := _root_.mem_nhds_iff.mp hW
  refine ⟨U, hUo, hxU, fun l hl => hV (l.map f) (imap fun y hy => ?_)⟩
  exact ⟨hWS ⟨hUW (hl y hy).1, (hl y hy).2⟩, hm (hl y hy).2⟩

def closedAt (S : Set X) (x : X) (F : Co X) : Prop :=
  nearList S x (fun l => D F l = 0)

lemma closedAt.pull {S : Set X} {T : Set Y} {f : X → Y} {x : X} {F : Co Y}
    (hf : ContinuousWithinAt f S x) (hm : MapsTo f S T) (hc : closedAt T (f x) F) :
    closedAt S x (DegHelper.pull f F) := by
  obtain ⟨U, hu, hx, hU⟩ := nearList.pull hf hm hc
  exact ⟨U, hu, hx, fun l hl => by dsimp only; rw [Dpull]; exact hU l hl⟩

lemma deformation (S : Set X) (T : Set Y) (hs : IsCompact S) (F : Co Y) (d : ℕ)
    (hdeg : IsDeg (d + 1) F)
    (H : ℝ → X → Y) (hc : ContinuousOn (Function.uncurry H) (Icc (0 : ℝ) 1 ×ˢ S))
    (hm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ S, H t x ∈ T ∧ closedAt T (H t x) F) :
    ∃ P : Co X, IsDeg d P ∧ ∀ x ∈ S, nearList S x (fun l =>
      D P l = F (l.map (H 1)) - F (l.map (H 0))) := by
  let I := Icc (0 : ℝ) 1
  let K := I ×ˢ S
  have hK : IsCompact K := isCompact_Icc.prod hs
  let W := {U : Set Y // IsOpen U ∧ ∀ l, inside (U ∩ T) l → D F l = 0}
  have hopen_ex : ∀ u : W, ∃ O : Set (ℝ × X), IsOpen O ∧
      ∀ p ∈ K, p ∈ O ↔ Function.uncurry H p ∈ u.val := by
    intro u
    have hpre : IsOpen (K.domRestrict (Function.uncurry H) ⁻¹' u.val) :=
      u.property.1.preimage (continuousOn_iff_continuous_domRestrict.mp hc)
    obtain ⟨O, hOo, hOeq⟩ := isOpen_induced_iff.mp hpre
    refine ⟨O, hOo, fun p hp => ?_⟩
    have := Set.ext_iff.mp hOeq ⟨p, hp⟩
    simpa [Set.domRestrict] using this
  let C (u : W) : Set (ℝ × X) := Classical.choose (hopen_ex u)
  have hCo (u : W) : IsOpen (C u) := (Classical.choose_spec (hopen_ex u)).1
  have hCmem (u : W) (p : ℝ × X) (hp : p ∈ K) :
      p ∈ C u ↔ Function.uncurry H p ∈ u.val :=
    (Classical.choose_spec (hopen_ex u)).2 p hp
  have cov : K ⊆ ⋃ u, C u := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    obtain ⟨U, ho, hu, hz⟩ := (hm t ht x hx).2
    exact mem_iUnion.mpr ⟨⟨U, ho, hz⟩, (hCmem ⟨U, ho, hz⟩ (t, x) ⟨ht, hx⟩).mpr hu⟩
  obtain ⟨δ, hd, hδ⟩ := lebesgue_number_lemma_of_metric hK hCo cov
  let R (a b : ℝ) : Prop := ∃ P : Co X, IsDeg d P ∧ ∀ x ∈ S, nearList S x (fun l =>
    D P l = F (l.map (H b)) - F (l.map (H a)))
  change R 0 1
  apply isPreconnected_Icc.induction₂ R _ _ _ (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one)
  · intro a ha
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hd)]
      with b hb hb'
    refine ⟨prism (H a) (H b) F, hdeg.prism (H a) (H b), fun x hx => ?_⟩
    obtain ⟨u, hu⟩ := hδ (a, x) ⟨ha, hx⟩
    refine ⟨ball x δ, isOpen_ball, mem_ball_self hd, fun l hl => ?_⟩
    have hp := prism_identity (H a) (H b) F l
    rw [prism_zero _ _ _ u.property.2 l, add_zero] at hp
    · exact hp
    · intro y hy
      have hay : (a, y) ∈ K := ⟨ha, (hl y hy).2⟩
      have hball : (a, y) ∈ ball (a, x) δ := by
        rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_self]
        exact ⟨hd, (hl y hy).1⟩
      exact ⟨(hCmem u (a, y) hay).mp (hu hball), (hm a ha y (hl y hy).2).1⟩
    · intro y hy
      have hby : (b, y) ∈ K := ⟨hb, (hl y hy).2⟩
      have hball : (b, y) ∈ ball (a, x) δ := by
        rw [mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨hb', (hl y hy).1⟩
      exact ⟨(hCmem u (b, y) hby).mp (hu hball), (hm b hb y (hl y hy).2).1⟩
  · rintro a b c _ _ _ ⟨P, hPdeg, hp⟩ ⟨Q, hQdeg, hq⟩
    refine ⟨P + Q, hPdeg.add hQdeg, fun x hx => (hp x hx).combine (hq x hx) ?_⟩
    intro l h₁ h₂
    rw [Dadd, h₁, h₂]
    ring
  · rintro a b _ _ ⟨P, hPdeg, hp⟩
    refine ⟨-P, hPdeg.neg, fun x hx => ?_⟩
    obtain ⟨U, hu, hxU, hU⟩ := hp x hx
    refine ⟨U, hu, hxU, fun l hl => ?_⟩
    dsimp only
    rw [Dneg, hU l hl, neg_sub]

lemma contract_deg3 {S : Set X} (hs : IsCompact S) (x₀ : X)
    (H : ℝ → X → X) (hc : ContinuousOn (Function.uncurry H) (Icc (0 : ℝ) 1 ×ˢ S))
    (hm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ S, H t x ∈ S)
    (h0 : ∀ x ∈ S, H 0 x = x₀) (h1 : ∀ x ∈ S, H 1 x = x)
    (F : Co X) (hdeg : IsDeg 3 F) (hcl : ∀ x ∈ S, closedAt S x F) :
    ∃ P : Co X, IsDeg 2 P ∧ ∀ x ∈ S, nearList S x (fun l => D P l = F l) := by
  obtain ⟨P, hPdeg, hP⟩ := deformation S S hs F 2 hdeg H hc
    (fun t ht x hx => ⟨hm t ht x hx, hcl _ (hm t ht x hx)⟩)
  refine ⟨P + const2 (F [x₀, x₀, x₀]), hPdeg.add (IsDeg.const2 _), fun x hx => ?_⟩
  obtain ⟨U, hu, hxU, hU⟩ := hP x hx
  refine ⟨U, hu, hxU, fun l hl => ?_⟩
  have hlS : inside S l := fun y hy => (hl y hy).2
  have hdp := hU l hl
  have hl1 : l.map (H 1) = l := by
    simpa using list_map_congr_inside hlS h1
  have hl0 : l.map (H 0) = List.replicate l.length x₀ := by
    have : l.map (H 0) = l.map (fun _ => x₀) := list_map_congr_inside hlS h0
    rw [this, List.map_const']
  dsimp only at hdp ⊢
  rw [Dadd, hdp, hl1, hl0, D_const2]
  by_cases hlen : l.length = 3
  · rw [if_pos hlen, hlen]
    change F l - F [x₀, x₀, x₀] + F [x₀, x₀, x₀] = F l
    ring
  · rw [if_neg hlen, hdeg (List.replicate l.length x₀) (by simpa using hlen)]
    ring

lemma contract_deg2 {S : Set X} (hs : IsCompact S) (x₀ : X) (hx₀ : x₀ ∈ S)
    (H : ℝ → X → X) (hc : ContinuousOn (Function.uncurry H) (Icc (0 : ℝ) 1 ×ˢ S))
    (hm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ S, H t x ∈ S)
    (h0 : ∀ x ∈ S, H 0 x = x₀) (h1 : ∀ x ∈ S, H 1 x = x)
    (F : Co X) (hdeg : IsDeg 2 F) (hcl : ∀ x ∈ S, closedAt S x F) :
    ∃ P : Co X, IsDeg 1 P ∧ ∀ x ∈ S, nearList S x (fun l => D P l = F l) := by
  have hFx0 : F [x₀, x₀] = 0 := by
    obtain ⟨U, _, hx0U, hU⟩ := hcl x₀ hx₀
    have h0' := hU [x₀, x₀, x₀] (by simp [inside, hx0U, hx₀])
    simp [D] at h0'
    exact h0'
  obtain ⟨P, hPdeg, hP⟩ := deformation S S hs F 1 hdeg H hc
    (fun t ht x hx => ⟨hm t ht x hx, hcl _ (hm t ht x hx)⟩)
  refine ⟨P, hPdeg, fun x hx => ?_⟩
  obtain ⟨U, hu, hxU, hU⟩ := hP x hx
  refine ⟨U, hu, hxU, fun l hl => ?_⟩
  have hlS : inside S l := fun y hy => (hl y hy).2
  have hdp := hU l hl
  have hl1 : l.map (H 1) = l := by
    simpa using list_map_congr_inside hlS h1
  have hl0 : l.map (H 0) = List.replicate l.length x₀ := by
    have : l.map (H 0) = l.map (fun _ => x₀) := list_map_congr_inside hlS h0
    rw [this, List.map_const']
  dsimp only at hdp ⊢
  rw [hdp, hl1, hl0]
  by_cases hlen : l.length = 2
  · rw [hlen]
    change F l - F [x₀, x₀] = F l
    rw [hFx0, sub_zero]
  · rw [hdeg (List.replicate l.length x₀) (by simpa using hlen), sub_zero]

lemma contract_deg1 {S : Set X} (hs : IsCompact S) (x₀ : X) (hx₀ : x₀ ∈ S)
    (H : ℝ → X → X) (hc : ContinuousOn (Function.uncurry H) (Icc (0 : ℝ) 1 ×ˢ S))
    (hm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ S, H t x ∈ S)
    (h0 : ∀ x ∈ S, H 0 x = x₀) (h1 : ∀ x ∈ S, H 1 x = x)
    (F : Co X) (hdeg : IsDeg 1 F) (hcl : ∀ x ∈ S, closedAt S x F) :
    ∀ x ∈ S, F [x] = F [x₀] := by
  obtain ⟨P, _, hP⟩ := deformation S S hs F 0 hdeg H hc
    (fun t ht x hx => ⟨hm t ht x hx, hcl _ (hm t ht x hx)⟩)
  have hval : ∀ x ∈ S, P [] = F [x] - F [x₀] := by
    intro x hx
    obtain ⟨U, _, hxU, hU⟩ := hP x hx
    have h := hU [x] (by simp [inside, hxU, hx])
    simpa [D, h1 x hx, h0 x hx] using h
  have hP0 : P [] = 0 := by
    have := hval x₀ hx₀
    linarith
  intro x hx
  have := hval x hx
  linarith

end LocalCochains

section Tower

open scoped Classical

variable {X Y : Type}

noncomputable def cut (p : X → Prop) (F : Co X) : Co X
  | [] => 0
  | x :: l => if p x then D F (x :: l) else 0

noncomputable def tower (p : ℕ → X → Prop) : ℕ → Co X
  | 0 => fun l => if l = [] then 1 else 0
  | k + 1 => cut (p k) (tower p k)

lemma IsDeg.cut {d : ℕ} {p : X → Prop} {F : Co X} (hF : IsDeg d F) :
    IsDeg (d + 1) (cut p F) := by
  intro l hl
  cases l with
  | nil => rfl
  | cons x r =>
    simp only [DegHelper.cut]
    split_ifs
    · exact hF.D (x :: r) hl
    · rfl

lemma IsDeg.tower (p : ℕ → X → Prop) (k : ℕ) : IsDeg k (tower p k) := by
  induction k with
  | zero =>
    intro l hl
    have hne : l ≠ [] := fun h => hl (by simp [h])
    simp [DegHelper.tower, hne]
  | succ k ih =>
    exact ih.cut

lemma pull_tower (f : X → Y) (p : ℕ → Y → Prop) (k : ℕ) :
    pull f (tower p k) = tower (fun i x => p i (f x)) k := by
  induction k with
  | zero =>
    funext l
    simp [pull, tower]
  | succ k ih =>
    funext l
    cases l with
    | nil => simp [pull, tower, cut]
    | cons x r =>
      simp only [pull, List.map_cons, tower, cut]
      rw [← List.map_cons, ← Dpull, ih]

lemma tower_pair (p : ℕ → X → Prop) (S : Set X) (a : X → X)
    (hp : ∀ i, ∀ x ∈ S, p i (a x) ↔ ¬ p i x) (k : ℕ) (l : List X) (hl : inside S l) :
    tower p (k + 1) l + (-1 : ℤ) ^ k * tower p (k + 1) (l.map a) = D (tower p k) l := by
  induction k generalizing l with
  | zero =>
    cases l with
    | nil => simp [tower, cut, D]
    | cons x l =>
      have he := Dpull a (tower p 0) (x :: l)
      have h : pull a (tower p 0) = tower p 0 := by
        funext r
        simp [pull, tower]
      rw [h, List.map_cons] at he
      rw [List.map_cons, tower.eq_2, cut, cut, ← he, hp 0 x (icons.mp hl).1]
      by_cases h0 : p 0 x <;> simp [h0]
  | succ k ih =>
    have he : (-1 : ℤ) ^ (k + 1) * D (tower p (k + 1)) (l.map a) = D (tower p (k + 1)) l := by
      have e := Dlocal (tower p (k + 1) + (-1 : ℤ) ^ k • pull a (tower p (k + 1)))
        (D (tower p k)) (fun r hr => ih r hr) l hl
      rw [Dadd, Dsmul, Dpull, DD] at e
      have hpow : (-1 : ℤ) ^ (k + 1) = -((-1 : ℤ) ^ k) := by ring
      rw [hpow]
      linarith
    cases l with
    | nil => simp [tower, cut, D]
    | cons x l =>
      rw [List.map_cons] at he
      rw [List.map_cons, tower, cut, cut, hp _ x (icons.mp hl).1]
      by_cases h : p (k + 1) x
      · simp [h]
      · simp only [h, not_false_eq_true, if_false, if_true, zero_add]
        exact he

lemma cut_closed [MetricSpace X] {T : Set X} {x : X} {p : X → Prop} {F : Co X}
    (h : closedAt T x F ∨ nearList T x (fun l => ∀ y ∈ l, p y) ∨
      nearList T x (fun l => ∀ y ∈ l, ¬ p y)) : closedAt T x (cut p F) := by
  rcases h with ⟨U, hu, hx, h⟩ | ⟨U, hu, hx, h⟩ | ⟨U, hu, hx, h⟩
  · refine ⟨U, hu, hx, fun l hl => (Dlocal _ 0 ?_ l hl).trans (Dzero _)⟩
    rintro (_ | ⟨y, r⟩) hr
    · rfl
    · simp [cut, h _ hr]
  · refine ⟨U, hu, hx, fun l hl => (Dlocal _ (D F) ?_ l hl).trans (DD _ _)⟩
    rintro (_ | ⟨y, r⟩) hr
    · rfl
    · simp [cut, h _ hr y (by simp)]
  · refine ⟨U, hu, hx, fun l hl => (Dlocal _ 0 ?_ l hl).trans (Dzero _)⟩
    rintro (_ | ⟨y, r⟩) hr
    · rfl
    · simp [cut, h _ hr y (by simp)]

lemma near_forall [MetricSpace X] {S : Set X} {x : X} {p : X → Prop}
    (h : ∀ᶠ y in 𝓝[S] x, p y) :
    nearList S x (fun l => ∀ y ∈ l, p y) := by
  obtain ⟨U, hu, hU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp h
  obtain ⟨V, hv, ho, hx⟩ := _root_.mem_nhds_iff.mp hu
  exact ⟨V, ho, hx, fun _ hl y hy => hU ⟨hv (hl y hy).1, (hl y hy).2⟩⟩

noncomputable def pick (s : Set (Fin 3)) (h : s.Nonempty) : Fin 3 := h.choose

def positive (i : ℕ) (v : E) : Prop :=
  let z := if h : i < 3 then v ⟨i, h⟩ else 0
  0 < z ∨ (z = 0 ∧ ∃ h : {j : Fin 3 | v j ≠ 0}.Nonempty, 0 < v (pick _ h))

lemma sign_flip (i : ℕ) (v : E) (hv : v ≠ 0) :
    positive i (-v) ↔ ¬ positive i v := by
  have hs : {j : Fin 3 | v j ≠ 0}.Nonempty := by
    by_contra h
    apply hv
    ext j
    exact by_contra fun hj => h ⟨j, hj⟩
  have hn : v (pick _ hs) ≠ 0 := hs.choose_spec
  unfold positive
  simp only [PiLp.neg_apply, neg_ne_zero]
  have hp (q : Fin 3 → Prop) :
      (∃ h : {j : Fin 3 | v j ≠ 0}.Nonempty, q (pick _ h)) ↔ q (pick _ hs) :=
    ⟨fun ⟨_, h⟩ => h, fun h => ⟨hs, h⟩⟩
  rw [hp (fun j => 0 < -v j), hp (fun j => 0 < v j)]
  have aux (a b : ℝ) (hb : b ≠ 0) :
      (0 < -a ∨ -a = 0 ∧ 0 < -b) ↔ ¬ (0 < a ∨ a = 0 ∧ 0 < b) := by
    grind
  by_cases hi : i < 3
  · simp only [dif_pos hi]
    exact aux _ _ hn
  · simp only [dif_neg hi]
    simpa only [neg_zero] using aux 0 _ hn

def Enz : Set E := {w : E | w ≠ 0}

noncomputable def tau : Co E := tower (fun i v => positive i v) 3

lemma isDeg_tau : IsDeg 3 tau := IsDeg.tower _ 3

lemma tau_closed_aux (v : E) (k : ℕ) (i : Fin 3) (hi : i.val < k) (hn : v i ≠ 0) :
    closedAt Enz v (tower (fun j w => positive j w) k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [tower]
    apply cut_closed
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · exact Or.inl (ih h)
    have hc : ContinuousWithinAt (fun w : E => w i) Enz v :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).continuousWithinAt
    right
    rcases hn.lt_or_gt with h | h
    · right
      apply near_forall
      filter_upwards [hc.eventually (gt_mem_nhds h)] with w hw
      change w i < 0 at hw
      simp [positive, i.isLt, hw.ne, hw.not_gt]
    · left
      apply near_forall
      filter_upwards [hc.eventually (lt_mem_nhds h)] with w hw
      change 0 < w i at hw
      simp [positive, i.isLt, hw]

lemma tau_closed (v : E) (hv : v ≠ 0) : closedAt Enz v tau := by
  have : ∃ i : Fin 3, v i ≠ 0 := by
    by_contra! h
    exact hv (PiLp.ext h)
  obtain ⟨i, hi⟩ := this
  exact tau_closed_aux v 3 i i.isLt hi

end Tower

section Geometry

noncomputable def e0 : E := EuclideanSpace.single 0 1
noncomputable def e1 : E := EuclideanSpace.single 1 1
noncomputable def e2 : E := EuclideanSpace.single 2 1

def Hpos : Set E := {x ∈ S2 | 0 ≤ x 2}
def Hneg : Set E := {x ∈ S2 | x 2 ≤ 0}
def S1 : Set E := {x ∈ S2 | x 2 = 0}
def Apos : Set E := {x ∈ S1 | 0 ≤ x 1}
def Aneg : Set E := {x ∈ S1 | x 1 ≤ 0}

lemma e0_norm : ‖e0‖ = 1 := by simp [e0]
lemma e1_norm : ‖e1‖ = 1 := by simp [e1]
lemma e2_norm : ‖e2‖ = 1 := by simp [e2]

lemma e0_apply (i : Fin 3) : e0 i = if i = 0 then 1 else 0 := by
  simp [e0]

lemma e1_apply (i : Fin 3) : e1 i = if i = 1 then 1 else 0 := by
  simp [e1]

lemma e2_apply (i : Fin 3) : e2 i = if i = 2 then 1 else 0 := by
  simp [e2]

lemma isCompact_S2 : IsCompact S2 := by
  have h : S2 = Metric.sphere (0 : E) 1 := by
    ext x
    simp [S2]
  rw [h]
  exact isCompact_sphere 0 1

lemma isCompact_Hpos : IsCompact Hpos :=
  isCompact_S2.inter_right (isClosed_le continuous_const
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2))

lemma isCompact_Hneg : IsCompact Hneg :=
  isCompact_S2.inter_right (isClosed_le
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2) continuous_const)

lemma isCompact_S1 : IsCompact S1 :=
  isCompact_S2.inter_right (isClosed_eq
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2) continuous_const)

lemma isCompact_Apos : IsCompact Apos :=
  isCompact_S1.inter_right (isClosed_le continuous_const
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1))

lemma isCompact_Aneg : IsCompact Aneg :=
  isCompact_S1.inter_right (isClosed_le
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1) continuous_const)

lemma Hpos_sub_S2 : Hpos ⊆ S2 := fun _ h => h.1
lemma Hneg_sub_S2 : Hneg ⊆ S2 := fun _ h => h.1
lemma S1_sub_Hpos : S1 ⊆ Hpos := fun _ h => ⟨h.1, h.2.ge⟩
lemma S1_sub_Hneg : S1 ⊆ Hneg := fun _ h => ⟨h.1, h.2.le⟩
lemma Apos_sub_S1 : Apos ⊆ S1 := fun _ h => h.1
lemma Aneg_sub_S1 : Aneg ⊆ S1 := fun _ h => h.1
lemma Apos_sub_Hpos : Apos ⊆ Hpos := Apos_sub_S1.trans S1_sub_Hpos
lemma Apos_sub_Hneg : Apos ⊆ Hneg := Apos_sub_S1.trans S1_sub_Hneg
lemma Aneg_sub_Hpos : Aneg ⊆ Hpos := Aneg_sub_S1.trans S1_sub_Hpos
lemma Aneg_sub_Hneg : Aneg ⊆ Hneg := Aneg_sub_S1.trans S1_sub_Hneg
lemma Aneg_sub_S2 : Aneg ⊆ S2 := Aneg_sub_Hneg.trans Hneg_sub_S2

lemma neg_mapsTo_S2 : MapsTo Neg.neg S2 S2 := fun _ hx => by
  change ‖-_‖ = 1
  rw [norm_neg]
  exact hx

lemma neg_mapsTo_Hpos_Hneg : MapsTo Neg.neg Hpos Hneg := fun _ hx =>
  ⟨neg_mapsTo_S2 hx.1, by simp [hx.2]⟩

lemma neg_mapsTo_Hneg_Hpos : MapsTo Neg.neg Hneg Hpos := fun _ hx =>
  ⟨neg_mapsTo_S2 hx.1, by simp [hx.2]⟩

lemma neg_mapsTo_Apos_Aneg : MapsTo Neg.neg Apos Aneg := fun _ hx =>
  ⟨⟨neg_mapsTo_S2 hx.1.1, by simp [hx.1.2]⟩, by simp [hx.2]⟩

lemma neg_mapsTo_Aneg_Apos : MapsTo Neg.neg Aneg Apos := fun _ hx =>
  ⟨⟨neg_mapsTo_S2 hx.1.1, by simp [hx.1.2]⟩, by simp [hx.2]⟩

lemma e2_mem_Hpos : e2 ∈ Hpos := ⟨e2_norm, by simp [e2_apply]⟩
lemma neg_e2_mem_Hneg : -e2 ∈ Hneg := neg_mapsTo_Hpos_Hneg e2_mem_Hpos
lemma e1_mem_Apos : e1 ∈ Apos := ⟨⟨e1_norm, by simp [e1_apply]⟩, by simp [e1_apply]⟩
lemma neg_e1_mem_Aneg : -e1 ∈ Aneg := neg_mapsTo_Apos_Aneg e1_mem_Apos
lemma e0_mem_Apos : e0 ∈ Apos := ⟨⟨e0_norm, by simp [e0_apply]⟩, by simp [e0_apply]⟩
lemma e0_mem_Aneg : e0 ∈ Aneg := ⟨⟨e0_norm, by simp [e0_apply]⟩, by simp [e0_apply]⟩
lemma neg_e0_mem_Apos : -e0 ∈ Apos := neg_mapsTo_Aneg_Apos e0_mem_Aneg
lemma neg_e0_mem_Aneg : -e0 ∈ Aneg := neg_mapsTo_Apos_Aneg e0_mem_Apos
lemma e0_mem_S2 : e0 ∈ S2 := e0_norm

noncomputable def sphContract (v : E) (t : ℝ) (x : E) : E :=
  ‖(1 - t) • v + t • x‖⁻¹ • ((1 - t) • v + t • x)

lemma sphContract_denom_ne_zero {v x : E} {t : ℝ} (hv : ‖v‖ = 1) (hx : ‖x‖ = 1)
    (hin : 0 ≤ inner ℝ x v) (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) • v + t • x ≠ 0 := by
  intro hzero
  have hsq : ‖(1 - t) • v + t • x‖ ^ 2 = 0 := by simp [hzero]
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, real_inner_comm x v,
    norm_smul, norm_smul, hv, hx, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_one, mul_one, sq_abs, sq_abs] at hsq
  have hprod : 0 ≤ (1 - t) * (t * inner ℝ x v) :=
    mul_nonneg (sub_nonneg.mpr ht.2) (mul_nonneg ht.1 hin)
  nlinarith [sq_nonneg (2 * t - 1)]

lemma sphContract_continuousOn {v : E} {S : Set E} (hv : ‖v‖ = 1)
    (hS : ∀ x ∈ S, ‖x‖ = 1 ∧ 0 ≤ inner ℝ x v) :
    ContinuousOn (Function.uncurry (sphContract v)) (Icc (0 : ℝ) 1 ×ˢ S) := by
  let w : ℝ × E → E := fun p => (1 - p.1) • v + p.1 • p.2
  have hwc : Continuous w := by unfold w; fun_prop
  have hnz : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ S, ‖w p‖ ≠ 0 := fun p hp =>
    norm_ne_zero_iff.mpr (sphContract_denom_ne_zero hv (hS p.2 hp.2).1 (hS p.2 hp.2).2 hp.1)
  have hinv : ContinuousOn (fun p => ‖w p‖⁻¹) (Icc (0 : ℝ) 1 ×ˢ S) :=
    hwc.norm.continuousOn.inv₀ hnz
  exact hinv.smul hwc.continuousOn

lemma sphContract_norm {v x : E} {t : ℝ} (hv : ‖v‖ = 1) (hx : ‖x‖ = 1)
    (hin : 0 ≤ inner ℝ x v) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖sphContract v t x‖ = 1 := by
  have hnz : ‖(1 - t) • v + t • x‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sphContract_denom_ne_zero hv hx hin ht)
  unfold sphContract
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hnz]

lemma sphContract_zero {v : E} (hv : ‖v‖ = 1) (x : E) : sphContract v 0 x = v := by
  simp [sphContract, hv]

lemma sphContract_one (v : E) {x : E} (hx : ‖x‖ = 1) : sphContract v 1 x = x := by
  simp [sphContract, hx]

lemma Hpos_contract :
    ContinuousOn (Function.uncurry (sphContract e2)) (Icc (0 : ℝ) 1 ×ˢ Hpos) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Hpos, sphContract e2 t x ∈ Hpos) ∧
    (∀ x ∈ Hpos, sphContract e2 0 x = e2) ∧
    (∀ x ∈ Hpos, sphContract e2 1 x = x) := by
  have hin : ∀ x ∈ Hpos, 0 ≤ inner ℝ x e2 := fun x hx => by
    simpa [e2, EuclideanSpace.inner_single_right] using hx.2
  refine ⟨sphContract_continuousOn e2_norm (fun x hx => ⟨hx.1, hin x hx⟩), ?_,
    fun x _ => sphContract_zero e2_norm x, fun x hx => sphContract_one e2 hx.1⟩
  intro t ht x hx
  refine ⟨sphContract_norm e2_norm hx.1 (hin x hx) ht, ?_⟩
  simp only [sphContract, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, e2_apply, if_true, mul_one]
  exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
    (add_nonneg (sub_nonneg.mpr ht.2) (mul_nonneg ht.1 hx.2))

lemma Hneg_contract :
    ContinuousOn (Function.uncurry (sphContract (-e2))) (Icc (0 : ℝ) 1 ×ˢ Hneg) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Hneg, sphContract (-e2) t x ∈ Hneg) ∧
    (∀ x ∈ Hneg, sphContract (-e2) 0 x = -e2) ∧
    (∀ x ∈ Hneg, sphContract (-e2) 1 x = x) := by
  have hnorm : ‖-e2‖ = 1 := by rw [norm_neg]; exact e2_norm
  have hin : ∀ x ∈ Hneg, 0 ≤ inner ℝ x (-e2) := fun x hx => by
    rw [inner_neg_right]
    simp only [e2, EuclideanSpace.inner_single_right, one_mul, Right.nonneg_neg_iff]
    exact hx.2
  refine ⟨sphContract_continuousOn hnorm (fun x hx => ⟨hx.1, hin x hx⟩), ?_,
    fun x _ => sphContract_zero hnorm x, fun x hx => sphContract_one (-e2) hx.1⟩
  intro t ht x hx
  refine ⟨sphContract_norm hnorm hx.1 (hin x hx) ht, ?_⟩
  simp only [sphContract, PiLp.smul_apply, PiLp.add_apply, PiLp.neg_apply, smul_eq_mul,
    e2_apply, if_true]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _))
    (by nlinarith [ht.1, ht.2, hx.2])

lemma Apos_contract :
    ContinuousOn (Function.uncurry (sphContract e1)) (Icc (0 : ℝ) 1 ×ˢ Apos) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Apos, sphContract e1 t x ∈ Apos) ∧
    (∀ x ∈ Apos, sphContract e1 0 x = e1) ∧
    (∀ x ∈ Apos, sphContract e1 1 x = x) := by
  have hin : ∀ x ∈ Apos, 0 ≤ inner ℝ x e1 := fun x hx => by
    simpa [e1, EuclideanSpace.inner_single_right] using hx.2
  refine ⟨sphContract_continuousOn e1_norm (fun x hx => ⟨hx.1.1, hin x hx⟩), ?_,
    fun x _ => sphContract_zero e1_norm x, fun x hx => sphContract_one e1 hx.1.1⟩
  intro t ht x hx
  refine ⟨⟨sphContract_norm e1_norm hx.1.1 (hin x hx) ht, ?_⟩, ?_⟩
  · simp [sphContract, e1_apply, hx.1.2]
  · simp only [sphContract, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, e1_apply, if_true, mul_one]
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
      (add_nonneg (sub_nonneg.mpr ht.2) (mul_nonneg ht.1 hx.2))

lemma Aneg_contract :
    ContinuousOn (Function.uncurry (sphContract (-e1))) (Icc (0 : ℝ) 1 ×ˢ Aneg) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Aneg, sphContract (-e1) t x ∈ Aneg) ∧
    (∀ x ∈ Aneg, sphContract (-e1) 0 x = -e1) ∧
    (∀ x ∈ Aneg, sphContract (-e1) 1 x = x) := by
  have hnorm : ‖-e1‖ = 1 := by rw [norm_neg]; exact e1_norm
  have hin : ∀ x ∈ Aneg, 0 ≤ inner ℝ x (-e1) := fun x hx => by
    rw [inner_neg_right]
    simp only [e1, EuclideanSpace.inner_single_right, one_mul, Right.nonneg_neg_iff]
    exact hx.2
  refine ⟨sphContract_continuousOn hnorm (fun x hx => ⟨hx.1.1, hin x hx⟩), ?_,
    fun x _ => sphContract_zero hnorm x, fun x hx => sphContract_one (-e1) hx.1.1⟩
  intro t ht x hx
  refine ⟨⟨sphContract_norm hnorm hx.1.1 (hin x hx) ht, ?_⟩, ?_⟩
  · simp [sphContract, e1_apply, hx.1.2]
  · simp only [sphContract, PiLp.smul_apply, PiLp.add_apply, PiLp.neg_apply, smul_eq_mul,
      e1_apply, if_true]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _))
      (by nlinarith [ht.1, ht.2, hx.2])

end Geometry

section MayerVietoris

def HasMV (F : Co E) (n : ℤ) : Prop :=
  ∃ Ppos Pneg Qpos Qneg : Co E,
    IsDeg 2 Ppos ∧ IsDeg 2 Pneg ∧ IsDeg 1 Qpos ∧ IsDeg 1 Qneg ∧
    (∀ x ∈ Hpos, nearList Hpos x (fun l => D Ppos l = F l)) ∧
    (∀ x ∈ Hneg, nearList Hneg x (fun l => D Pneg l = F l)) ∧
    (∀ x ∈ Apos, nearList Apos x (fun l => D Qpos l = Ppos l - Pneg l)) ∧
    (∀ x ∈ Aneg, nearList Aneg x (fun l => D Qneg l = Ppos l - Pneg l)) ∧
    n = (Qpos [e0] - Qneg [e0]) - (Qpos [-e0] - Qneg [-e0])

lemma HasMV_exists {F : Co E} (hdeg : IsDeg 3 F) (hcl : ∀ x ∈ S2, closedAt S2 x F) :
    ∃ n : ℤ, HasMV F n := by
  obtain ⟨hc1, hm1, h01, h11⟩ := Hpos_contract
  obtain ⟨Ppos, hPpos_deg, hPpos⟩ := contract_deg3 isCompact_Hpos e2
    (sphContract e2) hc1 hm1 h01 h11 F hdeg (fun x hx => (hcl x (Hpos_sub_S2 hx)).mono Hpos_sub_S2)
  obtain ⟨hc2, hm2, h02, h12⟩ := Hneg_contract
  obtain ⟨Pneg, hPneg_deg, hPneg⟩ := contract_deg3 isCompact_Hneg (-e2)
    (sphContract (-e2)) hc2 hm2 h02 h12 F hdeg (fun x hx => (hcl x (Hneg_sub_S2 hx)).mono Hneg_sub_S2)
  have hGcl : ∀ x ∈ S1, closedAt S1 x (Ppos - Pneg) := fun x hx =>
    ((hPpos x (S1_sub_Hpos hx)).mono S1_sub_Hpos).combine
      ((hPneg x (S1_sub_Hneg hx)).mono S1_sub_Hneg) fun l h₁ h₂ => by
        rw [Dsub, h₁, h₂, sub_self]
  obtain ⟨hc3, hm3, h03, h13⟩ := Apos_contract
  obtain ⟨Qpos, hQpos_deg, hQpos⟩ := contract_deg2 isCompact_Apos e1 e1_mem_Apos
    (sphContract e1) hc3 hm3 h03 h13 (Ppos - Pneg) (hPpos_deg.sub hPneg_deg)
    (fun x hx => (hGcl x (Apos_sub_S1 hx)).mono Apos_sub_S1)
  obtain ⟨hc4, hm4, h04, h14⟩ := Aneg_contract
  obtain ⟨Qneg, hQneg_deg, hQneg⟩ := contract_deg2 isCompact_Aneg (-e1) neg_e1_mem_Aneg
    (sphContract (-e1)) hc4 hm4 h04 h14 (Ppos - Pneg) (hPpos_deg.sub hPneg_deg)
    (fun x hx => (hGcl x (Aneg_sub_S1 hx)).mono Aneg_sub_S1)
  exact ⟨(Qpos [e0] - Qneg [e0]) - (Qpos [-e0] - Qneg [-e0]),
    Ppos, Pneg, Qpos, Qneg, hPpos_deg, hPneg_deg, hQpos_deg, hQneg_deg,
    hPpos, hPneg, hQpos, hQneg, rfl⟩

lemma HasMV_unique {F : Co E} {n₁ n₂ : ℤ} (h₁ : HasMV F n₁) (h₂ : HasMV F n₂) :
    n₁ = n₂ := by
  obtain ⟨Ppos₁, Pneg₁, Qpos₁, Qneg₁, hPp1d, hPn1d, hQp1d, hQn1d, hPp1, hPn1, hQp1, hQn1, rfl⟩ := h₁
  obtain ⟨Ppos₂, Pneg₂, Qpos₂, Qneg₂, hPp2d, hPn2d, hQp2d, hQn2d, hPp2, hPn2, hQp2, hQn2, rfl⟩ := h₂
  have hPp_cl : ∀ x ∈ Hpos, closedAt Hpos x (Ppos₁ - Ppos₂) := fun x hx =>
    (hPp1 x hx).combine (hPp2 x hx) fun l ha hb => by rw [Dsub, ha, hb, sub_self]
  have hPn_cl : ∀ x ∈ Hneg, closedAt Hneg x (Pneg₁ - Pneg₂) := fun x hx =>
    (hPn1 x hx).combine (hPn2 x hx) fun l ha hb => by rw [Dsub, ha, hb, sub_self]
  obtain ⟨hc1, hm1, h01, h11⟩ := Hpos_contract
  obtain ⟨Rpos, hRpos_deg, hRpos⟩ := contract_deg2 isCompact_Hpos e2 e2_mem_Hpos
    (sphContract e2) hc1 hm1 h01 h11 (Ppos₁ - Ppos₂) (hPp1d.sub hPp2d) hPp_cl
  obtain ⟨hc2, hm2, h02, h12⟩ := Hneg_contract
  obtain ⟨Rneg, hRneg_deg, hRneg⟩ := contract_deg2 isCompact_Hneg (-e2) neg_e2_mem_Hneg
    (sphContract (-e2)) hc2 hm2 h02 h12 (Pneg₁ - Pneg₂) (hPn1d.sub hPn2d) hPn_cl
  let Cpos := (Qpos₁ - Qpos₂) - (Rpos - Rneg)
  let Cneg := (Qneg₁ - Qneg₂) - (Rpos - Rneg)
  have hCp_cl : ∀ x ∈ Apos, closedAt Apos x Cpos := fun x hx => by
    have hq := (hQp1 x hx).combine (hQp2 x hx) (fun l ha hb => And.intro ha hb)
    have hr := ((hRpos x (Apos_sub_Hpos hx)).mono Apos_sub_Hpos).combine
      ((hRneg x (Apos_sub_Hneg hx)).mono Apos_sub_Hneg) (fun l ha hb => And.intro ha hb)
    exact hq.combine hr fun l ⟨hq1, hq2⟩ ⟨hr1, hr2⟩ => by
      change D ((Qpos₁ - Qpos₂) - (Rpos - Rneg)) l = 0
      rw [Dsub, Dsub, Dsub, hq1, hq2, hr1, hr2]
      simp only [Pi.sub_apply]
      ring
  have hCn_cl : ∀ x ∈ Aneg, closedAt Aneg x Cneg := fun x hx => by
    have hq := (hQn1 x hx).combine (hQn2 x hx) (fun l ha hb => And.intro ha hb)
    have hr := ((hRpos x (Aneg_sub_Hpos hx)).mono Aneg_sub_Hpos).combine
      ((hRneg x (Aneg_sub_Hneg hx)).mono Aneg_sub_Hneg) (fun l ha hb => And.intro ha hb)
    exact hq.combine hr fun l ⟨hq1, hq2⟩ ⟨hr1, hr2⟩ => by
      change D ((Qneg₁ - Qneg₂) - (Rpos - Rneg)) l = 0
      rw [Dsub, Dsub, Dsub, hq1, hq2, hr1, hr2]
      simp only [Pi.sub_apply]
      ring
  obtain ⟨hc3, hm3, h03, h13⟩ := Apos_contract
  have hCp_eq := contract_deg1 isCompact_Apos e1 e1_mem_Apos (sphContract e1) hc3 hm3 h03 h13
    Cpos ((hQp1d.sub hQp2d).sub (hRpos_deg.sub hRneg_deg)) hCp_cl
  obtain ⟨hc4, hm4, h04, h14⟩ := Aneg_contract
  have hCn_eq := contract_deg1 isCompact_Aneg (-e1) neg_e1_mem_Aneg (sphContract (-e1))
    hc4 hm4 h04 h14 Cneg ((hQn1d.sub hQn2d).sub (hRpos_deg.sub hRneg_deg)) hCn_cl
  have heq1 : Cpos [e0] = Cpos [-e0] := (hCp_eq e0 e0_mem_Apos).trans (hCp_eq (-e0) neg_e0_mem_Apos).symm
  have heq2 : Cneg [e0] = Cneg [-e0] := (hCn_eq e0 e0_mem_Aneg).trans (hCn_eq (-e0) neg_e0_mem_Aneg).symm
  simp only [Cpos, Cneg, Pi.sub_apply] at heq1 heq2
  linarith

lemma HasMV_coboundary {F P : Co E} (hP : IsDeg 2 P)
    (h : ∀ x ∈ S2, nearList S2 x (fun l => D P l = F l)) : HasMV F 0 := by
  refine ⟨P, P, 0, 0, hP, hP, IsDeg.zero 1, IsDeg.zero 1,
    fun x hx => (h x (Hpos_sub_S2 hx)).mono Hpos_sub_S2,
    fun x hx => (h x (Hneg_sub_S2 hx)).mono Hneg_sub_S2,
    fun _ _ => nearList.of_forall fun l _ => by rw [Dzero, sub_self],
    fun _ _ => nearList.of_forall fun l _ => by rw [Dzero, sub_self],
    by simp⟩

lemma HasMV_add {F₁ F₂ : Co E} {n₁ n₂ : ℤ} (h₁ : HasMV F₁ n₁) (h₂ : HasMV F₂ n₂) :
    HasMV (F₁ + F₂) (n₁ + n₂) := by
  obtain ⟨Pp1, Pn1, Qp1, Qn1, hPp1d, hPn1d, hQp1d, hQn1d, hPp1, hPn1, hQp1, hQn1, rfl⟩ := h₁
  obtain ⟨Pp2, Pn2, Qp2, Qn2, hPp2d, hPn2d, hQp2d, hQn2d, hPp2, hPn2, hQp2, hQn2, rfl⟩ := h₂
  refine ⟨Pp1 + Pp2, Pn1 + Pn2, Qp1 + Qp2, Qn1 + Qn2,
    hPp1d.add hPp2d, hPn1d.add hPn2d, hQp1d.add hQp2d, hQn1d.add hQn2d,
    fun x hx => (hPp1 x hx).combine (hPp2 x hx) fun l ha hb => by rw [Dadd, ha, hb]; rfl,
    fun x hx => (hPn1 x hx).combine (hPn2 x hx) fun l ha hb => by rw [Dadd, ha, hb]; rfl,
    fun x hx => (hQp1 x hx).combine (hQp2 x hx) fun l ha hb => by
      rw [Dadd, ha, hb]; simp only [Pi.add_apply]; ring,
    fun x hx => (hQn1 x hx).combine (hQn2 x hx) fun l ha hb => by
      rw [Dadd, ha, hb]; simp only [Pi.add_apply]; ring,
    by simp only [Pi.add_apply]; ring⟩

lemma HasMV_neg {F : Co E} {n : ℤ} (h : HasMV F n) : HasMV (-F) (-n) := by
  obtain ⟨Pp, Pn, Qp, Qn, hPpd, hPnd, hQpd, hQnd, hPp, hPn, hQp, hQn, rfl⟩ := h
  refine ⟨-Pp, -Pn, -Qp, -Qn, hPpd.neg, hPnd.neg, hQpd.neg, hQnd.neg,
    fun x hx => by
      obtain ⟨U, hu, hxU, hU⟩ := hPp x hx
      exact ⟨U, hu, hxU, fun l hl => by dsimp only; rw [Dneg, hU l hl]; rfl⟩,
    fun x hx => by
      obtain ⟨U, hu, hxU, hU⟩ := hPn x hx
      exact ⟨U, hu, hxU, fun l hl => by dsimp only; rw [Dneg, hU l hl]; rfl⟩,
    fun x hx => by
      obtain ⟨U, hu, hxU, hU⟩ := hQp x hx
      exact ⟨U, hu, hxU, fun l hl => by dsimp only; rw [Dneg, hU l hl]; simp only [Pi.neg_apply]; ring⟩,
    fun x hx => by
      obtain ⟨U, hu, hxU, hU⟩ := hQn x hx
      exact ⟨U, hu, hxU, fun l hl => by dsimp only; rw [Dneg, hU l hl]; simp only [Pi.neg_apply]; ring⟩,
    by simp only [Pi.neg_apply]; ring⟩

lemma HasMV_sub {F₁ F₂ : Co E} {n₁ n₂ : ℤ} (h₁ : HasMV F₁ n₁) (h₂ : HasMV F₂ n₂) :
    HasMV (F₁ - F₂) (n₁ - n₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact HasMV_add h₁ (HasMV_neg h₂)

lemma HasMV_congr {F₁ F₂ : Co E} {n : ℤ} (h : HasMV F₁ n)
    (heq : ∀ l, inside S2 l → F₁ l = F₂ l) : HasMV F₂ n := by
  obtain ⟨Pp, Pn, Qp, Qn, hPpd, hPnd, hQpd, hQnd, hPp, hPn, hQp, hQn, hn⟩ := h
  refine ⟨Pp, Pn, Qp, Qn, hPpd, hPnd, hQpd, hQnd, ?_, ?_, hQp, hQn, hn⟩
  · intro x hx
    exact (hPp x hx).combine (nearList.of_forall fun l hl => heq l (fun y hy => Hpos_sub_S2 (hl y hy)))
      fun l ha hb => ha.trans hb
  · intro x hx
    exact (hPn x hx).combine (nearList.of_forall fun l hl => heq l (fun y hy => Hneg_sub_S2 (hl y hy)))
      fun l ha hb => ha.trans hb

lemma HasMV_neg_domain {F : Co E} {n : ℤ} (h : HasMV F n) :
    HasMV (pull Neg.neg F) (-n) := by
  obtain ⟨Pp, Pn, Qp, Qn, hPpd, hPnd, hQpd, hQnd, hPp, hPn, hQp, hQn, rfl⟩ := h
  refine ⟨pull Neg.neg Pn, pull Neg.neg Pp, -pull Neg.neg Qn, -pull Neg.neg Qp,
    hPnd.pull Neg.neg, hPpd.pull Neg.neg, (hQnd.pull Neg.neg).neg, (hQpd.pull Neg.neg).neg,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨U, hu, hxU, hU⟩ := (hPn (-x) (neg_mapsTo_Hpos_Hneg hx)).pull
      continuous_neg.continuousWithinAt neg_mapsTo_Hpos_Hneg
    exact ⟨U, hu, hxU, fun l hl => by dsimp only; rw [Dpull]; exact hU l hl⟩
  · intro x hx
    obtain ⟨U, hu, hxU, hU⟩ := (hPp (-x) (neg_mapsTo_Hneg_Hpos hx)).pull
      continuous_neg.continuousWithinAt neg_mapsTo_Hneg_Hpos
    exact ⟨U, hu, hxU, fun l hl => by dsimp only; rw [Dpull]; exact hU l hl⟩
  · intro x hx
    obtain ⟨U, hu, hxU, hU⟩ := (hQn (-x) (neg_mapsTo_Apos_Aneg hx)).pull
      continuous_neg.continuousWithinAt neg_mapsTo_Apos_Aneg
    exact ⟨U, hu, hxU, fun l hl => by
      dsimp only
      rw [Dneg, Dpull, hU l hl]
      change -(Pp (l.map Neg.neg) - Pn (l.map Neg.neg)) = Pn (l.map Neg.neg) - Pp (l.map Neg.neg)
      ring⟩
  · intro x hx
    obtain ⟨U, hu, hxU, hU⟩ := (hQp (-x) (neg_mapsTo_Aneg_Apos hx)).pull
      continuous_neg.continuousWithinAt neg_mapsTo_Aneg_Apos
    exact ⟨U, hu, hxU, fun l hl => by
      dsimp only
      rw [Dneg, Dpull, hU l hl]
      change -(Pp (l.map Neg.neg) - Pn (l.map Neg.neg)) = Pn (l.map Neg.neg) - Pp (l.map Neg.neg)
      ring⟩
  · simp only [Pi.neg_apply, pull, List.map_cons, List.map_nil, neg_neg]
    ring

end MayerVietoris

open scoped Classical in
noncomputable def deg (g : E → E) : ℤ :=
  if h : ∃ n, HasMV (pull g tau) n then Classical.choose h else 0

lemma deg_eq_of_HasMV {g : E → E} {n : ℤ} (h : HasMV (pull g tau) n) : deg g = n := by
  unfold deg
  have hex : ∃ m, HasMV (pull g tau) m := ⟨n, h⟩
  rw [dif_pos hex]
  exact HasMV_unique (Classical.choose_spec hex) h

lemma HasMV_pull_tau {g : E → E} (hg : ContinuousOn g S2) (hnz : ∀ x ∈ S2, g x ≠ 0) :
    HasMV (pull g tau) (deg g) := by
  have hcl : ∀ x ∈ S2, closedAt S2 x (pull g tau) := fun x hx =>
    (tau_closed (g x) (hnz x hx)).pull (hg x hx) (fun y hy => hnz y hy)
  obtain ⟨n, hn⟩ := HasMV_exists (isDeg_tau.pull g) hcl
  rw [deg_eq_of_HasMV hn]
  exact hn

theorem deg_homotopy (H : ℝ → E → E)
    (hH : ContinuousOn (Function.uncurry H) (Set.Icc (0 : ℝ) 1 ×ˢ S2))
    (hnz : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ S2, H t x ≠ 0) :
    deg (H 0) = deg (H 1) := by
  have h0c : ContinuousOn (H 0) S2 :=
    hH.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx => ⟨left_mem_Icc.mpr zero_le_one, hx⟩)
  have h1c : ContinuousOn (H 1) S2 :=
    hH.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx => ⟨right_mem_Icc.mpr zero_le_one, hx⟩)
  have h0 := HasMV_pull_tau h0c (fun x hx => hnz 0 (left_mem_Icc.mpr zero_le_one) x hx)
  have h1 := HasMV_pull_tau h1c (fun x hx => hnz 1 (right_mem_Icc.mpr zero_le_one) x hx)
  obtain ⟨P, hPdeg, hP⟩ := deformation S2 Enz isCompact_S2 tau 2 isDeg_tau H hH
    (fun t ht x hx => ⟨hnz t ht x hx, tau_closed (H t x) (hnz t ht x hx)⟩)
  have hcob : HasMV (pull (H 1) tau - pull (H 0) tau) 0 := HasMV_coboundary hPdeg hP
  have hdiff : HasMV (pull (H 1) tau - pull (H 0) tau) (deg (H 1) - deg (H 0)) :=
    HasMV_sub h1 h0
  have heq := HasMV_unique hdiff hcob
  linarith

theorem deg_congr (g₁ g₂ : E → E) (hg : ContinuousOn g₁ S2)
    (hnz : ∀ x ∈ S2, g₁ x ≠ 0) (heq : ∀ x ∈ S2, g₁ x = g₂ x) :
    deg g₁ = deg g₂ := by
  have h1 := HasMV_pull_tau hg hnz
  have h2 : HasMV (pull g₂ tau) (deg g₁) :=
    HasMV_congr h1 fun l hl => by
      simp only [pull, list_map_congr_inside hl heq]
  exact (deg_eq_of_HasMV h2).symm

theorem deg_neg_domain (g : E → E) (hg : ContinuousOn g S2)
    (hnz : ∀ x ∈ S2, g x ≠ 0) :
    deg (fun x => g (-x)) = -deg g := by
  have h1 := HasMV_pull_tau hg hnz
  have h2 : HasMV (pull (fun x => g (-x)) tau) (-deg g) := by
    have heq : pull Neg.neg (pull g tau) = pull (fun x => g (-x)) tau :=
      pull_comp Neg.neg g tau
    rw [← heq]
    exact HasMV_neg_domain h1
  exact deg_eq_of_HasMV h2

theorem deg_odd_ne_zero (g : E → E) (hg : ContinuousOn g S2)
    (hnz : ∀ x ∈ S2, g x ≠ 0) (hodd : ∀ x ∈ S2, g (-x) = -g x) :
    deg g ≠ 0 := by
  let p (i : ℕ) (x : E) : Prop := positive i (g x)
  have hptau : pull g tau = tower p 3 := pull_tower g (fun i v => positive i v) 3
  have hp : ∀ i, ∀ x ∈ S2, p i (-x) ↔ ¬ p i x := fun i x hx => by
    unfold p
    rw [hodd x hx]
    exact sign_flip i (g x) (hnz x hx)
  have hcl : ∀ x ∈ S2, closedAt S2 x (tower p 3) := fun x hx => by
    rw [← hptau]
    exact (tau_closed (g x) (hnz x hx)).pull (hg x hx) (fun y hy => hnz y hy)
  obtain ⟨hc1, hm1, h01, h11⟩ := Hpos_contract
  obtain ⟨Ppos, hPpos_deg, hPpos⟩ := contract_deg3 isCompact_Hpos e2
    (sphContract e2) hc1 hm1 h01 h11 (tower p 3) (IsDeg.tower p 3)
    (fun x hx => (hcl x (Hpos_sub_S2 hx)).mono Hpos_sub_S2)
  let Pneg : Co E := tower p 2 - pull Neg.neg Ppos
  have hPneg_deg : IsDeg 2 Pneg := (IsDeg.tower p 2).sub (hPpos_deg.pull Neg.neg)
  have hPneg : ∀ x ∈ Hneg, nearList Hneg x (fun l => D Pneg l = tower p 3 l) := by
    intro x hx
    obtain ⟨U, hu, hxU, hU⟩ := (hPpos (-x) (neg_mapsTo_Hneg_Hpos hx)).pull
      continuous_neg.continuousWithinAt neg_mapsTo_Hneg_Hpos
    refine ⟨U, hu, hxU, fun l hl => ?_⟩
    have hlS2 : inside S2 l := fun y hy => Hneg_sub_S2 (hl y hy).2
    have htp := tower_pair p S2 Neg.neg hp 2 l hlS2
    have hdp := hU l hl
    change D (tower p 2 - pull Neg.neg Ppos) l = tower p 3 l
    rw [Dsub, Dpull, hdp]
    linarith
  have hGcl : ∀ x ∈ S1, closedAt S1 x (Ppos - Pneg) := fun x hx =>
    ((hPpos x (S1_sub_Hpos hx)).mono S1_sub_Hpos).combine
      ((hPneg x (S1_sub_Hneg hx)).mono S1_sub_Hneg) fun l h₁ h₂ => by
        rw [Dsub, h₁, h₂, sub_self]
  obtain ⟨hc3, hm3, h03, h13⟩ := Apos_contract
  obtain ⟨Qpos, hQpos_deg, hQpos⟩ := contract_deg2 isCompact_Apos e1 e1_mem_Apos
    (sphContract e1) hc3 hm3 h03 h13 (Ppos - Pneg) (hPpos_deg.sub hPneg_deg)
    (fun x hx => (hGcl x (Apos_sub_S1 hx)).mono Apos_sub_S1)
  let Qneg : Co E := -tower p 1 + pull Neg.neg Qpos
  have hQneg_deg : IsDeg 1 Qneg := (IsDeg.tower p 1).neg.add (hQpos_deg.pull Neg.neg)
  have hQneg : ∀ x ∈ Aneg, nearList Aneg x (fun l => D Qneg l = Ppos l - Pneg l) := by
    intro x hx
    obtain ⟨U, hu, hxU, hU⟩ := (hQpos (-x) (neg_mapsTo_Aneg_Apos hx)).pull
      continuous_neg.continuousWithinAt neg_mapsTo_Aneg_Apos
    refine ⟨U, hu, hxU, fun l hl => ?_⟩
    have hlS2 : inside S2 l := fun y hy => Aneg_sub_S2 (hl y hy).2
    have htp := tower_pair p S2 Neg.neg hp 1 l hlS2
    have hdq := hU l hl
    have hnn : (l.map Neg.neg).map Neg.neg = l := by
      rw [List.map_map]
      simp
    change D (-tower p 1 + pull Neg.neg Qpos) l = Ppos l - Pneg l
    rw [Dadd, Dneg, Dpull, hdq]
    simp only [Pneg, Pi.sub_apply, pull, hnn] at htp ⊢
    linarith
  let n : ℤ := (Qpos [e0] - Qneg [e0]) - (Qpos [-e0] - Qneg [-e0])
  have hmv : HasMV (pull g tau) n := by
    rw [hptau]
    exact ⟨Ppos, Pneg, Qpos, Qneg, hPpos_deg, hPneg_deg, hQpos_deg, hQneg_deg,
      hPpos, hPneg, hQpos, hQneg, rfl⟩
  rw [deg_eq_of_HasMV hmv]
  have hqn1 : Qneg [e0] = -tower p 1 [e0] + Qpos [-e0] := by
    simp [Qneg, pull]
  have hqn2 : Qneg [-e0] = -tower p 1 [-e0] + Qpos [e0] := by
    simp [Qneg, pull]
  classical
  have ht1 : ∀ x : E, tower p 1 [x] = if p 0 x then 1 else 0 := fun x => by
    simp [tower, cut, D]
  have hflip : p 0 (-e0) ↔ ¬ p 0 e0 := hp 0 e0 e0_mem_S2
  have hn_eq : n = 2 * (Qpos [e0] - Qpos [-e0]) + (tower p 1 [e0] - tower p 1 [-e0]) := by
    dsimp only [n]
    rw [hqn1, hqn2]
    ring
  rw [hn_eq, ht1 e0, ht1 (-e0)]
  by_cases h0 : p 0 e0
  · have h0' : ¬ p 0 (-e0) := fun h => hflip.mp h h0
    simp only [h0, h0', if_true, if_false]
    omega
  · have h0' : p 0 (-e0) := hflip.mpr h0
    simp only [h0, h0', if_true, if_false]
    omega

end DegHelper


namespace GL3Helper

open scoped Matrix

abbrev E := EuclideanSpace ℝ (Fin 3)

private lemma fin3_eq (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

private lemma dot3_comm (u v : Fin 3 → ℝ) : dot3 u v = dot3 v u := by
  simp only [dot3]
  ring

private lemma dot3_smul_left (a : ℝ) (u v : Fin 3 → ℝ) :
    dot3 (fun i => a * u i) v = a * dot3 u v := by
  simp only [dot3]
  ring

private lemma dot3_smul_right (a : ℝ) (u v : Fin 3 → ℝ) :
    dot3 u (fun i => a * v i) = a * dot3 u v := by
  simp only [dot3]
  ring

private lemma dot3_nonneg (u : Fin 3 → ℝ) : 0 ≤ dot3 u u := by
  unfold dot3
  nlinarith

private lemma dot3_eq_zero_iff (u : Fin 3 → ℝ) :
    dot3 u u = 0 ↔ u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0 := by
  unfold dot3
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith only [h]
  · rintro ⟨h0, h1, h2⟩
    simp [h0, h1, h2]

private lemma dot3_pos_of_ne_zero {u : Fin 3 → ℝ} (hu : u ≠ 0) : 0 < dot3 u u := by
  rcases lt_or_eq_of_le (dot3_nonneg u) with h | h
  · exact h
  · exfalso
    apply hu
    have ⟨h0, h1, h2⟩ := (dot3_eq_zero_iff u).mp h.symm
    ext i
    rcases fin3_eq i with rfl | rfl | rfl <;> assumption

private lemma inv_sqrt_sq_mul {d : ℝ} (hd : 0 < d) :
    (1 / Real.sqrt d) * (1 / Real.sqrt d) * d = 1 := by
  calc (1 / Real.sqrt d) * (1 / Real.sqrt d) * d
      = (1 / (Real.sqrt d * Real.sqrt d)) * d := by ring
    _ = (1 / d) * d := by rw [Real.mul_self_sqrt hd.le]
    _ = 1 := one_div_mul_cancel hd.ne'

private lemma dot3_normalize {v : Fin 3 → ℝ} (hv : 0 < dot3 v v) :
    dot3 (fun i => (1 / Real.sqrt (dot3 v v)) * v i)
      (fun i => (1 / Real.sqrt (dot3 v v)) * v i) = 1 := by
  rw [dot3_smul_left, dot3_smul_right, ← mul_assoc]
  exact inv_sqrt_sq_mul hv

private lemma mul_eq_one_comm_of_fin3 {A B : Matrix (Fin 3) (Fin 3) ℝ} (h : A * B = 1) :
    B * A = 1 := by
  have hdet : IsUnit A.det := by
    refine isUnit_iff_ne_zero.mpr fun h0 => ?_
    have h1 : (A * B).det = 1 := by rw [h, Matrix.det_one]
    rw [Matrix.det_mul, h0, zero_mul] at h1
    exact zero_ne_one h1
  have hB : B = A⁻¹ := by
    calc B = 1 * B := (Matrix.one_mul B).symm
      _ = (A⁻¹ * A) * B := by rw [Matrix.nonsing_inv_mul A hdet]
      _ = A⁻¹ * (A * B) := Matrix.mul_assoc A⁻¹ A B
      _ = A⁻¹ := by rw [h, Matrix.mul_one]
  rw [hB, Matrix.nonsing_inv_mul A hdet]

private lemma row_ne_zero_of_det_ne_zero {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.det ≠ 0)
    (i : Fin 3) : M i ≠ 0 := by
  intro hi
  apply hM
  rw [Matrix.det_fin_three]
  rcases fin3_eq i with rfl | rfl | rfl
  · have h0 : M 0 0 = 0 := congrFun hi 0
    have h1 : M 0 1 = 0 := congrFun hi 1
    have h2 : M 0 2 = 0 := congrFun hi 2
    simp [h0, h1, h2]
  · have h0 : M 1 0 = 0 := congrFun hi 0
    have h1 : M 1 1 = 0 := congrFun hi 1
    have h2 : M 1 2 = 0 := congrFun hi 2
    simp [h0, h1, h2]
  · have h0 : M 2 0 = 0 := congrFun hi 0
    have h1 : M 2 1 = 0 := congrFun hi 1
    have h2 : M 2 2 = 0 := congrFun hi 2
    simp [h0, h1, h2]

private lemma gram_schmidt_path (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : 0 < M.det) :
    ∃ (R : Matrix (Fin 3) (Fin 3) ℝ) (γ : ℝ → Matrix (Fin 3) (Fin 3) ℝ),
      Continuous γ ∧ γ 0 = M ∧ γ 1 = R ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (γ t).det) ∧
      R * Rᵀ = 1 ∧ R.det = 1 := by
  let r0 : Fin 3 → ℝ := M 0
  let r1 : Fin 3 → ℝ := M 1
  let r2 : Fin 3 → ℝ := M 2
  have hd0 : 0 < dot3 r0 r0 := dot3_pos_of_ne_zero (row_ne_zero_of_det_ne_zero hM.ne' 0)
  let α : ℝ := dot3 r1 r0 / dot3 r0 r0
  let u1 : Fin 3 → ℝ := fun j => r1 j - α * r0 j
  have hu1_r0 : dot3 u1 r0 = 0 := by
    have hstep : dot3 u1 r0 = dot3 r1 r0 - α * dot3 r0 r0 := by
      simp only [dot3, u1]
      ring
    rw [hstep]
    simp only [α, div_mul_cancel₀ _ hd0.ne', sub_self]
  let E1 : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; -α, 1, 0; 0, 0, 1]
  have hE1_det : E1.det = 1 := by
    simp [E1, Matrix.det_fin_three]
  have hM1_det : (E1 * M).det ≠ 0 := by
    rw [Matrix.det_mul, hE1_det, one_mul]
    exact hM.ne'
  have hM1_row1 : (E1 * M) 1 = u1 := by
    ext j
    simp [E1, u1, r0, r1, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  have hd1 : 0 < dot3 u1 u1 := by
    rw [← hM1_row1]
    exact dot3_pos_of_ne_zero (row_ne_zero_of_det_ne_zero hM1_det 1)
  let β : ℝ := dot3 r2 r0 / dot3 r0 r0
  let c2 : ℝ := dot3 r2 u1 / dot3 u1 u1
  let u2 : Fin 3 → ℝ := fun j => r2 j - β * r0 j - c2 * u1 j
  have hu2_r0 : dot3 u2 r0 = 0 := by
    have hstep : dot3 u2 r0 = dot3 r2 r0 - β * dot3 r0 r0 - c2 * dot3 u1 r0 := by
      simp only [dot3, u2]
      ring
    rw [hstep, hu1_r0]
    simp only [β, div_mul_cancel₀ _ hd0.ne', mul_zero, sub_self]
  have hu2_u1 : dot3 u2 u1 = 0 := by
    have hstep : dot3 u2 u1 = dot3 r2 u1 - β * dot3 u1 r0 - c2 * dot3 u1 u1 := by
      simp only [dot3, u2]
      ring
    rw [hstep, hu1_r0]
    simp only [c2, div_mul_cancel₀ _ hd1.ne', mul_zero, sub_zero, sub_self]
  let L : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t =>
    !![1, 0, 0; -t * α, 1, 0; t * (c2 * α - β), -t * c2, 1]
  have hL_det : ∀ t, (L t).det = 1 := by
    intro t
    simp [L, Matrix.det_fin_three]
  have hL0 : L 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L]
  have hLM_row0 : (L 1 * M) 0 = r0 := by
    ext j
    simp [L, r0, Matrix.mul_apply, Fin.sum_univ_three]
  have hLM_row1 : (L 1 * M) 1 = u1 := by
    ext j
    simp [L, u1, r0, r1, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  have hLM_row2 : (L 1 * M) 2 = u2 := by
    ext j
    simp [L, u2, u1, r0, r1, r2, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  have hM2_det : (L 1 * M).det ≠ 0 := by
    rw [Matrix.det_mul, hL_det 1, one_mul]
    exact hM.ne'
  have hd2 : 0 < dot3 u2 u2 := by
    rw [← hLM_row2]
    exact dot3_pos_of_ne_zero (row_ne_zero_of_det_ne_zero hM2_det 2)
  let s : Fin 3 → ℝ :=
    ![1 / Real.sqrt (dot3 r0 r0), 1 / Real.sqrt (dot3 u1 u1), 1 / Real.sqrt (dot3 u2 u2)]
  have hs_pos : ∀ i, 0 < s i := by
    intro i
    rcases fin3_eq i with rfl | rfl | rfl
    · exact div_pos one_pos (Real.sqrt_pos.mpr hd0)
    · exact div_pos one_pos (Real.sqrt_pos.mpr hd1)
    · exact div_pos one_pos (Real.sqrt_pos.mpr hd2)
  let D : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t =>
    Matrix.diagonal (fun i => (1 - t) + t * s i)
  have hD0 : D 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D]
  let γ : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t => D t * (L t * M)
  have hγ_det : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (γ t).det := by
    intro t ht
    simp only [γ, Matrix.det_mul, hL_det, one_mul, D, Matrix.det_diagonal]
    have hprod : 0 < ∏ i : Fin 3, ((1 - t) + t * s i) := by
      refine Finset.prod_pos fun i _ => ?_
      have hsi := hs_pos i
      rcases le_total (s i) 1 with hle | hle <;> nlinarith only [ht.1, ht.2, hsi, hle]
    exact mul_pos hprod hM
  have horth : γ 1 * (γ 1)ᵀ = 1 := by
    ext i j
    have hrow : ∀ k l, γ 1 k l = s k * (L 1 * M) k l := by
      intro k l
      simp [γ, D, Matrix.diagonal_mul]
    have hentry : (γ 1 * (γ 1)ᵀ) i j = s i * s j * dot3 ((L 1 * M) i) ((L 1 * M) j) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hrow, dot3, Fin.sum_univ_three]
      ring
    rw [hentry]
    rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl
    · rw [Matrix.one_apply_eq, hLM_row0]
      exact inv_sqrt_sq_mul hd0
    · rw [Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1), hLM_row0, hLM_row1, dot3_comm,
        hu1_r0, mul_zero]
    · rw [Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 2), hLM_row0, hLM_row2, dot3_comm,
        hu2_r0, mul_zero]
    · rw [Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 0), hLM_row0, hLM_row1, hu1_r0, mul_zero]
    · rw [Matrix.one_apply_eq, hLM_row1]
      exact inv_sqrt_sq_mul hd1
    · rw [Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 2), hLM_row1, hLM_row2, dot3_comm,
        hu2_u1, mul_zero]
    · rw [Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 0), hLM_row0, hLM_row2, hu2_r0, mul_zero]
    · rw [Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 1), hLM_row1, hLM_row2, hu2_u1, mul_zero]
    · rw [Matrix.one_apply_eq, hLM_row2]
      exact inv_sqrt_sq_mul hd2
  refine ⟨γ 1, γ, ?_, ?_, rfl, hγ_det, horth, ?_⟩
  · have hD_cont : Continuous D := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      by_cases hij : i = j
      · subst hij
        simp only [D, Matrix.diagonal_apply_eq]
        fun_prop
      · simp only [D, Matrix.diagonal_apply_ne _ hij]
        exact continuous_const
    have hL_cont : Continuous L := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      fin_cases i <;> fin_cases j <;> simp [L] <;> fun_prop
    exact hD_cont.matrix_mul (hL_cont.matrix_mul continuous_const)
  · simp [γ, hD0, hL0]
  · have hpos : 0 < (γ 1).det := hγ_det 1 ⟨zero_le_one, le_rfl⟩
    have hmul : (γ 1 * (γ 1)ᵀ).det = 1 := by rw [horth, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_transpose] at hmul
    nlinarith only [hpos, hmul]

private lemma exists_cos_sin_eq {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = c ∧ Real.sin θ = s := by
  have hc1 : -1 ≤ c := by nlinarith only [h]
  have hc2 : c ≤ 1 := by nlinarith only [h]
  have hsq : 1 - c ^ 2 = s ^ 2 := by linarith only [h]
  by_cases hs : 0 ≤ s
  · refine ⟨Real.arccos c, Real.cos_arccos hc1 hc2, ?_⟩
    rw [Real.sin_arccos, hsq, Real.sqrt_sq hs]
  · refine ⟨-Real.arccos c, ?_, ?_⟩
    · rw [Real.cos_neg, Real.cos_arccos hc1 hc2]
    · rw [Real.sin_neg, Real.sin_arccos, hsq, Real.sqrt_sq_eq_abs, abs_of_neg (lt_of_not_ge hs)]
      ring

private noncomputable def rotMat (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, Real.cos θ, -Real.sin θ; 0, Real.sin θ, Real.cos θ]

private lemma continuous_rotMat : Continuous rotMat := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [rotMat] <;> fun_prop

private lemma det_rotMat (θ : ℝ) : (rotMat θ).det = 1 := by
  simp [rotMat, Matrix.det_fin_three]
  nlinarith only [Real.sin_sq_add_cos_sq θ]

private lemma rotMat_zero : rotMat 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMat]

private lemma so3_path_to_one (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hR_orth : R * Rᵀ = 1) (hR_det : R.det = 1) :
    ∃ γ : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
      Continuous γ ∧ γ 0 = R ∧ γ 1 = 1 ∧ ∀ t : ℝ, (γ t).det = 1 := by
  have hR_orth' : Rᵀ * R = 1 := mul_eq_one_comm_of_fin3 hR_orth
  have hdet_sub : (R - 1).det = 0 := by
    have h1 : R - 1 = R * (1 - Rᵀ) := by
      rw [mul_sub, mul_one, hR_orth]
    have h2 : (R - 1).det = -(R - 1).det := by
      calc (R - 1).det
          = (R * (1 - Rᵀ)).det := by rw [h1]
        _ = R.det * (1 - Rᵀ).det := Matrix.det_mul R (1 - Rᵀ)
        _ = (1 - Rᵀ).det := by rw [hR_det, one_mul]
        _ = ((1 - R)ᵀ).det := by rw [Matrix.transpose_sub, Matrix.transpose_one]
        _ = (1 - R).det := Matrix.det_transpose (1 - R)
        _ = (-(R - 1)).det := by rw [neg_sub]
        _ = (-1) ^ Fintype.card (Fin 3) * (R - 1).det := Matrix.det_neg (R - 1)
        _ = -(R - 1).det := by norm_num
    linarith only [h2]
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet_sub
  have hv_fix : R *ᵥ v = v := by
    have hsub : (R - 1) *ᵥ v = R *ᵥ v - v := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [hsub] at hv_zero
    exact sub_eq_zero.mp hv_zero
  have hdv : 0 < dot3 v v := dot3_pos_of_ne_zero hv_ne
  let u : Fin 3 → ℝ := fun i => (1 / Real.sqrt (dot3 v v)) * v i
  have hu_norm : dot3 u u = 1 := dot3_normalize hdv
  have hu_fix : R *ᵥ u = u := by
    have hu_smul : u = (1 / Real.sqrt (dot3 v v)) • v := rfl
    rw [hu_smul, Matrix.mulVec_smul, hv_fix]
  have hp : ∃ p : Fin 3 → ℝ, dot3 p u = 0 ∧ 0 < dot3 p p := by
    by_cases h : 0 < u 0 ^ 2 + u 1 ^ 2
    · refine ⟨![-u 1, u 0, 0], ?_, ?_⟩
      · simp [dot3]; ring
      · simp [dot3]; linarith only [h]
    · refine ⟨![1, 0, 0], ?_, ?_⟩
      · have h0 : u 0 = 0 := by nlinarith only [h]
        simp [dot3, h0]
      · simp [dot3]
  obtain ⟨p, hpu, hdp⟩ := hp
  let w1 : Fin 3 → ℝ := fun i => (1 / Real.sqrt (dot3 p p)) * p i
  have hw1_norm : dot3 w1 w1 = 1 := dot3_normalize hdp
  have hu_w1 : dot3 u w1 = 0 := by
    rw [dot3_smul_right, dot3_comm u p, hpu, mul_zero]
  let w2 : Fin 3 → ℝ :=
    ![u 1 * w1 2 - u 2 * w1 1, u 2 * w1 0 - u 0 * w1 2, u 0 * w1 1 - u 1 * w1 0]
  have hu_w2 : dot3 u w2 = 0 := by
    simp only [dot3, w2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have hw1_w2 : dot3 w1 w2 = 0 := by
    simp only [dot3, w2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have hw2_norm : dot3 w2 w2 = 1 := by
    have hlag : dot3 w2 w2 = dot3 u u * dot3 w1 w1 - (dot3 u w1) ^ 2 := by
      simp only [dot3, w2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    rw [hlag, hu_norm, hw1_norm, hu_w1]
    ring
  let Q : Matrix (Fin 3) (Fin 3) ℝ := (Matrix.of ![u, w1, w2])ᵀ
  have hQ_orth' : Qᵀ * Q = 1 := by
    ext i j
    have hentry : (Qᵀ * Q) i j = dot3 (![u, w1, w2] i) (![u, w1, w2] j) := by
      simp only [Q, Matrix.transpose_transpose, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.of_apply, dot3, Fin.sum_univ_three]
    rw [hentry]
    rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl
    · simpa using hu_norm
    · simpa using hu_w1
    · simpa using hu_w2
    · rw [Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 0)]
      change dot3 w1 u = 0
      rw [dot3_comm, hu_w1]
    · simpa using hw1_norm
    · simpa using hw1_w2
    · rw [Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 0)]
      change dot3 w2 u = 0
      rw [dot3_comm, hu_w2]
    · rw [Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 1)]
      change dot3 w2 w1 = 0
      rw [dot3_comm, hw1_w2]
    · simpa using hw2_norm
  have hQ_orth : Q * Qᵀ = 1 := mul_eq_one_comm_of_fin3 hQ_orth'
  have hQ_det : Q.det = 1 := by
    rw [show Q.det = (Matrix.of ![u, w1, w2]).det by simp [Q, Matrix.det_transpose]]
    have hdet_eq : (Matrix.of ![u, w1, w2]).det = dot3 w2 w2 := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, dot3, w2,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    rw [hdet_eq, hw2_norm]
  let D : Matrix (Fin 3) (Fin 3) ℝ := Qᵀ * R * Q
  have hD_orth' : Dᵀ * D = 1 := by
    calc Dᵀ * D
        = Qᵀ * Rᵀ * Q * (Qᵀ * R * Q) := by
          simp [D, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Qᵀ * Rᵀ * (Q * Qᵀ) * R * Q := by simp [Matrix.mul_assoc]
      _ = Qᵀ * (Rᵀ * R) * Q := by rw [hQ_orth, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = Qᵀ * Q := by rw [hR_orth', Matrix.mul_one]
      _ = 1 := hQ_orth'
  have hD_orth : D * Dᵀ = 1 := mul_eq_one_comm_of_fin3 hD_orth'
  have hD_det : D.det = 1 := by
    simp [D, Matrix.det_mul, Matrix.det_transpose, hQ_det, hR_det]
  have hQ_e0 : Q *ᵥ ![1, 0, 0] = u := by
    ext i
    simp [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hD_e0 : D *ᵥ ![1, 0, 0] = ![1, 0, 0] := by
    calc D *ᵥ ![1, 0, 0]
        = (Qᵀ * (R * Q)) *ᵥ ![1, 0, 0] := by simp only [D, Matrix.mul_assoc]
      _ = Qᵀ *ᵥ ((R * Q) *ᵥ ![1, 0, 0]) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = Qᵀ *ᵥ (R *ᵥ (Q *ᵥ ![1, 0, 0])) := by rw [← Matrix.mulVec_mulVec]
      _ = Qᵀ *ᵥ (R *ᵥ u) := by rw [hQ_e0]
      _ = Qᵀ *ᵥ u := by rw [hu_fix]
      _ = Qᵀ *ᵥ (Q *ᵥ ![1, 0, 0]) := by rw [hQ_e0]
      _ = (Qᵀ * Q) *ᵥ ![1, 0, 0] := Matrix.mulVec_mulVec _ _ _
      _ = ![1, 0, 0] := by rw [hQ_orth', Matrix.one_mulVec]
  have hD00 : D 0 0 = 1 := by
    have h := congrFun hD_e0 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h
  have hD10 : D 1 0 = 0 := by
    have h := congrFun hD_e0 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h
  have hD20 : D 2 0 = 0 := by
    have h := congrFun hD_e0 2
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h
  have hD_row0 : D 0 1 ^ 2 + D 0 2 ^ 2 = 0 := by
    have h := congrFun (congrFun hD_orth 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
      Fin.sum_univ_three, hD00] at h
    linear_combination h
  have hD01 : D 0 1 = 0 := by nlinarith only [hD_row0]
  have hD02 : D 0 2 = 0 := by nlinarith only [hD_row0]
  let c : ℝ := D 1 1
  let s : ℝ := D 2 1
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have h := congrFun (congrFun hD_orth' 1) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
      Fin.sum_univ_three, hD01] at h
    change D 1 1 ^ 2 + D 2 1 ^ 2 = 1
    linear_combination h
  have hcol12 : c * D 1 2 + s * D 2 2 = 0 := by
    have h := congrFun (congrFun hD_orth' 1) 2
    simp only [Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 2),
      Fin.sum_univ_three, hD01, hD02] at h
    change D 1 1 * D 1 2 + D 2 1 * D 2 2 = 0
    linear_combination h
  have hdet2 : c * D 2 2 - s * D 1 2 = 1 := by
    have h := hD_det
    rw [Matrix.det_fin_three, hD00, hD01, hD02, hD10, hD20] at h
    change D 1 1 * D 2 2 - D 2 1 * D 1 2 = 1
    linear_combination h
  have hD22 : D 2 2 = c := by
    have h1 : (c ^ 2 + s ^ 2) * D 2 2 =
        c * (c * D 2 2 - s * D 1 2) + s * (c * D 1 2 + s * D 2 2) := by
      ring
    rw [hcs, hdet2, hcol12] at h1
    linarith only [h1]
  have hD12 : D 1 2 = -s := by
    have h1 : (c ^ 2 + s ^ 2) * D 1 2 =
        c * (c * D 1 2 + s * D 2 2) - s * (c * D 2 2 - s * D 1 2) := by
      ring
    rw [hcs, hdet2, hcol12] at h1
    linarith only [h1]
  obtain ⟨θ, hcos, hsin⟩ := exists_cos_sin_eq hcs
  have hD_eq : D = rotMat θ := by
    ext i j
    rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl
    · simp [rotMat, hD00]
    · simp [rotMat, hD01]
    · simp [rotMat, hD02]
    · simp [rotMat, hD10]
    · simp [rotMat, hcos, c]
    · simp [rotMat, hD12, hsin, s]
    · simp [rotMat, hD20]
    · simp [rotMat, hsin, s]
    · simp [rotMat, hD22, hcos, c]
  refine ⟨fun t => Q * rotMat ((1 - t) * θ) * Qᵀ, ?_, ?_, ?_, ?_⟩
  · have hcont : Continuous (fun t : ℝ => rotMat ((1 - t) * θ)) :=
      continuous_rotMat.comp ((continuous_const.sub continuous_id).mul continuous_const)
    exact (continuous_const.matrix_mul hcont).matrix_mul continuous_const
  · simp only [sub_zero, one_mul, ← hD_eq]
    calc Q * D * Qᵀ
        = (Q * Qᵀ) * R * (Q * Qᵀ) := by simp [D, Matrix.mul_assoc]
      _ = R := by rw [hQ_orth, Matrix.one_mul, Matrix.mul_one]
  · simp [rotMat_zero, hQ_orth]
  · intro t
    simp [Matrix.det_mul, Matrix.det_transpose, hQ_det, det_rotMat]

private lemma matrix_path_pos (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : 0 < M.det) :
    ∃ γ : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
      Continuous γ ∧ γ 0 = M ∧ γ 1 = 1 ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (γ t).det := by
  obtain ⟨R, γ1, hγ1_cont, hγ1_0, hγ1_1, hγ1_det, hR_orth, hR_det⟩ := gram_schmidt_path M hM
  obtain ⟨γ2, hγ2_cont, hγ2_0, hγ2_1, hγ2_det⟩ := so3_path_to_one R hR_orth hR_det
  refine ⟨fun t => if t ≤ (1 : ℝ) / 2 then γ1 (2 * t) else γ2 (2 * t - 1), ?_, ?_, ?_, ?_⟩
  · refine Continuous.if_le (hγ1_cont.comp (continuous_const.mul continuous_id))
      (hγ2_cont.comp ((continuous_const.mul continuous_id).sub continuous_const))
      continuous_id continuous_const ?_
    intro t ht
    have h1 : 2 * t = 1 := by linarith only [ht]
    rw [h1, sub_self, hγ1_1, hγ2_0]
  · norm_num [hγ1_0]
  · norm_num [hγ2_1]
  · intro t ht
    dsimp only
    by_cases h : t ≤ (1 : ℝ) / 2
    · rw [if_pos h]
      exact hγ1_det (2 * t) ⟨by linarith only [ht.1], by linarith only [h]⟩
    · rw [if_neg h]
      rw [hγ2_det (2 * t - 1)]
      exact one_pos

private noncomputable def matToCLM : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] (E →L[ℝ] E) where
  toFun M :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
      ((Matrix.toLin' M).toContinuousLinearMap.comp
        (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap)
  map_add' M N := by
    ext x
    simp [map_add]
  map_smul' r M := by
    ext x
    simp [map_smul]

private lemma det_matToCLM (M : Matrix (Fin 3) (Fin 3) ℝ) :
    ContinuousLinearMap.det (matToCLM M) = M.det := by
  let e : E ≃ₗ[ℝ] (Fin 3 → ℝ) := (EuclideanSpace.equiv (Fin 3) ℝ).toLinearEquiv
  let b : Module.Basis (Fin 3) ℝ E := (Pi.basisFun ℝ (Fin 3)).map e.symm
  have hmat : LinearMap.toMatrix b b (matToCLM M : E →ₗ[ℝ] E) = M := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    have hsingle : (EuclideanSpace.equiv (Fin 3) ℝ) (PiLp.single 2 j (1 : ℝ)) = Pi.single j 1 := by
      ext k
      simp [PiLp.single_apply, Pi.single_apply]
    simp [b, e, matToCLM, hsingle]
  change LinearMap.det (matToCLM M : E →ₗ[ℝ] E) = M.det
  rw [← LinearMap.det_toMatrix b, hmat]

theorem gl3_path_pos (L : E →L[ℝ] E) (hdet : 0 < ContinuousLinearMap.det L) :
    ∃ γ : ℝ → (E →L[ℝ] E),
      Continuous γ ∧ γ 0 = L ∧ γ 1 = ContinuousLinearMap.id ℝ E ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ContinuousLinearMap.det (γ t) ≠ 0 := by
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    LinearMap.toMatrix' (e.toLinearMap.comp (L.toLinearMap.comp e.symm.toLinearMap))
  have hLM : matToCLM M = L := by
    ext x
    simp [matToCLM, M, e]
  have hM_det : 0 < M.det := by
    rw [← det_matToCLM M, hLM]
    exact hdet
  obtain ⟨γM, hγM_cont, hγM_0, hγM_1, hγM_det⟩ := matrix_path_pos M hM_det
  refine ⟨fun t => matToCLM (γM t), ?_, ?_, ?_, ?_⟩
  · exact (LinearMap.continuous_of_finiteDimensional matToCLM).comp hγM_cont
  · simp only [hγM_0, hLM]
  · simp only [hγM_1]
    ext x
    simp [matToCLM]
  · intro t ht
    rw [det_matToCLM]
    exact (hγM_det t ht).ne'

theorem gl3_path_neg (L : E →L[ℝ] E) (hdet : ContinuousLinearMap.det L < 0) :
    ∃ γ : ℝ → (E →L[ℝ] E),
      Continuous γ ∧ γ 0 = L ∧ γ 1 = -ContinuousLinearMap.id ℝ E ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ContinuousLinearMap.det (γ t) ≠ 0 := by
  have hdet_neg : ∀ f : E →L[ℝ] E, ContinuousLinearMap.det (-f) = -ContinuousLinearMap.det f := by
    intro f
    let e := EuclideanSpace.equiv (Fin 3) ℝ
    let M : Matrix (Fin 3) (Fin 3) ℝ :=
      LinearMap.toMatrix' (e.toLinearMap.comp (f.toLinearMap.comp e.symm.toLinearMap))
    have hfM : matToCLM M = f := by
      ext x
      simp [matToCLM, M, e]
    have hneg : -f = matToCLM (-M) := by
      rw [map_neg, hfM]
    rw [hneg, det_matToCLM, ← hfM, det_matToCLM, Matrix.det_neg]
    norm_num
  have hpos : 0 < ContinuousLinearMap.det (-L) := by
    rw [hdet_neg L]
    linarith only [hdet]
  obtain ⟨γ, hγ_cont, hγ_0, hγ_1, hγ_det⟩ := gl3_path_pos (-L) hpos
  refine ⟨fun t => -(γ t), hγ_cont.neg, ?_, ?_, ?_⟩
  · simp only [hγ_0, neg_neg]
  · simp only [hγ_1]
  · intro t ht
    rw [hdet_neg]
    exact neg_ne_zero.mpr (hγ_det t ht)

end GL3Helper

namespace OrientBridge

open Manifold Set Filter Topology Metric
open scoped BigOperators ContDiff Manifold Classical

abbrev E := EuclideanSpace ℝ (Fin 3)

/-! 1. Local degree of continuous injections on open sets in E -/

noncomputable def locDeg (f : E → E) (U : Set E) (a : E) : ℤ :=
  if h : ∃ r : ℝ, 0 < r ∧ closedBall a r ⊆ U then
    DegHelper.deg (fun x => f (a + (Classical.choose h) • x) - f a)
  else 0

lemma exists_closedBall_sub {U : Set E} {a : E} (hU : IsOpen U) (ha : a ∈ U) :
    ∃ r : ℝ, 0 < r ∧ closedBall a r ⊆ U := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU a ha
  refine ⟨r / 2, half_pos hr, fun x hx => hsub ?_⟩
  rw [mem_ball]
  rw [mem_closedBall] at hx
  linarith

lemma convex_pos {r₀ r t : ℝ} (hr₀ : 0 < r₀) (hr : 0 < r) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < (1 - t) * r₀ + t * r := by
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · linarith
  · nlinarith

lemma locDeg_eq_deg {f : E → E} {U : Set E} {a : E} {r : ℝ}
    (hf : ContinuousOn f U) (hinj : InjOn f U)
    (hr : 0 < r) (hsub : closedBall a r ⊆ U) :
    locDeg f U a = DegHelper.deg (fun x => f (a + r • x) - f a) := by
  have hex : ∃ r' : ℝ, 0 < r' ∧ closedBall a r' ⊆ U := ⟨r, hr, hsub⟩
  rw [locDeg, dif_pos hex]
  set r₀ := Classical.choose hex
  have hr₀ : 0 < r₀ := (Classical.choose_spec hex).1
  have hsub₀ : closedBall a r₀ ⊆ U := (Classical.choose_spec hex).2
  let H : ℝ → E → E := fun t x => f (a + ((1 - t) * r₀ + t * r) • x) - f a
  have hmem : ∀ p : ℝ × E, p ∈ Icc (0 : ℝ) 1 ×ˢ DegHelper.S2 →
      a + ((1 - p.1) * r₀ + p.1 * r) • p.2 ∈ U := by
    rintro ⟨t, x⟩ ⟨⟨ht0, ht1⟩, hx⟩
    have hx1 : ‖x‖ = 1 := hx
    have hs_pos : 0 < (1 - t) * r₀ + t * r := convex_pos hr₀ hr ht0 ht1
    rcases le_total r₀ r with hle | hle
    · apply hsub
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hs_pos.le, hx1, mul_one]
      nlinarith
    · apply hsub₀
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hs_pos.le, hx1, mul_one]
      nlinarith
  have hHcont : ContinuousOn (Function.uncurry H) (Icc (0 : ℝ) 1 ×ˢ DegHelper.S2) := by
    have hmap : Continuous (fun p : ℝ × E => a + ((1 - p.1) * r₀ + p.1 * r) • p.2) := by
      fun_prop
    exact (hf.comp hmap.continuousOn hmem).sub continuousOn_const
  have hHnz : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ DegHelper.S2, H t x ≠ 0 := by
    intro t ht x hx heq
    have hx1 : ‖x‖ = 1 := hx
    have hs_pos : 0 < (1 - t) * r₀ + t * r := convex_pos hr₀ hr ht.1 ht.2
    have haU : a ∈ U := hsub (mem_closedBall_self hr.le)
    have hpt : a + ((1 - t) * r₀ + t * r) • x = a :=
      hinj (hmem (t, x) ⟨ht, hx⟩) haU (sub_eq_zero.mp heq)
    have hsm : ((1 - t) * r₀ + t * r) • x = 0 := by simpa using hpt
    rcases smul_eq_zero.mp hsm with h0 | hx0
    · linarith
    · rw [hx0, norm_zero] at hx1; norm_num at hx1
  have hdeg := DegHelper.deg_homotopy H hHcont hHnz
  have h0 : H 0 = fun x => f (a + r₀ • x) - f a := by ext x; simp [H]
  have h1 : H 1 = fun x => f (a + r • x) - f a := by ext x; simp [H]
  rwa [h0, h1] at hdeg

lemma locDeg_ne_zero {f : E → E} {U : Set E} {a : E}
    (hU : IsOpen U) (ha : a ∈ U) (hf : ContinuousOn f U) (hinj : InjOn f U) :
    locDeg f U a ≠ 0 := by
  obtain ⟨r, hr, hsub⟩ := exists_closedBall_sub hU ha
  rw [locDeg_eq_deg hf hinj hr hsub]
  let H : ℝ → E → E := fun t x => f (a + r • x) - f (a - (t * r) • x)
  have hmem1 : ∀ p : ℝ × E, p ∈ Icc (0 : ℝ) 1 ×ˢ DegHelper.S2 → a + r • p.2 ∈ U := by
    rintro ⟨t, x⟩ ⟨_, hx⟩
    apply hsub
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr.le, show ‖x‖ = 1 from hx, mul_one]
  have hmem2 : ∀ p : ℝ × E, p ∈ Icc (0 : ℝ) 1 ×ˢ DegHelper.S2 → a - (p.1 * r) • p.2 ∈ U := by
    rintro ⟨t, x⟩ ⟨⟨ht0, ht1⟩, hx⟩
    apply hsub
    rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg (mul_nonneg ht0 hr.le), show ‖x‖ = 1 from hx, mul_one]
    nlinarith
  have hHcont : ContinuousOn (Function.uncurry H) (Icc (0 : ℝ) 1 ×ˢ DegHelper.S2) := by
    have h1 : Continuous (fun p : ℝ × E => a + r • p.2) := by fun_prop
    have h2 : Continuous (fun p : ℝ × E => a - (p.1 * r) • p.2) := by fun_prop
    exact (hf.comp h1.continuousOn hmem1).sub (hf.comp h2.continuousOn hmem2)
  have hHnz : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ DegHelper.S2, H t x ≠ 0 := by
    intro t ht x hx heq
    have hpt : a + r • x = a - (t * r) • x :=
      hinj (hmem1 (t, x) ⟨ht, hx⟩) (hmem2 (t, x) ⟨ht, hx⟩) (sub_eq_zero.mp heq)
    have hsm : ((1 + t) * r) • x = 0 := by
      rw [add_mul, one_mul, add_smul]
      calc r • x + (t * r) • x = (a + r • x) - (a - (t * r) • x) := by abel
      _ = 0 := sub_eq_zero.mpr hpt
    rcases smul_eq_zero.mp hsm with h0 | hx0
    · nlinarith [ht.1]
    · have hx1 : ‖x‖ = 1 := hx
      rw [hx0, norm_zero] at hx1; norm_num at hx1
  have hdeg := DegHelper.deg_homotopy H hHcont hHnz
  have h0 : H 0 = fun x => f (a + r • x) - f a := by ext x; simp [H]
  rw [h0] at hdeg
  rw [hdeg]
  have h1c : ContinuousOn (H 1) DegHelper.S2 := by
    have h1 : Continuous (fun x : E => a + r • x) := continuous_const.add (continuous_id.const_smul r)
    have h2 : Continuous (fun x : E => a - (1 * r) • x) :=
      continuous_const.sub (continuous_id.const_smul (1 * r))
    exact (hf.comp h1.continuousOn (fun x hx => hmem1 (1, x) ⟨right_mem_Icc.mpr zero_le_one, hx⟩)).sub
      (hf.comp h2.continuousOn (fun x hx => hmem2 (1, x) ⟨right_mem_Icc.mpr zero_le_one, hx⟩))
  have h1nz : ∀ x ∈ DegHelper.S2, H 1 x ≠ 0 :=
    fun x hx => hHnz 1 (right_mem_Icc.mpr zero_le_one) x hx
  have h1odd : ∀ x ∈ DegHelper.S2, H 1 (-x) = -(H 1 x) := by
    intro x _
    have h1 : a + r • (-x) = a - (1 * r) • x := by rw [one_mul, smul_neg, ← sub_eq_add_neg]
    have h2 : a - (1 * r) • (-x) = a + r • x := by rw [one_mul, smul_neg, sub_neg_eq_add]
    dsimp only [H]
    rw [h1, h2, neg_sub]
  exact DegHelper.deg_odd_ne_zero (H 1) h1c h1nz h1odd

lemma locDeg_congr_open {f₁ f₂ : E → E} {U₁ U₂ : Set E} {a : E}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (ha₁ : a ∈ U₁) (ha₂ : a ∈ U₂)
    (hf₁ : ContinuousOn f₁ U₁) (hi₁ : InjOn f₁ U₁)
    (hf₂ : ContinuousOn f₂ U₂) (hi₂ : InjOn f₂ U₂)
    (heq : ∀ x ∈ U₁ ∩ U₂, f₁ x = f₂ x) :
    locDeg f₁ U₁ a = locDeg f₂ U₂ a := by
  obtain ⟨r, hr, hsub⟩ := exists_closedBall_sub (hU₁.inter hU₂) ⟨ha₁, ha₂⟩
  have hsub1 : closedBall a r ⊆ U₁ := hsub.trans inter_subset_left
  have hsub2 : closedBall a r ⊆ U₂ := hsub.trans inter_subset_right
  rw [locDeg_eq_deg hf₁ hi₁ hr hsub1, locDeg_eq_deg hf₂ hi₂ hr hsub2]
  apply DegHelper.deg_congr
  · have hmap : Continuous (fun x : E => a + r • x) := by fun_prop
    exact (hf₁.comp hmap.continuousOn (fun x hx => hsub1 (by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr.le, show ‖x‖ = 1 from hx, mul_one]))).sub continuousOn_const
  · intro x hx h0
    have hpt : a + r • x = a := hi₁ (hsub1 (by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr.le, show ‖x‖ = 1 from hx, mul_one]))
      ha₁ (sub_eq_zero.mp h0)
    have hsm : r • x = 0 := by simpa using hpt
    rcases smul_eq_zero.mp hsm with h | h
    · linarith
    · have hx1 : ‖x‖ = 1 := hx
      rw [h, norm_zero] at hx1; norm_num at hx1
  · intro x hx
    have hpt : a + r • x ∈ U₁ ∩ U₂ := hsub (by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr.le, show ‖x‖ = 1 from hx, mul_one])
    rw [heq _ hpt, heq _ ⟨ha₁, ha₂⟩]

lemma locDeg_locally_const {f : E → E} {U : Set E} {a : E}
    (hU : IsOpen U) (ha : a ∈ U) (hf : ContinuousOn f U) (hinj : InjOn f U) :
    ∀ᶠ b in 𝓝 a, locDeg f U b = locDeg f U a := by
  obtain ⟨R, hR, hsubR⟩ := exists_closedBall_sub hU ha
  set r := R / 2 with hr_def
  have hr : 0 < r := half_pos hR
  filter_upwards [Metric.ball_mem_nhds a hr] with b hb
  rw [mem_ball, dist_eq_norm] at hb
  have hsub_b : closedBall b r ⊆ U := by
    intro y hy
    apply hsubR
    rw [mem_closedBall, dist_eq_norm] at hy ⊢
    calc ‖y - a‖ = ‖(y - b) + (b - a)‖ := by abel_nf
    _ ≤ ‖y - b‖ + ‖b - a‖ := norm_add_le _ _
    _ ≤ r + r := by linarith
    _ = R := by rw [hr_def]; ring
  have hsub_a : closedBall a r ⊆ U := (closedBall_subset_closedBall (by linarith : r ≤ R)).trans hsubR
  rw [locDeg_eq_deg hf hinj hr hsub_b, locDeg_eq_deg hf hinj hr hsub_a]
  let c : ℝ → E := fun t => (1 - t) • b + t • a
  let H : ℝ → E → E := fun t x => f (c t + r • x) - f (c t)
  have hc_mem : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ closedBall a r := by
    intro t ⟨ht0, ht1⟩
    rw [mem_closedBall, dist_eq_norm]
    have heq : c t - a = (1 - t) • (b - a) := by
      simp only [c, smul_sub, sub_smul, one_smul]; abel
    rw [heq, norm_smul, Real.norm_of_nonneg (by linarith)]
    nlinarith [norm_nonneg (b - a)]
  have hmem1 : ∀ p : ℝ × E, p ∈ Icc (0 : ℝ) 1 ×ˢ DegHelper.S2 → c p.1 + r • p.2 ∈ U := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    apply hsubR
    rw [mem_closedBall, dist_eq_norm]
    have hct := hc_mem t ht
    rw [mem_closedBall, dist_eq_norm] at hct
    calc ‖c t + r • x - a‖ = ‖(c t - a) + r • x‖ := by abel_nf
    _ ≤ ‖c t - a‖ + ‖r • x‖ := norm_add_le _ _
    _ = ‖c t - a‖ + r := by
      rw [norm_smul, Real.norm_of_nonneg hr.le, show ‖x‖ = 1 from hx, mul_one]
    _ ≤ R := by linarith [show R = 2 * r by rw [hr_def]; ring]
  have hmem2 : ∀ p : ℝ × E, p ∈ Icc (0 : ℝ) 1 ×ˢ DegHelper.S2 → c p.1 ∈ U :=
    fun p hp => hsub_a (hc_mem p.1 hp.1)
  have hHcont : ContinuousOn (Function.uncurry H) (Icc (0 : ℝ) 1 ×ˢ DegHelper.S2) := by
    have h1 : Continuous (fun p : ℝ × E => c p.1 + r • p.2) := by unfold c; fun_prop
    have h2 : Continuous (fun p : ℝ × E => c p.1) := by unfold c; fun_prop
    exact (hf.comp h1.continuousOn hmem1).sub (hf.comp h2.continuousOn hmem2)
  have hHnz : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ DegHelper.S2, H t x ≠ 0 := by
    intro t ht x hx heq
    have hpt : c t + r • x = c t :=
      hinj (hmem1 (t, x) ⟨ht, hx⟩) (hmem2 (t, x) ⟨ht, hx⟩) (sub_eq_zero.mp heq)
    have hsm : r • x = 0 := by simpa using hpt
    rcases smul_eq_zero.mp hsm with h | h
    · linarith
    · have hx1 : ‖x‖ = 1 := hx
      rw [h, norm_zero] at hx1; norm_num at hx1
  have hdeg := DegHelper.deg_homotopy H hHcont hHnz
  have h0 : H 0 = fun x => f (b + r • x) - f b := by ext x; simp [H, c]
  have h1 : H 1 = fun x => f (a + r • x) - f a := by ext x; simp [H, c]
  rwa [h0, h1] at hdeg

lemma clm_bijective_of_det_ne_zero (L : E →L[ℝ] E) (hdet : ContinuousLinearMap.det L ≠ 0) :
    Function.Bijective (L : E →ₗ[ℝ] E) := by
  have hunit : IsUnit (L : E →ₗ[ℝ] E) :=
    (LinearMap.isUnit_iff_isUnit_det (L : E →ₗ[ℝ] E)).mpr (isUnit_iff_ne_zero.mpr hdet)
  obtain ⟨u, hu⟩ := hunit
  have hleft : ∀ x : E, u.inv (L x) = x := fun x => by
    have h1 : (u.inv * u.val) x = x := by rw [u.inv_val]; rfl
    simpa [hu] using h1
  have hright : ∀ y : E, L (u.inv y) = y := fun y => by
    have h1 : (u.val * u.inv) y = y := by rw [u.val_inv]; rfl
    simpa [hu] using h1
  exact ⟨fun x y h => by
    change L x = L y at h
    rw [← hleft x, ← hleft y, h],
    fun y => ⟨u.inv y, hright y⟩⟩

lemma clm_inj_of_det_ne_zero (L : E →L[ℝ] E) (hdet : ContinuousLinearMap.det L ≠ 0) :
    Function.Injective L :=
  (clm_bijective_of_det_ne_zero L hdet).1

lemma clm_norm_lower_bound (L : E →L[ℝ] E) (hdet : ContinuousLinearMap.det L ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : E, c * ‖v‖ ≤ ‖L v‖ := by
  have hbij := clm_bijective_of_det_ne_zero L hdet
  let e : E ≃L[ℝ] E := (LinearEquiv.ofBijective (L : E →ₗ[ℝ] E) hbij).toContinuousLinearEquiv
  let eInv : E →L[ℝ] E := (e.symm : E →L[ℝ] E)
  refine ⟨(‖eInv‖ + 1)⁻¹, by positivity, fun v => ?_⟩
  have h1 : ‖v‖ ≤ (‖eInv‖ + 1) * ‖L v‖ := by
    have h2 : eInv (L v) = v := e.symm_apply_apply v
    calc ‖v‖ = ‖eInv (L v)‖ := by rw [h2]
    _ ≤ ‖eInv‖ * ‖L v‖ := eInv.le_opNorm (L v)
    _ ≤ (‖eInv‖ + 1) * ‖L v‖ := by
      have := norm_nonneg (L v); nlinarith
  have hpos : 0 < ‖eInv‖ + 1 := by positivity
  rw [inv_mul_le_iff₀ hpos]
  exact h1

lemma locDeg_comp_smooth_pos {f g : E → E} {U V : Set E} {a : E} {L : E →L[ℝ] E}
    (hU : IsOpen U) (ha : a ∈ U) (hf : ContinuousOn f U) (hfi : InjOn f U)
    (hV : IsOpen V) (hfa : f a ∈ V) (hg : ContinuousOn g V) (hgi : InjOn g V)
    (hd : HasFDerivAt g L (f a)) (hdet : 0 < ContinuousLinearMap.det L) :
    locDeg (g ∘ f) (U ∩ f ⁻¹' V) a = locDeg f U a := by
  have hUV : IsOpen (U ∩ f ⁻¹' V) := by
    rw [isOpen_iff_mem_nhds]
    intro x ⟨hxU, hxV⟩
    have hfcont : ContinuousAt f x := hf.continuousAt (hU.mem_nhds hxU)
    exact inter_mem (hU.mem_nhds hxU) (hfcont.preimage_mem_nhds (hV.mem_nhds hxV))
  have hgf_cont : ContinuousOn (g ∘ f) (U ∩ f ⁻¹' V) :=
    hg.comp (hf.mono inter_subset_left) inter_subset_right
  have hgf_inj : InjOn (g ∘ f) (U ∩ f ⁻¹' V) :=
    fun x hx y hy h => hfi hx.1 hy.1 (hgi hx.2 hy.2 h)
  obtain ⟨c, hc, hlb⟩ := clm_norm_lower_bound L hdet.ne'
  have hlo := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hd).bound (half_pos hc)
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.eventually_nhds_iff.mp hlo
  have hcont_a : ContinuousAt f a := hf.continuousAt (hU.mem_nhds ha)
  have hpre : f ⁻¹' ball (f a) δ ∈ 𝓝 a := hcont_a.preimage_mem_nhds (ball_mem_nhds (f a) hδ)
  obtain ⟨r, hr, hsub_all⟩ := exists_closedBall_sub
    (hUV.inter (isOpen_interior (s := f ⁻¹' ball (f a) δ)))
    ⟨⟨ha, hfa⟩, mem_interior_iff_mem_nhds.mpr hpre⟩
  have hsubUV : closedBall a r ⊆ U ∩ f ⁻¹' V := hsub_all.trans inter_subset_left
  have hsubU : closedBall a r ⊆ U := hsubUV.trans inter_subset_left
  have hsubδ : ∀ x ∈ closedBall a r, f x ∈ ball (f a) δ := fun x hx =>
    interior_subset (s := f ⁻¹' ball (f a) δ) (hsub_all hx).2
  rw [locDeg_eq_deg hgf_cont hgf_inj hr hsubUV, locDeg_eq_deg hf hfi hr hsubU]
  let H₁ : ℝ → E → E := fun t x =>
    (1 - t) • (g (f (a + r • x)) - g (f a)) + t • L (f (a + r • x) - f a)
  have hball_pt : ∀ x ∈ DegHelper.S2, a + r • x ∈ closedBall a r := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr.le, show ‖x‖ = 1 from hx, mul_one]
  have hH₁_cont : ContinuousOn (Function.uncurry H₁) (Icc (0 : ℝ) 1 ×ˢ DegHelper.S2) := by
    have hmap : Continuous (fun p : ℝ × E => a + r • p.2) := by fun_prop
    have hf' : ContinuousOn (fun p : ℝ × E => f (a + r • p.2)) (Icc (0 : ℝ) 1 ×ˢ DegHelper.S2) :=
      hf.comp hmap.continuousOn (fun p hp => hsubU (hball_pt p.2 hp.2))
    have hgf' : ContinuousOn (fun p : ℝ × E => g (f (a + r • p.2))) (Icc (0 : ℝ) 1 ×ˢ DegHelper.S2) :=
      hg.comp hf' (fun p hp => (hsubUV (hball_pt p.2 hp.2)).2)
    have h1 : ContinuousOn (fun p : ℝ × E => (1 - p.1) • (g (f (a + r • p.2)) - g (f a)))
        (Icc (0 : ℝ) 1 ×ˢ DegHelper.S2) :=
      (continuousOn_const.sub continuousOn_fst).smul (hgf'.sub continuousOn_const)
    have h2 : ContinuousOn (fun p : ℝ × E => p.1 • L (f (a + r • p.2) - f a))
        (Icc (0 : ℝ) 1 ×ˢ DegHelper.S2) :=
      continuousOn_fst.smul (L.continuous.comp_continuousOn (hf'.sub continuousOn_const))
    exact h1.add h2
  have hH₁_nz : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ DegHelper.S2, H₁ t x ≠ 0 := by
    intro t ⟨ht0, ht1⟩ x hx heq
    set v := f (a + r • x) - f a
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hpt : a + r • x = a := hfi (hsubU (hball_pt x hx)) ha (sub_eq_zero.mp hv0)
      have hsm : r • x = 0 := by simpa using hpt
      rcases smul_eq_zero.mp hsm with h | h
      · linarith
      · have hx1 : ‖x‖ = 1 := hx
        rw [h, norm_zero] at hx1; norm_num at hx1
    have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have hv_lt : dist v 0 < δ := by
      rw [dist_zero_right]
      have hb := hsubδ (a + r • x) (hball_pt x hx)
      rwa [mem_ball, dist_eq_norm] at hb
    have herr := hδ_spec hv_lt
    have hf_add : f a + v = f (a + r • x) := by simp [v]
    rw [hf_add] at herr
    have hrew : H₁ t x = L v + (1 - t) • (g (f (a + r • x)) - g (f a) - L v) := by
      simp only [H₁, v, smul_sub, sub_smul, one_smul]; abel
    have hlt : ‖(1 - t) • (g (f (a + r • x)) - g (f a) - L v)‖ < ‖L v‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      have h1 : (1 - t) * ‖g (f (a + r • x)) - g (f a) - L v‖ ≤ (c / 2) * ‖v‖ := by
        calc (1 - t) * ‖g (f (a + r • x)) - g (f a) - L v‖
            ≤ 1 * ((c / 2) * ‖v‖) := mul_le_mul (by linarith) herr (norm_nonneg _) zero_le_one
        _ = (c / 2) * ‖v‖ := one_mul _
      have h2 := hlb v
      nlinarith
    rw [hrew] at heq
    have heq2 : L v = -((1 - t) • (g (f (a + r • x)) - g (f a) - L v)) := eq_neg_of_add_eq_zero_left heq
    have hnorm : ‖L v‖ = ‖(1 - t) • (g (f (a + r • x)) - g (f a) - L v)‖ := by
      conv_lhs => rw [heq2]
      exact norm_neg _
    linarith
  have hd1 := DegHelper.deg_homotopy H₁ hH₁_cont hH₁_nz
  have h10 : H₁ 0 = fun x => (g ∘ f) (a + r • x) - (g ∘ f) a := by ext x; simp [H₁]
  have h11 : H₁ 1 = fun x => L (f (a + r • x) - f a) := by ext x; simp [H₁]
  rw [h10, h11] at hd1
  obtain ⟨γ, hγc, hγ0, hγ1, hγdet⟩ := GL3Helper.gl3_path_pos L hdet
  let H₂ : ℝ → E → E := fun t x => γ t (f (a + r • x) - f a)
  have hH₂_cont : ContinuousOn (Function.uncurry H₂) (Icc (0 : ℝ) 1 ×ˢ DegHelper.S2) := by
    have hmap : Continuous (fun p : ℝ × E => a + r • p.2) := by fun_prop
    have hf' : ContinuousOn (fun p : ℝ × E => f (a + r • p.2) - f a) (Icc (0 : ℝ) 1 ×ˢ DegHelper.S2) :=
      (hf.comp hmap.continuousOn (fun p hp => hsubU (hball_pt p.2 hp.2))).sub continuousOn_const
    exact (hγc.comp continuous_fst).continuousOn.clm_apply hf'
  have hH₂_nz : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ DegHelper.S2, H₂ t x ≠ 0 := by
    intro t ht x hx heq
    have hinj_γ := clm_inj_of_det_ne_zero (γ t) (hγdet t ht)
    have hv0 : f (a + r • x) - f a = 0 := hinj_γ (by simpa [H₂] using heq)
    have hpt : a + r • x = a := hfi (hsubU (hball_pt x hx)) ha (sub_eq_zero.mp hv0)
    have hsm : r • x = 0 := by simpa using hpt
    rcases smul_eq_zero.mp hsm with h | h
    · linarith
    · have hx1 : ‖x‖ = 1 := hx
      rw [h, norm_zero] at hx1; norm_num at hx1
  have hd2 := DegHelper.deg_homotopy H₂ hH₂_cont hH₂_nz
  have h20 : H₂ 0 = fun x => L (f (a + r • x) - f a) := by ext x; simp [H₂, hγ0]
  have h21 : H₂ 1 = fun x => f (a + r • x) - f a := by ext x; simp [H₂, hγ1]
  rw [h20, h21] at hd2
  exact hd1.trans hd2

lemma locDeg_comp_affine_pos {f : E → E} {U : Set E} {b : E} {L : E →L[ℝ] E}
    (hU : IsOpen U) (hb : b ∈ U) (hf : ContinuousOn f U) (hfi : InjOn f U)
    (hdet : 0 < ContinuousLinearMap.det L) :
    locDeg (fun x => f (b + L x)) ((fun x => b + L x) ⁻¹' U) 0 = locDeg f U b := by
  let A : E → E := fun x => b + L x
  have hAcont : Continuous A := by unfold A; fun_prop
  have hAinj : Function.Injective A := fun x y h =>
    clm_inj_of_det_ne_zero L hdet.ne' (add_left_cancel h)
  have hfA_cont : ContinuousOn (f ∘ A) (A ⁻¹' U) := hf.comp hAcont.continuousOn (mapsTo_preimage A U)
  have hfA_inj : InjOn (f ∘ A) (A ⁻¹' U) := fun x hx y hy h => hAinj (hfi hx hy h)
  obtain ⟨γ, hγc, hγ0, hγ1, hγdet⟩ := GL3Helper.gl3_path_pos L hdet
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hγc.continuousOn
  obtain ⟨ρ, hρ, hsubρ⟩ := exists_closedBall_sub hU hb
  set M' := max M 1 + 1
  have hM' : 0 < M' := by positivity
  set r := ρ / M'
  have hr : 0 < r := div_pos hρ hM'
  have hγ_le : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ M' := fun t ht => by
    have := hM t ht; linarith [le_max_left M 1]
  have hsubA : closedBall (0 : E) r ⊆ A ⁻¹' U := by
    intro x hx
    rw [mem_preimage]
    apply hsubρ
    rw [mem_closedBall, dist_eq_norm] at hx ⊢
    simp only [A, add_sub_cancel_left, sub_zero] at hx ⊢
    calc ‖L x‖ = ‖γ 0 x‖ := by rw [hγ0]
    _ ≤ ‖γ 0‖ * ‖x‖ := (γ 0).le_opNorm x
    _ ≤ M' * r := mul_le_mul (hγ_le 0 (left_mem_Icc.mpr zero_le_one)) hx (norm_nonneg x) hM'.le
    _ = ρ := mul_div_cancel₀ ρ hM'.ne'
  have hsubb : closedBall b r ⊆ U := by
    refine (closedBall_subset_closedBall ?_).trans hsubρ
    have h1 : (1 : ℝ) ≤ M' := by linarith [le_max_right M 1]
    exact div_le_self hρ.le h1
  change locDeg (f ∘ A) (A ⁻¹' U) 0 = locDeg f U b
  rw [locDeg_eq_deg hfA_cont hfA_inj hr hsubA, locDeg_eq_deg hf hfi hr hsubb]
  let H : ℝ → E → E := fun t x => f (b + r • γ t x) - f b
  have hmem : ∀ p : ℝ × E, p ∈ Icc (0 : ℝ) 1 ×ˢ DegHelper.S2 → b + r • γ p.1 p.2 ∈ U := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    apply hsubρ
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    calc r * ‖γ t x‖ ≤ r * (‖γ t‖ * ‖x‖) := mul_le_mul_of_nonneg_left ((γ t).le_opNorm x) hr.le
    _ = r * ‖γ t‖ := by rw [show ‖x‖ = 1 from hx, mul_one]
    _ ≤ r * M' := mul_le_mul_of_nonneg_left (hγ_le t ht) hr.le
    _ = ρ := div_mul_cancel₀ ρ hM'.ne'
  have hHcont : ContinuousOn (Function.uncurry H) (Icc (0 : ℝ) 1 ×ˢ DegHelper.S2) := by
    have hγeval : Continuous (fun p : ℝ × E => γ p.1 p.2) :=
      (hγc.comp continuous_fst).clm_apply continuous_snd
    have hmap : Continuous (fun p : ℝ × E => b + r • γ p.1 p.2) :=
      continuous_const.add (hγeval.const_smul r)
    exact (hf.comp hmap.continuousOn hmem).sub continuousOn_const
  have hHnz : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ DegHelper.S2, H t x ≠ 0 := by
    intro t ht x hx heq
    have hpt : b + r • γ t x = b := hfi (hmem (t, x) ⟨ht, hx⟩) hb (sub_eq_zero.mp heq)
    have hsm : r • γ t x = 0 := by simpa using hpt
    rcases smul_eq_zero.mp hsm with h | h
    · linarith
    · have hx0 : x = 0 := clm_inj_of_det_ne_zero (γ t) (hγdet t ht) (by simpa using h)
      have hx1 : ‖x‖ = 1 := hx
      rw [hx0, norm_zero] at hx1; norm_num at hx1
  have hdeg := DegHelper.deg_homotopy H hHcont hHnz
  have h0 : H 0 = fun x => (f ∘ A) (0 + r • x) - (f ∘ A) 0 := by
    ext x; simp [H, A, hγ0, map_smul]
  have h1 : H 1 = fun x => f (b + r • x) - f b := by
    ext x; simp [H, hγ1]
  rwa [h0, h1] at hdeg

lemma locDeg_comp_affine_neg {f : E → E} {U : Set E} {b : E} {L : E →L[ℝ] E}
    (hU : IsOpen U) (hb : b ∈ U) (hf : ContinuousOn f U) (hfi : InjOn f U)
    (hdet : ContinuousLinearMap.det L < 0) :
    locDeg (fun x => f (b + L x)) ((fun x => b + L x) ⁻¹' U) 0 = -locDeg f U b := by
  let A : E → E := fun x => b + L x
  have hAcont : Continuous A := by unfold A; fun_prop
  have hAinj : Function.Injective A := fun x y h =>
    clm_inj_of_det_ne_zero L hdet.ne (add_left_cancel h)
  have hfA_cont : ContinuousOn (f ∘ A) (A ⁻¹' U) := hf.comp hAcont.continuousOn (mapsTo_preimage A U)
  have hfA_inj : InjOn (f ∘ A) (A ⁻¹' U) := fun x hx y hy h => hAinj (hfi hx hy h)
  obtain ⟨γ, hγc, hγ0, hγ1, hγdet⟩ := GL3Helper.gl3_path_neg L hdet
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hγc.continuousOn
  obtain ⟨ρ, hρ, hsubρ⟩ := exists_closedBall_sub hU hb
  set M' := max M 1 + 1
  have hM' : 0 < M' := by positivity
  set r := ρ / M'
  have hr : 0 < r := div_pos hρ hM'
  have hγ_le : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ M' := fun t ht => by
    have := hM t ht; linarith [le_max_left M 1]
  have hsubA : closedBall (0 : E) r ⊆ A ⁻¹' U := by
    intro x hx
    rw [mem_preimage]
    apply hsubρ
    rw [mem_closedBall, dist_eq_norm] at hx ⊢
    simp only [A, add_sub_cancel_left, sub_zero] at hx ⊢
    calc ‖L x‖ = ‖γ 0 x‖ := by rw [hγ0]
    _ ≤ ‖γ 0‖ * ‖x‖ := (γ 0).le_opNorm x
    _ ≤ M' * r := mul_le_mul (hγ_le 0 (left_mem_Icc.mpr zero_le_one)) hx (norm_nonneg x) hM'.le
    _ = ρ := mul_div_cancel₀ ρ hM'.ne'
  have hsubb : closedBall b r ⊆ U := by
    refine (closedBall_subset_closedBall ?_).trans hsubρ
    have h1 : (1 : ℝ) ≤ M' := by linarith [le_max_right M 1]
    exact div_le_self hρ.le h1
  change locDeg (f ∘ A) (A ⁻¹' U) 0 = -locDeg f U b
  rw [locDeg_eq_deg hfA_cont hfA_inj hr hsubA, locDeg_eq_deg hf hfi hr hsubb]
  let H : ℝ → E → E := fun t x => f (b + r • γ t x) - f b
  have hmem : ∀ p : ℝ × E, p ∈ Icc (0 : ℝ) 1 ×ˢ DegHelper.S2 → b + r • γ p.1 p.2 ∈ U := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    apply hsubρ
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    calc r * ‖γ t x‖ ≤ r * (‖γ t‖ * ‖x‖) := mul_le_mul_of_nonneg_left ((γ t).le_opNorm x) hr.le
    _ = r * ‖γ t‖ := by rw [show ‖x‖ = 1 from hx, mul_one]
    _ ≤ r * M' := mul_le_mul_of_nonneg_left (hγ_le t ht) hr.le
    _ = ρ := div_mul_cancel₀ ρ hM'.ne'
  have hHcont : ContinuousOn (Function.uncurry H) (Icc (0 : ℝ) 1 ×ˢ DegHelper.S2) := by
    have hγeval : Continuous (fun p : ℝ × E => γ p.1 p.2) :=
      (hγc.comp continuous_fst).clm_apply continuous_snd
    have hmap : Continuous (fun p : ℝ × E => b + r • γ p.1 p.2) :=
      continuous_const.add (hγeval.const_smul r)
    exact (hf.comp hmap.continuousOn hmem).sub continuousOn_const
  have hHnz : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ DegHelper.S2, H t x ≠ 0 := by
    intro t ht x hx heq
    have hpt : b + r • γ t x = b := hfi (hmem (t, x) ⟨ht, hx⟩) hb (sub_eq_zero.mp heq)
    have hsm : r • γ t x = 0 := by simpa using hpt
    rcases smul_eq_zero.mp hsm with h | h
    · linarith
    · have hx0 : x = 0 := clm_inj_of_det_ne_zero (γ t) (hγdet t ht) (by simpa using h)
      have hx1 : ‖x‖ = 1 := hx
      rw [hx0, norm_zero] at hx1; norm_num at hx1
  have hdeg := DegHelper.deg_homotopy H hHcont hHnz
  have h0 : H 0 = fun x => (f ∘ A) (0 + r • x) - (f ∘ A) 0 := by
    ext x; simp [H, A, hγ0, map_smul]
  have h1 : H 1 = fun x => f (b + r • (-x)) - f b := by
    ext x; simp [H, hγ1]
  rw [h0, h1] at hdeg
  rw [hdeg]
  exact DegHelper.deg_neg_domain (fun x => f (b + r • x) - f b)
    (by
      have hmap : Continuous (fun x : E => b + r • x) := by fun_prop
      exact (hf.comp hmap.continuousOn (fun x hx => hsubb (by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hr.le, show ‖x‖ = 1 from hx, mul_one]))).sub continuousOn_const)
    (by
      intro x hx h0'
      have hpt : b + r • x = b := hfi (hsubb (by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hr.le, show ‖x‖ = 1 from hx, mul_one])) hb (sub_eq_zero.mp h0')
      have hsm : r • x = 0 := by simpa using hpt
      rcases smul_eq_zero.mp hsm with h | h
      · linarith
      · have hx1 : ‖x‖ = 1 := hx
        rw [h, norm_zero] at hx1; norm_num at hx1)

/-! 2. Manifold local degree relative to an oriented smooth atlas -/

noncomputable def mfldLocDeg {M : Type} [TopologicalSpace M]
    (c : ChartedSpace E M) (φ : E → M) (W : Set E) (a : E) : ℤ :=
  let e := c.chartAt (φ a)
  locDeg (e ∘ φ) (W ∩ φ ⁻¹' e.source) a

lemma isOpen_inter_preimage {M : Type} [TopologicalSpace M]
    {φ : E → M} {W : Set E} {V : Set M}
    (hW : IsOpen W) (hV : IsOpen V) (hφ : ContinuousOn φ W) :
    IsOpen (W ∩ φ ⁻¹' V) := by
  rw [isOpen_iff_mem_nhds]
  intro x ⟨hxW, hxV⟩
  have hc : ContinuousAt φ x := hφ.continuousAt (hW.mem_nhds hxW)
  exact inter_mem (hW.mem_nhds hxW) (hc.preimage_mem_nhds (hV.mem_nhds hxV))

lemma mfldLocDeg_eq_chart {M : Type} [TopologicalSpace M]
    [c : ChartedSpace E M] [hsm : IsManifold (𝓡 3) ∞ M]
    (hpos : ∀ e ∈ c.atlas, ∀ e' ∈ c.atlas, ∀ y ∈ (e.symm.trans e').source,
      0 < ContinuousLinearMap.det (fderiv ℝ (e.symm.trans e' : E → E) y))
    {φ : E → M} {W : Set E} {a : E}
    (hW : IsOpen W) (ha : a ∈ W) (hφc : ContinuousOn φ W) (hφi : InjOn φ W)
    (e' : OpenPartialHomeomorph M E) (he' : e' ∈ c.atlas) (ha' : φ a ∈ e'.source) :
    mfldLocDeg c φ W a = locDeg (e' ∘ φ) (W ∩ φ ⁻¹' e'.source) a := by
  set e := c.chartAt (φ a)
  have he : e ∈ c.atlas := c.chart_mem_atlas (φ a)
  have hae : φ a ∈ e.source := c.mem_chart_source (φ a)
  set U := W ∩ φ ⁻¹' e.source
  set U' := W ∩ φ ⁻¹' e'.source
  have hUo : IsOpen U := isOpen_inter_preimage hW e.open_source hφc
  have hU'o : IsOpen U' := isOpen_inter_preimage hW e'.open_source hφc
  have hf_cont : ContinuousOn (e ∘ φ) U :=
    e.continuousOn.comp (hφc.mono inter_subset_left) inter_subset_right
  have hf_inj : InjOn (e ∘ φ) U :=
    fun x hx y hy h => hφi hx.1 hy.1 (e.injOn hx.2 hy.2 h)
  have hf'_cont : ContinuousOn (e' ∘ φ) U' :=
    e'.continuousOn.comp (hφc.mono inter_subset_left) inter_subset_right
  have hf'_inj : InjOn (e' ∘ φ) U' :=
    fun x hx y hy h => hφi hx.1 hy.1 (e'.injOn hx.2 hy.2 h)
  let g : OpenPartialHomeomorph E E := e.symm.trans e'
  have hga : e (φ a) ∈ g.source := by
    refine ⟨e.map_source hae, ?_⟩
    simpa [e.left_inv hae] using ha'
  have hg_cd : ContDiffOn ℝ ∞ (g : E → E) g.source := by
    have hcompat := hsm.compatible he he'
    intro x hx
    have h1 := hcompat.1 x (by simpa [g, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using hx)
    simpa [g, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using h1
  have hg_diff : DifferentiableAt ℝ (g : E → E) (e (φ a)) :=
    (hg_cd.contDiffAt (g.open_source.mem_nhds hga)).differentiableAt (by simp)
  have hg_pos : 0 < ContinuousLinearMap.det (fderiv ℝ (g : E → E) (e (φ a))) :=
    hpos e he e' he' (e (φ a)) hga
  have hcomp := locDeg_comp_smooth_pos hUo ⟨ha, hae⟩ hf_cont hf_inj g.open_source hga
    g.continuousOn g.injOn hg_diff.hasFDerivAt hg_pos
  have hW'o : IsOpen (U ∩ (e ∘ φ) ⁻¹' g.source) :=
    isOpen_inter_preimage hUo g.open_source hf_cont
  have hgf_cont : ContinuousOn (g ∘ (e ∘ φ)) (U ∩ (e ∘ φ) ⁻¹' g.source) :=
    g.continuousOn.comp (hf_cont.mono inter_subset_left) inter_subset_right
  have hgf_inj : InjOn (g ∘ (e ∘ φ)) (U ∩ (e ∘ φ) ⁻¹' g.source) :=
    fun x hx y hy h => hf_inj hx.1 hy.1 (g.injOn hx.2 hy.2 h)
  have hcongr := locDeg_congr_open hW'o hU'o ⟨⟨ha, hae⟩, hga⟩ ⟨ha, ha'⟩
    hgf_cont hgf_inj hf'_cont hf'_inj (fun x hx => by
      simp only [Function.comp_apply, g, OpenPartialHomeomorph.trans_apply, e.left_inv hx.1.1.2])
  exact hcomp.symm.trans hcongr

lemma mfldLocDeg_ne_zero {M : Type} [TopologicalSpace M]
    (c : ChartedSpace E M) {φ : E → M} {W : Set E} {a : E}
    (hW : IsOpen W) (ha : a ∈ W) (hφc : ContinuousOn φ W) (hφi : InjOn φ W) :
    mfldLocDeg c φ W a ≠ 0 := by
  set e := c.chartAt (φ a)
  have hUo := isOpen_inter_preimage hW e.open_source hφc
  have hfc : ContinuousOn (e ∘ φ) (W ∩ φ ⁻¹' e.source) :=
    e.continuousOn.comp (hφc.mono inter_subset_left) inter_subset_right
  have hfi : InjOn (e ∘ φ) (W ∩ φ ⁻¹' e.source) :=
    fun x hx y hy h => hφi hx.1 hy.1 (e.injOn hx.2 hy.2 h)
  exact locDeg_ne_zero hUo ⟨ha, c.mem_chart_source (φ a)⟩ hfc hfi

lemma mfldLocDeg_congr_open {M : Type} [TopologicalSpace M]
    (c : ChartedSpace E M) {φ₁ φ₂ : E → M} {W₁ W₂ : Set E} {a : E}
    (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂) (ha₁ : a ∈ W₁) (ha₂ : a ∈ W₂)
    (hφ₁c : ContinuousOn φ₁ W₁) (hφ₁i : InjOn φ₁ W₁)
    (hφ₂c : ContinuousOn φ₂ W₂) (hφ₂i : InjOn φ₂ W₂)
    (heq : ∀ x ∈ W₁ ∩ W₂, φ₁ x = φ₂ x) :
    mfldLocDeg c φ₁ W₁ a = mfldLocDeg c φ₂ W₂ a := by
  have ha_eq : φ₁ a = φ₂ a := heq a ⟨ha₁, ha₂⟩
  unfold mfldLocDeg
  rw [← ha_eq]
  set e := c.chartAt (φ₁ a)
  have hU1 := isOpen_inter_preimage hW₁ e.open_source hφ₁c
  have hU2 := isOpen_inter_preimage hW₂ e.open_source hφ₂c
  have hf1c : ContinuousOn (e ∘ φ₁) (W₁ ∩ φ₁ ⁻¹' e.source) :=
    e.continuousOn.comp (hφ₁c.mono inter_subset_left) inter_subset_right
  have hf1i : InjOn (e ∘ φ₁) (W₁ ∩ φ₁ ⁻¹' e.source) :=
    fun x hx y hy h => hφ₁i hx.1 hy.1 (e.injOn hx.2 hy.2 h)
  have hf2c : ContinuousOn (e ∘ φ₂) (W₂ ∩ φ₂ ⁻¹' e.source) :=
    e.continuousOn.comp (hφ₂c.mono inter_subset_left) inter_subset_right
  have hf2i : InjOn (e ∘ φ₂) (W₂ ∩ φ₂ ⁻¹' e.source) :=
    fun x hx y hy h => hφ₂i hx.1 hy.1 (e.injOn hx.2 hy.2 h)
  have hae : φ₁ a ∈ e.source := c.mem_chart_source (φ₁ a)
  have hae2 : φ₂ a ∈ e.source := ha_eq ▸ hae
  exact locDeg_congr_open hU1 hU2 ⟨ha₁, hae⟩ ⟨ha₂, hae2⟩ hf1c hf1i hf2c hf2i
    (fun x hx => by simp only [Function.comp_apply, heq x ⟨hx.1.1, hx.2.1⟩])

lemma mfldLocDeg_const_on_segment {M : Type} [TopologicalSpace M]
    [c : ChartedSpace E M] [hsm : IsManifold (𝓡 3) ∞ M]
    (hpos : ∀ e ∈ c.atlas, ∀ e' ∈ c.atlas, ∀ y ∈ (e.symm.trans e').source,
      0 < ContinuousLinearMap.det (fderiv ℝ (e.symm.trans e' : E → E) y))
    {φ : E → M} {W : Set E} (hW : IsOpen W) (hφc : ContinuousOn φ W) (hφi : InjOn φ W)
    {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁) (γ : ℝ → E) (hγc : ContinuousOn γ (Icc s₀ s₁))
    (hγW : ∀ t ∈ Icc s₀ s₁, γ t ∈ W) :
    mfldLocDeg c φ W (γ s₀) = mfldLocDeg c φ W (γ s₁) := by
  let R : ℝ → ℝ → Prop := fun a b => mfldLocDeg c φ W (γ a) = mfldLocDeg c φ W (γ b)
  apply isPreconnected_Icc.induction₂ R _ _ _ (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs)
  · intro t ht
    set e := c.chartAt (φ (γ t))
    have he : e ∈ c.atlas := c.chart_mem_atlas (φ (γ t))
    set U := W ∩ φ ⁻¹' e.source
    have hUo : IsOpen U := isOpen_inter_preimage hW e.open_source hφc
    have hfc : ContinuousOn (e ∘ φ) U :=
      e.continuousOn.comp (hφc.mono inter_subset_left) inter_subset_right
    have hfi : InjOn (e ∘ φ) U :=
      fun x hx y hy h => hφi hx.1 hy.1 (e.injOn hx.2 hy.2 h)
    have hgtU : γ t ∈ U := ⟨hγW t ht, c.mem_chart_source (φ (γ t))⟩
    have hloc := locDeg_locally_const hUo hgtU hfc hfi
    have hnear := (hγc t ht).eventually (hloc.and (hUo.mem_nhds hgtU))
    filter_upwards [self_mem_nhdsWithin, hnear] with u hu ⟨hdeg_eq, huU⟩
    have h1 := mfldLocDeg_eq_chart hpos hW (hγW t ht) hφc hφi e he hgtU.2
    have h2 := mfldLocDeg_eq_chart hpos hW (hγW u hu) hφc hφi e he huU.2
    exact h1.trans (hdeg_eq.symm.trans h2.symm)
  · intro a b d _ _ _ h1 h2; exact h1.trans h2
  · intro a b _ _ h; exact h.symm

lemma mfldLocDeg_comp_affine_pos {M : Type} [TopologicalSpace M]
    (c : ChartedSpace E M)
    {φ : E → M} {W : Set E} {b : E} {L : E →L[ℝ] E}
    (hW : IsOpen W) (hb : b ∈ W) (hφc : ContinuousOn φ W) (hφi : InjOn φ W)
    (hdet : 0 < ContinuousLinearMap.det L) :
    mfldLocDeg c (fun x => φ (b + L x)) ((fun x => b + L x) ⁻¹' W) 0 =
      mfldLocDeg c φ W b := by
  have hA0 : b + L 0 = b := by simp
  set e := c.chartAt (φ b)
  have hUo := isOpen_inter_preimage hW e.open_source hφc
  have hfc : ContinuousOn (e ∘ φ) (W ∩ φ ⁻¹' e.source) :=
    e.continuousOn.comp (hφc.mono inter_subset_left) inter_subset_right
  have hfi : InjOn (e ∘ φ) (W ∩ φ ⁻¹' e.source) :=
    fun x hx y hy h => hφi hx.1 hy.1 (e.injOn hx.2 hy.2 h)
  have hres := locDeg_comp_affine_pos hUo ⟨hb, c.mem_chart_source (φ b)⟩ hfc hfi hdet
  unfold mfldLocDeg
  simp only [hA0]
  exact hres

lemma mfldLocDeg_comp_affine_neg {M : Type} [TopologicalSpace M]
    (c : ChartedSpace E M)
    {φ : E → M} {W : Set E} {b : E} {L : E →L[ℝ] E}
    (hW : IsOpen W) (hb : b ∈ W) (hφc : ContinuousOn φ W) (hφi : InjOn φ W)
    (hdet : ContinuousLinearMap.det L < 0) :
    mfldLocDeg c (fun x => φ (b + L x)) ((fun x => b + L x) ⁻¹' W) 0 =
      -mfldLocDeg c φ W b := by
  have hA0 : b + L 0 = b := by simp
  set e := c.chartAt (φ b)
  have hUo := isOpen_inter_preimage hW e.open_source hφc
  have hfc : ContinuousOn (e ∘ φ) (W ∩ φ ⁻¹' e.source) :=
    e.continuousOn.comp (hφc.mono inter_subset_left) inter_subset_right
  have hfi : InjOn (e ∘ φ) (W ∩ φ ⁻¹' e.source) :=
    fun x hx y hy h => hφi hx.1 hy.1 (e.injOn hx.2 hy.2 h)
  have hres := locDeg_comp_affine_neg hUo ⟨hb, c.mem_chart_source (φ b)⟩ hfc hfi hdet
  unfold mfldLocDeg
  simp only [hA0]
  exact hres

/-! 3. Explicit 3x3 affine transition matrices, simplices, and bipyramids -/

noncomputable def stdBasis : Module.Basis (Fin 3) ℝ E :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

noncomputable def matCLM (M : Matrix (Fin 3) (Fin 3) ℝ) : E →L[ℝ] E :=
  (Matrix.toLin stdBasis stdBasis M).toContinuousLinearMap

lemma matCLM_det (M : Matrix (Fin 3) (Fin 3) ℝ) :
    ContinuousLinearMap.det (matCLM M) = M.det := by
  unfold matCLM
  change LinearMap.det (Matrix.toLin stdBasis stdBasis M) = M.det
  exact LinearMap.det_toLin stdBasis M

lemma matCLM_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (x : E) (i : Fin 3) :
    matCLM M x i = ∑ j : Fin 3, M i j * x j := by
  unfold matCLM
  simp only [LinearMap.coe_toContinuousLinearMap']
  have h1 : stdBasis.repr (Matrix.toLin stdBasis stdBasis M x) i =
      Matrix.mulVec M (stdBasis.repr x : Fin 3 → ℝ) i := by
    have hvec : Matrix.mulVec M (stdBasis.repr x) =
        stdBasis.repr (Matrix.toLin stdBasis stdBasis M x) := by
      rw [← LinearMap.toMatrix_mulVec_repr stdBasis stdBasis (Matrix.toLin stdBasis stdBasis M) x,
          LinearMap.toMatrix_toLin]
    exact congrArg (fun f => f i) hvec.symm
  have h2 : ∀ y : E, stdBasis.repr y i = y i := fun y => by
    simp [stdBasis, EuclideanSpace.basisFun_repr]
  rw [← h2, h1]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (stdBasis.repr x : Fin 3 → ℝ) j = x j by simp [stdBasis, EuclideanSpace.basisFun_repr]]

lemma matCLM_of_apply (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ) (d : E) :
    matCLM !![a00, a01, a02; a10, a11, a12; a20, a21, a22] d 0 = a00 * d 0 + a01 * d 1 + a02 * d 2 ∧
    matCLM !![a00, a01, a02; a10, a11, a12; a20, a21, a22] d 1 = a10 * d 0 + a11 * d 1 + a12 * d 2 ∧
    matCLM !![a00, a01, a02; a10, a11, a12; a20, a21, a22] d 2 = a20 * d 0 + a21 * d 1 + a22 * d 2 := by
  simp [matCLM_apply, Fin.sum_univ_three]

lemma matCLM_mul (A B : Matrix (Fin 3) (Fin 3) ℝ) (x : E) :
    matCLM (A * B) x = matCLM A (matCLM B x) := by
  unfold matCLM
  simp only [LinearMap.coe_toContinuousLinearMap']
  rw [Matrix.toLin_mul stdBasis stdBasis stdBasis A B]
  rfl

def slotMat : ℕ → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => !![-1, -1, -1; 1, 0, 0; 0, 1, 0]
  | 1 => !![0, 0, 1; 1, 0, 0; 0, 1, 0]
  | 2 => !![1, 0, 0; 0, 0, 1; 0, 1, 0]
  | _ => !![1, 0, 0; 0, 1, 0; 0, 0, 1]

lemma slotMat_det (p : ℕ) (hp : p < 4) :
    (slotMat p).det = if p % 2 = 1 then 1 else -1 := by
  interval_cases p <;> simp [slotMat, Matrix.det_fin_three]

def permMat : Fin 6 → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => !![1, 0, 0; 0, 1, 0; 0, 0, 1]
  | 1 => !![0, 1, 0; -1, -1, -1; 0, 0, 1]
  | 2 => !![-1, -1, -1; 1, 0, 0; 0, 0, 1]
  | 3 => !![0, 1, 0; 1, 0, 0; 0, 0, 1]
  | 4 => !![1, 0, 0; -1, -1, -1; 0, 0, 1]
  | 5 => !![-1, -1, -1; 0, 1, 0; 0, 0, 1]

lemma permMat_det (k : Fin 6) :
    (permMat k).det = if k.val < 3 then 1 else -1 := by
  fin_cases k <;> simp [permMat, Matrix.det_fin_three]

def reflMat : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; 0, 0, -1]

lemma reflMat_det : reflMat.det = -1 := by
  simp [reflMat, Matrix.det_fin_three]

abbrev TriCode := ℕ × List (List ℕ)
abbrev Realiz (code : TriCode) :=
  {x : Fin code.1 → ℝ // (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧
    ∃ simplex ∈ code.2, ∀ i, x i ≠ 0 → i.val ∈ simplex}

noncomputable def vec3 (a b c : ℝ) : E :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![a, b, c]

@[simp] lemma vec3_0 (a b c : ℝ) : vec3 a b c 0 = a := rfl
@[simp] lemma vec3_1 (a b c : ℝ) : vec3 a b c 1 = b := rfl
@[simp] lemma vec3_2 (a b c : ℝ) : vec3 a b c 2 = c := rfl

noncomputable def bary : E := vec3 (1 / 4) (1 / 4) (1 / 4)
noncomputable def qNeg : E := vec3 (1 / 4) (1 / 4) (-1 / 4)

def openSimplex : Set E :=
  {x : E | 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2 ∧ x 0 + x 1 + x 2 < 1}

lemma isOpen_openSimplex : IsOpen openSimplex := by
  have h0 : Continuous (fun x : E => x 0) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0
  have h1 : Continuous (fun x : E => x 1) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1
  have h2 : Continuous (fun x : E => x 2) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2
  exact (isOpen_lt continuous_const h0).inter
    ((isOpen_lt continuous_const h1).inter
      ((isOpen_lt continuous_const h2).inter
        (isOpen_lt ((h0.add h1).add h2) continuous_const)))

lemma bary_mem_openSimplex : bary ∈ openSimplex := by
  simp only [openSimplex, mem_ofPred_eq, bary, vec3_0, vec3_1, vec3_2]
  norm_num

def openBipyr : Set E :=
  {z : E | 0 < z 0 ∧ 0 < z 1 ∧ z 0 + z 1 + |z 2| < 1}

lemma isOpen_openBipyr : IsOpen openBipyr := by
  have h0 : Continuous (fun x : E => x 0) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0
  have h1 : Continuous (fun x : E => x 1) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1
  have h2 : Continuous (fun x : E => |x 2|) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).abs
  exact (isOpen_lt continuous_const h0).inter
    ((isOpen_lt continuous_const h1).inter
      (isOpen_lt ((h0.add h1).add h2) continuous_const))

lemma bary_mem_openBipyr : bary ∈ openBipyr := by
  simp only [openBipyr, mem_ofPred_eq, bary, vec3_0, vec3_1, vec3_2]
  norm_num

lemma qNeg_mem_openBipyr : qNeg ∈ openBipyr := by
  simp only [openBipyr, mem_ofPred_eq, qNeg, vec3_0, vec3_1, vec3_2]
  norm_num

def fourVec (n : ℕ) (v₀ v₁ v₂ v₃ : ℕ) (x : E) (k : Fin n) : ℝ :=
  (if k.val = v₀ then 1 - x 0 - x 1 - x 2 else 0) +
  (if k.val = v₁ then x 0 else 0) +
  (if k.val = v₂ then x 1 else 0) +
  (if k.val = v₃ then x 2 else 0)

def fiveVec (n : ℕ) (v₀ v₁ v₂ u w : ℕ) (z : E) (k : Fin n) : ℝ :=
  (if k.val = v₀ then 1 - z 0 - z 1 - |z 2| else 0) +
  (if k.val = v₁ then z 0 else 0) +
  (if k.val = v₂ then z 1 else 0) +
  (if k.val = u then max (z 2) 0 else 0) +
  (if k.val = w then max (-z 2) 0 else 0)

lemma sum_ite_val {n : ℕ} (v : ℕ) (hv : v < n) (c : ℝ) :
    (∑ k : Fin n, if k.val = v then c else 0) = c := by
  have h : (fun k : Fin n => if k.val = v then c else 0) =
      (fun k : Fin n => if k = ⟨v, hv⟩ then c else 0) := by
    ext k; simp [Fin.ext_iff]
  rw [h, Finset.sum_ite_eq']
  simp

lemma fourVec_valid {code : TriCode} {s : List ℕ} (hs : s ∈ code.2)
    {v₀ v₁ v₂ v₃ : ℕ} (hv₀ : v₀ < code.1) (hv₁ : v₁ < code.1) (hv₂ : v₂ < code.1) (hv₃ : v₃ < code.1)
    (hm₀ : v₀ ∈ s) (hm₁ : v₁ ∈ s) (hm₂ : v₂ ∈ s) (hm₃ : v₃ ∈ s)
    {x : E} (hx : x ∈ openSimplex) :
    (∀ k, 0 ≤ fourVec code.1 v₀ v₁ v₂ v₃ x k) ∧
    (∑ k, fourVec code.1 v₀ v₁ v₂ v₃ x k) = 1 ∧
    ∃ simplex ∈ code.2, ∀ k, fourVec code.1 v₀ v₁ v₂ v₃ x k ≠ 0 → k.val ∈ simplex := by
  obtain ⟨hx0, hx1, hx2, hxsum⟩ := hx
  refine ⟨fun k => ?_, ?_, s, hs, fun k hk => ?_⟩
  · unfold fourVec
    have h0 : (0 : ℝ) ≤ if k.val = v₀ then 1 - x 0 - x 1 - x 2 else 0 := by split_ifs <;> linarith
    have h1 : (0 : ℝ) ≤ if k.val = v₁ then x 0 else 0 := by split_ifs <;> linarith
    have h2 : (0 : ℝ) ≤ if k.val = v₂ then x 1 else 0 := by split_ifs <;> linarith
    have h3 : (0 : ℝ) ≤ if k.val = v₃ then x 2 else 0 := by split_ifs <;> linarith
    linarith
  · simp only [fourVec, Finset.sum_add_distrib, sum_ite_val v₀ hv₀, sum_ite_val v₁ hv₁,
      sum_ite_val v₂ hv₂, sum_ite_val v₃ hv₃]
    ring
  · unfold fourVec at hk
    by_cases h0 : k.val = v₀
    · exact h0 ▸ hm₀
    · by_cases h1 : k.val = v₁
      · exact h1 ▸ hm₁
      · by_cases h2 : k.val = v₂
        · exact h2 ▸ hm₂
        · by_cases h3 : k.val = v₃
          · exact h3 ▸ hm₃
          · simp [h0, h1, h2, h3] at hk

lemma fourVec_continuous (n v₀ v₁ v₂ v₃ : ℕ) :
    Continuous (fourVec n v₀ v₁ v₂ v₃) := by
  refine continuous_pi fun k => ?_
  unfold fourVec
  have h0 : Continuous (fun x : E => x 0) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0
  have h1 : Continuous (fun x : E => x 1) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1
  have h2 : Continuous (fun x : E => x 2) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2
  have c0 : Continuous (fun x : E => if k.val = v₀ then 1 - x 0 - x 1 - x 2 else 0) := by
    by_cases h : k.val = v₀ <;> simp [h] <;> fun_prop
  have c1 : Continuous (fun x : E => if k.val = v₁ then x 0 else 0) := by
    by_cases h : k.val = v₁ <;> simp [h] <;> fun_prop
  have c2 : Continuous (fun x : E => if k.val = v₂ then x 1 else 0) := by
    by_cases h : k.val = v₂ <;> simp [h] <;> fun_prop
  have c3 : Continuous (fun x : E => if k.val = v₃ then x 2 else 0) := by
    by_cases h : k.val = v₃ <;> simp [h] <;> fun_prop
  exact ((c0.add c1).add c2).add c3

lemma fourVec_injective {n v₀ v₁ v₂ v₃ : ℕ}
    (hv₁ : v₁ < n) (hv₂ : v₂ < n) (hv₃ : v₃ < n)
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃) :
    Function.Injective (fourVec n v₀ v₁ v₂ v₃) := by
  intro x y hxy
  have e1 := congrFun hxy ⟨v₁, hv₁⟩
  have e2 := congrFun hxy ⟨v₂, hv₂⟩
  have e3 := congrFun hxy ⟨v₃, hv₃⟩
  simp only [fourVec, h01.symm, h02.symm, h03.symm, h12, h12.symm, h13, h13.symm, h23, h23.symm,
    ↓reduceIte, zero_add, add_zero] at e1 e2 e3
  ext i
  fin_cases i
  · exact e1
  · exact e2
  · exact e3

lemma fiveVec_valid {code : TriCode} {s₁ s₂ : List ℕ} (hs₁ : s₁ ∈ code.2) (hs₂ : s₂ ∈ code.2)
    {v₀ v₁ v₂ u w : ℕ}
    (hv₀ : v₀ < code.1) (hv₁ : v₁ < code.1) (hv₂ : v₂ < code.1) (hu : u < code.1) (hw : w < code.1)
    (hm₀₁ : v₀ ∈ s₁) (hm₁₁ : v₁ ∈ s₁) (hm₂₁ : v₂ ∈ s₁) (hmu₁ : u ∈ s₁)
    (hm₀₂ : v₀ ∈ s₂) (hm₁₂ : v₁ ∈ s₂) (hm₂₂ : v₂ ∈ s₂) (hmw₂ : w ∈ s₂)
    {z : E} (hz : z ∈ openBipyr) :
    (∀ k, 0 ≤ fiveVec code.1 v₀ v₁ v₂ u w z k) ∧
    (∑ k, fiveVec code.1 v₀ v₁ v₂ u w z k) = 1 ∧
    ∃ simplex ∈ code.2, ∀ k, fiveVec code.1 v₀ v₁ v₂ u w z k ≠ 0 → k.val ∈ simplex := by
  obtain ⟨hz0, hz1, hzsum⟩ := hz
  refine ⟨fun k => ?_, ?_, ?_⟩
  · unfold fiveVec
    have h0 : (0 : ℝ) ≤ if k.val = v₀ then 1 - z 0 - z 1 - |z 2| else 0 := by split_ifs <;> linarith
    have h1 : (0 : ℝ) ≤ if k.val = v₁ then z 0 else 0 := by split_ifs <;> linarith
    have h2 : (0 : ℝ) ≤ if k.val = v₂ then z 1 else 0 := by split_ifs <;> linarith
    have h3 : (0 : ℝ) ≤ if k.val = u then max (z 2) 0 else 0 := by
      split_ifs
      · exact le_max_right _ _
      · exact le_rfl
    have h4 : (0 : ℝ) ≤ if k.val = w then max (-z 2) 0 else 0 := by
      split_ifs
      · exact le_max_right _ _
      · exact le_rfl
    linarith
  · simp only [fiveVec, Finset.sum_add_distrib, sum_ite_val v₀ hv₀, sum_ite_val v₁ hv₁,
      sum_ite_val v₂ hv₂, sum_ite_val u hu, sum_ite_val w hw]
    rcases le_total 0 (z 2) with h | h
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]; ring
  · rcases le_total 0 (z 2) with h | h
    · refine ⟨s₁, hs₁, fun k hk => ?_⟩
      unfold fiveVec at hk
      rw [max_eq_right (by linarith : -z 2 ≤ 0)] at hk
      by_cases h0 : k.val = v₀
      · exact h0 ▸ hm₀₁
      · by_cases h1 : k.val = v₁
        · exact h1 ▸ hm₁₁
        · by_cases h2 : k.val = v₂
          · exact h2 ▸ hm₂₁
          · by_cases h3 : k.val = u
            · exact h3 ▸ hmu₁
            · simp [h0, h1, h2, h3] at hk
    · refine ⟨s₂, hs₂, fun k hk => ?_⟩
      unfold fiveVec at hk
      rw [max_eq_right h] at hk
      by_cases h0 : k.val = v₀
      · exact h0 ▸ hm₀₂
      · by_cases h1 : k.val = v₁
        · exact h1 ▸ hm₁₂
        · by_cases h2 : k.val = v₂
          · exact h2 ▸ hm₂₂
          · by_cases h4 : k.val = w
            · exact h4 ▸ hmw₂
            · simp [h0, h1, h2, h4] at hk

lemma fiveVec_continuous (n v₀ v₁ v₂ u w : ℕ) :
    Continuous (fiveVec n v₀ v₁ v₂ u w) := by
  refine continuous_pi fun k => ?_
  unfold fiveVec
  have c0 : Continuous (fun z : E => if k.val = v₀ then 1 - z 0 - z 1 - |z 2| else 0) := by
    by_cases h : k.val = v₀ <;> simp [h]
    · have h0 : Continuous (fun x : E => x 0) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0
      have h1 : Continuous (fun x : E => x 1) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1
      have h2 : Continuous (fun x : E => |x 2|) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).abs
      exact ((continuous_const.sub h0).sub h1).sub h2
    · exact continuous_const
  have c1 : Continuous (fun z : E => if k.val = v₁ then z 0 else 0) := by
    by_cases h : k.val = v₁ <;> simp [h]
    · exact PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0
    · exact continuous_const
  have c2 : Continuous (fun z : E => if k.val = v₂ then z 1 else 0) := by
    by_cases h : k.val = v₂ <;> simp [h]
    · exact PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1
    · exact continuous_const
  have c3 : Continuous (fun z : E => if k.val = u then max (z 2) 0 else 0) := by
    by_cases h : k.val = u <;> simp [h]
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).max continuous_const
    · exact continuous_const
  have c4 : Continuous (fun z : E => if k.val = w then max (-z 2) 0 else 0) := by
    by_cases h : k.val = w <;> simp [h]
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).neg.max continuous_const
    · exact continuous_const
  exact (((c0.add c1).add c2).add c3).add c4

lemma fiveVec_injective {n v₀ v₁ v₂ u w : ℕ}
    (hv₁ : v₁ < n) (hv₂ : v₂ < n) (hu : u < n) (hw : w < n)
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h0u : v₀ ≠ u) (h0w : v₀ ≠ w)
    (h12 : v₁ ≠ v₂) (h1u : v₁ ≠ u) (h1w : v₁ ≠ w)
    (h2u : v₂ ≠ u) (h2w : v₂ ≠ w) (huw : u ≠ w) :
    Function.Injective (fiveVec n v₀ v₁ v₂ u w) := by
  intro x y hxy
  have e1 := congrFun hxy ⟨v₁, hv₁⟩
  have e2 := congrFun hxy ⟨v₂, hv₂⟩
  have eu := congrFun hxy ⟨u, hu⟩
  have ew := congrFun hxy ⟨w, hw⟩
  simp only [fiveVec, h01.symm, h02.symm, h0u.symm, h0w.symm, h12, h12.symm, h1u, h1u.symm,
    h1w, h1w.symm, h2u, h2u.symm, h2w, h2w.symm, huw, huw.symm, ↓reduceIte, zero_add, add_zero] at e1 e2 eu ew
  have hsub : ∀ r : ℝ, max r 0 - max (-r) 0 = r := fun r => by
    rcases le_total 0 r with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  ext i
  fin_cases i
  · exact e1
  · exact e2
  · change x 2 = y 2
    calc x 2 = max (x 2) 0 - max (-x 2) 0 := (hsub (x 2)).symm
    _ = max (y 2) 0 - max (-y 2) 0 := by rw [eu, ew]
    _ = y 2 := hsub (y 2)

/-! 4. Coordinate identities relating bipyramid to upper and lower tetrahedra -/

lemma sum_fin3 (f : Fin 3 → ℝ) : (∑ j : Fin 3, f j) = f 0 + f 1 + f 2 := by
  simp [Fin.sum_univ_three]

lemma four_ite_perm {P0 P1 P2 P3 : Prop} {a0 a1 a2 a3 b0 b1 b2 b3 : ℝ}
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3) :
    (if P0 then a0 else 0) + (if P1 then a1 else 0) + (if P2 then a2 else 0) + (if P3 then a3 else 0) =
    (if P0 then b0 else 0) + (if P1 then b1 else 0) + (if P2 then b2 else 0) + (if P3 then b3 else 0) := by
  rw [h0, h1, h2, h3]

lemma fiveVec_pos_eq_fourVec (n x₀ x₁ x₂ u w : ℕ) (p : ℕ) (hp : p < 4)
    (t : List ℕ) (ht : t.length = 4)
    (hface : t.take p ++ t.drop (p + 1) = [x₀, x₁, x₂]) (hapex : t.getD p 0 = u)
    (d : E) (hpos : 0 ≤ (bary + d) 2) :
    fiveVec n x₀ x₁ x₂ u w (bary + d) =
      fourVec n (t.getD 0 0) (t.getD 1 0) (t.getD 2 0) (t.getD 3 0)
        (bary + matCLM (slotMat p) d) := by
  rcases List.length_eq_four.mp ht with ⟨a₀, a₁, a₂, a₃, rfl⟩
  ext k
  have hmax1 : max ((bary + d) 2) 0 = (bary + d) 2 := max_eq_left hpos
  have hmax2 : max (-((bary + d) 2)) 0 = 0 := max_eq_right (by linarith)
  have habs : |(bary + d) 2| = (bary + d) 2 := abs_of_nonneg hpos
  unfold fiveVec fourVec
  rw [hmax1, hmax2, habs]
  interval_cases p <;>
  · simp only [List.take, List.drop, List.cons_append, List.nil_append, List.cons.injEq, and_true,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hface hapex
    obtain ⟨rfl, rfl, rfl⟩ := hface
    subst hapex
    obtain ⟨h0, h1, h2⟩ := matCLM_of_apply _ _ _ _ _ _ _ _ _ d
    simp only [slotMat, PiLp.add_apply, bary, vec3_0, vec3_1, vec3_2, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ite_self, add_zero]
    rw [h0, h1, h2]
    ring_nf

lemma permMat_mul_reflMat (idx : Fin 6) :
    (idx = 0 → permMat idx * reflMat = !![1, 0, 0; 0, 1, 0; 0, 0, -1]) ∧
    (idx = 1 → permMat idx * reflMat = !![0, 1, 0; -1, -1, 1; 0, 0, -1]) ∧
    (idx = 2 → permMat idx * reflMat = !![-1, -1, 1; 1, 0, 0; 0, 0, -1]) ∧
    (idx = 3 → permMat idx * reflMat = !![0, 1, 0; 1, 0, 0; 0, 0, -1]) ∧
    (idx = 4 → permMat idx * reflMat = !![1, 0, 0; -1, -1, 1; 0, 0, -1]) ∧
    (idx = 5 → permMat idx * reflMat = !![-1, -1, 1; 0, 1, 0; 0, 0, -1]) := by
  fin_cases idx <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> try cases h <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [permMat, reflMat, Matrix.mul_apply, Fin.sum_univ_three])

lemma fiveVec_neg_eq_fourVec_std (n x₀ x₁ x₂ u w : ℕ) (idx : Fin 6)
    (y₀ y₁ y₂ : ℕ)
    (hperm : (idx = 0 ∧ y₀ = x₀ ∧ y₁ = x₁ ∧ y₂ = x₂) ∨
             (idx = 1 ∧ y₀ = x₁ ∧ y₁ = x₂ ∧ y₂ = x₀) ∨
             (idx = 2 ∧ y₀ = x₂ ∧ y₁ = x₀ ∧ y₂ = x₁) ∨
             (idx = 3 ∧ y₀ = x₀ ∧ y₁ = x₂ ∧ y₂ = x₁) ∨
             (idx = 4 ∧ y₀ = x₂ ∧ y₁ = x₁ ∧ y₂ = x₀) ∨
             (idx = 5 ∧ y₀ = x₁ ∧ y₁ = x₀ ∧ y₂ = x₂))
    (d : E) (hneg : (qNeg + d) 2 ≤ 0) :
    fiveVec n x₀ x₁ x₂ u w (qNeg + d) =
      fourVec n y₀ y₁ y₂ w (bary + matCLM (permMat idx * reflMat) d) := by
  ext k
  have hmax1 : max ((qNeg + d) 2) 0 = 0 := max_eq_right hneg
  have hmax2 : max (-((qNeg + d) 2)) 0 = -((qNeg + d) 2) := max_eq_left (by linarith)
  have habs : |(qNeg + d) 2| = -((qNeg + d) 2) := abs_of_nonpos hneg
  unfold fiveVec fourVec
  rw [hmax1, hmax2, habs]
  have hpm := permMat_mul_reflMat idx
  rcases hperm with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · rw [hpm.1 rfl]; obtain ⟨h0, h1, h2⟩ := matCLM_of_apply _ _ _ _ _ _ _ _ _ d
    simp only [PiLp.add_apply, bary, qNeg, vec3_0, vec3_1, vec3_2, ite_self, add_zero]
    rw [h0, h1, h2]; ring_nf
  · rw [hpm.2.1 rfl]; obtain ⟨h0, h1, h2⟩ := matCLM_of_apply _ _ _ _ _ _ _ _ _ d
    simp only [PiLp.add_apply, bary, qNeg, vec3_0, vec3_1, vec3_2, ite_self, add_zero]
    rw [h0, h1, h2]; ring_nf
  · rw [hpm.2.2.1 rfl]; obtain ⟨h0, h1, h2⟩ := matCLM_of_apply _ _ _ _ _ _ _ _ _ d
    simp only [PiLp.add_apply, bary, qNeg, vec3_0, vec3_1, vec3_2, ite_self, add_zero]
    rw [h0, h1, h2]; ring_nf
  · rw [hpm.2.2.2.1 rfl]; obtain ⟨h0, h1, h2⟩ := matCLM_of_apply _ _ _ _ _ _ _ _ _ d
    simp only [PiLp.add_apply, bary, qNeg, vec3_0, vec3_1, vec3_2, ite_self, add_zero]
    rw [h0, h1, h2]; ring_nf
  · rw [hpm.2.2.2.2.1 rfl]; obtain ⟨h0, h1, h2⟩ := matCLM_of_apply _ _ _ _ _ _ _ _ _ d
    simp only [PiLp.add_apply, bary, qNeg, vec3_0, vec3_1, vec3_2, ite_self, add_zero]
    rw [h0, h1, h2]; ring_nf
  · rw [hpm.2.2.2.2.2 rfl]; obtain ⟨h0, h1, h2⟩ := matCLM_of_apply _ _ _ _ _ _ _ _ _ d
    simp only [PiLp.add_apply, bary, qNeg, vec3_0, vec3_1, vec3_2, ite_self, add_zero]
    rw [h0, h1, h2]; ring_nf

lemma fourVec_std_eq_slot (n y₀ y₁ y₂ w : ℕ) (q : ℕ) (hq : q < 4)
    (t : List ℕ) (ht : t.length = 4)
    (hface : t.take q ++ t.drop (q + 1) = [y₀, y₁, y₂]) (hapex : t.getD q 0 = w)
    (d : E) :
    fourVec n y₀ y₁ y₂ w (bary + d) =
      fourVec n (t.getD 0 0) (t.getD 1 0) (t.getD 2 0) (t.getD 3 0)
        (bary + matCLM (slotMat q) d) := by
  rcases List.length_eq_four.mp ht with ⟨a₀, a₁, a₂, a₃, rfl⟩
  ext k
  unfold fourVec
  interval_cases q <;>
  · simp only [List.take, List.drop, List.cons_append, List.nil_append, List.cons.injEq, and_true,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hface hapex
    obtain ⟨rfl, rfl, rfl⟩ := hface
    subst hapex
    obtain ⟨h0, h1, h2⟩ := matCLM_of_apply _ _ _ _ _ _ _ _ _ d
    simp only [slotMat, PiLp.add_apply, bary, vec3_0, vec3_1, vec3_2, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [h0, h1, h2]
    ring_nf

/-! 5. Tetrahedron orientation bit and MaskWorks proof -/

lemma getD_mem_of_lt {l : List ℕ} {i : ℕ} (hi : i < l.length) : l.getD i 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

lemma tet_nodup_distinct {t : List ℕ} (hlen : t.length = 4) (hnd : t.Nodup) :
    t.getD 0 0 ≠ t.getD 1 0 ∧ t.getD 0 0 ≠ t.getD 2 0 ∧ t.getD 0 0 ≠ t.getD 3 0 ∧
    t.getD 1 0 ≠ t.getD 2 0 ∧ t.getD 1 0 ≠ t.getD 3 0 ∧ t.getD 2 0 ≠ t.getD 3 0 := by
  rcases List.length_eq_four.mp hlen with ⟨a0, a1, a2, a3, rfl⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  exact ⟨hnd.1.1, hnd.1.2.1, hnd.1.2.2, hnd.2.1.1, hnd.2.1.2, hnd.2.2.1⟩

lemma face_apex_mem_distinct {t : List ℕ} {p : ℕ} (hlen : t.length = 4) (hnd : t.Nodup) (hp : p < 4) :
    let f := t.take p ++ t.drop (p + 1)
    let x0 := f.getD 0 0
    let x1 := f.getD 1 0
    let x2 := f.getD 2 0
    let u := t.getD p 0
    f = [x0, x1, x2] ∧
    x0 ∈ t ∧ x1 ∈ t ∧ x2 ∈ t ∧ u ∈ t ∧
    (∀ v ∈ t, v = x0 ∨ v = x1 ∨ v = x2 ∨ v = u) ∧
    x0 ≠ x1 ∧ x0 ≠ x2 ∧ x0 ≠ u ∧ x1 ≠ x2 ∧ x1 ≠ u ∧ x2 ≠ u := by
  rcases List.length_eq_four.mp hlen with ⟨a0, a1, a2, a3, rfl⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  obtain ⟨⟨h01, h02, h03⟩, ⟨h12, h13⟩, h23, _⟩ := hnd
  interval_cases p <;>
  · simp only [List.take, List.drop, List.cons_append, List.nil_append, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.mem_cons,
      List.not_mem_nil, or_false]
    exact ⟨trivial, by tauto, by tauto, by tauto, by tauto, fun v hv => by tauto,
      by tauto, by tauto, by tauto, by tauto, by tauto, by tauto⟩

noncomputable def tetMap (code : TriCode) (t : List ℕ) (ht_mem : t ∈ code.2)
    (ht_len : t.length = 4) (ht_lt : ∀ v ∈ t, v < code.1) (x : E) : Realiz code :=
  if hx : x ∈ openSimplex then
    ⟨fourVec code.1 (t.getD 0 0) (t.getD 1 0) (t.getD 2 0) (t.getD 3 0) x,
      fourVec_valid ht_mem
        (ht_lt _ (getD_mem_of_lt (by omega)))
        (ht_lt _ (getD_mem_of_lt (by omega)))
        (ht_lt _ (getD_mem_of_lt (by omega)))
        (ht_lt _ (getD_mem_of_lt (by omega)))
        (getD_mem_of_lt (by omega)) (getD_mem_of_lt (by omega))
        (getD_mem_of_lt (by omega)) (getD_mem_of_lt (by omega)) hx⟩
  else
    ⟨fourVec code.1 (t.getD 0 0) (t.getD 1 0) (t.getD 2 0) (t.getD 3 0) bary,
      fourVec_valid ht_mem
        (ht_lt _ (getD_mem_of_lt (by omega)))
        (ht_lt _ (getD_mem_of_lt (by omega)))
        (ht_lt _ (getD_mem_of_lt (by omega)))
        (ht_lt _ (getD_mem_of_lt (by omega)))
        (getD_mem_of_lt (by omega)) (getD_mem_of_lt (by omega))
        (getD_mem_of_lt (by omega)) (getD_mem_of_lt (by omega)) bary_mem_openSimplex⟩

lemma tetMap_continuousOn (code : TriCode) (t : List ℕ) (ht_mem : t ∈ code.2)
    (ht_len : t.length = 4) (ht_lt : ∀ v ∈ t, v < code.1) :
    ContinuousOn (tetMap code t ht_mem ht_len ht_lt) openSimplex := by
  have h1 : ContinuousOn (fun x => (tetMap code t ht_mem ht_len ht_lt x).val) openSimplex := by
    refine (fourVec_continuous code.1 (t.getD 0 0) (t.getD 1 0) (t.getD 2 0) (t.getD 3 0)).continuousOn.congr ?_
    intro x hx
    simp only [tetMap, hx, ↓reduceDIte]
  exact continuousOn_iff_continuous_domRestrict.mpr
    (Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp h1) _)

noncomputable def bipyrMap (code : TriCode) (t₁ t₂ : List ℕ)
    (ht₁ : t₁ ∈ code.2) (ht₂ : t₂ ∈ code.2)
    (x₀ x₁ x₂ u w : ℕ)
    (hx₀ : x₀ < code.1) (hx₁ : x₁ < code.1) (hx₂ : x₂ < code.1) (hu : u < code.1) (hw : w < code.1)
    (hm₀₁ : x₀ ∈ t₁) (hm₁₁ : x₁ ∈ t₁) (hm₂₁ : x₂ ∈ t₁) (hmu₁ : u ∈ t₁)
    (hm₀₂ : x₀ ∈ t₂) (hm₁₂ : x₁ ∈ t₂) (hm₂₂ : x₂ ∈ t₂) (hmw₂ : w ∈ t₂)
    (z : E) : Realiz code :=
  if hz : z ∈ openBipyr then
    ⟨fiveVec code.1 x₀ x₁ x₂ u w z,
      fiveVec_valid ht₁ ht₂ hx₀ hx₁ hx₂ hu hw hm₀₁ hm₁₁ hm₂₁ hmu₁ hm₀₂ hm₁₂ hm₂₂ hmw₂ hz⟩
  else
    ⟨fiveVec code.1 x₀ x₁ x₂ u w bary,
      fiveVec_valid ht₁ ht₂ hx₀ hx₁ hx₂ hu hw hm₀₁ hm₁₁ hm₂₁ hmu₁ hm₀₂ hm₁₂ hm₂₂ hmw₂ bary_mem_openBipyr⟩

lemma bipyrMap_continuousOn (code : TriCode) (t₁ t₂ : List ℕ)
    (ht₁ : t₁ ∈ code.2) (ht₂ : t₂ ∈ code.2)
    (x₀ x₁ x₂ u w : ℕ)
    (hx₀ : x₀ < code.1) (hx₁ : x₁ < code.1) (hx₂ : x₂ < code.1) (hu : u < code.1) (hw : w < code.1)
    (hm₀₁ : x₀ ∈ t₁) (hm₁₁ : x₁ ∈ t₁) (hm₂₁ : x₂ ∈ t₁) (hmu₁ : u ∈ t₁)
    (hm₀₂ : x₀ ∈ t₂) (hm₁₂ : x₁ ∈ t₂) (hm₂₂ : x₂ ∈ t₂) (hmw₂ : w ∈ t₂) :
    ContinuousOn (bipyrMap code t₁ t₂ ht₁ ht₂ x₀ x₁ x₂ u w hx₀ hx₁ hx₂ hu hw
      hm₀₁ hm₁₁ hm₂₁ hmu₁ hm₀₂ hm₁₂ hm₂₂ hmw₂) openBipyr := by
  have h1 : ContinuousOn (fun z => (bipyrMap code t₁ t₂ ht₁ ht₂ x₀ x₁ x₂ u w hx₀ hx₁ hx₂ hu hw
      hm₀₁ hm₁₁ hm₂₁ hmu₁ hm₀₂ hm₁₂ hm₂₂ hmw₂ z).val) openBipyr := by
    refine (fiveVec_continuous code.1 x₀ x₁ x₂ u w).continuousOn.congr ?_
    intro z hz
    simp only [bipyrMap, hz, ↓reduceDIte]
  exact continuousOn_iff_continuous_domRestrict.mpr
    (Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp h1) _)

lemma bipyrMap_injOn (code : TriCode) (t₁ t₂ : List ℕ)
    (ht₁ : t₁ ∈ code.2) (ht₂ : t₂ ∈ code.2)
    (x₀ x₁ x₂ u w : ℕ)
    (hx₀ : x₀ < code.1) (hx₁ : x₁ < code.1) (hx₂ : x₂ < code.1) (hu : u < code.1) (hw : w < code.1)
    (hm₀₁ : x₀ ∈ t₁) (hm₁₁ : x₁ ∈ t₁) (hm₂₁ : x₂ ∈ t₁) (hmu₁ : u ∈ t₁)
    (hm₀₂ : x₀ ∈ t₂) (hm₁₂ : x₁ ∈ t₂) (hm₂₂ : x₂ ∈ t₂) (hmw₂ : w ∈ t₂)
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h0u : x₀ ≠ u) (h0w : x₀ ≠ w)
    (h12 : x₁ ≠ x₂) (h1u : x₁ ≠ u) (h1w : x₁ ≠ w)
    (h2u : x₂ ≠ u) (h2w : x₂ ≠ w) (huw : u ≠ w) :
    InjOn (bipyrMap code t₁ t₂ ht₁ ht₂ x₀ x₁ x₂ u w hx₀ hx₁ hx₂ hu hw
      hm₀₁ hm₁₁ hm₂₁ hmu₁ hm₀₂ hm₁₂ hm₂₂ hmw₂) openBipyr := by
  intro a ha b hb hab
  have hval := congrArg Subtype.val hab
  simp only [bipyrMap, ha, hb, ↓reduceDIte] at hval
  exact fiveVec_injective hx₁ hx₂ hu hw h01 h02 h0u h0w h12 h1u h1w h2u h2w huw hval

lemma tetMap_injOn (code : TriCode) (t : List ℕ) (ht_mem : t ∈ code.2)
    (ht_len : t.length = 4) (ht_nd : t.Nodup) (ht_lt : ∀ v ∈ t, v < code.1) :
    InjOn (tetMap code t ht_mem ht_len ht_lt) openSimplex := by
  intro x hx y hy hxy
  have hval := congrArg Subtype.val hxy
  simp only [tetMap, hx, hy, ↓reduceDIte] at hval
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := tet_nodup_distinct ht_len ht_nd
  exact fourVec_injective
    (ht_lt _ (getD_mem_of_lt (by omega)))
    (ht_lt _ (getD_mem_of_lt (by omega)))
    (ht_lt _ (getD_mem_of_lt (by omega)))
    h01 h02 h03 h12 h13 h23 hval

noncomputable def tetDeg (code : TriCode) (c : ChartedSpace E (Realiz code))
    (htets : ∀ tetra ∈ code.2, tetra.length = 4 ∧ tetra.Nodup ∧ ∀ v ∈ tetra, v < code.1)
    (i : ℕ) : ℤ :=
  if hi : i < code.2.length then
    let t := code.2.getD i []
    have ht_mem : t ∈ code.2 := by
      dsimp only [t]
      rw [List.getD_eq_getElem _ _ hi]
      exact List.getElem_mem hi
    mfldLocDeg c (tetMap code t ht_mem (htets t ht_mem).1 (htets t ht_mem).2.2) openSimplex bary
  else 1

lemma tetDeg_ne_zero (code : TriCode) (c : ChartedSpace E (Realiz code))
    (htets : ∀ tetra ∈ code.2, tetra.length = 4 ∧ tetra.Nodup ∧ ∀ v ∈ tetra, v < code.1)
    (i : ℕ) : tetDeg code c htets i ≠ 0 := by
  unfold tetDeg
  split_ifs with hi
  · set t := code.2.getD i []
    have ht_mem : t ∈ code.2 := by
      dsimp only [t]
      rw [List.getD_eq_getElem _ _ hi]
      exact List.getElem_mem hi
    exact mfldLocDeg_ne_zero c isOpen_openSimplex bary_mem_openSimplex
      (tetMap_continuousOn code t ht_mem (htets t ht_mem).1 (htets t ht_mem).2.2)
      (tetMap_injOn code t ht_mem (htets t ht_mem).1 (htets t ht_mem).2.1 (htets t ht_mem).2.2)
  · omega

lemma adjacent_tetDeg_rel (code : TriCode)
    [c : ChartedSpace E (Realiz code)] [hsm : IsManifold (𝓡 3) ∞ (Realiz code)]
    (htets : ∀ tetra ∈ code.2, tetra.length = 4 ∧ tetra.Nodup ∧ ∀ v ∈ tetra, v < code.1)
    (hpos : ∀ e ∈ c.atlas, ∀ e' ∈ c.atlas, ∀ y ∈ (e.symm.trans e').source,
      0 < ContinuousLinearMap.det (fderiv ℝ (e.symm.trans e' : E → E) y))
    {i j : ℕ} (hi : i < code.2.length) (hj : j < code.2.length)
    (hne : ∃ v ∈ code.2.getD i [], v ∉ code.2.getD j [])
    {p q : ℕ} (hp : p < 4) (hq : q < 4)
    {idx : Fin 6}
    (hperm :
      let f₁ := (code.2.getD i []).take p ++ (code.2.getD i []).drop (p + 1)
      let f₂ := (code.2.getD j []).take q ++ (code.2.getD j []).drop (q + 1)
      let x₀ := f₁.getD 0 0
      let x₁ := f₁.getD 1 0
      let x₂ := f₁.getD 2 0
      (idx = 0 ∧ f₂ = [x₀, x₁, x₂]) ∨
      (idx = 1 ∧ f₂ = [x₁, x₂, x₀]) ∨
      (idx = 2 ∧ f₂ = [x₂, x₀, x₁]) ∨
      (idx = 3 ∧ f₂ = [x₀, x₂, x₁]) ∨
      (idx = 4 ∧ f₂ = [x₂, x₁, x₀]) ∨
      (idx = 5 ∧ f₂ = [x₁, x₀, x₂])) :
    (if p % 2 = 1 then (1 : ℤ) else -1) * tetDeg code c htets i =
      -(if q % 2 = 1 then (1 : ℤ) else -1) * (if idx.val < 3 then (1 : ℤ) else -1) *
        tetDeg code c htets j := by
  set t₁ := code.2.getD i []
  set t₂ := code.2.getD j []
  have ht₁_mem : t₁ ∈ code.2 := by
    dsimp only [t₁]; rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  have ht₂_mem : t₂ ∈ code.2 := by
    dsimp only [t₂]; rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
  obtain ⟨ht₁_len, ht₁_nd, ht₁_lt⟩ := htets t₁ ht₁_mem
  obtain ⟨ht₂_len, ht₂_nd, ht₂_lt⟩ := htets t₂ ht₂_mem
  set f₁ := t₁.take p ++ t₁.drop (p + 1)
  set f₂ := t₂.take q ++ t₂.drop (q + 1)
  set x₀ := f₁.getD 0 0
  set x₁ := f₁.getD 1 0
  set x₂ := f₁.getD 2 0
  set u := t₁.getD p 0
  set y₀ := f₂.getD 0 0
  set y₁ := f₂.getD 1 0
  set y₂ := f₂.getD 2 0
  set w := t₂.getD q 0
  obtain ⟨hf₁_eq, hx₀_1, hx₁_1, hx₂_1, hu_1, ht₁_all, h01, h02, h0u, h12, h1u, h2u⟩ :=
    face_apex_mem_distinct ht₁_len ht₁_nd hp
  obtain ⟨hf₂_eq, hy₀_2, hy₁_2, hy₂_2, hw_2, ht₂_all, hy01, hy02, hy0w, hy12, hy1w, hy2w⟩ :=
    face_apex_mem_distinct ht₂_len ht₂_nd hq
  have hlist3 : ∀ {a b c d e f : ℕ}, [a, b, c] = [d, e, f] → a = d ∧ b = e ∧ c = f := by
    intro a b c d e f h; cases h; exact ⟨rfl, rfl, rfl⟩
  have hperm' : (idx = 0 ∧ y₀ = x₀ ∧ y₁ = x₁ ∧ y₂ = x₂) ∨
      (idx = 1 ∧ y₀ = x₁ ∧ y₁ = x₂ ∧ y₂ = x₀) ∨
      (idx = 2 ∧ y₀ = x₂ ∧ y₁ = x₀ ∧ y₂ = x₁) ∨
      (idx = 3 ∧ y₀ = x₀ ∧ y₁ = x₂ ∧ y₂ = x₁) ∨
      (idx = 4 ∧ y₀ = x₂ ∧ y₁ = x₁ ∧ y₂ = x₀) ∨
      (idx = 5 ∧ y₀ = x₁ ∧ y₁ = x₀ ∧ y₂ = x₂) := by
    rcases hperm with ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩
    · exact Or.inl ⟨h, hlist3 (hf₂_eq.symm.trans he)⟩
    · exact Or.inr (Or.inl ⟨h, hlist3 (hf₂_eq.symm.trans he)⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h, hlist3 (hf₂_eq.symm.trans he)⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hlist3 (hf₂_eq.symm.trans he)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hlist3 (hf₂_eq.symm.trans he)⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, hlist3 (hf₂_eq.symm.trans he)⟩))))
  have hx₀_2 : x₀ ∈ t₂ := by
    rcases hperm' with ⟨_, h0, h1, h2⟩ | ⟨_, h0, h1, h2⟩ | ⟨_, h0, h1, h2⟩ |
      ⟨_, h0, h1, h2⟩ | ⟨_, h0, h1, h2⟩ | ⟨_, h0, h1, h2⟩
    · rw [← h0]; exact hy₀_2
    · rw [← h2]; exact hy₂_2
    · rw [← h1]; exact hy₁_2
    · rw [← h0]; exact hy₀_2
    · rw [← h2]; exact hy₂_2
    · rw [← h1]; exact hy₁_2
  have hx₁_2 : x₁ ∈ t₂ := by
    rcases hperm' with ⟨_, h0, h1, h2⟩ | ⟨_, h0, h1, h2⟩ | ⟨_, h0, h1, h2⟩ |
      ⟨_, h0, h1, h2⟩ | ⟨_, h0, h1, h2⟩ | ⟨_, h0, h1, h2⟩
    · rw [← h1]; exact hy₁_2
    · rw [← h0]; exact hy₀_2
    · rw [← h2]; exact hy₂_2
    · rw [← h2]; exact hy₂_2
    · rw [← h1]; exact hy₁_2
    · rw [← h0]; exact hy₀_2
  have hx₂_2 : x₂ ∈ t₂ := by
    rcases hperm' with ⟨_, h0, h1, h2⟩ | ⟨_, h0, h1, h2⟩ | ⟨_, h0, h1, h2⟩ |
      ⟨_, h0, h1, h2⟩ | ⟨_, h0, h1, h2⟩ | ⟨_, h0, h1, h2⟩
    · rw [← h2]; exact hy₂_2
    · rw [← h1]; exact hy₁_2
    · rw [← h0]; exact hy₀_2
    · rw [← h1]; exact hy₁_2
    · rw [← h0]; exact hy₀_2
    · rw [← h2]; exact hy₂_2
  have h0w : x₀ ≠ w := by
    rcases hperm' with ⟨_, h0, h1, h2⟩ | ⟨_, h0, h1, h2⟩ | ⟨_, h0, h1, h2⟩ |
      ⟨_, h0, h1, h2⟩ | ⟨_, h0, h1, h2⟩ | ⟨_, h0, h1, h2⟩
    · rw [← h0]; exact hy0w
    · rw [← h2]; exact hy2w
    · rw [← h1]; exact hy1w
    · rw [← h0]; exact hy0w
    · rw [← h2]; exact hy2w
    · rw [← h1]; exact hy1w
  have h1w : x₁ ≠ w := by
    rcases hperm' with ⟨_, h0, h1, h2⟩ | ⟨_, h0, h1, h2⟩ | ⟨_, h0, h1, h2⟩ |
      ⟨_, h0, h1, h2⟩ | ⟨_, h0, h1, h2⟩ | ⟨_, h0, h1, h2⟩
    · rw [← h1]; exact hy1w
    · rw [← h0]; exact hy0w
    · rw [← h2]; exact hy2w
    · rw [← h2]; exact hy2w
    · rw [← h1]; exact hy1w
    · rw [← h0]; exact hy0w
  have h2w : x₂ ≠ w := by
    rcases hperm' with ⟨_, h0, h1, h2⟩ | ⟨_, h0, h1, h2⟩ | ⟨_, h0, h1, h2⟩ |
      ⟨_, h0, h1, h2⟩ | ⟨_, h0, h1, h2⟩ | ⟨_, h0, h1, h2⟩
    · rw [← h2]; exact hy2w
    · rw [← h1]; exact hy1w
    · rw [← h0]; exact hy0w
    · rw [← h1]; exact hy1w
    · rw [← h0]; exact hy0w
    · rw [← h2]; exact hy2w
  have huw : u ≠ w := by
    intro heq
    obtain ⟨v, hv1, hv2⟩ := hne
    rcases ht₁_all v hv1 with rfl | rfl | rfl | rfl
    · exact hv2 hx₀_2
    · exact hv2 hx₁_2
    · exact hv2 hx₂_2
    · change u ∉ t₂ at hv2
      rw [heq] at hv2
      exact hv2 hw_2
  -- Define bipyramid map on openBipyr
  let bMap : E → Realiz code := bipyrMap code t₁ t₂ ht₁_mem ht₂_mem x₀ x₁ x₂ u w
    (ht₁_lt _ hx₀_1) (ht₁_lt _ hx₁_1) (ht₁_lt _ hx₂_1) (ht₁_lt _ hu_1) (ht₂_lt _ hw_2)
    hx₀_1 hx₁_1 hx₂_1 hu_1 hx₀_2 hx₁_2 hx₂_2 hw_2
  have hbc : ContinuousOn bMap openBipyr :=
    bipyrMap_continuousOn code t₁ t₂ ht₁_mem ht₂_mem x₀ x₁ x₂ u w
      (ht₁_lt _ hx₀_1) (ht₁_lt _ hx₁_1) (ht₁_lt _ hx₂_1) (ht₁_lt _ hu_1) (ht₂_lt _ hw_2)
      hx₀_1 hx₁_1 hx₂_1 hu_1 hx₀_2 hx₁_2 hx₂_2 hw_2
  have hbi : InjOn bMap openBipyr :=
    bipyrMap_injOn code t₁ t₂ ht₁_mem ht₂_mem x₀ x₁ x₂ u w
      (ht₁_lt _ hx₀_1) (ht₁_lt _ hx₁_1) (ht₁_lt _ hx₂_1) (ht₁_lt _ hu_1) (ht₂_lt _ hw_2)
      hx₀_1 hx₁_1 hx₂_1 hu_1 hx₀_2 hx₁_2 hx₂_2 hw_2
      h01 h02 h0u h0w h12 h1u h1w h2u h2w huw
  -- Segment invariance: mfldLocDeg at qNeg = mfldLocDeg at bary
  let seg : ℝ → E := fun s => vec3 (1 / 4) (1 / 4) s
  have hseg_c : Continuous seg := by
    have hseg_eq_aff : seg = fun s => bary + (s - 1 / 4) • vec3 0 0 1 := by
      funext s; ext k; fin_cases k <;> simp [seg, bary, vec3_0, vec3_1, vec3_2]
    rw [hseg_eq_aff]
    exact continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
  have hseg_W : ∀ s ∈ Icc (-1 / 4 : ℝ) (1 / 4 : ℝ), seg s ∈ openBipyr := by
    intro s ⟨hs0, hs1⟩
    simp only [openBipyr, mem_ofPred_eq, seg, vec3_0, vec3_1, vec3_2]
    have habs : |s| ≤ 1 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
    refine ⟨by norm_num, by norm_num, by linarith⟩
  have hseg_eq : mfldLocDeg c bMap openBipyr qNeg = mfldLocDeg c bMap openBipyr bary :=
    mfldLocDeg_const_on_segment hpos isOpen_openBipyr hbc hbi (by norm_num) seg hseg_c.continuousOn hseg_W
  -- Relate bary side to tetDeg i
  let φ₁ := tetMap code t₁ ht₁_mem ht₁_len ht₁_lt
  have hφ₁c : ContinuousOn φ₁ openSimplex := tetMap_continuousOn code t₁ ht₁_mem ht₁_len ht₁_lt
  have hφ₁i : InjOn φ₁ openSimplex := tetMap_injOn code t₁ ht₁_mem ht₁_len ht₁_nd ht₁_lt
  have hd₁_eq : tetDeg code c htets i = mfldLocDeg c φ₁ openSimplex bary := by
    unfold tetDeg; rw [dif_pos hi]
  let L₁ : E →L[ℝ] E := matCLM (slotMat p)
  have hL₁_det : ContinuousLinearMap.det L₁ = if p % 2 = 1 then 1 else -1 := by
    rw [matCLM_det, slotMat_det p hp]
  have hside₁ : mfldLocDeg c bMap openBipyr bary =
      (if p % 2 = 1 then (1 : ℤ) else -1) * mfldLocDeg c φ₁ openSimplex bary := by
    let U₁ : Set E := {d : E | bary + d ∈ openBipyr ∧ 0 < (bary + d) 2}
    have hU₁o : IsOpen U₁ := by
      have hadd : Continuous (fun d : E => bary + d) := continuous_const.add continuous_id
      have hz2 : Continuous (fun d : E => (bary + d) 2) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp hadd
      exact (isOpen_openBipyr.preimage hadd).inter (isOpen_lt continuous_const hz2)
    have h0U₁ : (0 : E) ∈ U₁ := by
      refine ⟨by simpa using bary_mem_openBipyr, ?_⟩
      simp [bary]
    let A₁ : E → E := fun d => bary + L₁ d
    have hA₁c : Continuous A₁ := continuous_const.add L₁.continuous
    have hA₁U : IsOpen (A₁ ⁻¹' openSimplex) := isOpen_openSimplex.preimage hA₁c
    have h0A₁ : (0 : E) ∈ A₁ ⁻¹' openSimplex := by
      simpa [A₁] using bary_mem_openSimplex
    have hshift : mfldLocDeg c (fun d => bMap (bary + d)) ((fun d => bary + d) ⁻¹' openBipyr) 0 =
        mfldLocDeg c bMap openBipyr bary := by
      have h := mfldLocDeg_comp_affine_pos c isOpen_openBipyr bary_mem_openBipyr hbc hbi
        (L := ContinuousLinearMap.id ℝ E)
        (by change 0 < LinearMap.det (LinearMap.id : E →ₗ[ℝ] E); rw [LinearMap.det_id]; norm_num)
      simpa using h
    have hU₁_sub : U₁ ⊆ (fun d => bary + d) ⁻¹' openBipyr := fun d hd => hd.1
    have hcongr1 : mfldLocDeg c (fun d => bMap (bary + d)) ((fun d => bary + d) ⁻¹' openBipyr) 0 =
        mfldLocDeg c (fun d => φ₁ (A₁ d)) (A₁ ⁻¹' openSimplex) 0 := by
      have hadd_c : Continuous (fun d : E => bary + d) := continuous_const.add continuous_id
      have hbc' : ContinuousOn (fun d => bMap (bary + d)) ((fun d => bary + d) ⁻¹' openBipyr) :=
        hbc.comp hadd_c.continuousOn (mapsTo_preimage _ _)
      have hbi' : InjOn (fun d => bMap (bary + d)) ((fun d => bary + d) ⁻¹' openBipyr) :=
        fun a ha b hb h => add_left_cancel (hbi ha hb h)
      have hA₁_inj : Function.Injective A₁ := fun a b h =>
        clm_inj_of_det_ne_zero L₁ (by rw [hL₁_det]; split_ifs <;> norm_num) (add_left_cancel h)
      have hφ₁A_c : ContinuousOn (fun d => φ₁ (A₁ d)) (A₁ ⁻¹' openSimplex) :=
        hφ₁c.comp hA₁c.continuousOn (mapsTo_preimage _ _)
      have hφ₁A_i : InjOn (fun d => φ₁ (A₁ d)) (A₁ ⁻¹' openSimplex) :=
        fun a ha b hb h => hA₁_inj (hφ₁i ha hb h)
      have hsub_open : IsOpen (U₁ ∩ A₁ ⁻¹' openSimplex) := hU₁o.inter hA₁U
      have hEq : ∀ d ∈ (U₁ ∩ A₁ ⁻¹' openSimplex), bMap (bary + d) = φ₁ (A₁ d) := by
        intro d ⟨⟨hdb, hdpos⟩, hdS⟩
        apply Subtype.ext
        change (bipyrMap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bary + d)).val =
          (tetMap _ _ _ _ _ (A₁ d)).val
        simp only [bipyrMap, tetMap, hdb, show A₁ d ∈ openSimplex from hdS, ↓reduceDIte]
        exact fiveVec_pos_eq_fourVec code.1 x₀ x₁ x₂ u w p hp t₁ ht₁_len hf₁_eq rfl d hdpos.le
      have hcA := mfldLocDeg_congr_open c (isOpen_openBipyr.preimage hadd_c) hsub_open
        (by simpa using bary_mem_openBipyr) ⟨h0U₁, h0A₁⟩
        hbc' hbi'
        (hbc'.mono (inter_subset_left.trans hU₁_sub)) (hbi'.mono (inter_subset_left.trans hU₁_sub))
        (fun _ _ => rfl)
      have hcB := mfldLocDeg_congr_open c hsub_open hA₁U ⟨h0U₁, h0A₁⟩ h0A₁
        (hbc'.mono (inter_subset_left.trans hU₁_sub)) (hbi'.mono (inter_subset_left.trans hU₁_sub))
        hφ₁A_c hφ₁A_i (fun d hd => hEq d hd.1)
      exact hcA.trans hcB
    rw [← hshift, hcongr1]
    by_cases hp1 : p % 2 = 1
    · rw [if_pos hp1, one_mul]
      exact mfldLocDeg_comp_affine_pos c isOpen_openSimplex bary_mem_openSimplex hφ₁c hφ₁i
        (by rw [hL₁_det, if_pos hp1]; norm_num)
    · rw [if_neg hp1, neg_one_mul]
      exact mfldLocDeg_comp_affine_neg c isOpen_openSimplex bary_mem_openSimplex hφ₁c hφ₁i
        (by rw [hL₁_det, if_neg hp1]; norm_num)
  -- Relate qNeg side to tetDeg j
  let φ₂ := tetMap code t₂ ht₂_mem ht₂_len ht₂_lt
  have hφ₂c : ContinuousOn φ₂ openSimplex := tetMap_continuousOn code t₂ ht₂_mem ht₂_len ht₂_lt
  have hφ₂i : InjOn φ₂ openSimplex := tetMap_injOn code t₂ ht₂_mem ht₂_len ht₂_nd ht₂_lt
  have hd₂_eq : tetDeg code c htets j = mfldLocDeg c φ₂ openSimplex bary := by
    unfold tetDeg; rw [dif_pos hj]
  let M₂ : Matrix (Fin 3) (Fin 3) ℝ := slotMat q * (permMat idx * reflMat)
  let L₂ : E →L[ℝ] E := matCLM M₂
  have hL₂_det : ContinuousLinearMap.det L₂ =
      -(if q % 2 = 1 then (1 : ℝ) else -1) * (if idx.val < 3 then (1 : ℝ) else -1) := by
    rw [matCLM_det, Matrix.det_mul, Matrix.det_mul, slotMat_det q hq, permMat_det idx, reflMat_det]
    ring
  have hside₂ : mfldLocDeg c bMap openBipyr qNeg =
      -(if q % 2 = 1 then (1 : ℤ) else -1) * (if idx.val < 3 then (1 : ℤ) else -1) *
        mfldLocDeg c φ₂ openSimplex bary := by
    let U₂ : Set E := {d : E | qNeg + d ∈ openBipyr ∧ (qNeg + d) 2 < 0}
    have hU₂o : IsOpen U₂ := by
      have hadd : Continuous (fun d : E => qNeg + d) := continuous_const.add continuous_id
      have hz2 : Continuous (fun d : E => (qNeg + d) 2) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp hadd
      exact (isOpen_openBipyr.preimage hadd).inter (isOpen_lt hz2 continuous_const)
    have h0U₂ : (0 : E) ∈ U₂ := by
      refine ⟨by simpa using qNeg_mem_openBipyr, ?_⟩
      simp [qNeg]; norm_num
    let A₂ : E → E := fun d => bary + L₂ d
    have hA₂c : Continuous A₂ := continuous_const.add L₂.continuous
    have hA₂U : IsOpen (A₂ ⁻¹' openSimplex) := isOpen_openSimplex.preimage hA₂c
    have h0A₂ : (0 : E) ∈ A₂ ⁻¹' openSimplex := by
      simpa [A₂] using bary_mem_openSimplex
    have hshift : mfldLocDeg c (fun d => bMap (qNeg + d)) ((fun d => qNeg + d) ⁻¹' openBipyr) 0 =
        mfldLocDeg c bMap openBipyr qNeg := by
      have h := mfldLocDeg_comp_affine_pos c isOpen_openBipyr qNeg_mem_openBipyr hbc hbi
        (L := ContinuousLinearMap.id ℝ E)
        (by change 0 < LinearMap.det (LinearMap.id : E →ₗ[ℝ] E); rw [LinearMap.det_id]; norm_num)
      simpa using h
    have hU₂_sub : U₂ ⊆ (fun d => qNeg + d) ⁻¹' openBipyr := fun d hd => hd.1
    have hcongr2 : mfldLocDeg c (fun d => bMap (qNeg + d)) ((fun d => qNeg + d) ⁻¹' openBipyr) 0 =
        mfldLocDeg c (fun d => φ₂ (A₂ d)) (A₂ ⁻¹' openSimplex) 0 := by
      have hadd_c : Continuous (fun d : E => qNeg + d) := continuous_const.add continuous_id
      have hbc' : ContinuousOn (fun d => bMap (qNeg + d)) ((fun d => qNeg + d) ⁻¹' openBipyr) :=
        hbc.comp hadd_c.continuousOn (mapsTo_preimage _ _)
      have hbi' : InjOn (fun d => bMap (qNeg + d)) ((fun d => qNeg + d) ⁻¹' openBipyr) :=
        fun a ha b hb h => add_left_cancel (hbi ha hb h)
      have hA₂_inj : Function.Injective A₂ := fun a b h =>
        clm_inj_of_det_ne_zero L₂ (by rw [hL₂_det]; split_ifs <;> norm_num) (add_left_cancel h)
      have hφ₂A_c : ContinuousOn (fun d => φ₂ (A₂ d)) (A₂ ⁻¹' openSimplex) :=
        hφ₂c.comp hA₂c.continuousOn (mapsTo_preimage _ _)
      have hφ₂A_i : InjOn (fun d => φ₂ (A₂ d)) (A₂ ⁻¹' openSimplex) :=
        fun a ha b hb h => hA₂_inj (hφ₂i ha hb h)
      have hsub_open : IsOpen (U₂ ∩ A₂ ⁻¹' openSimplex) := hU₂o.inter hA₂U
      have hEq : ∀ d ∈ (U₂ ∩ A₂ ⁻¹' openSimplex), bMap (qNeg + d) = φ₂ (A₂ d) := by
        intro d ⟨⟨hdb, hdneg⟩, hdS⟩
        apply Subtype.ext
        change (bipyrMap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (qNeg + d)).val =
          (tetMap _ _ _ _ _ (A₂ d)).val
        simp only [bipyrMap, tetMap, hdb, show A₂ d ∈ openSimplex from hdS, ↓reduceDIte]
        calc fiveVec code.1 x₀ x₁ x₂ u w (qNeg + d)
            = fourVec code.1 y₀ y₁ y₂ w (bary + matCLM (permMat idx * reflMat) d) :=
              fiveVec_neg_eq_fourVec_std code.1 x₀ x₁ x₂ u w idx y₀ y₁ y₂ hperm' d hdneg.le
        _ = fourVec code.1 (t₂.getD 0 0) (t₂.getD 1 0) (t₂.getD 2 0) (t₂.getD 3 0)
              (bary + matCLM (slotMat q) (matCLM (permMat idx * reflMat) d)) :=
              fourVec_std_eq_slot code.1 y₀ y₁ y₂ w q hq t₂ ht₂_len hf₂_eq rfl _
        _ = fourVec code.1 (t₂.getD 0 0) (t₂.getD 1 0) (t₂.getD 2 0) (t₂.getD 3 0) (A₂ d) := by
              rw [← matCLM_mul]
      have hcA := mfldLocDeg_congr_open c (isOpen_openBipyr.preimage hadd_c) hsub_open
        (by simpa using qNeg_mem_openBipyr) ⟨h0U₂, h0A₂⟩
        hbc' hbi'
        (hbc'.mono (inter_subset_left.trans hU₂_sub)) (hbi'.mono (inter_subset_left.trans hU₂_sub))
        (fun _ _ => rfl)
      have hcB := mfldLocDeg_congr_open c hsub_open hA₂U ⟨h0U₂, h0A₂⟩ h0A₂
        (hbc'.mono (inter_subset_left.trans hU₂_sub)) (hbi'.mono (inter_subset_left.trans hU₂_sub))
        hφ₂A_c hφ₂A_i (fun d hd => hEq d hd.1)
      exact hcA.trans hcB
    rw [← hshift, hcongr2]
    by_cases hq1 : q % 2 = 1 <;> by_cases hcyc : idx.val < 3
    · simp only [hq1, hcyc, ↓reduceIte, neg_mul, one_mul]
      exact mfldLocDeg_comp_affine_neg c isOpen_openSimplex bary_mem_openSimplex hφ₂c hφ₂i
        (by rw [hL₂_det, if_pos hq1, if_pos hcyc]; norm_num)
    · simp only [hq1, hcyc, ↓reduceIte, mul_neg, mul_one, neg_neg, one_mul]
      exact mfldLocDeg_comp_affine_pos c isOpen_openSimplex bary_mem_openSimplex hφ₂c hφ₂i
        (by rw [hL₂_det, if_pos hq1, if_neg hcyc]; norm_num)
    · simp only [hq1, hcyc, ↓reduceIte, neg_neg, one_mul]
      exact mfldLocDeg_comp_affine_pos c isOpen_openSimplex bary_mem_openSimplex hφ₂c hφ₂i
        (by rw [hL₂_det, if_neg hq1, if_pos hcyc]; norm_num)
    · simp only [hq1, hcyc, ↓reduceIte, neg_neg, one_mul, neg_one_mul]
      exact mfldLocDeg_comp_affine_neg c isOpen_openSimplex bary_mem_openSimplex hφ₂c hφ₂i
        (by rw [hL₂_det, if_neg hq1, if_neg hcyc]; norm_num)
  rw [hd₁_eq, hd₂_eq, ← hside₁, ← hside₂, hseg_eq]

end OrientBridge

namespace OrientBridge

lemma sign_rel_cyclic {d₁ d₂ : ℤ} (_hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) {p q : ℕ}
    (hrel : (if p % 2 = 1 then (1 : ℤ) else -1) * d₁ =
      -(if q % 2 = 1 then (1 : ℤ) else -1) * (1 : ℤ) * d₂) :
    (decide (d₁ < 0) != decide (p % 2 = 1)) ≠ (decide (d₂ < 0) != decide (q % 2 = 1)) := by
  by_cases hp : p % 2 = 1 <;> by_cases hq : q % 2 = 1 <;>
    by_cases h1 : d₁ < 0 <;> by_cases h2 : d₂ < 0 <;>
    simp only [hp, hq, h1, h2, ↓reduceIte, decide_true, decide_false, bne_self_eq_false,
      Bool.bne_false, Bool.false_bne, ne_eq, Bool.true_eq_false, Bool.false_eq_true,
      not_false_eq_true] at hrel ⊢ <;> omega

lemma sign_rel_rev {d₁ d₂ : ℤ} (_hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) {p q : ℕ}
    (hrel : (if p % 2 = 1 then (1 : ℤ) else -1) * d₁ =
      -(if q % 2 = 1 then (1 : ℤ) else -1) * (-1 : ℤ) * d₂) :
    (decide (d₁ < 0) != decide (p % 2 = 1)) = (decide (d₂ < 0) != decide (q % 2 = 1)) := by
  by_cases hp : p % 2 = 1 <;> by_cases hq : q % 2 = 1 <;>
    by_cases h1 : d₁ < 0 <;> by_cases h2 : d₂ < 0 <;>
    simp only [hp, hq, h1, h2, ↓reduceIte, decide_true, decide_false, bne_self_eq_false,
      Bool.bne_false, Bool.false_bne] at hrel ⊢ <;> omega

end OrientBridge

theorem OMA.solution :
    OMA.R_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere_R1_H1_R1.H2 := by
  intro code hclosed horient
  obtain ⟨htets, _⟩ := hclosed
  obtain ⟨c, hsm, hpos⟩ := horient
  let := c
  let := hsm
  let φ : ℕ → Bool := fun i => decide (OrientBridge.tetDeg code c htets i < 0)
  let mask : ℕ := ∑ i ∈ Finset.range code.2.length, if φ i then 2 ^ i else 0
  have hbit : ∀ k < code.2.length, decide ((mask / 2 ^ k) % 2 = 1) = φ k := by
    intro k hk
    have hs :=
      OMA.R_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere_R1_H1_R1.sum_digits_spec
        φ code.2.length k hk
    by_cases h : φ k = true
    · rw [h]
      exact decide_eq_true (hs.mpr h)
    · have hf : φ k = false := Bool.eq_false_iff.mpr h
      have hne : ¬ (mask / 2 ^ k % 2 = 1) := fun h1 => h (hs.mp h1)
      rw [hf]
      exact decide_eq_false hne
  apply OMA.R_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere_R1_H1_R1.evenCycleFree_of_maskWorks
    code mask
  intro i hi j hj t₁ t₂ hguard p hp q hq f₁ f₂ x₀ x₁ x₂ s₁ s₂ _hlen
  have hd₁ : OrientBridge.tetDeg code c htets i ≠ 0 := OrientBridge.tetDeg_ne_zero code c htets i
  have hd₂ : OrientBridge.tetDeg code c htets j ≠ 0 := OrientBridge.tetDeg_ne_zero code c htets j
  have hs₁ : s₁ = (decide (OrientBridge.tetDeg code c htets i < 0) != decide (p % 2 = 1)) := by
    dsimp only [s₁]; rw [hbit i hi]
  have hs₂ : s₂ = (decide (OrientBridge.tetDeg code c htets j < 0) != decide (q % 2 = 1)) := by
    dsimp only [s₂]; rw [hbit j hj]
  rw [hs₁, hs₂]
  constructor
  · intro hcyc
    rcases hcyc with h0 | h1 | h2
    · have hrel := OrientBridge.adjacent_tetDeg_rel code htets hpos hi hj hguard hp hq (idx := 0)
        (Or.inl ⟨rfl, h0⟩)
      simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte] at hrel
      exact OrientBridge.sign_rel_cyclic hd₁ hd₂ hrel
    · have hrel := OrientBridge.adjacent_tetDeg_rel code htets hpos hi hj hguard hp hq (idx := 1)
        (Or.inr (Or.inl ⟨rfl, h1⟩))
      simp only [Fin.val_one, show (1 : ℕ) < 3 by omega, ↓reduceIte] at hrel
      exact OrientBridge.sign_rel_cyclic hd₁ hd₂ hrel
    · have hrel := OrientBridge.adjacent_tetDeg_rel code htets hpos hi hj hguard hp hq (idx := 2)
        (Or.inr (Or.inr (Or.inl ⟨rfl, h2⟩)))
      simp only [Fin.val_two, show (2 : ℕ) < 3 by omega, ↓reduceIte] at hrel
      exact OrientBridge.sign_rel_cyclic hd₁ hd₂ hrel
  · intro hrev
    rcases hrev with h3 | h4 | h5
    · have hrel := OrientBridge.adjacent_tetDeg_rel code htets hpos hi hj hguard hp hq (idx := 3)
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h3⟩))))
      simp only [show ¬ ((3 : Fin 6).val < 3) by decide, ↓reduceIte] at hrel
      exact OrientBridge.sign_rel_rev hd₁ hd₂ hrel
    · have hrel := OrientBridge.adjacent_tetDeg_rel code htets hpos hi hj hguard hp hq (idx := 4)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h4⟩)))))
      simp only [show ¬ ((4 : Fin 6).val < 3) by decide, ↓reduceIte] at hrel
      exact OrientBridge.sign_rel_rev hd₁ hd₂ hrel
    · have hrel := OrientBridge.adjacent_tetDeg_rel code htets hpos hi hj hguard hp hq (idx := 5)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h5⟩)))))
      simp only [show ¬ ((5 : Fin 6).val < 3) by decide, ↓reduceIte] at hrel
      exact OrientBridge.sign_rel_rev hd₁ hd₂ hrel
