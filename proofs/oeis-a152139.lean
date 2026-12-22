import OMAStatements.S_oeis_a152139

/-!
# OEIS A152139: four letters for two-word correlation classes

Original conjecture: Paul Leopardi (OEIS A152139).
Proof method: canonical equivalence classes of overlapping positions and a
greedy palette ordered by boundary depth. A new overlap would have a witness
in one of four boundary windows. Their profile signatures bound the
forbidden colours by three, including the long asymmetric case.
-/

/- Module: BoundaryGeometry -/

namespace A152139

abbrev Pos (m : ℕ) := Bool × Fin m
abbrev Paint (m : ℕ) (α : Type*) := Pos m → α

def left {m : ℕ} (p : Pos m) : ℕ := p.2.val
def right {m : ℕ} (p : Pos m) : ℕ := m - 1 - left p

def Hit {m : ℕ} {α : Type*} (W : Paint m α) (u v : Bool) (s : ℕ) : Prop :=
  ∀ i j : Fin m, i.val = s + j.val → W (u,i) = W (v,j)

def Arc {m : ℕ} {α : Type*} (W : Paint m α) (p q : Pos m) : Prop :=
  ∃ s, Hit W p.1 q.1 s ∧ left p = s + left q

def Edge {m : ℕ} {α : Type*} (W : Paint m α) (p q : Pos m) : Prop :=
  Arc W p q ∨ Arc W q p

abbrev Same {m : ℕ} {α : Type*} (W : Paint m α) := Relation.ReflTransGen (Edge W)

theorem left_lt {m : ℕ} (p : Pos m) : left p < m := p.2.isLt

theorem marg_eq {m : ℕ} (p : Pos m) : left p + right p + 1 = m := by
  have := left_lt p
  unfold right
  omega

theorem arc_left_ge {m : ℕ} {α : Type*} {W : Paint m α} {p q : Pos m}
    (h : Arc W p q) : left q ≤ left p := by
  rcases h with ⟨s,-,hs⟩
  omega

theorem arc_right_le {m : ℕ} {α : Type*} {W : Paint m α} {p q : Pos m}
    (h : Arc W p q) : right p ≤ right q := by
  have h₁ := marg_eq p
  have h₂ := marg_eq q
  have h₃ := arc_left_ge h
  omega

theorem edge_no_strict_drop {m : ℕ} {α : Type*} {W : Paint m α} {p q : Pos m}
    (e : Edge W p q) : ¬ (left q < left p ∧ right q < right p) := by
  rintro ⟨hp,hq⟩
  rcases e with a | a
  · exact (Nat.not_lt_of_ge (arc_right_le a)) hq
  · exact (Nat.not_lt_of_ge (arc_left_ge a)) hp

theorem edge_symm {m : ℕ} {α : Type*} {W : Paint m α} {p q : Pos m}
    (h : Edge W p q) : Edge W q p := h.symm

theorem arc_color {m : ℕ} {α : Type*} {W : Paint m α} {p q : Pos m} (h : Arc W p q) :
    W p = W q := by
  rcases p with ⟨u,i⟩
  rcases q with ⟨v,j⟩
  rcases h with ⟨s,h,he⟩
  exact h i j he

theorem edge_color {m : ℕ} {α : Type*} {W : Paint m α} {p q : Pos m} (h : Edge W p q) :
    W p = W q := h.elim arc_color (fun g => (arc_color g).symm)

theorem same_color {m : ℕ} {α : Type*} {W : Paint m α} {p q : Pos m} (h : Same W p q) :
    W p = W q := by
  induction h with
  | refl => rfl
  | tail h e ih => exact ih.trans (edge_color e)

theorem same_symm {m : ℕ} {α : Type*} {W : Paint m α} {p q : Pos m} (h : Same W p q) :
    Same W q p := by
  induction h with
  | refl => exact .refl
  | tail h e ih => exact (Relation.ReflTransGen.single (edge_symm e)).trans ih

abbrev Valid {m : ℕ} (p : Pos m) (z : ℤ) : Prop := 0 ≤ (left p : ℤ) + z ∧ (left p : ℤ) + z < m

def shift {m : ℕ} (p : Pos m) (z : ℤ) : Pos m :=
  if h : Valid p z then ⟨p.1,⟨((left p : ℤ) + z).toNat, by
    rcases h with ⟨h₀,h₁⟩
    omega⟩⟩ else p

theorem shift_of_valid {m : ℕ} (p : Pos m) (z : ℤ) (h : Valid p z) :
    (shift p z).1 = p.1 ∧ (left (shift p z) : ℤ) = (left p : ℤ) + z := by
  unfold shift
  rw [dif_pos h]
  exact ⟨rfl, Int.toNat_of_nonneg h.1⟩

theorem shift_right {m : ℕ} (p : Pos m) (z : ℤ) (h : Valid p z) :
    (right (shift p z) : ℤ) = (right p : ℤ) - z := by
  have := (shift_of_valid p z h).2
  have := marg_eq (shift p z)
  have := marg_eq p
  omega

theorem valid_of_margins {m : ℕ} {p : Pos m} {a b : ℕ} {z : ℤ}
    (ha : a ≤ left p) (hb : b ≤ right p) (hz : -(a : ℤ) ≤ z ∧ z ≤ b) :
    Valid p z := by
  have := marg_eq p
  unfold Valid
  omega

theorem arc_shift {m : ℕ} {α : Type*} {W : Paint m α} {p q : Pos m}
    (h : Arc W p q) (z : ℤ) (hp : Valid p z) (hq : Valid q z) :
    Arc W (shift p z) (shift q z) := by
  rcases h with ⟨s,hh,he⟩
  have ap := shift_of_valid p z hp
  have aq := shift_of_valid q z hq
  refine ⟨s, ?_, ?_⟩
  · rwa [ap.1,aq.1]
  · omega

theorem edge_shift {m : ℕ} {α : Type*} {W : Paint m α} {p q : Pos m}
    (h : Edge W p q) (z : ℤ) (hp : Valid p z) (hq : Valid q z) :
    Edge W (shift p z) (shift q z) :=
  h.elim (fun a => Or.inl (arc_shift a z hp hq)) (fun a => Or.inr (arc_shift a z hq hp))

theorem same_shift_window {m : ℕ} {α : Type*} {W : Paint m α} {p q : Pos m}
    (h : Same W p q) (z : ℤ)
    (inside : ∀ r, Same W p r → Valid r z) :
    Same W (shift p z) (shift q z) := by
  induction h with
  | refl => exact .refl
  | tail h e ih =>
    exact .tail ih (edge_shift e z (inside _ h) (inside _ (.tail h e)))

theorem same_shift_of_margins {m : ℕ} {α : Type*} {W : Paint m α} {p q : Pos m}
    (h : Same W p q) (a b : ℕ) (z : ℤ)
    (inside : ∀ r, Same W p r → a ≤ left r ∧ b ≤ right r) (hz : -(a:ℤ) ≤ z ∧ z ≤ b) :
    Same W (shift p z) (shift q z) :=
  same_shift_window h z (fun r hr => valid_of_margins (inside r hr).1 (inside r hr).2 hz)

end A152139

/- Module: Components -/

namespace A152139

open Classical

noncomputable def component {m : ℕ} {α : Type*} (W : Paint m α) (p : Pos m) : Finset (Pos m) :=
  Finset.univ.filter (Same W p)

theorem mem_component {m : ℕ} {α : Type*} {W : Paint m α} {p q : Pos m} :
    q ∈ component W p ↔ Same W p q := by
  simp [component]

theorem component_nonempty {m : ℕ} {α : Type*} (W : Paint m α) (p : Pos m) :
    (component W p).Nonempty := ⟨p, mem_component.mpr .refl⟩

theorem component_eq_iff {m : ℕ} {α : Type*} {W : Paint m α} {p q : Pos m} :
    component W p = component W q ↔ Same W p q := by
  constructor
  · intro h
    exact mem_component.mp (h ▸ (mem_component.mpr (.refl : Same W p p)) :
      p ∈ component W q) |> same_symm
  · intro h
    ext r
    simp only [mem_component]
    exact ⟨fun k => (same_symm h).trans k,fun k => h.trans k⟩

noncomputable def minimumOn {m : ℕ} {α : Type*} (W : Paint m α) (p : Pos m)
    (f : Pos m → ℕ) : ℕ :=
  ((component W p).image f).min' ((component_nonempty W p).image f)

theorem minimumOn_le {m : ℕ} {α : Type*} {W : Paint m α} {p q : Pos m} (f : Pos m → ℕ)
    (h : Same W p q) : minimumOn W p f ≤ f q :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem f (mem_component.mpr h))

theorem minimumOn_attain {m : ℕ} {α : Type*} (W : Paint m α) (p : Pos m) (f : Pos m → ℕ) :
    ∃ q, Same W p q ∧ f q = minimumOn W p f := by
  obtain ⟨q,hq,he⟩ := Finset.mem_image.mp
    (Finset.min'_mem ((component W p).image f) ((component_nonempty W p).image f))
  exact ⟨q,mem_component.mp hq,he⟩

noncomputable abbrev minL {m : ℕ} {α : Type*} (W : Paint m α) (p : Pos m) := minimumOn W p left
noncomputable abbrev minR {m : ℕ} {α : Type*} (W : Paint m α) (p : Pos m) := minimumOn W p right
noncomputable def depth {m : ℕ} {α : Type*} (W : Paint m α) (p : Pos m) :=
  min (minL W p) (minR W p)

theorem common_neighborhood {m : ℕ} {α : Type*} {W : Paint m α} {p q : Pos m}
    (h : Same W p q) (z : ℤ) (hz : -(minL W p : ℤ) ≤ z ∧ z ≤ minR W p) :
    Same W (shift p z) (shift q z) :=
  same_shift_of_margins h _ _ z (fun r hr => ⟨minimumOn_le left hr,minimumOn_le right hr⟩) hz

theorem no_repeat_in_neighborhood {m : ℕ} {α : Type*} {W : Paint m α} (p : Pos m)
    (z : ℤ) (hz : -(minL W p : ℤ) ≤ z ∧ z ≤ minR W p) (hne : z ≠ 0) :
    ¬ Same W p (shift p z) := by
  intro hc
  by_cases hneg : z < 0
  · obtain ⟨q,hq,hmin⟩ := minimumOn_attain W p left
    have ha : Valid q z := valid_of_margins (minimumOn_le left hq) (minimumOn_le right hq) hz
    have hw := hc.trans (common_neighborhood hq z hz)
    have hle : minL W p ≤ left (shift q z) := minimumOn_le left hw
    have hshift := (shift_of_valid q z ha).2
    change left q = minL W p at hmin
    omega
  · obtain ⟨q,hq,hmin⟩ := minimumOn_attain W p right
    have ha : Valid q z := valid_of_margins (minimumOn_le left hq) (minimumOn_le right hq) hz
    have hw := hc.trans (common_neighborhood hq z hz)
    have hle : minR W p ≤ right (shift q z) := minimumOn_le right hw
    have hshift := shift_right q z ha
    change right q = minR W p at hmin
    omega

/-- A class of depth at most d contains a position in one boundary window. -/
theorem class_has_shallow {m : ℕ} {α : Type*} {W : Paint m α} {p : Pos m}
    {d : ℕ} (h : depth W p ≤ d) :
    ∃ q, Same W p q ∧ (left q ≤ d ∨ right q ≤ d) := by
  by_cases hL : minL W p ≤ d
  · obtain ⟨q,hq,he⟩ := minimumOn_attain W p left
    exact ⟨q,hq,Or.inl (he.le.trans hL)⟩
  · have hR : minR W p ≤ d := by
      unfold depth at h
      omega
    obtain ⟨q,hq,he⟩ := minimumOn_attain W p right
    exact ⟨q,hq,Or.inr (he.le.trans hR)⟩

end A152139

/- Module: BoundaryWitness -/

namespace A152139

def Deep {m : ℕ} (d : ℕ) (p : Pos m) : Prop := d < left p ∧ d < right p

def Shallow {m : ℕ} (d : ℕ) (p : Pos m) : Prop := left p ≤ d ∨ right p ≤ d

abbrev Restricted {m : ℕ} {α : Type*} (W : Paint m α) (d : ℕ) :=
  Relation.ReflTransGen (fun p q => Deep d p ∧ Edge W p q)

theorem deep_or_shallow {m : ℕ} (d : ℕ) (p : Pos m) : Deep d p ∨ Shallow d p := by
  unfold Deep Shallow
  omega

theorem restricted_or_first {m : ℕ} {α : Type*} {W : Paint m α} {d : ℕ} {p q : Pos m}
    (h : Same W p q) :
    Restricted W d p q ∨ ∃ u, Restricted W d p u ∧ Shallow d u := by
  induction h with
  | refl => exact Or.inl .refl
  | tail h e ih =>
    rcases ih with hr | hs
    · rcases deep_or_shallow d _ with hd | hs
      · exact Or.inl (.tail hr ⟨hd,e⟩)
      · exact Or.inr ⟨_,hr,hs⟩
    · exact Or.inr hs

theorem first_shallow {m : ℕ} {α : Type*} {W : Paint m α} {d : ℕ} {p q : Pos m}
    (h : Same W p q) (hq : Shallow d q) :
    ∃ u, Restricted W d p u ∧ Shallow d u :=
  (restricted_or_first (d := d) h).elim (fun hr => ⟨q,hr,hq⟩) id

theorem first_shallow_of_depth {m : ℕ} {α : Type*} {W : Paint m α} {d : ℕ} {p : Pos m}
    (h : depth W p ≤ d) : ∃ u, Restricted W d p u ∧ Shallow d u := by
  obtain ⟨q,hq,hq'⟩ := class_has_shallow h
  exact first_shallow hq hq'

def Complete {m : ℕ} (d : ℕ) (p : Pos m) : Prop :=
  (left p ≤ d ∧ d ≤ right p) ∨ (right p ≤ d ∧ d ≤ left p)

theorem complete_of_shallow {m : ℕ} {α : Type*} {W : Paint m α} {d : ℕ} {p q : Pos m}
    (h : Edge W p q) (hL : d ≤ left p) (hR : d ≤ right p) (hs : Shallow d q) :
    Complete d q := by
  have hn := edge_no_strict_drop h
  unfold Shallow at hs
  unfold Complete
  omega

/-- A first shallow endpoint cannot have both margins strictly smaller than d. -/
theorem restricted_complete {m : ℕ} {α β : Type*} {W : Paint m α} {Z : Paint m β}
    {d : ℕ} {x z y : Pos m} (first : Edge Z x z) (hxL : d ≤ left x)
    (hxR : d ≤ right x) (route : Restricted W d z y) (hs : Shallow d y) :
    Complete d y := by
  cases route with
  | refl => exact complete_of_shallow first hxL hxR hs
  | tail h e =>
    exact complete_of_shallow e.2 (Nat.le_of_lt e.1.1) (Nat.le_of_lt e.1.2) hs

theorem restricted_same {m : ℕ} {α : Type*} {W : Paint m α} {d : ℕ} {z y : Pos m}
    (route : Restricted W d z y) : Same W z y := by
  induction route with
  | refl => exact .refl
  | tail h e ih => exact .tail ih e.2

theorem restricted_translate {m : ℕ} {α : Type*} {W : Paint m α}
    {d a b : ℕ} {z y : Pos m} (route : Restricted W d z y)
    (inside : ∀ p, Restricted W d z p → Deep d p → a ≤ left p ∧ b ≤ right p)
    (hy : a ≤ left y ∧ b ≤ right y) (t : ℤ) (ht : -(a:ℤ) ≤ t ∧ t ≤ b) :
    Same W (shift z t) (shift y t) := by
  induction route with
  | refl => exact .refl
  | tail h e ih =>
    have hab := inside _ h e.1
    exact .tail (ih hab) (edge_shift e.2 t (valid_of_margins hab.1 hab.2 ht)
      (valid_of_margins hy.1 hy.2 ht))

end A152139

/- Module: GreedyWitness -/

namespace A152139

open Classical

abbrev Hue (m : ℕ) := Sum (Fin 4) (Finset (Pos m))

def Consistent {m : ℕ} {α β : Type*} (W : Paint m α) (Z : Paint m β) : Prop :=
  ∀ ⦃p q⦄, Same W p q → Z p = Z q

def SameTests {m : ℕ} {α β : Type*} (W : Paint m α) (Z : Paint m β) : Prop :=
  ∀ u v s, Hit W u v s ↔ Hit Z u v s

theorem consistent_hit {m : ℕ} {α β : Type*} {W : Paint m α} {Z : Paint m β} (hc : Consistent W Z)
    {u v : Bool} {s : ℕ} (h : Hit W u v s) : Hit Z u v s := by
  intro i j hij
  exact hc (.single (Or.inl ⟨s,h,hij⟩))

noncomputable def canonical {m : ℕ} {α : Type*} (W : Paint m α) : Paint m (Hue m) :=
  fun p => .inr (component W p)

theorem canonical_consistent {m : ℕ} {α : Type*} (W : Paint m α) :
    Consistent W (canonical W) := by
  intro p q h
  exact congrArg Sum.inr (component_eq_iff.mpr h)

theorem canonical_tests {m : ℕ} {α : Type*} (W : Paint m α) :
    SameTests W (canonical W) := by
  intro u v s
  refine ⟨consistent_hit (canonical_consistent W), ?_⟩
  intro H i j e
  have h := Sum.inr.inj (H i j e)
  exact same_color (component_eq_iff.mp h)

noncomputable def Trial {m : ℕ} {α : Type*} (W : Paint m α)
    (Z : Paint m (Hue m)) (x : Pos m) (c : Fin 4) : Paint m (Hue m) :=
  fun p => if Same W x p then Sum.inl c else Z p

theorem trial_of_same {m : ℕ} {α : Type*} {W : Paint m α} {Z : Paint m (Hue m)}
    {x p : Pos m} {c : Fin 4} (h : Same W x p) : Trial W Z x c p = .inl c := by
  simp [Trial,h]

theorem trial_of_not_same {m : ℕ} {α : Type*} {W : Paint m α} {Z : Paint m (Hue m)}
    {x p : Pos m} {c : Fin 4} (h : ¬ Same W x p) : Trial W Z x c p = Z p := by
  simp [Trial,h]

theorem trial_consistent {m : ℕ} {α : Type*} {W : Paint m α} {Z : Paint m (Hue m)}
    (hc : Consistent W Z) (x : Pos m) (c : Fin 4) : Consistent W (Trial W Z x c) := by
  intro p q hpq
  have e : Same W x p ↔ Same W x q := ⟨fun h => h.trans hpq,fun h => h.trans (same_symm hpq)⟩
  simp only [Trial,e,hc hpq]

/-- Any newly matching test compares a painted component with a component
which already carried that same palette hue. The edge is oriented either way. -/
theorem new_hit_has_edge {m : ℕ} {α : Type*} {W : Paint m α} {Z : Paint m (Hue m)}
    (hc : Consistent W Z) {x : Pos m} {c : Fin 4} {u v : Bool} {s : ℕ}
    (hnew : Hit (Trial W Z x c) u v s) (hold : ¬ Hit Z u v s) :
    ∃ p q, Same W x p ∧ ¬ Same W x q ∧ Z q = .inl c ∧ Edge (Trial W Z x c) p q := by
  unfold Hit at hold
  push_neg at hold
  obtain ⟨i,j,hij,hneq⟩ := hold
  let p : Pos m := (u,i)
  let q : Pos m := (v,j)
  have hArc : Arc (Trial W Z x c) p q := ⟨s,hnew,hij⟩
  have he : Trial W Z x c p = Trial W Z x c q := hnew i j hij
  by_cases hp : Same W x p
  · have hnq : ¬ Same W x q := fun hq => hneq (hc ((same_symm hp).trans hq))
    rw [trial_of_same hp,trial_of_not_same hnq] at he
    exact ⟨p,q,hp,hnq,he.symm,Or.inl hArc⟩
  · have hq : Same W x q := by
      by_contra hnq
      exact hneq ((trial_of_not_same hp).symm.trans (he.trans (trial_of_not_same hnq)))
    rw [trial_of_not_same hp,trial_of_same hq] at he
    exact ⟨q,p,hq,hp,he,Or.inr hArc⟩

/-- Any newly matching test has an ordinary witness in a complete left or right
window, provided that a previously colored class has depth no larger than x. -/
theorem new_hit_has_complete {m : ℕ} {α : Type*} {W : Paint m α} {Z : Paint m (Hue m)}
    (hc : Consistent W Z) {x : Pos m} {c : Fin 4} {u v : Bool} {s : ℕ}
    (bound : ∀ q, Z q = .inl c → depth W q ≤ depth W x)
    (hnew : Hit (Trial W Z x c) u v s) (hold : ¬ Hit Z u v s) :
    ∃ p z y, Same W x p ∧ ¬ Same W x z ∧ Z z = .inl c ∧
      Edge (Trial W Z x c) p z ∧ Restricted W (depth W x) z y ∧
      Complete (depth W x) y := by
  obtain ⟨p,z,hp,hz,hc',he⟩ := new_hit_has_edge hc hnew hold
  obtain ⟨y,hy,hs⟩ := first_shallow_of_depth (bound z hc')
  have hL : depth W x ≤ left p := (min_le_left ..).trans (minimumOn_le left hp)
  have hR : depth W x ≤ right p := (min_le_right ..).trans (minimumOn_le right hp)
  exact ⟨p,z,y,hp,hz,hc',he,hy,restricted_complete he hL hR hy hs⟩

end A152139

/- Module: WindowProfiles -/

namespace A152139

section Profiles

variable {α : Type*}

noncomputable def readHue (W : ℕ → α) (M : ℕ → Prop) (c : α) (j : ℕ) : α :=
  open Classical in if M j then c else W j

theorem readHue_marked {W : ℕ → α} {M : ℕ → Prop} {c : α} {j : ℕ} (h : M j) :
    readHue W M c j = c := by simp [readHue,h]

theorem readHue_ordinary {W : ℕ → α} {M : ℕ → Prop} {c : α} {j : ℕ} (h : ¬ M j) :
    readHue W M c j = W j := by simp [readHue,h]

structure Profile (W : ℕ → α) (M : ℕ → Prop) (a b : ℕ → α)
    (N d j : ℕ) (c : α) : Prop where
  pos : j < N
  value : readHue W M c j = c
  before : ∀ s : ℕ, 0 < s → s ≤ d → s ≤ j → readHue W M c (j-s) = a s
  after : ∀ s : ℕ, 0 < s → s ≤ d → j+s < N → readHue W M c (j+s) = b s

/-- The outer two ordinary witnesses of a short-spaced triple cannot have different hues. -/
theorem profile_triple {W : ℕ → α} {M : ℕ → Prop} {a b : ℕ → α}
    {N d i j k : ℕ} {ci cj ck : α}
    (Pi : Profile W M a b N d i ci) (Pj : Profile W M a b N d j cj)
    (Pk : Profile W M a b N d k ck) (hij : i<j) (hjk : j<k)
    (ht : j-i ≤ d) (hu : k-j ≤ d) (hMi : ¬ M i) (hMk : ¬ M k) :
    ci = ck := by
  let t := j-i
  let u := k-j
  have hty : j-t=i := by dsimp [t]; omega
  have huy : j+u=k := by dsimp [u]; omega
  have hmeet : k-t=i+u := by dsimp [t,u]; omega
  have hti : 0<t := by dsimp [t]; omega
  have hui : 0<u := by dsimp [u]; omega
  have hio : W i = ci := (readHue_ordinary hMi).symm.trans Pi.value
  have hko : W k = ck := (readHue_ordinary hMk).symm.trans Pk.value
  have hjl := Pj.before t hti ht (by dsimp [t]; omega)
  have hjr := Pj.after u hui hu (by rw [huy]; exact Pk.pos)
  rw [hty,readHue_ordinary hMi,hio] at hjl
  rw [huy,readHue_ordinary hMk,hko] at hjr
  have hil := Pi.after u hui hu (by dsimp [u]; have := Pk.pos; omega)
  have hkl := Pk.before t hti ht (by dsimp [t]; omega)
  rw [hmeet] at hkl
  by_cases hm : M (i+u)
  · rw [readHue_marked hm] at hil
    exact hil.trans hjr.symm
  · rw [readHue_ordinary hm] at hil hkl
    exact hjl.trans (hkl.symm.trans (hil.trans hjr.symm))

def SidePeriod (a : ℕ → α) (d t : ℕ) : Prop :=
  ∀ s, 0 < s → s+t ≤ d → a s = a (s+t)

structure Signature (a b : ℕ → α) (d t : ℕ) : Prop where
  lo : 0 < t
  hi : t ≤ d
  reflection : ∀ s, 0 < s → s < t → b s = a (t-s)
  period : SidePeriod a d t ∨ SidePeriod b d t

theorem signatures_intersect {a b : ℕ → α} {d t s : ℕ}
    (Pt : Signature a b d t) (Ps : Signature a b d s) :
    a t = a s ∨ a t = b s ∨ b t = a s ∨ b t = b s := by
  have aux : ∀ {u v : ℕ}, Signature a b d u → Signature a b d v → u < v →
      a u = b v ∨ b u = a v := by
    intro u v Pu Pv h
    rcases Pu.period with ha | hb
    · right
      have e := Pv.reflection u Pu.lo h
      have e' := ha (v-u) (by omega) (by have := Pv.hi; omega)
      rw [show v-u+u=v by omega] at e'
      exact e.trans e'
    · left
      have e := Pv.reflection (v-u) (by omega) (by have := Pu.lo; omega)
      have e' := hb (v-u) (by omega) (by have := Pv.hi; omega)
      rw [show v-(v-u)=u by omega] at e
      rw [show v-u+u=v by omega] at e'
      exact e.symm.trans e'
  rcases lt_trichotomy t s with h | rfl | h
  · exact (aux Pt Ps h).elim (fun e => Or.inr (Or.inl e)) (fun e => Or.inr (Or.inr (Or.inl e)))
  · exact Or.inl rfl
  · exact (aux Ps Pt h).elim (fun e => Or.inr (Or.inr (Or.inl e.symm))) (fun e => Or.inr (Or.inl e.symm))

end Profiles

end A152139

/- Module: GlobalProfiles -/

namespace A152139
open Classical

noncomputable def AtWord {m : ℕ} (Z : Paint m (Hue m)) (u : Bool) (i : ℕ) : Hue m :=
  if h : i < m then Z (u,⟨i,h⟩) else Sum.inl 0

def Mark {m : ℕ} {α : Type*} (W : Paint m α) (x : Pos m) (u : Bool) (i : ℕ) : Prop :=
  ∃ h : i < m, Same W x (u,⟨i,h⟩)

noncomputable def backwardHue {m : ℕ} (Z : Paint m (Hue m)) (x : Pos m) (s : ℕ) :=
  Z (shift x (-(s:ℤ)))

noncomputable def forwardHue {m : ℕ} (Z : Paint m (Hue m)) (x : Pos m) (s : ℕ) :=
  Z (shift x (s:ℤ))

theorem mark_pos {m : ℕ} {α : Type*} (W : Paint m α) (x : Pos m) (p : Pos m) :
    Mark W x p.1 (left p) ↔ Same W x p := by
  rcases p with ⟨u,i⟩
  unfold Mark left
  constructor
  · rintro ⟨h,hh⟩
    exact hh
  · exact fun h => ⟨i.isLt,h⟩

theorem read_trial_pos {m : ℕ} {α : Type*} (W : Paint m α) (Z : Paint m (Hue m))
    (x p : Pos m) (c : Fin 4) :
    readHue (AtWord Z p.1) (Mark W x p.1) (.inl c) (left p) = Trial W Z x c p := by
  rcases p with ⟨u,i⟩
  simp [readHue, Trial, mark_pos, AtWord, left, i.isLt, Mark]

theorem shift_geometry_of_margins {m : ℕ} {p : Pos m} {s : ℕ} (hs : s ≤ left p) :
    (shift p (-(s:ℤ))).1 = p.1 ∧ left (shift p (-(s:ℤ))) = left p-s := by
  have vp : Valid p (-(s:ℤ)) := by
    unfold Valid
    have := left_lt p
    omega
  have h := shift_of_valid p (-(s:ℤ)) vp
  exact ⟨h.1,by have := h.2; omega⟩

theorem shift_forward_of_margins {m : ℕ} {p : Pos m} {s : ℕ} (hs : s ≤ right p) :
    (shift p (s:ℤ)).1 = p.1 ∧ left (shift p (s:ℤ)) = left p+s := by
  have vp : Valid p (s:ℤ) := by
    unfold Valid
    have := marg_eq p
    omega
  have h := shift_of_valid p (s:ℤ) vp
  exact ⟨h.1,by have := h.2; omega⟩

theorem anchor_neighbor {m : ℕ} {α : Type*} {W : Paint m α} {Z : Paint m (Hue m)}
    (hc : Consistent W Z) {x p : Pos m} (hp : Same W x p) (c : Fin 4)
    (s : ℤ) (hs : -(minL W x : ℤ) ≤ s ∧ s ≤ minR W x) (hn : s ≠ 0) :
    Trial W Z x c (shift p s) = Z (shift x s) := by
  have H := common_neighborhood hp s hs
  have hnx : ¬ Same W x (shift x s) := no_repeat_in_neighborhood x s hs hn
  have hnp : ¬ Same W x (shift p s) := fun E => hnx (E.trans (same_symm H))
  exact (trial_of_not_same hnp).trans ((hc H).symm)

theorem anchor_is_profile {m : ℕ} {α : Type*} {W : Paint m α} {Z : Paint m (Hue m)}
    (hc : Consistent W Z) {x p : Pos m} (hp : Same W x p) (c : Fin 4) :
    Profile (AtWord Z p.1) (Mark W x p.1) (backwardHue Z x) (forwardHue Z x) m (depth W x)
      (left p) (.inl c) := by
  refine ⟨left_lt _,(read_trial_pos W Z x p c).trans (trial_of_same hp),?_,?_⟩
  · intro s hs hsD hsL
    have h := shift_geometry_of_margins hsL
    have ht := anchor_neighbor hc hp c (-(s:ℤ)) (by have := Nat.le_trans hsD (min_le_left (minL W x) (minR W x)); omega) (by omega)
    have hr := (read_trial_pos W Z x (shift p (-(s:ℤ))) c).trans ht
    rwa [h.1,h.2] at hr
  · intro s hs hsD hsR
    have h := shift_forward_of_margins (p:=p) (s:=s) (by have := marg_eq p; omega)
    have ht := anchor_neighbor hc hp c (s:ℤ) (by have := Nat.le_trans hsD (min_le_right (minL W x) (minR W x)); omega) (by omega)
    have hr := (read_trial_pos W Z x (shift p (s:ℤ)) c).trans ht
    rwa [h.1,h.2] at hr

/-- Localized transfer of the original wildcard profile to a boundary witness. -/
theorem witness_offset {m : ℕ} {α : Type*} {W : Paint m α} {Z : Paint m (Hue m)}
    (hc : Consistent W Z) {x p z y : Pos m} (c : Fin 4) (hp : Same W x p)
    (he : Edge (Trial W Z x c) p z) (route : Restricted W (depth W x) z y)
    {s : ℤ} (hs : -(depth W x : ℤ) ≤ s ∧ s ≤ depth W x) (vy : Valid y s) :
    Trial W Z x c (shift p s) = Trial W Z x c (shift y s) := by
  have mh : (depth W x : ℤ) ≤ minL W x ∧ (depth W x : ℤ) ≤ minR W x := by
    exact ⟨by exact_mod_cast (min_le_left (minL W x) (minR W x)),
      by exact_mod_cast (min_le_right (minL W x) (minR W x))⟩
  have hpl := minimumOn_le left hp
  have hpr := minimumOn_le right hp
  change minL W x ≤ left p at hpl
  change minR W x ≤ right p at hpr
  have vp : Valid p s := by unfold Valid; have := marg_eq p; omega
  have H : ∀ y, Restricted W (depth W x) z y → Valid y s →
      Valid z s ∧ Same W (shift z s) (shift y s) := by
    intro y t
    induction t with
    | refl => exact fun h => ⟨h,.refl⟩
    | @tail q r h e ih =>
      intro vr
      have vq : Valid q s := by
        have := e.1.1
        have := e.1.2
        have := marg_eq q
        unfold Valid
        omega
      obtain ⟨vz,hzz⟩ := ih vq
      exact ⟨vz,.tail hzz (edge_shift e.2 s vq vr)⟩
  obtain ⟨vz,hzy⟩ := H y route vy
  exact (edge_color (edge_shift he s vp vz)).trans (trial_consistent hc x c hzy)

theorem boundary_is_profile {m : ℕ} {α : Type*} {W : Paint m α} {Z : Paint m (Hue m)}
    (hc : Consistent W Z) {x p z y : Pos m} (c : Fin 4) (hp : Same W x p)
    (he : Edge (Trial W Z x c) p z) (route : Restricted W (depth W x) z y) :
    Profile (AtWord Z y.1) (Mark W x y.1) (backwardHue Z x) (forwardHue Z x) m (depth W x)
      (left y) (.inl c) := by
  refine ⟨left_lt _,?_,?_,?_⟩
  · have H := edge_color he
    rw [trial_of_same hp] at H
    exact (read_trial_pos W Z x y c).trans ((trial_consistent hc x c (restricted_same route)).symm.trans H.symm)
  · intro s hs hsD hsL
    have hg := shift_geometry_of_margins (p:=y) hsL
    have hlim : -(minL W x : ℤ) ≤ -(s:ℤ) ∧ -(s:ℤ) ≤ minR W x := by
      have := Nat.le_trans hsD (min_le_left (minL W x) (minR W x))
      omega
    have hv : Valid y (-(s:ℤ)) := by unfold Valid; have := left_lt y; omega
    have ht := witness_offset hc c hp he route (s:=-(s:ℤ)) (by omega) hv
    have E := (read_trial_pos W Z x (shift y (-(s:ℤ))) c).trans
      (ht.symm.trans (anchor_neighbor hc hp c (-(s:ℤ)) hlim (by omega)))
    rwa [hg.1,hg.2] at E
  · intro s hs hsD hsR
    have hg := shift_forward_of_margins (p:=y) (s:=s) (by have := marg_eq y; omega)
    have hlim : -(minL W x : ℤ) ≤ (s:ℤ) ∧ (s:ℤ) ≤ minR W x := by
      have := Nat.le_trans hsD (min_le_right (minL W x) (minR W x))
      omega
    have hv : Valid y (s:ℤ) := by unfold Valid; omega
    have ht := witness_offset hc c hp he route (s:=(s:ℤ)) (by omega) hv
    have E := (read_trial_pos W Z x (shift y (s:ℤ)) c).trans
      (ht.symm.trans (anchor_neighbor hc hp c (s:ℤ) hlim (by omega)))
    rwa [hg.1,hg.2] at E

end A152139

/- Module: PairSignatures -/

namespace A152139

variable {α : Type*}

theorem profile_pair_letter_values {W : ℕ → α} {M : ℕ → Prop} {a b : ℕ → α}
    {N d i j : ℕ} {ci cj : α}
    (Pi : Profile W M a b N d i ci) (Pj : Profile W M a b N d j cj)
    (hij : i < j) (ht : j-i ≤ d) (hi : ¬ M i) (hj : ¬ M j) :
    ci = a (j-i) ∧ cj = b (j-i) := by
  have h₁ := Pj.before (j-i) (by omega) ht (by omega)
  rw [show j-(j-i)=i by omega, readHue_ordinary hi] at h₁
  have h₂ := Pi.after (j-i) (by omega) ht (by have := Pj.pos; omega)
  rw [show i+(j-i)=j by omega,readHue_ordinary hj] at h₂
  exact ⟨(readHue_ordinary hi).symm.trans Pi.value |>.symm.trans h₁,
    (readHue_ordinary hj).symm.trans Pj.value |>.symm.trans h₂⟩

theorem profile_pair_reflection {W : ℕ → α} {M : ℕ → Prop} {a b : ℕ → α}
    {N d i j : ℕ} {ci cj : α}
    (Pi : Profile W M a b N d i ci) (Pj : Profile W M a b N d j cj)
    (hij : i < j) (ht : j-i ≤ d) (hi : ¬ M i) (hj : ¬ M j) (hne : ci ≠ cj)
    (anchor : ∀ k, k<N → M k → ∀ c, Profile W M a b N d k c) :
    ∀ s, 0 < s → s < j-i → b s = a ((j-i)-s) := by
  intro s hs hst
  have hb := Pi.after s hs (by omega) (by have := Pj.pos; omega)
  have ha := Pj.before (j-i-s) (by omega) (by omega) (by omega)
  rw [show j-(j-i-s)=i+s by omega] at ha
  have hm : ¬ M (i+s) := by
    intro hm
    exact hne (profile_triple Pi (anchor (i+s) (by have := Pj.pos; omega) hm ci)
      Pj (by omega) (by omega) (by omega) (by omega) hi hj)
  rw [readHue_ordinary hm] at ha hb
  exact hb.symm.trans ha

theorem left_pair_signature {W : ℕ → α} {M : ℕ → Prop} {a b : ℕ → α}
    {N d i j : ℕ} {ci cj : α}
    (Pi : Profile W M a b N d i ci) (Pj : Profile W M a b N d j cj)
    (hij : i < j) (ht : j-i ≤ d) (hi : ¬ M i) (hj : ¬ M j) (hne : ci ≠ cj)
    (hinterior : j+d<N)
    (anchor : ∀ k, k<N → M k → ∀ c, Profile W M a b N d k c)
    (anchorsSeparate : ∀ k l, k<l → l<N → l-k≤d → M k → M l → False) :
    Signature a b d (j-i) := by
  let t := j-i
  have hti : 0<t := by dsimp [t]; omega
  have hvals := profile_pair_letter_values Pi Pj hij ht hi hj
  refine ⟨hti,ht,profile_pair_reflection Pi Pj hij ht hi hj hne anchor,Or.inr ?_⟩
  have tailOrdinary : ∀ s, 0<s → s≤d → ¬ M (j+s) := by
    intro s hs hsd hm
    have hjb := Pj.after s hs hsd (by omega)
    rw [readHue_marked hm] at hjb
    have hmid : ¬ M (i+s) := by
      intro hmi
      exact anchorsSeparate (i+s) (j+s) (by omega) (by omega) (by omega) hmi hm
    have hib := Pi.after s hs hsd (by omega)
    rw [readHue_ordinary hmid] at hib
    have hka := (anchor (j+s) (by omega) hm ci).before t hti ht (by dsimp [t]; omega)
    rw [show j+s-t=i+s by dsimp [t]; omega,readHue_ordinary hmid] at hka
    exact hne (hvals.1.trans (hka.symm.trans (hib.trans hjb.symm)))
  intro s hs hst
  have hm := tailOrdinary s hs (by omega)
  have h₁ := Pj.after s hs (by omega) (by omega)
  have h₂ := Pi.after (s+t) (by omega) hst (by dsimp [t]; omega)
  rw [show i+(s+t)=j+s by dsimp [t]; omega] at h₂
  rw [readHue_ordinary hm] at h₁ h₂
  exact h₁.symm.trans h₂

end A152139

/- Module: RightSignatures -/

namespace A152139

variable {α : Type*}

noncomputable def reverseAt (N : ℕ) (f : ℕ → α) (j : ℕ) : α := f (N-1-j)
def reverseMarks (N : ℕ) (M : ℕ → Prop) (j : ℕ) : Prop := M (N-1-j)

theorem read_reverse (N : ℕ) (W : ℕ → α) (M : ℕ → Prop) (c : α) (j : ℕ) :
    readHue (reverseAt N W) (reverseMarks N M) c j = readHue W M c (N-1-j) := by
  classical
  by_cases h : M (N-1-j)
  · simp [readHue,reverseMarks,h]
  · simp [readHue,reverseMarks,reverseAt,h]

theorem profile_reverse {W : ℕ → α} {M : ℕ → Prop} {a b : ℕ → α}
    {N d j : ℕ} {c : α} (P : Profile W M a b N d j c) :
    Profile (reverseAt N W) (reverseMarks N M) b a N d (N-1-j) c := by
  have hj := P.pos
  refine ⟨by omega,?_,?_,?_⟩
  · rw [read_reverse,show N-1-(N-1-j) = j by omega]
    exact P.value
  · intro s hs hsd hsj
    rw [read_reverse,show N-1-(N-1-j-s) = j+s by omega]
    exact P.after s hs hsd (by omega)
  · intro s hs hsd hsj
    rw [read_reverse,show N-1-(N-1-j+s) = j-s by omega]
    exact P.before s hs hsd (by omega)

theorem signature_reverse {a b : ℕ → α} {d t : ℕ} (P : Signature b a d t) :
    Signature a b d t := by
  refine ⟨P.lo,P.hi,?_,P.period.symm⟩
  intro s hs hst
  have E := P.reflection (t-s) (by omega) (by omega)
  rw [show t-(t-s) = s by omega] at E
  exact E.symm

theorem right_pair_signature {W : ℕ → α} {M : ℕ → Prop} {a b : ℕ → α}
    {N d i j : ℕ} {ci cj : α}
    (Pi : Profile W M a b N d i ci) (Pj : Profile W M a b N d j cj)
    (hij : i < j) (ht : j-i ≤ d) (hi : ¬ M i) (hj : ¬ M j) (hne : ci ≠ cj)
    (hinterior : d ≤ i)
    (anchor : ∀ k, k < N → M k → ∀ c, Profile W M a b N d k c)
    (anchorsSeparate : ∀ k l, k < l → l < N → l-k ≤ d → M k → M l → False) :
    Signature a b d (j-i) := by
  have hiN := Pi.pos
  have hjN := Pj.pos
  have hi' : ¬ reverseMarks N M (N-1-i) := by
    unfold reverseMarks
    rwa [show N-1-(N-1-i) = i by omega]
  have hj' : ¬ reverseMarks N M (N-1-j) := by
    unfold reverseMarks
    rwa [show N-1-(N-1-j) = j by omega]
  have hanchor : ∀ k, k < N → reverseMarks N M k → ∀ c,
      Profile (reverseAt N W) (reverseMarks N M) b a N d k c := by
    intro k hk hM c
    have h := profile_reverse (anchor (N-1-k) (by omega) hM c)
    rwa [show N-1-(N-1-k) = k by omega] at h
  have hsep : ∀ k l, k < l → l < N → l-k ≤ d → reverseMarks N M k → reverseMarks N M l → False := by
    intro k l hkl hlN hdist hK hL
    exact anchorsSeparate (N-1-l) (N-1-k) (by omega) (by omega) (by omega) hL hK
  have h := left_pair_signature (profile_reverse Pj) (profile_reverse Pi)
    (by omega) (by omega) hj' hi' hne.symm (by omega) hanchor hsep
  rw [show N-1-i-(N-1-j) = j-i by omega] at h
  exact signature_reverse h

end A152139

/- Module: WindowSets -/

namespace A152139
open Classical
variable {α : Type*}

structure WitnessWindow (W : ℕ → α) (M : ℕ → Prop) (a b : ℕ → α)
    (N d : ℕ) (palette : Fin 4 → α) (S : Finset (Fin 4)) where
  center : Fin 4 → ℕ
  profile : ∀ c ∈ S, Profile W M a b N d (center c) (palette c)
  ordinary : ∀ c ∈ S, ¬ M (center c)
  interval : ∀ c ∈ S, ∀ e ∈ S, center c - center e ≤ d

theorem WitnessWindow.center_inj {W : ℕ → α} {M : ℕ → Prop} {a b : ℕ → α}
    {N d : ℕ} {palette : Fin 4 → α} {S : Finset (Fin 4)} (H : WitnessWindow W M a b N d palette S)
    (inject : Function.Injective palette) {c e : Fin 4} (hc : c ∈ S) (he : e ∈ S)
    (eq : H.center c = H.center e) : c=e := by
  have vc := (H.profile c hc).value
  have ve := (H.profile e he).value
  rw [readHue_ordinary (H.ordinary c hc)] at vc
  rw [readHue_ordinary (H.ordinary e he)] at ve
  exact inject (vc.symm.trans ((congrArg W eq).trans ve))

theorem WitnessWindow.no_sorted_triple {W : ℕ → α} {M : ℕ → Prop} {a b : ℕ → α}
    {N d : ℕ} {palette : Fin 4 → α} {S : Finset (Fin 4)} (H : WitnessWindow W M a b N d palette S)
    (inject : Function.Injective palette) {c e f : Fin 4}
    (hc : c ∈ S) (he : e ∈ S) (hf : f ∈ S)
    (hce : H.center c < H.center e) (hef : H.center e < H.center f) : False := by
  have h := profile_triple (H.profile c hc) (H.profile e he) (H.profile f hf) hce hef
    (H.interval e he c hc) (H.interval f hf e he) (H.ordinary c hc) (H.ordinary f hf)
  have eq := congrArg H.center (inject h)
  omega

theorem WitnessWindow.card_le_two {W : ℕ → α} {M : ℕ → Prop} {a b : ℕ → α}
    {N d : ℕ} {palette : Fin 4 → α} {S : Finset (Fin 4)} (H : WitnessWindow W M a b N d palette S)
    (inject : Function.Injective palette) : S.card ≤ 2 := by
  by_contra! hc
  have hn : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨c,hc',hmin⟩ := Finset.exists_min_image S H.center hn
  have heCard := Finset.card_erase_of_mem hc'
  have heN : (S.erase c).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨e,he',hmin'⟩ := Finset.exists_min_image (S.erase c) H.center heN
  have hfCard := Finset.card_erase_of_mem he'
  have hfN : ((S.erase c).erase e).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨f,hf'⟩ := hfN
  have hfc := (Finset.mem_erase.mp hf').2
  have heS := (Finset.mem_erase.mp he').2
  have hfS := (Finset.mem_erase.mp hfc).2
  have hce : H.center c < H.center e :=
    lt_of_le_of_ne (hmin e heS) (fun eq => (Finset.mem_erase.mp he').1 (H.center_inj inject hc' heS eq).symm)
  have hef : H.center e < H.center f :=
    lt_of_le_of_ne (hmin' f hfc) (fun eq => (Finset.mem_erase.mp hf').1 (H.center_inj inject heS hfS eq).symm)
  exact H.no_sorted_triple inject hc' heS hfS hce hef

theorem WitnessWindow.double_signature {W : ℕ → α} {M : ℕ → Prop} {a b : ℕ → α}
    {N d : ℕ} {palette : Fin 4 → α} {S : Finset (Fin 4)} (H : WitnessWindow W M a b N d palette S)
    (inject : Function.Injective palette)
    (complete : (∀ c ∈ S, H.center c+d < N) ∨ (∀ c ∈ S, d ≤ H.center c))
    (anchor : ∀ k, k < N → M k → ∀ c, Profile W M a b N d k c)
    (sep : ∀ k l, k < l → l < N → l-k ≤ d → M k → M l → False)
    (hS : S.card = 2) :
    ∃ t c e, Signature a b d t ∧ c ∈ S ∧ e ∈ S ∧ palette c = a t ∧ palette e = b t := by
  have hn : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨c,hc,hmin⟩ := Finset.exists_min_image S H.center hn
  have hw := Finset.card_erase_of_mem hc
  obtain ⟨e,he⟩ : (S.erase c).Nonempty := Finset.card_pos.mp (by omega)
  have heS := (Finset.mem_erase.mp he).2
  have hne : c≠e := (Finset.mem_erase.mp he).1.symm
  have hce : H.center c < H.center e :=
    lt_of_le_of_ne (hmin e heS) (fun eq => hne (H.center_inj inject hc heS eq))
  have hs := H.interval e heS c hc
  have hcP := H.profile c hc
  have heP := H.profile e heS
  have hco := H.ordinary c hc
  have heo := H.ordinary e heS
  have hletter := profile_pair_letter_values hcP heP hce hs hco heo
  have hsig : Signature a b d (H.center e-H.center c) := by
    rcases complete with hd | hd
    · exact left_pair_signature hcP heP hce hs hco heo (inject.ne hne) (hd e heS) anchor sep
    · exact right_pair_signature hcP heP hce hs hco heo (inject.ne hne) (hd c hc) anchor sep
  exact ⟨_,c,e,hsig,hc,heS,hletter.1,hletter.2⟩
end A152139

/- Module: RegistrationBridge -/

namespace A152139

open OMA.S_oeis_a152139

theorem cor_map {m q s : ℕ} (f : Fin q → Fin s) (hf : Function.Injective f)
    (X Y : Fin m → Fin q) :
    cor (f ∘ X) (f ∘ Y) = cor X Y := by
  funext i
  have h : (∀ j k : Fin m, k.val = i.val + j.val → f (X k) = f (Y j)) ↔
      (∀ j k : Fin m, k.val = i.val + j.val → X k = Y j) := by
    constructor
    · intro G j k e
      exact hf (G j k e)
    · intro G j k e
      exact congrArg f (G j k e)
  simp only [cor, Function.comp_apply, h]

theorem corMat_map {m q s : ℕ} (f : Fin q → Fin s) (hf : Function.Injective f)
    (X Y : Fin m → Fin q) :
    corMat (f ∘ X) (f ∘ Y) = corMat X Y := by
  simp only [corMat, cor_map f hf]

theorem cor_zero_iff {m q : ℕ} (hm : 0 < m) (X Y : Fin m → Fin q) :
    cor X Y ⟨0,hm⟩ = true ↔ X = Y := by
  simp only [cor, decide_eq_true_eq, Nat.zero_add]
  constructor
  · intro H
    funext j
    exact H j j rfl
  · rintro rfl j k H
    exact congrArg X (Fin.ext H)

theorem distinct_of_corMat {m q s : ℕ} (hm : 0 < m) (X Y : Fin m → Fin q)
    (U V : Fin m → Fin s) (h : corMat U V = corMat X Y) (hne : X ≠ Y) : U ≠ V := by
  intro he
  have hs : cor U V = cor X Y := congrArg (fun A : Quad m => A.2.1) h
  exact hne ((cor_zero_iff hm X Y).mp (hs ▸ (cor_zero_iff hm U V).mpr he))

theorem attained_mono {m q s : ℕ} (f : Fin q → Fin s) (hf : Function.Injective f) :
    attained m q ⊆ attained m s := by
  intro A hA
  rcases Finset.mem_image.mp hA with ⟨⟨X,Y⟩,hXY,rfl⟩
  have hne : X ≠ Y := (Finset.mem_filter.mp hXY).2
  refine Finset.mem_image.mpr ⟨(f ∘ X, f ∘ Y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
  · intro h
    exact hne (funext fun i => hf (congrFun h i))
  · exact corMat_map f hf X Y

/-- The ordered four-color representation implies the exact registered orbit-count identity. -/
theorem registered_of_recolor
    (recolor : ∀ m q : ℕ, 0 < m → ∀ X Y : Fin m → Fin q,
      ∃ U V : Fin m → Fin 4, corMat U V = corMat X Y) :
    type_of% @OMA.S_oeis_a152139.main := by
  intro m q hm hq
  have hpos : 0 < m := by omega
  let f (a : Fin 4) : Fin q := ⟨a.val, by omega⟩
  have hf : Function.Injective f := fun a b h => Fin.ext (congrArg (fun x : Fin q => x.val) h)
  have hset : attained m q = attained m 4 := by
    apply Finset.Subset.antisymm _ (attained_mono f hf)
    intro A hA
    rcases Finset.mem_image.mp hA with ⟨⟨X,Y⟩,hXY,rfl⟩
    have hne : X ≠ Y := (Finset.mem_filter.mp hXY).2
    obtain ⟨U,V,h⟩ := recolor m q hpos X Y
    exact Finset.mem_image.mpr
      ⟨(U,V), Finset.mem_filter.mpr ⟨Finset.mem_univ _,distinct_of_corMat hpos X Y U V h hne⟩,h⟩
  simp only [b,hset]

end A152139

/- Module: GreedyClosure -/

namespace A152139

open Classical

noncomputable def todo {m : ℕ} (Z : Paint m (Hue m)) : Finset (Pos m) :=
  Finset.univ.filter fun r => ∃ S, Z r = .inr S

theorem todo_iff {m : ℕ} {Z : Paint m (Hue m)} {p : Pos m} :
    p ∈ todo Z ↔ ∃ S, Z p = .inr S := by simp [todo]

theorem is_palette_of_not_todo {m : ℕ} {Z : Paint m (Hue m)} {p : Pos m}
    (h : p ∉ todo Z) : ∃ c, Z p = .inl c := by
  rcases ht : Z p with c | S
  · exact ⟨c,rfl⟩
  · exfalso
    exact h (todo_iff.mpr ⟨S,ht⟩)

theorem todo_trial_ssubset {m : ℕ} {α : Type*} {W : Paint m α} {Z : Paint m (Hue m)}
    {x : Pos m} (hx : x ∈ todo Z) (c : Fin 4) :
    todo (Trial W Z x c) ⊂ todo Z := by
  have hsub : todo (Trial W Z x c) ⊆ todo Z := by
    intro r hr
    obtain ⟨S,hS⟩ := todo_iff.mp hr
    by_cases hx : Same W x r
    · rw [trial_of_same hx] at hS
      contradiction
    · exact todo_iff.mpr ⟨S,(trial_of_not_same hx).symm.trans hS⟩
  rw [Finset.ssubset_iff_of_subset hsub]
  refine ⟨x,hx,?_⟩
  intro h
  obtain ⟨S,hS⟩ := todo_iff.mp h
  rw [trial_of_same (.refl : Same W x x)] at hS
  contradiction

theorem depth_congr {m : ℕ} {α : Type*} {W : Paint m α} {p q : Pos m}
    (h : Same W p q) : depth W p = depth W q := by
  have e := component_eq_iff.mpr h
  simp only [depth,minimumOn,e]

structure GoodState {m : ℕ} {α : Type*} (W : Paint m α) (Z : Paint m (Hue m)) : Prop where
  consistent : Consistent W Z
  tests : SameTests W Z
  fresh : ∀ p S, Z p = .inr S → S = component W p
  order : ∀ p q : Pos m, p ∉ todo Z → q ∈ todo Z → depth W p ≤ depth W q

theorem good_canonical {m : ℕ} {α : Type*} (W : Paint m α) : GoodState W (canonical W) := by
  refine ⟨canonical_consistent W,canonical_tests W,?_,?_⟩
  · intro p S h
    exact (Sum.inr.inj h).symm
  · intro p q hp _
    exact False.elim (hp (todo_iff.mpr ⟨_,rfl⟩))

theorem good_trial {m : ℕ} {α : Type*} {W : Paint m α} {Z : Paint m (Hue m)}
    (G : GoodState W Z) (x : Pos m) (c : Fin 4) (hx : x ∈ todo Z)
    (hmin : ∀ q ∈ todo Z, depth W x ≤ depth W q)
    (hpreserve : ∀ u v s, Hit (Trial W Z x c) u v s → Hit Z u v s) :
    GoodState W (Trial W Z x c) := by
  have hc := trial_consistent G.consistent x c
  refine ⟨hc,?_,?_,?_⟩
  · intro u v s
    exact ⟨consistent_hit hc,fun H => (G.tests u v s).mpr (hpreserve u v s H)⟩
  · intro p S hS
    by_cases hp : Same W x p
    · rw [trial_of_same hp] at hS
      contradiction
    · exact G.fresh p S ((trial_of_not_same hp).symm.trans hS)
  · intro p q hp hq
    have hq₀ := (Finset.ssubset_iff_subset_ne.mp (todo_trial_ssubset hx c)).1 hq
    by_cases h : Same W x p
    · rw [← depth_congr h]
      exact hmin q hq₀
    · apply G.order _ _ ?_ hq₀
      intro hp₀
      obtain ⟨S,hS⟩ := todo_iff.mp hp₀
      exact hp (todo_iff.mpr ⟨S,(trial_of_not_same h).trans hS⟩)

def hueToFin {m : ℕ} : Hue m → Fin 4
  | .inl c => c
  | .inr _ => 0

theorem finish_greedy {m : ℕ} {α : Type*} (W : Paint m α)
    (choiceStep : ∀ (Z : Paint m (Hue m)) (x : Pos m), GoodState W Z →
      x ∈ todo Z → (∀ q ∈ todo Z, depth W x ≤ depth W q) →
      ∃ c : Fin 4, ∀ u v s, Hit (Trial W Z x c) u v s → Hit Z u v s) :
    ∃ V : Paint m (Fin 4), SameTests W V := by
  have core (n : ℕ) (Z : Paint m (Hue m)) (hn : (todo Z).card = n) (G : GoodState W Z) :
      ∃ V : Paint m (Fin 4), SameTests W V := by
    induction n using Nat.strong_induction_on generalizing Z with
    | h n ih =>
      by_cases H : (todo Z).Nonempty
      · obtain ⟨x,hx,hmin⟩ := Finset.exists_min_image (todo Z) (depth W) H
        obtain ⟨c,hc⟩ := choiceStep Z x G hx hmin
        have Hlt := Finset.card_lt_card (todo_trial_ssubset (W:=W) hx c)
        rw [hn] at Hlt
        exact ih _ Hlt (Trial W Z x c) rfl (good_trial G x c hx hmin hc)
      · let V : Paint m (Fin 4) := hueToFin ∘ Z
        have heq (r : Pos m) : Z r = Sum.inl (V r) := by
          have hn := Finset.not_nonempty_iff_eq_empty.mp H
          obtain ⟨c,hc⟩ := is_palette_of_not_todo (Z := Z) (p := r) (by simp [hn])
          simp [V,Function.comp_apply,hc,hueToFin]
        refine ⟨V,?_⟩
        intro u v s
        rw [G.tests]
        constructor
        · intro hh i j hij
          have h := hh i j hij
          rw [heq (u,i),heq (v,j)] at h
          exact Sum.inl.inj h
        · intro hh i j hij
          rw [heq (u,i),heq (v,j),hh i j hij]
  exact core _ _ rfl (good_canonical W)

end A152139

/- Module: ExactConditional -/

namespace A152139
open OMA.S_oeis_a152139

abbrev PaletteStep : Prop :=
  ∀ (m q : ℕ) (W : Paint m (Fin q)) (Z : Paint m (Hue m)) (x : Pos m),
    GoodState W Z → x ∈ todo Z → (∀ y ∈ todo Z, depth W x ≤ depth W y) →
      ∃ c : Fin 4, ∀ u v s, Hit (Trial W Z x c) u v s → Hit Z u v s

def ofWords {m : ℕ} {α : Type*} (X Y : Fin m → α) : Paint m α :=
  fun p => if p.1 then Y p.2 else X p.2

theorem cor_eq_of_same_tests {m q s : ℕ} {W : Paint m (Fin q)} {V : Paint m (Fin s)}
    (h : SameTests W V) (u v : Bool) :
    cor (fun i => V (u,i)) (fun i => V (v,i)) =
    cor (fun i => W (u,i)) (fun i => W (v,i)) := by
  funext i
  have eq : (∀ j k : Fin m, k.val = i.val+j.val → V (u,k) = V (v,j)) ↔
      (∀ j k : Fin m, k.val = i.val+j.val → W (u,k) = W (v,j)) := by
    constructor
    · intro Hv j k he
      apply (h u v i.val).mpr _ k j he
      intro ii jj ee
      exact Hv jj ii ee
    · intro Hw j k he
      apply (h u v i.val).mp _ k j he
      intro ii jj ee
      exact Hw jj ii ee
  simp [cor,eq]

/-- The exact platform target reduces to the local selection of a safe hue. -/
theorem registered_of_palette_step (step : PaletteStep) :
    type_of% @OMA.S_oeis_a152139.main := by
  apply registered_of_recolor
  intro m q _ X Y
  let W := ofWords X Y
  obtain ⟨V,hV⟩ := finish_greedy W (step m q W)
  refine ⟨fun i => V (false,i),fun i => V (true,i),?_⟩
  have hx := cor_eq_of_same_tests hV false false
  have hxy := cor_eq_of_same_tests hV false true
  have hyx := cor_eq_of_same_tests hV true false
  have hy := cor_eq_of_same_tests hV true true
  simp [W,ofWords,corMat] at hx hxy hyx hy ⊢
  exact ⟨hx,hxy,hyx,hy⟩

end A152139

/- Module: BoundaryWindows -/

namespace A152139
open Classical

def BadHue {m : ℕ} {α : Type*} (W : Paint m α) (Z : Paint m (Hue m)) (x : Pos m) (c : Fin 4) : Prop :=
  ∃ u v s, Hit (Trial W Z x c) u v s ∧ ¬ Hit Z u v s

def IsWitness {m : ℕ} {α : Type*} (W : Paint m α) (Z : Paint m (Hue m)) (x : Pos m)
    (c : Fin 4) (y : Pos m) : Prop :=
  ¬ Same W x y ∧ Z y = .inl c ∧
    Profile (AtWord Z y.1) (Mark W x y.1) (backwardHue Z x) (forwardHue Z x)
      m (depth W x) (left y) (.inl c) ∧
    ∃ p z, Same W x p ∧ Edge (Trial W Z x c) p z ∧ Restricted W (depth W x) z y

def InSide {m : ℕ} (d : ℕ) (isLeft : Bool) (p : Pos m) : Prop :=
  if isLeft then left p ≤ d ∧ d ≤ right p else right p ≤ d ∧ d ≤ left p

noncomputable def window {m : ℕ} {α : Type*} (W : Paint m α) (Z : Paint m (Hue m)) (x : Pos m)
    (u side : Bool) : Finset (Fin 4) :=
  Finset.univ.filter fun c => ∃ y : Pos m,
    y.1=u ∧ InSide (depth W x) side y ∧ IsWitness W Z x c y

theorem window_mem {m : ℕ} {α : Type*} {W : Paint m α} {Z : Paint m (Hue m)}
    {x : Pos m} {u side : Bool} {c : Fin 4} : c ∈ window W Z x u side ↔
      ∃ y : Pos m, y.1=u ∧ InSide (depth W x) side y ∧ IsWitness W Z x c y := by simp [window]

theorem bad_has_window {m : ℕ} {α : Type*} {W : Paint m α} {Z : Paint m (Hue m)}
    {x : Pos m} {c : Fin 4} (G : GoodState W Z) (hx : x ∈ todo Z)
    (hb : BadHue W Z x c) : ∃ u side, c ∈ window W Z x u side := by
  obtain ⟨u,v,s,hnew,hold⟩ := hb
  have hbound : ∀ q, Z q = .inl c → depth W q ≤ depth W x := by
    intro q hq
    exact G.order q x (by
      intro h
      obtain ⟨S,hS⟩ := todo_iff.mp h
      rw [hq] at hS
      contradiction) hx
  obtain ⟨p,z,y,hp,hz,hc,he,route,hcomp⟩ := new_hit_has_complete G.consistent hbound hnew hold
  have hs := restricted_same route
  have ho : ¬ Same W x y := fun h => hz (h.trans (same_symm hs))
  have hz' : Z y = .inl c := (G.consistent hs).symm.trans hc
  have hp' := boundary_is_profile G.consistent c hp he route
  rcases hcomp with h | h
  · exact ⟨y.1,true,window_mem.mpr ⟨y,rfl,by simpa [InSide] using h,ho,hz',hp',p,z,hp,he,route⟩⟩
  · exact ⟨y.1,false,window_mem.mpr ⟨y,rfl,by simpa [InSide] using h,ho,hz',hp',p,z,hp,he,route⟩⟩

noncomputable def witnessAt {m : ℕ} {α : Type*} (W : Paint m α) (Z : Paint m (Hue m)) (x : Pos m)
    (u side : Bool) (c : Fin 4) : Pos m :=
  if h : c ∈ window W Z x u side then Classical.choose (window_mem.mp h) else x

theorem witnessAt_spec {m : ℕ} {α : Type*} {W : Paint m α} {Z : Paint m (Hue m)} {x : Pos m}
    {u side : Bool} {c : Fin 4} (h : c ∈ window W Z x u side) :
    let p := witnessAt W Z x u side c
    p.1 = u ∧ InSide (depth W x) side p ∧ IsWitness W Z x c p := by
  dsimp only
  simpa only [witnessAt,dif_pos h] using Classical.choose_spec (window_mem.mp h)

theorem witnessAt_interval {m : ℕ} {α : Type*} {W : Paint m α} {Z : Paint m (Hue m)} {x : Pos m}
    {u side : Bool} {c e : Fin 4} (hc : c ∈ window W Z x u side) (he : e ∈ window W Z x u side) :
    left (witnessAt W Z x u side c)-left (witnessAt W Z x u side e) ≤ depth W x := by
  have h₁ := (witnessAt_spec hc).2.1
  have h₂ := (witnessAt_spec he).2.1
  have e₁ := marg_eq (witnessAt W Z x u side c)
  have e₂ := marg_eq (witnessAt W Z x u side e)
  cases side <;> simp [InSide] at h₁ h₂ <;> omega

noncomputable def witnessWindow {m : ℕ} {α : Type*} (W : Paint m α) (Z : Paint m (Hue m))
    (x : Pos m) (u side : Bool) :
    WitnessWindow (AtWord Z u) (Mark W x u) (backwardHue Z x) (forwardHue Z x)
      m (depth W x) (Sum.inl : Fin 4 → Hue m) (window W Z x u side) where
  center c := left (witnessAt W Z x u side c)
  profile c hc := by
    have h := witnessAt_spec hc
    have h' := h.2.2.2.2.1
    rw [h.1] at h'
    exact h'
  ordinary c hc := by
    have h := witnessAt_spec hc
    have h' : ¬ Mark W x (witnessAt W Z x u side c).1 (left (witnessAt W Z x u side c)) :=
      fun H => h.2.2.1 ((mark_pos W x _).mp H)
    rwa [h.1] at h'
  interval _ hc _ he := witnessAt_interval hc he

theorem windows_card_le_two {m : ℕ} {α : Type*} (W : Paint m α) (Z : Paint m (Hue m))
    (x : Pos m) (u side : Bool) : (window W Z x u side).card ≤ 2 :=
  (witnessWindow W Z x u side).card_le_two Sum.inl_injective

end A152139

/- Module: AnchoredProfiles -/

namespace A152139

variable {α : Type*}

def profileHue (a b : ℕ → α) (c : α) (d j : ℕ) : α :=
  if j < d then a (d-j) else if j = d then c else b (j-d)

theorem profileHue_read {W : ℕ → α} {M : ℕ → Prop} {a b : ℕ → α}
    {N d j : ℕ} {c : α} (P : Profile W M a b N d j c) (x : ℕ) (hx : x ≤ 2*d)
    (hL : d ≤ j+x) (hR : j+x-d < N) :
    readHue W M c (j+x-d) = profileHue a b c d x := by
  by_cases hl : x < d
  · rw [profileHue,if_pos hl]
    have h := P.before (d-x) (by omega) (by omega) (by omega)
    simpa only [show j-(d-x) = j+x-d by omega] using h
  · by_cases hEq : x = d
    · subst x
      simpa [profileHue] using P.value
    · rw [profileHue,if_neg hl,if_neg hEq]
      have h := P.after (x-d) (by omega) (by omega) (by omega)
      simpa only [show j+(x-d) = j+x-d by omega] using h

/-- If two centers at distance t read the same profile in the same filling,
and one center has full margins, their overlap makes t a profile period. -/
theorem anchors_profile_period {W : ℕ → α} {M : ℕ → Prop} {a b : ℕ → α}
    {N d i j : ℕ} {c : α} (Pi : Profile W M a b N d i c) (Pj : Profile W M a b N d j c)
    (hi : i ≤ j) (complete : (d ≤ i ∧ i+d < N) ∨ (d ≤ j ∧ j+d < N)) :
    ∀ x, x+(j-i) ≤ 2*d →
      profileHue a b c d x = profileHue a b c d (x+(j-i)) := by
  intro x hx
  have hL : d ≤ j+x := by rcases complete with h | h <;> omega
  have hR : j+x-d < N := by rcases complete with h | h <;> omega
  have hJ := profileHue_read Pj x (by omega) hL hR
  have hI := profileHue_read Pi (x+(j-i)) hx (by omega) (by omega)
  have eqidx : i+(x+(j-i))-d = j+x-d := by omega
  rw [eqidx] at hI
  exact hJ.symm.trans hI

theorem periodic_signature {a b : ℕ → α} {c : α} {d t : ℕ}
    (ht : 0 < t) (htd : t ≤ d)
    (h : ∀ x, x+t ≤ 2*d → profileHue a b c d x = profileHue a b c d (x+t)) :
    Signature a b d t ∧ a t = c ∧ b t = c := by
  have centerL := h (d-t) (by omega)
  rw [show d-t+t = d by omega] at centerL
  have hat : a t = c := by
    unfold profileHue at centerL
    rw [if_pos (show d-t < d by omega),if_neg (lt_irrefl d), if_pos rfl, show d-(d-t)=t by omega] at centerL
    exact centerL
  have centerR := h d (by omega)
  have hbt : b t = c := by
    unfold profileHue at centerR
    rw [if_neg (lt_irrefl d), if_pos rfl, if_neg (show ¬ d+t<d by omega), if_neg (show d+t≠d by omega), show d+t-d=t by omega] at centerR
    exact centerR.symm
  refine ⟨⟨ht,htd,?_,Or.inr ?_⟩,hat,hbt⟩
  · intro s hs hst
    have E := h (d-(t-s)) (by omega)
    have e : d-(t-s)+t = d+s := by omega
    rw [e] at E
    simpa only [profileHue,if_pos (show d-(t-s) < d by omega),if_neg (show ¬ d+s < d by omega),
      if_neg (show d+s ≠ d by omega),show d-(d-(t-s)) = t-s by omega,show d+s-d = s by omega] using E.symm
  · intro s hs hst
    have E := h (d+s) (by omega)
    simpa only [profileHue,if_neg (show ¬ d+s < d by omega),if_neg (show d+s ≠ d by omega),
      if_neg (show ¬ d+s+t < d by omega),if_neg (show d+s+t ≠ d by omega),
      show d+s-d = s by omega,show d+s+t-d = s+t by omega] using E

end A152139

/- Module: WindowCounting -/

namespace A152139

/-- The common-color argument: two doubletons intersect, and an anchored color
belongs to every doubleton. Thus two free windows plus the anchor forbid at most three colors. -/
theorem two_windows_bound {α : Type*} [DecidableEq α] (A B P : Finset α)
    (hA : A.card ≤ 2) (hB : B.card ≤ 2) (hP : P.card ≤ 1)
    (hAB : A.card = 2 → B.card = 2 → (A ∩ B).Nonempty)
    (hPA : A.card = 2 → P ⊆ A) (hPB : B.card = 2 → P ⊆ B) :
    ((A ∪ B) ∪ P).card ≤ 3 := by
  have hU : (A ∪ B).card ≤ 3 := by
    have hh := Finset.card_union_add_card_inter A B
    by_cases ea : A.card = 2
    · by_cases eb : B.card = 2
      · have hp := Finset.card_pos.mpr (hAB ea eb)
        omega
      · omega
    · omega
  by_cases ea : A.card = 2
  · have hp : P ⊆ A ∪ B := (hPA ea).trans Finset.subset_union_left
    rwa [Finset.union_eq_left.mpr hp]
  by_cases eb : B.card = 2
  · have hp : P ⊆ A ∪ B := (hPB eb).trans Finset.subset_union_right
    rwa [Finset.union_eq_left.mpr hp]
  have h₁ := Finset.card_union_le A B
  have h₂ := Finset.card_union_le (A ∪ B) P
  omega

theorem palette_choice (S : Finset (Fin 4)) (hS : S.card ≤ 3) :
    ∃ c : Fin 4, c ∉ S := by
  by_contra! he
  have hu : S = Finset.univ := Finset.eq_univ_of_forall he
  simp [hu] at hS

/-- If an overlapping split of a string at distances h and t gives
prefix h equal to suffix h, it is periodic with period t. -/
theorem period_of_border {α : Type*} {f : ℕ → α} {h t : ℕ}
    (hborder : ∀ i < h, f i = f (t+i)) :
    ∀ i, i+t < h+t → f i = f (i+t) := by
  intro i hi
  rw [Nat.add_comm i t]
  exact hborder i (by omega)

/-- Sliding a block of t positions by one in a t-periodic string preserves the
number of occurrences of any letter. -/
theorem period_blocks_count {α : Type*} [DecidableEq α] {f : ℕ → α} {N t : ℕ}
    (period : ∀ i, i+t < N → f i = f (i+t)) (a : α) (p : ℕ) (hp : p+t ≤ N) (ht : t ≤ N) :
    (∑ i ∈ Finset.range t, (if f (p+i) = a then 1 else 0)) =
      ∑ i ∈ Finset.range t, (if f i = a then 1 else 0) := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hp₀ : p+t ≤ N := by omega
    have he := period p (by omega)
    rw [← ih hp₀]
    cases t with
    | zero => simp
    | succ t =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.add_zero]
      have hsum :
          (∑ i ∈ Finset.range t, (if f (p+1+i) = a then 1 else 0 : ℕ)) =
          ∑ i ∈ Finset.range t, (if f (p+(i+1)) = a then 1 else 0 : ℕ) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [show p+1+i = p+(i+1) by omega]
      rw [hsum, show p+1+t = p+(t+1) by omega, ← he]

end A152139

/- Module: WindowCombination -/

namespace A152139
open Classical
variable {α : Type*}

def PeriodHue (a b : ℕ → α) (d : ℕ) (c : α) : Prop :=
  ∃ t, Signature a b d t ∧ a t=c ∧ b t=c

theorem periodHue_of_profile_period {a b : ℕ → α} {d t : ℕ} {c : α}
    (ht : 0<t) (htd : t≤d)
    (hp : ∀ x, x+t≤2*d → profileHue a b c d x = profileHue a b c d (x+t)) :
    PeriodHue a b d c := ⟨t,periodic_signature ht htd hp⟩

theorem periodHue_unique {a b : ℕ → α} {d : ℕ} {c e : α}
    (hc : PeriodHue a b d c) (he : PeriodHue a b d e) : c=e := by
  obtain ⟨t,P,ha,hb⟩ := hc
  obtain ⟨s,Q,hA,hB⟩ := he
  simpa only [ha,hb,hA,hB,or_self] using signatures_intersect P Q

def PaletteSignature (a b : ℕ → α) (d : ℕ) (palette : Fin 4 → α) (S : Finset (Fin 4)) :=
  S.card = 2 → ∃ t c e, Signature a b d t ∧ c ∈ S ∧ e ∈ S ∧ palette c = a t ∧ palette e = b t

theorem window_count_with_period {a b : ℕ → α} {d : ℕ} {palette : Fin 4 → α}
    (inj : Function.Injective palette) (A B P : Finset (Fin 4))
    (hA : A.card ≤ 2) (hB : B.card ≤ 2)
    (hSA : PaletteSignature a b d palette A) (hSB : PaletteSignature a b d palette B)
    (hP : ∀ c ∈ P, PeriodHue a b d (palette c)) :
    ((A ∪ B) ∪ P).card ≤ 3 := by
  have hsub : ∀ p ∈ P, ∀ q ∈ P, p=q :=
    fun p hp q hq => inj (periodHue_unique (hP p hp) (hP q hq))
  have hcard : P.card ≤ 1 := Finset.card_le_one.mpr hsub
  refine two_windows_bound A B P hA hB hcard ?_ ?_ ?_
  · intro ea eb
    obtain ⟨t,c,e,T,hc,he,ha,hb⟩ := hSA ea
    obtain ⟨s,f,g,U,hf,hg,hA',hB'⟩ := hSB eb
    have K := signatures_intersect T U
    rw [←ha,←hb,←hA',←hB'] at K
    rcases K with E | E | E | E
    · exact ⟨c,Finset.mem_inter.mpr ⟨hc,inj E ▸ hf⟩⟩
    · exact ⟨c,Finset.mem_inter.mpr ⟨hc,inj E ▸ hg⟩⟩
    · exact ⟨e,Finset.mem_inter.mpr ⟨he,inj E ▸ hf⟩⟩
    · exact ⟨e,Finset.mem_inter.mpr ⟨he,inj E ▸ hg⟩⟩
  · intro ea p hp
    obtain ⟨t,c,e,T,hc,he,ha,hb⟩ := hSA ea
    obtain ⟨s,U,hA',hB'⟩ := hP p hp
    have K : palette c = palette p ∨ palette e = palette p := by
      have E := signatures_intersect T U
      rw [←ha,←hb,hA',hB'] at E
      tauto
    exact K.elim (fun h => inj h ▸ hc) (fun h => inj h ▸ he)
  · intro eb p hp
    obtain ⟨t,c,e,T,hc,he,ha,hb⟩ := hSB eb
    obtain ⟨s,U,hA',hB'⟩ := hP p hp
    have K : palette c = palette p ∨ palette e = palette p := by
      have E := signatures_intersect T U
      rw [←ha,←hb,hA',hB'] at E
      tauto
    exact K.elim (fun h => inj h ▸ hc) (fun h => inj h ▸ he)

end A152139

/- Module: NoLongWitness -/

namespace A152139
open Classical

theorem pos_ext {m : ℕ} {p q : Pos m} (h1 : p.1=q.1) (h2 : left p=left q) : p=q :=
  Prod.ext h1 (Fin.ext h2)

theorem minR_congr {m : ℕ} {α : Type*} {W : Paint m α} {p q : Pos m}
    (hpq : Same W p q) : minR W p = minR W q := by
  simp only [minimumOn,component_eq_iff.mpr hpq]

theorem mark_separation {m : ℕ} {α : Type*} (W : Paint m α) (x : Pos m)
    (u : Bool) (k l : ℕ) (hkl : k<l) (hl : l < m) (hd : l-k ≤ depth W x)
    (hkM : Mark W x u k) (hlM : Mark W x u l) : False := by
  let p : Pos m := (u,⟨k,by omega⟩)
  let q : Pos m := (u,⟨l,hl⟩)
  have hp : Same W x p := (mark_pos W x p).mp hkM
  have hq : Same W x q := (mark_pos W x q).mp hlM
  have zpos : 0 < (l:ℤ)-k := by omega
  have hbound : (l:ℤ)-k ≤ minR W p := by
    rw [←minR_congr hp]
    have := min_le_right (minL W x) (minR W x)
    change depth W x ≤ minR W x at this
    omega
  have hPL : left p=k := rfl
  have v : Valid p ((l:ℤ)-k) := by unfold Valid; omega
  have h := shift_of_valid p ((l:ℤ)-k) v
  have qe : shift p ((l:ℤ)-k) = q :=
    pos_ext h.1 (by rw [hPL] at h; have := h.2; change left (shift p ((l:ℤ)-k))=l; omega)
  have same := (same_symm hp).trans hq
  rw [← qe] at same
  exact no_repeat_in_neighborhood p _ ⟨by omega,hbound⟩ (by omega) same

theorem global_anchor_profile {m : ℕ} {α : Type*} {W : Paint m α} {Z : Paint m (Hue m)}
    (hc : Consistent W Z) (x : Pos m) (u : Bool) (k : ℕ) (hk : k < m)
    (hm : Mark W x u k) (c : Hue m) :
    Profile (AtWord Z u) (Mark W x u) (backwardHue Z x) (forwardHue Z x) m (depth W x) k c := by
  have P : Profile (AtWord Z u) (Mark W x u) (backwardHue Z x) (forwardHue Z x) m (depth W x) k (Sum.inl 0) :=
    anchor_is_profile hc ((mark_pos W x (u,⟨k,hk⟩)).mp hm) (0:Fin 4)
  refine ⟨hk,readHue_marked hm,?_,?_⟩
  · intro s hs hsd hsk
    have H : ¬ Mark W x u (k-s) := by
      intro h
      exact mark_separation W x u (k-s) k (by omega) hk (by omega) h hm
    have E := P.before s hs hsd hsk
    rw [readHue_ordinary H] at E ⊢
    exact E
  · intro s hs hsd hsk
    have H : ¬ Mark W x u (k+s) := by
      intro h
      exact mark_separation W x u k (k+s) (by omega) hsk (by omega) hm h
    have E := P.after s hs hsd hsk
    rw [readHue_ordinary H] at E ⊢
    exact E

theorem not_bad_of_omitted {m : ℕ} {α : Type*} {W : Paint m α} {Z : Paint m (Hue m)}
    {x : Pos m} {c : Fin 4} (h : ¬ BadHue W Z x c) :
    ∀ u v s, Hit (Trial W Z x c) u v s → Hit Z u v s :=
  fun u v s hnew => Classical.byContradiction fun hold => h ⟨u,v,s,hnew,hold⟩

/-- An anchored window contributes only periodic hues when the witness
is at most d positions away from its anchor. The anchor itself is ordinary for neither trial. -/
theorem near_anchor_gives_period {m : ℕ} {α : Type*} {W : Paint m α} {Z : Paint m (Hue m)}
    {x a y : Pos m} {c : Fin 4} (hc : Consistent W Z) (ha : Same W x a)
    (hy : IsWitness W Z x c y) (hw : a.1=y.1)
    (hnear : left a-left y ≤ depth W x ∧ left y-left a ≤ depth W x) :
    PeriodHue (backwardHue Z x) (forwardHue Z x) (depth W x) (Sum.inl c) := by
  have P := anchor_is_profile hc ha c
  rw [hw] at P
  have Q := hy.2.2.1
  have hne : left a ≠ left y := fun e => hy.1 (pos_ext hw e ▸ ha)
  have hL : depth W x ≤ left a := (min_le_left ..).trans (minimumOn_le left ha)
  have hR : left a+depth W x < m := by
    have H : depth W x ≤ right a := (min_le_right ..).trans (minimumOn_le right ha)
    have := marg_eq a
    omega
  rcases lt_or_gt_of_ne hne with h | h
  · refine periodHue_of_profile_period (t:=left y-left a) (by omega) hnear.2 ?_
    exact anchors_profile_period P Q h.le (Or.inl ⟨hL,hR⟩)
  · refine periodHue_of_profile_period (t:=left a-left y) (by omega) hnear.1 ?_
    exact anchors_profile_period Q P h.le (Or.inr ⟨hL,hR⟩)

theorem opposite_bool {u v : Bool} (h : u≠v) : u = !v := by cases u <;> cases v <;> simp_all

theorem safe_of_anchored_windows {m : ℕ} {α : Type*} {W : Paint m α} {Z : Paint m (Hue m)}
    {x al ar : Pos m} (G : GoodState W Z) (hx : x ∈ todo Z) (hL : Same W x al) (hR : Same W x ar)
    (along : ∀ c ∈ window W Z x al.1 true,
      ∀ y, y.1=al.1 → InSide (depth W x) true y → IsWitness W Z x c y →
       left al-left y ≤ depth W x ∧ left y-left al ≤ depth W x)
    (rnear : ∀ c ∈ window W Z x ar.1 false,
      ∀ y, y.1=ar.1 → InSide (depth W x) false y → IsWitness W Z x c y →
       left ar-left y ≤ depth W x ∧ left y-left ar ≤ depth W x) :
    ∃ c : Fin 4, ∀ u v s, Hit (Trial W Z x c) u v s → Hit Z u v s := by
  let A := window W Z x al.1 true
  let B := window W Z x (!al.1) true
  let C := window W Z x ar.1 false
  let D := window W Z x (!ar.1) false
  let P := A ∪ C
  have h₁ : ∀ c ∈ P, PeriodHue (backwardHue Z x) (forwardHue Z x) (depth W x) (Sum.inl c) := by
    intro c hc
    rcases Finset.mem_union.mp hc with ha | hr
    · obtain ⟨y,hy,hs,hw⟩ := window_mem.mp ha
      exact near_anchor_gives_period G.consistent hL hw hy.symm (along c ha y hy hs hw)
    · obtain ⟨y,hy,hs,hw⟩ := window_mem.mp hr
      exact near_anchor_gives_period G.consistent hR hw hy.symm (rnear c hr y hy hs hw)
  have sig (u side : Bool) :
      PaletteSignature (backwardHue Z x) (forwardHue Z x) (depth W x)
        (Sum.inl : Fin 4 → Hue m) (window W Z x u side) := by
    intro hcard
    apply (witnessWindow W Z x u side).double_signature Sum.inl_injective _ _ _ hcard
    · cases side
      · right
        intro c hc
        have H := (witnessAt_spec hc).2.1
        simp [InSide] at H
        exact H.2
      · left
        intro c hc
        have H := (witnessAt_spec hc).2.1
        simp [InSide] at H
        change left (witnessAt W Z x u true c) + depth W x < m
        have E := marg_eq (witnessAt W Z x u true c)
        omega
    · exact global_anchor_profile G.consistent x u
    · exact mark_separation W x u
  have Hcount : ((B ∪ D) ∪ P).card ≤ 3 :=
    window_count_with_period Sum.inl_injective B D P
      (windows_card_le_two W Z x _ _) (windows_card_le_two W Z x _ _)
      (sig _ _) (sig _ _) h₁
  obtain ⟨c,hc⟩ := palette_choice _ Hcount
  refine ⟨c,not_bad_of_omitted ?_⟩
  intro H
  obtain ⟨u,side,hu⟩ := bad_has_window G hx H
  have hmem : c ∈ (B ∪ D) ∪ P := by
    cases side
    · by_cases h : u=ar.1
      · subst u
        exact Finset.mem_union_right _ (Finset.mem_union_right _ hu)
      · rw [opposite_bool h] at hu
        exact Finset.mem_union_left _ (Finset.mem_union_right _ hu)
    · by_cases h : u=al.1
      · subst u
        exact Finset.mem_union_right _ (Finset.mem_union_left _ hu)
      · rw [opposite_bool h] at hu
        exact Finset.mem_union_left _ (Finset.mem_union_left _ hu)
  exact hc hmem

end A152139

/- Module: FreshPredecessor -/

namespace A152139
open Classical

theorem no_palette_signature_of_fresh_predecessor {m : ℕ} {a b : ℕ → Hue m}
    {d t : ℕ} {F : Finset (Pos m)}
    (hF : a 1 = .inr F)
    (hB : ∀ i, 0 < i → i ≤ d → ∃ c, b i = Sum.inl c)
    (S : Signature a b d t) (c : Fin 4) (ha : a t = Sum.inl c) : False := by
  by_cases ht : t=1
  · subst t
    rw [hF] at ha
    contradiction
  · have hlo := S.lo
    have hhi := S.hi
    have E := S.reflection (t-1) (by omega) (by omega)
    rw [show t-(t-1)=1 by omega,hF] at E
    obtain ⟨e,he⟩ := hB (t-1) (by omega) (by omega)
    rw [he] at E
    contradiction

theorem forward_is_palette {m : ℕ} {α : Type*} {W : Paint m α} {Z : Paint m (Hue m)}
    {x : Pos m} (G : GoodState W Z)
    (hmin : ∀ q ∈ todo Z, depth W x ≤ depth W q)
    (hR : minR W x = depth W x) (i : ℕ) (hi : 0 < i) (hiD : i ≤ depth W x) :
    ∃ c, forwardHue Z x i = Sum.inl c := by
  obtain ⟨r,hr,hrmin⟩ := minimumOn_attain W x right
  change right r = minR W x at hrmin
  have H := common_neighborhood hr (i:ℤ) (by constructor <;> omega)
  have Hval := G.consistent H
  change forwardHue Z x i = Z (shift r (i:ℤ)) at Hval
  rw [Hval]
  apply is_palette_of_not_todo
  intro K
  have v : Valid r (i:ℤ) := by unfold Valid; have := marg_eq r; omega
  have E := shift_right r (i:ℤ) v
  have F := hmin _ K
  have R := minimumOn_le right (.refl : Same W (shift r (i:ℤ)) (shift r (i:ℤ)))
  change minR W (shift r (i:ℤ)) ≤ right (shift r (i:ℤ)) at R
  have D : depth W (shift r (i:ℤ)) ≤ minR W (shift r (i:ℤ)) := min_le_right ..
  omega

theorem window_at_most_one_of_fresh_predecessor
    {m : ℕ} {α : Type*} {W : Paint m α} {Z : Paint m (Hue m)}
    {x : Pos m} (G : GoodState W Z) (hmin : ∀ q ∈ todo Z, depth W x ≤ depth W q)
    (hR : minR W x = depth W x) {F : Finset (Pos m)}
    (hF : backwardHue Z x 1 = Sum.inr F) (u side : Bool) :
    (window W Z x u side).card ≤ 1 := by
  by_contra! h
  have := windows_card_le_two W Z x u side
  have hcard : (window W Z x u side).card=2 := by omega
  have hfit : (∀ c ∈ window W Z x u side, (witnessWindow W Z x u side).center c + depth W x < m) ∨
      (∀ c ∈ window W Z x u side, depth W x ≤ (witnessWindow W Z x u side).center c) := by
    cases side
    · right
      intro c hc
      have H := (witnessAt_spec hc).2.1
      simp [InSide] at H
      exact H.2
    · left
      intro c hc
      have H := (witnessAt_spec hc).2.1
      simp [InSide] at H
      change left (witnessAt W Z x u true c) + depth W x < m
      have E := marg_eq (witnessAt W Z x u true c)
      omega
  obtain ⟨t,c,e,S,hc,he,hc',he'⟩ :=
    (witnessWindow W Z x u side).double_signature Sum.inl_injective hfit
      (global_anchor_profile G.consistent x u) (mark_separation W x u) hcard
  exact no_palette_signature_of_fresh_predecessor hF (forward_is_palette G hmin hR) S c hc'.symm

theorem safe_fresh_predecessor
    {m : ℕ} {α : Type*} {W : Paint m α} {Z : Paint m (Hue m)}
    {x : Pos m} (G : GoodState W Z) (hx : x ∈ todo Z) (hmin : ∀ q ∈ todo Z, depth W x ≤ depth W q)
    (hR : minR W x = depth W x) {F : Finset (Pos m)}
    (hF : backwardHue Z x 1 = Sum.inr F) :
    ∃ c : Fin 4, ∀ u v s, Hit (Trial W Z x c) u v s → Hit Z u v s := by
  obtain ⟨r,hr,hrmin⟩ := minimumOn_attain W x right
  change right r = minR W x at hrmin
  let A := window W Z x false true
  let B := window W Z x true true
  let D := window W Z x (!r.1) false
  have Cempty (c : Fin 4) (hc : c ∈ window W Z x r.1 false) : False := by
    obtain ⟨y,hy,hs,hw⟩ := window_mem.mp hc
    simp [InSide] at hs
    have hnear : left r - left y ≤ depth W x ∧ left y - left r ≤ depth W x := by
      have := marg_eq y
      have := marg_eq r
      omega
    have E := near_anchor_gives_period G.consistent hr hw hy.symm hnear
    obtain ⟨t,S,he,hb⟩ := E
    exact no_palette_signature_of_fresh_predecessor hF (forward_is_palette G hmin hR) S c he
  have HA := window_at_most_one_of_fresh_predecessor G hmin hR hF false true
  have HB := window_at_most_one_of_fresh_predecessor G hmin hR hF true true
  have HD := window_at_most_one_of_fresh_predecessor G hmin hR hF (!r.1) false
  have H₁ := Finset.card_union_le A B
  have H₂ := Finset.card_union_le (A∪B) D
  change A.card ≤ 1 at HA
  change B.card ≤ 1 at HB
  change D.card ≤ 1 at HD
  obtain ⟨c,hc⟩ := palette_choice ((A∪B)∪D) (by omega)
  refine ⟨c,not_bad_of_omitted ?_⟩
  intro hb
  obtain ⟨u,s,hu⟩ := bad_has_window G hx hb
  cases s
  · by_cases h : u=r.1
    · subst u
      exact Cempty c hu
    · rw [opposite_bool h] at hu
      exact hc (Finset.mem_union_right _ hu)
  · cases u
    · exact hc (Finset.mem_union_left _ (Finset.mem_union_left _ hu))
    · exact hc (Finset.mem_union_left _ (Finset.mem_union_right _ hu))

end A152139

/- Module: ReverseGeometry -/

namespace A152139

def reversePos {m : ℕ} (p : Pos m) : Pos m := (p.1,p.2.rev)

def reversePaint {m : ℕ} {α : Type*} (W : Paint m α) : Paint m α :=
  W ∘ reversePos

@[simp] theorem reversePos_twice {m : ℕ} (p : Pos m) : reversePos (reversePos p) = p := by
  rcases p with ⟨u,i⟩
  simp [reversePos]

@[simp] theorem reversePaint_twice {m : ℕ} {α : Type*} (W : Paint m α) :
    reversePaint (reversePaint W) = W := by
  funext p
  exact congrArg W (reversePos_twice p)

theorem reverse_left {m : ℕ} (p : Pos m) : left (reversePos p) = right p := by
  have hp := left_lt p
  unfold reversePos left right
  simp only [Fin.val_rev]
  change m - (p.2.val+1) = m-1-p.2.val
  omega

theorem reverse_right {m : ℕ} (p : Pos m) : right (reversePos p) = left p := by
  rw [←reverse_left,reversePos_twice]

theorem reversed_hit {m : ℕ} {α : Type*} {W : Paint m α} {u v : Bool} {s : ℕ} :
    Hit (reversePaint W) u v s ↔ Hit W v u s := by
  have one (Z : Paint m α) (a b : Bool) : Hit Z b a s → Hit (reversePaint Z) a b s := by
    intro h i j eq
    have E := marg_eq (a,i)
    have F := marg_eq (b,j)
    have R₁ := reverse_left (a,i)
    have R₂ := reverse_left (b,j)
    change i.val + right (a,i) + 1 = m at E
    change j.val + right (b,j) + 1 = m at F
    change i.rev.val = right (a,i) at R₁
    change j.rev.val = right (b,j) at R₂
    exact (h j.rev i.rev (by omega)).symm
  refine ⟨?_,one W u v⟩
  intro h
  simpa only [reversePaint_twice] using (one (reversePaint W) v u h)

theorem reverse_arc {m : ℕ} {α : Type*} {W : Paint m α} {p q : Pos m} (h : Arc W p q) :
    Arc (reversePaint W) (reversePos q) (reversePos p) := by
  rcases h with ⟨s,hh,he⟩
  have E := marg_eq p
  have F := marg_eq q
  refine ⟨s,reversed_hit.mpr hh,?_⟩
  rw [reverse_left,reverse_left]
  omega

theorem reverse_edge {m : ℕ} {α : Type*} {W : Paint m α} {p q : Pos m} (h : Edge W p q) :
    Edge (reversePaint W) (reversePos p) (reversePos q) :=
  h.elim (fun h => Or.inr (reverse_arc h)) (fun h => Or.inl (reverse_arc h))

theorem reverse_same {m : ℕ} {α : Type*} {W : Paint m α} {p q : Pos m} (h : Same W p q) :
    Same (reversePaint W) (reversePos p) (reversePos q) := by
  induction h with
  | refl => exact .refl
  | tail h e ih => exact .tail ih (reverse_edge e)

theorem reverse_same_iff {m : ℕ} {α : Type*} {W : Paint m α} {p q : Pos m} :
    Same (reversePaint W) (reversePos p) (reversePos q) ↔ Same W p q := by
  refine ⟨?_,reverse_same⟩
  intro h
  simpa only [reversePaint_twice,reversePos_twice] using reverse_same h

theorem reverse_minL {m : ℕ} {α : Type*} (W : Paint m α) (x : Pos m) :
    minL (reversePaint W) (reversePos x) = minR W x := by
  apply Nat.le_antisymm
  · obtain ⟨y,hY,hMin⟩ := minimumOn_attain W x right
    have H := minimumOn_le left (reverse_same hY)
    rw [reverse_left,hMin] at H
    exact H
  · obtain ⟨y,hY,hMin⟩ := minimumOn_attain (reversePaint W) (reversePos x) left
    have HY : Same W x (reversePos y) := by
      simpa only [reversePaint_twice,reversePos_twice] using reverse_same hY
    have H := minimumOn_le right HY
    rwa [reverse_right,hMin] at H

theorem reverse_minR {m : ℕ} {α : Type*} (W : Paint m α) (x : Pos m) :
    minR (reversePaint W) (reversePos x) = minL W x := by
  have h := reverse_minL (reversePaint W) (reversePos x)
  rwa [reversePaint_twice,reversePos_twice,eq_comm] at h

theorem reverse_depth {m : ℕ} {α : Type*} (W : Paint m α) (x : Pos m) :
    depth (reversePaint W) (reversePos x) = depth W x := by
  rw [depth,depth,reverse_minL,reverse_minR,min_comm]

end A152139

/- Module: ReverseGreedy -/

namespace A152139
open Classical

theorem reverse_component {m : ℕ} {α : Type*} (W : Paint m α) (x : Pos m) :
    (component W x).image reversePos = component (reversePaint W) (reversePos x) := by
  ext p
  simp only [Finset.mem_image,mem_component]
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact reverse_same hq
  · intro hp
    refine ⟨reversePos p,?_ ,reversePos_twice p⟩
    simpa only [reversePaint_twice,reversePos_twice] using reverse_same hp

noncomputable def reverseHue {m : ℕ} : Hue m → Hue m
  | .inl c => .inl c
  | .inr F => .inr (F.image reversePos)

@[simp] theorem reverseHue_twice {m : ℕ} (c : Hue m) : reverseHue (reverseHue c) = c := by
  cases c with
  | inl c => rfl
  | inr F =>
    change Sum.inr ((F.image reversePos).image reversePos) = Sum.inr F
    congr 1
    rw [Finset.image_image]
    have he : @reversePos m ∘ @reversePos m = id := funext reversePos_twice
    rw [he,Finset.image_id]

theorem reverseHue_inj {m : ℕ} : Function.Injective (@reverseHue m) :=
  fun _ _ h => by simpa only [reverseHue_twice] using congrArg reverseHue h

noncomputable def reverseState {m : ℕ} (Z : Paint m (Hue m)) : Paint m (Hue m) :=
  fun p => reverseHue (Z (reversePos p))

theorem reverseState_todo {m : ℕ} {Z : Paint m (Hue m)} {p : Pos m} :
    reversePos p ∈ todo (reverseState Z) ↔ p ∈ todo Z := by
  simp only [todo_iff,reverseState,reversePos_twice]
  cases h : Z p <;> simp [reverseHue]

theorem reverseState_hit {m : ℕ} {Z : Paint m (Hue m)} {u v : Bool} {s : ℕ} :
    Hit (reverseState Z) u v s ↔ Hit Z v u s := by
  have H : Hit (reverseState Z) u v s ↔ Hit (reversePaint Z) u v s := by
    constructor
    · intro h i j he
      exact reverseHue_inj (h i j he)
    · intro h i j he
      exact congrArg reverseHue (h i j he)
  exact H.trans reversed_hit

theorem reverseState_trial {m : ℕ} {α : Type*} {W : Paint m α} (Z : Paint m (Hue m))
    (x : Pos m) (c : Fin 4) :
    reverseState (Trial W Z x c) = Trial (reversePaint W) (reverseState Z) (reversePos x) c := by
  funext p
  have hx : Same (reversePaint W) (reversePos x) p ↔ Same W x (reversePos p) := by
    simpa only [reversePos_twice] using (reverse_same_iff (W:=W) (p:=x) (q:=reversePos p))
  by_cases h : Same W x (reversePos p)
  · simp [reverseState,Trial,h,hx,reverseHue]
  · simp [reverseState,Trial,h,hx]

theorem reverse_good {m : ℕ} {α : Type*} {W : Paint m α} {Z : Paint m (Hue m)}
    (G : GoodState W Z) : GoodState (reversePaint W) (reverseState Z) := by
  constructor
  · intro p q h
    have H : Same W (reversePos p) (reversePos q) := by
      simpa only [reversePaint_twice] using reverse_same h
    exact congrArg reverseHue (G.consistent H)
  · intro u v s
    rw [reversed_hit,reverseState_hit,G.tests]
  · intro p S hS
    change reverseHue (Z (reversePos p)) = Sum.inr S at hS
    have h := congrArg reverseHue hS
    rw [reverseHue_twice] at h
    have E := G.fresh _ _ h
    have R := reverse_component W (reversePos p)
    have EE := congrArg (fun F : Finset (Pos m) => F.image reversePos) E
    rw [Finset.image_image] at EE
    have hI : (S.image (reversePos ∘ reversePos)) = S := by
      have he : @reversePos m ∘ @reversePos m = id := funext reversePos_twice
      rw [he,Finset.image_id]
    simp only [reversePos_twice] at R
    exact hI.symm.trans (EE.trans R)
  · intro p q hp hq
    have hp' : reversePos p ∉ todo Z := by
      intro h
      exact hp (by simpa only [reversePos_twice] using reverseState_todo.mpr h)
    have hq' : reversePos q ∈ todo Z := by
      apply reverseState_todo.mp
      simpa only [reversePos_twice] using hq
    have ep := reverse_depth W (reversePos p)
    have eq := reverse_depth W (reversePos q)
    simp only [reversePos_twice] at ep eq
    rw [ep,eq]
    exact G.order _ _ hp' hq'

/-- It is enough to handle the palette step in the orientation with the
right margin no larger than the left margin. -/
theorem palette_step_of_oriented
    (prove : ∀ (m q : ℕ) (W : Paint m (Fin q)) (Z : Paint m (Hue m)) (x : Pos m),
      GoodState W Z → x ∈ todo Z → (∀ y ∈ todo Z, depth W x ≤ depth W y) →
      minR W x ≤ minL W x →
        ∃ c : Fin 4, ∀ u v s, Hit (Trial W Z x c) u v s → Hit Z u v s) :
    PaletteStep := by
  intro m q W Z x G hx hmin
  by_cases hor : minR W x ≤ minL W x
  · exact prove m q W Z x G hx hmin hor
  have hmin' : ∀ y ∈ todo (reverseState Z), depth (reversePaint W) (reversePos x) ≤ depth (reversePaint W) y := by
    intro y hy
    have hn : reversePos y ∈ todo Z := by
      apply reverseState_todo.mp
      simpa only [reversePos_twice] using hy
    have h := reverse_depth W (reversePos y)
    rw [reversePos_twice] at h
    rw [reverse_depth,h]
    exact hmin _ hn
  have hor' : minR (reversePaint W) (reversePos x) ≤ minL (reversePaint W) (reversePos x) := by
    rw [reverse_minL,reverse_minR]
    omega
  obtain ⟨c,H⟩ := prove m q _ _ _ (reverse_good G) (reverseState_todo.mpr hx) hmin' hor'
  refine ⟨c,fun u v s h => reverseState_hit.mp (H v u s ?_)⟩
  rw [← reverseState_trial]
  exact reverseState_hit.mpr h

end A152139

/- Module: MainReduction -/

namespace A152139
open Classical

/-- Only long left witnesses with a previously colored predecessor remain. -/
abbrev HardColors : Prop :=
  ∀ (m q : ℕ) (W : Paint m (Fin q)) (Z : Paint m (Hue m)) (x al ar : Pos m),
    GoodState W Z → x ∈ todo Z → (∀ y ∈ todo Z, depth W x ≤ depth W y) →
    Same W x al → Same W x ar →
    left al = minL W x → right ar = minR W x → minR W x ≤ minL W x →
    (∃ c, backwardHue Z x 1 = Sum.inl c) →
    (∃ c y, y.1=al.1 ∧ InSide (depth W x) true y ∧ IsWitness W Z x c y ∧ left y + depth W x < left al) →
    ∃ c : Fin 4, ∀ u v s, Hit (Trial W Z x c) u v s → Hit Z u v s

theorem palette_step_of_long (H : HardColors) : PaletteStep := by
  apply palette_step_of_oriented
  intro m q W Z x G hx hmin ori
  have hd : depth W x = minR W x := min_eq_right ori
  obtain ⟨al,hal,el⟩ := minimumOn_attain W x left
  obtain ⟨ar,har,er⟩ := minimumOn_attain W x right
  change left al = minL W x at el
  change right ar = minR W x at er
  by_cases hLong : ∃ c y, y.1=al.1 ∧ InSide (depth W x) true y ∧ IsWitness W Z x c y ∧
      left y + depth W x < left al
  · cases hHue : backwardHue Z x 1 with
    | inl c => exact H m q W Z x al ar G hx hmin hal har el er ori ⟨c,hHue⟩ hLong
    | inr F => exact safe_fresh_predecessor G hx hmin hd.symm hHue
  · apply safe_of_anchored_windows G hx hal har
    · intro c hc y hy hs hw
      have hn : left al ≤ left y + depth W x :=
        Nat.le_of_not_gt fun H => hLong ⟨c,y,hy,hs,hw,H⟩
      simp [InSide] at hs
      omega
    · intro c hc y hy hs hw
      simp [InSide] at hs
      have E := marg_eq y
      have F := marg_eq ar
      omega

theorem registered_of_long (h : HardColors) : type_of% @OMA.S_oeis_a152139.main :=
  registered_of_palette_step (palette_step_of_long h)

end A152139

/- Module: UnitLongProfile -/

namespace A152139
open Classical

theorem before_color {m : ℕ} {α : Type*} {W : Paint m α} {Z : Paint m (Hue m)}
    (G : GoodState W Z) {x p : Pos m} (h : Same W x p) (i : ℕ) (hi : i ≤ minL W x) :
    Z (shift p (-(i:ℤ))) = backwardHue Z x i :=
  (G.consistent (common_neighborhood h _ (by omega))).symm

theorem after_color {m : ℕ} {α : Type*} {W : Paint m α} {Z : Paint m (Hue m)}
    (G : GoodState W Z) {x p : Pos m} (h : Same W x p) (i : ℕ) (hi : i ≤ minR W x) :
    Z (shift p (i:ℤ)) = forwardHue Z x i :=
  (G.consistent (common_neighborhood h _ (by omega))).symm

theorem ordinary_before_minimum {m : ℕ} {α : Type*} {W : Paint m α} {x p : Pos m}
    (h : left p < minL W x) : ¬ Same W x p :=
  fun e => (Nat.not_le_of_gt h) (minimumOn_le left e)

theorem word_at_pos {m : ℕ} (Z : Paint m (Hue m)) (p : Pos m) :
    AtWord Z p.1 (left p) = Z p := by rcases p with ⟨u,i⟩; simp [AtWord,left,i.isLt]

theorem read_hue_pos {m : ℕ} {α : Type*} {W : Paint m α} {x p : Pos m}
    (Z : Paint m (Hue m)) (c : Fin 4) (h : ¬ Same W x p) :
    readHue (AtWord Z p.1) (Mark W x p.1) (.inl c) (left p) = Z p :=
  (read_trial_pos W Z x p c).trans (trial_of_not_same h)

theorem witness_compare_at {m : ℕ} {α : Type*} {W : Paint m α} {Z : Paint m (Hue m)}
    (G : GoodState W Z) {x y : Pos m} {c : Fin 4} (hy : IsWitness W Z x c y)
    {s : ℤ} (lo : -(depth W x : ℤ)-1 ≤ s) (hi : s ≤ depth W x)
    (hl : -(minL W x : ℤ) ≤ s) (vy : Valid y s) :
    Trial W Z x c (shift y s) = Z (shift x s) ∨ s=0 := by
  by_cases hz : s=0
  · exact Or.inr hz
  obtain ⟨p,z,hp,he,r⟩ := hy.2.2.2
  have hr : s ≤ minR W x := by
    have K : depth W x ≤ minR W x := min_le_right ..
    omega
  have vp := valid_of_margins (minimumOn_le left hp) (minimumOn_le right hp) ⟨hl,hr⟩
  have J : ∀ y', Restricted W (depth W x) z y' → Valid y' s →
      Valid z s ∧ Same W (shift z s) (shift y' s) := by
    intro y' route
    induction route with
    | refl => exact fun h => ⟨h,.refl⟩
    | @tail a b h e ih =>
      intro vb
      have va : Valid a s := by
        have L := e.1.1
        have R := e.1.2
        have E := marg_eq a
        unfold Valid
        omega
      obtain ⟨vz,hz'⟩ := ih va
      exact ⟨vz,.tail hz' (edge_shift e.2 s va vb)⟩
  obtain ⟨vz,h⟩ := J y r vy
  have K := (edge_color (edge_shift he s vp vz)).trans (trial_consistent G.consistent x c h)
  exact Or.inl (K.symm.trans (anchor_neighbor G.consistent hp c s ⟨hl,hr⟩ hz))

theorem unit_long_colors {m : ℕ} {α : Type*} {W : Paint m α} {Z : Paint m (Hue m)}
    (G : GoodState W Z) {x al y : Pos m} {c : Fin 4} (ha : Same W x al)
    (hEl : left al = minL W x) (unit : minL W x = depth W x + 1)
    (hyw : y.1 = al.1) (hy : IsWitness W Z x c y)
    (hLong : left y + depth W x < left al) :
    (left y = 0) ∧
    backwardHue Z x (minL W x) = Sum.inl c ∧
    ∀ s, 0 < s → s ≤ depth W x → backwardHue Z x s = forwardHue Z x (minL W x-s) := by
  have h0 : left y=0 := by omega
  have hl : minL W x ≤ left al := hEl.ge
  have Eq0 := before_color G ha (minL W x) le_rfl
  have Geo0 := shift_geometry_of_margins (p:=al) hl
  have P0 : shift al (-(minL W x : ℤ)) = y :=
    pos_ext (Geo0.1.trans hyw.symm) (by rw [Geo0.2,h0,hEl,Nat.sub_self])
  rw [P0,hy.2.1] at Eq0
  refine ⟨h0,Eq0.symm,?_⟩
  intro s hs hsd
  have Hs : s ≤ minL W x := by omega
  have Hpos : 0 < minL W x-s := by omega
  have hforward : minL W x-s ≤ depth W x := by omega
  have V := left_lt al
  have hhit := hy.2.2.1.after (minL W x-s) Hpos hforward (by omega)
  rw [h0,Nat.zero_add] at hhit
  have geo := shift_geometry_of_margins (p:=al) (by omega : s ≤ left al)
  let v := shift al (-(s:ℤ))
  have hVM : ¬ Same W x v := ordinary_before_minimum (by
    change left (shift al (-(s:ℤ))) < minL W x
    rw [geo.2]; omega)
  have hread := read_hue_pos Z c hVM
  have hcv := before_color G ha s Hs
  change readHue (AtWord Z (shift al (-(s:ℤ))).1) (Mark W x (shift al (-(s:ℤ))).1) (.inl c)
    (left (shift al (-(s:ℤ)))) = Z (shift al (-(s:ℤ))) at hread
  rw [geo.1,geo.2,hEl,←hyw,hcv] at hread
  exact hread.symm.trans hhit

end A152139

/- Module: AsymmetricSuffix -/

namespace A152139

open Classical

def Follows {m : ℕ} {α : Type*} (W : Paint m α) (x p : Pos m) : Prop :=
  0 < right p ∧ Same W x (shift p 1)

theorem follows_across {m : ℕ} {α : Type*} {W : Paint m α} {x p q : Pos m}
    (hp : Follows W x p) (e : Edge W p q) (hq : 0<right q) : Follows W x q := by
  have vp : Valid p 1 := by have := marg_eq p; unfold Valid; have := hp.1; omega
  have vq : Valid q 1 := by have := marg_eq q; unfold Valid; omega
  exact ⟨hq,hp.2.trans (.single (edge_shift e 1 vp vq))⟩

theorem follows_bounds {m : ℕ} {α : Type*} {W : Paint m α} {x p : Pos m}
    (h : Follows W x p) : minL W x ≤ left p+1 ∧ minR W x+1 ≤ right p := by
  have vp : Valid p 1 := by have := marg_eq p; unfold Valid; have := h.1; omega
  have hL := minimumOn_le left h.2
  have hR := minimumOn_le right h.2
  have heL := (shift_of_valid p 1 vp).2
  have heR := shift_right p 1 vp
  change minL W x ≤ left (shift p 1) at hL
  change minR W x ≤ right (shift p 1) at hR
  constructor <;> omega

abbrev FollowRoute {m : ℕ} {α : Type*} (W : Paint m α) (x : Pos m) :=
  Relation.ReflTransGen (fun p q => Follows W x p ∧ Edge W p q)

theorem follow_or_first_terminal {m : ℕ} {α : Type*} {W : Paint m α} {x a b : Pos m}
    (h : Same W a b) (ha : Follows W x a) :
    (FollowRoute W x a b ∧ Follows W x b) ∨
      ∃ t, FollowRoute W x a t ∧ right t = 0 := by
  induction h with
  | refl => exact Or.inl ⟨.refl,ha⟩
  | @tail b c h e ih =>
    rcases ih with ⟨hr,hf⟩ | H
    · have r := Relation.ReflTransGen.tail hr ⟨hf,e⟩
      by_cases hz : right c = 0
      · exact Or.inr ⟨_,r,hz⟩
      · exact Or.inl ⟨r,follows_across hf e (Nat.pos_of_ne_zero hz)⟩
    · exact Or.inr H

theorem predecessor_has_terminal {m : ℕ} {α : Type*} {W : Paint m α} {x a : Pos m}
    {d : ℕ} (hL : d+2 ≤ minL W x) (hR : d ≤ minR W x)
    (ha : Follows W x a) (haDepth : depth W a ≤ d) :
    ∃ t, FollowRoute W x a t ∧ right t = 0 := by
  obtain ⟨b,hb,hsh⟩ := class_has_shallow haDepth
  rcases follow_or_first_terminal hb ha with ⟨_,hf⟩ | h
  · have bb := follows_bounds hf
    omega
  · exact h

theorem followRoute_shift_left {m : ℕ} {α : Type*} {W : Paint m α} {x a t : Pos m}
    (route : FollowRoute W x a t) (offset : ℤ)
    (ho : -(minL W x : ℤ)+1 ≤ offset ∧ offset ≤ 0)
    (ht : Valid t offset) : Same W (shift a offset) (shift t offset) := by
  induction route with
  | refl => exact .refl
  | @tail b c h e ih =>
    have bounds := (follows_bounds e.1).1
    have prev : Valid b offset := by
      have hi := left_lt b
      unfold Valid
      omega
    exact .tail (ih prev) (edge_shift e.2 offset prev ht)

/-- At equal host lengths, reaching the first terminal identifies the
entire left neighborhood with the suffix of its word, in canonical classes. -/
theorem predecessor_suffix {m : ℕ} {α : Type*} {W : Paint m α} {x a : Pos m}
    {d : ℕ} (hL : d+2 ≤ minL W x) (hR : d ≤ minR W x)
    (ha : Follows W x a) (haDepth : depth W a ≤ d) :
    ∃ t, right t = 0 ∧
      ∀ offset : ℤ, -(minL W x : ℤ)+1 ≤ offset → offset ≤ 0 →
        Same W (shift a offset) (shift t offset) := by
  obtain ⟨t,hr,ht⟩ := predecessor_has_terminal hL hR ha haDepth
  refine ⟨t,ht,?_⟩
  intro offset h₁ h₂
  have hmax := marg_eq t
  have hmin := minimumOn_le left (.refl : Same W x x)
  change minL W x ≤ left x at hmin
  have hpos := left_lt x
  exact followRoute_shift_left hr offset ⟨h₁,h₂⟩ (by unfold Valid; omega)

end A152139

/- Module: RightPathMinimum -/

namespace A152139

open Classical

noncomputable def RoutePool {m : ℕ} {α : Type*} (W : Paint m α) (d : ℕ) (z y : Pos m) :
    Finset (Pos m) :=
  Finset.univ.filter fun p => p=y ∨ (Deep d p ∧ Restricted W d z p)

theorem in_routePool {m : ℕ} {α : Type*} {W : Paint m α} {d : ℕ} {z y p : Pos m} :
    p∈RoutePool W d z y ↔ p=y ∨ (Deep d p ∧ Restricted W d z p) := by simp [RoutePool]

theorem restricted_source {m : ℕ} {α : Type*} {W : Paint m α} {d : ℕ} {z y : Pos m}
    (h : Restricted W d z y) : z=y ∨ Deep d z := by
  induction h with
  | refl => exact Or.inl rfl
  | tail h e ih =>
    rcases ih with H | H
    · exact Or.inr (H.symm ▸ e.1)
    · exact Or.inr H

/-- Select a minimum-left vertex among the deep reachable vertices and the
final right-window witness. All of those positions share full shifted profiles
between the least left margin and the witness's short right margin. -/
theorem right_path_minimum {m : ℕ} {α : Type*} {W : Paint m α} {d : ℕ} {z y : Pos m}
    (route : Restricted W d z y) (hLeft : d < left y) (hRight : right y ≤ d) :
    ∃ u : Pos m, Restricted W d z u ∧ d < left u ∧ left u ≤ left y ∧ right y ≤ right u ∧
      left u ≤ left z ∧ right y ≤ right z ∧
      ∀ t : ℤ, -(left u : ℤ) ≤ t → t ≤ right y →
        Same W (shift z t) (shift y t) ∧ Same W (shift u t) (shift y t) := by
  have hy : y∈RoutePool W d z y := in_routePool.mpr (Or.inl rfl)
  obtain ⟨u,hu,hm⟩ := Finset.exists_min_image (RoutePool W d z y) left ⟨y,hy⟩
  have hlU : d < left u := (in_routePool.mp hu).elim (fun e=> e ▸ hLeft) (fun e=>e.1.1)
  have hrU : right y ≤ right u := (in_routePool.mp hu).elim (fun e=>e ▸ le_rfl) (fun e=>hRight.trans e.1.2.le)
  have routeU : Restricted W d z u :=
    (in_routePool.mp hu).elim (fun e=> e ▸ route) (fun e=>e.2)
  have hyL := hm y hy
  have zl : left u ≤ left z ∧ right y ≤ right z := by
    rcases restricted_source route with ez | dz
    · rw [ez]
      exact ⟨hyL,le_rfl⟩
    · exact ⟨hm _ (in_routePool.mpr (Or.inr ⟨dz,.refl⟩)),hRight.trans dz.2.le⟩
  refine ⟨u,routeU,hlU,hyL,hrU,zl.1,zl.2,?_⟩
  intro t htL htR
  have inside : ∀ p, Restricted W d z p → Deep d p → left u ≤ left p ∧ right y ≤ right p := by
    intro p hp dp
    exact ⟨hm _ (in_routePool.mpr (Or.inr ⟨dp,hp⟩)), hRight.trans dp.2.le⟩
  have S := restricted_translate route inside ⟨hyL,le_rfl⟩ t ⟨htL,htR⟩
  have T := restricted_translate routeU inside ⟨le_rfl,hrU⟩ t ⟨htL,htR⟩
  exact ⟨S,(same_symm T).trans S⟩

end A152139

/- Module: AsymmetricCounting -/

namespace A152139

/-- Matching tails of two length-t blocks in a t-periodic string force
their remaining first letters to agree. This is the multiset cancellation
at the core of the large-gap boundary charge. -/
theorem periodic_block_pin {α : Type*} [DecidableEq α] {f : ℕ → α} {N t p q : ℕ}
    (ht : 0 < t) (hP : p+t ≤ N) (hQ : q+t ≤ N)
    (period : ∀ i, i+t < N → f i = f (i+t))
    (tail : ∀ k, 0 < k → k < t → f (p+k) = f (q+k)) : f p = f q := by
  let a := f p
  have hp := period_blocks_count period a p hP (show t≤N by omega)
  have hq := period_blocks_count period a q hQ (show t≤N by omega)
  have heq := hp.trans hq.symm
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  rw [Finset.sum_range_succ',Finset.sum_range_succ'] at heq
  have htail :
      (∑ i ∈ Finset.range s, (if f (p+(i+1)) = a then 1 else 0 : ℕ)) =
        ∑ i ∈ Finset.range s, (if f (q+(i+1)) = a then 1 else 0 : ℕ) := by
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [tail (i+1) (by omega) (by omega)]
  rw [htail,Nat.add_zero,Nat.add_zero] at heq
  have h1 : (if f p = a then 1 else 0 : ℕ) = if f q = a then 1 else 0 :=
    Nat.add_left_cancel heq
  by_contra hn
  exact (by simpa [a,show f q ≠ f p from Ne.symm hn] using h1 : False)

/-- With borders of lengths a and b in a word of length a+b+1,
the two positions left after stripping opposite borders have the same letter. -/
theorem matching_flanks_pin {α : Type*} [DecidableEq α] {f : ℕ → α} {a b : ℕ}
    (ha : ∀ i<a, f i = f (b+1+i))
    (hb : ∀ i<b, f i = f (a+1+i)) : f a = f b := by
  let g (i : ℕ) : ℕ := if f i = f a then 1 else 0
  have la : (∑ i ∈ Finset.range a, g i) = ∑ i ∈ Finset.range a, g (b+1+i) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [g,ha i (Finset.mem_range.mp hi)]
  have lb : (∑ i ∈ Finset.range b, g i) = ∑ i ∈ Finset.range b, g (a+1+i) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [g,hb i (Finset.mem_range.mp hi)]
  have e₁ :
      (∑ i ∈ Finset.range (a+b+1), g i) =
        (∑ i ∈ Finset.range a, g i) + g a + ∑ i ∈ Finset.range b, g i := by
    rw [show a+b+1=(a+1)+b by omega,Finset.sum_range_add,Finset.sum_range_succ,← lb]
  have e₂ :
      (∑ i ∈ Finset.range (a+b+1), g i) =
        (∑ i ∈ Finset.range b, g i) + g b + ∑ i ∈ Finset.range a, g i := by
    rw [show a+b+1=(b+1)+a by omega,Finset.sum_range_add,Finset.sum_range_succ,← la]
  have hg : g a = g b := by omega
  by_contra hn
  exact (by simpa [g,show f b ≠ f a from Ne.symm hn] using hg : False)

end A152139

/- Module: LargeLongSuffix -/

namespace A152139
open Classical

theorem shift_shift_one {m : ℕ} {p : Pos m} (hp : 0 < left p) :
    shift (shift p (-1)) 1 = p := by
  have v₁ : Valid p (-1) := by unfold Valid; have := left_lt p; omega
  have s₁ := shift_of_valid p (-1) v₁
  have v₂ : Valid (shift p (-1)) 1 := by unfold Valid; have := left_lt p; omega
  have s₂ := shift_of_valid (shift p (-1)) 1 v₂
  exact pos_ext (s₂.1.trans s₁.1) (by omega)

theorem terminal_suffix_at {m : ℕ} {α : Type*} {W : Paint m α} {Z : Paint m (Hue m)}
    {x al ar : Pos m} (G : GoodState W Z) (hx : x ∈ todo Z)
    (hmin : ∀ y ∈ todo Z, depth W x ≤ depth W y)
    (hal : Same W x al) (har : Same W x ar)
    (el : left al = minL W x) (er : right ar = depth W x)
    (large : depth W x+2 ≤ minL W x) (has : ∃ c, backwardHue Z x 1 = Sum.inl c) :
    ∃ terminal : Pos m, right terminal = 0 ∧ terminal.1 = !ar.1 ∧
      ∀ (j : ℕ) (hj : j < minL W x),
      Same W (al.1,⟨j,by have := left_lt al; omega⟩)
        (terminal.1, ⟨m-minL W x+j,by have := left_lt al; omega⟩) := by
  let d := depth W x
  let l := minL W x
  have hpos : 0 < left al := by omega
  let pred := shift al (-1)
  have shift_pred : shift pred 1 = al := shift_shift_one hpos
  have v₁ : Valid al (-1) := by unfold Valid; have := left_lt al; omega
  have rp := shift_right al (-1) v₁
  have lp := shift_of_valid al (-1) v₁
  have follow : Follows W x pred := ⟨by change 0 < right (shift al (-1)); omega,shift_pred.symm ▸ hal⟩
  obtain ⟨c,hc⟩ := has
  have hcol : Z pred = Sum.inl c := (before_color G hal 1 (by omega)).trans hc
  have ht : pred ∉ todo Z := by
    intro h
    obtain ⟨S,hS⟩ := todo_iff.mp h
    rw [hcol] at hS
    contradiction
  have hpre := G.order pred x ht hx
  have hdR : d ≤ minR W x := min_le_right ..
  obtain ⟨term,ht0,hpath⟩ := predecessor_suffix large hdR follow hpre
  have hterm := marg_eq term
  have hsuffix (j : ℕ) (hj : j < l) :
      Same W (al.1,⟨j,by have := left_lt al; omega⟩)
        (term.1, ⟨m-l+j,by have := left_lt al; omega⟩) := by
    let z : ℤ := (j:ℤ)-l+1
    have H := hpath z (by dsimp [z,l]; omega) (by dsimp [z]; omega)
    have vp : Valid pred z := by
      change Valid (shift al (-1)) z
      unfold Valid
      have := lp.2
      have := left_lt al
      dsimp [z,l]
      omega
    have vt : Valid term z := by
      unfold Valid
      have := left_lt al
      dsimp [z,l]
      omega
    have ep := shift_of_valid pred z vp
    have et := shift_of_valid term z vt
    have E₁ : shift pred z = (al.1,⟨j,by have := left_lt al; omega⟩) := by
      apply pos_ext (q := (al.1,⟨j,by have := left_lt al; omega⟩)) (ep.1.trans lp.1)
      change left (shift pred z) = j
      have a := ep.2
      have hpval : (left pred : ℤ) = (left al : ℤ) + (-1) := lp.2
      have hzval : z = (j : ℤ) - (minL W x : ℤ) + 1 := rfl
      rw [hpval,hzval] at a
      omega
    have E₂ : shift term z = (term.1,⟨m-l+j,by have := left_lt al; omega⟩) := by
      apply pos_ext (q := (term.1,⟨m-l+j,by have := left_lt al; omega⟩)) et.1
      change left (shift term z) = m-l+j
      have a := et.2
      dsimp [z,l] at a
      have := left_lt al
      omega
    simpa only [E₁,E₂] using H
  have notSameWord : term.1 ≠ ar.1 := by
    intro E
    let j := l-(d+1)
    have hj : j < l := by dsimp [j,l,d]; omega
    have low : left ar=m-1-d := by have := marg_eq ar; dsimp [d]; omega
    have Q := hsuffix j hj
    have eq : (term.1,⟨m-l+j,by have := left_lt al; omega⟩) = ar := by
      apply pos_ext (p := (term.1,⟨m-l+j,by have := left_lt al; omega⟩)) E
      change m-l+j=left ar
      dsimp [j,l,d] at *
      omega
    rw [eq] at Q
    have bad := har.trans (same_symm Q)
    exact ordinary_before_minimum (p := (al.1,⟨j,by have := left_lt al; omega⟩)) (by exact hj) bad
  exact ⟨term,ht0,opposite_bool notSameWord,hsuffix⟩

end A152139

/- Module: RightBlockTrace -/

namespace A152139
open Classical

theorem shift_at_index {m : ℕ} {y : Pos m} {h j : ℕ} (hL : h≤left y)
    (hj : left y-h+j < m) :
    shift y ((j:ℤ)-h) = (y.1,⟨left y-h+j,hj⟩) := by
  have hv : Valid y ((j:ℤ)-h) := by unfold Valid; omega
  have hs := shift_of_valid y ((j:ℤ)-h) hv
  exact pos_ext hs.1 (by
    change left (shift y ((j:ℤ)-h)) = left y-h+j
    have := hs.2
    omega)

theorem atWord_index {m : ℕ} (Z : Paint m (Hue m)) (u : Bool) (j : ℕ) (h : j < m) :
    AtWord Z u j = Z (u,⟨j,h⟩) := by simp [AtWord,h]

/-- The suffix block supplied by a right witness is periodic, with its last
block consisting of the witness hue followed by the initial right profile. -/
theorem right_block_trace {m : ℕ} {α : Type*} {W : Paint m α} {Z : Paint m (Hue m)}
    {x al y : Pos m} {c : Fin 4} (G : GoodState W Z) (hal : Same W x al)
    (el : left al = minL W x) (hy : IsWitness W Z x c y)
    (hRight : right y ≤ depth W x) (hLeft : depth W x < left y)
    (long : depth W x+2 ≤ minL W x)
    (suffix : ∀ j (hj : j < minL W x),
      Same W (al.1,⟨j,by have := left_lt al; omega⟩)
        (y.1,⟨m-minL W x+j,by have := left_lt al; omega⟩)) :
    ∃ t h : ℕ, t = right y+1 ∧
      ∃ f : ℕ → Hue m,
        (∀ i, i+t < h+t → f i = f (i+t)) ∧
        f h = .inl c ∧
        (∀ i, 0 < i → i < t → f (h+i) = forwardHue Z x i) ∧
        ((h+t=minL W x ∧ ∀ i < h+t, f i = AtWord Z al.1 i) ∨
         (depth W x < h ∧ ∃ b : Bool, ∀ i < h+t, f i = AtWord Z b i ∧ ¬ Mark W x b i)) := by
  obtain ⟨p,z,hp,edge,route⟩ := hy.2.2.2
  obtain ⟨u,ru,huDeep,huLeft,huRight,hzL,hzR,uProfile⟩ := right_path_minimum route hLeft hRight
  let t : ℕ := right y+1
  let l : ℕ := minL W x
  let h : ℕ := min (left u) (l-t)
  let f : ℕ → Hue m := fun j => AtWord Z y.1 (left y-h+j)
  have tPos : 0<t := by dsimp [t]; omega
  have tL : t≤l := by dsimp [t,l]; omega
  have hU : h≤left u := min_le_left ..
  have hY : h≤left y := hU.trans huLeft
  have hT : h+t≤l := by have hh : h≤l-t := min_le_right ..; omega
  have yl := marg_eq y
  have alL := left_lt al
  have f_orig (j : ℕ) (hj : j < h+t) :
      f j = AtWord Z al.1 (l-t-h+j) := by
    have jL : l-t-h+j < l := by omega
    have a1 : l-t-h+j < m := by dsimp [l] at *; omega
    have a2 : left y-h+j < m := by dsimp [t] at *; omega
    have E : m-l+(l-t-h+j)=left y-h+j := by dsimp [t,l] at *; omega
    have hS := G.consistent (suffix (l-t-h+j) jL)
    rw [atWord_index Z al.1 _ a1]
    change AtWord Z y.1 (left y-h+j) = _
    rw [atWord_index Z y.1 _ a2]
    have ep : ((y.1,⟨m-minL W x+(l-t-h+j),by omega⟩) : Pos m) =
        (y.1,⟨left y-h+j,a2⟩) := Prod.ext rfl (Fin.ext E)
    rw [ep] at hS
    exact hS.symm
  have f_shift (j : ℕ) (hj : j < h+t) : f j = Z (shift y ((j:ℤ)-h)) := by
    have jM : left y-h+j < m := by dsimp [t] at *; omega
    change AtWord Z y.1 (left y-h+j) = _
    rw [shift_at_index hY jM,atWord_index Z y.1 _ jM]
  have f_ord (j : ℕ) (hj : j < h+t) : ¬ Same W x (shift y ((j:ℤ)-h)) := by
    have jL : l-t-h+j < l := by omega
    have E : m-l+(l-t-h+j)=left y-h+j := by dsimp [t,l] at *; omega
    have jM : left y-h+j < m := by dsimp [t] at *; omega
    rw [shift_at_index hY jM]
    have hs := suffix (l-t-h+j) jL
    have ep : ((y.1,⟨m-minL W x+(l-t-h+j),by omega⟩) : Pos m) =
        (y.1,⟨left y-h+j,jM⟩) := Prod.ext rfl (Fin.ext E)
    rw [ep] at hs
    intro H
    exact ordinary_before_minimum (p := (al.1,⟨l-t-h+j,by dsimp [l] at *; omega⟩))
      (by exact jL) (H.trans (same_symm hs))
  refine ⟨t,h,rfl,f,?_,?_,?_,?_⟩
  · intro i hi
    have ih : i < h := by omega
    let dlt : ℤ := (i:ℤ)-h
    have v₁ : -(left u:ℤ) ≤ dlt := by dsimp [dlt]; omega
    have v₂ : dlt ≤ right y := by dsimp [dlt]; omega
    have path := (uProfile dlt v₁ v₂).1
    have vl : -(minL W x:ℤ) ≤ dlt := by dsimp [dlt,l] at *; omega
    have vr : dlt ≤ minR W x := by dsimp [dlt]; omega
    have vp := valid_of_margins (minimumOn_le left hp) (minimumOn_le right hp) ⟨vl,vr⟩
    have va : Valid z dlt := valid_of_margins hzL hzR ⟨v₁,v₂⟩
    have E := (edge_color (edge_shift edge dlt vp va)).trans (trial_consistent G.consistent x c path)
    rw [trial_of_not_same (f_ord i (by omega))] at E
    have H := (anchor_neighbor G.consistent hp c dlt ⟨vl,vr⟩ (by dsimp [dlt]; omega))
    rw [H,←f_shift i (by omega)] at E
    have sa : Same W (shift x dlt) (shift al dlt) := common_neighborhood hal dlt ⟨vl,vr⟩
    have aH := left_lt al
    have val : left al-h+i < m := by omega
    have hala : h≤left al := by dsimp [l] at *; omega
    have EA := G.consistent sa
    rw [show dlt=(i:ℤ)-h by rfl,shift_at_index hala val,←atWord_index Z al.1 _ val] at EA
    rw [f_orig (i+t) hi]
    have aeq : left al-h+i=l-t-h+(i+t) := by dsimp [l] at *; omega
    rw [←aeq]
    exact E.symm.trans EA
  · have E := f_shift h (by omega)
    rw [show (h:ℤ)-h=0 by omega] at E
    have y0 : shift y 0 = y := by
      have hV : Valid y 0 := by unfold Valid; have := left_lt y; omega
      have zz := shift_of_valid y 0 hV
      exact pos_ext zz.1 (by have := zz.2; omega)
    rw [y0,hy.2.1] at E
    exact E
  · intro i hi hit
    have H := hy.2.2.1.after i hi (by dsimp [t] at *; omega) (by dsimp [t] at *; omega)
    have jM : left y+i < m := by dsimp [t] at *; omega
    have hs := shift_forward_of_margins (p:=y) (s:=i) (by dsimp [t] at *; omega)
    have E := read_hue_pos Z c (f_ord (h+i) (by omega))
    rw [show ((h+i:ℕ):ℤ)-h=(i:ℤ) by omega] at E
    rw [hs.1,hs.2] at E
    rw [f_shift (h+i) (by omega),show ((h+i:ℕ):ℤ)-h=(i:ℤ) by omega]
    exact E.symm.trans H
  · by_cases he : h=l-t
    · have hsum : h+t=l := by omega
      refine Or.inl ⟨hsum,?_⟩
      intro i hi
      simpa only [show l-t-h+i=i by omega] using f_orig i hi
    · have hu : h=left u := by dsimp [h] at *; omega
      refine Or.inr ⟨by omega,u.1,?_⟩
      intro i hi
      have sli := (uProfile ((i:ℤ)-h) (by omega) (by dsimp [t] at *; omega)).2
      have E := G.consistent sli
      have vU : left u-h+i < m := by have := marg_eq u; dsimp [t] at *; omega
      have Ueq := shift_at_index (by omega : h≤left u) vU
      have vi : i < m := by omega
      rw [show left u-h+i=i by omega] at vU
      have Ueq' : shift u ((i:ℤ)-h) = (u.1,⟨i,vi⟩) := by
        exact Ueq.trans (Prod.ext rfl (Fin.ext (show left u-h+i=i by omega)))
      refine ⟨?_,?_⟩
      · rw [Ueq',←atWord_index Z u.1 _ vi] at E
        rw [f_shift i hi,←E]
      · intro H
        have HM := (mark_pos W x (u.1,⟨i,vi⟩)).mp H
        rw [← Ueq'] at HM
        exact f_ord i hi (HM.trans sli)

end A152139

/- Module: UnitGapCollapse -/

namespace A152139
open Classical

/-- In the unit-gap case both sides of the wildcard profile read the
same length-d word. Any signature then collapses to one hue. -/
theorem unit_gap_signature_collapse {α : Type*} [DecidableEq α]
    {R a b : ℕ → α} {d t : ℕ} (P : Signature a b d t)
    (hA : ∀ s, 0 < s → s ≤ d → a s = R (d-s))
    (hB : ∀ s, 0 < s → s ≤ d → b s = R (s-1)) :
    a t = b t := by
  have ht := P.lo
  have htd := P.hi
  have hShort : ∀ i < t-1, R i = R (d-t+1+i) := by
    intro i hi
    have E := P.reflection (i+1) (by omega) (by omega)
    rw [hB _ (by omega) (by omega),hA _ (by omega) (by omega)] at E
    simpa only [show i+1-1=i by omega,show d-(t-(i+1))=d-t+1+i by omega] using E
  have hLong : ∀ i < d-t, R i = R (t+i) := by
    intro i hi
    rcases P.period with Pa | Pb
    · have E := Pa (d-t-i) (by omega) (by omega)
      rw [hA _ (by omega) (by omega),hA _ (by omega) (by omega)] at E
      simpa only [show d-(d-t-i)=t+i by omega,show d-(d-t-i+t)=i by omega] using E.symm
    · have E := Pb (i+1) (by omega) (by omega)
      rw [hB _ (by omega) (by omega),hB _ (by omega) (by omega)] at E
      simpa only [show i+1-1=i by omega,show i+1+t-1=t+i by omega] using E
  have E := matching_flanks_pin (a:=t-1) (b:=d-t) hShort
    (fun i hi => by rw [show t-1+1+i=t+i by omega]; exact hLong i hi)
  rw [hA _ ht htd,hB _ ht htd]
  exact E.symm

end A152139

/- Module: UnitWindowCount -/

namespace A152139
open Classical

theorem all_window_signatures {m : ℕ} {α : Type*} {W : Paint m α} {Z : Paint m (Hue m)}
    (G : GoodState W Z) (x : Pos m) (u side : Bool) :
    PaletteSignature (backwardHue Z x) (forwardHue Z x) (depth W x)
      (Sum.inl : Fin 4 → Hue m) (window W Z x u side) := by
  intro hcard
  apply (witnessWindow W Z x u side).double_signature Sum.inl_injective _ _ _ hcard
  · cases side
    · right
      intro c hc
      have H := (witnessAt_spec hc).2.1
      simp [InSide] at H
      exact H.2
    · left
      intro c hc
      have H := (witnessAt_spec hc).2.1
      simp [InSide] at H
      change left (witnessAt W Z x u true c)+depth W x < m
      have E := marg_eq (witnessAt W Z x u true c)
      omega
  · exact global_anchor_profile G.consistent x u
  · exact mark_separation W x u

theorem unit_windows_single {m : ℕ} {α : Type*} {W : Paint m α} {Z : Paint m (Hue m)}
    (G : GoodState W Z) (x : Pos m) (u side : Bool)
    (hu : ∀ s, 0 < s → s ≤ depth W x →
      backwardHue Z x s = forwardHue Z x (depth W x+1-s)) :
    (window W Z x u side).card ≤ 1 := by
  by_contra! h
  have := windows_card_le_two W Z x u side
  have he : (window W Z x u side).card = 2 := by omega
  let R (i : ℕ) := forwardHue Z x (i+1)
  let H := witnessWindow W Z x u side
  have hn : (window W Z x u side).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨c,hc,hmin⟩ := Finset.exists_min_image (window W Z x u side) H.center hn
  have hw := Finset.card_erase_of_mem hc
  obtain ⟨e,he'⟩ : ((window W Z x u side).erase c).Nonempty := Finset.card_pos.mp (by omega)
  have heS := (Finset.mem_erase.mp he').2
  have hne : c ≠ e := (Finset.mem_erase.mp he').1.symm
  have hce : H.center c < H.center e :=
    lt_of_le_of_ne (hmin e heS) (fun eq => hne (H.center_inj Sum.inl_injective hc heS eq))
  have hdist := H.interval e heS c hc
  have A := H.profile c hc
  have B := H.profile e heS
  have hcO := H.ordinary c hc
  have heO := H.ordinary e heS
  have hA' := global_anchor_profile G.consistent x u
  have hSep := mark_separation W x u
  have sig : Signature (backwardHue Z x) (forwardHue Z x) (depth W x) (H.center e-H.center c) := by
    cases side
    · have E := (witnessAt_spec hc).2.1
      simp [InSide] at E
      exact right_pair_signature A B hce hdist hcO heO (Sum.inl_injective.ne hne) E.2 hA' hSep
    · have E := (witnessAt_spec heS).2.1
      simp [InSide] at E
      have F := marg_eq (witnessAt W Z x u true e)
      exact left_pair_signature A B hce hdist hcO heO (Sum.inl_injective.ne hne) (by
        change left (witnessAt W Z x u true e)+depth W x < m
        omega) hA' hSep
  have vals := profile_pair_letter_values A B hce hdist hcO heO
  have E := unit_gap_signature_collapse (R:=R) sig
    (fun s hs hsd => by unfold R; rw [hu s hs hsd]; congr 1; omega)
    (fun s hs hsd => by unfold R; congr 1; omega)
  exact hne (Sum.inl.inj (vals.1.trans (E.trans vals.2.symm)))

end A152139

/- Module: UnitLong -/

namespace A152139
open Classical

theorem unit_left_color {m : ℕ} {α : Type*} {W : Paint m α} {Z : Paint m (Hue m)}
    (G : GoodState W Z) {x al long y : Pos m} {c c₀ : Fin 4}
    (hal : Same W x al) (el : left al = minL W x) (unit : minL W x = depth W x+1)
    (hlword : long.1=al.1) (hl0 : left long=0) (hlO : ¬ Same W x long)
    (hlc : Z long = .inl c₀)
    (rel : ∀ s, 0 < s → s ≤ depth W x → backwardHue Z x s = forwardHue Z x (minL W x-s))
    (hyword : y.1=al.1) (hside : InSide (depth W x) true y) (hy : IsWitness W Z x c y) :
    c = c₀ := by
  by_cases h0 : left y=0
  · have E : y=long := pos_ext (hyword.trans hlword.symm) (h0.trans hl0.symm)
    exact Sum.inl.inj (hy.2.1.symm.trans (E ▸ hlc))
  simp [InSide] at hside
  let t := left al-left y
  have ht : 0<t := by dsimp [t]; omega
  have htd : t≤depth W x := by dsimp [t]; omega
  have P := anchor_is_profile G.consistent hal c
  rw [←hyword] at P
  have Q := hy.2.2.1
  have hma : depth W x ≤ right al := (min_le_right ..).trans (minimumOn_le right hal)
  have high : left al+depth W x < m := by have := marg_eq al; omega
  have per := anchors_profile_period Q P (by omega) (Or.inr ⟨by omega,high⟩)
  have pc := (periodic_signature ht htd per).2.2
  have hread := Q.before (left y) (by omega) hside.1 le_rfl
  rw [Nat.sub_self] at hread
  have h0read := read_hue_pos Z c hlO
  rw [hlword,←hyword,hl0,hlc] at h0read
  have h1 := h0read.symm.trans hread
  have her := rel (left y) (by omega) hside.1
  rw [← el] at her
  exact Sum.inl.inj ((h1.trans her).trans pc).symm

theorem unit_right_color {m : ℕ} {α : Type*} {W : Paint m α} {Z : Paint m (Hue m)}
    (G : GoodState W Z) {x ar y : Pos m} {c c₀ : Fin 4}
    (har : Same W x ar) (er : right ar = depth W x) (unit : minL W x = depth W x+1)
    (hlc : backwardHue Z x (minL W x) = .inl c₀)
    (rel : ∀ s, 0 < s → s ≤ depth W x → backwardHue Z x s = forwardHue Z x (minL W x-s))
    (hyword : y.1=ar.1) (hside : InSide (depth W x) false y) (hy : IsWitness W Z x c y) :
    c = c₀ := by
  simp [InSide] at hside
  have ey := marg_eq y
  have ea := marg_eq ar
  have hne : left y≠left ar := fun e => hy.1 ((pos_ext hyword e).symm ▸ har)
  let t := left y-left ar
  have ht : 0<t := by dsimp [t]; omega
  have htd : t≤depth W x := by dsimp [t]; omega
  have P := anchor_is_profile G.consistent har c
  rw [←hyword] at P
  have Q := hy.2.2.1
  have leftAr : minL W x ≤ left ar := minimumOn_le left har
  have per := anchors_profile_period P Q (by omega) (Or.inl ⟨by omega,by omega⟩)
  have pc := (periodic_signature ht htd per).2.2
  let w := minL W x
  have hwA : w-t ≤ left ar := by dsimp [w]; omega
  have hwY : w ≤ left y := by dsimp [w,t]; omega
  have GA := shift_geometry_of_margins (p:=ar) hwA
  have GY := shift_geometry_of_margins (p:=y) hwY
  have e : shift ar (-((w-t : ℕ):ℤ)) = shift y (-(w:ℤ)) :=
    pos_ext (GA.1.trans (hyword.symm.trans GY.1.symm)) (by rw [GA.2,GY.2]; dsimp [t]; omega)
  have hv : Valid y (-(w:ℤ)) := by unfold Valid; have := left_lt y; omega
  have H := witness_compare_at G hy (s:=-(w:ℤ)) (by dsimp [w]; omega) (by omega)
    (by change -(w : ℤ) ≤ -(w:ℤ); rfl) hv
  have hcol : Trial W Z x c (shift y (-(w:ℤ))) = backwardHue Z x (minL W x) := by
    rcases H with H | H
    · exact H
    · dsimp [w] at H
      omega
  have hpos : 0 < w-t := by dsimp [w]; omega
  have hdep : w-t ≤ depth W x := by dsimp [w]; omega
  have H' := anchor_neighbor G.consistent har c (-((w-t : ℕ):ℤ)) (by dsimp [w]; omega) (by omega)
  rw [e] at H'
  have E := hcol.symm.trans H'
  change backwardHue Z x (minL W x) = backwardHue Z x (w-t) at E
  have J := rel (w-t) hpos hdep
  have wsub : minL W x-(w-t)=t := by dsimp [w]; omega
  exact Sum.inl.inj (hlc.symm.trans (E.trans (J.trans (congrArg (forwardHue Z x) wsub |>.trans pc)))).symm

theorem safe_unit_long {m : ℕ} {α : Type*} {W : Paint m α} {Z : Paint m (Hue m)}
    {x al ar long : Pos m} {c₀ : Fin 4}
    (G : GoodState W Z) (hx : x ∈ todo Z) (hal : Same W x al) (har : Same W x ar)
    (el : left al = minL W x) (er : right ar = depth W x)
    (unit : minL W x = depth W x+1) (hlword : long.1=al.1) (hlong : IsWitness W Z x c₀ long)
    (Hlong : left long + depth W x < left al) :
    ∃ c : Fin 4, ∀ u v s, Hit (Trial W Z x c) u v s → Hit Z u v s := by
  obtain ⟨hl0,hlc,rel⟩ := unit_long_colors G hal el unit hlword hlong Hlong
  let A := window W Z x al.1 true
  let B := window W Z x (!al.1) true
  let C := window W Z x ar.1 false
  let D := window W Z x (!ar.1) false
  have AC : ∀ c ∈ A∪C, c=c₀ := by
    intro c hc
    rcases Finset.mem_union.mp hc with hc | hc
    · obtain ⟨y,hyword,hside,hy⟩ := window_mem.mp hc
      exact unit_left_color G hal el unit hlword hl0 hlong.1 hlong.2.1 rel hyword hside hy
    · obtain ⟨y,hyword,hside,hy⟩ := window_mem.mp hc
      exact unit_right_color G har er unit hlc rel hyword hside hy
  have hAC : (A∪C).card≤1 := Finset.card_le_one.mpr
    (fun c hc e he => (AC c hc).trans (AC e he).symm)
  have hu : ∀ s, 0 < s → s ≤ depth W x →
      backwardHue Z x s=forwardHue Z x (depth W x+1-s) := by
    rw [←unit]
    exact rel
  have hB : B.card≤1 := unit_windows_single G x _ _ hu
  have hD : D.card≤1 := unit_windows_single G x _ _ hu
  have h₁ := Finset.card_union_le B D
  have h₂ := Finset.card_union_le (B∪D) (A∪C)
  obtain ⟨c,hc⟩ := palette_choice ((B∪D)∪(A∪C)) (by omega)
  refine ⟨c,not_bad_of_omitted ?_⟩
  intro H
  obtain ⟨u,side,hu⟩ := bad_has_window G hx H
  have hmem : c ∈ (B∪D)∪(A∪C) := by
    cases side
    · by_cases h : u=ar.1
      · subst u
        exact Finset.mem_union_right _ (Finset.mem_union_right _ hu)
      · rw [opposite_bool h] at hu
        exact Finset.mem_union_left _ (Finset.mem_union_right _ hu)
    · by_cases h : u=al.1
      · subst u
        exact Finset.mem_union_right _ (Finset.mem_union_left _ hu)
      · rw [opposite_bool h] at hu
        exact Finset.mem_union_left _ (Finset.mem_union_left _ hu)
  exact hc hmem

end A152139

/- Module: LargeLongColors -/

namespace A152139
open Classical

theorem charged_block_color {m : ℕ} {α : Type*} {W : Paint m α} {Z : Paint m (Hue m)}
    {x y : Pos m} {cy c : Fin 4} (Y : IsWitness W Z x cy y) (hyR : depth W x ≤ right y)
    {t h : ℕ} (ht : 0 < t) (htd : t-1≤depth W x)
    {f : ℕ→Hue m} (per : ∀ i, i+t < h+t → f i = f (i+t))
    (fc : f h = .inl c)
    (tail : ∀ i, 0 < i → i < t → f (h+i)=forwardHue Z x i)
    (hp : left y≤h)
    (prefixEq : ∀ i < h+t, f i=AtWord Z y.1 i)
    (prefixOrd : ∀ i < h+t, ¬ Mark W x y.1 i) :
    cy=c := by
  have h₁ : left y+t≤h+t := by omega
  have h₂ : h+t≤h+t := le_rfl
  have h₃ (i : ℕ) (h₀ : 0 < i) (hi : i < t) : f (left y+i)=f (h+i) := by
    have hd : i≤depth W x := by omega
    have hN : left y+i < m := by have := marg_eq y; omega
    have R := Y.2.2.1.after i h₀ hd hN
    rw [readHue_ordinary (prefixOrd _ (by omega))] at R
    rw [prefixEq _ (by omega),R,tail i h₀ hi]
  have E := periodic_block_pin (f:=f) (p:=left y) (q:=h) ht h₁ h₂ per h₃
  rw [prefixEq _ (by omega),word_at_pos Z y,Y.2.1,fc] at E
  exact Sum.inl.inj E


theorem right_charged {m : ℕ} {α : Type*} {W : Paint m α} {Z : Paint m (Hue m)}
    {x al ar long other y : Pos m} {cl co c : Fin 4}
    (G : GoodState W Z) (hal : Same W x al) (el : left al = minL W x)
    (har : Same W x ar) (er : right ar = depth W x)
    (hl : IsWitness W Z x cl long) (hlword : long.1=al.1)
    (hlSide : InSide (depth W x) true long)
    (Hlong : left long+depth W x < left al)
    (ho : IsWitness W Z x co other) (howord : other.1= !al.1)
    (hoSide : InSide (depth W x) true other)
    (hy : IsWitness W Z x c y) (hyword : y.1= !ar.1)
    (hySide : InSide (depth W x) false y)
    (large : depth W x+2 ≤ minL W x)
    (HS : ∀ j (hj : j < minL W x), Same W (al.1,⟨j,by have := left_lt al; omega⟩)
      (y.1,⟨m-minL W x+j,by have := left_lt al; omega⟩)) : c=cl ∨ c=co := by
  simp [InSide] at hySide hlSide hoSide
  have hLeft : depth W x < left y := by
    have hyM := marg_eq y
    have harM := marg_eq ar
    have hR : minL W x ≤ left ar := minimumOn_le left har
    omega
  obtain ⟨t,h,et,f,per,fc,tail,cover⟩ := right_block_trace G hal el hy hySide.1 hLeft large HS
  have ht : 0 < t := by omega
  have htd : t-1≤depth W x := by omega
  rcases cover with ⟨hL,hf⟩ | ⟨hH,b,hf⟩
  · left
    have lp : left long ≤ h := by omega
    have E := charged_block_color hl hlSide.2 ht htd per fc tail lp
      (fun i hi => by rw [hf i hi,hlword])
      (fun i hi => by
        intro H
        have im : i < m := by have := left_lt al; omega
        have hM := (mark_pos W x (long.1,⟨i,im⟩)).mp H
        exact ordinary_before_minimum (p:=(long.1,⟨i,im⟩)) (by change i < minL W x; omega) hM)
    exact E.symm
  · by_cases hb : b=al.1
    · left
      have eq : b=long.1 := hb.trans hlword.symm
      have lp : left long≤h := by omega
      have E := charged_block_color hl hlSide.2 ht htd per fc tail lp
        (fun i hi => by simpa only [eq] using (hf i hi).1)
        (fun i hi => by simpa only [eq] using (hf i hi).2)
      exact E.symm
    · right
      have eq : b=other.1 := (opposite_bool hb).trans howord.symm
      have lp : left other≤h := by omega
      have E := charged_block_color ho hoSide.2 ht htd per fc tail lp
        (fun i hi => by simpa only [eq] using (hf i hi).1)
        (fun i hi => by simpa only [eq] using (hf i hi).2)
      exact E.symm

theorem safe_large_long {m : ℕ} {α : Type*} {W : Paint m α} {Z : Paint m (Hue m)}
    {x al ar long : Pos m} {c₀ : Fin 4}
    (G : GoodState W Z) (hx : x ∈ todo Z) (hmin : ∀ y ∈ todo Z, depth W x ≤ depth W y)
    (hal : Same W x al) (har : Same W x ar) (el : left al = minL W x) (er : right ar = depth W x)
    (large : depth W x+2 ≤ minL W x) (has : ∃ c, backwardHue Z x 1 = Sum.inl c)
    (hlword : long.1=al.1) (hlside : InSide (depth W x) true long)
    (hlong : IsWitness W Z x c₀ long) (Hlong : left long+depth W x < left al) :
    ∃ c : Fin 4, ∀ u v s, Hit (Trial W Z x c) u v s → Hit Z u v s := by
  let A := window W Z x al.1 true
  let B := window W Z x (!al.1) true
  let C := window W Z x ar.1 false
  let D := window W Z x (!ar.1) false
  have hC : ∀ c ∈ C, PeriodHue (backwardHue Z x) (forwardHue Z x) (depth W x) (.inl c) := by
    intro c hc
    obtain ⟨y,hw,hs,hy⟩ := window_mem.mp hc
    apply near_anchor_gives_period G.consistent har hy hw.symm
    simp [InSide] at hs
    have := marg_eq y
    have := marg_eq ar
    omega
  have hA₀ : (A : Finset (Fin 4)).card ≤ 2 := windows_card_le_two W Z x _ _
  have hB₀ : B.card ≤ 2 := windows_card_le_two W Z x _ _
  have hD₀ : D.card ≤ 2 := windows_card_le_two W Z x _ _
  have cover {c} (h : BadHue W Z x c) : c∈(A∪B)∪(C∪D) := by
    obtain ⟨u,side,hu⟩ := bad_has_window G hx h
    cases side
    · by_cases e : u=ar.1
      · subst u
        exact Finset.mem_union_right _ (Finset.mem_union_left _ hu)
      · rw [opposite_bool e] at hu
        exact Finset.mem_union_right _ (Finset.mem_union_right _ hu)
    · by_cases e : u=al.1
      · subst u
        exact Finset.mem_union_left _ (Finset.mem_union_left _ hu)
      · rw [opposite_bool e] at hu
        exact Finset.mem_union_left _ (Finset.mem_union_right _ hu)
  by_cases hn : B.Nonempty
  · obtain ⟨co,hco⟩ := hn
    obtain ⟨other,how,hos,ho⟩ := window_mem.mp hco
    obtain ⟨term,ht0,htWord,HS⟩ := terminal_suffix_at G hx hmin hal har el er large has
    have hD' : D ⊆ A∪B := by
      intro c hc
      obtain ⟨y,hyw,hys,hy⟩ := window_mem.mp hc
      have E := right_charged G hal el har er hlong hlword hlside Hlong ho how hos hy hyw hys large
        (fun j hj => by simpa only [htWord,hyw] using HS j hj)
      rcases E with rfl | rfl
      · exact Finset.mem_union_left _ (window_mem.mpr ⟨long,hlword,hlside,hlong⟩)
      · exact Finset.mem_union_right _ hco
    have hCt : ((A∪B)∪C).card ≤ 3 := window_count_with_period Sum.inl_injective A B C
      hA₀ hB₀ (all_window_signatures G x _ _) (all_window_signatures G x _ _) hC
    obtain ⟨c,hc⟩ := palette_choice _ hCt
    refine ⟨c,not_bad_of_omitted ?_⟩
    intro hb
    rcases Finset.mem_union.mp (cover hb) with H | H
    · exact hc (Finset.mem_union_left _ H)
    · rcases Finset.mem_union.mp H with F | F
      · exact hc (Finset.mem_union_right _ F)
      · exact hc (Finset.mem_union_left _ (hD' F))
  · have Bempty := Finset.not_nonempty_iff_eq_empty.mp hn
    have hCt : ((A∪D)∪C).card ≤ 3 := window_count_with_period Sum.inl_injective A D C
      hA₀ hD₀ (all_window_signatures G x _ _) (all_window_signatures G x _ _) hC
    obtain ⟨c,hc⟩ := palette_choice _ hCt
    refine ⟨c,not_bad_of_omitted ?_⟩
    intro hb
    rcases Finset.mem_union.mp (cover hb) with H | H
    · rw [Bempty,Finset.union_empty] at H
      exact hc (Finset.mem_union_left _ (Finset.mem_union_left _ H))
    · rcases Finset.mem_union.mp H with F | F
      · exact hc (Finset.mem_union_right _ F)
      · exact hc (Finset.mem_union_left _ (Finset.mem_union_right _ F))

end A152139

/- Module: ExactProof -/

namespace A152139
theorem hard_colors_closed : HardColors := by
  intro m q W Z x al ar G hx hmin hal har el er ori hpred hlong
  obtain ⟨c,long,hlword,hlside,hl,Hlong⟩ := hlong
  have hd : depth W x = minR W x := min_eq_right ori
  have er' : right ar = depth W x := er.trans hd.symm
  by_cases unit : minL W x = depth W x+1
  · exact safe_unit_long G hx hal har el er' unit hlword hl Hlong
  · have E : depth W x+2 ≤ minL W x := by omega
    exact safe_large_long G hx hmin hal har el er' E hpred hlword hlside hl Hlong
end A152139

theorem OMA.solution : type_of% @OMA.S_oeis_a152139.main :=
  A152139.registered_of_long A152139.hard_colors_closed
