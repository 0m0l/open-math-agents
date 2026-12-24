import OMAStatements.S_mo_467961
open OMA.S_mo_467961

/-!
# A pair of reduced group algebras without property (F)

The two groups are copies of the same group. Start with a sequence of connected
finite graphs of increasing girth, maximum degree at most 100 and average degree
at least 50. Edge colours are involutions. Additional labels distinguish long
reduced walks by their starting points, even across different graphs. The
extension construction realizes the graphs inside a single group Γ, with a
fixed finite set of left multipliers for the edges.

For each adjacency operator A take P = max(0, (A - 30) / 70) by spectral
calculus. Testing on the constant vector gives a uniform lower bound. On the
other hand the entries of P tend uniformly to zero, by counting walks shorter
than the girth and using positivity. Pairing this estimate with a putative
positive kernel of finite propagation rules out exactness.

Now put one binary lamp at each element of Γ for each colour. In the nth
representation the lamp projections indicate the edges of graph n. The
corresponding moves in the second group record the left multipliers. This
turns the operators P into images of one fixed element of the product algebra.
Each delta matrix slice in the second variable has norm bounded by the largest entry of P,
while the norms of the full images stay bounded below.

The elements of the first algebra whose images tend to zero form a closed
ideal I. Requiring all slices to belong to I defines a closed ideal K in the
product. Every product ideal contained in K has images tending to zero in
norm. Our element belongs to K and violates that conclusion, so it is outside
the closed sum. The same construction gives a nonzero proper ideal I in
either factor.
-/

namespace MO

/-- Read a word of colours from a point. A colour fixing the point means: no edge of that colour. -/
def act {C V : Type*} (σ : C → V → V) : List C → V → V
  | [], x => x
  | c :: w, x => act σ w (σ c x)

/-- The word runs along genuine edges. -/
def Walk {C V : Type*} (σ : C → V → V) : V → List C → Prop
  | _, [] => True
  | x, c :: w => σ c x ≠ x ∧ Walk σ (σ c x) w

/-- No two consecutive letters agree. -/
def Red {C : Type*} : List C → Prop
  | [] => True
  | [_] => True
  | a :: b :: w => a ≠ b ∧ Red (b :: w)

/-- A sequence of finite properly edge-coloured graphs with metric small cancellation. -/
structure Family (C : Type) where
  V : ℕ → Type
  fin : ∀ j, Fintype (V j)
  σ : ∀ j, C → V j → V j
  g : ℕ → ℕ
  inv : ∀ j c x, σ j c (σ j c x) = x
  g_large : ∀ j, j ≤ g j ∧ 1000 ≤ g j
  girth : ∀ j x (w : List C), w ≠ [] → Red w → Walk (σ j) x w → act (σ j) w x = x → g j ≤ w.length
  pieces : ∀ j k (x : V j) (y : V k) (w : List C), Red w → Walk (σ j) x w → Walk (σ k) y w →
    g j ≤ 100 * w.length → (⟨j, x⟩ : Σ i, V i) = ⟨k, y⟩
  conn : ∀ j (x y : V j), ∃ w, Walk (σ j) x w ∧ act (σ j) w x = y
  ne : ∀ j, Nonempty (V j)

/-- Degree bounds: maximal degree at most 100, average degree at least 50. -/
def Family.Dense {C : Type} (X : Family C) : Prop :=
  ∀ j, (∀ x, Set.ncard {c | X.σ j c x ≠ x} ≤ 100) ∧
    50 * Nat.card (X.V j) ≤ ∑ᶠ x, Set.ncard {c | X.σ j c x ≠ x}

/-- The graphs sit in the group, edges being left multiplication by finitely many involutions. -/
structure Monster (C Γ : Type) [Group Γ] (X : Family C) where
  s : C → Γ
  s_sq : ∀ c, s c * s c = 1
  f : ∀ j, X.V j → Γ
  f_inj : ∀ j, Function.Injective (f j)
  f_edge : ∀ j c x, X.σ j c x ≠ x → f j (X.σ j c x) = s c * f j x

/-! ## Extending labelled graphs to an action

At each stage we preserve existing edges and supply neighbours for all the
old vertices. The two phases first add short paths and then glue in copies
of the original graphs. The invariant J ensures that sufficiently long
common walks already extend to graph maps. In the limit every defining loop
acts trivially, while the original vertices stay distinct. -/

namespace Extension

section Basic
variable {C V W : Type}

theorem act_append (σ : C → V → V) (u v : List C) (x : V) :
    act σ (u ++ v) x = act σ v (act σ u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons c u ih => exact ih (σ c x)

theorem walk_append (σ : C → V → V) (u v : List C) (x : V) :
    Walk σ x (u ++ v) ↔ Walk σ x u ∧ Walk σ (act σ u x) v := by
  induction u generalizing x with
  | nil => simp [Walk, act]
  | cons c u ih => simp [Walk, act, ih, and_assoc]

theorem red_tail {c : C} {w : List C} (h : Red (c :: w)) : Red w := by
  cases w with
  | nil => trivial
  | cons d w => exact h.2

theorem red_left : ∀ {u v : List C}, Red (u ++ v) → Red u
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | _ :: b :: u, _, h => ⟨h.1, red_left (u := b :: u) h.2⟩

theorem red_right : ∀ {u v : List C}, Red (u ++ v) → Red v
  | [], _, h => h
  | _ :: u, _, h => red_right (u := u) (red_tail h)

theorem red_join : ∀ {u : List C} {a b : C} {v : List C},
    Red (u ++ [a]) → Red (b :: v) → a ≠ b → Red (u ++ a :: b :: v)
  | [], _, _, _, _, h2, h => ⟨h, h2⟩
  | [_], _, _, _, h1, h2, h => ⟨h1.1, h, h2⟩
  | _ :: d :: u, _, _, _, h1, h2, h => ⟨h1.1, red_join (u := d :: u) h1.2 h2 h⟩

theorem red_reverse : ∀ {w : List C}, Red w → Red w.reverse
  | [], _ => trivial
  | [_], _ => trivial
  | c :: d :: w, h => by
    have h1 : Red (d :: w).reverse := red_reverse h.2
    rw [List.reverse_cons] at h1
    have h2 : (c :: d :: w).reverse = w.reverse ++ d :: c :: [] := by simp
    rw [h2]
    exact red_join h1 trivial (Ne.symm h.1)

theorem act_reverse {σ : C → V → V} (inv : ∀ c x, σ c (σ c x) = x) (w : List C) (x : V) :
    act σ w.reverse (act σ w x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons c w ih =>
    rw [List.reverse_cons, act_append]
    show σ c (act σ w.reverse (act σ w (σ c x))) = x
    rw [ih, inv]

theorem walk_reverse {σ : C → V → V} (inv : ∀ c x, σ c (σ c x) = x) (w : List C) (x : V)
    (h : Walk σ x w) : Walk σ (act σ w x) w.reverse := by
  induction w generalizing x with
  | nil => trivial
  | cons c w ih =>
    rw [List.reverse_cons, walk_append]
    refine ⟨ih _ h.2, ?_, trivial⟩
    show σ c (act σ w.reverse (act σ w (σ c x))) ≠ act σ w.reverse (act σ w (σ c x))
    rw [act_reverse inv, inv]
    exact Ne.symm h.1

theorem exists_red (w : List C) : ∃ w' : List C, Red w' ∧ ∀ (V : Type) (σ : C → V → V),
    (∀ c x, σ c (σ c x) = x) → ∀ x, (Walk σ x w → Walk σ x w') ∧ act σ w' x = act σ w x := by
  induction w with
  | nil => exact ⟨[], trivial, fun _ _ _ _ => ⟨id, rfl⟩⟩
  | cons c w ih =>
    obtain ⟨u, hu, H⟩ := ih
    rcases u with _ | ⟨d, u⟩
    · exact ⟨[c], trivial, fun V σ inv x => ⟨fun h => ⟨h.1, trivial⟩, (H V σ inv (σ c x)).2⟩⟩
    · by_cases hd : c = d
      · subst hd
        refine ⟨u, red_tail hu, fun V σ inv x => ⟨fun h => ?_, ?_⟩⟩
        · have h1 := ((H V σ inv (σ c x)).1 h.2).2
          rwa [inv] at h1
        · have h1 := (H V σ inv (σ c x)).2
          change act σ u (σ c (σ c x)) = _ at h1
          rw [inv] at h1
          exact h1
      · exact ⟨c :: d :: u, ⟨hd, hu⟩, fun V σ inv x =>
          ⟨fun h => ⟨h.1, (H V σ inv (σ c x)).1 h.2⟩, (H V σ inv (σ c x)).2⟩⟩

/-- The whole family as one coloured graph, with a girth function constant on components. -/
structure Sys (C V : Type) where
  s : C → V → V
  G : V → ℕ
  inv : ∀ c p, s c (s c p) = p
  Gs : ∀ c p, G (s c p) = G p
  large : ∀ p, 1000 ≤ G p
  girth : ∀ p (w : List C), w ≠ [] → Red w → Walk s p w → act s w p = p → G p ≤ w.length
  pieces : ∀ p q (w : List C), Red w → Walk s p w → Walk s q w → G p ≤ 100 * w.length → p = q

theorem Sys.Gact (X : Sys C V) (w : List C) (p : V) : X.G (act X.s w p) = X.G p := by
  induction w generalizing p with
  | nil => rfl
  | cons c w ih => exact (ih _).trans (X.Gs c p)

/-- The place `p` of the family continues to a full label preserving map sending `p` to `y`. -/
def Copy (X : Sys C V) (σ : C → W → W) (p : V) (y : W) : Prop :=
  ∃ φ : V → W, φ p = y ∧ ∀ c q, X.s c q ≠ q → σ c (φ q) = φ (X.s c q) ∧ φ (X.s c q) ≠ φ q

theorem hom_walk (X : Sys C V) {σ : C → W → W} {φ : V → W}
    (H : ∀ c q, X.s c q ≠ q → σ c (φ q) = φ (X.s c q) ∧ φ (X.s c q) ≠ φ q)
    (w : List C) (q : V) (h : Walk X.s q w) :
    Walk σ (φ q) w ∧ act σ w (φ q) = φ (act X.s w q) := by
  induction w generalizing q with
  | nil => exact ⟨trivial, rfl⟩
  | cons c w ih =>
    obtain ⟨h1, h2⟩ := H c q h.1
    obtain ⟨h3, h4⟩ := ih _ h.2
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact h2
    · rw [h1]; exact h3
    · show act σ w (σ c (φ q)) = _
      rw [h1]; exact h4

theorem copy_back (X : Sys C V) {σ : C → W → W} (inv : ∀ c x, σ c (σ c x) = x) {p : V} {y : W}
    {w : List C} (hw : Walk X.s p w) (h : Copy X σ (act X.s w p) (act σ w y)) : Copy X σ p y := by
  obtain ⟨φ, h1, H⟩ := h
  refine ⟨φ, ?_, H⟩
  have h2 := (hom_walk X H w.reverse _ (walk_reverse X.inv w p hw)).2
  rw [h1, act_reverse inv, act_reverse X.inv] at h2
  exact h2.symm

theorem copy_push (X : Sys C V) {W' : Type} {σ : C → W → W} {σ' : C → W' → W'} {e : W → W'}
    (he : Function.Injective e) (hs : ∀ c y, σ c y ≠ y → σ' c (e y) = e (σ c y)) {p : V} {y : W}
    (h : Copy X σ p y) : Copy X σ' p (e y) := by
  obtain ⟨φ, rfl, H⟩ := h
  refine ⟨fun q => e (φ q), rfl, fun c q hq => ?_⟩
  obtain ⟨h1, h2⟩ := H c q hq
  exact ⟨by rw [hs c _ (by rw [h1]; exact h2), h1], fun h => h2 (he h)⟩

/-- Readable reduced words longer than `t` percent of the girth lie in copies. -/
def J (X : Sys C V) (t : ℕ) (σ : C → W → W) : Prop :=
  ∀ p y w, Red w → Walk X.s p w → Walk σ y w → t * X.G p ≤ 100 * w.length → Copy X σ p y

def Far (X : Sys C V) (σ : C → W → W) (p : V) (y : W) : Prop :=
  ∃ v w, Walk X.s p (v ++ w) ∧ Walk σ y (v ++ w) ∧ Red w ∧ 10 * X.G p ≤ 100 * w.length

def K (X : Sys C V) (σ : C → W → W) : Prop :=
  ∀ z p q c, p ≠ q → Far X σ p z → Far X σ q z → X.s c p ≠ p → X.s c q ≠ q → σ c z ≠ z

end Basic

section PhaseA
variable {C V W : Type}

def Good (X : Sys C V) (σ : C → W → W) (y : W) (u : List C) : Prop :=
  u = [] ∨ (Red u ∧ (∃ c, u.getLast? = some c ∧ σ c y = y) ∧
    (u.length ≤ 1 ∨ ∃ p q, p ≠ q ∧ Walk X.s p u ∧ Walk X.s q u))

theorem s_inj (X : Sys C V) {c : C} {p q : V} (h : X.s c p = X.s c q) : p = q := by
  rw [← X.inv c p, h, X.inv]

theorem good_tail {X : Sys C V} {σ : C → W → W} {y : W} {d : C} {u : List C}
    (h : Good X σ y (d :: u)) : Good X σ y u := by
  rcases u with _ | ⟨a, u⟩
  · exact Or.inl rfl
  · right
    rcases h with h | ⟨h1, ⟨c, h2, h3⟩, h4⟩
    · simp at h
    · refine ⟨red_tail h1, ⟨c, by simpa using h2, h3⟩, ?_⟩
      rcases h4 with h4 | ⟨p, q, hpq, hp, hq⟩
      · simp at h4
      · exact Or.inr ⟨X.s d p, X.s d q, fun h => hpq (s_inj X h), hp.2, hq.2⟩

theorem good_short {X : Sys C V} {σ : C → W → W} {y : W} {v u' : List C}
    (h : Good X σ y (v ++ u')) (hv : Red v) {p : V} (hp : Walk X.s p v) :
    100 * v.length < X.G p := by
  by_contra hlt
  rw [not_lt] at hlt
  have hl := X.large p
  rcases h with h | ⟨h1, -, h4⟩
  · have h5 : v = [] := (List.append_eq_nil_iff.mp h).1
    subst h5
    simp at hlt
    omega
  · rcases h4 with h4 | ⟨a, b, hab, ha, hb⟩
    · rw [List.length_append] at h4
      omega
    · have ha := ((walk_append _ _ _ _).1 ha).1
      have hb := ((walk_append _ _ _ _).1 hb).1
      exact hab ((X.pieces p a v hv hp ha hlt).symm.trans (X.pieces p b v hv hp hb hlt))

open Classical in
noncomputable def move (σ : C → W → W) (c : C) : W × List C → W × List C
  | (y, []) => if σ c y = y then (y, [c]) else (σ c y, [])
  | (y, d :: u) => if d = c then (y, u) else (y, c :: d :: u)

theorem move_move {X : Sys C V} {σ : C → W → W} (inv : ∀ c x, σ c (σ c x) = x) (c : C) (y : W)
    (u : List C) (h : Good X σ y u) : move σ c (move σ c (y, u)) = (y, u) := by
  rcases u with _ | ⟨d, u⟩
  · by_cases hc : σ c y = y
    · simp [move, hc]
    · have h1 : σ c (σ c y) ≠ σ c y := by rw [inv]; exact Ne.symm hc
      have h2 : move σ c (y, []) = (σ c y, []) := by simp [move, hc]
      have h3 : move σ c (σ c y, []) = (σ c (σ c y), []) := by simp only [move]; rw [if_neg h1]
      rw [h2, h3, inv]
  · by_cases hd : d = c
    · subst hd
      have h2 : move σ d (y, d :: u) = (y, u) := by simp [move]
      rw [h2]
      rcases h with h | ⟨h1, ⟨e, h3, h4⟩, -⟩
      · simp at h
      · rcases u with _ | ⟨a, u⟩
        · simp at h3
          subst h3
          simp [move, h4]
        · have h5 : a ≠ d := Ne.symm h1.1
          simp [move, h5]
    · simp [move, hd]

theorem move_ne (σ : C → W → W) (c : C) (a : W × List C) : move σ c a ≠ a := by
  obtain ⟨y, u⟩ := a
  rcases u with _ | ⟨d, u⟩
  · by_cases hc : σ c y = y <;> simp [move, hc]
  · by_cases hd : d = c <;> simp [move, hd]

abbrev Node (X : Sys C V) (σ : C → W → W) : Type := {a : W × List C // Good X σ a.1 a.2}

open Classical in
noncomputable def sA (X : Sys C V) (σ : C → W → W) (c : C) (a : Node X σ) : Node X σ :=
  if h : Good X σ (move σ c a.1).1 (move σ c a.1).2 then ⟨move σ c a.1, h⟩ else a

theorem sA_pos {X : Sys C V} {σ : C → W → W} {c : C} {a : Node X σ}
    (h : Good X σ (move σ c a.1).1 (move σ c a.1).2) : (sA X σ c a).1 = move σ c a.1 := by
  unfold sA
  rw [dif_pos h]

theorem sA_val {X : Sys C V} {σ : C → W → W} {c : C} {a : Node X σ}
    (h : sA X σ c a ≠ a) : (sA X σ c a).1 = move σ c a.1 := by
  by_cases h1 : Good X σ (move σ c a.1).1 (move σ c a.1).2
  · exact sA_pos h1
  · exact absurd (by unfold sA; rw [dif_neg h1]) h

theorem sA_ne {X : Sys C V} {σ : C → W → W} {c : C} {a : Node X σ}
    (h : Good X σ (move σ c a.1).1 (move σ c a.1).2) : sA X σ c a ≠ a := by
  intro h1
  have h2 := sA_pos h
  rw [h1] at h2
  exact move_ne σ c a.1 h2.symm

theorem sA_inv {X : Sys C V} {σ : C → W → W} (inv : ∀ c x, σ c (σ c x) = x) (c : C)
    (a : Node X σ) : sA X σ c (sA X σ c a) = a := by
  by_cases h : Good X σ (move σ c a.1).1 (move σ c a.1).2
  · have h1 := sA_pos h
    have h2 : move σ c (sA X σ c a).1 = a.1 := by
      rw [h1]; exact move_move inv c a.1.1 a.1.2 a.2
    apply Subtype.ext
    rw [sA_pos (by rw [h2]; exact a.2), h2]
  · have h1 : sA X σ c a = a := by unfold sA; rw [dif_neg h]
    rw [h1, h1]

theorem walk_out {X : Sys C V} {σ : C → W → W} (w : List C) : ∀ (a : Node X σ) (y : W) (d : C)
    (u : List C), a.1 = (y, d :: u) → Red (d :: w) → Walk (sA X σ) a w →
    (act (sA X σ) w a).1 = (y, w.reverse ++ d :: u) := by
  induction w with
  | nil => intro a y d u ha _ _; exact ha
  | cons c w ih =>
    intro a y d u ha hr hw
    have h1 := sA_val hw.1
    have hdc : d ≠ c := hr.1
    have h2 : move σ c (y, d :: u) = (y, c :: d :: u) := by simp [move, hdc]
    rw [ha, h2] at h1
    have h3 := ih (sA X σ c a) y c (d :: u) h1 hr.2 hw.2
    show (act (sA X σ) w (sA X σ c a)).1 = _
    rw [h3]
    simp

theorem out_short {X : Sys C V} {σ : C → W → W} {w : List C} {c : C} {a : Node X σ} {y : W}
    {u : List C} (hm : move σ c a.1 = (y, c :: u)) (hr : Red (c :: w))
    (hw : Walk (sA X σ) a (c :: w)) {p : V} (hp : Walk X.s p (c :: w)) :
    100 * (c :: w).length < X.G p := by
  have h1 := walk_out w (sA X σ c a) y c u ((sA_val hw.1).trans hm) hr hw.2
  have h2 := (act (sA X σ) w (sA X σ c a)).2
  rw [h1] at h2
  have h3 : w.reverse ++ c :: u = (c :: w).reverse ++ u := by simp
  simp only [h3] at h2
  have h4 := good_short h2 (red_reverse hr) (walk_reverse X.inv _ _ hp)
  rwa [X.Gact, List.length_reverse] at h4

theorem climb {X : Sys C V} {σ : C → W → W} (w : List C) : ∀ (a : Node X σ) (y : W) (u : List C)
    (p : V), a.1 = (y, u) → Red w → Walk (sA X σ) a w → Walk X.s p w →
    ∃ n1 u' w', u = n1 ++ u' ∧ w = n1 ++ w' ∧ (act (sA X σ) n1 a).1 = (y, u') ∧
      (u' = [] ∨ 100 * w'.length < X.G p) := by
  induction w with
  | nil =>
    intro a y u p ha _ _ _
    refine ⟨[], u, [], rfl, rfl, ha, Or.inr ?_⟩
    have := X.large p
    simp only [List.length_nil]
    omega
  | cons c w ih =>
    intro a y u p ha hr hw hp
    rcases u with _ | ⟨d, u⟩
    · exact ⟨[], [], c :: w, rfl, rfl, ha, Or.inl rfl⟩
    · by_cases hd : d = c
      · subst hd
        have h1 : (sA X σ d a).1 = (y, u) := by rw [sA_val hw.1, ha]; simp [move]
        obtain ⟨n1, u', w', e1, e2, e3, e4⟩ := ih _ y u (X.s d p) h1 (red_tail hr) hw.2 hp.2
        rw [X.Gs] at e4
        exact ⟨d :: n1, u', w', by rw [e1]; rfl, by rw [e2]; rfl, e3, e4⟩
      · refine ⟨[], d :: u, c :: w, rfl, rfl, ha, Or.inr (out_short (y := y) (u := d :: u) ?_ hr hw hp)⟩
        rw [ha]
        simp [move, hd]

theorem base {X : Sys C V} {σ : C → W → W} (w : List C) : ∀ (a : Node X σ) (y : W) (p : V),
    a.1 = (y, []) → Red w → Walk (sA X σ) a w → Walk X.s p w →
    ∃ q n, w = q ++ n ∧ Walk σ y q ∧ 100 * n.length < X.G p := by
  induction w with
  | nil =>
    intro a y p _ _ _ _
    have := X.large p
    exact ⟨[], [], rfl, trivial, by simp only [List.length_nil]; omega⟩
  | cons c w ih =>
    intro a y p ha hr hw hp
    by_cases h : σ c y = y
    · refine ⟨[], c :: w, rfl, trivial, out_short (y := y) (u := []) ?_ hr hw hp⟩
      rw [ha]
      simp [move, h]
    · have h1 : (sA X σ c a).1 = (σ c y, []) := by rw [sA_val hw.1, ha]; simp [move, h]
      obtain ⟨q, n, e1, e2, e3⟩ := ih _ _ (X.s c p) h1 (red_tail hr) hw.2 hp.2
      rw [X.Gs] at e3
      exact ⟨c :: q, n, by rw [e1]; rfl, ⟨h, e2⟩, e3⟩

theorem back {X : Sys C V} {σ : C → W → W} (v : List C) : ∀ (a : Node X σ) (y : W) (u : List C)
    (p : V), a.1 = (y, u) → Walk (sA X σ) a v → Walk X.s p v → (act (sA X σ) v a).1.2 = [] →
    Walk X.s p u := by
  induction v with
  | nil =>
    intro a y u p ha _ _ h
    have h1 : a.1.2 = [] := h
    rw [ha] at h1
    have h2 : u = [] := h1
    subst h2
    trivial
  | cons c v ih =>
    intro a y u p ha hw hp h
    have h1 := sA_val hw.1
    rw [ha] at h1
    rcases u with _ | ⟨d, u⟩
    · trivial
    · by_cases hd : d = c
      · subst hd
        exact ⟨hp.1, ih _ y u _ (h1.trans (by simp [move])) hw.2 hp.2 h⟩
      · have h2 := (ih _ y (c :: d :: u) _ (h1.trans (by simp [move, hd])) hw.2 hp.2 h).2
        rwa [X.inv] at h2

theorem far_walk {X : Sys C V} {σ : C → W → W} {a : Node X σ} {p : V} (h : Far X (sA X σ) p a) :
    Walk X.s p a.1.2 := by
  obtain ⟨v, w, h1, h2, hr, hl⟩ := h
  have h1' := (walk_append _ _ _ _).1 h1
  have h2' := (walk_append _ _ _ _).1 h2
  obtain ⟨n1, u', w', e1, e2, e3, e4⟩ := climb w (act (sA X σ) v a) _ _ _ rfl hr h2'.2 h1'.2
  subst e2
  have h3 := (walk_append _ _ _ _).1 h1'.2
  have h4 := (walk_append _ _ _ _).1 h2'.2
  rcases e4 with e4 | e4
  · refine back (v ++ n1) a a.1.1 a.1.2 p rfl ((walk_append _ _ _ _).2 ⟨h2'.1, h4.1⟩)
      ((walk_append _ _ _ _).2 ⟨h1'.1, h3.1⟩) ?_
    rw [act_append, e3]
    exact e4
  · have h5 := (act (sA X σ) v a).2
    rw [e1] at h5
    have h6 := good_short h5 (red_left hr) h3.1
    have h7 := X.large p
    rw [X.Gact] at h6 e4
    rw [List.length_append] at hl
    omega

theorem phaseA (X : Sys C V) (σ : C → W → W) (inv : ∀ c x, σ c (σ c x) = x) (hJ : J X 12 σ) :
    ∃ (W' : Type) (σ' : C → W' → W') (e : W → W'), (∀ c x, σ' c (σ' c x) = x) ∧
      Function.Injective e ∧ (∀ c y, σ c y ≠ y → σ' c (e y) = e (σ c y)) ∧
      (∀ c y, σ' c (e y) ≠ e y) ∧ J X 14 σ' ∧ K X σ' := by
  let e : W → Node X σ := fun y => ⟨(y, []), Or.inl rfl⟩
  have he : Function.Injective e := fun y y' h => congrArg (fun a : Node X σ => a.1.1) h
  have hg : ∀ c y, Good X σ (move σ c (y, [])).1 (move σ c (y, [])).2 := by
    intro c y
    by_cases h : σ c y = y
    · have h1 : move σ c (y, []) = (y, [c]) := by simp [move, h]
      rw [h1]
      exact Or.inr ⟨trivial, ⟨c, by simp, h⟩, Or.inl (by simp)⟩
    · have h1 : move σ c (y, []) = (σ c y, []) := by simp [move, h]
      rw [h1]
      exact Or.inl rfl
  have hs : ∀ c y, σ c y ≠ y → sA X σ c (e y) = e (σ c y) := by
    intro c y h
    apply Subtype.ext
    rw [sA_pos (hg c y)]
    show move σ c (y, []) = (σ c y, [])
    simp [move, h]
  refine ⟨Node X σ, sA X σ, e, sA_inv inv, he, hs, fun c y => sA_ne (hg c y), ?_, ?_⟩
  · intro p a w hr hp hw hl
    obtain ⟨n1, u', w', e1, e2, e3, e4⟩ := climb w a _ _ p rfl hr hw hp
    subst e2
    have h3 := (walk_append _ _ _ _).1 hp
    have h4 := (walk_append _ _ _ _).1 hw
    have h5 := a.2
    rw [e1] at h5
    have h6 := good_short h5 (red_left hr) h3.1
    have h7 := X.large p
    rw [List.length_append] at hl
    rcases e4 with e4 | e4
    · subst e4
      obtain ⟨q, n, f1, f2, f3⟩ := base w' _ _ _ e3 (red_right hr) h4.2 h3.2
      subst f1
      have h8 := (walk_append _ _ _ _).1 h3.2
      have h9 := hJ (act X.s n1 p) a.1.1 q (red_left (red_right hr)) h8.1 f2 (by
        rw [X.Gact] at f3 ⊢
        rw [List.length_append] at hl
        omega)
      apply copy_back X (sA_inv inv) h3.1
      have h10 := copy_push X he hs h9
      have h11 : act (sA X σ) n1 a = e a.1.1 := Subtype.ext e3
      rw [h11]
      exact h10
    · omega
  · intro a p q c hpq hp hq hcp hcq
    apply sA_ne
    have h1 := far_walk hp
    have h2 := far_walk hq
    have h3 := a.2
    obtain ⟨⟨y, u⟩, ha⟩ := a
    change Good X σ (move σ c (y, u)).1 (move σ c (y, u)).2
    change Walk X.s p u at h1
    change Walk X.s q u at h2
    change Good X σ y u at h3
    rcases u with _ | ⟨d, u⟩
    · exact hg c y
    · by_cases hd : d = c
      · have h4 : move σ c (y, d :: u) = (y, u) := by simp [move, hd]
        rw [h4]
        exact good_tail h3
      · have h4 : move σ c (y, d :: u) = (y, c :: d :: u) := by simp [move, hd]
        rw [h4]
        rcases h3 with h3 | ⟨g1, ⟨b, g2, g3⟩, -⟩
        · simp at h3
        · refine Or.inr ⟨⟨Ne.symm hd, g1⟩, ⟨b, by simpa using g2, g3⟩,
            Or.inr ⟨X.s c p, X.s c q, fun h => hpq (s_inj X h), ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
          · rw [X.inv]; exact Ne.symm hcp
          · rw [X.inv]; exact h1
          · rw [X.inv]; exact Ne.symm hcq
          · rw [X.inv]; exact h2

end PhaseA

section PhaseB
variable {C V W : Type}

def Rel (X : Sys C V) (σ : C → W → W) (r r' : V × W) : Prop :=
  ∃ w, Walk X.s r.1 w ∧ Walk σ r.2 w ∧ act X.s w r.1 = r'.1 ∧ act σ w r.2 = r'.2

theorem rel_refl (X : Sys C V) (σ : C → W → W) (r : V × W) : Rel X σ r r :=
  ⟨[], trivial, trivial, rfl, rfl⟩

theorem rel_symm {X : Sys C V} {σ : C → W → W} (inv : ∀ c x, σ c (σ c x) = x) {r r' : V × W}
    (h : Rel X σ r r') : Rel X σ r' r := by
  obtain ⟨w, h1, h2, h3, h4⟩ := h
  refine ⟨w.reverse, ?_, ?_, ?_, ?_⟩
  · rw [← h3]; exact walk_reverse X.inv _ _ h1
  · rw [← h4]; exact walk_reverse inv _ _ h2
  · rw [← h3]; exact act_reverse X.inv _ _
  · rw [← h4]; exact act_reverse inv _ _

theorem rel_trans {X : Sys C V} {σ : C → W → W} {r r' r'' : V × W}
    (h : Rel X σ r r') (h' : Rel X σ r' r'') : Rel X σ r r'' := by
  obtain ⟨w, h1, h2, h3, h4⟩ := h
  obtain ⟨v, g1, g2, g3, g4⟩ := h'
  refine ⟨w ++ v, (walk_append _ _ _ _).2 ⟨h1, ?_⟩, (walk_append _ _ _ _).2 ⟨h2, ?_⟩, ?_, ?_⟩
  · rw [h3]; exact g1
  · rw [h4]; exact g2
  · rw [act_append, h3]; exact g3
  · rw [act_append, h4]; exact g4

def Big (X : Sys C V) (σ : C → W → W) (r : V × W) : Prop := Far X σ r.1 r.2 ∧ ¬ Copy X σ r.1 r.2

theorem big_rel {X : Sys C V} {σ : C → W → W} (inv : ∀ c x, σ c (σ c x) = x) {r r' : V × W}
    (hb : Big X σ r) (h : Rel X σ r r') : Big X σ r' := by
  obtain ⟨⟨v, u, a1, a2, a3, a4⟩, hn⟩ := hb
  obtain ⟨w, h1, h2, h3, h4⟩ := rel_symm inv h
  constructor
  · refine ⟨w ++ v, u, ?_, ?_, a3, ?_⟩
    · rw [List.append_assoc, walk_append, h3]; exact ⟨h1, a1⟩
    · rw [List.append_assoc, walk_append, h4]; exact ⟨h2, a2⟩
    · rwa [← h3, X.Gact] at a4
  · intro hc
    apply hn
    obtain ⟨w, h1, h2, h3, h4⟩ := h
    apply copy_back X inv h1
    rw [h3, h4]
    exact hc

def Cell (X : Sys C V) (σ : C → W → W) : Type :=
  {P : Set (V × W) // ∃ r, Big X σ r ∧ P = {r' | Rel X σ r r'}}

def mk (X : Sys C V) (σ : C → W → W) (r : V × W) (h : Big X σ r) : Cell X σ :=
  ⟨{r' | Rel X σ r r'}, r, h, rfl⟩

theorem cell_big {X : Sys C V} {σ : C → W → W} (inv : ∀ c x, σ c (σ c x) = x) (P : Cell X σ)
    {r : V × W} (h : r ∈ P.1) : Big X σ r := by
  obtain ⟨P, r0, hb, rfl⟩ := P
  exact big_rel inv hb h

theorem cell_rel {X : Sys C V} {σ : C → W → W} (inv : ∀ c x, σ c (σ c x) = x) (P : Cell X σ)
    {r r' : V × W} (h : r ∈ P.1) (h' : r' ∈ P.1) : Rel X σ r r' := by
  obtain ⟨P, r0, hb, rfl⟩ := P
  exact rel_trans (rel_symm inv h) h'

theorem cell_step {X : Sys C V} {σ : C → W → W} (P : Cell X σ)
    {r r' : V × W} (h : r ∈ P.1) (h' : Rel X σ r r') : r' ∈ P.1 := by
  obtain ⟨P, r0, hb, rfl⟩ := P
  exact rel_trans h h'

theorem cell_eq {X : Sys C V} {σ : C → W → W} (inv : ∀ c x, σ c (σ c x) = x) (P : Cell X σ)
    {r : V × W} (h : r ∈ P.1) (hb : Big X σ r) : P = mk X σ r hb := by
  apply Subtype.ext
  ext r'
  exact ⟨fun h' => cell_rel inv P h h', fun h' => cell_step P h h'⟩

theorem cell_red {X : Sys C V} {σ : C → W → W} (inv : ∀ c x, σ c (σ c x) = x) (hJ : J X 14 σ)
    (P : Cell X σ) {r r' : V × W} (h : r ∈ P.1) (h' : r' ∈ P.1) :
    ∃ v, Red v ∧ Walk X.s r.1 v ∧ Walk σ r.2 v ∧ act X.s v r.1 = r'.1 ∧ act σ v r.2 = r'.2 ∧
      100 * v.length < 14 * X.G r.1 := by
  obtain ⟨w, h1, h2, h3, h4⟩ := cell_rel inv P h h'
  obtain ⟨v, hv, H⟩ := exists_red w
  have a1 := H V X.s X.inv r.1
  have a2 := H W σ inv r.2
  refine ⟨v, hv, a1.1 h1, a2.1 h2, a1.2.trans h3, a2.2.trans h4, ?_⟩
  by_contra hlt
  rw [not_lt] at hlt
  exact (cell_big inv P h).2 (hJ _ _ v hv (a1.1 h1) (a2.1 h2) hlt)

theorem cell_fun {X : Sys C V} {σ : C → W → W} (inv : ∀ c x, σ c (σ c x) = x) (hJ : J X 14 σ)
    (P : Cell X σ) {x : V} {z z' : W} (h : (x, z) ∈ P.1) (h' : (x, z') ∈ P.1) : z = z' := by
  obtain ⟨v, h1, h2, h3, h4, h5, h6⟩ := cell_red inv hJ P h h'
  by_cases hv : v = []
  · subst hv
    exact h5
  · have h7 := X.girth x v hv h1 h2 h4
    have h8 := X.large x
    change 100 * v.length < 14 * X.G x at h6
    omega

theorem thru {X : Sys C V} {σ : C → W → W} (inv : ∀ c x, σ c (σ c x) = x) (hJ : J X 14 σ)
    (P : Cell X σ) {x x' : V} {z z' : W} {c : C} {m : List C} (h : (x, z) ∈ P.1)
    (h' : (x', z') ∈ P.1) (hc : σ c z = z) (hr : Red (c :: m)) (hw : Walk X.s x (c :: m))
    (ha : act X.s (c :: m) x = x') : 86 * X.G x ≤ 100 * (c :: m).length := by
  obtain ⟨v, h1, h2, h3, h4, h5, h6⟩ := cell_red inv hJ P h' h
  change Walk X.s x' v at h2
  change Walk σ z' v at h3
  change act X.s v x' = x at h4
  change act σ v z' = z at h5
  change 100 * v.length < 14 * X.G x' at h6
  have hred : Red (v ++ c :: m) := by
    rcases List.eq_nil_or_concat' v with rfl | ⟨L, d, rfl⟩
    · exact hr
    · have hdc : d ≠ c := by
        rintro rfl
        rw [walk_append] at h3
        rw [act_append] at h5
        have h7 : σ d (act σ L z') ≠ act σ L z' := h3.2.1
        have h8 : σ d (act σ L z') = z := h5
        apply h7
        rw [h8, ← hc, ← h8, inv]
      rw [List.append_assoc]
      exact red_join h1 hr hdc
  have h9 := X.girth x' (v ++ c :: m) (by simp) hred
    ((walk_append _ _ _ _).2 ⟨h2, by rw [h4]; exact hw⟩) (by rw [act_append, h4]; exact ha)
  have h10 : X.G x' = X.G x := by rw [← ha, X.Gact]
  rw [List.length_append] at h9
  rw [h10] at h9 h6
  omega

def New (X : Sys C V) (σ : C → W → W) : Type := {a : Cell X σ × V // ∀ z, (a.2, z) ∉ a.1.1}

open Classical in
noncomputable def phi (X : Sys C V) (σ : C → W → W) (P : Cell X σ) (x : V) : W ⊕ New X σ :=
  if h : ∃ z, (x, z) ∈ P.1 then Sum.inl h.choose else Sum.inr ⟨(P, x), fun z hz => h ⟨z, hz⟩⟩

open Classical in
noncomputable def sB (X : Sys C V) (σ : C → W → W) (c : C) : W ⊕ New X σ → W ⊕ New X σ
  | Sum.inl z => if σ c z = z then
      (if h : ∃ x, Big X σ (x, z) ∧ X.s c x ≠ x then
        phi X σ (mk X σ _ h.choose_spec.1) (X.s c h.choose) else Sum.inl z)
      else Sum.inl (σ c z)
  | Sum.inr a => phi X σ a.1.1 (X.s c a.1.2)

theorem phi_in {X : Sys C V} {σ : C → W → W} (inv : ∀ c x, σ c (σ c x) = x) (hJ : J X 14 σ)
    (P : Cell X σ) {x : V} {z : W} (h : (x, z) ∈ P.1) : phi X σ P x = Sum.inl z := by
  have hex : ∃ z, (x, z) ∈ P.1 := ⟨z, h⟩
  unfold phi
  rw [dif_pos hex, cell_fun inv hJ P hex.choose_spec h]

theorem phi_out {X : Sys C V} {σ : C → W → W} (P : Cell X σ) {x : V} (h : ∀ z, (x, z) ∉ P.1) :
    phi X σ P x = Sum.inr ⟨(P, x), h⟩ := by
  unfold phi
  rw [dif_neg (fun ⟨z, hz⟩ => h z hz)]

theorem sB_old {X : Sys C V} {σ : C → W → W} {c : C} {z : W} (h : σ c z ≠ z) :
    sB X σ c (Sum.inl z) = Sum.inl (σ c z) := by
  simp only [sB]
  rw [if_neg h]

theorem sB_none {X : Sys C V} {σ : C → W → W} {c : C} {z : W} (h : σ c z = z)
    (h' : ¬ ∃ x, Big X σ (x, z) ∧ X.s c x ≠ x) : sB X σ c (Sum.inl z) = Sum.inl z := by
  simp only [sB]
  rw [if_pos h, dif_neg h']

theorem homB {X : Sys C V} {σ : C → W → W} (inv : ∀ c x, σ c (σ c x) = x) (hJ : J X 14 σ)
    (hK : K X σ) (P : Cell X σ) (c : C) (x : V) (hx : X.s c x ≠ x) :
    sB X σ c (phi X σ P x) = phi X σ P (X.s c x) ∧ phi X σ P (X.s c x) ≠ phi X σ P x := by
  by_cases h : ∃ z, (x, z) ∈ P.1
  · obtain ⟨z, hz⟩ := h
    rw [phi_in inv hJ P hz]
    by_cases hc : σ c z = z
    · have hout : ∀ z', (X.s c x, z') ∉ P.1 := by
        intro z' hz'
        have h1 := thru inv hJ P (m := []) hz hz' hc trivial ⟨hx, trivial⟩ rfl
        have h2 := X.large x
        simp only [List.length_cons, List.length_nil] at h1
        omega
      rw [phi_out P hout]
      refine ⟨?_, by simp⟩
      have hex : ∃ x, Big X σ (x, z) ∧ X.s c x ≠ x := ⟨x, cell_big inv P hz, hx⟩
      have e1 : sB X σ c (Sum.inl z) =
          phi X σ (mk X σ _ hex.choose_spec.1) (X.s c hex.choose) := by
        simp only [sB]
        rw [if_pos hc, dif_pos hex]
      have e2 : hex.choose = x := by
        by_contra hne
        exact hK z _ _ c hne hex.choose_spec.1.1 (cell_big inv P hz).1 hex.choose_spec.2 hx hc
      have e3 : ∀ x' (hb : Big X σ (x', z)), x' = x →
          phi X σ (mk X σ (x', z) hb) (X.s c x') = Sum.inr ⟨(P, X.s c x), hout⟩ := by
        rintro x' hb rfl
        rw [← cell_eq inv P hz hb]
        exact phi_out P hout
      rw [e1]
      exact e3 _ _ e2
    · have h2 : (X.s c x, σ c z) ∈ P.1 :=
        cell_step P hz ⟨[c], ⟨hx, trivial⟩, ⟨hc, trivial⟩, rfl, rfl⟩
      rw [phi_in inv hJ P h2, sB_old hc]
      exact ⟨rfl, fun h => hc (Sum.inl.inj h)⟩
  · have h' : ∀ z, (x, z) ∉ P.1 := fun z hz => h ⟨z, hz⟩
    rw [phi_out P h']
    refine ⟨rfl, ?_⟩
    by_cases h2 : ∃ z, (X.s c x, z) ∈ P.1
    · obtain ⟨z, hz⟩ := h2
      rw [phi_in inv hJ P hz]
      simp
    · rw [phi_out P (fun z hz => h2 ⟨z, hz⟩)]
      intro he
      exact hx (congrArg (fun a : New X σ => a.1.2) (Sum.inr.inj he))

theorem sB_new {X : Sys C V} {σ : C → W → W} {c : C} {z : W} (h : σ c z = z)
    (h' : sB X σ c (Sum.inl z) ≠ Sum.inl z) : ∃ x, Big X σ (x, z) ∧ X.s c x ≠ x := by
  by_contra h1
  exact h' (sB_none h h1)

theorem sB_inv {X : Sys C V} {σ : C → W → W} (inv : ∀ c x, σ c (σ c x) = x) (hJ : J X 14 σ)
    (hK : K X σ) (c : C) (a : W ⊕ New X σ) : sB X σ c (sB X σ c a) = a := by
  have key : ∀ (P : Cell X σ) x, X.s c x ≠ x →
      sB X σ c (sB X σ c (phi X σ P x)) = phi X σ P x := by
    intro P x hx
    rw [(homB inv hJ hK P c x hx).1,
      (homB inv hJ hK P c (X.s c x) (by rw [X.inv]; exact Ne.symm hx)).1, X.inv]
  rcases a with z | ⟨⟨P, x⟩, h⟩
  · by_cases hc : σ c z = z
    · by_cases h1 : ∃ x, Big X σ (x, z) ∧ X.s c x ≠ x
      · obtain ⟨x, hb, hx⟩ := h1
        have h2 := key (mk X σ (x, z) hb) x hx
        rwa [phi_in inv hJ (mk X σ (x, z) hb) (rel_refl X σ (x, z))] at h2
      · rw [sB_none hc h1, sB_none hc h1]
    · rw [sB_old hc, sB_old (by rw [inv]; exact Ne.symm hc), inv]
  · have h1 : phi X σ P x = Sum.inr ⟨(P, x), h⟩ := phi_out P h
    by_cases hx : X.s c x = x
    · have h2 : sB X σ c (Sum.inr ⟨(P, x), h⟩) = Sum.inr ⟨(P, x), h⟩ := by
        show phi X σ P (X.s c x) = _
        rw [hx, h1]
      rw [h2, h2]
    · rw [← h1]
      exact key P x hx

theorem inside {X : Sys C V} {σ : C → W → W} (inv : ∀ c x, σ c (σ c x) = x) (hJ : J X 14 σ)
    (hK : K X σ) (P : Cell X σ) (w : List C) : ∀ x, Walk (sB X σ) (phi X σ P x) w →
    ∃ m w', w = m ++ w' ∧ Walk X.s x m ∧ (w' = [] ∨ ∃ z, (act X.s m x, z) ∈ P.1) := by
  induction w with
  | nil => exact fun x _ => ⟨[], [], rfl, trivial, Or.inl rfl⟩
  | cons c w ih =>
    intro x hw
    by_cases h : ∃ z, (x, z) ∈ P.1
    · exact ⟨[], c :: w, rfl, trivial, Or.inr h⟩
    · have h' : ∀ z, (x, z) ∉ P.1 := fun z hz => h ⟨z, hz⟩
      have hx : X.s c x ≠ x := by
        intro he
        apply hw.1
        rw [phi_out P h']
        show phi X σ P (X.s c x) = _
        rw [he, phi_out P h']
      have h2 := hw.2
      rw [(homB inv hJ hK P c x hx).1] at h2
      obtain ⟨m, w', e, h3, h4⟩ := ih _ h2
      exact ⟨c :: m, w', by rw [e]; rfl, ⟨hx, h3⟩, h4⟩

theorem mainB {X : Sys C V} {σ : C → W → W} (inv : ∀ c x, σ c (σ c x) = x) (hJ : J X 14 σ)
    (hK : K X σ) (w : List C) : ∀ z p, Red w → Walk X.s p w → Walk (sB X σ) (Sum.inl z) w →
    ¬ Copy X (sB X σ) p (Sum.inl z) →
    ∃ q m, w = q ++ m ∧ Walk σ z q ∧ 100 * m.length < X.G p := by
  induction w with
  | nil =>
    intro z p _ _ _ _
    have := X.large p
    exact ⟨[], [], rfl, trivial, by simp only [List.length_nil]; omega⟩
  | cons c w ih =>
    intro z p hr hp hw hn
    by_cases hc : σ c z = z
    · refine ⟨[], c :: w, rfl, trivial, ?_⟩
      obtain ⟨x, hb, hx⟩ := sB_new hc hw.1
      have hz : (x, z) ∈ (mk X σ (x, z) hb).1 := rel_refl X σ (x, z)
      have hxp : x ≠ p := by
        rintro rfl
        exact hn ⟨phi X σ (mk X σ (x, z) hb), phi_in inv hJ _ hz,
          fun c q hq => homB inv hJ hK _ c q hq⟩
      have h1 := hw.2
      rw [← phi_in inv hJ _ hz, (homB inv hJ hK _ c x hx).1] at h1
      obtain ⟨m, w', e, h3, h4⟩ := inside inv hJ hK _ w _ h1
      by_contra hlt
      rw [not_lt] at hlt
      rcases h4 with rfl | ⟨z', h4⟩
      · rw [List.append_nil] at e
        subst e
        exact hxp (X.pieces p x (c :: w) hr hp ⟨hx, h3⟩ hlt).symm
      · subst e
        have hr' : Red (c :: m) := red_left (u := c :: m) (v := w') hr
        have hp' : Walk X.s p (c :: m) := ((walk_append X.s (c :: m) w' p).1 hp).1
        have h5 := thru inv hJ _ hz h4 hc hr' ⟨hx, h3⟩ rfl
        exact hxp (X.pieces x p (c :: m) hr' ⟨hx, h3⟩ hp' (by omega))
    · have hs : sB X σ c (Sum.inl z) = Sum.inl (σ c z) := sB_old hc
      have h1 := hw.2
      rw [hs] at h1
      obtain ⟨q, m, e, h2, h3⟩ := ih (σ c z) (X.s c p) (red_tail hr) hp.2 h1 (fun hcopy =>
        hn (copy_back X (sB_inv inv hJ hK) (w := [c]) ⟨hp.1, trivial⟩ (by
          show Copy X (sB X σ) (X.s c p) (sB X σ c (Sum.inl z))
          rw [hs]
          exact hcopy)))
      rw [X.Gs] at h3
      exact ⟨c :: q, m, by rw [e]; rfl, ⟨hc, h2⟩, h3⟩

theorem phaseB (X : Sys C V) (σ : C → W → W) (inv : ∀ c x, σ c (σ c x) = x) (hJ : J X 14 σ)
    (hK : K X σ) : ∃ (W' : Type) (σ' : C → W' → W') (e : W → W'), (∀ c x, σ' c (σ' c x) = x) ∧
      Function.Injective e ∧ (∀ c y, σ c y ≠ y → σ' c (e y) = e (σ c y)) ∧ J X 12 σ' := by
  have hphi : ∀ P x, Copy X (sB X σ) x (phi X σ P x) := fun P x =>
    ⟨phi X σ P, rfl, fun c q hq => homB inv hJ hK P c q hq⟩
  have hold : ∀ z p w, Red w → Walk X.s p w → Walk (sB X σ) (Sum.inl z) w →
      11 * X.G p ≤ 100 * w.length → Copy X (sB X σ) p (Sum.inl z) := by
    intro z p w hr hp hw hl
    by_contra hn
    obtain ⟨q, m, e, h1, h2⟩ := mainB inv hJ hK w z p hr hp hw hn
    subst e
    rw [List.length_append] at hl
    have hf : Far X σ p z :=
      ⟨[], q, ((walk_append _ _ _ _).1 hp).1, h1, red_left hr, by omega⟩
    by_cases hcz : Copy X σ p z
    · exact hn (copy_push X Sum.inl_injective (fun c y hy => sB_old hy) hcz)
    · have hb : Big X σ (p, z) := ⟨hf, hcz⟩
      have h3 := hphi (mk X σ (p, z) hb) p
      rw [phi_in inv hJ (mk X σ (p, z) hb) (rel_refl X σ (p, z))] at h3
      exact hn h3
  refine ⟨W ⊕ New X σ, sB X σ, Sum.inl, sB_inv inv hJ hK, Sum.inl_injective,
    fun c y hy => sB_old hy, ?_⟩
  intro p a w hr hp hw hl
  rcases a with z | ⟨⟨P, x⟩, h⟩
  · exact hold z p w hr hp hw (by omega)
  · have h1 : phi X σ P x = Sum.inr ⟨(P, x), h⟩ := phi_out P h
    rw [← h1] at hw ⊢
    by_cases hxp : p = x
    · subst hxp
      exact hphi P p
    · obtain ⟨m, w', e, h3, h4⟩ := inside inv hJ hK P w x hw
      subst e
      have hp' := (walk_append _ _ _ _).1 hp
      have hw' := (walk_append _ _ _ _).1 hw
      have hm : 100 * m.length < X.G p := by
        by_contra hlt
        rw [not_lt] at hlt
        exact hxp (X.pieces p x m (red_left hr) hp'.1 h3 hlt)
      rw [List.length_append] at hl
      rcases h4 with rfl | ⟨z, h4⟩
      · simp only [List.length_nil] at hl
        omega
      · apply copy_back X (sB_inv inv hJ hK) hp'.1
        have h5 : act (sB X σ) m (phi X σ P x) = Sum.inl z := by
          rw [(hom_walk X (fun c q hq => homB inv hJ hK P c q hq) m x h3).2]
          exact phi_in inv hJ P h4
        have h6 := hw'.2
        rw [h5] at h6 ⊢
        exact hold z _ w' (red_right hr) hp'.2 h6 (by rw [X.Gact]; omega)

end PhaseB

section Limit
variable {C V : Type}

structure Stage (X : Sys C V) where
  Y : Type
  σ : C → Y → Y
  inv : ∀ c x, σ c (σ c x) = x
  j : J X 12 σ

theorem step {X : Sys C V} (S : Stage X) : ∃ (S' : Stage X) (e : S.Y → S'.Y),
    Function.Injective e ∧ (∀ c y, S.σ c y ≠ y → S'.σ c (e y) = e (S.σ c y)) ∧
      ∀ c y, S'.σ c (e y) ≠ e y := by
  obtain ⟨Z, σ1, e1, i1, inj1, ext1, com1, j1, k1⟩ := phaseA X S.σ S.inv S.j
  obtain ⟨W, σ2, e2, i2, inj2, ext2, j2⟩ := phaseB X σ1 i1 j1 k1
  refine ⟨⟨W, σ2, i2, j2⟩, e2 ∘ e1, inj2.comp inj1, ?_, ?_⟩
  · intro c y h
    show σ2 c (e2 (e1 y)) = e2 (e1 (S.σ c y))
    rw [ext2 c _ (com1 c y), ext1 c y h]
  · intro c y
    show σ2 c (e2 (e1 y)) ≠ e2 (e1 y)
    rw [ext2 c _ (com1 c y)]
    exact fun h => com1 c y (inj2 h)

noncomputable def nxt {X : Sys C V} (S : Stage X) : Stage X := (step S).choose

noncomputable def up {X : Sys C V} (S : Stage X) : S.Y → (nxt S).Y := (step S).choose_spec.choose

theorem up_inj {X : Sys C V} (S : Stage X) : Function.Injective (up S) :=
  (step S).choose_spec.choose_spec.1

theorem up_ext {X : Sys C V} (S : Stage X) (c : C) (y : S.Y) (h : S.σ c y ≠ y) :
    (nxt S).σ c (up S y) = up S (S.σ c y) :=
  (step S).choose_spec.choose_spec.2.1 c y h

theorem up_com {X : Sys C V} (S : Stage X) (c : C) (y : S.Y) : (nxt S).σ c (up S y) ≠ up S y :=
  (step S).choose_spec.choose_spec.2.2 c y

noncomputable def tower {X : Sys C V} (S : Stage X) (n : ℕ) : Stage X :=
  Nat.rec (motive := fun _ => Stage X) S (fun _ T => nxt T) n

/-- Sequences that are eventually stationary along the tower. -/
def Track {X : Sys C V} (S : Stage X) : Type :=
  {t : ∀ k, (tower S k).Y // ∃ n, ∀ k, n ≤ k → t (k + 1) = up (tower S k) (t k)}

theorem track_com {X : Sys C V} {S : Stage X} (t : Track S) : ∃ n, ∀ k, n ≤ k →
    t.1 (k + 1) = up (tower S k) (t.1 k) ∧ ∀ c, (tower S k).σ c (t.1 k) ≠ t.1 k := by
  obtain ⟨n, hn⟩ := t.2
  refine ⟨n + 1, fun k hk => ⟨hn k (by omega), fun c => ?_⟩⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have h1 := up_com (tower S m) c (t.1 m)
  rw [← hn m (by omega)] at h1
  exact h1

noncomputable def tact {X : Sys C V} {S : Stage X} (c : C) (t : Track S) : Track S :=
  ⟨fun k => (tower S k).σ c (t.1 k), by
    obtain ⟨n, hn⟩ := track_com t
    exact ⟨n, fun k hk => (congrArg ((tower S (k + 1)).σ c) (hn k hk).1).trans
      (up_ext (tower S k) c (t.1 k) ((hn k hk).2 c))⟩⟩

def trackSetoid {X : Sys C V} (S : Stage X) : Setoid (Track S) where
  r t t' := ∃ n, ∀ k, n ≤ k → t.1 k = t'.1 k
  iseqv := ⟨fun _ => ⟨0, fun _ _ => rfl⟩, fun ⟨n, h⟩ => ⟨n, fun k hk => (h k hk).symm⟩,
    fun ⟨n, h⟩ ⟨m, h'⟩ => ⟨max n m, fun k hk =>
      (h k (le_trans (le_max_left _ _) hk)).trans (h' k (le_trans (le_max_right _ _) hk))⟩⟩

noncomputable def lim {X : Sys C V} (S : Stage X) (c : C) :
    Quotient (trackSetoid S) → Quotient (trackSetoid S) :=
  Quotient.map (tact c) (fun _ _ ⟨n, hn⟩ => ⟨n, fun k hk => congrArg ((tower S k).σ c) (hn k hk)⟩)

theorem act_mk {X : Sys C V} {S : Stage X} (w : List C) (t : Track S) :
    act (lim S) w (Quotient.mk (trackSetoid S) t) = Quotient.mk (trackSetoid S) (act tact w t) := by
  induction w generalizing t with
  | nil => rfl
  | cons c w ih => exact ih (tact c t)

theorem act_val {X : Sys C V} {S : Stage X} (w : List C) (t : Track S) (k : ℕ) :
    (act tact w t).1 k = act (tower S k).σ w (t.1 k) := by
  induction w generalizing t with
  | nil => rfl
  | cons c w ih => exact ih (tact c t)

theorem walk_ev {X : Sys C V} {S : Stage X} (w : List C) (t : Track S) :
    ∃ N, ∀ k, N ≤ k → Walk (tower S k).σ (t.1 k) w := by
  induction w generalizing t with
  | nil => exact ⟨0, fun _ _ => trivial⟩
  | cons c w ih =>
    obtain ⟨n, hn⟩ := track_com t
    obtain ⟨N, hN⟩ := ih (tact c t)
    exact ⟨max n N, fun k hk => ⟨(hn k (le_trans (le_max_left _ _) hk)).2 c,
      hN k (le_trans (le_max_right _ _) hk)⟩⟩

theorem closed_ev {X : Sys C V} {S : Stage X} (w : List C) (p : V) (hw : Walk X.s p w)
    (hp : act X.s w p = p) (t : Track S) :
    ∃ N, ∀ k, N ≤ k → act (tower S k).σ w (t.1 k) = t.1 k := by
  obtain ⟨v, hv, H⟩ := exists_red w
  obtain ⟨N, hN⟩ := walk_ev w t
  refine ⟨N, fun k hk => ?_⟩
  have h1 := H V X.s X.inv p
  have h2 := H _ (tower S k).σ (tower S k).inv (t.1 k)
  rw [← h2.2]
  by_cases hn : v = []
  · subst hn
    rfl
  · have h3 := X.girth p v hn hv (h1.1 hw) (h1.2.trans hp)
    obtain ⟨φ, h4, h5⟩ := (tower S k).j p (t.1 k) v hv (h1.1 hw) (h2.1 (hN k hk)) (by omega)
    have h6 := (hom_walk X h5 v p (h1.1 hw)).2
    rw [h1.2, hp, h4] at h6
    exact h6

noncomputable def trk {X : Sys C V} {S : Stage X} (y : S.Y) (k : ℕ) : (tower S k).Y :=
  Nat.rec (motive := fun k => (tower S k).Y) y (fun k z => up (tower S k) z) k

noncomputable def toTrack {X : Sys C V} {S : Stage X} (y : S.Y) : Track S :=
  ⟨trk y, 0, fun _ _ => rfl⟩

theorem trk_inj {X : Sys C V} {S : Stage X} (k : ℕ) (y y' : S.Y) (h : trk y k = trk y' k) :
    y = y' := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih (up_inj (tower S k) h)

theorem trk_edge {X : Sys C V} {S : Stage X} (c : C) (y : S.Y) (h : S.σ c y ≠ y) (k : ℕ) :
    trk (S.σ c y) k = (tower S k).σ c (trk y k) ∧ (tower S k).σ c (trk y k) ≠ trk y k := by
  induction k with
  | zero => exact ⟨rfl, h⟩
  | succ k ih =>
    exact ⟨(congrArg (up (tower S k)) ih.1).trans (up_ext (tower S k) c (trk y k) ih.2).symm,
      up_com (tower S k) c (trk y k)⟩

def start (X : Sys C V) : Stage X where
  Y := V
  σ := X.s
  inv := X.inv
  j := by
    intro p y w hr hp hy hl
    have h1 : p = y := X.pieces p y w hr hp hy (by omega)
    subst h1
    exact ⟨id, rfl, fun c q hq => ⟨rfl, hq⟩⟩

theorem sys_main (X : Sys C V) : ∃ (Ω : Type) (τ : C → Ω → Ω), (∀ c y, τ c (τ c y) = y) ∧
    (∀ p w, Walk X.s p w → act X.s w p = p → ∀ y, act τ w y = y) ∧
    ∃ ι : V → Ω, Function.Injective ι ∧ ∀ c p, X.s c p ≠ p → ι (X.s c p) = τ c (ι p) := by
  refine ⟨Quotient (trackSetoid (start X)), lim (start X), ?_, ?_,
    fun p => Quotient.mk _ (toTrack (S := start X) p), ?_, ?_⟩
  · intro c y
    induction y using Quotient.inductionOn with
    | h t => exact Quotient.sound ⟨0, fun k _ => (tower (start X) k).inv c (t.1 k)⟩
  · intro p w hw hp y
    induction y using Quotient.inductionOn with
    | h t =>
      obtain ⟨N, hN⟩ := closed_ev w p hw hp t
      exact (act_mk w t).trans (Quotient.sound ⟨N, fun k hk => (act_val w t k).trans (hN k hk)⟩)
  · intro p q h
    obtain ⟨n, hn⟩ := Quotient.exact h
    exact trk_inj (S := start X) n p q (hn n le_rfl)
  · intro c p hc
    exact Quotient.sound ⟨0, fun k _ => (trk_edge (S := start X) c p hc k).1⟩

def famS (X : Family C) (c : C) (p : Σ j, X.V j) : Σ j, X.V j := ⟨p.1, X.σ p.1 c p.2⟩

theorem famS_ne (X : Family C) (c : C) (j : ℕ) (x : X.V j) :
    famS X c ⟨j, x⟩ ≠ ⟨j, x⟩ ↔ X.σ j c x ≠ x :=
  not_congr (sigma_mk_injective (i := j)).eq_iff

theorem famS_walk (X : Family C) (j : ℕ) (w : List C) (x : X.V j) :
    Walk (famS X) ⟨j, x⟩ w ↔ Walk (X.σ j) x w := by
  induction w generalizing x with
  | nil => exact Iff.rfl
  | cons c w ih => exact and_congr (famS_ne X c j x) (ih (X.σ j c x))

theorem famS_act (X : Family C) (j : ℕ) (w : List C) (x : X.V j) :
    act (famS X) w ⟨j, x⟩ = ⟨j, act (X.σ j) w x⟩ := by
  induction w generalizing x with
  | nil => rfl
  | cons c w ih => exact ih (X.σ j c x)

def famSys (X : Family C) : Sys C (Σ j, X.V j) where
  s := famS X
  G p := X.g p.1
  inv := by
    rintro c ⟨j, x⟩
    exact congrArg (Sigma.mk j) (X.inv j c x)
  Gs _ _ := rfl
  large p := (X.g_large p.1).2
  girth := by
    rintro ⟨j, x⟩ w hn hr hw ha
    rw [famS_act] at ha
    exact X.girth j x w hn hr ((famS_walk X j w x).1 hw) (sigma_mk_injective ha)
  pieces := by
    rintro ⟨j, x⟩ ⟨k, y⟩ w hr hp hq hl
    exact X.pieces j k x y w hr ((famS_walk X j w x).1 hp) ((famS_walk X k w y).1 hq) hl

end Limit

theorem small_cancellation {C : Type} [Finite C] (X : Family C) :
    ∃ (Ω : Type) (τ : C → Ω → Ω), (∀ c y, τ c (τ c y) = y) ∧
      (∀ j x w, Walk (X.σ j) x w → act (X.σ j) w x = x → ∀ y, act τ w y = y) ∧
      ∀ j, ∃ ι : X.V j → Ω, Function.Injective ι ∧
        ∀ c x, X.σ j c x ≠ x → ι (X.σ j c x) = τ c (ι x) := by
  obtain ⟨Ω, τ, h1, h2, ι, h3, h4⟩ := sys_main (famSys X)
  refine ⟨Ω, τ, h1, ?_, fun j => ⟨fun x => ι ⟨j, x⟩, ?_, ?_⟩⟩
  · intro j x w hw ha
    exact h2 ⟨j, x⟩ w ((famS_walk X j w x).2 hw) ((famS_act X j w x).trans (congrArg _ ha))
  · exact h3.comp sigma_mk_injective
  · intro c x hx
    exact h4 c ⟨j, x⟩ ((famS_ne X c j x).2 hx)

end Extension

/-! ## Construction of the group and the finite graphs

Paths from a chosen basepoint define permutations in the limit action.
Closed walks act trivially, making the choice of path immaterial. For the
input graphs we maximize the edge count under the girth constraint and
choose a component with large average degree. Two extra labels distinguish
walks within one graph and between different graphs, respectively. -/

namespace Construction

theorem act_append {C V : Type*} (σ : C → V → V) (u v : List C) (x : V) :
    act σ (u ++ v) x = act σ v (act σ u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons c u ih => exact ih (σ c x)

theorem walk_append {C V : Type*} (σ : C → V → V) (u v : List C) (x : V) :
    Walk σ x (u ++ v) ↔ Walk σ x u ∧ Walk σ (act σ u x) v := by
  induction u generalizing x with
  | nil => simp [Walk, act]
  | cons c u ih => simp [Walk, act, ih, and_assoc]

theorem act_reverse {C V : Type*} {σ : C → V → V} (h : ∀ c x, σ c (σ c x) = x) (w : List C) (x : V) :
    act σ w.reverse (act σ w x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons c w ih =>
    rw [List.reverse_cons, act_append]
    change σ c (act σ w.reverse (act σ w (σ c x))) = x
    rw [ih]; exact h c x

theorem act_reverse' {C V : Type*} {σ : C → V → V} (h : ∀ c x, σ c (σ c x) = x) (w : List C) (x : V) :
    act σ w (act σ w.reverse x) = x := by
  have := act_reverse h w.reverse x
  rwa [List.reverse_reverse] at this

theorem walk_reverse {C V : Type*} {σ : C → V → V} (h : ∀ c x, σ c (σ c x) = x) (w : List C) (x : V)
    (hw : Walk σ x w) : Walk σ (act σ w x) w.reverse := by
  induction w generalizing x with
  | nil => trivial
  | cons c w ih =>
    obtain ⟨h1, h2⟩ := hw
    rw [List.reverse_cons, walk_append]
    refine ⟨ih _ h2, ?_, trivial⟩
    change σ c (act σ w.reverse (act σ w (σ c x))) ≠ act σ w.reverse (act σ w (σ c x))
    rw [act_reverse h, h]; exact h1.symm

theorem red_tail {C : Type*} {a : C} {w : List C} (h : Red (a :: w)) : Red w := by
  cases w with
  | nil => trivial
  | cons b w => exact h.2

theorem red_right {C : Type*} (u v : List C) (h : Red (u ++ v)) : Red v := by
  induction u with
  | nil => exact h
  | cons a u ih => exact ih (red_tail h)

theorem red_left {C : Type*} : ∀ (u v : List C), Red (u ++ v) → Red u
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | _ :: b :: u, v, h => ⟨h.1, red_left (b :: u) v h.2⟩

theorem red_take {C : Type*} (w : List C) (n : ℕ) (h : Red w) : Red (w.take n) :=
  red_left _ (w.drop n) (by rwa [List.take_append_drop])

theorem walk_take {C V : Type*} (σ : C → V → V) (w : List C) (n : ℕ) (x : V) (h : Walk σ x w) :
    Walk σ x (w.take n) :=
  ((walk_append σ (w.take n) (w.drop n) x).1 (by rwa [List.take_append_drop])).1

theorem exists_monster {C : Type} [Finite C] (X : Family C) :
    ∃ (Γ : Type) (_ : Group Γ), Nonempty (Monster C Γ X) := by
  obtain ⟨Ω, τ, hτ, hcl, hι⟩ := Extension.small_cancellation X
  choose ι hinj hedge using hι
  let o : ∀ j, X.V j := fun j => (X.ne j).some
  have hc := fun j x => X.conn j (o j) x
  choose w hw hwx using hc
  let P : List C → Equiv.Perm Ω := fun w =>
    ⟨act τ w, act τ w.reverse, act_reverse hτ w, act_reverse' hτ w⟩
  have key : ∀ j x u v, Walk (X.σ j) x u → Walk (X.σ j) x v → act (X.σ j) u x = act (X.σ j) v x →
      ∀ y, act τ u y = act τ v y := by
    intro j x u v hu hv huv y
    have h1 : Walk (X.σ j) x (u ++ v.reverse) :=
      (walk_append _ _ _ _).2 ⟨hu, by rw [huv]; exact walk_reverse (X.inv j) v x hv⟩
    have h2 : act (X.σ j) (u ++ v.reverse) x = x := by
      rw [act_append, huv, act_reverse (X.inv j)]
    have h3 := hcl j x _ h1 h2 y
    rw [act_append] at h3
    rw [← act_reverse' hτ v (act τ u y), h3]
  have hιw : ∀ j w x, Walk (X.σ j) x w → act τ w (ι j x) = ι j (act (X.σ j) w x) := by
    intro j w
    induction w with
    | nil => intro x _; rfl
    | cons c w ih =>
      intro x h
      change act τ w (τ c (ι j x)) = ι j (act _ w (X.σ j c x))
      rw [← hedge j c x h.1]; exact ih _ h.2
  refine ⟨Equiv.Perm Ω, inferInstance, ⟨{
    s := fun c => ⟨τ c, τ c, hτ c, hτ c⟩
    s_sq := fun c => Equiv.ext (hτ c)
    f := fun j x => P (w j x)
    f_inj := ?_
    f_edge := ?_ }⟩⟩
  · intro j x x' h
    have h1 : act τ (w j x) (ι j (o j)) = act τ (w j x') (ι j (o j)) :=
      congrArg (fun p : Equiv.Perm Ω => p (ι j (o j))) h
    rw [hιw _ _ _ (hw j x), hιw _ _ _ (hw j x'), hwx, hwx] at h1
    exact hinj j h1
  · intro j c x hx
    apply Equiv.ext; intro y
    change act τ (w j (X.σ j c x)) y = τ c (act τ (w j x) y)
    have := key j (o j) (w j (X.σ j c x)) (w j x ++ [c]) (hw _ _)
      ((walk_append _ _ _ _).2 ⟨hw _ _, by rw [hwx]; exact ⟨hx, trivial⟩⟩)
      (by rw [act_append, hwx, hwx]; rfl) y
    rw [this, act_append]; rfl

theorem rosenfeld {E C ι : Type} [Fintype E] [Fintype C] [Fintype ι]
    [DecidableEq E] (P : ι → Finset E) (bad : ι → (E → C) → Prop) (β : ℝ) (hβ : 0 < β)
    (hne : ∀ i, (P i).Nonempty)
    (hloc : ∀ i c c', (∀ e ∈ P i, c e = c' e) → bad i c → bad i c')
    (hdet : ∀ i c c', bad i c → bad i c' → ∀ e ∈ P i, c e = c' e)
    (hsum : ∀ e, ∑ i with e ∈ P i, (β ^ ((P i).card - 1))⁻¹ ≤ Fintype.card C - β) (c0 : C) :
    ∃ c, ∀ i, ¬ bad i c := by
  classical
  let A : Finset E → Finset (E → C) := fun S => Finset.univ.filter fun c =>
    (∀ e, e ∉ S → c e = c0) ∧ ∀ i, P i ⊆ S → ¬ bad i c
  have memA : ∀ S c, c ∈ A S ↔ (∀ e, e ∉ S → c e = c0) ∧ ∀ i, P i ⊆ S → ¬ bad i c := by
    intro S c; simp [A]
  have claim : ∀ m, ∀ S e, S.card = m → e ∉ S → β * (A S).card ≤ (A (insert e S)).card := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m IH =>
    intro S e hS he
    have grow : ∀ T S0 : Finset E, Disjoint S0 T → S0 ∪ T ⊆ S →
        β ^ T.card * (A S0).card ≤ (A (S0 ∪ T)).card := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro S0 _ _; simp
      | insert a T ha ih =>
        intro S0 hd hsub
        rw [Finset.disjoint_insert_right] at hd
        have hsub' : S0 ∪ T ⊆ S :=
          (Finset.union_subset_union_right (Finset.subset_insert _ _)).trans hsub
        have h1 := ih S0 hd.2 hsub'
        have ha' : a ∉ S0 ∪ T := by simp [hd.1, ha]
        have hlt : (S0 ∪ T).card < m := by
          rw [← hS]; apply Finset.card_lt_card
          exact ⟨hsub', fun h => ha' (h (hsub (by simp)))⟩
        have h2 := IH _ hlt _ a rfl ha'
        rw [Finset.card_insert_of_notMem ha, pow_succ, Finset.union_insert]
        calc β ^ T.card * β * (A S0).card = β * (β ^ T.card * (A S0).card) := by ring
          _ ≤ β * (A (S0 ∪ T)).card := by gcongr
          _ ≤ _ := h2
    let X : Finset (E → C) := Finset.univ.filter fun c =>
      (∀ a, a ∉ insert e S → c a = c0) ∧ ∀ i, P i ⊆ S → ¬ bad i c
    have memX : ∀ c, c ∈ X ↔ (∀ a, a ∉ insert e S → c a = c0) ∧ ∀ i, P i ⊆ S → ¬ bad i c := by
      intro c; simp [X]
    have hX : (A S).card * Fintype.card C ≤ X.card := by
      rw [← Finset.card_univ, ← Finset.card_product]
      apply Finset.card_le_card_of_injOn (fun p => Function.update p.1 e p.2)
      · rintro ⟨c, b⟩ hc
        have hc1 := (memA _ _).1 (Finset.mem_product.1 (Finset.mem_coe.1 hc)).1
        apply Finset.mem_coe.2
        rw [memX]
        refine ⟨fun a ha => ?_, fun i hi hb => hc1.2 i hi (hloc i _ _ (fun a ha => ?_) hb)⟩
        · rw [Finset.mem_insert, not_or] at ha
          change Function.update c e b a = c0
          rw [Function.update_of_ne ha.1]; exact hc1.1 a ha.2
        · have : a ≠ e := fun h => he (h ▸ hi ha)
          exact Function.update_of_ne this _ _
      · rintro ⟨c, b⟩ hc ⟨c', b'⟩ hc' h
        have hc1 := ((memA _ _).1 (Finset.mem_product.1 (Finset.mem_coe.1 hc)).1).1 e he
        have hc2 := ((memA _ _).1 (Finset.mem_product.1 (Finset.mem_coe.1 hc')).1).1 e he
        have h' : Function.update c e b = Function.update c' e b' := h
        have hb : b = b' := by simpa using congrFun h' e
        have hcc : c = c' := by
          funext a
          by_cases ha : a = e
          · rw [ha]; exact hc1.trans hc2.symm
          · simpa [Function.update_of_ne ha] using congrFun h' a
        rw [hb, hcc]
    let B : ι → Finset (E → C) := fun i => X.filter fun c => P i ⊆ insert e S ∧ bad i c
    have cover : X ⊆ A (insert e S) ∪ (Finset.univ.filter (fun i => e ∈ P i)).biUnion B := by
      intro c hc
      have hc' := (memX c).1 hc
      rw [Finset.mem_union]
      by_cases h : ∃ i, P i ⊆ insert e S ∧ bad i c
      · right
        obtain ⟨i, hi, hb⟩ := h
        have hei : e ∈ P i := by
          by_contra hn
          exact hc'.2 i (fun a ha => (Finset.mem_insert.1 (hi ha)).resolve_left
            (fun h => hn (h ▸ ha))) hb
        exact Finset.mem_biUnion.2 ⟨i, by simpa using hei, Finset.mem_filter.2 ⟨hc, hi, hb⟩⟩
      · left
        push Not at h
        exact (memA _ _).2 ⟨hc'.1, h⟩
    have hB : ∀ i, e ∈ P i → ((B i).card : ℝ) ≤ (β ^ ((P i).card - 1))⁻¹ * (A S).card := by
      intro i hei
      by_cases hi : P i ⊆ insert e S
      · have h1 : (B i).card ≤ (A (S \ P i)).card := by
          apply Finset.card_le_card_of_injOn (fun c a => if a ∈ S \ P i then c a else c0)
          · intro c hc
            have hc' := (memX c).1 (Finset.mem_filter.1 (Finset.mem_coe.1 hc)).1
            apply Finset.mem_coe.2
            refine (memA _ _).2 ⟨fun a ha => if_neg ha, fun i' hi' hb => ?_⟩
            exact hc'.2 i' (hi'.trans Finset.sdiff_subset)
              (hloc i' _ _ (fun a ha => if_pos (hi' ha)) hb)
          · intro c hc c' hc' h
            have h1 := Finset.mem_filter.1 (Finset.mem_coe.1 hc)
            have h2 := Finset.mem_filter.1 (Finset.mem_coe.1 hc')
            funext a
            by_cases ha : a ∈ P i
            · exact hdet i _ _ h1.2.2 h2.2.2 a ha
            · by_cases haS : a ∈ S
              · have := congrFun h a
                simpa [haS, ha] using this
              · have : a ∉ insert e S := by
                  rw [Finset.mem_insert, not_or]
                  exact ⟨fun h => ha (h ▸ hei), haS⟩
                rw [((memX c).1 h1.1).1 a this, ((memX c').1 h2.1).1 a this]
        have hU : S \ P i ∪ (P i).erase e = S := by
          ext a
          simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase]
          constructor
          · rintro (h | h)
            · exact h.1
            · exact (Finset.mem_insert.1 (hi h.2)).resolve_left h.1
          · intro h
            by_cases ha : a ∈ P i
            · exact Or.inr ⟨fun h' => he (h' ▸ h), ha⟩
            · exact Or.inl ⟨h, ha⟩
        have h2 := grow ((P i).erase e) (S \ P i)
          (Finset.disjoint_left.2 fun a h h' => (Finset.mem_sdiff.1 h).2 (Finset.mem_of_mem_erase h'))
          hU.subset
        rw [hU, Finset.card_erase_of_mem hei] at h2
        have hp : 0 < β ^ ((P i).card - 1) := by positivity
        rw [inv_mul_eq_div, le_div_iff₀ hp]
        have h3 : ((B i).card : ℝ) ≤ (A (S \ P i)).card := by exact_mod_cast h1
        calc ((B i).card : ℝ) * β ^ ((P i).card - 1)
            ≤ (A (S \ P i)).card * β ^ ((P i).card - 1) := by gcongr
          _ = β ^ ((P i).card - 1) * (A (S \ P i)).card := mul_comm _ _
          _ ≤ _ := h2
      · have : B i = ∅ := by
          apply Finset.filter_eq_empty_iff.2
          intro c _ h; exact hi h.1
        rw [this]; simp only [Finset.card_empty, Nat.cast_zero]; positivity
    have h1 : ((A S).card : ℝ) * Fintype.card C ≤
        (A (insert e S)).card + ∑ i with e ∈ P i, ((B i).card : ℝ) := by
      have := hX.trans ((Finset.card_le_card cover).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)))
      exact_mod_cast this
    have h2 : ∑ i with e ∈ P i, ((B i).card : ℝ) ≤ (Fintype.card C - β) * (A S).card := by
      calc ∑ i with e ∈ P i, ((B i).card : ℝ)
          ≤ ∑ i with e ∈ P i, (β ^ ((P i).card - 1))⁻¹ * (A S).card :=
            Finset.sum_le_sum fun i hi => hB i (Finset.mem_filter.1 hi).2
        _ = (∑ i with e ∈ P i, (β ^ ((P i).card - 1))⁻¹) * (A S).card := by rw [Finset.sum_mul]
        _ ≤ _ := by gcongr; exact hsum e
    nlinarith
  have all : ∀ S, 0 < (A S).card := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine Finset.card_pos.2 ⟨fun _ => c0, (memA _ _).2 ⟨fun _ _ => rfl, fun i hi _ => ?_⟩⟩
      obtain ⟨a, ha⟩ := hne i
      exact absurd (hi ha) (Finset.notMem_empty a)
    | insert a S ha ih =>
      have h1 := claim _ S a rfl ha
      have h2 : (0 : ℝ) < (A S).card := by exact_mod_cast ih
      have h3 : (0 : ℝ) < (A (insert a S)).card := lt_of_lt_of_le (by positivity) h1
      exact_mod_cast h3
  obtain ⟨c, hc⟩ := Finset.card_pos.1 (all Finset.univ)
  exact ⟨c, fun i => ((memA _ _).1 hc).2 i (Finset.subset_univ _)⟩

theorem agree_count {E : Type} [Fintype E] [DecidableEq E] (q ℓ m : ℕ) (hq : 0 < q) (e e' : Fin ℓ → E)
    (he : Function.Injective e) (he' : Function.Injective e')
    (hm : 2 * m ≤ (Finset.univ.filter fun i => e i ≠ e' i).card) :
    (Finset.univ.filter fun L : E → Fin q => ∀ i, L (e i) = L (e' i)).card * q ^ m
      ≤ q ^ (Fintype.card E) := by
  classical
  let r := Fintype.equivFin E
  let top : Fin ℓ → E := fun i => if r (e i) < r (e' i) then e' i else e i
  let D := (Finset.univ.filter fun i => e i ≠ e' i).image top
  have hD : m ≤ D.card := by
    have := Finset.card_le_mul_card_image (f := top)
      (Finset.univ.filter fun i => e i ≠ e' i) 2 (by
        intro d _
        calc _ ≤ ((Finset.univ.filter fun i => e i = d) ∪
              (Finset.univ.filter fun i => e' i = d)).card := by
              apply Finset.card_le_card
              intro i hi
              have h := (Finset.mem_filter.1 hi).2
              simp only [top] at h
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              split_ifs at h
              · exact Or.inr h
              · exact Or.inl h
          _ ≤ 1 + 1 := (Finset.card_union_le _ _).trans (add_le_add
              (Finset.card_le_one.2 fun a ha b hb =>
                he ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm))
              (Finset.card_le_one.2 fun a ha b hb =>
                he' ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm))))
    change _ ≤ 2 * D.card at this
    omega
  have inj : (Finset.univ.filter fun L : E → Fin q => ∀ i, L (e i) = L (e' i)).card ≤
      Fintype.card ({a // a ∉ D} → Fin q) := by
    rw [← Finset.card_univ]
    apply Finset.card_le_card_of_injOn (fun (L : E → Fin q) (a : {a // a ∉ D}) => L a.1)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    intro L hL L' hL' h
    have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hL)).2
    have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hL')).2
    have main : ∀ n : ℕ, ∀ a, (r a).val = n → L a = L' a := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n IH =>
      intro a ha
      by_cases hD' : a ∈ D
      · obtain ⟨i, hi, hia⟩ := Finset.mem_image.1 hD'
        have hne := (Finset.mem_filter.1 hi).2
        simp only [top] at hia
        split_ifs at hia with hlt
        · rw [← hia, ← h1 i, ← h2 i]
          exact IH (r (e i)).val (by rw [← ha, ← hia]; exact hlt) _ rfl
        · rw [← hia, h1 i, h2 i]
          have h3 : r (e' i) < r (e i) :=
            lt_of_le_of_ne (not_lt.1 hlt) (fun h => hne (r.injective h).symm)
          exact IH (r (e' i)).val (by rw [← ha, ← hia]; exact h3) _ rfl
      · exact congrFun h ⟨a, hD'⟩
    funext a; exact main _ a rfl
  have hc : Fintype.card ({a // a ∉ D} → Fin q) = q ^ (Fintype.card E - D.card) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl (fun a => a ∈ D),
      Fintype.card_subtype, Finset.filter_mem_eq_of_subset (Finset.subset_univ D)]
  rw [hc] at inj
  have hDE : D.card ≤ Fintype.card E := Finset.card_le_univ D
  calc _ ≤ q ^ (Fintype.card E - D.card) * q ^ D.card :=
        Nat.mul_le_mul inj (Nat.pow_le_pow_right hq hD)
    _ = q ^ Fintype.card E := by rw [← pow_add, Nat.sub_add_cancel hDE]

def path {C V : Type*} (σ : C → V → V) (x : V) (w : List C) (i : ℕ) : V := act σ (w.take i) x

def edge {C V : Type*} (σ : C → V → V) (x : V) (w : List C) (i : ℕ) : Sym2 V :=
  s(path σ x w i, path σ x w (i + 1))

/-- No short reduced closed walks. -/
def Girth {C V : Type*} (σ : C → V → V) (g : ℕ) : Prop :=
  ∀ x (w : List C), w ≠ [] → Red w → Walk σ x w → act σ w x = x → g ≤ w.length

theorem path_inj {C V : Type*} {σ : C → V → V} {g : ℕ} (hg : Girth σ g) {x : V} {w : List C}
    (hr : Red w) (hw : Walk σ x w) (hl : w.length < g) {i j : ℕ} (hi : i ≤ w.length)
    (hj : j ≤ w.length) (h : path σ x w i = path σ x w j) : i = j := by
  wlog hij : i < j generalizing i j
  · rcases lt_trichotomy i j with h1 | h1 | h1
    · exact absurd h1 hij
    · exact h1
    · exact (@this j i hj hi h.symm h1).symm
  exfalso
  have hs : w.take i ++ (w.take j).drop i = w.take j := by
    have := List.take_append_drop i (w.take j)
    simpa only [List.take_take, min_eq_left hij.le, min_eq_right hij.le] using this
  have hr' : Red ((w.take j).drop i) := red_right (w.take i) _ (by rw [hs]; exact red_take _ _ hr)
  have hw' := (walk_append σ (w.take i) ((w.take j).drop i) x).1 (by rw [hs]; exact walk_take _ _ _ _ hw)
  have hl' : ((w.take j).drop i).length = j - i := by
    rw [List.length_drop, List.length_take, min_eq_left hj]
  have h2 := hg _ _ (by intro h0; rw [h0] at hl'; simp at hl'; omega) hr' hw'.2
    (by rw [← act_append, hs]; exact h.symm)
  omega

theorem edge_inj {C V : Type*} {σ : C → V → V} {g : ℕ} (hg : Girth σ g) {x : V} {w : List C}
    (hr : Red w) (hw : Walk σ x w) (hl : w.length < g) {i j : ℕ} (hi : i < w.length)
    (hj : j < w.length) (h : edge σ x w i = edge σ x w j) : i = j := by
  rcases Sym2.eq_iff.1 h with h | h
  · exact path_inj hg hr hw hl hi.le hj.le h.1
  · have h1 := path_inj hg hr hw hl hi.le hj h.1
    have h2 := path_inj hg hr hw hl hi hj.le h.2
    omega

theorem path_ne {C V : Type*} {σ : C → V → V} (h : ∀ c x, σ c (σ c x) = x) {x y : V} (hxy : x ≠ y)
    (w : List C) (i : ℕ) : path σ x w i ≠ path σ y w i := by
  intro h1
  apply hxy
  rw [← act_reverse h (w.take i) x, ← act_reverse h (w.take i) y]
  exact congrArg (act σ (w.take i).reverse) h1

theorem edge_diff {C V : Type*} [DecidableEq V] {σ : C → V → V} (h : ∀ c x, σ c (σ c x) = x) {g : ℕ}
    (hg : Girth σ g) {x y : V} (hxy : x ≠ y) {w : List C}
    (hr : Red w) (hwy : Walk σ y w) (hl : w.length < g) {m : ℕ} (hm : 4 * m ≤ w.length) :
    2 * m ≤ (Finset.univ.filter fun i : Fin w.length => edge σ x w i ≠ edge σ y w i).card := by
  have key : ∀ i, i + 1 < w.length → edge σ x w i = edge σ y w i →
      edge σ x w (i + 1) ≠ edge σ y w (i + 1) := by
    intro i hi h1 h2
    rcases Sym2.eq_iff.1 h1 with h1 | h1
    · exact path_ne h hxy w i h1.1
    rcases Sym2.eq_iff.1 h2 with h2 | h2
    · exact path_ne h hxy w (i + 1) h2.1
    have := path_inj hg hr hwy hl (i := i) (j := i + 1 + 1)
      (by omega) hi (h1.2.symm.trans h2.1)
    omega
  have hlt : ∀ t : Fin (2 * m), 2 * t.1 + 1 < w.length := fun t => by have := t.2; omega
  let f : Fin (2 * m) → Fin w.length := fun t =>
    if edge σ x w (2 * t.1) = edge σ y w (2 * t.1) then ⟨2 * t.1 + 1, hlt t⟩
    else ⟨2 * t.1, by have := hlt t; omega⟩
  have hf : ∀ t, (f t).1 / 2 = t.1 := by
    intro t; simp only [f]; split_ifs
    · change (2 * t.1 + 1) / 2 = t.1; omega
    · change (2 * t.1) / 2 = t.1; omega
  calc 2 * m = (Finset.univ : Finset (Fin (2 * m))).card := by simp
    _ ≤ _ := by
      apply Finset.card_le_card_of_injOn f
      · intro t _
        apply Finset.mem_coe.2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        by_cases h0 : edge σ x w (2 * t.1) = edge σ y w (2 * t.1)
        · have : f t = ⟨2 * t.1 + 1, hlt t⟩ := if_pos h0
          rw [this]; exact key _ (hlt t) h0
        · have : f t = ⟨2 * t.1, by have := hlt t; omega⟩ := if_neg h0
          rw [this]; exact h0
      · intro t _ t' _ h
        apply Fin.ext
        rw [← hf t, ← hf t', h]

/-- Labels on edges such that equal colour words of length `ℓ` from different points differ in labels. -/
theorem selfw (K : ℕ) : ∃ q, 0 < q ∧ ∀ ℓ, 10 ≤ ℓ → ∀ (V : Type) [Fintype V] (σ : Fin 100 → V → V),
    (∀ c x, σ c (σ c x) = x) → Girth σ (100 * ℓ) → Fintype.card V ≤ K ^ ℓ →
    ∃ L : Sym2 V → Fin q, ∀ x y w, x ≠ y → Red w → Walk σ x w → Walk σ y w → w.length = ℓ →
      ∃ i, i < ℓ ∧ L (edge σ x w i) ≠ L (edge σ y w i) := by
  classical
  let Q := K * K * 100 + 1
  have hQ : 0 < Q := Nat.succ_pos _
  refine ⟨Q ^ 8, by positivity, fun ℓ hℓ V _ σ hinv hg hV => ?_⟩
  by_contra hcon
  push Not at hcon
  let I := {p : V × V × List.Vector (Fin 100) ℓ // p.1 ≠ p.2.1 ∧ Red p.2.2.1 ∧ Walk σ p.1 p.2.2.1 ∧
    Walk σ p.2.1 p.2.2.1}
  let S : I → Finset (Sym2 V → Fin (Q ^ 8)) := fun p => Finset.univ.filter fun L =>
    ∀ i : Fin ℓ, L (edge σ p.1.1 p.1.2.2.1 i) = L (edge σ p.1.2.1 p.1.2.2.1 i)
  have hS : ∀ p, (S p).card * (Q ^ 8) ^ (ℓ / 4) ≤ (Q ^ 8) ^ Fintype.card (Sym2 V) := by
    rintro ⟨⟨x, y, w, hw⟩, hxy, hr, hwx, hwy⟩
    subst ℓ
    have hl : w.length < 100 * w.length := by omega
    exact agree_count (Q ^ 8) w.length (w.length / 4) (by positivity)
      (fun i => edge σ x w i) (fun i => edge σ y w i)
      (fun i j h => Fin.ext (edge_inj hg hr hwx hl i.2 j.2 h))
      (fun i j h => Fin.ext (edge_inj hg hr hwy hl i.2 j.2 h))
      (edge_diff hinv hg hxy hr hwy hl (Nat.mul_div_le _ _))
  have cover : (Finset.univ : Finset (Sym2 V → Fin (Q ^ 8))) ⊆ Finset.univ.biUnion S := by
    intro L _
    obtain ⟨x, y, w, hxy, hr, hwx, hwy, hw, h⟩ := hcon L
    exact Finset.mem_biUnion.2 ⟨⟨⟨x, y, w, hw⟩, hxy, hr, hwx, hwy⟩, Finset.mem_univ _,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i => h i.1 i.2⟩⟩
  have h1 : (Q ^ 8) ^ Fintype.card (Sym2 V) ≤ ∑ p, (S p).card := by
    have := (Finset.card_le_card cover).trans Finset.card_biUnion_le
    rwa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at this
  have hI : Fintype.card I ≤ (K * K * 100) ^ ℓ := by
    calc Fintype.card I ≤ Fintype.card (V × V × List.Vector (Fin 100) ℓ) := Fintype.card_subtype_le _
      _ = Fintype.card V * (Fintype.card V * 100 ^ ℓ) := by
          rw [Fintype.card_prod, Fintype.card_prod, card_vector, Fintype.card_fin]
      _ ≤ K ^ ℓ * (K ^ ℓ * 100 ^ ℓ) := by gcongr
      _ = (K * K * 100) ^ ℓ := by rw [mul_pow, mul_pow]; ring
  have h2 : (Q ^ 8) ^ Fintype.card (Sym2 V) * (Q ^ 8) ^ (ℓ / 4) ≤
      (K * K * 100) ^ ℓ * (Q ^ 8) ^ Fintype.card (Sym2 V) := by
    calc _ ≤ (∑ p, (S p).card) * (Q ^ 8) ^ (ℓ / 4) := Nat.mul_le_mul_right _ h1
      _ = ∑ p, (S p).card * (Q ^ 8) ^ (ℓ / 4) := Finset.sum_mul _ _ _
      _ ≤ ∑ _p : I, (Q ^ 8) ^ Fintype.card (Sym2 V) := Finset.sum_le_sum fun p _ => hS p
      _ = Fintype.card I * (Q ^ 8) ^ Fintype.card (Sym2 V) := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]
      _ ≤ _ := Nat.mul_le_mul_right _ hI
  have h3 : (K * K * 100) ^ ℓ < (Q ^ 8) ^ (ℓ / 4) := by
    calc (K * K * 100) ^ ℓ < Q ^ ℓ := Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega)
      _ ≤ Q ^ (8 * (ℓ / 4)) := Nat.pow_le_pow_right (by positivity) (by omega)
      _ = _ := by rw [pow_mul]
  have h4 : 0 < (Q ^ 8) ^ Fintype.card (Sym2 V) := by positivity
  rw [mul_comm] at h2
  exact absurd (Nat.le_of_mul_le_mul_right h2 h4) (not_le.2 h3)

/-- Number of genuine edges at a point. -/
noncomputable def deg {V : Type} (σ : Fin 100 → V → V) (x : V) : ℕ := Set.ncard {c | σ c x ≠ x}

theorem ext_split {V : Type} {σ σ' : Fin 100 → V → V} {c : Fin 100} {x y : V}
    (hx : σ' c x = y) (hy : σ' c y = x)
    (ho : ∀ a z, (a ≠ c ∨ (z ≠ x ∧ z ≠ y)) → σ' a z = σ a z) :
    ∀ (w : List (Fin 100)) (z : V), Walk σ' z w → (Walk σ z w ∧ act σ' w z = act σ w z) ∨
      ∃ u v p p', w = u ++ c :: v ∧ Walk σ z u ∧ act σ u z = p ∧
        (p = x ∧ p' = y ∨ p = y ∧ p' = x) ∧ Walk σ' p' v ∧ act σ' w z = act σ' v p' := by
  intro w
  induction w with
  | nil => intro z _; exact Or.inl ⟨trivial, rfl⟩
  | cons a w ih =>
    intro z hw
    obtain ⟨h1, h2⟩ := hw
    by_cases h : a ≠ c ∨ (z ≠ x ∧ z ≠ y)
    · have e := ho a z h
      rw [e] at h1 h2
      rcases ih _ h2 with ⟨h3, h4⟩ | ⟨u, v, p, p', h3, h4, h5, h6, h7, h8⟩
      · left
        refine ⟨⟨h1, h3⟩, ?_⟩
        change act σ' w (σ' a z) = act σ w (σ a z)
        rw [e, h4]
      · right
        refine ⟨a :: u, v, p, p', by simp only [h3, List.cons_append], ⟨h1, h4⟩, h5, h6, h7, ?_⟩
        change act σ' w (σ' a z) = _
        rw [e, h8]
    · right
      have hac : a = c := by
        by_contra h'; exact h (Or.inl h')
      have hz : z = x ∨ z = y := by
        by_contra h'
        rw [not_or] at h'
        exact h (Or.inr h')
      rcases hz with hz | hz
      · refine ⟨[], w, x, y, by simp only [hac, List.nil_append], trivial, hz, Or.inl ⟨rfl, rfl⟩, ?_, ?_⟩
        · rwa [hac, hz, hx] at h2
        · change act σ' w (σ' a z) = _
          rw [hac, hz, hx]
      · refine ⟨[], w, y, x, by simp only [hac, List.nil_append], trivial, hz, Or.inr ⟨rfl, rfl⟩, ?_, ?_⟩
        · rwa [hac, hz, hy] at h2
        · change act σ' w (σ' a z) = _
          rw [hac, hz, hy]

theorem ext_girth {V : Type} {σ σ' : Fin 100 → V → V} {c : Fin 100} {x y : V} {g : ℕ}
    (hx : σ' c x = y) (hy : σ' c y = x)
    (ho : ∀ a z, (a ≠ c ∨ (z ≠ x ∧ z ≠ y)) → σ' a z = σ a z)
    (hinv : ∀ c z, σ c (σ c z) = z) (hg : Girth σ g)
    (hfar : ∀ u : List (Fin 100), u.length < g → act σ u x ≠ y) : Girth σ' g := by
  have hfar' : ∀ u : List (Fin 100), u.length < g → act σ u y ≠ x := by
    intro u hu h
    refine hfar u.reverse (by simpa using hu) ?_
    rw [← h]; exact act_reverse hinv u y
  have far : ∀ p p' (u : List (Fin 100)), (p = x ∧ p' = y ∨ p = y ∧ p' = x) →
      u.length < g → act σ u p' ≠ p := by
    rintro p p' u (⟨h1, h2⟩ | ⟨h1, h2⟩) hu
    · rw [h1, h2]; exact hfar' u hu
    · rw [h1, h2]; exact hfar u hu
  intro z w hne hr hw hc
  by_contra hlt
  rw [not_le] at hlt
  rcases ext_split hx hy ho w z hw with ⟨h1, h2⟩ | ⟨u, v, p, p', h1, h2, h3, h4, h5, h6⟩
  · exact absurd (hg z w hne hr h1 (h2.symm.trans hc)) (not_le.2 hlt)
  · have hlen : w.length = u.length + (v.length + 1) := by rw [h1]; simp
    rcases ext_split hx hy ho v p' h5 with ⟨h7, h8⟩ | ⟨u', v', q, q', h7, h8, h9, h10, h11, h12⟩
    · refine far p p' (v ++ u) h4 (by rw [List.length_append]; omega) ?_
      rw [act_append, ← h8, ← h6, hc, h3]
    · have hlen' : v.length = u'.length + (v'.length + 1) := by rw [h7]; simp
      by_cases hq : q = p
      · exact far p p' u' h4 (by omega) (h9.trans hq)
      · have hq' : q = p' := by
          rcases h4 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h10 with ⟨a3, _⟩ | ⟨a3, _⟩
          · exact absurd (a3.trans a1.symm) hq
          · exact a3.trans a2.symm
          · exact a3.trans a2.symm
          · exact absurd (a3.trans a1.symm) hq
        have hr1 : Red (c :: v) := red_right u _ (by rw [← h1]; exact hr)
        rw [h7] at hr1
        rcases u' with _ | ⟨a, u'⟩
        · exact hr1.1 rfl
        · have := hg p' (a :: u') (by simp) (red_left (a :: u') (c :: v') (red_tail hr1)) h8 (h9.trans hq')
          omega

theorem ext_exists (g : ℕ) : ∃ σ : Fin 100 → Fin (2 * 100 ^ g) → Fin (2 * 100 ^ g),
    (∀ c x, σ c (σ c x) = x) ∧ Girth σ g ∧ 50 * (2 * 100 ^ g) ≤ ∑ x, deg σ x := by
  classical
  obtain ⟨M, hM⟩ : ∃ M, M = 100 ^ g := ⟨_, rfl⟩
  rw [← hM]
  obtain ⟨N, hN⟩ : ∃ N, N = 2 * M := ⟨_, rfl⟩
  rw [← hN]
  let S : Finset (Fin 100 → Fin N → Fin N) :=
    Finset.univ.filter fun σ => (∀ c x, σ c (σ c x) = x) ∧ Girth σ g
  have hS : S.Nonempty := ⟨fun _ x => x, by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ _ => rfl, ?_⟩
    intro x w hne _ hw _
    rcases w with _ | ⟨a, w⟩
    · exact absurd rfl hne
    · exact absurd rfl hw.1⟩
  obtain ⟨σ, hσ, hmax⟩ := S.exists_max_image (fun σ => ∑ x, deg σ x) hS
  obtain ⟨_, hinv, hg⟩ := Finset.mem_filter.1 hσ
  refine ⟨σ, hinv, hg, ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have hdeg : ∀ x, deg σ x = (Finset.univ.filter fun c => ¬ σ c x = x).card := by
    intro x
    rw [← Set.ncard_coe_finset, deg]
    apply congrArg Set.ncard
    ext c
    simp
  have h1 : ∑ c, (Finset.univ.filter fun x => σ c x = x).card =
      ∑ x, (Finset.univ.filter fun c => σ c x = x).card := by
    simp only [Finset.card_filter]; exact Finset.sum_comm
  have h2 : ∀ x, (Finset.univ.filter fun c => σ c x = x).card + deg σ x = 100 := by
    intro x
    rw [hdeg, Finset.card_filter_add_card_filter_not]; simp
  have h3 : ∑ x, (Finset.univ.filter fun c => σ c x = x).card + ∑ x, deg σ x = N * 100 := by
    rw [← Finset.sum_add_distrib]
    simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  obtain ⟨c, hc⟩ : ∃ c, M < (Finset.univ.filter fun x => σ c x = x).card := by
    by_contra h
    push Not at h
    have h4 : ∑ c, (Finset.univ.filter fun x => σ c x = x).card ≤ ∑ _c : Fin 100, M :=
      Finset.sum_le_sum fun c _ => h c
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h4
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.1 (lt_of_le_of_lt (Nat.zero_le M) hc)
  replace hx := (Finset.mem_filter.1 hx).2
  let B : Finset (Fin N) := Finset.univ.image fun w : List.Vector (Fin 100) g => act σ w.1 x
  have hB : B.card ≤ M := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, card_vector, Fintype.card_fin, hM]
  obtain ⟨y, hy, hyB⟩ := Finset.exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt hB hc)
  replace hy := (Finset.mem_filter.1 hy).2
  have hrep : ∀ n, act σ (List.replicate n c) x = x := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, act, hx, ih]
  have hfar : ∀ u : List (Fin 100), u.length ≤ g → act σ u x ≠ y := by
    intro u hu h
    apply hyB
    refine Finset.mem_image.2 ⟨⟨List.replicate (g - u.length) c ++ u, ?_⟩, Finset.mem_univ _, ?_⟩
    · rw [List.length_append, List.length_replicate]; omega
    · change act σ (List.replicate (g - u.length) c ++ u) x = y
      rw [act_append, hrep, h]
  have hxy : x ≠ y := hfar [] (Nat.zero_le _)
  let σ' : Fin 100 → Fin N → Fin N := fun a z =>
    if a = c then (if z = x then y else if z = y then x else σ a z) else σ a z
  have hx' : σ' c x = y := by simp [σ']
  have hy' : σ' c y = x := by simp [σ', hxy.symm]
  have ho : ∀ a z, (a ≠ c ∨ (z ≠ x ∧ z ≠ y)) → σ' a z = σ a z := by
    rintro a z (h | h)
    · simp [σ', h]
    · simp [σ', h.1, h.2]
  have hinv' : ∀ a z, σ' a (σ' a z) = z := by
    intro a z
    by_cases h : a = c
    · rw [h]
      by_cases hz : z = x
      · rw [hz, hx', hy']
      by_cases hz' : z = y
      · rw [hz', hy', hx']
      have hzx : σ c z ≠ x := by
        intro h'; apply hz; rw [← hinv c z, h', hx]
      have hzy : σ c z ≠ y := by
        intro h'; apply hz'; rw [← hinv c z, h', hy]
      rw [ho c z (Or.inr ⟨hz, hz'⟩), ho c (σ c z) (Or.inr ⟨hzx, hzy⟩), hinv]
    · rw [ho a z (Or.inl h), ho a _ (Or.inl h), hinv]
  have hg' : Girth σ' g := ext_girth hx' hy' ho hinv hg fun u hu => hfar u hu.le
  have hmem : σ' ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hinv', hg'⟩
  have hsub : ∀ z, {a | σ a z ≠ z} ⊆ {a | σ' a z ≠ z} := by
    intro z a ha
    change σ' a z ≠ z
    have ha' : σ a z ≠ z := ha
    by_cases h : a = c
    · subst a
      have hzx : z ≠ x := fun e => ha' (by rw [e, hx])
      have hzy : z ≠ y := fun e => ha' (by rw [e, hy])
      rw [ho c z (Or.inr ⟨hzx, hzy⟩)]
      exact ha'
    · rw [ho a z (Or.inl h)]
      exact ha'
  have hlt' : ∑ z, deg σ z < ∑ z, deg σ' z := by
    refine Finset.sum_lt_sum (fun z _ => Set.ncard_le_ncard (hsub z) (Set.toFinite _))
      ⟨x, Finset.mem_univ _, ?_⟩
    refine Set.ncard_lt_ncard ⟨hsub x, fun h => ?_⟩ (Set.toFinite _)
    have h5 : c ∈ {a | σ' a x ≠ x} := by
      change σ' c x ≠ x
      rw [hx']; exact hxy.symm
    exact h h5 hx
  exact absurd (hmax σ' hmem) (not_le.2 hlt')

theorem component {V : Type} [Fintype V] [Nonempty V] (σ : Fin 100 → V → V)
    (hinv : ∀ c x, σ c (σ c x) = x) {g : ℕ} (hg : Girth σ g)
    (hd : 50 * Fintype.card V ≤ ∑ x, deg σ x) :
    ∃ (U : Type) (_ : Fintype U) (τ : Fin 100 → U → U), Nonempty U ∧ (∀ c x, τ c (τ c x) = x) ∧
      Girth τ g ∧ Fintype.card U ≤ Fintype.card V ∧ (∀ x y, ∃ w, Walk τ x w ∧ act τ w x = y) ∧
      50 * Fintype.card U ≤ ∑ x, deg τ x := by
  classical
  let r : Setoid V := ⟨fun x y => ∃ w, Walk σ x w ∧ act σ w x = y, ⟨fun x => ⟨[], trivial, rfl⟩, by
    rintro x y ⟨w, h1, h2⟩
    refine ⟨w.reverse, ?_, ?_⟩
    · rw [← h2]; exact walk_reverse hinv w x h1
    · rw [← h2]; exact act_reverse hinv w x, by
    rintro x y z ⟨w, h1, h2⟩ ⟨u, h3, h4⟩
    refine ⟨w ++ u, (walk_append σ w u x).2 ⟨h1, by rw [h2]; exact h3⟩, ?_⟩
    rw [act_append, h2, h4]⟩⟩
  let π : V → Quotient r := fun x => Quotient.mk r x
  have : Nonempty (Quotient r) := ⟨π (Classical.arbitrary V)⟩
  obtain ⟨q, hq⟩ : ∃ q, ∑ x with π x = q, 50 ≤ ∑ x with π x = q, deg σ x := by
    by_contra h
    push Not at h
    have h1 : (∑ q : Quotient r, ∑ x with π x = q, deg σ x) <
        ∑ q : Quotient r, ∑ x with π x = q, 50 :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun q _ => h q
    rw [Finset.sum_fiberwise, Finset.sum_fiberwise, Finset.sum_const, smul_eq_mul,
      Finset.card_univ] at h1
    omega
  have hcl : ∀ c x, π (σ c x) = π x := by
    intro c x
    by_cases h : σ c x = x
    · rw [h]
    · symm
      apply Quotient.sound
      exact ⟨[c], ⟨h, trivial⟩, rfl⟩
  let U := {x // π x = q}
  let τ : Fin 100 → U → U := fun c x => ⟨σ c x.1, (hcl c x.1).trans x.2⟩
  have hact : ∀ w x, (act τ w x).1 = act σ w x.1 := by
    intro w
    induction w with
    | nil => intro x; rfl
    | cons c w ih => intro x; exact ih (τ c x)
  have hmv : ∀ c x, τ c x ≠ x ↔ σ c x.1 ≠ x.1 := fun c x => Subtype.ext_iff.not
  have hwalk : ∀ w x, Walk τ x w ↔ Walk σ x.1 w := by
    intro w
    induction w with
    | nil => intro x; exact Iff.rfl
    | cons c w ih => intro x; exact and_congr (hmv c x) (ih (τ c x))
  have hdeg : ∀ x, deg τ x = deg σ x.1 := by
    intro x
    unfold deg
    apply congrArg Set.ncard
    ext c
    exact hmv c x
  refine ⟨U, inferInstance, τ, ?_, ?_, ?_, Fintype.card_subtype_le _, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := Quotient.exists_rep q
    exact ⟨⟨x, hx⟩⟩
  · intro c x; exact Subtype.ext (hinv c x.1)
  · intro x w hne hr hw hc
    exact hg x.1 w hne hr ((hwalk w x).1 hw) (by rw [← hact, hc])
  · intro x y
    obtain ⟨w, h1, h2⟩ : ∃ w, Walk σ x.1 w ∧ act σ w x.1 = y.1 :=
      Quotient.exact (s := r) (x.2.trans y.2.symm)
    exact ⟨w, (hwalk w x).2 h1, Subtype.ext ((hact w x).trans h2)⟩
  · have e1 : (∑ x with π x = q, deg σ x) = ∑ x : U, deg σ x.1 :=
      Finset.sum_subtype (Finset.univ.filter fun x => π x = q) (p := fun x => π x = q)
        (by intro x; simp) (fun x => deg σ x)
    have e2 : 50 * Fintype.card U = ∑ x with π x = q, 50 := by
      rw [Finset.sum_const, smul_eq_mul, Fintype.card_subtype (fun x => π x = q), mul_comm]
    rw [e2]
    simp only [hdeg]
    exact hq.trans e1.le

theorem base_graphs : ∃ K : ℕ, 0 < K ∧ ∀ ℓ, 1 ≤ ℓ → ∃ (V : Type) (_ : Fintype V)
    (σ : Fin 100 → V → V), Nonempty V ∧ (∀ c x, σ c (σ c x) = x) ∧ Girth σ (100 * ℓ) ∧
      Fintype.card V ≤ K ^ ℓ ∧ (∀ x y, ∃ w, Walk σ x w ∧ act σ w x = y) ∧
      50 * Fintype.card V ≤ ∑ x, deg σ x := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = 100 ^ 100 := ⟨_, rfl⟩
  have hT0 : 0 < T := by rw [hT]; exact Nat.pow_pos (by norm_num)
  refine ⟨2 * T, by omega, fun ℓ hℓ => ?_⟩
  obtain ⟨σ, h1, h2, h3⟩ := ext_exists (100 * ℓ)
  have hpos : 0 < 2 * 100 ^ (100 * ℓ) := by positivity
  have hK : 2 * 100 ^ (100 * ℓ) ≤ (2 * T) ^ ℓ := by
    rw [pow_mul, ← hT, mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) 2)
  have : Nonempty (Fin (2 * 100 ^ (100 * ℓ))) := ⟨⟨0, hpos⟩⟩
  obtain ⟨U, i, τ, a1, a2, a3, a4, a5, a6⟩ := component σ h1 h2 (by rw [Fintype.card_fin]; exact h3)
  rw [Fintype.card_fin] at a4
  exact ⟨U, i, τ, a1, a2, a3, a4.trans hK, a5, a6⟩

theorem cross_count {V W : Type} [Finite V] [Finite W] {σ : Fin 100 → W → W}
    (hinv : ∀ c x, σ c (σ c x) = x) (ℓ : ℕ) (e : Sym2 W) :
    Nat.card {p : V × W × List.Vector (Fin 100) ℓ // ∃ t : Fin ℓ, edge σ p.2.1 p.2.2.1 t = e} ≤
      2 * ℓ * (Nat.card V * 100 ^ ℓ) := by
  classical
  induction e using Sym2.ind with
  | _ a b =>
  choose t ht using fun p : {p : V × W × List.Vector (Fin 100) ℓ //
    ∃ t : Fin ℓ, edge σ p.2.1 p.2.2.1 t = s(a, b)} => p.2
  have h := Nat.card_le_card_of_injective (fun p : {p : V × W × List.Vector (Fin 100) ℓ //
      ∃ t : Fin ℓ, edge σ p.2.1 p.2.2.1 t = s(a, b)} =>
      ((p.1.1, p.1.2.2, t p, decide (path σ p.1.2.1 p.1.2.2.1 (t p) = a)) :
        V × List.Vector (Fin 100) ℓ × Fin ℓ × Bool)) (by
    intro p p' h
    have h1 : p.1.1 = p'.1.1 := congrArg (fun z => z.1) h
    have h2 : p.1.2.2 = p'.1.2.2 := congrArg (fun z => z.2.1) h
    have h3 : t p = t p' := congrArg (fun z => z.2.2.1) h
    have h4 : decide (path σ p.1.2.1 p.1.2.2.1 (t p) = a) =
      decide (path σ p'.1.2.1 p'.1.2.2.1 (t p') = a) := congrArg (fun z => z.2.2.2) h
    rw [decide_eq_decide] at h4
    have e1 := Sym2.eq_iff.1 (ht p)
    have e2 := Sym2.eq_iff.1 (ht p')
    have h5 : path σ p.1.2.1 p.1.2.2.1 (t p) = path σ p'.1.2.1 p'.1.2.2.1 (t p') := by
      by_cases hc : path σ p.1.2.1 p.1.2.2.1 (t p) = a
      · exact hc.trans (h4.1 hc).symm
      · have hc' := fun h => hc (h4.2 h)
        rcases e1 with e1 | e1
        · exact absurd e1.1 hc
        rcases e2 with e2 | e2
        · exact absurd e2.1 hc'
        exact e1.1.trans e2.1.symm
    rw [h2, h3] at h5
    have h6 : p.1.2.1 = p'.1.2.1 := by
      by_contra hne
      exact path_ne hinv hne _ _ h5
    exact Subtype.ext (Prod.ext h1 (Prod.ext h6 h2)))
  refine h.trans (le_of_eq ?_)
  rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool),
    Nat.card_eq_fintype_card (α := Fin ℓ), Nat.card_eq_fintype_card (α := List.Vector (Fin 100) ℓ),
    card_vector, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool]
  ring

theorem cross_num (K j : ℕ) (hK : 0 < K) :
    ((2 * (j + 10) * (K ^ (j + 10) * 100 ^ (j + 10)) : ℕ) : ℝ) *
      (((400 * K : ℕ) : ℝ) ^ (j + 9))⁻¹ ≤ ((400 * K : ℕ) : ℝ) * (1 / 2) ^ (j + 1) := by
  have h1 : 2 * (j + 10) * (K ^ (j + 10) * 100 ^ (j + 10)) * 2 ^ (j + 1) ≤ (400 * K) ^ (j + 10) := by
    have h2 : j + 10 < 2 ^ (j + 10) := Nat.lt_two_pow_self
    have h3 : 2 * 2 ^ (j + 1) ≤ 2 ^ (j + 10) := by
      rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : (400 * K) ^ (j + 10) = (2 ^ (j + 10) * 2 ^ (j + 10)) * (K ^ (j + 10) * 100 ^ (j + 10)) := by
      rw [← mul_pow, ← mul_pow, ← mul_pow]; congr 1; ring
    rw [h4]
    calc 2 * (j + 10) * (K ^ (j + 10) * 100 ^ (j + 10)) * 2 ^ (j + 1)
        = ((j + 10) * (2 * 2 ^ (j + 1))) * (K ^ (j + 10) * 100 ^ (j + 10)) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul h2.le h3)
  have h5 : ((2 * (j + 10) * (K ^ (j + 10) * 100 ^ (j + 10)) : ℕ) : ℝ) * 2 ^ (j + 1) ≤
      ((400 * K : ℕ) : ℝ) ^ (j + 10) := by exact_mod_cast h1
  have hb : (0 : ℝ) < ((400 * K : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 400 * K)
  generalize ((400 * K : ℕ) : ℝ) = b at h5 hb ⊢
  generalize ((2 * (j + 10) * (K ^ (j + 10) * 100 ^ (j + 10)) : ℕ) : ℝ) = A at h5 ⊢
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), one_div, inv_pow]
  have h6 : b * (2 ^ (j + 1))⁻¹ * b ^ (j + 9) = b ^ (j + 10) / 2 ^ (j + 1) := by
    rw [div_eq_mul_inv]; ring
  rw [h6, le_div_iff₀ (by positivity)]
  exact h5

theorem half_sum (k : ℕ) : ∑ j : Fin k, (1 / 2 : ℝ) ^ (j.1 + 1) ≤ 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (1 / 2 : ℝ) ^ (j + 1)) k]
  have : ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ (j + 1) = 1 - (1 / 2) ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  rw [this]
  have : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
  linarith

theorem cross (K : ℕ) (hK : 0 < K) : ∃ q, 0 < q ∧ ∀ (V : ℕ → Type) [∀ j, Fintype (V j)]
    (σ : ∀ j, Fin 100 → V j → V j), (∀ j c x, σ j c (σ j c x) = x) →
    (∀ j, Girth (σ j) (100 * (j + 10))) → (∀ j, Fintype.card (V j) ≤ K ^ (j + 10)) →
    ∀ k (f : ∀ j, j < k → Sym2 (V j) → Fin q), ∃ L : Sym2 (V k) → Fin q, ∀ j (hj : j < k) x y w,
      Red w → Walk (σ k) y w → w.length = j + 10 →
        ∃ i, i < j + 10 ∧ f j hj (edge (σ j) x w i) ≠ L (edge (σ k) y w i) := by
  classical
  refine ⟨2 * (400 * K), by omega, ?_⟩
  intro V _ σ hinv hg hV k f
  let T : Fin k → Type := fun j => {p : V j.1 × V k × List.Vector (Fin 100) (j.1 + 10) //
    Red p.2.2.1 ∧ Walk (σ k) p.2.1 p.2.2.1}
  let _ : ∀ j, Fintype (T j) := fun j => Fintype.ofFinite {p : V j.1 × V k × List.Vector (Fin 100) (j.1 + 10) //
    Red p.2.2.1 ∧ Walk (σ k) p.2.1 p.2.2.1}
  let P : (Σ j, T j) → Finset (Sym2 (V k)) := fun i =>
    Finset.univ.image fun t : Fin (i.1.1 + 10) => edge (σ k) i.2.1.2.1 i.2.1.2.2.1 t
  let bad : (Σ j, T j) → (Sym2 (V k) → Fin (2 * (400 * K))) → Prop := fun i c =>
    ∀ t : Fin (i.1.1 + 10), c (edge (σ k) i.2.1.2.1 i.2.1.2.2.1 t) =
      f i.1.1 i.1.2 (edge (σ i.1.1) i.2.1.1 i.2.1.2.2.1 t)
  have hcard : ∀ i, (P i).card = i.1.1 + 10 := by
    rintro ⟨⟨j, hj⟩, ⟨⟨x, y, w, hw⟩, hr, hwk⟩⟩
    refine (Finset.card_image_of_injective _ ?_).trans (by rw [Finset.card_univ, Fintype.card_fin])
    intro t t' h
    have hl : w.length = j + 10 := hw
    exact Fin.ext (edge_inj (x := y) (w := w) (hg k) hr hwk (by omega) (by rw [hl]; exact t.2) (by rw [hl]; exact t'.2) h)
  have hb : (0 : ℝ) < ((400 * K : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 400 * K)
  have hsum : ∀ e, ∑ i with e ∈ P i, (((400 * K : ℕ) : ℝ) ^ ((P i).card - 1))⁻¹ ≤
      Fintype.card (Fin (2 * (400 * K))) - ((400 * K : ℕ) : ℝ) := by
    intro e
    have h1 : ∑ i with e ∈ P i, (((400 * K : ℕ) : ℝ) ^ ((P i).card - 1))⁻¹ =
        ∑ j : Fin k, ∑ p : T j, if e ∈ P ⟨j, p⟩ then (((400 * K : ℕ) : ℝ) ^ (j.1 + 9))⁻¹ else 0 := by
      rw [Finset.sum_filter, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => ?_
      rw [hcard]; rfl
    have h2 : ∀ j : Fin k, (∑ p : T j, if e ∈ P ⟨j, p⟩ then (((400 * K : ℕ) : ℝ) ^ (j.1 + 9))⁻¹ else 0) ≤
        ((400 * K : ℕ) : ℝ) * (1 / 2) ^ (j.1 + 1) := by
      intro j
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine le_trans ?_ (cross_num K j.1 hK)
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h3 : (Finset.univ.filter fun p : T j => e ∈ P ⟨j, p⟩).card =
          Nat.card {p : T j // e ∈ P ⟨j, p⟩} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have h4 : Nat.card {p : T j // e ∈ P ⟨j, p⟩} ≤ 2 * (j.1 + 10) * (Nat.card (V j.1) * 100 ^ (j.1 + 10)) := by
        refine le_trans (Nat.card_le_card_of_injective (β := {p : V j.1 × V k × List.Vector (Fin 100) (j.1 + 10) //
          ∃ t : Fin (j.1 + 10), edge (σ k) p.2.1 p.2.2.1 t = e}) (fun p => ⟨p.1.1, ?_⟩) ?_)
          (cross_count (hinv k) (j.1 + 10) e)
        · obtain ⟨t, _, ht⟩ := Finset.mem_image.1 p.2
          exact ⟨t, ht⟩
        · intro p p' h
          exact Subtype.ext (Subtype.ext (congrArg (fun z => z.1) h))
      rw [h3]
      refine Nat.cast_le.2 (h4.trans ?_)
      rw [Nat.card_eq_fintype_card]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hV j.1))
    rw [h1]
    refine (Finset.sum_le_sum fun j _ => h2 j).trans ?_
    rw [← Finset.mul_sum, Fintype.card_fin, Nat.cast_mul 2 (400 * K)]
    have h5 := mul_le_mul_of_nonneg_left (half_sum k) hb.le
    refine h5.trans (le_of_eq ?_)
    push_cast; ring
  obtain ⟨L, hL⟩ := rosenfeld P bad ((400 * K : ℕ) : ℝ) hb
    (fun i => by rw [← Finset.card_pos, hcard]; omega)
    (fun i c c' h h1 t => (h _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))).symm.trans (h1 t))
    (by
      intro i c c' h h' e he
      obtain ⟨t, _, ht⟩ := Finset.mem_image.1 he
      rw [← ht]; exact (h t).trans (h' t).symm)
    hsum ⟨0, by omega⟩
  refine ⟨L, fun j hj x y w hr hw hl => ?_⟩
  by_contra h
  push Not at h
  exact hL ⟨⟨j, hj⟩, ⟨(x, y, ⟨w, hl⟩), hr, hw⟩⟩ fun t => (h t.1 t.2).symm

theorem strong_rec {F : ℕ → Type} (R : ∀ j k, F j → F k → Prop)
    (h : ∀ k (f : ∀ j, j < k → F j), ∃ a, ∀ j (hj : j < k), R j k (f j hj) a) :
    ∃ L : ∀ k, F k, ∀ j k, j < k → R j k (L j) (L k) := by
  choose G hG using h
  let L : ∀ k, F k := WellFounded.fix Nat.lt_wfRel.wf fun k f => G k f
  have hL : ∀ k, L k = G k fun j _ => L j := fun k => WellFounded.fix_eq _ _ k
  refine ⟨L, fun j k hj => ?_⟩
  rw [hL k]
  exact hG k (fun j _ => L j) j hj

section lab

variable {V A B : Type} (σ : Fin 100 → V → V) (L : Sym2 V → A) (M : Sym2 V → B)

/-- Colours refined by two labels of the edge. -/
noncomputable def lab (c : Fin 100 × A × B) (x : V) : V :=
  haveI := Classical.propDecidable (σ c.1 x ≠ x ∧ L s(x, σ c.1 x) = c.2.1 ∧ M s(x, σ c.1 x) = c.2.2)
  if σ c.1 x ≠ x ∧ L s(x, σ c.1 x) = c.2.1 ∧ M s(x, σ c.1 x) = c.2.2 then σ c.1 x else x

theorem lab_pos {c : Fin 100 × A × B} {x : V}
    (h : σ c.1 x ≠ x ∧ L s(x, σ c.1 x) = c.2.1 ∧ M s(x, σ c.1 x) = c.2.2) :
    lab σ L M c x = σ c.1 x := if_pos h

theorem lab_ne {c : Fin 100 × A × B} {x : V} : lab σ L M c x ≠ x ↔
    σ c.1 x ≠ x ∧ L s(x, σ c.1 x) = c.2.1 ∧ M s(x, σ c.1 x) = c.2.2 := by
  constructor
  · intro h
    by_contra hn
    exact h (if_neg hn)
  · intro h
    rw [lab_pos σ L M h]; exact h.1

theorem lab_inv (hinv : ∀ c x, σ c (σ c x) = x) (c : Fin 100 × A × B) (x : V) :
    lab σ L M c (lab σ L M c x) = x := by
  by_cases h : lab σ L M c x ≠ x
  · have h1 := (lab_ne σ L M).1 h
    rw [lab_pos σ L M h1, lab_pos σ L M, hinv]
    rw [hinv, Sym2.eq_swap]
    exact ⟨h1.1.symm, h1.2⟩
  · rw [not_not] at h
    rw [h, h]

theorem lab_walk : ∀ (w : List (Fin 100 × A × B)) (x : V), Walk (lab σ L M) x w →
    Walk σ x (w.map Prod.fst) ∧ act (lab σ L M) w x = act σ (w.map Prod.fst) x ∧
    ∀ i (hi : i < w.length), L (edge σ x (w.map Prod.fst) i) = (w[i]).2.1 ∧
      M (edge σ x (w.map Prod.fst) i) = (w[i]).2.2 := by
  intro w
  induction w with
  | nil => intro x _; exact ⟨trivial, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | cons c w ih =>
    intro x hw
    obtain ⟨h1, h2⟩ := hw
    have h3 := (lab_ne σ L M).1 h1
    have h4 := lab_pos σ L M h3
    rw [h4] at h2
    obtain ⟨a1, a2, a3⟩ := ih _ h2
    refine ⟨⟨h3.1, a1⟩, ?_, ?_⟩
    · change act (lab σ L M) w (lab σ L M c x) = act σ (w.map Prod.fst) (σ c.1 x)
      rw [h4, a2]
    · intro i hi
      rcases i with _ | i
      · exact h3.2
      · exact a3 i (Nat.lt_of_succ_lt_succ hi)

theorem lab_red (hinv : ∀ c x, σ c (σ c x) = x) : ∀ (w : List (Fin 100 × A × B)) (x : V), Red w →
    Walk (lab σ L M) x w → Red (w.map Prod.fst) := by
  intro w
  induction w with
  | nil => intro x _ _; trivial
  | cons a w ih =>
    intro x hr hw
    obtain ⟨h1, h2⟩ := hw
    have h3 := ih _ (red_tail hr) h2
    rcases w with _ | ⟨b, w⟩
    · trivial
    refine ⟨fun hab => hr.1 ?_, h3⟩
    have hab' : a.1 = b.1 := hab
    have h4 := (lab_ne σ L M).1 h1
    have h5 := h2.1
    rw [lab_pos σ L M h4] at h5
    have h6 := (lab_ne σ L M).1 h5
    rw [← hab', hinv, Sym2.eq_swap] at h6
    exact Prod.ext hab' (Prod.ext (h4.2.1.symm.trans h6.2.1) (h4.2.2.symm.trans h6.2.2))

theorem lab_conn : ∀ (u : List (Fin 100)) (x : V), Walk σ x u →
    ∃ w, Walk (lab σ L M) x w ∧ act (lab σ L M) w x = act σ u x := by
  intro u
  induction u with
  | nil => intro x _; exact ⟨[], trivial, rfl⟩
  | cons c u ih =>
    intro x hu
    obtain ⟨w, h1, h2⟩ := ih _ hu.2
    have h3 : σ (c, L s(x, σ c x), M s(x, σ c x)).1 x ≠ x ∧
        L s(x, σ (c, L s(x, σ c x), M s(x, σ c x)).1 x) = (c, L s(x, σ c x), M s(x, σ c x)).2.1 ∧
        M s(x, σ (c, L s(x, σ c x), M s(x, σ c x)).1 x) = (c, L s(x, σ c x), M s(x, σ c x)).2.2 :=
      ⟨hu.1, rfl, rfl⟩
    have h4 := lab_pos σ L M h3
    refine ⟨(c, L s(x, σ c x), M s(x, σ c x)) :: w, ⟨(lab_ne σ L M).2 h3, ?_⟩, ?_⟩
    · rw [h4]; exact h1
    · change act (lab σ L M) w (lab σ L M _ x) = act σ u (σ c x)
      rw [h4]; exact h2

theorem lab_deg (x : V) : Set.ncard {c | lab σ L M c x ≠ x} = deg σ x := by
  have h : {c | lab σ L M c x ≠ x} =
      (fun c : Fin 100 => (c, L s(x, σ c x), M s(x, σ c x))) '' {c | σ c x ≠ x} := by
    ext c
    change lab σ L M c x ≠ x ↔ _
    rw [lab_ne]
    constructor
    · intro h
      exact ⟨c.1, h.1, Prod.ext rfl (Prod.ext h.2.1 h.2.2)⟩
    · rintro ⟨d, hd, rfl⟩
      exact ⟨hd, rfl, rfl⟩
  rw [h, Set.ncard_image_of_injective _ (fun a b h => congrArg Prod.fst h)]
  rfl

end lab

theorem exists_family : ∃ (C : Type) (_ : Finite C) (X : Family C), X.Dense := by
  classical
  obtain ⟨K, hK, hb⟩ := base_graphs
  obtain ⟨q2, _, hs⟩ := selfw K
  obtain ⟨q3, _, hc⟩ := cross K hK
  choose V hF σ hne hinv hg hV hconn hd using fun j : ℕ => hb (j + 10) (by omega)
  choose L hL using fun j => hs (j + 10) (by omega) (V j) (σ j) (hinv j) (hg j) (hV j)
  obtain ⟨M, hM⟩ := strong_rec (F := fun j => Sym2 (V j) → Fin q3)
    (fun j k f a => ∀ x y w, Red w → Walk (σ k) y w → w.length = j + 10 →
      ∃ i, i < j + 10 ∧ f (edge (σ j) x w i) ≠ a (edge (σ k) y w i)) (hc V σ hinv hg hV)
  let τ : ∀ j, Fin 100 × Fin q2 × Fin q3 → V j → V j := fun j => lab (σ j) (L j) (M j)
  have cr : ∀ j k x y w, j < k → Red w → Walk (τ j) x w → Walk (τ k) y w → j + 10 ≤ w.length → False := by
    intro j k x y w hjk hr h1 h2 hl
    have hl' : (w.take (j + 10)).length = j + 10 := by rw [List.length_take]; omega
    obtain ⟨b1, b2, b3⟩ := lab_walk _ _ _ _ x (walk_take _ _ (j + 10) _ h1)
    obtain ⟨c1, c2, c3⟩ := lab_walk _ _ _ _ y (walk_take _ _ (j + 10) _ h2)
    obtain ⟨i, hi, hh⟩ := hM j k hjk x y _ (lab_red _ _ _ (hinv j) _ x (red_take _ (j + 10) hr)
      (walk_take _ _ (j + 10) _ h1)) c1 (by rw [List.length_map, hl'])
    exact hh ((b3 i (by rw [hl']; exact hi)).2.trans (c3 i (by rw [hl']; exact hi)).2.symm)
  have sf : ∀ j x y w, Red w → Walk (τ j) x w → Walk (τ j) y w → j + 10 ≤ w.length → x = y := by
    intro j x y w hr h1 h2 hl
    by_contra hxy
    have hl' : (w.take (j + 10)).length = j + 10 := by rw [List.length_take]; omega
    obtain ⟨b1, b2, b3⟩ := lab_walk _ _ _ _ x (walk_take _ _ (j + 10) _ h1)
    obtain ⟨c1, c2, c3⟩ := lab_walk _ _ _ _ y (walk_take _ _ (j + 10) _ h2)
    obtain ⟨i, hi, hh⟩ := hL j x y _ hxy (lab_red _ _ _ (hinv j) _ x (red_take _ (j + 10) hr)
      (walk_take _ _ (j + 10) _ h1)) b1 c1 (by rw [List.length_map, hl'])
    exact hh ((b3 i (by rw [hl']; exact hi)).1.trans (c3 i (by rw [hl']; exact hi)).1.symm)
  let X : Family (Fin 100 × Fin q2 × Fin q3) :=
    { V := V
      fin := hF
      σ := τ
      g := fun j => 100 * (j + 10)
      inv := fun j c x => lab_inv _ _ _ (hinv j) c x
      g_large := fun j => by constructor <;> omega
      girth := by
        intro j x w hw hr h1 h2
        obtain ⟨b1, b2, b3⟩ := lab_walk _ _ _ _ x h1
        have := hg j x (w.map Prod.fst) (by simpa using hw) (lab_red _ _ _ (hinv j) _ x hr h1) b1
          (b2.symm.trans h2)
        rwa [List.length_map] at this
      pieces := by
        intro j k x y w hr h1 h2 hl
        have hl1 : j + 10 ≤ w.length := by
          have : 100 * (j + 10) ≤ 100 * w.length := hl
          omega
        rcases lt_trichotomy j k with h | h | h
        · exact (cr j k x y w h hr h1 h2 hl1).elim
        · subst h
          rw [sf j x y w hr h1 h2 hl1]
        · exact (cr k j y x w h hr h2 h1 (by omega)).elim
      conn := by
        intro j x y
        obtain ⟨u, h1, h2⟩ := hconn j x y
        obtain ⟨w, h3, h4⟩ := lab_conn (σ j) (L j) (M j) u x h1
        exact ⟨w, h3, h4.trans h2⟩
      ne := hne }
  refine ⟨_, inferInstance, X, fun j => ⟨fun x => ?_, ?_⟩⟩
  · change Set.ncard {c | lab (σ j) (L j) (M j) c x ≠ x} ≤ 100
    rw [lab_deg]
    have := Set.ncard_le_ncard (Set.subset_univ {c | σ j c x ≠ x}) (Set.toFinite _)
    rwa [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at this
  · change 50 * Nat.card (V j) ≤ ∑ᶠ x : V j, Set.ncard {c | lab (σ j) (L j) (M j) c x ≠ x}
    rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, Finset.sum_congr rfl fun x _ => lab_deg _ _ _ x]
    exact hd j

end Construction

/-! ## Operators, representations and slices

The relation Rel expresses convergence on each vector after conjugating
the action by a family of isometric embeddings. Its closedness lets us
extend the action on translations to the reduced group algebra. -/

open scoped lp ComplexOrder InnerProductSpace
open Filter Topology

noncomputable def dl {ι : Type*} (i : ι) : L2 ι :=
  letI : DecidableEq ι := Classical.decEq ι
  lp.single 2 i (1 : ℂ)

open Classical in
theorem dl_apply {ι : Type*} (i j : ι) : dl i j = if j = i then (1 : ℂ) else 0 := by
  let _ : DecidableEq ι := Classical.decEq ι
  unfold dl
  rw [lp.single_apply]
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem inner_dl {ι : Type*} (i : ι) (ξ : L2 ι) : ⟪dl i, ξ⟫_ℂ = ξ i := by
  let _ : DecidableEq ι := Classical.decEq ι
  unfold dl
  rw [lp.inner_single_left]
  simp

theorem norm_dl {ι : Type*} (i : ι) : ‖dl i‖ = 1 := by
  let _ : DecidableEq ι := Classical.decEq ι
  unfold dl
  rw [lp.norm_single (by norm_num)]
  simp

theorem dl_orthonormal {ι : Type*} : Orthonormal ℂ (dl : ι → L2 ι) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_dl, dl_apply]

theorem hasSum_dl {ι : Type*} (ξ : L2 ι) : HasSum (fun i => ξ i • dl i) ξ := by
  let _ : DecidableEq ι := Classical.decEq ι
  have h := lp.hasSum_single (p := 2) (by norm_num) ξ
  convert h using 2 with i
  unfold dl
  rw [← lp.single_smul]
  simp

theorem dl_dense {ι : Type*} (p : Submodule ℂ (L2 ι)) (hp : IsClosed (p : Set (L2 ι)))
    (h : ∀ i, dl i ∈ p) (ξ : L2 ι) : ξ ∈ p := by
  refine hp.mem_of_tendsto (hasSum_dl ξ) (Eventually.of_forall fun s => ?_)
  exact p.sum_mem fun i _ => p.smul_mem _ (h i)

theorem ext_dl {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {A B : L2 ι →L[ℂ] E}
    (h : ∀ i, A (dl i) = B (dl i)) : A = B := by
  ext1 ξ
  have := dl_dense (LinearMap.eqLocus A.toLinearMap B.toLinearMap)
    (isClosed_eq A.continuous B.continuous) h ξ
  exact this

theorem ext_mat {ι κ : Type*} {A B : L2 ι →L[ℂ] L2 κ}
    (h : ∀ i j, A (dl i) j = B (dl i) j) : A = B :=
  ext_dl fun i => lp.ext (funext fun j => h i j)

theorem exists_isom {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (v : ι → E) (hv : Orthonormal ℂ v) : ∃ U : L2 ι →ₗᵢ[ℂ] E, ∀ i, U (dl i) = v i := by
  classical
  refine ⟨hv.orthogonalFamily.linearIsometry, fun i => ?_⟩
  unfold dl
  have := hv.orthogonalFamily.linearIsometry_apply_single (i := i) (1 : ℂ)
  simp only [LinearIsometry.toSpanSingleton_apply, one_smul] at this
  convert this

def Rel {κ E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (V : κ → E →ₗᵢ[ℂ] F) (l : Filter κ) (a : F →L[ℂ] F) (b : E →L[ℂ] E) : Prop :=
  ∀ ξ, Tendsto (fun k => a (V k ξ) - V k (b ξ)) l (𝓝 0)

section
variable {κ E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {V : κ → E →ₗᵢ[ℂ] F} {l : Filter κ}

theorem Rel.add {a a' : F →L[ℂ] F} {b b' : E →L[ℂ] E} (h : Rel V l a b) (h' : Rel V l a' b') :
    Rel V l (a + a') (b + b') := fun ξ => by
  have := (h ξ).add (h' ξ)
  rw [add_zero] at this
  refine this.congr fun k => ?_
  simp only [add_apply, map_add]
  abel

theorem Rel.smul {a : F →L[ℂ] F} {b : E →L[ℂ] E} (z : ℂ) (h : Rel V l a b) :
    Rel V l (z • a) (z • b) := fun ξ => by
  have := (h ξ).const_smul z
  rw [smul_zero] at this
  refine this.congr fun k => ?_
  simp [smul_sub]

theorem Rel.sub {a a' : F →L[ℂ] F} {b b' : E →L[ℂ] E} (h : Rel V l a b) (h' : Rel V l a' b') :
    Rel V l (a - a') (b - b') := by
  have := h.add (h'.smul (-1))
  simpa [sub_eq_add_neg] using this

theorem Rel.mul {a a' : F →L[ℂ] F} {b b' : E →L[ℂ] E} (h : Rel V l a b) (h' : Rel V l a' b') :
    Rel V l (a * a') (b * b') := fun ξ => by
  have h1 := ((a.continuous.tendsto 0).comp (h' ξ)).add (h (b' ξ))
  rw [map_zero, add_zero] at h1
  refine h1.congr fun k => ?_
  simp

theorem Rel.norm_le [l.NeBot] {a : F →L[ℂ] F} {b : E →L[ℂ] E} (h : Rel V l a b) : ‖b‖ ≤ ‖a‖ := by
  refine b.opNorm_le_bound (norm_nonneg _) fun ξ => ?_
  have h1 := ((h ξ).norm).const_add (‖a‖ * ‖ξ‖)
  rw [norm_zero, add_zero] at h1
  refine ge_of_tendsto h1 (Eventually.of_forall fun k => ?_)
  have h2 : ‖b ξ‖ = ‖V k (b ξ)‖ := ((V k).norm_map _).symm
  have h3 : ‖a (V k ξ)‖ ≤ ‖a‖ * ‖ξ‖ := by
    simpa using a.le_opNorm (V k ξ)
  have h4 := norm_sub_norm_le (V k (b ξ)) (a (V k ξ))
  rw [norm_sub_rev] at h4
  linarith

theorem Rel.uniq [l.NeBot] {a : F →L[ℂ] F} {b b' : E →L[ℂ] E} (h : Rel V l a b)
    (h' : Rel V l a b') : b = b' := by
  have := (h.sub h').norm_le
  rw [sub_self, norm_zero] at this
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

theorem Rel.closed [l.NeBot] [CompleteSpace E] :
    IsClosed {a : F →L[ℂ] F | ∃ b : E →L[ℂ] E, Rel V l a b} := by
  refine isClosed_of_closure_subset fun a ha => ?_
  obtain ⟨u, hu, hua⟩ := mem_closure_iff_seq_limit.mp ha
  choose w hw using hu
  have hc : CauchySeq w := by
    refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hua.cauchySeq ε hε
    refine ⟨N, fun n hn => ?_⟩
    have := ((hw n).sub (hw N)).norm_le
    rw [← dist_eq_norm, ← dist_eq_norm] at this
    exact this.trans_lt (hN n hn)
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨b, fun ξ => ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 : Tendsto (fun n => (‖a - u n‖ + ‖w n - b‖) * ‖ξ‖) atTop (𝓝 0) := by
    have e1 : Tendsto (fun n => ‖a - u n‖) atTop (𝓝 0) := by
      have := (tendsto_const_nhds (x := a)).sub hua
      simpa using this.norm
    have e2 : Tendsto (fun n => ‖w n - b‖) atTop (𝓝 0) := by
      have := hb.sub (tendsto_const_nhds (x := b))
      simpa using this.norm
    simpa using (e1.add e2).mul_const ‖ξ‖
  obtain ⟨n, hn⟩ := ((Metric.tendsto_nhds.mp h1) (ε / 2) (half_pos hε)).exists
  filter_upwards [(Metric.tendsto_nhds.mp (hw n ξ)) (ε / 2) (half_pos hε)] with k hk
  rw [dist_zero_right] at hk ⊢
  rw [Real.dist_eq, sub_zero] at hn
  have h2 : a (V k ξ) - V k (b ξ) =
      (u n (V k ξ) - V k (w n ξ)) + ((a - u n) (V k ξ) + V k ((w n - b) ξ)) := by
    simp only [sub_apply, map_sub]
    abel
  have h3 : ‖(a - u n) (V k ξ)‖ ≤ ‖a - u n‖ * ‖ξ‖ := by
    simpa using (a - u n).le_opNorm (V k ξ)
  have h4 : ‖V k ((w n - b) ξ)‖ ≤ ‖w n - b‖ * ‖ξ‖ := by
    rw [LinearIsometry.norm_map]; exact (w n - b).le_opNorm ξ
  rw [h2]
  have h5 := norm_add_le (u n (V k ξ) - V k (w n ξ)) ((a - u n) (V k ξ) + V k ((w n - b) ξ))
  have h6 := norm_add_le ((a - u n) (V k ξ)) (V k ((w n - b) ξ))
  have h7 := le_abs_self ((‖a - u n‖ + ‖w n - b‖) * ‖ξ‖)
  rw [add_mul] at h7 hn
  linarith

theorem Rel.star_eq [l.NeBot] [CompleteSpace E] [CompleteSpace F] {a : F →L[ℂ] F}
    {b b' : E →L[ℂ] E} (h : Rel V l a b) (h' : Rel V l (star a) b') : b' = star b := by
  rw [ContinuousLinearMap.star_eq_adjoint] at h' ⊢
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  have h1 : Tendsto (fun k => ⟪(ContinuousLinearMap.adjoint a) (V k x) - V k (b' x), V k y⟫_ℂ)
      l (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k => ‖(ContinuousLinearMap.adjoint a) (V k x) - V k (b' x)‖ * ‖y‖)
      (fun k => ?_) (by simpa using ((h' x).norm).mul_const ‖y‖)
    exact (norm_inner_le_norm _ _).trans_eq (by rw [LinearIsometry.norm_map])
  have h2 : Tendsto (fun k => ⟪V k x, a (V k y) - V k (b y)⟫_ℂ) l (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k => ‖x‖ * ‖a (V k y) - V k (b y)‖)
      (fun k => ?_) (by simpa using ((h y).norm).const_mul ‖x‖)
    exact (norm_inner_le_norm _ _).trans_eq (by rw [LinearIsometry.norm_map])
  have h3 := h2.sub h1
  rw [sub_zero] at h3
  have h4 : (fun k => ⟪V k x, a (V k y) - V k (b y)⟫_ℂ -
      ⟪(ContinuousLinearMap.adjoint a) (V k x) - V k (b' x), V k y⟫_ℂ) =
      fun _ => ⟪b' x, y⟫_ℂ - ⟪x, b y⟫_ℂ := by
    funext k
    simp [ContinuousLinearMap.adjoint_inner_left]
  rw [h4] at h3
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds h3)

end

section
variable {G : Type*} [Group G]

theorem lam_aux (g : G) : ∃ U : L2 G →ₗᵢ[ℂ] L2 G, ∀ x, U (dl x) = dl (g * x) :=
  exists_isom (fun x : G => dl (g * x)) (dl_orthonormal.comp _ (mul_right_injective g))

noncomputable def lam (g : G) : Operators G := (lam_aux g).choose.toContinuousLinearMap

theorem lam_dl (g x : G) : lam g (dl x) = dl (g * x) := (lam_aux g).choose_spec x

theorem lam_inner (g : G) (x y : L2 G) : ⟪lam g x, lam g y⟫_ℂ = ⟪x, y⟫_ℂ :=
  (lam_aux g).choose.inner_map_map x y

theorem lam_apply (g : G) (ξ : L2 G) (x : G) : lam g ξ x = ξ (g⁻¹ * x) := by
  have h : (innerSL ℂ (dl x)).comp (lam g) = innerSL ℂ (dl (g⁻¹ * x)) := by
    apply ext_dl
    intro i
    rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, innerSL_apply_apply, lam_dl, inner_dl,
      inner_dl, dl_apply, dl_apply]
    by_cases hh : x = g * i
    · rw [if_pos hh, if_pos (inv_mul_eq_iff_eq_mul.2 hh)]
    · rw [if_neg hh, if_neg (fun h => hh (inv_mul_eq_iff_eq_mul.1 h))]
  have := congrArg (fun f => f ξ) h
  simpa [inner_dl] using this

theorem mem_lro {T : Operators G} : T ∈ leftRegularOperators G ↔ ∃ g, T = lam g := by
  constructor
  · rintro ⟨g, h⟩
    refine ⟨g, ?_⟩
    ext1 ξ
    refine lp.ext (funext fun x => ?_)
    rw [lam_apply]
    exact h ξ x
  · rintro ⟨g, rfl⟩
    exact ⟨g, fun ξ x => lam_apply g ξ x⟩

theorem lam_mul (g h : G) : lam (g * h) = lam g * lam h := ext_dl fun i => by
  rw [mul_apply_eq_comp, lam_dl, lam_dl, lam_dl, mul_assoc]

theorem lam_one : lam (1 : G) = 1 := ext_dl fun i => by
  rw [lam_dl, one_mul, one_apply_eq_self]

theorem lam_star (g : G) : star (lam g) = lam g⁻¹ := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [← lam_inner g, ← mul_apply_eq_comp, ← lam_mul, mul_inv_cancel, lam_one,
    one_apply_eq_self]

theorem lam_mem (g : G) : lam g ∈ reducedGroupAlgebra G :=
  StarSubalgebra.le_topologicalClosure _
    (StarAlgebra.subset_adjoin ℂ _ (mem_lro.2 ⟨g, rfl⟩))

theorem red_closed : IsClosed (reducedGroupAlgebra G : Set (Operators G)) :=
  StarSubalgebra.isClosed_topologicalClosure _

theorem red_ind {P : Operators G → Prop} (hc : IsClosed {a | P a}) (hl : ∀ g, P (lam g))
    (ha : ∀ a b, P a → P b → P (a + b)) (hs : ∀ (z : ℂ) a, P a → P (z • a)) :
    ∀ a ∈ reducedGroupAlgebra G, P a := by
  intro a ha'
  have key : ∀ a ∈ StarAlgebra.adjoin ℂ (leftRegularOperators G), P a := by
    intro a h
    have h1 : a ∈ Submodule.span ℂ (Submonoid.closure
        (leftRegularOperators G ∪ star (leftRegularOperators G)) : Set (Operators G)) := by
      rw [← StarAlgebra.adjoin_eq_span]; exact h
    have h2 : ∀ b ∈ Submonoid.closure
        (leftRegularOperators G ∪ star (leftRegularOperators G)), ∃ g, b = lam g := by
      intro b hb
      induction hb using Submonoid.closure_induction with
      | mem x hx =>
        rcases hx with hx | hx
        · exact mem_lro.1 hx
        · obtain ⟨g, hg⟩ := mem_lro.1 (Set.mem_star.1 hx)
          exact ⟨g⁻¹, by rw [← lam_star, ← hg, star_star]⟩
      | one => exact ⟨1, lam_one.symm⟩
      | mul x y _ _ hx hy =>
        obtain ⟨g, rfl⟩ := hx
        obtain ⟨h, rfl⟩ := hy
        exact ⟨g * h, (lam_mul g h).symm⟩
    clear h
    induction h1 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := h2 x hx
      exact hl g
    | zero => simpa using hs 0 _ (hl 1)
    | add x y _ _ hx hy => exact ha x y hx hy
    | smul z x _ hx => exact hs z x hx
  exact closure_minimal key hc ha'

theorem exists_rep {κ Y : Type*} (V : κ → L2 Y →ₗᵢ[ℂ] L2 G) (l : Filter κ) [l.NeBot]
    (h : ∀ m : G, ∃ b, Rel V l (lam m) b) :
    ∃ ρ : reducedGroupAlgebra G →⋆ₐ[ℂ] Operators Y, ∀ a : reducedGroupAlgebra G,
      Rel V l (a : Operators G) (ρ a) := by
  have h1 : ∀ a : reducedGroupAlgebra G, ∃ b, Rel V l (a : Operators G) b := fun a =>
    red_ind (P := fun a => ∃ b, Rel V l a b) Rel.closed h
      (fun a b ⟨c, hc⟩ ⟨d, hd⟩ => ⟨c + d, hc.add hd⟩)
      (fun z a ⟨c, hc⟩ => ⟨z • c, hc.smul z⟩) a a.2
  choose ρ hρ using h1
  have hone : Rel V l (1 : Operators G) (1 : Operators Y) := fun ξ => by simp
  refine ⟨{ toFun := ρ
            map_one' := (hρ 1).uniq hone
            map_mul' := fun a b => (hρ (a * b)).uniq ((hρ a).mul (hρ b))
            map_zero' := (hρ 0).uniq (by simpa using hone.smul 0)
            map_add' := fun a b => (hρ (a + b)).uniq ((hρ a).add (hρ b))
            commutes' := fun z => (hρ _).uniq (by
              have := hone.smul z
              rw [Algebra.algebraMap_eq_smul_one]
              exact this)
            map_star' := fun a => (hρ a).star_eq (hρ (star a)) }, hρ⟩

end

section slices
variable {Y H : Type*}

theorem W_aux (h : H) : ∃ U : L2 Y →ₗᵢ[ℂ] L2 (Y × H), ∀ y, U (dl y) = dl (y, h) :=
  exists_isom (fun y : Y => dl (y, h))
    (dl_orthonormal.comp (fun y : Y => (y, h)) fun _ _ h => (Prod.ext_iff.1 h).1)

noncomputable def W (h : H) : L2 Y →L[ℂ] L2 (Y × H) := (W_aux h).choose.toContinuousLinearMap

theorem W_dl (h : H) (y : Y) : W h (dl y) = dl (y, h) := (W_aux h).choose_spec y

noncomputable def sl (h h' : H) (c : Operators (Y × H)) : Operators Y :=
  (ContinuousLinearMap.adjoint (W h)) ∘L (c ∘L (W h'))

theorem sl_apply (h h' : H) (c : Operators (Y × H)) (y y' : Y) :
    sl h h' c (dl y') y = c (dl (y', h')) (y, h) := by
  rw [← inner_dl, sl, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, W_dl, W_dl, inner_dl]

theorem sl_cont (h h' : H) : Continuous (sl h h' : Operators (Y × H) → Operators Y) :=
  continuous_const.clm_comp (continuous_id.clm_comp continuous_const)

theorem sl_add (h h' : H) (c d : Operators (Y × H)) : sl h h' (c + d) = sl h h' c + sl h h' d :=
  ext_mat fun i j => by simp [sl_apply]

theorem sl_smul (h h' : H) (z : ℂ) (c : Operators (Y × H)) : sl h h' (z • c) = z • sl h h' c :=
  ext_mat fun i j => by simp [sl_apply]

theorem sl_zero (h h' : H) : sl h h' (0 : Operators (Y × H)) = 0 :=
  ext_mat fun i j => by simp [sl_apply]

theorem sl_ext {c d : Operators (Y × H)} (h : ∀ h h', sl h h' c = sl h h' d) : c = d :=
  ext_mat fun ⟨i, k⟩ ⟨j, k'⟩ => by rw [← sl_apply, ← sl_apply, h]

theorem sl_tensor {a : Operators Y} {b : Operators H} {c : Operators (Y × H)}
    (hc : IsSpatialTensor a b c) (h h' : H) : sl h h' c = b (dl h') h • a :=
  ext_mat fun i j => by
    rw [sl_apply]
    have := congrFun (congrFun hc (j, h)) (i, h')
    refine Eq.trans this ?_
    exact mul_comm _ _

end slices

section slicegroup
variable {G H : Type*} [Group G] [Group H]

open Classical in
theorem sl_lam (h h' : H) (g : G) (k : H) :
    sl h h' (lam (g, k)) = if h = k * h' then lam g else 0 := ext_mat fun i j => by
  rw [sl_apply, lam_dl, dl_apply]
  by_cases hh : h = k * h'
  · rw [if_pos hh, lam_dl, dl_apply]
    simp [hh]
  · rw [if_neg hh, if_neg]
    · simp
    · intro e
      exact hh (Prod.ext_iff.1 e).2

theorem sl_mem (h h' : H) {c : Operators (G × H)} (hc : c ∈ reducedGroupAlgebra (G × H)) :
    sl h h' c ∈ reducedGroupAlgebra G := by
  classical
  refine red_ind (P := fun c => sl h h' c ∈ reducedGroupAlgebra G)
    (red_closed.preimage (sl_cont h h')) (fun g => ?_) (fun a b ha hb => ?_) (fun z a ha => ?_) c hc
  · obtain ⟨g, k⟩ := g
    rw [sl_lam]
    split_ifs
    · exact lam_mem g
    · exact zero_mem _
  · rw [sl_add]; exact add_mem ha hb
  · rw [sl_smul]; exact SMulMemClass.smul_mem z ha

theorem sl_lam_mul (h h' : H) (g : G) (k : H) (c : Operators (G × H)) :
    sl h h' (lam (g, k) * c) = lam g * sl (k⁻¹ * h) h' c := ext_mat fun i j => by
  rw [sl_apply, mul_apply_eq_comp, mul_apply_eq_comp, lam_apply, lam_apply,
    sl_apply]
  rfl

theorem sl_mul_lam (h h' : H) (g : G) (k : H) (c : Operators (G × H)) :
    sl h h' (c * lam (g, k)) = sl h (k * h') c * lam g := ext_mat fun i j => by
  rw [sl_apply, mul_apply_eq_comp, mul_apply_eq_comp, lam_dl, lam_dl,
    sl_apply]
  rfl

theorem exists_K (I : TwoSidedIdeal (reducedGroupAlgebra G))
    (hI : IsClosed (I : Set (reducedGroupAlgebra G))) :
    ∃ K : TwoSidedIdeal (reducedGroupAlgebra (G × H)),
      IsClosed (K : Set (reducedGroupAlgebra (G × H))) ∧
      ∀ c, c ∈ K ↔ ∀ h h' : H, (⟨sl h h' c.1, sl_mem h h' c.2⟩ : reducedGroupAlgebra G) ∈ I := by
  let I₀ : Set (Operators G) := Subtype.val '' (I : Set (reducedGroupAlgebra G))
  have hI0 : IsClosed I₀ := red_closed.isClosedEmbedding_subtypeVal.isClosedMap _ hI
  have hmem : ∀ (a : Operators G) (ha : a ∈ reducedGroupAlgebra G),
      a ∈ I₀ ↔ (⟨a, ha⟩ : reducedGroupAlgebra G) ∈ I := by
    intro a ha
    constructor
    · rintro ⟨b, hb, rfl⟩; exact hb
    · intro h; exact ⟨_, h, rfl⟩
  have hadd : ∀ a b, a ∈ I₀ → b ∈ I₀ → a + b ∈ I₀ := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, I.add_mem ha hb, rfl⟩
  have hsmul : ∀ (z : ℂ) a, a ∈ I₀ → z • a ∈ I₀ := by
    rintro z _ ⟨a, ha, rfl⟩
    refine ⟨(z • 1) * a, I.mul_mem_left _ _ ha, ?_⟩
    simp
  have hl : ∀ g a, a ∈ I₀ → lam g * a ∈ I₀ := by
    rintro g _ ⟨a, ha, rfl⟩
    exact ⟨⟨lam g, lam_mem g⟩ * a, I.mul_mem_left _ _ ha, rfl⟩
  have hr : ∀ g a, a ∈ I₀ → a * lam g ∈ I₀ := by
    rintro g _ ⟨a, ha, rfl⟩
    exact ⟨a * ⟨lam g, lam_mem g⟩, I.mul_mem_right _ _ ha, rfl⟩
  have hz : (0 : Operators G) ∈ I₀ := ⟨0, I.zero_mem, rfl⟩
  let K₀ : Set (Operators (G × H)) := {c | ∀ h h' : H, sl h h' c ∈ I₀}
  have hKl : ∀ d ∈ reducedGroupAlgebra (G × H), ∀ c ∈ K₀, d * c ∈ K₀ := by
    refine red_ind (P := fun d => ∀ c ∈ K₀, d * c ∈ K₀) ?_ ?_ ?_ ?_
    · simp only [Set.ofPred_forall]
      refine isClosed_iInter fun c => isClosed_iInter fun _ => ?_
      change IsClosed {d : Operators (G × H) | ∀ h h' : H, sl h h' (d * c) ∈ I₀}
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun h => isClosed_iInter fun h' =>
        hI0.preimage ((sl_cont h h').comp (continuous_id.mul continuous_const))
    · rintro ⟨g, k⟩ c hc h h'
      rw [sl_lam_mul]
      exact hl _ _ (hc _ _)
    · intro a b ha hb c hc h h'
      rw [add_mul, sl_add]
      exact hadd _ _ (ha c hc h h') (hb c hc h h')
    · intro z a ha c hc h h'
      rw [smul_mul_assoc, sl_smul]
      exact hsmul _ _ (ha c hc h h')
  have hKr : ∀ d ∈ reducedGroupAlgebra (G × H), ∀ c ∈ K₀, c * d ∈ K₀ := by
    refine red_ind (P := fun d => ∀ c ∈ K₀, c * d ∈ K₀) ?_ ?_ ?_ ?_
    · simp only [Set.ofPred_forall]
      refine isClosed_iInter fun c => isClosed_iInter fun _ => ?_
      change IsClosed {d : Operators (G × H) | ∀ h h' : H, sl h h' (c * d) ∈ I₀}
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun h => isClosed_iInter fun h' =>
        hI0.preimage ((sl_cont h h').comp (continuous_const.mul continuous_id))
    · rintro ⟨g, k⟩ c hc h h'
      rw [sl_mul_lam]
      exact hr _ _ (hc _ _)
    · intro a b ha hb c hc h h'
      rw [mul_add, sl_add]
      exact hadd _ _ (ha c hc h h') (hb c hc h h')
    · intro z a ha c hc h h'
      rw [mul_smul_comm, sl_smul]
      exact hsmul _ _ (ha c hc h h')
  refine ⟨TwoSidedIdeal.mk' {c | c.1 ∈ K₀} ?_ ?_ ?_ ?_ ?_, ?_, fun c => ?_⟩
  · intro h h'
    change sl h h' (0 : Operators (G × H)) ∈ I₀
    rw [sl_zero]; exact hz
  · intro a b ha hb h h'
    change sl h h' (a.1 + b.1) ∈ I₀
    rw [sl_add]; exact hadd _ _ (ha h h') (hb h h')
  · intro a ha h h'
    change sl h h' (-a.1) ∈ I₀
    rw [← neg_one_smul ℂ, sl_smul]; exact hsmul _ _ (ha h h')
  · intro a b hb
    exact hKl _ a.2 _ hb
  · intro a b ha
    exact hKr _ b.2 _ ha
  · have : IsClosed K₀ := by
      simp only [K₀, Set.ofPred_forall]
      exact isClosed_iInter fun h => isClosed_iInter fun h' => hI0.preimage (sl_cont h h')
    have h2 := this.preimage (continuous_subtype_val (p := fun c => c ∈ reducedGroupAlgebra (G × H)))
    convert h2 using 1
    ext c
    simp
  · rw [TwoSidedIdeal.mem_mk']
    exact forall_congr' fun h => forall_congr' fun h' => hmem _ (sl_mem h h' c.2)

end slicegroup

/-- The cut-off function: zero below `30`, as a function on the complex plane. -/
noncomputable def phi (z : ℂ) : ℂ := ((max 0 ((z.re - 30) / 70) : ℝ) : ℂ)

/-- The lamp group: finitely supported sign patterns on `Γ × C`. -/
abbrev Lamp (C Γ : Type) := Multiplicative ((Γ × C) →₀ ZMod 2)

/-- Translation of lamps in the first coordinate. -/
noncomputable def lampAct (C Γ : Type) [Group Γ] : Γ →* MulAut (Lamp C Γ) where
  toFun γ := AddEquiv.toMultiplicative
    (Finsupp.domCongr ((Equiv.mulLeft γ).prodCongr (Equiv.refl C)))
  map_one' := by
    ext x
    simp
    rfl
  map_mul' a b := by
    ext x
    simp
    rfl

/-- The lamplighter group over `Γ` with one kind of lamp for each colour. -/
abbrev LG (C Γ : Type) [Group Γ] := Lamp C Γ ⋊[lampAct C Γ] Γ

/-- The lamp of colour `c` at the identity. -/
noncomputable def lampAt {C Γ : Type} [Group Γ] (c : C) : LG C Γ :=
  SemidirectProduct.inl (Multiplicative.ofAdd (Finsupp.single ((1 : Γ), c) (1 : ZMod 2)))

/-! ## Finite graph estimates

An even moment of the adjacency operator bounds each diagonal entry of
the spectral cutoff. For fixed moment order the girth eventually exceeds
the length of all walks being counted. The bound on the other entries
follows from positivity. -/

open Classical in
/-- Number of genuine walks of length `k`, as a real number. -/
noncomputable def cnt {C V : Type*} [Fintype C] (σ : C → V → V) : ℕ → V → V → ℝ
  | 0, x, z => if x = z then 1 else 0
  | k + 1, x, z => ∑ c, if σ c x ≠ x then cnt σ k (σ c x) z else 0

theorem cnt_le {C V : Type*} [Fintype C] (σ : C → V → V) (g : ℕ)
    (hinv : ∀ c x, σ c (σ c x) = x) (hdeg : ∀ x, Set.ncard {c | σ c x ≠ x} ≤ 100)
    (hg : ∀ x (w : List C), w ≠ [] → Red w → Walk σ x w → act σ w x = x → g ≤ w.length) :
    ∀ (k : ℕ) (x : V) (u : List C), Red u → Walk σ x u → u.length + k < g →
      cnt σ k x (act σ u x) * 10 ^ u.length ≤ 20 ^ k := by
  classical
  intro k
  induction k with
  | zero =>
    intro x u hr hw hl
    by_cases hu : u = []
    · subst hu
      simp [cnt, act]
    · have : x ≠ act σ u x := fun h => by
        have := hg x u hu hr hw h.symm
        omega
      simp [cnt, this]
  | succ k ih =>
    intro x u hr hw hl
    have key : ∀ c, (if σ c x ≠ x then cnt σ k (σ c x) (act σ u x) else 0) * 10 ^ u.length ≤
        (if u.head? = some c then 10 * 20 ^ k else 0) +
        (if σ c x ≠ x then (20 ^ k / 10 : ℝ) else 0) := by
      intro c
      by_cases hc : σ c x ≠ x
      · rw [if_pos hc, if_pos hc]
        by_cases hu : u.head? = some c
        · rw [if_pos hu]
          obtain ⟨u', rfl⟩ : ∃ u', u = c :: u' := by
            cases u with
            | nil => simp at hu
            | cons a u' =>
              simp at hu
              exact ⟨u', by rw [hu]⟩
          have hr' : Red u' := by
            cases u' with
            | nil => trivial
            | cons b w => exact hr.2
          have h1 := ih (σ c x) u' hr' hw.2 (by simp at hl; omega)
          have h2 : (0 : ℝ) ≤ 20 ^ k / 10 := by positivity
          simp only [act, List.length_cons, pow_succ]
          linarith
        · rw [if_neg hu]
          have hr' : Red (c :: u) := by
            cases u with
            | nil => trivial
            | cons b w =>
              refine ⟨?_, hr⟩
              rintro rfl
              simp at hu
          have hw' : Walk σ (σ c x) (c :: u) := by
            refine ⟨?_, ?_⟩
            · rw [hinv]
              exact hc.symm
            · rw [hinv]
              exact hw
          have h1 := ih (σ c x) (c :: u) hr' hw' (by simp; omega)
          simp only [act, hinv, List.length_cons, pow_succ] at h1
          linarith
      · rw [if_neg hc, if_neg hc]
        have : (0 : ℝ) ≤ (if u.head? = some c then 10 * 20 ^ k else 0) := by
          split_ifs <;> positivity
        simpa using this
    have h1 : ∑ c, (if u.head? = some c then (10 * 20 ^ k : ℝ) else 0) ≤ 10 * 20 ^ k := by
      cases h : u.head? with
      | none => simp
      | some a => simp
    have h2 : ∑ c, (if σ c x ≠ x then (20 ^ k / 10 : ℝ) else 0) ≤ 10 * 20 ^ k := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have h3 : (Finset.univ.filter (fun c => σ c x ≠ x)).card ≤ 100 := by
        have := hdeg x
        rwa [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred] at this
      have h4 : ((Finset.univ.filter (fun c => σ c x ≠ x)).card : ℝ) ≤ 100 := by exact_mod_cast h3
      have h5 : (0 : ℝ) ≤ 20 ^ k := by positivity
      nlinarith
    calc cnt σ (k + 1) x (act σ u x) * 10 ^ u.length
        = ∑ c, (if σ c x ≠ x then cnt σ k (σ c x) (act σ u x) else 0) * 10 ^ u.length := by
          rw [← Finset.sum_mul]
          rfl
      _ ≤ _ := Finset.sum_le_sum (fun c _ => key c)
      _ ≤ 20 ^ (k + 1) := by
          rw [Finset.sum_add_distrib, pow_succ]
          linarith

theorem exists_op {V : Type*} [Fintype V] (v : V → L2 V) :
    ∃ A : Operators V, ∀ x, A (dl x) = v x := by
  classical
  refine ⟨∑ x, (innerSL ℂ (dl x)).smulRight (v x), fun x => ?_⟩
  simp [inner_dl, dl_apply]

theorem phi_cont : Continuous phi := by
  unfold phi
  fun_prop

theorem phi_zero : phi 0 = 0 := by
  norm_num [phi]

theorem phi_nonneg (z : ℂ) : 0 ≤ phi z := by
  unfold phi
  exact_mod_cast le_max_left _ _

theorem phi_lower {z : ℂ} (hz : z = (z.re : ℂ)) : z - 30 ≤ 70 * phi z := by
  have h : z.re - 30 ≤ 70 * max 0 ((z.re - 30) / 70) := by
    have := le_max_right 0 ((z.re - 30) / 70)
    linarith
  rw [phi, hz]
  exact_mod_cast h

theorem phi_upper {z : ℂ} (hz : z = (z.re : ℂ)) {m : ℕ} (hm : 1 ≤ m) :
    phi z ≤ ((1 / 30 : ℝ) ^ (2 * m) : ℝ) * z ^ (2 * m) := by
  have h : max 0 ((z.re - 30) / 70) ≤ (1 / 30 : ℝ) ^ (2 * m) * z.re ^ (2 * m) := by
    rw [← mul_pow]
    refine max_le (Even.pow_nonneg (even_two_mul m) _) ?_
    by_cases h30 : z.re ≤ 30
    · exact le_trans (by linarith) (Even.pow_nonneg (even_two_mul m) _)
    · push Not at h30
      have h1 : (1 : ℝ) ≤ 1 / 30 * z.re := by linarith
      have h2 := le_self_pow₀ h1 (show 2 * m ≠ 0 by omega)
      linarith
  rw [phi, hz]
  exact_mod_cast h

theorem P_nonneg {V : Type*} {A : Operators V} (hA : IsSelfAdjoint A) : 0 ≤ cfcₙ phi A := by
  have hn : IsStarNormal A := hA.isStarNormal
  rw [cfcₙ_eq_cfc (hf := phi_cont.continuousOn) (hf0 := phi_zero)]
  exact cfc_nonneg (fun z _ => phi_nonneg z)

theorem P_lower {V : Type*} {A : Operators V} (hA : IsSelfAdjoint A) :
    A - (30 : ℂ) • (1 : Operators V) ≤ (70 : ℂ) • cfcₙ phi A := by
  have hn : IsStarNormal A := hA.isStarNormal
  rw [cfcₙ_eq_cfc (hf := phi_cont.continuousOn) (hf0 := phi_zero)]
  have h : cfc (fun z : ℂ => z - 30) A ≤ cfc (fun z : ℂ => 70 * phi z) A :=
    cfc_mono (fun z hz => phi_lower (hA.mem_spectrum_eq_re hz))
      (by fun_prop) ((continuous_const.mul phi_cont).continuousOn)
  rw [cfc_const_mul (70 : ℂ) phi A phi_cont.continuousOn,
    cfc_sub (fun z : ℂ => z) (fun _ => 30) A, cfc_id' ℂ A, cfc_const (30 : ℂ) A,
    Algebra.algebraMap_eq_smul_one] at h
  exact h

theorem P_upper {V : Type*} {A : Operators V} (hA : IsSelfAdjoint A) {m : ℕ} (hm : 1 ≤ m) :
    cfcₙ phi A ≤ (((1 / 30 : ℝ) ^ (2 * m) : ℝ) : ℂ) • A ^ (2 * m) := by
  have hn : IsStarNormal A := hA.isStarNormal
  rw [cfcₙ_eq_cfc (hf := phi_cont.continuousOn) (hf0 := phi_zero)]
  have h : cfc phi A ≤ cfc (fun z : ℂ => (((1 / 30 : ℝ) ^ (2 * m) : ℝ) : ℂ) * z ^ (2 * m)) A :=
    cfc_mono (fun z hz => phi_upper (hA.mem_spectrum_eq_re hz) hm)
      phi_cont.continuousOn (by fun_prop)
  rw [cfc_const_mul _ (fun z : ℂ => z ^ (2 * m)) A (by fun_prop), cfc_pow_id A (2 * m)] at h
  exact h

theorem re_inner_mono {V : Type*} {S T : Operators V} (h : S ≤ T) (v : L2 V) :
    (⟪v, S v⟫_ℂ).re ≤ (⟪v, T v⟫_ℂ).re := by
  have h1 := (ContinuousLinearMap.nonneg_iff_isPositive _).1 (sub_nonneg.2 h)
  have h2 := h1.re_inner_nonneg_right v
  simp only [sub_apply, inner_sub_right, map_sub, RCLike.re_to_complex] at h2
  linarith

theorem entry_sq {V : Type*} {T : Operators V} (h : ∃ Q : Operators V, T = star Q * Q) (x y : V) :
    ‖T (dl x) y‖ ^ 2 ≤ (T (dl x) x).re * (T (dl y) y).re := by
  obtain ⟨Q, rfl⟩ := h
  have e : ∀ x y, (star Q * Q) (dl x) y = ⟪Q (dl y), Q (dl x)⟫_ℂ := by
    intro x y
    rw [← inner_dl, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  have d : ∀ x, ((star Q * Q) (dl x) x).re = ‖Q (dl x)‖ ^ 2 := by
    intro x
    rw [e]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  rw [d, d, e, ← mul_pow, mul_comm ‖Q (dl x)‖]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

theorem phi_factor {V : Type*} (A : Operators V) :
    ∃ Q : Operators V, cfcₙ phi A = star Q * Q := by
  let f : ℂ → ℂ := fun z => Real.sqrt (max 0 ((z.re - 30) / 70))
  have hf : Continuous f := by unfold f; fun_prop
  refine ⟨cfc f A, ?_⟩
  rw [cfcₙ_eq_cfc (hf := phi_cont.continuousOn) (hf0 := phi_zero),
    ← cfc_star, ← cfc_mul _ _ A hf.star.continuousOn hf.continuousOn]
  refine cfc_congr fun z _ => ?_
  simp only [phi, f, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (le_max_left _ _)]

open Classical in
theorem pow_cnt {C V : Type*} [Fintype C] (σ : C → V → V) {A : Operators V}
    (hA : ∀ x, A (dl x) = ∑ c, if σ c x ≠ x then dl (σ c x) else 0) :
    ∀ (k : ℕ) (x z : V), (A ^ k) (dl x) z = (cnt σ k x z : ℂ) := by
  classical
  intro k
  induction k with
  | zero =>
    intro x z
    simp only [pow_zero, one_apply_eq_self, dl_apply, cnt, eq_comm]
    split_ifs <;> simp
  | succ k ih =>
    intro x z
    rw [pow_succ, mul_apply_eq_comp, hA, map_sum, lp.coeFn_sum, Finset.sum_apply]
    simp only [cnt, Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    split_ifs with h
    · rw [ih]
    · rw [map_zero, Complex.ofReal_zero]
      rfl

theorem exists_ghost {C : Type} [Finite C] (X : Family C) (hX : X.Dense) :
    ∃ A P : ∀ j, Operators (X.V j), (∀ j, IsSelfAdjoint (A j)) ∧
      (∀ j x y, A j (dl x) y = (Set.ncard {c | X.σ j c x ≠ x ∧ X.σ j c x = y} : ℂ)) ∧
      (∀ j, P j = cfcₙ phi (A j)) ∧
      (∀ j (v : L2 (X.V j)), (⟪v, A j v⟫_ℂ).re - 30 * ‖v‖ ^ 2 ≤ 70 * (⟪v, P j v⟫_ℂ).re) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N, ∀ j, N ≤ j → ∀ x y, ‖P j (dl x) y‖ ≤ ε := by
  classical
  have := Fintype.ofFinite C
  have hf := X.fin
  choose A hA using fun j => exists_op
    (fun x : X.V j => ∑ c, if X.σ j c x ≠ x then dl (X.σ j c x) else 0)
  have hent : ∀ j x y, A j (dl x) y =
      (Set.ncard {c | X.σ j c x ≠ x ∧ X.σ j c x = y} : ℂ) := by
    intro j x y
    rw [hA, lp.coeFn_sum, Finset.sum_apply, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred,
      Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    by_cases h : X.σ j c x ≠ x
    · by_cases h' : X.σ j c x = y
      · have hy : y ≠ x := h' ▸ h
        simp [h', hy, dl_apply]
      · simp [h, h', dl_apply, Ne.symm h']
    · simp [h]
  have hsa : ∀ j, IsSelfAdjoint (A j) := by
    intro j
    rw [IsSelfAdjoint]
    refine ext_mat (fun x y => ?_)
    rw [← inner_dl, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      ← inner_conj_symm, inner_dl, hent, hent, Complex.conj_natCast]
    congr 2
    ext c
    constructor
    · rintro ⟨h1, h2⟩
      have : X.σ j c x = y := by rw [← h2, X.inv]
      exact ⟨by rw [this, ← h2]; exact h1.symm, this⟩
    · rintro ⟨h1, h2⟩
      have : X.σ j c y = x := by rw [← h2, X.inv]
      exact ⟨by rw [this, ← h2]; exact h1.symm, this⟩
  refine ⟨A, fun j => cfcₙ phi (A j), hsa, hent, fun j => rfl, fun j v => ?_, fun ε hε => ?_⟩
  · have h := re_inner_mono (P_lower (hsa j)) v
    simp only [sub_apply, smul_apply,
      one_apply_eq_self, inner_sub_right, inner_smul_right, Complex.sub_re] at h
    rw [inner_self_eq_norm_sq_to_K] at h
    have e1 : ((30 : ℂ) * ((‖v‖ : ℂ)) ^ 2).re = 30 * ‖v‖ ^ 2 := by
      norm_cast
    have e2 : ((70 : ℂ) * ⟪v, (cfcₙ phi (A j)) v⟫_ℂ).re = 70 * (⟪v, (cfcₙ phi (A j)) v⟫_ℂ).re := by
      simp
    rw [e2] at h
    exact le_trans (le_of_eq (by rw [← e1]; rfl)) h
  · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show (2 / 3 : ℝ) < 1 by norm_num)
    refine ⟨2 * (n + 1) + 1, fun j hj x y => ?_⟩
    have hd : ∀ x, ((cfcₙ phi (A j)) (dl x) x).re ≤ (2 / 3 : ℝ) ^ (2 * (n + 1)) := by
      intro x
      have h := re_inner_mono (P_upper (hsa j) (show 1 ≤ n + 1 by omega)) (dl x)
      rw [inner_dl, inner_dl, smul_apply, lp.coeFn_smul, Pi.smul_apply,
        pow_cnt (X.σ j) (hA j), smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re] at h
      have h1 := cnt_le (X.σ j) (X.g j) (X.inv j) (hX j).1 (X.girth j) (2 * (n + 1)) x []
        trivial trivial (by have := (X.g_large j).1; simp; omega)
      simp only [act, List.length_nil, pow_zero, mul_one] at h1
      refine h.trans ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_))
      rw [← mul_pow]
      norm_num
    have h0 : ∀ x, 0 ≤ ((cfcₙ phi (A j)) (dl x) x).re := by
      intro x
      have h := re_inner_mono (P_nonneg (hsa j)) (dl x)
      simpa [inner_dl] using h
    have hs := entry_sq (phi_factor (A j)) x y
    have hb : ‖(cfcₙ phi (A j)) (dl x) y‖ ≤ (2 / 3 : ℝ) ^ (2 * (n + 1)) := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [sq ((2 / 3 : ℝ) ^ (2 * (n + 1)))]
      exact hs.trans (mul_le_mul (hd x) (hd y) (h0 y) (by positivity))
    refine hb.trans (le_trans ?_ hn.le)
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

theorem inner_comb {V : Type*} [Fintype V] (T : Operators V) (a : V → ℂ) :
    ⟪∑ x, a x • dl x, T (∑ x, a x • dl x)⟫_ℂ =
      ∑ x, ∑ y, starRingEnd ℂ (a y) * a x * T (dl x) y := by
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [sum_inner]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [map_smul, inner_smul_left, inner_smul_right, inner_dl, mul_assoc]

theorem norm_comb {V : Type*} [Fintype V] (a : V → ℂ) :
    ‖∑ x, a x • (dl x : L2 V)‖ ^ 2 = ∑ x, ‖a x‖ ^ 2 := by
  classical
  have h := inner_comb (1 : Operators V) a
  rw [one_apply_eq_self, inner_self_eq_norm_sq_to_K] at h
  have h2 : ∀ x, ∑ y, starRingEnd ℂ (a y) * a x * (1 : Operators V) (dl x) y =
      ((‖a x‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [Finset.sum_eq_single x]
    · rw [one_apply_eq_self, dl_apply, if_pos rfl, mul_one, mul_comm,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · intro y _ hy
      rw [one_apply_eq_self, dl_apply, if_neg hy, mul_zero]
    · simp
  simp only [h2] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, Complex.ofReal_sum]
  exact h

open scoped MatrixOrder in
/-- Pairing a positive matrix with an operator inequality. -/
theorem schur_le {V : Type*} [Fintype V] (κ : Matrix V V ℂ) (hκ : κ.PosSemidef)
    (h1 : ∀ x, κ x x = 1) (A P : Operators V)
    (h : ∀ v : L2 V, (⟪v, A v⟫_ℂ).re - 30 * ‖v‖ ^ 2 ≤ 70 * (⟪v, P v⟫_ℂ).re) :
    (∑ x, ∑ y, (κ x y * A (dl x) y).re) - 30 * Fintype.card V ≤
      70 * ∑ x, ∑ y, (κ x y * P (dl x) y).re ∧ ∀ x y, ‖κ x y‖ ≤ 1 := by
  classical
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hκ.nonneg
  have e : ∀ x y, κ x y = ∑ i, starRingEnd ℂ (B i x) * B i y := by
    intro x y
    simp only [hB, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      starRingEnd_apply]
  have hd : ∀ x, ∑ i, ‖B i x‖ ^ 2 = 1 := by
    intro x
    have := e x x
    rw [h1] at this
    have h3 : ∀ i, starRingEnd ℂ (B i x) * B i x = ((‖B i x‖ ^ 2 : ℝ) : ℂ) := by
      intro i
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [h3] at this
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_one]
    exact this.symm
  have hT : ∀ T : Operators V, ∑ x, ∑ y, (κ x y * T (dl x) y).re =
      ∑ i, (⟪∑ x, starRingEnd ℂ (B i x) • dl x, T (∑ x, starRingEnd ℂ (B i x) • dl x)⟫_ℂ).re := by
    intro T
    have h2 : ∀ x y, (κ x y * T (dl x) y).re =
        ∑ i, (B i y * starRingEnd ℂ (B i x) * T (dl x) y).re := by
      intro x y
      rw [e, Finset.sum_mul, Complex.re_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [mul_comm (starRingEnd ℂ (B i x))]
    simp only [inner_comb, Complex.re_sum, h2, Complex.conj_conj]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    exact Finset.sum_comm
  constructor
  · rw [hT, hT, Finset.mul_sum]
    have h4 : (30 * Fintype.card V : ℝ) =
        ∑ i, 30 * ‖∑ x, starRingEnd ℂ (B i x) • (dl x : L2 V)‖ ^ 2 := by
      simp only [norm_comb, RCLike.norm_conj]
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp [hd]
    rw [h4, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum (fun i _ => h _)
  · intro x y
    rw [e]
    have h5 : ∀ i, ‖starRingEnd ℂ (B i x) * B i y‖ ≤ (‖B i x‖ ^ 2 + ‖B i y‖ ^ 2) / 2 := by
      intro i
      rw [norm_mul, RCLike.norm_conj]
      nlinarith [sq_nonneg (‖B i x‖ - ‖B i y‖)]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => h5 i)).trans ?_)
    rw [← Finset.sum_div, Finset.sum_add_distrib, hd, hd]
    norm_num

theorem not_exact {C Γ : Type} [Finite C] [Group Γ] {X : Family C} (hX : X.Dense)
    (M : Monster C Γ X) {G : Type*} [Group G] (φ : Γ →* G) (hφ : Function.Injective φ) :
    ¬ IsExactDiscreteGroup G := by
  classical
  intro hE
  have := Fintype.ofFinite C
  have hf := X.fin
  obtain ⟨A, P, -, hA, -, hAP, hP⟩ := exists_ghost X hX
  obtain ⟨S, k, k1, kpos, kS, kF⟩ := hE (Finset.univ.image fun c => φ (M.s c)) (1 / 5) (by norm_num)
  obtain ⟨j, hj⟩ := hP (1 / (14 * (S.card + 1))) (by positivity)
  replace hj := hj j le_rfl
  have hsi : ∀ c, (M.s c)⁻¹ = M.s c := fun c => inv_eq_of_mul_eq_one_left (M.s_sq c)
  set u : X.V j → G := fun x => (φ (M.f j x))⁻¹ with hu
  have huv : ∀ x y, (u x)⁻¹ * u y = φ (M.f j x * (M.f j y)⁻¹) := by
    intro x y
    simp [hu]
  set κ : Matrix (X.V j) (X.V j) ℂ := k.submatrix u u with hκ
  obtain ⟨hs, hb⟩ := schur_le κ (kpos.submatrix u) (fun x => k1 _) (A j) (P j) (hAP j)
  have hcard : (0 : ℝ) < Fintype.card (X.V j) := by
    have := X.ne j
    exact_mod_cast Fintype.card_pos
  -- the edges
  have hedge : ∀ x y, (4 / 5 : ℝ) * (Set.ncard {c | X.σ j c x ≠ x ∧ X.σ j c x = y} : ℝ) ≤
      (κ x y * A j (dl x) y).re := by
    intro x y
    rw [hA, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
    by_cases h0 : Set.ncard {c | X.σ j c x ≠ x ∧ X.σ j c x = y} = 0
    · rw [h0]
      simp
    · obtain ⟨c, hc1, hc2⟩ := Set.nonempty_of_ncard_ne_zero h0
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have h1 := kF (u x) (u y) (by
        rw [huv, ← hc2, M.f_edge j c x hc1, mul_inv_rev, mul_inv_cancel_left, hsi]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ c))
      have h2 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h1.le)).1
      rw [Complex.sub_re, Complex.one_re] at h2
      change 4 / 5 ≤ (k (u x) (u y)).re
      linarith
  have hdeg : ∀ x, ∑ y, Set.ncard {c | X.σ j c x ≠ x ∧ X.σ j c x = y} =
      Set.ncard {c | X.σ j c x ≠ x} := by
    intro x
    simp only [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
    rw [Finset.card_eq_sum_card_fiberwise (f := fun c => X.σ j c x) (t := Finset.univ)
      (fun _ _ => by simp)]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.filter_filter]
  have hL : (40 : ℝ) * Fintype.card (X.V j) ≤ ∑ x, ∑ y, (κ x y * A j (dl x) y).re := by
    have h1 := (hX j).2
    rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card] at h1
    have h2 : (50 * Fintype.card (X.V j) : ℝ) ≤
        ∑ x, ∑ y, (Set.ncard {c | X.σ j c x ≠ x ∧ X.σ j c x = y} : ℝ) := by
      have h3 : ∀ x, ∑ y, (Set.ncard {c | X.σ j c x ≠ x ∧ X.σ j c x = y} : ℝ) =
          (Set.ncard {c | X.σ j c x ≠ x} : ℝ) := by
        intro x
        exact_mod_cast hdeg x
      simp only [h3]
      exact_mod_cast h1
    have h4 := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) =>
      Finset.sum_le_sum (fun y (_ : y ∈ Finset.univ) => hedge x y))
    simp only [← Finset.mul_sum] at h4
    linarith
  -- the ghost
  have hR : ∑ x, ∑ y, (κ x y * P j (dl x) y).re ≤ Fintype.card (X.V j) * (1 / 14) := by
    have hrow : ∀ x, ∑ y, (κ x y * P j (dl x) y).re ≤ 1 / 14 := by
      intro x
      have h1 : ∀ y, (κ x y * P j (dl x) y).re ≤
          if (u x)⁻¹ * u y ∈ S then 1 / (14 * ((S.card : ℝ) + 1)) else 0 := by
        intro y
        split_ifs with h
        · refine (Complex.re_le_norm _).trans ?_
          rw [norm_mul]
          calc ‖κ x y‖ * ‖P j (dl x) y‖ ≤ 1 * ‖P j (dl x) y‖ :=
                mul_le_mul_of_nonneg_right (hb x y) (norm_nonneg _)
            _ ≤ _ := by
                rw [one_mul]
                exact hj x y
        · have : κ x y = 0 := kS _ _ h
          rw [this]
          simp
      refine (Finset.sum_le_sum (fun y _ => h1 y)).trans ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have h2 : (Finset.univ.filter (fun y => (u x)⁻¹ * u y ∈ S)).card ≤ S.card := by
        refine Finset.card_le_card_of_injOn (fun y => (u x)⁻¹ * u y) (fun y hy => ?_) ?_
        · simpa using hy
        · intro y _ z _ hyz
          have h3 := mul_left_cancel hyz
          exact M.f_inj j (hφ (inv_injective h3))
      have h3 : ((Finset.univ.filter (fun y => (u x)⁻¹ * u y ∈ S)).card : ℝ) ≤ S.card := by
        exact_mod_cast h2
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    refine (Finset.sum_le_sum (fun x _ => hrow x)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  linarith

theorem fin_expand {V : Type*} [Fintype V] (b : Operators V) (ξ : L2 V) (y : V) :
    b ξ y = ∑ z, ξ z * b (dl z) y := by
  have h : ξ = ∑ z, ξ z • dl z := (hasSum_dl ξ).unique (hasSum_fintype _)
  conv_lhs => rw [h, map_sum, lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]

theorem star_entry {V : Type*} (b : Operators V) (x y : V) :
    (star b) (dl x) y = starRingEnd ℂ (b (dl y) x) := by
  rw [← inner_dl, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm, inner_dl]

open Classical in
theorem exists_mu {V Γ H : Type*} [Group Γ] [Group H] (f : V → Γ)
    (hf : Function.Injective f) (ψ : Γ →* H) :
    ∃ E : V → V → Operators (Γ × H), (∀ y x, star (E y x) = E x y) ∧
      (∀ y x x' h, x' ≠ x → E y x (dl (f x', h)) = 0) ∧
      (∀ y x h, E y x (dl (f x, h)) = dl (f y, ψ (f y * (f x)⁻¹) * h)) ∧
      ∀ y x γ h, γ ∉ Set.range f → E y x (dl (γ, h)) = 0 := by
  have hJ : ∀ x : V, ∃ U : L2 H →ₗᵢ[ℂ] L2 (Γ × H), ∀ h, U (dl h) = dl (f x, ψ (f x) * h) := by
    intro x
    refine exists_isom (fun h : H => dl (f x, ψ (f x) * h)) (dl_orthonormal.comp _ ?_)
    intro h h' hh
    simpa using hh
  choose J hJ using hJ
  have ha : ∀ x γ h h', (ContinuousLinearMap.adjoint (J x).toContinuousLinearMap) (dl (γ, h)) h' =
      if (f x, ψ (f x) * h') = (γ, h) then (1 : ℂ) else 0 := by
    intro x γ h h'
    rw [← inner_dl, ContinuousLinearMap.adjoint_inner_right]
    change ⟪J x (dl h'), _⟫_ℂ = _
    rw [hJ, inner_dl, dl_apply]
    split_ifs <;> rfl
  have ha0 : ∀ x γ h, γ ≠ f x →
      (ContinuousLinearMap.adjoint (J x).toContinuousLinearMap) (dl (γ, h)) = 0 := by
    intro x γ h hx
    refine lp.ext (funext fun h' => ?_)
    rw [ha, if_neg]
    · rfl
    · intro hh
      exact hx (Prod.ext_iff.1 hh).1.symm
  have ha1 : ∀ x h, (ContinuousLinearMap.adjoint (J x).toContinuousLinearMap) (dl (f x, h)) =
      dl ((ψ (f x))⁻¹ * h) := by
    intro x h
    refine lp.ext (funext fun h' => ?_)
    rw [ha, dl_apply]
    simp only [Prod.mk.injEq, true_and, eq_inv_mul_iff_mul_eq]
  refine ⟨fun y x => (J y).toContinuousLinearMap ∘L
    ContinuousLinearMap.adjoint (J x).toContinuousLinearMap, ?_, ?_, ?_, ?_⟩
  · intro y x
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
  · intro y x x' h hx
    rw [ContinuousLinearMap.comp_apply, ha0 x _ h (fun hh => hx (hf hh)), map_zero]
  · intro y x h
    rw [ContinuousLinearMap.comp_apply, ha1]
    change J y _ = _
    rw [hJ, map_mul, map_inv, mul_assoc]
  · intro y x γ h hγ
    rw [ContinuousLinearMap.comp_apply, ha0 x _ h (fun hh => hγ ⟨x, hh.symm⟩), map_zero]

theorem exists_hom {V Γ H : Type*} [Fintype V] [Group Γ] [Group H] (f : V → Γ)
    (hf : Function.Injective f) (ψ : Γ →* H) :
    ∃ Φ : Operators V →⋆ₙₐ[ℂ] Operators (Γ × H),
      (∀ b x h, Φ b (dl (f x, h)) = ∑ y, b (dl x) y • dl (f y, ψ (f y * (f x)⁻¹) * h)) ∧
      (∀ b γ h, γ ∉ Set.range f → Φ b (dl (γ, h)) = 0) := by
  classical
  obtain ⟨E, hs, h0, h1, h2⟩ := exists_mu (H := H) f hf ψ
  set F : Operators V → Operators (Γ × H) := fun b => ∑ x, ∑ y, b (dl x) y • E y x with hF
  have hF1 : ∀ b x h, F b (dl (f x, h)) = ∑ y, b (dl x) y • dl (f y, ψ (f y * (f x)⁻¹) * h) := by
    intro b x h
    simp only [hF, sum_apply, smul_apply]
    rw [Finset.sum_eq_single x]
    · simp only [h1]
    · intro x' _ hx'
      refine Finset.sum_eq_zero (fun y _ => ?_)
      rw [h0 y x' x h (Ne.symm hx'), smul_zero]
    · simp
  have hF2 : ∀ b γ h, γ ∉ Set.range f → F b (dl (γ, h)) = 0 := by
    intro b γ h hγ
    simp only [hF, sum_apply, smul_apply, h2 _ _ γ h hγ,
      smul_zero, Finset.sum_const_zero]
  have hext : ∀ S T : Operators (Γ × H), (∀ x h, S (dl (f x, h)) = T (dl (f x, h))) →
      (∀ γ h, γ ∉ Set.range f → S (dl (γ, h)) = T (dl (γ, h))) → S = T := by
    intro S T h3 h4
    refine ext_dl ?_
    rintro ⟨γ, h⟩
    by_cases hγ : γ ∈ Set.range f
    · obtain ⟨x, rfl⟩ := hγ
      exact h3 x h
    · exact h4 γ h hγ
  refine ⟨{ toFun := F
            map_smul' := ?_
            map_zero' := ?_
            map_add' := ?_
            map_mul' := ?_
            map_star' := ?_ }, hF1, hF2⟩
  · intro z b
    simp only [hF, smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_assoc,
      Finset.smul_sum, MonoidHom.id_apply]
  · simp [hF]
  · intro b c
    simp only [hF, add_apply, lp.coeFn_add, Pi.add_apply, add_smul,
      Finset.sum_add_distrib]
  · intro b c
    refine hext _ _ (fun x h => ?_) (fun γ h hγ => ?_)
    · rw [mul_apply_eq_comp, hF1, hF1, map_sum]
      simp only [map_smul, hF1, mul_apply_eq_comp, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [fin_expand b (c (dl x)) y, Finset.sum_smul]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      rw [← mul_assoc, ← map_mul, mul_assoc (f y), inv_mul_cancel_left]
    · rw [mul_apply_eq_comp, hF2 _ _ _ hγ, hF2 _ _ _ hγ, map_zero]
  · intro b
    simp only [hF, star_sum, star_smul, hs, star_entry]
    rw [Finset.sum_comm]
    rfl

theorem exists_units {V Γ H : Type*} [Fintype V] [Group Γ] [Group H] (f : V → Γ)
    (hf : Function.Injective f) (ψ : Γ →* H) (hψ : Function.Injective ψ) :
    ∃ Φ : Operators V →⋆ₙₐ[ℂ] Operators (Γ × H),
      (∀ b x h, Φ b (dl (f x, h)) = ∑ y, b (dl x) y • dl (f y, ψ (f y * (f x)⁻¹) * h)) ∧
      (∀ b γ h, γ ∉ Set.range f → Φ b (dl (γ, h)) = 0) ∧
      (∀ b ε, 0 ≤ ε → (∀ x y, ‖b (dl x) y‖ ≤ ε) → ∀ h h', ‖sl h h' (Φ b)‖ ≤ ε) ∧
      (∀ b, ‖∑ x, ∑ y, b (dl x) y‖ ≤ Fintype.card V * ‖Φ b‖) := by
  classical
  obtain ⟨Φ, h1, h2⟩ := exists_hom (H := H) f hf ψ
  refine ⟨Φ, h1, h2, ?_, ?_⟩
  · intro b ε hε hb h h'
    -- entries of the slice
    have e0 : ∀ γ γ', h ≠ ψ (γ' * γ⁻¹) * h' → sl h h' (Φ b) (dl γ) γ' = 0 := by
      intro γ γ' hne
      rw [sl_apply]
      by_cases hγ : γ ∈ Set.range f
      · obtain ⟨x, rfl⟩ := hγ
        rw [h1, lp.coeFn_sum, Finset.sum_apply]
        refine Finset.sum_eq_zero (fun y _ => ?_)
        rw [lp.coeFn_smul, Pi.smul_apply, dl_apply, if_neg, smul_zero]
        intro hh
        obtain ⟨rfl, hh2⟩ := Prod.ext_iff.1 hh
        exact hne hh2
      · rw [h2 _ _ _ hγ]
        rfl
    have e1 : ∀ γ γ', ‖sl h h' (Φ b) (dl γ) γ'‖ ≤ ε := by
      intro γ γ'
      rw [sl_apply]
      by_cases hγ : γ ∈ Set.range f
      · obtain ⟨x, rfl⟩ := hγ
        rw [h1, lp.coeFn_sum, Finset.sum_apply]
        by_cases hγ' : γ' ∈ Set.range f
        · obtain ⟨y, rfl⟩ := hγ'
          rw [Finset.sum_eq_single y]
          · rw [lp.coeFn_smul, Pi.smul_apply, dl_apply, smul_eq_mul]
            split_ifs
            · simpa using hb x y
            · simpa using hε
          · intro z _ hz
            rw [lp.coeFn_smul, Pi.smul_apply, dl_apply, if_neg, smul_zero]
            intro hh
            exact hz (hf (Prod.ext_iff.1 hh).1).symm
          · simp
        · rw [Finset.sum_eq_zero]
          · simpa using hε
          · intro z _
            rw [lp.coeFn_smul, Pi.smul_apply, dl_apply, if_neg, smul_zero]
            intro hh
            exact hγ' ⟨z, (Prod.ext_iff.1 hh).1.symm⟩
      · rw [h2 _ _ _ hγ]
        simpa using hε
    generalize sl h h' (Φ b) = T at e0 e1
    refine ContinuousLinearMap.opNorm_le_bound _ hε (fun ξ => ?_)
    by_cases hg : ∃ g, ψ g = h * h'⁻¹
    · obtain ⟨g, hg⟩ := hg
      have e2 : ∀ γ', (innerSL ℂ (dl γ')) ∘L T =
          (T (dl (g⁻¹ * γ')) γ') • innerSL ℂ (dl (g⁻¹ * γ')) := by
        intro γ'
        refine ext_dl (fun γ => ?_)
        rw [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
          innerSL_apply_apply, inner_dl, inner_dl, dl_apply]
        split_ifs with hh
        · rw [hh, smul_eq_mul, mul_one]
        · rw [smul_zero]
          refine e0 γ γ' (fun h3 => hh ?_)
          have h4 : ψ g = ψ (γ' * γ⁻¹) := by rw [hg, h3, mul_inv_cancel_right]
          rw [hψ h4]
          group
      have e3 : ‖T ξ‖ ≤ ‖(ε : ℂ) • lam g ξ‖ := by
        refine lp.norm_mono (by norm_num) (fun γ' => ?_)
        have h5 := congrArg (fun S : L2 Γ →L[ℂ] ℂ => S ξ) (e2 γ')
        simp only [ContinuousLinearMap.comp_apply, smul_apply,
          innerSL_apply_apply, inner_dl] at h5
        rw [h5, lp.coeFn_smul, Pi.smul_apply, lam_apply, norm_smul, norm_smul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [Complex.norm_real, Real.norm_of_nonneg hε]
        exact e1 _ _
      have e4 : ‖lam g ξ‖ = ‖ξ‖ := by
        rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ _ _ _ _ ξ, lam_inner]
      rwa [norm_smul, e4, Complex.norm_real, Real.norm_of_nonneg hε] at e3
    · have : T = 0 := by
        refine ext_mat (fun γ γ' => ?_)
        rw [e0]
        · rfl
        · intro h3
          exact hg ⟨γ' * γ⁻¹, by rw [h3, mul_inv_cancel_right]⟩
      rw [this]
      simp only [zero_apply, norm_zero]
      positivity
  · intro b
    set u : V → Γ × H := fun x => (f x, ψ (f x)) with hu
    have hinj : Function.Injective u := fun x y hxy => hf (Prod.ext_iff.1 hxy).1
    have ho : ∀ x y, ⟪dl (u x), dl (u y)⟫_ℂ = if x = y then (1 : ℂ) else 0 := by
      intro x y
      rw [inner_dl, dl_apply]
      simp only [hinj.eq_iff]
    have hv : ‖∑ x, dl (u x)‖ * ‖∑ x, dl (u x)‖ = Fintype.card V := by
      have h3 : ⟪∑ x, dl (u x), ∑ x, dl (u x)⟫_ℂ = (Fintype.card V : ℂ) := by
        rw [inner_sum]
        simp only [sum_inner, ho]
        simp
      rw [inner_self_eq_norm_sq_to_K] at h3
      rw [← sq]
      apply Complex.ofReal_injective
      rw [Complex.ofReal_pow, Complex.ofReal_natCast]
      exact h3
    have hi : ⟪∑ x, dl (u x), Φ b (∑ x, dl (u x))⟫_ℂ = ∑ x, ∑ y, b (dl x) y := by
      rw [map_sum, inner_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      have h3 : Φ b (dl (u x)) = ∑ y, b (dl x) y • dl (u y) := by
        rw [hu, h1]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [← map_mul, inv_mul_cancel_right]
      rw [h3, inner_sum]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [inner_smul_right, sum_inner]
      simp only [ho]
      simp
    rw [← hi, ← hv]
    calc _ ≤ ‖∑ x, dl (u x)‖ * ‖Φ b (∑ x, dl (u x))‖ := norm_inner_le_norm _ _
      _ ≤ ‖∑ x, dl (u x)‖ * (‖Φ b‖ * ‖∑ x, dl (u x)‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = _ := by ring

/-! ## Realizing the projections by lamp characters

Average over all lamp configurations in a finite set of coordinates with
weights from a fixed character. On each basis vector, multiplication by
a fixed group element eventually intertwines exactly. The same averages
with an extra group coordinate give compatible product representations. -/

theorem rel_of_dl {κ ι F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {V : κ → L2 ι →ₗᵢ[ℂ] F} {l : Filter κ} {a : F →L[ℂ] F} {b : Operators ι}
    (h : ∀ i, Tendsto (fun k => a (V k (dl i)) - V k (b (dl i))) l (𝓝 0)) : Rel V l a b := by
  intro ξ
  let p : Submodule ℂ (L2 ι) :=
    { carrier := {ξ | Tendsto (fun k => a (V k ξ) - V k (b ξ)) l (𝓝 0)}
      zero_mem' := by simp; exact tendsto_const_nhds
      add_mem' := by
        intro x y hx hy
        have h1 := Tendsto.add hx hy
        rw [add_zero] at h1
        refine h1.congr fun k => ?_
        simp only [map_add]
        abel
      smul_mem' := by
        intro z x hx
        have h1 := Tendsto.const_smul hx z
        rw [smul_zero] at h1
        refine h1.congr fun k => ?_
        simp only [map_smul, smul_sub] }
  have hp : IsClosed (p : Set (L2 ι)) := by
    refine isClosed_of_closure_subset fun ξ hξ => ?_
    change Tendsto (fun k => a (V k ξ) - V k (b ξ)) l (𝓝 0)
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hM : 0 < ‖a‖ + ‖b‖ + 1 := by positivity
    obtain ⟨η, hη, hd⟩ := Metric.mem_closure_iff.1 hξ (ε / 2 / (‖a‖ + ‖b‖ + 1)) (by positivity)
    have hη' : Tendsto (fun k => a (V k η) - V k (b η)) l (𝓝 0) := hη
    filter_upwards [(Metric.tendsto_nhds.mp hη') (ε / 2) (half_pos hε)] with k hk
    rw [dist_zero_right] at hk ⊢
    have e : a (V k ξ) - V k (b ξ) =
        (a (V k η) - V k (b η)) + (a (V k (ξ - η)) - V k (b (ξ - η))) := by
      simp only [map_sub]
      abel
    have h1 : ‖a (V k (ξ - η))‖ ≤ ‖a‖ * ‖ξ - η‖ := by
      simpa only [LinearIsometry.norm_map] using a.le_opNorm (V k (ξ - η))
    have h2 : ‖V k (b (ξ - η))‖ ≤ ‖b‖ * ‖ξ - η‖ := by
      rw [LinearIsometry.norm_map]; exact b.le_opNorm _
    rw [dist_eq_norm, lt_div_iff₀ hM] at hd
    rw [e]
    have h4 := norm_add_le (a (V k η) - V k (b η)) (a (V k (ξ - η)) - V k (b (ξ - η)))
    have h5 := norm_sub_le (a (V k (ξ - η))) (V k (b (ξ - η)))
    have h6 := norm_nonneg (ξ - η)
    have h7 : ‖ξ - η‖ * (‖a‖ + ‖b‖ + 1) = ‖a‖ * ‖ξ - η‖ + ‖b‖ * ‖ξ - η‖ + ‖ξ - η‖ := by ring
    linarith
  exact dl_dense p hp h ξ

theorem avg_orth {K Y L : Type*} (j : L → Y → K)
    (hj : ∀ m m' y y', j m y = j m' y' → m = m' ∧ y = y') (χ : L → ℂ)
    (h1 : ∀ m, χ m = 1 ∨ χ m = -1) (F : Finset L) (hF : F.Nonempty) :
    Orthonormal ℂ (fun y => (((√(F.card : ℝ) : ℝ) : ℂ)⁻¹) •
      ∑ m ∈ F, χ m • (dl (j m y) : L2 K)) := by
  classical
  rw [orthonormal_iff_ite]
  intro y y'
  rw [inner_smul_left, inner_smul_right]
  by_cases h : y = y'
  · subst h
    rw [if_pos rfl]
    have ho : Orthonormal ℂ (fun m => (dl (j m y) : L2 K)) :=
      dl_orthonormal.comp (fun m => j m y) (fun m m' e => (hj _ _ _ _ e).1)
    rw [ho.inner_sum]
    have h0 : ∑ i ∈ F, (starRingEnd ℂ) (χ i) * χ i = (F.card : ℂ) := by
      rw [Finset.sum_congr rfl (g := fun _ => (1 : ℂ))]
      · simp
      · intro i _
        rcases h1 i with h | h <;> simp [h]
    rw [h0, map_inv₀, Complex.conj_ofReal]
    have hc : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
    have h2 : ((√(F.card : ℝ) : ℝ) : ℂ) * ((√(F.card : ℝ) : ℝ) : ℂ) = F.card := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc.le]
      simp
    have h3 : ((√(F.card : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hc).ne'
    rw [← h2, inv_mul_cancel_left₀ h3, inv_mul_cancel₀ h3]
  · rw [if_neg h]
    have h0 : ⟪∑ m ∈ F, χ m • (dl (j m y) : L2 K), ∑ m ∈ F, χ m • (dl (j m y') : L2 K)⟫_ℂ = 0 := by
      rw [sum_inner]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [inner_sum]
      refine Finset.sum_eq_zero fun m' _ => ?_
      rw [inner_smul_left, inner_smul_right, inner_dl, dl_apply, if_neg]
      · simp
      · exact fun e => h (hj _ _ _ _ e).2
    rw [h0]
    simp

theorem avg_rep {K Y L κ : Type*} [Group K] [Group L] (j : L → Y → K)
    (hj : ∀ m m' y y', j m y = j m' y' → m = m' ∧ y = y') (χ : L → ℂ)
    (h1 : ∀ m, χ m = 1 ∨ χ m = -1) (hm : ∀ m n, χ (m * n) = χ m * χ n)
    (F : κ → Finset L) (hF : ∀ k, (F k).Nonempty) (l : Filter κ) [l.NeBot]
    (hl : ∀ t : L, ∀ᶠ k in l, ∀ m ∈ F k, t * m ∈ F k)
    (τ : K → Y → L) (q : K → Y → Y) (hq : ∀ g, Function.Injective (q g))
    (hg : ∀ g m y, g * j m y = j (τ g y * m) (q g y)) :
    ∃ ρ : reducedGroupAlgebra K →⋆ₐ[ℂ] Operators Y, (∀ a, ‖ρ a‖ ≤ ‖a‖) ∧
      ∀ g y, ρ ⟨lam g, lam_mem g⟩ (dl y) = χ (τ g y) • dl (q g y) := by
  choose V hV using fun k => exists_isom _ (avg_orth j hj χ h1 (F k) (hF k))
  have hb : ∀ g, ∃ b : Operators Y, ∀ y, b (dl y) = χ (τ g y) • dl (q g y) := by
    intro g
    have ho : Orthonormal ℂ (fun y => χ (τ g y) • (dl (q g y) : L2 Y)) := by
      classical
      rw [orthonormal_iff_ite]
      intro y y'
      rw [inner_smul_left, inner_smul_right, inner_dl, dl_apply]
      by_cases h : y = y'
      · subst h
        rcases h1 (τ g y) with h | h <;> simp [h]
      · rw [if_neg h, if_neg (fun e => h (hq g e))]
        simp
    obtain ⟨U, hU⟩ := exists_isom _ ho
    exact ⟨U.toContinuousLinearMap, hU⟩
  choose b hb using hb
  have hR : ∀ g, Rel V l (lam g) (b g) := by
    intro g
    refine rel_of_dl fun y => ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hl (τ g y), hl (τ g y)⁻¹] with k hk hk'
    symm
    rw [sub_eq_zero, hb, map_smul, hV, hV, map_smul, smul_comm, map_sum]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_bij' (fun m _ => τ g y * m) (fun m _ => (τ g y)⁻¹ * m) hk hk' (by simp)
      (by simp) fun m _ => ?_
    rw [map_smul, lam_dl, hg, smul_smul, hm, ← mul_assoc]
    rcases h1 (τ g y) with h | h <;> simp [h]
  obtain ⟨ρ, hρ⟩ := exists_rep V l fun g => ⟨_, hR g⟩
  refine ⟨ρ, fun a => (hρ a).norm_le, fun g y => ?_⟩
  rw [(hρ ⟨lam g, lam_mem g⟩).uniq (hR g), hb]

open Classical in
theorem lamp_chi {P : Type*} (D : Set P) : ∃ χ : Multiplicative (P →₀ ZMod 2) → ℂ,
    (∀ m, χ m = 1 ∨ χ m = -1) ∧ (∀ m n, χ (m * n) = χ m * χ n) ∧ χ 1 = 1 ∧
    ∀ p, χ (Multiplicative.ofAdd (Finsupp.single p 1)) = if p ∈ D then -1 else 1 := by
  let s : (P →₀ ZMod 2) →+ ZMod 2 :=
    Finsupp.liftAddHom (fun p => if p ∈ D then AddMonoidHom.id (ZMod 2) else 0)
  have key : ∀ a b : ZMod 2, (if a + b = 0 then (1 : ℂ) else -1) =
      (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) := by
    intro a b
    have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;> simp [h2]
  refine ⟨fun m => if s m.toAdd = 0 then 1 else -1, fun m => ?_, fun m n => ?_, ?_, fun p => ?_⟩
  · by_cases h : s m.toAdd = 0
    · left; exact if_pos h
    · right; exact if_neg h
  · change (if s (m.toAdd + n.toAdd) = 0 then (1 : ℂ) else -1) = _
    rw [map_add, key]
  · change (if s 0 = 0 then (1 : ℂ) else -1) = _
    rw [map_zero, if_pos rfl]
  · change (if s (Finsupp.single p 1) = 0 then (1 : ℂ) else -1) = _
    rw [Finsupp.liftAddHom_apply_single]
    by_cases h : p ∈ D <;> simp [h]

theorem lamp_F (P : Type*) : ∃ F : Finset P → Finset (Multiplicative (P →₀ ZMod 2)),
    (∀ S, (F S).Nonempty) ∧ ∀ t, ∀ᶠ S in atTop, ∀ m ∈ F S, t * m ∈ F S := by
  classical
  let F : Finset P → Finset (Multiplicative (P →₀ ZMod 2)) := fun S =>
    (S.finsupp fun _ => Finset.univ).map Multiplicative.ofAdd.toEmbedding
  have hmem : ∀ S m, m ∈ F S ↔ m.toAdd.support ⊆ S := by
    intro S m
    simp only [F, Finset.mem_map_equiv, Finset.mem_finsupp_iff, Finset.mem_univ, implies_true,
      and_true]
    rfl
  refine ⟨F, fun S => ⟨1, (hmem _ _).2 (by simp)⟩, fun t => ?_⟩
  filter_upwards [eventually_ge_atTop t.toAdd.support] with S hS m hm
  rw [hmem] at hm ⊢
  exact Finsupp.support_add.trans (Finset.union_subset hS hm)

theorem lampAct_inv {C Γ : Type} [Group Γ] (a : Γ) (c : C) :
    (lampAct C Γ a)⁻¹ (Multiplicative.ofAdd (Finsupp.single ((1 : Γ), c) (1 : ZMod 2))) =
      Multiplicative.ofAdd (Finsupp.single (a⁻¹, c) (1 : ZMod 2)) := by
  rw [← map_inv]
  change Multiplicative.ofAdd (Finsupp.equivMapDomain
    ((Equiv.mulLeft a⁻¹).prodCongr (Equiv.refl C)) (Finsupp.single ((1 : Γ), c) (1 : ZMod 2))) = _
  rw [Finsupp.equivMapDomain_single]
  simp

set_option maxHeartbeats 1000000 in
open Classical in
theorem reps_one {C Γ : Type} [Group Γ] (E : Set (Γ × C))
    {G H : Type*} [Group G] [Group H] (e : G ≃* LG C Γ) :
    ∃ (ρ : reducedGroupAlgebra G →⋆ₐ[ℂ] Operators Γ)
      (ρ' : reducedGroupAlgebra (G × H) →⋆ₐ[ℂ] Operators (Γ × H)),
      (∀ c h h', sl h h' (ρ' c) = ρ ⟨sl h h' c.1, sl_mem h h' c.2⟩) ∧
      (∀ γ k a h, ρ' ⟨lam (e.symm (SemidirectProduct.inr γ), k), lam_mem _⟩ (dl (a, h)) =
        dl (γ * a, k * h)) ∧
      (∀ c a h, ρ' ⟨lam (e.symm (lampAt c), 1), lam_mem _⟩ (dl (a, h)) =
        (if (a, c) ∈ E then (-1 : ℂ) else 1) • dl (a, h)) := by
  obtain ⟨χ, h1, hm, hone, hs⟩ := lamp_chi {p : Γ × C | (p.1⁻¹, p.2) ∈ E}
  obtain ⟨F, hF, hF'⟩ := lamp_F (Γ × C)
  let j : Lamp C Γ → Γ → G := fun m a => e.symm ⟨lampAct C Γ a m, a⟩
  let t : G → Γ → Lamp C Γ := fun g a => (lampAct C Γ ((e g).right * a))⁻¹ (e g).left
  have hinj : ∀ m m' a a', j m a = j m' a' → m = m' ∧ a = a' := by
    intro m m' a a' h
    have h := e.symm.injective h
    have h2 : a = a' := congrArg SemidirectProduct.right h
    subst h2
    have h3 : lampAct C Γ a m = lampAct C Γ a m' := congrArg SemidirectProduct.left h
    exact ⟨(lampAct C Γ a).injective h3, rfl⟩
  have hmul : ∀ g m a, g * j m a = j (t g a * m) ((e g).right * a) := by
    intro g m a
    apply e.injective
    simp only [j]
    rw [map_mul, e.apply_symm_apply, e.apply_symm_apply]
    refine SemidirectProduct.ext ?_ rfl
    simp only [t]
    rw [SemidirectProduct.mul_left, map_mul, MulAut.apply_inv_self, map_mul, MulAut.mul_apply]
  obtain ⟨ρ, hc, hρ⟩ := avg_rep j hinj χ h1 hm F hF atTop hF' t (fun g a => (e g).right * a)
    (fun g => mul_right_injective _) hmul
  obtain ⟨ρ', hc', hρ'⟩ := avg_rep (K := G × H) (Y := Γ × H) (fun m y => (j m y.1, y.2))
    (by
      rintro m m' ⟨a, h⟩ ⟨a', h'⟩ he
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 he
      obtain ⟨e3, e4⟩ := hinj _ _ _ _ e1
      exact ⟨e3, Prod.ext e4 e2⟩) χ h1 hm F hF atTop hF' (fun g y => t g.1 y.1)
    (fun g y => ((e g.1).right * y.1, g.2 * y.2))
    (by
      rintro g ⟨a, h⟩ ⟨a', h'⟩ he
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 he
      exact Prod.ext (mul_right_injective _ e1) (mul_right_injective _ e2))
    (by
      rintro ⟨g, k⟩ m ⟨a, h⟩
      exact Prod.ext (hmul g m a) rfl)
  have cρ : Continuous ρ := AddMonoidHomClass.continuous_of_bound ρ 1
    (fun a => (hc a).trans_eq (one_mul _).symm)
  have cρ' : Continuous ρ' := AddMonoidHomClass.continuous_of_bound ρ' 1
    (fun a => (hc' a).trans_eq (one_mul _).symm)
  refine ⟨ρ, ρ', fun c h h' => ?_, fun γ k a h => ?_, fun c a h => ?_⟩
  · have key : ∀ c ∈ reducedGroupAlgebra (G × H), ∃ hc : c ∈ reducedGroupAlgebra (G × H),
        sl h h' (ρ' ⟨c, hc⟩) = ρ ⟨sl h h' c, sl_mem h h' hc⟩ := by
      refine red_ind (P := fun c => ∃ hc : c ∈ reducedGroupAlgebra (G × H),
        sl h h' (ρ' ⟨c, hc⟩) = ρ ⟨sl h h' c, sl_mem h h' hc⟩) ?_ ?_ ?_ ?_
      · have h0 : IsClosed {c : reducedGroupAlgebra (G × H) |
            sl h h' (ρ' c) = ρ ⟨sl h h' c.1, sl_mem h h' c.2⟩} :=
          isClosed_eq ((sl_cont h h').comp cρ')
            (cρ.comp (((sl_cont h h').comp continuous_subtype_val).subtype_mk _))
        have h2 := red_closed.isClosedEmbedding_subtypeVal.isClosedMap _ h0
        convert h2 using 1
        ext c
        constructor
        · rintro ⟨hc, h⟩
          exact ⟨⟨c, hc⟩, h, rfl⟩
        · rintro ⟨⟨c, hc⟩, h, rfl⟩
          exact ⟨hc, h⟩
      · rintro ⟨g, k⟩
        refine ⟨lam_mem _, ext_mat fun a b => ?_⟩
        have e1 : (⟨sl h h' (lam (g, k)), sl_mem h h' (lam_mem _)⟩ : reducedGroupAlgebra G) =
            if h = k * h' then ⟨lam g, lam_mem g⟩ else 0 :=
          Subtype.ext ((sl_lam h h' g k).trans (by split_ifs <;> rfl))
        rw [e1, sl_apply, hρ', lp.coeFn_smul, Pi.smul_apply, dl_apply]
        by_cases hh : h = k * h'
        · rw [if_pos hh, hρ, lp.coeFn_smul, Pi.smul_apply, dl_apply]
          simp [hh]
        · rw [if_neg hh, if_neg, map_zero]
          · simp
          · intro he
            exact hh (Prod.ext_iff.1 he).2
      · rintro a b ⟨ha, ea⟩ ⟨hb, eb⟩
        refine ⟨add_mem ha hb, ?_⟩
        have e1 : (⟨a + b, add_mem ha hb⟩ : reducedGroupAlgebra (G × H)) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
        have e2 : (⟨sl h h' (a + b), sl_mem h h' (add_mem ha hb)⟩ : reducedGroupAlgebra G) =
          ⟨sl h h' a, sl_mem h h' ha⟩ + ⟨sl h h' b, sl_mem h h' hb⟩ := Subtype.ext (sl_add _ _ _ _)
        rw [e1, e2, map_add, map_add, sl_add, ea, eb]
      · rintro z a ⟨ha, ea⟩
        refine ⟨SMulMemClass.smul_mem z ha, ?_⟩
        have e1 : (⟨z • a, SMulMemClass.smul_mem z ha⟩ : reducedGroupAlgebra (G × H)) =
          z • ⟨a, ha⟩ := rfl
        have e2 : (⟨sl h h' (z • a), sl_mem h h' (SMulMemClass.smul_mem z ha)⟩ :
          reducedGroupAlgebra G) = z • ⟨sl h h' a, sl_mem h h' ha⟩ := Subtype.ext (sl_smul _ _ _ _)
        rw [e1, e2, map_smul, map_smul, sl_smul, ea]
    obtain ⟨_, heq⟩ := key c.1 c.2
    exact heq
  · rw [hρ']
    simp only [t, MulEquiv.apply_symm_apply, SemidirectProduct.left_inr,
      SemidirectProduct.right_inr, map_one, hone, one_smul]
  · rw [hρ']
    simp only [t, MulEquiv.apply_symm_apply, lampAt, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, one_mul, lampAct_inv, hs, Set.mem_ofPred_eq, inv_inv]

open Classical in
theorem exists_reps {C Γ : Type} [Finite C] [Group Γ] (E : ℕ → Set (Γ × C))
    {G H : Type*} [Group G] [Group H] (e : G ≃* LG C Γ) :
    ∃ (ρ : ℕ → reducedGroupAlgebra G →⋆ₐ[ℂ] Operators Γ)
      (ρ' : ℕ → reducedGroupAlgebra (G × H) →⋆ₐ[ℂ] Operators (Γ × H)),
      (∀ n c h h', sl h h' (ρ' n c) = ρ n ⟨sl h h' c.1, sl_mem h h' c.2⟩) ∧
      (∀ n γ k a h, ρ' n ⟨lam (e.symm (SemidirectProduct.inr γ), k), lam_mem _⟩ (dl (a, h)) =
        dl (γ * a, k * h)) ∧
      (∀ n c a h, ρ' n ⟨lam (e.symm (lampAt c), 1), lam_mem _⟩ (dl (a, h)) =
        (if (a, c) ∈ E n then (-1 : ℂ) else 1) • dl (a, h)) := by
  choose ρ ρ' h1 h2 h3 using fun n => reps_one (H := H) (E n) e
  exact ⟨ρ, ρ', h1, h2, h3⟩

/-! ## Separating a closed ideal from the sum of its product ideals

To test membership in the vanishing ideal of the first factor it suffices,
for a simple tensor with nonzero second factor, to take one nonzero matrix
coefficient of that factor. An amplification estimate then controls the
whole tensor. Closedness passes this argument to the required sum. -/

theorem w_app {ι κ Z : Type*} (E : κ × ι ≃ Z) (k : κ) (w : L2 ι →ₗᵢ[ℂ] L2 Z)
    (hw : ∀ i, w (dl i) = dl (E (k, i))) (k' : κ) (i : ι) (ξ : L2 ι) [Decidable (k = k')] :
    w ξ (E (k', i)) = if k = k' then ξ i else 0 := by
  classical
  have h : (innerSL ℂ (dl (E (k', i)))).comp w.toContinuousLinearMap =
      if k = k' then innerSL ℂ (dl i) else 0 := ext_dl fun i' => by
    rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_dl]
    change w (dl i') (E (k', i)) = _
    rw [hw, dl_apply]
    by_cases hk : k = k'
    · subst hk
      rw [if_pos rfl, innerSL_apply_apply, inner_dl, dl_apply]
      simp
    · rw [if_neg hk, if_neg]
      · rfl
      · intro he
        exact hk (Prod.ext_iff.1 (E.injective he)).1.symm
  have h2 := congrArg (fun f => f ξ) h
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_dl] at h2
  refine Eq.trans h2 ?_
  split_ifs
  · rw [innerSL_apply_apply, inner_dl]
  · rfl

theorem ampl {ι κ Z : Type*} (E : κ × ι ≃ Z) (w : κ → L2 ι →ₗᵢ[ℂ] L2 Z)
    (hw : ∀ k i, w k (dl i) = dl (E (k, i))) (T : Operators ι) :
    ∃ T' : Operators Z, (∀ k i, T' (dl (E (k, i))) = w k (T (dl i))) ∧ ‖T'‖ ≤ 2 * ‖T‖ := by
  classical
  have horth : ∀ u : unitary (Operators ι), ∃ U : L2 Z →ₗᵢ[ℂ] L2 Z,
      ∀ k i, U (dl (E (k, i))) = w k ((u : Operators ι) (dl i)) := by
    intro u
    have ho : Orthonormal ℂ
        (fun z => w (E.symm z).1 ((u : Operators ι) (dl (E.symm z).2))) := by
      rw [orthonormal_iff_ite]
      intro z z'
      obtain ⟨⟨k, i⟩, rfl⟩ := E.surjective z
      obtain ⟨⟨k', i'⟩, rfl⟩ := E.surjective z'
      simp only [E.symm_apply_apply]
      by_cases h : k = k'
      · subst h
        rw [(w k).inner_map_map, ContinuousLinearMap.inner_map_map_of_mem_unitary u.2, inner_dl,
          dl_apply]
        simp
      · rw [if_neg (fun he => h (Prod.ext_iff.1 (E.injective he)).1), lp.inner_eq_tsum]
        refine (tsum_congr fun z => ?_).trans tsum_zero
        obtain ⟨⟨k'', i''⟩, rfl⟩ := E.surjective z
        rw [w_app E k _ (hw k), w_app E k' _ (hw k')]
        by_cases h1 : k = k''
        · have h2 : k' ≠ k'' := fun e => h (h1.trans e.symm)
          rw [if_neg h2, inner_zero_right]
        · rw [if_neg h1, inner_zero_left]
    obtain ⟨U, hU⟩ := exists_isom _ ho
    exact ⟨U, fun k i => by rw [hU]; simp only [E.symm_apply_apply]⟩
  obtain ⟨u, c, hT, hc⟩ := CStarAlgebra.exists_sum_four_unitary T
  choose U hU using horth
  refine ⟨∑ i, c i • (U (u i)).toContinuousLinearMap, fun k i => ?_, ?_⟩
  · have h0 : T (dl i) = ∑ n, c n • (u n : Operators ι) (dl i) := by
      conv_lhs => rw [hT]
      simp
    rw [h0, map_sum, sum_apply]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_smul, ← hU]
    rfl
  · have h0 : ∀ i, ‖c i • (U (u i)).toContinuousLinearMap‖ ≤ ‖T‖ / 2 := fun i => by
      rw [norm_smul]
      have := mul_le_mul (hc i) (LinearIsometry.norm_toContinuousLinearMap_le (U (u i)))
        (norm_nonneg _) (by positivity)
      rwa [mul_one] at this
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => h0 i).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    apply le_of_eq
    push_cast
    ring

theorem tensor_norm {Y H : Type*} (a : Operators Y) (b : Operators H) (d : Operators (Y × H))
    (hd : ∀ h h', sl h h' d = b (dl h') h • a) : ‖d‖ ≤ 4 * (‖a‖ * ‖b‖) := by
  classical
  choose w1 hw1 using fun h : H => W_aux (Y := Y) h
  choose w2 hw2 using fun y : Y => exists_isom (fun h : H => (dl (y, h) : L2 (Y × H)))
    (dl_orthonormal.comp (fun h : H => (y, h)) fun _ _ h => (Prod.ext_iff.1 h).2)
  obtain ⟨A, hA, hA'⟩ := ampl (Equiv.prodComm H Y) w1 hw1 a
  obtain ⟨B, hB, hB'⟩ := ampl (Equiv.refl (Y × H)) w2 hw2 b
  have hdAB : d = A * B := by
    refine ext_mat fun p r => ?_
    obtain ⟨y', h'⟩ := p
    obtain ⟨y, h⟩ := r
    rw [← sl_apply, hd, mul_apply_eq_comp]
    have e1 : B (dl (y', h')) = w2 y' (b (dl h')) := hB y' h'
    rw [e1]
    have key : (innerSL ℂ (dl (y, h))).comp (A.comp (w2 y').toContinuousLinearMap) =
        (a (dl y') y) • innerSL ℂ (dl h) := ext_dl fun h'' => by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        inner_dl]
      change A (w2 y' (dl h'')) (y, h) = a (dl y') y • ⟪dl h, dl h''⟫_ℂ
      have e2 : A (dl (y', h'')) = w1 h'' (a (dl y')) := hA h'' y'
      have e3 := w_app (Equiv.prodComm H Y) h'' (w1 h'') (hw1 h'') h y (a (dl y'))
      rw [hw2, e2, inner_dl, dl_apply]
      refine Eq.trans e3 ?_
      by_cases hh : h'' = h
      · simp [hh]
      · rw [if_neg hh, if_neg (Ne.symm hh), smul_zero]
    have h2 := congrArg (fun f => f (b (dl h'))) key
    have h3 : A (w2 y' (b (dl h'))) (y, h) = a (dl y') y * b (dl h') h := by
      rw [← inner_dl, ← inner_dl h]
      exact h2
    rw [h3, mul_comm]
    rfl
  rw [hdAB]
  refine (norm_mul_le _ _).trans ?_
  have := mul_le_mul hA' hB' (norm_nonneg _) (by positivity)
  linarith

theorem rep_norm {G Y : Type*} [Group G] (ρ : reducedGroupAlgebra G →⋆ₐ[ℂ] Operators Y)
    (a : reducedGroupAlgebra G) : ‖ρ a‖ ≤ ‖a‖ := by
  have : IsClosed (reducedGroupAlgebra G : Set (Operators G)) := red_closed
  exact NonUnitalStarAlgHom.norm_apply_le ρ a

theorem null_closed {G Y : Type*} [Group G] (ρ : ℕ → reducedGroupAlgebra G →⋆ₐ[ℂ] Operators Y) :
    IsClosed {a | Tendsto (fun n => ‖ρ n a‖) atTop (𝓝 0)} := by
  refine isClosed_of_closure_subset fun a ha => ?_
  change Tendsto (fun n => ‖ρ n a‖) atTop (𝓝 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨b, hb, hd⟩ := Metric.mem_closure_iff.1 ha (ε / 2) (half_pos hε)
  have hb' : Tendsto (fun n => ‖ρ n b‖) atTop (𝓝 0) := hb
  filter_upwards [(Metric.tendsto_nhds.mp hb') (ε / 2) (half_pos hε)] with n hn
  rw [Real.dist_eq, sub_zero, abs_norm] at hn ⊢
  have e : ρ n a = ρ n b + ρ n (a - b) := by rw [← map_add]; congr 1; abel
  rw [dist_eq_norm] at hd
  have h1 := rep_norm (ρ n) (a - b)
  have h2 := norm_add_le (ρ n b) (ρ n (a - b))
  rw [e]
  linarith

set_option maxHeartbeats 1000000 in
theorem not_F {G H Y : Type*} [Group G] [Group H]
    (ρ : ℕ → reducedGroupAlgebra G →⋆ₐ[ℂ] Operators Y)
    (ρ' : ℕ → reducedGroupAlgebra (G × H) →⋆ₐ[ℂ] Operators (Y × H))
    (hρ : ∀ n c h h', sl h h' (ρ' n c) = ρ n ⟨sl h h' c.1, sl_mem h h' c.2⟩)
    (x : reducedGroupAlgebra (G × H))
    (hx : ∀ h h', Tendsto (fun n => ‖ρ n ⟨sl h h' x.1, sl_mem h h' x.2⟩‖) atTop (𝓝 0))
    (hx' : ¬ Tendsto (fun n => ‖ρ' n x‖) atTop (𝓝 0)) :
    ¬ HasTomiyamaF G H ∧ ¬ IsReducedCSimple G := by
  let N : Set (reducedGroupAlgebra G) := {a | Tendsto (fun n => ‖ρ n a‖) atTop (𝓝 0)}
  have hN0 : (0 : reducedGroupAlgebra G) ∈ N := by simp [N]
  have hNadd : ∀ {a b}, a ∈ N → b ∈ N → a + b ∈ N := by
    intro a b ha hb
    have h1 := Tendsto.add ha hb
    rw [add_zero] at h1
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun n => by rw [map_add]; exact norm_add_le _ _) h1
  have hNneg : ∀ {a}, a ∈ N → -a ∈ N := by
    intro a ha
    refine Tendsto.congr (fun n => ?_) ha
    rw [map_neg, norm_neg]
  have hNl : ∀ {a b}, b ∈ N → a * b ∈ N := by
    intro a b hb
    have h1 := Tendsto.const_mul ‖a‖ hb
    rw [mul_zero] at h1
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h1
    rw [map_mul]
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (rep_norm _ _) (norm_nonneg _))
  have hNr : ∀ {a b}, a ∈ N → a * b ∈ N := by
    intro a b ha
    have h1 := Tendsto.mul_const ‖b‖ ha
    rw [zero_mul] at h1
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h1
    rw [map_mul]
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (rep_norm _ _) (norm_nonneg _))
  let I : TwoSidedIdeal (reducedGroupAlgebra G) := TwoSidedIdeal.mk' N hN0 hNadd hNneg hNl hNr
  have hI : ∀ a, a ∈ I ↔ Tendsto (fun n => ‖ρ n a‖) atTop (𝓝 0) := fun a =>
    TwoSidedIdeal.mem_mk' N hN0 hNadd hNneg hNl hNr a
  have hIc : IsClosed (I : Set (reducedGroupAlgebra G)) := by
    have h1 : (I : Set (reducedGroupAlgebra G)) = N := Set.ext hI
    rw [h1]
    exact null_closed ρ
  constructor
  · intro hT
    obtain ⟨K, hKc, hK⟩ := exists_K (H := H) I hIc
    have h1 := hT K hKc
    have hxK : x ∈ (K : Set (reducedGroupAlgebra (G × H))) :=
      (hK x).2 fun h h' => (hI _).2 (hx h h')
    let D : Submodule ℂ (reducedGroupAlgebra (G × H)) :=
      { carrier := {c | Tendsto (fun n => ‖ρ' n c‖) atTop (𝓝 0)}
        zero_mem' := by simp
        add_mem' := by
          intro a b ha hb
          have h1 := Tendsto.add ha hb
          rw [add_zero] at h1
          exact squeeze_zero (fun _ => norm_nonneg _)
            (fun n => by rw [map_add]; exact norm_add_le _ _) h1
        smul_mem' := by
          intro z a ha
          have h1 := Tendsto.const_mul ‖z‖ ha
          rw [mul_zero] at h1
          refine h1.congr fun n => ?_
          rw [map_smul, norm_smul] }
    have hD : IsClosed (D : Set (reducedGroupAlgebra (G × H))) := null_closed ρ'
    rw [h1] at hxK
    refine hx' (closure_minimal ?_ hD hxK)
    refine SetLike.coe_subset_coe.2 (sSup_le ?_)
    rintro M ⟨I', J, _, _, rfl, hM⟩
    refine Submodule.topologicalClosure_minimal _ ?_ hD
    rw [Submodule.span_le]
    rintro c ⟨a, b, ha, hb, hc⟩
    have hcK : c ∈ K :=
      hM (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a, b, ha, hb, hc⟩))
    change Tendsto (fun n => ‖ρ' n c‖) atTop (𝓝 0)
    have hs : ∀ h h', (⟨sl h h' c.1, sl_mem h h' c.2⟩ : reducedGroupAlgebra G) =
        (b.1 (dl h') h) • a := fun h h' => Subtype.ext (sl_tensor hc h h')
    by_cases hb0 : b.1 = 0
    · have h0 : c = 0 := Subtype.ext (sl_ext fun h h' => by
        rw [sl_tensor hc, hb0]
        change (0 : ℂ) • a.1 = sl h h' (0 : Operators (G × H))
        rw [sl_zero, zero_smul])
      simp [h0]
    · obtain ⟨h, h', hz⟩ : ∃ h h', b.1 (dl h') h ≠ 0 := by
        by_contra hh
        push Not at hh
        exact hb0 (ext_mat fun i j => by rw [hh]; rfl)
      have h3 := (hI _).1 ((hK c).1 hcK h h')
      simp only [hs, map_smul, norm_smul] at h3
      have h4 : Tendsto (fun n => ‖ρ n a‖) atTop (𝓝 0) := by
        have h5 := h3.const_mul ‖b.1 (dl h') h‖⁻¹
        rw [mul_zero] at h5
        refine h5.congr fun n => ?_
        rw [inv_mul_cancel_left₀ (norm_ne_zero_iff.2 hz)]
      have h6 := (h4.mul_const ‖b.1‖).const_mul 4
      rw [zero_mul, mul_zero] at h6
      exact squeeze_zero (fun _ => norm_nonneg _) (fun n => tensor_norm (ρ n a) b.1 (ρ' n c)
        fun h h' => by rw [hρ, hs, map_smul]) h6
  · intro hS
    rcases hS I hIc with h | h
    · have h0 : x = 0 := Subtype.ext (sl_ext fun k k' => by
        have h1 := (hI _).2 (hx k k')
        rw [h, TwoSidedIdeal.mem_bot] at h1
        have h2 := congrArg Subtype.val h1
        change sl k k' x.1 = sl k k' (0 : Operators (G × H))
        rw [sl_zero]
        exact h2)
      exact hx' (by simp [h0])
    · have h1 := (hI 1).1 (by rw [h]; exact TwoSidedIdeal.mem_top _)
      simp only [map_one] at h1
      have h2 : (1 : Operators Y) = 0 :=
        norm_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h1)
      have h3 : ∀ n, ρ' n x = 0 := fun n => sl_ext fun k k' => by
        rw [sl_zero, ← one_mul (sl k k' (ρ' n x)), h2, zero_mul]
      exact hx' (by simp [h3])

/-! ## A single witness for all representations -/

/- One element of the group algebra has the required spectral images in every
representation in which the original element becomes self-adjoint. -/
set_option maxHeartbeats 600000 in
theorem cut_element {D Y : Type*} [Group D] (T : reducedGroupAlgebra D) :
    ∃ x : reducedGroupAlgebra D, ∀ ρ : reducedGroupAlgebra D →⋆ₐ[ℂ] Operators Y,
      IsSelfAdjoint (ρ T) → ρ x = cfcₙ phi (ρ T) := by
  have : IsClosed (reducedGroupAlgebra D : Set (Operators D)) := red_closed
  let S : reducedGroupAlgebra D := (2 : ℂ)⁻¹ • (T + star T)
  have hS : IsSelfAdjoint S := by
    unfold S IsSelfAdjoint
    rw [star_smul, star_add, star_star, add_comm]
    simp
  refine ⟨cfc phi S, fun ρ hρ => ?_⟩
  have he : ρ S = ρ T := by
    unfold S
    rw [map_smul, map_add, map_star, hρ, ← two_smul ℂ, smul_smul,
      inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  have hcont : Continuous ρ := by
    have hl : LipschitzWith 1 ρ := by
      refine LipschitzWith.of_dist_le_mul fun a b => ?_
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul]
      exact NonUnitalStarAlgHom.norm_apply_le ρ _
    exact hl.continuous
  rw [ρ.map_cfc phi S phi_cont.continuousOn hcont (ha := hS.isStarNormal)
      (hφa := (hS.map ρ).isStarNormal), he,
    cfcₙ_eq_cfc (hf := phi_cont.continuousOn) (hf0 := phi_zero)]

theorem cut_map {V Y : Type*} (Φ : Operators V →⋆ₙₐ[ℂ] Operators Y)
    {A : Operators V} (hA : IsSelfAdjoint A) :
    cfcₙ phi (Φ A) = Φ (cfcₙ phi A) := by
  exact (Φ.map_cfcₙ phi A phi_cont.continuousOn phi_zero (ha := hA.isStarNormal)
    (hφa := (hA.map Φ).isStarNormal)).symm

def litEdges {C V Γ : Type*} (σ : C → V → V) (f : V → Γ) : Set (Γ × C) :=
  {p | ∃ x, f x = p.1 ∧ σ p.2 x ≠ x}

open Classical in
theorem count_entry {C V : Type*} [Fintype C] (σ : C → V → V) (x y : V) :
    (Set.ncard {c | σ c x ≠ x ∧ σ c x = y} : ℂ) =
      ∑ c, if σ c x ≠ x ∧ σ c x = y then (1 : ℂ) else 0 := by
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.sum_boole]

open Classical in
theorem switch_eval {Γ H : Type*} [Group Γ] [Group H]
    (U L : Operators (Γ × H)) (a b : Γ) (h k : H) (p : Prop)
    (hU : U (dl (a, h)) = dl (b, k))
    (hL : L (dl (a, h)) = (if p then (-1 : ℂ) else 1) • dl (a, h)) :
    (U * ((2 : ℂ)⁻¹ • (1 - L))) (dl (a, h)) =
      if p then dl (b, k) else 0 := by
  rw [mul_apply_eq_comp, smul_apply,
    sub_apply, one_apply_eq_self, hL]
  by_cases hp : p
  · rw [if_pos hp, if_pos hp, neg_one_smul, sub_neg_eq_add, ← two_smul ℂ, smul_smul,
      inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul, hU]
  · rw [if_neg hp, if_neg hp, one_smul, sub_self, smul_zero, map_zero]

open Classical in
set_option maxHeartbeats 600000 in
theorem switch_sum {C V Γ H : Type*} [Fintype C] [Fintype V] [Group Γ] [Group H]
    (σ : C → V → V) (f : V → Γ) (hf : Function.Injective f) (s : C → Γ)
    (hs : ∀ c x, σ c x ≠ x → f (σ c x) = s c * f x)
    (ψ : Γ →* H) (U L : C → Operators (Γ × H))
    (hU : ∀ c a h, U c (dl (a, h)) = dl (s c * a, ψ (s c) * h))
    (hL : ∀ c a h, L c (dl (a, h)) =
      (if (a, c) ∈ litEdges σ f then (-1 : ℂ) else 1) • dl (a, h))
    (A : Operators V)
    (hA : ∀ x y, A (dl x) y = (Set.ncard {c | σ c x ≠ x ∧ σ c x = y} : ℂ))
    (B : Operators (Γ × H))
    (hB : ∀ x h, B (dl (f x, h)) = ∑ y, A (dl x) y • dl (f y, ψ (f y * (f x)⁻¹) * h))
    (hB0 : ∀ a h, a ∉ Set.range f → B (dl (a, h)) = 0) :
    ∑ c, U c * ((2 : ℂ)⁻¹ • (1 - L c)) = B := by
  apply ext_dl
  rintro ⟨a, h⟩
  rw [sum_apply]
  have hu := fun c => switch_eval _ _ _ _ _ _ _ (hU c a h) (hL c a h)
  simp only [hu]
  by_cases ha : a ∈ Set.range f
  · obtain ⟨x, rfl⟩ := ha
    rw [hB]
    simp_rw [hA, count_entry, Finset.sum_smul]
    rw [Finset.sum_comm (α := C) (γ := V)]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hl : (f x, c) ∈ litEdges σ f ↔ σ c x ≠ x := by
      constructor
      · rintro ⟨y, he, hy⟩
        have hh : y = x := hf he
        exact hh ▸ hy
      · exact fun hx => ⟨x, rfl, hx⟩
    rw [Finset.sum_eq_single (σ c x)]
    · by_cases hx : σ c x ≠ x
      · rw [if_pos (hl.mpr hx), if_pos ⟨hx, rfl⟩, one_smul, hs c x hx, mul_inv_cancel_right]
      · rw [if_neg (mt hl.mp hx), if_neg (fun e => hx e.1), zero_smul]
    · intro y _ hy
      rw [if_neg (fun e => hy e.2.symm), zero_smul]
    · simp
  · rw [hB0 a h ha]
    refine Finset.sum_eq_zero fun c _ => ?_
    exact if_neg (fun ⟨x, hx, _⟩ => ha ⟨x, hx⟩)

/-- The constant vector tests the average degree. -/
theorem adj_total {C V : Type*} [Fintype C] [Fintype V] (σ : C → V → V) (A : Operators V)
    (hA : ∀ x y, A (dl x) y = (Set.ncard {c | σ c x ≠ x ∧ σ c x = y} : ℂ))
    (hd : 50 * Nat.card V ≤ ∑ᶠ x, Set.ncard {c | σ c x ≠ x}) :
    50 * (Fintype.card V : ℝ) ≤ (∑ x, ∑ y, A (dl x) y).re := by
  classical
  have hrow : ∀ x, ∑ y, A (dl x) y = (Set.ncard {c | σ c x ≠ x} : ℂ) := by
    intro x
    simp_rw [hA, count_entry]
    rw [Finset.sum_comm, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred,
      ← Finset.sum_boole]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single (σ c x)]
    · simp
    · intro y _ hy
      exact if_neg fun h => hy h.2.symm
    · simp
  simp only [hrow, Complex.re_sum, Complex.natCast_re]
  rw [Nat.card_eq_fintype_card, finsum_eq_sum_of_fintype] at hd
  exact_mod_cast hd

theorem large_cut {V : Type*} [Fintype V] [Nonempty V] (A P : Operators V)
    (hA : 50 * (Fintype.card V : ℝ) ≤ (∑ x, ∑ y, A (dl x) y).re)
    (hAP : ∀ v : L2 V, (⟪v, A v⟫_ℂ).re - 30 * ‖v‖ ^ 2 ≤ 70 * (⟪v, P v⟫_ℂ).re)
    (r : ℝ) (hP : ‖∑ x, ∑ y, P (dl x) y‖ ≤ Fintype.card V * r) :
    1 / 5 ≤ r := by
  have hi := hAP (∑ x : V, (1 : ℂ) • dl x)
  rw [inner_comb A (fun _ => 1), inner_comb P (fun _ => 1), norm_comb (fun _ => 1)] at hi
  simp only [map_one, one_mul, norm_one, one_pow, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at hi
  have hl := (Complex.re_le_norm _).trans hP
  have hpos : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ hpos
  linarith

/- The same group algebra element gives a uniform norm gap in the lifted
representations, though all its individual slices converge to zero. -/
set_option maxHeartbeats 1200000 in
theorem fails {C Γ : Type} [Finite C] [Group Γ] {X : Family C} (hX : X.Dense)
    (M : Monster C Γ X) {G H : Type*} [Group G] [Group H] (e : G ≃* LG C Γ)
    (ψ : Γ →* H) (hψ : Function.Injective ψ) :
    ¬ HasTomiyamaF G H ∧ ¬ IsReducedCSimple G := by
  classical
  let _ := Fintype.ofFinite C
  let _ := X.fin
  let E : ℕ → Set (Γ × C) := fun n => litEdges (X.σ n) (M.f n)
  obtain ⟨ρ, ρ', hρ, hmove, hlamp⟩ := exists_reps (H := H) E e
  obtain ⟨A, P, hsa, hA, hP, hAP, hsmall⟩ := exists_ghost X hX
  choose Φ hΦ hΦ0 hsl hnorm using fun n => exists_units (M.f n) (M.f_inj n) ψ hψ
  let U : C → reducedGroupAlgebra (G × H) := fun c =>
    ⟨lam (e.symm (SemidirectProduct.inr (M.s c)), ψ (M.s c)), lam_mem _⟩
  let L : C → reducedGroupAlgebra (G × H) := fun c =>
    ⟨lam (e.symm (lampAt c), 1), lam_mem _⟩
  let T : reducedGroupAlgebra (G × H) := ∑ c, U c * ((2 : ℂ)⁻¹ • (1 - L c))
  have ht : ∀ n, ρ' n T = Φ n (A n) := by
    intro n
    simp only [T, map_sum, map_mul, map_smul, map_sub, map_one]
    exact switch_sum (X.σ n) (M.f n) (M.f_inj n) M.s (M.f_edge n) ψ
      (fun c => ρ' n (U c)) (fun c => ρ' n (L c))
      (fun c => hmove n (M.s c) (ψ (M.s c))) (hlamp n)
      (A n) (hA n) (Φ n (A n)) (hΦ n (A n)) (hΦ0 n (A n))
  obtain ⟨x, hx⟩ := cut_element (Y := Γ × H) T
  have he : ∀ n, ρ' n x = Φ n (P n) := by
    intro n
    have hs : IsSelfAdjoint (ρ' n T) := by
      rw [ht]
      exact (hsa n).map (Φ n)
    rw [hx (ρ' n) hs, ht, cut_map _ (hsa n), hP]
  apply not_F ρ ρ' hρ x
  · intro h h'
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := hsmall (ε / 2) (half_pos hε)
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [Real.dist_eq, sub_zero, abs_norm, ← hρ, he]
    exact lt_of_le_of_lt (hsl n (P n) _ (half_pos hε).le (hN n hn) h h') (half_lt_self hε)
  · intro hv
    obtain ⟨n, hn⟩ := (hv.eventually_lt_const (show (0 : ℝ) < 1 / 5 by norm_num)).exists
    have := X.ne n
    rw [he] at hn
    exact (not_le_of_gt hn) (large_cut (A n) (P n)
      (adj_total (X.σ n) (A n) (hA n) (hX n).2) (hAP n) _ (hnorm n (P n)))

/-- Use independently lifted copies of the same lamplighter group. -/
theorem analysis.{u, v} {C Γ : Type} [Finite C] [Group Γ] {X : Family C} (hX : X.Dense)
    (M : Monster C Γ X) :
    ∃ (G : Type u) (H : Type v) (_ : Group G) (_ : Group H) (φ : Γ →* G) (ψ : Γ →* H),
      Function.Injective φ ∧ Function.Injective ψ ∧ ¬ HasTomiyamaF G H ∧
        ¬ IsReducedCSimple G ∧ ¬ IsReducedCSimple H := by
  let G := ULift.{u} (LG C Γ)
  let H := ULift.{v} (LG C Γ)
  let e : G ≃* LG C Γ := MulEquiv.ulift
  let e' : H ≃* LG C Γ := MulEquiv.ulift
  let φ : Γ →* G := e.symm.toMonoidHom.comp SemidirectProduct.inr
  let ψ : Γ →* H := e'.symm.toMonoidHom.comp SemidirectProduct.inr
  have hφ : Function.Injective φ := e.symm.injective.comp SemidirectProduct.inr_injective
  have hψ : Function.Injective ψ := e'.symm.injective.comp SemidirectProduct.inr_injective
  have h := fails hX M e ψ hψ
  have h' := fails hX M e' φ hφ
  exact ⟨G, H, inferInstance, inferInstance, φ, ψ, hφ, hψ, h.1, h.2, h'.2⟩

end MO

open MO in
theorem OMA.solution : type_of% @OMA.S_mo_467961.main := by
  obtain ⟨C, _, X, hX⟩ := MO.Construction.exists_family
  obtain ⟨Γ, _, ⟨M⟩⟩ := MO.Construction.exists_monster X
  obtain ⟨G, H, hG, hH, φ, ψ, hφ, hψ, hF, h1, h2⟩ := analysis hX M
  have hGne := not_exact hX M φ hφ
  have hHne := not_exact hX M ψ hψ
  exact ⟨G, H, hG, hH, hF, hGne, hHne, h1, h2⟩
