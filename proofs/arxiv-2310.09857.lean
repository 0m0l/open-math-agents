import OMAStatements.S_arxiv_2310_09857
/-!
Disproof of Gut-Krill-Reich Problem 1.4 (arXiv:2310.09857) and Hamann-Heuer
Problems 1.1, 1.3, 5.2 (arXiv:2602.22912): a countable, locally finite, one-ended
digraph showing the consistently oriented double ray is not ubiquitous.
Preprint: https://doi.org/10.5281/zenodo.25324157
-/

private lemma ite_eq_left {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := if_pos h

private lemma ite_eq_right {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := if_neg h

/- From Interface.lean -/
/- A digraph is given by its vertex type and arc relation. Each integer line
   is an injective arc-preserving map. Joint injectivity also expresses
   vertex-disjointness of different lines. This statement imports no project code. -/
def DirectedDoubleRayCounterexample : Prop :=
  ∃ (V : Type) (E : V → V → Prop),
    (∀ v : V, ¬ E v v) ∧
    (∀ n : Nat, ∃ d : Fin n → Int → V,
      (∀ i z, E (d i z) (d i (z+1))) ∧
      (∀ i j x y, d i x = d j y → i = j ∧ x = y)) ∧
    ¬ (∃ d : Nat → Int → V,
      (∀ i z, E (d i z) (d i (z+1))) ∧
      (∀ i j x y, d i x = d j y → i = j ∧ x = y))

/-- The negation of the universal implication, separating injectivity on
    each line from disjointness between different lines. -/
def NotUbiquitous.{u} : Prop :=
  ¬ (∀ (V : Type u) (E : V → V → Prop),
    (∀ n : Nat, ∃ d : Fin n → Int → V,
      (∀ i x y, d i x = d i y → x = y) ∧
      (∀ i x y, y = x+1 → E (d i x) (d i y)) ∧
      (∀ i j, i ≠ j → ∀ x y, d i x ≠ d j y)) →
    (∃ d : Nat → Int → V,
      (∀ i x y, d i x = d i y → x = y) ∧
      (∀ i x y, y = x+1 → E (d i x) (d i y)) ∧
      (∀ i j, i ≠ j → ∀ x y, d i x ≠ d j y)))

/-- The same countable, locally finite example has one directed end.
    The path families in the third clause witness reachability in either
    order because the two input arms are universally quantified. -/
def OneEndedObstruction : Prop :=
  ∃ (V : Type) (E : V → V → Prop) (code : V → Nat),
    (∀ v : V, ¬ E v v) ∧
    ((∀ x y, code x = code y → x = y) ∧
     (∀ x, ∃ B, ∀ y, E x y ∨ E y x → code y ≤ B)) ∧
    (∀ (d e : Bool) (f g : Nat → V),
      ((∀ i j, f i = f j → i = j) ∧
        ∀ k, if d then E (f k) (f (k+1)) else E (f (k+1)) (f k)) →
      ((∀ i j, g i = g j → i = j) ∧
        ∀ k, if e then E (g k) (g (k+1)) else E (g (k+1)) (g k)) →
      ∃ (len : Nat → Nat) (p : Nat → Nat → V),
        (∀ n,
          (∃ i, f i = p n 0) ∧ (∃ j, g j = p n (len n)) ∧
          (∀ i, i < len n → E (p n i) (p n (i+1))) ∧
          (∀ i j, i ≤ len n → j ≤ len n → p n i = p n j → i = j) ∧
          ∀ i, 0 < i → i < len n →
            (¬ ∃ j, f j = p n i) ∧ (¬ ∃ j, g j = p n i)) ∧
        (∀ n m i j, i ≤ len n → j ≤ len m → p n i = p m j → n = m)) ∧
    (∀ n : Nat, ∃ d : Fin n → Int → V,
      (∀ i z, E (d i z) (d i (z+1))) ∧
      (∀ i j x y, d i x = d j y → i = j ∧ x = y)) ∧
    (¬ ∃ d : Nat → Int → V,
      (∀ i z, E (d i z) (d i (z+1))) ∧
      (∀ i j x y, d i x = d j y → i = j ∧ x = y)) ∧
    (∀ n : Nat, ∃ f g : Fin n → Nat → V,
      (∀ i k, E (f i k) (f i (k+1))) ∧
      (∀ i k, E (g i (k+1)) (g i k)) ∧
      (∀ i j k l, f i k = f j l → i = j ∧ k = l) ∧
      (∀ i j k l, g i k = g j l → i = j ∧ k = l) ∧
      (∀ i j k l, f i k ≠ g j l)) ∧
    (∀ b : Bool, ¬ ∃ (r : Nat → V) (f : Nat → Nat → V),
      (∀ k l, r k = r l → k = l) ∧
      (∀ i j k l, f i k = f j l → i = j ∧ k = l) ∧
      (∀ k, if b then E (r k) (r (k+1)) else E (r (k+1)) (r k)) ∧
      (∀ i k, if b then E (f i (k+1)) (f i k) else E (f i k) (f i (k+1))) ∧
      (∀ i k l, r k ≠ f i l))

/- From Cylinder/Walk.lean -/
/-! Finite walks with a specified support, and a discrete crossing argument. -/
namespace Cylinder

universe u v
variable {α : Type u} {β : Type v}

inductive Walk (E : α → α → Prop) (U : α → Prop) : α → α → Prop where
  | stop {x : α} (mem : U x) : Walk E U x x
  | step {x y z : α} (mem : U x) (edge : E x y) (rest : Walk E U y z) : Walk E U x z

namespace Walk
variable {E : α → α → Prop} {U : α → Prop} {x y z : α}

theorem first (h : Walk E U x y) : U x := by cases h <;> assumption

theorem last (h : Walk E U x y) : U y := by induction h <;> assumption

theorem join (h : Walk E U x y) (g : Walk E U y z) : Walk E U x z := by
  induction h with
  | stop => exact g
  | step m e _ ih => exact .step m e (ih g)

theorem snoc (h : Walk E U x y) (e : E y z) (m : U z) : Walk E U x z :=
  h.join (.step h.last e (.stop m))

theorem reverse {F : α → α → Prop} (h : Walk E U x y)
    (r : ∀ a b, E a b → F b a) : Walk F U y x := by
  induction h with
  | stop m => exact .stop m
  | step m e _ ih => exact ih.snoc (r _ _ e) m

theorem map {F : β → β → Prop} {V : β → Prop} (h : Walk E U x y) (f : α → β)
    (m : ∀ a, U a → V (f a)) (e : ∀ a b, U a → U b → E a b → F (f a) (f b)) :
    Walk F V (f x) (f y) := by
  induction h with
  | stop u => exact .stop (m _ u)
  | step u a g ih => exact .step (m _ u) (e _ _ u g.first a) ih

theorem grow {V : α → Prop} (h : Walk E U x y) (m : ∀ a, U a → V a) : Walk E V x y :=
  h.map id m (fun _ _ _ _ e => e)

end Walk

structure Cell where
  x : Int
  y : Int
  deriving DecidableEq, Repr

namespace Cell
def time (p : Cell) : Int := p.x + p.y

def unit (p q : Cell) : Prop :=
  (q.x = p.x + 1 ∧ q.y = p.y) ∨ (q.x = p.x ∧ q.y = p.y + 1)

def high (U : Cell → Prop) (p : Cell) : Prop :=
  ∀ q, U q → q.time = p.time → q.x ≤ p.x

def low (U : Cell → Prop) (p : Cell) : Prop :=
  ∀ q, U q → q.time = p.time → p.x ≤ q.x

variable {U V : Cell → Prop} {a b c d : Cell}

theorem mono (h : Walk unit U a b) : a.x ≤ b.x ∧ a.y ≤ b.y := by
  induction h with
  | stop => exact ⟨Int.le_refl _, Int.le_refl _⟩
  | step _ e _ ih => unfold unit at e; omega

theorem times (h : Walk unit U a b) : a.time ≤ b.time := by
  have := mono h
  unfold time
  omega

theorem suffix (h : Walk unit U a b) (t : Int) (l : a.time ≤ t) (r : t ≤ b.time) :
    ∃ p, p.time = t ∧ Walk unit U p b := by
  induction h with
  | stop u => exact ⟨_, Int.le_antisymm l r, .stop u⟩
  | @step x y z u e g ih =>
    by_cases h : x.time = t
    · exact ⟨_, h, .step u e g⟩
    · apply ih
      · unfold unit at e
        unfold time at *
        omega
      · exact r

theorem eq_axis {u v : Cell} (s : u.time = v.time) (a : u.x ≤ v.x) (b : v.x ≤ u.x) :
    u = v := by
  cases u; cases v
  simp [time] at *
  omega

theorem sweep (A : Walk unit U a b) (B : Walk unit V c d)
    (away : ∀ x, U x → V x → False) (same : a.time = c.time) (start : c.x ≤ a.x)
    (pEnd : b.time ≤ d.time → low V b) (qEnd : d.time ≤ b.time → high U d) :
    False := by
  induction A generalizing c with
  | @stop a ha =>
    have e := pEnd (by have := times B; omega) c B.first same.symm
    have eq := eq_axis same e start
    exact away _ ha (eq ▸ B.first)
  | @step a a' b ha e A ih =>
    cases B with
    | stop v =>
      have k := qEnd (by have := times (Walk.step ha e A); omega) a ha same
      have eq := eq_axis same k start
      exact away _ ha (eq ▸ v)
    | @step _ c' _ hc f B =>
      have neq : a ≠ c := fun eq => away _ ha (eq ▸ hc)
      have strict : c.x < a.x := by
        have h : ¬ a.x ≤ c.x := fun le => neq (eq_axis same le start)
        omega
      apply ih B
      · unfold time at *
        unfold unit at e f
        omega
      · unfold unit at e f
        omega
      · exact pEnd
      · exact qEnd

theorem crossing (A : Walk unit U a b) (B : Walk unit V c d)
    (away : ∀ x, U x → V x → False)
    (ad : a.time ≤ d.time) (cb : c.time ≤ b.time)
    (pStart : c.time ≤ a.time → high V a) (qStart : a.time ≤ c.time → low U c)
    (pEnd : b.time ≤ d.time → low V b) (qEnd : d.time ≤ b.time → high U d) :
    False := by
  rcases Int.le_total c.time a.time with hl|hl
  · obtain ⟨q,hq,B'⟩ := suffix B _ hl ad
    exact sweep A B' away hq.symm (pStart hl _ B'.first hq) pEnd qEnd
  · obtain ⟨p,hp,A'⟩ := suffix A _ hl cb
    exact sweep A' B away hp (qStart hl _ A'.first hp) pEnd qEnd

end Cell
end Cylinder

/- From Cylinder/Grid.lean -/
namespace Cylinder

/-- A band comprises m consecutive row or column positions. -/
def Band (m i x : Int) : Prop := m*i ≤ x ∧ x < m*(i+1)

def Inside (m : Int) (z : Cell) : Prop :=
  ∃ i j : Int, Band m i z.x ∧ Band m j z.y ∧ i < j ∧ j < i+m

def Lane (m a : Int) : Prop := 0 ≤ a ∧ a < m

def leftC (m i a : Int) : Cell := ⟨m*i+a, m*(i+1)⟩
def rightC (m i a : Int) : Cell := ⟨m*i+a, m*(i+m)-1⟩
def topC (m i a : Int) : Cell := ⟨m*(i-m+1), m*i+a⟩
def botC (m i a : Int) : Cell := ⟨m*i-1, m*i+a⟩

/-- A representative of the simultaneous translation orbit. -/
def loc (m : Int) (z : Cell) : Cell := ⟨z.x % (m*m), z.y-z.x⟩
def liftBy (m k : Int) (z : Cell) : Cell := ⟨z.x + m*m*k, z.y + m*m*k⟩

def On (m : Int) (U : Cell → Prop) (z : Cell) : Prop := Inside m z ∧ U (loc m z)

abbrev Run (m : Int) (U : Cell → Prop) := Walk Cell.unit (On m U)

variable {m i j k a b x y : Int} {U V : Cell → Prop} {p q : Cell}

theorem lane_band (h : Lane m a) (i : Int) : Band m i (m*i+a) := by
  unfold Band
  rw [Int.mul_add, Int.mul_one]
  unfold Lane at h
  omega

theorem band_sep (hm : 0 < m) (h : Band m i x) (g : Band m j y) (e : i < j) : x < y := by
  have := Int.mul_le_mul_of_nonneg_left (show i+1 ≤ j by omega) (show 0 ≤ m by omega)
  unfold Band at *
  omega

theorem band_le (hm : 0 < m) (h : Band m i x) (g : Band m j y) (e : x ≤ y) : i ≤ j := by
  have : ¬ j < i := fun z => (Int.not_lt.mpr e) (band_sep hm g h z)
  omega

theorem band_unique (hm : 0 < m) (h : Band m i x) (g : Band m j x) : i = j :=
  Int.le_antisymm (band_le hm h g (Int.le_refl _)) (band_le hm g h (Int.le_refl _))

theorem band0 (hm : 0 < m) (i : Int) : Band m i (m*i) := by
  simpa only [Int.add_zero] using lane_band (show Lane m 0 by unfold Lane; omega) i

theorem band1 (hm : 0 < m) (i : Int) : Band m (i-1) (m*i-1) := by
  unfold Band
  rw [Int.sub_add_cancel, Int.mul_sub, Int.mul_one]
  omega

theorem inside_left (hm : 3 ≤ m) (h : Lane m a) (i : Int) : Inside m (leftC m i a) :=
  ⟨i,i+1,lane_band h i,band0 (by omega) _,by omega,by omega⟩
theorem inside_right (hm : 3 ≤ m) (h : Lane m a) (i : Int) : Inside m (rightC m i a) :=
  ⟨i,i+m-1,lane_band h i,band1 (by omega) _,by omega,by omega⟩
theorem inside_top (hm : 3 ≤ m) (h : Lane m a) (i : Int) : Inside m (topC m i a) :=
  ⟨i-m+1,i,band0 (by omega) _,lane_band h i,by omega,by omega⟩
theorem inside_bot (hm : 3 ≤ m) (h : Lane m a) (i : Int) : Inside m (botC m i a) :=
  ⟨i-1,i,band1 (by omega) _,lane_band h i,by omega,by omega⟩

theorem loc_lift (m k : Int) (z : Cell) : loc m (liftBy m k z) = loc m z := by
  simp only [loc, liftBy, Int.add_mul_emod_self_left]
  congr 1
  omega

theorem lift_exists (e : loc m p = loc m q) : ∃ k, liftBy m k p = q := by
  simp only [loc, Cell.mk.injEq] at e
  refine ⟨q.x / (m*m) - p.x / (m*m), ?_⟩
  have h := Int.emod_add_mul_ediv p.x (m*m)
  have g := Int.emod_add_mul_ediv q.x (m*m)
  cases q
  simp only [liftBy, Int.mul_sub, Cell.mk.injEq] at *
  omega

theorem lift_band (h : Band m i x) (k : Int) : Band m (i+m*k) (x+m*m*k) := by
  unfold Band at *
  constructor <;> grind

theorem lift_inside (h : Inside m p) (k : Int) : Inside m (liftBy m k p) := by
  obtain ⟨i,j,h,g,lt,gt⟩ := h
  exact ⟨i+m*k,j+m*k,lift_band h k,lift_band g k,by omega,by omega⟩

theorem lift_on (h : On m U p) (k : Int) : On m U (liftBy m k p) :=
  ⟨lift_inside h.1 k, by rw [loc_lift]; exact h.2⟩

theorem lift_step (h : p.unit q) (m k : Int) : (liftBy m k p).unit (liftBy m k q) := by
  simp only [Cell.unit, liftBy] at *
  omega

theorem lift_run (h : Run m U p q) (k : Int) :
    Run m U (liftBy m k p) (liftBy m k q) :=
  h.map _ (fun _ u => lift_on u k) (fun _ _ _ _ e => lift_step e m k)

theorem lift_left (m i a k : Int) : liftBy m k (leftC m i a) = leftC m (i+m*k) a := by
  simp only [liftBy, leftC, Cell.mk.injEq]
  constructor <;> grind
theorem lift_right (m i a k : Int) : liftBy m k (rightC m i a) = rightC m (i+m*k) a := by
  simp only [liftBy, rightC, Cell.mk.injEq]
  constructor <;> grind
theorem lift_top (m i a k : Int) : liftBy m k (topC m i a) = topC m (i+m*k) a := by
  simp only [liftBy, topC, Cell.mk.injEq]
  constructor <;> grind
theorem lift_bot (m i a k : Int) : liftBy m k (botC m i a) = botC m (i+m*k) a := by
  simp only [liftBy, botC, Cell.mk.injEq]
  constructor <;> grind

theorem bounds (hm : 0 < m) (h : Inside m p) : 0 < p.y-p.x ∧ p.y-p.x < m*m := by
  obtain ⟨i,j,g,f,lt,gt⟩ := h
  have u := band_sep hm g f lt
  have d : Band m (i+m) (p.x + m*m) := by
    simpa only [Int.mul_one] using lift_band g 1
  have v := band_sep hm f d gt
  omega

theorem loc_bounds (hm : 0 < m) (h : Inside m p) :
    0 ≤ (loc m p).x ∧ (loc m p).x < m*m ∧ 0 < (loc m p).y ∧ (loc m p).y < m*m := by
  have pos := Int.mul_pos hm hm
  exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ pos, bounds hm h⟩

theorem step_loc_ne (e : p.unit q) (m : Int) : loc m p ≠ loc m q := by
  intro eq
  simp only [loc, Cell.mk.injEq] at eq
  unfold Cell.unit at e
  omega

end Cylinder

/- From Cylinder/Crossing.lean -/
/-! Local order constraints for the cylindrical strip. Every occupied
    diagonal of fixed coordinate sum is examined by Cell.crossing. -/
namespace Cylinder

variable {m i j k l a b c d h : Int} {U V : Cell → Prop}

theorem left_high (hm : 0 < m) (ha : Lane m a) (i : Int) :
    Cell.high (On m U) (leftC m i a) := by
  intro p hp eq
  obtain ⟨r,s,x,y,lt,_⟩ := hp.1
  simp only [Cell.time, leftC] at *
  by_cases e : p.x ≤ m*i+a
  · exact e
  have ir := band_le hm (lane_band ha i) x (by omega)
  have := Int.mul_le_mul_of_nonneg_left (show i+1 ≤ s by omega) (show 0 ≤ m by omega)
  unfold Band at y
  omega

theorem right_low (hm : 0 < m) (ha : Lane m a) (i : Int) :
    Cell.low (On m U) (rightC m i a) := by
  intro p hp eq
  obtain ⟨r,s,x,y,_,lt⟩ := hp.1
  simp only [Cell.time, rightC] at *
  by_cases e : m*i+a ≤ p.x
  · exact e
  have ir := band_le hm x (lane_band ha i) (by omega)
  have := Int.mul_le_mul_of_nonneg_left (show s+1 ≤ i+m by omega) (show 0 ≤ m by omega)
  unfold Band at y
  omega

theorem top_low (hm : 0 < m) (ha : Lane m a) (i : Int) :
    Cell.low (On m U) (topC m i a) := by
  intro p hp eq
  obtain ⟨r,s,x,y,_,lt⟩ := hp.1
  simp only [Cell.time, topC] at *
  by_cases e : m*(i-m+1) ≤ p.x
  · exact e
  have ir := band_le hm (lane_band ha i) y (by omega)
  have := Int.mul_le_mul_of_nonneg_left (show i-m+1 ≤ r by omega) (show 0 ≤ m by omega)
  unfold Band at x
  omega

theorem bot_high (hm : 0 < m) (ha : Lane m a) (i : Int) :
    Cell.high (On m U) (botC m i a) := by
  intro p hp eq
  obtain ⟨r,s,x,y,lt,_⟩ := hp.1
  simp only [Cell.time, botC] at *
  by_cases e : p.x ≤ m*i-1
  · exact e
  have ir := band_le hm y (lane_band ha i) (by omega)
  have := Int.mul_le_mul_of_nonneg_left (show r+1 ≤ i by omega) (show 0 ≤ m by omega)
  unfold Band at x
  omega

theorem left_bot (hm : 0 < m) (ha : Lane m a) (hb : Lane m b) (ij : i < j) :
    (leftC m i a).time ≤ (botC m j b).time := by
  have := Int.mul_le_mul_of_nonneg_left (show i+1 ≤ j by omega) (show 0 ≤ m by omega)
  have e := lane_band ha i
  simp only [Cell.time, leftC, botC]
  unfold Band at e
  unfold Lane at hb
  omega

theorem top_right (hm : 0 < m) (ha : Lane m a) (hb : Lane m b) (ij : i < j+m) :
    (topC m i a).time ≤ (rightC m j b).time := by
  have v := Int.mul_le_mul_of_nonneg_left (show i+1 ≤ j+m by omega) (show 0 ≤ m by omega)
  have w := Int.mul_le_mul_of_nonneg_left (show i-m+1 ≤ j by omega) (show 0 ≤ m by omega)
  have e := lane_band ha i
  simp only [Cell.time, topC, rightC]
  unfold Band at e
  unfold Lane at hb
  omega

theorem top_incr (hm : 0 < m) (ha : Lane m a) (hb : Lane m b) (ij : i < j) :
    (topC m i a).time < (topC m j b).time := by
  have v := band_sep hm (lane_band ha i) (lane_band hb j) ij
  have w := Int.mul_lt_mul_of_pos_left (show i-m+1 < j-m+1 by omega) hm
  simp only [Cell.time, topC]
  omega

theorem bot_incr (hm : 0 < m) (ha : Lane m a) (hb : Lane m b) (ij : i < j) :
    (botC m i a).time < (botC m j b).time := by
  have v := band_sep hm (lane_band ha i) (lane_band hb j) ij
  have w := Int.mul_lt_mul_of_pos_left ij hm
  simp only [Cell.time, botC]
  omega

theorem runs_away (m : Int) (apart : ∀ x, U x → V x → False) :
    ∀ x, On m U x → On m V x → False := fun _ p q => apart _ p.2 q.2

theorem passage (hm : 0 < m)
    (ha : Lane m a) (hb : Lane m b) (hc : Lane m c) (hd : Lane m d)
    (A : Run m U (leftC m i a) (rightC m k b))
    (B : Run m V (topC m l c) (botC m j d))
    (apart : ∀ x, U x → V x → False) (ij : i < j) (ji : j ≤ i+m) :
    i = k ∧ l = j ∧ j = i+m := by
  have ik := band_le hm (lane_band ha i) (lane_band hb k) (Cell.mono A).1
  have lj := band_le hm (lane_band hc l) (lane_band hd j) (Cell.mono B).2
  have no : ¬ l < k+m := fun lt =>
    Cell.crossing A B (runs_away m apart) (left_bot hm ha hd ij) (top_right hm hc hb lt)
      (fun _ => left_high hm ha _) (fun _ => top_low hm hc _)
      (fun _ => right_low hm hb _) (fun _ => bot_high hm hd _)
  omega

theorem cap_low (hm : 0 < m)
    (ha : Lane m a) (hb : Lane m b) (hc : Lane m c) (hd : Lane m d)
    (A : Run m U (leftC m i a) (botC m j b))
    (B : Run m V (topC m h c) (botC m h d))
    (apart : ∀ x, U x → V x → False) :
    i < j ∧ ¬ (i < h ∧ h < j) := by
  have v := band_le hm (lane_band ha i) (band1 hm j) (Cell.mono A).1
  refine ⟨by omega, ?_⟩
  rintro ⟨ih,hj⟩
  have eq := bot_incr hm hd hb hj
  exact Cell.crossing A B (runs_away m apart) (left_bot hm ha hd ih)
    (Int.le_trans (Cell.times B) (Int.le_of_lt eq)) (fun _ => left_high hm ha _)
    (fun _ => top_low hm hc _) (fun e => False.elim (by omega)) (fun _ => bot_high hm hd _)

theorem cap_high (hm : 0 < m)
    (ha : Lane m a) (hb : Lane m b) (hc : Lane m c) (hd : Lane m d)
    (A : Run m U (topC m i a) (rightC m k b))
    (B : Run m V (topC m h c) (botC m h d))
    (apart : ∀ x, U x → V x → False) :
    i < k+m ∧ ¬ (i < h ∧ h < k+m) := by
  have v := band_le hm (lane_band ha i) (band1 hm (k+m)) (Cell.mono A).2
  refine ⟨by omega, ?_⟩
  rintro ⟨ih,hj⟩
  have eq := top_incr hm ha hc ih
  exact Cell.crossing A B (runs_away m apart)
    (Int.le_trans (Int.le_of_lt eq) (Cell.times B)) (top_right hm hc hb hj)
    (fun e => False.elim (by omega)) (fun _ => top_low hm hc _)
    (fun _ => right_low hm hb _) (fun _ => bot_high hm hd _)

end Cylinder

/- From Cylinder/Local.lean -/
namespace Cylinder

/-- A positive (true) or negative (false) port on a seam. -/
structure Port where
  pos : Bool
  g : Int
  a : Int
  deriving DecidableEq, Repr

def Fit (m : Int) (p : Port) : Prop := 0 ≤ p.a ∧ p.a ≤ p.g ∧ p.g < m

theorem Fit.lane {m : Int} {p : Port} (hp : Fit m p) : Lane m p.a := by
  unfold Fit at hp; unfold Lane; omega

theorem Fit.range {m : Int} {p : Port} (hp : Fit m p) : 0 ≤ p.g ∧ p.g < m := by
  unfold Fit at hp; omega

def entry (m : Int) (p : Port) : Cell :=
  if p.pos then leftC m p.g p.a else topC m p.g p.a

def finish (m : Int) (p : Port) : Cell :=
  if p.pos then rightC m p.g p.a else botC m p.g p.a

def Local (m : Int) (U : Cell → Prop) (p q : Port) : Prop :=
  Fit m p ∧ Fit m q ∧ ∃ k, Run m U (entry m p) (liftBy m k (finish m q))

/-- A forward excursion may not pass the group g in the cyclic order. -/
def Advance (g a b : Int) : Prop :=
  (a < g → a < b ∧ b ≤ g) ∧ (g < a → a < b ∨ b ≤ g)

def Separate {α : Type} (U V : α → Prop) : Prop := ∀ x, U x → V x → False

def Guard (m : Int) (V : Cell → Prop) (g : Int) : Prop :=
  0 ≤ g ∧ g < m ∧ ∃ a b, Lane m a ∧ Lane m b ∧
    ∀ z : Int, Run m V (topC m (g+m*z) a) (botC m (g+m*z) b)

variable {m i j k l g a b : Int} {p q r s : Port} {U V : Cell → Prop}

theorem canon (hm : 0 < m) (hj : 0 ≤ j ∧ j < m) (hk : 0 ≤ k ∧ k < m)
    (e : j = k+m*l) : j = k := by
  rcases Int.lt_trichotomy l 0 with lt|eq|gt
  · have := Int.mul_le_mul_of_nonneg_left (show l ≤ -1 by omega) (show 0 ≤ m by omega)
    rw [Int.mul_neg, Int.mul_one] at this
    omega
  · rw [eq, Int.mul_zero] at e
    omega
  · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ l by omega) (show 0 ≤ m by omega)
    rw [Int.mul_one] at this
    omega

theorem advance_of_lift (hm : 0 < m) (hg : 0 ≤ g ∧ g < m) (hi : 0 ≤ i ∧ i < m)
    (hj : 0 ≤ j ∧ j < m) (lt : i < j+m*k)
    (bar : ∀ z : Int, ¬ (i < g+m*z ∧ g+m*z < j+m*k)) :
    Advance g i j := by
  constructor
  · intro a
    have e := bar 0
    rw [Int.mul_zero] at e
    have := canon (j:=j+m*k) (k:=j) (l:=k) hm (by omega) hj rfl
    omega
  · intro a
    have e := bar 1
    rw [Int.mul_one] at e
    by_cases h : j+m*k < m
    · have := canon (j:=j+m*k) (k:=j) (l:=k) hm (by omega) hj rfl
      omega
    · have := canon (j:=j+m*k-m) (k:=j) (l:=k-1) hm (by omega) hj
        (by rw [Int.mul_sub, Int.mul_one]; omega)
      omega

theorem pos_run (h : Local m U p q) (e : p.pos = true) (f : q.pos = true) :
    ∃ k, Run m U (leftC m p.g p.a) (rightC m (q.g+m*k) q.a) := by
  obtain ⟨_,_,k,h⟩ := h
  exact ⟨k,by simpa only [entry, finish, e, f, ite_true, lift_right] using h⟩

theorem neg_run (h : Local m V r s) (e : r.pos = false) (f : s.pos = false)
    (z : Int) :
    ∃ k, Run m V (topC m (r.g+m*k) r.a) (botC m (s.g+m*z) s.a) := by
  obtain ⟨_,_,k,h⟩ := h
  simp only [entry, finish, e, f, Bool.false_eq_true, ite_false, lift_bot] at h
  have v := lift_run h (z-k)
  rw [lift_top,lift_bot,show s.g+m*k+m*(z-k)=s.g+m*z by grind] at v
  exact ⟨_,v⟩

theorem guard_of_pair (hm : 0 < m) (sep : Separate U V)
    (A : Local m U p q) (e : p.pos = true) (f : q.pos = true)
    (B : Local m V r s) (u : r.pos = false) (v : s.pos = false) :
    r.g = s.g ∧ Guard m V s.g := by
  obtain ⟨z,lz,rz⟩ : ∃ z : Int, p.g < s.g+m*z ∧ s.g+m*z ≤ p.g+m := by
    have := A.1.range
    have := B.2.1.range
    by_cases h : p.g < s.g
    · exact ⟨0, by rw [Int.mul_zero]; omega⟩
    · exact ⟨1, by rw [Int.mul_one]; omega⟩
  obtain ⟨k,X⟩ := pos_run A e f
  obtain ⟨l,Y⟩ := neg_run B u v z
  have eq := (passage hm A.1.lane A.2.1.lane B.1.lane B.2.1.lane X Y sep lz rz).2.1
  have same := canon (l:=z-l) hm B.1.range B.2.1.range
    (by rw [Int.mul_sub]; omega)
  refine ⟨same,B.2.1.range.1,B.2.1.range.2,r.a,s.a,B.1.lane,B.2.1.lane,?_⟩
  intro t
  rw [eq] at Y
  have w := lift_run Y (t-z)
  rw [lift_top,lift_bot,show s.g+m*z+m*(t-z)=s.g+m*t by grind] at w
  exact w

theorem forced (hm : 0 < m) (sep : Separate U V) (G : Guard m V g)
    (A : Local m U p q) (e : p.pos = true) (f : q.pos = true) :
    p.g = g ∧ q.g = g := by
  obtain ⟨gl,gh,c,d,hc,hd,F⟩ := G
  obtain ⟨k,X⟩ := pos_run A e f
  obtain ⟨z,lz,rz⟩ : ∃ z : Int, p.g < g+m*z ∧ g+m*z ≤ p.g+m := by
    have := A.1.range
    by_cases h : p.g < g
    · exact ⟨0, by rw [Int.mul_zero]; omega⟩
    · exact ⟨1, by rw [Int.mul_one]; omega⟩
  obtain ⟨aa,_,bb⟩ := passage hm A.1.lane A.2.1.lane hc hd X (F z) sep lz rz
  have pg := canon (l:=z-1) hm A.1.range ⟨gl,gh⟩ (by rw [Int.mul_sub,Int.mul_one]; omega)
  have pq := canon hm A.1.range A.2.1.range aa
  exact ⟨pg,pq.symm.trans pg⟩

theorem excursion (hm : 0 < m) (sep : Separate U V) (G : Guard m V g)
    (A : Local m U p q) (e : p.pos ≠ q.pos) : Advance g p.g q.g := by
  obtain ⟨gl,gh,c,d,hc,hd,F⟩ := G
  obtain ⟨hp,hq,k,X⟩ := A
  cases ep : p.pos <;> cases eq : q.pos
  · exact False.elim (e (ep.trans eq.symm))
  · simp only [entry, finish, ep, eq, Bool.false_eq_true, ite_false, ite_true, lift_right] at X
    have h := fun z => cap_high hm hp.lane hq.lane hc hd X (F z) sep
    apply advance_of_lift (k:=k+1) hm ⟨gl,gh⟩ hp.range hq.range
    · rw [Int.mul_add,Int.mul_one]
      have := (h 0).1
      omega
    · intro z
      rw [Int.mul_add,Int.mul_one]
      have := (h z).2
      omega
  · simp only [entry, finish, ep, eq, Bool.false_eq_true, ite_false, ite_true, lift_bot] at X
    have h := fun z => cap_low hm hp.lane hq.lane hc hd X (F z) sep
    exact advance_of_lift hm ⟨gl,gh⟩ hp.range hq.range (h 0).1 (fun z => (h z).2)
  · exact False.elim (e (ep.trans eq.symm))

end Cylinder

/- From Cylinder/Graph.lean -/
namespace Cylinder

/-- Seam t precedes strip t. Equal modular positions are the same vertex. -/
structure Mark where
  level : Nat
  port : Port
  deriving DecidableEq, Repr

inductive Vertex where
  | seam (x : Mark)
  | grid (t : Nat) (z : Cell)
  deriving DecidableEq, Repr

open Vertex

def width (t : Nat) : Int := (t : Int) + 3
def even (t : Nat) : Bool := decide (t % 2 = 0)

theorem wide (t : Nat) : 3 ≤ width t := by unfold width; omega
theorem width_pos (t : Nat) : 0 < width t := by have := wide t; omega
theorem alternate (t : Nat) : even (t+1) = !(even t) := by
  apply Bool.eq_iff_iff.mpr
  simp [even]
  omega

def enterMark (t : Nat) (p : Port) : Mark :=
  ⟨if p.pos = even t then t else t+1,p⟩
def exitMark (t : Nat) (p : Port) : Mark :=
  ⟨if p.pos = even t then t+1 else t,p⟩

/-- One step in the increasing-coordinate description of strip t. -/
inductive Piece (t : Nat) : Vertex → Vertex → Prop where
  | enter (p : Port) (fit : Fit (width t) p) :
    Piece t (seam (enterMark t p)) (grid t (loc (width t) (entry (width t) p)))
  | move (p q : Cell) (start : Inside (width t) p) (last : Inside (width t) q)
      (step : p.unit q) :
    Piece t (grid t (loc (width t) p)) (grid t (loc (width t) q))
  | leave (q : Port) (fit : Fit (width t) q) :
    Piece t (grid t (loc (width t) (finish (width t) q))) (seam (exitMark t q))

def Edge (x y : Vertex) : Prop :=
  ∃ t, if even t then Piece t x y else Piece t y x

theorem piece_ne {t : Nat} {x y : Vertex} (h : Piece t x y) : x ≠ y := by
  cases h with
  | enter => simp
  | leave => simp
  | move _ _ _ _ e => exact fun g => step_loc_ne e _ (Vertex.grid.inj g).2

theorem loopless (x : Vertex) : ¬ Edge x x := by
  rintro ⟨t,h⟩
  have g : Piece t x x := by simpa only [ite_self] using h
  exact piece_ne g rfl

theorem fit_entry {m : Int} {p : Port} (hm : 3 ≤ m) (h : Fit m p) : Inside m (entry m p) := by
  unfold entry
  split
  · exact inside_left hm h.lane _
  · exact inside_top hm h.lane _

theorem fit_finish {m : Int} {p : Port} (hm : 3 ≤ m) (h : Fit m p) : Inside m (finish m p) := by
  unfold finish
  split
  · exact inside_right hm h.lane _
  · exact inside_bot hm h.lane _

def SeamOK (x : Mark) : Prop := Fit (width x.level) x.port
def GridOK (t : Nat) (z : Cell) : Prop :=
  0 ≤ z.x ∧ z.x < width t * width t ∧ 0 < z.y ∧ z.y < width t * width t

def Valid : Vertex → Prop
  | seam x => SeamOK x
  | grid t z => GridOK t z

variable {x y : Vertex} {t s : Nat} {a b : Mark} {c d : Cell}

theorem piece_valid (h : Piece t x y) : Valid x ∧ Valid y := by
  cases h with
  | enter p hp =>
    refine ⟨?_,loc_bounds (width_pos _) (fit_entry (wide t) hp)⟩
    simp only [Valid, SeamOK, enterMark, Fit, width] at *
    split <;> omega
  | leave p hp =>
    refine ⟨loc_bounds (width_pos _) (fit_finish (wide t) hp),?_⟩
    simp only [Valid, SeamOK, exitMark, Fit, width] at *
    split <;> omega
  | move _ _ u v _ => exact ⟨loc_bounds (width_pos _) u,loc_bounds (width_pos _) v⟩

theorem edge_valid (h : Edge x y) : Valid x ∧ Valid y := by
  obtain ⟨_,h⟩ := h
  split at h
  · exact piece_valid h
  · exact (piece_valid h).symm

theorem no_seam_edge (h : Edge (seam a) (seam b)) : False := by
  obtain ⟨_,h⟩ := h
  split at h <;> cases h

theorem from_grid (h : Edge (grid t c) y) :
    if even t then Piece t (grid t c) y else Piece t y (grid t c) := by
  obtain ⟨s,h⟩ := h
  have st : s = t := by split at h <;> cases h <;> rfl
  subst s
  exact h

theorem to_grid (h : Edge x (grid t d)) :
    if even t then Piece t x (grid t d) else Piece t (grid t d) x := by
  obtain ⟨s,h⟩ := h
  have st : s = t := by split at h <;> cases h <;> rfl
  subst s
  exact h

theorem grid_same (h : Edge (grid t c) (grid s d)) : t = s := by
  have v := from_grid h
  split at v <;> cases v <;> rfl

def Strip (U : Vertex → Prop) (t : Nat) (c : Cell) : Prop := U (grid t c)
def Marks (U : Vertex → Prop) (x : Mark) : Prop := U (seam x)
def Core (E : Vertex → Vertex → Prop) (t : Nat) (c d : Cell) : Prop := E (grid t c) (grid t d)

def Trip (E : Vertex → Vertex → Prop) (U : Vertex → Prop) (t : Nat) (a b : Mark) : Prop :=
  ∃ c d : Cell, E (seam a) (grid t c) ∧ Walk (Core E t) (Strip U t) c d ∧ E (grid t d) (seam b)

def Jump (U : Vertex → Prop) (a b : Mark) : Prop := ∃ t, Trip Edge U t a b

def Classified (U : Vertex → Prop) (t : Nat) (a b : Mark) : Prop :=
  ∃ p q, a = enterMark t p ∧ b = exitMark t q ∧ Local (width t) (Strip U t) p q

variable {U : Vertex → Prop}

theorem unwrap {p q : Cell} (X : Walk (Core (Piece t) t) (Strip U t) c d)
    (ip : Inside (width t) p) (pc : loc (width t) p = c) (qd : loc (width t) q = d) :
    ∃ k, Run (width t) (Strip U t) p (liftBy (width t) k q) := by
  induction X generalizing p with
  | stop v =>
    obtain ⟨k,eq⟩ := lift_exists (qd.trans pc.symm)
    exact ⟨k, by rw [eq]; exact .stop ⟨ip,by rw [pc]; exact v⟩⟩
  | @step u v w m e X ih =>
    unfold Core at e
    cases e with
    | move y z _ iz step =>
      obtain ⟨k,eq⟩ := lift_exists pc.symm
      obtain ⟨l,L⟩ := ih (lift_inside iz k) (loc_lift _ _ _) qd
      exact ⟨l,.step ⟨ip,by rw [pc]; exact m⟩ (by rw [← eq]; exact lift_step step _ _) L⟩

theorem classify_piece (h : Trip (Piece t) U t a b) : Classified U t a b := by
  obtain ⟨_,_,e,X,f⟩ := h
  cases e with
  | enter p hp =>
    cases f with
    | leave q hq =>
      exact ⟨p,q,rfl,rfl,hp,hq,unwrap X (fit_entry (wide t) hp) rfl rfl⟩

theorem classify (h : Trip Edge U t a b) :
    if even t then Classified U t a b else Classified U t b a := by
  obtain ⟨c,d,e,X,f⟩ := h
  have l := to_grid e
  have r := from_grid f
  split
  next h =>
    simp only [h,ite_true] at l r
    apply classify_piece
    refine ⟨c,d,l,?_,r⟩
    exact X.map id (fun _ z => z) (fun _ _ _ _ g => by
      simpa [h,Core] using from_grid g)
  next h =>
    simp [h] at l r
    apply classify_piece
    refine ⟨d,c,r,?_,l⟩
    exact X.reverse (fun _ _ g => by simpa [h,Core] using from_grid g)

end Cylinder

/- From Cylinder/Rails.lean -/
namespace Cylinder

/-- All grid positions on the ordinary row and column of a chosen lane. -/
def Row (m i a : Int) (p : Cell) : Prop :=
  ∃ x, Inside m x ∧ loc m x = p ∧ x.x = m*i+a

def Col (m i a : Int) (p : Cell) : Prop :=
  ∃ x, Inside m x ∧ loc m x = p ∧ x.y = m*i+a

variable {m i j a b k : Int} {p q z : Cell} {U : Cell → Prop}

theorem band_any (hm : 0 < m) (a : Int) : Band m (a/m) a := by
  have := Int.emod_add_mul_ediv a m
  have := Int.emod_nonneg a (show m ≠ 0 by omega)
  have := Int.emod_lt_of_pos a hm
  unfold Band
  rw [Int.mul_add,Int.mul_one]
  omega

theorem between_inside (hm : 0 < m) (A : Inside m p) (B : Inside m q)
    (x : p.x ≤ z.x ∧ z.x ≤ q.x) (y : p.y ≤ z.y ∧ z.y ≤ q.y)
    (straight : p.x = q.x ∨ p.y = q.y) : Inside m z := by
  obtain ⟨i,j,h,g,lo,hi⟩ := A
  obtain ⟨l,r,u,v,s,t⟩ := B
  have w := band_any hm z.x
  have c := band_any hm z.y
  have := band_le hm h w x.1
  have := band_le hm w u x.2
  have := band_le hm g c y.1
  have := band_le hm c v y.2
  refine ⟨_,_,w,c,?_⟩
  rcases straight with e|e
  · rw [e] at h
    have := band_unique hm h u
    omega
  · rw [e] at g
    have := band_unique hm g v
    omega

theorem lattice_span {W : Cell → Prop}
    (x : p.x ≤ q.x) (y : p.y ≤ q.y)
    (all : ∀ z : Cell, p.x ≤ z.x ∧ z.x ≤ q.x → p.y ≤ z.y ∧ z.y ≤ q.y → W z) :
    Walk Cell.unit W p q := by
  have aux (n : Nat) (u : Cell) (lo : p.x ≤ u.x ∧ p.y ≤ u.y)
      (hi : u.x ≤ q.x ∧ u.y ≤ q.y) (d : q.x-u.x+(q.y-u.y) = n) :
      Walk Cell.unit W u q := by
    induction n generalizing u with
    | zero =>
      have e : u = q := Cell.eq_axis (by unfold Cell.time; omega) (by omega) (by omega)
      exact e ▸ Walk.stop (all u (by omega) (by omega))
    | succ n ih =>
      have h := all u (by omega) (by omega)
      by_cases k : u.x < q.x
      · exact .step h (y:=⟨u.x+1,u.y⟩) (.inl ⟨rfl,rfl⟩)
          (ih _ (by simp only; omega) (by simp only; omega) (by simp only; omega))
      · exact .step h (y:=⟨u.x,u.y+1⟩) (.inr ⟨rfl,rfl⟩)
          (ih _ (by simp only; omega) (by simp only; omega) (by simp only; omega))
  exact aux (q.x-p.x+(q.y-p.y)).toNat p (by omega) ⟨x,y⟩ (by omega)

theorem span_run (hm : 0 < m) (A : Inside m p) (B : Inside m q)
    (x : p.x ≤ q.x) (y : p.y ≤ q.y) (s : p.x = q.x ∨ p.y = q.y)
    (all : ∀ z : Cell, p.x ≤ z.x ∧ z.x ≤ q.x → p.y ≤ z.y ∧ z.y ≤ q.y → U (loc m z)) :
    Run m U p q :=
  lattice_span x y (fun z l r => ⟨between_inside hm A B l r s,all z l r⟩)

theorem row_run (hm : 3 ≤ m) (ha : Lane m a) (i : Int) :
    Run m (Row m i a) (leftC m i a) (rightC m i a) := by
  have lo := inside_left hm ha i
  have hi := inside_right hm ha i
  have lt := Int.mul_lt_mul_of_pos_left (show i+1 < i+m by omega) (show 0 < m by omega)
  apply span_run (by omega) lo hi (Int.le_refl _) (by simp only [leftC,rightC]; omega) (.inl rfl)
  intro z l r
  exact ⟨z,between_inside (by omega) lo hi l r (.inl rfl),rfl,by simp only [leftC,rightC] at l; omega⟩

theorem col_run (hm : 3 ≤ m) (ha : Lane m a) (i : Int) :
    Run m (Col m i a) (topC m i a) (botC m i a) := by
  have lo := inside_top hm ha i
  have hi := inside_bot hm ha i
  have lt := Int.mul_lt_mul_of_pos_left (show i-m+1 < i by omega) (show 0 < m by omega)
  apply span_run (by omega) lo hi (by simp only [topC,botC]; omega) (Int.le_refl _) (.inr rfl)
  intro z l r
  exact ⟨z,between_inside (by omega) lo hi l r (.inr rfl),rfl,by simp only [topC,botC] at r; omega⟩

theorem same_lane (hm : 0 < m) (ha : Lane m a) (hb : Lane m b)
    (e : m*i+a + m*m*k = m*i+b) : a = b := by
  have h := lift_band (lane_band ha i) k
  rw [e] at h
  have := band_unique hm h (lane_band hb i)
  have d : m*k = 0 := by omega
  rw [Int.mul_assoc,d,Int.mul_zero] at e
  omega

theorem row_unique (hm : 0 < m) (ha : Lane m a) (hb : Lane m b)
    (h : Row m i a z) (g : Row m i b z) : a = b := by
  obtain ⟨x,_,e,v⟩ := h
  obtain ⟨y,_,f,w⟩ := g
  obtain ⟨k,d⟩ := lift_exists (e.trans f.symm)
  exact same_lane (i:=i) (k:=k) hm ha hb (by rw [← v,← w,← d]; rfl)

theorem col_unique (hm : 0 < m) (ha : Lane m a) (hb : Lane m b)
    (h : Col m i a z) (g : Col m i b z) : a = b := by
  obtain ⟨x,_,e,v⟩ := h
  obtain ⟨y,_,f,w⟩ := g
  obtain ⟨k,d⟩ := lift_exists (e.trans f.symm)
  exact same_lane (i:=i) (k:=k) hm ha hb (by rw [← v,← w,← d]; rfl)

theorem row_col (hm : 0 < m) (ha : Lane m a) (hb : Lane m b)
    (h : Row m i a z) (g : Col m i b z) : False := by
  obtain ⟨x,_,e,v⟩ := h
  obtain ⟨y,⟨r,s,hr,hs,rs,sr⟩,f,w⟩ := g
  obtain ⟨k,d⟩ := lift_exists (e.trans f.symm)
  have vy : y.x = m*i+a + m*m*k := by rw [← d,← v]; rfl
  rw [vy] at hr
  rw [w] at hs
  have ri := band_unique hm hr (lift_band (lane_band ha i) k)
  have si := band_unique hm hs (lane_band hb i)
  have q := canon (j:=s-r) (k:=0) (l:=-k) hm (by omega) (by omega)
    (by rw [Int.mul_neg]; omega)
  omega

end Cylinder

/- From Cylinder/Turns.lean -/
namespace Cylinder

/-- The three bends join column a of group i to row i-a of the same
    group. In the lift, the intermediate row group is -1 and the
    intermediate column group is i+1. Here m = i+3. -/
def Bend (m i a : Int) (p : Cell) : Prop :=
  (p.x ≤ -m+(i-a) ∧ p.y = m*i+a) ∨
  (p.x = -m+(i-a) ∧ m*i+a ≤ p.y ∧ p.y ≤ m*(i+1)+a) ∨
  (-m+(i-a) ≤ p.x ∧ p.x ≤ m*i+(i-a) ∧ p.y = m*(i+1)+a) ∨
  (p.x = m*i+(i-a) ∧ m*(i+1)+a ≤ p.y ∧ p.y < m*(i+m))

def Turn (m i a : Int) (z : Cell) : Prop :=
  ∃ p, Bend m i a p ∧ loc m p = z

variable {m i a b : Int} {p q z : Cell}

theorem bend_run (hi : 0 ≤ i) (hm : m = i+3) (ha : 0 ≤ a ∧ a ≤ i) :
    Run m (Turn m i a) (topC m i a) (rightC m i (i-a)) := by
  have pos : 0 < m := by omega
  have u : Lane m a := by unfold Lane; omega
  have v : Lane m (i-a) := by unfold Lane; omega
  let X : Cell := ⟨-m+(i-a),m*i+a⟩
  let Y : Cell := ⟨-m+(i-a),m*(i+1)+a⟩
  let Z : Cell := ⟨m*i+(i-a),m*(i+1)+a⟩
  have bx : Band m (-1) (-m+(i-a)) := by
    simpa only [Int.mul_neg,Int.mul_one] using lane_band v (-1)
  have ix : Inside m X := ⟨-1,i,bx,lane_band u i,by omega,by omega⟩
  have iy : Inside m Y := ⟨-1,i+1,bx,lane_band u _,by omega,by omega⟩
  have iz : Inside m Z := ⟨i,i+1,lane_band v _,lane_band u _,by omega,by omega⟩
  have neg : m*(i-m+1) = -(m+m) := by
    rw [show i-m+1 = -(1+1) by omega,Int.mul_neg,Int.mul_add,Int.mul_one]
  have add : m*(i+1) = m*i+m := by rw [Int.mul_add,Int.mul_one]
  have bound := band_sep pos (lane_band u (i+1)) (band0 pos (i+m)) (by omega)
  have nonneg := Int.mul_nonneg (show 0 ≤ m by omega) hi
  have first : Run m (Turn m i a) (topC m i a) X := by
    apply span_run pos (inside_top (by omega) u _) ix (by simp only [topC,X]; omega)
      (Int.le_refl _) (.inr rfl)
    intro w x y
    simp only [topC,X] at x y
    exact ⟨w,.inl (by omega),rfl⟩
  have second : Run m (Turn m i a) X Y := by
    apply span_run pos ix iy (Int.le_refl _) (by simp only [X,Y]; omega) (.inl rfl)
    intro w x y
    simp only [X,Y] at x y
    exact ⟨w,.inr (.inl (by omega)),rfl⟩
  have third : Run m (Turn m i a) Y Z := by
    apply span_run pos iy iz (by simp only [Y,Z]; omega) (Int.le_refl _) (.inr rfl)
    intro w x y
    simp only [Y,Z] at x y
    exact ⟨w,.inr (.inr (.inl (by omega))),rfl⟩
  have fourth : Run m (Turn m i a) Z (rightC m i (i-a)) := by
    apply span_run pos iz (inside_right (by omega) v _) (Int.le_refl _)
      (by simp only [Z,rightC]; omega) (.inl rfl)
    intro w x y
    simp only [Z,rightC] at x y
    exact ⟨w,.inr (.inr (.inr (by omega))),rfl⟩
  exact first.join (second.join (third.join fourth))

theorem bend_height (hi : 0 ≤ i) (hm : m = i+3) (ha : 0 ≤ a ∧ a ≤ i)
    (h : Bend m i a p) : m*i ≤ p.y ∧ p.y < m*i+m*m := by
  have s := band_sep (show 0 < m by omega)
    (lane_band (show Lane m a by unfold Lane; omega) (i+1)) (band0 (by omega) (i+m)) (by omega)
  have x : m*(i+1) = m*i+m := by rw [Int.mul_add,Int.mul_one]
  have y : m*(i+m) = m*i+m*m := by rw [Int.mul_add]
  unfold Bend at h
  omega

theorem bend_unique (hi : 0 ≤ i) (hm : m = i+3) (ha : 0 ≤ a ∧ a ≤ i) (hb : 0 ≤ b ∧ b ≤ i)
    (h : Bend m i a p) (g : Bend m i b p) : a = b := by
  have x : m*(i+1) = m*i+m := by rw [Int.mul_add,Int.mul_one]
  have nonneg := Int.mul_nonneg (show 0 ≤ m by omega) hi
  unfold Bend at h g
  omega

theorem turn_unique (hi : 0 ≤ i) (hm : m = i+3) (ha : 0 ≤ a ∧ a ≤ i) (hb : 0 ≤ b ∧ b ≤ i)
    (h : Turn m i a z) (g : Turn m i b z) : a = b := by
  obtain ⟨p,h,e⟩ := h
  obtain ⟨q,g,f⟩ := g
  obtain ⟨k,eq⟩ := lift_exists (e.trans f.symm)
  have yp : 0 ≤ p.y-m*i ∧ p.y-m*i < m*m := by
    have := bend_height hi hm ha h
    omega
  have yq : 0 ≤ q.y-m*i ∧ q.y-m*i < m*m := by
    have := bend_height hi hm hb g
    omega
  have yn : q.y-m*i = (p.y-m*i) + m*m*k := by
    rw [← eq]; simp only [liftBy]; omega
  have y := canon (l:=k) (m:=m*m) (Int.mul_pos (by omega) (by omega)) yq yp yn
  have d : m*m*k = 0 := by omega
  have same : p = q := by
    rw [← eq]
    simp [liftBy,d]
  rw [← same] at g
  exact bend_unique hi hm ha hb h g

end Cylinder

/- From Cylinder/Segments.lean -/
namespace Cylinder

open Vertex

def Zone (t : Nat) (U : Cell → Prop) (a : Mark) (x : Vertex) : Prop :=
  x = seam a ∨ ∃ z, x = grid t z ∧ U z

def PathBit (t : Nat) (U : Cell → Prop) (a b : Mark) : Prop :=
  Walk Edge (fun x => Zone t U a x ∨ x = seam b) (seam a) (seam b)

variable {U : Cell → Prop} {t : Nat} {p q : Port} {i a : Int}

theorem piece_walk (hp : Fit (width t) p) (hq : Fit (width t) q)
    (w : Run (width t) U (entry (width t) p) (finish (width t) q)) :
    Walk (Piece t) (fun x => Zone t U (enterMark t p) x ∨ x = seam (exitMark t q))
      (seam (enterMark t p)) (seam (exitMark t q)) := by
  refine .step (.inl (.inl rfl)) (.enter p hp) ?_
  apply Walk.snoc _ (.leave q hq) (.inr rfl)
  exact w.map (fun x => grid t (loc (width t) x))
    (fun _ m => .inl (.inr ⟨_,rfl,m.2⟩)) (fun x y l r e => .move x y l.1 r.1 e)

theorem even_walk (ht : even t = true) (hp : Fit (width t) p) (hq : Fit (width t) q)
    (w : Run (width t) U (entry (width t) p) (finish (width t) q)) :
    PathBit t U (enterMark t p) (exitMark t q) :=
  (piece_walk hp hq w).map id (fun _ h => h)
    (fun _ _ _ _ e => ⟨t,by rw [ite_eq_left ht]; exact e⟩)

theorem odd_walk (ht : even t = false) (hp : Fit (width t) p) (hq : Fit (width t) q)
    (w : Run (width t) U (entry (width t) p) (finish (width t) q)) :
    PathBit t U (exitMark t q) (enterMark t p) := by
  have v := (piece_walk hp hq w).reverse (F:=Edge)
    (fun _ _ e => ⟨t,by simp [ht]; exact e⟩)
  apply v.grow
  intro x h
  rcases h with (h|h)|h
  · exact .inr h
  · exact .inl (.inr h)
  · exact .inl (.inl h)

theorem straight_pos (h : 0 ≤ a ∧ a ≤ i ∧ i < width t) :
    PathBit t (Row (width t) i a) ⟨t,⟨true,i,a⟩⟩ ⟨t+1,⟨true,i,a⟩⟩ := by
  have fit : Fit (width t) ⟨true,i,a⟩ := h
  have w : Run (width t) (Row (width t) i a)
      (entry (width t) ⟨true,i,a⟩) (finish (width t) ⟨true,i,a⟩) := row_run (wide t) fit.lane i
  cases ht : even t
  · simpa [exitMark,enterMark,ht] using odd_walk ht fit fit w
  · simpa [exitMark,enterMark,ht] using even_walk ht fit fit w

theorem straight_neg (h : 0 ≤ a ∧ a ≤ i ∧ i < width t) :
    PathBit t (Col (width t) i a) ⟨t+1,⟨false,i,a⟩⟩ ⟨t,⟨false,i,a⟩⟩ := by
  have fit : Fit (width t) ⟨false,i,a⟩ := h
  have w : Run (width t) (Col (width t) i a)
      (entry (width t) ⟨false,i,a⟩) (finish (width t) ⟨false,i,a⟩) := col_run (wide t) fit.lane i
  cases ht : even t
  · simpa [exitMark,enterMark,ht] using odd_walk ht fit fit w
  · simpa [exitMark,enterMark,ht] using even_walk ht fit fit w

theorem curved (ht : even t = true) (h : 0 ≤ a ∧ a ≤ (t:Int)) :
    PathBit t (Turn (width t) t a)
      ⟨t+1,⟨false,t,a⟩⟩ ⟨t+1,⟨true,t,(t:Int)-a⟩⟩ := by
  have fit : Fit (width t) ⟨false,t,a⟩ := by simp only [Fit,width]; omega
  have out : Fit (width t) ⟨true,t,(t:Int)-a⟩ := by simp only [Fit,width]; omega
  have w := bend_run (m:=width t) (by omega) rfl h
  simpa [exitMark,enterMark,ht] using even_walk ht fit out w

end Cylinder

/- From Cylinder/Rays.lean -/
namespace Cylinder

/-- A property holds for arbitrarily large natural numbers. -/
def Often (P : Nat → Prop) : Prop := ∀ n, ∃ k, n ≤ k ∧ P k

theorem Often.imp {P Q : Nat → Prop} (h : Often P) (f : ∀ k, P k → Q k) : Often Q := by
  intro n
  obtain ⟨k,g,p⟩ := h n
  exact ⟨k,g,f k p⟩

theorem often_or {P Q : Nat → Prop} (h : Often (fun k => P k ∨ Q k)) : Often P ∨ Often Q := by
  classical
  by_cases e : Often P
  · exact .inl e
  · unfold Often at e
    simp only [Classical.not_forall, not_exists, not_and] at e
    obtain ⟨n,f⟩ := e
    right
    intro m
    obtain ⟨k,g,d⟩ := h (max m n)
    exact ⟨k,by omega,d.resolve_left (f k (by omega))⟩

theorem often_bound {P : Nat → Nat → Prop} (n : Nat)
    (h : Often (fun k => ∃ a : Nat, a ≤ n ∧ P k a)) :
    ∃ a, a ≤ n ∧ Often (fun k => P k a) := by
  induction n with
  | zero =>
    refine ⟨0,by omega,h.imp ?_⟩
    rintro k ⟨a,m,p⟩
    have e : a = 0 := by omega
    exact e ▸ p
  | succ n ih =>
    have u : Often (fun k => P k (n+1) ∨ ∃ a : Nat, a ≤ n ∧ P k a) := by
      apply h.imp
      rintro k ⟨a,m,p⟩
      by_cases e : a = n+1
      · exact .inl (e ▸ p)
      · exact .inr ⟨a,by omega,p⟩
    rcases often_or u with g|g
    · exact ⟨n+1,by omega,g⟩
    · obtain ⟨a,l,d⟩ := ih g
      exact ⟨a,by omega,d⟩

theorem often_int {P : Nat → Int → Prop} (n : Int)
    (h : Often (fun k => ∃ a : Int, 0 ≤ a ∧ a ≤ n ∧ P k a)) :
    ∃ a, 0 ≤ a ∧ a ≤ n ∧ Often (fun k => P k a) := by
  have v : Often (fun k => ∃ a : Nat, a ≤ n.toNat ∧ P k a) := by
    apply h.imp
    rintro k ⟨a,l,w,p⟩
    exact ⟨a.toNat,by omega,by simpa only [Int.toNat_of_nonneg l] using p⟩
  obtain ⟨a,e,g⟩ := often_bound (P:=fun k a => P k a) _ v
  obtain ⟨_,_,b,l,w,_⟩ := h 0
  exact ⟨a,by omega,by omega,g⟩

theorem often_never {α : Type} {f : Nat → α} (inj : ∀ i j, f i = f j → i = j)
    {x : α} (h : Often (fun k => f k = x)) : False := by
  obtain ⟨i,_,h₁⟩ := h 0
  obtain ⟨j,l,h₂⟩ := h (i+1)
  have := inj i j (h₁.trans h₂.symm)
  omega

open Vertex

def Arm (forward : Bool) (f : Nat → Vertex) : Prop :=
  (∀ i j, f i = f j → i = j) ∧
  ∀ n, if forward then Edge (f n) (f (n+1)) else Edge (f (n+1)) (f n)

def Image (f : Nat → Vertex) (x : Vertex) : Prop := ∃ k, f k = x

variable {forward : Bool} {f : Nat → Vertex}

theorem arm_valid (A : Arm forward f) (n : Nat) : Valid (f n) := by
  have h := A.2 n
  split at h
  · exact (edge_valid h).1
  · exact (edge_valid h).2

theorem arm_no_cell (A : Arm forward f) (t : Nat)
    (h : Often (fun k => ∃ p, f k = grid t p)) : False := by
  let B := width t * width t
  have g : Often (fun k => ∃ x, 0 ≤ x ∧ x ≤ B ∧
      ∃ y, 0 ≤ y ∧ y ≤ B ∧ f k = grid t ⟨x,y⟩) := by
    apply h.imp
    rintro k ⟨⟨x,y⟩,e⟩
    have u := arm_valid A k
    rw [e] at u
    change 0 ≤ x ∧ x < B ∧ 0 < y ∧ y < B at u
    exact ⟨x,by omega,by omega,y,by omega,by omega,e⟩
  obtain ⟨x,_,_,h₁⟩ := often_int B g
  obtain ⟨y,_,_,h₂⟩ := often_int B h₁
  exact often_never A.1 h₂

theorem arm_seams (A : Arm forward f) : Often (fun k => ∃ x, f k = seam x) := by
  classical
  apply Classical.byContradiction
  intro h
  unfold Often at h
  simp only [Classical.not_forall,not_exists,not_and] at h
  obtain ⟨n,h⟩ := h
  have cell (k : Nat) (nk : n ≤ k) : ∃ t p, f k = grid t p := by
    cases e : f k with
    | seam x => exact False.elim (h k nk x e)
    | grid t p => exact ⟨t,p,rfl⟩
  obtain ⟨t,p,v⟩ := cell n (Nat.le_refl _)
  have fixed (k : Nat) (nk : n ≤ k) : ∃ q, f k = grid t q := by
    induction nk with
    | refl => exact ⟨p,v⟩
    | @step k le ih =>
      obtain ⟨q,g⟩ := ih
      obtain ⟨s,w,e⟩ := cell (k+1) (Nat.le.step le)
      have u := A.2 k
      rw [g,e] at u
      have st : s = t := by
        split at u
        · exact (grid_same u).symm
        · exact grid_same u
      exact ⟨w,st ▸ e⟩
  exact arm_no_cell A t (fun m => ⟨max m n,by omega,fixed _ (by omega)⟩)

theorem arm_unbounded (A : Arm forward f) (n B : Nat) :
    ∃ k x, n ≤ k ∧ B < x.level ∧ f k = seam x := by
  classical
  apply Classical.byContradiction
  intro h
  simp only [not_exists,not_and] at h
  have g : Often (fun k => ∃ t, t ≤ B ∧ ∃ p, f k = seam ⟨t,p⟩) := by
    intro m
    obtain ⟨k,l,⟨t,p⟩,e⟩ := arm_seams A (max m n)
    have no : ¬ B < t := fun lt => h k ⟨t,p⟩ (by omega) lt e
    exact ⟨k,by omega,t,by omega,p,e⟩
  obtain ⟨t,_,g⟩ := often_bound B g
  have r : Often (fun k => ∃ i, 0 ≤ i ∧ i ≤ width t ∧
      ∃ a, 0 ≤ a ∧ a ≤ i ∧ ∃ sign, f k = seam ⟨t,⟨sign,i,a⟩⟩) := by
    apply g.imp
    rintro k ⟨⟨b,i,a⟩,e⟩
    have u := arm_valid A k
    rw [e] at u
    change 0 ≤ a ∧ a ≤ i ∧ i < width t at u
    exact ⟨i,by omega,by omega,a,by omega,by omega,b,e⟩
  obtain ⟨i,_,_,g⟩ := often_int _ r
  obtain ⟨a,_,_,g⟩ := often_int _ g
  have b : Often (fun k => f k = seam ⟨t,⟨true,i,a⟩⟩ ∨ f k = seam ⟨t,⟨false,i,a⟩⟩) := by
    apply g.imp
    rintro k ⟨s,e⟩
    cases s
    · exact .inr e
    · exact .inl e
  rcases often_or b with l|l <;> exact often_never A.1 l

end Cylinder

/- From Cylinder/Jumps.lean -/
namespace Cylinder

open Vertex

abbrev Travel (U : Vertex → Prop) := Walk (Jump U) (Marks U)

/-- Compress all completed trips, retaining the segment after the last seam. -/
inductive Seen (U : Vertex → Prop) (a : Mark) : Vertex → Prop where
  | door {b : Mark} (past : Travel U a b) : Seen U a (seam b)
  | inside {b : Mark} {t : Nat} {c d : Cell} (past : Travel U a b)
      (inlet : Edge (seam b) (grid t c))
      (segment : Walk (Core Edge t) (Strip U t) c d) : Seen U a (grid t d)

variable {U : Vertex → Prop} {a b : Mark} {x y : Vertex}

theorem seen_next (v : Seen U a x) (e : Edge x y) (m : U y) : Seen U a y := by
  cases v with
  | door r =>
    cases y with
    | seam => exact False.elim (no_seam_edge e)
    | grid => exact .inside r e (.stop m)
  | @inside b t c d r h s =>
    cases y with
    | seam w => exact .door (r.snoc ⟨t,c,d,h,s,e⟩ m)
    | grid k z =>
      have u := grid_same e
      subst k
      exact .inside r h (s.snoc e m)

theorem seen_walk (w : Walk Edge U x y) (v : Seen U a x) : Seen U a y := by
  induction w with
  | stop => exact v
  | step _ e r ih => exact ih (seen_next v e r.first)

theorem compress (w : Walk Edge U (seam a) (seam b)) : Travel U a b := by
  have v := seen_walk w (Seen.door (a:=a) (.stop w.first))
  cases v with
  | door h => exact h

theorem arm_segment {f : Nat → Vertex} {dir : Bool} (A : Arm dir f)
    {n k : Nat} (le : n ≤ k) :
    if dir then Walk Edge (Image f) (f n) (f k) else Walk Edge (Image f) (f k) (f n) := by
  induction le with
  | refl => simp only [ite_self]; exact .stop ⟨_,rfl⟩
  | @step i _ ih =>
    have e := A.2 i
    cases dir
    · simp at e ih ⊢
      exact .step ⟨_,rfl⟩ e ih
    · simp at e ih ⊢
      exact ih.snoc e ⟨_,rfl⟩

def Up (U : Vertex → Prop) (t : Nat) : Prop :=
  ∃ a b, a.level ≤ t ∧ t < b.level ∧ Travel U a b

def Down (U : Vertex → Prop) (t : Nat) : Prop :=
  ∃ a b, a.level ≤ t ∧ t < b.level ∧ Travel U b a

theorem arm_up {f : Nat → Vertex} (A : Arm true f) :
    ∃ B, ∀ t, B ≤ t → Up (Image f) t := by
  obtain ⟨n,a,_,_,e⟩ := arm_unbounded A 0 0
  refine ⟨a.level,?_⟩
  intro t le
  obtain ⟨k,b,nk,lt,g⟩ := arm_unbounded A n t
  refine ⟨a,b,le,lt,compress ?_⟩
  rw [← e,← g]
  exact arm_segment A nk

theorem arm_down {f : Nat → Vertex} (A : Arm false f) :
    ∃ B, ∀ t, B ≤ t → Down (Image f) t := by
  obtain ⟨n,a,_,_,e⟩ := arm_unbounded A 0 0
  refine ⟨a.level,?_⟩
  intro t le
  obtain ⟨k,b,nk,lt,g⟩ := arm_unbounded A n t
  refine ⟨a,b,le,lt,compress ?_⟩
  rw [← e,← g]
  exact arm_segment A nk

theorem jump_range {t : Nat} (w : Trip Edge U t a b) :
    (a.level = t ∨ a.level = t+1) ∧ (b.level = t ∨ b.level = t+1) := by
  have h := classify w
  split at h <;> obtain ⟨p,q,e,f,_⟩ := h <;> subst a b <;>
    simp only [enterMark,exitMark] <;> split <;> split <;> omega

theorem as_mark {n : Nat} {x : Mark} (e : x.level = n) : x = ⟨n,x.port⟩ := by
  rw [← e]

theorem travel_up {t : Nat} (A : Travel U a b) (l : a.level ≤ t) (r : t < b.level) :
    ∃ p q, Marks U ⟨t,p⟩ ∧ Marks U ⟨t+1,q⟩ ∧ Trip Edge U t ⟨t,p⟩ ⟨t+1,q⟩ := by
  induction A with
  | stop => omega
  | @step x y z u e v ih =>
    by_cases h : y.level ≤ t
    · exact ih h r
    obtain ⟨s,w⟩ := e
    have := jump_range w
    have eq : s = t := by omega
    subst s
    have ex : x = ⟨t,x.port⟩ := as_mark (by omega)
    have ey : y = ⟨t+1,y.port⟩ := as_mark (by omega)
    exact ⟨x.port,y.port,ex ▸ u,ey ▸ v.first,by simpa only [← ex, ← ey] using w⟩

theorem travel_down_mark {t : Nat} (A : Travel U a b) (l : b.level ≤ t) (r : t < a.level) :
    ∃ p q, Marks U ⟨t+1,p⟩ ∧ Marks U ⟨t,q⟩ ∧ Trip Edge U t ⟨t+1,p⟩ ⟨t,q⟩ := by
  induction A with
  | stop => omega
  | @step x y z u e v ih =>
    by_cases h : t < y.level
    · exact ih l h
    obtain ⟨s,w⟩ := e
    have := jump_range w
    have eq : s = t := by omega
    subst s
    have ex : x = ⟨t+1,x.port⟩ := as_mark (by omega)
    have ey : y = ⟨t,y.port⟩ := as_mark (by omega)
    exact ⟨x.port,y.port,ex ▸ u,ey ▸ v.first,by simpa only [← ex,← ey] using w⟩

theorem travel_down {t : Nat} (A : Travel U a b) (l : b.level ≤ t) (r : t < a.level) :
    ∃ p q, Trip Edge U t ⟨t+1,p⟩ ⟨t,q⟩ := by
  obtain ⟨p,q,_,_,w⟩ := travel_down_mark A l r
  exact ⟨p,q,w⟩

end Cylinder

/- From Cylinder/Boundary.lean -/
namespace Cylinder

/-- This records the actual direction of travel across a strip. -/
def Link (U : Vertex → Prop) (t : Nat) (p q : Port) : Prop :=
  if even t then Local (width t) (Strip U t) p q else Local (width t) (Strip U t) q p

abbrev Locked (V : Vertex → Prop) (t : Nat) (i : Int) := Guard (width t) (Strip V t) i

variable {U V : Vertex → Prop} {t : Nat} {x y : Mark} {p q : Port} {i j : Int}

theorem shape (h : Trip Edge U t x y) :
    x.level = (if x.port.pos then t else t+1) ∧
    y.level = (if y.port.pos then t+1 else t) ∧ Link U t x.port y.port := by
  have v := classify h
  cases ht : even t <;> simp [ht] at v <;> obtain ⟨p,q,e,f,X⟩ := v <;> subst x y <;>
    cases ep : p.pos <;> cases eq : q.pos <;> simp [Link,enterMark,exitMark,ht,ep,eq,X]

theorem shape_up (h : Trip Edge U t x y) (l : x.level = t) (r : y.level = t+1) :
    x.port.pos = true ∧ y.port.pos = true ∧ Link U t x.port y.port := by
  obtain ⟨u,v,w⟩ := shape h
  exact ⟨by split at u <;> simp_all,by split at v <;> simp_all,w⟩

theorem shape_down (h : Trip Edge U t x y) (l : x.level = t+1) (r : y.level = t) :
    x.port.pos = false ∧ y.port.pos = false ∧ Link U t x.port y.port := by
  obtain ⟨u,v,w⟩ := shape h
  exact ⟨by split at u <;> simp_all,by split at v <;> simp_all,w⟩

theorem separate_strip (S : Separate U V) (t : Nat) : Separate (Strip U t) (Strip V t) :=
  fun _ a b => S _ a b

theorem lock_exists (S : Separate U V) (a : Up U t) (b : Down V t) : ∃ i, Locked V t i := by
  obtain ⟨_,_,l,r,A⟩ := a
  obtain ⟨_,_,m,n,B⟩ := b
  obtain ⟨p,q,_,_,hp⟩ := travel_up A l r
  obtain ⟨v,w,hv⟩ := travel_down B m n
  obtain ⟨e,f,X⟩ := shape_up hp rfl rfl
  obtain ⟨g,h,Y⟩ := shape_down hv rfl rfl
  unfold Link at X Y
  split at X
  next evenEq =>
    rw [ite_eq_left evenEq] at Y
    exact ⟨_,(guard_of_pair (width_pos _) (separate_strip S _) X e f Y g h).2⟩
  next oddEq =>
    rw [ite_eq_right oddEq] at Y
    exact ⟨_,(guard_of_pair (width_pos _) (separate_strip S _) X f e Y h g).2⟩

theorem force_link (S : Separate U V) (G : Locked V t i) (A : Link U t p q)
    (e : p.pos = true) (f : q.pos = true) : p.g = i ∧ q.g = i ∧ Fit (width t) p := by
  unfold Link at A
  split at A
  · have := forced (width_pos _) (separate_strip S _) G A e f
    exact ⟨this.1,this.2,A.1⟩
  · have := forced (width_pos _) (separate_strip S _) G A f e
    exact ⟨this.2,this.1,A.2.1⟩

theorem port_hit (S : Separate U V) (G : Locked V t i) (a : Up U t) :
    ∃ z, 0 ≤ z ∧ z ≤ i ∧ Marks U ⟨t,⟨true,i,z⟩⟩ := by
  obtain ⟨_,_,l,r,A⟩ := a
  obtain ⟨p,q,u,_,hp⟩ := travel_up A l r
  obtain ⟨e,f,X⟩ := shape_up hp rfl rfl
  obtain ⟨pg,_,fit⟩ := force_link S G X e f
  change p.g = i at pg
  change p.pos = true at e
  change Fit _ p at fit
  refine ⟨p.a,fit.1,by rw [← pg]; exact fit.2.1,?_⟩
  rw [← pg,← e]
  exact u

def Cyclic (i j a : Int) : Prop :=
  (i < j ∧ i ≤ a ∧ a < j) ∨ (j < i ∧ (i ≤ a ∨ a < j))

/-- The allowed subset of a separating seam depends on the port sign. -/
def Sector (orientation : Bool) (i j : Int) (p : Port) : Prop :=
  if p.pos then
    if orientation then Cyclic (-i) (-j) (-p.g) else Cyclic i j p.g
  else
    if orientation then Cyclic j i p.g else Cyclic (-j) (-i) (-p.g)

theorem initial_sector (or : Bool) (neq : i ≠ j) (e : p.pos = true) (g : p.g = i) :
    Sector or i j p := by
  cases or <;> simp [Sector,Cyclic,e,g] <;> omega

theorem final_sector (or : Bool) (e : p.pos = true) (g : p.g = j)
    (v : Sector or i j p) : False := by
  cases or <;> simp [Sector,Cyclic,e,g] at v <;> omega

theorem right_excursion (S : Separate U V) (G : Locked V (t+1) j)
    (A : Link U (t+1) p q) (e : p.pos = true) (f : q.pos = false)
    (v : Sector (even t) i j p) : Sector (even t) i j q := by
  unfold Link at A
  rw [alternate] at A
  cases h : even t <;> simp [h] at A
  · have u := excursion (width_pos _) (separate_strip S _) G A (by simp [e,f])
    simp [Sector,Cyclic,e,f,h] at v ⊢
    unfold Advance at u
    omega
  · have u := excursion (width_pos _) (separate_strip S _) G A (by simp [e,f])
    simp [Sector,Cyclic,e,f,h] at v ⊢
    unfold Advance at u
    omega

theorem left_excursion (S : Separate U V) (G : Locked V t i)
    (A : Link U t p q) (e : p.pos = false) (f : q.pos = true)
    (v : Sector (even t) i j p) : Sector (even t) i j q := by
  unfold Link at A
  cases h : even t <;> simp [h] at A
  · have u := excursion (width_pos _) (separate_strip S _) G A (by simp [e,f])
    simp [Sector,Cyclic,e,f,h] at v ⊢
    unfold Advance at u
    omega
  · have u := excursion (width_pos _) (separate_strip S _) G A (by simp [e,f])
    simp [Sector,Cyclic,e,f,h] at v ⊢
    unfold Advance at u
    omega

end Cylinder

/- From Cylinder/Connections.lean -/
namespace Cylinder

open Vertex

variable {m i j a b : Int} {t : Nat} {p q : Port}

def Free (m : Int) := Run m (fun _ => True)

theorem low_bend (hm : 3 ≤ m) (ha : Lane m a) (hb : Lane m b)
    (lo : i < j) (hi : j < i+m) :
    Free m (leftC m i a) (botC m j b) := by
  have pos : 0 < m := by omega
  let z : Cell := ⟨m*i+a,m*j+b⟩
  have iz : Inside m z := ⟨i,j,lane_band ha _,lane_band hb _,lo,hi⟩
  have e := band_sep pos (lane_band ha i) (band0 pos j) lo
  have v := Int.mul_le_mul_of_nonneg_left (show i+1 ≤ j by omega) (show 0 ≤ m by omega)
  unfold Lane at hb
  apply Walk.join (y:=z)
  · exact span_run pos (inside_left hm ha _) iz (Int.le_refl _)
      (by simp only [leftC,z]; omega) (.inl rfl) (fun _ _ _ => True.intro)
  · exact span_run pos iz (inside_bot hm hb _) (by simp only [botC,z]; omega)
      (Int.le_refl _) (.inr rfl) (fun _ _ _ => True.intro)

theorem high_bend (hm : 3 ≤ m) (ha : Lane m a) (hb : Lane m b)
    (lo : j < i) (hi : i < j+m) :
    Free m (topC m i a) (rightC m j b) := by
  have pos : 0 < m := by omega
  let z : Cell := ⟨m*j+b,m*i+a⟩
  have iz : Inside m z := ⟨j,i,lane_band hb _,lane_band ha _,lo,hi⟩
  have e := band_sep pos (lane_band ha i) (band0 pos (j+m)) hi
  have v := Int.mul_le_mul_of_nonneg_left (show i-m+1 ≤ j by omega) (show 0 ≤ m by omega)
  unfold Lane at hb
  apply Walk.join (y:=z)
  · exact span_run pos (inside_top hm ha _) iz (by simp only [topC,z]; omega)
      (Int.le_refl _) (.inr rfl) (fun _ _ _ => True.intro)
  · exact span_run pos iz (inside_right hm hb _) (Int.le_refl _)
      (by simp only [rightC,z]; omega) (.inl rfl) (fun _ _ _ => True.intro)

theorem one_bend (hm : 3 ≤ m) (hp : Fit m p) (hq : Fit m q)
    (e : p.pos ≠ q.pos) (u : p.g ≠ q.g) :
    ∃ k, Free m (entry m p) (liftBy m k (finish m q)) := by
  have rp := hp.range
  have rq := hq.range
  cases h : p.pos <;> cases g : q.pos
  · exact False.elim (e (h.trans g.symm))
  · simp [entry,finish,h,g,lift_right]
    by_cases z : q.g < p.g
    · exact ⟨0,high_bend hm hp.lane hq.lane (by rw [Int.mul_zero]; omega)
        (by rw [Int.mul_zero]; omega)⟩
    · exact ⟨-1,high_bend hm hp.lane hq.lane (by rw [Int.mul_neg,Int.mul_one]; omega)
        (by rw [Int.mul_neg,Int.mul_one]; omega)⟩
  · simp [entry,finish,h,g,lift_bot]
    by_cases z : p.g < q.g
    · exact ⟨0,low_bend hm hp.lane hq.lane (by rw [Int.mul_zero]; omega)
        (by rw [Int.mul_zero]; omega)⟩
    · exact ⟨1,low_bend hm hp.lane hq.lane (by rw [Int.mul_one]; omega)
        (by rw [Int.mul_one]; omega)⟩
  · exact False.elim (e (h.trans g.symm))

def height : Vertex → Nat
  | seam x => x.level
  | grid k _ => k

def Window (t : Nat) (v : Vertex) : Prop := t ≤ height v ∧ height v ≤ t+1

theorem bent_piece (hp : Fit (width t) p) (hq : Fit (width t) q)
    (e : p.pos ≠ q.pos) (u : p.g ≠ q.g) :
    Walk (Piece t) (Window t) (seam (enterMark t p)) (seam (exitMark t q)) := by
  obtain ⟨k,X⟩ := one_bend (wide t) hp hq e u
  have first : Window t (seam (enterMark t p)) := by
    simp only [Window,height,enterMark]; split <;> omega
  have last : Window t (seam (exitMark t q)) := by
    simp only [Window,height,exitMark]; split <;> omega
  have ex := Piece.leave q hq
  rw [← loc_lift (width t) k (finish (width t) q)] at ex
  refine .step first (.enter p hp) (Walk.snoc ?_ ex last)
  exact X.map (fun x => grid t (loc (width t) x)) (fun _ _ => ⟨Nat.le_refl _,Nat.le_succ _⟩)
    (fun x y l r step => .move x y l.1 r.1 step)

theorem bent_edge (hp : Fit (width t) p) (hq : Fit (width t) q)
    (e : p.pos ≠ q.pos) (u : p.g ≠ q.g) :
    Walk Edge (Window t)
      (seam ⟨if p.pos then t else t+1,p⟩) (seam ⟨if q.pos then t+1 else t,q⟩) := by
  cases ht : even t
  · have X := (bent_piece hq hp (Ne.symm e) (Ne.symm u)).reverse (F:=Edge)
      (fun _ _ r => ⟨t,by simp [ht]; exact r⟩)
    cases h : p.pos <;> cases g : q.pos <;> simpa [ht,h,g,enterMark,exitMark] using X
  · have X := (bent_piece hp hq e u).map (F:=Edge) (V:=Window t) id (fun _ w => w)
      (fun _ _ _ _ r => ⟨t,by simp [ht]; exact r⟩)
    cases h : p.pos <;> cases g : q.pos <;> simpa [ht,h,g,enterMark,exitMark] using X

def BandWindow (t : Nat) (x : Vertex) : Prop := t ≤ height x ∧ height x ≤ t+2

def Across (t : Nat) (p q : Port) : Prop :=
  Walk Edge (BandWindow t) (seam ⟨t+1,p⟩) (seam ⟨t+1,q⟩)

theorem across_one (hp : Fit (width t) p) (hq : Fit (width t) q)
    (e : p.pos ≠ q.pos) (u : p.g ≠ q.g) : Across t p q := by
  cases h : p.pos <;> cases g : q.pos
  · exact False.elim (e (h.trans g.symm))
  · have X := bent_edge hp hq e u
    simp [h,g] at X
    exact X.grow (by intro x m; unfold Window at m; unfold BandWindow; omega)
  · have hp' : Fit (width (t+1)) p := by unfold Fit width at *; omega
    have hq' : Fit (width (t+1)) q := by unfold Fit width at *; omega
    have X := bent_edge hp' hq' e u
    simp only [h,g,Bool.false_eq_true,ite_true,ite_false] at X
    exact X.grow (by intro x m; unfold Window at m; unfold BandWindow; omega)
  · exact False.elim (e (h.trans g.symm))

theorem auxiliary_port (t : Nat) (s : Bool) (x y : Int) :
    ∃ r : Port, Fit (width t) r ∧ r.pos = s ∧ x ≠ r.g ∧ y ≠ r.g := by
  have g := wide t
  by_cases a : x ≠ 0 ∧ y ≠ 0
  · exact ⟨⟨s,0,0⟩,by simp [Fit]; omega,rfl,a⟩
  by_cases b : x ≠ 1 ∧ y ≠ 1
  · exact ⟨⟨s,1,0⟩,by simp [Fit]; omega,rfl,b⟩
  exact ⟨⟨s,2,0⟩,by simp [Fit]; omega,rfl,by simp; omega⟩

theorem across_same (hp : Fit (width t) p) (hq : Fit (width t) q)
    (e : p.pos = q.pos) : Across t p q := by
  obtain ⟨r,hr,w,x,y⟩ := auxiliary_port t (!p.pos) p.g q.g
  exact Walk.join (across_one hp hr (by rw [w]; simp) x)
    (across_one hr hq (by rw [w,e]; simp) (Ne.symm y))

theorem across_all (hp : Fit (width t) p) (hq : Fit (width t) q) : Across t p q := by
  by_cases e : p.pos = q.pos
  · exact across_same hp hq e
  obtain ⟨r,hr,w,_,y⟩ := auxiliary_port t p.pos p.g q.g
  exact Walk.join (across_same hp hr w.symm) (across_one hr hq (by rw [w]; exact e) (Ne.symm y))

theorem fits_link {U : Vertex → Prop} (h : Link U t p q) :
    Fit (width t) p ∧ Fit (width t) q := by
  unfold Link at h
  split at h
  · exact ⟨h.1,h.2.1⟩
  · exact ⟨h.2.1,h.1⟩

theorem arm_port {dir : Bool} {f : Nat → Vertex} (A : Arm dir f) :
    ∃ N, ∀ t, N ≤ t → ∃ p, Fit (width t) p ∧ Image f (seam ⟨t+1,p⟩) := by
  cases dir
  · obtain ⟨N,h⟩ := arm_down A
    refine ⟨N,?_⟩
    intro k le
    obtain ⟨_,_,l,r,w⟩ := h k le
    obtain ⟨p,q,m,_,X⟩ := travel_down_mark w l r
    exact ⟨p,(fits_link (shape X).2.2).1,m⟩
  · obtain ⟨N,h⟩ := arm_up A
    refine ⟨N,?_⟩
    intro k le
    obtain ⟨_,_,l,r,w⟩ := h k le
    obtain ⟨p,q,_,m,X⟩ := travel_up w l r
    exact ⟨q,(fits_link (shape X).2.2).2,m⟩

end Cylinder

/- From Cylinder/Countable.lean -/
namespace Cylinder

/-- An elementary coding suffices both for countability and for a
    finite bound on the set of possible neighbours of any vertex. -/
def pairN (a b : Nat) : Nat := (a+b)*(a+b)+a

theorem pairN_le {a b c d : Nat} (h : a ≤ c) (k : b ≤ d) : pairN a b ≤ pairN c d :=
  Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add h k) (Nat.add_le_add h k)) h

theorem pairN_lt {a b c d : Nat} (h : a+b < c+d) : pairN a b < pairN c d := by
  have v := Nat.mul_le_mul (show a+b+1 ≤ c+d from h) (show a+b+1 ≤ c+d from h)
  rw [Nat.succ_mul,Nat.mul_succ] at v
  unfold pairN
  omega

theorem pairN_inj {a b c d : Nat} (h : pairN a b = pairN c d) : a = c ∧ b = d := by
  have l : ¬ a+b < c+d := fun g => (Nat.ne_of_lt (pairN_lt g)) h
  have r : ¬ c+d < a+b := fun g => (Nat.ne_of_lt (pairN_lt g)) h.symm
  have e : a+b = c+d := by omega
  unfold pairN at h
  rw [e] at h
  omega

def intKey (x : Int) : Nat := if x < 0 then 2*x.natAbs+1 else 2*x.natAbs

theorem intKey_inj {x y : Int} (e : intKey x = intKey y) : x = y := by
  unfold intKey at e
  split at e <;> split at e <;> omega

def code : Vertex → Nat
  | .seam x => pairN x.level (pairN (if x.port.pos then 1 else 0)
      (pairN (intKey x.port.g) (intKey x.port.a)))
  | .grid t z => pairN t (pairN 2 (pairN (intKey z.x) (intKey z.y)))

theorem code_inj (x y : Vertex) (e : code x = code y) : x = y := by
  cases x <;> cases y <;> simp only [code] at e
  · rename_i u v
    obtain ⟨l,h⟩ := pairN_inj e
    obtain ⟨r,g⟩ := pairN_inj h
    obtain ⟨a,b⟩ := pairN_inj g
    cases u with
    | mk m p =>
      cases v with
      | mk n q =>
        cases p; cases q
        simp only at l r a b
        have := intKey_inj a
        have := intKey_inj b
        split at r <;> split at r <;> simp_all
  · have := (pairN_inj (pairN_inj e).2).1
    split at this <;> omega
  · have := (pairN_inj (pairN_inj e).2).1
    split at this <;> omega
  · rename_i _ c _ d
    obtain ⟨l,h⟩ := pairN_inj e
    obtain ⟨a,b⟩ := pairN_inj (pairN_inj h).2
    have ax := intKey_inj a
    have byEq := intKey_inj b
    cases c; cases d
    simp_all

def localBound (n : Nat) : Nat :=
  let b := 2*(width n * width n).toNat
  pairN n (pairN 2 (pairN b b))

theorem code_bound (n : Nat) (x : Vertex) (v : Valid x) (le : height x ≤ n) :
    code x ≤ localBound n := by
  have big : width (height x) ≤ width n := by unfold width; omega
  have pos := wide n
  have lo : width n ≤ width n * width n := by
    have h := Int.mul_le_mul_of_nonneg_left (show 1 ≤ width n by omega) (show 0 ≤ width n by omega)
    rw [Int.mul_one] at h
    exact h
  have top : width (height x) * width (height x) ≤ width n * width n := by
    have p := wide (height x)
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left big (by omega))
      (Int.mul_le_mul_of_nonneg_right big (by omega))
  cases x with
  | seam a =>
    change a.level ≤ n at le
    change width a.level ≤ width n at big
    change Fit _ _ at v
    unfold Fit at v
    apply pairN_le le
    apply pairN_le (by split <;> omega)
    apply pairN_le <;> unfold intKey <;> split <;> omega
  | grid t z =>
    change t ≤ n at le
    change width t * width t ≤ width n * width n at top
    change GridOK t z at v
    unfold GridOK at v
    apply pairN_le le
    apply pairN_le (Nat.le_refl _)
    apply pairN_le <;> unfold intKey <;> split <;> omega

theorem piece_level {t : Nat} {x y : Vertex} (h : Piece t x y) :
    height y ≤ height x + 1 ∧ height x ≤ height y + 1 := by
  cases h <;> simp only [height,enterMark,exitMark] <;> try split <;> omega
  omega

theorem around (x : Vertex) :
    ∃ B, ∀ y, Edge x y ∨ Edge y x → code y ≤ B := by
  refine ⟨localBound (height x + 1),?_⟩
  intro y h
  rcases h with e|e
  · apply code_bound _ y (edge_valid e).2
    obtain ⟨t,h⟩ := e
    split at h
    · exact (piece_level h).1
    · exact (piece_level h).2
  · apply code_bound _ y (edge_valid e).1
    obtain ⟨t,h⟩ := e
    split at h
    · exact (piece_level h).2
    · exact (piece_level h).1

end Cylinder

/- From Cylinder/Lines.lean -/
/-! Gluing finite walks in successive disjoint sets into a directed line. -/
namespace Cylinder

variable {α : Type} {E : α → α → Prop} {U : α → Prop} {a b : α}

structure Simple (E : α → α → Prop) (U : α → Prop) (a b : α) where
  len : Nat
  atN : Nat → α
  head : atN 0 = a
  last : atN len = b
  mem : ∀ i, i ≤ len → U (atN i)
  next : ∀ i, i < len → E (atN i) (atN (i+1))
  unique : ∀ i j, i ≤ len → j ≤ len → atN i = atN j → i = j

theorem simplify_walk (h : Walk E U a b) : Nonempty (Simple E U a b) := by
  classical
  induction h with
  | @stop a m =>
    exact ⟨⟨0,fun _ => a,rfl,rfl,fun _ _ => m,by intro i h; omega,by intro i j u v _; omega⟩⟩
  | @step a b c m e _ ih =>
    obtain ⟨p⟩ := ih
    by_cases q : ∃ k, k ≤ p.len ∧ p.atN k = a
    · obtain ⟨k,l,eq⟩ := q
      refine ⟨⟨p.len-k,fun i => p.atN (k+i),eq,?_,?_,?_,?_⟩⟩
      · change p.atN (k+(p.len-k)) = c
        rw [show k+(p.len-k) = p.len by omega]
        exact p.last
      · intro i g
        exact p.mem _ (by omega)
      · intro i g
        exact p.next (k+i) (by omega)
      · intro i j il jl v
        have := p.unique (k+i) (k+j) (by omega) (by omega) v
        omega
    · let f : Nat → α := fun n => match n with
        | 0 => a
        | i+1 => p.atN i
      refine ⟨⟨p.len+1,f,rfl,p.last,?_,?_,?_⟩⟩
      · rintro (_|i) l
        · exact m
        · exact p.mem i (by omega)
      · rintro (_|i) l
        · change E a (p.atN 0)
          rw [p.head]
          exact e
        · exact p.next i (by omega)
      · rintro (_|i) (_|j) il jl v
        · rfl
        · exact False.elim (q ⟨j,by omega,v.symm⟩)
        · exact False.elim (q ⟨i,by omega,v⟩)
        · exact congrArg Nat.succ (p.unique i j (by omega) (by omega) v)

theorem order_chain (R : α → α → Prop) (t : ∀ x y z, R x y → R y z → R x z)
    (f : Int → α) (h : ∀ z, R (f z) (f (z+1))) (x y : Int) (l : x < y) : R (f x) (f y) := by
  have v (n : Nat) : R (f x) (f (x+n+1)) := by
    induction n with
    | zero => simpa using h x
    | succ n ih =>
      have u := t _ _ _ ih (h (x+n+1))
      rw [show x+((n+1 : Nat):Int)+1 = x+n+1+1 by omega]
      exact u
  have u := v (y-x-1).toNat
  rw [show x+((y-x-1).toNat : Int)+1 = y by omega] at u
  exact u

def iterateFrom (f : α → α) (a : α) : Nat → α
  | 0 => a
  | n+1 => f (iterateFrom f a n)

theorem line_of_steps (x : α) (R : α → α → Prop)
    (irr : ∀ y, ¬ R y y) (trans : ∀ u v w, R u v → R v w → R u w)
    (succ : ∀ u, ∃ v, R u v ∧ E u v) (pred : ∀ v, ∃ u, R u v ∧ E u v) :
    ∃ f : Int → α, (∀ z, E (f z) (f (z+1))) ∧ (∀ i j, f i = f j → i = j) := by
  obtain ⟨s,hs⟩ := Classical.skolem.mp succ
  obtain ⟨p,hp⟩ := Classical.skolem.mp pred
  let f : Int → α
    | .ofNat n => iterateFrom s x n
    | .negSucc n => iterateFrom p x (n+1)
  have both (z : Int) : R (f z) (f (z+1)) ∧ E (f z) (f (z+1)) := by
    cases z with
    | ofNat n =>
      rw [show Int.ofNat n + 1 = Int.ofNat (n+1) by rfl]
      exact hs (iterateFrom s x n)
    | negSucc n =>
      cases n with
      | zero => exact hp x
      | succ n =>
        rw [show Int.negSucc (n+1) + 1 = Int.negSucc n by omega]
        exact hp (iterateFrom p x (n+1))
  refine ⟨f,fun z => (both z).2,?_⟩
  intro i j eq
  have str := order_chain R trans f (fun z => (both z).1)
  rcases Int.lt_trichotomy i j with l|l|l
  · have := str i j l
    rw [eq] at this
    exact False.elim (irr _ this)
  · exact l
  · have := str j i l
    rw [eq] at this
    exact False.elim (irr _ this)

structure Chain (E : α → α → Prop) where
  mark : Int → α
  zone : Int → α → Prop
  atMark : ∀ z, zone z (mark z)
  separate : ∀ i j x, zone i x → zone j x → i = j
  segment : ∀ z, Walk E (fun x => zone z x ∨ x = mark (z+1)) (mark z) (mark (z+1))

namespace Chain
variable (C : Chain E)

theorem line :
    ∃ f : Int → α, (∀ z, E (f z) (f (z+1))) ∧
      (∀ i j, f i = f j → i = j) ∧ (∀ n, ∃ z, C.zone z (f n)) := by
  let p := fun z => Classical.choice (simplify_walk (C.segment z))
  have pos (z : Int) : 0 < (p z).len := by
    by_cases l : (p z).len = 0
    · have h := (p z).last
      rw [l,(p z).head] at h
      have := C.separate z (z+1) _ (C.atMark z) (by rw [h]; exact C.atMark _)
      omega
    · omega
  let A := {x : Int × Nat // x.2 < (p x.1).len}
  let val : A → α := fun x => (p x.val.1).atN x.val.2
  have mem (x : A) : C.zone x.val.1 (val x) := by
    obtain ⟨⟨z,k⟩,l⟩ := x
    change k < (p z).len at l
    rcases (p z).mem k (Nat.le_of_lt l) with u|u
    · exact u
    · have := (p z).unique k (p z).len (Nat.le_of_lt l) (Nat.le_refl _) (u.trans (p z).last.symm)
      omega
  have inj (x y : A) (eq : val x = val y) : x = y := by
    have same := C.separate _ _ _ (mem x) (eq.symm ▸ mem y)
    obtain ⟨⟨i,k⟩,h⟩ := x
    obtain ⟨⟨j,l⟩,g⟩ := y
    change i = j at same
    subst j
    have := (p i).unique k l (Nat.le_of_lt h) (Nat.le_of_lt g) eq
    subst l
    rfl
  let R : A → A → Prop := fun x y =>
    x.val.1 < y.val.1 ∨ (x.val.1 = y.val.1 ∧ x.val.2 < y.val.2)
  let F : A → A → Prop := fun x y => E (val x) (val y)
  have succ (x : A) : ∃ y, R x y ∧ F x y := by
    obtain ⟨⟨z,k⟩,l⟩ := x
    change k < (p z).len at l
    have e := (p z).next k l
    by_cases h : k+1 < (p z).len
    · exact ⟨⟨(z,k+1),h⟩,.inr ⟨rfl,Nat.lt_succ_self _⟩,e⟩
    · refine ⟨⟨(z+1,0),pos _⟩,.inl (show z < z+1 by omega),?_⟩
      change E ((p z).atN k) ((p (z+1)).atN 0)
      rw [show k+1 = (p z).len by omega,(p z).last] at e
      rw [(p (z+1)).head]
      exact e
  have pred (y : A) : ∃ x, R x y ∧ F x y := by
    obtain ⟨⟨z,k⟩,l⟩ := y
    change k < (p z).len at l
    cases k with
    | succ k =>
      have h : k < (p z).len := by omega
      exact ⟨⟨(z,k),h⟩,.inr ⟨rfl,Nat.lt_succ_self _⟩,(p z).next k h⟩
    | zero =>
      let k := (p (z-1)).len-1
      have h : k < (p (z-1)).len := by have := pos (z-1); unfold k; omega
      refine ⟨⟨(z-1,k),h⟩,.inl (show z-1 < z by omega),?_⟩
      change E ((p (z-1)).atN k) ((p z).atN 0)
      have e := (p (z-1)).next k h
      rw [show k+1 = (p (z-1)).len by unfold k at *; omega,(p (z-1)).last] at e
      have u := ((p z).head).trans (congrArg C.mark (Int.sub_add_cancel z 1).symm)
      rw [u]
      exact e
  obtain ⟨f,h,g⟩ := line_of_steps ⟨(0,0),pos 0⟩ R
    (by intro x; unfold R; omega) (by intro x y z u v; unfold R at *; omega) succ pred
  exact ⟨fun z => val (f z),h,fun i j e => g _ _ (inj _ _ e),fun z => ⟨_,mem (f z)⟩⟩

end Chain
end Cylinder

/- From Cylinder/Ends.lean -/
/-! The example has a single directed end. The paths witnessing the
    comparison of the two ends of any arms live in separate finite windows. -/
namespace Cylinder

theorem min_witness {P : Nat → Prop} (h : ∃ n, P n) : ∃ n, P n ∧ ∀ l, P l → n ≤ l := by
  obtain ⟨n,h⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases v : ∃ k, k < n ∧ P k
    · obtain ⟨k,lt,hk⟩ := v
      exact ih k lt hk
    · refine ⟨n,h,?_⟩
      intro l u
      have : ¬ l < n := fun e => v ⟨l,e,u⟩
      omega

def Connector (f g : Nat → Vertex) (n : Nat) (p : Nat → Vertex) : Prop :=
  Image f (p 0) ∧ Image g (p n) ∧
  (∀ i, i < n → Edge (p i) (p (i+1))) ∧
  (∀ i j, i ≤ n → j ≤ n → p i = p j → i = j) ∧
  ∀ i, 0 < i → i < n → ¬ Image f (p i) ∧ ¬ Image g (p i)

theorem trim {f g : Nat → Vertex} {a b : Vertex} {U : Vertex → Prop}
    (W : Walk Edge U a b) (ha : Image f a) (hb : Image g b) :
    ∃ (n : Nat) (p : Nat → Vertex), Connector f g n p ∧ ∀ k, k ≤ n → U (p k) := by
  obtain ⟨s⟩ := simplify_walk W
  let P := fun n => ∃ k, k+n ≤ s.len ∧ Image f (s.atN k) ∧ Image g (s.atN (k+n))
  have ok : P s.len := by
    refine ⟨0,by omega,?_,?_⟩
    · rwa [s.head]
    · rwa [Nat.zero_add,s.last]
  obtain ⟨n,⟨k,m,u,v⟩,minimal⟩ := min_witness (P:=P) ⟨_,ok⟩
  refine ⟨n,fun i => s.atN (k+i),⟨u,v,?_,?_,?_⟩,?_⟩
  · intro i l
    exact s.next _ (by omega)
  · intro i j x y e
    have := s.unique (k+i) (k+j) (by omega) (by omega) e
    omega
  · intro i l r
    constructor
    · intro z
      have le := minimal (n-i) ⟨k+i,by omega,z,by rw [show k+i+(n-i)=k+n by omega]; exact v⟩
      omega
    · intro z
      have le := minimal i ⟨k,by omega,u,z⟩
      omega
  · intro i l
    exact s.mem _ (by omega)

theorem one_end {d e : Bool} {f g : Nat → Vertex} (A : Arm d f) (B : Arm e g) :
    ∃ (len : Nat → Nat) (p : Nat → Nat → Vertex),
      (∀ n, Connector f g (len n) (p n)) ∧
      (∀ n m i j, i ≤ len n → j ≤ len m → p n i = p m j → n = m) := by
  obtain ⟨a,u⟩ := arm_port A
  obtain ⟨b,v⟩ := arm_port B
  let t := fun n => max a b + 3*n
  have all (n : Nat) : ∃ (x : Nat × (Nat → Vertex)),
      Connector f g x.1 x.2 ∧ ∀ k, k ≤ x.1 → BandWindow (t n) (x.2 k) := by
    obtain ⟨p,hp,w⟩ := u (t n) (by unfold t; omega)
    obtain ⟨q,hq,y⟩ := v (t n) (by unfold t; omega)
    obtain ⟨l,path,r,s⟩ := trim (across_all hp hq) w y
    exact ⟨(l,path),r,s⟩
  obtain ⟨F,H⟩ := Classical.skolem.mp all
  refine ⟨fun n => (F n).1,fun n => (F n).2,fun n => (H n).1,?_⟩
  intro n m i j l r eq
  have x := (H n).2 i l
  have y := (H m).2 j r
  change (F n).2 i = (F m).2 j at eq
  rw [eq] at x
  unfold BandWindow t at x y
  omega

end Cylinder

/- From Cylinder/Barrier.lean -/
namespace Cylinder

/-- If the occupied groups differed, all reachable marks from the left
    would lie here. There are no marks to the right of the middle seam. -/
def Region (t : Nat) (i j : Int) (x : Mark) : Prop :=
  x.level ≤ t ∨ (x.level = t+1 ∧ Sector (even t) i j x.port)

variable {U V : Vertex → Prop} {t : Nat} {x y : Mark} {i j : Int}

theorem middle (S : Separate U V) (G : Locked V t i) (H : Locked V (t+1) j)
    (w : Jump U x y) (a : x.level = t+1) (b : y.level = t+1)
    (v : Sector (even t) i j x.port) : Sector (even t) i j y.port := by
  obtain ⟨k,X⟩ := w
  obtain ⟨ex,ey,L⟩ := shape X
  cases h : x.port.pos <;> cases f : y.port.pos <;> simp [h,f] at ex ey
  · omega
  · have eq : k = t := by omega
    subst k
    exact left_excursion S G L h f v
  · have eq : k = t+1 := by omega
    rw [eq] at L
    exact right_excursion S H L h f v
  · omega

theorem stays (S : Separate U V) (G : Locked V t i) (H : Locked V (t+1) j)
    (neq : i ≠ j) (w : Jump U x y) (r : Region t i j x) : Region t i j y := by
  by_cases ly : y.level ≤ t
  · exact .inl ly
  obtain ⟨k,X⟩ := w
  have ran := jump_range X
  rcases r with lx|⟨lx,s⟩
  · have eq : k = t := by omega
    subst k
    obtain ⟨a,b,L⟩ := shape_up X (by omega) (by omega)
    have e := force_link S G L a b
    exact .inr ⟨by omega,initial_sector _ neq b e.2.1⟩
  · by_cases eq : y.level = t+1
    · exact .inr ⟨eq,middle S G H ⟨k,X⟩ lx eq s⟩
    have e : k = t+1 := by omega
    subst k
    obtain ⟨a,b,L⟩ := shape_up X (by omega) (by omega)
    have g := force_link S H L a b
    exact False.elim (final_sector _ a g.1 s)

theorem barrier (S : Separate U V) (G : Locked V t i) (H : Locked V (t+1) j)
    (w : Travel U x y) (a : x.level ≤ t) (b : t+1 < y.level) : i = j := by
  apply Classical.byContradiction
  intro neq
  have closed {l r : Mark} (Z : Travel U l r) (u : Region t i j l) : Region t i j r := by
    induction Z with
    | stop => exact u
    | step _ e _ ih => exact ih (stays S G H neq e u)
  have := closed w (.inl a)
  unfold Region at this
  omega

theorem crosses_two {f : Nat → Vertex} (A : Arm true f) :
    ∃ B, ∀ t, B ≤ t → ∃ x y, x.level ≤ t ∧ t+1 < y.level ∧ Travel (Image f) x y := by
  obtain ⟨n,a,_,_,e⟩ := arm_unbounded A 0 0
  refine ⟨a.level,?_⟩
  intro t le
  obtain ⟨k,b,nk,lt,g⟩ := arm_unbounded A n (t+1)
  refine ⟨a,b,le,lt,compress ?_⟩
  rw [← e,← g]
  exact arm_segment A nk

/-- A single positive arm disjoint from a negative arm forces a fixed
    finite group from some strip onwards. -/
theorem stable {f g : Nat → Vertex} (A : Arm true f) (B : Arm false g)
    (sep : Separate (Image f) (Image g)) :
    ∃ i N, ∀ t, N ≤ t → Locked (Image g) t i := by
  obtain ⟨l,u⟩ := arm_up A
  obtain ⟨r,v⟩ := arm_down B
  obtain ⟨d,w⟩ := crosses_two A
  let N := max l (max r d)
  have cover (t : Nat) (h : N ≤ t) : ∃ i, Locked (Image g) t i :=
    lock_exists sep (u t (by unfold N at h; omega)) (v t (by unfold N at h; omega))
  obtain ⟨i,X⟩ := cover N (Nat.le_refl _)
  refine ⟨i,N,?_⟩
  intro t le
  induction le with
  | refl => exact X
  | @step t nt ih =>
    obtain ⟨j,Y⟩ := cover (t+1) (Nat.le.step nt)
    obtain ⟨_,_,a,b,Z⟩ := w t (Nat.le_trans (show d ≤ N by unfold N; omega) nt)
    have eq := barrier sep ih Y Z a b
    exact eq.symm ▸ Y

end Cylinder

/- From Cylinder/Obstruction.lean -/
namespace Cylinder

/-- A direct pigeonhole argument with no assumption that the witnesses
    in a given row are unique. -/
theorem finite_collision (n : Nat) (P : Nat → Nat → Prop)
    (cover : ∀ k, k ≤ n+1 → ∃ z, z ≤ n ∧ P k z)
    (uniq : ∀ k l z, P k z → P l z → k = l) : False := by
  induction n generalizing P with
  | zero =>
    obtain ⟨z,h,X⟩ := cover 0 (by omega)
    obtain ⟨w,g,Y⟩ := cover 1 (by omega)
    have e : w = z := by omega
    have := uniq _ _ _ X (e ▸ Y)
    omega
  | succ n ih =>
    obtain ⟨z,h,X⟩ := cover (n+2) (by omega)
    let Q := fun k a => k ≤ n+1 ∧ a ≤ n ∧ (P k a ∨ (a = z ∧ P k (n+1)))
    apply ih Q
    · intro k le
      obtain ⟨w,g,Y⟩ := cover k (by omega)
      by_cases hw : w ≤ n
      · exact ⟨w,hw,le,hw,.inl Y⟩
      have ne : w ≠ z := fun e => by
        have := uniq _ _ _ X (e ▸ Y)
        omega
      have e : w = n+1 := by omega
      exact ⟨z,by omega,le,by omega,.inr ⟨rfl,e ▸ Y⟩⟩
    · rintro k l a ⟨kl,_,u⟩ ⟨ll,_,v⟩
      rcases u with u|⟨eq,u⟩ <;> rcases v with v|⟨eq',v⟩
      · exact uniq _ _ _ u v
      · have := uniq _ _ _ X (eq' ▸ u)
        omega
      · have := uniq _ _ _ X (eq ▸ v)
        omega
      · exact uniq _ _ _ u v

theorem uniform_tail (P : Nat → Nat → Prop) (h : ∀ i, ∃ B, ∀ t, B ≤ t → P i t)
    (n : Nat) : ∃ B, ∀ t, B ≤ t → ∀ i, i ≤ n → P i t := by
  induction n with
  | zero =>
    obtain ⟨B,hB⟩ := h 0
    refine ⟨B,?_⟩
    intro t l i e
    have g : i = 0 := by omega
    exact g.symm ▸ hB t l
  | succ n ih =>
    obtain ⟨A,u⟩ := ih
    obtain ⟨B,v⟩ := h (n+1)
    refine ⟨max A B,?_⟩
    intro t l i e
    by_cases g : i = n+1
    · exact g.symm ▸ v t (by omega)
    · exact u t (by omega) i (by omega)

/-- Even one backward arm is incompatible with an infinite disjoint
    family of forward arms in this graph. -/
theorem no_mixed (f : Nat → Nat → Vertex) (g : Nat → Vertex)
    (A : ∀ i, Arm true (f i)) (B : Arm false g)
    (sep : ∀ i, Separate (Image (f i)) (Image g))
    (disj : ∀ k l x, Image (f k) x → Image (f l) x → k = l) : False := by
  obtain ⟨i,N,L⟩ := stable (A 0) B (sep 0)
  obtain ⟨M,Y⟩ := uniform_tail (fun k => Up (Image (f k))) (fun k => arm_up (A k)) (i.toNat+1)
  let t := max M N
  let P := fun (k z : Nat) => Marks (Image (f k)) ⟨t,⟨true,i,z⟩⟩
  apply finite_collision i.toNat P
  · intro k le
    obtain ⟨z,lo,hi,h⟩ := port_hit (sep k) (L t (Nat.le_max_right _ _))
      (Y t (Nat.le_max_left _ _) k le)
    exact ⟨z.toNat,by omega,by unfold P; simpa only [Int.toNat_of_nonneg lo] using h⟩
  · exact fun k l z u v => disj k l _ u v

theorem no_infinite :
    ¬ (∃ d : Nat → Int → Vertex,
      (∀ i z, Edge (d i z) (d i (z+1))) ∧
      (∀ i j x y, d i x = d j y → i = j ∧ x = y)) := by
  rintro ⟨d,h,inj⟩
  let f := fun (i n : Nat) => d i n
  let g := fun (n : Nat) => d 0 (-(n : Int)-1)
  apply no_mixed f g
  · intro i
    constructor
    · intro k l e
      have := (inj i i k l e).2
      omega
    · intro n
      exact h i n
  · constructor
    · intro k l e
      have := (inj 0 0 (-(k : Int)-1) (-(l : Int)-1) e).2
      omega
    · intro n
      change Edge (g (n+1)) (g n)
      unfold g
      have e := h 0 (-((n+1 : Nat) : Int)-1)
      rw [show -((n+1 : Nat) : Int)-1+1 = -(n : Int)-1 by omega] at e
      exact e
  · rintro i x ⟨n,rfl⟩ ⟨m,e⟩
    have := (inj 0 i (-(m : Int)-1) n e).2
    omega
  · rintro k l x ⟨m,rfl⟩ ⟨n,e⟩
    exact (inj l k n m e).1.symm

end Cylinder

/- From Cylinder/Packs.lean -/
namespace Cylinder

open Vertex

/-- Seam marks, ordered from the remote negative tail to the remote positive tail. -/
def joint (n : Nat) (a z : Int) : Mark :=
  if z ≤ 0 then ⟨n+(-z).toNat+1,⟨false,n,a⟩⟩
  else ⟨n+z.toNat,⟨true,n,n-a⟩⟩

def slab (n : Nat) (z : Int) : Nat := n + z.natAbs

def corridor (n : Nat) (a z : Int) : Cell → Prop :=
  if z < 0 then Col (width (slab n z)) n a
  else if z = 0 then Turn (width (slab n z)) n a
  else Row (width (slab n z)) n (n-a)

def part (n : Nat) (a z : Int) := Zone (slab n z) (corridor n a z) (joint n a z)

variable {n : Nat} {a b z w : Int}

theorem bit (hn : even n = true) (ha : 0 ≤ a ∧ a ≤ (n:Int)) (z : Int) :
    PathBit (slab n z) (corridor n a z) (joint n a z) (joint n a (z+1)) := by
  rcases Int.lt_trichotomy z 0 with l|e|g
  · have u : z+1 ≤ 0 := by omega
    have v : z ≤ 0 := by omega
    simp only [corridor,l,ite_true,joint,v,u]
    rw [show n+(-z).toNat+1 = slab n z+1 by unfold slab; omega,
        show n+(-(z+1)).toNat+1 = slab n z by unfold slab; omega]
    apply straight_neg
    unfold width slab
    omega
  · subst z
    simpa [slab,corridor,joint] using curved hn ha
  · have u : ¬z+1 ≤ 0 := by omega
    have v : ¬z ≤ 0 := by omega
    have h : ¬z < 0 := by omega
    have e : z ≠ 0 := by omega
    simp only [corridor,h,e,ite_false,joint,v,u]
    rw [show n+z.toNat = slab n z by unfold slab; omega,
        show n+(z+1).toNat = slab n z+1 by unfold slab; omega]
    apply straight_pos
    unfold width slab
    omega

theorem joint_inj (eq : joint n a z = joint n b w) : a = b ∧ z = w := by
  unfold joint at eq
  split at eq <;> split at eq <;> simp at eq <;> omega

theorem corridor_inj (ha : 0 ≤ a ∧ a ≤ (n:Int)) (hb : 0 ≤ b ∧ b ≤ (n:Int))
    (eq : slab n z = slab n w) {p : Cell}
    (u : corridor n a z p) (v : corridor n b w p) : a = b ∧ z = w := by
  have absEq : z.natAbs = w.natAbs := by unfold slab at eq; omega
  have pos := width_pos (slab n w)
  have size : (n:Int) < width (slab n w) := by unfold width slab; omega
  have la : Lane (width (slab n w)) a := by unfold Lane; omega
  have lb : Lane (width (slab n w)) b := by unfold Lane; omega
  have ra : Lane (width (slab n w)) (n-a) := by unfold Lane; omega
  have rb : Lane (width (slab n w)) (n-b) := by unfold Lane; omega
  unfold corridor at u v
  rw [eq] at u
  split at u
  next =>
    split at v
    next => exact ⟨col_unique pos la lb u v,by omega⟩
    next =>
      split at v
      next => omega
      next => exact False.elim (row_col pos rb la v u)
  next =>
    split at u
    next =>
      have ew : w = 0 := by omega
      subst w
      simp only [Int.lt_irrefl,ite_false,ite_true] at v
      exact ⟨turn_unique (by omega) rfl ha hb u v,by omega⟩
    next =>
      split at v
      next => exact False.elim (row_col pos ra lb u v)
      next =>
        split at v
        next => omega
        next =>
          have := row_unique pos ra rb u v
          omega

theorem part_inj (ha : 0 ≤ a ∧ a ≤ (n:Int)) (hb : 0 ≤ b ∧ b ≤ (n:Int))
    {x : Vertex} (u : part n a z x) (v : part n b w x) : a = b ∧ z = w := by
  rcases u with u|⟨p,u,h⟩ <;> rcases v with v|⟨q,v,g⟩
  · exact joint_inj (Vertex.seam.inj (u.symm.trans v))
  · have := u.symm.trans v; contradiction
  · have := u.symm.trans v; contradiction
  · obtain ⟨e,rfl⟩ := Vertex.grid.inj (u.symm.trans v)
    exact corridor_inj ha hb e h g

def assembled (hn : even n = true) (ha : 0 ≤ a ∧ a ≤ (n:Int)) : Chain Edge where
  mark z := seam (joint n a z)
  zone z := part n a z
  atMark _ := .inl rfl
  separate _ _ _ u v := (part_inj ha ha u v).2
  segment := bit hn ha

theorem finite_packs (k : Nat) :
    ∃ d : Fin k → Int → Vertex,
      (∀ i z, Edge (d i z) (d i (z+1))) ∧
      (∀ i j x y, d i x = d j y → i = j ∧ x = y) := by
  let n := k+k
  have hn : even n = true := by simp [even,n]; omega
  have good (i : Fin k) : 0 ≤ (i.val:Int) ∧ (i.val:Int) ≤ (n:Int) := by
    unfold n
    omega
  obtain ⟨f,w⟩ := Classical.skolem.mp (fun i : Fin k => (assembled hn (good i)).line)
  refine ⟨f,fun i => (w i).1,?_⟩
  intro i j x y eq
  obtain ⟨z,u⟩ := (w i).2.2 x
  obtain ⟨v,h⟩ := (w j).2.2 y
  have same := (part_inj (good i) (good j) (z:=z) (w:=v) u (eq.symm ▸ h)).1
  have e : i = j := Fin.ext (Int.ofNat_inj.mp same)
  subst j
  exact ⟨rfl,(w i).2.1 _ _ eq⟩

end Cylinder

/- From Cylinder/Mixed.lean -/
namespace Cylinder

/-- An opposite passage meeting the common positive passage in the sense
    of sharing its strip must use the same group of negative ports. -/
theorem negative_hit {U V W : Vertex → Prop} {t : Nat} {i : Int}
    (S : Separate U V) (G : Locked V t i) (T : Separate U W)
    (a : Up U t) (b : Down W t) :
    ∃ z, 0 ≤ z ∧ z ≤ i ∧ Marks W ⟨t,⟨false,i,z⟩⟩ := by
  obtain ⟨_,_,u,v,A⟩ := a
  obtain ⟨_,_,c,d,B⟩ := b
  obtain ⟨p,q,_,_,hp⟩ := travel_up A u v
  obtain ⟨r,s,_,ms,hr⟩ := travel_down_mark B c d
  obtain ⟨e,f,X⟩ := shape_up hp rfl rfl
  obtain ⟨g,h,Y⟩ := shape_down hr rfl rfl
  have locked := force_link S G X e f
  have aeq : s.g = i ∧ Fit (width t) s := by
    unfold Link at X Y
    split at X
    next ht =>
      rw [ite_eq_left ht] at Y
      have L := (guard_of_pair (width_pos _) (separate_strip T _) X e f Y g h).2
      have v := forced (width_pos _) (separate_strip T _) L X e f
      exact ⟨v.1.symm.trans locked.1,Y.2.1⟩
    next ht =>
      rw [ite_eq_right ht] at Y
      have L := guard_of_pair (width_pos _) (separate_strip T _) X f e Y h g
      have v := forced (width_pos _) (separate_strip T _) L.2 X f e
      exact ⟨L.1.trans (v.1.symm.trans locked.2.1),Y.1⟩
  change s.pos = false at h
  refine ⟨s.a,aeq.2.1,by rw [← aeq.1]; exact aeq.2.2.1,?_⟩
  rw [← aeq.1,← h]
  exact ms

theorem no_mixed_reverse (g : Nat → Vertex) (f : Nat → Nat → Vertex)
    (A : Arm true g) (B : ∀ i, Arm false (f i))
    (sep : ∀ i, Separate (Image g) (Image (f i)))
    (disj : ∀ k l x, Image (f k) x → Image (f l) x → k = l) : False := by
  obtain ⟨i,N,L⟩ := stable A (B 0) (sep 0)
  obtain ⟨M,Y⟩ := uniform_tail (fun k => Down (Image (f k))) (fun k => arm_down (B k)) (i.toNat+1)
  obtain ⟨r,Z⟩ := arm_up A
  let t := max r (max M N)
  let P := fun (k z : Nat) => Marks (Image (f k)) ⟨t,⟨false,i,z⟩⟩
  apply finite_collision i.toNat P
  · intro k le
    obtain ⟨z,lo,hi,h⟩ := negative_hit (sep 0) (L t (by unfold t; omega))
      (sep k) (Z t (by unfold t; omega)) (Y t (by unfold t; omega) k le)
    exact ⟨z.toNat,by omega,by unfold P; simpa only [Int.toNat_of_nonneg lo] using h⟩
  · exact fun k l z u v => disj k l _ u v

/-- The two halves of each of the finite pack of lines. -/
theorem mixed_finite (n : Nat) :
    ∃ f g : Fin n → Nat → Vertex,
      (∀ i k, Edge (f i k) (f i (k+1))) ∧
      (∀ i k, Edge (g i (k+1)) (g i k)) ∧
      (∀ i j k l, f i k = f j l → i = j ∧ k = l) ∧
      (∀ i j k l, g i k = g j l → i = j ∧ k = l) ∧
      (∀ i j k l, f i k ≠ g j l) := by
  obtain ⟨d,h,inj⟩ := finite_packs n
  refine ⟨fun i k => d i k,fun i k => d i (-(k:Int)-1),fun i k => h i k,?_,?_,?_,?_⟩
  · intro i k
    have e := h i (-((k+1 : Nat):Int)-1)
    rw [show -((k+1 : Nat):Int)-1+1 = -(k:Int)-1 by omega] at e
    exact e
  · intro i j k l e
    have v := inj i j k l e
    exact ⟨v.1,by omega⟩
  · intro i j k l e
    have v := inj i j (-(k:Int)-1) (-(l:Int)-1) e
    exact ⟨v.1,by omega⟩
  · intro i j k l e
    have v := (inj i j k (-(l:Int)-1) e).2
    omega

theorem fixed_sign (b : Bool) :
    ¬ (∃ (r : Nat → Vertex) (f : Nat → Nat → Vertex),
      (∀ k l, r k = r l → k = l) ∧
      (∀ i j k l, f i k = f j l → i = j ∧ k = l) ∧
      (∀ k, if b then Edge (r k) (r (k+1)) else Edge (r (k+1)) (r k)) ∧
      (∀ i k, if b then Edge (f i (k+1)) (f i k) else Edge (f i k) (f i (k+1))) ∧
      (∀ i k l, r k ≠ f i l)) := by
  rintro ⟨r,f,u,v,a,h,sep⟩
  have disj : ∀ k l x, Image (f k) x → Image (f l) x → k = l := by
    rintro k l x ⟨m,rfl⟩ ⟨n,e⟩
    exact (v _ _ _ _ e).1.symm
  have apart (i : Nat) : Separate (Image r) (Image (f i)) := by
    rintro x ⟨m,rfl⟩ ⟨n,e⟩
    exact sep i m n e.symm
  cases b
  · exact no_mixed f r (fun i => ⟨fun k l e => (v i i k l e).2,h i⟩) ⟨u,a⟩
      (fun i x j k => apart i x k j) disj
  · exact no_mixed_reverse r f ⟨u,a⟩ (fun i => ⟨fun k l e => (v i i k l e).2,h i⟩) apart disj

end Cylinder

/- From Cylinder.lean -/


/- From Main.lean -/
/-- The consistently directed double ray is not vertex-ubiquitous. -/
theorem directedDoubleRayCounterexample :
    ∃ (V : Type) (E : V → V → Prop),
      (∀ v : V, ¬ E v v) ∧
      (∀ n : Nat, ∃ d : Fin n → Int → V,
        (∀ i z, E (d i z) (d i (z+1))) ∧
        (∀ i j x y, d i x = d j y → i = j ∧ x = y)) ∧
      ¬ (∃ d : Nat → Int → V,
        (∀ i z, E (d i z) (d i (z+1))) ∧
        (∀ i j x y, d i x = d j y → i = j ∧ x = y)) :=
  ⟨Cylinder.Vertex, Cylinder.Edge, Cylinder.loopless, Cylinder.finite_packs, Cylinder.no_infinite⟩



/-- A second formulation, with the host universe arbitrary. -/
theorem notUbiquitous.{u} :
    ¬ (∀ (V : Type u) (E : V → V → Prop),
      (∀ n : Nat, ∃ d : Fin n → Int → V,
        (∀ i x y, d i x = d i y → x = y) ∧
        (∀ i x y, y = x+1 → E (d i x) (d i y)) ∧
        (∀ i j, i ≠ j → ∀ x y, d i x ≠ d j y)) →
      (∃ d : Nat → Int → V,
        (∀ i x y, d i x = d i y → x = y) ∧
        (∀ i x y, y = x+1 → E (d i x) (d i y)) ∧
        (∀ i j, i ≠ j → ∀ x y, d i x ≠ d j y))) := by
  obtain ⟨V,E,_,packs,no⟩ := directedDoubleRayCounterexample
  intro positive
  apply no
  specialize positive (ULift.{u} V) (fun x y => E x.down y.down)
  have forcing : ∀ n : Nat, ∃ d : Fin n → Int → ULift.{u} V,
      (∀ i x y, d i x = d i y → x = y) ∧
      (∀ i x y, y = x+1 → E (d i x).down (d i y).down) ∧
      (∀ i j, i ≠ j → ∀ x y, d i x ≠ d j y) := by
    intro n
    obtain ⟨f,adj,inj⟩ := packs n
    refine ⟨fun i x => ULift.up (f i x),?_,?_,?_⟩
    · exact fun i x y h => (inj i i x y (congrArg ULift.down h)).2
    · rintro i x _ rfl
      exact adj i x
    · exact fun i j ne x y h => ne (inj i j x y (congrArg ULift.down h)).1
  obtain ⟨d,inj,adj,apart⟩ := positive forcing
  refine ⟨fun i z => (d i z).down,fun i z => adj i z _ rfl,?_⟩
  intro i j x y h
  have eq : d i x = d j y := congrArg ULift.up h
  by_cases e : i = j
  · subst j
    exact ⟨rfl,inj i x y eq⟩
  · exact False.elim (apart i j e x y eq)

universe u


/-- All conclusions using exactly the same host and arc relation. -/
theorem oneEndedObstruction : OneEndedObstruction :=
  ⟨Cylinder.Vertex, Cylinder.Edge, Cylinder.code,
    Cylinder.loopless, ⟨Cylinder.code_inj, Cylinder.around⟩,
    fun _ _ _ _ A B => Cylinder.one_end A B,
    Cylinder.finite_packs, Cylinder.no_infinite, Cylinder.mixed_finite, Cylinder.fixed_sign⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2310_09857.main) := by
  intro h
  apply notUbiquitous
  intro V E hfin
  let G : Digraph V := ⟨E⟩
  have hG : ∀ n : ℕ, OMA.S_arxiv_2310_09857.HasDisjointDoubleRays G (Fin n) := by
    intro n
    obtain ⟨d, hinj, hadj, hdisj⟩ := hfin n
    refine ⟨fun i => ⟨d i, fun x y hxy => hinj i x y hxy⟩, ?_, ?_⟩
    · intro i x y hxy
      exact hadj i x y hxy
    · intro i j hij
      rw [Set.disjoint_left]
      rintro v ⟨x, rfl⟩ ⟨y, hy⟩
      exact hdisj i j hij x y hy.symm
  obtain ⟨copies, hadj, hdisj⟩ := h V G hG
  refine ⟨fun i z => copies i z, ?_, ?_, ?_⟩
  · intro i x y hxy
    exact (copies i).injective hxy
  · intro i x y hxy
    exact hadj i x y hxy
  · intro i j hij x y hxy
    have hdis := hdisj hij
    exact Set.disjoint_left.mp hdis ⟨x, rfl⟩ ⟨y, hxy.symm⟩
