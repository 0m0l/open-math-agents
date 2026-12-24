import OMAStatements.S_oeis_a319018

/-!
The two exposed knight fronts follow Pascal's triangle modulo two.
For the first inner layers the rule is nonlinear (three is not one),
but starting with an empty layer, two steps give an even count by
commutation of the axial and crossing shifts. In particular these
layers vanish at every even time, not just powers of two.

Time zero means onCells 1. The outer recurrences were suggested in
Left to Solve note #1707749 by @vavo. See also #2412177 on the gap
observations and #2470477 on interior births. Credit: @tibbar213.
-/

-- uses note #1707749
namespace OMA.R_oeis_a319018_R1

open OMA.S_oeis_a319018

lemma update (n : ℕ) (p : Cell) :
    p ∈ onCells (n+2) ↔ p ∈ onCells (n+1) ∨
      ∃! b, b ∈ onCells (n+1) ∧ knightNeighbors p b := by
  rw [onCells]
  rfl

lemma origin (p : Cell) : p ∈ onCells 1 ↔ p = (0,0) := by rw [onCells]; rfl

lemma bounds (n : ℕ) {x y : ℤ} (h : (x,y) ∈ onCells (n+1)) :
    x ≤ 2 * (n : ℤ) ∧ x+y ≤ 3 * (n : ℤ) := by
  induction n generalizing x y with
  | zero => simp [origin] at h; omega
  | succ n ih =>
    rcases (update _ _).mp h with h | ⟨⟨u,v⟩, ⟨h, hn⟩, _⟩
    · have := ih h; omega
    have := ih h
    simp only [knightNeighbors] at hn
    omega

lemma two {S : Set Cell} {a p q : Cell}
    (hne : p ≠ q) (hp : knightNeighbors a p) (hq : knightNeighbors a q)
    (hc : ∀ b ∈ S, knightNeighbors a b → b = p ∨ b = q) :
    (∃! b, b ∈ S ∧ knightNeighbors a b) ↔ ¬(p ∈ S ↔ q ∈ S) := by
  constructor
  · rintro ⟨b, ⟨hb, h⟩, hu⟩ hn
    rcases hc b hb h with rfl | rfl
    · exact hne (hu q ⟨hn.mp hb,hq⟩).symm
    · exact hne (hu p ⟨hn.mpr hb,hp⟩)
  · intro h
    by_cases hp' : p ∈ S
    · refine ⟨p, ⟨hp', hp⟩, fun b hb => ?_⟩
      rcases hc b hb.1 hb.2 with e | rfl
      · exact e
      · exact (h (iff_of_true hp' hb.1)).elim
    · have hq' : q ∈ S := by tauto
      refine ⟨q, ⟨hq', hq⟩, fun b hb => ?_⟩
      rcases hc b hb.1 hb.2 with rfl | e
      · exact (hp' hb.1).elim
      · exact e

lemma four {S : Set Cell} {a p q r s : Cell}
    (d : p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s)
    (h : knightNeighbors a p ∧ knightNeighbors a q ∧ knightNeighbors a r ∧ knightNeighbors a s)
    (hc : ∀ b ∈ S, knightNeighbors a b → b = p ∨ b = q ∨ b = r ∨ b = s) :
    (∃! b, b ∈ S ∧ knightNeighbors a b) ↔
      ((¬(p ∈ S ↔ q ∈ S)) ∧ r ∉ S ∧ s ∉ S) ∨
      ((¬(r ∈ S ↔ s ∈ S)) ∧ p ∉ S ∧ q ∉ S) := by
  constructor
  · rintro ⟨b, ⟨hb, h'⟩, hu⟩
    have hd := hc b hb h'
    have hp : p ∈ S → p = b := fun hx => hu p ⟨hx,h.1⟩
    have hq : q ∈ S → q = b := fun hx => hu q ⟨hx,h.2.1⟩
    have hr : r ∈ S → r = b := fun hx => hu r ⟨hx,h.2.2.1⟩
    have hs : s ∈ S → s = b := fun hx => hu s ⟨hx,h.2.2.2⟩
    grind
  · rintro (⟨ha,hr,hs⟩ | ⟨ha,hp,hq⟩)
    · exact (two d.1 h.1 h.2.1 (by
        intro b hb h'
        have := hc b hb h'
        grind)).mpr ha
    · exact (two d.2.2.2.2.2 h.2.2.1 h.2.2.2 (by
        intro b hb h'
        have := hc b hb h'
        grind)).mpr ha

/-- Frobenius for the sum of two commuting translations over F₂. -/
lemma pascal_jump (P : ℕ → ℤ → Prop) (u v : ℤ)
    (step : ∀ n i, P (n+1) i ↔ ¬(P n (i-u) ↔ P n (i-v)))
    (k n : ℕ) (i : ℤ) :
    P (n + 2^k) i ↔ ¬(P n (i-2^k*u) ↔ P n (i-2^k*v)) := by
  induction k generalizing n i with
  | zero => simpa using step n i
  | succ k ih =>
    rw [pow_succ, mul_two, ← add_assoc, ih, ih, ih]
    rw [show i - 2^k*u - 2^k*v = i - 2^k*v - 2^k*u by ring,
        show i - 2^k*u - 2^k*u = i - 2^(k+1)*u by ring,
        show i - 2^k*v - 2^k*v = i - 2^(k+1)*v by ring]
    tauto

lemma pascal_ends (P : ℕ → ℤ → Prop) (u v : ℤ) (hne : u ≠ v)
    (base : ∀ i, P 0 i ↔ i = 0)
    (step : ∀ n i, P (n+1) i ↔ ¬(P n (i-u) ↔ P n (i-v)))
    (k : ℕ) (i : ℤ) :
    P (2^k) i ↔ i = 2^k*u ∨ i = 2^k*v := by
  have h := pascal_jump P u v step k 0 i
  rw [zero_add, base, base, sub_eq_zero, sub_eq_zero] at h
  have hd : (2:ℤ)^k*u ≠ 2^k*v := fun e => hne (mul_left_cancel₀ (by positivity) e)
  rw [h]
  grind


/-- Two steps from an empty inner layer. The four potential parents are
not independent: each translates one of two XORs, and every grandparent
occurs exactly twice. Even parity rules out a unique parent. -/
lemma layer_even (P Q : ℕ → ℤ → Prop) (u v a b : ℤ)
    (step : ∀ n i, P (n+1) i ↔ ¬(P n (i-u) ↔ P n (i-v)))
    (base : ∀ i, ¬ Q 0 i)
    (cross : ∀ n i, Q (n+1) i ↔
      ((¬(Q n (i-u) ↔ Q n (i-v))) ∧ ¬ P n (i-a) ∧ ¬ P n (i-b)) ∨
      ((¬(P n (i-a) ↔ P n (i-b))) ∧ ¬ Q n (i-u) ∧ ¬ Q n (i-v)))
    (n : ℕ) (i : ℤ) : ¬ Q (2*n) i := by
  induction n generalizing i with
  | zero => exact base i
  | succ n ih =>
    have mid (j : ℤ) : Q (2*n+1) j ↔ ¬ (P (2*n) (j-a) ↔ P (2*n) (j-b)) := by
      rw [cross]
      simp only [ih, not_false_eq_true, iff_self, not_true_eq_false, false_and, false_or, and_true]
    rw [Nat.mul_succ, show 2*n+2 = 2*n+1+1 by omega, cross]
    simp only [mid, step (2*n)]
    rw [show i-u-a = i-a-u by ring, show i-u-b = i-b-u by ring,
      show i-v-a = i-a-v by ring, show i-v-b = i-b-v by ring]
    tauto

lemma axial (n : ℕ) (i : ℤ) :
    (2*((n+1 : ℕ) : ℤ),i) ∈ onCells (n+2) ↔
      ¬((2*(n : ℤ),i-1) ∈ onCells (n+1) ↔ (2*(n : ℤ),i-(-1)) ∈ onCells (n+1)) := by
  rw [update, or_iff_right (by intro h; have := bounds n h; omega)]
  apply two
  · simp; omega
  · simp only [knightNeighbors]; omega
  · simp only [knightNeighbors]; omega
  · rintro ⟨x,y⟩ h hk
    have := bounds n h
    simp only [knightNeighbors, Prod.mk.injEq] at hk ⊢
    omega

lemma diagonal (n : ℕ) (i : ℤ) :
    (i,3*((n+1 : ℕ) : ℤ)-i) ∈ onCells (n+2) ↔
      ¬((i-1,3*(n : ℤ)-(i-1)) ∈ onCells (n+1) ↔
        (i-2,3*(n : ℤ)-(i-2)) ∈ onCells (n+1)) := by
  rw [update, or_iff_right (by intro h; have := bounds n h; omega)]
  apply two
  · simp
  · simp only [knightNeighbors]; omega
  · simp only [knightNeighbors]; omega
  · rintro ⟨x,y⟩ h hk
    have := bounds n h
    simp only [knightNeighbors, Prod.mk.injEq] at hk ⊢
    omega


lemma inner_axial (n : ℕ) (i : ℤ) :
    (2*((2*n : ℕ) : ℤ)-1,i) ∉ onCells (2*n+1) := by
  refine layer_even (fun t y => (2*(t : ℤ), y) ∈ onCells (t+1))
    (fun t y => (2*(t : ℤ)-1, y) ∈ onCells (t+1)) 1 (-1) 2 (-2) axial
    (by simp [origin]) ?_ n i
  intro t j
  rw [update, or_iff_right (by intro h; have := bounds t h; omega)]
  apply four
  · simp only [ne_eq, Prod.mk.injEq]; omega
  · simp only [knightNeighbors]; omega
  · rintro ⟨x,y⟩ h hk
    have := bounds t h
    simp only [knightNeighbors, Prod.mk.injEq] at hk ⊢
    omega

lemma inner_diagonal (n : ℕ) (i : ℤ) :
    (i,3*((2*n : ℕ) : ℤ)-2-i) ∉ onCells (2*n+1) := by
  refine layer_even (fun t x => (x, 3*(t : ℤ)-x) ∈ onCells (t+1))
    (fun t x => (x, 3*(t : ℤ)-2-x) ∈ onCells (t+1)) 1 2 (-1) 2 diagonal
    (by intro x h; simp [origin] at h; omega) ?_ n i
  intro t j
  rw [update, or_iff_right (by intro h; have := bounds t h; omega)]
  apply four
  · simp only [ne_eq, Prod.mk.injEq]; omega
  · simp only [knightNeighbors]; omega
  · rintro ⟨x,y⟩ h hk
    have := bounds t h
    simp only [knightNeighbors, Prod.mk.injEq] at hk ⊢
    omega

lemma axial_ends (k : ℕ) (i : ℤ) :
    (2*(2:ℤ)^k,i) ∈ onCells (2^k+1) ↔ i = 2^k ∨ i = -(2^k) := by
  simpa using pascal_ends (fun n j => (2*(n : ℤ),j) ∈ onCells (n+1)) 1 (-1)
    (by decide) (by simp [origin]) axial k i

lemma diagonal_ends (k : ℕ) (i : ℤ) :
    (i,3*(2:ℤ)^k-i) ∈ onCells (2^k+1) ↔ i = 2^k ∨ i = 2^k * 2 := by
  simpa using pascal_ends (fun n j => (j,3*(n : ℤ)-j) ∈ onCells (n+1)) 1 2
    (by decide) (by simp [origin]) diagonal k i


/-- The diagonal just below the maximum is skipped because all knight
increments of x+y are odd. -/
lemma skipped (n : ℕ) {x y : ℤ} (h : (x,y) ∈ onCells (n+1)) :
    x+y ≠ 3*(n:ℤ)-1 := by
  induction n generalizing x y with
  | zero => simp [origin] at h; omega
  | succ n ih =>
    rcases (update n _).mp h with h | ⟨⟨u,v⟩, ⟨hb,hn⟩, _⟩
    · have := bounds n h; omega
    have := bounds n hb
    have hi := ih hb
    simp only [knightNeighbors] at hn
    omega

lemma symmetry (f : Cell → Cell) (hf : Function.Involutive f) (h0 : f (0,0) = (0,0))
    (hk : ∀ p q, knightNeighbors p q → knightNeighbors (f p) (f q))
    (n : ℕ) (p : Cell) : f p ∈ onCells n ↔ p ∈ onCells n := by
  suffices ∀ m q, q ∈ onCells m → f q ∈ onCells m from
    ⟨fun h => hf p ▸ this n (f p) h, this n p⟩
  intro m
  induction m with
  | zero => simp [onCells]
  | succ m ih =>
    cases m with
    | zero => simp [origin, h0]
    | succ m =>
      intro q h
      rw [update] at h ⊢
      rcases h with h | ⟨b, ⟨hb,hbq⟩, hu⟩
      · exact .inl (ih _ h)
      refine .inr ⟨f b, ⟨ih _ hb, hk _ _ hbq⟩, fun c hc => ?_⟩
      apply hf.injective
      rw [hf]
      exact hu (f c) ⟨ih _ hc.1, by simpa [hf q] using hk _ _ hc.2⟩

lemma swap (n : ℕ) (x y : ℤ) :
    (y,x) ∈ onCells n ↔ (x,y) ∈ onCells n := by
  apply symmetry Prod.swap (fun _ => rfl) rfl _ n (x,y)
  simp only [knightNeighbors, Prod.fst_swap, Prod.snd_swap]
  tauto

lemma flip (n : ℕ) (x y : ℤ) :
    (-x,y) ∈ onCells n ↔ (x,y) ∈ onCells n := by
  refine symmetry (fun p => (-p.1,p.2)) (by intro p; simp) (by simp) ?_ n (x,y)
  intro p q
  simp only [knightNeighbors]
  omega

lemma absolute (n : ℕ) (x y : ℤ) :
    (|x|,|y|) ∈ onCells n ↔ (x,y) ∈ onCells n := by
  have first (u v : ℤ) : (|u|,v) ∈ onCells n ↔ (u,v) ∈ onCells n := by
    rcases le_total 0 u with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, flip]
  rw [first, swap n _ x, first, swap n y]

/-- Reflection in a wall prevents any later birth on that wall. -/
lemma wall (f : Cell → Cell) (hmem : ∀ n p, f p ∈ onCells n ↔ p ∈ onCells n)
    (a : Cell) (hk : ∀ p, knightNeighbors a p → knightNeighbors a (f p) ∧ f p ≠ p)
    (n : ℕ) (h : a ∈ onCells (n+2)) (ho : a ∉ onCells (n+1)) : False := by
  obtain ⟨b, ⟨hb,hn⟩, hu⟩ := ((update n a).mp h).resolve_left ho
  exact (hk b hn).2 (hu _ ⟨(hmem _ _).mpr hb, (hk b hn).1⟩)

lemma strict_octant (n : ℕ) (x y : ℤ) (hy : 0 ≤ y) (hx : y ≤ x)
    (h : (x,y) ∈ onCells (n+2)) (ho : (x,y) ∉ onCells (n+1)) :
    0 < y ∧ y < x := by
  constructor
  · by_contra! hb
    have : y = 0 := by omega
    subst y
    apply wall (fun p => (p.1,-p.2)) (by
      rintro n ⟨a,b⟩
      change (a,-b) ∈ onCells n ↔ _
      rw [swap n _ a, flip, swap n b]) _ _ _ h ho
    rintro ⟨a,b⟩
    simp only [knightNeighbors, ne_eq, Prod.mk.injEq]
    omega
  · by_contra! hb
    have : y = x := by omega
    subst y
    apply wall Prod.swap (fun n p => swap n p.1 p.2) _ _ _ h ho
    rintro ⟨a,b⟩
    simp only [knightNeighbors, Prod.swap_prod_mk, ne_eq, Prod.mk.injEq]
    omega


lemma carry (n : ℕ) {p : Cell} (h : p ∈ onCells n) : p ∈ onCells (n+1) := by
  cases n with
  | zero => simp [onCells] at h
  | succ n => exact (update n _).mpr (.inl h)

/-- A unique active predecessor of a new cell is itself newly active. -/
lemma predecessor (n : ℕ) {p : Cell} (h : p ∈ onCells (n+2)) (ho : p ∉ onCells (n+1)) :
    ∃ b ∈ onCells (n+1) \ onCells n, knightNeighbors p b ∧
      ∀ c ∈ onCells (n+1), knightNeighbors p c → c = b := by
  obtain ⟨b, ⟨hb,hn⟩, hu⟩ := ((update n p).mp h).resolve_left ho
  refine ⟨b, ⟨hb, ?_⟩, hn, fun _ hc hk => hu _ ⟨hc,hk⟩⟩
  intro heb
  cases n with
  | zero => simp [onCells] at heb
  | succ n =>
    exact ho ((update n p).mpr (.inr ⟨b, ⟨heb,hn⟩, fun _ hc =>
      hu _ ⟨carry _ hc.1, hc.2⟩⟩))

lemma parity (n : ℕ) {x y : ℤ} (h : (x,y) ∈ onCells (n+1)) (ho : (x,y) ∉ onCells n) :
    (x + y - (n : ℤ)) % 2 = 0 := by
  induction n generalizing x y with
  | zero => simp [origin] at h; omega
  | succ n ih =>
    obtain ⟨⟨u,v⟩, ⟨hb,hb'⟩, hn,_⟩ := predecessor n h ho
    have := ih hb hb'
    simp only [knightNeighbors] at hn
    omega

/-- At a positive even dyadic time, an extra birth in the fundamental
octant would have to be strictly inside both pairs of boundary layers. -/
lemma interior {k : ℕ} (hk : 0 < k) {x y : ℤ} (hy : 0 ≤ y) (hx : y < x)
    (h : (x,y) ∈ onCells (2^k+1)) (ho : (x,y) ∉ onCells (2^k))
    (ne : ¬ (x = 2*2^k ∧ y = 2^k)) :
    x ≤ 2*2^k - 2 ∧ x + y ≤ 3*2^k - 4 := by
  have hb := bounds (2^k) h
  have hp := parity (2^k) h ho
  push_cast at hb hp
  have ha : x ≠ 2*2^k := by
    intro he
    rw [he, axial_ends] at h
    have : 0 < (2:ℤ)^k := by positivity
    exact ne ⟨he, by omega⟩
  have hd : x + y ≠ 3*2^k := by
    intro he
    have hy : y = 3*2^k-x := by omega
    rw [hy, diagonal_ends] at h
    have : 0 < (2:ℤ)^k := by positivity
    omega
  obtain ⟨n,hn⟩ : ∃ n : ℕ, 2^k = 2*n :=
    ⟨2^(k-1), by rw [← pow_succ', Nat.sub_add_cancel hk]⟩
  have ax := inner_axial n y
  have di := inner_diagonal n x
  rw [← hn] at ax di
  push_cast at ax di
  have ha' : x ≠ 2*2^k - 1 := fun he => ax (he ▸ h)
  have hd' : x + y ≠ 3*2^k - 2 := by
    intro he
    exact di ((show y = 3*2^k - 2 - x by omega) ▸ h)
  omega

lemma born_corner (k : ℕ) :
    (2*2^k,2^k) ∈ onCells (2^k+1) \ onCells (2^k) := by
  refine ⟨(axial_ends k _).mpr (.inl rfl), ?_⟩
  intro h
  have ht : 0 < (2 : ℕ)^k := by positivity
  have h' := bounds (2^k-1) (x := 2*2^k) (y := 2^k)
    (by rw [Nat.sub_add_cancel ht]; exact h)
  rw [Int.ofNat_sub ht, Nat.cast_pow, Nat.cast_ofNat] at h'
  omega


/-- The central diamond is unchanged during the dyadic update. -/
def H1 : Prop := ∀ k : ℕ, 2 ≤ k → ∀ x y : ℤ, 0 < y → y < x → x+y ≤ 2^k →
  (x,y) ∈ onCells (2^k+1) → (x,y) ∈ onCells (2^k)

/-- In the intervening annulus, every candidate reached from the last
frontier has a second active neighbor. Only candidates at distance one
from that frontier have to be tested. -/
def H2 : Prop := ∀ k : ℕ, 2 ≤ k → ∀ x y : ℤ, 0 < y → y < x → 2^k < x+y →
  x ≤ 2*2^k-2 → x+y ≤ 3*2^k-4 → (x+y-2^k) % 2 = 0 →
  ∀ b ∈ onCells (2^k) \ onCells (2^k-1), knightNeighbors (x,y) b →
    ∃ c ∈ onCells (2^k), c ≠ b ∧ knightNeighbors (x,y) c

lemma sector (h1 : H1) (h2 : H2) (k : ℕ) (x y : ℤ) (hy : 0 ≤ y) (hx : y ≤ x) :
    (x,y) ∈ onCells (2^k+1) \ onCells (2^k) ↔ x = 2*2^k ∧ y = 2^k := by
  constructor
  · rintro ⟨h,ho⟩
    by_cases hk : k = 0
    · subst k
      norm_num at h ho ⊢
      obtain ⟨⟨u,v⟩, ⟨hp,hn⟩, _⟩ := ((update 0 _).mp h).resolve_left ho
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((origin (u,v)).mp hp)
      simp only [knightNeighbors] at hn
      omega
    have ht : 0 < (2:ℕ)^k := by positivity
    have ht' := Nat.sub_add_cancel (show 1 ≤ (2:ℕ)^k from ht)
    have h' : (x,y) ∈ onCells (2^k-1+2) := by
      rw [show (2:ℕ)^k-1+2 = 2^k+1 by omega]
      exact h
    have ho' : (x,y) ∉ onCells (2^k-1+1) := by rwa [ht']
    obtain ⟨hy',hx'⟩ := strict_octant _ _ _ hy hx h' ho'
    by_contra ne
    obtain ⟨ha,hd⟩ := interior (by omega) hy hx' h ho ne
    have hk2 : 2 ≤ k := by
      by_contra! hs
      have : k = 1 := by omega
      subst k
      norm_num at hd
      omega
    by_cases hl : x+y ≤ 2^k
    · exact ho (h1 k hk2 x y hy' hx' hl h)
    obtain ⟨b,hb,hn,hu⟩ := predecessor _ h' ho'
    rw [ht'] at hb hu
    have hp := parity (2^k) h ho
    push_cast at hp
    obtain ⟨c,hc,hne,hk⟩ := h2 k hk2 x y hy' hx' (lt_of_not_ge hl) ha hd hp b hb hn
    exact hne (hu c hc hk)
  · rintro ⟨rfl,rfl⟩
    exact born_corner k

lemma shape (k : ℕ) (x y : ℤ) :
    ((y = 2*x ∨ y = -2*x ∨ x = 2*y ∨ x = -2*y) ∧ x^2 + y^2 = 5*4^k) ↔
    (|x| = 2*2^k ∧ |y| = 2^k) ∨ (|y| = 2*2^k ∧ |x| = 2^k) := by
  have h4 : (4:ℤ)^k = (2^k)^2 := by rw [← pow_mul, mul_comm k, pow_mul]; norm_num
  have ht : 0 < (2:ℤ)^k := by positivity
  have aux (z : ℤ) (h : z^2 = (2^k)^2) : |z| = 2^k := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e | e <;> rw [e] <;> simp [abs_of_pos ht]
  rw [h4]
  constructor
  · rintro ⟨(e|e|e|e), h⟩
    · subst y
      have := aux x (by linarith)
      right; norm_num [abs_mul, this]
    · subst y
      have := aux x (by linarith)
      right; norm_num [abs_mul, this]
    · subst x
      have := aux y (by linarith)
      left; norm_num [abs_mul, this]
    · subst x
      have := aux y (by linarith)
      left; norm_num [abs_mul, this]
  · intro h
    refine ⟨?_, ?_⟩
    · rcases abs_choice x with hx | hx <;> rcases abs_choice y with hy | hy <;> omega
    rw [← sq_abs x, ← sq_abs y]
    rcases h with ⟨hx, hy⟩ | ⟨hy, hx⟩ <;> rw [hx,hy] <;> ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a319018.main := by
  intro h1 h2 k
  ext ⟨x,y⟩
  rw [Set.mem_ofPred_eq, shape, Set.mem_sdiff, ← absolute _ x y, ← absolute _ x y]
  dsimp only
  have ht : 0 < (2:ℤ)^k := by positivity
  rcases le_total |y| |x| with h | h
  · have hs := sector h1 h2 k |x| |y| (abs_nonneg _) h
    rw [Set.mem_sdiff] at hs
    rw [hs]
    omega
  · rw [swap _ |y| |x|, swap _ |y| |x|]
    have hs := sector h1 h2 k |y| |x| (abs_nonneg _) h
    rw [Set.mem_sdiff] at hs
    rw [hs]
    omega

end OMA.R_oeis_a319018_R1

