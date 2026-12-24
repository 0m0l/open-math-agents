import OMAStatements.S_bipartite_degree_four_median_eigenvalues_near_sqrt_two

-- Problem: Are there infinitely many degree-four alternant molecules with frontier levels near ±√2?
-- Upstream: statements/bipartite-degree-four-median-eigenvalues-near-sqrt-two.lean (declaration OMA.S_bipartite_degree_four_median_eigenvalues_near_sqrt_two.main)
-- Credit: @SpicyTrading

/-!
The answer is no: there is an `ε > 0` (here `10⁻⁶`) such that every connected bipartite graph with maximum degree at most
`4` and `|λ_h| > √2 - ε` has at most `5 ^ 30` vertices. So there are finitely many of them up to isomorphism.

Proof outline.
1. The spectrum of a bipartite graph is symmetric, so `|λ_h|` is the smallest absolute value of an eigenvalue
   (`median_le`, `roots_neg`). Hence `‖A f‖² ≥ λ_h² ‖f‖²` for every vector `f` (`quad_real`). For an integer vector `f`
   with `‖f‖² ≤ 10⁵` this gives `‖A f‖² ≥ 2 ‖f‖²` (`env_of_median`). The number `‖A f‖²` depends only on the degrees and the numbers
   of common neighbours. For example, all degrees are at least `3`.
2. A partial graph (`St`) is a finite graph some of whose vertices are `done`: all their neighbours are known. `Sits` says
   that it is part of `G`. A partial graph is `Dead` if this is impossible. The proofs of `Dead` are trees of cases: choose
   a vertex and go through all possibilities for its other neighbours, known or new. A branch ends with an integer
   vector `f` with `‖A f‖² < 2 ‖f‖²`, with a partial graph which is known to be dead, or with a graph without open
   vertices (it has at most 100 vertices, and `G` is larger). `run` checks such a tree and `run_sound` proves that the check is
   sound. The trees below were found by a computer search, and the kernel checks them.
3. Three searches are enough. First, no vertex has degree `3` (`no_three`). Then no two vertices have two common neighbours
   (`no_c4`). Finally there is no long shortest path (`no_path`): its vertices have the levels `20, 21, ...`, where the
   level is the distance from a vertex, and two vertices with levels too far apart are not adjacent.
   A connected graph with more than `5 ^ 30` vertices has such a path (`card_ball`, `exists_chain`).
-/

namespace Med
open Finset

/-! ### Bits of natural numbers -/

/-- Bit `i` of `m`. -/
def tb (m i : ℕ) : Bool := Nat.beq (Nat.mod (Nat.shiftRight m i) (nat_lit 2)) (nat_lit 1)

theorem tb_eq (m i : ℕ) : tb m i = m.testBit i := by
  change Nat.beq ((m >>> i) % 2) 1 = _
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_iff]

/-- The positions of the bits of `m`, at most `f` of them. -/
def bits : ℕ → ℕ → List ℕ
  | 0, _ => []
  | _ + 1, 0 => []
  | f + 1, m + 1 => Nat.log2 (Nat.succ m) :: bits f (Nat.xor (Nat.succ m) (Nat.shiftLeft (nat_lit 1) (Nat.log2 (Nat.succ m))))

theorem bits_succ (f m : ℕ) :
    bits (f + 1) (m + 1) = Nat.log2 (m + 1) :: bits f ((m + 1) ^^^ (1 <<< Nat.log2 (m + 1))) := rfl

theorem testBit_one_shiftLeft (k j : ℕ) : (1 <<< k).testBit j = decide (k = j) := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]

theorem testBit_clear (m k j : ℕ) (h : m.testBit k = true) :
    (m ^^^ (1 <<< k)).testBit j = (m.testBit j && decide (k ≠ j)) := by
  rw [Nat.testBit_xor, testBit_one_shiftLeft]
  by_cases e : k = j
  · subst e; simp [h]
  · simp [e]

theorem testBit_log2 (m : ℕ) : (m + 1).testBit (Nat.log2 (m + 1)) = true := by
  exact Nat.testBit_log2 (Nat.succ_ne_zero m)

theorem mem_bits {f m c : ℕ} (h : c ∈ bits f m) : m.testBit c = true := by
  induction f generalizing m with
  | zero => simp [bits] at h
  | succ f ih =>
    cases m with
    | zero => simp [bits] at h
    | succ m =>
      rw [bits_succ, List.mem_cons] at h
      rcases h with rfl | h
      · exact testBit_log2 m
      · have := ih h
        rw [testBit_clear _ _ _ (testBit_log2 m)] at this
        simp only [Bool.and_eq_true] at this
        exact this.1

theorem nodup_bits (f m : ℕ) : (bits f m).Nodup := by
  induction f generalizing m with
  | zero => simp [bits]
  | succ f ih =>
    cases m with
    | zero => simp [bits]
    | succ m =>
      rw [bits_succ, List.nodup_cons]
      refine ⟨fun h => ?_, ih _⟩
      have := mem_bits h
      rw [testBit_clear _ _ _ (testBit_log2 m)] at this
      simp at this

theorem bits_complete {f m c : ℕ} (hl : (bits f m).length < f) (h : m.testBit c = true) : c ∈ bits f m := by
  induction f generalizing m with
  | zero => simp at hl
  | succ f ih =>
    cases m with
    | zero => simp at h
    | succ m =>
      rw [bits_succ, List.mem_cons]
      rw [bits_succ, List.length_cons, Nat.add_lt_add_iff_right] at hl
      by_cases e : c = Nat.log2 (m + 1)
      · exact .inl e
      · refine .inr (ih hl ?_)
        rw [testBit_clear _ _ _ (testBit_log2 m), h]
        simp [Ne.symm e]

/-- Evaluates `x` before going on. -/
def frc (x : ℕ) (f : ℕ → Bool) : Bool :=
  match x with
  | 0 => f 0
  | k + 1 => f (k + 1)

theorem frc_eq (x : ℕ) (f : ℕ → Bool) : frc x f = f x := by cases x <;> rfl

/-! ### Partial graphs -/

/-- A partial graph with vertices `0, ..., n - 1`. Bit `w * i + j` of `E` says that `i` and `j` are joined. Bit `i` of
`D` says that all neighbours of `i` are known. Bit `i` of `B` is the side of `i`. The digits (base 256) of `L` and `H`
are bounds for the level. -/
structure St where
  n : ℕ
  E : ℕ
  D : ℕ
  B : ℕ
  L : ℕ
  H : ℕ

def row (w : ℕ) (s : St) (i : ℕ) : ℕ := Nat.mod (Nat.shiftRight s.E (Nat.mul w i)) (Nat.pow (nat_lit 2) w)

def dg (m i : ℕ) : ℕ := Nat.mod (Nat.shiftRight m (Nat.mul (nat_lit 8) i)) (nat_lit 256)

theorem dg_eq (m i : ℕ) : dg m i = (m >>> (8 * i)) % 256 := rfl

theorem row_testBit (w : ℕ) (s : St) (i j : ℕ) :
    (row w s i).testBit j = (decide (j < w) && s.E.testBit (w * i + j)) := by
  change ((s.E >>> (w * i)) % 2 ^ w).testBit j = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

variable {V : Type} [Fintype V] [DecidableEq V]

/-- What is used about the graph. -/
structure Env (G : SimpleGraph V) [DecidableRel G.Adj] (mind : ℕ) (c4 : Bool) : Prop where
  low : ∀ v, mind ≤ #(G.neighborFinset v)
  high : ∀ v, #(G.neighborFinset v) ≤ 4
  conn : G.Connected
  big : 100 < Fintype.card V
  quad : ∀ f : V → ℤ, ∑ v, f v ^ 2 ≤ 100000 → 2 * ∑ v, f v ^ 2 ≤ ∑ v, (∑ u, if G.Adj u v then f u else 0) ^ 2
  noc : c4 = true → ∀ u v, u ≠ v → #(G.neighborFinset u ∩ G.neighborFinset v) ≤ 1

/-- The partial graph `s` sits in `G`: vertex `i` is `φ i`. -/
structure Sits (w : ℕ) (G : SimpleGraph V) (c : V → Bool) (l : V → ℕ) (s : St) (φ : ℕ → V) : Prop where
  nw : s.n ≤ w
  inj : ∀ i < s.n, ∀ j < s.n, φ i = φ j → i = j
  adj : ∀ i < s.n, ∀ j < w, s.E.testBit (w * i + j) = true →
    j < s.n ∧ G.Adj (φ i) (φ j) ∧ s.E.testBit (w * j + i) = true
  done : ∀ i < s.n, s.D.testBit i = true → ∀ v, G.Adj (φ i) v → ∃ j < s.n, s.E.testBit (w * i + j) = true ∧ φ j = v
  side : ∀ i < s.n, c (φ i) = s.B.testBit i
  lo : ∀ i < s.n, dg s.L i ≤ l (φ i)
  hi : ∀ i < s.n, l (φ i) ≤ dg s.H i

/-- The partial graph `s` sits in no graph of the kind described by `Env`. -/
def Dead (w mind : ℕ) (c4 : Bool) (s : St) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) (l : V → ℕ) (φ : ℕ → V),
    Env G mind c4 → (∀ u v, G.Adj u v → c u ≠ c v) → (∀ u v, G.Adj u v → l u ≤ l v + 1) → (∀ v, l v ≤ 255) →
    Sits w G c l s φ → False

section
variable {G : SimpleGraph V} [DecidableRel G.Adj] {w mind : ℕ} {c4 : Bool} {c : V → Bool} {l : V → ℕ} {s : St} {φ : ℕ → V}

theorem Sits.mem_bits (h : Sits w G c l s φ) {f i j : ℕ} (hi : i < s.n) (hj : j ∈ bits f (row w s i)) :
    j < s.n ∧ s.E.testBit (w * i + j) = true ∧ G.Adj (φ i) (φ j) := by
  have := Med.mem_bits hj
  rw [row_testBit, Bool.and_eq_true, decide_eq_true_iff] at this
  have h2 := h.adj i hi j this.1 this.2
  exact ⟨h2.1, this.2, h2.2.1⟩

theorem Sits.row_bit (h : Sits w G c l s φ) {i j : ℕ} (hj : j < s.n) :
    (row w s i).testBit j = s.E.testBit (w * i + j) := by
  rw [row_testBit, decide_eq_true (lt_of_lt_of_le hj h.nw), Bool.true_and]

/-- The known neighbours of `i` as vertices of `G`. -/
theorem Sits.card_image (h : Sits w G c l s φ) {i : ℕ} (hi : i < s.n) (f : ℕ) (p : ℕ → Bool) :
    #(((bits f (row w s i)).filter p).toFinset.image φ) = ((bits f (row w s i)).filter p).length := by
  rw [Finset.card_image_of_injOn, List.toFinset_card_of_nodup ((nodup_bits _ _).filter _)]
  intro a ha b hb e
  simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter] at ha hb
  exact h.inj a (h.mem_bits hi ha.1).1 b (h.mem_bits hi hb.1).1 e

/-- A vertex with four known neighbours has no others. -/
theorem Sits.full (h : Sits w G c l s φ) (env : Env G mind c4) {i : ℕ} (hi : i < s.n)
    (h4 : 4 ≤ (bits 5 (row w s i)).length) (v : V) (hv : G.Adj (φ i) v) :
    ∃ j < s.n, s.E.testBit (w * i + j) = true ∧ φ j = v := by
  have hc := h.card_image hi 5 (fun _ => true)
  simp only [List.filter_true] at hc
  have hsub : (bits 5 (row w s i)).toFinset.image φ ⊆ G.neighborFinset (φ i) := by
    intro u hu
    simp only [Finset.mem_image, List.mem_toFinset] at hu
    obtain ⟨j, hj, rfl⟩ := hu
    exact (G.mem_neighborFinset _ _).2 (h.mem_bits hi hj).2.2
  have := Finset.eq_of_subset_of_card_le hsub (by rw [hc]; exact (env.high _).trans h4)
  have hv' : v ∈ (bits 5 (row w s i)).toFinset.image φ := by
    rw [this]; exact (G.mem_neighborFinset _ _).2 hv
  simp only [Finset.mem_image, List.mem_toFinset] at hv'
  obtain ⟨j, hj, e⟩ := hv'
  exact ⟨j, (h.mem_bits hi hj).1, (h.mem_bits hi hj).2.1, e⟩

end
end Med

namespace Med
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {w mind : ℕ} {c4 : Bool}
  {c : V → Bool} {l : V → ℕ} {s : St} {φ : ℕ → V}

/-! ### Changing a partial graph -/

theorem mul_add_inj {w a b i j : ℕ} (hb : b < w) (hj : j < w) (h : w * a + b = w * i + j) : a = i ∧ b = j := by
  have h1 : (w * a + b) / w = a := by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb, Nat.add_zero]
  have h2 : (w * i + j) / w = i := by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.add_zero]
  have : a = i := by rw [← h1, h, h2]
  subst this
  exact ⟨rfl, by omega⟩

/-- `E` with `x` and `y` joined. -/
def joinE (w E x y : ℕ) : ℕ :=
  Nat.lor (Nat.lor E (Nat.shiftLeft (nat_lit 1) (Nat.add (Nat.mul w x) y))) (Nat.shiftLeft (nat_lit 1) (Nat.add (Nat.mul w y) x))

theorem joinE_testBit {w E x y i j : ℕ} (hx : x < w) (hy : y < w) (hj : j < w) :
    (joinE w E x y).testBit (w * i + j) = true ↔
      E.testBit (w * i + j) = true ∨ (i = x ∧ j = y) ∨ (i = y ∧ j = x) := by
  change (E ||| (1 <<< (w * x + y)) ||| (1 <<< (w * y + x))).testBit _ = true ↔ _
  rw [Nat.testBit_or, Nat.testBit_or, testBit_one_shiftLeft, testBit_one_shiftLeft]
  simp only [Bool.or_eq_true, decide_eq_true_iff]
  constructor
  · rintro ((h | h) | h)
    · exact .inl h
    · obtain ⟨rfl, rfl⟩ := mul_add_inj hy hj h; exact .inr (.inl ⟨rfl, rfl⟩)
    · obtain ⟨rfl, rfl⟩ := mul_add_inj hx hj h; exact .inr (.inr ⟨rfl, rfl⟩)
  · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact .inl (.inl h)
    · exact .inl (.inr rfl)
    · exact .inr rfl

/-- Mark `x` as done. -/
def St.fin (s : St) (x : ℕ) : St := ⟨s.n, s.E, s.D ||| (1 <<< x), s.B, s.L, s.H⟩

theorem Sits.fin (h : Sits w G c l s φ) {x : ℕ}
    (hx : ∀ v, G.Adj (φ x) v → ∃ j < s.n, s.E.testBit (w * x + j) = true ∧ φ j = v) :
    Sits w G c l (s.fin x) φ := by
  refine ⟨h.nw, h.inj, h.adj, fun i hi hd v hv => ?_, h.side, h.lo, h.hi⟩
  have hd' : (s.D ||| (1 <<< x)).testBit i = true := hd
  rw [Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true, decide_eq_true_iff] at hd'
  rcases hd' with hd' | rfl
  · exact h.done i hi hd' v hv
  · exact hx v hv

/-- Join `x` and `y`. -/
def St.join (w : ℕ) (s : St) (x y : ℕ) : St := ⟨s.n, joinE w s.E x y, s.D, s.B, s.L, s.H⟩

theorem Sits.join (h : Sits w G c l s φ) {x y : ℕ} (hx : x < s.n) (hy : y < s.n) (ha : G.Adj (φ x) (φ y)) :
    Sits w G c l (s.join w x y) φ := by
  have xw := lt_of_lt_of_le hx h.nw
  have yw := lt_of_lt_of_le hy h.nw
  refine ⟨h.nw, h.inj, fun i hi j hj hb => ?_, fun i hi hd v hv => ?_, h.side, h.lo, h.hi⟩
  · have iw := lt_of_lt_of_le (show i < s.n from hi) h.nw
    change (joinE w s.E x y).testBit _ = true at hb
    change _ ∧ _ ∧ (joinE w s.E x y).testBit _ = true
    rw [joinE_testBit xw yw hj] at hb
    rw [joinE_testBit xw yw iw]
    rcases hb with hb | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨a1, a2, a3⟩ := h.adj i hi j hj hb
      exact ⟨a1, a2, .inl a3⟩
    · exact ⟨hy, ha, .inr (.inr ⟨rfl, rfl⟩)⟩
    · exact ⟨hx, ha.symm, .inr (.inl ⟨rfl, rfl⟩)⟩
  · obtain ⟨j, hj, h1, h2⟩ := h.done i hi hd v hv
    exact ⟨j, hj, (joinE_testBit xw yw (lt_of_lt_of_le hj h.nw)).2 (.inl h1), h2⟩

/-- A new vertex, joined to `x`, with level between `lo` and `hi`. -/
def St.new (w : ℕ) (s : St) (x lo hi : ℕ) : St :=
  ⟨s.n + 1, joinE w s.E x s.n, s.D, if tb s.B x then s.B else s.B ||| (1 <<< s.n), s.L ||| (lo <<< (8 * s.n)),
    s.H ||| (hi <<< (8 * s.n))⟩

/-- There is room for a new vertex. -/
def St.room (w : ℕ) (s : St) : Bool :=
  Nat.blt s.n w && Nat.beq (s.E >>> (w * s.n)) 0 && Nat.beq (s.D >>> s.n) 0 && Nat.beq (s.B >>> s.n) 0 &&
    Nat.beq (s.L >>> (8 * s.n)) 0 && Nat.beq (s.H >>> (8 * s.n)) 0

theorem testBit_of_shift {m k i : ℕ} (h : m >>> k = 0) (hi : k ≤ i) : m.testBit i = false := by
  have : (m >>> k).testBit (i - k) = false := by rw [h, Nat.zero_testBit]
  rwa [Nat.testBit_shiftRight, Nat.add_sub_cancel' hi] at this

theorem dg_or_lt {m a n i : ℕ} (hi : i < n) : dg (m ||| (a <<< (8 * n))) i = dg m i := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [dg_eq, dg_eq, show 256 = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hj : j < 8
  · have : ¬ (8 * i + j ≥ 8 * n) := by omega
    simp [this]
  · simp [hj]

theorem dg_or_eq {m a n : ℕ} (h : m >>> (8 * n) = 0) (ha : a < 256) : dg (m ||| (a <<< (8 * n))) n = a := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [dg_eq, show 256 = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_or,
    Nat.testBit_shiftLeft, testBit_of_shift h (Nat.le_add_right _ _)]
  by_cases hj : j < 8
  · simp [hj]
  · have : a.testBit j = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (by
      calc 256 = 2 ^ 8 := rfl
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [hj, this]

theorem Sits.new (h : Sits w G c l s φ) (hc : ∀ u v, G.Adj u v → c u ≠ c v) {x lo hi : ℕ} (hr : s.room w = true)
    (hx : x < s.n) {v : V} (ha : G.Adj (φ x) v) (hv : ∀ j < s.n, φ j ≠ v) (hlo : lo ≤ l v) (hhi : l v ≤ hi)
    (h1 : lo < 256) (h2 : hi < 256) :
    Sits w G c l (s.new w x lo hi) (Function.update φ s.n v) := by
  simp only [St.room, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hr
  obtain ⟨⟨⟨⟨⟨r1, r2⟩, r3⟩, r4⟩, r5⟩, r6⟩ := hr
  have xw := lt_of_lt_of_le hx h.nw
  have old : ∀ i < s.n, Function.update φ s.n v i = φ i := fun i hi => Function.update_of_ne (by omega) _ _
  have nw : Function.update φ s.n v s.n = v := Function.update_self _ _ _
  have noE : ∀ j, s.E.testBit (w * s.n + j) = false := fun j => testBit_of_shift r2 (Nat.le_add_right _ _)
  refine ⟨r1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj e
    change i < s.n + 1 at hi
    change j < s.n + 1 at hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl <;> rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [old i hi, old j hj] at e; exact h.inj i hi j hj e
    · rw [old i hi, nw] at e; exact absurd e (hv i hi)
    · rw [old j hj, nw] at e; exact absurd e.symm (hv j hj)
    · rfl
  · intro i hi j hj hb
    change i < s.n + 1 at hi
    change (joinE w s.E x s.n).testBit _ = true at hb
    change j < s.n + 1 ∧ _ ∧ (joinE w s.E x s.n).testBit _ = true
    rw [joinE_testBit xw r1 hj] at hb
    rw [joinE_testBit xw r1 (lt_of_lt_of_le hi r1)]
    rcases hb with hb | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · obtain ⟨a1, a2, a3⟩ := h.adj i hi j hj hb
        rw [old i hi, old j a1]
        exact ⟨by omega, a2, .inl a3⟩
      · rw [noE] at hb; exact absurd hb (by simp)
    · rw [old _ hx, nw]; exact ⟨by omega, ha, .inr (.inr ⟨rfl, rfl⟩)⟩
    · rw [old _ hx, nw]; exact ⟨by omega, ha.symm, .inr (.inl ⟨rfl, rfl⟩)⟩
  · intro i hi hd u hu
    change i < s.n + 1 at hi
    change s.D.testBit i = true at hd
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [old i hi] at hu
      obtain ⟨j, hj, a1, a2⟩ := h.done i hi hd u hu
      exact ⟨j, by change j < s.n + 1; omega, (joinE_testBit xw r1 (by omega)).2 (.inl a1), by rw [old j hj]; exact a2⟩
    · rw [testBit_of_shift r3 le_rfl] at hd; exact absurd hd (by simp)
  · intro i hi
    change i < s.n + 1 at hi
    change _ = (if tb s.B x then s.B else s.B ||| (1 <<< s.n)).testBit i
    have hsx := h.side x hx
    rw [tb_eq]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [old i hi, h.side i hi]
      split
      · rfl
      · rw [Nat.testBit_or, testBit_one_shiftLeft, decide_eq_false (by omega : ¬ s.n = i), Bool.or_false]
    · rw [nw]
      have hne := hc _ _ ha
      rw [hsx] at hne
      split
      · next hb => rw [testBit_of_shift r4 le_rfl]; rw [hb] at hne; simpa using hne
      · next hb =>
        rw [Nat.testBit_or, testBit_one_shiftLeft, decide_eq_true rfl, Bool.or_true]
        simp only [Bool.not_eq_true] at hb
        rw [hb] at hne; simpa using hne
  · intro i hi
    change i < s.n + 1 at hi
    change dg (s.L ||| (lo <<< (8 * s.n))) i ≤ _
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [old i hi, dg_or_lt hi]; exact h.lo i hi
    · rw [nw, dg_or_eq r5 h1]; exact hlo
  · intro i hi
    change i < s.n + 1 at hi
    change _ ≤ dg (s.H ||| (_ <<< (8 * s.n))) i
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [old i hi, dg_or_lt hi]; exact h.hi i hi
    · rw [nw, dg_or_eq r6 h2]; exact hhi

end Med

namespace Med
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {w mind : ℕ} {c4 : Bool}
  {c : V → Bool} {l : V → ℕ} {s : St} {φ : ℕ → V}

/-! ### Integer vectors that contradict the bound on the eigenvalues -/

/-- An entry of an integer vector: the value at the vertex `i` is `m`, or `-m` if `b` holds. -/
structure Ent where
  i : ℕ
  b : Bool
  m : ℕ

def Ent.z (a : Ent) : ℤ := if a.b then -(a.m : ℤ) else a.m

def dec : ℕ → ℕ → List Ent
  | 0, _ => []
  | _ + 1, 0 => []
  | f + 1, k + 1 => ⟨Nat.mod (Nat.succ k) (nat_lit 128), tb (Nat.succ k) (nat_lit 7),
    Nat.mod (Nat.shiftRight (Nat.succ k) (nat_lit 8)) (nat_lit 32)⟩ :: dec f (Nat.shiftRight (Nat.succ k) (nat_lit 13))

/-- Number of bits, at most `5`. -/
def pc : ℕ → ℕ
  | 0 => 0
  | m + 1 => (bits 5 (Nat.succ m)).length

theorem pc_eq (m : ℕ) : pc m = (bits 5 m).length := by cases m <;> rfl

/-- Known common neighbours. -/
def codL (w : ℕ) (s : St) (i j : ℕ) : ℕ := pc (Nat.land (row w s i) (row w s j))

/-- Possible common neighbours of `i` and `j`, where all neighbours of `i` are known. -/
def codD (w : ℕ) (s : St) (i j : ℕ) : ℕ :=
  bif tb s.D j then pc (Nat.land (row w s i) (row w s j))
  else pc (Nat.lor (Nat.land (row w s i) (row w s j)) (Nat.xor (row w s i) (Nat.land (row w s i) s.D)))

def codU (w : ℕ) (s : St) (i j : ℕ) : ℕ :=
  bif tb s.D i then codD w s i j else bif tb s.D j then codD w s j i else 4

def degU (w : ℕ) (s : St) (i : ℕ) : ℕ := bif tb s.D i then pc (row w s i) else 4

theorem Sits.card_sub (h : Sits w G c l s φ) {i m : ℕ} (hi : i < s.n)
    (hm : ∀ k, m.testBit k = true → (row w s i).testBit k = true) :
    #((bits 5 m).toFinset.image φ) = pc m ∧ (bits 5 m).toFinset.image φ ⊆ G.neighborFinset (φ i) := by
  have key : ∀ k ∈ bits 5 m, k < s.n ∧ G.Adj (φ i) (φ k) := by
    intro k hk
    have := hm k (Med.mem_bits hk)
    rw [row_testBit, Bool.and_eq_true, decide_eq_true_iff] at this
    have h2 := h.adj i hi k this.1 this.2
    exact ⟨h2.1, h2.2.1⟩
  constructor
  · rw [Finset.card_image_of_injOn, List.toFinset_card_of_nodup (nodup_bits _ _), pc_eq]
    intro a ha b hb e
    simp only [Finset.mem_coe, List.mem_toFinset] at ha hb
    exact h.inj a (key a ha).1 b (key b hb).1 e
  · intro u hu
    simp only [Finset.mem_image, List.mem_toFinset] at hu
    obtain ⟨k, hk, rfl⟩ := hu
    exact (G.mem_neighborFinset _ _).2 (key k hk).2

theorem Sits.codL_le (h : Sits w G c l s φ) {i j : ℕ} (hi : i < s.n) (hj : j < s.n) :
    codL w s i j ≤ #(G.neighborFinset (φ i) ∩ G.neighborFinset (φ j)) := by
  have h1 := h.card_sub hi (m := row w s i &&& row w s j) fun k hk => by
    rw [Nat.testBit_and, Bool.and_eq_true] at hk; exact hk.1
  have h2 := h.card_sub hj (m := row w s i &&& row w s j) fun k hk => by
    rw [Nat.testBit_and, Bool.and_eq_true] at hk; exact hk.2
  change pc (row w s i &&& row w s j) ≤ _
  rw [← h1.1]
  exact Finset.card_le_card (Finset.subset_inter h1.2 h2.2)

theorem Sits.bits_len (h : Sits w G c l s φ) (env : Env G mind c4) {i : ℕ} (hi : i < s.n) :
    (bits 5 (row w s i)).length < 5 := by
  have hc := h.card_image hi 5 (fun _ => true)
  simp only [List.filter_true] at hc
  have hsub : (bits 5 (row w s i)).toFinset.image φ ⊆ G.neighborFinset (φ i) := by
    intro u hu
    simp only [Finset.mem_image, List.mem_toFinset] at hu
    obtain ⟨j, hj, rfl⟩ := hu
    exact (G.mem_neighborFinset _ _).2 (h.mem_bits hi hj).2.2
  have := (Finset.card_le_card hsub).trans (env.high _)
  omega

theorem Sits.le_pc (h : Sits w G c l s φ) (env : Env G mind c4) {i m : ℕ} (hi : i < s.n)
    (hm : ∀ k, m.testBit k = true → (row w s i).testBit k = true) {A : Finset V}
    (hA : ∀ u ∈ A, ∃ k, m.testBit k = true ∧ φ k = u) : #A ≤ pc m := by
  obtain ⟨h1, h2⟩ := h.card_sub hi hm
  have h3 : (bits 5 m).length < 5 := by
    have := (Finset.card_le_card h2).trans (env.high _)
    rw [h1, pc_eq] at this; omega
  rw [← h1]
  refine Finset.card_le_card fun u hu => ?_
  obtain ⟨k, hk, rfl⟩ := hA u hu
  exact Finset.mem_image_of_mem _ (List.mem_toFinset.2 (bits_complete h3 hk))

theorem Sits.le_codD (h : Sits w G c l s φ) (env : Env G mind c4) {i j : ℕ} (hi : i < s.n) (hj : j < s.n)
    (hd : s.D.testBit i = true) : #(G.neighborFinset (φ i) ∩ G.neighborFinset (φ j)) ≤ codD w s i j := by
  have key : ∀ u ∈ G.neighborFinset (φ i) ∩ G.neighborFinset (φ j), ∃ k < s.n, s.E.testBit (w * i + k) = true ∧ φ k = u ∧
      (s.E.testBit (w * j + k) = true ∨ (s.D.testBit j = false ∧ s.D.testBit k = false)) := by
    intro u hu
    rw [Finset.mem_inter, G.mem_neighborFinset, G.mem_neighborFinset] at hu
    obtain ⟨k, hk, hb, rfl⟩ := h.done i hi hd u hu.1
    refine ⟨k, hk, hb, rfl, ?_⟩
    by_cases h1 : s.E.testBit (w * j + k) = true
    · exact .inl h1
    · have h2 : s.D.testBit j ≠ true := fun hd2 => by
        obtain ⟨k', hk', hb', e⟩ := h.done j hj hd2 _ hu.2
        rw [h.inj _ hk' _ hk e] at hb'
        exact h1 hb'
      have h3 : s.D.testBit k ≠ true := fun hd2 => by
        obtain ⟨j', hj', hb', e⟩ := h.done k hk hd2 _ hu.2.symm
        rw [h.inj _ hj' _ hj e] at hb'
        exact h1 (h.adj k hk j (lt_of_lt_of_le hj h.nw) hb').2.2
      simp only [Bool.not_eq_true] at h2 h3
      exact .inr ⟨h2, h3⟩
  change _ ≤ bif tb s.D j then pc (row w s i &&& row w s j)
    else pc ((row w s i &&& row w s j) ||| (row w s i ^^^ (row w s i &&& s.D)))
  rw [cond_eq_ite]
  split
  · next hj2 =>
    rw [tb_eq] at hj2
    refine h.le_pc env hi (fun k hk => by rw [Nat.testBit_and, Bool.and_eq_true] at hk; exact hk.1) fun u hu => ?_
    obtain ⟨k, hk, hb, e, h1 | h1⟩ := key u hu
    · exact ⟨k, by rw [Nat.testBit_and, h.row_bit hk, h.row_bit hk, hb, h1]; rfl, e⟩
    · rw [h1.1] at hj2; exact absurd hj2 (by simp)
  · refine h.le_pc env hi (fun k hk => ?_) fun u hu => ?_
    · rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and] at hk
      revert hk
      cases (row w s i).testBit k <;> simp
    · obtain ⟨k, hk, hb, e, h1 | h1⟩ := key u hu
      · exact ⟨k, by rw [Nat.testBit_or, Nat.testBit_and, h.row_bit hk, h.row_bit hk, hb, h1]; rfl, e⟩
      · exact ⟨k, by simp [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, h.row_bit hk, hb, h1.2], e⟩

/-- Two vertices have at most two common neighbours. -/
theorem Env.two (env : Env G mind c4) {u v : V} (huv : u ≠ v) : #(G.neighborFinset u ∩ G.neighborFinset v) ≤ 2 := by
  let f : V → ℤ := fun x => (if u = x then 1 else 0) - (if v = x then 1 else 0)
  have hf : ∑ x, f x ^ 2 = 2 := by
    have : ∀ x, f x ^ 2 = (if u = x then 1 else 0) + (if v = x then 1 else 0) := by
      intro x
      simp only [f]
      split_ifs with h1 h2
      · exact absurd (h1.trans h2.symm) huv
      all_goals norm_num
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    norm_num
  have h1 := env.quad f (by rw [hf]; norm_num)
  have h2 : ∀ w, (∑ x, if G.Adj x w then f x else 0) ^ 2 =
      ((if G.Adj u w then (1 : ℤ) else 0) + (if G.Adj v w then (1 : ℤ) else 0)) -
        2 * (if G.Adj u w ∧ G.Adj v w then (1 : ℤ) else 0) := by
    intro w
    have : ∀ x, (if G.Adj x w then f x else 0) =
        (if u = x then (if G.Adj x w then 1 else 0) else 0) - (if v = x then (if G.Adj x w then 1 else 0) else 0) := by
      intro x; simp only [f]; split_ifs <;> norm_num
    simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    by_cases a : G.Adj u w <;> by_cases b : G.Adj v w <;> simp [a, b]
  rw [hf] at h1
  simp only [h2, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole] at h1
  have e1 : ∀ x, (univ.filter fun w => G.Adj x w) = G.neighborFinset x := fun x => by ext; simp
  have e2 : (univ.filter fun w => G.Adj u w ∧ G.Adj v w) = G.neighborFinset u ∩ G.neighborFinset v := by ext; simp
  rw [e1, e1, e2] at h1
  have h3 := env.high u
  have h4 := env.high v
  zify at h3 h4 ⊢
  linarith

theorem Sits.le_codU (h : Sits w G c l s φ) (env : Env G mind c4) {i j : ℕ} (hi : i < s.n) (hj : j < s.n) :
    #(G.neighborFinset (φ i) ∩ G.neighborFinset (φ j)) ≤ codU w s i j := by
  rw [codU, cond_eq_ite, cond_eq_ite]
  split
  · next hd => exact h.le_codD env hi hj (by rwa [tb_eq] at hd)
  · split
    · next hd => rw [Finset.inter_comm]; exact h.le_codD env hj hi (by rwa [tb_eq] at hd)
    · exact (Finset.card_le_card Finset.inter_subset_left).trans (env.high _)

theorem Sits.le_degU (h : Sits w G c l s φ) (env : Env G mind c4) {i : ℕ} (hi : i < s.n) :
    #(G.neighborFinset (φ i)) ≤ degU w s i := by
  rw [degU, cond_eq_ite, pc_eq]
  split
  · next hd =>
    rw [tb_eq] at hd
    have hc := h.card_image hi 5 (fun _ => true)
    simp only [List.filter_true] at hc
    rw [← hc]
    refine Finset.card_le_card fun u hu => ?_
    obtain ⟨k, hk, hb, rfl⟩ := h.done i hi hd u ((G.mem_neighborFinset _ _).1 hu)
    simp only [Finset.mem_image, List.mem_toFinset]
    exact ⟨k, bits_complete (h.bits_len env hi) (by rw [h.row_bit hk]; exact hb), rfl⟩
  · exact env.high _

/-- Contribution of the pairs with equal signs. -/
def crossP (w : ℕ) (s : St) (a : Ent) : List Ent → ℕ
  | [] => 0
  | b :: t => Nat.add (bif (bif a.b then b.b else !b.b) then Nat.mul b.m (codU w s a.i b.i) else 0) (crossP w s a t)

/-- Contribution of the pairs with different signs. -/
def crossN (w : ℕ) (s : St) (a : Ent) : List Ent → ℕ
  | [] => 0
  | b :: t => Nat.add (bif (bif a.b then b.b else !b.b) then 0 else Nat.mul b.m (codL w s a.i b.i)) (crossN w s a t)

def posP (w : ℕ) (s : St) : List Ent → ℕ
  | [] => 0
  | a :: t => a.m * a.m * degU w s a.i + 2 * a.m * crossP w s a t + posP w s t

def negP (w : ℕ) (s : St) : List Ent → ℕ
  | [] => 0
  | a :: t => 2 * (a.m * a.m) + 2 * a.m * crossN w s a t + negP w s t

def nrm : List Ent → ℕ
  | [] => 0
  | a :: t => a.m * a.m + nrm t

/-- The indices increase and are less than `n`. -/
def incr (n : ℕ) : ℕ → List Ent → Bool
  | _, [] => true
  | k, a :: t => Nat.ble k a.i && Nat.blt a.i n && incr n (a.i + 1) t

theorem incr_mem {n k : ℕ} {t : List Ent} (h : incr n k t = true) : ∀ a ∈ t, k ≤ a.i ∧ a.i < n := by
  induction t generalizing k with
  | nil => simp
  | cons a t ih =>
    rw [incr, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨h.1.1, h.1.2⟩
    · have := ih h.2 b hb
      exact ⟨by omega, this.2⟩

/-- The vector in `G`. -/
def fv (φ : ℕ → V) (t : List Ent) (v : V) : ℤ := (t.map fun a => if φ a.i = v then a.z else 0).sum

def gv (G : SimpleGraph V) [DecidableRel G.Adj] (φ : ℕ → V) (t : List Ent) (v : V) : ℤ :=
  (t.map fun a => if G.Adj (φ a.i) v then a.z else 0).sum

theorem sum_fv (t : List Ent) (v : V) : (∑ u, if G.Adj u v then fv φ t u else 0) = gv G φ t v := by
  induction t with
  | nil => simp [fv, gv]
  | cons a t ih =>
    have h1 : ∀ u, (if G.Adj u v then fv φ (a :: t) u else 0) =
        (if φ a.i = u then (if G.Adj u v then a.z else 0) else 0) + (if G.Adj u v then fv φ t u else 0) := by
      intro u
      simp only [fv, List.map_cons, List.sum_cons]
      split_ifs <;> simp
    simp only [h1]
    rw [Finset.sum_add_distrib, ih, Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    simp only [gv, List.map_cons, List.sum_cons]

theorem fv_eq_zero (h : Sits w G c l s φ) {n k : ℕ} (hn : n ≤ s.n) {t : List Ent} (ht : incr n k t = true) {i : ℕ}
    (hi : i < k) (his : i < s.n) : fv φ t (φ i) = 0 := by
  rw [fv]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  have := incr_mem ht a ha
  rw [if_neg]
  intro e
  have := h.inj _ (by omega) _ his e
  omega

theorem z_sq (a : Ent) : a.z ^ 2 = ((a.m * a.m : ℕ) : ℤ) := by
  rw [Ent.z]; split <;> push_cast <;> ring

theorem norm_fv (h : Sits w G c l s φ) {k : ℕ} {t : List Ent} (ht : incr s.n k t = true) :
    ∑ v, fv φ t v ^ 2 = (nrm t : ℤ) := by
  induction t generalizing k with
  | nil => simp [fv, nrm]
  | cons a t ih =>
    rw [incr, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at ht
    have h1 : ∀ v, fv φ (a :: t) v ^ 2 = (if φ a.i = v then a.z ^ 2 + 2 * a.z * fv φ t (φ a.i) else 0) + fv φ t v ^ 2 := by
      intro v
      simp only [fv, List.map_cons, List.sum_cons]
      split_ifs with e
      · subst e; ring
      · ring
    simp only [h1]
    rw [Finset.sum_add_distrib, ih ht.2, Finset.sum_ite_eq, if_pos (Finset.mem_univ _),
      fv_eq_zero h le_rfl ht.2 (Nat.lt_succ_self _) ht.1.2, nrm, z_sq]
    push_cast; ring

theorem sum_adj_mul (u : V) (g : V → ℤ) : (∑ v, if G.Adj u v then g v else 0) = ∑ v ∈ G.neighborFinset u, g v := by
  rw [← Finset.sum_filter]
  congr 1
  ext v; simp

theorem cross_le (h : Sits w G c l s φ) (env : Env G mind c4) (a : Ent) (ha : a.i < s.n) {t : List Ent}
    (ht : ∀ b ∈ t, b.i < s.n) :
    a.z * (∑ v ∈ G.neighborFinset (φ a.i), gv G φ t v) + (a.m * crossN w s a t : ℕ) ≤ (a.m * crossP w s a t : ℕ) := by
  induction t with
  | nil => simp [gv, crossN, crossP]
  | cons b t ih =>
    have ih' := ih fun b hb => ht b (List.mem_cons_of_mem _ hb)
    have hb := ht b List.mem_cons_self
    have h1 : (∑ v ∈ G.neighborFinset (φ a.i), gv G φ (b :: t) v) =
        b.z * (#(G.neighborFinset (φ a.i) ∩ G.neighborFinset (φ b.i)) : ℕ) + ∑ v ∈ G.neighborFinset (φ a.i), gv G φ t v := by
      simp only [gv, List.map_cons, List.sum_cons]
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 4
      ext v; simp
    have hL := h.codL_le ha hb
    have hU := h.le_codU env ha hb
    have eN : crossN w s a (b :: t) = (bif (bif a.b then b.b else !b.b) then 0 else b.m * codL w s a.i b.i) + crossN w s a t := rfl
    have eP : crossP w s a (b :: t) = (bif (bif a.b then b.b else !b.b) then b.m * codU w s a.i b.i else 0) + crossP w s a t := rfl
    rw [h1, eN, eP]
    set k := #(G.neighborFinset (φ a.i) ∩ G.neighborFinset (φ b.i))
    have key : a.z * (b.z * (k : ℤ)) + ((a.m * (bif (bif a.b then b.b else !b.b) then 0 else b.m * codL w s a.i b.i) : ℕ) : ℤ) ≤
        ((a.m * (bif (bif a.b then b.b else !b.b) then b.m * codU w s a.i b.i else 0) : ℕ) : ℤ) := by
      have e1 : (a.m * (b.m * codL w s a.i b.i) : ℕ) ≤ a.m * (b.m * k) := by gcongr
      have e2 : (a.m * (b.m * k) : ℕ) ≤ a.m * (b.m * codU w s a.i b.i) := by gcongr
      zify at e1 e2
      rw [Ent.z, Ent.z]
      cases a.b <;> cases b.b <;> simp <;> linarith
    push_cast at key ih' ⊢
    linarith

theorem quad_le (h : Sits w G c l s φ) (env : Env G mind c4) {t : List Ent} (ht : ∀ b ∈ t, b.i < s.n) :
    ∑ v, gv G φ t v ^ 2 + (negP w s t : ℤ) ≤ (posP w s t : ℤ) + 2 * (nrm t : ℤ) := by
  induction t with
  | nil => simp [gv, negP, posP, nrm]
  | cons a t ih =>
    have ih' := ih fun b hb => ht b (List.mem_cons_of_mem _ hb)
    have ha := ht a List.mem_cons_self
    have h1 : ∀ v, gv G φ (a :: t) v ^ 2 = (if G.Adj (φ a.i) v then a.z ^ 2 else 0) +
        2 * (a.z * (if G.Adj (φ a.i) v then gv G φ t v else 0)) + gv G φ t v ^ 2 := by
      intro v
      simp only [gv, List.map_cons, List.sum_cons]
      split_ifs <;> ring
    simp only [h1]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_adj_mul, sum_adj_mul,
      Finset.sum_const, nsmul_eq_mul, z_sq, negP, posP, nrm]
    have h2 := cross_le h env a ha fun b hb => ht b (List.mem_cons_of_mem _ hb)
    have h3 : (#(G.neighborFinset (φ a.i)) * (a.m * a.m) : ℕ) ≤ a.m * a.m * degU w s a.i := by
      rw [mul_comm]; gcongr; exact h.le_degU env ha
    zify at h3
    push_cast at h2 ih' ⊢
    linarith

/-- The vector `t` shows that the partial graph is impossible. -/
def vecOK (w : ℕ) (s : St) (t : List Ent) : Bool :=
  incr s.n 0 t && Nat.ble (nrm t) 100000 && Nat.blt (posP w s t) (negP w s t)

theorem vec_sound (h : Sits w G c l s φ) (env : Env G mind c4) {t : List Ent} (ht : vecOK w s t = true) : False := by
  rw [vecOK, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at ht
  obtain ⟨⟨h1, h2⟩, h3⟩ := ht
  have e1 := norm_fv h h1
  have e2 := quad_le h env fun b hb => (incr_mem h1 b hb).2
  have e3 := env.quad (fv φ t) (by rw [e1]; exact_mod_cast h2)
  simp only [sum_fv] at e3
  rw [e1] at e3
  zify at h3
  linarith

/-- A leaf of the case split: a vector, or two vertices with two common neighbours. -/
def leaf (w : ℕ) (c4 : Bool) (s : St) (z : ℕ) : Bool :=
  bif Nat.beq (z % 2) 0 then vecOK w s (dec 40 (z / 2))
  else c4 && Nat.blt (z / 2 % 128) (z / 256) && Nat.blt (z / 256) s.n && Nat.ble 2 (codL w s (z / 2 % 128) (z / 256))

theorem leaf_sound (h : Sits w G c l s φ) (env : Env G mind c4) {z : ℕ} (hz : leaf w c4 s z = true) : False := by
  rw [leaf, cond_eq_ite] at hz
  split at hz
  · exact vec_sound h env hz
  · simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hz
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hz
    have h4 := h.codL_le (lt_trans h1 h2) h2
    have h5 := env.noc h0 _ _ fun e => by
      have := h.inj _ (lt_trans h1 h2) _ h2 e
      omega
    omega

end Med

namespace Med
open Finset

/-! ### The case split -/

/-- The set of the positions in a list, as bits. -/
def msk : List ℕ → ℕ
  | [] => 0
  | a :: t => (1 <<< a) ||| msk t

theorem msk_testBit (t : List ℕ) (j : ℕ) : (msk t).testBit j = true ↔ j ∈ t := by
  induction t with
  | nil => simp [msk]
  | cons a t ih =>
    rw [msk, Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true, ih, decide_eq_true_iff, List.mem_cons]
    exact or_congr_left eq_comm

/-- Digit `i` (base `w`) of `m`. -/
def pm (w m i : ℕ) : ℕ := Nat.mod (Nat.shiftRight m (Nat.mul (Nat.log2 w) i)) w

/-- Vertex `i` of `r` can be placed at vertex `pm w m i` of `s`; `fl` says whether the two sides are exchanged. -/
def placeOK (w : ℕ) (r s : St) (fl : Bool) (m i : ℕ) : Bool :=
  frc (pm w m i) fun p => frc (row w r i) fun e => frc (row w s p) fun e' =>
    frc (msk ((bits 5 e).map (pm w m))) fun q =>
      Nat.blt p s.n && Nat.blt (bits 5 e).length 5 && ((bits 5 e).all fun j => Nat.blt j r.n && tb (row w r j) i) &&
      Nat.beq (q &&& e') q && (if tb r.D i then tb s.D p && Nat.beq q e' else true) &&
      (tb r.B i == (tb s.B p ^^ fl)) && Nat.ble (dg r.L i) (dg s.L p) && Nat.ble (dg s.H p) (dg r.H i)

/-- All vertices below `k` can be placed, at different positions. -/
def placeAll (w : ℕ) (r s : St) (fl : Bool) (m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, u => placeOK w r s fl m k && !(tb u (pm w m k)) && frc (u ||| (1 <<< pm w m k)) (placeAll w r s fl m k)

/-- `r` sits in `s`. -/
def refOK (w : ℕ) (r s : St) (fl : Bool) (m : ℕ) : Bool := Nat.ble r.n w && frc r.E fun E => placeAll w ⟨r.n, E, r.D, r.B, r.L, r.H⟩ s fl m r.n 0

/-- The level ranges of `x` and `y` are too far apart for an edge. -/
def far (s : St) (x y : ℕ) : Bool := Nat.blt (dg s.H x + 1) (dg s.L y) || Nat.blt (dg s.H y + 1) (dg s.L x)

/-- `x` and `y` are not adjacent: their levels are too far apart, or a neighbour of `x` would have too many common
neighbours with `y`. -/
def excl (w : ℕ) (c4 : Bool) (s : St) (x y : ℕ) : Bool :=
  far s x y || (bits 5 (row w s x)).any fun k => Nat.ble (if c4 then 1 else 2) (pc (row w s k &&& row w s y))

/-- Each vertex of `s` that can be a neighbour of `x` is in the list `C`. -/
def cover (w : ℕ) (c4 : Bool) (s : St) (x : ℕ) (C : List ℕ) : Bool :=
  frc (2 ^ s.n - 1) fun u =>
    frc (((row w s x ||| s.D ||| (if tb s.B x then s.B else u ^^^ s.B) ||| msk C) &&& u) ^^^ u) fun r =>
      Nat.blt (bits (s.n + 1) r).length (s.n + 1) && (bits (s.n + 1) r).all (excl w c4 s x)

/-- Trees of cases. -/
inductive T
  | l (z : ℕ)
  | e
  | r (k : ℕ) (fl : Bool) (m : ℕ)
  | n (x : ℕ) (C Z : List ℕ) (t : T)
  | b (t u : T)
  | w (t : T)

instance (n : ℕ) : OfNat T n := ⟨.l n⟩

/-- `s` with `x` done. -/
def goFin (s : St) (x : ℕ) (k : St → Bool) : Bool := frc (s.D ||| (1 <<< x)) fun D => k ⟨s.n, s.E, D, s.B, s.L, s.H⟩

/-- `s` with `x` and `y` joined; if `y` has four neighbours now, it is done. -/
def goJoin (w : ℕ) (s : St) (x y : ℕ) (k : St → Bool) : Bool :=
  frc (joinE w s.E x y) fun E =>
    if Nat.ble 4 (bits 5 (row w ⟨s.n, E, s.D, s.B, s.L, s.H⟩ y)).length then goFin ⟨s.n, E, s.D, s.B, s.L, s.H⟩ y k
    else k ⟨s.n, E, s.D, s.B, s.L, s.H⟩

/-- `s` with a new neighbour of `x`. -/
def goNew (w : ℕ) (s : St) (x : ℕ) (k : St → Bool) : Bool :=
  s.room w && frc (s.new w x (dg s.L x - 1) (min (dg s.H x + 1) 255)).E fun E =>
    frc (s.new w x (dg s.L x - 1) (min (dg s.H x + 1) 255)).B fun B =>
    frc (s.new w x (dg s.L x - 1) (min (dg s.H x + 1) 255)).L fun L =>
    frc (s.new w x (dg s.L x - 1) (min (dg s.H x + 1) 255)).H fun H =>
    frc (s.n + 1) fun n => k ⟨n, E, s.D, B, L, H⟩

/-- Go on with `x`, or without it if it has four neighbours now. -/
def goOn (w x : ℕ) (k k' : St → Bool) (s : St) : Bool :=
  if Nat.ble 4 (pc (row w s x)) then goFin s x k else k' s

/-- The first vertices in `C` are not neighbours of `x`, by the vectors in `Z`. -/
def exOK (w : ℕ) (c4 : Bool) (s : St) (x : ℕ) : List ℕ → List ℕ → Bool
  | _, [] => true
  | [], _ :: _ => false
  | y :: C, z :: Z => goJoin w s x y (goOn w x (fun s' => leaf w c4 s' z) fun s' => leaf w c4 s' z) && exOK w c4 s x C Z

def refAt : List St → ℕ → Option St
  | [], _ => none
  | r :: _, 0 => some r
  | _ :: t, k + 1 => refAt t k

/-- Checks a tree of cases. The second argument is the vertex whose neighbours are being found, with the list of the known
vertices that remain to be decided. -/
def run (w mind : ℕ) (c4 : Bool) (R : List St) : T → Option (ℕ × List ℕ) → St → Bool
  | .l z, _, s => leaf w c4 s z
  | .e, o, s => o.isNone && Nat.beq (2 ^ s.n - 1 &&& s.D) (2 ^ s.n - 1) && Nat.ble s.n 100 && Nat.blt 0 s.n
  | .r k fl m, _, s => match refAt R k with
    | none => false
    | some r => refOK w r s fl m
  | .n x C Z t, _, s => Nat.blt x s.n && C.all (fun y => Nat.blt y s.n) && cover w c4 s x C && exOK w c4 s x C Z &&
      run w mind c4 R t (some (x, C.drop Z.length)) s
  | .b t u, o, s => match o with
    | none => false
    | some (x, y :: C) => run w mind c4 R t (some (x, C)) s &&
        goJoin w s x y (goOn w x (run w mind c4 R u none) (run w mind c4 R u (some (x, C))))
    | some (x, []) => goFin s x (run w mind c4 R t none) &&
        goNew w s x (goOn w x (run w mind c4 R u none) (run w mind c4 R u (some (x, []))))
  | .w t, o, s => match o with
    | some (x, []) => Nat.blt (pc (row w s x)) mind &&
        goNew w s x (goOn w x (run w mind c4 R t none) (run w mind c4 R t (some (x, []))))
    | _ => false

/-- Edges from a list of pairs (base `w`). -/
def edE (w : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | f + 1, k + 1 => joinE w (edE w f ((k + 1) >>> (2 * Nat.log2 w))) ((k + 1) % w) ((k + 1) / w % w)

/-- A partial graph from its edges. If `H` is `0`, there is no bound for the level. -/
def mk (w n e D B L H : ℕ) : St := ⟨n, edE w 400 e, D, B, L, if H = 0 then 2 ^ (8 * n) - 1 else H⟩

end Med

namespace Med
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {w mind : ℕ} {c4 : Bool}
  {c : V → Bool} {l : V → ℕ} {s : St} {φ : ℕ → V}

theorem goFin_eq (s : St) (x : ℕ) (k : St → Bool) : goFin s x k = k (s.fin x) := by rw [goFin, frc_eq]; rfl

theorem goJoin_sound (h : Sits w G c l s φ) (env : Env G mind c4) {x y : ℕ} (hx : x < s.n) (hy : y < s.n)
    (ha : G.Adj (φ x) (φ y)) {k : St → Bool} (hk : goJoin w s x y k = true) :
    ∃ s', k s' = true ∧ Sits w G c l s' φ ∧ s'.n = s.n ∧ s'.E.testBit (w * x + y) = true ∧
      ∀ j < s.n, s.E.testBit (w * x + j) = true → s'.E.testBit (w * x + j) = true := by
  rw [goJoin, frc_eq] at hk
  change (if Nat.ble 4 (bits 5 (row w (s.join w x y) y)).length then goFin (s.join w x y) y k
    else k (s.join w x y)) = true at hk
  have h' := h.join hx hy ha
  have xw := lt_of_lt_of_le hx h.nw
  have yw := lt_of_lt_of_le hy h.nw
  have e1 : (s.join w x y).E.testBit (w * x + y) = true := (joinE_testBit xw yw yw).2 (.inr (.inl ⟨rfl, rfl⟩))
  have e2 : ∀ j < s.n, s.E.testBit (w * x + j) = true → (s.join w x y).E.testBit (w * x + j) = true :=
    fun j hj hb => (joinE_testBit xw yw (lt_of_lt_of_le hj h.nw)).2 (.inl hb)
  split at hk
  · next h4 =>
    rw [goFin_eq] at hk
    exact ⟨_, hk, h'.fin (h'.full env hy (Nat.le_of_ble_eq_true h4)), rfl, e1, e2⟩
  · exact ⟨_, hk, h', rfl, e1, e2⟩

theorem dg_lt (m i : ℕ) : dg m i < 256 := Nat.mod_lt _ (by norm_num)

theorem goNew_sound (h : Sits w G c l s φ) (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    (hl : ∀ u v, G.Adj u v → l u ≤ l v + 1) (hl' : ∀ v, l v ≤ 255) {x : ℕ} (hx : x < s.n) {v : V}
    (ha : G.Adj (φ x) v) (hv : ∀ j < s.n, φ j ≠ v) {k : St → Bool} (hk : goNew w s x k = true) :
    ∃ s' φ', k s' = true ∧ Sits w G c l s' φ' ∧ s'.n = s.n + 1 ∧ φ' s.n = v ∧ (∀ j < s.n, φ' j = φ j) ∧
      s'.E.testBit (w * x + s.n) = true ∧ ∀ j < s.n, s.E.testBit (w * x + j) = true → s'.E.testBit (w * x + j) = true := by
  rw [goNew, Bool.and_eq_true, frc_eq, frc_eq, frc_eq, frc_eq, frc_eq] at hk
  obtain ⟨h1, h2⟩ := hk
  change k (s.new w x (dg s.L x - 1) (min (dg s.H x + 1) 255)) = true at h2
  have a1 := h.lo x hx
  have a2 := h.hi x hx
  have a3 := hl _ _ ha
  have a4 := hl _ _ ha.symm
  have a5 := hl' v
  have a6 := dg_lt s.L x
  have hr := h1
  simp only [St.room, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hr
  have nw := hr.1.1.1.1.1
  have xw := lt_of_lt_of_le hx h.nw
  refine ⟨_, _, h2, h.new hc h1 hx ha hv (by omega) (by omega) (by omega) (by omega), rfl, Function.update_self _ _ _,
    fun j hj => Function.update_of_ne (by omega) _ _, (joinE_testBit xw nw nw).2 (.inr (.inl ⟨rfl, rfl⟩)),
    fun j hj hb => (joinE_testBit xw nw (lt_of_lt_of_le hj h.nw)).2 (.inl hb)⟩

theorem excl_sound (h : Sits w G c l s φ) (env : Env G mind c4) (hl : ∀ u v, G.Adj u v → l u ≤ l v + 1) {x y : ℕ}
    (hx : x < s.n) (hy : y < s.n) (hk : excl w c4 s x y = true) (ha : G.Adj (φ x) (φ y)) :
    s.E.testBit (w * x + y) = true := by
  rw [excl, Bool.or_eq_true] at hk
  rcases hk with h4 | h4
  · exfalso
    rw [far, Bool.or_eq_true, Nat.blt_eq, Nat.blt_eq] at h4
    have a1 := h.lo x hx
    have a2 := h.hi x hx
    have a3 := h.lo y hy
    have a4 := h.hi y hy
    have a5 := hl _ _ ha
    have a6 := hl _ _ ha.symm
    omega
  · rw [List.any_eq_true] at h4
    obtain ⟨k, hk, h5⟩ := h4
    rw [Nat.ble_eq] at h5
    obtain ⟨k1, k2, k3⟩ := h.mem_bits hx hk
    by_contra hne
    have hky : k ≠ y := fun e => hne (e ▸ k2)
    have xw := lt_of_lt_of_le hx h.nw
    obtain ⟨c1, c2⟩ := h.card_sub k1 (m := row w s k &&& row w s y) fun j hj => by
      rw [Nat.testBit_and, Bool.and_eq_true] at hj; exact hj.1
    obtain ⟨-, c3⟩ := h.card_sub hy (m := row w s k &&& row w s y) fun j hj => by
      rw [Nat.testBit_and, Bool.and_eq_true] at hj; exact hj.2
    have c4' : φ x ∉ (bits 5 (row w s k &&& row w s y)).toFinset.image φ := by
      intro hm
      simp only [Finset.mem_image, List.mem_toFinset] at hm
      obtain ⟨j, hj, e⟩ := hm
      have hj' := Med.mem_bits hj
      rw [Nat.testBit_and, Bool.and_eq_true, row_testBit, row_testBit, Bool.and_eq_true, Bool.and_eq_true,
        decide_eq_true_iff] at hj'
      obtain ⟨j1, -, j3⟩ := h.adj y hy j hj'.1.1 hj'.2.2
      rw [h.inj j j1 x hx e] at j3
      exact hne j3
    have c5 : insert (φ x) ((bits 5 (row w s k &&& row w s y)).toFinset.image φ) ⊆
        G.neighborFinset (φ k) ∩ G.neighborFinset (φ y) := by
      refine Finset.insert_subset ?_ (Finset.subset_inter c2 c3)
      rw [Finset.mem_inter, G.mem_neighborFinset, G.mem_neighborFinset]
      exact ⟨k3.symm, ha.symm⟩
    have c6 := Finset.card_le_card c5
    rw [Finset.card_insert_of_notMem c4', c1] at c6
    have hφ : φ k ≠ φ y := fun e => hky (h.inj _ k1 _ hy e)
    have c7 := env.two hφ
    split at h5
    · next hc4 => have := env.noc hc4 _ _ hφ; omega
    · omega

theorem cover_sound (h : Sits w G c l s φ) (env : Env G mind c4) (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    (hl : ∀ u v, G.Adj u v → l u ≤ l v + 1) {x : ℕ} (hx : x < s.n) {C : List ℕ} (hk : cover w c4 s x C = true)
    {y : ℕ} (hy : y < s.n) (ha : G.Adj (φ x) (φ y)) : s.E.testBit (w * x + y) = true ∨ y ∈ C := by
  rw [cover, frc_eq, frc_eq, Bool.and_eq_true, Nat.blt_eq] at hk
  obtain ⟨h1, h2⟩ := hk
  set r := ((row w s x ||| s.D ||| (if tb s.B x then s.B else (2 ^ s.n - 1) ^^^ s.B) ||| msk C) &&& (2 ^ s.n - 1)) ^^^
    (2 ^ s.n - 1) with hr
  by_cases h0 : r.testBit y = true
  · exact .inl (excl_sound h env hl hx hy (List.all_eq_true.1 h2 y (bits_complete h1 h0)) ha)
  have h3 : (row w s x ||| s.D ||| (if tb s.B x then s.B else (2 ^ s.n - 1) ^^^ s.B) ||| msk C).testBit y = true := by
    rw [hr, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hy, Bool.and_true] at h0
    revert h0
    cases (row w s x ||| s.D ||| (if tb s.B x then s.B else (2 ^ s.n - 1) ^^^ s.B) ||| msk C).testBit y <;> simp
  simp only [Nat.testBit_or, Bool.or_eq_true] at h3
  rw [h.row_bit hy, msk_testBit] at h3
  rcases h3 with ((h3 | h3) | h3) | h3
  · exact .inl h3
  · obtain ⟨j, hj, hb, e⟩ := h.done y hy h3 _ ha.symm
    rw [h.inj _ hj _ hx e] at hb
    exact .inl (h.adj y hy x (lt_of_lt_of_le hx h.nw) hb).2.2
  · exfalso
    apply hc _ _ ha
    rw [h.side x hx, h.side y hy, ← tb_eq]
    split at h3
    · next hb => rw [hb, h3]
    · next hb =>
      simp only [Bool.not_eq_true] at hb
      rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true hy] at h3
      rw [hb]; simpa using h3
  · exact .inr h3

theorem frc_true {x : ℕ} {f : ℕ → Bool} (h : frc x f = true) : f x = true := by rwa [frc_eq] at h

theorem placeAll_sound {r : St} {fl : Bool} {m : ℕ} : ∀ {k u : ℕ}, placeAll w r s fl m k u = true →
    (∀ i < k, placeOK w r s fl m i = true) ∧ (∀ i < k, u.testBit (pm w m i) = false) ∧
      ∀ i < k, ∀ j < k, pm w m i = pm w m j → i = j := by
  intro k
  induction k with
  | zero => intro u _; exact ⟨by simp, by simp, by simp⟩
  | succ k ih =>
    intro u h
    rw [placeAll, Bool.and_eq_true, Bool.and_eq_true, frc_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨a1, a2, a3⟩ := ih h3
    rw [tb_eq, Bool.not_eq_true'] at h2
    have b : ∀ i < k, u.testBit (pm w m i) = false ∧ pm w m k ≠ pm w m i := by
      intro i hi
      have := a2 i hi
      rw [Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_false_iff, decide_eq_false_iff_not] at this
      exact this
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi j hj e => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact a1 i hi
      · exact h1
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact (b i hi).1
      · exact h2
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl <;> rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact a3 i hi j hj e
      · exact absurd e.symm (b i hi).2
      · exact absurd e (b j hj).2
      · rfl

theorem refOK_sound (h : Sits w G c l s φ) {r : St} {fl : Bool} {m : ℕ} (hk : refOK w r s fl m = true) :
    Sits w G (fun v => c v ^^ fl) l r (fun i => φ (pm w m i)) := by
  rw [refOK, Bool.and_eq_true, Nat.ble_eq, frc_eq] at hk
  obtain ⟨hw, h1⟩ := hk
  obtain ⟨h1, -, h2⟩ := placeAll_sound h1
  have key : ∀ i < r.n, pm w m i < s.n ∧ (∀ j < w, r.E.testBit (w * i + j) = true →
      j < r.n ∧ s.E.testBit (w * pm w m i + pm w m j) = true ∧ r.E.testBit (w * j + i) = true) ∧
      (r.D.testBit i = true → s.D.testBit (pm w m i) = true ∧
        ∀ k < s.n, s.E.testBit (w * pm w m i + k) = true → ∃ j < r.n, r.E.testBit (w * i + j) = true ∧ pm w m j = k) ∧
      r.B.testBit i = (s.B.testBit (pm w m i) ^^ fl) ∧ dg r.L i ≤ dg s.L (pm w m i) ∧ dg s.H (pm w m i) ≤ dg r.H i := by
    intro i hi
    have h3 := frc_true (frc_true (frc_true (frc_true (h1 i hi))))
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.ble_eq, List.all_eq_true, beq_iff_eq, tb_eq] at h3
    obtain ⟨⟨⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩, b7⟩, b8⟩ := h3
    have iw := lt_of_lt_of_le hi hw
    have mem : ∀ j < w, r.E.testBit (w * i + j) = true → j ∈ bits 5 (row w r i) := fun j hj hb =>
      bits_complete b2 (by rw [row_testBit, decide_eq_true hj, hb]; rfl)
    have back : ∀ j < w, r.E.testBit (w * i + j) = true → j < r.n ∧ r.E.testBit (w * j + i) = true := by
      intro j hj hb
      obtain ⟨c1, c2⟩ := b3 j (mem j hj hb)
      rw [row_testBit, Bool.and_eq_true] at c2
      exact ⟨c1, c2.2⟩
    refine ⟨b1, fun j hj hb => ⟨(back j hj hb).1, ?_, (back j hj hb).2⟩, fun hd => ?_, b6, b7, b8⟩
    · have c1 : (msk ((bits 5 (row w r i)).map (pm w m))).testBit (pm w m j) = true :=
        (msk_testBit _ _).2 (List.mem_map_of_mem (mem j hj hb))
      rw [← b4, Nat.testBit_and, Bool.and_eq_true, row_testBit, Bool.and_eq_true] at c1
      exact c1.2.2
    · rw [if_pos hd, Bool.and_eq_true, Nat.beq_eq] at b5
      refine ⟨b5.1, fun k hk hb => ?_⟩
      have c1 : (row w s (pm w m i)).testBit k = true := by rw [h.row_bit hk]; exact hb
      rw [← b5.2, msk_testBit, List.mem_map] at c1
      obtain ⟨j, hj, e⟩ := c1
      have := Med.mem_bits hj
      rw [row_testBit, Bool.and_eq_true] at this
      exact ⟨j, (b3 j hj).1, this.2, e⟩
  refine ⟨hw, fun i hi j hj e => h2 i hi j hj (h.inj _ (key i hi).1 _ (key j hj).1 e), ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj hb
    obtain ⟨c1, c2, c3⟩ := (key i hi).2.1 j hj hb
    exact ⟨c1, (h.adj _ (key i hi).1 _ (lt_of_lt_of_le (key j c1).1 h.nw) c2).2.1, c3⟩
  · intro i hi hd v hv
    obtain ⟨c1, c2⟩ := (key i hi).2.2.1 hd
    obtain ⟨k, hk, hb, e⟩ := h.done _ (key i hi).1 c1 v hv
    obtain ⟨j, hj, hb', rfl⟩ := c2 k hk hb
    exact ⟨j, hj, hb', e⟩
  · intro i hi
    change (c (φ (pm w m i)) ^^ fl) = _
    rw [h.side _ (key i hi).1, (key i hi).2.2.2.1]
  · intro i hi; exact (key i hi).2.2.2.2.1.trans (h.lo _ (key i hi).1)
  · intro i hi; exact (h.hi _ (key i hi).1).trans (key i hi).2.2.2.2.2

/-- Every vertex is in the partial graph. -/
theorem closed_sound (h : Sits w G c l s φ) (env : Env G mind c4)
    (h1 : 2 ^ s.n - 1 &&& s.D = 2 ^ s.n - 1) (h2 : s.n ≤ 100) (h3 : 0 < s.n) : False := by
  have hd : ∀ i < s.n, s.D.testBit i = true := by
    intro i hi
    have := congrArg (fun m => m.testBit i) h1
    simpa [Nat.testBit_and, Nat.testBit_two_pow_sub_one, hi] using this
  have hall : ∀ v, ∃ j < s.n, φ j = v := by
    intro v
    obtain ⟨p⟩ := env.conn.preconnected (φ 0) v
    have : ∀ a b, G.Walk a b → (∃ j < s.n, φ j = a) → ∃ j < s.n, φ j = b := by
      intro a b p
      induction p with
      | nil => exact id
      | cons hab _ ih =>
        rintro ⟨j, hj, rfl⟩
        obtain ⟨k, hk, -, e⟩ := h.done j hj (hd j hj) _ hab
        exact ih ⟨k, hk, e⟩
    exact this _ _ p ⟨0, h3, rfl⟩
  have hcard : Fintype.card V ≤ s.n := by
    have : (Finset.univ : Finset V) ⊆ (Finset.range s.n).image φ := fun v _ => by
      obtain ⟨j, hj, e⟩ := hall v
      exact Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, e⟩
    calc Fintype.card V = #(Finset.univ : Finset V) := rfl
      _ ≤ #((Finset.range s.n).image φ) := Finset.card_le_card this
      _ ≤ s.n := Finset.card_image_le.trans (Finset.card_range _).le
  have := env.big
  omega

/-- What the second argument of `run` means. -/
def Ctx (G : SimpleGraph V) (w : ℕ) (s : St) (φ : ℕ → V) : Option (ℕ × List ℕ) → Prop
  | none => True
  | some (x, C) => x < s.n ∧ (∀ y ∈ C, y < s.n) ∧ ∀ v, G.Adj (φ x) v →
      (∃ j < s.n, s.E.testBit (w * x + j) = true ∧ φ j = v) ∨ (∃ y ∈ C, φ y = v) ∨ ∀ j < s.n, φ j ≠ v

def AllDead (w mind : ℕ) (c4 : Bool) : List St → Prop
  | [] => True
  | r :: t => Dead w mind c4 r ∧ AllDead w mind c4 t

theorem AllDead.at {R : List St} (h : AllDead w mind c4 R) {k : ℕ} {r : St} (hr : refAt R k = some r) : Dead w mind c4 r := by
  induction R generalizing k with
  | nil => simp [refAt] at hr
  | cons a t ih =>
    cases k with
    | zero => simp only [refAt, Option.some.injEq] at hr; exact hr ▸ h.1
    | succ k => exact ih h.2 hr

theorem goOn_sound (h : Sits w G c l s φ) (env : Env G mind c4) {x : ℕ} {C : List ℕ} {k k' : St → Bool}
    (hk : goOn w x k k' s = true) (ho : Ctx G w s φ (some (x, C))) (h1 : ∀ s', k s' = true → Sits w G c l s' φ → False)
    (h2 : k' s = true → False) : False := by
  rw [goOn] at hk
  split at hk
  · next h4 =>
    rw [goFin_eq] at hk
    rw [pc_eq] at h4
    exact h1 _ hk (h.fin (h.full env ho.1 (Nat.le_of_ble_eq_true h4)))
  · exact h2 hk

theorem Ctx.join {s' : St} {x y : ℕ} {C : List ℕ} (ho : Ctx G w s φ (some (x, y :: C))) (h3 : s'.n = s.n)
    (h4 : s'.E.testBit (w * x + y) = true)
    (h5 : ∀ j < s.n, s.E.testBit (w * x + j) = true → s'.E.testBit (w * x + j) = true) : Ctx G w s' φ (some (x, C)) := by
  have hy := ho.2.1 y List.mem_cons_self
  refine ⟨by rw [h3]; exact ho.1, fun z hz => by rw [h3]; exact ho.2.1 z (List.mem_cons_of_mem _ hz), fun v hv => ?_⟩
  rw [h3]
  rcases ho.2.2 v hv with ⟨j, hj, hb, e⟩ | ⟨z, hz, e⟩ | h6
  · exact .inl ⟨j, hj, h5 j hj hb, e⟩
  · rcases List.mem_cons.1 hz with rfl | hz
    · exact .inl ⟨z, hy, h4, e⟩
    · exact .inr (.inl ⟨z, hz, e⟩)
  · exact .inr (.inr h6)

theorem Ctx.skip {x y : ℕ} {C : List ℕ} (ho : Ctx G w s φ (some (x, y :: C))) (ha : ¬ G.Adj (φ x) (φ y)) :
    Ctx G w s φ (some (x, C)) := by
  refine ⟨ho.1, fun z hz => ho.2.1 z (List.mem_cons_of_mem _ hz), fun v hv => ?_⟩
  rcases ho.2.2 v hv with h6 | ⟨z, hz, e⟩ | h6
  · exact .inl h6
  · rcases List.mem_cons.1 hz with rfl | hz
    · rw [e] at ha; exact absurd hv ha
    · exact .inr (.inl ⟨z, hz, e⟩)
  · exact .inr (.inr h6)

theorem exOK_sound (h : Sits w G c l s φ) (env : Env G mind c4) {x : ℕ} {Z : List ℕ} : ∀ {C : List ℕ},
    exOK w c4 s x C Z = true → Ctx G w s φ (some (x, C)) → Ctx G w s φ (some (x, C.drop Z.length)) := by
  induction Z with
  | nil => intro C _ ho; simpa using ho
  | cons z Z ih =>
    intro C hk ho
    cases C with
    | nil => simp [exOK] at hk
    | cons y C =>
      rw [exOK, Bool.and_eq_true] at hk
      rw [List.length_cons, List.drop_succ_cons]
      refine ih hk.2 (ho.skip fun ha => ?_)
      obtain ⟨s', h1, h2, h3, h4, h5⟩ := goJoin_sound h env ho.1 (ho.2.1 y List.mem_cons_self) ha hk.1
      exact goOn_sound h2 env h1 (ho.join h3 h4 h5) (fun s'' h6 h7 => leaf_sound h7 env h6) fun h6 => leaf_sound h2 env h6

theorem run_sound (env : Env G mind c4) (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    (hl : ∀ u v, G.Adj u v → l u ≤ l v + 1) (hl' : ∀ v, l v ≤ 255) {R : List St} (hR : AllDead w mind c4 R) (t : T) :
    ∀ (o : Option (ℕ × List ℕ)) (s : St) (φ : ℕ → V), run w mind c4 R t o s = true → Sits w G c l s φ → Ctx G w s φ o → False := by
  -- the step to a new neighbour
  have stepNew : ∀ (t : T), (∀ (o : Option (ℕ × List ℕ)) (s : St) (φ : ℕ → V), run w mind c4 R t o s = true →
      Sits w G c l s φ → Ctx G w s φ o → False) → ∀ (s : St) (φ : ℕ → V) (x : ℕ) (v : V), Sits w G c l s φ →
      Ctx G w s φ (some (x, [])) → G.Adj (φ x) v → (∀ j < s.n, φ j ≠ v) →
      goNew w s x (goOn w x (run w mind c4 R t none) (run w mind c4 R t (some (x, [])))) = true → False := by
    intro t ih s φ x v h ho ha hv hk
    obtain ⟨s', φ', h1, h2, h3, h4, h5, h6, h7⟩ := goNew_sound h hc hl hl' ho.1 ha hv hk
    have ho' : Ctx G w s' φ' (some (x, [])) := by
     refine ⟨by rw [h3]; exact Nat.lt_succ_of_lt ho.1, by simp, fun u hu => ?_⟩
     rw [h5 x ho.1] at hu
     by_cases e : u = v
     · exact .inl ⟨s.n, by omega, h6, by rw [h4, e]⟩
     rcases ho.2.2 u hu with ⟨j, hj, hb, e'⟩ | ⟨y, hy, -⟩ | h8
     · exact .inl ⟨j, by omega, h7 j hj hb, by rw [h5 j hj, e']⟩
     · simp at hy
     · refine .inr (.inr fun j hj => ?_)
       rw [h3] at hj
       rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
       · rw [h5 j hj]; exact h8 j hj
       · rw [h4]; exact Ne.symm e
    exact goOn_sound h2 env h1 ho' (fun s'' h8 h9 => ih _ _ _ h8 h9 trivial) fun h8 => ih _ _ _ h8 h2 ho'
  induction t with
  | l z => intro o s φ hk h _; exact leaf_sound h env hk
  | e =>
    intro o s φ hk h _
    simp only [run, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at hk
    exact closed_sound h env hk.1.1.2 hk.1.2 hk.2
  | r k fl m =>
    intro o s φ hk h _
    rw [run] at hk
    split at hk
    · simp at hk
    · next r hr =>
      refine hR.at hr V G _ l _ env (fun u v ha => ?_) hl hl' (refOK_sound h hk)
      have := hc u v ha
      cases fl <;> simpa using this
  | n x C Z t ih =>
    intro o s φ hk h _
    rw [run, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq] at hk
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h5⟩, h4⟩ := hk
    refine ih _ _ _ h4 h (exOK_sound h env h5 ⟨h1, fun y hy => by have := List.all_eq_true.1 h2 y hy; rwa [Nat.blt_eq] at this, fun v hv => ?_⟩)
    by_cases hj : ∃ j < s.n, φ j = v
    · obtain ⟨j, hj, rfl⟩ := hj
      rcases cover_sound h env hc hl h1 h3 hj hv with h5 | h5
      · exact .inl ⟨j, hj, h5, rfl⟩
      · exact .inr (.inl ⟨j, h5, rfl⟩)
    · push Not at hj; exact .inr (.inr hj)
  | b t u iht ihu =>
    intro o s φ hk h ho
    rcases o with _ | ⟨x, _ | ⟨y, C⟩⟩
    · simp [run] at hk
    · rw [run, Bool.and_eq_true, goFin_eq] at hk
      by_cases hj : ∃ v, G.Adj (φ x) v ∧ ∀ j < s.n, φ j ≠ v
      · obtain ⟨v, ha, hv⟩ := hj
        exact stepNew u ihu s φ x v h ho ha hv hk.2
      · push Not at hj
        refine iht _ _ _ hk.1 (h.fin fun v hv => ?_) trivial
        rcases ho.2.2 v hv with h5 | ⟨y, hy, -⟩ | h5
        · exact h5
        · simp at hy
        · obtain ⟨j, hj, e⟩ := hj v hv; exact absurd e (h5 j hj)
    · simp only [run, Bool.and_eq_true] at hk
      have hy := ho.2.1 y List.mem_cons_self
      by_cases ha : G.Adj (φ x) (φ y)
      · obtain ⟨s', h1, h2, h3, h4, h5⟩ := goJoin_sound h env ho.1 hy ha hk.2
        have ho' := ho.join h3 h4 h5
        exact goOn_sound h2 env h1 ho' (fun s'' h8 h9 => ihu _ _ _ h8 h9 trivial) fun h8 => ihu _ _ _ h8 h2 ho'
      · exact iht _ _ _ hk.1 h (ho.skip ha)
  | w t ih =>
    intro o s φ hk h ho
    rcases o with _ | ⟨x, _ | ⟨y, C⟩⟩
    · simp [run] at hk
    · rw [run, Bool.and_eq_true, Nat.blt_eq] at hk
      have : ∃ v, G.Adj (φ x) v ∧ ∀ j < s.n, φ j ≠ v := by
        by_contra hcon
        push Not at hcon
        have hc := h.card_image ho.1 5 (fun _ => true)
        simp only [List.filter_true] at hc
        have hsub : G.neighborFinset (φ x) ⊆ (bits 5 (row w s x)).toFinset.image φ := by
          intro v hv
          have hv' := (G.mem_neighborFinset _ _).1 hv
          rcases ho.2.2 v hv' with ⟨j, hj, hb, e⟩ | ⟨y, hy, -⟩ | h6
          · simp only [Finset.mem_image, List.mem_toFinset]
            exact ⟨j, bits_complete (h.bits_len env ho.1) (by rw [h.row_bit hj]; exact hb), e⟩
          · simp at hy
          · obtain ⟨j, hj, e⟩ := hcon v hv'; exact absurd e (h6 j hj)
        have h7 := Finset.card_le_card hsub
        have h8 := env.low (φ x)
        have h9 := hk.1
        rw [pc_eq] at h9
        omega
      obtain ⟨v, ha, hv⟩ := this
      exact stepNew t ih s φ x v h ho ha hv hk.2
    · simp [run] at hk

theorem dead_of_run {R : List St} {t : T} (hR : AllDead w mind c4 R) (h : run w mind c4 R t none s = true) :
    Dead w mind c4 s := fun _ _ _ _ _ _ _ _ env hc hl hl' hs => run_sound env hc hl hl' hR t none s _ h hs trivial

/-- `mk` with the edges computed first. -/
theorem dead_of_mk {R : List St} {t : T} {n e D B L H : ℕ} (hR : AllDead w mind c4 R)
    (h : (frc (edE w 400 e) fun E => run w mind c4 R t none ⟨n, E, D, B, L, if H = 0 then 2 ^ (8 * n) - 1 else H⟩) = true) : Dead w mind c4 (mk w n e D B L H) :=
  dead_of_run hR (frc_true h)

end Med

namespace Med
open Finset Matrix

/-! ### The median eigenvalue bounds all eigenvalues of a bipartite graph -/

theorem card_filter_eq {N : ℕ} {e : Fin N → ℝ} (hs : univ.val.map e = univ.val.map fun i => -e i) (p : ℝ → Prop)
    [DecidablePred p] : #{k | p (e k)} = #{k | p (-e k)} := by
  have h1 := congrArg (Multiset.countP p) hs
  rwa [Multiset.countP_map, Multiset.countP_map] at h1

theorem median_le {N : ℕ} {e : Fin N → ℝ} (ha : Antitone e) (hs : univ.val.map e = univ.val.map fun i => -e i)
    (q : Fin N) (hq : (q : ℕ) + 1 = (N + 1) / 2) (k : Fin N) : |e q| ≤ |e k| := by
  rcases lt_trichotomy (e q) 0 with h | h | h
  · exfalso
    have h1 : N - q ≤ #{k | e k ≤ e q} := by
      rw [← Fin.card_Ici]
      exact Finset.card_le_card fun k hk => by
        simp only [Finset.mem_Ici] at hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ha hk
    have h2 := card_filter_eq hs (fun x => x ≤ e q)
    have h3 : Disjoint (univ.filter fun k => e k ≤ e q) (univ.filter fun k => -e k ≤ e q) := by
      rw [Finset.disjoint_filter]; intro i _ a b; linarith
    have h4 := Finset.card_le_univ ((univ.filter fun k => e k ≤ e q) ∪ (univ.filter fun k => -e k ≤ e q))
    rw [Finset.card_union_of_disjoint h3, Fintype.card_fin] at h4
    have := q.2
    omega
  · rw [h, abs_zero]; exact abs_nonneg _
  · have h1 : (q : ℕ) + 1 ≤ #{k | e q ≤ e k} := by
      rw [← Fin.card_Iic]
      exact Finset.card_le_card fun k hk => by
        simp only [Finset.mem_Iic] at hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ha hk
    have h2 := card_filter_eq hs (fun x => e q ≤ x)
    have h3 : Disjoint (univ.filter fun k => e q ≤ e k) (univ.filter fun k => e q ≤ -e k) := by
      rw [Finset.disjoint_filter]; intro i _ a b; linarith
    have h4 : (univ.filter fun k => e q ≤ e k) ∪ (univ.filter fun k => e q ≤ -e k) = univ := by
      rw [← Finset.card_eq_iff_eq_univ]
      apply le_antisymm (Finset.card_le_univ _)
      rw [Finset.card_union_of_disjoint h3, Fintype.card_fin]
      omega
    have h5 : k ∈ (univ.filter fun k => e q ≤ e k) ∪ (univ.filter fun k => e q ≤ -e k) := by
      rw [h4]; exact Finset.mem_univ _
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h5
    rw [abs_of_pos h]
    rcases h5 with h5 | h5
    · exact h5.trans (le_abs_self _)
    · exact h5.trans (neg_le_abs _)

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

theorem charpoly_neg_adj (hb : G.IsBipartite) : (-(G.adjMatrix ℝ)).charpoly = (G.adjMatrix ℝ).charpoly := by
  obtain ⟨C⟩ := hb
  let D : Matrix (Fin n) (Fin n) ℝ := diagonal fun v => if C v = 0 then 1 else -1
  have hD : D * D = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext v; split_ifs <;> norm_num
  have h1 : -(G.adjMatrix ℝ) = D * (G.adjMatrix ℝ * D) := by
    ext u v
    rw [diagonal_mul, mul_diagonal, Matrix.neg_apply, SimpleGraph.adjMatrix_apply]
    split_ifs with h a b b
    · exact absurd (a.trans b.symm) (C.valid h)
    · norm_num
    · norm_num
    · exfalso; have := C.valid h; omega
    all_goals norm_num
  rw [h1, charpoly_mul_comm, Matrix.mul_assoc, hD, Matrix.mul_one]

theorem roots_neg (hA : (G.adjMatrix ℝ).IsHermitian) (hb : G.IsBipartite) :
    univ.val.map hA.eigenvalues₀ = univ.val.map fun i => -hA.eigenvalues₀ i := by
  have h0 : univ.val.map hA.eigenvalues₀ = univ.val.map hA.eigenvalues := by
    have h1 := hA.roots_charpoly_eq_eigenvalues₀
    rw [hA.roots_charpoly_eq_eigenvalues] at h1
    simpa using h1.symm
  have h2 : (-(G.adjMatrix ℝ)).charpoly = ∏ i, (Polynomial.X - Polynomial.C (-hA.eigenvalues i)) := by
    have h3 : -(G.adjMatrix ℝ) = (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        (diagonal (fun i => -hA.eigenvalues i) * star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) := by
      have h4 := hA.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at h4
      have h5 : diagonal (fun i => -hA.eigenvalues i) = -diagonal ((RCLike.ofReal : ℝ → ℝ) ∘ hA.eigenvalues) := by
        rw [← diagonal_neg]; rfl
      rw [h5, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, ← h4]
    rw [h3, charpoly_mul_comm, Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.mul_one, charpoly_diagonal]
  have h6 : (-(G.adjMatrix ℝ)).charpoly.roots = univ.val.map fun i => -hA.eigenvalues i := by
    rw [h2]
    have := Polynomial.roots_multiset_prod_X_sub_C (univ.val.map fun i => -hA.eigenvalues i)
    rw [Multiset.map_map] at this
    exact this
  rw [charpoly_neg_adj G hb, hA.roots_charpoly_eq_eigenvalues] at h6
  have h7 : univ.val.map (fun i => -hA.eigenvalues₀ i) = (univ.val.map hA.eigenvalues₀).map fun x => -x := by
    rw [Multiset.map_map]; rfl
  rw [h7, h0, Multiset.map_map]
  simpa using h6

theorem quad_real (hb : G.IsBipartite) (hA : (G.adjMatrix ℝ).IsHermitian) (hn : 0 < n)
    (hq : (n + 1) / 2 - 1 < Fintype.card (Fin n)) (f : Fin n → ℝ) :
    |hA.eigenvalues₀ ⟨(n + 1) / 2 - 1, hq⟩| ^ 2 * ∑ v, f v ^ 2 ≤ ∑ v, (∑ u, if G.Adj u v then f u else 0) ^ 2 := by
  have hev : ∀ i, |hA.eigenvalues₀ ⟨(n + 1) / 2 - 1, hq⟩| ^ 2 ≤ hA.eigenvalues i ^ 2 := by
    intro i
    rw [sq_abs]
    apply sq_le_sq.2
    exact median_le hA.eigenvalues₀_antitone (roots_neg G hA hb) ⟨_, hq⟩ (by
      change (n + 1) / 2 - 1 + 1 = (Fintype.card (Fin n) + 1) / 2
      rw [Fintype.card_fin]; omega) _
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 f
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (G.adjMatrix ℝ *ᵥ f)
  have h1 : ∑ v, f v ^ 2 = ∑ i, inner ℝ (hA.eigenvectorBasis i) x ^ 2 := by
    have := hA.eigenvectorBasis.sum_sq_norm_inner_right x
    rw [EuclideanSpace.real_norm_sq_eq] at this
    simp only [Real.norm_eq_abs, sq_abs] at this
    exact this.symm
  have h2 : ∑ v, (∑ u, if G.Adj u v then f u else 0) ^ 2 = ∑ i, inner ℝ (hA.eigenvectorBasis i) y ^ 2 := by
    have := hA.eigenvectorBasis.sum_sq_norm_inner_right y
    rw [EuclideanSpace.real_norm_sq_eq] at this
    simp only [Real.norm_eq_abs, sq_abs] at this
    rw [this]
    refine Finset.sum_congr rfl fun v _ => ?_
    congr 1
    change _ = (G.adjMatrix ℝ *ᵥ f) v
    rw [SimpleGraph.adjMatrix_mulVec_apply, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext u; simp [SimpleGraph.adj_comm]
  have h3 : ∀ i, inner ℝ (hA.eigenvectorBasis i) y = hA.eigenvalues i * inner ℝ (hA.eigenvectorBasis i) x := by
    intro i
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, x, y]
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, SimpleGraph.transpose_adjMatrix, hA.mulVec_eigenvectorBasis,
      smul_dotProduct, smul_eq_mul, dotProduct_comm]
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [h3, mul_pow]
  exact mul_le_mul_of_nonneg_right (hev i) (sq_nonneg _)

end Med

namespace Med
open Finset

section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {w mind : ℕ} {c4 : Bool}
  {c : V → Bool} {l : V → ℕ}

/-! ### Distances -/

theorem card_ball (hG : G.Connected) (h4 : ∀ v, #(G.neighborFinset v) ≤ 4) (a : V) (k : ℕ) :
    #{v | G.dist a v ≤ k} ≤ 5 ^ k := by
  induction k with
  | zero =>
    have : (univ.filter fun v => G.dist a v ≤ 0) ⊆ {a} := fun v hv => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.le_zero] at hv
      rw [Finset.mem_singleton]; exact ((hG.dist_eq_zero_iff).1 hv).symm
    simpa using Finset.card_le_card this
  | succ k ih =>
    have hsub : (univ.filter fun v => G.dist a v ≤ k + 1) ⊆
        (univ.filter fun v => G.dist a v ≤ k) ∪ (univ.filter fun v => G.dist a v ≤ k).biUnion fun v => G.neighborFinset v := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rw [Finset.mem_union, Finset.mem_biUnion]
      by_cases hk : G.dist a v ≤ k
      · left; simpa using hk
      · right
        obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist v a
        rw [SimpleGraph.dist_comm] at hp
        cases p with
        | nil => rw [SimpleGraph.dist_self] at hk; omega
        | cons hab q =>
          rename_i b
          refine ⟨b, ?_, (G.mem_neighborFinset _ _).2 hab.symm⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have := SimpleGraph.dist_le q
          rw [SimpleGraph.Walk.length_cons] at hp
          rw [SimpleGraph.dist_comm]
          omega
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ 5 ^ k + 5 ^ k * 4 := by
        refine Nat.add_le_add ih (Finset.card_biUnion_le.trans ?_)
        calc _ ≤ ∑ v ∈ univ.filter fun v => G.dist a v ≤ k, 4 := Finset.sum_le_sum fun v _ => h4 v
          _ ≤ 5 ^ k * 4 := by rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ ih
      _ = 5 ^ (k + 1) := by ring

/-- A shortest path. -/
theorem exists_chain (hG : G.Connected) (a : V) : ∀ (k : ℕ) (v : V), G.dist a v = k →
    ∃ p : ℕ → V, p k = v ∧ (∀ i ≤ k, G.dist a (p i) = i) ∧ ∀ i < k, G.Adj (p i) (p (i + 1)) := by
  intro k
  induction k with
  | zero => intro v hv; exact ⟨fun _ => v, rfl, fun i hi => by rw [Nat.le_zero.1 hi]; exact hv, by simp⟩
  | succ k ih =>
    intro v hv
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist v a
    rw [SimpleGraph.dist_comm, hv] at hp
    cases p with
    | nil => simp at hp
    | cons hab q =>
      rename_i b
      rw [SimpleGraph.Walk.length_cons, Nat.add_right_cancel_iff] at hp
      have h1 : G.dist a b ≤ k := by rw [SimpleGraph.dist_comm, ← hp]; exact SimpleGraph.dist_le q
      have h2 : G.dist a v ≤ G.dist a b + 1 := by
        have := hG.dist_triangle (u := a) (v := b) (w := v)
        rwa [SimpleGraph.dist_eq_one_iff_adj.2 hab.symm] at this
      obtain ⟨p, e1, e2, e3⟩ := ih b (by omega)
      refine ⟨fun i => if i ≤ k then p i else v, by simp, fun i hi => ?_, fun i hi => ?_⟩
      · by_cases h : i ≤ k
        · simp only [h, if_true]; exact e2 i h
        · simp only [h, if_false]; rw [hv]; omega
      · by_cases h : i + 1 ≤ k
        · simp only [h, if_true, (by omega : i ≤ k)]; exact e3 i (by omega)
        · obtain rfl : i = k := by omega
          simp only [le_refl, if_true, h, if_false, e1]; exact hab.symm

/-! ### The starting positions -/

def s0 (lev : ℕ) : St := ⟨1, 0, 0, 0, lev, lev⟩
def s1 : St := ⟨1, 0, 0, 0, 0, 255⟩

theorem sits_one {L H : ℕ} (a : V) (hw : 1 ≤ w) (hc : c a = false) (h1 : dg L 0 ≤ l a) (h2 : l a ≤ dg H 0) :
    Sits w G c l ⟨1, 0, 0, 0, L, H⟩ (fun _ => a) := by
  refine ⟨hw, fun i hi j hj _ => ?_, fun i _ j _ hb => ?_, fun i _ hb => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · change i < 1 at hi; change j < 1 at hj; omega
  · change (0 : ℕ).testBit _ = true at hb; simp at hb
  · change (0 : ℕ).testBit _ = true at hb; simp at hb
  · change _ = (0 : ℕ).testBit _; simpa using hc
  · change i < 1 at hi; obtain rfl : i = 0 := by omega
    exact h1
  · change i < 1 at hi; obtain rfl : i = 0 := by omega
    exact h2

/-- A vertex with three neighbours. -/
def rootA : St := (((s1.new 32 0 0 255).new 32 0 0 255).new 32 0 0 255).fin 0

theorem no_three (hA : Dead 32 3 false rootA) (env : Env G 3 false) (C : V → Fin 2)
    (hC : ∀ u v, G.Adj u v → C u ≠ C v) (a : V) : #(G.neighborFinset a) ≠ 3 := by
  intro h3
  obtain ⟨x, y, z, xy, xz, yz, e⟩ := Finset.card_eq_three.1 h3
  have hx : G.Adj a x := (G.mem_neighborFinset _ _).1 (by rw [e]; simp)
  have hy : G.Adj a y := (G.mem_neighborFinset _ _).1 (by rw [e]; simp)
  have hz : G.Adj a z := (G.mem_neighborFinset _ _).1 (by rw [e]; simp)
  have hc : ∀ u v, G.Adj u v → decide (C u ≠ C a) ≠ decide (C v ≠ C a) := by
    intro u v h
    have := hC u v h
    rw [Ne, decide_eq_decide]
    omega
  have t1 := (sits_one (G := G) (w := 32) (L := 0) (H := 255) (c := fun u => decide (C u ≠ C a)) (l := fun _ => 0) a
    (by norm_num) (by simp) (by simp [dg]) (by simp)).new hc (x := 0) (lo := 0) (hi := 255) (by decide +kernel)
    (Nat.lt_succ_self 0) (v := x) hx
    (fun j _ => hx.ne) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t2 := t1.new hc (x := 0) (lo := 0) (hi := 255) (by decide +kernel) (by decide +kernel) (v := y) (by simpa using hy)
    (by
      intro j hj
      change j < 2 at hj
      interval_cases j
      · simpa using hy.ne
      · simpa [St.new] using xy) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t3 := t2.new hc (x := 0) (lo := 0) (hi := 255) (by decide +kernel) (by decide +kernel) (v := z) (by simpa [St.new] using hz)
    (by
      intro j hj
      change j < 3 at hj
      interval_cases j
      · simpa [St.new] using hz.ne
      · simpa [St.new] using xz
      · simpa [St.new] using yz) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine hA V G _ _ _ env hc (fun _ _ _ => by norm_num) (fun _ => by norm_num) (t3.fin (x := 0) fun v hv => ?_)
  have hv' : v ∈ G.neighborFinset a := (G.mem_neighborFinset _ _).2 (by simpa [St.new] using hv)
  rw [e] at hv'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
  rcases hv' with rfl | rfl | rfl
  · exact ⟨1, by decide +kernel, by decide +kernel, by simp [St.new]⟩
  · exact ⟨2, by decide +kernel, by decide +kernel, by simp [St.new]⟩
  · exact ⟨3, by decide +kernel, by decide +kernel, by simp [St.new]⟩

/-- A cycle of length four. -/
def rootB : St := (((s1.new 64 0 0 255).new 64 1 0 255).new 64 2 0 255).join 64 3 0

theorem no_c4 (hB : Dead 64 4 false rootB) (env : Env G 4 false) (C : V → Fin 2)
    (hC : ∀ u v, G.Adj u v → C u ≠ C v) (a b : V) (hab : a ≠ b) : #(G.neighborFinset a ∩ G.neighborFinset b) ≤ 1 := by
  by_contra h
  obtain ⟨x, hx, y, hy, xy⟩ := Finset.one_lt_card.1 (not_le.1 h)
  simp only [Finset.mem_inter, G.mem_neighborFinset] at hx hy
  have hc : ∀ u v, G.Adj u v → decide (C u ≠ C a) ≠ decide (C v ≠ C a) := by
    intro u v h
    have := hC u v h
    rw [Ne, decide_eq_decide]
    omega
  have t1 := (sits_one (G := G) (w := 64) (L := 0) (H := 255) (c := fun u => decide (C u ≠ C a)) (l := fun _ => 0) a
    (by norm_num) (by simp) (by simp [dg]) (by simp)).new hc (x := 0) (lo := 0) (hi := 255) (by decide +kernel)
    (Nat.lt_succ_self 0) (v := x) hx.1
    (fun j _ => hx.1.ne) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t2 := t1.new hc (x := 1) (lo := 0) (hi := 255) (by decide +kernel) (by decide +kernel) (v := b) (by simpa using hx.2.symm)
    (by
      intro j hj
      change j < 2 at hj
      interval_cases j
      · simpa using hab
      · simpa [St.new] using hx.2.ne') (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t3 := t2.new hc (x := 2) (lo := 0) (hi := 255) (by decide +kernel) (by decide +kernel) (v := y) (by simpa [St.new] using hy.2)
    (by
      intro j hj
      change j < 3 at hj
      interval_cases j
      · simpa [St.new] using hy.1.ne
      · simpa [St.new] using xy
      · simpa [St.new] using hy.2.ne) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact hB V G _ _ _ env hc (fun _ _ _ => by norm_num) (fun _ => by norm_num)
    (t3.join (x := 3) (y := 0) (by decide +kernel) (by decide +kernel) (by simpa [St.new] using hy.1.symm))

/-- A path of `k + 1` vertices with levels `20, 21, ...`. -/
def pathS : ℕ → St
  | 0 => s0 20
  | k + 1 => (pathS k).new 128 k (21 + k) (21 + k)

theorem pathS_n (k : ℕ) : (pathS k).n = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pathS, St.new, ih]

theorem no_path (hP : Dead 128 4 true (pathS 10)) (env : Env G 4 true) (C : V → Fin 2)
    (hC : ∀ u v, G.Adj u v → C u ≠ C v) (a v : V) (hv : G.dist a v = 30) : False := by
  obtain ⟨p, -, h2, h3⟩ := exists_chain env.conn a 30 v hv
  have hc : ∀ u v, G.Adj u v → decide (C u ≠ C (p 20)) ≠ decide (C v ≠ C (p 20)) := by
    intro u v h
    have := hC u v h
    rw [Ne, decide_eq_decide]
    omega
  have key : ∀ k ≤ 10, ∃ φ : ℕ → V, Sits 128 G (fun u => decide (C u ≠ C (p 20))) (fun u => min (G.dist a u) 255) (pathS k) φ ∧
      ∀ i ≤ k, φ i = p (20 + i) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨fun _ => p 20, sits_one _ (by norm_num) (by simp) ?_ ?_, fun i hi => by rw [Nat.le_zero.1 hi]⟩
      · rw [h2 20 (by norm_num)]; decide
      · rw [h2 20 (by norm_num)]; decide
    | succ k ih =>
      obtain ⟨φ, t, e⟩ := ih (by omega)
      have hd : G.dist a (p (20 + k + 1)) = 20 + k + 1 := h2 _ (by omega)
      refine ⟨_, t.new hc (x := k) (lo := 21 + k) (hi := 21 + k) ?_ (by rw [pathS_n]; omega) (v := p (20 + k + 1))
        (by rw [e k le_rfl]; exact h3 _ (by omega)) ?_ (by rw [hd]; omega) (by rw [hd]; omega) (by omega) (by omega), ?_⟩
      · have hk' : k < 10 := by omega
        interval_cases k <;> decide +kernel
      · intro j hj h
        rw [pathS_n] at hj
        rw [e j (by omega)] at h
        have := h2 (20 + j) (by omega)
        rw [h, hd] at this; omega
      · intro i hi
        rw [pathS_n]
        by_cases h : i = k + 1
        · subst h; rw [Function.update_self]; rfl
        · rw [Function.update_of_ne h]; exact e i (by omega)
  obtain ⟨φ, t, -⟩ := key 10 le_rfl
  refine hP V G _ _ φ env hc (fun u v h => ?_) (fun _ => min_le_right _ _) t
  have h1 := env.conn.dist_triangle (u := a) (v := v) (w := u)
  rw [SimpleGraph.dist_eq_one_iff_adj.2 h.symm] at h1
  change min _ _ ≤ min _ _ + 1
  omega

/-- No large graph. -/
theorem no_graph (hA : Dead 32 3 false rootA) (hB : Dead 64 4 false rootB) (hP : Dead 128 4 true (pathS 10))
    (env : Env G 3 false) (hb : G.IsBipartite) (hbig : 5 ^ 30 < Fintype.card V) : False := by
  obtain ⟨C⟩ := hb
  have hC : ∀ u v, G.Adj u v → C u ≠ C v := fun u v h => C.valid h
  have e1 : Env G 4 false := { env with low := fun v => by have := env.low v; have := no_three hA env C hC v; omega }
  have e2 : Env G 4 true := { e1 with noc := fun _ => no_c4 hB e1 C hC }
  obtain ⟨a⟩ := env.conn.nonempty
  have hex : ∃ v, 30 ≤ G.dist a v := by
    by_contra h
    push Not at h
    have h1 := card_ball env.conn env.high a 30
    rw [Finset.filter_true_of_mem fun v _ => (h v).le, Finset.card_univ] at h1
    omega
  obtain ⟨v, hv⟩ := hex
  obtain ⟨p, -, h2, -⟩ := exists_chain env.conn a _ v rfl
  exact no_path hP e2 C hC a (p 30) (h2 30 hv)
end

end Med

namespace Med
open Finset OMA.S_bipartite_degree_four_median_eigenvalues_near_sqrt_two

/-! ### The disproof -/

theorem env_of_median {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.Connected) (hb : G.IsBipartite)
    (h4 : ∀ v, #(G.neighborFinset v) ≤ 4) (hbig : 100 < n) (hA : (G.adjMatrix ℝ).IsHermitian)
    (hq : (n + 1) / 2 - 1 < Fintype.card (Fin n))
    (hm : √2 - 1 / 1000000 < |hA.eigenvalues₀ ⟨(n + 1) / 2 - 1, hq⟩|) :
    Env G 3 false := by
  have quad : ∀ f : Fin n → ℤ, ∑ v, f v ^ 2 ≤ 100000 →
      2 * ∑ v, f v ^ 2 ≤ ∑ v, (∑ u, if G.Adj u v then f u else 0) ^ 2 := by
    intro f hf
    have h1 := quad_real G hb hA (by omega) hq fun v => (f v : ℝ)
    set lam := |hA.eigenvalues₀ ⟨(n + 1) / 2 - 1, hq⟩|
    have e1 : ∑ v, (f v : ℝ) ^ 2 = ((∑ v, f v ^ 2 : ℤ) : ℝ) := by push_cast; rfl
    have e2 : ∑ v, (∑ u, if G.Adj u v then (f u : ℝ) else 0) ^ 2 =
        ((∑ v, (∑ u, if G.Adj u v then f u else 0) ^ 2 : ℤ) : ℝ) := by push_cast; rfl
    rw [e1, e2] at h1
    have h0 : 0 ≤ ∑ v, f v ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
    set S := ∑ v, f v ^ 2
    set W := ∑ v, (∑ u, if G.Adj u v then f u else 0) ^ 2
    have s2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have s3 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
    have s4 : √2 ≤ 3 / 2 := by nlinarith [Real.sqrt_nonneg 2]
    have h2 : 2 - 1 / 200000 ≤ lam ^ 2 := by nlinarith
    have h3 : (S : ℝ) ≤ 100000 := by exact_mod_cast hf
    have h4 : (0 : ℝ) ≤ S := by exact_mod_cast h0
    have h5 : (2 : ℝ) * S - 1 < W := by nlinarith
    have h6 : 2 * S - 1 < W := by exact_mod_cast h5
    omega
  have hdeg : ∀ (v : Fin n) (g : Fin n → ℤ), (∑ w, if G.Adj v w then g w else 0) = ∑ w ∈ G.neighborFinset v, g w :=
    fun v g => sum_adj_mul v g
  have low : ∀ v, 3 ≤ #(G.neighborFinset v) := by
    intro v
    by_contra hlt
    push Not at hlt
    -- some neighbour of `v` has another neighbour
    have hex : ∃ a u, G.Adj v a ∧ G.Adj a u ∧ u ≠ v := by
      by_contra hcon
      push Not at hcon
      have hall : ∀ u, u ∈ insert v (G.neighborFinset v) := by
        intro u
        obtain ⟨p⟩ := hG.preconnected v u
        have : ∀ a b, G.Walk a b → a ∈ insert v (G.neighborFinset v) → b ∈ insert v (G.neighborFinset v) := by
          intro a b p
          induction p with
          | nil => exact id
          | cons hab _ ih =>
            intro ha
            apply ih
            rw [Finset.mem_insert, G.mem_neighborFinset] at ha ⊢
            rcases ha with rfl | ha
            · exact .inr hab
            · exact .inl (hcon _ _ ha hab)
        exact this _ _ p (Finset.mem_insert_self _ _)
      have h1 : #(Finset.univ : Finset (Fin n)) ≤ #(insert v (G.neighborFinset v)) :=
        Finset.card_le_card fun u _ => hall u
      have h2 := Finset.card_insert_le v (G.neighborFinset v)
      rw [Finset.card_univ, Fintype.card_fin] at h1
      omega
    obtain ⟨a, u, hva, hau, huv⟩ := hex
    let f : Fin n → ℤ := fun x => (if v = x then 2 else 0) - (if u = x then 1 else 0)
    have hf : ∑ x, f x ^ 2 = 5 := by
      have : ∀ x, f x ^ 2 = (if v = x then 4 else 0) + (if u = x then 1 else 0) := by
        intro x
        simp only [f]
        split_ifs with h1 h2
        · exact absurd (h2.trans h1.symm) huv
        all_goals norm_num
      simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      norm_num
    have h1 := quad f (by rw [hf]; norm_num)
    have h2 : ∀ w, (∑ x, if G.Adj x w then f x else 0) ^ 2 =
        (if G.Adj v w then (4 : ℤ) else 0) + (if G.Adj u w then (1 - if G.Adj v w then 4 else 0 : ℤ) else 0) := by
      intro w
      have : ∀ x, (if G.Adj x w then f x else 0) =
          (if v = x then (if G.Adj x w then 2 else 0) else 0) - (if u = x then (if G.Adj x w then 1 else 0) else 0) := by
        intro x; simp only [f]; split_ifs <;> norm_num
      simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      split_ifs <;> norm_num
    rw [hf] at h1
    simp only [h2, Finset.sum_add_distrib] at h1
    rw [hdeg, hdeg, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const] at h1
    have h3 : (4 : ℤ) ≤ ∑ w ∈ G.neighborFinset u, if G.Adj v w then (4 : ℤ) else 0 := by
      have h5 := Finset.single_le_sum (f := fun w => if G.Adj v w then (4 : ℤ) else 0) (s := G.neighborFinset u)
        (fun w _ => by split_ifs <;> norm_num) ((G.mem_neighborFinset u a).2 hau.symm)
      simpa [hva] using h5
    have h5 := h4 u
    simp only [nsmul_eq_mul, mul_one] at h1
    have h6 : (#(G.neighborFinset v) : ℤ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 hlt
    have h7 : (#(G.neighborFinset u) : ℤ) ≤ 4 := by exact_mod_cast h5
    linarith
  exact ⟨low, h4, hG, by rwa [Fintype.card_fin], quad, by simp⟩

theorem not_main (hA : Dead 32 3 false rootA) (hB' : Dead 64 4 false rootB) (hP : Dead 128 4 true (pathS 10)) :
    ¬ type_of% @OMA.S_bipartite_degree_four_median_eigenvalues_near_sqrt_two.main := by
  classical
  intro h
  -- all graphs with at most `5 ^ 30` vertices
  let F : (Σ m : Fin (5 ^ 30 + 1), SimpleGraph (Fin m)) → Σ n : ℕ, SimpleGraph (Fin n) := fun x => ⟨x.1, x.2⟩
  obtain ⟨n, G, hG, hB⟩ := h (1 / 1000000) (by norm_num) (Set.finite_range F).toFinset
  obtain ⟨h0, h1, h2, h3, h5⟩ := hG
  have hi : 5 ^ 30 < n := by
    by_contra hcon
    refine hB ⟨n, G⟩ ((Set.finite_range F).mem_toFinset.2 ⟨⟨⟨n, Nat.lt_succ_of_le (not_lt.1 hcon)⟩, G⟩, rfl⟩) ?_
    exact ⟨Equiv.refl _, ⟨⟨Equiv.refl _, Iff.rfl⟩⟩⟩
  rw [medianCondition, dif_pos h0] at h5
  have h4 : ∀ v, #(G.neighborFinset v) ≤ 4 := fun v => by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    convert h3 v
  have h100 : 100 < n := lt_trans (by norm_num) hi
  have hq : (n + 1) / 2 - 1 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have h6 : √2 - 1 / 1000000 < |(G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨(n + 1) / 2 - 1, hq⟩| := by
    convert h5.1
  exact no_graph hA hB' hP (env_of_median G h1 h2 h4 h100 _ hq h6) h2 (by rwa [Fintype.card_fin])

end Med

namespace Med
def aS0 := mk 32 24 0x2f4b528f836ac7b2ab829ea6a5698a1885228799e47799c649925414e5a920468d8358942304a12046010020 0x31bfff 0xe1c38e 0 0
def a0 : Dead 32 3 false aS0 :=
  dead_of_mk (R := []) (t := (.n 14 [17,18,19] [] (.b (.b (.b (.w 0xcc201910a) (.w 0xcc201910a)) (.b (.w 0xcc201910a) (.b 0xc8a21900a 0xc8a21900a))) (.b (.b (.w 0xcc201910a) (.b 0x8281923868e3090c 0x8281923868e3090c)) (.b (.b 0x8281933868e3090c 0x8281933868e3090c) (.n 18 [22,23] [0x10a0a48314,0x10a0a48314] (.w 0x3307102479038912))))))) trivial (by decide +kernel)

def aS1 := mk 32 24 0x2f4b528f836ac7b2ab829ea6a5698a1885228799e47799c649925414e5a920468d8358942304a12046010020 0x11bfff 0xe1c38e 0 0
def a1 : Dead 32 3 false aS1 :=
  dead_of_mk (R := [aS0]) (t := (.n 21 [17,18,19] [0xc8c636016,0xc94636216,0xc9c636216] (.b (.r 0 false 0xbdab49ca307b9ac5a928398a418820) 0xcc4236016))) ⟨a0, trivial⟩ (by decide +kernel)

def aS2 := mk 32 22 0x24f9ba0ea362d932aa9aa2a7a5e871da761e8699a4649505396448920478dc368d8258942304a12046010020 0x4f4ff 0x3f038e 0 0
def a2 : Dead 32 3 false aS2 :=
  dead_of_mk (R := []) (t := (.n 8 [11] [] (.b (.w 0x196207a230814) (.b 0x624210 0x196207a230814)))) trivial (by decide +kernel)

def aS3 := mk 32 21 0x24f9ba0ea362d9326a8a9e9525e871da761e8699a4649505396448920478dc368d8258942304a12046010020 0x4f4ff 0x1f038e 0 0
def a3 : Dead 32 3 false aS3 :=
  dead_of_mk (R := []) (t := (.n 8 [11] [] (.b (.w (.b 0x624210 0x1448820204)) (.b 0x624210 (.n 9 [11,21] [0x145842820a,0xca843c318] (.b 0x424310 (.n 11 [16,17,19,20] [] (.b (.b (.b (.b (.w (.b 0x858410500 0x10d1058810900)) (.b 0x858618208 0x858a18408)) (.b (.b 0x858618208 0x858a18408) 0x858618208)) (.b (.b (.b 0x858418308 0x858818508) 0x868a2c414) 0x42c314)) (.b (.b (.b (.b 0x858418308 0x858818508) (.n 16 [21,22] [0xca8630216,0x32c10e1c6042c214] (.b 0x880424310 0x32e10e1c6042c208))) 0x86882c514) 0x858418308))))))))) trivial (by decide +kernel)

def aS4 := mk 32 20 0x9be4e83a4d8b64c9ae0b9a9e9625a85a1c799a4649505396248112478dc368d8258942304a12046010020 0xdfa7f 0xf038e 0 0
def a4 : Dead 32 3 false aS4 :=
  dead_of_mk (R := []) (t := (.n 8 [] [] (.b (.n 10 [7,17] [] (.b (.b (.w (.b 0x850410500 0x1058a28308)) (.b 0x850414308 0x850814508)) (.b (.b 0x850614208 0x850a14408) (.n 17 [] [] (.b (.n 7 [] [] (.b .e 0xca203911a)) 0xca222d014))))) 0x32838f086842c20a))) trivial (by decide +kernel)

def aS5 := mk 32 20 0x8be4e8ba0d8b24b82e6a829a9625c85216799a4649925414e58920478dc368d8258942304a12046010020 0x37e7f 0xf038e 0 0
def a5 : Dead 32 3 false aS5 :=
  dead_of_mk (R := [aS4]) (t := (.n 8 [] [] (.b (.r 0 false 0x8c0e86296d73d32990c510c20) 0x32810e1c6042820a))) ⟨a4, trivial⟩ (by decide +kernel)

def aS6 := mk 32 20 0x8ba4d8362c92deb9aa0a6a589621c759d4789a0679925414e599244891c368d8258942304a12046010020 0x27cff 0xf838e 0 0
def a6 : Dead 32 3 false aS6 :=
  dead_of_mk (R := []) (t := (.n 9 [] [] (.b 0x424310 0x848620306))) trivial (by decide +kernel)

def aS7 := mk 32 22 0x9be0fa3a2eab64d9b22c6a5895a5c879ea6a1a6649505396448920478dc368d8258942304a12046010020 0xf27f 0x3f038e 0 0
def a7 : Dead 32 3 false aS7 :=
  dead_of_mk (R := []) (t := (.n 17 [10] [0x888824504] (.b 0x7221090c3840c202 0x32c10e0860410700))) trivial (by decide +kernel)

def aS8 := mk 32 24 0x2f3b4ab2a4a2e9b60d8b26b6a589721c789a0679925414e599244891c368d8258942304a12046010020 0xe727f 0xf838e 0 0
def a8 : Dead 32 3 false aS8 :=
  dead_of_mk (R := []) (t := (.n 16 [10,23,11,20,21,22] [0xc52019108,0xcb8434318] (.b (.b (.b (.b (.w 0xcc2019108) (.b 0x18d1860628308 0x18d1860628308)) (.b (.b 0x18d1860628308 0x18d1860628308) 0x18d1860628308)) (.b (.b (.b 0x18d1860628308 0x18d1860628308) 0x18d1860628308) 0x18d1860628308)) (.b (.b (.b (.b 0x18d1860628308 0x18d1860628308) 0x18d1860628308) 0x18d1860628308) 0x18d1860628308)))) trivial (by decide +kernel)

def aS9 := mk 32 22 0x26f83e8e8baad9366c8b1a9625c879ea6a1a6649505396448920478dc368d8258942304a12046010020 0xf07f 0x3f038e 0 0
def a9 : Dead 32 3 false aS9 :=
  dead_of_mk (R := [aS7]) (t := (.n 9 [10,11] [] (.b (.b (.b (.n 17 [10,11] [0x2221901c4840c202,0x2221901c4840c202] (.b 0x848bc2430e 0x32c10e0860410700)) 0x32c10d0860414700) (.r 0 false 0x2b49ca307b9ac5a928398a418820)) (.r 0 false 0x2b49ca307b9ac52d28398a418820)))) ⟨a7, trivial⟩ (by decide +kernel)

def aS10 := mk 32 19 0x93a0e7b60c8adeb929ea72569521a761e0679925414e591224391c368d8258942304a12046010020 0x1fcff 0x7838e 0 0
def a10 : Dead 32 3 false aS10 :=
  dead_of_mk (R := []) (t := (.n 9 [] [] (.b 0x8484024310 0x32610e1c6042c20a))) trivial (by decide +kernel)

def aS11 := mk 32 25 0x93f0ebbacdab64c7a5e871da761e8699a4649505396448920478dc368d8258942304a12046010020 0x4f0ff 0x1ff038e 0 0
set_option maxHeartbeats 4000000 in
def a11 : Dead 32 3 false aS11 :=
  dead_of_mk (R := []) (t := (.n 10 [8,9,16,17,19,20,21,22,23,24] [] (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w (.b 0x850414500 0x10a0828410700))) (.w (.b 0x850414500 0x10a0828410700))) (.b (.w (.b 0x850414500 0x10a0828410700)) (.b 0x850414500 0x10a0828410700))) (.b (.b (.w (.b 0x850414500 0x10a0828410700)) (.b 0x850414500 0x10a0828410700)) (.b (.b 0x850414500 0x10a0828410700) 0x10a0828410700))) (.b (.b (.b (.w (.b 0x850414500 0x10a0828410700)) (.b 0x850414500 0x10a0828410700)) (.b (.b 0x850414500 0x10a0828410700) 0x10a0828410700)) (.b (.b (.b 0x850414500 0x10a0828410700) 0x10a0828410700) 0x10a0828410700))) (.b (.b (.b (.b (.w (.b 0x850618208 0x850a18408)) (.b 0x850618208 0x850a18408)) (.b (.b 0x850618208 0x850a18408) 0x850a18408)) (.b (.b (.b 0x850618208 0x850a18408) 0x850a18408) 0x850a18408)) (.b (.b (.b (.b 0x850618208 0x850a18408) 0x850a18408) 0x850a18408) 0x850a18408))) (.b (.b (.b (.b (.b (.w (.b 0x850618208 0x850a18408)) (.b 0x850618208 0x850a18408)) (.b (.b 0x850618208 0x850a18408) 0x850a18408)) (.b (.b (.b 0x850618208 0x850a18408) 0x850a18408) 0x850a18408)) (.b (.b (.b (.b 0x850618208 0x850a18408) 0x850a18408) 0x850a18408) 0x850a18408)) (.b (.b (.b (.b (.b 0x42830c 0x850618208) 0x850618208) 0x850618208) 0x850618208) 0x850618208))) (.b (.b (.b (.b (.b (.b (.w (.b 0x850418308 0x850818508)) (.b 0x850418308 0x850818508)) (.b (.b 0x850418308 0x850818508) 0x850818508)) (.b (.b (.b 0x850418308 0x850818508) 0x850818508) 0x850818508)) (.b (.b (.b (.b 0x850418308 0x850818508) 0x850818508) 0x850818508) 0x850818508)) (.b (.b (.b (.b (.b 0x850414500 0x10d1050814900) 0x10d1050814900) 0x10d1050814900) 0x10e1050814900) 0x10e1050814900)) (.b (.b (.b (.b (.b (.b 0x850414500 0x10d1050814900) 0x10d1050814900) 0x10d1050814900) 0x10e1050814900) 0x10e1050814900) 0x850a18408))) (.b (.b (.b (.b (.b (.b (.b (.w (.b 0x850418308 0x850818508)) (.b 0x850418308 0x850818508)) (.b (.b 0x850418308 0x850818508) 0x850818508)) (.b (.b (.b 0x850418308 0x850818508) 0x850818508) 0x850818508)) (.b (.b (.b (.b 0x850418308 0x850818508) 0x850818508) 0x850818508) 0x850818508)) (.b (.b (.b (.b (.b 0x850414500 0x10d1050814900) 0x10d1050814900) 0x10d1050814900) 0x10e1050814900) 0x10e1050814900)) (.b (.b (.b (.b (.b (.b 0x850414500 0x10d1050814900) 0x10d1050814900) 0x10d1050814900) 0x10e1050814900) 0x10e1050814900) 0x850a18408)) (.b (.b (.b (.b (.b (.b (.b 0x428308 0x850418308) 0x850418308) 0x850418308) 0x850418308) 0x850418308) 0x850818508) 0x850818508))) (.b (.b (.b (.b (.b (.b (.b (.b (.w (.b 0x850410500 0x10d0850410500)) (.b 0x850410500 0x10d0850410500)) (.b (.b 0x850410500 0x10d0850410500) 0x10d0850410500)) (.b (.b (.b 0x850410500 0x10d1050810900) 0x10d1050810900) 0x10d1050810900)) (.b (.b (.b (.b 0x850410500 0x10d1050810900) 0x10d1050810900) 0x10d1050810900) 0x10e0850410500)) (.b (.b (.b (.b (.b 0x850618208 0x850a18408) 0x850a18408) 0x850a18408) 0x850a18408) 0x850a18408)) (.b (.b (.b (.b (.b (.b 0x850618208 0x850a18408) 0x850a18408) 0x850a18408) 0x850a18408) 0x850a18408) 0x850618208)) (.b (.b (.b (.b (.b (.b (.b 0x850418308 0x850818508) 0x850818508) 0x850818508) 0x850818508) 0x850818508) 0x10d0850410700) 0x10d0850410700)) (.b (.b (.b (.b (.b (.b (.b (.b 0x850418308 0x850818508) 0x850818508) 0x850818508) 0x850818508) 0x850818508) 0x10d0850410700) 0x10d0850410700) 0x850418308))) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w (.b 0x850410500 0x10d0850410500)) (.b 0x850410500 0x10d0850410500)) (.b (.b 0x850410500 0x10d0850410500) 0x10d0850410500)) (.b (.b (.b 0x850410500 0x10d1050810900) 0x10d1050810900) 0x10d1050810900)) (.b (.b (.b (.b 0x850410500 0x10d1050810900) 0x10d1050810900) 0x10d1050810900) 0x10e0850410500)) (.b (.b (.b (.b (.b 0x850618208 0x850a18408) 0x850a18408) 0x850a18408) 0x850a18408) 0x850a18408)) (.b (.b (.b (.b (.b (.b 0x850618208 0x850a18408) 0x850a18408) 0x850a18408) 0x850a18408) 0x850a18408) 0x850618208)) (.b (.b (.b (.b (.b (.b (.b 0x850418308 0x850818508) 0x850818508) 0x850818508) 0x850818508) 0x850818508) 0x10d0850410700) 0x10d0850410700)) (.b (.b (.b (.b (.b (.b (.b (.b 0x850418308 0x850818508) 0x850818508) 0x850818508) 0x850818508) 0x850818508) 0x10d0850410700) 0x10d0850410700) 0x850418308)) 0x424310)))) trivial (by decide +kernel)

def aS12 := mk 32 21 0x9be2f9ba8d9b28b8ae8a929e952568a1a6649505396448920478dc368d8258942304a12046010020 0x188c7f 0x1f038e 0 0
def a12 : Dead 32 3 false aS12 :=
  dead_of_mk (R := []) (t := (.n 14 [9,17,7,8,16,18] [0x43c31c,0x43c31c] (.b (.b (.b (.b (.w (.b 0x870428500 0x10e0850414700)) (.b 0x87042c314 0x87082c514)) (.b (.b 0x870428500 0x10e0850414700) 0x87082c514)) (.b (.b (.b 0x87062c214 0x870a2c414) (.n 18 [12,13] [0x870a30214,0x870a34214] (.b (.n 8 [12,13] [0x870a30216,0x870a34216] (.b 0x849402030e 0x32a10e0858e1820a)) 0x32a10e0850e18208))) 0x870a2c414)) (.b (.b (.b (.b 0x870428500 0x10e0850410700) 0x87082c514) 0x1078a38314) 0x870a2c414)))) trivial (by decide +kernel)

def aS13 := mk 32 21 0x9360d931eca2e2b9aa0a6a5695218789a0679925414e5a1264911c368d8258942304a12046010020 0x3c7f 0x1f838e 0 0
def a13 : Dead 32 3 false aS13 :=
  dead_of_mk (R := []) (t := (.n 16 [14] [0x440306] (.b (.n 9 [14] [0x424306] (.b 0x8483c2430e 0x32a10d0858414700)) 0x32a10d0850418700))) trivial (by decide +kernel)

def aS14 := mk 32 18 0x1ee8b60d8b20b7a9c9625a871d67819e649925414e5891e4391c368d8258942304a12046010020 0x3faff 0x3838e 0 0
def a14 : Dead 32 3 false aS14 :=
  dead_of_mk (R := []) (t := (.n 8 [10] [] (.b (.w 0xc9221900a) (.b (.n 10 [] [] (.b .e 0xc9203d112)) 0xc9221900a)))) trivial (by decide +kernel)

def aS15 := mk 32 18 0x1ee8b60d8b20b7a9c9625a871d67819e649925414e5891e4391c368d8258942304a12046010020 0x3f2ff 0x3838e 0 0
def a15 : Dead 32 3 false aS15 :=
  dead_of_mk (R := [aS14]) (t := (.n 11 [8] [0x858a14408] (.b (.r 0 false 0x2307b9ac5a928398a418820) 0xc94246020))) ⟨a14, trivial⟩ (by decide +kernel)

def aS16 := mk 32 22 0x28f836ac7b20a7a9a95a62862148a1e6791de671926495053960468d8358942304a12046010020 0x197ef 0x21c38e 0 0
def a16 : Dead 32 3 false aS16 :=
  dead_of_mk (R := [aS1]) (t := (.n 20 [14,21] [0xca201910a,0xca2031114] (.w (.b 0x1140c50614400 (.n 11 [14,22,23,21] [0xc5a01910a,0x82818b1c50e14e00,0x82818b1c50e14e00] (.b (.w 0x198147841c604) (.b (.n 4 [14,22,23,21] [0x4032214308,0x82838a1c28610e00,0x82838a1c28610e00] (.b (.w 0xcc4042104) (.b (.n 13 [14,21,22,23] [0x868a1840a,0x434308,0x22818d0c50614600,0x22818d0c50614600] (.b (.r 0 false 0xbdab49ca307b9ac5a928398a418820) 0xcc4042104)) 0xcc4042104))) 0x198147841c604))))))) ⟨a1, trivial⟩ (by decide +kernel)

def aS17 := mk 32 22 0x2b2a4a2e9b60d8b24b6a589721c789a0679925414e599244891c368d8258942304a12046010020 0x6727f 0xf838e 0 0
def a17 : Dead 32 3 false aS17 :=
  dead_of_mk (R := []) (t := (.n 19 [11,20,21,10] [0xc98448206,0xca0630208,0xca8630208] (.b (.w (.b 0x1098648506 0x1130c90a0c404)) (.b 0x1098648506 0x2262921c18408402)))) trivial (by decide +kernel)

def aS18 := mk 32 20 0x22e8b24b7ae6a82989621c759d4789a0679925414e599244891c368d8258942304a12046010020 0x25cff 0xf838e 0 0
def a18 : Dead 32 3 false aS18 :=
  dead_of_mk (R := [aS6]) (t := (.n 13 [8,9,15,16,18,19] [] (.b (.b (.b (.b (.b (.b (.w 0x1940c8861c606) (.w 0x1940c8861c606)) (.b (.w 0x1940c8861c606) (.b 0x434308 0x868418308))) (.b (.b (.w 0x1940c8861c606) (.b 0x434314 0x86842c314)) (.b (.b 0x868414500 0x1940c8861c606) 0x868818508))) (.b (.b (.b (.w 0x1940c8861c606) (.b 0x868414500 0x1940c8861c606)) (.b (.b 0x434316 0x86862c214) 0x868818508)) (.b (.b (.b 0x43430c 0x868618208) 0x868a18408) 0x868a18408))) (.b (.b (.b (.b (.w 0x1940c8861c606) (.b 0x868418308 0x868818508)) (.b (.b 0x868418308 0x868818508) 0x868418308)) (.b (.b (.b 0x868618208 0x868a18408) 0x86842c314) (.r 0 false 0x9ca307b9ac5a928398a418820))) (.b (.b (.b (.b 0x868618208 0x868a18408) (.r 0 false 0x94e2f839ac52d28398a418820)) 0x86862c214) 0x868618208))) (.b (.b (.b (.b (.b (.w 0x1940c8861c606) (.b 0x868418308 0x868818508)) (.b (.b 0x868418308 0x868818508) 0x868418308)) (.b (.b (.b 0x868618208 0x868a18408) 0x86842c314) (.r 0 false 0x9ca307b9ac5a909398a418820))) (.b (.b (.b (.b 0x868618208 0x868a18408) (.r 0 false 0x94e2f839ac52d09398a418820)) 0x86862c214) 0x868618208)) 0x424310)))) ⟨a6, trivial⟩ (by decide +kernel)

def aS19 := mk 32 22 0x24f8beaea3a6eab64d82d6a6a5897a1c881d4649906394c5791a45914380922408a12046010020 0x1e777 0xf8ce 0 0
def a19 : Dead 32 3 false aS19 :=
  dead_of_mk (R := [aS1]) (t := (.n 18 [11,12,3,7] [0x448308,0xc92025110] (.b (.b (.w (.b 0x448308 0x890610200)) (.b 0x890614200 0x890a14400)) (.b (.b 0x890414300 0x890814500) (.n 21 [3,7,11,12] [0x878a34406,0x878a3440e,0x878a34416,0xcaa025110] (.w (.b 0x1150c40610400 (.n 7 [17,19,20] [0x107863430e,0x21c18d0c38608602,0x21c18d0c38608602] (.b (.n 3 [17,19,20] [0xc8c02a10a,0xc9c02a10a,0xca402a10a] (.b (.r 0 false 0xbd975a4e276b0a4548cf7251008c40) 0xcc402a10a)) 0x19808a8c40510))))))))) ⟨a1, trivial⟩ (by decide +kernel)

def aS20 := mk 32 20 0x26f8be4e8ba0d8b20b92a0a7a5497226691925414e58920478dc368d8258942304a12046010020 0x3c47f 0xf038e 0 0
def a20 : Dead 32 3 false aS20 :=
  dead_of_mk (R := []) (t := (.n 9 [12,13] [0x878a30214,0x878a34214] (.b (.n 18 [12,13] [0x870a30214,0x870a34214] (.b 0x849402430e 0xca401a100)) 0x32810f0850414700))) trivial (by decide +kernel)

def aS21 := mk 32 20 0x24e83a4d8b64c9ae0b7a5896a16871e4649505396248112478dc368d8258942304a12046010020 0x47a3f 0xf038e 0 0
def a21 : Dead 32 3 false aS21 :=
  dead_of_mk (R := [aS4]) (t := (.n 16 [6,15,10] [0x870a18208,0x1478438208] (.b (.b (.n 15 [7,8,17,19] [0x147843820a,0x147843420a,0x1478434208] (.b (.w (.b 0x87842c500 0x1931880624306)) (.b (.n 19 [6,10] [] (.b (.b (.w 0xca403e100) (.b 0x847861a000 0x847861a000)) (.b (.b 0x847862a000 0x847862a000) (.n 6 [7,8,17] [0x830a14408,0x830a14408,0x830814508] (.b (.r 0 false 0x9ca307b9ac5a928398a418820) 0xca2049106))))) (.n 19 [6,10] [] (.b (.b (.w (.b 0x898624202 0x898a24402)) (.b 0x898624202 0x898a24402)) (.b (.b 0xca404e120 0x3281131c80424206) 0x3281131c80424206)))))) 0x32810e1c6042c208) (.n 7 [6,10,15] [0x870a1820a,0x87042c514,0x147843820a] (.w (.b 0x88061c304 0x108061c504)))))) ⟨a4, trivial⟩ (by decide +kernel)

def aS22 := mk 32 20 0x9462d735ec72e2a7a9895a6686a148799c649505396248112468d8358942304a12046010020 0x2ff7f 0x3c38e 0 0
def a22 : Dead 32 3 false aS22 :=
  dead_of_mk (R := [aS0]) (t := (.n 7 [19,18] [0xc9861820a] (.b (.w (.w (.b 0xc92215008 0xc92215008))) (.w (.b 0x1081438a08402 (.n 18 [16] [0xc90618208] (.w (.b 0x1120c50610400 (.r 0 false 0xbd9d2ad26f8c18d5a928390a618820))))))))) ⟨a0, trivial⟩ (by decide +kernel)

def aS23 := mk 32 20 0x93a2d8362c92e4a725899a1a85a206799264950539644891c368d8258942304a12046010020 0x6737f 0x7838e 0 0
def a23 : Dead 32 3 false aS23 :=
  dead_of_mk (R := []) (t := (.n 10 [7,15,16] [0x224391084061c202] (.b (.b (.w (.b 0x850414500 0x10d1050814900)) (.b 0x85061820a 0x850a1840a)) (.b (.b 0x85061820a 0x850a1840a) 0x85061820a)))) trivial (by decide +kernel)

def aS24 := mk 32 19 0x839ed8322b7ae4a7a969521a761e0679925414e591224391c368d8258942304a12046010020 0x1bcff 0x7838e 0 0
def a24 : Dead 32 3 false aS24 :=
  dead_of_mk (R := [aS10]) (t := (.n 14 [8,9,17,18] [] (.b (.b (.b (.b (.w 0x193188063c30e) (.b 0x870414308 0x870814508)) (.b (.b 0x870414308 0x870814508) 0x870414308)) (.b (.b (.b 0x870614208 0x870a14408) (.r 0 false 0x4a307b9ac5a928398a418820)) 0x87062c214)) (.b (.b (.b (.b 0x870614208 0x870a14408) 0x87042c314) (.r 0 false 0x46507b9ac52d09398a418820)) 0x870614208)))) ⟨a10, trivial⟩ (by decide +kernel)

def aS25 := mk 32 21 0xa422d7b64c8322b82e4a9a5895a5a8819e671925414e59122468d8358942304a12046010020 0x73a7f 0x7c38e 0 0
def a25 : Dead 32 3 false aS25 :=
  dead_of_mk (R := []) (t := (.n 8 [19,20,10] [0xc98414300,0x32810d0858418700] (.b (.w (.b 0x84060c204 0x840a0c404)) (.b 0x880820504 0x1080a24210)))) trivial (by decide +kernel)

def aS26 := mk 32 20 0x8be2e8362c82e6a829a96254899a4649925414e58920478dc368d8258942304a12046010020 0x3367f 0xf038e 0 0
def a26 : Dead 32 3 false aS26 :=
  dead_of_mk (R := [aS5]) (t := (.n 11 [8,19,7,18] [0x42c314,0x42c314] (.b (.b (.w (.b 0x42c314 0x1058a2820a)) (.b 0x85861820a 0x858a1840a)) (.b (.b 0x85841830a 0x85881850a) (.n 14 [7,8,18,19] [] (.b (.b (.b (.b (.w (.b 0x870428500 0x10e0850414700)) (.b 0x87061820a 0x870a1840a)) (.b (.b 0x87061820a 0x870a1840a) 0x87061820a)) (.b (.b (.b 0x87041830a 0x87081850a) 0x87042c314) (.r 0 false 0x9ca307b9ac5a928398a418820))) (.b (.b (.b (.b 0x87041830a 0x87081850a) (.r 0 false 0x94e307b9ac52d27418a418820)) 0x87062c214) 0x87041830a))))))) ⟨a5, trivial⟩ (by decide +kernel)

def aS27 := mk 32 20 0x93a6d8364c8324b8ae6a6a56962226819e64950539664911c368d8258942304a12046010020 0xc387f 0xf838e 0 0
def a27 : Dead 32 3 false aS27 :=
  dead_of_mk (R := []) (t := (.n 16 [10,14] [0x868430514,0x1470434218] (.b (.n 9 [10,14] [0x86842c514,0x1470434216] (.b 0x848402430e 0x32810d0858414700)) 0x32810d0860418700))) trivial (by decide +kernel)

def aS28 := mk 32 19 0x93a0e9362d9320b7a5896a16871e4649505396248112478dc368d8258942304a12046010020 0x47a3f 0x7038e 0 0
def a28 : Dead 32 3 false aS28 :=
  dead_of_mk (R := []) (t := (.n 6 [7,8,16,17] [0x870a1820a,0x868a1820a,0x870a18208,0x868a18208] (.w (.b 0x858418300 0x858418500)))) trivial (by decide +kernel)

def aS29 := mk 32 21 0x93e8d8b64c7a5e871da761e8699a4649505396448920478dc368d8258942304a12046010020 0x4b0ff 0x1f038e 0 0
def a29 : Dead 32 3 false aS29 :=
  dead_of_mk (R := [aS2, aS3]) (t := (.n 14 [8,9,17,20,16,19] [0x147043420a,0x147043420a,0x43831a,0x43831a] (.b (.b (.w (.b 0x43831a 0x1070a34208)) (.b 0x870618208 0x870a18408)) (.b (.b 0x870418308 0x870818508) (.n 10 [8,9,16,17,19,20] [] (.b (.b (.b (.b (.b (.b (.w (.w (.b 0x850414500 0x10a0828410700))) (.w (.b 0x850618208 0x850a18408))) (.b (.w (.b 0x850618208 0x850a18408)) (.b 0x42830c 0x850618208))) (.b (.b (.w (.b 0x850418308 0x850818508)) (.b 0x850414500 0x1068a2830a)) (.b (.b 0x850414500 (.r 0 false 0x2b49ca307b9ac5a928398a418820)) 0x850a18408))) (.b (.b (.b (.w (.b 0x850418308 0x850818508)) (.b 0x850414500 (.r 0 false 0x2b3a4a117b5cc5a928398a418820))) (.b (.b 0x850414500 0x10d1050814900) 0x850a18408)) (.b (.b (.b 0x428308 0x850418308) 0x850818508) 0x850818508))) (.b (.b (.b (.b (.w (.b 0x850410500 0x10d1050810900)) (.b 0x850618208 0x850a18408)) (.b (.b 0x850618208 0x850a18408) 0x850618208)) (.b (.b (.b 0x850418308 0x850818508) 0x870634214) (.r 1 false 0x149ca307b9ac5a928398a418820))) (.b (.b (.b (.b 0x850418308 0x850818508) (.r 1 false 0x13a4a117b5cc5a928398a418820)) 0x870634314) 0x850418308))) (.b (.b (.b (.b (.b (.w (.b 0x850410500 0x10d1050810900)) (.b 0x850618208 0x850a18408)) (.b (.b 0x850618208 0x850a18408) 0x850618208)) (.b (.b (.b 0x850418308 0x850818508) 0x870634214) (.r 1 false 0x149ca307b9ac5a909398a418820))) (.b (.b (.b (.b 0x850418308 0x850818508) (.r 1 false 0x13a4a117b5cc5a909398a418820)) 0x870634314) 0x850418308)) 0x424310))))))) ⟨a2, a3, trivial⟩ (by decide +kernel)

def aS30 := mk 32 22 0xab24c7b28b8ae6a829697214889a0679925414e5a1264911c368d8258942304a12046010020 0x1d7f 0x3f838e 0 0
def a30 : Dead 32 3 false aS30 :=
  dead_of_mk (R := []) (t := (.n 15 [13,14] [] (.b (.b (.w 0x1962061015100) (.b (.n 14 [7,9,16,17,18,19,20,21] [0x107063050a,0x107063050a,0x107042c514,0x1070a18208,0x1070a3030a,0x107042c514,0x847c02030e,0x1070a3030a] (.b 0x87042c500 0x10e0858410700)) 0x1962061015100)) (.b (.b 0x878420306 0x1962061015100) 0x43c306)))) trivial (by decide +kernel)

def aS31 := mk 32 21 0x9be6ea366ca2e2ba2a4a52568a1a6649505396448920478dc368d8258942304a12046010020 0x180c7f 0x1f038e 0 0
def a31 : Dead 32 3 false aS31 :=
  dead_of_mk (R := [aS12]) (t := (.n 15 [7,8,9,16,17,18] [] (.b (.b (.b (.b (.b (.b (.w (.b 0x878428500 0x10f0850414700)) (.b 0x87842c314 0x87882c514)) (.b (.b 0x87862c214 0x878a2c414) 0x1078414508)) (.b (.b (.b 0x878428500 0x10f0850414700) 0x87882c514) 0x878a2c414)) (.b (.b (.b (.b 0x87842c314 0x87882c514) 0x87842c314) (.r 0 false 0x149ca307b9ac5a928398a418820)) 0x87882c514)) (.b (.b (.b (.b (.b 0x87862c214 0x878a2c414) (.r 0 false 0x149c6507b9ac52d09398a418820)) 0x87862c214) 0x878a2c414) 0x1078a14208)) (.b (.b (.b (.b (.b (.b 0x878428500 0x10f0850410700) 0x87882c514) 0x878a2c414) (.n 7 [12,13] [0x1078a30214,0x1078a34214] (.w 0x195207902910c))) 0x87882c514) 0x878a2c414)))) ⟨a12, trivial⟩ (by decide +kernel)

def aS32 := mk 32 23 0xb3e6f83e8e8baad935a9722a6a1a6649505396448920478dc368d8258942304a12046010020 0xe07f 0x7f038e 0 0
def a32 : Dead 32 3 false aS32 :=
  dead_of_mk (R := []) (t := (.n 7 [10,11,12] [] (.b (.b (.b (.w 0x1972079015100) (.w 0x1972079015100)) (.b (.w 0x1972079015100) 0x143860c404)) (.b (.b (.w 0x1972079015100) 0x143860c404) 0x143860c404)))) trivial (by decide +kernel)

def aS33 := mk 32 22 0x9be0fa3a2eab64d7a5a9722a6a1a6649505396448920478dc368d8258942304a12046010020 0xe07f 0x3f038e 0 0
def a33 : Dead 32 3 false aS33 :=
  dead_of_mk (R := []) (t := (.n 9 [10,11,12] [0x404861d106,0x404861d106,0x404861d106] (.b 0x424306 0x1048a0c204))) trivial (by decide +kernel)

def aS34 := mk 32 20 0x22e8b26a82989621c759d4789a0679925414e599244891c368d8258942304a12046010020 0x254ff 0xf838e 0 0
def a34 : Dead 32 3 false aS34 :=
  dead_of_mk (R := [aS18]) (t := (.n 11 [8,9,16,19,15,18] [0x145842820a,0x145842820a,0x42c314,0x42c314] (.b (.b (.w (.b 0x42c314 0x1058a28208)) (.b 0x858418308 0x858818508)) (.b (.b 0x858618208 0x858a18408) (.r 0 false 0x9ca307b9ac5a928398a418820))))) ⟨a18, trivial⟩ (by decide +kernel)

def aS35 := mk 32 20 0x26f8be4e8ba0d8b20b829e97226691925414e58920478dc368d8258942304a12046010020 0x3c07f 0xf038e 0 0
def a35 : Dead 32 3 false aS35 :=
  dead_of_mk (R := [aS20]) (t := (.n 10 [7,8,9,18,19] [] (.b (.b (.b (.b (.b (.w (.b 0x850418300 0x850818500)) (.b 0x850414500 0x10e1050814900)) (.b (.b 0x850414500 0x10f1050814900) 0x42830c)) (.b (.b (.b 0x850418300 0x850818500) 0x878638314) (.r 0 false 0x9ca307b9ac5a928398a418820))) (.b (.b (.b (.b 0x850418300 0x850818500) (.r 0 false 0x94e3073dac5a909398a418820)) 0x878638214) 0x850818500)) (.b (.b (.b (.b (.b 0x850418300 0x850818500) 0x1078a38314) 0x1078a38214) 0x850818500) 0x850818500)))) ⟨a20, trivial⟩ (by decide +kernel)

def aS36 := mk 32 22 0x2ac931eca2e2b9aa0a5a54889a0679925414e5a1264911c368d8258942304a12046010020 0x1c7f 0x3f838e 0 0
def a36 : Dead 32 3 false aS36 :=
  dead_of_mk (R := [aS30]) (t := (.n 8 [13,14] [] (.b (.b (.w 0x1962061015100) (.b (.r 0 false 0x2b49ca307b9ac5a928398a418820) 0x1962061015100)) (.b (.b (.r 0 false 0x2b49ca307b5cc5a928398a418820) 0x1962061015100) 0x420306)))) ⟨a30, trivial⟩ (by decide +kernel)

def aS37 := mk 32 21 0x24c7b28b8ae6a829895a54889a0679925414e5a1264911c368d8258942304a12046010020 0x1c7f 0x1f838e 0 0
def a37 : Dead 32 3 false aS37 :=
  dead_of_mk (R := []) (t := (.n 9 [13,14] [0x404861d104,0x404861d104] (.b 0x424304 0x84840c304))) trivial (by decide +kernel)

def aS38 := mk 32 20 0x8ba6d8362c6a589721c789a0679925414e599244891c368d8258942304a12046010020 0x2727f 0xf838e 0 0
def a38 : Dead 32 3 false aS38 :=
  dead_of_mk (R := [aS8, aS17]) (t := (.n 18 [10,11] [] (.b (.b (.w (.w (.b 0x1934892245206 (.n 19 [20,21,22,10,11] [0xca0630208,0xca8630208,0xcb0630208] (.b (.b (.w (.b 0x1098648506 0x2130c90e0c404)) (.b 0x1098648506 (.r 0 false 0xbdab49ca307b9ac5a928398a418820))) (.b (.b 0x1098648506 (.r 0 false 0xbdab49ca307b9ac52d28398a418820)) 0x1098648504)))))) (.w (.b 0x1121018608302 (.r 1 false 0x2b49ca307b9ac5a928398a418820)))) (.b (.w (.b 0x1121018608302 (.r 1 false 0x2b49ca307b9ac52d28398a418820))) 0xc9060c204)))) ⟨a8, a17, trivial⟩ (by decide +kernel)

def aS39 := mk 32 18 0x7ba2d8362c725896a1c759e06799264950539624391c368d8258942304a12046010020 0x272ef 0x3838e 0 0
def a39 : Dead 32 3 false aS39 :=
  dead_of_mk (R := [aS15]) (t := (.n 4 [8,16,15] [0x414308,0x868814508] (.b (.b 0x414308 0x830a14408) (.n 15 [11,10] [0x43c30e] (.b (.b 0x878a0c204 0x1078408502) (.n 16 [10,11] [0x447062900c] (.b (.w 0xc9223900c) (.b (.r 0 false 0x2307b9ac5a928398a418820) 0xc9223900c)))))))) ⟨a15, trivial⟩ (by decide +kernel)

def aS40 := mk 32 22 0x93a6dab24c8328b92e2b9aa26819e64950539664911c368d8258942304a12046010020 0xc187f 0x3f838e 0 0
def a40 : Dead 32 3 false aS40 :=
  dead_of_mk (R := []) (t := (.n 13 [7,8,9,15,16,17,20,21] [] (.b (.b (.b (.b (.b (.b (.b (.b (.w (.b 0x86842c500 0x10d0858414500)) (.b 0x86842c500 0x10d0858414500)) (.b (.b 0x868414500 0x10d1058814900) 0x10d1058814900)) (.b (.b (.b 0x868414500 0x10d1058814900) 0x10d1058814900) 0x10d0860414500)) (.b (.b (.b (.b 0x86842c500 0x10d0858414500) 0x10d0858414500) 0x10d1058814900) 0x10d1058814900)) (.b (.b (.b (.b (.b 0x86842c500 0x10d0858414500) 0x10d0858414500) 0x10d1058814900) 0x10d1058814900) 0x10d0858414500)) (.b (.b (.b (.b (.b (.b 0x86842c500 0x10d1058814900) 0x10d1058814900) 0x10d1060814900) 0x10d1060814900) 0x10d1058814900) 0x10d1058814900)) (.b (.b (.b (.b (.b (.b (.b 0x86842c500 0x10d1058814900) 0x10d1058814900) 0x10d1060814900) 0x10d1060814900) 0x10d1058814900) 0x10d1058814900) 0x106841850a)) (.b (.b (.b (.b (.b (.b (.b (.b 0x86842c500 0x10d1058814900) 0x10d1058814900) 0x10d1060814900) 0x10d1060814900) 0x10d1058814900) 0x10d1058814900) 0x106841850a) 0x106841850a)))) trivial (by decide +kernel)

def aS41 := mk 32 20 0x93a6d9320c92e2b9a96962226819e64950539664911c368d8258942304a12046010020 0xc187f 0xf838e 0 0
def a41 : Dead 32 3 false aS41 :=
  dead_of_mk (R := [aS27]) (t := (.n 13 [7,8,9,15,16,17] [] (.b (.b (.b (.b (.b (.b (.w (.b 0x86842c500 0x10d0858418700)) (.b 0x868430316 0x868830516)) (.b (.b 0x868630216 0x868a30416) 0x1068a1820a)) (.b (.b (.b 0x86842c500 0x10d0858414700) 0x868830516) 0x868a30416)) (.b (.b (.b (.b 0x868430316 0x868830516) 0x868430316) (.r 0 false 0x9ca307b9ac5a928398a418820)) 0x868830516)) (.b (.b (.b (.b (.b 0x868630216 0x868a30416) (.r 0 false 0x9ca117b9ab62909398a418820)) 0x868630216) 0x868a30416) 0x106841850a)) (.b (.b (.b (.b (.b (.b 0x86842c500 0x10d0858418700) 0x868830516) 0x868a30416) (.n 7 [10,14] [0x106842c514,0x1470834216] (.w 0x194206902d100))) 0x868830516) 0x868a30416)))) ⟨a27, trivial⟩ (by decide +kernel)

def aS42 := mk 32 22 0xa3a2eab64d725a9626a6a1a6649505396448920478dc368d8258942304a12046010020 0x627f 0x3f038e 0 0
def a42 : Dead 32 3 false aS42 :=
  dead_of_mk (R := []) (t := (.n 15 [7,8,16,17,18,19,20,21] [] (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w (.b 0x878418500 0x10f0830414700))) (.w (.b 0x43c31a 0x87883851a))) (.b (.w (.b 0x43c31c 0x878a3841a)) 0x147843420c)) (.b (.b (.w (.b 0x878414500 0x10f0828410700)) 0x147843420c) 0x147843820c)) (.b (.b (.b (.w (.b 0x43c31a 0x87883851a)) 0x43c31a) (.b (.b 0x43c31a 0x1078a3420a) 0x43c31a)) (.b (.b (.b 0x43c31a 0x87883851a) 0x43c31a) 0x107863430c))) (.b (.b (.b (.b (.w (.b 0x43c31c 0x878a3841a)) (.b 0x43c31a 0x1078a3420a)) 0x43c31c) (.b (.b (.b 0x43c31c 0x878a3841a) 0x107863430c) 0x43c31c)) 0x1478434208)) (.b (.b (.b (.b (.b (.w (.b 0x878418500 0x10f0830414700)) (.b 0x43c31a 0x87883851a)) (.b (.b 0x43c31c 0x878a3841a) 0x107863430c)) (.b (.b (.b 0x878414500 0x404861d106) 0x87883851a) 0x878a3841a)) 0x1478434208) 0x1478438208)) (.b (.b (.b (.b (.b (.b (.w (.b 0x878418500 0x10f0830410700)) (.b 0x43c31a 0x87883851a)) (.b (.b 0x43c31c 0x878a3841a) 0x107863430c)) (.b (.b (.b 0x878410500 0x404861d106) 0x87883851a) 0x878a3841a)) (.b (.b (.b (.b 0x43c31a 0x87883851a) 0x43c31a) 0x404861d106) 0x87883851a)) (.b (.b (.b (.b (.b 0x43c31c 0x878a3841a) 0x404861d106) 0x43c31c) 0x878a3841a) 0x1078a3420c)) (.b (.b (.b (.b (.b (.b 0x878418500 0x404861d106) 0x87883851a) 0x878a3841a) 0x404861d106) 0x87883851a) 0x878a3841a))) (.b (.b (.b (.b (.b (.b (.b (.w (.b 0x878418500 0x10f0830410700)) (.b 0x43c31a 0x87883851a)) (.b (.b 0x43c31c 0x878a3841a) 0x107863430c)) (.b (.b (.b 0x878410500 0x4048621106) 0x87883851a) 0x878a3841a)) (.b (.b (.b (.b 0x43c31a 0x87883851a) 0x43c31a) 0x4048621106) 0x87883851a)) (.b (.b (.b (.b (.b 0x43c31c 0x878a3841a) 0x4048621106) 0x43c31c) 0x878a3841a) 0x1078a3420c)) (.b (.b (.b (.b (.b (.b 0x878418500 0x4048621106) 0x87883851a) 0x878a3841a) 0x4048621106) 0x87883851a) 0x878a3841a)) (.b (.b (.b (.b (.b (.b (.b 0x43c30a 0x107841850a) 0x87883851a) 0x878a3841a) 0x1078a14208) 0x87883851a) 0x878a3841a) 0x107841850a))))) trivial (by decide +kernel)

def aS43 := mk 32 22 0x9be6ea366ca2eaaa2a4aa1a6649505396448920478dc368d8258942304a12046010020 0x18047f 0x3f038e 0 0
def a43 : Dead 32 3 false aS43 :=
  dead_of_mk (R := []) (t := (.n 21 [12,13,14,15] [0x14a8808302,0x14a8850302] (.b (.b (.w 0x196205221880a) (.w 0x196205221880a)) (.b (.w 0x196205221880a) 0x43c31c)))) trivial (by decide +kernel)

def aS44 := mk 32 21 0x9be6ea366ca2e8a92949a1a6649505396448920478dc368d8258942304a12046010020 0x18047f 0x1f038e 0 0
def a44 : Dead 32 3 false aS44 :=
  dead_of_mk (R := [aS31]) (t := (.n 11 [9,18,7,8,16,17] [0x42c314,0x42c314] (.b (.b (.b (.b (.w (.b 0x42c314 0x1058a2820a)) (.b 0x42c314 0x1058a2820a)) (.b (.b 0x42c314 0x1058a2820a) 0x1058a2820a)) (.b (.b (.b 0x42c314 0x1058a28208) (.r 0 false 0x149ca307b9ac5a928398a418820)) (.r 0 false 0x149ca117b9ac5a928398a418820))) (.b (.b (.b (.b 0x42c314 0x1058a28208) (.r 0 false 0x149ca307b9ac5a927418a418820)) (.r 0 false 0x149ca117b9ac5a927418a418820)) 0x105862830a)))) ⟨a31, trivial⟩ (by decide +kernel)

def aS45 := mk 32 20 0x8be2e8362c82e0a7a56999a4649925414e58920478dc368d8258942304a12046010020 0x3027f 0xf038e 0 0
def a45 : Dead 32 3 false aS45 :=
  dead_of_mk (R := []) (t := (.n 11 [7,8,18,19] [0x85881850a,0x85881850a,0x858a1840a,0x858a1840a] (.b 0x42c314 0xca2025102))) trivial (by decide +kernel)

def aS46 := mk 32 22 0xa2e2baaa6a8296971d8789a0679925414e5a1264911c368d8258942304a12046010020 0xcff 0x3f838e 0 0
def a46 : Dead 32 3 false aS46 :=
  dead_of_mk (R := []) (t := (.n 16 [12,13,14] [0x146082820a] (.b (.b (.w 0x1962051015100) (.b (.n 14 [8,9,15,17,18,19,20,21] [0x107062850a,0x107062850a,0x107042c50c,0x1070a18208,0x848062200e,0x1070a2830a,0x848062200e,0x1070a2830a] (.b 0x87042c500 0x10e0858410700)) 0x1962051015100)) (.b (.b 0x88041c306 0x1962051015100) 0x440306)))) trivial (by decide +kernel)

def aS47 := mk 32 19 0x24d8b5cd831ec82dcb8a9ea5a5e671925414e58920468d8358942304a12046010020 0x3e87f 0x7c38e 0 0
def a47 : Dead 32 3 false aS47 :=
  dead_of_mk (R := []) (t := (.n 10 [7,8,9,18] [0x807c23830e,0x807c238310,0x624204,0x8488626004] (.b 0x850414500 0x10d1050814900))) trivial (by decide +kernel)

def aS48 := mk 32 21 0x20e7b60c92e2b7ae8a9a9ea725c8819e649505395c368d8258942304a12046010020 0x1cc6f 0x1f838e 0 0
def a48 : Dead 32 3 false aS48 :=
  dead_of_mk (R := []) (t := (.n 8 [12,13,4] [0x1070a30214,0x1070a34214] (.b (.w 0x195207102910c) (.b 0x840a0c204 0x195207102910c)))) trivial (by decide +kernel)

def aS49 := mk 32 20 0x22e8b189621c759d4789a0679925414e599244891c368d8258942304a12046010020 0x250ff 0xf838e 0 0
def a49 : Dead 32 3 false aS49 :=
  dead_of_mk (R := [aS34]) (t := (.n 10 [8,9,15,16,18,19] [] (.b (.b (.b (.b (.b (.b (.w (.b 0x850410500 (.n 15 [11,13] [0x145882820c] (.b (.w 0x196447102880c) (.w 0x196447102880c))))) (.b 0x850418308 0x850818508)) (.b (.b 0x850418308 0x850818508) 0x850418308)) (.b (.b (.b 0x850618208 0x850a18408) (.r 0 false 0x9ca307b9ac5a928398a418820)) (.r 0 false 0x94e307b9ac5a928398a418820))) (.b (.b (.b (.b 0x850618208 0x850a18408) (.r 0 false 0x9ca2f839ac5a928398a418820)) (.r 0 false 0x94e2f839ac5a928398a418820)) 0x850618208)) (.b (.b (.b (.b (.b 0x42830a 0x1050a14208) 0x850818508) 0x850818508) 0x850a18408) 0x850a18408)) (.b (.b (.b (.b (.b (.b 0x42830a 0x1050a14208) 0x850818508) 0x850818508) 0x850a18408) 0x850a18408) 0x42830a)))) ⟨a34, trivial⟩ (by decide +kernel)

def aS50 := mk 32 19 0x20e7b64c8322b7ae4a7a9895a548819e649505395c368d8258942304a12046010020 0x19c6f 0x7838e 0 0
def a50 : Dead 32 3 false aS50 :=
  dead_of_mk (R := []) (t := (.n 9 [4,13,14] [0x84840c304,0x404861d104,0x878824504] (.b 0x424304 0x84840c304))) trivial (by decide +kernel)

def aS51 := mk 32 21 0x24d7b66c83189a21a85a206799c649505396649122468d8358942304a12046010020 0x317f 0xfc38e 0 0
def a51 : Dead 32 3 false aS51 :=
  dead_of_mk (R := []) (t := (.n 19 [20,10,11] [0x32810d0860414700] (.b (.b (.w (.b 0x89860c204 0x898a0c404)) (.b 0x8098646106 (.n 11 [7,9,14,15,16,17,18] [0x105841850a,0x105841850a,0x32810d0858414700,0x32a10c0858410700,0x32810d0858414700,0x1058418508,0x1058418508] (.b 0x858418500 0x1942059019100)))) (.b (.b 0x898420504 0x413204061d106) 0x44c304)))) trivial (by decide +kernel)

def aS52 := mk 32 21 0x28b8ae6a829c95a54989a0679925414e5a1264911c368d8258942304a12046010020 0xe7f 0x1f838e 0 0
def a52 : Dead 32 3 false aS52 :=
  dead_of_mk (R := []) (t := (.n 12 [7,8,15,16,17,18,19,20] [] (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w (.b 0x860418500 0x10c0830414700))) (.w (.b 0x430316 0x860a2c414))) (.b (.w (.b 0x430314 0x86082c514)) 0x1460428208)) (.b (.b (.w (.b 0x860418500 0x10c0830414700)) 0x146042c208) 0x1460428208)) (.b (.b (.b (.w (.b 0x430316 0x860a2c414)) 0x430316) (.b (.b 0x430314 0x1060a2820a) 0x430316)) (.b (.b (.b 0x430316 0x860a2c414) 0x430316) 0x1060a2820a))) (.b (.b (.b (.b (.w (.b 0x430314 0x86082c514)) (.b 0x430314 0x1060a2820a)) 0x430314) (.b (.b (.b 0x430314 0x86082c514) 0x1060a2820a) 0x430314)) 0x146042820c)) (.b (.b (.b (.b (.b (.w (.b 0x860414500 0x10c0828410700)) (.b 0x430316 0x860a2c414)) (.b (.b 0x430314 0x86082c514) 0x1060a2820a)) (.b (.b (.b 0x860414500 0x404861d104) 0x860a2c414) 0x86082c514)) 0x146042c20c) 0x146042820c)) (.b (.b (.b (.b (.b (.b (.w (.b 0x860418500 0x10c0830410700)) (.b 0x430316 0x860a2c414)) (.b (.b 0x430314 0x86082c514) 0x1060a2820c)) (.b (.b (.b 0x860418500 0x404861d104) 0x860a2c414) 0x86082c514)) (.b (.b (.b (.b 0x430316 0x860a2c414) 0x430316) 0x404861d104) 0x860a2c414)) (.b (.b (.b (.b (.b 0x430314 0x86082c514) 0x404861d104) 0x430314) 0x86082c514) 0x106062830c)) (.b (.b (.b (.b (.b (.b 0x860410500 0x404861d104) 0x860a2c414) 0x86082c514) 0x404861d104) 0x860a2c414) 0x86082c514))) (.b (.b (.b (.b (.b (.b (.b (.w (.b 0x860418500 0x10c0830410700)) (.b 0x430316 0x860a2c414)) (.b (.b 0x430314 0x86082c514) 0x1060a2820c)) (.b (.b (.b 0x860418500 0x4048621104) 0x860a2c414) 0x86082c514)) (.b (.b (.b (.b 0x430316 0x860a2c414) 0x430316) 0x4048621104) 0x860a2c414)) (.b (.b (.b (.b (.b 0x430314 0x86082c514) 0x4048621104) 0x430314) 0x86082c514) 0x106062830c)) (.b (.b (.b (.b (.b (.b 0x860410500 0x4048621104) 0x860a2c414) 0x86082c514) 0x4048621104) 0x860a2c414) 0x86082c514)) (.b (.b (.b (.b (.b (.b (.b 0x43030a 0x106041850a) 0x860a2c414) 0x86082c514) 0x106041850a) 0x860a2c414) 0x86082c514) 0x1060a14208))))) trivial (by decide +kernel)

def aS53 := mk 32 21 0x28f9be2f8ba0d8b20b82a6691925414e58920478dc368d8258942304a12046010020 0x3807f 0x1f038e 0 0
def a53 : Dead 32 3 false aS53 :=
  dead_of_mk (R := []) (t := (.n 14 [7,8,9,19,20,18] [0x1078a3820a,0x1078a3820a,0x1078a3820a,0x43c31c,0x43c31c] (.b (.w (.b 0x870418300 0x870818500)) (.b 0x870414500 (.n 10 [7,8,9,18,19,20,21] [] (.b (.b (.b (.b (.b (.b (.b (.w (.b 0x850418300 0x850818500)) (.b 0x850418300 0x850818500)) (.b (.b 0x850418300 0x850818500) 0x850818500)) (.b (.b (.b 0x850414500 0x10e0850414500) 0x10e1050814900) 0x10e0850414500)) (.b (.b (.b (.b 0x850414500 0x10e1050814900) 0x10f0850414500) 0x10e1050814900) 0x42830c)) (.b (.b (.b (.b (.b 0x850418300 0x850818500) 0x850818500) 0x850818500) 0x10e0850414700) 0x10f0850414700)) (.b (.b (.b (.b (.b (.b 0x850418300 0x850818500) 0x850818500) 0x850818500) 0x10e0850414700) 0x10f0850414700) 0x850818500)) (.b (.b (.b (.b (.b (.b (.b 0x850418300 0x850818500) 0x850818500) 0x850818500) 0x10e0850414700) 0x10f0850414700) 0x850818500) 0x850818500))))))) trivial (by decide +kernel)

def aS54 := mk 32 20 0x26f8be2e8362c82e0a7a66691925414e58920478dc368d8258942304a12046010020 0x3807f 0xf038e 0 0
def a54 : Dead 32 3 false aS54 :=
  dead_of_mk (R := [aS35]) (t := (.n 14 [9,19,7,8,18] [0x43c31c,0x43c31c] (.b (.b (.b (.w (.b 0x870418300 0x870818500)) (.b 0x870414500 0x1078a3830a)) (.b (.b 0x870418300 0x870818500) (.r 0 false 0x9ca307b9ac5a928398a418820))) (.b (.b (.b 0x870418300 0x870818500) (.r 0 false 0x9ca307b9ac5a927418a418820)) 0x870818500)))) ⟨a35, trivial⟩ (by decide +kernel)

def aS55 := mk 32 23 0x2cea3a2eab64d6a6a6a1a6649505396448920478dc368d8258942304a12046010020 0x607f 0x7f038e 0 0
def a55 : Dead 32 3 false aS55 :=
  dead_of_mk (R := []) (t := (.n 22 [15,10,11,12] [0x14b080c302] (.b (.b (.b (.w 0x1972071015100) (.w 0x1972071015100)) (.b (.w 0x1972071015100) 0x14b0808302)) (.b (.b (.w 0x1972071015100) 0x14b0808302) 0x14b0808302)))) trivial (by decide +kernel)

def aS56 := mk 32 22 0x28e8baad935c96a6a6a1a6649505396448920478dc368d8258942304a12046010020 0x607f 0x3f038e 0 0
def a56 : Dead 32 3 false aS56 :=
  dead_of_mk (R := [aS42]) (t := (.n 9 [15,10,11,12] [0x424306] (.b (.b (.b (.b 0x424306 0x1048a0c204) (.r 0 false 0x2b49ca307b9ac5a928398a418820)) (.r 0 false 0x2b49ca307b9ab62928398a418820)) (.r 0 false 0x2b49ca307b9aa62d28398a418820)))) ⟨a42, trivial⟩ (by decide +kernel)

def aS57 := mk 32 22 0x28e8baad935a9722a6a1a6649505396448920478dc368d8258942304a12046010020 0x607f 0x3f038e 0 0
set_option maxHeartbeats 4000000 in
def a57 : Dead 32 3 false aS57 :=
  dead_of_mk (R := [aS32, aS33, aS9]) (t := (.n 15 [7,8,9,16,17,18,19,20,21] [] (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w (.b 0x878418500 0x10f0830414700))) (.w (.b 0x43c31a 0x1078a3420a))) (.b (.w (.b 0x43c31c 0x1078a3820a)) 0x147843821a)) (.b (.b (.w (.b 0x878414500 0x10f0828410700)) 0x147843420c) 0x147843820c)) (.b (.b (.b (.w (.b 0x43c31a 0x1078a3420c)) 0x43c31a) 0x147843821a) (.b (.b (.b 0x43c31a 0x1078a3420a) 0x43c31a) 0x107863831a))) (.b (.b (.b (.b (.w (.b 0x43c31c 0x1078a3820c)) 0x147843821a) 0x43c31c) (.b (.b (.b 0x43c31c 0x1078a3820a) 0x107863831a) 0x43c31c)) 0x147843821a)) (.b (.b (.b (.b (.b (.w (.b 0x878418500 0x10f0830414700)) (.b 0x43c31a 0x1078a3420a)) (.b (.b 0x43c31c 0x1078a3820a) 0x107863831a)) (.b (.b (.b 0x878414500 (.r 0 false 0x5ab49ca307b9ac5a928398a418820)) 0x107863430c) 0x107863830c)) 0x1478434208) 0x1478438208)) (.b (.b (.b (.b (.b (.b (.w (.b 0x43c31a 0x1078a3420c)) 0x43c31a) 0x147843821a) (.b (.b (.b 0x43c31a 0x1078a34208) 0x43c31a) 0x107863831a)) 0x43c31a) 0x147843821a) (.b (.b (.b (.b (.b (.b 0x43c31a 0x1078a3420c) 0x43c31a) 0x107863831a) (.r 1 false 0x2b49ca307b9ac5a928398a418820)) 0x43c31a) 0x107863831a))) (.b (.b (.b (.b (.b (.b (.b (.w (.b 0x43c31c 0x1078a3820c)) 0x147843821a) 0x43c31c) (.b (.b (.b 0x43c31c 0x1078a38208) 0x107863831a) 0x43c31c)) 0x147843821a) 0x43c31c) (.b (.b (.b (.b (.b (.b 0x43c31c 0x1078a3820c) 0x107863831a) 0x43c31c) (.r 1 false 0x2959c6507b5cc5a909398a418820)) 0x107863831a) 0x43c31c)) 0x147843821a)) (.b (.b (.b (.b (.b (.b (.b (.b (.w (.b 0x878418500 0x10f0830410700)) (.b 0x43c31a 0x1078a34208)) (.b (.b 0x43c31c 0x1078a38208) 0x107863831a)) (.b (.b (.b 0x878410500 (.r 0 false 0x5ab49a5077b9ac5aa518188518820)) 0x107863430c) 0x107863830c)) (.b (.b (.b (.b 0x43c31a 0x1078a3420c) 0x43c31a) 0x107863831a) (.r 1 false 0x2b49a5077b9ac5aa518188518820))) (.b (.b (.b (.b (.b 0x43c31c 0x1078a3820c) 0x107863831a) 0x43c31c) (.r 1 false 0x2959a1277b5cc5aa328188518820)) 0x107863831a)) (.b (.b (.b (.b (.b (.b 0x878418500 (.r 0 false 0x59283ca307b9ac5aab4994c418820)) (.r 1 false 0x251825077b9ac5aab4990c518820)) (.r 1 false 0x232821277b5cc5aa95990c518820)) (.n 12 [7,8,9,16,17,18,19,20,21] [] (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w (.b 0x860418500 0x10c0830414700))) (.w (.b 0x860414500 0x10c0828410700))) (.b (.w (.b 0x860414500 0x10c0828410700)) (.b 0x43030c 0x1060a1820a))) (.b (.b (.w (.b 0x860414500 0x10c0828410700)) (.b 0x43030c 0x1060a1820a)) (.b (.b 0x43030c 0x1060a1820a) 0x43030c))) (.b (.b (.b (.w (.b 0x860418500 0x10c0830414700)) (.b 0x860414500 0x1068a3030a)) (.b (.b 0x860414500 0x10f1060814900) 0x1060a1820a)) (.b (.b (.b 0x860414500 0x10e1060814900) 0x1060a1820a) 0x1060a1820a))) (.b (.b (.b (.b (.w (.b 0x860418500 0x10c0830414700)) (.b 0x860414500 0x10f1060814900)) (.b (.b 0x860414500 0x10d1060814900) 0x1060a1820a)) (.b (.b (.b 0x860414500 0x10d1060814900) 0x1060a1820a) 0x1060a1820a)) (.b (.b (.b (.b 0x430308 0x1060418508) 0x1060414508) 0x1060414508) 0x1060414508))) (.b (.b (.b (.b (.b (.w (.b 0x860418500 0x10c0830414700)) (.b 0x860414500 0x10e1060814900)) (.b (.b 0x860414500 0x10d1060814900) 0x1060a1820a)) (.b (.b (.b 0x860414500 0x10d1060814900) 0x1060a1820a) 0x1060a1820a)) (.b (.b (.b (.b 0x430308 0x1060418508) 0x1060414508) 0x1060414508) 0x1060414508)) (.b (.b (.b (.b (.b 0x430308 0x1060418508) 0x1060414508) 0x1060414508) 0x1060414508) 0x430308))) (.b (.b (.b (.b (.b (.b (.w (.b 0x860418500 0x10c0830410700)) (.b 0x860410500 0x1068a30308)) (.b (.b 0x860410500 0x10f1060810900) 0x1060a18208)) (.b (.b (.b 0x860410500 0x10e1060810900) 0x1060a18208) 0x1060a18208)) (.b (.b (.b (.b 0x860418500 0x1068a3030c) 0x434318) 0x878a34418) 0x870a34418)) (.b (.b (.b (.b (.b 0x860418500 0x10f1060818900) 0x878a34418) 0x878a38418) (.r 2 false 0x2b49ca307b9ac5a928398a418820)) 0x1060418508)) (.b (.b (.b (.b (.b (.b 0x860418500 0x10e1060818900) 0x870a34418) (.r 2 false 0x2b3a4a1173dac5a927418a418820)) 0x1078638518) 0x1060418508) 0x1060418508))) (.b (.b (.b (.b (.b (.b (.b (.w (.b 0x860418500 0x10c0830410700)) (.b 0x860410500 0x10f1060810900)) (.b (.b 0x860410500 0x10d1060810900) 0x1060a18208)) (.b (.b (.b 0x860410500 0x10d1060810900) 0x1060a18208) 0x1060a18208)) (.b (.b (.b (.b 0x860418500 0x10f1060818900) 0x878a34418) 0x878a38418) (.r 2 false 0x2959c6507b5cc5a909398a418820))) (.b (.b (.b (.b (.b 0x860418500 0x10d1060818900) 0x878a38418) 0x438318) 0x1070634518) 0x1060418508)) (.b (.b (.b (.b (.b (.b 0x860418500 0x10d1060818900) (.r 2 false 0x12744a1173dac5aab3a14c418820)) 0x1070634518) 0x1078634518) 0x1060418508) 0x1060418508)) (.b (.b (.b (.b (.b (.b (.b 0x43030a 0x106041850a) 0x1060a14208) 0x1060a14208) 0x1060a14208) 0x106041850a) 0x106041850a) 0x106041850a))) (.b (.b (.b (.b (.b (.b (.b (.b (.w (.b 0x860418500 0x10c0830410700)) (.b 0x860410500 0x10e1060810900)) (.b (.b 0x860410500 0x10d1060810900) 0x1060a18208)) (.b (.b (.b 0x860410500 0x10d1060810900) 0x1060a18208) 0x1060a18208)) (.b (.b (.b (.b 0x860418500 0x10e1060818900) 0x870a34418) (.r 2 false 0x1093c6507b5cc5aa95994c418820)) 0x1078638518)) (.b (.b (.b (.b (.b 0x860418500 0x10d1060818900) (.r 2 false 0x1283ca307b9ac5aab4994c418820)) 0x1070634518) 0x1078634518) 0x1060418508)) (.b (.b (.b (.b (.b (.b 0x860418500 0x10d1060818900) 0x1078638518) 0x1078634518) 0x43c318) 0x1060418508) 0x1060418508)) (.b (.b (.b (.b (.b (.b (.b 0x43030a 0x106041850a) 0x1060a14208) 0x1060a14208) 0x1060a14208) 0x106041850a) 0x106041850a) 0x106041850a)) (.b (.b (.b (.b (.b (.b (.b (.b 0x43030a 0x106041850a) 0x1060a14208) 0x1060a14208) 0x1060a14208) 0x106041850a) 0x106041850a) 0x106041850a) 0x43030a))))) 0x1078a3420c) 0x1078a3820c)) 0x147843420a) 0x147843820a)))) ⟨a32, a33, a9, trivial⟩ (by decide +kernel)

def aS58 := mk 32 18 0x735ec72e2a7a9895a548799c649505396248112468d8358942304a12046010020 0xde7f 0x3c38e 0 0
def a58 : Dead 32 3 false aS58 :=
  dead_of_mk (R := [aS22]) (t := (.n 13 [7,16,8,17] [0x847861e006,0xc8423e006] (.b (.b (.w 0xc9423e006) (.b 0x868414308 0x868814508)) (.b (.b 0x868614208 0x868a14408) (.n 17 [] [] (.b 0x444310 (.n 8 [18] [0xc90434316] (.b 0x444310 (.r 0 false 0x9ca307b9ac5a928398a418820))))))))) ⟨a22, trivial⟩ (by decide +kernel)

def aS59 := mk 32 18 0x8b5cd831ec82dcb8a9ea6a5e671925414e58920468d8358942304a12046010020 0x3e07f 0x3c38e 0 0
def a59 : Dead 32 3 false aS59 :=
  dead_of_mk (R := []) (t := (.n 9 [10,11,12] [0x444312,0x438312,0x624206] (.w (.b 0x84860c204 0x848a0c404)))) trivial (by decide +kernel)

def aS60 := mk 32 18 0x735aa6296a8a6097a628821a879d8759d0539544491a388982304a12046010020 0x27b7 0x478e 0 0
def a60 : Dead 32 3 false aS60 :=
  dead_of_mk (R := []) (t := (.n 3 [6,12,17,11,15,16] [0x618200,0x430300,0x444300] (.b (.b (.b (.w 0xc94212000) (.b 0xc5c012100 0xc5c012100)) (.b (.b 0xc5c012100 0xc5c012100) 0xc5c012100)) (.b (.b (.b 0xc7c012100 0xc7c012100) 0xc7c012100) 0xc84012100)))) trivial (by decide +kernel)

def aS61 := mk 32 21 0x93a6d9328b92e2b9aa26819e64950539664911c368d8258942304a12046010020 0xc087f 0x1f838e 0 0
def a61 : Dead 32 3 false aS61 :=
  dead_of_mk (R := [aS40]) (t := (.n 12 [7,8,9,17,20,15,16] [0x146082c20a,0x146082c20a,0x146082c20a,0x430316,0x430316] (.b (.b (.w (.b 0x860418500 0x10c0830414700)) (.b 0x860414500 (.r 0 false 0x2b49ca307b9ac5a928398a418820))) (.b (.b 0x860414500 (.r 0 false 0x2b49ca2f839ac5a928398a418820)) 0x1060a1820a)))) ⟨a40, trivial⟩ (by decide +kernel)

def aS62 := mk 32 19 0x93a4d8b64c7a5896a24649505396248112478dc368d8258942304a12046010020 0x4323f 0x7038e 0 0
def a62 : Dead 32 3 false aS62 :=
  dead_of_mk (R := [aS28, aS21]) (t := (.n 14 [8,17,7,16] [0x43831a,0x43831a] (.b (.b (.w (.b 0x43831a 0x1070a34208)) (.b 0x870414308 0x870814508)) (.b (.b 0x870614208 0x870a14408) (.n 11 [7,8,16,17] [] (.b (.b (.b (.b (.w (.w (.b 0x858410500 0x10d1058810900))) (.w (.b 0x858414308 0x858814508))) (.b (.w (.b 0x858414308 0x858814508)) (.b 0x42c308 0x858414308))) (.b (.b (.w (.b 0x858614208 0x858a14408)) (.b 0x434316 0x870634216)) (.b (.b (.r 0 false 0x4a307b9ac5a928398a418820) (.r 1 false 0x9ca307b9ac5a928398a418820)) 0x858814508))) (.b (.b (.b (.w (.b 0x858614208 0x858a14408)) (.b (.r 0 false 0x4a117b5cc5a927418a418820) (.r 1 false 0x9ca117b5cc5a927418a418820))) (.b (.b 0x86882c500 0x870634316) 0x858814508)) (.b (.b (.b 0x42c30a 0x858614208) 0x858a14408) 0x858a14408)))))))) ⟨a28, a21, trivial⟩ (by decide +kernel)

def aS63 := mk 32 21 0x93e4c7a5e861e8699a4649505396448920478dc368d8258942304a12046010020 0x4907f 0x1f038e 0 0
def a63 : Dead 32 3 false aS63 :=
  dead_of_mk (R := [aS11, aS29]) (t := (.n 7 [10,11,13,14] [0x430314,0x430316] (.b (.b (.w 0xcac032100) (.b 0xc6c232000 0xc6c232000)) (.b (.b 0xc74232000 0xc74232000) (.n 13 [8,9,16,17,19,20] [] (.b (.b (.b (.b (.b (.b (.w (.b 0x868410500 (.n 14 [8,9,16,17,19,20,21,22] [0x147043420a,0x147043420a,0x1470834208,0x1470834208,0x147083420c,0x147083420c,0x43831a,0x43831a] (.w (.b 0x870410500 (.r 0 false 0x18bdab49ca307b9ac5a928398a418820)))))) (.b 0x868618208 0x868a18408)) (.b (.b 0x868618208 0x868a18408) 0x868618208)) (.b (.b (.b 0x868418308 0x868818508) (.r 1 false 0x149ca307b9ac5a928398a418820)) (.r 1 false 0x13a4a307b9ac5a928398a418820))) (.b (.b (.b (.b 0x868418308 0x868818508) (.r 1 false 0x149ca117b9ac5a928398a418820)) (.r 1 false 0x13a4a117b9ac5a928398a418820)) 0x868418308)) (.b (.b (.b (.b (.b 0x43430a 0x1068a14208) 0x868a18408) 0x868a18408) 0x868818508) 0x868818508)) (.b (.b (.b (.b (.b (.b 0x43430a 0x1068a14208) 0x868a18408) 0x868a18408) 0x868818508) 0x868818508) 0x43430a))))))) ⟨a11, a29, trivial⟩ (by decide +kernel)

def aS64 := mk 32 20 0x93a6d9324b8ae6a5a626819e64950539664911c368d8258942304a12046010020 0xc087f 0xf838e 0 0
def a64 : Dead 32 3 false aS64 :=
  dead_of_mk (R := [aS41]) (t := (.n 12 [9,17,7,8,15,16] [0x430316,0x430316] (.b (.b (.b (.b (.w (.b 0x430316 0x1060a2c20c)) (.b 0x430316 0x1060a2c20a)) (.b (.b 0x430316 0x1060a2c20a) 0x106062c30c)) (.b (.b (.b 0x430316 0x1060a2c20c) (.r 0 false 0x9ca307b9ac5a928398a418820)) (.r 0 false 0x9ca2f839ac5a928398a418820))) (.b (.b (.b (.b 0x430316 0x1060a2c20c) (.r 0 false 0x9ca307b9ac5a927418a418820)) (.r 0 false 0x9ca2f839ac5a927418a418820)) 0x1060a2c20c)))) ⟨a41, trivial⟩ (by decide +kernel)

def aS65 := mk 32 20 0x8be2e8362c82e0a99a4649925414e58920478dc368d8258942304a12046010020 0x3007f 0xf038e 0 0
def a65 : Dead 32 3 false aS65 :=
  dead_of_mk (R := [aS26, aS45]) (t := (.n 9 [10,11,12,13,14,15] [] (.b (.b (.b (.b (.b (.b (.w (.b 0x424302 0x104840c502)) (.b 0x424302 0x1048408502)) (.b (.b 0x424302 0x1048408502) 0x43c31c)) (.b (.b (.b 0x424302 0x1048408502) 0x1048a0c204) 0x1048a0c204)) (.b (.b (.b (.b 0x424302 0x104840c502) 0x880824502) 0x880824502) (.n 12 [7,8,18,19] [0x86081850a,0x86081850a,0x860a1840a,0x860a1840a] (.b (.n 13 [7,8,18,19] [0x86881850a,0x86881850a,0x868a1840a,0x868a1840a] (.b (.n 10 [7,8,18,19] [] (.b (.b (.b (.b (.w (.b 0x850414500 (.n 15 [7,8,18,19,20,21] [] (.b (.b (.b (.b (.b (.b (.w (.b 0x878428500 0x10f0850414500)) (.b 0x878414500 0x10f1050814900)) (.b (.b 0x878414500 0x10f1050814900) (.n 11 [7,8,18,19,20,21] [0x145882820a,0x145882820a,0x145882820c,0x145882820c,0x42c314,0x42c314] (.w (.b 0x858414500 0x10f0858414500))))) (.b (.b (.b 0x87861820a 0x878a1840a) 0x878a1840a) 0x878a1840a)) (.b (.b (.b (.b 0x87861820a 0x878a1840a) 0x878a1840a) 0x878a1840a) 0x87861820a)) (.b (.b (.b (.b (.b 0x87841830a 0x87881850a) 0x87881850a) 0x87881850a) 0x10f1050814900) 0x10f1050814900)) (.b (.b (.b (.b (.b (.b 0x87841830a 0x87881850a) 0x87881850a) 0x87881850a) 0x10f1050814900) 0x10f1050814900) 0x87841830a))))) (.b 0x85061820a 0x850a1840a)) (.b (.b 0x85061820a 0x850a1840a) 0x85061820a)) (.b (.b (.b 0x85041830a 0x85081850a) (.r 0 false 0x9ca307b9ac5a928398a418820)) (.r 0 false 0x94e307b9ac5a928398a418820))) (.b (.b (.b (.b 0x85041830a 0x85081850a) (.r 0 false 0x9ca307b9ac5a927418a418820)) (.r 0 false 0x94e307b9ac5a927418a418820)) 0x85041830a))) 0xca2025102)) 0xca2025102)))) (.b (.b (.b (.b (.b 0x424302 0x104840c502) (.r 1 false 0x9ca307b9ac5a928398a418820)) (.r 1 false 0x9ca3073dac5a928398a418820)) 0x880a24402) 0x104840c504)) (.b (.b (.b (.b (.b (.b 0x424302 0x104840c502) (.r 1 false 0x9ca307b9ac52d28398a418820)) (.r 1 false 0x9ca3073dac52d28398a418820)) 0x880a24402) 0x104840c504) 0x42c314)))) ⟨a26, a45, trivial⟩ (by decide +kernel)

def aS66 := mk 32 21 0xa2e2b9aa0a5a54889a0679925414e5a1264911c368d8258942304a12046010020 0xc7f 0x1f838e 0 0
set_option maxHeartbeats 4000000 in
def a66 : Dead 32 3 false aS66 :=
  dead_of_mk (R := [aS36, aS37, aS13]) (t := (.n 12 [7,8,9,15,16,17,18,19,20] [] (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w (.b 0x860418500 0x10c0830414700))) (.w (.b 0x430316 0x1060a2c20c))) (.b (.w (.b 0x430314 0x1060a2820c)) 0x146042c214)) (.b (.b (.w (.b 0x860418500 0x10c0830414700)) 0x146042c208) 0x1460428208)) (.b (.b (.b (.w (.b 0x430316 0x1060a2c20a)) 0x430316) 0x146042c214) (.b (.b (.b 0x430316 0x1060a2c20a) 0x430316) 0x106062c314))) (.b (.b (.b (.b (.w (.b 0x430314 0x1060a2820a)) 0x146042c214) 0x430314) (.b (.b (.b 0x430314 0x1060a2820a) 0x106062c314) 0x430314)) 0x146042c214)) (.b (.b (.b (.b (.b (.w (.b 0x860414500 0x10c0828410700)) (.b 0x430316 0x1060a2c20a)) (.b (.b 0x430314 0x1060a2820a) 0x106062c314)) (.b (.b (.b 0x860414500 (.r 0 false 0x2b49ca307b9ac5a928398a418820)) 0x1060a2c20a) 0x1060a2820a)) 0x146042c20c) 0x146042820c)) (.b (.b (.b (.b (.b (.b (.w (.b 0x430316 0x1060a2c20c)) 0x430316) 0x146042c214) (.b (.b (.b 0x430316 0x1060a2c20c) 0x430316) 0x106062c314)) 0x430316) 0x146042c214) (.b (.b (.b (.b (.b (.b 0x430316 0x1060a2c208) 0x430316) 0x106062c314) (.r 1 false 0x149ca307b9ac5a928398a418820)) 0x430316) 0x106062c314))) (.b (.b (.b (.b (.b (.b (.b (.w (.b 0x430314 0x1060a2820c)) 0x146042c214) 0x430314) (.b (.b (.b 0x430314 0x1060a2820c) 0x106062c314) 0x430314)) 0x146042c214) 0x430314) (.b (.b (.b (.b (.b (.b 0x430314 0x1060a28208) 0x106062c314) 0x430314) (.r 1 false 0x13a4a117b9ac52d09398a418820)) 0x106062c314) 0x430314)) 0x146042c214)) (.b (.b (.b (.b (.b (.b (.b (.b (.w (.b 0x860418500 0x10c0830410700)) (.b 0x430316 0x1060a2c20c)) (.b (.b 0x430314 0x1060a2820c) 0x106062c314)) (.b (.b (.b 0x860418500 (.r 0 false 0x2b49c9283b9ac5aa30794c418820)) 0x1060a2c20c) 0x1060a2820c)) (.b (.b (.b (.b 0x430316 0x1060a2c208) 0x430316) 0x106062c314) (.r 1 false 0x149c9283b9ac5aa30794c418820))) (.b (.b (.b (.b (.b 0x430314 0x1060a28208) 0x106062c314) 0x430314) (.r 1 false 0x13a49093b9ac52e11794c418820)) 0x106062c314)) (.b (.b (.b (.b (.b (.b 0x860410500 (.r 0 false 0x2a941e307b9ac5aa939188518820)) (.r 1 false 0x1183d283b9ac5aa939148618820)) (.r 1 false 0x108bd093b9ac52e749148618820)) (.n 13 [7,8,9,15,16,17,18,19,20] [] (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x1951818608302) (.w 0x1951818608302)) (.b (.w 0x1951818608302) (.b 0x434308 0x1068430508))) (.b (.b (.w 0x1951818608302) (.b 0x434308 0x1068428508)) (.b (.b 0x434308 0x106842c508) 0x434308))) (.b (.b (.b (.w 0x1951818608302) (.b 0x434316 0x1068430516)) (.b (.b 0x868430500 0x10d0860414700) 0x1068430516)) (.b (.b (.b 0x868428500 0x10d0850414700) 0x1068a2c214) 0x1068414508))) (.b (.b (.b (.b (.w 0x1951818608302) (.b 0x868430500 0x10d0860414700)) (.b (.b 0x434314 0x1068430514) 0x1068430514)) (.b (.b (.b 0x86842c500 0x10d0858414700) 0x1068414508) 0x106842c514)) (.b (.b (.b (.b 0x43430c 0x106843050c) 0x1068430516) 0x1068430514) 0x1068a1820a))) (.b (.b (.b (.b (.b (.w 0x1951818608302) (.b 0x868428500 0x10d0850414700)) (.b (.b 0x86842c500 0x10d0858414700) 0x1068414508)) (.b (.b (.b 0x434318 0x1068a30216) 0x1068a30214) 0x1068a30216)) (.b (.b (.b (.b 0x43430c 0x106842850c) 0x1068a2c214) 0x1068a1820a) 0x1068a30214)) (.b (.b (.b (.b (.b 0x43430c 0x106842c50c) 0x1068a1820a) 0x106842c514) 0x1068a30216) 0x43430c))) (.b (.b (.b (.b (.b (.b (.w 0x1951818608302) (.b 0x434316 0x1068430516)) (.b (.b 0x868430500 0x10d0860418700) 0x1068430516)) (.b (.b (.b 0x868428500 0x10d0850418700) 0x1068a2c214) 0x1068418508)) (.b (.b (.b (.b 0x434316 0x1068430516) 0x434316) 0x1068430516) 0x1068a2c214)) (.b (.b (.b (.b (.b 0x868430500 0x10d0860410700) 0x1068430516) 0x1068430514) (.r 2 false 0x149ca307b9ac5a928398a418820)) 0x1068430516)) (.b (.b (.b (.b (.b (.b 0x868428500 0x10d0850410700) 0x1068a2c214) (.r 2 false 0x12a4ce9439aa62df1814c418820)) 0x1068a30214) 0x1068a2c214) 0x1068a18208))) (.b (.b (.b (.b (.b (.b (.b (.w 0x1951818608302) (.b 0x868430500 0x10d0860418700)) (.b (.b 0x434314 0x1068430514) 0x1068430514)) (.b (.b (.b 0x86842c500 0x10d0858418700) 0x1068418508) 0x106842c514)) (.b (.b (.b (.b 0x868430500 0x10d0860410700) 0x1068430516) 0x1068430514) (.r 2 false 0x149c9283b9ac5aa30794c418820))) (.b (.b (.b (.b (.b 0x434314 0x1068430514) 0x1068430514) 0x434314) 0x106842c514) 0x1068430514)) (.b (.b (.b (.b (.b (.b 0x86842c500 0x10d0858410700) (.r 2 false 0x129d0e84b9ab629f0894c418820)) 0x106842c514) 0x1068a30216) 0x1068a18208) 0x106842c514)) (.b (.b (.b (.b (.b (.b (.b 0x43430a 0x106843050a) 0x1068430516) 0x1068430514) 0x106841850a) 0x1068430516) 0x1068430514) 0x1068a14208))) (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x1951818608302) (.b 0x868428500 0x10d0850418700)) (.b (.b 0x86842c500 0x10d0858418700) 0x1068418508)) (.b (.b (.b 0x434318 0x1068a30216) 0x1068a30214) 0x1068a30216)) (.b (.b (.b (.b 0x868428500 0x10d0850410700) 0x1068a2c214) (.r 2 false 0x12a4df1839aa62ce9418a418820)) 0x1068a30214)) (.b (.b (.b (.b (.b 0x86842c500 0x10d0858410700) (.r 2 false 0x129d1f08b9ab628e8498a418820)) 0x106842c514) 0x1068a30216) 0x1068a18208)) (.b (.b (.b (.b (.b (.b 0x434318 0x1068a30216) 0x1068a30214) 0x1068a30216) 0x434318) 0x1068a30214) 0x1068a30216)) (.b (.b (.b (.b (.b (.b (.b 0x43430a 0x106842850a) 0x1068a2c214) 0x106841850a) 0x1068a30214) 0x1068a2c214) 0x1068a14208) 0x1068a30214)) (.b (.b (.b (.b (.b (.b (.b (.b 0x43430a 0x106842c50a) 0x106841850a) 0x106842c514) 0x1068a30216) 0x1068a14208) 0x106842c514) 0x1068a30216) 0x43430a))))) 0x106062c30c) 0x106062830c)) 0x146042c20a) 0x146042820a)))) ⟨a36, a37, a13, trivial⟩ (by decide +kernel)

def aS67 := mk 32 21 0xa2e2b9aa0a5a54989a0679925414e5a1264911c368d8258942304a12046010020 0xc7f 0x1f838e 0 0
def a67 : Dead 32 3 false aS67 :=
  dead_of_mk (R := [aS52]) (t := (.n 9 [12,13,14] [0x424304] (.b (.b (.b 0x424304 0x84840c304) (.r 0 false 0x149ca307b9ac5a928398a418820)) (.r 0 false 0x149ca307b5cc5a928398a418820)))) ⟨a52, trivial⟩ (by decide +kernel)

def aS68 := mk 32 22 0xa2e2baaa6a8296989a0679925414e5a1264911c368d8258942304a12046010020 0xc7f 0x3f838e 0 0
def a68 : Dead 32 3 false aS68 :=
  dead_of_mk (R := [aS46]) (t := (.n 7 [12,13,14] [] (.b (.b (.b (.w 0x1962051015100) (.w 0x1962051015100)) (.b (.w 0x1962051015100) 0x61c206)) (.b (.b (.w 0x1962051015100) (.b (.r 0 false 0x2b49ca307b9ac5a928398a418820) 0x1962051015100)) (.b (.b (.r 0 false 0x2b49ca307b5cc5a928398a418820) 0x1962051015100) 0x41c306))))) ⟨a46, trivial⟩ (by decide +kernel)

def aS69 := mk 32 21 0x9be6ea366ca2e8aa1a6649505396448920478dc368d8258942304a12046010020 0x18007f 0x1f038e 0 0
def a69 : Dead 32 3 false aS69 :=
  dead_of_mk (R := [aS43, aS44]) (t := (.n 10 [7,8,9,16,17,18] [] (.b (.b (.b (.b (.b (.b (.w (.b 0x850414500 0x10a0828410700)) (.b 0x850414500 (.r 0 false 0x2b49ca307b9ac5a928398a418820))) (.b (.b 0x850414500 (.r 0 false 0x2b49c6507b9ac5a928398a418820)) 0x1050414508)) (.b (.b (.b 0x850414500 (.r 0 false 0x2b49c2517b9ac5a928398a418820)) 0x1050414508) 0x1050414508)) (.b (.b (.b (.b 0x850410500 (.r 0 false 0x2b49a5077b9ac5aa518188518820)) (.r 1 false 0x149ca307b9ac5a928398a418820)) (.r 1 false 0x149c6507b9ac5a928398a418820)) (.r 1 false 0x149c2517b9ac5a928398a418820))) (.b (.b (.b (.b (.b 0x850410500 (.r 0 false 0x2b49a1277b9ac5aa518188518820)) (.r 1 false 0x149ca307b9ac5a909398a418820)) (.r 1 false 0x149c6507b9ac5a909398a418820)) (.r 1 false 0x149c2517b9ac5a909398a418820)) 0x1050a14208)) (.b (.b (.b (.b (.b (.b 0x850410500 (.r 0 false 0x2b499d287b9ac5aa518188518820)) (.r 1 false 0x149ca307b9ac5a8e9418a418820)) (.r 1 false 0x149c6507b9ac5a8e9418a418820)) (.r 1 false 0x149c2517b9ac5a8e9418a418820)) 0x1050a14208) 0x1050a14208)))) ⟨a43, a44, trivial⟩ (by decide +kernel)

def aS70 := mk 32 18 0x230735aa6296a825e9821a879d8759d0539544491a380982304a12046010020 0x127b7 0x2478e 0 0
def a70 : Dead 32 3 false aS70 :=
  dead_of_mk (R := [aS14]) (t := (.n 3 [6,12,11,15] [0x618200,0x430300] (.b (.b (.w 0xc94212000) (.b 0xc5c012100 0xc5c012100)) (.b (.b 0xc7c012100 0xc7c012100) (.n 15 [17,14] [0x878434516] (.b (.b 0x847861a000 0x878434516) (.n 11 [17] [] (.b (.b 0x434316 0x880a34416) (.n 14 [6,12] [] (.b (.b (.w (.b 0x4c68631216 0x4c68631216)) (.b 0x438306 0x1070a0c202)) (.b (.b 0x4c68631216 0x4c68631216) (.r 0 true 0xa458c284c5a67a9c704182)))))))))))) ⟨a14, trivial⟩ (by decide +kernel)

def aS71 := mk 32 19 0x2517364c6a98a5aa29825e98a1a862105395444922368d82304a12046010020 0x23733 0x4478e 0 0
def a71 : Dead 32 3 false aS71 :=
  dead_of_mk (R := []) (t := (.n 18 [15,16,6,11] [0x1490424210,0x1490424210] (.b (.b (.w (.b 0x448310 0x890828510)) (.b 0x448310 0x1090a20202)) (.b (.b 0x448310 0x890828510) (.n 2 [6,15,16] [0x618200] (.b (.b (.w 0xc9c212000) (.b 0x408863d118 0x408863d118)) (.b (.b 0x4088641118 0x4088641118) (.n 3 [6,15,16,11] [0x408a23030c,0x4c8a430316,0x4c8a430316] (.b (.b 0x4c8a430316 0x4c8a430316) (.n 6 [7,14] [0x61820a] (.b (.w 0xc9a049110) (.b (.n 14 [15,16] [] (.b (.b (.w 0xc9a24501a) (.b 0x408863d11a 0x408863d11a)) (.b (.b 0x408864111a 0x408864111a) 0x44031e))) 0xc9a049110)))))))))))) trivial (by decide +kernel)

def aS72 := mk 32 18 0x22e7318a5aa29825e771da751926418e5315e350d23709a2408a12046010020 0x46ef 0x318ce 0 0
def a72 : Dead 32 3 false aS72 :=
  dead_of_mk (R := [aS24, aS18]) (t := (.n 13 [12,17,11,16] [0x43831a,0x43831a] (.b (.b (.w (.b 0x868424500 0x1070a34312)) (.b 0x868428312 0x868828512)) (.b (.b 0x868628212 0x868a28412) (.n 8 [11,12,16,17] [0x868428510,0x870428510,0x868424510,0x870424510] (.w (.b (.n 15 [11,12,16,17,18] [0x1478434214,0x1478438214,0x1478434212,0x1478438212] (.b (.w 0xc9a219006) (.b (.n 18 [4] [] (.b (.w 0xc9c022100) (.b (.r 0 false 0x3232310af4aa0b3a1ae08c40) 0xc9c022100))) 0xc9a219006))) (.n 15 [11,12,16,17,18,19] [0x1478434214,0x1478438214,0x1478434212,0x1478438212] (.b (.b (.w 0xca2219006) (.b 0xc92019106 0xc92019106)) (.b (.b 0xc9a019106 0xc9a019106) (.r 1 false 0x8b0f05948f526723350e08c40))))))))))) ⟨a24, a18, trivial⟩ (by decide +kernel)

def aS73 := mk 32 19 0x20e7b60c8adeb929ea5a548819e649505395c368d8258942304a12046010020 0x18c6f 0x7838e 0 0
def a73 : Dead 32 3 false aS73 :=
  dead_of_mk (R := [aS50, aS24]) (t := (.n 12 [7,8,9,17,18] [] (.b (.b (.b (.b (.b (.w (.b 0x860414500 (.n 13 [7,8,9,17,18,19,20] [0x407861d104,0x4078621104,0x4078625104,0xc8a03d104,0xc9203d104] (.b (.b (.w 0xcaa03d104) (.b 0x868414500 0x10d1060814900)) (.b (.b 0x868414500 0x10d1060814900) (.n 19 [14,4] [0x64c220] (.b (.w 0x195206221880a) (.b 0x650226 0x195206221880a)))))))) (.b 0x430314 0x86082c514)) (.b (.b 0x430316 0x860a2c414) 0x1060a2820a)) (.b (.b (.b 0x430316 0x860a2c414) (.r 0 false 0x4a307b9ac5a928398a418820)) 0x430316)) (.b (.b (.b (.b 0x430314 0x86082c514) 0x430314) (.r 0 false 0x46507b9ac52d09398a418820)) 0x106062830a)) (.b (.b (.b (.b (.b (.n 13 [8,9,17,18,7] [0x4078621104,0x4078625104,0xc8a03d104,0xc9203d104] (.b (.w 0xc9a03d104) (.b (.n 7 [14,4] [0x8460612000] (.b (.b 0x8460612000 0x8460612000) (.n 4 [8,9,17,18] [0x414308,0x414308] (.b (.b (.w (.b 0x414308 0x850a14408)) (.b 0x414308 0x858a14408)) (.b (.b 0x414308 0x850a14408) (.r 1 false 0x4a307b9ac5a928398a418820)))))) 0xc9a03d104))) (.n 13 [8,9,17,18,7,19] [0x4078621104,0x4078625104,0xc8a03d104,0xc9203d104] (.b (.b (.w 0xca203d104) (.b 0x868414500 0x447861d004)) (.b (.b 0xc9a23d004 0xc9a23d004) (.n 19 [14,4] [0x64c220] (.b (.w (.b 0x898a0c202 0x1098a1c202)) (.b 0x44c30e (.n 8 [20,4,14] [0x32810c0850e1820a] (.b (.b (.w (.b 0x1081018608302 0x109842050e)) (.b 0x898820506 0x109842050e)) (.b (.b 0x420302 0x84040c302) (.n 4 [9,17,18] [0x414308,0xc92021102,0x850814508] (.b 0x414308 0x858a14408)))))))))))) 0x86082c514) 0x860a2c414) 0x860a2c414) 0x86082c514)))) ⟨a50, a24, trivial⟩ (by decide +kernel)

def aS74 := mk 32 21 0x24f931e97a28699a4649505396448920478dc368d8258942304a12046010020 0x4807f 0x1f038e 0 0
def a74 : Dead 32 3 false aS74 :=
  dead_of_mk (R := [aS63]) (t := (.n 12 [8,9,16,17,19,20,7] [0x4090621102,0x4090625102,0x4090641102,0x4090645102,0xc9a049102,0xca2049102] (.b (.w 0xcaa049102) (.b (.r 0 false 0x149ca307b9ac5a928398a418820) 0xcaa049102)))) ⟨a63, trivial⟩ (by decide +kernel)

def aS75 := mk 32 20 0x24d7b66c831896a206799c649505396649122468d8358942304a12046010020 0x307f 0xfc38e 0 0
def a75 : Dead 32 3 false aS75 :=
  dead_of_mk (R := [aS51]) (t := (.n 8 [10,11] [] (.b (.b (.w (.b 0x84060c204 0x840a0c404)) (.b 0x804061e106 (.r 0 false 0x149ca307b9ac5a928398a418820))) (.b (.b 0x804061e106 (.r 0 false 0x149ca307b9ac52d28398a418820)) 0x420304)))) ⟨a51, trivial⟩ (by decide +kernel)

def aS76 := mk 32 21 0x28d935ed9b20c62606799c649505396649122468d8358942304a12046010020 0x307f 0x1fc38e 0 0
def a76 : Dead 32 3 false aS76 :=
  dead_of_mk (R := []) (t := (.n 9 [10,11] [] (.b (.b (.w 0x1952069015100) (.b 0x804861e106 0x1952069015100)) (.b (.b 0x804861e106 0x1952069015100) 0x424304)))) trivial (by decide +kernel)

def aS77 := mk 32 17 0x735aa6296a825e9821a879d8759d0539544491a380982304a12046010020 0x27b7 0x478e 0 0
def a77 : Dead 32 3 false aS77 :=
  dead_of_mk (R := [aS70]) (t := (.n 16 [3,14] [0x440300,0x638210] (.b 0x848061a000 (.r 0 false 0x2307b9ac5a928398a418820)))) ⟨a70, trivial⟩ (by decide +kernel)

def aS78 := mk 32 18 0x8b60d8b1c9625a8819e649925414e5891c368d8258942304a12046010020 0x2326f 0x3838e 0 0
def a78 : Dead 32 3 false aS78 :=
  dead_of_mk (R := [aS23, aS38, aS39]) (t := (.n 14 [8,16,7,15] [0x147043420a,0x147043420c] (.b (.b (.w (.b (.n 4 [7,8,15,16,18] [0x808861e106,0x868414508,0x808863e106,0x868418508] (.b (.w 0xc9c446106) (.b (.n 18 [10,11] [] (.b (.b (.w 0xc9c03a118) (.b 0x8474030314 0x8474030314)) (.b (.b 0x8474030316 0x8474030316) (.n 8 [10,11] [] (.b (.b (.w (.b 0x840a0c204 0x412448902030e)) (.b 0x848c02030e (.r 0 false 0x9ca307b9ac5a928398a418820))) (.b (.b 0x848c02030e (.r 0 false 0x9ca307b9ac52d28398a418820)) 0x42c314)))))) 0xc9c446106))) (.n 4 [7,8,15,16,18,19] [0x808861e106,0x868414508,0x808863e106,0x868418508] (.b (.b (.w 0xca4446106) (.b 0xc94246006 0xc94246006)) (.b (.b 0xc9c246006 0xc9c246006) (.r 1 false 0x41d307b9ac5aa339188518820)))))) (.b 0x43830c 0x870a1840a)) (.b (.b 0x43830a 0x87081850a) (.n 7 [4,10,11] [] (.b (.b (.b (.w (.b 0x838a0c204 0x1048a1c304)) (.b 0x42430e 0x104861c302)) (.b (.b 0x42430e 0x104861c302) 0x848a1c404)) (.b (.b (.b 0x838a0c204 0x1038408502) (.r 2 false 0x2307b9ac5a928398a418820)) (.r 2 false 0x2307b9ac52d28398a418820)))))))) ⟨a23, a38, a39, trivial⟩ (by decide +kernel)

def aS79 := mk 32 17 0x82d6a6a5897a1c881d4649906394c5791a45914380922408a12046010020 0x10777 0xf8ce 0 0
def a79 : Dead 32 3 false aS79 :=
  dead_of_mk (R := [aS19]) (t := (.n 15 [] [] (.w (.b 0x807863a102 (.n 14 [17,18] [0x878638302,0x878638302] (.w (.w (.b 0x10f1470808502 (.n 13 [17,18,19,20,21] [] (.b (.b (.b (.b (.b (.w 0xcb2025110) (.b 0x870a34402 0xcb2025110)) (.b (.b 0x870a34402 0xcb2025110) 0x870634202)) (.b (.b (.b 0x870a34402 0xcb2025110) 0x870634202) 0x870634202)) (.b (.b (.b (.b 0x43c31a 0xcb2025110) (.r 0 false 0x2b49ca307b9ac5a928398a418820)) (.r 0 false 0x2959ca307b9ac5a928398a418820)) (.r 0 false 0x275a4a307b9ac5a928398a418820))) (.b (.b (.b (.b (.b 0x43c31a 0xcb2025110) (.r 0 false 0x2b49c6507b9ac5a928398a418820)) (.r 0 false 0x2959c6507b9ac5a928398a418820)) (.r 0 false 0x275a46507b9ac5a928398a418820)) 0x43c31a))))))))))) ⟨a19, trivial⟩ (by decide +kernel)

def aS80 := mk 32 18 0x8c1cd8b1aa6296a825e9821a862105395444920368d82304a12046010020 0x13733 0x2478e 0 0
def a80 : Dead 32 3 false aS80 :=
  dead_of_mk (R := [aS15]) (t := (.n 2 [6,11,15] [0x618200,0x4052220304] (.b (.w 0xc94212000) (.b (.n 3 [6,15,11] [0x618200,0xc5c012100] (.b (.b 0xc5c012100 0xc5c012100) (.n 15 [17,7,14] [0x644204] (.b (.b (.w (.b 0x878414300 0x878814500)) (.b 0x878414300 0x878814500)) (.b (.b 0x878434318 0x878834518) (.n 17 [6,11] [] (.b (.b (.w (.b 0x4c82434316 0x4c82434316)) (.b 0x444306 0x1088a0c202)) (.b (.b 0x4c82434316 0x4c82434316) (.n 11 [14,7] [0x434316] (.b (.b 0x858414300 0x858814500) (.r 0 true 0x8568c293ba065a22a03d82))))))))))) 0xc94212000)))) ⟨a15, trivial⟩ (by decide +kernel)

def aS81 := mk 32 18 0x735ec72dea62569799c649505396248112468d8358942304a12046010020 0xc27f 0x3c38e 0 0
def a81 : Dead 32 3 false aS81 :=
  dead_of_mk (R := [aS58]) (t := (.n 12 [7,8,16,17] [0x860a14408,0x860a14408,0x860814508,0x860814508] (.b (.n 11 [7,8,16,17] [0x858a14408,0x858a14408,0x858814508,0x858814508] (.b (.n 10 [7,8,16,17] [] (.b (.b (.b (.b (.w (.b 0x850410500 (.n 13 [7,8,16,17,18,19] [0x847861e006,0x8478622006,0xc8423e006,0xc8c23e006] (.b (.b (.w 0xca423e006) (.b 0x868410500 0x10d1050810900)) (.b (.b 0x868410500 0x10d1050810900) (.n 18 [] [] (.w 0x194206a22c808))))))) (.b 0x850414308 0x850814508)) (.b (.b 0x850414308 0x850814508) 0x850414308)) (.b (.b (.b 0x850614208 0x850a14408) (.r 0 false 0x2307b9ac5a928398a418820)) (.r 0 false 0x2117b9ac5a928398a418820))) (.b (.b (.b (.b 0x850614208 0x850a14408) (.r 0 false 0x2307b9ac5a927418a418820)) (.r 0 false 0x2117b9ac5a927418a418820)) 0x850614208))) 0xc92025102)) 0xc92025102))) ⟨a58, trivial⟩ (by decide +kernel)

def aS82 := mk 32 20 0x8b66c9320c8ae4a819e671925414e59122468d8358942304a12046010020 0x6107f 0xfc38e 0 0
def a82 : Dead 32 3 false aS82 :=
  dead_of_mk (R := []) (t := (.n 16 [10,13,11] [0x448320,0x640206] (.b (.w 0x1942061015100) (.b (.n 10 [19,7,8,9,14,15] [0x64c224] (.b (.b (.b (.b (.b (.w (.b 0x850418500 0x10a0830414700)) (.b 0x850414500 0x10c1050814900)) (.b (.b 0x850414500 0x10c1050814900) 0x1050a1820a)) (.b (.b (.b 0x850418500 0x849404031c) 0x849404031c) 0x849404031e)) (.b (.b (.b (.b 0x850418500 0x849404031c) 0x849404031c) 0x849404031e) 0x105041850a)) (.b (.b (.b (.b (.b 0x850418500 0x849404031c) 0x849404031c) 0x849404031e) 0x105041850a) 0x105041850a))) 0x1942061015100)))) trivial (by decide +kernel)

def aS83 := mk 32 19 0x8b64c8322b92989819e671925414e59122468d8358942304a12046010020 0x6107f 0x7c38e 0 0
def a83 : Dead 32 3 false aS83 :=
  dead_of_mk (R := [aS25]) (t := (.n 9 [10,13,11] [0x448312,0x624206] (.b (.w (.b 0x84860c204 0x848a0c404)) (.b (.n 10 [16,7,8,14,15] [0x448320] (.b (.b (.b (.b (.w (.b 0x850418500 0x10a0830414700)) (.b 0x850414500 0x849402430e)) (.b (.b 0x850414500 0x849402430e) 0x1050a1820a)) (.b (.b (.b 0x850418500 0x849402430e) 0x849402430e) 0x849402430e)) (.b (.b (.b (.b 0x850418500 0x8494024310) 0x8494024310) 0x8494024310) 0x105041850a))) (.n 16 [10,13,19,11] [0x448320,0x640206,0xc98430300] (.b (.w (.b 0x88060c204 0x880a0c404)) (.b 0x440312 (.n 13 [7,8,14,15] [] (.b (.b (.b (.b (.w (.b 0x868418500 0x10d0830414700)) (.b 0x868414500 0x1932069015100)) (.b (.b 0x868414500 0x1932069015100) 0x1068a1820a)) (.b (.b (.b 0x868418500 0x1942069019100) (.r 0 false 0x149ca307b9ac5a928398a418820)) (.r 0 false 0x149ca3073dac5a928398a418820))) (.b (.b (.b (.b 0x868418500 0x1942069019100) (.r 0 false 0x149ca307b9ac5a927418a418820)) (.r 0 false 0x149ca3073dac5a927418a418820)) 0x106841850a)))))))))) ⟨a25, trivial⟩ (by decide +kernel)

def aS84 := mk 32 21 0x93e4c7a68699a4649505396448920478dc368d8258942304a12046010020 0x4807f 0x1f038e 0 0
def a84 : Dead 32 3 false aS84 :=
  dead_of_mk (R := [aS63]) (t := (.n 12 [9,16,17,19,20,7,8] [0x43c318,0x4090641102,0x4090645102,0xc9a049102,0xca2049102] (.b (.b (.w 0xcaa049102) (.b 0x449061d002 0x449061d002)) (.b (.b 0x4490621002 0x4490621002) (.r 0 false 0x149ca3062d4f73507498a410c20))))) ⟨a63, trivial⟩ (by decide +kernel)

def aS85 := mk 32 18 0x8b1e9625c86210649505396248112478dc368d8258942304a12046010020 0x133f 0x3038e 0 0
def a85 : Dead 32 3 false aS85 :=
  dead_of_mk (R := []) (t := (.n 17 [10,11,15,6,13,14] [0x1488424204,0x1488424204,0x444312] (.b (.b (.b (.w (.b 0x4c6061920a 0x4c6061920a)) (.b 0x4c6061920a 0x4c6061920a)) (.b (.b 0x4c6061920a 0x4c6061920a) 0x4c6061920a)) (.b (.b (.b 0x444302 0x108840c502) 0x444310) (.n 6 [7,16] [0x41830a,0x418308] (.b 0x418308 (.n 14 [7,18,16] [0xc7263120a,0xc7263120c] (.b (.w 0xc9a021102) (.b (.n 16 [13,15,10,11] [0x43831a,0x63c21c] (.b (.b (.w 0xc9a231008) (.b 0x4060629108 0x4060629108)) (.b (.b 0x406062d108 0x406062d108) (.n 15 [7,18] [0xc7a63120a] (.b (.w 0xc9a025102) (.b (.n 18 [13,10,11] [0x43c31a] (.b (.b (.w 0xc9a23100c) (.b 0x406062910c 0x406062910c)) (.b (.b 0x406062d10c 0x406062d10c) 0x42c314))) 0xc9a025102)))))) 0xc9a021102))))))))) trivial (by decide +kernel)

def aS86 := mk 32 20 0x93a6d9324b9aa26819e64950539664911c368d8258942304a12046010020 0xc007f 0xf838e 0 0
def a86 : Dead 32 3 false aS86 :=
  dead_of_mk (R := [aS61, aS64]) (t := (.n 11 [7,8,9,15,16,17] [] (.b (.b (.b (.b (.b (.b (.w (.b 0x858418500 0x10b0830414700)) (.b 0x858414500 (.r 0 false 0x149ca307b9ac5a928398a418820))) (.b (.b 0x858414500 (.r 0 false 0x149ca117b9ac5a928398a418820)) 0x1058a1820a)) (.b (.b (.b 0x858414500 (.r 0 false 0x149c9f1839ac5a928398a418820)) 0x1058a1820a) 0x1058a1820a)) (.b (.b (.b (.b 0x858418500 (.r 0 false 0x149c9283b9ac5aa30794c418820)) (.r 1 false 0x9ca307b9ac5a928398a418820)) (.r 1 false 0x9ca117b9ac5a928398a418820)) (.r 1 false 0x9c9f1839ac5a928398a418820))) (.b (.b (.b (.b (.b 0x858418500 (.r 0 false 0x149c9093b9ac5aa30794c418820)) (.r 1 false 0x9ca307b9ac5a909398a418820)) (.r 1 false 0x9ca117b9ac5a909398a418820)) (.r 1 false 0x9c9f1839ac5a909398a418820)) 0x105841850a)) (.b (.b (.b (.b (.b (.b 0x858418500 (.r 0 false 0x149c8e9439ac5aa30794c418820)) (.r 1 false 0x9ca307b9ac5a8e9418a418820)) (.r 1 false 0x9ca117b9ac5a8e9418a418820)) (.r 1 false 0x9c9f1839ac5a8e9418a418820)) 0x105841850a) 0x105841850a)))) ⟨a61, a64, trivial⟩ (by decide +kernel)

def aS87 := mk 32 20 0x8ba2c6258889a0679925414e599244891c368d8258942304a12046010020 0x2107f 0xf838e 0 0
def a87 : Dead 32 3 false aS87 :=
  dead_of_mk (R := [aS49]) (t := (.n 14 [8,9,15,16,18,19,7] [0x4088621102,0x4088625102,0x408863d102,0x4088641102,0xc92045102,0xc9a045102] (.b (.w 0xca2045102) (.b (.n 7 [13,10,11] [0x43831a] (.b (.b (.w 0xca403a100) (.b 0x847062a000 0x847062a000)) (.b (.b 0x847062e000 0x847062e000) (.r 0 false 0x9ca307b9ac5a928398a418820)))) 0xca2045102)))) ⟨a49, trivial⟩ (by decide +kernel)

def aS88 := mk 32 22 0xab64d6a6a6a1a6649505396448920478dc368d8258942304a12046010020 0x207f 0x3f038e 0 0
set_option maxHeartbeats 4000000 in
def a88 : Dead 32 3 false aS88 :=
  dead_of_mk (R := [aS55, aS56, aS57]) (t := (.n 14 [7,8,9,16,17,18,19,20,21] [] (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w (.b 0x870418500 0x10e0830414700))) (.w (.b 0x43831a 0x1070a3420a))) (.b (.w (.b 0x870414500 0x10e0828410700)) 0x147043420c)) (.b (.b (.w (.b 0x870414500 0x10e0828410700)) 0x147043420c) (.b (.b 0x43830c 0x1070a1820a) 0x43830c))) (.b (.b (.b (.w (.b 0x43831a 0x1070a3420c)) 0x43831a) (.b (.b 0x43831a 0x1070a3420a) 0x43831a)) (.b (.b (.b 0x43831a 0x1070a3420a) 0x43831a) 0x107063430c))) (.b (.b (.b (.b (.w (.b 0x870418500 0x10e0830414700)) (.b 0x43831a 0x1070a3420a)) (.b (.b 0x870414500 (.r 0 false 0x5ab49ca307b9ac5a928398a418820)) 0x107063430c)) (.b (.b (.b 0x870414500 (.r 0 false 0x5ab3a4a307b9ac5a928398a418820)) 0x107063430c) 0x1070a1820a)) 0x1470434208)) (.b (.b (.b (.b (.b (.w (.b 0x870418500 0x10e0830414700)) (.b 0x43831a 0x1070a3420a)) (.b (.b 0x870414500 (.r 0 false 0x5ab49ca117b9ac5a928398a418820)) 0x107063430c)) (.b (.b (.b 0x870414500 (.r 0 false 0x5ab3a4a117b9ac5a928398a418820)) 0x107063430c) 0x1070a1820a)) 0x1470434208) (.b (.b (.b (.b (.b 0x438308 0x1070418508) 0x1070a3420a) 0x1070414508) 0x1070414508) 0x438308))) (.b (.b (.b (.b (.b (.b (.w (.b 0x43831a 0x1070a3420c)) 0x43831a) (.b (.b 0x43831a 0x1070a34208) 0x43831a)) (.b (.b (.b 0x43831a 0x1070a34208) 0x43831a) 0x107063430c)) 0x43831a) (.b (.b (.b (.b (.b 0x43831a 0x1070a3420c) 0x43831a) (.r 1 false 0x2b49ca307b9ac5a928398a418820)) (.r 1 false 0x2b3a4a307b9ac5a928398a418820)) 0x43831a)) (.b (.b (.b (.b (.b (.b 0x43831a 0x1070a3420c) 0x43831a) (.r 1 false 0x2b49ca117b9ac5a928398a418820)) (.r 1 false 0x2b3a4a117b9ac5a928398a418820)) 0x43831a) 0x1070a3420c))) (.b (.b (.b (.b (.b (.b (.b (.w (.b 0x870418500 0x10e0830410700)) (.b 0x43831a 0x1070a34208)) (.b (.b 0x870410500 (.r 0 false 0x5ab49a5077b9ac5aa518188518820)) 0x107063430c)) (.b (.b (.b 0x870410500 (.r 0 false 0x5ab3a25077b9ac5aa518188518820)) 0x107063430c) 0x1070a18208)) (.b (.b (.b (.b 0x43831a 0x1070a3420c) 0x43831a) (.r 1 false 0x2b49a5077b9ac5aa518188518820)) (.r 1 false 0x2b3a25077b9ac5aa518188518820))) (.b (.b (.b (.b (.b 0x870418500 (.r 0 false 0x59283ca307b9ac5aab4994c418820)) (.r 1 false 0x251825077b9ac5aab4990c518820)) (.r 2 false 0x2b49ca307b9ac5a928398a418820)) (.r 2 false 0x2b3a4a307b9ac5a928398a418820)) 0x1070a3420c)) (.b (.b (.b (.b (.b (.b 0x870418500 (.r 0 false 0x59283ca117b9ac5aab4994c418820)) (.r 1 false 0x2508a5077b9ac5aab4990c518820)) (.r 2 false 0x2b49ca117b9ac5a928398a418820)) (.r 2 false 0x2b3a4a117b9ac5a928398a418820)) 0x1070a3420c) 0x1070418508)) 0x147043420a)) (.b (.b (.b (.b (.b (.b (.b (.b (.w (.b 0x870418500 0x10e0830410700)) (.b 0x43831a 0x1070a34208)) (.b (.b 0x870410500 (.r 0 false 0x5ab49a4e87b9ac5aa518188518820)) 0x107063430c)) (.b (.b (.b 0x870410500 (.r 0 false 0x5ab3a24e87b9ac5aa518188518820)) 0x107063430c) 0x1070a18208)) (.b (.b (.b (.b 0x43831a 0x1070a3420c) 0x43831a) (.r 1 false 0x2b49a4e87b9ac5aa518188518820)) (.r 1 false 0x2b3a24e87b9ac5aa518188518820))) (.b (.b (.b (.b (.b 0x870418500 (.r 0 false 0x592744a307b9ac5aab4994c418820)) (.r 1 false 0x251824e87b9ac5aab4990c518820)) (.r 2 false 0x2b49ca307b9ac5a927418a418820)) (.r 2 false 0x2b3a4a307b9ac5a927418a418820)) 0x1070a3420c)) (.b (.b (.b (.b (.b (.b 0x870418500 (.r 0 false 0x592744a117b9ac5aab4994c418820)) (.r 1 false 0x2508a4e87b9ac5aab4990c518820)) (.r 2 false 0x2b49ca117b9ac5a927418a418820)) (.r 2 false 0x2b3a4a117b9ac5a927418a418820)) 0x1070a3420c) 0x1070418508)) 0x147043420a) (.b (.b (.b (.b (.b (.b (.b (.b 0x43830a 0x107041850a) 0x107063430a) 0x1070a14208) 0x1070a14208) 0x1070a3420c) 0x107041850a) 0x107041850a) 0x43830a))))) ⟨a55, a56, a57, trivial⟩ (by decide +kernel)

def aS89 := mk 32 23 0xb36ad936a6a1a6649505396448920478dc368d8258942304a12046010020 0x207f 0x7f038e 0 0
def a89 : Dead 32 3 false aS89 :=
  dead_of_mk (R := []) (t := (.n 22 [14,15,10,11,12] [0x14b080c302,0x14b080c302] (.b (.b (.b (.w 0x1972069015100) (.w 0x1972069015100)) (.b (.w 0x1972069015100) 0x14b0808302)) (.b (.b (.w 0x1972069015100) 0x14b0808302) 0x14b0808302)))) trivial (by decide +kernel)

def aS90 := mk 32 18 0x1cd831ec82dcb7a9e671925414e58920468d8358942304a12046010020 0x1c07f 0x3c38e 0 0
def a90 : Dead 32 3 false aS90 :=
  dead_of_mk (R := [aS47, aS59]) (t := (.n 17 [11,12,10,13] [0x42c308,0x430308] (.b (.b (.w 0xc9421a008) (.w 0xc9421a008)) (.b (.w 0xc9421a008) (.b (.n 13 [7,8,9] [] (.b (.b (.b (.b 0x868414500 (.n 11 [18,7,8,9] [0x64821c] (.b (.b (.b (.b 0x858414500 0x10d1058814900) (.r 0 false 0x4a307b9ac5a928398a418820)) (.r 0 false 0x4a307b9ac5a909398a418820)) (.r 0 false 0x4a307b9ac5a8e9418a418820)))) (.r 1 false 0x2307b9ac5a928398a418820)) (.r 1 false 0x2307b9ac5a909398a418820)) (.r 1 false 0x2307b9ac5a8e9418a418820))) 0xc9421a008))))) ⟨a47, a59, trivial⟩ (by decide +kernel)

def aS91 := mk 32 16 0x1ac6296a71da751926418e5315e46116470d4368922408a12046010020 0x24ff 0x98ce 0 0
def a91 : Dead 32 3 false aS91 :=
  dead_of_mk (R := []) (t := (.n 12 [8,9,14] [0x434310,0x434312,0x63821a] (.b 0x430316 0xc84036100))) trivial (by decide +kernel)

def aS92 := mk 32 17 0x20d6b18a5aa097a5c769d4649906394c570d4348da2408a12046010020 0x26ef 0x198ce 0 0
def a92 : Dead 32 3 false aS92 :=
  dead_of_mk (R := [aS22]) (t := (.n 4 [11,12,15,16] [] (.b (.b (.b (.b (.w (.w (.b 0x848810500 0x10d1048810900))) (.w (.b 0x850810500 0x1050a24208))) (.b (.w (.b 0x850810500 0x1050a24208)) (.b 0x424308 0x850624208))) (.b (.b (.w (.b 0x848810500 0x1050a24308)) (.b 0x434308 (.n 12 [8,14] [0x868428510,0x1470434214] (.b 0x806062e102 (.n 16 [8,14,18] [0x868424510,0x1470434212,0xc90614208] (.b 0x440318 (.n 8 [11,15,17] [0xc5c00a102,0xc7c00a102] (.b (.w 0xca400a102) (.b (.n 17 [18,19,14] [0xc9402210a,0xc9c02210a] (.b (.w 0xca4021f0a) (.b (.n 14 [11,15] [0x870a28412,0x870828512] (.b (.r 0 false 0x94e0f89da8290cc5b94910460) 0xca2219006)) 0xca4021f0a))) 0xca400a102))))))))) (.b (.b 0xc8400a102 0xc8400a102) 0x850a24408))) (.b (.b (.b (.w (.b 0x848810500 0x1050a24308)) (.b 0xc6400a102 0xc6400a102)) (.b (.b 0x868810500 0xc6400a102) 0x850a24408)) (.b (.b (.b 0x848810500 0x850624308) 0x1050624308) 0x1050624308))))) ⟨a22, trivial⟩ (by decide +kernel)

def aS93 := mk 32 17 0x20e7b60c7adea5a568819e649505395c368d8258942304a12046010020 0x1886f 0x1838e 0 0
def a93 : Dead 32 3 false aS93 :=
  dead_of_mk (R := []) (t := (.n 10 [8,9,7] [0x42c314,0x42c314] (.b (.w (.b 0x850414500 0x85862830a)) (.b 0x42c314 0x105862830a)))) trivial (by decide +kernel)

def aS94 := mk 32 20 0x22e8b18989a0679925414e599244891c368d8258942304a12046010020 0x2107f 0xf838e 0 0
def a94 : Dead 32 3 false aS94 :=
  dead_of_mk (R := [aS38]) (t := (.n 9 [10,11,14,13] [0x430314,0x430316,0x638218] (.b (.w 0xca4032100) (.b (.n 14 [15,16,18,19,7,8] [0x408863d102,0x4088641102,0xc92045102,0xc9a045102] (.b (.b (.w 0xca2045102) (.b 0x448861d002 0x448861d002)) (.b (.b 0x4488621002 0x4488621002) (.n 13 [7,8,15,16,18,19] [0x61c206,0x620206] (.b (.b (.b (.b (.w (.b 0x868410500 (.n 15 [10,11] [] (.b (.b (.w 0x196206a23080c) (.w 0x196206a23080c)) (.b (.w 0x196206a23080c) 0xc7860c204))))) (.b 0x868418308 0x868818508)) (.b (.b 0x868418308 0x868818508) 0x868418308)) (.b (.b (.b 0x868618208 0x868a18408) (.r 0 false 0x9ca307b9ac5a928398a418820)) (.r 0 false 0x94e307b9ac5a928398a418820))) (.b (.b (.b (.b 0x868618208 0x868a18408) (.r 0 false 0x9ca2f839ac5a928398a418820)) (.r 0 false 0x94e2f839ac5a928398a418820)) 0x868618208)))))) 0xca4032100)))) ⟨a38, trivial⟩ (by decide +kernel)

def aS95 := mk 32 19 0x20d82d695a206799c649505396448920468d8358942304a12046010020 0x1087f 0x7c38e 0 0
def a95 : Dead 32 3 false aS95 :=
  dead_of_mk (R := []) (t := (.n 9 [10,13,12] [0x624204,0x4080625102] (.b (.w (.b 0x84840c304 0x84880c504)) (.b 0x424310 (.n 8 [10,12,13,19] [0x620204,0x424310,0x880424510,0xc98414300] (.w (.b 0x84040c304 0x84080c504))))))) trivial (by decide +kernel)

def aS96 := mk 32 17 0x20f7b18a5a9e771da751926418e5315e370d4368922408a12046010020 0x84ef 0x118ce 0 0
def a96 : Dead 32 3 false aS96 :=
  dead_of_mk (R := []) (t := (.n 12 [8,9,4,13] [0x1460418206,0x1460418206] (.b (.b (.w (.b 0x860618204 0x860a18404)) (.b 0x430306 0x86060c202)) (.b (.b 0x860618204 0x860a18404) (.n 9 [11,16] [] (.b (.b (.w (.b 0x878824500 0x1078a28212)) (.b 0x424310 (.n 8 [11,16,17] [0x850424510,0x424310,0x424310] (.w (.b 0x424310 0x878a24410))))) (.b (.b 0x428312 0x878628212) 0x878a28412))))))) trivial (by decide +kernel)

def aS97 := mk 32 21 0x28c9b20c9ae06799c649505396649122468d8358942304a12046010020 0x8107f 0x1fc38e 0 0
def a97 : Dead 32 3 false aS97 :=
  dead_of_mk (R := []) (t := (.n 16 [11,13,10] [0x44c320,0x640206] (.b (.w 0x1952061015100) (.b (.n 10 [14,15,20,7,8,9,17,18] [0x44031c,0x44031e,0x650220] (.b (.b (.b (.b (.b (.w (.b 0x850414500 0x10a0828410700)) (.b 0x850414500 0x10c1050814900)) (.b (.b 0x850414500 0x10c1050814900) 0x1050414508)) (.b (.b (.b 0x850410500 0x8098646120) 0x8098646120) 0x809864a120)) (.b (.b (.b (.b 0x850410500 0x8098646120) 0x8098646120) 0x809864a120) 0x1050a14208)) (.b (.b (.b (.b (.b 0x850410500 0x8098646120) 0x8098646120) 0x809864a120) 0x1050a14208) 0x1050a14208))) 0x1952061015100)))) trivial (by decide +kernel)

def aS98 := mk 32 18 0x20e7b60c8adeb7a969819e649505395c368d8258942304a12046010020 0x1886f 0x3838e 0 0
def a98 : Dead 32 3 false aS98 :=
  dead_of_mk (R := [aS73]) (t := (.n 10 [9,17,7,8] [0x42c314,0x42c314] (.b (.b (.w (.b 0x850414500 0x1058a2830a)) (.b 0x42c314 (.r 0 false 0x4a307b9ac5a928398a418820))) (.b (.b 0x42c314 (.r 0 false 0x4a307b9ac5a927418a418820)) 0x858a2840a)))) ⟨a73, trivial⟩ (by decide +kernel)

def aS99 := mk 32 21 0x28b8ad6989a0679925414e5a1264911c368d8258942304a12046010020 0x87f 0x1f838e 0 0
set_option maxHeartbeats 4000000 in
def a99 : Dead 32 3 false aS99 :=
  dead_of_mk (R := [aS68, aS67, aS66]) (t := (.n 10 [7,8,9,15,16,17,18,19,20] [] (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w (.b 0x850418500 0x10a0830414700))) (.w (.b 0x850418500 0x10a0830414700))) (.b (.w (.b 0x850418500 0x10a0830414700)) 0x858a28208)) (.b (.b (.w (.b 0x850418500 0x10a0830414700)) 0x858a28208) (.b (.b 0x428308 0x1050418508) 0x428308))) (.b (.b (.b (.w (.b 0x850414500 0x10a0828410700)) 0x42c314) (.b (.b 0x850414500 0x1058a2830a) 0x42c314)) (.b (.b (.b 0x850414500 0x1058a2830a) 0x42c314) 0x1050414508))) (.b (.b (.b (.b (.w (.b 0x850414500 0x10a0828410700)) (.b 0x850414500 0x1058a2830a)) (.b (.b 0x850414500 (.r 0 false 0x2b49ca307b9ac5a928398a418820)) 0x1050414508)) (.b (.b (.b 0x850414500 (.r 0 false 0x2b494e307b9ac5a928398a418820)) 0x1050414508) 0x1050414508)) 0x858a2820c)) (.b (.b (.b (.b (.b (.w (.b 0x850414500 0x10a0828410700)) (.b 0x850414500 0x1058a2830a)) (.b (.b 0x850414500 (.r 0 false 0x2b49ca2f839ac5a928398a418820)) 0x1050414508)) (.b (.b (.b 0x850414500 (.r 0 false 0x2b494e2f839ac5a928398a418820)) 0x1050414508) 0x1050414508)) 0x858a2820c) (.b (.b (.b (.b (.b 0x42830c 0x1050a1820a) 0x1050a1820a) 0x1050a1820a) 0x1050a1820a) 0x42830c))) (.b (.b (.b (.b (.b (.b (.w (.b 0x850418500 0x10a0830410700)) 0x42c314) (.b (.b 0x850418500 0x1058a2830c) 0x42c314)) (.b (.b (.b 0x850418500 0x1058a2830c) 0x42c314) 0x1050418508)) 0x42c314) (.b (.b (.b (.b (.b 0x850410500 0x1058a28308) 0x42c314) (.r 1 false 0x149ca307b9ac5a928398a418820)) (.r 1 false 0x1494e307b9ac5a928398a418820)) 0x42c314)) (.b (.b (.b (.b (.b (.b 0x850410500 0x1058a28308) 0x42c314) (.r 1 false 0x149ca2f839ac5a928398a418820)) (.r 1 false 0x1494e2f839ac5a928398a418820)) 0x42c314) 0x1050a18208))) (.b (.b (.b (.b (.b (.b (.b (.w (.b 0x850418500 0x10a0830410700)) (.b 0x850418500 0x1058a2830c)) (.b (.b 0x850418500 (.r 0 false 0x2b49c9283b9ac5aa30794c418820)) 0x1050418508)) (.b (.b (.b 0x850418500 (.r 0 false 0x2b494d283b9ac5aa30794c418820)) 0x1050418508) 0x1050418508)) (.b (.b (.b (.b 0x850410500 0x1058a28308) 0x42c314) (.r 1 false 0x149c9283b9ac5aa30794c418820)) (.r 1 false 0x1494d283b9ac5aa30794c418820))) (.b (.b (.b (.b (.b 0x850410500 (.r 0 false 0x2a941e307b9ac5aa939188518820)) (.r 1 false 0x1183d283b9ac5aa939148618820)) (.r 2 false 0x149ca307b9ac5a928398a418820)) (.r 2 false 0x1494e307b9ac5a928398a418820)) 0x1050a18208)) (.b (.b (.b (.b (.b (.b 0x850410500 (.r 0 false 0x2a941e2f839ac5aa939188518820)) (.r 1 false 0x117c1283b9ac5aa939148618820)) (.r 2 false 0x149ca2f839ac5a928398a418820)) (.r 2 false 0x1494e2f839ac5a928398a418820)) 0x1050a18208) 0x1050a18208)) 0x858a2820a)) (.b (.b (.b (.b (.b (.b (.b (.b (.w (.b 0x850418500 0x10a0830410700)) (.b 0x850418500 0x1058a2830c)) (.b (.b 0x850418500 (.r 0 false 0x2b49c927439ac5aa30794c418820)) 0x1050418508)) (.b (.b (.b 0x850418500 (.r 0 false 0x2b494d27439ac5aa30794c418820)) 0x1050418508) 0x1050418508)) (.b (.b (.b (.b 0x850410500 0x1058a28308) 0x42c314) (.r 1 false 0x149c927439ac5aa30794c418820)) (.r 1 false 0x1494d27439ac5aa30794c418820))) (.b (.b (.b (.b (.b 0x850410500 (.r 0 false 0x2a93a2307b9ac5aa939188518820)) (.r 1 false 0x1183d27439ac5aa939148618820)) (.r 2 false 0x149ca307b9ac5a927418a418820)) (.r 2 false 0x1494e307b9ac5a927418a418820)) 0x1050a18208)) (.b (.b (.b (.b (.b (.b 0x850410500 (.r 0 false 0x2a93a22f839ac5aa939188518820)) (.r 1 false 0x117c127439ac5aa939148618820)) (.r 2 false 0x149ca2f839ac5a927418a418820)) (.r 2 false 0x1494e2f839ac5a927418a418820)) 0x1050a18208) 0x1050a18208)) 0x858a2820a) (.b (.b (.b (.b (.b (.b (.b (.b 0x42830a 0x105041850a) 0x105041850a) 0x105041850a) 0x105041850a) 0x1050a14208) 0x1050a14208) 0x1050a14208) 0x42830a))))) ⟨a68, a67, a66, trivial⟩ (by decide +kernel)

def aS100 := mk 32 21 0x24f9328699a4649505396448920478dc368d8258942304a12046010020 0x4007f 0x1f038e 0 0
def a100 : Dead 32 3 false aS100 :=
  dead_of_mk (R := [aS84, aS74]) (t := (.n 15 [16,17,19,20,7,8,9] [0x4090641102,0x4090645102,0xc9a049102,0xca2049102] (.b (.b (.b (.w 0xcaa049102) (.b (.r 0 false 0x149ca307b9ac5a928398a418820) 0xcaa049102)) (.b (.b (.r 0 false 0x149ca307b9ac5a909398a418820) 0xcaa049102) (.r 1 false 0x149ca307b9ac5a928398a418820))) (.b (.b (.b (.r 0 false 0x149ca307b9ac5a8e9418a418820) 0xcaa049102) (.r 1 false 0x149ca307b9ac5a927418a418820)) (.r 1 false 0x149ca307b9ac5a907498a418820))))) ⟨a84, a74, trivial⟩ (by decide +kernel)

def aS101 := mk 32 22 0x2aba2e2b89a0679925414e5a1264911c368d8258942304a12046010020 0x87f 0x3f838e 0 0
def a101 : Dead 32 3 false aS101 :=
  dead_of_mk (R := []) (t := (.n 21 [10,12,13,14] [0x14a8808302,0x14a8808302] (.b (.b (.w 0x1962059015100) (.w 0x1962059015100)) (.b (.w 0x1962059015100) 0x654206)))) trivial (by decide +kernel)

def aS102 := mk 32 21 0x26f9ba6ca1a6649505396448920478dc368d8258942304a12046010020 0x8007f 0x1f038e 0 0
def a102 : Dead 32 3 false aS102 :=
  dead_of_mk (R := [aS69]) (t := (.n 20 [12,14,15,10,11,13] [0x63020c,0x63820c,0x63c20c] (.b (.b (.b (.w 0xcac01a100) (.w 0xcac01a100)) (.b (.w 0xcac01a100) (.b 0xc5421a000 0xc5421a000))) (.b (.b (.w 0xcac01a100) (.b 0xc5c21a000 0xc5c21a000)) (.b (.b 0xc6c21a000 0xc6c21a000) (.r 0 false 0x149ca307b9ac5a928398a418820)))))) ⟨a69, trivial⟩ (by decide +kernel)

def aS103 := mk 32 16 0x7b9ca6a9495a1c769d8749906394c55914470d03488a12046010020 0x47f3 0x8cce 0 0
def a103 : Dead 32 3 false aS103 :=
  dead_of_mk (R := []) (t := (.n 3 [12] [0x850a1c406] (.b 0xc7c21a006 0xc8402210a))) trivial (by decide +kernel)

def aS104 := mk 32 18 0x735ec72dea799c649505396248112468d8358942304a12046010020 0xc07f 0x3c38e 0 0
def a104 : Dead 32 3 false aS104 :=
  dead_of_mk (R := [aS81]) (t := (.n 9 [10,11,12,13] [] (.b (.b (.b (.b (.w (.b 0x424302 0x848408302)) (.b 0x84860c204 0x848a0c404)) (.b (.b 0x84860c204 0x848a0c404) 0x424306)) (.b (.b (.b 0x84840c304 0x84880c504) 0x438312) (.r 0 false 0x2307b9ac5a928398a418820))) (.b (.b (.b (.b 0x84840c304 0x84880c504) (.r 0 false 0x23073d8d52d28398a418820)) 0x870424302) 0x424304)))) ⟨a81, trivial⟩ (by decide +kernel)

def aS105 := mk 32 16 0x735ea6a5696a148799c649925414e568d8358942304a12046010020 0x266f 0xc38e 0 0
def a105 : Dead 32 3 false aS105 :=
  dead_of_mk (R := []) (t := (.n 11 [15,7] [0x62c214] (.b (.w (.b 0xc7400e104 0xc7400e104)) (.b 0x42c30a 0x85881850a)))) trivial (by decide +kernel)

def aS106 := mk 32 19 0x8b64c8ae4a819e671925414e59122468d8358942304a12046010020 0x6007f 0x7c38e 0 0
def a106 : Dead 32 3 false aS106 :=
  dead_of_mk (R := [aS82, aS83]) (t := (.n 12 [7,8,9,14,15,16] [] (.b (.b (.b (.b (.b (.b (.w (.b 0x860418500 0x10c0830414700)) (.b 0x860414500 (.r 0 false 0x9ca307b9ac5a928398a418820))) (.b (.b 0x860414500 (.r 0 false 0x9ca2f839ac5a928398a418820)) 0x1060a1820a)) (.b (.b (.b 0x860414500 (.r 0 false 0x9ca2e83dac5a928398a418820)) 0x1060a1820a) 0x1060a1820a)) (.b (.b (.b (.b 0x860418500 (.r 0 false 0x9ca2941dac5aa0f714c418820)) (.r 1 false 0x4a307b9ac5a928398a418820)) (.r 1 false 0x4a2f839ac5a928398a418820)) (.r 1 false 0x4a2e83dac5a928398a418820))) (.b (.b (.b (.b (.b 0x860418500 (.r 0 false 0x9ca2849dac5aa0f714c418820)) (.r 1 false 0x4a307b9ac5a909398a418820)) (.r 1 false 0x4a2f839ac5a909398a418820)) (.r 1 false 0x4a2e83dac5a909398a418820)) 0x106041850a)) (.b (.b (.b (.b (.b (.b 0x860418500 (.r 0 false 0x9ca274a1ac5aa0f714c418820)) (.r 1 false 0x4a307b9ac5a8e9418a418820)) (.r 1 false 0x4a2f839ac5a8e9418a418820)) (.r 1 false 0x4a2e83dac5a8e9418a418820)) 0x106041850a) 0x106041850a)))) ⟨a82, a83, trivial⟩ (by decide +kernel)

def aS107 := mk 32 19 0x8360b5a606799c649505396448920468d8358942304a12046010020 0x1087f 0x7c38e 0 0
def a107 : Dead 32 3 false aS107 :=
  dead_of_mk (R := []) (t := (.n 13 [9,14,15,17,18,7,8] [0x634216,0x4080639102,0x408063d102,0xc8a041102,0xc92041102] (.b (.b (.w 0xc9a041102) (.b 0x448061d002 0x448061d002)) (.b (.b 0x4480621002 0x4480621002) (.n 9 [10,12] [0x42c314] (.b (.w 0xc9c02e100) (.b (.n 8 [12,10] [0x620206] (.b (.w (.b 0x84060c204 0x840a0c404)) (.b 0x42030e (.n 7 [10,12,19] [0x42030e,0x61c206,0xc98434316] (.w (.b 0x83860c204 0x838a0c404)))))) 0xc9c02e100))))))) trivial (by decide +kernel)

def aS108 := mk 32 18 0x8b1e96258849505396248112478dc368d8258942304a12046010020 0x123f 0x3038e 0 0
def a108 : Dead 32 3 false aS108 :=
  dead_of_mk (R := [aS85]) (t := (.n 8 [10,11,15,6,13,14] [0x848a20204,0x848a20204,0x424310] (.b (.b (.b (.w (.b 0x424310 0x1048a20306)) (.b 0x424310 0x1048620302)) (.b (.b 0x424310 0x1048620302) 0x848a20406)) (.b (.b (.b 0x420302 0x104040c502) (.r 0 false 0x2307b9ac5a928398a418820)) (.r 0 false 0x2307b5cc5a928398a418820))))) ⟨a85, trivial⟩ (by decide +kernel)

def aS109 := mk 32 21 0x9be6ca1a6649505396448920478dc368d8258942304a12046010020 0x8007f 0x1f038e 0 0
def a109 : Dead 32 3 false aS109 :=
  dead_of_mk (R := []) (t := (.n 20 [12,15,10,11,13,14] [0x63020c,0x63c20c] (.b (.b (.b (.b (.w 0xcac01a100) (.w 0xcac01a100)) (.b (.w 0xcac01a100) (.b 0xc5421a000 0xc5421a000))) (.b (.b (.w 0xcac01a100) (.b 0xc5421a000 0xc5421a000)) (.b (.b 0xc5421a000 0xc5421a000) 0xc5421a000))) (.b (.b (.b (.w 0xcac01a100) (.b 0xc5c21a000 0xc5c21a000)) (.b (.b 0xc5c21a000 0xc5c21a000) 0xc5c21a000)) (.b (.b (.b 0xc6c21a000 0xc6c21a000) 0xc6c21a000) 0xc7421a000))))) trivial (by decide +kernel)

def aS110 := mk 32 20 0x93a4c92e26819e64950539664911c368d8258942304a12046010020 0x4007f 0xf838e 0 0
def a110 : Dead 32 3 false aS110 :=
  dead_of_mk (R := [aS86]) (t := (.n 19 [11,12,14,10,13] [0x62c208,0x630208,0x638208] (.b (.b (.w 0xca4012100) (.w 0xca4012100)) (.b (.w 0xca4012100) (.b (.r 0 false 0x9ca307b9ac5a928398a418820) 0xca4012100))))) ⟨a86, trivial⟩ (by decide +kernel)

def aS111 := mk 32 20 0x8ba2c89a0679925414e599244891c368d8258942304a12046010020 0x2007f 0xf838e 0 0
def a111 : Dead 32 3 false aS111 :=
  dead_of_mk (R := [aS94, aS87]) (t := (.n 12 [15,16,18,19,7,8,9] [0x408863d102,0x4088641102,0xc92045102,0xc9a045102] (.b (.b (.b (.w 0xca2045102) (.b (.r 0 false 0x9ca307b9ac5a928398a418820) 0xca2045102)) (.b (.b (.r 0 false 0x9ca307b9ac5a909398a418820) 0xca2045102) (.r 1 false 0x9ca307b9ac5a928398a418820))) (.b (.b (.b (.r 0 false 0x9ca307b9ac5a8e9418a418820) 0xca2045102) (.r 1 false 0x9ca307b9ac5a927418a418820)) (.r 1 false 0x9ca307b9ac5a907498a418820))))) ⟨a94, a87, trivial⟩ (by decide +kernel)

def aS112 := mk 32 20 0x9b20c62606799c649505396649122468d8358942304a12046010020 0x107f 0xfc38e 0 0
def a112 : Dead 32 3 false aS112 :=
  dead_of_mk (R := [aS76, aS75]) (t := (.n 13 [9,16,19,7,8,14,15,17,18] [0x624206,0x640206,0x64c206] (.b (.b (.b (.b (.b (.b (.w (.w (.b 0x868418500 0x10d0830414700))) (.w (.b 0x868418500 0x10d0830414700))) (.b (.w (.b 0x868418500 0x10d0830414700)) (.b 0x434308 0x1068418508))) (.b (.b (.w (.b 0x868414500 0x10d0828410700)) (.b 0x868414500 (.r 0 false 0x149ca307b9ac5a928398a418820))) (.b (.b 0x868414500 (.r 0 false 0x149c6507b9ac5a928398a418820)) 0x1068414508))) (.b (.b (.b (.w (.b 0x868414500 0x10d0828410700)) (.b 0x868414500 (.r 0 false 0x149ca3073dac5a928398a418820))) (.b (.b 0x868414500 (.r 0 false 0x149c65073dac5a928398a418820)) 0x1068414508)) (.b (.b (.b 0x43430c 0x1068a1820a) 0x1068a1820a) 0x1068a1820a))) (.b (.b (.b (.b (.w (.b 0x868418500 0x10d0830410700)) (.b 0x868418500 (.r 0 false 0x149ca2941dac5aa0f714c418820))) (.b (.b 0x868418500 (.r 0 false 0x149c64941dac5aa0f714c418820)) 0x1068418508)) (.b (.b (.b 0x868410500 (.r 0 false 0x144a0f07b9ac5aa728988518820)) (.r 1 false 0x9ca307b9ac5a928398a418820)) (.r 1 false 0x9c6507b9ac5a928398a418820))) (.b (.b (.b (.b 0x868410500 (.r 0 false 0x144a0f073dac5aa728988518820)) (.r 1 false 0x9ca3073dac5a928398a418820)) (.r 1 false 0x9c65073dac5a928398a418820)) 0x1068a18208))) (.b (.b (.b (.b (.b (.w (.b 0x868418500 0x10d0830410700)) (.b 0x868418500 (.r 0 false 0x149ca293a1ac5aa0f714c418820))) (.b (.b 0x868418500 (.r 0 false 0x149c6493a1ac5aa0f714c418820)) 0x1068418508)) (.b (.b (.b 0x868410500 (.r 0 false 0x1449d107b9ac5aa728988518820)) (.r 1 false 0x9ca307b9ac5a927418a418820)) (.r 1 false 0x9c6507b9ac5a927418a418820))) (.b (.b (.b (.b 0x868410500 (.r 0 false 0x1449d1073dac5aa728988518820)) (.r 1 false 0x9ca3073dac5a927418a418820)) (.r 1 false 0x9c65073dac5a927418a418820)) 0x1068a18208)) (.b (.b (.b (.b (.b 0x43430a 0x106841850a) 0x106841850a) 0x106841850a) 0x1068a14208) 0x1068a14208))))) ⟨a76, a75, trivial⟩ (by decide +kernel)

def aS113 := mk 32 21 0xa326c83206799c649505396649122468d8358942304a12046010020 0x107f 0x1fc38e 0 0
def a113 : Dead 32 3 false aS113 :=
  dead_of_mk (R := [aS97]) (t := (.n 19 [13,10,11] [0x64c206] (.b (.b (.w 0x1952061015100) (.b (.r 0 false 0x149ca307b9ac5a928398a418820) 0x1952061015100)) (.b (.b (.r 0 false 0x149ca307b9ac52d28398a418820) 0x1952061015100) 0x44c304)))) ⟨a97, trivial⟩ (by decide +kernel)

def aS114 := mk 32 16 0x1ee729495a1c769d8749906394c55914470d03488a12046010020 0x43f3 0x8cce 0 0
def a114 : Dead 32 3 false aS114 :=
  dead_of_mk (R := [aS103]) (t := (.n 10 [12,13] [] (.b (.b (.b 0xc7c02a102 0xc8402610a) (.r 0 false 0x7b9ac5a928398a418820)) (.r 0 false 0x7b98d5a928398a418820)))) ⟨a103, trivial⟩ (by decide +kernel)

def aS115 := mk 32 17 0x18a5aa097a5c769d4649906394c570d4348da2408a12046010020 0x6ef 0x198ce 0 0
def a115 : Dead 32 3 false aS115 :=
  dead_of_mk (R := [aS92]) (t := (.n 13 [11,12,15,16] [] (.b (.b (.b (.b (.w (.b 0x868424500 (.n 4 [11,12,15,16,17,18] [] (.b (.b (.b (.b (.b (.b (.w (.w (.b 0x848810500 0x10d0848410500))) (.w (.b 0x848810500 0x10d1048810900))) (.b (.w (.b 0x848810500 0x10d1048810900)) (.b 0x848810500 (.n 17 [8,14] [0x1068424510,0x1470834212] (.w 0x194206902510a))))) (.b (.b (.w (.b 0x850810500 0x1050a24208)) (.b 0x850810500 0x1050a24208)) (.b (.b 0x850810500 0x1050a24208) 0x1050a24208))) (.b (.b (.b (.w (.b 0x850810500 0x1050a24208)) (.b 0x850810500 0x1050a24208)) (.b (.b 0x850810500 0x1050a24208) 0x1050a24208)) (.b (.b (.b 0x424308 0x850624208) 0x850624208) 0x850624208))) (.b (.b (.b (.b (.w (.b 0x848810500 0x1050a24308)) (.b 0x848810500 0x1050a24308)) (.b (.b 0x848810500 0x1050a24308) 0x1050a24308)) (.b (.b (.b 0x868810500 0x10d0848410700) 0xc8c00a102) 0xc9400a102)) (.b (.b (.b (.b 0x868810500 0x10d0848410700) 0xc8c00a102) 0xc9400a102) 0x850a24408))) (.b (.b (.b (.b (.b (.w (.b 0x848810500 0x1050a24308)) (.b 0x848810500 0x1050a24308)) (.b (.b 0x848810500 0x1050a24308) 0x1050a24308)) (.b (.b (.b 0x868810500 0x10d0848410700) 0xc8c00a102) 0xc9400a102)) (.b (.b (.b (.b 0x868810500 0x10d0848410700) 0xc8c00a102) 0xc9400a102) 0x850a24408)) (.b (.b (.b (.b (.b 0x848810500 0x850624308) 0x850624308) 0x850624308) 0x1050624308) 0x1050624308)))))) (.b 0x868428312 0x868828512)) (.b (.b 0x868428312 0x868828512) 0x868428312)) (.b (.b (.b 0x868628212 0x868a28412) (.r 0 false 0x107b9ac5a928398a418820)) (.r 0 false 0xf839ac5a928398a418820))) (.b (.b (.b (.b 0x868628212 0x868a28412) (.r 0 false 0x107b9ab62928398a418820)) (.r 0 false 0xf839ab62928398a418820)) 0x868628212)))) ⟨a92, trivial⟩ (by decide +kernel)

def aS116 := mk 32 20 0x24e93226819e64950539664911c368d8258942304a12046010020 0x4007f 0xf838e 0 0
def a116 : Dead 32 3 false aS116 :=
  dead_of_mk (R := [aS86]) (t := (.n 19 [12,14,10,11,13] [0x630208,0x638208] (.b (.b (.b (.w 0xca4012100) (.w 0xca4012100)) (.b (.w 0xca4012100) (.b 0xc54212000 0xc54212000))) (.b (.b (.w 0xca4012100) (.b 0xc5c212000 0xc5c212000)) (.b (.b 0xc6c212000 0xc6c212000) (.r 0 false 0x94e307b5cb53128398a418820)))))) ⟨a86, trivial⟩ (by decide +kernel)

def aS117 := mk 32 18 0x1cd6a98a5aa29825e98a2086a10539544491a3304a12046010020 0x2733 0x478e 0 0
def a117 : Dead 32 3 false aS117 :=
  dead_of_mk (R := [aS60]) (t := (.n 7 [6,16,17,11,12,15] [0x61820a,0x64020a,0x64420a] (.b (.b (.b (.w 0xc94016108) (.w 0xc94016108)) (.b (.w 0xc94016108) (.b 0xc5c216008 0xc5c216008))) (.b (.b (.w 0xc94016108) (.b 0xc64216008 0xc64216008)) (.b (.b 0xc7c216008 0xc7c216008) (.n 2 [6,11,12,15,16,17] [0x618200] (.b (.b (.b (.b (.b (.w 0xc94212000) (.w 0xc94212000)) (.b (.w 0xc94212000) 0x444320)) (.b (.b (.w 0xc94212000) (.b 0x424304 0xc94212000)) (.b (.b 0x424304 0xc94212000) 0x444320))) (.b (.b (.b (.w 0xc94212000) (.b (.r 0 false 0x2307b9ac5a928398a418820) 0xc94212000)) (.b (.b (.r 0 false 0x2117b9ac5a928398a418820) 0xc94212000) 0x444320)) (.b (.b (.b 0x41c304 0xc94212000) 0x84881c504) 0x84881c504))) (.b (.b (.b (.b (.w 0xc94212000) (.b (.r 0 false 0x2307b9ab62928398a418820) 0xc94212000)) (.b (.b (.r 0 false 0x2117b9ab62928398a418820) 0xc94212000) 0x444320)) (.b (.b (.b 0x41c304 0xc94212000) 0x84881c504) 0x84881c504)) 0x430316)))))))) ⟨a60, trivial⟩ (by decide +kernel)

def aS118 := mk 32 17 0x20e7b60c7adea819e649505395c368d8258942304a12046010020 0x1806f 0x1838e 0 0
def a118 : Dead 32 3 false aS118 :=
  dead_of_mk (R := [aS48, aS98, aS93]) (t := (.n 11 [7,8,9] [] (.b (.b (.b (.w (.b 0x858414500 (.n 10 [7,8,9,17,18] [0x1058a2820a,0x1058a2820a,0x1058a2820a,0x42c314,0x42c314] (.w (.b 0x850414500 (.n 14 [7,8,9,17,18,19,20] [] (.b (.b (.b (.b (.b (.b (.b (.w (.b 0x870428500 0x10e0850414500)) (.b 0x870414500 0x10e1050814900)) (.b (.b 0x870414500 0x10e1050814900) 0x10e0858414500)) (.b (.b (.b 0x870428500 0x10e0850414500) 0x10e1050814900) 0x10e1050814900)) (.b (.b (.b (.b 0x870428500 0x10e0850414500) 0x10e1050814900) 0x10e1050814900) 0x10e0850414500)) (.b (.b (.b (.b (.b 0x870428500 0x10e1050814900) 0x10e1058814900) 0x10e1058814900) 0x10e1050814900) 0x10e1050814900)) (.b (.b (.b (.b (.b (.b 0x870428500 0x10e1050814900) 0x10e1058814900) 0x10e1058814900) 0x10e1050814900) 0x10e1050814900) (.r 0 false 0x149ca307b9ac5a928398a418820))) (.b (.b (.b (.b (.b (.b (.b 0x870428500 0x10e1050814900) 0x10e1058814900) 0x10e1058814900) 0x10e1050814900) 0x10e1050814900) (.r 0 false 0x149ca307b9ac5a927418a418820)) (.r 0 false 0x149ca307b9ac5a907498a418820))))))))) (.b 0x42c314 (.r 1 false 0x2307b9ac5a928398a418820))) (.b (.b 0x42c314 (.r 1 false 0x2307b9ac5a909398a418820)) (.r 2 false 0x107b9ac5a928398a418820))) (.b (.b (.b 0x42c314 (.r 1 false 0x2307b9ac5a8e9418a418820)) (.r 2 false 0x107b9ac5a927418a418820)) (.r 2 false 0x107b9ac5a907498a418820))))) ⟨a48, a98, a93, trivial⟩ (by decide +kernel)

def aS119 := mk 32 17 0x20c72589622067992649505395c368d8258942304a12046010020 0x126f 0x1838e 0 0
def a119 : Dead 32 3 false aS119 :=
  dead_of_mk (R := []) (t := (.n 16 [10,11,14,4,13] [0x1480424204,0x1480424204,0x440312] (.b (.b (.w (.b 0x440312 0x880a24402)) (.b 0x440312 0x880a24402)) (.b (.b 0x440302 0x88040c302) (.n 8 [10,11,14,4,13] [0x848a20204,0x848a20204,0x424310] (.b (.b (.w (.b 0x4c62418308 0x4c62418308)) (.b 0x4c62418308 0x4c62418308)) (.b (.b 0x420302 0x84040c302) 0x440310))))))) trivial (by decide +kernel)

def aS120 := mk 32 18 0x1cd6a98a5aa29825e98a1a86210539544491a3304a12046010020 0x2733 0x478e 0 0
def a120 : Dead 32 3 false aS120 :=
  dead_of_mk (R := [aS71]) (t := (.n 12 [3,7,14,2] [0x434318,0x63020a,0x434318] (.b (.w (.b 0x860610200 0x860a10400)) (.b 0x434318 (.n 17 [7,2,3,14,18] [0x64420a] (.b (.b (.b (.b (.w (.b 0x888610200 0x888a10400)) (.b 0x888610200 0x888a10400)) (.b (.b 0x888610200 0x888a10400) 0x888a10400)) (.b (.b (.b 0x44431a 0x888a34418) (.r 0 false 0x4a307b9ac5a928398a418820)) 0x44431a)) (.b (.b (.b (.b 0x444318 0x888834518) 0x444318) (.r 0 false 0x3a307c98d5a928398a410c20)) 0x444300))))))) ⟨a71, trivial⟩ (by decide +kernel)

def aS121 := mk 32 17 0x20a7a9a95a548799c649925414e568d8358942304a12046010020 0x66f 0x1c38e 0 0
def a121 : Dead 32 3 false aS121 :=
  dead_of_mk (R := [aS16]) (t := (.n 16 [11,4,12,13] [0x640204] (.b (.b (.b (.w (.w (.b 0x88040c304 0x88080c504))) (.w (.b 0x880624202 0x880a24402))) (.b (.w (.b 0x880a08202 (.n 8 [4,11,12,13,17,18] [0x880a20402,0x145842820a,0x1080424510,0x880824510,0xc88428300,0xc90428300] (.w (.b 0x84040c304 0x84080c504))))) 0x640206)) (.b (.b (.w (.b 0x88040c304 0x88080c504)) (.b (.n 8 [4,11,13,12] [0x850414508,0x145842820a,0x86881850a] (.b (.w (.b 0x84040c304 0x84080c504)) (.b (.n 15 [4,11,12,13] [0x850418508,0x145842820c,0x63c210,0x868a1840a] (.w (.b 0x87840c304 0x87880c504))) (.n 7 [13,17,4,11,12] [0x86881850a,0xc88414300] (.b (.b (.b (.w (.w (.b 0x1081438a08402 (.n 12 [14,15] [] (.b (.b (.w (.b 0x86041830a 0x86081850a)) (.b 0x430314 (.n 15 [4,11,13,17,18,19,20] [0x4032214308,0xc5a01910a,0x868a1840a,0xc88428300] (.b (.b (.b (.b 0x43c310 0xcb201910a) (.r 0 false 0x2b49ca307b9ac5a928398a418820)) (.r 0 false 0x2b3a4a307b9ac5a928398a418820)) (.r 0 false 0x2b2a4e307b9ac5a928398a418820))))) (.b (.b 0xc8c032100 0x32210c0850414700) 0x860a1840a)))))) (.w (.b 0x83860c204 0x838a0c404))) (.b (.w (.b 0x83840c304 0x83880c504)) 0x84842050e)) (.b (.b (.w (.b 0x41c302 0x838408302)) 0x840a1c202) (.b (.b 0x83840c304 0x83880c504) 0x840a1c402))))))) (.n 13 [7,8,14,15] [0x86881850a,0x86881850a,0x868a1840a,0x868a1840a] (.b 0xc8c036100 (.n 11 [8,15,7,14,18] [0x145842820a,0x145842820c] (.b (.b (.b (.w (.b 0xc9400e104 0xc9400e104)) (.b 0x434316 (.n 4 [7,8,14,15,18,19] [0x4c4861d202,0x850414508,0xc72625202,0x850418508,0xc92025102] (.b (.w 0xca2225002) (.b 0xc8c012100 0x32210d0850410700))))) (.b (.b 0x42c30c 0x858a1840a) 0x858a1840a)) (.b (.b (.b 0x42c30a 0x85881850a) 0x85881850a) 0xc9400e104))))))) (.b (.b 0x880424302 0x880824502) 0x440306))))) ⟨a16, trivial⟩ (by decide +kernel)

def aS122 := mk 32 19 0x20d82e06799c649505396448920468d8358942304a12046010020 0x1007f 0x7c38e 0 0
def a122 : Dead 32 3 false aS122 :=
  dead_of_mk (R := [aS107, aS95]) (t := (.n 11 [14,15,17,18,7,8,9] [0x4080639102,0x408063d102,0xc8a041102,0xc92041102] (.b (.b (.b (.w 0xc9a041102) (.b (.r 0 false 0x4a307b9ac5a928398a418820) 0xc9a041102)) (.b (.b (.r 0 false 0x4a307b9ac5a909398a418820) 0xc9a041102) (.r 1 false 0x4a307b9ac5a928398a418820))) (.b (.b (.b (.r 0 false 0x4a307b9ac5a8e9418a418820) 0xc9a041102) (.r 1 false 0x4a307b9ac5a927418a418820)) (.r 1 false 0x4a307b9ac5a907498a418820))))) ⟨a107, a95, trivial⟩ (by decide +kernel)

def aS123 := mk 32 21 0x28699a4649505396448920478dc368d8258942304a12046010020 0x7f 0x1f038e 0 0
def a123 : Dead 32 3 false aS123 :=
  dead_of_mk (R := [aS100]) (t := (.n 18 [10,11,12,13,14,15] [] (.b (.b (.b (.b (.b (.b (.w (.b 0x448302 0x109040c502)) (.b 0x448302 0x1090408502)) (.b (.b 0x448302 0x1090408502) 0x1090a0c204)) (.b (.b (.b 0x448302 0x1090408502) 0x1090a0c204) 0x1090a0c204)) (.b (.b (.b (.b 0x448302 0x109040c502) (.r 0 false 0x149ca307b9ac5a928398a418820)) (.r 0 false 0x149ca3073dac5a928398a418820)) (.r 0 false 0x149ca306bdcc5a928398a418820))) (.b (.b (.b (.b (.b 0x448302 0x109040c502) (.r 0 false 0x149ca307b9ab62928398a418820)) (.r 0 false 0x149ca3073dab62928398a418820)) (.r 0 false 0x149ca306bdcb62928398a418820)) 0x109040c504)) (.b (.b (.b (.b (.b (.b 0x448302 0x109040c502) (.r 0 false 0x149ca307b9aa62d28398a418820)) (.r 0 false 0x149ca3073daa62d28398a418820)) (.r 0 false 0x149ca306bdca62d28398a418820)) 0x109040c504) 0x109040c504)))) ⟨a100, trivial⟩ (by decide +kernel)

def aS124 := mk 32 15 0x729495a1c769d8749906394c55914470d03488a12046010020 0x43f3 0xcce 0 0
def a124 : Dead 32 3 false aS124 :=
  dead_of_mk (R := []) (t := (.n 10 [12,13] [0x438318,0x43831a] (.b (.n 2 [12,13] [] (.b (.b (.w 0xc7c02610a) (.b 0x8070632112 0x8070632112)) (.b (.b 0x8070636112 0x8070636112) (.n 11 [12,13] [] (.b (.b (.w 0xc7c226010) (.b 0xc64016108 0xc64016108)) (.b (.b 0xc6c016108 0xc6c016108) 0x434318)))))) 0xc7c02610a))) trivial (by decide +kernel)

def aS125 := mk 32 18 0x735aa6296a8a6097a6286a10539544491a3304a12046010020 0x2733 0x478e 0 0
def a125 : Dead 32 3 false aS125 :=
  dead_of_mk (R := []) (t := (.n 7 [6,17,11,12,15,16] [0x61820a,0x64420a] (.b (.b (.b (.b (.w 0xc94016108) (.w 0xc94016108)) (.b (.w 0xc94016108) (.b 0xc5c216008 0xc5c216008))) (.b (.b (.w 0xc94016108) (.b 0xc5c216008 0xc5c216008)) (.b (.b 0xc5c216008 0xc5c216008) 0xc5c216008))) (.b (.b (.b (.w 0xc94016108) (.b 0xc64216008 0xc64216008)) (.b (.b 0xc64216008 0xc64216008) 0xc64216008)) (.b (.b (.b 0xc7c216008 0xc7c216008) 0xc7c216008) 0xc84216008))))) trivial (by decide +kernel)

def aS126 := mk 32 19 0x8b62b819e671925414e59122468d8358942304a12046010020 0x2007f 0x7c38e 0 0
def a126 : Dead 32 3 false aS126 :=
  dead_of_mk (R := [aS106]) (t := (.n 18 [11,13,10,12] [0x62c208,0x634208] (.b (.b (.w 0xc9c012100) (.w 0xc9c012100)) (.b (.w 0xc9c012100) (.b (.r 0 false 0x4a307b9ac5a928398a418820) 0xc9c012100))))) ⟨a106, trivial⟩ (by decide +kernel)

def aS127 := mk 32 17 0x735aa6296a825e9821a86210539544491a3304a12046010020 0x2733 0x478e 0 0
def a127 : Dead 32 3 false aS127 :=
  dead_of_mk (R := [aS80]) (t := (.n 12 [3,7,14,2] [0x434318,0x63020a,0x434318] (.b (.w (.b 0x860610200 0x860a10400)) (.b 0x434318 (.n 16 [7,2,3,14,17] [0x64020a] (.b (.b (.b (.b (.w (.b 0x880610200 0x880a10400)) (.b 0x880610200 0x880a10400)) (.b (.b 0x880610200 0x880a10400) 0x880a10400)) (.b (.b (.b 0x44031a 0x880a34418) (.r 0 false 0x2307b9ac5a928398a418820)) 0x44031a)) (.b (.b (.b (.b 0x440318 0x880834518) 0x440318) (.r 0 false 0x1d07c58d5a928398a410c20)) 0x440300))))))) ⟨a80, trivial⟩ (by decide +kernel)

def aS128 := mk 32 16 0x7a9a95a548799c649925414e568d8358942304a12046010020 0x66f 0xc38e 0 0
def a128 : Dead 32 3 false aS128 :=
  dead_of_mk (R := [aS105]) (t := (.n 13 [7,8,14,15] [] (.b (.b (.b (.b (.w (.b 0x868428300 0x868828500)) (.b 0x43430c 0x868a1840a)) (.b (.b 0x43430c 0x868a1840a) 0x43430c)) (.b (.b (.b 0x43430a 0x86881850a) 0x434314) (.r 0 false 0x7b9ac5a928398a418820))) (.b (.b (.b (.b 0x43430a 0x86881850a) (.r 0 false 0x41dac5a92f714c418820)) 0x868828500) 0x43430a)))) ⟨a105, trivial⟩ (by decide +kernel)

def aS129 := mk 32 18 0x8be2e8b125414e58920478dc368d8258942304a12046010020 0x2003f 0x3038e 0 0
def a129 : Dead 32 3 false aS129 :=
  dead_of_mk (R := [aS53, aS54, aS69, aS65]) (t := (.n 16 [6,12,14,15,10,11,13] [0x618208,0x630208,0x638208,0x63c208] (.b (.b (.b (.w 0xc94012100) (.w 0xc94012100)) (.b (.w 0xc94012100) (.b 0xc54212000 0xc54212000))) (.b (.b (.w 0xc94012100) (.b 0xc5c212000 0xc5c212000)) (.b (.b 0xc6c212000 0xc6c212000) (.n 6 [7,8,9] [] (.b (.b (.b (.w (.w (.b (.n 15 [7,8,9,18,19] [] (.b (.b (.b (.b (.b (.w (.b 0x878418300 0x878818500)) (.b 0x878414500 (.r 0 false 0x149ca307b9ac5a928398a418820))) (.b (.b 0x878414500 (.r 0 false 0x1494e307b9ac5a928398a418820)) 0x43c30c)) (.b (.b (.b 0x878418300 0x878818500) (.r 1 false 0x9ca307b9ac5a928398a418820)) (.r 1 false 0x94e307b9ac5a928398a418820))) (.b (.b (.b (.b 0x878418300 0x878818500) (.r 1 false 0x9ca307b9ac5a909398a418820)) (.r 1 false 0x94e307b9ac5a909398a418820)) 0x878818500)) (.b (.b (.b (.b (.b 0x878418300 0x878818500) (.r 1 false 0x9ca307b9ac5a8e9418a418820)) (.r 1 false 0x94e307b9ac5a8e9418a418820)) 0x878818500) 0x878818500))) (.r 2 false 0x108d2727b9ac5a928390a618820)))) (.w (.b 0x41830a (.r 3 false 0x9ca307b9ac5a928398a418820)))) (.b (.w (.b 0x41830a (.r 3 false 0x9ca307b9ac5a909398a418820))) 0x41830a)) (.b (.b (.w (.b 0x41830a (.r 3 false 0x9ca307b9ac5a8e9418a418820))) 0x41830a) 0x41830a)))))))) ⟨a53, a54, a69, a65, trivial⟩ (by decide +kernel)

def aS130 := mk 32 18 0x7a58949505396248112478dc368d8258942304a12046010020 0x23f 0x3038e 0 0
def a130 : Dead 32 3 false aS130 :=
  dead_of_mk (R := [aS62, aS74, aS108]) (t := (.n 12 [7,8,16,17] [] (.b (.b (.b (.b (.w (.b (.n 18 [10,11,15,6,13,14] [0x430314,0x430316,0x63c218] (.b (.b (.b (.w 0xc9c032100) (.w 0xc9c032100)) (.b (.w 0xc9c032100) (.b 0x846061a000 0x846061a000))) (.b (.b (.w 0xc9c032100) (.b 0xc6c232000 0xc6c232000)) (.b (.b 0xc74232000 0xc74232000) (.n 13 [7,8,16,17] [] (.b (.b (.b (.b (.w (.b 0x868410500 (.n 14 [7,8,16,17,19,20] [0x147083420a,0x147083420a,0x1470834208,0x1470834208,0x43831a,0x43831a] (.w (.b 0x870410500 (.n 7 [6,15,10,11] [0x868a1840a,0x147843440a] (.b (.b (.w 0x197206a23080a) (.w 0x197206a23080a)) (.b (.w 0x197206a23080a) (.b 0x41c304 0x197206a23080a))))))))) (.b 0x868414308 0x868814508)) (.b (.b 0x868414308 0x868814508) 0x868414308)) (.b (.b (.b 0x868614208 0x868a14408) (.r 0 false 0x4a307b9ac5a928398a418820)) (.r 0 false 0x4a117b9ac5a928398a418820))) (.b (.b (.b (.b 0x868614208 0x868a14408) (.r 0 false 0x4a307b9ac5a927418a418820)) (.r 0 false 0x4a117b9ac5a927418a418820)) 0x868614208))))))) (.n 6 [7,8,16,17,18,19] [] (.b (.b (.b (.b (.b (.b (.w (.w (.b 0x860818500 0xc92025102))) (.w (.b 0xc92025102 0xc92025102))) (.b (.w (.b 0xc9a025102 0xc9a025102)) (.b 0x43030c (.r 1 false 0x118250762d4f73672a10c510c20)))) (.b (.b (.w (.b 0x418308 0x830814508)) (.b 0x418308 0x830814508)) (.b (.b 0x418308 0x830814508) 0x830814508))) (.b (.b (.b (.w (.b 0x418308 0x830814508)) (.b 0x418308 0x830814508)) (.b (.b 0x418308 0x830814508) 0x830814508)) 0x418308)) (.b (.b (.b (.b (.w (.b 0x41830a 0x830a14408)) (.b 0x41830a 0x830a14408)) (.b (.b 0x41830a 0x830a14408) 0x830a14408)) (.b (.b (.b 0x418308 0x860818508) 0xc92025102) 0xc9a025102)) (.b (.b (.b (.b 0x418308 0x860818508) 0xc92025102) 0xc9a025102) 0x418308))) (.b (.b (.b (.b (.b (.w (.b 0x41830a 0x830a14408)) (.b 0x41830a 0x830a14408)) (.b (.b 0x41830a 0x830a14408) 0x830a14408)) (.b (.b (.b 0x418308 0x860818508) 0xc92025102) 0xc9a025102)) (.b (.b (.b (.b 0x418308 0x860818508) 0xc92025102) 0xc9a025102) 0x418308)) 0x41830a))))) (.b 0x430308 0x860814508)) (.b (.b 0x430308 0x860814508) 0x430308)) (.b (.b (.b 0x43030a 0x860a14408) (.r 2 false 0x2307b9ac5a928398a418820)) (.r 2 false 0x2117b9ac5a928398a418820))) (.b (.b (.b (.b 0x43030a 0x860a14408) (.r 2 false 0x2307b9ac5a927418a418820)) (.r 2 false 0x2117b9ac5a927418a418820)) 0x43030a)))) ⟨a62, a74, a108, trivial⟩ (by decide +kernel)

def aS131 := mk 32 20 0x89a0679925414e599244891c368d8258942304a12046010020 0x7f 0xf838e 0 0
def a131 : Dead 32 3 false aS131 :=
  dead_of_mk (R := [aS111]) (t := (.n 17 [10,11,12,13,14] [] (.b (.b (.b (.b (.b (.w (.b 0x444302 0x88840c302)) (.b 0x888a0c204 0x1088408502)) (.b (.b 0x888a0c204 0x1088408502) 0x444306)) (.b (.b (.b 0x444302 0x88840c302) (.r 0 false 0x9ca307b9ac5a928398a418820)) (.r 0 false 0x9ca307b5cc5a928398a418820))) (.b (.b (.b (.b 0x444302 0x88840c302) (.r 0 false 0x9ca307b9ab62928398a418820)) (.r 0 false 0x9ca307b5cb62928398a418820)) 0x88840c304)) (.b (.b (.b (.b (.b 0x444302 0x88840c302) (.r 0 false 0x9ca307b9aa62d28398a418820)) (.r 0 false 0x9ca307b5ca62d28398a418820)) 0x88840c304) 0x88840c304)))) ⟨a111, trivial⟩ (by decide +kernel)

def aS132 := mk 32 17 0x1cd6a98a5aa097a6086a10539544491a3304a12046010020 0x2733 0x478e 0 0
def a132 : Dead 32 3 false aS132 :=
  dead_of_mk (R := [aS77]) (t := (.n 7 [6,16,11,12,15] [0x61820a,0x64020a] (.b (.b (.b (.w 0xc8c016108) (.w 0xc8c016108)) (.b (.w 0xc8c016108) (.b 0xc5c216008 0xc5c216008))) (.b (.b (.w 0xc8c016108) (.b 0xc64216008 0xc64216008)) (.b (.b 0xc7c216008 0xc7c216008) (.n 2 [6,11,12,15,16] [0x618200] (.b (.b (.b (.b (.w 0xc8c212000) (.w 0xc8c212000)) (.b (.w 0xc8c212000) 0x424304)) (.b (.b (.w 0xc8c212000) (.b (.r 0 false 0x107b9ac5a928398a418820) 0xc8c212000)) (.b (.b 0x41c304 0xc8c212000) 0x424304))) (.b (.b (.b (.w 0xc8c212000) (.b (.r 0 false 0x107b9ab62928398a418820) 0xc8c212000)) (.b (.b 0x41c304 0xc8c212000) 0x424304)) 0x430316)))))))) ⟨a77, trivial⟩ (by decide +kernel)

def aS133 := mk 32 19 0x206799c649505396448920468d8358942304a12046010020 0x7f 0x7c38e 0 0
def a133 : Dead 32 3 false aS133 :=
  dead_of_mk (R := [aS122]) (t := (.n 16 [10,11,12,13] [] (.b (.b (.b (.b (.w (.b 0x440302 0x880408302)) (.b 0x88060c204 0x880a0c404)) (.b (.b 0x88060c204 0x880a0c404) 0x440306)) (.b (.b (.b 0x88040c304 0x88080c504) (.r 0 false 0x4a307b9ac5a928398a418820)) (.r 0 false 0x4a307b98d5a928398a418820))) (.b (.b (.b (.b 0x88040c304 0x88080c504) (.r 0 false 0x4a307b9ac52d28398a418820)) (.r 0 false 0x4a307b98d52d28398a418820)) 0x440304)))) ⟨a122, trivial⟩ (by decide +kernel)

def aS134 := mk 32 17 0x1c9626067992649505395c368d8258942304a12046010020 0x26f 0x1838e 0 0
def a134 : Dead 32 3 false aS134 :=
  dead_of_mk (R := [aS78, aS87, aS119]) (t := (.n 12 [7,8,15,16] [] (.b (.b (.b (.b (.w (.b (.n 17 [10,11,14,4,13] [0x430314,0x430316,0x638218] (.b (.b (.w 0xc94032100) (.w 0xc94032100)) (.b (.w 0xc94032100) (.b (.n 13 [7,8,15,16] [] (.b (.b (.b (.b (.w (.b 0x868414500 (.n 7 [4,14,10,11] [0x868814508,0x147043440a] (.b (.b (.w 0x194206a23080a) (.w 0x194206a23080a)) (.b (.w 0x194206a23080a) (.b 0x41c304 0x194206a23080a)))))) (.b 0x86861820a 0x868a1840a)) (.b (.b 0x86861820a 0x868a1840a) 0x86861820a)) (.b (.b (.b 0x86841830a 0x86881850a) (.r 0 false 0x2307b9ac5a928398a418820)) (.r 0 false 0x22f839ac5a928398a418820))) (.b (.b (.b (.b 0x86841830a 0x86881850a) (.r 0 false 0x2307b9ac5a927418a418820)) (.r 0 false 0x22f839ac5a927418a418820)) 0x86841830a))) 0xc94032100)))) (.n 4 [7,8,15,16,17,18] [] (.b (.b (.b (.b (.b (.b (.w (.w (.b 0x860810500 0xc8a025102))) (.w (.b 0xc8a025102 0xc8a025102))) (.b (.w (.b 0xc92025102 0xc92025102)) (.b 0x430308 (.r 1 false 0x83d283b9ac5aa519948618820)))) (.b (.b (.w (.b 0x418308 0x1030614308)) (.b 0x418308 0x1030614308)) (.b (.b 0x418308 0x1030614308) 0x1030614308))) (.b (.b (.b (.w (.b 0x418308 0x1030614308)) (.b 0x418308 0x1030614308)) (.b (.b 0x418308 0x1030614308) 0x1030614308)) 0x418308)) (.b (.b (.b (.b (.w (.b 0x414308 0x830a14408)) (.b 0x414308 0x830a14408)) (.b (.b 0x414308 0x830a14408) 0x830a14408)) (.b (.b (.b 0x414308 0x860a14408) 0xc8a025102) 0xc92025102)) (.b (.b (.b (.b 0x414308 0x860a14408) 0xc8a025102) 0xc92025102) 0x418308))) (.b (.b (.b (.b (.b (.w (.b 0x414308 0x830a14408)) (.b 0x414308 0x830a14408)) (.b (.b 0x414308 0x830a14408) 0x830a14408)) (.b (.b (.b 0x414308 0x860a14408) 0xc8a025102) 0xc92025102)) (.b (.b (.b (.b 0x414308 0x860a14408) 0xc8a025102) 0xc92025102) 0x418308)) 0x414308))))) (.b 0x43030c 0x860a1840a)) (.b (.b 0x43030c 0x860a1840a) 0x43030c)) (.b (.b (.b 0x43030a 0x86081850a) (.r 2 false 0x107b9ac5a928398a418820)) (.r 2 false 0xf839ac5a928398a418820))) (.b (.b (.b (.b 0x43030a 0x86081850a) (.r 2 false 0x107b9ac5a927418a418820)) (.r 2 false 0xf839ac5a927418a418820)) 0x43030a)))) ⟨a78, a87, a119, trivial⟩ (by decide +kernel)

def aS135 := mk 32 17 0x20e8320b819e649505395c368d8258942304a12046010020 0x1006f 0x1838e 0 0
def a135 : Dead 32 3 false aS135 :=
  dead_of_mk (R := [aS118]) (t := (.n 15 [4,11,12,14,10,13] [0x418308,0x62c20c,0x63020c,0x63820c] (.b (.b (.w 0xc8c01a100) (.w 0xc8c01a100)) (.b (.w 0xc8c01a100) (.b (.r 0 false 0xf835ca62d28398a418820) 0xc8c01a100))))) ⟨a118, trivial⟩ (by decide +kernel)

def aS136 := mk 32 18 0x22f8b125414e58920478dc368d8258942304a12046010020 0x2003f 0x3038e 0 0
def a136 : Dead 32 3 false aS136 :=
  dead_of_mk (R := []) (t := (.n 16 [6,12,15,10,11,13,14] [0x618208,0x630208,0x63c208] (.b (.b (.b (.b (.w 0xc94012100) (.w 0xc94012100)) (.b (.w 0xc94012100) (.b 0xc54212000 0xc54212000))) (.b (.b (.w 0xc94012100) (.b 0xc54212000 0xc54212000)) (.b (.b 0xc54212000 0xc54212000) 0xc54212000))) (.b (.b (.b (.w 0xc94012100) (.b 0xc5c212000 0xc5c212000)) (.b (.b 0xc5c212000 0xc5c212000) 0xc5c212000)) (.b (.b (.b 0xc6c212000 0xc6c212000) 0xc6c212000) 0xc74212000))))) trivial (by decide +kernel)

def aS137 := mk 32 14 0x5256869d8749906394c55914468d03488a12046010020 0x3fb 0xcce 0 0
def a137 : Dead 32 3 false aS137 :=
  dead_of_mk (R := []) (t := (.n 2 [13,12] [0x634200] (.b (.w 0xc7402610a) (.b (.n 13 [11,10] [0x634210] (.b (.w 0xc7401e10c) (.b (.n 10 [12] [0x630212] (.b (.n 12 [11] [] (.b (.w 0xc7422a00e) (.b (.n 11 [] [] (.b .e 0xc74236018)) 0xc7422a00e))) 0xc7402610a)) 0xc7401e10c))) 0xc7402610a)))) trivial (by decide +kernel)

def aS138 := mk 32 16 0x6a569799c649925414e568d8358942304a12046010020 0x26f 0xc38e 0 0
def a138 : Dead 32 3 false aS138 :=
  dead_of_mk (R := [aS128, aS121]) (t := (.n 10 [7,8,14,15] [] (.b (.b (.b (.b (.w (.w (.b 0x850414500 (.n 7 [11,4,12,13] [0x145842840a] (.b (.b (.b (.w 0x1932051015100) (.w 0x1932051015100)) (.b (.w 0x1932051015100) 0x61c206)) (.b (.b (.w 0x1932051015100) (.b 0x83860c204 0x1932051015100)) (.b (.b 0x83860c204 0x1932051015100) 0x41c306))))))) (.w (.b 0x85061820a 0x850a1840a))) (.b (.w (.b 0x85061820a 0x850a1840a)) (.b 0x42830c 0x85061820a))) (.b (.b (.w (.b 0x85041830a 0x85081850a)) (.b (.r 0 false 0x7b9ac5a928398a418820) (.r 1 false 0x107b9ac5a928398a418820))) (.b (.b (.r 0 false 0x73dac5a928398a418820) (.r 1 false 0x1073dac5a928398a418820)) 0x850a1840a))) (.b (.b (.b (.w (.b 0x85041830a 0x85081850a)) (.b (.r 0 false 0x7b9ac5a927418a418820) (.r 1 false 0x107b9ac5a927418a418820))) (.b (.b (.r 0 false 0x73dac5a927418a418820) (.r 1 false 0x1073dac5a927418a418820)) 0x850a1840a)) (.b (.b (.b 0x42830a 0x85041830a) 0x85081850a) 0x85081850a))))) ⟨a128, a121, trivial⟩ (by decide +kernel)

def aS139 := mk 32 16 0x6296a79dc769d4649906394c578d4348ca12046010020 0x4eb 0x18ce 0 0
set_option maxHeartbeats 4000000 in
def a139 : Dead 32 3 false aS139 :=
  dead_of_mk (R := [aS72]) (t := (.n 9 [2,11,12] [0x624200,0x428312,0x428312] (.w (.b 0x428312 (.n 2 [4,15,8,13,14] [0x610200,0x63c200] (.b (.b (.b (.w 0xc94216000) (.w 0xc94216000)) (.b (.w 0xc94216000) (.b 0xc44016100 0xc44016100))) (.b (.b (.w 0xc94216000) (.b 0xc6c016100 0xc6c016100)) (.b (.b 0xc74016100 0xc74016100) (.n 14 [11,12,16,17] [] (.b (.b (.b (.b (.w (.b 0x870424500 (.n 13 [11,12,16,17,18,19] [0x1070a34214,0x1070a34214,0x1070a34212,0x1070a34212,0x43831a,0x43831a] (.w (.b 0x868424500 (.n 4 [11,12,16,17,18,19,20,21] [] (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w (.b 0x848810500 0x10d0848410500))) (.w (.b 0x848810500 0x10d1048810900))) (.b (.w (.b 0x848810500 0x10d1048810900)) (.b 0x848810500 0x10e0848410500))) (.b (.b (.w (.b 0x848810500 0x10d0848410500)) (.b 0x848810500 0x10d1048810900)) (.b (.b 0x848810500 0x10d1048810900) 0x10e1048810900))) (.b (.b (.b (.w (.b 0x848810500 0x10d0848410500)) (.b 0x848810500 0x10d1048810900)) (.b (.b 0x848810500 0x10d1048810900) 0x10e1048810900)) (.b (.b (.b 0x848810500 0x10d0848410500) 0x10d1048810900) 0x10d1048810900))) (.b (.b (.b (.b (.w (.b 0x850810500 0x1050a24208)) (.b 0x850810500 0x1050a24208)) (.b (.b 0x850810500 0x1050a24208) 0x1050a24208)) (.b (.b (.b 0x850810500 0x1050a24208) 0x1050a24208) 0x1050a24208)) (.b (.b (.b (.b 0x850810500 0x1050a24208) 0x1050a24208) 0x1050a24208) 0x1050a24208))) (.b (.b (.b (.b (.b (.w (.b 0x850810500 0x1050a24208)) (.b 0x850810500 0x1050a24208)) (.b (.b 0x850810500 0x1050a24208) 0x1050a24208)) (.b (.b (.b 0x850810500 0x1050a24208) 0x1050a24208) 0x1050a24208)) (.b (.b (.b (.b 0x850810500 0x1050a24208) 0x1050a24208) 0x1050a24208) 0x1050a24208)) (.b (.b (.b (.b (.b 0x424308 0x850624208) 0x850624208) 0x850624208) 0x850624208) 0x850624208))) (.b (.b (.b (.b (.b (.b (.w (.b 0x848810500 0x1050a24308)) (.b 0x848810500 0x1050a24308)) (.b (.b 0x848810500 0x1050a24308) 0x1050a24308)) (.b (.b (.b 0x848810500 0x1050a24308) 0x1050a24308) 0x1050a24308)) (.b (.b (.b (.b 0x848810500 0x1050a24308) 0x1050a24308) 0x1050a24308) 0x1050a24308)) (.b (.b (.b (.b (.b 0x868810500 0x10d0848410700) 0x10e0848410700) 0x10e0848410700) 0x10d0848410700) 0x10d0848410700)) (.b (.b (.b (.b (.b (.b 0x868810500 0x10d0848410700) 0x10e0848410700) 0x10e0848410700) 0x10d0848410700) 0x10d0848410700) 0x850a24408))) (.b (.b (.b (.b (.b (.b (.b (.w (.b 0x848810500 0x1050a24308)) (.b 0x848810500 0x1050a24308)) (.b (.b 0x848810500 0x1050a24308) 0x1050a24308)) (.b (.b (.b 0x848810500 0x1050a24308) 0x1050a24308) 0x1050a24308)) (.b (.b (.b (.b 0x848810500 0x1050a24308) 0x1050a24308) 0x1050a24308) 0x1050a24308)) (.b (.b (.b (.b (.b 0x868810500 0x10d0848410700) 0x10e0848410700) 0x10e0848410700) 0x10d0848410700) 0x10d0848410700)) (.b (.b (.b (.b (.b (.b 0x868810500 0x10d0848410700) 0x10e0848410700) 0x10e0848410700) 0x10d0848410700) 0x10d0848410700) 0x850a24408)) (.b (.b (.b (.b (.b (.b (.b 0x848810500 0x850624308) 0x850624308) 0x850624308) 0x850624308) 0x850624308) 0x1050624308) 0x1050624308))))))))) (.b 0x870428312 0x870828512)) (.b (.b 0x870428312 0x870828512) 0x870428312)) (.b (.b (.b 0x870628212 0x870a28412) (.r 0 false 0x2307b9ac5a928398a418820)) (.r 0 false 0x2117b9ac5a928398a418820))) (.b (.b (.b (.b 0x870628212 0x870a28412) (.r 0 false 0x2307b9ab62928398a418820)) (.r 0 false 0x2117b9ab62928398a418820)) 0x870628212))))))))))) ⟨a72, trivial⟩ (by decide +kernel)

def aS140 := mk 32 17 0x83a0c819e649505395c368d8258942304a12046010020 0x1006f 0x1838e 0 0
def a140 : Dead 32 3 false aS140 :=
  dead_of_mk (R := [aS118]) (t := (.n 15 [4,12,14,10,11,13] [0x418308,0x63020c,0x63820c] (.b (.b (.b (.w 0xc8c01a100) (.w 0xc8c01a100)) (.b (.w 0xc8c01a100) (.b 0xc5421a000 0xc5421a000))) (.b (.b (.w 0xc8c01a100) (.b 0xc5c21a000 0xc5c21a000)) (.b (.b 0xc6c21a000 0xc6c21a000) (.r 0 false 0x107b9ac5a928398a418820)))))) ⟨a118, trivial⟩ (by decide +kernel)

def aS141 := mk 32 16 0x6296a79dc769d4649906394c578dc350ca12046010020 0x4eb 0x18ce 0 0
def a141 : Dead 32 3 false aS141 :=
  dead_of_mk (R := [aS49, aS96]) (t := (.n 2 [4,14,15,8,9,13] [0x610200,0x638200,0x63c200] (.b (.b (.b (.w 0xc84216000) (.w 0xc84216000)) (.b (.w 0xc84216000) (.b 0xc44016100 0xc44016100))) (.b (.b (.w 0xc84216000) (.b 0xc4c016100 0xc4c016100)) (.b (.b 0xc6c016100 0xc6c016100) (.n 15 [11,12] [] (.b (.b (.w (.b 0x43c31c (.n 14 [11,12,16,17] [0x878a38214,0x878a38214,0x43c31c,0x43c31c] (.w (.b 0x43c31c (.n 13 [16,17,18,19,11,12] [0xc8201d106,0xc8a01d106,0xc9201d106,0xc9a01d106] (.b (.b (.w 0xca201d106) (.b 0xc5a61d206 0xc5a61d206)) (.b (.b 0xc6261d206 0xc6261d206) (.r 0 false 0x9c8f18148d4a18b33d4e08860))))))))) (.b 0x43c314 (.r 1 false 0x107b9ac5a928398a418820))) (.b (.b 0x43c314 (.r 1 false 0x107b9ab62928398a418820)) 0x43c314)))))))) ⟨a49, a96, trivial⟩ (by decide +kernel)

def aS142 := mk 32 18 0x49505396248112478dc368d8258942304a12046010020 0x3f 0x3038e 0 0
def a142 : Dead 32 3 false aS142 :=
  dead_of_mk (R := [aS130]) (t := (.n 9 [6,10,11,12,13,14,15] [0x424302] (.b (.b (.b (.b (.b (.b (.w (.b 0x424302 0x104840c502)) (.b 0x424302 0x1048408502)) (.b (.b 0x424302 0x1048408502) 0x1048a0c204)) (.b (.b (.b 0x424302 0x1048408502) 0x1048a0c204) 0x1048a0c204)) (.b (.b (.b (.b 0x424302 0x104840c502) (.r 0 false 0x2307b9ac5a928398a418820)) (.r 0 false 0x23073dac5a928398a418820)) (.r 0 false 0x2306bdcc5a928398a418820))) (.b (.b (.b (.b (.b 0x424302 0x104840c502) (.r 0 false 0x2307b9ab62928398a418820)) (.r 0 false 0x23073dab62928398a418820)) (.r 0 false 0x2306bdcb62928398a418820)) 0x104840c504)) (.b (.b (.b (.b (.b (.b 0x424302 0x104840c502) (.r 0 false 0x2307b9aa62d28398a418820)) (.r 0 false 0x23073daa62d28398a418820)) (.r 0 false 0x2306bdca62d28398a418820)) 0x104840c504) 0x104840c504)))) ⟨a130, trivial⟩ (by decide +kernel)

def aS143 := mk 32 16 0x18a5a9e771da751926418e5315e350ca12046010020 0x4eb 0x18ce 0 0
def a143 : Dead 32 3 false aS143 :=
  dead_of_mk (R := []) (t := (.n 2 [4,15,8,9,13,14] [0x610200,0x63c200] (.b (.b (.b (.b (.w 0xc84216000) (.w 0xc84216000)) (.b (.w 0xc84216000) (.b 0xc44016100 0xc44016100))) (.b (.b (.w 0xc84216000) (.b 0xc44016100 0xc44016100)) (.b (.b 0xc44016100 0xc44016100) 0xc44016100))) (.b (.b (.b (.w 0xc84216000) (.b 0xc4c016100 0xc4c016100)) (.b (.b 0xc4c016100 0xc4c016100) 0xc4c016100)) (.b (.b (.b 0xc6c016100 0xc6c016100) 0xc6c016100) 0xc74016100))))) trivial (by decide +kernel)

def aS144 := mk 32 15 0x18a5a9c769d4649906394c570d4348ca12046010020 0x4eb 0x18ce 0 0
def a144 : Dead 32 3 false aS144 :=
  dead_of_mk (R := [aS115]) (t := (.n 9 [2,11,12] [0x624200,0x428312,0x428312] (.w (.b 0x428312 (.n 2 [4,14,8,13] [0x610200,0x638200] (.b (.b (.w 0xc8c216000) (.w 0xc8c216000)) (.b (.w 0xc8c216000) (.b (.r 0 false 0x107b9ac5a928398a418820) 0xc8c216000)))))))) ⟨a115, trivial⟩ (by decide +kernel)

def aS145 := mk 32 16 0x1cd72de671925414e568d8358942304a12046010020 0x406f 0xc38e 0 0
def a145 : Dead 32 3 false aS145 :=
  dead_of_mk (R := [aS90, aS106, aS104]) (t := (.n 15 [4,11,13,10,12] [0x418308,0x62c20c,0x63420c] (.b (.b (.w 0xc8401a100) (.w 0xc8401a100)) (.b (.w 0xc8401a100) (.b (.n 4 [7,8,9] [] (.b (.b (.b (.w (.w (.b (.n 16 [10,11,12,13] [] (.b (.b (.b (.b (.w 0xc9421a008) (.w 0xc9421a008)) (.b (.w 0xc9421a008) 0x640206)) (.b (.b (.w 0xc9421a008) 0x64021c) (.b (.b (.r 0 false 0x2307b9ac5a928398a418820) 0xc9421a008) 0x440306))) (.b (.b (.b (.w 0xc9421a008) (.b (.r 0 false 0x23073d8d52d28398a418820) 0xc9421a008)) 0x64021e) 0x640204))) (.r 1 false 0x3dd28c1ac5a928390a618820)))) (.w (.b 0x414308 (.r 2 false 0x2307b9ac5a928398a418820)))) (.b (.w (.b 0x414308 (.r 2 false 0x2307b9ac5a909398a418820))) 0x414308)) (.b (.b (.w (.b 0x414308 (.r 2 false 0x2307b9ac5a8e9418a418820))) 0x414308) 0x414308))) 0xc8401a100))))) ⟨a90, a106, a104, trivial⟩ (by decide +kernel)

def aS146 := mk 32 18 0x125414e58920478dc368d8258942304a12046010020 0x3f 0x3038e 0 0
def a146 : Dead 32 3 false aS146 :=
  dead_of_mk (R := [aS136, aS129]) (t := (.n 17 [6,10,11,12,13,14,15] [0x618208] (.b (.b (.b (.b (.b (.b (.w 0xc94012100) (.w 0xc94012100)) (.b (.w 0xc94012100) (.b 0x444306 0xc94012100))) (.b (.b (.w 0xc94012100) (.b 0x444306 0xc94012100)) (.b (.b 0x444306 0xc94012100) 0x444306))) (.b (.b (.b (.w 0xc94012100) (.b (.r 0 false 0x2307b9ac5a928398a418820) 0xc94012100)) (.b (.b (.r 0 false 0x23073dac5a928398a418820) 0xc94012100) (.r 1 false 0x2307b9ac5a928398a418820))) (.b (.b (.b (.r 0 false 0x2306bdcc5a928398a418820) 0xc94012100) (.r 1 false 0x2307b5cc5a928398a418820)) (.r 1 false 0x230735ec5a928398a418820)))) (.b (.b (.b (.b (.w 0xc94012100) (.b (.r 0 false 0x2307b9ab62928398a418820) 0xc94012100)) (.b (.b (.r 0 false 0x23073dab62928398a418820) 0xc94012100) (.r 1 false 0x2307b9ab62928398a418820))) (.b (.b (.b (.r 0 false 0x2306bdcb62928398a418820) 0xc94012100) (.r 1 false 0x2307b5cb62928398a418820)) (.r 1 false 0x230735eb62928398a418820))) (.b (.b (.b (.b 0x444304 0xc94012100) (.r 1 false 0x23062d4f73528398a410c20)) (.r 1 false 0x23062d4e7b528398a410c20)) (.r 1 false 0x23062d4d7b928398a410c20)))) (.b (.b (.b (.b (.b (.w 0xc94012100) (.b (.r 0 false 0x2307b9aa62d28398a418820) 0xc94012100)) (.b (.b (.r 0 false 0x23073daa62d28398a418820) 0xc94012100) (.r 1 false 0x2307b9aa62d28398a418820))) (.b (.b (.b (.r 0 false 0x2306bdca62d28398a418820) 0xc94012100) (.r 1 false 0x2307b5ca62d28398a418820)) (.r 1 false 0x230735ea62d28398a418820))) (.b (.b (.b (.b 0x444304 0xc94012100) (.r 1 false 0x2306296f73528398a410c20)) (.r 1 false 0x2306296e7b528398a410c20)) (.r 1 false 0x2306296d7b928398a410c20))) (.b (.b (.b (.b (.b 0x444304 0xc94012100) (.r 1 false 0x2305a98f73528398a410c20)) (.r 1 false 0x2305a98e7b528398a410c20)) (.r 1 false 0x2305a98d7b928398a410c20)) 0x444304))))) ⟨a136, a129, trivial⟩ (by decide +kernel)

def aS147 := mk 32 17 0x2067992649505395c368d8258942304a12046010020 0x6f 0x1838e 0 0
def a147 : Dead 32 3 false aS147 :=
  dead_of_mk (R := [aS134]) (t := (.n 9 [4,10,11,12,13,14] [0x424302] (.b (.b (.b (.b (.b (.w (.b 0x424302 0x84840c302)) (.b 0x848a0c204 0x1048408502)) (.b (.b 0x848a0c204 0x1048408502) 0x424306)) (.b (.b (.b 0x424302 0x84840c302) (.r 0 false 0x107b9ac5a928398a418820)) (.r 0 false 0x107b5cc5a928398a418820))) (.b (.b (.b (.b 0x424302 0x84840c302) (.r 0 false 0x107b9ab62928398a418820)) (.r 0 false 0x107b5cb62928398a418820)) 0x84840c304)) (.b (.b (.b (.b (.b 0x424302 0x84840c302) (.r 0 false 0x107b9aa62d28398a418820)) (.r 0 false 0x107b5ca62d28398a418820)) 0x84840c304) 0x84840c304)))) ⟨a134, trivial⟩ (by decide +kernel)

def aS148 := mk 32 15 0x6296a71da751926418e5315c350ca12046010020 0x4eb 0x18ce 0 0
def a148 : Dead 32 3 false aS148 :=
  dead_of_mk (R := [aS91]) (t := (.n 2 [4,14,8,9,13] [0x610200,0x638200] (.b (.b (.b (.w 0xc7c216000) (.w 0xc7c216000)) (.b (.w 0xc7c216000) (.b 0xc44016100 0xc44016100))) (.b (.b (.w 0xc7c216000) (.b 0xc4c016100 0xc4c016100)) (.b (.b 0xc6c016100 0xc6c016100) (.n 4 [11,12] [] (.b (.b (.w (.w (.b 0x850810500 0xc5c00e102))) (.w (.b 0xc5c00e102 0xc5c00e102))) (.b (.w (.b 0xc6400e102 0xc6400e102)) (.b 0x428308 (.n 13 [11,12,15] [] (.b (.b (.b (.w 0xc8401e102) (.b 0x868428308 0x868828508)) (.b (.b (.r 0 false 0x7b9ac5a928398a418820) 0xc8401e102) 0x868828508)) (.b (.b (.b (.r 0 false 0x7b9ab62928398a418820) 0xc8401e102) 0x868828508) 0x430316)))))))))))) ⟨a91, trivial⟩ (by decide +kernel)

def aS149 := mk 32 17 0x819e649505395c368d8258942304a12046010020 0x6f 0x1838e 0 0
def a149 : Dead 32 3 false aS149 :=
  dead_of_mk (R := [aS140, aS135]) (t := (.n 16 [4,10,11,12,13,14] [0x418308] (.b (.b (.b (.b (.b (.w 0xc8c01a100) (.w 0xc8c01a100)) (.b (.w 0xc8c01a100) 0x640206)) (.b (.b (.w 0xc8c01a100) (.b (.r 0 false 0x107b9ac5a928398a418820) 0xc8c01a100)) (.b (.b (.r 0 false 0x107b5cc5a928398a418820) 0xc8c01a100) 0x440306))) (.b (.b (.b (.w 0xc8c01a100) (.b (.r 0 false 0x107b9ab62928398a418820) 0xc8c01a100)) (.b (.b (.r 0 false 0x107b5cb62928398a418820) 0xc8c01a100) 0x440306)) (.b (.b (.b 0x440304 0xc8c01a100) (.r 1 false 0x107b9ac5a928398a418820)) (.r 1 false 0x107b5cc5a928398a418820)))) (.b (.b (.b (.b (.w 0xc8c01a100) (.b (.r 0 false 0x107b9aa62d28398a418820) 0xc8c01a100)) (.b (.b (.r 0 false 0x107b5ca62d28398a418820) 0xc8c01a100) 0x440306)) (.b (.b (.b 0x440304 0xc8c01a100) (.r 1 false 0x107b9ac52d28398a418820)) (.r 1 false 0x107b5cc52d28398a418820))) (.b (.b (.b (.b 0x440304 0xc8c01a100) (.r 1 false 0x107b9ab53128398a418820)) (.r 1 false 0x107b5cb53128398a418820)) 0x440304))))) ⟨a140, a135, trivial⟩ (by decide +kernel)

def aS150 := mk 32 16 0x799c649925414e568d8358942304a12046010020 0x6f 0xc38e 0 0
def a150 : Dead 32 3 false aS150 :=
  dead_of_mk (R := [aS138]) (t := (.n 9 [4,10,11,12,13] [0x424302] (.b (.b (.b (.b (.w (.b 0x424302 0x848408302)) (.b 0x84860c204 0x848a0c404)) (.b (.b 0x84860c204 0x848a0c404) 0x424306)) (.b (.b (.b 0x84840c304 0x84880c504) (.r 0 false 0x7b9ac5a928398a418820)) (.r 0 false 0x7b98d5a928398a418820))) (.b (.b (.b (.b 0x84840c304 0x84880c504) (.r 0 false 0x7b9ac52d28398a418820)) (.r 0 false 0x7b98d52d28398a418820)) 0x424304)))) ⟨a138, trivial⟩ (by decide +kernel)

def aS151 := mk 32 15 0x735aa6296a6a10539544491a3304a12046010020 0x2433 0x478e 0 0
def a151 : Dead 32 3 false aS151 :=
  dead_of_mk (R := [aS132, aS127, aS125, aS117, aS120]) (t := (.n 9 [6,11,12] [0x618208,0x62c208,0x630208] (.w (.w (.b (.n 8 [6,11,12,15,16] [0x61820a] (.b (.b (.b (.b (.w 0xc8c016108) (.b (.r 0 false 0x107b9ac5a928398a418820) 0xc8c016108)) (.b (.b (.r 0 false 0xf839ac5a928398a418820) 0xc8c016108) 0x424310)) (.b (.b (.b 0x428310 0xc8c016108) (.r 1 false 0x107b9ac5a928398a418820)) (.r 1 false 0xf839ac5a928398a418820))) (.b (.b (.b (.b 0x428310 0xc8c016108) (.r 1 false 0x107b9ab62928398a418820)) (.r 1 false 0xf839ab62928398a418820)) 0x428310))) (.n 8 [6,11,12,15,16,17] [0x61820a] (.b (.b (.b (.b (.b (.w 0xc94016108) (.b (.r 2 false 0x2307b9ac5a928398a418820) 0xc94016108)) (.b (.b (.r 2 false 0x2117b9ac5a928398a418820) 0xc94016108) (.r 3 false 0x2307b9ac5a928398a418820))) (.b (.b (.b (.r 2 false 0x1f1839ac5a928398a418820) 0xc94016108) (.r 3 false 0x22f839ac5a928398a418820)) (.r 3 false 0x20f8b9ac5a928398a418820))) (.b (.b (.b (.b 0x428310 0xc94016108) (.r 4 false 0x2307b9ac5a928398a418820)) (.r 4 false 0x2117b9ac5a928398a418820)) (.r 4 false 0x1f1839ac5a928398a418820))) (.b (.b (.b (.b (.b 0x428310 0xc94016108) (.r 4 false 0x2307b9ab62928398a418820)) (.r 4 false 0x2117b9ab62928398a418820)) (.r 4 false 0x1f1839ab62928398a418820)) 0x428310)))))))) ⟨a132, a127, a125, a117, a120, trivial⟩ (by decide +kernel)

def aS152 := mk 32 13 0x1895a526418e5315845914448ca12046010020 0x273 0x1cce 0 0
def a152 : Dead 32 3 false aS152 :=
  dead_of_mk (R := [aS144]) (t := (.n 12 [8] [0x63020c] (.w (.b 0x430316 (.r 0 true 0xc4e6b16a010274a0a6))))) ⟨a144, trivial⟩ (by decide +kernel)

def aS153 := mk 32 16 0x1e671925414e568d8358942304a12046010020 0x6f 0xc38e 0 0
def a153 : Dead 32 3 false aS153 :=
  dead_of_mk (R := [aS145]) (t := (.n 14 [4,10,11,12,13] [0x418308] (.b (.b (.b (.b (.w 0xc8401a100) (.w 0xc8401a100)) (.b (.w 0xc8401a100) 0x638206)) (.b (.b (.w 0xc8401a100) (.b (.r 0 false 0x7b9ac5a928398a418820) 0xc8401a100)) (.b (.b (.r 0 false 0x7b98d5a928398a418820) 0xc8401a100) 0x438306))) (.b (.b (.b (.w 0xc8401a100) (.b (.r 0 false 0x7b9ac52d28398a418820) 0xc8401a100)) (.b (.b (.r 0 false 0x7b98d52d28398a418820) 0xc8401a100) 0x438306)) 0x638204)))) ⟨a145, trivial⟩ (by decide +kernel)

def aS154 := mk 32 14 0x1aa6296a6a10539544491a3304a12046010020 0x2433 0x78e 0 0
def a154 : Dead 32 3 false aS154 :=
  dead_of_mk (R := []) (t := (.n 6 [2,3,7,8,9] [0x618200,0x618200,0x61820a,0x61820a,0x618208] (.w (.w (.b 0x868418300 0x868418500))))) trivial (by decide +kernel)

def aS155 := mk 32 14 0x1ac6296a621053954449183304a12046010020 0x1433 0x278e 0 0
def a155 : Dead 32 3 false aS155 :=
  dead_of_mk (R := [aS14, aS70]) (t := (.n 11 [3,8,9,13,2,7] [0x428306,0x428310,0x62c208,0x634214] (.b (.b (.w (.w (.b 0x858610200 0x858a10400))) (.w (.b 0x858610200 0x858a10400))) (.b (.w (.b 0x858414300 0x858814500)) (.b (.n 6 [2,3,7,8,9,13] [0x618200,0x618200,0x61820a,0x61820a,0x618208] (.b (.w (.w (.b 0x858418300 0x858418500))) (.w (.b 0x858418300 0x858418500)))) (.n 3 [6] [0x618200] (.w (.b (.n 15 [2,8,13,7,9,14] [0x63c200,0x620206,0x634206] (.b (.b (.b (.w 0xc8422a006) (.w 0xc8422a006)) (.b (.w 0xc8422a006) (.b 0x878414300 0x878814500))) (.b (.b (.w 0xc8422a006) (.b 0x878410300 0x878810500)) (.b (.b 0xc7402a106 0xc7402a106) (.n 14 [6] [] (.b (.w (.b 0x870a0c202 0x1070a1c202)) (.b 0x43830e (.n 7 [6,16] [0x61820a,0x43830e] (.b 0x43830e (.n 9 [6,16,17] [0x618208] (.b (.b (.w (.b 0xc8c016108 0xc8c016108)) (.b 0x42430e 0x87082450e)) (.b (.b 0xc8c016108 0xc8c016108) (.n 17 [8,2,13] [0x64420a] (.b (.b (.w (.b 0x888610200 0x888a10400)) (.b 0x888610200 0x888a10400)) (.b (.b 0x444316 0x1088430516) (.n 8 [6,16] [0x61820a] (.b (.w 0xc94015f08) (.b (.n 16 [13,2] [0x880a10400] (.b (.b 0x880610200 0x880a10400) (.r 0 true 0xa488828536065a5c7031e3))) 0xc94015f08)))))))))))))))))) (.n 9 [6,15,16] [0x618208] (.b (.b (.w (.w (.b 0xc7c212000 0xc7c212000))) (.w (.b 0xc7c212000 0xc7c212000))) (.b (.w (.b 0xc84212000 0xc84212000)) (.b 0x424306 (.n 2 [6,15,16,17] [0x618200,0x63c200,0x640200] (.b (.w 0xc94212000) (.b (.n 7 [6,17,15,16] [0x61820a,0x61c204] (.b (.b (.w 0xc94016100) (.b (.r 1 false 0x1cb8b59078c4a4988041c25) 0xc94016100)) (.b (.b (.r 1 false 0x1cb8b58f80c4a4988041c25) 0xc94016100) 0x44031e))) 0xc94212000))))))))))))))) ⟨a14, a70, trivial⟩ (by decide +kernel)

def aS156 := mk 32 13 0x62526418e5315845914448ca12046010020 0x273 0x1cce 0 0
def a156 : Dead 32 3 false aS156 :=
  dead_of_mk (R := [aS115]) (t := (.n 8 [3,7,12,2,10,11] [0x424310,0x62020a,0x424310] (.b (.b (.b (.w 0xc6c01a102) (.w 0xc6c01a102)) (.b (.w 0xc6c01a102) (.b 0x840614200 0x840a14400))) (.b (.b (.w 0xc6c01a102) (.b 0xc5421a002 0xc5421a002)) (.b (.b 0xc5c21a002 0xc5c21a002) (.n 11 [] [] (.w (.b 0x42c314 (.n 10 [13,14] [0x42c314,0x42c314] (.w (.b 0x42c314 (.r 0 true 0x107b06e6ad424a0c7200a1)))))))))))) ⟨a115, trivial⟩ (by decide +kernel)

def aS157 := mk 32 13 0x6296a621053954449183304a12046010020 0x1433 0x78e 0 0
def a157 : Dead 32 3 false aS157 :=
  dead_of_mk (R := []) (t := (.n 6 [2,3,7,8,9] [0x618200,0x618200,0x61820a,0x61820a,0x618208] (.w (.w (.b 0x860418300 0x860418500))))) trivial (by decide +kernel)

def aS158 := mk 32 15 0x49505395c368d8258942304a12046010020 0x2f 0x38e 0 0
set_option maxHeartbeats 4000000 in
def a158 : Dead 32 3 false aS158 :=
  dead_of_mk (R := [aS149, aS116, aS110, aS101, aS99, aS131, aS147]) (t := (.n 6 [7,8,9] [] (.b (.b (.b (.w (.w (.b (.r 0 false 0x107b9ac5a928398a418820) (.n 4 [7,8,9,15,16,17] [] (.b (.b (.b (.b (.b (.b (.w (.w (.b (.n 18 [10,11,12,13,14] [] (.b (.b (.b (.b (.b (.w 0xca4012100) (.w 0xca4012100)) (.b (.w 0xca4012100) 0x648206)) (.b (.b (.w 0xca4012100) (.b (.r 1 false 0x9ca307b9ac5a928398a418820) 0xca4012100)) (.b (.b (.r 1 false 0x9ca307b5cc5a928398a418820) 0xca4012100) 0x448306))) (.b (.b (.b (.w 0xca4012100) (.b (.r 1 false 0x9ca307b9ab62928398a418820) 0xca4012100)) (.b (.b (.r 1 false 0x9ca307b5cb62928398a418820) 0xca4012100) 0x448306)) (.b (.b (.b 0x448304 0xca4012100) (.r 2 false 0x9ca307b9ac5a928398a418820)) (.r 2 false 0x9ca307b5cc5a928398a418820)))) (.b (.b (.b (.b (.w 0xca4012100) (.b (.r 1 false 0x9ca307b9aa62d28398a418820) 0xca4012100)) (.b (.b (.r 1 false 0x9ca307b5ca62d28398a418820) 0xca4012100) 0x448306)) (.b (.b (.b 0x448304 0xca4012100) (.r 2 false 0x9ca307b9ac52d28398a418820)) (.r 2 false 0x9ca307b5cc52d28398a418820))) (.b (.b (.b (.b 0x448304 0xca4012100) (.r 2 false 0x9ca307b9ab53128398a418820)) (.r 2 false 0x9ca307b5cb53128398a418820)) 0x448304)))) (.n 11 [7,8,9,15,16,17,18,19,20] [] (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w (.b 0x858418500 0x10b0830414700))) (.w (.b 0x858418500 0x10b0830414700))) (.b (.w (.b 0x858418500 0x10b0830414700)) (.b 0x42c308 0x1058418508))) (.b (.b (.w (.b 0x858418500 0x10b0830414700)) (.b 0x42c308 0x1058418508)) (.b (.b 0x42c308 0x1058418508) 0x42c308))) (.b (.b (.b (.w (.b 0x858414500 0x10b0828410700)) (.b 0x858414500 (.r 3 false 0x2b49ca307b9ac5a928398a418820))) (.b (.b 0x858414500 (.r 3 false 0x2b3a4a307b9ac5a928398a418820)) 0x1058414508)) (.b (.b (.b 0x858414500 (.r 3 false 0x2b2a4e307b9ac5a928398a418820)) 0x1058414508) 0x1058414508))) (.b (.b (.b (.b (.w (.b 0x858414500 0x10b0828410700)) (.b 0x858414500 (.r 3 false 0x2b49ca117b9ac5a928398a418820))) (.b (.b 0x858414500 (.r 3 false 0x2b3a4a117b9ac5a928398a418820)) 0x1058414508)) (.b (.b (.b 0x858414500 (.r 3 false 0x2b2a4e117b9ac5a928398a418820)) 0x1058414508) 0x1058414508)) (.b (.b (.b (.b 0x42c30c 0x1058a1820a) 0x1058a1820a) 0x1058a1820a) 0x1058a1820a))) (.b (.b (.b (.b (.b (.w (.b 0x858414500 0x10b0828410700)) (.b 0x858414500 (.r 3 false 0x2b49c9f1839ac5a928398a418820))) (.b (.b 0x858414500 (.r 3 false 0x2b3a49f1839ac5a928398a418820)) 0x1058414508)) (.b (.b (.b 0x858414500 (.r 3 false 0x2b2a4df1839ac5a928398a418820)) 0x1058414508) 0x1058414508)) (.b (.b (.b (.b 0x42c30c 0x1058a1820a) 0x1058a1820a) 0x1058a1820a) 0x1058a1820a)) (.b (.b (.b (.b (.b 0x42c30c 0x1058a1820a) 0x1058a1820a) 0x1058a1820a) 0x1058a1820a) 0x42c30c))) (.b (.b (.b (.b (.b (.b (.w (.b 0x858418500 0x10b0830410700)) (.b 0x858418500 (.r 3 false 0x2b49c9283b9ac5aa30794c418820))) (.b (.b 0x858418500 (.r 3 false 0x2b3a49283b9ac5aa30794c418820)) 0x1058418508)) (.b (.b (.b 0x858418500 (.r 3 false 0x2b2a4d283b9ac5aa30794c418820)) 0x1058418508) 0x1058418508)) (.b (.b (.b (.b 0x858410500 (.r 3 false 0x2a941e307b9ac5aa939188518820)) (.r 4 false 0x149ca307b9ac5a928398a418820)) (.r 4 false 0x13a4a307b9ac5a928398a418820)) (.r 4 false 0x12a4e307b9ac5a928398a418820))) (.b (.b (.b (.b (.b 0x858410500 (.r 3 false 0x2a941e117b9ac5aa939188518820)) (.r 4 false 0x149ca117b9ac5a928398a418820)) (.r 4 false 0x13a4a117b9ac5a928398a418820)) (.r 4 false 0x12a4e117b9ac5a928398a418820)) 0x1058a18208)) (.b (.b (.b (.b (.b (.b 0x858410500 (.r 3 false 0x2a941df1839ac5aa939188518820)) (.r 4 false 0x149c9f1839ac5a928398a418820)) (.r 4 false 0x13a49f1839ac5a928398a418820)) (.r 4 false 0x12a4df1839ac5a928398a418820)) 0x1058a18208) 0x1058a18208))) (.b (.b (.b (.b (.b (.b (.b (.w (.b 0x858418500 0x10b0830410700)) (.b 0x858418500 (.r 3 false 0x2b49c9093b9ac5aa30794c418820))) (.b (.b 0x858418500 (.r 3 false 0x2b3a49093b9ac5aa30794c418820)) 0x1058418508)) (.b (.b (.b 0x858418500 (.r 3 false 0x2b2a4d093b9ac5aa30794c418820)) 0x1058418508) 0x1058418508)) (.b (.b (.b (.b 0x858410500 (.r 3 false 0x2a849e307b9ac5aa939188518820)) (.r 4 false 0x149ca307b9ac5a909398a418820)) (.r 4 false 0x13a4a307b9ac5a909398a418820)) (.r 4 false 0x12a4e307b9ac5a909398a418820))) (.b (.b (.b (.b (.b 0x858410500 (.r 3 false 0x2a849e117b9ac5aa939188518820)) (.r 4 false 0x149ca117b9ac5a909398a418820)) (.r 4 false 0x13a4a117b9ac5a909398a418820)) (.r 4 false 0x12a4e117b9ac5a909398a418820)) 0x1058a18208)) (.b (.b (.b (.b (.b (.b 0x858410500 (.r 3 false 0x2a849df1839ac5aa939188518820)) (.r 4 false 0x149c9f1839ac5a909398a418820)) (.r 4 false 0x13a49f1839ac5a909398a418820)) (.r 4 false 0x12a4df1839ac5a909398a418820)) 0x1058a18208) 0x1058a18208)) (.b (.b (.b (.b (.b (.b (.b 0x42c30a 0x105841850a) 0x105841850a) 0x105841850a) 0x105841850a) 0x1058a14208) 0x1058a14208) 0x1058a14208))) (.b (.b (.b (.b (.b (.b (.b (.b (.w (.b 0x858418500 0x10b0830410700)) (.b 0x858418500 (.r 3 false 0x2b49c8e9439ac5aa30794c418820))) (.b (.b 0x858418500 (.r 3 false 0x2b3a48e9439ac5aa30794c418820)) 0x1058418508)) (.b (.b (.b 0x858418500 (.r 3 false 0x2b2a4ce9439ac5aa30794c418820)) 0x1058418508) 0x1058418508)) (.b (.b (.b (.b 0x858410500 (.r 3 false 0x2a74a2307b9ac5aa939188518820)) (.r 4 false 0x149ca307b9ac5a8e9418a418820)) (.r 4 false 0x13a4a307b9ac5a8e9418a418820)) (.r 4 false 0x12a4e307b9ac5a8e9418a418820))) (.b (.b (.b (.b (.b 0x858410500 (.r 3 false 0x2a74a2117b9ac5aa939188518820)) (.r 4 false 0x149ca117b9ac5a8e9418a418820)) (.r 4 false 0x13a4a117b9ac5a8e9418a418820)) (.r 4 false 0x12a4e117b9ac5a8e9418a418820)) 0x1058a18208)) (.b (.b (.b (.b (.b (.b 0x858410500 (.r 3 false 0x2a74a1f1839ac5aa939188518820)) (.r 4 false 0x149c9f1839ac5a8e9418a418820)) (.r 4 false 0x13a49f1839ac5a8e9418a418820)) (.r 4 false 0x12a4df1839ac5a8e9418a418820)) 0x1058a18208) 0x1058a18208)) (.b (.b (.b (.b (.b (.b (.b 0x42c30a 0x105841850a) 0x105841850a) 0x105841850a) 0x105841850a) 0x1058a14208) 0x1058a14208) 0x1058a14208)) (.b (.b (.b (.b (.b (.b (.b (.b 0x42c30a 0x105841850a) 0x105841850a) 0x105841850a) 0x105841850a) 0x1058a14208) 0x1058a14208) 0x1058a14208) 0x42c30a))))))) (.w (.b 0x418308 (.r 5 false 0x9ca307b9ac5a928398a418820)))) (.b (.w (.b 0x418308 (.r 5 false 0x9ca117b9ac5a928398a418820))) 0x418308)) (.b (.b (.w (.b 0x418308 (.r 5 false 0x9c9f1839ac5a928398a418820))) 0x418308) 0x418308)) (.b (.b (.b (.w (.b 0x414308 (.r 5 false 0x9c9283b9ac5aa30794c418820))) 0x830414508) 0x830414508) 0x830414508)) (.b (.b (.b (.b (.w (.b 0x414308 (.r 5 false 0x9c9093b9ac5aa30794c418820))) 0x830414508) 0x830414508) 0x830414508) 0x414308)) (.b (.b (.b (.b (.b (.w (.b 0x414308 (.r 5 false 0x9c8e9439ac5aa30794c418820))) 0x830414508) 0x830414508) 0x830414508) 0x414308) 0x414308)))))) (.w (.b 0x41830a (.r 6 false 0x107b9ac5a928398a418820)))) (.b (.w (.b 0x41830a (.r 6 false 0x107b9ac5a909398a418820))) 0x41830a)) (.b (.b (.w (.b 0x41830a (.r 6 false 0x107b9ac5a8e9418a418820))) 0x41830a) 0x41830a)))) ⟨a149, a116, a110, a101, a99, a131, a147, trivial⟩ (by decide +kernel)

def aS159 := mk 32 12 0x16849906394c55914440ca12046010020 0x173 0xcce 0 0
def a159 : Dead 32 3 false aS159 :=
  dead_of_mk (R := [aS137, aS124, aS114]) (t := (.n 9 [3,7,11,2,10] [0x624210,0x62420a,0x624210] (.b (.b (.w 0xc6401a102) (.w 0xc6401a102)) (.b (.w 0xc6401a102) (.b (.n 7 [] [] (.w (.w (.b (.n 3 [12,13] [] (.b (.b (.w 0xc7402210a) (.b (.r 0 false 0x1ac5a928398a418820) 0xc7402210a)) (.b (.b (.r 0 false 0x18d5a928398a418820) 0xc7402210a) 0x41c306))) (.n 14 [2,3,10,11] [] (.b (.b (.b (.b (.w (.w (.b 0x870614200 0x870a14400))) (.w (.b 0x870610200 0x870a10400))) (.b (.w (.b 0x870610200 0x870a10400)) 0x638208)) (.b (.b (.w (.b 0x870410300 0x870810500)) 0x638210) (.b (.b (.r 1 false 0x39ac5a928398a418820) (.r 2 false 0x7b9ac5a928398a418820)) 0x438308))) (.b (.b (.b (.w (.b 0x870410300 0x870810500)) (.b (.r 1 false 0x39ac52d09398a410c20) (.r 2 false 0x7b9ac52d09398a410c20))) 0x638212) 0x638200))))))) 0xc6401a102))))) ⟨a137, a124, a114, trivial⟩ (by decide +kernel)

def aS160 := mk 32 14 0x105395645112468982304a12046010020 0x37 0xf8e 0 0
def a160 : Dead 32 3 false aS160 :=
  dead_of_mk (R := [aS153, aS149]) (t := (.n 3 [6,12,13] [0x618200,0x630200,0x634200] (.w (.w (.b (.r 0 false 0x41dee6b16a4948618820) (.r 1 false 0x83b5907b96a4948610c20)))))) ⟨a153, a149, trivial⟩ (by decide +kernel)

def aS161 := mk 32 13 0x18a5a94649906394c550ca12046010020 0x463 0x18ce 0 0
def a161 : Dead 32 3 false aS161 :=
  dead_of_mk (R := [aS148, aS144, aS143, aS141, aS139]) (t := (.n 7 [4,8,9] [0x414308,0x62020a,0x62420a] (.w (.w (.b (.n 3 [4,8,9,13,14] [0x610200] (.b (.b (.b (.b (.w 0xc7c216000) (.b (.r 0 false 0x39ac5a928398a418820) 0xc7c216000)) (.b (.b (.r 0 false 0x35cc5a928398a418820) 0xc7c216000) 0x41c306)) (.b (.b (.b 0x418306 0xc7c216000) (.r 1 false 0x39ac5a928398a418820)) (.r 1 false 0x35cc5a928398a418820))) (.b (.b (.b (.b 0x418306 0xc7c216000) (.r 1 false 0x39ac5a909398a418820)) (.r 1 false 0x35cc5a909398a418820)) 0x418306))) (.n 3 [4,8,9,13,14,15] [0x610200] (.b (.b (.b (.b (.b (.w 0xc84216000) (.b (.r 2 false 0x7b9ac5a928398a418820) 0xc84216000)) (.b (.b (.r 2 false 0x73dac5a928398a418820) 0xc84216000) (.r 3 false 0x7b9ac5a928398a418820))) (.b (.b (.b (.r 2 false 0x6bdcc5a928398a418820) 0xc84216000) (.r 3 false 0x7b5cc5a928398a418820)) (.r 3 false 0x735ec5a928398a418820))) (.b (.b (.b (.b 0x418306 0xc84216000) (.r 4 false 0x7b9ac5a928398a418820)) (.r 4 false 0x73dac5a928398a418820)) (.r 4 false 0x6bdcc5a928398a418820))) (.b (.b (.b (.b (.b 0x418306 0xc84216000) (.r 4 false 0x7b9ac5a909398a418820)) (.r 4 false 0x73dac5a909398a418820)) (.r 4 false 0x6bdcc5a909398a418820)) 0x418306)))))))) ⟨a148, a144, a143, a141, a139, trivial⟩ (by decide +kernel)

def aS162 := mk 32 12 0x5a94649906394c550ca12046010020 0x463 0x8ce 0 0
def a162 : Dead 32 3 false aS162 :=
  dead_of_mk (R := [aS157, aS79]) (t := (.n 9 [3,7,11,2] [0x428312,0x62420a,0x428312] (.b (.w (.w (.b 0x848614200 0x848a14400))) (.w (.b (.r 0 false 0x204e35a145130c9) (.n 8 [3,7,11,2,12,13] [0x428310,0x62020a,0x428310] (.b (.b (.b (.w (.w (.b 0x840614200 0x840a14400))) (.w (.b 0x840614200 0x840a14400))) (.b (.w (.b 0x840614200 0x840a14400)) 0x424310)) (.b (.b (.w (.b 0x424310 (.n 2 [4] [0x610200] (.b 0x418304 (.n 16 [3,12,13,14,15,7,11] [0x640200,0xc62619204,0xc6a619204,0xc72619204,0xc7a619204] (.b (.b (.w 0xc8a219004) (.w 0xc8a219004)) (.b (.w 0xc8a219004) (.b (.n 4 [3,7,11,12,13,14,15] [0x610200,0x414308] (.b (.b (.b (.b (.b (.w (.w (.b 0x840810500 0x850410500))) (.w (.b 0x848810500 0x1048a20208))) (.b (.w (.b 0x848810500 0x1048a20208)) (.b 0x420308 0x848620208))) (.b (.b (.w (.b 0x840810500 0x1048a20308)) (.b 0x850410300 0x850410500)) (.b (.b 0x850410300 0x850410500) 0x848a20408))) (.b (.b (.b (.w (.b 0x840810500 0x1048a20308)) (.b 0x850410300 0x850410500)) (.b (.b 0x850410300 0x850410500) 0x848a20408)) (.b (.b (.b 0x840810500 0x848620308) 0x1048620308) 0x1048620308))) (.b (.b (.b (.b (.w (.b 0x840810500 (.n 12 [] [] (.w (.w (.b 0x1914862609202 0x1910860a08602)))))) (.b 0x848810500 0x1048a20208)) (.b (.b 0x848810500 0x1048a20208) 0x848620208)) (.b (.b (.b 0x840810500 0x1048a20308) (.r 1 false 0x107b9ac5a928398a418820)) (.r 1 false 0x1073dac5a928398a418820))) (.b (.b (.b (.b 0x840810500 0x1048a20308) (.r 1 false 0x107b98d5a928398a418820)) (.r 1 false 0x1073d8d5a928398a418820)) 0x848620308)))) 0xc8a219004)))))))) 0x424310) 0x424310)))))))) ⟨a157, a79, trivial⟩ (by decide +kernel)

def aS163 := mk 32 13 0x6296a414e551124304a12046010020 0x433 0x78e 0 0
def a163 : Dead 32 3 false aS163 :=
  dead_of_mk (R := [aS157, aS155]) (t := (.n 12 [9,2,3,7,8] [0x630208] (.b (.b (.b (.b (.w (.w (.b 0x860610200 0x860a10400))) (.w (.b 0x860610200 0x860a10400))) (.b (.w (.b 0x860610200 0x860a10400)) 0x63020a)) (.b (.b (.w (.b 0x860414300 0x860814500)) (.b (.r 0 false 0xc5a928398a418820) (.r 1 false 0x1ac5a928398a418820))) (.b (.b (.r 0 false 0xc5a927418a418820) (.r 1 false 0x1ac5a927418a418820)) 0x43030a))) (.b (.b (.b (.w (.b 0x860414300 0x860814500)) (.b (.r 0 false 0xc5a928398a410c20) (.r 1 false 0x1ac5a928398a410c20))) (.b (.b (.r 0 false 0xc5a927418a410c20) (.r 1 false 0x1ac5a927418a410c20)) 0x43030a)) 0x630200)))) ⟨a157, a155, trivial⟩ (by decide +kernel)

def aS164 := mk 32 12 0x125414e558942304a12046010020 0x27 0x38e 0 0
set_option maxHeartbeats 4000000 in
def a164 : Dead 32 3 false aS164 :=
  dead_of_mk (R := [aS153, aS126, aS113, aS112, aS133, aS150, aS158]) (t := (.n 3 [4,6,10,11] [0x610200,0x618200,0x628200,0x62c200] (.w (.w (.b (.n 6 [7,8,9] [] (.b (.b (.b (.w (.w (.b (.r 0 false 0x7b9ac5a928398a418820) (.n 4 [7,8,9,14,15,16] [] (.b (.b (.b (.b (.b (.b (.w (.w (.b (.n 17 [10,11,12,13] [] (.b (.b (.b (.b (.w 0xc9c012100) (.w 0xc9c012100)) (.b (.w 0xc9c012100) 0x644206)) (.b (.b (.w 0xc9c012100) (.b (.r 1 false 0x4a307b9ac5a928398a418820) 0xc9c012100)) (.b (.b (.r 1 false 0x4a307b98d5a928398a418820) 0xc9c012100) 0x444306))) (.b (.b (.b (.w 0xc9c012100) (.b (.r 1 false 0x4a307b9ac52d28398a418820) 0xc9c012100)) (.b (.b (.r 1 false 0x4a307b98d52d28398a418820) 0xc9c012100) 0x444306)) 0x644204))) (.n 12 [7,8,9,14,15,16,17,18,19] [] (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w (.b 0x860418500 0x10c0830414700))) (.w (.b 0x860418500 0x10c0830414700))) (.b (.w (.b 0x860418500 0x10c0830414700)) (.b 0x430308 0x1060418508))) (.b (.b (.w (.b 0x860418500 0x10c0830414700)) (.b 0x430308 0x1060418508)) (.b (.b 0x430308 0x1060418508) 0x430308))) (.b (.b (.b (.w (.b 0x860414500 0x10c0828410700)) (.b 0x860414500 (.r 2 false 0x149ca307b9ac5a928398a418820))) (.b (.b 0x860414500 (.r 2 false 0x1494e307b9ac5a928398a418820)) 0x1060414508)) (.b (.b (.b 0x860414500 (.r 2 false 0x148ce507b9ac5a928398a418820)) 0x1060414508) 0x1060414508))) (.b (.b (.b (.b (.w (.b 0x860414500 0x10c0828410700)) (.b 0x860414500 (.r 2 false 0x149ca2f839ac5a928398a418820))) (.b (.b 0x860414500 (.r 2 false 0x1494e2f839ac5a928398a418820)) 0x1060414508)) (.b (.b (.b 0x860414500 (.r 2 false 0x148ce4f839ac5a928398a418820)) 0x1060414508) 0x1060414508)) (.b (.b (.b (.b 0x43030c 0x1060a1820a) 0x1060a1820a) 0x1060a1820a) 0x1060a1820a))) (.b (.b (.b (.b (.b (.w (.b 0x860414500 0x10c0828410700)) (.b 0x860414500 (.r 2 false 0x149ca2e83dac5a928398a418820))) (.b (.b 0x860414500 (.r 2 false 0x1494e2e83dac5a928398a418820)) 0x1060414508)) (.b (.b (.b 0x860414500 (.r 2 false 0x148ce4e83dac5a928398a418820)) 0x1060414508) 0x1060414508)) (.b (.b (.b (.b 0x43030c 0x1060a1820a) 0x1060a1820a) 0x1060a1820a) 0x1060a1820a)) (.b (.b (.b (.b (.b 0x43030c 0x1060a1820a) 0x1060a1820a) 0x1060a1820a) 0x1060a1820a) 0x43030c))) (.b (.b (.b (.b (.b (.b (.w (.b 0x860418500 0x10c0830410700)) (.b 0x860418500 (.r 2 false 0x149ca2941dac5aa0f714c418820))) (.b (.b 0x860418500 (.r 2 false 0x1494e2941dac5aa0f714c418820)) 0x1060418508)) (.b (.b (.b 0x860418500 (.r 2 false 0x148ce4941dac5aa0f714c418820)) 0x1060418508) 0x1060418508)) (.b (.b (.b (.b 0x860410500 (.r 2 false 0x144a0f07b9ac5aa728988518820)) (.r 3 false 0x9ca307b9ac5a928398a418820)) (.r 3 false 0x94e307b9ac5a928398a418820)) (.r 3 false 0x8ce507b9ac5a928398a418820))) (.b (.b (.b (.b (.b 0x860410500 (.r 2 false 0x144a0ef839ac5aa728988518820)) (.r 3 false 0x9ca2f839ac5a928398a418820)) (.r 3 false 0x94e2f839ac5a928398a418820)) (.r 3 false 0x8ce4f839ac5a928398a418820)) 0x1060a18208)) (.b (.b (.b (.b (.b (.b 0x860410500 (.r 2 false 0x144a0ee83dac5aa728988518820)) (.r 3 false 0x9ca2e83dac5a928398a418820)) (.r 3 false 0x94e2e83dac5a928398a418820)) (.r 3 false 0x8ce4e83dac5a928398a418820)) 0x1060a18208) 0x1060a18208))) (.b (.b (.b (.b (.b (.b (.b (.w (.b 0x860418500 0x10c0830410700)) (.b 0x860418500 (.r 2 false 0x149ca2849dac5aa0f714c418820))) (.b (.b 0x860418500 (.r 2 false 0x1494e2849dac5aa0f714c418820)) 0x1060418508)) (.b (.b (.b 0x860418500 (.r 2 false 0x148ce4849dac5aa0f714c418820)) 0x1060418508) 0x1060418508)) (.b (.b (.b (.b 0x860410500 (.r 2 false 0x14424f07b9ac5aa728988518820)) (.r 3 false 0x9ca307b9ac5a909398a418820)) (.r 3 false 0x94e307b9ac5a909398a418820)) (.r 3 false 0x8ce507b9ac5a909398a418820))) (.b (.b (.b (.b (.b 0x860410500 (.r 2 false 0x14424ef839ac5aa728988518820)) (.r 3 false 0x9ca2f839ac5a909398a418820)) (.r 3 false 0x94e2f839ac5a909398a418820)) (.r 3 false 0x8ce4f839ac5a909398a418820)) 0x1060a18208)) (.b (.b (.b (.b (.b (.b 0x860410500 (.r 2 false 0x14424ee83dac5aa728988518820)) (.r 3 false 0x9ca2e83dac5a909398a418820)) (.r 3 false 0x94e2e83dac5a909398a418820)) (.r 3 false 0x8ce4e83dac5a909398a418820)) 0x1060a18208) 0x1060a18208)) (.b (.b (.b (.b (.b (.b (.b 0x43030a 0x106041850a) 0x106041850a) 0x106041850a) 0x106041850a) 0x1060a14208) 0x1060a14208) 0x1060a14208))) (.b (.b (.b (.b (.b (.b (.b (.b (.w (.b 0x860418500 0x10c0830410700)) (.b 0x860418500 (.r 2 false 0x149ca274a1ac5aa0f714c418820))) (.b (.b 0x860418500 (.r 2 false 0x1494e274a1ac5aa0f714c418820)) 0x1060418508)) (.b (.b (.b 0x860418500 (.r 2 false 0x148ce474a1ac5aa0f714c418820)) 0x1060418508) 0x1060418508)) (.b (.b (.b (.b 0x860410500 (.r 2 false 0x143a5107b9ac5aa728988518820)) (.r 3 false 0x9ca307b9ac5a8e9418a418820)) (.r 3 false 0x94e307b9ac5a8e9418a418820)) (.r 3 false 0x8ce507b9ac5a8e9418a418820))) (.b (.b (.b (.b (.b 0x860410500 (.r 2 false 0x143a50f839ac5aa728988518820)) (.r 3 false 0x9ca2f839ac5a8e9418a418820)) (.r 3 false 0x94e2f839ac5a8e9418a418820)) (.r 3 false 0x8ce4f839ac5a8e9418a418820)) 0x1060a18208)) (.b (.b (.b (.b (.b (.b 0x860410500 (.r 2 false 0x143a50e83dac5aa728988518820)) (.r 3 false 0x9ca2e83dac5a8e9418a418820)) (.r 3 false 0x94e2e83dac5a8e9418a418820)) (.r 3 false 0x8ce4e83dac5a8e9418a418820)) 0x1060a18208) 0x1060a18208)) (.b (.b (.b (.b (.b (.b (.b 0x43030a 0x106041850a) 0x106041850a) 0x106041850a) 0x106041850a) 0x1060a14208) 0x1060a14208) 0x1060a14208)) (.b (.b (.b (.b (.b (.b (.b (.b 0x43030a 0x106041850a) 0x106041850a) 0x106041850a) 0x106041850a) 0x1060a14208) 0x1060a14208) 0x1060a14208) 0x43030a))))))) (.w (.b 0x418308 (.r 4 false 0x4a307b9ac5a928398a418820)))) (.b (.w (.b 0x418308 (.r 4 false 0x4a2f839ac5a928398a418820))) 0x418308)) (.b (.b (.w (.b 0x418308 (.r 4 false 0x4a2e83dac5a928398a418820))) 0x418308) 0x418308)) (.b (.b (.b (.w (.b 0x414308 (.r 4 false 0x4a2941dac5aa0f714c418820))) 0x830414508) 0x830414508) 0x830414508)) (.b (.b (.b (.b (.w (.b 0x414308 (.r 4 false 0x4a2849dac5aa0f714c418820))) 0x830414508) 0x830414508) 0x830414508) 0x414308)) (.b (.b (.b (.b (.b (.w (.b 0x414308 (.r 4 false 0x4a274a1ac5aa0f714c418820))) 0x830414508) 0x830414508) 0x830414508) 0x414308) 0x414308)))))) (.w (.b 0x41830a (.r 5 false 0x7b9ac5a928398a418820)))) (.b (.w (.b 0x41830a (.r 5 false 0x7b9ac5a909398a418820))) 0x41830a)) (.b (.b (.w (.b 0x41830a (.r 5 false 0x7b9ac5a8e9418a418820))) 0x41830a) 0x41830a))) (.r 6 false 0x2d4e6b128398a410c20)))))) ⟨a153, a126, a113, a112, a133, a150, a158, trivial⟩ (by decide +kernel)

def aS165 := mk 32 7 0x304a12046010020 3 0xe 0 0
set_option maxHeartbeats 4000000 in
def a165 : Dead 32 3 false aS165 :=
  dead_of_mk (R := [aS163, aS154, aS151, aS160, aS149, aS146, aS164, aS158, aS109, aS102, aS89, aS88, aS123, aS142]) (t := (.n 5 [2,3] [0x614200,0x614200] (.w (.w (.b (.n 4 [2,3,7,8] [0x610200,0x610200,0x414308,0x414308] (.w (.w (.b (.n 10 [6] [0x618208] (.w (.w (.b (.r 0 false 0xc5a928398a418820) (.n 13 [9,2,3,7,8] [0x634208] (.b (.b (.b (.b (.w (.w (.b 0x868610200 0x868a10400))) (.w (.b 0x868610200 0x868a10400))) (.b (.w (.b 0x868610200 0x868a10400)) 0x63420a)) (.b (.b (.w (.b 0x868414300 0x868814500)) (.b (.r 1 false 0x1ac5a928398a418820) (.r 2 false 0x39ac5a928398a418820))) (.b (.b (.r 1 false 0x1ac5a927418a418820) (.r 2 false 0x39ac5a927418a418820)) 0x43430a))) (.b (.b (.b (.w (.b 0x868414300 0x868814500)) (.b (.r 1 false 0x1ac5a928398a410c20) (.r 2 false 0x39ac5a928398a410c20))) (.b (.b (.r 1 false 0x1ac5a927418a410c20) (.r 2 false 0x39ac5a927418a410c20)) 0x43430a)) 0x634200))))))) (.n 2 [6] [0x618200] (.w (.w (.b (.r 3 false 0x1ac5a928398a418820) (.n 3 [6,12,13,14] [0x618200,0x630200,0x634200,0x638200] (.w (.w (.b (.r 4 false 0x83c1ee6b16a4948618820) (.r 5 false 0x1078c1ee6b16a4988518820))))))))))))) (.n 2 [4,6] [0x610200,0x618200] (.w (.w (.b (.r 6 false 0x5a928398a418820) (.n 3 [4,6,10,11,12] [0x610200,0x618200,0x628200,0x62c200,0x630200] (.w (.w (.b (.r 7 false 0x39ac5a928398a418820) (.n 4 [7,8,9] [] (.b (.b (.b (.w (.w (.b (.r 5 false 0x2307b9ac5a928398a418820) (.n 6 [7,8,9,16,17,18] [] (.b (.b (.b (.b (.b (.b (.w (.w (.b (.n 19 [10,11,12,13,14,15] [] (.b (.b (.b (.b (.b (.b (.w 0xcac01a100) (.w 0xcac01a100)) (.b (.w 0xcac01a100) (.b 0x44c306 0xcac01a100))) (.b (.b (.w 0xcac01a100) (.b 0x44c306 0xcac01a100)) (.b (.b 0x44c306 0xcac01a100) 0x44c306))) (.b (.b (.b (.w 0xcac01a100) (.b (.r 8 false 0x149ca307b9ac5a928398a418820) 0xcac01a100)) (.b (.b (.r 8 false 0x149ca3073dac5a928398a418820) 0xcac01a100) (.r 9 false 0x149ca307b9ac5a928398a418820))) (.b (.b (.b (.r 8 false 0x149ca306bdcc5a928398a418820) 0xcac01a100) (.r 9 false 0x149ca307b5cc5a928398a418820)) (.r 9 false 0x149ca30735ec5a928398a418820)))) (.b (.b (.b (.b (.w 0xcac01a100) (.b (.r 8 false 0x149ca307b9ab62928398a418820) 0xcac01a100)) (.b (.b (.r 8 false 0x149ca3073dab62928398a418820) 0xcac01a100) (.r 9 false 0x149ca307b9ab62928398a418820))) (.b (.b (.b (.r 8 false 0x149ca306bdcb62928398a418820) 0xcac01a100) (.r 9 false 0x149ca307b5cb62928398a418820)) (.r 9 false 0x149ca30735eb62928398a418820))) (.b (.b (.b (.b 0x44c304 0xcac01a100) (.r 9 false 0x149ca3062d4f73528398a410c20)) (.r 9 false 0x149ca3062d4e7b528398a410c20)) (.r 9 false 0x149ca3062d4d7b928398a410c20)))) (.b (.b (.b (.b (.b (.w 0xcac01a100) (.b (.r 8 false 0x149ca307b9aa62d28398a418820) 0xcac01a100)) (.b (.b (.r 8 false 0x149ca3073daa62d28398a418820) 0xcac01a100) (.r 9 false 0x149ca307b9aa62d28398a418820))) (.b (.b (.b (.r 8 false 0x149ca306bdca62d28398a418820) 0xcac01a100) (.r 9 false 0x149ca307b5ca62d28398a418820)) (.r 9 false 0x149ca30735ea62d28398a418820))) (.b (.b (.b (.b 0x44c304 0xcac01a100) (.r 9 false 0x149ca306296f73528398a410c20)) (.r 9 false 0x149ca306296e7b528398a410c20)) (.r 9 false 0x149ca306296d7b928398a410c20))) (.b (.b (.b (.b (.b 0x44c304 0xcac01a100) (.r 9 false 0x149ca305a98f73528398a410c20)) (.r 9 false 0x149ca305a98e7b528398a410c20)) (.r 9 false 0x149ca305a98d7b928398a410c20)) 0x44c304)))) (.n 13 [7,8,9,16,17,18,19,20,21] [] (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w (.b 0x868418500 0x10d0830414700))) (.w (.b 0x868414500 0x10d0828410700))) (.b (.w (.b 0x868414500 0x10d0828410700)) (.b 0x43430c 0x1068a1820a))) (.b (.b (.w (.b 0x868414500 0x10d0828410700)) (.b 0x43430c 0x1068a1820a)) (.b (.b 0x43430c 0x1068a1820a) 0x43430c))) (.b (.b (.b (.w (.b 0x868418500 0x10d0830414700)) (.b 0x868414500 (.r 10 false 0x5ab49ca307b9ac5a928398a418820))) (.b (.b 0x868414500 (.r 10 false 0x5a959ca307b9ac5a928398a418820)) 0x1068a1820a)) (.b (.b (.b 0x868414500 (.r 10 false 0x5a75a4a307b9ac5a928398a418820)) 0x1068a1820a) 0x1068a1820a))) (.b (.b (.b (.b (.w (.b 0x868418500 0x10d0830414700)) (.b 0x868414500 (.r 10 false 0x5ab49c6507b9ac5a928398a418820))) (.b (.b 0x868414500 (.r 10 false 0x5a959c6507b9ac5a928398a418820)) 0x1068a1820a)) (.b (.b (.b 0x868414500 (.r 10 false 0x5a75a46507b9ac5a928398a418820)) 0x1068a1820a) 0x1068a1820a)) (.b (.b (.b (.b 0x434308 0x1068418508) 0x1068414508) 0x1068414508) 0x1068414508))) (.b (.b (.b (.b (.b (.w (.b 0x868418500 0x10d0830414700)) (.b 0x868414500 (.r 10 false 0x5ab49c2517b9ac5a928398a418820))) (.b (.b 0x868414500 (.r 10 false 0x5a959c2517b9ac5a928398a418820)) 0x1068a1820a)) (.b (.b (.b 0x868414500 (.r 10 false 0x5a75a42517b9ac5a928398a418820)) 0x1068a1820a) 0x1068a1820a)) (.b (.b (.b (.b 0x434308 0x1068418508) 0x1068414508) 0x1068414508) 0x1068414508)) (.b (.b (.b (.b (.b 0x434308 0x1068418508) 0x1068414508) 0x1068414508) 0x1068414508) 0x434308))) (.b (.b (.b (.b (.b (.b (.w (.b 0x868418500 0x10d0830410700)) (.b 0x868410500 (.r 10 false 0x5ab49a5077b9ac5aa518188518820))) (.b (.b 0x868410500 (.r 10 false 0x5a959a5077b9ac5aa518188518820)) 0x1068a18208)) (.b (.b (.b 0x868410500 (.r 10 false 0x5a75a25077b9ac5aa518188518820)) 0x1068a18208) 0x1068a18208)) (.b (.b (.b (.b 0x868418500 (.r 10 false 0x59283ca307b9ac5aab4994c418820)) (.r 11 false 0x2b49ca307b9ac5a928398a418820)) (.r 11 false 0x2959ca307b9ac5a928398a418820)) (.r 11 false 0x275a4a307b9ac5a928398a418820))) (.b (.b (.b (.b (.b 0x868418500 (.r 10 false 0x59283c6507b9ac5aab4994c418820)) (.r 11 false 0x2b49c6507b9ac5a928398a418820)) (.r 11 false 0x2959c6507b9ac5a928398a418820)) (.r 11 false 0x275a46507b9ac5a928398a418820)) 0x1068418508)) (.b (.b (.b (.b (.b (.b 0x868418500 (.r 10 false 0x59283c2517b9ac5aab4994c418820)) (.r 11 false 0x2b49c2517b9ac5a928398a418820)) (.r 11 false 0x2959c2517b9ac5a928398a418820)) (.r 11 false 0x275a42517b9ac5a928398a418820)) 0x1068418508) 0x1068418508))) (.b (.b (.b (.b (.b (.b (.b (.w (.b 0x868418500 0x10d0830410700)) (.b 0x868410500 (.r 10 false 0x5ab49a1277b9ac5aa518188518820))) (.b (.b 0x868410500 (.r 10 false 0x5a959a1277b9ac5aa518188518820)) 0x1068a18208)) (.b (.b (.b 0x868410500 (.r 10 false 0x5a75a21277b9ac5aa518188518820)) 0x1068a18208) 0x1068a18208)) (.b (.b (.b (.b 0x868418500 (.r 10 false 0x59093ca307b9ac5aab4994c418820)) (.r 11 false 0x2b49ca307b9ac5a909398a418820)) (.r 11 false 0x2959ca307b9ac5a909398a418820)) (.r 11 false 0x275a4a307b9ac5a909398a418820))) (.b (.b (.b (.b (.b 0x868418500 (.r 10 false 0x59093c6507b9ac5aab4994c418820)) (.r 11 false 0x2b49c6507b9ac5a909398a418820)) (.r 11 false 0x2959c6507b9ac5a909398a418820)) (.r 11 false 0x275a46507b9ac5a909398a418820)) 0x1068418508)) (.b (.b (.b (.b (.b (.b 0x868418500 (.r 10 false 0x59093c2517b9ac5aab4994c418820)) (.r 11 false 0x2b49c2517b9ac5a909398a418820)) (.r 11 false 0x2959c2517b9ac5a909398a418820)) (.r 11 false 0x275a42517b9ac5a909398a418820)) 0x1068418508) 0x1068418508)) (.b (.b (.b (.b (.b (.b (.b 0x43430a 0x106841850a) 0x1068a14208) 0x1068a14208) 0x1068a14208) 0x106841850a) 0x106841850a) 0x106841850a))) (.b (.b (.b (.b (.b (.b (.b (.b (.w (.b 0x868418500 0x10d0830410700)) (.b 0x868410500 (.r 10 false 0x5ab499d287b9ac5aa518188518820))) (.b (.b 0x868410500 (.r 10 false 0x5a9599d287b9ac5aa518188518820)) 0x1068a18208)) (.b (.b (.b 0x868410500 (.r 10 false 0x5a75a1d287b9ac5aa518188518820)) 0x1068a18208) 0x1068a18208)) (.b (.b (.b (.b 0x868418500 (.r 10 false 0x58e944a307b9ac5aab4994c418820)) (.r 11 false 0x2b49ca307b9ac5a8e9418a418820)) (.r 11 false 0x2959ca307b9ac5a8e9418a418820)) (.r 11 false 0x275a4a307b9ac5a8e9418a418820))) (.b (.b (.b (.b (.b 0x868418500 (.r 10 false 0x58e9446507b9ac5aab4994c418820)) (.r 11 false 0x2b49c6507b9ac5a8e9418a418820)) (.r 11 false 0x2959c6507b9ac5a8e9418a418820)) (.r 11 false 0x275a46507b9ac5a8e9418a418820)) 0x1068418508)) (.b (.b (.b (.b (.b (.b 0x868418500 (.r 10 false 0x58e9442517b9ac5aab4994c418820)) (.r 11 false 0x2b49c2517b9ac5a8e9418a418820)) (.r 11 false 0x2959c2517b9ac5a8e9418a418820)) (.r 11 false 0x275a42517b9ac5a8e9418a418820)) 0x1068418508) 0x1068418508)) (.b (.b (.b (.b (.b (.b (.b 0x43430a 0x106841850a) 0x1068a14208) 0x1068a14208) 0x1068a14208) 0x106841850a) 0x106841850a) 0x106841850a)) (.b (.b (.b (.b (.b (.b (.b (.b 0x43430a 0x106841850a) 0x1068a14208) 0x1068a14208) 0x1068a14208) 0x106841850a) 0x106841850a) 0x106841850a) 0x43430a))))))) (.w (.b 0x418308 (.r 12 false 0x149ca307b9ac5a928398a418820)))) (.b (.w (.b 0x418308 (.r 12 false 0x149c6507b9ac5a928398a418820))) 0x418308)) (.b (.b (.w (.b 0x418308 (.r 12 false 0x149c2517b9ac5a928398a418820))) 0x418308) 0x418308)) (.b (.b (.b (.w (.b 0x41830a (.r 12 false 0x149a5077b9ac5aa518188518820))) 0x1430414208) 0x1430414208) 0x1430414208)) (.b (.b (.b (.b (.w (.b 0x41830a (.r 12 false 0x149a1277b9ac5aa518188518820))) 0x1430414208) 0x1430414208) 0x1430414208) 0x41830a)) (.b (.b (.b (.b (.b (.w (.b 0x41830a (.r 12 false 0x1499d287b9ac5aa518188518820))) 0x1430414208) 0x1430414208) 0x1430414208) 0x41830a) 0x41830a)))))) (.w (.b 0x414308 (.r 13 false 0x2307b9ac5a928398a418820)))) (.b (.w (.b 0x414308 (.r 13 false 0x2307b9ac5a909398a418820))) 0x414308)) (.b (.b (.w (.b 0x414308 (.r 13 false 0x2307b9ac5a8e9418a418820))) 0x414308) 0x414308)))))))))))))))) ⟨a163, a154, a151, a160, a149, a146, a164, a158, a109, a102, a89, a88, a123, a142, trivial⟩ (by decide +kernel)

def aS166 := mk 32 4 0x6010020 1 0xe 0 0
def a166 : Dead 32 3 false aS166 :=
  dead_of_mk (R := [aS159, aS156, aS152, aS162, aS161, aS163, aS160, aS164, aS165]) (t := (.n 1 [] [] (.w (.w (.b (.n 5 [2,3] [0x614200,0x614200] (.w (.w (.b (.n 6 [4] [0x414308] (.w (.w (.b (.n 4 [2,3,7] [0x610200,0x610200,0x414308] (.w (.w (.b (.n 8 [7,2,3,10,11] [0x62020a] (.b (.b (.b (.b (.w 0xc6401a102) (.w 0xc6401a102)) (.b (.w 0xc6401a102) 0x620208)) (.b (.b (.w 0xc6401a102) (.b (.r 0 false 0x5a928398a418820) 0xc6401a102)) (.b (.b (.r 0 false 0x52d28398a418820) 0xc6401a102) 0x420308))) (.b (.b (.b (.w 0xc6401a102) (.b (.r 0 false 0x5a928398a410c20) 0xc6401a102)) (.b (.b (.r 0 false 0x52d28398a410c20) 0xc6401a102) 0x420308)) 0x620200))) (.n 9 [7,2,3,10,11,12] [0x62420a] (.b (.b (.b (.b (.b (.w 0xc6c01a102) (.w 0xc6c01a102)) (.b (.w 0xc6c01a102) (.b 0x848614200 0x848a14400))) (.b (.b (.w 0xc6c01a102) (.b 0x848614200 0x848a14400)) (.b (.b 0x848614200 0x848a14400) 0x424308))) (.b (.b (.b (.w 0xc6c01a102) (.b (.r 1 false 0xc5a928398a418820) 0xc6c01a102)) (.b (.b (.r 1 false 0xb62928398a418820) 0xc6c01a102) (.r 2 false 0xc5a928398a418820))) (.b (.b (.b (.r 1 false 0xa62d28398a418820) 0xc6c01a102) (.r 2 false 0xc52d28398a418820)) (.r 2 false 0xb53128398a418820)))) (.b (.b (.b (.b (.w 0xc6c01a102) (.b (.r 1 false 0xc5a928398a410c20) 0xc6c01a102)) (.b (.b (.r 1 false 0xb62928398a410c20) 0xc6c01a102) (.r 2 false 0xc5a928398a410c20))) (.b (.b (.b (.r 1 false 0xa62d28398a410c20) 0xc6c01a102) (.r 2 false 0xc52d28398a410c20)) (.r 2 false 0xb53128398a410c20))) 0x624200))))))) (.n 10 [7,2,3] [0x62820a] (.b (.b (.w (.w (.b 0x850614200 0x850a14400))) (.w (.b (.r 3 false 0x5a928398a418820) (.r 4 false 0xc5a928398a418820)))) (.b (.w (.b (.r 3 false 0x5a928398a410c20) (.r 4 false 0xc5a928398a410c20))) 0x628200))))))) (.n 8 [4] [0x620202] (.w (.w (.b (.n 6 [4,9,10] [0x618202,0x42030c,0x42030c] (.w (.w (.b (.r 5 true 0x31008c59cc1524a8) (.r 6 true 0x626b16a49d06200a1))))) (.r 7 true 0x1896a49d06200a1))))))))) (.r 8 false 0x18a418820)))))) ⟨a159, a156, a152, a162, a161, a163, a160, a164, a165, trivial⟩ (by decide +kernel)

end Med

namespace Med
def bS0 := mk 64 56 0xdf5db5df4db4defdaec6bd29d68ce8ca8d67d26ce6ca6b65ae5aa5be4ba4b24be3ba3b63b22ae2aa2a61a219e09a0c5fc1fc5ec1e95d91d8dc89c7db75b71b85a81a79a8598197d9798758718b97bd6b55b15d94594dd35d3a529d2b51b11ccfacfa4e9ce6cd68d64c60c54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0xf0fbfffffeffff 0xc303fc0fe3833a 0 0
def b0 : Dead 64 4 false bS0 :=
  dead_of_mk (R := []) (t := (.n 49 [51,50] [0x1198aac238] (.b (.w 0x2340d912b84582ab10e084c51c) (.n 50 [16] [] (.b (.w 0x990a805382132060818900) (.n 16 [42] [] (.b (.w 0xd908ac554) (.n 42 [48] [] (.b (.w 0x1158aa833c) (.n 48 [51] [] (.b (.w 0xd9a0ad154) .e))))))))))) trivial (by decide +kernel)

def bS1 := mk 64 56 0xdf5db5df4db4defdaed29d68ce8ca8d67d26ce6ca6b65ae5aa5be4ba4b24be3ba3b63b22ae2aa2a61a219e09a0c5fc1fc5ec1e95d91d8dc89c7db75b71b85a81a79a8598197d9798758718b97bd6b55b15d94594dd35d3a529d2b51b11ccfacfa4e9ce6cd68d64c60c54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0xf0f3fffffeffff 0xc303fc0fe3833a 0 0
def b1 : Dead 64 4 false bS1 :=
  dead_of_mk (R := [bS0]) (t := (.n 43 [48,49] [] (.b (.b (.w 0x22e1158c78b2620e3461618e00) (.r 0 false 0xdf6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xdf6d74cf2c31beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)))) ⟨b0, trivial⟩ (by decide +kernel)

def bS2 := mk 64 56 0xd33d72c6dc2dbecbaccebcabceacaac29ba9de7c27ba7ae5c64be4aa4c63be3ae3aa2a61a219e09a0b5fb1fb5eb1e95d91d8dc89c7db75b71b85a81a79a8598197d9798758718c17bd7c56b96dd5d95c94cd3952892dd1d91d504d0d0f50f94e88e6cd68d64c60c54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0xffcbfffffffff 0xc33fc0fe3833a 0 0
def b2 : Dead 64 4 false bS2 :=
  dead_of_mk (R := []) (t := (.n 55 [38,40] [0x11b8a80218] (.b (.w 0x11b88844383932c60e1ca00) (.n 41 [52,53,54] [0x56832e0cf082c70e,0x56a32e0cf082c70e] (.b (.w 0x11b8ad835c) (.n 54 [40,38] [0x4dc36c] (.b (.w 0x11b08804383932c60e1ca00) (.n 38 [52,53] [] (.b (.b (.w 0xdc0cc47603aa1900c38718) (.w 0xda0ec466032a1d00e38618)) (.b (.w 0xda8ec466032a1d00e38618) (.n 52 [40] [] (.b (.w 0x11a08844383932c60e1ca00) (.n 40 [53] [] (.b (.w 0x45ba0d836a) .e)))))))))))))) trivial (by decide +kernel)

def bS3 := mk 64 56 0xd33d72c6dc2dbecbaccebcabceacaaba9ba7ae5c64be4aa4c63be3ae3aa2a61a219e09a0b5fb1fb5eb1e95d91d8dc89c7db75b71b85a81a79a8598197d9798758718c17bd7c56b96dd5d95c94cd3952892dd1d91d504d0d0f50f94e88e6cd68d64c60c54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0xefc3fffffffff 0xc33fc0fe3833a 0 0
def b3 : Dead 64 4 false bS3 :=
  dead_of_mk (R := [bS2]) (t := (.n 48 [38,40,39,41] [0x416a2b034c,0x416a2b0350] (.b (.b (.w 0xdc20b5158) (.w 0x11808804383932c60e1ca00)) (.b (.w 0x11808844383932c60e1ca00) (.n 39 [52,53,54,55] [0x56832e0cf082c70e,0x56a32e0cf082c70e] (.b (.b (.w 0x37032f2d50c80b3c41c2098a38516) (.r 0 false 0xdf6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xdb7d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040))))))) ⟨b2, trivial⟩ (by decide +kernel)

def bS4 := mk 64 56 0xdf5db5df4db4defd29d68ce8ca8d67d26ce6ca6b65ae5aa5be4ba4b24be3ba3b63b22ae2aa2a61a219e09a0c5fc1fc5ec1e95d91d8dc89c7db75b71b85a81a79a8598197d9798758718dd35d3a529d2a4e9ce6cd68d64c60c54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0xb003ffff0c7fff 0xc303fc0fe3833a 0 0
def b4 : Dead 64 4 false bS4 :=
  dead_of_mk (R := [bS1]) (t := (.n 20 [15,16,17,21,23,48,49,22,54] [0x14a084c20c,0x14a084c20c,0x14a084c20c,0x14a084c216,0x450326,0x8f0a50426,0x8f0a50426] (.b (.b (.w 0xae0d522281118888b362192049014902) (.w 0x10a0a4c20e)) (.b (.w 0x9a0850526) (.n 22 [42,43,44,45,46,50,51,47] [0x9b8a5c42c,0x9b8a5c42c,0x1120a8c32c,0x1120a8c22c,0x46e3a31110c5850a,0x46e3a610c8c5850a,0x46e3a610c8c5850a] (.b (.w 0xdc0a805382142060818900) (.n 23 [42,43,44,45,50,51,46] [0x4683af155087040e,0x4683af155887040e,0x1178ab8326,0x1178ab8326,0x1178ab8326,0x1178ab8326] (.b (.w 0x1178ab8326) (.n 46 [15,16,17,21,48,49,54] [0x970850526,0x970850526,0x970a2840e,0x97082850e,0x970850526,0x970850526] (.b (.w 0x970850526) (.n 17 [42,43,50,51,44,45] [0x4683ae1550870414,0x4683ae1558870414,0x4682b21d70470414,0x4682b31d70470414] (.b (.b (.w 0xdc0cd075c3a01860c28700) (.w 0x1da0cb83583201c60e28600)) (.b (.w 0x1da0cb835a3201c60e28600) (.n 44 [15,16,48,49,21] [0x960a2840e,0x960a2840e,0x960a2840e,0x960a2840e] (.b (.w 0x960a2840e) (.n 21 [42,43,50,51,45] [0xd708b0554,0xd708b0556,0xd68eb06383931870e30614,0xd68eb06383931870e30614] (.b (.w 0xd68eb06383931870e30614) (.n 15 [42,43,50,51] [] (.b (.b (.b (.b (.w 0x5705b42170ab0640213146102c90e) (.w 0x5705b42170ab0640213146102c90e)) (.b (.w 0x5705b42170ab0640213146102c90e) 0x4cc364)) (.b (.b (.w 0x5705b42170ab0640213146102c90e) (.r 0 false 0xdf6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xdf6d74cb3c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040))) (.b (.b (.b (.w 0x5705b42170ab0640213146102c90e) (.r 0 false 0xdf6d74cf2c70beeb6caaba689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xdf6d74cb3c70beeb6caaba689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) 0x4ac354)))))))))))))))))))) ⟨b1, trivial⟩ (by decide +kernel)

def bS5 := mk 64 56 0xdf5db5df4db4d29d68ce8ca8d67d26ce6ca6b65ae5aa5be4ba4b24be3ba3b63b22ae2aa2a61a219e09a0c5fc1fc5ec1e95d91d8dc89c7db75b71b85a81a79a8598197d9798758718553a529d2bd14d1a4e9ce6cd68d64c60c54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0x3003ffff0e7fff 0xc303fc0fe3833a 0 0
def b5 : Dead 64 4 false bS5 :=
  dead_of_mk (R := []) (t := (.n 47 [15,16,21,22,23,48,49,54,55] [0x978a2840e,0x978a2840e,0x1178670526,0x978a2840e,0x978a2840e,0x978a2840e,0x978a2840e,0x978a2840e,0x978a2840e] (.w 0x978a2840e))) trivial (by decide +kernel)

def bS6 := mk 64 56 0xdf5db5df4db4d29d68ce8ca8d67d26ce6ca6b65ae5aa5be4ba4b24be3ba3b63b22ae2aa2a61a219e09a0c5fc1fc5ec1e95d91d8dc89c7db75b71b85a81a79a8598197d97987587185d3a529d2bd04d0a4e9ce6cd68d64c60c54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0x3003ffff0d7fff 0xc303fc0fe3833a 0 0
def b6 : Dead 64 4 false bS6 :=
  dead_of_mk (R := []) (t := (.n 22 [20,42,43,44,45,46,47,50,51] [] (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0xae04686a010f127041c70c2038818f00) (.w 0xae04686a010f127041c70c2038818f00)) (.b (.w 0xae04686a010f127041c70c2038818f00) 0x4cc364)) (.b (.b (.w 0xd78a50426) 0xd78a50426) 0xd78a50426)) (.b (.b (.b (.w 0xae04686a010f127041c70c2038818f00) 0x4461a214b0a40402) 0x4461a214b0a40402) 0x4bc35c)) (.b (.b (.b (.b (.w 0xae04686a010f127041c70c2038818f00) 0x4461a214b0a40402) 0x4461a214b0a40402) 0xd78a50426) 0x111868852c)) (.b (.b (.b (.b (.b (.w 0xae04686a010f127041c70c2038818f00) 0x1120a8c32c) 0x1120a8c32c) 0xd78a50426) 0x4462961480a10602) 0x4462961480a10602)) (.b (.b (.b (.b (.b (.b (.w 0xae04686a010f127041c70c2038818f00) 0x14b885820a) 0x14b885820a) 0xd78a50426) 0x4462961480a10602) 0x4462961480a10602) 0x1110a58202)) (.b (.b (.b (.b (.b (.b (.b (.w 0xae04686a010f127041c70c2038818f00) 0x14b885820a) 0x14b885820a) 0xd78a50426) 0x4462961480a10602) 0x4462961480a10602) 0x1110a58202) 0x4ac354)) (.b (.b (.b (.b (.b (.b (.b (.b (.w 0xae04686a010f127041c70c2038818f00) 0x46052c2901028a10402) 0x46052c2901028a10402) 0x111868852c2901028a10402) 0x46052c2901028a10402) 0x46052c2901028a10402) 0x46052c2901028a10402) 0x46052c2901028a10402) 0x46052c2901028a10402)))) trivial (by decide +kernel)

def bS7 := mk 64 56 0xd2dbacbebb2bd6ab6aae9aa9ae8aa8de7da5a63a229e2962a21a609e09609df99f95e91e8dd89d85c81c7db79b7da79a7597196d97587186986d7696b55b15c94c138d2852b51b11c504d0ccf50f8ce84e64d58d60c5cc54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0x3fafffffffff 0xd54c0fc3e3833a 0 0
def b7 : Dead 64 4 false bS7 :=
  dead_of_mk (R := []) (t := (.n 36 [46,52,54,48,50,55] [0x4582a414e0c6870e,0x45a2a414e0c6870e,0xd40894548] (.b (.b (.b (.w 0xdc0c8c74431e1cb0e14602) (.w 0xdc0c8c74431e1cb0e14602)) (.b (.w 0xdc0c8c74431e1cb0e14602) (.w 0x920a50426))) (.b (.b (.w 0xdc0c8c74431e1cb0e14602) (.w 0x920850526)) (.b (.w 0x1138a94248) (.n 48 [47,49,53,38,51] [0x55e2281098e38218,0x158884c31c,0x56a2281098e38218] (.b (.b (.w 0xdc0c707343131c70e2c60e) (.w 0xd30e706343931870c2c70e)) (.b (.w 0xd9a051126) (.n 38 [46,52,55,50,54] [0x6581a8153084c716,0x65a1a8153084c716,0xd4089c54c] (.b (.b (.w 0xdc207cf3c) (.w 0x930850526)) (.b (.w 0x1130494548) (.n 50 [47,51,53,49] [0xd7a051126,0xd8a251026,0xd8a251026] (.b (.w 0xd8a251026) (.n 49 [54,55,46,52] [0x1588c98334,0x1588890334] (.b (.b (.w 0x15c14c864069e20b0a4470a) (.w 0x23119616904345132471a18400)) (.b (.w 0x23119696904345132471a18400) (.n 46 [47,51,53] [0x15788b030e] (.b (.b (.w 0xdc10b095031c1c6122c600) (.w 0x1598ab044829a1060c2c700)) (.b (.w 0xdaa0b5158) (.n 51 [54,55,52] [0x1198a946343931071230400,0x1198494548] (.b (.w 0x23319696904345132471a18400) (.n 52 [53,47] [0xd7a2b5058] (.b (.w 0xd7a2b5058) (.n 47 [54,55] [] (.b (.b (.w 0x2b815814ac5446a128c0e5880a) (.w 0x1178c94d487132c7083090c)) (.b (.w 0x4bc54a22410d124c41c28c1438818400) (.n 54 [53] [] (.b (.w 0xda8cc47583281d30e70634) (.n 53 [55] [] (.b (.w 0x4d454a22410d124c41c28c1438818400) .e)))))))))))))))))))))))))))))) trivial (by decide +kernel)

def bS8 := mk 64 56 0xdf5db5df4db4d29d68ce8ca8d67d26ce6ca6b65ae5aa5be4ba4b24be3ba3b63b22ae2aa2a61a219e09a0c5fc1fc5ec1e95d91d8dc89c7db75b71b85a81a79a8598197d97987587185d3a529d24d0a4e9ce6cd68d64c60c54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0x3003ffff0c7fff 0xc303fc0fe3833a 0 0
def b8 : Dead 64 4 false bS8 :=
  dead_of_mk (R := [bS6]) (t := (.n 16 [44,45,50,51,42,43,46,47] [0x1120a8c320,0x1120a8c220,0x4682b21098e38218,0x4682b31098e38218] (.b (.b (.b (.b (.w 0x1b811a0a805382131471030500) (.r 0 false 0xdf6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xdf6d74cf2c70bafb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xdf6d74cf2c70aeab6cbeea689e68e29648607de71d6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xdf6d74cf2c70aabb6cbeea689e68e29648607de71d6da6585d65544d24503ce34c2ca2481c61440c2040)))) ⟨b6, trivial⟩ (by decide +kernel)

def bS9 := mk 64 56 0xdf5db5df4db4d29d68ce8ca8d67d26ce6ca6b65ae5aa5be4ba4b24be3ba3b63b22ae2aa2a61a219e09a0c5fc1fc5ec1e95d91d8dc89c7db75b71b85a81a79a8598197d9798758718dd35d3a529d2a4e9ce6cd68d64c60c54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0x3003ffff0c7fff 0xc303fc0fe3833a 0 0
def b9 : Dead 64 4 false bS9 :=
  dead_of_mk (R := [bS4]) (t := (.n 55 [44,45,50,51,42,43,46,47] [0x9b8a90446,0x9b8890546,0x11a0ac831c,0x11a0acc31c] (.b (.b (.b (.b (.w 0xdc0a805382132060818900) (.r 0 false 0xdf6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xdf6d74cf2c70bafb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xdf6d74cf2c70aeab6cbeea689e68e29648607de71d6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xdf6d74cf2c70aabb6cbeea689e68e29648607de71d6da6585d65544d24503ce34c2ca2481c61440c2040)))) ⟨b4, trivial⟩ (by decide +kernel)

def bS10 := mk 64 56 0xc6dc2dbecbaccebcabceacaaae5c64be4aa4c63be3ae3aa2a61a219e09a0b5fb1fb5eb1e95d91d8dc89c7db75b71b85a81a79a8598197d9798758718c17bd7cd3952892dd1d91d504d0d0f50f94e88e6cd68d64c60c54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0xbc3fff8fffff 0xc33fc0fe3833a 0 0
def b10 : Dead 64 4 false bS10 :=
  dead_of_mk (R := [bS3]) (t := (.n 51 [46,48,49,53,54,55,52] [0x998a4041e,0x5603130c7081c70c,0x46229c1c98c3840c,0x15a884c31c,0xdb0ebc6383131c70c2870c,0xdb8ebc6383131c70c2870c] (.b (.w 0xdc0abc6383131c7081c70c) (.n 20 [21,22,38,39,40,41,50] [0x8a082850e,0x10a0a4c30e,0x900a50426,0x900a50426,0x908a50426,0x908a50426] (.b (.w 0x950850526) (.n 49 [21,38,39,40,41,50,22] [0x98882850e,0x4622a014e0c30500,0x4622a014e0c30500,0x988a80538213206081c900,0x988a80538213206081c900,0x988a50426] (.b (.w 0x988a80538213206081c900) (.n 22 [48,52,53,54,55,46] [0x458a0bc35c,0x458a0bc35c,0x458a0bc35c,0x458a0bc35c,0x458a0bc35c] (.b (.w 0x458a0bc35c) (.n 50 [46,48,52,54,55,53] [0xd72051126,0xd82051126,0xda2051126,0xdaa251026,0xdaa251026] (.b (.w 0xdaa251026) (.n 21 [46,48,52,53,54,55] [0xd708a843c39c1c98838416,0xd808a843c39c1c98838416,0x15a04a8416,0x15a84a8416] (.b (.b (.w 0xdc08bc7383931870c2c714) (.w 0xdb0ebc6383131c70e2c614)) (.b (.w 0xdb8ebc6383131c70e2c614) (.n 46 [38,39,40,41] [] (.b (.b (.b (.b (.w 0xdc0cc88583a31cc8c2470a) (.w 0x11708804383932c60e1ca00)) (.b (.w 0x11708804383932c60e1ca00) 0x11708804383932c60e1ca00)) (.b (.b (.w 0x11708844383932c60e1ca00) (.r 0 false 0xdf6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xdf6d74cf2c70beeb6caeaa299e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040))) (.b (.b (.b (.w 0x11708844383932c60e1ca00) (.r 0 false 0xdf6d74cf2c70beeb6caeaa689a79648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xdf6d74cf2c70beeb6caeaa299a79648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) 0x1170a80218))))))))))))))))) ⟨b3, trivial⟩ (by decide +kernel)

def bS11 := mk 64 56 0xdf5db5df4db4d29d68ce8ca8d67d26ce6ca6b65ae5aa5be4ba4b24be3ba3b63b22ae2aa2a61a219e09a0c5fc1fc5ec1e95d91d8dc89c7db75b71b85a81a79a8598197d9798758718a529d2a4e9ce6cd68d64c60c54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0x3003ffff047fff 0xc303fc0fe3833a 0 0
def b11 : Dead 64 4 false bS11 :=
  dead_of_mk (R := [bS9, bS5, bS8]) (t := (.n 19 [48,49,15,16,17,21,22,23,54,55] [0x74031e0ce0a4c41c,0x74031e0ce0a4c41c] (.b (.b (.b (.b (.b (.b (.b (.b (.w 0xae0d522281118888b362192049014902) (.w 0x1100c7072658c1438a18c00)) (.b (.w 0x1100c7072658c1438a18c00) 0x1100c7072658c1438a18c00)) (.b (.b (.w 0x9a0a805382132060818900) (.r 0 false 0xdf6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xdb7d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040))) (.b (.b (.b (.w 0x9a0a805382132060818900) (.r 0 false 0xdf6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585975544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xdb7d74cf2c70beeb6caeaa689e69648e28607de75c6da6585975544d24503ce34c2ca2481c61440c2040)) 0x109863850e)) (.b (.b (.b (.b (.w 0x89882850e) 0x89882850e) 0x89882850e) 0x89882850e) 0x89882850e)) (.b (.b (.b (.b (.b (.w 0x898a2840e) 0x898a2840e) 0x898a2840e) 0x898a2840e) 0x898a2840e) (.n 17 [44,45,50,51,42,43,46,47] [0x1120a8c322,0x1120a8c222,0x4682b21098e38218,0x4682b31098e38218] (.b (.b (.b (.b (.w 0x1b811a0a805382131471030500) (.r 1 false 0xdf6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 1 false 0xdf6d74cf2c70bafb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 1 false 0xdf6d74cf2c70aeab6cbeea689e68e29648607de71d6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 1 false 0xdf6d74cf2c70aabb6cbeea689e68e29648607de71d6da6585d65544d24503ce34c2ca2481c61440c2040))))) (.b (.b (.b (.b (.b (.b (.w 0x9a0a80538213206081c900) (.r 0 false 0xdf6d74cf2c70beeb6caeaa689e69648e28607de75c6da65840f5544d245758e34c1c62482ca1440420c0)) (.r 0 false 0xdb7d74cf2c70beeb6caeaa689e69648e28607de75c6da65840f5544d245758e34c1c62482ca1440420c0)) (.r 2 false 0xdf6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 2 false 0xdf6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585975544d24503ce34c2ca2481c61440c2040)) 0x89882850e) 0x898a2840e)) (.b (.b (.b (.b (.b (.b (.b (.w 0x9a0a80538213206081c900) (.r 0 false 0xdf6d74cf2c70beeb6caeaa689e69648e28607de75c6da6583d05544d245758e34c1c62482ca1440420c0)) (.r 0 false 0xdb7d74cf2c70beeb6caeaa689e69648e28607de75c6da6583d05544d245758e34c1c62482ca1440420c0)) (.r 2 false 0xdf6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d244f40e34c2ca2481c61440c2040)) (.r 2 false 0xdf6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585975544d244f40e34c2ca2481c61440c2040)) 0x89882850e) 0x898a2840e) 0x109863850c)))) ⟨b9, b5, b8, trivial⟩ (by decide +kernel)

def bS12 := mk 64 54 0xd2dbacbebb2bd6ab6aae9aa9ae8aa8a63a22a21a609e09609df99f95e91e8dd89d85c81c7db79b7da79a7597196d97587186986d7696b55b15c94c138d2852b51b11c504d0ccf50f8ce84e64d58d60c5cc54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0x3f0bffffffff 0x154c0fc3e3833a 0 0
def b12 : Dead 64 4 false bS12 :=
  dead_of_mk (R := [bS7]) (t := (.n 37 [46,48,50,52,34] [0x1960ea434a31c1c60e2c600,0x4522a510e0c4c71c,0x4522a510e0c5071c,0x1968ea434a31c1c60e2c600] (.b (.w (.w 0x928874534213147081c50c)) (.w (.n 39 [46,48,50,52,54,34] [0x1960ea434e31c1c60e2c600,0x4522a710e0c4c71c,0x4522a710e0c5071c,0x1968ea434e31c1c60e2c600,0x15b0684440] (.b (.w (.w 0x938874534213147081c50c)) (.w (.r 0 false 0xdf6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)))))))) ⟨b7, trivial⟩ (by decide +kernel)

def bS13 := mk 64 55 0xc6dc2dbecbaccebcabceacaabe9da6c66be6ae5d64d24aa4d63d23ae3aa2a61a219e09a0b5fb1fb5eb1e95d91d8dc89c7db75b71b85a81a79a8598197d9798758718bd795289294e88e6cd68d64c60c54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0xbc7fff047fff 0xc33fc0fe3833a 0 0
def b13 : Dead 64 4 false bS13 :=
  dead_of_mk (R := []) (t := (.n 23 [19,20,46,49,52,53,54,48] [0x968a9844421914c085c50a,0x968a9844421914c085c50a,0x116066452e,0x113066452e,0x56822f1cf0c7051c,0x56a22f1cf0c7051c,0x15b08bc33c] (.b (.w 0x22d11196887323171829410b02) (.n 41 [19,20,46,48,52,53,54,49] [0x44221c1498e30400,0x44221c14a0e30400,0x1160aa4330,0x154846442e,0x5682211cf0c7031c,0x56a2211cf0c7031c,0x15b08bc33c] (.b (.w (.w 0xd80ebc63c39c1870c1c700)) (.w 0xd80ebc63c39c1870c1c700)))))) trivial (by decide +kernel)

def bS14 := mk 64 56 0xc6dc2dc6cc2cde8da8d28de7da7d67d26ce6ca6b25b64ae4aa4b63b22ae2aa2a61a219e09a0bdfb9fbdeb9e95d91d8dc89c7db75b71b85a81a79a8598197d97987587189528d294e8ce6cd68d64c60c54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0x31ffff047fff 0x3c3fc0fe3833a 0 0
def b14 : Dead 64 4 false bS14 :=
  dead_of_mk (R := [bS11]) (t := (.n 41 [19,20,42,43,52,54,55,50,51,53] [0x410a280326,0x410a280328,0xd52085140,0xd5a085140,0xda2085140,0xdb2085140,0xdba085140] (.b (.b (.b (.w 0xdc2085140) (.w 0xdc2085140)) (.b (.w 0xdc2085140) (.w 0xd92285040))) (.b (.b (.w 0xdc2085140) (.w 0xd9a285040)) (.b (.w 0xdaa285040) (.r 0 false 0xc70b6caeabeedf6d74cf29648e2a689e675c79f86069b6195d65544d24503ce34c2ca2481c61440c2040)))))) ⟨b11, trivial⟩ (by decide +kernel)

def bS15 := mk 64 53 0xc6dc2dbecbaccebcabceacaaae5c64be4aa4c63be3ae3aa2a61a219e09a0b5fb1fb5eb1e95d91d8dc89c7db75b71b85a81a79a8598197d9798758718c17bd7952892d0f50f94e88e6cd68d64c60c54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0xbc3fff84ffff 0xc33fc0fe3833a 0 0
def b15 : Dead 64 4 false bS15 :=
  dead_of_mk (R := [bS10]) (t := (.n 16 [20,46,48,49,52,19] [0x10a063850c,0x11786b873820e1060818700,0xd808bc73820e1060818700,0x1188abc30c,0x15a0818300] (.b (.w (.w 0x1080a3c20a)) (.w (.n 17 [19,20,46,48,49,52,53] [0x898a2840e,0x8a0a2840e,0x11786b873820e1060818700,0x1580478414,0x988a2840e,0x15a0818300,0x15a8818300] (.w (.w (.n 19 [21,22,38,39,40,41,50,51] [0x89882850e,0x10b8a5820a,0x4403931870a3040c,0x4403931870a3040c,0x1108a80326,0x1108a80326] (.b (.b (.w 0x950a80538213206081c900) (.r 0 false 0xdf6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xdf6d74cb3c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)))))))))) ⟨b10, trivial⟩ (by decide +kernel)

def bS16 := mk 64 55 0xc6dc2dbecbaccebcabceacaada6c66be6ae5d64d24aa4d63d23ae3aa2a61a219e09a0b5fb1fb5eb1e95d91d8dc89c7db75b71b85a81a79a8598197d979875871895289294e88e6cd68d64c60c54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0x3c7fff047fff 0xc33fc0fe3833a 0 0
def b16 : Dead 64 4 false bS16 :=
  dead_of_mk (R := [bS13]) (t := (.n 47 [17,21,39,50,51,15,16,22,23,40,41] [0x157887853830e1050818700,0x157887853830e105881c700,0x1578880318,0x56422c112888c730,0x56622c112888c730] (.b (.b (.b (.b (.b (.b (.w 0x1b71960a9444629b14c9010502) (.w 0x22f1951a80f38a0c1838c19100)) (.b (.w 0x22f1951a80f38a0c1838c19100) 0x978a84440)) (.b (.b (.w 0x978884540) (.r 0 false 0x36d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0x36d74cf2c70beeb6caeaa299e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040))) (.b (.b (.b (.w 0x978884540) (.r 0 false 0x36d74cf2c70beeb6caeaa689e69648e28607de75c6da6585975544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0x36d74cf2c70beeb6caeaa299e69648e28607de75c6da6585975544d24503ce34c2ca2481c61440c2040)) 0x978884540)) (.b (.b (.b (.b (.w 0x978884540) (.r 0 false 0x36d74cf2c70beeb6caeaa689e69648e28607de75c6da65840f5544d245758e34c1c62482ca1440420c0)) (.r 0 false 0x36d74cf2c70beeb6caeaa299e69648e28607de75c6da65840f5544d245758e34c1c62482ca1440420c0)) 0x978884540) 0x978884540)) (.b (.b (.b (.b (.b (.w 0x978884540) (.r 0 false 0x36d74cf2c70beeb6caeaa689e69648e28607de75c6da6583d05544d245758e34c1c62482ca1440420c0)) (.r 0 false 0x36d74cf2c70beeb6caeaa299e69648e28607de75c6da6583d05544d245758e34c1c62482ca1440420c0)) 0x978884540) 0x978884540) 0x978884540)))) ⟨b13, trivial⟩ (by decide +kernel)

def bS17 := mk 64 51 0xbaaae9aa9ae8aa8b67b25a63a22a21c20be0a609df99f95e91e8dd89d85c81c7db79b7da79a7597196d97587186986d76969d5955c54a948d28529d1951c8fc0f8ce84e64d58d60c5cc54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0x7abfff6ffff 0x23c0fc3e3833a 0 0
def b17 : Dead 64 4 false bS17 :=
  dead_of_mk (R := [bS7]) (t := (.n 48 [43,44,45,49,34] [0x15808a431c,0x56022518e0e6831c,0x56022718e0e6831c,0x56031c0cd085071c] (.b (.w (.w 0x980874538)) (.w (.n 34 [19,36,38,46,50,47] [0x40ea270326,0xd22075138,0xd32075138,0xd72075138,0xd7a275038] (.b (.w 0xd7a275038) (.n 16 [19,36,38,46,50,47] [0x10a0a4c216,0x54829c18d082c70e,0x54c29c18d082c70e,0x55c214106082c700,0x159082c30e] (.b (.w (.w 0x1180abc30c)) (.w (.n 47 [43,44,45,49,51] [0x1178aa0228,0x45e2a51ce0c6841c,0x45e2a71ce0c6841c,0x9788a053821a14a0a1c400,0x4c035e] (.w (.n 19 [44,45,49,51,53,43] [0x45e2251498e18400,0x45e2271498e18400,0x450326,0x46039c08d0a4c41c,0x45e39c08d0a4c41c] (.b (.w (.w 0x940a50426)) (.w (.n 43 [36,38,46,50,52] [0x4502a41ce0c6830e,0x4502a61ce0c6830e,0x15708a0338,0x564213106082c700,0x568213106082c700] (.w (.r 0 false 0xb6ccb3bb1df6d35c2f40f18b9e69640550d17de1ca6da5d66588144c08aba8230da5d1087281498ce852))))))))))))))))) ⟨b7, trivial⟩ (by decide +kernel)

def bS18 := mk 64 52 0xc6dc2dbecbaccebcabceacaaae5c64be4aa4c63be3ae3aa2a61a219e09a0b5fb1fb5eb1e95d91d8dc89c7db75b71b85a81a79a8598197d9798758718bd795289294e88e6cd68d64c60c54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0xbc3fff047fff 0xc33fc0fe3833a 0 0
def b18 : Dead 64 4 false bS18 :=
  dead_of_mk (R := [bS15]) (t := (.n 23 [19,20,46,48] [0x25a2a3111085c50a,0x25a2a3111085c50a,0x1178ab8338] (.b (.w 0x1168ab022e) (.n 15 [46,48,49,19,20] [0x11786b873820e1060818700,0xd808bc73820e1060818700,0x1188abc30c] (.b (.b (.w (.w 0x111086472e38f1428e10a02)) (.w (.r 0 false 0x34cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040))) (.b (.w (.r 0 false 0x34cf2c70beeb6caeaa689e69648e28607de75c6da6585d65535124503ce34c2ca2481c61440c2040)) 0x450326)))))) ⟨b15, trivial⟩ (by decide +kernel)

def bS19 := mk 64 54 0xd29d67d26ce6ca6b65ae5aa5be4ba4b24be3ba3b63b22ae2aa2a61a219e09a0c5fc1fc5ec1e95d91d8dc89c7db75b71b85a81a79a8598197d9798758718a529d2a4e9ce6cd68d64c60c54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0x2ffff047fff 0x303fc0fe3833a 0 0
def b19 : Dead 64 4 false bS19 :=
  dead_of_mk (R := [bS11]) (t := (.n 52 [15,16,17,21,22,23,40,48,49] [0x4522181478e10402,0x4522181480e10402,0x56830e1050818700,0x56830e105881c700,0x45221814b0e10402,0x45221814b8e10402,0xda2085140,0x56022910c0e10202,0x56222910c0e10202] (.w (.w (.n 40 [19,20,42,43,44,45,46,47,50,51,53] [0x410a280326,0x410a280328,0xd52085140,0xd5a085140,0xd62085140,0xd6a085140,0xd72085140,0xd7a085140] (.b (.b (.b (.w 0xdc2084f40) (.w 0xdc2084f40)) (.b (.w 0xdc2084f40) (.w 0xd92285040))) (.b (.b (.w 0xdc2084f40) (.w 0xd9a285040)) (.b (.w 0xdaa285040) (.n 53 [15,16,17,21,22,23,48,49,54,55] [0x454a09c31e,0x454a09c320,0x56a30e1050818700,0x56a30e105881c700,0x454a09c32c,0x454a09c32e,0xd822a504e,0xd8a2a504e] (.b (.b (.w 0xdc26a524e) (.w 0x26a3343d00878b3880c1038818d00)) (.b (.w 0x26a3343d00878b3880c1038818d00) (.r 0 false 0xdf6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)))))))))))) ⟨b11, trivial⟩ (by decide +kernel)

def bS20 := mk 64 56 0xde7da7d67d26ce6ca6b65ae5aa5be4ba4b24be3ba3b63b22ae2aa2a61a219e09a0c5fc1fc5ec1e95d91d8dc89c7db75b71b85a81a79a8598197d97987587185d34d06cd68d64c60c54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0xffff083fff 0x303fc0fe3833a 0 0
def b20 : Dead 64 4 false bS20 :=
  dead_of_mk (R := []) (t := (.n 42 [16,23,40,41,15,17,21,22,48,49] [0x44e2261119688b327102c29c10b02,0x44e2261119688b327172c29c10b02,0xd52085140,0xd52085140] (.b (.b (.b (.b (.b (.b (.w (.w 0x1150e809383131471830700)) (.w 0x1150e809383131471830700)) (.b (.w 0x1150e809383131471830700) 0x115048053c)) (.b (.b (.w 0x1150e809383131471830700) 0x1150e809383131471830700) 0x1150e809383131471830700)) (.b (.b (.b (.w 0x95082850e) 0x95082850e) 0x95082850e) 0x95082850e)) (.b (.b (.b (.b (.w 0x950a2840e) 0x950a2840e) 0x950a2840e) 0x950a2840e) 0x1150e809383131471830700)) (.b (.b (.b (.b (.b (.w 0x1150e809383131471830700) 0x1150e809383131471830700) 0x1150e809383131471830700) 0x1150e809383131471830700) 0x95082850e) 0x950a2840e)))) trivial (by decide +kernel)

def bS21 := mk 64 54 0xd67d26ce6ca6b65ae5aa5be4ba4b24be3ba3b63b22ae2aa2a61a219e09a0c5fc1fc5ec1e95d91d8dc89c7db75b71b85a81a79a8598197d97987587189d2a4e9ce6cd68d64c60c54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0xffff007fff 0x303fc0fe3833a 0 0
def b21 : Dead 64 4 false bS21 :=
  dead_of_mk (R := [bS19]) (t := (.n 18 [15,16,17,21,22,23,40,48,49,41] [0x1108a80224,0x1108a80224,0x890a2840e,0x89082850e,0x1108a80224,0x1108a80224,0x84029e10e0a4851c38c1438a18a00,0x1108a80224,0x1108a80224] (.b (.w 0x84029e10e0a4851c38c1438a18a00) (.n 41 [19,20,42,43,44,45,46,47,53,50,51,52] [0x410a280326,0x410a280328,0xd52085140,0xd5a085140,0xd62085140,0xd6a085140,0xd72085140,0xd7a085140,0x15a8c38300] (.b (.b (.b (.w 0xdb2085140) (.r 0 false 0xd74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xd73d32c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xd72d33c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)))))) ⟨b19, trivial⟩ (by decide +kernel)

def bS22 := mk 64 52 0xc6dc2dbecbaccebcabceacaaae5aa4c63be3ae3aa2a61a219e09a0b5fb1fb5eb1e95d91d8dc89c7db75b71b85a81a79a8598197d979875871895289294e88e6cd68d64c60c54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0x3c2fff047fff 0xc33fc0fe3833a 0 0
def b22 : Dead 64 4 false bS22 :=
  dead_of_mk (R := [bS18]) (t := (.n 36 [19,20,46,48,47,49] [0x40ea270326,0x40ea270328,0xd72075138,0xd82075138] (.b (.b (.w 0xda2074f38) (.w 0xd7a275038)) (.b (.w 0xd8a275038) (.n 47 [17,21,38,39,40,41,50,51,15,16,22,23] [0x978a2840e,0x97882850e,0x978884540,0x978884540,0x978a84440,0x978a84440,0x22f1d0167061c60c1038818f00,0x22f1d0167061c60c1038818f00] (.b (.b (.b (.b (.w 0x22f1d0167061c60c1038818f00) (.r 0 false 0xcf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xcf2c70beeb6caeaa689e69648e28607de75c6da6585975544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xcf2c70beeb6caeaa689e69648e28607de75c6da65840f5544d245758e34c1c62482ca1440420c0)) (.r 0 false 0xcf2c70beeb6caeaa689e69648e28607de75c6da6583d05544d245758e34c1c62482ca1440420c0))))))) ⟨b18, trivial⟩ (by decide +kernel)

def bS23 := mk 64 49 0xbacbebb2bae9aa9ae8aa8a63a22a21a609df99f95e91e8dd89d85c81c7db79b7da79a7597196d97587186986d7696b55b15c138d2852b51b114d08ce84e64d58d60c5cc54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0x1b0affee7fff 0x14c0fc3e3833a 0 0
def b23 : Dead 64 4 false bS23 :=
  dead_of_mk (R := [bS12]) (t := (.n 16 [36,37,38,39,45,47] [0x43c2961888e4040a,0x43c2961888e4040a,0x10f8a78320,0x10f8a78320,0x55a29a1098c1c700,0x55e2281098e38218] (.w (.n 20 [32,34,42,46,48,15] [0x948a50426,0x940a50426,0x940a50426,0x960a50426,0x450326] (.b (.w (.w 0x10a0a4c20c)) (.w (.n 15 [36,37,38,39,45,47,49] [0x8f084051e,0x8f084051e,0x8f884051e,0x8f884051e,0x156882c300,0x55e22810a0e38218,0x158882c30e] (.w (.n 45 [32,34,46,48,50,42] [0x55a31c1cd063840e,0x55a31d1cd063840e,0x4b4358,0x15688b0226,0x15688b0228] (.b (.w (.w 0x1168ab0250)) (.w (.n 42 [36,37,38,39,47,49,51] [0x45a2a410d0e1c200,0x45a2a510d0e1c200,0x45a2a610d0e1c200,0x45a2a710d0e1c200,0x15788a031c,0x5622281098e38218,0x56622810a0e38218] (.w (.n 32 [47,49,51,53,36,37,38,39] [0x15788a431c,0x56222910e0c4c71c,0x56622910e0c5071c,0x15a88a431c] (.b (.b (.b (.b (.w 0xdb0c707343131c70e2c60e) (.w 0xdb0c707343131c70e2c60e)) (.b (.w 0xdb0c707343131c70e2c60e) 0x90067c23c)) (.b (.b (.w 0xdb0c707343131c70e2c60e) (.r 0 false 0xd74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xd74cf2c70beeb6caeaa689a79648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040))) (.b (.b (.b (.w 0xdb0c707343131c70e2c60e) (.r 0 false 0xd74cf2c70beeb6caeaa689e69258e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xd74cf2c70beeb6caeaa689a79258e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) 0x90047c33c)))))))))))))))) ⟨b12, trivial⟩ (by decide +kernel)

def bS24 := mk 64 47 0xbaaae9aa9ae8aa8b67b25a63a22a21a609df99f95e91e8dd89d85c81c7db79b7da79a7597196d97587186986d76969d5955a948d28529d19518ce84e64d58d60c5cc54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0x7aaffe67fff 0x3c0fc3e3833a 0 0
def b24 : Dead 64 4 false bS24 :=
  dead_of_mk (R := [bS17]) (t := (.n 32 [20,36,38,46,19] [0x4382941460a18600,0x114889434838e1060e1c400,0x114889c34c38e1060e1c400,0x15708a431c] (.b (.w (.w (.n 20 [15,16,34,44,45] [0x928870534214147081c50c,0x928870534214147081c50c,0x10e8a70328,0x44a2941460a18600,0x44e2941460a18600] (.w (.n 15 [19,36,38,46,47,48] [0x10a0a4c216,0x54829c18d082c70e,0x54c29c18d082c70e,0x55c214106082c700] (.b (.b (.w (.w 0x2542a014f106052c2111478a10402)) (.w (.r 0 false 0x32c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040))) (.b (.w (.r 0 false 0x32c6fc2eb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) 0x110044451e))))))) (.w 0x44021e1cc0a14608)))) ⟨b17, trivial⟩ (by decide +kernel)

def bS25 := mk 64 52 0xc6dc2dbecbaccebcabceacaaae5aa4ae3aa2a61a219e09a0b5fb1fb5eb1e95d91d8dc89c7db75b71b85a81a79a8598197d979875871895289294e88e6cd68d64c60c54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0x3c27ff047fff 0xc33fc0fe3833a 0 0
def b25 : Dead 64 4 false bS25 :=
  dead_of_mk (R := [bS16, bS22]) (t := (.n 35 [19,20,46,47,48,49] [0x44021c1498e30400,0x44021c14a0e30400] (.b (.b (.b (.b (.w (.w (.n 36 [19,20,46,47,48,49,52,53] [0x40ea270326,0x40ea270328,0xd72075138,0xd7a075138,0xd82075138,0xd8a075138] (.b (.b (.w 0xdb2074f38) (.w 0xda2275038)) (.b (.w 0xdaa275038) (.n 38 [19,20,52,53,46,47,48,49] [0x44021c1498e30400,0x44021c14a0e30400,0x5682201cf0c7031c,0x56a2201cf0c7031c] (.b (.b (.b (.b (.w (.w (.w 0x1160c984464a22cc9810702))) (.w (.w 0x1160c984464a22cc9810702))) (.b (.w (.w 0x1160c984464a22cc9810702)) 0x1168a98330)) (.b (.b (.w (.w 0x1168c984464a22cc9810702)) (.w (.r 0 false 0x36d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040))) (.b (.w (.r 0 false 0x36d74cf2c31beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) 0x1168a98330))) (.b (.b (.b (.w (.w 0x1168c984464a22cc9810702)) (.w (.r 0 false 0x36d74cf2c70bafb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040))) (.b (.w (.r 0 false 0x36d74cf2c31bafb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) 0x1168a98330)) 0x1160a98330)))))))) (.w 0x1168ab0346)) (.b (.w 0x1168ab0346) 0x9686b0346)) (.b (.b (.w 0x1168ab0246) (.r 1 false 0xcf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 1 false 0xcf2c31beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040))) (.b (.b (.b (.w 0x1168ab0246) (.r 1 false 0xcf2c70bafb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 1 false 0xcf2c31bafb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) 0x1160a8c244)))) ⟨b16, b22, trivial⟩ (by decide +kernel)

def bS26 := mk 64 51 0xca6b65ae5aa5be4ba4b24be3ba3b63b22ae2aa2a61a219e09a0c5fc1fc5ec1e95d91d8dc89c7db75b71b85a81a79a8598197d9798758718992a4e98e6cd68d64c60c54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0x7fff007fff 0x303fc0fe3833a 0 0
def b26 : Dead 64 4 false bS26 :=
  dead_of_mk (R := [bS19]) (t := (.n 41 [19,20,42,43,44,45,46,47,50,18] [0x1498838318,0x14a0838318,0x55422118e0838718,0x55622118e0838718,0x55822118e0838718,0x55a22118e0838718,0x55c22118e0838718,0x55e22118e0838718,0x1590838318] (.b (.w (.w 0x948a2040a)) (.w (.n 39 [19,20,42,43,44,45,46,47,50,51] [0x44021c1498e30400,0x44021c14a0e30400,0x55422010e0e30200,0x55622010e0e30200,0x55822010e0e30200,0x55a22010e0e30200,0x55c22010e0e30200,0x55e22010e0e30200,0x1590880318] (.b (.w (.w (.w 0xd9a085140))) (.w (.w (.r 0 false 0xcb3d74c70beeb6caeaa689a79648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040))))))))) ⟨b19, trivial⟩ (by decide +kernel)

def bS27 := mk 64 47 0xbacb2bae9aa9ae8aa8a63a22a21a609df99f95e91e8dd89d85c81c7db79b7da79a7597196d97587186986d7696b55b158d2852b51b118ce84e64d58d60c5cc54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0x130affe67fff 0x4c0fc3e3833a 0 0
def b27 : Dead 64 4 false bS27 :=
  dead_of_mk (R := [bS23]) (t := (.n 43 [19,20,36,37,38,39] [0x45821a1498e1c400,0x45821a14a0e1c400,0x4582a410d0e1c200,0x4582a510d0e1c200,0x4582a610d0e1c200,0x4582a710d0e1c200] (.w (.n 19 [32,34,42,46,15,16] [0x8ac7422a018c065840a,0x8ac5443a118c065840a,0x1158aa820a,0x45821a1498e1c400] (.b (.b (.w (.w 0x1160ea06383932460e18a00)) (.w (.r 0 false 0x30beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040))) (.b (.w (.r 0 false 0x30beeb6caeaa689e69648e28607de75c6da6585d65544d244f40e34c2ca2481c61440c2040)) 0x109863850c)))))) ⟨b23, trivial⟩ (by decide +kernel)

def bS28 := mk 64 52 0xceccacc2ccebcabc6bc2abeabaab69b29ae8aa89df99f95e91e8dd89d85c81c7db79b7da79a7597196d97587186986d7696a52a12a4ea0e64d58d60c5cc54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0x1f00ffc47fff 0xfc30fc3e3833a 0 0
def b28 : Dead 64 4 false bS28 :=
  dead_of_mk (R := [bS25]) (t := (.n 45 [15,16,17,21,32,33,34,35,48,50,51,46,47,49] [0x414a2a031e,0x414a2a0320,0x55a21c1070e30414,0x55a21c1070e3040e,0x55a21c1070e3020e,0x55a21c1070e3020e,0x55a21d1070e3020e,0x55a21d1070e3020e,0xd820a5150,0xd920a5150,0xd9a0a5150] (.b (.b (.b (.w 0xda20a5150) (.w 0xda20a5150)) (.b (.w 0xda20a5150) (.w 0x8b445622a2ce0868f1c70c3c38818400))) (.b (.b (.w 0xda20a5150) (.w 0x8b445622a2ce0868f1c70c3c38818400)) (.b (.w 0x1168cac73858e306121c40c) (.r 0 false 0x40f9e69647de18b8e286005544375c6da1ca5d8656cf2c544c2c2fb8030db6c245aea204a52a0e)))))) ⟨b25, trivial⟩ (by decide +kernel)

def bS29 := mk 64 44 0xaa9aa79e59a5a64a24a63a239e29a29218a19608e0adfa9fadea9e95d91d8dc89c7db75b71b85a81a79a8598197d97987587189d76cd68d64c60c54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0x4bfff003fff 0xc3c0fe3833a 0 0
def b29 : Dead 64 4 false bS29 :=
  dead_of_mk (R := []) (t := (.n 23 [14,18,19,20,40,41] [0x64e2a014e0a38618,0x64e2a014e0a48618,0xaa074e22010e0a3020e,0xaa074e22010e0a3020e,0x11190887323981cb8a14808,0x854c09c34c] (.w 0xaa074e22010e0a3020e))) trivial (by decide +kernel)

def bS30 := mk 64 44 0xae9aa9ae8aa8a63a22a21a609df99f95e91e8dd89d85c81c7db79b7da79a7597196d97587186986d76968d28529d19518ce84e64d58d60c5cc54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0x30affc67fff 0xc0fc3e3833a 0 0
def b30 : Dead 64 4 false bS30 :=
  dead_of_mk (R := [bS24]) (t := (.n 21 [19,20,36,38,37,39] [0xc9a22900e,0xca222900e,0xd2222900e,0xd3222900e] (.b (.b (.w 0xd6222900e) (.w 0xd2a02910e)) (.b (.w 0xd3a02910e) (.n 37 [15,16,32,34,42,43] [0x112866850c,0x112866850c,0x928874538,0x928a74438,0x4503a514e0c6840c,0x4503a514e0c6840c] (.w (.n 39 [15,16,32,34,42,43,44] [0x113869430c,0x113869430c,0x938874538,0x938a74438,0x4503a714e0c6840c,0x4503a714e0c6840c,0x49c34a] (.w (.n 42 [36,38,19,20] [0x114089434838e1060e1c400,0x114089c34c38e1060e1c400] (.b (.b (.w (.w 0x950a8453c2181088814502)) (.w (.r 0 false 0x2eb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040))) (.b (.w (.r 0 false 0x2eb6caeaa689e69648e28607de75c6da6585d65535124503ce34c2ca2481c61440c2040)) 0x450326))))))))))) ⟨b24, trivial⟩ (by decide +kernel)

def bS31 := mk 64 44 0xaa9aa79e59a5a64a24a63a239e29a29218a19608e0adfa9fadea9e95d91d8dc89c7db75b71b85a81a79a8598197d97987587186cd68d64c60c54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0x43fff003fff 0xc3c0fe3833a 0 0
def b31 : Dead 64 4 false bS31 :=
  dead_of_mk (R := [bS29]) (t := (.n 39 [17,21,15,16,22,23] [0x938a2840e,0x93882850e] (.b (.b (.b (.b (.w 0x1560ca864439b1cc9010502) (.r 0 false 0xaeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xaeaa689e69648e28607de75c6da6585975544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xaeaa689e69648e28607de75c6da65840f5544d245758e34c1c62482ca1440420c0)) (.r 0 false 0xaeaa689e69648e28607de75c6da6583d05544d245758e34c1c62482ca1440420c0)))) ⟨b29, trivial⟩ (by decide +kernel)

def bS32 := mk 64 49 0xb65ae5aa5be4ba4b24be3ba3b63b22ae2aa2a61a219e09a0c1e95d91d8dc89c7db75b71b85a81a79a8598197d97987587187976cd68d64c60c54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0x3f7f003fff 0x103fc0fe3833a 0 0
def b32 : Dead 64 4 false bS32 :=
  dead_of_mk (R := []) (t := (.n 23 [14,18,19,20,31,42,43,44,45,46,47] [0x8b8a2040a,0x8b882050a,0x4303971028e10402,0x4303971028e10402,0x23221814b8a10402,0x23421814b8a10402,0x23421814b8a10402,0x23421814b8a10402,0x23421814b8a10402,0x23421814b8a10402,0x23421814b8a10402] (.w 0x23421814b8a10402))) trivial (by decide +kernel)

def bS33 := mk 64 43 0x9e59a5a64a24a63a239e29a29218a19608e0a9e95d91d8dc89c7db75b71b85a81a79a8598197d97987587187976cd68d64c60c54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0x3f7f003fff 0x43c0fe3833a 0 0
def b33 : Dead 64 4 false bS33 :=
  dead_of_mk (R := []) (t := (.n 23 [14,18,19,20,31,38,39,40,41] [0x8b8a2040a,0x8b882050a,0x4303971028e10402,0x4303971028e10402,0x23221814b8a10402,0x23421814b8a10402,0x23421814b8a10402,0x23421814b8a10402,0x23421814b8a10402] (.w 0x23421814b8a10402))) trivial (by decide +kernel)

def bS34 := mk 64 43 0xaa8a63a22a219df99f95e91e8dd89d85c81c7db79b7da79a7597196d97587186986d76968d2852a108ce84e64d58d60c5cc54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0x10affc47fff 0x40fc3e3833a 0 0
def b34 : Dead 64 4 false bS34 :=
  dead_of_mk (R := []) (t := (.n 16 [19,20,36,37,38,39,41] [0x1118a84220,0x1118a84220,0x43c2961480a14602,0x43c2961480a14602,0x10f8a78320,0x10f8a78320,0x4422961480a14602] (.w 0x4422961480a14602))) trivial (by decide +kernel)

def bS35 := mk 64 46 0xb25b63b22ae2aa2a61a219e09a095d91d8dc89c7db75b71b85a81a79a8598197d97987587189528d294e8ce6cd68d64c60c54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0x2f3f047fff 0x3fc0fe3833a 0 0
set_option maxHeartbeats 4000000 in
def b35 : Dead 64 4 false bS35 :=
  dead_of_mk (R := [bS14]) (t := (.n 30 [15,16,17,21,22,23,36,38,39,40,41] [0x44621a1478e10402,0x44621a1480e10402,0x53c30c1050818700,0x53c30c105881c700,0x44621a14b0e10402,0x44621a14b8e10402,0xcf2074f38,0x1100a78238,0x1100a78238,0x1108a78238,0x1108a78238] (.w (.w (.n 44 [15,16,17,21,22,23,36,38,39,40,41,46,47] [0x44a2191478e10402,0x44a2191480e10402,0x55830e1050818700,0x55830e105881c700,0x44a21914b0e10402,0x44a21914b8e10402,0xd62075138,0x55832010e0838718,0x55832010e0838718,0x55832110e0838718,0x55832110e0838718,0x55c22510d0e10202,0x55e22510d0e10202] (.w (.w (.n 36 [19,20,31,42,43,45] [0x40ea270326,0x40ea270328,0xcfa074f38] (.b (.b (.b (.w 0xd92074f38) (.w 0xd92074f38)) (.b (.w 0xd92074f38) (.w 0xd52275038))) (.b (.b (.w 0xd92074f38) (.w 0xd5a275038)) (.b (.w 0xd6a275038) (.n 31 [15,16,17,21,22,23,38,39,40,41,48,49,46,47] [0x44d206431e,0x44d2064320,0x53e30c1050818700,0x53e30c105881c700,0x44d206432c,0x44d206432e,0x1100a7c238,0x1100a7c238,0x1108a7c238,0x1108a7c238,0xd82269032,0xd8a269032] (.b (.b (.w 0xd92269032) (.w 0x4b094021f10f1a7081c40c1038818d00)) (.b (.w 0x4b094021f10f1a7081c40c1038818d00) (.n 45 [15,16,17,21,22,23,38,39,40,41,46,47,48,49] [0x452a08c31e,0x452a08c320,0x55a30e1050818700,0x55a30e105881c700,0x452a08c32c,0x452a08c32e,0x55a32010e0838718,0x55a32010e0838718,0x55a32110e0838718,0x55a32110e0838718,0xd72295046,0xd7a295046] (.b (.b (.w 0xd92695246) (.w 0x25a32c2d00878f3880c1038818d00)) (.b (.w 0x25a32c2d00878f3880c1038818d00) (.n 38 [19,20,42,43] [0x44021c1498e30400,0x44021c14a0e30400,0x55422010e0e30200,0x55622010e0e30200] (.w (.w (.w (.n 39 [19,20,42,43,50,51,52] [0x44021c1498e30400,0x44021c14a0e30400,0x55422010e0e30200,0x55622010e0e30200,0x1590880318,0x1598880318,0x15a0880318] (.w (.w (.w (.n 40 [19,20,42,43,50,51,52,53,54,55] [0x410a280326,0x410a280328,0xd52085140,0xd5a085140] (.b (.b (.b (.b (.b (.b (.w 0xdc2085140) (.w 0xdc2085140)) (.b (.w 0xdc2085140) (.w 0xdc2085140))) (.b (.b (.w 0xdc2085140) (.w 0xdc2085140)) (.b (.w 0xdc2085140) 0x4a034e))) (.b (.b (.b (.w 0xdc2085140) (.w 0xdc2085140)) (.b (.w 0xdc2085140) (.r 0 false 0xdf6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040))) (.b (.b (.w 0xdc2085140) (.r 0 false 0xdf5db4cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xdb5df4cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)))) (.b (.b (.b (.b (.w 0xdc2085140) (.w 0xdc2085140)) (.b (.w 0xdc2085140) (.r 0 false 0xdf6d73d32c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040))) (.b (.b (.w 0xdc2085140) (.r 0 false 0xdf5db3d32c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xdb5df3d32c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040))) (.b (.b (.b (.w 0xdc2085140) (.r 0 false 0xd33cb7db5c70beeb6caeaa689a79648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xd33cb6df5c70beeb6caeaa689a79648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xd33cb5df6c70beeb6caeaa689a79648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)))) (.b (.b (.b (.b (.b (.w 0xdc2085140) (.w 0xdc2085140)) (.b (.w 0xdc2085140) (.r 0 false 0xdf6d72d33c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040))) (.b (.b (.w 0xdc2085140) (.r 0 false 0xdf5db2d33c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xdb5df2d33c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040))) (.b (.b (.b (.w 0xdc2085140) (.r 0 false 0xd32cf7db5c70beeb6caeaa689a79648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xd32cf6df5c70beeb6caeaa689a79648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xd32cf5df6c70beeb6caeaa689a79648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040))) (.b (.b (.b (.b (.w 0xdc2085140) (.r 0 false 0xcf2d37db5c70beeb6caeaa689a79648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xcf2d36df5c70beeb6caeaa689a79648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xcf2d35df6c70beeb6caeaa689a79648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) 0x4a034c))))))))))))))))))))))))))))) ⟨b14, trivial⟩ (by decide +kernel)

def bS36 := mk 64 48 0xbe4ba4b24be3ba3b63b22ae2aa2a61a219e09a095d91d8dc89c7db75b71b85a81a79a8598197d97987587186cd68d64c60c54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0x1f3f003fff 0x3fc0fe3833a 0 0
set_option maxHeartbeats 4000000 in
def b36 : Dead 64 4 false bS36 :=
  dead_of_mk (R := [bS20, bS21, bS26, bS32]) (t := (.n 37 [14,18,19,20,30,31,44,46,47,42,43,45] [0x40ea27031c,0x40ea270324,0x40ea270326,0x40ea270328,0xcf2074f38,0xcfa074f38,0xd62075138,0xd72075138,0xd7a075138] (.b (.b (.b (.w 0xd82075138) (.w 0xd82075138)) (.b (.w 0xd82075138) (.w 0xd52275038))) (.b (.b (.w 0xd82075138) (.w 0xd5a275038)) (.b (.w 0xd6a275038) (.n 30 [17,21,38,39,40,41,15,16,22,23] [0x53c30c1050818700,0x53c30c105881c700,0x1100a78238,0x1100a78238,0x1108a78238,0x1108a78238] (.b (.b (.b (.b (.w (.w (.n 31 [15,16,17,21,22,23,38,39,40,41,48,49] [0x44d206431e,0x44d2064320,0x53e30c1050818700,0x53e30c105881c700,0x44d206432c,0x44d206432e,0x1100a7c238,0x1100a7c238,0x1108a7c238,0x1108a7c238] (.b (.b (.w 0xd92269032) (.w 0xd82069132)) (.b (.w 0xd8a069132) (.n 38 [19,20,42,43,44,45,46,47,14,18] [0x44021c1498e30400,0x44021c14a0e30400,0x55422010e0e30200,0x55622010e0e30200,0x55822010e0e30200,0x55a22010e0e30200,0x55c22010e0e30200,0x55e22010e0e30200] (.b (.b (.w (.w (.w (.n 39 [19,20,42,43,44,45,46,47,50,51,52,14,18] [0x44021c1498e30400,0x44021c14a0e30400,0x55422010e0e30200,0x55622010e0e30200,0x55822010e0e30200,0x55a22010e0e30200,0x55c22010e0e30200,0x55e22010e0e30200,0x1590880318,0x1598880318,0x15a0880318] (.b (.b (.w (.w (.w (.n 19 [40,41,15,16,17,21,22,23,48,49] [0x410a280326,0x410a280326] (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w 0x1100c7072658c1438a18c00)) (.w 0x43c2931460a1c600)) (.b (.w 0x43c2931460a1c600) 0x10f0670526)) (.b (.b (.w 0x1500a7042618e2060818700) 0x43c2931460a18600) 0x43c2931460a18600)) (.b (.b (.b (.w 0x1500a7042618e2060818700) 0x43c2931460a18600) 0x43c2931460a18600) 0x1098a1c20c)) (.b (.b (.b (.b (.w 0x89882850e) 0x89882850e) 0x89882850e) 0x89882850e) 0x89882850e)) (.b (.b (.b (.b (.b (.w 0x898a2840e) 0x898a2840e) 0x898a2840e) 0x898a2840e) 0x898a2840e) (.n 17 [14,18,42,43,44,45,46,47,50,51,52,53,54,55] [0x1098a38218,0x1098a48218,0x44e2261119688b327112c29c10b02,0x44e2261119688b327112c29c10b02,0x1120a8c322,0x1120a8c222,0x44e2262d18888b327112c29c10b02,0x44e2262d18888b327112c29c10b02,0x24e4a61118888d307112c2a010b02,0x24e4a61118888d307112c2a010b02,0x24e4a61118888d307112c2a010b02,0x84e2a61518a88a306912029e10802,0x84e2a61518a88a306912029e10802,0x84e2a61518a88a306912029e10802] (.w 0x2b81500a7042650c1050818b00)))) (.b (.b (.b (.b (.b (.b (.w 0x1500a7042618e206081c700) 0x43c2931460a1c600) 0x43c2931460a1c600) (.r 0 false 0xdf6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xdf6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585975544d24503ce34c2ca2481c61440c2040)) 0x89882850e) 0x898a2840e)) (.b (.b (.b (.b (.b (.b (.b (.w 0x1500a7042618e206081c700) 0x43c2931460a1c600) 0x43c2931460a1c600) (.r 0 false 0xdf6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d244f40e34c2ca2481c61440c2040)) (.r 0 false 0xdf6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585975544d244f40e34c2ca2481c61440c2040)) 0x89882850e) 0x898a2840e) 0x109841c50c)))))) (.w (.w 0x93882050a))) (.b (.w (.w 0x938a2040a)) (.w (.n 14 [15,16,17,21,22,23,48,49,40,41] [0x1108a8021c,0x1108a8021c,0x870a2840e,0x87082850e,0x1108a8021c,0x1108a8021c,0x1108a8021c,0x1108a8021c] (.b (.b (.w 0x1108a8021c) (.r 1 false 0xd74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 1 false 0xd74cf2c70beeb6caeaa299e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)))))))))) (.w (.w 0x93082050a))) (.b (.w (.w 0x930a2040a)) (.w (.n 14 [15,16,17,21,22,23,39,48,49,40,41] [0x1108a8021c,0x1108a8021c,0x870a2840e,0x87082850e,0x1108a8021c,0x1108a8021c,0x110067851c,0x1108a8021c,0x1108a8021c] (.b (.b (.w 0x1108a8021c) (.r 2 false 0x32c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 2 false 0x32c70beeb6caeaa299e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)))))))))))) (.w (.r 3 false 0x30beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040))) (.b (.w (.r 3 false 0x30beeb6caeaa689e69648e28607de75c6da6585975544d24503ce34c2ca2481c61440c2040)) 0x10f063050e)) (.b (.b (.w (.r 3 false 0x30beeb6caeaa689e69648e28607de75c6da65840f5544d245758e34c1c62482ca1440420c0)) 0x43c38c1438a18600) 0x43c38c1438a18600)) (.b (.b (.b (.w (.r 3 false 0x30beeb6caeaa689e69648e28607de75c6da6583d05544d245758e34c1c62482ca1440420c0)) 0x43c38c1438a18600) 0x43c38c1438a18600) 0x10f063050c)))))))) ⟨b20, b21, b26, b32, trivial⟩ (by decide +kernel)

def bS37 := mk 64 46 0xb63b22ae2aa2a61a219e09a095d91d8dc89c7db75b71b85a81a79a8598197d97987587188d294e8ce6cd68d64c60c54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0xf3f007fff 0x3fc0fe3833a 0 0
def b37 : Dead 64 4 false bS37 :=
  dead_of_mk (R := [bS35]) (t := (.n 18 [15,16,17,21,22,23,36,38,39,40,41,37] [0x10e8a70224,0x10e8a70224,0x890a2840e,0x89082850e,0x10e8a70224,0x10e8a70224,0xd22025108,0x10e8a70224,0x10e8a70224,0x10e8a70224,0x10e8a70224] (.b (.w 0x10e8a70224) (.n 37 [19,20,30,31,45,42,43,44] [0x40ea270326,0x40ea270328,0xcf2074f38,0xcfa074f38,0x1568c38300] (.b (.b (.b (.w 0xd72075138) (.r 0 false 0xb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xb6bb2aa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xb6ab2ba689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)))))) ⟨b35, trivial⟩ (by decide +kernel)

def bS38 := mk 64 41 0x9df99f95e91e8dd89d85c81c7db79b7da79a7597196d97587186986d7696552491a0f50f54e44e64d58d60c5cc54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0xffe6ffff 0xfc3e3833a 0 0
def b38 : Dead 64 4 false bS38 :=
  dead_of_mk (R := []) (t := (.n 20 [32,33,34,35] [0x4383941070e30400,0x4383941070e30400,0x43a3941070e30400,0x43a3941070e30400] (.w 0xd40e6862838e1860c1c700))) trivial (by decide +kernel)

def bS39 := mk 64 43 0xaa2a61a219e09a095d91d8dc89c7db75b71b85a81a79a8598197d979875871889294e88e6cd68d64c60c54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0x73f007fff 0x3fc0fe3833a 0 0
def b39 : Dead 64 4 false bS39 :=
  dead_of_mk (R := [bS25]) (t := (.n 37 [19,20,30,31,42,18] [0x1498838318,0x14a0838318,0x900a7843a,0x900a7c43a,0x1550838318] (.b (.w (.w 0x928a2040a)) (.w (.n 30 [15,16,17,21,22,23,35,36,38,39,40,41] [0x44421a1478e10402,0x44421a1480e10402,0x53c20c1050818700,0x53c20c105881c700,0x44421a14b0e10402,0x44421a14b8e10402,0x900a78438,0x900a7843a,0x1100a78238,0x1100a78238,0x1108a78238,0x1108a78238] (.w (.w (.n 31 [15,16,17,21,22,23,35,36,38,39,40,41,44,45] [0x44d206431e,0x44d2064320,0x53e20c1050818700,0x53e20c105881c700,0x44d206432c,0x44d206432e,0x900a7c438,0x900a7c43a,0x1100a7c238,0x1100a7c238,0x1108a7c238,0x1108a7c238] (.b (.b (.w 0xd72269032) (.w 0xd62069132)) (.b (.w 0xd6a069132) (.n 44 [19,20,42,43] [0x43c2931070e30400,0x43c2941070e30400,0x55822210c8e10202,0x55822510c8e10202] (.w (.w (.n 45 [19,20,42,43,46,47] [0x43c2931070e30400,0x43c2941070e30400,0x15688b0244,0x15688b024a,0x1570878318,0x1578878318] (.w (.w (.n 42 [15,16,17,21,22,23,35,38,39,40,41,36] [0x4442191478e10402,0x4442191480e10402,0x55430e1050818700,0x55430e105881c700,0x44421914b0e10402,0x44421914b8e10402,0x1550678438,0x55432014f0c70518,0x55432014f0c70518,0x55432114f0c70518,0x55432114f0c70518] (.b (.w (.w (.w 0x950874538))) (.w (.w (.n 43 [15,16,17,21,22,23,36,38,39,40,41,35,50,51] [0x412a28831e,0x412a288320,0x55630e1050818700,0x55630e105881c700,0x412a28832c,0x412a28832e,0x155867843a,0x55632014f0c74518,0x55632014f0c74518,0x55632114f0c74518,0x55632114f0c74518] (.b (.b (.b (.w 0xda2094f44) (.w 0xda2094f44)) (.b (.w 0xda2094f44) (.w 0x958a74438))) (.b (.b (.w 0xda2094f44) (.w 0x25632a2d00878f3880c1038818d00)) (.b (.w 0x25632a2d00878f3880c1038818d00) (.r 0 false 0xcf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040))))))))))))))))))))))))) ⟨b25, trivial⟩ (by decide +kernel)

def bS40 := mk 64 40 0x9e29a29218a19608e095d91d8dc89c7db75b71b85a81a79a8598197d97987587188d28ce6cd68d64c60c54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0xf3f003fff 0x3c0fe3833a 0 0
def b40 : Dead 64 4 false bS40 :=
  dead_of_mk (R := []) (t := (.n 14 [15,16,17,21,22,23,37,36] [0x10e8a7021c,0x10e8a7021c,0x870a2840e,0x87082850e,0x10e8a7021c,0x10e8a7021c,0x1100e38400] (.b (.w 0x10e8a7021c) (.n 36 [19,20,30,31,38,39,18] [0x450a080324,0x450a080324,0x450a080324,0x450a080324,0x450a080324,0x450a080324] (.b (.w 0x450a080324) (.n 30 [15,16,17,21,22,23,37] [0x2341181478a10402,0x2341181480a10402,0x53c30c1050818700,0x53c30c105881c700,0x23411814b0a10402,0x23411814b8a10402,0x4d0a48033c] (.w (.w (.n 17 [19,20,31,38,39] [0x2a110f0a7052650e1050818700,0x2a110f0a7052850e1050818700,0x53e30c1050818700] (.b (.b (.w 0x1aa1508a7061c30c1050818b00) (.w 0x1aa1508a7061c30c1050818b00)) (.b (.w 0x1aa1508a7061c30c1050818b00) 0x1110664522))))))))))) trivial (by decide +kernel)

def bS41 := mk 64 40 0x9df99f95e91e8dd89d85c81c7db79b7da79a7597196d97587186986d76968ce84e64d58d60c5cc54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0xffc07fff 0xfc3e3833a 0 0
def b41 : Dead 64 4 false bS41 :=
  dead_of_mk (R := [bS27, bS30, bS34]) (t := (.n 18 [15,16,17,21,32,34,33,35] [0xc7a025108,0xc82025108,0xc8a025108,0xcaa025108,0xd02025108,0xd12025108] (.b (.b (.w 0xd42025108) (.w 0x10e8a70324)) (.b (.w 0x10e8e70424) (.n 33 [19,20,36,37,38,39] [0x1498838318,0x14a0838318,0x90887c53c,0x90887c53c,0x908a7c43c,0x908a7c43c] (.w (.n 35 [19,20,36,37,38,39,40] [0x1498838318,0x14a0838318,0x91887c53c,0x91887c53c,0x918a7c43c,0x918a7c43c,0x1540838318] (.w (.n 40 [17,21,32,15,16,34] [0x55031c14d0a30614,0x55031c14d0a3060e,0x1540870334] (.b (.b (.b (.w (.w (.w 0x940874538))) (.w (.w (.n 41 [15,16,17,21,34,32,42,43] [0x411a28431e,0x411a284320,0x55231d14d0a30614,0x55231d14d0a3060e,0x1548874334] (.b (.b (.b (.w 0xd6208cf42) (.w 0xd6208cf42)) (.b (.w 0xd6208cf42) (.w 0x948a74438))) (.b (.b (.w 0xd6208cf42) (.w 0xd5228d042)) (.b (.w 0xd5a28d042) (.n 17 [19,20,36,37,38,39] [] (.b (.b (.b (.b (.b (.b (.w (.w (.n 21 [19,20,36,37,38,39,44,45] [0xc9a22900e,0xca222900e,0xd2222900e,0xd2a22900e,0xd3222900e,0xd3a22900e] (.b (.b (.w 0xd7222900e) (.w 0xd62028f0e)) (.b (.w 0xd6a028f0e) (.n 44 [15,16,32,34,42,43] [0x1560818300,0x1560818300,0x55831c1cd063840e,0x55831d1cd063840e] (.b (.b (.w (.w (.n 32 [36,37,38,39,45,19,20] [0x1960ca454831a1c7161c800,0x1960ca454a31a1c7161c800,0x1960ca454c31a1c7161c800,0x1960ca454e31a1c7161c800,0x15688b0238] (.b (.b (.w (.w 0x11608a054839c28d161c400)) (.w 0x11608a054839c28d161c400)) (.b (.w 0x11608a054839c28d161c400) 0x450326))))) (.w (.r 0 false 0x2eb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040))) (.b (.w (.r 0 false 0x2eb6caaba689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) 0x1160aa0238)))))))) (.w 0x10f8a78322)) (.b (.w 0x10f8a78322) 0x8f8678322)) (.b (.b (.w 0x10f8a78222) (.r 1 false 0xaeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 1 false 0xaeaa689a79648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040))) (.b (.b (.b (.w 0x10f8a78222) (.r 1 false 0xaeaa689e69258e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 1 false 0xaeaa689a79258e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) 0x10f0660522)) (.b (.b (.b (.b (.w 0x23c2961088a14408) 0x23c2961088a14408) 0x23c2961088a14408) 0x23e2961088a14408) 0x23e2961088a14408)) (.b (.b (.b (.b (.b (.w 0x23c2961088a14408) 0x23c2961088a14408) 0x23c2961088a14408) 0x23e2961088a14408) 0x23e2961088a14408) 0x450326)))))))))) (.b (.w (.w 0x940874538)) (.w (.r 2 false 0x2aa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)))) (.b (.b (.w (.w 0x940874538)) (.w (.r 2 false 0x2aa689e69648e28607de75c6da6585d65544d244f40e34c2ca2481c61440c2040))) 0x154043840c))))))))))) ⟨b27, b30, b34, trivial⟩ (by decide +kernel)

def bS42 := mk 64 36 0x8de85e8dd89d85c81c7db79b75a71a7d97997587186d46146936536cd68d64c60c54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0x7f183fff 0xf0fe3833a 0 0
def b42 : Dead 64 4 false bS42 :=
  dead_of_mk (R := []) (t := (.n 31 [15,16,17,21,22,23,33,35,32,34] [0x14f887820c,0x14f887820c,0x53e2131060c28700,0x53e2131060c2c700,0x14f887820e,0x14f887820e,0x47c33c,0x47c33c] (.b (.b (.w (.w 0x87c4382931460a1c600)) (.w 0x8f8a74438)) (.b (.w 0x8f8874538) (.n 14 [15,16,17,21,22,23,32,33,34,35] [] (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0xa905342991840c10702) (.w 0x10e8a7031c)) (.b (.w 0x10e8a7031c) 0x8e867031c)) (.b (.b (.w 0x10e8a7021c) 0x10f0e38400) 0x21e20e0e4c71c38c1438a18e00)) (.b (.b (.b (.w 0x10e8a7021c) 0x21e20e0e4c71c38c1438a18e00) 0x8f867831c) 0x10e0a38200)) (.b (.b (.b (.b (.w 0x8f087052620e1460a1c400) 0x10e8a7031c) 0x10e8a7031c) 0x10e8a7021c) 0x10e8a7021c)) (.b (.b (.b (.b (.b (.w 0x8f087052620e1460a1c400) 0x10e8a7031c) 0x10e8a7031c) 0x10e8a7021c) 0x10e8a7021c) 0x107063050e)) (.b (.b (.b (.b (.b (.b (.w 0x87082850e) 0x87082850e) 0x87082850e) 0x87082850e) 0x87082850e) 0x87082850e) 0x87082850e)) (.b (.b (.b (.b (.b (.b (.b (.w 0x870a2840e) 0x870a2840e) 0x870a2840e) 0x870a2840e) 0x870a2840e) 0x870a2840e) 0x870a2840e) 0x10e0e4c61c38c1438a18600)) (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x8f087052620e1460a18400) 0x10e8a7031c) 0x10e8a7031c) 0x10e8a7021c) 0x10e8a7021c) 0x10e0e4c61c38c1438a18600) 0x10e0e4c61c38c1438a18600) 0x87082850e) 0x870a2840e)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x8f087052620e1460a18400) 0x10e8a7031c) 0x10e8a7031c) 0x10e8a7021c) 0x10e8a7021c) 0x10e0e4c61c38c1438a18600) 0x10e0e4c61c38c1438a18600) 0x87082850e) 0x870a2840e) 0x107063050c))))))) trivial (by decide +kernel)

def bS43 := mk 64 38 0x9608e095d91d8dc89c7db75b71b85a81a79a8598197d97987587186cd68d64c60c54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0x13f003fff 0x3c0fe3833a 0 0
set_option maxHeartbeats 4000000 in
def b43 : Dead 64 4 false bS43 :=
  dead_of_mk (R := [bS31, bS33, bS40]) (t := (.n 33 [15,16,17,21,22,23,35,37,34,36] [0x150888020c,0x150888020c,0x1508880214,0x1508880216,0x150888020e,0x150888020e,0x484340,0x484340] (.b (.b (.w (.w 0x1108a80238)) (.w 0x908a74438)) (.b (.w 0x908874538) (.n 34 [19,20,30,31,14,18] [0x44221c1498e30600,0x44221c14a0e30600,0x908a78238,0x908a7c238] (.b (.b (.w (.w (.n 35 [19,20,30,31,38,39,14,18] [0x44021c1498e30600,0x44021c14a0e30600,0x900a78238,0x900a7c238,0x1530870318,0x1538870318] (.b (.b (.w (.w (.n 36 [14,18,19,20,30,31,38,39,40,41] [0x40ea27031c,0x40ea270324,0x40ea270326,0x40ea270328,0xcf2075138,0xcfa075138,0x1530884318,0x1538884318] (.b (.b (.w 0xd52075138) (.w 0xd42285040)) (.b (.w 0xd4a285040) (.n 37 [14,18,19,20,30,31,40,41,38,39] [0x450a08031c,0x450a080324,0x450a080326,0x450a080328,0x4d0a48033c,0x4d0a48033e,0xd42685240,0xd4a685240] (.b (.b (.w 0xd52285040) (.w 0xd32085140)) (.b (.w 0xd3a085140) (.n 30 [17,21,15,16,22,23] [0x53c30c1050818700,0x53c30c105881c700] (.b (.b (.b (.b (.w (.w (.n 31 [15,16,17,21,22,23,42,43] [0x44d206431e,0x44d2064320,0x53e30c1050818700,0x53e30c105881c700,0x44d206432c,0x44d206432e] (.b (.b (.w 0xd62269032) (.w 0xd52069132)) (.b (.w 0xd5a069132) (.n 42 [14,18,19,20,38,39,40,41] [] (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w 0x8a84462221cc8e60608)) (.w 0x8a844429914c0a14608)) (.b (.w 0x8a844429914c0a14608) 0x4a4350)) (.b (.b (.w 0x8a844629914c0a14608) (.r 0 false 0xaeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xaeaa299e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040))) (.b (.b (.b (.w 0x8a844629914c0a14608) (.r 0 false 0xaeaa689a79648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xaeaa299a79648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) 0x49c34c)) (.b (.b (.b (.b (.w 0x8a84462221cc8e60608) 0x4542221cc8a14608) 0x4542221cc8a14608) 0x4542231cc8a14608) 0x4542231cc8a14608)) (.b (.b (.b (.b (.b (.w 0x8a84462221cc8e60608) 0x4542221cc8a14608) 0x4542221cc8a14608) 0x4542231cc8a14608) 0x4542231cc8a14608) 0x450326)) (.b (.b (.b (.b (.b (.b (.w 0x95082050a) 0x95082050a) 0x95082050a) 0x95082050a) 0x95082050a) 0x95082050a) 0x95082050a)) (.b (.b (.b (.b (.b (.b (.b (.w 0x950a2040a) 0x950a2040a) 0x950a2040a) 0x950a2040a) 0x950a2040a) 0x950a2040a) 0x950a2040a) 0x115088c4443991cc0e14808)))))))) (.w (.r 1 false 0x2aa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040))) (.b (.w (.r 1 false 0x2aa689e69648e28607de75c6da6585975544d24503ce34c2ca2481c61440c2040)) 0x10f063050e)) (.b (.b (.w (.r 1 false 0x2aa689e69648e28607de75c6da65840f5544d245758e34c1c62482ca1440420c0)) 0x43c38c1438a18600) 0x43c38c1438a18600)) (.b (.b (.b (.w (.r 1 false 0x2aa689e69648e28607de75c6da6583d05544d245758e34c1c62482ca1440420c0)) 0x43c38c1438a18600) 0x43c38c1438a18600) 0x10f063050c))))))))))) (.w 0x91882050a)) (.b (.w 0x918a2040a) (.r 2 false 0x9e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)))))) (.w 0x91082050a)) (.b (.w 0x910a2040a) (.n 35 [14,18,19,20,30,31] [0x10e0a38200,0x10e0a48200,0x44021c1498e30600,0x44021c14a0e30600,0x900a78238,0x900a7c238] (.w (.w (.r 2 false 0x9e69258a38217de75c6da6585d65544d24503ce34c2ca2481c61440c2040))))))))))) ⟨b31, b33, b40, trivial⟩ (by decide +kernel)

def bS44 := mk 64 32 0x7db79b75a71a6d96996d86986145946535d37ce74e64d58d60c5cc54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0xfd87fff 0xf3e3833a 0 0
def b44 : Dead 64 4 false bS44 :=
  dead_of_mk (R := []) (t := (.n 15 [18] [0xc7a22100a] (.w (.w (.n 16 [18,32,33] [0x148083c20a,0x1500818300,0x1508818300] (.w (.w (.n 17 [18,32,33,34,35] [0xc8a22100a,0x1500818300,0x1508818300,0x1510818300,0x1518818300] (.w (.w (.n 29 [32,33,34,35,36,37,18] [0x53a30f1040810702,0x53a30f1040810702,0x53a3101040810702,0x53a3101040810702,0x54821a1c98838614,0x54a21a1c98838614] (.b (.w 0x1530c6872630e1c6101c50c) (.w 0x1530c6872630e1c6101c50c))))))))))))) trivial (by decide +kernel)

def bS45 := mk 64 35 0x89c7db75b71b85a81a79a8598197d97987587187176cd68d64c60c54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0x1f003fff 0x40fe3833a 0 0
def b45 : Dead 64 4 false bS45 :=
  dead_of_mk (R := []) (t := (.n 29 [15,16,17,21,23,34,22] [0x14e887020c,0x14e887020c,0x14e887020c,0x14e8870216,0x474338,0x474338] (.b (.w (.w 0x10e8a7020e)) (.w (.n 22 [14,18,19,20,30,31,32,33] [0x8b0a2040a,0x8b082050a,0x4303961028e10402,0x4303961028e10402,0x10c0a58308,0x23221814b0a10402,0x23221814b0a10402,0x23221814b0a10402] (.w (.n 23 [14,18,19,20,30,31,32,33,36] [0x8b8a2040a,0x8b882050a,0x10b8a5830a,0x10b8a5830a,0x8c0a5c42c,0x8c8a5c42c,0x8c8a5c42c,0x8c8a5c42c,0x152081c300] (.w (.n 17 [30,31,32,33,36,37,14,18,19,20] [0x53c30c1050818700,0x53e30c1050818700,0x54030c1050818700,0x54230c1050818700,0x1520828300,0x1528828300] (.b (.b (.b (.b (.w (.w 0xa381932c61628a00)) (.w 0xa381932c61628a00)) (.b (.w 0xa381942c61628a00) 0x450326)) (.b (.b (.w 0xa381932c61628a00) 0xa381932c61628a00) 0xa381942c61628a00)) (.b (.b (.b (.w 0xa381932c61628a00) 0xa381932c61628a00) 0xa381942c61628a00) 0xa381932c61628a00))))))))))) trivial (by decide +kernel)

def bS46 := mk 64 31 0x79a7597196d97587186986d769669064d58d60c5cc54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0x7c03fff 0x43e3833a 0 0
def b46 : Dead 64 4 false bS46 :=
  dead_of_mk (R := []) (t := (.n 16 [14,18,19,20,27,28,29] [0x880a2040a,0x88082050a,0x10b8a58220,0x10b8a58220,0xcb084051e,0x10b8a58220,0x10b8a58220] (.w 0x10b8a58220))) trivial (by decide +kernel)

def bS47 := mk 64 34 0x85a81a79a8598197d97987587186cd68d64c60c54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0x7003fff 0xfe3833a 0 0
set_option maxHeartbeats 4000000 in
def b47 : Dead 64 4 false bS47 :=
  dead_of_mk (R := [bS36, bS37, bS39, bS43, bS45]) (t := (.n 27 [14,18,19,20,30,32,33,28,29,31] [0xc72035118,0xc92035118,0xc9a035118,0xca2035118,0xcf2035118,0xd02035118,0xd0a035118] (.b (.b (.b (.w 0xd12035118) (.w 0xd12035118)) (.b (.w 0xd12035118) (.w 0xce2235018))) (.b (.b (.w 0xd12035118) (.w 0xcea235018)) (.b (.w 0xcfa235018) (.n 28 [17,21,15,16,22,23] [0x53830c1050818700,0x53830c105881c700] (.b (.b (.b (.b (.w (.w (.n 29 [15,16,17,21,22,23,34,35] [0x14e887020c,0x14e887020c,0x14e8870214,0x14e8870216,0x14e887020e,0x14e887020e,0x474338,0x474338] (.w (.w (.n 32 [17,21,15,16,22,23,34,35,36,37] [0x54030c1050818700,0x54030c105881c700] (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w (.n 33 [15,16,17,21,22,23,34,35,36,37,38,39] [0x150888020c,0x150888020c,0x1508880214,0x1508880216,0x150888020e,0x150888020e,0x1508880238,0x1508880238,0x150888023a,0x150888023a,0x484340,0x484340] (.w (.w (.n 34 [19,20,30,31,14,18] [0x44021c1498e30400,0x44021c14a0e30400,0x900a78438,0x900a7c438] (.b (.b (.w (.w (.w (.n 35 [19,20,30,31,42,43,44,14,18] [0x44021c1498e30400,0x44021c14a0e30400,0x900a78438,0x900a7c438,0x1550870318,0x1558870318,0x1560870318] (.b (.b (.w (.w (.w (.n 36 [14,18,19,20,30,31,42,43,44,45,46,47] [0x40ea27031c,0x40ea270324,0x40ea270326,0x40ea270328,0xcf2074f38,0xcfa074f38] (.b (.b (.b (.b (.b (.b (.w 0xd82075138) (.w 0xd82075138)) (.b (.w 0xd82075138) (.w 0xd82075138))) (.b (.b (.w 0xd82075138) (.w 0xd82075138)) (.b (.w 0xd82075138) 0x490346))) (.b (.b (.b (.w 0xd82075138) (.w 0xd82075138)) (.b (.w 0xd82075138) (.r 0 false 0xbeeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040))) (.b (.b (.w 0xd82075138) (.r 0 false 0xbedbacaeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xbadbecaeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)))) (.b (.b (.b (.b (.w 0xd82075138) (.w 0xd82075138)) (.b (.w 0xd82075138) (.r 0 false 0xbeeb6bb2aa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040))) (.b (.b (.w 0xd82075138) (.r 0 false 0xbedbabb2aa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xbadbebb2aa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040))) (.b (.b (.b (.w 0xd82075138) (.r 0 false 0xb2baafbada689e69648a38607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xb2baaebeda689e69648a38607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xb2baadbeea689e69648a38607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)))) (.b (.b (.b (.b (.b (.w 0xd82075138) (.w 0xd82075138)) (.b (.w 0xd82075138) (.r 0 false 0xbeeb6ab2ba689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040))) (.b (.b (.w 0xd82075138) (.r 0 false 0xbedbaab2ba689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xbadbeab2ba689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040))) (.b (.b (.b (.w 0xd82075138) (.r 0 false 0xb2aaefbada689e69648a38607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xb2aaeebeda689e69648a38607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xb2aaedbeea689e69648a38607de75c6da6585d65544d24503ce34c2ca2481c61440c2040))) (.b (.b (.b (.b (.w 0xd82075138) (.r 0 false 0xaeab2fbada689e69648a38607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xaeab2ebeda689e69648a38607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xaeab2dbeea689e69648a38607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) 0x490344))))))) (.w (.w 0x91882050a))) (.b (.w (.w 0x918a2040a)) (.w (.n 14 [15,16,17,21,22,23,38,39,40,41,36,37] [0x10e8a7021c,0x10e8a7021c,0x870a2840e,0x87082850e,0x10e8a7021c,0x10e8a7021c,0x10e8a7021c,0x10e8a7021c,0x10e8a7021c,0x10e8a7021c] (.b (.b (.w 0x10e8a7021c) (.r 1 false 0xb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 1 false 0xb6caeaa689e69258e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)))))))))) (.w (.w 0x91082050a))) (.b (.w (.w 0x910a2040a)) (.w (.n 14 [15,16,17,21,22,23,35,38,39,40,41,36,37] [0x10e8a7021c,0x10e8a7021c,0x870a2840e,0x87082850e,0x10e8a7021c,0x10e8a7021c,0x10e0a38200,0x10e8a7021c,0x10e8a7021c,0x10e8a7021c,0x10e8a7021c] (.b (.b (.w 0x10e8a7021c) (.r 2 false 0x2aa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 2 false 0x2aa689e69258e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)))))))))))) (.w 0x900a74438)) (.b (.w 0x900a74438) 0x900674238)) (.b (.b (.w 0x900874538) (.r 3 false 0x9648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 3 false 0x9258e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040))) (.b (.b (.b (.w 0x900874538) (.r 3 false 0x9648a38607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 3 false 0x9258a38607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) 0x900474338)) (.b (.b (.b (.b (.w 0x44021c1c60a1c600) 0x900a74438) 0x900a74438) 0x900874538) 0x900874538)) (.b (.b (.b (.b (.b (.w 0x44021c1c60a1c600) 0x900a74438) 0x900a74438) 0x900874538) 0x900874538) 0x110063050e)) (.b (.b (.b (.b (.b (.b (.w 0x44021c1c60a18600) 0x900a74438) 0x900a74438) 0x900874538) 0x900874538) 0x44021c1c60a1c600) 0x44021c1c60a1c600)) (.b (.b (.b (.b (.b (.b (.b (.w 0x44021c1c60a18600) 0x900a74438) 0x900a74438) 0x900874538) 0x900874538) 0x44021c1c60a1c600) 0x44021c1c60a1c600) 0x110063050c)))))))) (.w (.r 4 false 0x228607de75c6da6585d65544d24503ce34c2ca2481c61440c2040))) (.b (.w (.r 4 false 0x228607de75c6da6585975544d24503ce34c2ca2481c61440c2040)) 0x10e063050e)) (.b (.b (.w (.r 4 false 0x228607de75c6da65840f5544d245758e34c1c62482ca1440420c0)) 0x43838c1438a18600) 0x43838c1438a18600)) (.b (.b (.b (.w (.r 4 false 0x228607de75c6da6583d05544d245758e34c1c62482ca1440420c0)) 0x43838c1438a18600) 0x43838c1438a18600) 0x10e063050c)))))))) ⟨b36, b37, b39, b43, b45, trivial⟩ (by decide +kernel)

def bS48 := mk 64 33 0x8197d97987587186546cd68d64c60c54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0x3003fff 0xfe3833a 0 0
def b48 : Dead 64 4 false bS48 :=
  dead_of_mk (R := []) (t := (.n 20 [15,16,17,21,22,23,26,27] [0x8a0834518,0x8a0834518,0x8a0a2840e,0x8a082850e,0x8a0834518,0x8a0834518,0x10a0a4c318,0x10a0a4c318] (.w 0x8a0834518))) trivial (by decide +kernel)

def bS49 := mk 64 29 0x7186986d769661464d58d60c5cc54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0x1c03fff 0x3e3833a 0 0
def b49 : Dead 64 4 false bS49 :=
  dead_of_mk (R := []) (t := (.n 20 [15,16,17,21,25] [0x8a0834518,0x8a0834518,0x8a0a2840e,0x8a082850e,0x10a0a4c318] (.w 0x8a0834518))) trivial (by decide +kernel)

def bS50 := mk 64 30 0x7587186986d769664d58d60c5cc54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0x1c03fff 0x3e3833a 0 0
set_option maxHeartbeats 4000000 in
def b50 : Dead 64 4 false bS50 :=
  dead_of_mk (R := [bS28, bS41, bS38, bS46]) (t := (.n 25 [14,18,19,20,26,27,28,29] [0xc72035118,0xc92035118,0xc9a035118,0xca2035118,0xcd2034f18] (.b (.b (.b (.w 0xcf2035118) (.w 0xcf2035118)) (.b (.w 0xcf2035118) (.w 0xcda235018))) (.b (.b (.w 0xcf2035118) (.w 0xce2235018)) (.b (.w 0xcea235018) (.n 26 [17,21,15,16] [0x14d0828300,0x14d081c300] (.b (.b (.w (.w (.n 27 [15,16,17,21,30,31] [0x40ba25831e,0x40ba258320,0x14d8828300,0x14d881c300] (.b (.b (.w 0xd0205d12c) (.w 0xcf225d02c)) (.b (.w 0xcfa25d02c) (.n 28 [15,16,17,21,30,31] [] (.b (.b (.b (.b (.b (.b (.w (.w (.n 29 [15,16,17,21,30,31,32,33] [0x14e887020c,0x14e887020c,0x14e8870214,0x14e8870216,0x14e8470234,0x14e8470234,0x474338,0x474338] (.w (.w (.n 30 [14,18,19,20] [] (.b (.b (.b (.b (.w (.w (.n 31 [14,18,19,20,36,37] [0x14f8878208,0x14f8878212,0x14f887820a,0x14f887820a,0x1520868318,0x1528868318] (.w (.w (.n 14 [15,16,17,21,32,33,34,35] [] (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w (.n 18 [15,16,17,21,32,33,34,35,40,41] [0xc7a025108,0xc82025108,0xc8a025108,0xcaa025108,0xd02025108,0xd0a025108,0xd12025108,0xd1a025108] (.b (.b (.w 0xd52025108) (.w 0xd42625208)) (.b (.w 0xd4a625208) (.n 40 [19,20,36,37,38,39] [0x1498838318,0x14a0838318,0x55031e14c0a58608,0x55031e14c0a58608,0x55031f14c0a58608,0x55031f14c0a58608] (.w (.w (.n 41 [19,20,36,37,38,39,42,43] [0x1498838318,0x14a0838318,0x15488a023c,0x15488a023c,0x15488a023e,0x15488a023e,0x1550838318,0x1558838318] (.w (.w (.n 42 [15,16,17,21,32,33,34,35] [0x4502181478e10402,0x4502181480e10402,0x55421c1070e30414,0x55421c1070e3040e,0x55421c1070e3020e,0x55421c1070e3020e,0x55421d1070e3020e,0x55421d1070e3020e] (.w (.w (.w (.n 43 [15,16,17,21,32,33,34,35,46,47,48] [0x4502181478e10402,0x4502181480e10402,0x55621c1070e30414,0x55621c1070e3040e,0x55621c1070e3020e,0x55621c1070e3020e,0x55621d1070e3020e,0x55621d1070e3020e,0x15708a0308,0x15788a0308,0x15808a0308] (.w (.w (.w (.n 44 [15,16,17,21,32,33,34,35,46,47,48,49,50,51] [0x414a2a031e,0x414a2a0320,0x55821c1070e30414,0x55821c1070e3040e,0x55821c1070e3020e,0x55821c1070e3020e,0x55821d1070e3020e,0x55821d1070e3020e] (.b (.b (.b (.b (.b (.b (.w 0xda20a5150) (.w 0xda20a5150)) (.b (.w 0xda20a5150) (.w 0x1160ca873858e306121c40c))) (.b (.b (.w 0xda20a5150) (.w 0x1160ca873858e306121c40c)) (.b (.w 0x1160ca873858e306121c40c) 0x4b0356))) (.b (.b (.b (.w 0xda20a5150) (.w 0x8b045622a2ce0868f1c70c3c38818400)) (.b (.w 0x8b045622a2ce0868f1c70c3c38818400) (.r 0 false 0xcf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040))) (.b (.b (.w 0x8b045622a2ce0868f1c70c3c38818400) (.r 0 false 0xcf1cb0beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xcb1cf0beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)))) (.b (.b (.b (.b (.w 0xda20a5150) (.w 0x8b045622a2ce0868f1c70c3c38818400)) (.b (.w 0x8b045622a2ce0868f1c70c3c38818400) (.r 0 false 0xcf2c6fc2eb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040))) (.b (.b (.w 0x8b045622a2ce0868f1c70c3c38818400) (.r 0 false 0xcf1cafc2eb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xcb1cefc2eb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040))) (.b (.b (.b (.w 0x1160cac73858e306121c40c) (.r 0 false 0xc2fbb3cb1b6caaba689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xc2fbb2cf1b6caaba689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xc2fbb1cf2b6caaba689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)))) (.b (.b (.b (.b (.b (.w 0xda20a5150) (.w 0x8b045622a2ce0868f1c70c3c38818400)) (.b (.w 0x8b045622a2ce0868f1c70c3c38818400) (.r 0 false 0xcf2c6ec2fb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040))) (.b (.b (.w 0x8b045622a2ce0868f1c70c3c38818400) (.r 0 false 0xcf1caec2fb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xcb1ceec2fb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040))) (.b (.b (.b (.w 0x1160cac73858e306121c40c) (.r 0 false 0xc2ebf3cb1b6caaba689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xc2ebf2cf1b6caaba689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xc2ebf1cf2b6caaba689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040))) (.b (.b (.b (.b (.w 0x1160cac73858e306121c40c) (.r 0 false 0xbeec33cb1b6caaba689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xbeec32cf1b6caaba689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0xbeec31cf2b6caaba689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) 0x4b0354))))))))))))))))))))))) (.w 0x10e8a7031c)) (.b (.w 0x10e8a7031c) 0x8e867031c)) (.b (.b (.w 0x10e8a7021c) (.r 1 false 0x9e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 1 false 0x9e69648a38607de75c6da6585d65544d24503ce34c2ca2481c61440c2040))) (.b (.b (.b (.w 0x10e8a7021c) (.r 1 false 0x9e69648e28217de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 1 false 0x9e69648a38217de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) 0x10e066851c)) (.b (.b (.b (.b (.w 0x87082850e) 0x87082850e) 0x87082850e) 0x87082850e) 0x87082850e)) (.b (.b (.b (.b (.b (.w 0x870a2840e) 0x870a2840e) 0x870a2840e) 0x870a2840e) 0x870a2840e) (.n 17 [19,20,36,37,38,39,18] [0x1498838318,0x14a0838318,0x888a2040a,0x888a2040a,0x888a2040a,0x888a2040a] (.b (.w 0x888a2040a) (.n 18 [15,16,32,33,34,35,21] [0x890a2840e,0x890a2840e,0x890a2840e,0x890a2840e,0x890a2840e,0x890a2840e] (.b (.w 0x890a2840e) (.n 15 [36,37,38,39,19,20] [0x43c3961088a3c402,0x43c3961088a3c402,0x43e3961088a3c402,0x43e3961088a3c402] (.b (.b (.w (.w 0x46052c2111478a14402)) (.w (.r 2 false 0x289e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040))) (.b (.w (.r 2 false 0x289e69648e28607de75c6da6585d65535124503ce34c2ca2481c61440c2040)) 0x450326))))))))) (.b (.b (.b (.b (.b (.b (.w 0x23820e146081c50c) 0x23820e146081c50c) 0x23820e146081c50c) 0x23a20e146081c50c) 0x23a20e146081c50c) 0x87082850e) 0x870a2840e)) (.b (.b (.b (.b (.b (.b (.b (.w 0x23820e146081c50c) 0x23820e146081c50c) 0x23820e146081c50c) 0x23a20e146081c50c) 0x23a20e146081c50c) 0x87082850e) 0x870a2840e) 0x107063050c)))))))) (.w 0x43c29814b0e14608)) (.b (.w 0x43c29814b0e14608) 0x450326)) (.b (.b (.w 0x8f082050a) 0x8f082050a) 0x8f082050a)) (.b (.b (.b (.w 0x8f0a2040a) 0x8f0a2040a) 0x8f0a2040a) (.n 14 [15,16,17,21,32,33,34,35] [0x23428e1060a1c40c,0x23428e1060a1c40c,0x870a2840e,0x87082850e,0x23a29a107081c500,0x23a29a107081c500,0x23829a107081c500,0x23829a107081c500] (.w 0x23829a107081c500)))))))))) (.w 0x10e0a6820e)) (.b (.w 0x10e0a6820e) 0x470334)) (.b (.b (.w 0x8e082850e) 0x8e082850e) 0x8e082850e)) (.b (.b (.b (.w 0x8e0a2840e) 0x8e0a2840e) 0x8e0a2840e) (.n 17 [14,18,19,20] [0x14e8870314,0x14e8870314,0x14e8870314,0x14e8870314] (.w 0x14e8870314)))) (.b (.b (.b (.b (.w 0x43829a1460c1c70c) 0x10e0a6820e) 0x10e0a6820e) 0x8e082850e) 0x8e0a2840e)) (.b (.b (.b (.b (.b (.w 0x43829a1460c1c70c) 0x10e0a6820e) 0x10e0a6820e) 0x8e082850e) 0x8e0a2840e) 0x10e063050c)))))))) (.w (.r 3 false 0x1e75c6da6585d65544d24503ce34c2ca2481c61440c2040))) (.b (.w (.r 3 false 0x1e75c6da6585d65544d244f40e34c2ca2481c61440c2040)) 0x10d063050c)))))))) ⟨b28, b41, b38, b46, trivial⟩ (by decide +kernel)

def bS51 := mk 64 30 0x7587186d46146cd68d64c60c54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0x1103fff 0xfe3833a 0 0
def b51 : Dead 64 4 false bS51 :=
  dead_of_mk (R := [bS42]) (t := (.n 27 [14,18,28,29] [0x8a0a3821a,0x8a0a4821a,0x14e0850300,0x14e8850300] (.w (.w (.n 19 [15,16,17,21,22,23,25,26] [0x10a0a4c20c,0x10a0a4c20c,0x10a0a4c214,0x10a0a4c216,0x10a0a4c20e,0x10a0a4c20e] (.b (.b (.w (.w 0x10a0a4c318)) (.w 0x898a34418)) (.b (.w 0x898834518) (.n 25 [14,18,28,29,30,31] [0x4ca244c31c,0x4ca244c324,0x14e0830300,0x14e8830300] (.b (.b (.w 0xd02251026) (.w 0xcf2035118)) (.b (.w 0xcfa035118) (.n 26 [14,18,30,31,28,29] [0x4ca244c31c,0x4ca244c324,0xcf2651226,0xcfa651226] (.b (.b (.w 0xd02251026) (.w 0xce2051126)) (.b (.w 0xcea051126) (.n 28 [15,16,17,21,22,23] [0x5382131060818700,0x5382131060818700,0x5382131060c28700,0x5382131060c2c700,0x538213106081c700,0x538213106081c700] (.w (.w (.n 29 [15,16,17,21,22,23,32,33] [0x14e887020c,0x14e887020c,0x53a2131060c28700,0x53a2131060c2c700,0x14e887020e,0x14e887020e,0x474338,0x474338] (.w (.w (.n 30 [15,16,17,21,22,23,32,33,34,35] [0x53c2131060818700,0x53c2131060818700,0x53c2131060c28700,0x53c2131060c2c700,0x53c213106081c700,0x53c213106081c700] (.b (.b (.b (.b (.w (.w 0x8784382931460a1c600)) (.w 0x8f0a74438)) (.b (.w 0x8f0a74438) 0x8f0674238)) (.b (.b (.w 0x8f0874538) (.r 0 false 0x8e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0x8a38607de75c6da6585d65544d24503ce34c2ca2481c61440c2040))) (.b (.b (.b (.w 0x8f0874538) (.r 0 false 0x8e28217de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0x8a38217de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) 0x8f0474338)))))))))))))))))))))) ⟨b42, trivial⟩ (by decide +kernel)

def bS52 := mk 64 30 0x7587186146cd68d64c60c54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0x1003fff 0xfe3833a 0 0
def b52 : Dead 64 4 false bS52 :=
  dead_of_mk (R := [bS51]) (t := (.n 20 [15,16,17,21,22,23,25,26,27] [0x8a0834518,0x8a0834518,0x8a0a2840e,0x8a082850e,0x8a0834518,0x8a0834518,0x8a0434318] (.b (.b (.w 0x8a0834518) (.r 0 false 0x75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0x75c69b6585d65544d24503ce34c2ca2481c61440c2040)))) ⟨b51, trivial⟩ (by decide +kernel)

def bS53 := mk 64 26 0x59464d58d60c5cc54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0x403fff 0x3e3833a 0 0
def b53 : Dead 64 4 false bS53 :=
  dead_of_mk (R := [bS44]) (t := (.n 23 [14,18,20,19] [0x8b8a2040a,0x8b882050a,0x10a0e1c40c] (.b (.w 0x10b8a5820a) (.n 19 [15,16,17,21,24,25] [0x898834518,0x898834518,0x898a2840e,0x89882850e,0x898434318] (.b (.w 0x898834518) (.n 25 [14,18] [0x898a3821a,0x898a4821a] (.w (.w (.n 20 [15,16,17,21,24] [0x8a0a34418,0x8a0a34418,0x8a0a2840e,0x8a082850e] (.b (.w 0x8a0a34418) (.n 24 [14,18,26,27] [0x40a224c31c,0x40a224c324] (.b (.b (.w 0xce2051126) (.w 0xcd2251026)) (.b (.w 0xcda251026) (.n 26 [15,16,17,21] [0x5342131060c18700,0x5342131060c18700,0x5342131060c18700,0x5342131060c2c700] (.w (.w (.n 27 [15,16,17,21,28,29] [0x14d886820c,0x14d886820c,0x14d8868214,0x14d8868216,0x46c334,0x46c334] (.w (.w (.n 14 [15,16,17,21,28,29,30,31] [] (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w 0x86852620e1460c1c50c)) (.w 0x86852620e1460c1c50c)) (.b (.w 0x86852620e1460c1c50c) 0x86852620e1460c1c50c)) (.b (.b (.w 0x86c52620e1460c1c50c) (.r 0 false 0x7de75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0x79f75c6da6585d65544d24503ce34c2ca2481c61440c2040))) (.b (.b (.b (.w 0x86c52620e1460c1c50c) (.r 0 false 0x7de71d6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0x79f71d6da6585d65544d24503ce34c2ca2481c61440c2040)) 0x10d0a38200)) (.b (.b (.b (.b (.w 0x87082850e) 0x87082850e) 0x87082850e) 0x87082850e) 0x87082850e)) (.b (.b (.b (.b (.b (.w 0x870a2840e) 0x870a2840e) 0x870a2840e) 0x870a2840e) 0x870a2840e) 0x10d0e4c41c38c1038e18400)) (.b (.b (.b (.b (.b (.b (.w 0x22628e1060a1c40c) 0x22628e1060a1c40c) 0x22628e1060a1c40c) 0x22628e1060a1c40c) 0x22628e1060a1c40c) 0x87082850e) 0x870a2840e)) (.b (.b (.b (.b (.b (.b (.b (.w 0x22628e1060a1c40c) 0x22628e1060a1c40c) 0x22628e1060a1c40c) 0x22628e1060a1c40c) 0x22628e1060a1c40c) 0x87082850e) 0x870a2840e) 0x107063050c)))))))))))))))))))))) ⟨b44, trivial⟩ (by decide +kernel)

def bS54 := mk 64 24 0x5cd40d54c44c54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0x3fff 0xe3833a 0 0
def b54 : Dead 64 4 false bS54 :=
  dead_of_mk (R := []) (t := (.n 15 [14,18,19,20] [] (.b (.b (.b (.b (.w (.w 0x148083c208)) (.w 0x148083c208)) (.b (.w 0x148083c208) 0x450326)) (.b (.b (.w 0x87882050a) 0x87882050a) 0x87882050a)) (.b (.b (.b (.w 0x878a2040a) 0x878a2040a) 0x878a2040a) (.n 23 [14,18,19,20] [0x870a34418,0x890a34418,0x8b8a4041e,0x8b8a4041e] (.w 0x8b8a4041e)))))) trivial (by decide +kernel)

def bS55 := mk 64 24 0x5105cc40c54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0x11fff 0xe3833a 0 0
def b55 : Dead 64 4 false bS55 :=
  dead_of_mk (R := []) (t := (.n 19 [15,17,21,22,23] [] (.b (.b (.b (.b (.b (.w (.w 0x14a084c218)) (.w 0x14a084c20c)) (.b (.w 0x14a084c218) 0x1098a1c20c)) (.b (.b (.w 0x89882850e) 0x89882850e) 0x89882850e)) (.b (.b (.b (.w 0x898a2840e) 0x898a2840e) 0x898a2840e) 0x14a084c218)) (.b (.b (.b (.b (.w 0x14a084c218) (.n 15 [14,18,13] [0xc98a34418,0xc98a34418] (.b (.w 0xc98a34418) (.n 13 [17,21,22] [0x868a2840e,0x86882850e] (.b (.w 0x1068a3020e) (.n 20 [17,21,22] [0x8a0a2840e,0x8a082850e] (.b (.w 0x8a0834518) (.n 14 [17,21] [] (.b (.b (.w (.w (.n 17 [18] [0xc8a22100a] (.w 0x14d0a4c61c28c1850c18500)))) (.w 0x87082850e)) (.b (.w 0x870a2840e) (.n 17 [18] [] (.b (.w 0x888a2040a) (.n 18 [21] [] (.b (.w 0x890a2840e) .e)))))))))))))) 0x14a084c218) 0x89882850e) 0x898a2840e)))) trivial (by decide +kernel)

def bS56 := mk 64 25 0x60c5cc54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0x1fff 0x1e3833a 0 0
def b56 : Dead 64 4 false bS56 :=
  dead_of_mk (R := [bS50, bS49, bS53]) (t := (.n 13 [15,16,17,21,23,24,22] [0x146883020c,0x146883020c,0x146883020c,0x1468830216,0x434318,0x434318] (.b (.w (.w 0x1068a3020e)) (.w (.n 22 [14,18,19,20] [0x8b0a2040a,0x8b082050a] (.b (.b (.w (.n 23 [14,18,19,20,26] [0x8b8a2040a,0x8b882050a,0x10b8a5830a,0x10b8a5830a,0x14d081c300] (.w (.n 24 [14,18,27,19,20,26] [0x14c0810302,0x14c0824302,0x14d8830300] (.b (.b (.b (.w (.w (.w 0xcd2035118))) (.w (.w (.r 0 false 0x75c6da6585d65544d24503ce34c2ca2481c61440c2040)))) (.b (.w (.w 0xcd2035118)) (.w (.r 1 false 0x1c6da6585d65544d24503ce34c2ca2481c61440c2040)))) (.b (.b (.w (.w 0xcd2035118)) (.w (.r 1 false 0x1c6da6585d65535124503ce34c2ca2481c61440c2040))) 0x450326)))))) (.r 2 false 0x6585d65544d24503ce34c2ca2481c61440c2040)) (.r 2 false 0x6585d65535124503ce34c2ca2481c61440c2040))))))) ⟨b50, b49, b53, trivial⟩ (by decide +kernel)

def bS57 := mk 64 24 0x5cc40c54b40b3cb5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0x1fff 0xe3833a 0 0
def b57 : Dead 64 4 false bS57 :=
  dead_of_mk (R := [bS53, bS55]) (t := (.n 16 [14,18,19,20] [0x880a2040a,0x88082050a] (.b (.b (.w (.n 15 [14,18,19,20,24,13] [0x1080a3c210,0x1080a3c20a,0x1080a3c20a,0x1080a3c20a,0x14c0818300] (.b (.w (.w 0x1080a3c308)) (.w (.r 0 true 0x61934c4975953944d140f1442ca2481c6003081))))) (.r 1 false 0x5d65544d24503ce34c2ca2481c61440c2040)) (.r 1 false 0x5d65535124503ce34c2ca2481c61440c2040)))) ⟨b53, b55, trivial⟩ (by decide +kernel)

def bS58 := mk 64 24 0x5ca58a44a4893493095084c83885c75875474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0x7ff 0xe3833a 0 0
set_option maxHeartbeats 4000000 in
def b58 : Dead 64 4 false bS58 :=
  dead_of_mk (R := [bS47, bS48, bS52, bS56, bS54, bS57]) (t := (.n 11 [17,22,23,15,16,21] [0xc8a00d102,0xcb200d102,0xcba00d102] (.b (.b (.b (.w 0xcc200d102) (.w 0xcc200d102)) (.b (.w 0xcc200d102) (.w 0xc7a20d002))) (.b (.b (.w 0xcc200d102) (.w 0xc8220d002)) (.b (.w 0x858a2840e) (.n 12 [15,16,17,21,22,23] [] (.b (.b (.b (.b (.b (.b (.w (.w (.n 13 [15,16,17,21,22,23,24,25] [0x146883020c,0x146883020c,0x1468830214,0x1468830216,0x146883020e,0x146883020e,0x434318,0x434318] (.w (.w (.n 24 [14,18,19,20] [0x14c0810302,0x14c0824302] (.b (.b (.w (.w (.w (.n 25 [14,18,28,29,30,19,20] [0x14c8810302,0x14c8824302,0x14e0830300,0x14e8830300,0x14f0830300] (.b (.b (.w (.w (.w (.n 26 [14,18,19,20,28,29,30,31,32,33] [0xc72035118,0xc92035118,0xc9a035118,0xca2035118] (.b (.b (.b (.b (.b (.b (.w 0xd12035118) (.w 0xd12035118)) (.b (.w 0xd12035118) (.w 0xd12035118))) (.b (.b (.w 0xd12035118) (.w 0xd12035118)) (.b (.w 0xd12035118) 0x468332))) (.b (.b (.b (.w 0xd12035118) (.w 0xd12035118)) (.b (.w 0xd12035118) (.r 0 false 0x8607de75c6da6585d65544d24503ce34c2ca2481c61440c2040))) (.b (.b (.w 0xd12035118) (.r 0 false 0x85f81e75c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0x81f85e75c6da6585d65544d24503ce34c2ca2481c61440c2040)))) (.b (.b (.b (.b (.w 0xd12035118) (.w 0xd12035118)) (.b (.w 0xd12035118) (.r 0 false 0x8607dd79c6da6585d65544d24503ce34c2ca2481c61440c2040))) (.b (.b (.w 0xd12035118) (.r 0 false 0x85f81d79c6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0x81f85d79c6da6585d65544d24503ce34c2ca2481c61440c2040))) (.b (.b (.b (.w 0xd12035118) (.r 0 false 0x79d72181f6da6195d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0x79d72085f6da6195d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0x79d71f8606da6195d65544d24503ce34c2ca2481c61440c2040)))) (.b (.b (.b (.b (.b (.w 0xd12035118) (.w 0xd12035118)) (.b (.w 0xd12035118) (.r 0 false 0x8607dc79d6da6585d65544d24503ce34c2ca2481c61440c2040))) (.b (.b (.w 0xd12035118) (.r 0 false 0x85f81c79d6da6585d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0x81f85c79d6da6585d65544d24503ce34c2ca2481c61440c2040))) (.b (.b (.b (.w 0xd12035118) (.r 0 false 0x79c76181f6da6195d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0x79c76085f6da6195d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0x79c75f8606da6195d65544d24503ce34c2ca2481c61440c2040))) (.b (.b (.b (.b (.w 0xd12035118) (.r 0 false 0x75c7a181f6da6195d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0x75c7a085f6da6195d65544d24503ce34c2ca2481c61440c2040)) (.r 0 false 0x75c79f8606da6195d65544d24503ce34c2ca2481c61440c2040)) 0x468330))))))) (.w (.w (.r 1 false 0x207de75c6da6585d65544d24503ce34c2ca2481c61440c2040)))) (.b (.w (.w (.r 1 false 0x207de75c6da6585d65535124503ce34c2ca2481c61440c2040))) 0x450326)))))) (.w (.w (.r 2 false 0x75c6da6585d65544d24503ce34c2ca2481c61440c2040)))) (.b (.w (.w (.r 2 false 0x75c6da6585d65535124503ce34c2ca2481c61440c2040))) 0x450326)))))))) (.w (.r 3 false 0x185d65544d24503ce34c2ca2481c61440c2040))) (.b (.w (.r 3 false 0x185975544d24503ce34c2ca2481c61440c2040)) 0x1060a1c20c)) (.b (.b (.w 0x86082850e) 0x86082850e) 0x86082850e)) (.b (.b (.b (.w 0x860a2840e) 0x860a2840e) 0x860a2840e) (.n 13 [17,21,15,16,22,23] [0x434318,0x434318] (.b (.b (.b (.b (.w (.w 0x1068a3020e)) (.w 0x1068a3020c)) (.b (.w 0x1068a3020c) 0x106863030e)) (.b (.b (.w 0x1068a3020e) (.r 4 false 0x5d65544d24503ce34c2ca2481c61440c2040)) (.r 4 false 0x5975544d24503ce34c2ca2481c61440c2040))) (.b (.b (.b (.w 0x1068a3020e) (.r 4 false 0x5d65544d244f40e34c2ca2481c61440c2040)) (.r 4 false 0x5975544d244f40e34c2ca2481c61440c2040)) 0x1068a3020e))))) (.b (.b (.b (.b (.w (.r 3 false 0x1840f5544d245758e34c1c62482ca1440420c0)) (.r 5 false 0x5d65544d24503ce34c2ca2481c61440c2040)) (.r 5 false 0x5975544d24503ce34c2ca2481c61440c2040)) 0x86082850e) 0x860a2840e)) (.b (.b (.b (.b (.b (.w (.r 3 false 0x183d05544d245758e34c1c62482ca1440420c0)) (.r 5 false 0x5d65544d244f40e34c2ca2481c61440c2040)) (.r 5 false 0x5975544d244f40e34c2ca2481c61440c2040)) 0x86082850e) 0x860a2840e) 0x106041c50c)))))))) ⟨b47, b48, b52, b56, b54, b57, trivial⟩ (by decide +kernel)

def bS59 := mk 64 23 0x4893493095084c83885875474474464063c65054c54853843443042c32832422020c21c11810811401000c0040 0x3ff 0x63833a 0 0
def b59 : Dead 64 4 false bS59 :=
  dead_of_mk (R := []) (t := (.n 17 [10,11,12,13,14,18,19,20] [] (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w 0x88840c302)) (.w 0x88840c302)) (.b (.w 0x88840c302) 0x450326)) (.b (.b (.w 0x88840c302) 0x88840c302) 0x88840c302)) (.b (.b (.b (.w 0x88840c302) 0x88840c302) 0x88840c302) 0x88840c302)) (.b (.b (.b (.b (.w 0x88840c302) 0x88840c302) 0x88840c302) 0x88840c302) 0x88840c302)) (.b (.b (.b (.b (.b (.w 0x88840c302) 0x88840c302) 0x88840c302) 0x88840c302) 0x88840c302) 0x434318)) (.b (.b (.b (.b (.b (.b (.w 0x88880c502) 0x88880c502) 0x88880c502) 0x88880c502) 0x88880c502) 0x88880c502) 0x88880c502)) (.b (.b (.b (.b (.b (.b (.b (.w 0x88880c502) 0x88880c502) 0x88880c502) 0x88880c502) 0x88880c502) 0x88880c502) 0x88880c502) 0x1088414502)))) trivial (by decide +kernel)

def bS60 := mk 64 20 0x40e3ce44b3892c94c72474464063c64852c51c53843443042c32832422020c21c11810811401000c0040 0x4aff 0xb833a 0 0
def b60 : Dead 64 4 false bS60 :=
  dead_of_mk (R := []) (t := (.n 17 [10,18,12,13] [0x4058629100,0xc9202d100] (.b (.b (.w 0xca202d100) (.w 0xc6222d000)) (.b (.w 0xc6a22d000) (.n 12 [8,15,16,19] [] (.b (.b (.b (.b (.w (.w 0x860808500)) (.w 0x860808500)) (.b (.w 0x860808500) 0x860808500)) (.b (.b (.w 0x860808500) 0x860808500) 0x43030c)) (.b (.b (.b (.w 0x86081c500) (.n 8 [10,18] [0x4458629004] (.b (.w 0xca222d004) (.w 0xc6a02d104)))) 0x86081c500) 0x86081c500))))))) trivial (by decide +kernel)

def bS61 := mk 64 20 0x44b3892c94c72474464063c64852c51c53843443042c32832422020c21c11810811401000c0040 0xaff 0xb833a 0 0
def b61 : Dead 64 4 false bS61 :=
  dead_of_mk (R := [bS60]) (t := (.n 14 [8,17,19,15,16] [0xc72009100,0xc7202d100,0xc7201d100] (.b (.b (.w 0xca2025102) (.w 0xc7a225002)) (.b (.w 0xc82225002) (.r 0 false 0x4d24503ce34c2ca2481c61440c2040))))) ⟨b60, trivial⟩ (by decide +kernel)

def bS62 := mk 64 20 0x3892c94c72474464063c64852c51c53843443042c32832422020c21c11810811401000c0040 0x2ff 0xb833a 0 0
def b62 : Dead 64 4 false bS62 :=
  dead_of_mk (R := [bS61]) (t := (.n 11 [8,19,15,16,17] [0x42c304,0x42c30e] (.b (.b (.b (.w 0x1058418500) (.r 0 false 0x4d24503ce34c2ca2481c61440c2040)) (.r 0 false 0x4d24113ce34c2ca2481c61440c2040)) (.r 0 false 0x4d23d140e34c2ca2481c61440c2040)))) ⟨b61, trivial⟩ (by decide +kernel)

def bS63 := mk 64 21 0x5084c83884464063c65054c54853843443042c32832422020c21c11810811401000c0040 0x17f 0x3833a 0 0
def b63 : Dead 64 4 false bS63 :=
  dead_of_mk (R := [bS58, bS59]) (t := (.n 9 [7,10,11,14,19,20,12,13,18] [0xc3a009100,0xc52009100,0xc5a009100,0xc72009100,0xc9a009100,0xca2009100] (.b (.b (.b (.w 0xcaa009100) (.w 0xcaa009100)) (.b (.w 0xcaa009100) (.w 0xc62209000))) (.b (.b (.w 0xcaa009100) (.w 0xc6a209000)) (.b (.w 0xc92209000) (.n 7 [15,16,17] [] (.b (.b (.b (.w (.w (.w (.n 10 [15,16,17,21,22,23] [] (.b (.b (.b (.b (.b (.b (.w 0xcc200d102) (.w 0xcc200d102)) (.b (.w 0xcc200d102) (.w 0x1050a1c20c))) (.b (.b (.w 0xcc200d102) (.w 0x1050a1c20c)) (.b (.w 0x1050a1c20c) 0x42830e))) (.b (.b (.b (.w 0xcc200d102) (.w 0xcc200d102)) (.b (.w 0xcc200d102) (.r 0 false 0x5d65544d24503ce34c2ca2481c61440c2040))) (.b (.b (.w 0xcc200d102) (.r 0 false 0x5d55944d24503ce34c2ca2481c61440c2040)) (.r 0 false 0x5955d44d24503ce34c2ca2481c61440c2040)))) (.b (.b (.b (.b (.w 0xcc200d102) (.w 0xcc200d102)) (.b (.w 0xcc200d102) (.r 0 false 0x5d65544d24113ce34c2ca2481c61440c2040))) (.b (.b (.w 0xcc200d102) (.r 0 false 0x5d55944d24113ce34c2ca2481c61440c2040)) (.r 0 false 0x5955d44d24113ce34c2ca2481c61440c2040))) (.b (.b (.b (.w 0x105041c50c) (.r 0 false 0x4503d44d25d654e34c2ca2481871440c2040)) (.r 0 false 0x4503d44d259754e34c2ca2481871440c2040)) (.r 0 false 0x4503d44d255758e34c2ca2481871440c2040)))) (.b (.b (.b (.b (.b (.w 0xcc200d102) (.w 0xcc200d102)) (.b (.w 0xcc200d102) (.r 0 false 0x5d65544d23d140e34c2ca2481c61440c2040))) (.b (.b (.w 0xcc200d102) (.r 0 false 0x5d55944d23d140e34c2ca2481c61440c2040)) (.r 0 false 0x5955d44d23d140e34c2ca2481c61440c2040))) (.b (.b (.b (.w 0x105041c50c) (.r 0 false 0x44f4144d25d654e34c2ca2481871440c2040)) (.r 0 false 0x44f4144d259754e34c2ca2481871440c2040)) (.r 0 false 0x44f4144d255758e34c2ca2481871440c2040))) (.b (.b (.b (.b (.w 0x105041c50c) (.r 0 false 0x40f4544d25d654e34c2ca2481871440c2040)) (.r 0 false 0x40f4544d259754e34c2ca2481871440c2040)) (.r 0 false 0x40f4544d255758e34c2ca2481871440c2040)) 0x42830c))))))) (.w (.w (.r 1 false 0x165544d24503ce34c2ca2481c61440c2040)))) (.b (.w (.w (.r 1 false 0x165544d24113ce34c2ca2481c61440c2040))) 0x41c30c)) (.b (.b (.w (.w (.r 1 false 0x165544d23d140e34c2ca2481c61440c2040))) 0x41c30c) 0x41c30c)))))))) ⟨b58, b59, trivial⟩ (by decide +kernel)

def bS64 := mk 64 18 0x44b3892c93c62464052c51853843443042c32832422020c21c11810811401000c0040 0xa7f 0x2833a 0 0
def b64 : Dead 64 4 false bS64 :=
  dead_of_mk (R := [bS60]) (t := (.n 14 [8,15,17] [0xc72009100,0xc72019100,0xc7202d100] (.w (.w (.n 7 [8,15,17,18,19] [0xc3a009100,0xc3a019100] (.b (.b (.b (.w 0xca2225002) (.w 0xca2225002)) (.b (.w 0xca2225002) (.w 0x105841c500))) (.b (.b (.w 0xca2225002) (.w 0xc92025102)) (.b (.w 0xc9a025102) (.r 0 false 0x3d045348e34c2ca2481871440c2040))))))))) ⟨b60, trivial⟩ (by decide +kernel)

def bS65 := mk 64 20 0x4c72474464063c64852c51c53843443042c32832422020c21c11810811401000c0040 0xff 0xb833a 0 0
def b65 : Dead 64 4 false bS65 :=
  dead_of_mk (R := [bS62]) (t := (.n 9 [10,18,11,12,13,14] [0xc52009100,0xc9201d100] (.b (.b (.b (.b (.w 0xca2009100) (.w 0xca2009100)) (.b (.w 0xca2009100) 0x84880c502)) (.b (.b (.w 0xca2009100) 0x84880c502) 0x84880c502)) (.b (.b (.b (.w 0xca2009100) (.r 0 false 0x4d24503ce34c2ca2481c61440c2040)) (.r 0 false 0x4d24503cd38c2ca2481c61440c2040)) (.r 0 false 0x4d24503cc38d2ca2481c61440c2040))))) ⟨b62, trivial⟩ (by decide +kernel)

def bS66 := mk 64 17 0x3892c93c62464052c51853843443042c32832422020c21c11810811401000c0040 0x27f 0x833a 0 0
def b66 : Dead 64 4 false bS66 :=
  dead_of_mk (R := [bS64]) (t := (.n 11 [8,15] [0x42c304,0x42c30c] (.w (.r 0 false 0x4503ce34c2ca2481c61440c2040)))) ⟨b64, trivial⟩ (by decide +kernel)

def bS67 := mk 64 19 0x4464063c64852c51c53843443042c32832422020c21c11810811401000c0040 0x7f 0x3833a 0 0
def b67 : Dead 64 4 false bS67 :=
  dead_of_mk (R := [bS65]) (t := (.n 7 [15,16,17,8,9] [0x1438418200,0x1438418200,0x1438418200] (.b (.b (.w (.w 0x838808500)) (.w (.r 0 false 0x4d24503ce34c2ca2481c61440c2040))) (.b (.w (.r 0 false 0x4d24503ce34c2ca2091c61440c2040)) 0x41c304)))) ⟨b65, trivial⟩ (by decide +kernel)

def bS68 := mk 64 20 0x4464063c64c54853853843443042c32832422020c21c11810811401000c0040 0x7f 0x3833a 0 0
def b68 : Dead 64 4 false bS68 :=
  dead_of_mk (R := []) (t := (.n 14 [8,9,15,16,17] [] (.b (.b (.b (.b (.b (.w (.w 0x870408300)) (.w 0x870408300)) (.b (.w 0x870408300) 0x870408300)) (.b (.b (.w 0x870408300) 0x870408300) 0x870408300)) (.b (.b (.b (.w 0x870808500) 0x870808500) 0x870808500) 0x870808500)) (.b (.b (.b (.b (.w 0x870808500) 0x870808500) 0x870808500) 0x870808500) 0x1070418500)))) trivial (by decide +kernel)

def bS69 := mk 64 17 0x3c62464052c51853843443042c32832422020c21c11810811401000c0040 0x7f 0x833a 0 0
def b69 : Dead 64 4 false bS69 :=
  dead_of_mk (R := [bS66]) (t := (.n 9 [7,10,16,11,12,13,14] [0xc3a009100,0xc52009100,0xc82019100] (.b (.b (.b (.b (.w 0xc8a009100) (.w 0xc8a009100)) (.b (.w 0xc8a009100) 0x84880c502)) (.b (.b (.w 0xc8a009100) 0x84880c502) 0x84880c502)) (.b (.b (.b (.w 0xc8a009100) (.r 0 false 0x103ce34c2ca2481c61440c2040)) (.r 0 false 0x103cd38c2ca2481c61440c2040)) (.r 0 false 0x103cc38d2ca2481c61440c2040))))) ⟨b66, trivial⟩ (by decide +kernel)

def bS70 := mk 64 16 0x3c62461853843443042c32832422020c21c11810811401000c0040 0x5f 0x833a 0 0
def b70 : Dead 64 4 false bS70 :=
  dead_of_mk (R := [bS69]) (t := (.n 5 [7,12,13,14,10,11] [0x414302,0x1428410202,0x1428410202,0x1428410202] (.b (.b (.w (.w 0x82880c502)) (.w (.r 0 false 0x103ce34c2ca2481c61440c2040))) (.b (.w (.r 0 false 0x103ce34c28b2481c61440c2040)) 0x414306)))) ⟨b69, trivial⟩ (by decide +kernel)

def bS71 := mk 64 14 0x3472473042c41c42c32832422020c21c11810811401000c0040 0x9f 0x233a 0 0
def b71 : Dead 64 4 false bS71 :=
  dead_of_mk (R := [bS64]) (t := (.n 9 [6,10,11,12] [0x424302] (.b (.b (.b (.w (.w 0x84880c502)) (.w 0x84880c502)) (.b (.w (.n 11 [5,8,13] [0x42c300,0x42c304,0x42c30e] (.w (.n 5 [6,10,12,14] [] (.b (.b (.b (.b (.w (.w (.w 0xc72009100))) (.w (.w (.r 0 false 0x3cc34e4502ca2481871050c2040)))) (.b (.w (.w 0xc72009100)) 0x4448615008)) (.b (.b (.w (.w 0xc72009100)) 0x4448615006) (.b (.w 0xc72009100) 0x828a0c402))) (.b (.b (.b (.w (.w 0xc72009100)) 0x4c48615202) (.b (.w 0xc72009100) 0x82880c502)) (.b (.b (.w 0xc72009100) 0x828810502) 0xc72009100))))))) 0x424308)) (.b (.b (.w 0x848810502) (.n 10 [8,5,13] [0x428304] (.b (.b (.w (.w 0x850a08400)) (.w 0x850a08400)) (.b (.w 0x85081c500) (.n 5 [6,12] [] (.b (.b (.w (.w 0xc6201d100)) (.w 0x828a0c402)) (.b (.w 0xc6201d100) (.n 12 [8] [] (.b (.w 0x860808500) (.n 6 [8,13] [] (.b (.b (.w 0xc72225002) (.w 0x830808500)) (.b (.w 0x838818500) (.n 8 [11] [] (.b (.w 0xc5a609200) (.n 11 [13] [] (.b (.w 0x858818500) .e)))))))))))))))) 0x424306)))) ⟨b64, trivial⟩ (by decide +kernel)

def bS72 := mk 64 13 0x3042c41c42c32832422020c21c11810811401000c0040 0x1f 0x33a 0 0
def b72 : Dead 64 4 false bS72 :=
  dead_of_mk (R := [bS71]) (t := (.n 7 [5,8,9] [0x41c300] (.b (.b (.w (.w 0x838808500)) (.w (.r 0 false 0x34c2ca2481c61440c2040))) (.b (.w (.r 0 false 0x34c2ca2091c61440c2040)) 0x41c304)))) ⟨b71, trivial⟩ (by decide +kernel)

def bS73 := mk 64 4 0xc20810c0040 0 0xa 0 0
set_option maxHeartbeats 4000000 in
def b73 : Dead 64 4 false bS73 :=
  dead_of_mk (R := [bS63, bS68, bS67, bS70, bS72]) (t := (.n 0 [] [] (.w (.w (.n 1 [] [] (.w (.w (.n 2 [4,5] [0x408300,0x408300] (.w (.w (.n 3 [6,7] [0x40c302,0x40c302] (.w (.w (.n 4 [6,7,10,11] [] (.b (.b (.b (.b (.w (.w (.w (.n 6 [5,8,9] [] (.b (.b (.b (.w (.w (.w (.n 5 [7,10,11,12,13,14] [] (.b (.b (.b (.b (.b (.b (.w (.w (.w (.n 8 [7,10,11,12,13,14,18,19,20] [0xc3a009100,0xc52009100,0xc5a009100] (.b (.b (.b (.b (.b (.b (.w 0xcaa009100) (.w 0xcaa009100)) (.b (.w 0xcaa009100) (.w 0xcaa009100))) (.b (.b (.w 0xcaa009100) (.w 0xcaa009100)) (.b (.w 0xcaa009100) 0x42030a))) (.b (.b (.b (.w 0xcaa009100) (.w 0xcaa009100)) (.b (.w 0xcaa009100) (.r 0 false 0x144d24503ce34c2ca2481c61440c2040))) (.b (.b (.w 0xcaa009100) (.r 0 false 0x144934503ce34c2ca2481c61440c2040)) (.r 0 false 0x134944503ce34c2ca2481c61440c2040)))) (.b (.b (.b (.b (.w 0xcaa009100) (.w 0xcaa009100)) (.b (.w 0xcaa009100) (.r 0 false 0x144d24503cd38c2ca2481c61440c2040))) (.b (.b (.w 0xcaa009100) (.r 0 false 0x144934503cd38c2ca2481c61440c2040)) (.r 0 false 0x134944503cd38c2ca2481c61440c2040))) (.b (.b (.b (.w 0xcaa009100) (.r 0 false 0xe34c4503d44d22ca2481c61050c2040)) (.r 0 false 0xe34c4503d35122ca2481c61050c2040)) (.r 0 false 0xe34c4503d25132ca2481c61050c2040)))) (.b (.b (.b (.b (.b (.w 0xcaa009100) (.w 0xcaa009100)) (.b (.w 0xcaa009100) (.r 0 false 0x144d24503cc38d2ca2481c61440c2040))) (.b (.b (.w 0xcaa009100) (.r 0 false 0x144934503cc38d2ca2481c61440c2040)) (.r 0 false 0x134944503cc38d2ca2481c61440c2040))) (.b (.b (.b (.w 0xcaa009100) (.r 0 false 0xe30d4503d44d22ca2481c61050c2040)) (.r 0 false 0xe30d4503d35122ca2481c61050c2040)) (.r 0 false 0xe30d4503d25132ca2481c61050c2040))) (.b (.b (.b (.b (.w 0xcaa009100) (.r 0 false 0xd30e4503d44d22ca2481c61050c2040)) (.r 0 false 0xd30e4503d35122ca2481c61050c2040)) (.r 0 false 0xd30e4503d25132ca2481c61050c2040)) 0x420308))))))) (.w (.w (.r 1 false 0x4d24503ce34c2ca2481c61440c2040)))) (.b (.w (.w (.r 1 false 0x4d24503cd38c2ca2481c61440c2040))) 0x414308)) (.b (.b (.w (.w (.r 1 false 0x4d24503cc38d2ca2481c61440c2040))) 0x414308) 0x414308)) (.b (.b (.b (.w (.w 0x828a0c402)) 0x1428410206) 0x1428410206) 0x1428410206)) (.b (.b (.b (.b (.w (.w 0x828a0c402)) 0x1428410206) 0x1428410206) 0x1428410206) 0x414306)) (.b (.b (.b (.b (.b (.w (.w 0x82880c502)) 0x1428410202) 0x1428410202) 0x1428410202) (.b (.b (.b (.w (.r 2 false 0x124503ce34c2ca2481c61440c2040)) 0x1028610302) 0x1028610302) 0x1028610302)) (.b (.b (.b (.b (.w (.r 2 false 0x124503ce34c28b2481c61440c2040)) 0x1028610302) 0x1028610302) 0x1028610302) 0x414306))))))) (.w (.w 0x830a08400))) (.b (.w (.w 0x830a08400)) 0x418304)) (.b (.b (.w (.w 0x830808500)) (.w (.r 3 false 0x3ce34c2ca2481c61440c2040))) (.b (.w (.r 3 false 0x3ce34c2ca2091c61440c2040)) 0x418304))))))) (.w (.w 0x820a0c402))) (.b (.w (.w 0x820a0c402)) 0x410306)) (.b (.b (.w (.w 0x82080c502)) (.w (.r 4 false 0xc2ca2481c61440c2040))) (.b (.w (.r 4 false 0xc28b2481c61440c2040)) 0x410306))) (.b (.b (.b (.w (.w 0x82080c502)) (.w (.r 4 false 0xc2ca2481871440c2040))) (.b (.w (.r 4 false 0xc28b2481871440c2040)) 0x410306)) 0x410302)))))))))))))))) ⟨b63, b68, b67, b70, b72, trivial⟩ (by decide +kernel)

end Med

namespace Med
def cS0 := mk 128 73 0x241f8e7d71f8c7a29e887a19d847609d7471c9c7071b9b6c6da9b686999a646989960657998051f947c51e93784dd935c3968e583958d543548d503138c4c3128b482d18b442908a4028e0936245093420c881220c072e1c4072c18a860e18a05261430524108840a108031e0c2031c08682060860116041013e00f003a00080 0xfe187fff 0x1ffe001ffe66662aa 0x12121212121212121717171717171b1b1b1b1b1b1a1a1a1a1a1a1414141414141313131313131d1d1d1313131c1c1b1b1a1a1919181817171616151514141e1d1c1b1a191817161514 0x16161616161616161b1b1b1b1b1b1f1f1f1f1f1f1e1e1e1e1e1e1818181818181717171717171f1f1f1515151e1e1d1d1c1c1b1b1a1a19191818171716161e1d1c1b1a191817161514
set_option maxHeartbeats 4000000 in
def c0 : Dead 128 4 true cS0 :=
  dead_of_mk (R := []) (t := (.n 15 [21,22,35,36,37,38,39,40,59,60,61,62,63,64] [] (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x99221f10f08745124073c2a40cf02) (.w 0x99221f10f08745124073c2a40cf02)) (.b (.w 0x99221f10f08745124073c2a40cf02) 0x141f)) (.b (.b (.w 0x99221f10f08745124073c2a40cf02) 0x141f) 0x141f)) (.b (.b (.b (.w 0x99221f10f08745124073c2a40cf02) (.w 0x8285133c78a3051628a2041e18a04)) (.b (.w 0x8285133c78a3051628a2041e18a04) 0x141f)) (.b (.b (.w 0x8285133c78a3051628a2041e18a04) 0x141f) 0x141f))) (.b (.b (.b (.b (.w 0x99221f10f08745124073c2a40cf02) (.w 0x8285133c78a3051628a2041e18a04)) (.b (.w 0x8285133c78a3051628a2041e18a04) 0x141f)) (.b (.b (.w 0x8285133c78a3051628a2041e18a04) 0x141f) 0x141f)) 0x131f)) (.b (.b (.b (.b (.b (.w 0x99221f10f08745124073c2a40cf02) (.w 0x8285133c78a3051628a2041e18a04)) (.b (.w 0x8285133c78a3051628a2041e18a04) 0x141f)) (.b (.b (.w 0x8285133c78a3051628a2041e18a04) 0x141f) 0x141f)) 0x131f) 0x131f)) (.b (.b (.b (.b (.b (.b (.w 0x99221f10f08745124073c2a40cf02) (.w 0x828293347903051628a1841618808)) (.b (.w 0x828293347903051628a1841618808) 0x141f)) (.b (.b (.w 0x828293347903051628a1841618808) 0x141f) 0x141f)) (.b (.b (.b (.w 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500)) (.b (.b (.b (.b (.w 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x131f)) (.b (.b (.b (.b (.b (.w 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x131f) 0x131f))) (.b (.b (.b (.b (.b (.b (.b (.w 0x99221f10f08745124073c2a40cf02) (.w 0x828293347903051628a1841618808)) (.b (.w 0x828293347903051628a1841618808) 0x141f)) (.b (.b (.w 0x828293347903051628a1841618808) 0x141f) 0x141f)) (.b (.b (.b (.w 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500)) (.b (.b (.b (.b (.w 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x131f)) (.b (.b (.b (.b (.b (.w 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x131f) 0x131f)) 0xf19)) (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x99221f10f08745124073c2a40cf02) (.w 0x828293347903051628a1841618808)) (.b (.w 0x828293347903051628a1841618808) 0x141f)) (.b (.b (.w 0x828293347903051628a1841618808) 0x141f) 0x141f)) (.b (.b (.b (.w 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500)) (.b (.b (.b (.b (.w 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x131f)) (.b (.b (.b (.b (.b (.w 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x131f) 0x131f)) 0xf19) 0xf19)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x99221f10f08745124073c2a40cf02) (.w 0x8282933478a3081628a1841618808)) (.b (.w 0x8282933478a3081628a1841618808) 0x141f)) (.b (.b (.w 0x8282933478a3081628a1841618808) 0x141f) 0x141f)) (.b (.b (.b (.w 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500)) (.b (.b (.b (.b (.w 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x131f)) (.b (.b (.b (.b (.b (.w 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x131f) 0x131f)) (.b (.b (.b (.b (.b (.b (.w 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904)) (.b (.b (.b (.b (.b (.b (.b (.w 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904) 0xf19)) (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904) 0xf19) 0xf19))) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x99221f10f08745124073c2a40cf02) (.w 0x8282933478a3081628a1841618808)) (.b (.w 0x8282933478a3081628a1841618808) 0x141f)) (.b (.b (.w 0x8282933478a3081628a1841618808) 0x141f) 0x141f)) (.b (.b (.b (.w 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500)) (.b (.b (.b (.b (.w 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x131f)) (.b (.b (.b (.b (.b (.w 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x131f) 0x131f)) (.b (.b (.b (.b (.b (.b (.w 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904)) (.b (.b (.b (.b (.b (.b (.b (.w 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904) 0xf19)) (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904) 0xf19) 0xf19)) 0xf17)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x99221f10f08745124073c2a40cf02) (.w 0x8282933478a3081628a1841618808)) (.b (.w 0x8282933478a3081628a1841618808) 0x141f)) (.b (.b (.w 0x8282933478a3081628a1841618808) 0x141f) 0x141f)) (.b (.b (.b (.w 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500)) (.b (.b (.b (.b (.w 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x131f)) (.b (.b (.b (.b (.b (.w 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x131f) 0x131f)) (.b (.b (.b (.b (.b (.b (.w 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904)) (.b (.b (.b (.b (.b (.b (.b (.w 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904) 0xf19)) (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904) 0xf19) 0xf19)) 0xf17) 0xf17)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x99221f10f08745124073c2a40cf02) (.w 0x81e20c1058a288107862821e08400)) (.b (.w 0x81e20c1058a288107862821e08400) 0x141f)) (.b (.b (.w 0x81e20c1058a288107862821e08400) 0x141f) 0x141f)) (.b (.b (.b (.w 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400)) (.b (.b (.b (.b (.w 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400) 0x131f)) (.b (.b (.b (.b (.b (.w 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400) 0x131f) 0x131f)) (.b (.b (.b (.b (.b (.b (.w 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400)) (.b (.b (.b (.b (.b (.b (.b (.w 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0xf19)) (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0xf19) 0xf19)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x2132878e3051628a1841618600) 0x2132878e3051628a1841618600) 0x2132878e3051628a1841618600)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x2132878e3051628a1841618600) 0x2132878e3051628a1841618600) 0x2132878e3051628a1841618600) 0xf17)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x2132878e3051628a1841618600) 0x2132878e3051628a1841618600) 0x2132878e3051628a1841618600) 0xf17) 0xf17))) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x99221f10f08745124073c2a40cf02) (.w 0x81e20c1058a288107862821e08400)) (.b (.w 0x81e20c1058a288107862821e08400) 0x141f)) (.b (.b (.w 0x81e20c1058a288107862821e08400) 0x141f) 0x141f)) (.b (.b (.b (.w 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400)) (.b (.b (.b (.b (.w 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400) 0x131f)) (.b (.b (.b (.b (.b (.w 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400) 0x131f) 0x131f)) (.b (.b (.b (.b (.b (.b (.w 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400)) (.b (.b (.b (.b (.b (.b (.b (.w 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0xf19)) (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0xf19) 0xf19)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x2132878e3051628a1841618600) 0x2132878e3051628a1841618600) 0x2132878e3051628a1841618600)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x2132878e3051628a1841618600) 0x2132878e3051628a1841618600) 0x2132878e3051628a1841618600) 0xf17)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x2132878e3051628a1841618600) 0x2132878e3051628a1841618600) 0x2132878e3051628a1841618600) 0xf17) 0xf17)) 0xf0d)))) trivial (by decide +kernel)

def cS1 := mk 128 74 0x249f907e39f8c7a29e887a19d847609d7471c9c7071b9b6c6da9b686999a646989960657998051f947c51e93784dd935c3968e583958d543548d503138c4c3128b482d18b442908a4028e0936245093420c881220c072e1c4072c18a860e18a05261430524108840a108031e0c2031c08682060860116041013e00f003a00080 0xfe187fff 0x1ffe001ffe66662aa 0x1212121212121212121717171717171b1b1b1b1b1b1a1a1a1a1a1a1414141414141313131313131d1d1d1313131c1c1b1b1a1a1919181817171616151514141e1d1c1b1a191817161514 0x1616161616161616161b1b1b1b1b1b1f1f1f1f1f1f1e1e1e1e1e1e1818181818181717171717171f1f1f1515151e1e1d1d1c1c1b1b1a1a19191818171716161e1d1c1b1a191817161514
set_option maxHeartbeats 4000000 in
def c1 : Dead 128 4 true cS1 :=
  dead_of_mk (R := []) (t := (.n 15 [21,22,35,36,37,38,39,40,59,60,61,62,63,64] [] (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x99421f10f08745124073c2a40cf02) (.w 0x99421f10f08745124073c2a40cf02)) (.b (.w 0x99421f10f08745124073c2a40cf02) 0x141f)) (.b (.b (.w 0x99421f10f08745124073c2a40cf02) 0x141f) 0x141f)) (.b (.b (.b (.w 0x99421f10f08745124073c2a40cf02) (.w 0x8285133c78a3051628a2041e18a04)) (.b (.w 0x8285133c78a3051628a2041e18a04) 0x141f)) (.b (.b (.w 0x8285133c78a3051628a2041e18a04) 0x141f) 0x141f))) (.b (.b (.b (.b (.w 0x99421f10f08745124073c2a40cf02) (.w 0x8285133c78a3051628a2041e18a04)) (.b (.w 0x8285133c78a3051628a2041e18a04) 0x141f)) (.b (.b (.w 0x8285133c78a3051628a2041e18a04) 0x141f) 0x141f)) 0x131f)) (.b (.b (.b (.b (.b (.w 0x99421f10f08745124073c2a40cf02) (.w 0x8285133c78a3051628a2041e18a04)) (.b (.w 0x8285133c78a3051628a2041e18a04) 0x141f)) (.b (.b (.w 0x8285133c78a3051628a2041e18a04) 0x141f) 0x141f)) 0x131f) 0x131f)) (.b (.b (.b (.b (.b (.b (.w 0x99421f10f08745124073c2a40cf02) (.w 0x828293347903051628a1841618808)) (.b (.w 0x828293347903051628a1841618808) 0x141f)) (.b (.b (.w 0x828293347903051628a1841618808) 0x141f) 0x141f)) (.b (.b (.b (.w 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500)) (.b (.b (.b (.b (.w 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x131f)) (.b (.b (.b (.b (.b (.w 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x131f) 0x131f))) (.b (.b (.b (.b (.b (.b (.b (.w 0x99421f10f08745124073c2a40cf02) (.w 0x828293347903051628a1841618808)) (.b (.w 0x828293347903051628a1841618808) 0x141f)) (.b (.b (.w 0x828293347903051628a1841618808) 0x141f) 0x141f)) (.b (.b (.b (.w 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500)) (.b (.b (.b (.b (.w 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x131f)) (.b (.b (.b (.b (.b (.w 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x131f) 0x131f)) 0xf19)) (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x99421f10f08745124073c2a40cf02) (.w 0x828293347903051628a1841618808)) (.b (.w 0x828293347903051628a1841618808) 0x141f)) (.b (.b (.w 0x828293347903051628a1841618808) 0x141f) 0x141f)) (.b (.b (.b (.w 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500)) (.b (.b (.b (.b (.w 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x131f)) (.b (.b (.b (.b (.b (.w 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x131f) 0x131f)) 0xf19) 0xf19)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x99421f10f08745124073c2a40cf02) (.w 0x8282933478a3081628a1841618808)) (.b (.w 0x8282933478a3081628a1841618808) 0x141f)) (.b (.b (.w 0x8282933478a3081628a1841618808) 0x141f) 0x141f)) (.b (.b (.b (.w 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500)) (.b (.b (.b (.b (.w 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x131f)) (.b (.b (.b (.b (.b (.w 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x131f) 0x131f)) (.b (.b (.b (.b (.b (.b (.w 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904)) (.b (.b (.b (.b (.b (.b (.b (.w 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904) 0xf19)) (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904) 0xf19) 0xf19))) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x99421f10f08745124073c2a40cf02) (.w 0x8282933478a3081628a1841618808)) (.b (.w 0x8282933478a3081628a1841618808) 0x141f)) (.b (.b (.w 0x8282933478a3081628a1841618808) 0x141f) 0x141f)) (.b (.b (.b (.w 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500)) (.b (.b (.b (.b (.w 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x131f)) (.b (.b (.b (.b (.b (.w 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x131f) 0x131f)) (.b (.b (.b (.b (.b (.b (.w 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904)) (.b (.b (.b (.b (.b (.b (.b (.w 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904) 0xf19)) (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904) 0xf19) 0xf19)) 0xf17)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x99421f10f08745124073c2a40cf02) (.w 0x8282933478a3081628a1841618808)) (.b (.w 0x8282933478a3081628a1841618808) 0x141f)) (.b (.b (.w 0x8282933478a3081628a1841618808) 0x141f) 0x141f)) (.b (.b (.b (.w 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500)) (.b (.b (.b (.b (.w 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x131f)) (.b (.b (.b (.b (.b (.w 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x131f) 0x131f)) (.b (.b (.b (.b (.b (.b (.w 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904)) (.b (.b (.b (.b (.b (.b (.b (.w 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904) 0xf19)) (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904) 0xf19) 0xf19)) 0xf17) 0xf17)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x99421f10f08745124073c2a40cf02) (.w 0x81e20c1058a288107862821e08400)) (.b (.w 0x81e20c1058a288107862821e08400) 0x141f)) (.b (.b (.w 0x81e20c1058a288107862821e08400) 0x141f) 0x141f)) (.b (.b (.b (.w 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400)) (.b (.b (.b (.b (.w 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400) 0x131f)) (.b (.b (.b (.b (.b (.w 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400) 0x131f) 0x131f)) (.b (.b (.b (.b (.b (.b (.w 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400)) (.b (.b (.b (.b (.b (.b (.b (.w 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0xf19)) (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0xf19) 0xf19)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x2132878e3051628a1841618600) 0x2132878e3051628a1841618600) 0x2132878e3051628a1841618600)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x2132878e3051628a1841618600) 0x2132878e3051628a1841618600) 0x2132878e3051628a1841618600) 0xf17)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x2132878e3051628a1841618600) 0x2132878e3051628a1841618600) 0x2132878e3051628a1841618600) 0xf17) 0xf17))) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x99421f10f08745124073c2a40cf02) (.w 0x81e20c1058a288107862821e08400)) (.b (.w 0x81e20c1058a288107862821e08400) 0x141f)) (.b (.b (.w 0x81e20c1058a288107862821e08400) 0x141f) 0x141f)) (.b (.b (.b (.w 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400)) (.b (.b (.b (.b (.w 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400) 0x131f)) (.b (.b (.b (.b (.b (.w 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400) 0x131f) 0x131f)) (.b (.b (.b (.b (.b (.b (.w 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400)) (.b (.b (.b (.b (.b (.b (.b (.w 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0xf19)) (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0xf19) 0xf19)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x2132878e3051628a1841618600) 0x2132878e3051628a1841618600) 0x2132878e3051628a1841618600)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x2132878e3051628a1841618600) 0x2132878e3051628a1841618600) 0x2132878e3051628a1841618600) 0xf17)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x2132878e3051628a1841618600) 0x2132878e3051628a1841618600) 0x2132878e3051628a1841618600) 0xf17) 0xf17)) 0xf0d)))) trivial (by decide +kernel)

def cS2 := mk 128 72 0x239f8c7d59f8a7a21e5c7a19d847609d7471c9c7071b9b6c6da9b686999a646989960657998051f947c51e93784dd935c3968e583958d543548d503138c4c3128b482d18b442908a4028e0936245093420c881220c072e1c4072c18a860e18a05261430524108840a108031e0c2031c08682060860116041013e00f003a00080 0xfe187fff 0x1ffe001ffe66662aa 0x121212121212121717171717171b1b1b1b1b1b1a1a1a1a1a1a1414141414141313131313131d1d1d1313131c1c1b1b1a1a1919181817171616151514141e1d1c1b1a191817161514 0x161616161616161b1b1b1b1b1b1f1f1f1f1f1f1e1e1e1e1e1e1818181818181717171717171f1f1f1515151e1e1d1d1c1c1b1b1a1a19191818171716161e1d1c1b1a191817161514
set_option maxHeartbeats 4000000 in
def c2 : Dead 128 4 true cS2 :=
  dead_of_mk (R := []) (t := (.n 15 [21,22,35,36,37,38,39,40,59,60,61,62,63,64] [] (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x99021f10f08745124073c2a40cf02) (.w 0x99021f10f08745124073c2a40cf02)) (.b (.w 0x99021f10f08745124073c2a40cf02) 0x141f)) (.b (.b (.w 0x99021f10f08745124073c2a40cf02) 0x141f) 0x141f)) (.b (.b (.b (.w 0x99021f10f08745124073c2a40cf02) (.w 0x8285133c78a3051628a2041e18a04)) (.b (.w 0x8285133c78a3051628a2041e18a04) 0x141f)) (.b (.b (.w 0x8285133c78a3051628a2041e18a04) 0x141f) 0x141f))) (.b (.b (.b (.b (.w 0x99021f10f08745124073c2a40cf02) (.w 0x8285133c78a3051628a2041e18a04)) (.b (.w 0x8285133c78a3051628a2041e18a04) 0x141f)) (.b (.b (.w 0x8285133c78a3051628a2041e18a04) 0x141f) 0x141f)) 0x131f)) (.b (.b (.b (.b (.b (.w 0x99021f10f08745124073c2a40cf02) (.w 0x8285133c78a3051628a2041e18a04)) (.b (.w 0x8285133c78a3051628a2041e18a04) 0x141f)) (.b (.b (.w 0x8285133c78a3051628a2041e18a04) 0x141f) 0x141f)) 0x131f) 0x131f)) (.b (.b (.b (.b (.b (.b (.w 0x99021f10f08745124073c2a40cf02) (.w 0x828293347903051628a1841618808)) (.b (.w 0x828293347903051628a1841618808) 0x141f)) (.b (.b (.w 0x828293347903051628a1841618808) 0x141f) 0x141f)) (.b (.b (.b (.w 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500)) (.b (.b (.b (.b (.w 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x131f)) (.b (.b (.b (.b (.b (.w 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x131f) 0x131f))) (.b (.b (.b (.b (.b (.b (.b (.w 0x99021f10f08745124073c2a40cf02) (.w 0x828293347903051628a1841618808)) (.b (.w 0x828293347903051628a1841618808) 0x141f)) (.b (.b (.w 0x828293347903051628a1841618808) 0x141f) 0x141f)) (.b (.b (.b (.w 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500)) (.b (.b (.b (.b (.w 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x131f)) (.b (.b (.b (.b (.b (.w 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x131f) 0x131f)) 0xf19)) (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x99021f10f08745124073c2a40cf02) (.w 0x828293347903051628a1841618808)) (.b (.w 0x828293347903051628a1841618808) 0x141f)) (.b (.b (.w 0x828293347903051628a1841618808) 0x141f) 0x141f)) (.b (.b (.b (.w 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500)) (.b (.b (.b (.b (.w 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x131f)) (.b (.b (.b (.b (.b (.w 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x82678f2860a2c5144083c31410500) 0x131f) 0x131f)) 0xf19) 0xf19)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x99021f10f08745124073c2a40cf02) (.w 0x8282933478a3081628a1841618808)) (.b (.w 0x8282933478a3081628a1841618808) 0x141f)) (.b (.b (.w 0x8282933478a3081628a1841618808) 0x141f) 0x141f)) (.b (.b (.b (.w 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500)) (.b (.b (.b (.b (.w 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x131f)) (.b (.b (.b (.b (.b (.w 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x131f) 0x131f)) (.b (.b (.b (.b (.b (.b (.w 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904)) (.b (.b (.b (.b (.b (.b (.b (.w 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904) 0xf19)) (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904) 0xf19) 0xf19))) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x99021f10f08745124073c2a40cf02) (.w 0x8282933478a3081628a1841618808)) (.b (.w 0x8282933478a3081628a1841618808) 0x141f)) (.b (.b (.w 0x8282933478a3081628a1841618808) 0x141f) 0x141f)) (.b (.b (.b (.w 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500)) (.b (.b (.b (.b (.w 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x131f)) (.b (.b (.b (.b (.b (.w 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x131f) 0x131f)) (.b (.b (.b (.b (.b (.b (.w 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904)) (.b (.b (.b (.b (.b (.b (.b (.w 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904) 0xf19)) (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904) 0xf19) 0xf19)) 0xf17)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x99021f10f08745124073c2a40cf02) (.w 0x8282933478a3081628a1841618808)) (.b (.w 0x8282933478a3081628a1841618808) 0x141f)) (.b (.b (.w 0x8282933478a3081628a1841618808) 0x141f) 0x141f)) (.b (.b (.b (.w 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500)) (.b (.b (.b (.b (.w 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x131f)) (.b (.b (.b (.b (.b (.w 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x82678f146142c5144083c31410500) 0x131f) 0x131f)) (.b (.b (.b (.b (.b (.b (.w 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904)) (.b (.b (.b (.b (.b (.b (.b (.w 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904) 0xf19)) (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x44cc1e48c24588289106064421008400) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904) 0x22658f1860c2c5144083431c10904) 0xf19) 0xf19)) 0xf17) 0xf17)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x99021f10f08745124073c2a40cf02) (.w 0x81e20c1058a288107862821e08400)) (.b (.w 0x81e20c1058a288107862821e08400) 0x141f)) (.b (.b (.w 0x81e20c1058a288107862821e08400) 0x141f) 0x141f)) (.b (.b (.b (.w 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400)) (.b (.b (.b (.b (.w 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400) 0x131f)) (.b (.b (.b (.b (.b (.w 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400) 0x131f) 0x131f)) (.b (.b (.b (.b (.b (.b (.w 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400)) (.b (.b (.b (.b (.b (.b (.b (.w 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0xf19)) (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0xf19) 0xf19)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x2132878e3051628a1841618600) 0x2132878e3051628a1841618600) 0x2132878e3051628a1841618600)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x2132878e3051628a1841618600) 0x2132878e3051628a1841618600) 0x2132878e3051628a1841618600) 0xf17)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x2132878e3051628a1841618600) 0x2132878e3051628a1841618600) 0x2132878e3051628a1841618600) 0xf17) 0xf17))) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x99021f10f08745124073c2a40cf02) (.w 0x81e20c1058a288107862821e08400)) (.b (.w 0x81e20c1058a288107862821e08400) 0x141f)) (.b (.b (.w 0x81e20c1058a288107862821e08400) 0x141f) 0x141f)) (.b (.b (.b (.w 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400)) (.b (.b (.b (.b (.w 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400) 0x131f)) (.b (.b (.b (.b (.b (.w 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400) 0x81e20c1058a288107862821e08400) 0x131f) 0x131f)) (.b (.b (.b (.b (.b (.b (.w 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400)) (.b (.b (.b (.b (.b (.b (.b (.w 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0xf19)) (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0x81e28c1058a286105861821608400) 0xf19) 0xf19)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x2132878e3051628a1841618600) 0x2132878e3051628a1841618600) 0x2132878e3051628a1841618600)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x2132878e3051628a1841618600) 0x2132878e3051628a1841618600) 0x2132878e3051628a1841618600) 0xf17)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x81e20c1458a286105861821608400) 0x2132878e3051628a1841618600) 0x2132878e3051628a1841618600) 0x2132878e3051628a1841618600) 0xf17) 0xf17)) 0xf0d)))) trivial (by decide +kernel)

def cS3 := mk 128 69 0x887a19e567a11d827571d7471c9c7071b9b6c6da9b686999a646989960657998051f947c51e93784dd935c3968e583958d543548d503138c4c3128b482d18b442908a4028e0936245093420c881220c072e1c4072c18a860e18a05261430524108840a108031e0c2031c08682060860116041013e00f003a00080 0x7e187fff 0x1ffe001ffe66662aa 0x121212121717171717171b1b1b1b1b1b1a1a1a1a1a1a1414141414141313131313131d1d1d1313131c1c1b1b1a1a1919181817171616151514141e1d1c1b1a191817161514 0x161616161b1b1b1b1b1b1f1f1f1f1f1f1e1e1e1e1e1e1818181818181717171717171f1f1f1515151e1e1d1d1c1c1b1b1a1a19191818171716161e1d1c1b1a191817161514
set_option maxHeartbeats 4000000 in
def c3 : Dead 128 4 true cS3 :=
  dead_of_mk (R := [cS2]) (t := (.n 31 [15,16,41,42,44,45] [] (.b (.b (.b (.b (.b (.b (.w (.w (.w (.r 0 false 0x890e1418f1a2c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03c74f9c3668c982e58a9426488901e3868c16284880e182840608080)))) (.w (.w 0x23e29e10e8a3841a))) (.b (.w (.w 0x23e29e10e8a3841a)) 0x2d59)) (.b (.b (.w (.w 0x23e21e14e883851a)) (.w 0x107c63a29a14c963851a5073c2a40cb02)) (.b (.w 0x107c63a29a14c963851a5073c2a40cb02) 0x2d59))) (.b (.b (.b (.w (.w 0x23e21e14e883851a)) (.w 0x107c63a29a14c963851a5073c2a40cb02)) (.b (.w 0x107c63a29a14c963851a5073c2a40cb02) 0x2d59)) 0x2a53)) (.b (.b (.b (.b (.w (.w 0x43e29d1870814706)) (.w 0x23e29e10e8a3841a)) (.b (.w 0x23e29e10e8a3841a) 0x2d59)) (.b (.b (.w 0x23e21e14e883851a) 0x107cf3a21a10c943851a687402aa0ca02) 0x107cf3a21a10c943851a687402aa0ca02)) (.b (.b (.b (.w 0x23e21e14e883851a) 0x107cf3a21a10c943851a687402aa0ca02) 0x107cf3a21a10c943851a687402aa0ca02) 0x2a53))) (.b (.b (.b (.b (.b (.w (.w 0x43e29d1870814706)) (.w 0x23e29e10e8a3841a)) (.b (.w 0x23e29e10e8a3841a) 0x2d59)) (.b (.b (.w 0x23e21e14e883851a) 0x107cf3a21a10c943851a687402aa0ca02) 0x107cf3a21a10c943851a687402aa0ca02)) (.b (.b (.b (.w 0x23e21e14e883851a) 0x107cf3a21a10c943851a687402aa0ca02) 0x107cf3a21a10c943851a687402aa0ca02) 0x2a53)) 0x101f)))) ⟨c2, trivial⟩ (by decide +kernel)

def cS4 := mk 128 70 0x8a7a21e5c7a19d847609d7471c9c7071b9b6c6da9b686999a646989960657998051f947c51e93784dd935c3968e583958d543548d503138c4c3128b482d18b442908a4028e0936245093420c881220c072e1c4072c18a860e18a05261430524108840a108031e0c2031c08682060860116041013e00f003a00080 0x7e187fff 0x1ffe001ffe66662aa 0x12121212121717171717171b1b1b1b1b1b1a1a1a1a1a1a1414141414141313131313131d1d1d1313131c1c1b1b1a1a1919181817171616151514141e1d1c1b1a191817161514 0x16161616161b1b1b1b1b1b1f1f1f1f1f1f1e1e1e1e1e1e1818181818181717171717171f1f1f1515151e1e1d1d1c1c1b1b1a1a19191818171716161e1d1c1b1a191817161514
set_option maxHeartbeats 4000000 in
def c4 : Dead 128 4 true cS4 :=
  dead_of_mk (R := [cS0, cS2]) (t := (.n 31 [15,16,41,42,43,44,45] [] (.b (.b (.b (.b (.b (.b (.b (.w (.w (.w (.r 0 false 0x4589223c6870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03c7ce9c3668c982e58a9426488901e3868c16284880e182840608080)))) (.w (.w 0x107ca3c29d14d0a64f1c607442a80cb02))) (.b (.w (.w 0x107ca3c29d14d0a64f1c607442a80cb02)) 0x2d59)) (.b (.b (.w (.w (.r 1 false 0x8f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080))) (.w 0x187c43c49d14d0a64f1c48d2839e15206)) (.b (.w 0x187c43c49d14d0a64f1c48d2839e15206) 0x2d59))) (.b (.b (.b (.w (.w (.r 1 false 0x8f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac54ad4a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080))) (.w 0x187c43c49d14d0a64f1c48d2839e15206)) (.b (.w 0x187c43c49d14d0a64f1c48d2839e15206) 0x2d59)) 0x2b55)) (.b (.b (.b (.b (.w (.w (.r 1 false 0x8f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac52ad5284e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080))) (.w 0x187c43c49d14d0a64f1c48d2839e15206)) (.b (.w 0x187c43c49d14d0a64f1c48d2839e15206) 0x2d59)) 0x2b53) 0x2a53)) (.b (.b (.b (.b (.b (.w (.w 0x43e29e1870814706)) (.w 0xc3e29e14e886843240d2c39815106)) (.b (.w 0xc3e29e14e886843240d2c39815106) 0x2d59)) (.b (.b (.w 0x43e39e1870a34506) 0x107cb3c29d10d086461c587382a60ca02) 0x107cb3c29d10d086461c587382a60ca02)) (.b (.b (.b (.w 0x43e39e1870a34506) 0x107cb3c29d10d086461c587382a60ca02) 0x107cb3c29d10d086461c587382a60ca02) 0x2b55)) (.b (.b (.b (.b (.w 0x43e39e1870a34506) 0x107cb3c29d10d086461c587382a60ca02) 0x107cb3c29d10d086461c587382a60ca02) 0x2b53) 0x2a53))) (.b (.b (.b (.b (.b (.b (.w (.w 0x43e29e1870814706)) (.w 0xc3e29e14e886843240d2c39815106)) (.b (.w 0xc3e29e14e886843240d2c39815106) 0x2d59)) (.b (.b (.w 0x43e39e1870a34506) 0x107cb3c29d10d086461c587382a60ca02) 0x107cb3c29d10d086461c587382a60ca02)) (.b (.b (.b (.w 0x43e39e1870a34506) 0x107cb3c29d10d086461c587382a60ca02) 0x107cb3c29d10d086461c587382a60ca02) 0x2b55)) (.b (.b (.b (.b (.w 0x43e39e1870a34506) 0x107cb3c29d10d086461c587382a60ca02) 0x107cb3c29d10d086461c587382a60ca02) 0x2b53) 0x2a53)) 0x101f)))) ⟨c0, c2, trivial⟩ (by decide +kernel)

def cS5 := mk 128 68 0x5c7959e867611d8275d1c7271c1c6e6db1b6a6da1a666991a62658195e660147e51f147a4de13764cf105c3968e583958d543548d503138c4c3128b482d18b442908a4028e0936245093420c881220c072e1c4072c18a860e18a05261430524108840a108031e0c2031c08682060860116041013e00f003a00080 0x7e187fff 0x1ffe001ffe66662aa 0x1212121717171717171b1b1b1b1b1b1a1a1a1a1a1a1414141414141313131313131d1d1d1313131c1c1b1b1a1a1919181817171616151514141e1d1c1b1a191817161514 0x1616161b1b1b1b1b1b1f1f1f1f1f1f1e1e1e1e1e1e1818181818181717171717171f1f1f1515151e1e1d1d1c1c1b1b1a1a19191818171716161e1d1c1b1a191817161514
set_option maxHeartbeats 4000000 in
def c5 : Dead 128 4 true cS5 :=
  dead_of_mk (R := []) (t := (.n 16 [21,22,35,36,37,38,39,40,59,60,61,62,63,64] [] (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w (.n 43 [17,18,21,22,35,36,37,38,39,40,59,60,61,62,63,64] [] (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w 0x8562941498a4041820b1431c10f04)) (.w 0x4563941480c10504)) (.b (.w 0x4563941480c10504) 0x2b29)) (.b (.b (.w 0x4563941480c10504) 0x2b29) 0x2b29)) (.b (.b (.b (.w 0x4563931480c10504) 0x4562941498e40608) 0x4562941498e40608) 0x4562941498e40608)) (.b (.b (.b (.b (.w 0x4563931480c10504) 0x4562941498e40608) 0x4562941498e40608) 0x4562941498e40608) 0x2b27)) (.b (.b (.b (.b (.b (.w 0x4563931480c10504) 0x4562941498e40608) 0x4562941498e40608) 0x4562941498e40608) 0x2b27) 0x2b27)) (.b (.b (.b (.b (.b (.b (.w 0x18ac53829b14a12408165083c32811104) 0x4563941480c10504) 0x4563941480c10504) 0x4563941480c10504) 0x4563931480c10504) 0x4563931480c10504) 0x4563931480c10504)) (.b (.b (.b (.b (.b (.b (.b (.w 0x18ac53829b14a12408165083c32811104) 0x4563941480c10504) 0x4563941480c10504) 0x4563941480c10504) 0x4563931480c10504) 0x4563931480c10504) 0x4563931480c10504) 0x2b19)) (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x18ac53829b14a12408165083c32811104) 0x4563941480c10504) 0x4563941480c10504) 0x4563941480c10504) 0x4563931480c10504) 0x4563931480c10504) 0x4563931480c10504) 0x2b19) 0x2b19)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x18ac53829b14a12408185083c32811104) 0x4563941480c10504) 0x4563941480c10504) 0x4563941480c10504) 0x4563931480c10504) 0x4563931480c10504) 0x4563931480c10504) 0x18ac53829b54812309165083c32010c00) 0x18ac53829b54812309165083c32010c00) 0x18ac53829b54812309165083c32010c00)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x18ac53829b14a12408185083c32811104) 0x4563941480c10504) 0x4563941480c10504) 0x4563941480c10504) 0x4563931480c10504) 0x4563931480c10504) 0x4563931480c10504) 0x18ac53829b54812309165083c32010c00) 0x18ac53829b54812309165083c32010c00) 0x18ac53829b54812309165083c32010c00) 0x2b17)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x18ac53829b14a12408185083c32811104) 0x4563941480c10504) 0x4563941480c10504) 0x4563941480c10504) 0x4563931480c10504) 0x4563931480c10504) 0x4563931480c10504) 0x18ac53829b54812309165083c32010c00) 0x18ac53829b54812309165083c32010c00) 0x18ac53829b54812309165083c32010c00) 0x2b17) 0x2b17)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x4562901040e18608) 0x4562901040e18608) 0x4562901040e18608) 0x4562901040e18608) 0x4562901040e18608) 0x4562901040e18608) 0x4562901040e18608) 0x4562901040e18608) 0x4562901040e18608) 0x4562901040e18608) 0x4562901040e18608) 0x4562901040e18608) 0x4562901040e18608)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x4562901040e18608) 0x4562901040e18608) 0x4562901040e18608) 0x4562901040e18608) 0x4562901040e18608) 0x4562901040e18608) 0x4562901040e18608) 0x4562901040e18608) 0x4562901040e18608) 0x4562901040e18608) 0x4562901040e18608) 0x4562901040e18608) 0x4562901040e18608) 0x2b0d)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x856214109944041820b1031e10f00) 0x8562941098c4041820b1031610b00) 0x8562941098c4041820b1031610b00) 0x8562941098c4041820b1031610b00) 0x8562141498c4041820b1031610b00) 0x8562141498c4041820b1031610b00) 0x8562141498c4041820b1031610b00) 0x18ac43821b10a18408165883832a11100) 0x18ac43821b10a18408165883832a11100) 0x18ac43821b10a18408165883832a11100) 0x18ac43821b10a18408185883832a11100) 0x18ac43821b10a18408185883832a11100) 0x18ac43821b10a18408185883832a11100) 0x42b14e066c4282131481420d0c) 0x42b14e066c4282131481420d0c)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x856214109944041820b1031e10f00) 0x8562941098c4041820b1031610b00) 0x8562941098c4041820b1031610b00) 0x8562941098c4041820b1031610b00) 0x8562141498c4041820b1031610b00) 0x8562141498c4041820b1031610b00) 0x8562141498c4041820b1031610b00) 0x18ac43821b10a18408165883832a11100) 0x18ac43821b10a18408165883832a11100) 0x18ac43821b10a18408165883832a11100) 0x18ac43821b10a18408185883832a11100) 0x18ac43821b10a18408185883832a11100) 0x18ac43821b10a18408185883832a11100) 0x42b14e066c4282131481420d0c) 0x42b14e066c4282131481420d0c) 0x2b09))))) (.w 0x8282933c80a305162082431410a00)) (.b (.w 0x8282933c80a305162082431410a00) 0x1421)) (.b (.b (.w 0x8282933c80a305162082431410a00) 0x1421) 0x1421)) (.b (.b (.b (.w 0x8267901460a2c5144083c31410a00) 0x8267901460a2c5144083c31410a00) 0x8267901460a2c5144083c31410a00) 0x8267901460a2c5144083c31410a00)) (.b (.b (.b (.b (.w 0x8267901460a2c5144083c31410a00) 0x8267901460a2c5144083c31410a00) 0x8267901460a2c5144083c31410a00) 0x8267901460a2c5144083c31410a00) 0x1321)) (.b (.b (.b (.b (.b (.w 0x8267901460a2c5144083c31410a00) 0x8267901460a2c5144083c31410a00) 0x8267901460a2c5144083c31410a00) 0x8267901460a2c5144083c31410a00) 0x1321) 0x1321)) (.b (.b (.b (.b (.b (.b (.w 0x44cc2048c10588289106064421008900) 0x44cc2048c10588289106064421008900) 0x44cc2048c10588289106064421008900) 0x44cc2048c10588289106064421008900) 0x2132c80c305162081c30c10400) 0x2132c80c305162081c30c10400) 0x2132c80c305162081c30c10400)) (.b (.b (.b (.b (.b (.b (.b (.w 0x44cc2048c10588289106064421008900) 0x44cc2048c10588289106064421008900) 0x44cc2048c10588289106064421008900) 0x44cc2048c10588289106064421008900) 0x2132c80c305162081c30c10400) 0x2132c80c305162081c30c10400) 0x2132c80c305162081c30c10400) 0x1019)) (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x44cc2048c10588289106064421008900) 0x44cc2048c10588289106064421008900) 0x44cc2048c10588289106064421008900) 0x44cc2048c10588289106064421008900) 0x2132c80c305162081c30c10400) 0x2132c80c305162081c30c10400) 0x2132c80c305162081c30c10400) 0x1019) 0x1019)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x44cc2020c24588289106064421008900) 0x44cc2020c24588289106064421008900) 0x44cc2020c24588289106064421008900) 0x44cc2020c24588289106064421008900) 0x2132c80e304162081c30c10600) 0x2132c80e304162081c30c10600) 0x2132c80e304162081c30c10600) 0x82028c14588289105063c21408500) 0x82028c14588289105063c21408500) 0x82028c14588289105063c21408500)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x44cc2020c24588289106064421008900) 0x44cc2020c24588289106064421008900) 0x44cc2020c24588289106064421008900) 0x44cc2020c24588289106064421008900) 0x2132c80e304162081c30c10600) 0x2132c80e304162081c30c10600) 0x2132c80e304162081c30c10600) 0x82028c14588289105063c21408500) 0x82028c14588289105063c21408500) 0x82028c14588289105063c21408500) 0x1017)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x44cc2020c24588289106064421008900) 0x44cc2020c24588289106064421008900) 0x44cc2020c24588289106064421008900) 0x44cc2020c24588289106064421008900) 0x2132c80e304162081c30c10600) 0x2132c80e304162081c30c10600) 0x2132c80e304162081c30c10600) 0x82028c14588289105063c21408500) 0x82028c14588289105063c21408500) 0x82028c14588289105063c21408500) 0x1017) 0x1017)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x82020c1058a286105861821608500) 0x82020c1058a286105861821608500) 0x82020c1058a286105861821608500) 0x82020c1058a286105861821608500) 0x82020c1058a286105861821608500) 0x82020c1058a286105861821608500) 0x82020c1058a286105861821608500) 0x2132880e3041628a1841618504) 0x2132880e3041628a1841618504) 0x2132880e3041628a1841618504) 0x2132880c3051628a1841618704) 0x2132880c3051628a1841618704) 0x2132880c3051628a1841618704)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x82020c1058a286105861821608500) 0x82020c1058a286105861821608500) 0x82020c1058a286105861821608500) 0x82020c1058a286105861821608500) 0x82020c1058a286105861821608500) 0x82020c1058a286105861821608500) 0x82020c1058a286105861821608500) 0x2132880e3041628a1841618504) 0x2132880e3041628a1841618504) 0x2132880e3041628a1841618504) 0x2132880c3051628a1841618704) 0x2132880c3051628a1841618704) 0x2132880c3051628a1841618704) 0x100d)))) trivial (by decide +kernel)

def cS6 := mk 128 65 0x171d5675d1c7271c1c6e6db1b6a6da1a666991a62658195e660147e51f147a4de13764ce905c3968e583958d543548d503138c4c3128b482d18b442908a4028e0936245093420c881220c072e1c4072c18a860e18a05261430524108840a108031e0c2031c08682060860116041013e00f003a00080 0x3e187fff 0x1ffe001ffe66662aa 0x1717171717171b1b1b1b1b1b1a1a1a1a1a1a1414141414141313131313131d1d1d1313131c1c1b1b1a1a1919181817171616151514141e1d1c1b1a191817161514 0x1b1b1b1b1b1b1f1f1f1f1f1f1e1e1e1e1e1e1818181818181717171717171f1f1f1515151e1e1d1d1c1c1b1b1a1a19191818171716161e1d1c1b1a191817161514
set_option maxHeartbeats 4000000 in
def c6 : Dead 128 4 true cS6 :=
  dead_of_mk (R := []) (t := (.n 16 [21,22,35,36,37,38,39,40,59,60,61,62,63,64] [] (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w (.n 43 [17,18,21,22,35,36,37,38,39,40,59,60,61,62,63,64] [] (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w 0x8562941498a4041820b1431c10f04)) (.w 0x4563941480c10504)) (.b (.w 0x4563941480c10504) 0x2b29)) (.b (.b (.w 0x4563941480c10504) 0x2b29) 0x2b29)) (.b (.b (.b (.w 0x4563931480c10504) 0x4562941498e40608) 0x4562941498e40608) 0x4562941498e40608)) (.b (.b (.b (.b (.w 0x4563931480c10504) 0x4562941498e40608) 0x4562941498e40608) 0x4562941498e40608) 0x2b27)) (.b (.b (.b (.b (.b (.w 0x4563931480c10504) 0x4562941498e40608) 0x4562941498e40608) 0x4562941498e40608) 0x2b27) 0x2b27)) (.b (.b (.b (.b (.b (.b (.w 0x18ac53829b14a12408165083c32811104) 0x4563941480c10504) 0x4563941480c10504) 0x4563941480c10504) 0x4563931480c10504) 0x4563931480c10504) 0x4563931480c10504)) (.b (.b (.b (.b (.b (.b (.b (.w 0x18ac53829b14a12408165083c32811104) 0x4563941480c10504) 0x4563941480c10504) 0x4563941480c10504) 0x4563931480c10504) 0x4563931480c10504) 0x4563931480c10504) 0x2b19)) (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x18ac53829b14a12408165083c32811104) 0x4563941480c10504) 0x4563941480c10504) 0x4563941480c10504) 0x4563931480c10504) 0x4563931480c10504) 0x4563931480c10504) 0x2b19) 0x2b19)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x18ac53829b14a12408185083c32811104) 0x4563941480c10504) 0x4563941480c10504) 0x4563941480c10504) 0x4563931480c10504) 0x4563931480c10504) 0x4563931480c10504) 0x18ac53829b54812309165083c32010c00) 0x18ac53829b54812309165083c32010c00) 0x18ac53829b54812309165083c32010c00)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x18ac53829b14a12408185083c32811104) 0x4563941480c10504) 0x4563941480c10504) 0x4563941480c10504) 0x4563931480c10504) 0x4563931480c10504) 0x4563931480c10504) 0x18ac53829b54812309165083c32010c00) 0x18ac53829b54812309165083c32010c00) 0x18ac53829b54812309165083c32010c00) 0x2b17)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x18ac53829b14a12408185083c32811104) 0x4563941480c10504) 0x4563941480c10504) 0x4563941480c10504) 0x4563931480c10504) 0x4563931480c10504) 0x4563931480c10504) 0x18ac53829b54812309165083c32010c00) 0x18ac53829b54812309165083c32010c00) 0x18ac53829b54812309165083c32010c00) 0x2b17) 0x2b17)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x4562901040e18608) 0x4562901040e18608) 0x4562901040e18608) 0x4562901040e18608) 0x4562901040e18608) 0x4562901040e18608) 0x4562901040e18608) 0x4562901040e18608) 0x4562901040e18608) 0x4562901040e18608) 0x4562901040e18608) 0x4562901040e18608) 0x4562901040e18608)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x4562901040e18608) 0x4562901040e18608) 0x4562901040e18608) 0x4562901040e18608) 0x4562901040e18608) 0x4562901040e18608) 0x4562901040e18608) 0x4562901040e18608) 0x4562901040e18608) 0x4562901040e18608) 0x4562901040e18608) 0x4562901040e18608) 0x4562901040e18608) 0x2b0d)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x856214109944041820b1031e10f00) 0x8562941098c4041820b1031610b00) 0x8562941098c4041820b1031610b00) 0x8562941098c4041820b1031610b00) 0x8562141498c4041820b1031610b00) 0x8562141498c4041820b1031610b00) 0x8562141498c4041820b1031610b00) 0x18ac43821b10a18408165883832a11100) 0x18ac43821b10a18408165883832a11100) 0x18ac43821b10a18408165883832a11100) 0x18ac43821b10a18408185883832a11100) 0x18ac43821b10a18408185883832a11100) 0x18ac43821b10a18408185883832a11100) 0x42b14e066c4282131481420d0c) 0x42b14e066c4282131481420d0c)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x856214109944041820b1031e10f00) 0x8562941098c4041820b1031610b00) 0x8562941098c4041820b1031610b00) 0x8562941098c4041820b1031610b00) 0x8562141498c4041820b1031610b00) 0x8562141498c4041820b1031610b00) 0x8562141498c4041820b1031610b00) 0x18ac43821b10a18408165883832a11100) 0x18ac43821b10a18408165883832a11100) 0x18ac43821b10a18408165883832a11100) 0x18ac43821b10a18408185883832a11100) 0x18ac43821b10a18408185883832a11100) 0x18ac43821b10a18408185883832a11100) 0x42b14e066c4282131481420d0c) 0x42b14e066c4282131481420d0c) 0x2b09))))) (.w 0x8282933c80a305162082431410a00)) (.b (.w 0x8282933c80a305162082431410a00) 0x1421)) (.b (.b (.w 0x8282933c80a305162082431410a00) 0x1421) 0x1421)) (.b (.b (.b (.w 0x8267901460a2c5144083c31410a00) 0x8267901460a2c5144083c31410a00) 0x8267901460a2c5144083c31410a00) 0x8267901460a2c5144083c31410a00)) (.b (.b (.b (.b (.w 0x8267901460a2c5144083c31410a00) 0x8267901460a2c5144083c31410a00) 0x8267901460a2c5144083c31410a00) 0x8267901460a2c5144083c31410a00) 0x1321)) (.b (.b (.b (.b (.b (.w 0x8267901460a2c5144083c31410a00) 0x8267901460a2c5144083c31410a00) 0x8267901460a2c5144083c31410a00) 0x8267901460a2c5144083c31410a00) 0x1321) 0x1321)) (.b (.b (.b (.b (.b (.b (.w 0x44cc2048c10588289106064421008900) 0x44cc2048c10588289106064421008900) 0x44cc2048c10588289106064421008900) 0x44cc2048c10588289106064421008900) 0x2132c80c305162081c30c10400) 0x2132c80c305162081c30c10400) 0x2132c80c305162081c30c10400)) (.b (.b (.b (.b (.b (.b (.b (.w 0x44cc2048c10588289106064421008900) 0x44cc2048c10588289106064421008900) 0x44cc2048c10588289106064421008900) 0x44cc2048c10588289106064421008900) 0x2132c80c305162081c30c10400) 0x2132c80c305162081c30c10400) 0x2132c80c305162081c30c10400) 0x1019)) (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x44cc2048c10588289106064421008900) 0x44cc2048c10588289106064421008900) 0x44cc2048c10588289106064421008900) 0x44cc2048c10588289106064421008900) 0x2132c80c305162081c30c10400) 0x2132c80c305162081c30c10400) 0x2132c80c305162081c30c10400) 0x1019) 0x1019)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x44cc2020c24588289106064421008900) 0x44cc2020c24588289106064421008900) 0x44cc2020c24588289106064421008900) 0x44cc2020c24588289106064421008900) 0x2132c80e304162081c30c10600) 0x2132c80e304162081c30c10600) 0x2132c80e304162081c30c10600) 0x82028c14588289105063c21408500) 0x82028c14588289105063c21408500) 0x82028c14588289105063c21408500)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x44cc2020c24588289106064421008900) 0x44cc2020c24588289106064421008900) 0x44cc2020c24588289106064421008900) 0x44cc2020c24588289106064421008900) 0x2132c80e304162081c30c10600) 0x2132c80e304162081c30c10600) 0x2132c80e304162081c30c10600) 0x82028c14588289105063c21408500) 0x82028c14588289105063c21408500) 0x82028c14588289105063c21408500) 0x1017)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x44cc2020c24588289106064421008900) 0x44cc2020c24588289106064421008900) 0x44cc2020c24588289106064421008900) 0x44cc2020c24588289106064421008900) 0x2132c80e304162081c30c10600) 0x2132c80e304162081c30c10600) 0x2132c80e304162081c30c10600) 0x82028c14588289105063c21408500) 0x82028c14588289105063c21408500) 0x82028c14588289105063c21408500) 0x1017) 0x1017)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x82020c1058a286105861821608500) 0x82020c1058a286105861821608500) 0x82020c1058a286105861821608500) 0x82020c1058a286105861821608500) 0x82020c1058a286105861821608500) 0x82020c1058a286105861821608500) 0x82020c1058a286105861821608500) 0x2132880e3041628a1841618504) 0x2132880e3041628a1841618504) 0x2132880e3041628a1841618504) 0x2132880c3051628a1841618704) 0x2132880c3051628a1841618704) 0x2132880c3051628a1841618704)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x82020c1058a286105861821608500) 0x82020c1058a286105861821608500) 0x82020c1058a286105861821608500) 0x82020c1058a286105861821608500) 0x82020c1058a286105861821608500) 0x82020c1058a286105861821608500) 0x82020c1058a286105861821608500) 0x2132880e3041628a1841618504) 0x2132880e3041628a1841618504) 0x2132880e3041628a1841618504) 0x2132880c3051628a1841618704) 0x2132880c3051628a1841618704) 0x2132880c3051628a1841618704) 0x100d)))) trivial (by decide +kernel)

def cS7 := mk 128 66 0x209d5c75d1c7271c1c6e6db1b6a6da1a666991a62658195e660147e51f147a4de13764ce905c3968e583958d543548d503138c4c3128b482d18b442908a4028e0936245093420c881220c072e1c4072c18a860e18a05261430524108840a108031e0c2031c08682060860116041013e00f003a00080 0x3e187fff 0x1ffe001ffe66662aa 0x121717171717171b1b1b1b1b1b1a1a1a1a1a1a1414141414141313131313131d1d1d1313131c1c1b1b1a1a1919181817171616151514141e1d1c1b1a191817161514 0x161b1b1b1b1b1b1f1f1f1f1f1f1e1e1e1e1e1e1818181818181717171717171f1f1f1515151e1e1d1d1c1c1b1b1a1a19191818171716161e1d1c1b1a191817161514
set_option maxHeartbeats 4000000 in
def c7 : Dead 128 4 true cS7 :=
  dead_of_mk (R := []) (t := (.n 16 [21,22,35,36,37,38,39,40,59,60,61,62,63,64] [] (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w (.n 46 [17,18,21,22,35,36,37,38,39,40,59,60,61,62,63,64] [] (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w 0x85c2941498a4041820b1431c10f04)) (.w 0x45c3941480c10504)) (.b (.w 0x45c3941480c10504) 0x2e29)) (.b (.b (.w 0x45c3941480c10504) 0x2e29) 0x2e29)) (.b (.b (.b (.w 0x45c3931480c10504) 0x45c2941498e40608) 0x45c2941498e40608) 0x45c2941498e40608)) (.b (.b (.b (.b (.w 0x45c3931480c10504) 0x45c2941498e40608) 0x45c2941498e40608) 0x45c2941498e40608) 0x2e27)) (.b (.b (.b (.b (.b (.w 0x45c3931480c10504) 0x45c2941498e40608) 0x45c2941498e40608) 0x45c2941498e40608) 0x2e27) 0x2e27)) (.b (.b (.b (.b (.b (.b (.w 0x18b853829b14a12408165083c32811104) 0x45c3941480c10504) 0x45c3941480c10504) 0x45c3941480c10504) 0x45c3931480c10504) 0x45c3931480c10504) 0x45c3931480c10504)) (.b (.b (.b (.b (.b (.b (.b (.w 0x18b853829b14a12408165083c32811104) 0x45c3941480c10504) 0x45c3941480c10504) 0x45c3941480c10504) 0x45c3931480c10504) 0x45c3931480c10504) 0x45c3931480c10504) 0x2e19)) (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x18b853829b14a12408165083c32811104) 0x45c3941480c10504) 0x45c3941480c10504) 0x45c3941480c10504) 0x45c3931480c10504) 0x45c3931480c10504) 0x45c3931480c10504) 0x2e19) 0x2e19)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x18b853829b14a12408185083c32811104) 0x45c3941480c10504) 0x45c3941480c10504) 0x45c3941480c10504) 0x45c3931480c10504) 0x45c3931480c10504) 0x45c3931480c10504) 0x18b853829b54812309165083c32010c00) 0x18b853829b54812309165083c32010c00) 0x18b853829b54812309165083c32010c00)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x18b853829b14a12408185083c32811104) 0x45c3941480c10504) 0x45c3941480c10504) 0x45c3941480c10504) 0x45c3931480c10504) 0x45c3931480c10504) 0x45c3931480c10504) 0x18b853829b54812309165083c32010c00) 0x18b853829b54812309165083c32010c00) 0x18b853829b54812309165083c32010c00) 0x2e17)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x18b853829b14a12408185083c32811104) 0x45c3941480c10504) 0x45c3941480c10504) 0x45c3941480c10504) 0x45c3931480c10504) 0x45c3931480c10504) 0x45c3931480c10504) 0x18b853829b54812309165083c32010c00) 0x18b853829b54812309165083c32010c00) 0x18b853829b54812309165083c32010c00) 0x2e17) 0x2e17)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x45c2901040e18608) 0x45c2901040e18608) 0x45c2901040e18608) 0x45c2901040e18608) 0x45c2901040e18608) 0x45c2901040e18608) 0x45c2901040e18608) 0x45c2901040e18608) 0x45c2901040e18608) 0x45c2901040e18608) 0x45c2901040e18608) 0x45c2901040e18608) 0x45c2901040e18608)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x45c2901040e18608) 0x45c2901040e18608) 0x45c2901040e18608) 0x45c2901040e18608) 0x45c2901040e18608) 0x45c2901040e18608) 0x45c2901040e18608) 0x45c2901040e18608) 0x45c2901040e18608) 0x45c2901040e18608) 0x45c2901040e18608) 0x45c2901040e18608) 0x45c2901040e18608) 0x2e0d)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x85c214109944041820b1031e10f00) 0x85c2941098c4041820b1031610b00) 0x85c2941098c4041820b1031610b00) 0x85c2941098c4041820b1031610b00) 0x85c2141498c4041820b1031610b00) 0x85c2141498c4041820b1031610b00) 0x85c2141498c4041820b1031610b00) 0x18b843821b10a18408165883832a11100) 0x18b843821b10a18408165883832a11100) 0x18b843821b10a18408165883832a11100) 0x18b843821b10a18408185883832a11100) 0x18b843821b10a18408185883832a11100) 0x18b843821b10a18408185883832a11100) 0x42e14e066c4282131481420d0c) 0x42e14e066c4282131481420d0c)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x85c214109944041820b1031e10f00) 0x85c2941098c4041820b1031610b00) 0x85c2941098c4041820b1031610b00) 0x85c2941098c4041820b1031610b00) 0x85c2141498c4041820b1031610b00) 0x85c2141498c4041820b1031610b00) 0x85c2141498c4041820b1031610b00) 0x18b843821b10a18408165883832a11100) 0x18b843821b10a18408165883832a11100) 0x18b843821b10a18408165883832a11100) 0x18b843821b10a18408185883832a11100) 0x18b843821b10a18408185883832a11100) 0x18b843821b10a18408185883832a11100) 0x42e14e066c4282131481420d0c) 0x42e14e066c4282131481420d0c) 0x2e09))))) (.w 0x8282933c80a305162082431410a00)) (.b (.w 0x8282933c80a305162082431410a00) 0x1421)) (.b (.b (.w 0x8282933c80a305162082431410a00) 0x1421) 0x1421)) (.b (.b (.b (.w 0x8267901460a2c5144083c31410a00) 0x8267901460a2c5144083c31410a00) 0x8267901460a2c5144083c31410a00) 0x8267901460a2c5144083c31410a00)) (.b (.b (.b (.b (.w 0x8267901460a2c5144083c31410a00) 0x8267901460a2c5144083c31410a00) 0x8267901460a2c5144083c31410a00) 0x8267901460a2c5144083c31410a00) 0x1321)) (.b (.b (.b (.b (.b (.w 0x8267901460a2c5144083c31410a00) 0x8267901460a2c5144083c31410a00) 0x8267901460a2c5144083c31410a00) 0x8267901460a2c5144083c31410a00) 0x1321) 0x1321)) (.b (.b (.b (.b (.b (.b (.w 0x44cc2048c10588289106064421008900) 0x44cc2048c10588289106064421008900) 0x44cc2048c10588289106064421008900) 0x44cc2048c10588289106064421008900) 0x2132c80c305162081c30c10400) 0x2132c80c305162081c30c10400) 0x2132c80c305162081c30c10400)) (.b (.b (.b (.b (.b (.b (.b (.w 0x44cc2048c10588289106064421008900) 0x44cc2048c10588289106064421008900) 0x44cc2048c10588289106064421008900) 0x44cc2048c10588289106064421008900) 0x2132c80c305162081c30c10400) 0x2132c80c305162081c30c10400) 0x2132c80c305162081c30c10400) 0x1019)) (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x44cc2048c10588289106064421008900) 0x44cc2048c10588289106064421008900) 0x44cc2048c10588289106064421008900) 0x44cc2048c10588289106064421008900) 0x2132c80c305162081c30c10400) 0x2132c80c305162081c30c10400) 0x2132c80c305162081c30c10400) 0x1019) 0x1019)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x44cc2020c24588289106064421008900) 0x44cc2020c24588289106064421008900) 0x44cc2020c24588289106064421008900) 0x44cc2020c24588289106064421008900) 0x2132c80e304162081c30c10600) 0x2132c80e304162081c30c10600) 0x2132c80e304162081c30c10600) 0x82028c14588289105063c21408500) 0x82028c14588289105063c21408500) 0x82028c14588289105063c21408500)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x44cc2020c24588289106064421008900) 0x44cc2020c24588289106064421008900) 0x44cc2020c24588289106064421008900) 0x44cc2020c24588289106064421008900) 0x2132c80e304162081c30c10600) 0x2132c80e304162081c30c10600) 0x2132c80e304162081c30c10600) 0x82028c14588289105063c21408500) 0x82028c14588289105063c21408500) 0x82028c14588289105063c21408500) 0x1017)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x44cc2020c24588289106064421008900) 0x44cc2020c24588289106064421008900) 0x44cc2020c24588289106064421008900) 0x44cc2020c24588289106064421008900) 0x2132c80e304162081c30c10600) 0x2132c80e304162081c30c10600) 0x2132c80e304162081c30c10600) 0x82028c14588289105063c21408500) 0x82028c14588289105063c21408500) 0x82028c14588289105063c21408500) 0x1017) 0x1017)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x82020c1058a286105861821608500) 0x82020c1058a286105861821608500) 0x82020c1058a286105861821608500) 0x82020c1058a286105861821608500) 0x82020c1058a286105861821608500) 0x82020c1058a286105861821608500) 0x82020c1058a286105861821608500) 0x2132880e3041628a1841618504) 0x2132880e3041628a1841618504) 0x2132880e3041628a1841618504) 0x2132880c3051628a1841618704) 0x2132880c3051628a1841618704) 0x2132880c3051628a1841618704)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x82020c1058a286105861821608500) 0x82020c1058a286105861821608500) 0x82020c1058a286105861821608500) 0x82020c1058a286105861821608500) 0x82020c1058a286105861821608500) 0x82020c1058a286105861821608500) 0x82020c1058a286105861821608500) 0x2132880e3041628a1841618504) 0x2132880e3041628a1841618504) 0x2132880e3041628a1841618504) 0x2132880c3051628a1841618704) 0x2132880c3051628a1841618704) 0x2132880c3051628a1841618704) 0x100d)))) trivial (by decide +kernel)

def cS8 := mk 128 67 0x211d827571d7471c9c7071b9b6c6da9b686999a646989960657998051f947c51e93784dd935c3968e583958d543548d503138c4c3128b482d18b442908a4028e0936245093420c881220c072e1c4072c18a860e18a05261430524108840a108031e0c2031c08682060860116041013e00f003a00080 0x3e187fff 0x1ffe001ffe66662aa 0x12121717171717171b1b1b1b1b1b1a1a1a1a1a1a1414141414141313131313131d1d1d1313131c1c1b1b1a1a1919181817171616151514141e1d1c1b1a191817161514 0x16161b1b1b1b1b1b1f1f1f1f1f1f1e1e1e1e1e1e1818181818181717171717171f1f1f1515151e1e1d1d1c1c1b1b1a1a19191818171716161e1d1c1b1a191817161514
set_option maxHeartbeats 4000000 in
def c8 : Dead 128 4 true cS8 :=
  dead_of_mk (R := [cS4, cS3]) (t := (.n 30 [15,16,41,42,43,44,45] [] (.b (.b (.b (.b (.b (.b (.b (.w (.w (.w (.r 0 false 0x21418b121c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e74f1c3668c982e58a9426488901e3868c16284880e182840608080)))) (.w (.w 0x1078a3a29a14c9e3841a607442a80cf02))) (.b (.w (.w 0x1078a3a29a14c9e3841a607442a80cf02)) 0x2d59)) (.b (.b (.w (.w (.r 1 false 0x44870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080))) (.w 0x107863a29a14c963851a5073c2a40cb02)) (.b (.w 0x107863a29a14c963851a5073c2a40cb02) 0x2d59))) (.b (.b (.b (.w (.w (.r 1 false 0x44870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac54ad4a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080))) (.w 0x107863a29a14c963851a5073c2a40cb02)) (.b (.w 0x107863a29a14c963851a5073c2a40cb02) 0x2d59)) 0x2b55)) (.b (.b (.b (.b (.w (.w (.r 1 false 0x44870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac52ad5284e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080))) (.w 0x107863a29a14c963851a5073c2a40cb02)) (.b (.w 0x107863a29a14c963851a5073c2a40cb02) 0x2d59)) 0x2b53) 0x2a53)) (.b (.b (.b (.b (.b (.w (.w 0x43c29d1870814706)) (.w 0x187893a21a10c883881a2093c3a015506)) (.b (.w 0x187893a21a10c883881a2093c3a015506) 0x2d59)) (.b (.b (.w 0x43c39d1870a34506) 0x1078f3a21a10c943851a687402aa0ca02) 0x1078f3a21a10c943851a687402aa0ca02)) (.b (.b (.b (.w 0x43c39d1870a34506) 0x1078f3a21a10c943851a687402aa0ca02) 0x1078f3a21a10c943851a687402aa0ca02) 0x2b55)) (.b (.b (.b (.b (.w 0x43c39d1870a34506) 0x1078f3a21a10c943851a687402aa0ca02) 0x1078f3a21a10c943851a687402aa0ca02) 0x2b53) 0x2a53))) (.b (.b (.b (.b (.b (.b (.w (.w 0x43c29d1870814706)) (.w 0x187893a21a10c883881a2093c3a015506)) (.b (.w 0x187893a21a10c883881a2093c3a015506) 0x2d59)) (.b (.b (.w 0x43c39d1870a34506) 0x1078f3a21a10c943851a687402aa0ca02) 0x1078f3a21a10c943851a687402aa0ca02)) (.b (.b (.b (.w 0x43c39d1870a34506) 0x1078f3a21a10c943851a687402aa0ca02) 0x1078f3a21a10c943851a687402aa0ca02) 0x2b55)) (.b (.b (.b (.b (.w 0x43c39d1870a34506) 0x1078f3a21a10c943851a687402aa0ca02) 0x1078f3a21a10c943851a687402aa0ca02) 0x2b53) 0x2a53)) 0x101f)))) ⟨c4, c3, trivial⟩ (by decide +kernel)

def cS9 := mk 128 65 0x80e9d1c7271c1c6e6db1b6a6da1a666991a62658195e65d187e51f147451e93784dd935c3968e583958d543548d503138c4c3128b482d18b442908a4028e0936245093420c881220c072e1c4072c18a860e18a05261430524108840a108031e0c2031c08682060860116041013e00f003a00080 0x40000001e187fff 0xffe001ffe66662aa 0x1a17171717171b1b1b1b1b1b1a1a1a1a1a1a1414141414141313131313131d1d1d1313131c1c1b1b1a1a1919181817171616151514141e1d1c1b1a191817161514 0x201b1b1b1b1b1f1f1f1f1f1f1e1e1e1e1e1e1818181818181717171717171f1f1f1515151e1e1d1d1c1c1b1b1a1a19191818171716161e1d1c1b1a191817161514
set_option maxHeartbeats 4000000 in
def c9 : Dead 128 4 true cS9 :=
  dead_of_mk (R := []) (t := (.n 24 [17,18,32,33,34,53,54,55,59,60,61] [0x11d0a445122071c28c0c302,0x11d0a485122071c28c0c302] (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0xb044742891038e14206) (.w 0xc30494249883041620a2441c10b04)) (.b (.w 0xc30494249883041620a2441c10b04) 0x1827)) (.b (.b (.w 0xc30494249883041620a2441c10b04) 0x1827) 0x1827)) (.b (.b (.b (.w 0x83679828a0a4c51828a2831a10804) 0xc30494249883041620a2441c10b04) 0xc30494249883041620a2441c10b04) 0xc30494249883041620a2441c10b04)) (.b (.b (.b (.b (.w 0x83679828a0a4c51828a2831a10804) 0xc30494249883041620a2441c10b04) 0xc30494249883041620a2441c10b04) 0xc30494249883041620a2441c10b04) 0x1b31)) (.b (.b (.b (.b (.b (.w 0x83679828a0a4c51828a2831a10804) 0xc30494249883041620a2441c10b04) 0xc30494249883041620a2441c10b04) 0xc30494249883041620a2441c10b04) 0x1b31) 0x1b31)) (.b (.b (.b (.b (.b (.b (.w 0x1860928213106082c9142083431c10b04) 0xc30494249883041628a1441c10b04) 0xc30494249883041628a1441c10b04) 0xc30494249883041628a1441c10b04) 0x1860928213106082c9142083431c10b04) 0x1860928213106082c9142083431c10b04) 0x1860928213106082c9142083431c10b04)) (.b (.b (.b (.b (.b (.b (.b (.w 0x1860928213106082c9142083431c10b04) 0xc30494249883041628a1441c10b04) 0xc30494249883041628a1441c10b04) 0xc30494249883041628a1441c10b04) 0x1860928213106082c9142083431c10b04) 0x1860928213106082c9142083431c10b04) 0x1860928213106082c9142083431c10b04) 0x1815)) (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x1860928213106082c9142083431c10b04) 0xc30494249883041628a1441c10b04) 0xc30494249883041628a1441c10b04) 0xc30494249883041628a1441c10b04) 0x1860928213106082c9142083431c10b04) 0x1860928213106082c9142083431c10b04) 0x1860928213106082c9142083431c10b04) 0x1815) 0x1815)))) trivial (by decide +kernel)

def cS10 := mk 128 65 0x80a1d1c7271c1c6e6db1b6a6da1a666991a62658195e65f947c514147a4de13764d4105c3968e583958d543548d503138c4c3128b482d18b442908a4028e0936245093420c881220c072e1c4072c18a860e18a05261430524108840a108031e0c2031c08682060860116041013e00f003a00080 0x1001e187fff 0xffe001ffe66662aa 0x1217171717171b1b1b1b1b1b1a1a1a1a1a1a1414141414141313131313131d1d1d1313131c1c1b1b1a1a1919181817171616151514141e1d1c1b1a191817161514 0x181b1b1b1b1b1f1f1f1f1f1f1e1e1e1e1e1e1818181818181717171717171f1f1f1515151e1e1d1d1c1c1b1b1a1a19191818171716161e1d1c1b1a191817161514
set_option maxHeartbeats 4000000 in
def c10 : Dead 128 4 true cS10 :=
  dead_of_mk (R := []) (t := (.n 16 [21,22,29,30,31,35,36,37,59,60,61] [0x1140a545123071c2880c502,0x1140a585123071c2880c502] (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0xb044502071c2880c502) (.w 0x8267902860a2c5144083c31410500)) (.b (.w 0x8267902860a2c5144083c31410500) 0x1321)) (.b (.b (.w 0x8267902860a2c5144083c31410500) 0x1321) 0x1321)) (.b (.b (.b (.w 0x44cc2048c24588289106064421008400) 0x2265901860c2c5144083431c10904) 0x2265901860c2c5144083431c10904) 0x2265901860c2c5144083431c10904)) (.b (.b (.b (.b (.w 0x44cc2048c24588289106064421008400) 0x2265901860c2c5144083431c10904) 0x2265901860c2c5144083431c10904) 0x2265901860c2c5144083431c10904) 0x1017)) (.b (.b (.b (.b (.b (.w 0x44cc2048c24588289106064421008400) 0x2265901860c2c5144083431c10904) 0x2265901860c2c5144083431c10904) 0x2265901860c2c5144083431c10904) 0x1017) 0x1017)) (.b (.b (.b (.b (.b (.b (.w 0x44cc2048c10588289106064421008900) 0x2132c80c305162081c30c10400) 0x2132c80c305162081c30c10400) 0x2132c80c305162081c30c10400) 0x82028c14588289105063c21408500) 0x82028c14588289105063c21408500) 0x82028c14588289105063c21408500)) (.b (.b (.b (.b (.b (.b (.b (.w 0x44cc2048c10588289106064421008900) 0x2132c80c305162081c30c10400) 0x2132c80c305162081c30c10400) 0x2132c80c305162081c30c10400) 0x82028c14588289105063c21408500) 0x82028c14588289105063c21408500) 0x82028c14588289105063c21408500) 0x1001)) (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x44cc2048c10588289106064421008900) 0x2132c80c305162081c30c10400) 0x2132c80c305162081c30c10400) 0x2132c80c305162081c30c10400) 0x82028c14588289105063c21408500) 0x82028c14588289105063c21408500) 0x82028c14588289105063c21408500) 0x1001) 0x1001)))) trivial (by decide +kernel)

def cS11 := mk 128 64 0x7471c9c7071b9b6c6da9b686999a646989960657997e51f145051e93784dd935c3968e583958d543548d503138c4c3128b482d18b442908a4028e0936245093420c881220c072e1c4072c18a860e18a05261430524108840a108031e0c2031c08682060860116041013e00f003a00080 0x1e187fff 0xffe001ffe66662aa 0x17171717171b1b1b1b1b1b1a1a1a1a1a1a1414141414141313131313131d1d1d1313131c1c1b1b1a1a1919181817171616151514141e1d1c1b1a191817161514 0x1b1b1b1b1b1f1f1f1f1f1f1e1e1e1e1e1e1818181818181717171717171f1f1f1515151e1e1d1d1c1c1b1b1a1a19191818171716161e1d1c1b1a191817161514
set_option maxHeartbeats 4000000 in
def c11 : Dead 128 4 true cS11 :=
  dead_of_mk (R := [cS10]) (t := (.n 40 [15,16,41,42,43,44,45,46] [] (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w 0x85029a14c8a3851a289383a614e06)) (.w 0x45028e1038e14606)) (.b (.w 0x45028e1038e14606) 0x2e5b)) (.b (.b (.w 0x45028e1038e14606) 0x2e59) 0x2d59)) (.b (.b (.b (.w 0x45028d1038e14606) 0x45028e1468e14606) 0x45028e1468e14606) 0x45028e1468e14606)) (.b (.b (.b (.b (.w 0x45028d1038e14606) 0x45028e1468e14606) 0x45028e1468e14606) 0x45028e1468e14606) 0x2b55)) (.b (.b (.b (.b (.b (.w 0x45028d1038e14606) 0x45028e1468e14606) 0x45028e1468e14606) 0x45028e1468e14606) 0x2b53) 0x2a53)) (.b (.b (.b (.b (.b (.b (.w (.r 0 false 0x407ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)) 0x18a053429924708345127074c2940c902) 0x18a053429924708345127074c2940c902) 0x18a053429924708345127074c2940c902) 0x18a053429910712345127074c2940c902) 0x18a053429910712345127074c2940c902) 0x18a053429910712345127074c2940c902)) (.b (.b (.b (.b (.b (.b (.b (.w (.r 0 false 0x407ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a94264888f203868c16284880e182840608080)) 0x18a053429924708345127074c2940c902) 0x18a053429924708345127074c2940c902) 0x18a053429924708345127074c2940c902) 0x18a053429910712345127074c2940c902) 0x18a053429910712345127074c2940c902) 0x18a053429910712345127074c2940c902) 0x101f)))) ⟨c10, trivial⟩ (by decide +kernel)

def cS12 := mk 128 64 0x7471c9c7071b9b6c6da9b686999a646989960657997e51f147451e93784dd935c3968e583958d543548d503138c4c3128b482d18b442908a4028e0936245093420c881220c072e1c4072c18a860e18a05261430524108840a108031e0c2031c08682060860116041013e00f003a00080 0x1e187fff 0xffe001ffe66662aa 0x17171717171b1b1b1b1b1b1a1a1a1a1a1a1414141414141313131313131d1d1d1313131c1c1b1b1a1a1919181817171616151514141e1d1c1b1a191817161514 0x1b1b1b1b1b1f1f1f1f1f1f1e1e1e1e1e1e1818181818181717171717171f1f1f1515151e1e1d1d1c1c1b1b1a1a19191818171716161e1d1c1b1a191817161514
set_option maxHeartbeats 4000000 in
def c12 : Dead 128 4 true cS12 :=
  dead_of_mk (R := [cS9]) (t := (.n 58 [23,24,47,48,49,50,51,52] [] (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w 0x4742891838e14406)) (.w 0x47429a1448c1c70a)) (.b (.w 0x47429a1448c1c70a) 0x3467)) (.b (.b (.w 0x47429a1448c1c70a) 0x3465) 0x3365)) (.b (.b (.b (.w 0x4742991448c1c70a) 0x47429a14c8c1c70a) 0x47429a14c8c1c70a) 0x47429a14c8c1c70a)) (.b (.b (.b (.b (.w 0x4742991448c1c70a) 0x47429a14c8c1c70a) 0x47429a14c8c1c70a) 0x47429a14c8c1c70a) 0x3161)) (.b (.b (.b (.b (.b (.w 0x4742991448c1c70a) 0x47429a14c8c1c70a) 0x47429a14c8c1c70a) 0x47429a14c8c1c70a) 0x315f) 0x305f)) (.b (.b (.b (.b (.b (.b (.w (.r 0 false 0x407ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)) 0x18e89342191470a349125074c29c0c502) 0x18e89342191470a349125074c29c0c502) 0x18e89342191470a349125074c29c0c502) 0x18e84344991470a349125074c29c0c502) 0x18e84344991470a349125074c29c0c502) 0x18e84344991470a349125074c29c0c502)) (.b (.b (.b (.b (.b (.b (.b (.w (.r 0 false 0x407ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c973058a9426488901e3868c16284880e182840608080)) 0x18e89342191470a349125074c29c0c502) 0x18e89342191470a349125074c29c0c502) 0x18e89342191470a349125074c29c0c502) 0x18e84344991470a349125074c29c0c502) 0x18e84344991470a349125074c29c0c502) 0x18e84344991470a349125074c29c0c502) 0x182f)))) ⟨c9, trivial⟩ (by decide +kernel)

def cS13 := mk 128 62 0x1ea87471c9c7071b9b6c6da9b686999a64698996065799784dd93504d4105c3968e583958d543548d503138c4c3128b482d18b442908a4028e0936245093420c881220c072e1c4072c18a860e18a05261430524108840a108031e0c2031c08682060860116041013e00f003a00080 0x1001e087fff 0x1fe001ffe66662aa 0x1217171b1b1b1b1b1b1a1a1a1a1a1a1414141414141313131313131d1d1d1313131c1c1b1b1a1a1919181817171616151514141e1d1c1b1a191817161514 0x181b1b1f1f1f1f1f1f1e1e1e1e1e1e1818181818181717171717171f1f1f1515151e1e1d1d1c1c1b1b1a1a19191818171716161e1d1c1b1a191817161514
set_option maxHeartbeats 4000000 in
def c13 : Dead 128 4 true cS13 :=
  dead_of_mk (R := []) (t := (.n 16 [21,22,29,30,31,35,36,37] [] (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w (.n 20 [35,36,37,38,39,53,54,55,56,57,58,62,63] [] (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w (.w 0xaf84502071c2880c502))) (.w (.w 0x8287902860a2c5144083c31410500))) (.b (.w (.w 0x8287902860a2c5144083c31410500)) 0x1421)) (.b (.b (.w (.w 0xaf84502071c2880c502)) 0x4382940880a2040c) 0x4382940880a2040c)) (.b (.b (.b (.w (.w 0xaf84502071c2880c502)) 0x4382940880a2040c) 0x4382940880a2040c) 0x1c29)) (.b (.b (.b (.b (.w (.w 0xaf84502071c2880c502)) 0x4382940880a2040c) 0x4382940880a2040c) 0x1c29) 0x1c29)) (.b (.b (.b (.b (.b (.w (.w 0xaf84502071c2880c502)) 0x4362940880a2040c) 0x4362940880a2040c) 0x43821b14a0e2060c) 0x43821b14a0e2060c) 0x43821b14a0e2060c)) (.b (.b (.b (.b (.b (.b (.w (.w 0xaf84502071c2880c502)) 0x4362940880a2040c) 0x4362940880a2040c) 0x43821b14a0e2060c) 0x43821b14a0e2060c) 0x43821b14a0e2060c) 0x1b29)) (.b (.b (.b (.b (.b (.b (.b (.w (.w 0xaf84502071c2880c502)) 0x4362940880a2040c) 0x4362940880a2040c) 0x43821b14a0e2060c) 0x43821b14a0e2060c) 0x43821b14a0e2060c) 0x1b29) 0x1b29)) (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w 0x2282131460a10404)) (.w 0x2282131460a10404)) (.b (.w 0x2282131460a10404) 0x1421)) 0x4382940860a2040c) 0x4382940860a2040c) 0x4382940860a2040c) 0x4362940860a2040c) 0x4362940860a2040c) 0x4362940860a2040c)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w 0x2282131460a10404)) (.w 0x2282131460a10404)) (.b (.w 0x2282131460a10404) 0x1421)) 0x4382940860a2040c) 0x4382940860a2040c) 0x4382940860a2040c) 0x4362940860a2040c) 0x4362940860a2040c) 0x4362940860a2040c) 0x1419)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w 0xaf84502071c2880c502)) 0x5282101058418504) 0x5282101058418504) 0x4382940858a2040c) 0x4382940858a2040c) 0x4382940858a2040c) 0x4362940858a2040c) 0x4362940858a2040c) 0x4362940858a2040c) 0x52820c1058c10704) 0x52820c1058c10704)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w 0xaf84502071c2880c502)) 0x5282101058418504) 0x5282101058418504) 0x4382940858a2040c) 0x4382940858a2040c) 0x4382940858a2040c) 0x4362940858a2040c) 0x4362940858a2040c) 0x4362940858a2040c) 0x52820c1058c10704) 0x52820c1058c10704) 0x1417)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w 0xaf84502071c2880c502)) 0x5282101058418504) 0x5282101058418504) 0x4382940858a2040c) 0x4382940858a2040c) 0x4382940858a2040c) 0x4362940858a2040c) 0x4362940858a2040c) 0x4362940858a2040c) 0x52820c1058c10704) 0x52820c1058c10704) 0x1417) 0x1417))))) (.w 0x86ce2058c2c58828b107064c21408400)) (.b (.w 0x86ce2058c2c58828b107064c21408400) 0x1017)) (.b (.b (.w 0x86ce2058c2c58828b107064c21408400) 0x1017) 0x1017)) (.b (.b (.b (.w 0x86ce2058c1058828b107064c21408b00) 0x82028c14588289105063c21408500) 0x82028c14588289105063c21408500) 0x82028c14588289105063c21408500)) (.b (.b (.b (.b (.w 0x86ce2058c1058828b107064c21408b00) 0x82028c14588289105063c21408500) 0x82028c14588289105063c21408500) 0x82028c14588289105063c21408500) 0x1001)) (.b (.b (.b (.b (.b (.w 0x86ce2058c1058828b107064c21408b00) 0x82028c14588289105063c21408500) 0x82028c14588289105063c21408500) 0x82028c14588289105063c21408500) 0x1001) 0x1001)) (.b (.b (.b (.b (.b (.b (.w 0x82028c1058a286105861821608400) 0x86cf2020c1058828b107061421408b00) 0x86cf2020c1058828b107061421408b00) 0x86cf2020c1058828b107061421408b00) 0x86cf2020c2c58828b107061421408400) 0x86cf2020c2c58828b107061421408400) 0x86cf2020c2c58828b107061421408400)) (.b (.b (.b (.b (.b (.b (.b (.w 0x82028c1058a286105861821608400) 0x86cf2020c1058828b107061421408b00) 0x86cf2020c1058828b107061421408b00) 0x86cf2020c1058828b107061421408b00) 0x86cf2020c2c58828b107061421408400) 0x86cf2020c2c58828b107061421408400) 0x86cf2020c2c58828b107061421408400) 0x100d)))) trivial (by decide +kernel)

def cS14 := mk 128 62 0x1eba7471c9c7071b9b6c6da9b686999a646989960657997461e13764dd135c3968e583958d543548d503138c4c3128b482d18b442908a4028e0936245093420c881220c072e1c4072c18a860e18a05261430524108840a108031e0c2031c08682060860116041013e00f003a00080 0x40000001e087fff 0x1fe001ffe66662aa 0x1a17171b1b1b1b1b1b1a1a1a1a1a1a1414141414141313131313131d1d1d1313131c1c1b1b1a1a1919181817171616151514141e1d1c1b1a191817161514 0x201b1b1f1f1f1f1f1f1e1e1e1e1e1e1818181818181717171717171f1f1f1515151e1e1d1d1c1c1b1b1a1a19191818171716161e1d1c1b1a191817161514
set_option maxHeartbeats 4000000 in
def c14 : Dead 128 4 true cS14 :=
  dead_of_mk (R := []) (t := (.n 24 [17,18,32,33,34,53,54,55] [] (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w (.n 20 [35,36,37,38,39,40,53,54,55,56,57,62,63] [] (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w (.w 0xaf84742891038e14206))) (.w (.w 0xc30494249883041620a2441c10b04))) (.b (.w (.w 0xc30494249883041620a2441c10b04)) 0x1829)) (.b (.b (.w (.w 0x4382981ca0a2060c)) (.w 0xc30494249883041620a2441c10b04)) (.b (.w 0xc30494249883041620a2441c10b04) 0x1829))) (.b (.b (.b (.w (.w 0x4382981ca0a2060c)) (.w 0xc30494249883041620a2441c10b04)) (.b (.w 0xc30494249883041620a2441c10b04) 0x1829)) 0x1c29)) (.b (.b (.b (.b (.w (.w 0xaf84742891038e14206)) 0x43611814a0a2020c) 0x43611814a0a2020c) 0x43821b14a0e2060c) 0x43821b14a0e2060c)) (.b (.b (.b (.b (.b (.w (.w 0xaf84742891038e14206)) 0x43611814a0a2020c) 0x43611814a0a2020c) 0x43821b14a0e2060c) 0x43821b14a0e2060c) 0x1b29)) (.b (.b (.b (.b (.b (.b (.w (.w 0xaf84742891038e14206)) 0x43611814a0a2020c) 0x43611814a0a2020c) 0x43821b14a0e2060c) 0x43821b14a0e2060c) 0x1b29) 0x1b29)) (.b (.b (.b (.b (.b (.b (.b (.w (.w 0xaf84742891038e14206)) 0x2302941060810504) 0x2302941060810504) 0x4382940860a2040c) 0x4382940860a2040c) 0x4362940860a2040c) 0x4362940860a2040c) 0x4362940860a2040c)) (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w 0xaf84742891038e14206)) 0x2302941060810504) 0x2302941060810504) 0x4382940860a2040c) 0x4382940860a2040c) 0x4362940860a2040c) 0x4362940860a2040c) 0x4362940860a2040c) 0x1419)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w 0xaf84742891038e14206)) 0x2302941060810504) 0x2302941060810504) 0x4382940860a2040c) 0x4382940860a2040c) 0x4362940860a2040c) 0x4362940860a2040c) 0x4362940860a2040c) 0x1419) 0x1419)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w 0xaf84742891038e14206)) 0x2302941058810504) 0x2302941058810504) 0x4382940858a2040c) 0x4382940858a2040c) 0x4362940858a2040c) 0x4362940858a2040c) 0x4362940858a2040c) 0x52820c1058c10704) 0x52820c1058c10704) 0x52820c1058c10704)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w 0xaf84742891038e14206)) 0x2302941058810504) 0x2302941058810504) 0x4382940858a2040c) 0x4382940858a2040c) 0x4362940858a2040c) 0x4362940858a2040c) 0x4362940858a2040c) 0x52820c1058c10704) 0x52820c1058c10704) 0x52820c1058c10704) 0x1417)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w 0xaf84742891038e14206)) 0x2302941058810504) 0x2302941058810504) 0x4382940858a2040c) 0x4382940858a2040c) 0x4362940858a2040c) 0x4362940858a2040c) 0x4362940858a2040c) 0x52820c1058c10704) 0x52820c1058c10704) 0x52820c1058c10704) 0x1417) 0x1417))))) (.w 0x8366982098a3051628a2031e10a04)) (.b (.w 0x8366982098a3051628a2031e10a04) 0x1b31)) (.b (.b (.w 0x8366982098a3051628a2031e10a04) 0x1b31) 0x1b31)) (.b (.b (.b (.w 0x186092620c10592284107864821e08400) 0x186092620c10592284107864821e08400) 0x186092620c10592284107864821e08400) 0x186092620c10592284107864821e08400)) (.b (.b (.b (.b (.w 0x186092620c10592284107864821e08400) 0x186092620c10592284107864821e08400) 0x186092620c10592284107864821e08400) 0x186092620c10592284107864821e08400) 0x1815)) (.b (.b (.b (.b (.b (.w 0x186092620c10592284107864821e08400) 0x186092620c10592284107864821e08400) 0x186092620c10592284107864821e08400) 0x186092620c10592284107864821e08400) 0x1815) 0x1815)) (.b (.b (.b (.b (.b (.b (.w 0x186052628c14590291107064c21c08500) 0x186052628c14590291107064c21c08500) 0x186052628c14590291107064c21c08500) 0x186052628c14590291107064c21c08500) 0x106cc302931460a2c5146882031e10a04) 0x106cc302931460a2c5146882031e10a04) 0x106cc302931460a2c5146882031e10a04)) (.b (.b (.b (.b (.b (.b (.b (.w 0x186052628c14590291107064c21c08500) 0x186052628c14590291107064c21c08500) 0x186052628c14590291107064c21c08500) 0x186052628c14590291107064c21c08500) 0x106cc302931460a2c5146882031e10a04) 0x106cc302931460a2c5146882031e10a04) 0x106cc302931460a2c5146882031e10a04) 0x1809)))) trivial (by decide +kernel)

def cS15 := mk 128 61 0x1d1c7271c1c6e6db1b6a6da1a666991a62658195e65e13764dd135c3968e583958d543548d503138c4c3128b482d18b442908a4028e0936245093420c881220c072e1c4072c18a860e18a05261430524108840a108031e0c2031c08682060860116041013e00f003a00080 0x1e087fff 0x1fe001ffe66662aa 0x17171b1b1b1b1b1b1a1a1a1a1a1a1414141414141313131313131d1d1d1313131c1c1b1b1a1a1919181817171616151514141e1d1c1b1a191817161514 0x1b1b1f1f1f1f1f1f1e1e1e1e1e1e1818181818181717171717171f1f1f1515151e1e1d1d1c1c1b1b1a1a19191818171716161e1d1c1b1a191817161514
set_option maxHeartbeats 4000000 in
def c15 : Dead 128 4 true cS15 :=
  dead_of_mk (R := [cS14]) (t := (.n 58 [23,24,47,48,49,50,51,52] [] (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w 0x4742891838e14406)) (.w 0x47429a1448c1c70a)) (.b (.w 0x47429a1448c1c70a) 0x3467)) (.b (.b (.w 0x47429a1448c1c70a) 0x3465) 0x3365)) (.b (.b (.b (.w 0x4742991448c1c70a) 0x47429a14c8c1c70a) 0x47429a14c8c1c70a) 0x47429a14c8c1c70a)) (.b (.b (.b (.b (.w 0x4742991448c1c70a) 0x47429a14c8c1c70a) 0x47429a14c8c1c70a) 0x47429a14c8c1c70a) 0x3161)) (.b (.b (.b (.b (.b (.w 0x4742991448c1c70a) 0x47429a14c8c1c70a) 0x47429a14c8c1c70a) 0x47429a14c8c1c70a) 0x315f) 0x305f)) (.b (.b (.b (.b (.b (.b (.w (.r 0 false 0x1ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)) 0x18e89342191470a349125074c29c0c502) 0x18e89342191470a349125074c29c0c502) 0x18e89342191470a349125074c29c0c502) 0x18e84344991470a349125074c29c0c502) 0x18e84344991470a349125074c29c0c502) 0x18e84344991470a349125074c29c0c502)) (.b (.b (.b (.b (.b (.b (.b (.w (.r 0 false 0x1ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c973058a9426488901e3868c16284880e182840608080)) 0x18e89342191470a349125074c29c0c502) 0x18e89342191470a349125074c29c0c502) 0x18e89342191470a349125074c29c0c502) 0x18e84344991470a349125074c29c0c502) 0x18e84344991470a349125074c29c0c502) 0x18e84344991470a349125074c29c0c502) 0x182f)))) ⟨c14, trivial⟩ (by decide +kernel)

def cS16 := mk 128 61 0x1d1c7271c1c6e6db1b6a6da1a666991a62658195e65e13764d4135c3968e583958d543548d503138c4c3128b482d18b442908a4028e0936245093420c881220c072e1c4072c18a860e18a05261430524108840a108031e0c2031c08682060860116041013e00f003a00080 0x1e087fff 0x1fe001ffe66662aa 0x17171b1b1b1b1b1b1a1a1a1a1a1a1414141414141313131313131d1d1d1313131c1c1b1b1a1a1919181817171616151514141e1d1c1b1a191817161514 0x1b1b1f1f1f1f1f1f1e1e1e1e1e1e1818181818181717171717171f1f1f1515151e1e1d1d1c1c1b1b1a1a19191818171716161e1d1c1b1a191817161514
set_option maxHeartbeats 4000000 in
def c16 : Dead 128 4 true cS16 :=
  dead_of_mk (R := [cS13]) (t := (.n 40 [15,16,41,42,43,44,45,46] [] (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w 0x85029a14c8a3851a289383a614e06)) (.w 0x45028e1038e14606)) (.b (.w 0x45028e1038e14606) 0x2e5b)) (.b (.b (.w 0x45028e1038e14606) 0x2e59) 0x2d59)) (.b (.b (.b (.w 0x45028d1038e14606) 0x45028e1468e14606) 0x45028e1468e14606) 0x45028e1468e14606)) (.b (.b (.b (.b (.w 0x45028d1038e14606) 0x45028e1468e14606) 0x45028e1468e14606) 0x45028e1468e14606) 0x2b55)) (.b (.b (.b (.b (.b (.w 0x45028d1038e14606) 0x45028e1468e14606) 0x45028e1468e14606) 0x45028e1468e14606) 0x2b53) 0x2a53)) (.b (.b (.b (.b (.b (.b (.w (.r 0 false 0x1ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)) 0x18a053429924708345127074c2940c902) 0x18a053429924708345127074c2940c902) 0x18a053429924708345127074c2940c902) 0x18a053429910712345127074c2940c902) 0x18a053429910712345127074c2940c902) 0x18a053429910712345127074c2940c902)) (.b (.b (.b (.b (.b (.b (.b (.w (.r 0 false 0x1ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a94264888f203868c16284880e182840608080)) 0x18a053429924708345127074c2940c902) 0x18a053429924708345127074c2940c902) 0x18a053429924708345127074c2940c902) 0x18a053429910712345127074c2940c902) 0x18a053429910712345127074c2940c902) 0x18a053429910712345127074c2940c902) 0x101f)))) ⟨c13, trivial⟩ (by decide +kernel)

def cS17 := mk 128 62 0x1d1c7271c1c6e6db1b6a6da1a666991a62658195e65e93784dd935c3968e583958d543548d503138c4c3128b482d18b442908a4028e0936245093420c881220c072e1c4072c18a860e18a05261430524108840a108031e0c2031c08682060860116041013e00f003a00080 0x1e087fff 0x3fe001ffe66662aa 0x1717171b1b1b1b1b1b1a1a1a1a1a1a1414141414141313131313131d1d1d1313131c1c1b1b1a1a1919181817171616151514141e1d1c1b1a191817161514 0x1b1b1b1f1f1f1f1f1f1e1e1e1e1e1e1818181818181717171717171f1f1f1515151e1e1d1d1c1c1b1b1a1a19191818171716161e1d1c1b1a191817161514
set_option maxHeartbeats 4000000 in
def c17 : Dead 128 4 true cS17 :=
  dead_of_mk (R := [cS1, cS0, cS4, cS5, cS8, cS7, cS6, cS12, cS11]) (t := (.n 20 [35,36,37,38,39,40,53,54,55,56,57,58] [] (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w (.w (.n 29 [15,16,41,42,43,44,45,46] [] (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w (.w (.n 30 [15,16,41,42,43,44,45,46] [] (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w (.w (.n 31 [15,16,41,42,43,44,45,46] [] (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w (.w (.r 0 false 0x24c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)))) (.w (.w (.r 1 false 0x488f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)))) (.b (.w (.w (.r 1 false 0x488f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb572c56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080))) 0x2e5b)) (.b (.b (.w (.w (.r 1 false 0x488f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb172d56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080))) 0x2e59) 0x2d59)) (.b (.b (.b (.w (.w (.r 1 false 0x488f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05ead5295cb56284e992a446890a03e78e9c3668c982e58a9426488901e3470c16284880e182840608080))) (.w 0xc3e29e14e8a6891c48d1839614e06)) (.b (.w 0xc3e29e14e8a6891c48d1839614e06) 0x2e5b)) (.b (.b (.w 0xc3e29e14e8a6891c48d1839614e06) 0x2e59) 0x2d59))) (.b (.b (.b (.b (.w (.w (.r 1 false 0x488f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05ea95a95cb56284e992a446890a03e78e9c3668c982e58a9426488901e3470c16284880e182840608080))) (.w 0xc3e29e14e8a6891c48d1839614e06)) (.b (.w 0xc3e29e14e8a6891c48d1839614e06) 0x2e5b)) (.b (.b (.w 0xc3e29e14e8a6891c48d1839614e06) 0x2e59) 0x2d59)) 0x2b55)) (.b (.b (.b (.b (.b (.w (.w (.r 1 false 0x488f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05ea55aa5cb56284e992a446890a03e78e9c3668c982e58a9426488901e3470c16284880e182840608080))) (.w 0xc3e29e14e8a6891c48d1839614e06)) (.b (.w 0xc3e29e14e8a6891c48d1839614e06) 0x2e5b)) (.b (.b (.w 0xc3e29e14e8a6891c48d1839614e06) 0x2e59) 0x2d59)) 0x2b53) 0x2a53)) (.b (.b (.b (.b (.b (.b (.w (.w 0xc3e29e14e886843240e2c39815106)) (.w 0xc3e29e14e886843240d2c39815106)) (.b (.w 0xc3e29e14e886843240d2c39815106) 0x2e5b)) (.b (.b (.w 0xc3e29e14e886843240d2c39815106) 0x2e59) 0x2d59)) (.b (.b (.b (.w 0xc3e29e14e886843240e2c39815106) 0x187c93c49d10d086451c587382a60ce02) 0x187c93c49d10d086451c587382a60ce02) 0x187c93c49d10d086451c587382a60ce02)) (.b (.b (.b (.b (.w 0xc3e29e14e886843240e2c39815106) 0x187c93c49d10d086451c587382a60ce02) 0x187c93c49d10d086451c587382a60ce02) 0x187c93c49d10d086451c587382a60ce02) 0x2b55)) (.b (.b (.b (.b (.b (.w 0xc3e29e14e886843240e2c39815106) 0x187c93c49d10d086451c587382a60ce02) 0x187c93c49d10d086451c587382a60ce02) 0x187c93c49d10d086451c587382a60ce02) 0x2b53) 0x2a53))) (.b (.b (.b (.b (.b (.b (.b (.w (.w 0xc3e29e14e886843240e2c39815106)) (.w 0xc3e29e14e886843240d2c39815106)) (.b (.w 0xc3e29e14e886843240d2c39815106) 0x2e5b)) (.b (.b (.w 0xc3e29e14e886843240d2c39815106) 0x2e59) 0x2d59)) (.b (.b (.b (.w 0xc3e29e14e886843240e2c39815106) 0x187c93c49d10d086451c587382a60ce02) 0x187c93c49d10d086451c587382a60ce02) 0x187c93c49d10d086451c587382a60ce02)) (.b (.b (.b (.b (.w 0xc3e29e14e886843240e2c39815106) 0x187c93c49d10d086451c587382a60ce02) 0x187c93c49d10d086451c587382a60ce02) 0x187c93c49d10d086451c587382a60ce02) 0x2b55)) (.b (.b (.b (.b (.b (.w 0xc3e29e14e886843240e2c39815106) 0x187c93c49d10d086451c587382a60ce02) 0x187c93c49d10d086451c587382a60ce02) 0x187c93c49d10d086451c587382a60ce02) 0x2b53) 0x2a53)) 0x101f)))))) (.w (.w (.r 2 false 0x22c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)))) (.b (.w (.w (.r 2 false 0x22c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb572c56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080))) 0x2e5b)) (.b (.b (.w (.w (.r 2 false 0x22c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb172d56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080))) 0x2e59) 0x2d59)) (.b (.b (.b (.w (.w (.r 2 false 0x22c4870a0c07ef9ebc76e9cb86ed9ab466c98b05ead5295cb56284e992a446890a03e78e9c3668c982e58a9426488901e3470c16284880e182840608080))) (.w 0x207893a29a14c9a38d1a289383a215406)) (.b (.w 0x207893a29a14c9a38d1a289383a215406) 0x2e5b)) (.b (.b (.w 0x207893a29a14c9a38d1a289383a215406) 0x2e59) 0x2d59))) (.b (.b (.b (.b (.w (.w (.r 2 false 0x22c4870a0c07ef9ebc76e9cb86ed9ab466c98b05ea95a95cb56284e992a446890a03e78e9c3668c982e58a9426488901e3470c16284880e182840608080))) (.w 0x207893a29a14c9a38d1a289383a215406)) (.b (.w 0x207893a29a14c9a38d1a289383a215406) 0x2e5b)) (.b (.b (.w 0x207893a29a14c9a38d1a289383a215406) 0x2e59) 0x2d59)) 0x2b55)) (.b (.b (.b (.b (.b (.w (.w (.r 2 false 0x22c4870a0c07ef9ebc76e9cb86ed9ab466c98b05ea55aa5cb56284e992a446890a03e78e9c3668c982e58a9426488901e3470c16284880e182840608080))) (.w 0x207893a29a14c9a38d1a289383a215406)) (.b (.w 0x207893a29a14c9a38d1a289383a215406) 0x2e5b)) (.b (.b (.w 0x207893a29a14c9a38d1a289383a215406) 0x2e59) 0x2d59)) 0x2b53) 0x2a53)) (.b (.b (.b (.b (.b (.b (.w (.w 0x41e14e846841c20d1c39014d06)) (.w 0x207893a21a10c8a38c1a2093c3a015506)) (.b (.w 0x207893a21a10c8a38c1a2093c3a015506) 0x2e5b)) (.b (.b (.w 0x207893a21a10c8a38c1a2093c3a015506) 0x2e59) 0x2d59)) (.b (.b (.b (.w 0x207893a21a10c983851a2093c3a015506) (.r 3 false 0x870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)) (.r 3 false 0x870a0c07ef9ebc76e9cb86ed9ab466c98b05eb572c56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)) (.r 3 false 0x870a0c07ef9ebc76e9cb86ed9ab466c98b05eb172d56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080))) (.b (.b (.b (.b (.w 0x207893a21a10c983851a2093c3a015506) (.r 3 false 0x870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac54ad4a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)) (.r 3 false 0x870a0c07ef9ebc76e9cb86ed9ab466c98b05eb572c54ad4a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)) (.r 3 false 0x870a0c07ef9ebc76e9cb86ed9ab466c98b05eb172d54ad4a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)) 0x2b55)) (.b (.b (.b (.b (.b (.w 0x207893a21a10c983851a2093c3a015506) (.r 3 false 0x870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac52ad5284e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)) (.r 3 false 0x870a0c07ef9ebc76e9cb86ed9ab466c98b05eb572c52ad5284e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)) (.r 3 false 0x870a0c07ef9ebc76e9cb86ed9ab466c98b05eb172d52ad5284e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)) 0x2b53) 0x2a53))) (.b (.b (.b (.b (.b (.b (.b (.w (.w 0x41e14e846841c20d1c39014d06)) (.w 0x207893a21a10c8a38c1a2093c3a015506)) (.b (.w 0x207893a21a10c8a38c1a2093c3a015506) 0x2e5b)) (.b (.b (.w 0x207893a21a10c8a38c1a2093c3a015506) 0x2e59) 0x2d59)) (.b (.b (.b (.w 0x207893a21a10c983851a2093c3a015506) (.r 3 false 0x870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a94264888f203868c16284880e182840608080)) (.r 3 false 0x870a0c07ef9ebc76e9cb86ed9ab466c98b05eb572c56a94a84e992a446890a03e78e9c3668c982e58a94264888f203868c16284880e182840608080)) (.r 3 false 0x870a0c07ef9ebc76e9cb86ed9ab466c98b05eb172d56a94a84e992a446890a03e78e9c3668c982e58a94264888f203868c16284880e182840608080))) (.b (.b (.b (.b (.w 0x207893a21a10c983851a2093c3a015506) (.r 3 false 0x870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac54ad4a84e992a446890a03e78e9c3668c982e58a94264888f203868c16284880e182840608080)) (.r 3 false 0x870a0c07ef9ebc76e9cb86ed9ab466c98b05eb572c54ad4a84e992a446890a03e78e9c3668c982e58a94264888f203868c16284880e182840608080)) (.r 3 false 0x870a0c07ef9ebc76e9cb86ed9ab466c98b05eb172d54ad4a84e992a446890a03e78e9c3668c982e58a94264888f203868c16284880e182840608080)) 0x2b55)) (.b (.b (.b (.b (.b (.w 0x207893a21a10c983851a2093c3a015506) (.r 3 false 0x870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac52ad5284e992a446890a03e78e9c3668c982e58a94264888f203868c16284880e182840608080)) (.r 3 false 0x870a0c07ef9ebc76e9cb86ed9ab466c98b05eb572c52ad5284e992a446890a03e78e9c3668c982e58a94264888f203868c16284880e182840608080)) (.r 3 false 0x870a0c07ef9ebc76e9cb86ed9ab466c98b05eb172d52ad5284e992a446890a03e78e9c3668c982e58a94264888f203868c16284880e182840608080)) 0x2b53) 0x2a53)) 0x101f)))))) (.w (.w (.r 4 false 0x10a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)))) (.b (.w (.w (.r 4 false 0x10a0c07ef9ebc76e9cb86ed9ab466c98b05eb572c56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080))) 0x2e5b)) (.b (.b (.w (.w (.r 4 false 0x10a0c07ef9ebc76e9cb86ed9ab466c98b05eb172d56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080))) 0x2e59) 0x2d59)) (.b (.b (.b (.w (.w (.r 4 false 0x10a0c07ef9ebc76e9cb86ed9ab466c98b05ead5295cb56284e992a446890a03e78e9c3668c982e58a9426488901e3470c16284880e182840608080))) (.w 0x18745342992471234512707442a80c902)) (.b (.w 0x18745342992471234512707442a80c902) 0x2e5b)) (.b (.b (.w 0x18745342992471234512707442a80c902) 0x2e59) 0x2d59))) (.b (.b (.b (.b (.w (.w (.r 4 false 0x10a0c07ef9ebc76e9cb86ed9ab466c98b05ea95a95cb56284e992a446890a03e78e9c3668c982e58a9426488901e3470c16284880e182840608080))) (.w 0x18745342992471234512707442a80c902)) (.b (.w 0x18745342992471234512707442a80c902) 0x2e5b)) (.b (.b (.w 0x18745342992471234512707442a80c902) 0x2e59) 0x2d59)) 0x2b55)) (.b (.b (.b (.b (.b (.w (.w (.r 4 false 0x10a0c07ef9ebc76e9cb86ed9ab466c98b05ea55aa5cb56284e992a446890a03e78e9c3668c982e58a9426488901e3470c16284880e182840608080))) (.w 0x18745342992471234512707442a80c902)) (.b (.w 0x18745342992471234512707442a80c902) 0x2e5b)) (.b (.b (.w 0x18745342992471234512707442a80c902) 0x2e59) 0x2d59)) 0x2b53) 0x2a53)) (.b (.b (.b (.b (.b (.b (.w (.w 0x18744342192071034412787402aa0c502)) (.w (.r 5 false 0x20c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080))) (.b (.w (.r 5 false 0x20c07ef9ebc76e9cb86ed9ab466c98b05eb572c56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)) 0x2e5b)) (.b (.b (.w (.r 5 false 0x20c07ef9ebc76e9cb86ed9ab466c98b05eb172d56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)) 0x2e59) 0x2d59)) (.b (.b (.b (.w (.r 5 false 0x20c07ef9ebc76e9cb86ed9ab466c98b05ead5295cb56284e992a446890a03e78e9c3668c982e58a9426488901e3470c16284880e182840608080)) (.r 6 false 0x407ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)) (.r 6 false 0x407ef9ebc76e9cb86ed9ab466c98b05eb572c56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)) (.r 6 false 0x407ef9ebc76e9cb86ed9ab466c98b05eb172d56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080))) (.b (.b (.b (.b (.w (.r 5 false 0x20c07ef9ebc76e9cb86ed9ab466c98b05ea95a95cb56284e992a446890a03e78e9c3668c982e58a9426488901e3470c16284880e182840608080)) (.r 6 false 0x407ef9ebc76e9cb86ed9ab466c98b05eb96ac54ad4a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)) (.r 6 false 0x407ef9ebc76e9cb86ed9ab466c98b05eb572c54ad4a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)) (.r 6 false 0x407ef9ebc76e9cb86ed9ab466c98b05eb172d54ad4a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)) 0x2b55)) (.b (.b (.b (.b (.b (.w (.r 5 false 0x20c07ef9ebc76e9cb86ed9ab466c98b05ea55aa5cb56284e992a446890a03e78e9c3668c982e58a9426488901e3470c16284880e182840608080)) (.r 6 false 0x407ef9ebc76e9cb86ed9ab466c98b05eb96ac52ad5284e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)) (.r 6 false 0x407ef9ebc76e9cb86ed9ab466c98b05eb572c52ad5284e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)) (.r 6 false 0x407ef9ebc76e9cb86ed9ab466c98b05eb172d52ad5284e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)) 0x2b53) 0x2a53))) (.b (.b (.b (.b (.b (.b (.b (.w (.w 0x18744342192071034412787402aa0c502)) (.w (.r 5 false 0x20c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a94264888f203868c16284880e182840608080))) (.b (.w (.r 5 false 0x20c07ef9ebc76e9cb86ed9ab466c98b05eb572c56a94a84e992a446890a03e78e9c3668c982e58a94264888f203868c16284880e182840608080)) 0x2e5b)) (.b (.b (.w (.r 5 false 0x20c07ef9ebc76e9cb86ed9ab466c98b05eb172d56a94a84e992a446890a03e78e9c3668c982e58a94264888f203868c16284880e182840608080)) 0x2e59) 0x2d59)) (.b (.b (.b (.w (.r 5 false 0x20c07ef9ebc76e9cb86ed9ab466c98b05ead5295cb56284e992a446890a03e78e9c3668c982e58a94264888f203470c16284880e182840608080)) (.r 6 false 0x407ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a94264888f203868c16284880e182840608080)) (.r 6 false 0x407ef9ebc76e9cb86ed9ab466c98b05eb572c56a94a84e992a446890a03e78e9c3668c982e58a94264888f203868c16284880e182840608080)) (.r 6 false 0x407ef9ebc76e9cb86ed9ab466c98b05eb172d56a94a84e992a446890a03e78e9c3668c982e58a94264888f203868c16284880e182840608080))) (.b (.b (.b (.b (.w (.r 5 false 0x20c07ef9ebc76e9cb86ed9ab466c98b05ea95a95cb56284e992a446890a03e78e9c3668c982e58a94264888f203470c16284880e182840608080)) (.r 6 false 0x407ef9ebc76e9cb86ed9ab466c98b05eb96ac54ad4a84e992a446890a03e78e9c3668c982e58a94264888f203868c16284880e182840608080)) (.r 6 false 0x407ef9ebc76e9cb86ed9ab466c98b05eb572c54ad4a84e992a446890a03e78e9c3668c982e58a94264888f203868c16284880e182840608080)) (.r 6 false 0x407ef9ebc76e9cb86ed9ab466c98b05eb172d54ad4a84e992a446890a03e78e9c3668c982e58a94264888f203868c16284880e182840608080)) 0x2b55)) (.b (.b (.b (.b (.b (.w (.r 5 false 0x20c07ef9ebc76e9cb86ed9ab466c98b05ea55aa5cb56284e992a446890a03e78e9c3668c982e58a94264888f203470c16284880e182840608080)) (.r 6 false 0x407ef9ebc76e9cb86ed9ab466c98b05eb96ac52ad5284e992a446890a03e78e9c3668c982e58a94264888f203868c16284880e182840608080)) (.r 6 false 0x407ef9ebc76e9cb86ed9ab466c98b05eb572c52ad5284e992a446890a03e78e9c3668c982e58a94264888f203868c16284880e182840608080)) (.r 6 false 0x407ef9ebc76e9cb86ed9ab466c98b05eb172d52ad5284e992a446890a03e78e9c3668c982e58a94264888f203868c16284880e182840608080)) 0x2b53) 0x2a53)) 0x101f)))))) (.w (.w (.r 7 false 0x7ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)))) (.b (.w (.w (.r 7 false 0x7ef9ebc76e5d386ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080))) 0x1c29)) (.b (.b (.w (.w (.r 7 false 0x7ef9ebc76e1d396ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080))) 0x1c29) 0x1c29)) (.b (.b (.b (.w (.w (.r 7 false 0x7ef9ebc76ddb3574e5c3466c98b05eb96ac56a94a84e992a446890a03e78e9b3868c982e58a9426488901e3868c16284880e182840608080))) 0x43821b14a0e2060c) 0x43821b14a0e2060c) 0x43821b14a0e2060c)) (.b (.b (.b (.b (.w (.w (.r 7 false 0x7ef9ebc76d9bb574e5c3466c98b05eb96ac56a94a84e992a446890a03e78e9b3868c982e58a9426488901e3868c16284880e182840608080))) 0x43821b14a0e2060c) 0x43821b14a0e2060c) 0x43821b14a0e2060c) 0x1b29)) (.b (.b (.b (.b (.b (.w (.w (.r 7 false 0x7ef9ebc76d5bb674e5c3466c98b05eb96ac56a94a84e992a446890a03e78e9b3868c982e58a9426488901e3868c16284880e182840608080))) 0x43821b14a0e2060c) 0x43821b14a0e2060c) 0x43821b14a0e2060c) 0x1b29) 0x1b29)) (.b (.b (.b (.b (.b (.b (.w (.w (.r 8 false 0x7ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080))) 0x4382940860a2040c) 0x4382940860a2040c) 0x4382940860a2040c) 0x4362940860a2040c) 0x4362940860a2040c) 0x4362940860a2040c)) (.b (.b (.b (.b (.b (.b (.b (.w (.w (.r 8 false 0x7ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a750992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080))) 0x4382940860a2040c) 0x4382940860a2040c) 0x4382940860a2040c) 0x4362940860a2040c) 0x4362940860a2040c) 0x4362940860a2040c) 0x1419)) (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w (.r 8 false 0x7ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a6509d2a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080))) 0x4382940860a2040c) 0x4382940860a2040c) 0x4382940860a2040c) 0x4362940860a2040c) 0x4362940860a2040c) 0x4362940860a2040c) 0x1419) 0x1419)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w (.r 8 false 0x7ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a5488d4274c890a03e78e9c3668c982e58a9426488901e3868b18284880e182840608080))) 0x4382940858a2040c) 0x4382940858a2040c) 0x4382940858a2040c) 0x4362940858a2040c) 0x4362940858a2040c) 0x4362940858a2040c) 0x52820c1058c10704) 0x52820c1058c10704) 0x52820c1058c10704)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w (.r 8 false 0x7ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a44a8d4274c890a03e78e9c3668c982e58a9426488901e3868b18284880e182840608080))) 0x4382940858a2040c) 0x4382940858a2040c) 0x4382940858a2040c) 0x4362940858a2040c) 0x4362940858a2040c) 0x4362940858a2040c) 0x52820c1058c10704) 0x52820c1058c10704) 0x52820c1058c10704) 0x1417)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w (.r 8 false 0x7ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a34a914274c890a03e78e9c3668c982e58a9426488901e3868b18284880e182840608080))) 0x4382940858a2040c) 0x4382940858a2040c) 0x4382940858a2040c) 0x4362940858a2040c) 0x4362940858a2040c) 0x4362940858a2040c) 0x52820c1058c10704) 0x52820c1058c10704) 0x52820c1058c10704) 0x1417) 0x1417)))) ⟨c1, c0, c4, c5, c8, c7, c6, c12, c11, trivial⟩ (by decide +kernel)

def cS18 := mk 128 56 0x199a646989960657996a51a143451b936c4d4135c3968e583958d543548d503138c4c3128b482d18b442908a4028e0936245093420c881220c072e1c4072c18a860e18a05261430524108840a108031e0c2031c08682060860116041013e00f003a00080 0x6187fff 0xf001ffe66662aa 0x171717171a1a1a1a1a1414141414141313131313131d1d1d1313131c1c1b1b1a1a1919181817171616151514141e1d1c1b1a191817161514 0x1b1b1b1b1e1e1e1e1e1818181818181717171717171f1f1f1515151e1e1d1d1c1c1b1b1a1a19191818171716161e1d1c1b1a191817161514
set_option maxHeartbeats 4000000 in
def c18 : Dead 128 4 true cS18 :=
  dead_of_mk (R := []) (t := (.n 40 [15,16,41,42,43,44,45,46] [] (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w 0x114086873228e1839614606)) (.w 0x45011a1470e14606)) (.b (.w 0x45011a1470e14606) 0x2e5b)) (.b (.b (.w 0x45011a1470e14606) 0x2e59) 0x2d59)) (.b (.b (.b (.w 0x45011a1468e14606) 0x45011a1470e14606) 0x45011a1470e14606) 0x45011a1470e14606)) (.b (.b (.b (.b (.w 0x45011a1468e14606) 0x45011a1470e14606) 0x45011a1470e14606) 0x45011a1470e14606) 0x2b55)) (.b (.b (.b (.b (.b (.w 0x45011a1468e14606) 0x45011a1470e14606) 0x45011a1470e14606) 0x45011a1470e14606) 0x2b53) 0x2a53)) (.b (.b (.b (.b (.b (.b (.w 0x12818d0a645123072c28c0c502) 0x12818d0a6451c2891839614606) 0x12818d0a6451c2891839614606) 0x12818d0a6451c2891839614606) 0x12818d0a6451a2891839614606) 0x12818d0a6451a2891839614606) 0x12818d0a6451a2891839614606)) (.b (.b (.b (.b (.b (.b (.b (.w 0x12818d0a645123072c28c0c502) 0x12818d0a6451c2891839614606) 0x12818d0a6451c2891839614606) 0x12818d0a6451c2891839614606) 0x12818d0a6451a2891839614606) 0x12818d0a6451a2891839614606) 0x12818d0a6451a2891839614606) 0x101f)))) trivial (by decide +kernel)

def cS19 := mk 128 54 0x6aa18195e659146250c94684d993504d4105c3968e583958d543548d503138c4c3128b482d18b442908a4028e0936245093420c881220c072e1c4072c18a860e18a05261430524108840a108031e0c2031c08682060860116041013e00f003a00080 0x10002187fff 0x1e01ffe66662aa 0x12171717171a1a1414141414141313131313131d1d1d1313131c1c1b1b1a1a1919181817171616151514141e1d1c1b1a191817161514 0x181b1b1b1b1e1e1818181818181717171717171f1f1f1515151e1e1d1d1c1c1b1b1a1a19191818171716161e1d1c1b1a191817161514
set_option maxHeartbeats 4000000 in
def c19 : Dead 128 4 true cS19 :=
  dead_of_mk (R := []) (t := (.n 23 [17,18,32,33,34,49,50,51,52] [] (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w (.w 0xc5d42838c1c59c29d10a068c23808700))) (.w (.w 0x22e2931060810504))) (.b (.w (.w 0x22e2931060810504)) 0x1727)) (.b (.b (.w (.w 0x22e594106082c7146082c32010d04)) (.w 0x22e2931060810504)) (.b (.w 0x22e2931060810504) 0x1727))) (.b (.b (.b (.w (.w 0x22e594106082c7146082c32010d04)) (.w 0x22e2931060810504)) (.b (.w 0x22e2931060810504) 0x1727)) 0x1729)) (.b (.b (.b (.b (.w (.w 0x45cd2820c10592290106865022208400)) (.w 0x22e2931060810504)) (.b (.w 0x22e2931060810504) 0x1727)) (.b (.b (.w 0x10b8e507144081c31010504) 0x22e2931060810504) 0x22e2931060810504)) (.b (.b (.b (.w 0x10b8e507144081c31010504) 0x22e2931060810504) 0x22e2931060810504) 0x1729))) (.b (.b (.b (.b (.b (.w (.w 0x45cd2820c10592290106865022208400)) (.w 0x22e2931060810504)) (.b (.w 0x22e2931060810504) 0x1727)) (.b (.b (.w 0x10b8e507144081c31010504) 0x22e2931060810504) 0x22e2931060810504)) (.b (.b (.b (.w 0x10b8e507144081c31010504) 0x22e2931060810504) 0x22e2931060810504) 0x1729)) 0x1715)) (.b (.b (.b (.b (.b (.b (.w (.w 0x45cd2820c10592290106865022208400)) (.w 0x22e2931060810504)) (.b (.w 0x22e2931060810504) 0x1727)) (.b (.b (.w 0x10b8e507144081c31010504) 0x22e2931060810504) 0x22e2931060810504)) (.b (.b (.b (.w 0x10b8e507144081c31010504) 0x22e2931060810504) 0x22e2931060810504) 0x1729)) 0x1715) 0x1715)) (.b (.b (.b (.b (.b (.b (.b (.w (.w 0x22e2131460a10404)) (.w 0x42e3141050e20508)) (.b (.w 0x42e3141050e20508) 0x1727)) (.b (.b (.w 0x22e2131460a10404) 0x21720a0a306146882031e10a04) 0x21720a0a306146882031e10a04)) (.b (.b (.b (.w 0x22e2131460a10404) 0x21720a0a306146882031e10a04) 0x21720a0a306146882031e10a04) 0x1729)) (.b (.b (.b (.b (.w 0x22e2131460a10404) 0x42e3141440e10404) 0x42e3141440e10404) 0x22e2131460a10404) 0x22e2131460a10404)) (.b (.b (.b (.b (.b (.w 0x22e2131460a10404) 0x42e3141440e10404) 0x42e3141440e10404) 0x22e2131460a10404) 0x22e2131460a10404) 0x1715)) (.b (.b (.b (.b (.b (.b (.w 0x22e2131460a10404) 0x42e3141440e10404) 0x42e3141440e10404) 0x22e2131460a10404) 0x22e2131460a10404) 0x1715) 0x1715))) (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w 0x22e2131460a10404)) (.w 0x42e3141050e20508)) (.b (.w 0x42e3141050e20508) 0x1727)) (.b (.b (.w 0x22e2131460a10404) 0x21720a0a306146882031e10a04) 0x21720a0a306146882031e10a04)) (.b (.b (.b (.w 0x22e2131460a10404) 0x21720a0a306146882031e10a04) 0x21720a0a306146882031e10a04) 0x1729)) (.b (.b (.b (.b (.w 0x22e2131460a10404) 0x42e3141440e10404) 0x42e3141440e10404) 0x22e2131460a10404) 0x22e2131460a10404)) (.b (.b (.b (.b (.b (.w 0x22e2131460a10404) 0x42e3141440e10404) 0x42e3141440e10404) 0x22e2131460a10404) 0x22e2131460a10404) 0x1715)) (.b (.b (.b (.b (.b (.b (.w 0x22e2131460a10404) 0x42e3141440e10404) 0x42e3141440e10404) 0x22e2131460a10404) 0x22e2131460a10404) 0x1715) 0x1715)) 0x1709)))) trivial (by decide +kernel)

def cS20 := mk 128 51 0x192f5e6d71b626981a5e60d965e50d145a3960e283958d543548d503138c4c3128b482d18b442908a4028e0936245093420c881220c072e1c4072c18a860e18a05261430524108840a108031e0c2031c08682060860116041013e00f003a00080 0x80000c107fff 0xc1ffe66662aa 0x1a1a1a1b1b14141414141313131313131d1d1d1313131c1c1b1b1a1a1919181817171616151514141e1d1c1b1a191817161514 0x201e1e1f1f18181818181717171717171f1f1f1515151e1e1d1d1c1c1b1b1a1a19191818171716161e1d1c1b1a191817161514
set_option maxHeartbeats 4000000 in
def c20 : Dead 128 4 true cS20 :=
  dead_of_mk (R := []) (t := (.n 22 [15,16,41,42,43,44,45,48,49] [0x4363941478818604,0x4363941480818604,0x55221b1ca0818604,0x55421b1ca0818604,0x55621b1ca0818604] (.b (.b (.b (.b (.w (.w 0x1161870a345123072c28c0c502)) (.w 0x1161870a345123072c28c0c502)) (.b (.w 0x1161870a345123072c28c0c502) 0x3161)) (.b (.b (.w 0x4343161470e2450a) 0x97886842c28e1448a14406) 0x97886842c28e1448a14406)) (.b (.b (.b (.w 0x4343161470e2450a) 0x97886842c28e1448a14406) 0x97886842c28e1448a14406) 0x2d59)))) trivial (by decide +kernel)

def cS21 := mk 128 55 0x1b1b6a6da1a666991a62658195e64d965c3968e583958d543548d503138c4c3128b482d18b442908a4028e0936245093420c881220c072e1c4072c18a860e18a05261430524108840a108031e0c2031c08682060860116041013e00f003a00080 0xe007fff 0x6001ffe66662aa 0x1b1b1a1a1a1a1a1a1414141414141313131313131d1d1d1313131c1c1b1b1a1a1919181817171616151514141e1d1c1b1a191817161514 0x1f1f1e1e1e1e1e1e1818181818181717171717171f1f1f1515151e1e1d1d1c1c1b1b1a1a19191818171716161e1d1c1b1a191817161514
set_option maxHeartbeats 4000000 in
def c21 : Dead 128 4 true cS21 :=
  dead_of_mk (R := []) (t := (.n 22 [15,16,41,42,43,44,45,46,47,48,49,50,51,52] [] (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w (.n 28 [21] [] (.b (.w (.w (.w 0x1070f3628c1459428f10c065422008500))) (.w (.w 0x1070a3620c1059e28a10c865022208400)))))) (.w 0x10685326961070834a125874829e0c402)) (.b (.w 0x10685326961070834a125874829e0c402) 0x3467)) (.b (.b (.w 0x10685326961070834a125874829e0c402) 0x3465) 0x3365)) (.b (.b (.b (.w 0x4689326161470a34912607542a00c502) 0x2343192cb083841a3092c3a014d06) 0x2343192cb083841a3092c3a014d06) 0x2343192cb083841a3092c3a014d06)) (.b (.b (.b (.b (.w 0x4689326161470a34912607542a00c502) 0x2343192cb083841a3092c3a014d06) 0x2343192cb083841a3092c3a014d06) 0x2343192cb083841a3092c3a014d06) 0x3161)) (.b (.b (.b (.b (.b (.w 0x4689326161470a34912607542a00c502) 0x2343192cb083841a3092c3a014d06) 0x2343192cb083841a3092c3a014d06) 0x2343192cb083841a3092c3a014d06) 0x315f) 0x305f)) (.b (.b (.b (.b (.b (.b (.w 0x42c28e0c48a14406) 0x42c28e0c48a14406) 0x42c28e0c48a14406) 0x42c28e0c48a14406) 0x42c28e0c48a14406) 0x42c28e0c48a14406) 0x42c28e0c48a14406)) (.b (.b (.b (.b (.b (.b (.b (.w 0x42c28e0c48a14406) 0x42c28e0c48a14406) 0x42c28e0c48a14406) 0x42c28e0c48a14406) 0x42c28e0c48a14406) 0x42c28e0c48a14406) 0x42c28e0c48a14406) 0x2e5b)) (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x42c28e0c48a14406) 0x42c28e0c48a14406) 0x42c28e0c48a14406) 0x42c28e0c48a14406) 0x42c28e0c48a14406) 0x42c28e0c48a14406) 0x42c28e0c48a14406) 0x2e59) 0x2d59)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x42c28d0c48a14406) 0x42c28d0c48a14406) 0x42c28d0c48a14406) 0x42c28d0c48a14406) 0x42c28d0c48a14406) 0x42c28d0c48a14406) 0x42c28d0c48a14406) 0x42c28e1468e14606) 0x42c28e1468e14606) 0x42c28e1468e14606)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x42c28d0c48a14406) 0x42c28d0c48a14406) 0x42c28d0c48a14406) 0x42c28d0c48a14406) 0x42c28d0c48a14406) 0x42c28d0c48a14406) 0x42c28d0c48a14406) 0x42c28e1468e14606) 0x42c28e1468e14606) 0x42c28e1468e14606) 0x2b55)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x42c28d0c48a14406) 0x42c28d0c48a14406) 0x42c28d0c48a14406) 0x42c28d0c48a14406) 0x42c28d0c48a14406) 0x42c28d0c48a14406) 0x42c28d0c48a14406) 0x42c28e1468e14606) 0x42c28e1468e14606) 0x42c28e1468e14606) 0x2b53) 0x2a53)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x23431928b083841a2892c38c14d06) 0x4689326961470a34412607242a00c502) 0x4689326961470a34412607242a00c502) 0x4689326961470a34412607242a00c502) 0x106853261610708345124871829e0c402) 0x106853261610708345124871829e0c402) 0x106853261610708345124871829e0c402) 0x11928b0e3841a2891438e0c402) 0x11928b0e3841a2891438e0c402) 0x11928b0e3841a2891438e0c402) 0x11928b083871a2891438e0c402) 0x11928b083871a2891438e0c402) 0x11928b083871a2891438e0c402)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x23431928b083841a2892c38c14d06) 0x4689326961470a34412607242a00c502) 0x4689326961470a34412607242a00c502) 0x4689326961470a34412607242a00c502) 0x106853261610708345124871829e0c402) 0x106853261610708345124871829e0c402) 0x106853261610708345124871829e0c402) 0x11928b0e3841a2891438e0c402) 0x11928b0e3841a2891438e0c402) 0x11928b0e3841a2891438e0c402) 0x11928b083871a2891438e0c402) 0x11928b083871a2891438e0c402) 0x11928b083871a2891438e0c402) 0x101f)))) trivial (by decide +kernel)

def cS22 := mk 128 53 0x606579964518943251a13664d4135c3968e583958d543548d503138c4c3128b482d18b442908a4028e0936245093420c881220c072e1c4072c18a860e18a05261430524108840a108031e0c2031c08682060860116041013e00f003a00080 0x2187fff 0x1e01ffe66662aa 0x171717171a1a1414141414141313131313131d1d1d1313131c1c1b1b1a1a1919181817171616151514141e1d1c1b1a191817161514 0x1b1b1b1b1e1e1818181818181717171717171f1f1f1515151e1e1d1d1c1c1b1b1a1a19191818171716161e1d1c1b1a191817161514
set_option maxHeartbeats 4000000 in
def c22 : Dead 128 4 true cS22 :=
  dead_of_mk (R := [cS19]) (t := (.n 40 [15,16,41,42,43,44,45,46] [] (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w 0x4502191c28c0c502)) (.w 0x4502191470e14606)) (.b (.w 0x4502191470e14606) 0x2e5b)) (.b (.b (.w 0x4502191470e14606) 0x2e59) 0x2d59)) (.b (.b (.b (.w 0x4502191468e14606) 0x4501191470e14606) 0x4501191470e14606) 0x4501191470e14606)) (.b (.b (.b (.b (.w 0x4502191468e14606) 0x4501191470e14606) 0x4501191470e14606) 0x4501191470e14606) 0x2b55)) (.b (.b (.b (.b (.b (.w 0x4502191468e14606) 0x4501191470e14606) 0x4501191470e14606) 0x4501191470e14606) 0x2b53) 0x2a53)) (.b (.b (.b (.b (.b (.b (.w (.r 0 false 0x1ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)) 0x22818c8a387123072c28c0c502) 0x22818c8a387123072c28c0c502) 0x22818c8a387123072c28c0c502) 0x22818c8a347123072c28c0c502) 0x22818c8a347123072c28c0c502) 0x22818c8a347123072c28c0c502)) (.b (.b (.b (.b (.b (.b (.b (.w (.r 0 false 0x1ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a94264888f203868c16284880e182840608080)) 0x22818c8a387123072c28c0c502) 0x22818c8a387123072c28c0c502) 0x22818c8a387123072c28c0c502) 0x22818c8a347123072c28c0c502) 0x22818c8a347123072c28c0c502) 0x22818c8a347123072c28c0c502) 0x101f)))) ⟨c19, trivial⟩ (by decide +kernel)

def cS23 := mk 128 51 0x646989a60697995c65699504d293583958e263950d5234a0d503138c4c3128b482d18b442908a4028e0936245093420c881220c072e1c4072c18a860e18a05261430524108840a108031e0c2031c08682060860116041013e00f003a00080 0x6087fff 0x1ffe66662aa 0x1a1a1a1a1a1a141414141313131313131d1d1d1313131c1c1b1b1a1a1919181817171616151514141e1d1c1b1a191817161514 0x1e1e1e1e1e1e181818181717171717171f1f1f1515151e1e1d1d1c1c1b1b1a1a19191818171716161e1d1c1b1a191817161514
set_option maxHeartbeats 4000000 in
def c23 : Dead 128 4 true cS23 :=
  dead_of_mk (R := []) (t := (.n 20 [35,36,38,39] [] (.b (.b (.b (.b (.w (.w 0x2142098a28a107862021a08600)) (.w 0x10a0c4c5182081c30a08400)) (.b (.w 0x10a0c4c5182081c30a08400) 0x1419)) (.b (.b (.w 0x10a0c4c5162081c30a08400) 0x10a104c71838b1041218600) 0x10a104c71838b1041218600)) (.b (.b (.b (.w 0x10a0c4c5162081c30a08400) 0x10a104c71838b1041218600) 0x10a104c71838b1041218600) 0x1417)))) trivial (by decide +kernel)

def cS24 := mk 128 49 0x181a5e697195a64c94504cd13583958e263950d5234a0d503138c4c3128b482d18b442908a4028e0936245093420c881220c072e1c4072c18a860e18a05261430524108840a108031e0c2031c08682060860116041013e00f003a00080 0x6087fff 0x1ffe66662aa 0x1a1a1a1a141414141313131313131d1d1d1313131c1c1b1b1a1a1919181817171616151514141e1d1c1b1a191817161514 0x1e1e1e1e181818181717171717171f1f1f1515151e1e1d1d1c1c1b1b1a1a19191818171716161e1d1c1b1a191817161514
set_option maxHeartbeats 4000000 in
def c24 : Dead 128 4 true cS24 :=
  dead_of_mk (R := []) (t := (.n 40 [15,16,41,42] [] (.b (.b (.b (.b (.w (.w 0x4502191c28c0c502)) (.w 0x4502191c28c0c502)) (.b (.w 0x4502191c28c0c502) 0x2a53)) (.b (.b (.w 0x22810c8c387123072c2880c702) 0x22810c8c387123072c2880c702) 0x22810c8c387123072c2880c702)) (.b (.b (.b (.w 0x22810c8c387123072c2880c702) 0x22810c8c387123072c2880c702) 0x22810c8c387123072c2880c702) 0x101f)))) trivial (by decide +kernel)

def cS25 := mk 128 52 0x666991a62658195e64d145c3968e583958d543548d503138c4c3128b482d18b442908a4028e0936245093420c881220c072e1c4072c18a860e18a05261430524108840a108031e0c2031c08682060860116041013e00f003a00080 0x6007fff 0x1ffe66662aa 0x1a1a1a1a1a1414141414141313131313131d1d1d1313131c1c1b1b1a1a1919181817171616151514141e1d1c1b1a191817161514 0x1e1e1e1e1e1818181818181717171717171f1f1f1515151e1e1d1d1c1c1b1b1a1a19191818171716161e1d1c1b1a191817161514
set_option maxHeartbeats 4000000 in
def c25 : Dead 128 4 true cS25 :=
  dead_of_mk (R := [cS18]) (t := (.n 20 [35,36,37,38,39,40] [0x52820b0840810504,0x52820b0840810504,0x52820b0840810504,0x52820c0840810504,0x52820c0840810504,0x52820c0840810504] (.w (.w (.n 19 [35,36,37,38,39,40] [] (.b (.b (.b (.b (.b (.b (.w (.w (.w 0x185052628c14590291107064c21c08500))) (.w (.w (.r 0 false 0x6ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)))) (.b (.w (.w (.r 0 false 0x6ed9ab466c98b05eb96ac56a94a750992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080))) 0x1319)) (.b (.b (.w (.w (.r 0 false 0x6ed9ab466c98b05eb96ac56a94a6509d2a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080))) 0x1319) 0x1319)) (.b (.b (.b (.w (.w (.r 0 false 0x6ed9ab466c98b05eb96ac56a94a5488d4274c890a03e78e9c3668c982e58a9426488901e3868b18284880e182840608080))) 0x52620c1058c10704) 0x52620c1058c10704) 0x52620c1058c10704)) (.b (.b (.b (.b (.w (.w (.r 0 false 0x6ed9ab466c98b05eb96ac56a94a44a8d4274c890a03e78e9c3668c982e58a9426488901e3868b18284880e182840608080))) 0x52620c1058c10704) 0x52620c1058c10704) 0x52620c1058c10704) 0x1317)) (.b (.b (.b (.b (.b (.w (.w (.r 0 false 0x6ed9ab466c98b05eb96ac56a94a34a914274c890a03e78e9c3668c982e58a9426488901e3868b18284880e182840608080))) 0x52620c1058c10704) 0x52620c1058c10704) 0x52620c1058c10704) 0x1317) 0x1317))))))) ⟨c18, trivial⟩ (by decide +kernel)

def cS26 := mk 128 50 0x181b5e6d71b6250d145a3960e283958d543548d503138c4c3128b482d18b442908a4028e0936245093420c881220c072e1c4072c18a860e18a05261430524108840a108031e0c2031c08682060860116041013e00f003a00080 0x8107fff 0x3c1ffe66662aa 0x171b1b1b14141414141313131313131d1d1d1313131c1c1b1b1a1a1919181817171616151514141e1d1c1b1a191817161514 0x1b1f1f1f18181818181717171717171f1f1f1515151e1e1d1d1c1c1b1b1a1a19191818171716161e1d1c1b1a191817161514
set_option maxHeartbeats 4000000 in
def c26 : Dead 128 4 true cS26 :=
  dead_of_mk (R := []) (t := (.n 26 [] [] (.w (.w (.n 19 [35,36,37,38,39,40,25,46,47,48] [0x4282931058810704,0x4282931058810704,0x4282931058810704,0x4282931060810704,0x4282931060810704,0x4282931060810704] (.b (.b (.b (.b (.w (.w (.w 0xc28493106082c4144881821e08400))) (.w (.w 0xc28493106082c4144881821e08400))) (.b (.w (.w 0xc28493106082c4144881821e08400)) 0x1b27)) (.b (.b (.w (.w 0xc28493106082c4144881821e08400)) 0x1b27) 0x1b27)) (.b (.b (.b (.w (.w 0x850f2620c10592292107865822608400)) (.w 0x850f2620c10592292107865822608400)) (.b (.w 0x850f2620c10592292107865822608400) 0x1b27)) (.b (.b (.w 0x850f2620c10592292107865822608400) 0x1b27) 0x1b27)))))))) trivial (by decide +kernel)

def cS27 := mk 128 44 0x159f547d49b506d39b4840f102a4130f3e3cb0f4c3128c223120b462c90b442908a4028e0936245093420c881220c072e1c4072c18a860e18a05261430524108840a108031e0c2031c08682060860116041013e00f003a00080 0x88019fff 0x3ffe66662aa 0x12121b1b1b131313131d1d1d1313131c1c1b1b1a1a1919181817171616151514141e1d1c1b1a191817161514 0x16161f1f1f171717171f1f1f1515151e1e1d1d1c1c1b1b1a1a19191818171716161e1d1c1b1a191817161514
set_option maxHeartbeats 4000000 in
def c27 : Dead 128 4 true cS27 :=
  dead_of_mk (R := []) (t := (.n 30 [] [] (.w (.w (.n 23 [17,18,32,33,34,39,40,41] [] (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w (.w 0x86c52e50c2858828b10a066421408f00))) (.w (.w 0x2362971860c2c5106063c20c08900))) (.b (.w (.w 0x2362971860c2c5106063c20c08900)) 0x1b2f)) (.b (.b (.w (.w 0x2362971860c2c5106063c20c08900)) 0x1b2f) 0x1b2f)) (.b (.b (.b (.w (.w 0x22e38c1c58a288106863820e08800)) (.w 0x22e38c1c58a288106863820e08800)) (.b (.w 0x22e38c1c58a288106863820e08800) 0x1b2f)) (.b (.b (.w 0x22e38c1c58a288106863820e08800) 0x1b2f) 0x1b2f))) (.b (.b (.b (.b (.w (.w 0x22e38c1c58a288106863820e08800)) (.w 0x22e38c1c58a288106863820e08800)) (.b (.w 0x22e38c1c58a288106863820e08800) 0x1b2f)) (.b (.b (.w 0x22e38c1c58a288106863820e08800) 0x1b2f) 0x1b2f)) 0x1715)) (.b (.b (.b (.b (.b (.w (.w 0x22e38c1c58a288106863820e08800)) (.w 0x22e38c1c58a288106863820e08800)) (.b (.w 0x22e38c1c58a288106863820e08800) 0x1b2f)) (.b (.b (.w 0x22e38c1c58a288106863820e08800) 0x1b2f) 0x1b2f)) 0x1715) 0x1715)) (.b (.b (.b (.b (.b (.b (.w (.w 0x22e2101060a10500)) (.w 0x22e2101060a10500)) (.b (.w 0x22e2101060a10500) 0x1b2f)) (.b (.b (.w 0x22e2101060a10500) 0x1b2f) 0x1b2f)) (.b (.b (.b (.w 0x22e2101060a10500) 0x22e2101060a10500) 0x22e2101060a10500) 0x22e2101060a10500)) (.b (.b (.b (.b (.w 0x22e2101060a10500) 0x22e2101060a10500) 0x22e2101060a10500) 0x22e2101060a10500) 0x1715)) (.b (.b (.b (.b (.b (.w 0x22e2101060a10500) 0x22e2101060a10500) 0x22e2101060a10500) 0x22e2101060a10500) 0x1715) 0x1715))) (.b (.b (.b (.b (.b (.b (.b (.w (.w 0x22e20f1058a10500)) (.w 0x22e20f1058a10500)) (.b (.w 0x22e20f1058a10500) 0x1b2f)) (.b (.b (.w 0x22e20f1058a10500) 0x1b2f) 0x1b2f)) (.b (.b (.b (.w 0x22e20f1058a10500) 0x22e20f1058a10500) 0x22e20f1058a10500) 0x22e20f1058a10500)) (.b (.b (.b (.b (.w 0x22e20f1058a10500) 0x22e20f1058a10500) 0x22e20f1058a10500) 0x22e20f1058a10500) 0x1715)) (.b (.b (.b (.b (.b (.w 0x22e20f1058a10500) 0x22e20f1058a10500) 0x22e20f1058a10500) 0x22e20f1058a10500) 0x1715) 0x1715)) 0x1709))))))) trivial (by decide +kernel)

def cS28 := mk 128 48 0x179b5c6cd965e50d145a3960e283958d543548d503138c4c3128b482d18b442908a4028e0936245093420c881220c072e1c4072c18a860e18a05261430524108840a108031e0c2031c08682060860116041013e00f003a00080 0x8107fff 0xc1ffe66662aa 0x1b1b14141414141313131313131d1d1d1313131c1c1b1b1a1a1919181817171616151514141e1d1c1b1a191817161514 0x1f1f18181818181717171717171f1f1f1515151e1e1d1d1c1c1b1b1a1a19191818171716161e1d1c1b1a191817161514
set_option maxHeartbeats 4000000 in
def c28 : Dead 128 4 true cS28 :=
  dead_of_mk (R := [cS20]) (t := (.n 26 [] [] (.w (.w (.n 47 [23,24] [] (.b (.b (.w (.w 0x45e2891838e14406)) (.w (.r 0 false 0xc98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080))) (.b (.w (.r 0 false 0xc98b05eb96ac56a94a84e992a446890a03e78e9c3668c973058a9426488901e3868c16284880e182840608080)) 0x182f))))))) ⟨c20, trivial⟩ (by decide +kernel)

def cS29 := mk 128 49 0x18195e64c945c3968e583958d543548d503138c4c3128b482d18b442908a4028e0936245093420c881220c072e1c4072c18a860e18a05261430524108840a108031e0c2031c08682060860116041013e00f003a00080 0x2007fff 0x1ffe66662aa 0x1a1a1414141414141313131313131d1d1d1313131c1c1b1b1a1a1919181817171616151514141e1d1c1b1a191817161514 0x1e1e1818181818181717171717171f1f1f1515151e1e1d1d1c1c1b1b1a1a19191818171716161e1d1c1b1a191817161514
set_option maxHeartbeats 4000000 in
def c29 : Dead 128 4 true cS29 :=
  dead_of_mk (R := [cS22]) (t := (.n 20 [35,36,37,38,39,40] [0x52820b0840810504,0x52820b0840810504,0x52820b0840810504,0x52820c0840810504,0x52820c0840810504,0x52820c0840810504] (.w (.w (.n 19 [26,35,36,37,38,39,40] [] (.b (.b (.b (.b (.b (.b (.b (.w (.w (.w 0x185052628c14590291107064c21c08500))) (.w (.w (.r 0 false 0x3466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)))) (.b (.w (.w (.r 0 false 0x3466c98b05eb96ac56a94a750992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080))) 0x1319)) (.b (.b (.w (.w (.r 0 false 0x3466c98b05eb96ac56a94a6509d2a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080))) 0x1319) 0x1319)) (.b (.b (.b (.w (.w (.r 0 false 0x3466c98b05eb96ac56a94a5488d4274c890a03e78e9c3668c982e58a9426488901e3868b18284880e182840608080))) 0x52620c1058c10704) 0x52620c1058c10704) 0x52620c1058c10704)) (.b (.b (.b (.b (.w (.w (.r 0 false 0x3466c98b05eb96ac56a94a44a8d4274c890a03e78e9c3668c982e58a9426488901e3868b18284880e182840608080))) 0x52620c1058c10704) 0x52620c1058c10704) 0x52620c1058c10704) 0x1317)) (.b (.b (.b (.b (.b (.w (.w (.r 0 false 0x3466c98b05eb96ac56a94a34a914274c890a03e78e9c3668c982e58a9426488901e3868b18284880e182840608080))) 0x52620c1058c10704) 0x52620c1058c10704) 0x52620c1058c10704) 0x1317) 0x1317)) (.b (.b (.b (.b (.b (.b (.w (.w 0x2142098a306146882031e10a04)) 0x52620c0840810504) 0x52620c0840810504) 0x52620c0840810504) 0x52620b0840810504) 0x52620b0840810504) 0x52620b0840810504))))))) ⟨c22, trivial⟩ (by decide +kernel)

def cS30 := mk 128 47 0x17195a64c94583958e263950d5234a0d503138c4c3128b482d18b442908a4028e0936245093420c881220c072e1c4072c18a860e18a05261430524108840a108031e0c2031c08682060860116041013e00f003a00080 0x2007fff 0x1ffe66662aa 0x1a1a141414141313131313131d1d1d1313131c1c1b1b1a1a1919181817171616151514141e1d1c1b1a191817161514 0x1e1e181818181717171717171f1f1f1515151e1e1d1d1c1c1b1b1a1a19191818171716161e1d1c1b1a191817161514
set_option maxHeartbeats 4000000 in
def c30 : Dead 128 4 true cS30 :=
  dead_of_mk (R := [cS24]) (t := (.n 26 [19] [] (.b (.w (.w (.w 0x11a14c8a384122872028a0c402))) (.w (.w (.n 19 [35,36,37,38,39,40] [] (.b (.b (.b (.b (.b (.b (.w (.n 20 [35,36,37,38,39,40] [0x8283131060a2c4144881431608400,0x8283131060a2c4144881431608400,0x8283131060a2c4144881431608400,0x828313146082c4144881431608400,0x828313146082c4144881431608400,0x828313146082c4144881431608400] (.w 0x828513106082c4144881431e08400))) (.r 0 false 0x305eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)) (.r 0 false 0x305eb96ac56a94a750992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)) (.r 0 false 0x305eb96ac56a94a6509d2a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)) (.r 0 false 0x305eb96ac56a94a5488d4274c890a03e78e9c3668c982e58a9426488901e3868b18284880e182840608080)) (.r 0 false 0x305eb96ac56a94a44a8d4274c890a03e78e9c3668c982e58a9426488901e3868b18284880e182840608080)) (.r 0 false 0x305eb96ac56a94a34a914274c890a03e78e9c3668c982e58a9426488901e3868b18284880e182840608080)))))))) ⟨c24, trivial⟩ (by decide +kernel)

def cS31 := mk 128 48 0x179b5c6cd965a3960e283958d543548d503138c4c3128b482d18b442908a4028e0936245093420c881220c072e1c4072c18a860e18a05261430524108840a108031e0c2031c08682060860116041013e00f003a00080 0x8007fff 0xc1ffe66662aa 0x1b1b14141414141313131313131d1d1d1313131c1c1b1b1a1a1919181817171616151514141e1d1c1b1a191817161514 0x1f1f18181818181717171717171f1f1f1515151e1e1d1d1c1c1b1b1a1a19191818171716161e1d1c1b1a191817161514
set_option maxHeartbeats 4000000 in
def c31 : Dead 128 4 true cS31 :=
  dead_of_mk (R := [cS28]) (t := (.n 20 [25,26,35,36,37,38,39,40,46,47] [] (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w 0x82820c1058a288107862821e08400)) (.w 0x82820c1058a288107862821e08400)) (.b (.w 0x82820c1058a288107862821e08400) 0x1b29)) (.b (.b (.w 0x82828c1058a286105861821608400) 0x82828c1058a286105861821608400) 0x82828c1058a286105861821608400)) (.b (.b (.b (.w 0x82828c1058a286105861821608400) 0x82828c1058a286105861821608400) 0x82828c1058a286105861821608400) 0x1419)) (.b (.b (.b (.b (.w 0x82828c1058a286105861821608400) 0x82828c1058a286105861821608400) 0x82828c1058a286105861821608400) 0x1419) 0x1419)) (.b (.b (.b (.b (.b (.w 0x82820c1458a286105861821608400) 0x82820c1458a286105861821608400) 0x82820c1458a286105861821608400) 0x2367141c60e2c5144083430e08800) 0x2367141c60e2c5144083430e08800) 0x2367141c60e2c5144083430e08800)) (.b (.b (.b (.b (.b (.b (.w 0x82820c1458a286105861821608400) 0x82820c1458a286105861821608400) 0x82820c1458a286105861821608400) 0x2367141c60e2c5144083430e08800) 0x2367141c60e2c5144083430e08800) 0x2367141c60e2c5144083430e08800) 0x1417)) (.b (.b (.b (.b (.b (.b (.b (.w 0x82820c1458a286105861821608400) 0x82820c1458a286105861821608400) 0x82820c1458a286105861821608400) 0x2367141c60e2c5144083430e08800) 0x2367141c60e2c5144083430e08800) 0x2367141c60e2c5144083430e08800) 0x1417) 0x1417)) (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x836414106082c5146862021e08400) (.r 0 false 0x5eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)) (.r 0 false 0x5cbd6ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)) 0x4367142c6082c4145881420a08400) 0x4367142c6082c4145881420a08400) 0x4367142c6082c4145881420a08400) 0x436714106162c4145881420a08400) 0x436714106162c4145881420a08400) 0x436714106162c4145881420a08400)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x836414106082c5146862021e08400) (.r 0 false 0x5eb96ac56a94a84e992a446890a03e78e9c3664d182e58a9426488901e3868c16284880e182840608080)) (.r 0 false 0x5cbd6ac56a94a84e992a446890a03e78e9c3664d182e58a9426488901e3868c16284880e182840608080)) 0x4367142c6082c4145881420a08400) 0x4367142c6082c4145881420a08400) 0x4367142c6082c4145881420a08400) 0x436714106162c4145881420a08400) 0x436714106162c4145881420a08400) 0x436714106162c4145881420a08400) 0x1411)))) ⟨c28, trivial⟩ (by decide +kernel)

def cS32 := mk 128 42 0x526d41b4e6d30f3e3cb0f4c3128c223120b462c90b442908a4028e0936245093420c881220c072e1c4072c18a860e18a05261430524108840a108031e0c2031c08682060860116041013e00f003a00080 0x8009fff 0x3ffe66662aa 0x1b1b1b131313131d1d1d1313131c1c1b1b1a1a1919181817171616151514141e1d1c1b1a191817161514 0x1f1f1f171717171f1f1f1515151e1e1d1d1c1c1b1b1a1a19191818171716161e1d1c1b1a191817161514
set_option maxHeartbeats 4000000 in
def c32 : Dead 128 4 true cS32 :=
  dead_of_mk (R := [cS27]) (t := (.n 31 [] [] (.w (.w (.n 16 [21,29,30,35,36,37] [] (.b (.b (.b (.b (.b (.b (.w (.w (.w 0x1080c306162881831610700))) (.w (.w 0xc6c62030c3058c28f10a066c20c08f00))) (.b (.w (.w 0x22028f1458810400)) (.w 0x22028f1458810400))) (.b (.b (.w (.w 0x22028f1458810400)) (.w 0x22028f1458810400)) 0x1017)) (.b (.b (.b (.w (.w 0x22020f1058a10500)) (.w 0x22020f1058a10500)) (.b (.w 0x42030c1030e10500) 0x22030c18588289106064420c08b00)) (.b (.b (.w 0x42030c1030e10500) 0x22030c18588289106064420c08b00) 0x1017))) (.b (.b (.b (.b (.w (.w 0x22020f1058a10500)) (.w 0x22020f1058a10500)) (.b (.w 0x42030c1030e10500) 0x22030c18588289106064420c08b00)) (.b (.b (.w 0x42030c1030e10500) 0x22030c18588289106064420c08b00) 0x1017)) 0x1001)) (.b (.b (.b (.b (.b (.w (.w 0x86c52020c1058828b107063c21408b00)) (.w 0x1080e304104862020e08600)) (.b (.w 0x22028f1458810400) 0x22028f1458810400)) (.b (.b (.w 0x22028f1458810400) 0x22028f1458810400) 0x1017)) (.b (.b (.b (.w 0x22020f1058a10500) 0x22020f1058a10500) (.r 0 false 0x56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)) (.r 0 false 0x56a94a84e992a348890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080))) (.b (.b (.b (.b (.w 0x22020f1058a10500) 0x22020f1058a10500) (.r 0 false 0x56a94a84e992a446890a03e74f1c3668c982e58a9426488901e3868c16284880e182840608080)) (.r 0 false 0x56a94a84e992a348890a03e74f1c3668c982e58a9426488901e3868c16284880e182840608080)) 0x1001)))))))) ⟨c27, trivial⟩ (by decide +kernel)

def cS33 := mk 128 46 0x5a3960e283958d543548d503138c4c3128b482d18b442908a4028e0936245093420c881220c072e1c4072c18a860e18a05261430524108840a108031e0c2031c08682060860116041013e00f003a00080 0x7fff 0x1ffe66662aa 0x14141414141313131313131d1d1d1313131c1c1b1b1a1a1919181817171616151514141e1d1c1b1a191817161514 0x18181818181717171717171f1f1f1515151e1e1d1d1c1c1b1b1a1a19191818171716161e1d1c1b1a191817161514
set_option maxHeartbeats 4000000 in
def c33 : Dead 128 4 true cS33 :=
  dead_of_mk (R := [cS26, cS31]) (t := (.n 27 [21,22] [] (.b (.b (.w (.w (.w (.n 20 [25,26,35,36,37,38,39,40,46,47,48] [] (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w 0x82820c1058a288107862821e08400)) (.w 0x82820c1058a288107862821e08400)) (.b (.w 0x82820c1058a288107862821e08400) 0x1b29)) (.b (.b (.w 0x82820c1058a288107862821e08400) 0x1b29) 0x1b29)) (.b (.b (.b (.w 0x82828c1058a286105861821608400) 0x82828c1058a286105861821608400) 0x82828c1058a286105861821608400) 0x82828c1058a286105861821608400)) (.b (.b (.b (.b (.w 0x82828c1058a286105861821608400) 0x82828c1058a286105861821608400) 0x82828c1058a286105861821608400) 0x82828c1058a286105861821608400) 0x1419)) (.b (.b (.b (.b (.b (.w 0x82828c1058a286105861821608400) 0x82828c1058a286105861821608400) 0x82828c1058a286105861821608400) 0x82828c1058a286105861821608400) 0x1419) 0x1419)) (.b (.b (.b (.b (.b (.b (.w 0x82820c1458a286105861821608400) 0x82820c1458a286105861821608400) 0x82820c1458a286105861821608400) 0x82820c1458a286105861821608400) 0x86cf2820c1058828b107061421408b00) 0x86cf2820c1058828b107061421408b00) 0x86cf2820c1058828b107061421408b00)) (.b (.b (.b (.b (.b (.b (.b (.w 0x82820c1458a286105861821608400) 0x82820c1458a286105861821608400) 0x82820c1458a286105861821608400) 0x82820c1458a286105861821608400) 0x86cf2820c1058828b107061421408b00) 0x86cf2820c1058828b107061421408b00) 0x86cf2820c1058828b107061421408b00) 0x1417)) (.b (.b (.b (.b (.b (.b (.b (.b (.w 0x82820c1458a286105861821608400) 0x82820c1458a286105861821608400) 0x82820c1458a286105861821608400) 0x82820c1458a286105861821608400) 0x86cf2820c1058828b107061421408b00) 0x86cf2820c1058828b107061421408b00) 0x86cf2820c1058828b107061421408b00) 0x1417) 0x1417)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w (.r 0 false 0x18b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)) 0x8366941460a2c5144061c21c08500) 0x8366941460a2c5144061c21c08500) 0x8366941460a2c5144061c21c08500) 0x4367142c6082c4145881420a08400) 0x4367142c6082c4145881420a08400) 0x4367142c6082c4145881420a08400) 0x436714106162c4145881420a08400) 0x436714106162c4145881420a08400) 0x436714106162c4145881420a08400)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w (.r 0 false 0x18b05eb96ac56a94a84e992a446890a03e78e9c3664d182e58a9426488901e3868c16284880e182840608080)) 0x8366941460a2c5144061c21c08500) 0x8366941460a2c5144061c21c08500) 0x8366941460a2c5144061c21c08500) 0x4367142c6082c4145881420a08400) 0x4367142c6082c4145881420a08400) 0x4367142c6082c4145881420a08400) 0x436714106162c4145881420a08400) 0x436714106162c4145881420a08400) 0x436714106162c4145881420a08400) 0x1411)))))) (.w (.w (.r 1 false 0x5eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)))) (.b (.w (.w (.r 1 false 0x5eb96ac56a94a84e992a446890a03e78e9c3668c982e54b1426488901e3868c16284880e182840608080))) 0x1b0d)))) ⟨c26, c31, trivial⟩ (by decide +kernel)

def cS34 := mk 128 43 0x150d5234a0d503138c4c3128b482d18b442908a4028e0936245093420c881220c072e1c4072c18a860e18a05261430524108840a108031e0c2031c08682060860116041013e00f003a00080 0x3fff 0x1ffe66662aa 0x14141313131313131d1d1d1313131c1c1b1b1a1a1919181817171616151514141e1d1c1b1a191817161514 0x18181717171717171f1f1f1515151e1e1d1d1c1c1b1b1a1a19191818171716161e1d1c1b1a191817161514
set_option maxHeartbeats 4000000 in
def c34 : Dead 128 4 true cS34 :=
  dead_of_mk (R := [cS33, cS23, cS30]) (t := (.n 14 [19] [] (.b (.w (.w (.w (.r 0 false 0x15295ab15a84e992a446890a03e78e9c3668c982e58a9426488901e3470c16284880e182840608080)))) (.w (.w (.n 25 [19,20] [] (.b (.b (.w (.w (.w (.n 26 [19,20] [] (.b (.b (.w (.w (.w (.n 19 [35,36,37,38,39,40] [] (.b (.b (.b (.b (.b (.b (.w (.w 0x82620c1058a288107862821e08400)) (.w 0x82628c1058a286105861821608400)) (.b (.w 0x82628c1058a286105861821608400) 0x1319)) (.b (.b (.w 0x82628c1058a286105861821608400) 0x1319) 0x1319)) (.b (.b (.b (.w 0x82620c1458a286105861821608400) (.r 1 false 0xc98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)) (.r 1 false 0xc98b05eb96ac56a94a750992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)) (.r 1 false 0xc98b05eb96ac56a94a6509d2a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080))) (.b (.b (.b (.b (.w 0x82620c1458a286105861821608400) (.r 1 false 0xc98b05eb96ac56a94a84e9922546890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)) (.r 1 false 0xc98b05eb96ac56a94a7509922546890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)) (.r 1 false 0xc98b05eb96ac56a94a6509d22546890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)) 0x1317)) (.b (.b (.b (.b (.b (.w 0x82620c1458a286105861821608400) (.r 1 false 0xc98b05eb96ac56a94a84e991a548890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)) (.r 1 false 0xc98b05eb96ac56a94a750991a548890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)) (.r 1 false 0xc98b05eb96ac56a94a6509d1a548890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)) 0x1317) 0x1317)))))) (.w (.w 0x21a14c8c385123072c2880c702))) (.b (.w (.w 0x21a14c8c345123072c2880c702)) 0x1427)))))) (.w (.w (.r 2 false 0xb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)))) (.b (.w (.w (.r 2 false 0xb96aa52b15a84e992a446890a03e78e9c3668c982e58a9328488901e3470c16284880e182840608080))) 0x1427)))))))) ⟨c33, c23, c30, trivial⟩ (by decide +kernel)

def cS35 := mk 128 40 0x4e3130c243128b482d18b442908a4028e0936245093420c881220c072e1c4072c18a860e18a05261430524108840a108031e0c2031c08682060860116041013e00f003a00080 0x1fff 0xffe66662aa 0x13131313131d1d1d1313131c1c1b1b1a1a1919181817171616151514141e1d1c1b1a191817161514 0x17171717171f1f1f1515151e1e1d1d1c1c1b1b1a1a19191818171716161e1d1c1b1a191817161514
set_option maxHeartbeats 4000000 in
def c35 : Dead 128 4 true cS35 :=
  dead_of_mk (R := []) (t := (.n 27 [21,22] [] (.b (.b (.w (.w (.w (.n 28 [21,22] [] (.b (.b (.w (.w (.w 0x87043670c2c58828f10a066421c08b00))) (.w (.w 0x43829b1c6082c5143082c31410504))) (.b (.w (.w 0x43829b1c6082c5143082c31410504)) 0x1c0d)))))) (.w (.w 0x23648c1858a288106863821208600))) (.b (.w (.w 0x23648c1858a288106863821208600)) 0x1b0d)))) trivial (by decide +kernel)

def cS36 := mk 128 37 0x120b462c90b442908a4028e0936245093420c881220c072e1c4072c18a860e18a05261430524108840a108031e0c2031c08682060860116041013e00f003a00080 0xfff 0x1fe66662aa 0x13131d1d1d1313131c1c1b1b1a1a1919181817171616151514141e1d1c1b1a191817161514 0x17171f1f1f1515151e1e1d1d1c1c1b1b1a1a19191818171716161e1d1c1b1a191817161514
set_option maxHeartbeats 4000000 in
def c36 : Dead 128 4 true cS36 :=
  dead_of_mk (R := [cS35, cS32]) (t := (.n 12 [17] [] (.b (.w (.w (.w (.r 0 false 0x488d3a64a890a03e78e9c3668c982e58a9426488901e3868b18284880e182840608080)))) (.w (.w (.n 27 [21,22] [] (.b (.b (.w (.w (.w (.n 15 [21,22,29,30,31,35,36,37,38] [] (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w (.w 0x1078c306162881831610700))) (.w (.w 0xc6c61e30c3058c28f10a066c20c08f00))) (.b (.w (.w 0xc6c61e30c3058c28f10a066c20c08f00)) 0xf19)) (.b (.b (.w (.w 0xc6c61e60c1858c28f10a066c20c08f00)) (.w 0xc6c71e60c3058c28f10a066c21809500)) (.b (.w 0xc6c71e60c3058c28f10a066c21809500) 0xf19))) (.b (.b (.b (.w (.w 0xc6c61e60c1858c28f10a066c20c08f00)) (.w 0xc6c71e60c3058c28f10a066c21809500)) (.b (.w 0xc6c71e60c3058c28f10a066c21809500) 0xf19)) 0xf17)) (.b (.b (.b (.b (.w (.w 0x41e20c1058e10700)) (.w 0x41e30b1030e10500)) (.b (.w 0x41e30b1030e10500) 0xf19)) (.b (.b (.w 0x41e30c1030e10500) 0x21e30c18588289106064420c08b00) 0x21e30c18588289106064420c08b00)) (.b (.b (.b (.w 0x41e30c1030e10500) 0x21e30c18588289106064420c08b00) 0x21e30c18588289106064420c08b00) 0xf17))) (.b (.b (.b (.b (.b (.w (.w 0x41e20c1058e10700)) (.w 0x41e30b1030e10500)) (.b (.w 0x41e30b1030e10500) 0xf19)) (.b (.b (.w 0x41e30c1030e10500) 0x21e30c18588289106064420c08b00) 0x21e30c18588289106064420c08b00)) (.b (.b (.b (.w 0x41e30c1030e10500) 0x21e30c18588289106064420c08b00) 0x21e30c18588289106064420c08b00) 0xf17)) 0xf01)) (.b (.b (.b (.b (.b (.b (.w (.w 0x41e20c1058e10700)) (.w 0x41e30b1030e10500)) (.b (.w 0x41e30b1030e10500) 0xf19)) (.b (.b (.w 0x41e30c1030e10500) 0x21e30c18588289106064420c08b00) 0x21e30c18588289106064420c08b00)) (.b (.b (.b (.w 0x41e30c1030e10500) 0x21e30c18588289106064420c08b00) 0x21e30c18588289106064420c08b00) 0xf17)) 0xf01) 0xf01)) (.b (.b (.b (.b (.b (.b (.b (.w (.w 0x86c51e20c1058828b107063c21408b00)) (.w 0x1078e304104862020e08600)) (.b (.w 0x1078e304104862020e08600) 0xf19)) (.b (.b (.w 0x1078e2c4104862020e08600) 0x1078a305161081c30c10400) 0x1078a305161081c30c10400)) (.b (.b (.b (.w 0x1078e2c4104862020e08600) 0x1078a305161081c30c10400) 0x1078a305161081c30c10400) 0xf17)) (.b (.b (.b (.b (.w 0x41e20c1058e10700) (.r 1 false 0x14a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)) (.r 1 false 0x14a84e9532446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)) (.r 1 false 0x14a84e911a64a890a03e78e9c3668c982e58a9426449101e3868b18284880e182840608080)) (.r 1 false 0x14a84e8d2264a890a03e78e9c3668c982e58a9426449101e3868b18284880e182840608080))) (.b (.b (.b (.b (.b (.w 0x41e20c1058e10700) (.r 1 false 0x14a84e992a446890a03c7ce9c3668c982e58a9426488901e3868c16284880e182840608080)) (.r 1 false 0x14a84e9532446890a03c7ce9c3668c982e58a9426488901e3868c16284880e182840608080)) (.r 1 false 0x14a84e911a64a890a03c7ce9c3668c982e58a9426449101e3868b18284880e182840608080)) (.r 1 false 0x14a84e8d2264a890a03c7ce9c3668c982e58a9426449101e3868b18284880e182840608080)) 0xf01)) (.b (.b (.b (.b (.b (.b (.w 0x41e20c1058e10700) (.r 1 false 0x14a84e992a446890a03a7cf1c3668c982e58a9426488901e3868c16284880e182840608080)) (.r 1 false 0x14a84e9532446890a03a7cf1c3668c982e58a9426488901e3868c16284880e182840608080)) (.r 1 false 0x14a84e911a64a890a03a7cf1c3668c982e58a9426449101e3868b18284880e182840608080)) (.r 1 false 0x14a84e8d2264a890a03a7cf1c3668c982e58a9426449101e3868b18284880e182840608080)) 0xf01) 0xf01))) (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w 0x86c51e20c1058828b107063c21408b00)) (.w 0x1078e304104862020e08600)) (.b (.w 0x1078e304104862020e08600) 0xf19)) (.b (.b (.w 0x1078e2c4104862020e08600) 0x1078a305161081c30c10400) 0x1078a305161081c30c10400)) (.b (.b (.b (.w 0x1078e2c4104862020e08600) 0x1078a305161081c30c10400) 0x1078a305161081c30c10400) 0xf17)) (.b (.b (.b (.b (.w 0x41e20c1058e10700) (.r 1 false 0x14a84e992a446890a03e78e9c3668c982e54b1426488901e3868c16284880e182840608080)) (.r 1 false 0x14a84e9532446890a03e78e9c3668c982e54b1426488901e3868c16284880e182840608080)) (.r 1 false 0x14a84e911a64a890a03e78e9c3668c982e54b1426449101e3868b18284880e182840608080)) (.r 1 false 0x14a84e8d2264a890a03e78e9c3668c982e54b1426449101e3868b18284880e182840608080))) (.b (.b (.b (.b (.b (.w 0x41e20c1058e10700) (.r 1 false 0x14a84e992a446890a03c7ce9c3668c982e54b1426488901e3868c16284880e182840608080)) (.r 1 false 0x14a84e9532446890a03c7ce9c3668c982e54b1426488901e3868c16284880e182840608080)) (.r 1 false 0x14a84e911a64a890a03c7ce9c3668c982e54b1426449101e3868b18284880e182840608080)) (.r 1 false 0x14a84e8d2264a890a03c7ce9c3668c982e54b1426449101e3868b18284880e182840608080)) 0xf01)) (.b (.b (.b (.b (.b (.b (.w 0x41e20c1058e10700) (.r 1 false 0x14a84e992a446890a03a7cf1c3668c982e54b1426488901e3868c16284880e182840608080)) (.r 1 false 0x14a84e9532446890a03a7cf1c3668c982e54b1426488901e3868c16284880e182840608080)) (.r 1 false 0x14a84e911a64a890a03a7cf1c3668c982e54b1426449101e3868b18284880e182840608080)) (.r 1 false 0x14a84e8d2264a890a03a7cf1c3668c982e54b1426449101e3868b18284880e182840608080)) 0xf01) 0xf01)) 0xf0d)))))) (.w (.w 0x23638c1c58a288106863820e08800))) (.b (.w (.w 0x23638c1c58a288106863820e08800)) 0x1b0d)))))))) ⟨c35, c32, trivial⟩ (by decide +kernel)

def cS37 := mk 128 11 0x1424488101c3860c14284080c1820404080 0 0x2aa 0x1e1d1c1b1a191817161514 0x1e1d1c1b1a191817161514
set_option maxHeartbeats 4000000 in
def c37 : Dead 128 4 true cS37 :=
  dead_of_mk (R := [cS17, cS15, cS16, cS21, cS25, cS29, cS33, cS34, cS35, cS36]) (t := (.n 1 [] [] (.w (.w (.n 2 [] [] (.w (.w (.n 3 [] [] (.w (.w (.n 4 [] [] (.w (.w (.n 5 [] [] (.w (.w (.n 6 [] [] (.w (.w (.n 7 [] [] (.w (.w (.n 8 [] [] (.w (.w (.n 9 [] [] (.w (.w (.n 0 [] [] (.w (.w (.w (.n 10 [] [] (.w (.w (.w (.n 11 [17,18] [] (.b (.b (.w (.w (.w (.n 12 [17,18] [] (.b (.b (.w (.w (.w (.n 13 [19,20] [] (.b (.b (.w (.w (.w (.n 14 [19,20] [] (.b (.b (.w (.w (.w (.n 25 [19,20] [] (.b (.b (.w (.w (.w (.n 26 [19,20] [] (.b (.b (.w (.w (.w (.n 27 [21,22] [] (.b (.b (.w (.w (.w (.n 28 [21,22] [] (.b (.b (.w (.w (.w (.n 19 [35,36,37,38,39,40,53,54,55,56,57,58] [] (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w (.w (.r 0 false 0x1ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)))) (.w (.w (.r 1 false 0x3c76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)))) (.b (.w (.w (.r 1 false 0x3c76e5d386ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080))) 0x1c27)) (.b (.b (.w (.w (.r 1 false 0x3c76e1d396ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080))) 0x1c27) 0x1c27)) (.b (.b (.b (.w (.w (.r 1 false 0x3c76ddb3574e5c3466c98b05eb96ac56a94a84e992a446890a03e78e9b3868c982e58a9426488901e3868c16284880e182840608080))) 0x43821b1498e2060c) 0x43821b1498e2060c) 0x43821b1498e2060c)) (.b (.b (.b (.b (.w (.w (.r 1 false 0x3c76d9bb574e5c3466c98b05eb96ac56a94a84e992a446890a03e78e9b3868c982e58a9426488901e3868c16284880e182840608080))) 0x43821b1498e2060c) 0x43821b1498e2060c) 0x43821b1498e2060c) 0x1b27)) (.b (.b (.b (.b (.b (.w (.w (.r 1 false 0x3c76d5bb674e5c3466c98b05eb96ac56a94a84e992a446890a03e78e9b3868c982e58a9426488901e3868c16284880e182840608080))) 0x43821b1498e2060c) 0x43821b1498e2060c) 0x43821b1498e2060c) 0x1b27) 0x1b27)) (.b (.b (.b (.b (.b (.b (.w (.w (.r 2 false 0x3c76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080))) 0x4382930860a2040c) 0x4382930860a2040c) 0x4382930860a2040c) 0x4362930860a2040c) 0x4362930860a2040c) 0x4362930860a2040c)) (.b (.b (.b (.b (.b (.b (.b (.w (.w (.r 2 false 0x3c76e9cb86ed9ab466c98b05eb96ac56a94a750992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080))) 0x4382930860a2040c) 0x4382930860a2040c) 0x4382930860a2040c) 0x4362930860a2040c) 0x4362930860a2040c) 0x4362930860a2040c) 0x1319)) (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w (.r 2 false 0x3c76e9cb86ed9ab466c98b05eb96ac56a94a6509d2a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080))) 0x4382930860a2040c) 0x4382930860a2040c) 0x4382930860a2040c) 0x4362930860a2040c) 0x4362930860a2040c) 0x4362930860a2040c) 0x1319) 0x1319)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w (.r 2 false 0x3c76e9cb86ed9ab466c98b05eb96ac56a94a5488d4274c890a03e78e9c3668c982e58a9426488901e3868b18284880e182840608080))) 0x4382930858a2040c) 0x4382930858a2040c) 0x4382930858a2040c) 0x4362930858a2040c) 0x4362930858a2040c) 0x4362930858a2040c) 0x52620c1058c10704) 0x52620c1058c10704) 0x52620c1058c10704)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w (.r 2 false 0x3c76e9cb86ed9ab466c98b05eb96ac56a94a44a8d4274c890a03e78e9c3668c982e58a9426488901e3868b18284880e182840608080))) 0x4382930858a2040c) 0x4382930858a2040c) 0x4382930858a2040c) 0x4362930858a2040c) 0x4362930858a2040c) 0x4362930858a2040c) 0x52620c1058c10704) 0x52620c1058c10704) 0x52620c1058c10704) 0x1317)) (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.w (.w (.r 2 false 0x3c76e9cb86ed9ab466c98b05eb96ac56a94a34a914274c890a03e78e9c3668c982e58a9426488901e3868b18284880e182840608080))) 0x4382930858a2040c) 0x4382930858a2040c) 0x4382930858a2040c) 0x4362930858a2040c) 0x4362930858a2040c) 0x4362930858a2040c) 0x52620c1058c10704) 0x52620c1058c10704) 0x52620c1058c10704) 0x1317) 0x1317)))))) (.w (.w 0x187093620c1059228c10a864021e08400))) (.b (.w (.w 0x187093620c1059228c10a864021e08400)) 0x1c0d)))))) (.w (.w (.r 3 false 0xd9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)))) (.b (.w (.w (.r 3 false 0xd9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e54b1426488901e3868c16284880e182840608080))) 0x1b0d)))))) (.w (.w (.r 4 false 0x66c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)))) (.b (.w (.w (.r 4 false 0x66c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9328488901e3868c16284880e182840608080))) 0x1427)))))) (.w (.w (.r 5 false 0x305eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)))) (.b (.w (.w (.r 5 false 0x305eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9328488901e3868c16284880e182840608080))) 0x1427)))))) (.w (.w (.r 6 false 0x16ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)))) (.b (.w (.w (.r 6 false 0x16ac56a94a84e992a446890a03e78e9c3668c982e58a9328488901e3868c16284880e182840608080))) 0x1427)))))) (.w (.w (.r 7 false 0xa94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)))) (.b (.w (.w (.r 7 false 0xa94a84e992a446890a03e78e9c3668c982e58a9328488901e3868c16284880e182840608080))) 0x1427)))))) (.w (.w (.r 8 false 0x4e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)))) (.b (.w (.w (.r 8 false 0x4e992a446890a03e78e9c3668c982e58a9426449101e3868c16284880e182840608080))) 0xc09)))))) (.w (.w (.r 9 false 0x2446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)))) (.b (.w (.w (.r 9 false 0x2446890a03e78e9c3668c982e58a9426449101e3868c16284880e182840608080))) 0xb09))))))))))))))))))))))))))))))))))))))) ⟨c17, c15, c16, c21, c25, c29, c33, c34, c35, c36, trivial⟩ (by decide +kernel)

end Med

theorem OMA.disproof : ¬ (type_of% @OMA.S_bipartite_degree_four_median_eigenvalues_near_sqrt_two.main) :=
  Med.not_main Med.a166 Med.b73 Med.c37
