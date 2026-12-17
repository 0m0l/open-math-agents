import OMAStatements.S_oeis_a288427

namespace OMA.S_oeis_a288427

open Filter Topology





/-! ### One pass -/

/-- Induction along the cases of `step`. -/
theorem α1 {P : List ℕ → Prop} (h0 : P []) (h00 : ∀ l, P l → P (0 :: 0 :: l))
    (h10 : ∀ l, P l → P (1 :: 0 :: l)) (hz : P [0]) (ho : P [1])
    (hzy : ∀ y l, P ((y + 1) :: l) → P (0 :: (y + 1) :: l))
    (hoy : ∀ y l, P ((y + 1) :: l) → P (1 :: (y + 1) :: l))
    (hx : ∀ x l, P l → P ((x + 2) :: l)) : ∀ u, P u := by
  have key : ∀ n, ∀ u : List ℕ, u.length ≤ n → P u := by
    intro n
    induction n with
    | zero =>
      intro u hu
      cases u with
      | nil => exact h0
      | cons x l => simp at hu
    | succ n ih =>
      intro u hu
      rcases u with _ | ⟨x, l⟩
      · exact h0
      · simp only [List.length_cons] at hu
        rcases x with _ | _ | x
        · rcases l with _ | ⟨y, l⟩
          · exact hz
          · rcases y with _ | y
            · exact h00 l (ih l (by simp at hu; omega))
            · exact hzy y l (ih _ (by simpa using hu))
        · rcases l with _ | ⟨y, l⟩
          · exact ho
          · rcases y with _ | y
            · exact h10 l (ih l (by simp at hu; omega))
            · exact hoy y l (ih _ (by simpa using hu))
        · exact hx x l (ih l (by omega))
  exact fun u => key u.length u le_rfl

/-- No rule reads a letter 1 as its second letter, so the pass restarts at every letter 1. -/
lemma β1 (u : List ℕ) : ∀ w, step (u ++ 1 :: w) = step u ++ step (1 :: w) := by
  refine α1 (P := fun u => ∀ w, step (u ++ 1 :: w) = step u ++ step (1 :: w))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ u
  · intro w
    rfl
  · intro l ih w
    show 0 :: 1 :: 0 :: 1 :: step (l ++ 1 :: w) = 0 :: 1 :: 0 :: 1 :: step l ++ step (1 :: w)
    rw [ih]
    rfl
  · intro l ih w
    show 1 :: 0 :: 0 :: step (l ++ 1 :: w) = 1 :: 0 :: 0 :: step l ++ step (1 :: w)
    rw [ih]
    rfl
  · intro w
    rfl
  · intro w
    rfl
  · intro y l ih w
    show 0 :: step ((y + 1) :: l ++ 1 :: w) = 0 :: step ((y + 1) :: l) ++ step (1 :: w)
    rw [ih]
    rfl
  · intro y l ih w
    show 1 :: step ((y + 1) :: l ++ 1 :: w) = 1 :: step ((y + 1) :: l) ++ step (1 :: w)
    rw [ih]
    rfl
  · intro x l ih w
    show (x + 2) :: step (l ++ 1 :: w) = (x + 2) :: step l ++ step (1 :: w)
    rw [ih]
    rfl

/-! ### Tokens -/

/-- The token k is the word 1 0^k. -/
def γ1 (k : ℕ) : List ℕ := 1 :: List.replicate k 0

/-- The word of a list of tokens. -/
def δ1 (s : List ℕ) : List ℕ := s.flatMap γ1

/-- The images of the tokens: 1 -> 1, 10 -> 100, 100 -> 1000, 1000 -> 1000.10.1. -/
def ε1 : ℕ → List ℕ
  | 0 => [0]
  | 1 => [2]
  | 2 => [3]
  | _ => [3, 1, 0]

/-- The token morphism. -/
def ζ1 (s : List ℕ) : List ℕ := s.flatMap ε1

/-- All tokens are 0, 1, 2 or 3. -/
def η1 (s : List ℕ) : Prop := ∀ k ∈ s, k ≤ 3

lemma θ1 (k : ℕ) (s : List ℕ) : δ1 (k :: s) = γ1 k ++ δ1 s := by
  simp [δ1]

lemma ι1 (u v : List ℕ) : δ1 (u ++ v) = δ1 u ++ δ1 v := by
  simp [δ1]

lemma κ1 (k : ℕ) (s : List ℕ) : ζ1 (k :: s) = ε1 k ++ ζ1 s := by
  simp [ζ1]

lemma μ1 (u v : List ℕ) : ζ1 (u ++ v) = ζ1 u ++ ζ1 v := by
  simp [ζ1]

lemma ν1 (k : ℕ) : ζ1 [k] = ε1 k := by
  simp [ζ1]

lemma ξ1 (k : ℕ) : η1 (ε1 k) := by
  intro x hx
  rcases k with _ | _ | _ | k <;> simp [ε1] at hx <;> omega

lemma ο1 (s : List ℕ) : η1 (ζ1 s) := by
  intro x hx
  simp only [ζ1, List.mem_flatMap] at hx
  obtain ⟨k, -, hk⟩ := hx
  exact ξ1 k x hk

lemma π1 {k : ℕ} {s : List ℕ} (h : η1 (k :: s)) : k ≤ 3 ∧ η1 s :=
  ⟨h k (by simp), fun x hx => h x (by simp [hx])⟩

lemma ρ1 (u s : List ℕ) : step (u ++ δ1 s) = step u ++ step (δ1 s) := by
  rcases s with _ | ⟨j, s⟩
  · rw [show δ1 [] = [] from rfl, List.append_nil, show step [] = [] from rfl,
      List.append_nil]
  · rw [θ1, show γ1 j ++ δ1 s = 1 :: (List.replicate j 0 ++ δ1 s) from rfl,
      β1]

lemma σ1 (k : ℕ) (hk : k ≤ 3) : step (γ1 k) = δ1 (ε1 k) := by
  interval_cases k <;> rfl

lemma τ1 (s : List ℕ) (hs : η1 s) : step (δ1 s) = δ1 (ζ1 s) := by
  induction s with
  | nil => rfl
  | cons k s ih =>
    obtain ⟨hk, hs'⟩ := π1 hs
    rw [θ1, κ1, ι1, ρ1, σ1 k hk, ih hs']

lemma υ1 (n : ℕ) (u v : List ℕ) : ζ1^[n] (u ++ v) = ζ1^[n] u ++ ζ1^[n] v := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, μ1, ih]

lemma φ1 (n : ℕ) (s : List ℕ) (hs : η1 s) : η1 (ζ1^[n] s) := by
  cases n with
  | zero => exact hs
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact ο1 _

lemma χ1 : η1 [1, 0] := by
  intro x hx
  simp at hx
  omega

lemma ψ1 : η1 [3] := by
  intro x hx
  simp at hx
  omega

lemma ω1 (s : List ℕ) (hs : s ≠ []) : 1 ≤ (δ1 s).length := by
  rcases s with _ | ⟨k, s⟩
  · exact absurd rfl hs
  · rw [θ1, List.length_append]
    simp [γ1]
    omega

lemma α2 (k : ℕ) : ε1 k ≠ [] := by
  rcases k with _ | _ | _ | k <;> simp [ε1]

lemma β2 (s : List ℕ) (hs : s ≠ []) : ζ1 s ≠ [] := by
  rcases s with _ | ⟨k, s⟩
  · exact absurd rfl hs
  · rw [κ1]
    intro h
    exact α2 k (List.append_eq_nil_iff.mp h).1

lemma γ2 (n : ℕ) (s : List ℕ) (hs : s ≠ []) : ζ1^[n] s ≠ [] := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (β2 s hs)

lemma δ2 (n : ℕ) : ζ1^[n] [] = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

/-! ### The fixed point -/

/-- Iterate n + 1 is 0 followed by the tokens ζ1^n(1 0). -/
lemma ε2 (n : ℕ) : iter (n + 1) = 0 :: δ1 (ζ1^[n] [1, 0]) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show iter (n + 1 + 1) = step (iter (n + 1)) from rfl, ih,
      show 0 :: δ1 (ζ1^[n] [1, 0]) = [0] ++ δ1 (ζ1^[n] [1, 0]) from rfl, ρ1,
      τ1 _ (φ1 n _ χ1), Function.iterate_succ_apply']
    rfl

/-- Y n: the word of the tokens ζ1^n(1). -/
def Y (n : ℕ) : List ℕ := δ1 (ζ1^[n] [1])

lemma ζ2 (n : ℕ) : ζ1^[n] [0] = [0] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ν1]; exact ih

lemma η2 (n : ℕ) : ζ1^[n + 2] [1] = ζ1^[n] [3] := by
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ν1]
  rfl

lemma θ2 (n : ℕ) : ζ1^[n + 1] [3] = ζ1^[n] [3] ++ ζ1^[n] [1, 0] := by
  rw [Function.iterate_succ_apply, ν1, show ε1 3 = [3] ++ [1, 0] from rfl,
    υ1]

/-- The σ2 prefix: 0 followed by Y n. -/
def P (n : ℕ) : List ℕ := 0 :: Y n

lemma ι2 (n : ℕ) : (P n).length = (Y n).length + 1 := by
  simp [P]

/-- Iterate n + 1 is 0 Y_n 1. -/
lemma κ2 (n : ℕ) : iter (n + 1) = P n ++ [1] := by
  rw [ε2, show ([1, 0] : List ℕ) = [1] ++ [0] from rfl, υ1, ι1,
    ζ2]
  rfl

lemma μ2 (n : ℕ) : Y n <+: Y (n + 1) := by
  rcases n with _ | _ | n
  · exact ⟨[0], rfl⟩
  · exact ⟨[0], rfl⟩
  · unfold Y
    rw [η2 n, show n + 2 + 1 = n + 1 + 2 from rfl, η2 (n + 1),
      θ2, ι1]
    exact List.prefix_append _ _

lemma ν2 {m n : ℕ} (h : m ≤ n) : Y m <+: Y n := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n _ ih => exact ih.trans (μ2 n)

lemma ξ2 (n : ℕ) : (Y n).length + 1 ≤ (Y (n + 1)).length := by
  rcases n with _ | _ | n
  · decide
  · decide
  · have h : (Y (n + 2 + 1)).length = (Y (n + 2)).length + (δ1 (ζ1^[n] [1, 0])).length := by
      unfold Y
      rw [show n + 2 + 1 = n + 1 + 2 from rfl, η2 (n + 1), θ2,
        ι1, List.length_append, η2 n]
    have := ω1 (ζ1^[n] [1, 0]) (γ2 n _ (by simp))
    show (Y (n + 2)).length + 1 ≤ (Y (n + 2 + 1)).length
    omega

lemma ο2 (n : ℕ) : n + 2 ≤ (Y n).length := by
  induction n with
  | zero => decide
  | succ n ih =>
    have := ξ2 n
    omega

lemma π2 {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) {i : ℕ} (hi : i < l₁.length) :
    l₁.getD i 0 = l₂.getD i 0 := by
  obtain ⟨s, rfl⟩ := h
  rw [List.getD_append _ _ _ _ hi]

lemma ρ2 {m n : ℕ} (h : m ≤ n) : P m <+: P n := by
  obtain ⟨t, ht⟩ := ν2 h
  exact ⟨t, by rw [P, P, ← ht]; rfl⟩

/-- P n is a prefix of every iterate from iterate n + 1 on. -/
lemma σ2 (n m : ℕ) (h : n ≤ m) : P n <+: iter (m + 1) := by
  rw [κ2]
  exact (ρ2 h).trans (List.prefix_append _ _)

lemma τ2 (n i : ℕ) (hi : i < (P n).length) : W i = (P n).getD i 0 := by
  unfold W
  have hi' : i < (P i).length := by have := ο2 i; rw [ι2]; omega
  rw [← π2 (σ2 i i le_rfl) hi']
  rcases le_total i n with h | h
  · exact π2 (ρ2 h) hi'
  · exact (π2 (ρ2 h) hi).symm

/-! ### The Perron root -/

lemma υ2 : ∃ x : ℝ, 1.4655 ≤ x ∧ x ≤ 1.4656 ∧ x ^ 3 - x ^ 2 - 1 = 0 := by
  have hc : ContinuousOn (fun x : ℝ => x ^ 3 - x ^ 2 - 1) (Set.Icc 1.4655 1.4656) := by
    fun_prop
  have h := intermediate_value_Icc (show (1.4655 : ℝ) ≤ 1.4656 by norm_num) hc
  have h0 : (0 : ℝ) ∈ Set.Icc ((fun x : ℝ => x ^ 3 - x ^ 2 - 1) 1.4655)
      ((fun x : ℝ => x ^ 3 - x ^ 2 - 1) 1.4656) := by
    constructor <;> norm_num
  obtain ⟨x, ⟨hx1, hx2⟩, hx⟩ := h h0
  exact ⟨x, hx1, hx2, hx⟩

/-- The Perron root of the token morphism, the root 1.46557... of x^3 - x^2 - 1. -/
noncomputable def φ2 : ℝ := Classical.choose υ2

lemma χ2 : 1.4655 ≤ φ2 ∧ φ2 ≤ 1.4656 ∧ φ2 ^ 3 - φ2 ^ 2 - 1 = 0 :=
  Classical.choose_spec υ2

/-- The limiting number of letters 0 per letter 1. -/
noncomputable def cc : ℝ := φ2 ^ 2 / 2

lemma ψ2 : 1.07384 ≤ cc ∧ cc ≤ 1.074 := by
  obtain ⟨h1, h2, -⟩ := χ2
  unfold cc
  constructor <;> nlinarith

lemma ω2 : 0.682 ≤ φ2 ^ 2 - φ2 ∧ φ2 ^ 2 - φ2 ≤ 0.6825 := by
  obtain ⟨h1, h2, -⟩ := χ2
  constructor <;> nlinarith

/-! ### Deviation and weight of token lists -/

/-- For a list of tokens, the number of letters 0 minus c times the number of letters 1. -/
noncomputable def g (s : List ℕ) : ℝ := (s.sum : ℝ) - cc * (s.length : ℝ)

/-- For a list of tokens, the number of tokens 0 minus the number of other tokens. -/
noncomputable def α3 (s : List ℕ) : ℝ := 2 * (s.count 0 : ℝ) - (s.length : ℝ)

/-- The deviation without its part along α3. -/
noncomputable def gp (s : List ℕ) : ℝ := g s + cc * α3 s

lemma β3 (u v : List ℕ) : g (u ++ v) = g u + g v := by
  simp only [g, List.sum_append, List.length_append]
  push_cast
  ring

lemma γ3 (k : ℕ) : g [k] = k - cc := by
  simp [g]

lemma δ3 (s : List ℕ) (hs : η1 s) :
    s.sum = s.count 1 + 2 * s.count 2 + 3 * s.count 3 ∧
      s.length = s.count 0 + s.count 1 + s.count 2 + s.count 3 := by
  induction s with
  | nil => simp
  | cons k s ih =>
    obtain ⟨hk, hs'⟩ := π1 hs
    obtain ⟨h1, h2⟩ := ih hs'
    interval_cases k <;> simp [List.count_cons] <;> omega

lemma ε3 (s : List ℕ) (hs : η1 s) :
    (ζ1 s).count 0 = s.count 0 + s.count 3 ∧ (ζ1 s).count 1 = s.count 3 ∧
      (ζ1 s).count 2 = s.count 1 ∧ (ζ1 s).count 3 = s.count 2 + s.count 3 := by
  induction s with
  | nil => simp [ζ1]
  | cons k s ih =>
    obtain ⟨hk, hs'⟩ := π1 hs
    obtain ⟨h0, h1, h2, h3⟩ := ih hs'
    rw [κ1, List.count_append, List.count_append, List.count_append, List.count_append]
    interval_cases k <;> simp [ε1, List.count_cons] <;> omega

lemma ζ3 (s : List ℕ) (hs : η1 s) : α3 (ζ1 s) = α3 s := by
  obtain ⟨a0, a1, a2, a3⟩ := ε3 s hs
  obtain ⟨-, l1⟩ := δ3 s hs
  obtain ⟨-, l2⟩ := δ3 (ζ1 s) (ο1 s)
  unfold α3
  rw [l1, l2, a0, a1, a2, a3]
  push_cast
  ring

lemma η3 (j : ℕ) (s : List ℕ) (hs : η1 s) : α3 (ζ1^[j] s) = α3 s := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ζ3 _ (φ1 j s hs), ih]

lemma θ3 (x : ℕ) : |α3 [x]| = 1 := by
  rcases x with _ | x <;> simp [α3]
  norm_num

lemma ι3 (s : List ℕ) (hs : η1 s) :
    gp s = (1 - 2 * cc) * (s.count 1 : ℝ) + (2 - 2 * cc) * (s.count 2 : ℝ) +
      (3 - 2 * cc) * (s.count 3 : ℝ) := by
  obtain ⟨h1, h2⟩ := δ3 s hs
  unfold gp g α3
  rw [h1, h2]
  push_cast
  ring

/-- The deviation without its part along α3 satisfies the recurrence of the complex pair. -/
lemma κ3 (s : List ℕ) (hs : η1 s) :
    gp (ζ1 (ζ1 s)) = (1 - φ2) * gp (ζ1 s) - (φ2 ^ 2 - φ2) * gp s := by
  obtain ⟨-, -, hp⟩ := χ2
  have hv := ο1 s
  obtain ⟨-, a1, a2, a3⟩ := ε3 s hs
  obtain ⟨-, b1, b2, b3⟩ := ε3 (ζ1 s) hv
  rw [ι3 _ (ο1 _), ι3 _ hv, ι3 _ hs, b1, b2, b3, a1, a2, a3]
  unfold cc
  push_cast
  linear_combination ((s.count 1 : ℝ) * (-1 - φ2) + (s.count 2 : ℝ) * (-1 - φ2) +
    (s.count 3 : ℝ) * (-2 - φ2)) * hp

lemma μ3 (x : ℕ) (hx : x ≤ 3) : |gp [x]| ≤ 1.15 ∧ |gp (ε1 x)| ≤ 1.15 * 1.1 := by
  obtain ⟨hc1, hc2⟩ := ψ2
  have e0 : gp [0] = 0 := by simp [gp, g, α3] <;> ring
  have e1 : gp [1] = 1 - 2 * cc := by simp [gp, g, α3] <;> ring
  have e2 : gp [2] = 2 - 2 * cc := by simp [gp, g, α3] <;> ring
  have e3 : gp [3] = 3 - 2 * cc := by simp [gp, g, α3] <;> ring
  have e4 : gp [3, 1, 0] = 4 - 4 * cc := by simp [gp, g, α3] <;> ring
  interval_cases x
  · rw [show ε1 0 = [0] from rfl, e0, abs_zero]
    constructor <;> norm_num
  · rw [show ε1 1 = [2] from rfl, e1, e2, abs_le, abs_le]
    constructor <;> constructor <;> linarith
  · rw [show ε1 2 = [3] from rfl, e2, e3, abs_le, abs_le]
    constructor <;> constructor <;> linarith
  · rw [show ε1 3 = [3, 1, 0] from rfl, e3, e4, abs_le, abs_le]
    constructor <;> constructor <;> linarith

lemma ν3 : ∀ j, ∀ x, x ≤ 3 →
    |gp (ζ1^[j] [x])| ≤ 1.15 * 1.1 ^ j ∧ |gp (ζ1^[j + 1] [x])| ≤ 1.15 * 1.1 ^ (j + 1) := by
  obtain ⟨hl1, hl2, -⟩ := χ2
  obtain ⟨hq1, hq2⟩ := ω2
  intro j
  induction j with
  | zero =>
    intro x hx
    have h := μ3 x hx
    simp only [Function.iterate_zero, id, pow_zero, mul_one, zero_add, pow_one,
      Function.iterate_one, ν1]
    exact h
  | succ j ih =>
    intro x hx
    refine ⟨(ih x hx).2, ?_⟩
    have hv : η1 (ζ1^[j] [x]) := φ1 j _ (by intro y hy; simp at hy; omega)
    have e : ζ1^[j + 1 + 1] [x] = ζ1 (ζ1 (ζ1^[j] [x])) := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have e1 : ζ1^[j + 1] [x] = ζ1 (ζ1^[j] [x]) := Function.iterate_succ_apply' _ _ _
    rw [e, κ3 _ hv, ← e1]
    obtain ⟨h0, h1⟩ := ih x hx
    have hp : 0 ≤ (1.1 : ℝ) ^ j := by positivity
    have hA : (φ2 - 1) * |gp (ζ1^[j + 1] [x])| ≤ (φ2 - 1) * (1.15 * 1.1 ^ (j + 1)) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have hB : (φ2 ^ 2 - φ2) * |gp (ζ1^[j] [x])| ≤ (φ2 ^ 2 - φ2) * (1.15 * 1.1 ^ j) :=
      mul_le_mul_of_nonneg_left h0 (by linarith)
    have hB' : (φ2 ^ 2 - φ2) * (1.15 * 1.1 ^ j) ≤ 0.6825 * (1.15 * 1.1 ^ j) :=
      mul_le_mul_of_nonneg_right hq2 (by positivity)
    have e1' : (1.1 : ℝ) ^ (j + 1) = 1.1 ^ j * 1.1 := pow_succ _ _
    have e2' : (1.1 : ℝ) ^ (j + 1 + 1) = 1.1 ^ j * 1.1 * 1.1 := by rw [pow_succ, pow_succ]
    have hC : (φ2 - 1) * (1.15 * 1.1 ^ (j + 1)) ≤ 0.4656 * (1.15 * 1.1 ^ (j + 1)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc |(1 - φ2) * gp (ζ1^[j + 1] [x]) - (φ2 ^ 2 - φ2) * gp (ζ1^[j] [x])|
        ≤ |(1 - φ2) * gp (ζ1^[j + 1] [x])| + |(φ2 ^ 2 - φ2) * gp (ζ1^[j] [x])| := by
          have h := abs_add_le ((1 - φ2) * gp (ζ1^[j + 1] [x]))
            (-((φ2 ^ 2 - φ2) * gp (ζ1^[j] [x])))
          rwa [← sub_eq_add_neg, abs_neg] at h
      _ = (φ2 - 1) * |gp (ζ1^[j + 1] [x])| + (φ2 ^ 2 - φ2) * |gp (ζ1^[j] [x])| := by
          rw [abs_mul, abs_mul, abs_of_neg (by linarith : 1 - φ2 < 0), neg_sub,
            abs_of_nonneg (by linarith : (0 : ℝ) ≤ φ2 ^ 2 - φ2)]
      _ ≤ 1.15 * 1.1 ^ (j + 1 + 1) := by
          linarith [hA, hB, hB', hC, e1', e2', hp]

lemma ξ3 (j x : ℕ) (hx : x ≤ 3) : |g (ζ1^[j] [x])| ≤ 2.23 * 1.1 ^ j := by
  obtain ⟨hc1, hc2⟩ := ψ2
  have h1 := (ν3 j x hx).1
  have hv : η1 [x] := by intro y hy; simp at hy; omega
  have he : α3 (ζ1^[j] [x]) = α3 [x] := η3 j [x] hv
  have hs := θ3 x
  have e : g (ζ1^[j] [x]) = gp (ζ1^[j] [x]) - cc * α3 (ζ1^[j] [x]) := by
    unfold gp
    ring
  have h3 : (1 : ℝ) ≤ 1.1 ^ j := one_le_pow₀ (by norm_num)
  rw [e, he]
  have h4 := abs_sub (gp (ζ1^[j] [x])) (cc * α3 [x])
  rw [abs_mul, hs, abs_of_pos (by linarith : (0 : ℝ) < cc)] at h4
  linarith

/-! ### Prefixes of token lists -/

lemma ο3 (j : ℕ) : ∀ u v, ζ1^[j] (u ++ v) = ζ1^[j] u ++ ζ1^[j] v :=
  υ1 j

/-- Splitting a prefix of the image of a token list along its tokens. -/
lemma π3 (T : List ℕ → List ℕ) (hT : ∀ u v, T (u ++ v) = T u ++ T v) (b : ℝ)
    (hb0 : 0 ≤ b)
    (hb : ∀ y, y ≤ 3 → ∀ i ≤ (T [y]).length, |g ((T [y]).take i)| ≤ b) :
    ∀ ys : List ℕ, η1 ys → ∀ i ≤ (T ys).length,
      ∃ q ≤ ys.length, |g ((T ys).take i) - g (T (ys.take q))| ≤ b := by
  have hnil : T [] = [] := by
    have h := hT [] []
    simp only [List.append_nil] at h
    have hl := congrArg List.length h
    rw [List.length_append] at hl
    exact List.eq_nil_of_length_eq_zero (by omega)
  intro ys
  induction ys with
  | nil =>
    intro _ i hi
    rw [hnil] at hi ⊢
    simp at hi
    subst hi
    exact ⟨0, le_rfl, by simp [hnil, g, hb0]⟩
  | cons y ys ih =>
    intro hv i hi
    obtain ⟨hy, hv'⟩ := π1 hv
    have e : T (y :: ys) = T [y] ++ T ys := by rw [← hT]; rfl
    rw [e] at hi ⊢
    rw [List.length_append] at hi
    rcases le_or_gt i (T [y]).length with h | h
    · refine ⟨0, by omega, ?_⟩
      rw [List.take_append_of_le_length h, List.take_zero, hnil]
      simpa [g] using hb y hy i h
    · obtain ⟨q, hq, hq'⟩ := ih hv' (i - (T [y]).length) (by omega)
      refine ⟨q + 1, by simp; omega, ?_⟩
      rw [List.take_append, List.take_of_length_le h.le, β3,
        show (y :: ys).take (q + 1) = [y] ++ ys.take q from rfl, hT, β3]
      have : g (T [y]) + g ((T ys).take (i - (T [y]).length)) - (g (T [y]) + g (T (ys.take q)))
          = g ((T ys).take (i - (T [y]).length)) - g (T (ys.take q)) := by ring
      rw [this]
      exact hq'

lemma ρ3 (J : ℕ) : ∀ u : List ℕ, η1 u →
    |g (ζ1^[J] u)| ≤ u.length * (2.23 * 1.1 ^ J) := by
  intro u
  induction u with
  | nil =>
    intro _
    rw [δ2]
    simp [g]
  | cons y u ih =>
    intro hu
    obtain ⟨hy, hu'⟩ := π1 hu
    rw [show y :: u = [y] ++ u from rfl, υ1, β3, List.length_append]
    have a1 := ξ3 J y hy
    have a2 := ih hu'
    have a3 := abs_add_le (g (ζ1^[J] [y])) (g (ζ1^[J] u))
    push_cast
    simp only [List.length_singleton, Nat.cast_one]
    linarith

/-- |g| over the prefixes of ζ1^J(x). -/
lemma σ3 (J : ℕ) : ∀ x, x ≤ 3 → ∀ i ≤ (ζ1^[J] [x]).length,
    |g ((ζ1^[J] [x]).take i)| ≤ 67 * 1.1 ^ J := by
  obtain ⟨hc1, hc2⟩ := ψ2
  induction J with
  | zero =>
    intro x hx i hi
    simp only [Function.iterate_zero, id, List.length_cons, List.length_nil] at hi ⊢
    interval_cases i
    · simp [g]
    · simp only [List.take_succ_cons, List.take_zero, γ3]
      rw [abs_le]
      interval_cases x <;> norm_num <;> constructor <;> linarith
  | succ J ih =>
    intro x hx i hi
    have hp : 0 ≤ (1.1 : ℝ) ^ J := by positivity
    have e : ζ1^[J + 1] [x] = ζ1^[J] (ε1 x) := by
      rw [Function.iterate_succ_apply, ν1]
    rw [e] at hi ⊢
    obtain ⟨q, hq, hq'⟩ := π3 (ζ1^[J]) (ο3 J) _ (by positivity) ih (ε1 x)
      (ξ1 x) i hi
    have hlen : (ε1 x).length ≤ 3 := by
      rcases x with _ | _ | _ | x <;> simp [ε1]
    have hvq : η1 ((ε1 x).take q) := by
      intro y hy
      exact ξ1 x y (List.mem_of_mem_take hy)
    have hfirst : |g (ζ1^[J] ((ε1 x).take q))| ≤ 3 * (2.23 * 1.1 ^ J) := by
      have h := ρ3 J _ hvq
      have hl : (((ε1 x).take q).length : ℝ) ≤ 3 := by
        have : ((ε1 x).take q).length ≤ 3 := by rw [List.length_take]; omega
        exact_mod_cast this
      have hpos : 0 ≤ 2.23 * (1.1 : ℝ) ^ J := by positivity
      nlinarith
    have htri : |g ((ζ1^[J] (ε1 x)).take i)| ≤
        |g (ζ1^[J] ((ε1 x).take q))| + 67 * 1.1 ^ J := by
      have := abs_sub_abs_le_abs_sub (g ((ζ1^[J] (ε1 x)).take i))
        (g (ζ1^[J] ((ε1 x).take q)))
      linarith
    rw [pow_succ]
    linarith

/-! ### Letters -/

/-- For a word, the number of letters 0 minus c times the number of letters 1. -/
noncomputable def gL (L : List ℕ) : ℝ := (L.count 0 : ℝ) - cc * (L.count 1 : ℝ)

lemma τ3 (u v : List ℕ) : gL (u ++ v) = gL u + gL v := by
  simp only [gL, List.count_append]
  push_cast
  ring

lemma υ3 (k : ℕ) : gL (γ1 k) = g [k] := by
  simp [gL, g, γ1, List.count_replicate, List.count_cons]

lemma φ3 (k : ℕ) (hk : k ≤ 3) (r : ℕ) : |gL ((γ1 k).take r)| ≤ 3 := by
  obtain ⟨hc1, hc2⟩ := ψ2
  rcases r with _ | r
  · simp [gL]
  · obtain ⟨m, hm, e⟩ : ∃ m, m ≤ 3 ∧ (γ1 k).take (r + 1) = 1 :: List.replicate m 0 :=
      ⟨min r k, by omega, by simp [γ1, List.take_replicate]⟩
    have hg : gL (1 :: List.replicate m 0) = m - cc := by
      simp [gL, List.count_replicate, List.count_cons]
    rw [e, hg, abs_le]
    have h2 : (m : ℝ) ≤ 3 := by exact_mod_cast hm
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    constructor <;> linarith

lemma χ3 : ∀ S : List ℕ, η1 S → ∀ t ≤ (δ1 S).length,
    ∃ i ≤ S.length, |gL ((δ1 S).take t) - g (S.take i)| ≤ 3 := by
  intro S
  induction S with
  | nil =>
    intro _ t ht
    simp [δ1] at ht
    subst ht
    exact ⟨0, le_rfl, by simp [gL, g]⟩
  | cons k S ih =>
    intro hv t ht
    obtain ⟨hk, hv'⟩ := π1 hv
    rw [θ1] at ht ⊢
    rw [List.length_append] at ht
    rcases le_or_gt t (γ1 k).length with h | h
    · refine ⟨0, by omega, ?_⟩
      rw [List.take_append_of_le_length h]
      simpa [g] using φ3 k hk t
    · obtain ⟨i, hi, hi'⟩ := ih hv' (t - (γ1 k).length) (by omega)
      refine ⟨i + 1, by simp; omega, ?_⟩
      rw [List.take_append, List.take_of_length_le h.le, τ3, υ3,
        show (k :: S).take (i + 1) = [k] ++ S.take i from rfl, β3]
      have : g [k] + gL ((δ1 S).take (t - (γ1 k).length)) - (g [k] + g (S.take i)) =
          gL ((δ1 S).take (t - (γ1 k).length)) - g (S.take i) := by ring
      rw [this]
      exact hi'

lemma ψ3 (J : ℕ) : Y (J + 2) = δ1 (ζ1^[J] [3]) := by
  unfold Y
  rw [η2]

/-- Over the prefixes of P (J + 2), |g| <= 67 1.1^J + 4. -/
lemma ω3 (J N : ℕ) (hN : N ≤ (P (J + 2)).length) :
    |gL ((P (J + 2)).take N)| ≤ 67 * 1.1 ^ J + 4 := by
  have hp : 0 ≤ (1.1 : ℝ) ^ J := by positivity
  rw [ι2] at hN
  rcases N with _ | N
  · simp only [List.take_zero, gL, List.count_nil, Nat.cast_zero, mul_zero, sub_zero, abs_zero]
    linarith
  · rw [ψ3] at hN
    rw [P, ψ3, List.take_succ_cons, show (0 :: (δ1 (ζ1^[J] [3])).take N) =
      [0] ++ (δ1 (ζ1^[J] [3])).take N from rfl, τ3]
    obtain ⟨i, hi, hi'⟩ := χ3 _ (φ1 J _ ψ1) N (by omega)
    have h := σ3 J 3 (by norm_num) i hi
    have h0 : gL [0] = 1 := by simp [gL]
    have h1 := abs_sub_abs_le_abs_sub (gL ((δ1 (ζ1^[J] [3])).take N))
      (g ((ζ1^[J] [3]).take i))
    have h2 := abs_add_le (gL [0]) (gL ((δ1 (ζ1^[J] [3])).take N))
    rw [h0, abs_one] at h2
    rw [h0]
    linarith

/-! ### The length of the words Y -/

/-- The weight of a token: 0 for the token 0 and φ2^(k-1) for the token k >= 1. -/
noncomputable def wt (k : ℕ) : ℝ := if k = 0 then 0 else φ2 ^ (k - 1)

/-- The weight of a token list; ζ1 multiplies it by φ2. -/
noncomputable def α4 (s : List ℕ) : ℝ := (s.map wt).sum

lemma β4 (u v : List ℕ) : α4 (u ++ v) = α4 u + α4 v := by
  simp [α4]

lemma γ4 (s : List ℕ) (hs : η1 s) : α4 (ζ1 s) = φ2 * α4 s := by
  obtain ⟨-, -, hp⟩ := χ2
  induction s with
  | nil => simp [α4, ζ1]
  | cons k s ih =>
    obtain ⟨hk, hs'⟩ := π1 hs
    rw [κ1, β4, ih hs', show k :: s = [k] ++ s from rfl, β4, mul_add]
    congr 1
    interval_cases k <;> simp [α4, ε1, wt] <;>
      first | ring1 | linear_combination (-1 : ℝ) * hp | linear_combination hp

lemma δ4 (J : ℕ) : α4 (ζ1^[J] [3]) = φ2 ^ (J + 2) := by
  induction J with
  | zero => simp [α4, wt]
  | succ J ih =>
    rw [Function.iterate_succ_apply', γ4 _ (φ1 J _ ψ1), ih, pow_succ]
    ring

lemma ε4 (s : List ℕ) (hs : η1 s) : 1.86 * α4 s ≤ ((δ1 s).length : ℝ) := by
  obtain ⟨hl1, hl2, -⟩ := χ2
  induction s with
  | nil => simp [α4, δ1]
  | cons k s ih =>
    obtain ⟨hk, hs'⟩ := π1 hs
    rw [θ1, List.length_append, show k :: s = [k] ++ s from rfl, β4]
    push_cast
    have := ih hs'
    have hk' : 1.86 * α4 [k] ≤ ((γ1 k).length : ℝ) := by
      interval_cases k <;> simp [α4, wt, γ1] <;> norm_num <;> nlinarith
    linarith

lemma ζ4 (J : ℕ) : 1.86 * φ2 ^ (J + 2) ≤ ((Y (J + 2)).length : ℝ) := by
  rw [ψ3, ← δ4 J]
  exact ε4 _ (φ1 J _ ψ1)

lemma η4 {m n : ℕ} (h : m ≤ n) : (P m).length ≤ (P n).length :=
  (ρ2 h).length_le

/-! ### Counting along the fixed point -/

lemma θ4 (n : ℕ) : ∀ x ∈ P n, x ≤ 1 := by
  intro x hx
  simp only [P, Y, List.mem_cons] at hx
  rcases hx with hx | hx
  · omega
  · simp only [δ1, List.mem_flatMap, γ1, List.mem_cons, List.mem_replicate] at hx
    obtain ⟨k, -, hk⟩ := hx
    omega

lemma ι4 (i : ℕ) : W i ≤ 1 := by
  have hi : i < (P i).length := by have := ο2 i; rw [ι2]; omega
  rw [τ2 i i hi, List.getD_eq_getElem _ _ hi]
  exact θ4 _ _ (List.getElem_mem hi)

/-- Z(N): the number of letters 0 among the first N letters of W. -/
noncomputable def Z (N : ℕ) : ℕ := Nat.count (fun i => W i = 0) N

/-- O(N): the number of letters 1 among the first N letters of W. -/
noncomputable def O (N : ℕ) : ℕ := Nat.count (fun i => W i = 1) N

lemma κ4 (N : ℕ) : Z (N + 1) = Z N + if W N = 0 then 1 else 0 := Nat.count_succ _ _

lemma μ4 (N : ℕ) : O (N + 1) = O N + if W N = 1 then 1 else 0 := Nat.count_succ _ _

lemma ν4 (n N : ℕ) (hN : N ≤ (P n).length) :
    Z N = ((P n).take N).count 0 ∧ O N = ((P n).take N).count 1 := by
  induction N with
  | zero => simp [Z, O]
  | succ N ih =>
    have hN' : N < (P n).length := by omega
    have hW : W N = (P n)[N] := by rw [τ2 n N hN', List.getD_eq_getElem _ _ hN']
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [κ4, μ4, h1, h2, List.take_add_one, List.getElem?_eq_getElem hN',
      List.count_append, List.count_append, hW]
    constructor <;> simp [List.count_singleton]

/-- D(N) = Z(N) - c O(N) is the deviation over the first N letters of W. -/
noncomputable def D (N : ℕ) : ℝ := (Z N : ℝ) - cc * (O N : ℝ)

lemma ξ4 (n N : ℕ) (hN : N ≤ (P n).length) : D N = gL ((P n).take N) := by
  obtain ⟨h1, h2⟩ := ν4 n N hN
  simp [D, gL, h1, h2]

lemma ο4 (N : ℕ) : O N + Z N = N := by
  induction N with
  | zero => simp [O, Z]
  | succ N ih =>
    rw [μ4, κ4]
    have := ι4 N
    split_ifs <;> omega

lemma π4 (J : ℕ) (hJ : 17 ≤ J) : 123 * 1.1 ^ J + 8 < φ2 ^ J := by
  obtain ⟨hl1, hl2, -⟩ := χ2
  induction J, hJ using Nat.le_induction with
  | base =>
    have : (1.4655 : ℝ) ^ 17 ≤ φ2 ^ 17 := pow_le_pow_left₀ (by norm_num) hl1 17
    norm_num at this ⊢
    linarith
  | succ J hJ ih =>
    rw [pow_succ, pow_succ]
    have hp : 0 ≤ φ2 ^ J := by positivity
    nlinarith

lemma ρ4 : (P 18).length = 2468 := by decide +kernel

lemma σ4 (J : ℕ) : 1.4655 * φ2 ^ J ≤ φ2 ^ (J + 1) := by
  obtain ⟨hl1, -, -⟩ := χ2
  have hp : 0 ≤ φ2 ^ J := by positivity
  rw [pow_succ]
  nlinarith

lemma τ4 (J : ℕ) (L N : ℝ) (hL : 1.86 * φ2 ^ (J + 1) ≤ L) (hLN : L + 1 < N) :
    2.7258 * φ2 ^ J < N := by
  obtain ⟨hl1, -, -⟩ := χ2
  have h2 := σ4 J
  have hp : 0 ≤ φ2 ^ J := by positivity
  linarith

/-- For N > 2468 there is a υ4 J >= 17 with 2.7258 φ2^J < N and |D(N)| <= 67 1.1^J + 4. -/
lemma υ4 (N : ℕ) (hN : 2468 < N) :
    ∃ J, 17 ≤ J ∧ 2.7258 * φ2 ^ J < (N : ℝ) ∧ |D N| ≤ 67 * 1.1 ^ J + 4 := by
  have hex : ∃ J, N ≤ (P (J + 2)).length :=
    ⟨N, by have := ο2 (N + 2); rw [ι2]; omega⟩
  classical
  have hJN : N ≤ (P (Nat.find hex + 2)).length := Nat.find_spec hex
  have h18 := ρ4
  have hJ17 : 17 ≤ Nat.find hex := by
    by_contra h
    have := η4 (show Nat.find hex + 2 ≤ 18 by omega)
    omega
  have hmin : (P (Nat.find hex + 1)).length < N := by
    have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    rw [show Nat.find hex - 1 + 2 = Nat.find hex + 1 by omega] at this
    omega
  have hlen := ζ4 (Nat.find hex - 1)
  rw [show Nat.find hex - 1 + 2 = Nat.find hex + 1 by omega] at hlen
  rw [ι2] at hmin
  refine ⟨Nat.find hex, hJ17, ?_, ?_⟩
  · exact τ4 _ _ _ hlen
      (by exact_mod_cast (show (Y (Nat.find hex + 1)).length + 1 < N by omega))
  · rw [ξ4 (Nat.find hex + 2) N hJN]
    exact ω3 _ N hJN

/-- Over every prefix of W longer than 2468 letters, |D| < N / 5. -/
lemma φ4 (N : ℕ) (hN : 2468 < N) : |D N| < (N : ℝ) / 5 := by
  obtain ⟨J, hJ, hNr, hD⟩ := υ4 N hN
  have hp := π4 J hJ
  linarith

/-- |D(N)|^2 <= 100000 N for every N >= 1. -/
lemma χ4 (N : ℕ) (hN : 1 ≤ N) : D N ^ 2 ≤ 100000 * N := by
  obtain ⟨hl1, hl2, -⟩ := χ2
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rcases le_or_gt N 2468 with h | h
  · have h18 := ρ4
    have hb : |gL ((P 18).take N)| ≤ 67 * 1.1 ^ 16 + 4 :=
      ω3 16 N (by show N ≤ (P 18).length; omega)
    rw [ξ4 18 N (by omega)]
    have h1 : |gL ((P 18).take N)| ≤ 312 := by
      have : (67 : ℝ) * 1.1 ^ 16 + 4 ≤ 312 := by norm_num
      exact le_trans hb this
    have h2 : gL ((P 18).take N) ^ 2 ≤ 312 ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    clear hb h1 h18
    generalize gL ((P 18).take N) = x at h2 ⊢
    nlinarith
  · obtain ⟨J, hJ, hNr, hD⟩ := υ4 N h
    have hp : 0 ≤ (1.1 : ℝ) ^ J := by positivity
    have h1 : D N ^ 2 ≤ (67 * 1.1 ^ J + 4) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hD 2
    have h2 : ((1.1 : ℝ) ^ J) ^ 2 ≤ φ2 ^ J := by
      rw [← pow_mul, mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num; linarith) J
    have h3 : (1 : ℝ) ≤ 1.1 ^ J := one_le_pow₀ (by norm_num)
    have h4 : (67 * 1.1 ^ J + 4) ^ 2 ≤ 5041 * ((1.1 : ℝ) ^ J) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h3) (by positivity : (0 : ℝ) ≤ 552 * 1.1 ^ J + 16)]
    have hlp : 0 ≤ φ2 ^ J := by positivity
    clear hD
    linarith

/-! ### The positions of 0 -/

/-- The limit, (1 + c)/c = 1 + 2/φ2^2 = 2 φ2 - 1 = 1.93114... -/
noncomputable def m0 : ℝ := (1 + cc) / cc

lemma ψ4 : 1.931 ≤ m0 ∧ m0 ≤ 1.9313 := by
  obtain ⟨hc1, hc2⟩ := ψ2
  have hc : 0 < cc := by linarith
  unfold m0
  constructor
  · rw [le_div_iff₀ hc]
    linarith
  · rw [div_le_iff₀ hc]
    linarith

lemma ω4 : (setOf (fun i => W i = 0)).Infinite := by
  obtain ⟨hc1, hc2⟩ := ψ2
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  have hconst : ∀ j, Z (B + 1 + j) = Z (B + 1) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      have hno : ¬ W (B + 1 + j) = 0 := fun h => by
        have := hB h
        omega
      rw [show B + 1 + (j + 1) = B + 1 + j + 1 by ring, κ4, if_neg hno, ih, add_zero]
  have h := φ4 (B + 1 + (4 * Z (B + 1) + 2500)) (by omega)
  have hs := ο4 (B + 1 + (4 * Z (B + 1) + 2500))
  rw [hconst] at hs
  unfold D at h
  rw [hconst, abs_lt] at h
  obtain ⟨h1, -⟩ := h
  have hO : (O (B + 1 + (4 * Z (B + 1) + 2500)) : ℝ) =
      ((B + 1 + (4 * Z (B + 1) + 2500) : ℕ) : ℝ) - Z (B + 1) := by
    have : (O (B + 1 + (4 * Z (B + 1) + 2500)) : ℝ) + Z (B + 1) =
        ((B + 1 + (4 * Z (B + 1) + 2500) : ℕ) : ℝ) := by exact_mod_cast hs
    linarith
  rw [hO] at h1
  generalize hz : (Z (B + 1) : ℝ) = z at h1
  have hz0 : 0 ≤ z := by rw [← hz]; exact Nat.cast_nonneg _
  have hz' : ((B + 1 + (4 * Z (B + 1) + 2500) : ℕ) : ℝ) = (B : ℝ) + 1 + (4 * z + 2500) := by
    rw [← hz]; push_cast; ring
  rw [hz'] at h1
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hP := mul_le_mul_of_nonneg_right hc1 hz0
  have hQ := mul_le_mul_of_nonneg_right hc1 hB0
  clear hconst hs hO hz hz' hB
  nlinarith [hP, hQ]

lemma α5 (n : ℕ) (hn : 1 ≤ n) : Z (a n) = n ∧ O (a n) = a n - n := by
  have hinf := ω4
  have hZp : Z (Nat.nth (fun i => W i = 0) (n - 1)) = n - 1 :=
    Nat.count_nth_of_infinite hinf (n - 1)
  have hWp : W (Nat.nth (fun i => W i = 0) (n - 1)) = 0 := Nat.nth_mem_of_infinite hinf (n - 1)
  have hZ1 : Z (a n) = n := by
    unfold a
    rw [κ4, if_pos hWp, hZp]
    omega
  refine ⟨hZ1, ?_⟩
  have := ο4 (a n)
  omega

/-- At the n-th 0, m n - a(n) = D/c. -/
lemma β5 (n : ℕ) (hn : 1 ≤ n) : m0 * n - a n = D (a n) / cc := by
  obtain ⟨hc1, -⟩ := ψ2
  have hc : cc ≠ 0 := by linarith
  obtain ⟨hZ, hO⟩ := α5 n hn
  have hle : n ≤ a n := by have := ο4 (a n); omega
  unfold D m0
  rw [hZ, hO]
  push_cast [hle]
  field_simp
  ring

/-- A linear scan of a word, checking 10000 (t + 1) < 29310 Z(t + 1) at each letter 0. -/
def γ5 : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | x :: l, t, z =>
    if x = 0 then decide (10000 * (t + 1) < 29310 * (z + 1)) && γ5 l (t + 1) (z + 1)
    else γ5 l (t + 1) z

lemma δ5 : ∀ (L : List ℕ) (t z : ℕ), γ5 L t z = true →
    ∀ i < L.length, L.getD i 0 = 0 →
      10000 * (t + i + 1) < 29310 * (z + (L.take (i + 1)).count 0) := by
  intro L
  induction L with
  | nil =>
    intro t z _ i hi
    simp at hi
  | cons x l ih =>
    intro t z h i hi hx
    by_cases h0 : x = 0
    · subst h0
      have h' : 10000 * (t + 1) < 29310 * (z + 1) ∧ γ5 l (t + 1) (z + 1) = true := by
        simpa [γ5] using h
      rcases i with _ | i
      · simpa using h'.1
      · have := ih (t + 1) (z + 1) h'.2 i (by simp at hi; omega) (by simpa using hx)
        have e : ((0 :: l).take (i + 1 + 1)).count 0 = (l.take (i + 1)).count 0 + 1 := by
          simp [List.take_succ_cons, List.count_cons]
        rw [e]
        omega
    · have h' : γ5 l (t + 1) z = true := by simpa [γ5, h0] using h
      rcases i with _ | i
      · simp at hx
        exact absurd hx h0
      · have := ih (t + 1) z h' i (by simp at hi; omega) (by simpa using hx)
        have e : ((x :: l).take (i + 1 + 1)).count 0 = (l.take (i + 1)).count 0 := by
          simp [List.take_succ_cons, List.count_cons, h0]
        rw [e]
        omega

lemma ε5 : γ5 (P 18) 0 0 = true := by decide +kernel

lemma ζ5 (n : ℕ) (hn : 1 ≤ n) (ha : a n ≤ 2468) :
    -1 < m0 - (a n : ℝ) / n ∧ m0 - (a n : ℝ) / n < 1 := by
  obtain ⟨hm1, hm2⟩ := ψ4
  obtain ⟨hZ, hO⟩ := α5 n hn
  have hinf := ω4
  have hWp : W (Nat.nth (fun i => W i = 0) (n - 1)) = 0 := Nat.nth_mem_of_infinite hinf (n - 1)
  have ha' : a n = Nat.nth (fun i => W i = 0) (n - 1) + 1 := rfl
  set t := Nat.nth (fun i => W i = 0) (n - 1) with ht
  have hlen := ρ4
  have hW : (P 18).getD t 0 = 0 := by rw [← τ2 18 t (by omega)]; exact hWp
  have hc := δ5 (P 18) 0 0 ε5 t (by omega) hW
  have hZ' : ((P 18).take (t + 1)).count 0 = n := by
    rw [← (ν4 18 (t + 1) (by omega)).1, ← ha', hZ]
  rw [hZ'] at hc
  simp only [zero_add] at hc
  have hle : n ≤ a n := by have := ο4 (a n); omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hc' : (10000 : ℝ) * (a n) < 29310 * n := by
    rw [ha']
    exact_mod_cast hc
  have hle' : (n : ℝ) ≤ a n := by exact_mod_cast hle
  have h1 : (a n : ℝ) / n < 2.931 := by
    rw [div_lt_iff₀ hnpos]
    linarith
  have h2 : 1 ≤ (a n : ℝ) / n := by
    rw [le_div_iff₀ hnpos]
    linarith
  constructor <;> linarith

lemma η5 (n : ℕ) (hn : 1 ≤ n) (ha : 2468 < a n) :
    -1 < m0 - (a n : ℝ) / n ∧ m0 - (a n : ℝ) / n < 1 := by
  obtain ⟨hc1, hc2⟩ := ψ2
  have hc : 0 < cc := by linarith
  have hD := φ4 (a n) ha
  obtain ⟨hZ, hO⟩ := α5 n hn
  have hle : n ≤ a n := by have := ο4 (a n); omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hdev := β5 n hn
  have hDdef : D (a n) = (n : ℝ) - cc * ((a n : ℝ) - n) := by
    unfold D
    rw [hZ, hO]
    push_cast [hle]
    ring
  rw [abs_lt, hDdef] at hD
  obtain ⟨hD1, hD2⟩ := hD
  have e : m0 - (a n : ℝ) / n = (m0 * n - a n) / n := by field_simp
  rw [e, hdev, hDdef]
  have hA0 : (0 : ℝ) ≤ a n := Nat.cast_nonneg _
  have hle' : (n : ℝ) ≤ a n := by exact_mod_cast hle
  have hP : 1.07384 * (a n : ℝ) ≤ cc * a n := mul_le_mul_of_nonneg_right hc1 hA0
  have hQ1 : 1.07384 * (n : ℝ) ≤ cc * n := mul_le_mul_of_nonneg_right hc1 hnpos.le
  have hQ2 : cc * (n : ℝ) ≤ 1.074 * n := mul_le_mul_of_nonneg_right hc2 hnpos.le
  have hE : cc * ((a n : ℝ) - n) = cc * a n - cc * n := by ring
  rw [hE] at hD1 hD2 ⊢
  constructor
  · rw [lt_div_iff₀ hnpos, lt_div_iff₀ hc]
    linarith
  · rw [div_lt_iff₀ hnpos, div_lt_iff₀ hc]
    linarith

/-- Kimberling's conjecture: a(n)/n tends to a number m = 1.93..., and -1 < m - a(n)/n < 1
for n >= 1. -/
theorem conjecture : ∃ m : ℝ, (1.93 ≤ m ∧ m < 1.94) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 m) ∧
    ∀ n : ℕ, 1 ≤ n → -1 < m - (a n : ℝ) / n ∧ m - (a n : ℝ) / n < 1 := by
  obtain ⟨hm1, hm2⟩ := ψ4
  obtain ⟨hc1, hc2⟩ := ψ2
  have hc : 0 < cc := by linarith
  have hbound : ∀ n : ℕ, 1 ≤ n → -1 < m0 - (a n : ℝ) / n ∧ m0 - (a n : ℝ) / n < 1 := by
    intro n hn
    rcases le_or_gt (a n) 2468 with h | h
    · exact ζ5 n hn h
    · exact η5 n hn h
  refine ⟨m0, ⟨by linarith, by linarith⟩, ?_, hbound⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ => Real.sqrt (100000 * 3 / cc ^ 2 / n)) atTop (𝓝 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (100000 * 3 / cc ^ 2)).sqrt
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hZ, hO⟩ := α5 n hn
  have hle : n ≤ a n := by have := ο4 (a n); omega
  have hsq := χ4 (a n) (le_trans hn hle)
  have hb := hbound n hn
  have ha3 : (a n : ℝ) ≤ 3 * n := by
    have h1 : (a n : ℝ) / n < 2.9314 := by linarith [hb.1]
    rw [div_lt_iff₀ hnpos] at h1
    linarith
  have hdev := β5 n hn
  rw [Real.norm_eq_abs]
  apply Real.abs_le_sqrt
  have e : (a n : ℝ) / n - m0 = -(D (a n) / cc) / n := by
    rw [← hdev]
    field_simp
    ring
  have key : ((a n : ℝ) / n - m0) ^ 2 = D (a n) ^ 2 / (cc ^ 2 * n ^ 2) := by
    rw [e]
    field_simp
  rw [key, div_le_div_iff₀ (by positivity) hnpos]
  have hD3 : D (a n) ^ 2 ≤ 100000 * (3 * n) := by
    have : (100000 : ℝ) * (a n) ≤ 100000 * (3 * n) := by linarith
    linarith
  have e2 : 100000 * 3 / cc ^ 2 * (cc ^ 2 * (n : ℝ) ^ 2) = 100000 * 3 * n ^ 2 := by
    field_simp
  rw [e2]
  nlinarith [hD3, hnpos]

end OMA.S_oeis_a288427

theorem OMA.solution : type_of% @OMA.S_oeis_a288427.main :=
  OMA.S_oeis_a288427.conjecture
