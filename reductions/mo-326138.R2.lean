import OMAStatements.S_mo_326138

-- Reduction mo-326138.R2 of Modified Pascal's triangle
-- Credit: @a458312

namespace OMA.R_mo_326138_R2

open OMA.S_mo_326138 (row sqfPart nextRow)

/-!
A criterion using upward jumps in finite rectangles.

Use the normalized labels, with zero padding to the right. H1 is a
one-dimensional arithmetic statement: gaps of any fixed length in the
image of sqfPart have bounded spacing. It can be proved by constructing
a block of integers divisible by nontrivial squares and translating the
block by a common multiple of the squares.

H2 need only control one column in each horizontal interval of a chosen
finite width, at one freely chosen band of heights. Even on that column
arbitrarily large jumps are allowed if they miss the band. The column
may be chosen anew for every finite time horizon.

An arithmetic gap inside the band traps the chosen column. H1 a second
time, with a different gap length, lets us propagate the bound one
column to the right. Iterate only a fixed finite number of times.

Conversely, an unbounded triangle must, for EVERY jump cutoff m, have
a fixed k such that at EVERY height A ≥ k there are arbitrarily long
runs of consecutive columns EACH making a jump of size > m from a
value ≤ A+k to a value > A. The jumps need not be simultaneous.
-/

/-- Every interval of P+1 possible starting levels contains a level
L such that the image of sqfPart misses L+1,...,L+m. -/
def H1 : Prop :=
  ∀ m : ℕ, ∃ P : ℕ, ∀ x : ℕ, ∃ L ≥ x, L ≤ x+P ∧
    ∀ n : ℕ, sqfPart n ≤ L ∨ L+m < sqfPart n

/-- Only vertical differences are tested. The jump cutoff is fixed
per seed, but the location of the band and the allowed horizontal
spacing of the selected columns may depend on the band width. -/
def H2 : Prop :=
  ∀ s : List ℕ, s ≠ [] → (∀ x ∈ s, 0 < x) →
    let X := fun t i : ℕ => sqfPart ((row s t)[i]?.getD 0)
    ∃ m : ℕ, ∀ k : ℕ, ∃ A D : ℕ, k ≤ A ∧
      ∀ j T : ℕ, ∃ i : ℕ, j ≤ i ∧ i ≤ j+D ∧
        ∀ t < T, X t i ≤ A+k → A < X (t+1) i → X (t+1) i ≤ X t i + m

variable {s : List ℕ} {m n i j A L P D B T K k : ℕ}

/-- One missing interval traps a trajectory that cannot jump
across the band by more than m in one step. -/
lemma trap {Y : ℕ → ℕ} (initial : Y 0 ≤ L)
    (lo : A ≤ L) (hi : L ≤ A+k)
    (gap : ∀ t, Y t ≤ L ∨ L+m < Y t)
    (slow : ∀ t < T, Y t ≤ A+k → A < Y (t+1) → Y (t+1) ≤ Y t + m) :
    ∀ t ≤ T, Y t ≤ L := by
  intro t ht
  induction t with
  | zero => exact initial
  | succ t ih =>
    have prev := ih (by omega)
    rcases gap (t+1) with good | bad
    · exact good
    have := slow t (by omega) (by omega) (by omega)
    omega

/-- One step of spatial propagation only uses an additive upper
estimate, with a different missing interval for each new bound. -/
lemma spread (gaps : H1) (K B D : ℕ) :
    ∃ C : ℕ, ∀ (X : ℕ → ℕ → ℕ) (T i : ℕ),
      (∀ j, X 0 j ≤ K) →
      (∀ t j, ∃ n, X t j = sqfPart n) →
      (∀ t j, X (t+1) (j+1) ≤ X t j + X t (j+1)) →
      (∀ t ≤ T, X t i ≤ B) →
      ∀ d ≤ D, ∀ t ≤ T, X t (i+d) ≤ C := by
  induction D with
  | zero =>
    refine ⟨B,fun X T i _ _ _ start d hd t ht => ?_⟩
    rw [Nat.eq_zero_of_le_zero hd,add_zero]
    exact start t ht
  | succ D ih =>
    obtain ⟨C,hC⟩ := ih
    obtain ⟨P,hP⟩ := gaps C
    obtain ⟨L,hL,_,gap⟩ := hP (max C K)
    refine ⟨L,fun X T i initial image add start d hd t ht => ?_⟩
    have old := hC X T i initial image add start
    by_cases small : d ≤ D
    · exact (old _ small t ht).trans (by omega)
    rw [show d=D+1 by omega,← Nat.add_assoc]
    induction t with
    | zero => exact (initial _).trans (by omega)
    | succ t prev =>
      have x := prev (by omega)
      have y := old D le_rfl t (by omega)
      have z := add t (i+D)
      obtain ⟨n,eq⟩ := image (t+1) (i+D+1)
      have := gap n
      omega

/-- The selected column can lie to the right of j. To bound
a given target, start the search D columns earlier, or use the
left edge itself if there are fewer than D columns to its left. -/
lemma rectangle (gaps : H1) (X : ℕ → ℕ → ℕ)
    (initial : ∀ j, X 0 j ≤ K)
    (image : ∀ t j, ∃ n, X t j = sqfPart n)
    (edge : ∀ t, X (t+1) 0 ≤ X t 0)
    (add : ∀ t j, X (t+1) (j+1) ≤ X t j + X t (j+1))
    (bands : ∃ m : ℕ, ∀ k : ℕ, ∃ A D : ℕ, k ≤ A ∧
      ∀ j T : ℕ, ∃ i : ℕ, j ≤ i ∧ i ≤ j+D ∧
        ∀ t < T, X t i ≤ A+k → A < X (t+1) i → X (t+1) i ≤ X t i + m) :
    ∃ C, ∀ t j, X t j ≤ C := by
  obtain ⟨m,hm⟩ := bands
  obtain ⟨P,hP⟩ := gaps m
  obtain ⟨A,D,hA,quiet⟩ := hm (P+K)
  obtain ⟨L,lo,hi,gap⟩ := hP A
  obtain ⟨C,hC⟩ := spread gaps K L D
  refine ⟨C,fun T j => ?_⟩
  have reach (i : ℕ) (left : i ≤ j) (dist : j ≤ i+D)
      (sm : ∀ t ≤ T, X t i ≤ L) : X T j ≤ C := by
    have := hC X T i initial image add sm (j-i) (by omega) T le_rfl
    rwa [Nat.add_sub_of_le left] at this
  by_cases near : j ≤ D
  · apply reach 0 (Nat.zero_le _) (by omega)
    intro t ht
    induction t with
    | zero => exact (initial _).trans (by omega)
    | succ t ih => exact (edge t).trans (ih (by omega))
  obtain ⟨i,li,ri,slow⟩ := quiet (j-D) T
  apply reach i (by omega) (by omega)
  apply trap (Y:=fun t => X t i) (m:=m) ((initial _).trans (by omega)) lo
    (by omega : L ≤ A+(P+K)) _ slow
  intro t
  obtain ⟨n,e⟩ := image t i
  rw [e]
  exact gap n

lemma sf_le (x : ℕ) : sqfPart x ≤ x := Nat.div_le_self _ _

@[simp] lemma sf_zero : sqfPart 0 = 0 := Nat.eq_zero_of_le_zero (sf_le _)

lemma init_le (s : List ℕ) (j : ℕ) : s[j]?.getD 0 ≤ s.sum := by
  by_cases lt : j < s.length
  · rw [List.getElem?_eq_getElem lt]
    exact List.le_sum_of_mem (List.getElem_mem lt)
  simp [List.getElem?_eq_none (le_of_not_gt lt)]

lemma zip (x y : List ℕ) (same : x.length=y.length) (j : ℕ) :
    (List.zipWith (· + ·) x y)[j]?.getD 0 = x[j]?.getD 0 + y[j]?.getD 0 := by
  rw [List.getElem?_zipWith]
  by_cases lt : j < x.length
  · rw [List.getElem?_eq_getElem lt,List.getElem?_eq_getElem (by omega : j<y.length)]
    rfl
  rw [List.getElem?_eq_none (by omega : x.length ≤ j),
    List.getElem?_eq_none (by omega : y.length ≤ j)]
  rfl

lemma pad (x : List ℕ) (j : ℕ) : (x++[0])[j]?.getD 0 = x[j]?.getD 0 := by
  rw [List.getElem?_append]
  split
  · rfl
  next h =>
    rw [List.getElem?_eq_none (by omega : x.length ≤ j)]
    cases j-x.length <;> simp

lemma mapped (s : List ℕ) (j : ℕ) :
    (s.map sqfPart)[j]?.getD 0 = sqfPart (s[j]?.getD 0) := by
  rw [List.getElem?_map]
  cases s[j]? <;> simp

lemma parents (s : List ℕ) :
    (nextRow s)[0]?.getD 0 = sqfPart (s[0]?.getD 0) ∧
    ∀ j : ℕ, (nextRow s)[j+1]?.getD 0 =
      sqfPart (s[j]?.getD 0) + sqfPart (s[j+1]?.getD 0) := by
  have step (i : ℕ) : (nextRow s)[i]?.getD 0 =
      (0::s.map sqfPart)[i]?.getD 0 + sqfPart (s[i]?.getD 0) := by
    rw [nextRow,zip _ _ (by simp),pad,mapped]
  constructor
  · rw [step,show (0::s.map sqfPart)[0]?.getD 0 = 0 from rfl,zero_add]
  intro j
  rw [step,show (0::s.map sqfPart)[j+1]?.getD 0 =
    (s.map sqfPart)[j]?.getD 0 from rfl,mapped]

theorem main : H1 → H2 → type_of% @OMA.S_mo_326138.main := by
  intro gaps localBound s ne pos
  let X := fun t i : ℕ => sqfPart ((row s t)[i]?.getD 0)
  have initial (j : ℕ) : X 0 j ≤ s.sum := (sf_le _).trans (init_le s j)
  have edge (t : ℕ) : X (t+1) 0 ≤ X t 0 := by
    apply (sf_le _).trans
    rw [row,(parents _).1]
  have add (t j : ℕ) : X (t+1) (j+1) ≤ X t j + X t (j+1) := by
    apply (sf_le _).trans
    rw [row,(parents _).2]
  obtain ⟨C,hC⟩ := rectangle gaps X initial
    (fun t j => ⟨(row s t)[j]?.getD 0,rfl⟩) edge add (localBound s ne pos)
  refine ⟨s.sum+2*C+1,fun t x hx => ?_⟩
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hx
  have he : (row s t)[i]?.getD 0 = x := by rw [List.getElem?_eq_getElem hi];exact eq
  cases t with
  | zero =>
    rw [row] at he
    have := init_le s i
    omega
  | succ t =>
    rw [row] at he
    cases i with
    | zero =>
      rw [(parents _).1] at he
      change X t 0 = x at he
      have := hC t 0
      omega
    | succ i =>
      rw [(parents _).2] at he
      change X t i + X t (i+1) = x at he
      have := hC t i
      have := hC t (i+1)
      omega

end OMA.R_mo_326138_R2
