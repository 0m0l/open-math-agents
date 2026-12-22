import OMAStatements.S_wp_are_infinite_sequences_of_flips_possible_in_dimensions_greater_than_3

/-! Termination via difficulty. Index exceptional divisors by their normalized order functions on the function field, to avoid counting representatives on different models. Count only discrepancies below one. The prefix bound controls the number of steps with codimension-two exceptions on the flipped side. -/

-- Reduction wp-are-infinite-sequences-of-flips-possible-in-dimensions-greater-than-3.R2 of Are infinite sequences of flips possible in dimensions greater than 3?
-- Credit: @minimumnz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_wp_are_infinite_sequences_of_flips_possible_in_dimensions_greater_than_3_R2

open AlgebraicGeometry CategoryTheory Order TopologicalSpace
open scoped AlgebraicGeometry
open OMA.S_wp_are_infinite_sequences_of_flips_possible_in_dimensions_greater_than_3

/-- Independence of the scaled discrepancy from the representing model,
coordinate order witness and choice of Cartier chart. -/
def H1 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (d : ℕ), 4 ≤ d →
    letI : ∀ V : ProjectiveVariety K, IsIntegral V.X := fun V => V.integral
    letI : ∀ V : ProjectiveVariety K, IsLocallyNoetherian V.X := fun V => V.noetherian
    let R := fun (A : TerminalVariety K d) (v : A.V.X.functionField → ℤ) (a : ℤ) =>
      ∃ (Y : Scheme) (hy : IsIntegral Y) (hn : IsLocallyNoetherian Y),
        letI := hy
        letI := hn
        ∃
        (g : Y ⟶ A.V.X) (h : g (genericPoint Y) = genericPoint A.V.X),
        IsProper g ∧ Smooth (g ≫ A.V.base) ∧ Function.Bijective (pullbackFunction g h) ∧
        ∃ y : Y, coheight y = 1 ∧ 2 ≤ coheight (g y) ∧
          v = (fun z => Scheme.ord (pullbackFunction g h z) y) ∧
          ∃ (i : Fin A.canonical.size) (k : ℤ), g y ∈ A.canonical.U i ∧
            HasFormOrder (g ≫ A.V.base)
              (rationalForm (g ≫ A.V.base) (pullbackFunction g h ∘ A.v)) y k ∧
            a = (A.multiple : ℤ) * k - Scheme.ord
              (pullbackFunction g h (A.canonical.equation i).val) y
    ∀ A v a b, R A v a → R A v b → a = b

/-- Finiteness on one model below discrepancy one. -/
def H2 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (d : ℕ), 4 ≤ d →
    letI : ∀ V : ProjectiveVariety K, IsIntegral V.X := fun V => V.integral
    letI : ∀ V : ProjectiveVariety K, IsLocallyNoetherian V.X := fun V => V.noetherian
    let R := fun (A : TerminalVariety K d) (v : A.V.X.functionField → ℤ) (a : ℤ) =>
      ∃ (Y : Scheme) (hy : IsIntegral Y) (hn : IsLocallyNoetherian Y),
        letI := hy
        letI := hn
        ∃
        (g : Y ⟶ A.V.X) (h : g (genericPoint Y) = genericPoint A.V.X),
        IsProper g ∧ Smooth (g ≫ A.V.base) ∧ Function.Bijective (pullbackFunction g h) ∧
        ∃ y : Y, coheight y = 1 ∧ 2 ≤ coheight (g y) ∧
          v = (fun z => Scheme.ord (pullbackFunction g h z) y) ∧
          ∃ (i : Fin A.canonical.size) (k : ℤ), g y ∈ A.canonical.U i ∧
            HasFormOrder (g ≫ A.V.base)
              (rationalForm (g ≫ A.V.base) (pullbackFunction g h ∘ A.v)) y k ∧
            a = (A.multiple : ℤ) * k - Scheme.ord
              (pullbackFunction g h (A.canonical.equation i).val) y
    ∀ A : TerminalVariety K d,
      {v | ∃ a, R A v a ∧ a < (A.multiple : ℤ)}.Finite

/-- Single-flip comparison. The equality threshold on the flipped side
corresponds to blowing up a codimension-two component. -/
def H3 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (d : ℕ), 4 ≤ d →
    letI : ∀ V : ProjectiveVariety K, IsIntegral V.X := fun V => V.integral
    letI : ∀ V : ProjectiveVariety K, IsLocallyNoetherian V.X := fun V => V.noetherian
    let R := fun (A : TerminalVariety K d) (v : A.V.X.functionField → ℤ) (a : ℤ) =>
      ∃ (Y : Scheme) (hy : IsIntegral Y) (hn : IsLocallyNoetherian Y),
        letI := hy
        letI := hn
        ∃
        (g : Y ⟶ A.V.X) (h : g (genericPoint Y) = genericPoint A.V.X),
        IsProper g ∧ Smooth (g ≫ A.V.base) ∧ Function.Bijective (pullbackFunction g h) ∧
        ∃ y : Y, coheight y = 1 ∧ 2 ≤ coheight (g y) ∧
          v = (fun z => Scheme.ord (pullbackFunction g h z) y) ∧
          ∃ (i : Fin A.canonical.size) (k : ℤ), g y ∈ A.canonical.U i ∧
            HasFormOrder (g ≫ A.V.base)
              (rationalForm (g ≫ A.V.base) (pullbackFunction g h ∘ A.v)) y k ∧
            a = (A.multiple : ℤ) * k - Scheme.ord
              (pullbackFunction g h (A.canonical.equation i).val) y
    let Good := fun A B : TerminalVariety K d =>
      ∃ (W : ProjectiveVariety K) (f : A.V.X ⟶ W.X) (g : B.V.X ⟶ W.X),
        f ≫ W.base = A.V.base ∧ g ≫ W.base = B.V.base ∧
        IsProper f ∧ IsProper g ∧ IsSmallBirational f ∧ IsSmallBirational g ∧
        RelativePicardOne A.V W f A.canonical ∧ RelativePicardOne B.V W g B.canonical ∧
        HasRelativeDegreeSign A.V W f A.canonical (-1) ∧
        HasRelativeDegreeSign B.V W g B.canonical 1 ∧
        ∀ y : B.V.X, coheight y = 2 → ∃ U : W.X.Opens, g y ∈ U ∧ IsIso (g ∣_ U)
    ∀ A B : TerminalVariety K d, IsFlip A B →
      ∃ e : A.V.X.functionField ≃+* B.V.X.functionField,
        (∀ v b, R B v b → ∃ a, R A (v ∘ e) a ∧ a * B.multiple ≤ b * A.multiple) ∧
        (¬ Good A B → ∃ v a, R B v B.multiple ∧ R A (v ∘ e) a ∧ a < (A.multiple : ℤ))

/-- Only diagrams locally isomorphic at every codimension-two point
on the flipped side. -/
def H4 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (d : ℕ), 4 ≤ d →
    letI : ∀ V : ProjectiveVariety K, IsIntegral V.X := fun V => V.integral
    letI : ∀ V : ProjectiveVariety K, IsLocallyNoetherian V.X := fun V => V.noetherian
    let Good := fun A B : TerminalVariety K d =>
      ∃ (W : ProjectiveVariety K) (f : A.V.X ⟶ W.X) (g : B.V.X ⟶ W.X),
        f ≫ W.base = A.V.base ∧ g ≫ W.base = B.V.base ∧
        IsProper f ∧ IsProper g ∧ IsSmallBirational f ∧ IsSmallBirational g ∧
        RelativePicardOne A.V W f A.canonical ∧ RelativePicardOne B.V W g B.canonical ∧
        HasRelativeDegreeSign A.V W f A.canonical (-1) ∧
        HasRelativeDegreeSign B.V W g B.canonical 1 ∧
        ∀ y : B.V.X, coheight y = 2 → ∃ U : W.X.Opens, g y ∈ U ∧ IsIso (g ∣_ U)
    ¬ ∃ X : ℕ → TerminalVariety K d, ∀ i, Good (X i) (X (i+1))

/-- Compare the two sets of order functions by precomposition. If a new
order is exactly at the cutoff, uniqueness keeps it out of the image
of the low orders on the new model. -/
lemma drop_bound {F G : Type} {r s : ℤ} (hr : 0 < r) (hs : 0 < s)
    (A : (F → ℤ) → ℤ → Prop) (B : (G → ℤ) → ℤ → Prop)
    (uniq : ∀ v a b, B v a → B v b → a = b)
    (fin : {v | ∃ a, A v a ∧ a < r}.Finite)
    (e : F → G) (surj : Function.Surjective e)
    (cmp : ∀ v b, B v b → ∃ a, A (v ∘ e) a ∧ a*s ≤ b*r)
    (P : Prop) [Decidable P]
    (strict : ¬ P → ∃ v a, B v s ∧ A (v ∘ e) a ∧ a < r) :
    {v | ∃ b, B v b ∧ b < s}.ncard + (if P then 0 else 1) ≤
      {v | ∃ a, A v a ∧ a < r}.ncard := by
  let S := {v | ∃ a, A v a ∧ a < r}
  let T := {v | ∃ b, B v b ∧ b < s}
  let f := fun v : G → ℤ => v ∘ e
  have inj : Function.Injective f := by
    intro v w h
    funext y
    obtain ⟨x,rfl⟩ := surj y
    exact congrFun h x
  have sub : f '' T ⊆ S := by
    rintro _ ⟨v,⟨b,hb,hlt⟩,rfl⟩
    obtain ⟨a,ha,h⟩ := cmp v b hb
    refine ⟨a,ha,lt_of_mul_lt_mul_right ?_ hs.le⟩
    exact lt_of_le_of_lt h (by rw [mul_comm r s]; exact mul_lt_mul_of_pos_right hlt hr)
  change T.ncard + _ ≤ S.ncard
  rw [← Set.InjOn.ncard_image (s:=T) inj.injOn]
  split
  · exact Set.ncard_le_ncard sub fin
  · rename_i hp
    obtain ⟨v,a,hv,ha,hlt⟩ := strict hp
    apply Set.ncard_lt_ncard _ fin
    refine ⟨sub,fun h => ?_⟩
    obtain ⟨w,⟨b,hb,hbs⟩,hw⟩ := h (show f v ∈ S from ⟨a,ha,hlt⟩)
    have eq := inj hw
    subst w
    exact hbs.ne (uniq v b s hb hv)

/-- Every exceptional step spends at least one unit of the initial
difficulty, independently of the lengths of stretches of good steps. -/
lemma prefix_bound (D : ℕ → ℕ) (P : ℕ → Prop) [DecidablePred P]
    (step : ∀ i, D (i+1) + (if P i then 0 else 1) ≤ D i) (n : ℕ) :
    D n + ∑ i ∈ Finset.range n, (if P i then 0 else 1) ≤ D 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have := step n
    omega

lemma good_tail (D : ℕ → ℕ) (P : ℕ → Prop) [DecidablePred P]
    (step : ∀ i, D (i+1) + (if P i then 0 else 1) ≤ D i) :
    ∃ N, ∀ i, P (N+i) := by
  classical
  have h : ∃ k, ∃ i, D i = k := ⟨D 0,0,rfl⟩
  obtain ⟨N,hN⟩ := Nat.find_spec h
  have hmin (i) : Nat.find h ≤ D i := Nat.find_min' h ⟨i,rfl⟩
  have he (i) : D (N+i) = Nat.find h := by
    induction i with
    | zero => exact hN
    | succ i ih =>
      have h1 := step (N+i)
      have h2 := hmin (N+i+1)
      change D (N+i+1) = Nat.find h
      omega
  refine ⟨N,fun i => ?_⟩
  by_contra hn
  have h1 := step (N+i)
  rw [if_neg hn,he i] at h1
  have h2 := hmin (N+i+1)
  omega
open AlgebraicGeometry CategoryTheory Order TopologicalSpace
open scoped AlgebraicGeometry
open OMA.S_wp_are_infinite_sequences_of_flips_possible_in_dimensions_greater_than_3
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_wp_are_infinite_sequences_of_flips_possible_in_dimensions_greater_than_3.main := by
  classical
  rintro h1 h2 h3 h4 K _ _ _ d hd ⟨X,hX⟩
  letI : ∀ V : ProjectiveVariety K, IsIntegral V.X := fun V => V.integral
  letI : ∀ V : ProjectiveVariety K, IsLocallyNoetherian V.X := fun V => V.noetherian
  let R := fun (A : TerminalVariety K d) (v : A.V.X.functionField → ℤ) (a : ℤ) =>
    ∃ (Y : Scheme) (hy : IsIntegral Y) (hn : IsLocallyNoetherian Y),
      letI := hy
      letI := hn
      ∃
      (g : Y ⟶ A.V.X) (h : g (genericPoint Y) = genericPoint A.V.X),
      IsProper g ∧ Smooth (g ≫ A.V.base) ∧ Function.Bijective (pullbackFunction g h) ∧
      ∃ y : Y, coheight y = 1 ∧ 2 ≤ coheight (g y) ∧
        v = (fun z => Scheme.ord (pullbackFunction g h z) y) ∧
        ∃ (i : Fin A.canonical.size) (k : ℤ), g y ∈ A.canonical.U i ∧
          HasFormOrder (g ≫ A.V.base)
            (rationalForm (g ≫ A.V.base) (pullbackFunction g h ∘ A.v)) y k ∧
          a = (A.multiple : ℤ) * k - Scheme.ord
            (pullbackFunction g h (A.canonical.equation i).val) y
  let Good := fun A B : TerminalVariety K d =>
    ∃ (W : ProjectiveVariety K) (f : A.V.X ⟶ W.X) (g : B.V.X ⟶ W.X),
      f ≫ W.base = A.V.base ∧ g ≫ W.base = B.V.base ∧
      IsProper f ∧ IsProper g ∧ IsSmallBirational f ∧ IsSmallBirational g ∧
      RelativePicardOne A.V W f A.canonical ∧ RelativePicardOne B.V W g B.canonical ∧
      HasRelativeDegreeSign A.V W f A.canonical (-1) ∧
      HasRelativeDegreeSign B.V W g B.canonical 1 ∧
      ∀ y : B.V.X, coheight y = 2 → ∃ U : W.X.Opens, g y ∈ U ∧ IsIso (g ∣_ U)
  let D (i : ℕ) := {v | ∃ a, R (X i) v a ∧ a < ((X i).multiple : ℤ)}.ncard
  let P (i : ℕ) := Good (X i) (X (i+1))
  have step (i : ℕ) : D (i+1) + (if P i then 0 else 1) ≤ D i := by
    obtain ⟨e,cmp,strict⟩ := h3 K d hd (X i) (X (i+1)) (hX i)
    exact drop_bound (r:=((X i).multiple : ℤ)) (s:=((X (i+1)).multiple : ℤ))
      (by exact_mod_cast (X i).positive) (by exact_mod_cast (X (i+1)).positive)
      (R (X i)) (R (X (i+1))) (h1 K d hd (X (i+1))) (h2 K d hd (X i))
      e e.surjective cmp (P i) strict
  obtain ⟨N,hN⟩ := good_tail D P step
  exact h4 K d hd ⟨fun i => X (N+i),fun i => hN i⟩
end OMA.R_wp_are_infinite_sequences_of_flips_possible_in_dimensions_greater_than_3_R2
