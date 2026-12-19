import OMAStatements.S_mo_443369
/- References:
Benjamin Klopsch and Martyn Quick, Example 6.17, Pacific Journal of Mathematics 325 (2023), https://msp.org/pjm/2023/325-1/pjm-v325-n1-p07-s.pdf#page=36
YCor, Quotients of pro-p groups linear over a complete Noetherian local ring (2023), https://mathoverflow.net/a/440948
-/
import Mathlib

open scoped PowerSeries.WithPiTopology

namespace OMA.P443369
open PowerSeries Matrix

abbrev Mat (ι A : Type*) := Matrix ι ι (PowerSeries A)

noncomputable def matrixCoeff {ι A : Type*} [Semiring A] (k : ℕ) : Mat ι A →+ Matrix ι ι A where
  toFun M := M.map (coeff k)
  map_zero' := by ext i j; simp
  map_add' M N := by ext i j; simp

lemma matrixCoeff_apply {ι A : Type*} [Semiring A] (k : ℕ) (M : Mat ι A) (i j : ι) :
    matrixCoeff k M i j = coeff k (M i j) := rfl

lemma matrixCoeff_mul {ι A : Type*} [Fintype ι] [Semiring A] (k : ℕ) (M N : Mat ι A) :
    matrixCoeff k (M * N) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, matrixCoeff p.1 M * matrixCoeff p.2 N := by
  ext i j
  simp only [matrixCoeff_apply, Matrix.mul_apply, map_sum, PowerSeries.coeff_mul, Matrix.sum_apply]
  exact Finset.sum_comm

def ZeroBelow {ι A : Type*} [Semiring A] (n : ℕ) (M : Mat ι A) :=
  ∀ k < n, matrixCoeff k M = 0

lemma matrixCoeff_mul_low {ι A : Type*} [Fintype ι] [Semiring A] {m n k : ℕ}
    {M N : Mat ι A} (hM : ZeroBelow m M) (hN : ZeroBelow n N) (hk : k < m + n) :
    matrixCoeff k (M * N) = 0 := by
  rw [matrixCoeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  by_cases h : p.1 < m
  · rw [hM _ h, zero_mul]
  · rw [hN _ (by omega), mul_zero]

lemma matrixCoeff_mul_top {ι A : Type*} [Fintype ι] [Semiring A] {m n : ℕ}
    {M N : Mat ι A} (hM : ZeroBelow m M) (hN : ZeroBelow n N) :
    matrixCoeff (m + n) (M * N) = matrixCoeff m M * matrixCoeff n N := by
  rw [matrixCoeff_mul, Finset.sum_eq_single (m, n)]
  · intro p hp hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases h : p.1 < m
    · rw [hM _ h, zero_mul]
    · have h' : p.2 < n := by
        by_contra! h'
        exact hne (Prod.ext (by omega) (by omega))
      rw [hN _ h', mul_zero]
  · simp

lemma matrixCoeff_one_zero {ι A : Type*} [DecidableEq ι] [Semiring A] :
    matrixCoeff 0 (1 : Mat ι A) = 1 := by
  ext i j
  rw [matrixCoeff_apply, Matrix.one_apply, Matrix.one_apply]
  split <;> simp [PowerSeries.coeff_zero_eq_constantCoeff]

lemma matrixCoeff_one_pos {ι A : Type*} [DecidableEq ι] [Semiring A] {k : ℕ} (hk : 0 < k) :
    matrixCoeff k (1 : Mat ι A) = 0 := by
  ext i j
  rw [matrixCoeff_apply, Matrix.one_apply, Matrix.zero_apply]
  split <;> simp [Nat.ne_of_gt hk]


/- The X-adic congruence filtration and its leading trace-zero matrices. -/

abbrev SL (A : Type*) [CommRing A] := Matrix.SpecialLinearGroup (Fin 2) (PowerSeries A)

noncomputable def delta {A : Type*} [CommRing A] (g : SL A) : Mat (Fin 2) A :=
  (g : Mat (Fin 2) A) - 1

lemma delta_mul {A : Type*} [CommRing A] (g h : SL A) :
    delta (g * h) = delta g + delta h + delta g * delta h := by
  rw [delta, Matrix.SpecialLinearGroup.coe_mul]
  unfold delta
  noncomm_ring

lemma delta_one {A : Type*} [CommRing A] : delta (1 : SL A) = 0 := sub_self _

lemma delta_inv {A : Type*} [CommRing A] (g : SL A) :
    delta g⁻¹ = -(delta g * (g⁻¹ : SL A).val) := by
  have h : (g : Mat (Fin 2) A) * (g⁻¹ : SL A).val = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]
    rfl
  simp only [delta, sub_mul, one_mul, h, neg_sub]

def AtLevel {A : Type*} [CommRing A] (n : ℕ) (g : SL A) :=
  ZeroBelow n (delta g)

lemma atLevel_one {A : Type*} [CommRing A] (n : ℕ) : AtLevel n (1 : SL A) := by
  intro k hk
  simp only [delta_one, map_zero]

lemma atLevel_mul {A : Type*} [CommRing A] {n : ℕ} {g h : SL A}
    (hg : AtLevel n g) (hh : AtLevel n h) : AtLevel n (g * h) := by
  intro k hk
  simp only [delta_mul, map_add, hg _ hk, hh _ hk, matrixCoeff_mul_low hg hh (by omega : k < n + n), add_zero]

lemma atLevel_inv {A : Type*} [CommRing A] {n : ℕ} {g : SL A}
    (hg : AtLevel n g) : AtLevel n g⁻¹ := by
  intro k hk
  rw [delta_inv, map_neg, matrixCoeff_mul_low (n := 0) hg (by intro j hj; omega) (by omega), neg_zero]

noncomputable def level (A : Type*) [CommRing A] (n : ℕ) : Subgroup (SL A) where
  carrier := {g | AtLevel n g}
  one_mem' := atLevel_one n
  mul_mem' := atLevel_mul
  inv_mem' := atLevel_inv

abbrev Cong (A : Type*) [CommRing A] := ↥(level A 1)

lemma atLevel_add_coeff {A : Type*} [CommRing A] {n : ℕ} {g h : SL A}
    (hn : 0 < n) (hg : AtLevel n g) (hh : AtLevel n h) :
    matrixCoeff n (delta (g*h)) = matrixCoeff n (delta g) + matrixCoeff n (delta h) := by
  simp only [delta_mul, map_add, matrixCoeff_mul_low hg hh (by omega : n < n+n), add_zero]

lemma atLevel_sub_coeff {A : Type*} [CommRing A] {n : ℕ} {g h : SL A}
    (hn : 0 < n) (hg : AtLevel n g) (hh : AtLevel n h)
    (heq : matrixCoeff n (delta g) = matrixCoeff n (delta h)) :
    AtLevel (n+1) (g⁻¹ * h) := by
  have hi := atLevel_inv hg
  have key : matrixCoeff n (delta g⁻¹) + matrixCoeff n (delta g) = 0 := by
    simpa only [inv_mul_cancel, delta_one, map_zero] using (atLevel_add_coeff hn hi hg).symm
  intro k hk
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
  · exact atLevel_mul hi hh k hlt
  · rw [atLevel_add_coeff hn hi hh, ← heq, key]

lemma atLevel_mono {A : Type*} [CommRing A] {m n : ℕ} {g : SL A}
    (h : m ≤ n) (hg : AtLevel n g) : AtLevel m g :=
  fun _ hk => hg _ (lt_of_lt_of_le hk h)

lemma atLevel_constant {A : Type*} [CommRing A] {g : SL A} (hg : AtLevel 1 g) :
    matrixCoeff 0 (g : Mat (Fin 2) A) = 1 := by
  have h := hg 0 Nat.zero_lt_one
  simpa only [delta, map_sub, matrixCoeff_one_zero, sub_eq_zero] using h

def bracket {B : Type*} [Ring B] (a b : B) : B := a * b - b * a

def comm {G : Type*} [Group G] (g h : G) : G := g * h * g⁻¹ * h⁻¹

lemma delta_comm {A : Type*} [CommRing A] (g h : SL A) :
    delta (comm g h) =
      bracket (delta g) (delta h) * ((g⁻¹ * h⁻¹ : SL A) : Mat (Fin 2) A) := by
  have he : bracket (delta g) (delta h) =
      ((g * h : SL A) : Mat (Fin 2) A) - ((h * g : SL A) : Mat (Fin 2) A) := by
    simp only [bracket, delta, Matrix.SpecialLinearGroup.coe_mul]
    noncomm_ring
  rw [he, sub_mul, ← Matrix.SpecialLinearGroup.coe_mul, ← Matrix.SpecialLinearGroup.coe_mul]
  rw [show h * g * (g⁻¹ * h⁻¹) = 1 by group]
  simp only [delta, comm, Matrix.SpecialLinearGroup.coe_mul, mul_assoc]
  rfl

lemma atLevel_comm {A : Type*} [CommRing A] {m n : ℕ} {g h : SL A}
    (hm : 0 < m) (hn : 0 < n) (hg : AtLevel m g) (hh : AtLevel n h) :
    AtLevel (m+n) (comm g h) ∧
      matrixCoeff (m+n) (delta (comm g h)) = bracket (matrixCoeff m (delta g)) (matrixCoeff n (delta h)) := by
  have hlow : ZeroBelow (m+n) (bracket (delta g) (delta h)) := by
    intro k hk
    rw [bracket, map_sub, matrixCoeff_mul_low hg hh hk, matrixCoeff_mul_low hh hg (by omega), sub_zero]
  have htop : matrixCoeff (m+n) (bracket (delta g) (delta h)) =
      bracket (matrixCoeff m (delta g)) (matrixCoeff n (delta h)) := by
    unfold bracket
    rw [map_sub, matrixCoeff_mul_top hg hh, Nat.add_comm m n, matrixCoeff_mul_top hh hg]
  have hz : ZeroBelow 0 ((g⁻¹ * h⁻¹ : SL A) : Mat (Fin 2) A) := by
    intro k hk
    omega
  have hc := atLevel_constant (atLevel_mul (atLevel_inv (atLevel_mono hm hg))
    (atLevel_inv (atLevel_mono hn hh)))
  constructor
  · intro k hk
    rw [delta_comm, matrixCoeff_mul_low hlow hz (by omega)]
  · rw [delta_comm]
    simpa only [add_zero, hc, mul_one, htop] using matrixCoeff_mul_top hlow hz

lemma atLevel_trace {A : Type*} [CommRing A] {n : ℕ} {g : SL A}
    (hn : 0 < n) (hg : AtLevel n g) :
    matrixCoeff n (delta g) 0 0 + matrixCoeff n (delta g) 1 1 = 0 := by
  let D := delta g
  have he : (g : Mat (Fin 2) A) = 1 + D := by dsimp [D, delta]; abel
  have hd := Matrix.SpecialLinearGroup.det_coe g
  rw [he, Matrix.det_fin_two] at hd
  have hne : (1 : Fin 2) ≠ 0 := by decide
  simp only [Matrix.add_apply, Matrix.one_apply, Fin.zero_ne_one, hne,
    if_true, if_false, zero_add] at hd
  have heq : D 0 0 + D 1 1 + (D 0 0 * D 1 1 - D 0 1 * D 1 0) = 0 := by
    linear_combination hd
  have hprod (i j k l : Fin 2) : coeff n (D i j * D k l) = 0 := by
    rw [PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases h : p.1 < n
    · have h' := congrArg (fun M : Matrix (Fin 2) (Fin 2) A => M i j) (hg _ h)
      change coeff p.1 (D i j) = 0 at h'
      rw [h', zero_mul]
    · have h' := congrArg (fun M : Matrix (Fin 2) (Fin 2) A => M k l) (hg p.2 (by omega))
      change coeff p.2 (D k l) = 0 at h'
      rw [h', mul_zero]
  have h := congrArg (coeff n) heq
  simpa only [map_add, map_sub, map_zero, hprod, sub_zero, add_zero, matrixCoeff_apply] using h


def traceZeroMatrix {A : Type*} [Ring A] (a b c : A) : Matrix (Fin 2) (Fin 2) A := !![a, b; c, -a]

def diagH {A : Type*} [Ring A] : Matrix (Fin 2) (Fin 2) A := traceZeroMatrix 1 0 0

def upperE {A : Type*} [Ring A] : Matrix (Fin 2) (Fin 2) A := traceZeroMatrix 0 1 0

def lowerF {A : Type*} [Ring A] : Matrix (Fin 2) (Fin 2) A := traceZeroMatrix 0 0 1

lemma tf_sum {A : Type*} [CommRing A] (a b c : A) :
    a • diagH + b • upperE + c • lowerF = traceZeroMatrix a b c := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagH, upperE, lowerF, traceZeroMatrix]

lemma tf_coords {A : Type*} [Ring A] (M : Matrix (Fin 2) (Fin 2) A)
    (h : M 0 0 + M 1 1 = 0) : traceZeroMatrix (M 0 0) (M 0 1) (M 1 0) = M := by
  have h' : -M 0 0 = M 1 1 := by
    rw [neg_eq_iff_add_eq_zero]
    exact h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [traceZeroMatrix, h']

lemma bracket_tf {A : Type*} [CommRing A] (a b c x y z : A) :
    bracket (traceZeroMatrix a b c) (traceZeroMatrix x y z) = traceZeroMatrix (b*z-c*y) (2*(a*y-b*x)) (2*(c*x-a*z)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bracket, traceZeroMatrix] <;> ring

noncomputable def upper {A : Type*} [CommRing A] (x : PowerSeries A) : SL A :=
  ⟨!![1, x; 0, 1], by simp [Matrix.det_fin_two]⟩

noncomputable def lower {A : Type*} [CommRing A] (x : PowerSeries A) : SL A :=
  ⟨!![1, 0; x, 1], by simp [Matrix.det_fin_two]⟩

noncomputable def diagonalLift {A : Type*} [CommRing A] (x : PowerSeries A) : SL A :=
  ⟨!![1+x, x; -x, 1-x], by simp [Matrix.det_fin_two]; ring⟩

lemma delta_upper {A : Type*} [CommRing A] (x : PowerSeries A) :
    delta (upper x) = traceZeroMatrix 0 x 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [delta, upper, traceZeroMatrix]

lemma delta_lower {A : Type*} [CommRing A] (x : PowerSeries A) :
    delta (lower x) = traceZeroMatrix 0 0 x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [delta, lower, traceZeroMatrix]

lemma delta_diagonalLift {A : Type*} [CommRing A] (x : PowerSeries A) :
    delta (diagonalLift x) = traceZeroMatrix x x (-x) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [delta, diagonalLift, traceZeroMatrix]

lemma matrixCoeff_tf {A : Type*} [CommRing A] (k : ℕ) (a b c : PowerSeries A) :
    matrixCoeff k (traceZeroMatrix a b c) = traceZeroMatrix (coeff k a) (coeff k b) (coeff k c) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [traceZeroMatrix, matrixCoeff_apply]

lemma layer_upper {A : Type*} [CommRing A] (n : ℕ) (a : A) :
    AtLevel n (upper (monomial n a)) ∧ matrixCoeff n (delta (upper (monomial n a))) = traceZeroMatrix 0 a 0 := by
  constructor
  · intro k hk
    rw [delta_upper, matrixCoeff_tf]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [PowerSeries.coeff_monomial, Nat.ne_of_lt hk, traceZeroMatrix]
  · simp [delta_upper, matrixCoeff_tf]

lemma layer_lower {A : Type*} [CommRing A] (n : ℕ) (a : A) :
    AtLevel n (lower (monomial n a)) ∧ matrixCoeff n (delta (lower (monomial n a))) = traceZeroMatrix 0 0 a := by
  constructor
  · intro k hk
    rw [delta_lower, matrixCoeff_tf]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [PowerSeries.coeff_monomial, Nat.ne_of_lt hk, traceZeroMatrix]
  · simp [delta_lower, matrixCoeff_tf]

lemma layer_diag {A : Type*} [CommRing A] (n : ℕ) (a : A) :
    AtLevel n (diagonalLift (monomial n a)) ∧
      matrixCoeff n (delta (diagonalLift (monomial n a))) = traceZeroMatrix a a (-a) := by
  constructor
  · intro k hk
    rw [delta_diagonalLift, matrixCoeff_tf]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [PowerSeries.coeff_monomial, Nat.ne_of_lt hk, traceZeroMatrix]
  · simp [delta_diagonalLift, matrixCoeff_tf]

lemma exists_layer {A : Type*} [CommRing A] {n : ℕ} (hn : 0 < n) (a b c : A) :
    ∃ g : SL A, AtLevel n g ∧ matrixCoeff n (delta g) = traceZeroMatrix a b c := by
  let g := upper (monomial n (b - a))
  let h := lower (monomial n (c + a))
  let j := diagonalLift (monomial n a)
  have hg := layer_upper n (b - a)
  have hh := layer_lower n (c + a)
  have hj := layer_diag n a
  refine ⟨g * h * j, atLevel_mul (atLevel_mul hg.1 hh.1) hj.1, ?_⟩
  change matrixCoeff n (delta ((upper _ * lower _) * diagonalLift _)) = _
  rw [atLevel_add_coeff hn (atLevel_mul hg.1 hh.1) hj.1, atLevel_add_coeff hn hg.1 hh.1,
    hg.2, hh.2, hj.2]
  ext i l
  fin_cases i <;> fin_cases l <;> simp [traceZeroMatrix]

lemma atLevel_pow_coeff {A : Type*} [CommRing A] {n : ℕ} {g : SL A}
    (hn : 0 < n) (hg : AtLevel n g) (e : ℕ) :
    AtLevel n (g^e) ∧ matrixCoeff n (delta (g^e)) = e • matrixCoeff n (delta g) := by
  induction e with
  | zero => simpa [delta_one] using atLevel_one (A := A) n
  | succ e ih =>
    rw [pow_succ]
    refine ⟨atLevel_mul ih.1 hg, ?_⟩
    rw [atLevel_add_coeff hn ih.1 hg, ih.2, succ_nsmul]

def Reaches {A : Type*} [CommRing A] (N : Subgroup (Cong A)) (n : ℕ)
    (v : Matrix (Fin 2) (Fin 2) A) :=
  ∃ g ∈ N, AtLevel n g.val ∧ matrixCoeff n (delta g.val) = v

lemma reaches_add {A : Type*} [CommRing A] {N : Subgroup (Cong A)} {n : ℕ} (hn : 0 < n)
    {u v : Matrix (Fin 2) (Fin 2) A} (hu : Reaches N n u) (hv : Reaches N n v) :
    Reaches N n (u+v) := by
  rcases hu with ⟨g, hg, hgl, hgv⟩
  rcases hv with ⟨h, hh, hhl, hhv⟩
  exact ⟨g*h, N.mul_mem hg hh, atLevel_mul hgl hhl,
    (atLevel_add_coeff hn hgl hhl).trans (by rw [hgv, hhv])⟩

lemma reaches_smul {q : ℕ} [NeZero q] {N : Subgroup (Cong (ZMod q))} {n : ℕ} (hn : 0 < n)
    {u : Matrix (Fin 2) (Fin 2) (ZMod q)} (a : ZMod q) (hu : Reaches N n u) :
    Reaches N n (a • u) := by
  rcases hu with ⟨g, hg, hgl, hgv⟩
  have h := atLevel_pow_coeff hn hgl a.val
  refine ⟨g^a.val, N.pow_mem hg _, h.1, ?_⟩
  change matrixCoeff n (delta (g.val ^ a.val)) = _
  rw [h.2, hgv]
  ext i j
  simp [nsmul_eq_mul]

lemma reaches_comm {A : Type*} [CommRing A] {N : Subgroup (Cong A)}
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {u v : Matrix (Fin 2) (Fin 2) A}
    (hu : Reaches N m u) (hv : Reaches N n v) :
    Reaches N (m+n) (bracket u v) := by
  rcases hu with ⟨g, hg, hgl, hgv⟩
  rcases hv with ⟨h, hh, hhl, hhv⟩
  have hcomm := atLevel_comm hm hn hgl hhl
  exact ⟨comm g h, N.mul_mem (N.mul_mem (N.mul_mem hg hh) (N.inv_mem hg)) (N.inv_mem hh),
    hcomm.1, hcomm.2.trans (by rw [hgv, hhv])⟩

lemma reaches_comm_normal {A : Type*} [CommRing A] {N : Subgroup (Cong A)} [N.Normal]
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {u v : Matrix (Fin 2) (Fin 2) A}
    (hu : Reaches N m u) (hv : Reaches ⊤ n v) :
    Reaches N (m+n) (bracket u v) := by
  rcases hu with ⟨g, hg, hgl, hgv⟩
  rcases hv with ⟨h, _, hhl, hhv⟩
  have hcomm := atLevel_comm hm hn hgl hhl
  refine ⟨comm g h, ?_, hcomm.1, hcomm.2.trans (by rw [hgv, hhv])⟩
  rw [comm, mul_assoc g h, mul_assoc g]
  exact N.mul_mem hg (Subgroup.Normal.conj_mem ‹N.Normal› _ (N.inv_mem hg) h)

def Full {A : Type*} [CommRing A] (N : Subgroup (Cong A)) (n : ℕ) :=
  ∀ a b c : A, Reaches N n (traceZeroMatrix a b c)

lemma full_of_basis {q : ℕ} [NeZero q] {N : Subgroup (Cong (ZMod q))} {n : ℕ} (hn : 0 < n)
    (hH : Reaches N n diagH) (hE : Reaches N n upperE) (hF : Reaches N n lowerF) : Full N n := by
  intro a b c
  rw [← tf_sum]
  exact reaches_add hn (reaches_add hn (reaches_smul hn a hH) (reaches_smul hn b hE))
    (reaches_smul hn c hF)

lemma full_top {A : Type*} [CommRing A] {n : ℕ} (hn : 0 < n) :
    Full (⊤ : Subgroup (Cong A)) n := by
  intro a b c
  obtain ⟨g, hg, hgc⟩ := exists_layer hn a b c
  exact ⟨⟨g, atLevel_mono hn hg⟩, Subgroup.mem_top _, hg, hgc⟩

open Filter Topology Ideal IsLocalRing
instance zmodTopology (q : ℕ) : TopologicalSpace (ZMod q) := ⊥

instance zmodDiscrete (q : ℕ) : DiscreteTopology (ZMod q) := ⟨rfl⟩

lemma zmod9_local_aux :
    ∀ a b : ZMod 9, a + b = 1 → (∃ c : ZMod 9, a * c = 1) ∨ ∃ c : ZMod 9, b * c = 1 := by
  decide

instance zmod9_local : IsLocalRing (ZMod 9) :=
  { exists_pair_ne := ⟨0, 1, by decide⟩
    isUnit_or_isUnit_of_add_one := fun {a b} h => by
      simpa only [isUnit_iff_exists_inv] using zmod9_local_aux a b h }

lemma zmod9_nonunits_mul_aux :
    ∀ a b : ZMod 9, (¬ ∃ c : ZMod 9, a * c = 1) →
      (¬ ∃ c : ZMod 9, b * c = 1) → a * b = 0 := by
  decide

abbrev R := PowerSeries (ZMod 9)

noncomputable abbrev m : Ideal R := maximalIdeal R

noncomputable def J : Ideal R := Ideal.span {PowerSeries.X}

lemma mem_J_pow (n : ℕ) (f : R) :
    f ∈ J ^ n ↔ ∀ k < n, coeff k f = 0 := by
  rw [J, Ideal.span_singleton_pow, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]

lemma J_le_m : J ≤ m := by
  rw [J, Ideal.span_singleton_le_iff_mem, mem_maximalIdeal, mem_nonunits_iff,
    PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_X]
  exact not_isUnit_zero

lemma m_sq_le_J : m ^ 2 ≤ J := by
  rw [pow_two, Ideal.mul_le]
  intro a ha b hb
  have ha' : ¬ ∃ c : ZMod 9, constantCoeff a * c = 1 := by
    rwa [mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff,
      isUnit_iff_exists_inv] at ha
  have hb' : ¬ ∃ c : ZMod 9, constantCoeff b * c = 1 := by
    rwa [mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff,
      isUnit_iff_exists_inv] at hb
  rw [← pow_one J, mem_J_pow]
  intro k hk
  have : k = 0 := by omega
  subst k
  simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul] using
    zmod9_nonunits_mul_aux _ _ ha' hb' 

lemma m_cofinal (n : ℕ) : m ^ (2 * n) ≤ J ^ n := by
  rw [pow_mul]
  exact pow_le_pow_left' m_sq_le_J n

lemma complete_R : IsAdicComplete m R := by
  refine { haus' := ?_, prec' := ?_ }
  · intro f hf
    ext k
    have h := hf (2 * (k + 1))
    rw [SModEq.zero, smul_eq_mul, mul_top] at h
    simpa using (mem_J_pow _ _).1 (m_cofinal _ h) k (Nat.lt_succ_self _)
  · intro s hs
    let L : R := PowerSeries.mk fun k => coeff k (s (2 * (k + 1)))
    have hs' {a b : ℕ} (h : a ≤ b) : s a - s b ∈ m ^ a := by
      simpa only [SModEq.sub_mem, smul_eq_mul, mul_top] using hs h
    refine ⟨L, fun n => ?_⟩
    rw [SModEq.sub_mem, smul_eq_mul, mul_top]
    have h₁ := hs' (show n ≤ 2 * (n + 1) by omega)
    have h₂ : s (2 * (n + 1)) - L ∈ J ^ n := by
      apply (mem_J_pow _ _).2
      intro k hk
      have h := hs' (show 2 * (k + 1) ≤ 2 * (n + 1) by omega)
      have h := (mem_J_pow _ _).1 (m_cofinal _ h) k (Nat.lt_succ_self _)
      rw [map_sub, sub_eq_zero] at h ⊢
      simpa [L] using h.symm
    convert Ideal.add_mem _ h₁ (pow_le_pow_left' J_le_m n h₂) using 1
    ring

lemma continuous_to_adic : @Continuous R R inferInstance m.adicTopology id := by
  refine (@continuous_iff_continuousAt R R inferInstance m.adicTopology _).mpr fun x => ?_
  change Filter.Tendsto id (𝓝 x) (@nhds R m.adicTopology (id x))
  apply (Ideal.hasBasis_nhds_adic m x).tendsto_right_iff.mpr
  intro n _
  have he : ∀ᶠ y : R in 𝓝 x, ∀ k : Fin n, coeff k y = coeff k x := by
    apply Filter.eventually_all.mpr
    intro k
    exact (PowerSeries.WithPiTopology.continuous_coeff (ZMod 9) k).continuousAt
      (isOpen_discrete _ |>.mem_nhds (Set.mem_singleton _))
  filter_upwards [he] with y hy
  refine ⟨y - x, pow_le_pow_left' J_le_m n ((mem_J_pow _ _).2 ?_), by simp⟩
  exact fun k hk => by simp [hy ⟨k, hk⟩]

lemma continuous_from_adic : @Continuous R R m.adicTopology inferInstance id := by
  refine (@continuous_iff_continuousAt R R m.adicTopology inferInstance _).mpr fun x => ?_
  change Filter.Tendsto id (@nhds R m.adicTopology x) (𝓝 (id x))
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro k
  have he : ∀ᶠ y : R in @nhds R m.adicTopology x, coeff k y = coeff k x := by
    filter_upwards [(Ideal.hasBasis_nhds_adic m x).mem_of_mem (i := 2 * (k + 1)) trivial]
      with y hy
    obtain ⟨d, hd, rfl⟩ := hy
    rw [map_add, (mem_J_pow _ _).1 (m_cofinal _ hd) k (Nat.lt_succ_self _), add_zero]
  exact tendsto_congr' he |>.mpr tendsto_const_nhds

lemma adic_eq_pi : m.adicTopology = (inferInstance : TopologicalSpace R) :=
  le_antisymm (continuous_id_iff_le.mp continuous_from_adic)
    (continuous_id_iff_le.mp continuous_to_adic)



lemma continuous_sl_val {A : Type*} [CommRing A] [TopologicalSpace A] :
    Continuous (fun g : SL A => (g : Mat (Fin 2) A)) := continuous_subtype_val

lemma continuous_cong_val {A : Type*} [CommRing A] [TopologicalSpace A] :
    Continuous (fun g : Cong A => (g.val : Mat (Fin 2) A)) :=
  continuous_sl_val.comp continuous_subtype_val

lemma sl_det_closed {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [T2Space A] : IsClosed {M : Mat (Fin 2) A | M.det = 1} := by
  have h : Continuous (fun M : Mat (Fin 2) A => Matrix.det M) := by
    simp_rw [Matrix.det_fin_two]
    fun_prop
  exact isClosed_eq h continuous_const

instance sl_compact {A : Type*} [CommRing A] [TopologicalSpace A] [DiscreteTopology A]
    [Finite A] : CompactSpace (SL A) := by
  let : CompactSpace A := Finite.compactSpace
  let : CompactSpace (Mat (Fin 2) A) := by
    change CompactSpace (Fin 2 → Fin 2 → (Unit →₀ ℕ) → A)
    infer_instance
  exact isCompact_iff_compactSpace.mp (sl_det_closed (A := A)).isCompact

lemma level_set_eq {A : Type*} [CommRing A] (n : ℕ) :
    (level A n : Set (SL A)) =
      ⋂ k : Fin n, ⋂ i : Fin 2, ⋂ j : Fin 2,
        {g : SL A | coeff k (g.val i j) = coeff k ((1 : Mat (Fin 2) A) i j)} := by
  ext g
  simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · intro hg k i j
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) A => M i j) (hg k k.isLt)
    simp only [delta, map_sub, Matrix.sub_apply, matrixCoeff_apply, Matrix.zero_apply,
      sub_eq_zero] at h
    exact h
  · intro h k hk
    ext i j
    simpa only [delta, map_sub, Matrix.sub_apply, matrixCoeff_apply, Matrix.zero_apply,
      sub_eq_zero] using h ⟨k, hk⟩ i j

lemma continuous_sl_coeff {A : Type*} [CommRing A] [TopologicalSpace A] (k : ℕ) (i j : Fin 2) :
    Continuous (fun g : SL A => coeff k (g.val i j)) :=
  (PowerSeries.WithPiTopology.continuous_coeff A k).comp
    ((continuous_apply j).comp ((continuous_apply i).comp continuous_sl_val))

lemma level_closed {A : Type*} [CommRing A] [TopologicalSpace A] [T2Space A] (n : ℕ) :
    IsClosed (level A n : Set (SL A)) := by
  rw [level_set_eq]
  exact isClosed_iInter fun k => isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_eq (continuous_sl_coeff k i j) continuous_const

lemma level_open {A : Type*} [CommRing A] [TopologicalSpace A] [DiscreteTopology A] (n : ℕ) :
    IsOpen (level A n : Set (SL A)) := by
  rw [level_set_eq]
  exact isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    (isOpen_discrete {_}).preimage (continuous_sl_coeff k i j)

instance cong_compact {A : Type*} [CommRing A] [TopologicalSpace A] [DiscreteTopology A]
    [Finite A] : CompactSpace (Cong A) :=
  isCompact_iff_compactSpace.mp (level_closed (A := A) 1).isCompact

instance cong_t2 {A : Type*} [CommRing A] [TopologicalSpace A] [T2Space A] : T2Space (Cong A) := by
  let : T2Space (Mat (Fin 2) A) := by
    change T2Space (Fin 2 → Fin 2 → (Unit →₀ ℕ) → A)
    infer_instance
  change T2Space {g : {M : Mat (Fin 2) A // Matrix.det M = 1} // (g : SL A) ∈ level A 1}
  infer_instance

instance cong_totallyDisconnected {A : Type*} [CommRing A] [TopologicalSpace A]
    [TotallyDisconnectedSpace A] : TotallyDisconnectedSpace (Cong A) := by
  let : TotallyDisconnectedSpace (Mat (Fin 2) A) := by
    change TotallyDisconnectedSpace (Fin 2 → Fin 2 → (Unit →₀ ℕ) → A)
    infer_instance
  change TotallyDisconnectedSpace
    {g : {M : Mat (Fin 2) A // Matrix.det M = 1} // (g : SL A) ∈ level A 1}
  infer_instance

lemma tendsto_cong_iff {A : Type*} [CommRing A] [TopologicalSpace A] {I : Type*}
    {f : I → Cong A} {l : Filter I} {g : Cong A} :
    Tendsto f l (𝓝 g) ↔ ∀ (i j : Fin 2) (k : ℕ),
      Tendsto (fun x => coeff k ((f x).val.val i j)) l (𝓝 (coeff k (g.val.val i j))) := by
  constructor
  · intro hf i j k
    exact ((continuous_sl_coeff k i j).comp continuous_subtype_val).continuousAt.tendsto.comp hf
  · intro h
    apply tendsto_subtype_rng.mpr
    let fg : I → {M : Mat (Fin 2) A // Matrix.det M = 1} := fun x => (f x).val
    let gg : {M : Mat (Fin 2) A // Matrix.det M = 1} := g.val
    change Tendsto fg l (𝓝 gg)
    apply tendsto_subtype_rng.mpr
    exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto A _ _ _).mpr (h i j)

lemma tendsto_one_of_level {A : Type*} [CommRing A] [TopologicalSpace A] (f : ℕ → Cong A)
    (h : ∀ n, AtLevel n (f n).val) : Tendsto f atTop (𝓝 1) := by
  rw [tendsto_cong_iff]
  intro i j k
  apply tendsto_congr' _ |>.mpr tendsto_const_nhds
  filter_upwards [eventually_ge_atTop (k+1)] with n hn
  have hz := congrArg (fun M : Matrix (Fin 2) (Fin 2) A => M i j) (h n k (by omega))
  change coeff k ((f n).val.val i j) = coeff k ((1 : Mat (Fin 2) A) i j)
  simpa only [delta, map_sub, Matrix.sub_apply, matrixCoeff_apply, Matrix.zero_apply,
    sub_eq_zero] using hz

lemma exists_level_subset {A : Type*} [CommRing A] [TopologicalSpace A] {U : Set (Cong A)}
    (hU : U ∈ 𝓝 1) : ∃ n, ∀ g : Cong A, AtLevel n g.val → g ∈ U := by
  classical
  by_contra! h
  choose g hg hg' using h
  obtain ⟨n, hn⟩ := eventually_atTop.mp (tendsto_one_of_level g hg hU)
  exact hg' n (hn n le_rfl)

lemma finite_quot_of_level {A : Type*} [CommRing A] [TopologicalSpace A] [DiscreteTopology A]
    [Finite A] {N : Subgroup (Cong A)} [N.Normal] (n : ℕ)
    (h : ∀ g : Cong A, AtLevel n g.val → g ∈ N) : Finite (Cong A ⧸ N) := by
  have hopen : IsOpen {g : Cong A | AtLevel n g.val} :=
    (level_open (A := A) n).preimage continuous_subtype_val
  have hone : (1 : Cong A) ∈ {g : Cong A | AtLevel n g.val} := atLevel_one n
  have hN : IsOpen (N : Set (Cong A)) :=
    N.isOpen_of_mem_nhds (mem_of_superset (hopen.mem_nhds hone) (fun g hg => h g hg))
  have hq : IsOpen ({1} : Set (Cong A ⧸ N)) := by
    apply QuotientGroup.isQuotientMap_mk N |>.isOpen_preimage.mp
    convert hN using 1
    ext g
    exact QuotientGroup.eq_one_iff g
  let : DiscreteTopology (Cong A ⧸ N) := discreteTopology_iff_isOpen_singleton_one.mpr hq
  exact finite_of_compact_of_discrete


/- Matching each successive coefficient approximates an element by the closed subgroup. -/

lemma subset_of_full {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    {N : Subgroup (Cong A)} (hN : IsClosed (N : Set (Cong A))) {k : ℕ}
    (hk : 0 < k) (hfull : ∀ n ≥ k, Full N n) (x : Cong A) (hx : AtLevel k x.val) :
    x ∈ N := by
  have happ : ∀ i : ℕ, ∃ g ∈ N, AtLevel (k+i) ((g⁻¹*x : Cong A).val) := by
    intro i
    induction i with
    | zero =>
      exact ⟨1, N.one_mem, by simpa only [add_zero, inv_one, one_mul] using hx⟩
    | succ i ih =>
      obtain ⟨g, hg, hgx⟩ := ih
      let y := g⁻¹*x
      let V := matrixCoeff (k+i) (delta y.val)
      have hV := tf_coords V (atLevel_trace (by omega : 0 < k+i) hgx)
      obtain ⟨j, hj, hjl, hjV⟩ := hfull (k+i) (by omega) (V 0 0) (V 0 1) (V 1 0)
      refine ⟨g*j, N.mul_mem hg hj, ?_⟩
      have h := atLevel_sub_coeff (by omega : 0 < k+i) hjl hgx (hjV.trans hV)
      have he : (g*j)⁻¹ * x = j⁻¹ * y := by dsimp [y]; group
      rw [he]
      exact h
  choose g hg hgl using happ
  have hh := tendsto_one_of_level (fun i => (g i)⁻¹ * x)
    (fun i => atLevel_mono (by omega : i ≤ k+i) (hgl i))
  have hlim : Tendsto g atTop (𝓝 x) := by
    have h := (tendsto_const_nhds (x := x)).mul hh.inv
    have he (i : ℕ) : x * ((g i)⁻¹*x)⁻¹ = g i := by group
    simpa only [inv_one, mul_one, he] using h
  exact hN.mem_of_tendsto hlim (Filter.Eventually.of_forall hg)

lemma exists_first_layer {A : Type*} [CommRing A] (g : Cong A) (hg : g ≠ 1) :
    ∃ n, 0 < n ∧ AtLevel n g.val ∧ matrixCoeff n (delta g.val) ≠ 0 := by
  classical
  have hex : ∃ n, matrixCoeff n (delta g.val) ≠ 0 := by
    by_contra! h
    apply hg
    apply Subtype.ext
    have he : delta g.val = 0 := by
      ext i j k : 2
      exact congrArg (fun M : Matrix (Fin 2) (Fin 2) A => M i j) (h k)
    have he' := sub_eq_zero.mp he
    exact Matrix.SpecialLinearGroup.ext _ _ fun i j =>
      congrArg (fun M : Mat (Fin 2) A => M i j) he'
  have hl : AtLevel (Nat.find hex) g.val := fun k hk => by
    by_contra! h
    exact (Nat.not_lt_of_ge (Nat.find_min' hex h)) hk
  have hn : 0 < Nat.find hex := by
    by_contra! h
    have h0 : Nat.find hex = 0 := by omega
    exact Nat.find_spec hex (h0 ▸ g.property 0 Nat.zero_lt_one)
  exact ⟨_, hn, hl, Nat.find_spec hex⟩

lemma full_succ9 {N : Subgroup (Cong (ZMod 9))} {n : ℕ} (hn : 0 < n)
    (h1 : Full N 1) (h : Full N n) : Full N (n+1) := by
  apply full_of_basis (Nat.succ_pos _)
  · have he : bracket (upperE : Matrix (Fin 2) (Fin 2) (ZMod 9)) lowerF = diagH := by decide
    rw [← he]
    exact reaches_comm hn Nat.zero_lt_one (h 0 1 0) (h1 0 0 1)
  · have he : bracket (traceZeroMatrix 5 0 0 : Matrix (Fin 2) (Fin 2) (ZMod 9)) (traceZeroMatrix 0 1 0) = upperE := by decide
    simpa only [he] using reaches_comm hn Nat.zero_lt_one (h 5 0 0) (h1 0 1 0)
  · have he : bracket (traceZeroMatrix 4 0 0 : Matrix (Fin 2) (Fin 2) (ZMod 9)) (traceZeroMatrix 0 0 1) = lowerF := by decide
    simpa only [he] using reaches_comm hn Nat.zero_lt_one (h 4 0 0) (h1 0 0 1)

lemma fg9 : OMA.S_mo_443369.IsTopFinitelyGenerated (Cong (ZMod 9)) := by
  classical
  obtain ⟨g, hg, hgc⟩ := exists_layer (A := ZMod 9) (n := 1) Nat.zero_lt_one 1 0 0
  obtain ⟨h, hh, hhc⟩ := exists_layer (A := ZMod 9) (n := 1) Nat.zero_lt_one 0 1 0
  obtain ⟨j, hj, hjc⟩ := exists_layer (A := ZMod 9) (n := 1) Nat.zero_lt_one 0 0 1
  let g' : Cong (ZMod 9) := ⟨g, hg⟩
  let h' : Cong (ZMod 9) := ⟨h, hh⟩
  let j' : Cong (ZMod 9) := ⟨j, hj⟩
  let S : Finset (Cong (ZMod 9)) := {g', h', j'}
  let L := Subgroup.closure (S : Set (Cong (ZMod 9)))
  let N := L.topologicalClosure
  have hmem (x : Cong (ZMod 9)) (hx : x ∈ S) : x ∈ N :=
    L.le_topologicalClosure (Subgroup.subset_closure hx)
  have hbase : Full N 1 :=
    full_of_basis Nat.zero_lt_one
      ⟨g', hmem _ (by simp [S]), hg, hgc⟩
      ⟨h', hmem _ (by simp [S]), hh, hhc⟩
      ⟨j', hmem _ (by simp [S]), hj, hjc⟩
  have hfull (n : ℕ) (hn : 1 ≤ n) : Full N n := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    clear hn
    induction k with
    | zero => exact hbase
    | succ k ih => exact full_succ9 (by omega : 0 < 1+k) hbase ih
  refine ⟨S, fun x => ?_⟩
  rw [← Subgroup.topologicalClosure_coe]
  exact subset_of_full (Subgroup.isClosed_topologicalClosure _) Nat.zero_lt_one hfull x x.property

instance prime3 : Fact (Nat.Prime 3) := ⟨by decide⟩

lemma double_brackets :
    ∀ a b c : ZMod 3,
    let v := traceZeroMatrix a b c
    bracket (bracket v diagH) diagH = b • upperE + c • lowerF ∧
    bracket (bracket v diagH) upperE = c • diagH ∧
    bracket (bracket v upperE) upperE = c • upperE ∧
    bracket (bracket v diagH) lowerF = b • diagH ∧
    bracket (bracket v lowerF) lowerF = b • lowerF ∧
    (c = 0 → b = 0 →
      bracket (bracket v upperE) lowerF = (-a) • diagH ∧
      bracket (bracket v upperE) diagH = (-a) • upperE ∧
      bracket (bracket v lowerF) diagH = (-a) • lowerF) := by
  decide

lemma reaches_unscale {N : Subgroup (Cong (ZMod 3))} {n : ℕ} (hn : 0 < n)
    {a : ZMod 3} (ha : a ≠ 0) {v : Matrix (Fin 2) (Fin 2) (ZMod 3)}
    (h : Reaches N n (a • v)) : Reaches N n v := by
  simpa only [smul_smul, inv_mul_cancel₀ ha, one_smul] using reaches_smul hn a⁻¹ h

/- Two commutators with ambient elements fill every sufficiently deep layer. -/

lemma normal_full {N : Subgroup (Cong (ZMod 3))} [N.Normal] {k n : ℕ} (hk : 0 < k)
    (hn : k + 2 ≤ n) {a b c : ZMod 3} (hne : traceZeroMatrix a b c ≠ 0)
    (h : Reaches N k (traceZeroMatrix a b c)) : Full N n := by
  have hn' : 0 < n := by omega
  have hj : 0 < n - k - 1 := by omega
  have get {v w : Matrix (Fin 2) (Fin 2) (ZMod 3)}
      (hv : Reaches ⊤ 1 v) (hw : Reaches ⊤ (n-k-1) w) :
      Reaches N n (bracket (bracket (traceZeroMatrix a b c) v) w) := by
    have he : k+1+(n-k-1) = n := by omega
    rw [← he]
    exact reaches_comm_normal (Nat.succ_pos _) hj
      (reaches_comm_normal hk Nat.zero_lt_one h hv) hw
  obtain ⟨hh, he, hee, hf, hff, hab⟩ := double_brackets a b c
  have getH₁ : Reaches (⊤ : Subgroup (Cong (ZMod 3))) 1 diagH := full_top Nat.zero_lt_one 1 0 0
  have getE₁ : Reaches (⊤ : Subgroup (Cong (ZMod 3))) 1 upperE := full_top Nat.zero_lt_one 0 1 0
  have getF₁ : Reaches (⊤ : Subgroup (Cong (ZMod 3))) 1 lowerF := full_top Nat.zero_lt_one 0 0 1
  have getH : Reaches (⊤ : Subgroup (Cong (ZMod 3))) (n-k-1) diagH := full_top hj 1 0 0
  have getE : Reaches (⊤ : Subgroup (Cong (ZMod 3))) (n-k-1) upperE := full_top hj 0 1 0
  have getF : Reaches (⊤ : Subgroup (Cong (ZMod 3))) (n-k-1) lowerF := full_top hj 0 0 1
  by_cases hc : c = 0
  · by_cases hb : b = 0
    · have ha : a ≠ 0 := by
        intro ha
        apply hne
        rw [ha, hb, hc]
        decide
      obtain ⟨hH, hE, hF⟩ := hab hc hb
      refine full_of_basis hn' (reaches_unscale hn' (neg_ne_zero.mpr ha) ?_)
        (reaches_unscale hn' (neg_ne_zero.mpr ha) ?_)
        (reaches_unscale hn' (neg_ne_zero.mpr ha) ?_)
      · rw [← hH]; exact get getE₁ getF
      · rw [← hE]; exact get getE₁ getH
      · rw [← hF]; exact get getF₁ getH
    · refine full_of_basis hn' (reaches_unscale hn' hb ?_) (reaches_unscale hn' hb ?_)
        (reaches_unscale hn' hb ?_)
      · rw [← hf]; exact get getH₁ getF
      · have h' := get getH₁ getH
        rwa [hh, hc, zero_smul, add_zero] at h'
      · rw [← hff]; exact get getF₁ getF
  · have hE : Reaches N n upperE := reaches_unscale hn' hc (hee ▸ get getE₁ getE)
    refine full_of_basis hn' (reaches_unscale hn' hc (he ▸ get getH₁ getE)) hE
      (reaches_unscale hn' hc ?_)
    have h' := reaches_add hn' (hh ▸ get getH₁ getH) (reaches_smul hn' (-b) hE)
    simpa [neg_smul, add_comm, add_left_comm, add_assoc] using h'

lemma quot_finite3 (N : Subgroup (Cong (ZMod 3))) [N.Normal]
    (hN : IsClosed (N : Set (Cong (ZMod 3)))) (hne : N ≠ ⊥) :
    Finite (Cong (ZMod 3) ⧸ N) := by
  obtain ⟨g, hg, hgn⟩ : ∃ g ∈ N, g ≠ 1 := by
    by_contra! hc
    exact hne (eq_bot_iff.mpr fun g hg => Subgroup.mem_bot.mpr (hc g hg))
  obtain ⟨k, hk, hgl, hgc⟩ := exists_first_layer g hgn
  let V := matrixCoeff k (delta g.val)
  have hV := tf_coords V (atLevel_trace hk hgl)
  refine finite_quot_of_level (k+2) fun x hx => ?_
  refine subset_of_full hN (by omega : 0 < k+2) (fun n hn => ?_) x hx
  exact normal_full hk hn (fun he => hgc (hV.symm.trans he)) ⟨g, hg, hgl, hV.symm⟩

lemma prop3_9 : OMA.S_mo_443369.IsProPGroup 3 (Cong (ZMod 9)) := by
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  intro N hNorm hN
  obtain ⟨k, hk⟩ := exists_level_subset (hN.mem_nhds N.one_mem)
  have hnext {n : ℕ} (hn : 0 < n) {g : SL (ZMod 9)} (hg : AtLevel n g) :
      AtLevel (n+1) (g^9) := by
    have hp := atLevel_pow_coeff hn hg 9
    intro i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact hp.1 _ hlt
    · rw [hp.2]
      ext j l
      simp [nsmul_eq_mul, show (9 : ZMod 9) = 0 by decide]
  have hpow (g : Cong (ZMod 9)) (i : ℕ) : AtLevel (i+1) ((g^(9^i) : Cong (ZMod 9)).val) := by
    induction i with
    | zero =>
      rw [pow_zero, pow_one, zero_add]
      exact g.property
    | succ i ih =>
      rw [pow_succ, pow_mul]
      exact hnext (Nat.succ_pos _) ih
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N x
  refine ⟨2*k, ?_⟩
  rw [pow_mul, show (3:ℕ)^2 = 9 by decide, ← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr (hk _ (atLevel_mono (by omega) (hpow g k)))


/- In characteristic nine, cubing detects each coefficient modulo three in order. -/

def Killed {ι : Type*} (M : Matrix ι ι (ZMod 9)) : Prop :=
  ∀ i j, (3 : ZMod 9) * M i j = 0

lemma killed_entry_mul :
    ∀ a b : ZMod 9, (3 : ZMod 9) * a = 0 → (3 : ZMod 9) * b = 0 → a * b = 0 := by
  decide

lemma killed_mul {ι : Type*} [Fintype ι] {M N : Matrix ι ι (ZMod 9)}
    (hM : Killed M) (hN : Killed N) : M * N = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  exact Finset.sum_eq_zero fun l _ => killed_entry_mul _ _ (hM i l) (hN l j)

lemma cube_commute_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Mat ι (ZMod 9)) (h0 : matrixCoeff 0 M = 0) (h3 : (1 + M) ^ 3 = 1) :
    ∀ k, Killed (matrixCoeff k M) := by
  have hexp : (1 + M) ^ 3 = 1 + (M * M * M + 3 • (M * M) + 3 • M) := by
    simp only [three_nsmul]
    noncomm_ring
  have heq : M * M * M + 3 • (M * M) + 3 • M = 0 := by
    exact add_left_cancel (show 1 + _ = 1 + 0 from by simpa only [hexp, add_zero] using h3)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hsq : ∀ j ≤ k, matrixCoeff j (M * M) = 0 := by
      intro j hj
      rw [matrixCoeff_mul]
      apply Finset.sum_eq_zero
      intro p hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      by_cases h1 : p.1 = 0
      · rw [h1, h0, zero_mul]
      by_cases h2 : p.2 = 0
      · rw [h2, h0, mul_zero]
      exact killed_mul (ih _ (by omega)) (ih _ (by omega))
    have hcub : matrixCoeff k (M * M * M) = 0 := by
      rw [matrixCoeff_mul]
      apply Finset.sum_eq_zero
      intro p hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [hsq _ (by omega), zero_mul]
    have h := congrArg (matrixCoeff k) heq
    rw [map_add, map_add, map_nsmul, map_nsmul, map_zero, hcub, hsq _ le_rfl,
      nsmul_zero, add_zero, zero_add] at h
    intro i j
    have h' := congrArg (fun P : Matrix ι ι (ZMod 9) => P i j) h
    simp only [three_nsmul, Matrix.add_apply, Matrix.zero_apply] at h'
    linear_combination h'

lemma cube_commute {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : Mat ι (ZMod 9)) (hU : matrixCoeff 0 U = 1) (hV : matrixCoeff 0 V = 1)
    (hU3 : U ^ 3 = 1) (hV3 : V ^ 3 = 1) : U * V = V * U := by
  let M := U - 1
  let N := V - 1
  have hu : U = 1 + M := by dsimp [M]; abel
  have hv : V = 1 + N := by dsimp [N]; abel
  have hM : ∀ k, Killed (matrixCoeff k M) :=
    cube_commute_aux M (by simp [M, hU, matrixCoeff_one_zero]) (by rwa [← hu])
  have hN : ∀ k, Killed (matrixCoeff k N) :=
    cube_commute_aux N (by simp [N, hV, matrixCoeff_one_zero]) (by rwa [← hv])
  have aux (A B : Mat ι (ZMod 9)) (hA : ∀ k, Killed (matrixCoeff k A))
      (hB : ∀ k, Killed (matrixCoeff k B)) : A * B = 0 := by
    ext i j k : 2
    change matrixCoeff k (A * B) i j = 0
    rw [matrixCoeff_mul, Finset.sum_eq_zero fun p _ => killed_mul (hA p.1) (hB p.2)]
    rfl
  simp only [hu, hv, add_mul, mul_add, one_mul, mul_one, aux M N hM hN, aux N M hN hM,
    add_zero]
  abel


abbrev G9 := Cong (ZMod 9)

abbrev H3 := Cong (ZMod 3)

noncomputable def redCoeff : ZMod 9 →+* ZMod 3 :=
  ZMod.castHom (by decide) (ZMod 3)

lemma matrixCoeff_red_delta {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (g : SL A) (k : ℕ) :
    matrixCoeff k (delta (Matrix.SpecialLinearGroup.map (PowerSeries.map f) g)) =
      (matrixCoeff k (delta g)).map f := by
  have hval : (Matrix.SpecialLinearGroup.map (PowerSeries.map f) g).val =
      g.val.map (PowerSeries.map f) := rfl
  ext i j
  simp only [delta, matrixCoeff_apply, Matrix.sub_apply, map_sub, hval, Matrix.map_apply,
    PowerSeries.coeff_map]
  congr 1
  rw [Matrix.one_apply, Matrix.one_apply]
  split
  · simp
  · simp

noncomputable def redSl : G9 →* SL (ZMod 3) :=
  (Matrix.SpecialLinearGroup.map (PowerSeries.map redCoeff)).comp (level (ZMod 9) 1).subtype

noncomputable def red : G9 →* H3 :=
  redSl.codRestrict (level (ZMod 3) 1) fun g k hk => by
    change matrixCoeff k (delta (Matrix.SpecialLinearGroup.map (PowerSeries.map redCoeff) g.val)) = 0
    rw [matrixCoeff_red_delta, g.property k hk]
    ext i j
    simp

lemma red_cont : Continuous red := by
  rw [continuous_iff_continuousAt]
  intro g
  rw [ContinuousAt, tendsto_cong_iff]
  intro i j k
  change Tendsto (fun x : G9 => coeff k ((PowerSeries.map redCoeff) (x.val.val i j))) (𝓝 g)
    (𝓝 (coeff k ((PowerSeries.map redCoeff) (g.val.val i j))))
  simp only [PowerSeries.coeff_map]
  exact (continuous_of_discreteTopology (f := redCoeff)).continuousAt.tendsto.comp
    ((continuous_sl_coeff k i j).comp continuous_subtype_val).continuousAt.tendsto

lemma red_surj : Function.Surjective red := by
  have hclosed : IsClosed (red.range : Set H3) := (isCompact_range red_cont).isClosed
  have hfull (n : ℕ) (hn : 1 ≤ n) : Full red.range n := by
    intro a b c
    have hsurj : Function.Surjective redCoeff := ZMod.castHom_surjective (by decide)
    obtain ⟨a', ha⟩ := hsurj a
    obtain ⟨b', hb⟩ := hsurj b
    obtain ⟨c', hc⟩ := hsurj c
    obtain ⟨g, hg, hgc⟩ := exists_layer hn a' b' c'
    let x : G9 := ⟨g, atLevel_mono hn hg⟩
    refine ⟨red x, MonoidHom.mem_range.mpr ⟨x, rfl⟩, ?_, ?_⟩
    · intro k hk
      change matrixCoeff k (delta (Matrix.SpecialLinearGroup.map (PowerSeries.map redCoeff) g)) = 0
      rw [matrixCoeff_red_delta, hg k hk]
      ext i j
      simp
    · change matrixCoeff n (delta (Matrix.SpecialLinearGroup.map (PowerSeries.map redCoeff) g)) = _
      rw [matrixCoeff_red_delta, hgc]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [traceZeroMatrix, ha, hb, hc]
  intro x
  exact MonoidHom.mem_range.mp (subset_of_full hclosed Nat.zero_lt_one hfull x x.property)

lemma G9_linear : OMA.S_mo_443369.IsLinearOver G9 R := by
  unfold OMA.S_mo_443369.IsLinearOver
  rw [adic_eq_pi]
  let f : G9 →* Matrix.GeneralLinearGroup (Fin 2) R :=
    Matrix.SpecialLinearGroup.toGL.comp (level (ZMod 9) 1).subtype
  refine ⟨2, ⟨f, ?_⟩, ?_⟩
  · apply Units.continuous_iff.mpr
    exact ⟨continuous_cong_val, continuous_cong_val.comp continuous_inv⟩
  · exact Matrix.SpecialLinearGroup.toGL_injective.comp Subtype.val_injective

lemma H3_infinite : Infinite H3 := by
  let u (k : ℕ) : H3 :=
    ⟨upper (monomial (k+1) 1), atLevel_mono (by omega) (layer_upper (k+1) 1).1⟩
  apply Infinite.of_injective u
  intro k l h
  have hkl := congrArg (fun x : H3 => coeff (k+1) (x.val.val 0 1)) h
  change coeff (k+1) (monomial (k+1) (1 : ZMod 3)) =
    coeff (k+1) (monomial (l+1) (1 : ZMod 3)) at hkl
  by_contra hne
  simp [PowerSeries.coeff_monomial, hne] at hkl

lemma upper_cube (x : PowerSeries (ZMod 3)) : upper x ^ 3 = 1 := by
  have h : (3 : PowerSeries (ZMod 3)) = 0 := by
    have hz := congrArg (PowerSeries.C : ZMod 3 →+* PowerSeries (ZMod 3))
      (show (3 : ZMod 3) = 0 by decide)
    simpa only [map_ofNat, map_zero] using hz
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one]
  change ((!![1, x; 0, 1] : Mat (Fin 2) (ZMod 3)) ^ 3) i j = (1 : Mat (Fin 2) (ZMod 3)) i j
  fin_cases i <;> fin_cases j <;> simp [pow_succ]
  all_goals linear_combination x * h

lemma lower_cube (x : PowerSeries (ZMod 3)) : lower x ^ 3 = 1 := by
  have h : (3 : PowerSeries (ZMod 3)) = 0 := by
    have hz := congrArg (PowerSeries.C : ZMod 3 →+* PowerSeries (ZMod 3))
      (show (3 : ZMod 3) = 0 by decide)
    simpa only [map_ofNat, map_zero] using hz
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one]
  change ((!![1, 0; x, 1] : Mat (Fin 2) (ZMod 3)) ^ 3) i j = (1 : Mat (Fin 2) (ZMod 3)) i j
  fin_cases i <;> fin_cases j <;> simp [pow_succ]
  all_goals linear_combination x * h

lemma upper_lower_ne_commute (x : PowerSeries (ZMod 3)) (hx : x ≠ 0) :
    upper x * lower x ≠ lower x * upper x := by
  intro h
  have he := congrArg (fun g : SL (ZMod 3) => g.val 0 0) h
  change ((upper x).val * (lower x).val) 0 0 = ((lower x).val * (upper x).val) 0 0 at he
  have he' : 1 + x*x = 1 := by simpa [upper, lower] using he
  exact mul_ne_zero hx hx (add_left_cancel (show 1 + x*x = 1 + 0 by simpa using he'))

/- Upper and lower unipotents of order three remain noncommuting at every level. -/

lemma H3_nonlinear : ¬ OMA.S_mo_443369.IsLinearOver H3 R := by
  unfold OMA.S_mo_443369.IsLinearOver
  rw [adic_eq_pi]
  rintro ⟨r, f, hf⟩
  let U : Set H3 := {g | matrixCoeff 0 (f g : Mat (Fin r) (ZMod 9)) = 1}
  have hmc : Continuous (fun M : Mat (Fin r) (ZMod 9) => matrixCoeff 0 M) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (PowerSeries.WithPiTopology.continuous_coeff (ZMod 9) 0).comp
      ((continuous_apply j).comp (continuous_apply i))
  have ho : IsOpen U := (isOpen_discrete {1}).preimage
    (hmc.comp (Units.continuous_val.comp f.continuous_toFun))
  have hU : (1 : H3) ∈ U := by
    change matrixCoeff 0 (f 1 : Mat (Fin r) (ZMod 9)) = 1
    simp only [map_one, Units.val_one, matrixCoeff_one_zero]
  obtain ⟨n, hn⟩ := exists_level_subset (ho.mem_nhds hU)
  let t : PowerSeries (ZMod 3) := monomial (n+1) 1
  have htu := (layer_upper (n+1) (1 : ZMod 3)).1
  have htl := (layer_lower (n+1) (1 : ZMod 3)).1
  let u : H3 := ⟨upper t, atLevel_mono (by omega) htu⟩
  let v : H3 := ⟨lower t, atLevel_mono (by omega) htl⟩
  have huc : u ^ 3 = 1 := Subtype.ext (upper_cube t)
  have hvc : v ^ 3 = 1 := Subtype.ext (lower_cube t)
  have cube (g : H3) (hg : g ^ 3 = 1) : (f g : Mat (Fin r) (ZMod 9)) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, hg, map_one, Units.val_one]
  have hcom := cube_commute _ _ (hn u (atLevel_mono (by omega) htu))
    (hn v (atLevel_mono (by omega) htl)) (cube u huc) (cube v hvc)
  have he : u * v = v * u := by
    apply hf
    rw [map_mul, map_mul]
    exact Units.ext hcom
  have htn : t ≠ 0 := by
    intro h
    have ht := congrArg (coeff (n+1)) h
    simp [t] at ht
  exact upper_lower_ne_commute t htn (congrArg Subtype.val he)

lemma linear_pullback {A B : Type*} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃* B) (he : Continuous e) :
    OMA.S_mo_443369.IsLinearOver B R → OMA.S_mo_443369.IsLinearOver A R := by
  unfold OMA.S_mo_443369.IsLinearOver
  rw [adic_eq_pi]
  rintro ⟨n, f, hf⟩
  let t : A →ₜ* B := ⟨e.toMonoidHom, he⟩
  exact ⟨n, f.comp t, hf.comp e.injective⟩

lemma just_infinite_pullback {A : Type*} [Group A] [TopologicalSpace A] [CompactSpace A]
    (e : A ≃* H3) (he : Continuous e) : OMA.S_mo_443369.IsJustInfinite A := by
  let _ := H3_infinite
  refine ⟨Infinite.of_injective e.symm e.symm.injective, ?_⟩
  intro N hN hclosed hne
  let P := N.map e.toMonoidHom
  have hp : P.Normal := hN.map _ e.surjective
  have hpc : IsClosed (P : Set H3) := he.isClosedMap _ hclosed
  have hpn : P ≠ ⊥ := by
    intro h
    apply hne
    apply eq_bot_iff.mpr
    intro x hx
    have hx' : e x ∈ P := Subgroup.mem_map.mpr ⟨x, hx, rfl⟩
    rw [h, Subgroup.mem_bot] at hx'
    exact Subgroup.mem_bot.mpr (e.injective (hx'.trans e.map_one.symm))
  let _ := quot_finite3 P hpc hpn
  let E := QuotientGroup.congr N P e rfl
  exact Finite.of_injective E E.injective

end OMA.P443369

open OMA.P443369 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443369.main) := by
  intro h
  let K := red.ker
  have hc : IsClosed (K : Set G9) := isClosed_singleton.preimage red_cont
  let E : G9 ⧸ K ≃* H3 := QuotientGroup.quotientKerEquivOfSurjective red red_surj
  have hE : Continuous E := by
    apply (QuotientGroup.isQuotientMap_mk K).continuous_iff.mpr
    exact red_cont
  have hEi : Continuous E.symm := by
    apply (Topology.IsQuotientMap.of_surjective_continuous E.surjective hE).continuous_iff.mpr
    convert (continuous_id : Continuous (id : G9 ⧸ K → G9 ⧸ K)) using 1
    ext x
    exact E.symm_apply_apply x
  let _ := H3_infinite
  let _ : Infinite G9 := Infinite.of_surjective red red_surj
  exact H3_nonlinear (linear_pullback E.symm hEi
    (h 3 (by decide) G9 prop3_9 inferInstance fg9 R complete_R G9_linear K hc
      (just_infinite_pullback E hE)))
