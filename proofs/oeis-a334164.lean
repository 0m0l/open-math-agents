import OMAStatements.S_oeis_a334164
-- Credit: @DoyeonKim3604
-- Source: https://oeis.org/A334164 (Hartmut F. W. Hoft, 2020)
-- Statement: @gawydion, https://github.com/lefttosolve2/open-math-agents/pull/146198
-- Contact formulas and wedge lemmas: @scipher888, https://github.com/lefttosolve2/open-math-agents/pull/225223 (via LTS Wiki)
-- Integer excess and limits: @kumagi, https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a334164.R1.lean (via LTS Wiki)
-- Related work: @Aranduil, https://github.com/lefttosolve2/open-math-agents/pull/269144
-- Related work: @MBimrose, https://github.com/lefttosolve2/open-math-agents/pull/228196
-- LTS board: @flash631 #566099, @survexman #1331812, @ilpoli #2397059

/-!
# A334164. Lower densities for completed levels of the hexagonal automaton

The contact equalities are reproduced in HexShared from the verified H1
proof, with public names for the geometric lemmas used in this file.

The new part proves the lower inequalities simultaneously at all lengths.
A triangular region of width 2C-2h, with C a power of two, contains two
ordinary wedges. Two lines freeze when the fronts arrive. Inside those
lines, a smaller triangle of width C-2h and a reflected triangle of width
C-2h-2 obey the same rule. We use only guaranteed occupied sites and
retain the height correction h at each reflection.

Counts records lower recurrences for completed rows A, ordinary columns P,
triangle diagonals U and triangle columns R. The key joint estimate pairs
R(h,B,z) with P(z+2h). A split produces the same pairing twice, and at least
one of these two columns can be bounded using a completed row.

The even induction starts from a finite certificate. Packed integers give
candidate lower bounds, with the recurrence inequalities for each entry
and the required initial inequalities checked independently in the kernel.
The infinite argument gives 6 A(m) >= m+11 for eligible odd m > 1 and
32 A(m) >= 23m+60 for even m >= 28. The final section combines these
estimates with the contact equalities, the small rows and the two limits.
-/


-- Step oeis-a334164.R1.H1: hypothesis H1 of reduction oeis-a334164.R1
-- Credit: @scipher888

namespace OMA.HexShared

open Finset OMA.S_oeis_a334164

/-! ### Section 1: Basic automaton properties, hexagonal norm, and D₆ symmetries -/

def hexNorm (p : Site) : ℕ :=
  max p.1.natAbs (max p.2.natAbs (p.1 + p.2).natAbs)

lemma mem_neighbors_iff {p q : Site} :
    q ∈ neighbors p ↔
      q = (p.1 + 1, p.2) ∨ q = (p.1 - 1, p.2) ∨ q = (p.1, p.2 + 1) ∨
      q = (p.1, p.2 - 1) ∨ q = (p.1 + 1, p.2 - 1) ∨ q = (p.1 - 1, p.2 + 1) := by
  simp [neighbors]

lemma mem_neighbors_symm {p q : Site} : q ∈ neighbors p ↔ p ∈ neighbors q := by
  rcases p with ⟨x, y⟩
  rcases q with ⟨u, v⟩
  simp only [mem_neighbors_iff, Prod.mk.injEq]
  omega

lemma mem_next_iff {S : Finset Site} {p : Site} :
    p ∈ next S ↔ p ∈ S ∨ (neighbors p ∩ S).card = 1 := by
  simp only [next, mem_union, mem_filter, mem_biUnion]
  constructor
  · rintro (h | ⟨_, hcard⟩)
    · exact Or.inl h
    · exact Or.inr hcard
  · rintro (h | hcard)
    · exact Or.inl h
    · right
      refine ⟨?_, hcard⟩
      obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < (neighbors p ∩ S).card)
      rw [mem_inter] at hq
      exact ⟨q, hq.2, mem_neighbors_symm.mp hq.1⟩

lemma onAfter_subset_succ (t : ℕ) : onAfter t ⊆ onAfter (t + 1) := by
  intro p hp
  exact mem_next_iff.mpr (Or.inl hp)

lemma onAfter_mono {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) : onAfter t₁ ⊆ onAfter t₂ := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans (onAfter_subset_succ _)

lemma not_mem_onAfter_of_two_neighbors {t : ℕ} {p : Site}
    (hoff : p ∉ onAfter t) (h2 : 2 ≤ (neighbors p ∩ onAfter t).card) :
    ∀ s, t ≤ s → p ∉ onAfter s := by
  intro s hs
  induction hs with
  | refl => exact hoff
  | @step m hm ih =>
    intro hp
    rcases mem_next_iff.mp hp with hp' | hcard
    · exact ih hp'
    · have hsub : neighbors p ∩ onAfter t ⊆ neighbors p ∩ onAfter m :=
        inter_subset_inter_left (onAfter_mono hm)
      have := card_le_card hsub
      omega

lemma hexNorm_sub_neighbor {p q : Site} (hq : q ∈ neighbors p) :
    hexNorm q ≤ hexNorm p + 1 ∧ hexNorm p ≤ hexNorm q + 1 := by
  rcases p with ⟨x, y⟩
  rcases q with ⟨u, v⟩
  rw [mem_neighbors_iff] at hq
  simp only [Prod.mk.injEq] at hq
  unfold hexNorm
  rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    omega

lemma hexNorm_le_of_mem_onAfter {t : ℕ} {p : Site} (hp : p ∈ onAfter t) :
    hexNorm p ≤ t := by
  induction t generalizing p with
  | zero =>
    simp only [onAfter, mem_singleton] at hp
    subst hp
    decide
  | succ t ih =>
    rcases mem_next_iff.mp hp with hp' | hcard
    · exact (ih hp').trans (Nat.le_succ t)
    · obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < (neighbors p ∩ onAfter t).card)
      rw [mem_inter] at hq
      have h1 := (hexNorm_sub_neighbor hq.1).2
      have h2 := ih hq.2
      omega

/-! #### Symmetries of the hexagonal lattice -/

lemma symm_onAfter (f : Site ≃ Site)
    (h0 : f (0, 0) = (0, 0))
    (hnb : ∀ p q, q ∈ neighbors p ↔ f q ∈ neighbors (f p)) :
    ∀ t p, f p ∈ onAfter t ↔ p ∈ onAfter t := by
  intro t
  induction t with
  | zero =>
    intro p
    simp only [onAfter, mem_singleton]
    constructor
    · intro h; exact f.injective (h.trans h0.symm)
    · rintro rfl; exact h0
  | succ t ih =>
    intro p
    simp only [onAfter, mem_next_iff, ih]
    have hcard : (neighbors (f p) ∩ onAfter t).card = (neighbors p ∩ onAfter t).card := by
      refine Finset.card_bij (fun q _ => f.symm q) ?_ ?_ ?_
      · intro q hq
        rw [mem_inter] at hq ⊢
        refine ⟨?_, ?_⟩
        · rw [hnb, Equiv.apply_symm_apply]; exact hq.1
        · rw [← ih, Equiv.apply_symm_apply]; exact hq.2
      · intro q₁ _ q₂ _ h; exact f.symm.injective h
      · intro q hq
        rw [mem_inter] at hq
        refine ⟨f q, ?_, f.symm_apply_apply q⟩
        rw [mem_inter]
        exact ⟨(hnb p q).mp hq.1, (ih q).mpr hq.2⟩
    rw [hcard]

def swapEquiv : Site ≃ Site where
  toFun p := (p.2, p.1)
  invFun p := (p.2, p.1)
  left_inv _ := rfl
  right_inv _ := rfl

lemma swap_mem_onAfter (t : ℕ) (p : Site) :
    (p.2, p.1) ∈ onAfter t ↔ p ∈ onAfter t := by
  refine symm_onAfter swapEquiv rfl ?_ t p
  intro ⟨x, y⟩ ⟨u, v⟩
  simp only [swapEquiv, Equiv.coe_fn_mk, mem_neighbors_iff, Prod.mk.injEq]
  omega

def rot6Equiv : Site ≃ Site where
  toFun p := (-p.2, p.1 + p.2)
  invFun p := (p.1 + p.2, -p.1)
  left_inv := fun ⟨x, y⟩ => by ext <;> dsimp <;> omega
  right_inv := fun ⟨x, y⟩ => by ext <;> dsimp <;> omega

lemma rot6_mem_onAfter (t : ℕ) (p : Site) :
    (-p.2, p.1 + p.2) ∈ onAfter t ↔ p ∈ onAfter t := by
  refine symm_onAfter rot6Equiv (by simp [rot6Equiv]) ?_ t p
  intro ⟨x, y⟩ ⟨u, v⟩
  simp only [rot6Equiv, Equiv.coe_fn_mk, mem_neighbors_iff, Prod.mk.injEq]
  omega

def refl1Equiv : Site ≃ Site where
  toFun p := (-p.1, p.1 + p.2)
  invFun p := (-p.1, p.1 + p.2)
  left_inv := fun ⟨x, y⟩ => by ext <;> dsimp <;> omega
  right_inv := fun ⟨x, y⟩ => by ext <;> dsimp <;> omega

lemma refl1_mem_onAfter (t : ℕ) (p : Site) :
    (-p.1, p.1 + p.2) ∈ onAfter t ↔ p ∈ onAfter t := by
  refine symm_onAfter refl1Equiv (by simp [refl1Equiv]) ?_ t p
  intro ⟨x, y⟩ ⟨u, v⟩
  simp only [refl1Equiv, Equiv.coe_fn_mk, mem_neighbors_iff, Prod.mk.injEq]
  omega

def negEquiv : Site ≃ Site where
  toFun p := (-p.1, -p.2)
  invFun p := (-p.1, -p.2)
  left_inv := fun ⟨x, y⟩ => by ext <;> dsimp <;> omega
  right_inv := fun ⟨x, y⟩ => by ext <;> dsimp <;> omega

lemma neg_mem_onAfter (t : ℕ) (p : Site) :
    (-p.1, -p.2) ∈ onAfter t ↔ p ∈ onAfter t := by
  refine symm_onAfter negEquiv (by simp [negEquiv]) ?_ t p
  intro ⟨x, y⟩ ⟨u, v⟩
  simp only [negEquiv, Equiv.coe_fn_mk, mem_neighbors_iff, Prod.mk.injEq]
  omega

/-! #### Outer-shell Pascal mod 2 theorem -/

lemma card_pair_inter_eq_one {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b)
    (S : Finset α) :
    (({a, b} : Finset α) ∩ S).card = 1 ↔ (a ∈ S ↔ b ∉ S) := by
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
  · have : ({a, b} : Finset α) ∩ S = {a, b} := by
      ext x; simp only [mem_inter, mem_insert, mem_singleton]; aesop
    rw [this, card_pair hab]; simp [ha, hb]
  · have : ({a, b} : Finset α) ∩ S = {a} := by
      ext x; simp only [mem_inter, mem_insert, mem_singleton]; aesop
    rw [this]; simp [ha, hb]
  · have : ({a, b} : Finset α) ∩ S = {b} := by
      ext x; simp only [mem_inter, mem_insert, mem_singleton]; aesop
    rw [this]; simp [ha, hb]
  · have : ({a, b} : Finset α) ∩ S = ∅ := by
      ext x; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false]; aesop
    rw [this]; simp [ha, hb]

lemma mem_onAfter_outer_shell :
    ∀ t (x y : ℕ), x + y = t → (((x : ℤ), (y : ℤ)) ∈ onAfter t ↔ Odd (t.choose x)) := by
  intro t
  induction t with
  | zero =>
    intro x y hxy
    have hx : x = 0 := by omega
    have hy : y = 0 := by omega
    subst hx; subst hy
    simp [onAfter]
  | succ t ih =>
    intro x y hxy
    have hoff : ((x : ℤ), (y : ℤ)) ∉ onAfter t := by
      intro h
      have := hexNorm_le_of_mem_onAfter h
      unfold hexNorm at this
      omega
    rw [show onAfter (t + 1) = next (onAfter t) from rfl, mem_next_iff, or_iff_right hoff]
    by_cases hx : x = 0
    · subst hx
      have hy : y = t + 1 := by omega
      subst hy
      have hsub : neighbors (((0 : ℕ) : ℤ), ((t + 1 : ℕ) : ℤ)) ∩ onAfter t = {(((0 : ℕ) : ℤ), (t : ℤ))} := by
        ext ⟨u, v⟩
        simp only [mem_inter, mem_neighbors_iff, mem_singleton, Prod.mk.injEq, Nat.cast_zero]
        constructor
        · rintro ⟨hnb, hon⟩
          have hnorm := hexNorm_le_of_mem_onAfter hon
          simp only [hexNorm] at hnorm
          rcases hnb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            omega
        · rintro ⟨rfl, rfl⟩
          refine ⟨?_, (ih 0 t (by omega)).mpr (by simp)⟩
          right; right; right; left; omega
      rw [hsub]
      simp
    · by_cases hy : y = 0
      · subst hy
        have hx' : x = t + 1 := by omega
        subst hx'
        have hsub : neighbors (((t + 1 : ℕ) : ℤ), ((0 : ℕ) : ℤ)) ∩ onAfter t = {((t : ℤ), ((0 : ℕ) : ℤ))} := by
          ext ⟨u, v⟩
          simp only [mem_inter, mem_neighbors_iff, mem_singleton, Prod.mk.injEq, Nat.cast_zero]
          constructor
          · rintro ⟨hnb, hon⟩
            have hnorm := hexNorm_le_of_mem_onAfter hon
            simp only [hexNorm] at hnorm
            rcases hnb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              omega
          · rintro ⟨rfl, rfl⟩
            refine ⟨?_, (ih t 0 (by omega)).mpr (by simp)⟩
            right; left; omega
        rw [hsub]
        simp
      · obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
        obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
        have hsub : neighbors (((x' + 1 : ℕ) : ℤ), ((y' + 1 : ℕ) : ℤ)) ∩ onAfter t =
            {(((x' : ℕ) : ℤ), ((y' + 1 : ℕ) : ℤ)), (((x' + 1 : ℕ) : ℤ), ((y' : ℕ) : ℤ))} ∩ onAfter t := by
          ext ⟨u, v⟩
          simp only [mem_inter, mem_neighbors_iff, mem_insert, mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨hnb, hon⟩
            refine ⟨?_, hon⟩
            have hnorm := hexNorm_le_of_mem_onAfter hon
            simp only [hexNorm] at hnorm
            rcases hnb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              omega
          · rintro ⟨hpair, hon⟩
            refine ⟨?_, hon⟩
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · right; left; omega
            · right; right; right; left; omega
        rw [hsub, card_pair_inter_eq_one (by intro h; simp at h)]
        rw [ih x' (y' + 1) (by omega), ih (x' + 1) y' (by omega), Nat.choose_succ_succ]
        rw [Nat.odd_add, ← Nat.not_odd_iff_even]

lemma axis_x_mem_onAfter (x t : ℕ) : ((x : ℤ), (0 : ℤ)) ∈ onAfter t ↔ x ≤ t := by
  constructor
  · intro h
    have := hexNorm_le_of_mem_onAfter h
    unfold hexNorm at this
    omega
  · intro h
    exact onAfter_mono h ((mem_onAfter_outer_shell x x 0 (by omega)).mpr (by simp))

lemma axis_y_mem_onAfter (y t : ℕ) : ((0 : ℤ), (y : ℤ)) ∈ onAfter t ↔ y ≤ t := by
  rw [← swap_mem_onAfter]
  exact axis_x_mem_onAfter y t

/-! #### Dyadic shell theorem and Theorem 1: `a (2^n + 1) = 2` -/

lemma odd_choose_two_pow_sub_one (k : ℕ) :
    ∀ x, x ≤ 2 ^ k - 1 → Odd ((2 ^ k - 1).choose x) := by
  intro x hx
  have hpoly : (Polynomial.X + 1 : Polynomial (ZMod 2)) ^ (2 ^ k - 1) =
      ∑ i ∈ Finset.range (2 ^ k), (Polynomial.X : Polynomial (ZMod 2)) ^ i := by
    have hmul : (Polynomial.X + 1 : Polynomial (ZMod 2)) *
        (Polynomial.X + 1 : Polynomial (ZMod 2)) ^ (2 ^ k - 1) =
        (Polynomial.X + 1 : Polynomial (ZMod 2)) *
        ∑ i ∈ Finset.range (2 ^ k), (Polynomial.X : Polynomial (ZMod 2)) ^ i := by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_two_pow)]
      have h1 : (Polynomial.X + 1 : Polynomial (ZMod 2)) ^ (2 ^ k) =
          (Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ k) + 1 := by
        simpa using add_pow_char_pow (Polynomial.X : Polynomial (ZMod 2)) 1 2 k
      have h2 : (Polynomial.X + 1 : Polynomial (ZMod 2)) *
          ∑ i ∈ Finset.range (2 ^ k), (Polynomial.X : Polynomial (ZMod 2)) ^ i =
          (Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ k) + 1 := by
        have hgeom := geom_sum_mul (Polynomial.X : Polynomial (ZMod 2)) (2 ^ k)
        have hsub : (Polynomial.X : Polynomial (ZMod 2)) - 1 = Polynomial.X + 1 := by
          ext n; simp [sub_eq_add_neg]
        have hsub2 : (Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ k) - 1 =
            (Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ k) + 1 := by
          ext n; simp [sub_eq_add_neg]
        rw [hsub, hsub2] at hgeom
        rw [mul_comm, hgeom]
      rw [h1, h2]
    have hne : (Polynomial.X + 1 : Polynomial (ZMod 2)) ≠ 0 := by
      intro h
      have := congrArg (fun p => p.coeff 1) h
      simp [Polynomial.coeff_one] at this
    exact mul_left_cancel₀ hne hmul
  have hcoeff := congrArg (fun p => p.coeff x) hpoly
  rw [Polynomial.coeff_X_add_one_pow, Polynomial.finsetSum_coeff] at hcoeff
  have hlt : x < 2 ^ k := by
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  simp only [Polynomial.coeff_X_pow] at hcoeff
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr hlt)] at hcoeff
  rw [Nat.odd_iff]
  have hmod : (((2 ^ k - 1).choose x : ℕ) : ZMod 2) = 1 := by simpa using hcoeff
  have := congrArg ZMod.val hmod
  simpa [ZMod.val_natCast, ZMod.val_one] using this

lemma dyadic_shell_on_first_quad {k : ℕ} (_hk : 1 ≤ k) {x y : ℕ}
    (hxy : x + y = 2 ^ k - 1) : ((x : ℤ), (y : ℤ)) ∈ onAfter (2 ^ k - 1) := by
  rw [mem_onAfter_outer_shell (2 ^ k - 1) x y hxy]
  exact odd_choose_two_pow_sub_one k x (by omega)
end OMA.HexShared

namespace OMA.HexShared
open Finset OMA.S_oeis_a334164

lemma dyadic_shell_on {k : ℕ} (hk : 1 ≤ k) {p : Site}
    (hp : hexNorm p = 2 ^ k - 1) : p ∈ onAfter (2 ^ k - 1) := by
  rcases p with ⟨x, y⟩
  have hB : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  unfold hexNorm at hp
  by_cases hx : 0 ≤ x
  · by_cases hy : 0 ≤ y
    · lift x to ℕ using hx
      lift y to ℕ using hy
      exact dyadic_shell_on_first_quad hk (by omega)
    · by_cases hxy : 0 ≤ x + y
      · -- (x, y) with x ≥ 0, y < 0, x + y ≥ 0: apply rot6 -> (-y, x + y) in first quad
        rw [← rot6_mem_onAfter]
        set a := (-y).toNat
        set b := (x + y).toNat
        have ha : (a : ℤ) = -y := Int.toNat_of_nonneg (by omega)
        have hb : (b : ℤ) = x + y := Int.toNat_of_nonneg hxy
        rw [← ha, ← hb]
        exact dyadic_shell_on_first_quad hk (by omega)
      · -- x ≥ 0, y < 0, x + y < 0: apply neg then rot6 -> (x + y, -x)? Wait: neg gives (-x, -y) with -y > 0, -x ≤ 0, -x-y > 0
        rw [← neg_mem_onAfter, ← refl1_mem_onAfter]
        -- refl1 (-x, -y) = (x, -x - y) in first quad!
        set a := x.toNat
        set b := (-x - y).toNat
        have ha : (a : ℤ) = x := Int.toNat_of_nonneg hx
        have hb : (b : ℤ) = -x - y := Int.toNat_of_nonneg (by omega)
        have hstep : (- -x, -x + -y) = ((a : ℤ), (b : ℤ)) := by ext <;> omega
        rw [hstep]
        exact dyadic_shell_on_first_quad hk (by omega)
  · by_cases hy : 0 ≤ y
    · by_cases hxy : 0 ≤ x + y
      · -- x < 0, y ≥ 0, x + y ≥ 0: refl1 (x, y) = (-x, x + y) in first quad
        rw [← refl1_mem_onAfter]
        set a := (-x).toNat
        set b := (x + y).toNat
        have ha : (a : ℤ) = -x := Int.toNat_of_nonneg (by omega)
        have hb : (b : ℤ) = x + y := Int.toNat_of_nonneg hxy
        rw [← ha, ← hb]
        exact dyadic_shell_on_first_quad hk (by omega)
      · -- x < 0, y ≥ 0, x + y < 0: swap then rot6 -> (-x, x+y)? No: rot6 (-x, -y) = (y, -x-y)
        rw [← neg_mem_onAfter, ← rot6_mem_onAfter]
        set a := y.toNat
        set b := (-x - y).toNat
        have ha : (a : ℤ) = y := Int.toNat_of_nonneg hy
        have hb : (b : ℤ) = -x - y := Int.toNat_of_nonneg (by omega)
        have hstep : (- -y, -x + -y) = ((a : ℤ), (b : ℤ)) := by ext <;> omega
        rw [hstep]
        exact dyadic_shell_on_first_quad hk (by omega)
    · -- x < 0, y < 0: neg gives (-x, -y) in first quad
      rw [← neg_mem_onAfter]
      set a := (-x).toNat
      set b := (-y).toNat
      have ha : (a : ℤ) = -x := Int.toNat_of_nonneg (by omega)
      have hb : (b : ℤ) = -y := Int.toNat_of_nonneg (by omega)
      rw [← ha, ← hb]
      exact dyadic_shell_on_first_quad hk (by omega)

def isCorner (B : ℕ) (p : Site) : Prop :=
  p = ((B : ℤ), 0) ∨ p = (0, (B : ℤ)) ∨ p = (-(B : ℤ), (B : ℤ)) ∨
  p = (-(B : ℤ), 0) ∨ p = (0, -(B : ℤ)) ∨ p = ((B : ℤ), -(B : ℤ))

lemma dyadic_noncorner_off_first_quad {k : ℕ} (hk : 1 ≤ k) {x y : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hxy : x + y = 2 ^ k) (t : ℕ) :
    ((x : ℤ), (y : ℤ)) ∉ onAfter t := by
  by_cases ht : t < 2 ^ k - 1
  · intro h
    have := hexNorm_le_of_mem_onAfter h
    simp only [hexNorm] at this
    omega
  · refine not_mem_onAfter_of_two_neighbors (t := 2 ^ k - 1) ?_ ?_ t (by omega)
    · intro h
      have := hexNorm_le_of_mem_onAfter h
      simp only [hexNorm] at this
      omega
    · have hsub : {(((x - 1 : ℕ) : ℤ), (y : ℤ)), ((x : ℤ), ((y - 1 : ℕ) : ℤ))} ⊆
          neighbors ((x : ℤ), (y : ℤ)) ∩ onAfter (2 ^ k - 1) := by
        intro q hq
        rw [mem_insert, mem_singleton] at hq
        rw [mem_inter]
        rcases hq with rfl | rfl
        · refine ⟨?_, dyadic_shell_on_first_quad hk (by omega)⟩
          rw [mem_neighbors_iff]; right; left
          have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          exact Prod.ext (by omega) rfl
        · refine ⟨?_, dyadic_shell_on_first_quad hk (by omega)⟩
          rw [mem_neighbors_iff]; right; right; right; left
          have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          exact Prod.ext rfl (by omega)
      have hne : (((x - 1 : ℕ) : ℤ), (y : ℤ)) ≠ ((x : ℤ), ((y - 1 : ℕ) : ℤ)) := by
        intro h; simp at h; omega
      calc 2 = ({(((x - 1 : ℕ) : ℤ), (y : ℤ)), ((x : ℤ), ((y - 1 : ℕ) : ℤ))} : Finset Site).card :=
              (card_pair hne).symm
        _ ≤ (neighbors ((x : ℤ), (y : ℤ)) ∩ onAfter (2 ^ k - 1)).card := card_le_card hsub

lemma dyadic_noncorner_off {k : ℕ} (hk : 1 ≤ k) {p : Site}
    (hnorm : hexNorm p = 2 ^ k) (hnc : ¬ isCorner (2 ^ k) p) (t : ℕ) :
    p ∉ onAfter t := by
  rcases p with ⟨x, y⟩
  set B := 2 ^ k
  have hB : 2 ≤ B := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  simp only [hexNorm] at hnorm
  by_cases hx : 0 ≤ x
  · by_cases hy : 0 ≤ y
    · lift x to ℕ using hx
      lift y to ℕ using hy
      have hsum : x + y = B := by omega
      have hx0 : 0 < x := by
        by_contra h; apply hnc; right; left; ext <;> dsimp <;> omega
      have hy0 : 0 < y := by
        by_contra h; apply hnc; left; ext <;> dsimp <;> omega
      exact dyadic_noncorner_off_first_quad hk hx0 hy0 hsum t
    · by_cases hxy : 0 ≤ x + y
      · rw [← rot6_mem_onAfter]
        set a := (-y).toNat
        set b := (x + y).toNat
        have ha : (a : ℤ) = -y := Int.toNat_of_nonneg (by omega)
        have hb : (b : ℤ) = x + y := Int.toNat_of_nonneg hxy
        have hsum : a + b = B := by omega
        rw [← ha, ← hb]
        have hb0 : 0 < b := by
          by_contra h; apply hnc; right; right; right; right; right; ext <;> dsimp <;> omega
        exact dyadic_noncorner_off_first_quad hk (by omega) hb0 hsum t
      · rw [← neg_mem_onAfter, ← refl1_mem_onAfter]
        set a := x.toNat
        set b := (-x - y).toNat
        have ha : (a : ℤ) = x := Int.toNat_of_nonneg hx
        have hb : (b : ℤ) = -x - y := Int.toNat_of_nonneg (by omega)
        have hsum : a + b = B := by omega
        have hstep : (- -x, -x + -y) = ((a : ℤ), (b : ℤ)) := by ext <;> omega
        rw [hstep]
        have ha0 : 0 < a := by
          by_contra h; apply hnc; right; right; right; right; left; ext <;> dsimp <;> omega
        exact dyadic_noncorner_off_first_quad hk ha0 (by omega) hsum t
  · by_cases hy : 0 ≤ y
    · by_cases hxy : 0 ≤ x + y
      · rw [← refl1_mem_onAfter]
        set a := (-x).toNat
        set b := (x + y).toNat
        have ha : (a : ℤ) = -x := Int.toNat_of_nonneg (by omega)
        have hb : (b : ℤ) = x + y := Int.toNat_of_nonneg hxy
        have hsum : a + b = B := by omega
        rw [← ha, ← hb]
        have hb0 : 0 < b := by
          by_contra h; apply hnc; right; right; left; ext <;> dsimp <;> omega
        exact dyadic_noncorner_off_first_quad hk (by omega) hb0 hsum t
      · rw [← neg_mem_onAfter, ← rot6_mem_onAfter]
        set a := y.toNat
        set b := (-x - y).toNat
        have ha : (a : ℤ) = y := Int.toNat_of_nonneg hy
        have hb : (b : ℤ) = -x - y := Int.toNat_of_nonneg (by omega)
        have hsum : a + b = B := by omega
        have hstep : (- -y, -x + -y) = ((a : ℤ), (b : ℤ)) := by ext <;> omega
        rw [hstep]
        have ha0 : 0 < a := by
          by_contra h; apply hnc; right; right; right; left; ext <;> dsimp <;> omega
        exact dyadic_noncorner_off_first_quad hk ha0 (by omega) hsum t
    · rw [← neg_mem_onAfter]
      set a := (-x).toNat
      set b := (-y).toNat
      have ha : (a : ℤ) = -x := Int.toNat_of_nonneg (by omega)
      have hb : (b : ℤ) = -y := Int.toNat_of_nonneg (by omega)
      have hsum : a + b = B := by omega
      rw [← ha, ← hb]
      exact dyadic_noncorner_off_first_quad hk (by omega) (by omega) hsum t

lemma sampleGeneration_eq_of_bounds {n k : ℕ} (hlo : 2 ^ k < n) (hhi : n ≤ 2 ^ (k + 1)) :
    sampleGeneration n = 2 ^ (k + 1) := by
  unfold sampleGeneration
  have hc : Nat.clog 2 n = k + 1 := by
    apply le_antisymm
    · exact Nat.clog_le_of_le_pow hhi
    · by_contra! h
      have hle : Nat.clog 2 n ≤ k := by omega
      have hpow : n ≤ 2 ^ k := (Nat.le_pow_clog (by decide) n).trans (Nat.pow_le_pow_right (by decide) hle)
      omega
  rw [hc]

theorem a_two_pow_add_one (n : ℕ) (hn : 1 ≤ n) : a (2 ^ n + 1) = 2 := by
  unfold a
  have hsg : sampleGeneration (2 ^ n + 1) = 2 ^ (n + 1) := by
    apply sampleGeneration_eq_of_bounds (k := n) (by omega)
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [pow_succ]; omega
  rw [hsg]
  have hfilt : (Finset.range (2 ^ n + 1)).filter
      (fun x => rowSite (2 ^ n + 1) x ∈ onAfter (2 ^ (n + 1) - 1)) = ({0, 2 ^ n} : Finset ℕ) := by
    apply Finset.ext
    intro x
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    simp only [rowSite]
    have hge : 2 ^ n ≤ 2 ^ (n + 1) - 1 := by
      have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rw [pow_succ]; omega
    constructor
    · rintro ⟨hx, hon⟩
      by_contra hne
      push Not at hne
      have hpos1 : 0 < x := by omega
      have hpos2 : 0 < 2 ^ n - x := by omega
      have hsite : ((x : ℤ), ((2 ^ n + 1 : ℕ) : ℤ) - 1 - (x : ℤ)) =
          ((x : ℤ), ((2 ^ n - x : ℕ) : ℤ)) := by ext <;> omega
      rw [hsite] at hon
      exact dyadic_noncorner_off_first_quad hn hpos1 hpos2 (by omega) _ hon
    · rintro (hx | hx)
      · subst hx
        refine ⟨by positivity, ?_⟩
        have hsite : ((0 : ℤ), ((2 ^ n + 1 : ℕ) : ℤ) - 1 - (0 : ℤ)) = ((0 : ℤ), ((2 ^ n : ℕ) : ℤ)) := by
          ext <;> omega
        rw [Nat.cast_zero, hsite, axis_y_mem_onAfter]
        exact hge
      · rw [hx]
        refine ⟨by omega, ?_⟩
        have hsite : (((2 ^ n : ℕ) : ℤ), ((2 ^ n + 1 : ℕ) : ℤ) - 1 - ((2 ^ n : ℕ) : ℤ)) =
            (((2 ^ n : ℕ) : ℤ), (0 : ℤ)) := by ext <;> omega
        rw [hsite, axis_x_mem_onAfter]
        exact hge
  rw [hfilt, card_pair (by positivity)]

/-! ### Section 2: Corner light cone, 120° cone sealing, and row decomposition -/

lemma corner_light_cone {k : ℕ} (hk : 1 ≤ k) :
    ∀ s, ∀ p : Site, 2 ^ k ≤ hexNorm p → p ∈ onAfter (2 ^ k + s) →
      ∃ c : Site, isCorner (2 ^ k) c ∧ hexNorm (p.1 - c.1, p.2 - c.2) ≤ s := by
  intro s
  induction s with
  | zero =>
    intro p hnorm hp
    have hle := hexNorm_le_of_mem_onAfter hp
    have heq : hexNorm p = 2 ^ k := by omega
    by_contra hnc
    push Not at hnc
    have : ¬ isCorner (2 ^ k) p := by
      intro hc
      have := hnc p hc
      have h0 : hexNorm (p.1 - p.1, p.2 - p.2) = 0 := by simp [hexNorm]
      omega
    exact dyadic_noncorner_off hk heq this _ hp
  | succ s ih =>
    intro p hnorm hp
    rw [show 2 ^ k + (s + 1) = (2 ^ k + s) + 1 by omega] at hp
    rcases mem_next_iff.mp hp with hp' | hcard
    · obtain ⟨c, hc, hdist⟩ := ih p hnorm hp'
      exact ⟨c, hc, by omega⟩
    · by_cases heq : hexNorm p = 2 ^ k
      · by_cases hc : isCorner (2 ^ k) p
        · exact ⟨p, hc, by simp [hexNorm]⟩
        · exact absurd hp (dyadic_noncorner_off hk heq hc _)
      · obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < (neighbors p ∩ onAfter (2 ^ k + s)).card)
        rw [mem_inter] at hq
        have hqnorm : 2 ^ k ≤ hexNorm q := by
          have := (hexNorm_sub_neighbor hq.1).2
          omega
        obtain ⟨c, hc, hdist⟩ := ih q hqnorm hq.2
        refine ⟨c, hc, ?_⟩
        have hnb := hq.1
        rcases p with ⟨px, py⟩
        rcases q with ⟨qx, qy⟩
        rcases c with ⟨cx, cy⟩
        rw [mem_neighbors_iff] at hnb
        simp only [Prod.mk.injEq] at hnb
        unfold hexNorm at hdist ⊢
        rcases hnb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          omega

lemma middle_triangle_delay {k s : ℕ} (hk : 1 ≤ k) (hs : s < 2 ^ k)
    {x y : ℤ} (hx0 : 0 < x) (hxB : x < ((2 ^ k : ℕ) : ℤ)) (hy0 : 0 < y) (hyB : y < ((2 ^ k : ℕ) : ℤ))
    (hxy : ((2 ^ k : ℕ) : ℤ) < x + y) (hon : (x, y) ∈ onAfter (2 ^ k + s)) :
    x ≤ s ∨ y ≤ s := by
  set B := 2 ^ k
  have hnorm : B ≤ hexNorm (x, y) := by simp only [hexNorm]; omega
  obtain ⟨c, hc, hdist⟩ := corner_light_cone hk s (x, y) hnorm hon
  unfold isCorner at hc
  simp only [hexNorm] at hdist
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hdist <;> omega

lemma ray_y_iff {k s x : ℕ} (hk : 1 ≤ k) (hs : s < 2 ^ k) :
    ((x : ℤ), ((2 ^ k : ℕ) : ℤ)) ∈ onAfter (2 ^ k + s) ↔ x ≤ s := by
  set B := 2 ^ k
  have hB2 : 2 ≤ B := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  constructor
  · intro hon
    have hnorm : B ≤ hexNorm ((x : ℤ), (B : ℤ)) := by simp only [hexNorm]; omega
    obtain ⟨c, hc, hdist⟩ := corner_light_cone hk s ((x : ℤ), (B : ℤ)) hnorm hon
    unfold isCorner at hc
    simp only [hexNorm] at hdist
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hdist <;> omega
  · intro hxs
    suffices h : ∀ u : ℕ, u < B → ((u : ℤ), (B : ℤ)) ∈ onAfter (B + u) by
      exact onAfter_mono (by omega) (h x (by omega))
    intro u
    induction u with
    | zero =>
      intro _
      simpa using (axis_y_mem_onAfter B B).mpr le_rfl
    | succ u ih =>
      intro hu
      rw [show B + (u + 1) = (B + u) + 1 by omega, show onAfter (B + u + 1) = next (onAfter (B + u)) from rfl, mem_next_iff]
      right
      have hsub : neighbors (((u + 1 : ℕ) : ℤ), (B : ℤ)) ∩ onAfter (B + u) =
          {((u : ℤ), (B : ℤ))} := by
        ext ⟨a, b⟩
        simp only [mem_inter, mem_neighbors_iff, mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hnb, hon⟩
          rcases hnb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exfalso
            have hnorm : B ≤ hexNorm (((u + 1 : ℕ) : ℤ) + 1, (B : ℤ)) := by simp only [hexNorm]; omega
            obtain ⟨c, hc, hd⟩ := corner_light_cone hk u _ hnorm hon
            unfold isCorner at hc; simp only [hexNorm] at hd
            rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hd <;> omega
          · omega
          · exfalso
            have hnorm : B ≤ hexNorm (((u + 1 : ℕ) : ℤ), (B : ℤ) + 1) := by simp only [hexNorm]; omega
            obtain ⟨c, hc, hd⟩ := corner_light_cone hk u _ hnorm hon
            unfold isCorner at hc; simp only [hexNorm] at hd
            rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hd <;> omega
          · exfalso
            by_cases hu0 : u = 0
            · subst hu0
              have hsite : (((0 + 1 : ℕ) : ℤ), (B : ℤ) - 1) = (((1 : ℕ) : ℤ), ((B - 1 : ℕ) : ℤ)) := by
                ext <;> omega
              rw [hsite] at hon
              exact dyadic_noncorner_off_first_quad hk (by omega) (by omega) (by show 1 + (B - 1) = 2 ^ k; omega) _ hon
            · have := middle_triangle_delay hk (by omega : u < 2 ^ k) (by omega) (by show ((u + 1 : ℕ) : ℤ) < ((2 ^ k : ℕ) : ℤ); omega)
                (by omega) (by show (B : ℤ) - 1 < ((2 ^ k : ℕ) : ℤ); omega) (by show ((2 ^ k : ℕ) : ℤ) < ((u + 1 : ℕ) : ℤ) + ((B : ℤ) - 1); omega) hon
              omega
          · exfalso
            by_cases hlast : u + 2 = B
            · have hnorm : B ≤ hexNorm (((u + 1 : ℕ) : ℤ) + 1, (B : ℤ) - 1) := by simp only [hexNorm]; omega
              obtain ⟨c, hc, hd⟩ := corner_light_cone hk u _ hnorm hon
              unfold isCorner at hc; simp only [hexNorm] at hd
              rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hd <;> omega
            · have := middle_triangle_delay hk (by omega : u < 2 ^ k) (by omega) (by show ((u + 1 : ℕ) : ℤ) + 1 < ((2 ^ k : ℕ) : ℤ); omega)
                (by omega) (by show (B : ℤ) - 1 < ((2 ^ k : ℕ) : ℤ); omega) (by show ((2 ^ k : ℕ) : ℤ) < ((u + 1 : ℕ) : ℤ) + 1 + ((B : ℤ) - 1); omega) hon
              omega
          · exfalso
            have hnorm : B ≤ hexNorm (((u + 1 : ℕ) : ℤ) - 1, (B : ℤ) + 1) := by simp only [hexNorm]; omega
            obtain ⟨c, hc, hd⟩ := corner_light_cone hk u _ hnorm hon
            unfold isCorner at hc; simp only [hexNorm] at hd
            rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hd <;> omega
        · rintro ⟨rfl, rfl⟩
          refine ⟨?_, ih (by omega)⟩
          right; left; omega
      rw [hsub]
      simp

lemma ray_x_iff {k s y : ℕ} (hk : 1 ≤ k) (hs : s < 2 ^ k) :
    (((2 ^ k : ℕ) : ℤ), (y : ℤ)) ∈ onAfter (2 ^ k + s) ↔ y ≤ s := by
  rw [← swap_mem_onAfter]
  exact ray_y_iff hk hs

lemma cone_sealing {k : ℕ} (hk : 1 ≤ k) :
    ∀ s < 2 ^ k, ∀ x y : ℤ, 0 ≤ y → 0 ≤ x + y →
      ((x, ((2 ^ k : ℕ) : ℤ) + y) ∈ onAfter (2 ^ k + s) ↔ (x, y) ∈ onAfter s) := by
  set B := 2 ^ k
  intro s
  induction s with
  | zero =>
    intro _ x y hy hxy
    simp only [Nat.add_zero, onAfter, mem_singleton, Prod.mk.injEq]
    constructor
    · intro hon
      have hnorm : B ≤ hexNorm (x, (B : ℤ) + y) := by simp only [hexNorm]; omega
      obtain ⟨c, hc, hd⟩ := corner_light_cone hk 0 _ hnorm hon
      unfold isCorner at hc; simp only [hexNorm] at hd
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hd <;> omega
    · rintro ⟨rfl, rfl⟩
      simpa using (axis_y_mem_onAfter B B).mpr le_rfl
  | succ s ih =>
    intro hs x y hy hxy
    by_cases hy0 : y = 0
    · subst hy0
      lift x to ℕ using (by omega)
      simp only [add_zero]
      rw [ray_y_iff hk hs, axis_x_mem_onAfter]
    · by_cases hxy0 : x + y = 0
      · rw [← refl1_mem_onAfter, ← refl1_mem_onAfter (s + 1)]
        lift y to ℕ using hy
        have hx : x = -(y : ℤ) := by omega
        subst hx
        simp only [neg_neg, neg_add_cancel]
        have hstep : ((y : ℤ), -(y : ℤ) + ((B : ℤ) + (y : ℤ))) = ((y : ℤ), (B : ℤ)) := by
          ext <;> omega
        rw [hstep, ray_y_iff hk hs, axis_x_mem_onAfter]
      · rw [show B + (s + 1) = (B + s) + 1 by omega]
        simp only [onAfter, mem_next_iff, ih (by omega) x y hy hxy]
        have hcard : (neighbors (x, (B : ℤ) + y) ∩ onAfter (B + s)).card =
            (neighbors (x, y) ∩ onAfter s).card := by
          refine Finset.card_bij (fun q _ => (q.1, q.2 - (B : ℤ))) ?_ ?_ ?_
          · intro ⟨a, b⟩ hq
            rw [mem_inter] at hq ⊢
            have hnb := hq.1
            rw [mem_neighbors_iff] at hnb ⊢
            simp only [Prod.mk.injEq] at hnb ⊢
            refine ⟨by rcases hnb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega, ?_⟩
            have h1 : 0 ≤ b - (B : ℤ) := by
              rcases hnb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
            have h2 : 0 ≤ a + (b - (B : ℤ)) := by
              rcases hnb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
            rw [← ih (by omega) a (b - (B : ℤ)) h1 h2]
            simpa [add_sub_cancel] using hq.2
          · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
            simp only [Prod.mk.injEq] at h
            ext <;> omega
          · intro ⟨a, b⟩ hq
            rw [mem_inter] at hq
            have hnb := hq.1
            rw [mem_neighbors_iff] at hnb
            simp only [Prod.mk.injEq] at hnb
            refine ⟨(a, (B : ℤ) + b), ?_, by ext <;> omega⟩
            rw [mem_inter]
            have h1 : 0 ≤ b := by
              rcases hnb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
            have h2 : 0 ≤ a + b := by
              rcases hnb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
            refine ⟨?_, (ih (by omega) a b h1 h2).mpr hq.2⟩
            rw [mem_neighbors_iff]
            simp only [Prod.mk.injEq]
            rcases hnb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        rw [hcard]

def midCount (B r : ℕ) : ℕ :=
  ((Finset.Ico r B).filter (fun x : ℕ => ((x : ℤ), ((B + r - 1 - x : ℕ) : ℤ)) ∈ onAfter (2 * B - 1))).card

lemma a_add_dyadic {k r : ℕ} (hk : 1 ≤ k) (hr1 : 2 ^ (k - 1) < r) (hrB : r ≤ 2 ^ k) :
    a (2 ^ k + r) = 2 * a r + midCount (2 ^ k) r := by
  have hB : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hrpos : 0 < r := lt_of_le_of_lt (Nat.zero_le _) hr1
  have hsg1 : sampleGeneration (2 ^ k + r) = 2 ^ (k + 1) :=
    sampleGeneration_eq_of_bounds (by omega) (by rw [pow_succ]; omega)
  have hsg2 : sampleGeneration r = 2 ^ k := by
    have hpow : 2 ^ (k - 1 + 1) = 2 ^ k := by rw [Nat.sub_add_cancel hk]
    exact hpow ▸ sampleGeneration_eq_of_bounds (k := k - 1) hr1 (by rw [hpow]; exact hrB)
  have htime : 2 ^ (k + 1) - 1 = 2 * 2 ^ k - 1 := by rw [pow_succ]; omega
  unfold a midCount
  rw [hsg1, hsg2, htime]
  have hsplit : Finset.range (2 ^ k + r) =
      (Finset.range r ∪ Finset.Ico r (2 ^ k)) ∪ Finset.Ico (2 ^ k) (2 ^ k + r) := by
    ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj1 : Disjoint (Finset.range r) (Finset.Ico r (2 ^ k)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
  have hdisj2 : Disjoint (Finset.range r ∪ Finset.Ico r (2 ^ k)) (Finset.Ico (2 ^ k) (2 ^ k + r)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
  rw [hsplit, Finset.filter_union,
    Finset.card_union_of_disjoint (hdisj2.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
    Finset.filter_union,
    Finset.card_union_of_disjoint (hdisj1.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have hleft : ((Finset.range r).filter (fun x => rowSite (2 ^ k + r) x ∈ onAfter (2 * 2 ^ k - 1))).card =
      ((Finset.range r).filter (fun x => rowSite r x ∈ onAfter (2 ^ k - 1))).card := by
    congr 1; apply Finset.ext; intro x
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range]
    simp only [rowSite]
    constructor <;> rintro ⟨hx, hon⟩ <;> refine ⟨hx, ?_⟩
    · have hsite : ((x : ℤ), ((2 ^ k + r : ℕ) : ℤ) - 1 - (x : ℤ)) =
          ((x : ℤ), ((2 ^ k : ℕ) : ℤ) + ((r : ℤ) - 1 - (x : ℤ))) := by apply Prod.ext <;> dsimp <;> omega
      rw [hsite, show 2 * 2 ^ k - 1 = 2 ^ k + (2 ^ k - 1) by omega] at hon
      exact (cone_sealing hk (2 ^ k - 1) (by omega) (x : ℤ) ((r : ℤ) - 1 - (x : ℤ))
        (by omega) (by omega)).mp hon
    · have hsite : ((x : ℤ), ((2 ^ k + r : ℕ) : ℤ) - 1 - (x : ℤ)) =
          ((x : ℤ), ((2 ^ k : ℕ) : ℤ) + ((r : ℤ) - 1 - (x : ℤ))) := by apply Prod.ext <;> dsimp <;> omega
      rw [hsite, show 2 * 2 ^ k - 1 = 2 ^ k + (2 ^ k - 1) by omega]
      exact (cone_sealing hk (2 ^ k - 1) (by omega) (x : ℤ) ((r : ℤ) - 1 - (x : ℤ))
        (by omega) (by omega)).mpr hon
  have hright : ((Finset.Ico (2 ^ k) (2 ^ k + r)).filter (fun x => rowSite (2 ^ k + r) x ∈ onAfter (2 * 2 ^ k - 1))).card =
      ((Finset.range r).filter (fun x => rowSite r x ∈ onAfter (2 ^ k - 1))).card := by
    set B := 2 ^ k
    refine Finset.card_bij (fun x _ => B + r - 1 - x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter, Finset.mem_Ico] at hx
      rw [Finset.mem_filter, Finset.mem_range]
      simp only [rowSite] at hx ⊢
      refine ⟨by omega, ?_⟩
      rw [← swap_mem_onAfter] at hx
      have hsite : (((B + r : ℕ) : ℤ) - 1 - (x : ℤ), (x : ℤ)) =
          (((B + r - 1 - x : ℕ) : ℤ), (B : ℤ) + ((r : ℤ) - 1 - ((B + r - 1 - x : ℕ) : ℤ))) := by
        apply Prod.ext <;> (dsimp; omega)
      rw [hsite, show 2 * B - 1 = B + (B - 1) by omega] at hx
      exact (cone_sealing hk (B - 1) (by omega) _ _ (by omega) (by omega)).mp hx.2
    · intro x₁ hx₁ x₂ hx₂ h
      rw [Finset.mem_filter, Finset.mem_Ico] at hx₁ hx₂
      omega
    · intro y hy
      rw [Finset.mem_filter, Finset.mem_range] at hy
      simp only [rowSite] at hy
      refine ⟨B + r - 1 - y, ?_, by omega⟩
      rw [Finset.mem_filter, Finset.mem_Ico]
      simp only [rowSite]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [← swap_mem_onAfter]
      have hsite : (((B + r : ℕ) : ℤ) - 1 - ((B + r - 1 - y : ℕ) : ℤ), ((B + r - 1 - y : ℕ) : ℤ)) =
          ((y : ℤ), (B : ℤ) + ((r : ℤ) - 1 - (y : ℤ))) := by apply Prod.ext <;> (dsimp; omega)
      rw [hsite, show 2 * B - 1 = B + (B - 1) by omega]
      exact (cone_sealing hk (B - 1) (by omega) _ _ (by omega) (by omega)).mpr hy.2
  have hmid : ((Finset.Ico r (2 ^ k)).filter (fun x => rowSite (2 ^ k + r) x ∈ onAfter (2 * 2 ^ k - 1))).card =
      ((Finset.Ico r (2 ^ k)).filter (fun x : ℕ => ((x : ℤ), ((2 ^ k + r - 1 - x : ℕ) : ℤ)) ∈ onAfter (2 * 2 ^ k - 1))).card := by
    set B := 2 ^ k
    congr 1; apply Finset.ext; intro x
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Ico]
    simp only [rowSite]
    constructor <;> rintro ⟨hx, hon⟩ <;> refine ⟨hx, ?_⟩
    · have hsite : ((x : ℤ), ((B + r : ℕ) : ℤ) - 1 - (x : ℤ)) =
          ((x : ℤ), ((B + r - 1 - x : ℕ) : ℤ)) := Prod.ext rfl (by omega)
      rwa [← hsite]
    · have hsite : ((x : ℤ), ((B + r : ℕ) : ℤ) - 1 - (x : ℤ)) =
          ((x : ℤ), ((B + r - 1 - x : ℕ) : ℤ)) := Prod.ext rfl (by omega)
      rwa [hsite]
  rw [hleft, hright, hmid]
  omega

/-! ### Section 3: Front Pascal mod 2 on `T_mid(B)` and sealed walls at `x = H`, `y = H` -/

lemma front_pascal {k : ℕ} (hk : 2 ≤ k) :
    ∀ s, 1 ≤ s → s ≤ 2 ^ (k - 1) → ∀ d < s,
      (((s : ℤ), ((2 ^ k - d : ℕ) : ℤ)) ∈ onAfter (2 ^ k + s) ↔ Odd ((s - 1).choose d)) := by
  set B := 2 ^ k
  set H := 2 ^ (k - 1)
  have hBH : B = 2 * H := by
    show 2 ^ k = 2 * 2 ^ (k - 1)
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hH2 : 2 ≤ H := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hk1 : 1 ≤ k := by omega
  intro s
  induction s with
  | zero => intro h; omega
  | succ s ih =>
    intro _ hs d hd
    by_cases hd0 : d = 0
    · subst hd0
      simp only [Nat.sub_zero, Nat.choose_zero_right, odd_one, iff_true]
      exact (ray_y_iff hk1 (by omega : s + 1 < 2 ^ k)).mpr le_rfl
    · have hs1 : 1 ≤ s := by omega
      have hoff : (((s + 1 : ℕ) : ℤ), ((B - d : ℕ) : ℤ)) ∉ onAfter (B + s) := by
        intro hon
        have hdel := middle_triangle_delay hk1 (by omega : s < 2 ^ k)
          (by omega) (by show ((s + 1 : ℕ) : ℤ) < ((2 ^ k : ℕ) : ℤ); omega)
          (by omega) (by show ((B - d : ℕ) : ℤ) < ((2 ^ k : ℕ) : ℤ); omega)
          (by show ((2 ^ k : ℕ) : ℤ) < ((s + 1 : ℕ) : ℤ) + ((B - d : ℕ) : ℤ); omega) hon
        omega
      rw [show B + (s + 1) = (B + s) + 1 by omega,
        show onAfter (B + s + 1) = next (onAfter (B + s)) from rfl,
        mem_next_iff, or_iff_right hoff]
      have hsub : neighbors (((s + 1 : ℕ) : ℤ), ((B - d : ℕ) : ℤ)) ∩ onAfter (B + s) =
          {((s : ℤ), ((B - d : ℕ) : ℤ)), ((s : ℤ), ((B - (d - 1) : ℕ) : ℤ))} ∩ onAfter (B + s) := by
        ext ⟨a, b⟩
        simp only [mem_inter, mem_neighbors_iff, mem_insert, mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hnb, hon⟩
          refine ⟨?_, hon⟩
          rcases hnb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exfalso
            have := middle_triangle_delay hk1 (by omega : s < 2 ^ k)
              (by omega) (by show ((s + 1 : ℕ) : ℤ) + 1 < ((2 ^ k : ℕ) : ℤ); omega)
              (by omega) (by show ((B - d : ℕ) : ℤ) < ((2 ^ k : ℕ) : ℤ); omega)
              (by show ((2 ^ k : ℕ) : ℤ) < ((s + 1 : ℕ) : ℤ) + 1 + ((B - d : ℕ) : ℤ); omega) hon
            omega
          · left; omega
          · exfalso
            by_cases hd1 : d = 1
            · subst hd1
              have hsite : (((s + 1 : ℕ) : ℤ), ((B - 1 : ℕ) : ℤ) + 1) = (((s + 1 : ℕ) : ℤ), (B : ℤ)) :=
                Prod.ext rfl (by omega)
              rw [hsite, ray_y_iff hk1 (by omega : s < 2 ^ k)] at hon
              omega
            · have := middle_triangle_delay hk1 (by omega : s < 2 ^ k)
                (by omega) (by show ((s + 1 : ℕ) : ℤ) < ((2 ^ k : ℕ) : ℤ); omega)
                (by omega) (by show ((B - d : ℕ) : ℤ) + 1 < ((2 ^ k : ℕ) : ℤ); omega)
                (by show ((2 ^ k : ℕ) : ℤ) < ((s + 1 : ℕ) : ℤ) + (((B - d : ℕ) : ℤ) + 1); omega) hon
              omega
          · exfalso
            by_cases hds : d = s
            · rw [hds] at hon
              have hsite : (((s + 1 : ℕ) : ℤ), ((B - s : ℕ) : ℤ) - 1) = (((s + 1 : ℕ) : ℤ), ((B - s - 1 : ℕ) : ℤ)) :=
                Prod.ext rfl (by omega)
              rw [hsite] at hon
              exact dyadic_noncorner_off_first_quad hk1 (by omega) (by omega) (by show s + 1 + (B - s - 1) = 2 ^ k; omega) _ hon
            · have := middle_triangle_delay hk1 (by omega : s < 2 ^ k)
                (by omega) (by show ((s + 1 : ℕ) : ℤ) < ((2 ^ k : ℕ) : ℤ); omega)
                (by omega) (by show ((B - d : ℕ) : ℤ) - 1 < ((2 ^ k : ℕ) : ℤ); omega)
                (by show ((2 ^ k : ℕ) : ℤ) < ((s + 1 : ℕ) : ℤ) + (((B - d : ℕ) : ℤ) - 1); omega) hon
              omega
          · exfalso
            have := middle_triangle_delay hk1 (by omega : s < 2 ^ k)
              (by omega) (by show ((s + 1 : ℕ) : ℤ) + 1 < ((2 ^ k : ℕ) : ℤ); omega)
              (by omega) (by show ((B - d : ℕ) : ℤ) - 1 < ((2 ^ k : ℕ) : ℤ); omega)
              (by show ((2 ^ k : ℕ) : ℤ) < ((s + 1 : ℕ) : ℤ) + 1 + (((B - d : ℕ) : ℤ) - 1); omega) hon
            omega
          · right; omega
        · rintro ⟨hpair, hon⟩
          refine ⟨?_, hon⟩
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · right; left; omega
          · right; right; right; right; right; omega
      rw [hsub, card_pair_inter_eq_one (by intro h; simp at h; omega)]
      have h2 := ih hs1 (by omega) (d - 1) (by omega)
      by_cases hds : d = s
      · rw [hds] at h2 ⊢
        have h1 : ((s : ℤ), ((B - s : ℕ) : ℤ)) ∉ onAfter (B + s) :=
          dyadic_noncorner_off_first_quad hk1 (by omega) (by omega) (by show s + (B - s) = 2 ^ k; omega) _
        have h2' : ((s : ℤ), ((B - (s - 1) : ℕ) : ℤ)) ∈ onAfter (B + s) := by
          rw [h2]; simp
        simp [h1, h2']
      · have h1 := ih hs1 (by omega) d (by omega)
        rw [h1, h2]
        obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
        simp only [Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.odd_add, ← Nat.not_odd_iff_even]
        tauto

lemma wall_x_on {k : ℕ} (hk : 2 ≤ k) {y : ℕ} (hlo : 2 ^ (k - 1) < y) (hhi : y ≤ 2 ^ k) :
    (((2 ^ (k - 1) : ℕ) : ℤ), (y : ℤ)) ∈ onAfter (2 ^ k + 2 ^ (k - 1)) := by
  have hBH : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hH1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
  have hfp := front_pascal hk (2 ^ (k - 1)) hH1 le_rfl (2 ^ k - y) (by omega)
  have heq : 2 ^ k - (2 ^ k - y) = y := by omega
  rw [heq] at hfp
  exact hfp.mpr (odd_choose_two_pow_sub_one (k - 1) (2 ^ k - y) (by omega))

lemma wall_y_on {k : ℕ} (hk : 2 ≤ k) {x : ℕ} (hlo : 2 ^ (k - 1) < x) (hhi : x ≤ 2 ^ k) :
    ((x : ℤ), ((2 ^ (k - 1) : ℕ) : ℤ)) ∈ onAfter (2 ^ k + 2 ^ (k - 1)) := by
  rw [← swap_mem_onAfter]
  exact wall_x_on hk hlo hhi

lemma square_int_empty {k : ℕ} (hk : 2 ≤ k) {u v : ℕ}
    (hu1 : 1 ≤ u) (huH : u < 2 ^ (k - 1)) (hv1 : 1 ≤ v) (hvH : v < 2 ^ (k - 1)) :
    (((2 ^ (k - 1) + u : ℕ) : ℤ), ((2 ^ (k - 1) + v : ℕ) : ℤ)) ∉ onAfter (2 ^ k + 2 ^ (k - 1)) := by
  have hBH : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  intro hon
  have := middle_triangle_delay (by omega : 1 ≤ k) (by omega : 2 ^ (k - 1) < 2 ^ k)
    (by omega) (by show ((2 ^ (k - 1) + u : ℕ) : ℤ) < ((2 ^ k : ℕ) : ℤ); omega)
    (by omega) (by show ((2 ^ (k - 1) + v : ℕ) : ℤ) < ((2 ^ k : ℕ) : ℤ); omega)
    (by show ((2 ^ k : ℕ) : ℤ) < ((2 ^ (k - 1) + u : ℕ) : ℤ) + ((2 ^ (k - 1) + v : ℕ) : ℤ); omega) hon
  omega

lemma square_border_u1_off {k : ℕ} (hk : 2 ≤ k) {v : ℕ}
    (hv1 : 1 ≤ v) (hvH : v < 2 ^ (k - 1)) (t : ℕ) :
    (((2 ^ (k - 1) + 1 : ℕ) : ℤ), ((2 ^ (k - 1) + v : ℕ) : ℤ)) ∉ onAfter t := by
  set H := 2 ^ (k - 1)
  have hBH : 2 ^ k = 2 * H := by
    show 2 ^ k = 2 * 2 ^ (k - 1)
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hH2 : 2 ≤ H := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  by_cases ht : t < 2 ^ k + H
  · intro hon
    exact square_int_empty hk (by omega) (by omega) hv1 hvH (onAfter_mono (by omega) hon)
  · refine not_mem_onAfter_of_two_neighbors (t := 2 ^ k + H)
      (square_int_empty hk (by omega) (by omega) hv1 hvH) ?_ t (by omega)
    have hsub : {((H : ℤ), ((H + v : ℕ) : ℤ)), ((H : ℤ), ((H + v + 1 : ℕ) : ℤ))} ⊆
        neighbors (((H + 1 : ℕ) : ℤ), ((H + v : ℕ) : ℤ)) ∩ onAfter (2 ^ k + H) := by
      intro q hq
      rw [mem_insert, mem_singleton] at hq
      rw [mem_inter]
      rcases hq with rfl | rfl
      · refine ⟨?_, wall_x_on hk (by omega) (by omega)⟩
        rw [mem_neighbors_iff]; right; left; exact Prod.ext (by omega) rfl
      · refine ⟨?_, wall_x_on hk (by omega) (by omega)⟩
        rw [mem_neighbors_iff]; right; right; right; right; right; exact Prod.ext (by omega) (by omega)
    have hne : ((H : ℤ), ((H + v : ℕ) : ℤ)) ≠ ((H : ℤ), ((H + v + 1 : ℕ) : ℤ)) := by
      intro h; simp at h
    calc 2 = ({((H : ℤ), ((H + v : ℕ) : ℤ)), ((H : ℤ), ((H + v + 1 : ℕ) : ℤ))} : Finset Site).card :=
            (card_pair hne).symm
      _ ≤ _ := card_le_card hsub

lemma square_border_v1_off {k : ℕ} (hk : 2 ≤ k) {u : ℕ}
    (hu1 : 1 ≤ u) (huH : u < 2 ^ (k - 1)) (t : ℕ) :
    (((2 ^ (k - 1) + u : ℕ) : ℤ), ((2 ^ (k - 1) + 1 : ℕ) : ℤ)) ∉ onAfter t := by
  rw [← swap_mem_onAfter]
  exact square_border_u1_off hk hu1 huH t

/-! ### Section 4: Sealed square `Q_B`, bottom-half sealing, and Theorem 2 -/

lemma square_delay {k : ℕ} (hk : 2 ≤ k) :
    ∀ s < 2 ^ (k - 1), ∀ u v : ℕ, 1 ≤ u → u < 2 ^ (k - 1) → 1 ≤ v → v < 2 ^ (k - 1) →
      max u v + s ≤ 2 ^ (k - 1) →
      (((2 ^ (k - 1) + u : ℕ) : ℤ), ((2 ^ (k - 1) + v : ℕ) : ℤ)) ∉ onAfter (2 ^ k + 2 ^ (k - 1) + s) := by
  set B := 2 ^ k
  set H := 2 ^ (k - 1)
  have hBH : B = 2 * H := by
    show 2 ^ k = 2 * 2 ^ (k - 1)
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hk1 : 1 ≤ k := by omega
  intro s
  induction s with
  | zero =>
    intro _ u v hu1 huH hv1 hvH _
    rw [Nat.add_zero]
    exact square_int_empty hk hu1 huH hv1 hvH
  | succ s ih =>
    intro hs u v hu1 huH hv1 hvH hmax
    by_cases hu : u = 1
    · subst hu; exact square_border_u1_off hk hv1 hvH _
    by_cases hv : v = 1
    · subst hv; exact square_border_v1_off hk hu1 huH _
    intro hon
    rw [show B + H + (s + 1) = (B + H + s) + 1 by omega,
      show onAfter (B + H + s + 1) = next (onAfter (B + H + s)) from rfl,
      mem_next_iff] at hon
    rcases hon with hon' | hcard
    · exact ih (by omega) u v hu1 huH hv1 hvH (by omega) hon'
    · obtain ⟨q, hq⟩ := Finset.card_pos.mp (hcard ▸ Nat.zero_lt_one)
      rw [mem_inter] at hq
      rcases q with ⟨a, b⟩
      have hnb := hq.1
      rw [mem_neighbors_iff] at hnb
      simp only [Prod.mk.injEq] at hnb
      have check_pt : ∀ u' v' : ℕ, 1 ≤ u' → u' ≤ H → 1 ≤ v' → v' ≤ H →
          max u' v' + s ≤ H →
          (((H + u' : ℕ) : ℤ), ((H + v' : ℕ) : ℤ)) ∉ onAfter (B + H + s) := by
        intro u' v' hu'1 hu'H hv'1 hv'H hm
        by_cases hu'eq : u' = H
        · subst hu'eq
          have hs0 : s = 0 := by omega
          subst hs0
          have hsite : (((H + H : ℕ) : ℤ), ((H + v' : ℕ) : ℤ)) = ((B : ℤ), ((H + v' : ℕ) : ℤ)) :=
            Prod.ext (by omega) rfl
          rw [hsite, Nat.add_zero, ray_x_iff hk1 (by omega : H < 2 ^ k)]
          omega
        · by_cases hv'eq : v' = H
          · subst hv'eq
            have hs0 : s = 0 := by omega
            subst hs0
            have hsite : (((H + u' : ℕ) : ℤ), ((H + H : ℕ) : ℤ)) = (((H + u' : ℕ) : ℤ), (B : ℤ)) :=
              Prod.ext rfl (by omega)
            rw [hsite, Nat.add_zero, ray_y_iff hk1 (by omega : H < 2 ^ k)]
            omega
          · exact ih (by omega) u' v' hu'1 (by omega) hv'1 (by omega) hm
      rcases hnb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact check_pt (u + 1) v (by omega) (by omega) (by omega) (by omega) (by omega)
          (by simpa [show ((H + (u + 1) : ℕ) : ℤ) = ((H + u : ℕ) : ℤ) + 1 by omega] using hq.2)
      · exact check_pt (u - 1) v (by omega) (by omega) (by omega) (by omega) (by omega)
          (by simpa [show ((H + (u - 1) : ℕ) : ℤ) = ((H + u : ℕ) : ℤ) - 1 by omega] using hq.2)
      · exact check_pt u (v + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by simpa [show ((H + (v + 1) : ℕ) : ℤ) = ((H + v : ℕ) : ℤ) + 1 by omega] using hq.2)
      · exact check_pt u (v - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by simpa [show ((H + (v - 1) : ℕ) : ℤ) = ((H + v : ℕ) : ℤ) - 1 by omega] using hq.2)
      · exact check_pt (u + 1) (v - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by simpa [show ((H + (u + 1) : ℕ) : ℤ) = ((H + u : ℕ) : ℤ) + 1 by omega,
                     show ((H + (v - 1) : ℕ) : ℤ) = ((H + v : ℕ) : ℤ) - 1 by omega] using hq.2)
      · exact check_pt (u - 1) (v + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by simpa [show ((H + (u - 1) : ℕ) : ℤ) = ((H + u : ℕ) : ℤ) - 1 by omega,
                     show ((H + (v + 1) : ℕ) : ℤ) = ((H + v : ℕ) : ℤ) + 1 by omega] using hq.2)

lemma tmid_wave {k : ℕ} (hk : 2 ≤ k) {s u v : ℕ}
    (hs : s < 2 ^ k) (hu1 : 1 ≤ u) (huB : u < 2 ^ k) (hv1 : 1 ≤ v) (hvB : v < 2 ^ k)
    (huv : u + v = 2 ^ k + 1) :
    ((u : ℤ), (v : ℤ)) ∈ onAfter (2 ^ k + s) ↔ min u v ≤ s := by
  have hk1 : 1 ≤ k := by omega
  have hBH : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk1]
  constructor
  · intro hon
    have hdel := middle_triangle_delay hk1 hs
      (by omega) (by show (u : ℤ) < ((2 ^ k : ℕ) : ℤ); omega)
      (by omega) (by show (v : ℤ) < ((2 ^ k : ℕ) : ℤ); omega)
      (by show ((2 ^ k : ℕ) : ℤ) < (u : ℤ) + (v : ℤ); omega) hon
    omega
  · intro hmin
    by_cases huvle : u ≤ v
    · have huH : u ≤ 2 ^ (k - 1) := by omega
      have hfp := front_pascal hk u hu1 huH (u - 1) (by omega)
      have heq : 2 ^ k - (u - 1) = v := by omega
      rw [heq, Nat.choose_self] at hfp
      exact onAfter_mono (by omega) (hfp.mpr odd_one)
    · rw [← swap_mem_onAfter]
      have hvH : v ≤ 2 ^ (k - 1) := by omega
      have hfp := front_pascal hk v hv1 hvH (v - 1) (by omega)
      have heq : 2 ^ k - (v - 1) = u := by omega
      rw [heq, Nat.choose_self] at hfp
      exact onAfter_mono (by omega) (hfp.mpr odd_one)

end OMA.HexShared

namespace OMA.HexShared
open Finset OMA.S_oeis_a334164
lemma square_bot_sealing {k : ℕ} (hk : 2 ≤ k) :
    ∀ s < 2 ^ (k - 1), ∀ u v : ℕ, 1 ≤ u → u < 2 ^ (k - 1) → 1 ≤ v → v < 2 ^ (k - 1) →
      2 ^ (k - 1) + 1 ≤ u + v →
      ((((2 ^ (k - 1) + u : ℕ) : ℤ), ((2 ^ (k - 1) + v : ℕ) : ℤ)) ∈ onAfter (2 ^ k + 2 ^ (k - 1) + s) ↔
        ((u : ℤ), (v : ℤ)) ∈ onAfter (2 ^ (k - 1) + s)) := by
  set B := 2 ^ k
  set H := 2 ^ (k - 1)
  have hBH : B = 2 * H := by
    show 2 ^ k = 2 * 2 ^ (k - 1)
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hk1 : 1 ≤ k := by omega
  have hkm1 : 1 ≤ k - 1 := by omega
  intro s
  induction s with
  | zero =>
    intro _ u v hu1 huH hv1 hvH huv
    simp only [Nat.add_zero]
    have hL := square_int_empty hk hu1 huH hv1 hvH
    have hR : ((u : ℤ), (v : ℤ)) ∉ onAfter H := by
      intro hon
      have hdel := middle_triangle_delay hkm1 (by omega : 0 < 2 ^ (k - 1))
        (x := (u : ℤ)) (y := (v : ℤ))
        (by omega) (by show (u : ℤ) < (H : ℤ); omega)
        (by omega) (by show (v : ℤ) < (H : ℤ); omega)
        (by show (H : ℤ) < (u : ℤ) + (v : ℤ); omega)
        (by simpa using hon)
      omega
    exact iff_of_false hL hR
  | succ s ih =>
    intro hs u v hu1 huH hv1 hvH huv
    have hu2 : 2 ≤ u := by omega
    have hv2 : 2 ≤ v := by omega
    have hk3 : 2 ≤ k - 1 := by
      by_contra h
      have : k - 1 = 1 := by omega
      have : H = 2 := by show 2 ^ (k - 1) = 2; rw [this]; norm_num
      omega
    by_cases hwave_on : u + v = H + 1 ∧ min u v ≤ s
    · have hR_prev : ((u : ℤ), (v : ℤ)) ∈ onAfter (H + s) :=
        (tmid_wave hk3 (by omega : s < 2 ^ (k - 1)) hu1 huH hv1 hvH hwave_on.1).mpr hwave_on.2
      have hL_prev : (((H + u : ℕ) : ℤ), ((H + v : ℕ) : ℤ)) ∈ onAfter (B + H + s) :=
        (ih (by omega) u v hu1 huH hv1 hvH huv).mpr hR_prev
      have hL_now : (((H + u : ℕ) : ℤ), ((H + v : ℕ) : ℤ)) ∈ onAfter (B + H + (s + 1)) :=
        onAfter_mono (by omega) hL_prev
      have hR_now : ((u : ℤ), (v : ℤ)) ∈ onAfter (H + (s + 1)) :=
        onAfter_mono (by omega) hR_prev
      exact iff_of_true hL_now hR_now
    · rw [show B + H + (s + 1) = (B + H + s) + 1 by omega,
        show H + (s + 1) = (H + s) + 1 by omega,
        show onAfter (B + H + s + 1) = next (onAfter (B + H + s)) from rfl,
        show onAfter (H + s + 1) = next (onAfter (H + s)) from rfl,
        mem_next_iff, mem_next_iff, ih (by omega) u v hu1 huH hv1 hvH huv]
      have hcard : (neighbors (((H + u : ℕ) : ℤ), ((H + v : ℕ) : ℤ)) ∩ onAfter (B + H + s)).card =
          (neighbors ((u : ℤ), (v : ℤ)) ∩ onAfter (H + s)).card := by
        have hpt : ∀ u' v' : ℕ, 1 ≤ u' → u' ≤ H → 1 ≤ v' → v' ≤ H →
            u' + v' < 2 * H → H ≤ u' + v' → (u' + v' = H → max u' v' + s ≤ H) →
            ((((H + u' : ℕ) : ℤ), ((H + v' : ℕ) : ℤ)) ∈ onAfter (B + H + s) ↔
              ((u' : ℤ), (v' : ℤ)) ∈ onAfter (H + s)) := by
          intro u' v' hu'1 hu'H hv'1 hv'H hlt2H huv' hdiag
          by_cases hu'eq : u' = H
          · subst hu'eq
            have hsite : (((H + H : ℕ) : ℤ), ((H + v' : ℕ) : ℤ)) = ((B : ℤ), ((H + v' : ℕ) : ℤ)) :=
              Prod.ext (by omega) rfl
            rw [hsite, show B + H + s = B + (H + s) by omega,
              ray_x_iff hk1 (by omega : H + s < 2 ^ k),
              ray_x_iff hkm1 (by omega : s < 2 ^ (k - 1))]
            omega
          · by_cases hv'eq : v' = H
            · subst hv'eq
              have hsite : (((H + u' : ℕ) : ℤ), ((H + H : ℕ) : ℤ)) = (((H + u' : ℕ) : ℤ), (B : ℤ)) :=
                Prod.ext rfl (by omega)
              rw [hsite, show B + H + s = B + (H + s) by omega,
                ray_y_iff hk1 (by omega : H + s < 2 ^ k),
                ray_y_iff hkm1 (by omega : s < 2 ^ (k - 1))]
              omega
            · by_cases hsum : u' + v' = H
              · have hL := square_delay hk s (by omega) u' v' hu'1 (by omega) hv'1 (by omega) (hdiag hsum)
                have hR := dyadic_noncorner_off_first_quad hkm1 (by omega) (by omega) hsum (H + s)
                exact iff_of_false hL hR
              · exact ih (by omega) u' v' hu'1 (by omega) hv'1 (by omega) (by omega)
        refine Finset.card_bij (fun q _ => (q.1 - (H : ℤ), q.2 - (H : ℤ))) ?_ ?_ ?_
        · intro ⟨a, b⟩ hq
          rw [mem_inter] at hq ⊢
          have hnb := hq.1
          rw [mem_neighbors_iff] at hnb ⊢
          simp only [Prod.mk.injEq] at hnb ⊢
          refine ⟨by rcases hnb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega, ?_⟩
          rcases hnb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have heq := hpt (u + 1) v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            have h1 : (((H + u : ℕ) : ℤ) + 1 - (H : ℤ), ((H + v : ℕ) : ℤ) - (H : ℤ)) = (((u + 1 : ℕ) : ℤ), (v : ℤ)) :=
              Prod.ext (by omega) (by omega)
            have h2 : (((H + u : ℕ) : ℤ) + 1, ((H + v : ℕ) : ℤ)) = (((H + (u + 1) : ℕ) : ℤ), ((H + v : ℕ) : ℤ)) :=
              Prod.ext (by omega) rfl
            rw [h1, ← heq, ← h2]; exact hq.2
          · have heq := hpt (u - 1) v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by intro h; omega)
            have h1 : (((H + u : ℕ) : ℤ) - 1 - (H : ℤ), ((H + v : ℕ) : ℤ) - (H : ℤ)) = (((u - 1 : ℕ) : ℤ), (v : ℤ)) :=
              Prod.ext (by omega) (by omega)
            have h2 : (((H + u : ℕ) : ℤ) - 1, ((H + v : ℕ) : ℤ)) = (((H + (u - 1) : ℕ) : ℤ), ((H + v : ℕ) : ℤ)) :=
              Prod.ext (by omega) rfl
            rw [h1, ← heq, ← h2]; exact hq.2
          · have heq := hpt u (v + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            have h1 : (((H + u : ℕ) : ℤ) - (H : ℤ), ((H + v : ℕ) : ℤ) + 1 - (H : ℤ)) = ((u : ℤ), ((v + 1 : ℕ) : ℤ)) :=
              Prod.ext (by omega) (by omega)
            have h2 : (((H + u : ℕ) : ℤ), ((H + v : ℕ) : ℤ) + 1) = (((H + u : ℕ) : ℤ), ((H + (v + 1) : ℕ) : ℤ)) :=
              Prod.ext rfl (by omega)
            rw [h1, ← heq, ← h2]; exact hq.2
          · have heq := hpt u (v - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by intro h; omega)
            have h1 : (((H + u : ℕ) : ℤ) - (H : ℤ), ((H + v : ℕ) : ℤ) - 1 - (H : ℤ)) = ((u : ℤ), ((v - 1 : ℕ) : ℤ)) :=
              Prod.ext (by omega) (by omega)
            have h2 : (((H + u : ℕ) : ℤ), ((H + v : ℕ) : ℤ) - 1) = (((H + u : ℕ) : ℤ), ((H + (v - 1) : ℕ) : ℤ)) :=
              Prod.ext rfl (by omega)
            rw [h1, ← heq, ← h2]; exact hq.2
          · have heq := hpt (u + 1) (v - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            have h1 : (((H + u : ℕ) : ℤ) + 1 - (H : ℤ), ((H + v : ℕ) : ℤ) - 1 - (H : ℤ)) = (((u + 1 : ℕ) : ℤ), ((v - 1 : ℕ) : ℤ)) :=
              Prod.ext (by omega) (by omega)
            have h2 : (((H + u : ℕ) : ℤ) + 1, ((H + v : ℕ) : ℤ) - 1) = (((H + (u + 1) : ℕ) : ℤ), ((H + (v - 1) : ℕ) : ℤ)) :=
              Prod.ext (by omega) (by omega)
            rw [h1, ← heq, ← h2]; exact hq.2
          · have heq := hpt (u - 1) (v + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            have h1 : (((H + u : ℕ) : ℤ) - 1 - (H : ℤ), ((H + v : ℕ) : ℤ) + 1 - (H : ℤ)) = (((u - 1 : ℕ) : ℤ), ((v + 1 : ℕ) : ℤ)) :=
              Prod.ext (by omega) (by omega)
            have h2 : (((H + u : ℕ) : ℤ) - 1, ((H + v : ℕ) : ℤ) + 1) = (((H + (u - 1) : ℕ) : ℤ), ((H + (v + 1) : ℕ) : ℤ)) :=
              Prod.ext (by omega) (by omega)
            rw [h1, ← heq, ← h2]; exact hq.2
        · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext (by omega) (by omega)
        · intro ⟨a, b⟩ hq
          rw [mem_inter] at hq
          have hnb := hq.1
          rw [mem_neighbors_iff] at hnb
          simp only [Prod.mk.injEq] at hnb
          refine ⟨(a + (H : ℤ), b + (H : ℤ)), ?_, Prod.ext (by omega) (by omega)⟩
          rw [mem_inter]
          refine ⟨by rw [mem_neighbors_iff]; simp only [Prod.mk.injEq]; rcases hnb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega, ?_⟩
          rcases hnb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have heq := hpt (u + 1) v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            have h1 : ((u : ℤ) + 1 + (H : ℤ), (v : ℤ) + (H : ℤ)) = (((H + (u + 1) : ℕ) : ℤ), ((H + v : ℕ) : ℤ)) :=
              Prod.ext (by omega) (by omega)
            have h2 : ((u : ℤ) + 1, (v : ℤ)) = (((u + 1 : ℕ) : ℤ), (v : ℤ)) :=
              Prod.ext (by omega) rfl
            rw [h1, heq, ← h2]; exact hq.2
          · have heq := hpt (u - 1) v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by intro h; omega)
            have h1 : ((u : ℤ) - 1 + (H : ℤ), (v : ℤ) + (H : ℤ)) = (((H + (u - 1) : ℕ) : ℤ), ((H + v : ℕ) : ℤ)) :=
              Prod.ext (by omega) (by omega)
            have h2 : ((u : ℤ) - 1, (v : ℤ)) = (((u - 1 : ℕ) : ℤ), (v : ℤ)) :=
              Prod.ext (by omega) rfl
            rw [h1, heq, ← h2]; exact hq.2
          · have heq := hpt u (v + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            have h1 : ((u : ℤ) + (H : ℤ), (v : ℤ) + 1 + (H : ℤ)) = (((H + u : ℕ) : ℤ), ((H + (v + 1) : ℕ) : ℤ)) :=
              Prod.ext (by omega) (by omega)
            have h2 : ((u : ℤ), (v : ℤ) + 1) = ((u : ℤ), ((v + 1 : ℕ) : ℤ)) :=
              Prod.ext rfl (by omega)
            rw [h1, heq, ← h2]; exact hq.2
          · have heq := hpt u (v - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by intro h; omega)
            have h1 : ((u : ℤ) + (H : ℤ), (v : ℤ) - 1 + (H : ℤ)) = (((H + u : ℕ) : ℤ), ((H + (v - 1) : ℕ) : ℤ)) :=
              Prod.ext (by omega) (by omega)
            have h2 : ((u : ℤ), (v : ℤ) - 1) = ((u : ℤ), ((v - 1 : ℕ) : ℤ)) :=
              Prod.ext rfl (by omega)
            rw [h1, heq, ← h2]; exact hq.2
          · have heq := hpt (u + 1) (v - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            have h1 : ((u : ℤ) + 1 + (H : ℤ), (v : ℤ) - 1 + (H : ℤ)) = (((H + (u + 1) : ℕ) : ℤ), ((H + (v - 1) : ℕ) : ℤ)) :=
              Prod.ext (by omega) (by omega)
            have h2 : ((u : ℤ) + 1, (v : ℤ) - 1) = (((u + 1 : ℕ) : ℤ), ((v - 1 : ℕ) : ℤ)) :=
              Prod.ext (by omega) (by omega)
            rw [h1, heq, ← h2]; exact hq.2
          · have heq := hpt (u - 1) (v + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            have h1 : ((u : ℤ) - 1 + (H : ℤ), (v : ℤ) + 1 + (H : ℤ)) = (((H + (u - 1) : ℕ) : ℤ), ((H + (v + 1) : ℕ) : ℤ)) :=
              Prod.ext (by omega) (by omega)
            have h2 : ((u : ℤ) - 1, (v : ℤ) + 1) = (((u - 1 : ℕ) : ℤ), ((v + 1 : ℕ) : ℤ)) :=
              Prod.ext (by omega) (by omega)
            rw [h1, heq, ← h2]; exact hq.2
      rw [hcard]

lemma square_wave {k : ℕ} (hk : 3 ≤ k) {s u v : ℕ}
    (hs : s < 2 ^ (k - 1)) (hu1 : 1 ≤ u) (huH : u < 2 ^ (k - 1)) (hv1 : 1 ≤ v) (hvH : v < 2 ^ (k - 1))
    (huv : u + v = 2 ^ (k - 1) + 1) :
    (((2 ^ (k - 1) + u : ℕ) : ℤ), ((2 ^ (k - 1) + v : ℕ) : ℤ)) ∈ onAfter (2 ^ k + 2 ^ (k - 1) + s) ↔
      min u v ≤ s := by
  rw [square_bot_sealing (by omega) s hs u v hu1 huH hv1 hvH (by omega)]
  exact tmid_wave (by omega) hs hu1 huH hv1 hvH huv

lemma midCount_half {k r' : ℕ} (hk : 2 ≤ k) (hr1 : 2 ≤ r') (hrH : r' < 2 ^ (k - 1)) :
    midCount (2 ^ k) (2 ^ (k - 1) + r') = midCount (2 ^ (k - 1)) r' := by
  set B := 2 ^ k
  set H := 2 ^ (k - 1)
  have hBH : B = 2 * H := by
    show 2 ^ k = 2 * 2 ^ (k - 1)
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  unfold midCount
  refine Finset.card_bij (fun x _ => x - H) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_Ico] at hx ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hseal := square_bot_sealing hk (H - 1) (by omega) (x - H) (H + r' - 1 - (x - H))
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have h1 : (((H + (x - H) : ℕ) : ℤ), ((H + (H + r' - 1 - (x - H)) : ℕ) : ℤ)) =
        ((x : ℤ), ((B + (H + r') - 1 - x : ℕ) : ℤ)) := by apply Prod.ext <;> dsimp <;> omega
    have h2 : B + H + (H - 1) = 2 * B - 1 := by omega
    have h3 : H + (H - 1) = 2 * H - 1 := by omega
    rw [h1, h2, h3] at hseal
    exact hseal.mp hx.2
  · intro x₁ hx₁ x₂ hx₂ h
    rw [Finset.mem_filter, Finset.mem_Ico] at hx₁ hx₂
    omega
  · intro u hu
    rw [Finset.mem_filter, Finset.mem_Ico] at hu
    refine ⟨H + u, ?_, by omega⟩
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hseal := square_bot_sealing hk (H - 1) (by omega) u (H + r' - 1 - u)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have h1 : (((H + u : ℕ) : ℤ), ((H + (H + r' - 1 - u) : ℕ) : ℤ)) =
        (((H + u : ℕ) : ℤ), ((B + (H + r') - 1 - (H + u) : ℕ) : ℤ)) := by apply Prod.ext <;> dsimp <;> omega
    have h2 : B + H + (H - 1) = 2 * B - 1 := by omega
    have h3 : H + (H - 1) = 2 * H - 1 := by omega
    rw [h1, h2, h3] at hseal
    exact hseal.mpr hu.2

lemma square_diag_left {k : ℕ} (hk : 3 ≤ k) :
    ∀ u : ℕ, 1 ≤ u → u < 2 ^ (k - 2) →
      (Even u → (((2 ^ (k - 1) + u : ℕ) : ℤ), ((2 ^ (k - 1) + (2 ^ (k - 1) - u) : ℕ) : ℤ)) ∈ onAfter (2 ^ k + 2 ^ (k - 1) + (u + 1))) ∧
      (Odd u → ∀ t, (((2 ^ (k - 1) + u : ℕ) : ℤ), ((2 ^ (k - 1) + (2 ^ (k - 1) - u) : ℕ) : ℤ)) ∉ onAfter t) := by
  set B := 2 ^ k
  set H := 2 ^ (k - 1)
  set Q := 2 ^ (k - 2)
  have hBH : B = 2 * H := by
    show 2 ^ k = 2 * 2 ^ (k - 1); rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hHQ : H = 2 * Q := by
    show 2 ^ (k - 1) = 2 * 2 ^ (k - 2); rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
  have hQ2 : 2 ≤ Q := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  intro u
  induction u with
  | zero => intro h; omega
  | succ u ih =>
    intro _ huQ
    by_cases hu0 : u = 0
    · subst hu0
      refine ⟨by intro h; exfalso; exact Nat.not_even_one h, ?_⟩
      intro _ t
      exact square_border_u1_off (by omega) (by omega) (by omega) t
    · have hu1 : 1 ≤ u := by omega
      have hprev := ih hu1 (by omega)
      -- At time B + H + (u + 1), examine all 6 neighbors of (H + u + 1, H + (H - u - 1))!
      have hoff_at : (((H + (u + 1) : ℕ) : ℤ), ((H + (H - (u + 1)) : ℕ) : ℤ)) ∉ onAfter (B + H + (u + 1)) :=
        square_delay (by omega) (u + 1) (by omega) (u + 1) (H - (u + 1)) (by omega) (by omega) (by omega) (by omega) (by omega)
      have hnb_up : (((H + (u + 1) : ℕ) : ℤ), ((H + (H - u) : ℕ) : ℤ)) ∈ onAfter (B + H + (u + 1)) :=
        (square_wave hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).mpr (by omega)
      have hnb_right : (((H + (u + 2) : ℕ) : ℤ), ((H + (H - (u + 1)) : ℕ) : ℤ)) ∉ onAfter (B + H + (u + 1)) := by
        rw [square_wave hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        omega
      have hnb_left : (((H + u : ℕ) : ℤ), ((H + (H - (u + 1)) : ℕ) : ℤ)) ∉ onAfter (B + H + (u + 1)) :=
        square_delay (by omega) (u + 1) (by omega) u (H - (u + 1)) (by omega) (by omega) (by omega) (by omega) (by omega)
      have hnb_down : (((H + (u + 1) : ℕ) : ℤ), ((H + (H - (u + 2)) : ℕ) : ℤ)) ∉ onAfter (B + H + (u + 1)) :=
        square_delay (by omega) (u + 1) (by omega) (u + 1) (H - (u + 2)) (by omega) (by omega) (by omega) (by omega) (by omega)
      have hnb_dr : (((H + (u + 2) : ℕ) : ℤ), ((H + (H - (u + 2)) : ℕ) : ℤ)) ∉ onAfter (B + H + (u + 1)) :=
        square_delay (by omega) (u + 1) (by omega) (u + 2) (H - (u + 2)) (by omega) (by omega) (by omega) (by omega) (by omega)
      constructor
      · intro heven
        have hodd_u : Odd u := by
          rw [Nat.even_add_one, Nat.not_even_iff_odd] at heven; exact heven
        have hnb_ul : (((H + u : ℕ) : ℤ), ((H + (H - u) : ℕ) : ℤ)) ∉ onAfter (B + H + (u + 1)) :=
          hprev.2 hodd_u _
        rw [show B + H + (u + 1 + 1) = (B + H + (u + 1)) + 1 by omega,
          show onAfter (B + H + (u + 1) + 1) = next (onAfter (B + H + (u + 1))) from rfl,
          mem_next_iff]
        right
        have hsub : neighbors (((H + (u + 1) : ℕ) : ℤ), ((H + (H - (u + 1)) : ℕ) : ℤ)) ∩ onAfter (B + H + (u + 1)) =
            {(((H + (u + 1) : ℕ) : ℤ), ((H + (H - u) : ℕ) : ℤ))} := by
          ext ⟨a, b⟩
          simp only [mem_inter, mem_neighbors_iff, mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨hnb, hon⟩
            rcases hnb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact absurd (by simpa [show ((H + (u + 2) : ℕ) : ℤ) = ((H + (u + 1) : ℕ) : ℤ) + 1 by omega] using hon) hnb_right
            · exact absurd (by simpa [show ((H + u : ℕ) : ℤ) = ((H + (u + 1) : ℕ) : ℤ) - 1 by omega] using hon) hnb_left
            · omega
            · exact absurd (by simpa [show ((H + (H - (u + 2)) : ℕ) : ℤ) = ((H + (H - (u + 1)) : ℕ) : ℤ) - 1 by omega] using hon) hnb_down
            · exact absurd (by simpa [show ((H + (u + 2) : ℕ) : ℤ) = ((H + (u + 1) : ℕ) : ℤ) + 1 by omega,
                                      show ((H + (H - (u + 2)) : ℕ) : ℤ) = ((H + (H - (u + 1)) : ℕ) : ℤ) - 1 by omega] using hon) hnb_dr
            · exact absurd (by simpa [show ((H + u : ℕ) : ℤ) = ((H + (u + 1) : ℕ) : ℤ) - 1 by omega,
                                      show ((H + (H - u) : ℕ) : ℤ) = ((H + (H - (u + 1)) : ℕ) : ℤ) + 1 by omega] using hon) hnb_ul
          · rintro ⟨rfl, rfl⟩
            exact ⟨by right; right; left; omega, hnb_up⟩
        rw [hsub]; simp
      · intro hodd t
        have heven_u : Even u := by
          rw [Nat.odd_add_one, Nat.not_odd_iff_even] at hodd; exact hodd
        have hnb_ul : (((H + u : ℕ) : ℤ), ((H + (H - u) : ℕ) : ℤ)) ∈ onAfter (B + H + (u + 1)) :=
          hprev.1 heven_u
        by_cases ht : t < B + H + (u + 1)
        · intro hon; exact hoff_at (onAfter_mono (by omega) hon)
        · refine not_mem_onAfter_of_two_neighbors hoff_at ?_ t (by omega)
          have hsub : {(((H + (u + 1) : ℕ) : ℤ), ((H + (H - u) : ℕ) : ℤ)),
              (((H + u : ℕ) : ℤ), ((H + (H - u) : ℕ) : ℤ))} ⊆
              neighbors (((H + (u + 1) : ℕ) : ℤ), ((H + (H - (u + 1)) : ℕ) : ℤ)) ∩ onAfter (B + H + (u + 1)) := by
            intro q hq
            rw [mem_insert, mem_singleton] at hq
            rw [mem_inter]
            rcases hq with rfl | rfl
            · exact ⟨by rw [mem_neighbors_iff]; right; right; left; apply Prod.ext <;> dsimp <;> omega, hnb_up⟩
            · exact ⟨by rw [mem_neighbors_iff]; right; right; right; right; right; apply Prod.ext <;> dsimp <;> omega, hnb_ul⟩
          have hne : (((H + (u + 1) : ℕ) : ℤ), ((H + (H - u) : ℕ) : ℤ)) ≠
              (((H + u : ℕ) : ℤ), ((H + (H - u) : ℕ) : ℤ)) := by
            intro h; simp at h
          calc 2 = ({(((H + (u + 1) : ℕ) : ℤ), ((H + (H - u) : ℕ) : ℤ)),
                (((H + u : ℕ) : ℤ), ((H + (H - u) : ℕ) : ℤ))} : Finset Site).card := (card_pair hne).symm
            _ ≤ _ := card_le_card hsub

lemma square_diag_mid_off {k : ℕ} (hk : 3 ≤ k) (t : ℕ) :
    (((2 ^ (k - 1) + 2 ^ (k - 2) : ℕ) : ℤ), ((2 ^ (k - 1) + 2 ^ (k - 2) : ℕ) : ℤ)) ∉ onAfter t := by
  set B := 2 ^ k
  set H := 2 ^ (k - 1)
  set Q := 2 ^ (k - 2)
  have hBH : B = 2 * H := by
    show 2 ^ k = 2 * 2 ^ (k - 1); rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hHQ : H = 2 * Q := by
    show 2 ^ (k - 1) = 2 * 2 ^ (k - 2); rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
  have hQ2 : 2 ≤ Q := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have hoff : (((H + Q : ℕ) : ℤ), ((H + Q : ℕ) : ℤ)) ∉ onAfter (B + H + Q) :=
    square_delay (by omega) Q (by omega) Q Q (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases ht : t < B + H + Q
  · intro hon; exact hoff (onAfter_mono (by omega) hon)
  · refine not_mem_onAfter_of_two_neighbors hoff ?_ t (by omega)
    have hup : (((H + Q : ℕ) : ℤ), ((H + (Q + 1) : ℕ) : ℤ)) ∈ onAfter (B + H + Q) :=
      (square_wave hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).mpr (by omega)
    have hrt : (((H + (Q + 1) : ℕ) : ℤ), ((H + Q : ℕ) : ℤ)) ∈ onAfter (B + H + Q) :=
      (square_wave hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).mpr (by omega)
    have hsub : {(((H + Q : ℕ) : ℤ), ((H + (Q + 1) : ℕ) : ℤ)),
        (((H + (Q + 1) : ℕ) : ℤ), ((H + Q : ℕ) : ℤ))} ⊆
        neighbors (((H + Q : ℕ) : ℤ), ((H + Q : ℕ) : ℤ)) ∩ onAfter (B + H + Q) := by
      intro q hq
      rw [mem_insert, mem_singleton] at hq
      rw [mem_inter]
      rcases hq with rfl | rfl
      · exact ⟨by rw [mem_neighbors_iff]; right; right; left; apply Prod.ext <;> dsimp <;> omega, hup⟩
      · exact ⟨by rw [mem_neighbors_iff]; left; apply Prod.ext <;> dsimp <;> omega, hrt⟩
    have hne : (((H + Q : ℕ) : ℤ), ((H + (Q + 1) : ℕ) : ℤ)) ≠
        (((H + (Q + 1) : ℕ) : ℤ), ((H + Q : ℕ) : ℤ)) := by
      intro h; simp at h
    calc 2 = ({(((H + Q : ℕ) : ℤ), ((H + (Q + 1) : ℕ) : ℤ)),
          (((H + (Q + 1) : ℕ) : ℤ), ((H + Q : ℕ) : ℤ))} : Finset Site).card := (card_pair hne).symm
      _ ≤ _ := card_le_card hsub

theorem a_odd_contact (n : ℕ) (hn : 1 ≤ n) : a (3 * 2 ^ (n + 1) + 1) = 2 ^ n + 2 := by
  set k := n + 2
  set B := 2 ^ k
  set H := 2 ^ (k - 1)
  set Q := 2 ^ (k - 2)
  have hk3 : 3 ≤ k := by omega
  have hH_eq : H = 2 ^ (n + 1) := by show 2 ^ (n + 2 - 1) = 2 ^ (n + 1); congr 1
  have hQ_eq : Q = 2 ^ n := by show 2 ^ (n + 2 - 2) = 2 ^ n; congr 1
  have hBH : B = 2 * H := by
    show 2 ^ k = 2 * 2 ^ (k - 1); rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hHQ : H = 2 * Q := by
    show 2 ^ (k - 1) = 2 * 2 ^ (k - 2); rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
  have hQ2 : 2 ≤ Q := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  have hrow : 3 * 2 ^ (n + 1) + 1 = B + (H + 1) := by omega
  rw [hrow, a_add_dyadic (k := k) (r := H + 1) (by omega) (by omega) (by omega)]
  rw [show H + 1 = 2 ^ (n + 1) + 1 by omega, a_two_pow_add_one (n + 1) (by omega)]
  have hmid : midCount B (H + 1) = Q - 2 := by
    unfold midCount
    have hbij : ((Finset.Ico (H + 1) B).filter (fun x : ℕ => ((x : ℤ), ((B + (H + 1) - 1 - x : ℕ) : ℤ)) ∈ onAfter (2 * B - 1))).card =
        ((Finset.Ico 1 H).filter (fun u : ℕ => Even u ∧ u ≠ Q)).card := by
      refine Finset.card_bij (fun x _ => x - H) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter, Finset.mem_Ico] at hx ⊢
        set u := x - H
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        have hsite : ((x : ℤ), ((B + (H + 1) - 1 - x : ℕ) : ℤ)) =
            (((H + u : ℕ) : ℤ), ((H + (H - u) : ℕ) : ℤ)) := by apply Prod.ext <;> dsimp <;> omega
        rw [hsite] at hx
        by_cases hlt : u < Q
        · refine ⟨?_, by omega⟩
          by_contra hne
          rw [Nat.not_even_iff_odd] at hne
          exact (square_diag_left hk3 u (by omega) hlt).2 hne _ hx.2
        · by_cases heq : u = Q
          · exfalso
            have hsite2 : (((H + u : ℕ) : ℤ), ((H + (H - u) : ℕ) : ℤ)) =
                (((H + Q : ℕ) : ℤ), ((H + Q : ℕ) : ℤ)) := by apply Prod.ext <;> dsimp <;> omega
            rw [hsite2] at hx
            exact square_diag_mid_off hk3 _ hx.2
          · refine ⟨?_, heq⟩
            rw [← swap_mem_onAfter] at hx
            by_contra hne
            rw [Nat.not_even_iff_odd] at hne
            have hodd' : Odd (H - u) := by
              have hE : Even H := ⟨Q, by omega⟩
              rcases hE with ⟨q, hq⟩
              rcases hne with ⟨m, hm⟩
              exact ⟨q - m - 1, by omega⟩
            have hsite2 : (((H + (H - u) : ℕ) : ℤ), ((H + u : ℕ) : ℤ)) =
                (((H + (H - u) : ℕ) : ℤ), ((H + (H - (H - u)) : ℕ) : ℤ)) := by apply Prod.ext <;> dsimp <;> omega
            rw [hsite2] at hx
            exact (square_diag_left hk3 (H - u) (by omega) (by omega)).2 hodd' _ hx.2
      · intro x₁ hx₁ x₂ hx₂ h
        rw [Finset.mem_filter, Finset.mem_Ico] at hx₁ hx₂
        omega
      · intro u hu
        rw [Finset.mem_filter, Finset.mem_Ico] at hu
        refine ⟨H + u, ?_, by omega⟩
        rw [Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        have hsite : (((H + u : ℕ) : ℤ), ((B + (H + 1) - 1 - (H + u) : ℕ) : ℤ)) =
            (((H + u : ℕ) : ℤ), ((H + (H - u) : ℕ) : ℤ)) := by apply Prod.ext <;> dsimp <;> omega
        rw [hsite]
        by_cases hlt : u < Q
        · exact onAfter_mono (by omega) ((square_diag_left hk3 u (by omega) hlt).1 hu.2.1)
        · rw [← swap_mem_onAfter]
          have hsite2 : (((H + (H - u) : ℕ) : ℤ), ((H + u : ℕ) : ℤ)) =
              (((H + (H - u) : ℕ) : ℤ), ((H + (H - (H - u)) : ℕ) : ℤ)) := by apply Prod.ext <;> dsimp <;> omega
          rw [hsite2]
          have hev' : Even (H - u) := by
            rcases hu.2.1 with ⟨m, hm⟩
            exact ⟨Q - m, by omega⟩
          exact onAfter_mono (by omega) ((square_diag_left hk3 (H - u) (by omega) (by omega)).1 hev')
    rw [hbij]
    -- Count even u in [1, 2Q) with u ≠ Q: bijection with (Ico 1 Q).erase (Q / 2) via t ↦ 2 * t
    have hcount : ((Finset.Ico 1 H).filter (fun u : ℕ => Even u ∧ u ≠ Q)).card =
        ((Finset.Ico 1 Q).filter (fun t : ℕ => 2 * t ≠ Q)).card := by
      refine Finset.card_bij (fun u _ => u / 2) ?_ ?_ ?_
      · intro u hu
        rw [Finset.mem_filter, Finset.mem_Ico] at hu ⊢
        rcases hu.2.1 with ⟨m, hm⟩
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · intro u₁ hu₁ u₂ hu₂ h
        rw [Finset.mem_filter, Finset.mem_Ico] at hu₁ hu₂
        rcases hu₁.2.1 with ⟨m₁, hm₁⟩
        rcases hu₂.2.1 with ⟨m₂, hm₂⟩
        omega
      · intro t ht
        rw [Finset.mem_filter, Finset.mem_Ico] at ht
        refine ⟨2 * t, ?_, by omega⟩
        rw [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨by omega, by omega⟩, ⟨⟨t, by omega⟩, ht.2⟩⟩
    rw [hcount]
    have herase : (Finset.Ico 1 Q).filter (fun t : ℕ => 2 * t ≠ Q) = (Finset.Ico 1 Q).erase (Q / 2) := by
      apply Finset.ext; intro t
      rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_Ico]
      have hQeven : 2 ∣ Q := by
        rw [hQ_eq]; exact dvd_pow_self 2 (by omega)
      rcases hQeven with ⟨q, hq⟩
      omega
    rw [herase, Finset.card_erase_of_mem (by rw [Finset.mem_Ico]; omega), Nat.card_Ico]
    omega
  rw [← hH_eq, hmid]
  omega

/-! ### Section 5: Verified bitmask simulator for `T_mid(B)`, Theorem 3, and `OMA.solution` -/

def lorRange (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  (List.range n).foldl (fun acc x => acc ||| f x) 0

def domainMask (B : ℕ) : ℕ :=
  let W := B + 1
  lorRange B fun x =>
    lorRange B fun y =>
      if 0 < x ∧ 0 < y ∧ B < x + y then 1 <<< (x * W + y) else 0

def rayXBits (B s : ℕ) : ℕ :=
  let W := B + 1
  lorRange (min B (s + 1)) fun y => 1 <<< (B * W + y)

def rayYBits (B s : ℕ) : ℕ :=
  let W := B + 1
  lorRange (min B (s + 1)) fun x => 1 <<< (x * W + B)

def stepTMid (B d s m : ℕ) : ℕ :=
  let W := B + 1
  let f := m ||| rayXBits B s ||| rayYBits B s
  let b0 := f >>> W
  let b1 := f <<< W
  let b2 := f >>> 1
  let b3 := f <<< 1
  let b4 := f >>> B
  let b5 := f <<< B
  let o1 := b0 ||| b1
  let t1 := b0 &&& b1
  let t2 := t1 ||| (o1 &&& b2)
  let o2 := o1 ||| b2
  let t3 := t2 ||| (o2 &&& b3)
  let o3 := o2 ||| b3
  let t4 := t3 ||| (o3 &&& b4)
  let o4 := o3 ||| b4
  let t5 := t4 ||| (o4 &&& b5)
  let o5 := o4 ||| b5
  let exact1 := (o5 &&& d) ^^^ (t5 &&& d)
  m ||| exact1

def runTMidAux (B d : ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => stepTMid B d s (runTMidAux B d s)

def runTMid (B s : ℕ) : ℕ := runTMidAux B (domainMask B) s

def midCountBit (B r : ℕ) : ℕ :=
  (List.range (B - r)).countP (fun j =>
    (runTMid B (B - 1)).testBit ((r + j) * (B + 1) + (B - 1 - j)))

lemma testBit_foldl_lor (l : List ℕ) (f : ℕ → ℕ) (init i : ℕ) :
    (l.foldl (fun acc x => acc ||| f x) init).testBit i = true ↔
      init.testBit i = true ∨ ∃ a ∈ l, (f a).testBit i = true := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨b, hb, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨a, Or.inl rfl, h⟩
      · exact Or.inr ⟨b, Or.inr hb, h⟩
    · rintro (h | ⟨b, rfl | hb, h⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨b, hb, h⟩

lemma testBit_lorRange (n : ℕ) (f : ℕ → ℕ) (i : ℕ) :
    (lorRange n f).testBit i = true ↔ ∃ a < n, (f a).testBit i = true := by
  unfold lorRange
  rw [testBit_foldl_lor]
  simp [List.mem_range]

lemma testBit_domainMask (B x y : ℕ) (hx : x ≤ B) (hy : y ≤ B) :
    (domainMask B).testBit (x * (B + 1) + y) = true ↔ 0 < x ∧ x < B ∧ 0 < y ∧ y < B ∧ B < x + y := by
  unfold domainMask
  simp only [testBit_lorRange]
  constructor
  · rintro ⟨x', hx', y', hy', hbit⟩
    split_ifs at hbit with hcond
    · rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at hbit
      have heq : x' * (B + 1) + y' = x * (B + 1) + y := by simpa using hbit
      have hx'eq : x' = x := by
        have h1 : (x' * (B + 1) + y') / (B + 1) = x' := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
        have h2 : (x * (B + 1) + y) / (B + 1) = x := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
        rw [← h1, heq, h2]
      have hy'eq : y' = y := by subst hx'eq; omega
      subst hx'eq; subst hy'eq
      exact ⟨hcond.1, hx', hcond.2.1, hy', hcond.2.2⟩
    · simp at hbit
  · rintro ⟨hx0, hxB, hy0, hyB, hxy⟩
    refine ⟨x, hxB, y, hyB, ?_⟩
    rw [if_pos ⟨hx0, hy0, hxy⟩, Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp

lemma testBit_rayXBits (B s x y : ℕ) (hx : x ≤ B) (hy : y ≤ B) :
    (rayXBits B s).testBit (x * (B + 1) + y) = true ↔ x = B ∧ y < B ∧ y ≤ s := by
  unfold rayXBits
  simp only [testBit_lorRange]
  constructor
  · rintro ⟨y', hy', hbit⟩
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at hbit
    have heq : B * (B + 1) + y' = x * (B + 1) + y := by simpa using hbit
    have h1 : (B * (B + 1) + y') / (B + 1) = B := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
    have h2 : (x * (B + 1) + y) / (B + 1) = x := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
    have hxeq : x = B := by rw [← h2, ← heq, h1]
    have hyeq : y = y' := by subst hxeq; omega
    subst hxeq; subst hyeq
    omega
  · rintro ⟨rfl, hyB, hys⟩
    refine ⟨y, by omega, ?_⟩
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp

lemma testBit_rayYBits (B s x y : ℕ) (hx : x ≤ B) (hy : y ≤ B) :
    (rayYBits B s).testBit (x * (B + 1) + y) = true ↔ y = B ∧ x < B ∧ x ≤ s := by
  unfold rayYBits
  simp only [testBit_lorRange]
  constructor
  · rintro ⟨x', hx', hbit⟩
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at hbit
    have heq : x' * (B + 1) + B = x * (B + 1) + y := by simpa using hbit
    have h1 : (x' * (B + 1) + B) / (B + 1) = x' := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
    have h2 : (x * (B + 1) + y) / (B + 1) = x := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
    have hxeq : x = x' := by rw [← h2, ← heq, h1]
    have hyeq : y = B := by subst hxeq; omega
    subst hxeq; subst hyeq
    omega
  · rintro ⟨rfl, hxB, hxs⟩
    refine ⟨x, by omega, ?_⟩
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp

lemma exact1_bool (b0 b1 b2 b3 b4 b5 : Bool) :
    (let o1 := b0 || b1; let t1 := b0 && b1
     let t2 := t1 || (o1 && b2); let o2 := o1 || b2
     let t3 := t2 || (o2 && b3); let o3 := o2 || b3
     let t4 := t3 || (o3 && b4); let o4 := o3 || b4
     let t5 := t4 || (o4 && b5); let o5 := o4 || b5
     xor o5 t5) =
    decide ((if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
            (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0) = 1) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl

lemma runTMid_succ (B s : ℕ) : runTMid B (s + 1) = stepTMid B (domainMask B) s (runTMid B s) := rfl

lemma runTMid_zero (B : ℕ) : runTMid B 0 = 0 := rfl

lemma runTMid_sub_domain (B : ℕ) :
    ∀ s i, (runTMid B s).testBit i = true → (domainMask B).testBit i = true := by
  intro s
  induction s with
  | zero => intro i h; simp [runTMid_zero] at h
  | succ s ih =>
    intro i h
    rw [runTMid_succ] at h
    simp only [stepTMid, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and,
      Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact ih i h1
    · cases hd : (domainMask B).testBit i
      · simp [hd] at h2
      · rfl

lemma runTMid_spec {k : ℕ} (hk : 1 ≤ k) :
    ∀ s < 2 ^ k, ∀ x y : ℕ, 0 < x → x < 2 ^ k → 0 < y → y < 2 ^ k → 2 ^ k < x + y →
      ((runTMid (2 ^ k) s).testBit (x * (2 ^ k + 1) + y) = true ↔
        ((x : ℤ), (y : ℤ)) ∈ onAfter (2 ^ k + s)) := by
  set B := 2 ^ k
  have hB2 : 2 ≤ B := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  intro s
  induction s with
  | zero =>
    intro _ x y hx0 hxB hy0 hyB hxy
    simp only [runTMid, runTMidAux, Nat.zero_testBit, Bool.false_eq_true, Nat.add_zero, false_iff]
    intro hon
    have hdel := middle_triangle_delay hk (by omega : 0 < 2 ^ k)
      (x := (x : ℤ)) (y := (y : ℤ))
      (by omega) (by show (x : ℤ) < (B : ℤ); omega)
      (by omega) (by show (y : ℤ) < (B : ℤ); omega)
      (by show (B : ℤ) < (x : ℤ) + (y : ℤ); omega)
      (by simpa using hon)
    omega
  | succ s ih =>
    intro hs x y hx0 hxB hy0 hyB hxy
    have hdom : (domainMask B).testBit (x * (B + 1) + y) = true :=
      (testBit_domainMask B x y (by omega) (by omega)).mpr ⟨hx0, hxB, hy0, hyB, hxy⟩
    set f := runTMid B s ||| rayXBits B s ||| rayYBits B s
    have hf : ∀ x' y' : ℕ, 0 < x' → x' ≤ B → 0 < y' → y' ≤ B → B ≤ x' + y' → x' + y' < 2 * B →
        (f.testBit (x' * (B + 1) + y') = true ↔ ((x' : ℤ), (y' : ℤ)) ∈ onAfter (B + s)) := by
      intro x' y' hx'0 hx'B hy'0 hy'B hsum hlt2B
      simp only [f, Nat.testBit_or, Bool.or_eq_true,
        testBit_rayXBits B s x' y' hx'B hy'B, testBit_rayYBits B s x' y' hx'B hy'B]
      by_cases hx'eq : x' = B
      · subst hx'eq
        have hnd : (runTMid B s).testBit (B * (B + 1) + y') = false := by
          cases hb : (runTMid B s).testBit (B * (B + 1) + y')
          · rfl
          · exfalso
            have := (testBit_domainMask B B y' le_rfl hy'B).mp (runTMid_sub_domain B s _ hb)
            omega
        rw [hnd, ray_x_iff hk (by omega : s < 2 ^ k)]
        simp only [Bool.false_eq_true, false_or]
        constructor
        · rintro (⟨_, _, h⟩ | ⟨h, _⟩)
          · exact h
          · omega
        · intro h; left; exact ⟨trivial, by omega, h⟩
      · by_cases hy'eq : y' = B
        · subst hy'eq
          have hnd : (runTMid B s).testBit (x' * (B + 1) + B) = false := by
            cases hb : (runTMid B s).testBit (x' * (B + 1) + B)
            · rfl
            · exfalso
              have := (testBit_domainMask B x' B hx'B le_rfl).mp (runTMid_sub_domain B s _ hb)
              omega
          rw [hnd, ray_y_iff hk (by omega : s < 2 ^ k)]
          simp only [Bool.false_eq_true, false_or]
          constructor
          · rintro (⟨h, _⟩ | ⟨_, _, h⟩)
            · omega
            · exact h
          · intro h; right; exact ⟨trivial, by omega, h⟩
        · by_cases hsumB : x' + y' = B
          · have hnd : (runTMid B s).testBit (x' * (B + 1) + y') = false := by
              cases hb : (runTMid B s).testBit (x' * (B + 1) + y')
              · rfl
              · exfalso
                have := (testBit_domainMask B x' y' hx'B hy'B).mp (runTMid_sub_domain B s _ hb)
                omega
            have hoff := dyadic_noncorner_off_first_quad hk hx'0 hy'0 hsumB (B + s)
            rw [hnd]; simp [hx'eq, hy'eq, hoff]
          · have hspec := ih (by omega) x' y' hx'0 (by omega) hy'0 (by omega) (by omega)
            simp [hx'eq, hy'eq, hspec]
    set idx := x * (B + 1) + y
    have hx2 : 2 ≤ x := by omega
    have hy2 : 2 ≤ y := by omega
    have hstep_bit : (runTMid B (s + 1)).testBit idx = true ↔
        (runTMid B s).testBit idx = true ∨
        ((if f.testBit ((x + 1) * (B + 1) + y) then 1 else 0) +
         (if f.testBit ((x - 1) * (B + 1) + y) then 1 else 0) +
         (if f.testBit (x * (B + 1) + (y + 1)) then 1 else 0) +
         (if f.testBit (x * (B + 1) + (y - 1)) then 1 else 0) +
         (if f.testBit ((x + 1) * (B + 1) + (y - 1)) then 1 else 0) +
         (if f.testBit ((x - 1) * (B + 1) + (y + 1)) then 1 else 0) = 1) := by
      rw [runTMid_succ]
      simp only [stepTMid, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and,
        Bool.or_eq_true, hdom, Bool.and_true]
      have hx1 : 1 ≤ x := by omega
      have hy1 : 1 ≤ y := by omega
      have h0 : (f >>> (B + 1)).testBit idx = f.testBit ((x + 1) * (B + 1) + y) := by
        rw [Nat.testBit_shiftRight]; congr 1; dsimp [idx]; ring
      have h1 : (f <<< (B + 1)).testBit idx = f.testBit ((x - 1) * (B + 1) + y) := by
        have hle : B + 1 ≤ x * (B + 1) + y := by nlinarith
        rw [Nat.testBit_shiftLeft, decide_eq_true hle, Bool.true_and]
        congr 1; dsimp [idx]; zify [hx1, hle]; ring
      have h2 : (f >>> 1).testBit idx = f.testBit (x * (B + 1) + (y + 1)) := by
        rw [Nat.testBit_shiftRight]; congr 1; dsimp [idx]; omega
      have h3 : (f <<< 1).testBit idx = f.testBit (x * (B + 1) + (y - 1)) := by
        rw [Nat.testBit_shiftLeft, decide_eq_true (by dsimp [idx]; omega), Bool.true_and]
        congr 1; dsimp [idx]; omega
      have h4 : (f >>> B).testBit idx = f.testBit ((x + 1) * (B + 1) + (y - 1)) := by
        rw [Nat.testBit_shiftRight]; congr 1; dsimp [idx]; zify [hy1]; ring
      have h5 : (f <<< B).testBit idx = f.testBit ((x - 1) * (B + 1) + (y + 1)) := by
        have hle : B ≤ x * (B + 1) + y := by nlinarith
        rw [Nat.testBit_shiftLeft, decide_eq_true hle, Bool.true_and]
        congr 1; dsimp [idx]; zify [hx1, hle]; ring
      change (runTMid B s).testBit idx = true ∨ _ = true ↔ _
      rw [h0, h1, h2, h3, h4, h5]
      rw [exact1_bool, decide_eq_true_iff]
    rw [hstep_bit, ih (by omega) x y hx0 hxB hy0 hyB hxy,
      show B + (s + 1) = (B + s) + 1 by omega,
      show onAfter (B + s + 1) = next (onAfter (B + s)) from rfl,
      mem_next_iff]
    have hcard : (neighbors ((x : ℤ), (y : ℤ)) ∩ onAfter (B + s)).card =
        (if f.testBit ((x + 1) * (B + 1) + y) then 1 else 0) +
        (if f.testBit ((x - 1) * (B + 1) + y) then 1 else 0) +
        (if f.testBit (x * (B + 1) + (y + 1)) then 1 else 0) +
        (if f.testBit (x * (B + 1) + (y - 1)) then 1 else 0) +
        (if f.testBit ((x + 1) * (B + 1) + (y - 1)) then 1 else 0) +
        (if f.testBit ((x - 1) * (B + 1) + (y + 1)) then 1 else 0) := by
      have hn0 : ((x : ℤ) + 1, (y : ℤ)) ∈ onAfter (B + s) ↔ f.testBit ((x + 1) * (B + 1) + y) = true := by
        rw [hf (x + 1) y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact Iff.of_eq (congrArg (· ∈ onAfter (B + s)) (Prod.ext (by omega) rfl))
      have hn1 : ((x : ℤ) - 1, (y : ℤ)) ∈ onAfter (B + s) ↔ f.testBit ((x - 1) * (B + 1) + y) = true := by
        rw [hf (x - 1) y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact Iff.of_eq (congrArg (· ∈ onAfter (B + s)) (Prod.ext (by omega) rfl))
      have hn2 : ((x : ℤ), (y : ℤ) + 1) ∈ onAfter (B + s) ↔ f.testBit (x * (B + 1) + (y + 1)) = true := by
        rw [hf x (y + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact Iff.of_eq (congrArg (· ∈ onAfter (B + s)) (Prod.ext rfl (by omega)))
      have hn3 : ((x : ℤ), (y : ℤ) - 1) ∈ onAfter (B + s) ↔ f.testBit (x * (B + 1) + (y - 1)) = true := by
        rw [hf x (y - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact Iff.of_eq (congrArg (· ∈ onAfter (B + s)) (Prod.ext rfl (by omega)))
      have hn4 : ((x : ℤ) + 1, (y : ℤ) - 1) ∈ onAfter (B + s) ↔ f.testBit ((x + 1) * (B + 1) + (y - 1)) = true := by
        rw [hf (x + 1) (y - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact Iff.of_eq (congrArg (· ∈ onAfter (B + s)) (Prod.ext (by omega) (by omega)))
      have hn5 : ((x : ℤ) - 1, (y : ℤ) + 1) ∈ onAfter (B + s) ↔ f.testBit ((x - 1) * (B + 1) + (y + 1)) = true := by
        rw [hf (x - 1) (y + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact Iff.of_eq (congrArg (· ∈ onAfter (B + s)) (Prod.ext (by omega) (by omega)))
      rw [show neighbors ((x : ℤ), (y : ℤ)) ∩ onAfter (B + s) =
          (neighbors ((x : ℤ), (y : ℤ))).filter (· ∈ onAfter (B + s)) by ext; simp [mem_inter, mem_filter]]
      unfold neighbors
      rw [Finset.card_filter, Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_singleton]
      simp only [hn0, hn1, hn2, hn3, hn4, hn5]
      ring
    rw [hcard]

lemma midCount_eq_bit {k r : ℕ} (hk : 1 ≤ k) (hr1 : 2 ≤ r) (hrB : r < 2 ^ k) :
    midCount (2 ^ k) r = midCountBit (2 ^ k) r := by
  unfold midCount midCountBit
  have hcnt : (List.range (2 ^ k - r)).countP (fun j =>
      (runTMid (2 ^ k) (2 ^ k - 1)).testBit ((r + j) * (2 ^ k + 1) + (2 ^ k - 1 - j))) =
      ((Finset.range (2 ^ k - r)).filter (fun j : ℕ =>
        (runTMid (2 ^ k) (2 ^ k - 1)).testBit ((r + j) * (2 ^ k + 1) + (2 ^ k - 1 - j)) = true)).card := by
    let p : ℕ → Bool := fun j => (runTMid (2 ^ k) (2 ^ k - 1)).testBit ((r + j) * (2 ^ k + 1) + (2 ^ k - 1 - j))
    change (List.range (2 ^ k - r)).countP p = ((Finset.range (2 ^ k - r)).filter (fun j : ℕ => p j = true)).card
    rw [List.countP_eq_length_filter]
    have hnd : (List.range (2 ^ k - r)).Nodup := List.nodup_range
    have hcard := List.toFinset_card_of_nodup (hnd.filter p)
    rw [← hcard]
    congr 1; apply Finset.ext; intro j
    simp [List.mem_range, Finset.mem_filter, Finset.mem_range]
  rw [hcnt]
  refine Finset.card_bij (fun x _ => x - r) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_Ico] at hx
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    have hspec := runTMid_spec hk (2 ^ k - 1) (by omega) x (2 ^ k + r - 1 - x)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show 2 ^ k + (2 ^ k - 1) = 2 * 2 ^ k - 1 by omega] at hspec
    have hidx : (r + (x - r)) * (2 ^ k + 1) + (2 ^ k - 1 - (x - r)) = x * (2 ^ k + 1) + (2 ^ k + r - 1 - x) := by
      have h1 : r + (x - r) = x := by omega
      have h2 : 2 ^ k - 1 - (x - r) = 2 ^ k + r - 1 - x := by omega
      rw [h1, h2]
    rw [hidx]
    exact hspec.mpr hx.2
  · intro x₁ hx₁ x₂ hx₂ h
    rw [Finset.mem_filter, Finset.mem_Ico] at hx₁ hx₂
    omega
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    refine ⟨r + j, ?_, by omega⟩
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hspec := runTMid_spec hk (2 ^ k - 1) (by omega) (r + j) (2 ^ k + r - 1 - (r + j))
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show 2 ^ k + (2 ^ k - 1) = 2 * 2 ^ k - 1 by omega] at hspec
    have hidx : (r + j) * (2 ^ k + 1) + (2 ^ k + r - 1 - (r + j)) = (r + j) * (2 ^ k + 1) + (2 ^ k - 1 - j) := by
      congr 1; omega
    rw [hidx] at hspec
    exact hspec.mp hj.2

lemma midCountBit_8_4 : midCountBit 8 4 = 2 := by decide +kernel
lemma midCountBit_64_28 : midCountBit 64 28 = 24 := by decide +kernel

lemma midCount_8_4 : midCount 8 4 = 2 := by
  have := midCount_eq_bit (k := 3) (r := 4) (by omega) (by omega) (by decide)
  norm_num at this
  rw [this, midCountBit_8_4]

lemma midCount_64_28 : midCount 64 28 = 24 := by
  have := midCount_eq_bit (k := 6) (r := 28) (by omega) (by omega) (by decide)
  norm_num at this
  rw [this, midCountBit_64_28]

/-! #### Verified bitmask simulation of `onAfter t` inside `hexNorm < 32` to certify interior freezing at `t = 31` -/

def hex31Mask : ℕ :=
  let W := 65
  lorRange 65 fun a =>
    lorRange 65 fun b =>
      let x : ℤ := (a : ℤ) - 32
      let y : ℤ := (b : ℤ) - 32
      if max x.natAbs (max y.natAbs (x + y).natAbs) < 32 then 1 <<< (a * W + b) else 0

def stepFull32 (d m : ℕ) : ℕ :=
  let W := 65
  let b0 := m >>> W
  let b1 := m <<< W
  let b2 := m >>> 1
  let b3 := m <<< 1
  let b4 := m >>> 64
  let b5 := m <<< 64
  let o1 := b0 ||| b1
  let t1 := b0 &&& b1
  let t2 := t1 ||| (o1 &&& b2)
  let o2 := o1 ||| b2
  let t3 := t2 ||| (o2 &&& b3)
  let o3 := o2 ||| b3
  let t4 := t3 ||| (o3 &&& b4)
  let o4 := o3 ||| b4
  let t5 := t4 ||| (o4 &&& b5)
  let o5 := o4 ||| b5
  let exact1 := (o5 &&& d) ^^^ (t5 &&& d)
  m ||| exact1

def runFull32Aux (d : ℕ) : ℕ → ℕ
  | 0 => 1 <<< (32 * 65 + 32)
  | t + 1 => stepFull32 d (runFull32Aux d t)

def runFull32 (t : ℕ) : ℕ := runFull32Aux hex31Mask t

lemma testBit_hex31Mask (a b : ℕ) (ha : a < 65) (hb : b < 65) :
    hex31Mask.testBit (a * 65 + b) = true ↔ hexNorm ((a : ℤ) - 32, (b : ℤ) - 32) < 32 := by
  unfold hex31Mask hexNorm
  simp only [testBit_lorRange]
  constructor
  · rintro ⟨a', ha', b', hb', hbit⟩
    split_ifs at hbit with hcond
    · rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at hbit
      have heq : a' * 65 + b' = a * 65 + b := by simpa using hbit
      have ha'eq : a' = a := by omega
      have hb'eq : b' = b := by omega
      subst ha'eq; subst hb'eq
      exact hcond
    · simp at hbit
  · intro hcond
    refine ⟨a, ha, b, hb, ?_⟩
    rw [if_pos hcond, Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp

lemma runFull32_zero : runFull32 0 = 1 <<< (32 * 65 + 32) := rfl

lemma runFull32_succ (t : ℕ) : runFull32 (t + 1) = stepFull32 hex31Mask (runFull32 t) := rfl

lemma runFull32_sub_hex31 :
    ∀ t i, (runFull32 t).testBit i = true → hex31Mask.testBit i = true := by
  intro t
  induction t with
  | zero =>
    intro i h
    rw [runFull32_zero, Nat.one_shiftLeft, Nat.testBit_two_pow] at h
    have hi : i = 32 * 65 + 32 := (decide_eq_true_eq.mp h).symm
    subst hi
    exact (testBit_hex31Mask 32 32 (by omega) (by omega)).mpr (by decide)
  | succ t ih =>
    intro i h
    rw [runFull32_succ] at h
    simp only [stepFull32, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and,
      Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact ih i h1
    · cases hd : hex31Mask.testBit i
      · simp [hd] at h2
      · rfl

lemma runFull32_spec :
    ∀ t ≤ 32, ∀ a b : ℕ, a < 65 → b < 65 → hexNorm ((a : ℤ) - 32, (b : ℤ) - 32) < 32 →
      ((runFull32 t).testBit (a * 65 + b) = true ↔ ((a : ℤ) - 32, (b : ℤ) - 32) ∈ onAfter t) := by
  intro t
  induction t with
  | zero =>
    intro _ a b ha hb _
    simp only [runFull32_zero, Nat.one_shiftLeft, Nat.testBit_two_pow, onAfter, mem_singleton, Prod.mk.injEq]
    constructor
    · intro h
      have heq : 32 * 65 + 32 = a * 65 + b := by simpa using h
      omega
    · rintro ⟨h1, h2⟩
      have ha' : a = 32 := by omega
      have hb' : b = 32 := by omega
      subst ha'; subst hb'; simp
  | succ t ih =>
    intro ht a b ha hb hnorm
    have ha1 : 1 ≤ a := by simp only [hexNorm] at hnorm; omega
    have ha63 : a ≤ 63 := by simp only [hexNorm] at hnorm; omega
    have hb1 : 1 ≤ b := by simp only [hexNorm] at hnorm; omega
    have hb63 : b ≤ 63 := by simp only [hexNorm] at hnorm; omega
    have hdom : hex31Mask.testBit (a * 65 + b) = true :=
      (testBit_hex31Mask a b ha hb).mpr hnorm
    have hf : ∀ a' b' : ℕ, a' < 65 → b' < 65 →
        ((runFull32 t).testBit (a' * 65 + b') = true ↔ ((a' : ℤ) - 32, (b' : ℤ) - 32) ∈ onAfter t) := by
      intro a' b' ha' hb'
      by_cases hn' : hexNorm ((a' : ℤ) - 32, (b' : ℤ) - 32) < 32
      · exact ih (by omega) a' b' ha' hb' hn'
      · have hnd : (runFull32 t).testBit (a' * 65 + b') = false := by
          cases hbit : (runFull32 t).testBit (a' * 65 + b')
          · rfl
          · exfalso; exact hn' ((testBit_hex31Mask a' b' ha' hb').mp (runFull32_sub_hex31 t _ hbit))
        have hoff : ((a' : ℤ) - 32, (b' : ℤ) - 32) ∉ onAfter t := by
          intro hon
          have := hexNorm_le_of_mem_onAfter hon
          omega
        rw [hnd]; simp [hoff]
    set idx := a * 65 + b
    set m := runFull32 t
    have hstep_bit : (runFull32 (t + 1)).testBit idx = true ↔
        m.testBit idx = true ∨
        ((if m.testBit ((a + 1) * 65 + b) then 1 else 0) +
         (if m.testBit ((a - 1) * 65 + b) then 1 else 0) +
         (if m.testBit (a * 65 + (b + 1)) then 1 else 0) +
         (if m.testBit (a * 65 + (b - 1)) then 1 else 0) +
         (if m.testBit ((a + 1) * 65 + (b - 1)) then 1 else 0) +
         (if m.testBit ((a - 1) * 65 + (b + 1)) then 1 else 0) = 1) := by
      rw [runFull32_succ]
      simp only [stepFull32, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and,
        Bool.or_eq_true, hdom, Bool.and_true]
      have h0 : (m >>> 65).testBit idx = m.testBit ((a + 1) * 65 + b) := by
        rw [Nat.testBit_shiftRight]; congr 1; dsimp [idx]; omega
      have h1 : (m <<< 65).testBit idx = m.testBit ((a - 1) * 65 + b) := by
        rw [Nat.testBit_shiftLeft, decide_eq_true (by dsimp [idx]; omega), Bool.true_and]
        congr 1; dsimp [idx]; omega
      have h2 : (m >>> 1).testBit idx = m.testBit (a * 65 + (b + 1)) := by
        rw [Nat.testBit_shiftRight]; congr 1; dsimp [idx]; omega
      have h3 : (m <<< 1).testBit idx = m.testBit (a * 65 + (b - 1)) := by
        rw [Nat.testBit_shiftLeft, decide_eq_true (by dsimp [idx]; omega), Bool.true_and]
        congr 1; dsimp [idx]; omega
      have h4 : (m >>> 64).testBit idx = m.testBit ((a + 1) * 65 + (b - 1)) := by
        rw [Nat.testBit_shiftRight]; congr 1; dsimp [idx]; omega
      have h5 : (m <<< 64).testBit idx = m.testBit ((a - 1) * 65 + (b + 1)) := by
        rw [Nat.testBit_shiftLeft, decide_eq_true (by dsimp [idx]; omega), Bool.true_and]
        congr 1; dsimp [idx]; omega
      change m.testBit idx = true ∨ _ = true ↔ _
      rw [h0, h1, h2, h3, h4, h5, exact1_bool, decide_eq_true_iff]
    rw [hstep_bit, ih (by omega) a b ha hb hnorm,
      show onAfter (t + 1) = next (onAfter t) from rfl, mem_next_iff]
    have hcard : (neighbors ((a : ℤ) - 32, (b : ℤ) - 32) ∩ onAfter t).card =
        (if m.testBit ((a + 1) * 65 + b) then 1 else 0) +
        (if m.testBit ((a - 1) * 65 + b) then 1 else 0) +
        (if m.testBit (a * 65 + (b + 1)) then 1 else 0) +
        (if m.testBit (a * 65 + (b - 1)) then 1 else 0) +
        (if m.testBit ((a + 1) * 65 + (b - 1)) then 1 else 0) +
        (if m.testBit ((a - 1) * 65 + (b + 1)) then 1 else 0) := by
      have hn0 : ((a : ℤ) - 32 + 1, (b : ℤ) - 32) ∈ onAfter t ↔ m.testBit ((a + 1) * 65 + b) = true := by
        rw [hf (a + 1) b (by omega) (by omega)]
        exact Iff.of_eq (congrArg (· ∈ onAfter t) (Prod.ext (by omega) rfl))
      have hn1 : ((a : ℤ) - 32 - 1, (b : ℤ) - 32) ∈ onAfter t ↔ m.testBit ((a - 1) * 65 + b) = true := by
        rw [hf (a - 1) b (by omega) (by omega)]
        exact Iff.of_eq (congrArg (· ∈ onAfter t) (Prod.ext (by omega) rfl))
      have hn2 : ((a : ℤ) - 32, (b : ℤ) - 32 + 1) ∈ onAfter t ↔ m.testBit (a * 65 + (b + 1)) = true := by
        rw [hf a (b + 1) (by omega) (by omega)]
        exact Iff.of_eq (congrArg (· ∈ onAfter t) (Prod.ext rfl (by omega)))
      have hn3 : ((a : ℤ) - 32, (b : ℤ) - 32 - 1) ∈ onAfter t ↔ m.testBit (a * 65 + (b - 1)) = true := by
        rw [hf a (b - 1) (by omega) (by omega)]
        exact Iff.of_eq (congrArg (· ∈ onAfter t) (Prod.ext rfl (by omega)))
      have hn4 : ((a : ℤ) - 32 + 1, (b : ℤ) - 32 - 1) ∈ onAfter t ↔ m.testBit ((a + 1) * 65 + (b - 1)) = true := by
        rw [hf (a + 1) (b - 1) (by omega) (by omega)]
        exact Iff.of_eq (congrArg (· ∈ onAfter t) (Prod.ext (by omega) (by omega)))
      have hn5 : ((a : ℤ) - 32 - 1, (b : ℤ) - 32 + 1) ∈ onAfter t ↔ m.testBit ((a - 1) * 65 + (b + 1)) = true := by
        rw [hf (a - 1) (b + 1) (by omega) (by omega)]
        exact Iff.of_eq (congrArg (· ∈ onAfter t) (Prod.ext (by omega) (by omega)))
      rw [show neighbors ((a : ℤ) - 32, (b : ℤ) - 32) ∩ onAfter t =
          (neighbors ((a : ℤ) - 32, (b : ℤ) - 32)).filter (· ∈ onAfter t) by ext; simp [mem_inter, mem_filter]]
      unfold neighbors
      rw [Finset.card_filter, Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_singleton]
      simp only [hn0, hn1, hn2, hn3, hn4, hn5]
      ring
    rw [hcard]

lemma runFull32_frozen : runFull32 32 = runFull32 31 := by decide +kernel

lemma onAfter_succ_eq (t : ℕ) : onAfter (t + 1) = next (onAfter t) := rfl

lemma onAfter_congr {a b : ℕ} (h : a = b) {p : Site} : p ∈ onAfter a → p ∈ onAfter b :=
  fun hp => h ▸ hp

lemma interior_freeze_32 {T31 : ℕ} (hT31 : T31 = 31) :
    ∀ t ≥ T31, ∀ p : Site, hexNorm p < 32 → (p ∈ onAfter t ↔ p ∈ onAfter T31) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => intro _ _; rfl
  | succ m hm ih =>
    intro p hp
    by_cases h31 : hexNorm p = 31
    · have hon31 : p ∈ onAfter T31 := by
        generalize hk5 : (5 : ℕ) = k5
        have h2k5 : 2 ^ k5 = 32 := by rw [← hk5]; norm_num
        exact onAfter_congr (by omega : 2 ^ k5 - 1 = T31)
          (dyadic_shell_on (k := k5) (p := p) (by omega) (by omega))
      exact iff_of_true (onAfter_mono (by omega) hon31) hon31
    · have hp30 : hexNorm p ≤ 30 := by omega
      have hnb_eq : neighbors p ∩ onAfter m = neighbors p ∩ onAfter T31 := by
        ext q
        rw [mem_inter, mem_inter]
        constructor <;> rintro ⟨hnb, hon⟩ <;> refine ⟨hnb, ?_⟩
        · have hq : hexNorm q < 32 := by have := (hexNorm_sub_neighbor hnb).1; omega
          exact (ih q hq).mp hon
        · exact onAfter_mono hm hon
      rw [onAfter_succ_eq m, mem_next_iff, ih p hp, hnb_eq, ← mem_next_iff, ← onAfter_succ_eq T31]
      rcases p with ⟨x, y⟩
      set a := (x + 32).toNat
      set b := (y + 32).toNat
      have ha : (a : ℤ) - 32 = x := by simp only [hexNorm] at hp; omega
      have hb : (b : ℤ) - 32 = y := by simp only [hexNorm] at hp; omega
      have ha65 : a < 65 := by simp only [hexNorm] at hp; omega
      have hb65 : b < 65 := by simp only [hexNorm] at hp; omega
      have h1 := runFull32_spec (T31 + 1) (by omega) a b ha65 hb65 (by rwa [ha, hb])
      have h2 := runFull32_spec T31 (by omega) a b ha65 hb65 (by rwa [ha, hb])
      rw [ha, hb] at h1 h2
      rw [← h1, ← h2, hT31]
      exact Iff.of_eq (congrArg (fun n => n.testBit (a * 65 + b) = true) runFull32_frozen)

lemma a_12 : a 12 = 10 := by
  have hsg : sampleGeneration 12 = 16 := sampleGeneration_eq_of_bounds (k := 3) (by decide) (by decide)
  unfold a
  rw [hsg]
  generalize hT15 : (16 - 1 : ℕ) = T15
  have hT15_val : T15 = 15 := by omega
  have hsplit : Finset.range 12 = (Finset.range 4 ∪ Finset.Ico 4 8) ∪ Finset.Ico 8 12 := by
    ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj1 : Disjoint (Finset.range 4) (Finset.Ico 4 8) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  have hdisj2 : Disjoint (Finset.range 4 ∪ Finset.Ico 4 8) (Finset.Ico 8 12) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  rw [hsplit, Finset.filter_union,
    Finset.card_union_of_disjoint (hdisj2.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
    Finset.filter_union,
    Finset.card_union_of_disjoint (hdisj1.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have hrow4 : ∀ T7 : ℕ, T7 = 7 → ∀ x : ℕ, x < 4 → ((x : ℤ), ((3 - x : ℕ) : ℤ)) ∈ onAfter T7 := by
    intro T7 hT7 x hx
    have h3 := dyadic_shell_on_first_quad (k := 2) (x := x) (y := 3 - x) (by omega) (by omega)
    exact onAfter_mono (by omega : 2 ^ 2 - 1 ≤ T7) h3
  have hleft : ((Finset.range 4).filter (fun x => rowSite 12 x ∈ onAfter T15)).card = 4 := by
    have : (Finset.range 4).filter (fun x => rowSite 12 x ∈ onAfter T15) = Finset.range 4 := by
      apply Finset.ext; intro x
      rw [Finset.mem_filter, Finset.mem_range]
      simp only [rowSite, and_iff_left_iff_imp]
      intro hx
      have hsite : ((x : ℤ), ((12 : ℕ) : ℤ) - 1 - (x : ℤ)) = ((x : ℤ), ((2 ^ 3 : ℕ) : ℤ) + ((3 - x : ℕ) : ℤ)) :=
        Prod.ext rfl (by omega)
      generalize hT7 : (7 : ℕ) = T7
      rw [hsite, show T15 = 2 ^ 3 + T7 by omega]
      exact (cone_sealing (k := 3) (by omega) T7 (by omega) (x : ℤ) ((3 - x : ℕ) : ℤ) (by omega) (by omega)).mpr (hrow4 T7 hT7.symm x hx)
    rw [this, Finset.card_range]
  have hright : ((Finset.Ico 8 12).filter (fun x => rowSite 12 x ∈ onAfter T15)).card = 4 := by
    have : (Finset.Ico 8 12).filter (fun x => rowSite 12 x ∈ onAfter T15) = Finset.Ico 8 12 := by
      apply Finset.ext; intro x
      rw [Finset.mem_filter, Finset.mem_Ico]
      simp only [rowSite, and_iff_left_iff_imp]
      intro hx
      rw [← swap_mem_onAfter]
      dsimp only
      have hsite : (((12 : ℕ) : ℤ) - 1 - (x : ℤ), (x : ℤ)) = (((11 - x : ℕ) : ℤ), ((2 ^ 3 : ℕ) : ℤ) + ((3 - (11 - x) : ℕ) : ℤ)) :=
        Prod.ext (by omega) (by omega)
      generalize hT7 : (7 : ℕ) = T7
      rw [hsite, show T15 = 2 ^ 3 + T7 by omega]
      exact (cone_sealing (k := 3) (by omega) T7 (by omega) (((11 - x : ℕ) : ℤ)) ((3 - (11 - x) : ℕ) : ℤ) (by omega) (by omega)).mpr (hrow4 T7 hT7.symm (11 - x) (by omega))
    rw [this, Nat.card_Ico]
  have hmid : ((Finset.Ico 4 8).filter (fun x => rowSite 12 x ∈ onAfter T15)).card = midCount 8 4 := by
    have hmid_t : midCount 8 4 =
        ((Finset.Ico 4 8).filter (fun x : ℕ => ((x : ℤ), ((8 + 4 - 1 - x : ℕ) : ℤ)) ∈ onAfter T15)).card := by
      unfold midCount
      exact congrArg (fun t => ((Finset.Ico 4 8).filter (fun x : ℕ => ((x : ℤ), ((8 + 4 - 1 - x : ℕ) : ℤ)) ∈ onAfter t)).card) (by omega)
    rw [hmid_t]
    refine congrArg Finset.card (Finset.ext fun x => ?_)
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Ico]
    simp only [rowSite]
    constructor <;> rintro ⟨hx, hon⟩ <;> refine ⟨hx, ?_⟩
    · have hsite : ((x : ℤ), ((12 : ℕ) : ℤ) - 1 - (x : ℤ)) = ((x : ℤ), ((8 + 4 - 1 - x : ℕ) : ℤ)) :=
        Prod.ext rfl (by omega)
      rwa [← hsite]
    · have hsite : ((x : ℤ), ((12 : ℕ) : ℤ) - 1 - (x : ℤ)) = ((x : ℤ), ((8 + 4 - 1 - x : ℕ) : ℤ)) :=
        Prod.ext rfl (by omega)
      rwa [hsite]
  rw [hleft, hright, hmid, midCount_8_4]

lemma a_28 : a 28 = 22 := by
  have h := a_add_dyadic (k := 4) (r := 12) (by omega) (by decide) (by decide)
  rw [show 2 ^ 4 + 12 = 28 by norm_num, show 2 ^ 4 = 16 by norm_num] at h
  rw [h, a_12]
  have hm := midCount_half (k := 4) (r' := 4) (by omega) (by omega) (by decide)
  rw [show 2 ^ 4 = 16 by norm_num, show 2 ^ (4 - 1) = 8 by norm_num, show 8 + 4 = 12 by norm_num] at hm
  rw [hm, midCount_8_4]

lemma a_92 : a 92 = 68 := by
  have hsg92 : sampleGeneration 92 = 128 := sampleGeneration_eq_of_bounds (k := 6) (by decide) (by decide)
  have hsg28 : sampleGeneration 28 = 32 := sampleGeneration_eq_of_bounds (k := 4) (by decide) (by decide)
  have h28 := a_28
  unfold a at h28 ⊢
  rw [hsg92]
  rw [hsg28] at h28
  generalize hT127 : (128 - 1 : ℕ) = T127
  generalize hT31 : (32 - 1 : ℕ) = T31 at h28
  have hT127_val : T127 = 127 := by omega
  have hT31_val : T31 = 31 := by omega
  have hfreeze : ∀ T63 : ℕ, T63 = 63 → ∀ p : Site, hexNorm p < 32 → (p ∈ onAfter T63 ↔ p ∈ onAfter T31) := by
    intro T63 hT63 p hp
    exact interior_freeze_32 hT31_val T63 (by omega) p hp
  have hsplit : Finset.range 92 = (Finset.range 28 ∪ Finset.Ico 28 64) ∪ Finset.Ico 64 92 := by
    ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj1 : Disjoint (Finset.range 28) (Finset.Ico 28 64) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  have hdisj2 : Disjoint (Finset.range 28 ∪ Finset.Ico 28 64) (Finset.Ico 64 92) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  rw [hsplit, Finset.filter_union,
    Finset.card_union_of_disjoint (hdisj2.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
    Finset.filter_union,
    Finset.card_union_of_disjoint (hdisj1.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have hleft : ((Finset.range 28).filter (fun x => rowSite 92 x ∈ onAfter T127)).card =
      ((Finset.range 28).filter (fun x => rowSite 28 x ∈ onAfter T31)).card := by
    congr 1; apply Finset.ext; intro x
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range]
    simp only [rowSite]
    generalize hT63 : (63 : ℕ) = T63
    constructor <;> rintro ⟨hx, hon⟩ <;> refine ⟨hx, ?_⟩
    · have hsite : ((x : ℤ), ((92 : ℕ) : ℤ) - 1 - (x : ℤ)) = ((x : ℤ), ((2 ^ 6 : ℕ) : ℤ) + (((28 : ℕ) : ℤ) - 1 - (x : ℤ))) :=
        Prod.ext rfl (by omega)
      rw [hsite, show T127 = 2 ^ 6 + T63 by omega] at hon
      have h63 := (cone_sealing (k := 6) (by omega) T63 (by omega) (x : ℤ) (((28 : ℕ) : ℤ) - 1 - (x : ℤ)) (by omega) (by omega)).mp hon
      exact (hfreeze T63 hT63.symm ((x : ℤ), ((28 : ℕ) : ℤ) - 1 - (x : ℤ)) (by simp only [hexNorm]; omega)).mp h63
    · have hsite : ((x : ℤ), ((92 : ℕ) : ℤ) - 1 - (x : ℤ)) = ((x : ℤ), ((2 ^ 6 : ℕ) : ℤ) + (((28 : ℕ) : ℤ) - 1 - (x : ℤ))) :=
        Prod.ext rfl (by omega)
      rw [hsite, show T127 = 2 ^ 6 + T63 by omega]
      have h63 := (hfreeze T63 hT63.symm ((x : ℤ), ((28 : ℕ) : ℤ) - 1 - (x : ℤ)) (by simp only [hexNorm]; omega)).mpr hon
      exact (cone_sealing (k := 6) (by omega) T63 (by omega) (x : ℤ) (((28 : ℕ) : ℤ) - 1 - (x : ℤ)) (by omega) (by omega)).mpr h63
  have hright : ((Finset.Ico 64 92).filter (fun x => rowSite 92 x ∈ onAfter T127)).card =
      ((Finset.range 28).filter (fun x => rowSite 28 x ∈ onAfter T31)).card := by
    refine Finset.card_bij (fun x _ => 91 - x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter, Finset.mem_Ico] at hx
      rw [Finset.mem_filter, Finset.mem_range]
      simp only [rowSite] at hx ⊢
      refine ⟨by omega, ?_⟩
      rw [← swap_mem_onAfter] at hx
      dsimp only at hx
      generalize hT63 : (63 : ℕ) = T63
      have hsite : (((92 : ℕ) : ℤ) - 1 - (x : ℤ), (x : ℤ)) =
          (((91 - x : ℕ) : ℤ), ((2 ^ 6 : ℕ) : ℤ) + (((28 : ℕ) : ℤ) - 1 - ((91 - x : ℕ) : ℤ))) :=
        Prod.ext (by omega) (by omega)
      rw [hsite, show T127 = 2 ^ 6 + T63 by omega] at hx
      have h63 := (cone_sealing (k := 6) (by omega) T63 (by omega) (((91 - x : ℕ) : ℤ)) (((28 : ℕ) : ℤ) - 1 - ((91 - x : ℕ) : ℤ)) (by omega) (by omega)).mp hx.2
      exact (hfreeze T63 hT63.symm (((91 - x : ℕ) : ℤ), ((28 : ℕ) : ℤ) - 1 - ((91 - x : ℕ) : ℤ))
        (by simp only [hexNorm]; omega)).mp h63
    · intro x₁ hx₁ x₂ hx₂ h
      rw [Finset.mem_filter, Finset.mem_Ico] at hx₁ hx₂
      omega
    · intro y hy
      rw [Finset.mem_filter, Finset.mem_range] at hy
      simp only [rowSite] at hy
      refine ⟨91 - y, ?_, by omega⟩
      rw [Finset.mem_filter, Finset.mem_Ico]
      simp only [rowSite]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [← swap_mem_onAfter]
      dsimp only
      generalize hT63 : (63 : ℕ) = T63
      have hsite : (((92 : ℕ) : ℤ) - 1 - ((91 - y : ℕ) : ℤ), ((91 - y : ℕ) : ℤ)) =
          ((y : ℤ), ((2 ^ 6 : ℕ) : ℤ) + (((28 : ℕ) : ℤ) - 1 - (y : ℤ))) := Prod.ext (by omega) (by omega)
      rw [hsite, show T127 = 2 ^ 6 + T63 by omega]
      have h63 := (hfreeze T63 hT63.symm ((y : ℤ), ((28 : ℕ) : ℤ) - 1 - (y : ℤ))
        (by simp only [hexNorm]; omega)).mpr hy.2
      exact (cone_sealing (k := 6) (by omega) T63 (by omega) (y : ℤ) (((28 : ℕ) : ℤ) - 1 - (y : ℤ)) (by omega) (by omega)).mpr h63
  have hmid : ((Finset.Ico 28 64).filter (fun x => rowSite 92 x ∈ onAfter T127)).card = midCount 64 28 := by
    have hmid_t : midCount 64 28 =
        ((Finset.Ico 28 64).filter (fun x : ℕ => ((x : ℤ), ((64 + 28 - 1 - x : ℕ) : ℤ)) ∈ onAfter T127)).card := by
      unfold midCount
      exact congrArg (fun t => ((Finset.Ico 28 64).filter (fun x : ℕ => ((x : ℤ), ((64 + 28 - 1 - x : ℕ) : ℤ)) ∈ onAfter t)).card) (by omega)
    rw [hmid_t]
    refine congrArg Finset.card (Finset.ext fun x => ?_)
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Ico]
    simp only [rowSite]
    constructor <;> rintro ⟨hx, hon⟩ <;> refine ⟨hx, ?_⟩
    · have hsite : ((x : ℤ), ((92 : ℕ) : ℤ) - 1 - (x : ℤ)) = ((x : ℤ), ((64 + 28 - 1 - x : ℕ) : ℤ)) :=
        Prod.ext rfl (by omega)
      rwa [← hsite]
    · have hsite : ((x : ℤ), ((92 : ℕ) : ℤ) - 1 - (x : ℤ)) = ((x : ℤ), ((64 + 28 - 1 - x : ℕ) : ℤ)) :=
        Prod.ext rfl (by omega)
      rwa [hsite]
  rw [hleft, hright, hmid, h28, midCount_64_28]

lemma midCount_even_contact (n : ℕ) (hn : 2 ≤ n) :
    midCount (2 ^ (n + 4)) (2 ^ (n + 4) - 36) = 24 := by
  induction n, hn using Nat.le_induction with
  | base =>
    norm_num
    exact midCount_64_28
  | succ m hm ih =>
    have hpow : 2 ^ (m + 1 + 4) = 2 * 2 ^ (m + 4) := by
      rw [show m + 1 + 4 = (m + 4) + 1 by omega, pow_succ, Nat.mul_comm]
    have h64 : 64 ≤ 2 ^ (m + 4) := by
      calc 64 = 2 ^ 6 := by norm_num
        _ ≤ 2 ^ (m + 4) := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 := midCount_half (k := m + 1 + 4) (r' := 2 ^ (m + 4) - 36) (by omega) (by omega)
      (by rw [show m + 1 + 4 - 1 = m + 4 by omega]; omega)
    rw [show m + 1 + 4 - 1 = m + 4 by omega] at h1
    have heq : 2 ^ (m + 4) + (2 ^ (m + 4) - 36) = 2 ^ (m + 1 + 4) - 36 := by omega
    rw [heq] at h1
    rw [h1, ih]

theorem a_even_contact (n : ℕ) (hn : 1 ≤ n) :
    a (2 ^ (n + 5) - 36) = 23 * 2 ^ n - 24 := by
  by_cases hn1 : n = 1
  · subst hn1; norm_num; exact a_28
  · have hn2 : 2 ≤ n := by omega
    induction n, hn2 using Nat.le_induction with
    | base =>
      norm_num
      exact a_92
    | succ m hm ih =>
      have hpow : 2 ^ (m + 1 + 5) = 2 * 2 ^ (m + 5) := by
        rw [show m + 1 + 5 = (m + 5) + 1 by omega, pow_succ, Nat.mul_comm]
      have h64 : 64 ≤ 2 ^ (m + 4) := by
        calc 64 = 2 ^ 6 := by norm_num
          _ ≤ 2 ^ (m + 4) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 2 ^ (m + 5) = 2 * 2 ^ (m + 4) := by rw [pow_succ, Nat.mul_comm]
      have hrow : 2 ^ (m + 1 + 5) - 36 = 2 ^ (m + 5) + (2 ^ (m + 5) - 36) := by omega
      rw [hrow, a_add_dyadic (k := m + 5) (r := 2 ^ (m + 5) - 36) (by omega)
        (by rw [show m + 5 - 1 = m + 4 by omega]; omega) (by omega)]
      have hmid := midCount_even_contact (m + 1) (by omega)
      rw [show m + 1 + 4 = m + 5 by omega] at hmid
      rw [ih (by omega) (by omega), hmid]
      have h2m : 4 ≤ 2 ^ m := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
      rw [pow_succ]
      omega

end OMA.HexShared

namespace OMA.Hex334

open OMA.S_oeis_a334164
open scoped Classical

abbrev CellMap := ℕ → ℕ → ℕ → Prop

noncomputable def occ (p : Prop) : ℕ := if p then 1 else 0

noncomputable def deg (F : CellMap) (t i j : ℕ) : ℕ :=
  occ (F t (i+1) j) + occ (F t (i-1) j) +
  occ (F t i (j+1)) + occ (F t i (j-1)) +
  occ (F t (i+1) (j-1)) + occ (F t (i-1) (j+1))

structure Tri (M : ℕ) (F : CellMap) : Prop where
  mono : ∀ {s t i j : ℕ}, s ≤ t → F s i j → F t i j
  symm : ∀ t i j : ℕ, F t i j ↔ F t j i
  axis : ∀ t i : ℕ, t + 2 ≤ M → 1 ≤ i → i < M → (F t i 0 ↔ M ≤ t+i+1)
  diag : ∀ t i j : ℕ, t + 2 ≤ M → i+j+1 = M → (F t i j ↔ min i j ≤ t)
  init : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → i+j+1 < M → ¬ F 0 i j
  step : ∀ t i j : ℕ, t + 3 ≤ M → 1 ≤ i → 1 ≤ j → i+j+1 < M →
    (F (t+1) i j ↔ F t i j ∨ deg F t i j = 1)

def leftF (F : CellMap) (C : ℕ) : CellMap := fun t i j => F (C+t) i j
def rightF (F : CellMap) (C L : ℕ) : CellMap :=
  fun t i j => F (C+1+t) (L-2-i) (L-2-j)

structure SplitFacts : Prop where
  side : ∀ {k L : ℕ} {F : CellMap}, 1 ≤ k → 2 ≤ L → L ≤ 2^k →
    Even L → Tri (2^k + L) F →
    ∀ x y : ℕ, L ≤ x → y < L → x+y < 2^k + L →
    (((y : ℤ), ((2^k+L-1-x-y : ℕ) : ℤ)) ∈ onAfter (2^k-1)) →
    F (2^k-1) x y
  left : ∀ {k L : ℕ} {F : CellMap}, 1 ≤ k → 2 ≤ L → L ≤ 2^k →
    Even L → Tri (2^k + L) F → Tri L (leftF F (2^k))
  right : ∀ {k L : ℕ} {F : CellMap}, 1 ≤ k → 4 ≤ L → L ≤ 2^k →
    Even L → Tri (2^k + L) F → Tri (L-2) (rightF F (2^k) L)

end OMA.Hex334

namespace OMA.Hex334

structure Counts (A P : ℕ → ℕ) (U : ℕ → ℕ → ℕ) (R : ℕ → ℕ → ℕ → ℕ) : Prop where
  a1 : A 1 = 1
  a2 : ∀ k : ℕ, 2 ≤ A (2^k+1)
  aStep : ∀ k r : ℕ, 2 ≤ r → r ≤ 2^k →
    2 * A r + (U 0 (2^k-r+2) - 2) ≤ A (2^k+r)
  pPow : ∀ k : ℕ, P (2^k) = 2^k
  pStep : ∀ k r : ℕ, 1 ≤ r → r < 2^k →
    2 * P r + (R 0 (2^k) r - 1) ≤ P (2^k+r)
  uEnds : ∀ h n : ℕ, 2*h+2 ≤ n → 2 ≤ U h n
  uPow : ∀ h k : ℕ, 2*h+2 ≤ 2^k → U h (2^k) = 2^k-2*h
  u14 : 8 ≤ U 2 14
  uSmall : ∀ h k r : ℕ, 1 ≤ r → r+2*h ≤ 2^k →
    2 * P r + U (h+1) (2^k-r) ≤ U h (2^k+r)
  uLarge : ∀ h k r : ℕ, 1 ≤ r → r ≤ 2^k → 2^k < r+2*h →
    2 * (P r - (r+2*h-2^k)) ≤ U h (2^k+r)
  rAxis : ∀ h k : ℕ, R h (2^k) 0 = 2^k-2*h-1
  rEnds : ∀ h k z : ℕ, 1 ≤ z → min (2^k-2*h-z) 2 ≤ R h (2^k) z
  rHigh : ∀ h k z : ℕ, 1 ≤ z → 2^k ≤ z+2*h → z+2*h < 2^(k+1) →
    A (2^(k+1)-2*h-z) - (2^k-z) ≤ R h (2^(k+1)) z
  rLow : ∀ h k z : ℕ, 1 ≤ z → z+2*h < 2^k →
    R h (2^k) z + P (2^k-z) +
      (if z+2*h+2 ≤ 2^k then R (h+1) (2^k) (2^k-2*h-2-z) - 1 else 0)
      ≤ R h (2^(k+1)) z
  aLe : ∀ n : ℕ, A n ≤ n
  pLe : ∀ n : ℕ, P n ≤ n
  uLe : ∀ h n : ℕ, U h n ≤ n-2*h
  rLe : ∀ h B z : ℕ, R h B z ≤ B-2*h-z

structure Bounds : Prop where
  odd : ∀ {A P : ℕ → ℕ} {U : ℕ → ℕ → ℕ} {R : ℕ → ℕ → ℕ → ℕ}, Counts A P U R →
    ∀ m : ℕ, 1 < m → Odd m → (∀ j : ℕ, 1 ≤ j → m ≠ 2^j+1) → m+11 ≤ 6*A m
  even : ∀ {A P : ℕ → ℕ} {U : ℕ → ℕ → ℕ} {R : ℕ → ℕ → ℕ → ℕ}, Counts A P U R →
    ∀ m : ℕ, 28 ≤ m → Even m → 23*m+60 ≤ 32*A m

end OMA.Hex334

/-!
A triangular patch with two delayed sides. Before influence can arrive from
the second corner, the evolution agrees with the ordinary wedge. We use the
six-neighbour rule and the dyadic shell from @scipher888's A334164.R1.H1.
The comparison is the triangular analogue of @Aranduil's wedge_copy (#269144).
-/

namespace OMA.Hex334.Cut
open OMA.S_oeis_a334164 OMA.HexShared
open scoped Classical

lemma occ_zero {P : Prop} (h : ¬P) : occ P = 0 := by simp [occ, h]

lemma occ_one {P : Prop} (h : P) : occ P = 1 := by simp [occ, h]

lemma hex_degree (p : Site) (S : Finset Site) :
    (neighbors p ∩ S).card =
      occ ((p.1, p.2 - 1) ∈ S) + occ ((p.1, p.2 + 1) ∈ S) +
      occ ((p.1 + 1, p.2 - 1) ∈ S) + occ ((p.1 - 1, p.2 + 1) ∈ S) +
      occ ((p.1 - 1, p.2) ∈ S) + occ ((p.1 + 1, p.2) ∈ S) := by
  have hc : (neighbors p ∩ S).card = ∑ q ∈ neighbors p, occ (q ∈ S) := by
    calc
      _ = ∑ q ∈ neighbors p, if q ∈ S then (1 : ℕ) else 0 := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.sum_const, smul_eq_mul, mul_one]
      _ = _ := by
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases h : q ∈ S <;> simp [occ, h]
  rw [hc]
  simp (disch := simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] <;> omega)
    only [neighbors, Finset.sum_insert, Finset.sum_singleton]
  ac_rfl

/-- Coordinates in the single-seed model, with its seed at the right corner. -/
def loc (M x y : ℕ) : Site := (y, (M : ℤ) - 1 - x - y)

lemma loc_nat {M x y : ℕ} (h : x + y < M) :
    loc M x y = ((y : ℤ), ((M-1-x-y : ℕ) : ℤ)) :=
  Prod.ext rfl (by simp only [loc]; omega)

lemma loc_bound {M x y t : ℕ} (h : loc M x y ∈ onAfter t) :
    M ≤ x + t + 1 := by
  have h0 := hexNorm_le_of_mem_onAfter h
  simp only [loc, hexNorm] at h0
  omega

lemma loc_degree {M x y t : ℕ} {F : CellMap}
    (hx : 0 < x) (hy : 0 < y) (hxy : x + y + 1 < M) (ht : y + t + 2 < M)
    (ih : ∀ u v : ℕ, 0 < u + v → u + v < M → v + t + 1 < M →
      (F t u v ↔ loc M u v ∈ onAfter t)) :
    deg F t x y = (neighbors (loc M x y) ∩ onAfter t).card := by
  rw [hex_degree]
  unfold deg
  rw [ih (x+1) y (by omega) (by omega) (by omega),
      ih (x-1) y (by omega) (by omega) (by omega),
      ih x (y+1) (by omega) (by omega) (by omega),
      ih x (y-1) (by omega) (by omega) (by omega),
      ih (x+1) (y-1) (by omega) (by omega) (by omega),
      ih (x-1) (y+1) (by omega) (by omega) (by omega)]
  have a : loc M (x+1) y = ((loc M x y).1, (loc M x y).2 - 1) := by
    refine Prod.ext rfl ?_
    simp only [loc]; omega
  have b : loc M (x-1) y = ((loc M x y).1, (loc M x y).2 + 1) := by
    refine Prod.ext rfl ?_
    simp only [loc]; omega
  have c : loc M x (y+1) = ((loc M x y).1 + 1, (loc M x y).2 - 1) := by
    simp only [loc, Prod.mk.injEq]; omega
  have d : loc M x (y-1) = ((loc M x y).1 - 1, (loc M x y).2 + 1) := by
    simp only [loc, Prod.mk.injEq]; omega
  have e : loc M (x+1) (y-1) = ((loc M x y).1 - 1, (loc M x y).2) := by
    simp only [loc, Prod.mk.injEq]; omega
  have f : loc M (x-1) (y+1) = ((loc M x y).1 + 1, (loc M x y).2) := by
    simp only [loc, Prod.mk.injEq]; omega
  rw [a, b, c, d, e, f]

/-- The past light cone of this cell never sees the opposite seed. -/
lemma side_copy {M : ℕ} {F : CellMap} (hf : Tri M F) :
    ∀ t x y : ℕ, 0 < x + y → x + y < M → y + t + 1 < M →
      (F t x y ↔ loc M x y ∈ onAfter t) := by
  have edge (t x y : ℕ) (hp : 0 < x + y) (hu : x + y < M)
      (hw : y + t + 1 < M) (he : x = 0 ∨ y = 0 ∨ x + y + 1 = M) :
      F t x y ↔ loc M x y ∈ onAfter t := by
    rcases he with he | he | he
    · subst x
      rw [hf.symm, hf.axis t y (by omega) (by omega) (by omega)]
      exact iff_of_false (by omega) fun h => by have := loc_bound h; omega
    · subst y
      rw [hf.axis t x (by omega) (by omega) (by omega), loc_nat hu]
      simp only [Nat.cast_zero, Nat.sub_zero, axis_y_mem_onAfter]
      omega
    · rw [hf.diag t x y (by omega) he, loc_nat hu,
          show M-1-x-y = 0 by omega, Nat.cast_zero, axis_x_mem_onAfter]
      omega
  intro t
  induction t with
  | zero =>
    intro x y hp hu hw
    by_cases he : x = 0 ∨ y = 0 ∨ x + y + 1 = M
    · exact edge 0 x y hp hu hw he
    exact iff_of_false (hf.init x y (by omega) (by omega) (by omega))
      fun h => by have := loc_bound h; omega
  | succ t ih =>
    intro x y hp hu hw
    by_cases he : x = 0 ∨ y = 0 ∨ x + y + 1 = M
    · exact edge _ x y hp hu hw he
    rw [hf.step t x y (by omega) (by omega) (by omega) (by omega),
        ih x y hp hu (by omega),
        loc_degree (x := x) (y := y) (by omega) (by omega) (by omega) (by omega) ih,
        onAfter, mem_next_iff]

lemma side {k L : ℕ} {F : CellMap}
    (_hk : 1 ≤ k) (_hl : 2 ≤ L) (_hu : L ≤ 2^k) (_he : Even L)
    (hf : Tri (2^k + L) F) (x y : ℕ) (hx : L ≤ x) (hy : y < L)
    (h : x+y < 2^k+L)
    (hp : ((y : ℤ), ((2^k+L-1-x-y : ℕ) : ℤ)) ∈ onAfter (2^k-1)) :
    F (2^k-1) x y := by
  have hC : 1 ≤ (2:ℕ)^k := Nat.one_le_two_pow
  rw [side_copy hf _ _ _ (by omega) h (by omega), loc_nat h]
  exact hp

lemma wall {k L : ℕ} {F : CellMap}
    (hk : 1 ≤ k) (hl : 2 ≤ L) (hu : L ≤ 2^k) (he : Even L)
    (hf : Tri (2^k + L) F) (y : ℕ) (hy : y < L) :
    F (2^k-1) L y := by
  refine side hk hl hu he hf _ _ le_rfl hy (by omega) ?_
  exact dyadic_shell_on_first_quad hk (by omega)

lemma blank {C L : ℕ} {F : CellMap} (hf : Tri (C+L) F) (hC : 1 ≤ C)
    (x y : ℕ) (hx : x < L) (hy : y < L) (hp : 0 < x + y) (hl : L ≤ C) :
    ¬ F (C-1) x y := by
  rw [side_copy hf _ _ _ hp (by omega) (by omega)]
  intro h
  have := loc_bound h
  omega

end OMA.Hex334.Cut

/-!
The two dyadic walls block every site just inside them, except on the axes.
Before a cell can turn on in the remaining square, the signal must cross
the distance to the nearer axis and traverse enough of that axis.
-/
namespace OMA.Hex334.Cut

variable {C L : ℕ} {F : CellMap}

structure Frame (C L : ℕ) (F : CellMap) : Prop where
  tri : Tri (C+L) F
  low : 2 ≤ L
  high : L ≤ C
  even : Even L
  fence : ∀ y, y < L → F (C-1) L y

lemma frame {k : ℕ} (hk : 1 ≤ k) (hl : 2 ≤ L) (hu : L ≤ 2^k)
    (he : Even L) (hf : Tri (2^k+L) F) : Frame (2^k) L F :=
  ⟨hf, hl, hu, he, wall hk hl hu he hf⟩

/-- An on-site inside the triangle has a predecessor at lattice distance at most one. -/
lemma earlier {M t x y : ℕ} (hf : Tri M F)
    (ht : t + 3 ≤ M) (hx : 1 ≤ x) (hy : 1 ≤ y) (hxy : x+y+1 < M)
    (h : F (t+1) x y) :
    ∃ i j, i ≤ x+1 ∧ x ≤ i+1 ∧ j ≤ y+1 ∧ y ≤ j+1 ∧ x+y ≤ i+j+1 ∧ F t i j := by
  have hit (i j : ℕ) (hij : F t i j)
      (hg : i ≤ x+1 ∧ x ≤ i+1 ∧ j ≤ y+1 ∧ y ≤ j+1 ∧ x+y ≤ i+j+1) :
      ∃ i j, i ≤ x+1 ∧ x ≤ i+1 ∧ j ≤ y+1 ∧ y ≤ j+1 ∧ x+y ≤ i+j+1 ∧ F t i j :=
    ⟨i, j, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2, hij⟩
  rcases (hf.step t x y ht hx hy hxy).mp h with hh | hd
  · exact hit _ _ hh (by omega)
  by_cases a : F t (x+1) y
  · exact hit _ _ a (by omega)
  by_cases b : F t (x-1) y
  · exact hit _ _ b (by omega)
  by_cases c : F t x (y+1)
  · exact hit _ _ c (by omega)
  by_cases d : F t x (y-1)
  · exact hit _ _ d (by omega)
  by_cases e : F t (x+1) (y-1)
  · exact hit _ _ e (by omega)
  by_cases f : F t (x-1) (y+1)
  · exact hit _ _ f (by omega)
  simp [deg, occ, a, b, c, d, e, f] at hd

namespace Frame

lemma closed (b : Frame C L F) (y : ℕ) (hy : 1 ≤ y) (hy' : y < L) :
    ∀ t : ℕ, t+2 ≤ C+L → ¬ F t (L-1) y := by
  have hl := b.low
  have hc := b.high
  have early (t : ℕ) (ht : t ≤ C-1) : ¬ F t (L-1) y :=
    fun h => blank b.tri (by omega) _ _ (by omega) hy' (by omega) hc (b.tri.mono ht h)
  intro t
  induction t with
  | zero => intro _; exact early 0 (by omega)
  | succ t ih =>
    intro ht
    by_cases h : t+1 ≤ C-1
    · exact early _ h
    have hu : F t L y := b.tri.mono (by omega) (b.fence y hy')
    have hv : F t L (y-1) := b.tri.mono (by omega) (b.fence (y-1) (by omega))
    have hn : deg F t (L-1) y ≠ 1 := by
      unfold deg
      rw [Nat.sub_add_cancel (by omega : 1 ≤ L), occ_one hu, occ_one hv]
      omega
    rw [b.tri.step t (L-1) y (by omega) (by omega) hy (by omega), or_iff_left hn]
    exact ih (by omega)

/-- Both travel distances give necessary conditions, including at the first free time. -/
lemma delay (b : Frame C L F) :
    ∀ s : ℕ, s+2 ≤ L → ∀ x y : ℕ, x < L → y < L → 0 < x+y →
      F (C+s) x y → min x y ≤ s ∧ L ≤ s + max x y + 1 := by
  have hl := b.low
  have hc := b.high
  have interior (s x y : ℕ) (hs : s+2 ≤ L) (hx : x < L) (hy : y < L)
      (hp : 0 < x) (hq : 0 < y) (h : F (C+s) x y) : x+1 < L ∧ y+1 < L := by
    have ha : x ≠ L-1 := by
      intro he
      rw [he] at h
      exact b.closed y hq hy _ (by omega) h
    have hb : y ≠ L-1 := by
      intro he
      rw [he, b.tri.symm] at h
      exact b.closed x hp hx _ (by omega) h
    omega
  intro s
  induction s with
  | zero =>
    intro hs x y hx hy hp h
    by_cases hz : x = 0 ∨ y = 0
    · rcases hz with rfl | rfl
      · rw [b.tri.symm, b.tri.axis _ _ (by omega) (by omega) (by omega)] at h
        omega
      · rw [b.tri.axis _ _ (by omega) (by omega) (by omega)] at h
        omega
    have hi := interior 0 x y hs hx hy (by omega) (by omega) h
    rw [show C+0 = C-1+1 by omega] at h
    obtain ⟨i,j,hi1,_,hj1,_,hp',hon⟩ :=
      earlier b.tri (t := C-1) (by omega) (by omega) (by omega) (by omega) h
    exact (blank b.tri (by omega) i j (by omega) (by omega) (by omega) hc hon).elim
  | succ s ih =>
    intro hs x y hx hy hp h
    by_cases hz : x = 0 ∨ y = 0
    · rcases hz with rfl | rfl
      · rw [b.tri.symm, b.tri.axis _ _ (by omega) (by omega) (by omega)] at h
        omega
      · rw [b.tri.axis _ _ (by omega) (by omega) (by omega)] at h
        omega
    have hi := interior _ x y hs hx hy (by omega) (by omega) h
    obtain ⟨i,j,hi1,hi2,hj1,hj2,hp',hon⟩ :=
      earlier b.tri (t := C+s) (by omega) (by omega) (by omega) (by omega) h
    have hh := ih (by omega) i j (by omega) (by omega) (by omega) hon
    omega

end Frame
end OMA.Hex334.Cut

/-!
The two smaller triangles have a common diagonal. On it exactly one
neighbour precedes a site at its first possible time. The same observation,
using the sealed side, determines the next outward parallel line.
-/
namespace OMA.Hex334.Cut.Frame

variable {C L : ℕ} {F : CellMap}

lemma early (b : Frame C L F) (s x y : ℕ) (hs : s+2 ≤ L) (hx : x < L)
    (hy : y < L) (hp : 0 < x+y)
    (he : s < min x y ∨ s + max x y + 1 < L) :
    ¬ F (C+s) x y := by
  intro h
  have := b.delay s hs x y hx hy hp h
  omega

lemma diag_on (b : Frame C L F) (x y : ℕ) (hxy : x+y+1 = L) (hy : y < x) :
    F (C+y) x y := by
  have hl := b.low
  have hc := b.high
  induction y generalizing x with
  | zero => exact (b.tri.axis _ _ (by omega) (by omega) (by omega)).mpr (by omega)
  | succ y ih =>
    have hp : F (C+y) (x+1) y := ih (x+1) (by omega) (by omega)
    have h (i j : ℕ) (hi : i < L) (hj : j < L) (hs : 0 < i+j)
        (he : y < min i j ∨ y + max i j + 1 < L) : occ (F (C+y) i j) = 0 :=
      occ_zero (b.early y i j (by omega) hi hj hs he)
    refine (b.tri.step (C+y) x (y+1) (by omega) (by omega) (by omega) (by omega)).mpr (.inr ?_)
    unfold deg
    rw [Nat.add_sub_cancel,
      h (x+1) (y+1) (by omega) (by omega) (by omega) (by omega),
      h (x-1) (y+1) (by omega) (by omega) (by omega) (by omega),
      h x (y+1+1) (by omega) (by omega) (by omega) (by omega),
      h x y (by omega) (by omega) (by omega) (by omega),
      occ_one hp,
      h (x-1) (y+1+1) (by omega) (by omega) (by omega) (by omega)]

lemma diag_iff (b : Frame C L F) (s x y : ℕ) (hs : s+2 ≤ L) (hxy : x+y+1 = L) :
    F (C+s) x y ↔ min x y ≤ s := by
  have hl := b.low
  constructor
  · exact fun h => (b.delay s hs x y (by omega) (by omega) (by omega) h).1
  · intro h
    obtain ⟨m,hm⟩ := b.even
    rcases lt_or_ge y x with hy | hy
    · exact b.tri.mono (by omega) (b.diag_on x y hxy hy)
    · rw [b.tri.symm]
      exact b.tri.mono (by omega) (b.diag_on y x (by omega) (by omega))

lemma rim_on (b : Frame C L F) (y : ℕ) (hlo : 1 ≤ y) (hhi : y+2 < L) :
    F (C+y) (L-2) y := by
  have hc := b.high
  induction y with
  | zero => omega
  | succ y ih =>
    by_cases hz : y = 0
    · subst y
      exact b.diag_on _ _ (by omega) (by omega)
    have hp := ih (by omega) (by omega)
    have hw (j : ℕ) (hj : 1 ≤ j) (hj' : j < L) :
        occ (F (C+y) (L-1) j) = 0 :=
      occ_zero (b.closed j hj hj' (C+y) (by omega))
    have h (i j : ℕ) (hi : i < L) (hj : j < L) (he : y < min i j) :
        occ (F (C+y) i j) = 0 :=
      occ_zero (b.early y i j (by omega) hi hj (by omega) (.inl he))
    refine (b.tri.step (C+y) (L-2) (y+1) (by omega) (by omega) (by omega) (by omega)).mpr (.inr ?_)
    unfold deg
    rw [Nat.add_sub_cancel, show L-2+1 = L-1 by omega,
      hw (y+1) (by omega) (by omega),
      h (L-2-1) (y+1) (by omega) (by omega) (by omega),
      h (L-2) (y+1+1) (by omega) (by omega) (by omega),
      occ_one hp, hw y (by omega) (by omega),
      h (L-2-1) (y+1+1) (by omega) (by omega) (by omega)]

lemma rim_iff (b : Frame C L F) (s y : ℕ) (hs : s+2 ≤ L)
    (hlo : 1 ≤ y) (hhi : y+2 < L) :
    F (C+s) (L-2) y ↔ y ≤ s := by
  constructor
  · intro h
    have := (b.delay s hs (L-2) y (by omega) (by omega) (by omega) h).1
    omega
  · intro h
    exact b.tri.mono (by omega) (b.rim_on y hlo hhi)

end OMA.Hex334.Cut.Frame

/-!
Split the unblocked part of the central square along its diagonal. Its
lower triangle inherits the old orientation. Rotating the upper one by a
half-turn reverses every neighbour pair and delays its local clock by one.
-/
namespace OMA.Hex334
namespace Cut.Frame

variable {C L : ℕ} {F : CellMap}

theorem lower (b : Frame C L F) : Tri L (leftF F C) where
  mono := by
    intro s t i j h h0
    exact b.tri.mono (Nat.add_le_add_left h C) h0
  symm := fun t i j => b.tri.symm (C+t) i j
  axis := by
    intro t i ht hi hi'
    unfold leftF
    rw [b.tri.axis _ _ (by omega) hi (by omega)]
    omega
  diag := by
    intro t i j ht hij
    exact b.diag_iff t i j ht hij
  init := by
    intro i j hi hj hij
    exact b.early 0 i j (by omega) (by omega) (by omega) (by omega) (by omega)
  step := by
    intro t i j ht hi hj hij
    exact b.tri.step (C+t) i j (by omega) hi hj (by omega)

lemma reflected_degree (t i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hij : i+j+1 < L-2) :
    deg (rightF F C L) t i j = deg F (C+1+t) (L-2-i) (L-2-j) := by
  unfold deg rightF
  rw [show L-2-(i+1) = L-2-i-1 by omega,
      show L-2-(i-1) = L-2-i+1 by omega,
      show L-2-(j+1) = L-2-j-1 by omega,
      show L-2-(j-1) = L-2-j+1 by omega]
  ac_rfl

theorem upper (b : Frame C L F) : Tri (L-2) (rightF F C L) where
  mono := by
    intro s t i j h h0
    exact b.tri.mono (Nat.add_le_add_left h (C+1)) h0
  symm := fun t i j => b.tri.symm (C+1+t) (L-2-i) (L-2-j)
  axis := by
    intro t i ht hi hi'
    unfold rightF
    rw [Nat.sub_zero, b.tri.symm, show C+1+t = C+(t+1) by omega,
        b.rim_iff _ _ (by omega) (by omega) (by omega)]
    omega
  diag := by
    intro t i j ht hij
    unfold rightF
    rw [show C+1+t = C+(t+1) by omega,
        b.diag_iff _ _ _ (by omega) (by omega)]
    omega
  init := by
    intro i j hi hj hij
    exact b.early 1 (L-2-i) (L-2-j) (by omega) (by omega) (by omega) (by omega) (by omega)
  step := by
    intro t i j ht hi hj hij
    have hc := b.high
    rw [reflected_degree t i j hi hj hij]
    exact b.tri.step (C+1+t) (L-2-i) (L-2-j) (by omega) (by omega) (by omega) (by omega)

end Cut.Frame

theorem caFacts : SplitFacts where
  side := Cut.side
  left := fun hk hl hu he hf => (Cut.frame hk hl hu he hf).lower
  right := fun hk hl hu he hf => (Cut.frame hk (by omega) hu he hf).upper

end OMA.Hex334

namespace OMA.Hex334.Geom
open Finset OMA.S_oeis_a334164 OMA.HexShared
open scoped Classical
noncomputable section

/-- Count the occupied positions of an interval starting at zero. -/
def line (N : ℕ) (f : ℕ → Prop) : ℕ :=
  ∑ i ∈ range N, occ (f i)

lemma occ_iff {p q : Prop} (h : p ↔ q) : occ p = occ q := by
  rw [propext h]

lemma occ_mono {p q : Prop} (h : p → q) : occ p ≤ occ q := by
  by_cases hp : p
  · simp [occ, hp, h hp]
  · simp [occ, hp]

lemma occ_bound (p : Prop) : occ p ≤ 1 := by
  unfold occ
  split <;> omega

lemma line_le (n : ℕ) (f : ℕ → Prop) : line n f ≤ n := by
  calc
    line n f ≤ ∑ _i ∈ range n, (1:ℕ) :=
      sum_le_sum fun i _ => occ_bound _
    _ = n := by simp

lemma line_mono {n : ℕ} {f g : ℕ → Prop} (h : ∀ i < n, f i → g i) :
    line n f ≤ line n g :=
  sum_le_sum fun i hi => occ_mono (h i (mem_range.mp hi))

lemma line_congr {n : ℕ} {f g : ℕ → Prop} (h : ∀ i < n, f i ↔ g i) :
    line n f = line n g :=
  le_antisymm (line_mono fun i hi => (h i hi).mp) (line_mono fun i hi => (h i hi).mpr)

lemma line_full {n : ℕ} {f : ℕ → Prop} (h : ∀ i < n, f i) : line n f = n := by
  have hh : line n f = line n (fun _ => True) :=
    line_congr fun i hi => iff_true_intro (h i hi)
  rw [hh]
  simp [line, occ]

lemma line_add (m n : ℕ) (f : ℕ → Prop) :
    line (m+n) f = line m f + line n (fun i => f (m+i)) :=
  sum_range_add _ _ _

lemma line_succ (n : ℕ) (f : ℕ → Prop) :
    line (n+1) f = line n f + occ (f n) :=
  sum_range_succ _ _

lemma line_tail (n : ℕ) (f : ℕ → Prop) :
    line (n+1) f = line n (fun i => f (i+1)) + occ (f 0) :=
  sum_range_succ' _ _

lemma line_rev (n : ℕ) (f : ℕ → Prop) :
    line n (fun i => f (n-1-i)) = line n f :=
  sum_range_reflect (fun i => occ (f i)) _

lemma line_prefix {m n : ℕ} (hm : m ≤ n) (f : ℕ → Prop) :
    line m f ≤ line n f := by
  conv_rhs => rw [← Nat.add_sub_of_le hm, line_add]
  omega

lemma line_cut {m n : ℕ} (hm : m ≤ n) (f : ℕ → Prop) :
    line n f - (n-m) ≤ line m f := by
  have h := line_add m (n-m) f
  rw [Nat.add_sub_of_le hm] at h
  have hb := line_le (n-m) (fun i => f (m+i))
  omega

lemma line_trim {n : ℕ} (h : 2 ≤ n) (f : ℕ → Prop) :
    line n f - 2 ≤ line (n-2) (fun i => f (i+1)) := by
  have h₁ := line_tail (n-1) f
  rw [show n-1+1 = n by omega] at h₁
  have h₂ := line_succ (n-2) (fun i => f (i+1))
  rw [show n-2+1 = n-1 by omega] at h₂
  have h₃ := occ_bound (f 0)
  have h₄ := occ_bound (f (n-1))
  omega

lemma line_two {n : ℕ} {f : ℕ → Prop} (hn : 2 ≤ n) (h₁ : f 0) (h₂ : f (n-1)) :
    2 ≤ line n f := by
  have h := line_succ (n-1) f
  rw [show n-1+1=n by omega] at h
  have h' := line_tail (n-2) f
  rw [show n-2+1=n-1 by omega] at h'
  have : occ (f 0) = 1 := if_pos h₁
  have : occ (f (n-1)) = 1 := if_pos h₂
  omega

lemma line_three {u v w n : ℕ} (h : u+v+w=n) (f : ℕ → Prop) :
    line n f = line u f + line v (fun i => f (u+i)) +
      line w (fun i => f (u+v+i)) := by
  rw [← h, line_add, line_add u v]

lemma line_symmetric {u v n : ℕ} (h : u+v+u=n) (f : ℕ → Prop)
    (hs : ∀ i < n, f (n-1-i) ↔ f i) :
    line n f = 2 * line u f + line v (fun i => f (u+i)) := by
  have hlast : line u (fun i => f (u+v+i)) = line u f := by
    conv_rhs => rw [← line_rev]
    apply line_congr
    intro i hi
    have hh := hs (u-1-i) (by omega)
    rw [show n-1-(u-1-i)=u+v+i by omega] at hh
    exact hh
  rw [line_three h, hlast]
  omega

lemma line_omit_first {n : ℕ} (h : 1 ≤ n) (f : ℕ → Prop) :
    line n f - 1 ≤ line (n-1) (fun i => f (i+1)) := by
  have h₁ := line_tail (n-1) f
  rw [show n-1+1=n by omega] at h₁
  have := occ_bound (f 0)
  omega

def Std (B x y : ℕ) : Prop := ((x : ℤ), (y : ℤ)) ∈ onAfter (B-1)

lemma std_symm (B x y : ℕ) : Std B x y ↔ Std B y x :=
  swap_mem_onAfter (B-1) ((y : ℤ),(x : ℤ))

lemma std_mono {B D x y : ℕ} (h : B ≤ D) : Std B x y → Std D x y :=
  fun hp => onAfter_mono (show B-1 ≤ D-1 by omega) hp

lemma std_axis (B x : ℕ) (hx : x < B) : Std B x 0 :=
  (axis_x_mem_onAfter _ _).mpr (by omega)

lemma std_shift {k x y : ℕ} (hk : 1 ≤ k) :
    Std (2^(k+1)) x (2^k+y) ↔ Std (2^k) x y := by
  have hb : 1 ≤ 2^k := Nat.one_le_two_pow
  have h := cone_sealing hk (2^k-1) (by omega) (x : ℤ) (y : ℤ) (by omega) (by omega)
  unfold Std
  rw [show 2^(k+1)-1=2^k+(2^k-1) by rw [pow_succ]; omega, Nat.cast_add]
  exact h

lemma std_shift_x {k x y : ℕ} (hk : 1 ≤ k) :
    Std (2^(k+1)) (2^k+x) y ↔ Std (2^k) x y := by
  rw [std_symm, std_shift hk, std_symm (2^k)]

def Row (B n i : ℕ) : Prop := Std B i (n-1-i)

lemma row_symm {n i : ℕ} (B : ℕ) (hi : i < n) : Row B n (n-1-i) ↔ Row B n i := by
  unfold Row
  rw [show n-1-(n-1-i)=i by omega, std_symm]

lemma a_as_line (n : ℕ) : a n = line n (Row (sampleGeneration n) n) := by
  unfold a
  rw [card_filter]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have hrow : rowSite n i = ((i:ℤ), ((n-1-i:ℕ):ℤ)) := by
    simp [rowSite]
    omega
  rw [hrow]
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

lemma a_le_row {k n : ℕ} (hn : n ≤ 2^k) : a n ≤ line n (Row (2^k) n) := by
  rw [a_as_line]
  apply line_mono
  intro i hi
  exact std_mono (Nat.pow_le_pow_right (by decide) ((Nat.clog_le_iff_le_pow (by decide)).mpr hn))

lemma a_le (n : ℕ) : a n ≤ n := by
  rw [a_as_line]
  exact line_le _ _

def P (n : ℕ) : ℕ := line n (Std (sampleGeneration n) (sampleGeneration n - n))

lemma p_le (n : ℕ) : P n ≤ n := line_le _ _

lemma p_pow (k : ℕ) : P (2^k) = 2^k := by
  have hs : sampleGeneration (2^k) = 2^k := by
    apply le_antisymm
    · exact Nat.pow_le_pow_right (by decide) ((Nat.clog_le_iff_le_pow (by decide)).mpr le_rfl)
    · exact Nat.le_pow_clog (by decide) _
  unfold P
  rw [hs, Nat.sub_self]
  apply line_full
  intro i hi
  exact (std_symm _ _ _).mpr (std_axis _ _ hi)

lemma p_le_line {k n : ℕ} (hn : n ≤ 2^k) : P n ≤ line n (Std (2^k) (2^k-n)) := by
  by_cases hn0 : n=0
  · subst n
    simp [P,line]
  have hsmall : Nat.clog 2 n ≤ k := (Nat.clog_le_iff_le_pow (by decide)).mpr hn
  induction k, hsmall using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have hnk : n ≤ 2^k := (Nat.clog_le_iff_le_pow (by decide)).mp hk
    apply le_trans (ih hnk)
    apply line_mono
    intro i hi h
    by_cases hk0 : k=0
    · subst k
      norm_num at hnk ⊢
      rw [show n = 1 by omega, show i = 0 by omega]
      exact std_axis 2 1 (by norm_num)
    rw [show 2^(k+1)-n=2^k+(2^k-n) by rw [pow_succ]; omega]
    exact (std_shift_x (by omega)).mpr h

end
end OMA.Hex334.Geom

/-!
An exact seven-frame certificate for the exceptional row of length ten.
The bit at position 144*t + 12*i + j records site (i,j) at local time t.
Only cells in the triangular domain are used. The kernel checks the two
prescribed boundary clocks, the empty interior at time zero, and the full
six-neighbour recurrence thereafter.
-/

namespace OMA.Hex334.Geom
namespace SmallTriangle

def lit (t i j : ℕ) : Bool :=
  Nat.testBit
    0x100300500f01103f0550e0140360540fe000100300500f0110330400c0100300540fc000100300500f011000000080100300500f8000100300500f000000000000100300500f00001003005000000000000000000200400e00001003000000000000000000000000400c00001000000000000000000000000000000800
    (144*t + 12*i + j)

def degree (t i j : ℕ) : ℕ :=
  (lit t (i+1) j).toNat + (lit t (i-1) j).toNat +
  (lit t i (j+1)).toNat + (lit t i (j-1)).toNat +
  (lit t (i+1) (j-1)).toNat + (lit t (i-1) (j+1)).toNat

def valid (t i j : ℕ) : Bool :=
  decide (0 < i+j → i+j < 12 →
    (i+j+1 = 12 → (lit t i j = true ↔ min i j ≤ t)) ∧
    (i = 0 ∨ j = 0 → (lit t i j = true ↔ 12 ≤ t+i+j+1)) ∧
    (i+j+1 < 12 → 1 ≤ i → 1 ≤ j →
      (lit t i j = true ↔ 0 < t ∧ (lit (t-1) i j = true ∨ degree (t-1) i j = 1))))

lemma tableValid :
    ((List.range 7).all fun t => (List.range 12).all fun i =>
      (List.range 12).all fun j => valid t i j) = true := by
  decide +kernel

lemma checked : ∀ t < 7, ∀ i < 12, ∀ j < 12, 0 < i+j → i+j < 12 →
    (i+j+1 = 12 → (lit t i j = true ↔ min i j ≤ t)) ∧
    (i = 0 ∨ j = 0 → (lit t i j = true ↔ 12 ≤ t+i+j+1)) ∧
    (i+j+1 < 12 → 1 ≤ i → 1 ≤ j →
      (lit t i j = true ↔ 0 < t ∧ (lit (t-1) i j = true ∨ degree (t-1) i j = 1))) := by
  have h := tableValid
  simp only [List.all_eq_true, List.mem_range, valid, decide_eq_true_eq] at h
  exact h

lemma check_count : (∑ i ∈ Finset.range 10, (lit 6 i (9-i)).toNat) = 8 := by
  decide +kernel

lemma bool_occ {p : Prop} {b : Bool} (h : p ↔ b = true) : occ p = b.toNat := by
  cases b <;> simp [occ, h]

lemma agree {F : CellMap} (hf : Tri 12 F) :
    ∀ t : ℕ, t < 7 → ∀ i j : ℕ, 0 < i+j → i+j < 12 → (F t i j ↔ lit t i j = true) := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht i j hp hu
    obtain ⟨diag, axis, inner⟩ := checked t ht i (by omega) j (by omega) hp hu
    by_cases hd : i+j+1 = 12
    · rw [diag hd]
      exact hf.diag t i j (by omega) hd
    by_cases ha : i = 0 ∨ j = 0
    · rw [axis ha]
      rcases ha with rfl | rfl
      · rw [hf.symm, hf.axis _ _ (by omega) (by omega) (by omega)]
        omega
      · rw [hf.axis _ _ (by omega) (by omega) (by omega)]
    rw [inner (by omega) (by omega) (by omega)]
    cases t with
    | zero =>
      exact iff_of_false (hf.init i j (by omega) (by omega) (by omega)) (by simp)
    | succ t =>
      have prev := ih t (by omega) (by omega)
      have hb (x y : ℕ) (hl : 0 < x+y) (hr : x+y < 12) :
          occ (F t x y) = (lit t x y).toNat := bool_occ (prev x y hl hr)
      have hm : deg F t i j = degree t i j := by
        unfold deg degree
        rw [hb (i+1) j (by omega) (by omega), hb (i-1) j (by omega) (by omega),
            hb i (j+1) (by omega) (by omega), hb i (j-1) (by omega) (by omega),
            hb (i+1) (j-1) (by omega) (by omega), hb (i-1) (j+1) (by omega) (by omega)]
      rw [hf.step t i j (by omega) (by omega) (by omega) (by omega), hm,
          prev i j hp hu, Nat.succ_sub_one, and_iff_right (Nat.succ_pos t)]

end SmallTriangle

open SmallTriangle in
theorem tri12 {F : CellMap} (t : Tri 12 F) :
    8 ≤ line 10 (fun i => F 10 i (9-i)) := by
  rw [← check_count]
  unfold line
  refine Finset.sum_le_sum fun i hi => ?_
  have h := Finset.mem_range.mp hi
  rw [← bool_occ (agree t 6 (by decide) i (9-i) (by omega) (by omega))]
  exact occ_mono (t.mono (by decide))

end OMA.Hex334.Geom

namespace OMA.Hex334.Geom
open Finset OMA.S_oeis_a334164 OMA.HexShared
open scoped Classical
noncomputable section

/-- Reading the middle triangle towards the common vertex of the two rays. -/
def original (B : ℕ) : CellMap :=
  fun t i j => ((B : ℤ) - i, (B : ℤ) - j) ∈ onAfter (B+1+t)

lemma original_nat {B t i j : ℕ} (hi : i ≤ B) (hj : j ≤ B) :
    original B t i j ↔ (((B-i : ℕ) : ℤ), ((B-j : ℕ) : ℤ)) ∈ onAfter (B+1+t) := by
  unfold original
  rw [Nat.cast_sub hi, Nat.cast_sub hj]

lemma ite_occ {p : Prop} (d : Decidable p) : @ite ℕ p d 1 0 = occ p := by
  unfold occ
  rw [Subsingleton.elim d (Classical.propDecidable p)]

lemma neighbor_count (x y : ℤ) (S : Finset Site) :
    (neighbors (x,y) ∩ S).card =
      occ ((x+1,y) ∈ S) + occ ((x-1,y) ∈ S) +
      occ ((x,y+1) ∈ S) + occ ((x,y-1) ∈ S) +
      occ ((x+1,y-1) ∈ S) + occ ((x-1,y+1) ∈ S) := by
  rw [← filter_mem_eq_inter, card_filter]
  unfold neighbors
  repeat rw [sum_insert (by simp only [mem_insert, mem_singleton, Prod.mk.injEq]; omega)]
  rw [sum_singleton]
  simp only [Nat.add_assoc]
  repeat' first | apply congrArg₂ Nat.add | apply ite_occ

lemma original_deg {B t i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    (neighbors ((B : ℤ) - i, (B : ℤ) - j) ∩ onAfter (B+1+t)).card =
      deg (original B) t i j := by
  rw [neighbor_count]
  unfold deg original
  rw [show (B:ℤ)-((i+1 : ℕ) : ℤ) = B-i-1 by omega,
      show (B:ℤ)-((i-1 : ℕ) : ℤ) = B-i+1 by omega,
      show (B:ℤ)-((j+1 : ℕ) : ℤ) = B-j-1 by omega,
      show (B:ℤ)-((j-1 : ℕ) : ℤ) = B-j+1 by omega]
  ac_rfl

lemma original_tri {k : ℕ} (hk : 2 ≤ k) : Tri (2^k) (original (2^k)) := by
  have hk' : 1 ≤ k := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t i j hst h
    exact onAfter_mono (show 2^k+1+s ≤ 2^k+1+t by omega) h
  · intro t i j
    exact swap_mem_onAfter (2^k+1+t) (((2^k:ℕ):ℤ)-j, ((2^k:ℕ):ℤ)-i)
  · intro t i ht hi hiB
    rw [original_nat (by omega) (by omega), Nat.sub_zero,
      show 2^k+1+t=2^k+(t+1) by omega, ray_y_iff hk' (by omega)]
    omega
  · intro t i j ht hij
    rw [original_nat (by omega) (by omega), show 2^k+1+t=2^k+(t+1) by omega]
    by_cases hi : i=0
    · rw [hi, Nat.sub_zero, ray_x_iff hk' (by omega)]
      omega
    by_cases hj : j=0
    · rw [hj, Nat.sub_zero, ray_y_iff hk' (by omega)]
      omega
    rw [tmid_wave hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    omega
  · intro i j hi hj hij hon
    rw [original_nat (by omega) (by omega), Nat.add_zero] at hon
    have h := middle_triangle_delay (k := k) (s := 1) (x := ((2^k-i : ℕ):ℤ))
      (y := ((2^k-j : ℕ):ℤ)) hk' (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) hon
    omega
  · intro t i j _ hi hj _
    change ((_,_) : Site) ∈ onAfter (2^k+1+t+1) ↔ _
    rw [onAfter, mem_next_iff, original_deg hi hj]
    rfl

end
end OMA.Hex334.Geom

namespace OMA.Hex334.Geom
open Finset OMA.S_oeis_a334164 OMA.HexShared
open scoped Classical
noncomputable section

def diagPred (F : CellMap) (M d i : ℕ) : Prop := F (M-2) i (d-1-i)
def colPred (F : CellMap) (M z i : ℕ) : Prop := F (M-2) z i

/-- Lower envelopes over all copies of a triangular region. An extra candidate
equal to the line length makes the minimum well-defined for an empty class. -/
def U (h n : ℕ) : ℕ :=
  if 2*h+2 ≤ n then
    sInf {v : ℕ | v = n-2*h ∨ ∃ k F, n ≤ 2^k ∧ Tri (2^k-2*h) F ∧
      v = line (n-2*h) (diagPred F (2^k-2*h) (n-2*h))}
  else 0

def R (h B z : ℕ) : ℕ :=
  if z=0 then B-2*h-1 else
    sInf {v : ℕ | v = B-2*h-z ∨ ∃ F, Tri (B-2*h) F ∧
      v = line (B-2*h-z) (colPred F (B-2*h) z)}

lemma u_le (h n : ℕ) : U h n ≤ n-2*h := by
  unfold U
  split
  · exact Nat.sInf_le (Or.inl rfl)
  · omega

lemma r_le (h B z : ℕ) : R h B z ≤ B-2*h-z := by
  unfold R
  split
  · omega
  · exact Nat.sInf_le (Or.inl rfl)

lemma u_zero {h n : ℕ} (hn : n < 2*h+2) : U h n = 0 := by
  simp only [U, if_neg (by omega : ¬ 2*h+2 ≤ n)]

lemma u_le_tri {h n k : ℕ} {F : CellMap} (hn : n ≤ 2^k) (t : Tri (2^k-2*h) F) :
    U h n ≤ line (n-2*h) (diagPred F (2^k-2*h) (n-2*h)) := by
  unfold U
  split
  · exact Nat.sInf_le (Or.inr ⟨k, F, hn, t, rfl⟩)
  · omega

lemma r_le_tri {h B z : ℕ} {F : CellMap} (t : Tri (B-2*h) F) :
    R h B z ≤ line (B-2*h-z) (colPred F (B-2*h) z) := by
  unfold R
  split
  · rename_i hz
    subst z
    rw [Nat.sub_zero]
    by_cases hm : B-2*h ≤ 1
    · omega
    have hh : line (B-2*h-1) (fun i => colPred F (B-2*h) 0 (i+1)) = B-2*h-1 := by
      apply line_full
      intro i hi
      exact (t.symm _ _ _).mpr ((t.axis _ _ (by omega) (by omega) (by omega)).mpr (by omega))
    have hh' := line_tail (B-2*h-1) (colPred F (B-2*h) 0)
    rw [show B-2*h-1+1=B-2*h by omega, hh] at hh'
    omega
  · exact Nat.sInf_le (Or.inr ⟨F,t,rfl⟩)

lemma r_lower {h B z v : ℕ} (hz : 1 ≤ z) (hv : v ≤ B-2*h-z)
    (hl : ∀ F, Tri (B-2*h) F →
      v ≤ line (B-2*h-z) (colPred F (B-2*h) z)) :
    v ≤ R h B z := by
  rw [R, if_neg (show z ≠ 0 by omega)]
  apply le_csInf
  · exact ⟨_, Or.inl rfl⟩
  · rintro _ (rfl | ⟨F,t,rfl⟩)
    · exact hv
    · exact hl F t

lemma even_cut {k h : ℕ} (hk : 1 ≤ k) : Even (2^k-2*h) := by
  cases k with
  | zero => omega
  | succ k =>
    rw [pow_succ]
    exact ⟨2^k-h, by omega⟩

lemma two_pow_index {k : ℕ} (hk : 2 ≤ 2^k) : 1 ≤ k := by
  by_contra! h
  have : k=0 := by omega
  simp [this] at hk

lemma u_lower (s : SplitFacts) {h n k v : ℕ} (hn : 2*h+2 ≤ n)
    (he : n ≤ 2^k) (hs : ∀ j : ℕ, n ≤ 2^j → k ≤ j) (hv : v ≤ n-2*h)
    (hl : ∀ F, Tri (2^k-2*h) F →
       v ≤ line (n-2*h) (diagPred F (2^k-2*h) (n-2*h))) :
    v ≤ U h n := by
  have hscale (j : ℕ) (hj : k ≤ j) : ∀ F, Tri (2^j-2*h) F →
      v ≤ line (n-2*h) (diagPred F (2^j-2*h) (n-2*h)) := by
    induction j, hj using Nat.le_induction with
    | base => exact hl
    | succ j hj ih =>
      intro F t
      have hb : 2^k ≤ 2^j := Nat.pow_le_pow_right (by decide) hj
      have hk := two_pow_index (k:=j) (by omega)
      have eq : 2^(j+1)-2*h = 2^j+(2^j-2*h) := by rw [pow_succ]; omega
      rw [eq] at t
      have tsl := s.left (k:=j) (L:=2^j-2*h) hk (by omega) (by omega) (even_cut hk) t
      apply le_trans (ih _ tsl)
      apply line_mono
      intro i _ hcell
      unfold diagPred leftF at hcell
      unfold diagPred
      rw [show 2^(j+1)-2*h-2=2^j+(2^j-2*h-2) by omega]
      exact hcell
  rw [U, if_pos hn]
  apply le_csInf
  · exact ⟨_, Or.inl rfl⟩
  · rintro _ (rfl | ⟨j,F,hj,t,rfl⟩)
    · exact hv
    · exact hscale j (hs j hj) F t

lemma u_pow (s : SplitFacts) (h k : ℕ) (hn : 2*h+2 ≤ 2^k) :
    U h (2^k) = 2^k-2*h := by
  refine le_antisymm (u_le ..) ?_
  apply u_lower s (k:=k) hn le_rfl (fun j hj => ?_) le_rfl
  · intro F t
    apply le_of_eq
    symm
    apply line_full
    intro i hi
    exact (t.diag _ _ _ (by omega) (by omega)).mpr (by omega)
  · by_contra! hkj
    have := Nat.pow_lt_pow_right (a:=2) (by decide) hkj
    omega

lemma u_ends (h n : ℕ) (hn : 2*h+2 ≤ n) : 2 ≤ U h n := by
  rw [U, if_pos hn]
  apply le_csInf
  · exact ⟨_, Or.inl rfl⟩
  · rintro _ (rfl | ⟨k,F,hk,t,rfl⟩)
    · omega
    · apply line_two (by omega)
      · unfold diagPred
        rw [Nat.sub_zero]
        exact (t.symm _ _ _).mpr ((t.axis _ _ (by omega) (by omega) (by omega)).mpr (by omega))
      · unfold diagPred
        rw [Nat.sub_self]
        exact (t.axis _ _ (by omega) (by omega) (by omega)).mpr (by omega)

lemma r_axis (h k : ℕ) : R h (2^k) 0 = 2^k-2*h-1 := by simp [R]

lemma r_ends (h k z : ℕ) (hz : 1 ≤ z) :
    min (2^k-2*h-z) 2 ≤ R h (2^k) z := by
  apply r_lower hz (by omega)
  intro F t
  by_cases he : 2^k-2*h-z=0
  · omega
  have hx : colPred F (2^k-2*h) z 0 :=
    (t.axis _ _ (by omega) hz (by omega)).mpr (by omega)
  by_cases h1 : 2^k-2*h-z=1
  · rw [h1]
    have ht : line 1 (colPred F (2^k-2*h) z) = 1 := by
      apply line_full
      intro i hi
      rwa [show i = 0 by omega]
    omega
  have hy : colPred F (2^k-2*h) z (2^k-2*h-z-1) :=
    (t.diag _ _ _ (by omega) (by omega)).mpr (by omega)
  exact le_trans (min_le_right _ _) (line_two (by omega) hx hy)

end
end OMA.Hex334.Geom

namespace OMA.Hex334.Geom
open Finset OMA.S_oeis_a334164 OMA.HexShared
open scoped Classical
noncomputable section

lemma a_one : a 1 = 1 := by
  rw [a_as_line]
  apply line_full
  intro i hi
  rw [show i=0 by omega]
  exact std_axis _ _ (show 0 < 2 ^ Nat.clog 2 1 by positivity)

lemma a_two (k : ℕ) : 2 ≤ a (2^k+1) := by
  rw [a_as_line]
  have hb : 2^k+1 ≤ sampleGeneration (2^k+1) := Nat.le_pow_clog (by decide) _
  have hm : 1 ≤ 2^k := Nat.one_le_two_pow
  apply line_two (by omega)
  · exact (std_symm _ _ _).mpr (std_axis _ _ (by omega))
  · unfold Row
    rw [Nat.sub_self]
    exact std_axis _ _ (by omega)

lemma original_last {k i j : ℕ} (hk : 1 ≤ k) (hi : i ≤ 2^k) (hj : j ≤ 2^k) :
    original (2^k) (2^k-2) i j ↔ Std (2^(k+1)) (2^k-i) (2^k-j) := by
  have hb : 2 ≤ 2^k := Nat.pow_le_pow_right (n:=2) (by decide) hk
  rw [original_nat hi hj, Std,
    show 2^k+1+(2^k-2)=2^(k+1)-1 by rw [pow_succ]; omega]

lemma a_middle {k r : ℕ} (hk : 1 ≤ k) (hr : 2 ≤ r) (hb : r ≤ 2^k) :
    U 0 (2^k-r+2) - 2 ≤ line (2^k-r) (fun i => Row (2^(k+1)) (2^k+r) (r+i)) := by
  by_cases hk2 : 2 ≤ k
  · have ht : Tri (2^k-2*0) (original (2^k)) := original_tri hk2
    have hmid := u_le_tri (h:=0) (n:=2^k-r+2) (by omega) ht
    simp only [Nat.mul_zero, Nat.sub_zero] at hmid
    apply le_trans (Nat.sub_le_sub_right hmid 2)
    have hh := line_trim (n:=2^k-r+2) (by omega)
      (diagPred (original (2^k)) (2^k) (2^k-r+2))
    rw [show 2^k-r+2-2=2^k-r by omega] at hh
    apply le_trans hh
    apply line_mono
    intro i hi h
    unfold diagPred at h
    rw [original_last hk (by omega) (by omega)] at h
    unfold Row
    rw [std_symm, show 2^k+r-1-(r+i) = 2^k-(i+1) by omega,
      show r+i = 2^k-(2^k-r+2-1-(i+1)) by omega]
    exact h
  · have h1 : k=1 := by omega
    subst k
    have hu := u_le 0 (2^1-r+2)
    norm_num at hb hu ⊢
    omega

lemma a_step (k r : ℕ) (hr : 2 ≤ r) (hb : r ≤ 2^k) :
    2 * a r + (U 0 (2^k-r+2) - 2) ≤ a (2^k+r) := by
  have hk := two_pow_index (k:=k) (by omega)
  have hs : sampleGeneration (2^k+r) = 2^(k+1) :=
    sampleGeneration_eq_of_bounds (by omega) (by rw [pow_succ]; omega)
  have hsmall : a r ≤ line r (Row (2^(k+1)) (2^k+r)) := by
    apply le_trans (a_le_row hb)
    apply line_mono
    intro i hi h
    unfold Row at *
    rw [show 2^k+r-1-i=2^k+(r-1-i) by omega, std_shift hk]
    exact h
  rw [a_as_line (2^k+r), hs,
    line_symmetric (u:=r) (v:=2^k-r) (by omega) _ (fun i hi => row_symm _ hi)]
  exact Nat.add_le_add (Nat.mul_le_mul_left 2 hsmall) (a_middle hk hr hb)

lemma p_middle {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (hb : r < 2^k) :
    R 0 (2^k) r - 1 ≤ line (2^k-r) (fun i => Std (2^(k+1)) (2^k-r) (r+i)) := by
  by_cases hk2 : 2 ≤ k
  · have ht : Tri (2^k-2*0) (original (2^k)) := original_tri hk2
    have hmid := r_le_tri (z:=r) ht
    simp only [Nat.mul_zero, Nat.sub_zero] at hmid
    apply le_trans (Nat.sub_le_sub_right hmid 1)
    apply le_trans (line_omit_first (by omega) _)
    conv_rhs => rw [← line_rev]
    apply le_trans _ (line_prefix (m:=2^k-r-1) (by omega) _)
    apply line_mono
    intro i hi h
    unfold colPred at h
    rw [original_last hk (by omega) (by omega)] at h
    rw [show r+(2^k-r-1-i)=2^k-(i+1) by omega]
    exact h
  · have h1 : k=1 := by omega
    subst k
    have hu := r_le 0 (2^1) r
    norm_num at hb hu ⊢
    omega

lemma p_step (k r : ℕ) (hr : 1 ≤ r) (hb : r < 2^k) :
    2 * P r + (R 0 (2^k) r - 1) ≤ P (2^k+r) := by
  have hk := two_pow_index (k:=k) (by omega)
  have hs : sampleGeneration (2^k+r) = 2^(k+1) :=
    sampleGeneration_eq_of_bounds (by omega) (by rw [pow_succ]; omega)
  let g := Std (2^(k+1)) (2^k-r)
  have hsmall := p_le_line (n:=r) (k:=k) (by omega)
  have hleft : P r ≤ line r g := by
    exact le_trans hsmall (line_mono fun _ _ => std_mono (by rw [pow_succ]; omega))
  have hright : P r ≤ line r (fun i => g (r+(2^k-r)+i)) := by
    apply le_trans hsmall
    apply line_mono
    intro i _ h
    unfold g
    rw [show r+(2^k-r)=2^k by omega, std_shift hk]
    exact h
  have hmid : R 0 (2^k) r - 1 ≤ line (2^k-r) (fun i => g (r+i)) := p_middle hk hr hb
  have hform : P (2^k+r) = line (2^k+r) g := by
    unfold P g
    rw [hs, show 2^(k+1)-(2^k+r)=2^k-r by rw [pow_succ]; omega]
  rw [hform, line_three (u:=r) (v:=2^k-r) (w:=r) (by omega)]
  omega

end
end OMA.Hex334.Geom

namespace OMA.Hex334.Geom
open Finset OMA.S_oeis_a334164 OMA.HexShared
open scoped Classical
noncomputable section

lemma diag_sym {M d i : ℕ} {F : CellMap} (t : Tri M F) (hi : i < d) :
    diagPred F M d (d-1-i) ↔ diagPred F M d i := by
  unfold diagPred
  rw [show d-1-(d-1-i)=i by omega, t.symm]

lemma next_index {k r j : ℕ} (hr : 1 ≤ r) (hj : 2^k+r ≤ 2^j) : k+1 ≤ j := by
  by_contra! h
  have := Nat.pow_le_pow_right (n:=2) (by decide) (show j ≤ k by omega)
  omega

lemma diag_side (s : SplitFacts) {k L r w : ℕ} {F : CellMap}
    (hk : 1 ≤ k) (hl : 2 ≤ L) (hB : L ≤ 2^k) (he : Even L) (t : Tri (2^k+L) F)
    (hr : r ≤ 2^k) (hw : w ≤ r) (hwL : w ≤ L) :
    P r - (r-w) ≤ line w (diagPred F (2^k+L) (L+r)) := by
  apply le_trans (Nat.sub_le_sub_right (p_le_line hr) (r-w))
  apply le_trans (line_cut hw _)
  apply line_mono
  intro i hi hcell
  have hs : Std (2^k) i (2^k+L-1-(L+r-1-i)-i) := by
    rw [show 2^k+L-1-(L+r-1-i)-i = 2^k-r by omega]
    exact (std_symm _ _ _).mpr hcell
  have hf := s.side hk hl hB he t (L+r-1-i) i (by omega) (by omega) (by omega) hs
  exact t.mono (show 2^k-1 ≤ 2^k+L-2 by omega) ((t.symm _ _ _).mp hf)

lemma diag_center (s : SplitFacts) {k h L r : ℕ} {F : CellMap}
    (hk : 1 ≤ k) (hL : L+2*h = 2^k) (t : Tri (2^k+L) F) :
    U (h+1) (2^k-r) ≤
      line (L-r) (fun i => diagPred F (2^k+L) (L+r) (r+i)) := by
  by_cases hlen : 2^k-r < 2*(h+1)+2
  · rw [u_zero hlen]
    omega
  have he : Even L := by
    rw [show L = 2^k-2*h by omega]
    exact even_cut hk
  have ts := s.right hk (show 4 ≤ L by omega) (by omega) he t
  have ht : Tri (2^k-2*(h+1)) (rightF F (2^k) L) := by
    rw [show 2^k-2*(h+1)=L-2 by omega]
    exact ts
  have hu := u_le_tri (n:=2^k-r) (by omega) ht
  rw [show 2^k-2*(h+1)=L-2 by omega, show 2^k-r-2*(h+1)=L-r-2 by omega] at hu
  apply le_trans hu
  let g := fun i => diagPred F (2^k+L) (L+r) (r+i)
  have htail := line_tail (L-r-1) g
  rw [show L-r-1+1=L-r by omega] at htail
  have hs : line (L-r-2) (fun i => g (i+1)) ≤ line (L-r) g := by
    have := line_prefix (show L-r-2 ≤ L-r-1 by omega) (fun i => g (i+1))
    omega
  apply le_trans _ hs
  apply line_mono
  intro i hi hcell
  unfold diagPred rightF at hcell
  unfold g diagPred
  rw [show L+r-1-(r+(i+1)) = L-2-i by omega]
  rw [show L-2-(L-r-2-1-i) = r+(i+1) by omega] at hcell
  exact t.mono (show 2^k+1+(L-2-2) ≤ 2^k+L-2 by omega) ((t.symm _ _ _).mp hcell)

lemma u_small (s : SplitFacts) (h k r : ℕ) (hr : 1 ≤ r) (hb : r+2*h ≤ 2^k) :
    2 * P r + U (h+1) (2^k-r) ≤ U h (2^k+r) := by
  by_cases hk : k = 0
  · subst k
    norm_num at hb
    have hp := p_le r
    have hu := u_le (h+1) (2^0-r)
    have hv := u_ends h (2^0+r) (by norm_num; omega)
    norm_num at hu hv ⊢
    omega
  have hk' : 1 ≤ k := by omega
  have hl : 2 ≤ 2^k-2*h := by
    obtain ⟨i,hi⟩ := even_cut (h:=h) hk'
    omega
  apply u_lower s (k:=k+1) (by omega) (by rw [pow_succ]; omega)
    (fun _ => next_index hr) (by have := p_le r; have := u_le (h+1) (2^k-r); omega)
  intro F t
  let L := 2^k-2*h
  have he : Even L := even_cut hk'
  have hL : L+2*h=2^k := by unfold L; omega
  have eq : 2^(k+1)-2*h = 2^k+L := by rw [pow_succ]; omega
  rw [eq] at t
  rw [eq, show 2^k+r-2*h=L+r by omega]
  have hleft := diag_side s hk' hl (by omega) he t (show r ≤ 2^k by omega)
    le_rfl (show r ≤ L by omega)
  rw [Nat.sub_self, Nat.sub_zero] at hleft
  have hmid := diag_center s (r:=r) hk' hL t
  rw [line_symmetric (u:=r) (v:=L-r) (by omega) _ (fun _ hi => diag_sym t hi)]
  exact Nat.add_le_add (Nat.mul_le_mul_left 2 hleft) hmid

lemma u_large (s : SplitFacts) (h k r : ℕ) (hr : 1 ≤ r) (hb : r ≤ 2^k)
    (hh : 2^k < r+2*h) :
    2 * (P r - (r+2*h-2^k)) ≤ U h (2^k+r) := by
  have hp := p_le r
  by_cases h0 : 2^k ≤ 2*h
  · omega
  have hk := two_pow_index (k:=k) (by omega)
  let L := 2^k-2*h
  have hL : L+2*h=2^k := by unfold L; omega
  have he : Even L := even_cut hk
  have hl : 2 ≤ L := by obtain ⟨i,hi⟩ := he; omega
  apply u_lower s (k:=k+1) (by omega) (by rw [pow_succ]; omega)
    (fun _ => next_index hr) (by omega)
  intro F t
  have eq : 2^(k+1)-2*h=2^k+L := by rw [pow_succ]; omega
  rw [eq] at t
  rw [eq, show 2^k+r-2*h=L+r by omega]
  have hleft := diag_side s hk hl (by omega) he t hb (show L ≤ r by omega) le_rfl
  rw [show r+2*h-2^k=r-L by omega, line_symmetric (u:=L) (v:=r-L)
    (by omega) _ (fun _ hi => diag_sym t hi)]
  omega

end
end OMA.Hex334.Geom

namespace OMA.Hex334.Geom
open Finset OMA.S_oeis_a334164 OMA.HexShared
open scoped Classical
noncomputable section

lemma col_high (s : SplitFacts) {k L z : ℕ} {F : CellMap}
    (hk : 1 ≤ k) (hl : 2 ≤ L) (hb : L ≤ 2^k) (he : Even L) (t : Tri (2^k+L) F)
    (hz : L ≤ z) :
    a (2^k+L-z) - (2^k-z) ≤ line (2^k+L-z) (colPred F (2^k+L) z) := by
  let n := 2^k+L-z
  let w := min n L
  have hw : w ≤ n := min_le_left _ _
  have hlw : w ≤ L := min_le_right _ _
  have ha : a n ≤ line n (Row (2^k) n) := a_le_row (by unfold n; omega)
  have hcut := line_cut hw (Row (2^k) n)
  have hs : a n - (2^k-z) ≤ line w (Row (2^k) n) := by
    have hn : n-w ≤ 2^k-z := by unfold w n; omega
    omega
  apply le_trans hs
  apply le_trans _ (line_prefix hw _)
  apply line_mono
  intro i hi h
  have hi' : i < 2^k+L-z := lt_of_lt_of_le hi hw
  unfold Row n at h
  rw [show 2^k+L-z-1-i=2^k+L-1-z-i by omega] at h
  exact t.mono (show 2^k-1 ≤ 2^k+L-2 by omega)
    (s.side hk hl hb he t z i hz (by omega) (by omega) h)

lemma r_high (s : SplitFacts) (h k z : ℕ) (hz : 1 ≤ z)
    (hhi : 2^k ≤ z+2*h) (hm : z+2*h < 2^(k+1)) :
    a (2^(k+1)-2*h-z) - (2^k-z) ≤ R h (2^(k+1)) z := by
  have ha := a_le (2^(k+1)-2*h-z)
  by_cases hsmall : 2^(k+1)-2*h-z ≤ 2
  · have := r_ends h (k+1) z hz
    omega
  have hp : 2^(k+1) = 2^k*2 := pow_succ _ _
  by_cases h0 : 2^k ≤ 2*h
  · omega
  have hk := two_pow_index (k:=k) (by omega)
  let L := 2^k-2*h
  have hL : L+2*h=2^k := by unfold L; omega
  have he : Even L := even_cut hk
  have hl : 2 ≤ L := by obtain ⟨i,hi⟩ := he; omega
  apply r_lower hz (by omega)
  intro F t
  have eq : 2^(k+1)-2*h=2^k+L := by omega
  rw [eq] at t ⊢
  exact col_high s hk hl (by omega) he t (by omega)

lemma col_side (s : SplitFacts) {k L z : ℕ} {F : CellMap}
    (hk : 1 ≤ k) (hl : 2 ≤ L) (hb : L ≤ 2^k) (he : Even L) (t : Tri (2^k+L) F)
    (hz : z < L) :
    P (2^k-z) ≤ line (2^k-z) (fun i => colPred F (2^k+L) z (L+i)) := by
  have h := p_le_line (n:=2^k-z) (k:=k) (by omega)
  rw [show 2^k-(2^k-z)=z by omega, ← line_rev] at h
  apply le_trans h
  apply line_mono
  intro i hi hcell
  rw [show 2^k-z-1-i = 2^k+L-1-(L+i)-z by omega] at hcell
  have hf := s.side hk hl hb he t (L+i) z (by omega) hz (by omega) hcell
  exact t.mono (show 2^k-1 ≤ 2^k+L-2 by omega) ((t.symm _ _ _).mp hf)

lemma col_left (s : SplitFacts) {h k L z : ℕ} {F : CellMap}
    (hk : 1 ≤ k) (hL : L+2*h=2^k) (hl : 2 ≤ L) (he : Even L)
    (t : Tri (2^k+L) F) :
    R h (2^k) z ≤ line (L-z) (colPred F (2^k+L) z) := by
  have ht : Tri (2^k-2*h) (leftF F (2^k)) := by
    rw [show 2^k-2*h=L by omega]
    exact s.left hk hl (by omega) he t
  have hq := r_le_tri (z:=z) ht
  rw [show 2^k-2*h=L by omega] at hq
  apply le_trans hq
  apply line_mono
  intro i _ hcell
  unfold colPred leftF at hcell
  unfold colPred
  rw [show 2^k+L-2=2^k+(L-2) by omega]
  exact hcell

lemma col_center (s : SplitFacts) {h k L z : ℕ} {F : CellMap}
    (hk : 1 ≤ k) (hL : L+2*h=2^k) (he : Even L) (t : Tri (2^k+L) F)
    (hz : 1 ≤ z) (hcenter : z+2 ≤ L) :
    R (h+1) (2^k) (L-2-z) - 1 ≤
      line z (fun i => colPred F (2^k+L) z (L-z+i)) := by
  have hl : 4 ≤ L := by obtain ⟨i,hi⟩ := he; omega
  have ht : Tri (2^k-2*(h+1)) (rightF F (2^k) L) := by
    rw [show 2^k-2*(h+1)=L-2 by omega]
    exact s.right hk hl (by omega) he t
  have hq := r_le_tri (z:=L-2-z) ht
  rw [show 2^k-2*(h+1)=L-2 by omega, show L-2-(L-2-z)=z by omega] at hq
  have hc := line_cut (show z-1 ≤ z by omega)
    (colPred (rightF F (2^k) L) (L-2) (L-2-z))
  rw [show z-(z-1)=1 by omega] at hc
  have hs := le_trans (Nat.sub_le_sub_right hq 1) hc
  rw [← line_rev] at hs
  apply le_trans hs
  apply le_trans _ (line_prefix (show z-1 ≤ z by omega) _)
  apply line_mono
  intro i hi hcell
  unfold colPred rightF at hcell
  rw [show L-2-(L-2-z)=z by omega, show L-2-(z-1-1-i)=L-z+i by omega] at hcell
  exact t.mono (show 2^k+1+(L-2-2) ≤ 2^k+L-2 by omega) hcell

lemma r_low (s : SplitFacts) (h k z : ℕ) (hz : 1 ≤ z) (hlo : z+2*h < 2^k) :
    R h (2^k) z + P (2^k-z) +
      (if z+2*h+2 ≤ 2^k then R (h+1) (2^k) (2^k-2*h-2-z) - 1 else 0)
      ≤ R h (2^(k+1)) z := by
  have hk := two_pow_index (k:=k) (by omega)
  let L := 2^k-2*h
  have hL : L+2*h=2^k := by unfold L; omega
  have he : Even L := even_cut hk
  have hl : 2 ≤ L := by omega
  have hp : 2^(k+1)=2^k*2 := pow_succ _ _
  apply r_lower hz
  · have := r_le h (2^k) z
    have := p_le (2^k-z)
    have := r_le (h+1) (2^k) (2^k-2*h-2-z)
    split <;> omega
  intro F t
  have eq : 2^(k+1)-2*h=2^k+L := by omega
  rw [eq] at t ⊢
  have hleft := col_left s (z:=z) hk hL hl he t
  have hright := col_side s hk hl (by omega) he t (show z < L by omega)
  rw [line_three (u:=L-z) (v:=z) (w:=2^k-z) (by omega),
    show L-z+z=L by omega]
  split
  · have hc := col_center s hk hL he t hz (by omega)
    rw [show 2^k-2*h=L by omega]
    omega
  · omega

end
end OMA.Hex334.Geom

namespace OMA.Hex334.Geom
open OMA.S_oeis_a334164

lemma u_fourteen (s : SplitFacts) : 8 ≤ U 2 14 := by
  apply u_lower s (k:=4) (by decide) (by decide) _ (by decide)
  · intro F t
    exact tri12 t
  · intro j hj
    by_contra! h
    have hx := Nat.pow_le_pow_right (n:=2) (by decide) (show j ≤ 3 by omega)
    norm_num at hx
    omega

theorem actualCounts (s : SplitFacts) : Counts a P U R where
  a1 := a_one
  a2 := a_two
  aStep := a_step
  pPow := p_pow
  pStep := p_step
  uEnds := u_ends
  uPow := u_pow s
  u14 := u_fourteen s
  uSmall := u_small s
  uLarge := u_large s
  rAxis := r_axis
  rEnds := r_ends
  rHigh := r_high s
  rLow := r_low s
  aLe := a_le
  pLe := p_le
  uLe := u_le
  rLe := r_le

theorem actual : ∃ p u r, Counts a p u r :=
  ⟨P, U, R, actualCounts caFacts⟩

end OMA.Hex334.Geom

namespace OMA.Hex334

structure FiniteBounds (A P : ℕ → ℕ) (U : ℕ → ℕ → ℕ) (R : ℕ → ℕ → ℕ → ℕ) : Prop where
  a : ∀ n : ℕ, 2 ≤ n → n ≤ 256 → n%2 = 0 →
    23*n+18 ≤ 32*A n ∧
    (4 ≤ n → 23*n+36 ≤ 32*A n) ∧
    (28 ≤ n → 23*n+60 ≤ 32*A n) ∧
    (n%8 = 0 → 23*n+72 ≤ 32*A n ∧ (16 ≤ n → 23*n+104 ≤ 32*A n)) ∧
    (n%16 = 0 → 23*n+144 ≤ 32*A n ∧ (32 ≤ n → 23*n+176 ≤ 32*A n)) ∧
    (n ≤ 28 → 11*n ≤ 14*A n)
  p : ∀ n : ℕ, 2 ≤ n → n ≤ 256 → n%2 = 0 →
    23*n ≤ 32*P n+6 ∧ (114 ≤ n → 23*n+106 ≤ 32*P n) ∧ (144 ≤ n → 23*n+186 ≤ 32*P n)
  u : ∀ h n : ℕ, 1 ≤ h → 2*h+2 ≤ n → n ≤ 256 → n%2 = 0 →
    23*n ≤ 32*U h n + 128*h + 78
  u0 : ∀ n : ℕ, 2 ≤ n → n ≤ 256 → n%2 = 0 →
    23*n ≤ 32*U 0 n + 158 ∧ (n%16 ≠ 2 → 23*n ≤ 32*U 0 n + 86) ∧
    (n%8 ≠ 2 → 23*n ≤ 32*U 0 n + 42) ∧ (232 ≤ n → 23*n+24 ≤ 32*U 0 n)
  j : ∀ h z : ℕ, 2 ≤ z → z%2 = 0 → z+2*h < 256 →
    23*256+224 ≤ 32*(P (z+2*h)+R h 256 z)+64*h
  midPair : ∀ r : ℕ, 2 ≤ r → r < 128 → r%2 = 0 →
    23*128+128 ≤ 32*(P r+P (128-r))
  midU : ∀ r : ℕ, 2 ≤ r → r < 128 → r%2 = 0 →
    23*(256+r)+24 ≤ 32*(2*P r+U 1 (256-r))

end OMA.Hex334

namespace OMA.Hex334.ArrayCert

/- Each entry is an integer lower bound. The following data are checked in
the kernel using the recurrences in Counts before any entry can be used. -/
private def aData : ℕ := 0x1007f2f9f4da6c2e1e4d4692c9b8b0652b1c4c8662819ca65e28198a6552697c985725184b05a23168964e2195c8c4a2013c7c491e94086461d11c763f1d11c763a1b904683b19104803f178f46a34160e46431148c8502d130c4582c110ac4626100a042210e88c381f0d084401f0b87432180a0642c1508850201107044200f05834160a0402410070281408030100400
private def pData : ℕ := 0x1005fb7576e963afd86e963af56acf5fadd76dd5dacd56b755a9556c357a8542b551a853ebf4ea7122a04a2391ca248225048d412110a9c419fcf6853a1d4ee8a399bcda7e329c8c2802f9b4b6712f96cb66d2d95ca25d299449e5f269308a4c21108824c1f8f472421a8e86240178d45635158a44e2f128903e240e87832200b8642617088401a100582c0e08028100400
private def uData : ℕ := 0x10100c08050301c10090502c180d0703c20110904c28150b05c30190d06c381d0f07c40211108c48251309c5029150ac582d170bc6031190cc68351b0dc70391d0ec783d1f0fc80412110c88452311c90492512c984d2713ca0512914ca8552b15cb0592d16cb85d2f17cc0613118cc8653319cd069351acd86d371bce071391cce8753b1dcf0793d1ecf87d3f1fd000100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804060503824160d0784426150b864361d0f8844625138a4562d178c466351b8e4763d1f904864523924964d27944a6552b964b65d2f97c0201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201018140e09058341e11098542e190d8743e21118944e29158b45e31198d46e391d8f47e41219148e49259349e5129954ae592d974be6131994ce69359b4da6e0080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c0a070482c1a0f0884c2a170c86c3a1f1088c4a27148ac5a2f188cc6a371c8ec7a3f2090c8a472492c9a4f2894caa572c96cb65c2e80402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c0a070482c1a0f0884c2a170c86c3a1f1088c4a27148ac5a2f188cc6a371c8ec7a3f2090c8a472492c9a4f2894caa572c96cba5f3098cca67349acda6f389c4e4733a0040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201018140e09058341e11098542e190d8743e21118944e29158b45e31198d46e391d8f47e41219148e49259349e5129954ae592d974be5f30184c2620080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402030281c120b0683c22130a85c321b0e87c42231289c522b168bc62331a8dc723b1e8fc82432291c924b2693ca2532a95cb25b2d970b85d2f97c02010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402030281c120b0683c22130a85c321b0e87c42231289c522b168bc62331a8dc723b1e8fc82432291c924b2693ca2532a95cb25b2d970b85c2e17cc0010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c0a070482c1a0f0884c2a170c86c3a1f1088c4a27148ac5a2f188cc6a371c8ec7a3f2090c8a472492c9a4f2894caa572c96cba5f3098cca67349acda6d371bce071391cce801008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201018140e09058341e11098542e190d8743e21118944e29158b45e31198d46e391d8f47e41219148e49259349e5129954ae592d96cb85d2e978bc5e2f18402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402030281c120b0683c22130a85c321b0e87c42231289c522b168bc62331a8dc723b1e8fc82432291c924b2693ca2532a95cae582c164b65b2e170ba5f00804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804060503824160d0784426150b864361d0f8844625138a4562d178c466351b8e4763d1f904864523924964d27944a25229148a4542b158ae582c00402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402030281c120b0683c22130a85c321b0e87c42231289c522b168bc62331a8dc723b1e8fc82432291c924b2693ca2532a95cb25b2e974bc5e2f178be6131994ca6633804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804060503824160d0784426150b864361d0f8844625138a4562d178c466351b8e4763d1f904864523924964d27944a6532a150a8542a150a8562c168b45b008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201018140e09058341e11098542e190d8743e21118944e29158b45e31198d46e391d8f47e41219148e49259349e5128948a45229148a4522a158b05a2e17002010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c0a070482c1a0f0884c2a170c86c3a1f1088c4a27148ac5a2f188cc6a371c8ec7a3f2090c8a472492c9a4f27940a05028140a05028140a4542b160b401008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201018140e09058341e11098542e190d8743e21118944e29158b45e31198d46e391d8f47e41219148e49259349e5129954ae592d974be5f30184c46332194cc67341a4d46b361b4dc010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402030281c120b0683c22130a85c321b0e87c42231289c522b168bc62331a8dc723b1e8fc82432291c924b269349c4f27940a05028140a05028140a4542b1600201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201010100c08050301c10090502c180d0703c20110904c28150b05c30190d06c381d0f07c40211108c4825130984d26938a05028944a25128944a2532a95cb25b008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201018140e09058341e11098542e190d8743e21118944e29158b45e31198d46e391d8f47e41219148a46231188c4825128964b2592c964b259349e5128804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020202018100a0603820120a058301a0e078402212098502a160b860321a0d8703a1e0f8804222118904a261309a4d269349c5029150a8552a954aa562c168b85c2e804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804040403020140c0704024140b060341c0f0804424130a0542c170c064341b0e0743c1f10084422190c86432190c864523924924a25128944c271389e5000804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020202018100a0603820120a058301a0e078402212098502a160b860321a0d8703a1e0f880422110c86432190c86432291c924b269349c4e27944a2522914c0201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201018140e09058341e11098542e190d8743e21118944e29158b45e31198d46e391d8f47e4120908844221108844221108884624128984c269389c4f2793c9e0100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100808080604028180e0804828160c068381e100884826140a8582e180c868361c0e8783e20108884624128984c269349a4d269349a4d27140a4542b160b45c2e174bc5f30184c40100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804060503824160d0784426150b864361d0f8844625138a4562d178c466351b8e4763d1f8fc804020100804020100804020100844423120944c261349a4d269400201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201018140e09058341e11098542e190d8743e21118944e29158b45e31198d46e391d8f47a3e1f0f87c3e1f0f87c3e1f0f87c3f2090c8a472492c9a4d271389e5100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804060503824160d0784426150b864361d0f8844625138a4562d178c466351b8e4723a1d0e8743a1d0e8743a1d0e8743a1d0f07c40211108c4825128964c260040201008040201008040201008040201008040201008040201008040201008040201008040201008040201010100c08050301c10090502c180d0703c20110904c28150b05c30190d06c381d0f07c402110886432190c86432190c86432190c864523924964d27944a6552b964b25a2d80402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c0a070482c1a0f0884c2a170c86c3a1f1088c4a27148ac5a2f188cc6a351b0d86c361b0d86c361b0d86c361b0d86c361b0e0743c1f100844423120904900804020100804020100804020100804020100804020100804020100804020100804020100804020100804020202018100a0603820120a058301a0e078402212098502a160b860321a0d8703a1d0ec763b1d8ec763b1d8ec763b1d8ec763b1d8f47e41219148e49259349e512994c0201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201018140e09058341e11098542e190d8743e21118944e29158b45e31188c86432190c86432190c86432190c86432190c864321a0d8703a1e0f8804222118900100804020100804020100804020100804020100804020100804020100804020100804020202018100a0603820120a058301a0e078402212098502a160b860321a0d8703a1e0f88040209088644229188e4824928964c269389e5028948a6542a958ae582c968b65c2e978be0100804020100804020100804020100804020100804020100804020100804020100804020100804020100804060503824160d0784426150b864361d0f8844625138a4562d178bc6031188c86432190c86432190c86432190c86432190c864321a0d8703a1e0f88042221180201008040201008040201008040201008040201008040201008040201008040201008040201018140e09058341e11098542e190d8743e21118944e29158b45e31198d46a361b0dc72391d0e8743a1d0e8743a1d0e8743a1d0e8743a1e0f8804222118904a26138a0520080402010080402010080402010080402010080402010080402010080402010080402010080402010080c0a070482c1a0f0884c2a170c86c3a1f1088c4a27148ac562c160b0582e180c06231188c46231188c46231188c46231188c462331a8dc723b1e8fc82432180402010080402010080402010080402010080402010080402010080402010080402030281c120b0683c22130a85c321b0e87c42231289c522b168bc62331a8d46c361b0d86e391d8f47a3e1f0f87c3e1f0f87c3e1f0f87c3e20108884624128984e28148a8542a804020100804020100804020100804020100804020100804020100804020100804020100804060503824160d0784426150b864361d0f8844625138a4562b160b0582c160b0582e180c86433198cc6633198cc6633198cc6633198d46e391d8f47e412190c8845008040201008040201008040201008040201008040201008040201008040201008040201018140e09058341e11098542e190d8743e21118944e29148a8542a150a8542a160b860321a0d06a351a8d46a351a8d46a351a8d46c381d0f07c402111088452291802010080402010080402010080402010080402010080402010080402010080402010080c0a070482c1a0f0884c2a170c86c3a1f1088c4a27138a05028140a05028140a0542c170c06432198cc6633198cc6633198cc66331a8dc723b1e8fc7e40201008001008040201008040201008040201008040201008040201008040201018140e09058341e11098542e190d8743e21118944e29158b45e2f180c06030180c06030188cc6a371c8ec7a3f1f900804020100804020104864523924964d2793ca0512914ca8010080402010080402010080402010080402010080402010080402010080402030281c120b0683c22130a85c321b0e87c4223128944c26130984c26130984c2613098502a160b86032190cc6633198cc6633198cc6a371c8ec7a3d1f0fc7e40201000201008040201008040201008040201008040201008040201008040201010100c08050301c10090502c180d0703c20110904825128944a25128944a25128944a26140a8582e180c868341a8d46a351a8d46a371c8ec7a3f1f90080412190c88440080402010080402010080402010080402010080402010080402010080402030281c120b0683c22130a85c321b0e87c3e20100804020100804020100804020100884826140a8582e180c06231188c46231188cc6a371b8e070381c0e8783c1e804020100804020100804020100804020100804020100804020202018100a0603820120a058301a0e0784022120904a25128944a25128944a25128944a27148ac5a2f188cc6a371c8ec763c1e0f0783d1f90486432211088442291c924b2580402010080402010080402010080402010080402010080402010080c0a070482c1a0f0884c2a170c86c3a1d0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0804424130a0542c170c06031188c462331a8d46c361b0d86c361b0e0743c00804020100804020100804020100804020100804020100808080604028180e0804828160c068381e0f07c3e1f0f87c3e1f0f87c3e1f0f87c3e1f0f8844625138a4562d178c466351b8dc70381c8ec763c1e0f0783c1e0f07c40211100201008040201008040201008040201008040201008040201018140e09058341e11098542e190c868341a0d068341a0d068341a0d068341a0d068341a0e078402212098502a160b86030188c86433198cc6633198cc66331a8dc720100804020100804020100804020100804020202018100a0603820120a058301a0e0784020108844221108844221108844221108844221110904c28150b05c30190d06c381d0f07c40201048443221148c4724124944b261349c0100804020100804020100804020100804020100804060503824160d0784426150b85c30180c06030180c06030180c06030180c06030180c06030180d0703c20110904c28150b05c30180c46231188c46231188c466351b8e4020100804020100804020100804020100804060503824160d0784426150b864321a0d068341a0d068341a0d068341a0d068341a0d068341a0d8743e21118944e29158b45e31198d46e371c0e070381c0e0703a1e0f880420080402010080402010080402010080402010080c0a070482c1a0f0884c26140a05028140a05028140a05028140a05028140a05028140a05028160c068381e100884826140a8582e180c06231188c46231188cc6a371b804020100804020100804020100804060503824160d0784426150b85c30180c06030180c06030180c06030180c06030180c06030180c86c3a1f1088c4a27148ac5a2f188cc6a371c8ec763c1e0f0783d1f90486432200402010080402010080402010080402030281c120b0683c22110904824120904824120904824120904824120904824120904824120904824140b060341c0f0804424130a0542c170c06031188c462331a8d46c37008040201008040201008040201010100c08050301c100804422110884422110884422110884422110884422110884422110884422120a058301a0e078402212098502a160b860321a0d06a351b0e070391c8e8020100804020100804020100804060503824160d068381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e0704024140b060341c0f0804424130a0542c170c06432198d068351a8d46a0100804020100804020202018100a0603820100884422110884422110884422110884422110884422110884422110884c2a170c86c3a1f1088c4a27148ac5a2f188cc6a371c8ec7a3f1f9008242219108a01008040201008040201018140e090582c180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c0603820120a058301a0e078402212098502a160b86032190cc6633198d802010080402010080c0a070482c160c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180e0804828160c068381e100884826140a8582e180c868341a8d46c380080402010080402030281c0e08040201008040201008040201008040201008040201008040201008040201008040201008050301c10090502c180d0703c20110904c28150b05c30190c866341a0040201008080806040201209048241209048241209048241209048241209048241209048241209048241209058341e11098542e190d8743e21118944e29158b45e31198d46e391d8f47a3e1f80402010080c0a05030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c0603020140c0704024140b060341c0f0804424130a0542c170c06031008040404020140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a070482c1a0f0884c2a170c86c3a1f1088c4a27148ac5a2f188cc6a371c8e402020100c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030281c120b0683c22130a85c321b0e87c42231289c522b168bc62010100c08050301c10090502c180d0703c20110904c28150b05c30190d06c381d0f07c40211108c48251309c5029150ac582d170bc6031190cc68351b0dc70391d0ec783d1f0fc800100804020100804020100804020100804020100804020100804020100804020100804020100804020100804060503824160d0784426150b864361d0f8844625138a4562d178bc0201008040201008040201008040201008040201008040201008040201008040201008040201018140e09058341e11098542e190d8743e21118944e29158b45e31198d46a360080402010080402010080402010080402010080402010080402010080402010080402010080402010080c0a070482c1a0f0884c2a170c86c3a1f1088c4a27148ac562c1680402010080402010080402010080402010080402010080402010080402010080402030281c120b0683c22130a85c321b0e87c42231289c522b168bc62331a8d46c371c004020100804020100804020100804020100804020100804020100804020100804020100804060503824160d0784426150b864361d0f8844625138a4562b160b45a2e008040201008040201008040201008040201008040201008040201008040201008040201018140e09058341e11098542e190d8743e21118944e29148a8542b168b402010080402010080402010080402010080402010080402010080402010080402010080c0a070482c1a0f0884c2a170c86c3a1f1088c4a27138a05028140ac5801008040201008040201008040201008040201008040201008040201018140e09058341e11098542e190d8743e21118944e29158b45e2f180c464331a0d46c010080402010080402010080402010080402010080402010080402010080402030281c120b0683c22130a85c321b0e87c4223128944c27138a05028140ac0201008040201008040201008040201008040201008040201008040201010100c08050301c10090502c180d0703c20110904825128985028148a4542c0080402010080402010080402010080402010080402010080402010080402030281c120b0683c22130a85c321b0e87c3e20100804022120904a2613004020100804020100804020100804020100804020100804020202018100a0603820120a058301a0e0784022120904a25128944c28150b0582d1700402010080402010080402010080402010080402010080402010080c0a070482c1a0f0884c2a170c86c3a1d0f0783c1e0f0783c2011090482500804020100804020100804020100804020100804020100808080604028180e0804828160c068381e0f07c3e1f0f87c3e1f1088c4a27148a40201008040201008040201008040201008040201008040201018140e09058341e11098542e190c868341a0d068341a0d068381e10088480100804020100804020100804020100804020202018100a0603820120a058301a0e0784020108884624128984e28148a8562c168b85e0100804020100804020100804020100804020100804060503824160d0784426150b85c30190c868341a0d068341a0d068381e10088020100804020100804020100804020100804060503824160d0784426150b864321a0d06c3a1d0f0783c1e0f0783c20110904c280080402010080402010080402010080402010080c0a070482c1a0f0884c26140a05028160c06032190c86432190c86c3a1f0f804020100804020100804020100804060503824160d0784426150b85c30180c060321b0e87c3e20100804021118944e271400402010080402010080402010080402030281c120b0683c22110904824120904824140b06030190c864321b0e8743c1f008040201008040201008040201010100c08050301c10080442211088442211098542e190d86c381c0e87c3e2010084020100804020100804020100804060503824160d068381c0e070381c0e0703820120a05830180c868341b0d86c360100804020100804020202018100a060382010088442211088442211090502c180d0703c20100844423120944c01008040201008040201018140e090582c180c06030180c06030180c060301c10090502c180c06432190c87002010080402010080c0a070482c160c06030180c06030180c06030180d0784426150b864361b0e0703a1f0080402010080402030281c0e0804020100804020100804020100804028180e0804828160c060321a0d004020100808080604020120904824120904824120904824120b0683c22130a85c321b0e87c3e201080402010080c0a05030180c06030180c06030180c06030180c0603020140c0704024140b0603019008040404020140a05028140a05028140a05028140a050281c120b0683c22130a85c321b0e87402020100c06030180c06030180c06030180c06030180c06030281c120b0683c22130a85c32010100c08050301c10090502c180d0703c20110904c28150b05c30190d06c381d0f07c400100804020100804020100804020100804020100804060503824160d0784426150b85c020100804020100804020100804020100804060503824160d0784426150b864321a0080402010080402010080402010080402010080c0a070482c1a0f0884c26140a804020100804020100804020100804060503824160d0784426150b85c30190d00402010080402010080402010080402030281c120b0683c22110904c2614008040201008040201008040201010100c08050301c100804422120a050020100804020100804020100804060503824160d068381c0e07044240100804020100804020202018100a0603820100884826140a8582e01008040201008040201018140e090582c180d068381c0e0704402010080402010080c0a070482c160c060341e0f0804022130080402010080402030281c0e0804020100a060301a0e07004020100808080604020120904824140c0704020110900402010080c0a05030180c06030180c0805030180d008040404020140a05028140a0503824160d0783c02020100c06030180c06030180c0a070482c1a010100c08050301c10090502c180d0703c2001008040201008040201018140e090582c02010080402010080c0a070482c160c0080402010080402030281c0e0804804020100808080604020120a0580402010080c0a050301c0e08008040404020140a060402002020100c0603018180e010100c08050301c10010080402040281402010101008050080804030200404030200404020080802
private def r4 : ℕ := 0x2
private def r8 : ℕ := 0x20202020404
private def r16 : ℕ := 0x202020202020202020204040402020406060204060807080808090a
private def r32 : ℕ := 0x20202020202020202020202020202020202020202020404040404040402020202020204060606060606020202020204060808080808020202020406080a0a0a0a020202020406080a0a0a02020406080a0c0e0e020406080a0c0e100d0f0d100f10100e0e0a0d0f0f0e0e0c11120e101015131614141716
private def r64 : ℕ := 0x20202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020404040404040404040404040404040202020202020202020202020202040606060606060606060606060606020202020202020202020202020406080808080808080808080808080202020202020202020202020406080a0a0a0a0a0a0a0a0a0a0a0a0202020202020202020202020406080a0a0a0a0a0a0a0a0a0a0a020202020202020202020406080a0c0e0e0e0e0e0e0e0e0e0e0202020202020202020406080a0c0e10101010101010101002020202020202020406080a0c0e1012121212121212120202020202020202020406080a0c0e10101010101010020202020202020406080a0c0e10121414141414140202020202020406080a0c0e1012141616161616020202020406080a0c0e10121416181a1a1a1a0202020202020406080a0c0e10121416161602020406080a0c0e10121416181a1c1e1e020406080a0c0e10121416181a1c1e20191d191f1b1c1b201d1f1d201f20201a1c161a141310151b1c18191b1b1a1c161a141312191f1e1a1d201a1c161a1415161d1f1c1a1f1a1c161a16171a212421211a1c161a18191c2323231a1c18201e1f2229281a1e1c242223262d252b252e29292a262a222b2928262a242f2c262c28332b322c2c332e
private def r128 : ℕ := 0x20202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020404040404040404040404040404040404040404040404040404040404040402020202020202020202020202020202020202020202020202020202020204060606060606060606060606060606060606060606060606060606060606020202020202020202020202020202020202020202020202020202020204060808080808080808080808080808080808080808080808080808080808020202020202020202020202020202020202020202020202020202020406080a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a020202020202020202020202020202020202020202020202020202020406080a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a02020202020202020202020202020202020202020202020202020406080a0c0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e020202020202020202020202020202020202020202020202020406080a0c0e101010101010101010101010101010101010101010101010100202020202020202020202020202020202020202020202020406080a0c0e10121212121212121212121212121212121212121212121212020202020202020202020202020202020202020202020202020406080a0c0e101010101010101010101010101010101010101010101002020202020202020202020202020202020202020202020406080a0c0e101214141414141414141414141414141414141414141414020202020202020202020202020202020202020202020406080a0c0e10121416161616161616161616161616161616161616161602020202020202020202020202020202020202020406080a0c0e10121416181a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a020202020202020202020202020202020202020202020406080a0c0e101214161616161616161616161616161616161616160202020202020202020202020202020202020406080a0c0e10121416181a1c1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e02020202020202020202020202020202020406080a0c0e10121416181a1c1e2020202020202020202020202020202020020202020202020202020202020202020406080a0c0e10121416181a1c1e2022222222222222222222222222222222020202020202020202020202020202020202020406080a0c0e10121416181a1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c020202020202020202020202020202020406080a0c0e10121416181a1c1e20222222222222222222222222222202020202020202020202020202020202020406080a0c0e10121416181a1c1e20202020202020202020202020020202020202020202020202020406080a0c0e10121416181a1c1e20222426282828282828282828282828020202020202020202020202020202020406080a0c0e10121416181a1c1e2022222222222222222222220202020202020202020202020406080a0c0e10121416181a1c1e20222426282a2a2a2a2a2a2a2a2a2a02020202020202020202020406080a0c0e10121416181a1c1e20222426282a2c2c2c2c2c2c2c2c2c02020202020202020406080a0c0e10121416181a1c1e20222426282a2c2e303232323232323232020202020202020202020202020406080a0c0e10121416181a1c1e20222426282828282828280202020202020202020406080a0c0e10121416181a1c1e20222426282a2c2e30303030303002020202020202020406080a0c0e10121416181a1c1e20222426282a2c2e303232323232020202020406080a0c0e10121416181a1c1e20222426282a2c2e30323436383a3a3a3a020202020202020202020406080a0c0e10121416181a1c1e20222426282a2c2e2e2e02020406080a0c0e10121416181a1c1e20222426282a2c2e30323436383a3c3e3e020406080a0c0e10121416181a1c1e20222426282a2c2e30323436383a3c3e403139313d3535353f3738353c373a3740393d393f3b3c3b403d3f3d403f404032382e382e2c2a322827222720211c25333630342e2d2a2d33343031333332382e382e2c2a322827222720211e29393a343832312e333b3a36393c32382e382e2c2a32282722272023222d373630342e2d2c333734323732382e382e2c2a3228272227222526313f3c363a3433363d423f3f32382e382e2c2a3228272227242528333b3630343031343b3d3d32382e382e2c2a322827242b2a292e3940393339353639404132382e382e2c2a322829262f2e2d323d4138343c3a3b3e4532382e382e2c2a322a2b2a3332313641483f3d4543444732382e382e2c2a322a292a333231364143434145444232382e382e2c2a36302f303938373c47494844464532382e382e2c2e3a3433343d3c3b404b4946424632382e38303034403a393a4342414651504b4932382e38302e323e38373841403f444f4b493238303e38383c484241424b4a494e5954323a34423c3c404c4645464f4e4d525d4955495b4f4e4f5e53524f595553564a54465648454453514f4a52514e4a5446564845465755514c56564a54465648474a5b554f4c584a5446564a494e5f5a54534a5446564c4b506159564a54485c525156675e4a564c6056555a6b5563556a5d5b5e566252675d5a5662546b605664586f5b6a5c5c6b5e
private def r256 : ℕ := 0x20202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202040606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020406080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020406080a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020406080a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020406080a0c0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020406080a0c0e10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101002020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020406080a0c0e1012121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212120202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020406080a0c0e10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020406080a0c0e10121414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414140202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020406080a0c0e1012141616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020406080a0c0e10121416181a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a0202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020406080a0c0e10121416161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161602020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020406080a0c0e10121416181a1c1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020406080a0c0e10121416181a1c1e202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020200202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020406080a0c0e10121416181a1c1e202222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222220202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020406080a0c0e10121416181a1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c0202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020406080a0c0e10121416181a1c1e2022222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020406080a0c0e10121416181a1c1e2020202020202020202020202020202020202020202020202020202020202020202020202020202020202020200202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020406080a0c0e10121416181a1c1e2022242628282828282828282828282828282828282828282828282828282828282828282828282828282828282828280202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020406080a0c0e10121416181a1c1e202222222222222222222222222222222222222222222222222222222222222222222222222222222222222202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020406080a0c0e10121416181a1c1e20222426282a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a020202020202020202020202020202020202020202020202020202020202020202020202020202020202020406080a0c0e10121416181a1c1e20222426282a2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c020202020202020202020202020202020202020202020202020202020202020202020202020202020406080a0c0e10121416181a1c1e20222426282a2c2e30323232323232323232323232323232323232323232323232323232323232323232323232323232320202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020406080a0c0e10121416181a1c1e2022242628282828282828282828282828282828282828282828282828282828282828282828282828282802020202020202020202020202020202020202020202020202020202020202020202020202020202020406080a0c0e10121416181a1c1e20222426282a2c2e3030303030303030303030303030303030303030303030303030303030303030303030303030020202020202020202020202020202020202020202020202020202020202020202020202020202020406080a0c0e10121416181a1c1e20222426282a2c2e30323232323232323232323232323232323232323232323232323232323232323232323232320202020202020202020202020202020202020202020202020202020202020202020202020406080a0c0e10121416181a1c1e20222426282a2c2e30323436383a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a0202020202020202020202020202020202020202020202020202020202020202020202020202020202020406080a0c0e10121416181a1c1e20222426282a2c2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e020202020202020202020202020202020202020202020202020202020202020202020406080a0c0e10121416181a1c1e20222426282a2c2e30323436383a3c3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e0202020202020202020202020202020202020202020202020202020202020202020406080a0c0e10121416181a1c1e20222426282a2c2e30323436383a3c3e40404040404040404040404040404040404040404040404040404040404040404002020202020202020202020202020202020202020202020202020202020202020406080a0c0e10121416181a1c1e20222426282a2c2e30323436383a3c3e4042424242424242424242424242424242424242424242424242424242424242420202020202020202020202020202020202020202020202020202020202020202020202020202020406080a0c0e10121416181a1c1e20222426282a2c2e303234343434343434343434343434343434343434343434343434343434343434020202020202020202020202020202020202020202020202020202020202020202020406080a0c0e10121416181a1c1e20222426282a2c2e30323436383a3c3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e020202020202020202020202020202020202020202020202020202020202020202020202020406080a0c0e10121416181a1c1e20222426282a2c2e3032343638383838383838383838383838383838383838383838383838383838380202020202020202020202020202020202020202020202020202020202020406080a0c0e10121416181a1c1e20222426282a2c2e30323436383a3c3e404244464646464646464646464646464646464646464646464646464646460202020202020202020202020202020202020202020202020202020202020202020202020406080a0c0e10121416181a1c1e20222426282a2c2e30323436383a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a02020202020202020202020202020202020202020202020202020202020202020406080a0c0e10121416181a1c1e20222426282a2c2e30323436383a3c3e40424242424242424242424242424242424242424242424242424202020202020202020202020202020202020202020202020202020202020202020406080a0c0e10121416181a1c1e20222426282a2c2e30323436383a3c3e4042424242424242424242424242424242424242424242424242020202020202020202020202020202020202020202020202020406080a0c0e10121416181a1c1e20222426282a2c2e30323436383a3c3e40424446484a4c4e5050505050505050505050505050505050505050505050500202020202020202020202020202020202020202020202020202020202020202020406080a0c0e10121416181a1c1e20222426282a2c2e30323436383a3c3e40404040404040404040404040404040404040404040400202020202020202020202020202020202020202020202020202020406080a0c0e10121416181a1c1e20222426282a2c2e30323436383a3c3e40424446484a4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c0202020202020202020202020202020202020202020202020202020202020406080a0c0e10121416181a1c1e20222426282a2c2e30323436383a3c3e404244464646464646464646464646464646464646464646020202020202020202020202020202020202020202020406080a0c0e10121416181a1c1e20222426282a2c2e30323436383a3c3e40424446484a4c4e5052545656565656565656565656565656565656565656020202020202020202020202020202020202020202020202020202020202020406080a0c0e10121416181a1c1e20222426282a2c2e30323436383a3c3e4042444444444444444444444444444444444444440202020202020202020202020202020202020202020406080a0c0e10121416181a1c1e20222426282a2c2e30323436383a3c3e40424446484a4c4e505254565858585858585858585858585858585858580202020202020202020202020202020202020202020406080a0c0e10121416181a1c1e20222426282a2c2e30323436383a3c3e40424446484a4c4e505254565858585858585858585858585858585858020202020202020202020202020202020406080a0c0e10121416181a1c1e20222426282a2c2e30323436383a3c3e40424446484a4c4e50525456585a5c5e60626262626262626262626262626262620202020202020202020202020202020202020202020202020202020406080a0c0e10121416181a1c1e20222426282a2c2e30323436383a3c3e40424446484a4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c02020202020202020202020202020202020202020406080a0c0e10121416181a1c1e20222426282a2c2e30323436383a3c3e40424446484a4c4e50525456585a5a5a5a5a5a5a5a5a5a5a5a5a5a020202020202020202020202020202020202020202020202020406080a0c0e10121416181a1c1e20222426282a2c2e30323436383a3c3e40424446484a4c4e505050505050505050505050500202020202020202020202020202020406080a0c0e10121416181a1c1e20222426282a2c2e30323436383a3c3e40424446484a4c4e50525456585a5c5e60626464646464646464646464640202020202020202020202020202020202020202020202020406080a0c0e10121416181a1c1e20222426282a2c2e30323436383a3c3e40424446484a4c4e505252525252525252525252020202020202020202020202020202020406080a0c0e10121416181a1c1e20222426282a2c2e30323436383a3c3e40424446484a4c4e50525456585a5c5e60626262626262626262620202020202020202020202020202020406080a0c0e10121416181a1c1e20222426282a2c2e30323436383a3c3e40424446484a4c4e50525456585a5c5e606264646464646464646402020202020202020406080a0c0e10121416181a1c1e20222426282a2c2e30323436383a3c3e40424446484a4c4e50525456585a5c5e60626466686a6c6e7072727272727272720202020202020202020202020202020202020202020406080a0c0e10121416181a1c1e20222426282a2c2e30323436383a3c3e40424446484a4c4e5052545658585858585858020202020202020202020202020406080a0c0e10121416181a1c1e20222426282a2c2e30323436383a3c3e40424446484a4c4e50525456585a5c5e606264666868686868680202020202020202020202020406080a0c0e10121416181a1c1e20222426282a2c2e30323436383a3c3e40424446484a4c4e50525456585a5c5e60626466686a6a6a6a6a020202020406080a0c0e10121416181a1c1e20222426282a2c2e30323436383a3c3e40424446484a4c4e50525456585a5c5e60626466686a6c6e70727476787a7a7a7a0202020202020202020202020202020202020406080a0c0e10121416181a1c1e20222426282a2c2e30323436383a3c3e40424446484a4c4e50525456585a5c5e5e5e02020406080a0c0e10121416181a1c1e20222426282a2c2e30323436383a3c3e40424446484a4c4e50525456585a5c5e60626466686a6c6e70727476787a7c7e7e020406080a0c0e10121416181a1c1e20222426282a2c2e30323436383a3c3e40424446484a4c4e50525456585a5c5e60626466686a6c6e70727476787a7c7e80617161796967697d6d6b67756d6d6d7f6f706b746c6e6f7c71716f7a6f766f807179717d7575757f7778757c777a7780797d797f7b7c7b807d7f7d807f808062705e74625e5e705e5a546056545262504f484f4545444f42403c45383d3445636a606a605e5c645a59545952534e55636660645e5d5a5d63646061636362705e74625e5e705e5a546056545262504f484f4545444f42403c45383d36496d7268726866646c62615c615a5b565f71726c706a69666b73726e717462705e74625e5e705e5a546056545262504f484f4545444f42403c45383f3a4d676a606a605e5c645a5954595253505b676660645e5d5c636764626762705e74625e5e705e5a546056545262504f484f4545444f42403c453a413e5175766c766c6a6870666560655e5f606b7b787276706f72797e7b7b62705e74625e5e705e5a546056545262504f484f4545444f42403c453c4140536d6c626c62605e665c5b565b56575a656f6a64686465686f717162705e74625e5e705e5a546056545262504f484f4545444f42403e4942454659716e646e646260685e5d585d5a595e69726b656b67686b727362705e74625e5e705e5a546056545262504f484f4545444f4242404b46474a5d736e646e646260685e5d5861605f646f756c68706e6f727962705e74625e5e705e5a546056545262504f484f4545444f4444424d4a494e617f786e786e6c6a726867666f6e6d727d867d7b8381828562705e74625e5e705e5a546056545262504f484f4545444f4442404d4a474e61756c626c62605e665e5d5e6766656a757979777b7a7862705e74625e5e705e5a546056545262504f484f454544514a464653504b54677a6f656f6563616b6360616a69686d787c7b77797862705e74625e5e705e5a546056545262504f484f454546534e484a57544f586b796c626c6260606a6463646d6c6b707b7b78747862705e74625e5e705e5a546056545262504f484f47494a59544c505d5a555e7184756b756b696b777170717a79787d8889848262705e74625e5e705e5a546056545262504f484f4545485752484e5b58535c6f7b6a606a626266726c6b6c7574737883817f62705e74625e5e705e5a546056545262504f4a534d4d52615c525865625d6679867369756d6b6d797372737c7b7a7f8a8762705e74625e5e705e5a54605654526250514c55514f566560565c6966616a7d85706876707074807a797a838281869162705e74625e5e705e5a54605654526252534e5755515a69645a606d6a656e81907b75837d7d818d878687908f8e9362705e74625e5e705e5a546056545262524f4a51514d566560565c6966616a7d83837f87857f828b88828388888462705e74625e5e705e5a5460565452645653525959555e6d685e64716e6972858d8c868c888081888588888b8962705e74625e5e705e5a5460565454665651525959555e6d685e64716e69728587847e84807879828184828562705e74625e5e705e5a546056565a6e605b5c63635f687772686e7b78737c8f95908a908c84879291908c62705e74625e5e705e5a54605854586a5c57585f5f5b64736e646a77746f788b8b847e84807a7d8a898962705e74625e5e705e5a54605c5860746661626969656e7d786e74817e798295948b858b878386939262705e74625e5e705e5a5464605c64786a65666d6d6972817c727885827d8699958a848c8c888b9862705e74625e5e70605e5c6c68646c80726d6e7575717a89847a808d8a858ea1a0938f9999959862705e74625e5e70605a5866605c64786a65666d6d6972817c727885827d8699938f8d93948d62705e74625e5e72625e5e6e6a666e82746f707777737c8b867c828f8c8790a39d9894989962705e74625e6074666262726e6a72867873747b7b77808f8a808693908b94a79d96929862705e746462687e706c6c7c78747c90827d7e8585818a99948a909d9a959eb1a89f9d62705e7464606478686262726e6a72867873747b7b77808f8a808693908b94a79b956270607a6c6a708678747484807c84988a85868d8d8992a19c9298a5a29da6b9ac6272647e706e748a7c7878888480889c8e898a91918d96a5a0969ca9a6a1aabd91a991b59d999dbba39e99aea3a0a3bea7a49faaa49fa5b7ada3a5b3ada7ae92a88eb0969092ae948d86998c8788a3a19d969f979094a4a39898a4a19a92a88eb0969092ae948d86998c878aa7a7a19aa39b9498aaab9e9eacaa92a88eb0969092ae948d86998c898eaba59d969f979096aaa7989aaa92a88eb0969092ae948d86998e8b92afada39ca59d96a0b4b2a3a792a88eb0969092ae948d8699908b94b1a99d969f99949eb2ada192a88eb0969092ae948d889d968f9ab7aea099a49e99a3b7b192a88eb0969092ae948f8aa19a939ebbaf9f9aa7a39ea8bc92a88eb0969092ae96918ea59e97a2bfb6a6a3b0aca7b192a88eb0969092ae968f8ea59e97a2bfb1aaa7b0ada592a88eb0969092b29c9594aba49da8c5b7afaab1ae92a88eb0969096b6a09998afa8a1acc9b7ada8b192a88eb098949cbca69f9eb5aea7b2cfbeb2af92a88eb098929abaa49d9cb3aca5b0cdb9b092a890b6a09ca4c4aea7a6bdb6afbad7c292aa94baa4a0a8c8b2abaac1bab3bedba9c5a9d3b7b2b7dabfb8b3cbc1b9c2aac4a6ceb0a9accfbdb5aec4bdb4aac4a6ceb0a9aed3c1b7b0c8c2aac4a6ceb0abb2d7c1b5b0caaac4a6ceb2adb6dbc6bab7aac4a6ceb4afb8ddc5bcaac4a8d4bab5bee3caaac6acd8beb9c2e7b5d3b5e2c5bfc6b6d2b2dfc5beb6d2b4e3c8b6d4b8e7bbdabcbcdbbe

private def rData (B : ℕ) : ℕ :=
  if B == 256 then r256 else if B == 128 then r128 else if B == 64 then r64
  else if B == 32 then r32 else if B == 16 then r16 else if B == 8 then r8 else r4

private def slot (i h : ℕ) : ℕ := (i*(i-1))/2 + h

def ta (n : ℕ) : ℕ := (aData >>> (9*(n/2))) % 512

def tp (n : ℕ) : ℕ := (pData >>> (9*(n/2))) % 512

def tu (h n : ℕ) : ℕ :=
  if n < 2*h+2 then 0 else (uData >>> (9*slot (n/2) h)) % 512

def tr (h B z : ℕ) : ℕ :=
  if z=0 then B-2*h-1 else if B ≤ z+2*h then 0 else
  (rData B >>> (8*slot (z/2+h) h)) % 256

def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => allBelow f n && f n

lemma allBelow_spec {f : ℕ → Bool} {n : ℕ} (h : allBelow f n = true) :
    ∀ i < n, f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [allBelow, Bool.and_eq_true] at h
    intro i hi
    by_cases he : i=n
    · exact he.symm ▸ h.2
    · exact ih h.1 i (by omega)

structure TableBounds (A P : ℕ → ℕ) (U : ℕ → ℕ → ℕ) (R : ℕ → ℕ → ℕ → ℕ) : Prop where
  a : ∀ n : ℕ, 2 ≤ n → n ≤ 256 → n%2 = 0 → ta n ≤ A n
  p : ∀ n : ℕ, 2 ≤ n → n ≤ 256 → n%2 = 0 → tp n ≤ P n
  u : ∀ h n : ℕ, 2*h+2 ≤ n → n ≤ 256 → n%2 = 0 → tu h n ≤ U h n
  r : ∀ h z : ℕ, 2 ≤ z → z%2 = 0 → z+2*h < 256 → tr h 256 z ≤ R h 256 z

end OMA.Hex334.ArrayCert

namespace OMA.Hex334.ArrayCert

def aRhs (B r : ℕ) : ℕ := 2*ta r + (tu 0 (B-r+2) - 2)

def pRhs (B r : ℕ) : ℕ :=
  if r=B then B+r else 2*tp r + (tr 0 B r - 1)

def uRhs (h B r : ℕ) : ℕ :=
  if h=2 ∧ B+r=14 then 8 else if r=B then B+r-2*h else
    max 2 (if r+2*h ≤ B then 2*tp r + tu (h+1) (B-r)
      else 2*(tp r - (r+2*h-B)))

def rRhs (h B z : ℕ) : ℕ :=
  max 2 (if B ≤ z+2*h then ta (B+B-2*h-z) - (B-z)
    else tr h B z + tp (B-z) +
      (if z+2*h+2 ≤ B then tr (h+1) B (B-2*h-2-z) - 1 else 0))

def checkRows (B r : ℕ) : Bool :=
  decide (ta (B+r) ≤ aRhs B r) &&
  decide (tp (B+r) ≤ pRhs B r) &&
  allBelow (fun h => decide (tu h (B+r) ≤ uRhs h B r)) ((B+r)/2)

def checkCols (B i : ℕ) : Bool :=
  allBelow (fun h =>
    let z := 2*(i+1)-2*h
    decide (tr h (B+B) z ≤ rRhs h B z)) (i+1)

def checkStage (k : ℕ) : Bool :=
  let B := 2^(k+1)
  allBelow (fun i => checkRows B (2*(i+1))) (B/2) &&
  allBelow (fun i => checkCols B i) (B-1)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem checkAll : allBelow checkStage 7 = true := by decide +kernel

end OMA.Hex334.ArrayCert

namespace OMA.Hex334.ArrayCert

variable {A P : ℕ → ℕ} {U : ℕ → ℕ → ℕ} {R : ℕ → ℕ → ℕ → ℕ}

lemma rows_ok {j r : ℕ} (hj : j < 7) (hr : 2 ≤ r) (hb : r ≤ 2^(j+1)) (he : r%2=0) :
    let B := 2^(j+1)
    ta (B+r) ≤ aRhs B r ∧ tp (B+r) ≤ pRhs B r ∧
    ∀ h : ℕ, 2*h+2 ≤ B+r → tu h (B+r) ≤ uRhs h B r := by
  have h := allBelow_spec checkAll _ hj
  simp only [checkStage, Bool.and_eq_true] at h
  have q := allBelow_spec h.1 (r/2-1) (by omega)
  rw [show 2*(r/2-1+1) = r by omega] at q
  simp only [checkRows, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at q
  exact ⟨q.1, q.2.1, fun i hi => of_decide_eq_true (allBelow_spec q.2.2 i (by omega))⟩

lemma cols_ok {j h z : ℕ} (hj : j < 7) (hz : 2 ≤ z) (he : z%2=0)
    (hb : z+2*h < 2^(j+1)+2^(j+1)) :
    tr h (2^(j+1)+2^(j+1)) z ≤ rRhs h (2^(j+1)) z := by
  have v := allBelow_spec checkAll _ hj
  simp only [checkStage, Bool.and_eq_true] at v
  have q := allBelow_spec v.2 (z/2+h-1) (by omega)
  unfold checkCols at q
  have hh := allBelow_spec q h (by omega)
  dsimp only at hh
  rw [show 2*(z/2+h-1+1)-2*h=z by omega] at hh
  exact of_decide_eq_true hh

structure Stage (A P : ℕ → ℕ) (U : ℕ → ℕ → ℕ) (R : ℕ → ℕ → ℕ → ℕ) (B : ℕ) : Prop where
  a : ∀ n : ℕ, 2 ≤ n → n ≤ B → n%2=0 → ta n ≤ A n
  p : ∀ n : ℕ, 2 ≤ n → n ≤ B → n%2=0 → tp n ≤ P n
  u : ∀ h n : ℕ, 2*h+2 ≤ n → n ≤ B → n%2=0 → tu h n ≤ U h n
  r : ∀ h z : ℕ, z%2=0 → z+2*h < B → tr h B z ≤ R h B z

lemma first_stage (c : Counts A P U R) : Stage A P U R 2 := by
  constructor
  · intro n hn hb _
    rw [show n=2 by omega]
    exact le_trans (show ta 2 ≤ 2 by decide +kernel) (c.a2 0)
  · intro n hn hb _
    rw [show n=2 by omega]
    exact le_trans (show tp 2 ≤ 2 by decide +kernel) (c.pPow 1).ge
  · intro h n hn hb _
    rw [show n=2 by omega, show h=0 by omega]
    exact le_trans (show tu 0 2 ≤ 2 by decide +kernel) (c.uEnds 0 2 le_rfl)
  · intro h z he hb
    rw [show z=0 by omega]
    have eq : R h 2 0 = 2-2*h-1 := c.rAxis h 1
    rw [eq]
    simp [tr]

lemma odd_free (j : ℕ) : (2^(j+1))%2=0 := by
  rw [pow_succ]
  omega

lemma next_a (c : Counts A P U R) {j B : ℕ} (hj : j < 7) (hp : B=2^(j+1))
    (s : Stage A P U R B) {n : ℕ} (hn : 2 ≤ n) (hb : n ≤ B+B) (he : n%2=0) :
    ta n ≤ A n := by
  by_cases h0 : n ≤ B
  · exact s.a n hn h0 he
  have hB : B%2=0 := hp.symm ▸ odd_free j
  let r := n-B
  have hr : 2 ≤ r := by unfold r; omega
  have hrB : r ≤ B := by unfold r; omega
  have hre : r%2=0 := by unfold r; omega
  have eq : n=B+r := by unfold r; omega
  have hc := (rows_ok hj hr (by omega) hre).1
  rw [← hp, aRhs] at hc
  have ha := c.aStep (j+1) r hr (by omega)
  rw [← hp] at ha
  have a' := s.a r hr hrB hre
  have u' := s.u 0 (B-r+2) (by omega) (by omega) (by omega)
  rw [eq]
  omega

lemma next_p (c : Counts A P U R) {j B : ℕ} (hj : j < 7) (hp : B=2^(j+1))
    (s : Stage A P U R B) {n : ℕ} (hn : 2 ≤ n) (hb : n ≤ B+B) (he : n%2=0) :
    tp n ≤ P n := by
  by_cases h0 : n ≤ B
  · exact s.p n hn h0 he
  have hB : B%2=0 := hp.symm ▸ odd_free j
  let r := n-B
  have hr : 2 ≤ r := by unfold r; omega
  have hrB : r ≤ B := by unfold r; omega
  have hre : r%2=0 := by unfold r; omega
  have eq : n=B+r := by unfold r; omega
  have hc := (rows_ok hj hr (by omega) hre).2.1
  rw [← hp, pRhs] at hc
  rw [eq]
  split at hc
  · have hq := c.pPow (j+1+1)
    rw [show 2^(j+1+1)=B+r by rw [pow_succ]; omega] at hq
    exact hc.trans hq.ge
  · have hq := c.pStep (j+1) r (by omega) (by omega)
    rw [← hp] at hq
    have p' := s.p r hr hrB hre
    have r' := s.r 0 r hre (by omega)
    omega

end OMA.Hex334.ArrayCert

namespace OMA.Hex334.ArrayCert
variable {A P : ℕ → ℕ} {U : ℕ → ℕ → ℕ} {R : ℕ → ℕ → ℕ → ℕ}

lemma next_u (c : Counts A P U R) {j B : ℕ} (hj : j < 7) (hp : B=2^(j+1))
    (s : Stage A P U R B) {h n : ℕ} (hn : 2*h+2 ≤ n) (hb : n ≤ B+B) (he : n%2=0) :
    tu h n ≤ U h n := by
  by_cases h0 : n ≤ B
  · exact s.u h n hn h0 he
  have hB : B%2=0 := hp.symm ▸ odd_free j
  let r := n-B
  have hr : 2 ≤ r := by unfold r; omega
  have hrB : r ≤ B := by unfold r; omega
  have hre : r%2=0 := by unfold r; omega
  have eq : n=B+r := by unfold r; omega
  have hc := (rows_ok hj hr (by omega) hre).2.2 h (by omega)
  rw [← hp, uRhs] at hc
  rw [eq]
  apply le_trans hc
  by_cases hs : h=2 ∧ B+r=14
  · rw [if_pos hs, hs.1, hs.2]
    exact c.u14
  rw [if_neg hs]
  split
  · have hpow : 2^(j+1+1)=B+r := by rw [pow_succ]; omega
    have hq := c.uPow h (j+1+1) (by omega)
    rw [hpow] at hq
    exact hq.ge
  · apply max_le (c.uEnds h _ (by omega))
    have p' := s.p r hr hrB hre
    split
    · have hq := c.uSmall h (j+1) r (by omega) (by omega)
      rw [← hp] at hq
      have u' : tu (h+1) (B-r) ≤ U (h+1) (B-r) := by
        by_cases hm : 2*(h+1)+2 ≤ B-r
        · exact s.u _ _ hm (by omega) (by omega)
        · rw [tu, if_pos (show B-r < 2*(h+1)+2 by omega)]
          omega
      omega
    · have hq := c.uLarge h (j+1) r (by omega) (by omega) (by omega)
      rw [← hp] at hq
      omega

lemma next_r (c : Counts A P U R) {j B : ℕ} (hj : j < 7) (hp : B=2^(j+1))
    (s : Stage A P U R B) {h z : ℕ} (he : z%2=0) (hb : z+2*h < B+B) :
    tr h (B+B) z ≤ R h (B+B) z := by
  have hpow : 2^(j+1+1)=B+B := by rw [pow_succ]; omega
  by_cases h0 : z=0
  · have hh := c.rAxis h (j+1+1)
    rw [hpow] at hh
    rw [h0, hh]
    simp [tr]
  have hz : 2 ≤ z := by omega
  have hB : B%2=0 := hp.symm ▸ odd_free j
  have hc := cols_ok (h:=h) hj hz he (by omega)
  rw [← hp, rRhs] at hc
  apply le_trans hc
  apply max_le
  · have hq := c.rEnds h (j+1+1) z (by omega)
    rw [hpow] at hq
    omega
  split
  · have hq := c.rHigh h (j+1) z (by omega) (by omega) (by omega)
    rw [hpow, ← hp] at hq
    have a' := s.a (B+B-2*h-z) (by omega) (by omega) (by omega)
    omega
  · have hq := c.rLow h (j+1) z (by omega) (by omega)
    rw [hpow, ← hp] at hq
    have p' := s.p (B-z) (by omega) (by omega) (by omega)
    have r' := s.r h z he (by omega)
    by_cases hw : z+2*h+2 ≤ B
    · rw [if_pos hw] at hq ⊢
      have v := s.r (h+1) (B-2*h-2-z) (by omega) (by omega)
      omega
    · rw [if_neg hw] at hq ⊢
      omega

lemma all_stages (c : Counts A P U R) (j : ℕ) (hj : j ≤ 7) :
    Stage A P U R (2^(j+1)) := by
  induction j with
  | zero => exact first_stage c
  | succ j ih =>
    rw [pow_succ _ (j+1), Nat.mul_two]
    specialize ih (by omega)
    exact ⟨fun _ => next_a c hj rfl ih, fun _ => next_p c hj rfl ih,
      fun _ _ => next_u c hj rfl ih, fun _ _ => next_r c hj rfl ih⟩

theorem tableBounds (c : Counts A P U R) : TableBounds A P U R := by
  have t : Stage A P U R 256 := all_stages c 7 le_rfl
  exact ⟨t.a,t.p,t.u,fun h z _ => t.r h z⟩

end OMA.Hex334.ArrayCert

namespace OMA.Hex334.ArrayCert

private def testA (n : ℕ) : Bool :=
  decide (23*n+18 ≤ 32*ta n ∧
    (4 ≤ n → 23*n+36 ≤ 32*ta n) ∧
    (28 ≤ n → 23*n+60 ≤ 32*ta n) ∧
    (n%8 = 0 → 23*n+72 ≤ 32*ta n ∧ (16 ≤ n → 23*n+104 ≤ 32*ta n)) ∧
    (n%16 = 0 → 23*n+144 ≤ 32*ta n ∧ (32 ≤ n → 23*n+176 ≤ 32*ta n)) ∧
    (n ≤ 28 → 11*n ≤ 14*ta n))

private def testP (n : ℕ) : Bool :=
  decide (23*n ≤ 32*tp n+6 ∧ (114 ≤ n → 23*n+106 ≤ 32*tp n) ∧
    (144 ≤ n → 23*n+186 ≤ 32*tp n))

private def testU0 (n : ℕ) : Bool :=
  decide (23*n ≤ 32*tu 0 n + 158 ∧ (n%16 ≠ 2 → 23*n ≤ 32*tu 0 n + 86) ∧
    (n%8 ≠ 2 → 23*n ≤ 32*tu 0 n + 42) ∧ (232 ≤ n → 23*n+24 ≤ 32*tu 0 n))

private def testMP (r : ℕ) : Bool :=
  decide (23*128+128 ≤ 32*(tp r + tp (128-r)))

private def testMU (r : ℕ) : Bool :=
  decide (23*(256+r)+24 ≤ 32*(2*tp r + tu 1 (256-r)))

private def testU (n h : ℕ) : Bool :=
  decide (23*n ≤ 32*tu h n + 128*h + 78)

private def testJ (z h : ℕ) : Bool :=
  decide (23*256+224 ≤ 32*(tp (z+2*h)+tr h 256 z)+64*h)

private theorem certA : allBelow (fun i => testA (2*i+2)) 128 = true := by decide +kernel
private theorem certP : allBelow (fun i => testP (2*i+2)) 128 = true := by decide +kernel
private theorem certU0 : allBelow (fun i => testU0 (2*i+2)) 128 = true := by decide +kernel
private theorem certMP : allBelow (fun i => testMP (2*i+2)) 63 = true := by decide +kernel
private theorem certMU : allBelow (fun i => testMU (2*i+2)) 63 = true := by decide +kernel

private theorem certU :
    allBelow (fun i => allBelow (fun j => testU (2*i+2) (j+1)) i) 128 = true := by
  decide +kernel

private theorem certJ :
    allBelow (fun i => allBelow (testJ (2*i+2)) (127-i)) 127 = true := by
  decide +kernel

private theorem evenIndex {n : ℕ} (h : 2 ≤ n) (ev : n%2 = 0) :
    ∃ i : ℕ, n = 2*i+2 := ⟨n/2-1, by omega⟩

/-- The table itself satisfies all seven finite collections of inequalities. -/
theorem certifiedEntries : FiniteBounds ta tp tu tr := by
  constructor
  · intro n hn hu ev
    obtain ⟨i, rfl⟩ := evenIndex hn ev
    exact of_decide_eq_true (allBelow_spec certA i (by omega))
  · intro n hn hu ev
    obtain ⟨i, rfl⟩ := evenIndex hn ev
    exact of_decide_eq_true (allBelow_spec certP i (by omega))
  · intro h n hpos hn hu ev
    obtain ⟨i, rfl⟩ := evenIndex (by omega) ev
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, h = j+1 := ⟨h-1, by omega⟩
    have row : allBelow (fun j => testU (2*i+2) (j+1)) i = true := allBelow_spec certU i (by omega)
    exact of_decide_eq_true (allBelow_spec row j (by omega))
  · intro n hn hu ev
    obtain ⟨i, rfl⟩ := evenIndex hn ev
    exact of_decide_eq_true (allBelow_spec certU0 i (by omega))
  · intro h z hz ev hu
    obtain ⟨i, rfl⟩ := evenIndex hz ev
    have row : allBelow (testJ (2*i+2)) (127-i) = true := allBelow_spec certJ i (by omega)
    exact of_decide_eq_true (allBelow_spec row h (by omega))
  · intro r hr hu ev
    obtain ⟨i, rfl⟩ := evenIndex hr ev
    exact of_decide_eq_true (allBelow_spec certMP i (by omega))
  · intro r hr hu ev
    obtain ⟨i, rfl⟩ := evenIndex hr ev
    exact of_decide_eq_true (allBelow_spec certMU i (by omega))

/-- Each tested inequality is monotone in its counts. No equality with a computed entry is needed. -/
theorem finiteOfTable {A P : ℕ → ℕ} {U : ℕ → ℕ → ℕ} {R : ℕ → ℕ → ℕ → ℕ}
    (t : TableBounds A P U R) : FiniteBounds A P U R := by
  have cert := certifiedEntries
  constructor
  · intro n hn hu ev
    have ha := t.a n hn hu ev
    obtain ⟨b0,b4,b28,b8,b16,s⟩ := cert.a n hn hu ev
    refine ⟨by omega, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · specialize b4 h
      omega
    · specialize b28 h
      omega
    · obtain ⟨p,q⟩ := b8 h
      exact ⟨by omega, fun hh => by specialize q hh; omega⟩
    · obtain ⟨p,q⟩ := b16 h
      exact ⟨by omega, fun hh => by specialize q hh; omega⟩
    · specialize s h
      omega
  · intro n hn hu ev
    have hp := t.p n hn hu ev
    obtain ⟨lo,mid,hi⟩ := cert.p n hn hu ev
    exact ⟨by omega, fun h => by specialize mid h; omega, fun h => by specialize hi h; omega⟩
  · intro h n hh hn hu ev
    have ht := t.u h n hn hu ev
    have he := cert.u h n hh hn hu ev
    omega
  · intro n hn hu ev
    have ht := t.u 0 n (by omega) hu ev
    obtain ⟨lo,m16,m8,hi⟩ := cert.u0 n hn hu ev
    refine ⟨by omega, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · specialize m16 h
      omega
    · specialize m8 h
      omega
    · specialize hi h
      omega
  · intro h z hz ev hu
    have hj := cert.j h z hz ev hu
    have hp := t.p (z+2*h) (by omega) (by omega) (by omega)
    have hr := t.r h z hz ev hu
    omega
  · intro r hr hu ev
    have he := cert.midPair r hr hu ev
    have hp := t.p r hr (by omega) ev
    have hq := t.p (128-r) (by omega) (by omega) (by omega)
    omega
  · intro r hr hu ev
    have he := cert.midU r hr hu ev
    have hp := t.p r hr (by omega) ev
    have ht := t.u 1 (256-r) (by omega) (by omega) (by omega)
    omega

end OMA.Hex334.ArrayCert

/-! # Bounds for all odd and even lengths

Pair the vertical piece starting at z in the triangle of half-width correction
h with the ordinary column of length z + 2h. A lower split preserves the
pairing in both children. At least one child is high, where a complete row
replaces a recursive column. This pays for the sites lost along the cuts.

For even lengths the accounting uses 32 times each count minus 23 times
the length, and a height correction. Rows divisible by 8 or 16 carry larger
minimum surpluses to compensate for the smallest diagonal pieces.
-/
namespace OMA.Hex334.Numeric
variable {A P : ℕ → ℕ} {U : ℕ → ℕ → ℕ} {R : ℕ → ℕ → ℕ → ℕ}

/-- Each row of length > 1 can be split into a power of two and a nonempty remainder. -/
theorem split {m : ℕ} (hm : 1 < m) :
    ∃ k r : ℕ, m = 2^k+r ∧ 1 ≤ r ∧ r ≤ 2^k := by
  obtain ⟨k, le, lt⟩ := exists_nat_pow_near (x := m-1) (y := (2 : ℕ)) (by omega) (by decide)
  rw [pow_succ] at lt
  exact ⟨k, m-2^k, by omega, by omega, by omega⟩

theorem gap {j k : ℕ} (h : (2 : ℕ)^j < 2^k) : 2*2^j ≤ (2 : ℕ)^k := by
  by_cases hj : k ≤ j
  · exact False.elim <| h.not_ge (Nat.pow_le_pow_right (by decide) hj)
  have aux := Nat.pow_le_pow_right (n := 2) (by decide) (show j+1 ≤ k by omega)
  rw [pow_succ] at aux
  omega

theorem powEven {k : ℕ} (h : 2 ≤ (2 : ℕ)^k) : 2^k % 2 = 0 := by
  cases k with
  | zero => norm_num at h
  | succ j => rw [pow_succ]; omega

theorem pMinus (c : Counts A P U R) {k : ℕ} (hk : 2 ≤ (2 : ℕ)^k) :
    2^k ≤ 2*P (2^k-1) := by
  induction k with
  | zero => norm_num at hk
  | succ k ih =>
    by_cases h : 2 ≤ (2 : ℕ)^k
    · have v := c.pStep k (2^k-1) (by omega) (by omega)
      rw [show (2 : ℕ)^k + (2^k-1) = 2^(k+1)-1 by rw [pow_succ]; omega] at v
      have eq : (2 : ℕ)^(k+1) = 2^k * 2 := pow_succ _ _
      specialize ih h
      omega
    · have e : (2 : ℕ)^(k+1) = 2 := by rw [pow_succ] at hk ⊢; omega
      have v := c.pPow 0
      rw [e]
      norm_num at v ⊢
      omega

theorem rOne (c : Counts A P U R) (k : ℕ) : 2^k ≤ 2*R 0 (2^k) 1 + 2 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    by_cases h : 2 ≤ (2 : ℕ)^k
    · have v := c.rLow 0 k 1 (by decide) (by omega)
      have p := pMinus c h
      have eq : (2 : ℕ)^(k+1) = 2^k * 2 := pow_succ _ _
      omega
    · rw [pow_succ]
      omega

theorem pPlus (c : Counts A P U R) {k : ℕ} (hk : 2 ≤ (2 : ℕ)^k) :
    2^k ≤ 2*P (2^k+1) := by
  have v := c.pStep k 1 (by decide) hk
  have p := rOne c k
  have m : P 1 = 1 := c.pPow 0
  omega

/-- On either side of an exceptional odd row, the complementary column is long. -/
theorem pGap (c : Counts A P U R) {j k : ℕ}
    (hj : 2 ≤ (2 : ℕ)^j) (h : 2^j < (2 : ℕ)^k) :
    2^k ≤ 4*P (2^k-2^j-1) ∧ 2^k ≤ 4*P (2^k-2^j+1) := by
  induction k with
  | zero => norm_num at h
  | succ k ih =>
    have d := gap h
    have eq : (2 : ℕ)^(k+1) = 2^k * 2 := pow_succ _ _
    by_cases e : (2 : ℕ)^j = 2^k
    · rw [show (2 : ℕ)^(k+1)-2^j = 2^j by omega]
      have pm := pMinus c hj
      have pp := pPlus c hj
      omega
    · have hjk : (2 : ℕ)^j < 2^k := by omega
      have d' := gap hjk
      specialize ih hjk
      have pm := c.pStep k (2^k-2^j-1) (by omega) (by omega)
      have pp := c.pStep k (2^k-2^j+1) (by omega) (by omega)
      rw [show (2 : ℕ)^k+(2^k-2^j-1) = 2^(k+1)-2^j-1 by omega] at pm
      rw [show (2 : ℕ)^k+(2^k-2^j+1) = 2^(k+1)-2^j+1 by omega] at pp
      omega

theorem uExceptional (c : Counts A P U R) {j k : ℕ}
    (hj : 2 ≤ (2 : ℕ)^j) (h : 2^j < (2 : ℕ)^k) :
    2^k+2^j ≤ 6*U 0 (2^k-2^j+1) := by
  cases k with
  | zero => norm_num at h
  | succ k =>
    have d := gap h
    have eq : (2 : ℕ)^(k+1) = 2^k * 2 := pow_succ _ _
    by_cases e : (2 : ℕ)^j = 2^k
    · rw [show (2 : ℕ)^(k+1)-2^j+1 = 2^j+1 by omega]
      by_cases t : (2 : ℕ)^j ≤ 4
      · have v := c.uEnds 0 (2^j+1) (by omega)
        omega
      cases j with
      | zero => norm_num at hj
      | succ j =>
        have eq' : (2 : ℕ)^(j+1) = 2^j * 2 := pow_succ _ _
        have v := c.uSmall 0 (j+1) 1 (by decide) (by omega)
        norm_num only [Nat.zero_add] at v
        have w := c.uLarge 1 j (2^j-1) (by omega) (by omega) (by omega)
        rw [show (2 : ℕ)^j+(2^j-1) = 2^(j+1)-1 by omega] at w
        have m : P 1 = 1 := c.pPow 0
        have p := pMinus c (k := j) (by omega)
        omega
    · have hjk : (2 : ℕ)^j < 2^k := by omega
      have d' := gap hjk
      have p := (pGap c hj hjk).2
      have v := c.uSmall 0 k (2^k-2^j+1) (by omega) (by omega)
      rw [show (2 : ℕ)^k+(2^k-2^j+1) = 2^(k+1)-2^j+1 by omega] at v
      omega

end OMA.Hex334.Numeric

namespace OMA.Hex334.Numeric
variable {A P : ℕ → ℕ} {U : ℕ → ℕ → ℕ} {R : ℕ → ℕ → ℕ → ℕ}

/-- The exceptional odd rows have value two.  Pairing each such row with its
complementary column allows us to propagate the estimate past these exceptions. -/
structure OddGood (A P : ℕ → ℕ) (U : ℕ → ℕ → ℕ) (R : ℕ → ℕ → ℕ → ℕ) (N : ℕ) : Prop where
  p : N % 2 = 1 → N+5 ≤ 6*P N ∧ (5 ≤ N → N+13 ≤ 6*P N)
  a : 1 < N → N % 2 = 1 → (∀ j : ℕ, 1 ≤ j → N ≠ 2^j+1) → N+11 ≤ 6*A N
  u : N % 2 = 1 → ∀ h, N ≤ 6*U h N + 24*h + 1
  pair : ∀ k, N = 2^k → 4 ≤ N → ∀ h z : ℕ, z % 2 = 1 → z+2*h < N →
    N+14 ≤ 6*(P (z+2*h) + R h N z) + 12*h

theorem pairHigh (c : Counts A P U R) {k : ℕ}
    (prev : ∀ t < 2^(k+1), OddGood A P U R t) (h z : ℕ)
    (hz : z%2 = 1) (low : 2^k ≤ z+2*h) (high : z+2*h < 2^(k+1))
    (size : 4 ≤ (2 : ℕ)^(k+1)) :
    let b : ℕ := 2^(k+1)
    b + 14 ≤ 6*(P (z+2*h) + R h b z) + 6*(2^k-z) ∧
    (8 ≤ b → b + 18 ≤ 6*(P (z+2*h) + R h b z) + 6*(2^k-z)) := by
  let b : ℕ := 2^(k+1)
  have eq : b = 2^k*2 := pow_succ _ _
  let n := b-2*h-z
  have hn : n%2 = 1 := by unfold n; dsimp [b] at *; omega
  have tn : z+2*h = b-n := by unfold n; change z+2*h < b at high; omega
  have r : A n - (2^k-z) ≤ R h b z := c.rHigh h k z (by omega) low high
  have p := (prev (z+2*h) high).p (by omega)
  have small : n ≤ 2^k := by unfold n; omega
  change b+14 ≤ 6*(P (z+2*h)+R h b z)+6*(2^k-z) ∧
    (8 ≤ b → b+18 ≤ 6*(P (z+2*h)+R h b z)+6*(2^k-z))
  by_cases one : n = 1
  · have pc : b ≤ 2*P (b-1) := pMinus c (k := k+1) (by omega)
    rw [← one, ← tn] at pc
    rw [one, c.a1] at r
    have rend := c.rEnds h (k+1) z (by omega)
    change min n 2 ≤ R h b z at rend
    omega
  by_cases ex : ∀ j : ℕ, 1 ≤ j → n ≠ 2^j+1
  · have a := (prev n (by change n < b; omega)).a (by omega) hn ex
    omega
  push Not at ex
  obtain ⟨j, hj, ej⟩ := ex
  have powj : 2 ≤ (2 : ℕ)^j := Nat.pow_le_pow_right (n := 2) (by decide) hj
  have pj : b ≤ 4*P (b-2^j-1) := (pGap c powj (k := k+1) (by change 2^j < b; omega)).1
  rw [show b-2^j-1 = z+2*h by omega] at pj
  have aj : 2 ≤ A n := by rw [ej]; exact c.a2 j
  omega

/-- The lower split pairs its two recursive columns with exactly the two P terms.
If one column still has a lower split then the other is a high column. -/
theorem pairOdd (c : Counts A P U R) {N : ℕ}
    (prev : ∀ t < N, OddGood A P U R t)
    (i : ℕ) (e : N = 2^i) (size : 4 ≤ N) (h z : ℕ)
    (hz : z%2 = 1) (high : z+2*h < N) :
    N+14 ≤ 6*(P (z+2*h) + R h N z) + 12*h := by
  subst N
  cases i with
  | zero => norm_num at size
  | succ k =>
    have eq : (2 : ℕ)^(k+1) = 2^k*2 := pow_succ _ _
    have ev := powEven (k := k) (by omega)
    by_cases top : 2^k ≤ z+2*h
    · have v := (pairHigh c prev h z hz top high size).1
      omega
    by_cases edge : z+2*h+2 > 2^k
    · have p := pMinus c (k := k) (by omega)
      rw [show (2 : ℕ)^k-1 = z+2*h by omega] at p
      have v := c.rEnds h (k+1) z (by omega)
      omega
    cases k with
    | zero => norm_num at ev
    | succ k =>
      let C : ℕ := 2^(k+1)
      let y := C-2*h-2-z
      have ec : C = 2^k*2 := pow_succ _ _
      have ec4 : 4 ≤ C := by change 4 ≤ (2 : ℕ)^(k+1); omega
      have hy : y%2 = 1 := by unfold y C; omega
      have ey : y+2*(h+1) = C-z := by unfold y C; omega
      have lt : z+2*h < C := by unfold C; omega
      have lty : y+2*(h+1) < C := by omega
      have sub : ∀ t < C, OddGood A P U R t := fun t ht => prev t (lt_trans ht (by unfold C; omega))
      have recs := c.rLow h (k+1) z (by omega) lt
      rw [if_pos (show z+2*h+2 ≤ (2 : ℕ)^(k+1) by omega)] at recs
      change R h C z + P (C-z) + (R (h+1) C y - 1) ≤ R h (2^(k+1+1)) z at recs
      have pair := (prev C (by unfold C; omega)).pair (k+1) rfl ec4
      rw [show (2 : ℕ)^(k+1+1)+14 = C*2+14 by unfold C; omega]
      by_cases first : 2^k ≤ z+2*h
      · have g := pairHigh c sub h z hz first lt ec4
        change C+14 ≤ 6*(P (z+2*h)+R h C z)+6*(2^k-z) ∧
          (8 ≤ C → C+18 ≤ 6*(P (z+2*h)+R h C z)+6*(2^k-z)) at g
        have big : 8 ≤ C := by
          by_cases h8 : 8 ≤ C
          · exact h8
          have : C ≤ 4 := by
            by_cases e : C ≤ 4
            · exact e
            have gap4 := gap (j := 2) (k := k+1) (by change 4 < C; omega)
            change 8 ≤ C at gap4
            omega
          omega
        have gg := g.2 big
        by_cases second : 2^k ≤ y+2*(h+1)
        · have j := (pairHigh c sub (h+1) y hy second lty ec4).2 big
          rw [ey] at j
          change C+18 ≤ 6*(P (C-z)+R (h+1) C y) + 6*(2^k-y) at j
          omega
        · have j := pair (h+1) y hy lty
          rw [ey] at j
          omega
      · have g := pair h z hz lt
        have second : 2^k ≤ y+2*(h+1) := by omega
        have j := (pairHigh c sub (h+1) y hy second lty ec4).1
        rw [ey] at j
        change C+14 ≤ 6*(P (C-z)+R (h+1) C y) + 6*(2^k-y) at j
        omega

end OMA.Hex334.Numeric

namespace OMA.Hex334.Numeric
variable {A P : ℕ → ℕ} {U : ℕ → ℕ → ℕ} {R : ℕ → ℕ → ℕ → ℕ}

theorem pOdd (c : Counts A P U R) {N : ℕ}
    (prev : ∀ t < N, OddGood A P U R t) (hn : N%2 = 1) :
    N+5 ≤ 6*P N ∧ (5 ≤ N → N+13 ≤ 6*P N) := by
  have p1 : P 1 = 1 := c.pPow 0
  by_cases small : N ≤ 3
  · have p3 : 2*P 1 + (R 0 2 1-1) ≤ P 3 := c.pStep 1 1 (by decide) (by decide)
    have e : N=1 ∨ N=3 := by omega
    rcases e with e|e <;> rw [e] <;> omega
  obtain ⟨k,r,e,hr,hr'⟩ := split (m := N) (by omega)
  have hs : 4 ≤ (2 : ℕ)^k := by
    have ev := powEven (k := k) (by omega)
    omega
  have ev := powEven (k := k) (by omega)
  have odd : r%2 = 1 := by omega
  have pr := (prev r (by omega)).p odd
  have vv := (prev (2^k) (by omega)).pair k rfl hs 0 r odd (by omega)
  simp only [Nat.mul_zero, Nat.add_zero] at vv
  have v := c.pStep k r hr (by omega)
  rw [← e] at v
  omega

theorem uOdd (c : Counts A P U R) {N : ℕ}
    (prev : ∀ t < N, OddGood A P U R t) (hn : N%2 = 1) (h : ℕ) :
    N ≤ 6*U h N + 24*h + 1 := by
  by_cases early : N < 2*h+2
  · omega
  by_cases tiny : N ≤ 13
  · have v := c.uEnds h N (by omega)
    omega
  obtain ⟨k,r,e,hr,hr'⟩ := split (m := N) (by omega)
  have ev := powEven (k := k) (by omega)
  have ro : r%2 = 1 := by omega
  have pr := (prev r (by omega)).p ro
  by_cases high : 2^k < r+2*h
  · have v := c.uLarge h k r hr hr' high
    rw [← e] at v
    omega
  have v := c.uSmall h k r hr (by omega)
  rw [← e] at v
  by_cases rm : 5 ≤ r
  · have u := (prev (2^k-r) (by omega)).u (by omega) (h+1)
    omega
  cases k with
  | zero => norm_num at ev
  | succ k =>
    have eq : (2 : ℕ)^(k+1) = 2^k * 2 := pow_succ _ _
    have edge : 2*(P (2^k-r)-2*(h+1)) ≤ U (h+1) (2^(k+1)-r) := by
      rw [show (2 : ℕ)^(k+1)-r = 2^k+(2^k-r) by omega]
      by_cases cnd : 2^k-r+2*(h+1) ≤ 2^k
      · have u := c.uSmall (h+1) k (2^k-r) (by omega) cnd
        omega
      · have u := c.uLarge (h+1) k (2^k-r) (by omega) (by omega) (by omega)
        omega
    rcases (show r = 1 ∨ r = 3 by omega) with rfl|rfl
    · have b := pMinus c (k := k) (by omega)
      omega
    · have b := (pGap c (k := k) (j := 1) (by decide) (by norm_num; omega)).1
      rw [show (2 : ℕ)^k-2^1-1 = 2^k-3 by omega] at b
      omega

theorem aOdd (c : Counts A P U R) {N : ℕ}
    (prev : ∀ t < N, OddGood A P U R t) (hs : 1 < N) (hn : N%2 = 1)
    (ex : ∀ j : ℕ, 1 ≤ j → N ≠ 2^j+1) : N+11 ≤ 6*A N := by
  obtain ⟨k,r,e,hr,hr'⟩ := split hs
  have hk : 1 ≤ k := by
    by_contra h
    have t : k = 0 := by omega
    rw [t, pow_zero] at e hr'
    omega
  have rr := ex k hk
  have hs2 : 2 ≤ r := by omega
  have v := c.aStep k r hs2 hr'
  rw [← e] at v
  have ev := powEven (k := k) (by omega)
  by_cases er : ∀ j : ℕ, 1 ≤ j → r ≠ 2^j+1
  · have a := (prev r (by omega)).a hs2 (by omega) er
    have u := (prev (2^k-r+2) (by omega)).u (by omega) 0
    omega
  push Not at er
  obtain ⟨j,hj,ej⟩ := er
  have aj := c.a2 j
  rw [← ej] at aj
  have u := uExceptional c (j := j) (k := k) (by omega) (by omega)
  rw [show (2 : ℕ)^k-2^j+1 = 2^k-r+2 by omega] at u
  omega

theorem allOdd (c : Counts A P U R) (N : ℕ) : OddGood A P U R N := by
  induction N using Nat.strong_induction_on with
  | h N prev => exact ⟨pOdd c prev, aOdd c prev, uOdd c prev, pairOdd c prev⟩

end OMA.Hex334.Numeric

namespace OMA.Hex334.Numeric
variable {A P : ℕ → ℕ} {U : ℕ → ℕ → ℕ} {R : ℕ → ℕ → ℕ → ℕ}

/-- Defects are measured in units of 1/32. The two divisibility classes
prevent the few smaller values in the middle of a row from accumulating. -/
def Aeven (A : ℕ → ℕ) (n : ℕ) : Prop :=
    23*n+18 ≤ 32*A n ∧
    (4 ≤ n → 23*n+36 ≤ 32*A n) ∧
    (28 ≤ n → 23*n+60 ≤ 32*A n) ∧
    (n%8 = 0 → 23*n+72 ≤ 32*A n ∧ (16 ≤ n → 23*n+104 ≤ 32*A n)) ∧
    (n%16 = 0 → 23*n+144 ≤ 32*A n ∧ (32 ≤ n → 23*n+176 ≤ 32*A n))

def Peven (P : ℕ → ℕ) (n : ℕ) : Prop :=
    23*n ≤ 32*P n+6 ∧ (114 ≤ n → 23*n+106 ≤ 32*P n) ∧ (144 ≤ n → 23*n+186 ≤ 32*P n)

def Ueven (U : ℕ → ℕ → ℕ) (n : ℕ) : Prop :=
    23*n ≤ 32*U 0 n + 158 ∧ (n%16 ≠ 2 → 23*n ≤ 32*U 0 n + 86) ∧
    (n%8 ≠ 2 → 23*n ≤ 32*U 0 n + 42) ∧ (232 ≤ n → 23*n+6 ≤ 32*U 0 n)

structure EvenGood (A P : ℕ → ℕ) (U : ℕ → ℕ → ℕ) (R : ℕ → ℕ → ℕ → ℕ) (N : ℕ) : Prop where
  p : 2 ≤ N → N%2 = 0 → Peven P N
  a : 2 ≤ N → N%2 = 0 → Aeven A N
  u : N%2 = 0 → ∀ h, 1 ≤ h → 23*N ≤ 32*U h N + 128*h + 78
  u0 : 2 ≤ N → N%2 = 0 → Ueven U N
  pair : ∀ k, N = 2^k → 256 ≤ N → ∀ h z : ℕ, 2 ≤ z → z % 2 = 0 → z+2*h < N →
    23*N+224 ≤ 32*(P (z+2*h) + R h N z) + 64*h

theorem powDiv16 {k : ℕ} (hk : 16 ≤ (2 : ℕ)^k) : 2^k % 16 = 0 := by
  have e : 4 ≤ k := by
    by_contra h
    have v : (2 : ℕ)^k ≤ 2^3 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have p : (2 : ℕ)^k = 16 * 2^(k-4) := by
    change (2 : ℕ)^k = 2^4 * 2^(k-4)
    rw [← pow_add, show 4+(k-4) = k by omega]
  omega

theorem powLarge {N k r : ℕ} (h : 256 < N) (e : N = 2^k+r) (hr : r ≤ 2^k) : 256 ≤ (2 : ℕ)^k := by
  by_cases s : (2 : ℕ)^k ≤ 128
  · omega
  have t := gap (j := 7) (k := k) (by change 128 < (2 : ℕ)^k; omega)
  exact t

theorem pEvenStep (c : Counts A P U R) (f : FiniteBounds A P U R) {N : ℕ}
    (prev : ∀ t < N, EvenGood A P U R t) (hs : 2 ≤ N) (hn : N%2 = 0) :
    Peven P N := by
  by_cases n : N ≤ 256
  · exact f.p N hs n hn
  obtain ⟨k,r,e,hr,hr'⟩ := split (m := N) hs
  have b := powLarge (by omega) e hr'
  have ev := powEven (k := k) (by omega)
  unfold Peven
  by_cases rp : r = 2^k
  · have eq : N = 2^(k+1) := by rw [pow_succ]; omega
    have pp : P N = N := by rw [eq]; exact c.pPow _
    omega
  have pr := ((prev r (by omega)).p (by omega) (by omega)).1
  have joint := (prev (2^k) (by omega)).pair k rfl b 0 r (by omega) (by omega) (by omega)
  simp only [Nat.mul_zero, Nat.add_zero] at joint
  have v := c.pStep k r hr (by omega)
  rw [← e] at v
  omega

theorem aEvenStep (c : Counts A P U R) (f : FiniteBounds A P U R) {N : ℕ}
    (prev : ∀ t < N, EvenGood A P U R t) (hs : 2 ≤ N) (hn : N%2 = 0) :
    Aeven A N := by
  by_cases n : N ≤ 256
  · obtain ⟨a,b,d,g,j,_⟩ := f.a N hs n hn
    exact ⟨a,b,d,g,j⟩
  obtain ⟨k,r,e,hr,hr'⟩ := split (m := N) hs
  have b := powLarge (by omega) e hr'
  have ev := powDiv16 (k := k) (by omega)
  have ar := (prev r (by omega)).a (by omega) (by omega)
  have u := (prev (2^k-r+2) (by omega)).u0 (by omega) (by omega)
  have v := c.aStep k r (by omega) hr'
  rw [← e] at v
  unfold Aeven at ar ⊢
  unfold Ueven at u
  by_cases r2 : r = 2
  · rw [show (2 : ℕ)^k-r+2 = 2^k by omega] at v
    have k0 := c.uPow 0 k (by omega)
    omega
  by_cases d16 : r%16 = 0
  · have a16 := ar.2.2.2.2 d16
    omega
  by_cases d8 : r%8 = 0
  · have a8 := ar.2.2.2.1 d8
    omega
  omega

end OMA.Hex334.Numeric

namespace OMA.Hex334.Numeric
variable {A P : ℕ → ℕ} {U : ℕ → ℕ → ℕ} {R : ℕ → ℕ → ℕ → ℕ}

/-- A short piece of length r can lose at most 128 units of the
adjusted diagonal count. The adjustment 128 h also absorbs the overhang. -/
theorem uCoarse (c : Counts A P U R) (h k r : ℕ) (hr : 1 ≤ r)
    (hr' : r ≤ 2^k)
    (u : 23*(2^k-r) ≤ 32*U (h+1) (2^k-r)+128*(h+1)+78) :
    64*P r+23*(2^k+r) ≤ 32*U h (2^k+r)+128*h+46*r+206 := by
  by_cases small : r+2*h ≤ 2^k
  · have v := c.uSmall h k r hr small
    omega
  · have v := c.uLarge h k r hr hr' (by omega)
    omega

/-- Two successive short pieces have complementary lengths r and C-r.
Their combined surplus pays for both transfers. -/
theorem uEvenLarge (c : Counts A P U R) (f : FiniteBounds A P U R) {N : ℕ}
    (prev : ∀ t < N, EvenGood A P U R t)
    (hs : 256 < N) (hn : N%2 = 0) (h : ℕ) :
    23*N ≤ 32*U h N + 128*h + 78 ∧ (h = 0 → 23*N+6 ≤ 32*U h N) := by
  obtain ⟨k,r,e,hr,hr'⟩ := split (m := N) (by omega)
  have b := powLarge hs e hr'
  have ev := powEven (k := k) (by omega)
  have pr := (prev r (by omega)).p (by omega) (by omega)
  by_cases long : 114 ≤ r
  · have p := pr.2.1 long
    have u := (prev (2^k-r) (by omega)).u (by omega) (h+1) (by omega)
    have v := uCoarse c h k r hr hr' u
    rw [← e] at v
    omega
  have p := pr.1
  by_cases high : 2^k < r+2*h
  · have v := c.uLarge h k r hr hr' high
    rw [← e] at v
    omega
  have v := c.uSmall h k r hr (by omega)
  rw [← e] at v
  cases k with
  | zero => norm_num at b
  | succ k =>
    have eq : (2 : ℕ)^(k+1) = 2^k*2 := pow_succ _ _
    have even := powEven (k := k) (by omega)
    have w := (prev (2^k-(2^k-r)) (by omega)).u (by omega) (h+1+1) (by omega)
    have j := uCoarse c (h+1) k (2^k-r) (by omega) (by omega) w
    rw [show (2 : ℕ)^k+(2^k-r) = 2^(k+1)-r by omega] at j
    by_cases b128 : (2 : ℕ)^k = 128
    · have pm := f.midPair r (by omega) (by omega) (by omega)
      rw [b128, show (2 : ℕ)^(k+1) = 256 by omega] at j
      rw [show (2 : ℕ)^(k+1) = 256 by omega] at v
      constructor
      · omega
      · intro e0
        subst h
        simp only [Nat.zero_add] at v
        have mid := f.midU r (by omega) (by omega) (by omega)
        omega
    · have big : 256 ≤ (2 : ℕ)^k :=
        gap (j := 7) (k := k) (by change 128 < (2 : ℕ)^k; omega)
      have pt := ((prev (2^k-r) (by omega)).p (by omega) (by omega)).2.2 (by omega)
      omega

theorem uEvenStep (c : Counts A P U R) (f : FiniteBounds A P U R) {N : ℕ}
    (prev : ∀ t < N, EvenGood A P U R t)
    (hn : N%2 = 0) (h : ℕ) (hh : 1 ≤ h) :
    23*N ≤ 32*U h N + 128*h + 78 := by
  by_cases hs : N ≤ 256
  · by_cases live : 2*h+2 ≤ N
    · exact f.u h N hh live hs hn
    · omega
  exact (uEvenLarge c f prev (by omega) hn h).1

theorem uZeroStep (c : Counts A P U R) (f : FiniteBounds A P U R) {N : ℕ}
    (prev : ∀ t < N, EvenGood A P U R t)
    (hs : 2 ≤ N) (hn : N%2 = 0) : Ueven U N := by
  unfold Ueven
  by_cases early : N ≤ 256
  · have v := f.u0 N hs early hn
    omega
  have v := (uEvenLarge c f prev (by omega) hn 0).2 rfl
  omega

end OMA.Hex334.Numeric

namespace OMA.Hex334.Numeric
variable {A P : ℕ → ℕ} {U : ℕ → ℕ → ℕ} {R : ℕ → ℕ → ℕ → ℕ}

/-- A high column ends in a complete row. A short complete row leaves
a column almost as long as the side, which admits one more high split. -/
theorem pairEvenHigh (c : Counts A P U R) {k : ℕ}
    (prev : ∀ t < 2^(k+1), EvenGood A P U R t) (h z : ℕ)
    (hz : 2 ≤ z) (even : z%2 = 0)
    (low : 2^k ≤ z+2*h) (high : z+2*h < 2^(k+1))
    (size : 256 ≤ (2 : ℕ)^(k+1)) :
    23*2^(k+1)+166 ≤ 32*(P (z+2*h)+R h (2^(k+1)) z)+32*(2^k-z) ∧
    (512 ≤ (2 : ℕ)^(k+1) →
      23*2^(k+1)+224 ≤ 32*(P (z+2*h)+R h (2^(k+1)) z)+32*(2^k-z)) := by
  have eq : (2 : ℕ)^(k+1) = 2^k*2 := pow_succ _ _
  let n := 2^(k+1)-2*h-z
  have en : n+(z+2*h) = 2^(k+1) := by unfold n; omega
  have ev := powEven (k := k) (by omega)
  have nn : n%2 = 0 := by omega
  have a := (prev n (by omega)).a (by omega) nn
  have p := (prev (z+2*h) high).p (by omega) (by omega)
  have hr : A n - (2^k-z) ≤ R h (2^(k+1)) z := c.rHigh h k z (by omega) low high
  have a0 := a.1
  have p0 := p.2.1 (by omega)
  constructor
  · by_cases large : 144 ≤ z+2*h
    · have tp := p.2.2 large
      omega
    · have ta := a.2.2.1 (by omega)
      omega
  intro big
  have tp := p.2.2 (by omega)
  by_cases large : 28 ≤ n
  · have ta := a.2.2.1 large
    omega
  cases k with
  | zero => norm_num at size
  | succ k =>
    have ec : (2 : ℕ)^(k+1) = 2^k*2 := pow_succ _ _
    let v := 2^(k+1)-n
    have vv : v+n = 2^(k+1) := by unfold v; omega
    have pv := ((prev v (by omega)).p (by omega) (by omega)).2.2 (by omega)
    have rv := c.rHigh 0 k v (by omega) (by omega) (by omega)
    rw [show (2 : ℕ)^(k+1)-2*0-v = n by omega, show (2 : ℕ)^k-v=0 by omega] at rv
    have q := c.pStep (k+1) v (by omega) (by omega)
    rw [show (2 : ℕ)^(k+1)+v = z+2*h by omega] at q
    omega

/-- In a lower split the two column lengths are complementary. At most one
child still uses the lower split, and the other child pays its height loss. -/
theorem pairEven (c : Counts A P U R) (f : FiniteBounds A P U R) {N : ℕ}
    (prev : ∀ t < N, EvenGood A P U R t)
    (i : ℕ) (e : N = 2^i) (size : 256 ≤ N) (h z : ℕ)
    (hz : 2 ≤ z) (even : z%2 = 0) (high : z+2*h < N) :
    23*N+224 ≤ 32*(P (z+2*h) + R h N z) + 64*h := by
  by_cases base : N = 256
  · rw [base] at high ⊢
    exact f.j h z hz even high
  subst N
  have big : 512 ≤ (2 : ℕ)^i := gap (j := 8) (k := i) (by change 256 < (2 : ℕ)^i; omega)
  cases i with
  | zero => norm_num at size
  | succ k =>
    have eq : (2 : ℕ)^(k+1) = 2^k*2 := pow_succ _ _
    have ev := powEven (k := k) (by omega)
    by_cases top : 2^k ≤ z+2*h
    · have v := (pairEvenHigh c prev h z hz even top high size).2 big
      omega
    cases k with
    | zero => norm_num at ev
    | succ k =>
      let C : ℕ := 2^(k+1)
      let y := C-2*h-2-z
      have ec : C = 2^k*2 := pow_succ _ _
      have ec256 : 256 ≤ C := by unfold C; omega
      have hy : y%2 = 0 := by unfold y C; omega
      have ey : y+2*(h+1) = C-z := by unfold y C; omega
      have lt : z+2*h < C := by unfold C; omega
      have lty : y+2*(h+1) < C := by omega
      have sub : ∀ t < C, EvenGood A P U R t := fun t ht => prev t (lt_trans ht (by unfold C; omega))
      have recs := c.rLow h (k+1) z (by omega) lt
      rw [if_pos (show z+2*h+2 ≤ (2 : ℕ)^(k+1) by omega)] at recs
      change R h C z + P (C-z) + (R (h+1) C y - 1) ≤ R h (2^(k+1+1)) z at recs
      have pair := (prev C (by unfold C; omega)).pair (k+1) rfl ec256
      rw [show 23*(2 : ℕ)^(k+1+1)+224 = 23*(C*2)+224 by unfold C; omega]
      by_cases first : 2^k ≤ z+2*h
      · have g := (pairEvenHigh c sub h z hz even first lt ec256).1
        change 23*C+166 ≤ 32*(P (z+2*h)+R h C z)+32*(2^k-z) at g
        by_cases axis : y = 0
        · rw [axis] at recs
          have ra : R (h+1) C 0 = C-2*(h+1)-1 := c.rAxis (h+1) (k+1)
          have pu := ((sub (C-z) (by omega)).p (by omega) (by omega)).1
          omega
        by_cases second : 2^k ≤ y+2*(h+1)
        · have j := (pairEvenHigh c sub (h+1) y (by omega) hy second lty ec256).1
          rw [ey] at j
          change 23*C+166 ≤ 32*(P (C-z)+R (h+1) C y) + 32*(2^k-y) at j
          omega
        · have j := pair (h+1) y (by omega) hy lty
          rw [ey] at j
          omega
      · have g := pair h z hz even lt
        have second : 2^k ≤ y+2*(h+1) := by omega
        have j := (pairEvenHigh c sub (h+1) y (by omega) hy second lty ec256).1
        rw [ey] at j
        change 23*C+166 ≤ 32*(P (C-z)+R (h+1) C y) + 32*(2^k-y) at j
        omega

theorem allEven (c : Counts A P U R) (f : FiniteBounds A P U R) (N : ℕ) :
    EvenGood A P U R N := by
  induction N using Nat.strong_induction_on with
  | h N prev =>
    exact ⟨pEvenStep c f prev, aEvenStep c f prev, uEvenStep c f prev, uZeroStep c f prev,
      pairEven c f prev⟩

end OMA.Hex334.Numeric

namespace OMA.Hex334

/-- Only lengths up to 256 occur in the finite premise of the numeric argument. -/
def RowsVerified : Prop :=
  ∀ {A P : ℕ → ℕ} {U : ℕ → ℕ → ℕ} {R : ℕ → ℕ → ℕ → ℕ},
    Counts A P U R → FiniteBounds A P U R

theorem allBoundsFrom (cert : RowsVerified) : Bounds := by
  constructor
  · intro A P U R c n hn h odd
    obtain ⟨t, ht⟩ := h
    exact (Numeric.allOdd c n).a hn (by omega) odd
  · intro A P U R c n hn h
    obtain ⟨t, ht⟩ := h
    exact ((Numeric.allEven c (cert c) n).a (by omega) (by omega)).2.2.1 hn

theorem smallEvenFrom (cert : RowsVerified) :
    ∀ {A P : ℕ → ℕ} {U : ℕ → ℕ → ℕ} {R : ℕ → ℕ → ℕ → ℕ},
      Counts A P U R → ∀ m : ℕ, 2 ≤ m → m ≤ 28 → Even m → 11*m ≤ 14*A m := by
  intro A P U R c m hm hm' h
  obtain ⟨t, ht⟩ := h
  exact ((cert c).a m hm (by omega) (by omega)).2.2.2.2.2 hm'

end OMA.Hex334

namespace OMA.Hex334

theorem verifiedRows : RowsVerified := by
  intro A P U R c
  exact ArrayCert.finiteOfTable (ArrayCert.tableBounds c)

theorem allBounds : Bounds := allBoundsFrom verifiedRows

theorem smallEven :
    ∀ {A P : ℕ → ℕ} {U : ℕ → ℕ → ℕ} {R : ℕ → ℕ → ℕ → ℕ},
      Counts A P U R → ∀ m : ℕ, 2 ≤ m → m ≤ 28 → Even m → 11*m ≤ 14*A m :=
  smallEvenFrom verifiedRows

end OMA.Hex334

namespace OMA.Hex334

open Filter OMA.S_oeis_a334164

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a334164.R1.lean (via LTS Wiki)
-- Credit: @kumagi for the two limit calculations and the integer excess formulation.
private theorem rowLimits :
    Tendsto oddBound atTop (nhds (1 / 6 : ℚ)) ∧
    Tendsto evenBound atTop (nhds (23 / 32 : ℚ)) := by
  have hz : Tendsto (fun n : ℕ => ((2:ℚ)^n)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  constructor
  · have h := (tendsto_const_nhds (x := (1:ℚ)) |>.add (tendsto_const_nhds (x := (2:ℚ)) |>.mul hz)).div
        (tendsto_const_nhds (x := (6:ℚ)) |>.add hz) (by norm_num)
    convert h using 1
    · ext n
      simp only [oddBound, Pi.div_apply, pow_succ]
      field_simp
      ring
    · norm_num
  · have h := (tendsto_const_nhds (x := (23:ℚ)) |>.sub (tendsto_const_nhds (x := (24:ℚ)) |>.mul hz)).div
        (tendsto_const_nhds (x := (32:ℚ)) |>.sub (tendsto_const_nhds (x := (36:ℚ)) |>.mul hz)) (by norm_num)
    convert h using 1
    · ext n
      simp only [evenBound, Pi.div_apply, pow_add]
      rw [← div_div_div_cancel_right₀ (show (2:ℚ)^n ≠ 0 by positivity)
        (23 * 2^n - 24) (2^n * 2^5 - 36)]
      congr 1 <;> field_simp <;> ring
    · norm_num

/-- At any admissible odd row greater than one, the integer excess is at least 11. -/
private lemma oddRatio (q x y : ℚ) (hq : 2 ≤ q) (hx : 0 < x)
    (hcap : x ≤ 3 * (q * 2) + 1) (hrow : x + 11 ≤ 6 * y) :
    (q + 2) / (3 * (q * 2) + 1) ≤ y / x := by
  have hd : 0 < 3 * (q * 2) + 1 := by linarith
  apply (div_le_div_iff₀ hd hx).2
  nlinarith only [hcap, mul_le_mul_of_nonneg_right hrow hd.le]

/-- The small-row bound is the first even contact 22/28 = 11/14.
    At larger rows a uniform excess of 60 suffices. -/
private lemma evenRatio (q x y : ℚ) (hq : 2 ≤ q) (hx : 0 < x)
    (hcap : x ≤ q * 2^5 - 36) (hrow : 11 * x ≤ 14 * y ∨ 23 * x + 60 ≤ 32 * y) :
    (23 * q - 24) / (q * 2^5 - 36) ≤ y / x := by
  have hd : 0 < q * 2^5 - 36 := by linarith
  rcases hrow with hsmall | hlarge
  · apply le_trans (b := (11 : ℚ) / 14)
    · apply (div_le_div_iff₀ hd (by norm_num : (0:ℚ) < 14)).2
      linarith
    · exact (div_le_div_iff₀ (by norm_num : (0:ℚ) < 14) hx).2 (by linarith only [hsmall])
  · apply (div_le_div_iff₀ hd hx).2
    nlinarith only [hcap, mul_le_mul_of_nonneg_right hlarge hd.le]

private lemma twoLePow (n : ℕ) (hn : 1 ≤ n) : (2 : ℚ) ≤ 2^n := by
  have h : (2 : ℕ)^1 ≤ 2^n := Nat.pow_le_pow_right (by decide) hn
  rw [pow_one] at h
  exact_mod_cast h

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/225223 (via LTS Wiki)
-- Credit: @scipher888 for a_two_pow_add_one, a_odd_contact and a_even_contact.
-- See also @MBimrose, https://github.com/lefttosolve2/open-math-agents/pull/228196
-- for the first even contact split.
theorem finishAll (b : Bounds)
    (small : ∀ {A P : ℕ → ℕ} {U : ℕ → ℕ → ℕ} {R : ℕ → ℕ → ℕ → ℕ},
      Counts A P U R → ∀ m : ℕ, 2 ≤ m → m ≤ 28 → Even m → 11*m ≤ 14*A m)
    (s : ∃ P U R, Counts OMA.S_oeis_a334164.a P U R) :
    type_of% @OMA.S_oeis_a334164.main := by
  obtain ⟨P,U,R,c⟩ := s
  refine ⟨OMA.HexShared.a_two_pow_add_one, OMA.HexShared.a_odd_contact, ?_,
    OMA.HexShared.a_even_contact, ?_, rowLimits⟩
  · intro n hn m hm hcap hexc
    unfold oddBound
    rw [pow_succ]
    have hq := twoLePow n hn
    by_cases ho : m = 1
    · subst m
      rw [c.a1, Nat.cast_one, div_one]
      exact (div_le_iff₀ (by positivity)).2 (by linarith)
    have hpos : 1 < m := by obtain ⟨k,hk⟩ := hm; omega
    apply oddRatio _ _ _ hq (by positivity)
    · rw [pow_succ] at hcap
      exact_mod_cast hcap
    · exact_mod_cast b.odd c m hpos hm hexc
  · intro n hn m hm hcap
    unfold evenBound
    rw [pow_add]
    have hq := twoLePow n hn
    have hev : Even (2 * m) := ⟨m, two_mul m⟩
    apply evenRatio _ _ _ hq (by positivity)
    · rw [pow_add] at hcap
      have h' : 2*m + 36 ≤ 2^n * 2^5 := by omega
      exact (le_sub_iff_add_le).2 (by exact_mod_cast h')
    · rcases le_total (2*m) 28 with hl | hl
      · left
        exact_mod_cast small c (2*m) (by omega) hl hev
      · right
        exact_mod_cast b.even c (2*m) hl hev

end OMA.Hex334

theorem OMA.solution : type_of% @OMA.S_oeis_a334164.main :=
  OMA.Hex334.finishAll OMA.Hex334.allBounds OMA.Hex334.smallEven OMA.Hex334.Geom.actual
