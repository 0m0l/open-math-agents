import OMAReductions.R_oeis_a334164_R1

-- Step oeis-a334164.R1.H1: hypothesis H1 of reduction oeis-a334164.R1
-- Credit: @scipher888

namespace OMA.P_oeis_a334164_R1_H1

open Finset OMA.S_oeis_a334164

/-! ### Section 1: Basic automaton properties, hexagonal norm, and D₆ symmetries -/

private def hexNorm (p : Site) : ℕ :=
  max p.1.natAbs (max p.2.natAbs (p.1 + p.2).natAbs)

private lemma mem_neighbors_iff {p q : Site} :
    q ∈ neighbors p ↔
      q = (p.1 + 1, p.2) ∨ q = (p.1 - 1, p.2) ∨ q = (p.1, p.2 + 1) ∨
      q = (p.1, p.2 - 1) ∨ q = (p.1 + 1, p.2 - 1) ∨ q = (p.1 - 1, p.2 + 1) := by
  simp [neighbors]

private lemma mem_neighbors_symm {p q : Site} : q ∈ neighbors p ↔ p ∈ neighbors q := by
  rcases p with ⟨x, y⟩
  rcases q with ⟨u, v⟩
  simp only [mem_neighbors_iff, Prod.mk.injEq]
  omega

private lemma mem_next_iff {S : Finset Site} {p : Site} :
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

private lemma onAfter_subset_succ (t : ℕ) : onAfter t ⊆ onAfter (t + 1) := by
  intro p hp
  exact mem_next_iff.mpr (Or.inl hp)

private lemma onAfter_mono {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) : onAfter t₁ ⊆ onAfter t₂ := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans (onAfter_subset_succ _)

private lemma not_mem_onAfter_of_two_neighbors {t : ℕ} {p : Site}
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

private lemma hexNorm_sub_neighbor {p q : Site} (hq : q ∈ neighbors p) :
    hexNorm q ≤ hexNorm p + 1 ∧ hexNorm p ≤ hexNorm q + 1 := by
  rcases p with ⟨x, y⟩
  rcases q with ⟨u, v⟩
  rw [mem_neighbors_iff] at hq
  simp only [Prod.mk.injEq] at hq
  unfold hexNorm
  rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    omega

private lemma hexNorm_le_of_mem_onAfter {t : ℕ} {p : Site} (hp : p ∈ onAfter t) :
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

private lemma symm_onAfter (f : Site ≃ Site)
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

private def swapEquiv : Site ≃ Site where
  toFun p := (p.2, p.1)
  invFun p := (p.2, p.1)
  left_inv _ := rfl
  right_inv _ := rfl

private lemma swap_mem_onAfter (t : ℕ) (p : Site) :
    (p.2, p.1) ∈ onAfter t ↔ p ∈ onAfter t := by
  refine symm_onAfter swapEquiv rfl ?_ t p
  intro ⟨x, y⟩ ⟨u, v⟩
  simp only [swapEquiv, Equiv.coe_fn_mk, mem_neighbors_iff, Prod.mk.injEq]
  omega

private def rot6Equiv : Site ≃ Site where
  toFun p := (-p.2, p.1 + p.2)
  invFun p := (p.1 + p.2, -p.1)
  left_inv := fun ⟨x, y⟩ => by ext <;> dsimp <;> omega
  right_inv := fun ⟨x, y⟩ => by ext <;> dsimp <;> omega

private lemma rot6_mem_onAfter (t : ℕ) (p : Site) :
    (-p.2, p.1 + p.2) ∈ onAfter t ↔ p ∈ onAfter t := by
  refine symm_onAfter rot6Equiv (by simp [rot6Equiv]) ?_ t p
  intro ⟨x, y⟩ ⟨u, v⟩
  simp only [rot6Equiv, Equiv.coe_fn_mk, mem_neighbors_iff, Prod.mk.injEq]
  omega

private def refl1Equiv : Site ≃ Site where
  toFun p := (-p.1, p.1 + p.2)
  invFun p := (-p.1, p.1 + p.2)
  left_inv := fun ⟨x, y⟩ => by ext <;> dsimp <;> omega
  right_inv := fun ⟨x, y⟩ => by ext <;> dsimp <;> omega

private lemma refl1_mem_onAfter (t : ℕ) (p : Site) :
    (-p.1, p.1 + p.2) ∈ onAfter t ↔ p ∈ onAfter t := by
  refine symm_onAfter refl1Equiv (by simp [refl1Equiv]) ?_ t p
  intro ⟨x, y⟩ ⟨u, v⟩
  simp only [refl1Equiv, Equiv.coe_fn_mk, mem_neighbors_iff, Prod.mk.injEq]
  omega

private def negEquiv : Site ≃ Site where
  toFun p := (-p.1, -p.2)
  invFun p := (-p.1, -p.2)
  left_inv := fun ⟨x, y⟩ => by ext <;> dsimp <;> omega
  right_inv := fun ⟨x, y⟩ => by ext <;> dsimp <;> omega

private lemma neg_mem_onAfter (t : ℕ) (p : Site) :
    (-p.1, -p.2) ∈ onAfter t ↔ p ∈ onAfter t := by
  refine symm_onAfter negEquiv (by simp [negEquiv]) ?_ t p
  intro ⟨x, y⟩ ⟨u, v⟩
  simp only [negEquiv, Equiv.coe_fn_mk, mem_neighbors_iff, Prod.mk.injEq]
  omega

/-! #### Outer-shell Pascal mod 2 theorem -/

private lemma card_pair_inter_eq_one {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b)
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

private lemma mem_onAfter_outer_shell :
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

private lemma axis_x_mem_onAfter (x t : ℕ) : ((x : ℤ), (0 : ℤ)) ∈ onAfter t ↔ x ≤ t := by
  constructor
  · intro h
    have := hexNorm_le_of_mem_onAfter h
    unfold hexNorm at this
    omega
  · intro h
    exact onAfter_mono h ((mem_onAfter_outer_shell x x 0 (by omega)).mpr (by simp))

private lemma axis_y_mem_onAfter (y t : ℕ) : ((0 : ℤ), (y : ℤ)) ∈ onAfter t ↔ y ≤ t := by
  rw [← swap_mem_onAfter]
  exact axis_x_mem_onAfter y t

/-! #### Dyadic shell theorem and Theorem 1: `a (2^n + 1) = 2` -/

private lemma odd_choose_two_pow_sub_one (k : ℕ) :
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

private lemma dyadic_shell_on_first_quad {k : ℕ} (_hk : 1 ≤ k) {x y : ℕ}
    (hxy : x + y = 2 ^ k - 1) : ((x : ℤ), (y : ℤ)) ∈ onAfter (2 ^ k - 1) := by
  rw [mem_onAfter_outer_shell (2 ^ k - 1) x y hxy]
  exact odd_choose_two_pow_sub_one k x (by omega)

private lemma dyadic_shell_on {k : ℕ} (hk : 1 ≤ k) {p : Site}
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

private def isCorner (B : ℕ) (p : Site) : Prop :=
  p = ((B : ℤ), 0) ∨ p = (0, (B : ℤ)) ∨ p = (-(B : ℤ), (B : ℤ)) ∨
  p = (-(B : ℤ), 0) ∨ p = (0, -(B : ℤ)) ∨ p = ((B : ℤ), -(B : ℤ))

private lemma dyadic_noncorner_off_first_quad {k : ℕ} (hk : 1 ≤ k) {x y : ℕ}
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

private lemma dyadic_noncorner_off {k : ℕ} (hk : 1 ≤ k) {p : Site}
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

private lemma sampleGeneration_eq_of_bounds {n k : ℕ} (hlo : 2 ^ k < n) (hhi : n ≤ 2 ^ (k + 1)) :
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

private theorem a_two_pow_add_one (n : ℕ) (hn : 1 ≤ n) : a (2 ^ n + 1) = 2 := by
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

private lemma corner_light_cone {k : ℕ} (hk : 1 ≤ k) :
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

private lemma middle_triangle_delay {k s : ℕ} (hk : 1 ≤ k) (hs : s < 2 ^ k)
    {x y : ℤ} (hx0 : 0 < x) (hxB : x < ((2 ^ k : ℕ) : ℤ)) (hy0 : 0 < y) (hyB : y < ((2 ^ k : ℕ) : ℤ))
    (hxy : ((2 ^ k : ℕ) : ℤ) < x + y) (hon : (x, y) ∈ onAfter (2 ^ k + s)) :
    x ≤ s ∨ y ≤ s := by
  set B := 2 ^ k
  have hnorm : B ≤ hexNorm (x, y) := by simp only [hexNorm]; omega
  obtain ⟨c, hc, hdist⟩ := corner_light_cone hk s (x, y) hnorm hon
  unfold isCorner at hc
  simp only [hexNorm] at hdist
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hdist <;> omega

private lemma ray_y_iff {k s x : ℕ} (hk : 1 ≤ k) (hs : s < 2 ^ k) :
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

private lemma ray_x_iff {k s y : ℕ} (hk : 1 ≤ k) (hs : s < 2 ^ k) :
    (((2 ^ k : ℕ) : ℤ), (y : ℤ)) ∈ onAfter (2 ^ k + s) ↔ y ≤ s := by
  rw [← swap_mem_onAfter]
  exact ray_y_iff hk hs

private lemma cone_sealing {k : ℕ} (hk : 1 ≤ k) :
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

private def midCount (B r : ℕ) : ℕ :=
  ((Finset.Ico r B).filter (fun x : ℕ => ((x : ℤ), ((B + r - 1 - x : ℕ) : ℤ)) ∈ onAfter (2 * B - 1))).card

private lemma a_add_dyadic {k r : ℕ} (hk : 1 ≤ k) (hr1 : 2 ^ (k - 1) < r) (hrB : r ≤ 2 ^ k) :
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

private lemma front_pascal {k : ℕ} (hk : 2 ≤ k) :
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

private lemma wall_x_on {k : ℕ} (hk : 2 ≤ k) {y : ℕ} (hlo : 2 ^ (k - 1) < y) (hhi : y ≤ 2 ^ k) :
    (((2 ^ (k - 1) : ℕ) : ℤ), (y : ℤ)) ∈ onAfter (2 ^ k + 2 ^ (k - 1)) := by
  have hBH : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hH1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
  have hfp := front_pascal hk (2 ^ (k - 1)) hH1 le_rfl (2 ^ k - y) (by omega)
  have heq : 2 ^ k - (2 ^ k - y) = y := by omega
  rw [heq] at hfp
  exact hfp.mpr (odd_choose_two_pow_sub_one (k - 1) (2 ^ k - y) (by omega))

private lemma wall_y_on {k : ℕ} (hk : 2 ≤ k) {x : ℕ} (hlo : 2 ^ (k - 1) < x) (hhi : x ≤ 2 ^ k) :
    ((x : ℤ), ((2 ^ (k - 1) : ℕ) : ℤ)) ∈ onAfter (2 ^ k + 2 ^ (k - 1)) := by
  rw [← swap_mem_onAfter]
  exact wall_x_on hk hlo hhi

private lemma square_int_empty {k : ℕ} (hk : 2 ≤ k) {u v : ℕ}
    (hu1 : 1 ≤ u) (huH : u < 2 ^ (k - 1)) (hv1 : 1 ≤ v) (hvH : v < 2 ^ (k - 1)) :
    (((2 ^ (k - 1) + u : ℕ) : ℤ), ((2 ^ (k - 1) + v : ℕ) : ℤ)) ∉ onAfter (2 ^ k + 2 ^ (k - 1)) := by
  have hBH : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  intro hon
  have := middle_triangle_delay (by omega : 1 ≤ k) (by omega : 2 ^ (k - 1) < 2 ^ k)
    (by omega) (by show ((2 ^ (k - 1) + u : ℕ) : ℤ) < ((2 ^ k : ℕ) : ℤ); omega)
    (by omega) (by show ((2 ^ (k - 1) + v : ℕ) : ℤ) < ((2 ^ k : ℕ) : ℤ); omega)
    (by show ((2 ^ k : ℕ) : ℤ) < ((2 ^ (k - 1) + u : ℕ) : ℤ) + ((2 ^ (k - 1) + v : ℕ) : ℤ); omega) hon
  omega

private lemma square_border_u1_off {k : ℕ} (hk : 2 ≤ k) {v : ℕ}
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

private lemma square_border_v1_off {k : ℕ} (hk : 2 ≤ k) {u : ℕ}
    (hu1 : 1 ≤ u) (huH : u < 2 ^ (k - 1)) (t : ℕ) :
    (((2 ^ (k - 1) + u : ℕ) : ℤ), ((2 ^ (k - 1) + 1 : ℕ) : ℤ)) ∉ onAfter t := by
  rw [← swap_mem_onAfter]
  exact square_border_u1_off hk hu1 huH t

/-! ### Section 4: Sealed square `Q_B`, bottom-half sealing, and Theorem 2 -/

private lemma square_delay {k : ℕ} (hk : 2 ≤ k) :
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

private lemma tmid_wave {k : ℕ} (hk : 2 ≤ k) {s u v : ℕ}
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

private lemma square_bot_sealing {k : ℕ} (hk : 2 ≤ k) :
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

private lemma square_wave {k : ℕ} (hk : 3 ≤ k) {s u v : ℕ}
    (hs : s < 2 ^ (k - 1)) (hu1 : 1 ≤ u) (huH : u < 2 ^ (k - 1)) (hv1 : 1 ≤ v) (hvH : v < 2 ^ (k - 1))
    (huv : u + v = 2 ^ (k - 1) + 1) :
    (((2 ^ (k - 1) + u : ℕ) : ℤ), ((2 ^ (k - 1) + v : ℕ) : ℤ)) ∈ onAfter (2 ^ k + 2 ^ (k - 1) + s) ↔
      min u v ≤ s := by
  rw [square_bot_sealing (by omega) s hs u v hu1 huH hv1 hvH (by omega)]
  exact tmid_wave (by omega) hs hu1 huH hv1 hvH huv

private lemma midCount_half {k r' : ℕ} (hk : 2 ≤ k) (hr1 : 2 ≤ r') (hrH : r' < 2 ^ (k - 1)) :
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

private lemma square_diag_left {k : ℕ} (hk : 3 ≤ k) :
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

private lemma square_diag_mid_off {k : ℕ} (hk : 3 ≤ k) (t : ℕ) :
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

private theorem a_odd_contact (n : ℕ) (hn : 1 ≤ n) : a (3 * 2 ^ (n + 1) + 1) = 2 ^ n + 2 := by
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

private def lorRange (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  (List.range n).foldl (fun acc x => acc ||| f x) 0

private def domainMask (B : ℕ) : ℕ :=
  let W := B + 1
  lorRange B fun x =>
    lorRange B fun y =>
      if 0 < x ∧ 0 < y ∧ B < x + y then 1 <<< (x * W + y) else 0

private def rayXBits (B s : ℕ) : ℕ :=
  let W := B + 1
  lorRange (min B (s + 1)) fun y => 1 <<< (B * W + y)

private def rayYBits (B s : ℕ) : ℕ :=
  let W := B + 1
  lorRange (min B (s + 1)) fun x => 1 <<< (x * W + B)

private def stepTMid (B d s m : ℕ) : ℕ :=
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

private def runTMidAux (B d : ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => stepTMid B d s (runTMidAux B d s)

private def runTMid (B s : ℕ) : ℕ := runTMidAux B (domainMask B) s

private def midCountBit (B r : ℕ) : ℕ :=
  (List.range (B - r)).countP (fun j =>
    (runTMid B (B - 1)).testBit ((r + j) * (B + 1) + (B - 1 - j)))

private lemma testBit_foldl_lor (l : List ℕ) (f : ℕ → ℕ) (init i : ℕ) :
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

private lemma testBit_lorRange (n : ℕ) (f : ℕ → ℕ) (i : ℕ) :
    (lorRange n f).testBit i = true ↔ ∃ a < n, (f a).testBit i = true := by
  unfold lorRange
  rw [testBit_foldl_lor]
  simp [List.mem_range]

private lemma testBit_domainMask (B x y : ℕ) (hx : x ≤ B) (hy : y ≤ B) :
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

private lemma testBit_rayXBits (B s x y : ℕ) (hx : x ≤ B) (hy : y ≤ B) :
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

private lemma testBit_rayYBits (B s x y : ℕ) (hx : x ≤ B) (hy : y ≤ B) :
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

private lemma exact1_bool (b0 b1 b2 b3 b4 b5 : Bool) :
    (let o1 := b0 || b1; let t1 := b0 && b1
     let t2 := t1 || (o1 && b2); let o2 := o1 || b2
     let t3 := t2 || (o2 && b3); let o3 := o2 || b3
     let t4 := t3 || (o3 && b4); let o4 := o3 || b4
     let t5 := t4 || (o4 && b5); let o5 := o4 || b5
     xor o5 t5) =
    decide ((if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
            (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0) = 1) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl

private lemma runTMid_succ (B s : ℕ) : runTMid B (s + 1) = stepTMid B (domainMask B) s (runTMid B s) := rfl

private lemma runTMid_zero (B : ℕ) : runTMid B 0 = 0 := rfl

private lemma runTMid_sub_domain (B : ℕ) :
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

private lemma runTMid_spec {k : ℕ} (hk : 1 ≤ k) :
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

private lemma midCount_eq_bit {k r : ℕ} (hk : 1 ≤ k) (hr1 : 2 ≤ r) (hrB : r < 2 ^ k) :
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

private lemma midCountBit_8_4 : midCountBit 8 4 = 2 := by decide +kernel
private lemma midCountBit_64_28 : midCountBit 64 28 = 24 := by decide +kernel

private lemma midCount_8_4 : midCount 8 4 = 2 := by
  have := midCount_eq_bit (k := 3) (r := 4) (by omega) (by omega) (by decide)
  norm_num at this
  rw [this, midCountBit_8_4]

private lemma midCount_64_28 : midCount 64 28 = 24 := by
  have := midCount_eq_bit (k := 6) (r := 28) (by omega) (by omega) (by decide)
  norm_num at this
  rw [this, midCountBit_64_28]

/-! #### Verified bitmask simulation of `onAfter t` inside `hexNorm < 32` to certify interior freezing at `t = 31` -/

private def hex31Mask : ℕ :=
  let W := 65
  lorRange 65 fun a =>
    lorRange 65 fun b =>
      let x : ℤ := (a : ℤ) - 32
      let y : ℤ := (b : ℤ) - 32
      if max x.natAbs (max y.natAbs (x + y).natAbs) < 32 then 1 <<< (a * W + b) else 0

private def stepFull32 (d m : ℕ) : ℕ :=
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

private def runFull32Aux (d : ℕ) : ℕ → ℕ
  | 0 => 1 <<< (32 * 65 + 32)
  | t + 1 => stepFull32 d (runFull32Aux d t)

private def runFull32 (t : ℕ) : ℕ := runFull32Aux hex31Mask t

private lemma testBit_hex31Mask (a b : ℕ) (ha : a < 65) (hb : b < 65) :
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

private lemma runFull32_zero : runFull32 0 = 1 <<< (32 * 65 + 32) := rfl

private lemma runFull32_succ (t : ℕ) : runFull32 (t + 1) = stepFull32 hex31Mask (runFull32 t) := rfl

private lemma runFull32_sub_hex31 :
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

private lemma runFull32_spec :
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

private lemma runFull32_frozen : runFull32 32 = runFull32 31 := by decide +kernel

private lemma onAfter_succ_eq (t : ℕ) : onAfter (t + 1) = next (onAfter t) := rfl

private lemma onAfter_congr {a b : ℕ} (h : a = b) {p : Site} : p ∈ onAfter a → p ∈ onAfter b :=
  fun hp => h ▸ hp

private lemma interior_freeze_32 {T31 : ℕ} (hT31 : T31 = 31) :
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

private lemma a_12 : a 12 = 10 := by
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

private lemma a_28 : a 28 = 22 := by
  have h := a_add_dyadic (k := 4) (r := 12) (by omega) (by decide) (by decide)
  rw [show 2 ^ 4 + 12 = 28 by norm_num, show 2 ^ 4 = 16 by norm_num] at h
  rw [h, a_12]
  have hm := midCount_half (k := 4) (r' := 4) (by omega) (by omega) (by decide)
  rw [show 2 ^ 4 = 16 by norm_num, show 2 ^ (4 - 1) = 8 by norm_num, show 8 + 4 = 12 by norm_num] at hm
  rw [hm, midCount_8_4]

private lemma a_92 : a 92 = 68 := by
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

private lemma midCount_even_contact (n : ℕ) (hn : 2 ≤ n) :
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

private theorem a_even_contact (n : ℕ) (hn : 1 ≤ n) :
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

end OMA.P_oeis_a334164_R1_H1

theorem OMA.solution : OMA.R_oeis_a334164_R1.H1 := fun n hn =>
  ⟨OMA.P_oeis_a334164_R1_H1.a_two_pow_add_one n hn,
   OMA.P_oeis_a334164_R1_H1.a_odd_contact n hn,
   OMA.P_oeis_a334164_R1_H1.a_even_contact n hn⟩
