import OMAReductions.R_oeis_a094087_R1

/- A center contributes to five vertices. When overlapping cover is only
possible at coordinates (0,0) mod 3, a horizontal double cover forces a
vertical double cover at the defect vertex three columns to its right. -/
private def cross (c : ℤ → ℤ → ℕ) (x y : ℤ) : ℕ :=
  c x y + c (x - 1) y + c (x + 1) y + c x (y - 1) + c x (y + 1)

private theorem horizontal_to_vertical_right
    (c : ℤ → ℤ → ℕ)
    (cover : ∀ x y, 1 ≤ cross c x y)
    (unique : ∀ x y, x % 3 ≠ 0 ∨ y % 3 ≠ 0 → cross c x y = 1)
    (hl : 1 ≤ c (-1) 0) (hr : 1 ≤ c 1 0) :
    1 ≤ c 3 1 ∧ 1 ≤ c 3 (-1) := by
  have eL := unique (-1) 0 (by decide)
  have eLp := unique (-1) 1 (by decide)
  have eLm := unique (-1) (-1) (by decide)
  have eR := unique 1 0 (by decide)
  have eRp := unique 1 1 (by decide)
  have eRm := unique 1 (-1) (by decide)
  have aP := cover 0 1
  have aM := cover 0 (-1)
  have bP := unique 1 2 (by decide)
  have bM := unique 1 (-2) (by decide)
  have tP := cover 2 1
  have tM := cover 2 (-1)
  simp only [cross] at *
  norm_num at eL eLp eLm eR eRp eRm aP aM bP bM tP tM
  constructor <;> omega

private def HC (c : ℤ → ℤ → ℕ) (x y : ℤ) : Prop :=
  1 ≤ c (x-1) y ∧ 1 ≤ c (x+1) y
private def VC (c : ℤ → ℤ → ℕ) (x y : ℤ) : Prop :=
  1 ≤ c x (y-1) ∧ 1 ≤ c x (y+1)

private theorem defect_east
    (c : ℤ → ℤ → ℕ) (cover : ∀ x y, 1 ≤ cross c x y)
    (unique : ∀ x y, x % 3 ≠ 0 ∨ y % 3 ≠ 0 → cross c x y = 1)
    (x y : ℤ) (hx : x % 3 = 0) (hy : y % 3 = 0) (h : HC c x y) :
    VC c (x+3) y := by
  let d : ℤ → ℤ → ℕ := fun i j => c (x+i) (y+j)
  have eq (i j) : cross d i j = cross c (x+i) (y+j) := by
    unfold cross d
    rw [show x + (i-1) = x+i-1 by omega, show x + (i+1) = x+i+1 by omega,
      show y + (j-1) = y+j-1 by omega, show y + (j+1) = y+j+1 by omega]
  have hcov (i j) : 1 ≤ cross d i j := eq i j ▸ cover (x+i) (y+j)
  have huni (i j) (hij : i % 3 ≠ 0 ∨ j % 3 ≠ 0) : cross d i j = 1 := by
    rw [eq]
    apply unique
    rcases hij with h' | h'
    · left; omega
    · right; omega
  have dl : 1 ≤ d (-1) 0 := by simpa [d, sub_eq_add_neg] using h.1
  have dr : 1 ≤ d 1 0 := by simpa [d] using h.2
  have hd := horizontal_to_vertical_right d hcov huni dl dr
  simpa [d, VC, sub_eq_add_neg, and_comm] using hd

private theorem defect_north
    (c : ℤ → ℤ → ℕ) (cover : ∀ x y, 1 ≤ cross c x y)
    (unique : ∀ x y, x % 3 ≠ 0 ∨ y % 3 ≠ 0 → cross c x y = 1)
    (x y : ℤ) (hx : x % 3 = 0) (hy : y % 3 = 0) (h : VC c x y) :
    HC c x (y+3) := by
  let d : ℤ → ℤ → ℕ := fun i j => c j i
  have eq (i j) : cross d i j = cross c j i := by
    simp only [d, cross]; omega
  have hu (i j) (hij : i % 3 ≠ 0 ∨ j % 3 ≠ 0) : cross d i j = 1 := by
    rw [eq]; exact unique j i hij.symm
  exact defect_east d (fun i j => eq i j ▸ cover j i) hu y x hy hx h

private theorem defect_south
    (c : ℤ → ℤ → ℕ) (cover : ∀ x y, 1 ≤ cross c x y)
    (unique : ∀ x y, x % 3 ≠ 0 ∨ y % 3 ≠ 0 → cross c x y = 1)
    (x y : ℤ) (hx : x % 3 = 0) (hy : y % 3 = 0) (h : VC c x y) :
    HC c x (y-3) := by
  let d : ℤ → ℤ → ℕ := fun i j => c i (-j)
  have eq (i j) : cross d i j = cross c i (-j) := by
    simp only [d, cross]
    rw [show -(j-1) = -j+1 by omega, show -(j+1) = -j-1 by omega]
    omega
  have hu (i j) (hij : i % 3 ≠ 0 ∨ j % 3 ≠ 0) : cross d i j = 1 := by
    rw [eq]; apply unique
    rcases hij with hi | hj
    · exact Or.inl hi
    · right; omega
  have hd : VC d x (-y) := by
    unfold VC d
    rw [show -(-y-1) = y+1 by omega, show -(-y+1) = y-1 by omega]
    exact h.symm
  have hp := defect_north d (fun i j => eq i j ▸ cover i (-j)) hu x (-y) hx (by omega) hd
  simpa [HC, d, sub_eq_add_neg, add_comm] using hp

private theorem defect_six
    (c : ℤ → ℤ → ℕ) (cover : ∀ x y, 1 ≤ cross c x y)
    (unique : ∀ x y, x % 3 ≠ 0 ∨ y % 3 ≠ 0 → cross c x y = 1)
    (x y : ℤ) (hx : x % 3 = 0) (hy : y % 3 = 0) (h : HC c x y) :
    HC c (x+6) y := by
  have h₁ := defect_east c cover unique x y hx hy h
  have h₂ := defect_north c cover unique (x+3) y (by omega) hy h₁
  have h₃ := defect_east c cover unique (x+3) (y+3) (by omega) (by omega) h₂
  have h₄ := defect_south c cover unique (x+3+3) (y+3) (by omega) (by omega) h₃
  rwa [show x+3+3 = x+6 by omega, show y+3-3 = y by omega] at h₄

private theorem triple_defect_on_row
    (c : ℤ → ℤ → ℕ) (cover : ∀ x y, 1 ≤ cross c x y)
    (unique : ∀ x y, x % 3 ≠ 0 ∨ y % 3 ≠ 0 → cross c x y = 1)
    (h : HC c 0 0) :
    2 ≤ cross c 0 0 ∧ 2 ≤ cross c 3 0 ∧ 2 ≤ cross c 6 0 := by
  have h₁ := defect_east c cover unique 0 0 (by decide) (by decide) h
  have h₂ := defect_six c cover unique 0 0 (by decide) (by decide) h
  simp only [HC, VC] at h h₁ h₂
  norm_num [cross] at *
  exact ⟨by omega, by omega, by omega⟩

set_option maxHeartbeats 1500000 in
private theorem defect_has_orientation (c : ℤ → ℤ → ℕ)
    (hbit : ∀ x y, c x y ≤ 1)
    (unique : ∀ x y, x % 3 ≠ 0 ∨ y % 3 ≠ 0 → cross c x y = 1)
    (h : 2 ≤ cross c 0 0) : HC c 0 0 ∨ VC c 0 0 := by
  have e1 := unique 1 0 (by decide)
  have e2 := unique (-1) 0 (by decide)
  have e3 := unique 0 1 (by decide)
  have e4 := unique 0 (-1) (by decide)
  have e5 := unique 1 1 (by decide)
  have e6 := unique 1 (-1) (by decide)
  have e7 := unique (-1) 1 (by decide)
  have e8 := unique (-1) (-1) (by decide)
  have h0 := hbit 0 0
  have h1 := hbit 1 0
  have h2 := hbit (-1) 0
  have h3 := hbit 0 1
  have h4 := hbit 0 (-1)
  simp only [HC, VC, cross] at *
  norm_num at h e1 e2 e3 e4 e5 e6 e7 e8 ⊢
  have s1 : c 0 0 + c 1 0 ≤ 1 := by omega
  have s2 : c 0 0 + c (-1) 0 ≤ 1 := by omega
  have s3 : c 0 0 + c 0 1 ≤ 1 := by omega
  have s4 : c 0 0 + c 0 (-1) ≤ 1 := by omega
  have s5 : c 1 0 + c 0 1 ≤ 1 := by omega
  have s6 : c 1 0 + c 0 (-1) ≤ 1 := by omega
  have s7 : c (-1) 0 + c 0 1 ≤ 1 := by omega
  have s8 : c (-1) 0 + c 0 (-1) ≤ 1 := by omega
  clear e1 e2 e3 e4 e5 e6 e7 e8 hbit unique
  omega

open Finset
open scoped BigOperators

private theorem equality_pattern {α : Type*} [Fintype α] (e : α ≃ α)
    (b : α → ℤ)
    (hb : ∀ i, 1 ≤ b (e.symm i) + 3 * b i + b (e i))
    (hsum : (Fintype.card α : ℤ) = 3 * ∑ i, b i) :
    (∀ i, b i = 0 ∨ b i = 1) ∧
      ∀ i, b (e.symm i) + b i + b (e i) = 1 := by
  let p (i : α) := max (b i) 0
  let n (i : α) := max (-b i) 0
  have hp (i : α) : 0 ≤ p i := le_max_right _ _
  have hn (i : α) : 0 ≤ n i := le_max_right _ _
  have hs (i : α) : b i = p i - n i := by
    dsimp [p, n]
    by_cases h : 0 ≤ b i
    · rw [max_eq_left h, max_eq_right (by omega : -b i ≤ 0), sub_zero]
    · rw [max_eq_right (by omega : b i ≤ 0), max_eq_left (by omega : 0 ≤ -b i)]
      omega
  have pn (i : α) : p i = 0 ∨ n i = 0 := by
    dsimp [p, n]
    by_cases h : 0 ≤ b i
    · right; exact max_eq_right (by omega)
    · left; exact max_eq_right (by omega)
  let d (i : α) := p (e.symm i) + p i + p (e i) - (1 + 3*n i)
  have hd (i : α) : 0 ≤ d i := by
    have hi := hb i
    rw [hs (e.symm i), hs i, hs (e i)] at hi
    have nl := hn (e.symm i)
    have nr := hn (e i)
    have pl := hp (e.symm i)
    have pr := hp (e i)
    have n0 := hn i
    rcases pn i with h | h <;> dsimp [d] <;> omega
  have hd_sum : ∑ i, d i = 0 := by
    have hbs : (∑ i, b i) = ∑ i, (p i - n i) := sum_congr rfl (fun i _ => hs i)
    rw [sum_sub_distrib] at hbs
    simp only [d, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
      mul_one, ← mul_sum, Equiv.sum_comp e.symm p, Equiv.sum_comp e p]
    omega
  have deq (i : α) : d i = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun j _ => hd j)).mp hd_sum i (mem_univ i)
  have pb (i : α) : p i ≤ 1 := by
    have dd := deq i
    have l := hp (e.symm i)
    have r := hp (e i)
    rcases pn i with h | h <;> dsimp [d] at dd <;> omega
  have nz (i : α) : n i = 0 := by
    have dd := deq i
    have l := pb (e.symm i)
    have r := pb (e i)
    have ni := hn i
    rcases pn i with h | h <;> dsimp [d] at dd <;> omega
  constructor
  · intro i
    have hi := hs i
    have lo := hp i
    have up := pb i
    have z := nz i
    omega
  · intro i
    have hi := deq i
    simp only [d,nz,mul_zero,add_zero] at hi
    rw [hs (e.symm i), hs i, hs (e i)]
    simp only [nz,sub_zero]
    omega

private def crossZ {m : ℕ} (c : ZMod m → ZMod m → ℕ) (x y : ZMod m) : ℕ :=
  c x y + c (x-1) y + c (x+1) y + c x (y-1) + c x (y+1)

private def step {m : ℕ} : ZMod m ≃ ZMod m :=
  ⟨(· + 1), (· - 1), fun i => add_sub_cancel_right i 1, fun i => sub_add_cancel i 1⟩

private lemma sum_crossZ {m : ℕ} [NeZero m] (c : ZMod m → ZMod m → ℕ) (y : ZMod m) :
    ∑ x, crossZ c x y = (∑ x, c x (y-1)) + 3 * (∑ x, c x y) + (∑ x, c x (y+1)) := by
  have h₁ := Equiv.sum_comp (step (m:=m)).symm (fun x => c x y)
  have h₂ := Equiv.sum_comp (step (m:=m)) (fun x => c x y)
  change (∑ x, c (x-1) y) = (∑ x, c x y) at h₁
  change (∑ x, c (x+1) y) = (∑ x, c x y) at h₂
  simp only [crossZ, sum_add_distrib, h₁, h₂]
  omega

private lemma crossZ_swap {m : ℕ} (c : ZMod m → ZMod m → ℕ) (x y : ZMod m) :
    crossZ (fun i j => c j i) x y = crossZ c y x := by
  simp only [crossZ]; omega

private lemma phase_zero {m : ℕ} (b : ZMod m → ℤ)
    (hs : ∀ i, b (i-1) + b i + b (i+1) = 1)
    (hb : ∀ i, b i = 0 ∨ b i = 1)
    (v : ZMod m) (hv : b v = 1) (z : ℤ) (hz : z % 3 ≠ 0) :
    b (v + (z : ZMod m)) = 0 := by
  have hl := hs v
  have hm := hb (v-1)
  have hp := hb (v+1)
  have zl : b (v-1) = 0 := by omega
  have zp : b (v+1) = 0 := by omega
  let f : ℤ → ℤ := fun t => b (v + (t : ZMod m))
  have hper : Function.Periodic f 3 := by
    intro i
    have he₁ := hs (v + (i : ZMod m) + 1)
    have he₂ := hs (v + (i : ZMod m) + 2)
    rw [show v+(i : ZMod m)+1-1 = v+(i : ZMod m) by ring,
      show v+(i : ZMod m)+1+1 = v+(i : ZMod m)+2 by ring] at he₁
    rw [show v+(i : ZMod m)+2-1 = v+(i : ZMod m)+1 by ring,
      show v+(i : ZMod m)+2+1 = v+(i : ZMod m)+3 by ring] at he₂
    change b (v + ((i+3 : ℤ) : ZMod m)) = b (v + (i : ZMod m))
    push_cast
    rw [← add_assoc]
    omega
  have f1 : f 1 = 0 := by simpa [f] using zp
  have fm1 : f (-1) = 0 := by simpa [f, sub_eq_add_neg] using zl
  change f z = 0
  by_cases h1 : z % 3 = 1
  · have hh := hper.sub_int_mul_eq (x:=z) (z/3)
    simp only [Int.cast_id] at hh
    rw [show z - z/3*3 = 1 by omega, f1] at hh
    exact hh.symm
  · have hh := hper.sub_int_mul_eq (x:=z) (z/3+1)
    simp only [Int.cast_id] at hh
    rw [show z - (z/3+1)*3 = -1 by omega, fm1] at hh
    exact hh.symm

private lemma three_excess {m : ℕ} [NeZero m] (hm : 6 < m)
    (f : ZMod m → ℕ) (cov : ∀ x, 1 ≤ f x) (v : ZMod m)
    (h₀ : 2 ≤ f v) (h₃ : 2 ≤ f (v+3)) (h₆ : 2 ≤ f (v+6)) :
    m+3 ≤ ∑ x, f x := by
  have n03 : v ≠ v+3 := by
    intro he
    have hz : ((3:ℤ) : ZMod m) = 0 := by push_cast; linear_combination -he
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd 3 m).mp hz
    have hm3 := Int.le_of_dvd (by decide : 0 < (3:ℤ)) hd
    omega
  have n06 : v ≠ v+6 := by
    intro he
    have hz : ((6:ℤ) : ZMod m) = 0 := by push_cast; linear_combination -he
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd 6 m).mp hz
    have hm6 := Int.le_of_dvd (by decide : 0 < (6:ℤ)) hd
    omega
  have n36 : v+3 ≠ v+6 := by
    intro he
    exact n03 (by linear_combination he)
  let s : Finset (ZMod m) := {v, v+3, v+6}
  have hsmall : s.sum (fun i => (f i : ℤ)-1) = (f v : ℤ)-1 + ((f (v+3) : ℤ)-1 + ((f (v+6) : ℤ)-1)) := by
    simp [s, n03, n06, n36]
    omega
  have hh : s.sum (fun i => (f i : ℤ)-1) ≤ ∑ i, ((f i : ℤ)-1) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => by have := cov i; omega)
  rw [hsmall] at hh
  simp only [sum_sub_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one, ← Nat.cast_sum] at hh
  omega

private def rows {m : ℕ} [NeZero m] (r : ℕ) (c : ZMod m → ZMod m → ℕ) (y : ZMod m) : ℤ :=
  ((∑ x, c x y : ℕ) : ℤ) - r

private lemma line_pattern {m r : ℕ} [NeZero m] (hm : m = 5*r+1) (hd : 3 ∣ m)
    (c : ZMod m → ZMod m → ℕ) (cov : ∀ x y, 1 ≤ crossZ c x y)
    (ct : (∑ y, ∑ x, c x y) = m*r + m/3) :
    (∀ y, rows r c y = 0 ∨ rows r c y = 1) ∧
    (∀ y, rows r c (y-1) + rows r c y + rows r c (y+1) = 1) ∧
    ∀ y, (∑ x, crossZ c x y : ℕ) = m + 2 * (rows r c y).toNat := by
  have hc (y : ZMod m) : m ≤ ∑ x, crossZ c x y := by
    have hs := sum_le_sum (s := (univ : Finset (ZMod m))) (fun x _ => cov x y)
    simpa using hs
  have hx (y : ZMod m) : ((∑ x, crossZ c x y : ℕ) : ℤ) =
      m + (rows r c (y-1) + 3 * rows r c y + rows r c (y+1) - 1) := by
    rw [sum_crossZ]
    push_cast only [Nat.cast_add, Nat.cast_mul]
    unfold rows
    omega
  have hb (i : ZMod m) : 1 ≤ rows r c ((step (m:=m)).symm i) + 3 * rows r c i + rows r c ((step (m:=m)) i) := by
    have hu := hx i
    have hv : (m : ℤ) ≤ ((∑ x, crossZ c x i : ℕ) : ℤ) := by exact_mod_cast hc i
    change 1 ≤ rows r c (i-1) + 3 * rows r c i + rows r c (i+1)
    omega
  have hsum : (∑ y, rows r c y) = (m/3 : ℕ) := by
    simp only [rows, sum_sub_distrib, ← Nat.cast_sum, ct, Nat.cast_add, Nat.cast_mul,
      sum_const, card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_id]
    omega
  have hh : (Fintype.card (ZMod m) : ℤ) = 3 * ∑ i, rows r c i := by
    rw [ZMod.card, hsum]
    omega
  obtain ⟨h₁,h₂⟩ := equality_pattern step (rows r c) hb hh
  have h₂' (y : ZMod m) : rows r c (y-1) + rows r c y + rows r c (y+1) = 1 := h₂ y
  refine ⟨h₁,h₂',?_⟩
  intro y
  have hj := hx y
  have hk := h₂' y
  rcases h₁ y with he | he <;> simp only [he] at hj hk ⊢ <;> omega

private lemma one_on_zero_row {m r : ℕ} [NeZero m]
    (c : ZMod m → ZMod m → ℕ) (cov : ∀ x y, 1 ≤ crossZ c x y)
    (hs : ∀ y, (∑ x, crossZ c x y : ℕ) = m + 2 * (rows r c y).toNat)
    (x y : ZMod m) (hy : rows r c y = 0) :
    crossZ c x y = 1 := by
  have hsum : (∑ z, ((crossZ c z y : ℤ) - 1)) = 0 := by
    simp only [sum_sub_distrib, ← Nat.cast_sum, hs, hy, Int.toNat_zero, mul_zero, add_zero,
      sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one, sub_self]
  have hzz := (sum_eq_zero_iff_of_nonneg (fun z (_ : z ∈ univ) => by
    have hh := cov z y; omega)).mp hsum x (mem_univ x)
  omega

private lemma too_sparse_grid {m r : ℕ} [NeZero m] (hm : m = 5*r+1) (hd : 3 ∣ m) (hm' : 6 < m)
    (c : ZMod m → ZMod m → ℕ) (cov : ∀ x y, 1 ≤ crossZ c x y)
    (bit : ∀ x y, c x y ≤ 1)
    (ct : (∑ y, ∑ x, c x y) = m*r + m/3) : False := by
  let d : ZMod m → ZMod m → ℕ := fun x y => c y x
  have cov' (x y) : 1 ≤ crossZ d x y := by rw [show crossZ d x y = _ from crossZ_swap c x y]; exact cov y x
  have ct' : (∑ y, ∑ x, d x y) = m*r + m/3 := by
    rw [← ct]
    exact sum_comm
  obtain ⟨br,hr,sr⟩ := line_pattern hm hd c cov ct
  obtain ⟨bc,hc,sc⟩ := line_pattern hm hd d cov' ct'
  have exists_defect : ∃ x y, 2 ≤ crossZ c x y := by
    by_contra! hn
    have hone (x y) : crossZ c x y = 1 := by have hh := cov x y; have he := hn x y; omega
    have z (y) : rows r c y = 0 := by
      have hh := sr y
      have hy := br y
      simp only [hone, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one] at hh
      rcases hy with h0 | h1
      · exact h0
      · simp [h1] at hh
    have hh := hr 0
    simp only [z] at hh
    omega
  obtain ⟨u,v,hdef⟩ := exists_defect
  have huv1 : rows r c v = 1 := by
    rcases br v with h | h
    · have he := one_on_zero_row c cov sr u v h
      omega
    · exact h
  have huv2 : rows r d u = 1 := by
    rcases bc u with h | h
    · have he := one_on_zero_row d cov' sc v u h
      change crossZ (fun i j => c j i) v u = 1 at he
      rw [crossZ_swap] at he
      omega
    · exact h
  let f : ℤ → ℤ → ℕ := fun i j => c (u + (i : ZMod m)) (v + (j : ZMod m))
  have equiv_f (i j : ℤ) :
      cross f i j = crossZ c (u + (i : ZMod m)) (v + (j : ZMod m)) := by
    simp only [cross, f, crossZ, Int.cast_add, Int.cast_sub, Int.cast_one, add_assoc, add_sub_assoc]
  have coverf (i j) : 1 ≤ cross f i j := by rw [equiv_f]; apply cov
  have uniquef (i j) (hn : i % 3 ≠ 0 ∨ j % 3 ≠ 0) : cross f i j = 1 := by
    rw [equiv_f]
    rcases hn with hi | hj
    · have hzero := phase_zero (rows r d) hc bc u huv2 i hi
      have he := one_on_zero_row d cov' sc (v+(j:ZMod m)) (u+(i:ZMod m)) hzero
      change crossZ (fun x y => c y x) _ _ = 1 at he
      rwa [crossZ_swap] at he
    · have hzero := phase_zero (rows r c) hr br v huv1 j hj
      exact one_on_zero_row c cov sr _ _ hzero
  have fst_defect : 2 ≤ cross f 0 0 := by simpa [equiv_f] using hdef
  rcases defect_has_orientation f (fun i j => bit _ _) uniquef fst_defect with horiz | vert
  · obtain ⟨h0,h3,h6⟩ := triple_defect_on_row f coverf uniquef horiz
    simp only [equiv_f, Int.cast_zero, Int.cast_ofNat, add_zero] at h0 h3 h6
    have he := three_excess hm' (fun x => crossZ c x v) (fun x => cov x v) u h0 h3 h6
    rw [sr, huv1] at he
    omega
  · let g : ℤ → ℤ → ℕ := fun i j => f j i
    have equiv_g (i j) : cross g i j = cross f j i := by simp only [g,cross]; omega
    have covg i j : 1 ≤ cross g i j := by rw [equiv_g]; exact coverf j i
    have uniqg i j (hn : i % 3 ≠ 0 ∨ j % 3 ≠ 0) : cross g i j = 1 := by
      rw [equiv_g]; exact uniquef j i hn.symm
    have hg : HC g 0 0 := vert
    obtain ⟨h0,h3,h6⟩ := triple_defect_on_row g covg uniqg hg
    have all_g (i j : ℤ) :
        cross g i j = crossZ d (v+(i:ZMod m)) (u+(j:ZMod m)) := by
      rw [equiv_g, equiv_f]
      exact (crossZ_swap c _ _).symm
    simp only [all_g, Int.cast_zero, Int.cast_ofNat, add_zero] at h0 h3 h6
    have he := three_excess hm' (fun x => crossZ d x u) (fun x => cov' x u) v h0 h3 h6
    rw [sc, huv2] at he
    omega

open OMA.S_oeis_a094087

private theorem no_exact_grid_size {m r : ℕ} [NeZero m] (hm : m = 5*r+1)
    (hd : 3 ∣ m) (hm' : 6 < m) (D : Finset (ZMod m × ZMod m))
    (hD : ∀ v, ∃ d ∈ D, d = v ∨ Adj d v) :
    D.card ≠ m*r + m/3 := by
  intro he
  classical
  let c (x y : ZMod m) : ℕ := if (x,y) ∈ D then 1 else 0
  have hbit (x y) : c x y ≤ 1 := by unfold c; split <;> omega
  have hcov (x y) : 1 ≤ crossZ c x y := by
    obtain ⟨⟨a,b⟩,hab,e⟩ := hD (x,y)
    rcases e with e | e
    · cases e
      have hz : c x y = 1 := if_pos hab
      unfold crossZ
      omega
    · change (a = x ∧ (b = y+1 ∨ b = y-1)) ∨
        (b = y ∧ (a = x+1 ∨ a = x-1)) at e
      have hz : c a b = 1 := if_pos hab
      rcases e with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> unfold crossZ <;> omega
  have htotal : (∑ y, ∑ x, c x y) = D.card := by
    rw [sum_comm]
    have eqp : (∑ p : ZMod m × ZMod m, c p.1 p.2) = ∑ x, ∑ y, c x y := by
      rw [← univ_product_univ, sum_product]
    rw [← eqp]
    change (∑ p : ZMod m × ZMod m, if (p.1,p.2) ∈ D then 1 else 0) = _
    simp
  exact too_sparse_grid hm hd hm' c hcov hbit (htotal.trans he)

private theorem row_surplus_bound {α : Type*} [Fintype α] (e : α ≃ α) (b : α → ℤ)
    (hb : ∀ i, 1 ≤ b (e.symm i) + 3 * b i + b (e i)) :
    (Fintype.card α : ℤ) ≤ 3 * ∑ i, b i := by
  let p (i : α) := max (b i) 0
  let n (i : α) := max (-b i) 0
  have hrow (i : α) : 1 + 3 * n i ≤ p (e.symm i) + p i + p (e i) := by
    have hl : b (e.symm i) ≤ p (e.symm i) := le_max_left _ _
    have hr : b (e i) ≤ p (e i) := le_max_left _ _
    have hnl : 0 ≤ p (e.symm i) := le_max_right _ _
    have hnr : 0 ≤ p (e i) := le_max_right _ _
    have hi := hb i
    by_cases h : 0 ≤ b i
    · dsimp only [p, n] at *
      rw [max_eq_right (by omega : -b i ≤ 0), max_eq_left h]
      by_cases h0 : b i = 0 <;> omega
    · dsimp only [p, n] at *
      rw [max_eq_left (by omega : 0 ≤ -b i), max_eq_right (by omega : b i ≤ 0)]
      omega
  have h := sum_le_sum (s := (univ : Finset α)) (fun i _ => hrow i)
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, ← mul_sum,
    Equiv.sum_comp e.symm p, Equiv.sum_comp e p] at h
  have hs : (∑ i, b i) = ∑ i, (p i - n i) := sum_congr rfl (fun i _ => by
    dsimp [p, n]
    by_cases hi : 0 ≤ b i
    · rw [max_eq_left hi, max_eq_right (by omega : -b i ≤ 0), sub_zero]
    · rw [max_eq_right (by omega : b i ≤ 0), max_eq_left (by omega : 0 ≤ -b i)]
      omega)
  rw [hs, sum_sub_distrib]
  omega


private theorem card_lower_plus_coarse {r m : ℕ} [NeZero m] (hm : m = 5 * r + 1)
    (D : Finset (ZMod m × ZMod m))
    (hD : ∀ v, ∃ d ∈ D, d = v ∨ Adj d v) :
    m * r + (m + 2) / 3 ≤ D.card := by
  let e : ZMod m ≃ ZMod m :=
    ⟨(· + 1), (· - 1), fun i ↦ add_sub_cancel_right i 1, fun i ↦ sub_add_cancel i 1⟩
  let row (i : ZMod m) := D.filter fun d ↦ d.1 = i
  let b (i : ZMod m) : ℤ := (row i).card - (r : ℤ)
  have hb (i : ZMod m) : 1 ≤ b (e.symm i) + 3 * b i + b (e i) := by
    have hnat : m ≤ (row (i - 1)).card + 3 * (row i).card + (row (i + 1)).card :=
      A094087Rows.card_le_three_rows D hD i
    have hi : (m : ℤ) ≤ ((row (i - 1)).card : ℤ) + 3 * ((row i).card : ℤ) +
          ((row (i + 1)).card : ℤ) := by exact_mod_cast hnat
    change 1 ≤ ((row (i - 1)).card - (r : ℤ)) + 3 * ((row i).card - (r : ℤ)) +
      ((row (i + 1)).card - (r : ℤ))
    omega
  have hcard : D.card = ∑ i : ZMod m, (row i).card :=
    card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (by simp)
  have hsum : (∑ i, b i) = (D.card : ℤ) - ((m * r : ℕ) : ℤ) := by
    simp only [b, sum_sub_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_mul]
    rw [← Nat.cast_sum, ← hcard]
  have hh := row_surplus_bound e b hb
  rw [ZMod.card, hsum] at hh
  omega


private theorem strict_grid_lower {m r : ℕ} [NeZero m] (hm : m = 5*r+1)
    (hd : 3 ∣ m) (hm' : 6 < m) (D : Finset (ZMod m × ZMod m))
    (hD : ∀ v, ∃ d ∈ D, d = v ∨ Adj d v) :
    m*r + m/3 < D.card := by
  have h1 := card_lower_plus_coarse hm D hD
  have h2 := no_exact_grid_size hm hd hm' D hD
  omega



/-! A parallel-budget branch can now begin one center higher. At zero
arithmetic slack both row and column budgets are exactly periodic mod 3.
Every double-covered vertex forces two further double-covered vertices
in the direction of its pair, contradicting the row/column excess of two. -/

namespace OMA.R_oeis_a094087_R1_H1_R1

/-- Remaining near-minimum covers in widths divisible by three. -/
def H1 : Prop :=
  ∀ r : ℕ, let m := 5*r+1; ∀ [NeZero m],
    6 < m → 3 ∣ m →
    ∀ D : Finset (ZMod m × ZMod m),
      (∀ v, ∃ d ∈ D, d = v ∨ Adj d v) →
      m*r + m/3 < D.card →
      5*r^2+4*r-1 ≤ D.card

/-- Remaining near-minimum covers in the other two residue classes. -/
def H2 : Prop :=
  ∀ r : ℕ, let m := 5*r+1; ∀ [NeZero m],
    6 < m → ¬ 3 ∣ m →
    ∀ D : Finset (ZMod m × ZMod m),
      (∀ v, ∃ d ∈ D, d = v ∨ Adj d v) →
      m*r + (m+2)/3 ≤ D.card →
      5*r^2+4*r-1 ≤ D.card

theorem main : H1 → H2 → OMA.R_oeis_a094087_R1.H1 := by
  intro h1 h2 r hr
  let m := 5*r+1
  have hm : m = 5*r+1 := rfl
  let _ : NeZero m := ⟨by omega⟩
  change 5*r^2 + 4*r-1 ≤ a m
  unfold a
  apply le_csInf
  · exact ⟨(univ : Finset (ZMod m × ZMod m)).card, univ, rfl,
      fun v => ⟨v, mem_univ _, Or.inl rfl⟩⟩
  · rintro _ ⟨D, rfl, hD⟩
    have coarse := card_lower_plus_coarse hm D hD
    by_cases hl : 6 < m
    · by_cases hd : 3 ∣ m
      · exact h1 r hl hd D hD (strict_grid_lower hm hd hl D hD)
      · exact h2 r hl hd D hD coarse
    · have he : r = 1 := by omega
      subst r
      simpa [m] using coarse

end OMA.R_oeis_a094087_R1_H1_R1

