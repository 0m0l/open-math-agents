import OMAReductions.R_oeis_a261176_R2

/-!
# Divisor sets with bounded centered moments

Only divisors 2 through floor(n²/2) need to be selected. Their intersections
have prescribed cardinalities. A deficit inequality on a translated six
by six window certifies the individual moment bounds up through order six.
These alone settle orders one through four. Orders five and six require
ruling out simultaneous excesses below 12 and 209 respectively.

For an external computation, the masks for prime powers suffice. Every
other mask is an intersection. Identity of all intersection counts implies
identity of the counts of exact membership patterns by inclusion-exclusion.
Thus one can search without distinguishing labels with identical patterns.

Credit: @connoranderson
-/

open Finset OMA.S_oeis_a261176
open scoped Classical

namespace OMA.R_oeis_a261176_R2_H2_R1

/-- Sending a coordinate into the translated six-cell window cannot lose
any of the deficit below a squared radius of 9*c^2. -/
lemma wrap (c : ℕ) (hc : 0 < c) (a x : ℤ) (hx : 0 ≤ x) (hx' : x < c) :
    (c * ((a + 2) % 6 - 2) - x)^2 = (c * a - x)^2 ∨
    9 * (c : ℤ)^2 ≤ (c * a - x)^2 := by
  have cp : (0 : ℤ) < c := by exact_mod_cast hc
  by_cases hn : -2 ≤ a ∧ a ≤ 3
  · left
    rw [Int.emod_eq_of_lt (by omega : 0 ≤ a + 2) (by omega : a + 2 < 6)]
    ring
  right
  rcases lt_or_ge a (-2) with h|h
  · have h₁ : (c : ℤ) * a - x ≤ -3 * c := by
      nlinarith [mul_le_mul_of_nonneg_left (show a ≤ -3 by omega) cp.le]
    nlinarith [mul_nonneg (show 0 ≤ -3*(c : ℤ) - (c*a-x) by omega)
      (show 0 ≤ -3*(c : ℤ) - (c*a-x) + 6*c by omega)]
  · have h₁ : 3 * (c : ℤ) ≤ c * a - x := by
      nlinarith [mul_le_mul_of_nonneg_left (show 4 ≤ a by omega) cp.le]
    nlinarith [mul_nonneg (show 0 ≤ (c : ℤ)*a-x-3*c by omega)
      (show 0 ≤ (c : ℤ)*a-x+3*c by omega)]

lemma deficit {n : ℕ} (hn : n ≤ 6) (c : ℕ) (hc : 0 < c)
    (P : Finset (Fin n × Fin n)) (X Y t : ℤ) (ht : t ≤ 9 * (c : ℤ)^2) :
    (∑ p ∈ P, (t - (((c : ℤ) * p.1.val - X)^2 + (c * (p.2.val : ℤ) - Y)^2))) ≤
    ∑ p : Fin 6 × Fin 6, max (t -
      ((c * ((p.1.val : ℤ) - 2) - X % c)^2 + (c * ((p.2.val : ℤ) - 2) - Y % c)^2)) 0 := by
  have cp : (0 : ℤ) < c := by exact_mod_cast hc
  let u (Z : ℤ) (i : Fin n) : Fin 6 :=
    ⟨((i.val - Z / c + 2) % 6).toNat, by omega⟩
  have ui (Z : ℤ) : Function.Injective (u Z) := by
    intro i j h
    have a := congrArg Fin.val h
    dsimp [u] at a
    apply Fin.ext
    omega
  let v (p : Fin n × Fin n) := (u X p.1, u Y p.2)
  have vi : Function.Injective v := fun _ _ h =>
    Prod.ext (ui _ (congrArg Prod.fst h)) (ui _ (congrArg Prod.snd h))
  have hu (Z : ℤ) (i : Fin n) :
      (c * (((u Z i).val : ℤ) - 2) - Z % c)^2 = (c * (i.val : ℤ) - Z)^2 ∨
      9 * (c : ℤ)^2 ≤ (c * (i.val : ℤ) - Z)^2 := by
    have h := wrap c hc (i.val - Z / c) (Z % c)
      (Int.emod_nonneg _ cp.ne') (Int.emod_lt_of_pos _ cp)
    have he : (c : ℤ) * (i.val - Z / c) - Z % c = c * i.val - Z := by
      rw [mul_sub]
      linarith [Int.emod_add_mul_ediv Z c]
    rw [he] at h
    dsimp [u]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (6 : ℤ) ≠ 0))]
    exact h
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (P.image v))
    (fun _ _ _ => le_max_right _ _))
  rw [sum_image vi.injOn]
  refine sum_le_sum fun p _ => ?_
  dsimp [v]
  rcases hu X p.1 with ex|ex
  · rcases hu Y p.2 with ey|ey
    · rw [ex, ey]
      exact le_max_left _ _
    · exact le_trans (by linarith [sq_nonneg (c * (p.1.val : ℤ) - X)]) (le_max_right _ _)
  · exact le_trans (by linarith [sq_nonneg (c * (p.2.val : ℤ) - Y)]) (le_max_right _ _)

/-- Sum the truncated quadratic at the residue of the actual coordinate sums. -/
lemma ball_bound {n : ℕ} (hn : n ≤ 6) (c : ℕ) (hc : 0 < c)
    (P : Finset (Fin n × Fin n)) (hP : P.card = c) (L : ℤ) (T : Finset ℤ)
    (cert : ∀ x y : Fin c, ∃ t ∈ T, t ≤ 9 * (c : ℤ)^2 ∧
      (∑ p : Fin 6 × Fin 6, max (t -
        ((c * ((p.1.val : ℤ) - 2) - x.val)^2 + (c * ((p.2.val : ℤ) - 2) - y.val)^2)) 0)
        ≤ c * (t - L)) :
    L ≤ (P.card : ℤ) * (∑ p ∈ P, ((p.1.val : ℤ)^2 + (p.2.val : ℤ)^2)) -
      (∑ p ∈ P, (p.1.val : ℤ))^2 - (∑ p ∈ P, (p.2.val : ℤ))^2 := by
  let X := ∑ p ∈ P, (p.1.val : ℤ)
  let Y := ∑ p ∈ P, (p.2.val : ℤ)
  have cp : (0 : ℤ) < c := by exact_mod_cast hc
  let r (Z : ℤ) : Fin c := ⟨(Z % c).toNat, by
    have := Int.emod_lt_of_pos Z cp
    omega⟩
  obtain ⟨t, _, ht, h⟩ := cert (r X) (r Y)
  dsimp [r] at h
  simp only [Int.toNat_of_nonneg (Int.emod_nonneg _ cp.ne')] at h
  have he := (deficit hn c hc P X Y t ht).trans h
  have row (p : Fin n × Fin n) :
      (t - ((c * (p.1.val : ℤ) - X)^2 + (c * (p.2.val : ℤ) - Y)^2)) =
      (t - X^2 - Y^2) + (2 * c * X) * p.1.val + (2 * c * Y) * p.2.val -
        (c : ℤ)^2 * ((p.1.val : ℤ)^2 + (p.2.val : ℤ)^2) := by ring
  simp only [row, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
    ← mul_sum, hP] at he
  rw [hP, sum_add_distrib]
  apply le_of_mul_le_mul_left _ cp
  dsimp [X,Y] at he
  linarith only [he]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
lemma disk2 : ∀ x y : Fin 2, ∃ t ∈ ({2} : Finset ℤ),
    t ≤ 9 * (2 : ℤ)^2 ∧
    (∑ p : Fin 6 × Fin 6, max (t -
      ((2 * ((p.1.val : ℤ) - 2) - x.val)^2 + (2 * ((p.2.val : ℤ) - 2) - y.val)^2)) 0)
      ≤ 2 * (t - 1) := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
lemma disk3 : ∀ x y : Fin 3, ∃ t ∈ ({7} : Finset ℤ),
    t ≤ 9 * (3 : ℤ)^2 ∧
    (∑ p : Fin 6 × Fin 6, max (t -
      ((3 * ((p.1.val : ℤ) - 2) - x.val)^2 + (3 * ((p.2.val : ℤ) - 2) - y.val)^2)) 0)
      ≤ 3 * (t - 4) := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
lemma disk4 : ∀ x y : Fin 4, ∃ t ∈ ({16} : Finset ℤ),
    t ≤ 9 * (4 : ℤ)^2 ∧
    (∑ p : Fin 6 × Fin 6, max (t -
      ((4 * ((p.1.val : ℤ) - 2) - x.val)^2 + (4 * ((p.2.val : ℤ) - 2) - y.val)^2)) 0)
      ≤ 4 * (t - 8) := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
lemma disk5 : ∀ x y : Fin 5, ∃ t ∈ ({39, 42, 50} : Finset ℤ),
    t ≤ 9 * (5 : ℤ)^2 ∧
    (∑ p : Fin 6 × Fin 6, max (t -
      ((5 * ((p.1.val : ℤ) - 2) - x.val)^2 + (5 * ((p.2.val : ℤ) - 2) - y.val)^2)) 0)
      ≤ 5 * (t - 20) := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
lemma disk6 : ∀ x y : Fin 6, ∃ t ∈ ({63} : Finset ℤ),
    t ≤ 9 * (6 : ℤ)^2 ∧
    (∑ p : Fin 6 × Fin 6, max (t -
      ((6 * ((p.1.val : ℤ) - 2) - x.val)^2 + (6 * ((p.2.val : ℤ) - 2) - y.val)^2)) 0)
      ≤ 6 * (t - 33) := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
lemma disk7 : ∀ x y : Fin 7, ∃ t ∈ ({100} : Finset ℤ),
    t ≤ 9 * (7 : ℤ)^2 ∧
    (∑ p : Fin 6 × Fin 6, max (t -
      ((7 * ((p.1.val : ℤ) - 2) - x.val)^2 + (7 * ((p.2.val : ℤ) - 2) - y.val)^2)) 0)
      ≤ 7 * (t - 52) := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
lemma disk8 : ∀ x y : Fin 8, ∃ t ∈ ({148, 144} : Finset ℤ),
    t ≤ 9 * (8 : ℤ)^2 ∧
    (∑ p : Fin 6 × Fin 6, max (t -
      ((8 * ((p.1.val : ℤ) - 2) - x.val)^2 + (8 * ((p.2.val : ℤ) - 2) - y.val)^2)) 0)
      ≤ 8 * (t - 78) := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
lemma disk9 : ∀ x y : Fin 9, ∃ t ∈ ({200} : Finset ℤ),
    t ≤ 9 * (9 : ℤ)^2 ∧
    (∑ p : Fin 6 × Fin 6, max (t -
      ((9 * ((p.1.val : ℤ) - 2) - x.val)^2 + (9 * ((p.2.val : ℤ) - 2) - y.val)^2)) 0)
      ≤ 9 * (t - 108) := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
lemma disk12 : ∀ x y : Fin 12, ∃ t ∈ ({480} : Finset ℤ),
    t ≤ 9 * (12 : ℤ)^2 ∧
    (∑ p : Fin 6 × Fin 6, max (t -
      ((12 * ((p.1.val : ℤ) - 2) - x.val)^2 + (12 * ((p.2.val : ℤ) - 2) - y.val)^2)) 0)
      ≤ 12 * (t - 264) := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
lemma disk18 : ∀ x y : Fin 18, ∃ t ∈ ({1845, 1794} : Finset ℤ),
    t ≤ 9 * (18 : ℤ)^2 ∧
    (∑ p : Fin 6 × Fin 6, max (t -
      ((18 * ((p.1.val : ℤ) - 2) - x.val)^2 + (18 * ((p.2.val : ℤ) - 2) - y.val)^2)) 0)
      ≤ 18 * (t - 925) := by
  decide +kernel

lemma small_ball {n : ℕ} (hn : n ≤ 6) (d : ℕ) (hd : d ∈ Icc 2 (n^2/2))
    (P : Finset (Fin n × Fin n)) (hP : P.card = n^2 / d) :
    ([0,0,1,4,8,20,33,52,78,108,0,0,264,0,0,0,0,0,925] : List ℤ).getD (n^2 / d) 0 ≤
      (P.card : ℤ) * (∑ p ∈ P, ((p.1.val : ℤ)^2 + (p.2.val : ℤ)^2)) -
      (∑ p ∈ P, (p.1.val : ℤ))^2 - (∑ p ∈ P, (p.2.val : ℤ))^2 := by
  have hs : ∀ a : Fin 7, ∀ b : Fin 19, 2 ≤ b.val → b.val ≤ a.val^2 / 2 →
      a.val^2 / b.val ∈ ({2,3,4,5,6,7,8,9,12,18} : Finset ℕ) := by decide +kernel
  obtain ⟨hl,hu⟩ := mem_Icc.mp hd
  have hn2 : n^2 ≤ 36 := by nlinarith
  have h := hs ⟨n, by omega⟩ ⟨d, by omega⟩ hl hu
  change n^2 / d ∈ ({2,3,4,5,6,7,8,9,12,18} : Finset ℕ) at h
  simp only [mem_insert, mem_singleton] at h
  rcases h with h|h|h|h|h|h|h|h|h|h
  · rw [h] at hP ⊢
    exact ball_bound hn 2 (by decide) P hP 1 _ disk2
  · rw [h] at hP ⊢
    exact ball_bound hn 3 (by decide) P hP 4 _ disk3
  · rw [h] at hP ⊢
    exact ball_bound hn 4 (by decide) P hP 8 _ disk4
  · rw [h] at hP ⊢
    exact ball_bound hn 5 (by decide) P hP 20 _ disk5
  · rw [h] at hP ⊢
    exact ball_bound hn 6 (by decide) P hP 33 _ disk6
  · rw [h] at hP ⊢
    exact ball_bound hn 7 (by decide) P hP 52 _ disk7
  · rw [h] at hP ⊢
    exact ball_bound hn 8 (by decide) P hP 78 _ disk8
  · rw [h] at hP ⊢
    exact ball_bound hn 9 (by decide) P hP 108 _ disk9
  · rw [h] at hP ⊢
    exact ball_bound hn 12 (by decide) P hP 264 _ disk12
  · rw [h] at hP ⊢
    exact ball_bound hn 18 (by decide) P hP 925 _ disk18

/-- The count is valid for every divisor, including those above the grid size. -/
lemma multiple_count {n : ℕ} (f : Fin n × Fin n → ℕ) (hf : Function.Injective f)
    (hr : ∀ p, 1 ≤ f p ∧ f p ≤ n^2) (d : ℕ) :
    (univ.filter fun p => d ∣ f p).card = n^2 / d := by
  let g := fun p => f p - 1
  have gi : Function.Injective g := by
    intro p q h
    dsimp [g] at h
    apply hf
    have := hr p
    have := hr q
    omega
  have hall : univ.image g = range (n^2) := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨p, _, rfl⟩ := mem_image.mp hy
      rw [mem_range]
      dsimp [g]
      have := hr p
      omega
    · rw [card_image_of_injective _ gi]
      simp [pow_two]
  rw [← Nat.card_multiples, ← card_image_of_injective _ gi]
  congr 1
  ext k
  rw [mem_image, mem_filter]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hg : g p + 1 = f p := Nat.sub_add_cancel (hr p).1
    exact ⟨hall ▸ mem_image_of_mem g (mem_univ p), hg.symm ▸ (mem_filter.mp hp).2⟩
  · rintro ⟨hk, hd⟩
    rw [← hall] at hk
    obtain ⟨p, _, rfl⟩ := mem_image.mp hk
    have hg : g p + 1 = f p := Nat.sub_add_cancel (hr p).1
    exact ⟨p, mem_filter.mpr ⟨mem_univ _, hg ▸ hd⟩, rfl⟩

lemma profile {n : ℕ} (f : Fin n × Fin n → ℕ) (hf : Function.Injective f)
    (hr : ∀ p, 1 ≤ f p ∧ f p ≤ n^2) (S : Finset ℕ) :
    (univ.filter fun p : Fin n × Fin n =>
      ∀ d ∈ S, p ∈ (univ.filter fun q => d ∣ f q)).card = n^2 / S.lcm id := by
  rw [← multiple_count f hf hr (S.lcm id)]
  congr 1
  ext p
  simp [Finset.lcm_dvd_iff]

lemma split_score {n : ℕ} (hn : 1 ≤ n) (f : Fin n × Fin n → ℕ)
    (hf : Function.Injective f) (hr : ∀ p, 1 ≤ f p ∧ f p ≤ n^2) :
    let M := fun P : Finset (Fin n × Fin n) =>
      (P.card : ℤ) * (∑ p ∈ P, ((p.1.val : ℤ)^2 + (p.2.val : ℤ)^2)) -
      (∑ p ∈ P, (p.1.val : ℤ))^2 - (∑ p ∈ P, (p.2.val : ℤ))^2
    let A := fun d : ℕ => (d.totient : ℤ) * M (univ.filter fun p => d ∣ f p)
    (∑ d ∈ Icc 1 (n^2), A d) = M univ + ∑ d ∈ Icc 2 (n^2/2), A d := by
  intro M A
  have hl : 1 ≤ n^2 := by nlinarith
  have hs : insert 1 (Icc 2 (n^2/2)) ⊆ Icc 1 (n^2) := by
    intro i hi
    simp only [mem_insert, mem_Icc] at hi ⊢
    omega
  have he : (∑ d ∈ insert 1 (Icc 2 (n^2/2)), A d) = ∑ d ∈ Icc 1 (n^2), A d := by
    refine sum_subset hs ?_
    intro d hd h
    simp only [mem_Icc, mem_insert, not_or] at hd h
    have hp : (univ.filter fun p => d ∣ f p).card = 1 := by
      rw [multiple_count f hf hr]
      have h₁ := Nat.div_pos hd.2 hd.1
      have h₂ : n^2 / d < 2 := (Nat.div_lt_iff_lt_mul hd.1).mpr (by omega)
      omega
    obtain ⟨p, heq⟩ := card_eq_one.mp hp
    dsimp only [A]
    rw [heq]
    simp [M]
  rw [← he, sum_insert (by simp)]
  have ha : A 1 = M univ := by simp [A]
  rw [ha]

/-- Exclude simultaneous low-excess families at order 5. The budget for a
strict improvement is 11. -/
def H1 : Prop :=
  let n := 5
  let M := fun P : Finset (Fin n × Fin n) =>
    (P.card : ℤ) * (∑ p ∈ P, ((p.1.val : ℤ)^2 + (p.2.val : ℤ)^2)) -
      (∑ p ∈ P, (p.1.val : ℤ))^2 - (∑ p ∈ P, (p.2.val : ℤ))^2
  let D := Icc 2 (n^2 / 2)
  let L := fun d : ℕ => ([0,0,1,4,8,20,33,52,78,108,0,0,264,0,0,0,0,0,925] : List ℤ).getD (n^2 / d) 0
  let gap : ℤ := 12
  ∀ P : ℕ → Finset (Fin n × Fin n),
    (∀ S ⊆ D, (univ.filter fun p => ∀ d ∈ S, p ∈ P d).card = n^2 / S.lcm id) →
    (∀ d ∈ D, let e := (d.totient : ℤ) * (M (P d) - L d)
              0 ≤ e ∧ e < gap) →
    gap ≤ ∑ d ∈ D, (d.totient : ℤ) * (M (P d) - L d)

/-- Exclude simultaneous low-excess families at order 6. The budget for a
strict improvement is 208. -/
def H2 : Prop :=
  let n := 6
  let M := fun P : Finset (Fin n × Fin n) =>
    (P.card : ℤ) * (∑ p ∈ P, ((p.1.val : ℤ)^2 + (p.2.val : ℤ)^2)) -
      (∑ p ∈ P, (p.1.val : ℤ))^2 - (∑ p ∈ P, (p.2.val : ℤ))^2
  let D := Icc 2 (n^2 / 2)
  let L := fun d : ℕ => ([0,0,1,4,8,20,33,52,78,108,0,0,264,0,0,0,0,0,925] : List ℤ).getD (n^2 / d) 0
  let gap : ℤ := 209
  ∀ P : ℕ → Finset (Fin n × Fin n),
    (∀ S ⊆ D, (univ.filter fun p => ∀ d ∈ S, p ∈ P d).card = n^2 / S.lcm id) →
    (∀ d ∈ D, let e := (d.totient : ℤ) * (M (P d) - L d)
              0 ≤ e ∧ e < gap) →
    gap ≤ ∑ d ∈ D, (d.totient : ℤ) * (M (P d) - L d)

/-- For higher orders choose lower bounds for each individual class and
exclude simultaneous sets in the resulting finite windows. -/
def H3 : Prop := ∀ n : ℕ, 7 ≤ n → n ≤ 23 →
  let M := fun P : Finset (Fin n × Fin n) =>
    (P.card : ℤ) * (∑ p ∈ P, ((p.1.val : ℤ)^2 + (p.2.val : ℤ)^2)) -
      (∑ p ∈ P, (p.1.val : ℤ))^2 - (∑ p ∈ P, (p.2.val : ℤ))^2
  let D := Icc 2 (n^2 / 2)
  ∃ L : ℕ → ℤ, (∀ d ∈ D, ∀ P : Finset (Fin n × Fin n),
    P.card = n^2 / d → L d ≤ M P) ∧
    let gap := (data.getD (n-1) 0 : ℤ) -
      (M univ + ∑ d ∈ D, (d.totient : ℤ) * L d)
    ∀ P : ℕ → Finset (Fin n × Fin n),
      (∀ S ⊆ D, (univ.filter fun p => ∀ d ∈ S, p ∈ P d).card = n^2 / S.lcm id) →
      (∀ d ∈ D, let e := (d.totient : ℤ) * (M (P d) - L d)
                0 ≤ e ∧ e < gap) →
      gap ≤ ∑ d ∈ D, (d.totient : ℤ) * (M (P d) - L d)

/-- A strict improvement forces *every* divisor into its own short list. -/
lemma transfer (n : ℕ) (hn : 1 ≤ n) (f : Fin n × Fin n → ℕ)
    (hf : Function.Injective f) (hr : ∀ p, 1 ≤ f p ∧ f p ≤ n^2) (L : ℕ → ℤ) :
  let M := fun P : Finset (Fin n × Fin n) =>
    (P.card : ℤ) * (∑ p ∈ P, ((p.1.val : ℤ)^2 + (p.2.val : ℤ)^2)) -
      (∑ p ∈ P, (p.1.val : ℤ))^2 - (∑ p ∈ P, (p.2.val : ℤ))^2
  let D := Icc 2 (n^2 / 2)
  let gap := (data.getD (n-1) 0 : ℤ) -
    (M univ + ∑ d ∈ D, (d.totient : ℤ) * L d)
  (∀ d ∈ D, ∀ P : Finset (Fin n × Fin n), P.card = n^2 / d → L d ≤ M P) →
  (
    ∀ P : ℕ → Finset (Fin n × Fin n),
      (∀ S ⊆ D, (univ.filter fun p => ∀ d ∈ S, p ∈ P d).card = n^2 / S.lcm id) →
      (∀ d ∈ D, let e := (d.totient : ℤ) * (M (P d) - L d)
                0 ≤ e ∧ e < gap) →
      gap ≤ ∑ d ∈ D, (d.totient : ℤ) * (M (P d) - L d)) →
  (data.getD (n-1) 0 : ℤ) ≤ ∑ d ∈ Icc 1 (n^2),
    (d.totient : ℤ) * M (univ.filter fun p => d ∣ f p) := by
  intro M D gap hl test
  let P := fun d : ℕ => univ.filter fun p => d ∣ f p
  let e := fun d : ℕ => (d.totient : ℤ) * (M (P d) - L d)
  have hnn : ∀ d ∈ D, 0 ≤ e d := by
    intro d hd
    exact mul_nonneg (Int.natCast_nonneg _)
      (sub_nonneg.mpr (hl d hd (P d) (multiple_count f hf hr d)))
  have hg : gap ≤ ∑ d ∈ D, e d := by
    by_contra! bad
    refine (not_le_of_gt bad) (test P (fun S _ => profile f hf hr S) ?_)
    intro d hd
    exact ⟨hnn d hd, lt_of_le_of_lt (single_le_sum hnn hd) bad⟩
  change (data.getD (n-1) 0 : ℤ) ≤ ∑ d ∈ Icc 1 (n^2), (d.totient : ℤ) * M (P d)
  refine le_trans ?_ (split_score hn f hf hr).ge
  change (data.getD (n-1) 0 : ℤ) ≤ M univ + ∑ d ∈ D, (d.totient : ℤ) * M (P d)
  simp only [gap, e, mul_sub, sum_sub_distrib] at hg
  linarith

set_option maxHeartbeats 0 in
lemma cost_gap (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 6) :
  let M := fun P : Finset (Fin n × Fin n) =>
    (P.card : ℤ) * (∑ p ∈ P, ((p.1.val : ℤ)^2 + (p.2.val : ℤ)^2)) -
      (∑ p ∈ P, (p.1.val : ℤ))^2 - (∑ p ∈ P, (p.2.val : ℤ))^2
  let D := Icc 2 (n^2 / 2)
  let L := fun d : ℕ => ([0,0,1,4,8,20,33,52,78,108,0,0,264,0,0,0,0,0,925] : List ℤ).getD (n^2 / d) 0
  let gap := (data.getD (n-1) 0 : ℤ) -
    (M univ + ∑ d ∈ D, (d.totient : ℤ) * L d)
  gap = if n = 5 then 12 else if n = 6 then 209 else 0 := by
  interval_cases n <;> decide +kernel

theorem main : H1 → H2 → H3 → OMA.R_oeis_a261176_R2.H2 := by
  intro h₁ h₂ h₃ n hn hu f hf hr
  by_cases hs : n ≤ 6
  · let L := fun d : ℕ => ([0,0,1,4,8,20,33,52,78,108,0,0,264,0,0,0,0,0,925] : List ℤ).getD (n^2 / d) 0
    refine transfer n hn f hf hr L (fun d hd P hP => small_ball hs d hd P hP) ?_
    have h := cost_gap n hn hs
    dsimp only at h ⊢
    unfold L
    rw [h]
    by_cases h5 : n = 5
    · subst n
      exact h₁
    by_cases h6 : n = 6
    · subst n
      exact h₂
    simp only [if_neg h5, if_neg h6]
    intro P _ hp
    exact sum_nonneg fun d hd => (hp d hd).1
  · obtain ⟨L,hl,test⟩ := h₃ n (by omega) hu
    exact transfer n hn f hf hr L hl test

end OMA.R_oeis_a261176_R2_H2_R1
