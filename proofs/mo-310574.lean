import OMAStatements.S_mo_310574
import Mathlib

-- Problem: mo-310574
-- Upstream: https://mathoverflow.net/questions/310574
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_310574
open OMA.S_mo_310574

variable (H : NewtonHull)

def X (i : ℕ) := H.vx (i+1) - H.vx i
def Y (i : ℕ) := H.vy i - H.vy (i+1)

lemma xp {i : ℕ} (h : i < H.numEdges) : 0 < X H i :=
  Nat.sub_pos_of_lt (H.vx_strict i h)

lemma yp {i : ℕ} (h : i < H.numEdges) : 0 < Y H i :=
  Nat.sub_pos_of_lt (H.vy_strict i h)

lemma slope {i j : ℕ} (h : i < j) (hj : j < H.numEdges) :
    X H i * Y H j < X H j * Y H i := by
  induction j, h using Nat.le_induction with
  | base => exact H.convex i hj
  | succ k hk ih =>
    have a := ih (by omega)
    have b : X H k * Y H (k+1) < X H (k+1) * Y H k := H.convex k hj
    apply (Nat.mul_lt_mul_left (xp H (show k < H.numEdges by omega))).mp
    calc
      _ = X H i * (X H k * Y H (k+1)) := by ring
      _ < X H i * (X H (k+1) * Y H k) :=
        (Nat.mul_lt_mul_left (xp H (show i < H.numEdges by omega))).mpr b
      _ = X H (k+1) * (X H i * Y H k) := by ring
      _ < X H (k+1) * (X H k * Y H i) := (Nat.mul_lt_mul_left (xp H hj)).mpr a
      _ = _ := by ring

def V (i j : ℕ) := reesVal (edgeNormal H i) (H.vx j) (H.vy j)
def G (i : ℕ) := Nat.gcd (Y H i) (X H i)

lemma step (i j : ℕ) (hj : j < H.numEdges) :
    G H i * V H i (j+1) + X H i * Y H j =
    G H i * V H i j + X H j * Y H i := by
  have scale (k : ℕ) : G H i * V H i k = Y H i * H.vx k + X H i * H.vy k := by
    change G H i * (Y H i / G H i * H.vx k + X H i / G H i * H.vy k) = _
    unfold G
    rw [mul_add, ← mul_assoc, ← mul_assoc (Nat.gcd _ _), Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  have a : H.vx (j+1) = H.vx j + X H j := (Nat.add_sub_of_le (H.vx_strict j hj).le).symm
  have b : H.vy j = H.vy (j+1) + Y H j := (Nat.add_sub_of_le (H.vy_strict j hj).le).symm
  rw [scale, scale, a, b]
  ring

lemma minimumAt (i : ℕ) (hi : i < H.numEdges) :
    V H i i = V H i (i+1) ∧
    ∀ j, j ≤ H.numEdges → j ≠ i → j ≠ i+1 → V H i i < V H i j := by
  have g : 0 < G H i := Nat.gcd_pos_of_pos_left _ (yp H hi)
  have e : V H i i = V H i (i+1) :=
    Nat.mul_left_cancel g (Nat.add_right_cancel (step H i i hi).symm)
  refine ⟨e, ?_⟩
  intro j hj ne ne'
  by_cases lt : j < i
  · have aux : ∀ k, k ≤ i → V H i i ≤ V H i k := by
      intro k hk
      induction hk using Nat.decreasingInduction with
      | self => exact le_rfl
      | of_succ k hk ih =>
        apply ih.trans
        apply le_of_lt
        apply (Nat.mul_lt_mul_left g).mp
        have := step H i k (by omega)
        have := slope H hk hi
        omega
    apply lt_of_le_of_lt (aux (j+1) lt)
    apply (Nat.mul_lt_mul_left g).mp
    have := step H i j (by omega)
    have := slope H lt hi
    omega
  · have h : i+2 ≤ j := by omega
    induction j, h using Nat.le_induction with
    | base =>
      rw [e]
      apply (Nat.mul_lt_mul_left g).mp
      have st := step H i (i+1) (by omega)
      rw [Nat.add_assoc] at st
      norm_num at st
      have := slope H (show i < i+1 by omega) (by omega)
      omega
    | succ k hk ih =>
      apply lt_trans (ih (by omega) (by omega) (by omega) (by omega))
      apply (Nat.mul_lt_mul_left g).mp
      have := step H i k (by omega)
      have := slope H (show i < k by omega) (by omega)
      omega

variable (F : SmoothFan)

lemma relation (k : ℕ) (hk : 1 ≤ k) (h : k ≤ F.numExc) :
    (F.ray (k-1)).1 + (F.ray (k+1)).1 = selfIntNeg F k * (F.ray k).1 ∧
    (F.ray (k-1)).2 + (F.ray (k+1)).2 = selfIntNeg F k * (F.ray k).2 := by
  have a := F.unimodular (k-1) (by omega)
  rw [Nat.sub_add_cancel hk] at a
  have b := F.unimodular k h
  unfold selfIntNeg
  unfold det2 at *
  constructor
  · linear_combination -(F.ray (k+1)).1 * a - (F.ray (k-1)).1 * b
  · linear_combination -(F.ray (k+1)).2 * a - (F.ray (k-1)).2 * b

lemma ypos (k : ℕ) (hk : k ≤ F.numExc) : 0 < (F.ray (k+1)).2 := by
  by_cases h : k = F.numExc
  · rw [h, F.ray_last]
    decide
  exact (F.ray_pos _ (by omega) (by omega)).2

lemma squareStep (a b d t u v x y : ℤ)
    (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    (hr : t + v = b * u) (ha : u * x^2 ≤ t * a)
    (hd : d = a + b * y^2 - 2*x*y) :
    v * y^2 ≤ u * d ∧ (d = 0 → y = 0 ∧ a = 0) := by
  have q : 0 ≤ t * (u*d - v*y^2) := by
    calc
      _ = u * (t*a - u*x^2) + (u*x - t*y)^2 := by rw [hd, show v = b*u-t by omega]; ring
      _ ≥ 0 := add_nonneg (mul_nonneg hu.le (sub_nonneg.mpr ha)) (sq_nonneg _)
  have r := sub_nonneg.mp (nonneg_of_mul_nonneg_right q ht)
  refine ⟨r, fun h => ?_⟩
  have z : y = 0 := by
    by_contra hn
    have := mul_pos hv (sq_pos_of_ne_zero hn)
    rw [h, mul_zero] at r
    omega
  exact ⟨z, by simpa [z, h] using hd.symm⟩

def D (c : ℕ → ℤ) (n : ℕ) :=
  sumFrom1 n (fun k => selfIntNeg F k * (c k * c k)) -
    2 * sumFrom1 (n-1) (fun k => c k * c (k+1))

lemma bound (c : ℕ → ℤ) (n : ℕ) (hn : n+1 ≤ F.numExc) :
    (F.ray (n+2)).2 * c (n+1)^2 ≤ (F.ray (n+1)).2 * D F c (n+1) ∧
    (D F c (n+1) = 0 → ∀ k, 1 ≤ k → k ≤ n+1 → c k = 0) := by
  induction n with
  | zero =>
    have r := (relation F 1 le_rfl hn).2
    simp only [Nat.sub_self, F.ray_zero, zero_add] at r
    have e : D F c 1 = selfIntNeg F 1 * c 1 ^ 2 := by simp [D, sumFrom1, pow_two]
    have eq : (F.ray 2).2 * c 1^2 = (F.ray 1).2 * D F c 1 := by rw [r, e]; ring
    refine ⟨eq.le, ?_⟩
    intro h k hk hl
    have : k = 1 := by omega
    subst k
    rw [h, mul_zero] at eq
    exact (sq_eq_zero_iff.mp ((mul_eq_zero.mp eq).resolve_left (ypos F 1 hn).ne'))
  | succ n ih =>
    obtain ⟨a, z⟩ := ih (by omega)
    have r := (relation F (n+2) (by omega) hn).2
    have e : D F c (n+2) = D F c (n+1) + selfIntNeg F (n+2) * c (n+2)^2 -
        2*c (n+1)*c (n+2) := by
      unfold D
      simp only [show n+2-1 = n+1 by omega, Nat.add_sub_cancel, sumFrom1]
      ring
    obtain ⟨p, q⟩ := squareStep _ _ _ _ _ _ _ _
      (ypos F n (by omega)) (ypos F (n+1) (by omega)) (ypos F (n+2) hn) r a e
    refine ⟨p, ?_⟩
    intro h k hk hl
    obtain ⟨s, t⟩ := q h
    by_cases he : k = n+2
    · exact he.symm ▸ s
    exact z t k hk (by omega)

end OMA.Aux_mo_310574

open OMA.S_mo_310574 OMA.Aux_mo_310574

theorem OMA.solution : type_of% @OMA.S_mo_310574.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by decide⟩
  · intro H i hi
    exact ⟨Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left (X H i) (yp H hi)),
      minimumAt H i hi⟩
  · intro H i j hij hj he
    have a := (minimumAt H i (by omega)).2 (j+1) hj (by omega) (by omega)
    obtain ⟨e, b⟩ := minimumAt H j hj
    have d := b i (by omega) (by omega) (by omega)
    unfold V at a e d
    rw [he, ← e] at a
    exact lt_asymm a d
  · intro F k hk hl
    obtain ⟨a,b⟩ := relation F k hk hl
    have p := F.ray_pos k hk hl
    refine ⟨?_, a, b, fun t ht => mul_right_cancel₀ p.1.ne' (ht.symm.trans a)⟩
    have q : 0 ≤ (F.ray (k-1)).2 := by
      by_cases h : k = 1
      · simp [h, F.ray_zero]
      exact (F.ray_pos _ (by omega) (by omega)).2.le
    have pos := add_pos_of_nonneg_of_pos q (ypos F k hl)
    rw [b] at pos
    have := pos_of_mul_pos_left pos p.2.le
    change 1 ≤ selfIntNeg F k
    omega
  · intro u v w z a b c
    dsimp [det2] at *
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination b
    · linear_combination b
    · linear_combination a
    · linear_combination c
  · rintro F c ⟨k, hk, hl, ne⟩
    have h := F.numExc_pos
    have a := bound F c (F.numExc-1) (by omega)
    rw [Nat.sub_add_cancel h] at a
    have nz : D F c F.numExc ≠ 0 := fun e => ne (a.2 e k hk hl)
    have nn := nonneg_of_mul_nonneg_right
      ((mul_nonneg (ypos F (F.numExc-1+1) (by omega)).le (sq_nonneg _)).trans a.1)
      (F.ray_pos _ h le_rfl).2
    unfold D at nz nn
    unfold intForm
    omega
