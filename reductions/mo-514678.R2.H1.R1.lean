import OMAReductions.R_mo_514678_R2

-- Reduction mo-514678.R2.H1.R1 of step mo-514678.R2.H1
-- Credit: @Qwert-ly

namespace OMA.R_mo_514678_R2_H1_R1

open OMA.R_mo_514678_R2

/-- Folded-arm paths on dyadic sizes 8 * 2^j for j >= 2 (j = 0 and j = 1 are proved unconditionally). -/
def H1 : Prop := ∀ j : ℕ, 2 ≤ j →
  let m := 8 * 2 ^ j
  ∃ p : ℕ → ℕ,
    (∀ x : ℕ, 1 ≤ x → x ≤ m → ∃ i < m, p i = x) ∧
    (IsSquare ((p 0 : ℤ) ^ 2 - 4 * (p 1 : ℤ) * (p 0 : ℤ)) ∨
      IsSquare ((p 0 : ℤ) ^ 2 + 4 * (p 1 : ℤ) * (p 0 : ℤ))) ∧
    IsSquare (p (m - 1)) ∧
    ∀ i : ℕ, i + 2 < m →
      IsSquare ((p (i + 1) : ℤ) ^ 2 - 4 * (p i : ℤ) * (p (i + 2) : ℤ)) ∨
      IsSquare ((p (i + 1) : ℤ) ^ 2 + 4 * (p i : ℤ) * (p (i + 2) : ℤ))

/-- Complement folded-arm paths removing the dyadic multiples of 4 from [1, n]. -/
def H2 : Prop := ∀ j n : ℕ,
  let m := 8 * 2 ^ j
  105 < n → 6 * m ≤ n → n < 12 * m →
  ∃ p : ℕ → ℕ,
    (∀ x : ℕ, 1 ≤ x → x ≤ n → (¬ ∃ t : ℕ, 1 ≤ t ∧ t ≤ m ∧ x = 4 * t) → ∃ i < n - m, p i = x) ∧
    (IsSquare ((p 0 : ℤ) ^ 2 - 4 * (p 1 : ℤ) * (p 0 : ℤ)) ∨
      IsSquare ((p 0 : ℤ) ^ 2 + 4 * (p 1 : ℤ) * (p 0 : ℤ))) ∧
    IsSquare (p (n - m - 1)) ∧
    ∀ i : ℕ, i + 2 < n - m →
      IsSquare ((p (i + 1) : ℤ) ^ 2 - 4 * (p i : ℤ) * (p (i + 2) : ℤ)) ∨
      IsSquare ((p (i + 1) : ℤ) ^ 2 + 4 * (p i : ℤ) * (p (i + 2) : ℤ))

section

private def D (x y z : ℤ) : Prop := IsSquare (y ^ 2 - 4 * x * z)

private def Turn (x y z : ℤ) : Prop := D x y z ∨ IsSquare (y ^ 2 + 4 * x * z)

private def Arm (l : ℕ) (a : ℕ → ℕ) : Prop :=
  Turn (a 1) (a 0) (a 0) ∧ IsSquare (a (l - 1)) ∧
  ∀ i, i + 2 < l → Turn (a i) (a (i + 1)) (a (i + 2))

private def Small (m : ℕ) : Prop :=
  ∃ p : ℕ → ℕ, (∀ x, 1 ≤ x → x ≤ m → ∃ i < m, p i = x) ∧ Arm m p

private theorem small8 : Small 8 := by
  let p := fun i : ℕ => ([1, 6, 7, 2, 5, 3, 8, 4] : List ℕ).getD i 0
  refine ⟨p, ?_, Or.inr ⟨5, by unfold p; decide⟩, ⟨2, by unfold p; decide⟩, ?_⟩
  · intro x lo hi
    interval_cases x
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨3, by decide, rfl⟩
    · exact ⟨5, by decide, rfl⟩
    · exact ⟨7, by decide, rfl⟩
    · exact ⟨4, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩
    · exact ⟨6, by decide, rfl⟩
  · intro i hi
    have bound : i ≤ 5 := by omega
    interval_cases i
    · exact Or.inr ⟨8, by unfold p; decide⟩
    · exact Or.inl ⟨1, by unfold p; decide⟩
    · exact Or.inr ⟨12, by unfold p; decide⟩
    · exact Or.inl ⟨1, by unfold p; decide⟩
    · exact Or.inr ⟨13, by unfold p; decide⟩
    · exact Or.inl ⟨4, by unfold p; decide⟩

private theorem small16 : Small 16 := by
  let p := fun i : ℕ => ([9, 10, 1, 2, 15, 13, 6, 7, 5, 12, 4, 8, 3, 11, 14, 16] : List ℕ).getD i 0
  refine ⟨p, ?_, Or.inr ⟨21, by unfold p; decide⟩, ⟨4, by unfold p; decide⟩, ?_⟩
  · intro x lo hi
    interval_cases x
    · exact ⟨2, by decide, rfl⟩
    · exact ⟨3, by decide, rfl⟩
    · exact ⟨12, by decide, rfl⟩
    · exact ⟨10, by decide, rfl⟩
    · exact ⟨8, by decide, rfl⟩
    · exact ⟨6, by decide, rfl⟩
    · exact ⟨7, by decide, rfl⟩
    · exact ⟨11, by decide, rfl⟩
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨13, by decide, rfl⟩
    · exact ⟨9, by decide, rfl⟩
    · exact ⟨5, by decide, rfl⟩
    · exact ⟨14, by decide, rfl⟩
    · exact ⟨4, by decide, rfl⟩
    · exact ⟨15, by decide, rfl⟩
  · intro i hi
    have bound : i ≤ 13 := by omega
    interval_cases i
    · exact Or.inl ⟨8, by unfold p; decide⟩
    · exact Or.inr ⟨9, by unfold p; decide⟩
    · exact Or.inr ⟨8, by unfold p; decide⟩
    · exact Or.inl ⟨11, by unfold p; decide⟩
    · exact Or.inr ⟨23, by unfold p; decide⟩
    · exact Or.inr ⟨20, by unfold p; decide⟩
    · exact Or.inr ⟨13, by unfold p; decide⟩
    · exact Or.inr ⟨19, by unfold p; decide⟩
    · exact Or.inl ⟨8, by unfold p; decide⟩
    · exact Or.inr ⟨20, by unfold p; decide⟩
    · exact Or.inl ⟨4, by unfold p; decide⟩
    · exact Or.inr ⟨19, by unfold p; decide⟩
    · exact Or.inr ⟨17, by unfold p; decide⟩
    · exact Or.inr ⟨30, by unfold p; decide⟩

open Classical in
private noncomputable def step (x y z : ℤ) : ℤ := if D x y z then z else -z

private theorem step_sign (x y z : ℤ) : step x y z = z ∨ step x y z = -z := by
  unfold step
  split <;> simp

private theorem step_ok {x y z u v : ℤ} (hx : x = u ∨ x = -u)
    (hy : y = v ∨ y = -v) (h : Turn u v z) : D x y (step x y z) := by
  have alt : D x y z ∨ D x y (-z) := by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp only [D, neg_sq, mul_neg, neg_mul, neg_neg, sub_neg_eq_add] <;>
      first | exact h | exact Or.elim h Or.inr Or.inl
  unfold step
  split
  · assumption
  · exact alt.resolve_left (by assumption)

private noncomputable def signArm (a : ℕ → ℕ) : ℕ → ℤ
  | 0 => a 0
  | 1 => step (-(a 0 : ℤ)) (a 0) (a 1)
  | i + 2 => step (signArm a i) (signArm a (i + 1)) (a (i + 2))

private theorem signs (a : ℕ → ℕ) (i : ℕ) :
    signArm a i = a i ∨ signArm a i = -(a i : ℤ) := by
  match i with
  | 0 => exact Or.inl (by rw [signArm])
  | 1 => rw [signArm]; exact step_sign _ _ _
  | i + 2 => rw [signArm]; exact step_sign _ _ _

private def Signed (l : ℕ) (u : ℕ → ℤ) : Prop :=
  D (-u 0) (u 0) (u 1) ∧ IsSquare (u (l - 1)) ∧
  ∀ i, i + 2 < l → D (u i) (u (i + 1)) (u (i + 2))

private theorem negD {x y z : ℤ} (h : D x y z) : D (-x) (-y) (-z) := by
  simpa only [D, neg_sq, mul_neg, neg_mul, neg_neg] using h

private theorem orient {l : ℕ} {a : ℕ → ℕ} (h : Arm l a) :
    ∃ u, Signed l u ∧ ∀ i, u i = a i ∨ u i = -(a i : ℤ) := by
  obtain ⟨fold, ⟨r, hr⟩, turns⟩ := h
  let s := signArm a
  have f : D (-s 0) (s 0) (s 1) := by
    simp only [s, signArm]
    apply step_ok (u := (a 0 : ℤ)) (v := (a 0 : ℤ)) (Or.inr rfl) (Or.inl rfl)
    unfold Turn D at fold ⊢
    simpa only [mul_assoc, mul_comm, mul_left_comm] using fold
  have t (i : ℕ) (hi : i + 2 < l) : D (s i) (s (i + 1)) (s (i + 2)) := by
    unfold s
    rw [show signArm a (i + 2) = step (signArm a i) (signArm a (i + 1)) (a (i + 2))
        from by rw [signArm]]
    exact step_ok (signs a i) (signs a (i + 1)) (turns i hi)
  have sq : IsSquare (a (l - 1) : ℤ) := ⟨(r : ℤ), by rw [hr, Nat.cast_mul]⟩
  rcases signs a (l - 1) with pos | neg
  · exact ⟨s, ⟨f, by change IsSquare (signArm a (l - 1)); rw [pos]; exact sq, t⟩, signs a⟩
  · refine ⟨fun i => -s i, ⟨negD f, ?_, fun i hi => negD (t i hi)⟩, ?_⟩
    · change IsSquare (-signArm a (l - 1))
      rw [neg, neg_neg]
      exact sq
    · intro i
      have := signs a i
      dsimp only [s]
      omega

private theorem scaleD {x y z : ℤ} (h : D x y z) : D (4*x) (4*y) (4*z) := by
  obtain ⟨r, hr⟩ := h
  refine ⟨4*r, ?_⟩
  linear_combination 16 * hr

private theorem scale {l : ℕ} {u : ℕ → ℤ} (h : Signed l u) :
    Signed l (fun i => 4 * u i) := by
  obtain ⟨f, ⟨r, hr⟩, t⟩ := h
  refine ⟨?_, ⟨2*r, ?_⟩, fun i hi => scaleD (t i hi)⟩
  · simpa only [mul_neg] using scaleD f
  · dsimp only
    rw [hr]
    ring

private def folded (l : ℕ) (u : ℕ → ℤ) (i : ℕ) : ℤ :=
  if i < l then -u (l - 1 - i) else u (i - l)

private theorem mirror {x y z : ℤ} (h : D x y z) : D (-z) (-y) (-x) := by
  unfold D
  rw [show (-y)^2 - 4 * (-z) * (-x) = y^2 - 4*x*z by ring]
  exact h

private theorem inside {l : ℕ} {u : ℕ → ℤ} (h : Signed l u)
    (i : ℕ) (hi : i + 2 < 2*l) :
    D (folded l u i) (folded l u (i+1)) (folded l u (i+2)) := by
  unfold folded
  by_cases left : i + 2 < l
  · rw [if_pos (show i < l by omega), if_pos (show i+1 < l by omega), if_pos left]
    let k := l - 1 - (i + 2)
    rw [show l - 1 - i = k + 2 by omega, show l - 1 - (i+1) = k + 1 by omega]
    exact mirror (h.2.2 k (by omega))
  by_cases right : l ≤ i
  · rw [if_neg (show ¬ i < l by omega), if_neg (show ¬ i+1 < l by omega), if_neg (show ¬ i+2 < l by omega),
        show i + 1 - l = i - l + 1 by omega, show i + 2 - l = i - l + 2 by omega]
    exact h.2.2 (i-l) (by omega)
  by_cases mid : i + 1 < l
  · rw [if_pos (show i < l by omega), if_pos mid, if_neg left,
        show l - 1 - i = 1 by omega, show l - 1 - (i+1) = 0 by omega,
        show i + 2 - l = 0 by omega]
    simpa only [neg_neg] using mirror h.1
  · rw [if_pos (show i < l by omega), if_neg mid, if_neg left,
        show l - 1 - i = 0 by omega, show i + 1 - l = 0 by omega,
        show i + 2 - l = 1 by omega]
    exact h.1

private def joinArms (l m : ℕ) (u v : ℕ → ℤ) (i : ℕ) : ℤ :=
  if i < 2*l then folded l u i
  else if i = 2*l then 0 else folded m v (i - (2*l+1))

private theorem joined {l m : ℕ} {u v : ℕ → ℤ} (hl : 2 ≤ l) (hm : 2 ≤ m)
    (hu : Signed l u) (hv : Signed m v) (i : ℕ) (hi : i + 2 ≤ 2*(l+m)) :
    let a := joinArms l m u v
    D (a i) (a (i+1)) (a (i+2)) := by
  let a := joinArms l m u v
  have left (k : ℕ) (hk : k < 2*l) : a k = folded l u k := by
    simp only [a, joinArms, if_pos hk]
  have zero : a (2*l) = 0 := by simp [a, joinArms]
  have right (k : ℕ) (hk : 2*l < k) : a k = folded m v (k - (2*l+1)) := by
    simp [a, joinArms, not_lt.mpr hk.le, hk.ne']
  change D (a i) (a (i+1)) (a (i+2))
  by_cases h : i + 2 < 2*l
  · rw [left i (by omega), left (i+1) (by omega), left (i+2) h]
    exact inside hu i h
  by_cases g : 2*l < i
  · rw [right i g, right (i+1) (by omega), right (i+2) (by omega),
        show i+1-(2*l+1) = i-(2*l+1)+1 by omega,
        show i+2-(2*l+1) = i-(2*l+1)+2 by omega]
    exact inside hv (i-(2*l+1)) (by omega)
  by_cases e : i + 2 = 2*l
  · rw [e, zero]
    exact ⟨a (i+1), by ring⟩
  by_cases d : i = 2*l
  · rw [show a i = 0 from by rw [d, zero]]
    exact ⟨a (i+1), by ring⟩
  have first : a i = u (l-1) := by
    rw [left i (by omega), folded, if_neg (show ¬ i < l by omega), show i-l = l-1 by omega]
  have last : a (i+2) = -v (m-1) := by
    rw [right (i+2) (by omega), show i+2-(2*l+1) = 0 by omega, folded,
        if_pos (show 0 < m by omega), Nat.sub_zero]
  obtain ⟨r, hr⟩ := hu.2.1
  obtain ⟨t, ht⟩ := hv.2.1
  rw [first, last, show i+1 = 2*l by omega, zero, hr, ht]
  exact ⟨2*r*t, by ring⟩

-- Both signs occur in a fold, regardless of the orientation of the arm.
private theorem hit {l i : ℕ} {u : ℕ → ℤ} {z : ℤ} (hi : i < l)
    (hz : z = u i ∨ z = -u i) : ∃ k < 2*l, folded l u k = z := by
  rcases hz with rfl | rfl
  · refine ⟨l+i, by omega, ?_⟩
    rw [folded, if_neg (show ¬ l+i < l by omega), Nat.add_sub_cancel_left]
  · refine ⟨l-1-i, by omega, ?_⟩
    rw [folded, if_pos (show l-1-i < l by omega), show l-1-(l-1-i) = i by omega]

private theorem bijective {n : ℕ} {a : ℕ → ℤ}
    (cover : ∀ z : ℤ, -(n : ℤ) ≤ z → z ≤ n → ∃ i ≤ 2*n, a i = z) :
    Set.BijOn a (Set.Icc 0 (2*n)) (Set.Icc (-(n : ℤ)) n) := by
  have sub : Finset.Icc (-(n : ℤ)) n ⊆ (Finset.range (2*n+1)).image a := by
    intro z hz
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hz
    obtain ⟨i, hi, eq⟩ := cover z lo hi
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), eq⟩
  have card : (Finset.range (2*n+1)).card ≤ (Finset.Icc (-(n : ℤ)) n).card := by
    rw [Finset.card_range, Int.card_Icc]
    omega
  have eq := Finset.eq_of_subset_of_card_le sub (Finset.card_image_le.trans card)
  have maps : Set.MapsTo a (Set.Icc 0 (2*n)) (Set.Icc (-(n : ℤ)) n) := by
    intro i hi
    have bound := hi.2
    change -(n : ℤ) ≤ a i ∧ a i ≤ n
    apply Finset.mem_Icc.mp
    rw [eq]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
  have surj : Set.SurjOn a (Set.Icc 0 (2*n)) (Set.Icc (-(n : ℤ)) n) := by
    intro z hz
    obtain ⟨i, hi, e⟩ := cover z hz.1 hz.2
    exact ⟨i, ⟨Nat.zero_le _, hi⟩, e⟩
  refine ⟨maps, ?_, surj⟩
  refine Set.injOn_of_ncard_image_eq ?_ (Set.finite_Icc _ _)
  rw [Set.Subset.antisymm maps.image_subset surj, Set.ncard_Icc_nat,
      ← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]
  omega

private theorem dyadic (h : H1) (j : ℕ) : Small (8 * 2^j) := by
  match j with
  | 0 => exact small8
  | 1 => exact small16
  | k + 2 => exact h (k+2) (by omega)

end

theorem main : H1 → H2 → OMA.R_mo_514678_R2.H1 := by
  intro small complement
  apply OMA.R_mo_514678_R2.order_necessary
  intro n
  by_cases hn : n ≤ 105
  · exact OMA.R_mo_514678_R2.finite_cases n hn
  let j := Nat.log 2 (n / 48)
  let m := 8 * 2^j
  let l := n - m
  have powLo : 2^j ≤ n / 48 := Nat.pow_log_le_self 2 (x := n / 48) (by omega)
  have powHi : n / 48 < 2^(j+1) :=
    Nat.lt_pow_succ_log_self (show 1 < 2 by decide) (n / 48)
  rw [pow_succ] at powHi
  have lower : 6*m ≤ n := by unfold m; omega
  have upper : n < 12*m := by unfold m; omega
  have hm : 2 ≤ m := by
    have hp : 0 < (2:ℕ)^j := by positivity
    unfold m
    omega
  have hl : 2 ≤ l := by omega
  have total : l + m = n := by omega
  obtain ⟨q, cq, hq⟩ := dyadic small j
  obtain ⟨p, cp, hp⟩ := complement j n (by omega) lower upper
  obtain ⟨u, hu, su⟩ := orient (l := l) (a := p) hp
  obtain ⟨w, hw, sw⟩ := orient (l := m) (a := q) hq
  let v := fun i => 4 * w i
  let a := joinArms l m u v
  refine ⟨a, bijective ?_, ?_⟩
  · intro z lo hi
    by_cases zero : z = 0
    · exact ⟨2*l, by omega, by simp [a, joinArms, zero]⟩
    have mag : (z.natAbs : ℤ) = z ∨ (z.natAbs : ℤ) = -z := by
      rw [Int.natCast_natAbs]
      exact abs_choice z
    by_cases removed : ∃ t : ℕ, 1 ≤ t ∧ t ≤ m ∧ z.natAbs = 4*t
    · obtain ⟨t, ht, ht', eq⟩ := removed
      obtain ⟨i, hi, e⟩ := cq t ht ht'
      have sign := sw i
      have hz : z = v i ∨ z = -v i := by
        unfold v
        omega
      obtain ⟨k, hk, ek⟩ := hit (l := m) (u := v) (i := i) hi hz
      refine ⟨2*l+1+k, by omega, ?_⟩
      unfold a joinArms
      rw [if_neg (show ¬ 2*l+1+k < 2*l by omega),
          if_neg (show 2*l+1+k ≠ 2*l by omega), Nat.add_sub_cancel_left]
      exact ek
    · obtain ⟨i, hi, e⟩ := cp z.natAbs (by omega) (by omega) removed
      have sign := su i
      have hz : z = u i ∨ z = -u i := by omega
      obtain ⟨k, hk, ek⟩ := hit (l := l) (u := u) (i := i) hi hz
      exact ⟨k, by omega, by simpa only [a, joinArms, if_pos hk] using ek⟩
  · intro i hi bound
    have turn := joined hl hm hu (scale hw) (i-1) (by omega)
    change D (a (i-1)) (a (i-1+1)) (a (i-1+2)) at turn
    rw [show i-1+1 = i by omega, show i-1+2 = i+1 by omega] at turn
    exact turn

end OMA.R_mo_514678_R2_H1_R1
