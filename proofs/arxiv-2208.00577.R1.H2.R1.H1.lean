import OMAReductions.R_arxiv_2208_00577_R1_H2_R1

-- Credit: @longvvy

open OMA.S_arxiv_2208_00577

-- Write r = 4*m + 2*e + 1 with e ∈ {0,1}. The maximality condition
-- singles out the first coordinate for e = 0 and the last for e = 1.
namespace FourRows

private abbrev Point := ℕ × ℕ × ℕ

private def valid (m e : ℕ) (p : Point) : Prop :=
  p.1 ≤ m ∧ p.2.1 ≤ p.1 + m + e ∧ p.2.2 ≤ p.2.1 + m + e

private def size (p : Point) := p.1 + p.2.1 + p.2.2

private def deg (m e : ℕ) (p : Point) :=
  let a := p.1
  let b := p.2.1
  let c := p.2.2
  min (m - a) (b - (a + e)) + (a + e - (b + 1)) +
    (min (m - a) (c - (a + e)) + min (m + e + a - b) (a + e - (c + 1))) +
    (min (m + e + a - b) (c - (b + e)) + (b + e - (c + 1)))

private def edge (e : ℕ) (p : Point) := if e = 0 then p.1 else p.2.2

-- On the boundary the map interchanges area and dinv. In the interior
-- it lowers area by one, preserving degree.
private def moveOne (m a b c : ℕ) : Point :=
  if a = 0 then
    if m ≤ c then (0, 2*m-c, 2*m-b)
    else if b+c ≤ m then
      (if b ≤ c then m+b-c else m+1+c-b, 2*m-b-c, 3*m-b-c)
    else
      (if b ≤ c then 2*m-2*c else 2*m+1-2*b, m, 3*m-b-c)
  else if b ≤ m then (b, c, a-1)
  else if a+m < c then (a, b, c-1)
  else if b ≤ c+m+1 then (a, c, b-1)
  else (c+1, a-1, b-1)

private def moveThree (m a b c : ℕ) : Point :=
  if c = 0 then
    if m < b then (2*m+1-b, 2*m+1-a, 0)
    else if a+b ≤ m then
      (if b ≤ a then m+b-a else m+1+a-b, 2*m+1-a-b, 3*m+2-a-b)
    else
      (m, 3*m+2-a-b, if b ≤ a then 2*m+1-2*a else 2*m+2-2*b)
  else if c ≤ m+1 then (c-1, a, b)
  else if c ≤ a+m+2 then (a, c-1, b)
  else if m < b then (a, b, c-1)
  else (b-1, c-1, a+1)

private def move (m e : ℕ) (p : Point) : Point :=
  if e = 0 then moveOne m p.1 p.2.1 p.2.2 else moveThree m p.1 p.2.1 p.2.2

set_option maxHeartbeats 4000000 in
private lemma move_inj {m e : ℕ} (he : e ≤ 1) {p q : Point}
    (hp : valid m e p) (hq : valid m e q) (h : move m e p = move m e q) : p = q := by
  obtain ⟨a,b,c⟩ := p
  obtain ⟨x,y,z⟩ := q
  simp only [valid, Prod.mk.injEq] at hp hq ⊢
  interval_cases e <;> simp [move, moveOne, moveThree] at h <;>
    split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

private lemma bound {m e : ℕ} (he : e ≤ 1) {p : Point} (hp : valid m e p) :
    size p + deg m e p ≤ 6*m + 3*e := by
  obtain ⟨a,b,c⟩ := p
  simp only [valid] at hp
  have aux : a+e-(b+1) + (a+e-(c+1)) + (b+e-(c+1)) + c ≤ 3*m+2*e := by omega
  simp only [size, deg]
  have h₁ := min_le_left (m-a) (b-(a+e))
  have h₂ := min_le_left (m-a) (c-(a+e))
  have h₃ := min_le_right (m+e+a-b) (a+e-(c+1))
  have h₄ := min_le_left (m+e+a-b) (c-(b+e))
  omega

-- Each minimum in the degree formula caps a difference. Restoring the
-- four discarded parts leaves a sum of three pairwise contributions.
private def delta (e a b : ℕ) := (b-(a+e)) + (a+e-(b+1))

private def total (e : ℕ) (p : Point) :=
  delta e p.1 p.2.1 + delta e p.1 p.2.2 + delta e p.2.1 p.2.2

private def cut (m e : ℕ) (p : Point) :=
  (p.2.1-(m+e)) + (p.2.2-(m+e)) + (p.2.1-(m+p.2.2+1)) +
    (p.2.2-(m+2*e+p.1))

private lemma cost {m e : ℕ} {p : Point} (hp : valid m e p) :
    deg m e p + cut m e p = total e p := by
  obtain ⟨a,b,c⟩ := p
  simp only [valid] at hp
  have h₁ : min (m-a) (b-(a+e)) + (b-(m+e)) = b-(a+e) := by omega
  have h₂ : min (m-a) (c-(a+e)) + (c-(m+e)) = c-(a+e) := by omega
  have h₃ : min (m+e+a-b) (a+e-(c+1)) + (b-(m+c+1)) = a+e-(c+1) := by omega
  have h₄ : min (m+e+a-b) (c-(b+e)) + (c-(m+2*e+a)) = c-(b+e) := by omega
  simp only [deg, cut, total, delta]
  conv_rhs => rw [← h₁, ← h₂, ← h₃, ← h₄]
  ac_rfl

private def good (m e : ℕ) (p q : Point) : Prop :=
  valid m e q ∧ deg m e q = deg m e p ∧
    size p + deg m e p ≤ 6*m + 3*e ∧
    (if edge e p = 0 then size q + size p + deg m e p = 6*m + 3*e
     else size q + 1 = size p)

private lemma good_of_cost {m e : ℕ} (he : e ≤ 1) {p q : Point} (hp : valid m e p)
    (hq : valid m e q)
    (hd : total e q + cut m e p = total e p + cut m e q)
    (hs : if edge e p = 0 then size q + size p + total e p = 6*m + 3*e + cut m e p
          else size q + 1 = size p) :
    good m e p q := by
  rw [← cost hp, ← cost hq] at hd
  refine ⟨hq, by omega, bound he hp, ?_⟩
  rw [← cost hp] at hs
  split_ifs at * <;> omega

set_option maxHeartbeats 900000 in
private lemma move_good {m e : ℕ} (he : e ≤ 1) {p : Point}
    (hp : valid m e p) : good m e p (move m e p) := by
  obtain ⟨a,b,c⟩ := p
  have hv := hp
  simp only [valid] at hv
  interval_cases e <;> simp [move, moveOne, moveThree] <;>
    split_ifs <;> refine good_of_cost he hp ?_ ?_ ?_
  all_goals simp [valid, size, total, delta, cut, edge]
  all_goals try split
  all_goals try simp (disch := omega) only [Nat.sub_eq_zero_of_le]
  all_goals omega

-- The three coordinates are the deficits of the successive partial sums
-- from the three integral bounds under the diagonal.
private def pt {r : ℕ} (m e : ℕ) (x : Steps r 4) : Point :=
  (m - (x 0).val, 2*m+e - ((x 0).val + (x 1).val),
    3*m+2*e - ((x 0).val + (x 1).val + (x 2).val))

private lemma dyck {r m e : ℕ} (hr : r = 4*m+2*e+1) (he : e ≤ 1) (x : Steps r 4) :
    IsDyck x ↔ (x 0).val + (x 1).val + (x 2).val + (x 3).val = r ∧
      (x 0).val ≤ m ∧ (x 0).val + (x 1).val ≤ 2*m+e ∧
      (x 0).val + (x 1).val + (x 2).val ≤ 3*m+2*e := by
  simp [IsDyck, Fin.sum_univ_four, Fin.forall_fin_succ, heightThrough]
  omega

private lemma maximal {r m e : ℕ} (hr : r = 4*m+2*e+1) (he : e ≤ 1)
    {x : Steps r 4} (hx : IsDyck x) : IsMaximal x ↔ edge e (pt m e x) = 0 := by
  rw [dyck hr he] at hx
  simp [IsMaximal, Fin.exists_fin_succ, heightThrough, Fin.sum_univ_four, edge, pt]
  split <;> omega

private lemma cells {r m e : ℕ} (hr : r = 4*m+2*e+1) (_he : e ≤ 1) :
    triangleCells r 4 = 6*m+3*e := by
  simp [triangleCells, Fin.sum_univ_four]
  omega

private lemma area_pt {r m e : ℕ} (hr : r = 4*m+2*e+1) (he : e ≤ 1)
    {x : Steps r 4} (hx : IsDyck x) : area x = size (pt m e x) := by
  rw [dyck hr he] at hx
  simp [area, cells hr he, Fin.sum_univ_four, size, pt]
  omega

private lemma pt_valid {r m e : ℕ} (hr : r = 4*m+2*e+1) (he : e ≤ 1)
    {x : Steps r 4} (hx : IsDyck x) : valid m e (pt m e x) := by
  rw [dyck hr he] at hx
  simp only [valid, pt]
  omega

private lemma pt_inj {r m e : ℕ} (hr : r = 4*m+2*e+1) (he : e ≤ 1)
    {x y : Steps r 4} (hx : IsDyck x) (hy : IsDyck y)
    (h : pt m e x = pt m e y) : x = y := by
  rw [dyck hr he] at hx hy
  simp only [pt, Prod.mk.injEq] at h
  funext i
  fin_cases i <;> apply Fin.ext <;> dsimp <;> omega

private lemma realize {r m e : ℕ} (hr : r = 4*m+2*e+1) (he : e ≤ 1)
    {p : Point} (hp : valid m e p) : ∃ x : Steps r 4, IsDyck x ∧ pt m e x = p := by
  obtain ⟨a,b,c⟩ := p
  simp only [valid] at hp
  refine ⟨![⟨m-a, by omega⟩, ⟨m+e+a-b, by omega⟩, ⟨m+e+b-c, by omega⟩,
    ⟨m+1+c, by omega⟩], ?_⟩
  rw [dyck hr he]
  simp [pt]
  omega

private lemma excess_term (z : ℤ) (u v x y : ℕ)
    (lo : 4*((v : ℤ)-u)-4 < z) (hi : z < 4*((v : ℤ)-u)) :
    min (if z < 0 then x else y) (z.natAbs / 4) =
      min x (u-v) + min y (v-(u+1)) := by
  split <;> omega

private lemma degree_pt {r m e : ℕ} (hr : r = 4*m+2*e+1) (he : e ≤ 1)
    {x : Steps r 4} (hx : IsDyck x) : degree x = deg m e (pt m e x) := by
  rw [dyck hr he] at hx
  let a := m - (x 0).val
  let b := 2*m+e - ((x 0).val + (x 1).val)
  let c := 3*m+2*e - ((x 0).val + (x 1).val + (x 2).val)
  have h0 : (x 0).val = m-a := by dsimp [a]; omega
  have h1 : (x 1).val = m+e+a-b := by dsimp [a,b]; omega
  have h2 : (x 2).val = m+e+b-c := by dsimp [b,c]; omega
  have h11 : scaledExcess x 1 1 = 4*((x 1).val : ℤ) - r := by
    simp [scaledExcess, Fin.sum_univ_four]
  have h12 : scaledExcess x 1 2 = 4*((x 1).val + ((x 2).val : ℤ)) - r*2 := by
    simp [scaledExcess, Fin.sum_univ_four]
  have h22 : scaledExcess x 2 2 = 4*((x 2).val : ℤ) - r := by
    simp [scaledExcess, Fin.sum_univ_four]
  change degree x = deg m e (a,b,c)
  simp [degree, Fin.sum_univ_four]
  rw [excess_term (scaledExcess x 1 1) b (a+e) _ _ (by rw [h11]; dsimp [a,b]; omega)
        (by rw [h11]; dsimp [a,b]; omega),
      excess_term (scaledExcess x 1 2) c (a+e) _ _ (by rw [h12]; dsimp [a,c]; omega)
        (by rw [h12]; dsimp [a,c]; omega),
      excess_term (scaledExcess x 2 2) c (b+e) _ _ (by rw [h22]; dsimp [b,c]; omega)
        (by rw [h22]; dsimp [b,c]; omega)]
  rw [min_eq_right (show a+e-(b+1) ≤ (x 1).val by omega),
      min_eq_right (show b+e-(c+1) ≤ (x 2).val by omega), h0, h1]
  rfl

private noncomputable abbrev Q : Bivariate := MvPolynomial.X 0
private noncomputable abbrev T : Bivariate := MvPolynomial.X 1

private lemma qmul (a b : ℕ) : Q * qtMonomial a b = qtMonomial (a+1) b := by
  simp only [qtMonomial, Q, pow_succ']
  ring

private lemma tmul (a b : ℕ) : T * qtMonomial a b = qtMonomial a (b+1) := by
  simp only [qtMonomial, T, pow_succ']
  ring

private lemma telescope (l u n : ℕ) (h : l ≤ u) (hu : u ≤ n+1) :
    (Q-T) * (∑ k ∈ Finset.Ico l u, qtMonomial k (n-k)) =
      qtMonomial u (n+1-u) - qtMonomial l (n+1-l) := by
  rw [Finset.mul_sum, ← Finset.sum_Ico_sub (fun k => qtMonomial k (n+1-k)) h]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_Ico] at hk
  rw [sub_mul, qmul, tmul, show n+1-(k+1) = n-k by omega, show n+1-k = n-k+1 by omega]

-- Multiplication by q-t leaves just the two endpoints, even for a negative string.
private lemma endpoints (a b : ℕ) :
    (Q-T) * symString a b = Q * qtMonomial b a - T * qtMonomial a b := by
  rw [qmul, tmul]
  unfold symString
  split
  · rw [← Finset.Ico_add_one_right_eq_Icc, telescope _ _ _ (by omega) (by omega),
        show a+b+1-(b+1) = a by omega, show a+b+1-a = b+1 by omega]
  · have hi : Finset.Ioo b a = Finset.Ico (b+1) a := by
      ext i
      simp only [Finset.mem_Ioo, Finset.mem_Ico]
      omega
    rw [hi, mul_neg, telescope _ _ _ (by omega) (by omega), neg_sub,
        show a+b+1-(b+1) = a by omega, show a+b+1-a = b+1 by omega]

private lemma pointwise {r m e : ℕ} (hr : r = 4*m+2*e+1) (he : e ≤ 1)
    {x y : Steps r 4} (hx : IsDyck x) (hy : IsDyck y)
    (h : pt m e y = move m e (pt m e x)) [Decidable (IsMaximal x)] :
    Q * qtMonomial (area y) (dinv y) = T * qtMonomial (area x) (dinv x) +
      (if IsMaximal x then (Q-T) * symString (area x) (dinv x) else 0) := by
  have hg := move_good he (pt_valid hr he hx)
  rw [← h] at hg
  obtain ⟨_, hd, hb, hs⟩ := hg
  have hd' : degree y = degree x := by rw [degree_pt hr he hy, degree_pt hr he hx, hd]
  rw [← area_pt hr he hy, ← area_pt hr he hx, ← degree_pt hr he hx] at hs
  rw [← area_pt hr he hx, ← degree_pt hr he hx] at hb
  by_cases hm : IsMaximal x
  · rw [if_pos hm, endpoints]
    rw [if_pos ((maximal hr he hx).mp hm)] at hs
    have ha : area y = dinv x := by unfold dinv; rw [cells hr he]; omega
    have hi : dinv y = area x := by unfold dinv; rw [cells hr he]; omega
    rw [ha, hi]
    abel
  · rw [if_neg hm, add_zero, qmul, tmul]
    rw [if_neg (mt (maximal hr he hx).mpr hm)] at hs
    have hi : dinv y = dinv x + 1 := by unfold dinv; rw [cells hr he]; omega
    rw [hs, hi]

private theorem four {r m e : ℕ} (hr : r = 4*m+2*e+1) (he : e ≤ 1) :
    (∑ x ∈ paths r 4, qtMonomial (area x) (dinv x)) =
      ∑ x ∈ maximalPaths r 4, symString (area x) (dinv x) := by
  classical
  have mem (x : Steps r 4) : x ∈ paths r 4 ↔ IsDyck x := by simp [paths]
  have ex (x : Steps r 4) (hx : x ∈ paths r 4) :
      ∃ y ∈ paths r 4, pt m e y = move m e (pt m e x) := by
    obtain ⟨y, hy, h⟩ := realize hr he (move_good he (pt_valid hr he ((mem x).mp hx))).1
    exact ⟨y, (mem y).mpr hy, h⟩
  choose! f hf hpt using ex
  have finj : Set.InjOn f ↑(paths r 4) := by
    intro x hx y hy h
    apply pt_inj hr he ((mem x).mp hx) ((mem y).mp hy)
    apply move_inj he (pt_valid hr he ((mem x).mp hx)) (pt_valid hr he ((mem y).mp hy))
    rw [← hpt x hx, ← hpt y hy, h]
  have him : (paths r 4).image f = paths r 4 := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.image_subset_iff.mpr hf
    · exact (Finset.card_image_of_injOn finj).ge
  have hid : (∑ x ∈ paths r 4, Q * qtMonomial (area (f x)) (dinv (f x))) =
      ∑ x ∈ paths r 4, (T * qtMonomial (area x) (dinv x) +
        if IsMaximal x then (Q-T) * symString (area x) (dinv x) else 0) :=
    Finset.sum_congr rfl (fun x hx =>
      pointwise hr he ((mem x).mp hx) ((mem _).mp (hf x hx)) (hpt x hx))
  rw [← Finset.sum_image (f := fun x : Steps r 4 => Q * qtMonomial (area x) (dinv x)) finj,
    him, Finset.sum_add_distrib, ← Finset.sum_filter,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hid
  have hqt : Q - T ≠ 0 := sub_ne_zero.mpr fun h => absurd (MvPolynomial.X_injective h) (by decide)
  apply mul_left_cancel₀ hqt
  rw [sub_mul, hid, add_sub_cancel_left]
  rfl

end FourRows

open FourRows

theorem OMA.solution : OMA.R_arxiv_2208_00577_R1_H2_R1.H1 := by
  intro r hr hc
  have ho : ¬ 2 ∣ r := by
    intro h
    have hd := Nat.dvd_gcd h (show 2 ∣ 4 by decide)
    rw [hc.gcd_eq_one] at hd
    omega
  rcases (show r = 4*(r/4)+2*0+1 ∨ r = 4*(r/4)+2*1+1 by omega) with h | h
  · exact four (m := r/4) (e := 0) h (by decide)
  · exact four (m := r/4) (e := 1) h (by decide)
