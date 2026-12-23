import OMAStatements.S_oeis_a240825

/-!
# Reduction of the Hofstadter mortality conjecture (OEIS A240825)

An immortal recurrence at delays (dn, dk) restricts along the multiples of d to
an immortal recurrence at (n,k). This reduces the mortality direction to
coprime pairs. For the ratio-four direction we construct all scaled solutions
from the slow (4,1) solution by an affine formula on each block.

The simultaneous bounds on one-step and three-step increments of the base
sequence follow Balamohan, Kuznetsov and Tanny, *On the Behavior of a Variant of
Hofstadter's Q-Sequence*, Sections 2 and 5
(https://cs.uwaterloo.ca/journals/JIS/VOL10/Tanny/tanny3.html).
-/

namespace HofstadterMortality

open OMA.S_oeis_a240825

private theorem scale_down {d n k : ℕ} (hd : 0 < d) (hk : 0 < k) (hkn : k ≤ n)
    (h : Immortal (d*n) (d*k)) : Immortal n k := by
  obtain ⟨f, hinit, hrec⟩ := h
  let g (i : ℕ) := f (d*i) / d
  have hscaled (i : ℕ) (hi : 0 < i) : f (d*i) = d * g i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hin : i ≤ n
      · rw [hinit _ (Nat.mul_pos hd hi) (Nat.mul_le_mul_left _ hin)]
        simp [g, hinit _ (Nat.mul_pos hd hi) (Nat.mul_le_mul_left _ hin), Nat.mul_div_cancel_left _ hd]
      · obtain ⟨hkp, hkl, hnp, hnl, hfi⟩ :=
          hrec (d*i) (Nat.mul_lt_mul_of_pos_left (by omega) hd)
        simp only [← Nat.mul_sub_left_distrib, ih (i-k) (by omega) (by omega),
          ih (i-n) (by omega) (by omega)] at hkp hkl hnp hnl hfi
        have hx : 0 < i-g (i-k) ∧ i-g (i-k) < i := by
          have hpos : 0 < g (i-k) := Nat.pos_of_ne_zero (by
            intro he
            simp [he] at hkp)
          have hlt : g (i-k) < i := (Nat.mul_lt_mul_left hd).mp hkl
          omega
        have hy : 0 < i-g (i-n) ∧ i-g (i-n) < i := by
          have hpos : 0 < g (i-n) := Nat.pos_of_ne_zero (by
            intro he
            simp [he] at hnp)
          have hlt : g (i-n) < i := (Nat.mul_lt_mul_left hd).mp hnl
          omega
        simp only [← Nat.mul_sub_left_distrib, ih _ hx.2 hx.1, ih _ hy.2 hy.1,
          ← Nat.mul_add] at hfi
        change f (d*i) = d*(f (d*i)/d)
        rw [hfi, Nat.mul_div_cancel_left _ hd]
  refine ⟨g, ?_, ?_⟩
  · intro i hi hin
    change f (d*i)/d = i
    rw [hinit _ (Nat.mul_pos hd hi) (Nat.mul_le_mul_left _ hin), Nat.mul_div_cancel_left _ hd]
  · intro i hin
    obtain ⟨hkp, hkl, hnp, hnl, hfi⟩ := hrec (d*i) (Nat.mul_lt_mul_of_pos_left hin hd)
    simp only [← Nat.mul_sub_left_distrib, hscaled (i-k) (by omega),
      hscaled (i-n) (by omega)] at hkp hkl hnp hnl hfi
    have hpk : 0 < g (i-k) := Nat.pos_of_ne_zero (by
      intro he
      simp [he] at hkp)
    have hpn : 0 < g (i-n) := Nat.pos_of_ne_zero (by
      intro he
      simp [he] at hnp)
    have hlk := (Nat.mul_lt_mul_left hd).mp hkl
    have hln := (Nat.mul_lt_mul_left hd).mp hnl
    simp only [← Nat.mul_sub_left_distrib,
      hscaled _ (by omega : 0 < i-g (i-k)), hscaled _ (by omega : 0 < i-g (i-n)),
      hscaled i (by omega), ← Nat.mul_add] at hfi
    exact ⟨hpk, hlk, hpn, hln, (Nat.mul_left_cancel hd hfi)⟩

private theorem reduce_coprime
    (H : ∀ n k : ℕ, 0 < k → k ≤ n → n.Coprime k → Immortal n k → n = 2*k ∨ n = 4*k)
    {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) (hi : Immortal n k) : n = 2*k ∨ n = 4*k := by
  let d := n.gcd k
  let a := n/d
  let b := k/d
  have hd : 0 < d := Nat.gcd_pos_of_pos_right _ hk
  have ha : d*a = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hb : d*b = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hb0 : 0 < b := Nat.pos_of_ne_zero (by
    intro h
    simp [h] at hb
    omega)
  have hab : b ≤ a := (Nat.mul_le_mul_left_iff hd).mp (by simpa only [ha,hb] using hkn)
  have hc : a.Coprime b := Nat.coprime_div_gcd_div_gcd hd
  have hs := scale_down hd hb0 hab (by simpa only [ha,hb] using hi)
  rcases H a b hb0 hab hc hs with he | he
  · left
    rw [← ha, ← hb, he, mul_left_comm]
  · right
    rw [← ha, ← hb, he, mul_left_comm]

end HofstadterMortality

namespace HofstadterMortality

open OMA.S_oeis_a240825

private def Step (g : ℕ → ℕ) (j : ℕ) : Prop :=
  g (j-1) ≤ g j ∧ g j ≤ g (j-1)+1

private def slope (g : ℕ → ℕ) (j : ℕ) : ℕ := g (j+1) - g j

private def blockLift (g : ℕ → ℕ) (k x : ℕ) : ℕ :=
  let j := (x-1)/k+1
  let r := (x-1)%k+1
  k*g j - (k-r)*slope g j

private theorem block_eval (g : ℕ → ℕ) {k j r : ℕ}
    (hj : 0 < j) (hr : 0 < r) (hrk : r ≤ k) :
    blockLift g k (k*(j-1)+r) = k*g j - (k-r)*slope g j := by
  have hk : 0 < k := by omega
  have hx : k*(j-1)+r-1 = k*(j-1)+(r-1) := by omega
  have hdiv : (k*(j-1)+(r-1))/k = j-1 := by
    rw [Nat.mul_add_div hk, Nat.div_eq_of_lt (by omega : r-1 < k), Nat.add_zero]
  have hmod : (k*(j-1)+(r-1))%k = r-1 := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : r-1 < k)]
  simp [blockLift, hx, hdiv, hmod, Nat.sub_add_cancel hj, Nat.sub_add_cancel hr]

private theorem block_end (g : ℕ → ℕ) {k j : ℕ} (hk : 0 < k) (hj : 0 < j) :
    blockLift g k (k*j) = k*g j := by
  rw [show k*j = k*(j-1)+k by rw [← Nat.mul_succ]; congr 1; omega,
    block_eval g hj hk le_rfl, Nat.sub_self, zero_mul, Nat.sub_zero]

private theorem block_sub {k j r b : ℕ} (hb : b < j) :
    k*(j-1)+r-k*b = k*(j-b-1)+r := by
  have he : j-1 = (j-b-1)+b := by omega
  calc
    k*(j-1)+r-k*b = k*((j-b-1)+b)+r-k*b := by rw [← he]
    _ = _ := by rw [Nat.mul_add]; omega

private theorem block_ramp {k b r : ℕ} (hb : 0 < b) (hr : r ≤ k) :
    k*b - (k-r) = k*(b-1)+r := by
  have he : k*b = k*(b-1)+k := by rw [← Nat.mul_succ]; congr 1; omega
  omega

private theorem block_parent (g : ℕ → ℕ) {j d : ℕ} (hd : d < j)
    (hp : 0 < g (j-d)) (hlt : g (j-d) < j)
    (hstep : ∀ t, 0 < t → Step g t) :
    slope g (j-g (j-d)) * (1-slope g (j-d)) =
      g (j+1-g (j+1-d)) - g (j-g (j-d)) := by
  have x := hstep (j+1-d) (by omega)
  have he : j+1-d-1 = j-d := by omega
  rw [Step, he] at x
  have hx : g (j+1-d) = g (j-d) ∨ g (j+1-d) = g (j-d)+1 := by omega
  rcases hx with hx | hx
  · have hy : j+1-g (j-d) = j-g (j-d)+1 := by omega
    simp only [slope, show j-d+1=j+1-d by omega, hx, hy, Nat.sub_self, Nat.sub_zero, Nat.mul_one, Nat.add_sub_cancel_left, Nat.mul_zero]
  · have hy : j+1-(g (j-d)+1) = j-g (j-d) := by omega
    simp only [slope, show j-d+1=j+1-d by omega, hx, hy, Nat.sub_self, Nat.sub_zero, Nat.mul_one, Nat.add_sub_cancel_left, Nat.mul_zero]

private theorem slope_recurrence (g : ℕ → ℕ)
    (hpos : ∀ i, 0 < i → 0 < g i ∧ g i ≤ i)
    (hstep : ∀ i, 0 < i → Step g i)
    (hrec : ∀ i, 4 < i → g i = g (i-g (i-1))+g (i-g (i-4)))
    {j : ℕ} (hj : 4 < j) :
    slope g j =
      slope g (j-g (j-1)) * (1-slope g (j-1)) +
      slope g (j-g (j-4)) * (1-slope g (j-4)) := by
  have h1 := hpos (j-1) (by omega)
  have h4 := hpos (j-4) (by omega)
  rw [block_parent g (by omega : 1 < j) h1.1 (by omega) hstep,
    block_parent g (by omega : 4 < j) h4.1 (by omega) hstep]
  have hx : g (j-g (j-1)) ≤ g (j+1-g (j+1-1)) := by
    have hs := hstep j (by omega)
    have ha : j+1-1 = j := by omega
    rw [Step] at hs
    rw [ha]
    have he : j+1-g j = j-g (j-1) ∨ j+1-g j = j-g (j-1)+1 := by omega
    rcases he with h | h
    · rw [h]
    · rw [h]
      simpa [Step] using (hstep (j-g (j-1)+1) (by omega)).1
  have hy : g (j-g (j-4)) ≤ g (j+1-g (j+1-4)) := by
    have hs := hstep (j+1-4) (by omega)
    rw [Step, show j+1-4-1 = j-4 by omega] at hs
    have he : j+1-g (j+1-4) = j-g (j-4) ∨
        j+1-g (j+1-4) = j-g (j-4)+1 := by omega
    rcases he with h | h
    · rw [h]
    · rw [h]
      simpa [Step] using (hstep (j-g (j-4)+1) (by omega)).1
  unfold slope
  rw [hrec j hj, hrec (j+1) (by omega)]
  omega

private theorem lift_parent (g : ℕ → ℕ) {k j r d : ℕ}
    (hd0 : 0 < d) (hd : d < j) (hr : 0 < r) (hrk : r ≤ k)
    (hpos : ∀ i, 0 < i → 0 < g i ∧ g i ≤ i)
    (hstep : ∀ i, 0 < i → Step g i)
    (x : ℕ) (hx : x=k*(j-1)+r) :
    0 < blockLift g k (x-k*d) ∧ blockLift g k (x-k*d) < x ∧
    blockLift g k (x-blockLift g k (x-k*d)) = k*g (j-g (j-d)) -
      (k-r)*(slope g (j-g (j-d)) * (1-slope g (j-d))) := by
  have hk : 0 < k := by omega
  let b := g (j-d)
  have hb := hpos (j-d) (by omega)
  have hbj : b < j := by
    change g (j-d) < j
    omega
  have hs := hstep (j-d+1) (by omega)
  have hsl : slope g (j-d) ≤ 1 := by
    unfold Step at hs
    rw [Nat.add_sub_cancel] at hs
    unfold slope
    omega
  have hbound : k*b < x := by
    rw [hx]
    have := Nat.mul_le_mul_left k (show b ≤ j-1 by omega)
    omega
  have hval := block_eval g (j := j-d) (by omega) hr hrk
  rw [hx] at hbound
  rw [hx, block_sub hd, hval]
  change 0 < k*b-(k-r)*slope g (j-d) ∧
    k*b-(k-r)*slope g (j-d) < k*(j-1)+r ∧ _
  have hsCases : slope g (j-d) = 0 ∨ slope g (j-d) = 1 := by omega
  rcases hsCases with hs0 | hs1
  · simp only [hs0, Nat.mul_zero, Nat.sub_zero, Nat.mul_one]
    refine ⟨Nat.mul_pos hk hb.1, hbound, ?_⟩
    rw [block_sub hbj, block_eval g (by omega : 0 < j-b) hr hrk]
  · simp only [hs1, Nat.mul_one, Nat.sub_self, Nat.mul_zero, Nat.sub_zero]
    have he := block_ramp (k := k) hb.1 hrk
    refine ⟨by rw [he]; omega, lt_of_le_of_lt (Nat.sub_le ..) hbound, ?_⟩
    rw [he, show k*(j-1)+r-(k*(b-1)+r) = k*(j-b) by
      rw [Nat.add_sub_add_right, ← Nat.mul_sub_left_distrib]
      congr 1
      omega, block_end g hk (by omega : 0 < j-b)]

private theorem slope_bound (g : ℕ → ℕ) (hstep : ∀ i, 0 < i → Step g i) (t : ℕ) :
    slope g t ≤ 1 := by
  have ht := hstep (t+1) (by omega)
  rw [Step, Nat.add_sub_cancel] at ht
  unfold slope
  omega

private theorem lift_four {k : ℕ} (hk : 0 < k) (g : ℕ → ℕ)
    (hinit : ∀ i, 1 ≤ i → i ≤ 4 → g i = i)
    (hpos : ∀ i, 0 < i → 0 < g i ∧ g i ≤ i)
    (hstep : ∀ i, 0 < i → Step g i)
    (hrec : ∀ i, 4 < i → g i = g (i-g (i-1))+g (i-g (i-4))) :
    Immortal (4*k) k := by
  have h5 : g 5 = 5 := by
    rw [hrec 5 (by decide), hinit 4 (by decide) (by decide), hinit 1 (by decide) (by decide)]
    norm_num [hinit]
  have hs_init (j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4) : slope g j = 1 := by
    unfold slope
    rw [hinit j hj hj4, show g (j+1) = j+1 by
      by_cases he : j=4
      · simpa [he] using h5
      · exact hinit _ (by omega) (by omega)]
    omega
  let F := blockLift g k
  have hrepr (x : ℕ) (hx : 0 < x) :
      ∃ j r : ℕ, 0 < j ∧ 0 < r ∧ r ≤ k ∧ x = k*(j-1)+r := by
    refine ⟨(x-1)/k+1, (x-1)%k+1, Nat.succ_pos _, Nat.succ_pos _,
      by have := Nat.mod_lt (x-1) hk; omega, ?_⟩
    rw [Nat.add_sub_cancel, ← Nat.add_assoc, Nat.add_comm (k*((x-1)/k)), Nat.mod_add_div]
    omega
  refine ⟨F, ?_, ?_⟩
  · intro x hx hbound
    obtain ⟨j,r,hj,hr,hrk,hx'⟩ := hrepr x hx
    have hj4 : j ≤ 4 := by
      by_contra h
      have h' := Nat.mul_le_mul_left k (show 4 ≤ j-1 by omega)
      rw [Nat.mul_comm 4 k] at hbound
      omega
    change blockLift g k x = x
    rw [hx', block_eval g hj hr hrk, hinit j hj hj4, hs_init j hj hj4, Nat.mul_one,
      block_ramp hj hrk]
  · intro x hx
    obtain ⟨j,r,hj,hr,hrk,hx'⟩ := hrepr x (by omega)
    have hj4 : 4 < j := by
      by_contra h
      have h' := Nat.mul_le_mul_left k (show j-1+1 ≤ 4 by omega)
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm k 4] at h'
      omega
    have h1 := lift_parent g (d := 1) (by decide) (by omega) hr hrk hpos hstep x hx'
    have h4 := lift_parent g (d := 4) (by decide) hj4 hr hrk hpos hstep x hx'
    rw [Nat.mul_one] at h1
    rw [Nat.mul_comm k 4] at h4
    refine ⟨h1.1,h1.2.1,h4.1,h4.2.1,?_⟩
    dsimp only [F]
    rw [h1.2.2, h4.2.2]
    conv_lhs => rw [hx', block_eval g hj hr hrk, hrec j hj4, slope_recurrence g hpos hstep hrec hj4,
      Nat.mul_add, Nat.mul_add]
    have room (a b : ℕ) (ha : 0 < a) (hb : b ≤ 1) : (k-r)*b ≤ k*a :=
      Nat.mul_le_mul (Nat.sub_le _ _) (hb.trans ha)
    have room' (d : ℕ) (hd : 0 < d) (hdj : d < j) :
        (k-r)*(slope g (j-g (j-d))*(1-slope g (j-d))) ≤ k*g (j-g (j-d)) := by
      have hgd := (hpos (j-d) (by omega)).2
      exact room _ _ (hpos _ (by omega)).1
        (Nat.mul_le_mul (slope_bound g hstep _) (Nat.sub_le _ _))
    have ha := room' 1 (by decide) (by omega)
    have hb := room' 4 (by decide) hj4
    omega

end HofstadterMortality

namespace HofstadterMortality

private def prefixFour : List ℕ := [0, 1, 2, 3, 4, 5, 5, 6, 6, 7, 8, 8, 9, 9, 10, 11, 11, 11, 12, 12, 13, 14, 14, 15, 15, 16, 17, 17, 17, 18, 18, 19, 20, 20, 21, 21, 22, 22, 22, 23, 23, 24, 25, 25, 26, 26, 27, 27, 28, 29, 29, 29, 30, 30, 31, 32]

/-- Truncated subtraction makes the recursive calls total. Their indices are positive below. -/
private def coreFour (i : ℕ) : ℕ :=
  if h : i < 56 then
    prefixFour[i]?.getD 0
  else
    coreFour (i-1-(coreFour (i-1)-1)) + coreFour (i-1-(coreFour (i-4)-1))
termination_by i
decreasing_by all_goals omega

private def Valid (g : ℕ → ℕ) (i : ℕ) : Prop := 0 < g i ∧ g i ≤ i

private def Wide (g : ℕ → ℕ) (i : ℕ) : Prop :=
  g (i-3)+1 ≤ g i ∧ g i ≤ g (i-3)+2

private def Branch (g : ℕ → ℕ) (i d : ℕ) : ℕ := g (i - g (i-d))

private theorem core_small (i : ℕ) (h : i < 56) :
    coreFour i = prefixFour[i]?.getD 0 := by rw [coreFour, dif_pos h]

private theorem core_rule (i : ℕ) (hi : 4 < i)
    (h1 : 0 < coreFour (i-1)) (h4 : 0 < coreFour (i-4)) :
    coreFour i = Branch coreFour i 1 + Branch coreFour i 4 := by
  by_cases h : i < 56
  · interval_cases i <;> norm_num [Branch, core_small, prefixFour]
  · conv_lhs => rw [coreFour, dif_neg h]
    have hleft : i-1-(coreFour (i-1)-1) = i-coreFour (i-1) := by omega
    have hright : i-1-(coreFour (i-4)-1) = i-coreFour (i-4) := by omega
    simp only [Branch, hleft, hright]

private theorem mono_before {g : ℕ → ℕ} {n : ℕ}
    (hs : ∀ i, 0 < i → i < n → Step g i) {a b : ℕ} (hab : a ≤ b) (hbn : b < n) :
    g a ≤ g b := by
  induction b with
  | zero => simp [show a=0 by omega]
  | succ b ih =>
    by_cases h : a ≤ b
    · exact (ih h (by omega)).trans (hs (b+1) (by omega) hbn).1
    · rw [show a = b+1 by omega]

private theorem branch_step {g : ℕ → ℕ} {n i d : ℕ}
    (hv : ∀ t, 0 < t → t < n → Valid g t)
    (hs : ∀ t, 0 < t → t < n → Step g t)
    (hd : 0 < d) (hdi : d+1 < i) (hin : i ≤ n) :
    (Branch g (i-1) d ≤ Branch g i d ∧ Branch g i d ≤ Branch g (i-1) d+1) ∧
    (g (i-d) = g (i-1-d)+1 → Branch g i d = Branch g (i-1) d) := by
  have h := hs (i-d) (by omega) (by omega)
  rw [Step, show i-d-1 = i-1-d by omega] at h
  have hcur := hv (i-d) (by omega) (by omega)
  have hprev := hv (i-1-d) (by omega) (by omega)
  rcases (show g (i-d)=g (i-1-d) ∨ g (i-d)=g (i-1-d)+1 by omega) with he | he
  · have harg : i-g (i-d) = i-1-g (i-1-d)+1 := by
      have := hcur.2
      omega
    have hpos : 0 < i-g (i-d) := by have := hcur.2; omega
    have hlt : i-g (i-d) < n := by have := hcur.1; omega
    have hstep := hs (i-g (i-d)) hpos hlt
    rw [Step, harg, Nat.add_sub_cancel] at hstep
    refine ⟨by simpa only [Branch, harg] using hstep, fun hfalse => ?_⟩
    omega
  · have harg : i-g (i-d) = i-1-g (i-1-d) := by omega
    simp [Branch, harg]

set_option maxHeartbeats 800000 in
private theorem core_induction_step {g : ℕ → ℕ} {n : ℕ} (hn : 56 ≤ n)
    (hv : ∀ i, 0 < i → i < n → Valid g i)
    (hs : ∀ i, 0 < i → i < n → Step g i)
    (hw : ∀ i, 6 ≤ i → i < n → Wide g i)
    (hroom : ∀ i, 40 ≤ i → i < n → g i+12 ≤ i)
    (hrec : ∀ i, 4 < i → i ≤ n → g i = Branch g i 1 + Branch g i 4) :
    Step g n ∧ Wide g n := by
  have main1 := branch_step hv hs (i := n) (d := 1) (by decide) (by omega) le_rfl
  have main4 := branch_step hv hs (i := n) (d := 4) (by decide) (by omega) le_rfl
  have recn := hrec n (by omega) le_rfl
  have rec1 := hrec (n-1) (by omega) (by omega)
  have step₁ := hs (n-1) (by omega) (by omega)
  have step₂ := hs (n-2) (by omega) (by omega)
  have step₃ := hs (n-3) (by omega) (by omega)
  have step₄ := hs (n-4) (by omega) (by omega)
  have step₅ := hs (n-5) (by omega) (by omega)
  have step₆ := hs (n-6) (by omega) (by omega)
  simp only [Step] at step₁ step₂ step₃ step₄ step₅ step₆
  rw [show n-1-1=n-2 by omega] at step₁
  rw [show n-2-1=n-3 by omega] at step₂
  rw [show n-3-1=n-4 by omega] at step₃
  rw [show n-4-1=n-5 by omega] at step₄
  rw [show n-5-1=n-6 by omega] at step₅
  rw [show n-6-1=n-7 by omega] at step₆
  have wide₁ := hw (n-1) (by omega) (by omega)
  have wide₄ := hw (n-4) (by omega) (by omega)
  have wide₅ := hw (n-5) (by omega) (by omega)
  simp only [Wide] at wide₁ wide₄ wide₅
  rw [show n-1-3=n-4 by omega] at wide₁
  rw [show n-4-3=n-7 by omega] at wide₄
  rw [show n-5-3=n-8 by omega] at wide₅
  have main_step : Step g n := by
    unfold Step
    constructor
    · omega
    by_contra hbad
    have hm : Branch g n 1 = Branch g (n-1) 1+1 := by omega
    have hf : Branch g n 4 = Branch g (n-1) 4+1 := by omega
    have equal1 : g (n-1)=g (n-2) := by
      by_contra he
      have h := main1.2 (by rw [show n-1-1=n-2 by omega]; omega)
      omega
    have equal4 : g (n-4)=g (n-5) := by
      by_contra he
      have h := main4.2 (by rw [show n-1-4=n-5 by omega]; omega)
      omega
    have hcases : g (n-2) = g (n-4)+2 ∨ g (n-2)=g (n-4)+1 := by omega
    rcases hcases with htwo | hone
    · have rec2 := hrec (n-2) (by omega) (by omega)
      have rec3 := hrec (n-3) (by omega) (by omega)
      have shift1 := branch_step hv hs (i := n-2) (d := 1) (by decide) (by omega) (by omega)
      have shift4 := branch_step hv hs (i := n-2) (d := 4) (by decide) (by omega) (by omega)
      have hmother := shift1.2 (by
        simp only [show n-2-1=n-3 by omega, show n-3-1=n-4 by omega]
        omega)
      rw [show n-2-1=n-3 by omega] at hmother
      have hfather : Branch g (n-2) 4 = Branch g (n-3) 4+1 := by omega
      have heq : g (n-6)=g (n-7) := by
        by_contra hx
        have h := shift4.2 (by
          rw [show n-2-4=n-6 by omega, show n-2-1-4=n-7 by omega]
          omega)
        rw [show n-2-1=n-3 by omega] at h
        omega
      let a := g (n-4)
      have hroom' := hroom (n-4) (by omega) (by omega)
      have hapos := (hv (n-4) (by omega) (by omega)).1
      have e1 : g (n-1)=a+2 := by omega
      have e2 : g (n-2)=a+2 := htwo
      have e6 : g (n-6)+1=a := by omega
      have e7 : g (n-7)+1=a := by omega
      have ha : g (n-4)=a := rfl
      have ha5 : g (n-5)=a := equal4.symm
      simp only [Branch, e1, e2, show n-1-1=n-2 by omega] at hm
      simp only [Branch, show n-2-4=n-6 by omega, show n-3-4=n-7 by omega] at hfather
      have hm' : g (n-2-a)=g (n-3-a)+1 := by
        simpa only [show n-(a+2)=n-2-a by omega,
          show n-1-(a+2)=n-3-a by omega] using hm
      have hf' : g (n-1-a)=g (n-2-a)+1 := by
        have et1 : n-2-g (n-6)=n-1-a := by omega
        have et2 : n-3-g (n-7)=n-2-a := by omega
        simpa only [et1,et2] using hfather
      have hh := hw (n-a) (by dsimp [a]; omega) (by dsimp [a]; omega)
      rw [Wide, show n-a-3=n-3-a by omega] at hh
      simp only [Branch, ha, ha5, show n-1-4=n-5 by omega] at hf
      omega
    · let a := g (n-5)
      have hroom' := hroom (n-5) (by omega) (by omega)
      have hapos := (hv (n-5) (by omega) (by omega)).1
      have e1 : g (n-1)=a+1 := by omega
      have e2 : g (n-2)=a+1 := by omega
      have e4 : g (n-4)=a := equal4
      have e5 : g (n-5)=a := rfl
      have rec4 := hrec (n-4) (by omega) (by omega)
      simp only [Branch, show n-1-1=n-2 by omega, show n-1-4=n-5 by omega, e2, e5,
        show n-1-(a+1)=n-2-a by omega] at rec1
      simp only [Branch, show n-4-1=n-5 by omega, show n-4-4=n-8 by omega, e5] at rec4
      simp only [Branch, show n-1-1=n-2 by omega, e1, e2,
        show n-(a+1)=n-1-a by omega, show n-1-(a+1)=n-2-a by omega] at hm
      have hz1 := mono_before hs (a := n-4-a) (b := n-2-a) (by omega) (by dsimp [a]; omega)
      have hz2 := mono_before hs (a := n-4-g (n-8)) (b := n-2-a) (by omega) (by dsimp [a]; omega)
      have hz : g (n-2-a)=g (n-4-a) := by omega
      have hw' := hw (n-2-a) (by omega) (by dsimp [a]; omega)
      have hs' := hs (n-4-a) (by omega) (by dsimp [a]; omega)
      rw [Wide, show n-2-a-3=n-5-a by omega] at hw'
      rw [Step, show n-4-a-1=n-5-a by omega] at hs'
      have hinc : g (n-4-a)=g (n-5-a)+1 := by omega
      have h1 := branch_step hv hs (i := n-a) (d := 1) (by decide) (by omega) (by omega)
      have h4 := branch_step hv hs (i := n-a) (d := 4) (by decide) (by omega) (by omega)
      have he1 := h1.2 (by
        simp only [show n-a-1=n-1-a by omega, show n-1-a-1=n-2-a by omega]
        exact hm)
      have he4 := h4.2 (by
        rw [show n-a-4=n-4-a by omega, show n-a-1-4=n-5-a by omega]
        exact hinc)
      have ra := hrec (n-a) (by omega) (by omega)
      have rb := hrec (n-a-1) (by omega) (by omega)
      simp only [Branch, show n-1-4=n-5 by omega, e4,e5] at hf
      simp only [show n-a-1=n-1-a by omega] at rb he1 he4
      omega
  refine ⟨main_step, ?_⟩
  unfold Wide
  have hsp := main_step
  unfold Step at hsp
  by_cases hmiddle : g (n-1) = g (n-3)+1
  · omega
  have he : g (n-1)=g (n-3)+2 ∨ g (n-1)=g (n-3) := by omega
  rcases he with hhigh | hlow
  · have rec2 := hrec (n-2) (by omega) (by omega)
    have shift1 := branch_step hv hs (i := n-1) (d := 1) (by decide) (by omega) (by omega)
    have shift4 := branch_step hv hs (i := n-1) (d := 4) (by decide) (by omega) (by omega)
    have he1 := shift1.2 (by
      simp only [show n-1-1=n-2 by omega, show n-2-1=n-3 by omega]
      omega)
    rw [show n-1-1=n-2 by omega] at he1
    have he4 : g (n-5)=g (n-6) := by
      by_contra h
      have hz := shift4.2 (by
        rw [show n-1-4=n-5 by omega, show n-1-1-4=n-6 by omega]
        omega)
      rw [show n-1-1=n-2 by omega] at hz
      omega
    have wide₃ := hw (n-3) (by omega) (by omega)
    rw [Wide, show n-3-3=n-6 by omega] at wide₃
    have rise1 := main1.2 (by rw [show n-1-1=n-2 by omega]; omega)
    have rise4 := main4.2 (by rw [show n-1-4=n-5 by omega]; omega)
    omega
  · let a := g (n-4)
    have hroom' := hroom (n-4) (by omega) (by omega)
    have hapos := (hv (n-4) (by omega) (by omega)).1
    have rec3 := hrec (n-3) (by omega) (by omega)
    have e1 : g (n-1)=a+1 := by omega
    have e4 : g (n-4)=a := rfl
    simp only [Branch, e1, e4, show n-(a+1)=n-1-a by omega] at recn
    simp only [Branch, show n-3-1=n-4 by omega, show n-3-4=n-7 by omega, e4] at rec3
    have hWide := hw (n-a) (by omega) (by dsimp [a]; omega)
    rw [Wide, show n-a-3=n-3-a by omega] at hWide
    have hMono := mono_before hs (a := n-3-g (n-7)) (b := n-1-a)
      (by omega) (by dsimp [a]; omega)
    omega

private theorem core_invariants (i : ℕ) :
    (0 < i → Valid coreFour i) ∧
    (0 < i → Step coreFour i) ∧
    (6 ≤ i → Wide coreFour i) ∧
    (40 ≤ i → coreFour i+12 ≤ i) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i < 56
    · interval_cases i <;> norm_num [Valid, Step, Wide, core_small, prefixFour]
    · have ival := fun (j : ℕ) (hj : 0 < j) (hji : j < i) => (ih j hji).1 hj
      have istep := fun (j : ℕ) (hj : 0 < j) (hji : j < i) => (ih j hji).2.1 hj
      have iwide := fun (j : ℕ) (hj : 6 ≤ j) (hji : j < i) => (ih j hji).2.2.1 hj
      have iroom := fun (j : ℕ) (hj : 40 ≤ j) (hji : j < i) => (ih j hji).2.2.2 hj
      have irule (j : ℕ) (hj : 4 < j) (hji : j ≤ i) :
          coreFour j = Branch coreFour j 1 + Branch coreFour j 4 :=
        core_rule j hj (ival _ (by omega) (by omega)).1 (ival _ (by omega) (by omega)).1
      obtain ⟨hstep, hwide⟩ := core_induction_step (show 56 ≤ i by omega) ival istep iwide iroom irule
      have hp := ival (i-1) (by omega) (by omega)
      have hr := iroom (i-1) (by omega) (by omega)
      unfold Valid at hp
      unfold Step at hstep
      exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ => hstep, fun _ => hwide, fun _ => by omega⟩

private theorem four_immortal {k : ℕ} (hk : 0 < k) : OMA.S_oeis_a240825.Immortal (4*k) k := by
  apply lift_four hk coreFour
  · intro i hi hj
    interval_cases i <;> norm_num [core_small, prefixFour]
  · exact fun i hi => (core_invariants i).1 hi
  · exact fun i hi => (core_invariants i).2.1 hi
  · intro i hi
    exact core_rule i hi ((core_invariants (i-1)).1 (by omega)).1
      ((core_invariants (i-4)).1 (by omega)).1

end HofstadterMortality

namespace OMA.R_oeis_a240825_R1

open OMA.S_oeis_a240825

/-- The ratio-two family is immortal. -/
def H1 : Prop := ∀ k : ℕ, 1 ≤ k → Immortal (2*k) k

/-- Every other coprime ratio outside the two exceptional families is mortal. -/
def H2 : Prop := ∀ n k : ℕ, 0 < k → k ≤ n → n.Coprime k →
  Immortal n k → n = 2*k ∨ n = 4*k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a240825.main := by
  intro htwo hcop n k hk hkn
  constructor
  · exact HofstadterMortality.reduce_coprime hcop hk hkn
  · rintro (rfl | rfl)
    · exact htwo k hk
    · exact HofstadterMortality.four_immortal hk

end OMA.R_oeis_a240825_R1
