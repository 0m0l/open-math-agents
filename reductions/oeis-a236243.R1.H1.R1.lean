import OMAReductions.R_oeis_a236243_R1
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Credit: @ilpoli

/-!
The positive Pell case has a second standard triple with large sides `s^2/2 - 2`
and `s^2/2 + 2`. The square-gap bounds show that at least one of those two sides
has no smaller positive partner than the endpoint `2*s`. Together with `s^2 - 1`,
this forces an unused move. The greedy predecessor argument is adapted from
@samuelmichelich's parent reduction.

For the negative Pell case, a dead end forces the edges `s^2 - 1 -> r` and
`s^2 + 1 -> 2*s`, and both `r - 1` and `r + 1` must already have been used.
The residual hypotheses split according to whether `s` is prime. For prime `s`,
factoring the difference of the squares of the two larger sides shows that a
triple with leg `2*s` must use `s^2 - 1` and `s^2 + 1`. Composite `s` allows
other divisor pairs and therefore additional ways to extend the path.
-/

namespace OMA.R_oeis_a236243_R1_H1_R1

open OMA.S_oeis_a236243

private theorem square_mod_eight (n : ℕ) : n ^ 2 % 8 = 0 ∨ n ^ 2 % 8 = 1 ∨ n ^ 2 % 8 = 4 := by
  have h := (Nat.mod_modEq n 8).pow 2
  change (n % 8) ^ 2 % 8 = n ^ 2 % 8 at h
  rw [← h]
  have hn := Nat.mod_lt n (by decide : 0 < 8)
  interval_cases n % 8 <;> decide

private theorem predecessor_of_smallest_partner {a : ℕ → ℕ} {N v : ℕ}
    (hgreedy : (∀ i < N, IsLeast
      {m : ℕ | 0 < m ∧ (∀ j ≤ i, a j ≠ m) ∧ PythPair (a i) m}
      (a (i + 1)))) (hpos : 0 < a N)
    (hunique : ∀ i < N, a i ≠ a N) (hne : v ≠ a N)
    (hpair : PythPair v (a N)) (hmin : ∀ m, 0 < m → PythPair v m → a N ≤ m)
    {i : ℕ} (hi : i ≤ N) (he : a i = v) : i + 1 = N := by
  have hiN : i < N := by
    apply lt_of_le_of_ne hi
    intro hie
    subst i
    exact hne he.symm
  have hg := hgreedy i hiN
  have hx : a N ∈ {m : ℕ | 0 < m ∧ (∀ j ≤ i, a j ≠ m) ∧ PythPair (a i) m} := by
    exact ⟨hpos, fun j hj => hunique j (hj.trans_lt hiN), he.symm ▸ hpair⟩
  have hle : a (i + 1) ≤ a N := hg.2 hx
  have hmember := hg.1
  change 0 < a (i + 1) ∧ _ ∧ PythPair (a i) (a (i + 1)) at hmember
  have hge : a N ≤ a (i + 1) := hmin _ hmember.1 (he ▸ hmember.2.2)
  by_contra hno
  exact hunique (i + 1) (by omega) (hle.antisymm hge)

private theorem pair_symm {x y : ℕ} (h : PythPair x y) : PythPair y x := by
  obtain ⟨z, hz, h | h | h⟩ := h
  · exact ⟨z, hz, Or.inl (by simpa only [add_comm] using h)⟩
  · exact ⟨z, hz, Or.inr (Or.inr h)⟩
  · exact ⟨z, hz, Or.inr (Or.inl h)⟩

private theorem extend_of_two_minimal_partners {a : ℕ → ℕ} {N u v : ℕ}
    (hgreedy : (∀ i < N, IsLeast
      {m : ℕ | 0 < m ∧ (∀ j ≤ i, a j ≠ m) ∧ PythPair (a i) m}
      (a (i + 1)))) (hpos : 0 < a N) (hux : a N < u) (hvx : a N < v)
    (huv : u ≠ v) (hback_u : PythPair u (a N)) (hback_v : PythPair v (a N))
    (hmin_u : ∀ m, 0 < m → PythPair u m → a N ≤ m)
    (hmin_v : ∀ m, 0 < m → PythPair v m → a N ≤ m) :
    ∃ y : ℕ, 0 < y ∧ (∀ i ≤ N, a i ≠ y) ∧ PythPair (a N) y := by
  have hunique : ∀ i < N, a i ≠ a N := by
    cases N with
    | zero => omega
    | succ N =>
      intro i hi
      exact (hgreedy N (Nat.lt_succ_self _)).1.2.1 i (by omega)
  by_cases hf : ∀ i ≤ N, a i ≠ u
  · exact ⟨u, hpos.trans hux, hf, pair_symm hback_u⟩
  by_cases hg : ∀ i ≤ N, a i ≠ v
  · exact ⟨v, hpos.trans hvx, hg, pair_symm hback_v⟩
  push Not at hf hg
  obtain ⟨i, hi, hei⟩ := hf
  obtain ⟨j, hj, hej⟩ := hg
  have hip := predecessor_of_smallest_partner hgreedy hpos hunique (ne_of_gt hux)
    hback_u hmin_u hi hei
  have hjp := predecessor_of_smallest_partner hgreedy hpos hunique (ne_of_gt hvx)
    hback_v hmin_v hj hej
  have hij : i = j := by omega
  rw [hij, hej] at hei
  exact False.elim (huv hei.symm)

private theorem sqle {x y : ℤ} (hx : 0 ≤ x) (hxy : x ≤ y) : x ^ 2 ≤ y ^ 2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ y + x by omega)]

private theorem sq_near {a b d : ℤ} (ha : 1 ≤ a) (hb : 0 ≤ b) (hd : d < 2*a-1)
    (hl : a^2-d ≤ b^2) (hu : b^2 ≤ a^2+d) : b = a := by
  rcases lt_trichotomy b a with h | h | h
  · have hh := sqle hb (show b ≤ a-1 by omega)
    exfalso
    nlinarith only [hh, hd, hl]
  · exact h
  · have hh := sqle (show 0 ≤ a+1 by omega) (show a+1 ≤ b by omega)
    exfalso
    nlinarith only [hh, hd, hu]

/-- Bound the gap between the two large sides of a triple by the neighboring square gaps. -/
private theorem bounded_gap {v w h : ℕ} (hw : 0 < w) (hwv : w < v) (hhv : h ≤ v)
    (hPlus : (w : ℤ)^2 < 2*(v : ℤ)*h+(h : ℤ)^2)
    (hMinus : (w : ℤ)^2 < 2*(v : ℤ)*h-(h : ℤ)^2) (hPair : PythPair v w) :
    ∃ g : ℕ, 1 ≤ g ∧ g < h ∧
      ((w : ℤ)^2 = 2*(v : ℤ)*g+(g : ℤ)^2 ∨ (w : ℤ)^2 = 2*(v : ℤ)*g-(g : ℤ)^2) := by
  obtain ⟨z, hz, he | he | he⟩ := hPair
  · have he' : (v : ℤ)^2+(w : ℤ)^2 = (z : ℤ)^2 := by exact_mod_cast he
    have hvz : v < z := by
      by_contra! h
      have hsq := sqle (x := (z : ℤ)) (y := (v : ℤ)) (by omega) (by omega)
      nlinarith only [hsq, he', show (0 : ℤ) < (w : ℤ)^2 from sq_pos_of_pos (by omega)]
    have hbound : z < v+h := by
      by_contra! hbad
      have hsq := sqle (x := (v : ℤ)+(h : ℤ)) (y := (z : ℤ)) (by omega) (by omega)
      nlinarith only [hsq, he', hPlus]
    let g := z-v
    have hcast : (z : ℤ) = v+g := by dsimp [g]; omega
    refine ⟨g,by dsimp [g]; omega,by dsimp [g]; omega,Or.inl ?_⟩
    rw [hcast] at he'
    nlinarith only [he']
  · have he' : (v : ℤ)^2+(z : ℤ)^2 = (w : ℤ)^2 := by exact_mod_cast he
    have hsq := sqle (x := (w : ℤ)) (y := (v : ℤ)) (by omega) (by omega)
    exfalso
    nlinarith only [hsq, he', show (0 : ℤ) < (z : ℤ)^2 from sq_pos_of_pos (by omega)]
  · have he' : (w : ℤ)^2+(z : ℤ)^2 = (v : ℤ)^2 := by exact_mod_cast he
    have hzv : z < v := by
      by_contra! h
      have hsq := sqle (x := (v : ℤ)) (y := (z : ℤ)) (by omega) (by omega)
      nlinarith only [hsq, he', show (0 : ℤ) < (w : ℤ)^2 from sq_pos_of_pos (by omega)]
    have hbound : v-h < z := by
      by_contra! hbad
      have hsq := sqle (x := (z : ℤ)) (y := (v : ℤ)-(h : ℤ)) (by omega) (by omega)
      nlinarith only [hsq, he', hMinus]
    let g := v-z
    have hcast : (z : ℤ) = v-g := by dsimp [g]; omega
    refine ⟨g,by dsimp [g]; omega,by dsimp [g]; omega,Or.inr ?_⟩
    rw [hcast] at he'
    nlinarith only [he']

private theorem pell_pos_even {s r : ℕ} (h : r^2 = 2*s^2+1) : Even s := by
  rw [even_iff_two_dvd]
  apply Nat.dvd_of_mod_eq_zero
  have hr8 := square_mod_eight r
  have hs4 := (Nat.mod_modEq s 4).pow 2
  change (s % 4)^2 % 4 = s^2 % 4 at hs4
  have h8 : r^2 % 8 = (2 * (s^2 % 4) + 1) % 8 := by
    rw [h]
    omega
  have hs : s % 4 < 4 := Nat.mod_lt _ (by decide)
  rw [← hs4] at h8
  rw [show s % 2 = (s % 4) % 2 by omega]
  interval_cases (s % 4) <;> norm_num at h8 <;> omega

private theorem pell_radius_ge {s r : ℕ} (hs : 12 ≤ s) (h : r^2 = 2*s^2+1) : 12 ≤ r := by
  by_contra! hr
  have hl := Nat.pow_le_pow_left hs 2
  have hu := Nat.pow_le_pow_left (show r ≤ 11 by omega) 2
  omega

private theorem standard_leg_minimal {s r : ℕ} (hs : 12 ≤ s) (h : r^2 = 2*s^2+1)
    {w : ℕ} (hw : 0 < w) (hp : PythPair (s^2-1) w) : 2*s ≤ w := by
  by_contra! hwlt
  have hs2 := Nat.pow_le_pow_left hs 2
  have hCast : ((s^2-1 : ℕ) : ℤ) = (s : ℤ)^2-1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  have hsw : (w : ℤ)^2 < (2*(s : ℤ))^2 := by
    have hw' : (w : ℤ) < 2*(s : ℤ) := by omega
    nlinarith only [mul_pos (sub_pos.mpr hw') (show 0 < 2*(s : ℤ)+w by omega)]
  have hS : (12 : ℤ) ≤ s := by omega
  have hSsq : (144 : ℤ) ≤ (s : ℤ)^2 := by exact_mod_cast hs2
  have hR : (r : ℤ)^2 = 2*(s : ℤ)^2+1 := by exact_mod_cast h
  have hRge : (12 : ℤ) ≤ r := by exact_mod_cast pell_radius_ge hs h
  have hwv : w < s^2-1 := by
    have hb : (s : ℤ)^2 ≥ 12*(s : ℤ) := by
      nlinarith only [mul_nonneg (show (0 : ℤ) ≤ s by omega) (sub_nonneg.mpr hS)]
    omega
  obtain ⟨g,hg,hgu,hEq⟩ := bounded_gap (h := 3) hw hwv (by omega)
    (by rw [hCast]; norm_num; nlinarith only [hSsq, hsw])
    (by rw [hCast]; norm_num; nlinarith only [hSsq, hsw]) hp
  rw [hCast] at hEq
  have hwge : 0 ≤ (w : ℤ) := by omega
  have hNearR : (r : ℤ)^2-4 ≤ w^2 → (w : ℤ)^2 ≤ (r : ℤ)^2+4 → (w : ℤ) = r :=
    sq_near (by omega) hwge (by omega)
  have hNearS : (2*(s : ℤ))^2-8 ≤ w^2 → (w : ℤ)^2 ≤ (2*(s : ℤ))^2+8 → (w : ℤ) = 2*(s : ℤ) :=
    sq_near (by omega) hwge (by omega)
  interval_cases g
  · rcases hEq with hh | hh <;> norm_num at hh <;>
      have hEqR := hNearR (by omega) (by omega) <;> rw [hEqR] at hh <;> omega
  · rcases hEq with hh | hh <;> norm_num at hh
    all_goals
      have hl : (2*(s : ℤ))^2 - 8 ≤ (w : ℤ)^2 := by nlinarith only [hh]
      have hu : (w : ℤ)^2 ≤ (2*(s : ℤ))^2 + 8 := by nlinarith only [hh]
      have hEqS := hNearS hl hu
      omega

private theorem half_partner_low_range {s r v w : ℕ} (hs : 12 ≤ s) (h : r^2 = 2*s^2+1)
    (hSide : 2*(v : ℤ) = (s : ℤ)^2-4 ∨ 2*(v : ℤ) = (s : ℤ)^2+4)
    (hw : 0 < w) (hwlt : w < 2*s) (hp : PythPair v w) :
    (2*(v : ℤ) = (s : ℤ)^2-4 ∧ 3*(s : ℤ)^2-21 ≤ (w : ℤ)^2 ∧ (w : ℤ)^2 ≤ 3*(s : ℤ)^2-3) ∨
    (2*(v : ℤ) = (s : ℤ)^2+4 ∧ 3*(s : ℤ)^2+3 ≤ (w : ℤ)^2 ∧ (w : ℤ)^2 ≤ 3*(s : ℤ)^2+21) := by
  have hS : (12 : ℤ) ≤ s := by omega
  have hSsq : (144 : ℤ) ≤ (s : ℤ)^2 := by exact_mod_cast Nat.pow_le_pow_left hs 2
  have hR : (r : ℤ)^2 = 2*(s : ℤ)^2+1 := by exact_mod_cast h
  have hRge : (12 : ℤ) ≤ r := by exact_mod_cast pell_radius_ge hs h
  have hsGrow : (s : ℤ)^2 ≥ 12*(s : ℤ) := by
    nlinarith only [mul_nonneg (show (0 : ℤ) ≤ s by omega) (sub_nonneg.mpr hS)]
  have hBv : (s : ℤ)^2-4 ≤ 2*(v : ℤ) := by rcases hSide with hl | hr <;> omega
  have hwv : w < v := by omega
  have hwlt' : (w : ℤ) < 2*(s : ℤ) := by omega
  have hsw : (w : ℤ)^2 < (2*(s : ℤ))^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hwlt') (show 0 < 2*(s : ℤ)+w by omega)]
  obtain ⟨g,hg,hgu,hEq⟩ := bounded_gap (h := 5) hw hwv (by omega)
    (by norm_num; nlinarith only [hBv,hSsq,hsw])
    (by norm_num; nlinarith only [hBv,hSsq,hsw]) hp
  have hwge : 0 ≤ (w : ℤ) := by omega
  have hNearS : (s : ℤ)^2-5 ≤ w^2 → (w : ℤ)^2 ≤ (s : ℤ)^2+5 → (w : ℤ) = s :=
    sq_near (by omega) hwge (by omega)
  have hNearR : (r : ℤ)^2-13 ≤ w^2 → (w : ℤ)^2 ≤ (r : ℤ)^2+13 → (w : ℤ) = r :=
    sq_near (by omega) hwge (by omega)
  have hNearTwoS : (2*(s : ℤ))^2-32 ≤ w^2 → (w : ℤ)^2 ≤ (2*(s : ℤ))^2+32 →
      (w : ℤ) = 2*(s : ℤ) := sq_near (by omega) hwge (by omega)
  interval_cases g
  · rcases hSide with hSide | hSide <;> rcases hEq with hEq | hEq <;> norm_num at hEq <;>
      have he := hNearS (by omega) (by omega) <;> rw [he] at hEq <;> omega
  · rcases hSide with hSide | hSide <;> rcases hEq with hEq | hEq <;> norm_num at hEq <;>
      have he := hNearR (by omega) (by omega) <;> rw [he] at hEq <;> omega
  · rcases hSide with hSide | hSide <;> rcases hEq with hEq | hEq <;> norm_num at hEq <;> omega
  · rcases hSide with hSide | hSide <;> rcases hEq with hEq | hEq <;> norm_num at hEq
    all_goals
      have hl : (2*(s : ℤ))^2 - 32 ≤ (w : ℤ)^2 := by nlinarith only [hSide,hEq]
      have hu : (w : ℤ)^2 ≤ (2*(s : ℤ))^2 + 32 := by nlinarith only [hSide,hEq]
      have he := hNearTwoS hl hu
      omega

private theorem half_partner_minimal {s r x y : ℕ} (hs : 12 ≤ s) (h : r^2 = 2*s^2+1)
    (hx : 2*(x : ℤ) = (s : ℤ)^2-4) (hy : 2*(y : ℤ) = (s : ℤ)^2+4) :
    (∀ w, 0 < w → PythPair x w → 2*s ≤ w) ∨ (∀ w, 0 < w → PythPair y w → 2*s ≤ w) := by
  by_contra! hbad
  obtain ⟨⟨u,hu,hpu,hlu⟩,⟨v,hv,hpv,hlv⟩⟩ := hbad
  have hlo := half_partner_low_range hs h (Or.inl hx) hu hlu hpu
  have hhi := half_partner_low_range hs h (Or.inr hy) hv hlv hpv
  have hlo' := hlo.resolve_right (by intro h'; have := h'.1; omega)
  have hhi' := hhi.resolve_left (by intro h'; have := h'.1; omega)
  have hs2 : (144 : ℤ) ≤ (s : ℤ)^2 := by exact_mod_cast Nat.pow_le_pow_left hs 2
  have hu21 : (21 : ℤ) ≤ u := by
    by_contra! hl
    have hh := sqle (x := (u : ℤ)) (y := 20) (by omega) (by omega)
    norm_num at hh
    omega
  have huv : (u : ℤ) < v := by
    by_contra! hge
    have := sqle (x := (v : ℤ)) (y := (u : ℤ)) (by omega) hge
    omega
  have hh := sqle (x := (u : ℤ)+1) (y := (v : ℤ)) (by omega) (by omega)
  nlinarith only [hh, hu21, hlo'.2.1, hhi'.2.2]

/-- In the positive Pell case, a standard leg and one side of the second triple have
no positive Pythagorean partner smaller than the endpoint. -/
theorem pell_positive_minimal_partners {s r : ℕ} (hs : 12 ≤ s) (h : r^2 = 2*s^2+1) :
    ∃ u v : ℕ, 2*s < u ∧ 2*s < v ∧ u ≠ v ∧ PythPair u (2*s) ∧ PythPair v (2*s) ∧
      (∀ w, 0 < w → PythPair u w → 2*s ≤ w) ∧ (∀ w, 0 < w → PythPair v w → 2*s ≤ w) := by
  obtain ⟨k,hk⟩ := pell_pos_even h
  have hdiv : 2 ∣ s^2 := ⟨2*k^2,by rw [hk]; ring⟩
  let t := s^2/2
  have hDouble : 2*t=s^2 := Nat.mul_div_cancel' hdiv
  have hSsq := Nat.pow_le_pow_left hs 2
  have hS : (12 : ℤ) ≤ s := by omega
  have hsGrow : (s : ℤ)^2 ≥ 12*(s : ℤ) := by
    nlinarith only [mul_nonneg (show (0 : ℤ) ≤ s by omega) (sub_nonneg.mpr hS)]
  have hsNatGrow : s^2 ≥ 12*s := by exact_mod_cast hsGrow
  let x := t-2
  let y := t+2
  let u := s^2-1
  have hX : 2*(x : ℤ) = (s : ℤ)^2-4 := by
    have h' : (2 : ℤ)*t=(s : ℤ)^2 := by exact_mod_cast hDouble
    dsimp [x]
    rw [Nat.cast_sub (by omega)]
    omega
  have hY : 2*(y : ℤ) = (s : ℤ)^2+4 := by
    have h' : (2 : ℤ)*t=(s : ℤ)^2 := by exact_mod_cast hDouble
    dsimp [y]
    omega
  have hxGt : 2*s < x := by dsimp [x]; omega
  have hyGt : 2*s < y := by dsimp [y]; omega
  have huGt : 2*s < u := by dsimp [u]; omega
  have hxNe : u ≠ x := by dsimp [u,x]; omega
  have hyNe : u ≠ y := by dsimp [u,y]; omega
  have hDiff : (y : ℤ) = (x : ℤ)+4 := by omega
  have hTri : x^2+(2*s)^2=y^2 := by
    have ht : (x : ℤ)^2+(2*(s : ℤ))^2=(y : ℤ)^2 := by
      rw [hDiff]
      nlinarith only [hX]
    exact_mod_cast ht
  have huSum : u+1=s^2 := by dsimp [u]; omega
  have hStandard : u^2+(2*s)^2=(u+2)^2 := by nlinarith only [huSum]
  have huPair : PythPair u (2*s) := ⟨u+2,by omega,Or.inl hStandard⟩
  rcases half_partner_minimal hs h hX hY with hx | hy
  · exact ⟨u,x,huGt,hxGt,hxNe,huPair,⟨y,by omega,Or.inl hTri⟩,
      fun w hw hp ↦ standard_leg_minimal hs h hw hp,hx⟩
  · exact ⟨u,y,huGt,hyGt,hyNe,huPair,⟨x,by omega,Or.inr (Or.inr (by simpa [add_comm] using hTri))⟩,
      fun w hw hp ↦ standard_leg_minimal hs h hw hp,hy⟩

theorem positive_pell_endpoint_has_unused_partner {a : ℕ → ℕ} {N s r : ℕ}
    (hgreedy : ∀ i < N, IsLeast
      {m : ℕ | 0 < m ∧ (∀ j ≤ i, a j ≠ m) ∧ PythPair (a i) m} (a (i+1)))
    (hs : 12 ≤ s) (h : r^2 = 2*s^2+1) (hN : a N = 2*s) :
    ∃ y : ℕ, 0 < y ∧ (∀ i ≤ N, a i ≠ y) ∧ PythPair (a N) y := by
  obtain ⟨u,v,hu,hv,hn,huP,hvP,huM,hvM⟩ := pell_positive_minimal_partners hs h
  have hu' : a N < u := by omega
  have hv' : a N < v := by omega
  exact extend_of_two_minimal_partners hgreedy (by omega) hu' hv' hn (hN ▸ huP) (hN ▸ hvP)
    (fun w hw hp ↦ hN ▸ huM w hw hp) (fun w hw hp ↦ hN ▸ hvM w hw hp)


private theorem pair_right_ge_three {v w : ℕ} (hv : 0 < v) (hw : 0 < w)
    (hp : PythPair v w) : 3 ≤ w := by
  by_contra! hw3
  have hw2 := Nat.pow_le_pow_left (show w ≤ 2 by omega) 2
  by_cases hv3 : 3 ≤ v
  · have hwv : w < v := by omega
    have hw2' : (w : ℤ)^2 ≤ 4 := by exact_mod_cast hw2
    obtain ⟨g,hg,hgu,hEq⟩ := bounded_gap (h := 2) hw hwv (by omega)
      (by norm_num; omega) (by norm_num; omega) hp
    have hOne : g = 1 := by omega
    subst g
    rcases hEq with hh | hh <;> norm_num at hh <;> omega
  · have hv2 := Nat.pow_le_pow_left (show v ≤ 2 by omega) 2
    obtain ⟨z,hz,h | h | h⟩ := hp
    all_goals
      have hZ : z ≤ 3 := by
        by_contra! hbad
        have hz2 := Nat.pow_le_pow_left (show 4 ≤ z by omega) 2
        omega
      interval_cases v <;> interval_cases w <;> interval_cases z <;> norm_num at h

private theorem first_partner_four {a : ℕ → ℕ} {N : ℕ} (h0 : a 0 = 3) (hN : 0 < N)
    (hgreedy : ∀ i < N, IsLeast
      {m : ℕ | 0 < m ∧ (∀ j ≤ i, a j ≠ m) ∧ PythPair (a i) m} (a (i+1))) : a 1 = 4 := by
  have h := hgreedy 0 hN
  simp only [zero_add] at h
  have h4 : PythPair 3 4 := ⟨5,by decide,Or.inl (by decide)⟩
  have hm : 4 ∈ {m : ℕ | 0 < m ∧ (∀ j ≤ 0, a j ≠ m) ∧ PythPair (a 0) m} := by
    refine ⟨by decide,?_,h0 ▸ h4⟩
    intro j hj
    have hj0 : j = 0 := by omega
    simp [hj0,h0]
  have hle : a 1 ≤ 4 := h.2 hm
  have hge : 3 ≤ a 1 := pair_right_ge_three (by omega) h.1.1 h.1.2.2
  have hne := h.1.2.1 0 (by omega)
  omega

theorem small_endpoint_has_unused_partner {a : ℕ → ℕ} {N : ℕ} (h0 : a 0 = 3)
    (hgreedy : ∀ i < N, IsLeast
      {m : ℕ | 0 < m ∧ (∀ j ≤ i, a j ≠ m) ∧ PythPair (a i) m} (a (i+1)))
    (hsmall : a N ≤ 4) : ∃ y : ℕ, 0 < y ∧ (∀ i ≤ N, a i ≠ y) ∧ PythPair (a N) y := by
  by_cases hNz : N = 0
  · subst N
    refine ⟨4,by decide,?_,h0 ▸ (⟨5,by decide,Or.inl (by decide)⟩ : PythPair 3 4)⟩
    intro i hi
    have hz : i = 0 := by omega
    simp [hz,h0]
  have hfirst := first_partner_four h0 (by omega) hgreedy
  have hpos (i : ℕ) (hi : i ≤ N) : 0 < a i := by
    cases i with
    | zero => omega
    | succ i => exact (hgreedy i (by omega)).1.1
  obtain ⟨j,rfl⟩ : ∃ j, N = j+1 := ⟨N-1,by omega⟩
  have hlast := (hgreedy j (by omega)).1
  have hge := pair_right_ge_three (hpos j (by omega)) hlast.1 hlast.2.2
  have hne := hlast.2.1 0 (by omega)
  have hFour : a (j+1) = 4 := by omega
  have hJ : j = 0 := by
    by_contra hbad
    have hh := hlast.2.1 1 (by omega)
    omega
  subst j
  refine ⟨5,by decide,?_,hfirst ▸ (⟨3,by decide,Or.inr (Or.inl (by decide))⟩ : PythPair 4 5)⟩
  intro i hi
  have hi' : i = 0 ∨ i = 1 := by omega
  rcases hi' with rfl | rfl <;> omega

private theorem no_small_pell : ∀ s : Fin 12, ∀ r : Fin 17,
    3 ≤ s.val → r.val^2 ≠ 2*s.val^2+1 := by decide

theorem positive_pell_full_extension {a : ℕ → ℕ} {N s r : ℕ} (h0 : a 0 = 3)
    (hgreedy : ∀ i < N, IsLeast
      {m : ℕ | 0 < m ∧ (∀ j ≤ i, a j ≠ m) ∧ PythPair (a i) m} (a (i+1)))
    (h : r^2 = 2*s^2+1) (hN : a N = 2*s) :
    ∃ y : ℕ, 0 < y ∧ (∀ i ≤ N, a i ≠ y) ∧ PythPair (a N) y := by
  by_cases hs : 12 ≤ s
  · exact positive_pell_endpoint_has_unused_partner hgreedy hs h hN
  have hs2 := Nat.pow_le_pow_left (show s ≤ 11 by omega) 2
  have hr : r < 17 := by
    by_contra! hbad
    have := Nat.pow_le_pow_left hbad 2
    omega
  have hSmall : a N ≤ 4 := by
    by_contra! hh
    have hS : 3 ≤ s := by omega
    exact no_small_pell ⟨s,by omega⟩ ⟨r,hr⟩ hS h
  exact small_endpoint_has_unused_partner h0 hgreedy hSmall


private theorem negative_pell_low_partner {s r z w : ℕ} (hs : 5 ≤ s) (h : r^2+1 = 2*s^2)
    (hSide : z = s^2-1 ∨ z = s^2+1)
    (hw : 0 < w) (hwlt : w < 2*s) (hp : PythPair z w) : z = s^2-1 ∧ w = r := by
  have hS : (5 : ℤ) ≤ s := by omega
  have hSsq : (25 : ℤ) ≤ (s : ℤ)^2 := by exact_mod_cast Nat.pow_le_pow_left hs 2
  have hR : (r : ℤ)^2+1 = 2*(s : ℤ)^2 := by exact_mod_cast h
  have hRge : (5 : ℤ) ≤ r := by
    by_contra! hbad
    have hsq := sqle (x := (r : ℤ)) (y := 4) (by omega) (by omega)
    norm_num at hsq
    omega
  have hzlo : (s : ℤ)^2-1 ≤ z := by
    rcases hSide with hSide | hSide
    · rw [hSide, Nat.cast_sub (by omega)]
      norm_num
    · rw [hSide]
      push_cast
      omega
  have hwlt' : (w : ℤ) < 2*(s : ℤ) := by omega
  have hsw : (w : ℤ)^2 < (2*(s : ℤ))^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hwlt') (show 0 < 2*(s : ℤ)+w by omega)]
  have hsGrow : (s : ℤ)^2 ≥ 5*(s : ℤ) := by
    nlinarith only [mul_nonneg (show (0 : ℤ) ≤ s by omega) (sub_nonneg.mpr hS)]
  obtain ⟨g,hg,hgu,hEq⟩ := bounded_gap (h := 3) hw (by omega) (by omega)
    (by norm_num; nlinarith only [hzlo,hSsq,hsw])
    (by norm_num; nlinarith only [hzlo,hSsq,hsw]) hp
  have hwge : 0 ≤ (w : ℤ) := by omega
  have hNearR : (r : ℤ)^2-4 ≤ w^2 → (w : ℤ)^2 ≤ (r : ℤ)^2+4 → (w : ℤ) = r :=
    sq_near (by omega) hwge (by omega)
  have hNearS : (2*(s : ℤ))^2-8 ≤ w^2 → (w : ℤ)^2 ≤ (2*(s : ℤ))^2+8 → (w : ℤ) = 2*(s : ℤ) :=
    sq_near (by omega) hwge (by omega)
  have hCast : ((s^2-1 : ℕ) : ℤ) = (s : ℤ)^2-1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  interval_cases g
  · rcases hSide with hSide | hSide
    · have hZ : (z : ℤ) = (s : ℤ)^2-1 := by rw [hSide, hCast]
      rcases hEq with hh | hh <;> norm_num at hh <;>
        exact ⟨hSide,by exact_mod_cast hNearR (by omega) (by omega)⟩
    · have hZ : (z : ℤ) = (s : ℤ)^2+1 := by rw [hSide]; push_cast; rfl
      rcases hEq with hh | hh <;> norm_num at hh <;>
        have he := hNearR (by omega) (by omega) <;> rw [he] at hh <;> omega
  · rcases hEq with hh | hh <;> norm_num at hh
    all_goals
      have hl : (2*(s : ℤ))^2 - 8 ≤ (w : ℤ)^2 := by nlinarith only [hh,hzlo]
      have hu : (w : ℤ)^2 ≤ (2*(s : ℤ))^2 + 8 := by linarith only [hsw]
      have he := hNearS hl hu
      omega

/-- A hypothetical dead end in the negative Pell case forces two specific edges in the prefix. -/
theorem negative_pell_dead_end_edges {a : ℕ → ℕ} {N s r : ℕ}
    (hgreedy : ∀ i < N, IsLeast
      {m : ℕ | 0 < m ∧ (∀ j ≤ i, a j ≠ m) ∧ PythPair (a i) m} (a (i+1)))
    (hs : 5 ≤ s) (h : r^2+1 = 2*s^2) (hN : a N = 2*s)
    (hdead : ¬∃ y : ℕ, 0 < y ∧ (∀ i ≤ N, a i ≠ y) ∧ PythPair (a N) y) :
    ∃ i j : ℕ, i < j ∧ j+1 = N ∧ a i = s^2-1 ∧ a (i+1) = r ∧ a j = s^2+1 := by
  let u := s^2-1
  let v := s^2+1
  have hv : v = u+2 := by dsimp [u,v]; omega
  have hu : u+1 = s^2 := by dsimp [u]; omega
  have hsGrow : 5*s ≤ s^2 := by
    have hh : (5*(s : ℤ)) ≤ (s : ℤ)^2 := by
      nlinarith only [mul_nonneg (show (0 : ℤ) ≤ s by omega) (show (0 : ℤ) ≤ (s : ℤ)-5 by omega)]
    exact_mod_cast hh
  have huN : a N < u := by omega
  have hvN : a N < v := by omega
  have hTri : u^2+(a N)^2=v^2 := by rw [hN,hv]; nlinarith only [hu]
  have huP : PythPair u (a N) := ⟨v,by omega,Or.inl hTri⟩
  have hvP : PythPair v (a N) := ⟨u,by omega,Or.inr (Or.inr (by simpa [add_comm] using hTri))⟩
  have huni : ∀ i < N, a i ≠ a N := by
    cases N with
    | zero => omega
    | succ K =>
      intro i hi
      exact (hgreedy K (Nat.lt_succ_self _)).1.2.1 i (by omega)
  have huvis : ∃ i ≤ N, a i = u := by
    by_contra! hnone
    exact hdead ⟨u,by omega,hnone,pair_symm huP⟩
  have hvvis : ∃ j ≤ N, a j = v := by
    by_contra! hnone
    exact hdead ⟨v,by omega,hnone,pair_symm hvP⟩
  obtain ⟨i,hi,hea⟩ := huvis
  obtain ⟨j,hj,heb⟩ := hvvis
  have hminV : ∀ w, 0 < w → PythPair v w → a N ≤ w := by
    intro w hw hp
    by_contra! hlt
    have hbad := negative_pell_low_partner hs h (Or.inr rfl) hw (by omega) hp
    have hbad' : s^2+1 = s^2-1 := hbad.1
    omega
  have hjnext := predecessor_of_smallest_partner hgreedy (by omega) huni
    (ne_of_gt hvN) hvP hminV hj heb
  have hiN : i < N := by
    apply lt_of_le_of_ne hi
    intro H
    subst i
    omega
  have hiJ : i < j := by
    apply lt_of_le_of_ne (by omega)
    intro H
    subst i
    omega
  have hg := hgreedy i hiN
  have hCan : a N ∈ {m : ℕ | 0 < m ∧ (∀ j ≤ i, a j ≠ m) ∧ PythPair (a i) m} :=
    ⟨by omega,fun j hj' ↦ huni j (by omega),hea.symm ▸ huP⟩
  have hle : a (i+1) ≤ a N := hg.2 hCan
  have hlt : a (i+1) < a N := lt_of_le_of_ne hle (huni _ (by omega))
  have hp := hg.1.2.2
  rw [hea] at hp
  have hEdge := negative_pell_low_partner hs h (Or.inl rfl) hg.1.1 (by omega) hp
  exact ⟨i,j,hiJ,hjnext,hea,hEdge.2,heb⟩


private theorem negative_pell_hypotenuse_partners_visited {a : ℕ → ℕ} {N s r : ℕ}
    (hs : 5 ≤ s) (h : r^2+1 = 2*s^2) (hN : a N = 2*s)
    (hdead : ¬∃ y : ℕ, 0 < y ∧ (∀ i ≤ N, a i ≠ y) ∧ PythPair (a N) y) :
    (∃ i < N, a i = r-1) ∧ (∃ j < N, a j = r+1) := by
  have hr : 2 ≤ r := by
    by_contra! hbad
    have hs2 := Nat.pow_le_pow_left hs 2
    have hr2 := Nat.pow_le_pow_left (show r ≤ 1 by omega) 2
    omega
  have hs2 := Nat.pow_le_pow_left hs 2
  have hrlt : r+1 < 2*s := by
    by_contra! hl
    have hsGrow : 5*s ≤ s^2 := by
      have hh : (5*(s : ℤ)) ≤ (s : ℤ)^2 := by
        nlinarith only [mul_nonneg (show (0 : ℤ) ≤ s by omega) (show (0 : ℤ) ≤ (s : ℤ)-5 by omega)]
      exact_mod_cast hh
    have hsq := Nat.pow_le_pow_left (show 2*s-1 ≤ r by omega) 2
    have hh : (2*s-1+1)^2 = (2*s-1)^2+2*(2*s-1)+1 := by ring
    rw [show 2*s-1+1=2*s by omega] at hh
    have hh' : (2*s)^2=4*s^2 := by ring
    omega
  have he : r-1+1=r := by omega
  have hTri : (r-1)^2+(r+1)^2=(a N)^2 := by rw [hN]; nlinarith only [he,h]
  have hLeft : PythPair (a N) (r-1) := ⟨r+1,by omega,Or.inr (Or.inr hTri)⟩
  have hRight : PythPair (a N) (r+1) :=
    ⟨r-1,by omega,Or.inr (Or.inr (by simpa [add_comm] using hTri))⟩
  constructor
  · by_contra! hn
    refine hdead ⟨r-1,by omega,?_,hLeft⟩
    intro i hi heq
    have hlt : i < N := by
      rcases lt_or_eq_of_le hi with hlt | rfl
      · exact hlt
      · omega
    exact hn i hlt heq
  · by_contra! hn
    refine hdead ⟨r+1,by omega,?_,hRight⟩
    intro i hi heq
    have hlt : i < N := by
      rcases lt_or_eq_of_le hi with hlt | rfl
      · exact hlt
      · omega
    exact hn i hlt heq

private theorem no_small_negative_pell : ∀ s : Fin 5, ∀ r : Fin 6,
    3 ≤ s.val → r.val^2+1 ≠ 2*s.val^2 := by decide

def H1 : Prop := ∀ (a : ℕ → ℕ) (n s r : ℕ), a 0 = 3 →
  (∀ i < n, IsLeast {m : ℕ | 0 < m ∧ (∀ j ≤ i, a j ≠ m) ∧ PythPair (a i) m}
    (a (i+1))) →
  5 ≤ s → s.Prime → r^2+1 = 2*s^2 → a n = 2*s →
  (∃ i j : ℕ, i < j ∧ j+1 = n ∧ a i = s^2-1 ∧ a (i+1) = r ∧ a j = s^2+1) →
  (∃ i < n, a i = r-1) → (∃ j < n, a j = r+1) →
  ∃ y : ℕ, 0 < y ∧ (∀ i ≤ n, a i ≠ y) ∧ PythPair (a n) y

def H2 : Prop := ∀ (a : ℕ → ℕ) (n s r : ℕ), a 0 = 3 →
  (∀ i < n, IsLeast {m : ℕ | 0 < m ∧ (∀ j ≤ i, a j ≠ m) ∧ PythPair (a i) m}
    (a (i+1))) →
  5 ≤ s → ¬ s.Prime → r^2+1 = 2*s^2 → a n = 2*s →
  (∃ i j : ℕ, i < j ∧ j+1 = n ∧ a i = s^2-1 ∧ a (i+1) = r ∧ a j = s^2+1) →
  (∃ i < n, a i = r-1) → (∃ j < n, a j = r+1) →
  ∃ y : ℕ, 0 < y ∧ (∀ i ≤ n, a i ≠ y) ∧ PythPair (a n) y

theorem main : H1 → H2 → OMA.R_oeis_a236243_R1.H1 := by
  intro h1 h2 a n h0 hgreedy he
  rcases he with hsmall | ⟨s,r,hN,hr | hr⟩
  · exact small_endpoint_has_unused_partner h0 hgreedy hsmall
  · by_cases hs : 5 ≤ s
    · by_contra hdead
      have hEdges := negative_pell_dead_end_edges hgreedy hs hr hN hdead
      obtain ⟨hl,hh⟩ := negative_pell_hypotenuse_partners_visited hs hr hN hdead
      by_cases hp : s.Prime
      · exact hdead (h1 a n s r h0 hgreedy hs hp hr hN hEdges hl hh)
      · exact hdead (h2 a n s r h0 hgreedy hs hp hr hN hEdges hl hh)
    · apply small_endpoint_has_unused_partner h0 hgreedy
      by_contra! hb
      have hs3 : 3 ≤ s := by omega
      have hs2 := Nat.pow_le_pow_left (show s ≤ 4 by omega) 2
      have hr6 : r < 6 := by
        by_contra! ha
        have := Nat.pow_le_pow_left ha 2
        omega
      exact no_small_negative_pell ⟨s,by omega⟩ ⟨r,hr6⟩ hs3 hr
  · exact positive_pell_full_extension h0 hgreedy hr hN

end OMA.R_oeis_a236243_R1_H1_R1
