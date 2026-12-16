import OMAStatements.S_mo_279592

namespace OMA.Radix

def shifts : List (ℤ × ℤ) := [(0,0),(1,0),(-2,0),(5,1),(2,-1),(-7,1),(-3,-1),(7,-2),(-6,1),(-19,4),(991,227),(-80,18),(-430,-99),(90,-21)]

def low (x X : ℤ) : ℤ := if 0 ≤ x ∨ X ≤ 0 then min (x^2) (X^2) else 0

def high (x X : ℤ) : ℤ := max (x^2) (X^2)

lemma square_bounds (x X : ℤ) (u : ℚ) (hx : (x : ℚ) ≤ u) (hX : u ≤ X) :
    (low x X : ℚ) ≤ u^2 ∧ u^2 ≤ (high x X : ℚ) := by
  constructor
  · unfold low
    split_ifs with h
    · rw [Int.cast_min]
      rcases h with h | h
      · have hz : (0 : ℚ) ≤ x := by exact_mod_cast h
        apply min_le_of_left_le
        push_cast
        nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ u+x by linarith)]
      · have hz : (X : ℚ) ≤ 0 := by exact_mod_cast h
        apply min_le_of_right_le
        push_cast
        nlinarith [mul_nonneg (sub_nonneg.mpr hX) (show 0 ≤ -u-X by linarith)]
    · push_cast
      positivity
  · unfold high
    rw [Int.cast_max]
    by_cases hu : 0 ≤ u
    · apply le_max_of_le_right
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.mpr hX) (show 0 ≤ (X:ℚ)+u by linarith)]
    · apply le_max_of_le_left
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ -u-x by linarith)]

def fine (D x y w i j : ℤ) : Bool :=
  let A := x + i*D
  let B := y + j*D
  decide (high A (A+w) - 19 * low B (B+w) < D^2) &&
    decide (-(D^2) < low A (A+w) - 19 * high B (B+w))

def tile (D x y w : ℤ) : Bool := shifts.any (fun (i,j) => fine D x y w i j)

def cover (D x y : ℤ) : ℕ → Bool
  | 0 => tile D x y 1
  | k+1 => tile D x y (2^(k+1)) ||
    let w : ℤ := 2^k
    cover D x y k && cover D (x+w) y k && cover D x (y+w) k && cover D (x+w) (y+w) k

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
lemma tile_cert : cover (2^20) 0 0 19 = true := by decide

lemma tile_sound (D x y w : ℤ) (u v : ℚ) (hD : (D : ℚ) ≠ 0)
    (hu : (x : ℚ) ≤ u ∧ u ≤ ((x+w : ℤ) : ℚ))
    (hv : (y : ℚ) ≤ v ∧ v ≤ ((y+w : ℤ) : ℚ)) (h : tile D x y w = true) :
    ∃ i j : ℤ, |(u/D+i)^2 - 19*(v/D+j)^2| < 1 := by
  unfold tile at h
  obtain ⟨⟨i,j⟩, _, hij⟩ := List.any_eq_true.mp h
  simp only [fine, Bool.and_eq_true, decide_eq_true_eq] at hij
  let A := x+i*D
  let B := y+j*D
  have hax : (A : ℚ) ≤ u+(i:ℚ)*D := by dsimp [A]; push_cast; linarith [hu.1]
  have haX : u+(i:ℚ)*D ≤ ((A+w : ℤ) : ℚ) := by dsimp [A]; push_cast at hu ⊢; linarith [hu.2]
  have hby : (B : ℚ) ≤ v+(j:ℚ)*D := by dsimp [B]; push_cast; linarith [hv.1]
  have hbY : v+(j:ℚ)*D ≤ ((B+w : ℤ) : ℚ) := by dsimp [B]; push_cast at hv ⊢; linarith [hv.2]
  have h₁ := (show (high A (A+w) - 19 * low B (B+w) : ℤ) < D^2 from hij.1)
  have h₂ := (show -(D^2) < (low A (A+w) - 19 * high B (B+w) : ℤ) from hij.2)
  have h₁' : (high A (A+w) : ℚ) - 19 * (low B (B+w) : ℚ) < (D : ℚ)^2 := by exact_mod_cast h₁
  have h₂' : -((D : ℚ)^2) < (low A (A+w) : ℚ) - 19 * (high B (B+w) : ℚ) := by exact_mod_cast h₂
  obtain ⟨h₃,h₄⟩ := square_bounds _ _ _ hax haX
  obtain ⟨h₅,h₆⟩ := square_bounds _ _ _ hby hbY
  have ep : (u/D+(i:ℚ))^2 - 19*(v/D+(j:ℚ))^2 =
      ((u+(i:ℚ)*D)^2 - 19*(v+(j:ℚ)*D)^2) / (D : ℚ)^2 := by field_simp
  refine ⟨i,j,?_⟩
  rw [ep, abs_div, abs_of_pos (sq_pos_of_ne_zero hD), div_lt_iff₀ (sq_pos_of_ne_zero hD), one_mul, abs_lt]
  constructor <;> linarith

lemma cover_sound (D : ℤ) (u v : ℚ) (hD : (D:ℚ) ≠ 0) (k : ℕ) (x y : ℤ)
    (hu : (x:ℚ) ≤ u ∧ u ≤ ((x+2^k : ℤ) : ℚ))
    (hv : (y:ℚ) ≤ v ∧ v ≤ ((y+2^k : ℤ) : ℚ)) (hc : cover D x y k = true) :
    ∃ i j : ℤ, |(u/D+i)^2 - 19*(v/D+j)^2| < 1 := by
  induction k generalizing x y with
  | zero => simpa [cover, pow_zero] using tile_sound D x y 1 u v hD (by simpa using hu) (by simpa using hv) hc
  | succ k ih =>
    rw [cover, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · exact tile_sound D x y _ u v hD hu hv hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := hc
    push_cast at hu hv
    rw [pow_succ] at hu hv
    by_cases hx : u ≤ (x : ℚ)+2^k <;> by_cases hy : v ≤ (y : ℚ)+2^k
    · apply ih x y _ _ h₁ <;> push_cast
      · exact ⟨hu.1,hx⟩
      · exact ⟨hv.1,hy⟩
    · apply ih x (y+2^k) _ _ h₃ <;> push_cast <;> constructor <;> linarith [hu.1,hv.1,hu.2,hv.2]
    · apply ih (x+2^k) y _ _ h₂ <;> push_cast <;> constructor <;> linarith [hu.1,hv.1,hu.2,hv.2]
    · apply ih (x+2^k) (y+2^k) _ _ h₄ <;> push_cast <;> constructor <;> linarith [hu.1,hv.1,hu.2,hv.2]

lemma approx_box (x y : ℚ) (hx : 0 ≤ x) (hX : x ≤ 1/2) (hy : 0 ≤ y) (hY : y ≤ 1/2) :
    ∃ i j : ℤ, |(x+i)^2 - 19*(y+j)^2| < 1 := by
  obtain ⟨i,j,h⟩ := cover_sound (2^20) ((2^20)*x) ((2^20)*y) (by norm_num) 19 0 0
    (by norm_num; constructor <;> linarith) (by norm_num; constructor <;> linarith) tile_cert
  norm_num at h
  exact ⟨i,j,h⟩

lemma centered (x : ℚ) : ∃ m s : ℤ, (s : ℚ)^2 = 1 ∧ 0 ≤ s * (x - m) ∧ s * (x-m) ≤ 1/2 := by
  let m : ℤ := ⌊x+1/2⌋
  have h₁ : (m : ℚ) ≤ x+1/2 := Int.floor_le _
  have h₂ : x+1/2 < (m : ℚ)+1 := Int.lt_floor_add_one _
  by_cases h : 0 ≤ x-m
  · refine ⟨m, 1, ?_⟩
    simp only [Int.cast_one, one_pow, one_mul, true_and]
    exact ⟨h, by linarith⟩
  · refine ⟨m, -1, ?_⟩
    simp only [Int.cast_neg, Int.cast_one, neg_one_mul]
    constructor
    · norm_num
    constructor <;> linarith

lemma undo (x : ℚ) (m s i : ℤ) (hs : (s : ℚ)^2 = 1) :
    ((s : ℚ)*(x-m)+i)^2 = (x-((m : ℚ)-s*i))^2 := by
  calc
    _ = (s : ℚ)^2*(x-((m : ℚ)-s*i))^2 := by
      rw [← mul_pow]
      congr 1
      calc
        _ = (s : ℚ)*(x-((m : ℚ)-s*i)) - ((s : ℚ)^2-1)*i := by ring
        _ = _ := by rw [hs]; ring
    _ = _ := by rw [hs, one_mul]

lemma approx (x y : ℚ) : ∃ i j : ℤ, |(x-i)^2 - 19*(y-j)^2| < 1 := by
  obtain ⟨m,s,hs,h₁,h₂⟩ := centered x
  obtain ⟨n,t,ht,h₃,h₄⟩ := centered y
  obtain ⟨i,j,h⟩ := approx_box _ _ h₁ h₂ h₃ h₄
  refine ⟨m-s*i,n-t*j,?_⟩
  push_cast
  rwa [undo x m s i hs, undo y n t j ht] at h

abbrev R := Zsqrtd (↑(19 : ℕ) : ℤ)

instance : Zsqrtd.Nonsquare 19 := by
  constructor
  intro n h
  have hn : n ≤ 4 := by nlinarith
  interval_cases n <;> norm_num at h

def degree (z : R) : ℕ := z.norm.natAbs

def a : R := ⟨0, 1⟩
def b : R := ⟨13, 3⟩

lemma nonzero_norm (z : R) (hz : z ≠ 0) : z.norm ≠ 0 := by
  intro h
  obtain ⟨hr, hi⟩ := Zsqrtd.divides_sq_eq_zero_z (d := 19) (x := z.re) (y := z.im)
    (by simpa [Zsqrtd.norm_def, sub_eq_zero] using h)
  exact hz (Zsqrtd.ext hr hi)

lemma degree_le (x y : R) (hy : y ≠ 0) : degree x ≤ degree (x*y) := by
  simp only [degree, Zsqrtd.norm_mul, Int.natAbs_mul]
  exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr (nonzero_norm y hy))

lemma bs : degree b = 2 := by decide
lemma as_ : degree a = 19 := by decide

lemma modSq (m x : ℤ) : (x*x) % m = (x%m * (x%m)) % m := Int.mul_emod ..

lemma mod_three (x y : Fin 3) :
    (((x.val:ℤ)*(x.val:ℤ))%3 - ((19%3)*(((y.val:ℤ)*(y.val:ℤ))%3))%3)%3 = 1 → (y.val:ℤ) = 0 := by
  revert x y
  decide

lemma mod_four (x y : Fin 4) :
    (((x.val:ℤ)*(x.val:ℤ))%4 - ((19%4)*(((y.val:ℤ)*(y.val:ℤ))%4))%4)%4 ≠ (-1:ℤ)%4 := by
  revert x y
  decide

lemma unit_im (z : R) (h : degree z = 1) : 3 ∣ z.im := by
  have hn : z.norm = 1 ∨ z.norm = -1 := by
    change z.norm.natAbs = 1 at h
    omega
  have he : z.norm = z.re*z.re - 19*(z.im*z.im) := by
    rw [Zsqrtd.norm_def]
    change z.re * z.re - 19*z.im*z.im = _
    ring
  rcases hn with hn | hn
  · rw [he] at hn
    have h' := congrArg (fun n : ℤ => n % 3) hn
    change (z.re*z.re - 19*(z.im*z.im)) % 3 = 1 at h'
    rw [Int.sub_emod, Int.mul_emod 19 (z.im*z.im), modSq 3 z.re, modSq 3 z.im] at h'
    have h₁ : 0 ≤ z.re % 3 := Int.emod_nonneg _ (by decide)
    have h₃ : 0 ≤ z.im % 3 := Int.emod_nonneg _ (by decide)
    let X : Fin 3 := ⟨(z.re%3).toNat, by omega⟩
    let Y : Fin 3 := ⟨(z.im%3).toNat, by omega⟩
    have eX : (X.val:ℤ) = z.re%3 := Int.toNat_of_nonneg h₁
    have eY : (Y.val:ℤ) = z.im%3 := Int.toNat_of_nonneg h₃
    rw [Int.dvd_iff_emod_eq_zero, ← eY]
    apply mod_three X Y
    simpa only [eX,eY] using h'
  · rw [he] at hn
    exfalso
    have h' := congrArg (fun n : ℤ => n % 4) hn
    change (z.re*z.re - 19*(z.im*z.im)) % 4 = (-1 : ℤ) % 4 at h'
    rw [Int.sub_emod, Int.mul_emod 19 (z.im*z.im), modSq 4 z.re, modSq 4 z.im] at h'
    have h₁ : 0 ≤ z.re % 4 := Int.emod_nonneg _ (by decide)
    have h₃ : 0 ≤ z.im % 4 := Int.emod_nonneg _ (by decide)
    let X : Fin 4 := ⟨(z.re%4).toNat, by omega⟩
    let Y : Fin 4 := ⟨(z.im%4).toNat, by omega⟩
    have eX : (X.val:ℤ) = z.re%4 := Int.toNat_of_nonneg h₁
    have eY : (Y.val:ℤ) = z.im%4 := Int.toNat_of_nonneg h₃
    apply mod_four X Y
    simpa only [eX,eY] using h'

lemma digit (z : R) (h : degree z < degree b) : 3 ∣ z.im := by
  rw [bs] at h
  by_cases hz : z = 0
  · simp [hz]
  apply unit_im
  have hp := Int.natAbs_pos.mpr (nonzero_norm z hz)
  change z.norm.natAbs < 2 at h
  change z.norm.natAbs = 1
  omega

lemma mul_im_div {x y : R} (hx : 3 ∣ x.im) (hy : 3 ∣ y.im) : 3 ∣ (x*y).im := by
  change 3 ∣ x.re*y.im + x.im*y.re
  exact dvd_add (dvd_mul_of_dvd_right hy _) (dvd_mul_of_dvd_left hx _)

lemma pow_im_div (n : ℕ) : 3 ∣ (b^n).im := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact mul_im_div ih (by decide)

lemma bad (n : ℕ) (r : Fin (n+1) → R)
    (h : ∀ i, degree (r i) < degree b)
    (he : a = ∑ i, r i * b^(i : ℕ)) : False := by
  classical
  have aux (s : Finset (Fin (n+1))) : 3 ∣ (∑ i ∈ s, r i*b^(i : ℕ)).im := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      change 3 ∣ (r i*b^(i : ℕ)).im + (∑ j ∈ s, r j*b^(j : ℕ)).im
      exact dvd_add (mul_im_div (digit _ (h i)) (pow_im_div i)) ih
  have hd := aux Finset.univ
  rw [← he] at hd
  exact (by decide : ¬ (3 : ℤ) ∣ a.im) hd

lemma divide (x y : R) (hy : y ≠ 0) : ∃ q : R, degree (x-y*q) < degree y := by
  let w := x * star y
  let d := y.norm
  have hd : d ≠ 0 := nonzero_norm y hy
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  obtain ⟨i,j,h⟩ := approx ((w.re : ℚ)/d) ((w.im : ℚ)/d)
  let q : R := ⟨i,j⟩
  let r := x-y*q
  have he : r * star y = w - (d : R)*q := by
    change (x-y*q)*star y = _
    rw [sub_mul, sub_right_inj]
    calc
      _ = (y * star y)*q := by ring
      _ = _ := by rw [← Zsqrtd.norm_eq_mul_conj]
  have hp : ((r * star y).norm : ℚ) = (r.norm : ℚ)*d := by simp [d, Zsqrtd.norm_conj]
  have hr : ((r.norm : ℚ)*d)/d^2 = ((w.re:ℚ)/d-i)^2 - 19*((w.im:ℚ)/d-j)^2 := by
    rw [← hp, he]
    simp [Zsqrtd.norm_def, q]
    field_simp
  rw [← hr, show ((r.norm : ℚ)*d)/d^2 = (r.norm : ℚ)/d by field_simp,
    abs_div, div_lt_iff₀ (abs_pos.mpr hdq), one_mul] at h
  refine ⟨q, ?_⟩
  change r.norm.natAbs < d.natAbs
  have hi : |r.norm| < |d| := by exact_mod_cast h
  simpa only [Int.abs_eq_natAbs, Int.ofNat_lt] using hi

end OMA.Radix

open OMA.Radix

theorem OMA.solution : type_of% @OMA.S_mo_279592.main := by
  classical
  let q (x y : R) : R := if h : y = 0 then 0 else Classical.choose (divide x y h)
  let E : EuclideanDomain R :=
    { toCommRing := inferInstance
      toNontrivial := inferInstance
      quotient := q
      quotient_zero := fun x => by simp [q]
      remainder := fun x y => x - y*q x y
      quotient_mul_add_remainder_eq := fun x y => by ring
      r := fun x y => degree x < degree y
      r_wellFounded := (measure degree).wf
      remainder_lt := fun x y hy => by
        simpa only [q, dif_neg hy] using Classical.choose_spec (divide x y hy)
      mul_left_not_lt := fun x y hy => not_lt_of_ge (degree_le x y hy) }
  refine ⟨R, E, degree, fun _ _ => Iff.rfl, a, b, by decide, ?_, by decide, ?_, ?_⟩
  · intro h
    have h' := Zsqrtd.norm_eq_one_iff.mpr h
    change degree a = 1 at h'
    exact (by decide : (19:ℕ) ≠ 1) (as_.symm.trans h')
  · intro h
    have h' := Zsqrtd.norm_eq_one_iff.mpr h
    change degree b = 1 at h'
    exact (by decide : (2:ℕ) ≠ 1) (bs.symm.trans h')
  · rintro ⟨n,r,hd,he⟩
    exact bad n r hd he
