import OMAReductions.R_oeis_a349931_R3

-- Credit: @Aranduil
/-!
# Nonvanishing of complementary Bell numbers at 78n + 2, n > 0

Write M_j for the alternating Stirling sum weighted by the falling
factorial of degree j. Group the moments in triples of degrees
3k, 3k+1, 3k+2 and divide each triple by 3^k. This is integral by
the scaled recurrence proved below.

Modulo 3, the operator L = E^3 - E + 1 in the time shift E takes the
k-th triple to k times the preceding triple. Thus L^3 vanishes, and
E^9 - E^3 + 1 annihilates each coordinate modulo 3. This implies
period 78. In particular (E^78 - 1)/3 sends solutions of the scaled
recurrence to solutions. Tripling the step gains a power of 3.

The initial values at 80 and 158 show that a zero in class 2 mod 78
must be 2 mod 234. At 236 the value is 27 mod 81. After each further
tripling the rescaled first difference at 2 stays 3 mod 9. Hence a
zero must be congruent to 2 modulo arbitrarily high powers of 3.

The argument needs neither the condition modulo 5 nor the full
congruence modulo 156. The weighted-sum identity below is adapted
from the parent reduction by @TheBeems (Apache-2.0).
-/
namespace BellLift
private abbrev Grid := ℕ → ℕ → ℤ

private def System (a b c : Grid) : Prop :=
  ∀ n k,
    a (n+1) k = b n k + (3*(k:ℤ)-1)*a n k - k*c n (k-1) ∧
    b (n+1) k = c n k + (3*(k:ℤ))*b n k - (3*(k:ℤ)+1)*a n k ∧
    c (n+1) k = 3*a n (k+1) + (3*(k:ℤ)+1)*c n k - (3*(k:ℤ)+2)*b n k

private def lower (a : Grid) : Grid :=
  fun n k => a (n+3) k - a (n+1) k + a n k

private lemma lower_system {a b c : Grid} (h : System a b c) :
    System (lower a) (lower b) (lower c) := by
  intro n k
  obtain ⟨ha,hb,hc⟩ := h n k
  obtain ⟨ia,ib,ic⟩ := h (n+1) k
  obtain ⟨ja,jb,jc⟩ := h (n+3) k
  simp only [lower, show n+1+3 = n+3+1 by omega]
  constructor
  · linear_combination ja - ia + ha
  constructor
  · linear_combination jb - ib + hb
  · linear_combination jc - ic + hc

private lemma lower_congr {a b c : Grid} (h : System a b c) (n k : ℕ) :
    ((lower a n k : ℤ) : ZMod 3) = k * (a n (k-1) : ZMod 3) ∧
    ((lower b n k : ℤ) : ZMod 3) = k * (b n (k-1) : ZMod 3) ∧
    ((lower c n k : ℤ) : ZMod 3) = k * (c n (k-1) : ZMod 3) := by
  have ha (m j : ℕ) : (a (m+1) j : ZMod 3) =
      (b m j : ZMod 3) + (3*j - 1)*(a m j : ZMod 3) - j*(c m (j-1) : ZMod 3) := by
    rw [(h m j).1]
    push_cast
    rfl
  have hb (m j : ℕ) : (b (m+1) j : ZMod 3) =
      (c m j : ZMod 3) + 3*j*(b m j : ZMod 3) - (3*j+1)*(a m j : ZMod 3) := by
    rw [(h m j).2.1]
    push_cast
    rfl
  have hc (m j : ℕ) : (c (m+1) j : ZMod 3) =
      3*(a m (j+1) : ZMod 3) + (3*j+1)*(c m j : ZMod 3) -
      (3*j+2)*(b m j : ZMod 3) := by
    rw [(h m j).2.2]
    push_cast
    rfl
  have h3 : (3 : ZMod 3) = 0 := by decide
  simp only [h3, zero_mul, zero_add, one_mul, zero_sub, neg_mul] at ha hb hc
  simp only [lower, Int.cast_add, Int.cast_sub, show n+3 = n+1+1+1 by omega, ha, hb, hc]
  clear h3 ha hb hc h
  constructor
  · grind
  constructor <;> grind

private lemma triple_congr {a b c : Grid} (h : System a b c) (n k : ℕ) :
    (a (n+9) k : ZMod 3) = (a (n+3) k : ZMod 3) - a n k ∧
    (b (n+9) k : ZMod 3) = (b (n+3) k : ZMod 3) - b n k ∧
    (c (n+9) k : ZMod 3) = (c (n+3) k : ZMod 3) - c n k := by
  have hp : (k : ZMod 3) * ((k-1 : ℕ) : ZMod 3) * ((k-1-1 : ℕ) : ZMod 3) = 0 := by
    rcases k with _ | _ | k
    · norm_num
    · norm_num
    · rw [Nat.succ_sub_one, Nat.succ_sub_one]
      push_cast
      exact (by decide : ∀ t : ZMod 3, (t+1+1)*(t+1)*t = 0) k
  obtain ⟨x,y,z⟩ := lower_congr (lower_system (lower_system h)) n k
  obtain ⟨x',y',z'⟩ := lower_congr (lower_system h) n (k-1)
  obtain ⟨x'',y'',z''⟩ := lower_congr h n (k-1-1)
  rw [x',x'',← mul_assoc,← mul_assoc,hp,zero_mul] at x
  rw [y',y'',← mul_assoc,← mul_assoc,hp,zero_mul] at y
  rw [z',z'',← mul_assoc,← mul_assoc,hp,zero_mul] at z
  simp only [lower, Int.cast_add, Int.cast_sub, Nat.add_assoc] at x y z
  constructor
  · grind
  constructor <;> grind

private lemma period (u : ℕ → ZMod 3)
    (hu : ∀ n, u (n+9) = u (n+3) - u n) (n : ℕ) : u (n+78) = u n := by
  let step : ZMod 3 × ZMod 3 × ZMod 3 → ZMod 3 × ZMod 3 × ZMod 3 :=
    fun (x,y,z) => (y,z,y-x)
  have hc : ∀ x y z : ZMod 3, (step^[26] (x,y,z)).1 = x := by
    unfold step
    decide +kernel
  have hi (j : ℕ) : step^[j] (u n, u (n+3), u (n+6)) =
      (u (n+3*j),u (n+3*j+3),u (n+3*j+6)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, Nat.mul_succ, ← Nat.add_assoc]
      dsimp [step]
      rw [← hu (n+3*j)]
  exact (congrArg Prod.fst (hi 26)).symm.trans (hc _ _ _)


private def Good (x : ℕ → ℤ) : Prop :=
  ∃ a b c, System a b c ∧ ∀ n, a n 0 = x n

private def Gain (d e : ℕ) : Prop :=
  ∀ x, Good x → ∃ y, Good y ∧ ∀ n, x (n+d) - x n = 3^e * y n

private lemma gain78 : Gain 78 1 := by
  intro x hx
  obtain ⟨a,b,c,h,hx⟩ := hx
  let diff (v : Grid) : Grid := fun n k => (v (n+78) k - v n k) / 3
  have invariant (v : Grid)
      (hv : ∀ n k, (v (n+9) k : ZMod 3) = (v (n+3) k : ZMod 3) - v n k)
      (n k : ℕ) : 3 * diff v n k = v (n+78) k - v n k := by
    have he := period (fun i => (v i k : ZMod 3)) (fun i => hv i k) n
    have hdiv : ((3:ℕ) : ℤ) ∣ v (n+78) k - v n k := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
      exact he
    exact Int.mul_ediv_cancel' hdiv
  have ha := invariant a (fun n k => (triple_congr h n k).1)
  have hb := invariant b (fun n k => (triple_congr h n k).2.1)
  have hc := invariant c (fun n k => (triple_congr h n k).2.2)
  refine ⟨fun n => diff a n 0, ⟨diff a, diff b, diff c, ?_, fun _ => rfl⟩, ?_⟩
  · intro n k
    obtain ⟨ia,ib,ic⟩ := h (n+78) k
    obtain ⟨ja,jb,jc⟩ := h n k
    have eq : n+1+78 = n+78+1 := by omega
    rw [← eq] at ia ib ic
    constructor
    · apply mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0)
      linear_combination ha (n+1) k + ia - ja - hb n k - (3*(k:ℤ)-1)*ha n k + k*hc n (k-1)
    constructor
    · apply mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0)
      linear_combination hb (n+1) k + ib - jb - hc n k - (3*(k:ℤ))*hb n k + (3*(k:ℤ)+1)*ha n k
    · apply mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0)
      linear_combination hc (n+1) k + ic - jc - 3*ha n (k+1) - (3*(k:ℤ)+1)*hc n k + (3*(k:ℤ)+2)*hb n k
  · intro n
    rw [pow_one, ha, hx, hx]

private lemma combine {y z : ℕ → ℤ} (hy : Good y) (hz : Good z) (t : ℤ) (d : ℕ) :
    Good (fun n => y n + t * (2*z n + z (n+d))) := by
  obtain ⟨a,b,c,h,hx⟩ := hy
  obtain ⟨u,v,w,g,hu⟩ := hz
  let f (s r : Grid) : Grid := fun n k => s n k + t * (2*r n k + r (n+d) k)
  refine ⟨f a u, f b v, f c w, ?_, ?_⟩
  · intro n k
    obtain ⟨ha,hb,hc⟩ := h n k
    obtain ⟨ia,ib,ic⟩ := g n k
    obtain ⟨ja,jb,jc⟩ := g (n+d) k
    simp only [f, show n+1+d = n+d+1 by omega]
    constructor
    · linear_combination ha + t*(2*ia + ja)
    constructor
    · linear_combination hb + t*(2*ib + jb)
    · linear_combination hc + t*(2*ic + jc)
  · intro n
    simp only [f, hx, hu]

private lemma three_steps {d e : ℕ} {x y z : ℕ → ℤ}
    (hy : ∀ n, x (n+d) - x n = 3^(e+1) * y n)
    (hz : ∀ n, y (n+d) - y n = 3^(e+1) * z n) (n : ℕ) :
    x (n+d*3) - x n = 3^(e+1+1) * (y n + 3^e * (2*z n + z (n+d))) := by
  rw [show n+d*3 = n+d+d+d by omega, pow_succ]
  linear_combination hy n + hy (n+d) + hy (n+d+d) +
    (3:ℤ)^(e+1)*(2*hz n + hz (n+d))

private lemma gain_mul {d e : ℕ} (h : Gain d (e+1)) : Gain (d*3) (e+1+1) := by
  intro x hx
  obtain ⟨y,hy,ey⟩ := h x hx
  obtain ⟨z,hz,ez⟩ := h y hy
  exact ⟨_, combine hy hz (3^e) d, three_steps ey ez⟩

private lemma gain_all (k : ℕ) : Gain (234*3^k) (k+2) := by
  induction k with
  | zero => exact gain_mul (e := 0) gain78
  | succ k ih =>
    rw [pow_succ, ← mul_assoc]
    exact gain_mul (e := k+1) ih

private lemma leading {x : ℕ → ℤ} (hx : Good x) (h0 : x 2 = 0)
    (h1 : (81:ℤ) ∣ x 236 - 27) (k : ℕ) :
    ∃ y, Good y ∧ (∀ n, x (n+234*3^k) - x n = 3^(k+2) * y n) ∧ (9:ℤ) ∣ y 2 - 3 := by
  induction k with
  | zero =>
    obtain ⟨y,hy,ey⟩ := gain_all 0 x hx
    refine ⟨y,hy,ey,?_⟩
    obtain ⟨t,ht⟩ := h1
    have hh := ey 2
    norm_num [h0] at hh
    exact ⟨t, by linarith⟩
  | succ k ih =>
    obtain ⟨y,hy,ey,hy2⟩ := ih
    obtain ⟨z,hz,ez⟩ := gain_all k y hy
    obtain ⟨w,_,ew⟩ := gain_all k z hz
    rw [pow_succ 3 k, ← mul_assoc]
    refine ⟨_, combine hy hz (3^(k+1)) (234*3^k), three_steps (e := k+1) ey ez, ?_⟩
    obtain ⟨t,ht⟩ := hy2
    refine ⟨t + 3^k * (z 2 + 3^(k+1) * w 2), ?_⟩
    linear_combination ht + (3:ℤ)^(k+1) * ew 2

private lemma first_digit {x : ℕ → ℤ} (hx : Good x) (h0 : x 2 = 0)
    (h1 : (81:ℤ) ∣ x 236 - 27) (k q : ℕ) (hzero : x (2+234*3^k*q) = 0) : 3 ∣ q := by
  obtain ⟨y,hy,ey,hy2⟩ := leading hx h0 h1 k
  obtain ⟨z,_,ez⟩ := gain_all k y hy
  let d := 234*3^k
  have hres (t : ℕ) : (9:ℤ) ∣ y (2+d*t) - 3 := by
    induction t with
    | zero => simpa using hy2
    | succ t ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      obtain ⟨r,hr⟩ := ih
      exact ⟨r + 3^k * z (2+d*t), by
        dsimp [d] at *
        linear_combination hr + ez (2+234*3^k*t)⟩
  have hsum (t : ℕ) : ∃ v : ℤ, x (2+d*t) = 3^(k+2) * (3*(t:ℤ) + 9*v) := by
    induction t with
    | zero => exact ⟨0, by simp [h0]⟩
    | succ t ih =>
      obtain ⟨v,hv⟩ := ih
      obtain ⟨r,hr⟩ := hres t
      refine ⟨v+r, ?_⟩
      rw [Nat.mul_succ, ← Nat.add_assoc, Nat.cast_succ]
      dsimp [d] at *
      linear_combination hv + ey (2+234*3^k*t) + (3:ℤ)^(k+2)*hr
  obtain ⟨v,hv⟩ := hsum q
  rw [show 2+d*q = 2+234*3^k*q from rfl, hzero] at hv
  have hz : 3*(q:ℤ)+9*v = 0 :=
    (mul_eq_zero.mp hv.symm).resolve_left (pow_ne_zero _ (by decide))
  omega

private lemma unique {x : ℕ → ℤ} (hx : Good x) (h0 : x 2 = 0)
    (h1 : (81:ℤ) ∣ x 236 - 27) (m : ℕ) (hm : m % 234 = 2) (hz : x m = 0) : m = 2 := by
  let a := m / 234
  have ha : m = 2 + 234 * a := by dsimp [a]; omega
  have hall (k : ℕ) : 3^k ∣ a := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨q,hq⟩ := ih
      have hm' : m = 2+234*3^k*q := by rw [ha, hq, Nat.mul_assoc]
      have hd := first_digit hx h0 h1 k q (hm' ▸ hz)
      rw [hq, pow_succ]
      exact Nat.mul_dvd_mul_left _ hd
  by_cases ha0 : a = 0
  · rw [ha, ha0, mul_zero, add_zero]
  · have hlt : a < 3^a := Nat.lt_pow_self (by decide)
    exact False.elim (hlt.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) (hall a)))

private lemma initial_digit {x : ℕ → ℤ} (hx : Good x) (h0 : x 2 = 0)
    (h1 : (27:ℤ) ∣ x 80 - 9) (h2 : (27:ℤ) ∣ x 158 - 18)
    (m : ℕ) (hm : m % 78 = 2) (hz : x m = 0) : m % 234 = 2 := by
  obtain ⟨y,hy,ey⟩ := gain78 _ hx
  obtain ⟨z,hz',ez⟩ := gain78 _ hy
  obtain ⟨w,_,ew⟩ := gain78 _ hz'
  obtain ⟨s,hs⟩ := h1
  obtain ⟨t,ht⟩ := h2
  have iy := ey 2
  have iz := ez 2
  have iy' := ey 80
  norm_num [h0] at iy iz iy'
  have zw (q : ℕ) : (3:ℤ) ∣ z (2+78*q) := by
    induction q with
    | zero => simp only [mul_zero,add_zero]; omega
    | succ q ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      have he := ew (2+78*q)
      simp only [pow_one] at he
      omega
  have yw (q : ℕ) : (9:ℤ) ∣ y (2+78*q) - 3 := by
    induction q with
    | zero => simp only [mul_zero,add_zero]; omega
    | succ q ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      have he := ez (2+78*q)
      simp only [pow_one] at he
      have := zw q
      omega
  have xw (q : ℕ) : (27:ℤ) ∣ x (2+78*q) - 9*(q:ℤ) := by
    induction q with
    | zero => simp [h0]
    | succ q ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, Nat.cast_succ]
      have he := ey (2+78*q)
      simp only [pow_one] at he
      have := yw q
      omega
  have ht' := xw (m/78)
  rw [show 2 + 78 * (m / 78) = m by omega, hz] at ht'
  omega
private theorem wilf_weighted_succ {R : Type*} [CommRing R] (f : R → R) (n : ℕ) :
    (∑ k ∈ Finset.range (n+1+1), f (k : R) * (-1)^k * (Nat.stirlingSecond (n+1) k : R)) =
    ∑ k ∈ Finset.range (n+1), ((k : R) * f (k : R) - f ((k : R)+1)) *
      (-1)^k * (Nat.stirlingSecond n k : R) := by
  let action (f : R → R) (x : R) : R :=
      x * f x - f (x + 1)

  let weighted (f : R → R) (n : ℕ) : R :=
      ∑ k ∈ Finset.range (n+1), f (k : R) * (-1)^k * (Nat.stirlingSecond n k : R)

  let A (k : ℕ) : R :=
    f (k : R) * (-1)^k * ((k : R) * (Nat.stirlingSecond n k : R))
  let B (k : ℕ) : R :=
    f ((k : R) + 1) * (-1)^k * (Nat.stirlingSecond n k : R)
  have f₀ : A 0 = 0 := by simp [A]
  have f₁ : A (n+1) = 0 := by
    simp [A, Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self n)]
  have shifted : (∑ k ∈ Finset.range (n+1), A (k+1)) =
      ∑ k ∈ Finset.range (n+1), A k := by
    have s₁ := Finset.sum_range_succ' A (n+1)
    have s₂ := Finset.sum_range_succ A (n+1)
    rw [f₀, add_zero] at s₁
    rw [f₁, add_zero] at s₂
    exact s₁.symm.trans s₂
  change weighted f (n+1) = weighted (action f) n
  calc
    weighted f (n+1) =
        ∑ k ∈ Finset.range (n+1), (A (k+1) - B k) := by
      simp only [weighted]
      rw [Finset.sum_range_succ']
      simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, mul_zero, add_zero]
      apply Finset.sum_congr rfl
      intro k _
      rw [Nat.stirlingSecond_succ_succ]
      simp only [A, B, Nat.cast_add, Nat.cast_one, Nat.cast_mul, pow_succ]
      ring
    _ = (∑ k ∈ Finset.range (n+1), A k) -
        ∑ k ∈ Finset.range (n+1), B k := by rw [Finset.sum_sub_distrib, shifted]
    _ = weighted (action f) n := by
      simp only [weighted]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      simp only [A, B, action]
      ring

private def fall : ℕ → ℤ → ℤ
  | 0, _ => 1
  | j+1, x => fall j x * (x - (j : ℤ))

private lemma translated (j : ℕ) (x : ℤ) :
    fall (j+1) (x+1) = fall (j+1) x + (j+1 : ℤ) * fall j x := by
  induction j with
  | zero => simp [fall]
  | succ j ih =>
    rw [fall, ih]
    conv => rhs; lhs; rw [fall]
    rw [show fall (j+1) x = fall j x * (x - (j : ℤ)) from rfl]
    push_cast
    ring

private def moment (n j : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n+1), fall j k * (-1)^k * (Nat.stirlingSecond n k : ℤ)

private lemma first_step (n : ℕ) :
    moment (n+1) 0 = moment n 1 - moment n 0 := by
  unfold moment
  rw [wilf_weighted_succ, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp [fall]
  ring

private lemma moment_step (n j : ℕ) :
    moment (n+1) (j+1) = moment n (j+2) + (j : ℤ) * moment n (j+1) -
      (j+1 : ℤ) * moment n j := by
  unfold moment
  rw [wilf_weighted_succ, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [translated, show fall (j+2) k = fall (j+1) k * ((k : ℤ) - ((j+1 : ℕ) : ℤ)) from rfl]
  push_cast
  ring


private def states : ℕ → ℕ → ℤ × ℤ × ℤ
  | 0, k => (if k = 0 then 1 else 0, 0, 0)
  | n+1, k =>
    let s := states n k
    (s.2.1 + (3*(k:ℤ)-1)*s.1 - k*(states n (k-1)).2.2,
     s.2.2 + (3*(k:ℤ))*s.2.1 - (3*(k:ℤ)+1)*s.1,
     3*(states n (k+1)).1 + (3*(k:ℤ)+1)*s.2.2 - (3*(k:ℤ)+2)*s.2.1)

private lemma at_zero (j : ℕ) : moment 0 (j+1) = 0 := by
  have h : fall (j+1) 0 = 0 := by
    induction j with
    | zero => simp [fall]
    | succ j ih => rw [fall, ih, zero_mul]
  simp [moment, h]

private lemma normalized (n k : ℕ) :
    moment n (3*k) = 3^k * (states n k).1 ∧
    moment n (3*k+1) = 3^k * (states n k).2.1 ∧
    moment n (3*k+2) = 3^k * (states n k).2.2 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [states, at_zero, show moment 0 0 = 1 by simp [moment, fall]]
    | succ k =>
      rw [Nat.mul_succ, at_zero, at_zero, at_zero]
      simp [states]
  | succ n ih =>
    obtain ⟨a,b,c⟩ := ih k
    rw [states]
    dsimp only
    constructor
    · cases k with
      | zero =>
        rw [first_step]
        norm_num at a b ⊢
        rw [a,b]
        ring
      | succ k =>
        have e : 3*(k+1) = 3*k+2+1 := by omega
        have h := moment_step n (3*k+2)
        rw [← e, show 3*k+2+2 = 3*(k+1)+1 by omega, b, a, (ih k).2.2] at h
        rw [h, Nat.succ_sub_one, pow_succ]
        push_cast
        ring
    constructor
    · rw [moment_step, a,b,c]
      push_cast
      ring
    · have h := moment_step n (3*k+1)
      rw [show 3*k+1+2 = 3*(k+1) by omega, (ih (k+1)).1, pow_succ, c, b] at h
      rw [h]
      push_cast
      ring

private lemma moment_good : Good (fun n => moment n 0) := by
  refine ⟨fun n k => (states n k).1, fun n k => (states n k).2.1,
    fun n k => (states n k).2.2, ?_, ?_⟩
  · intro n k
    dsimp only
    rw [states]
    exact ⟨rfl,rfl,rfl⟩
  · intro n
    simpa using (normalized n 0).1.symm


private def fall81 : ℕ → ZMod 81 → ZMod 81
  | 0, _ => 1
  | j+1, x => fall81 j x * (x - (j : ZMod 81))

private lemma top_zero (n : ℕ) : (moment n 9 : ZMod 81) = 0 := by
  have hf (k : ℤ) (j : ℕ) : (fall j k : ZMod 81) = fall81 j (k : ZMod 81) := by
    induction j with
    | zero => simp [fall,fall81]
    | succ j ih =>
      rw [fall, fall81, Int.cast_mul, ih, Int.cast_sub, Int.cast_natCast]
  have hv : ∀ u : ZMod 81, fall81 9 u = 0 := by decide +kernel
  simp [moment, hf, hv]

private abbrev Window := ZMod 81 × ZMod 81 × ZMod 81 × ZMod 81 × ZMod 81 × ZMod 81 × ZMod 81 × ZMod 81 × ZMod 81

private def step : Window → Window
  | (a, b, c, d, e, f, g, h, i) => (b - a, c + 0 * b - 1 * a, d + 1 * c - 2 * b, e + 2 * d - 3 * c, f + 3 * e - 4 * d, g + 4 * f - 5 * e, h + 5 * g - 6 * f, i + 6 * h - 7 * g, 0 + 7 * i - 8 * h)

private def orbit : ℕ → Window :=
  Nat.rec (1, 0, 0, 0, 0, 0, 0, 0, 0) (fun _ s => step s)

private lemma orbit_step (n : ℕ) : orbit (n+1) = step (orbit n) := rfl

private lemma orbit_correct (n : ℕ) :
    ((moment n 0 : ZMod 81), (moment n 1 : ZMod 81), (moment n 2 : ZMod 81), (moment n 3 : ZMod 81), (moment n 4 : ZMod 81), (moment n 5 : ZMod 81), (moment n 6 : ZMod 81), (moment n 7 : ZMod 81), (moment n 8 : ZMod 81)) = orbit n := by
  induction n with
  | zero => simp [orbit, moment, fall]
  | succ n ih =>
    rw [orbit_step, ← ih]
    norm_num [step, first_step, moment_step, top_zero]

set_option maxRecDepth 18000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 500000 in
set_option maxHeartbeats 6000000 in
private lemma certificate :
    (orbit 80).1 = 36 ∧ (orbit 158).1 = 18 ∧ (orbit 236).1 = 27 := by
  decide +kernel

private lemma residue81 {n r : ℕ} (h : (orbit n).1 = (r : ZMod 81)) :
    (81:ℤ) ∣ moment n 0 - (r:ℤ) := by
  have hf : (moment n 0 : ZMod 81) = (orbit n).1 :=
    congrArg Prod.fst (orbit_correct n)
  change ((81:ℕ) : ℤ) ∣ _
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, hf, h, sub_self]

private theorem at_index_two (m : ℕ) (hm : m % 78 = 2)
    (hz : (∑ k ∈ Finset.range (m+1), (-1 : ℤ)^k * (Nat.stirlingSecond m k : ℤ)) = 0) : m = 2 := by
  have h0 : moment 2 0 = 0 := by
    norm_num [moment, Finset.sum_range_succ, fall, Nat.stirlingSecond]
  have he : moment m 0 = 0 := by simpa [moment,fall] using hz
  obtain ⟨hu,hv,hw⟩ := certificate
  have hu' := residue81 (n := 80) (r := 36) (by exact_mod_cast hu)
  have hv' := residue81 (n := 158) (r := 18) (by exact_mod_cast hv)
  have hw' := residue81 (n := 236) (r := 27) (by exact_mod_cast hw)
  have h80 : (27:ℤ) ∣ moment 80 0 - 9 := by omega
  have h158 : (27:ℤ) ∣ moment 158 0 - 18 := by omega
  have h236 : (81:ℤ) ∣ moment 236 0 - 27 := by omega
  have h234 := initial_digit moment_good h0 h80 h158 m hm he
  exact unique moment_good h0 h236 m h234 he

end BellLift

theorem OMA.solution : OMA.R_oeis_a349931_R3.H1 := by
  intro m hm _ hz
  exact BellLift.at_index_two m (by omega) hz
